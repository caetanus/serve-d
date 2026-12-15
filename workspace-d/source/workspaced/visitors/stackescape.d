/// Lint check: references to stack memory that outlive it.
///
/// D accepts, outside of `@safe` code, taking the address of a struct that
/// lives on the stack (or inside another struct) and keeping it: it works as
/// long as the struct stays where it is, and dangles once it is moved, copied
/// or goes out of scope. This check reports, within one module and without
/// semantic analysis:
///
/// $(UL
///   $(LI in a struct's method, `&this`, `&field`, `&method` or a function
///   literal using `this`, when stored outside the function or returned, and
///   delegates to the struct's methods also when passed to a call;)
///   $(LI `&local`, a slice of a local static array or `&local.field` of a local
///   struct, when stored outside the function or returned, also through other
///   local variables;)
///   $(LI the address of a `ref` parameter, when stored, returned or passed on:
///   the caller's argument may live on the stack.)
/// )
module workspaced.visitors.stackescape;

import dparse.ast;
import dparse.lexer;

import dscanner.analysis.base;

import std.format : format;

/// The check, run by the dscanner component next to D-Scanner's own.
final class StackEscapeCheck : BaseAnalyzer
{
	alias visit = BaseAnalyzer.visit;

	/// Diagnostic code of the warnings.
	static immutable string key = "served.unsafe.stackEscape";

	///
	this(BaseAnalyzerArguments args)
	{
		super(args);
	}

	override string getName()
	{
		return "stackEscapeCheck";
	}

	override void visit(const Module mod)
	{
		scope collector = new AggregateNames;
		mod.accept(collector);
		valueTypes = collector.valueTypes;
		mod.accept(this);
	}

	override void visit(const StructDeclaration dec)
	{
		visitAggregate(dec.structBody, true);
	}

	override void visit(const UnionDeclaration dec)
	{
		visitAggregate(dec.structBody, true);
	}

	override void visit(const ClassDeclaration dec)
	{
		visitAggregate(dec.structBody, false);
	}

	override void visit(const InterfaceDeclaration dec)
	{
		visitAggregate(dec.structBody, false);
	}

	override void visit(const Declaration dec)
	{
		const wasStatic = declarationIsStatic;
		declarationIsStatic = false;
		foreach (attribute; dec.attributes)
			if (attribute.attribute.type == tok!"static")
				declarationIsStatic = true;
		scope (exit)
			declarationIsStatic = wasStatic;
		dec.accept(this);
	}

	override void visit(const FunctionDeclaration dec)
	{
		bool isStatic = declarationIsStatic;
		foreach (storageClass; dec.storageClasses)
			if (storageClass.token.type == tok!"static")
				isStatic = true;
		visitFunction(dec.parameters, dec.functionBody, !isStatic);
	}

	override void visit(const Constructor dec)
	{
		visitFunction(dec.parameters, dec.functionBody, true);
	}

	override void visit(const VariableDeclaration dec)
	{
		if (!frames.length)
		{
			dec.accept(this);
			return;
		}
		const isStatic = hasStaticStorage(dec.storageClasses);
		if (dec.autoDeclaration !is null)
		{
			const autoStatic = isStatic || hasStaticStorage(dec.autoDeclaration.storageClasses);
			foreach (part; dec.autoDeclaration.parts)
				declareLocal(part.identifier.text, null, part.initializer, autoStatic);
		}
		foreach (declarator; dec.declarators)
			declareLocal(declarator.name.text, dec.type, declarator.initializer, isStatic);
		dec.accept(this);
	}

	override void visit(const AssignExpression exp)
	{
		if (!frames.length || exp.expression is null
				|| (exp.operator != tok!"=" && exp.operator != tok!"~="))
		{
			exp.accept(this);
			return;
		}
		auto escapes = find(exp.expression, false, exp.operator);
		if (escapes.length)
		{
			const target = exp.ternaryExpression.tokens;
			if (target.length == 1 && target[0].type == tok!"identifier"
					&& frame.isLocal(target[0].text))
			{
				// into a local variable: it carries the reference on
				if (target[0].text in frame.statics)
					report(escapes, "stored in static `" ~ target[0].text ~ "`");
				else
					frame.tainted[target[0].text] = escapes[0];
			}
			else if (!storesOnStack(target) && !isSliceCopy(target))
				report(escapes, "stored in `" ~ tokensText(target) ~ "`");
		}
		exp.accept(this);
	}

	override void visit(const ReturnStatement statement)
	{
		if (frames.length && statement.expression !is null)
			report(find(statement.expression), "returned");
		statement.accept(this);
	}

	override void visit(const FunctionCallExpression exp)
	{
		if (frames.length && exp.arguments !is null)
		{
			// delegates to this struct and addresses of `ref` parameters, passed on: the
			// callee may keep them (a bus registering a device's handlers)
			Escape[] passed;
			foreach (escape; find(exp.arguments, true))
				if (escape.kind == EscapeKind.refParameter
						|| (escape.kind == EscapeKind.thisStruct && escape.isDelegate))
					passed ~= escape;
			report(passed, "passed to a call");
		}
		exp.accept(this);
	}

private:
	enum EscapeKind
	{
		thisStruct,
		stackVariable,
		refParameter,
	}

	struct Escape
	{
		EscapeKind kind;
		size_t tokenIndex; // in `tokens`, for the warning's place and deduplication
		string text;
		bool isDelegate;
	}

	/// How a variable holds its data, from its declared type alone.
	enum Storage
	{
		unknown,
		value, // a struct, union or builtin: its fields are where it is
		staticArray, // its elements are where it is
		reference, // a pointer, class, slice, delegate...: its data is elsewhere
	}

	struct Aggregate
	{
		bool isStruct;
		bool[string] fields;
		bool[string] methods;
	}

	struct Frame
	{
		bool hasThis; // a struct's non-static member function
		Storage[string] locals; // includes the parameters passed by value
		bool[string] refParameters;
		bool[string] statics;
		Escape[string] tainted; // locals holding a reference to the stack

		bool isLocal(string name)
		{
			return (name in locals) !is null || (name in statics) !is null;
		}
	}

	bool[string] valueTypes;
	Aggregate[] aggregates;
	Frame[] frames;
	bool declarationIsStatic;
	bool[size_t] reported;

	ref Frame frame() return
	{
		return frames[$ - 1];
	}

	void visitAggregate(const StructBody body, bool isStruct)
	{
		Aggregate aggregate = {isStruct: isStruct};
		if (body !is null)
			foreach (dec; body.declarations)
				collectMembers(dec, aggregate);
		aggregates ~= aggregate;
		scope (exit)
			aggregates = aggregates[0 .. $ - 1];
		// a nested aggregate's methods are not the enclosing function's
		auto outerFrames = frames;
		frames = null;
		scope (exit)
			frames = outerFrames;
		if (body !is null)
			body.accept(this);
	}

	static void collectMembers(const Declaration dec, ref Aggregate aggregate)
	{
		if (dec.functionDeclaration !is null)
			aggregate.methods[dec.functionDeclaration.name.text] = true;
		if (dec.variableDeclaration !is null)
		{
			foreach (declarator; dec.variableDeclaration.declarators)
				aggregate.fields[declarator.name.text] = true;
			if (dec.variableDeclaration.autoDeclaration !is null)
				foreach (part; dec.variableDeclaration.autoDeclaration.parts)
					aggregate.fields[part.identifier.text] = true;
		}
		foreach (inner; dec.declarations)
			collectMembers(inner, aggregate);
	}

	void visitFunction(const Parameters parameters, const FunctionBody body, bool instanceMember)
	{
		if (body is null)
			return;
		Frame newFrame;
		newFrame.hasThis = instanceMember && aggregates.length && aggregates[$ - 1].isStruct;
		if (parameters !is null)
			foreach (parameter; parameters.parameters)
			{
				if (!parameter.name.text.length)
					continue;
				bool byRef;
				foreach (attribute; parameter.parameterAttributes)
					if (attribute.idType == tok!"ref" || attribute.idType == tok!"out")
						byRef = true;
				if (byRef)
					newFrame.refParameters[parameter.name.text] = true;
				else
					newFrame.locals[parameter.name.text] = storageOf(parameter.type);
			}
		frames ~= newFrame;
		scope (exit)
			frames = frames[0 .. $ - 1];
		body.accept(this);
	}

	void declareLocal(string name, const Type type, const Initializer initializer, bool isStatic)
	{
		if (!name.length)
			return;
		if (isStatic)
			frame.statics[name] = true;
		else
			frame.locals[name] = type is null ? storageOfInitializer(initializer) : storageOf(type);
		if (initializer is null)
			return;
		auto escapes = find(initializer);
		if (!escapes.length)
			return;
		if (isStatic)
			report(escapes, "stored in static `" ~ name ~ "`");
		else
			frame.tainted[name] = escapes[0];
	}

	static bool hasStaticStorage(const StorageClass[] storageClasses)
	{
		foreach (storageClass; storageClasses)
			if (storageClass.token.type == tok!"static" || storageClass.token.type == tok!"__gshared")
				return true;
		return false;
	}

	Storage storageOf(const Type type)
	{
		if (type is null)
			return Storage.unknown;
		Storage storage = Storage.unknown;
		if (type.type2 !is null)
		{
			if (type.type2.builtinType != tok!"")
				storage = Storage.value;
			else if (type.type2.typeIdentifierPart !is null
					&& type.type2.typeIdentifierPart.typeIdentifierPart is null
					&& type.type2.typeIdentifierPart.identifierOrTemplateInstance !is null
					&& type.type2.typeIdentifierPart.identifierOrTemplateInstance.identifier.text in valueTypes)
				storage = Storage.value;
		}
		foreach (suffix; type.typeSuffixes)
		{
			if (suffix.array && suffix.type is null && suffix.low !is null)
			{
				// T[N] stays where it is, unless it holds references (T*[N]): its slice
				// and its elements' addresses point to the stack all the same
				storage = Storage.staticArray;
				continue;
			}
			return Storage.reference;
		}
		return storage;
	}

	/// `auto x = S(...)` / `auto x = S.init` of a struct of this module.
	Storage storageOfInitializer(const Initializer initializer)
	{
		if (initializer is null || initializer.tokens.length < 2)
			return Storage.unknown;
		const first = initializer.tokens[0];
		if (first.type == tok!"identifier" && first.text in valueTypes
				&& (initializer.tokens[1].type == tok!"(" || initializer.tokens[1].type == tok!"."))
			return Storage.value;
		return Storage.unknown;
	}

	/// `x[] = ...` / `x[a .. b] = ...`: copies the elements, keeps no reference.
	static bool isSliceCopy(const(Token)[] target)
	{
		if (target.length < 3 || target[$ - 1].type != tok!"]")
			return false;
		size_t depth;
		for (size_t i = target.length; i-- > 0;)
		{
			if (target[i].type == tok!"]")
				depth++;
			else if (target[i].type == tok!"[" && --depth == 0)
				return isSlice(target, i);
		}
		return false;
	}

	/// Whether assigning to `target` keeps the value in this function's stack frame.
	bool storesOnStack(const(Token)[] target)
	{
		if (!target.length || target[0].type != tok!"identifier")
			return false;
		const storage = frame.locals.get(target[0].text, Storage.unknown);
		return storage == Storage.value || storage == Storage.staticArray;
	}

	/// The references to stack memory in an expression (its tokens; function
	/// literals are looked at for what they capture).
	Escape[] find(const BaseNode node, bool dataThroughCalls = false, IdType assignOperator = tok!"")
	{
		Escape[] found;
		if (node is null || !node.tokens.length)
			return found;
		const nodeTokens = node.tokens;
		const offset = indexOf(nodeTokens[0]);
		if (offset == size_t.max)
			return found;
		const all = tokens[offset .. offset + nodeTokens.length];
		for (size_t i = 0; i < all.length; i++)
		{
			const token = all[i];
			if (token.type == tok!"&" && isUnary(offset + i))
			{
				size_t end = i + 1;
				if (end < all.length && (all[end].type == tok!"identifier" || all[end].type == tok!"this"))
				{
					end++;
					while (end + 1 < all.length && all[end].type == tok!"."
							&& all[end + 1].type == tok!"identifier")
						end += 2;
					if (end < all.length && all[end].type == tok!"(")
						continue; // the address of what a call returns
					// `&x[i]`: an element, where the data of `x` is
					const element = end < all.length && all[end].type == tok!"[";
					const escape = addressOf(all[i + 1 .. end], offset + i, element);
					if (escape.text.length && (dataThroughCalls || escape.isDelegate || !insideCall(all, i)))
						found ~= escape;
					i = end - 1;
				}
				continue;
			}
			if (token.type != tok!"identifier" || (i > 0 && all[i - 1].type == tok!"."))
				continue;
			// a slice of a static array: `buf[]`, `buf[a .. b]`, unless its elements are copied
			// (`x ~= buf[]`, `a ~ buf[]`, `buf[].dup`)
			if (i + 1 < all.length && all[i + 1].type == tok!"[" && isSlice(all, i + 1)
					&& !sliceIsCopied(all, i, assignOperator))
			{
				const escape = sliceOf(token, offset + i);
				if (escape.text.length && (dataThroughCalls || !insideCall(all, i)))
					found ~= escape;
				continue;
			}
			// a local carrying a reference, used as a whole (not `*p`, `p.x`, `p[i]`, `p(...)`)
			if (auto carried = token.text in frame.tainted)
				if ((i + 1 >= all.length || (all[i + 1].type != tok!"." && all[i + 1].type != tok!"["
						&& all[i + 1].type != tok!"(")) && !(i > 0 && all[i - 1].type == tok!"*"
						&& isUnary(offset + i - 1))
						&& (dataThroughCalls || carried.isDelegate || !insideCall(all, i)))
				{
					Escape escape = *carried;
					escape.tokenIndex = offset + i;
					escape.text = token.text ~ " (" ~ carried.text ~ ")";
					found ~= escape;
				}
		}
		scope literals = new FunctionLiterals;
		node.accept(literals);
		foreach (literal; literals.found)
			found ~= captured(literal);
		return found;
	}

	Escape addressOf(const(Token)[] chain, size_t ampersand, bool element)
	{
		const root = chain[0];
		const text = "&" ~ tokensText(chain);
		if (root.type == tok!"this")
		{
			if (!frame.hasThis)
				return Escape.init;
			const isDelegate = chain.length == 3 && chain[2].text in aggregates[$ - 1].methods;
			return Escape(EscapeKind.thisStruct, ampersand, text, isDelegate);
		}
		const name = root.text;
		if (auto storage = name in frame.locals)
		{
			if ((chain.length == 1 && !element) || *storage == Storage.value
					|| *storage == Storage.staticArray)
				return Escape(EscapeKind.stackVariable, ampersand, text, chain.length > 1);
			return Escape.init;
		}
		if (name in frame.statics)
			return Escape.init;
		if (name in frame.refParameters)
			return element ? Escape.init : Escape(EscapeKind.refParameter, ampersand, text, chain.length > 1);
		if (frame.hasThis && (name in aggregates[$ - 1].fields || name in aggregates[$ - 1].methods))
			return Escape(EscapeKind.thisStruct, ampersand, text,
				chain.length == 1 && (name in aggregates[$ - 1].methods) !is null);
		return Escape.init;
	}

	Escape sliceOf(const Token name, size_t index)
	{
		if (auto storage = name.text in frame.locals)
			if (*storage == Storage.staticArray)
				return Escape(EscapeKind.stackVariable, index, name.text ~ "[]");
		return Escape.init;
	}

	/// A function literal using `this` (directly or through a member) in a struct's
	/// method, or a `ref` parameter: it holds a pointer to them.
	Escape[] captured(const FunctionLiteralExpression literal)
	{
		bool[string] own;
		if (literal.parameters !is null)
			foreach (parameter; literal.parameters.parameters)
			{
				own[parameter.name.text] = true;
				// `(a) => ...`: an untyped parameter parses as a type with no name
				if (parameter.type !is null && parameter.type.tokens.length == 1)
					own[parameter.type.tokens[0].text] = true;
			}
		if (literal.identifier.text.length)
			own[literal.identifier.text] = true;
		const offset = literal.tokens.length ? indexOf(literal.tokens[0]) : size_t.max;
		if (offset == size_t.max)
			return null;
		const all = tokens[offset .. offset + literal.tokens.length];
		foreach (i, token; all)
		{
			if (i > 0 && all[i - 1].type == tok!".")
				continue;
			if (token.type == tok!"this" && frame.hasThis)
				return [Escape(EscapeKind.thisStruct, offset, "a function literal using `this`", true)];
			if (token.type != tok!"identifier" || token.text in own || frame.isLocal(token.text))
				continue;
			if (token.text in frame.refParameters)
				return [Escape(EscapeKind.refParameter, offset,
					"a function literal using `" ~ token.text ~ "`", true)];
			if (frame.hasThis && (token.text in aggregates[$ - 1].fields
					|| token.text in aggregates[$ - 1].methods))
				return [Escape(EscapeKind.thisStruct, offset,
					"a function literal using `" ~ token.text ~ "`", true)];
		}
		return null;
	}

	/// Whether `all[index]` is inside the arguments of a call (`f(..., x, ...)`): a data
	/// pointer given to a function is not what the call returns.
	static bool insideCall(const(Token)[] all, size_t index)
	{
		size_t depth;
		for (size_t i = index; i-- > 0;)
		{
			if (all[i].type == tok!")")
				depth++;
			else if (all[i].type == tok!"(")
			{
				if (depth)
				{
					depth--;
					continue;
				}
				if (i > 0 && (all[i - 1].type == tok!"identifier" || all[i - 1].type == tok!")"
						|| all[i - 1].type == tok!"]"))
					return true;
			}
		}
		return false;
	}

	bool isUnary(size_t index)
	{
		if (index == 0)
			return true;
		const previous = tokens[index - 1].type;
		if (previous == tok!"identifier" || previous == tok!"]" || previous == tok!"this"
				|| previous == tok!"super" || previous == tok!"null" || previous == tok!"true"
				|| previous == tok!"false" || previous == tok!"$" || isLiteral(previous))
			return false;
		if (previous == tok!")")
			return closesCast(index - 1);
		return true;
	}

	/// Whether the `)` at `index` closes a `cast(...)`.
	bool closesCast(size_t index)
	{
		size_t depth;
		for (size_t i = index + 1; i-- > 0;)
		{
			if (tokens[i].type == tok!")")
				depth++;
			else if (tokens[i].type == tok!"(" && --depth == 0)
				return i > 0 && tokens[i - 1].type == tok!"cast";
		}
		return false;
	}

	/// Whether the slice starting at `all[name]` has its elements copied: appended
	/// (`~=` to its whole expression, or `~`) or used through a member (`.dup`).
	static bool sliceIsCopied(const(Token)[] all, size_t name, IdType assignOperator)
	{
		size_t close = name + 1;
		for (size_t depth; close < all.length; close++)
		{
			if (all[close].type == tok!"[")
				depth++;
			else if (all[close].type == tok!"]" && --depth == 0)
				break;
		}
		const next = close + 1 < all.length ? all[close + 1].type : tok!"";
		const previous = name > 0 ? all[name - 1].type : tok!"";
		return next == tok!"." || next == tok!"~" || previous == tok!"~"
			|| (assignOperator == tok!"~=" && name == 0 && close + 1 == all.length);
	}

	static bool isSlice(const(Token)[] all, size_t open)
	{
		size_t depth;
		foreach (i; open .. all.length)
		{
			if (all[i].type == tok!"[")
				depth++;
			else if (all[i].type == tok!"]" && --depth == 0)
				return i == open + 1; // `buf[]`
			else if (depth == 1 && all[i].type == tok!"..")
				return true;
		}
		return false;
	}

	size_t indexOf(const Token token)
	{
		import std.range : assumeSorted;

		auto sorted = assumeSorted!((a, b) => a.index < b.index)(tokens);
		const before = sorted.lowerBound(token).length;
		return before < tokens.length && tokens[before].index == token.index ? before : size_t.max;
	}

	void report(Escape[] escapes, string where)
	{
		foreach (escape; escapes)
		{
			if (escape.tokenIndex in reported)
				continue;
			reported[escape.tokenIndex] = true;
			addErrorMessage(tokens[escape.tokenIndex], key, message(escape, where));
		}
	}

	static string message(const Escape escape, string where)
	{
		final switch (escape.kind)
		{
		case EscapeKind.thisStruct:
			return format!("%s points into this struct and is %s: it dangles once the struct is "
				~ "moved, copied or gone. Keep the struct at a fixed address (a class, or `new`).")(
				escape.text, where);
		case EscapeKind.stackVariable:
			return format!"%s points to the stack and is %s: it dangles once the function returns."(
				escape.text, where);
		case EscapeKind.refParameter:
			return format!("%s points to a `ref` argument and is %s: the caller's argument may "
				~ "be on the stack.")(escape.text, where);
		}
	}

	static string tokensText(const(Token)[] chain)
	{
		string text;
		foreach (token; chain)
			text ~= token.text.length ? token.text : str(token.type);
		return text;
	}
}

private:

/// Structs and unions declared in the module: their values hold their fields.
final class AggregateNames : ASTVisitor
{
	alias visit = ASTVisitor.visit;

	bool[string] valueTypes;

	override void visit(const StructDeclaration dec)
	{
		valueTypes[dec.name.text] = true;
		dec.accept(this);
	}

	override void visit(const UnionDeclaration dec)
	{
		valueTypes[dec.name.text] = true;
		dec.accept(this);
	}
}

/// The outermost function literals of an expression.
final class FunctionLiterals : ASTVisitor
{
	alias visit = ASTVisitor.visit;

	const(FunctionLiteralExpression)[] found;

	override void visit(const FunctionLiteralExpression literal)
	{
		found ~= literal;
	}
}

unittest
{
	import std.algorithm : canFind, map;
	import std.array : array;
	import std.conv : to;

	import dparse.parser : parseModule;
	import dparse.rollback_allocator : RollbackAllocator;

	string[] warnings(string code)
	{
		RollbackAllocator rba;
		auto cache = StringCache(StringCache.defaultBucketCount);
		LexerConfig config;
		const lexed = getTokensForParser(cast(ubyte[]) code, config, &cache);
		auto mod = parseModule(lexed, "test.d", &rba);
		auto check = new StackEscapeCheck(BaseAnalyzerArguments("test.d", lexed, null));
		check.visit(mod);
		return check.messages.map!(m => m.diagnostic.startLine.to!string ~ ": " ~ m.diagnostic.message).array;
	}

	// a struct handing out delegates to itself (a bus device)
	auto w = warnings(q{
		struct Device
		{
			int value;
			void read() {}
			void attach(Bus bus)
			{
				bus.items ~= makeItem(&read, &write);
				bus.handler = &this.read;
				bus.data = &value;
				bus.callback = () => value;
				register(&read);
				int local = value; // a copy: fine
				use(&value); // a data pointer to a call: not reported
			}
			Device* self() { return &this; }
		}
	});
	assert(w.length == 6, w.to!string);
	assert(w[0].canFind("&read points into this struct and is stored in `bus.items`"), w[0]);
	assert(w.canFind!(s => s.canFind("&this.read points into this struct")), w.to!string);
	assert(w.canFind!(s => s.canFind("&value points into this struct and is stored in `bus.data`")), w.to!string);
	assert(w.canFind!(s => s.canFind("a function literal using `value`")), w.to!string);
	assert(w.canFind!(s => s.canFind("&read points into this struct and is passed to a call")), w.to!string);
	assert(w.canFind!(s => s.canFind("&this points into this struct and is returned")), w.to!string);

	// locals
	w = warnings(q{
		struct Point { int x; }
		int* global;
		class Holder { int* p; Point* q; }
		int* f(Holder h, int* elsewhere)
		{
			int n;
			Point pt;
			int[4] buffer;
			auto copy = Point(1);
			global = &n;
			h.p = &pt.x;
			h.q = &copy;
			auto p = &n;
			h.p = p;
			int[] all = buffer[];
			auto ok = elsewhere;
			h.p = ok; // a parameter's pointer: not stack
			h.p = &elsewhere[0]; // a pointer parameter's data: not stack
			Point other;
			other = pt; // a copy into a local: fine
			int[4] source;
			all[] = source[]; // copies elements
			all ~= source[0 .. 2]; // appends copies
			string text = "a" ~ source[].to!string;
			auto dup = source[].dup;
			auto handle = open(&pt); // a data pointer given to a call
			auto q = &n;
			*q = 2; // through it, not the pointer itself
			int value = *q + 1;
			h.p = &value; /+ unrelated: reported +/
			return &n;
		}
	});
	assert(w.length == 6, w.to!string);
	assert(!w.canFind!(s => s.canFind("source") || s.canFind("&pt points")), w.to!string);
	assert(w.canFind!(s => s.canFind("&n points to the stack and is stored in `global`")), w.to!string);
	assert(w.canFind!(s => s.canFind("&pt.x points to the stack")), w.to!string);
	assert(w.canFind!(s => s.canFind("&copy points to the stack")), w.to!string);
	assert(w.canFind!(s => s.canFind("p (&n) points to the stack and is stored in `h.p`")), w.to!string);
	assert(w.canFind!(s => s.canFind("&n points to the stack and is returned")), w.to!string);

	// a ref parameter's address passed on (the caller's argument may be a local)
	w = warnings(q{
		struct Bus
		{
			void registerMapper(T)(ref T obj) { registerMapper(&obj); }
			void registerMapper(T)(T* obj) { items ~= obj; }
			void each(ref int[] list) { list ~= 1; }
		}
	});
	assert(w.length == 1, w.to!string);
	assert(w[0].canFind("&obj points to a `ref` argument and is passed to a call"), w[0]);

	// classes and static members hold no stack reference
	w = warnings(q{
		class Emulator
		{
			int value;
			void attach(Bus bus) { bus.data = &value; bus.handler = &read; }
			void read() {}
		}
		struct Device
		{
			static int counter;
			static void reset(Bus bus) { bus.data = &counter; }
		}
	});
	assert(w.length == 0, w.to!string);
}

/// Lint checks of the "Safe D" profile: a project that opts in (a `.safe-d`
/// file at its root) asks that every function the compiler cannot infer be
/// memory safe, so that what compiles with `-preview=dip1000` is checked by
/// the compiler instead of trusted by the programmer. Within one module and
/// without semantic analysis it reports:
///
/// $(UL
///   $(LI a function with a body that is not `@safe` nor `@trusted` — by its
///   own attributes or by an enclosing `@safe:` / `@safe { }`. Templates,
///   `auto` functions and nested functions are skipped: the compiler infers
///   their attributes;)
///   $(LI an explicit `@system` function;)
///   $(LI a `@trusted` function whose documentation has no `Trusted:` section
///   saying why it is safe to call, and a `@trusted` function literal (it has
///   no documentation to say it);)
///   $(LI a `__gshared` variable: shared mutable state the type system does
///   not see;)
///   $(LI `malloc` / `calloc` / `realloc` / `free` called outside a `@live`
///   function, where the ownership of the memory is not checked.)
/// )
module workspaced.visitors.safed;

import dparse.ast;
import dparse.lexer;

import dscanner.analysis.base;

import std.algorithm : canFind;

/// The checks, run by the dscanner component when the project opts in.
final class SafeDCheck : BaseAnalyzer
{
	alias visit = BaseAnalyzer.visit;

	/// Diagnostic codes of the warnings.
	static immutable string notSafeKey = "served.safeD.notSafe";
	/// ditto
	static immutable string systemKey = "served.safeD.system";
	/// ditto
	static immutable string trustedKey = "served.safeD.trustedWithoutReason";
	/// ditto
	static immutable string gsharedKey = "served.safeD.gshared";
	/// ditto
	static immutable string manualMemoryKey = "served.safeD.manualMemory";

	///
	this(BaseAnalyzerArguments args)
	{
		super(args);
	}

	override string getName()
	{
		return "safeDCheck";
	}

	private enum Safety
	{
		none,
		safe,
		trusted,
		system
	}

	// what an enclosing `@safe:` / `@safe { }` / `@safe struct` gives
	private Safety scopeSafety;
	private bool scopeLive;
	// > 0 inside templates and function bodies: attributes are inferred there
	private int inferred;
	// the function whose body is being visited is @live
	private bool inLive;

	private static Safety safetyOf(const AtAttribute at)
	{
		if (at is null)
			return Safety.none;
		switch (at.identifier.text)
		{
		case "safe":
			return Safety.safe;
		case "trusted":
			return Safety.trusted;
		case "system":
			return Safety.system;
		default:
			return Safety.none;
		}
	}

	private static bool isLive(const AtAttribute at)
	{
		return at !is null && at.identifier.text == "live";
	}

	private struct Own
	{
		Safety safety;
		bool live;
		void add(const AtAttribute at)
		{
			const s = safetyOf(at);
			if (s != Safety.none)
				safety = s;
			if (isLive(at))
				live = true;
		}
	}

	override void visit(const Declaration dec)
	{
		// `@safe:` — the rest of the enclosing scope
		if (dec.attributeDeclaration !is null)
		{
			const at = dec.attributeDeclaration.attribute
				? dec.attributeDeclaration.attribute.atAttribute : null;
			const s = safetyOf(at);
			if (s != Safety.none)
				scopeSafety = s;
			if (isLive(at))
				scopeLive = true;
			return;
		}
		Own own;
		bool gshared;
		foreach (attr; dec.attributes)
		{
			own.add(attr.atAttribute);
			if (attr.attribute.type == tok!"__gshared")
				gshared = true;
		}
		if (gshared && dec.variableDeclaration !is null)
			reportGshared(dec.variableDeclaration);

		const savedSafety = scopeSafety, savedLive = scopeLive;
		scope (exit)
		{
			scopeSafety = savedSafety;
			scopeLive = savedLive;
		}
		if (own.safety != Safety.none)
			scopeSafety = own.safety;
		if (own.live)
			scopeLive = true;
		dec.accept(this);
	}

	override void visit(const FunctionDeclaration fd)
	{
		Own own;
		foreach (attr; fd.attributes)
			own.add(attr.atAttribute);
		foreach (sc; fd.storageClasses)
			own.add(sc.atAttribute);
		foreach (mfa; fd.memberFunctionAttributes)
			own.add(mfa.atAttribute);
		const safety = own.safety != Safety.none ? own.safety : scopeSafety;
		const live = own.live || scopeLive;
		const hasBody = fd.functionBody !is null && fd.functionBody.specifiedFunctionBody !is null;
		// (`auto f()` parses as a storage class with no return type: its attributes are inferred)
		const infers = inferred > 0 || fd.templateParameters !is null || fd.hasAuto || fd.returnType is null;

		if (hasBody && !infers)
		{
			final switch (safety)
			{
			case Safety.safe:
				break;
			case Safety.none:
				addErrorMessage(fd.name, notSafeKey, "Safe D: `" ~ fd.name.text
					~ "` is not @safe: mark it @safe (or @trusted, with a `Trusted:` section saying why it is safe to call)");
				break;
			case Safety.system:
				addErrorMessage(fd.name, systemKey, "Safe D: `" ~ fd.name.text
					~ "` is @system: keep the unsafe part in a small @trusted function with a `Trusted:` section");
				break;
			case Safety.trusted:
				if (!fd.comment.canFind("Trusted:"))
					addErrorMessage(fd.name, trustedKey, "Safe D: @trusted `" ~ fd.name.text
						~ "` does not say why it is safe: add a `Trusted:` section to its documentation");
				break;
			}
		}
		else if (hasBody && safety == Safety.trusted && own.safety == Safety.trusted
			&& !fd.comment.canFind("Trusted:"))
			addErrorMessage(fd.name, trustedKey, "Safe D: @trusted `" ~ fd.name.text
				~ "` does not say why it is safe: add a `Trusted:` section to its documentation");

		const savedLive = inLive, savedSafety = scopeSafety, savedScopeLive = scopeLive;
		inLive = live;
		++inferred;
		scope (exit)
		{
			inLive = savedLive;
			--inferred;
			scopeSafety = savedSafety;
			scopeLive = savedScopeLive;
		}
		fd.accept(this);
	}

	override void visit(const FunctionLiteralExpression fl)
	{
		bool trusted, live;
		foreach (fa; fl.functionAttributes)
		{
			if (safetyOf(fa.atAttribute) == Safety.trusted)
				trusted = true;
			if (isLive(fa.atAttribute))
				live = true;
		}
		foreach (mfa; fl.memberFunctionAttributes)
		{
			if (safetyOf(mfa.atAttribute) == Safety.trusted)
				trusted = true;
			if (isLive(mfa.atAttribute))
				live = true;
		}
		if (trusted)
			addErrorMessage(fl, trustedKey,
				"Safe D: a @trusted function literal cannot say why it is safe: "
				~ "move it into a named @trusted function with a `Trusted:` section");
		const savedLive = inLive;
		inLive = inLive || live;
		scope (exit)
			inLive = savedLive;
		fl.accept(this);
	}

	// a templated aggregate / template: its functions' attributes are inferred
	override void visit(const TemplateDeclaration td)
	{
		++inferred;
		scope (exit)
			--inferred;
		td.accept(this);
	}

	override void visit(const StructDeclaration sd)
	{
		if (sd.templateParameters !is null)
			++inferred;
		scope (exit)
			if (sd.templateParameters !is null)
				--inferred;
		sd.accept(this);
	}

	override void visit(const ClassDeclaration cd)
	{
		if (cd.templateParameters !is null)
			++inferred;
		scope (exit)
			if (cd.templateParameters !is null)
				--inferred;
		cd.accept(this);
	}

	// a unittest's nested functions are inferred
	override void visit(const Unittest u)
	{
		++inferred;
		scope (exit)
			--inferred;
		u.accept(this);
	}

	// a label inside an aggregate's body ends with the body
	override void visit(const StructBody sb)
	{
		const savedSafety = scopeSafety, savedLive = scopeLive;
		scope (exit)
		{
			scopeSafety = savedSafety;
			scopeLive = savedLive;
		}
		sb.accept(this);
	}

	override void visit(const VariableDeclaration vd)
	{
		foreach (sc; vd.storageClasses)
			if (sc.token.type == tok!"__gshared")
			{
				reportGshared(vd);
				break;
			}
		vd.accept(this);
	}

	private void reportGshared(const VariableDeclaration vd)
	{
		foreach (d; vd.declarators)
			addErrorMessage(d.name, gsharedKey, "Safe D: `__gshared " ~ d.name.text
				~ "` is shared mutable state the type system does not see: "
				~ "use `shared` (with -preview=nosharedaccess) or `immutable`");
	}

	override void visit(const FunctionCallExpression call)
	{
		if (!inLive && call.unaryExpression !is null && call.unaryExpression.primaryExpression !is null)
		{
			const ident = call.unaryExpression.primaryExpression.identifierOrTemplateInstance;
			if (ident !is null && ["malloc", "calloc", "realloc", "free"].canFind(ident.identifier.text))
				addErrorMessage(ident.identifier, manualMemoryKey, "Safe D: `" ~ ident.identifier.text
					~ "` outside a @live function: the memory's ownership is not checked — use the GC, or do it in a @live function");
		}
		call.accept(this);
	}
}

version (unittest)
{
	import dscanner.analysis.config : StaticAnalysisConfig;
	import dparse.parser : parseModule;
	import dparse.rollback_allocator : RollbackAllocator;

	private string[] check(string code)
	{
		import std.algorithm : map;
		import std.array : array;
		import std.conv : to;

		RollbackAllocator r;
		LexerConfig config;
		StringCache cache = StringCache(StringCache.defaultBucketCount);
		const tokens = getTokensForParser(code, config, &cache);
		const m = parseModule(tokens, "test.d", &r);
		auto c = new SafeDCheck(BaseAnalyzerArguments("test.d", tokens, null));
		c.visit(m);
		string[] out_;
		foreach (msg; c.messages)
			out_ ~= msg.diagnostic.startLine.to!string ~ ":" ~ msg.key;
		return out_;
	}
}

unittest
{
	// a plain function; one under @safe:; one with its own @safe
	assert(check("void a() {}\n@safe void b() {}\nvoid c() @safe {}\n") == ["1:served.safeD.notSafe"]);
	assert(check("@safe:\nvoid a() {}\nvoid b() {}\n") == []);
	assert(check("@safe {\nvoid a() {}\n}\nvoid b() {}\n") == ["4:served.safeD.notSafe"]);
	// inferred: templates, auto, nested, templated structs; prototypes have no body
	assert(check("@safe void o() { void n() {} }\nvoid t()() {}\nauto u() { return 1; }\n"
		~ "struct S(T) { void m() {} }\nextern(C) void p();\n") == []);
	// a struct's methods take the enclosing @safe:, a label inside the struct ends with it
	assert(check("@safe:\nstruct S { void m() {} }\n") == []);
	assert(check("struct S { @safe: void m() {} }\nvoid f() {}\n") == ["2:served.safeD.notSafe"]);
	// @system; @trusted without and with a Trusted: section
	assert(check("@system void s() {}\n") == ["1:served.safeD.system"]);
	assert(check("@trusted void t() {}\n") == ["1:served.safeD.trustedWithoutReason"]);
	assert(check("/// Reads it.\n/// Trusted: the pointer comes from the slice.\n@trusted void t() {}\n") == []);
	assert(check("@safe void f() { auto x = () @trusted { return 1; }(); }\n") == ["1:served.safeD.trustedWithoutReason"]);
	// __gshared; manual memory outside and inside @live
	assert(check("__gshared int g;\n") == ["1:served.safeD.gshared"]);
	assert(check("@trusted void f() { auto p = malloc(4); free(p); }\n")
		== ["1:served.safeD.trustedWithoutReason", "1:served.safeD.manualMemory", "1:served.safeD.manualMemory"]);
	assert(check("/// Trusted: owned.\n@trusted @live void f() { auto p = malloc(4); free(p); }\n") == []);
}

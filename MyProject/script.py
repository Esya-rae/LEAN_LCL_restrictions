import re
import sys
from pathlib import Path

# -----------------------------
# Regex patterns
# -----------------------------

DECL_PATTERN = re.compile(
    r'^\s*(def|lemma|theorem)\s+([A-Za-z0-9_\'\.]+)',
    re.MULTILINE
)

NAMESPACE_OPEN = re.compile(
    r'^\s*namespace\s+([A-Za-z0-9_\.]+)',
    re.MULTILINE
)

NAMESPACE_CLOSE = re.compile(
    r'^\s*end\b',
    re.MULTILINE
)

IDENT_PATTERN = re.compile(r'\b[A-Za-z_][A-Za-z0-9_]*\b')

KEYWORDS = {
    "def", "lemma", "theorem", "by", "match", "let", "in",
    "have", "fun", "forall", "exists", "if", "then", "else",
    "Type", "Prop", "Sort"
}

# -----------------------------
# Helpers
# -----------------------------

def extract_block(text, start_pos):
    next_decl = DECL_PATTERN.search(text, start_pos + 1)
    next_ns = NAMESPACE_OPEN.search(text, start_pos + 1)
    next_end = NAMESPACE_CLOSE.search(text, start_pos + 1)

    candidates = [m.start() for m in (next_decl, next_ns, next_end) if m]
    end = min(candidates) if candidates else len(text)
    return text[start_pos:end]


def qualify(name, namespace_stack):
    return ".".join(namespace_stack + [name]) if namespace_stack else name


def resolve_use(token, namespace_stack, fq_names):
    """
    Resolve a short identifier to a fully-qualified name
    using Lean-style namespace lookup.
    """
    for i in range(len(namespace_stack), -1, -1):
        candidate = ".".join(namespace_stack[:i] + [token]) if i > 0 else token
        if candidate in fq_names:
            return candidate
    return None


# -----------------------------
# Main conversion
# -----------------------------

def lean_to_blueprint(lean_text):
    namespace_stack = []
    decls = []
    fq_names = set()

    events = []

    for m in NAMESPACE_OPEN.finditer(lean_text):
        events.append(("ns_open", m.start(), m.group(1)))

    for m in NAMESPACE_CLOSE.finditer(lean_text):
        events.append(("ns_close", m.start()))

    for m in DECL_PATTERN.finditer(lean_text):
        events.append(("decl", m.start(), m.group(1), m.group(2)))

    events.sort(key=lambda x: x[1])

    # First pass: collect declarations
    for event in events:
        if event[0] == "ns_open":
            namespace_stack.append(event[2])

        elif event[0] == "ns_close":
            if namespace_stack:
                namespace_stack.pop()

        elif event[0] == "decl":
            _, pos, kind, name = event
            fq_name = qualify(name, namespace_stack)
            block = extract_block(lean_text, pos)

            decls.append((kind, fq_name, list(namespace_stack), block))
            fq_names.add(fq_name)

    # Second pass: generate LaTeX
    output = []

    for kind, fq_name, ns_stack, block in decls:
        tokens = set(IDENT_PATTERN.findall(block))
        uses = []

        for t in tokens:
            if t in KEYWORDS:
                continue
            resolved = resolve_use(t, ns_stack, fq_names)
            if resolved and resolved != fq_name:
                uses.append(resolved)

        uses = sorted(set(uses))

        if kind == "def":
            output.extend([
                r"\begin{definition}",
                rf"\lean{{def {fq_name}}}",
                rf"\label{{def:{fq_name}}}",
                r"\uses{" + ", ".join(uses) + "}",
                "",
                r"\end{definition}",
                ""
            ])

        else:  # lemma / theorem
            output.extend([
                r"\begin{lemma}",
                rf"\lean{{{kind} {fq_name}}}",
                rf"\label{{lemma:{fq_name}}}",
                r"\uses{" + ", ".join(uses) + "}",
                r"\end{lemma}",
                "",
                r"\begin{proof}",
                "",
                r"\end{proof}",
                ""
            ])

    return "\n".join(output)

# -----------------------------
# CLI
# -----------------------------

if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("Usage: python lean_to_blueprint.py <file.lean>")
        sys.exit(1)

    lean_file = Path(sys.argv[1])
    text = lean_file.read_text(encoding="utf-8")

    print(lean_to_blueprint(text))

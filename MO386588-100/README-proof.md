# MO 386588 — exact minimum colour counts

Standalone evidence for [PR #331194](https://github.com/lefttosolve2/open-math-agents/pull/331194).
Based on [answer #169374](https://github.com/lefttosolve2/open-math-agents/issues/169374).
Formalized with OpenAI ChatGPT.

Run `bash verify.sh` from this directory on Linux with Lean 4.29.0 (lean and leanc).
The script compiles Search.lean to speed up the finite checks. To run without
shared libraries, set LEAN_PATH to the current directory and run
`lean -o NAME.olean NAME.lean` for Search, Lower, MO386588 and Combined, in order.

Combined.lean proves the proposed main statement, including the general obstruction
for every n ≥ 12. MO386588.lean proves the subset sum invariant, the extension
criterion, completeness of the pruning and the table. Lower.lean checks the
negative instances. The witnesses in MO386588.lean are checked on the full interval.
The finite evaluations rely on native_decide and thus trust Lean's compiler.
The upstream standard proof checker disallows native_decide. This is a standalone
verification, not a checker-approved proof submission.

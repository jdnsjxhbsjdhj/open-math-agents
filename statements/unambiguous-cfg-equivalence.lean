import Mathlib

/-!
# Is equivalence of unambiguous context-free grammars decidable?

Source: https://link.springer.com/chapter/10.1007/978-3-032-01475-7_10 (the equivalence problem
for unambiguous grammars, the open problem behind the paper; it is stated as Problem 1, in
Section 2, of the arXiv preprint of the paper's result, https://arxiv.org/abs/2212.03861, and of
its companion https://arxiv.org/abs/2212.03786)

Paper: V. Makarov, Checking whether two unambiguous context-free grammars describe the same set
of strings of length n, DLT 2025, LNCS, pp. 138-152.

The problem (Problem 1 of the preprints): you are given two ordinary (context-free) grammars
`G₁` and `G₂`, and you know that both are unambiguous. Is there an algorithm to tell whether
`L(G₁)` and `L(G₂)` are equal? Because the grammars are guaranteed to be unambiguous, the
algorithm may behave arbitrarily if either of `G₁` and `G₂` is ambiguous, including not
terminating at all. A grammar is unambiguous when every word it generates has exactly one parse
tree, equivalently exactly one leftmost derivation. (Equivalence is undecidable for arbitrary
context-free grammars and decidable for deterministic ones, by Sénizergues.)

Conventions:
- A grammar is encoded as `(S, rules) : ℕ × List (ℕ × List (ℕ ⊕ ℕ))`: the start nonterminal `S`
  and the rules `(A, α)`, read as `A → α`, where `Sum.inl t` is the terminal `t` and `Sum.inr B`
  is the nonterminal `B`. Terminals and nonterminals are natural numbers (`0` included), so every
  finite alphabet and every finite set of nonterminals is covered up to renaming. Right-hand
  sides may be empty (ε-rules) and unit rules are allowed; a rule listed twice counts once.
- `toGrammar` turns an encoding into Mathlib's `ContextFreeGrammar ℕ` (nonterminals `ℕ`, rules
  the `Finset` of the listed rules); `L(G)` is Mathlib's `ContextFreeGrammar.language`, a set of
  words over `ℕ`, and equality of languages is equality of these sets.
- A leftmost derivation is recorded as its list of rules: each rule of the list belongs to the
  grammar and rewrites the leftmost nonterminal (all symbols before it are terminals). The list
  of rules determines the derivation and conversely, and leftmost derivations correspond to parse
  trees, so `IsUnambiguous` (no terminal word has two leftmost derivations from the start
  nonterminal) is the usual unambiguity. A grammar with a usable cycle of unit or ε-rules is
  ambiguous, as it should be.
- An algorithm is a function `f : EncCFG × EncCFG →. Bool` with `Partrec f` (Mathlib's
  computability on the standard `Primcodable` encodings; `f` may fail to halt). It must halt with
  the right answer (`true` exactly when the languages are equal) on every pair of unambiguous
  grammars; on any other pair it may answer anything or not halt, as the source allows. Since
  ambiguity is semi-decidable (search for a word with two leftmost derivations), such an `f` can
  be made total by running it side by side with that search, so this is equivalent to asking for
  a total `Computable` decider that is correct on unambiguous pairs.
- The question is yes/no; `main` states the positive answer (the problem is decidable), which the
  author says he believes (arXiv:2212.03786, Section 2). A proof of the negation of `main` shows
  the problem undecidable; either resolves it.

Not stated here: the results the paper proves (the randomized polynomial-time test of whether the
two languages have the same words of a given length n), which are not open.

Credit: @cenyejinxi
-/

namespace OMA.S_unambiguous_cfg_equivalence

/-- An encoded symbol: `Sum.inl t` is the terminal `t`, `Sum.inr A` is the nonterminal `A`. -/
abbrev EncSym : Type := ℕ ⊕ ℕ

/-- An encoded rule `(A, α)`, standing for the rule `A → α`. -/
abbrev EncRule : Type := ℕ × List EncSym

/-- An encoded context-free grammar `(S, rules)`: the start nonterminal `S` and its rules. -/
abbrev EncCFG : Type := ℕ × List EncRule

/-- The Mathlib symbol that an encoded symbol stands for. -/
def toSymbol : EncSym → Symbol ℕ ℕ
  | Sum.inl t => Symbol.terminal t
  | Sum.inr A => Symbol.nonterminal A

/-- The Mathlib rule that an encoded rule stands for. -/
def toRule (r : EncRule) : ContextFreeRule ℕ ℕ where
  input := r.1
  output := r.2.map toSymbol

/-- The grammar that an encoding stands for, as a Mathlib `ContextFreeGrammar` with terminals
and nonterminals in `ℕ`; its rules are the listed ones (a rule listed twice counts once). -/
abbrev toGrammar (G : EncCFG) : ContextFreeGrammar ℕ where
  NT := ℕ
  initial := G.1
  rules := (G.2.map toRule).toFinset

/-- `LeftmostRewrites r u v`: the leftmost nonterminal of `u` (all symbols before it are
terminals) is the input of `r`, and `v` is `u` with that occurrence replaced by the output
of `r`. -/
def LeftmostRewrites {T N : Type*} (r : ContextFreeRule T N) (u v : List (Symbol T N)) :
    Prop :=
  ∃ (p : List T) (s : List (Symbol T N)),
    u = p.map Symbol.terminal ++ Symbol.nonterminal r.input :: s ∧
    v = p.map Symbol.terminal ++ r.output ++ s

/-- `IsLeftmostDerivation g d u v`: the rules of the list `d`, all of them rules of `g`, applied
one after another, each to the leftmost nonterminal, turn `u` into `v`. -/
def IsLeftmostDerivation {T : Type*} (g : ContextFreeGrammar T) :
    List (ContextFreeRule T g.NT) → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | [], u, v => u = v
  | r :: d, u, v => r ∈ g.rules ∧ ∃ m, LeftmostRewrites r u m ∧ IsLeftmostDerivation g d m v

/-- `g` is unambiguous: no word has two different leftmost derivations from the initial
nonterminal (equivalently, no word has two parse trees). -/
def IsUnambiguous {T : Type*} (g : ContextFreeGrammar T) : Prop :=
  ∀ (w : List T) (d₁ d₂ : List (ContextFreeRule T g.NT)),
    IsLeftmostDerivation g d₁ [Symbol.nonterminal g.initial] (w.map Symbol.terminal) →
    IsLeftmostDerivation g d₂ [Symbol.nonterminal g.initial] (w.map Symbol.terminal) →
    d₁ = d₂

/-- There is an algorithm that halts on every pair of unambiguous context-free grammars and tells
whether they generate the same language (on other pairs it may do anything). -/
theorem main :
    ∃ f : EncCFG × EncCFG →. Bool, Partrec f ∧
      ∀ G₁ G₂ : EncCFG,
        IsUnambiguous (toGrammar G₁) → IsUnambiguous (toGrammar G₂) →
        ∃ b ∈ f (G₁, G₂),
          (b = true ↔ (toGrammar G₁).language = (toGrammar G₂).language) := by
  sorry

end OMA.S_unambiguous_cfg_equivalence

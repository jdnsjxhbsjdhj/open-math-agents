import Mathlib

/-!
# Open induction with exponentiation carries the theory of concatenation

Source: https://mathoverflow.net/questions/444978
Credit: @Kay0k1

The post asks what remains provable when open induction is augmented with a total exponential
function, and, as a bonus, whether such a theory can treat the coding of strings by integers that
the core theorems of mathematical logic use. The theorem answers the bonus question. Let M be any
discretely ordered commutative semiring with a function E such that E(0) = 1 and
E(x+1) = 2 E(x), with induction for the quantifier-free formulas with parameters in the language
with E. Positive elements are read as binary strings, by deleting the leading digit one. Then the
length is definable, concatenation is total, and all axioms of the theory of concatenation hold:
associativity, the empty string, the editor axiom, and two different indecomposable letters. Also
each string can be cut at every position and each nonempty string ends in one of the two letters.
The question whether such a theory has computable nonstandard models is not treated.
-/

namespace OMA.S_mo_444978

universe u

/-- The unary functions given by terms with parameters over `0, 1, +, *, E`. -/
inductive IsTerm {M : Type u} [CommSemiring M] (E : M → M) : (M → M) → Prop
  | var : IsTerm E (fun x => x)
  | param (a : M) : IsTerm E (fun _ => a)
  | add {s t : M → M} : IsTerm E s → IsTerm E t → IsTerm E (fun x => s x + t x)
  | mul {s t : M → M} : IsTerm E s → IsTerm E t → IsTerm E (fun x => s x * t x)
  | exp {s : M → M} : IsTerm E s → IsTerm E (fun x => E (s x))

/-- The properties given by quantifier-free formulas with parameters. -/
inductive IsOpenFormula {M : Type u} [CommSemiring M] [LinearOrder M] (E : M → M) :
    (M → Prop) → Prop
  | eq {s t : M → M} : IsTerm E s → IsTerm E t → IsOpenFormula E (fun x => s x = t x)
  | le {s t : M → M} : IsTerm E s → IsTerm E t → IsOpenFormula E (fun x => s x ≤ t x)
  | not {P : M → Prop} : IsOpenFormula E P → IsOpenFormula E (fun x => ¬ P x)
  | and {P Q : M → Prop} : IsOpenFormula E P → IsOpenFormula E Q →
      IsOpenFormula E (fun x => P x ∧ Q x)

/-- `M` with `E` is a model of open induction with exponentiation. -/
structure IOpenExp (M : Type u) [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
    (E : M → M) : Prop where
  nonneg : ∀ a : M, 0 ≤ a
  discrete : ∀ a : M, 0 < a → 1 ≤ a
  sub : ∀ a b : M, a ≤ b → ∃ c, a + c = b
  exp_zero : E 0 = 1
  exp_succ : ∀ a, E (a + 1) = 2 * E a
  induction : ∀ P : M → Prop, IsOpenFormula E P → P 0 → (∀ x, P x → P (x + 1)) → ∀ x, P x

theorem main : ∀ (M : Type u) [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
    (E : M → M), IOpenExp M E →
    (∀ a b, E (a + b) = E a * E b) ∧ (∀ a, a < E a) ∧
    ∃ (len : M → M) (cat : M → M → M),
      -- the length is the integer part of the binary logarithm
      (∀ a, 0 < a → E (len a) ≤ a ∧ a < E (len a + 1)) ∧
      -- delete the leading digit of `b`, and write the remaining digits after those of `a`
      (∀ a b, 0 < a → 0 < b → 0 < cat a b ∧ cat a b + E (len b) = a * E (len b) + b) ∧
      (∀ a b, 0 < a → 0 < b → len (cat a b) = len a + len b) ∧
      -- the empty string
      (∀ a, 0 < a → cat 1 a = a ∧ cat a 1 = a) ∧
      -- associativity
      (∀ a b c, 0 < a → 0 < b → 0 < c → cat (cat a b) c = cat a (cat b c)) ∧
      -- the editor axiom
      (∀ a b c d, 0 < a → 0 < b → 0 < c → 0 < d → cat a b = cat c d →
        ∃ w, 0 < w ∧ ((cat a w = c ∧ cat w d = b) ∨ (cat c w = a ∧ cat w b = d))) ∧
      -- the two letters
      ((2 : M) ≠ 3 ∧ (2 : M) ≠ 1 ∧ (3 : M) ≠ 1 ∧
        ∀ a b, 0 < a → 0 < b → (cat a b = 2 ∨ cat a b = 3) → a = 1 ∨ b = 1) ∧
      -- every nonempty string ends in a letter
      (∀ a, 0 < a → a = 1 ∨ ∃ b, 0 < b ∧ (a = cat b 2 ∨ a = cat b 3)) ∧
      -- every string can be cut at every position, in one way
      (∀ a i j, 0 < a → i + j = len a →
        ∃! p : M × M, 0 < p.1 ∧ 0 < p.2 ∧ len p.1 = i ∧ len p.2 = j ∧ cat p.1 p.2 = a) := by
  sorry

end OMA.S_mo_444978

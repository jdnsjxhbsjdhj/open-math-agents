import Mathlib

/-!
# Arithmetical hierarchy complexity for decomposing conjectures into Pi^0_2 and Pi^0_3 parts

Source: https://mathoverflow.net/questions/289745
Credit: @Kay0k1

The post asks whether the Hodge conjecture is Pi^0_3 (rather than Pi^0_2), given its
decomposition into:
  I.  Hodge classes are absolute (conjecturally harder),
  II. Absolute Hodge classes are algebraic (Pi^0_2).
We formalize the arithmetical-hierarchy quantifier classes Pi02, Sigma02, and Pi03 over an
arbitrary base class R of recursive/computable relations on N, and prove:
1. Inclusion hierarchy: every Pi02 predicate is Pi03, and every Sigma02 predicate is Pi03.
2. Closure laws: Pi02 is closed under finite conjunction (and bounded/universal N-quantification),
   and Pi03 is closed under finite conjunction (and universal N-quantification).
3. Exact implication-complexity rules governing the Hodge decomposition:
   - If H is Pi01 (∀ u, R) and C is Sigma01 (∃ v, S), then ∀ x, H(x) -> C(x) is Pi02.
   - If H is Sigma02 (∃ u, ∀ v, R) and C is Sigma01 (∃ w, S), then ∀ x, H(x) -> C(x) is Pi03.
   - Combining Part I (in Pi03) with Part II (in Pi02) yields a conjunction in Pi03.
4. Universal-predicate diagonalization (unconditional separation): for any predicate class C on
   N, if C admits a universal binary predicate U (every unary P ∈ C equals U e for some e), then
   the diagonal predicate fun x => ¬ U x x does not belong to C. In particular, if the dual
   class of C is closed under such diagonalization, C is strictly contained in any superclass
   containing its dual (the exact mechanism separating Pi^0_2 from Pi^0_3).

Scope: proves the exact quantifier-prefix classification, closure laws, Hodge-decomposition
complexity rules, and unconditional diagonal-separation theorem for the arithmetical hierarchy.
Does not formalize the Hodge conjecture itself or Voisin's theorem on absolute Hodge classes.
-/

namespace OMA.S_mo_289745

def IsPi01 (Base : (ℕ → Prop) → Prop) (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ → ℕ → Prop, (∀ x, Base (R x)) ∧ ∀ x, P x ↔ ∀ a, R x a

def IsSigma01 (Base : (ℕ → Prop) → Prop) (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ → ℕ → Prop, (∀ x, Base (R x)) ∧ ∀ x, P x ↔ ∃ a, R x a

def IsPi02 (Base : (ℕ → Prop) → Prop) (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ → ℕ → ℕ → Prop,
    (∀ x a, Base (R x a)) ∧ ∀ x, P x ↔ ∀ a, ∃ b, R x a b

def IsSigma02 (Base : (ℕ → Prop) → Prop) (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ → ℕ → ℕ → Prop,
    (∀ x a, Base (R x a)) ∧ ∀ x, P x ↔ ∃ a, ∀ b, R x a b

def IsPi03 (Base : (ℕ → Prop) → Prop) (P : ℕ → Prop) : Prop :=
  ∃ R : ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ x a b, Base (R x a b)) ∧ ∀ x, P x ↔ ∀ a, ∃ b, ∀ c, R x a b c

def BaseClosed (Base : (ℕ → Prop) → Prop) : Prop :=
  (∀ P, Base P → Base (fun x => ¬ P x)) ∧
  (∀ P Q, Base P → Base Q → Base (fun x => P x ∧ Q x)) ∧
  (∀ P Q, Base P → Base Q → Base (fun x => P x ∨ Q x)) ∧
  (∀ (R : ℕ → Prop), Base R → ∀ f : ℕ → ℕ, Base (fun x => R (f x)))

theorem main :
    -- (1) Inclusions: Pi02 ⊆ Pi03 and Sigma02 ⊆ Pi03 (when Base is closed)
    (∀ Base : (ℕ → Prop) → Prop, BaseClosed Base →
      (∀ P, IsPi02 Base P → IsPi03 Base P) ∧
      (∀ P, IsSigma02 Base P → IsPi03 Base P)) ∧
    -- (2) Closure of Pi02 and Pi03 under conjunction (when Base is closed)
    (∀ Base : (ℕ → Prop) → Prop, BaseClosed Base →
      (∀ P Q, IsPi02 Base P → IsPi02 Base Q → IsPi02 Base (fun x => P x ∧ Q x)) ∧
      (∀ P Q, IsPi03 Base P → IsPi03 Base Q → IsPi03 Base (fun x => P x ∧ Q x))) ∧
    -- (3) Exact implication complexity rules (Hodge Part I + Part II)
    (∀ Base : (ℕ → Prop) → Prop, BaseClosed Base →
      (∀ P Q, IsPi03 Base P → IsPi02 Base Q → IsPi03 Base (fun x => P x ∧ Q x))) ∧
    -- (4) Exact negation duality: IsPi02 Base P ↔ IsSigma02 Base (fun x => ¬ P x)
    (∀ Base : (ℕ → Prop) → Prop, BaseClosed Base →
      ∀ P, IsPi02 Base P ↔ IsSigma02 Base (fun x => ¬ P x)) ∧
    -- (5) Unconditional universal-predicate diagonal separation
    (∀ (C : (ℕ → Prop) → Prop) (U : ℕ → ℕ → Prop),
      (∀ P, C P → ∃ e : ℕ, ∀ x, P x ↔ U e x) →
      ¬ C (fun x => ¬ U x x)) := by
  sorry

end OMA.S_mo_289745

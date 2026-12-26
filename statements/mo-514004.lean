import Mathlib

/-!
# Does the lattice of enumerable sets modulo finite difference determine a model of IΣ₁?

Source: https://mathoverflow.net/questions/514004
Credit: @bUbUsHeD

Both computable enumerability and almost inclusion are interpreted inside the respective
model of arithmetic. In particular the bound beyond which containment holds is an element
of that model.
-/

namespace OMA.S_mo_514004

/-- In the language of arithmetic, terms in `n` variables evaluate as polynomials with
natural-number coefficients. -/
abbrev Term (n : ℕ) := MvPolynomial (Fin n) ℕ

/-- Bounded arithmetic formulas. Negation and conjunction give all Boolean connectives.
In a bounded quantifier the bound only uses the previously available variables. -/
inductive Bounded : ℕ → Type where
  | equal {n} (s t : Term n) : Bounded n
  | less {n} (s t : Term n) : Bounded n
  | neg {n} (p : Bounded n) : Bounded n
  | conj {n} (p q : Bounded n) : Bounded n
  | exLt {n} (bound : Term n) (p : Bounded (n + 1)) : Bounded n

variable {M : Type*} [CommSemiring M] [LinearOrder M]

def Bounded.Holds : {n : ℕ} → Bounded n → (Fin n → M) → Prop
  | _, .equal s t, v => MvPolynomial.eval₂Hom (Nat.castRingHom M) v s =
      MvPolynomial.eval₂Hom (Nat.castRingHom M) v t
  | _, .less s t, v => MvPolynomial.eval₂Hom (Nat.castRingHom M) v s <
      MvPolynomial.eval₂Hom (Nat.castRingHom M) v t
  | _, .neg p, v => ¬ p.Holds v
  | _, .conj p q, v => p.Holds v ∧ q.Holds v
  | _, .exLt bound p, v => ∃ x < MvPolynomial.eval₂Hom (Nat.castRingHom M) v bound,
      p.Holds (Fin.cons x v)

/-- A Σ₁ formula has a finite block of existential quantifiers and a bounded matrix. -/
inductive SigmaOne : ℕ → Type where
  | bounded {n} (p : Bounded n) : SigmaOne n
  | ex {n} (p : SigmaOne (n + 1)) : SigmaOne n

def SigmaOne.Holds : {n : ℕ} → SigmaOne n → (Fin n → M) → Prop
  | _, .bounded p, v => p.Holds v
  | _, .ex p, v => ∃ x, p.Holds (Fin.cons x v)

/-- Nonnegative discretely ordered arithmetic with Σ₁ induction, including parameters. -/
def IsISigmaOne (M : Type*) [CommSemiring M] [LinearOrder M] : Prop :=
  (∀ x : M, 0 ≤ x) ∧ (∀ x y : M, x < y ↔ ∃ z : M, x + z + 1 = y) ∧
  ∀ (n : ℕ) (p : SigmaOne (n + 1)) (v : Fin n → M),
    p.Holds (Fin.cons 0 v) →
    (∀ x : M, p.Holds (Fin.cons x v) → p.Holds (Fin.cons (x + 1) v)) →
    ∀ x : M, p.Holds (Fin.cons x v)

/-- Internally computably enumerable sets are Σ₁ definable with model parameters. -/
structure Enumerable (M : Type*) [CommSemiring M] [LinearOrder M] where
  carrier : Set M
  definable : ∃ (n : ℕ) (p : SigmaOne (n + 1)) (v : Fin n → M),
    ∀ x, x ∈ carrier ↔ p.Holds (Fin.cons x v)

/-- Inclusion outside a bounded initial segment, as computed in the model. -/
instance : Preorder (Enumerable M) where
  le s t := ∃ b : M, ∀ x, b ≤ x → x ∈ s.carrier → x ∈ t.carrier
  le_refl _ := ⟨0, fun _ _ h => h⟩
  le_trans _ _ _ := by
    rintro ⟨b, hb⟩ ⟨c, hc⟩
    exact ⟨max b c, fun x hx hs =>
      hc x ((le_max_right b c).trans hx) (hb x ((le_max_left b c).trans hx) hs)⟩

/-- The lattice E* is determined by the order of its equivalence classes. -/
abbrev EStar (M : Type*) [CommSemiring M] [LinearOrder M] :=
  Antisymmetrization (Enumerable M) (· ≤ ·)

/-- Isomorphic lattices of internally c.e. sets modulo finite difference determine
isomorphic arithmetic models. The arithmetic order is definable from addition and one. -/
theorem main : ∀ (A : Type*) (B : Type*) [CommSemiring A] [LinearOrder A]
    [CommSemiring B] [LinearOrder B], IsISigmaOne A → IsISigmaOne B →
    Nonempty (EStar A ≃o EStar B) → Nonempty (A ≃+* B) := by
  sorry

end OMA.S_mo_514004

import Mathlib

namespace OMA.S_mo_216391

open Polynomial

/- The free graded commutative differential algebra on the acyclic pair: a in degree 2, b in degree 1, d a = b. An element f(a) + g(a) b is stored as the pair (f, g). -/
abbrev A (R : Type) [CommRing R] := R[X] × R[X]

noncomputable def mul {R : Type} [CommRing R] (u v : A R) : A R := (u.1 * v.1, u.1 * v.2 + u.2 * v.1)

noncomputable def d {R : Type} [CommRing R] (u : A R) : A R := (0, derivative u.1)

/- Every cycle is a constant plus a boundary. -/
def Acyclic (R : Type) [CommRing R] : Prop :=
  ∀ u : A R, d u = 0 → ∃ (c : R) (v : A R), u = (C c, 0) + d v

theorem main :
    ∀ (R : Type) [CommRing R],
      (∀ u v : A R, d (mul u v) = mul (d u) v + mul u (d v)) ∧
      (∀ u : A R, d (d u) = 0) ∧
      (Acyclic R ↔ ∀ n : ℕ, 0 < n → IsUnit (n : R)) ∧
      (∀ p : ℕ, p.Prime → (p : R) = 0 → Nontrivial R →
        d ((X ^ p, 0) : A R) = 0 ∧ ¬ ∃ (c : R) (v : A R), ((X ^ p, 0) : A R) = (C c, 0) + d v) := by
  sorry

end OMA.S_mo_216391

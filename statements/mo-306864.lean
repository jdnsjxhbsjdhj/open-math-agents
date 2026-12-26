import Mathlib

/-!
# Counting principal polarizations: totally positive units modulo squares

Source: https://mathoverflow.net/questions/306864

For a simple abelian variety whose endomorphism ring is a totally real order with trivial Rosati
involution, principal polarizations up to isomorphism are counted by totally positive units
modulo squares of units (H. Lange, cited, not formalized). The statement computes that count for
every real quadratic order Z[sqrt d] and bounds it for any unit group of rank r.
-/

namespace OMA.S_mo_306864

/-- A unit of Z[sqrt d] that is positive under both real embeddings. -/
def IsTotPos {d : ℤ} (u : (Zsqrtd d)ˣ) : Prop :=
  0 < (u.val.re : ℝ) + (u.val.im : ℝ) * Real.sqrt d ∧
  0 < (u.val.re : ℝ) - (u.val.im : ℝ) * Real.sqrt d

/-- The negative Pell equation has a solution. -/
def NegPell (d : ℤ) : Prop := ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1

theorem main :
    (∀ d : ℤ, 0 < d → ¬ IsSquare d →
      (NegPell d → ∀ u : (Zsqrtd d)ˣ, IsTotPos u → ∃ w : (Zsqrtd d)ˣ, u = w ^ 2) ∧
      (¬ NegPell d → ∃ e : (Zsqrtd d)ˣ, IsTotPos e ∧ (¬ ∃ w : (Zsqrtd d)ˣ, e = w ^ 2) ∧
        ∀ u : (Zsqrtd d)ˣ, IsTotPos u →
          (∃ w : (Zsqrtd d)ˣ, u = w ^ 2) ∨ (∃ w : (Zsqrtd d)ˣ, u = w ^ 2 * e))) ∧
    NegPell 2 ∧ ¬ NegPell 3 ∧ ¬ NegPell 34 ∧
    (∀ (U : Type) [CommGroup U] (r : ℕ)
      (_ : U ≃* Multiplicative (ZMod 2) × Multiplicative (Fin r → ℤ))
      (P : Subgroup U), (∀ x : U, x ^ 2 ∈ P) → (∀ x ∈ P, x ^ 2 = 1 → x = 1) →
      Nat.card (P ⧸ ((powMonoidHom 2 : U →* U).range.subgroupOf P)) ≤ 2 ^ r) := by
  sorry

end OMA.S_mo_306864

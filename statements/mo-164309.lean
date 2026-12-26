import Mathlib

/-!
# The unitary plus Hermitian splitting in Donaldson's lemma

Source: https://mathoverflow.net/questions/164309
Credit: @Kay0k1

In Donaldson's lemma a flat connection D on a bundle with Hermitian metric H
is split as D = d_H + Psi, with d_H unitary for H and Psi self-adjoint for H,
and the definition of d_H via the metric agrees with the pullback of the
canonical connection of GL(n,C)/U(n) along the equivariant map. Pointwise
this is the Cartan decomposition gl = u(H) + p(H). main states, for a
positive definite H: every matrix A splits uniquely as S + P with S
H-skew and P H-Hermitian; P = (A + H^-1 A^* H)/2; and the splitting is
natural under a change of frame g (H to g^* H g, A to g^-1 A g), which is
exactly why pulling back gives the same object. Pointwise linear algebra
only; the analytic statements of the lemma are not formalized.
-/

namespace OMA.S_mo_164309

open Matrix
open scoped ComplexOrder

/-- A is skew-adjoint for the Hermitian metric H (H-unitary part). -/
def Skew {n : ℕ} (H A : Matrix (Fin n) (Fin n) ℂ) : Prop := Aᴴ * H + H * A = 0

/-- A is self-adjoint for the Hermitian metric H (H-Hermitian part). -/
def Herm {n : ℕ} (H A : Matrix (Fin n) (Fin n) ℂ) : Prop := Aᴴ * H = H * A

theorem main : ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ), H.PosDef →
    (∀ A : Matrix (Fin n) (Fin n) ℂ, ∃! SP : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
      Skew H SP.1 ∧ Herm H SP.2 ∧ SP.1 + SP.2 = A) ∧
    (∀ A S P : Matrix (Fin n) (Fin n) ℂ, Skew H S → Herm H P → S + P = A →
      P = (1 / 2 : ℂ) • (A + H⁻¹ * Aᴴ * H)) ∧
    (∀ g S P : Matrix (Fin n) (Fin n) ℂ, IsUnit g.det → Skew H S → Herm H P →
      Skew (gᴴ * H * g) (g⁻¹ * S * g) ∧ Herm (gᴴ * H * g) (g⁻¹ * P * g)) := by
  sorry

end OMA.S_mo_164309

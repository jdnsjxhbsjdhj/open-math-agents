import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

-- Step EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3.R1.H2.R1.H1:
-- Exact finite-field density of SL_5(Z/pZ) × SL_5(Z/pZ).
-- Credit: @ordinarybob
-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/761b5cc4b64d24435267b73120817b4982cc53d4/proofs/EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R2.H3.R1.H2.R1.H1.lean
-- Adapted the reduction import and target from the Apache-2.0-licensed source.

/-!
# Finite-field density of `SL_5(ZMod p) × SL_5(ZMod p)`

Using `Matrix.card_GL_field` and the surjective determinant homomorphism
`GL (Fin 5) R →* Rˣ` with kernel `SL (Fin 5) R`,
`|SL_5(ZMod p)| * (p - 1) = ∏_{i < 5} (p^5 - p^i)`. Cancelling `p - 1 ≠ 0` in `ℝ` and squaring
gives `|SL_5(ZMod p) × SL_5(ZMod p)| / p^48 = ((1 - p^-2)(1 - p^-3)(1 - p^-4)(1 - p^-5))^2`.
-/

namespace OMA.P_SL5_ZMod_Density

open Matrix

private lemma card_SL_mul_card_units (R : Type*) [CommRing R] :
    Nat.card (SpecialLinearGroup (Fin 5) R) * Nat.card Rˣ =
      Nat.card (GL (Fin 5) R) := by
  let detHom : GL (Fin 5) R →* Rˣ := Matrix.GeneralLinearGroup.det
  have hdet : ∀ g : GL (Fin 5) R, ((detHom g : Rˣ) : R) = Matrix.det (g : Matrix (Fin 5) (Fin 5) R) :=
    fun _ => rfl
  have hsurj : Function.Surjective detHom := by
    intro u
    let d₁ : Fin 5 → R := fun i => if i = 0 then (u : R) else 1
    let d₂ : Fin 5 → R := fun i => if i = 0 then ((u⁻¹ : Rˣ) : R) else 1
    let g : GL (Fin 5) R :=
      { val := Matrix.diagonal d₁
        inv := Matrix.diagonal d₂
        val_inv := by
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          funext i
          by_cases h : i = 0
          · simp [d₁, d₂, h, Units.mul_inv]
          · simp [d₁, d₂, h]
        inv_val := by
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          funext i
          by_cases h : i = 0
          · simp [d₁, d₂, h, Units.inv_mul]
          · simp [d₁, d₂, h] }
    refine ⟨g, Units.ext ?_⟩
    rw [hdet g]
    show Matrix.det (Matrix.diagonal d₁) = (u : R)
    rw [Matrix.det_diagonal, Fin.prod_univ_five]
    simp [d₁]
  let eKer : SpecialLinearGroup (Fin 5) R ≃ detHom.ker :=
    { toFun := fun A => ⟨SpecialLinearGroup.toGL A, by
        show detHom (SpecialLinearGroup.toGL A) = 1
        apply Units.ext
        rw [hdet]
        exact A.2⟩
      invFun := fun g => ⟨g.1.1, by
        have h : ((detHom g.1 : Rˣ) : R) = 1 := congrArg Units.val g.2
        rwa [hdet] at h⟩
      left_inv := fun A => by
        apply Subtype.ext
        rfl
      right_inv := fun g => by
        apply Subtype.ext
        apply Units.ext
        rfl }
  have hcard_ker : Nat.card (SpecialLinearGroup (Fin 5) R) = Nat.card detHom.ker :=
    Nat.card_congr eKer
  have hcard_quot : Nat.card (GL (Fin 5) R ⧸ detHom.ker) = Nat.card Rˣ :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detHom hsurj).toEquiv
  have hlag := Subgroup.card_mul_index detHom.ker
  rw [Subgroup.index_eq_card] at hlag
  rw [hcard_ker, ← hcard_quot]
  exact hlag

theorem main :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1.H1 := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp_sub_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hmul :
      Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) * Nat.card (ZMod p)ˣ =
        Nat.card (GL (Fin 5) (ZMod p)) :=
    card_SL_mul_card_units (ZMod p)
  have hunits : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  have hgl :
      Nat.card (GL (Fin 5) (ZMod p)) =
        (p ^ 5 - 1) * (p ^ 5 - p) * (p ^ 5 - p ^ 2) * (p ^ 5 - p ^ 3) * (p ^ 5 - p ^ 4) := by
    rw [Matrix.card_GL_field (𝔽 := ZMod p) 5, ZMod.card, Fin.prod_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    rfl
  rw [hunits, hgl] at hmul
  have hmulR :
      (Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) * ((p : ℝ) - 1) =
        ((p : ℝ) ^ 5 - 1) * ((p : ℝ) ^ 5 - (p : ℝ)) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 2) *
          ((p : ℝ) ^ 5 - (p : ℝ) ^ 3) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 4) := by
    have hcast : ((Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) * (p - 1) : ℕ) : ℝ) =
        (((p ^ 5 - 1) * (p ^ 5 - p) * (p ^ 5 - p ^ 2) * (p ^ 5 - p ^ 3) * (p ^ 5 - p ^ 4) : ℕ) : ℝ) :=
      congrArg (Nat.cast (R := ℝ)) hmul
    have hle0 : 1 ≤ p ^ 5 := one_le_pow₀ hp1
    have hle1 : p ≤ p ^ 5 := by
      simpa using Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 5)
    have hle2 : p ^ 2 ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by decide)
    have hle3 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by decide)
    have hle4 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by decide)
    push_cast [Nat.cast_sub hp1, Nat.cast_sub hle0, Nat.cast_sub hle1, Nat.cast_sub hle2,
      Nat.cast_sub hle3, Nat.cast_sub hle4] at hcast
    exact hcast
  have hslR :
      (Nat.card (SpecialLinearGroup (Fin 5) (ZMod p)) : ℝ) =
        (p : ℝ) ^ 4 * ((p : ℝ) ^ 5 - 1) * ((p : ℝ) ^ 5 - (p : ℝ)) *
          ((p : ℝ) ^ 5 - (p : ℝ) ^ 2) * ((p : ℝ) ^ 5 - (p : ℝ) ^ 3) := by
    apply mul_right_cancel₀ hp_sub_ne
    rw [hmulR]
    ring
  rw [Nat.card_prod]
  push_cast
  rw [hslR]
  field_simp [hp_ne]

end OMA.P_SL5_ZMod_Density

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P_SL5_ZMod_Density.main

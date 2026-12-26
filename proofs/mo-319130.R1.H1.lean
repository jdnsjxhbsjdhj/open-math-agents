import OMAReductions.R_mo_319130_R1
import Mathlib

namespace AnnulusWindow

private lemma coord_in_box {c : ℝ} {z : ℤ} (h : ((z : ℝ) - c) ^ 2 ≤ 5) :
    z ∈ Finset.Icc (⌊c⌋ - 3) (⌊c⌋ + 3) := by
  rw [Finset.mem_Icc]
  have habs : -3 < (z : ℝ) - c ∧ (z : ℝ) - c < 3 := by
    constructor <;> nlinarith
  have hfl1 : (⌊c⌋ : ℝ) ≤ c := Int.floor_le c
  have hfl2 : c < (⌊c⌋ : ℝ) + 1 := Int.lt_floor_add_one c
  have hlo : ((⌊c⌋ - 3 : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
  have hhi : (z : ℝ) < ((⌊c⌋ + 4 : ℤ) : ℝ) := by push_cast; linarith
  have hlo_z : ⌊c⌋ - 3 < z := by exact_mod_cast hlo
  have hhi_z : z < ⌊c⌋ + 4 := by exact_mod_cast hhi
  omega

end AnnulusWindow

theorem OMA.solution : OMA.R_mo_319130_R1.H1 := by
  intro R c hR1 hR2
  let B : Finset (ℤ × ℤ) :=
    Finset.Icc (⌊c.1⌋ - 3) (⌊c.1⌋ + 3) ×ˢ Finset.Icc (⌊c.2⌋ - 3) (⌊c.2⌋ + 3)
  have hpi : 1 / Real.pi ≤ 1 := by
    have hp2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsub : {z : ℤ × ℤ | R ^ 2 ≤ ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ∧
      ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ≤ R ^ 2 + 1 / Real.pi} ⊆ (B : Set (ℤ × ℤ)) := by
    intro z hz
    have hsum : ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ≤ 5 := by
      have hRsq : R ^ 2 ≤ 4 := by nlinarith
      linarith [hz.2]
    have hz1 : ((z.1 : ℝ) - c.1) ^ 2 ≤ 5 := by nlinarith [sq_nonneg ((z.2 : ℝ) - c.2)]
    have hz2 : ((z.2 : ℝ) - c.2) ^ 2 ≤ 5 := by nlinarith [sq_nonneg ((z.1 : ℝ) - c.1)]
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨AnnulusWindow.coord_in_box hz1, AnnulusWindow.coord_in_box hz2⟩)
  have hcardB : B.card = 49 := by
    dsimp [B]
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have e1 : ⌊c.1⌋ + 3 + 1 - (⌊c.1⌋ - 3) = 7 := by omega
    have e2 : ⌊c.2⌋ + 3 + 1 - (⌊c.2⌋ - 3) = 7 := by omega
    rw [e1, e2]
    rfl
  calc
    ({z : ℤ × ℤ | R ^ 2 ≤ ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ∧
        ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ≤ R ^ 2 + 1 / Real.pi}.ncard)
      ≤ (B : Set (ℤ × ℤ)).ncard := Set.ncard_le_ncard hsub B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B
    _ ≤ 49 := by omega

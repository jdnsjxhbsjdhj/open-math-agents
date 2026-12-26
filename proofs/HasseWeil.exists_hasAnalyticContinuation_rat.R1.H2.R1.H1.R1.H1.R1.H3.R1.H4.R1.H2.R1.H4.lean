import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Detecting a unipotent by traces

The difference of the unipotent and the identity has square zero.
If every trace is unchanged, the image of this difference supplies
an invariant line, contradicting irreducibility.
-/

namespace MinimalTrace

open scoped Classical
noncomputable section

theorem ml_trans : ∀ (F : Type) [Field F] (G : Type) [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) F),
    (∀ v : Fin 2 → F, v ≠ 0 → ∃ g : G, ∀ z : F, (ρ g).val.mulVec v ≠ z • v) →
    ∀ s : G, ρ s ≠ 1 → ((ρ s).val - 1)^2 = 0 →
      ∃ g : G, (ρ (s*g)).val.trace ≠ (ρ g).val.trace := by
  intro F _ G _ ρ hirr s hs hsq
  by_contra! hall
  let N := (ρ s).val - 1
  have hN : N ≠ 0 := by
    intro he
    apply hs
    apply Units.ext
    exact sub_eq_zero.mp he
  change N ^ 2 = 0 at hsq
  rw [pow_two] at hsq
  have entry (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M i j) hsq
  have h00 := entry 0 0
  have h01 := entry 0 1
  have h11 := entry 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h00 h01 h11
  have htr (g : G) :
      N 0 0 * (ρ g).val 0 0 + N 0 1 * (ρ g).val 1 0 +
        (N 1 0 * (ρ g).val 0 1 + N 1 1 * (ρ g).val 1 1) = 0 := by
    have ht : (N * (ρ g).val).trace = 0 := by
      unfold N
      rw [sub_mul, one_mul, Matrix.trace_sub]
      have he := hall g
      rw [map_mul] at he
      exact sub_eq_zero.mpr he
    simpa only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using ht
  -- The trace equations force a common invariant line.
  by_cases hb : N 0 1 = 0
  · have ha : N 0 0 = 0 := by simpa [hb] using h00
    have hd : N 1 1 = 0 := by simpa [hb] using h11
    have hc : N 1 0 ≠ 0 := by
      intro hc
      apply hN
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
    have hv : (![0, 1] : Fin 2 → F) ≠ 0 := fun he => one_ne_zero (congrFun he 1)
    obtain ⟨g, hg⟩ := hirr _ hv
    have he : N 1 0 * (ρ g).val 0 1 = 0 := by simpa [ha, hb, hd] using htr g
    have hz := (mul_eq_zero.mp he).resolve_left hc
    apply hg ((ρ g).val 1 1)
    funext i
    fin_cases i <;> simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, hz]
  · let v : Fin 2 → F := ![N 0 1, -N 0 0]
    have hv : v ≠ 0 := fun he => hb (congrFun he 0)
    obtain ⟨g, hg⟩ := hirr v hv
    apply hg ((ρ g).val.mulVec v 0 / N 0 1)
    funext i
    fin_cases i
    · change (ρ g).val.mulVec v 0 = (ρ g).val.mulVec v 0 / N 0 1 * N 0 1
      exact (div_mul_cancel₀ _ hb).symm
    · change (ρ g).val.mulVec v 1 = (ρ g).val.mulVec v 0 / N 0 1 * (-N 0 0)
      apply mul_right_cancel₀ hb
      rw [mul_right_comm _ (-N 0 0), div_mul_cancel₀ _ hb]
      simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, v,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (N 0 1) * htr g - ((ρ g).val 0 1) * h00 - ((ρ g).val 1 1) * h01

end

end MinimalTrace

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := MinimalTrace.ml_trans

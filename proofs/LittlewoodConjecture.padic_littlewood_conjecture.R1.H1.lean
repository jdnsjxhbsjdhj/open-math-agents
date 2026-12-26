import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1
import Mathlib

-- Step LittlewoodConjecture.padic_littlewood_conjecture.R1.H1: hypothesis H1 of reduction LittlewoodConjecture.padic_littlewood_conjecture.R1
-- Credit: @ivillar

/-!
If `n ‖n α‖` is frequently below every `ε > 0`, then so is `n |n|_p ‖n α‖` (as `|n|_p ≤ 1`),
and all terms are nonnegative, so the liminf is zero.
-/

open Filter

theorem liminf_zero (u : ℕ → ℝ) (h0 : ∀ n, 0 ≤ u n)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, u n < ε) : liminf u atTop = 0 := by
  have hb : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, fun n => h0 n⟩
  have hc : IsCoboundedUnder (· ≥ ·) atTop u :=
    IsCoboundedUnder.of_frequently_le (a := 1) ((hf 1 one_pos).mono fun n h => h.le)
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact liminf_le_of_frequently_le ((hf ε hε).mono fun n h => h.le) hb
  · exact le_liminf_of_le hc (Eventually.of_forall h0)

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1.H1 := by
  intro α p hp h
  haveI : Fact p.Prime := ⟨hp⟩
  apply liminf_zero
  · intro n
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (by exact_mod_cast padicNorm.nonneg (p := p) (n : ℚ)))
      (distToNearestInt_nonneg _)
  · intro ε hε
    refine (h ε hε).mono fun n hn => lt_of_le_of_lt ?_ hn
    calc
      (n : ℝ) * ((padicNorm p n : ℚ) : ℝ) * distToNearestInt (n * α)
          ≤ (n : ℝ) * 1 * distToNearestInt (n * α) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (by exact_mod_cast padicNorm.of_nat (p := p) n)
            (Nat.cast_nonneg n))
          (distToNearestInt_nonneg _)
      _ = n * distToNearestInt (n * α) := by ring

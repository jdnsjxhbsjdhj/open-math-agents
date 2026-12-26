import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1

-- Step mo-503713.R1.H2.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction mo-503713.R1.H2.R1.H3.R1.H3.R1
-- Credit: @huurou
-- H1 := ∀ (n m : ℕ) (r s : Fin m → ℚ),     (∀ k : ℕ, 1 ≤ k → k < n → ∑ i : Fin m, (r i) ^ k = ∑ i : Fin m, (s i) ^ k) →     ∀ d : ℕ, d < n →       (∏ i : Fin m, (1 - C (r i) * X)).coeff d = (∏ i : Fin m, (1 - C (s i) * X)).coeff d

-- Newton恒等式と定数項の補題は@bigdegenenergyの分割(#366691)を参照する。
open Polynomial Finset PretzelRecipPTE

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n m r s hpower d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    cases d with
    | zero => rw [recip_coeff_zero, recip_coeff_zero]
    | succ d =>
      have hr := newton_coeff_identity m r d
      have hs := newton_coeff_identity m s d
      dsimp only at hr hs
      have hsums :
          ∑ k ∈ Finset.range (d + 1),
            (∏ i : Fin m, (1 - C (r i) * X)).coeff (d - k) *
              (∑ i : Fin m, (r i) ^ (k + 1)) =
          ∑ k ∈ Finset.range (d + 1),
            (∏ i : Fin m, (1 - C (s i) * X)).coeff (d - k) *
              (∑ i : Fin m, (s i) ^ (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [ih (d - k) (by omega) (by omega), hpower (k + 1) (by omega) (by omega)]
      rw [hsums] at hr
      exact mul_left_cancel₀ (by positivity) (add_right_cancel (hr.trans hs.symm))

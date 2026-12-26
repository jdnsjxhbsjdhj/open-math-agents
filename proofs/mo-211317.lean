import OMAStatements.S_mo_211317
import Mathlib

namespace OMA_Helpers

lemma series (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : |x| < 1) :
    HasSum (fun j : ℕ => (2 : ℝ) ^ m / 2 * ((-1) ^ j * (Nat.choose (2 * m - 1 + j) j : ℝ) * x ^ j))
      ((2 : ℝ) ^ m / 2 / (1 + x) ^ (2 * m)) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (2 * m - 1) (r := -x)
    (by simpa using hx)).mul_left ((2 : ℝ) ^ m / 2)
  rw [show 2 * m - 1 + 1 = 2 * m by omega, sub_neg_eq_add, mul_one_div] at h
  refine h.congr_fun ?_ |> fun h => h
  intro j
  rw [neg_pow x j, Nat.add_comm (2 * m - 1) j, Nat.choose_symm_add]
  ring

lemma order (a : ℕ) (N : ℤ) (s : ℚ) (hs : s = 1 ∨ s = -1) :
    (∃ z : ℤ, (N : ℚ) * s = 2 ^ a * z) ↔ (2 : ℤ) ^ a ∣ N := by
  rcases hs with rfl | rfl
  · constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [mul_one] at hz; exact_mod_cast hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, by push_cast; ring⟩
  · constructor
    · rintro ⟨z, hz⟩
      refine ⟨-z, ?_⟩
      have : (N : ℚ) = 2 ^ a * (-z) := by linarith
      exact_mod_cast this
    · rintro ⟨z, rfl⟩
      exact ⟨-z, by push_cast; ring⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_211317.main := by
  refine ⟨fun m hm => ⟨OMA_Helpers.series m hm, ?_⟩, fun k N s hs => ⟨?_, ?_⟩⟩
  · have hc : Filter.Tendsto (fun x : ℝ => (2 : ℝ) ^ m / 2 / (1 + x) ^ (2 * m))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2 ^ (m + 1))) := by
      have h : ContinuousAt (fun x : ℝ => (2 : ℝ) ^ m / 2 / (1 + x) ^ (2 * m)) 1 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
      have e : (2 : ℝ) ^ m / 2 / (1 + 1) ^ (2 * m) = 1 / 2 ^ (m + 1) := by
        rw [one_add_one_eq_two, two_mul, pow_add, pow_succ]
        field_simp
      rw [← e]
      exact h.tendsto.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (OMA_Helpers.series m hm x (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)).tsum_eq.symm
  · rw [← OMA_Helpers.order _ N s hs]
    refine exists_congr fun z => ?_
    rw [← mul_div_assoc, div_eq_iff (by positivity), mul_comm (z : ℚ)]
  · rw [← OMA_Helpers.order _ N s hs]
    refine exists_congr fun z => ?_
    rw [← mul_div_assoc, div_eq_iff (by positivity),
      show (2 : ℚ) * z * 2 ^ (4 * k + 3) = 2 ^ (4 * k + 4) * z by ring]

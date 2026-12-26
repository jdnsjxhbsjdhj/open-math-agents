import OMAReductions.R_Erdos1052_erdos_1052_R13_H3_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R13_H3_R1_H2_R1.H1 := by
  intro R e h
  suffices bound : ∀ (S : Finset ℕ) (k : ℕ), 0 < k →
      (∀ q ∈ S, k < q ∧ 2 ≤ e q) →
      ∏ q ∈ S, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 1 + 1 / (k : ℚ) by
    exact (bound R 4 (by decide) h).trans (by norm_num)
  intro S
  induction S using Finset.induction_on_min with
  | empty =>
    intro k hk _
    rw [prod_empty]
    exact le_add_of_nonneg_right (by positivity)
  | @insert p S hmin ih =>
    intro k hk hs
    obtain ⟨hkp, he⟩ := hs p (mem_insert_self _ _)
    have hp := hk.trans hkp
    have htail := ih p hp fun q hq =>
      ⟨hmin q hq, (hs q (mem_insert_of_mem hq)).2⟩
    rw [prod_insert (show p ∉ S from fun hm => lt_irrefl p (hmin p hm))]
    have hpow : (p : ℚ) ^ 2 ≤ ((p ^ e p : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right hp he
    have hgap : (k : ℚ) + 1 ≤ p := by exact_mod_cast hkp
    calc
      _ ≤ (1 + 1 / (p : ℚ) ^ 2) * (1 + 1 / (p : ℚ)) :=
        mul_le_mul (add_le_add_right (one_div_le_one_div_of_le (by positivity) hpow) _)
          htail (prod_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ _ := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hgap
          (show 0 ≤ (p : ℚ) ^ 2 + p + 1 by positivity)]

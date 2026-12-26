import OMAReductions.R_Erdos1052_erdos_1052_R13_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R13_H2_R1_H2_R1.H1 := by
  intro S e h
  -- Removing the minimum q leaves a product bounded by 1 + 1/q.
  have bound (T : Finset ℕ) (k : ℕ) (hk : 0 < k)
      (ht : ∀ q ∈ T, k < q ∧ 2 ≤ e q) :
      ∏ q ∈ T, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 1 + 1 / (k : ℚ) := by
    induction T using Finset.induction_on_min generalizing k with
    | empty =>
      rw [prod_empty]
      exact le_add_of_nonneg_right (by positivity)
    | insert q T hmin ih =>
      obtain ⟨hlt, he⟩ := ht q (mem_insert_self _ _)
      have hq : 0 < q := by omega
      have tail := ih q hq fun x hx =>
        ⟨hmin x hx, (ht x (mem_insert_of_mem hx)).2⟩
      have fac : 1 + 1 / ((q ^ e q : ℕ) : ℚ) ≤ 1 + 1 / (q : ℚ) ^ 2 :=
        add_le_add_right (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.pow_le_pow_right hq he)) _
      rw [prod_insert (fun hx => (lt_irrefl q) (hmin q hx))]
      refine (mul_le_mul fac tail (prod_nonneg fun _ _ => by positivity)
        (by positivity)).trans ?_
      have gap : (k : ℚ) + 1 ≤ q := by exact_mod_cast hlt
      have kp : 0 < (k : ℚ) := by positivity
      calc
        _ ≤ (1 + 1 / ((k : ℚ) + 1) ^ 2) * (1 + 1 / ((k : ℚ) + 1)) := by
          gcongr
        _ ≤ _ := by
          field_simp
          linarith
  convert bound S 4 (by decide) h using 1 <;> norm_num

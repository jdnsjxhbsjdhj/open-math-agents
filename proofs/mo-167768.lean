import OMAStatements.S_mo_167768

-- Credit: @yhay81

open OMA.S_mo_167768 Finset Real

theorem OMA.solution : type_of% @OMA.S_mo_167768.main := by
  intro n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · intro p hp hsum
    have hpi_le : ∀ i : Fin n, p i ≤ 1 := fun i => by
      have := single_le_sum (fun j _ => (hp j).le) (mem_univ i)
      linarith
    have hSpos : 0 < ∑ i, (p i) ^ 2 := by
      have i0 : Fin n := ⟨0, hn⟩
      exact lt_of_lt_of_le (sq_pos_of_pos (hp i0))
        (single_le_sum (fun j _ => sq_nonneg (p j)) (mem_univ i0))
    have hSle1 : ∑ i, (p i) ^ 2 ≤ 1 := by
      calc
        ∑ i, (p i) ^ 2 ≤ ∑ i, p i := by
          refine sum_le_sum fun i _ => ?_
          nlinarith [hp i, hpi_le i]
        _ = 1 := hsum
    have hSge : (1 : ℝ) / n ≤ ∑ i, (p i) ^ 2 := by
      have hsq : 0 ≤ ∑ i, (p i - 1 / (n : ℝ)) ^ 2 :=
        sum_nonneg fun i _ => sq_nonneg _
      have hexp : ∑ i, (p i - 1 / (n : ℝ)) ^ 2 =
          (∑ i, (p i) ^ 2) - 2 / (n : ℝ) * (∑ i, p i) +
            (n : ℝ) * (1 / (n : ℝ)) ^ 2 := by
        have h1 : ∀ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2 =
            (p i) ^ 2 - 2 / (n : ℝ) * p i + (1 / (n : ℝ)) ^ 2 := fun i => by ring
        simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hexp, hsum] at hsq
      have hsimpl : - (2 / (n : ℝ) * 1) + (n : ℝ) * (1 / (n : ℝ)) ^ 2 = -(1 / (n : ℝ)) := by
        field_simp; ring
      linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold renyi2
      have := log_nonpos hSpos.le hSle1
      linarith
    · unfold renyi2
      have hlog : log ((1 : ℝ) / n) ≤ log (∑ i, (p i) ^ 2) :=
        log_le_log (by positivity) hSge
      rw [one_div, log_inv] at hlog
      linarith
    · unfold renyi2 shannon
      set S := ∑ i, (p i) ^ 2
      have hdiff : ∑ i, p i * log (p i) - log S ≤ 0 := by
        have hrew : ∑ i, p i * log (p i) - log S =
            ∑ i, p i * log (p i / S) := by
          have h1 : log S = ∑ i, p i * log S := by
            rw [← sum_mul, hsum, one_mul]
          rw [h1, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [log_div (hp i).ne' hSpos.ne']
          ring
        rw [hrew]
        calc
          ∑ i, p i * log (p i / S)
              ≤ ∑ i, p i * (p i / S - 1) := by
                refine sum_le_sum fun i _ => ?_
                exact mul_le_mul_of_nonneg_left
                  (log_le_sub_one_of_pos (div_pos (hp i) hSpos)) (hp i).le
          _ = (∑ i, (p i) ^ 2) * S⁻¹ - ∑ i, p i := by
                have h1 : ∀ i : Fin n, p i * (p i / S - 1) = (p i) ^ 2 * S⁻¹ - p i := fun i => by ring
                simp_rw [h1, sum_sub_distrib, ← sum_mul]
          _ = 0 := by
                rw [hsum, mul_inv_cancel₀ hSpos.ne', sub_self]
      linarith
  · unfold renyi2
    have hcalc : ∑ _i : Fin n, ((1 : ℝ) / n) ^ 2 = (n : ℝ)⁻¹ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hcalc, log_inv, neg_neg]

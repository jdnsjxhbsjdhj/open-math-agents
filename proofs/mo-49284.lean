import OMAStatements.S_mo_49284
open OMA.S_mo_49284 in
theorem OMA.solution : type_of% @OMA.S_mo_49284.main := by
  refine ⟨fun M _ deg hmul hzero F => ?_, fun M _ deg h1 hmul L => by induction L <;> simp_all, fun a b ha hb => by simp [ha, hb], fun a b C₁ C₂ ε h1 h2 ha hb n hn => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (C₁ * C₂ * (n:ℝ) ^ ε) fun d hd => ?_).trans_eq (by rw [nsmul_eq_mul]; ring))⟩
  · induction h : deg F using Nat.strong_induction_on generalizing F with
    | _ n ih =>
      by_cases h1 : F = 1
      · exact ⟨[], by simp, by simp [h1]⟩
      by_cases hp : IsPrim F
      · exact ⟨[F], by simpa using hp, by simp⟩
      unfold IsPrim at hp
      push_neg at hp
      obtain ⟨A, B, rfl, hA, hB⟩ := hp h1
      have hA' := mt (hzero A).1 hA
      have hB' := mt (hzero B).1 hB
      rw [hmul] at h
      obtain ⟨L1, p1, e1⟩ := ih _ (by omega) A rfl
      obtain ⟨L2, p2, e2⟩ := ih _ (by omega) B rfl
      exact ⟨L1 ++ L2, fun P hP => (List.mem_append.1 hP).elim (p1 P) (p2 P), by rw [List.prod_append, e1, e2]⟩
  · have hdn := Nat.dvd_of_mem_divisors hd
    have hd1 := Nat.pos_of_mem_divisors hd
    rw [norm_mul]
    calc _ ≤ (C₁ * (d:ℝ)^ε) * (C₂ * ((n/d : ℕ):ℝ)^ε) :=
          mul_le_mul (ha d hd1) (hb _ (Nat.div_pos (Nat.le_of_dvd hn hdn) hd1)) (norm_nonneg _) (mul_nonneg h1 (by positivity))
      _ = _ := by
          rw [← (by exact_mod_cast Nat.mul_div_cancel' hdn : (d:ℝ) * ((n / d : ℕ) : ℝ) = n), Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring

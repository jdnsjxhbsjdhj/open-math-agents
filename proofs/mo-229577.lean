import OMAStatements.S_mo_229577
section
open OMA.S_mo_229577

lemma cau (a b : ℕ) (f g : ℕ → ℤ) (hf : ∀ i, a < i → f i = 0) (hg : ∀ j, b < j → g j = 0) :
    ∑ k ∈ Finset.range (a+b+1), ∑ i ∈ Finset.range (k+1), f i * g (k-i)
      = (∑ i ∈ Finset.range (a+1), f i) * ∑ j ∈ Finset.range (b+1), g j := by
  rw [Finset.sum_range_diag_flip _ fun i j => f i * g j, Finset.sum_mul,
    ← Finset.sum_subset (Finset.range_subset_range.2 (by omega : a+1 ≤ a+b+1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_subset (Finset.range_subset_range.2 (by simp at hi; omega))
      fun j _ hj => by simp at hj; simp [hg j (by omega)]).symm
  · exact fun i _ hi => by simp at hi; simp [hf i (by omega)]

lemma cp (n m : ℕ) (h : m ≤ n) : eulerPoly (2*m) (bCP n) = (m:ℤ)+1 := by
  unfold eulerPoly bCP
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add_one, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega),
      if_neg (by omega), if_pos (by omega)]
    simp [pow_succ, pow_mul]

theorem OMA.solution : type_of% @OMA.S_mo_229577.main := by
  refine ⟨?A, ?_, fun n hn => ?_, ?_⟩
  · exact fun n r bX bM k => ⟨by simp [blowupBetti], fun h => le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ => by split <;> simp [h]), fun _ hn =>
      or_iff_not_imp_right.2 fun h => by
      push Not at h
      unfold eulerPoly blowupBetti
      rw [← Nat.card_Ico 1 r, ← nsmul_eq_mul, ← Finset.sum_const]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_Ico.1 hj
      rw [show 2*n+1 = 2*j + (2*n+1-2*j) by omega, Finset.sum_range_add, Finset.sum_eq_zero fun k hk => by
        rw [if_neg (by simp at hk; omega), mul_zero], zero_add]
      simp [pow_add, pow_mul]
      exact (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k hk hk' => by
        simp at hk hk'; simp [h j hj k (by omega) (by omega)]).symm⟩
  · refine fun a b bX bF hX hF => ⟨?_, cau a b bX bF hX hF⟩
    unfold eulerPoly cauchyBetti
    rw [← cau a b (fun i => (-1:ℤ)^i * bX i) (fun i => (-1:ℤ)^i * bF i)
      (fun i hi => by simp [hX i hi]) fun i hi => by simp [hF i hi]]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by simp at hi; omega)]
  · have h1 := cp n n le_rfl
    have h2 : eulerPoly (2 * n) (blowupBetti (bCP n) bPt n) = n + 1 + (n - 1) := by
      rw [((?A n n (bCP n) bPt 0).2.2 (by omega) le_rfl).resolve_right
        fun ⟨_, _, i, hi, _, h⟩ => h (by cases i; omega; rfl), h1,
        show eulerPoly (2 * (n - n)) bPt = 1 by simp [eulerPoly, bPt]]
      omega
    refine ⟨h2, h1, by rw [h1, h2]; rintro ⟨c, hc⟩; rcases le_or_gt c 1 with h | h <;> nlinarith, ?_⟩
    rw [h2, show eulerPoly 2 (bCP 1) = 2 from cp 1 1 le_rfl, cp (n-1) (n-1) le_rfl]
    omega
  · refine fun bF => ⟨by decide, by decide, by decide, fun hF h => ?_⟩
    have := hF 4
    have := h 0
    have := h 2
    have := h 4
    simp [cauchyBetti, blowupBetti, Finset.sum_range_succ, bCP, bPt] at *
    omega

end

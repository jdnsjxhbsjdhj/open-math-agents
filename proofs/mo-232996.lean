import OMAStatements.S_mo_232996

open OMA.S_mo_232996

private lemma vandermonde_sum (m n k : ℕ) (hk : k ≤ m + n) :
    ∑ i ∈ Finset.range (k + 1),
      (if i ≤ m ∧ k - i ≤ n then Nat.choose k i * Nat.choose (m + n - k) (m - i) else 0) =
    Nat.choose (m + n) m := by
  have h1 := Nat.add_choose_eq k (m + n - k) m
  rw [Nat.add_sub_cancel' hk] at h1
  rw [h1]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose k a * Nat.choose (m + n - k) b)]
  have hL : ∑ i ∈ Finset.range (k + 1),
      (if i ≤ m ∧ k - i ≤ n then Nat.choose k i * Nat.choose (m + n - k) (m - i) else 0) =
      ∑ i ∈ Finset.range (m + k + 1),
      (if i ≤ m ∧ k - i ≤ n then Nat.choose k i * Nat.choose (m + n - k) (m - i) else 0) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i hi hni
    simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hi hni
    split_ifs with h
    · rw [Nat.choose_eq_zero_of_lt hni, zero_mul]
    · rfl
  have hR : ∑ i ∈ Finset.range (m + 1), Nat.choose k i * Nat.choose (m + n - k) (m - i) =
      ∑ i ∈ Finset.range (m + k + 1),
      (if i ≤ m ∧ k - i ≤ n then Nat.choose k i * Nat.choose (m + n - k) (m - i) else 0) := by
    have hR0 : ∑ i ∈ Finset.range (m + 1), Nat.choose k i * Nat.choose (m + n - k) (m - i) =
        ∑ i ∈ Finset.range (m + 1),
        (if i ≤ m ∧ k - i ≤ n then Nat.choose k i * Nat.choose (m + n - k) (m - i) else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range, Nat.lt_succ_iff] at hi
      split_ifs with h
      · rfl
      · have hgt : m + n - k < m - i := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
    rw [hR0]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i hi hni
    simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hi hni
    rw [if_neg (by omega)]
  exact hL.trans hR.symm

theorem OMA.solution : type_of% @OMA.S_mo_232996.main := by
  intro R _ γ δ hγ hδ
  refine ⟨⟨hγ.zero, hγ.mul⟩, ?_, ?_, ?_⟩
  · intro n
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i ∈ Finset.range (n + 1),
        (if i = 1 then (1 : R) else 0) * (if n - i = 0 then (1 : R) else 0)) =
        if n = 1 then (1 : R) else 0 := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [Finset.sum_eq_single 1]
        · by_cases hn1 : n = 1
          · subst hn1; simp
          · simp [hn1]; omega
        · intro b _ hb; simp [hb]
        · intro h; simp only [Finset.mem_range, not_lt] at h; omega
    have h2 : (∑ i ∈ Finset.range (n + 1),
        (if i = 0 then (1 : R) else 0) * (if n - i = 1 then (1 : R) else 0)) =
        if n = 1 then (1 : R) else 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; simp at h
    rw [h1, h2]
    by_cases hn : n = 1
    · subst hn; norm_num
    · simp [hn]
  · refine ⟨by simp [pdAdd, hγ.zero, hδ.zero], ?_⟩
    intro m n
    simp only [pdAdd]
    rw [Finset.sum_mul_sum]
    have hrew : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (n + 1),
        (γ i * δ (m - i)) * (γ j * δ (n - j)) =
          ((Nat.choose (i + j) i * Nat.choose (m + n - (i + j)) (m - i) : ℕ) : R) *
          (γ (i + j) * δ (m + n - (i + j))) := by
      intro i hi j hj
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m - i + (n - j) = m + n - (i + j) := by omega
      calc (γ i * δ (m - i)) * (γ j * δ (n - j))
          = (γ i * γ j) * (δ (m - i) * δ (n - j)) := by ring
        _ = ((Nat.choose (i + j) i : R) * γ (i + j)) *
            ((Nat.choose (m - i + (n - j)) (m - i) : R) * δ (m - i + (n - j))) := by
              rw [hγ.mul, hδ.mul]
        _ = ((Nat.choose (i + j) i * Nat.choose (m + n - (i + j)) (m - i) : ℕ) : R) *
            (γ (i + j) * δ (m + n - (i + j))) := by
              rw [hsub]; push_cast; ring
    have hL : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        (γ i * δ (m - i)) * (γ j * δ (n - j)) =
        ∑ k ∈ Finset.range (m + n + 1),
          (∑ i ∈ Finset.range (k + 1),
            if i ≤ m ∧ k - i ≤ n then
              ((Nat.choose k i * Nat.choose (m + n - k) (m - i) : ℕ) : R)
            else 0) * (γ k * δ (m + n - k)) := by
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hrew i hi j hj]
      rw [← Finset.sum_product']
      let S := Finset.range (m + 1) ×ˢ Finset.range (n + 1)
      let T := (Finset.range (m + n + 1)).sigma (fun k => Finset.range (k + 1))
      have hT : ∑ k ∈ Finset.range (m + n + 1),
          (∑ i ∈ Finset.range (k + 1),
            if i ≤ m ∧ k - i ≤ n then
              ((Nat.choose k i * Nat.choose (m + n - k) (m - i) : ℕ) : R)
            else 0) * (γ k * δ (m + n - k)) =
          ∑ x ∈ T.filter (fun x => x.2 ≤ m ∧ x.1 - x.2 ≤ n),
            ((Nat.choose x.1 x.2 * Nat.choose (m + n - x.1) (m - x.2) : ℕ) : R) *
              (γ x.1 * δ (m + n - x.1)) := by
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_filter, Finset.sum_sigma]
      rw [hT]
      refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
          Finset.mem_sigma] at hp ⊢
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · intro p₁ _ p₂ _ h
        have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
        have h2 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
        ext <;> omega
      · intro x hx
        simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
          Finset.mem_sigma] at hx ⊢
        refine ⟨(x.2, x.1 - x.2), ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · intro p _
        simp
    rw [hL]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hv := vandermonde_sum m n k hk'
    have hcast : (∑ i ∈ Finset.range (k + 1),
        if i ≤ m ∧ k - i ≤ n then
          ((Nat.choose k i * Nat.choose (m + n - k) (m - i) : ℕ) : R)
        else 0) = (Nat.choose (m + n) m : R) := by
      rw [← hv, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hcast]
  · intro N hN i j hij
    rw [hγ.mul, hN (i + j) hij, mul_zero]

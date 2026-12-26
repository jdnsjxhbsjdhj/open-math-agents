import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R2

-- Shorter proof of Erdos1029.erdos_1029.R1.H2.R2.H1 via direct contradiction on expectation and Finset.image hitting set
-- Credit: @alpofreely

open Finset in
theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R2.H1 := by
  classical
  intro N k n H q hk hq h1 c hn
  let ρ (W : Finset (Fin N)) : ℝ := q ^ W.card * (1 - q) ^ (N - W.card)
  have p : ∀ W, 0 ≤ ρ W := fun W => mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.mpr h1) _)
  have F : ∀ S : Finset (Fin N), ∑ W, (if S ⊆ W then ρ W else 0) = q ^ S.card := fun S => by
    have h := prod_add (fun _ : Fin N => q) (fun i => if i ∈ S then (0 : ℝ) else 1 - q) univ
    rw [powerset_univ] at h
    have e : ∀ i : Fin N, q + (if i ∈ S then (0 : ℝ) else 1 - q) = if i ∈ S then q else 1 := by
      intro i; split_ifs <;> ring
    simp_rw [e] at h
    rw [prod_ite_mem, univ_inter, prod_const] at h
    rw [h]
    refine sum_congr rfl fun W _ => ?_
    rw [prod_const]
    split_ifs with a
    · rw [prod_congr rfl fun i hi => if_neg fun hs => (mem_sdiff.mp hi).2 (a hs),
        prod_const, card_univ_sdiff, Fintype.card_fin]
    · obtain ⟨i, b, d⟩ := not_subset.mp a
      exact (mul_eq_zero_of_right _ (prod_eq_zero (i := i) (by simp [d]) (by simp [b]))).symm
  have A : ∑ W, ρ W = 1 := by simpa using F ∅
  have B : ∑ W, ρ W * (W.card : ℝ) = N * q := by
    calc ∑ W, ρ W * (W.card : ℝ)
        = ∑ W, ∑ i : Fin N, if ({i} : Finset (Fin N)) ⊆ W then ρ W else 0 := sum_congr rfl fun W _ => by
            simp only [singleton_subset_iff, ← sum_filter, filter_mem_eq_inter, univ_inter,
              sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ i : Fin N, q ^ ({i} : Finset (Fin N)).card := by rw [sum_comm]; exact sum_congr rfl fun i _ => F {i}
      _ = N * q := by simp
  have C : ∑ W, ρ W * ((H.filter (· ⊆ W)).card : ℝ) = H.card * q ^ k := by
    calc ∑ W, ρ W * ((H.filter (· ⊆ W)).card : ℝ)
        = ∑ W, ∑ S ∈ H, if S ⊆ W then ρ W else 0 := sum_congr rfl fun W _ => by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ S ∈ H, q ^ k := by rw [sum_comm]; exact sum_congr rfl fun S h => by rw [F S, c S h]
      _ = H.card * q ^ k := by rw [sum_const, nsmul_eq_mul]
  have E : ∃ W : Finset (Fin N), (n : ℝ) ≤ W.card - ((H.filter (· ⊆ W)).card : ℝ) := by
    by_contra! h
    have t : ∑ W, ρ W * (W.card - ((H.filter (· ⊆ W)).card : ℝ)) < ∑ W, ρ W * (n : ℝ) := by
      have u : ∃ W, 0 < ρ W := by
        by_contra! z
        have : ∑ W, ρ W ≤ 0 := sum_nonpos fun W _ => z W
        linarith
      obtain ⟨W, w⟩ := u
      exact sum_lt_sum (fun W _ => mul_le_mul_of_nonneg_left (h W).le (p W))
        ⟨W, mem_univ _, mul_lt_mul_of_pos_left (h W) w⟩
    simp_rw [mul_sub] at t
    rw [sum_sub_distrib, B, C, ← sum_mul, A, one_mul] at t
    exact hn.not_gt t
  obtain ⟨W, w⟩ := E
  let L := H.filter (· ⊆ W)
  have e : ∀ S ∈ H, S.Nonempty := fun S h => card_pos.mp (by rw [c S h]; omega)
  let D := L.attach.image fun S => (e S.1 (mem_filter.mp S.2).1).choose
  have d : D.card ≤ L.card := card_image_le.trans (by rw [card_attach])
  have a : n + L.card ≤ W.card := by exact_mod_cast le_sub_iff_add_le.mp w
  have b : n ≤ (W \ D).card := by have := le_card_sdiff D W; omega
  obtain ⟨T, f, g⟩ := exists_subset_card_eq b
  refine ⟨T, g, fun S h s => ?_⟩
  have l : S ∈ L := mem_filter.mpr ⟨h, s.trans (f.trans sdiff_subset)⟩
  exact (mem_sdiff.mp (f (s (e S h).choose_spec))).2
    (mem_image.mpr ⟨⟨S, l⟩, mem_attach _ _, rfl⟩)

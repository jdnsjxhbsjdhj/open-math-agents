import OMAReductions.R_Erdos388_erdos_388_R1_H2_R2_H3_R1

open Finset

private theorem distance_bound (T : Finset ℕ) (d v : ℕ → ℕ) (n p : ℕ)
    (hd : ∀ i ∈ T, 0 < d i ∧ d i ≤ n)
    (inj : Set.InjOn d ↑T)
    (hv : ∀ i ∈ T, v i ≤ (d i).factorization p) :
    (∑ i ∈ T, v i) ≤ n.factorial.factorization p := by
  let f := fun i => d i - 1
  have hf : Set.InjOn f ↑T := by
    intro i hi j hj he
    apply inj hi hj
    dsimp [f] at he
    have := hd i hi
    have := hd j hj
    omega
  have sub : T.image f ⊆ range n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have := hd i hi
    simp only [mem_range, f]
    omega
  rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply (by simp)]
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_image hf]
  apply sum_le_sum
  intro i hi
  dsimp [f]
  rw [Nat.sub_add_cancel (hd i hi).1]
  exact hv i hi

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H2_R2_H3_R1.H1 := by
  intro m k S cover
  by_cases hk : k = 0
  · simp [hk]
  let I := Icc 1 k
  have ne : I.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  choose a ha hmax using fun p : ℕ =>
    exists_max_image I (fun i => (m+i).factorization p) ne
  let T := I \ S.image a
  have info (i : ℕ) (hi : i ∈ T) : 1 ≤ i ∧ i ≤ k :=
    mem_Icc.mp (mem_sdiff.mp hi).1
  have pos (i : ℕ) (hi : i ∈ T) : m+i ≠ 0 := by
    have := info i hi
    omega
  have card : k - S.card ≤ T.card := by
    have h : I.card = k := by simp [I, Nat.card_Icc]
    have := card_le_card_sdiff_add_card (s := I) (t := S.image a)
    have := card_image_le (s := S) (f := a)
    unfold T
    omega
  calc
    _ ≤ (m+1)^T.card := Nat.pow_le_pow_right (by omega) card
    _ = ∏ _i ∈ T, (m+1) := by rw [prod_const]
    _ ≤ ∏ i ∈ T, (m+i) := prod_le_prod' fun i hi => Nat.add_le_add_left (info i hi).1 _
    _ ≤ k.factorial := by
      apply Nat.le_of_dvd (Nat.factorial_pos _)
      apply (Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.mpr pos)
        (Nat.factorial_ne_zero _)).mp
      intro p hp
      rw [Nat.factorization_prod_apply pos]
      by_cases hs : p ∈ S
      · have ha' := mem_Icc.mp (ha p)
        have diff (i : ℕ) (hi : i ∈ T) : i ≠ a p := by
          rintro rfl
          exact (mem_sdiff.mp hi).2 (mem_image_of_mem a hs)
        let v := fun i => (m+i).factorization p
        have divides (i : ℕ) (hi : i ∈ T) : p ^ v i ∣ m+a p :=
          (hp.pow_dvd_iff_le_factorization (by omega : m+a p ≠ 0)).mpr
            (hmax p i (mem_sdiff.mp hi).1)
        have self (i : ℕ) (hi : i ∈ T) : p ^ v i ∣ m+i :=
          (hp.pow_dvd_iff_le_factorization (pos i hi)).mpr le_rfl
        have bound := (Nat.factorization_prime_le_iff_dvd
          (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          (Nat.factorial_ne_zero _)).mpr
          (Nat.factorial_mul_factorial_dvd_factorial ha'.2) p hp
        rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
          Finsupp.add_apply] at bound
        refine le_trans ?_ bound
        rw [← sum_filter_add_sum_filter_not T (· < a p)]
        apply Nat.add_le_add
        · apply distance_bound _ (fun i => a p - i)
          · simp only [mem_filter]
            grind
          · intro i hi j hj he
            simp only [mem_coe, mem_filter] at hi hj
            dsimp at he
            omega
          · intro i hi
            obtain ⟨hi, hlt⟩ := mem_filter.mp hi
            apply (hp.pow_dvd_iff_le_factorization (by omega)).mp
            rw [show a p - i = m + a p - (m+i) by omega]
            exact Nat.dvd_sub (divides i hi) (self i hi)
        · apply distance_bound _ (fun i => i - a p)
          · simp only [mem_filter]
            grind
          · intro i hi j hj he
            simp only [mem_coe, mem_filter] at hi hj
            dsimp at he
            omega
          · intro i hi
            obtain ⟨hi, hge⟩ := mem_filter.mp hi
            have := diff i hi
            apply (hp.pow_dvd_iff_le_factorization (by omega)).mp
            rw [show i - a p = m + i - (m+a p) by omega]
            exact Nat.dvd_sub (self i hi) (divides i hi)
      · rw [sum_eq_zero]
        · exact Nat.zero_le _
        · intro i hi
          exact Nat.factorization_eq_zero_of_not_dvd fun h =>
            hs (cover i (mem_sdiff.mp hi).1 p hp h)
    _ ≤ k^k := Nat.factorial_le_pow _

import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1_H2_R1.H1 := by
  intro b k hb
  let val (s : Finset ℕ) := ∑ i ∈ s, b ^ i
  have bound (n : ℕ) : val (Finset.range n) < b ^ n := by
    induction n with
    | zero => simp [val]
    | succ n ih =>
      unfold val at *
      rw [Finset.sum_range_succ, pow_succ]
      exact lt_of_lt_of_le (Nat.add_lt_add_right ih _) (by
        simpa [mul_two] using Nat.mul_le_mul_left (b ^ n) hb)
  have small (n : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range n) : val s < b ^ n :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset hs) (bound n)
  have unique (n : ℕ) (s t : Finset ℕ) (hs : s ⊆ Finset.range n)
      (ht : t ⊆ Finset.range n) (he : val s = val t) : s = t := by
    induction n generalizing s t with
    | zero =>
      simp at hs ht
      exact hs.trans ht.symm
    | succ n ih =>
      have lower (u : Finset ℕ) (hu : u ⊆ Finset.range (n + 1)) :
          u.erase n ⊆ Finset.range n := by
        intro i hi
        obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
        have := Finset.mem_range.mp (hu hi)
        exact Finset.mem_range.mpr (by omega)
      have digit (u : Finset ℕ) :
          val u = val (u.erase n) + if n ∈ u then b ^ n else 0 := by
        split
        · exact (Finset.sum_erase_add _ _ (by assumption)).symm
        · simp [Finset.erase_eq_of_notMem ‹n ∉ u›]
      have ls := lower s hs
      have lt := lower t ht
      have bs := small n _ ls
      have bt := small n _ lt
      rw [digit s, digit t] at he
      split_ifs at he with hsn htn htn
      · have eq := ih _ _ ls lt (Nat.add_right_cancel he)
        simpa [Finset.insert_erase hsn, Finset.insert_erase htn] using
          congrArg (fun u : Finset ℕ => insert n u) eq
      · omega
      · omega
      · have eq := ih _ _ ls lt (Nat.add_right_cancel he)
        simpa [Finset.erase_eq_of_notMem hsn, Finset.erase_eq_of_notMem htn] using eq
  constructor
  · rw [Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_range]
    exact fun s hs t ht => unique k s t (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp ht)
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (small k s (Finset.mem_powerset.mp hs))

import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R2.H1 := by
  intro n L s hs hits
  let A := fun m : ℕ => s.filter fun i => n % m = 2 ^ (i + 1) % m
  have count (m d B : ℕ) (cop : Nat.Coprime m 2)
      (period : ∀ k : Fin d, 2 ^ k.val % m = 1 % m → k.val = 0)
      (bound : ∀ i : ℕ, i < L → i / d < B)
      (gap : ∀ i j : ℕ, i / d = j / d → j - i < d) :
      (A m).card ≤ B := by
    have unique (i j : ℕ) (hi : i ∈ A m) (hj : j ∈ A m)
        (eq : i / d = j / d) (le : i ≤ j) : i = j := by
      have h : 2 ^ (i + 1) * 2 ^ (j - i) ≡ 2 ^ (i + 1) * 1 [MOD m] := by
        rw [← pow_add, show i + 1 + (j - i) = j + 1 by omega, mul_one]
        exact (Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hi).2
      have z : j - i = 0 := period ⟨j - i, gap i j eq⟩
        (Nat.ModEq.cancel_left_of_coprime (cop.pow_right _) h)
      omega
    rw [← Finset.card_range B]
    apply Finset.card_le_card_of_injOn (fun i : ℕ => i / d)
    · intro i hi
      exact Finset.mem_range.mpr (bound i (Finset.mem_range.mp (hs (Finset.mem_filter.mp hi).1)))
    · intro i hi j hj eq
      rcases le_total i j with h | h
      · exact unique i j hi hj eq h
      · exact (unique j i hj hi eq.symm h).symm
  have cover : s ⊆ A 9 ∪ A 25 ∪ A 49 := by
    intro i hi
    simp only [Finset.mem_union, A, Finset.mem_filter, hi, true_and, or_assoc]
    exact hits i hi
  refine (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_))
  · exact count 9 6 _ (by decide) (by decide) (by intros; omega) (by intros; omega)
  · exact count 25 20 _ (by decide) (by decide) (by intros; omega) (by intros; omega)
  · exact count 49 21 _ (by decide) (by decide) (by intros; omega) (by intros; omega)

import OMAStatements.S_oeis_a330466

open Finset OMA.S_oeis_a330466

/- The closed form k(a+k) identifies the admissible k directly with the
smaller factors of n. These already lie in range (n+1). -/
theorem OMA.solution : type_of% @OMA.S_oeis_a330466.main := by
  classical
  intro n hn
  have total (a k : ℕ) : partitionTotal a k = k*(a+k) := by
    unfold partitionTotal
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  simp only [rowEntry, ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range, total, Nat.mem_divisors, Nat.le_sqrt]
  constructor
  · rintro ⟨_,a,rfl⟩
    exact ⟨⟨dvd_mul_right _ _,hn.ne'⟩,Nat.mul_le_mul_left _ (Nat.le_add_left _ _)⟩
  · rintro ⟨⟨⟨b,rfl⟩,_⟩,h⟩
    have hk := Nat.pos_of_mul_pos_right hn
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn (dvd_mul_right _ _)),
      b-k,by rw [Nat.sub_add_cancel (Nat.le_of_mul_le_mul_left h hk)]⟩

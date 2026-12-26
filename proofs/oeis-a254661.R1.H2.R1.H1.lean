import OMAReductions.R_oeis_a254661_R1_H2_R1

-- Credit: @mjkang-estrella

open OMA.S_oeis_a254661

/-- Finite certificate: every triple with value at most `188` outside the exceptional list
has a second, different triple with the same value. -/
theorem OMA.a254661_second_triple : ∀ x ∈ List.range 19, ∀ y ∈ List.range 7, ∀ z ∈ List.range 12,
    x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 ≤ 188 →
    x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 ∉ ({0, 1, 2, 4, 9, 11, 13, 20, 35, 69, 75, 188} : Finset ℕ) →
    (x ≤ x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 ∧ y ≤ x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 ∧ z ≤ x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2) ∧
    ∃ x' ∈ List.range 19, ∃ y' ∈ List.range 7, ∃ z' ∈ List.range 12,
      (x' ≠ x ∨ y' ≠ y ∨ z' ≠ z) ∧
      x' ≤ x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 ∧ y' ≤ x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 ∧ z' ≤ x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 ∧
      x' * (x' + 1) / 2 + (2 * y') ^ 2 + z' * (3 * z' + 1) / 2 = x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 := by
  decide +kernel

/-- For `n ≤ 188` outside the list, the representing triple is not unique, so `a n ≠ 1`. -/
theorem OMA.solution : OMA.R_oeis_a254661_R1_H2_R1.H1 := by
  intro n hn ha x y z hxyz _ _
  by_contra hS
  have hx : x < 19 := by
    by_contra h
    push Not at h
    have h1 : 19 * 20 ≤ x * (x + 1) := Nat.mul_le_mul h (by omega)
    have h2 : 19 * 20 / 2 ≤ x * (x + 1) / 2 := Nat.div_le_div_right h1
    generalize x * (x + 1) / 2 = A at *
    generalize (2 * y) ^ 2 = B at *
    generalize z * (3 * z + 1) / 2 = C at *
    omega
  have hy : y < 7 := by
    by_contra h
    push Not at h
    have h1 : (2 * 7) ^ 2 ≤ (2 * y) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    generalize x * (x + 1) / 2 = A at *
    generalize (2 * y) ^ 2 = B at *
    generalize z * (3 * z + 1) / 2 = C at *
    omega
  have hz : z < 12 := by
    by_contra h
    push Not at h
    have h1 : 12 * (3 * 12 + 1) ≤ z * (3 * z + 1) := Nat.mul_le_mul h (by omega)
    have h2 : 12 * (3 * 12 + 1) / 2 ≤ z * (3 * z + 1) / 2 := Nat.div_le_div_right h1
    generalize x * (x + 1) / 2 = A at *
    generalize (2 * y) ^ 2 = B at *
    generalize z * (3 * z + 1) / 2 = C at *
    omega
  subst hxyz
  obtain ⟨⟨b1, b2, b3⟩, x', -, y', -, z', -, hne, c1, c2, c3, heq⟩ :=
    OMA.a254661_second_triple x (List.mem_range.mpr hx) y (List.mem_range.mpr hy) z
      (List.mem_range.mpr hz) hn hS
  have h2 : 1 < a (x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2) := by
    unfold a
    rw [Finset.one_lt_card]
    refine ⟨(x, y, z), ?_, (x', y', z'), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    · rw [Finset.mem_filter]
      refine ⟨?_, heq⟩
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    · intro h
      simp only [Prod.mk.injEq] at h
      omega
  omega

import OMAReductions.R_Erdos68_erdos_68_R1_H1_R1

namespace OMA.R_Erdos68_erdos_68_R1_H1_R1_H2_R1

open Finset

private def correction (j : ℕ) : ℚ :=
  1 / (((j + 2).factorial : ℚ) * ((j + 2).factorial - 1 : ℚ))

private def block (n m : ℕ) : ℚ :=
  (n.factorial : ℚ) * ∑ j ∈ range m, correction j

private theorem integralPart (n : ℕ) (hn : 0 < n) :
    ∃ a : ℤ, (n.factorial : ℚ) * (∑ j ∈ range n, 1 / ((j + 2).factorial : ℚ)) =
      a + 1 / (n + 1 : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h (j : ℕ) (hj : j ∈ range k) :
      ∃ b : ℤ, ((k + 1).factorial : ℚ) * (1 / ((j + 2).factorial : ℚ)) = b := by
    obtain ⟨b, hb⟩ := Nat.factorial_dvd_factorial (show j + 2 ≤ k + 1 by
      have := mem_range.mp hj
      omega)
    refine ⟨b, ?_⟩
    rw [hb]
    push_cast
    field_simp
  choose! b hb using h
  refine ⟨∑ j ∈ range k, b j, ?_⟩
  rw [sum_range_succ, mul_add, mul_sum, Int.cast_sum]
  congr 1
  · exact sum_congr rfl hb
  · rw [Nat.factorial_succ (k + 1)]
    push_cast
    field_simp

private theorem splitTerm (j : ℕ) :
    1 / (((j + 2).factorial : ℚ) - 1) =
      1 / ((j + 2).factorial : ℚ) + correction j := by
  have h : 1 < ((j + 2).factorial : ℚ) := by simp
  unfold correction
  have hn : ((j + 2).factorial : ℚ) - 1 ≠ 0 := (sub_pos.mpr h).ne'
  field_simp [hn]
  <;> ring

/-- The omitted corrections contribute at most one unit at scale (n+1)!.
Each is at most twice the reciprocal square of the first omitted factorial. -/
def H1 : Prop :=
  ∀ n m : ℕ, m < n → 2 * n * (n + 1).factorial ≤ (m + 2).factorial ^ 2 →
    (n + 1 : ℚ) * (block n n - block n m) ≤ 1

/-- At the first square-factorial cutoff, the truncated correction sum
occasionally leaves more than three units of room at scale (n+1)!. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ m < n,
    (m + 1).factorial ^ 2 < 2 * n * (n + 1).factorial ∧
    2 * n * (n + 1).factorial ≤ (m + 2).factorial ^ 2 ∧
    3 < (n + 1 : ℚ) * (1 - Int.fract (block n m))

theorem main : H1 → H2 → OMA.R_Erdos68_erdos_68_R1_H1_R1.H2 := by
  intro ht hg N
  obtain ⟨n, hn, m, hm, _, hc, hg⟩ := hg N
  refine ⟨n, hn, ?_⟩
  change ¬ ((n + 1 : ℕ) : ℤ) ∣
    (⌊((n + 1).factorial : ℚ) * ∑ j ∈ range n, 1 / (((j + 2).factorial : ℚ) - 1)⌋ + 1)
  simp_rw [splitTerm, sum_add_distrib]
  obtain ⟨a, ha⟩ := integralPart n (by omega)
  have he : ((n + 1).factorial : ℚ) *
      ((∑ j ∈ range n, 1 / ((j + 2).factorial : ℚ)) + ∑ j ∈ range n, correction j) =
      (n + 1 : ℚ) * (a + block n n) + 1 := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc, mul_add, ha]
    unfold block
    field_simp
    <;> ring
  rw [he]
  rintro ⟨z, hz⟩
  have hf := Int.floor_le ((n + 1 : ℚ) * (a + block n n) + 1)
  have hu := Int.lt_floor_add_one ((n + 1 : ℚ) * (a + block n n) + 1)
  have hz' := congrArg (fun x : ℤ => (x : ℚ)) hz
  dsimp at hz'
  push_cast at hz'
  have hmono : block n m ≤ block n n := by
    unfold block
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum_of_subset_of_nonneg (range_mono hm.le)
    intro j _ _
    have h : 1 < ((j + 2).factorial : ℚ) := by simp
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (sub_pos.mpr h).le)
  have hp : 0 < (n + 1 : ℚ) := by positivity
  have hzlo : a + ⌊block n m⌋ < z := by
    by_contra! h
    have hl : (z : ℚ) ≤ (a : ℚ) + ⌊block n m⌋ := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left
      (hl.trans (add_le_add_right ((Int.floor_le _).trans hmono) _)) hp.le
    linarith
  have hzhi : (a : ℚ) + ⌊block n m⌋ + 1 ≤ z := by
    exact_mod_cast (show a + ⌊block n m⌋ + 1 ≤ z by omega)
  unfold Int.fract at hg
  linarith [ht n m hm hc, mul_le_mul_of_nonneg_left hzhi hp.le]

end OMA.R_Erdos68_erdos_68_R1_H1_R1_H2_R1

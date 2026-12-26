import OMAReductions.R_Erdos325_erdos_325_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R1_H2_R1_H2_R1.H2 := by
  intro f m A hm hf
  refine ⟨2 ^ m * A, fun B => ?_⟩
  let g (d : ℕ) := d ^ 2 * f (B / d)
  obtain ⟨e, he, hmax⟩ := exists_max_image (Icc 1 (B + 1)) g
    ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let M := g e
  have hM : M ^ m ≤ A * B ^ (3 * m - 1) := by
    have ep := (mem_Icc.mp he).1
    dsimp [M, g]
    rw [mul_pow, ← pow_mul]
    calc
      _ ≤ e ^ (3 * m - 1) * (A * (B / e) ^ (3 * m - 1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right ep (by omega)) (hf _)
      _ = A * (B / e * e) ^ (3 * m - 1) := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_mul_le_self B e) _)
  -- Clear the denominator in the partial sum bound 2 M n / (n + 1).
  have partialSum (n : ℕ) (hn : n ≤ B) :
      (n + 1) * (∑ d ∈ Icc 1 n, f (B / d)) ≤ 2 * M * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have ht : (n + 1)^2 * f (B / (n + 1)) ≤ M :=
        hmax _ (mem_Icc.mpr ⟨by omega, by omega⟩)
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n + 1)
      have hstep : (n + 1) * (n + 2) * f (B / (n + 1)) ≤ 2 * M := by
        apply le_trans _ (Nat.mul_le_mul_left 2 ht)
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      linarith only [Nat.mul_le_mul_left (n + 2) (ih (by omega)), hstep]
  have hs : (∑ d ∈ Icc 1 B, f (B / d)) ≤ 2 * M := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < B + 1)
    exact (partialSum B le_rfl).trans (by nlinarith)
  refine (Nat.pow_le_pow_left hs m).trans ?_
  rw [mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ hM

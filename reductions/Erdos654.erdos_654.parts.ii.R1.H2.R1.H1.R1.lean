import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1_H2_R1

namespace OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1

open Finset
open scoped Classical BigOperators

/-- The fiber inequality 5m ≤ 6 + m² summed over the occupied values.
The diagonal is included in the collision count. -/
def H1 : Prop :=
  ∀ (n : ℕ) (i : Fin n) (f : Fin n → ℝ),
    5 * (n - 1) ≤ 6 * ((univ.erase i).image f).card +
      ∑ j : Fin n, ∑ k : Fin n, if f j = f k then 1 else 0

/-- Incidences with perpendicular bisectors of ordered pairs, counting
a diagonal pair as incident to every point. The equation is linear in
the coordinates of the incident point i. -/
def H2 : Prop :=
  ∃ b N : ℕ, 1 ≤ b ∧ ∀ n : ℕ, N ≤ n →
    ∀ x y : Fin n → ℝ,
      (∀ i j : Fin n, i ≠ j → (x i, y i) ≠ (x j, y j)) →
      (∀ cx cy r2 : ℝ, (univ.filter fun i : Fin n =>
        (x i - cx) ^ 2 + (y i - cy) ^ 2 = r2).card ≤ 3) →
      b * (∑ j : Fin n, ∑ k : Fin n, (univ.filter fun i : Fin n =>
        2 * (x j - x k) * x i + 2 * (y j - y k) * y i =
          x j ^ 2 - x k ^ 2 + y j ^ 2 - y k ^ 2).card) + n * n ≤
        3 * b * (n * n)

theorem main : H1 → H2 → OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1.H1 := by
  intro h
  rintro ⟨b, N, hb, bound⟩
  refine ⟨12 * b, max N (10 * b + 1), by omega, ?_⟩
  intro n hn x y hinj hc
  obtain ⟨hN, hn'⟩ := max_le_iff.mp hn
  let f (i j : Fin n) := (x j - x i) ^ 2 + (y j - y i) ^ 2
  let D (i : Fin n) := ((univ.erase i).image (f i)).card
  let E (i j k : Fin n) : ℕ := if f i j = f i k then 1 else 0
  have rows : 5 * (n - 1) * n ≤ 6 * (∑ i, D i) +
      ∑ i, ∑ j, ∑ k, E i j k := by
    have t := sum_le_sum (s := univ) (fun i _ => h n i (f i))
    rw [sum_add_distrib, ← mul_sum _ _ 6, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm n] at t
    exact t
  have inc := bound n hN x y hinj hc
  have col (j k : Fin n) : (univ.filter fun i : Fin n =>
      2 * (x j - x k) * x i + 2 * (y j - y k) * y i =
        x j ^ 2 - x k ^ 2 + y j ^ 2 - y k ^ 2).card = ∑ i, E i j k := by
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    unfold E f
    split_ifs with a c c
    · rfl
    · exfalso
      apply c
      linarith
    · exfalso
      apply a
      linarith
    · rfl
  simp_rw [col] at inc
  have swap : (∑ i, ∑ j, ∑ k, E i j k) = ∑ j, ∑ k, ∑ i, E i j k := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [swap] at rows
  change (∑ _i : Fin n, (12 * b + 3) * n) < ∑ i, 3 * (12 * b) * D i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  have gap : 10 * b * n < n * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have eq : (n - 1) + 1 = n := by omega
  nlinarith only [gap, Nat.mul_le_mul_left b rows, inc,
    congrArg (fun z : ℕ => b * z * n) eq]

end OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1

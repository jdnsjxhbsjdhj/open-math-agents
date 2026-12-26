import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1

namespace OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R2

open Finset
open scoped Classical

-- Count ordered collisions of distinct arguments. On a fiber of size t
-- the inequality is 4t ≤ t(t-1) + 6, since (t-2)(t-3) ≥ 0.
def H1 : Prop :=
  ∀ (n : ℕ) (i : Fin n) (f : Fin n → ℝ),
    4 * (n - 1) ≤
      (∑ j : Fin n, ∑ k : Fin n,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f j = f k then 1 else 0) +
      6 * ((univ.erase i).image f).card

-- For each ordered base, discard its first apex for free.
-- Bound the total number of additional apices away from n².
def H2 : Prop :=
  ∃ a N : ℕ, 1 ≤ a ∧ ∀ n : ℕ, N ≤ n →
    ∀ x y : Fin n → ℝ,
      (∀ i j : Fin n, i ≠ j → (x i, y i) ≠ (x j, y j)) →
      (∀ cx cy r2 : ℝ, (univ.filter fun i : Fin n =>
        (x i - cx) ^ 2 + (y i - cy) ^ 2 = r2).card ≤ 3) →
      a * (∑ j : Fin n, ∑ k : Fin n,
        (((univ.filter fun i : Fin n =>
          i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          (x j - x i) ^ 2 + (y j - y i) ^ 2 =
          (x k - x i) ^ 2 + (y k - y i) ^ 2).card) - 1)) + n * n ≤ a * (n * n)

theorem main : H1 → H2 → OMA.R_Erdos654_erdos_654_parts_ii_R1.H2 := by
  intro count geom
  obtain ⟨a, N, ha, bound⟩ := geom
  refine ⟨12 * a, max N (12 * a), by omega, ?_⟩
  intro n hn x y hinj hc
  obtain ⟨hN, hn'⟩ := max_le_iff.mp hn
  have hn0 : 0 < n := by omega
  let f := fun i j : Fin n => (x j - x i) ^ 2 + (y j - y i) ^ 2
  let P := fun i j k : Fin n => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f i j = f i k
  let b := fun j k : Fin n => (univ.filter fun i => P i j k).card
  let t := fun i : Fin n => ∑ j : Fin n, ∑ k : Fin n, if P i j k then 1 else 0
  have upper : a * (∑ j, ∑ k, (b j k - 1)) + n * n ≤ a * (n * n) :=
    bound n hN x y hinj hc
  have swap : ∑ i, t i = ∑ j, ∑ k, b j k := by
    unfold t
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    unfold b
    rw [card_eq_sum_ones, sum_filter]
  have total : (∑ i, t i) ≤ (∑ j, ∑ k, (b j k - 1)) + n * n := by
    rw [swap]
    calc
      _ ≤ ∑ j, ∑ k, (b j k - 1 + 1) := by
        exact sum_le_sum fun j _ => sum_le_sum fun k _ => by omega
      _ = _ := by simp [sum_add_distrib]
  by_contra! bad
  have lower : ∀ i : Fin n, 12 * a * n < 6 * a * t i + 6 * n := by
    intro i
    have hi : 4 * (n - 1) ≤ t i + 6 * ((univ.erase i).image (f i)).card :=
      count n i (f i)
    have hb : 3 * (12 * a) * ((univ.erase i).image (f i)).card ≤ (12 * a + 3) * n :=
      bad i
    have hh := Nat.mul_le_mul_left (6 * a) hi
    have he : n - 1 + 1 = n := by omega
    have hp : 0 < n := hn0
    nlinarith [congrArg (fun z : ℕ => a * z) he]
  have hs := sum_lt_sum_of_nonempty (⟨⟨0, hn0⟩, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty)
    (fun i _ => lower i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    ← mul_sum] at hs
  nlinarith [Nat.mul_le_mul_left a total]

end OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R2

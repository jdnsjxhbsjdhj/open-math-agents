import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @kumagi
/-! A large subset meeting each circle at most twice (in particular a
large collinear subset) forces a quantitative deficit of distance
collisions. Remove that case by the finite marked-fiber inequality. -/
namespace OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1_H2_R1
open Finset
open scoped Classical BigOperators

/-- A marked-fiber inequality: each fiber has size at most three and
at most two marked elements, so its square plus three times its
marked size is at most five times its size. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : Fin n → ℝ) (L : Finset (Fin n)),
    (∀ r : ℝ, (univ.filter fun j => f j = r).card ≤ 3) →
    (∀ r : ℝ, (L.filter fun j => f j = r).card ≤ 2) →
    (∑ j : Fin n, ∑ k : Fin n, if f j = f k then 1 else 0) +
      3 * L.card ≤ 5 * n

/-- The original incidence problem restricted to patterns with no
large subset meeting every circle at most twice. -/
def H2 : Prop :=
  ∃ b N : ℕ, 1 ≤ b ∧ ∀ n : ℕ, N ≤ n →
    ∀ x y : Fin n → ℝ,
      (∀ i j : Fin n, i ≠ j → (x i, y i) ≠ (x j, y j)) →
      (∀ cx cy r2 : ℝ, (univ.filter fun i : Fin n =>
        (x i - cx) ^ 2 + (y i - cy) ^ 2 = r2).card ≤ 3) →
      (∀ L : Finset (Fin n),
        (∀ cx cy r2 : ℝ, (L.filter fun i : Fin n =>
          (x i - cx) ^ 2 + (y i - cy) ^ 2 = r2).card ≤ 2) →
        4 * L.card < 3 * n) →
      b * (∑ j : Fin n, ∑ k : Fin n, (univ.filter fun i : Fin n =>
        2 * (x j - x k) * x i + 2 * (y j - y k) * y i =
          x j ^ 2 - x k ^ 2 + y j ^ 2 - y k ^ 2).card) + n * n ≤
        3 * b * (n * n)


theorem main : H1 → H2 → OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1.H2 := by
  intro h
  rintro ⟨b,N,hb,hbound⟩
  refine ⟨4*b,N,by omega,?_⟩
  intro n hn x y hinj hc
  by_cases hsmall:∀ L : Finset (Fin n),
        (∀ cx cy r2 : ℝ, (L.filter fun i : Fin n =>
          (x i - cx) ^ 2 + (y i - cy) ^ 2 = r2).card ≤ 2) →
        4 * L.card < 3 * n
  · have H:=hbound n hn x y hinj hc hsmall
    nlinarith only [Nat.mul_le_mul_left 4 H]
  push Not at hsmall
  obtain ⟨L,hL,hlarge⟩:=hsmall
  let f (i j : Fin n) := (x j - x i) ^ 2 + (y j - y i) ^ 2
  let E (i j k : Fin n) : ℕ := if f i j = f i k then 1 else 0
  have hrow (i:Fin n):(∑ j:Fin n,∑ k:Fin n,E i j k)+3*L.card≤5*n:=by
    apply h n (f i) L
    · intro r
      exact hc (x i) (y i) r
    · intro r
      exact hL (x i) (y i) r
  have Hsum := sum_le_sum (s:=(univ:Finset (Fin n))) (fun i _=>hrow i)
  rw [sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at Hsum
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
  have swap : (∑ i, ∑ j, ∑ k, E i j k) = ∑ j, ∑ k, ∑ i, E i j k := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [swap] at Hsum
  simp_rw [col]
  have hfour:4*(∑ j, ∑ k, ∑ i, E i j k)≤11*n*n:=by
    nlinarith only [Nat.mul_le_mul_left 4 Hsum,Nat.mul_le_mul_left (3*n) hlarge]
  have H:=Nat.mul_le_mul_left b hfour
  have hbN:=Nat.mul_le_mul_right (n*n) hb
  nlinarith only [H,hbN]
end OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1_H2_R1

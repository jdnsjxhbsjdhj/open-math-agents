import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The maximal-gap range. A window of length L = 2^(k-1) with no squarefree
number has every point divisible by some square d*d. Squares with d at most
sqrt L cover at most 2/3 of the window (a sieve count). Squares with d above
sqrt L hit each window point at most once each; bounding them is the open core,
the short-interval squarefree problem at height L^n. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset Filter
open scoped Topology

/-- Small squares: d from 2 to sqrt L cover at most 2L/3 + sqrt L points of a window. -/
def H1 : Prop := ∀ v L : ℕ,
  3 * ((Ioo 0 L).filter fun j => ∃ d ∈ Icc 2 (Nat.sqrt L), d * d ∣ v + j).card
    ≤ 2 * L + 3 * Nat.sqrt L

/-- Open core: squares with d above sqrt L cover few points of a window at height L^n. -/
def H2 : Prop := ∀ n : ℕ, ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, v ≤ L ^ n →
  3 * ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (Nat.sqrt L) (v + j), d * d ∣ v + j).card
    + 3 * Nat.sqrt L + 3 < L

lemma window (h1 : H1) (v L : ℕ)
    (hl : 3 * ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (Nat.sqrt L) (v + j), d * d ∣ v + j).card
      + 3 * Nat.sqrt L + 3 < L) :
    ∃ j ∈ Ioo 0 L, Squarefree (v + j) := by
  by_contra hne
  push_neg at hne
  have hsub : Ioo 0 L ⊆ ((Ioo 0 L).filter fun j => ∃ d ∈ Icc 2 (Nat.sqrt L), d * d ∣ v + j) ∪
      ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (Nat.sqrt L) (v + j), d * d ∣ v + j) := by
    intro j hj
    have hns := hne j hj
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push_neg at hns
    obtain ⟨p, hp, hpp⟩ := hns
    have hpos : 0 < v + j := by have := (mem_Ioo.mp hj).1; omega
    have hple : p ≤ v + j := Nat.le_of_dvd hpos (dvd_trans (dvd_mul_right p p) hpp)
    rw [mem_union, mem_filter, mem_filter]
    by_cases hy : p ≤ Nat.sqrt L
    · exact Or.inl ⟨hj, p, mem_Icc.mpr ⟨hp.two_le, hy⟩, hpp⟩
    · exact Or.inr ⟨hj, p, mem_Ioc.mpr ⟨by omega, hple⟩, hpp⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ioo] at hc
  have := h1 v L
  omega

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨L0, hL0⟩ := h2 (n + 1)
  refine ⟨L0 + n + 4, ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx0
  intro k hk hxk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  beta_reduce
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv hbad
  have hL : 2 ^ (k' + 1) / 2 = 2 ^ k' := by
    rw [pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
  rw [hL] at hbad
  have hLL0 : L0 ≤ 2 ^ k' := by
    have := Nat.lt_two_pow_self (n := k')
    omega
  have hfl : ⌊x⌋₊ < 2 ^ (n * (k' + 1)) := by
    rw [Nat.floor_lt hx0]
    push_cast
    rw [pow_mul]
    exact hxk
  have hvb : v < 2 * 2 ^ (n * (k' + 1)) + 5 := by
    have := mem_range.mp hv
    omega
  have hone : 1 ≤ 2 ^ (n * (k' + 1)) := Nat.one_le_two_pow
  have hexp : n * (k' + 1) + 3 ≤ k' * (n + 1) := by nlinarith
  have hvL : v ≤ (2 ^ k') ^ (n + 1) := by
    rw [← pow_mul]
    calc v ≤ 2 ^ (n * (k' + 1)) * 2 ^ 3 := by omega
      _ = 2 ^ (n * (k' + 1) + 3) := by rw [pow_add]
      _ ≤ 2 ^ (k' * (n + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
  obtain ⟨j, hj, hsq⟩ := window h1 v (2 ^ k') (hL0 (2 ^ k') hLL0 v hvL)
  exact hbad j hj hsq

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

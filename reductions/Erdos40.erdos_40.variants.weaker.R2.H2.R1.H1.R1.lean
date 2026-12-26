import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1_H1_R1

open Classical AdditiveCombinatorics Filter Real Set
open OMA.R_Erdos40_erdos_40_variants_weaker_R2

/-- The second moment pays for the discarded upper tail. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (P L B : ℕ),
    B * (∑ d ∈ Finset.Ico 1 P, f d) ≤
      B * (P * L + (∑ d ∈ Finset.Ico 1 P, (min (f d) B - L))) + ∑ d ∈ Finset.Ico 1 P, f d ^ 2

theorem truncation : H1 := by
  intro f P L B
  let s := Finset.Ico 1 P
  have hs : s.card ≤ P := by simp [s]
  calc
    _ ≤ B * (s.card * L + ∑ d ∈ s, (min (f d) B - L)) + ∑ d ∈ s, f d ^ 2 := by
      have hconst : s.card * L = ∑ _d ∈ s, L := by simp
      rw [hconst, ← Finset.sum_add_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro d _
      by_cases h : f d ≤ B
      · rw [min_eq_left h]
        exact le_trans (Nat.mul_le_mul_left B (show f d ≤ L + (f d - L) by omega))
          (Nat.le_add_right _ _)
      · rw [sq]
        exact le_trans (Nat.mul_le_mul_right (f d) (le_of_not_ge h))
          (Nat.le_add_left _ _)
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left B
      (Nat.add_le_add_right (Nat.mul_le_mul_right L hs) _)) _

/-- Open window estimate. For every linear choice of window length t = 4 K L
in dyadic levels, find one scale where the truncated excess averages at most L.
Only finite prefix counts occur in the conclusion. -/
def H2 : Prop :=
  ∀ (g : ℕ), 3 ≤ g → ∀ (A : Set ℕ), (∀ n : ℕ, sumRep A n ≤ 2 * g) →
    (∀ d : ℕ, 0 < d →
      ¬ ((fun N : ℕ ↦ √(N : ℝ)) =O[atTop]
        (fun N : ℕ ↦ (({x | x ∈ A ∧ x + d ∈ A} ∩ Icc 1 N).ncard : ℝ)))) →
    ∀ K L₀ : ℕ, 0 < K → ∃ L m : ℕ, L₀ ≤ L ∧
      4 * K * L ≤ m ∧
      let S := (Finset.Icc 1 (2 ^ (m + 4 * K * L))).filter (· ∈ A)
      let f := fun d : ℕ ↦ ((S ×ˢ S).filter (fun p ↦ p.2 < p.1 ∧ p.1 - p.2 = d)).card
      (∑ d ∈ Finset.Ico 1 (2 ^ m), (min (f d) (2 ^ (4 * K * L)) - L)) ≤ 2 ^ m * L

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1.H1 := by
  intro hcut hwin g hg A hc hd _ _ hb
  have dense : (fun N : ℕ ↦ √(N : ℝ)) =O[atTop]
      (fun N : ℕ ↦ ((A ∩ Icc 1 N).ncard : ℝ)) := by
    simp only [card_prefixSet] at hb
    exact hb
  obtain ⟨K, t₀, hK, hw⟩ := cap_close_pairs_in_dyadic_window hc dense
  let k := 2 * g
  obtain ⟨L, m, hL, hm, hband⟩ := hwin g hg A hc hd K (t₀ + 2 * k * k + 1) hK
  let t := 4 * K * L
  let P := 2 ^ m
  let B := 2 ^ t
  let N := 2 ^ (m + t)
  let S := (Finset.Icc 1 N).filter (· ∈ A)
  let f := fun d : ℕ ↦ ((S ×ˢ S).filter (fun p ↦ p.2 < p.1 ∧ p.1 - p.2 = d)).card
  have ht : t₀ ≤ t := by
    unfold t
    nlinarith
  have low := hw m t ht hm
  rw [short_diff_pairs_sum] at low
  change 4 * K * L * P ≤ K * (∑ d ∈ Finset.Ico 1 P, f d) at low
  have hl : 4 * (P * L) ≤ ∑ d ∈ Finset.Ico 1 P, f d := by
    apply Nat.le_of_mul_le_mul_left _ hK
    convert low using 1
    ring
  have hN : N = P * B := pow_add 2 m t
  have hsub : Finset.Ico 1 P ⊆ Finset.Ico 1 N := by
    apply Finset.Ico_subset_Ico le_rfl
    rw [hN]
    exact Nat.le_mul_of_pos_right P (by unfold B; positivity)
  have he := cap_diff_sq_sum_le hc N
  rw [card_prefixSet] at he
  change (A ∩ Icc 1 N).ncard ^ 2 + 2 * (∑ d ∈ Finset.Ico 1 N, f d ^ 2) ≤
    k * (A ∩ Icc 1 N).ncard ^ 2 at he
  have energy : (∑ d ∈ Finset.Ico 1 P, f d ^ 2) ≤ B * (P * L) := by
    calc
      _ ≤ ∑ d ∈ Finset.Ico 1 N, f d ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
      _ ≤ k * (A ∩ Icc 1 N).ncard ^ 2 := by omega
      _ ≤ k * (2 * k * N) := Nat.mul_le_mul_left k (cap_prefix_sq_le hc N)
      _ = B * (P * (2 * k * k)) := by rw [hN]; ring
      _ ≤ _ := Nat.mul_le_mul_left B (Nat.mul_le_mul_left P (by omega))
  change (∑ d ∈ Finset.Ico 1 P, (min (f d) B - L)) ≤ P * L at hband
  have hu := (Nat.mul_le_mul_left B hl).trans (hcut f P L B)
  have hpos : 0 < B * (P * L) := by
    have : 0 < L := by omega
    unfold B P
    positivity
  nlinarith [Nat.mul_le_mul_left B hband]

end OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1_H1_R1

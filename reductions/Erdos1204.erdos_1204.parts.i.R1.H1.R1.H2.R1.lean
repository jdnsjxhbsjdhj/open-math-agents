import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1

open Filter Finset
open scoped Classical

namespace OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1_H2_R1

/-- A fixed dilation loses only a bounded harmonic sum. -/
def H1 : Prop :=
  let harm (n : ℕ) : ℚ := ∑ i ∈ range n, (1 : ℚ) / (i + 1)
  let cut (d k : ℕ) : ℕ := k / (16 * (d + 1))
  ∀ d : ℕ, ∀ᶠ k : ℕ in atTop,
  (4 * ((d : ℚ) + 1) - 1) * harm k ≤ 4 * ((d : ℚ) + 1) * harm (cut d k)

/-- Complete interval estimate. Expanding each product costs at most
the divisor count of i+1 in endpoint errors after division by i+1. -/
def H2 : Prop :=
  let harm (n : ℕ) : ℚ := ∑ i ∈ range n, (1 : ℚ) / (i + 1)
  let cut (d k : ℕ) : ℕ := k / (16 * (d + 1))
  let weight (n x : ℕ) : ℚ :=
    ∑ i ∈ range n, (1 : ℚ) / (i + 1) *
      ∏ p ∈ (i+1).primeFactors, (if p ∣ x then 1 - (p : ℚ) else 1)
  ∀ d : ℕ, ∀ᶠ k : ℕ in atTop, ∀ m t : ℕ,
  4 * ((d : ℚ) + 1) * (∑ a ∈ Icc 0 m, weight (cut d k) (t+a)) ≤
    4 * ((d : ℚ) + 1) * m + k * harm k

/-- The remaining cancellation problem on the union of small-prime multiples.
Only the negative bias of the signed products needs control. -/
def H3 : Prop :=
  let harm (n : ℕ) : ℚ := ∑ i ∈ range n, (1 : ℚ) / (i + 1)
  let cut (d k : ℕ) : ℕ := k / (16 * (d + 1))
  let freeAt (k x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ x
  let weight (n x : ℕ) : ℚ :=
    ∑ i ∈ range n, (1 : ℚ) / (i + 1) *
      ∏ p ∈ (i+1).primeFactors, (if p ∣ x then 1 - (p : ℚ) else 1)
  ∀ d : ℕ, ∀ᶠ k : ℕ in atTop, ∀ m t : ℕ,
  (m : ℚ) ≤ k * harm k →
  -((k : ℚ) * harm k) ≤ 4 * ((d : ℚ) + 1) *
    ∑ a ∈ (Icc 0 m).filter (fun a => ¬ freeAt k (t+a)), weight (cut d k) (t+a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1.H2 := by
  let harm (n : ℕ) : ℚ := ∑ i ∈ range n, (1 : ℚ) / (i + 1)
  let cut (d k : ℕ) : ℕ := k / (16 * (d + 1))
  let freeAt (k x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ x
  let weight (n x : ℕ) : ℚ :=
    ∑ i ∈ range n, (1 : ℚ) / (i + 1) *
      ∏ p ∈ (i+1).primeFactors, (if p ∣ x then 1 - (p : ℚ) else 1)
  intro h₁ h₂ h₃ d
  filter_upwards [h₁ d, h₂ d, h₃ d] with k hcut hall hbad
  intro m t hm
  push_cast at hm
  change ((d : ℚ) + 1) * m < d * k * harm k at hm
  have hpos : 0 ≤ harm k := by unfold harm; positivity
  have hmk : (m : ℚ) ≤ k * harm k := by
    apply le_of_mul_le_mul_left _ (show 0 < (d : ℚ) + 1 by positivity)
    nlinarith [show 0 ≤ (k : ℚ) * harm k by positivity]
  let P := fun a : ℕ => freeAt k (t+a)
  let S := (Icc 0 m).filter P
  have hw : (∑ a ∈ S, weight (cut d k) (t+a)) = (S.card : ℚ) * harm (cut d k) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro a ha
    have hf : freeAt k (t+a) := (mem_filter.mp ha).2
    unfold weight harm
    apply sum_congr rfl
    intro i hi
    rw [prod_eq_one, mul_one]
    intro p hp
    obtain ⟨hpr, hdv, _⟩ := Nat.mem_primeFactors.mp hp
    have hpk := (Nat.le_of_dvd (Nat.succ_pos i) hdv).trans
      ((Nat.succ_le_of_lt (mem_range.mp hi)).trans (show cut d k ≤ k from Nat.div_le_self _ _))
    exact if_neg (hf p hpr hpk)
  have ht := hall m t
  rw [← sum_filter_add_sum_filter_not (Icc 0 m) P, hw] at ht
  have hb := hbad m t hmk
  change S.card < k
  by_contra! h
  have hc : (k : ℚ) ≤ S.card := by exact_mod_cast h
  have hn : 0 ≤ harm (cut d k) := by unfold harm; positivity
  have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hn)
    (show 0 ≤ 4 * ((d : ℚ) + 1) by positivity)
  dsimp [P] at ht
  linarith only [ht, hb, hs, hm, mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg (α := ℚ) k),
    show 0 ≤ (k : ℚ) * harm k by positivity]

end OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1_H2_R1

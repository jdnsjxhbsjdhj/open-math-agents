import OMAReductions.R_Erdos1210_erdos_1210_R1

import Mathlib.Tactic

-- Reduction Erdos1210.erdos_1210.R1.H2.R2 of step Erdos1210.erdos_1210.R1.H2
-- Credit: @JuanARoig

namespace OMA.R_Erdos1210_erdos_1210_R1_H2_R2

open Finset

-- Sharp small-distance estimate. Pairwise coprimality is no longer assumed.
-- A point b survives only if the least factor p of n-b has b < p(1+log₂ p)².
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∀ S : Finset ℕ,
    (∀ b ∈ S, 2 ≤ b ∧ b < n ∧ b^2 ≤ n ∧
      b < (n-b).minFac * (Nat.log 2 (n-b).minFac + 1)^2) →
    ∑ b ∈ S, (1 : ℚ) / b ≤ (∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / p) + C

-- A counting estimate suffices on large dyadic blocks. The constant here
-- need not be sharp, since there are at most 1+log₂ n relevant blocks.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n i : ℕ, ∀ S : Finset ℕ,
    (∀ b ∈ S, 2 ≤ b ∧ b < n ∧ n < b^2 ∧ Nat.log 2 b = i ∧
      b < (n-b).minFac * (Nat.log 2 (n-b).minFac + 1)^2) →
    S.card * (Nat.log 2 n + 1) ≤ K * 2^i

-- Outside the sifted set each distinct factor in block j costs at most
-- 1/(2^j (j+1)^2). Telescoping bounds the total loss by two.


theorem dyadic_charge (D : Finset ℕ) (p : ℕ → ℕ)
    (hp : ∀ b ∈ D, 0 < p b)
    (hinj : Set.InjOn p D)
    (hbig : ∀ b ∈ D, p b * (Nat.log 2 (p b) + 1)^2 ≤ b) :
    (∑ b ∈ D, (1 : ℚ) / (b : ℚ)) ≤ 2 := by
  let j (b : ℕ) := Nat.log 2 (p b)
  let N := D.sup j + 1
  have hm : Set.MapsTo j D (range N) := fun b hb =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := j) hb))
  let t (i : ℕ) : ℚ := 2 / ((i : ℚ)+1)
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (b := ∑ i ∈ range N, (t i - t (i+1))) (sum_le_sum ?_) ?_
  · intro i _
    let S := D.filter (fun b => j b = i)
    have hS : S ⊆ D := filter_subset _ _
    have card : S.card ≤ 2^i := by
      rw [← card_image_of_injOn (hinj.mono (show (S : Set ℕ) ⊆ D from hS))]
      have sub : S.image p ⊆ Ico (2^i) (2^(i+1)) := by
        intro x hx
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
        obtain ⟨hd,he⟩ := mem_filter.mp hb
        rw [mem_Ico, ← he]
        exact ⟨Nat.pow_log_le_self 2 (hp b hd).ne', Nat.lt_pow_succ_log_self (by decide) _⟩
      refine (card_le_card sub).trans ?_
      rw [Nat.card_Ico, pow_succ]
      omega
    let d : ℕ := 2^i * (i+1)^2
    have hd : 0 < d := by unfold d; positivity
    calc
      _ ≤ ∑ _b ∈ S, (1 : ℚ) / d := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hD,he⟩ := mem_filter.mp hb
        have hdb : d ≤ b := by
          unfold d
          rw [← he]
          exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (hp b hD).ne')).trans (hbig b hD)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hdb)
      _ ≤ (2:ℚ)^i * (1 / d) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
      _ ≤ t i - t (i+1) := by
        unfold d t
        push_cast
        field_simp
        nlinarith [Nat.cast_nonneg (α := ℚ) i]
  · rw [sum_range_sub' t]
    unfold t
    simp
    positivity


theorem distinct_factors (n : ℕ) (B : Finset ℕ)
    (hb : ∀ b ∈ B, 2 ≤ b ∧ b < n)
    (hc : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n-x).Coprime (n-y)) :
    Set.InjOn (fun b => (n-b).minFac) B := by
  intro x hx y hy he
  change (n-x).minFac = (n-y).minFac at he
  have h1 := (hb x hx).2
  have h2 := (hb y hy).2
  by_contra hne
  have hp : (n-x).minFac ∣ n-y := he.symm ▸ Nat.minFac_dvd (n-y)
  by_cases h : n-x = 1
  · have h' : n-y = 1 := by
      by_contra hh
      have := (Nat.minFac_prime hh).two_le
      rw [h, Nat.minFac_one] at he
      omega
    omega
  exact Nat.not_coprime_of_dvd_of_dvd (Nat.minFac_prime h).one_lt
    (Nat.minFac_dvd _) hp (hc x hx y hy hne)

theorem large_part (h : H2) :
    ∃ K : ℕ, ∀ n : ℕ, ∀ S : Finset ℕ,
      (∀ b ∈ S, 2 ≤ b ∧ b < n ∧ n < b^2 ∧
        b < (n-b).minFac * (Nat.log 2 (n-b).minFac + 1)^2) →
      (∑ b ∈ S, (1 : ℚ) / b) ≤ K := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K, ?_⟩
  intro n S hS
  let m := Nat.log 2 n + 1
  have hm : 0 < m := Nat.succ_pos _
  have maps : Set.MapsTo (Nat.log 2) S (range m) := by
    intro b hb
    obtain ⟨_,hlt,_⟩ := hS b hb
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hlt.le))
  rw [← sum_fiberwise_of_maps_to maps]
  refine le_trans (b := ∑ _i ∈ range m, (K : ℚ) / m) (sum_le_sum ?_) ?_
  · intro i _
    let T := S.filter (fun b => Nat.log 2 b = i)
    have bound : T.card * m ≤ K * 2^i := by
      apply hK n i T
      intro b hb
      obtain ⟨hs,he⟩ := mem_filter.mp hb
      obtain ⟨ha,hb,hc,hd⟩ := hS b hs
      exact ⟨ha,hb,hc,he,hd⟩
    calc
      _ ≤ ∑ _b ∈ T, (1 : ℚ) / 2^i := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hs,he⟩ := mem_filter.mp hb
        have hpos := (hS b hs).1
        rw [← he]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self 2 (show b ≠ 0 by omega))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast bound)
  · rw [sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (by field_simp)


theorem main : H1 → H2 → OMA.R_Erdos1210_erdos_1210_R1.H2 := by
  rintro ⟨C,hC⟩ h
  obtain ⟨K,hK⟩ := large_part h
  refine ⟨C + K + 2, ?_⟩
  intro n B hb hc
  let p (b : ℕ) := (n-b).minFac
  let P (b : ℕ) := b < p b * (Nat.log 2 (p b) + 1)^2
  let S := B.filter P
  have small := hC n (S.filter (fun b => b^2 ≤ n)) (by
    intro b hmem
    obtain ⟨hs,hb2⟩ := mem_filter.mp hmem
    obtain ⟨hB,hP⟩ := mem_filter.mp hs
    exact ⟨(hb b hB).1,(hb b hB).2,hb2,hP⟩)
  have large := hK n (S.filter (fun b => ¬ b^2 ≤ n)) (by
    intro b hmem
    obtain ⟨hs,hb2⟩ := mem_filter.mp hmem
    obtain ⟨hB,hP⟩ := mem_filter.mp hs
    exact ⟨(hb b hB).1,(hb b hB).2,lt_of_not_ge hb2,hP⟩)
  have charge := dyadic_charge (B.filter (fun b => ¬ P b)) p
    (fun b _ => Nat.minFac_pos _) ((distinct_factors n B hb hc).mono
      (show (↑(B.filter (fun b => ¬ P b)) : Set ℕ) ⊆ B from filter_subset _ _))
    (fun b hmem => le_of_not_gt (mem_filter.mp hmem).2)
  have step := add_le_add small large
  rw [sum_filter_add_sum_filter_not] at step
  have both := add_le_add step charge
  unfold S at both
  rw [sum_filter_add_sum_filter_not] at both
  push_cast
  linarith only [both]

end OMA.R_Erdos1210_erdos_1210_R1_H2_R2

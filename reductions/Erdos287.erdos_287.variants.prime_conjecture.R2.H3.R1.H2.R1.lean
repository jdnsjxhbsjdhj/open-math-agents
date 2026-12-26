import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1

open scoped Classical

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1_H2_R1

/-- Control the total positive excess of the prime-pair counts over a
two-thirds density model. The partner may lie on either side of r. -/
def H1 : Prop :=
  let band (N : ℕ) : Finset ℕ :=
    (Finset.range (2*N+1)).filter fun r => Nat.Prime r ∧ 2*N < r^3 ∧ r^2 ≤ 2*N
  let partners (N r : ℕ) : Finset ℕ :=
    (Finset.range (2*N+1)).filter fun s =>
      Nat.Prime s ∧ N ≤ r*s ∧ r*s < 2*N ∧ Nat.Prime ((r*s+1)/2)
  let weight (N r : ℕ) : ℝ :=
    Real.log N / ((r : ℝ) * Real.log ((N : ℝ) / r))
  let scale (N : ℕ) : ℝ := (N : ℝ) / (Real.log N)^2
  ∃ A : ℕ, ∀ N : ℕ, A ≤ N →
    (∑ r ∈ band N, max ((partners N r).card - (2/3 : ℝ) * scale N * weight N r) 0)
      < (13/1000 : ℝ) * scale N

/-- Weighted prime harmonic sum. Partial summation predicts the integral
of 1/(t(1-t)) from 1/3 to 1/2, namely log 2. -/
def H2 : Prop :=
  let band (N : ℕ) : Finset ℕ :=
    (Finset.range (2*N+1)).filter fun r => Nat.Prime r ∧ 2*N < r^3 ∧ r^2 ≤ 2*N
  let weight (N r : ℕ) : ℝ :=
    Real.log N / ((r : ℝ) * Real.log ((N : ℝ) / r))
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    (∑ r ∈ band N, weight N r) ≤ (87/125 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1.H2 := by
  let band (N : ℕ) : Finset ℕ :=
    (Finset.range (2*N+1)).filter fun r => Nat.Prime r ∧ 2*N < r^3 ∧ r^2 ≤ 2*N
  let partners (N r : ℕ) : Finset ℕ :=
    (Finset.range (2*N+1)).filter fun s =>
      Nat.Prime s ∧ N ≤ r*s ∧ r*s < 2*N ∧ Nat.Prime ((r*s+1)/2)
  let weight (N r : ℕ) : ℝ :=
    Real.log N / ((r : ℝ) * Real.log ((N : ℝ) / r))
  let scale (N : ℕ) : ℝ := (N : ℝ) / (Real.log N)^2
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun N hN => ?_⟩
  have ha := hA N ((le_max_left A B).trans hN)
  have hb := hB N ((le_max_right A B).trans hN)
  let F := fun r : ℕ => (partners N r).image (fun s => (r*s+1)/2)
  apply lt_of_le_of_lt (b := (∑ r ∈ band N, ((partners N r).card : ℝ)))
  · norm_cast
    refine le_trans (Finset.card_le_card (t := (band N).biUnion F) ?_)
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => Finset.card_image_le))
    intro q hq
    obtain ⟨hq, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hi, hp, r, s, hr, hs, hc, hrs, he⟩ := Finset.mem_filter.mp hq
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    have hrb : r ≤ r*s := Nat.le_mul_of_pos_right r hs.pos
    have hsb : s ≤ r*s := Nat.le_mul_of_pos_left s hr.pos
    have hsq : r^2 ≤ r*s := by rw [pow_two]; exact Nat.mul_le_mul_left r hrs
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hr, hc, by omega⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hs, by omega, by omega, ?_⟩, by omega⟩
    rwa [show (r*s+1)/2 = q by omega]
  · let M := fun r : ℕ => (2/3 : ℝ) * scale N * weight N r
    have hn : 0 ≤ scale N := by unfold scale; positivity
    calc
      _ ≤ ∑ r ∈ band N, (max ((partners N r).card - M r) 0 + M r) := by
        apply Finset.sum_le_sum
        intro r _
        exact sub_le_iff_le_add.mp (le_max_left _ _)
      _ < (13/1000 : ℝ) * scale N + (2/3 : ℝ) * scale N * (87/125) := by
        rw [Finset.sum_add_distrib]
        apply add_lt_add_of_lt_of_le ha
        unfold M
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ (239 : ℝ) / 500 * scale N := by linarith
      _ = _ := by unfold scale; ring

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1_H2_R1

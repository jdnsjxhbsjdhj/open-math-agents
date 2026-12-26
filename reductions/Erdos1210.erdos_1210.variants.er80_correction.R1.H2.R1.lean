import OMAReductions.R_Erdos1210_erdos_1210_variants_er80_correction_R1

/-!
A sufficient sharp upper bound for the size of admissible tuples.
Partial summation permits an excess of order x / log² x over the prime count.
The terminal contribution is bounded using only the length of the interval.
-/

namespace OMA.R_Erdos1210_erdos_1210_variants_er80_correction_R1_H2_R1

open Finset

def H1 : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ S : Finset ℕ,
    S ⊆ Icc 1 k →
    (∀ p : ℕ, p.Prime → p ≤ k → ∃ r : ZMod p, ∀ a ∈ S, (a : ZMod p) ≠ r) →
    (S.card : ℝ) ≤ ((Icc 1 k).filter Nat.Prime).card + B * ((k : ℝ) / (Real.log (k + 2)) ^ 2)

def H2 : Prop :=
  Summable (fun k : ℕ => ((k : ℝ) / (Real.log (k + 2)) ^ 2) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)))

section Proof

private lemma expandSum (D : ℕ) (S : Finset ℕ) (hs : S ⊆ Icc 1 D) :
    (∑ a ∈ S, 1 / (a : ℝ)) = (S.card : ℝ) * (1 / (D : ℝ)) +
      ∑ k ∈ range D, ((S.filter (· ≤ k)).card : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
  have point (a : ℕ) (ha : a ∈ S) :
      1 / (a : ℝ) = 1 / (D : ℝ) +
        ∑ k ∈ range D, if a ≤ k then (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) else 0 := by
    rw [← sum_filter, show (range D).filter (a ≤ ·) = Ico a D by
      ext k
      simp [and_comm]]
    have ht := sum_Ico_sub (fun k : ℕ => -(1 / (k : ℝ))) (mem_Icc.mp (hs ha)).2
    simp only [Nat.cast_add, Nat.cast_one, neg_sub_neg] at ht
    rw [ht]
    ring
  rw [sum_congr rfl point, sum_add_distrib, sum_comm (s := S)]
  simp only [← sum_filter, sum_const, nsmul_eq_mul]

theorem main : H1 → H2 → OMA.R_Erdos1210_erdos_1210_variants_er80_correction_R1.H2 := by
  rintro ⟨B, hB, bound⟩ conv
  refine ⟨1 + B * ∑' k : ℕ, ((k : ℝ) / (Real.log (k + 2)) ^ 2) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)), ?_⟩
  intro D A hA avoid
  let P := (range D).filter Nat.Prime
  have hp : P ⊆ Icc 1 D := by
    intro p h
    obtain ⟨hr, hpr⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨hpr.pos, (mem_range.mp hr).le⟩
  have terminal : (A.card : ℝ) * (1 / (D : ℝ)) ≤ 1 := by
    by_cases hd : D = 0
    · simp [hd]
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity : (0 : ℝ) < D)]
    exact_mod_cast (show A.card ≤ D by simpa using card_le_card hA)
  have hw (k : ℕ) (hk : k ≠ 0) : 0 ≤ (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have he (k : ℕ) : 0 ≤ ((k : ℝ) / (Real.log (k + 2)) ^ 2) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    by_cases hk : k = 0
    · simp [hk]
    exact mul_nonneg (by positivity) (hw k hk)
  have part := conv.sum_le_tsum (range D) (fun k _ => he k)
  have comp : (∑ k ∈ range D, ((A.filter (· ≤ k)).card : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))) ≤
      (∑ k ∈ range D, ((P.filter (· ≤ k)).card : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))) +
        B * ∑ k ∈ range D, ((k : ℝ) / (Real.log (k + 2)) ^ 2) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    have hkd := mem_range.mp hk
    by_cases hz : k = 0
    · have empty : A.filter (· ≤ k) = ∅ := by
        ext a
        simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨ha, hak⟩
        have := (mem_Icc.mp (hA ha)).1
        omega
      have ep : P.filter (· ≤ k) = ∅ := by
        ext a
        simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨ha, hak⟩
        have := (mem_Icc.mp (hp ha)).1
        omega
      rw [empty, ep]
      simp [hz]
    have sub : A.filter (· ≤ k) ⊆ Icc 1 k := by
      intro a ha
      obtain ⟨ha, hak⟩ := mem_filter.mp ha
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hA ha)).1, hak⟩
    have eq : P.filter (· ≤ k) = (Icc 1 k).filter Nat.Prime := by
      ext p
      simp only [P, mem_filter, mem_range, mem_Icc]
      exact ⟨fun ⟨⟨_, pr⟩, le⟩ => ⟨⟨pr.pos, le⟩, pr⟩,
        fun ⟨⟨_, le⟩, pr⟩ => ⟨⟨lt_of_le_of_lt le hkd, pr⟩, le⟩⟩
    rw [eq, ← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right (bound k _ sub ?_) (hw k hz)
    intro p pr pk
    obtain ⟨r, hr⟩ := avoid p pr (pk.trans hkd.le)
    exact ⟨r, fun a ha => hr a (mem_filter.mp ha).1⟩
  rw [expandSum D A hA, expandSum D P hp]
  have hpos : 0 ≤ (P.card : ℝ) * (1 / (D : ℝ)) := by positivity
  linarith [mul_le_mul_of_nonneg_left part hB]

end Proof

end OMA.R_Erdos1210_erdos_1210_variants_er80_correction_R1_H2_R1

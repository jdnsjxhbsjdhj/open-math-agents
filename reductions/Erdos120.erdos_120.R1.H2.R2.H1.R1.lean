import OMAReductions.R_Erdos120_erdos_120_R1_H2_R2

/-!
On each bounded parameter region separated from zero scale, seek a finite
hitting set at a resolution chosen before sampling the parameters. Thickening
the hits absorbs the sampling error. Summable costs then exclude every scale.
-/

open Filter Topology MeasureTheory
open scoped ENNReal

namespace OMA.R_Erdos120_erdos_120_R1_H2_R2_H1_R1


/-- Finite nets in the uniform metric on copies. This follows by covering
the bounded parameter region with boxes of side r / (2 * (B + 1)). -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, (∃ B : ℝ, ∀ n : ℕ, |a n| ≤ B) →
    ∀ k : ℕ, ∀ r : ℝ, 0 < r →
    ∃ P : Finset (ℝ × ℝ), (↑P : Set (ℝ × ℝ)) ⊆ ({p : ℝ × ℝ | |p.1| ≤ k ∧ 1 ≤ (k : ℝ) * |p.1| ∧ |p.2| ≤ k} : Set (ℝ × ℝ)) ∧
      ∀ p ∈ ({p : ℝ × ℝ | |p.1| ≤ k ∧ 1 ≤ (k : ℝ) * |p.1| ∧ |p.2| ≤ k} : Set (ℝ × ℝ)), ∃ q ∈ P, ∀ n : ℕ,
        |(p.1 * a n + p.2) - (q.1 * a n + q.2)| ≤ r

/-- Finite incidence problem. Choose a radius and prefix length so that
every finite sample of copies can be hit within that radius at small cost. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n : ℕ, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ¬ Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1) →
    ∀ k : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ),
      (↑P : Set (ℝ × ℝ)) ⊆ ({p : ℝ × ℝ | |p.1| ≤ k ∧ 1 ≤ (k : ℝ) * |p.1| ∧ |p.2| ≤ k} : Set (ℝ × ℝ)) →
      ∃ S : Finset ℝ, (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * r) ≤ ε ∧
        ∀ q ∈ P, ∃ n < N, ∃ x ∈ S, |q.1 * a n + q.2 - x| ≤ r

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R1_H2_R2.H1 := by
  classical
  intro net hit a ha hp hl hr
  have hb : ∃ B : ℝ, ∀ n : ℕ, |a n| ≤ B :=
    ⟨a 0, fun n => by rw [abs_of_pos (hp n)]; exact ha.antitone (Nat.zero_le n)⟩
  let I := Set.Icc (0 : ℝ) 1
  have hv : volume I = 1 := by simp [I, Real.volume_Icc]
  obtain ⟨ε, he, hs⟩ := ENNReal.exists_pos_sum_of_countable'
    (show volume I ≠ 0 by simp [hv]) ℕ
  have localHit (k : ℕ) : ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ε k ∧
      ∀ p ∈ ({p : ℝ × ℝ | |p.1| ≤ k ∧ 1 ≤ (k : ℝ) * |p.1| ∧ |p.2| ≤ k} : Set (ℝ × ℝ)), ∃ n : ℕ, p.1 * a n + p.2 ∈ U := by
    obtain ⟨r, hpos, N, hN⟩ := hit a ha hp hl hr k (ε k) (he k)
    obtain ⟨P, hP, hnet⟩ := net a hb k r hpos
    obtain ⟨S, hS, hhit⟩ := hN P hP
    let J := fun x : ℝ => Set.Icc (x - 2*r) (x + 2*r)
    refine ⟨⋃ x ∈ S, J x, MeasurableSet.biUnion S.countable_toSet
      (fun _ _ => measurableSet_Icc), ?_, ?_⟩
    · apply (measure_biUnion_finset_le S J).trans
      have hj (x : ℝ) : volume (J x) = ENNReal.ofReal (4*r) := by
        unfold J
        rw [Real.volume_Icc]
        congr 1
        ring
      simpa only [hj, Finset.sum_const, nsmul_eq_mul] using
        (show (S.card : ℝ≥0∞) * ENNReal.ofReal (4*r) ≤ ε k from hS)
    · intro p hpk
      obtain ⟨q, hq, hd⟩ := hnet p hpk
      obtain ⟨n, _, x, hx, hh⟩ := hhit q hq
      refine ⟨n, Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩⟩
      obtain ⟨u,v⟩ := abs_le.mp (hd n)
      obtain ⟨w,z⟩ := abs_le.mp hh
      exact ⟨by linarith, by linarith⟩
  choose U hm hsmall hu using localHit
  let V := ⋃ k, U k
  have hV : MeasurableSet V := MeasurableSet.iUnion hm
  have hlt : volume V < volume I := ((measure_iUnion_le U).trans
    (ENNReal.tsum_le_tsum hsmall)).trans_lt hs
  have hrem : 0 < volume (I \ V) := by
    by_contra! hz
    have hsplit := measure_sdiff_add_inter (μ := volume) I hV
    rw [nonpos_iff_eq_zero.mp hz, zero_add] at hsplit
    exact hlt.not_ge (hsplit ▸ measure_mono Set.inter_subset_right)
  refine ⟨I \ V, measurableSet_Icc.diff hV, hrem,
    (measure_mono Set.sdiff_subset).trans_lt (by simp [hv]), ?_⟩
  apply Set.countable_empty.mono
  rintro c ⟨hc, t, hcopy⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max |c| |t|) (1 / |c|))
  obtain ⟨hct, hi⟩ := max_lt_iff.mp hk
  obtain ⟨hc', ht⟩ := max_lt_iff.mp hct
  obtain ⟨n, hn⟩ := hu k (c,t)
    ⟨hc'.le, ((div_lt_iff₀ (abs_pos.mpr hc)).mp hi).le, ht.le⟩
  exact (hcopy ⟨a n, ⟨n, rfl⟩, rfl⟩).2 (Set.mem_iUnion_of_mem k hn)

end OMA.R_Erdos120_erdos_120_R1_H2_R2_H1_R1

import OMAReductions.R_Erdos103_erdos_103_R2_H3_R1

namespace OMA.R_Erdos103_erdos_103_R2_H3_R1_H2_R1

open Erdos103 EuclideanGeometry Finset Filter
open scoped Classical Topology

private theorem escape {n : ℕ} {C : Finset ℝ²} (hc : IsMinimiser n C)
    {x : ℝ²} (hd : ∀ y ∈ C, dist x y < Metric.diam (C : Set ℝ²))
    (hx : x ∈ C) (hs : ¬ (∀ v : ℝ², v ≠ 0 → ∃ y ∈ C, dist x y = 1 ∧ inner ℝ (x-y) v < 0)) :
    ∃ z : ℝ², ∀ y ∈ C.erase x, 1 < dist z y ∧ dist z y < Metric.diam (C : Set ℝ²) := by
  push Not at hs
  obtain ⟨v, hv, hv'⟩ := hs
  suffices ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ C.erase x,
      1 < dist (x + t • v) y ∧ dist (x + t • v) y < Metric.diam (C : Set ℝ²) by
    obtain ⟨t, ht⟩ := this.exists
    exact ⟨_, ht⟩
  refine (eventually_all_finset _).mpr ?_
  intro y hy
  obtain ⟨hne, hym⟩ := mem_erase.mp hy
  have hle : 1 ≤ dist x y := by
    have h : 1 ≤ edist x y := hc.1.2 hx hym hne.symm
    rw [edist_dist, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h
  have ht : Tendsto (fun t : ℝ => dist (x + t • v) y) (𝓝[>] 0) (𝓝 (dist x y)) := by
    have hcont : Continuous (fun t : ℝ => dist (x + t • v) y) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  refine Eventually.and ?_ (ht.eventually (gt_mem_nhds (hd y hym)))
  rcases hle.eq_or_lt with he | hl
  · filter_upwards [self_mem_nhdsWithin] with t (hpos : 0 < t)
    have hp := mul_nonneg hpos.le (hv' y hym he.symm)
    have hn := norm_pos_iff.mpr (smul_ne_zero hpos.ne' hv)
    rw [dist_eq_norm, add_sub_right_comm]
    rw [dist_eq_norm] at he
    have heq := norm_add_sq_real (x-y) (t • v)
    rw [real_inner_smul_right] at heq
    nlinarith [norm_nonneg (x-y + t • v)]
  · exact ht.eventually (lt_mem_nhds hl)

/-- Replacing one point within the allowed distance bounds preserves optimality. -/
def H1 : Prop :=
  ∀ (n : ℕ) (C : Finset ℝ²), IsMinimiser n C → ∀ x ∈ C, ∀ z : ℝ²,
    z ∉ C.erase x →
    (∀ y ∈ C.erase x, 1 ≤ dist z y ∧ dist z y ≤ Metric.diam (C : Set ℝ²)) →
    IsMinimiser n (insert z (C.erase x)) ∧
      Metric.diam (↑(insert z (C.erase x)) : Set ℝ²) = Metric.diam (C : Set ℝ²)

/-- The strict jump problem restricted to packings with all free points
surrounded, retaining the contact count for larger patches. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsMinimiser n A →
    (∀ B ∈ separatedSets (n + 1), Metric.diam (A : Set ℝ²) < Metric.diam (B : Set ℝ²)) →
    (∀ C : Finset ℝ², IsMinimiser n C →
      ∀ S : Finset ℝ², 2 ≤ S.card → S ⊆ C → (∃ y ∈ C, y ∉ S) →
      (∀ x ∈ S, ∀ y ∈ C, dist x y < Metric.diam (C : Set ℝ²)) →
      ∀ E : Finset (ℝ² × ℝ²),
        (∀ x ∈ C, ∀ y ∈ C, dist x y = 1 → x ∈ S ∨ y ∈ S →
          (x,y) ∈ E ∨ (y,x) ∈ E) → 2 * S.card < E.card) →
    (∀ C : Finset ℝ², IsMinimiser n C → ∀ x ∈ C,
      (∀ y ∈ C, dist x y < Metric.diam (C : Set ℝ²)) → (∀ v : ℝ², v ≠ 0 → ∃ y ∈ C, dist x y = 1 ∧ inner ℝ (x-y) v < 0)) →
    (m : ℕ∞) ≤ h n

theorem main : H1 → H2 → OMA.R_Erdos103_erdos_103_R2_H3_R1.H2 := by
  intro replacePoint core m
  filter_upwards [core m, eventually_ge_atTop 2] with n hn hn2
  intro A ha jump dense
  refine hn A ha jump (fun C hc S hs => dense C hc S (card_pos.mp (by omega))) ?_
  intro C hc x hx hd
  by_contra hs
  obtain ⟨z, hz⟩ := escape hc hd hx hs
  have hout : z ∉ C.erase x := by
    intro h
    simpa using (lt_trans zero_lt_one (hz z h).1)
  obtain ⟨hb, he⟩ := replacePoint n C hc x hx z hout
    (fun y hy => ⟨(hz y hy).1.le, (hz y hy).2.le⟩)
  have hcard := hc.1.1
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C.erase x).card by
    rw [card_erase_of_mem hx, hcard]; omega)
  have hfree : ∀ y ∈ insert z (C.erase x), dist z y < Metric.diam (C : Set ℝ²) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · rw [dist_self]
      exact lt_trans zero_lt_one (lt_trans (hz w hw).1 (hz w hw).2)
    · exact (hz y h).2
  have hno : ∀ y ∈ insert z (C.erase x), dist z y ≠ 1 := by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · simp
    · exact (hz y h).1.ne'
  have bad := dense _ hb {z} (singleton_nonempty _) (singleton_subset_iff.mpr (mem_insert_self _ _))
    ⟨w, mem_insert_of_mem hw, by simpa using (show w ≠ z from fun e => hout (e ▸ hw))⟩
    (by rw [he]; simpa using hfree) ∅ (by
      intro a ha' b hb' hu hor
      simp only [mem_singleton] at hor
      rcases hor with rfl | rfl
      · exact (hno b hb' hu).elim
      · exact (hno a ha' ((dist_comm _ _).trans hu)).elim)
  simp at bad

end OMA.R_Erdos103_erdos_103_R2_H3_R1_H2_R1

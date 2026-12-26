import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @MonMothma1ABY
/-!
# A finite internal net for the dictionary in the Gowers reduction

For @bigdegenenergy's #367793. The enumeration can be chosen with finite
range even as a family of functions on all of ℕ.
-/

namespace InternalNet

theorem approx (S : Finset ℕ) (Dict : (ℕ → ℝ) → Prop) (η : ℝ)
    (hη : 0 < η) (hne : ∃ φ, Dict φ) (hb : ∀ φ, Dict φ → ∀ x ∈ S, |φ x| ≤ 1) :
    ∃ ψ : ℕ → ℕ → ℝ, (Set.range ψ).Finite ∧ (∀ e, Dict (ψ e)) ∧
      ∀ φ, Dict φ → ∃ e, ∀ x ∈ S, |φ x - ψ e x| < η := by
  classical
  let r : (ℕ → ℝ) → (S → ℝ) := fun φ x => φ x
  let Y := r '' {φ | Dict φ}
  have sub : Y ⊆ Metric.closedBall (0 : S → ℝ) 1 := by
    rintro _ ⟨φ, hφ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    simpa only [r, Real.norm_eq_abs] using hb φ hφ x x.property
  have hY : TotallyBounded Y :=
    (isCompact_closedBall (0 : S → ℝ) 1).totallyBounded.subset sub
  obtain ⟨T, hT, hfin, hc⟩ := Metric.finite_approx_of_totallyBounded hY η hη
  have near (φ) (hφ : Dict φ) : ∃ y ∈ T, dist (r φ) y < η := by
    simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using hc (show r φ ∈ Y from ⟨φ, hφ, rfl⟩)
  obtain ⟨φ₀, h₀⟩ := hne
  obtain ⟨z, hz, _⟩ := near φ₀ h₀
  obtain ⟨e, he⟩ := Set.Countable.exists_surjective (show T.Nonempty from ⟨z, hz⟩) hfin.countable
  have lift (y : T) : ∃ φ, Dict φ ∧ r φ = y.val := hT y.property
  choose f hf hr using lift
  let _ := hfin.to_subtype
  refine ⟨f ∘ e, (Set.finite_range f).subset (Set.range_comp_subset_range _ _),
    fun i => hf (e i), ?_⟩
  intro φ hφ
  obtain ⟨y, hy, hy'⟩ := near φ hφ
  obtain ⟨i, hi⟩ := he ⟨y, hy⟩
  refine ⟨i, fun x hx => ?_⟩
  have hd : dist (r φ) (r (f (e i))) < η := by rw [hr, hi]; exact hy'
  have := (dist_le_pi_dist (r φ) (r (f (e i))) ⟨x, hx⟩).trans_lt hd
  simpa only [Real.dist_eq, r, Function.comp_apply] using this

end InternalNet

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro S Dict η hη hne hb
  obtain ⟨ψ, _, hψ, hc⟩ := InternalNet.approx S Dict η hη hne hb
  refine ⟨ψ, hψ, fun φ hφ => ?_⟩
  obtain ⟨i, hi⟩ := hc φ hφ
  exact ⟨i, fun x hx => (hi x hx).le⟩


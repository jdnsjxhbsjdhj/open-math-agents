import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R2 of step NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2
-- Credit: @para1lel

/-! A uniform periodic H² estimate follows from a bound on one ball near the
terminal time for each point and each of the three spatial derivative orders. -/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2
open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian NNReal

private theorem compact_cell : IsCompact {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1} := by
  have he : {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1} =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' (Set.pi univ fun _ : Fin 3 => Icc (0:ℝ) 1) := by
    ext z
    simp only [mem_ofPred_eq,mem_image,mem_pi,mem_univ,forall_true_left]
    exact ⟨fun h => ⟨fun i => z i,h,rfl⟩, fun ⟨_,h,e⟩ => e ▸ h⟩
  rw [he]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous

/-- Unbounded energy on a compact cell concentrates at one point in one derivative order. -/
def H1 : Prop := ∀ (K : Set ℝ³), IsCompact K → ∀ T > (0:ℝ), ∀ v : ℝ³ → ℝ → ℝ³,
    ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) →
    (¬ ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ico 0 T, (∫ x in K,
      ‖v x t‖^2 + ‖fderiv ℝ (v · t) x‖^2 + ‖iteratedFDeriv ℝ 2 (v · t) x‖^2) ≤ M) →
    ∃ m : ℕ, m ≤ 2 ∧ ∃ a ∈ K, ∀ r > (0:ℝ), ∀ S < T, ∀ B : ℝ≥0, ∃ t ∈ Ico 0 T,
      S ≤ t ∧ (B:ℝ) < ∫ x in K ∩ Metric.ball a r, ‖iteratedFDeriv ℝ m (v · t) x‖^2

/-- At each point and order one ball admits a terminal-time bound. Its radius, time and
bound may all depend on the flow, the point and the order. -/
def H2 : Prop := ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0:ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
    ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
    let K := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1}
    ∀ m : ℕ, m ≤ 2 → ∀ a ∈ K, ∃ r > (0:ℝ), ∃ S < T, ∃ B : ℝ≥0,
      ∀ t ∈ Ico 0 T, S ≤ t → (∫ x in K ∩ Metric.ball a r, ‖iteratedFDeriv ℝ m (v · t) x‖^2) ≤ B

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1.H2 := by
  intro bridge bound u₀ hu T hT v p hsol
  by_contra h
  obtain ⟨m,hm,a,ha,H⟩ := bridge _ compact_cell T hT v hsol.2.2.2.1 h
  obtain ⟨r,hr,S,hS,B,hB⟩ := bound u₀ hu T hT v p hsol m hm a ha
  obtain ⟨t,ht,hs,hlarge⟩ := H r hr S hS B
  exact hlarge.not_ge (hB t ht hs)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2

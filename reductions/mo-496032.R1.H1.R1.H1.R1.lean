import OMAReductions.R_mo_496032_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped ContDiff Manifold Topology
open Filter Metric OMA.S_mo_496032 Set

namespace OMA.R_mo_496032_R1_H1_R1_H1_R1

-- A single smooth ambient map carries the two parameterized endpoints.
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F : ℝ → S → E3), SafeFamily F → Topology.IsEmbedding (F 0) →
    Topology.IsEmbedding (F 1) →
    ∃ (e : E3 → E3) (z : E3), e ∘ F 0 = F 1 ∧ ContDiff ℝ ∞ e ∧
      Function.Injective e ∧ (∀ x, Function.Injective (fderiv ℝ e x)) ∧ e =ᶠ[𝓝 z] id

-- A lower bound for a chart differential gives a relative secant bound on a ball.
def H2 : Prop :=
  ∀ (g : unitInterval → E2 → E3) (t : unitInterval) (z : E2),
    (∀ᶠ p : unitInterval × E2 in 𝓝 (t, z), DifferentiableAt ℝ (g p.1) p.2) →
    ContinuousAt (fun p : unitInterval × E2 => fderiv ℝ (g p.1) p.2) (t, z) →
    Function.Injective (fderiv ℝ (g t) z) →
    ∃ r > 0, ∀ᶠ u in 𝓝 t, ∀ a ∈ ball z r, ∀ b ∈ ball z r,
      ‖(g u a - g u b) - (g t a - g t b)‖ ≤ (1 / 2 : ℝ) * ‖g t a - g t b‖

-- Compactness makes the bounds near the diagonal and away from it uniform in time.
def H3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X]
    (g : unitInterval → X → E3) (t : unitInterval),
    Continuous (fun p : unitInterval × X => g p.1 p.2) →
    Function.Injective (g t) →
    (∀ x : X, ∃ V ∈ 𝓝 x, ∀ᶠ u in 𝓝 t, ∀ a ∈ V, ∀ b ∈ V,
      ‖(g u a - g u b) - (g t a - g t b)‖ ≤ (1 / 2 : ℝ) * ‖g t a - g t b‖) →
    ∀ᶠ u in 𝓝 t, ∀ x y,
      ‖(g u x - g u y) - (g t x - g t y)‖ ≤ (1 / 2 : ℝ) * ‖g t x - g t y‖

-- Dilations about a point fixed on a neighborhood give the needed path.
def H4 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (f : S → E3), IsImmersion f → Function.Injective f →
    ∀ (e : E3 → E3) (z : E3), ContDiff ℝ ∞ e → Function.Injective e →
      (∀ x, Function.Injective (fderiv ℝ e x)) → e =ᶠ[𝓝 z] id →
    ∃ G : unitInterval → S → E3, G 0 = f ∧ G 1 = e ∘ f ∧
      (∀ t, ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (G t)) ∧
      (∀ t, Function.Injective (G t)) ∧ Continuous (fun p : unitInterval × S => G p.1 p.2) ∧
      ∀ (t : unitInterval) (x : S),
        let c := chartAt E2 x
        let h := fun (u : unitInterval) (y : E2) => G u (c.symm y)
        Function.Injective (fderiv ℝ (h t) (c x)) ∧
          ContinuousAt (fun p : unitInterval × E2 => fderiv ℝ (h p.1) p.2) (t, c x)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_496032_R1_H1_R1.H1 := by
  intro ambient localEstimate uniformEstimate rescale S _ _ _ _ _ _ _ F safe hzero hone
  obtain ⟨e, z, hend, he, einj, eder, fixed⟩ := ambient S F safe hzero hone
  have hf := safe.2.1 0 (by simp)
  obtain ⟨G, Gzero, Gone, smooth, inj, cont, chartControl⟩ :=
    rescale S (F 0) hf hzero.injective e z he einj eder fixed
  refine ⟨G, Gzero, Gone.trans hend, smooth, fun t => ?_⟩
  apply uniformEstimate S G t cont (inj t)
  intro x
  let c := chartAt E2 x
  let g (u : unitInterval) (z : E2) := G u (c.symm z)
  have hx : x ∈ c.source := mem_chart_source E2 x
  have hdiff : ∀ᶠ p : unitInterval × E2 in 𝓝 (t, c x), DifferentiableAt ℝ (g p.1) p.2 := by
    have htarget : c.target ∈ 𝓝 (c x) := c.open_target.mem_nhds (c.map_source hx)
    filter_upwards [prod_mem_nhds (univ_mem : (univ : Set unitInterval) ∈ 𝓝 t) htarget]
      with p hp
    have hs : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ c.symm c.target := by
      exact contMDiffOn_chart_symm
    have hc := hs.contMDiffAt (c.open_target.mem_nhds hp.2)
    exact (((smooth p.1).contMDiffAt.comp p.2 hc).contDiffAt).differentiableAt (by simp)
  obtain ⟨hA, hd⟩ := chartControl t x
  obtain ⟨r, hr, hball⟩ := localEstimate g t (c x) hdiff hd hA
  let V := c.source ∩ c ⁻¹' ball (c x) r
  have hV : V ∈ 𝓝 x := (c.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx, mem_ball_self hr⟩
  refine ⟨V, hV, ?_⟩
  filter_upwards [hball] with u hu a ha b hb
  have h := hu (c a) ha.2 (c b) hb.2
  simpa only [g, c.left_inv ha.1, c.left_inv hb.1] using h

end OMA.R_mo_496032_R1_H1_R1_H1_R1

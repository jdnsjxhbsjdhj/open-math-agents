import OMAStatements.S_mo_496032
import Mathlib

-- Credit: @bigdegenenergy
open scoped Manifold ContDiff
open OMA.S_mo_496032 Set

namespace OMA.R_mo_496032_R1

-- The geometric step asks for a finite chain certified by pointwise linear inequalities.
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S],
  let compatible (f g : S → E3) : Prop :=
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f ∧
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ g ∧
    (∀ x y, x ≠ y → ∃ w : E3, 0 < inner ℝ w (f x - f y) ∧
      0 < inner ℝ w (g x - g y)) ∧
    ∀ x (v : TangentSpace (𝓘(ℝ, E2)) x), v ≠ 0 →
      ∃ w : E3, 0 < inner ℝ w (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) ∧
        0 < inner ℝ w (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) g x v)
  ∀ (F : ℝ → S → E3), SafeFamily F → Topology.IsEmbedding (F 0) →
    Topology.IsEmbedding (F 1) → Relation.ReflTransGen compatible (F 0) (F 1)

-- Interpolate one pair, using compactness to promote injectivity to embedding.
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [ChartedSpace E2 S],
  let compatible (f g : S → E3) : Prop :=
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f ∧
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ g ∧
    (∀ x y, x ≠ y → ∃ w : E3, 0 < inner ℝ w (f x - f y) ∧
      0 < inner ℝ w (g x - g y)) ∧
    ∀ x (v : TangentSpace (𝓘(ℝ, E2)) x), v ≠ 0 →
      ∃ w : E3, 0 < inner ℝ w (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) ∧
        0 < inner ℝ w (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) g x v)
  let joined (f g : S → E3) : Prop :=
    ∃ H : ℝ → S → E3, SmoothFamily H ∧ H 0 = f ∧ H 1 = g ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (H t) ∧ Topology.IsEmbedding (H t)
  ∀ (f g : S → E3), compatible f g → joined f g

-- Concatenate two smooth paths by reparametrizing time.
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace E2 S],
  let joined (f g : S → E3) : Prop :=
    ∃ H : ℝ → S → E3, SmoothFamily H ∧ H 0 = f ∧ H 1 = g ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (H t) ∧ Topology.IsEmbedding (H t)
  ∀ (f g h : S → E3), joined f g → joined g h → joined f h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_496032.main := by
  intro chain interpolate concatenate S _ _ _ _ _ _ _ F safe h₀ h₁
  have links := chain S F safe h₀ h₁
  generalize F 1 = g at links ⊢
  induction links with
  | refl =>
    have imm := safe.2.1 0 (by simp)
    refine ⟨fun _ => F 0, ?_, rfl, rfl, fun _ _ => ⟨imm, h₀⟩⟩
    exact (imm.1.comp contMDiff_snd).contMDiffOn
  | tail _ edge ih =>
    exact concatenate S _ _ _ ih (interpolate S _ _ edge)

end OMA.R_mo_496032_R1

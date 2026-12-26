import Mathlib

/-!
Source: https://mathoverflow.net/questions/96482
Credit: @Kay0k1

Smooth transfer criterion for a change of smoothing along an invariant set.
Assume a homeomorphism smooth in both directions off that set, and smooth
local models for the conjugated action near it. Then the transported action
is smooth and faithful, with smooth inverses given by inverse group elements.
No existence of such models for arbitrary exotic spheres is assumed globally
or deduced here.
-/

namespace OMA.S_mo_96482

theorem main :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace E N]
    (G : Type) [Group G] [Finite G] [MulAction G M] [FaithfulSMul G M]
    (h : M ≃ₜ N) (S : Set M) (n : WithTop ENat),
    (∀ g : G, ∀ x : M, x ∉ S → g • x ∉ S) →
    (∀ g : G, ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) n
      (fun x : M => g • x)) →
    (∀ x, x ∉ S → ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) n h x) →
    (∀ y, h.symm y ∉ S → ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) n h.symm y) →
    (∀ (g : G) (y : N), h.symm y ∈ S → ∃ b : N → N,
      ContMDiffAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) n b y ∧
      Filter.Eventually (fun z => h (g • h.symm z) = b z) (nhds y)) →
    ∃ A : G → N → N, Function.Injective A ∧ (∀ y, A 1 y = y) ∧
      (∀ g k y, A (g*k) y = A g (A k y)) ∧
      ∀ g, ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) n (A g) := by
  sorry

end OMA.S_mo_96482

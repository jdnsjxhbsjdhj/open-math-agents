import OMAReductions.R_mo_424953_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped Manifold ContDiff

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Rado triangulation theorem for connected compact topological 2-manifolds. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (E 2) M],
    ∃ (m : ℕ) (T : Finset (Finset (Fin m))),
      (∀ t ∈ T, t.card = 3) ∧
      (∀ v : Fin m, ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
        Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
        (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
          ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})) ∧
      Nonempty (M ≃ₜ {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
        ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t})

/-- Smoothability of finite closed triangulated surfaces. -/
def H2 : Prop :=
  ∀ (m : ℕ) (T : Finset (Finset (Fin m))),
    (∀ t ∈ T, t.card = 3) →
    (∀ v : Fin m, ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
      Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
      (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
        ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})) →
    ∃ smoothCharts : ChartedSpace (E 2)
        {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t},
      letI : ChartedSpace (E 2)
        {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t} :=
        smoothCharts
      IsManifold 𝓘(ℝ, E 2) ∞
        {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

section

private noncomputable def pullbackChartedSpace {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (E n) N]
    (e : M ≃ₜ N) : ChartedSpace (E n) M where
  atlas := (fun φ : OpenPartialHomeomorph N (E n) => e.toOpenPartialHomeomorph.trans φ) ''
    atlas (E n) N
  chartAt x := e.toOpenPartialHomeomorph.trans (chartAt (E n) (e x))
  mem_chart_source x := by simp [mem_chart_source]
  chart_mem_atlas x := ⟨chartAt (E n) (e x), chart_mem_atlas _ _, rfl⟩

private lemma pullback_trans_eq {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (φ₁ φ₂ : OpenPartialHomeomorph N (E n)) :
    ((e.toOpenPartialHomeomorph.trans φ₁).symm.trans (e.toOpenPartialHomeomorph.trans φ₂)) =
      φ₁.symm.trans φ₂ := by
  apply OpenPartialHomeomorph.ext
  · intro u; simp
  · intro u; simp
  · ext u; simp

end

theorem main : H1 → H2 → OMA.R_mo_424953_R1_H3_R1.H2 := by
  intro h1 h2 M _ _ _ _ _ _
  obtain ⟨m, T, hcard, hlink, ⟨e⟩⟩ := h1 M
  obtain ⟨smoothCharts, hMan⟩ := h2 m T hcard hlink
  let : ChartedSpace (E 2)
    {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t} :=
    smoothCharts
  let : ChartedSpace (E 2) M := pullbackChartedSpace e
  refine ⟨pullbackChartedSpace e, { compatible := ?_ }⟩
  rintro _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
  rw [pullback_trans_eq]
  exact HasGroupoid.compatible hφ₁ hφ₂

end OMA.R_mo_424953_R1_H3_R1_H2_R1

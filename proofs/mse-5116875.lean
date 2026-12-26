import OMAStatements.S_mse_5116875
import Mathlib

open Manifold
open scoped Manifold ContDiff

namespace OMA_Helpers

lemma rp_sub : Subsingleton ↥(OMA.S_mse_5116875.RP 0) := by
  constructor
  rintro ⟨P, v, hv, rfl⟩ ⟨Q, w, hw, rfl⟩
  apply Subtype.ext
  funext i j
  fin_cases i; fin_cases j
  simp at hv hw ⊢
  rcases hv with h | h <;> rcases hw with h' | h' <;> simp [h, h']

lemma cp_sub : Subsingleton ↥(OMA.S_mse_5116875.CP 0) := by
  constructor
  rintro ⟨P, v, hv, rfl⟩ ⟨Q, w, hw, rfl⟩
  apply Subtype.ext
  funext i j
  fin_cases i; fin_cases j
  have hv' : ‖v 0‖ ^ 2 = 1 := by simpa using hv
  have hw' : ‖w 0‖ ^ 2 = 1 := by simpa using hw
  change v 0 * (starRingEnd ℂ) (v 0) = w 0 * (starRingEnd ℂ) (w 0)
  rw [Complex.mul_conj', Complex.mul_conj']
  exact_mod_cast hv'.trans hw'.symm

lemma rp_ne : Nonempty ↥(OMA.S_mse_5116875.RP 0) :=
  ⟨⟨_, fun _ => 1, by simp, rfl⟩⟩

lemma cp_ne : Nonempty ↥(OMA.S_mse_5116875.CP 0) :=
  ⟨⟨_, fun _ => 1, by simp, rfl⟩⟩

lemma diffeo (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    (h : Subsingleton M) (h' : Nonempty M) :
    Nonempty (Diffeomorph (𝓡 0) (𝓡 0) M (EuclideanSpace ℝ (Fin 0)) ∞) := by
  obtain ⟨x⟩ := h'
  exact ⟨{ toFun := fun _ => 0
           invFun := fun _ => x
           left_inv := fun _ => Subsingleton.elim _ _
           right_inv := fun _ => Subsingleton.elim _ _
           contMDiff_toFun := contMDiff_const
           contMDiff_invFun := contMDiff_const }⟩

lemma dim_zero (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (h : Subsingleton M) (h' : Nonempty M) : d = 0 := by
  obtain ⟨x⟩ := h'
  by_contra hd
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x
  have he : e.target = {e x} := by
    ext y
    constructor
    · intro hy
      have := e.right_inv hy
      rw [Set.mem_singleton_iff, ← this, Subsingleton.elim (e.symm y) x]
    · rintro rfl
      exact e.map_source (mem_chart_source _ x)
  have ho := e.open_target
  rw [he] at ho
  exact not_isOpen_singleton (e x) ho

lemma contr_sub (M X : Type) [TopologicalSpace M] [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] (hs : Subsingleton X) (hn : Nonempty X)
    (f : ContinuousMap.HomotopyEquiv M X) : Subsingleton M ∧ Nonempty M := by
  obtain ⟨p⟩ := hn
  haveI : Unique X := ⟨⟨p⟩, fun _ => Subsingleton.elim _ _⟩
  haveI : ContractibleSpace M := f.contractibleSpace
  haveI : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
  exact ⟨PreconnectedSpace.trivial_of_discrete, inferInstance⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mse_5116875.main := by
  constructor
  · intro d M _ _ _ h
    have key : Subsingleton M ∧ Nonempty M := by
      rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · haveI := rp_sub
        exact ⟨f.injective.subsingleton, rp_ne.map f.symm⟩
      · haveI := cp_sub
        exact ⟨f.injective.subsingleton, cp_ne.map f.symm⟩
    have hd := dim_zero d M key.1 key.2
    subst hd
    exact ⟨rfl, diffeo M key.1 key.2⟩
  · intro M _ _ _ h
    have key : Subsingleton M ∧ Nonempty M := by
      rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact contr_sub M _ rp_sub rp_ne f
      · exact contr_sub M _ cp_sub cp_ne f
    exact diffeo M key.1 key.2

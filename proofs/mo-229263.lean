import OMAStatements.S_mo_229263
import Mathlib

-- Proof of mo-229263 by @YevhenDiachenko0. Statement by @samuelkahessay (statements/mo-229263.lean, PR #300388).
-- closure(graph N) <= graph N-dagger (N symmetric, adjoint closed). Conversely for y in dom N-dagger:
-- y - R* y = Q* (N-dagger y), R* y in dom N, and w |-> (Q* w, w - S* w) maps dom N into graph N (so H into its
-- closure); adding gives (y, _) in the closure, and the closure is a graph inside graph N-dagger.

theorem OMA.solution : type_of% @OMA.S_mo_229263.main := by
  intro H _ _ _ N hT hsym hex
  obtain ⟨Q, R, S, hQ, hS, hQa, hRa⟩ := hex
  have hle : N ≤ N.adjoint := hsym.le_adjoint hT
  have hA : N.graph.topologicalClosure ≤ N.adjoint.graph :=
    Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hle)
      (LinearPMap.adjoint_isClosed hT)
  refine le_antisymm hA ?_
  have hadj : ∀ (y : N.adjoint.domain) (x : N.domain),
      inner ℂ (N.adjoint y) (x : H) = inner ℂ (y : H) (N x) :=
    LinearPMap.adjoint_isFormalAdjoint hT
  -- N (Q† v) = v - S† v on the domain (from Q N = 1 - S and symmetry)
  have hQN : ∀ (v : N.domain) (hv : ContinuousLinearMap.adjoint Q v ∈ N.domain),
      N ⟨_, hv⟩ = (v : H) - ContinuousLinearMap.adjoint S v := by
    intro v hv
    refine hT.eq_of_inner_left (𝕜 := ℂ) ?_
    intro u hu
    have h1 := hsym ⟨_, hv⟩ ⟨u, hu⟩
    rw [h1]
    simp only
    rw [ContinuousLinearMap.adjoint_inner_left, hS ⟨u, hu⟩, inner_sub_right, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left]
  -- φ w = (Q† w, w - S† w) maps the domain into the graph, hence everything into its closure
  let φ : H →L[ℂ] H × H :=
    (ContinuousLinearMap.adjoint Q).prod (ContinuousLinearMap.id ℂ H - ContinuousLinearMap.adjoint S)
  have hφ : ∀ v ∈ (N.domain : Set H), φ v ∈ (N.graph : Set (H × H)) := by
    intro v hv
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    refine ⟨⟨_, hQa ⟨v, hv⟩⟩, rfl, ?_⟩
    rw [hQN ⟨v, hv⟩ (hQa ⟨v, hv⟩)]
    rfl
  have hcl : ∀ w : H, φ w ∈ N.graph.topologicalClosure := by
    intro w
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    have hw : w ∈ closure (N.domain : Set H) := by rw [hT.closure_eq]; trivial
    exact closure_mono (Set.image_subset_iff.mpr hφ)
      (image_closure_subset_closure_image φ.continuous ⟨w, hw, rfl⟩)
  intro p hp
  rw [LinearPMap.mem_graph_iff] at hp
  obtain ⟨y, hy1, hy2⟩ := hp
  -- y - R† y = Q† (N† y)
  have h1 : (y : H) - ContinuousLinearMap.adjoint R y = ContinuousLinearMap.adjoint Q (N.adjoint y) := by
    refine hT.eq_of_inner_left (𝕜 := ℂ) ?_
    intro u hu
    obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff N).mp (hQ ⟨u, hu⟩)
    simp only at hw1 hw2
    rw [ContinuousLinearMap.adjoint_inner_left, ← hw1, hadj y w, hw2, inner_sub_right, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left]
  have hr : ((ContinuousLinearMap.adjoint R y, N ⟨_, hRa y⟩) : H × H) ∈ N.graph.topologicalClosure :=
    Submodule.le_topologicalClosure _ (N.mem_graph ⟨_, hRa y⟩)
  have hw := N.graph.topologicalClosure.add_mem hr (hcl (N.adjoint y))
  have hfst : ContinuousLinearMap.adjoint R y + ContinuousLinearMap.adjoint Q (N.adjoint y) = (y : H) := by
    rw [← h1, add_sub_cancel]
  have hwA := hA hw
  have hpA : ((y : H), N.adjoint y) ∈ N.adjoint.graph := N.adjoint.mem_graph y
  have e2 := LinearPMap.mem_graph_snd_inj' _ hpA hwA (by simp [φ, hfst])
  have hp' : p = ((y : H), N.adjoint y) := Prod.ext hy1.symm hy2.symm
  rw [hp']
  convert hw using 1
  exact Prod.ext (by simp [φ, hfst]) e2

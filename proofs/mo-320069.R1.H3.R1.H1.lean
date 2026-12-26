import OMAReductions.R_mo_320069_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_320069 RealInnerProductSpace

namespace OMA.P_mo_320069_R1_H3_R1_H1

private lemma isSym_symm {d : ℕ} {V : Finset (E d)} {g : E d ≃ₗᵢ[ℝ] E d}
    (hg : IsSym V g) : IsSym V g.symm := by
  intro x
  have h := hg (g.symm x)
  rw [g.apply_symm_apply] at h
  exact h.symm

private lemma isEdge_map {d : ℕ} {V : Finset (E d)} {g : E d ≃ₗᵢ[ℝ] E d}
    (hg : IsSym V g) {u w : E d} (h : IsEdge V u w) : IsEdge V (g u) (g w) := by
  rcases h with ⟨hu, hw, hne, c, hcuw, hlt⟩
  refine ⟨(hg u).mp hu, (hg w).mp hw, fun hEq => hne (g.injective hEq), g c, ?_, ?_⟩
  · rw [g.inner_map_map, g.inner_map_map, hcuw]
  · intro y hy hyu hyw
    have hgy : g.symm y ∈ V := (isSym_symm hg y).mp hy
    have h1 : g.symm y ≠ u := fun hEq => hyu (by rw [← hEq, g.apply_symm_apply])
    have h2 : g.symm y ≠ w := fun hEq => hyw (by rw [← hEq, g.apply_symm_apply])
    have hlt' := hlt (g.symm y) hgy h1 h2
    calc
      ⟪g c, y⟫ = ⟪g c, g (g.symm y)⟫ := by rw [g.apply_symm_apply]
      _ = ⟪c, g.symm y⟫ := g.inner_map_map c (g.symm y)
      _ < ⟪c, u⟫ := hlt'
      _ = ⟪g c, g u⟫ := (g.inner_map_map c u).symm

private lemma isEdge_map_iff {d : ℕ} {V : Finset (E d)} {g : E d ≃ₗᵢ[ℝ] E d}
    (hg : IsSym V g) (u w : E d) : IsEdge V (g u) (g w) ↔ IsEdge V u w := by
  constructor
  · intro h
    have h' := isEdge_map (isSym_symm hg) h
    simpa only [g.symm_apply_apply] using h'
  · exact isEdge_map hg

end OMA.P_mo_320069_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_320069_R1_H3_R1.H1 := by
  intro d n G v hv hEdge g hg
  let V : Finset (E d) := Finset.univ.image v
  have hmem : ∀ i : Fin n, ∃ j : Fin n, v j = g (v i) := by
    intro i
    have hgi : g (v i) ∈ V := (hg (v i)).mp (Finset.mem_image_of_mem v (Finset.mem_univ i))
    rcases Finset.mem_image.mp hgi with ⟨j, -, hj⟩
    exact ⟨j, hj⟩
  have hmemInv : ∀ i : Fin n, ∃ j : Fin n, v j = g.symm (v i) := by
    intro i
    have hgi : g.symm (v i) ∈ V :=
      (OMA.P_mo_320069_R1_H3_R1_H1.isSym_symm hg (v i)).mp
        (Finset.mem_image_of_mem v (Finset.mem_univ i))
    rcases Finset.mem_image.mp hgi with ⟨j, -, hj⟩
    exact ⟨j, hj⟩
  let f : Fin n → Fin n := fun i => (hmem i).choose
  let fInv : Fin n → Fin n := fun i => (hmemInv i).choose
  have hf : ∀ i, v (f i) = g (v i) := fun i => (hmem i).choose_spec
  have hfInv : ∀ i, v (fInv i) = g.symm (v i) := fun i => (hmemInv i).choose_spec
  have hleft : Function.LeftInverse fInv f := by
    intro i
    apply hv
    rw [hfInv (f i), hf i, g.symm_apply_apply]
  have hright : Function.RightInverse fInv f := by
    intro i
    apply hv
    rw [hf (fInv i), hfInv i, g.apply_symm_apply]
  let e : Fin n ≃ Fin n := ⟨f, fInv, hleft, hright⟩
  let σ : G ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro i j
        change G.Adj (f i) (f j) ↔ G.Adj i j
        rw [← hEdge (f i) (f j), ← hEdge i j, hf i, hf j]
        exact OMA.P_mo_320069_R1_H3_R1_H1.isEdge_map_iff hg (v i) (v j) }
  refine ⟨σ, ?_⟩
  intro i
  exact (hf i).symm

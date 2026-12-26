import OMAStatements.S_mo_132941
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132941.main := by
  refine ⟨?_, ?_⟩
  · intro b1 b2 h10 h01 pg c1sq h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro G _ hG A _ φ
    have h : commutator G ≤ φ.ker := Abelianization.commutator_subset_ker φ
    ext g
    have hg : g ∈ commutator G := by rw [hG]; exact Subgroup.mem_top g
    exact MonoidHom.mem_ker.mp (h hg)

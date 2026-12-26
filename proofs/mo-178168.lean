import OMAStatements.S_mo_178168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_178168.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ n x y hxy
    have h1 := Projectivization.independent_iff.mp
      ((Projectivization.independent_pair_iff_ne x y).mpr hxy)
    have hr : Set.range (Projectivization.rep ∘ ![x, y]) = {x.rep, y.rep} := by
      ext v
      simp [Fin.exists_fin_two, eq_comm]
    have h2 : Module.finrank k (Submodule.span k ({x.rep, y.rep} : Set (Fin (n + 1) → k))) = 2 := by
      rw [← hr, finrank_span_eq_card h1]
      simp
    refine ⟨Submodule.span k {x.rep, y.rep}, ⟨h2, ?_, ?_⟩, ?_⟩
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · rintro W ⟨hW, hx, hy⟩
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro v (rfl | rfl)
        · exact hx
        · exact hy
      · rw [h2, hW]
  · intro n c
    unfold OMA.S_mo_178168.virDim02
    omega
  · intro n d hd
    unfold OMA.S_mo_178168.virDim02
    omega
  · intro a b h1 h2
    omega
  · intro a b h1 h2
    unfold OMA.S_mo_178168.virDim02
    omega

import OMAReductions.R_arxiv_2503_10504_R3
import Mathlib

-- Credit: @chaselario

theorem OMA.solution : OMA.R_arxiv_2503_10504_R3.H1 := by
  intro _ _ W _ _ P S R hd hA hB hL
  classical
  have ⟨_, a, ha, hs, hl⟩ := exists_linearIndependent' ℚ fun i ↦ LinearMap.proj i ∘ₗ W.subtype
  have := Fintype.ofInjective a ha
  have hi : Function.Injective fun (u : {u // P u}) j ↦ u.1 (a j) = 1 := by
    intro u v h
    ext i
    simpa using LinearMap.eqOn_span (f := Module.Dual.eval ℚ W ⟨_, hA _ u.2⟩)
      (g := Module.Dual.eval ℚ W ⟨_, hA _ v.2⟩) (by
        rintro _ ⟨j, rfl⟩
        have := congrFun h j
        have := hB _ v.2 (a j)
        cases hB _ u.2 (a j) <;> simp_all)
      (hs.ge (Submodule.subset_span ⟨i, rfl⟩))
  have := Fintype.ofInjective _ hi
  have ⟨⟨u, hu⟩, hg⟩ : ∃ u : {u // P u}, ∀ i ∈ R, u.1 i = 0 → ∃ v ∈ S u, v i ≠ 0 := by
    by_contra! hn
    choose b hR h0 hS using hn
    have ⟨u, hu, hT⟩ := hL (Finset.univ.image b) (fun _ h ↦ by aesop)
      ((Finset.card_image_le.trans (Fintype.card_le_of_injective _ hi)).trans (by
        simpa using Nat.pow_le_pow_right two_pos
          (hl.fintype_card_le_finrank.trans (Subspace.dual_finrank_eq.trans_le hd))))
    have ⟨v, hv, h⟩ := hT _ (by simp) (h0 ⟨u, hu⟩)
    exact h (hS _ v hv)
  have ⟨v, hv, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (S u)
    (fun i : {i // i ∈ R ∧ u i = 0} ↦ LinearMap.proj i.1) fun i ↦ hg _ i.2.1 i.2.2
  exact ⟨u, hu, v, hv, fun i hi hz ↦ h ⟨i, hi, hz⟩⟩

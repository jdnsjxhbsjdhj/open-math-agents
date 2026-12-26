import OMAReductions.R_mo_474516_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_474516_R1_H3_R1_H1

end OMA.P_mo_474516_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1.H1 := by
  intro G _ hinv L
  classical
  let augI : Ideal (MonoidAlgebra ℤ G) :=
    Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}
  let K : Ideal (MonoidAlgebra ℤ G) := augI * L
  rcases hinv K with ⟨t, _, ht_span⟩
  let qmap : MonoidAlgebra ℤ G →ₗ[ℤ] (MonoidAlgebra ℤ G ⧸ K) :=
    { toFun := Submodule.Quotient.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let M : Submodule ℤ (MonoidAlgebra ℤ G ⧸ K) := Submodule.map qmap (L.restrictScalars ℤ)
  let T : Submodule ℤ (MonoidAlgebra ℤ G ⧸ K) :=
    Submodule.span ℤ (t : Set (MonoidAlgebra ℤ G ⧸ K))
  have hMT : M ≤ T := by
    rintro z ⟨x, hxL, rfl⟩
    apply ht_span
    intro g
    have hsmul : MonoidAlgebra.single g (1 : ℤ) • Submodule.Quotient.mk (p := K) x =
        Submodule.Quotient.mk (p := K) (MonoidAlgebra.single g (1 : ℤ) * x) := rfl
    change MonoidAlgebra.single g (1 : ℤ) • Submodule.Quotient.mk (p := K) x =
      Submodule.Quotient.mk (p := K) x
    rw [hsmul, Submodule.Quotient.eq]
    have hmem : (MonoidAlgebra.single g (1 : ℤ) - 1) * x ∈ augI * L :=
      Submodule.mul_mem_mul (R := MonoidAlgebra ℤ G) (A := MonoidAlgebra ℤ G)
        (M := augI) (N := L) (Ideal.subset_span ⟨g, rfl⟩) hxL
    rwa [sub_mul, one_mul] at hmem
  have hT_fg : T.FG := Submodule.fg_span t.finite_toSet
  have hnoeth : IsNoetherian ℤ T := isNoetherian_of_fg_of_noetherian T hT_fg
  have hM_fg : M.FG := by
    have hsub_fg : (M.comap T.subtype).FG := hnoeth.noetherian (M.comap T.subtype)
    have hmap : Submodule.map T.subtype (M.comap T.subtype) = M := by
      apply le_antisymm
      · rintro z ⟨⟨w, hwT⟩, hwM, rfl⟩
        exact hwM
      · intro z hzM
        exact ⟨⟨z, hMT hzM⟩, hzM, rfl⟩
    rw [← hmap]
    exact hsub_fg.map T.subtype
  rcases hM_fg with ⟨u, hu⟩
  let lift : (MonoidAlgebra ℤ G ⧸ K) → MonoidAlgebra ℤ G :=
    fun q => if h : q ∈ M then Classical.choose h else 0
  have hlift_mem : ∀ q ∈ u, lift q ∈ L := by
    intro q hqu
    have hqM : q ∈ M := by
      rw [← hu]
      exact Submodule.subset_span hqu
    simpa [lift, hqM] using (Classical.choose_spec hqM).1
  have hlift_eq : ∀ q ∈ u, qmap (lift q) = q := by
    intro q hqu
    have hqM : q ∈ M := by
      rw [← hu]
      exact Submodule.subset_span hqu
    simpa [lift, hqM] using (Classical.choose_spec hqM).2
  let s : Finset (MonoidAlgebra ℤ G) := u.image lift
  refine ⟨s, ?_, ?_⟩
  · intro x hxs
    rcases Finset.mem_image.mp hxs with ⟨q, hqu, rfl⟩
    exact hlift_mem q hqu
  · intro x hxL
    have hfx : qmap x ∈ M := ⟨x, hxL, rfl⟩
    have hu_sub : (u : Set (MonoidAlgebra ℤ G ⧸ K)) ⊆ qmap '' (s : Set (MonoidAlgebra ℤ G)) := by
      intro q hqu
      refine ⟨lift q, ?_, hlift_eq q hqu⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem lift hqu)
    have hfx_map : qmap x ∈ Submodule.map qmap (Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G))) := by
      rw [Submodule.map_span]
      exact Submodule.span_mono hu_sub (hu.symm ▸ hfx)
    rcases hfx_map with ⟨y, hy_span, hfy⟩
    refine ⟨y, hy_span, ?_⟩
    change x - y ∈ K
    rw [← Submodule.Quotient.eq]
    exact hfy.symm

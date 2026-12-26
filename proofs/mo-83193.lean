import OMAStatements.S_mo_83193
import Mathlib

open Module Submodule

namespace OMA_Helpers

theorem fr {K V U : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup U] [Module K U] (f : V →ₗ[K] U) (C W : Submodule K V) (hW : W ≤ C)
    (h : ∀ x ∈ C, f x = 0 ↔ x ∈ W) :
    finrank K (C.map f) + finrank K W = finrank K C := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict C)
  have h2 : LinearMap.ker (f.domRestrict C) = W.comap C.subtype := by
    ext x
    simpa using h x.1 x.2
  rw [LinearMap.range_domRestrict, h2, (Submodule.comapSubtypeEquivOfLe hW).finrank_eq] at h1
  exact h1

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_83193.main := by
  intro K V _ _ _ _ A B W hA hB hd
  constructor
  · obtain ⟨C, hC⟩ := Submodule.exists_isCompl (A ⊔ B)
    have hC0 : ∀ x ∈ C, x ∈ A ⊔ B → x = 0 := fun x h1 h2 =>
      (Submodule.disjoint_def.1 hC.disjoint) x h2 h1
    have hWI : W ≤ A ⊓ B := le_inf hA hB
    have hker : ∀ x ∈ A ⊓ B, (W ⊔ C).mkQ x = 0 ↔ x ∈ W := by
      intro x hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro h
        obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.1 h
        have hw' : w ∈ A ⊔ B := Submodule.mem_sup_left (hA hw)
        have hx' : w + c ∈ A ⊔ B := Submodule.mem_sup_left hx.1
        have : c = 0 := hC0 c hc ((Submodule.add_mem_iff_right _ hw').1 hx')
        simpa [this] using hw
      · exact fun h => Submodule.mem_sup_left h
    have h1 := OMA_Helpers.fr (W ⊔ C).mkQ (A ⊓ B) W hWI hker
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
    have h3 := Submodule.finrank_add_eq_of_isCompl hC
    have h4 : finrank K ((A ⊓ B).map (W ⊔ C).mkQ) = finrank K C := by omega
    let g := LinearEquiv.ofFinrankEq _ _ h4
    obtain ⟨G, hG⟩ := LinearMap.exists_extend g.toLinearMap
    let ψ : V →ₗ[K] V := C.subtype ∘ₗ G ∘ₗ (W ⊔ C).mkQ
    have hψC : ∀ x, ψ x ∈ C := fun x => (G ((W ⊔ C).mkQ x)).2
    have hψ0 : ∀ x ∈ W ⊔ C, ψ x = 0 := by
      intro x hx
      have : (W ⊔ C).mkQ x = 0 := by
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change ((G ((W ⊔ C).mkQ x) : C) : V) = 0
      rw [this]; simp
    have hψψ : ∀ x, ψ (ψ x) = 0 := fun x => hψ0 _ (Submodule.mem_sup_right (hψC x))
    have hψI : ∀ x ∈ A ⊓ B, ψ x = 0 → x ∈ W := by
      intro x hx h
      rw [← hker x hx]
      have h5 := LinearMap.congr_fun hG ⟨(W ⊔ C).mkQ x, Submodule.mem_map_of_mem hx⟩
      have h6 : G ((W ⊔ C).mkQ x) = 0 := Subtype.ext h
      have h7 : g ⟨(W ⊔ C).mkQ x, Submodule.mem_map_of_mem hx⟩ = 0 := h5.symm.trans h6
      exact congrArg Subtype.val (g.map_eq_zero_iff.1 h7)
    have hψW : ∀ w ∈ W, ψ w = 0 := fun w hw => hψ0 w (Submodule.mem_sup_left hw)
    clear_value ψ
    refine ⟨ψ, LinearMap.ext hψψ, hψW, fun t => ?_⟩
    have hinj : Function.Injective (LinearMap.id + t • ψ : V →ₗ[K] V) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx' : x + t • ψ x = 0 := hx
      have h5 := congrArg ψ hx'
      rw [map_add, map_smul, hψψ, smul_zero, add_zero, map_zero] at h5
      rwa [h5, smul_zero, add_zero] at hx'
    have hWm : W ≤ B.map (LinearMap.id + t • ψ) := fun w hw =>
      ⟨w, hB hw, by simp [hψW w hw]⟩
    refine ⟨⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩, hWm,
      (Submodule.equivMapOfInjective _ hinj B).finrank_eq.symm, fun ht => ?_⟩
    apply le_antisymm _ (le_inf hA hWm)
    rintro _ ⟨hxA, b, hb, rfl⟩
    have hxA' : b + t • ψ b ∈ A := hxA
    have hb' : b ∈ A ⊔ B := Submodule.mem_sup_right hb
    have h5 : t • ψ b ∈ A ⊔ B :=
      (Submodule.add_mem_iff_right _ hb').1 (Submodule.mem_sup_left hxA')
    have h6 : ψ b = 0 := hC0 _ (hψC b) ((Submodule.smul_mem_iff _ ht).1 h5)
    rw [h6, smul_zero, add_zero] at hxA'
    have h7 := hψI b ⟨hxA', hb⟩ h6
    simpa [h6] using h7
  · refine ⟨(Submodule.comapMkQRelIso W).symm, fun C => ?_⟩
    obtain ⟨D, rfl⟩ := (Submodule.comapMkQRelIso W).surjective C
    have h := OMA_Helpers.fr W.mkQ (D.comap W.mkQ) W (Submodule.le_comap_mkQ W D)
      (fun x _ => by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero])
    rw [Submodule.map_comap_eq_of_surjective W.mkQ_surjective] at h
    have hs := OrderIso.symm_apply_apply (Submodule.comapMkQRelIso W) D
    exact (congrArg (fun E : Submodule K (V ⧸ W) => finrank K E + finrank K W) hs).trans h

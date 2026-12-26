import OMAStatements.S_mo_508589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_508589.main := by
  refine ⟨fun p q i hp hq hpq ↦ ⟨by omega, by omega⟩, ?_⟩
  intro K A B D _ _ _ _ _ _ _ _ _ _ tn pd
  dsimp only
  let pair : A →ₗ[K] Module.Dual K D :=
    { toFun := fun a ↦ (tn a).comp pd.toLinearMap
      map_add' := fun a₁ a₂ ↦ by ext d; simp
      map_smul' := fun r a ↦ by ext d; simp }
  have hbij : Function.Bijective pair := by
    constructor
    · intro a₁ a₂ h
      apply tn.injective
      ext b
      have := congrArg (fun f : Module.Dual K D ↦ f (pd.symm b)) h
      simpa [pair] using this
    · intro φ
      refine ⟨tn.symm (φ.comp pd.symm.toLinearMap), ?_⟩
      ext d
      simp [pair]
  have hleft : ∀ a : A, (∀ d : D, pair a d = 0) → a = 0 := fun a ha ↦
    hbij.1 (by ext d; simpa using ha d)
  have hright : ∀ d : D, (∀ a : A, pair a d = 0) → d = 0 := fun d hd ↦ by
    apply pd.injective
    rw [map_zero]
    by_contra hne
    let bB := Module.finBasis K B
    have hne' : bB.repr (pd d) ≠ 0 := fun h ↦ hne (bB.repr.injective (by rwa [map_zero]))
    obtain ⟨i, hi⟩ : ∃ i, bB.repr (pd d) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne' (Finsupp.ext hall)
    exact hi (by simpa [pair] using hd (tn.symm (bB.coord i)))
  have hflip_inj : Function.Injective pair.flip := fun d₁ d₂ h ↦ by
    have : pair.flip (d₁ - d₂) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hright (d₁ - d₂) fun a ↦ by
      have ha := congrArg (fun f : Module.Dual K A ↦ f a) this
      simpa [LinearMap.flip_apply] using ha)
  have hdim_eq : Module.finrank K D = Module.finrank K (Module.Dual K A) := by
    have h1 : Module.finrank K D = Module.finrank K B := pd.finrank_eq
    have h2 : Module.finrank K A = Module.finrank K (Module.Dual K B) := tn.finrank_eq
    have h3 : Module.finrank K (Module.Dual K B) = Module.finrank K B := Subspace.dual_finrank_eq
    have h4 : Module.finrank K (Module.Dual K A) = Module.finrank K A := Subspace.dual_finrank_eq
    omega
  have hflip_bij : Function.Bijective pair.flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hflip_inj |> fun hs ↦ ⟨hflip_inj, hs⟩
  exact ⟨hbij, hflip_bij, hleft, hright⟩

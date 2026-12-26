import OMAStatements.S_mo_98323
import Mathlib

open scoped Manifold

theorem OMA.solution : type_of% @OMA.S_mo_98323.main := by
  intro n hn M _ _ Z hZ
  refine ⟨fun hM => ?_, ?_⟩
  · by_contra hne
    rw [not_isEmpty_iff] at hne
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have ho : IsOpen (Set.range Z) := hZ.isOpenMap.isOpen_range
    have hc : IsCompact (Set.range Z) := isCompact_range hZ.continuous
    have hu : Set.range Z = Set.univ :=
      IsClopen.eq_univ ⟨hc.isClosed, ho⟩ (Set.range_nonempty Z)
    rw [hu] at hc
    exact noncompact_univ (Fin n → ℂ) hc
  · intro d X _ _ _ _ _ f hf hd x y
    have hconst : ∀ a b : X, (Z ∘ f) a = (Z ∘ f) b := fun a b =>
      hd.apply_eq_of_compactSpace a b
    have h := IsSeparatedMap.eq_of_comp_eq (T2Space.isSeparatedMap Z)
      hZ.isLocallyInjective hf (continuous_const (y := f y))
      (funext fun a => hconst a y) y rfl
    exact congrFun h x

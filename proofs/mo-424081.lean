import OMAStatements.S_mo_424081
import Mathlib

open OMA.S_mo_424081

private theorem sep_points_C.{u} {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) : ∃ g : C(X, ℂ), g x₁ = 0 ∧ g x₂ = 1 := by
  have h1 : IsClosed ({x₁} : Set X) := isClosed_singleton
  have h2 : IsClosed ({x₂} : Set X) := isClosed_singleton
  have hd : Disjoint ({x₁} : Set X) ({x₂} : Set X) := Set.disjoint_singleton.mpr hne
  rcases exists_continuous_zero_one_of_isClosed h1 h2 hd with ⟨f, hf0, hf1, _⟩
  refine ⟨⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩, ?_, ?_⟩
  · simp [hf0 (Set.mem_singleton x₁)]
  · simp [hf1 (Set.mem_singleton x₂)]

theorem OMA.solution : type_of% @OMA.S_mo_424081.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y Z _ _ _ f g
    exact ⟨by ext h x; rfl, by ext h x; rfl⟩
  · intro X Y _ _ _ _ _ _ f
    constructor
    · constructor
      · intro hinj y
        by_contra hnot
        have hclosed : IsClosed (Set.range f) := (isCompact_range f.continuous).isClosed
        have hd : Disjoint (Set.range f) ({y} : Set Y) :=
          Set.disjoint_singleton_right.mpr hnot
        rcases exists_continuous_zero_one_of_isClosed hclosed isClosed_singleton hd with ⟨h, h0, h1, _⟩
        let g : C(Y, ℂ) := ⟨fun z => (h z : ℂ), Complex.continuous_ofReal.comp h.continuous⟩
        have hpull : pullback f g = pullback f 0 := by
          ext x
          change (h (f x) : ℂ) = 0
          simp [h0 (Set.mem_range_self x)]
        have hg0 : g = 0 := hinj hpull
        have hgy : g y = 0 := by rw [hg0]; rfl
        have hgy1 : g y = 1 := by change (h y : ℂ) = 1; simp [h1 (Set.mem_singleton y)]
        rw [hgy1] at hgy
        exact one_ne_zero hgy
      · intro hsurj g₁ g₂ heq
        ext y
        rcases hsurj y with ⟨x, rfl⟩
        exact DFunLike.congr_fun heq x
    · constructor
      · intro hsurj x₁ x₂ hfx
        by_contra hne
        rcases sep_points_C hne with ⟨h, h1, h2⟩
        rcases hsurj h with ⟨g, hg⟩
        have hg1 : g (f x₁) = 0 := (DFunLike.congr_fun hg x₁).trans h1
        have hg2 : g (f x₂) = 1 := (DFunLike.congr_fun hg x₂).trans h2
        rw [hfx, hg2] at hg1
        exact one_ne_zero hg1
      · intro hinj h
        have hclosed : IsClosed (Set.range f) := (isCompact_range f.continuous).isClosed
        let e : X ≃ₜ Set.range f :=
          (f.continuous.isClosedEmbedding hinj).toHomeomorph
        let hre : C(Set.range f, ℝ) := ⟨fun z => (h (e.symm z)).re, Complex.continuous_re.comp (h.continuous.comp e.symm.continuous)⟩
        let him : C(Set.range f, ℝ) := ⟨fun z => (h (e.symm z)).im, Complex.continuous_im.comp (h.continuous.comp e.symm.continuous)⟩
        rcases ContinuousMap.exists_restrict_eq hclosed hre with ⟨gre, hgre⟩
        rcases ContinuousMap.exists_restrict_eq hclosed him with ⟨gim, hgim⟩
        refine ⟨⟨fun y => (gre y : ℂ) + (gim y : ℂ) * Complex.I,
          (Complex.continuous_ofReal.comp gre.continuous).add ((Complex.continuous_ofReal.comp gim.continuous).mul continuous_const)⟩, ?_⟩
        ext x
        have he1 : gre (f x) = (h x).re := by
          have := DFunLike.congr_fun hgre ⟨f x, Set.mem_range_self x⟩
          have heq_s : e.symm ⟨f x, Set.mem_range_self x⟩ = x := e.symm_apply_apply x
          simpa [hre, heq_s] using this
        have he2 : gim (f x) = (h x).im := by
          have := DFunLike.congr_fun hgim ⟨f x, Set.mem_range_self x⟩
          have heq_s : e.symm ⟨f x, Set.mem_range_self x⟩ = x := e.symm_apply_apply x
          simpa [him, heq_s] using this
        change (gre (f x) : ℂ) + (gim (f x) : ℂ) * Complex.I = h x
        rw [he1, he2, Complex.re_add_im]
  · intro X Y _ _ _ _ _ _
    constructor
    · intro x₁ x₂ heq
      by_contra hne
      rcases sep_points_C hne with ⟨g, h1, h2⟩
      have := DFunLike.congr_fun heq g
      change g x₁ = g x₂ at this
      rw [h1, h2] at this
      exact zero_ne_one this
    · intro f g heq
      ext x
      by_contra hne
      rcases sep_points_C hne with ⟨h, h1, h2⟩
      have := DFunLike.congr_fun (DFunLike.congr_fun heq h) x
      change h (f x) = h (g x) at this
      rw [h1, h2] at this
      exact zero_ne_one this
  · intro X Y Z _ _ _ f g M
    rfl

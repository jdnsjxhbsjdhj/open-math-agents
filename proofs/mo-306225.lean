import OMAStatements.S_mo_306225

open CategoryTheory CategoryTheory.Limits OMA.S_mo_306225

namespace OMA_Helpers

universe u v

variable {D : Type u} [Category.{v} D] [Preadditive D]

lemma faithful_zero (S : ShiftAddCat D) (n : ℤ) (hn : n = 0) {X Y : D} (f : X ⟶ Y)
    (h : S.shiftHom n f = 0) : f = 0 := by
  subst hn
  have h1 := S.shift_zero_nat f
  rw [h, zero_comp] at h1
  rw [← cancel_epi (S.shift_zero X).hom, ← h1, comp_zero]

lemma faithful (S : ShiftAddCat D) (n : ℤ) {X Y : D} (f : X ⟶ Y)
    (h : S.shiftHom n f = 0) : f = 0 := by
  apply faithful_zero S (-n + n) (by omega) f
  have h1 := S.shift_add_nat (-n) n f
  rw [h, S.shift_zero_hom, zero_comp] at h1
  rw [← cancel_epi (S.shift_add (-n) n X).hom, ← h1, comp_zero]

lemma orth_of_eq (S : ShiftAddCat D) (T X : D) (hX : X ∈ RightOrth S T) (n : ℤ)
    (f : S.shiftObj n T ⟶ X) : f = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, n = -i := ⟨-n, by omega⟩
  exact hX i f

lemma unshift (S : ShiftAddCat D) (X : D) (n : ℤ) (hn : n = 0) :
    Nonempty (S.shiftObj n X ≅ X) := by
  subst hn
  exact ⟨S.shift_zero X⟩

lemma orth_shift (S : ShiftAddCat D) (T : D) (k : ℤ) (X : D) (hX : X ∈ RightOrth S T) :
    S.shiftObj k X ∈ RightOrth S T := by
  intro i f
  apply faithful S (-k) f
  obtain ⟨e⟩ := unshift S X (-k + k) (by omega)
  have h := orth_of_eq S T X hX (-k + -i)
    ((S.shift_add (-k) (-i) T).inv ≫ S.shiftHom (-k) f ≫ (S.shift_add (-k) k X).hom ≫ e.hom)
  rw [← cancel_epi (S.shift_add (-k) (-i) T).inv,
    ← cancel_mono ((S.shift_add (-k) k X).hom ≫ e.hom)]
  simpa using h

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_306225.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D _ _ S T
    refine ⟨?_, OMA_Helpers.orth_shift S T, ?_, ?_⟩
    · rintro X Y ⟨e⟩ hX i f
      rw [← cancel_mono e.inv, zero_comp]
      exact hX i _
    · intro X Y i r hir hY j f
      rw [← Category.comp_id f, ← hir, ← Category.assoc, hY j (f ≫ i), zero_comp]
    · intro A B C f g hex hA hC i h
      obtain ⟨a, rfl⟩ := hex _ h (hC i _)
      rw [hA i a, zero_comp]
  · intro D _ _ _ S A B
    ext X
    constructor
    · intro hX
      refine ⟨fun i f => ?_, fun i f => ?_⟩
      · rw [← Category.id_comp f, ← S.shift_id, ← biprod.inl_fst (X := A) (Y := B),
          S.shift_comp, Category.assoc, hX i (S.shiftHom (-i) biprod.fst ≫ f), comp_zero]
      · rw [← Category.id_comp f, ← S.shift_id, ← biprod.inr_snd (X := A) (Y := B),
          S.shift_comp, Category.assoc, hX i (S.shiftHom (-i) biprod.snd ≫ f), comp_zero]
    · rintro ⟨hA, hB⟩ i f
      rw [← Category.id_comp f, ← S.shift_id, ← biprod.total, S.shift_add_hom,
        S.shift_comp, S.shift_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
        hA i (S.shiftHom (-i) biprod.inl ≫ f), hB i (S.shiftHom (-i) biprod.inr ≫ f),
        comp_zero, comp_zero, add_zero]
  · intro D _ _ _ S T
    constructor
    · intro h X hX
      by_contra hc
      push Not at hc
      exact hX (h X hc)
    · intro h X hX
      by_contra hc
      obtain ⟨i, f, hf⟩ := h X hc
      exact hf (hX i f)
  · intro D _ _ S T H h1 h2 X hX
    by_contra hc
    obtain ⟨m, hm, hl⟩ := h1 X hc
    obtain ⟨f, hf⟩ := h2 X hc m hm
    obtain ⟨i, g, hg⟩ := hl f hf
    exact hg (hX i g)
  · intro D _ _ S Z hZ
    constructor
    · intro h X
      apply h X
      intro i f
      rw [← Category.id_comp f, ← S.shift_id, hZ.eq_of_src (𝟙 Z) 0, S.shift_zero_hom, zero_comp]
    · intro h X _
      exact h X

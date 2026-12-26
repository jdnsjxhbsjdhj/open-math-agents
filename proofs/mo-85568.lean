import OMAStatements.S_mo_85568
open CategoryTheory Limits Pretriangulated
open OMA.S_mo_85568
namespace OMA_Helpers
section
variable {C : Type} [Category.{0} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

lemma idem_zero (T : Triangle C) (hT : T ∈ distTriang C) (e : T.obj₃ ⟶ T.obj₃) (he : e ≫ e = e)
    (h1 : T.mor₂ ≫ e = 0) (h2 : e ≫ T.mor₃ = 0) : e = 0 := by
  obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ T hT e h1
  rw [← he]
  nth_rw 2 [hu]
  rw [← Category.assoc, h2, zero_comp]

lemma indec (T : Triangle C) (hT : T ∈ distTriang C) (hf : T.mor₁ ≠ 0) (hA : Indec T.obj₁)
    (hX : Indec T.obj₂) (h0 : ∀ g : T.obj₂ ⟶ T.obj₁, g = 0)
    (h1 : ∀ g : T.obj₂ ⟶ T.obj₁⟦(1 : ℤ)⟧, g = 0) : Indec T.obj₃ := by
  intro e he
  obtain ⟨a, ha⟩ : ∃ a : T.obj₂ ⟶ T.obj₂, T.mor₂ ≫ e = a ≫ T.mor₂ :=
    Triangle.coyoneda_exact₃ T hT (T.mor₂ ≫ e) (h1 _)
  obtain ⟨b, hb1, hb2⟩ := complete_distinguished_triangle_morphism₁ T T hT hT a e ha
  have haa : a ≫ a = a := by
    have : (a ≫ a - a) ≫ T.mor₂ = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, ← ha, ← Category.assoc, ← ha, Category.assoc, he,
        sub_self]
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT _ this
    rw [h0 g, zero_comp] at hg
    exact sub_eq_zero.1 hg
  have hbb : b ≫ b = b := by
    have : T.mor₃ ≫ (b ≫ b - b)⟦(1 : ℤ)⟧' = 0 := by
      rw [Functor.map_sub, Preadditive.comp_sub, Functor.map_comp, ← Category.assoc, hb2,
        Category.assoc, hb2, ← Category.assoc, he, sub_self]
    obtain ⟨g, hg⟩ : ∃ g : T.obj₂⟦(1 : ℤ)⟧ ⟶ T.obj₁⟦(1 : ℤ)⟧,
        (b ≫ b - b)⟦(1 : ℤ)⟧' = (-(T.mor₁⟦(1 : ℤ)⟧')) ≫ g :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) _ this
    obtain ⟨g', rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective g
    rw [h0 g', Functor.map_zero, comp_zero] at hg
    exact sub_eq_zero.1 ((shiftFunctor C (1 : ℤ)).map_injective (hg.trans (Functor.map_zero _ _ _).symm))
  rcases hX a haa with rfl | rfl <;> rcases hA b hbb with rfl | rfl
  · left
    exact idem_zero T hT e he (by simpa using ha) (by simpa using hb2.symm)
  · exact absurd (by simpa using hb1.symm) hf
  · exact absurd (by simpa using hb1) hf
  · right
    have := idem_zero T hT (𝟙 _ - e) (by simp [he])
      (by simpa [sub_eq_zero] using ha.symm) (by simpa [sub_eq_zero] using hb2)
    exact (sub_eq_zero.1 this).symm

lemma decomp (W : C) (hW : Indec W) (Y Z : C) (b : BinaryBicone Y Z) (φ : b.pt ≅ W) :
    IsZero Y ∨ IsZero Z := by
  rcases hW (φ.inv ≫ b.fst ≫ b.inl ≫ φ.hom) (by simp) with h | h
  · left
    have := congrArg (fun t => b.inl ≫ φ.hom ≫ t ≫ φ.inv ≫ b.fst) h
    rw [IsZero.iff_id_eq_zero]
    simpa using this
  · right
    have := congrArg (fun t => b.inr ≫ φ.hom ≫ t ≫ φ.inv ≫ b.snd) h
    rw [IsZero.iff_id_eq_zero]
    simpa using this.symm

variable {R : Type} [Ring R] (E : C ⥤ ModuleCat.{0} R) [E.Additive] [E.IsHomological]

lemma ex (T : Triangle C) (hT : T ∈ distTriang C) (k : ℤ) :
    Function.Exact (E.map (T.mor₁⟦k⟧')) (E.map (T.mor₂⟦k⟧')) := by
  letI := Functor.ShiftSequence.tautological E ℤ
  have := E.homologySequence_exact₂ T hT k
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 this

lemma free_shift {X : C} (h : EFree E X) (a k : ℤ) : Module.Free R (E.obj (X⟦a⟧⟦k⟧)) :=
  haveI := h (a + k)
  Module.Free.of_equiv (E.mapIso ((shiftFunctorAdd C a k).app X)).toLinearEquiv

lemma map_zero_of_torsion (hR : ∀ (n : ℤ) (r : R), n ≠ 0 → n • r = 0 → r = 0) {X Y : C}
    (f : X ⟶ Y) (hf : Torsion f) (h : Module.Free R (E.obj Y)) : E.map f = 0 := by
  obtain ⟨n, hn, hf⟩ := hf
  have h2 : n • E.map f = 0 := by rw [← Functor.map_zsmul, hf, Functor.map_zero]
  ext x
  have h3 : n • (E.map f x) = 0 := by
    have := congrArg (fun t => t.hom x) h2
    simpa using this
  let B := Module.Free.chooseBasis R (E.obj Y)
  apply B.repr.injective
  ext j
  have h4 := congrArg (fun t => B.repr t j) h3
  simp only [map_zsmul, map_zero] at h4
  simpa using hR n _ hn (by simpa using h4)

lemma tors_shift {X Y : C} (f : X ⟶ Y) (hf : Torsion f) (k : ℤ) : Torsion (f⟦k⟧') := by
  obtain ⟨n, hn, hf⟩ := hf
  exact ⟨n, hn, by rw [← Functor.map_zsmul, hf, Functor.map_zero]⟩

lemma split {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M]
    [Module R N] [Module R P] [Module.Free R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Nonempty (N ≃ₗ[R] M × P) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  exact ⟨(hfg.splitSurjectiveEquiv hf ⟨s, hs⟩).1⟩

lemma part1 (hR : ∀ (n : ℤ) (r : R), n ≠ 0 → n • r = 0 → r = 0)
    (T : Triangle C) (hT : T ∈ distTriang C) (hf : Torsion T.mor₁) (hA : EFree E T.obj₁)
    (hX : EFree E T.obj₂) :
        EFree E T.obj₃ ∧
        (∀ k : ℤ, Function.Injective (E.map (T.mor₂⟦k⟧')) ∧
          Function.Exact (E.map (T.mor₂⟦k⟧')) (E.map (T.mor₃⟦k⟧')) ∧
          Function.Surjective (E.map (T.mor₃⟦k⟧'))) ∧
        Nonempty (E.obj T.obj₃ ≃ₗ[R] E.obj T.obj₂ × E.obj (T.obj₁⟦(1 : ℤ)⟧)) := by
  have key : ∀ k : ℤ, Function.Injective (E.map (T.mor₂⟦k⟧')) ∧
          Function.Exact (E.map (T.mor₂⟦k⟧')) (E.map (T.mor₃⟦k⟧')) ∧
          Function.Surjective (E.map (T.mor₃⟦k⟧')) := by
    intro k
    have hT1 := rot_of_distTriang _ hT
    have hT2 := rot_of_distTriang _ hT1
    refine ⟨?_, ex E _ hT1 k, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (ex E T hT k x).1 hx
      rw [map_zero_of_torsion E hR _ (tors_shift _ hf k) (hX k)]
      rfl
    · intro x
      refine (ex E _ hT2 k x).1 ?_
      have : E.map ((-(T.mor₁⟦(1 : ℤ)⟧'))⟦k⟧') = 0 := by
        rw [Functor.map_neg, Functor.map_neg,
          map_zero_of_torsion E hR _ (tors_shift _ (tors_shift _ hf 1) k) (free_shift E hX 1 k),
          neg_zero]
      change E.map ((-(T.mor₁⟦(1 : ℤ)⟧'))⟦k⟧') x = 0
      rw [this]
      rfl
  have sp : ∀ k : ℤ, Nonempty (E.obj (T.obj₃⟦k⟧) ≃ₗ[R] E.obj (T.obj₂⟦k⟧) × E.obj (T.obj₁⟦(1 : ℤ)⟧⟦k⟧)) := by
    intro k
    haveI := free_shift E hA 1 k
    exact split (E.map (T.mor₂⟦k⟧')).hom (E.map (T.mor₃⟦k⟧')).hom (key k).1 (key k).2.1 (key k).2.2
  refine ⟨fun k => ?_, key, ?_⟩
  · haveI := free_shift E hA 1 k
    haveI := hX k
    obtain ⟨s⟩ := sp k
    exact Module.Free.of_equiv s.symm
  · obtain ⟨s⟩ := sp 0
    let z := fun X : C => (E.mapIso ((shiftFunctorZero C ℤ).app X)).toLinearEquiv
    exact ⟨(z _).symm.trans (s.trans ((z _).prodCongr (z _)))⟩
end
end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_85568.main := by
  intro C _ _ _ _ _ _ R _ E _ _ hR
  refine ⟨fun T hT => part1 E hR T hT, fun T hT => ⟨?_, fun h => ?_⟩, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    rw [← Category.comp_id T.mor₁, ← hr, ← Category.assoc, comp_distTriang_mor_zero₁₂ T hT,
      zero_comp]
  · obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ T hT (𝟙 _) (by rw [h, zero_comp])
    exact ⟨r, hr.symm⟩
  · intro T hT hf hA hX h0 h1
    have := indec T hT hf hA hX h0 h1
    exact ⟨this, fun Y Z b _ ⟨φ⟩ => decomp _ this Y Z b φ⟩
  · intro X A f i p hT hf hA h0 hE hI n
    induction n with
    | zero => exact ⟨hE, hI⟩
    | succ n ih =>
      exact ⟨(part1 E hR _ (hT n) (hf n).2 (hA n).1 ih.1).1,
        indec _ (hT n) (hf n).1 (hA n).2 ih.2 (h0 n).1 (h0 n).2⟩

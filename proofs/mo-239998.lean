import OMAStatements.S_mo_239998

/-!
# A field theory with `Z(S¹ × Σ) = Map(Σ, BG)` is not a sigma model

Source: https://mathoverflow.net/questions/239998
Credit: @Kay0k1
-/

namespace Mo239998

open OMA.S_mo_239998 CategoryTheory LaurentPolynomial

section

variable {G : Type} [Group G]

/-- Maps from a simply connected space to `BG` are all isomorphic. -/
def isoTriv (F F' : Maps PUnit (SingleObj G)) : F ≅ F' :=
  NatIso.ofComponents (fun _ => Iso.refl (SingleObj.star G)) (by
    intro X Y f
    have hf : f = 𝟙 X := rfl
    subst hf
    erw [F.map_id, F'.map_id]
    rfl)

lemma no_target (Y : Type) [Groupoid.{0} Y] (e : Maps Circle₁ Y ≌ Maps PUnit (SingleObj G)) :
    Subsingleton G := by
  have hiso : ∀ F F' : Maps Circle₁ Y, Nonempty (F ≅ F') := fun F F' =>
    ⟨e.functor.preimageIso (isoTriv _ _)⟩
  let loop : ∀ y : Y, End y → Maps Circle₁ Y := fun y a => SingleObj.functor (zpowersHom (End y) a)
  have hloop : ∀ (y : Y) (a : End y), a = 𝟙 y := by
    intro y a
    obtain ⟨i⟩ := hiso (loop y a) (loop y (𝟙 y))
    have h := i.hom.naturality (X := SingleObj.star Circle₁) (Y := SingleObj.star Circle₁)
      (Multiplicative.ofAdd (1 : ℤ))
    have h1 : (loop y a).map (X := SingleObj.star Circle₁) (Y := SingleObj.star Circle₁)
        (Multiplicative.ofAdd (1 : ℤ)) = a := by
      change (zpowersHom (End y) a) (Multiplicative.ofAdd (1 : ℤ)) = a
      simp
    have h2 : (loop y (𝟙 y)).map (X := SingleObj.star Circle₁) (Y := SingleObj.star Circle₁)
        (Multiplicative.ofAdd (1 : ℤ)) = 𝟙 y := by
      change (zpowersHom (End y) (𝟙 y)) (Multiplicative.ofAdd (1 : ℤ)) = 𝟙 y
      simp
    rw [h1, h2] at h
    let j : y ⟶ y := i.hom.app (SingleObj.star Circle₁)
    have h' : a ≫ j = j ≫ 𝟙 y := h
    have h3 : a ≫ j = 𝟙 y ≫ j := by rw [h', Category.comp_id, Category.id_comp]
    exact (cancel_mono j).1 h3
  have hhom : ∀ (y z : Y) (a b : y ⟶ z), a = b := by
    intro y z a b
    have h := hloop y (a ≫ inv b)
    rwa [IsIso.comp_inv_eq, Category.id_comp] at h
  let F₀ : Maps PUnit (SingleObj G) := (Functor.const _).obj (SingleObj.star G)
  have hend : ∀ α β : F₀ ⟶ F₀, α = β := by
    intro α β
    apply e.inverse.map_injective
    ext x
    exact hhom _ _ _ _
  refine ⟨fun a b => ?_⟩
  have h := hend ((Functor.const _).map (X := SingleObj.star G) (Y := SingleObj.star G) a)
    ((Functor.const _).map (X := SingleObj.star G) (Y := SingleObj.star G) b)
  exact congrArg (fun α : F₀ ⟶ F₀ => α.app (SingleObj.star PUnit)) h

lemma target_triv [Subsingleton G] :
    Nonempty (Maps Circle₁ (SingleObj G) ≌ Maps PUnit (SingleObj G)) := by
  have hhom : ∀ (y z : SingleObj G) (a b : y ⟶ z), a = b := fun _ _ a b =>
    Subsingleton.elim (α := G) a b
  let P : Maps Circle₁ (SingleObj G) ⥤ Maps PUnit (SingleObj G) :=
    (Functor.const _).obj ((Functor.const _).obj (SingleObj.star G))
  have : P.Faithful := ⟨fun {F F'} α β _ => by
    ext x
    exact hhom _ _ _ _⟩
  have : P.Full := ⟨fun {F F'} β => ⟨{
    app := fun _ => (1 : G)
    naturality := fun _ _ _ => Subsingleton.elim (α := G) _ _ }, by
      ext x
      exact hhom _ _ _ _⟩⟩
  have : P.EssSurj := ⟨fun F => ⟨(Functor.const _).obj (SingleObj.star G), ⟨isoTriv _ _⟩⟩⟩
  have : P.IsEquivalence := {}
  exact ⟨P.asEquivalence⟩

end

lemma graded (h d : ℕ) :
    (∃ y : ℤ[T;T⁻¹], (1 + T 1) * surface h * y = surface h * (C (d : ℤ) * T (-1))) ↔ d = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    have h0 : surface h ≠ 0 := by
      intro h1
      have h2 := congrArg (eval₂ (RingHom.id ℤ) 1) h1
      simp only [surface, map_add, map_mul, map_one, eval₂_C, eval₂_T, one_zpow, Units.val_one,
        map_zero, RingHom.id_apply] at h2
      omega
    have h1 : (1 + T 1) * y = C (d : ℤ) * T (-1) := by
      apply mul_left_cancel₀ h0
      rw [← hy]
      ring
    have h2 := congrArg (eval₂ (RingHom.id ℤ) (-1)) h1
    simp only [map_add, map_mul, map_one, eval₂_C, eval₂_T, RingHom.id_apply] at h2
    simp at h2
    exact h2
  · rintro rfl
    exact ⟨0, by simp⟩

section

variable (Γ G : Type) [Group Γ] [Group G]

lemma pull_faithful : (pullback Γ G).Faithful := ⟨fun {F F'} α β h => by
  ext x
  exact congrArg (fun γ : (pullback Γ G).obj F ⟶ (pullback Γ G).obj F' =>
    γ.app (SingleObj.star _)) h⟩

lemma pull_full : (pullback Γ G).Full := ⟨fun {F F'} β => ⟨{
    app := fun _ => β.app (SingleObj.star _)
    naturality := fun x y f => β.naturality (X := SingleObj.star _) (Y := SingleObj.star _)
      (((1 : Circle₁), (f : Γ)) : Circle₁ × Γ) }, by
  ext x
  rfl⟩⟩

variable {Γ G}

lemma holonomy_iso {F F' : Maps (Circle₁ × Γ) (SingleObj G)} (i : F ≅ F') (t : Circle₁)
    (h : circleHolonomy F t = 1) : circleHolonomy F' t = 1 := by
  have h1 := i.hom.naturality (X := SingleObj.star _) (Y := SingleObj.star _)
    (((t, 1) : Circle₁ × Γ))
  let a : G := i.hom.app (SingleObj.star _)
  have h2 : a * circleHolonomy F t = circleHolonomy F' t * a := h1
  rw [h, mul_one] at h2
  exact (right_eq_mul.1 h2)

lemma holonomy_pull (F : Maps Γ (SingleObj G)) (t : Circle₁) :
    circleHolonomy ((pullback Γ G).obj F) t = 1 :=
  F.map_id (SingleObj.star _)

lemma essImage_iff (F : Maps (Circle₁ × Γ) (SingleObj G)) :
    (pullback Γ G).essImage F ↔ ∀ t, circleHolonomy F t = 1 := by
  constructor
  · rintro ⟨F₀, ⟨i⟩⟩ t
    exact holonomy_iso i t (holonomy_pull F₀ t)
  · intro h
    let ρ : Circle₁ × Γ →* G := (SingleObj.mapHom _ _).symm F
    have hρ : ∀ t, ρ (t, 1) = 1 := h
    refine ⟨SingleObj.mapHom _ _ (ρ.comp (MonoidHom.inr Circle₁ Γ)),
      ⟨NatIso.ofComponents (fun _ => Iso.refl (SingleObj.star G)) ?_⟩⟩
    intro x y f
    obtain ⟨t, γ⟩ := f
    have h1 : ρ (1, γ) = ρ (t, γ) := by
      have h2 : ((t, γ) : Circle₁ × Γ) = (t, 1) * (1, γ) := by simp
      rw [h2, map_mul, hρ, one_mul]
    change (1 : G) * ρ (1, γ) = ρ (t, γ) * 1
    rw [h1, one_mul, mul_one]

end

end Mo239998

open OMA.S_mo_239998 Mo239998 in
theorem OMA.solution : type_of% @OMA.S_mo_239998.main := by
  refine ⟨fun G _ => ⟨?_, fun _ => ?_⟩, graded, fun Γ G _ _ =>
    ⟨pull_full Γ G, pull_faithful Γ G, essImage_iff⟩⟩
  · rintro ⟨Y, _, ⟨e⟩⟩
    exact no_target Y e
  · exact ⟨CategoryTheory.SingleObj G, inferInstance, target_triv⟩

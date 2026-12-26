import OMAStatements.S_mo_474110
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated OMA.S_mo_474110

namespace Aux474110

universe w' x₁ x₂ y₁ y₂

/-! ### Serre functors commute with equivalences -/

section serre

variable {k : Type w'} [Field k] {C : Type y₁} [Category.{x₁} C] [Preadditive C] [Linear k C]
  {D : Type y₂} [Category.{x₂} D] [Preadditive D] [Linear k D]

theorem pair_ext (𝒮 : SerreFunctor k C) {X Y : C} {f g : Y ⟶ 𝒮.S.obj X}
    (h : ∀ u : X ⟶ Y, 𝒮.tr X (u ≫ f) = 𝒮.tr X (u ≫ g)) : f = g :=
  (𝒮.perfect X Y).1 (LinearMap.ext h)

theorem pair_surj (𝒮 : SerreFunctor k C) {X Y : C} (l : (X ⟶ Y) →ₗ[k] k) :
    ∃ f : Y ⟶ 𝒮.S.obj X, ∀ u : X ⟶ Y, 𝒮.tr X (u ≫ f) = l u := by
  obtain ⟨f, hf⟩ := (𝒮.perfect X Y).2 l
  exact ⟨f, fun u => LinearMap.congr_fun hf u⟩

variable (𝒮 : SerreFunctor k C) (𝒮' : SerreFunctor k D) (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear k]

/-- the functional u -> tr (F^-1 u) -/
noncomputable def fnl (X : C) : (F.obj X ⟶ F.obj (𝒮.S.obj X)) →ₗ[k] k where
  toFun u := 𝒮.tr X (F.preimage u)
  map_add' u v := by
    rw [← map_add]
    congr 1
    apply F.map_injective
    simp
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    apply F.map_injective
    simp [F.map_smul]

theorem theta_exists (X : C) : ∃ θ : F.obj (𝒮.S.obj X) ⟶ 𝒮'.S.obj (F.obj X),
    ∀ u : X ⟶ 𝒮.S.obj X, 𝒮'.tr (F.obj X) (F.map u ≫ θ) = 𝒮.tr X u := by
  obtain ⟨θ, h⟩ := pair_surj 𝒮' (fnl 𝒮 F X)
  refine ⟨θ, fun u => ?_⟩
  rw [h]
  change 𝒮.tr X (F.preimage (F.map u)) = _
  rw [F.preimage_map]

theorem serre_comm : Nonempty (𝒮.S ⋙ F ≅ F ⋙ 𝒮'.S) := by
  choose θ hθ using theta_exists 𝒮 𝒮' F
  have hiso : ∀ X, IsIso (θ X) := by
    intro X
    apply isIso_of_yoneda_map_bijective
    have key : ∀ Y : C, Function.Bijective (fun x : F.obj Y ⟶ F.obj (𝒮.S.obj X) => x ≫ θ X) := by
      intro Y
      constructor
      · intro f g hfg
        obtain ⟨f, rfl⟩ := F.map_surjective f
        obtain ⟨g, rfl⟩ := F.map_surjective g
        simp only at hfg
        congr 1
        apply pair_ext 𝒮
        intro u
        rw [← hθ, ← hθ, F.map_comp, F.map_comp, Category.assoc, Category.assoc, hfg]
      · intro g
        let l : (X ⟶ Y) →ₗ[k] k := 𝒮'.tr (F.obj X) ∘ₗ Linear.rightComp k (F.obj X) g ∘ₗ F.mapLinearMap k
        obtain ⟨f, hf⟩ := pair_surj 𝒮 l
        refine ⟨F.map f, ?_⟩
        apply pair_ext 𝒮'
        intro u
        obtain ⟨u, rfl⟩ := F.map_surjective u
        have h1 := hf u
        change _ = 𝒮'.tr (F.obj X) (F.map u ≫ g) at h1
        rw [← h1, ← hθ, F.map_comp, Category.assoc]
    intro T
    let e := F.objObjPreimageIso T
    constructor
    · intro f g hfg
      have h1 : (e.hom ≫ f) ≫ θ X = (e.hom ≫ g) ≫ θ X := by
        simp only [Category.assoc]
        exact congrArg (fun z => e.hom ≫ z) hfg
      exact (cancel_epi e.hom).1 ((key _).1 h1)
    · intro g
      obtain ⟨f, hf⟩ := (key (F.objPreimage T)).2 (e.hom ≫ g)
      refine ⟨e.inv ≫ f, ?_⟩
      simp only at hf ⊢
      rw [Category.assoc, hf, Iso.inv_hom_id_assoc]
  refine ⟨NatIso.ofComponents (fun X => @asIso _ _ _ _ (θ X) (hiso X)) ?_⟩
  intro X X' u
  change F.map (𝒮.S.map u) ≫ θ X' = θ X ≫ 𝒮'.S.map (F.map u)
  apply pair_ext 𝒮'
  intro h
  obtain ⟨h, rfl⟩ := F.map_surjective h
  rw [← Category.assoc, ← F.map_comp, hθ, ← Category.assoc, ← 𝒮'.tr_comm, ← Category.assoc, ← F.map_comp, hθ]
  exact (𝒮.tr_comm u h).symm

end serre

/-! ### Vanishing of Hom -/

section hom

variable {C : Type y₁} [Category.{x₁} C] [Preadditive C] {D : Type y₂} [Category.{x₂} D] [Preadditive D]

/-- all maps from X to Y vanish -/
def Z (X Y : C) : Prop := ∀ f : X ⟶ Y, f = 0

theorem Z_iso {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y') (h : Z X Y) : Z X' Y' := by
  intro f
  have h1 := h (e.hom ≫ f ≫ e'.inv)
  calc f = e.inv ≫ (e.hom ≫ f ≫ e'.inv) ≫ e'.hom := by simp
    _ = 0 := by rw [h1]; simp

theorem Z_map (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive] {X Y : C} : Z (F.obj X) (F.obj Y) ↔ Z X Y := by
  constructor
  · intro h f
    apply F.map_injective
    rw [h (F.map f), F.map_zero]
  · intro h f
    obtain ⟨f, rfl⟩ := F.map_surjective f
    rw [h f, F.map_zero]

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

theorem Z_shift {X Y : C} (j : ℤ) : Z (X⟦j⟧) (Y⟦j⟧) ↔ Z X Y := Z_map (shiftFunctor C j)

/-- X[i][j] = X[l] -/
noncomputable def ad (X : C) (i j l : ℤ) (h : i + j = l) : X⟦i⟧⟦j⟧ ≅ X⟦l⟧ := ((shiftFunctorAdd' C i j l h).app X).symm

noncomputable def z0 (X : C) (i : ℤ) (h : i = 0) : X⟦i⟧ ≅ X := by
  subst h
  exact (shiftFunctorZero C ℤ).app X

/-- maps from X[j] to Y[q] are maps from X[j-q] to Y -/
theorem Z_move {X Y : C} {i j q : ℤ} (h : i + q = j) : Z (X⟦j⟧) (Y⟦q⟧) ↔ Z (X⟦i⟧) Y := by
  rw [← Z_shift (X := X⟦i⟧) (Y := Y) q]
  exact ⟨Z_iso (ad X i q j h).symm (Iso.refl _), Z_iso (ad X i q j h) (Iso.refl _)⟩

end hom

/-! ### The heart is determined by the ample sequence -/

section tstr

variable {C : Type y₁} [Category.{x₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] (t : TStructure C)

theorem heart_shift {H : C} {q : ℤ} (h1 : t.IsLE H q) (h2 : t.IsGE H q) : t.heart (H⟦q⟧) :=
  (t.mem_heart_iff _).2 ⟨t.isLE_shift H q q 0 (by omega), t.isGE_shift H q q 0 (by omega)⟩

theorem zero_shift {H : C} (q : ℤ) (h : IsZero (H⟦q⟧)) : IsZero H :=
  ((shiftFunctor C (-q)).map_isZero h).of_iso ((ad H q (-q) 0 (by omega)).trans (z0 H 0 rfl)).symm

variable {U : C ⥤ C} {E : C} (hA : IsAmple t U E)

include hA in
theorem vanish : ∀ (N : ℕ) (p q : ℤ) (M : C), t.IsGE M p → t.IsLE M q → q - p < N →
    ∃ a₀, ∀ a ≥ a₀, ∀ j : ℤ, j < -q → Z ((twist U E a)⟦j⟧) M := by
  intro N
  induction N with
  | zero =>
    intro p q M h1 h2 h
    have h0 : IsZero M := t.isZero M q p (by push_cast at h; omega)
    exact ⟨0, fun a _ j _ f => h0.eq_of_tgt _ _⟩
  | succ N ih =>
    intro p q M h1 h2 h
    have hK1 : t.IsGE ((t.truncLT q).obj M) p := inferInstance
    have hK2 : t.IsLE ((t.truncLT q).obj M) (q - 1) := inferInstance
    have hH1 : t.IsGE ((t.truncGE q).obj M) q := inferInstance
    have hH2 : t.IsLE ((t.truncGE q).obj M) q := inferInstance
    obtain ⟨a₁, ha₁⟩ := ih p (q - 1) _ hK1 hK2 (by push_cast at h; omega)
    obtain ⟨a₂, ha₂⟩ := hA.vanishing _ (heart_shift t hH2 hH1)
    refine ⟨max a₁ a₂, fun a ha j hj f => ?_⟩
    have hz1 : Z ((twist U E a)⟦j⟧) ((t.truncGE q).obj M) :=
      (Z_move (i := j) (j := j + q) (q := q) rfl).1 (ha₂ a (le_trans (le_max_right _ _) ha) (j + q) (by omega))
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (t.triangleLTGE_distinguished q M) f (hz1 _)
    have hz2 : g = 0 := ha₁ a (le_trans (le_max_left _ _) ha) j (by omega) g
    rw [hg, hz2, zero_comp]
    rfl

/-- like an object of the heart: no maps from shifts of high twists -/
def SL (U : C ⥤ C) (E M : C) : Prop := ∃ a₀, ∀ a ≥ a₀, ∀ j : ℤ, j ≠ 0 → Z ((twist U E a)⟦j⟧) M

include hA in
theorem sl_of_heart {M : C} (hM : t.heart M) : SL U E M := by
  obtain ⟨a₀, h⟩ := hA.vanishing M hM
  refine ⟨a₀, fun a ha j hj => ?_⟩
  rcases lt_or_gt_of_ne hj with h1 | h1
  · exact h a ha j h1
  · intro f
    have h2 := ((t.mem_heart_iff _).1 (hA.mem_heart a)).1
    have h3 := ((t.mem_heart_iff _).1 hM).2
    have h4 : t.IsLE ((twist U E a)⟦j⟧) (-j) := t.isLE_shift _ 0 j (-j) (by omega)
    exact t.zero f (-j) 0 (by omega)

include hA in
theorem not_all {H : C} {q : ℤ} (h1 : t.IsLE H q) (h2 : t.IsGE H q)
    (h : ∃ a₀, ∀ a ≥ a₀, Z ((twist U E a)⟦-q⟧) H) : IsZero H := by
  by_contra hne
  obtain ⟨a₀, h⟩ := h
  obtain ⟨a, ha, f, hf⟩ := hA.detecting _ (heart_shift t h1 h2) (fun hz => hne (zero_shift q hz)) a₀
  apply hf
  have h3 : Z ((twist U E a)⟦(0 : ℤ)⟧) (H⟦q⟧) := (Z_move (i := -q) (j := 0) (q := q) (by omega)).2 (h a ha)
  exact Z_iso (z0 _ 0 rfl) (Iso.refl _) h3 f

include hA in
theorem upper {M : C} {p q : ℤ} (h1 : t.IsGE M p) (h2 : t.IsLE M q) (hq : 1 ≤ q) (hs : SL U E M) :
    t.IsLE M (q - 1) := by
  rw [t.isLE_iff_isZero_truncGE_obj (q - 1) q (by omega)]
  have hK1 : t.IsGE ((t.truncLT q).obj M) p := inferInstance
  have hK2 : t.IsLE ((t.truncLT q).obj M) (q - 1) := inferInstance
  have hK3 : t.IsGE (((t.truncLT q).obj M)⟦(1 : ℤ)⟧) (p - 1) := t.isGE_shift _ p 1 (p - 1) (by omega)
  have hK4 : t.IsLE (((t.truncLT q).obj M)⟦(1 : ℤ)⟧) (q - 2) := t.isLE_shift _ (q - 1) 1 (q - 2) (by omega)
  obtain ⟨a₁, ha₁⟩ := vanish t hA ((q - 2 - (p - 1)).toNat + 1) (p - 1) (q - 2) _ hK3 hK4 (by push_cast; omega)
  obtain ⟨a₂, ha₂⟩ := hs
  apply not_all t hA (q := q) inferInstance inferInstance
  refine ⟨max a₁ a₂, fun a ha f => ?_⟩
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ (t.triangleLTGE_distinguished q M) f
    (ha₁ a (le_trans (le_max_left _ _) ha) (-q) (by omega) _)
  have hz : g = 0 := ha₂ a (le_trans (le_max_right _ _) ha) (-q) (by omega) g
  rw [hg, hz, zero_comp]
  rfl

include hA in
theorem lower {M : C} {p : ℤ} (h1 : t.IsGE M p) (hp : p ≤ -1) (hs : SL U E M) : t.IsGE M (p + 1) := by
  rw [t.isGE_iff_isZero_truncLT_obj (p + 1)]
  have hK1 : t.IsGE ((t.truncLT (p + 1)).obj M) p := inferInstance
  have hK2 : t.IsLE ((t.truncLT (p + 1)).obj M) p := inferInstance
  have hH1 : t.IsGE ((t.truncGE (p + 1)).obj M) (p + 1) := inferInstance
  have hH2 : t.IsGE (((t.truncGE (p + 1)).obj M)⟦(-1 : ℤ)⟧) (p + 2) := t.isGE_shift _ (p + 1) (-1) (p + 2) (by omega)
  obtain ⟨a₂, ha₂⟩ := hs
  apply not_all t hA hK2 hK1
  refine ⟨a₂, fun a ha f => ?_⟩
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ (t.triangleLTGE_distinguished (p + 1) M)) f
    (ha₂ a ha (-p) (by omega) _)
  have h2 := ((t.mem_heart_iff _).1 (hA.mem_heart a)).1
  have h4 : t.IsLE ((twist U E a)⟦-p⟧) p := t.isLE_shift _ 0 (-p) p (by omega)
  have hz : g = 0 := t.zero_of_isLE_of_isGE g p (p + 2) (by omega) h4 hH2
  rw [hg, hz, zero_comp]
  rfl

include hA in
theorem heart_of_sl {M : C} (hb : t.bounded M) (hs : SL U E M) : t.heart M := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hb
  have h1 : ∀ N : ℕ, t.IsLE M N → t.IsLE M 0 := by
    intro N
    induction N with
    | zero => intro h; exact h
    | succ N ih =>
      intro h
      apply ih
      have := upper t hA hp h (by push_cast; omega) hs
      rwa [show ((N + 1 : ℕ) : ℤ) - 1 = N by push_cast; ring] at this
  have h2 : ∀ N : ℕ, t.IsGE M (-(N : ℤ)) → t.IsGE M 0 := by
    intro N
    induction N with
    | zero => intro h; simpa using h
    | succ N ih =>
      intro h
      apply ih
      have := lower t hA h (by push_cast; omega) hs
      rwa [show -((N + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) by push_cast; ring] at this
  exact (t.mem_heart_iff _).2 ⟨h1 q.toNat (t.isLE_of_le M q _ (by omega)), h2 (-p).toNat (t.isGE_of_ge M _ p (by omega))⟩

end tstr

/-! ### Comparison of the twists -/

section compare

variable {k : Type w'} [Field k]
  {C : Type y₁} [Category.{x₁} C] [Preadditive C] [Linear k C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  {D : Type y₂} [Category.{x₂} D] [Preadditive D] [Linear k D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k]

theorem can_shift (𝒮 : SerreFunctor k C) (n j : ℤ) (Y : C) :
    Nonempty ((𝒮.canonical n).obj (Y⟦j⟧) ≅ ((𝒮.canonical n).obj Y)⟦j⟧) := by
  obtain ⟨e⟩ := serre_comm 𝒮 𝒮 (shiftFunctor C j)
  exact ⟨(shiftFunctor C (-n)).mapIso (e.app Y).symm ≪≫ (shiftFunctorComm C j (-n)).app (𝒮.S.obj Y)⟩

theorem can_map (𝒮 : SerreFunctor k C) (𝒮' : SerreFunctor k D) (F : C ⥤ D) [F.IsEquivalence] [F.Additive]
    [F.Linear k] [F.CommShift ℤ] (n n' : ℤ) (X : C) :
    Nonempty (F.obj ((𝒮.canonical n).obj X) ≅ ((𝒮'.canonical n').obj (F.obj X))⟦n' - n⟧) := by
  obtain ⟨e⟩ := serre_comm 𝒮 𝒮' F
  exact ⟨(F.commShiftIso (-n)).app (𝒮.S.obj X) ≪≫ (shiftFunctor D (-n)).mapIso (e.app X) ≪≫
    (ad (𝒮'.S.obj (F.obj X)) (-n') (n' - n) (-n) (by omega)).symm⟩

theorem twist_shift (U' : D ≌ D) (h : ∀ (Y : D) (j : ℤ), Nonempty (U'.functor.obj (Y⟦j⟧) ≅ (U'.functor.obj Y)⟦j⟧))
    (F : C ⥤ D) (U : C ⥤ C) (d : ℤ) (hF : ∀ X, Nonempty (F.obj (U.obj X) ≅ (U'.functor.obj (F.obj X))⟦d⟧))
    (E : C) (E' : D) (s : ℤ) (e : Nonempty (F.obj E ≅ E'⟦s⟧)) (a : ℕ) :
    Nonempty (F.obj (twist U E a) ≅ (twist U'.functor E' a)⟦s + a * d⟧) := by
  induction a with
  | zero =>
    obtain ⟨e⟩ := e
    have : s + ((0 : ℕ) : ℤ) * d = s := by push_cast; ring
    rw [this]
    exact ⟨e⟩
  | succ a ih =>
    obtain ⟨e1⟩ := ih
    obtain ⟨e2⟩ := hF (twist U E a)
    obtain ⟨e3⟩ := h (twist U'.functor E' a) (s + a * d)
    exact ⟨e2 ≪≫ (shiftFunctor D d).mapIso (U'.functor.mapIso e1 ≪≫ e3) ≪≫
      ad _ (s + a * d) d _ (by push_cast; ring)⟩

theorem twists (𝒮 : SerreFunctor k C) (𝒮' : SerreFunctor k D) (F : C ⥤ D) [F.IsEquivalence] [F.Additive]
    [F.Linear k] [F.CommShift ℤ] (n n' : ℤ) (U : C ≌ C) (U' : D ≌ D)
    (hU : (Nonempty (U.functor ≅ 𝒮.canonical n) ∧ Nonempty (U'.functor ≅ 𝒮'.canonical n')) ∨
            (Nonempty (U.inverse ≅ 𝒮.canonical n) ∧ Nonempty (U'.inverse ≅ 𝒮'.canonical n')))
    (E : C) (E' : D) (s : ℤ) (e : Nonempty (F.obj E ≅ E'⟦s⟧)) :
    ∃ d : ℤ, (d = 0 → n = n') ∧ (n = n' → d = 0) ∧
      ∀ a, Nonempty (F.obj (twist U.functor E a) ≅ (twist U'.functor E' a)⟦s + a * d⟧) := by
  rcases hU with ⟨⟨u⟩, ⟨u'⟩⟩ | ⟨⟨u⟩, ⟨u'⟩⟩
  · refine ⟨n' - n, by omega, by omega, twist_shift U' ?_ F U.functor (n' - n) ?_ E E' s e⟩
    · intro Y j
      obtain ⟨c⟩ := can_shift 𝒮' n' j Y
      exact ⟨u'.app _ ≪≫ c ≪≫ (shiftFunctor D j).mapIso (u'.app Y).symm⟩
    · intro X
      obtain ⟨c⟩ := can_map 𝒮 𝒮' F n n' X
      exact ⟨F.mapIso (u.app X) ≪≫ c ≪≫ (shiftFunctor D (n' - n)).mapIso (u'.app _).symm⟩
  · have hs : ∀ (Y : D) (j : ℤ), Nonempty (U'.functor.obj (Y⟦j⟧) ≅ (U'.functor.obj Y)⟦j⟧) := by
      intro Y j
      obtain ⟨c⟩ := can_shift 𝒮' n' j (U'.functor.obj Y)
      let i1 : Y ≅ (𝒮'.canonical n').obj (U'.functor.obj Y) := U'.unitIso.app Y ≪≫ u'.app _
      let i2 : Y⟦j⟧ ≅ U'.inverse.obj ((U'.functor.obj Y)⟦j⟧) :=
        (shiftFunctor D j).mapIso i1 ≪≫ c.symm ≪≫ (u'.app _).symm
      exact ⟨U'.functor.mapIso i2 ≪≫ U'.counitIso.app _⟩
    refine ⟨n - n', by omega, by omega, twist_shift U' hs F U.functor (n - n') ?_ E E' s e⟩
    intro X
    obtain ⟨c⟩ := can_map 𝒮 𝒮' F n n' (U.functor.obj X)
    let Y := F.obj (U.functor.obj X)
    let i1 : F.obj X ≅ ((𝒮'.canonical n').obj Y)⟦n' - n⟧ := F.mapIso (U.unitIso.app X ≪≫ u.app _) ≪≫ c
    obtain ⟨c2⟩ := hs ((𝒮'.canonical n').obj Y) (n' - n)
    let i2 : U'.functor.obj ((𝒮'.canonical n').obj Y) ≅ Y :=
      U'.functor.mapIso (u'.app Y).symm ≪≫ U'.counitIso.app Y
    let i3 : U'.functor.obj (F.obj X) ≅ Y⟦n' - n⟧ :=
      U'.functor.mapIso i1 ≪≫ c2 ≪≫ (shiftFunctor D (n' - n)).mapIso i2
    exact ⟨((shiftFunctor D (n - n')).mapIso i3 ≪≫ ad Y (n' - n) (n - n') 0 (by omega) ≪≫ z0 Y 0 rfl).symm⟩

end compare

end Aux474110

open Aux474110 in
theorem OMA.solution : type_of% @OMA.S_mo_474110.main := by
  intro k _ C _ _ _ _ _ _ _ _ _ D _ _ _ _ _ _ _ _ _ 𝒮 𝒮' F _ _ _
  refine ⟨serre_comm 𝒮 𝒮' F, ?_⟩
  intro _ t t' hb hb' n n' U U' hU E E' hE hE' s e ⟨M₀, hM₀, hne⟩
  obtain ⟨d, hd1, hd2, htw⟩ := twists 𝒮 𝒮' F n n' U U' hU E E' s e
  -- the dimensions agree
  have hd : d = 0 := by
    by_contra hd
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hb' (F.obj M₀)
    obtain ⟨a₀, ha₀⟩ := vanish t' hE' ((q - p).toNat + 1) p q _ hp hq (by push_cast; omega)
    obtain ⟨a, ha, f, hf⟩ := hE.detecting M₀ hM₀ hne (max a₀ (s.natAbs + p.natAbs + q.natAbs + 1))
    have ha1 : a₀ ≤ a := le_trans (le_max_left _ _) ha
    have ha2 : s.natAbs + p.natAbs + q.natAbs + 1 ≤ a := le_trans (le_max_right _ _) ha
    apply hf
    apply (Z_map F).1 _ f
    obtain ⟨i⟩ := htw a
    apply Z_iso i.symm (Iso.refl _)
    rcases lt_or_gt_of_ne hd with h | h
    · apply ha₀ a ha1
      have : (a : ℤ) * d ≤ -a := by nlinarith
      omega
    · have h1 : (a : ℤ) ≤ a * d := by nlinarith
      intro g
      have h2 := ((t'.mem_heart_iff _).1 (hE'.mem_heart a)).1
      have h4 : t'.IsLE ((twist U'.functor E' a)⟦s + a * d⟧) (-(s + a * d)) :=
        t'.isLE_shift _ 0 _ _ (by omega)
      exact t'.zero_of_isLE_of_isGE g _ p (by omega) h4 hp
  subst hd
  have hZ : ∀ (M : C) (a : ℕ) (j : ℤ), Z ((twist U.functor E a)⟦j⟧) M ↔
      Z ((twist U'.functor E' a)⟦j⟧) ((F.obj M)⟦-s⟧) := by
    intro M a j
    obtain ⟨i⟩ := htw a
    have h0 : s + (a : ℤ) * 0 = s := by ring
    rw [h0] at i
    rw [← Z_map F, Z_move (i := j + s) (j := j) (q := -s) (by omega)]
    let c : F.obj ((twist U.functor E a)⟦j⟧) ≅ (twist U'.functor E' a)⟦j + s⟧ :=
      (F.commShiftIso j).app _ ≪≫ (shiftFunctor D j).mapIso i ≪≫ ad _ s j (j + s) (by omega)
    exact ⟨Z_iso c (Iso.refl _), Z_iso c.symm (Iso.refl _)⟩
  have hheart : ∀ M : C, t.heart M ↔ t'.heart ((F.obj M)⟦-s⟧) := by
    intro M
    constructor
    · intro h
      obtain ⟨a₀, h1⟩ := sl_of_heart t hE h
      exact heart_of_sl t' hE' (hb' _) ⟨a₀, fun a ha j hj => (hZ M a j).1 (h1 a ha j hj)⟩
    · intro h
      obtain ⟨a₀, h1⟩ := sl_of_heart t' hE' h
      exact heart_of_sl t hE (hb _) ⟨a₀, fun a ha j hj => (hZ M a j).2 (h1 a ha j hj)⟩
  refine ⟨hd1 rfl, hheart, ?_⟩
  let ε : C ≌ D := F.asEquivalence.trans (shiftEquiv D (-s))
  refine ⟨ε.congrFullSubcategory (P := t.heart) (Q := t'.heart) ?_⟩
  ext M
  exact (hheart M).symm

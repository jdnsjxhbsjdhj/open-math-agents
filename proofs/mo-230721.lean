import OMAStatements.S_mo_230721
import Mathlib
open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_230721

namespace OMA_Helpers

theorem thick_props : (Thickening.IsStableUnderBaseChange ∧ Thickening.IsStableUnderComposition ∧
      Thickening ≤ MorphismProperty.monomorphisms Sch) := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_⟩
  · intro X Y Y' S f g f' g' sq hg
    exact ⟨MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq hg.1,
      MorphismProperty.of_isPullback (P := @Surjective) sq hg.2⟩
  · intro X Y Z f g hf hg
    have := hf.1
    have := hf.2
    have := hg.1
    have := hg.2
    exact ⟨inferInstance, inferInstance⟩
  · intro X Y f hf
    have := hf.1
    exact (inferInstance : Mono f)

theorem dual (k : Type) [Field k] [CharZero k] :
      (∀ n : ℤ, ((LaurentPolynomial.C (DualNumber.eps : DualNumber k)).coeff n).fst = 0) ∧
      ¬ GaugeEquiv (0 : LaurentPolynomial (DualNumber k)) (LaurentPolynomial.C DualNumber.eps) := by
  constructor
  · intro n
    rw [LaurentPolynomial.C_apply]
    split_ifs <;> simp
  · rintro ⟨u, hu, h⟩
    have h1 : ∀ n : ℤ, (n : DualNumber k) * u.coeff n = - (DualNumber.eps * u.coeff n) := by
      intro n
      rw [h n, zero_sub, neg_mul, ← LaurentPolynomial.smul_eq_C_mul]
      simp
    have h2 : ∀ n, (u.coeff n).fst = 0 := by
      intro n
      have a := congrArg TrivSqZeroExt.fst (h1 n)
      have b := congrArg TrivSqZeroExt.snd (h1 n)
      simp at a b
      rcases a with a | a
      · subst a
        simpa using b
      · exact a
    let φ : LaurentPolynomial (DualNumber k) →+* LaurentPolynomial k :=
      AddMonoidAlgebra.mapRingHom ℤ (TrivSqZeroExt.fstHom k k k).toRingHom
    have h3 : φ u = 0 := by
      ext n
      simp [φ, h2]
    have := hu.map φ
    rw [h3] at this
    exact not_isUnit_zero this

variable {P : MorphismProperty Sch} {V : Type 1} [Category.{0} V] {p : V ⥤ Sch}

theorem iso_mk {Y S : Sch} {y : Y ⟶ S} {E E' : Crystal P p y} (α : ∀ A, E.F.obj A ⟶ E'.F.obj A)
    (nat : ∀ {A B} (f : A ⟶ B), E.F.map f ≫ α B = α A ≫ E'.F.map f)
    (h : ∀ A : Thick P y, p.IsStronglyCartesian (𝟙 A.T) (α A)) : Iso P p E E' := by
  have hh : ∀ A, IsIso (α A) := fun A => by
    have := h A
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso p (𝟙 A.T) _
  exact ⟨NatIso.ofComponents (fun A => asIso (α A)) nat, fun A => (h A).toIsHomLift⟩

theorem iso_equiv {Y S : Sch} (y : Y ⟶ S) : Equivalence (Iso P p (y := y)) := by
  refine ⟨fun E => ⟨Iso.refl _, fun A => ?_⟩, ?_, ?_⟩
  · have := E.cart (𝟙 A)
    have h := this.toIsHomLift
    rw [E.F.map_id] at h
    exact h
  · rintro E E' ⟨e, he⟩
    refine ⟨e.symm, fun A => ?_⟩
    have : p.IsHomLift (𝟙 A.T) (e.app A).hom := he A
    exact IsHomLift.lift_id_inv p A.T (e.app A)
  · rintro E E' E'' ⟨e, he⟩ ⟨e', he'⟩
    refine ⟨e ≪≫ e', fun A => ?_⟩
    have := he A
    have := he' A
    exact IsHomLift.comp_of_lift_id p A.T (e.hom.app A) (e'.hom.app A)

theorem mk_eq {Y S : Sch} {y : Y ⟶ S} (E E' : Crystal P p y) :
    (Quot.mk _ E : Cris P p y) = Quot.mk _ E' ↔ Iso P p E E' :=
  (iso_equiv y).quot_mk_eq_iff E E'

theorem pull_congr {Y S Y' S' : Sch} {y : Y ⟶ S} {y' : Y' ⟶ S'} {g g' : Y' ⟶ Y} {h h' : S' ⟶ S}
    (e : g = g') (e' : h = h') (sq : g ≫ y = y' ≫ h) (sq' : g' ≫ y = y' ≫ h') (E : Cris P p y) :
    pull P p g h sq E = pull P p g' h' sq' E := by
  subst e e'; rfl

theorem pull_pull {Y S Y' S' Y'' S'' : Sch} {y : Y ⟶ S} {y' : Y' ⟶ S'} {y'' : Y'' ⟶ S''}
    (g : Y' ⟶ Y) (h : S' ⟶ S) (sq : g ≫ y = y' ≫ h)
    (g' : Y'' ⟶ Y') (h' : S'' ⟶ S') (sq' : g' ≫ y' = y'' ≫ h')
    (sq'' : (g' ≫ g) ≫ y = y'' ≫ (h' ≫ h)) (E : Cris P p y) :
    pull P p g' h' sq' (pull P p g h sq E) = pull P p (g' ≫ g) (h' ≫ h) sq'' E := by
  induction E using Quot.ind with | _ E
  let φ : ∀ A, (push P g' h' sq' ⋙ push P g h sq).obj A ⟶ (push P (g' ≫ g) (h' ≫ h) sq'').obj A :=
    fun A => ⟨𝟙 A.T, by simp [push], 𝟙 A.U, by simp [push], by simp [push]⟩
  refine (mk_eq _ _).2 (iso_mk (fun A => E.F.map (φ A)) ?_ (fun A => E.cart (φ A)))
  intro A B f
  refine (E.F.map_comp _ _).symm.trans (Eq.trans (congrArg E.F.map ?_) (E.F.map_comp _ _))
  apply Subtype.ext
  exact (Category.comp_id f.1).trans (Category.id_comp f.1).symm

section Groth
variable [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
  {Y₀ Y S : Sch} (j : Y₀ ⟶ Y) (y : Y ⟶ S) (y' : Y₀ ⟶ S) (sq : j ≫ y = y' ≫ 𝟙 S) (hj : P j)

/-- restriction of the site -/
noncomputable def R : Thick P y ⥤ Thick P y' where
  obj A := ⟨pullback A.u j, A.T, pullback.fst A.u j ≫ A.i,
    P.comp_mem _ _ (P.pullback_fst _ _ hj) A.hi, pullback.snd A.u j, A.t, by
      rw [Category.comp_id] at sq
      rw [← sq, ← pullback.condition_assoc, A.w, Category.assoc]⟩
  map {A B} f := ⟨f.1, f.2.1, by
    obtain ⟨a, h1, h2⟩ := f.2.2
    refine ⟨pullback.lift (pullback.fst A.u j ≫ a) (pullback.snd A.u j)
      ((Category.assoc _ _ _).trans ((congrArg _ h2).trans pullback.condition)), ?_, ?_⟩
    · exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg _ h1).trans (Category.assoc _ _ _).symm))
    · exact pullback.lift_snd _ _ _⟩

/-- extension of crystals -/
noncomputable def ext (E : Crystal P p y') : Crystal P p y where
  F := R j y y' sq hj ⋙ E.F
  cart f := E.cart ((R j y y' sq hj).map f)

theorem ext_pull (E : Crystal P p y) : Iso P p (ext j y y' sq hj (E.pull j (𝟙 S) sq)) E := by
  let φ : ∀ A, (R j y y' sq hj ⋙ push P j (𝟙 S) sq).obj A ⟶ A :=
    fun A => ⟨𝟙 A.T, by simp [push, R], pullback.fst A.u j, by simp [push, R], pullback.condition⟩
  refine iso_mk (fun A => E.F.map (φ A)) ?_ (fun A => E.cart (φ A))
  intro A B f
  refine (E.F.map_comp _ _).symm.trans (Eq.trans (congrArg E.F.map ?_) (E.F.map_comp _ _))
  apply Subtype.ext
  exact (Category.comp_id f.1).trans (Category.id_comp f.1).symm

theorem pull_ext (E : Crystal P p y') : Iso P p E ((ext j y y' sq hj E).pull j (𝟙 S) sq) := by
  let φ : ∀ A, A ⟶ (push P j (𝟙 S) sq ⋙ R j y y' sq hj).obj A :=
    fun A => ⟨𝟙 A.T, by simp [push, R], pullback.lift (𝟙 A.U) A.u (Category.id_comp _),
      (pullback.lift_fst_assoc _ _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm),
      pullback.lift_snd _ _ _⟩
  refine iso_mk (fun A => E.F.map (φ A)) ?_ (fun A => E.cart (φ A))
  intro A B f
  refine (E.F.map_comp _ _).symm.trans (Eq.trans (congrArg E.F.map ?_) (E.F.map_comp _ _))
  apply Subtype.ext
  exact (Category.comp_id f.1).trans (Category.id_comp f.1).symm

include hj in
theorem groth : Function.Bijective (pull P p (y := y) (y' := y') j (𝟙 S) sq) := by
  constructor
  · intro E E' h
    induction E using Quot.ind with | _ E
    induction E' using Quot.ind with | _ E'
    obtain ⟨e, he⟩ := (mk_eq _ _).1 h
    refine (mk_eq _ _).2 ?_
    refine (iso_equiv y).trans ((iso_equiv y).symm (ext_pull j y y' sq hj E))
      ((iso_equiv y).trans ?_ (ext_pull j y y' sq hj E'))
    exact ⟨Functor.isoWhiskerLeft (R j y y' sq hj) e, fun A => he ((R j y y' sq hj).obj A)⟩
  · intro E
    induction E using Quot.ind with | _ E
    exact ⟨Quot.mk _ (ext j y y' sq hj E), ((mk_eq _ _).2 (pull_ext j y y' sq hj E)).symm⟩

end Groth

theorem bcX_fst {X S T W : Sch} (π : X ⟶ S) (k : W ⟶ T) (f : T ⟶ S) (f' : W ⟶ S) (e : k ≫ f = f') :
    bcX π k f f' e ≫ pullback.fst π f = pullback.fst π f' := pullback.lift_fst _ _ _

theorem bcX_snd {X S T W : Sch} (π : X ⟶ S) (k : W ⟶ T) (f : T ⟶ S) (f' : W ⟶ S) (e : k ≫ f = f') :
    bcX π k f f' e ≫ pullback.snd π f = pullback.snd π f' ≫ k := pullback.lift_snd _ _ _

theorem lift_bcX {X S T W Z : Sch} (π : X ⟶ S) (k : W ⟶ T) (f : T ⟶ S) (f' : W ⟶ S) (e : k ≫ f = f')
    (a : Z ⟶ X) (l : Z ⟶ W) (h : a ≫ π = l ≫ f') (h' : a ≫ π = (l ≫ k) ≫ f) :
    pullback.lift a l h ≫ bcX π k f f' e = pullback.lift a (l ≫ k) h' := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcX_fst, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, bcX_snd, pullback.lift_snd_assoc, pullback.lift_snd]

theorem bcX_isPullback {X S T W : Sch} (π : X ⟶ S) (k : W ⟶ T) (f : T ⟶ S) (f' : W ⟶ S) (e : k ≫ f = f') :
    IsPullback (bcX π k f f' e) (pullback.snd π f') (pullback.snd π f) k := by
  subst e
  refine IsPullback.of_right (h₁₂ := pullback.fst π f) (h₂₂ := f) (v₁₃ := π) ?_ ?_ (IsPullback.of_hasPullback π f)
  · rw [bcX_fst]
    exact IsPullback.of_hasPullback π (k ≫ f)
  · exact bcX_snd _ _ _ _ _

section Main
variable [P.IsStableUnderBaseChange] {X S : Sch} (π : X ⟶ S)

theorem bcX_mem {T W : Sch} (k : W ⟶ T) (f : T ⟶ S) (f' : W ⟶ S) (e : k ≫ f = f') (hk : P k) :
    P (bcX π k f f' e) := P.of_isPullback (bcX_isPullback π k f f' e).flip hk

omit [P.IsStableUnderBaseChange] in
theorem red_red {T W W' : Sch} (k : W' ⟶ W) (i : W ⟶ T) (l : W' ⟶ T) (hl : k ≫ i = l)
    (f : T ⟶ S) (f' : W ⟶ S) (f'' : W' ⟶ S) (e : i ≫ f = f') (e' : k ≫ f' = f'') (e'' : l ≫ f = f'')
    (sq : bcX π k f' f'' e' ≫ (pullback.snd π f' ≫ i) = (pullback.snd π f'' ≫ l) ≫ 𝟙 T) (E : MdR P p π f) :
    pull P p (bcX π k f' f'' e') (𝟙 T) sq (red P p π i f f' e E) = red P p π l f f'' e'' E := by
  unfold red
  have hh : bcX π k f' f'' e' ≫ bcX π i f f' e = bcX π l f f'' e'' := by
    apply pullback.hom_ext
    · simp only [Category.assoc, bcX_fst]
    · simp only [Category.assoc, bcX_snd]
      rw [← Category.assoc, bcX_snd, Category.assoc, hl]
  rw [pull_pull (sq'' := by rw [hh, bcX_snd]; simp)]
  exact pull_congr hh (Category.comp_id _) _ _ _

omit [P.IsStableUnderBaseChange] in
theorem red_bc {T T₀ W W₀ : Sch} (i : T₀ ⟶ T) (k : W ⟶ T) (i' : W₀ ⟶ W) (q : W₀ ⟶ T₀) (hq : i' ≫ k = q ≫ i)
    (f : T ⟶ S) (f₀ : T₀ ⟶ S) (f' : W ⟶ S) (f₀' : W₀ ⟶ S) (e : i ≫ f = f₀) (e₁ : k ≫ f = f') (e₂ : i' ≫ f' = f₀')
    (e₃ : q ≫ f₀ = f₀')
    (sq : bcX π q f₀ f₀' e₃ ≫ (pullback.snd π f₀ ≫ i) = (pullback.snd π f₀' ≫ i') ≫ k) (E : MdR P p π f) :
    red P p π i' f' f₀' e₂ (bc P p π k f f' e₁ E) =
      pull P p (bcX π q f₀ f₀' e₃) k sq (red P p π i f f₀ e E) := by
  unfold red bc
  have hh : bcX π i' f' f₀' e₂ ≫ bcX π k f f' e₁ = bcX π q f₀ f₀' e₃ ≫ bcX π i f f₀ e := by
    apply pullback.hom_ext
    · simp only [Category.assoc, bcX_fst]
    · simp only [Category.assoc, bcX_snd]
      rw [← Category.assoc, bcX_snd, ← Category.assoc, bcX_snd, Category.assoc, Category.assoc, hq]
  have h1 : (bcX π i' f' f₀' e₂ ≫ bcX π k f f' e₁) ≫ pullback.snd π f = (pullback.snd π f₀' ≫ i') ≫ 𝟙 W ≫ k := by
    rw [Category.assoc, bcX_snd, ← Category.assoc, bcX_snd, Category.id_comp]
  rw [pull_pull (sq'' := h1), pull_pull (sq'' := by rw [← hh, h1]; simp)]
  exact pull_congr hh (by simp) _ _ _

variable [P.IsStableUnderComposition]

theorem red_bij {T W : Sch} (i : W ⟶ T) (hi : P i) (f : T ⟶ S) (f' : W ⟶ S) (e : i ≫ f = f') :
    Function.Bijective (red P p π i f f' e) :=
  groth _ _ _ _ (bcX_mem π i f f' e hi)

/-- the crystal structure -/
noncomputable def eps {T : Sch} (f g : T ⟶ S) (h : Close P f g) : MdR P p π f ≃ MdR P p π g :=
  (Equiv.ofBijective _ (red_bij π h.choose_spec.choose h.choose_spec.choose_spec.1 f _ rfl)).trans
    (Equiv.ofBijective _ (red_bij π h.choose_spec.choose h.choose_spec.choose_spec.1 g _
      h.choose_spec.choose_spec.2.symm)).symm

theorem eps_spec {T : Sch} (f g : T ⟶ S) (h : Close P f g) (E : MdR P p π f) :
    red P p π h.choose_spec.choose g _ h.choose_spec.choose_spec.2.symm (eps π f g h E) =
      red P p π h.choose_spec.choose f _ rfl E :=
  (Equiv.ofBijective _ (red_bij π h.choose_spec.choose h.choose_spec.choose_spec.1 g _
      h.choose_spec.choose_spec.2.symm)).apply_symm_apply _

theorem red_eps {T T₀ : Sch} (i : T₀ ⟶ T) (f g : T ⟶ S) (f₀ : T₀ ⟶ S) (e : i ≫ f = f₀) (e' : i ≫ g = f₀)
    (h : Close P f g) (E : MdR P p π f) : red P p π i g f₀ e' (eps π f g h E) = red P p π i f f₀ e E := by
  obtain ⟨T₁, j, hj, hjj, hs⟩ : ∃ (T₁ : Sch) (j : T₁ ⟶ T) (_ : P j) (a : j ≫ f = j ≫ g),
      red P p π j g _ a.symm (eps π f g h E) = red P p π j f _ rfl E :=
    ⟨_, _, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2, eps_spec π f g h E⟩
  have hk : P (pullback.fst i j) := P.pullback_fst _ _ hj
  have c := pullback.condition (f := i) (g := j)
  have s1 : bcX π (pullback.fst i j) f₀ _ rfl ≫ (pullback.snd π f₀ ≫ i) =
      (pullback.snd π (pullback.fst i j ≫ f₀) ≫ (pullback.fst i j ≫ i)) ≫ 𝟙 T := by
    rw [← Category.assoc, bcX_snd]; simp
  have e3 : pullback.snd i j ≫ (j ≫ f) = pullback.fst i j ≫ f₀ := by
    rw [← e, ← Category.assoc, ← c, Category.assoc]
  have s2 : bcX π (pullback.snd i j) (j ≫ f) _ e3 ≫ (pullback.snd π (j ≫ f) ≫ j) =
      (pullback.snd π (pullback.fst i j ≫ f₀) ≫ (pullback.fst i j ≫ i)) ≫ 𝟙 T := by
    rw [← Category.assoc, bcX_snd, c]; simp
  apply (groth _ _ _ s1 (bcX_mem π _ _ _ _ hk)).1
  rw [red_red π _ i _ rfl g f₀ _ e' rfl (by rw [Category.assoc, e']) s1,
    red_red π _ i _ rfl f f₀ _ e rfl (by rw [Category.assoc, e]) s1,
    ← red_red π _ j _ c.symm g (j ≫ f) _ hjj.symm e3 (by rw [Category.assoc, e']) s2,
    ← red_red π _ j _ c.symm f (j ≫ f) _ rfl e3 (by rw [Category.assoc, e]) s2, hs]

theorem eps_refl {T : Sch} (f : T ⟶ S) (h : Close P f f) (E : MdR P p π f) : eps π f f h E = E := by
  obtain ⟨T₀, i, hi, e⟩ := id h
  exact (red_bij π i hi f _ rfl).1 (red_eps π i f f _ rfl rfl h E)

theorem eps_trans {T : Sch} (f₁ f₂ f₃ : T ⟶ S) (h₁₂ : Close P f₁ f₂) (h₂₃ : Close P f₂ f₃) (h₁₃ : Close P f₁ f₃)
    (E : MdR P p π f₁) : eps π f₂ f₃ h₂₃ (eps π f₁ f₂ h₁₂ E) = eps π f₁ f₃ h₁₃ E := by
  obtain ⟨T₁, i, hi, e⟩ := id h₁₂
  obtain ⟨T₂, j, hj, e'⟩ := id h₂₃
  have hl : P (pullback.fst i j ≫ i) := P.comp_mem _ _ (P.pullback_fst _ _ hj) hi
  have e1 : (pullback.fst i j ≫ i) ≫ f₁ = (pullback.fst i j ≫ i) ≫ f₂ := by simp [e]
  have e2 : (pullback.fst i j ≫ i) ≫ f₃ = (pullback.fst i j ≫ i) ≫ f₂ := by
    rw [pullback.condition]; simp [e']
  apply (red_bij π _ hl f₃ _ e2).1
  rw [red_eps π _ f₂ f₃ _ rfl e2, red_eps π _ f₁ f₂ _ e1 rfl, red_eps π _ f₁ f₃ _ e1 e2]

theorem eps_bc {T W : Sch} (k : W ⟶ T) (f g : T ⟶ S) (f' g' : W ⟶ S) (e : k ≫ f = f') (e' : k ≫ g = g')
    (h : Close P f g) (h' : Close P f' g') (E : MdR P p π f) :
    bc P p π k g g' e' (eps π f g h E) = eps π f' g' h' (bc P p π k f f' e E) := by
  obtain ⟨T₀, i, hi, a⟩ := id h
  have hl : P (pullback.snd i k) := P.pullback_snd _ _ hi
  have c := pullback.condition (f := i) (g := k)
  have e1 : pullback.snd i k ≫ f' = pullback.fst i k ≫ i ≫ f := by
    rw [← e, ← Category.assoc, ← c, Category.assoc]
  have e2 : pullback.snd i k ≫ g' = pullback.fst i k ≫ i ≫ f := by
    rw [← e', ← Category.assoc, ← c, Category.assoc, a]
  have s : bcX π (pullback.fst i k) (i ≫ f) _ rfl ≫ (pullback.snd π (i ≫ f) ≫ i) =
      (pullback.snd π (pullback.fst i k ≫ i ≫ f) ≫ pullback.snd i k) ≫ k :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) (bcX_snd _ _ _ _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg _ c).trans (Category.assoc _ _ _).symm)))
  apply (red_bij π _ hl g' _ e2).1
  rw [red_eps π _ f' g' _ e1 e2, red_bc π i k _ _ c.symm g (i ≫ f) g' _ a.symm e' e2 rfl s,
    red_bc π i k _ _ c.symm f (i ≫ f) f' _ rfl e e1 rfl s, red_eps π i f g _ rfl a.symm]

omit [P.IsStableUnderComposition] in
theorem close_comp {T W : Sch} (k : W ⟶ T) {f g : T ⟶ S} (h : Close P f g) : Close P (k ≫ f) (k ≫ g) := by
  obtain ⟨T₀, i, hi, a⟩ := h
  refine ⟨_, pullback.snd i k, P.pullback_snd _ _ hi, ?_⟩
  rw [← Category.assoc, ← pullback.condition, Category.assoc, a, ← Category.assoc, pullback.condition, Category.assoc]

variable {M : Sch} {m : M ⟶ S} (C : UnivCorep P p π m)

theorem exPhi {T : Sch} (f g : T ⟶ S) (h : Close P f g) :
    ∃! θ : pullback m f ⟶ pullback m g, θ ≫ pullback.snd m g = pullback.snd m f ∧
      ∀ {W : Sch} (k : W ⟶ T) (E : MdR P p π (k ≫ f)),
        pullback.lift (C.κ (k ≫ f) E) k (C.lies _ E) ≫ θ =
          pullback.lift (C.κ (k ≫ g) (eps π (k ≫ f) (k ≫ g) (close_comp k h) E)) k (C.lies _ _) := by
  refine C.univ f (pullback.snd m g) (fun k E =>
    pullback.lift (C.κ (k ≫ g) (eps π (k ≫ f) (k ≫ g) (close_comp k h) E)) k (C.lies _ _)) ?_ ?_
  · intro W k E
    exact pullback.lift_snd _ _ _
  · intro W' W k l E
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg (k ≫ ·) (pullback.lift_fst _ _ _).symm)
      refine Eq.trans ?_ (C.nat k (l ≫ g) ((k ≫ l) ≫ g) (Category.assoc _ _ _).symm _)
      exact congrArg (C.κ _) (eps_bc π k (l ≫ f) (l ≫ g) _ _ _ _ _ _ E).symm
    · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (k ≫ ·) (pullback.lift_snd _ _ _).symm

/-- the hom -/
noncomputable def phi {T : Sch} (f g : T ⟶ S) (h : Close P f g) : pullback m f ⟶ pullback m g :=
  (exPhi π C f g h).choose

theorem phi_snd {T : Sch} (f g : T ⟶ S) (h : Close P f g) :
    phi π C f g h ≫ pullback.snd m g = pullback.snd m f := (exPhi π C f g h).choose_spec.1.1

theorem phi_spec {T W : Sch} (f g : T ⟶ S) (h : Close P f g) (k : W ⟶ T) (f' g' : W ⟶ S) (e : k ≫ f = f')
    (e' : k ≫ g = g') (h' : Close P f' g') (E : MdR P p π f') :
    pullback.lift (C.κ f' E) k ((C.lies _ E).trans e.symm) ≫ phi π C f g h =
      pullback.lift (C.κ g' (eps π f' g' h' E)) k ((C.lies _ _).trans e'.symm) := by
  subst e e'
  exact (exPhi π C f g h).choose_spec.1.2 k E

theorem phi_uniq {T : Sch} (f g : T ⟶ S) (h : Close P f g) (θ : pullback m f ⟶ pullback m g)
    (h1 : θ ≫ pullback.snd m g = pullback.snd m f)
    (h2 : ∀ {W : Sch} (k : W ⟶ T) (hk : Close P (k ≫ f) (k ≫ g)) (E : MdR P p π (k ≫ f)),
        pullback.lift (C.κ (k ≫ f) E) k (C.lies _ E) ≫ θ =
          pullback.lift (C.κ (k ≫ g) (eps π (k ≫ f) (k ≫ g) hk E)) k (C.lies _ _)) :
    θ = phi π C f g h :=
  (exPhi π C f g h).choose_spec.2 θ ⟨h1, fun k E => h2 k _ E⟩

theorem phi_refl {T : Sch} (f : T ⟶ S) (h : Close P f f) : phi π C f f h = 𝟙 _ := by
  refine (phi_uniq π C f f h _ (Category.id_comp _) ?_).symm
  intro W k hk E
  simp only [Category.comp_id, eps_refl]

theorem phi_trans {T : Sch} (f₁ f₂ f₃ : T ⟶ S) (h₁₂ : Close P f₁ f₂) (h₂₃ : Close P f₂ f₃) (h₁₃ : Close P f₁ f₃) :
    phi π C f₁ f₂ h₁₂ ≫ phi π C f₂ f₃ h₂₃ = phi π C f₁ f₃ h₁₃ := by
  refine phi_uniq π C f₁ f₃ h₁₃ _ (by rw [Category.assoc, phi_snd, phi_snd]) ?_
  intro W k hk E
  rw [← Category.assoc, phi_spec π C f₁ f₂ h₁₂ k _ _ rfl rfl (close_comp k h₁₂),
    phi_spec π C f₂ f₃ h₂₃ k _ _ rfl rfl (close_comp k h₂₃)]
  simp only [eps_trans π _ _ _ _ _ hk]

omit [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] in
theorem close_refl_symm {T : Sch} {f g : T ⟶ S} (h : Close P f g) : Close P g f ∧ Close P f f ∧ Close P g g := by
  obtain ⟨T₀, i, hi, a⟩ := h
  exact ⟨⟨T₀, i, hi, a.symm⟩, ⟨T₀, i, hi, rfl⟩, ⟨T₀, i, hi, rfl⟩⟩

/-- the iso -/
noncomputable def Phi {T : Sch} (f g : T ⟶ S) (h : Close P f g) : pullback m f ≅ pullback m g where
  hom := phi π C f g h
  inv := phi π C g f (close_refl_symm h).1
  hom_inv_id := by rw [phi_trans π C f g f _ _ (close_refl_symm h).2.1, phi_refl]
  inv_hom_id := by rw [phi_trans π C g f g _ _ (close_refl_symm h).2.2, phi_refl]

theorem phi_bc {T W : Sch} (k : W ⟶ T) (f g : T ⟶ S) (h : Close P f g) (h' : Close P (k ≫ f) (k ≫ g)) :
    bcX m k f (k ≫ f) rfl ≫ phi π C f g h = phi π C (k ≫ f) (k ≫ g) h' ≫ bcX m k g (k ≫ g) rfl := by
  have w : (bcX m k f (k ≫ f) rfl ≫ phi π C f g h) ≫ pullback.snd m g = pullback.snd m (k ≫ f) ≫ k := by
    rw [Category.assoc, phi_snd, bcX_snd]
  obtain ⟨θ, t1, t2⟩ : ∃ θ : pullback m (k ≫ f) ⟶ pullback m (k ≫ g),
      θ ≫ bcX m k g (k ≫ g) rfl = bcX m k f (k ≫ f) rfl ≫ phi π C f g h ∧
      θ ≫ pullback.snd m (k ≫ g) = pullback.snd m (k ≫ f) :=
    ⟨(bcX_isPullback m k g (k ≫ g) rfl).lift _ _ w, (bcX_isPullback m k g (k ≫ g) rfl).lift_fst _ _ w,
      (bcX_isPullback m k g (k ≫ g) rfl).lift_snd _ _ w⟩
  rw [← phi_uniq π C (k ≫ f) (k ≫ g) h' θ t2 ?_, t1]
  intro W' l hl E
  apply (bcX_isPullback m k g (k ≫ g) rfl).hom_ext
  · rw [Category.assoc, t1, ← Category.assoc,
      lift_bcX m k f _ rfl _ l _ ((C.lies _ E).trans (Category.assoc _ _ _).symm),
      phi_spec π C f g h (l ≫ k) _ _ (Category.assoc _ _ _) (Category.assoc _ _ _) hl]
    exact (lift_bcX m k g _ rfl _ l _ _).symm
  · rw [Category.assoc, t2, pullback.lift_snd, pullback.lift_snd]

end Main

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_230721.main := by
  refine ⟨fun k _ _ => dual k, thick_props, ?_⟩
  intro P _ _ _ V _ p
  refine ⟨fun j y sq hj => groth j y _ sq hj, ?_⟩
  intro X S π
  refine ⟨fun f g h => eps π f g h, fun i f g f₀ e e' h E => red_eps π i f g f₀ e e' h E,
    fun f h E => eps_refl π f h E, fun f₁ f₂ f₃ h₁₂ h₂₃ h₁₃ E => eps_trans π f₁ f₂ f₃ h₁₂ h₂₃ h₁₃ E,
    fun k f g f' g' e e' h h' E => eps_bc π k f g f' g' e e' h h' E, ?_⟩
  intro M m C
  refine ⟨fun f g h => Phi π C f g h, ?_, fun f h => phi_refl π C f h,
    fun f₁ f₂ f₃ h₁₂ h₂₃ h₁₃ => phi_trans π C f₁ f₂ f₃ h₁₂ h₂₃ h₁₃, fun k f g h h' => phi_bc π C k f g h h'⟩
  intro T f g h θ
  constructor
  · rintro rfl
    exact ⟨phi_snd π C f g h, fun k hk E => phi_spec π C f g h k _ _ rfl rfl hk E⟩
  · rintro ⟨h1, h2⟩
    exact phi_uniq π C f g h θ h1 h2

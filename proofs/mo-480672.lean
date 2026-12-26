import OMAStatements.S_mo_480672
import Mathlib

namespace Aux480672
open OMA.S_mo_480672 CategoryTheory
universe u v₁ v₂ u₁ u₂

section general
variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E] {p : E ⥤ C} {P : E → Prop}

lemma lift_iff {a b : E} (f : p.obj a ⟶ p.obj b) (φ : a ⟶ b) : p.IsHomLift f φ ↔ f = p.map φ :=
  ⟨fun _ => IsHomLift.eq_of_isHomLift p f φ, fun h => by rw [h]; infer_instance⟩

lemma core_up {a b c : E} (φ : a ⟶ b) (hφ : p.IsStronglyCocartesian (p.map φ) φ) (ψ : a ⟶ c) (hψ : p.IsStronglyCocartesian (p.map ψ) ψ)
    (g : p.obj b ⟶ p.obj c) (h1 : p.map φ ≫ g = p.map ψ) :
    ∃ χ : b ⟶ c, p.map χ = g ∧ φ ≫ χ = ψ ∧ p.IsStronglyCocartesian (p.map χ) χ ∧ ∀ χ' : b ⟶ c, p.map χ' = g → φ ≫ χ' = ψ → χ' = χ := by
  obtain ⟨χ, ⟨h2, h3⟩, h4⟩ := Functor.IsStronglyCocartesian.universal_property p (p.map φ) φ g (p.map ψ) h1.symm ψ
  have h5 := (lift_iff g χ).1 h2
  refine ⟨χ, h5.symm, h3, ?_, fun χ' h h' => h4 χ' ⟨(lift_iff g χ').2 h.symm, h'⟩⟩
  haveI i3 : p.IsStronglyCocartesian (p.map φ ≫ g) (φ ≫ χ) := by rw [h1, h3]; exact hψ
  have h6 : p.IsStronglyCocartesian g χ := Functor.IsStronglyCocartesian.of_comp p (f := p.map φ) (φ := φ)
  rwa [h5] at h6

lemma all_cocart (x y : Core p P) (φ : x ⟶ y) : (Core.proj p P).IsStronglyCocartesian ((Core.proj p P).map φ) φ where
  universal_property' {z} g φ' hφ' := by
    have h1 := (lift_iff (p := Core.proj p P) _ φ').1 hφ'
    obtain ⟨χ, h2, h3, h4, h5⟩ := core_up φ.1 φ.2 φ'.1 φ'.2 g h1
    refine ⟨⟨χ, h4⟩, ⟨(lift_iff (p := Core.proj p P) _ _).2 h2.symm, Subtype.ext h3⟩, ?_⟩
    rintro Y ⟨hY, hY'⟩
    exact Subtype.ext (h5 Y.1 ((lift_iff (p := Core.proj p P) _ _).1 hY).symm (congrArg Subtype.val hY'))

lemma core_lift (h1 : HasLifts p P) (h2 : Stable p P) (x : Core p P) (b : C) (f : p.obj x.obj ⟶ b) :
    ∃ (y : Core p P) (φ : x ⟶ y), (Core.proj p P).IsStronglyCocartesian f φ := by
  obtain ⟨y, φ, hφ⟩ := h1 x.obj x.prop b f
  have hb : p.obj y = b := IsHomLift.codomain_eq p f φ
  subst hb
  have hf : f = p.map φ := (lift_iff f φ).1 hφ.toIsHomLift
  subst hf
  let Y : Core p P := ⟨y, h2 _ _ φ hφ x.prop⟩
  let Φ : x ⟶ Y := ⟨φ, hφ⟩
  exact ⟨Y, Φ, all_cocart x Y Φ⟩

lemma partA (h1 : HasLifts p P) (h2 : Stable p P) :
      (∀ (x : Core p P) (b : C) (f : (Core.proj p P).obj x ⟶ b), ∃ (y : Core p P) (φ : x ⟶ y), (Core.proj p P).IsStronglyCocartesian f φ) ∧
      (∀ (x y : Core p P) (φ : x ⟶ y), (Core.proj p P).IsStronglyCocartesian ((Core.proj p P).map φ) φ) ∧
      ∀ (b : C) (x y : (Core.proj p P).Fiber b) (φ : x ⟶ y), IsIso φ := by
  refine ⟨core_lift h1 h2, all_cocart, fun b x y φ => ?_⟩
  haveI i1 : (Core.proj p P).IsHomLift (𝟙 b) φ.1 := φ.2
  haveI := all_cocart _ _ φ.1
  haveI : IsIso ((Core.proj p P).map φ.1) := by
    rw [IsHomLift.fac' (Core.proj p P) (𝟙 b) φ.1]; infer_instance
  haveI : IsIso φ.1 := Functor.IsStronglyCocartesian.isIso_of_base_isIso (Core.proj p P) ((Core.proj p P).map φ.1) φ.1
  exact ⟨⟨inv φ.1, inferInstance⟩, Subtype.ext (IsIso.hom_inv_id φ.1), Subtype.ext (IsIso.inv_hom_id φ.1)⟩
end general
end Aux480672

namespace Aux480672
open OMA.S_mo_480672 CategoryTheory TensorProduct
universe u

section good
variable {n : ℕ} {A : Type u} [CommRing A] {L L' : Type u} [AddCommGroup L] [Module A L] [AddCommGroup L'] [Module A L']

lemma good_equiv {f : L →ₗ[A] (Fin (n + 1) → A)} {f' : L' →ₗ[A] (Fin (n + 1) → A)} (e : L ≃ₗ[A] L') (he : ∀ l, f' (e l) = f l) (hf : Good n f) : Good n f' := by
  obtain ⟨⟨g, hg⟩, h1, h2⟩ := hf
  refine ⟨⟨e.toLinearMap ∘ₗ g, ?_⟩, Module.Projective.of_equiv e, fun q => ?_⟩
  · ext l
    obtain ⟨l, rfl⟩ := e.surjective l
    have := LinearMap.congr_fun hg l
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    simp [he, this]
  · rw [← Module.rankAtStalk_eq_of_equiv e]; exact h2 q

lemma good_inj {f : L →ₗ[A] (Fin (n + 1) → A)} (hf : Good n f) : Function.Injective f := by
  obtain ⟨⟨g, hg⟩, -⟩ := hf
  exact Function.LeftInverse.injective (g := g) (fun l => LinearMap.congr_fun hg l)

lemma good_range {f : L →ₗ[A] (Fin (n + 1) → A)} (hf : Good n f) : Good n (LinearMap.range f).subtype :=
  good_equiv (LinearEquiv.ofInjective f (good_inj hf)) (fun _ => rfl) hf

lemma good_finite {f : L →ₗ[A] (Fin (n + 1) → A)} (hf : Good n f) : Module.Finite A L := by
  obtain ⟨⟨g, hg⟩, -⟩ := hf
  exact Module.Finite.of_surjective g (Function.RightInverse.surjective (g := f) (fun l => LinearMap.congr_fun hg l))

lemma partC (f : L →ₗ[A] (Fin (n + 1) → A)) (f' : L' →ₗ[A] (Fin (n + 1) → A)) (hf : Good n f) (hf' : Good n f') :
        Good n (LinearMap.range f).subtype ∧
        (LinearMap.range f = LinearMap.range f' ↔ ∃ e : L ≃ₗ[A] L', ∀ l, f' (e l) = f l) ∧
        ∀ e e' : L ≃ₗ[A] L', (∀ l, f' (e l) = f l) → (∀ l, f' (e' l) = f l) → e = e' := by
  refine ⟨good_range hf, ⟨fun h => ?_, ?_⟩, fun e e' h h' => LinearEquiv.ext fun l => good_inj hf' ((h l).trans (h' l).symm)⟩
  · let e := (LinearEquiv.ofInjective f (good_inj hf)).trans ((LinearEquiv.ofEq _ _ h).trans (LinearEquiv.ofInjective f' (good_inj hf')).symm)
    refine ⟨e, fun l => ?_⟩
    have : (LinearEquiv.ofInjective f' (good_inj hf')) (e l) = LinearEquiv.ofEq _ _ h (LinearEquiv.ofInjective f (good_inj hf) l) := by simp [e]
    exact congrArg Subtype.val this
  · rintro ⟨e, he⟩
    ext v
    constructor
    · rintro ⟨l, rfl⟩; exact ⟨e l, he l⟩
    · rintro ⟨l, rfl⟩; exact ⟨e.symm l, by rw [← he, e.apply_symm_apply]⟩

variable (B : Type u) [CommRing B] [Algebra A B]

/-- base change of a map to a free module -/
noncomputable def bc (f : L →ₗ[A] (Fin (n + 1) → A)) : B ⊗[A] L →ₗ[B] (Fin (n + 1) → B) :=
  (TensorProduct.piScalarRight A B B (Fin (n + 1))).toLinearMap ∘ₗ f.baseChange B

lemma bc_tmul (f : L →ₗ[A] (Fin (n + 1) → A)) (b : B) (l : L) (i : Fin (n + 1)) : bc B f (b ⊗ₜ l) i = b * algebraMap A B (f l i) := by
  simp [bc, Algebra.smul_def, mul_comm]

lemma bc_good {f : L →ₗ[A] (Fin (n + 1) → A)} (hf : Good n f) : Good n (bc B f) := by
  haveI := good_finite hf
  obtain ⟨⟨g, hg⟩, h1, h2⟩ := hf
  refine ⟨⟨g.baseChange B ∘ₗ (TensorProduct.piScalarRight A B B (Fin (n + 1))).symm.toLinearMap, ?_⟩, inferInstance, fun q => ?_⟩
  · apply LinearMap.ext
    intro x
    simp only [bc, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.id_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id, LinearMap.id_apply]
  · rw [Module.rankAtStalk_baseChange]; exact h2 _

lemma bc_range (f : L →ₗ[A] (Fin (n + 1) → A)) : LinearMap.range (bc B f) =
    Submodule.span B ((fun (v : Fin (n + 1) → A) (i : Fin (n + 1)) => algebraMap A B (v i)) '' (LinearMap.range f : Set (Fin (n + 1) → A))) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul b l =>
      have : bc B f (b ⊗ₜ l) = b • (fun i => algebraMap A B (f l i)) := by ext i; simp [bc_tmul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f l, ⟨l, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ l, by ext i; simp [bc_tmul]⟩
end good

/-- pushforward of submodules -/
def psh (n : ℕ) {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (N : Submodule A (Fin (n + 1) → A)) : Submodule B (Fin (n + 1) → B) :=
  Submodule.span B ((fun (v : Fin (n + 1) → A) (i : Fin (n + 1)) => φ (v i)) '' (N : Set (Fin (n + 1) → A)))

lemma psh_good (n : ℕ) {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (N : Submodule A (Fin (n + 1) → A)) (hN : Good n N.subtype) :
    Good n (psh n φ N).subtype := by
  letI := φ.toAlgebra
  have h1 := good_range (bc_good B hN)
  have h2 : LinearMap.range (bc B N.subtype) = psh n φ N := by rw [bc_range, Submodule.range_subtype]; rfl
  rw [← h2]
  exact h1

lemma psh_id (n : ℕ) {A : Type u} [CommRing A] (N : Submodule A (Fin (n + 1) → A)) : psh n (RingHom.id A) N = N := by
  have : ((fun (v : Fin (n + 1) → A) (i : Fin (n + 1)) => (RingHom.id A) (v i)) '' (N : Set (Fin (n + 1) → A))) = N := Set.image_id _
  rw [psh, this, Submodule.span_eq]

lemma psh_comp (n : ℕ) {A B D : Type u} [CommRing A] [CommRing B] [CommRing D] (φ : A →+* B) (ψ : B →+* D) (N : Submodule A (Fin (n + 1) → A)) :
    psh n (ψ.comp φ) N = psh n ψ (psh n φ N) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact Submodule.subset_span ⟨fun i => φ (v i), Submodule.subset_span ⟨v, hv, rfl⟩, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    change (fun i => ψ (w i)) ∈ psh n (ψ.comp φ) N
    refine Submodule.span_induction (p := fun w _ => (fun i => ψ (w i)) ∈ psh n (ψ.comp φ) N) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v, hv, rfl⟩
      exact Submodule.subset_span ⟨v, hv, rfl⟩
    · have := Submodule.zero_mem (psh n (ψ.comp φ) N)
      convert this using 1
      ext i; simp
    · intro x y _ _ hx hy
      have := Submodule.add_mem _ hx hy
      convert this using 1
      ext i; simp
    · intro b x _ hx
      have := Submodule.smul_mem _ (ψ b) hx
      convert this using 1
      ext i; simp

/-- the functor -/
def XX (n : ℕ) : CommRingCat.{u} ⥤ Type u where
  obj A := {N : Submodule A (Fin (n + 1) → A) // Good n N.subtype}
  map φ := ↾ fun N => ⟨psh n φ.hom N.1, psh_good n φ.hom N.1 N.2⟩
  map_id A := by
    refine ConcreteCategory.hom_ext _ _ fun N => ?_
    exact Subtype.ext (psh_id n N.1)
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun N => ?_
    exact Subtype.ext (psh_comp n φ.hom ψ.hom N.1)
end Aux480672

namespace Aux480672
open OMA.S_mo_480672 CategoryTheory TensorProduct
universe u

lemma pext {n : ℕ} {x y : Pair.{u} n} {f g : Pair.Hom x y} (h1 : f.base = g.base) (h2 : f.top = g.top) : f = g := by
  cases f; cases g; cases h1; cases h2; rfl

lemma pair_cocart {n : ℕ} {x y : Pair.{u} n} (φ : x ⟶ y)
    (h : ∀ (z : Pair.{u} n) (g : y.ring ⟶ z.ring) (ψ : x ⟶ z), Pair.Hom.base φ ≫ g = Pair.Hom.base ψ →
      ∃! χ : y ⟶ z, Pair.Hom.base χ = g ∧ φ ≫ χ = ψ) :
    (Pair.proj n).IsStronglyCocartesian ((Pair.proj n).map φ) φ where
  universal_property' {z} g ψ hψ := by
    have h1 := (lift_iff (p := Pair.proj n) _ ψ).1 hψ
    obtain ⟨χ, ⟨h2, h3⟩, h4⟩ := h z g ψ h1
    exact ⟨χ, ⟨(lift_iff (p := Pair.proj n) _ _).2 h2.symm, h3⟩, fun χ' h' =>
      h4 χ' ⟨((lift_iff (p := Pair.proj n) _ _).1 h'.1).symm, h'.2⟩⟩

section lift
variable {n : ℕ} (A B : CommRingCat.{u}) (L : ModuleCat.{u} A) (m : L →ₗ[A] (Fin (n + 1) → A)) [Algebra A B]

/-- base change of a pair -/
noncomputable def bcP : Pair.{u} n := ⟨B, ModuleCat.of B (B ⊗[A] L), bc B m⟩

/-- the canonical arrow -/
noncomputable def bcH : (⟨A, L, m⟩ : Pair.{u} n) ⟶ bcP A B L m where
  base := CommRingCat.ofHom (algebraMap A B)
  top := ((TensorProduct.mk A B L) 1).toAddMonoidHom
  smul a l := by
    change (1 : B) ⊗ₜ[A] (a • l) = (algebraMap A B a) • ((1 : B) ⊗ₜ[A] l)
    rw [TensorProduct.tmul_smul, algebraMap_smul]
  comm l i := by
    change bc B m ((1 : B) ⊗ₜ[A] l) i = algebraMap A B (m l i)
    rw [bc_tmul, one_mul]

/-- the induced map -/
noncomputable def ind (z : Pair.{u} n) (g : B ⟶ z.ring) (ψ : Pair.Hom (⟨A, L, m⟩ : Pair.{u} n) z)
    (h : ∀ a : A, g.hom (algebraMap A B a) = ψ.base.hom a) : B ⊗[A] L →+ z.mod :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun b : B => (AddMonoidHom.mk' (fun l : L => g.hom b • ψ.top l) (fun l l' => by rw [map_add, smul_add])))
      (fun b b' => by ext l; exact (congrArg (· • ψ.top l) (map_add g.hom b b')).trans (add_smul _ _ _)))
    (fun a b l => by
      change g.hom (a • b) • ψ.top l = g.hom b • ψ.top (a • l)
      rw [ψ.smul, smul_smul, Algebra.smul_def, map_mul, h, mul_comm])

lemma ind_tmul (z : Pair.{u} n) (g : B ⟶ z.ring) (ψ : Pair.Hom (⟨A, L, m⟩ : Pair.{u} n) z)
    (h : ∀ a : A, g.hom (algebraMap A B a) = ψ.base.hom a) (b : B) (l : L) : ind A B L m z g ψ h (b ⊗ₜ l) = g.hom b • ψ.top l := rfl

lemma ind_smul (z : Pair.{u} n) (g : B ⟶ z.ring) (ψ : Pair.Hom (⟨A, L, m⟩ : Pair.{u} n) z)
    (h : ∀ a : A, g.hom (algebraMap A B a) = ψ.base.hom a) (b : B) (x : B ⊗[A] L) : ind A B L m z g ψ h (b • x) = g.hom b • ind A B L m z g ψ h x := by
  induction x with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | tmul c l => rw [TensorProduct.smul_tmul', ind_tmul, ind_tmul, smul_smul, smul_eq_mul, map_mul]

lemma ind_comm (z : Pair.{u} n) (g : B ⟶ z.ring) (ψ : Pair.Hom (⟨A, L, m⟩ : Pair.{u} n) z)
    (h : ∀ a : A, g.hom (algebraMap A B a) = ψ.base.hom a) (x : B ⊗[A] L) (i : Fin (n + 1)) :
    z.map (ind A B L m z g ψ h x) i = g.hom (bc B m x i) := by
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, hx, hy]
  | tmul c l =>
    have h1 : z.map (ψ.top l) i = ψ.base.hom (m l i) := ψ.comm l i
    rw [ind_tmul, map_smul, Pi.smul_apply, h1, bc_tmul, map_mul, h, smul_eq_mul]

/-- the induced arrow -/
noncomputable def indH (z : Pair.{u} n) (g : B ⟶ z.ring) (ψ : Pair.Hom (⟨A, L, m⟩ : Pair.{u} n) z)
    (h : ∀ a : A, g.hom (algebraMap A B a) = ψ.base.hom a) : Pair.Hom (bcP A B L m) z where
  base := g
  top := ind A B L m z g ψ h
  smul b x := ind_smul A B L m z g ψ h b x
  comm x i := ind_comm A B L m z g ψ h x i

lemma bcH_cocart : (Pair.proj n).IsStronglyCocartesian ((Pair.proj n).map (bcH A B L m)) (bcH A B L m) := by
  refine pair_cocart _ fun z g ψ hψ => ?_
  have h : ∀ a : A, g.hom (algebraMap A B a) = (Pair.Hom.base ψ).hom a := fun a => congrArg (fun k : A ⟶ z.ring => k.hom a) hψ
  refine ⟨indH A B L m z g ψ h, ⟨rfl, pext hψ (AddMonoidHom.ext fun l => ?_)⟩, ?_⟩
  · change g.hom 1 • (Pair.Hom.top ψ) l = (Pair.Hom.top ψ) l
    rw [map_one, one_smul]
  · rintro χ ⟨h1, h2⟩
    refine pext h1 ?_
    refine AddMonoidHom.ext fun x => ?_
    change (Pair.Hom.top χ) x = ind A B L m z g ψ h x
    refine TensorProduct.induction_on (motive := fun x : B ⊗[A] L => (Pair.Hom.top χ) x = ind A B L m z g ψ h x) x ?_ (fun b l => ?_) (fun x y hx hy => ?_)
    · exact (map_zero (Pair.Hom.top χ)).trans (map_zero _).symm
    · have h3 : (Pair.Hom.top χ) ((1 : B) ⊗ₜ[A] l) = (Pair.Hom.top ψ) l := congrArg (fun k : (⟨A, L, m⟩ : Pair.{u} n) ⟶ z => (Pair.Hom.top k) l) h2
      have h4 : (Pair.Hom.top χ) (b • ((1 : B) ⊗ₜ[A] l)) = (Pair.Hom.base χ).hom b • (Pair.Hom.top χ) ((1 : B) ⊗ₜ[A] l) := Pair.Hom.smul χ b _
      rw [h3, h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h4
      exact h4
    · exact (map_add (Pair.Hom.top χ) x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
end lift

lemma good_iso {n : ℕ} (A : CommRingCat.{u}) (L L' : ModuleCat.{u} A) (f : L →ₗ[A] (Fin (n + 1) → A)) (f' : L' →ₗ[A] (Fin (n + 1) → A))
    (e : (⟨A, L, f⟩ : Pair.{u} n) ≅ ⟨A, L', f'⟩) (he : Pair.Hom.base e.hom = 𝟙 A) (hf : Good n f) : Good n f' := by
  have h1 : ∀ l, (Pair.Hom.top e.inv) ((Pair.Hom.top e.hom) l) = l := fun l =>
    congrArg (fun k : (⟨A, L, f⟩ : Pair.{u} n) ⟶ ⟨A, L, f⟩ => (Pair.Hom.top k) l) e.hom_inv_id
  have h2 : ∀ l, (Pair.Hom.top e.hom) ((Pair.Hom.top e.inv) l) = l := fun l =>
    congrArg (fun k : (⟨A, L', f'⟩ : Pair.{u} n) ⟶ ⟨A, L', f'⟩ => (Pair.Hom.top k) l) e.inv_hom_id
  have h3 : ∀ a : A, (Pair.Hom.base e.hom).hom a = a := fun a => by rw [he]; rfl
  let E : L ≃ₗ[A] L' :=
    { toFun := Pair.Hom.top e.hom
      map_add' := map_add _
      map_smul' := fun a l => (Pair.Hom.smul e.hom a l).trans (congrArg (· • (Pair.Hom.top e.hom) l) (h3 a))
      invFun := Pair.Hom.top e.inv
      left_inv := h1
      right_inv := h2 }
  exact good_equiv E (fun l => funext fun i => (Pair.Hom.comm e.hom l i).trans (h3 _)) hf

lemma partB (n : ℕ) : HasLifts (Pair.proj.{u} n) (Pair.IsGood n) ∧ Stable (Pair.proj.{u} n) (Pair.IsGood n) := by
  constructor
  · rintro ⟨A, L, m⟩ - B f
    change A ⟶ B at f
    letI := f.hom.toAlgebra
    exact ⟨bcP A B L m, bcH A B L m, bcH_cocart A B L m⟩
  · rintro ⟨A, L, m⟩ ⟨B, L', m'⟩ φ hφ hx
    letI := (Pair.Hom.base φ).hom.toAlgebra
    have h0 : (Pair.proj n).IsStronglyCocartesian ((Pair.proj n).map φ) (bcH A B L m) := bcH_cocart A B L m
    let e : bcP A B L m ≅ ⟨B, L', m'⟩ := Functor.IsCocartesian.codomainUniqueUpToIso (Pair.proj n) ((Pair.proj n).map φ) (bcH A B L m) φ
    have he : (Pair.proj n).IsHomLift (𝟙 B) e.hom := Functor.IsCocartesian.map_isHomLift (Pair.proj n) ((Pair.proj n).map φ) (bcH A B L m) φ
    exact good_iso B (ModuleCat.of B (B ⊗[A] L)) L' (bc B m) m' e ((lift_iff (p := Pair.proj n) (a := bcP A B L m) (b := ⟨B, L', m'⟩) (𝟙 B) e.hom).1 he).symm (bc_good B hx)
end Aux480672

universe u v₁ v₂ u₁ u₂
open OMA.S_mo_480672 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_480672.main := by
  refine ⟨fun p P h1 h2 => Aux480672.partA h1 h2, fun n => Aux480672.partB n, fun n => ⟨⟨Aux480672.XX n, fun A => Equiv.refl _, fun A B φ x => rfl⟩, ?_⟩⟩
  intro A _ L L' _ _ _ _ f f' hf hf'
  exact Aux480672.partC f f' hf hf'

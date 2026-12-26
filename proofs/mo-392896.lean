import OMAStatements.S_mo_392896
import Mathlib.Algebra.Ring.Int.Field

namespace OMA.S_mo_392896
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TrivSqZeroExt
open scoped Classical DualNumber

variable (R : Type) [CommRing R]

def toPair : DualNumber R ≃ₗ[ℤ] R × R where
  toFun x := (x.fst,x.snd)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dualFinite [Finite R] : Finite (DualNumber R) := Finite.of_injective _ (toPair R).injective

lemma finiteModule : Module.Finite ℤ (DualNumber ℤ) :=
  Module.Finite.of_surjective (toPair ℤ).symm.toLinearMap (toPair ℤ).symm.surjective

def dualScheme : Scheme.{0} := Spec (.of (DualNumber ℤ))

def specValues (S : Type) [CommRing S] :
    values R (Spec (.of S)) ≃ (S →+* R) where
  toFun f := (Spec.preimage f).hom
  invFun f := Spec.map (CommRingCat.ofHom f)
  left_inv f := Spec.map_preimage _
  right_inv f := by simp

def squareZero : (DualNumber ℤ →+* R) ≃ {r : R // r*r=0} where
  toFun f := ⟨f ε,by rw [← map_mul,DualNumber.eps_mul_eps,map_zero]⟩
  invFun r := (DualNumber.lift (R:=ℤ) ⟨(Algebra.ofId ℤ R,r.val),r.property,
    fun _ => Commute.all _ _⟩).toRingHom
  left_inv f := by
    apply RingHom.toIntAlgHom_injective
    apply DualNumber.algHom_ext
    exact DualNumber.lift_apply_eps _
  right_inv r := Subtype.ext (DualNumber.lift_apply_eps _)

def nilValues : values R dualScheme ≃ {r : R // r*r=0} :=
  (specValues R _).trans (squareZero R)

abbrev reducedUnique [IsReduced R] : Unique (values R dualScheme) where
  default := (nilValues R).symm ⟨0,zero_mul _⟩
  uniq y := by
    apply (nilValues R).injective
    apply Subtype.ext
    change ((nilValues R) y).val = ((nilValues R) ((nilValues R).symm _)).val
    rw [Equiv.apply_symm_apply]
    exact (IsReduced.eq_zero _ ⟨2,by rw [sq]; exact ((nilValues R) y).property⟩)

def tangent (k : Type) [Field k] :
    values (DualNumber k) dualScheme ≃ k :=
  (nilValues _).trans
    { toFun := fun x => x.val.snd
      invFun := fun x => ⟨inr x,inr_mul_inr k _ _⟩
      left_inv := by
        rintro ⟨x,hx⟩
        have h := congrArg TrivSqZeroExt.fst hx
        rw [fst_mul,fst_zero] at h
        have z := mul_self_eq_zero.mp h
        apply Subtype.ext
        exact TrivSqZeroExt.ext z.symm rfl
      right_inv := fun _ => rfl }

end
end OMA.S_mo_392896

namespace OMA.S_mo_392896
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

lemma finiteMaps (R D : Type) [CommRing R] [CommRing D] [Finite D]
    [Algebra.FiniteType ℤ R] : Finite (R →+* D) := by
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℤ R)
  apply Finite.of_injective (fun g : R →+* D => fun i : Fin n => g (f (MvPolynomial.X i)))
  intro g h e
  have eq : g.toIntAlgHom.comp f = h.toIntAlgHom.comp f :=
    MvPolynomial.algHom_ext (fun i => congrFun e i)
  ext x
  obtain ⟨x,rfl⟩ := hf x
  exact DFunLike.congr_fun eq x

lemma affineType (R : Type) [CommRing R]
    (h : LocallyOfFiniteType (specZIsTerminal.from (Spec (.of R)))) : Algebra.FiniteType ℤ R := by
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from _) (Spec.map (CommRingCat.ofHom (algebraMap ℤ R)))] at h
  exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h)

lemma finiteAffine (X : Scheme.{0}) [IsAffine X]
    (h : LocallyOfFiniteType (specZIsTerminal.from X)) (D : Type) [CommRing D] [Finite D] :
    Finite (values D X) := by
  have hl : LocallyOfFiniteType (specZIsTerminal.from (Spec Γ(X,⊤))) := by
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from _) (X.isoSpec.inv ≫ specZIsTerminal.from X)]
    infer_instance
  have := affineType Γ(X,⊤) hl
  have := finiteMaps Γ(X,⊤) D
  have := Finite.of_equiv _ (specValues D Γ(X,⊤)).symm
  exact Finite.of_injective (fun f : values D X => f ≫ X.isoSpec.hom)
    (fun f g h => (cancel_mono X.isoSpec.hom).mp h)

lemma finiteLocal (X : Scheme.{0}) (hX : eligible X)
    (D : Type) [CommRing D] [Finite D] [IsLocalRing D] : Finite (values D X) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace _).mp hX.2.1
  have : LocallyOfFiniteType (specZIsTerminal.from X) := hX.2.2
  let U := X.affineCover.finiteSubcover
  have fa (i : U.I₀) : Finite (values D (U.X i)) := by
    apply finiteAffine (U.X i) _ D
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from _) (U.f i ≫ specZIsTerminal.from X)]
    infer_instance
  let f := fun x : Σ i : U.I₀, values D (U.X i) => x.2 ≫ U.f x.1
  apply Finite.of_surjective f
  intro g
  let i := U.idx (g (IsLocalRing.closedPoint D))
  have hg : Set.range g ⊆ (U.f i).opensRange := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map g.continuous).mem_open
      (U.f _).opensRange.2 (U.covers _)
  exact ⟨⟨i,IsOpenImmersion.lift _ g hg⟩,IsOpenImmersion.lift_fac _ g hg⟩

end
end OMA.S_mo_392896

namespace OMA.S_mo_392896
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

lemma baseJacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_sInf_maximal.mpr
  intro I h
  by_cases h0 : I = ⊥
  · subst I
    refine ⟨{J | J.IsMaximal},fun _ h => Or.inl h,le_antisymm bot_le ?_⟩
    intro z hz
    rw [Ideal.mem_bot]
    by_contra ne
    obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (z.natAbs+1)
    let J : Ideal ℤ := Ideal.span {(q:ℤ)}
    have pq : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hp
    have hj : J.IsPrime := (Ideal.span_singleton_prime pq.ne_zero).mpr pq
    have jm := hj.isMaximal (by simpa [J] using pq.ne_zero)
    have mem : z ∈ J := sInf_le (s:={J : Ideal ℤ | J.IsMaximal}) (show J ∈ _ from jm) hz
    have dv := Int.natAbs_dvd_natAbs.mpr (Ideal.mem_span_singleton.mp mem)
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) dv
    simp at this
    omega
  · refine ⟨{I},?_,by simp⟩
    intro J hJ
    obtain rfl : J = I := hJ
    exact Or.inl (h.isMaximal h0)

lemma finiteField (k : Type) [Field k] [Algebra.FiniteType ℤ k] : Finite k := by
  have := baseJacobson
  have : Module.Finite ℤ k := finite_of_finite_type_of_isJacobsonRing ℤ k
  let I := (⊥ : Ideal k)
  let J := I.under ℤ
  have : J.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal I
  have nz : J ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField this Int.not_isField
  have : Finite (ℤ ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient nz
  have : Module.Finite (ℤ ⧸ J) (k ⧸ I) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Finite (k ⧸ I) := Module.finite_of_finite (ℤ ⧸ J)
  exact Finite.of_injective _ ((Ideal.Quotient.mk_bijective_iff_eq_bot I).mpr rfl).injective

lemma affineHasPoint (X : Scheme.{0}) [IsAffine X] [Nonempty X]
    (h : LocallyOfFiniteType (specZIsTerminal.from X)) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k), Nonempty (values k X) := by
  have hl : LocallyOfFiniteType (specZIsTerminal.from (Spec Γ(X,⊤))) := by
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from _) (X.isoSpec.inv ≫ specZIsTerminal.from X)]
    infer_instance
  have := affineType Γ(X,⊤) hl
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice (inferInstance : Nonempty X), trivial⟩⟩
  obtain ⟨J,hJ⟩ := Ideal.exists_maximal Γ(X,⊤)
  let k := Γ(X,⊤) ⧸ J
  let _ : Field k := Ideal.Quotient.field J
  have : Algebra.FiniteType ℤ k := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ J) Ideal.Quotient.mk_surjective
  have hk : Finite k := @finiteField k _ this
  exact ⟨k,inferInstance,hk,⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ X.isoSpec.inv⟩⟩

lemma nonemptyHasPoint (X : Scheme.{0}) (h : eligible X) (hx : Nonempty X) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k), Nonempty (values k X) := by
  have : LocallyOfFiniteType (specZIsTerminal.from X) := h.2.2
  obtain ⟨x⟩ := hx
  let U := X.affineCover
  let i := U.idx x
  have : Nonempty (U.X i) := ⟨(U.covers x).choose⟩
  have hl : LocallyOfFiniteType (specZIsTerminal.from (U.X i)) := by
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from _) (U.f i ≫ specZIsTerminal.from X)]
    infer_instance
  obtain ⟨k,f,g,⟨u⟩⟩ := affineHasPoint (U.X i) hl
  exact ⟨k,f,g,⟨u ≫ U.f i⟩⟩

end
end OMA.S_mo_392896

namespace OMA.S_mo_392896
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical DualNumber

abbrev axis := specZIsTerminal.from dualScheme
lemma finiteAxis : IsFinite axis := by
  have := finiteModule
  rw [show axis = Spec.map (CommRingCat.ofHom (algebraMap ℤ (DualNumber ℤ)))
    from specZIsTerminal.hom_ext _ _]
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr finiteModule)

def thicken (X : Scheme.{0}) := pullback (specZIsTerminal.from X) axis

lemma goodStep {X : Scheme.{0}} (h : eligible X) : eligible (thicken X) := by
  have := finiteAxis
  have hs : IsSeparated (specZIsTerminal.from X) := h.1
  have hq : QuasiCompact (specZIsTerminal.from X) := h.2.1
  have ht : LocallyOfFiniteType (specZIsTerminal.from X) := h.2.2
  unfold eligible thicken
  dsimp only
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from _)
    (pullback.fst (specZIsTerminal.from X) axis ≫ specZIsTerminal.from X)]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

def pairs (R : Type) [CommRing R] (X : Scheme.{0}) :
    values R (thicken X) ≃ values R X × values R dualScheme where
  toFun f := (f ≫ pullback.fst _ _, f ≫ pullback.snd _ _)
  invFun p := pullback.lift p.1 p.2 (specZIsTerminal.hom_ext _ _)
  left_inv _ := pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  right_inv _ := Prod.ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

def family (X : Scheme.{0}) : ℕ → Scheme.{0}
  | 0 => X
  | n+1 => thicken (family X n)

lemma allGood {X : Scheme.{0}} (h : eligible X) (n : ℕ) : eligible (family X n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact goodStep ih

def bij (X : Scheme.{0}) (R : Type) [CommRing R] [IsReduced R] (n : ℕ) :
    values R (family X n) ≃ values R X := by
  let _ := reducedUnique R
  induction n with
  | zero => exact Equiv.refl _
  | succ n ih =>
    exact ((pairs R (family X n)).trans (Equiv.prodUnique _ _)).trans ih

lemma formula (X : Scheme.{0}) (k : Type) [Field k] (n : ℕ) :
    Nat.card (values (DualNumber k) (family X n)) =
      Nat.card (values (DualNumber k) X) * (Nat.card k)^n := by
  induction n with
  | zero => rw [family,pow_zero,mul_one]
  | succ n ih =>
    rw [family,Nat.card_congr (pairs _ _),Nat.card_prod,ih,Nat.card_congr (tangent k),
      pow_succ,mul_assoc]
end
end OMA.S_mo_392896

namespace OMA.S_mo_392896
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical DualNumber

def onValues (D : Type) [CommRing D] {X Y : Scheme.{0}} (e : X ≅ Y) :
    values D X ≃ values D Y where
  toFun x := x ≫ e.hom
  invFun x := x ≫ e.inv
  left_inv x := by simp
  right_inv x := by simp

lemma distinguish (X : Scheme.{0}) (h : eligible X) (k : Type) [Field k] [Finite k]
    (v : values k X) (m n : ℕ) (ne : m ≠ n) : ¬ Nonempty (family X m ≅ family X n) := by
  rintro ⟨e⟩
  have hD := dualFinite k
  have hX := finiteLocal X h (DualNumber k)
  have hk : Nonempty (values (DualNumber k) X) :=
    ⟨Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ v⟩
  have pos : 0 < Nat.card (values (DualNumber k) X) := Nat.card_pos
  have he := Nat.card_congr (onValues (DualNumber k) e)
  rw [formula,formula] at he
  have eq := Nat.eq_of_mul_eq_mul_left pos he
  have gt : 1 < Nat.card k := by
    let _ := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  exact ne (le_antisymm ((Nat.pow_le_pow_iff_right gt).mp eq.le)
    ((Nat.pow_le_pow_iff_right gt).mp eq.ge))
end
end OMA.S_mo_392896

open OMA.S_mo_392896 AlgebraicGeometry
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_392896.main := by
  intro X h
  refine ⟨fun k _ _ => finiteLocal X h k,⟨?_,?_⟩,?_⟩
  · intro emp k _ _
    exact ⟨fun f => emp.false (f (IsLocalRing.closedPoint k))⟩
  · intro none
    refine ⟨fun x => ?_⟩
    obtain ⟨k,hk,fk,⟨u⟩⟩ := nonemptyHasPoint X h ⟨x⟩
    exact (none k).false u
  · intro hx
    obtain ⟨k,hk,fk,⟨u⟩⟩ := nonemptyHasPoint X h hx
    refine ⟨family X,fun n => ⟨allGood h n,?_,fun R _ _ => ⟨bij X R n⟩⟩,
      fun L _ _ _ => formula X L,distinguish X h k u⟩
    intro L _ _
    exact Nat.card_congr (bij X L n).symm

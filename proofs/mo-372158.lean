import OMAStatements.S_mo_372158

open CategoryTheory OMA.S_mo_372158

namespace Work372158

variable (C : Type) [Groupoid.{0} C]

def hm (X : C) : Aut X →* End X where
  toFun a := a.hom
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def F : (Σ o : Quotient (isIsomorphicSetoid C), SingleObj (Aut o.out)) ⥤ C :=
  Sigma.desc (fun o => SingleObj.functor (hm C o.out))

theorem isEquiv : Nonempty ((Σ o : Quotient (isIsomorphicSetoid C), SingleObj (Aut o.out)) ≌ C) := by
  have faith : (F C).Faithful := by
    constructor
    intro X Y
    obtain ⟨o, u⟩ := X
    obtain ⟨o', u'⟩ := Y
    intro f g h
    change Sigma.SigmaHom _ _ at f g
    cases f with
    | mk f =>
      cases g with
      | mk g =>
        congr 1
        exact Iso.ext h
  have full : (F C).Full := by
    constructor
    rintro ⟨o, u⟩ ⟨o', u'⟩ g
    have e : o = o' := by
      rw [← Quotient.out_eq o, ← Quotient.out_eq o']
      exact Quotient.sound ⟨(Groupoid.isoEquivHom o.out o'.out).symm g⟩
    subst e
    exact ⟨Sigma.SigmaHom.mk ((Groupoid.isoEquivHom o.out o.out).symm g), rfl⟩
  have ess : (F C).EssSurj := by
    constructor
    intro X
    refine ⟨⟨Quotient.mk (isIsomorphicSetoid C) X, SingleObj.star _⟩, ?_⟩
    exact Quotient.mk_out (s := isIsomorphicSetoid C) X
  have : (F C).IsEquivalence := {}
  exact ⟨(F C).asEquivalence⟩

theorem iso (D : Type) [Groupoid.{0} D] (E : Type) [Groupoid.{0} E] (e : D ≌ E) (X : D) :
    Nonempty (Aut X ≃* Aut (e.functor.obj X)) :=
  ⟨e.fullyFaithfulFunctor.autMulEquivOfFullyFaithful X⟩

noncomputable def zero : Aut (Pt.mk 0) ≃* Multiplicative ℝ where
  toFun a := Multiplicative.ofAdd a.hom.1
  invFun a := (Groupoid.isoEquivHom (Pt.mk 0) (Pt.mk 0)).symm
    ⟨a.toAdd, rfl, by simp⟩
  left_inv a := Iso.ext (Subtype.ext rfl)
  right_inv a := rfl
  map_mul' a b := by
    change Multiplicative.ofAdd (b.hom.1 + a.hom.1 + 0 * b.hom.1 * a.hom.1)
      = Multiplicative.ofAdd (a.hom.1 + b.hom.1)
    congr 1
    ring

noncomputable def nz (t : ℝ) (ht : t ≠ 0) : Aut (Pt.mk t) ≃* ℝˣ where
  toFun a := Units.mk0 (1 + t * a.hom.1) a.hom.2.2
  invFun u := (Groupoid.isoEquivHom (Pt.mk t) (Pt.mk t)).symm
    ⟨((u : ℝ) - 1) / t, rfl, by
      have e : 1 + t * (((u : ℝ) - 1) / t) = u := by
        rw [mul_div_cancel₀ _ ht]; ring
      change 1 + t * (((u : ℝ) - 1) / t) ≠ 0
      rw [e]; exact u.ne_zero⟩
  left_inv a := by
    refine Iso.ext (Subtype.ext ?_)
    change (1 + t * a.hom.1 - 1) / t = a.hom.1
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ht]
  right_inv u := by
    refine Units.ext ?_
    change 1 + t * (((u : ℝ) - 1) / t) = u
    rw [mul_div_cancel₀ _ ht]; ring
  map_mul' a b := by
    refine Units.ext ?_
    change 1 + t * (b.hom.1 + a.hom.1 + t * b.hom.1 * a.hom.1)
      = (1 + t * a.hom.1) * (1 + t * b.hom.1)
    ring

theorem differ : IsEmpty (Multiplicative ℝ ≃* ℝˣ) := by
  refine ⟨fun e => ?_⟩
  have h : e.symm (-1) * e.symm (-1) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  have h' : (e.symm (-1)).toAdd + (e.symm (-1)).toAdd = 0 := congrArg Multiplicative.toAdd h
  have z : e.symm (-1) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]; linarith
  have : (-1 : ℝˣ) = 1 := by
    have := congrArg e z
    rwa [MulEquiv.apply_symm_apply, map_one] at this
  have := congrArg Units.val this
  norm_num at this

end Work372158

theorem OMA.solution : type_of% @OMA.S_mo_372158.main := by
  refine ⟨fun C _ => Work372158.isEquiv C, fun C D _ _ e X => Work372158.iso C D e X,
    ⟨?_, ?_, ?_⟩, ⟨Work372158.zero⟩, fun t ht => ⟨Work372158.nz t ht⟩, fun D _ h => ?_⟩
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · exact ContDiff.contDiffOn (by fun_prop)
  · exact ContDiffOn.div (ContDiff.contDiffOn (by fun_prop)) (ContDiff.contDiffOn (by fun_prop))
      (fun q hq => hq)
  · refine ⟨fun e => ?_⟩
    obtain ⟨a⟩ := Work372158.iso Pt D e (Pt.mk 0)
    obtain ⟨b⟩ := Work372158.iso Pt D e (Pt.mk 1)
    obtain ⟨c⟩ := h (e.functor.obj (Pt.mk 0)) (e.functor.obj (Pt.mk 1))
    exact Work372158.differ.false
      (Work372158.zero.symm.trans (a.trans (c.trans (b.symm.trans (Work372158.nz 1 one_ne_zero)))))

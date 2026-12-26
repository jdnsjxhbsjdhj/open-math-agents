import OMAStatements.S_mo_142096
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Order.Filter.Cofinite

open OMA.S_mo_142096 PresentedGroup SemidirectProduct
namespace Proof_S_mo_142096

variable {n m : ℕ} {R : Set (FreeGroup (Fin n))} {S : Set (FreeGroup (Fin m))}

private lemma words (R : Set (FreeGroup (Fin n))) (x y : FreeGroup (Fin n)) :
    PresentedGroup.mk R x = PresentedGroup.mk R y ↔ Derives R (x * y⁻¹) := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,PresentedGroup.mk_eq_one_iff]
  let H : Subgroup (FreeGroup (Fin n)) := {
    carrier := {w | Derives R w}
    one_mem' := .one
    mul_mem' := fun {_ _} => .mul _ _
    inv_mem' := fun {_} => .inv _
  }
  have hN : H.Normal := ⟨fun x hx g => Derives.conj _ _ hx⟩
  constructor
  · exact fun h => (Subgroup.normalClosure_le_normal (N := H)
      (fun w hw => Derives.rel w hw)) h
  · intro h
    generalize x * y⁻¹ = w at h ⊢
    induction h with
    | one => exact one_mem _
    | rel w hw => exact Subgroup.subset_normalClosure hw
    | inv _ _ ih => exact inv_mem ih
    | mul _ _ _ _ ih ig => exact mul_mem ih ig
    | conj _ g _ ih => exact Subgroup.normalClosure_normal.conj_mem _ ih g

private lemma cyc {H : Type} [Group H] {a b : Z →* H} (h : a step = b step) : a = b :=
  (zpowersHom H).symm.injective h

private lemma step_gen (z : Z) : step ^ z.toAdd = z :=
  DFunLike.congr_fun ((zpowersHom Z).apply_symm_apply (MonoidHom.id Z)) z

private lemma iterate {H G : Type} [Group H] [Group G]
    (a : Z →* MulAut H) (b : Z →* MulAut G) (f : H →* G)
    (h : ∀ x, f (a step x) = b step (f x)) (z : Z) :
    ∀ x, f (a z x) = b z (f x) := by
  have hneg (x : H) : f (a step⁻¹ x) = b step⁻¹ (f x) := by
    apply (b step).injective
    rw [← h,← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,
      mul_inv_cancel,map_one,map_one,MulAut.one_apply,MulAut.one_apply]
  rw [← step_gen z]
  apply zpow_induction_left (P := fun k => ∀ x, f (a k x) = b k (f x))
  · intro x
    simp
  · intro k hk x
    rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,h,hk]
  · intro k hk x
    rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,hneg,hk]

variable {p : PresentedGroup R →* Z}

private lemma back_hom (c : Candidate R S) (hc : Pass p c) :
    ∃ b : (PresentedGroup S ⋊[c.twist.act] Z) →* PresentedGroup R, ∀ y, b y = c.back y := by
  let t := zpowersHom (PresentedGroup R) c.letter
  let d := MulAut.conj.comp t
  have h₁ : c.incl.hom.comp (c.twist.act step).toMonoidHom =
      (d step).toMonoidHom.comp c.incl.hom := by
    apply PresentedGroup.ext
    intro i
    change c.incl.hom (c.twist.act step (of i)) =
      t step * c.incl.hom (of i) * (t step)⁻¹
    simpa only [Twist.act,t,zpowersHom_apply,show step.toAdd = (1 : ℤ) from rfl,zpow_one]
      using hc.2.1 i
  have hall (k : Z) : c.incl.hom.comp (c.twist.act k).toMonoidHom =
      (MulAut.conj (t k)).toMonoidHom.comp c.incl.hom :=
    MonoidHom.ext (iterate c.twist.act d c.incl.hom (DFunLike.congr_fun h₁) k)
  exact ⟨SemidirectProduct.lift c.incl.hom t hall,fun _ => rfl⟩

private lemma kerEquiv {G H : Type} [Group G] [Group H] {p : G →* Z}
    {a : Z →* MulAut H} (e : G ≃* (H ⋊[a] Z)) (hp : ∀ x, (e x).right = p x) :
    Nonempty (H ≃* p.ker) := by
  let f := e.symm.toMonoidHom.comp (inl : H →* H ⋊[a] Z)
  have hf (y : H) : f y ∈ p.ker := by
    change p (e.symm (inl y)) = 1
    rw [← hp,e.apply_symm_apply,right_inl]
  refine ⟨MulEquiv.ofBijective (f.codRestrict p.ker hf) ⟨?_,?_⟩⟩
  · intro x y he
    exact SemidirectProduct.inl_injective (e.symm.injective (congrArg Subtype.val he))
  · intro x
    have h : (e x.val).right = 1 := (hp _).trans x.property
    refine ⟨(e x.val).left,Subtype.ext ?_⟩
    change e.symm (inl (e x.val).left) = x.val
    apply e.injective
    rw [e.apply_symm_apply]
    exact SemidirectProduct.ext rfl h.symm

private lemma sound (c : Candidate R S) (hc : Pass p c) :
    Nonempty (PresentedGroup S ≃* p.ker) ∧
      ∃ e : PresentedGroup R ≃* (PresentedGroup S ⋊[c.twist.act] Z),
        (∀ x, e x = c.forward.hom x) ∧ (∀ y, e.symm y = c.back y) ∧ ∀ x, (e x).right = p x := by
  obtain ⟨b,hb⟩ := back_hom c hc
  have hproj : SemidirectProduct.rightHom.comp c.forward.hom = p :=
    PresentedGroup.ext hc.1
  have hleft : b.comp c.forward.hom = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    exact (hb _).trans (hc.2.2.1 i)
  have hright : c.forward.hom.comp b = MonoidHom.id _ := by
    apply SemidirectProduct.hom_ext
    · apply PresentedGroup.ext
      intro j
      change c.forward.hom (b (inl (of j))) = inl (of j)
      rw [hb]
      simpa [Candidate.back] using hc.2.2.2.1 j
    · apply cyc
      change c.forward.hom (b (inr step)) = inr step
      rw [hb]
      simpa [Candidate.back,show step.toAdd = (1 : ℤ) from rfl] using hc.2.2.2.2
  let e : PresentedGroup R ≃* (PresentedGroup S ⋊[c.twist.act] Z) := {
    toFun := c.forward.hom
    invFun := b
    left_inv := DFunLike.congr_fun hleft
    right_inv := DFunLike.congr_fun hright
    map_mul' := map_mul _
  }
  have he : ∀ x, (e x).right = p x := DFunLike.congr_fun hproj
  exact ⟨kerEquiv e he,e,fun _ => rfl,hb,he⟩

-- Any homomorphism out of a presented group can be tabulated on generators.
private lemma tabulate {H : Type} [Group H] (f : PresentedGroup R →* H) :
    ∃ t : Table R H, t.hom = f := by
  let v : Fin n → H := fun i => f (of i)
  have h : FreeGroup.lift v = f.comp (PresentedGroup.mk R) := by
    apply FreeGroup.ext_hom
    intro a
    rw [FreeGroup.lift_apply_of]
    rfl
  have hr (r) (hr : r ∈ R) : FreeGroup.lift v r = 1 := by
    rw [h,MonoidHom.comp_apply,PresentedGroup.one_of_mem hr,map_one]
  refine ⟨⟨v,hr⟩,PresentedGroup.ext ?_⟩
  intro i
  exact PresentedGroup.toGroup.of hr

private lemma asTwist (a : Z →* MulAut (PresentedGroup S)) :
    ∃ t : Twist S, t.act = a := by
  obtain ⟨f,hf⟩ := tabulate (a step).toMonoidHom
  obtain ⟨g,hg⟩ := tabulate (a step).symm.toMonoidHom
  have gf (i : Fin m) : g.hom (f.hom (of i)) = of i := by
    rw [hg,hf]
    exact (a step).symm_apply_apply _
  have fg (i : Fin m) : f.hom (g.hom (of i)) = of i := by
    rw [hf,hg]
    exact (a step).apply_symm_apply _
  let t : Twist S := ⟨f,g,gf,fg⟩
  refine ⟨t,cyc ?_⟩
  change t.aut ^ (1 : ℤ) = a step
  rw [zpow_one]
  apply MulEquiv.ext
  intro y
  change f.hom y = (a step) y
  rw [hf]
  rfl

private lemma encode (a : Z →* MulAut (PresentedGroup S))
    (e : PresentedGroup R ≃* (PresentedGroup S ⋊[a] Z)) (h : ∀ x, (e x).right = p x) :
    ∃ c : Candidate R S, Pass p c := by
  obtain ⟨t,rfl⟩ := asTwist a
  obtain ⟨u,hu⟩ := tabulate e.toMonoidHom
  obtain ⟨v,hv⟩ := tabulate (e.symm.toMonoidHom.comp inl)
  let s := e.symm (inr step)
  let c : Candidate R S := ⟨t,u,v,s⟩
  have fwd (x) : c.forward.hom x = e x := DFunLike.congr_fun hu x
  have incl (y) : c.incl.hom y = e.symm (inl y) := DFunLike.congr_fun hv y
  have bwd (y) : c.back y = e.symm y := by
    change c.incl.hom y.left * (e.symm (inr step)) ^ y.right.toAdd = e.symm y
    rw [incl,← map_zpow,← map_zpow,step_gen,← map_mul,inl_left_mul_inr_right]
  refine ⟨c,fun i => by rw [fwd,h],?_,fun i => by rw [fwd,bwd,e.symm_apply_apply],?_,?_⟩
  · intro j
    have ht : t.act step = t.aut := zpow_one _
    change c.incl.hom (t.aut (of j)) = s * c.incl.hom (of j) * s⁻¹
    rw [← ht,incl,incl,inl_aut,map_mul,map_mul,map_inv,map_inv]
  · intro j
    rw [fwd,incl,e.apply_symm_apply]
  · rw [fwd]
    exact e.apply_symm_apply _

-- A finite presentation of the kernel turns the given quotient into a
-- group extension. Lifting the single positive generator splits it.
private lemma complete (hp : Function.Surjective p) [Group.IsFinitelyPresented p.ker] :
    ∃ (m : ℕ) (S : Set (FreeGroup (Fin m))), S.Finite ∧ ∃ c : Candidate R S, Pass p c := by
  obtain ⟨m,S,hS,⟨u⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := p.ker)
  refine ⟨m,S,hS,?_⟩
  let j := p.ker.subtype.comp u.symm.toMonoidHom
  have hj : j.range = p.ker := by
    apply SetLike.ext
    intro x
    constructor
    · rintro ⟨y,rfl⟩
      exact (u.symm y).property
    · intro hx
      refine ⟨u ⟨x,hx⟩,?_⟩
      change (u.symm (u ⟨x,hx⟩)).val = x
      rw [u.symm_apply_apply]
  let E : GroupExtension (PresentedGroup S) (PresentedGroup R) Z := {
    inl := j
    rightHom := p
    inl_injective := p.ker.subtype_injective.comp u.symm.injective
    range_inl_eq_ker_rightHom := hj
    rightHom_surjective := hp
  }
  obtain ⟨s,hs⟩ := hp step
  let σ : E.Splitting := {
    toMonoidHom := zpowersHom _ s
    rightInverse_rightHom := fun z => by
      change p (s ^ z.toAdd) = z
      rw [map_zpow,hs,step_gen]
  }
  exact encode σ.conjAct σ.semidirectProductMulEquiv.symm (fun _ => rfl)


-- Detect any nontrivial free factor at every integer coordinate.
open Filter
variable (H : Type) [Group H]

private def shift : Z →* MulAut (Z → H) where
  toFun z := {
    toFun := fun f i => f (i * z)
    invFun := fun f i => f (i * z⁻¹)
    left_inv := fun f => by funext i; simp
    right_inv := fun f => by funext i; simp
    map_mul' := fun _ _ => rfl
  }
  map_one' := by
    apply MulEquiv.ext
    intro f
    funext i
    exact congrArg f (mul_one i)
  map_mul' := by
    intro x y
    apply MulEquiv.ext
    intro f
    funext i
    exact congrArg f (mul_assoc i x y).symm

private def atZero : H →* (Z → H) where
  toFun h i := if i = 1 then h else 1
  map_one' := by funext i; simp
  map_mul' := by intro x y; funext i; simp only [Pi.mul_apply]; split <;> simp

private def track : Monoid.Coprod H Z →* ((Z → H) ⋊[shift H] Z) :=
  Monoid.Coprod.lift (inl.comp (atZero H)) inr

private lemma height : rightHom.comp (track H) = Monoid.Coprod.snd :=
  Monoid.Coprod.hom_ext rfl rfl

private lemma support (x : Monoid.Coprod H Z) : ∀ᶠ i in cofinite, (track H x).left i = 1 := by
  induction x using Monoid.Coprod.induction_on with
  | inl h =>
    exact (eventually_cofinite_ne (1 : Z)).mono (fun _ hi => if_neg hi)
  | inr z => exact Eventually.of_forall fun _ => rfl
  | mul x y hx hy =>
    have h : Function.Injective (fun i => i * (track H x).right) := fun _ _ => mul_right_cancel
    have hs := h.tendsto_cofinite.eventually hy
    apply (hx.and hs).mono
    intro i hi
    rw [map_mul,mul_left,Pi.mul_apply,hi.1,one_mul]
    exact hi.2

private def readAt (i : Z) :
    (Monoid.Coprod.snd : Monoid.Coprod H Z →* Z).ker →* H where
  toFun x := (track H x.val).left i
  map_one' := by simp
  map_mul' x y := by
    have hx : (track H x.val).right = 1 := (DFunLike.congr_fun (height H) x.val).trans x.property
    change (track H (x.val * y.val)).left i = _
    rw [map_mul,mul_left,hx,map_one,MulAut.one_apply,Pi.mul_apply]

-- Conjugating by the free generator moves an arbitrary value to any coordinate.
private lemma readSurjective (i : Z) : Function.Surjective (readAt H i) := by
  intro y
  let j := i⁻¹
  let x : Monoid.Coprod H Z :=
    Monoid.Coprod.inr j * Monoid.Coprod.inl y * Monoid.Coprod.inr j⁻¹
  have hx : x ∈ (Monoid.Coprod.snd : Monoid.Coprod H Z →* Z).ker := by
    simp [MonoidHom.mem_ker,x]
  refine ⟨⟨x,hx⟩,?_⟩
  have ht : track H x = inl (shift H j (atZero H y)) := by
    unfold x
    rw [map_mul,map_mul,inl_aut]
    rfl
  change (track H x).left i = y
  rw [ht,left_inl]
  change (if i * i⁻¹ = 1 then y else 1) = y
  rw [if_pos (mul_inv_cancel _)]

private lemma obstruction :
    Group.IsFinitelyPresented (Monoid.Coprod.snd : Monoid.Coprod H Z →* Z).ker ↔
      Subsingleton H := by
  let p := (Monoid.Coprod.snd : Monoid.Coprod H Z →* Z)
  constructor
  · intro hk
    obtain ⟨n,f,hf,_⟩ := hk.out
    have hv : ∀ᶠ i in cofinite, ∀ a : Fin n, readAt H i (f (FreeGroup.of a)) = 1 :=
      eventually_all.mpr fun a => support H (f (FreeGroup.of a)).val
    obtain ⟨i,hi⟩ := hv.exists
    have hzero : (readAt H i).comp f = 1 := FreeGroup.ext_hom _ _ hi
    have trivial (y : H) : y = 1 := by
      obtain ⟨w,rfl⟩ := (readSurjective H i).comp hf y
      exact DFunLike.congr_fun hzero w
    exact ⟨fun a b => (trivial a).trans (trivial b).symm⟩
  · intro hs
    have hr : (Monoid.Coprod.inr : Z →* Monoid.Coprod H Z).comp p = MonoidHom.id _ :=
      Monoid.Coprod.hom_ext (Subsingleton.elim _ _) rfl
    have hl : Function.LeftInverse (Monoid.Coprod.inr : Z →* Monoid.Coprod H Z) p :=
      DFunLike.congr_fun hr
    have hinj : Function.Injective p := hl.injective
    change Group.IsFinitelyPresented p.ker
    rw [p.ker_eq_bot hinj]
    infer_instance

end Proof_S_mo_142096

open Proof_S_mo_142096

theorem OMA.solution : type_of% @OMA.S_mo_142096.main := by
  refine ⟨fun R => words R,fun H _ _ => ⟨inferInstance,Monoid.Coprod.snd_surjective,obstruction H⟩,?_⟩
  intro n R _ p hp
  refine ⟨⟨fun h => complete hp,?_⟩,fun c => sound c⟩
  rintro ⟨m,S,hS,c,hc⟩
  let _ := hS.to_subtype
  obtain ⟨e⟩ := (sound c hc).1
  exact Group.IsFinitelyPresented.equiv e

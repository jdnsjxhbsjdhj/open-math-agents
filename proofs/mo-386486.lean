import OMAStatements.S_mo_386486
import Mathlib
namespace OMA_H_C
open OMA.S_mo_386486
variable {G : Type} [Group G]
lemma eqv (a b : CentExt2 G) (f : @MonoidHom a.E b.E a.grp.toMulOne b.grp.toMulOne)
    (i : ∀ z, f (a.ι z) = b.ι z) (p : ∀ x, b.π (f x) = a.π x) : ExtEquiv a b := by
  letI := a.grp
  letI := b.grp
  refine ⟨MulEquiv.ofBijective f ⟨(injective_iff_map_eq_one f).2 fun x h => ?_, fun y => ?_⟩, i, p⟩
  · obtain ⟨z,rfl⟩ := (a.exact x).1 (by rw [← p, h, map_one])
    rw [i, ← map_one b.ι] at h
    rw [b.ι_inj h, map_one]
  · obtain ⟨x,hx⟩ := a.π_surj (b.π y)
    obtain ⟨z,hz⟩ := (b.exact (y / f x)).1 (by simp [p, hx])
    exact ⟨a.ι z * x, by simp [i, hz]⟩

lemma uniq {H : Type} [Group H] (a : CentExt2 H) (h : commutator G = ⊤)
    (s t : @MonoidHom G a.E _ a.grp.toMulOne) (p : ∀ x, a.π (s x) = a.π (t x)) : s = t := by
  letI := a.grp
  choose d hd using fun x => (a.exact (s x * (t x)⁻¹)).1 (by simp [p])
  ext x
  have u : d x = 1 := Abelianization.commutator_subset_ker (.mk' d fun x y => a.ι_inj (by
    rw [map_mul, hd x, mul_assoc, ← a.central, hd y, hd, map_mul, map_mul]; group)) (h.ge (Subgroup.mem_top x))
  rw [← mul_inv_eq_one, ← hd, u, map_one]

lemma bij (h : IsMu2SC (commutator G)) : Function.Bijective (pullExtQ (Abelianization.of : G →* Abelianization G)) := by
  let q : G →* Abelianization G := Abelianization.of
  let C := commutator G
  have qs : Function.Surjective q := QuotientGroup.mk_surjective
  have k (x : G) : q x = 1 ↔ x ∈ C := QuotientGroup.eq_one_iff x
  constructor
  · rintro ⟨a⟩ ⟨b⟩ H
    obtain ⟨f,i,p⟩ : ExtEquiv (pullExt q a) (pullExt q b) := Quotient.exact H
    letI := a.grp
    letI := b.grp
    letI := (pullExt q a).grp
    letI := (pullExt q b).grp
    let r : (pullExt q a).E →* a.E := ⟨⟨fun x => x.1.1,rfl⟩,fun _ _ => rfl⟩
    let v : (pullExt q a).E →* b.E := (MonoidHom.fst _ _).comp ((Subgroup.subtype _).comp f.toMonoidHom)
    have pv (x) : b.π (v x) = a.π (r x) := (f x).2.trans ((congrArg q (p x)).trans x.2.symm)
    let s : C →* (pullExt q a).E := (MonoidHom.prod 1 C.subtype).codRestrict _ fun x => (map_one a.π).trans ((k _).2 x.2).symm
    have u : v.comp s = 1 := uniq b h.1 _ _ fun x => (pv (s x)).trans ((map_one a.π).trans (map_one b.π).symm)
    have rs : Function.Surjective r := fun x => let ⟨g,hg⟩ := qs (a.π x); ⟨⟨(x,g),hg.symm⟩,rfl⟩
    let m := r.liftOfSurjective rs ⟨v, fun x hx => (Subtype.ext (Prod.ext hx.symm rfl) : s ⟨x.1.2,(k _).1 (x.2.symm.trans ((congrArg a.π hx).trans (map_one _)))⟩ = x) ▸ DFunLike.congr_fun u _⟩
    have mv (x) : m (r x) = v x := r.liftOfRightInverse_comp_apply _ _ _ x
    exact Quotient.sound (eqv a b m (fun z => (mv ((pullExt q a).ι z)).trans (congrArg (fun x : (pullExt q b).E => x.1.1) (i z))) fun x => by obtain ⟨y,rfl⟩ := rs x; rw [mv, pv])
  · rintro ⟨a⟩
    letI := a.grp
    obtain ⟨t,pt⟩ := h.2 (pullExt C.subtype a)
    letI := (pullExt C.subtype a).grp
    let s : C →* a.E := (MonoidHom.fst _ _).comp ((Subgroup.subtype _).comp t)
    have ps (x : C) : a.π (s x) = x.val := (t x).2.trans (congrArg Subtype.val (pt x))
    let N := s.range
    have hn : N.Normal := ⟨by
      rintro _ ⟨x,rfl⟩ g
      exact ⟨_, DFunLike.congr_fun (uniq a h.1 (s.comp (MulAut.conjNormal (a.π g)).toMonoidHom) ((MulAut.conj g).toMonoidHom.comp s) fun y => by simp [ps]) x⟩⟩
    let r := QuotientGroup.mk' N
    let b := QuotientGroup.lift N (q.comp a.π) (by rintro _ ⟨x,rfl⟩; simp [ps, k])
    have pb (x) : b (r x) = q (a.π x) := rfl
    let e : CentExt2 (Abelianization G) :=
      { E := a.E ⧸ N
        grp := inferInstance
        ι := r.comp a.ι
        π := b
        ι_inj := (injective_iff_map_eq_one _).2 fun x he => by
          obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff (a.ι x)).1 he
          rw [show z = 1 from Subtype.ext (by rw [← ps, hz, (a.exact _).2 ⟨x,rfl⟩]; rfl), map_one] at hz
          exact (map_eq_one_iff _ a.ι_inj).1 hz.symm
        π_surj := .of_comp (g := r) (qs.comp a.π_surj)
        exact := by
          rintro ⟨y⟩
          exact ⟨fun hy => let ⟨w,hw⟩ := (a.exact (y * s ⟨_,(k (a.π y)).1 hy⟩⁻¹)).1 (by simp [ps]); ⟨w,(congrArg r hw).trans (QuotientGroup.mk_mul_of_mem y ⟨_,rfl⟩)⟩,
            fun ⟨w,hw⟩ => hw ▸ (congrArg q ((a.exact _).2 ⟨w,rfl⟩)).trans (map_one q)⟩
        central := by rintro z ⟨y⟩; exact congrArg r (a.central z y) }
    refine ⟨Quotient.mk _ e, (Quotient.sound ?_).symm⟩
    letI := (pullExt q e).grp
    exact eqv a _ ((r.prod a.π).codRestrict _ pb) (fun z => Subtype.ext (Prod.ext rfl ((a.exact _).2 ⟨z,rfl⟩))) fun _ => rfl

lemma tH {M : Type} [Group M] (h : ∀ x : M, ∃ y, y * y = x) (f : M →* mu2) (x : M) : f x = 1 := by
  obtain ⟨y,rfl⟩ := h x
  rw [map_mul]
  exact (show ∀ z : mu2, z*z = 1 by decide) _
lemma neq (a : CentExt2 G) (h : ∀ f : @MonoidHom a.E mu2 a.grp.toMulOne _, ∀ x, f x = 1) :
    ¬ ExtEquiv a (splitExt G) := by
  rintro ⟨f,i,-⟩
  letI := a.grp
  letI := (splitExt G).grp
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) ((congrArg Prod.fst (i _)).symm.trans (h ((MonoidHom.fst _ _).comp f.toMonoidHom) _))
end OMA_H_C
open OMA_H_C OMA.S_mo_386486 in
theorem OMA.solution : type_of% @OMA.S_mo_386486.main := by
  letI := sqExtC.grp
  letI := sqExtU.grp
  have sC := fun x => (sqExtC.π_surj x).imp fun y => (pow_two y).symm.trans
  have c := neq sqExtC (tH sC)
  have u := neq sqExtU (tH fun x => (sqExtU.π_surj x).imp fun y => (pow_two y).symm.trans)
  exact ⟨fun _ _ _ _ f _ _ h => Quotient.exact (congrArg (pullExtQ f) (Quotient.sound h)), fun _ _ => bij, fun _ _ n hn => have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩; ⟨Matrix.GeneralLinearGroup.det_surjective, fun _ => Iff.rfl⟩, ⟨c, c ∘ Quotient.exact⟩, ⟨u, u ∘ Quotient.exact⟩, tH sC⟩

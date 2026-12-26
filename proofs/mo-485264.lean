import OMAStatements.S_mo_485264
import Mathlib.Logic.Equiv.Defs

open OMA.S_mo_485264

namespace OMA.Mo485264Aux

noncomputable section

section
variable {H G : GroupData} {φ : GroupHomData H G}
  {E : PrincipalBundle H} {D P : PrincipalBundle G}
  (j : EquivMap φ E.toRightGSet D.toRightGSet)

theorem pb_ext {x y : PullbackCarrier j} (hb : x.base = y.base)
    (ht : x.total = y.total) : x = y := by
  cases x
  cases y
  cases hb
  cases ht
  rfl

theorem compat (x : InducedCarrier φ E.toRightGSet) :
    baseMap j (inducedToBase φ E.toRightGSet x) = proj D.toRightGSet (inducedToTotal j x) := by
  induction x using Quot.ind with
  | _ p => exact Quot.sound ⟨p.2, rfl⟩

theorem ind_ext {x y : InducedCarrier φ E.toRightGSet}
    (hb : inducedToBase φ E.toRightGSet x = inducedToBase φ E.toRightGSet y)
    (ht : inducedToTotal j x = inducedToTotal j y) : x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      change proj E.toRightGSet p.1 = proj E.toRightGSet q.1 at hb
      change D.act (j.toFun p.1) p.2 = D.act (j.toFun q.1) q.2 at ht
      apply Quot.sound
      refine ⟨E.trans p.1 q.1 hb, E.act_trans _ _ hb, ?_⟩
      apply D.act_free (j.toFun p.1)
      exact ht.trans (by rw [← D.act_mul, ← j.map_act, E.act_trans])

def pack : InducedCarrier φ E.toRightGSet ≃ PullbackCarrier j :=
  Equiv.ofBijective
    (fun x => ⟨inducedToBase φ E.toRightGSet x, inducedToTotal j x, compat j x⟩)
    (by
      constructor
      · intro x y h
        exact ind_ext j (congrArg PullbackCarrier.base h) (congrArg PullbackCarrier.total h)
      · intro y
        obtain ⟨e, he⟩ : ∃ e, proj E.toRightGSet e = y.base := Quot.exists_rep y.base
        have h : proj D.toRightGSet (j.toFun e) = proj D.toRightGSet y.total :=
          (congrArg (baseMap j) he).trans y.compat
        exact ⟨Quot.mk (BalancedRel φ E.toRightGSet) (e, D.trans _ _ h),
          pb_ext j he (D.act_trans _ _ h)⟩)

theorem pack_act (x : InducedCarrier φ E.toRightGSet) (g : G.Carrier) :
    pack j (inducedAct φ E.toRightGSet x g) =
      (PullbackRightGSet j).act (pack j x) g := by
  induction x using Quot.ind with
  | _ p => exact pb_ext j rfl (D.act_mul (j.toFun p.1) p.2 g).symm

def unpackMap : EquivMap (idHom G) (PullbackRightGSet j) (InducedRightGSet φ E.toRightGSet) where
  toFun := (pack j).symm
  map_act := by
    intro y g
    apply (pack j).injective
    exact ((pack j).apply_symm_apply _).trans
      ((congrArg (fun z => (PullbackRightGSet j).act z g)
        ((pack j).apply_symm_apply y).symm).trans (pack_act j _ g).symm)

include j in
theorem free (x : InducedCarrier φ E.toRightGSet) (a b : G.Carrier)
    (h : inducedAct φ E.toRightGSet x a = inducedAct φ E.toRightGSet x b) : a = b := by
  have he := (pack_act j x a).symm.trans ((congrArg (pack j) h).trans (pack_act j x b))
  exact D.act_free (pack j x).total a b (congrArg PullbackCarrier.total he)

def descend (f : EquivMap (idHom G) P.toRightGSet (InducedRightGSet φ E.toRightGSet)) :
    BaseSpace P.toRightGSet → BaseSpace E.toRightGSet :=
  Quot.lift (fun p => inducedToBase φ E.toRightGSet (f.toFun p)) (by
    rintro a _ ⟨g, rfl⟩
    rw [f.map_act]
    generalize f.toFun a = x
    induction x using Quot.ind with
    | _ q => rfl)

variable (f : EquivMap (idHom G) P.toRightGSet D.toRightGSet)
  (τ : BaseSpace P.toRightGSet → BaseSpace E.toRightGSet)
  (h : ∀ m, baseMap j (τ m) = baseMap f m)

def liftMap : EquivMap (idHom G) P.toRightGSet (InducedRightGSet φ E.toRightGSet) where
  toFun := fun p => (pack j).symm ⟨τ (proj P.toRightGSet p), f.toFun p, h _⟩
  map_act := by
    intro p g
    let y : PullbackCarrier j := ⟨τ (proj P.toRightGSet p), f.toFun p, h _⟩
    have e : proj P.toRightGSet p = proj P.toRightGSet (P.act p g) := Quot.sound ⟨g, rfl⟩
    exact (congrArg (pack j).symm (pb_ext j (congrArg τ e.symm) (f.map_act p g) :
      (⟨τ (proj P.toRightGSet (P.act p g)), f.toFun (P.act p g), h _⟩ : PullbackCarrier j) =
        (PullbackRightGSet j).act y g)).trans ((unpackMap j).map_act y g)

theorem lift_base (p : P.Carrier) :
    inducedToBase φ E.toRightGSet ((liftMap j f τ h).toFun p) = τ (proj P.toRightGSet p) :=
  congrArg PullbackCarrier.base ((pack j).apply_symm_apply
    ⟨τ (proj P.toRightGSet p), f.toFun p, h _⟩)

theorem lift_total (p : P.Carrier) :
    inducedToTotal j ((liftMap j f τ h).toFun p) = f.toFun p :=
  congrArg PullbackCarrier.total ((pack j).apply_symm_apply
    ⟨τ (proj P.toRightGSet p), f.toFun p, h _⟩)

end

theorem map_ext {G H : GroupData} {φ : GroupHomData G H}
    {X : RightGSet G} {Y : RightGSet H} {f g : EquivMap φ X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

variable {G₂ G₁ G : GroupData} {ψ : GroupHomData G₂ G₁} {φ : GroupHomData G₁ G}
  {E₂ : PrincipalBundle G₂} {E₁ : PrincipalBundle G₁} {E P : PrincipalBundle G}
  {j₂ : EquivMap ψ E₂.toRightGSet E₁.toRightGSet}
  {j₁ : EquivMap φ E₁.toRightGSet E.toRightGSet}
  {f : EquivMap (idHom G) P.toRightGSet E.toRightGSet}

def composite (a : EquivMap ψ E₂.toRightGSet E₁.toRightGSet)
    (b : EquivMap φ E₁.toRightGSet E.toRightGSet) :
    EquivMap (compHom ψ φ) E₂.toRightGSet E.toRightGSet where
  toFun x := b.toFun (a.toFun x)
  map_act x g := (congrArg b.toFun (a.map_act x g)).trans (b.map_act _ _)

theorem transition_base (a : EquivMap ψ E₂.toRightGSet E₁.toRightGSet)
    (x : InducedCarrier (compHom ψ φ) E₂.toRightGSet) :
    inducedToBase φ E₁.toRightGSet (inducedTransition a x) =
      baseMap a (inducedToBase (compHom ψ φ) E₂.toRightGSet x) := by
  induction x using Quot.ind with
  | _ p => rfl

theorem transition_total (a : EquivMap ψ E₂.toRightGSet E₁.toRightGSet)
    (b : EquivMap φ E₁.toRightGSet E.toRightGSet)
    (x : InducedCarrier (compHom ψ φ) E₂.toRightGSet) :
    inducedToTotal b (inducedTransition a x) = inducedToTotal (composite a b) x := by
  induction x using Quot.ind with
  | _ p => rfl

theorem base_ext {A B : BaseLiftTriangle j₂ j₁ f}
    (h₁ : ∀ m, A.tau1 m = B.tau1 m) (h₂ : ∀ m, A.tau2 m = B.tau2 m) : A = B := by
  cases A
  cases B
  cases funext h₁
  cases funext h₂
  rfl

theorem frame_ext {A B : FrameLiftTriangle j₂ j₁ f}
    (h₁ : A.f1 = B.f1) (h₂ : A.f2 = B.f2) : A = B := by
  cases A
  cases B
  cases h₁
  cases h₂
  rfl

def down (F : FrameLiftTriangle j₂ j₁ f) : BaseLiftTriangle j₂ j₁ f where
  tau1 := descend F.f1
  tau2 := descend F.f2
  comm1 := by
    intro m
    induction m using Quot.ind with
    | _ p => exact (compat j₁ (F.f1.toFun p)).trans (congrArg (proj E.toRightGSet) (F.comm1 p))
  comm2 := by
    intro m
    induction m using Quot.ind with
    | _ p =>
      exact (transition_base (φ := φ) j₂ (F.f2.toFun p)).symm.trans
        (congrArg (inducedToBase φ E₁.toRightGSet) (F.comm2 p))

theorem through (B : BaseLiftTriangle j₂ j₁ f) (m : BaseSpace P.toRightGSet) :
    baseMap (composite j₂ j₁) (B.tau2 m) = baseMap f m := by
  have hc (z : BaseSpace E₂.toRightGSet) :
      baseMap (composite j₂ j₁) z = baseMap j₁ (baseMap j₂ z) := by
    induction z using Quot.ind with
    | _ x => rfl
  exact (hc _).trans ((congrArg (baseMap j₁) (B.comm2 m)).trans (B.comm1 m))

def up (B : BaseLiftTriangle j₂ j₁ f) : FrameLiftTriangle j₂ j₁ f where
  f1 := liftMap j₁ f B.tau1 B.comm1
  f2 := liftMap (composite j₂ j₁) f B.tau2 (through B)
  comm1 := lift_total j₁ f B.tau1 B.comm1
  comm2 := by
    intro p
    let x := (liftMap (composite j₂ j₁) f B.tau2 (through B)).toFun p
    apply ind_ext j₁
    · exact (transition_base (φ := φ) j₂ x).trans
        ((congrArg (baseMap j₂) (lift_base (composite j₂ j₁) f B.tau2 (through B) p)).trans
          ((B.comm2 _).trans (lift_base j₁ f B.tau1 B.comm1 p).symm))
    · exact (transition_total j₂ j₁ x).trans
        ((lift_total (composite j₂ j₁) f B.tau2 (through B) p).trans
          (lift_total j₁ f B.tau1 B.comm1 p).symm)

theorem down_up (B : BaseLiftTriangle j₂ j₁ f) : down (up B) = B := by
  apply base_ext
  · intro m
    induction m using Quot.ind with
    | _ p => exact lift_base j₁ f B.tau1 B.comm1 p
  · intro m
    induction m using Quot.ind with
    | _ p => exact lift_base (composite j₂ j₁) f B.tau2 (through B) p

theorem up_down (F : FrameLiftTriangle j₂ j₁ f) : up (down F) = F := by
  let B := down F
  apply frame_ext
  · apply map_ext
    intro p
    exact ind_ext j₁ (lift_base j₁ f B.tau1 B.comm1 p)
      ((up B).comm1 p |>.trans (F.comm1 p).symm)
  · apply map_ext
    intro p
    have ht : inducedToTotal (composite j₂ j₁) (F.f2.toFun p) = f.toFun p :=
      (transition_total j₂ j₁ (F.f2.toFun p)).symm.trans
        ((congrArg (inducedToTotal j₁) (F.comm2 p)).trans (F.comm1 p))
    exact ind_ext (composite j₂ j₁) (lift_base (composite j₂ j₁) f B.tau2 (through B) p)
      ((lift_total (composite j₂ j₁) f B.tau2 (through B) p).trans ht.symm)

variable {I : IntervalData}
  {H : I.Carrier → EquivMap (idHom G) P.toRightGSet E.toRightGSet}
  {F₀ : FrameLiftTriangle j₂ j₁ (H I.i0)} {F₁ : FrameLiftTriangle j₂ j₁ (H I.i1)}
  {B₀ : BaseLiftTriangle j₂ j₁ (H I.i0)} {B₁ : BaseLiftTriangle j₂ j₁ (H I.i1)}

def fslice (A : FrameHomotopyTriangle I j₂ j₁ H F₀ F₁) (t : I.Carrier) :
    FrameLiftTriangle j₂ j₁ (H t) :=
  ⟨A.L1 t, A.L2 t, A.comm1 t, A.comm2 t⟩

def bslice (A : BaseHomotopyTriangle I j₂ j₁ H B₀ B₁) (t : I.Carrier) :
    BaseLiftTriangle j₂ j₁ (H t) :=
  ⟨fun m => A.H1 m t, fun m => A.H2 m t, fun m => A.comm1 m t, fun m => A.comm2 m t⟩

def downH (A : FrameHomotopyTriangle I j₂ j₁ H F₀ F₁) :
    BaseHomotopyTriangle I j₂ j₁ H (down F₀) (down F₁) where
  H1 m t := (down (fslice A t)).tau1 m
  H2 m t := (down (fslice A t)).tau2 m
  comm1 m t := (down (fslice A t)).comm1 m
  comm2 m t := (down (fslice A t)).comm2 m
  end1_i0 m := congrFun (congrArg descend A.end1_i0) m
  end1_i1 m := congrFun (congrArg descend A.end1_i1) m
  end2_i0 m := congrFun (congrArg descend A.end2_i0) m
  end2_i1 m := congrFun (congrArg descend A.end2_i1) m

def upH (A : BaseHomotopyTriangle I j₂ j₁ H (down F₀) (down F₁)) :
    FrameHomotopyTriangle I j₂ j₁ H F₀ F₁ := by
  have e₀ : bslice A I.i0 = down F₀ := base_ext A.end1_i0 A.end2_i0
  have e₁ : bslice A I.i1 = down F₁ := base_ext A.end1_i1 A.end2_i1
  have h₀ := (congrArg up e₀).trans (up_down F₀)
  have h₁ := (congrArg up e₁).trans (up_down F₁)
  exact ⟨fun t => (up (bslice A t)).f1, fun t => (up (bslice A t)).f2,
    fun t => (up (bslice A t)).comm1, fun t => (up (bslice A t)).comm2,
    congrArg FrameLiftTriangle.f1 h₀, congrArg FrameLiftTriangle.f1 h₁,
    congrArg FrameLiftTriangle.f2 h₀, congrArg FrameLiftTriangle.f2 h₁⟩

theorem fslice_ext {A C : FrameHomotopyTriangle I j₂ j₁ H F₀ F₁}
    (h : ∀ t, fslice A t = fslice C t) : A = C := by
  have e₁ : A.L1 = C.L1 := funext fun t => congrArg FrameLiftTriangle.f1 (h t)
  have e₂ : A.L2 = C.L2 := funext fun t => congrArg FrameLiftTriangle.f2 (h t)
  cases A
  cases C
  cases e₁
  cases e₂
  rfl

theorem bslice_ext {A C : BaseHomotopyTriangle I j₂ j₁ H B₀ B₁}
    (h : ∀ t, bslice A t = bslice C t) : A = C := by
  have e₁ : A.H1 = C.H1 :=
    funext fun m => funext fun t => congrFun (congrArg BaseLiftTriangle.tau1 (h t)) m
  have e₂ : A.H2 = C.H2 :=
    funext fun m => funext fun t => congrFun (congrArg BaseLiftTriangle.tau2 (h t)) m
  cases A
  cases C
  cases e₁
  cases e₂
  rfl

theorem matches_down {B : BaseLiftTriangle j₂ j₁ f} {F : FrameLiftTriangle j₂ j₁ f}
    (h₁ : ∀ p, B.tau1 (proj P.toRightGSet p) = inducedToBase φ E₁.toRightGSet (F.f1.toFun p))
    (h₂ : ∀ p, B.tau2 (proj P.toRightGSet p) =
      inducedToBase (compHom ψ φ) E₂.toRightGSet (F.f2.toFun p)) : B = down F := by
  apply base_ext
  · intro m
    induction m using Quot.ind with
    | _ p => exact h₁ p
  · intro m
    induction m using Quot.ind with
    | _ p => exact h₂ p
end

def two : GroupData where
  Carrier := Bool
  mul := xor
  one := false
  inv := id
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  inv_mul := by intro a; cases a <;> rfl
  mul_inv := by intro a; cases a <;> rfl

def regular : PrincipalBundle two where
  Carrier := Bool
  act := xor
  act_one := two.mul_one
  act_mul := two.mul_assoc
  act_free := by
    intro x g h e
    cases x <;> cases g <;> cases h <;> first | rfl | cases e
  trans x y _ := xor x y
  act_trans := by intro x y _; cases x <;> cases y <;> rfl

def trivialGroup : GroupData where
  Carrier := Unit
  mul := fun _ _ => ()
  one := ()
  inv := id
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul := fun _ => rfl
  mul_inv := fun _ => rfl

def bits : RightGSet trivialGroup where
  Carrier := Bool
  act x _ := x
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

def readBit : BaseSpace bits → Bool :=
  Quot.lift (fun b => b) (by
    rintro a b ⟨_, h⟩
    exact h)

def discrete : PrincipalBundle trivialGroup where
  toRightGSet := bits
  act_free := fun _ _ _ _ => rfl
  trans := fun _ _ _ => ()
  act_trans := fun _ _ h => congrArg readBit h

def inclusion : GroupHomData trivialGroup two :=
  ⟨fun _ => false, fun _ _ => rfl, rfl⟩

def zeroMap : EquivMap inclusion discrete.toRightGSet regular.toRightGSet :=
  ⟨fun _ => false, fun _ _ => rfl⟩

def identityMap : EquivMap (idHom two) regular.toRightGSet regular.toRightGSet :=
  ⟨id, fun _ _ => rfl⟩

def raw (p : regular.Carrier) : InducedCarrier inclusion discrete.toRightGSet :=
  Quot.mk (BalancedRel inclusion discrete.toRightGSet) (p, p)

end OMA.Mo485264Aux

open OMA.Mo485264Aux

theorem OMA.solution : type_of% @OMA.S_mo_485264.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H G φ E D j
    exact ⟨free j, ⟨pack j, pack_act j⟩, unpackMap j, (pack j).symm_apply_apply,
      (pack j).apply_symm_apply, fun _ => rfl, fun _ => rfl⟩
  · intro G₂ G₁ G ψ φ E₂ E₁ E P j₂ j₁ f
    exact ⟨down, up, up_down, down_up, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro G₂ G₁ G ψ φ E₂ E₁ E P I j₂ j₁ H F₀ F₁ B₀ B₁ h₀ k₀ h₁ k₁
    have e₀ := matches_down (B := B₀) (F := F₀) h₀ k₀
    have e₁ := matches_down (B := B₁) (F := F₁) h₁ k₁
    subst B₀
    subst B₁
    refine ⟨downH, upH, ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · intro A
      exact fslice_ext fun t => up_down (fslice A t)
    · intro A
      exact bslice_ext fun t => down_up (bslice A t)
  · refine ⟨trivialGroup, two, inclusion, discrete, regular, regular, zeroMap,
      identityMap, raw, ⟨true, by intro h; cases h⟩, ?_, ?_⟩
    · intro p
      cases p <;> rfl
    · rintro ⟨τ, h⟩
      have e : proj regular.toRightGSet false = proj regular.toRightGSet true :=
        Quot.sound ⟨true, rfl⟩
      have bad : false = true :=
        congrArg readBit ((h false).symm.trans ((congrArg τ e).trans (h true)))
      cases bad

import OMAStatements.S_mo_401180
import Mathlib

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_401180

namespace OMA.P_mo_401180

abbrev group (G : GroupObj) : Group G.Carrier :=
  letI : Mul G.Carrier := ⟨G.mul⟩
  letI : One G.Carrier := ⟨G.one⟩
  letI : Inv G.Carrier := ⟨G.inv⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

def signed {α β : Type} [Inv β] (f : α → β) : SignedGen α → β
  | .pos a => f a
  | .neg a => (f a)⁻¹

abbrev eval {α β : Type} [Group β] (f : α → β) (w : List (SignedGen α)) :=
  (w.map (signed f)).prod

theorem evalAppend {α β : Type} [Group β] (f : α → β) (u v : List (SignedGen α)) :
    eval f (u ++ v) = eval f u * eval f v := by
  unfold eval
  rw [List.map_append, List.prod_append]

theorem evalContext {α β : Type} [Group β] (f : α → β) (u p q v : List (SignedGen α))
    (h : eval f p = eval f q) : eval f (u ++ p ++ v) = eval f (u ++ q ++ v) := by
  rw [evalAppend f (u ++ p) v, evalAppend f (u ++ q) v, evalAppend f u p, evalAppend f u q, h]

theorem evalErase {α β : Type} [Group β] (f : α → β) (u p v : List (SignedGen α))
    (h : eval f p = eval f []) : eval f (u ++ p ++ v) = eval f (u ++ v) :=
  (evalContext f u p [] v h).trans
    (congrArg (fun w => eval f (w ++ v)) (List.append_nil u))

theorem evalSingle {α β : Type} [Group β] (f : α → β) (a : α) :
    eval f [.pos a] = f a := by simp [eval, signed]

theorem evalPair {α β : Type} [Group β] (f : α → β) (a b : α) :
    eval f [.pos a,.pos b] = f a * f b := by simp [eval, signed]

theorem evalPN {α β : Type} [Group β] (f : α → β) (a : α) :
    eval f [.pos a,.neg a] = eval f [] := by simp [eval, signed]

theorem evalNP {α β : Type} [Group β] (f : α → β) (a : α) :
    eval f [.neg a,.pos a] = eval f [] := by simp [eval, signed]

section
variable {α : Type} {R : List (SignedGen α) → List (SignedGen α) → Prop}
  {pn : ∀ u v a, R (u ++ [.pos a, .neg a] ++ v) (u ++ v)}
  {np : ∀ u v a, R (u ++ [.neg a, .pos a] ++ v) (u ++ v)}
  {app : ∀ {w₁ w₂} (u v), R w₁ w₂ → R (u ++ w₁ ++ v) (u ++ w₂ ++ v)}

abbrev gen (R : List (SignedGen α) → List (SignedGen α) → Prop) (a : α) :=
  Quot.mk R [.pos a]

def extend (H : GroupObj) (f : α → H.Carrier) (h : letI := group H;
    ∀ u v, R u v → eval f u = eval f v) : GroupHom (wordGroup R pn np app) H := by
  letI := group H
  refine ⟨Quot.lift (eval f) h, rfl, ?_⟩
  intro x y
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  exact evalAppend f u v

theorem agree (H : GroupObj) (g h : GroupHom (wordGroup R pn np app) H)
    (e : ∀ a, g.toFun (gen R a) = h.toFun (gen R a)) :
    ∀ x, g.toFun x = h.toFun x := by
  letI : Group (Quot R) := group (wordGroup R pn np app)
  letI := group H
  let g₁ : Quot R →* H.Carrier := { toFun := g.toFun, map_one' := g.map_one, map_mul' := g.map_mul }
  let h₁ : Quot R →* H.Carrier := { toFun := h.toFun, map_one' := h.map_one, map_mul' := h.map_mul }
  intro x
  induction x using Quot.ind with | _ w =>
  change g₁ (Quot.mk R w) = h₁ (Quot.mk R w)
  induction w with
  | nil => exact g.map_one.trans h.map_one.symm
  | cons s w ih =>
    change g₁ (Quot.mk R [s] * Quot.mk R w) = h₁ (Quot.mk R [s] * Quot.mk R w)
    rw [map_mul, map_mul, ih]
    congr 1
    cases s with
    | pos a => exact e a
    | neg a =>
      change g₁ ((gen R a)⁻¹) = h₁ ((gen R a)⁻¹)
      rw [map_inv, map_inv]
      exact congrArg Inv.inv (e a)

theorem commute_word (hc : ∀ a b, letI : Group (Quot R) := group (wordGroup R pn np app);
    Commute (gen R a) (gen R b)) :
    ∀ x y, (wordGroup R pn np app).mul x y = (wordGroup R pn np app).mul y x := by
  letI : Group (Quot R) := group (wordGroup R pn np app)
  have liftC (x : Quot R) (hx : ∀ b, Commute x (gen R b)) (w) :
      Commute x (Quot.mk R w) := by
    induction w with
    | nil => exact Commute.one_right x
    | cons s w ih =>
      change Commute x (Quot.mk R [s] * Quot.mk R w)
      apply Commute.mul_right _ ih
      cases s with
      | pos a => exact hx a
      | neg a => exact (hx a).inv_right
  intro x y
  induction x using Quot.ind with | _ u =>
  induction y using Quot.ind with | _ v =>
  exact liftC _ (fun b => (liftC _ (fun a => hc b a) u).symm) v
end

abbrev C (M : MonoidalCat) := pi0Monoid M
abbrev D (M : MonoidalCat) := pi1Reduced (duskinNerve M)
abbrev S (B : BraidedMonoidalCat) := pi2DoubleReduced (streetNerve B)
abbrev obj (M : MonoidalCat) (a : M.cat.Obj) : (C M).Carrier := Quot.mk _ a

theorem edgeEq (M : MonoidalCat) {a b : M.cat.Obj} (e : M.cat.Hom a b) :
    obj M a = obj M b :=
  Quot.sound (Pi0Rel.edge (X := ordinaryNerve M.cat) ⟨a,b,e⟩)

def unitMap (M : MonoidalCat) (G : GroupObj) (f : M.cat.Obj → G.Carrier)
    (h₁ : f M.unit = G.one)
    (hm : ∀ a b, f (M.tensorObj a b) = G.mul (f a) (f b))
    (he : ∀ {a b}, M.cat.Hom a b → f a = f b) : MonoidHom (C M) G.toMonoidObj where
  toFun := Quot.lift f (fun _ _ h => by cases h with | edge e => exact he e.hom)
  map_one := h₁
  map_mul := by
    intro a b
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact hm a b

def etaD (M : MonoidalCat) : MonoidHom (C M) (D M).toMonoidObj := by
  let X := duskinNerve M
  have h₁ : gen (Pi1Rel X) M.unit = (D M).one := Quot.sound (Pi1Rel.degen [] [] ())
  have ht (σ : Duskin2 M) :
      (D M).mul (gen (Pi1Rel X) σ.X01) (gen (Pi1Rel X) σ.X12) =
        gen (Pi1Rel X) σ.X02 := Quot.sound (Pi1Rel.simplex2 (X := X) [] [] σ)
  refine unitMap M (D M) (gen (Pi1Rel X)) h₁ (fun a b => (ht ⟨a,b,_,M.cat.id _⟩).symm) ?_
  intro a b e
  have h := ht ⟨M.unit,a,b,M.cat.comp (M.luFwd a) e⟩
  change (D M).mul (gen (Pi1Rel X) M.unit) (gen (Pi1Rel X) a) = gen (Pi1Rel X) b at h
  exact ((congrArg (fun t => (D M).mul t (gen (Pi1Rel X) a)) h₁).trans ((D M).one_mul _)).symm.trans h

def etaS (B : BraidedMonoidalCat) : MonoidHom (C B.mon) (S B).toMonoidObj := by
  let M := B.mon
  let X := streetNerve B
  let f := gen (Pi2Rel X)
  have h₁ : f M.unit = (S B).one := Quot.sound (Pi2Rel.degen0 [] [] ())
  have ht (τ : Street3 B) : (S B).mul (f τ.X023) (f τ.X012) =
      (S B).mul (f τ.X013) (f τ.X123) := Quot.sound (Pi2Rel.simplex3 (X := X) [] [] τ)
  refine unitMap M (S B) f h₁ ?_ ?_
  · intro a b
    have h := ht ⟨b,a,M.tensorObj a b,M.unit,M.ruBwd _⟩
    change (S B).mul (f a) (f b) = (S B).mul (f (M.tensorObj a b)) (f M.unit) at h
    exact (h.trans ((congrArg ((S B).mul (f (M.tensorObj a b))) h₁).trans
      ((S B).mul_one (f (M.tensorObj a b))))).symm
  · intro a b e
    have h := ht ⟨M.unit,a,b,M.unit,M.cat.comp (M.ruFwd a) (M.cat.comp e (M.ruBwd b))⟩
    change (S B).mul (f a) (f M.unit) = (S B).mul (f b) (f M.unit) at h
    have hz (c : M.cat.Obj) : (S B).mul (f c) (f M.unit) = f c :=
      (congrArg ((S B).mul (f c)) h₁).trans ((S B).mul_one (f c))
    exact (hz a).symm.trans (h.trans (hz b))

theorem appD (X : SimplicialSet3) : ∀ {w₁ w₂} (u v), Pi1Rel X w₁ w₂ →
      Pi1Rel X (u ++ w₁ ++ v) (u ++ w₂ ++ v) := by
  intro _ _ u v hw
  cases hw with
  | cancel_pos_neg a b e => simpa [List.append_assoc] using Pi1Rel.cancel_pos_neg (X := X) (u ++ a) (b ++ v) e
  | cancel_neg_pos a b e => simpa [List.append_assoc] using Pi1Rel.cancel_neg_pos (X := X) (u ++ a) (b ++ v) e
  | degen a b e => simpa [List.append_assoc] using Pi1Rel.degen (X := X) (u ++ a) (b ++ v) e
  | simplex2 a b σ => simpa [List.append_assoc] using Pi1Rel.simplex2 (X := X) (u ++ a) (b ++ v) σ

theorem appS (X : SimplicialSet3) : ∀ {w₁ w₂} (u v), Pi2Rel X w₁ w₂ →
    Pi2Rel X (u ++ w₁ ++ v) (u ++ w₂ ++ v) := by
  intro _ _ u v h
  cases h with
  | cancel_pos_neg a b e => simpa [List.append_assoc] using Pi2Rel.cancel_pos_neg (X := X) (u ++ a) (b ++ v) e
  | cancel_neg_pos a b e => simpa [List.append_assoc] using Pi2Rel.cancel_neg_pos (X := X) (u ++ a) (b ++ v) e
  | degen0 a b e => simpa [List.append_assoc] using Pi2Rel.degen0 (X := X) (u ++ a) (b ++ v) e
  | degen1 a b e => simpa [List.append_assoc] using Pi2Rel.degen1 (X := X) (u ++ a) (b ++ v) e
  | simplex3 a b τ => simpa [List.append_assoc] using Pi2Rel.simplex3 (X := X) (u ++ a) (b ++ v) τ

set_option maxHeartbeats 800000 in
theorem completionD (M : MonoidalCat) : IsGroupCompletion (C M) (D M) (etaD M) := by
  intro H f
  letI := group H
  let φ := fun a => f.toFun (obj M a)
  have h₁ : φ M.unit = 1 := f.map_one
  have ht (σ : Duskin2 M) : φ σ.X01 * φ σ.X12 = φ σ.X02 :=
    (f.map_mul (obj M σ.X01) (obj M σ.X12)).symm.trans
      (congrArg f.toFun (edgeEq M σ.cell))
  let g : GroupHom (D M) H := extend (app := appD (duskinNerve M)) H φ (by
    intro _ _ h
    cases h with
    | cancel_pos_neg u v a => exact evalErase φ u _ v (evalPN φ a)
    | cancel_neg_pos u v a => exact evalErase φ u _ v (evalNP φ a)
    | degen u v a => exact evalErase φ u _ v ((evalSingle φ _).trans h₁)
    | simplex2 u v σ =>
      exact evalContext φ u [.pos σ.X01, .pos σ.X12] [.pos σ.X02] v
        ((evalPair φ σ.X01 σ.X12).trans ((ht σ).trans (evalSingle φ σ.X02).symm)))
  have hg (a : (C M).Carrier) : g.toFun ((etaD M).toFun a) = f.toFun a := by
    induction a using Quot.ind with | _ a =>
    change φ a * 1 = φ a
    exact mul_one _
  exact ⟨g,hg,fun g' hg' => agree (app := appD (duskinNerve M)) H g' g (fun a => (hg' (obj M a)).trans (hg (obj M a)).symm)⟩

set_option maxHeartbeats 800000 in
theorem completionS (B : BraidedMonoidalCat) : IsGroupCompletion (C B.mon) (S B) (etaS B) := by
  intro H f
  letI := group H
  let M := B.mon
  let φ := fun a => f.toFun (obj M a)
  have h₁ : φ M.unit = 1 := f.map_one
  have ht (τ : Street3 B) : φ τ.X023 * φ τ.X012 = φ τ.X013 * φ τ.X123 :=
    (f.map_mul (obj M τ.X023) (obj M τ.X012)).symm.trans
      ((congrArg f.toFun (edgeEq M τ.cell)).trans (f.map_mul (obj M τ.X013) (obj M τ.X123)))
  let g : GroupHom (S B) H := extend (app := appS (streetNerve B)) H φ (by
    intro _ _ h
    cases h with
    | cancel_pos_neg u v a => exact evalErase φ u _ v (evalPN φ a)
    | cancel_neg_pos u v a => exact evalErase φ u _ v (evalNP φ a)
    | degen0 u v a => exact evalErase φ u _ v ((evalSingle φ _).trans h₁)
    | degen1 u v a => exact evalErase φ u _ v ((evalSingle φ _).trans h₁)
    | simplex3 u v τ =>
      exact evalContext φ u [.pos τ.X023, .pos τ.X012] [.pos τ.X013, .pos τ.X123] v
        ((evalPair φ τ.X023 τ.X012).trans ((ht τ).trans (evalPair φ τ.X013 τ.X123).symm)))
  have hg (a : (C M).Carrier) : g.toFun ((etaS B).toFun a) = f.toFun a := by
    induction a using Quot.ind with | _ a =>
    change φ a * 1 = φ a
    exact mul_one _
  exact ⟨g,hg,fun g' hg' => agree (app := appS (streetNerve B)) H g' g (fun a => (hg' (obj M a)).trans (hg (obj M a)).symm)⟩

theorem iso {M : MonoidObj} {G H : GroupObj} {e : MonoidHom M G.toMonoidObj}
    {f : MonoidHom M H.toMonoidObj} (he : IsGroupCompletion M G e)
    (hf : IsGroupCompletion M H f) : Nonempty (GroupIso G H) := by
  obtain ⟨u,hu,ue⟩ := he H f
  obtain ⟨v,hv,ve⟩ := hf G e
  obtain ⟨_,ha,au⟩ := he G e
  obtain ⟨_,hb,bu⟩ := hf H f
  let i (K : GroupObj) : GroupHom K K := ⟨id,rfl,fun _ _ => rfl⟩
  let c {K L P : GroupObj} (g : GroupHom L P) (h : GroupHom K L) : GroupHom K P :=
    ⟨g.toFun ∘ h.toFun, by simp [Function.comp_def,h.map_one,g.map_one], fun x y => by simp [Function.comp_def,h.map_mul,g.map_mul]⟩
  refine ⟨⟨u,v,?_,?_⟩⟩
  · intro x
    exact (au (c v u) (fun a => (congrArg v.toFun (hu a)).trans (hv a)) x).trans
      (au (i G) (fun _ => rfl) x).symm
  · intro x
    exact (bu (c u v) (fun a => (congrArg u.toFun (hv a)).trans (hu a)) x).trans
      (bu (i H) (fun _ => rfl) x).symm

theorem identityCompletion (G : GroupObj) :
    IsGroupCompletion G.toMonoidObj G ⟨id,rfl,fun _ _ => rfl⟩ :=
  fun _ f => ⟨⟨f.toFun,f.map_one,f.map_mul⟩,fun _ => rfl,fun _ e => e⟩

theorem bij {M : MonoidObj} {G : GroupObj} {e : MonoidHom M G.toMonoidObj}
    (he : IsGroupCompletion M G e) : IsBijective e.toFun ↔ IsGrouplike M := by
  constructor
  · intro ⟨hi,hs⟩ x
    obtain ⟨y,hy⟩ := hs (G.inv (e.toFun x))
    exact ⟨y, hi _ _ (by rw [e.map_mul,hy,G.mul_right_inv,e.map_one]),
      hi _ _ (by rw [e.map_mul,hy,G.mul_left_inv,e.map_one])⟩
  · intro h
    classical
    let K : GroupObj := ⟨M,fun a => Classical.choose (h a),
      fun a => (Classical.choose_spec (h a)).2,fun a => (Classical.choose_spec (h a)).1⟩
    obtain ⟨u,hu,_⟩ := he K ⟨id,rfl,fun _ _ => rfl⟩
    obtain ⟨v,hv,vu⟩ := he G e
    refine ⟨fun x y hxy => (hu x).symm.trans ((congrArg u.toFun hxy).trans (hu y)), ?_⟩
    intro x
    let w : GroupHom G G := ⟨e.toFun ∘ u.toFun,
      by exact (congrArg e.toFun u.map_one).trans e.map_one,
      fun a b => (congrArg e.toFun (u.map_mul a b)).trans (e.map_mul _ _)⟩
    exact ⟨u.toFun x, (vu w (fun a => congrArg e.toFun (hu a)) x).trans
      (vu ⟨id,rfl,fun _ _ => rfl⟩ (fun _ => rfl) x).symm⟩

theorem connected (X : SimplicialSet3) (h : ∀ x y : X.S0, x = y) : ∀ x y : pi0 X, x = y := by
  intro x y
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  exact congrArg (Quot.mk _) (h x y)

theorem pi1Street (B : BraidedMonoidalCat) :
    ∀ x y : (pi1Reduced (streetNerve B)).Carrier, x = y := by
  let X := streetNerve B
  let G := pi1Reduced X
  let i : GroupHom G G := ⟨id,rfl,fun _ _ => rfl⟩
  let z : GroupHom G G := ⟨fun _ => G.one,rfl,fun _ _ => (G.one_mul G.one).symm⟩
  have h : ∀ a, i.toFun (gen (Pi1Rel X) a) = z.toFun (gen (Pi1Rel X) a) := by
    intro ()
    exact Quot.sound (Pi1Rel.degen (X := X) [] [] ())
  have e : ∀ x : G.Carrier, x = G.one := agree (app := appD X) G i z h
  exact fun x y => (e x).trans (e y).symm

theorem braidComm (B : BraidedMonoidalCat) (a b : (C B.mon).Carrier) :
    (C B.mon).mul a b = (C B.mon).mul b a := by
  induction a using Quot.ind with | _ a =>
  induction b using Quot.ind with | _ b =>
  exact edgeEq B.mon (B.braidFwd a b)

def discreteIso (M : MonoidObj) (h : ∀ a b, M.mul a b = M.mul b a) :
    MonoidIso (C (discreteBraidedCat M h).mon) M := by
  let K := (discreteBraidedCat M h).mon
  refine ⟨⟨Quot.lift id ?_,rfl,?_⟩,⟨obj K,rfl,fun _ _ => rfl⟩,?_,fun _ => rfl⟩
  · intro _ _ h
    cases h with | edge e => exact e.hom.down
  · intro a b
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b => rfl
  · intro a
    induction a using Quot.ind with | _ a => rfl

def compMon {M N P : MonoidObj} (g : MonoidHom N P) (f : MonoidHom M N) : MonoidHom M P :=
  ⟨g.toFun ∘ f.toFun, by simp [Function.comp_def,f.map_one,g.map_one],
    fun a b => by simp [Function.comp_def,f.map_mul,g.map_mul]⟩

theorem transfer {M N : MonoidObj} {G : GroupObj} {f : MonoidHom N G.toMonoidObj}
    (i : MonoidIso M N) (hf : IsGroupCompletion N G f) :
    IsGroupCompletion M G (compMon f i.toHom) := by
  intro H g
  obtain ⟨v,hv,vu⟩ := hf H (compMon g i.invHom)
  exact ⟨v,fun a => (hv (i.toHom.toFun a)).trans (congrArg g.toFun (i.left_inv a)),
    fun w hw => vu w (fun b => (congrArg (fun t => w.toFun (f.toFun t)) (i.right_inv b).symm).trans
      (hw (i.invHom.toFun b)))⟩

def natCast : MonoidHom natMonoid intGroup.toMonoidObj :=
  ⟨Int.ofNat,rfl,Int.natCast_add⟩

theorem natCompletion : IsGroupCompletion natMonoid intGroup natCast := by
  intro H f
  letI := group H
  let a := f.toFun (1 : Nat)
  have hp (n : Nat) : a ^ n = f.toFun n := by
    induction n with
    | zero => exact (pow_zero _).trans f.map_one.symm
    | succ n => exact (pow_succ _ _).trans (congrArg (fun x => x * a) ‹a ^ n = _› |>.trans (f.map_mul n (1 : Nat)).symm)
  refine ⟨⟨fun (z : Int) => a ^ z,zpow_zero _,zpow_add a⟩,fun n => (zpow_natCast a n).trans (hp n),?_⟩
  intro g hg z
  let u : Multiplicative Int →* H.Carrier :=
    { toFun := g.toFun, map_one' := g.map_one, map_mul' := g.map_mul }
  let t : Int := z
  have ht : Multiplicative.ofAdd (1 : Int) ^ t = Multiplicative.ofAdd t := by
    rw [← Int.ofAdd_mul, Int.one_mul]
  change u (Multiplicative.ofAdd t) = a ^ t
  rw [← ht, map_zpow]
  exact congrArg (fun x => x ^ t) (hg (1 : Nat))

theorem emOne (A : AbGroupObj) :
    Nonempty (SimplicialIso3 (duskinNerve (discreteBraidedCat A.toGroupObj.toMonoidObj A.mul_comm).mon) (emK1 A)) := by
  refine ⟨{
    f0 := id, g0 := id, f1 := id, g1 := id
    f2 := fun s => ⟨s.X01,s.X12,s.X02,s.cell.down⟩
    g2 := fun s => ⟨s.a01,s.a12,s.a02,⟨s.cocycle⟩⟩
    f3 := fun t => ⟨t.X01,t.X12,t.X23,t.X02,t.X13,t.X03,t.c012.down,t.c123.down,t.c023.down,t.c013.down⟩
    g3 := fun t => ⟨t.a01,t.a12,t.a23,t.a02,t.a13,t.a03,⟨t.c012⟩,⟨t.c123⟩,⟨t.c023⟩,⟨t.c013⟩,rfl⟩
    fg0 := ?_, gf0 := ?_, fg1 := ?_, gf1 := ?_, fg2 := ?_, gf2 := ?_, fg3 := ?_, gf3 := ?_
    map_d0_1 := ?_, map_d1_1 := ?_, map_s0_0 := ?_
    map_d0_2 := ?_, map_d1_2 := ?_, map_d2_2 := ?_, map_s0_1 := ?_, map_s1_1 := ?_
    map_d0_3 := ?_, map_d1_3 := ?_, map_d2_3 := ?_, map_d3_3 := ?_
    }⟩ <;> intros <;> rfl

theorem emTwo (A : AbGroupObj) :
    Nonempty (SimplicialIso3 (streetNerve (discreteBraidedCat A.toGroupObj.toMonoidObj A.mul_comm)) (emK2 A)) := by
  refine ⟨{
    f0 := id, g0 := id, f1 := id, g1 := id, f2 := id, g2 := id
    f3 := fun t => ⟨t.X012,t.X023,t.X013,t.X123,t.cell.down⟩
    g3 := fun t => ⟨t.a012,t.a023,t.a013,t.a123,⟨t.cocycle⟩⟩
    fg0 := ?_, gf0 := ?_, fg1 := ?_, gf1 := ?_, fg2 := ?_, gf2 := ?_, fg3 := ?_, gf3 := ?_
    map_d0_1 := ?_, map_d1_1 := ?_, map_s0_0 := ?_
    map_d0_2 := ?_, map_d1_2 := ?_, map_d2_2 := ?_, map_s0_1 := ?_, map_s1_1 := ?_
    map_d0_3 := ?_, map_d1_3 := ?_, map_d2_3 := ?_, map_d3_3 := ?_
    }⟩ <;> intros <;> rfl

end OMA.P_mo_401180

open OMA.P_mo_401180

theorem OMA.solution : type_of% @OMA.S_mo_401180.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro M
    exact ⟨connected _ (fun _ _ => Subsingleton.elim (α := Unit) _ _),
      etaD M,completionD M,bij (completionD M)⟩
  · intro B
    refine ⟨braidComm B, connected _ (fun _ _ => Subsingleton.elim (α := Unit) _ _),
      pi1Street B, ?_, iso (completionD B.mon) (completionS B)⟩
    apply commute_word (app := appS (streetNerve B))
    intro a b
    exact ((etaS B).map_mul (obj B.mon a) (obj B.mon b)).symm.trans
      ((congrArg (etaS B).toFun (braidComm B (obj B.mon a) (obj B.mon b))).trans
        ((etaS B).map_mul (obj B.mon b) (obj B.mon a)))
  · let B := discreteBraidedCat natMonoid Nat.add_comm
    let i := discreteIso natMonoid Nat.add_comm
    have ht := transfer i natCompletion
    refine ⟨⟨i⟩,?_,iso (completionD B.mon) ht,iso (completionS B) ht⟩
    intro h
    obtain ⟨y,hy,_⟩ := h (i.invHom.toFun (1 : Nat))
    have hl := i.toHom.map_mul (i.invHom.toFun (1 : Nat)) y
    have hp := hl.symm.trans ((congrArg i.toHom.toFun hy).trans i.toHom.map_one)
    have hm := congrArg (fun x => natMonoid.mul x (i.toHom.toFun y)) (i.right_inv (1 : Nat))
    replace hp := hm.symm.trans hp
    change (1 : Nat) + (show Nat from i.toHom.toFun y) = 0 at hp
    omega
  · intro A
    let B := discreteBraidedCat A.toGroupObj.toMonoidObj A.mul_comm
    let i := discreteIso A.toGroupObj.toMonoidObj A.mul_comm
    have ht := transfer i (identityCompletion A.toGroupObj)
    refine ⟨?_,emOne A,emTwo A,iso (completionD B.mon) ht,iso (completionS B) ht⟩
    intro x
    refine ⟨i.invHom.toFun (A.inv (i.toHom.toFun x)), ?_, ?_⟩
    · calc
        _ = (C B.mon).mul (i.invHom.toFun (i.toHom.toFun x)) _ :=
          congrArg (fun t => (C B.mon).mul t _) (i.left_inv x).symm
        _ = _ := (i.invHom.map_mul _ _).symm.trans
          ((congrArg i.invHom.toFun (A.mul_right_inv _)).trans i.invHom.map_one)
    · calc
        _ = (C B.mon).mul _ (i.invHom.toFun (i.toHom.toFun x)) :=
          congrArg (fun t => (C B.mon).mul _ t) (i.left_inv x).symm
        _ = _ := (i.invHom.map_mul _ _).symm.trans
          ((congrArg i.invHom.toFun (A.mul_left_inv _)).trans i.invHom.map_one)

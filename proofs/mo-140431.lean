import OMAStatements.S_mo_140431
-- Earlier partial proof by: claude-opus-5-6
open OMA.S_mo_140431

/- We give a counterexample with 32 generators, four terms, and radius 22.
Label the generators by five bits (x,z,y,w,t). The source subgroup
is the kernel of x parity. The target subgroup is the even length subgroup.

A hypothetical chain puts four markings of the same quotient group in
correspondence. After two central quotients, certain elements act on the
generators by permutations and a conditional permutation. Combining these
actions gives sequences of group elements which can first change a label
as late as desired. An odd length relation forces a collision between two
positions of each such sequence. This yields a fixed short relation.
Two commutators lift it back through the two central quotients. -/
namespace Dynamics
noncomputable section
abbrev L := Bool × Bool × Bool × Bool × Bool
abbrev F := FreeGroup (Fin 32)
def enc : L ≃ Fin 32 := Fintype.equivFinOfCardEq (by decide)
def g (l : L) := FreeGroup.of (enc l)
def lift {S : Type} [Group S] (f : L → S) : F →* S := FreeGroup.lift (f ∘ enc.symm)
@[simp] theorem lg {S : Type} [Group S] (f : L → S) (l : L) : lift f (g l) = f l := by
  simp [lift,g]
theorem ind {p : F → Prop} (a : p 1) (b : ∀ l, p (g l))
    (c : ∀ x, p x → p x⁻¹) (d : ∀ x y, p x → p y → p (x*y)) (x : F) : p x := by
  refine FreeGroup.induction_on x a (fun i => ?_) (fun i => c _) d
  simpa [g] using b (enc.symm i)

/- A, B and D are the three label permutations furnished by the chain.
C and X are translations of one bit. P intertwines A with B and D with A. -/
def A : L → L | (x,z,y,w,t) => (x,z,!y,w,t)
def B : L → L | (x,z,y,w,t) => (z,x,y,xor w y,!t)
def D : L → L | (x,z,y,w,t) => (x,xor z y,y,w,!t)
def C : L → L | (x,z,y,w,t) => (x,!z,y,w,t)
def X : L → L | (x,z,y,w,t) => (!x,z,y,w,t)
def P : L → L | (x,z,y,w,t) => (if y then w else x,if y then x else w,t,xor z (y && t),y)
def R : L → L | (a,b,c,d,e) => (if e then b else a,xor d (e && c),e,if e then a else b,c)
theorem aa : ∀ l, A (A l) = l := by decide
theorem bb : ∀ l, B (B l) = l := by decide
theorem cc : ∀ l, C (C l) = l := by decide
theorem dd : ∀ l, D (D l) = l := by decide
theorem ax : ∀ l, (A l).1 = l.1 := by decide
theorem dx : ∀ l, (D l).1 = l.1 := by decide
theorem cx : ∀ l, (C l).1 = l.1 := by decide
theorem xx : ∀ l, (X l).1 = !l.1 := by decide
theorem pa : ∀ l, P (A l) = B (P l) := by decide
theorem pd : ∀ l, P (D l) = A (P l) := by decide
theorem pr : ∀ l, P (R l) = l := by decide
theorem rp : ∀ l, R (P l) = l := by decide
theorem xa : ∀ l, X (A l) = A (X l) := by decide
theorem xd : ∀ l, X (D l) = D (X l) := by decide
theorem xc : ∀ l, X (C l) = C (X l) := by decide
theorem ac : ∀ l, A (C l) = C (A l) := by decide
theorem dc : ∀ l, D (C l) = C (D l) := by decide
theorem commDA : ∀ l, A (D (A (D l))) = C l := by decide
theorem bx : ∀ l, B (C l) = X (B l) := by decide
theorem x2 : ∀ l, X (X l) = l := by decide

/- Equivariant change of free basis. Each letter with x false acquires
a second letter with x true, so that total parity after p is x parity. -/
def p : F →* F := lift fun l => if l.1 then g (P l) else g (P l) * g (P (X l))
def r : F →* F := lift fun l => if (R l).1 then g (R l) else g (R l) * (g (X (R l)))⁻¹
theorem pg (l : L) : p (g l) = if l.1 then g (P l) else g (P l) * g (P (X l)) := lg _ _
theorem rg (l : L) : r (g (P l)) = if l.1 then g l else g l * (g (X l))⁻¹ := by
  simp [r,rp]
theorem rpId (x : F) : r (p x) = x := by
  induction x using ind with
  | a => simp
  | b l => cases h : l.1 <;> simp [pg,rg,h,xx]
  | c x ih => simp [ih]
  | d x y hi hj => simp [hi,hj]
theorem prId (x : F) : p (r x) = x := by
  induction x using ind with
  | a => simp
  | b l =>
    obtain ⟨k,rfl⟩ : ∃ k, P k = l := ⟨_,pr l⟩
    cases h : k.1 <;> simp [pg,rg,h,xx]
  | c x ih => simp [ih]
  | d x y hi hj => simp [hi,hj]
def flip (e : Bool) : Equiv.Perm Bool :=
  ⟨fun a => xor a e,fun a => xor a e,by intro a; cases a <;> cases e <;> rfl,
    by intro a; cases a <;> cases e <;> rfl⟩
def parity : F →* Equiv.Perm Bool := lift fun l => flip l.1
def total : F →* Equiv.Perm Bool := lift fun _ => flip true
def H := parity.ker
def K := total.ker
@[simp] theorem sy1 {T : Type} (x : T) : (1 : Equiv.Perm T).symm x = x := rfl
@[simp] theorem syi {T : Type} (e : Equiv.Perm T) (x : T) : (e⁻¹).symm x = e x := rfl
theorem symul {T : Type} (e f : Equiv.Perm T) (x : T) : (e*f).symm x = f.symm (e.symm x) := rfl
def bit (x : F) (b : Bool) := (parity x).symm b
theorem bit_mul (x y : F) (b : Bool) : bit (x*y) b = bit y (bit x b) := by simp [bit,symul]
theorem bit_g (l : L) (b : Bool) : bit (g l) b = xor b l.1 := by
  simp [bit,parity,flip]
theorem bit_inv (x : F) (b : Bool) : bit x⁻¹ (bit x b) = b := by simp [bit]
theorem inv_bit (x : F) (b : Bool) : bit x (bit x⁻¹ b) = b := by simp [bit]
theorem memH (x : F) : x ∈ H ↔ bit x false = false := by
  change parity x = 1 ↔ (parity x).symm false = false
  constructor
  · intro h; rw [h]; rfl
  · intro h
    have h' : parity x false = false := by simpa using congrArg (parity x) h.symm
    ext b
    cases b
    · exact h'
    · change parity x true = true
      cases he : parity x true
      · exact False.elim (Bool.noConfusion ((parity x).injective (he.trans h'.symm)))
      · rfl
theorem parity_p (x : F) : total (p x) = parity x := by
  induction x using ind with
  | a => simp
  | b l =>
    cases h : l.1 <;> simp [pg,total,parity,h]
    ext b; cases b <;> rfl
  | c x ih => simp [ih]
  | d x y ih hj => simp [ih,hj]
theorem memKp (x : F) : p x ∈ K ↔ x ∈ H := by
  change total (p x) = 1 ↔ parity x = 1
  rw [parity_p]
def o : L := (false,false,false,false,false)
theorem idx (f : F →* Equiv.Perm Bool) (l : L) (h : f (g l) = flip true) :
    f.ker.index = 2 := by
  have hs : Function.Surjective f := by
    intro σ
    have hh : σ = 1 ∨ σ = flip true := (by decide : ∀ a : Equiv.Perm Bool, a = 1 ∨ a = flip true) σ
    rcases hh with rfl | rfl
    · exact ⟨1,map_one _⟩
    · exact ⟨_,h⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Nat.card_congr (Subgroup.topEquiv.toEquiv),
    Nat.card_eq_fintype_card,Fintype.card_perm]
  decide
theorem ihH : H.index = 2 := idx parity (X o) (lg _ _)
theorem ihK : K.index = 2 := idx total o (lg _ _)
def sw (b : Bool) (l : L) := if b then A l else l
theorem swx (l : L) (b : Bool) : (sw b l).1 = l.1 := by cases b <;> simp [sw,ax]
theorem sw2 (l : L) (b : Bool) : sw b (sw b l) = l := by cases b <;> simp [sw,aa]

/- The first coordinate records the running parity. When that parity is
true, apply A to the next label. Reading the inverse of the lifted
permutation lets us process a product in left-to-right order. -/
def twistGen (l : L) : Equiv.Perm (Bool × F) where
  toFun t := (xor t.1 l.1,t.2 * g (sw t.1 l))
  invFun t := (xor t.1 l.1,t.2 * (g (sw (xor t.1 l.1) l))⁻¹)
  left_inv := by
    rintro ⟨b,x⟩
    have hx : xor (xor b l.1) l.1 = b := by cases b <;> cases l.1 <;> rfl
    simp [hx]
  right_inv := by
    rintro ⟨b,x⟩
    have hx : xor (xor b l.1) l.1 = b := by cases b <;> cases l.1 <;> rfl
    simp [hx]
def act : F →* Equiv.Perm (Bool × F) := lift fun l => (twistGen l).symm
def tw (x : F) (b : Bool) := ((act x).symm (b,1)).2
theorem atw (x : F) (b : Bool) (w : F) :
    (act x).symm (b,w) = (bit x b,w * tw x b) := by
  induction x using ind generalizing b w with
  | a => simp [act,tw,bit]
  | b l => simp [act,tw,bit_g,twistGen]
  | d x y hx hy =>
    have h (v : F) : (act (x*y)).symm (b,v) =
        (bit (x*y) b,v * (tw x b * tw y (bit x b))) := by
      rw [map_mul,symul,hx,hy,bit_mul,mul_assoc]
    conv => rhs; unfold tw; rw [h]
    simpa using h w
  | c x hx =>
    have h (v : F) : (act x⁻¹).symm (b,v) =
        (bit x⁻¹ b,v * (tw x (bit x⁻¹ b))⁻¹) := by
      apply (act x).symm.injective
      rw [hx (bit x⁻¹ b),inv_bit, inv_mul_cancel_right]
      simp
    conv => rhs; unfold tw; rw [h]
    simpa using h w
theorem tw_mul (x y : F) (b : Bool) : tw (x*y) b = tw x b * tw y (bit x b) := by
  unfold tw at *
  rw [map_mul,symul,atw,atw]
  simp [tw]
theorem tw_g (l : L) (b : Bool) : tw (g l) b = g (sw b l) := by
  simp [tw,act,twistGen]
theorem tw_inv (x : F) (b : Bool) : tw x⁻¹ b = (tw x (bit x⁻¹ b))⁻¹ := by
  have h := tw_mul x⁻¹ x b
  rw [inv_mul_cancel,show tw 1 b = 1 by simp [tw]] at h
  exact eq_inv_of_mul_eq_one_left h.symm
theorem tw_par (x : F) (b : Bool) : parity (tw x b) = parity x := by
  induction x using ind generalizing b with
  | a => simp [tw]
  | b l => simp [tw_g,parity,swx]
  | c x hx => simp [tw_inv,hx]
  | d x y hx hy => simp [tw_mul,hx,hy]
theorem bit_tw (x : F) (b e : Bool) : bit (tw x b) e = bit x e := by simp [bit,tw_par]
theorem tw_tw (x : F) (b : Bool) : tw (tw x b) b = x := by
  induction x using ind generalizing b with
  | a => simp [tw]
  | b l => simp [tw_g,sw2]
  | c x hx =>
    rw [tw_inv,tw_inv,show bit (tw x (bit x⁻¹ b))⁻¹ b = bit x⁻¹ b by simp [bit,tw_par],hx]
  | d x y hx hy => rw [tw_mul,tw_mul,bit_tw,hx,hy]

/- On H the final parity is the initial parity. Thus the transformation
with initial parity false is multiplicative there. It is its own inverse,
and we follow it by the change of basis p. -/
def tau : H ≃* K where
  toFun x := ⟨p (tw x false), (memKp _).mpr (by
    change parity (tw _ _) = 1
    rw [tw_par]; exact x.2)⟩
  invFun y := ⟨tw (r y) false, by
    change parity (tw _ _) = 1
    rw [tw_par, ← parity_p,prId]; exact y.2⟩
  left_inv x := Subtype.ext (by dsimp; rw [rpId,tw_tw])
  right_inv y := Subtype.ext (by dsimp; rw [tw_tw,prId])
  map_mul' x y := Subtype.ext (by
    change p (tw (↑x * ↑y) false) = p (tw x false) * p (tw y false)
    rw [tw_mul,(memH _).mp x.2,map_mul])

variable {S : Type} [Group S]
def onto (q : F →* S) (J : Subgroup F) := ∀ s, ∃ x ∈ J, q x = s
theorem onto_of (q : F →* S) (hq : Function.Surjective q) (J : Subgroup F)
    (hj : J.index = 2) (hk : ¬ q.ker ≤ J) : onto q J := by
  obtain ⟨w,hw,hn⟩ := SetLike.not_le_iff_exists.mp hk
  intro s
  obtain ⟨x,rfl⟩ := hq s
  by_cases hx : x ∈ J
  · exact ⟨x,hx,rfl⟩
  · refine ⟨x*w,(Subgroup.mul_mem_iff_of_index_two hj).mpr ⟨fun h => (hx h).elim,fun h => (hn h).elim⟩,?_⟩
    rw [map_mul,MonoidHom.mem_ker.mp hw,mul_one]

def edge (q q' : F →* S) := ∀ x ∈ H, q' (p (tw x false)) = q x

/- The restrictions to the two index-two subgroups are surjective by
noncontainment. Equality of their kernels under tau identifies the two
quotients and gives the next marking into the same group. -/
theorem extend (q : F →* S) (hs : Function.Surjective q) (M N : Subgroup F) [N.Normal]
    (hk : q.ker = M) (hm : ¬ M ≤ H) (hn : ¬ N ≤ K)
    (he : (M.subgroupOf H).map tau.toMonoidHom = N.subgroupOf K) :
    ∃ q' : F →* S, Function.Surjective q' ∧ q'.ker = N ∧ edge q q' := by
  let f : H →* S := q.comp H.subtype
  let j := QuotientGroup.mk' N
  let t : H →* (F ⧸ N) := j.comp (K.subtype.comp tau.toMonoidHom)
  have hf : Function.Surjective f := by
    intro s
    obtain ⟨x,hx,hq⟩ := onto_of q hs H ihH (by rwa [hk]) s
    exact ⟨⟨x,hx⟩,hq⟩
  have hj : j.ker = N := QuotientGroup.ker_mk' _
  have ht : Function.Surjective t := by
    intro s
    obtain ⟨x,hx,hj'⟩ := onto_of j (QuotientGroup.mk'_surjective _) K ihK (by rwa [hj]) s
    refine ⟨tau.symm ⟨x,hx⟩,?_⟩
    change j ↑(tau (tau.symm ⟨x,hx⟩)) = s
    rw [tau.apply_symm_apply]
    exact hj'
  have hker : t.ker = f.ker := by
    ext x
    change (tau x : F) ∈ j.ker ↔ (x : F) ∈ q.ker
    rw [hj,hk]
    change tau x ∈ N.subgroupOf K ↔ x ∈ M.subgroupOf H
    rw [← he]
    exact Subgroup.mem_map_iff_mem tau.injective
  let e := ((QuotientGroup.quotientKerEquivOfSurjective t ht).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf)
  refine ⟨e.toMonoidHom.comp j, e.surjective.comp (QuotientGroup.mk'_surjective _),?_,?_⟩
  · ext x
    change e (j x) = 1 ↔ x ∈ N
    rw [map_eq_one_iff e e.injective,← MonoidHom.mem_ker,hj]
  · intro x hx
    change e (t ⟨x,hx⟩) = f ⟨x,hx⟩
    let a := QuotientGroup.quotientKerEquivOfSurjective t ht
    change e (a (QuotientGroup.mk' t.ker ⟨x,hx⟩)) = _
    dsimp only [e,MulEquiv.trans_apply]
    rw [show a = QuotientGroup.quotientKerEquivOfSurjective t ht from rfl, MulEquiv.symm_apply_apply]
    rfl

def opt {G : Type} [Group G] (u : G) (b : Bool) : G := if b then u else 1

/- An edge gives one auxiliary element u, the correction for an odd
prefix. Compare any odd word with a fixed odd word to obtain it. -/
theorem of_edge (q q' : F →* S) (he : edge q q') :
    ∃ u : S, (∀ l, q (g l) = q' (p (g l)) * opt u l.1) ∧
      (∀ l, u * q (g l) = q' (p (g (A l))) * opt u (!l.1)) := by
  let w := g (X o)
  have hw : bit w false = true := by rw [show w = g (X o) from rfl,bit_g]; rfl
  let u := (q' (p (tw w false)))⁻¹ * q w
  have aux (x : F) : q x = q' (p (tw x false)) * opt u (bit x false) := by
    cases h : bit x false
    · simpa [opt] using (he x ((memH x).mpr h)).symm
    · have hwi : bit w⁻¹ true = false := by simpa [hw] using bit_inv w false
      have h' := he (x*w⁻¹) ((memH _).mpr (by rw [bit_mul,h,hwi]))
      rw [tw_mul,h,tw_inv,hwi,map_mul,map_inv,map_mul,map_inv,map_mul,map_inv] at h'
      dsimp [opt,u]
      rw [← mul_assoc,h',inv_mul_cancel_right]
  refine ⟨u,fun l => ?_,fun l => ?_⟩
  · simpa [tw_g,bit_g,sw] using aux (g l)
  · have h := aux (w * g l)
    rw [map_mul,tw_mul,hw,tw_g l,bit_mul,hw,bit_g,map_mul,map_mul] at h
    change (q' (p (tw w false)))⁻¹ * q w * _ = _
    rw [mul_assoc,h,← mul_assoc,inv_mul_cancel_left]
    simp [sw]

abbrev Q (T : Type) [Group T] := T ⧸ Subgroup.center T
def proj (S : Type) [Group S] := QuotientGroup.mk' (Subgroup.center S)
theorem psur : Function.Surjective (proj S) := QuotientGroup.mk'_surjective _
theorem pk (a : S) : proj S a = 1 ↔ ∀ b, b * a = a * b := by
  rw [← MonoidHom.mem_ker]
  unfold proj
  rw [QuotientGroup.ker_mk',Subgroup.mem_center_iff]
theorem project_comm (x y : S) (h : ∀ z, x * (y * z * y⁻¹) * x⁻¹ = y * (x * z * x⁻¹) * y⁻¹) :
    proj S x * proj S y = proj S y * proj S x := by
  apply inv_mul_eq_one.mp
  rw [← map_mul,← map_mul,← map_inv,← map_mul,pk]
  intro z
  have hm := congrArg (fun t => (x*y)⁻¹ * t * (y*x)) (h z)
  group at hm
  group
  exact hm
theorem pot {T : Type} [Group T] (f : S →* T) (x : S) (b : Bool) :
    f (opt x b) = opt (f x) b := by cases b <;> simp [opt]

theorem commute_all (q : F →* S) (hs : Function.Surjective q) (a : S)
    (h : ∀ l, a * q (g l) = q (g l) * a) : ∀ y, y * a = a * y := by
  intro y
  obtain ⟨x,rfl⟩ := hs y
  induction x using ind with
  | a => simp
  | b l => exact (h l).symm
  | c x hx =>
    rw [map_inv]; exact (Commute.inv_left (show Commute (q x) a from hx)).eq
  | d x y hx hy => rw [map_mul,mul_assoc,hy,← mul_assoc,hx,mul_assoc]

theorem commute_half (q : F →* S) (hs : onto q H) (a : S)
    (h : ∀ l, a * q (g l) = q (g l) * (if l.1 then a⁻¹ else a)) :
    ∀ y, y * a = a * y := by
  let f := fun b : Bool => if b then a⁻¹ else a
  have k (x : F) (b : Bool) : f b * q x = q x * f (bit x b) := by
    induction x using ind generalizing b with
    | a => simp [bit]
    | b l =>
      rw [bit_g]
      have t := h l
      cases hl : l.1 <;> rw [hl] at t <;> cases b <;> simp [f] at t ⊢
      · exact t
      · exact (Commute.inv_left (show Commute a (q (g l)) from t)).eq
      · exact t
      · have e := congrArg (fun z => a⁻¹ * z * a) t
        group at e
        simpa using e.symm
    | c x hx =>
      have ht := hx (bit x⁻¹ b)
      rw [inv_bit] at ht
      rw [map_inv]
      apply mul_right_cancel (b := q x)
      rw [mul_assoc,inv_mul_cancel,mul_one,mul_assoc,ht,inv_mul_cancel_left]
    | d x y hx hy => rw [map_mul,← mul_assoc,hx,mul_assoc,hy,← mul_assoc,bit_mul]
  intro y
  obtain ⟨x,hx,rfl⟩ := hs y
  have t := k x false
  rw [(memH _).mp hx] at t
  exact t.symm

structure Step (q q' : F →* S) (u : S) : Prop where
  sq : u*u = 1
  first : ∀ l, u * q (g l) = q (g (A l)) * u
  second : ∀ l, u * q' (g l) = q' (g (B l)) * u
  link : ∀ l, q (g l) = q' (p (g l)) * opt u l.1

/- The square of u centralizes the image of H, hence the whole group.
In the quotient by the center we therefore get an involution inducing
the permutation A on the first marking and B on the second. -/
theorem step_of (q q' : F →* S) (hs : onto q H) (he : edge q q') :
    ∃ u, Step ((proj S).comp q) ((proj S).comp q') u := by
  obtain ⟨u,h,k⟩ := of_edge q q' he
  have hu (l : L) : u*u * q (g l) = q (g l) * (if l.1 then (u*u)⁻¹ else u*u) := by
    rw [mul_assoc,k]
    have hh := h (A l)
    have ht := k (A l)
    rw [ax] at hh
    rw [aa,ax] at ht
    rw [hh] at ht
    rw [h l]
    cases hl : l.1 <;> rw [hl] at ht <;> simp [opt] at ht ⊢
    · rw [← mul_assoc,ht,mul_assoc]
    · rw [← mul_assoc] at ht
      have e := congrArg (fun v => v*u⁻¹) ht
      group at e
      group
      exact e
  have hsq : proj S u * proj S u = 1 := by
    rw [← map_mul,pk]
    exact commute_half q hs (u*u) hu
  let z := proj S u
  let a := (proj S).comp q
  let b := (proj S).comp q'
  have t (l : L) : a (g l) = b (p (g l)) * opt z l.1 := by
    simp only [a,b,z,MonoidHom.comp_apply,h l,map_mul,pot]
  have r' (l : L) : z * a (g l) = b (p (g (A l))) * opt z (!l.1) := by
    simpa only [a,b,z,MonoidHom.comp_apply,map_mul,pot] using congrArg (proj S) (k l)
  have r'' (l : L) : z * b (p (g l)) = b (p (g (A l))) * z := by
    have e := r' l
    rw [t] at e
    cases hl : l.1 <;> rw [hl] at e <;> simp [opt] at e
    · exact e
    · rw [← mul_assoc] at e
      rw [← e,mul_assoc,show z*z=1 from hsq,mul_one]
  refine ⟨z,hsq,?_,?_,t⟩
  · intro l
    change z * a (g l) = a (g (A l)) * z
    rw [r',t,ax]
    cases hl : l.1 <;> simp [opt,mul_assoc,show z*z=1 from hsq]
  · intro l
    obtain ⟨i,rfl⟩ : ∃ i, P i = l := ⟨_,pr l⟩
    change z * b (g (P i)) = b (g (B (P i))) * z
    have v := r'' i
    have v' := r'' (X i)
    cases hi : i.1
    · simp only [pg,ax,xx,hi,pa,Bool.not_false,if_true,Bool.false_eq_true,if_false,map_mul] at v v'
      apply mul_right_cancel (b := b (g (P (X i))))
      rw [mul_assoc,mul_assoc,v',← mul_assoc]
      simpa only [mul_assoc,xa,pa] using v
    · simpa only [pg,ax,hi,pa,if_true] using v

theorem chained {q q' : F →* S} {a v : S} (h : Step q q' a)
    (hv : ∀ l, v * q' (g l) = q' (g (A l)) * v) :
    (∀ l, v * q' (p (g l)) = q' (p (g (D l))) * v) ∧
    (∀ l, a * q' (p (g l)) = q' (p (g (A l))) * a) := by
  constructor
  · intro l
    cases hl : l.1 <;> simp only [pg,dx,hl,if_true,Bool.false_eq_true,if_false,map_mul,
      ← mul_assoc,hv,pd,xd]
    rw [mul_assoc,hv,mul_assoc]
  · intro l
    cases hl : l.1 <;> simp only [pg,ax,hl,if_true,Bool.false_eq_true,if_false,map_mul,
      ← mul_assoc,h.second,pa,xa]
    rw [mul_assoc,h.second,mul_assoc]

theorem transitiveL {T : Type} (f : L → T) (ha : ∀ l, f (A l) = f l)
    (hb : ∀ l, f (B l) = f l) (hd : ∀ l, f (D l) = f l) (l : L) : f l = f o := by
  have hc (i : L) : f (C i) = f i := by rw [← commDA,ha,hd,ha,hd]
  have hx (i : L) : f (X i) = f i := by
    rw [← bb i,← bx,hb,hc,hb,bb]
  have h1 (x z y w t : Bool) : f (x,z,y,w,t) = f (false,false,false,w,t) := by
    calc
      _ = f (false,z,y,w,t) := by cases x; rfl; exact hx (false,z,y,w,t)
      _ = f (false,false,y,w,t) := by cases z; rfl; exact hc (false,false,y,w,t)
      _ = f (false,false,false,w,t) := by cases y; rfl; exact ha (false,false,false,w,t)
  have h2 (x z y w t : Bool) : f (x,z,y,w,t) = f (false,false,false,w,false) := by
    rw [h1]
    cases t
    · rfl
    · exact hd (false,false,false,w,false)
  obtain ⟨x,z,y,w,t⟩ := l
  rw [h2]
  cases w
  · rfl
  · exact ((h2 false false true true true).symm.trans (hb (false,false,true,false,false))).trans
      (h2 false false true false false)

/- For the middle marking, the three label permutations act trivially
after applying a homomorphism into a central subgroup of exponent two.
Their action on labels is transitive. The image of K is the whole group,
so equality of the images of all the generators suffices. -/
theorem no2 {q₀ q q' q'' : F →* S} {b a v : S}
    (h₀ : Step q₀ q b) (h : Step q q' a) (h' : Step q' q'' v) (hs : onto q K)
    (f : S →* S) (fc : ∀ x y, f x * y = y * f x) (fs : ∀ x, f x * f x = 1)
    (s : S) : f s = 1 := by
  have fe {x y z : S} (e : x * y = z * x) : f z = f y := by
    apply mul_right_cancel (b := f x)
    rw [← map_mul,← e,map_mul,fc]
  have fa (l : L) : f (q (g (A l))) = f (q (g l)) := fe (h.first l)
  have fb (l : L) : f (q (g (B l))) = f (q (g l)) := fe (h₀.second l)
  have fd (l : L) : f (q (g (D l))) = f (q (g l)) := by
    rw [h.link,h.link l,dx,map_mul,map_mul,fe ((chained h h'.first).1 l)]
  have eq (l : L) : f (q (g l)) = f (q (g o)) :=
    transitiveL (fun i => f (q (g i))) fa fb fd l
  let u := f (q (g o))
  have uu : u*u = 1 := fs _
  have ui : u⁻¹ = u := inv_eq_of_mul_eq_one_right uu
  have emp (x : F) : (total x = 1 ∧ f (q x) = 1) ∨ (total x = flip true ∧ f (q x) = u) := by
    induction x using ind with
    | a => left; simp
    | b l => exact Or.inr ⟨lg _ _,eq l⟩
    | c x hx =>
      rw [map_inv,map_inv,map_inv]
      rcases hx with ⟨hx,hy⟩|⟨hx,hy⟩
      · left; simp [hx,hy]
      · right; rw [hx,hy,ui]; exact ⟨rfl,rfl⟩
    | d x y hx hy =>
      rw [map_mul,map_mul,map_mul]
      have hh : flip true * flip true = 1 := by ext i; cases i <;> rfl
      rcases hx with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hy with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
        simp [h₁,h₂,h₃,h₄,hh,uu]
  obtain ⟨x,hx,rfl⟩ := hs s
  change total x = 1 at hx
  rcases emp x with ⟨_,he⟩|⟨h₁,_⟩
  · exact he
  · rw [hx] at h₁
    exact False.elim (Bool.noConfusion (congrArg (fun t : Equiv.Perm Bool => t false) h₁))

def Rigid (S : Type) [Group S] := ∀ z : S, z*z = 1 → (∀ x : S, x*z = z*x) → z = 1

/- A central involution modulo the center would give a homomorphism
of the preceding kind by taking commutators with a lift. -/
theorem rigidQ (h : ∀ f : S →* S, (∀ x y, f x * y = y * f x) →
    (∀ x, f x * f x = 1) → ∀ x, f x = 1) : Rigid (Q S) := by
  intro z hz hzc
  obtain ⟨a,rfl⟩ := psur z
  let d (x : S) := a*x*a⁻¹*x⁻¹
  have hd (x y : S) : y*d x = d x*y := by
    apply (pk _).mp
    dsimp [d]
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,← hzc,mul_inv_cancel_right,mul_inv_cancel]
  have hm (x y : S) : d (x*y) = d x*d y := by
    have h1 := hd y x⁻¹
    calc
      _ = a*x*a⁻¹*d y*x⁻¹ := by unfold d; group
      _ = _ := by rw [mul_assoc _ (d y),← h1,← mul_assoc]
  let f := MonoidHom.mk' d hm
  have hsq (x : S) : d x*d x = 1 := by
    have h1 := hd x a
    have h2 := (pk (a*a)).mp (by rw [map_mul,hz]) x
    calc
      _ = a * d x * a⁻¹ * d x := by rw [h1,mul_inv_cancel_right]
      _ = (a*a) * x * (a*a)⁻¹ * x⁻¹ := by unfold d; group
      _ = 1 := by rw [← h2,mul_inv_cancel_right,mul_inv_cancel]
  apply (pk a).mpr
  intro x
  have he : d x = 1 := h f (fun x y => (hd x y).symm) hsq x
  have he' := congrArg (fun t => t*x*a) he
  unfold d at he'
  group at he'
  exact he'.symm

structure Moves (q : F →* S) (b c v : S) : Prop where
  bsq : b*b = 1
  csq : c*c = 1
  vsq : v*v = 1
  cv : c*v = v*c
  bmove : ∀ l, b * q (g l) = q (g (B l)) * b
  cmove : ∀ l, c * q (g l) = q (g (C l)) * c
  vmove : ∀ l, v * q (g l) = q (g (D l)) * opt c l.1 * v

theorem invol (u t : S) (h : u*u=1) : u*(u*t)=t := by rw [← mul_assoc,h,one_mul]
theorem invol' (u t : S) (h : u*u=1) : t*u*u=t := by rw [mul_assoc,h,mul_one]

/- Relative to the changed basis of the third marking, a and v act
by A and D. The product a v a v flips z. Pass through one more central
quotient so that this product is an involution. In the second marking
we obtain the three rules of Moves, with a correction c when x is true. -/
theorem certify {q₀ q q' q'' : F →* S} {b a v : S}
    (h₀ : Step q₀ q b) (h : Step q q' a) (h' : Step q' q'' v) (hs : Function.Surjective q') :
    ∃ c, Moves ((proj S).comp q) (proj S b) c (proj S v) := by
  let t := q'.comp p
  have ht : Function.Surjective t := hs.comp (fun x => ⟨r x,prId x⟩)
  have hd : ∀ l, v * t (g l) = t (g (D l)) * v := (chained h h'.first).1
  have ha : ∀ l, a * t (g l) = t (g (A l)) * a := (chained h h'.first).2
  let u := a*v*a*v
  have hu (l : L) : u * t (g l) = t (g (C l)) * u := by
    unfold u
    simp only [mul_assoc,hd]
    rw [← mul_assoc a (t _),ha,mul_assoc (t _),← mul_assoc v (t _),hd,mul_assoc (t _),← mul_assoc a (t _),ha,commDA]
    simp only [mul_assoc]
  have hu2 : proj S u * proj S u = 1 := by
    rw [← map_mul,pk]
    apply commute_all t ht
    intro l
    rw [mul_assoc,hu,← mul_assoc,hu,cc,mul_assoc]
  have hac : proj S a * proj S u = proj S u * proj S a := by
    have huv : a * u * a = u⁻¹ := by
      unfold u
      have hi := inv_eq_of_mul_eq_one_right h.sq
      have hj := inv_eq_of_mul_eq_one_right h'.sq
      simp only [mul_inv_rev,hi,hj,mul_assoc,invol a _ h.sq]
    have hsqa : proj S a * proj S a = 1 := by rw [← map_mul,h.sq,map_one]
    apply mul_right_cancel (b := proj S a)
    rw [invol' _ _ hsqa,← map_mul,← map_mul,huv,map_inv,inv_eq_of_mul_eq_one_right hu2]
  have hvc : proj S u * proj S v = proj S v * proj S u := by
    have huv : v * u * v = u⁻¹ := by
      unfold u
      have hi := inv_eq_of_mul_eq_one_right h.sq
      have hj := inv_eq_of_mul_eq_one_right h'.sq
      simp only [mul_inv_rev,hi,hj,mul_assoc,h'.sq,mul_one]
    have hsqv : proj S v * proj S v = 1 := by rw [← map_mul,h'.sq,map_one]
    apply mul_right_cancel (b := proj S v)
    rw [invol' _ _ hsqv,← map_mul,← map_mul,huv,map_inv,inv_eq_of_mul_eq_one_right hu2]
  refine ⟨proj S u,⟨?_,hu2,?_,hvc,?_,?_,?_⟩⟩
  · rw [← map_mul,h₀.sq,map_one]
  · rw [← map_mul,h'.sq,map_one]
  · intro l
    simp only [MonoidHom.comp_apply,← map_mul,h₀.second]
  · intro l
    have e : proj S u * proj S (t (g l)) = proj S (t (g (C l))) * proj S u := by
      rw [← map_mul,hu,map_mul]
    change proj S u * proj S (q (g l)) = proj S (q (g (C l))) * proj S u
    rw [h.link,h.link (C l),cx,map_mul _ (q' _),map_mul _ (q' _)]
    change proj S u * (proj S (t (g l)) * _) = proj S (t (g (C l))) * _ * _
    rw [← mul_assoc,e,mul_assoc,mul_assoc]
    cases l.1 <;> simp [opt,hac]
  · intro l
    simp only [MonoidHom.comp_apply,← pot,← map_mul]
    apply congrArg (proj S)
    rw [h.link,h.link (D l),dx,← mul_assoc]
    change v * t (g l) * _ = t (g (D l)) * _ * _ * _
    rw [hd]
    cases l.1 <;> simp only [opt,if_true,Bool.false_eq_true,if_false,mul_one]
    unfold u
    simp only [mul_assoc,h'.sq,mul_one,invol a _ h.sq]

/- A sequence s passes across the generator at position j when
s j times that generator equals the generator times s (j+1).
For any fixed word a sufficiently long interval of such steps permits
passage across the word. Inverses traverse the interval backwards. -/
def window (q : F →* S) (s : ℕ → S) (i n : ℕ) :=
  ∀ j, i ≤ j → j < i+n → ∀ l, s j * q (g l) = q (g l) * s (j+1)

theorem walk (q : F →* S) (x : F) :
    ∃ a b : ℕ, total x = (if a%2 = b%2 then 1 else flip true) ∧
      ∀ (s : ℕ → S) i, window q s i (a+b) → s (i+a) * q x = q x * s (i+b) := by
  induction x using ind with
  | a => exact ⟨0,0,by simp,by simp⟩
  | b l =>
    refine ⟨0,1,lg _ _,?_⟩
    intro s i h
    exact h i le_rfl (by omega) l
  | c x hx =>
    obtain ⟨a,b,he,ht⟩ := hx
    refine ⟨b,a,?_,?_⟩
    · rw [map_inv,he]
      by_cases h : a%2 = b%2
      · simp [h]
      · rw [if_neg h,if_neg (Ne.symm h)]; rfl
    · intro s i hw
      rw [Nat.add_comm b] at hw
      have h := ht s i hw
      rw [map_inv]
      apply mul_right_cancel (b := q x)
      rw [mul_assoc,inv_mul_cancel,mul_one,mul_assoc,h,inv_mul_cancel_left]
  | d x y hx hy =>
    obtain ⟨a,b,he,ht⟩ := hx
    obtain ⟨c,d,hf,hu⟩ := hy
    refine ⟨a+c,b+d,?_,?_⟩
    · rw [map_mul,he,hf]
      have hf2 : flip true * flip true = 1 := by ext i; cases i <;> rfl
      split_ifs <;> first | omega | simp
    · intro s i hw
      have e := ht s (i+c) (fun j ha hb => hw j (by omega) (by omega))
      have f := hu s (i+b) (fun j ha hb => hw j (by omega) (by omega))
      rw [show i+c+a=i+(a+c) by omega,show i+c+b=i+b+c by omega] at e
      rw [map_mul,← mul_assoc,e,mul_assoc,f,← mul_assoc,Nat.add_assoc i b d]

/- For an odd length word in the kernel the two endpoints have distinct
parity. The gap is independent of the sequence and its starting position. -/
structure Gap (q : F →* S) (a b : ℕ) : Prop where
  lt : a < b
  odd : a%2 ≠ b%2
  eq : ∀ s i, window q s i (a+b) → s (i+a) = s (i+b)

theorem gap_of {q : F →* S} {x : F} (h : x ∉ K) (hx : q x = 1) :
    ∃ a b, Gap q a b := by
  obtain ⟨a,b,he,ht⟩ := walk q x
  have hn : a%2 ≠ b%2 := by
    intro e
    apply h
    change total x = 1
    rw [he,if_pos e]
  simp only [hx,mul_one,one_mul] at ht
  by_cases hh : a < b
  · exact ⟨a,b,hh,hn,ht⟩
  · refine ⟨b,a,by omega,Ne.symm hn,fun s i hw => (ht s i ?_).symm⟩
    rwa [Nat.add_comm]

def Per {T : Type} (s : ℕ → T) (p : ℕ) := ∀ i, s (i+p) = s i

theorem repeatPer {T : Type} (s : ℕ → T) {p : ℕ} (h : Per s p) (i k : ℕ) :
    s (i+p*k) = s i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h _,ih]

theorem reducePer {T : Type} {s : ℕ → T} {p d : ℕ}
    (hp : Per s (2*p)) (hd : Per s d) (ho : d%2=1) : Per s p := by
  intro i
  have h := repeatPer s hd i p
  have e : d*p = (2*p)*(d/2)+p := by
    calc
      _ = (2*(d/2)+1)*p := by congr 1; omega
      _ = _ := by ring
  rw [e,Nat.add_comm _ p,← Nat.add_assoc,repeatPer s hp] at h
  exact h
theorem oddPer {T : Type} {s : ℕ → T} {n d : ℕ}
    (hp : Per s (2^n)) (hd : Per s d) (ho : d%2=1) : Per s 1 := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [pow_succ'] at hp
    exact ih (reducePer hp hd ho)

/- A sequence of period a power of two passing unchanged across every
label has the additional odd period given by the gap. Thus it is constant,
and its value commutes with the generators. -/
theorem periodic_center {q : F →* S} (hs : Function.Surjective q) {a b : ℕ} (gap : Gap q a b)
    {s : ℕ → S} {n : ℕ} (hp : Per s (2^n))
    (h : ∀ i l, s i * q (g l) = q (g l) * s (i+1)) (i : ℕ) : ∀ y, y * s i = s i * y := by
  have ht : Per s (b-a) := by
    intro j

    have p : 0 < 2^n := by positivity
    let d := 2^n*a
    have hd : a ≤ d := Nat.le_mul_of_pos_left _ p
    have h1 := gap.eq s (j+d-a) (fun k _ _ => h k)
    have ha := gap.lt
    rw [show j+d-a+a=j+2^n*a by unfold d at *; omega,
      show j+d-a+b=j+(b-a)+2^n*a by unfold d at *; omega,
      repeatPer s hp,repeatPer s hp] at h1
    exact h1.symm
  have h1 := oddPer hp ht (by have := gap.odd; have := gap.lt; omega)
  apply commute_all q hs
  intro l
  rw [h,h1 i]

/- A signal permits a specified label permutation at positions where
its Boolean sequence is true. Compare two implementations of the same
permutations by taking their pointwise quotient. -/
def changeBy (f : L → L) (d : Bool) (l : L) := if d then f l else l
def Signal (q : F →* S) (f : L → L) (s : ℕ → S) (w : ℕ → Bool) :=
  ∀ i l, s i * q (g l) = q (g (changeBy f (w i) l)) * s (i+1)

theorem same_signal {q : F →* S} {s t : ℕ → S} {e : ℕ → L → L}
    (h : ∀ i l, s i * q (g l) = q (g (e i l)) * s (i+1))
    (k : ∀ i l, t i * q (g l) = q (g (e i l)) * t (i+1)) (i : ℕ) (l : L) :
    (t i)⁻¹ * s i * q (g l) = q (g l) * ((t (i+1))⁻¹ * s (i+1)) := by
  rw [mul_assoc,h]
  apply mul_left_cancel (a := t i)
  rw [mul_inv_cancel_left,← mul_assoc (t i),k,mul_assoc,mul_inv_cancel_left]

/- The translations X and C commute on labels. The discrepancy between
their two orders of application is therefore central by periodic_center.
Since c is an involution, the discrepancy has square one and vanishes. -/
theorem commute_signal {q : F →* S} {b c v : S} (m : Moves q b c v)
    (hs : Function.Surjective q) {a d : ℕ} (gap : Gap q a d) (hr : Rigid S)
    {s : ℕ → S} {w : ℕ → Bool} {n : ℕ} (hp : Per s (2^n)) (h : Signal q X s w) (i : ℕ) :
    c * s i = s i * c := by
  let e := fun j l => C (changeBy X (w j) l)
  have f (j : ℕ) (l : L) :
      c * s j * q (g l) = q (g (e j l)) * (c * s (j+1)) := by
    rw [mul_assoc,h,← mul_assoc,m.cmove,mul_assoc]
  have k (j : ℕ) (l : L) :
      s j * c * q (g l) = q (g (e j l)) * (s (j+1) * c) := by
    rw [mul_assoc,m.cmove,← mul_assoc,h,mul_assoc]
    unfold e changeBy
    cases w j <;> simp [xc]
  let u := fun j => (s j * c)⁻¹ * (c * s j)
  have hu : Per u (2^n) := by intro j; unfold u; rw [hp j]
  have cen := periodic_center hs gap hu (same_signal (s := fun j => c * s j)
    (t := fun j => s j * c) (e := e) f k) i
  have e1 : c * s i = s i * c * u i := by unfold u; rw [mul_inv_cancel_left]
  have sq : u i * u i = 1 := by
    apply mul_left_cancel (a := s i)
    calc
      _ = s i * c * c * (u i * u i) := by rw [invol' _ _ m.csq]
      _ = s i * c * u i * c * u i := by simp only [mul_assoc,← cen c]
      _ = c * (s i * c * u i) := by
        conv => lhs; rw [← e1]
        simp only [mul_assoc]
      _ = s i * 1 := by rw [← e1,invol _ _ m.csq,mul_one]
  rw [e1,hr (u i) sq cen,mul_one]

/- Discrete integration modulo two. A period p of the input gives
period 2p of the output, and the first true bit moves one step later. -/
def accum (w : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i+1 => xor (accum w i) (w i)
theorem accum_per {w : ℕ → Bool} {p : ℕ} (hp : Per w p) : Per (accum w) (p+p) := by
  have h (i : ℕ) : accum w (i+p) = xor (accum w i) (accum w p) := by
    induction i with
    | zero => simp [accum]
    | succ i ih =>
      rw [show i+1+p=i+p+1 by omega,accum,hp i,ih,accum]
      cases accum w i <;> cases accum w p <;> cases w i <;> rfl
  intro i
  rw [← Nat.add_assoc,h,h]
  cases accum w i <;> cases accum w p <;> rfl

theorem opt_add {u : S} (h : u*u=1) (a b : Bool) :
    opt u a * opt u b = opt u (xor a b) := by cases a <;> cases b <;> simp [opt,h]
theorem opt_comm {u v : S} (h : u*v=v*u) (a : Bool) : u*opt v a = opt v a*u := by
  cases a <;> simp [opt,h]
theorem opt_act {q : F →* S} {b c v : S} (m : Moves q b c v) (a : Bool) (l : L) :
    opt c a * q (g l) = q (g (changeBy C a l)) * opt c a := by
  cases a <;> simp [opt,changeBy,m.cmove]

theorem swap_signal {q : F →* S} {b c v : S} (m : Moves q b c v)
    {s : ℕ → S} {w : ℕ → Bool} (h : Signal q C s w) :
    Signal q X (fun i => b * s i * b) w := by
  intro i l
  rw [mul_assoc,m.bmove,← mul_assoc, mul_assoc b (s i),h,← mul_assoc,m.bmove]
  simp only [mul_assoc]
  cases w i <;> simp [changeBy,bx,bb]

/- Conjugating the X signal by v introduces an extra c precisely when
X changes the x bit. The relation with c just proved permits cancellation
of the two other corrections. -/
theorem shear_signal {q : F →* S} {b c v : S} (m : Moves q b c v)
    {s : ℕ → S} {w : ℕ → Bool} (h : Signal q X s w)
    (hc : ∀ i, c * s i = s i * c) (i : ℕ) (l : L) :
    v * s i * v * q (g l) =
      q (g (changeBy X (w i) l)) * opt c (w i) * (v * s (i+1) * v) := by
  have e : D (changeBy X (w i) (D l)) = changeBy X (w i) l := by
    cases w i <;> simp [changeBy,xd,dd]
  have e' : (changeBy X (w i) (D l)).1 = xor (w i) l.1 := by
    cases w i <;> simp [changeBy,xx,dx]
  rw [mul_assoc,m.vmove,← mul_assoc,← mul_assoc,mul_assoc v (s i),h,← mul_assoc v,
    m.vmove,e,e']
  let y := q (g (changeBy X (w i) l))
  change y * opt c (xor (w i) l.1) * v * s (i+1) * opt c l.1 * v =
    y * opt c (w i) * (v * s (i+1) * v)
  have hc1 : opt c l.1 * v = v * opt c l.1 := (opt_comm m.cv.symm _).symm
  have hc2 : opt c l.1 * s (i+1) = s (i+1) * opt c l.1 :=
    (opt_comm (hc (i+1)).symm _).symm
  have hh : opt c l.1 * opt c l.1 = 1 := by cases l.1 <;> simp [opt,m.csq]
  rw [← opt_add m.csq,← mul_assoc,mul_assoc (y * opt c (w i)) (opt c l.1) v,hc1,← mul_assoc,
      mul_assoc _ (opt c l.1) (s _),hc2,← mul_assoc,mul_assoc _ (opt c l.1) (opt c l.1),hh,mul_one]
  simp only [mul_assoc]

def nextS (c v : S) (s : ℕ → S) (w : ℕ → Bool) (i : ℕ) :=
  opt c (accum w i) * ((v * s i * v) * (s i)⁻¹)

/- Cancel the old X signal and insert the accumulated power of c.
The resulting signal changes z at the positions of the integrated bits. -/
theorem integrate_signal {q : F →* S} {b c v : S} (m : Moves q b c v)
    {s : ℕ → S} {w : ℕ → Bool} (h : Signal q X s w)
    (hc : ∀ i, c * s i = s i * c) :
    Signal q C (nextS c v s w) (accum w) := by
  intro i l
  have e : changeBy X (w i) (changeBy X (w i) l) = l := by cases w i <;> simp [changeBy,x2]
  have e1 : (s i)⁻¹ * q (g l) = q (g (changeBy X (w i) l)) * (s (i+1))⁻¹ := by
    apply mul_left_cancel (a := s i)
    rw [mul_inv_cancel_left,← mul_assoc,h,e,mul_inv_cancel_right]
  unfold nextS
  rw [mul_assoc,mul_assoc _ (s i)⁻¹,e1,← mul_assoc (v * _ * v),shear_signal m h hc,
    e,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,opt_act m,accum,← opt_add m.csq]
  simp only [mul_assoc]

/- Start with the constant flip c. Conjugation by b exchanges z and x,
so the integration construction can be repeated arbitrarily many times. -/
theorem build {q : F →* S} {b c v : S} (m : Moves q b c v)
    (hs : Function.Surjective q) {a d : ℕ} (gap : Gap q a d) (hr : Rigid S) (n : ℕ) :
    ∃ (s : ℕ → S) (w : ℕ → Bool), Per s (2^n) ∧ Per w (2^n) ∧ Signal q C s w ∧
      (∀ i, i < n → w i = false) ∧ w n = true := by
  induction n with
  | zero =>
    exact ⟨fun _ => c,fun _ => true,fun _ => rfl,fun _ => rfl,fun _ => m.cmove,
      by intro i hi; omega,rfl⟩
  | succ n ih =>
    obtain ⟨s,w,hp,ht,h,hh,h1⟩ := ih
    let t := fun i => b * s i * b
    have tk : Signal q X t w := swap_signal m h
    have tp : Per t (2^n) := by intro i; unfold t; rw [hp i]
    have hw : Per (accum w) (2^(n+1)) := by rw [pow_succ,mul_two]; exact accum_per ht
    have hz (i : ℕ) (hi : i < n+1) : accum w i = false := by
      induction i with
      | zero => rfl
      | succ k hk => rw [accum,hk (by omega),hh k (by omega)]; rfl
    refine ⟨nextS c v t w,accum w,?_,hw,integrate_signal m tk (commute_signal m hs gap hr tp tk),
      hz,?_⟩
    · intro i
      unfold nextS
      rw [hw i,pow_succ,mul_two,← Nat.add_assoc,tp _,tp _]
    · rw [accum,hz n (by omega),h1]; rfl

def short : F := (g (C o))⁻¹ * g o * ((g (C o))⁻¹ * g o)

/- Use a signal whose first true bit occurs at a+d. The gap identifies
positions a and d. Move both positions forward a times, obtaining two
equal states with different next actions. Applying this to a label and
its translate by C shows that their ratio has square one. -/
theorem forced {q : F →* S} {b c v : S} (m : Moves q b c v)
    (hs : Function.Surjective q) (hr : Rigid S) {x : F} (h : x ∉ K) (hx : q x = 1) :
    q short = 1 := by
  obtain ⟨a,d,gap⟩ := gap_of h hx
  obtain ⟨s,w,_,_,sig,z,last⟩ := build m hs gap hr (a+d)
  have lt := gap.lt
  have hzero (i : ℕ) (hi : i < a+d) (l : L) : s i * q (g l) = q (g l) * s (i+1) := by
    simpa only [z i hi,changeBy,Bool.false_eq_true,if_false] using sig i l
  have st : s a = s d := by
    simpa only [zero_add] using gap.eq s 0 (fun j _ h => hzero j (by omega))
  have go (k : ℕ) (hk : k ≤ a) : s (k+a) = s (k+d) := by
    induction k with
    | zero => simpa using st
    | succ k ih =>
      have e := congrArg (fun y => y * q (g o)) (ih (by omega))
      change s (k+a) * q (g o) = s (k+d) * q (g o) at e
      rw [hzero _ (by omega),hzero _ (by omega)] at e
      rw [show k+1+a=k+a+1 by omega,show k+1+d=k+d+1 by omega]
      exact mul_left_cancel e
  have key (l : L) : q (g l) * s (a+a+1) = q (g (C l)) * s (a+d+1) := by
    rw [← hzero (a+a) (by omega),go a le_rfl,sig,last]
    rfl
  have k (l : L) : (q (g (C l)))⁻¹ * q (g l) = s (a+d+1) * (s (a+a+1))⁻¹ := by
    apply mul_right_cancel (b := s (a+a+1))
    rw [mul_assoc,key,inv_mul_cancel_left,inv_mul_cancel_right]
  have k' := k (C o)
  rw [cc,← k o] at k'
  unfold short
  simp only [map_mul,map_inv]
  conv => lhs; lhs; rw [← k']
  group

def bracket {G : Type} [Group G] (x y : G) := x * y * x⁻¹ * y⁻¹
theorem br_one {G : Type} [Group G] (x y : G) (h : proj G x = 1) :
    bracket x y = 1 := by
  unfold bracket
  rw [← (pk x).mp h y,mul_inv_cancel_right,mul_inv_cancel]

/- Lift the four-letter relation through both central quotients.
A permutation representation on three points detects the resulting
nonidentity element, whose length is at most 22. -/
def bad := bracket (bracket short (g (X o))) (g (X o))
theorem bad_norm : bad.norm ≤ 22 := by
  have hn (x y : F) : (bracket x y).norm ≤ x.norm+y.norm+x.norm+y.norm := by
    unfold bracket
    apply (FreeGroup.norm_mul_le _ _).trans
    rw [FreeGroup.norm_inv_eq]
    apply Nat.add_le_add_right
    all_goals
      have ht := FreeGroup.norm_mul_le (x*y) x⁻¹
      rw [FreeGroup.norm_inv_eq] at ht
      have ht' := FreeGroup.norm_mul_le x y
      omega
  have hg (i : L) : (g i).norm = 1 := FreeGroup.norm_of _
  have hs : short.norm ≤ 4 := by
    unfold short
    apply (FreeGroup.norm_mul_le _ _).trans
    have hl := FreeGroup.norm_mul_le (g (C o))⁻¹ (g o)
    rw [FreeGroup.norm_inv_eq,hg,hg] at hl
    omega
  unfold bad
  have h1 := hn short (g (X o))
  have h2 := hn (bracket short (g (X o))) (g (X o))
  rw [hg] at h1 h2
  omega

def testL (l : L) : Equiv.Perm (Fin 3) :=
  if l = o then Equiv.swap 0 1 * Equiv.swap 1 2 else
    if l = X o then Equiv.swap 0 1 else 1
set_option maxRecDepth 4096 in
theorem bad_ne : bad ≠ 1 := by
  intro h
  have he := congrArg (lift testL) h
  change lift testL (bracket (bracket short (g (X o))) (g (X o))) = lift testL 1 at he
  simp only [bracket,short,map_mul,map_inv,lg,map_one] at he
  have h1 := congrArg (fun t : Equiv.Perm (Fin 3) => t 0) he
  exact (by decide : ¬ ((bracket (bracket
    ((testL (C o))⁻¹ * testL o * ((testL (C o))⁻¹ * testL o)) (testL (X o))) (testL (X o))) 0 =
      (1 : Equiv.Perm (Fin 3)) 0)) h1

theorem map_br {T : Type} [Group T] (f : S →* T) (x y : S) :
    f (bracket x y) = bracket (f x) (f y) := by simp [bracket]

theorem finish_reps (q₀ q q' q'' : F →* S) (hs : Function.Surjective q)
    (hs' : Function.Surjective q') (h₀ : onto q₀ H) (h : onto q H) (h' : onto q' H)
    (hk : ¬ q.ker ≤ K) (e₀ : edge q₀ q) (e : edge q q') (e' : edge q' q'') :
    q bad = 1 := by
  obtain ⟨b,hb⟩ := step_of q₀ q h₀ e₀
  obtain ⟨a,ha⟩ := step_of q q' h e
  obtain ⟨v,hv⟩ := step_of q' q'' h' e'
  have k : onto ((proj S).comp q) K := by
    intro s
    obtain ⟨y,rfl⟩ := psur s
    obtain ⟨x,hx,hq⟩ := onto_of q hs K ihK hk y
    exact ⟨x,hx,by rw [MonoidHom.comp_apply,hq]⟩
  have hr := rigidQ (no2 hb ha hv k)
  obtain ⟨c,m⟩ := certify hb ha hv (psur.comp hs')
  obtain ⟨w,hw,hn⟩ := SetLike.not_le_iff_exists.mp hk
  have hq : ((proj (Q S)).comp ((proj S).comp q)) w = 1 := by
    simp [MonoidHom.mem_ker.mp hw]
  have he := forced m (psur.comp (psur.comp hs)) hr hn hq
  change proj (Q S) (proj S (q short)) = 1 at he
  unfold bad
  rw [map_br,map_br]
  apply br_one
  rw [map_br]
  exact br_one _ _ he

end
end Dynamics
open Dynamics
open OMA.S_mo_140431 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140431.main) := by
  intro h
  obtain ⟨G,hN,_,hball,hn,he⟩ := h 32 H K ihH ihK tau 22 4
  have := hN 0
  have := hN 1
  have := hN 2
  have := hN 3
  let q₀ := QuotientGroup.mk' (G 0)
  have hq₀ : Function.Surjective q₀ := QuotientGroup.mk'_surjective _
  have k₀ : q₀.ker = G 0 := QuotientGroup.ker_mk' _
  obtain ⟨q,hs,hk,he₀⟩ := Dynamics.extend q₀ hq₀ (G 0) (G 1) k₀
    (hn 0).1 (hn 1).2 (he 0 1 rfl)
  obtain ⟨q',hs',hk',he₁⟩ := Dynamics.extend q hs (G 1) (G 2) hk
    (hn 1).1 (hn 2).2 (he 1 2 rfl)
  obtain ⟨q'',_,_,he₂⟩ := Dynamics.extend q' hs' (G 2) (G 3) hk'
    (hn 2).1 (hn 3).2 (he 2 3 rfl)
  have u₀ := onto_of q₀ hq₀ H ihH (by rw [k₀]; exact (hn 0).1)
  have u := onto_of q hs H ihH (by rw [hk]; exact (hn 1).1)
  have u' := onto_of q' hs' H ihH (by rw [hk']; exact (hn 2).1)
  have hb := finish_reps q₀ q q' q'' hs hs' u₀ u u' (by rw [hk]; exact (hn 1).2) he₀ he₁ he₂
  apply bad_ne
  exact hball 1 bad (by rw [← hk]; exact MonoidHom.mem_ker.mpr hb) bad_norm

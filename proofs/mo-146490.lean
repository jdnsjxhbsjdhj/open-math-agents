import OMAStatements.S_mo_146490
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.ZMod.Basic

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_146490

namespace OMA.P_mo_146490

abbrev group {A : Type} (G : AbGrp A) : AddCommGroup A :=
  letI : Add A := ⟨G.add⟩
  letI : Zero A := ⟨G.zero⟩
  letI : Neg A := ⟨G.neg⟩
  { AddGroup.ofLeftAxioms G.add_assoc G.zero_add G.add_left_neg with
    add_comm := G.add_comm }

abbrev raw (A : Type) [AddCommGroup A] : AbGrp A :=
  ⟨0, (· + ·), Neg.neg, add_assoc, add_comm, zero_add, neg_add_cancel⟩

theorem smul_raw (A : Type) [AddCommGroup A] (n : Nat) (x : A) :
    nsmul (raw A) n x = n • x := by
  induction n with
  | zero => exact (zero_nsmul _).symm
  | succ n ih =>
    change nsmul (raw A) n x + x = (n + 1) • x
    rw [ih, succ_nsmul]

theorem smul_eq {A : Type} (G : AbGrp A) (n : Nat) (x : A) :
    letI := group G
    nsmul G n x = n • x := by
  letI := group G
  exact smul_raw A n x

abbrev hom {A B : Type} (G : AbGrp A) (H : AbGrp B) (f : A → B)
    (hf : IsAbHom G H f) : letI := group G; letI := group H; A →+ B := by
  letI := group G
  letI := group H
  have h : f G.zero = H.add (f G.zero) (f G.zero) := by
    simpa only [G.zero_add] using hf G.zero G.zero
  exact { toFun := f, map_zero' := left_eq_add.mp h, map_add' := hf }

theorem map_zero' {A B : Type} {G : AbGrp A} {H : AbGrp B} {f : A → B}
    (hf : IsAbHom G H f) : f G.zero = H.zero := by
  letI := group G
  letI := group H
  exact (hom G H f hf).map_zero

theorem map_nat {A B : Type} {G : AbGrp A} {H : AbGrp B} {f : A → B}
    (hf : IsAbHom G H f) (n : Nat) (x : A) :
    f (nsmul G n x) = nsmul H n (f x) := by
  letI := group G
  letI := group H
  rw [smul_eq G, smul_eq H]
  exact (hom G H f hf).map_nsmul n x

theorem tors_zero {A : Type} (G : AbGrp A) : IsTorsion G G.zero :=
  ⟨1, by decide, G.zero_add _⟩

theorem tens {A : Type} (G : AbGrp A) (x : A) :
    toTensorQ G x = tensorQZero G ↔ IsTorsion G x := by
  letI := group G
  have scale (n : Nat) (hn : 0 < n) (a : A) :
      IsTorsion G (n • a) ↔ IsTorsion G a := by
    constructor
    · rintro ⟨k, hk, e⟩
      exact ⟨k * n, Nat.mul_pos hk hn, by rwa [smul_eq G, Nat.mul_comm k n, mul_nsmul, ← smul_eq G k]⟩
    · rintro ⟨k, hk, e⟩
      exact ⟨k, hk, by rw [smul_eq G, ← mul_nsmul, Nat.mul_comm n k, mul_nsmul, ← smul_eq G k, e]; exact nsmul_zero _⟩
  let P : TensorQ G → Prop := Quot.lift (fun p => IsTorsion G p.1) (by
    intro p q h
    obtain ⟨k, hk, e⟩ := h
    rw [smul_eq G, smul_eq G] at e
    exact propext ((scale _ (Nat.mul_pos hk q.2.2) _).symm.trans
      (e ▸ scale _ (Nat.mul_pos hk p.2.2) _)))
  constructor
  · intro h
    have hz : P (tensorQZero G) := tors_zero G
    have hx : P (toTensorQ G x) := h.symm ▸ hz
    exact hx
  · rintro ⟨n, hn, h⟩
    apply Quot.sound
    refine ⟨n, hn, ?_⟩
    change nsmul G (n * 1) x = nsmul G (n * 1) G.zero
    rw [Nat.mul_one, h, smul_eq G]
    exact (nsmul_zero _).symm

theorem tens_all {A : Type} (G : AbGrp A) :
    (∀ q : TensorQ G, q = tensorQZero G) ↔ ∀ x, IsTorsion G x := by
  refine ⟨fun h x => (tens G x).mp (h _), fun h => ?_⟩
  intro q
  induction q using Quot.ind with
  | mk p =>
    letI := group G
    obtain ⟨n, hn, e⟩ := h p.1
    apply Quot.sound
    refine ⟨n, hn, ?_⟩
    change nsmul G (n * 1) p.1 = nsmul G (n * p.2.val) G.zero
    rw [Nat.mul_one, e, smul_eq G]
    exact (nsmul_zero _).symm

theorem inject (D : ExpHodgeData) (h : H1CVanishes D) : Function.Injective D.c1 := by
  letI := group D.gPic
  letI := group D.gH2Z
  let f := hom D.gPic D.gH2Z D.c1 D.c1_hom
  intro x y hxy
  have hz : D.c1 (x - y) = D.gH2Z.zero := by
    change f (x - y) = 0
    rw [map_sub, show f x = f y from hxy, sub_self]
  obtain ⟨a, ha⟩ := (D.exact_Pic _).mp hz
  apply sub_eq_zero.mp
  rw [← ha, h.2 a]
  exact map_zero' D.exp_hom

theorem lift_tors (D : ExpHodgeData) (y : H2ZTors D) :
    ∃ x : CH1Zero D, D.c1 x.val = y.val := by
  letI := group D.gH2O.toAbGrp
  obtain ⟨n, hn, e⟩ := y.property
  have hz : nsmul D.gH2O.toAbGrp n (D.jMap y.val) = nsmul D.gH2O.toAbGrp n D.gH2O.zero := by
    rw [← map_nat D.j_hom, e, map_zero' D.j_hom, smul_eq D.gH2O.toAbGrp]
    exact (nsmul_zero _).symm
  have hj := congrArg (D.gH2O.divNat n hn) hz
  rw [D.gH2O.divNat_nsmul, D.gH2O.divNat_nsmul] at hj
  obtain ⟨x, hx⟩ := (D.exact_H2Z y.val).mp hj
  exact ⟨⟨x, (tens _ _).mpr (hx ▸ y.property)⟩, hx⟩

def chSub (D : ExpHodgeData) : letI := group D.gPic; AddSubgroup D.Pic := by
  letI := group D.gPic
  letI := group D.gH2Z
  let f := hom D.gPic D.gH2Z D.c1 D.c1_hom
  refine { carrier := {x | IsCH1Zero D x}, zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }
  · intro x y hx hy
    obtain ⟨n, hn, ex⟩ := (tens _ _).mp hx
    obtain ⟨m, hm, ey⟩ := (tens _ _).mp hy
    apply (tens _ _).mpr
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    change nsmul D.gH2Z (n * m) (f (x + y)) = 0
    rw [smul_eq D.gH2Z, map_add, smul_add]
    change (n * m) • D.c1 x + (n * m) • D.c1 y = 0
    have hxm : (n * m) • D.c1 x = 0 := by
      rw [mul_nsmul, ← smul_eq D.gH2Z n, ex]
      exact nsmul_zero _
    have hyn : (n * m) • D.c1 y = 0 := by
      rw [Nat.mul_comm n m, mul_nsmul, ← smul_eq D.gH2Z m, ey]
      exact nsmul_zero _
    rw [hxm, hyn, zero_add]
  · change IsCH1Zero D D.gPic.zero
    exact (tens _ _).mpr (by rw [map_zero' D.c1_hom]; exact tors_zero _)
  · intro x hx
    obtain ⟨n, hn, e⟩ := (tens _ _).mp hx
    apply (tens _ _).mpr
    refine ⟨n, hn, ?_⟩
    change nsmul D.gH2Z n (f (-x)) = 0
    rw [smul_eq D.gH2Z, map_neg, smul_neg]
    change -(n • D.c1 x) = 0
    rw [← smul_eq D.gH2Z, e]
    exact neg_zero

abbrev ch (D : ExpHodgeData) : AbGrp (CH1Zero D) := raw (chSub D)

theorem ch_induced (D : ExpHodgeData) : IsCH1ZeroGrp D (ch D) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem ch_nat (D : ExpHodgeData) (n : Nat) (x : CH1Zero D) :
    (nsmul (ch D) n x).val = nsmul D.gPic n x.val :=
  map_nat (f := Subtype.val) (ch_induced D).2.1 n x

theorem ch_tors (D : ExpHodgeData) (h : H1CVanishes D) (x : CH1Zero D) :
    IsTorsion (ch D) x := by
  obtain ⟨n, hn, e⟩ := (tens _ _).mp x.property
  refine ⟨n, hn, Subtype.ext ?_⟩
  change (nsmul (ch D) n x).val = D.gPic.zero
  apply inject D h
  rw [ch_nat, map_nat D.c1_hom, e, map_zero' D.c1_hom]

def trivialQ : QVecSpace Unit where
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := Subsingleton.elim _ _
  add_left_neg _ := rfl
  divNat _ _ _ := ()
  nsmul_divNat _ _ _ := Subsingleton.elim _ _
  divNat_nsmul _ _ _ := Subsingleton.elim _ _

def cyclic (m : Nat) : ExpHodgeData where
  H10 := Unit
  H1O := Unit
  H1Z := Unit
  Pic := ZMod m
  H2Z := ZMod m
  H2O := Unit
  gH10 := trivialQ
  gH1O := trivialQ
  gH1Z := trivialQ.toAbGrp
  gPic := raw _
  gH2Z := raw _
  gH2O := trivialQ
  iota _ := ()
  expMap _ := 0
  c1 := id
  jMap _ := ()
  iota_hom _ _ := rfl
  exp_hom _ _ := (zero_add _).symm
  c1_hom _ _ := rfl
  j_hom _ _ := rfl
  exact_Pic _ := ⟨fun e => ⟨(), e.symm⟩, fun ⟨_, e⟩ => e.symm⟩
  exact_H2Z x := ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩

theorem cyclic_nat (m n : Nat) :
    nsmul (cyclic m).gPic n (1 : ZMod m) = (cyclic m).gPic.zero ↔ m ∣ n := by
  change nsmul (raw (ZMod m)) n 1 = 0 ↔ _
  rw [smul_raw, Nat.smul_one_eq_cast, ZMod.natCast_eq_zero_iff]

end OMA.P_mo_146490

open OMA.P_mo_146490

theorem OMA.solution : type_of% @OMA.S_mo_146490.main := by
  refine ⟨fun G => ⟨tens G, tens_all G⟩, ?_, ?_, ?_, ?_⟩
  · intro D h
    refine ⟨?_, fun _ _ e => inject D h e, fun L e => inject D h (e.trans (map_zero' D.c1_hom).symm)⟩
    intro z
    induction z using Quot.ind with
    | mk x => exact congrArg (Quot.mk _) (h.2 x)
  · intro D h
    let phi : CH1Zero D → H2ZTors D := fun x => ⟨D.c1 x.val, (tens _ _).mp x.property⟩
    refine ⟨ch D, phi, ch_induced D, fun _ => rfl, ?_, ?_, ch_tors D h, (tens_all _).mpr (ch_tors D h)⟩
    · intro x y e
      exact Subtype.ext (inject D h (congrArg Subtype.val e))
    · intro y
      obtain ⟨x, e⟩ := lift_tors D y
      exact ⟨x, Subtype.ext e⟩
  · intro D h
    constructor
    · intro hz y hy
      obtain ⟨x, e⟩ := lift_tors D ⟨y, hy⟩
      exact e.symm.trans ((congrArg D.c1 (hz x.val x.property)).trans (map_zero' D.c1_hom))
    · intro ht x hx
      exact inject D h ((ht _ ((tens _ _).mp hx)).trans (map_zero' D.c1_hom).symm)
  · intro m hm
    let D := cyclic m
    have h : H1CVanishes D := ⟨fun (x : Unit) => by cases x; rfl, fun (x : Unit) => by cases x; rfl⟩
    have hp : ∀ n, nsmul D.gPic n (1 : ZMod m) = D.gPic.zero ↔ m ∣ n := cyclic_nat m
    have ht : IsTorsion D.gH2Z (1 : ZMod m) := ⟨m, by omega, (hp m).mpr (dvd_refl m)⟩
    let L : CH1Zero D := ⟨(1 : ZMod m), (tens _ _).mpr ht⟩
    have he (n : Nat) : nsmul (ch D) n L = (ch D).zero ↔ m ∣ n := by
      constructor
      · intro e
        exact (hp n).mp ((ch_nat D n L).symm.trans (congrArg Subtype.val e))
      · intro e
        exact Subtype.ext ((ch_nat D n L).trans ((hp n).mpr e))
    refine ⟨D, ch D, L, h, ch_induced D, ?_, (he m).mpr (dvd_refl m), ?_, (tens_all _).mpr (ch_tors D h)⟩
    · intro e
      have hd := (hp 1).mp (by change nsmul D.gPic 1 L.val = _; rw [e]; exact D.gPic.zero_add _)
      have := Nat.le_of_dvd (by decide : 0 < 1) hd
      omega
    · intro k hk hkm e
      exact (Nat.not_le_of_lt hkm) (Nat.le_of_dvd hk ((he k).mp e))

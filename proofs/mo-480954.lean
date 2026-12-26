import OMAStatements.S_mo_480954
import Mathlib

open OMA.S_mo_480954

namespace OMA.P_mo_480954

instance carrierGroup (G : AbGrp) : AddCommGroup G.Carrier where
  zero := G.zero
  add := G.add
  neg := G.neg
  sub := abSub G
  nsmul := abNsmul G
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun z x => match z with
    | .ofNat n => abNsmul G n x
    | .negSucc n => G.neg (abNsmul G (n + 1) x)
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero x := (G.add_comm _ _).trans (G.zero_add x)
  neg_add_cancel := G.add_left_neg

def asHom {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

@[simp] lemma zeroMap {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero :=
  map_zero (asHom f)

lemma nsmulEq (G : AbGrp) (n : Nat) (x : G.Carrier) : abNsmul G n x = n • x := by
  rfl

@[simp] lemma smulMap {A B : AbGrp} (f : AbHom A B) (n : Nat) (x : A.Carrier) :
    f.toFun (abNsmul A n x) = abNsmul B n (f.toFun x) := by
  rw [nsmulEq, nsmulEq]
  exact map_nsmul (asHom f) n x

@[simp] lemma subMap {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (abSub A x y) = abSub B (f.toFun x) (f.toFun y) :=
  map_sub (asHom f) x y

lemma subZero {G : AbGrp} (x y : G.Carrier) : abSub G x y = G.zero ↔ x = y :=
  sub_eq_zero

lemma subSolve {G : AbGrp} {x y z : G.Carrier} (h : abSub G x y = z) : G.add z y = x :=
  eq_sub_iff_add_eq.mp h.symm

lemma zeroInj {A B : AbGrp} (f : AbHom A B)
    (h : ∀ x, f.toFun x = B.zero → x = A.zero) : IsInj f := by
  intro x y e
  exact (subZero x y).mp (h _ (by rw [subMap, (subZero _ _).mpr e]))

lemma five {A B C D E A' B' C' D' E' : AbGrp}
    {a : AbHom A B} {b : AbHom B C} {c : AbHom C D} {d : AbHom D E}
    {a' : AbHom A' B'} {b' : AbHom B' C'} {c' : AbHom C' D'} {d' : AbHom D' E'}
    {f : AbHom A A'} {g : AbHom B B'} {h : AbHom C C'} {i : AbHom D D'} {j : AbHom E E'}
    (ab : IsExactAt a b) (bc : IsExactAt b c) (cd : IsExactAt c d)
    (ab' : IsExactAt a' b') (bc' : IsExactAt b' c') (cd' : IsExactAt c' d')
    (s₁ : ∀ x, g.toFun (a.toFun x) = a'.toFun (f.toFun x))
    (s₂ : ∀ x, h.toFun (b.toFun x) = b'.toFun (g.toFun x))
    (s₃ : ∀ x, i.toFun (c.toFun x) = c'.toFun (h.toFun x))
    (s₄ : ∀ x, j.toFun (d.toFun x) = d'.toFun (i.toFun x))
    (hf : IsSurj f) (hg : IsBij g) (hi : IsBij i) (hj : IsInj j) : IsBij h := by
  constructor
  · apply zeroInj
    intro x hx
    obtain ⟨y, rfl⟩ := bc.2 x (hi.1 _ _ (by rw [s₃, hx, zeroMap, zeroMap]))
    obtain ⟨z, hz⟩ := ab'.2 _ (by rw [← s₂, hx])
    obtain ⟨w, rfl⟩ := hf z
    rw [← s₁] at hz
    rw [← hg.1 _ _ hz, ab.1]
  · intro x
    obtain ⟨y, hy⟩ := hi.2 (c'.toFun x)
    obtain ⟨z, rfl⟩ := cd.2 y (hj _ _ (by rw [s₄, hy, cd'.1, zeroMap]))
    obtain ⟨w, hw⟩ := bc'.2 (abSub C' x (h.toFun z))
      (by rw [subMap, ← s₃, hy, (subZero _ _).mpr rfl])
    obtain ⟨v, rfl⟩ := hg.2 w
    exact ⟨C.add (b.toFun v) z, by rw [h.map_add, s₂, hw]; exact subSolve rfl⟩

lemma tors {A B : AbGrp} {f : AbHom A B} (h : IsBij f) : IsTorsBij f := by
  refine ⟨fun x y _ _ => h.1 x y, ?_⟩
  rintro y ⟨n, hn, hy⟩
  obtain ⟨x, rfl⟩ := h.2 y
  exact ⟨x, ⟨n, hn, h.1 _ _ (by rwa [smulMap, zeroMap])⟩, rfl⟩

def filtration (V : FilteredAbGrp) : Setoid V.ambient.Carrier where
  r := Gr0Rel V
  iseqv := ⟨fun x => by
    change V.F1 (x - x)
    rw [sub_self]
    exact V.F1_zero, fun {x y} h => by
    change V.F1 (y - x)
    rw [← neg_sub]
    exact V.F1_neg _ h, fun {x y z} h k => by
    change V.F1 (x - z)
    rw [← sub_add_sub_cancel x y z]
    exact V.F1_add _ _ h k⟩

lemma graded (W V : FilteredAbGrp) (T : StrictFilteredHom W V) (h : IsBij T.map) :
    ∃ (grMap : Gr0 W → Gr0 V),
      (∀ w, grMap (Quot.mk _ w) = Quot.mk _ (T.map.toFun w)) ∧
      (∀ x y, grMap x = grMap y → x = y) ∧ (∀ y, ∃ x, grMap x = y) := by
  refine ⟨Quot.map T.map.toFun (fun {a b} hab => ?_), fun _ => rfl, ?_, ?_⟩
  · change V.F1 (abSub V.ambient _ _)
    rw [← subMap]
    exact T.pres_F1 _ hab
  · intro x y
    induction x using Quot.ind with | mk x =>
      induction y using Quot.ind with | mk y =>
        intro e
        have e' := Quotient.exact (s := filtration V) e
        change V.F1 (abSub V.ambient (T.map.toFun x) (T.map.toFun y)) at e'
        rw [← subMap] at e'
        obtain ⟨z, hz, he⟩ := T.strict_F1 _ e'
        apply Quot.sound
        change W.F1 (abSub W.ambient x y)
        rwa [← h.1 _ _ he]
  · intro y
    induction y using Quot.ind with | mk y =>
      obtain ⟨x, rfl⟩ := h.2 y
      exact ⟨Quot.mk _ x, rfl⟩

def trivialGroup : AbGrp where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := by intros; rfl
  add_comm := by intros; rfl
  zero_add := by intros; rfl
  add_left_neg := by intros; rfl

def zeroHom (A B : AbGrp) : AbHom A B := ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm⟩
def idHom (A : AbGrp) : AbHom A A := ⟨id, fun _ _ => rfl⟩

def exampleSeq : ExpSeqMor := by
  let Z := trivialGroup
  let I := intAbGrp
  refine {
    H1Z_Y := Z, H1O_Y := I, Pic_Y := I, H2Z_Y := Z, H2O_Y := Z, H2Os_Y := Z,
    H3Z_Y := Z, H3O_Y := Z, H1Z_X := Z, H1O_X := Z, Pic_X := Z, H2Z_X := Z, H2O_X := Z,
    H2Os_X := Z, H3Z_X := Z, H3O_X := Z, y1 := zeroHom _ _, y2 := idHom _, y3 := zeroHom _ _,
    y4 := zeroHom _ _, y5 := zeroHom _ _, y6 := zeroHom _ _, y7 := zeroHom _ _,
    x1 := zeroHom _ _, x2 := zeroHom _ _, x3 := zeroHom _ _, x4 := zeroHom _ _,
    x5 := zeroHom _ _, x6 := zeroHom _ _, x7 := zeroHom _ _, fH1Z := idHom _, fH1O := zeroHom _ _,
    fPic := zeroHom _ _, fH2Z := idHom _, fH2O := idHom _, fH2Os := idHom _, fH3Z := idHom _,
    fH3O := idHom _,
    exX1 := ?_, exX2 := ?_, exX3 := ?_, exX4 := ?_, exX5 := ?_, exX6 := ?_, exY1 := ?_, exY2 := ?_, exY3 := ?_, exY4 := ?_, exY5 := ?_, exY6 := ?_,
    sq1 := ?_, sq2 := ?_, sq3 := ?_, sq4 := ?_, sq5 := ?_, sq6 := ?_, sq7 := ?_ } <;> first
    | exact ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩
    | exact ⟨fun _ => rfl, fun _ h => ⟨(), h.symm⟩⟩
    | exact ⟨fun _ => rfl, fun y _ => ⟨I.zero, by cases y; rfl⟩⟩
    | exact ⟨fun _ => rfl, fun y _ => ⟨Z.zero, by cases y; rfl⟩⟩
    | intros; rfl

lemma exampleOK : IsBij exampleSeq.fH1Z ∧ IsBij exampleSeq.fH2Z ∧ IsBij exampleSeq.fH3Z ∧
    ¬ IsInj exampleSeq.fH1O ∧ ¬ IsInj exampleSeq.fPic := by
  refine ⟨⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩, ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩,
    ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩, ?_, ?_⟩ <;>
    exact fun h => (by decide : (0 : Int) ≠ 1) (h (0 : Int) (1 : Int) rfl)

lemma divide {A B : AbGrp} (f : AbHom A B) (n : Nat) (h : IsModNBij f n) :
    HasUniqNDivKerCoker f n := by
  refine ⟨fun x hx hn => h.1 x hn hx, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := h.2.2.1 x ⟨B.zero, by rw [hx, nsmulEq]; exact nsmul_zero _⟩
    obtain ⟨z, hz, hz'⟩ := h.2.1 (f.toFun y) (by rwa [← smulMap])
    exact ⟨abSub A y z, by rw [subMap, hz', (subZero _ _).mpr rfl], by
      simp only [nsmulEq] at hz ⊢
      change n • (y - z) = n • y
      rw [nsmul_sub, hz]
      exact sub_zero _⟩
  · rintro y ⟨a, ha⟩
    obtain ⟨v, rfl⟩ := h.2.2.1 a ⟨y, ha.symm⟩
    obtain ⟨z, _, hz⟩ := h.2.1 (abSub B y (f.toFun v)) (by
      rw [smulMap] at ha
      simp only [nsmulEq] at ha ⊢
      change n • (y - f.toFun v) = 0
      rw [nsmul_sub, ha, sub_self])
    exact ⟨A.add z v, by rw [f.map_add, hz]; exact subSolve rfl⟩
  · intro y
    obtain ⟨x, w, hw⟩ := h.2.2.2 y
    exact ⟨w, x, subSolve hw.symm⟩

lemma kummer (n : Nat) (K : KummerMor n) (hu : IsBij K.fUmod) (h₁ : IsBij K.fH1mu)
    (h₂ : IsBij K.fH2mu) (hb : IsInj K.fBrTors) : IsModNBij K.fPic n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a hn ha
    obtain ⟨w, rfl⟩ := K.k1Y_surj_tors a hn
    obtain ⟨u, hu'⟩ := K.k1X_exact.2 _ (by rwa [← K.sq1b])
    obtain ⟨v, rfl⟩ := hu.2 u
    rw [← K.sq1a] at hu'
    rw [← h₁.1 _ _ hu', K.k1Y_exact.1]
  · intro a hn
    obtain ⟨w, rfl⟩ := K.k1X_surj_tors a hn
    obtain ⟨v, rfl⟩ := h₁.2 w
    exact ⟨_, K.k1Y_im_tors v, K.sq1b v⟩
  · intro a ha
    exact (K.k2Y_ker a).mp (h₂.1 _ _ (by rw [K.sq2a, (K.k2X_ker _).mpr ha, zeroMap]))
  · intro a
    obtain ⟨w, hw⟩ := h₂.2 (K.iX2.toFun a)
    obtain ⟨v, rfl⟩ := K.k2Y_exact.2 w (hb _ _ (by rw [K.sq2b, hw, K.k2X_exact.1, zeroMap]))
    exact ⟨v, (K.k2X_ker _).mp (by rw [subMap, ← K.sq2a, hw, (subZero _ _).mpr rfl])⟩

lemma intMul (n : Nat) (x : Int) : (abNsmul intAbGrp n x : Int) = (n : Int) * x := by
  induction n with
  | zero => exact (Int.zero_mul _).symm
  | succ n ih =>
    calc
      _ = Int.add (abNsmul intAbGrp n x) x := rfl
      _ = Int.add ((n : Int) * x) x := congrArg (fun t : Int => Int.add t x) ih
      _ = _ := by
        change (n : Int) * x + x = (↑(n + 1) : Int) * x
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul]

lemma bezLeft (n p : Nat) (hc : Nat.gcd n p = 1) (x y : Int)
    (h : (n : Int) * y = (p : Int) * x) :
    (n : Int) * (Nat.gcdA n p * x + Nat.gcdB n p * y) = x := by
  have bez := Nat.gcd_eq_gcd_ab n p
  rw [hc, Nat.cast_one] at bez
  linear_combination x * bez.symm - Nat.gcdB n p * h.symm

lemma bezRight (n p : Nat) (hc : Nat.gcd n p = 1) (y : Int) :
    (n : Int) * (Nat.gcdA n p * y) = y + -((p : Int) * (Nat.gcdB n p * y)) := by
  have bez := Nat.gcd_eq_gcd_ab n p
  rw [hc, Nat.cast_one] at bez
  linear_combination y * bez.symm

lemma frob (p n : Nat) (hn : n > 0) (hc : Nat.gcd n p = 1) : IsModNBij (frobPicHom p) n := by
  have nz : (n : Int) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have kill (x : Int) (h : abNsmul intAbGrp n x = intAbGrp.zero) : x = 0 :=
    (mul_eq_zero.mp ((intMul n x).symm.trans h)).resolve_left nz
  refine ⟨fun x h _ => kill x h, ?_, ?_, ?_⟩
  · intro y h
    exact ⟨(0 : Int), (intMul _ _).trans (Int.mul_zero _), (Int.mul_zero _).trans (kill y h).symm⟩
  · rintro x ⟨y, hy⟩
    exact ⟨Int.add (Int.mul (Nat.gcdA n p) x) (Int.mul (Nat.gcdB n p) y),
      (intMul _ _).trans (bezLeft n p hc x y ((intMul n y).symm.trans hy))⟩
  · intro y
    exact ⟨Int.mul (Nat.gcdB n p) y, Int.mul (Nat.gcdA n p) y,
      (intMul _ _).trans (bezRight n p hc y)⟩

lemma finMul (p : Nat) (hp : p ≥ 2) (n : Nat) (x : Fin p) :
    (abNsmul (zmodAbGrp p hp) n x).val = (n * x.val) % p := by
  induction n with
  | zero => simp [abNsmul, zmodAbGrp]
  | succ n ih =>
    change ((abNsmul (zmodAbGrp p hp) n x).val + x.val) % p = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

lemma finInj (p : Nat) (hp : p ≥ 2) (n : Nat) (hc : Nat.gcd n p = 1) :
    IsInj (⟨abNsmul (zmodAbGrp p hp) n, fun x y => by
      simp only [nsmulEq]; exact nsmul_add x y n⟩ : AbHom (zmodAbGrp p hp) (zmodAbGrp p hp)) := by
  apply zeroInj
  intro x hx
  have hm := congrArg Fin.val hx
  change (abNsmul (zmodAbGrp p hp) n x).val = 0 at hm
  have hd : p ∣ n * x.val := Nat.dvd_of_mod_eq_zero ((finMul p hp n x).symm.trans hm)
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt ((show Nat.Coprime n p from hc).symm.dvd_of_dvd_mul_left hd) x.isLt)

@[simp] lemma prodMul (A B : AbGrp) (n : Nat) (x : (prodAbGrp A B).Carrier) :
    abNsmul (prodAbGrp A B) n x = (abNsmul A n x.1, abNsmul B n x.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [abNsmul, ih]; rfl

lemma cusp (p : Nat) (hp : p ≥ 2) (n : Nat) (hc : Nat.gcd n p = 1) :
    IsModNBij (cuspPicHom p hp) n := by
  have hi : Function.Injective (fun x : Fin p => (abNsmul (zmodAbGrp p hp) n x : Fin p)) :=
    finInj p hp n hc
  have hs := Finite.surjective_of_injective hi
  have hz : abNsmul (zmodAbGrp p hp) n (zmodAbGrp p hp).zero = (zmodAbGrp p hp).zero := by
    rw [nsmulEq]; exact nsmul_zero _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ h e
    have h' := (prodMul intAbGrp (zmodAbGrp p hp) n (a, b)).symm.trans h
    exact Prod.ext e (hi ((congrArg Prod.snd h').trans hz.symm))
  · intro y hy
    exact ⟨(y, (zmodAbGrp p hp).zero),
      (prodMul intAbGrp (zmodAbGrp p hp) n _).trans (Prod.ext hy hz), rfl⟩
  · rintro ⟨a, b⟩ ⟨v, hv⟩
    obtain ⟨w, hw⟩ := hs b
    exact ⟨(v, w), (prodMul intAbGrp (zmodAbGrp p hp) n _).trans (Prod.ext hv hw)⟩
  · intro y
    refine ⟨(y, (zmodAbGrp p hp).zero), (0 : Int), ?_⟩
    change abNsmul intAbGrp n 0 = abSub intAbGrp y y
    exact ((intMul n 0).trans (Int.mul_zero _)).trans ((subZero y y).mpr rfl).symm

end OMA.P_mo_480954

open OMA.P_mo_480954

theorem OMA.solution : type_of% @OMA.S_mo_480954.main := by
  refine ⟨?_, ⟨graded, ⟨exampleSeq, exampleOK⟩⟩, ⟨divide, ?_⟩, ?_⟩
  · intro E
    refine ⟨five E.exY1 E.exY2 E.exY3 E.exX1 E.exX2 E.exX3 E.sq1 E.sq2 E.sq3 E.sq4, ?_⟩
    intro h₁ h₂ h₃ h₄
    have h := five E.exY4 E.exY5 E.exY6 E.exX4 E.exX5 E.exX6 E.sq4 E.sq5 E.sq6 E.sq7 h₁ h₂ h₃ h₄
    exact ⟨h, tors h⟩
  · intro n K h₁ h₂ h₃ h₄
    exact ⟨kummer n K h₁ h₂ h₃ h₄, divide _ _ (kummer n K h₁ h₂ h₃ h₄)⟩
  · intro p hp
    refine ⟨fun n hn hc => frob p n hn hc, ?_, fun n _ hc => cusp p hp n hc, ?_⟩
    · intro h
      obtain ⟨x, hx⟩ := h (1 : Int)
      change Int at x
      change (p : Int) * x = 1 at hx
      have hp' : (p : Int) ≥ 2 := by exact_mod_cast hp
      by_cases hpos : x ≥ 1
      · nlinarith
      · have hn : x ≤ 0 := by omega
        have hm := mul_nonpos_of_nonneg_of_nonpos (show (0 : Int) ≤ p by positivity) hn
        omega
    · intro h
      let a : Fin p := ⟨1, by omega⟩
      have e := congrArg (fun x : Int × Fin p => x.2.val) (h ((0 : Int), a) ((0 : Int), (zmodAbGrp p hp).zero) rfl)
      exact (by decide : (1 : Nat) ≠ 0) e

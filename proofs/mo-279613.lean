import OMAStatements.S_mo_279613
import Mathlib

/-!
# Proof of MO 279613: Strange modules over symmetric algebras

For every `r ≥ 1`, we construct an explicit 16-dimensional local symmetric `ℚ`-algebra `QExt4 r`
(a 4-generator quantum exterior algebra with relations `x_i^2 = 0` and `x_i x_j = q_{ij} x_j x_i`
where `q_{01} = -2`, `q_{02} = 2^r`, `q_{12} = 2`, `q_{03} = -2^{-(r+1)}`, `q_{13} = -1`,
`q_{23} = 2^{r+1}`, satisfying `∏_{j ≠ i} q_{ij} = 1` for every `i`, so the top-degree
coefficient functional `lam` is symmetric and non-degenerate) and the 8-dimensional cyclic left
module `M_r = QExt4 r ⧸ (QExt4 r · (x_0 + x_1))`.

Using the short exact syzygy sequences `0 → K_{n+1} → QExt4 r → K_n → 0` for
`K_n = QExt4 r ⧸ (QExt4 r · (x_0 + 2^n x_1))`, dimension shifting via
`Abelian.Ext.contravariant_sequence_exact₁` and `contravariant_sequence_exact₃` identifies
`Ext^n(M_r, M_r)` with `Ext^1(K_{n-1}, M_r)`, proving `Ext^r(M_r, M_r)` is nontrivial while
`Ext^n(M_r, M_r)` vanishes for every `n > r`.
-/

namespace OMA.P_mo_279613

open CategoryTheory
open OMA.S_mo_279613

/-- Basis masks for a 4-generator quantum exterior algebra. -/
abbrev Mask : Type := Fin 4 → Bool

def m0 : Mask := fun _ => false

def mTop : Mask := fun _ => true

def mOr (a b : Mask) : Mask := fun i => a i || b i

def mCompl (a : Mask) : Mask := fun i => !(a i)

def mDisj (a b : Mask) : Bool :=
  !(a 0 && b 0 || a 1 && b 1 || a 2 && b 2 || a 3 && b 3)

def mkMask (b0 b1 b2 b3 : Bool) : Mask :=
  fun i => match i.1 with
    | 0 => b0
    | 1 => b1
    | 2 => b2
    | _ => b3

@[simp] theorem mkMask_0 (b0 b1 b2 b3 : Bool) : mkMask b0 b1 b2 b3 0 = b0 := rfl
@[simp] theorem mkMask_1 (b0 b1 b2 b3 : Bool) : mkMask b0 b1 b2 b3 1 = b1 := rfl
@[simp] theorem mkMask_2 (b0 b1 b2 b3 : Bool) : mkMask b0 b1 b2 b3 2 = b2 := rfl
@[simp] theorem mkMask_3 (b0 b1 b2 b3 : Bool) : mkMask b0 b1 b2 b3 3 = b3 := rfl

@[simp] theorem mkMask_eq_iff (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    mkMask a0 a1 a2 a3 = mkMask b0 b1 b2 b3 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

def e0 : Mask := mkMask true false false false
def e1 : Mask := mkMask false true false false
def e2 : Mask := mkMask false false true false
def e3 : Mask := mkMask false false false true

theorem mask_eq_mkMask (a : Mask) : a = mkMask (a 0) (a 1) (a 2) (a 3) := by
  funext i
  fin_cases i <;> rfl

theorem mOr_assoc (a b c : Mask) : mOr (mOr a b) c = mOr a (mOr b c) := by
  funext i
  simp [mOr, Bool.or_assoc]

theorem mOr_m0_left (a : Mask) : mOr m0 a = a := by
  funext i
  simp [mOr, m0]

theorem mOr_m0_right (a : Mask) : mOr a m0 = a := by
  funext i
  simp [mOr, m0]

theorem mDisj_m0_left (a : Mask) : mDisj m0 a = true := by
  simp [mDisj, m0]

theorem mDisj_m0_right (a : Mask) : mDisj a m0 = true := by
  simp [mDisj, m0]

theorem mCompl_mCompl (a : Mask) : mCompl (mCompl a) = a := by
  funext i
  simp [mCompl]

private theorem mDisj_iff (a b : Mask) :
    mDisj a b = true ↔ ∀ i : Fin 4, ¬(a i = true ∧ b i = true) := by
  simp only [mDisj, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i ⟨ha, hb⟩
    fin_cases i <;> simp_all
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · cases h0 : a 0 <;> cases g0 : b 0 <;> [simp; simp; simp; exact (h 0 ⟨h0, g0⟩).elim]
    · cases h1 : a 1 <;> cases g1 : b 1 <;> [simp; simp; simp; exact (h 1 ⟨h1, g1⟩).elim]
    · cases h2 : a 2 <;> cases g2 : b 2 <;> [simp; simp; simp; exact (h 2 ⟨h2, g2⟩).elim]
    · cases h3 : a 3 <;> cases g3 : b 3 <;> [simp; simp; simp; exact (h 3 ⟨h3, g3⟩).elim]

theorem mDisj_and_mOr_eq_mTop_iff (a b : Mask) :
    (mDisj a b = true ∧ mOr a b = mTop) ↔ b = mCompl a := by
  rw [mDisj_iff]
  constructor
  · rintro ⟨hd, ho⟩
    funext i
    have h1 := congrFun ho i
    have h2 := hd i
    simp only [mOr, mTop, mCompl] at h1 ⊢
    cases ha : a i <;> cases hb : b i <;> simp_all
  · rintro rfl
    refine ⟨fun i => ?_, ?_⟩
    · simp only [mCompl]
      cases a i <;> simp
    · funext i
      simp [mOr, mCompl, mTop]

theorem mOr_eq_m0_iff (a b : Mask) : mOr a b = m0 ↔ a = m0 ∧ b = m0 := by
  constructor
  · intro h
    constructor <;> funext i <;> have hi := congrFun h i <;>
      simp [mOr, m0] at hi ⊢ <;> tauto
  · rintro ⟨rfl, rfl⟩
    exact mOr_m0_left m0

theorem mDisj_assoc_iff (a b c : Mask) :
    (mDisj a b = true ∧ mDisj (mOr a b) c = true) ↔
    (mDisj b c = true ∧ mDisj a (mOr b c) = true) := by
  simp only [mDisj_iff, mOr]
  constructor
  · rintro ⟨hab, habc⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h2 := habc i; cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp_all
    · have h1 := hab i; have h2 := habc i
      cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp_all
  · rintro ⟨hbc, habc⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h2 := habc i; cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp_all
    · have h1 := hbc i; have h2 := habc i
      cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp_all

/-- Degree (number of `true` entries) of a mask. -/
def mDeg (a : Mask) : ℕ :=
  (if a 0 then 1 else 0) + (if a 1 then 1 else 0) +
  (if a 2 then 1 else 0) + (if a 3 then 1 else 0)

theorem mDeg_le_four (a : Mask) : mDeg a ≤ 4 := by
  unfold mDeg
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> decide

theorem mDeg_eq_zero_iff (a : Mask) : mDeg a = 0 ↔ a = m0 := by
  constructor
  · intro h
    funext i
    unfold mDeg at h
    fin_cases i <;> cases h0 : a 0 <;> cases h1 : a 1 <;>
      cases h2 : a 2 <;> cases h3 : a 3 <;> simp_all [m0]
  · rintro rfl
    rfl

private theorem deg_bool_or (x y : Bool) (h : ¬(x = true ∧ y = true)) :
    (if x || y then (1 : ℕ) else 0) = (if x then 1 else 0) + (if y then 1 else 0) := by
  cases x <;> cases y <;> simp_all

theorem mDeg_mOr_of_disj {a b : Mask} (h : mDisj a b = true) :
    mDeg (mOr a b) = mDeg a + mDeg b := by
  have hd := (mDisj_iff a b).mp h
  unfold mDeg mOr
  rw [deg_bool_or _ _ (hd 0), deg_bool_or _ _ (hd 1),
      deg_bool_or _ _ (hd 2), deg_bool_or _ _ (hd 3)]
  omega

/-- The bicharacter cocycle for our 4-generator local symmetric quantum exterior algebra.
Parameters: `q_{01} = -2`, `q_{02} = 2^r`, `q_{12} = 2`, `q_{03} = -2^{-(r+1)}`,
`q_{13} = -1`, `q_{23} = 2^{r+1}`, and `q_{ji} = q_{ij}^{-1}` for `j > i`. -/
def cocycle (r : ℕ) (a b : Mask) : ℚ :=
  (if a 1 && b 0 then -(1 / 2 : ℚ) else 1) *
  (if a 2 && b 0 then ((2 : ℚ) ^ r)⁻¹ else 1) *
  (if a 2 && b 1 then (1 / 2 : ℚ) else 1) *
  (if a 3 && b 0 then -((2 : ℚ) ^ (r + 1)) else 1) *
  (if a 3 && b 1 then -(1 : ℚ) else 1) *
  (if a 3 && b 2 then ((2 : ℚ) ^ (r + 1))⁻¹ else 1)

theorem cocycle_m0_left (r : ℕ) (b : Mask) : cocycle r m0 b = 1 := by
  simp [cocycle, m0]

theorem cocycle_m0_right (r : ℕ) (a : Mask) : cocycle r a m0 = 1 := by
  simp [cocycle, m0]

theorem cocycle_ne_zero (r : ℕ) (a b : Mask) : cocycle r a b ≠ 0 := by
  unfold cocycle
  have h2r : ((2 : ℚ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
  have h2r1 : ((2 : ℚ) ^ (r + 1)) ≠ 0 := pow_ne_zero (r + 1) (by norm_num)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
  · split_ifs <;> norm_num
  · split_ifs <;> [exact inv_ne_zero h2r; norm_num]
  · split_ifs <;> norm_num
  · split_ifs <;> [exact neg_ne_zero.mpr h2r1; norm_num]
  · split_ifs <;> norm_num
  · split_ifs <;> [exact inv_ne_zero h2r1; norm_num]

private theorem pair_cocycle_assoc (q : ℚ) (ai bi ci aj bj cj : Bool)
    (hab_i : ¬(ai = true ∧ bi = true)) (hbc_j : ¬(bj = true ∧ cj = true)) :
    (if ai && bj then q else 1) * (if (ai || bi) && cj then q else 1) =
    (if bi && cj then q else 1) * (if ai && (bj || cj) then q else 1) := by
  cases ai <;> cases bi <;> cases ci <;> cases aj <;> cases bj <;> cases cj <;> simp_all

private theorem mul_six_comm (x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6 : ℚ) :
    (x1 * x2 * x3 * x4 * x5 * x6) * (y1 * y2 * y3 * y4 * y5 * y6) =
    (x1 * y1) * (x2 * y2) * (x3 * y3) * (x4 * y4) * (x5 * y5) * (x6 * y6) := by
  ring

theorem cocycle_assoc (r : ℕ) {a b c : Mask}
    (hab : mDisj a b = true) (hbc : mDisj b c = true) :
    cocycle r a b * cocycle r (mOr a b) c =
    cocycle r b c * cocycle r a (mOr b c) := by
  have hd_ab := (mDisj_iff a b).mp hab
  have hd_bc := (mDisj_iff b c).mp hbc
  have h10 := pair_cocycle_assoc (-(1 / 2 : ℚ)) (a 1) (b 1) (c 1) (a 0) (b 0) (c 0)
    (hd_ab 1) (hd_bc 0)
  have h20 := pair_cocycle_assoc (((2 : ℚ) ^ r)⁻¹) (a 2) (b 2) (c 2) (a 0) (b 0) (c 0)
    (hd_ab 2) (hd_bc 0)
  have h21 := pair_cocycle_assoc (1 / 2 : ℚ) (a 2) (b 2) (c 2) (a 1) (b 1) (c 1)
    (hd_ab 2) (hd_bc 1)
  have h30 := pair_cocycle_assoc (-((2 : ℚ) ^ (r + 1))) (a 3) (b 3) (c 3) (a 0) (b 0) (c 0)
    (hd_ab 3) (hd_bc 0)
  have h31 := pair_cocycle_assoc (-(1 : ℚ)) (a 3) (b 3) (c 3) (a 1) (b 1) (c 1)
    (hd_ab 3) (hd_bc 1)
  have h32 := pair_cocycle_assoc (((2 : ℚ) ^ (r + 1))⁻¹) (a 3) (b 3) (c 3) (a 2) (b 2) (c 2)
    (hd_ab 3) (hd_bc 2)
  unfold cocycle mOr
  rw [mul_six_comm, mul_six_comm, h10, h20, h21, h30, h31, h32]

theorem cocycle_compl_symm (r : ℕ) (a : Mask) :
    cocycle r a (mCompl a) = cocycle r (mCompl a) a := by
  unfold cocycle mCompl
  have h2r : ((2 : ℚ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
  have h2r1 : ((2 : ℚ) ^ (r + 1)) = 2 * (2 : ℚ) ^ r := by ring
  rw [h2r1]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;>
    first | (simp; done)
          | (simp; field_simp [h2r]; done)
          | (simp; field_simp [h2r]; ring)

/-- Our 16-dimensional local symmetric `ℚ`-algebra `QExt4 r`. -/
structure QExt4 (r : ℕ) where
  coeff : Mask → ℚ

theorem QExt4.ext {r : ℕ} {f g : QExt4 r} (h : ∀ m, f.coeff m = g.coeff m) : f = g := by
  cases f; cases g; congr; funext m; exact h m

namespace QExt4

variable {r : ℕ}

instance : Zero (QExt4 r) := ⟨⟨fun _ => 0⟩⟩
instance : One (QExt4 r) := ⟨⟨fun m => if m = m0 then 1 else 0⟩⟩
instance : Add (QExt4 r) := ⟨fun f g => ⟨fun m => f.coeff m + g.coeff m⟩⟩
instance : Neg (QExt4 r) := ⟨fun f => ⟨fun m => -f.coeff m⟩⟩
instance : Sub (QExt4 r) := ⟨fun f g => ⟨fun m => f.coeff m - g.coeff m⟩⟩
instance : SMul ℚ (QExt4 r) := ⟨fun c f => ⟨fun m => c * f.coeff m⟩⟩

instance : Mul (QExt4 r) :=
  ⟨fun f g => ⟨fun m =>
    ∑ a : Mask, ∑ b : Mask,
      if mDisj a b = true ∧ mOr a b = m then
        f.coeff a * g.coeff b * cocycle r a b
      else 0⟩⟩

@[simp] theorem zero_coeff (m : Mask) : (0 : QExt4 r).coeff m = 0 := rfl
@[simp] theorem one_coeff (m : Mask) : (1 : QExt4 r).coeff m = if m = m0 then 1 else 0 := rfl
@[simp] theorem add_coeff (f g : QExt4 r) (m : Mask) :
    (f + g).coeff m = f.coeff m + g.coeff m := rfl
@[simp] theorem neg_coeff (f : QExt4 r) (m : Mask) : (-f).coeff m = -f.coeff m := rfl
@[simp] theorem sub_coeff (f g : QExt4 r) (m : Mask) :
    (f - g).coeff m = f.coeff m - g.coeff m := rfl
@[simp] theorem smul_coeff (c : ℚ) (f : QExt4 r) (m : Mask) :
    (c • f).coeff m = c * f.coeff m := rfl

theorem mul_coeff (f g : QExt4 r) (m : Mask) :
    (f * g).coeff m =
      ∑ a : Mask, ∑ b : Mask,
        if mDisj a b = true ∧ mOr a b = m then
          f.coeff a * g.coeff b * cocycle r a b
        else 0 := rfl

instance : AddCommGroup (QExt4 r) where
  add_assoc a b c := QExt4.ext fun m => add_assoc _ _ _
  zero_add a := QExt4.ext fun m => zero_add _
  add_zero a := QExt4.ext fun m => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := QExt4.ext fun m => neg_add_cancel _
  add_comm a b := QExt4.ext fun m => add_comm _ _
  sub_eq_add_neg a b := QExt4.ext fun m => sub_eq_add_neg _ _

private theorem mul_assoc_aux (f g h : QExt4 r) : f * g * h = f * (g * h) := by
  apply QExt4.ext
  intro m
  simp only [mul_coeff]
  have hL :
      (∑ d : Mask, ∑ c : Mask,
        if mDisj d c = true ∧ mOr d c = m then
          (∑ a : Mask, ∑ b : Mask,
            if mDisj a b = true ∧ mOr a b = d then
              f.coeff a * g.coeff b * cocycle r a b
            else 0) * h.coeff c * cocycle r d c
        else 0) =
      ∑ a : Mask, ∑ b : Mask, ∑ c : Mask,
        if mDisj a b = true ∧ mDisj (mOr a b) c = true ∧ mOr (mOr a b) c = m then
          f.coeff a * g.coeff b * h.coeff c * (cocycle r a b * cocycle r (mOr a b) c)
        else 0 := by
    have step1 : ∀ d c : Mask,
        (if mDisj d c = true ∧ mOr d c = m then
          (∑ a : Mask, ∑ b : Mask,
            if mDisj a b = true ∧ mOr a b = d then
              f.coeff a * g.coeff b * cocycle r a b
            else 0) * h.coeff c * cocycle r d c
        else 0) =
        ∑ a : Mask, ∑ b : Mask,
          if mOr a b = d ∧ mDisj a b = true ∧ mDisj d c = true ∧ mOr d c = m then
            f.coeff a * g.coeff b * h.coeff c * (cocycle r a b * cocycle r d c)
          else 0 := by
      intro d c
      by_cases hdc : mDisj d c = true ∧ mOr d c = m
      · rw [if_pos hdc, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : mDisj a b = true ∧ mOr a b = d
        · rw [if_pos hab, if_pos ⟨hab.2, hab.1, hdc.1, hdc.2⟩]; ring
        · rw [if_neg hab, zero_mul, zero_mul, if_neg]
          rintro ⟨h1, h2, _, _⟩; exact hab ⟨h2, h1⟩
      · rw [if_neg hdc]
        symm
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rw [if_neg]
        rintro ⟨_, _, h3, h4⟩; exact hdc ⟨h3, h4⟩
    simp_rw [step1]
    rw [Finset.sum_comm]
    calc
      (∑ c : Mask, ∑ d : Mask, ∑ a : Mask, ∑ b : Mask,
          if mOr a b = d ∧ mDisj a b = true ∧ mDisj d c = true ∧ mOr d c = m then
            f.coeff a * g.coeff b * h.coeff c * (cocycle r a b * cocycle r d c)
          else 0)
        = ∑ c : Mask, ∑ a : Mask, ∑ b : Mask, ∑ d : Mask,
            if mOr a b = d ∧ mDisj a b = true ∧ mDisj d c = true ∧ mOr d c = m then
              f.coeff a * g.coeff b * h.coeff c * (cocycle r a b * cocycle r d c)
            else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c : Mask, ∑ a : Mask, ∑ b : Mask,
            if mDisj a b = true ∧ mDisj (mOr a b) c = true ∧ mOr (mOr a b) c = m then
              f.coeff a * g.coeff b * h.coeff c * (cocycle r a b * cocycle r (mOr a b) c)
            else 0 := by
          refine Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single (mOr a b)]
          · simp
          · intro d _ hd
            rw [if_neg]; rintro ⟨h1, _⟩; exact hd h1.symm
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hR :
      (∑ a : Mask, ∑ d : Mask,
        if mDisj a d = true ∧ mOr a d = m then
          f.coeff a * (∑ b : Mask, ∑ c : Mask,
            if mDisj b c = true ∧ mOr b c = d then
              g.coeff b * h.coeff c * cocycle r b c
            else 0) * cocycle r a d
        else 0) =
      ∑ a : Mask, ∑ b : Mask, ∑ c : Mask,
        if mDisj b c = true ∧ mDisj a (mOr b c) = true ∧ mOr a (mOr b c) = m then
          f.coeff a * g.coeff b * h.coeff c * (cocycle r b c * cocycle r a (mOr b c))
        else 0 := by
    have step1 : ∀ a d : Mask,
        (if mDisj a d = true ∧ mOr a d = m then
          f.coeff a * (∑ b : Mask, ∑ c : Mask,
            if mDisj b c = true ∧ mOr b c = d then
              g.coeff b * h.coeff c * cocycle r b c
            else 0) * cocycle r a d
        else 0) =
        ∑ b : Mask, ∑ c : Mask,
          if mOr b c = d ∧ mDisj b c = true ∧ mDisj a d = true ∧ mOr a d = m then
            f.coeff a * g.coeff b * h.coeff c * (cocycle r b c * cocycle r a d)
          else 0 := by
      intro a d
      by_cases had : mDisj a d = true ∧ mOr a d = m
      · rw [if_pos had, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hbc : mDisj b c = true ∧ mOr b c = d
        · rw [if_pos hbc, if_pos ⟨hbc.2, hbc.1, had.1, had.2⟩]; ring
        · rw [if_neg hbc, mul_zero, zero_mul, if_neg]
          rintro ⟨h1, h2, _, _⟩; exact hbc ⟨h2, h1⟩
      · rw [if_neg had]
        symm
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
        rw [if_neg]
        rintro ⟨_, _, h3, h4⟩; exact had ⟨h3, h4⟩
    simp_rw [step1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    calc
      (∑ b : Mask, ∑ d : Mask, ∑ c : Mask,
          if mOr b c = d ∧ mDisj b c = true ∧ mDisj a d = true ∧ mOr a d = m then
            f.coeff a * g.coeff b * h.coeff c * (cocycle r b c * cocycle r a d)
          else 0)
        = ∑ b : Mask, ∑ c : Mask, ∑ d : Mask,
            if mOr b c = d ∧ mDisj b c = true ∧ mDisj a d = true ∧ mOr a d = m then
              f.coeff a * g.coeff b * h.coeff c * (cocycle r b c * cocycle r a d)
            else 0 := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single (mOr b c)]
          · simp
          · intro d _ hd
            rw [if_neg]; rintro ⟨h1, _⟩; exact hd h1.symm
          · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
  by_cases hcond : mDisj a b = true ∧ mDisj (mOr a b) c = true ∧ mOr (mOr a b) c = m
  · have hcond' : mDisj b c = true ∧ mDisj a (mOr b c) = true ∧ mOr a (mOr b c) = m := by
      have hd := (mDisj_assoc_iff a b c).mp ⟨hcond.1, hcond.2.1⟩
      exact ⟨hd.1, hd.2, by rw [← mOr_assoc, hcond.2.2]⟩
    rw [if_pos hcond, if_pos hcond', cocycle_assoc r hcond.1 hcond'.1]
  · have hcond' : ¬(mDisj b c = true ∧ mDisj a (mOr b c) = true ∧ mOr a (mOr b c) = m) := by
      intro hc
      have hd := (mDisj_assoc_iff a b c).mpr ⟨hc.1, hc.2.1⟩
      exact hcond ⟨hd.1, hd.2, by rw [mOr_assoc, hc.2.2]⟩
    rw [if_neg hcond, if_neg hcond']

instance : Ring (QExt4 r) where
  mul_assoc := mul_assoc_aux
  one_mul f := by
    apply QExt4.ext; intro m
    simp only [mul_coeff, one_coeff]
    rw [Finset.sum_eq_single m0]
    · rw [Finset.sum_eq_single m]
      · simp [mDisj_m0_left, mOr_m0_left, cocycle_m0_left]
      · intro b _ hb
        rw [if_neg]; rintro ⟨_, h2⟩; rw [mOr_m0_left] at h2; exact hb h2
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  mul_one f := by
    apply QExt4.ext; intro m
    simp only [mul_coeff, one_coeff]
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single m0]
      · simp [mDisj_m0_right, mOr_m0_right, cocycle_m0_right]
      · intro b _ hb
        simp [hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b = m0
      · subst hb; rw [if_neg]; rintro ⟨_, h2⟩; rw [mOr_m0_right] at h2; exact ha h2
      · simp [hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  left_distrib f g h := by
    apply QExt4.ext; intro m
    simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  right_distrib f g h := by
    apply QExt4.ext; intro m
    simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  zero_mul f := by
    apply QExt4.ext; intro m
    simp only [mul_coeff, zero_coeff]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs <;> ring
  mul_zero f := by
    apply QExt4.ext; intro m
    simp only [mul_coeff, zero_coeff]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs <;> ring

instance : Algebra ℚ (QExt4 r) where
  algebraMap :=
    { toFun := fun c => c • (1 : QExt4 r)
      map_one' := QExt4.ext fun m => by simp
      map_mul' := fun c d => by
        apply QExt4.ext; intro m
        simp only [smul_coeff, one_coeff, mul_coeff]
        rw [Finset.sum_eq_single m0]
        · rw [Finset.sum_eq_single m0]
          · by_cases hm : m = m0
            · subst hm; simp [mDisj_m0_left, mOr_m0_left, cocycle_m0_left]
            · simp [hm, Ne.symm hm, mDisj_m0_left, mOr_m0_left]
          · intro b _ hb; simp [hb]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [ha]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      map_zero' := QExt4.ext fun m => by simp
      map_add' := fun c d => QExt4.ext fun m => by simp; split_ifs <;> ring }
  smul := (· • ·)
  commutes' c f := by
    apply QExt4.ext; intro m
    change ((c • (1 : QExt4 r)) * f).coeff m = (f * (c • (1 : QExt4 r))).coeff m
    have h1 : (c • (1 : QExt4 r)) * f = c • f := by
      apply QExt4.ext; intro n
      simp only [mul_coeff, smul_coeff, one_coeff]
      rw [Finset.sum_eq_single m0]
      · rw [Finset.sum_eq_single n]
        · simp [mDisj_m0_left, mOr_m0_left, cocycle_m0_left]
        · intro b _ hb; rw [if_neg]; rintro ⟨_, h2⟩; rw [mOr_m0_left] at h2; exact hb h2
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have h2 : f * (c • (1 : QExt4 r)) = c • f := by
      apply QExt4.ext; intro n
      simp only [mul_coeff, smul_coeff, one_coeff]
      rw [Finset.sum_eq_single n]
      · rw [Finset.sum_eq_single m0]
        · simp [mDisj_m0_right, mOr_m0_right, cocycle_m0_right]; ring
        · intro b _ hb; simp [hb]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : b = m0
        · subst hb; rw [if_neg]; rintro ⟨_, h2⟩; rw [mOr_m0_right] at h2; exact ha h2
        · simp [hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [h1, h2]
  smul_def' c f := by
    apply QExt4.ext; intro m
    change (c • f).coeff m = ((c • (1 : QExt4 r)) * f).coeff m
    simp only [mul_coeff, smul_coeff, one_coeff]
    rw [Finset.sum_eq_single m0]
    · rw [Finset.sum_eq_single m]
      · simp [mDisj_m0_left, mOr_m0_left, cocycle_m0_left]
      · intro b _ hb; rw [if_neg]; rintro ⟨_, h2⟩; rw [mOr_m0_left] at h2; exact hb h2
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Basis element `e_a` of `QExt4 r`. -/
def basis (r : ℕ) (a : Mask) : QExt4 r :=
  ⟨fun m => if m = a then 1 else 0⟩

@[simp] theorem basis_coeff (a m : Mask) :
    (basis r a).coeff m = if m = a then 1 else 0 := rfl

theorem mul_basis_coeff (f : QExt4 r) (b m : Mask) :
    (f * basis r b).coeff m =
      ∑ a : Mask,
        if mDisj a b = true ∧ mOr a b = m then
          f.coeff a * cocycle r a b
        else 0 := by
  simp only [mul_coeff, basis_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hc]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem basis_mul_coeff (a : Mask) (g : QExt4 r) (m : Mask) :
    (basis r a * g).coeff m =
      ∑ b : Mask,
        if mDisj a b = true ∧ mOr a b = m then
          g.coeff b * cocycle r a b
        else 0 := by
  simp only [mul_coeff, basis_coeff]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [hc]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem coeff_m0_mul (f g : QExt4 r) :
    (f * g).coeff m0 = f.coeff m0 * g.coeff m0 := by
  simp only [mul_coeff]
  rw [Finset.sum_eq_single m0]
  · rw [Finset.sum_eq_single m0]
    · simp [mDisj_m0_left, mOr_m0_left, cocycle_m0_left]
    · intro b _ hb
      rw [if_neg]; rintro ⟨_, h2⟩
      exact hb ((mOr_eq_m0_iff m0 b).mp h2).2
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]; rintro ⟨_, h2⟩
    exact ha ((mOr_eq_m0_iff a b).mp h2).1
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem pow_coeff_lt_zero {u : QExt4 r} (hu : u.coeff m0 = 0) :
    ∀ k : ℕ, ∀ m : Mask, mDeg m < k → (u ^ k).coeff m = 0 := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    rw [pow_succ, mul_coeff]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h : mDisj a b = true ∧ mOr a b = m
    · rw [if_pos h]
      by_cases hb : b = m0
      · subst hb; simp [hu]
      · have hdb : 1 ≤ mDeg b := by
          have : mDeg b ≠ 0 := by intro h0; exact hb ((mDeg_eq_zero_iff b).mp h0)
          omega
        have hda : mDeg a < k := by
          have hsum := mDeg_mOr_of_disj h.1
          rw [h.2] at hsum
          omega
        rw [ih a hda]; ring
    · rw [if_neg h]

theorem pow_five_eq_zero {u : QExt4 r} (hu : u.coeff m0 = 0) : u ^ 5 = 0 := by
  apply QExt4.ext; intro m
  rw [zero_coeff]
  exact pow_coeff_lt_zero hu 5 m (Nat.lt_succ_of_le (mDeg_le_four m))

/-- Linear equivalence with `Mask → ℚ`, establishing finite-dimensionality. -/
def coeffEquiv (r : ℕ) : QExt4 r ≃ₗ[ℚ] (Mask → ℚ) where
  toFun f := f.coeff
  invFun c := ⟨c⟩
  left_inv f := by cases f; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℚ (QExt4 r) :=
  (coeffEquiv r).symm.finiteDimensional

instance : Nontrivial (QExt4 r) :=
  ⟨⟨1, 0, fun h => by
    have := congrArg (fun f : QExt4 r => f.coeff m0) h
    simp at this⟩⟩

theorem isUnit_iff (f : QExt4 r) : IsUnit f ↔ f.coeff m0 ≠ 0 := by
  constructor
  · rintro ⟨⟨a, b, hab, _⟩, rfl⟩ h0
    have := congrArg (fun x : QExt4 r => x.coeff m0) hab
    rw [coeff_m0_mul, one_coeff, if_pos rfl, h0, zero_mul] at this
    norm_num at this
  · intro hc
    let c : ℚ := f.coeff m0
    let v : QExt4 r := c⁻¹ • (f - c • 1)
    have hv0 : v.coeff m0 = 0 := by
      change c⁻¹ * (f.coeff m0 - c * 1) = 0
      simp [c]
    have hv5 : v ^ 5 = 0 := pow_five_eq_zero hv0
    have hf : f = c • (1 + v) := by
      apply QExt4.ext; intro m
      have hc' : c ≠ 0 := hc
      change f.coeff m =
        c * ((1 : QExt4 r).coeff m + c⁻¹ * (f.coeff m - c * (1 : QExt4 r).coeff m))
      field_simp [hc']; ring
    let invF : QExt4 r := c⁻¹ • (1 - v + v ^ 2 - v ^ 3 + v ^ 4)
    have hL : (1 + v) * (1 - v + v ^ 2 - v ^ 3 + v ^ 4) = 1 := by
      have : (1 + v) * (1 - v + v ^ 2 - v ^ 3 + v ^ 4) = 1 + v ^ 5 := by
        noncomm_ring
      rw [this, hv5, add_zero]
    have hR : (1 - v + v ^ 2 - v ^ 3 + v ^ 4) * (1 + v) = 1 := by
      have : (1 - v + v ^ 2 - v ^ 3 + v ^ 4) * (1 + v) = 1 + v ^ 5 := by
        noncomm_ring
      rw [this, hv5, add_zero]
    refine ⟨⟨f, invF, ?_, ?_⟩, rfl⟩
    · rw [hf, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul, hL]
    · rw [hf, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, one_smul, hR]

instance : IsLocalRing (QExt4 r) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => by
    by_cases h : f.coeff m0 = 0
    · right
      rw [isUnit_iff, sub_coeff, one_coeff, if_pos rfl, h, sub_zero]
      exact one_ne_zero
    · left
      exact (isUnit_iff f).mpr h

theorem isSymmetric (r : ℕ) : IsSymmetricAlgebra ℚ (QExt4 r) := by
  let lam : QExt4 r →ₗ[ℚ] ℚ :=
    { toFun := fun f => f.coeff mTop
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨lam, ?_, ?_⟩
  · intro f g
    change (f * g).coeff mTop = (g * f).coeff mTop
    simp only [mul_coeff]
    have hsimp : ∀ x y : QExt4 r,
        (∑ a : Mask, ∑ b : Mask,
          if mDisj a b = true ∧ mOr a b = mTop then
            x.coeff a * y.coeff b * cocycle r a b
          else 0) =
        ∑ a : Mask, x.coeff a * y.coeff (mCompl a) * cocycle r a (mCompl a) := by
      intro x y
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (mCompl a)]
      · rw [if_pos ((mDisj_and_mOr_eq_mTop_iff a (mCompl a)).mpr rfl)]
      · intro b _ hb
        rw [if_neg]; intro h
        exact hb ((mDisj_and_mOr_eq_mTop_iff a b).mp h)
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hsimp f g, hsimp g f]
    let complEquiv : Mask ≃ Mask :=
      { toFun := mCompl
        invFun := mCompl
        left_inv := mCompl_mCompl
        right_inv := mCompl_mCompl }
    refine Fintype.sum_equiv complEquiv _ _ fun a => ?_
    change f.coeff a * g.coeff (mCompl a) * cocycle r a (mCompl a) =
      g.coeff (mCompl a) * f.coeff (mCompl (mCompl a)) * cocycle r (mCompl a) (mCompl (mCompl a))
    rw [mCompl_mCompl, cocycle_compl_symm r a]
    ring
  · intro f hf
    apply QExt4.ext; intro a
    have h0 := hf (basis r (mCompl a))
    change (f * basis r (mCompl a)).coeff mTop = 0 at h0
    rw [mul_basis_coeff] at h0
    rw [Finset.sum_eq_single a] at h0
    · rw [if_pos ((mDisj_and_mOr_eq_mTop_iff a (mCompl a)).mpr rfl)] at h0
      exact (mul_eq_zero.mp h0).resolve_right (cocycle_ne_zero r a (mCompl a))
    · intro c _ hc
      rw [if_neg]; intro h
      have h1 := (mDisj_and_mOr_eq_mTop_iff c (mCompl a)).mp h
      have h2 := congrArg mCompl h1
      simp only [mCompl_mCompl] at h2
      exact hc h2.symm
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact cocycle values `p0` and `p1` for moving `(false, false, b2, b3)` past `e0` and `e1`. -/
def p0 (r : ℕ) (b2 b3 : Bool) : ℚ :=
  cocycle r (mkMask false false b2 b3) e0

def p1 (r : ℕ) (b2 b3 : Bool) : ℚ :=
  cocycle r (mkMask false false b2 b3) e1

def rho (r : ℕ) (b2 b3 : Bool) : ℚ :=
  p1 r b2 b3 / p0 r b2 b3

theorem p0_ne_zero (r : ℕ) (b2 b3 : Bool) : p0 r b2 b3 ≠ 0 :=
  cocycle_ne_zero r _ _

theorem p1_ne_zero (r : ℕ) (b2 b3 : Bool) : p1 r b2 b3 ≠ 0 :=
  cocycle_ne_zero r _ _

theorem rho_values (r : ℕ) (hr : 1 ≤ r) :
    rho r false false = 1 ∧
    rho r true false = (2 : ℚ) ^ (r - 1) ∧
    rho r false true = ((2 : ℚ) ^ (r + 1))⁻¹ ∧
    rho r true true = (1 / 4 : ℚ) := by
  have h2r : ((2 : ℚ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
  have hpow : (2 : ℚ) ^ r = 2 * (2 : ℚ) ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    ring
  have hpow1 : (2 : ℚ) ^ (r + 1) = 2 * (2 : ℚ) ^ r := by rw [pow_succ]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rho, p0, p1, cocycle, e0, e1]
  · simp only [rho, p0, p1, cocycle, e0, e1, mkMask_0, mkMask_1, mkMask_2, mkMask_3]
    have h2rm1 : ((2 : ℚ) ^ (r - 1)) ≠ 0 := pow_ne_zero (r - 1) (by norm_num)
    simp [hpow]
    field_simp [h2rm1]
  · simp only [rho, p0, p1, cocycle, e0, e1, mkMask_0, mkMask_1, mkMask_2, mkMask_3]
    have h2r1 : ((2 : ℚ) ^ (r + 1)) ≠ 0 := pow_ne_zero (r + 1) (by norm_num)
    simp
  · simp only [rho, p0, p1, cocycle, e0, e1, mkMask_0, mkMask_1, mkMask_2, mkMask_3]
    simp [hpow1]
    field_simp [h2r]; ring

/-- The family of elements `w_a = x_0 + a x_1`. -/
def wa (r : ℕ) (a : ℚ) : QExt4 r :=
  basis r e0 + a • basis r e1

/-- The syzygy elements `w_n = x_0 + 2^n x_1`. -/
def wn (r n : ℕ) : QExt4 r :=
  wa r ((2 : ℚ) ^ n)

private theorem mul_e0_coeff (u : QExt4 r) (b0 b1 b2 b3 : Bool) :
    (u * basis r e0).coeff (mkMask b0 b1 b2 b3) =
      if b0 then
        u.coeff (mkMask false b1 b2 b3) *
          (if b1 then -(1 / 2 : ℚ) else 1) * p0 r b2 b3
      else 0 := by
  rw [mul_basis_coeff]
  by_cases hb0 : b0
  · subst hb0
    rw [if_pos rfl, Finset.sum_eq_single (mkMask false b1 b2 b3)]
    · have hcond : mDisj (mkMask false b1 b2 b3) e0 = true ∧
          mOr (mkMask false b1 b2 b3) e0 = mkMask true b1 b2 b3 := by
        constructor
        · simp [mDisj, mkMask, e0]
        · funext i; fin_cases i <;> simp [mOr, mkMask, e0]
      rw [if_pos hcond]
      have hc : cocycle r (mkMask false b1 b2 b3) e0 =
          (if b1 then -(1 / 2 : ℚ) else 1) * p0 r b2 b3 := by
        simp only [p0, cocycle, e0, mkMask_0, mkMask_1, mkMask_2, mkMask_3]
        cases b1
        · simp
        · simp; ring
      rw [hc]; ring
    · intro a _ ha
      rw [if_neg]; rintro ⟨hd, ho⟩
      apply ha
      funext i
      have h1 := congrFun ho i
      fin_cases i
      · have h0 := (mDisj_iff a e0).mp hd 0
        simp only [e0, mkMask_0] at h0 ⊢
        cases ha0 : a 0 <;> simp_all
      · simpa [mOr, e0] using h1
      · simpa [mOr, e0] using h1
      · simpa [mOr, e0] using h1
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [if_neg hb0]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]; rintro ⟨_, ho⟩
    have h1 := congrFun ho 0
    simp [mOr, e0, hb0] at h1

private theorem mul_e1_coeff (u : QExt4 r) (b0 b1 b2 b3 : Bool) :
    (u * basis r e1).coeff (mkMask b0 b1 b2 b3) =
      if b1 then
        u.coeff (mkMask b0 false b2 b3) * p1 r b2 b3
      else 0 := by
  rw [mul_basis_coeff]
  by_cases hb1 : b1
  · subst hb1
    rw [if_pos rfl, Finset.sum_eq_single (mkMask b0 false b2 b3)]
    · have hcond : mDisj (mkMask b0 false b2 b3) e1 = true ∧
          mOr (mkMask b0 false b2 b3) e1 = mkMask b0 true b2 b3 := by
        constructor
        · simp [mDisj, e1]
        · funext i; fin_cases i <;> simp [mOr, e1]
      rw [if_pos hcond]
      have hc : cocycle r (mkMask b0 false b2 b3) e1 = p1 r b2 b3 := by
        simp [p1, cocycle, e1]
      rw [hc]
    · intro a _ ha
      rw [if_neg]; rintro ⟨hd, ho⟩
      apply ha
      funext i
      have h1 := congrFun ho i
      fin_cases i
      · simpa [mOr, e1] using h1
      · have h0 := (mDisj_iff a e1).mp hd 1
        simp only [e1, mkMask_1] at h0 ⊢
        cases ha1 : a 1 <;> simp_all
      · simpa [mOr, e1] using h1
      · simpa [mOr, e1] using h1
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [if_neg hb1]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]; rintro ⟨_, ho⟩
    have h1 := congrFun ho 1
    simp [mOr, e1, hb1] at h1

theorem mul_wa_coeff (u : QExt4 r) (a : ℚ) (b0 b1 b2 b3 : Bool) :
    (u * wa r a).coeff (mkMask b0 b1 b2 b3) =
      (if b0 then u.coeff (mkMask false b1 b2 b3) *
          (if b1 then -(1 / 2 : ℚ) else 1) * p0 r b2 b3 else 0) +
      a * (if b1 then u.coeff (mkMask b0 false b2 b3) * p1 r b2 b3 else 0) := by
  have : u * wa r a = u * basis r e0 + a • (u * basis r e1) := by
    unfold wa
    rw [mul_add, Algebra.mul_smul_comm]
  rw [this, add_coeff, smul_coeff, mul_e0_coeff, mul_e1_coeff]

theorem wa_mul_wa_eq_zero (r : ℕ) (a : ℚ) : wa r (2 * a) * wa r a = 0 := by
  apply QExt4.ext; intro m
  rw [mask_eq_mkMask m, mul_wa_coeff, zero_coeff]
  cases m 0 <;> cases m 1 <;> cases m 2 <;> cases m 3 <;>
    first | (simp [wa, basis_coeff, e0, e1, p0, p1, cocycle]; done)
          | (simp [wa, basis_coeff, e0, e1, p0, p1, cocycle]; ring)

theorem wn_succ_mul_wn (r n : ℕ) : wn r (n + 1) * wn r n = 0 := by
  have : wn r (n + 1) = wa r (2 * (2 : ℚ) ^ n) := by
    unfold wn; rw [pow_succ, mul_comm]
  rw [this, wn]
  exact wa_mul_wa_eq_zero r ((2 : ℚ) ^ n)

/-- Closed-form exactness witness for right multiplication by `wa r a` (`a ≠ 0`). -/
theorem exact_right_mul_wa {a : ℚ} (ha : a ≠ 0) {u : QExt4 r} (hu : u * wa r a = 0) :
    ∃ v : QExt4 r, v * wa r (2 * a) = u := by
  let v : QExt4 r :=
    ⟨fun m =>
      match m 0, m 1 with
      | false, false => u.coeff (mkMask true false (m 2) (m 3)) / p0 r (m 2) (m 3)
      | true, false =>
          u.coeff (mkMask true true (m 2) (m 3)) / (2 * a * p1 r (m 2) (m 3))
      | _, true => 0⟩
  refine ⟨v, ?_⟩
  apply QExt4.ext; intro m
  rw [mask_eq_mkMask m, mul_wa_coeff]
  have h10 := congrArg (fun f : QExt4 r => f.coeff (mkMask true false (m 2) (m 3))) hu
  have h11 := congrArg (fun f : QExt4 r => f.coeff (mkMask true true (m 2) (m 3))) hu
  rw [mul_wa_coeff, zero_coeff] at h10 h11
  simp only [Bool.false_eq_true, ite_true, ite_false, mul_one, mul_zero, add_zero] at h10 h11
  have hp0 := p0_ne_zero r (m 2) (m 3)
  have hp1 := p1_ne_zero r (m 2) (m 3)
  have hu00 : u.coeff (mkMask false false (m 2) (m 3)) = 0 :=
    (mul_eq_zero.mp h10).resolve_right hp0
  cases hm0 : m 0 <;> cases hm1 : m 1
  · simp [hu00]
  · simp only [v, mkMask_0, mkMask_1, mkMask_2, mkMask_3, Bool.false_eq_true,
      ite_true, ite_false, zero_add]
    have hEq : u.coeff (mkMask false true (m 2) (m 3)) * p0 r (m 2) (m 3) =
        2 * a * u.coeff (mkMask true false (m 2) (m 3)) * p1 r (m 2) (m 3) := by
      linarith
    field_simp [hp0]
    linarith
  · simp only [v, mkMask_0, mkMask_1, mkMask_2, mkMask_3, Bool.false_eq_true,
      ite_true, ite_false, mul_one, mul_zero, add_zero]
    field_simp [hp0]
  · simp only [v, mkMask_0, mkMask_1, mkMask_2, mkMask_3, ite_true, zero_mul, zero_add]
    field_simp [ha, hp1]

private theorem e0_mul_coeff (u : QExt4 r) (b2 b3 : Bool) :
    (basis r e0 * u).coeff (mkMask false false b2 b3) = 0 ∧
    (basis r e0 * u).coeff (mkMask true false b2 b3) =
      u.coeff (mkMask false false b2 b3) ∧
    (basis r e0 * u).coeff (mkMask false true b2 b3) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [basis_mul_coeff]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]; rintro ⟨_, ho⟩
    have := congrFun ho 0; simp [mOr, e0] at this
  · rw [basis_mul_coeff, Finset.sum_eq_single (mkMask false false b2 b3)]
    · have hcond : mDisj e0 (mkMask false false b2 b3) = true ∧
          mOr e0 (mkMask false false b2 b3) = mkMask true false b2 b3 := by
        constructor
        · simp [mDisj, e0]
        · funext i; fin_cases i <;> simp [mOr, e0]
      rw [if_pos hcond]
      have hc : cocycle r e0 (mkMask false false b2 b3) = 1 := by
        simp [cocycle, e0]
      rw [hc, mul_one]
    · intro b _ hb
      rw [if_neg]; rintro ⟨hd, ho⟩
      apply hb; funext i
      have h1 := congrFun ho i
      fin_cases i
      · have h0 := (mDisj_iff e0 b).mp hd 0
        simp only [e0, mkMask_0] at h0 ⊢
        cases hb0 : b 0 <;> simp_all
      · simpa [mOr, e0] using h1
      · simpa [mOr, e0] using h1
      · simpa [mOr, e0] using h1
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [basis_mul_coeff]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]; rintro ⟨_, ho⟩
    have := congrFun ho 0; simp [mOr, e0] at this

private theorem e1_mul_coeff (u : QExt4 r) (b2 b3 : Bool) :
    (basis r e1 * u).coeff (mkMask false false b2 b3) = 0 ∧
    (basis r e1 * u).coeff (mkMask true false b2 b3) = 0 ∧
    (basis r e1 * u).coeff (mkMask false true b2 b3) =
      u.coeff (mkMask false false b2 b3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [basis_mul_coeff]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]; rintro ⟨_, ho⟩
    have := congrFun ho 1; simp [mOr, e1] at this
  · rw [basis_mul_coeff]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]; rintro ⟨_, ho⟩
    have := congrFun ho 1; simp [mOr, e1] at this
  · rw [basis_mul_coeff, Finset.sum_eq_single (mkMask false false b2 b3)]
    · have hcond : mDisj e1 (mkMask false false b2 b3) = true ∧
          mOr e1 (mkMask false false b2 b3) = mkMask false true b2 b3 := by
        constructor
        · simp [mDisj, e1]
        · funext i; fin_cases i <;> simp [mOr, e1]
      rw [if_pos hcond]
      have hc : cocycle r e1 (mkMask false false b2 b3) = 1 := by
        simp [cocycle, e1]
      rw [hc, mul_one]
    · intro b _ hb
      rw [if_neg]; rintro ⟨hd, ho⟩
      apply hb; funext i
      have h1 := congrFun ho i
      fin_cases i
      · simpa [mOr, e1] using h1
      · have h0 := (mDisj_iff e1 b).mp hd 1
        simp only [e1, mkMask_1] at h0 ⊢
        cases hb1 : b 1 <;> simp_all
      · simpa [mOr, e1] using h1
      · simpa [mOr, e1] using h1
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Invariant coordinates on the 8-dimensional quotient `M_r = QExt4 r ⧸ span {w_0}`. -/
def eval0 (u : QExt4 r) (b2 b3 : Bool) : ℚ :=
  u.coeff (mkMask false false b2 b3)

def eval1 (u : QExt4 r) (b2 b3 : Bool) : ℚ :=
  u.coeff (mkMask false true b2 b3) -
    rho r b2 b3 * u.coeff (mkMask true false b2 b3)

theorem eval0_sub (u v : QExt4 r) (b2 b3 : Bool) :
    eval0 (u - v) b2 b3 = eval0 u b2 b3 - eval0 v b2 b3 := rfl

theorem eval1_sub (u v : QExt4 r) (b2 b3 : Bool) :
    eval1 (u - v) b2 b3 = eval1 u b2 b3 - eval1 v b2 b3 := by
  simp only [eval1, sub_coeff]; ring

theorem eval_mul_w0 (v : QExt4 r) (b2 b3 : Bool) :
    eval0 (v * wn r 0) b2 b3 = 0 ∧ eval1 (v * wn r 0) b2 b3 = 0 := by
  have hp0 := p0_ne_zero r b2 b3
  constructor
  · simp [eval0, wn, mul_wa_coeff]
  · simp only [eval1, wn, pow_zero, mul_wa_coeff, rho, Bool.false_eq_true, ite_true, ite_false,
      one_mul, mul_one, mul_zero, zero_add, add_zero]
    field_simp [hp0]
    ring

theorem mem_span_w0_iff (u : QExt4 r) :
    u ∈ Submodule.span (QExt4 r) {wn r 0} ↔
      (∀ b2 b3 : Bool, eval0 u b2 b3 = 0 ∧ eval1 u b2 b3 = 0) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨v, rfl⟩ b2 b3
    exact eval_mul_w0 v b2 b3
  · intro h
    let v : QExt4 r :=
      ⟨fun m =>
        match m 0, m 1 with
        | false, false => u.coeff (mkMask true false (m 2) (m 3)) / p0 r (m 2) (m 3)
        | true, false => u.coeff (mkMask true true (m 2) (m 3)) / p1 r (m 2) (m 3)
        | _, true => 0⟩
    refine ⟨v, ?_⟩
    show v * wn r 0 = u
    apply QExt4.ext; intro m
    rw [mask_eq_mkMask m, wn, pow_zero, mul_wa_coeff]
    have hp0 := p0_ne_zero r (m 2) (m 3)
    have hp1 := p1_ne_zero r (m 2) (m 3)
    have ⟨h0, h1⟩ := h (m 2) (m 3)
    simp only [eval0, eval1, rho] at h0 h1
    cases hm0 : m 0 <;> cases hm1 : m 1
    · simp [h0]
    · simp only [v, mkMask_0, mkMask_1, mkMask_2, mkMask_3, Bool.false_eq_true,
        ite_true, ite_false, one_mul, zero_add]
      field_simp [hp0] at h1 ⊢
      linarith
    · simp only [v, mkMask_0, mkMask_1, mkMask_2, mkMask_3, Bool.false_eq_true,
        ite_true, ite_false, mul_one, mul_zero, add_zero]
      field_simp [hp0]
    · simp only [v, mkMask_0, mkMask_1, mkMask_2, mkMask_3, ite_true, zero_mul, one_mul, zero_add]
      field_simp [hp1]

theorem eval_wn_mul (n : ℕ) (u : QExt4 r) (b2 b3 : Bool) :
    eval0 (wn r n * u) b2 b3 = 0 ∧
    eval1 (wn r n * u) b2 b3 = ((2 : ℚ) ^ n - rho r b2 b3) * eval0 u b2 b3 := by
  have hmul : wn r n * u = basis r e0 * u + ((2 : ℚ) ^ n) • (basis r e1 * u) := by
    unfold wn wa
    rw [add_mul, Algebra.smul_mul_assoc]
  have ⟨a0, a1, a2⟩ := e0_mul_coeff (r := r) u b2 b3
  have ⟨c0, c1, c2⟩ := e1_mul_coeff (r := r) u b2 b3
  constructor
  · simp [eval0, hmul, a0, c0]
  · simp only [eval1, eval0, hmul, add_coeff, smul_coeff, a1, a2, c1, c2]
    ring

theorem pow_two_gt_rho {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) (b2 b3 : Bool) :
    rho r b2 b3 < (2 : ℚ) ^ n := by
  have ⟨hff, htf, hft, htt⟩ := rho_values r hr
  have h1 : (1 : ℚ) < (2 : ℚ) ^ n := by
    have : (1 : ℚ) < (2 : ℚ) ^ 1 := by norm_num
    exact lt_of_lt_of_le this (pow_le_pow_right₀ (by norm_num) (le_trans hr hn))
  cases b2 <;> cases b3
  · rw [hff]; exact h1
  · rw [hft]
    have hpos : (1 : ℚ) ≤ (2 : ℚ) ^ (r + 1) := one_le_pow₀ (by norm_num)
    have hinv : ((2 : ℚ) ^ (r + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpos
    exact lt_of_le_of_lt hinv h1
  · rw [htf]
    have hlt : r - 1 < n := by omega
    exact pow_lt_pow_right₀ (by norm_num) hlt
  · rw [htt]
    linarith

end QExt4

section Homological

open QExt4

/-- The rank-1 free left `QExt4 r`-module object in `ModuleCat.{0} (QExt4 r)`. -/
abbrev Aobj (r : ℕ) : ModuleCat.{0} (QExt4 r) :=
  ModuleCat.of (QExt4 r) (QExt4 r)

/-- The cyclic syzygy module `K_n = QExt4 r / (QExt4 r · w_n)`. -/
abbrev Kobj (r n : ℕ) : ModuleCat.{0} (QExt4 r) :=
  ModuleCat.of (QExt4 r) (QExt4 r ⧸ Submodule.span (QExt4 r) {wn r n})

instance Aobj_projective (r : ℕ) : Projective (Aobj r) :=
  ModuleCat.projective_of_free (Module.Basis.singleton Unit (QExt4 r))

/-- Right multiplication by `w_n` as a left `QExt4 r`-linear map. -/
def rightMulWn (r n : ℕ) : QExt4 r →ₗ[QExt4 r] QExt4 r where
  toFun u := u * wn r n
  map_add' u v := add_mul u v (wn r n)
  map_smul' a u := mul_assoc a u (wn r n)

/-- The inclusion `K_{n+1} ⟶ A_r` induced by right multiplication by `w_n`. -/
def iotaWn (r n : ℕ) : Kobj r (n + 1) ⟶ Aobj r :=
  ModuleCat.ofHom <|
    Submodule.liftQ (Submodule.span (QExt4 r) {wn r (n + 1)}) (rightMulWn r n) <| by
      intro x hx
      rw [LinearMap.mem_ker]
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨v, rfl⟩
      show v * wn r (n + 1) * wn r n = 0
      rw [mul_assoc, wn_succ_mul_wn, mul_zero]

/-- The canonical projection `A_r ⟶ K_n`. -/
def piWn (r n : ℕ) : Aobj r ⟶ Kobj r n :=
  ModuleCat.ofHom (Submodule.mkQ (Submodule.span (QExt4 r) {wn r n}))

/-- The short exact sequence `0 → K_{n+1} → A_r → K_n → 0`. -/
abbrev syzygySC (r n : ℕ) : ShortComplex (ModuleCat.{0} (QExt4 r)) :=
  ShortComplex.mk (iotaWn r n) (piWn r n) <| by
    ext
    change Submodule.mkQ (Submodule.span (QExt4 r) {wn r n}) (1 * wn r n) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ⟨1, rfl⟩

theorem syzygySC_shortExact (r n : ℕ) : (syzygySC r n).ShortExact := by
  have hmono : Mono (syzygySC r n).f := by
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    have hsub : ConcreteCategory.hom (iotaWn r n) (x - y) = 0 := by
      change (ConcreteCategory.hom (iotaWn r n)) x = (ConcreteCategory.hom (iotaWn r n)) y at hxy
      rw [map_sub, hxy, sub_self]
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    obtain ⟨u, hu⟩ := Submodule.mkQ_surjective (Submodule.span (QExt4 r) {wn r (n + 1)}) (x - y)
    rw [← hu] at hsub ⊢
    change u * wn r n = 0 at hsub
    have h2n : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    obtain ⟨v, hv⟩ := exact_right_mul_wa h2n hsub
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    refine ⟨v, ?_⟩
    show v * wn r (n + 1) = u
    have hwn : wn r (n + 1) = wa r (2 * (2 : ℚ) ^ n) := by
      unfold wn; rw [pow_succ, mul_comm]
    rw [hwn, hv]
  have hepi : Epi (syzygySC r n).g := by
    rw [ModuleCat.epi_iff_surjective]
    exact Submodule.mkQ_surjective _
  have hexact : (syzygySC r n).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change (Submodule.Quotient.mk x : Kobj r n) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨u, rfl⟩
    exact ⟨Submodule.Quotient.mk u, rfl⟩
  exact ShortComplex.ShortExact.mk hexact

theorem ext_shift_bijective (r n : ℕ) (Y : ModuleCat.{0} (QExt4 r)) (k : ℕ) (hk : 1 ≤ k) :
    letI : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
    Function.Bijective
      (fun x : Abelian.Ext (Kobj r (n + 1)) Y k =>
        (syzygySC_shortExact r n).extClass.comp x (Nat.add_comm 1 k)) := by
  let _ : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
  have hS := syzygySC_shortExact r n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  let φ : Abelian.Ext (Kobj r (n + 1)) Y (m + 1) →+ Abelian.Ext (Kobj r n) Y (m + 1 + 1) :=
    hS.extClass.precomp Y (Nat.add_comm 1 (m + 1))
  constructor
  · intro x y hxy
    have hdiff : φ (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    obtain ⟨x₂, hx₂⟩ :=
      Abelian.Ext.contravariant_sequence_exact₁ hS Y (x - y) (Nat.add_comm 1 (m + 1)) hdiff
    have hx₂0 : x₂ = 0 := Abelian.Ext.eq_zero_of_projective x₂
    rw [hx₂0, Abelian.Ext.comp_zero] at hx₂
    exact sub_eq_zero.mp hx₂.symm
  · intro x₃
    have hg0 : (Abelian.Ext.mk₀ (syzygySC r n).g).comp x₃ (zero_add _) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    exact Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃ hg0 (Nat.add_comm 1 (m + 1))

theorem ext_shift_to_one (r : ℕ) (Y : ModuleCat.{0} (QExt4 r)) :
    ∀ k n : ℕ, 1 ≤ k →
      letI : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
      Nonempty (Abelian.Ext (Kobj r (n + k - 1)) Y 1 ≃ Abelian.Ext (Kobj r n) Y k) := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro n _
    let _ : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
    cases k with
    | zero =>
      have : n + 1 - 1 = n := by omega
      rw [this]
      exact ⟨Equiv.refl _⟩
    | succ k' =>
      obtain ⟨e1⟩ := ih (n + 1) (by omega)
      have hbij := ext_shift_bijective r n Y (k' + 1) (by omega)
      have hidx : n + (k' + 1 + 1) - 1 = (n + 1) + (k' + 1) - 1 := by omega
      rw [hidx]
      exact ⟨e1.trans (Equiv.ofBijective _ hbij)⟩

/-- Helper: in the contravariant Ext exact sequence, `extClass ∘ mk₀ S.f = 0`. -/
theorem extClass_comp_mk0_f_comp {r n : ℕ} (Y : ModuleCat.{0} (QExt4 r))
    (h : Aobj r ⟶ Y) :
    letI : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
    (syzygySC_shortExact r n).extClass.comp
      ((Abelian.Ext.mk₀ (syzygySC r n).f).comp (Abelian.Ext.mk₀ h) (zero_add 0)) rfl = 0 := by
  let _ : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
  have hS := syzygySC_shortExact r n
  have hex := Abelian.Ext.contravariantSequence_exact hS Y 0 1 rfl
  have hc := hex.toIsComplex
  have hzero := hc.zero 1 (by omega)
  have hm12 : (Abelian.Ext.contravariantSequence hS Y 0 1 rfl).map' 1 2 =
      AddCommGrpCat.ofHom ((Abelian.Ext.mk₀ (iotaWn r n)).precomp Y (zero_add 0)) := rfl
  have hm23 : (Abelian.Ext.contravariantSequence hS Y 0 1 rfl).map' 2 3 =
      AddCommGrpCat.ofHom (hS.extClass.precomp Y rfl) := rfl
  rw [hm12, hm23] at hzero
  have happ := congrArg (fun f : AddCommGrpCat.of (Abelian.Ext (Aobj r) Y 0) ⟶
      AddCommGrpCat.of (Abelian.Ext (Kobj r n) Y 1) => f (Abelian.Ext.mk₀ h)) hzero
  exact happ

theorem ext1_nontrivial_of_not_factor {r n : ℕ} {Y : ModuleCat.{0} (QExt4 r)}
    (g : Kobj r (n + 1) ⟶ Y) (hg : ∀ h : Aobj r ⟶ Y, iotaWn r n ≫ h ≠ g) :
    letI : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
    Nontrivial (Abelian.Ext (Kobj r n) Y 1) := by
  let _ : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
  have hS := syzygySC_shortExact r n
  refine ⟨⟨hS.extClass.comp (Abelian.Ext.mk₀ g) rfl, 0, fun h0 => ?_⟩⟩
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y (Abelian.Ext.mk₀ g) rfl h0
  obtain ⟨h, rfl⟩ := (Abelian.Ext.mk₀_bijective (Aobj r) Y).2 x₂
  rw [Abelian.Ext.mk₀_comp_mk₀] at hx₂
  exact hg h ((Abelian.Ext.mk₀_bijective (Kobj r (n + 1)) Y).1 hx₂)

theorem ext1_subsingleton_of_factor {r n : ℕ} {Y : ModuleCat.{0} (QExt4 r)}
    (hfac : ∀ g : Kobj r (n + 1) ⟶ Y, ∃ h : Aobj r ⟶ Y, iotaWn r n ≫ h = g) :
    letI : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
    Subsingleton (Abelian.Ext (Kobj r n) Y 1) := by
  let _ : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
  have hS := syzygySC_shortExact r n
  refine subsingleton_iff.mpr fun a b => ?_
  suffices hzero : ∀ x : Abelian.Ext (Kobj r n) Y 1, x = 0 by
    rw [hzero a, hzero b]
  intro x
  have hg0 : (Abelian.Ext.mk₀ (syzygySC r n).g).comp x (zero_add 1) = 0 :=
    Abelian.Ext.eq_zero_of_projective _
  obtain ⟨x₁, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y x hg0 (n₀ := 0) rfl
  obtain ⟨g, rfl⟩ := (Abelian.Ext.mk₀_bijective (Kobj r (n + 1)) Y).2 x₁
  obtain ⟨h, rfl⟩ := hfac g
  rw [← Abelian.Ext.mk₀_comp_mk₀]
  exact extClass_comp_mk0_f_comp Y h

theorem M_finite (r : ℕ) : Module.Finite (QExt4 r) (Kobj r 0) :=
  Module.Finite.of_surjective (Submodule.mkQ (Submodule.span (QExt4 r) {wn r 0}))
    (Submodule.mkQ_surjective _)

theorem M_indecomposable (r : ℕ) : Indecomposable (Kobj r 0) := by
  constructor
  · intro hzero
    have hid : 𝟙 (Kobj r 0) = 0 := (Limits.IsZero.iff_id_eq_zero _).mp hzero
    have h1 : (Submodule.Quotient.mk (1 : QExt4 r) : Kobj r 0) = 0 := by
      have happ := congrArg (fun f : Kobj r 0 ⟶ Kobj r 0 =>
        ConcreteCategory.hom f (Submodule.Quotient.mk (1 : QExt4 r))) hid
      simpa using happ
    rw [Submodule.Quotient.mk_eq_zero, mem_span_w0_iff] at h1
    have h0 := (h1 false false).1
    have hm0 : mkMask false false false false = m0 := by
      funext i; fin_cases i <;> rfl
    simp [eval0, hm0] at h0
  · intro Y Z iso
    let e : Kobj r 0 ⟶ Kobj r 0 := iso.hom ≫ Limits.biprod.fst ≫ Limits.biprod.inl ≫ iso.inv
    have hidem : e ≫ e = e := by
      simp only [e, Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inl_fst_assoc]
    obtain ⟨u, hu⟩ := Submodule.mkQ_surjective (Submodule.span (QExt4 r) {wn r 0})
      (ConcreteCategory.hom e (Submodule.Quotient.mk (1 : QExt4 r)))
    have he_mk : ∀ x : QExt4 r,
        ConcreteCategory.hom e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x * u) := by
      intro x
      have hx : (Submodule.Quotient.mk x : Kobj r 0) = x • Submodule.Quotient.mk 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [hx, map_smul, ← hu, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul]
    have he_pow : ∀ k : ℕ, 1 ≤ k →
        ConcreteCategory.hom e (Submodule.Quotient.mk (1 : QExt4 r)) =
          Submodule.Quotient.mk (u ^ k) := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
      induction m with
      | zero => rw [pow_one, he_mk 1, one_mul]
      | succ m ih =>
        have hstep : ConcreteCategory.hom (e ≫ e) (Submodule.Quotient.mk (1 : QExt4 r)) =
            ConcreteCategory.hom e (Submodule.Quotient.mk (1 : QExt4 r)) := by
          rw [hidem]
        change ConcreteCategory.hom e
            (ConcreteCategory.hom e (Submodule.Quotient.mk (1 : QExt4 r))) = _ at hstep
        rw [ih (by omega), he_mk] at hstep
        rw [pow_succ]
        exact (ih (by omega)).trans hstep.symm
    have hu2 : (Submodule.Quotient.mk (u * u) : Kobj r 0) = Submodule.Quotient.mk u := by
      have h2 := he_pow 2 (by omega)
      have h1 := he_pow 1 (by omega)
      rw [pow_two] at h2
      rw [pow_one] at h1
      exact h2.symm.trans h1
    have hdiff : u * u - u ∈ Submodule.span (QExt4 r) {wn r 0} := by
      rwa [Submodule.Quotient.eq] at hu2
    have h0 := ((mem_span_w0_iff (u * u - u)).mp hdiff false false).1
    have hc : u.coeff m0 * u.coeff m0 = u.coeff m0 := by
      have : mkMask false false false false = m0 := by
        funext i; fin_cases i <;> rfl
      simp only [eval0, this, sub_coeff, coeff_m0_mul] at h0
      linarith
    have hc01 : u.coeff m0 = 0 ∨ u.coeff m0 = 1 := by
      have : u.coeff m0 * (u.coeff m0 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases hc01 with hc0 | hc1
    · left
      have hu5 : u ^ 5 = 0 := pow_five_eq_zero hc0
      have he0 : e = 0 := by
        ext
        change ConcreteCategory.hom e (Submodule.Quotient.mk (1 : QExt4 r)) = 0
        rw [he_pow 5 (by omega), hu5]; rfl
      rw [Limits.IsZero.iff_id_eq_zero]
      calc 𝟙 Y = Limits.biprod.inl ≫ iso.inv ≫ e ≫ iso.hom ≫ Limits.biprod.fst := by
            simp [e, Category.assoc]
        _ = 0 := by rw [he0]; simp
    · right
      let e' : Kobj r 0 ⟶ Kobj r 0 := 𝟙 (Kobj r 0) - e
      have he'_mk : ∀ x : QExt4 r,
          ConcreteCategory.hom e' (Submodule.Quotient.mk x) =
            Submodule.Quotient.mk (x * (1 - u)) := by
        intro x
        change (Submodule.Quotient.mk x : Kobj r 0) -
          ConcreteCategory.hom e (Submodule.Quotient.mk x) = _
        rw [he_mk, ← Submodule.Quotient.mk_sub, mul_sub, mul_one]
      have hidem' : e' ≫ e' = e' := by
        simp [e', Preadditive.sub_comp, Preadditive.comp_sub, hidem]
      have he'_pow : ∀ k : ℕ, 1 ≤ k →
          ConcreteCategory.hom e' (Submodule.Quotient.mk (1 : QExt4 r)) =
            Submodule.Quotient.mk ((1 - u) ^ k) := by
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
        induction m with
        | zero => rw [pow_one, he'_mk 1, one_mul]
        | succ m ih =>
          have hstep : ConcreteCategory.hom (e' ≫ e') (Submodule.Quotient.mk (1 : QExt4 r)) =
              ConcreteCategory.hom e' (Submodule.Quotient.mk (1 : QExt4 r)) := by
            rw [hidem']
          change ConcreteCategory.hom e'
              (ConcreteCategory.hom e' (Submodule.Quotient.mk (1 : QExt4 r))) = _ at hstep
          rw [ih (by omega), he'_mk] at hstep
          rw [pow_succ]
          exact (ih (by omega)).trans hstep.symm
      have h1u0 : (1 - u).coeff m0 = 0 := by simp [hc1]
      have h1u5 : (1 - u) ^ 5 = 0 := pow_five_eq_zero h1u0
      have he'0 : e' = 0 := by
        ext
        change ConcreteCategory.hom e' (Submodule.Quotient.mk (1 : QExt4 r)) = 0
        rw [he'_pow 5 (by omega), h1u5]; rfl
      rw [Limits.IsZero.iff_id_eq_zero]
      calc 𝟙 Z = Limits.biprod.inr ≫ iso.inv ≫ e' ≫ iso.hom ≫ Limits.biprod.snd := by
            simp [e', e, Preadditive.sub_comp, Category.assoc]
        _ = 0 := by rw [he'0]; simp

theorem ext_r_nontrivial (r : ℕ) (hr : 1 ≤ r) :
    letI : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
    Nontrivial (Abelian.Ext (Kobj r 0) (Kobj r 0) r) := by
  let _ : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
  obtain ⟨equiv⟩ := ext_shift_to_one r (Kobj r 0) r 0 hr
  rw [zero_add] at equiv
  refine equiv.nontrivial_congr.mp ?_
  let zElem : QExt4 r := basis r (mkMask false true true false)
  let gMap : QExt4 r →ₗ[QExt4 r] Kobj r 0 :=
    { toFun := fun x => Submodule.Quotient.mk (x * zElem)
      map_add' := fun x y => by rw [add_mul, Submodule.Quotient.mk_add]
      map_smul' := fun a x => by
        change Submodule.Quotient.mk (a * x * zElem) = a • Submodule.Quotient.mk (x * zElem)
        rw [mul_assoc, ← smul_eq_mul, Submodule.Quotient.mk_smul] }
  let g : Kobj r (r - 1 + 1) ⟶ Kobj r 0 :=
    ModuleCat.ofHom <|
      Submodule.liftQ (Submodule.span (QExt4 r) {wn r (r - 1 + 1)}) gMap <| by
        intro x hx
        show gMap x = 0
        rw [Submodule.mem_span_singleton] at hx
        rcases hx with ⟨v, rfl⟩
        show Submodule.Quotient.mk (v * wn r (r - 1 + 1) * zElem) = (0 : Kobj r 0)
        rw [mul_assoc]
        have hwz : wn r (r - 1 + 1) * zElem ∈ Submodule.span (QExt4 r) {wn r 0} := by
          rw [mem_span_w0_iff]
          intro b2 b3
          have ⟨h0, h1⟩ := eval_wn_mul (r - 1 + 1) zElem b2 b3
          have hz0 : eval0 zElem b2 b3 = 0 := by
            simp [eval0, zElem, basis_coeff]
          rw [hz0, mul_zero] at h1
          exact ⟨h0, h1⟩
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem _ v hwz
  apply ext1_nontrivial_of_not_factor g
  intro h hfac
  have h1 := congrArg (fun f : Kobj r (r - 1 + 1) ⟶ Kobj r 0 =>
    ConcreteCategory.hom f (Submodule.Quotient.mk (1 : QExt4 r))) hfac
  obtain ⟨u, hu⟩ := Submodule.mkQ_surjective (Submodule.span (QExt4 r) {wn r 0})
    (ConcreteCategory.hom h (1 : QExt4 r))
  have hL : ConcreteCategory.hom (iotaWn r (r - 1) ≫ h)
      (Submodule.Quotient.mk (1 : QExt4 r)) =
      Submodule.Quotient.mk (wn r (r - 1) * u) := by
    change ConcreteCategory.hom h (1 * wn r (r - 1)) = _
    rw [one_mul]
    have hsm : wn r (r - 1) = wn r (r - 1) • (1 : QExt4 r) := by rw [smul_eq_mul, mul_one]
    conv_lhs => rw [hsm]
    rw [map_smul, ← hu, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul]
  have hR : ConcreteCategory.hom g (Submodule.Quotient.mk (1 : QExt4 r)) =
      Submodule.Quotient.mk zElem := by
    change Submodule.Quotient.mk (1 * zElem) = _
    rw [one_mul]
  rw [hL, hR] at h1
  have hmem : wn r (r - 1) * u - zElem ∈ Submodule.span (QExt4 r) {wn r 0} := by
    rwa [Submodule.Quotient.eq] at h1
  have hev := ((mem_span_w0_iff _).mp hmem true false).2
  rw [eval1_sub, (eval_wn_mul (r - 1) u true false).2, (rho_values r hr).2.1, sub_self,
    zero_mul, zero_sub] at hev
  have hz1 : eval1 zElem true false = 1 := by
    simp [eval1, zElem, basis_coeff]
  rw [hz1] at hev
  norm_num at hev

theorem ext_gt_r_subsingleton (r : ℕ) (hr : 1 ≤ r) (n : ℕ) (hn : r < n) :
    letI : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
    Subsingleton (Abelian.Ext (Kobj r 0) (Kobj r 0) n) := by
  let _ : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
  have hn1 : 1 ≤ n := by omega
  obtain ⟨equiv⟩ := ext_shift_to_one r (Kobj r 0) n 0 hn1
  rw [zero_add] at equiv
  refine equiv.subsingleton_congr.mp ?_
  apply ext1_subsingleton_of_factor
  intro g
  obtain ⟨u, hu⟩ := Submodule.mkQ_surjective (Submodule.span (QExt4 r) {wn r 0})
    (ConcreteCategory.hom g (Submodule.Quotient.mk (1 : QExt4 r)))
  have hwnu : wn r (n - 1 + 1) * u ∈ Submodule.span (QExt4 r) {wn r 0} := by
    have h0 : ConcreteCategory.hom g
        (Submodule.Quotient.mk (wn r (n - 1 + 1))) = (0 : Kobj r 0) := by
      have : (Submodule.Quotient.mk (wn r (n - 1 + 1)) : Kobj r (n - 1 + 1)) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span rfl
      rw [this, map_zero]
    have hsm : (Submodule.Quotient.mk (wn r (n - 1 + 1)) : Kobj r (n - 1 + 1)) =
        wn r (n - 1 + 1) • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hsm, map_smul, ← hu, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  have hu0 : ∀ b2 b3 : Bool, eval0 u b2 b3 = 0 := by
    intro b2 b3
    have h1 := ((mem_span_w0_iff _).mp hwnu b2 b3).2
    rw [(eval_wn_mul (n - 1 + 1) u b2 b3).2] at h1
    have hne : (2 : ℚ) ^ (n - 1 + 1) - rho r b2 b3 ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (pow_two_gt_rho hr (by omega) b2 b3))
    exact (mul_eq_zero.mp h1).resolve_left hne
  let y : QExt4 r :=
    ⟨fun m =>
      match m 0, m 1 with
      | false, false =>
          eval1 u (m 2) (m 3) / ((2 : ℚ) ^ (n - 1) - rho r (m 2) (m 3))
      | _, _ => 0⟩
  let h : Aobj r ⟶ Kobj r 0 :=
    ModuleCat.ofHom
      { toFun := fun x => Submodule.Quotient.mk (x * y)
        map_add' := fun a b => by rw [add_mul, Submodule.Quotient.mk_add]
        map_smul' := fun a b => by
          change Submodule.Quotient.mk (a * b * y) = a • Submodule.Quotient.mk (b * y)
          rw [mul_assoc, ← smul_eq_mul, Submodule.Quotient.mk_smul] }
  refine ⟨h, ?_⟩
  have hEq1 : Submodule.Quotient.mk (wn r (n - 1) * y) = (Submodule.Quotient.mk u : Kobj r 0) := by
    rw [Submodule.Quotient.eq, mem_span_w0_iff]
    intro b2 b3
    have hne : (2 : ℚ) ^ (n - 1) - rho r b2 b3 ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (pow_two_gt_rho hr (by omega) b2 b3))
    constructor
    · rw [eval0_sub, (eval_wn_mul (n - 1) y b2 b3).1, hu0 b2 b3, sub_self]
    · rw [eval1_sub, (eval_wn_mul (n - 1) y b2 b3).2]
      have hy0 : eval0 y b2 b3 =
          eval1 u b2 b3 / ((2 : ℚ) ^ (n - 1) - rho r b2 b3) := by
        simp [eval0, y]
      rw [hy0, mul_div_cancel₀ _ hne, sub_self]
  ext
  change Submodule.Quotient.mk (1 * wn r (n - 1) * y) =
    ConcreteCategory.hom g (Submodule.Quotient.mk (1 : QExt4 r))
  rw [one_mul, hEq1, ← Submodule.mkQ_apply, hu]

theorem M_not_projective (r : ℕ) (hr : 1 ≤ r) : ¬ Projective (Kobj r 0) := by
  intro hP
  let _ : HasExt.{1} (ModuleCat.{0} (QExt4 r)) := HasExt.standard _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  have hsub : Subsingleton (Abelian.Ext (Kobj (m + 1) 0) (Kobj (m + 1) 0) (m + 1)) :=
    Abelian.Ext.subsingleton_of_projective (Kobj (m + 1) 0) (Kobj (m + 1) 0) m
  have hnt := ext_r_nontrivial (m + 1) (by omega)
  exact false_of_nontrivial_of_subsingleton (Abelian.Ext (Kobj (m + 1) 0) (Kobj (m + 1) 0) (m + 1))

end Homological

end OMA.P_mo_279613

theorem OMA.solution : type_of% @OMA.S_mo_279613.main := by
  intro r hr
  refine ⟨ℚ, inferInstance, OMA.P_mo_279613.QExt4 r, inferInstance, inferInstance,
    inferInstance, inferInstance, OMA.P_mo_279613.QExt4.isSymmetric r,
    OMA.P_mo_279613.Kobj r 0,
    OMA.P_mo_279613.M_finite r,
    OMA.P_mo_279613.M_indecomposable r,
    OMA.P_mo_279613.M_not_projective r hr,
    OMA.P_mo_279613.ext_r_nontrivial r hr,
    OMA.P_mo_279613.ext_gt_r_subsingleton r hr⟩

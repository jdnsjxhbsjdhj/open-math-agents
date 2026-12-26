import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-!
# Finite 5-slot `k = 6` merge schedule proof (`H2.R1.H2`) by kernel-checked computation

Verifies all 2,277 valid sorted 5-slot tuples on `Fin 5` (plus round `0` of size `9`) using a
compact 2-row base-16 score table `TAB`, backtracking solver `solvePR`, and trusted checker
`goodPR`, discharged via `decide +kernel`.
-/

namespace E19H2Sched2

noncomputable def forceB (x : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun n _ => k (n + 1)) x
noncomputable def forceN (x : ℕ) (k : ℕ → ℕ) : ℕ := Nat.rec (k 0) (fun n _ => k (n + 1)) x
noncomputable def allLt (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun k ih => p k && ih) n
def skipIf (b x : Bool) : Bool := bif b then true else x

def TAB : ℕ := 0x111001100010000000000000010000111001100010000000000000000000111001100010000000000000011000111001100010000000000000000000111001100010000000000000011000111001100010000000000000000000111001100010000000000000011100111001100010000000000000000000111001100000000100000000011000111001100000000100000000000000111001100000000100000000011100111001100000000100000000000000111001100000000000001000011100111001100000000000001000000000111001100000000000000000011110111001100000000000000000000000111000000011000100000000011000111000000011000100000000000000111000000011000100000000011100111000000011000100000000000000111000000011000000001000011100111000000011000000001000000000111000000011000000000000011110111000000011000000000000000000111000000000000110001000011100111000000000000110001000000000111000000000000110000000011110111000000000000110000000000000111000000000000000001100011110111000000000000000001100000000111000000000000000000000011111111000000000000000000000000000000001110011000100000000011000000001110011000100000000000000000001110011000100000000011100000001110011000100000000000000000001110011000000001000011100000001110011000000001000000000000001110011000000000000011110000001110011000000000000000000000001110000000110001000011100000001110000000110001000000000000001110000000110000000011110000001110000000110000000000000000001110000000000001100011110000001110000000000001100000000000001110000000000000000011111000001110000000000000000000000000000000011100110001000011100000000000011100110001000000000000000000011100110000000011110000000000011100110000000000000000000000011100000001100011110000000000011100000001100000000000000000011100000000000011111000000000011100000000000000000000000000000000111001100011110000000000000000111001100000000000000000000000111000000011111000000000000000111000000000000000000000000000000001110011111000000000000000000001110000000000000000000000000000000011111000000000000000000000000000000111101110011000100000000011000111101110011000100000000000000111101110011000100000000011100111101110011000100000000000000111101110011000000001000011100111101110011000000001000000000111101110011000000000000011110111101110011000000000000000000111101110000000110001000011100111101110000000110001000000000111101110000000110000000011110111101110000000110000000000000111101110000000000001100011110111101110000000000001100000000111101110000000000000000011111111101110000000000000000000000111100000011100110001000011100111100000011100110001000000000111100000011100110000000011110111100000011100110000000000000111100000011100000001100011110111100000011100000001100000000111100000011100000000000011111111100000011100000000000000000111100000000000111001100011110111100000000000111001100000000111100000000000111000000011111111100000000000111000000000000111100000000000000001110011111111100000000000000001110000000111100000000000000000000011111111100000000000000000000000000000001111011100110001000011100000001111011100110001000000000000001111011100110000000011110000001111011100110000000000000000001111011100000001100011110000001111011100000001100000000000001111011100000000000011111000001111011100000000000000000000001111000000111001100011110000001111000000111001100000000000001111000000111000000011111000001111000000111000000000000000001111000000000001110011111000001111000000000001110000000000001111000000000000000011111000001111000000000000000000000000000000011110111001100011110000000000011110111001100000000000000000011110111000000011111000000000011110111000000000000000000000011110000001110011111000000000011110000001110000000000000000011110000000000011111000000000011110000000000000000000000000000000111101110011111000000000000000111101110000000000000000000000111100000011111000000000000000111100000000000000000000000000000001111011111000000000000000000001111000000000000000000000000000000011111000000000000000000000000000000
def CANDS : ℕ := 0x7efdfbf7e00000000f5db75e9ebb6ecf5db9ebc1cb34e4d559969c8e59a9aacc72d3800000000314624a3114946218a4a30000000000000000000000042108420000000000000000000000000000000
def CNT : ℕ := 0xcfa3cc1
def TK : ℕ := 256224208200196194193176168164162161152148146145140138137134133131000
def RWTBL : ℕ := 0x40000001000000040000001000000040800000020000000800000020000000842000020080010002008000080210000100400080010002100001004000042000000
def BIAS : ℕ := 0x345673456734567345673456734567
def M8 : ℕ := 0x888888888888888888888888888888
def NN : ℕ := 23
def FAIL : ℕ := 1073741824

def tabE (isT m : ℕ) : ℕ := TAB / 16 ^ (30 * (64 * isT + m)) % 16 ^ 30
def tblK (j : ℕ) : ℕ := TK / 1000 ^ j % 1000
def rwE (j : ℕ) : ℕ := RWTBL / 2 ^ (25 * j) % 33554432

def pop6 (m : ℕ) : ℕ := m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 + m / 16 % 2 + m / 32 % 2
def pop5 (m : ℕ) : ℕ := m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 + m / 16 % 2

def rev5 (u : ℕ) : ℕ :=
  u % 2 * 16 + u / 2 % 2 * 8 + u / 4 % 2 * 4 + u / 8 % 2 * 2 + u / 16 % 2

def inT2 (ta tb k : ℕ) : ℕ := if k = ta ∨ k = tb then 1 else 0

def remOf (c ta tb k : ℕ) : ℕ :=
  if c = 0 then 0 else 2 * (c / 64) - 2 - inT2 ta tb k

def isTOf (c ta tb k : ℕ) : ℕ :=
  if c = 0 then 0 else inT2 ta tb k

def fullU (c : ℕ) (rev : Bool) : ℕ :=
  c / 32 % 2 + 2 * (bif rev then rev5 (c % 32) else c % 32)

noncomputable def findC (rem isT u S : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  Nat.rec FAIL (fun i ih =>
    forceN (CANDS / 64 ^ (20 * rem + i) % 64) fun m =>
      bif Nat.beq (Nat.land m u) 0 then
        forceN (S + tabE isT m) fun S' =>
          bif Nat.beq (Nat.land (S' + BIAS) M8) 0 then
            forceN (k m S') fun res => bif Nat.beq res FAIL then ih else res
          else ih
      else ih) (CNT / 32 ^ rem % 32)

noncomputable def stepS (kk c ta tb : ℕ) (rev : Bool) (acc S : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  bif Nat.beq c 0 then k acc S
  else
    forceN (remOf c ta tb kk) fun rem =>
      forceN (isTOf c ta tb kk) fun isT =>
        forceN (fullU c rev) fun u =>
          findC rem isT u S fun m S' =>
            forceN (acc + m * 64 ^ kk) fun acc' => k acc' S'

noncomputable def solvePR (c0 c1 c2 c3 c4 ta tb : ℕ) (rev : Bool) : ℕ :=
  stepS 0 c0 ta tb rev 0 0 fun a S =>
  stepS 1 c1 ta tb rev a S fun a S =>
  stepS 2 c2 ta tb rev a S fun a S =>
  stepS 3 c3 ta tb rev a S fun a S =>
  stepS 4 c4 ta tb rev a S fun a _ => a

def slotG (c m ta tb k : ℕ) (rev : Bool) : Bool :=
  Nat.beq (Nat.land m (fullU c rev)) 0 &&
  Nat.beq (pop6 m) (remOf c ta tb k) &&
  (Nat.ble 64 c || Nat.beq m 0)

noncomputable def goodPR (c0 c1 c2 c3 c4 ta tb : ℕ) (rev : Bool) (m0 m1 m2 m3 m4 : ℕ) : Bool :=
  slotG c0 m0 ta tb 0 rev && slotG c1 m1 ta tb 1 rev && slotG c2 m2 ta tb 2 rev &&
  slotG c3 m3 ta tb 3 rev && slotG c4 m4 ta tb 4 rev &&
  forceB (tabE (isTOf c0 ta tb 0) m0 + tabE (isTOf c1 ta tb 1) m1 + tabE (isTOf c2 ta tb 2) m2 +
      tabE (isTOf c3 ta tb 3) m3 + tabE (isTOf c4 ta tb 4) m4) fun S =>
    allLt 30 fun j => Nat.ble (S / 16 ^ j % 16) (j % 5)

noncomputable def chkPR (c0 c1 c2 c3 c4 ta tb : ℕ) (rev : Bool) : Bool :=
  forceB (solvePR c0 c1 c2 c3 c4 ta tb rev) fun R =>
    !(Nat.beq R FAIL) &&
    goodPR c0 c1 c2 c3 c4 ta tb rev
      (R % 64) (R / 64 % 64) (R / 4096 % 64) (R / 262144 % 64) (R / 16777216 % 64)

def t2Ok (c0 c1 c2 c3 c4 ta tb : ℕ) : Bool :=
  (!(Nat.beq (c0 / 64) 4) || Nat.beq (inT2 ta tb 0) 1) &&
  (!(Nat.beq (c1 / 64) 4) || Nat.beq (inT2 ta tb 1) 1) &&
  (!(Nat.beq (c2 / 64) 4) || Nat.beq (inT2 ta tb 2) 1) &&
  (!(Nat.beq (c3 / 64) 4) || Nat.beq (inT2 ta tb 3) 1) &&
  (!(Nat.beq (c4 / 64) 4) || Nat.beq (inT2 ta tb 4) 1)

noncomputable def chkPair (c0 c1 c2 c3 c4 ta tb : ℕ) : Bool :=
  t2Ok c0 c1 c2 c3 c4 ta tb &&
  (chkPR c0 c1 c2 c3 c4 ta tb false || chkPR c0 c1 c2 c3 c4 ta tb true)

def rwMono5 (W : ℕ) : Bool :=
  Nat.ble (W % 32) (W / 32 % 32) &&
  Nat.ble (W / 32 % 32) (W / 1024 % 32) &&
  Nat.ble (W / 1024 % 32) (W / 32768 % 32) &&
  Nat.ble (W / 32768 % 32) (W / 1048576 % 32)

def cntEq (c0 c1 c2 c3 c4 v : ℕ) : ℕ :=
  (if c0 = v then 1 else 0) + (if c1 = v then 1 else 0) + (if c2 = v then 1 else 0) +
  (if c3 = v then 1 else 0) + (if c4 = v then 1 else 0)

def cntDf (c0 c1 c2 c3 c4 d : ℕ) : ℕ :=
  (if c0 / 64 = d then 1 else 0) + (if c1 / 64 = d then 1 else 0) +
  (if c2 / 64 = d then 1 else 0) + (if c3 / 64 = d then 1 else 0) + (if c4 / 64 = d then 1 else 0)

noncomputable def chkBody (c0 c1 c2 c3 c4 : ℕ) : Bool :=
  chkPair c0 c1 c2 c3 c4 0 1 || chkPair c0 c1 c2 c3 c4 0 2 || chkPair c0 c1 c2 c3 c4 0 3 ||
  chkPair c0 c1 c2 c3 c4 0 4 || chkPair c0 c1 c2 c3 c4 1 2 || chkPair c0 c1 c2 c3 c4 1 3 ||
  chkPair c0 c1 c2 c3 c4 1 4 || chkPair c0 c1 c2 c3 c4 2 3 || chkPair c0 c1 c2 c3 c4 2 4 ||
  chkPair c0 c1 c2 c3 c4 3 4

noncomputable def chk5 (j0 j1 j2 j3 j4 : ℕ) : Bool :=
  forceB (rwE j0 + rwE j1 + rwE j2 + rwE j3 + rwE j4) fun W =>
    skipIf (!(rwMono5 W)) <|
    forceB (tblK j0) fun c0 => forceB (tblK j1) fun c1 => forceB (tblK j2) fun c2 =>
    forceB (tblK j3) fun c3 => forceB (tblK j4) fun c4 =>
    skipIf (Nat.beq (c0 / 64 + c1 / 64 + c2 / 64 + c3 / 64 + c4 / 64) 0) <|
    skipIf (Nat.ble 14 (c0 / 64 + c1 / 64 + c2 / 64 + c3 / 64 + c4 / 64)) <|
    skipIf (Nat.ble 3 (cntDf c0 c1 c2 c3 c4 4)) <|
    skipIf (Nat.beq (c0 / 32 % 2 + c1 / 32 % 2 + c2 / 32 % 2 + c3 / 32 % 2 + c4 / 32 % 2) 0 && !(Nat.beq (c4 / 64) 0)) <|
    skipIf (Nat.ble 4 (cntEq c0 c1 c2 c3 c4 208)) <|
    skipIf (Nat.beq (cntEq c0 c1 c2 c3 c4 152) 4 && Nat.beq (cntEq c0 c1 c2 c3 c4 176) 1) <|
    chkBody c0 c1 c2 c3 c4

noncomputable def chkFrom (lo hi : ℕ) : Bool :=
  allLt (hi - lo) fun j => forceB (lo + j) fun j0 => forceB (tblK j0) fun c0 =>
  allLt (j0 + 1) fun j1 => forceB (tblK j1) fun c1 =>
  skipIf (Nat.ble 14 (c0 / 64 + c1 / 64)) <|
  allLt (j1 + 1) fun j2 => forceB (tblK j2) fun c2 =>
  skipIf (Nat.ble 14 (c0 / 64 + c1 / 64 + c2 / 64)) <|
  skipIf (Nat.ble 3 ((if c0 / 64 = 4 then 1 else 0) + (if c1 / 64 = 4 then 1 else 0) + (if c2 / 64 = 4 then 1 else 0))) <|
  allLt (j2 + 1) fun j3 => forceB (tblK j3) fun c3 =>
  skipIf (Nat.ble 14 (c0 / 64 + c1 / 64 + c2 / 64 + c3 / 64)) <|
  allLt (j3 + 1) fun j4 => chk5 j0 j1 j2 j3 j4

def specDig (isT m t b : ℕ) : ℕ :=
  if m.testBit t = true ∧
    (let s := 1 + isT + pop6 (m / 2 ^ (t + 1)); (if t = 0 then s - 3 else s) ≤ b) then 1 else 0

noncomputable def tabChk : Bool :=
  allLt 2 fun isT => allLt 64 fun m =>
    allLt 6 fun t => allLt 5 fun b =>
      Nat.beq (tabE isT m / 16 ^ (5 * t + b) % 16) (specDig isT m t b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tabChk_ok : {_u : Unit // tabChk = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chkAll_ok : {_u : Unit // chkFrom 0 NN = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pop6_spec : ∀ m, m < 64 →
    (Finset.univ.filter fun t : Fin 6 => m.testBit t.val = true).card = pop6 m := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pop5_spec : ∀ m, m < 32 →
    (Finset.univ.filter fun t : Fin 5 => m.testBit t.val = true).card = pop5 m := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fut_spec : ∀ m, m < 64 → ∀ t : Fin 6,
    (Finset.univ.filter fun t' : Fin 6 => t < t' ∧ m.testBit t'.val = true).card =
      pop6 (m / 2 ^ (t.val + 1)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rev5_bit : ∀ u, u < 32 → ∀ t, t < 5 → (rev5 u).testBit t = u.testBit (4 - t) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fullU_bit : ∀ c, c < 320 → ∀ rev : Bool, ∀ t, t < 6 →
    (fullU c rev).testBit t =
      (if t = 0 then decide (c / 32 % 2 = 1)
       else (c % 32).testBit (if rev then 5 - t else t - 1)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tbl_mem : ∀ c, c < 320 →
    (c = 0 ∨ ((c / 64 = 2 ∨ c / 64 = 3 ∨ c / 64 = 4) ∧ c / 32 % 2 ≤ 1 ∧
      (c / 64 = 4 → c / 32 % 2 = 0) ∧ pop5 (c % 32) = 4 - c / 64 - c / 32 % 2)) →
    ∃ j, j < NN ∧ tblK j = c := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tbl_mono : ∀ j, j < NN → ∀ j', j' < NN → tblK j' ≤ tblK j → j' ≤ j := by
  decide +kernel

def rwBit (c r : ℕ) : ℕ :=
  if (c % 32).testBit r = true then (if c / 64 = 3 then 4 else if c / 64 = 2 then 1 else 0) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rwE_spec : ∀ j, j < NN → ∀ r, r < 5 → rwE j / 32 ^ r % 32 = rwBit (tblK j) r := by
  decide +kernel

theorem forceB_eq (x : ℕ) (k : ℕ → Bool) : forceB x k = k x := by cases x <;> rfl

theorem band (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  revert h; cases a <;> cases b <;> decide

theorem bor (a b : Bool) (h : (a || b) = true) : a = true ∨ b = true := by
  revert h; cases a <;> cases b <;> decide

theorem allLt_spec (n : ℕ) (p : ℕ → Bool) (h : allLt n p = true) :
    ∀ k, k < n → p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h' : (p n && allLt n p) = true := h
    obtain ⟨h1, h2⟩ := band _ _ h'
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h2 k hlt
    · exact h1

theorem skipIf_spec (b x : Bool) (h : skipIf b x = true) (hb : b = false) : x = true := by
  subst hb; exact h

theorem ble_false (a b : ℕ) (h : b < a) : Nat.ble a b = false := by
  rw [← Bool.not_eq_true, Nat.ble_eq]; omega

theorem beq_false (a b : ℕ) (h : a ≠ b) : Nat.beq a b = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h

theorem fin5_all (P : Fin 5 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

theorem nocarry5_base (B x0 x1 x2 x3 x4 J : ℕ) (hB : 0 < B)
    (h : ∀ j, j < J → x0 / B ^ j % B + x1 / B ^ j % B + x2 / B ^ j % B +
      x3 / B ^ j % B + x4 / B ^ j % B < B) :
    ∀ j, j ≤ J → (x0 + x1 + x2 + x3 + x4) / B ^ j =
      x0 / B ^ j + x1 / B ^ j + x2 / B ^ j + x3 / B ^ j + x4 / B ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    simp only [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rw [h1]
    have hmod : ∀ a : ℕ, a = B * (a / B) + a % B := fun a => (Nat.div_add_mod a B).symm
    have hsum : x0 / B ^ j + x1 / B ^ j + x2 / B ^ j + x3 / B ^ j + x4 / B ^ j =
        B * (x0 / B ^ j / B + x1 / B ^ j / B + x2 / B ^ j / B + x3 / B ^ j / B + x4 / B ^ j / B) +
        (x0 / B ^ j % B + x1 / B ^ j % B + x2 / B ^ j % B + x3 / B ^ j % B + x4 / B ^ j % B) := by
      have e0 := hmod (x0 / B ^ j); have e1 := hmod (x1 / B ^ j); have e2 := hmod (x2 / B ^ j)
      have e3 := hmod (x3 / B ^ j); have e4 := hmod (x4 / B ^ j)
      linarith
    rw [hsum, Nat.mul_add_div hB, Nat.div_eq_of_lt h2, Nat.add_zero]

theorem tab_spec (isT m t b : ℕ) (his : isT < 2) (hm : m < 64) (ht : t < 6) (hb : b < 5) :
    tabE isT m / 16 ^ (5 * t + b) % 16 = specDig isT m t b := by
  have h := allLt_spec _ _ (allLt_spec _ _ tabChk_ok.2 isT his) m hm
  exact Nat.eq_of_beq_eq_true (allLt_spec _ _ (allLt_spec _ _ h t ht) b hb)

theorem tab_dig_le (isT m j : ℕ) (his : isT < 2) (hm : m < 64) (hj : j < 30) :
    tabE isT m / 16 ^ j % 16 ≤ 1 := by
  have h := tab_spec isT m (j / 5) (j % 5) his hm (by omega) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod j 5] at h
  rw [h]; unfold specDig; split_ifs <;> omega

theorem isTOf_lt (c ta tb k : ℕ) : isTOf c ta tb k < 2 := by
  unfold isTOf inT2; split_ifs <;> omega

theorem slotG_spec (c m ta tb k : ℕ) (rev : Bool) (hc : c < 320) (h : slotG c m ta tb k rev = true) :
    (∀ t, t < 6 → m.testBit t = true → 64 ≤ c ∧
      (if t = 0 then c / 32 % 2 = 0 else (c % 32).testBit (if rev then 5 - t else t - 1) = false)) ∧
    pop6 m = remOf c ta tb k := by
  unfold slotG at h
  obtain ⟨h12, h3⟩ := band _ _ h
  obtain ⟨h1, h2⟩ := band _ _ h12
  refine ⟨fun t ht hbit => ?_, Nat.eq_of_beq_eq_true h2⟩
  have hand : m &&& fullU c rev = 0 := Nat.eq_of_beq_eq_true h1
  have htb := congrArg (fun x => x.testBit t) hand
  simp only [Nat.testBit_and, Nat.zero_testBit, hbit, Bool.true_and] at htb
  rw [fullU_bit c hc rev t ht] at htb
  constructor
  · rcases bor _ _ h3 with h3a | h3b
    · exact Nat.le_of_ble_eq_true h3a
    · have hm0 := Nat.eq_of_beq_eq_true h3b
      rw [hm0, Nat.zero_testBit] at hbit; exact absurd hbit Bool.false_ne_true
  · by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte] at htb ⊢
      have hne : c / 32 % 2 ≠ 1 := of_decide_eq_false htb
      omega
    · simpa only [ht0, ↓reduceIte] using htb

theorem goodPR_spec (c0 c1 c2 c3 c4 ta tb : ℕ) (rev : Bool) (m0 m1 m2 m3 m4 : ℕ)
    (hm0 : m0 < 64) (hm1 : m1 < 64) (hm2 : m2 < 64) (hm3 : m3 < 64) (hm4 : m4 < 64)
    (h : goodPR c0 c1 c2 c3 c4 ta tb rev m0 m1 m2 m3 m4 = true) :
    (slotG c0 m0 ta tb 0 rev = true ∧ slotG c1 m1 ta tb 1 rev = true ∧ slotG c2 m2 ta tb 2 rev = true ∧
      slotG c3 m3 ta tb 3 rev = true ∧ slotG c4 m4 ta tb 4 rev = true) ∧
    ∀ t, t < 6 → ∀ b, b < 5 →
      specDig (isTOf c0 ta tb 0) m0 t b + specDig (isTOf c1 ta tb 1) m1 t b +
      specDig (isTOf c2 ta tb 2) m2 t b + specDig (isTOf c3 ta tb 3) m3 t b +
      specDig (isTOf c4 ta tb 4) m4 t b ≤ b := by
  unfold goodPR at h
  simp only [forceB_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, hall⟩ := h
  have dig : ∀ j, j < 30 →
      tabE (isTOf c0 ta tb 0) m0 / 16 ^ j % 16 + tabE (isTOf c1 ta tb 1) m1 / 16 ^ j % 16 +
      tabE (isTOf c2 ta tb 2) m2 / 16 ^ j % 16 + tabE (isTOf c3 ta tb 3) m3 / 16 ^ j % 16 +
      tabE (isTOf c4 ta tb 4) m4 / 16 ^ j % 16 < 16 := by
    intro j hj
    have q0 := tab_dig_le (isTOf c0 ta tb 0) m0 j (isTOf_lt c0 ta tb 0) hm0 hj
    have q1 := tab_dig_le (isTOf c1 ta tb 1) m1 j (isTOf_lt c1 ta tb 1) hm1 hj
    have q2 := tab_dig_le (isTOf c2 ta tb 2) m2 j (isTOf_lt c2 ta tb 2) hm2 hj
    have q3 := tab_dig_le (isTOf c3 ta tb 3) m3 j (isTOf_lt c3 ta tb 3) hm3 hj
    have q4 := tab_dig_le (isTOf c4 ta tb 4) m4 j (isTOf_lt c4 ta tb 4) hm4 hj
    omega
  have nc := nocarry5_base 16 _ _ _ _ _ 30 (by norm_num) dig
  refine ⟨⟨g0, g1, g2, g3, g4⟩, fun t ht b hb => ?_⟩
  have hj : 5 * t + b < 30 := by omega
  have h1 := Nat.le_of_ble_eq_true (allLt_spec _ _ hall (5 * t + b) hj)
  rw [nc (5 * t + b) (by omega)] at h1
  have hmod : (5 * t + b) % 5 = b := by omega
  rw [hmod] at h1
  have e0 := tab_spec (isTOf c0 ta tb 0) m0 t b (isTOf_lt c0 ta tb 0) hm0 ht hb
  have e1 := tab_spec (isTOf c1 ta tb 1) m1 t b (isTOf_lt c1 ta tb 1) hm1 ht hb
  have e2 := tab_spec (isTOf c2 ta tb 2) m2 t b (isTOf_lt c2 ta tb 2) hm2 ht hb
  have e3 := tab_spec (isTOf c3 ta tb 3) m3 t b (isTOf_lt c3 ta tb 3) hm3 ht hb
  have e4 := tab_spec (isTOf c4 ta tb 4) m4 t b (isTOf_lt c4 ta tb 4) hm4 ht hb
  have hd := dig (5 * t + b) hj
  have hdiv : (tabE (isTOf c0 ta tb 0) m0 / 16 ^ (5 * t + b) + tabE (isTOf c1 ta tb 1) m1 / 16 ^ (5 * t + b) +
      tabE (isTOf c2 ta tb 2) m2 / 16 ^ (5 * t + b) + tabE (isTOf c3 ta tb 3) m3 / 16 ^ (5 * t + b) +
      tabE (isTOf c4 ta tb 4) m4 / 16 ^ (5 * t + b)) % 16 =
      tabE (isTOf c0 ta tb 0) m0 / 16 ^ (5 * t + b) % 16 + tabE (isTOf c1 ta tb 1) m1 / 16 ^ (5 * t + b) % 16 +
      tabE (isTOf c2 ta tb 2) m2 / 16 ^ (5 * t + b) % 16 + tabE (isTOf c3 ta tb 3) m3 / 16 ^ (5 * t + b) % 16 +
      tabE (isTOf c4 ta tb 4) m4 / 16 ^ (5 * t + b) % 16 := by omega
  rw [hdiv, e0, e1, e2, e3, e4] at h1
  exact h1

theorem chk_spec (j0 j1 j2 j3 j4 : ℕ) (h0 : j0 < NN) (h1 : j1 ≤ j0) (h2 : j2 ≤ j1)
    (h3 : j3 ≤ j2) (h4 : j4 ≤ j3)
    (hd : tblK j0 / 64 + tblK j1 / 64 + tblK j2 / 64 + tblK j3 / 64 + tblK j4 / 64 ≤ 13)
    (h4s : (if tblK j0 / 64 = 4 then 1 else 0) + (if tblK j1 / 64 = 4 then 1 else 0) +
      (if tblK j2 / 64 = 4 then 1 else 0) ≤ 2) :
    chk5 j0 j1 j2 j3 j4 = true := by
  have hc := chkAll_ok.2
  unfold chkFrom at hc
  simp only [forceB_eq, Nat.zero_add] at hc
  have e0 := allLt_spec _ _ hc j0 (by omega)
  have e1 := allLt_spec _ _ e0 j1 (by omega)
  have e1a := skipIf_spec _ _ e1 (ble_false _ _ (by omega))
  have e2 := allLt_spec _ _ e1a j2 (by omega)
  have e2a := skipIf_spec _ _ e2 (ble_false _ _ (by omega))
  have e2b := skipIf_spec _ _ e2a (ble_false _ _ (by omega))
  have e3 := allLt_spec _ _ e2b j3 (by omega)
  have e3a := skipIf_spec _ _ e3 (ble_false _ _ (by omega))
  exact allLt_spec _ _ e3a j4 (by omega)

end E19H2Sched2

open E19H2Sched2 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro df in0 u hord hslot hsumd h4le hin0_or hrw hno208 hno2x2
  obtain ⟨c, hc⟩ : ∃ c : Fin 5 → ℕ, ∀ i, c i = 64 * df i + 32 * in0 i + u i := ⟨_, fun _ => rfl⟩
  have hcd : ∀ i, c i / 64 = df i ∧ c i / 32 % 2 = in0 i ∧ c i % 32 = u i ∧ c i < 320 := fun i => by
    have hci := hc i
    rcases hslot i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, _⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hval : ∀ i, c i = 0 ∨ ((c i / 64 = 2 ∨ c i / 64 = 3 ∨ c i / 64 = 4) ∧
      c i / 32 % 2 ≤ 1 ∧ (c i / 64 = 4 → c i / 32 % 2 = 0) ∧
      pop5 (c i % 32) = 4 - c i / 64 - c i / 32 % 2) := fun i => by
    obtain ⟨e1, e2, e3, _⟩ := hcd i
    rcases hslot i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · left; have := hc i; omega
    · right; rw [e1, e2, e3, ← pop5_spec (u i) h4]; exact ⟨h1, h2, h3, h5⟩
  choose j hj using fun i => tbl_mem (c i) (hcd i).2.2.2 (hval i)
  have hjm : ∀ i i' : Fin 5, i ≤ i' → j i' ≤ j i := fun i i' hii => by
    apply tbl_mono (j i) (hj i).1 (j i') (hj i').1
    rw [(hj i).2, (hj i').2, hc i, hc i']
    exact hord i i' hii
  have hsumd5 := hsumd; rw [Fin.sum_univ_five] at hsumd5
  have h4le5 : cntDf (c 0) (c 1) (c 2) (c 3) (c 4) 4 ≤ 2 := by
    rw [Finset.card_filter, Fin.sum_univ_five] at h4le
    unfold cntDf; rw [(hcd 0).1, (hcd 1).1, (hcd 2).1, (hcd 3).1, (hcd 4).1]; exact h4le
  have hchk5 := chk_spec (j 0) (j 1) (j 2) (j 3) (j 4) (hj 0).1 (hjm 0 1 (by decide))
    (hjm 1 2 (by decide)) (hjm 2 3 (by decide)) (hjm 3 4 (by decide))
    (by rw [(hj 0).2, (hj 1).2, (hj 2).2, (hj 3).2, (hj 4).2, (hcd 0).1, (hcd 1).1, (hcd 2).1, (hcd 3).1, (hcd 4).1]; omega)
    (by rw [(hj 0).2, (hj 1).2, (hj 2).2]; unfold cntDf at h4le5; omega)
  have hrwW : rwMono5 (rwE (j 0) + rwE (j 1) + rwE (j 2) + rwE (j 3) + rwE (j 4)) = true := by
    have hdig : ∀ r, r < 5 → rwE (j 0) / 32 ^ r % 32 + rwE (j 1) / 32 ^ r % 32 +
        rwE (j 2) / 32 ^ r % 32 + rwE (j 3) / 32 ^ r % 32 + rwE (j 4) / 32 ^ r % 32 < 32 := by
      intro r hr
      have e0 := rwE_spec (j 0) (hj 0).1 r hr; have e1 := rwE_spec (j 1) (hj 1).1 r hr
      have e2 := rwE_spec (j 2) (hj 2).1 r hr; have e3 := rwE_spec (j 3) (hj 3).1 r hr
      have e4 := rwE_spec (j 4) (hj 4).1 r hr
      have hle4 : ∀ x, rwBit x r ≤ 4 := fun x => by unfold rwBit; split_ifs <;> omega
      have l0 := hle4 (tblK (j 0)); have l1 := hle4 (tblK (j 1)); have l2 := hle4 (tblK (j 2))
      have l3 := hle4 (tblK (j 3)); have l4 := hle4 (tblK (j 4))
      omega
    have nc := nocarry5_base 32 _ _ _ _ _ 5 (by norm_num) hdig
    have hvalR : ∀ r, r < 5 →
        (rwE (j 0) + rwE (j 1) + rwE (j 2) + rwE (j 3) + rwE (j 4)) / 32 ^ r % 32 =
        ∑ i : Fin 5, if (u i).testBit r = true then (if df i = 3 then 4 else if df i = 2 then 1 else 0) else 0 := by
      intro r hr
      rw [nc r (by omega)]
      have hd := hdig r hr
      have hsum_m : (rwE (j 0) / 32 ^ r + rwE (j 1) / 32 ^ r + rwE (j 2) / 32 ^ r +
          rwE (j 3) / 32 ^ r + rwE (j 4) / 32 ^ r) % 32 =
          rwE (j 0) / 32 ^ r % 32 + rwE (j 1) / 32 ^ r % 32 + rwE (j 2) / 32 ^ r % 32 +
          rwE (j 3) / 32 ^ r % 32 + rwE (j 4) / 32 ^ r % 32 := by omega
      rw [hsum_m, rwE_spec _ (hj 0).1 r hr, rwE_spec _ (hj 1).1 r hr, rwE_spec _ (hj 2).1 r hr,
        rwE_spec _ (hj 3).1 r hr, rwE_spec _ (hj 4).1 r hr,
        (hj 0).2, (hj 1).2, (hj 2).2, (hj 3).2, (hj 4).2, Fin.sum_univ_five]
      have hrb : ∀ i : Fin 5, rwBit (c i) r =
          if (u i).testBit r = true then (if df i = 3 then 4 else if df i = 2 then 1 else 0) else 0 := fun i => by
        unfold rwBit; rw [(hcd i).1, (hcd i).2.2.1]
      rw [hrb 0, hrb 1, hrb 2, hrb 3, hrb 4]
    have hleR : ∀ r : Fin 4,
        (rwE (j 0) + rwE (j 1) + rwE (j 2) + rwE (j 3) + rwE (j 4)) / 32 ^ r.val % 32 ≤
        (rwE (j 0) + rwE (j 1) + rwE (j 2) + rwE (j 3) + rwE (j 4)) / 32 ^ (r.val + 1) % 32 := fun r => by
      rw [hvalR r.val (by omega), hvalR (r.val + 1) (by omega)]; exact hrw r
    unfold rwMono5
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨⟨⟨by simpa using hleR 0, by simpa using hleR 1⟩, by simpa using hleR 2⟩, by simpa using hleR 3⟩
  have hin0_skip : (Nat.beq (c 0 / 32 % 2 + c 1 / 32 % 2 + c 2 / 32 % 2 + c 3 / 32 % 2 + c 4 / 32 % 2) 0 &&
      !(Nat.beq (c 4 / 64) 0)) = false := by
    rw [(hcd 0).2.1, (hcd 1).2.1, (hcd 2).2.1, (hcd 3).2.1, (hcd 4).2.1, (hcd 4).1]
    rcases hin0_or with h1 | h0
    · rw [Finset.card_filter, Fin.sum_univ_five] at h1
      have hle : ∀ i : Fin 5, in0 i = if in0 i = 1 then 1 else 0 := fun i => by
        rcases hslot i with ⟨_, h2, _⟩ | ⟨_, h2, _, _, _⟩ <;> split_ifs <;> omega
      rw [beq_false _ _ (by rw [hle 0, hle 1, hle 2, hle 3, hle 4]; omega)]; rfl
    · rw [h0]; simp
  have h208 : cntEq (c 0) (c 1) (c 2) (c 3) (c 4) 208 ≤ 3 := by
    rw [Finset.card_filter, Fin.sum_univ_five] at hno208
    have heq : ∀ i : Fin 5, (c i = 208) ↔ (df i = 3 ∧ in0 i = 0 ∧ u i = 16) := fun i => by
      have := hcd i; have := hc i; constructor <;> intro h <;> omega
    unfold cntEq; simp only [heq]; exact hno208
  have h2x2_skip : (Nat.beq (cntEq (c 0) (c 1) (c 2) (c 3) (c 4) 152) 4 &&
      Nat.beq (cntEq (c 0) (c 1) (c 2) (c 3) (c 4) 176) 1) = false := by
    rw [← Bool.not_eq_true]; intro h
    obtain ⟨ha, hb⟩ := band _ _ h
    have h4 := Nat.eq_of_beq_eq_true ha
    have h1 := Nat.eq_of_beq_eq_true hb
    have heq1 : ∀ i : Fin 5, (c i = 152) ↔ (df i = 2 ∧ in0 i = 0 ∧ u i = 24) := fun i => by
      have := hcd i; have := hc i; constructor <;> intro h <;> omega
    have heq2 : ∀ i : Fin 5, (c i = 176) ↔ (df i = 2 ∧ in0 i = 1 ∧ u i = 16) := fun i => by
      have := hcd i; have := hc i; constructor <;> intro h <;> omega
    apply hno2x2
    constructor
    · rw [Finset.card_filter, Fin.sum_univ_five]; unfold cntEq at h4; simp only [heq1] at h4; exact h4
    · rw [Finset.card_filter, Fin.sum_univ_five]; unfold cntEq at h1; simp only [heq2] at h1; exact h1
  have hbody : chkBody (c 0) (c 1) (c 2) (c 3) (c 4) = true := by
    unfold chk5 at hchk5
    simp only [forceB_eq, (hj 0).2, (hj 1).2, (hj 2).2, (hj 3).2, (hj 4).2] at hchk5
    have h1 := skipIf_spec _ _ hchk5 (by rw [hrwW]; rfl)
    have h2 := skipIf_spec _ _ h1 (beq_false _ _ (by rw [(hcd 0).1, (hcd 1).1, (hcd 2).1, (hcd 3).1, (hcd 4).1]; omega))
    have h3 := skipIf_spec _ _ h2 (ble_false _ _ (by rw [(hcd 0).1, (hcd 1).1, (hcd 2).1, (hcd 3).1, (hcd 4).1]; omega))
    have h4 := skipIf_spec _ _ h3 (ble_false _ _ (by omega))
    have h5 := skipIf_spec _ _ h4 hin0_skip
    have h6 := skipIf_spec _ _ h5 (ble_false _ _ (by omega))
    exact skipIf_spec _ _ h6 h2x2_skip
  have hpair_ok : ∀ ta tb : Fin 5, chkPair (c 0) (c 1) (c 2) (c 3) (c 4) ta.val tb.val = true →
      ∃ (rev : Bool) (t2 : Finset (Fin 5)) (a : Fin 5 → ℕ),
        t2.card ≤ 2 ∧
        (∀ i : Fin 5, df i = 4 → i ∈ t2) ∧
        (∀ i : Fin 5, ∀ t : Fin 6, (a i).testBit t.val = true → 0 < df i ∧
          (if t.val = 0 then in0 i = 0 else (u i).testBit (if rev then 5 - t.val else t.val - 1) = false)) ∧
        (∀ i : Fin 5, (Finset.univ.filter fun t : Fin 6 => (a i).testBit t.val = true).card =
          if 0 < df i then 2 * df i - 2 - (if i ∈ t2 then 1 else 0) else 0) ∧
        (∀ t : Fin 6, ∀ b : Fin 5, (Finset.univ.filter fun i : Fin 5 =>
          (a i).testBit t.val = true ∧
          (let base := 1 + if i ∈ t2 then 1 else 0
           let fut := (Finset.univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card
           (if t.val = 0 then base + fut - 3 else base + fut) ≤ b.val)).card ≤ b.val) := by
    intro ta tb hpair
    unfold chkPair at hpair
    obtain ⟨ht2ok, hpr_or⟩ := band _ _ hpair
    have hrev : ∃ rev : Bool, chkPR (c 0) (c 1) (c 2) (c 3) (c 4) ta.val tb.val rev = true := by
      rcases bor _ _ hpr_or with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    obtain ⟨rev, hpr⟩ := hrev
    unfold chkPR at hpr; rw [forceB_eq] at hpr
    have hgood := (band _ _ hpr).2
    generalize solvePR (c 0) (c 1) (c 2) (c 3) (c 4) ta.val tb.val rev = R at hgood
    have hm : ∀ k, R / 64 ^ k % 64 < 64 := fun k => Nat.mod_lt _ (by norm_num)
    obtain ⟨⟨g0, g1, g2, g3, g4⟩, hst⟩ :=
      goodPR_spec _ _ _ _ _ _ _ _ _ _ _ _ _ (hm 0) (hm 1) (hm 2) (hm 3) (hm 4) (by simpa using hgood)
    let a : Fin 5 → ℕ := fun i => R / 64 ^ i.val % 64
    let t2 : Finset (Fin 5) := {ta, tb}
    have hg : ∀ i : Fin 5, slotG (c i) (a i) ta.val tb.val i.val rev = true := fin5_all _ g0 g1 g2 g3 g4
    have hinT2_iff : ∀ i : Fin 5, inT2 ta.val tb.val i.val = if i ∈ t2 then 1 else 0 := fun i => by
      unfold inT2; simp only [t2, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    refine ⟨rev, t2, a, Finset.card_le_two, ?_, ?_, ?_, ?_⟩
    · unfold t2Ok at ht2ok
      have ⟨a1, q4⟩ := band _ _ ht2ok
      have ⟨a2, q3⟩ := band _ _ a1
      have ⟨a3, q2⟩ := band _ _ a2
      have ⟨q0, q1⟩ := band _ _ a3
      have hget : ∀ i : Fin 5, (!(Nat.beq (c i / 64) 4) || Nat.beq (inT2 ta.val tb.val i.val) 1) = true →
          df i = 4 → i ∈ t2 := fun i hi hdf4 => by
        rcases bor _ _ hi with ha | hb
        · rw [(hcd i).1, hdf4] at ha; simp at ha
        · have h1 := Nat.eq_of_beq_eq_true hb
          rw [hinT2_iff i] at h1; by_contra hnot; rw [if_neg hnot] at h1; omega
      exact fin5_all (fun i => df i = 4 → i ∈ t2) (hget 0 q0) (hget 1 q1) (hget 2 q2) (hget 3 q3) (hget 4 q4)
    · intro i t hbit
      obtain ⟨h1, h2⟩ := (slotG_spec _ _ _ _ _ _ (hcd i).2.2.2 (hg i)).1 t.val t.2 hbit
      rw [(hcd i).2.1, (hcd i).2.2.1] at h2
      exact ⟨by have := (hcd i).1; omega, h2⟩
    · intro i
      rw [pop6_spec (a i) (hm i.val), (slotG_spec _ _ _ _ _ _ (hcd i).2.2.2 (hg i)).2]
      unfold remOf
      rw [(hcd i).1, hinT2_iff i]
      have hc0_iff : (c i = 0) ↔ (df i = 0) := by
        have := hcd i; have := hc i
        rcases hslot i with ⟨h1, h2, h3⟩ | ⟨h1, _, _, _, _⟩ <;> omega
      split_ifs with h1 h2 h3 <;> simp only [hc0_iff] at * <;> omega
    · intro t b
      have h := hst t.val t.2 b.val b.2
      have hkey : ∀ i : Fin 5,
          (if (a i).testBit t.val = true ∧
              (let base := 1 + if i ∈ t2 then 1 else 0
               let fut := (Finset.univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card
               (if t.val = 0 then base + fut - 3 else base + fut) ≤ b.val) then 1 else 0) =
          specDig (isTOf (c i) ta.val tb.val i.val) (a i) t.val b.val := fun i => by
        unfold specDig isTOf
        rw [fut_spec (a i) (hm i.val) t]
        by_cases hbit : (a i).testBit t.val = true
        · have hc_ge : 64 ≤ c i := ((slotG_spec _ _ _ _ _ _ (hcd i).2.2.2 (hg i)).1 t.val t.2 hbit).1
          have hne0 : c i ≠ 0 := by omega
          simp only [hbit, hne0, ↓reduceIte, hinT2_iff i, true_and]
        · simp [hbit]
      rw [Finset.card_filter, Fin.sum_univ_five, hkey 0, hkey 1, hkey 2, hkey 3, hkey 4]
      exact h
  unfold chkBody at hbody
  rcases bor _ _ hbody with h | h; swap; · exact hpair_ok 3 4 h
  rcases bor _ _ h with h | h; swap; · exact hpair_ok 2 4 h
  rcases bor _ _ h with h | h; swap; · exact hpair_ok 2 3 h
  rcases bor _ _ h with h | h; swap; · exact hpair_ok 1 4 h
  rcases bor _ _ h with h | h; swap; · exact hpair_ok 1 3 h
  rcases bor _ _ h with h | h; swap; · exact hpair_ok 1 2 h
  rcases bor _ _ h with h | h; swap; · exact hpair_ok 0 4 h
  rcases bor _ _ h with h | h; swap; · exact hpair_ok 0 3 h
  rcases bor _ _ h with h | h; swap; · exact hpair_ok 0 2 h
  exact hpair_ok 0 1 h

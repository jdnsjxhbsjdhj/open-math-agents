import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-!
# Finite 5-slot `k = 7` schedule proof (`H2.R1.H1`) by kernel-checked computation

Verifies all 2,430 valid sorted 5-slot tuples on `Fin 6` using a compact 2-row base-16 score table
`TAB`, an untrusted backtracking solver `solveSR`, and a trusted checker `goodSR`, via `decide +kernel`.
-/

namespace E19H2Sched1

noncomputable def forceB (x : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun n _ => k (n + 1)) x
noncomputable def forceBB (x : Bool) (k : Bool → Bool) : Bool := Bool.rec (k false) (k true) x
noncomputable def forceN (x : ℕ) (k : ℕ → ℕ) : ℕ := Nat.rec (k 0) (fun n _ => k (n + 1)) x
noncomputable def allLt (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun k ih => p k && ih) n
def skipIf (b x : Bool) : Bool := bif b then true else x

def TAB : ℕ := 0x111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100000000100000000000000111001100000000100000000000000111001100000000100000000000000111001100000000100000000000000111001100000000000001000000000111001100000000000001000000000111001100000000000000000010000111001100000000000000000000000111000000011000100000000000000111000000011000100000000000000111000000011000100000000000000111000000011000100000000000000111000000011000000001000000000111000000011000000001000000000111000000011000000000000010000111000000011000000000000000000111000000000000110001000000000111000000000000110001000000000111000000000000110000000010000111000000000000110000000000000111000000000000000001100010000111000000000000000001100000000111000000000000000000000011000111000000000000000000000000000000001110011000100000000000000000001110011000100000000000000000001110011000100000000000000000001110011000100000000000000000001110011000000001000000000000001110011000000001000000000000001110011000000000000010000000001110011000000000000000000000001110000000110001000000000000001110000000110001000000000000001110000000110000000010000000001110000000110000000000000000001110000000000001100010000000001110000000000001100000000000001110000000000000000011000000001110000000000000000000000000000000011100110001000000000000000000011100110001000000000000000000011100110000000010000000000000011100110000000000000000000000011100000001100010000000000000011100000001100000000000000000011100000000000011000000000000011100000000000000000000000000000000111001100010000000000000000000111001100000000000000000000000111000000011000000000000000000111000000000000000000000000000000001110011000000000000000000000001110000000000000000000000000000000011100000000000000000000000000000000111101110011000100000000000000111101110011000100000000000000111101110011000100000000000000111101110011000100000000000000111101110011000000001000000000111101110011000000001000000000111101110011000000000000010000111101110011000000000000000000111101110000000110001000000000111101110000000110001000000000111101110000000110000000010000111101110000000110000000000000111101110000000000001100010000111101110000000000001100000000111101110000000000000000011000111101110000000000000000000000111100000011100110001000000000111100000011100110001000000000111100000011100110000000010000111100000011100110000000000000111100000011100000001100010000111100000011100000001100000000111100000011100000000000011000111100000011100000000000000000111100000000000111001100010000111100000000000111001100000000111100000000000111000000011000111100000000000111000000000000111100000000000000001110011000111100000000000000001110000000111100000000000000000000011100111100000000000000000000000000000001111011100110001000000000000001111011100110001000000000000001111011100110000000010000000001111011100110000000000000000001111011100000001100010000000001111011100000001100000000000001111011100000000000011000000001111011100000000000000000000001111000000111001100010000000001111000000111001100000000000001111000000111000000011000000001111000000111000000000000000001111000000000001110011000000001111000000000001110000000000001111000000000000000011100000001111000000000000000000000000000000011110111001100010000000000000011110111001100000000000000000011110111000000011000000000000011110111000000000000000000000011110000001110011000000000000011110000001110000000000000000011110000000000011100000000000011110000000000000000000000000000000111101110011000000000000000000111101110000000000000000000000111100000011100000000000000000111100000000000000000000000000000001111011100000000000000000000001111000000000000000000000000000000011110000000000000000000000000000000
def CANDS : ℕ := 0x3f0000000000000000000007efdfbf7e00000000f5db75e9ebb6ecf5db9ebc1cb34e4d559969c8e59a9aacc72d3800000000314624a3114946218a4a30000000000000000000000042108420000000000000000000000000000000
def CNT : ℕ := 0x4cfa3cc1
def TK : ℕ := 512448416400392388386385352336328324322321304296292290289280276274273268266265262261259000
def RWTBL : ℕ := 0x200000000400000000800000001000000002000000004080000000100000000200000000400000000800000001084000002008000080010002000020080000040108000004010000100020004000040008400000200800008001000010800000401000000840000000
def BIAS : ℕ := 0x345673456734567345673456734567
def M8 : ℕ := 0x888888888888888888888888888888
def MASK30 : ℕ := 0xffffffffffffffffffffffffffffff
def NN : ℕ := 30
def FAIL : ℕ := 1073741824

def tabE (isS m : ℕ) : ℕ := TAB / 16 ^ (30 * (64 * isS + m)) % 16 ^ 30
def tblK (j : ℕ) : ℕ := TK / 1000 ^ j % 1000
def rwE (j : ℕ) : ℕ := RWTBL / 2 ^ (30 * j) % 1073741824

def pop6 (m : ℕ) : ℕ := m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 + m / 16 % 2 + m / 32 % 2

def rev6 (u : ℕ) : ℕ :=
  u % 2 * 32 + u / 2 % 2 * 16 + u / 4 % 2 * 8 + u / 8 % 2 * 4 + u / 16 % 2 * 2 + u / 32 % 2

def remOf (c sN k : ℕ) : ℕ :=
  if c = 0 then 0 else 2 * (c / 128) - 2 + c / 64 % 2 - (if sN = k then 1 else 0)

def isSOf (c sN k : ℕ) : ℕ :=
  if c = 0 then 0 else if sN = k then 1 else 0

def uOf (c : ℕ) (rev : Bool) : ℕ := bif rev then rev6 (c % 64) else c % 64

/-- Untrusted backtracking search over candidate masks for one slot. -/
noncomputable def findC (rem isS u S : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  Nat.rec FAIL (fun i ih =>
    forceN (CANDS / 64 ^ (20 * rem + i) % 64) fun m =>
      bif Nat.beq (Nat.land m u) 0 then
        forceN (S + tabE isS m) fun S' =>
          bif Nat.beq (Nat.land (S' + BIAS) M8) 0 then
            forceN (k m S') fun res => bif Nat.beq res FAIL then ih else res
          else ih
      else ih) (CNT / 32 ^ rem % 32)

noncomputable def stepS (kk c sN : ℕ) (rev : Bool) (acc S : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  bif Nat.beq c 0 then k acc S
  else
    forceN (remOf c sN kk) fun rem =>
      forceN (isSOf c sN kk) fun isS =>
        forceN (uOf c rev) fun u =>
          findC rem isS u S fun m S' =>
            forceN (acc + m * 64 ^ kk) fun acc' => k acc' S'

noncomputable def solveSR (c0 c1 c2 c3 c4 sN : ℕ) (rev : Bool) : ℕ :=
  stepS 0 c0 sN rev 0 0 fun a S =>
  stepS 1 c1 sN rev a S fun a S =>
  stepS 2 c2 sN rev a S fun a S =>
  stepS 3 c3 sN rev a S fun a S =>
  stepS 4 c4 sN rev a S fun a _ => a

def slotG (c m sN k : ℕ) (rev : Bool) : Bool :=
  Nat.beq (Nat.land m (uOf c rev)) 0 &&
  Nat.beq (pop6 m) (remOf c sN k) &&
  (Nat.ble 128 c || Nat.beq m 0)

noncomputable def goodSR (c0 c1 c2 c3 c4 sN : ℕ) (rev : Bool) (m0 m1 m2 m3 m4 : ℕ) : Bool :=
  slotG c0 m0 sN 0 rev && slotG c1 m1 sN 1 rev && slotG c2 m2 sN 2 rev &&
  slotG c3 m3 sN 3 rev && slotG c4 m4 sN 4 rev &&
  forceB (tabE (isSOf c0 sN 0) m0 + tabE (isSOf c1 sN 1) m1 + tabE (isSOf c2 sN 2) m2 +
      tabE (isSOf c3 sN 3) m3 + tabE (isSOf c4 sN 4) m4) fun S =>
    allLt 30 fun j => Nat.ble (S / 16 ^ j % 16) (j % 5)

noncomputable def chkSR (c0 c1 c2 c3 c4 sN : ℕ) (rev : Bool) : Bool :=
  forceB (solveSR c0 c1 c2 c3 c4 sN rev) fun R =>
    !(Nat.beq R FAIL) &&
    goodSR c0 c1 c2 c3 c4 sN rev
      (R % 64) (R / 64 % 64) (R / 4096 % 64) (R / 262144 % 64) (R / 16777216 % 64)

noncomputable def chkS (c0 c1 c2 c3 c4 sN : ℕ) : Bool :=
  chkSR c0 c1 c2 c3 c4 sN false || chkSR c0 c1 c2 c3 c4 sN true

def rwMono (W : ℕ) : Bool :=
  Nat.ble (W % 32) (W / 32 % 32) &&
  Nat.ble (W / 32 % 32) (W / 1024 % 32) &&
  Nat.ble (W / 1024 % 32) (W / 32768 % 32) &&
  Nat.ble (W / 32768 % 32) (W / 1048576 % 32) &&
  Nat.ble (W / 1048576 % 32) (W / 33554432 % 32)

def cntEq (c0 c1 c2 c3 c4 v : ℕ) : ℕ :=
  (if c0 = v then 1 else 0) + (if c1 = v then 1 else 0) + (if c2 = v then 1 else 0) +
  (if c3 = v then 1 else 0) + (if c4 = v then 1 else 0)

def cntDf (c0 c1 c2 c3 c4 d : ℕ) : ℕ :=
  (if c0 / 128 = d then 1 else 0) + (if c1 / 128 = d then 1 else 0) +
  (if c2 / 128 = d then 1 else 0) + (if c3 / 128 = d then 1 else 0) + (if c4 / 128 = d then 1 else 0)

def cntOut6 (c0 c1 c2 c3 c4 : ℕ) : ℕ :=
  (if 0 < c0 / 128 ∧ c0 / 64 % 2 = 0 then 1 else 0) +
  (if 0 < c1 / 128 ∧ c1 / 64 % 2 = 0 then 1 else 0) +
  (if 0 < c2 / 128 ∧ c2 / 64 % 2 = 0 then 1 else 0) +
  (if 0 < c3 / 128 ∧ c3 / 64 % 2 = 0 then 1 else 0) +
  (if 0 < c4 / 128 ∧ c4 / 64 % 2 = 0 then 1 else 0)

def sOkM1 (c nOut6 : ℕ) : Bool :=
  Nat.ble 1 (c / 128) && (!(Nat.beq nOut6 4) || Nat.beq (c / 64 % 2) 0)

noncomputable def chkBody (c0 c1 c2 c3 c4 : ℕ) : Bool :=
  forceB (cntOut6 c0 c1 c2 c3 c4) fun nOut6 =>
    if Nat.ble nOut6 4 then
      (sOkM1 c0 nOut6 && chkS c0 c1 c2 c3 c4 0) ||
      (sOkM1 c1 nOut6 && chkS c0 c1 c2 c3 c4 1) ||
      (sOkM1 c2 nOut6 && chkS c0 c1 c2 c3 c4 2) ||
      (sOkM1 c3 nOut6 && chkS c0 c1 c2 c3 c4 3) ||
      (sOkM1 c4 nOut6 && chkS c0 c1 c2 c3 c4 4)
    else if Nat.beq (cntDf c0 c1 c2 c3 c4 3) 3 then
      (!(Nat.beq (c0 / 128) 3) || chkS c0 c1 c2 c3 c4 0) &&
      (!(Nat.beq (c1 / 128) 3) || chkS c0 c1 c2 c3 c4 1) &&
      (!(Nat.beq (c2 / 128) 3) || chkS c0 c1 c2 c3 c4 2) &&
      (!(Nat.beq (c3 / 128) 3) || chkS c0 c1 c2 c3 c4 3) &&
      (!(Nat.beq (c4 / 128) 3) || chkS c0 c1 c2 c3 c4 4)
    else
      forceBB (chkS c0 c1 c2 c3 c4 0) fun b0 =>
      forceBB (chkS c0 c1 c2 c3 c4 1) fun b1 =>
      forceBB (chkS c0 c1 c2 c3 c4 2) fun b2 =>
      forceBB (chkS c0 c1 c2 c3 c4 3) fun b3 =>
        (b0 && b1 && b2 && b3) ||
        (forceBB (chkS c0 c1 c2 c3 c4 4) fun b4 =>
          b4 && ((b1 && b2 && b3) || (b0 && b2 && b3) || (b0 && b1 && b3) || (b0 && b1 && b2)))

noncomputable def chk5 (j0 j1 j2 j3 j4 : ℕ) : Bool :=
  forceB (rwE j0 + rwE j1 + rwE j2 + rwE j3 + rwE j4) fun W =>
    skipIf (!(rwMono W)) <|
    forceB (tblK j0) fun c0 => forceB (tblK j1) fun c1 => forceB (tblK j2) fun c2 =>
    forceB (tblK j3) fun c3 => forceB (tblK j4) fun c4 =>
    skipIf (Nat.beq (c0 / 128 + c1 / 128 + c2 / 128 + c3 / 128 + c4 / 128) 0) <|
    skipIf (Nat.ble 14 (c0 / 128 + c1 / 128 + c2 / 128 + c3 / 128 + c4 / 128)) <|
    skipIf (Nat.ble 3 (cntDf c0 c1 c2 c3 c4 4)) <|
    skipIf (Nat.ble 2 (c0 / 64 % 2 + c1 / 64 % 2 + c2 / 64 % 2 + c3 / 64 % 2 + c4 / 64 % 2)) <|
    skipIf (Nat.ble 4 (cntEq c0 c1 c2 c3 c4 416)) <|
    skipIf (Nat.ble 5 (cntEq c0 c1 c2 c3 c4 304)) <|
    chkBody c0 c1 c2 c3 c4

noncomputable def chkFrom (lo hi : ℕ) : Bool :=
  allLt (hi - lo) fun j => forceB (lo + j) fun j0 => forceB (tblK j0) fun c0 =>
  allLt (j0 + 1) fun j1 => forceB (tblK j1) fun c1 =>
  skipIf (Nat.ble 14 (c0 / 128 + c1 / 128)) <|
  skipIf (Nat.ble 2 (c0 / 64 % 2 + c1 / 64 % 2)) <|
  allLt (j1 + 1) fun j2 => forceB (tblK j2) fun c2 =>
  skipIf (Nat.ble 14 (c0 / 128 + c1 / 128 + c2 / 128)) <|
  skipIf (Nat.ble 2 (c0 / 64 % 2 + c1 / 64 % 2 + c2 / 64 % 2)) <|
  skipIf (Nat.ble 3 ((if c0 / 128 = 4 then 1 else 0) + (if c1 / 128 = 4 then 1 else 0) + (if c2 / 128 = 4 then 1 else 0))) <|
  allLt (j2 + 1) fun j3 => forceB (tblK j3) fun c3 =>
  skipIf (Nat.ble 14 (c0 / 128 + c1 / 128 + c2 / 128 + c3 / 128)) <|
  skipIf (Nat.ble 2 (c0 / 64 % 2 + c1 / 64 % 2 + c2 / 64 % 2 + c3 / 64 % 2)) <|
  allLt (j3 + 1) fun j4 => chk5 j0 j1 j2 j3 j4

-- Specification side

def specDig (isS m t b : ℕ) : ℕ :=
  if m.testBit t = true ∧ 1 + isS + pop6 (m / 2 ^ (t + 1)) ≤ b then 1 else 0

noncomputable def tabChk : Bool :=
  allLt 2 fun isS => allLt 64 fun m =>
    allLt 6 fun t => allLt 5 fun b =>
      Nat.beq (tabE isS m / 16 ^ (5 * t + b) % 16) (specDig isS m t b)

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
theorem fut_spec : ∀ m, m < 64 → ∀ t : Fin 6,
    (Finset.univ.filter fun t' : Fin 6 => t < t' ∧ m.testBit t'.val = true).card =
      pop6 (m / 2 ^ (t.val + 1)) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rev6_bit : ∀ u, u < 64 → ∀ t, t < 6 → (rev6 u).testBit t = u.testBit (5 - t) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tbl_mem : ∀ c, c < 640 →
    (c = 0 ∨ ((c / 128 = 2 ∨ c / 128 = 3 ∨ c / 128 = 4) ∧ c / 64 % 2 ≤ 1 ∧
      (c / 128 = 4 → c / 64 % 2 = 0) ∧ pop6 (c % 64) = 4 - c / 128 - c / 64 % 2)) →
    ∃ j, j < NN ∧ tblK j = c := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tbl_mono : ∀ j, j < NN → ∀ j', j' < NN → tblK j' ≤ tblK j → j' ≤ j := by
  decide +kernel

def rwBit (c r : ℕ) : ℕ :=
  if (c % 64).testBit r = true then (if c / 128 = 3 then 4 else if c / 128 = 2 then 1 else 0) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rwE_spec : ∀ j, j < NN → ∀ r, r < 6 → rwE j / 32 ^ r % 32 = rwBit (tblK j) r := by
  decide +kernel

theorem forceB_eq (x : ℕ) (k : ℕ → Bool) : forceB x k = k x := by cases x <;> rfl
theorem forceBB_eq (x : Bool) (k : Bool → Bool) : forceBB x k = k x := by cases x <;> rfl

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

theorem tab_spec (isS m t b : ℕ) (his : isS < 2) (hm : m < 64) (ht : t < 6) (hb : b < 5) :
    tabE isS m / 16 ^ (5 * t + b) % 16 = specDig isS m t b := by
  have h := allLt_spec _ _ (allLt_spec _ _ tabChk_ok.2 isS his) m hm
  exact Nat.eq_of_beq_eq_true (allLt_spec _ _ (allLt_spec _ _ h t ht) b hb)

theorem tab_dig_le (isS m j : ℕ) (his : isS < 2) (hm : m < 64) (hj : j < 30) :
    tabE isS m / 16 ^ j % 16 ≤ 1 := by
  have h := tab_spec isS m (j / 5) (j % 5) his hm (by omega) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod j 5] at h
  rw [h]; unfold specDig; split_ifs <;> omega

theorem isSOf_lt (c sN k : ℕ) : isSOf c sN k < 2 := by
  unfold isSOf; split_ifs <;> omega

theorem slotG_spec (c m sN k : ℕ) (rev : Bool) (h : slotG c m sN k rev = true) :
    (∀ t, t < 6 → m.testBit t = true → (c % 64).testBit (if rev then 5 - t else t) = false ∧ 128 ≤ c) ∧
    pop6 m = remOf c sN k := by
  unfold slotG at h
  obtain ⟨h12, h3⟩ := band _ _ h
  obtain ⟨h1, h2⟩ := band _ _ h12
  refine ⟨fun t ht hbit => ?_, Nat.eq_of_beq_eq_true h2⟩
  have hand : m &&& uOf c rev = 0 := Nat.eq_of_beq_eq_true h1
  have htb := congrArg (fun x => x.testBit t) hand
  simp only [Nat.testBit_and, Nat.zero_testBit, hbit, Bool.true_and] at htb
  constructor
  · cases rev
    · simpa [uOf] using htb
    · have hu64 : c % 64 < 64 := Nat.mod_lt _ (by norm_num)
      simpa [uOf, rev6_bit (c % 64) hu64 t ht] using htb
  · rcases bor _ _ h3 with h3a | h3b
    · exact Nat.le_of_ble_eq_true h3a
    · have hm0 := Nat.eq_of_beq_eq_true h3b
      rw [hm0, Nat.zero_testBit] at hbit; exact absurd hbit Bool.false_ne_true

theorem goodSR_spec (c0 c1 c2 c3 c4 sN : ℕ) (rev : Bool) (m0 m1 m2 m3 m4 : ℕ)
    (hm0 : m0 < 64) (hm1 : m1 < 64) (hm2 : m2 < 64) (hm3 : m3 < 64) (hm4 : m4 < 64)
    (h : goodSR c0 c1 c2 c3 c4 sN rev m0 m1 m2 m3 m4 = true) :
    (slotG c0 m0 sN 0 rev = true ∧ slotG c1 m1 sN 1 rev = true ∧ slotG c2 m2 sN 2 rev = true ∧
      slotG c3 m3 sN 3 rev = true ∧ slotG c4 m4 sN 4 rev = true) ∧
    ∀ t, t < 6 → ∀ b, b < 5 →
      specDig (isSOf c0 sN 0) m0 t b + specDig (isSOf c1 sN 1) m1 t b +
      specDig (isSOf c2 sN 2) m2 t b + specDig (isSOf c3 sN 3) m3 t b +
      specDig (isSOf c4 sN 4) m4 t b ≤ b := by
  unfold goodSR at h
  simp only [forceB_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, hall⟩ := h
  have dig : ∀ j, j < 30 →
      tabE (isSOf c0 sN 0) m0 / 16 ^ j % 16 + tabE (isSOf c1 sN 1) m1 / 16 ^ j % 16 +
      tabE (isSOf c2 sN 2) m2 / 16 ^ j % 16 + tabE (isSOf c3 sN 3) m3 / 16 ^ j % 16 +
      tabE (isSOf c4 sN 4) m4 / 16 ^ j % 16 < 16 := by
    intro j hj
    have q0 := tab_dig_le (isSOf c0 sN 0) m0 j (isSOf_lt c0 sN 0) hm0 hj
    have q1 := tab_dig_le (isSOf c1 sN 1) m1 j (isSOf_lt c1 sN 1) hm1 hj
    have q2 := tab_dig_le (isSOf c2 sN 2) m2 j (isSOf_lt c2 sN 2) hm2 hj
    have q3 := tab_dig_le (isSOf c3 sN 3) m3 j (isSOf_lt c3 sN 3) hm3 hj
    have q4 := tab_dig_le (isSOf c4 sN 4) m4 j (isSOf_lt c4 sN 4) hm4 hj
    omega
  have nc := nocarry5_base 16 _ _ _ _ _ 30 (by norm_num) dig
  refine ⟨⟨g0, g1, g2, g3, g4⟩, fun t ht b hb => ?_⟩
  have hj : 5 * t + b < 30 := by omega
  have h1 := Nat.le_of_ble_eq_true (allLt_spec _ _ hall (5 * t + b) hj)
  rw [nc (5 * t + b) (by omega)] at h1
  have hmod : (5 * t + b) % 5 = b := by omega
  rw [hmod] at h1
  have e0 := tab_spec (isSOf c0 sN 0) m0 t b (isSOf_lt c0 sN 0) hm0 ht hb
  have e1 := tab_spec (isSOf c1 sN 1) m1 t b (isSOf_lt c1 sN 1) hm1 ht hb
  have e2 := tab_spec (isSOf c2 sN 2) m2 t b (isSOf_lt c2 sN 2) hm2 ht hb
  have e3 := tab_spec (isSOf c3 sN 3) m3 t b (isSOf_lt c3 sN 3) hm3 ht hb
  have e4 := tab_spec (isSOf c4 sN 4) m4 t b (isSOf_lt c4 sN 4) hm4 ht hb
  have hd := dig (5 * t + b) hj
  have hdiv : (tabE (isSOf c0 sN 0) m0 / 16 ^ (5 * t + b) + tabE (isSOf c1 sN 1) m1 / 16 ^ (5 * t + b) +
      tabE (isSOf c2 sN 2) m2 / 16 ^ (5 * t + b) + tabE (isSOf c3 sN 3) m3 / 16 ^ (5 * t + b) +
      tabE (isSOf c4 sN 4) m4 / 16 ^ (5 * t + b)) % 16 =
      tabE (isSOf c0 sN 0) m0 / 16 ^ (5 * t + b) % 16 + tabE (isSOf c1 sN 1) m1 / 16 ^ (5 * t + b) % 16 +
      tabE (isSOf c2 sN 2) m2 / 16 ^ (5 * t + b) % 16 + tabE (isSOf c3 sN 3) m3 / 16 ^ (5 * t + b) % 16 +
      tabE (isSOf c4 sN 4) m4 / 16 ^ (5 * t + b) % 16 := by omega
  rw [hdiv, e0, e1, e2, e3, e4] at h1
  exact h1

theorem chk_spec (j0 j1 j2 j3 j4 : ℕ) (h0 : j0 < NN) (h1 : j1 ≤ j0) (h2 : j2 ≤ j1)
    (h3 : j3 ≤ j2) (h4 : j4 ≤ j3)
    (hd : tblK j0 / 128 + tblK j1 / 128 + tblK j2 / 128 + tblK j3 / 128 + tblK j4 / 128 ≤ 13)
    (hf : tblK j0 / 64 % 2 + tblK j1 / 64 % 2 + tblK j2 / 64 % 2 + tblK j3 / 64 % 2 + tblK j4 / 64 % 2 ≤ 1)
    (h4s : (if tblK j0 / 128 = 4 then 1 else 0) + (if tblK j1 / 128 = 4 then 1 else 0) +
      (if tblK j2 / 128 = 4 then 1 else 0) ≤ 2) :
    chk5 j0 j1 j2 j3 j4 = true := by
  have hc := chkAll_ok.2
  unfold chkFrom at hc
  simp only [forceB_eq, Nat.zero_add] at hc
  have e0 := allLt_spec _ _ hc j0 (by omega)
  have e1 := allLt_spec _ _ e0 j1 (by omega)
  have e1a := skipIf_spec _ _ e1 (ble_false _ _ (by omega))
  have e1b := skipIf_spec _ _ e1a (ble_false _ _ (by omega))
  have e2 := allLt_spec _ _ e1b j2 (by omega)
  have e2a := skipIf_spec _ _ e2 (ble_false _ _ (by omega))
  have e2b := skipIf_spec _ _ e2a (ble_false _ _ (by omega))
  have e2c := skipIf_spec _ _ e2b (ble_false _ _ (by omega))
  have e3 := allLt_spec _ _ e2c j3 (by omega)
  have e3a := skipIf_spec _ _ e3 (ble_false _ _ (by omega))
  have e3b := skipIf_spec _ _ e3a (ble_false _ _ (by omega))
  exact allLt_spec _ _ e3b j4 (by omega)

end E19H2Sched1

open E19H2Sched1 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro df in6 u hord hslot hsumd h4le hin6le hrw hno416 hno304
  obtain ⟨c, hc⟩ : ∃ c : Fin 5 → ℕ, ∀ i, c i = 128 * df i + 64 * in6 i + u i := ⟨_, fun _ => rfl⟩
  have hcd : ∀ i, c i / 128 = df i ∧ c i / 64 % 2 = in6 i ∧ c i % 64 = u i ∧ c i < 640 := fun i => by
    have hci := hc i
    rcases hslot i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, _⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hval : ∀ i, c i = 0 ∨ ((c i / 128 = 2 ∨ c i / 128 = 3 ∨ c i / 128 = 4) ∧
      c i / 64 % 2 ≤ 1 ∧ (c i / 128 = 4 → c i / 64 % 2 = 0) ∧
      pop6 (c i % 64) = 4 - c i / 128 - c i / 64 % 2) := fun i => by
    obtain ⟨e1, e2, e3, _⟩ := hcd i
    rcases hslot i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · left; have := hc i; omega
    · right; rw [e1, e2, e3, ← pop6_spec (u i) h4]; exact ⟨h1, h2, h3, h5⟩
  choose j hj using fun i => tbl_mem (c i) (hcd i).2.2.2 (hval i)
  have hjm : ∀ i i' : Fin 5, i ≤ i' → j i' ≤ j i := fun i i' hii => by
    apply tbl_mono (j i) (hj i).1 (j i') (hj i').1
    rw [(hj i).2, (hj i').2, hc i, hc i']
    exact hord i i' hii
  have hsumd5 := hsumd; rw [Fin.sum_univ_five] at hsumd5
  have h4le5 : cntDf (c 0) (c 1) (c 2) (c 3) (c 4) 4 ≤ 2 := by
    rw [Finset.card_filter, Fin.sum_univ_five] at h4le
    unfold cntDf; rw [(hcd 0).1, (hcd 1).1, (hcd 2).1, (hcd 3).1, (hcd 4).1]; exact h4le
  have hin6_5 : in6 0 + in6 1 + in6 2 + in6 3 + in6 4 ≤ 1 := by
    rw [Finset.card_filter, Fin.sum_univ_five] at hin6le
    have hle : ∀ i : Fin 5, in6 i = if in6 i = 1 then 1 else 0 := fun i => by
      rcases hslot i with ⟨_, h2, _⟩ | ⟨_, h2, _, _, _⟩ <;> split_ifs <;> omega
    rw [hle 0, hle 1, hle 2, hle 3, hle 4]; exact hin6le
  have hchk5 := chk_spec (j 0) (j 1) (j 2) (j 3) (j 4) (hj 0).1 (hjm 0 1 (by decide))
    (hjm 1 2 (by decide)) (hjm 2 3 (by decide)) (hjm 3 4 (by decide))
    (by rw [(hj 0).2, (hj 1).2, (hj 2).2, (hj 3).2, (hj 4).2, (hcd 0).1, (hcd 1).1, (hcd 2).1, (hcd 3).1, (hcd 4).1]; omega)
    (by rw [(hj 0).2, (hj 1).2, (hj 2).2, (hj 3).2, (hj 4).2, (hcd 0).2.1, (hcd 1).2.1, (hcd 2).2.1, (hcd 3).2.1, (hcd 4).2.1]; omega)
    (by rw [(hj 0).2, (hj 1).2, (hj 2).2]; unfold cntDf at h4le5; omega)
  -- Unpack chk5 -> chkBody
  have hrwW : rwMono (rwE (j 0) + rwE (j 1) + rwE (j 2) + rwE (j 3) + rwE (j 4)) = true := by
    have hdig : ∀ r, r < 6 → rwE (j 0) / 32 ^ r % 32 + rwE (j 1) / 32 ^ r % 32 +
        rwE (j 2) / 32 ^ r % 32 + rwE (j 3) / 32 ^ r % 32 + rwE (j 4) / 32 ^ r % 32 < 32 := by
      intro r hr
      have e0 := rwE_spec (j 0) (hj 0).1 r hr; have e1 := rwE_spec (j 1) (hj 1).1 r hr
      have e2 := rwE_spec (j 2) (hj 2).1 r hr; have e3 := rwE_spec (j 3) (hj 3).1 r hr
      have e4 := rwE_spec (j 4) (hj 4).1 r hr
      have hle4 : ∀ x, rwBit x r ≤ 4 := fun x => by unfold rwBit; split_ifs <;> omega
      have l0 := hle4 (tblK (j 0)); have l1 := hle4 (tblK (j 1)); have l2 := hle4 (tblK (j 2))
      have l3 := hle4 (tblK (j 3)); have l4 := hle4 (tblK (j 4))
      omega
    have nc := nocarry5_base 32 _ _ _ _ _ 6 (by norm_num) hdig
    have hvalR : ∀ r, r < 6 →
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
    have hleR : ∀ r : Fin 5,
        (rwE (j 0) + rwE (j 1) + rwE (j 2) + rwE (j 3) + rwE (j 4)) / 32 ^ r.val % 32 ≤
        (rwE (j 0) + rwE (j 1) + rwE (j 2) + rwE (j 3) + rwE (j 4)) / 32 ^ (r.val + 1) % 32 := fun r => by
      rw [hvalR r.val (by omega), hvalR (r.val + 1) (by omega)]; exact hrw r
    unfold rwMono
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨⟨⟨⟨by simpa using hleR 0, by simpa using hleR 1⟩, by simpa using hleR 2⟩, by simpa using hleR 3⟩, by simpa using hleR 4⟩
  have h416 : cntEq (c 0) (c 1) (c 2) (c 3) (c 4) 416 ≤ 3 := by
    rw [Finset.card_filter, Fin.sum_univ_five] at hno416
    have heq : ∀ i : Fin 5, (c i = 416) ↔ (df i = 3 ∧ in6 i = 0 ∧ u i = 32) := fun i => by
      have := hcd i; have := hc i; constructor <;> intro h <;> omega
    unfold cntEq; simp only [heq]; exact hno416
  have h304 : cntEq (c 0) (c 1) (c 2) (c 3) (c 4) 304 ≤ 4 := by
    rw [Finset.card_filter, Fin.sum_univ_five] at hno304
    have heq : ∀ i : Fin 5, (c i = 304) ↔ (df i = 2 ∧ in6 i = 0 ∧ u i = 48) := fun i => by
      have := hcd i; have := hc i; constructor <;> intro h <;> omega
    unfold cntEq; simp only [heq]; exact hno304
  have hbody : chkBody (c 0) (c 1) (c 2) (c 3) (c 4) = true := by
    unfold chk5 at hchk5
    simp only [forceB_eq, (hj 0).2, (hj 1).2, (hj 2).2, (hj 3).2, (hj 4).2] at hchk5
    have h1 := skipIf_spec _ _ hchk5 (by rw [hrwW]; rfl)
    have h2 := skipIf_spec _ _ h1 (beq_false _ _ (by rw [(hcd 0).1, (hcd 1).1, (hcd 2).1, (hcd 3).1, (hcd 4).1]; omega))
    have h3 := skipIf_spec _ _ h2 (ble_false _ _ (by rw [(hcd 0).1, (hcd 1).1, (hcd 2).1, (hcd 3).1, (hcd 4).1]; omega))
    have h4 := skipIf_spec _ _ h3 (ble_false _ _ (by omega))
    have h5 := skipIf_spec _ _ h4 (ble_false _ _ (by rw [(hcd 0).2.1, (hcd 1).2.1, (hcd 2).2.1, (hcd 3).2.1, (hcd 4).2.1]; omega))
    have h6 := skipIf_spec _ _ h5 (ble_false _ _ (by omega))
    exact skipIf_spec _ _ h6 (ble_false _ _ (by omega))
  -- Bridge chkS -> ok s
  have hchkS_ok : ∀ s : Fin 5, chkS (c 0) (c 1) (c 2) (c 3) (c 4) s.val = true →
      ∃ (rev : Bool) (a : Fin 5 → ℕ),
        (∀ i : Fin 5, ∀ t : Fin 6, (a i).testBit t.val = true →
          (u i).testBit (if rev then 5 - t.val else t.val) = false ∧ 0 < df i) ∧
        (∀ i : Fin 5, (Finset.univ.filter fun t : Fin 6 => (a i).testBit t.val = true).card =
          if 0 < df i then 2 * df i - 2 + in6 i - (if i = s then 1 else 0) else 0) ∧
        (∀ t : Fin 6, ∀ b : Fin 5, (Finset.univ.filter fun i : Fin 5 =>
          (a i).testBit t.val = true ∧
          1 + (if i = s then 1 else 0) +
            (Finset.univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card ≤ b.val).card ≤ b.val) := by
    intro s hs
    unfold chkS at hs
    have hrev : ∃ rev : Bool, chkSR (c 0) (c 1) (c 2) (c 3) (c 4) s.val rev = true := by
      rcases bor _ _ hs with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
    obtain ⟨rev, hsr⟩ := hrev
    unfold chkSR at hsr; rw [forceB_eq] at hsr
    have hgood := (band _ _ hsr).2
    generalize solveSR (c 0) (c 1) (c 2) (c 3) (c 4) s.val rev = R at hgood
    have hm : ∀ k, R / 64 ^ k % 64 < 64 := fun k => Nat.mod_lt _ (by norm_num)
    obtain ⟨⟨g0, g1, g2, g3, g4⟩, hst⟩ := goodSR_spec _ _ _ _ _ _ _ _ _ _ _ _ (hm 0) (hm 1) (hm 2) (hm 3) (hm 4) (by simpa using hgood)
    let a : Fin 5 → ℕ := fun i => R / 64 ^ i.val % 64
    have hg : ∀ i : Fin 5, slotG (c i) (a i) s.val i.val rev = true := fin5_all _ g0 g1 g2 g3 g4
    refine ⟨rev, a, ?_, ?_, ?_⟩
    · intro i t hbit
      obtain ⟨h1, h2⟩ := (slotG_spec _ _ _ _ _ (hg i)).1 t.val t.2 hbit
      rw [(hcd i).2.2.1] at h1; exact ⟨h1, by have := (hcd i).1; omega⟩
    · intro i
      rw [pop6_spec (a i) (hm i.val), (slotG_spec _ _ _ _ _ (hg i)).2]
      unfold remOf
      have hi_eq : (i.val = s.val) ↔ (i = s) := Fin.ext_iff.symm
      have hc0_iff : (c i = 0) ↔ (df i = 0) := by
        have := hcd i; have := hc i
        rcases hslot i with ⟨h1, h2, h3⟩ | ⟨h1, _, _, _, _⟩ <;> omega
      rw [(hcd i).1, (hcd i).2.1]
      split_ifs with h1 h2 h3 h4 <;> simp only [hi_eq, hc0_iff] at * <;> omega
    · intro t b
      have h := hst t.val t.2 b.val b.2
      have hkey : ∀ i : Fin 5,
          (if (a i).testBit t.val = true ∧ 1 + (if i = s then 1 else 0) +
              (Finset.univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card ≤ b.val then 1 else 0) =
          specDig (isSOf (c i) s.val i.val) (a i) t.val b.val := fun i => by
        unfold specDig isSOf
        rw [fut_spec (a i) (hm i.val) t]
        by_cases hbit : (a i).testBit t.val = true
        · have hc_ge : 128 ≤ c i := ((slotG_spec _ _ _ _ _ (hg i)).1 t.val t.2 hbit).2
          have hi_eq : (s.val = i.val) ↔ (i = s) := eq_comm.trans Fin.ext_iff.symm
          have hne0 : c i ≠ 0 := by omega
          simp only [hbit, hne0, ↓reduceIte, hi_eq, true_and]
        · simp [hbit]
      rw [Finset.card_filter, Fin.sum_univ_five, hkey 0, hkey 1, hkey 2, hkey 3, hkey 4]
      exact h
  have hcntOut_eq : cntOut6 (c 0) (c 1) (c 2) (c 3) (c 4) =
      (Finset.univ.filter fun i : Fin 5 => 0 < df i ∧ in6 i = 0).card := by
    rw [Finset.card_filter, Fin.sum_univ_five]; unfold cntOut6
    rw [(hcd 0).1, (hcd 1).1, (hcd 2).1, (hcd 3).1, (hcd 4).1,
      (hcd 0).2.1, (hcd 1).2.1, (hcd 2).2.1, (hcd 3).2.1, (hcd 4).2.1]
  have hcntDf3_eq : cntDf (c 0) (c 1) (c 2) (c 3) (c 4) 3 =
      (Finset.univ.filter fun i : Fin 5 => df i = 3).card := by
    rw [Finset.card_filter, Fin.sum_univ_five]; unfold cntDf
    rw [(hcd 0).1, (hcd 1).1, (hcd 2).1, (hcd 3).1, (hcd 4).1]
  unfold chkBody at hbody; rw [forceB_eq] at hbody
  dsimp only
  by_cases hM1 : (Finset.univ.filter fun i : Fin 5 => 0 < df i ∧ in6 i = 0).card ≤ 4
  · rw [if_pos hM1]
    have hble : Nat.ble (cntOut6 (c 0) (c 1) (c 2) (c 3) (c 4)) 4 = true := Nat.ble_eq.mpr (by omega)
    rw [hble, if_pos rfl] at hbody
    have hsOk_spec : ∀ k : Fin 5, sOkM1 (c k) (cntOut6 (c 0) (c 1) (c 2) (c 3) (c 4)) = true →
        0 < df k ∧ ((Finset.univ.filter fun i : Fin 5 => 0 < df i ∧ in6 i = 0).card = 4 → in6 k = 0) := by
      intro k hk
      unfold sOkM1 at hk
      obtain ⟨h1, h2⟩ := band _ _ hk
      have hdf_pos : 1 ≤ c k / 128 := Nat.le_of_ble_eq_true h1
      rw [(hcd k).1] at hdf_pos
      refine ⟨by omega, fun h4 => ?_⟩
      rcases bor _ _ h2 with ha | hb
      · rw [hcntOut_eq, h4] at ha; simp at ha
      · have h0 := Nat.eq_of_beq_eq_true hb; rw [(hcd k).2.1] at h0; exact h0
    rcases bor _ _ hbody with h0123 | h4
    · rcases bor _ _ h0123 with h012 | h3
      · rcases bor _ _ h012 with h01 | h2
        · rcases bor _ _ h01 with h0 | h1
          · obtain ⟨ha, hb⟩ := band _ _ h0; exact ⟨0, (hsOk_spec 0 ha).1, (hsOk_spec 0 ha).2, hchkS_ok 0 hb⟩
          · obtain ⟨ha, hb⟩ := band _ _ h1; exact ⟨1, (hsOk_spec 1 ha).1, (hsOk_spec 1 ha).2, hchkS_ok 1 hb⟩
        · obtain ⟨ha, hb⟩ := band _ _ h2; exact ⟨2, (hsOk_spec 2 ha).1, (hsOk_spec 2 ha).2, hchkS_ok 2 hb⟩
      · obtain ⟨ha, hb⟩ := band _ _ h3; exact ⟨3, (hsOk_spec 3 ha).1, (hsOk_spec 3 ha).2, hchkS_ok 3 hb⟩
    · obtain ⟨ha, hb⟩ := band _ _ h4; exact ⟨4, (hsOk_spec 4 ha).1, (hsOk_spec 4 ha).2, hchkS_ok 4 hb⟩
  · rw [if_neg hM1]
    have hble : Nat.ble (cntOut6 (c 0) (c 1) (c 2) (c 3) (c 4)) 4 = false := ble_false _ _ (by omega)
    rw [hble, if_neg Bool.false_ne_true] at hbody
    by_cases hM2a : (Finset.univ.filter fun i : Fin 5 => df i = 3).card = 3
    · rw [if_pos hM2a]
      have hbeq : Nat.beq (cntDf (c 0) (c 1) (c 2) (c 3) (c 4) 3) 3 = true := Nat.beq_eq.mpr (by omega)
      rw [hbeq, if_pos rfl] at hbody
      have ⟨a1, h4⟩ := band _ _ hbody
      have ⟨a2, h3⟩ := band _ _ a1
      have ⟨a3, h2⟩ := band _ _ a2
      have ⟨h0, h1⟩ := band _ _ a3
      have hget : ∀ k : Fin 5, (!(Nat.beq (c k / 128) 3) || chkS (c 0) (c 1) (c 2) (c 3) (c 4) k.val) = true →
          df k = 3 → chkS (c 0) (c 1) (c 2) (c 3) (c 4) k.val = true := fun k hk hdf3 => by
        rcases bor _ _ hk with ha | hb
        · rw [(hcd k).1, hdf3] at ha; simp at ha
        · exact hb
      intro s hs3
      exact hchkS_ok s (fin5_all (fun k => df k = 3 → chkS (c 0) (c 1) (c 2) (c 3) (c 4) k.val = true)
        (hget 0 h0) (hget 1 h1) (hget 2 h2) (hget 3 h3) (hget 4 h4) s hs3)
    · rw [if_neg hM2a]
      have hbeq : Nat.beq (cntDf (c 0) (c 1) (c 2) (c 3) (c 4) 3) 3 = false := beq_false _ _ (by omega)
      rw [hbeq, if_neg Bool.false_ne_true] at hbody
      simp only [forceBB_eq] at hbody
      rcases bor _ _ hbody with h0123 | h4rest
      · have ⟨a1, b3⟩ := band _ _ h0123
        have ⟨a2, b2⟩ := band _ _ a1
        have ⟨b0, b1⟩ := band _ _ a2
        refine ⟨4, fun s hne => hchkS_ok s ?_⟩
        fin_cases s <;> first | exact absurd rfl hne | assumption
      · obtain ⟨b4, hrest⟩ := band _ _ h4rest
        rcases bor _ _ hrest with h012 | h012'
        · rcases bor _ _ h012 with h01 | h2
          · rcases bor _ _ h01 with h123 | h023
            · have ⟨a1, b3⟩ := band _ _ h123; have ⟨b1, b2⟩ := band _ _ a1
              refine ⟨0, fun s hne => hchkS_ok s ?_⟩
              fin_cases s <;> first | exact absurd rfl hne | assumption
            · have ⟨a1, b3⟩ := band _ _ h023; have ⟨b0, b2⟩ := band _ _ a1
              refine ⟨1, fun s hne => hchkS_ok s ?_⟩
              fin_cases s <;> first | exact absurd rfl hne | assumption
          · have ⟨a1, b3⟩ := band _ _ h2; have ⟨b0, b1⟩ := band _ _ a1
            refine ⟨2, fun s hne => hchkS_ok s ?_⟩
            fin_cases s <;> first | exact absurd rfl hne | assumption
        · have ⟨a1, b2⟩ := band _ _ h012'; have ⟨b0, b1⟩ := band _ _ a1
          refine ⟨3, fun s hne => hchkS_ok s ?_⟩
          fin_cases s <;> first | exact absurd rfl hne | assumption

import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1
import Mathlib

/-!
# At most 85 points of grade 3 in the case `n = 8`

A branch and bound proof with linear programming duality, checked by the kernel.

* A point has a sign word with period 30, sign change after 15 steps, and three sign changes in a half-turn.
  There are 550 such words (`W`), and different points have different words.
* A valid inequality (`Row`) says that at most `k` points have their word in a list `S`, provided that the
  words of `req` occur. There are three types: lists of words that exclude each other in pairs (possibly because
  of the triangle condition with a word of `req`), words that a word of `req` excludes, and cores. A core is a list
  of at most nine words that cannot all occur; `run` proves this by propagation of the possible directions.
* A leaf of the tree is a nonnegative integer combination of valid inequalities. It is added in one natural
  number with one digit per word (`covS`, `covC`, `chk`), and it gives at most 85 points.
* The tree starts with word 0. If no rotation of word 0 occurs, one leaf (`root2`) is sufficient.

-- Credit: @bigdegenenergy

The first verification of this bound outside Lean, and the seven orbits of large cores, are due to SeanHiseman
(github.com/SeanHiseman/erdos504-sendov-substitution, MIT license). The method of a dual certificate tree with
packed digits was used for `n = 7` by @JuliBD.
-/

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H1

def RT : ℕ := 0x38000000e0000003c000000f0000003e000000f8000003f000000fc000003f800000fe000003fc00000ff000003fe00000ff800003ff00000ffc00003ff80000ffe00003ffc0000fff00003ffe0000fff80003fff0000fffc0001fff00007ffc7ff8fff1ffe3ffc7ffc0001fff00007ffe0001fff80003ffe0000fff80001ffe00007ff80000ffe00003ff800007fe00001ff800003fe00000ff800001fe000007f800000fe000003f8000007e000001f8000003e000000f8000001e00000078000000e00000038000000000000000000000000000000000

def WT : ℕ := 0xffc40023fe30010ff880047fe10018ff1c0083fc60021ff10008ffc30030ff0800c7fc10038fe3c0103f8e0041fe30010ff880047fe1c0183f860061fe10018ff830070fe0801c7f810078fc7c0203f1e0081fc70020ff180087fc40023ff0f00c0fc380307f0c00c3fc20031ff0700e0fc180387f0400e3fc0c03c3f0200f1fc0403e3e3f0100f8f80407e3c0103f8e0041fe30010ff880047fe1f0180f8780607e1c0183f860061fe10018ff83c0703e0e01c1f830070fe0801c7f81c0783e0601e1f810078fe0301f0f80807c7e0101f8f1fc0803c7e0201f1f0080fc780207f1c0083fc60021ff10008ffc3f0300f0f80c07c3c0303f0e00c1fc30030ff0800c7fc1f0380f0780e07c1c0383f0600e1fc10038ff03c0f03c0e03c1f0300f0fc0803c7f01c0f83c0603e1f0100f8fc0303f0f0080fc7c0103f8e3fc10038fe0401e3f0100f8f80407e3c0103f8e0041fe30010ff880047fe1fc180387e0601e1f0180f8780607e1c0183f860061fe10018ff83f0700e0f81c0783c0703e0e01c1f830070fe0801c7f81f0780e0781e0781c0783e0601e1f810078fe03c1f0380e07c1e0301f0f80807c7e01c1f8380607e1e0101f8f80307f0e0081fc780107f8c7fc20031fe0801c7f0200f1f80807c7c0203f1e0081fc70020ff180087fc40023ff0ff0c00c3f830070fc0c03c3e0301f0f00c0fc380307f0c00c3fc20031ff07f0e00c1f8380707c0e03c1e0381f0700e0fc180387f0400e3fc0fc3c0303e0f01c0f03c0f0380f07c0c03c3f0200f1fc07c3e0301e0f81c0703e0f0180f87c0403e3f00f0fc0c0383f0700c0fc3c0203f1f0070fe0c0183f870040fe3c00c3fc30020ff1c0043fe23ff10008ff840063fc10038fe0401e3f0100f8f80407e3c0103f8e0041fe30010ff880047fe1ff180087f860061fc180387e0601e1f0180f8780607e1c0183f860061fe10018ff83fc70020fe1c0183f0700e0f81c0783c0703e0e01c1f830070fe0801c7f81fc780207e1e0181f0780e0781e0781c0783e0601e1f810078fe03f1f0080f87c0603c1f0380e07c1e0301f0f80807c7e01f1f8080787e0601c1f8380607e1e0101f8f803c7f0200e1fc180307f0e0081fc7801c7f820061fe180107f8e0031ff080087fc60011ff87fe20011ff180087fc20031fe380107f860061fe0801c7f1e0081fc380307f0600e1fc0803c7e3e0101f8780607e0e01c1f8180787e0201f1f1f80807c3e0301f0780e07c0e03c1f0180f87c0203f1e3f8100787e0601e0f81c0781e0781e0381f0780607e1e0081fc71fe0801c3f8300707e0e01c0f83c0701e0f81c0383f070060fe1c0083fc63fe100187f860060fe1c0181f8780603e1f0180787e0600e1fc180187f860021ff11ff880043fe300107f8e0040fe3c0101f8f80403e3f010078fe0400e3fc10018ff840023ff0ffc40023fe30010ff840063fc70020ff0c00c3fc10038fe3c0103f870060fe0c01c3f810078fc7c0203f0f00c0fc1c0383f0300f0fc0403e3e3f0100f87c0603e0f01c0f81c0783e0301f0f80407e3c7f0200f0fc0c03c1f0380f03c0f03c0703e0f00c0fc3c0103f8e3fc100387f0600e0fc1c0381f0780e03c1f0380707e0e00c1fc380107f8c7fc20030ff0c00c1fc380303f0f00c07c3e0300f0fc0c01c3f830030ff0c0043fe23ff100087fc60020ff1c0081fc780203f1f00807c7e0200f1fc0801c7f820031ff080047fe1ff880047fc60021ff0800c7f8e0041fe180187f820071fc780207f0e00c1fc180387f0200f1f8f80407e1e0181f8380707e0601e1f80807c7c7e0201f0f80c07c1e0381f0380f07c0603e1f0080fc78fe0401e1f8180783e0701e0781e0780e07c1e0181f8780207f1c7f820070fe0c01c1f8380703e0f01c0783e0700e0fc1c0183f870020ff18ff840061fe180183f8700607e1e0180f87c0601e1f8180387f060061fe180087fc47fe20010ff8c0041fe380103f8f00407e3e0100f8fc0401e3f810038ff040063fe10008ffc3fe30010ff1c0083fc30030fe3c0103f870060fe0c01c3f1f0080fc3c0303f0700e0fc0c03c3e3f0100f87c0603e0f01c0f81c0783e0301f0f1fc0803c3f0300f07c0e03c0f03c0f01c0f83c0303f0e3fc100387f0600e0fc1c0381f0780e03c1f0380707e0e00c1fc31ff0800c3fc300307f0e00c0fc3c0301f0f80c03c3f030070fe0c00c3fc23ff100087fc60020ff1c0081fc780203f1f00807c7e0200f1fc0801c7f820031ff07f8e0041fc780207f0e00c1f8f80407e1e0181f8380707c7e0201f0f80c07c1e0381f0380f078fe0401e1f8180783e0701e0781e0780e07c1c7f820070fe0c01c1f8380703e0f01c0783e0700e0fc18ff840061fe180183f8700607e1e0180f87c0601e1f8180387f047fe20010ff8c0041fe380103f8f00407e3e0100f8fc0401e3f810038ff03f8f0040fc7c0203f0f00c0f8fc0403e1f0180f83c0703c7f0200f0fc0c03c1f0380f03c0f038ff0400e1fc180383f0700e07c1e0380f07c0c7fc20030ff0c00c1fc380303f0f00c07c3e0300f0fc08ffc40021ff180083fc700207f1e0080fc7c0201f1f80803c7f01f8f80407c7e0201f0f80c078fe0401e1f8180783e0701c7f820070fe0c01c1f8380703e0f018ff840061fe180183f8700607e1e0180f87c047fe20010ff8c0041fe380103f8f00407e3e0100f8fc03e3f0100f1fc0803c3f0300e3fc100387f0600e0fc1c031ff0800c3fc300307f0e00c0fc3c023ff100087fc60020ff1c0081fc780203f1f0078fe0401c7f820070fe0c018ff840061fe180183f870047fe20010ff8c0041fe380103f8f0038ff0400c7fc20030ff0c008ffc40021ff180083fc70018ff840047fe20010ff8c0023ff1

def NW : ℕ := 550

def LIM : ℕ := 86

def GR : ℕ := 3

def B : ℕ := 16777216

seal B RT WT NW LIM GR

/-- The triangle condition on the directions of `x → y`, `y → z`, `z → x`. -/
def T (a b c : ℕ) : Prop :=
  let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 15 - p
  let u := turn a b
  let v := turn b c
  let w := turn c a
  (2 ≤ u ∧ u ≤ 15 ∧ 2 ≤ v ∧ v ≤ 15 ∧ 2 ≤ w ∧ w ≤ 15) ∨
  (15 ≤ u ∧ u + 2 ≤ 2 * 15 ∧ 15 ≤ v ∧ v + 2 ≤ 2 * 15 ∧ 15 ≤ w ∧ w + 2 ≤ 2 * 15)

instance (a b c : ℕ) : Decidable (T a b c) := by unfold T; infer_instance

/-- Third directions of the triangles with first directions `a`, `b`, as a bit set. -/
def R (a b : ℕ) : ℕ := (RT >>> (60 * ((b + 30 - a) % 30) + 30 - a)) % 1073741824

seal R

lemma R_spec : ∀ a < 30, ∀ b < 30, ∀ c < 30, T a b c → (R a b).testBit c = true := by
  decide +kernel

lemma T_rot : ∀ a < 30, ∀ b < 30, ∀ c < 30, T a b c →
    T ((a + 29) % 30) ((b + 29) % 30) ((c + 29) % 30) := by
  decide +kernel

def inner (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, b, S => bif Nat.beq S 0 then 0 else
      (bif Nat.beq (S % 2) 1 then R a b else 0) ||| inner a n (b + 1) (S / 2)

def outer (S : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, A => bif Nat.beq A 0 then 0 else
      (bif Nat.beq (A % 2) 1 then inner a 30 0 S else 0) ||| outer S n (a + 1) (A / 2)

def third (A S : ℕ) : ℕ := outer S 30 0 A

lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

lemma ne_zero_of_bit {S j : ℕ} (h : S.testBit j = true) : S ≠ 0 := by
  rintro rfl; simp at h

lemma inner_spec (a c : ℕ) : ∀ n b S j, j < n → S.testBit j = true →
    (R a (b + j)).testBit c = true → (inner a n b S).testBit c = true := by
  intro n
  induction n with
  | zero => intro b S j hj; omega
  | succ n ih =>
    intro b S j hj hS hR
    rw [inner, beq_false (ne_zero_of_bit hS), cond_false, Nat.testBit_or, Bool.or_eq_true]
    cases j with
    | zero =>
      left
      rw [Nat.testBit_zero, decide_eq_true_eq] at hS
      rw [hS]
      simpa using hR
    | succ j =>
      right
      rw [Nat.testBit_succ] at hS
      exact ih (b + 1) (S / 2) j (by omega) hS (by rwa [show b + 1 + j = b + (j + 1) by ring])

lemma outer_spec (S c : ℕ) : ∀ n a A j, j < n → A.testBit j = true →
    (inner (a + j) 30 0 S).testBit c = true → (outer S n a A).testBit c = true := by
  intro n
  induction n with
  | zero => intro b A j hj; omega
  | succ n ih =>
    intro a A j hj hS hR
    rw [outer, beq_false (ne_zero_of_bit hS), cond_false, Nat.testBit_or, Bool.or_eq_true]
    cases j with
    | zero =>
      left
      rw [Nat.testBit_zero, decide_eq_true_eq] at hS
      rw [hS]
      simpa using hR
    | succ j =>
      right
      rw [Nat.testBit_succ] at hS
      exact ih (a + 1) (A / 2) j (by omega) hS (by rwa [show a + 1 + j = a + (j + 1) by ring])

lemma third_spec {A S a b c : ℕ} (ha : a < 30) (hb : b < 30) (hc : c < 30)
    (hA : A.testBit a = true) (hS : S.testBit b = true) (h : T a b c) :
    (third A S).testBit c = true := by
  apply outer_spec S c 30 0 A a ha hA
  apply inner_spec _ c 30 0 S b hb hS
  rw [Nat.zero_add, Nat.zero_add]
  exact R_spec a ha b hb c hc h

/-- Reverse all directions of a bit set (bits from 30 on are not used). -/
def opp (m : ℕ) : ℕ := (m <<< 15) ||| (m >>> 15)

lemma opp_spec {m d : ℕ} (hd : d < 30) (h : m.testBit ((d + 15) % 30) = true) :
    (opp m).testBit d = true := by
  rw [opp, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true]
  by_cases h15 : d < 15
  · right
    rwa [Nat.mod_eq_of_lt (by omega), add_comm] at h
  · left
    rw [show (d + 15) % 30 = d - 15 by omega] at h
    simp [h]; omega

/-- The word number `v`: bit `t` is set when `t` and `t + 1` are true. -/
def W (v : ℕ) : ℕ := (WT >>> (30 * v)) % 1073741824

seal W

def cmp (u v : ℕ) : ℕ := W u &&& opp (W v)

structure Conf (N : ℕ) where
  ix : Fin N → ℕ
  d : Fin N → Fin N → ℕ
  ixlt : ∀ x, ix x < NW
  inj : Function.Injective ix
  dlt : ∀ x y, x ≠ y → d x y < 30
  rev : ∀ x y, x ≠ y → d y x = (d x y + 15) % 30
  mem : ∀ x y, x ≠ y → (W (ix x)).testBit (d x y) = true
  tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → T (d x y) (d y z) (d z x)

lemma cmp_spec {N : ℕ} (c : Conf N) {x y : Fin N} (h : x ≠ y) :
    (cmp (c.ix x) (c.ix y)).testBit (c.d x y) = true := by
  rw [cmp, Nat.testBit_and, c.mem x y h, Bool.true_and]
  apply opp_spec (c.dlt x y h)
  rw [← c.rev x y h]
  exact c.mem y x h.symm

def get : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], u, v => cmp u v
  | e :: t, u, v => bif Nat.beq e.1 u && Nat.beq e.2.1 v then e.2.2 else get t u v

def Val {N : ℕ} (c : Conf N) (st : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ e ∈ st, ∀ x y, x ≠ y → c.ix x = e.1 → c.ix y = e.2.1 → e.2.2.testBit (c.d x y) = true

lemma get_spec {N : ℕ} (c : Conf N) : ∀ st, Val c st → ∀ x y, x ≠ y →
    (get st (c.ix x) (c.ix y)).testBit (c.d x y) = true := by
  intro st
  induction st with
  | nil => intro _ x y h; exact cmp_spec c h
  | cons e t ih =>
    intro hv x y h
    rw [get]
    cases hb : (Nat.beq e.1 (c.ix x) && Nat.beq e.2.1 (c.ix y)) with
    | false => exact ih (fun e' he' => hv e' (List.mem_cons_of_mem _ he')) x y h
    | true =>
      rw [Bool.and_eq_true] at hb
      exact hv e (List.mem_cons_self) x y h (Nat.eq_of_beq_eq_true hb.1).symm
        (Nat.eq_of_beq_eq_true hb.2).symm

/-- Constraint propagation on the directions between the points of `C`. -/
def run (C : List ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _, _ => false
  | n + 1, s, st =>
    Nat.blt (s % 16) C.length && Nat.blt (s / 16 % 16) C.length && Nat.blt (s / 256 % 16) C.length &&
    !Nat.beq (C.getD (s % 16) 0) (C.getD (s / 16 % 16) 0) &&
    !Nat.beq (C.getD (s / 16 % 16) 0) (C.getD (s / 256 % 16) 0) &&
    !Nat.beq (C.getD (s % 16) 0) (C.getD (s / 256 % 16) 0) &&
    (let u := C.getD (s % 16) 0
     let v := C.getD (s / 16 % 16) 0
     let w := C.getD (s / 256 % 16) 0
     let m := third (get st u v) (get st v w) &&& get st w u
     Nat.beq m 0 || run C n (s / 4096) ((w, u, m) :: (u, w, opp m) :: st))

lemma nbeq {a b : ℕ} (h : (!Nat.beq a b) = true) : a ≠ b := by
  rintro rfl; simp at h

lemma getD_mem {C : List ℕ} {i : ℕ} (h : i < C.length) : C.getD i 0 ∈ C := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

lemma run_sound {N : ℕ} (c : Conf N) (C : List ℕ) (pres : ∀ v ∈ C, ∃ x, c.ix x = v) :
    ∀ n s st, Val c st → run C n s st = true → False := by
  intro n
  induction n with
  | zero => intro s st _ h; simp [run] at h
  | succ n ih =>
    intro s st hv h
    rw [run] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, n1⟩, n2⟩, n3⟩, h⟩ := h
    have m1 := getD_mem (Nat.le_of_ble_eq_true l1)
    have m2 := getD_mem (Nat.le_of_ble_eq_true l2)
    have m3 := getD_mem (Nat.le_of_ble_eq_true l3)
    have n1 := nbeq n1
    have n2 := nbeq n2
    have n3 := nbeq n3
    generalize C.getD (s % 16) 0 = u at *
    generalize C.getD (s / 16 % 16) 0 = v at *
    generalize C.getD (s / 256 % 16) 0 = w at *
    obtain ⟨y, hy⟩ := pres v m2
    have key : ∀ z x : Fin N, z ≠ x → c.ix z = w → c.ix x = u →
        (third (get st u v) (get st v w) &&& get st w u).testBit (c.d z x) = true := by
      intro z x hzx hz hx
      have hxy : x ≠ y := by rintro rfl; exact n1 (hx.symm.trans hy)
      have hyz : y ≠ z := by rintro rfl; exact n2 (hy.symm.trans hz)
      subst hz hx hy
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨third_spec (c.dlt _ _ hxy) (c.dlt _ _ hyz) (c.dlt _ _ hzx) (get_spec c st hv _ _ hxy)
        (get_spec c st hv _ _ hyz) (c.tri x y z hxy hyz hzx.symm), get_spec c st hv _ _ hzx⟩
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x, hx⟩ := pres u m1
      obtain ⟨z, hz⟩ := pres w m3
      have := key z x (by rintro rfl; exact n3 (hx.symm.trans hz)) hz hx
      rw [Nat.eq_of_beq_eq_true h] at this
      simp at this
    · refine ih _ _ ?_ h
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · intro z x hzx hz hx; exact key z x hzx hz hx
      rcases List.mem_cons.mp he with rfl | he
      · intro x z hxz hx hz
        apply opp_spec (c.dlt x z hxz)
        rw [← c.rev x z hxz]
        exact key z x hxz.symm hz hx
      · exact hv e he

def bad3 (f u v : ℕ) : Bool := Nat.beq (third (cmp f u) (cmp u v) &&& cmp v f) 0

lemma bad3_sound {N : ℕ} (c : Conf N) {x y z : Fin N} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z)
    (h : bad3 (c.ix x) (c.ix y) (c.ix z) = true) : False := by
  have h := Nat.eq_of_beq_eq_true h
  have : (third (cmp (c.ix x) (c.ix y)) (cmp (c.ix y) (c.ix z)) &&&
      cmp (c.ix z) (c.ix x)).testBit (c.d z x) = true := by
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨third_spec (c.dlt _ _ h1) (c.dlt _ _ h2) (c.dlt _ _ h3.symm) (cmp_spec c h1)
      (cmp_spec c h2) (c.tri x y z h1 h2 h3), cmp_spec c h3.symm⟩
  rw [h] at this
  simp at this

/-- A valid inequality: at most `k` points have their word in `S` when all words of `req` occur. -/
structure Row where
  k : ℕ
  S : List ℕ
  req : List ℕ
  C : List ℕ
  s : ℕ

def pw (req : List ℕ) : List ℕ → Bool
  | [] => true
  | u :: t => t.all (fun v => !Nat.beq u v && (Nat.beq (cmp u v) 0 ||
      req.any (fun f => !Nat.beq f u && !Nat.beq f v && bad3 f u v))) && pw req t

def rowOk (r : Row) : Bool :=
  r.S.all (fun v => Nat.blt v NW) &&
  match r.C with
  | [] => (Nat.beq r.k 1 && pw r.req r.S) ||
      r.S.all (fun v => r.req.any (fun f => !Nat.beq f v && Nat.beq (cmp f v) 0))
  | a :: C => (a :: C).all (fun v => r.S.contains v || r.req.contains v) &&
      decide r.S.Nodup && Nat.beq (r.k + 1) r.S.length && run (a :: C) 12 r.s []

def RowV {N : ℕ} (c : Conf N) (k : ℕ) (S : List ℕ) : Prop :=
  (∀ v ∈ S, v < NW) ∧ ∑ x, S.count (c.ix x) ≤ k

lemma sum_count {N : ℕ} (c : Conf N) {S : List ℕ} (hS : S.Nodup) :
    ∑ x, S.count (c.ix x) = (Finset.univ.filter (fun x => c.ix x ∈ S)).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl (fun x _ => hS.count)

lemma sum_count_zero {N : ℕ} (c : Conf N) {S : List ℕ} (h : ∀ x, c.ix x ∉ S) :
    ∑ x, S.count (c.ix x) = 0 :=
  Finset.sum_eq_zero (fun x _ => List.count_eq_zero_of_not_mem (h x))

lemma pw_spec (req : List ℕ) : ∀ S, pw req S = true → S.Pairwise (fun u v => u ≠ v ∧
    (cmp u v = 0 ∨ ∃ f ∈ req, f ≠ u ∧ f ≠ v ∧ bad3 f u v = true)) := by
  intro S
  induction S with
  | nil => intro _; exact List.Pairwise.nil
  | cons u t ih =>
    intro h
    rw [pw, Bool.and_eq_true, List.all_eq_true] at h
    refine List.Pairwise.cons ?_ (ih h.2)
    intro v hv
    have := h.1 v hv
    rw [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at this
    refine ⟨nbeq this.1, ?_⟩
    rcases this.2 with h | ⟨f, hf, h⟩
    · exact Or.inl (Nat.eq_of_beq_eq_true h)
    · rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact Or.inr ⟨f, hf, nbeq h.1.1, nbeq h.1.2, h.2⟩

lemma pw_sound {N : ℕ} (c : Conf N) {req S : List ℕ} (h : pw req S = true)
    (hreq : ∀ f ∈ req, ∃ x, c.ix x = f) : ∑ x, S.count (c.ix x) ≤ 1 := by
  have hp := pw_spec req S h
  rw [sum_count c (hp.imp (fun h => h.1)), Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  rw [Finset.mem_filter] at hx hy
  have kill : ∀ x y : Fin N, x ≠ y → (cmp (c.ix x) (c.ix y) = 0 ∨
      ∃ f ∈ req, f ≠ c.ix x ∧ f ≠ c.ix y ∧ bad3 f (c.ix x) (c.ix y) = true) → False := by
    rintro x y hxy (h | ⟨f, hf, h1, h2, h⟩)
    · have := cmp_spec c hxy
      rw [h] at this; simp at this
    · obtain ⟨z, rfl⟩ := hreq f hf
      exact bad3_sound c (by rintro rfl; exact h1 rfl) hxy (by rintro rfl; exact h2 rfl) h
  have hne : c.ix x ≠ c.ix y := fun h => hxy (c.inj h)
  have tot : ∀ (l : List ℕ), l.Pairwise (fun u v => u ≠ v ∧
      (cmp u v = 0 ∨ ∃ f ∈ req, f ≠ u ∧ f ≠ v ∧ bad3 f u v = true)) →
      ∀ u ∈ l, ∀ v ∈ l, u ≠ v → (cmp u v = 0 ∨ ∃ f ∈ req, f ≠ u ∧ f ≠ v ∧ bad3 f u v = true) ∨
        (cmp v u = 0 ∨ ∃ f ∈ req, f ≠ v ∧ f ≠ u ∧ bad3 f v u = true) := by
    intro l hl
    induction hl with
    | nil => intro u hu; simp at hu
    | cons h1 _ ih =>
      intro u hu v hv huv
      rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
      · exact absurd rfl huv
      · exact Or.inl (h1 v hv').2
      · exact Or.inr (h1 u hu').2
      · exact ih u hu' v hv' huv
  rcases tot S hp _ hx.2 _ hy.2 hne with h | h
  · exact kill x y hxy h
  · exact kill y x (Ne.symm hxy) h

lemma row_sound {N : ℕ} (c : Conf N) (r : Row) (h : rowOk r = true)
    (hreq : ∀ f ∈ r.req, ∃ x, c.ix x = f) : RowV c r.k r.S := by
  obtain ⟨k, S, req, C, s⟩ := r
  rw [rowOk, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun v hv => Nat.le_of_ble_eq_true (h.1 v hv), ?_⟩
  have h := h.2
  cases C with
  | nil =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · rw [show k = 1 from Nat.eq_of_beq_eq_true h1]
      exact pw_sound c h2 hreq
    · rw [sum_count_zero c]
      · exact Nat.zero_le _
      · intro x hx
        rw [List.all_eq_true] at h
        have := h _ hx
        rw [List.any_eq_true] at this
        obtain ⟨f, hf, h'⟩ := this
        obtain ⟨z, rfl⟩ := hreq f hf
        rw [Bool.and_eq_true] at h'
        have := cmp_spec c (x := z) (y := x) (by rintro rfl; exact nbeq h'.1 rfl)
        rw [Nat.eq_of_beq_eq_true h'.2] at this
        simp at this
  | cons a C =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have h3 : k + 1 = S.length := Nat.eq_of_beq_eq_true h3
    change ∑ x, S.count (c.ix x) ≤ k
    rw [sum_count c h2]
    by_cases hall : ∀ v ∈ S, ∃ x, c.ix x = v
    · exact (run_sound c (a :: C) (fun v hv => (h1 v hv).elim (hall v) (hreq v)) 12 s []
        (fun e he => by simp at he) h4).elim
    · push Not at hall
      obtain ⟨v, hv, hno⟩ := hall
      have hle : (Finset.univ.filter (fun x => c.ix x ∈ S)).card ≤ (S.toFinset.erase v).card := by
        apply Finset.card_le_card_of_injOn c.ix
        · intro x hx
          have hx := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          rw [Finset.mem_coe, Finset.mem_erase, List.mem_toFinset]
          exact ⟨hno x, hx⟩
        · exact fun x _ y _ h => c.inj h
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hv), List.toFinset_card_of_nodup h2] at hle
      omega

/-- Packed left side of an inequality (one digit per word), its right side, and an overflow digit. -/
def pk : List ℕ → ℕ
  | [] => 0
  | v :: t => (B ^ v + B ^ (NW + 1)) + pk t

def rv (S : List ℕ) (k : ℕ) : ℕ := pk S + k * (B ^ NW + B ^ (NW + 1))

def Good {N : ℕ} (c : Conf N) (acc : ℕ) : Prop :=
  ∃ (g : ℕ → ℕ) (r t : ℕ), acc = ∑ v ∈ Finset.range NW, g v * B ^ v + r * B ^ NW + t * B ^ (NW + 1) ∧
    (∀ v, g v ≤ t) ∧ r ≤ t ∧ ∑ x, g (c.ix x) ≤ r

lemma good_zero {N : ℕ} (c : Conf N) : Good c 0 := ⟨fun _ => 0, 0, 0, by simp, by simp, le_rfl, by simp⟩

lemma good_add {N : ℕ} (c : Conf N) {a b : ℕ} (ha : Good c a) (hb : Good c b) : Good c (a + b) := by
  obtain ⟨g, r, t, h1, h2, h3, h4⟩ := ha
  obtain ⟨g', r', t', h1', h2', h3', h4'⟩ := hb
  refine ⟨fun v => g v + g' v, r + r', t + t', ?_, fun v => Nat.add_le_add (h2 v) (h2' v),
    Nat.add_le_add h3 h3', ?_⟩
  · rw [h1, h1']; simp only [add_mul, Finset.sum_add_distrib]; ring
  · rw [Finset.sum_add_distrib]; exact Nat.add_le_add h4 h4'

lemma good_mul {N : ℕ} (c : Conf N) (w : ℕ) {a : ℕ} (ha : Good c a) : Good c (w * a) := by
  obtain ⟨g, r, t, h1, h2, h3, h4⟩ := ha
  refine ⟨fun v => w * g v, w * r, w * t, ?_, fun v => Nat.mul_le_mul_left _ (h2 v),
    Nat.mul_le_mul_left _ h3, ?_⟩
  · rw [h1]; simp only [mul_assoc, ← Finset.mul_sum]; ring
  · rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ h4

lemma pk_eq : ∀ S : List ℕ, (∀ v ∈ S, v < NW) →
    pk S = ∑ v ∈ Finset.range NW, S.count v * B ^ v + S.length * B ^ (NW + 1) := by
  intro S
  induction S with
  | nil => intro _; simp [pk]
  | cons a t ih =>
    intro h
    rw [pk, ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    have e : ∀ v, (a :: t).count v * B ^ v = t.count v * B ^ v + if a = v then B ^ v else 0 := by
      intro v
      rw [List.count_cons]
      by_cases hv : a = v
      · simp [hv, add_mul]
      · simp [hv]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range,
      h a List.mem_cons_self, if_true, List.length_cons]
    ring

lemma good_row {N : ℕ} (c : Conf N) {k : ℕ} {S : List ℕ} (h : RowV c k S) : Good c (rv S k) := by
  refine ⟨fun v => S.count v, k, S.length + k, ?_, fun v => ?_, by omega, h.2⟩
  · rw [rv, pk_eq S h.1]; ring
  · have := List.count_le_length (a := v) (l := S)
    change S.count v ≤ S.length + k
    omega

/-- All digits are at least `D`, and the right side is less than `D * LIM`. -/
def chk (D : ℕ) : ℕ → ℕ → Bool
  | 0, a => Nat.blt (a % B) (D * LIM) && Nat.blt (a / B) B
  | n + 1, a => Nat.ble D (a % B) && chk D n (a / B)

lemma chk_sound (D : ℕ) : ∀ (n : ℕ) (g : ℕ → ℕ) (r t : ℕ), (∀ v, g v < B) → r < B →
    chk D n (∑ v ∈ Finset.range n, g v * B ^ v + r * B ^ n + t * B ^ (n + 1)) = true →
    (∀ v < n, D ≤ g v) ∧ r < D * LIM := by
  intro n
  induction n with
  | zero =>
    intro g r t _ hr h
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one, pow_one, chk,
      Bool.and_eq_true] at h
    refine ⟨fun v hv => by omega, ?_⟩
    have := Nat.le_of_ble_eq_true h.1
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at this
    omega
  | succ n ih =>
    intro g r t hg hr h
    have e : ∑ v ∈ Finset.range (n + 1), g v * B ^ v + r * B ^ (n + 1) + t * B ^ (n + 1 + 1)
        = g 0 + B * (∑ v ∈ Finset.range n, g (v + 1) * B ^ v + r * B ^ n + t * B ^ (n + 1)) := by
      rw [Finset.sum_range_succ', mul_add, mul_add, Finset.mul_sum]
      have : ∀ v, B * (g (v + 1) * B ^ v) = g (v + 1) * B ^ (v + 1) := fun v => by ring
      simp only [this]
      ring
    rw [e, chk, Bool.and_eq_true] at h
    have hB : 0 < B := by decide +kernel
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg 0), Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt (hg 0), zero_add] at h
    obtain ⟨h1, h2⟩ := ih (fun v => g (v + 1)) r t (fun v => hg _) hr h.2
    refine ⟨fun v hv => ?_, h2⟩
    cases v with
    | zero => exact Nat.le_of_ble_eq_true h.1
    | succ v => exact h1 v (by omega)

lemma top_lt (D : ℕ) : ∀ n a, chk D n a = true → a / B ^ (n + 1) < B := by
  intro n
  induction n with
  | zero =>
    intro a h
    rw [chk, Bool.and_eq_true] at h
    simpa using Nat.le_of_ble_eq_true h.2
  | succ n ih =>
    intro a h
    rw [chk, Bool.and_eq_true] at h
    have := ih _ h.2
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this

lemma good_chk {N : ℕ} (c : Conf N) {D acc : ℕ} (h : Good c acc)
    (hc : chk D NW acc = true) : N < LIM := by
  obtain ⟨g, r, t, h1, h2, h3, h4⟩ := h
  have ht : t < B := by
    refine lt_of_le_of_lt ?_ (top_lt D NW acc hc)
    rw [Nat.le_div_iff_mul_le (pow_pos (by decide +kernel) _), h1]
    exact Nat.le_add_left _ _
  rw [h1] at hc
  obtain ⟨h5, h6⟩ := chk_sound D NW g r t (fun v => lt_of_le_of_lt (h2 v) ht) (lt_of_le_of_lt h3 ht) hc
  have : ∑ _x : Fin N, D ≤ ∑ x, g (c.ix x) := Finset.sum_le_sum (fun x _ => h5 _ (c.ixlt x))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have h7 : N * D < D * LIM := lt_of_le_of_lt (this.trans h4) h6
  rw [mul_comm] at h7
  exact lt_of_mul_lt_mul_left h7 (Nat.zero_le _)

def covS (q : ℕ) : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | S :: t, ws => (ws % q) * rv S 1 + covS q t (ws / q)

def covC (F : List ℕ) : List Row → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | r :: t, cs, 0 => (bif r.req.all (fun f => F.contains f) then (cs % 4096) * rv r.S r.k else 0)
      + covC F t (cs / 1048576) (cs / 4096 % 256)
  | _ :: t, cs, j + 1 => covC F t cs j

def covF (D k : ℕ) : List ℕ → ℕ
  | [] => 0
  | f :: t => D * rv [f] k + covF D k t

def Claim (F X : List ℕ) : Prop :=
  ∀ (N : ℕ) (c : Conf N), (∀ f ∈ F, ∃ x, c.ix x = f) → (∀ v ∈ X, ∀ x, c.ix x ≠ v) → N < LIM

lemma branch {F X : List ℕ} (v : ℕ) (h1 : Claim (v :: F) X) (h2 : Claim F (v :: X)) : Claim F X := by
  intro N c hF hX
  by_cases h : ∃ x, c.ix x = v
  · exact h1 N c (fun f hf => (List.mem_cons.mp hf).elim (fun e => e ▸ h) (hF f)) hX
  · push Not at h
    exact h2 N c hF (fun u hu => (List.mem_cons.mp hu).elim (fun e => e ▸ h) (hX u))

def leafOk (st : List (List ℕ)) (F X : List ℕ) (co : List Row) (D q ws cs j : ℕ) : Bool :=
  Nat.blt 0 D && F.all (fun v => Nat.blt v NW) && X.all (fun v => Nat.blt v NW) &&
  chk D NW (covS q st ws + (covC F co cs j + (covF D 1 F + covF D 0 X)))

lemma good_covS {N : ℕ} (c : Conf N) (q : ℕ) : ∀ (st : List (List ℕ)),
    (∀ S ∈ st, rowOk ⟨1, S, [], [], 0⟩ = true) → ∀ ws, Good c (covS q st ws) := by
  intro st
  induction st with
  | nil => intro _ ws; exact good_zero c
  | cons S t ih =>
    intro hst ws
    have h1 : RowV c 1 S := row_sound c ⟨1, S, [], [], 0⟩ (hst S List.mem_cons_self)
      (fun f hf => absurd hf List.not_mem_nil)
    have h2 := ih (fun S hS => hst S (List.mem_cons_of_mem _ hS)) (ws / q)
    rw [covS]
    exact good_add c (good_mul c (ws % q) (good_row c h1)) h2

lemma good_covC {N : ℕ} (c : Conf N) {F : List ℕ} (hF : ∀ f ∈ F, ∃ x, c.ix x = f) :
    ∀ co : List Row, (∀ r ∈ co, rowOk r = true) → ∀ cs j, Good c (covC F co cs j) := by
  intro co
  induction co with
  | nil => intro _ cs j; rw [covC]; exact good_zero c
  | cons r t ih =>
    intro hco cs j
    have ih := ih (fun r hr => hco r (List.mem_cons_of_mem _ hr))
    cases j with
    | succ j => rw [covC]; exact ih cs j
    | zero =>
      rw [covC]
      refine good_add c ?_ (ih _ _)
      cases hr : r.req.all (fun f => F.contains f) with
      | false => exact good_zero c
      | true =>
        rw [cond_true]
        have h1 : RowV c r.k r.S := row_sound c r (hco r List.mem_cons_self) (by
          intro f hf
          rw [List.all_eq_true] at hr
          exact hF f (List.contains_iff_mem.mp (hr f hf)))
        exact good_mul c (cs % 4096) (good_row c h1)

lemma good_covF {N : ℕ} (c : Conf N) (D k : ℕ) : ∀ F : List ℕ, (∀ f ∈ F, RowV c k [f]) →
    Good c (covF D k F) := by
  intro F
  induction F with
  | nil => intro _; rw [covF]; exact good_zero c
  | cons f t ih =>
    intro h
    rw [covF]
    exact good_add c (good_mul c D (good_row c (h f List.mem_cons_self)))
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

lemma leaf {st : List (List ℕ)} (hst : ∀ S ∈ st, rowOk ⟨1, S, [], [], 0⟩ = true) {co : List Row}
    (hco : ∀ r ∈ co, rowOk r = true) {F X : List ℕ} (D q ws cs j : ℕ)
    (h : leafOk st F X co D q ws cs j = true) : Claim F X := by
  intro N c hF hX
  rw [leafOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have g1 := good_covS c q st hst ws
  have g2 := good_covC c hF co hco cs j
  have g3 := good_covF c D 1 F (by
    intro f hf
    refine ⟨fun v hv => ?_, pw_sound c (req := []) rfl (fun f hf => absurd hf List.not_mem_nil)⟩
    rw [List.mem_singleton] at hv
    rw [hv]; exact Nat.le_of_ble_eq_true (h2 f hf))
  have g4 := good_covF c D 0 X (by
    intro f hf
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [List.mem_singleton] at hv
      rw [hv]; exact Nat.le_of_ble_eq_true (h3 f hf)
    · rw [sum_count_zero c]
      intro x hx
      rw [List.mem_singleton] at hx
      exact hX f hf x hx)
  exact good_chk c (good_add c g1 (good_add c g2 (good_add c g3 g4))) h4

def st0 : List (List ℕ) := [[0,1,2,3], [0,1,3,331,333,334], [0,3,331,332,334,335], [0,330,331,332], [1,2,3,7,8,9], [1,3,7,9,333,334,337,338], [1,2,4,5,7,8], [1,4,7,333,336,337], [2,5,6,8], [3,9,334,335,338,339], [4,5,7,8,14,15,17,18], [4,7,14,17,336,337,341,342], [4,5,10,11,14,15], [4,10,14,336,340,341], [5,6,8,15,16,18], [5,6,11,12,15,16], [6,12,13,16], [7,8,9,17,18,19], [7,9,17,19,337,338,342,343], [9,19,338,339,343,344], [11,12,15,16,26,27,30,31], [11,12,21,22,26,27], [12,13,16,27,28,31], [12,13,22,23,27,28], [13,23,24,28], [15,16,18,30,31,33], [17,18,19,32,33,34], [17,19,32,34,342,343,348,349], [19,34,343,344,349,350], [10,11,20,21,25,26], [10,20,25,340,345,346], [20,21,25,26,41,42,46,47], [20,25,41,46,345,346,352,353], [20,21,35,36,41,42], [20,35,41,345,351,352], [21,22,26,27,42,43,47,48], [21,22,36,37,42,43], [22,23,27,28,43,44,48,49], [22,23,37,38,43,44], [23,24,28,44,45,49], [23,24,38,39,44,45], [24,39,40,45], [26,27,30,31,47,48,51,52], [27,28,31,48,49,52], [10,11,14,15,25,26,29,30], [10,14,25,29,340,341,346,347], [14,15,17,18,29,30,32,33], [14,17,29,32,341,342,347,348], [25,26,29,30,46,47,50,51], [25,29,46,50,346,347,353,354], [29,30,32,33,50,51,53,54], [29,32,50,53,347,348,354,355], [30,31,33,51,52,54], [32,33,34,53,54,55], [32,34,53,55,348,349,355,356], [34,55,349,350,356,357], [35,36,41,42,63,64,69,70], [35,41,63,69,351,352,359,360], [35,36,56,57,63,64], [35,56,63,351,358,359], [36,37,42,43,64,65,70,71], [36,37,57,58,64,65], [37,38,43,44,65,66,71,72], [37,38,58,59,65,66], [38,39,44,45,66,67,72,73], [38,39,59,60,66,67], [39,40,45,67,68,73], [39,40,60,61,67,68], [40,61,62,68], [41,42,46,47,69,70,74,75], [41,46,69,74,352,353,360,361], [42,43,47,48,70,71,75,76], [43,44,48,49,71,72,76,77], [44,45,49,72,73,77], [47,48,51,52,75,76,79,80], [48,49,52,76,77,80], [51,52,54,79,80,82], [53,54,55,81,82,83], [53,55,81,83,355,356,363,364], [55,83,356,357,364,365], [56,57,63,64,92,93,99,100], [56,63,92,99,358,359,367,368], [56,57,84,85,92,93], [56,84,92,358,366,367], [57,58,64,65,93,94,100,101], [57,58,85,86,93,94], [58,59,65,66,94,95,101,102], [58,59,86,87,94,95], [59,60,66,67,95,96,102,103], [59,60,87,88,95,96], [60,61,67,68,96,97,103,104], [60,61,88,89,96,97], [61,62,68,97,98,104], [61,62,89,90,97,98], [62,90,91,98], [63,64,69,70,99,100,105,106], [63,69,99,105,359,360,368,369], [64,65,70,71,100,101,106,107], [65,66,71,72,101,102,107,108], [66,67,72,73,102,103,108,109], [67,68,73,103,104,109], [69,70,74,75,105,106,110,111], [69,74,105,110,360,361,369,370], [70,71,75,76,106,107,111,112], [71,72,76,77,107,108,112,113], [72,73,77,108,109,113], [46,47,50,51,74,75,78,79], [46,50,74,78,353,354,361,362], [74,75,78,79,110,111,114,115], [74,78,110,114,361,362,370,371], [75,76,79,80,111,112,115,116], [76,77,80,112,113,116], [50,51,53,54,78,79,81,82], [50,53,78,81,354,355,362,363], [78,79,81,82,114,115,117,118], [78,81,114,117,362,363,371,372], [79,80,82,115,116,118], [81,82,83,117,118,119], [81,83,117,119,363,364,372,373], [83,119,364,365,373,374], [84,85,92,93,129,130,137,138], [84,92,129,137,366,367,376,377], [84,85,120,121,129,130], [84,120,129,366,375,376], [85,86,93,94,130,131,138,139], [85,86,121,122,130,131], [86,87,94,95,131,132,139,140], [86,87,122,123,131,132], [87,88,95,96,132,133,140,141], [87,88,123,124,132,133], [88,89,96,97,133,134,141,142], [88,89,124,125,133,134], [89,90,97,98,134,135,142,143], [89,90,125,126,134,135], [90,91,98,135,136,143], [90,91,126,127,135,136], [91,127,128,136], [92,93,99,100,137,138,144,145], [92,99,137,144,367,368,377,378], [93,94,100,101,138,139,145,146]]

def st1 : List (List ℕ) := [[94,95,101,102,139,140,146,147], [95,96,102,103,140,141,147,148], [96,97,103,104,141,142,148,149], [97,98,104,142,143,149], [99,100,105,106,144,145,150,151], [99,105,144,150,368,369,378,379], [100,101,106,107,145,146,151,152], [101,102,107,108,146,147,152,153], [102,103,108,109,147,148,153,154], [103,104,109,148,149,154], [105,106,110,111,150,151,155,156], [105,110,150,155,369,370,379,380], [106,107,111,112,151,152,156,157], [107,108,112,113,152,153,157,158], [108,109,113,153,154,158], [110,111,114,115,155,156,159,160], [110,114,155,159,370,371,380,381], [111,112,115,116,156,157,160,161], [112,113,116,157,158,161], [114,115,117,118,159,160,162,163], [114,117,159,162,371,372,381,382], [115,116,118,160,161,163], [117,118,119,162,163,164], [117,119,162,164,372,373,382,383], [119,164,373,374,383,384], [120,121,129,130,175,176,184,185], [120,121,165,166,175,176], [120,129,175,184,375,376], [120,165,175,375], [121,122,130,131,176,177,185,186], [121,122,166,167,176,177], [122,123,131,132,177,178,186,187], [122,123,167,168,177,178], [123,124,132,133,178,179,187,188], [123,124,168,169,178,179], [124,125,133,134,179,180,188,189], [124,125,169,170,179,180], [125,126,134,135,180,181,189,190], [125,126,170,171,180,181], [126,127,135,136,181,182,190,191], [126,127,171,172,181,182], [127,128,136,182,183,191], [127,128,172,173,182,183], [128,173,174,183], [129,130,137,138,184,185,192,193], [129,137,184,192,376,377], [130,131,138,139,185,186,193,194], [131,132,139,140,186,187,194,195], [132,133,140,141,187,188,195,196], [133,134,141,142,188,189,196,197], [134,135,142,143,189,190,197,198], [135,136,143,190,191,198], [137,138,144,145,192,193,199,200], [137,144,192,199,377,378], [138,139,145,146,193,194,200,201], [139,140,146,147,194,195,201,202], [140,141,147,148,195,196,202,203], [141,142,148,149,196,197,203,204], [142,143,149,197,198,204], [144,145,150,151,199,200,205,206], [144,150,199,205,378,379], [145,146,151,152,200,201,206,207], [146,147,152,153,201,202,207,208], [147,148,153,154,202,203,208,209], [148,149,154,203,204,209], [150,151,155,156,205,206,210,211], [150,155,205,210,379,380], [151,152,156,157,206,207,211,212], [152,153,157,158,207,208,212,213], [153,154,158,208,209,213], [155,156,159,160,210,211,214,215], [155,159,210,214,380,381], [156,157,160,161,211,212,215,216], [157,158,161,212,213,216], [159,160,162,163,214,215,217,218], [159,162,214,217,381,382], [160,161,163,215,216,218], [162,163,164,217,218,219], [162,164,217,219,382,383], [164,219,383,384], [165,166,175,176,230,239], [165,166,220,230], [166,167,176,177,230,231,239,240], [166,167,220,221,230,231], [167,168,177,178,231,232,240,241], [167,168,221,222,231,232], [168,169,178,179,232,233,241,242], [168,169,222,223,232,233], [169,170,179,180,233,234,242,243], [169,170,223,224,233,234], [170,171,180,181,234,235,243,244], [170,171,224,225,234,235], [171,172,181,182,235,236,244,245], [171,172,225,226,235,236], [172,173,182,183,236,237,245,246], [172,173,226,227,236,237], [173,174,183,237,238,246], [173,174,227,228,237,238], [174,228,229,238], [175,176,184,185,239,247], [176,177,185,186,239,240,247,248], [177,178,186,187,240,241,248,249], [178,179,187,188,241,242,249,250], [179,180,188,189,242,243,250,251], [180,181,189,190,243,244,251,252], [181,182,190,191,244,245,252,253], [182,183,191,245,246,253], [184,185,192,193,247,254], [185,186,193,194,247,248,254,255], [186,187,194,195,248,249,255,256], [187,188,195,196,249,250,256,257], [188,189,196,197,250,251,257,258], [189,190,197,198,251,252,258,259], [190,191,198,252,253,259], [192,193,199,200,254,260], [193,194,200,201,254,255,260,261], [194,195,201,202,255,256,261,262], [195,196,202,203,256,257,262,263], [196,197,203,204,257,258,263,264], [197,198,204,258,259,264], [199,200,205,206,260,265], [200,201,206,207,260,261,265,266], [201,202,207,208,261,262,266,267], [202,203,208,209,262,263,267,268], [203,204,209,263,264,268], [205,206,210,211,265,269], [206,207,211,212,265,266,269,270], [207,208,212,213,266,267,270,271], [208,209,213,267,268,271], [210,211,214,215,269,272], [211,212,215,216,269,270,272,273], [212,213,216,270,271,273], [214,215,217,218,272,274], [215,216,218,272,273,274], [217,218,219,274], [220,221,230,231,285,294], [220,221,275,285], [221,222,231,232,285,286,294,295], [221,222,275,276,285,286], [222,223,232,233,286,287,295,296]]

def st2 : List (List ℕ) := [[222,223,276,277,286,287], [223,224,233,234,287,288,296,297], [223,224,277,278,287,288], [224,225,234,235,288,289,297,298], [224,225,278,279,288,289], [225,226,235,236,289,290,298,299], [225,226,279,280,289,290], [226,227,236,237,290,291,299,300], [226,227,280,281,290,291], [227,228,237,238,291,292,300,301], [227,228,281,282,291,292], [228,229,238,292,293,301], [228,229,282,283,292,293], [229,283,284,293], [230,231,239,240,294,302], [231,232,240,241,294,295,302,303], [232,233,241,242,295,296,303,304], [233,234,242,243,296,297,304,305], [234,235,243,244,297,298,305,306], [235,236,244,245,298,299,306,307], [236,237,245,246,299,300,307,308], [237,238,246,300,301,308], [239,240,247,248,302,309], [240,241,248,249,302,303,309,310], [241,242,249,250,303,304,310,311], [242,243,250,251,304,305,311,312], [243,244,251,252,305,306,312,313], [244,245,252,253,306,307,313,314], [245,246,253,307,308,314], [247,248,254,255,309,315], [248,249,255,256,309,310,315,316], [249,250,256,257,310,311,316,317], [250,251,257,258,311,312,317,318], [251,252,258,259,312,313,318,319], [252,253,259,313,314,319], [254,255,260,261,315,320], [255,256,261,262,315,316,320,321], [256,257,262,263,316,317,321,322], [257,258,263,264,317,318,322,323], [258,259,264,318,319,323], [260,261,265,266,320,324], [261,262,266,267,320,321,324,325], [262,263,267,268,321,322,325,326], [263,264,268,322,323,326], [265,266,269,270,324,327], [266,267,270,271,324,325,327,328], [267,268,271,325,326,328], [269,270,272,273,327,329], [270,271,273,327,328,329], [272,273,274,329], [275,276,285,286,385,430], [275,276,330,385], [276,277,286,287,385,387,430,432], [276,277,330,332,385,387], [277,278,287,288,387,390,432,435], [277,278,332,335,387,390], [278,279,288,289,390,394,435,439], [278,279,335,339,390,394], [279,280,289,290,394,399,439,444], [279,280,339,344,394,399], [280,281,290,291,399,405,444,450], [280,281,344,350,399,405], [281,282,291,292,405,412,450,457], [281,282,350,357,405,412], [282,283,292,293,412,420,457,465], [282,283,357,365,412,420], [283,284,293,420,429,465], [283,284,365,374,420,429], [284,374,384,429], [285,286,294,295,430,466], [286,287,295,296,430,432,466,468], [287,288,296,297,432,435,468,471], [288,289,297,298,435,439,471,475], [289,290,298,299,439,444,475,480], [290,291,299,300,444,450,480,486], [291,292,300,301,450,457,486,493], [292,293,301,457,465,493], [294,295,302,303,466,494], [295,296,303,304,466,468,494,496], [296,297,304,305,468,471,496,499], [297,298,305,306,471,475,499,503], [298,299,306,307,475,480,503,508], [299,300,307,308,480,486,508,514], [300,301,308,486,493,514], [302,303,309,310,494,515], [303,304,310,311,494,496,515,517], [304,305,311,312,496,499,517,520], [305,306,312,313,499,503,520,524], [306,307,313,314,503,508,524,529], [307,308,314,508,514,529], [309,310,315,316,515,530], [310,311,316,317,515,517,530,532], [311,312,317,318,517,520,532,535], [312,313,318,319,520,524,535,539], [313,314,319,524,529,539], [315,316,320,321,530,540], [316,317,321,322,530,532,540,542], [317,318,322,323,532,535,542,545], [318,319,323,535,539,545], [320,321,324,325,540,546], [321,322,325,326,540,542,546,548], [322,323,326,542,545,548], [324,325,327,328,546,549], [325,326,328,546,548,549], [327,328,329,549], [330,331,332,385,386,387], [331,332,334,335,386,387,389,390], [331,333,334,386,388,389], [333,334,337,338,388,389,392,393], [333,336,337,388,391,392], [334,335,338,339,389,390,393,394], [336,337,341,342,391,392,396,397], [336,340,341,391,395,396], [337,338,342,343,392,393,397,398], [338,339,343,344,393,394,398,399], [342,343,348,349,397,398,403,404], [343,344,349,350,398,399,404,405], [340,345,346,395,400,401], [345,346,352,353,400,401,407,408], [345,351,352,400,406,407], [348,349,355,356,403,404,410,411], [349,350,356,357,404,405,411,412], [351,352,359,360,406,407,414,415], [351,358,359,406,413,414], [352,353,360,361,407,408,415,416], [355,356,363,364,410,411,418,419], [356,357,364,365,411,412,419,420], [358,359,367,368,413,414,422,423], [358,366,367,413,421,422], [359,360,368,369,414,415,423,424], [360,361,369,370,415,416,424,425], [353,354,361,362,408,409,416,417], [361,362,370,371,416,417,425,426], [354,355,362,363,409,410,417,418], [362,363,371,372,417,418,426,427], [363,364,372,373,418,419,427,428], [364,365,373,374,419,420,428,429], [366,367,376,377,421,422], [366,375,376,421], [367,368,377,378,422,423]]

def st3 : List (List ℕ) := [[368,369,378,379,423,424], [369,370,379,380,424,425], [370,371,380,381,425,426], [371,372,381,382,426,427], [372,373,382,383,427,428], [373,374,383,384,428,429], [385,386,387,430,431,432], [386,387,389,390,431,432,434,435], [386,388,389,431,433,434], [388,389,392,393,433,434,437,438], [388,391,392,433,436,437], [389,390,393,394,434,435,438,439], [391,392,396,397,436,437,441,442], [391,395,396,436,440,441], [392,393,397,398,437,438,442,443], [393,394,398,399,438,439,443,444], [340,341,346,347,395,396,401,402], [395,396,401,402,440,441,446,447], [395,400,401,440,445,446], [341,342,347,348,396,397,402,403], [396,397,402,403,441,442,447,448], [397,398,403,404,442,443,448,449], [398,399,404,405,443,444,449,450], [400,401,407,408,445,446,452,453], [400,406,407,445,451,452], [346,347,353,354,401,402,408,409], [401,402,408,409,446,447,453,454], [347,348,354,355,402,403,409,410], [402,403,409,410,447,448,454,455], [403,404,410,411,448,449,455,456], [404,405,411,412,449,450,456,457], [406,407,414,415,451,452,459,460], [406,413,414,451,458,459], [407,408,415,416,452,453,460,461], [408,409,416,417,453,454,461,462], [409,410,417,418,454,455,462,463], [410,411,418,419,455,456,463,464], [411,412,419,420,456,457,464,465], [413,414,422,423,458,459], [413,421,422,458], [414,415,423,424,459,460], [415,416,424,425,460,461], [416,417,425,426,461,462], [417,418,426,427,462,463], [418,419,427,428,463,464], [419,420,428,429,464,465], [430,431,432,466,467,468], [431,432,434,435,467,468,470,471], [431,433,434,467,469,470], [433,434,437,438,469,470,473,474], [433,436,437,469,472,473], [434,435,438,439,470,471,474,475], [436,437,441,442,472,473,477,478], [436,440,441,472,476,477], [437,438,442,443,473,474,478,479], [438,439,443,444,474,475,479,480], [440,441,446,447,476,477,482,483], [440,445,446,476,481,482], [441,442,447,448,477,478,483,484], [442,443,448,449,478,479,484,485], [443,444,449,450,479,480,485,486], [445,446,452,453,481,482,488,489], [445,451,452,481,487,488], [446,447,453,454,482,483,489,490], [447,448,454,455,483,484,490,491], [448,449,455,456,484,485,491,492], [449,450,456,457,485,486,492,493], [451,452,459,460,487,488], [451,458,459,487], [452,453,460,461,488,489], [453,454,461,462,489,490], [454,455,462,463,490,491], [455,456,463,464,491,492], [456,457,464,465,492,493], [466,467,468,494,495,496], [467,468,470,471,495,496,498,499], [467,469,470,495,497,498], [469,470,473,474,497,498,501,502], [469,472,473,497,500,501], [470,471,474,475,498,499,502,503], [472,473,477,478,500,501,505,506], [472,476,477,500,504,505], [473,474,478,479,501,502,506,507], [474,475,479,480,502,503,507,508], [476,477,482,483,504,505,510,511], [476,481,482,504,509,510], [477,478,483,484,505,506,511,512], [478,479,484,485,506,507,512,513], [479,480,485,486,507,508,513,514], [481,482,488,489,509,510], [481,487,488,509], [482,483,489,490,510,511], [483,484,490,491,511,512], [484,485,491,492,512,513], [485,486,492,493,513,514], [494,495,496,515,516,517], [495,496,498,499,516,517,519,520], [495,497,498,516,518,519], [497,498,501,502,518,519,522,523], [497,500,501,518,521,522], [498,499,502,503,519,520,523,524], [500,501,505,506,521,522,526,527], [500,504,505,521,525,526], [501,502,506,507,522,523,527,528], [502,503,507,508,523,524,528,529], [504,505,510,511,525,526], [504,509,510,525], [505,506,511,512,526,527], [506,507,512,513,527,528], [507,508,513,514,528,529], [515,516,517,530,531,532], [516,517,519,520,531,532,534,535], [516,518,519,531,533,534], [518,519,522,523,533,534,537,538], [518,521,522,533,536,537], [519,520,523,524,534,535,538,539], [521,522,526,527,536,537], [521,525,526,536], [522,523,527,528,537,538], [523,524,528,529,538,539], [530,531,532,540,541,542], [531,532,534,535,541,542,544,545], [531,533,534,541,543,544], [533,534,537,538,543,544], [533,536,537,543], [534,535,538,539,544,545], [540,541,542,546,547,548], [541,542,544,545,547,548], [541,543,544,547], [546,547,548,549]]

def st : List (List ℕ) := st0 ++ (st1 ++ (st2 ++ (st3)))

set_option maxRecDepth 20000 in
lemma st0_ok : st0.all (fun S => rowOk ⟨1, S, [], [], 0⟩) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma st1_ok : st1.all (fun S => rowOk ⟨1, S, [], [], 0⟩) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma st2_ok : st2.all (fun S => rowOk ⟨1, S, [], [], 0⟩) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma st3_ok : st3.all (fun S => rowOk ⟨1, S, [], [], 0⟩) = true := by decide +kernel

def co0 : List Row := [⟨1,[87,88,133,141,142],[67],[],0⟩, ⟨1,[221,285,294,295,466],[277],[],0⟩, ⟨1,[403,410,443,448,449],[350],[],0⟩, ⟨4,[516,522,539,542,543],[],[543,542,539,522,516],18005234433⟩, ⟨0,[1,2,3,330,331,332,333,334,335],[0],[],0⟩, ⟨0,[19,34,55,280,281,282,343,344,349,356,357,398,399,404,405,411,412],[350],[],0⟩, ⟨0,[336,340,341,345,346,347,391,396,400,401,402,436,440,441,445,446,447],[395],[],0⟩, ⟨0,[222,223,224,276,278,286,287,288,330,332,335,385,387,390,430,432,435],[277],[],0⟩, ⟨0,[38,39,40,44,45,59,60,61,66,68,72,73,95,96,97,102,103,104,108,109],[67],[],0⟩, ⟨1,[18,31,33,52],[25],[],0⟩, ⟨1,[225,226,235,297,298],[394],[],0⟩, ⟨1,[361,362,371,408,416],[463],[],0⟩, ⟨6,[22,31,32,35,65,76,82],[25],[22,25,31,32,35,65,76,82],2514080081901668347449744360562022810400⟩, ⟨7,[259,261,263,309,517,524,540,545],[],[545,263,540,261,259,524,517,309],2514080081901668347449744360562022810400⟩, ⟨0,[278,279,280,288,289,290,334,335,338,339,343,344,389,390,393,398,399,434,435,438,439,443,444],[394],[],0⟩, ⟨0,[409,410,411,417,418,419,426,427,428,454,455,456,462,464,490,491,492],[463],[],0⟩, ⟨0,[10,11,14,15,20,21,26,29,30,41,42,46,47,50,51,340,341,345,346,347,352,353,354],[25],[],0⟩, ⟨1,[70,99,100,106,144],[370],[],0⟩, ⟨1,[156,160,205,210,211],[370],[],0⟩, ⟨1,[408,409,453,460,461],[370],[],0⟩, ⟨1,[452,453,482,483,489],[395],[],0⟩, ⟨0,[69,74,78,105,110,114,150,155,159,360,361,362,369,371,379,380,381,415,416,417,424,425,426],[370],[],0⟩, ⟨1,[354,403,409,410,448],[395],[],0⟩, ⟨1,[442,448,472,477,478],[395],[],0⟩, ⟨1,[102,141,147,148,196],[131],[],0⟩, ⟨4,[229,237,281,420,493],[],[229,237,281,420,493],18005234433⟩, ⟨3,[56,129,414,421],[378],[421,414,378,129,56],18005234433⟩, ⟨0,[87,88,89,123,125,132,133,134,168,169,170,178,179,180,187,188,189],[124],[],0⟩, ⟨0,[85,86,87,93,94,95,121,122,123,130,132,138,139,140,176,177,178,185,186,187,193,194,195],[131],[],0⟩, ⟨0,[92,99,105,137,144,150,192,199,205,367,368,369,377,379,422,423,424],[378],[],0⟩, ⟨8,[31,32,60,65,73,76,82,86,124],[],[31,60,65,73,76,82,86,124,32],703071229782860871190116025508238144⟩, ⟨7,[467,473,484,514,517,518,524,527],[],[527,524,518,517,514,484,473,467],2514080081901668347449744360562022810400⟩, ⟨3,[74,363,403,408],[29],[408,403,363,74,29],18005234433⟩, ⟨5,[74,363,403,416,484,489],[463,29],[463,416,363,74,489,484,403,29],2514080081901668347449744360562022810400⟩, ⟨0,[10,11,14,15,17,18,25,26,30,32,33,46,47,50,51,53,54,340,341,342,346,347,348,353,354,355],[29],[],0⟩, ⟨0,[337],[29,395],[29,337,395],528⟩, ⟨0,[352],[29,395],[29,352,395],528⟩, ⟨1,[79,80,82,117,118],[156],[],0⟩, ⟨1,[199,200,260,265,266],[156],[],0⟩, ⟨0,[358,359,360,367,368,369,377,378,379,413,414,415,422,424,458,459,460],[423],[],0⟩, ⟨0,[105,106,107,110,111,112,114,115,116,150,151,152,155,157,159,160,161,205,206,207,210,211,212,214,215,216],[156],[],0⟩, ⟨1,[57,58,65,101,102],[131],[],0⟩, ⟨1,[142,143,149,203,204],[251],[],0⟩, ⟨4,[129,165,231,247,466],[124],[165,129,247,231,466,124],92445701444353⟩, ⟨2,[167,233,249],[131,124],[167,131,249,233,124],18005234433⟩, ⟨0,[179,180,181,188,189,190,196,197,198,242,243,244,250,252,257,258,259,304,305,306,311,312,313,317,318,319],[251],[],0⟩, ⟨0,[171],[124,251],[124,171,251],528⟩, ⟨1,[171,181,243,244,251],[124],[],0⟩, ⟨1,[206,260,261,265,320],[271],[],0⟩, ⟨6,[154,155,157,199,261,263,269],[271],[271,157,269,155,154,263,261,199],2514080081901668347449744360562022810400⟩, ⟨4,[152,155,199,261,269],[],[269,155,152,261,199],18005234433⟩, ⟨0,[220,221,222,230,231,232,239,240,241,285,286,295,302,303,430,466,494],[294],[],0⟩, ⟨0,[207,208,209,212,213,216,266,267,268,270,273,324,325,326,327,328,329],[271],[],0⟩, ⟨1,[299,449,450,480,486],[394],[],0⟩, ⟨1,[437,442,477,478,483],[395],[],0⟩, ⟨7,[386,392,403,450,468,469,475,478],[],[469,392,478,403,386,468,475,450],2514080081901668347449744360562022810400⟩, ⟨7,[80,81,155,157,163,382,418,425],[],[163,81,382,418,80,157,155,425],2514080081901668347449744360562022810400⟩, ⟨0,[41,42,46,47,50,51,69,70,75,78,79,105,106,110,111,114,115,352,353,354,360,361,362,369,370,371],[74],[],0⟩, ⟨1,[85,130,138,139,194],[123],[],0⟩, ⟨0,[86,87,88,122,124,131,132,133,167,168,169,177,178,179,186,187,188],[123],[],0⟩]

def co1 : List Row := [⟨1,[95,139,140,186],[124],[],0⟩, ⟨1,[223,276,277,287,385],[294],[],0⟩, ⟨3,[242,248,468,515],[294],[294,468,242,248,515],18005234433⟩, ⟨1,[221,275,276,285,385],[296],[],0⟩, ⟨1,[225,278,279,289,390],[296],[],0⟩, ⟨4,[6,7,10,27,33],[],[6,7,10,27,33],18005234433⟩, ⟨0,[222,223,224,232,233,234,241,242,243,286,287,288,295,297,303,304,305,430,432,435,466,468,471,494,496,499],[296],[],0⟩, ⟨7,[244,250,259,263,296,475,524,545],[],[259,524,244,475,545,263,250,296],2514080081901668347449744360562022810400⟩, ⟨8,[155,199,259,261,263,269,529,540,545],[],[269,545,263,540,261,199,259,529,155],703071229782860871190116025508238144⟩, ⟨1,[31,33,53,54],[75],[],0⟩, ⟨1,[117,118,160,161,163],[75],[],0⟩, ⟨4,[4,169,225,386,392],[277,394,395,25],[4,277,394,386,392,395,225,169,25],703071229782860871190116025508238144⟩, ⟨2,[4,348,392],[25,395],[4,25,348,392,395],18005234433⟩, ⟨2,[4,32,392],[9,394,395,25,350],[4,392,9,394,395,25,32,350],2514080081901668347449744360562022810400⟩, ⟨2,[22,35,65],[75,25],[22,65,75,25,35],18005234433⟩, ⟨0,[1,2,3,7,8,17,18,19,333,334,335,337,338,339,342,343,344],[9],[],0⟩, ⟨0,[41,42,43,46,47,48,50,51,52,69,70,71,74,76,78,79,80,105,106,107,110,111,112,114,115,116],[75],[],0⟩, ⟨4,[56,129,378,414,421],[],[421,414,378,129,56],18005234433⟩, ⟨1,[201,207,254,260,261],[144],[],0⟩, ⟨8,[60,73,80,126,133,148,158,169,235],[],[126,73,148,60,133,169,158,80,235],703071229782860871190116025508238144⟩, ⟨6,[71,74,146,156,380,416,423],[144],[380,144,156,146,423,416,74,71],2514080081901668347449744360562022810400⟩, ⟨4,[404,418,465,486,491],[],[465,486,404,418,491],18005234433⟩, ⟨0,[92,93,99,100,105,106,137,138,145,150,151,192,193,199,200,205,206,367,368,369,377,378,379],[144],[],0⟩, ⟨1,[21,22,26,37,43],[69],[],0⟩, ⟨1,[51,76,79,80,112],[69],[],0⟩, ⟨1,[56,84,85,358],[144],[],0⟩, ⟨1,[345,346,400,406,407],[69],[],0⟩, ⟨2,[380,416,423],[144,69],[423,144,69,416,380],18005234433⟩, ⟨5,[56,129,380,400,414,421],[],[421,129,56,414,400,380],92445701444353⟩, ⟨0,[35,36,41,42,46,47,63,64,70,74,75,99,100,105,106,110,111,351,352,353,359,360,361,368,369,370],[69],[],0⟩, ⟨1,[152,153,158,201,207],[268],[],0⟩, ⟨1,[181,190,234,243,244],[124],[],0⟩, ⟨5,[122,223,231,275,387,515],[],[275,387,223,231,122,515],92445701444353⟩, ⟨0,[202,203,204,208,209,213,262,263,264,267,271,321,322,323,325,326,328],[268],[],0⟩, ⟨1,[41,46,74,361,362],[401],[],0⟩, ⟨6,[20,29,63,74,363,403,406],[401],[20,401,29,403,406,63,74,363],2514080081901668347449744360562022810400⟩, ⟨3,[20,63,361,406],[401],[406,401,361,63,20],18005234433⟩, ⟨0,[50,51,52,53,54,55,78,79,80,81,83,114,115,116,117,118,119],[82],[],0⟩, ⟨0,[340,341,345,346,347,352,353,354,395,396,400,402,407,408,409,440,441,445,446,447,452,453,454],[401],[],0⟩, ⟨1,[100,101,106,139,146],[199],[],0⟩, ⟨1,[440,472,476,500],[484],[],0⟩, ⟨7,[380,391,401,406,416,423,473,476],[199],[476,423,416,406,401,391,380,199,473],703071229782860871190116025508238144⟩, ⟨8,[73,76,126,133,143,148,158,169,225],[],[73,126,133,143,148,158,169,225,76],703071229782860871190116025508238144⟩, ⟨4,[71,74,99,146,156],[],[99,74,156,146,71],18005234433⟩, ⟨0,[441,442,443,447,448,449,454,455,456,477,478,479,483,485,490,491,492,505,506,507,511,512,513],[484],[],0⟩, ⟨0,[137,138,144,145,150,151,192,193,200,205,206,254,260,265,377,378,379],[199],[],0⟩, ⟨1,[124,125,133,187,188],[233],[],0⟩, ⟨1,[221,285,294,466],[277],[],0⟩, ⟨1,[225,471],[277,233,394],[277,233,471,394,225],18005234433⟩, ⟨4,[225,386,392,468,469],[277,233,394],[386,468,277,233,469,392,394,225],2514080081901668347449744360562022810400⟩, ⟨0,[168,169,170,178,179,180,222,223,224,232,234,241,242,243,286,287,288,295,296,297,303,304,305],[233],[],0⟩, ⟨1,[44,65,71,72,101],[60],[],0⟩, ⟨1,[279,439,443,444],[350],[],0⟩, ⟨4,[141,146,186,250,262],[],[186,146,262,250,141],18005234433⟩, ⟨7,[143,148,227,235,246,252,264,279],[350],[143,227,235,246,252,264,279,350,148],703071229782860871190116025508238144⟩, ⟨6,[65,86,133,146,186,250,262],[60],[86,133,186,250,60,65,146,262],2514080081901668347449744360562022810400⟩, ⟨8,[154,155,157,264,269,271,382,418,425],[],[382,271,157,269,155,425,154,264,418],703071229782860871190116025508238144⟩, ⟨0,[38,39,40,59,61,66,67,68,87,88,89,95,96,97,102,103,104],[60],[],0⟩, ⟨1,[19,32,33,34,343],[4],[],0⟩, ⟨1,[35,56,63,351,352],[423],[],0⟩]

def co2 : List Row := [⟨1,[217,218,272,273,274],[156],[],0⟩, ⟨6,[73,74,76,99,146,148,158],[156],[158,76,156,74,73,148,146,99],2514080081901668347449744360562022810400⟩, ⟨3,[71,74,99,146],[156],[99,74,156,146,71],18005234433⟩, ⟨0,[1,2,5,7,8,10,11,14,15,17,18,333,336,337,340,341,342],[4],[],0⟩, ⟨7,[154,155,157,199,261,263,269,271],[],[271,157,269,155,154,263,261,199],2514080081901668347449744360562022810400⟩, ⟨5,[225,233,386,392,468,469],[277,394],[386,468,277,233,469,392,394,225],2514080081901668347449744360562022810400⟩, ⟨1,[307,314,524,529,539],[251],[],0⟩, ⟨1,[322,323,535,539,545],[251],[],0⟩, ⟨3,[126,133,169,235],[251],[126,235,251,133,169],18005234433⟩, ⟨4,[402,416,463,484,489],[],[489,416,402,484,463],18005234433⟩, ⟨4,[242,248,294,468,515],[],[294,468,242,248,515],18005234433⟩, ⟨0,[2,5,8,11,12,13,15,16,18],[6],[],0⟩, ⟨1,[316,515,516,517,530],[545],[],0⟩, ⟨6,[9,22,25,31,32,35,58],[350,394],[9,22,25,31,32,350,35,58,394],703071229782860871190116025508238144⟩, ⟨5,[9,32,403,450,475,478],[350,394],[350,394,450,475,9,32,403,478],2514080081901668347449744360562022810400⟩, ⟨0,[317,318,319,322,323,326,531,532,534,535,538,539,541,542,544,547,548],[545],[],0⟩, ⟨1,[184,247,254,255],[145],[],0⟩, ⟨0,[92,93,94,99,100,101,105,106,107,137,138,139,144,146,150,151,152,192,193,194,199,200,201,205,206,207],[145],[],0⟩, ⟨4,[62,67,88,135,149],[],[62,67,88,135,149],18005234433⟩, ⟨0,[114,115,116,117,118,119,159,160,161,162,164,214,215,216,217,218,219],[163],[],0⟩, ⟨0,[10,11,21,25,26,35,36,41,42,46,47,340,345,346,351,352,353],[20],[],0⟩, ⟨1,[83,355,363,364,410],[350],[],0⟩, ⟨1,[88,89,133,140,141],[67],[],0⟩, ⟨3,[474,514,524,527],[484],[527,484,474,524,514],18005234433⟩, ⟨5,[472,482,514,516,522,525],[],[525,482,472,522,516,514],92445701444353⟩, ⟨1,[516,518,519,533,537],[545],[],0⟩, ⟨4,[393,403,450,475,478],[],[478,475,450,403,393],18005234433⟩, ⟨7,[393,403,418,465,475,478,486,491],[],[491,486,478,475,465,418,403,393],2514080081901668347449744360562022810400⟩, ⟨1,[58,59,65,100,101],[131],[],0⟩, ⟨3,[225,233,277,471],[394],[277,233,471,394,225],18005234433⟩, ⟨1,[35,63,69,70,351],[25],[],0⟩, ⟨0,[11,12,13,21,23,26,27,28,36,37,38,42,43,44,47,48,49],[22],[],0⟩, ⟨1,[433,469,473,474,502],[468],[],0⟩, ⟨1,[438,469,473,474,497],[468],[],0⟩, ⟨5,[167,233,277,386,391,469],[468,124,131],[167,386,468,277,233,124,469,391,131],703071229782860871190116025508238144⟩, ⟨5,[141,146,167,233,250,262],[124,131],[124,131,141,146,167,233,250,262],2514080081901668347449744360562022810400⟩, ⟨6,[225,233,277,386,392,394,469],[468],[386,468,277,233,469,392,394,225],2514080081901668347449744360562022810400⟩, ⟨4,[78,155,382,418,425],[],[382,418,78,155,425],18005234433⟩, ⟨0,[286,287,288,295,296,297,303,304,305,430,431,432,434,435,466,467,470,471,494,495,496,498,499],[468],[],0⟩, ⟨1,[139,185,186,194,247],[199],[],0⟩, ⟨6,[60,73,76,86,133,148,158],[65],[60,65,73,76,86,133,148,158],2514080081901668347449744360562022810400⟩, ⟨0,[36,37,38,42,43,44,57,58,59,64,66,70,71,72,93,94,95,100,101,102,106,107,108],[65],[],0⟩, ⟨1,[196,241,249,250],[131],[],0⟩, ⟨4,[227,235,279,405,480],[],[227,405,480,235,279],18005234433⟩, ⟨7,[227,235,246,252,279,405,486,529],[],[227,235,246,252,279,405,486,529],2514080081901668347449744360562022810400⟩, ⟨7,[154,155,157,163,263,271,382,425],[463],[271,382,155,163,157,154,425,463,263],703071229782860871190116025508238144⟩, ⟨1,[111,152,156,157,207],[144],[],0⟩, ⟨4,[20,380,406,416,423],[401,144,63],[423,416,406,401,380,144,63,20],2514080081901668347449744360562022810400⟩, ⟨0,[35,36,41,42,56,57,64,69,70,92,93,99,100,105,106,351,352,358,359,360,367,368,369],[63],[],0⟩, ⟨1,[10,20,25,340,341],[408],[],0⟩, ⟨1,[451,459,481,487,488],[408],[],0⟩, ⟨5,[58,84,131,184,248,260],[144,63],[184,144,84,63,260,248,131,58],2514080081901668347449744360562022810400⟩, ⟨3,[29,74,363,403],[408],[408,403,363,74,29],18005234433⟩, ⟨8,[34,81,227,246,259,365,405,486,529],[],[365,246,486,227,405,34,529,259,81],703071229782860871190116025508238144⟩, ⟨6,[29,34,74,81,365,403,405],[408],[34,81,29,74,365,405,403,408],2514080081901668347449744360562022810400⟩, ⟨0,[345,346,347,352,353,354,360,361,362,400,401,402,407,409,415,416,417,445,446,447,452,453,454,460,461,462],[408],[],0⟩, ⟨1,[69,74,361,370,371],[156],[],0⟩, ⟨1,[347,354,395,401,402],[20],[],0⟩, ⟨4,[60,65,86,133,147],[],[60,133,147,65,86],18005234433⟩, ⟨6,[467,473,514,517,518,524,527],[484],[527,524,518,517,514,484,473,467],2514080081901668347449744360562022810400⟩]

def co3 : List Row := [⟨1,[194,201,260,261,265],[144],[],0⟩, ⟨6,[4,9,22,25,32,65,279],[35,350],[22,9,32,4,25,35,350,279,65],703071229782860871190116025508238144⟩, ⟨0,[20,21,36,41,42,56,57,63,64,69,70,345,351,352,358,359,360],[35],[],0⟩, ⟨0,[36,37,38,57,59,64,65,66,85,86,87,93,94,95,100,101,102],[58],[],0⟩, ⟨1,[379,380,425,426],[74],[],0⟩, ⟨1,[32,397],[9,394,350],[9,394,397,32,350],18005234433⟩, ⟨6,[58,71,74,84,131,146,156],[63],[58,63,71,74,84,131,146,156],2514080081901668347449744360562022810400⟩, ⟨1,[110,111,156,160,161],[82],[],0⟩, ⟨1,[431,467,468,471,499],[473],[],0⟩, ⟨4,[20,63,380,406,423],[416,401,144],[423,416,406,401,380,144,63,20],2514080081901668347449744360562022810400⟩, ⟨4,[391,463,476,484,489],[473,416,401],[489,484,476,473,463,416,401,391],2514080081901668347449744360562022810400⟩, ⟨7,[126,133,143,148,169,235,252,264],[],[126,133,143,148,169,235,252,264],2514080081901668347449744360562022810400⟩, ⟨0,[352,353,354,360,361,362,369,370,371,407,408,409,415,417,424,425,426,452,453,454,460,461,462],[416],[],0⟩, ⟨0,[433,434,436,437,438,441,442,443,469,470,472,474,477,478,479,497,498,500,501,502,505,506,507],[473],[],0⟩, ⟨1,[304,311,515,517,530],[248],[],0⟩, ⟨5,[71,74,146,156,380,423],[144,416],[380,144,156,146,423,416,74,71],2514080081901668347449744360562022810400⟩, ⟨4,[58,84,131,184,260],[144,63,248],[184,144,84,63,260,248,131,58],2514080081901668347449744360562022810400⟩, ⟨3,[20,380,406,423],[416,401,144,63],[423,416,406,401,380,144,63,20],2514080081901668347449744360562022810400⟩, ⟨0,[176,177,178,185,186,187,193,194,195,239,240,241,247,249,254,255,256,302,303,309,310,315,316],[248],[],0⟩, ⟨1,[125,126,135,190,191],[235],[],0⟩, ⟨1,[126,127,135,189,190],[235],[],0⟩, ⟨1,[191,246,253,308],[235],[],0⟩, ⟨1,[278,279,394,439,444],[235],[],0⟩, ⟨1,[296,304,435,468,471],[235],[],0⟩, ⟨6,[143,148,227,246,252,264,279],[235,350],[143,227,235,246,252,264,279,350,148],703071229782860871190116025508238144⟩, ⟨6,[391,401,416,463,473,476,489],[484],[489,484,476,473,463,416,401,391],2514080081901668347449744360562022810400⟩, ⟨0,[170,171,172,180,181,182,224,225,226,234,236,243,244,245,288,289,290,297,298,299,305,306,307],[235],[],0⟩, ⟨1,[460,461,489,490],[401],[],0⟩, ⟨1,[17,337,338,342,393],[350],[],0⟩, ⟨1,[78,81,114,355,363],[416],[],0⟩, ⟨1,[323,531,532,542,545],[524],[],0⟩, ⟨1,[351,400,406,445],[416],[],0⟩, ⟨1,[497,516,518,531],[524],[],0⟩, ⟨5,[391,401,463,473,476,489],[484,416],[489,484,476,473,463,416,401,391],2514080081901668347449744360562022810400⟩, ⟨6,[260,309,514,517,527,540,545],[524,484],[527,540,517,545,524,514,309,260,484],703071229782860871190116025508238144⟩, ⟨5,[467,473,514,517,518,527],[524,484],[527,524,518,517,514,484,473,467],2514080081901668347449744360562022810400⟩, ⟨5,[393,403,450,475,514,527],[484,524],[514,484,450,403,527,524,475,393],2514080081901668347449744360562022810400⟩, ⟨0,[305,306,307,312,313,314,318,319,498,499,502,503,507,508,519,520,523,528,529,534,535,538,539],[524],[],0⟩, ⟨1,[472,476,477,504,510],[527],[],0⟩, ⟨0,[500,501,502,505,506,507,511,512,513,521,522,523,526,528,536,537,538],[527],[],0⟩, ⟨1,[136,183,191,246],[171],[],0⟩, ⟨1,[160,161,163,217,218],[269],[],0⟩, ⟨1,[240,302,309,310,515],[296],[],0⟩, ⟨1,[385,386,387,431,434],[296],[],0⟩, ⟨4,[472,482,512,522,525],[],[525,522,512,482,472],18005234433⟩, ⟨0,[205,206,207,210,211,212,214,215,216,265,266,270,272,273,324,327,329],[269],[],0⟩, ⟨0,[125,126,127,170,172,180,181,182,224,225,226,234,235,236,243,244,245],[171],[],0⟩, ⟨1,[155,210,371,380,381],[163],[],0⟩, ⟨4,[129,247,378,414,421],[58],[421,414,378,129,247,58],92445701444353⟩, ⟨0,[91,127,136,172,173,174,182,183,191],[128],[],0⟩, ⟨1,[97,135,142,143,190],[124],[],0⟩, ⟨4,[35,58,84,184,515],[294,131,248,468],[294,84,131,184,248,515,58,35,468],703071229782860871190116025508238144⟩, ⟨7,[71,74,80,81,99,146,157,163],[],[80,157,71,146,163,81,74,99],2514080081901668347449744360562022810400⟩, ⟨2,[167,233,515],[294,248,131,468,124],[294,248,167,131,515,468,233,124],2514080081901668347449744360562022810400⟩, ⟨1,[65,71,93,100,101],[35],[],0⟩, ⟨4,[80,81,110,157,163],[],[163,157,110,81,80],18005234433⟩, ⟨7,[9,22,25,31,32,35,58,394],[350],[9,22,25,31,32,350,35,58,394],703071229782860871190116025508238144⟩, ⟨4,[257,261,309,517,540],[],[540,261,257,517,309],18005234433⟩, ⟨1,[5,6,8,12,16],[29],[],0⟩, ⟨1,[7,8,9,19,343],[29],[],0⟩]

def co4 : List Row := [⟨1,[48,52,79,80,82],[29],[],0⟩, ⟨1,[312,502,503,520,524],[468],[],0⟩, ⟨1,[336,337,391,395,396],[29],[],0⟩, ⟨1,[20,25,46,47,345],[63],[],0⟩, ⟨1,[210,211,269,272,273],[163],[],0⟩, ⟨1,[337,338,389,390,393],[0],[],0⟩, ⟨5,[20,378,414,461,482,487],[],[487,482,461,414,378,20],92445701444353⟩, ⟨3,[20,361,401,406],[63],[406,401,361,63,20],18005234433⟩, ⟨1,[48,52,80,82],[29],[],0⟩, ⟨1,[226,227,237,300,301],[405],[],0⟩, ⟨1,[345,401,408,409],[74],[],0⟩, ⟨5,[58,63,84,144,184,260],[248,131],[184,144,84,63,260,248,131,58],2514080081901668347449744360562022810400⟩, ⟨6,[34,81,365,418,465,486,491],[405],[365,405,465,486,34,81,418,491],2514080081901668347449744360562022810400⟩, ⟨4,[34,81,365,403,408],[29,74,405],[34,81,29,74,365,405,403,408],2514080081901668347449744360562022810400⟩, ⟨3,[34,81,365,410],[405],[365,81,410,405,34],18005234433⟩, ⟨0,[280,281,282,290,291,292,343,344,349,350,356,357,398,399,404,411,412,443,444,449,450,456,457],[405],[],0⟩, ⟨1,[20,35,36,345],[74],[],0⟩, ⟨1,[36,64,65,71,107],[74],[],0⟩, ⟨1,[202,257,262,263,317],[248],[],0⟩, ⟨1,[349,356,397,403,404],[29],[],0⟩, ⟨8,[80,81,157,163,365,418,465,491,514],[],[163,465,418,365,81,80,491,514,157],703071229782860871190116025508238144⟩, ⟨1,[126,127,136,171,181],[246],[],0⟩, ⟨7,[144,391,401,416,423,469,476,489],[380],[423,476,401,489,416,380,391,469,144],703071229782860871190116025508238144⟩, ⟨0,[172,173,174,182,183,191,236,237,238,245,253,299,300,301,307,308,314],[246],[],0⟩, ⟨0,[105,110,114,150,155,159,205,210,214,369,370,371,379,381,424,425,426],[380],[],0⟩, ⟨1,[192,193,199,378],[84],[],0⟩, ⟨2,[63,131,145],[84,58],[84,63,145,131,58],18005234433⟩, ⟨5,[63,71,74,131,146,156],[58,84],[58,63,71,74,84,131,146,156],2514080081901668347449744360562022810400⟩, ⟨4,[126,133,169,235,251],[],[126,235,251,133,169],18005234433⟩, ⟨6,[63,131,167,248,294,467,515],[84,58],[84,294,248,167,131,58,515,467,63],703071229782860871190116025508238144⟩, ⟨0,[56,57,85,92,93,120,121,129,130,137,138,358,366,367,375,376,377],[84],[],0⟩, ⟨1,[251,306,312,313,503],[296],[],0⟩, ⟨3,[6,7,27,33],[10],[6,7,10,27,33],18005234433⟩, ⟨0,[4,5,11,14,15,20,21,25,26,29,30,336,340,341,345,346,347],[10],[],0⟩, ⟨1,[169,223,224,233,288],[244],[],0⟩, ⟨1,[173,226,227,237,290],[244],[],0⟩, ⟨1,[300,308,508,514,529],[244],[],0⟩, ⟨1,[318,319,524,529,539],[244],[],0⟩, ⟨7,[259,261,263,269,271,380,524,545],[199],[545,269,261,271,263,259,199,380,524],703071229782860871190116025508238144⟩, ⟨6,[250,259,263,296,475,524,545],[244],[259,524,244,475,545,263,250,296],2514080081901668347449744360562022810400⟩, ⟨0,[170,171,172,180,181,182,189,190,191,234,235,236,243,245,251,252,253,297,298,299,305,306,307,312,313,314],[244],[],0⟩, ⟨1,[85,86,131,139,140],[65],[],0⟩, ⟨1,[124,125,134,169,179],[244],[],0⟩, ⟨1,[127,128,136,173,183],[244],[],0⟩, ⟨1,[409,410,418,463,464],[484],[],0⟩, ⟨4,[35,74,99,146,156],[65,22,25],[35,65,99,146,22,25,74,156],2514080081901668347449744360562022810400⟩, ⟨4,[31,32,35,76,82],[22,25,65],[22,25,31,32,35,65,76,82],2514080081901668347449744360562022810400⟩, ⟨1,[4,7,17,18,336],[25],[],0⟩, ⟨1,[39,45,73,77],[22],[],0⟩, ⟨1,[401,402,409,440,446],[484],[],0⟩, ⟨6,[393,403,450,475,514,524,527],[484],[514,484,450,403,527,524,475,393],2514080081901668347449744360562022810400⟩, ⟨4,[4,9,32,35,279],[22,25,350,65],[22,9,32,4,25,35,350,279,65],703071229782860871190116025508238144⟩, ⟨0,[42,43,44,47,48,49,51,52,70,71,72,75,77,79,80,106,107,108,111,112,113,115,116],[76],[],0⟩, ⟨1,[50,51,78,81,363],[34],[],0⟩, ⟨0,[17,18,19,32,33,53,54,55,342,343,344,348,349,350,355,356,357],[34],[],0⟩, ⟨1,[152,156,157,211,215],[271],[],0⟩, ⟨3,[139,184,248,260],[144],[184,248,139,144,260],18005234433⟩, ⟨1,[176,177,186,248,249],[294],[],0⟩, ⟨1,[320,321,540,546,548],[271],[],0⟩, ⟨1,[377,378,423,424],[63],[],0⟩]

def co5 : List Row := [⟨1,[290,393,394,439,444],[350],[],0⟩, ⟨1,[348,355,396,402,403],[25],[],0⟩, ⟨1,[444,474,475,480,502],[484],[],0⟩, ⟨1,[137,184,185,192,247],[201],[],0⟩, ⟨1,[150,205,210,211,269],[201],[],0⟩, ⟨1,[247,248,309,315,316],[201],[],0⟩, ⟨1,[269,270,324,325,327],[201],[],0⟩, ⟨4,[268,270,320,542,549],[],[549,270,268,542,320],18005234433⟩, ⟨0,[138,139,140,145,146,147,151,152,153,193,194,195,200,202,206,207,208,254,255,256,260,261,262,265,266,267],[201],[],0⟩, ⟨1,[171,225,226,235,290],[246],[],0⟩, ⟨4,[122,231,275,387,515],[223],[275,387,223,231,122,515],92445701444353⟩, ⟨0,[168,169,170,222,224,232,233,234,276,277,278,286,287,288,295,296,297],[223],[],0⟩, ⟨1,[50,74,75,78,354],[20],[],0⟩, ⟨6,[246,250,252,475,486,520,529],[296],[529,252,520,250,246,486,475,296],2514080081901668347449744360562022810400⟩, ⟨3,[244,250,475,520],[296],[296,250,520,475,244],18005234433⟩, ⟨1,[74,110,354,361,362],[82],[],0⟩, ⟨1,[187,188,250,257,258],[148],[],0⟩, ⟨1,[358,359,414,423,424],[144],[],0⟩, ⟨7,[22,31,34,60,65,76,86,133],[82],[60,31,76,22,65,86,82,34,133],703071229782860871190116025508238144⟩, ⟨6,[60,65,73,76,86,133,158],[148],[60,65,73,76,86,133,148,158],2514080081901668347449744360562022810400⟩, ⟨0,[239,240,241,247,248,249,254,255,256,302,303,310,315,316,494,515,530],[309],[],0⟩, ⟨0,[95,96,97,102,103,104,108,109,140,141,142,147,149,153,154,195,196,197,202,203,204,208,209],[148],[],0⟩, ⟨1,[341,347,401,402,408],[20],[],0⟩, ⟨5,[29,74,363,401,403,406],[20,63],[20,401,29,403,406,63,74,363],2514080081901668347449744360562022810400⟩, ⟨4,[29,74,363,403,408],[],[408,403,363,74,29],18005234433⟩, ⟨0,[93,94,95,100,101,102,106,107,108,138,139,140,145,147,151,152,153,193,194,195,200,201,202,206,207,208],[146],[],0⟩, ⟨1,[107,152,157,158,213],[148],[],0⟩, ⟨6,[63,144,380,401,406,416,423],[20],[423,416,406,401,380,144,63,20],2514080081901668347449744360562022810400⟩, ⟨1,[22,23,28,37,43],[73],[],0⟩, ⟨1,[81,83,363,371,372],[163],[],0⟩, ⟨1,[469,472,473,497,498],[527],[],0⟩, ⟨1,[498,519,520,524,539],[527],[],0⟩, ⟨4,[246,252,298,486,529],[],[246,252,298,486,529],18005234433⟩, ⟨0,[38,39,40,44,45,49,66,67,68,72,77,102,103,104,108,109,113],[73],[],0⟩, ⟨2,[361,401,406],[63,20],[406,401,361,63,20],18005234433⟩, ⟨1,[50,74,78,361,370],[418],[],0⟩, ⟨1,[347,395,401,402,440],[392],[],0⟩, ⟨6,[29,74,155,382,403,408,425],[418],[425,418,408,403,382,155,74,29],2514080081901668347449744360562022810400⟩, ⟨0,[354,355,356,362,363,364,371,372,373,409,410,411,417,419,426,427,428,454,455,456,462,463,464],[418],[],0⟩, ⟨0,[333,334,336,337,338,341,342,343,388,389,391,393,396,397,398,433,434,436,437,438,441,442,443],[392],[],0⟩, ⟨1,[194,195,201,260,261],[309],[],0⟩, ⟨1,[157,158,161,208,213],[269],[],0⟩, ⟨0,[13,23,28,38,39,40,44,45,49],[24],[],0⟩, ⟨1,[139,146,200,201,206],[99],[],0⟩, ⟨1,[351,352,406,413,414],[99],[],0⟩, ⟨1,[366,376,413,421,422],[99],[],0⟩, ⟨0,[56,57,63,64,69,70,92,93,100,105,106,137,138,144,145,150,151,358,359,360,367,368,369,377,378,379],[99],[],0⟩, ⟨4,[161,162,210,270,274],[],[274,162,161,270,210],18005234433⟩, ⟨4,[73,76,101,148,158],[],[73,76,101,148,158],18005234433⟩, ⟨1,[447,448,484,491,492],[418],[],0⟩, ⟨1,[448,449,484,490,491],[418],[],0⟩, ⟨7,[227,235,279,393,403,405,475,478],[],[279,405,393,403,227,235,475,478],2514080081901668347449744360562022810400⟩, ⟨1,[159,162,372,373,382],[82],[],0⟩, ⟨8,[416,463,467,473,484,489,515,518,527],[],[489,518,473,527,484,463,467,515,416],703071229782860871190116025508238144⟩, ⟨0,[341,342,343,347,348,349,354,355,356,396,397,398,402,404,409,410,411,441,442,443,447,448,449,454,455,456],[403],[],0⟩, ⟨1,[37,65,71,72,108],[60],[],0⟩, ⟨5,[58,71,74,84,131,146],[63,156],[58,63,71,74,84,131,146,156],2514080081901668347449744360562022810400⟩, ⟨3,[58,84,131,145],[63],[84,63,145,131,58],18005234433⟩, ⟨1,[361,406],[401,63,20],[406,401,361,63,20],18005234433⟩, ⟨3,[29,74,363,406],[20,401,403,63],[20,401,29,403,406,63,74,363],2514080081901668347449744360562022810400⟩]

def co6 : List Row := [⟨1,[201,261,262,267,325],[269],[],0⟩, ⟨1,[495,498,515,516,517],[296],[],0⟩, ⟨1,[110,114,151,155,156],[76],[],0⟩, ⟨1,[35,36,63,69,360],[25],[],0⟩, ⟨1,[120,175,184,185,247],[167],[],0⟩, ⟨1,[247,248,302,303,309],[167],[],0⟩, ⟨6,[9,22,31,32,35,58,394],[25,350],[9,22,25,31,32,350,35,58,394],703071229782860871190116025508238144⟩, ⟨0,[121,122,123,166,168,176,177,178,220,221,222,230,231,232,239,240,241],[167],[],0⟩, ⟨1,[37,59,65,95],[73],[],0⟩, ⟨1,[84,85,129,137,377],[63],[],0⟩, ⟨1,[94,101,145,146,151],[63],[],0⟩, ⟨8,[34,82,246,252,365,405,465,486,529],[],[246,365,405,465,486,529,34,82,252],703071229782860871190116025508238144⟩, ⟨8,[22,31,34,60,65,76,82,86,133],[],[60,31,76,22,65,86,82,34,133],703071229782860871190116025508238144⟩, ⟨1,[290,393,439,444],[350],[],0⟩, ⟨1,[431,434,466,467,468],[277],[],0⟩, ⟨7,[141,146,154,157,186,250,263,271],[],[154,263,141,250,271,157,146,186],2514080081901668347449744360562022810400⟩, ⟨8,[154,155,157,163,263,271,382,425,463],[],[271,382,155,163,157,154,425,463,263],703071229782860871190116025508238144⟩, ⟨4,[386,392,439,468,469],[],[386,392,439,468,469],18005234433⟩, ⟨1,[169,170,233,241,242],[133],[],0⟩, ⟨1,[186,194,241,248,249],[133],[],0⟩, ⟨4,[467,473,503,517,518],[],[518,517,503,473,467],18005234433⟩, ⟨0,[87,88,89,95,96,97,123,124,125,132,134,140,141,142,178,179,180,187,188,189,195,196,197],[133],[],0⟩, ⟨7,[20,63,144,380,401,406,416,423],[],[423,416,406,401,380,144,63,20],2514080081901668347449744360562022810400⟩, ⟨0,[89,90,91,125,127,134,135,136,170,171,172,180,181,182,189,190,191],[126],[],0⟩, ⟨4,[225,233,277,394,471],[],[277,233,471,394,225],18005234433⟩, ⟨5,[56,122,129,165,231,260],[],[165,231,122,129,56,260],92445701444353⟩, ⟨4,[83,162,384,420,427],[],[384,420,83,162,427],18005234433⟩, ⟨1,[90,98,142,143,149],[60],[],0⟩, ⟨1,[108,109,148,149,154],[60],[],0⟩, ⟨6,[9,225,233,277,392,394,395],[4,20],[277,4,392,9,394,225,395,20,233],703071229782860871190116025508238144⟩, ⟨1,[54,81,82,114],[76],[],0⟩, ⟨2,[31,32,82],[46,76],[31,32,46,76,82],18005234433⟩, ⟨0,[20,21,25,26,29,30,41,42,47,50,51,69,70,74,75,78,79,345,346,347,352,353,354,360,361,362],[46],[],0⟩, ⟨0,[100],[22,76,46],[22,76,100,46],13441704496⟩, ⟨0,[15],[22,46],[15,22,46],528⟩, ⟨7,[4,9,225,233,277,392,394,395],[20],[277,4,392,9,394,225,395,20,233],703071229782860871190116025508238144⟩, ⟨1,[54,78,81,82,114],[76],[],0⟩, ⟨1,[320,324,530,540],[263],[],0⟩, ⟨3,[154,157,201,271],[263],[271,263,201,157,154],18005234433⟩, ⟨5,[154,210,270,320,542,549],[],[549,542,320,270,210,154],92445701444353⟩, ⟨0,[195,196,197,202,203,204,208,209,256,257,258,262,264,267,268,316,317,318,321,322,323,325,326],[263],[],0⟩, ⟨1,[189,251,252,259,319],[263],[],0⟩, ⟨1,[122,166,167,177,230],[184],[],0⟩, ⟨8,[126,143,154,227,235,252,264,279,405],[],[227,143,252,126,235,279,264,154,405],703071229782860871190116025508238144⟩, ⟨0,[120,121,129,130,137,138,175,176,185,192,193,239,247,254,375,376,377],[184],[],0⟩, ⟨1,[336,341,388,391,392],[9],[],0⟩, ⟨1,[434,470,474,475,503],[296],[],0⟩, ⟨4,[391,401,448,473,476],[],[476,473,448,401,391],18005234433⟩, ⟨3,[27,67,88,158],[24,37],[24,27,37,67,88,158],92445701444353⟩, ⟨7,[73,74,76,99,146,148,156,158],[],[158,76,156,74,73,148,146,99],2514080081901668347449744360562022810400⟩, ⟨0,[21,22,23,36,38,42,43,44,57,58,59,64,65,66,70,71,72],[37],[],0⟩, ⟨1,[85,86,93,122],[184],[],0⟩, ⟨1,[133,140,141,188,189],[263],[],0⟩, ⟨1,[442,448,472],[395],[],0⟩, ⟨4,[467,522,539,542,543],[512],[543,542,539,522,512,467],92445701444353⟩, ⟨0,[477,478,479,483,484,485,490,491,492,505,506,507,511,513,526,527,528],[512],[],0⟩, ⟨1,[4,10,14,336,337],[402],[],0⟩, ⟨1,[436,437,472,476,477],[402],[],0⟩, ⟨4,[400,414,461,482,487],[],[487,482,461,414,400],18005234433⟩, ⟨0,[340,341,342,346,347,348,353,354,355,395,396,397,401,403,408,409,410,440,441,442,446,447,448,453,454,455],[402],[],0⟩]

def co7 : List Row := [⟨1,[58,85,86,94,130],[99],[],0⟩, ⟨1,[173,183,245,246,253],[126],[],0⟩, ⟨6,[73,74,76,146,148,156,158],[99],[158,76,156,74,73,148,146,99],2514080081901668347449744360562022810400⟩, ⟨1,[96,97,141,147,148],[73],[],0⟩, ⟨2,[463,484,489],[416,402],[489,416,402,484,463],18005234433⟩, ⟨5,[400,414,463,472,482,487],[],[487,414,400,482,472,463],92445701444353⟩, ⟨1,[197,198,252,253,259],[126],[],0⟩, ⟨1,[370,380,415,424,425],[99],[],0⟩, ⟨4,[35,65,74,146,156],[99,22,25],[35,65,99,146,22,25,74,156],2514080081901668347449744360562022810400⟩, ⟨3,[71,74,146,156],[99],[99,74,156,146,71],18005234433⟩, ⟨6,[133,143,148,169,235,252,264],[126],[126,133,143,148,169,235,252,264],2514080081901668347449744360562022810400⟩, ⟨5,[225,231,275,387,388,466],[],[275,231,466,387,388,225],92445701444353⟩, ⟨4,[34,81,365,405,410],[],[365,81,410,405,34],18005234433⟩, ⟨2,[139,248,260],[184,144],[184,248,139,144,260],18005234433⟩, ⟨4,[143,148,188,252,264],[],[143,148,188,252,264],18005234433⟩, ⟨1,[208,261,262,267,320],[269],[],0⟩, ⟨1,[292,419,420,457,465],[350],[],0⟩, ⟨1,[144,145,151,192,199],[261],[],0⟩, ⟨1,[213,268,271,326],[261],[],0⟩, ⟨3,[257,309,517,540],[261],[540,261,257,517,309],18005234433⟩, ⟨5,[268,270,309,539,542,549],[],[549,270,268,542,539,309],92445701444353⟩, ⟨0,[193,194,195,200,201,202,206,207,208,254,255,256,260,262,265,266,267,315,316,320,321,324,325],[261],[],0⟩, ⟨2,[25,65,75],[22,35],[22,65,75,25,35],18005234433⟩, ⟨5,[25,65,74,99,146,156],[35,22],[35,65,99,146,22,25,74,156],2514080081901668347449744360562022810400⟩, ⟨1,[35,63,69,70,106],[58],[],0⟩, ⟨1,[42,63,69,70,99],[58],[],0⟩, ⟨1,[44,67,72,73,103],[58],[],0⟩, ⟨1,[92,99,130,137,138],[58],[],0⟩, ⟨1,[106,107,146,147,152],[58],[],0⟩, ⟨1,[43,71,76,77,113],[67],[],0⟩, ⟨1,[88,133,141,142,197],[126],[],0⟩, ⟨1,[74,105,106,110,361],[35],[],0⟩, ⟨1,[279,394,439,443,444],[350],[],0⟩, ⟨2,[27,33,77],[24,67,35],[24,67,77,27,33,35],92445701444353⟩, ⟨4,[259,263,311,524,545],[],[545,524,311,263,259],18005234433⟩, ⟨1,[14,17,29,337,342],[395],[],0⟩, ⟨1,[56,57,64,84],[139],[],0⟩, ⟨3,[225,233,394,471],[277],[277,233,471,394,225],18005234433⟩, ⟨1,[248,260],[184,139,144],[184,248,139,144,260],18005234433⟩, ⟨6,[225,233,244,250,394,475,520],[277],[225,233,244,250,277,394,475,520],2514080081901668347449744360562022810400⟩, ⟨0,[85,86,87,93,94,95,100,101,102,130,131,132,138,140,145,146,147,185,186,187,193,194,195,200,201,202],[139],[],0⟩, ⟨3,[80,81,110,163],[157],[163,157,110,81,80],18005234433⟩, ⟨5,[80,162,210,270,274,427],[],[274,270,210,162,427,80],92445701444353⟩, ⟨0,[106,107,108,111,112,113,115,116,151,152,153,156,158,160,161,206,207,208,211,212,213,215,216],[157],[],0⟩, ⟨1,[195,196,250,251,257],[124],[],0⟩, ⟨1,[20,25,46,353,354],[395],[],0⟩, ⟨7,[29,74,155,382,403,408,418,425],[],[425,418,408,403,382,155,74,29],2514080081901668347449744360562022810400⟩]

def co : List Row := co0 ++ (co1 ++ (co2 ++ (co3 ++ (co4 ++ (co5 ++ (co6 ++ (co7)))))))

set_option maxRecDepth 20000 in
lemma co0_ok : co0.all (rowOk) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co1_ok : co1.all (rowOk) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co2_ok : co2.all (rowOk) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co3_ok : co3.all (rowOk) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co4_ok : co4.all (rowOk) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co5_ok : co5.all (rowOk) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co6_ok : co6.all (rowOk) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co7_ok : co7.all (rowOk) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma st_ok : ∀ S ∈ st, rowOk ⟨1, S, [], [], 0⟩ = true := by
  intro S h
  simp only [st, List.mem_append] at h
  rcases h with h | h | h | h
  · exact List.all_eq_true.mp st0_ok S h
  · exact List.all_eq_true.mp st1_ok S h
  · exact List.all_eq_true.mp st2_ok S h
  · exact List.all_eq_true.mp st3_ok S h

set_option maxRecDepth 20000 in
lemma co_ok : ∀ r ∈ co, rowOk r = true := by
  intro r h
  simp only [co, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact List.all_eq_true.mp co0_ok r h
  · exact List.all_eq_true.mp co1_ok r h
  · exact List.all_eq_true.mp co2_ok r h
  · exact List.all_eq_true.mp co3_ok r h
  · exact List.all_eq_true.mp co4_ok r h
  · exact List.all_eq_true.mp co5_ok r h
  · exact List.all_eq_true.mp co6_ok r h
  · exact List.all_eq_true.mp co7_ok r h

def orb0 : List ℕ := [0,2,6,13,24,40,62,91,128,165,174,219,220,229,274,275,284,329,330,375,384,421,458,487,509,525,536,543,547,549]

set_option maxRecDepth 20000 in
lemma g0 : leafOk st [75,9,25,463,394,277,395,350,0] [] co 14 15 0x1138551f0e53c09dc095daec11aacf3bef99e3f899f893d0a7b6ec4c22572badadb13b668949f85d8668880ee052c4518eeec735269e3350f1b240a2d37f6804c77e7af4d09a5fa82d15fed9c23f013b73a585a6191da1a8e920a8ec9b683aad1d6ca9a9fe2e1ca1f23f33b22578403721f2517e0b7720bd51d38d61256c6781f86aa94ac0ba093a0ceb878d69d9eebf6f2ecb3e176e39159409ca88e6ae65a15105ef6ad334bae1dec113bd41a5e9c949e77b6724aee8cac7139bfd1750793c9b3b6f5f7f774ea4f9f7bf61421d11cac09b40502fd296d87bfdad2530c2896a0f68c634d40fd3f76657463114933040d8d60859897374787dcbd79678cf2e77a76481dee709bb11e9f0174ee5 0xe0000e0000200002000060000100005000093400e0000e0000e0600e0000e0000e0000e02004 1 = true ∧
    leafOk st [22,9,25,463,394,277,395,350,0] [75] co 36 37 0xbed36bb5f70297a3c51ab609e59521a760cfc9ba0c23762a69f1a9a8f9f04e78c4aa33174b68bd57073c7c0e23d8cf4589db1496af38eb1b69af08db67812689b5d190ad4e41ea82931a2562691ab65151591328e4bb77b281436a05c9569fb469c6960efd3dd621137e9c65f61af7393deb4d6d73ba16fef154c8495f3dfae91cc43c4b9d034db327a5c45b8fa54b232b2b41ee03bd9742d8004bf55b054c971058055c0dd8328602f1a387ebdf7b770105eae9a3326fd1c80b15a5c9500639e4cb88e63a753cadc0b7f070c56e4b9fe4816bb415d0a580540917e0fcb59389f95a6dc771e6dbe9ec27d2eac0238bb85ce29f224e0683650ffc3b8b27a0e9735aa0dd67e4398b375f7a5667ff12267b1cf5c212946347a7c8e7ae4604778cf1f4f068b7847d9a3e0858db45a9597b30abe1d0e78aab78afca17d4807d1e8ef7700b6b9e3d51c3edf92d1002f84b7d693b96cfeb8932dab8d051b5769ad92616d956a243a19b 0x24000144a02401020000041200420004030240002400024000070100303024000240002400024 4 = true ∧
    leafOk st [9,25,463,394,277,395,350,0] [22,75] co 72 73 0x96f9e8a2e7f9201a662d6dccbe4c1b9f0bc69d0bccfbd8576d552f7ac43719db246dcb24612a4824794da25fabd30660fee8f67bc4a50a6c6b503c2b208f610bfcbd429f498898edf055c5592b63f5ed79bb6803b7c1bd6137eeb8f0b9c339d50665558475208dfc11ceb5798a3992d51e563037b26ef4e7437958b5355c797f68910b6673e4a6d75c15b711dba1391f93bbffcb9cd25ca1152c105310c651da2e50d20ff1038b9af8fee17193751a71df25458fd5943ff9a1d686adf22554f4b298a87b82ab3e11ad2e9858e1117670ecc831d50398df24d9471c12c1ef6f3d8b8aa9669ea2d9c2a6abf29a9df1a7b2e37a7ff5cff3ed735f4a812cce308d27ebbd068a4a3c39b64b9e512682d2e6bd97169930f4274989eda0ec85120a9c6b3d93ee8960589e7b98689dcd184e299156912a57dfd52a36d84f961343183e608d0d4edcb45c5a3eaaff83a93f4d51b7dd9606bd24e29005db7855bc57f9d5f71de09dd0b23cd86cc2b4d9fb3c48b45014b7ff2ae19b3cb22867d1eda065c7b039e4603901c2e797bcd3ba6f081d568faf1a9ecc54c4d2ff151be0692a68b4c709d852c9e3c43ef170f 0x859048030203604800048000480201b03048000480004800048 4 = true ∧
    leafOk st [25,463,394,277,395,350,0] [9] co 20 21 0x6b584220e6078f69b5b3bfb71d9f5ac89c91b752d4020e216d3b8e2f39704d51202753b9e7147ad70e211de37a7e8978092790c47b825ff5c4419dc1a7bf1c76ca01a2e06306686c946749de96b37dd2fe1cdd1fabf1707079a5af88472fae369a2198d2be6736d71fd8d22a85da4e6b9beae62b9f229a962a836b807783455787c9154d976ca3573b55f9ad671b92d448aefe2f752f5783135ecd24a6f739afcc68f639b5cc2a64dd8ee9d6c62eb5bb3f2a4126f082634e410c964b04ffe0c133aab878c4ad3c6e03366ca97f7a8b27e6d345b44b672446aa453453a32cec7bda87d7e07b6b56708e856c9667dc0cf9f5285442e5c806a80e0ede4a088cb749318acb8c087cdd8e0367f6b88a41564a3b9d7f5737e121d7b01ea342e993bb65c03fd28416e13c9c13f56cd7a568 0x140001400014000020000200004000070000401014000140001400014 4 = true ∧
    leafOk st [29,463,394,277,395,350,0] [25] co 18 19 0xea8c4657eb3f0565f33b62d35ea42be859cb8e87bc1d2c90e9d089f012680e6f17f4bedf5d2327d24c9de468164260628b5c381f600141d09fbe6db318ac4721d38fb4f957f1d55ea4e6c92887f3233101b5a64e639520929c9b57ef40ef0883f55d20817391cab68be8971dbb5e614505a64ad3d50d23c2b7104ff3d2df9dc7a45880c6226a97e90ecb9a7aaaf5a014cec6f42a8d844bc7012883f71c7cf9e2f8c96254fb9d24d7f8d7f87fb302e60fa96c8396f8f109ea5585983e6f7e6f4d134ee6711f74455e17a08e1062b4f6af308980a976e7e70bfe80e8043ad25784fd3421c8a711c137d057e89c9ac63dd9d1451d20ee207cfe1bb789a3de6937456d6ec15916d90a43f3fb1ee074fbbd03c60eba5ab107ccc5514930be3cf8e70e149f151 0x120001200012000020000410012000120200103012000120001200012 4 = true ∧
    leafOk st [463,394,277,395,350,0] [29,25] co 60 61 0x5c47a4e44872dedafcd5ac2cabe487001c740e5ffe56987ec682b4c2286226da8633a0d5ec469002ec152ee06e29dfde8cc60f2871f83de028109585292d862e4ffd82631f9384baf61c1f330f5cf53ca7477495f9fa6d335f1f37472ef39d22e6c2a66601aa646552face23a6dfe1c9174e8cd1ac2ae7c4c578da7b4576c60acb499ed48f227a85bbd0992e32b82c7ac5e3642a371535e1f524097fccde725d519ebef373f150fcf83458c020bf8807b9e01e5e469073e714bd28b9f5c6cb6e9f9096d08fd31b27549a106bf565c5b515b03ac6302c1a45ff3bcb1bb11c0a65e27878be6b22b5658e12ad02438cb638cb48386c1bb6d4b20d394ba1eb5c3553b75cd05bd1ff99fd7dbbbd43ef3ead3414d71b2eee7da1b7222404cd1594b169e27845bef0bcc7b9c3f91c1e1215bb39bee6cd9cc3f5f11f5d5e7ddb6dc9e6efb66b9551f2d0a4161d3b31b8108a016d0f45c18f22ff49c05ed2ee769b006df8ba20ad05fdbd4e21b1fce67c7d4b8c8c7cd8338d478d7cf172300c45870ab2ff0a74568b6e2567b3781fcc36c8cca3bf2a3ff4f05d22ba1 0x2000060e03c0003c030020203c0003c0003c0003c02001 1 = true ∧
    leafOk st [22,9,25,74,394,277,395,350,0] [463] co 32 33 0x4145eb513d6277ed9c4e6eacf96859dbf22d628bc520e881f7c733086aadeb846ef804567fe6321ba2d7bd1b164f35373a5f0ebf021f5156d4027338b7bf15399b062bceebf2cb51b5e20aa49c4c32c8e28144017ca82f3cd8f11f44652feb536d41936224602c86f9276f304b880e396259bd97d3e016874c040536b3e0c44bc8cf6cc3964a3906477237dff8789c0dbad02324e21030ae63f17df96302d706258e5ceb7b248b4292bc1cc1acc2f93392bd48822b1a9950641586ef4c734e73e2f4709211be936ad3b28eff86889716895b1eeda5c527e05296255921fe56dbb1efe837ce66fee3e2c7b9a4d7662260f8f8c34bcc4a9801e7c47210943c0d6dbb4eb969250810ced9a983925afbc0f09e3d843579e91c86200a7bfd8445e135be98b162be5cbae8fcd41f47fc9f2f199e6241c6f4df9de7bab4fd77c9000e0cb99438a8d032b568f5927f98bafd027a9659c93151c634be9ba0cd 0x300006200201a006300200101d0f02021003060200102006020000200002000020 4 = true ∧
    leafOk st [9,25,74,394,277,395,350,0] [22,463] co 6 7 0x9d1abc33504afc6d339ee04373d6ed1f8282531be3432b683574fd600dc8366360ef8a660aab8c788884dce05874b46ea6efe2db0412db176984d7db825c7625ce0fa3334a0b7f93043b5364fa1ce8abdaa01be5653714b27ab9049a8fc4f1faf471369ddaacabc19ec559095f0b2c4f21944063a5862ea8770fed8971484ffa5355ea432cba7d916f17aef05f0ffc4ea4b63bfbf397c0a000bd7474e00fab550f15f3e9e7c5c6eb078cf60a85b508bc4e0f4dcba9a54f88f53e7cf5d0900a8374 0x2310061100603001240060100606006000060000600006 4 = true ∧
    leafOk st [25,74,394,277,395,350,0] [9,463] co 9 10 0x441d1748aa6b89a31195351f31e631f61afd37b2db0288e2a311bd46343170cf0a03a358ce1527a1f3dbfc9c880311b5b5004c52475bf9c33950ece265031fadc4b0958eef16878deef9edc0f146794a5b7d132e7e7054f2481995f7986bdcbbb54d63d836aae5ddd9de8ef040b345dfef9139d7674a0b5350c788a99978eec28614d5a91c013c10ecbe340b67d767e9ee53668fdb801b0b250709661b29ea65798cd91b52a32478189da6363d994c4342d1966245e0a35687fd3dd98dc265c003602a7a5d4cb372af54e441f1e83bda2fb1707c10da8463279fa5c99e8f9836bb860d000 0x200001420092800901009040020100900009000090000902002 1 = true ∧
    leafOk st [74,394,277,395,350,0] [25,463] co 240 241 0x31c669c119d23f18df07a60b808e20aec73747fc37fa093d88605808da80c9c76f2f136104e5d16c7873d0b29d488bee20c31a9a9c02938b3eb67d5ffb1c05c89d94f92186d74474f75f2931f20b0bd640548d3e6e5fbeee7f045a76ec8f591c6d6c08e870cb7885bc10e269305eb591e511a8ab314483ad3e8a1044192a79c05f13c7fa8f146fd8c0e39f85627169c37dde95587d7a2d54701fbab9b82b0b5ba8128065c458f6bc0c2472077ce3ea3d7577c94ff8c8463cd999373f0caeb38d6787d97b130ad6c1d694cde1ef955d722ec0c5e478928305683292566ed1244ee622a4bf21b7b2284bfde31ab21814cb7a631be3be2c5ab10a66fd6687605e3d65998e8672ae11e510f0e179aaf2712e39b4de175bf8cc3dc966e90b9163147eb311a6ad7ed8c9293dca357c720b267a93b1342a8234f3c2301543cc1b7f31dabb41a46706aa1cded8f992075cc466886ee7012be27ed2815594d589c78689f21dafe5a9c220f2e1c8677fdca7272a5a3241e8cd1c56a78a93a3a70046913e4e4d06747e6a89ff4b6fe47c53c7923e608ed561cca4eeb1d04ee980a9331a38200371189d09aeab0375dea0f6957fb3740ffccce35ee2b5aefa5ee96d0b62aaf9a18e2623ffc15cb495c1490f505927e1c08fdf94ef1e2dcd1a67dc17e6e7d6b126492923f4dc088ecc4de8df912c052019437cafd6ab7356f97906ffe3a3a346fd0377ba7e96cbd8f23b743e423b4cdcfdb7da57cbf41cb6ca5ded8bbcc2a1b4 0xf00000c0002400001000671d00402005050f0060f0000f0000f0000f002024 1 = true ∧
    leafOk st [233,394,277,395,350,0] [74,463] co 20 21 0x2fabe074d492f031639248c33a93c20fd4ac5106bcbf46198d10f113c0075092786f96c7f67b6979a0a0ebc5c592c40288ba65f82cd630d8024c73b77384134885afbd2c763c56b78b5b60c6f503ce572d065ee854500238daecf5bfd1ad63f5bdd6bc5ef16084f3688e949f8a544a9a6e3da2fb0b4c47f863eeea6fbf616371bc92c41321c0831bfb90b99cc0f82730ea03a5ea29066ca20ddd0689742965edb0e1fe5d9057df662dee38ead2d01b08bb0783d0c15d6136aedde6d0dbf60518b2aa2a0d31490553f899d261edc2847a3bf02f56417b730ee1e2e9ddc8493e6e1ea69f1e3984d258ee1db55fe5b9679e84f72019fb7f492652f13a1156e441b3309d173a202a42a810c1a541062147213c22d3fd4ba3e157e2322e9808d8ba6693328259d7fdbc3b4707dba429c4 0x14000040000c00004000045b01406014000140001400014 4 = true ∧
    leafOk st [394,277,395,350,0] [233,74,463] co 200 201 0x1b7969707f54f049111cfd7fa78f6c7d6a508aee654bbe1f36ea4a4e7ef16fc829f8a0478ba756101e21c0e719d2cfa6633b6609585cae144143085c4edaf4c68ea7dece3f994c138286052821e3bb22eb8477da4b3a5d08a7b6443e8da48c96b0f8c48c496f7328a5e96642911a7d6556da5eed74093a3774e8e6cc7d7158a43b0157b83c180186d23a03c43eb606dd2e51279b73132426df9b3e4ba93773f58221ec763a27b8d738cb570d0c932243816565cf12b7002eab3332ae551527eeaefe46c707e09d6251e5f2e57e22f94299fb99f0ae3dab8a384304e077a0e3cf26e8261ce85fd9fcccb093f6eca1a990d64c28410c65cceeed1a7a2ad21d12b61d5649f7d4bae0fa7b5ba9b9b4345dd1f4067ef0160b55c89852337f8a630441255d82e24dc21db2c45277fc1f68467d3d1339f72ab4b7148fecdd9bef1611e3040fedb17c2a519fccf66c0e7a7af10795ec567a047f54312d8bbd0eab91312420dfa2518bb1cce2717f0123022063b33b6815280ba9702b5a54c07dda25a43d8d1482aceb47107001afeba51023305f35e346b32e39c0693fdffe35fb0bced8fddb4747b239e80c026c84010ca2cf797732c32ff731e176d138156ab8a845110d122a1655d806b4241edaea19ac6eb8aec82466aebee68a21fd75e2975e1be1aa7b9c981f79e1023e0b4f5175db3e6cfffdf058e24118f71e01aa5141ecf6f093c5a6a5d66a9d6874b22606bcec 0xa4a014280c8060c8000c8000c8000c80202c 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g1 : leafOk st [67,277,395,350,0] [394] co 20 21 0x35304d47997a6aba3f2e247310b5311fa5609ed393ef63459c92966c619dea1ed48d29fb4f2a5b01f2cb96fd72c01fb0711a384aa06d4a6f3a874ec9f0435fe3ee0741903599df662ed2e3ba5b2f9dacec1dc6fc3613c01f261df06e81ee85c25f5a883437371726bdb1f7adeb4bc516fb5b84a0fe157e4d31d19e83f00058f532c2700ab0ffe860b78e61a6df51560c0de3e29ca9f91c1bedb412a8b1abd0b66c8205d6d039c77db73c6643a36977beddd087a4fc0380516fd93fa41324f331eaea1af7528e47164ad472995da709eced8030bb3f21f9eaeb9ad1416cd995acce4adc8733b2726a9dee77cf421c9a6935003a89132fa4f46c72bc8f4b0e06745d9d5b121491c0dd948c760b811445bb598d2d03f17f07d3d5614874adbec80ba05690f543e0941eae6418b70f9b 0x140001400014000140001400004000010000200002 0 = true ∧
    leafOk st [144,35,60,277,395,350,0] [67,394] co 27 28 0x8821365f0822e7482e60aea72e417a0daeb4a8ea5362965646f2c5ab311adef965bc1e9dc1c0ff5a8264790578b55911bb77471d00fdede169b944515bc77abff68f4b43410b37b030dc83a4204164c20086a26448c1bc3921212f566afabf645582529fe0af04dd7398d0ffe766ecfd9a3e377bb445e6892c05af5a49a9ef6deaf5c2afa52042929f912d9c28771f8a3d7b3a8d1782c23f3cde76fd608dee212a8febaef9ecdbd0fc88cef9e7b5a80364682f49b4f58385b6474385d75602bfaaea51d87ab2987ddbdf5a180a6a0d0d8e144003a4446385d441a376ab4fa4eb5a2a2fd6ffa22ab0976d396f2332831ed30e59300b7e968fce8bbefe8085554aa13f7b4dcc545c0a68ee10f16e90cba2ce89bc56f5efbb55efea6d1ed35cd0a67bd0ffa2f1cfcd8f4b63d213fc6d121a4c9b429235be58606398923e74f2c8a803bd9d8af84f0517c0000 0x1b00001000013e01b00001010041f01b4a01b0001b0001b0001b02004 1 = true ∧
    leafOk st [235,76,35,60,277,395,350,0] [144,67,394] co 9 10 0x78214ef9bdd6d033fad6f605a794d798c32c108c10421c0a71632c5d7524b835326356557420ddd00b2f1bdf9cc4c2633b6f508489bddd08d5dfa0ca725a43fc184f83a7f9e5696f0c5834aeed8a90bdd4573fa8b455295c382ffe7990b28ce8437b0af1c091d82dbc9003b83717899dea862a14d8f6eca8abbc13a08d09268d53453e23bfff454cbd3fae70f2435a7a33f608c0499a673688c7cf391660efc979695a0e2108194c95a40052cfeaf114c3a8931e7c7caa1bf10585bd07ab7e3de6d40c4006fb178a7e71a3cfaf89f1a253eb5cd7a199491273d4ea3b4cf336520208dd200 0x9550090400112009000013f0090400468009000090000900009 4 = true ∧
    leafOk st [46,22,76,35,60,277,395,350,0] [235,144,67,394] co 38 39 0x2d0ae0d0751948e48b90f9a6cecfd4f256233f95fb071c4c78f539010102d1cf06593889b31846715e9cf6a36633ce7398ea788d335f39945feee33ae372d4f1a6b13f1c2fd1eec3516e75f0d72dce1317d77256b90e7373acecd3d8797abdf05c4aa23528fe145f5bf60a87747bb095c363aebd675938857adba32f3407f8373383301325ccdc9f7176839926c0bf760d8a3c65947ec34e4cf521a6caba4662ef613f0275d820fc8c27be6a01468bac89011b353a43b7f779af07a6116ac53f97a117ed449beba6dcd667fb27cf7ffb02294adb41bc4b2f8d17f76c2be333d3ebad3f10edd61e27384f1c925ee5b1691bc68cc56d340ce102972d277d84c98a0af852b284e97bae0dd48caf763229d1ed91feb7399f98eb578809ee90e1effa6f041ac38ade21b49b6c7e1648025fc059fbd22ea730e69ee73574c466630cda39efbba59202827a8d6c80126d77dafc9ad7672b60cb80562578040dd32e8bf1ee5a9edd0b97f6045bc348d 0x26000260002600011000020201309003540266d0261e026210263d0032f026000260002600026 4 = true ∧
    leafOk st [133,22,76,35,60,277,395,350,0] [46,235,144,67,394] co 6 7 0xe277c4e50f35965c486d506b1e3ad33a9729abe3f3d6aa36917392d1935fab1cc5c931e27a02b7c05eca9fbf7312862b464d42c701fc897f3ca82095010510d4d47615afa5b0d1ceb262820d4265b226622b8c43407f995047beba092d70d7f0c94b9b79e96a74f58ca4d324dda0dbdf2cb542b721fc74ae2f9c465c68d5c409109a2909403e2360382cd959859eae384e28a46600db5b0bc2107a1af32f635220326c354e9964bce9e7e5feaed899b4493a39f75b92eafb399bcbb210eeb15870 0x60000100004000020f002450066d0061e00621006550011700600006000060000601004 2 = true ∧
    leafOk st [22,76,35,60,277,395,350,0] [133,46,235,144,67,394] co 17 18 0x1b29e9b6a066c6bfdd9f8c5c9b3fd1efa835c0c2f9eb52e42ce4d7e16f02401226fed85ac4f54b8f009cdde96e6fc648f0c55a8b402aa5fe4097fb870ff9b2664fe0cdaa229bb741f7201a9fef03a66223eb59eefcdeeff0961f03b87c3953fcebce771970be2787298c8ff6e7b6eca3bd0e07875615311cc63e5875bf5deffe5174c05ec4aee27b71420092d415885be6f95b5f20bdd53b63dd048d79f066de6d0406a8a4ce64e6d8f66ca7a9ee97460287a8c7a69b14fb26d8f06cbc9b26a597355e0734bd819b3bb2f780e8100eacdf4c0dd6916fb52b01e51cce70445a70c4a90677a5712ad248080ce00a827af5695d3389f892b36aba535fa911e4c6fce18c0a3a3ce59c98cd5b69647b4e0fb9e35b183be265372834405ee1a93a00 0x100002000020000500001500116d0111e011210115e003010010c01100011000110001101005 2 = true ∧
    leafOk st [124,263,76,35,60,277,395,350,0] [22,235,144,67,394] co 6 7 0x265196e4b95dd4e0dffb5c28bbc08f9ec8ac2b95a810d3d374a9cd1ea0da8b1ad26cb924eb0511d24071bee1724e7c10296f3f8f64a8cb7938ae51052b3d4f893521b163dc640dfd5971bbfb14374f9e96eb02428a705b6b723f36ef57026b3d1545f6434b63fb9143146d38b5eee23e53408f84340c116b04c6f5a7255b5ffd12db204177df3aeec7c770cc8c85ceef700d8e148e015e5212386e430bed9239f07d320aff07f8a795ab4c88b162a2fd6496cbd72dd2183be8e10347c5cd54e675 0x60000100002000020000121002450066d006400065900613006000060000600006 4 = true ∧
    leafOk st [512,263,76,35,60,277,395,350,0] [124,22,235,144,67,394] co 8 9 0x75c2e574245aa26f384422262586c40aa608f602027e65e9b9caae5a568cea3ccde0054a46a0a5b931008310c5e7dc5069fc7519729df46cd1fbece80b0cfef36ee6603e690c2f1e22901d96924f53b9ab7bc794e571f50687ae39a83c359a24b3b280e0b360c4842ebf9921c0ca26678f2ef604621c023346eb909a4cd150df98ebfe34633f2274043aef8cb48ef977d1702dbbe2f2dcbbfd292a5317c4b9cf7914728f29c3b60a045f62c9976861cf16502a687a01f64418d6bf1162ea214d2faee53ceb9b7878aa9e3d0d25d365f07f0ad1ad4a136a1d4991 0x80000200004000050a00300008020041000111006450086d00840008040026800800008000080000802002 1 = true ∧
    leafOk st [263,76,35,60,277,395,350,0] [512,124,22,235,144,67,394] co 8 9 0x9c5f55cbb56e1b6a748a577bf1d6c6778f6e6ba556a27428dcf866b055de57a755c7546603c4c4547a9916d5d6c4cb963da59fa88523a86fdf2b92686875a2b9f0a95d99a3adfcc5af0b541f2f1dd729e4d871eb3fc397c56726d6f26b4dca5b1ec21424faa52f24355f12b11d3c135511f84d7e8ba7c9ed5ec2793b721a7974bc2e29faee5c3c41f68dde5163d5776366dd0d9e136c7e51fe91613e13f092346c28751a88343bcb857661ab72db1bcbedb0dc34ddd233d6a3ee99a59112b46cb45b54d5cbfc2d284db477eafb5f1cb1468deecfb504e0067a4b 0x10000802007000010800306004570086d008400086d008000080000800008 4 = true ∧
    leafOk st [76,35,60,277,395,350,0] [263,22,235,144,67,394] co 16 17 0x5b6e63c2a8e6bc930a777615a4267198642854d687cce8c95a7b3d261d95ea6e339cdd70ec7849869bd2c5bf4e42bc81a311fec7f0de1e33e9a51356ff4b5cd084b10119b32e3142a613d284fbdc4417b33adf1a23730a4e6562a282151f7fd5270bd163c8471f4e1db70cdeba9f294c82819bbf9ca359ca519d8614148cbcb4d543d6d1d7257a7d484b939e2dbdec3e16ae5f44a42e336eac32226eb0a67c63ef22a0b1327b6a4ba5bcde8d6cc635d74d74eb055818ee402dcdf4ef5b912dee33c0adf10b596e098ac33b0c7e746007ae3d6795ac6aef389a2ef0c264bf4b195db5ae6fa81d95ae3eb4211cec8ebae6fa2ce87b681bd7c687c3e6473333e3175944f9559729c0326f5e1ca3f5d6951ab04fdab4adb12e84a1 0x6360050e0106d010400100400268010000100001000010 4 = true ∧
    leafOk st [35,60,277,395,350,0] [76,144,67,394] co 22 23 0x5271f87af4e30a4128805cc1b622fca52347ac4b0026eaa4b6c018c2a7e21cd2e0fe766ce7896788ceeaf8a3cd7c810045c46800c8ebc68174f41b813b499208dd5b684e72f4c42640ac30ff9333f87f9e82cec7f86dfb090c2ce31c9d225c6db51c0c7bea81804fb7f6b9bef83efb440af98c45b5e0f1c1779bf59fd4cf7e2c68978b5e197d0613e0abe72245115c6c40310fe9021c3890d6add83846184eed8d7a83d74d2df1fd74592eb5557b7329fd3ff549153ac89167cbcef37e93e37a5b42b524108c5e67408285a06c66bae393d55b7b52c15c7ef2643d47c46db30af7788ee99de33592676c9306dd40aa0ab83a5426b68e7efd60f1e5f005f50b28402838960e2e3e1a1c7057bf6d76dabf760a957e33294c6aa901e35158a461734d31dd6860a90f3a3aeff5d5224a6a04b2ca0432a7e 0x2000043301640016050063600230016000160001600016 4 = true ∧
    leafOk st [60,277,395,350,0] [35,67,394] co 90 91 0x1ee482947acbe7f0289816fef24e648881789f96bb48edc84588d513abf9ccd8f1812e0d82764b0f35f962e7f2e360f3335536031f643457a84c1a6c17fe39919133cf726cff720e0845fc98babbde5ec4bdc3c7a563f453541f98fd3b0c3512bef081b4b3aa8277e439499bef403017eefecbdf75994f405acbdc0b62ac0b32baef99282ab1c58679a13bfa63214ce28bd7f777e10675fb0518ead2f321d9e5e92404f31538069dc943d17783c576d8f34f1b34551f2197b4c8c9a8d73449f6d491e9bc0b75c7450d189f36c4a22eef673e1d69a93744cf2ef49f4c805c5510824bb3c33961a54fa5c82747857e35c56dd3160334ff607e9e81c81be6ea9687d72803387759869ff6c89e31cf2019c99c7bb344d2ab74172ad02280827a10d4b7fc440339b6b38d59871fcd5af015f4794aee64a74dfa6adef7a57eef960198b32ecb4ee2b09ca8a055abcc231a2d9fc46e2c2e009c6d0a52700c9b80da32f2301560f3f5a482890c7be029d396c64cc432af1777c4502d893e729b31317363668b24224e0366ca32f706fda2427e90851e12e481faa037e16add9329a1ba8b965e6a25b2d41daccc2a5d39a58e887ad873555f23c4b45ec9b4f82363e025f 0x5a000040000100010000010000200005580030e05a0005a0005a0005a02002 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g2 : leafOk st [277,395,350,0] [60,67,394] co 30 31 0x83176604311c1bcce10c4074f4b9afd24abb0d78dfe563453ea8d2712ee2f0d4fe4e4fe68a6c5fe38b6f0732ff09b128197f49cace6fb4a39ca25835de2174c5936ca54f3ba08ea7bdca8f002e792c24fa7a6705bdd552bfe5cc9def07e780efcd22d1f36ef942268069b1f4dcf5461e497f7194afc1869b28dc9c9db267e1e5d3b38453640182df9e5c98b0784d4f18753cbbf135c97e699eaab19ae76928b496b759ef755db123e7a47ffc3b1557e6e3115233a76f00185a7ff38f995ddb25a87886905e65385e586f022eab0c779684a87e4923844b28765494f728d9ef90e4571b4593dbf28cef0e62ebd8cf5c3ed78b9bb79a157f0619194534eabe959b14bf070abb3a8a494fc9398e0b1612c5b1957dd085f35bc6ba0913d226853d00a724e5f307a3be47fd024726e8d6a30f8f47967667c7dc4a406553c9df0bfb2e8a82b3569986ced5531c360ef036f242ffc814937 0x4000030e01e0001e0001e0001e0000600002 2 = true ∧
    leafOk st [370,395,350,0] [277] co 16 17 0x7cdc400e5995af9820adbdff801e8f081f93cad56401cb2e2eee63ca7dd1f6d6aac26c813807e0e6d29860ba8657fae921fb329b121f39a456f5735975b83e648de4325572e387e9670ccb1cc1713cee9b3daa554c42702226af6a7fa272e2ad725f80e706a088e46bcd3976816cfd18d24b9ecaef24185f0a99c923930482073b2bf39ff16e6668c48020b05ba18c4857f3e897465a3799faf498f40d8622fac56f205de6670c2e9214300b4452b6b51b0464794858b8351b7d592ebfbc5c3cd1a8b400881ad13a3522e434f0c9c15657a530f358186352960498353d455846f242abad337e3d1a2dfb7f792c075572a9d75597b2bf221f4eb68dce42bce2644d8626ba58d89efc7395813f58e67d8aebe3f0d0d394dcb0e 0x10000010000300004000060a0100001000010 4 = true ∧
    leafOk st [74,395,350,0] [370,277] co 360 361 0x59015931087a59cc6d2f0568d6995293ccf0c85effb41fb7b3acd5ce285b502cbed86ed280589ddbe3156dde305d8f6af27466f10144c6736f41ac421bc5082d54679a40c6be4ab7b7e72ecfcf804d17375ab3ccecb69fd487c9c293cd0cb27365c37f33b157e5fd43e71c99ab634345d4f5853bb0ce7a8ac611e0e8cff944f6dcabd5d75229be69cf730f420e887a18defc68699e5e529b808676421a6c53fed56295f275c683961a6b20328888e108884e59ad54cf8c72d79bb0d388ebd47dd476863143665768b31d234063f2bf46211db26a87bde7bfc003bbc006db829beab696990eb090f96a9a30f547aa828ad29564da618b59ac2edc51dd0d04f0ac52c37d17b5f2d5623d49702c8e2b9b547877205fe5c71bab03582b4a524660265b2650150e6988f40dcf0871d4f59cf4e5d43cd662b83339e008bdb326c345f976b39420d0c0fc078e929244129f205c10508dee10928bb9c2c7229f6465a5b21a70c5bbe1cec0ce74f5d66a01cc15cfcb9ab7b502155743444bb65f94f7e12d73154cfda528f53c07df42267131fba855543a893bd92793187911ce489d99299a2102df37f7bce883ba4ad06822d2563f27cf51533a9daaeca29706e631871593f63a2d439cc92b4966379a05dea3213a56e9da8d46784ad06ed2b40ddeb79ae5175245802f3e6d89436ee9bf579d0fbf93f8b3a5d8749c83a4f33ee4aef92150a95fa9f6c18a8ccf7538d887e7dc744b92608a8917d5a4ea436cd7f3176e293686aeb8d21383de64c73c1d709c2da96f4c1a85a5e0c105565e1f811e9aae19306c45c2e56d591f 0x90002fb21682b009061680016800168 4 = true ∧
    leafOk st [201,395,350,0] [74,370,277] co 8 9 0x55e9be60b7419c08a2dd1a4bebaee77692fac2edc2c5789c492fa45806c327b7355c4b0e9fbe84acedc0b0f45edf1a4c3eed1246d33bfac192ee8e7e91f8fc04e2f360b5be7e7bfb1e878ce4ba73a373a30e5f15caf14e1885bc2af4ce8a9912d40ced9bbabdea856ace8e58dffbf25f168b5d93486baa3700466300ca103ec8ebf2b8dedeec77018b6074f521d90f9cad3539354e9b3a97497cb85ca3b7b1b956965f345ade4b02174e6a6c46ebb7e891b1ba3b89513e1cd433aabd72610d06ea7ed440fe3e849c89f078f7a72c0a1c5db70c96d386c5b1602 0x8000020000400004000040000128000ff0080000800008 4 = true ∧
    leafOk st [25,167,395,350,0] [201,74,370,277] co 50 51 0x2213cfa1a2f926fd48e6c0b215b2cbc6f572cdb49a45cbc6bdbc522e30b934f03007cff4d5ca547db49999b3940aa6e2211999367753c7f22420aea0e0abf6595825711af21f39f42772d7b8bea4c3be32143e15e09c6c7736c811674144513dfebc4a638a238c9a65ce2eb6ade9801fb626bc40d9119e0f1bac7c52cd3c5ee2ad1d338c1b539188c5a3b54b59249b428dc0b785ed014442625b612ee5d35af9cb6c24c4dbf5037fdc43aa67f7433b30c5a4957319e34d5d2f909928824a3292bcfab0afb2499b7ec8c8fad71a6251183572becc8da99f1048d8d41bdfd77c05b5821ac0c15f45c964fe3cde4b2f31e5bf10ade09505d36064a7b4bebb6bf61877fb7a395091c3e0b2e37e09f80d23113250dbe4361282d6d8f9d220171686123a93f504f89c225a607b9157f39d09298ca6339b7db7e713a2a0f487339fe4e99f4881edaac89661bdd7cb7a2bf6382f3962783962f0c281db2741fd5576b54ec039ef6fcc75a999ec9bfb4f0709e60980b8e070a2ef6b39764cee1502196e131c7ddd1883d 0x320000c000080000a0000b7d006dc0320600c020320003200032 4 = true ∧
    leafOk st [157,58,261,167,395,350,0] [25,201,74,370,277] co 5 6 0xd553a8fc1fcbe908022ac9222a318058f710b6a2fd79a6071f776df45e57928480fb87771b4146a5fc497ea21a909fd069e2cdaa12de10553187e01473eb76a7bec0861881ad3c0716a485b912e6ab3901b6bf9343974819b62396107aed395e95c8a91443b33b80cd55d3d78f2619ed285142450eef6b88977e1a08f6fbc3abcef2796de37c346a0bead657bb9fb897cc642a1a3101ff7f1865ca20e8eb40789d8089b9f83ecd567bc3fe293e47c069000 0x50000100002130054900501002b5005b00050000500005 4 = true ∧
    leafOk st [58,261,167,395,350,0] [157,25,201,74,370,277] co 30 31 0x3e80c090c0180504395c9f2385bed32f7c55091b254c590b8c9e18ebfc3800a0061c08444fb384f8714bc653c8be667a26e407314abdeb60df3e7df4cb7a29a3ebcace2730bd6fb8697385ef818bdeba91bc62d93eaa3804637f108b3f5fa3df9b7580c9d599015a2a050b82fffa6ab85e18785f99c7f0d062745834d154b3cf18abb24833f7f6f904181354dd529aebdcdedb5f51d9a6b1422e21979206018fe2738b85a96bda8f9e5ad1c2149a2c605a9038875e00ae34bfea21b185917b20cc550b78404358625659d7a6de3e73e6699f62e2d31593e5d25d7dbabe94edb6387258667cc40cc4a9b9a6f60e39136cbdbbbe73b4e78c381597f9b5ca7fbcaab7ac0ae87ab0f8f3cb60f68e02a04142c98fc47ddaf1c9bba8b06869d508fd3c2201e584488513bbc6d3c3edc46e63c2674712d00d9af4543a7e3a2591b358735b705163b4dfdcd1ca7fe7a5c2720e797be0ce7f9 0x190000c00002000020000c0201e020114601e0101c11009a301eb001e0001e0001e 4 = true ∧
    leafOk st [261,167,395,350,0] [58,25,201,74,370,277] co 12 13 0x56824a8b39ca14a2114c91f5b382ba2a3d653a7a9292e1ed1b68ffb38f4b6a8c7b85811e3ddeaa45dc676f187478f1f569b294a96f3608768ef41cd222f5668eb4bb224a1ec90f246157a1fbfa8206dc58b5e28c417ef1d691fdbf0b173bc7f237313f4172d49096fc703d0f39adbd4cbf073bf98ef1f39bd87bbd2e60ec88f3dbaf17993e7bade3be4b76ad8de49cd210adddb11cbf5554d9ff421366c6fa264b7058a5616a9987aa2c41d8c1542722b8260b88fdf4b274d5fc5b40fa746953470b7436b07c8e91ab2d6363319e5efe23dc1aa2fe18f853fb265ce9e38a891f4e428fe2da971f76cbee517d66a17dcae50465c430a77b296bcd7201a579 0xc000020000400006000084500c0100166000ff00c0000c0000c 4 = true ∧
    leafOk st [167,395,350,0] [261,25,201,74,370,277] co 22 23 0x36c7f7b823b3ce61396f6a2211682cc2c2ae0758b85472b1e448a608ad9450eb80db3740f9e1c73a98bc498d67cc0a0b0ca5c680ac121922b99c10a50d6aaffe0f01f5150d85c4cfa4e3164e9c8b3143510ec1c2d2c2ed39f467348741c9f0c6e6ff00649faeceff7e0ec7a2c5f420d905af6ad77131b1e4615545fc2e7608c26a4cb5db308a7cefed98ea311285c99a4cf4b5287a3eb974e4241e7df4daee5cf4ad3a904e0551de03e5d9095d3fd5e27d80939f5b97aeb8b860859ab21bd13e5b6f8f249cd05322de640f1a68734eb85e0d7d2b3c22238bc99fbd769396c77fb718447ff58cb0467b941192fb1976718646d9cfccf0dcc29663483d856aa4b916b2ef9902079632703eac14fe6b56f64bb0e250f62fd2b2d5fc186fb21e3e94e4bf4c5f207b3cabbd664c1c7eb0257df9f9dafc74c85 0x163b0052c000ff0160001600016 4 = true ∧
    leafOk st [395,350,0] [167,201,74,370,277] co 60 61 0x23d49decfad366cd516f6b8fa54291d422612af763039c32b2ddfdaeda90d954f16a59aee6146ed5f499d1dbe656aa83d1e704bfa27187bfb0f192cabc9f5937e31cdfeedc3770358f6d6bd67c7b560a96b60a7153172c0646381e4a3109bfa125b9f6ac3acf01a58e969f81e28592d2a5d1d402c1c6d64ad01eeb47770e8186a7d9c51ed798c0aa1b6032fd2fcace09e763137a6cafa004515ca6ef85f55dc6a995a329559f9f331d87593ba26a44cda8fa9e5d47543bf67337b33da09a629b0d12c139113c8bd0075d0872a923dde99a299bc4d44f0945988368051e37d65e57af958c87e9e2dda4dbb6462a05827fbdd0cb454423c7086405776072123ee67dc9a08162395a88626cd01f86bbd33607b13e972e754244a5b2697946ee4a9f0bdedce55f4e86c8a06c3dafec7cd6ef1cebba0c30d25e93c1efa293947fa9f6e9c08ecf3bdc7d72e41385cd55a2df402c90cf6b736efa417f6e441df46eb4cf37562df253303342bf86130775b1202f4ebc386f4782ccdf2d739d4b8c6a26fcc6d7326bbf07fc39d4926e93cdcff23bd019234d89d5aab 0xbcd015750061003c0003c0003c 4 = true ∧
    leafOk st [22,244,25,65,199,484,350,0] [395] co 80 81 0x8a8e488a49ff2609ab10cdbb640e2b9e2cff9bda7af929d87d3f8455ebcb3f1d1ef047204fbdfe9d36a7f48f5a48de64526de36632199d91f2d8bfb011f6d50f95f259bfc039aeb532b1b711b32aa71d11aaaa5f5b2bb62c3fe464a5517ef5401e53d1db3ea3d380b63aac1f46fbf0f6e62ba5acf0a324a4bf0bad98c8e518a686dca9466eab9ece2c7b3127aedf9bcc8689456ebad5ae97470a113714739b90ac9ab0e4c083f3903dbd6d85b4bb80d2b0be9aefe48e3dbee3aad6f18dd82bba5dd6dd60f8dc4e3769b9ca0dcae13bb151fd1421666efe221e0effb40a2278f19723ec28ec20b9de86881927626391f14085415a1183a9ac53c5a696142e1ef506563c7fd029cf7a5aec09a682f8c1cc4b46081bca71afc779912f6f06cc478fe938496bbf9efa52cc691e6e494bfb3ef7c2356289083449b424059f34dc4694252006c1bcc8064d7024444b62bef0616427e2fcfcb5355c0f4317038a0ba0b66dd2250bb9a3f727c7326dd4745625b23777b5c9db59d17e01c6873a338a6ba83caf37667d0c345f81ad05781a1724ee5c13de8b33bf8882224789f201fa092afd22c33c84ee19bbe6ffb67137a64ace99b40e4 0x280001400019000370000f00023000500101201017000145f0051105001008070502d050000500300553050060140305000050 4 = true ∧
    leafOk st [244,25,65,199,484,350,0] [22,395] co 18 19 0x2a06c6228fb651facca87a0cfeb185dcebf03ac789faae17a7e7fe94ba77bd0cc1ff3b7678cea14a2a2196f564b4075d0bd7475850c51c1cef7bf49ce044e481f22b990c9a6f43449eee8b0bcebec0c890fd97bfd0bb215e97dfa2a3aee51aded350be1dbb88332ef08adb480eaca9fd8a3527032f1aade6fe0d0a70fc55d32f90a10ed2a0694c672eb26cabbc1cf414719a69669f102836d727c224089648de391e9f4013884c4abbda598bf4cd2196639c42a694512edb8363d058df9031fd4cfa5d090e244e34dcd85eac24e327004770b5d612a94573ba81f8a445c91f45df737ef51add9ec1c91a1fa9c3ed63aa9a3f165a724d51f3e5e4de8fdfcbe385a994ea4089a6126633703181cf73cbff883e311f3060556bc3ce1cf4dd417723039da7fd 0x120000200003000010000d0000b000025e00211012130072301200012570120a01200012 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g3 : leafOk st [22,25,65,199,484,350,0] [244,395] co 360 361 0xb069d0bc408f5902c62176cc1832acb73f0bfc36a9dc3d5feb430fb3718c870629f8dd422c7dfa3bd078e7da7603234f5f19ca42f8fa8ed405b9766108779459694c4fa9209f1cef3a4ce2e6333f9d95b51b74239aa49b89440b5be942eba6a00049a98a18a3667bd778e56a5493f6e59a845467e4fe3a0b6405d4e4c6f3ab0d27dbcb3706893556cee59f369274f9c0fb9435206606a05f54fc7b00df16f5ccbc516401abf93aa90c1004caa5cf3a68cecb5ddff8e60510f06bede0a5dd0b8778d8f51809de500b0be566b63b63b32893b8fb2de08f1d884403eb76dd76c63cb9ba98b09f2992e259d99bcd1ca77b09ec997d961753404536d40483de3bf1849c2b59b9a352010b369f8b16b877244b59dfef445016865f9d1231a4609f3655bea0f085bf3ace859c2a86673b6508a7fc960e81302d033850dea5ab3058f7fc3e7cce3fe978cb4f7dcffe585fc129615ceeec290537d7228eea23de4a063da33e9d917fcae7330989a5beca703ce0d3e10ffbf24acf169f1062e48a2bdbee9f28154142eaca657464853f83edc2e963ff9f3ff2bf2f2beb8c9496ed419c1a49b2e15855af696e96cb81e6578f4de6cfd481041d5c4646e16bc1cf5797f801d3652ef27b74312b0e69c7eaf908fb5f4a7be0b3c8bde58f7b68688bcb77e4ff678e75472f1132f5742682a902235bb080b499d2fba1c0bb16568271aa0459ee5183aa06cbde0ffb5485aa76ffff83477851e70dbeb66fd01ec2410a9a7a57b4e9ac7ab151687640f94a338bd155f8b3fb98ccfb791fc8f911e6b0e3ab236174e7479a4ac960840e51 0xb40001d0001d00022000b40004c000347b1680107d071680908523168001680202200053531680a16800168 4 = true ∧
    leafOk st [25,65,199,484,350,0] [22,244,395] co 17 18 0x825d696cd5696e7756d50f5eff88f3aa6557353b2923400b495a83a4908621c78a74a647acb86e4944d7144b83167e14a51e5d736a2f851fe61d139feb33d3fa128919a2636fb268f3189b93489b6a9f102c8611ff89cb5fab85c278ca1977574fedb3ac5202536bf25eed41aa0cffaed77474b66d41a2c9c841364c477175fe1cb2b720e1ee0a6be3e52012a692075a841c2a7053a07f28841f5b0eccd7a2c1f3c11913c42a922d2f754dd660d2661a0ee6df6b1a999b315ed7c50f646de6c92ede34c7752a67a4c02b52df01d2298743a4f28448bc0ec4c8a941c34f02c92ae42eb7aad126af6f2615f7d106931070e72f250cbd9b1e97bf2e96853ce06a199169aecefdef647f96168ceeda51f1e8372ee8fbf24bf165bb9371073d400 0x200005000030c00702005680021101113001230110001102003540110a01100011 4 = true ∧
    leafOk st [65,199,484,350,0] [25,395] co 18 19 0x57e3fdada2b8b684d42f171b3fc28018a6b5d263cfdfe55070731e0e8c753d74d7f2623e50f856159256758e822e24bece5244a063242364febd51774626c306e2d6d96614d6fe87bf20f9a2cec06987bac72b1d5abf99b52036f42ce6f5ab714457982ba08fea1c96be58cfe7fb11f95695da5ea51c8e985231fa5b8ba9ce8f079f64d6f9d677904ce9287aa307318b24001abb98cf60b62c614a85631e63f7ad52bdb7bc1bca744576f5f0aaee9365a5dab6b8a2fce21f437f36fe80dcf1419d9b5a4375e9c2e5642ae9b28606689ce501eb1a8e3b97e84dc5e4aae7c7bb0aaf1c7f7b45151e882db65aede80e7ec80f800f5c0f521873b85dd60ee579460503c64f7585c5da7bdeb66165468faed1be335df638ac7fb476ca131ac7d6ebc6b92f01e 0x12000030000435012000126201200012 4 = true ∧
    leafOk st [199,484,350,0] [65,395] co 720 711 0x1380f8b57cff4d96d9a22eda2b74e32c739999586c0859d0134d11fd0a7ad72908e75f83a05673be28721c70f7be2911a530b32791c9f26aa5ff98993120af63bf47639f530a8257f037872e8d2770b71cc67b79e9547e050fec1089cf4836087b1a254d6722eaf3f277f731a042503023566e2e1271638861a40cb4372c382f30339d51bd53d175b51ea5fcd2faeff0af6b3278954d0044790729bac992f560d86c7842670ab3b019b265366f9aeb9d72ee7bcd4737dfa408dd2f888c9fdb4bd3c4b6be27cbb991d19a4e2ab16bac1b06b969de5694cdfe03880d1d16990dc9716fcfb9ce1688fda3582ff8c126bed29c8da9d06899137e4273ed52ff0f870d95f1c43f51a8a6c32e646d6d24ed53d9c3f18ca99ad9eb4bb4343736f0466304cd463f42aca52f4c736986ba3eab4330b364fa126c078c514f612255c5c23fa4f2fcf4d9bcf4c5c302d7f1bdb7aee3371549af3f043dec5b1c840bdb56ee41f3aafe64af42a3bd7a1050f82b1d28b5029117325548a0f54add0e0350d770ad0f5a20763de4f8368b7332978454073da4d06d891432759086d7d96640ea9fd295b2add64d553db4816476397489f57594751bfc8ce9a92f5b33f3e94765eb2cf4c307b3066efb75a3472870e3a47eed2f01d18bc0554c0da7e0c88636f32caf02329f1314ca9f622fcd2b6e305cd8cc49baf28ecf14d5e2f668d13e0f5757c27f536a1e0cf201fbc27b4fa19719cfc7e02e5b9045d6c2eede9e2db5c5187cc34a1e89bbcc8057ca681f53c603f8076f0c9b94ac61c2ea9748c299c03e6fea6ba61e4ba7eaccdf3d61a283d1f9d8c928f6819ef6c4de1dd1cd10d79f8dd701248a1f9e590acc67a2fa84e910dcdd5fda34bcc75c06316cbf10e00d6ec0833dc9b7f052ac70cb3f22c72e684 0x2d0002d00000a0001f0001f000ab0000a5d2d0002d0 4 = true ∧
    leafOk st [416,524,235,484,350,0] [199,395] co 100 79 0x86878373cc3ec9fff5e7a6591242c37f75982c6ddec3488b746b1a641bc904e6be4fb56e1997313978ccc210bb6dad27dab2783cb241b9d16b6ca64a37fff86e9bcc50947d4e63969fb19f73ef58c7e926473f5a408cba62b41ccef78e7499ece40c61c099d62c047b7a19471f178f4e67d9d4df1bb6123e979b2fb9abf5d6f8c02903b41c328039822407982982087af7ab1a1c0807216e68228d07e20084310816bc0022362b5c205fc2826787f47814cbd58f48ff14130b443b6ad815512c74a823c0e0a84b019a91d36f13143d42dce9923f2d8ded204ccbe8efc9feff3f18e9dd9164db66c270ffafb2afee3412fc8138f5d0cbbe91ac3621a18b60f8415719e7e69f643565e52eaba23cd57ae56f8efa5cdc569466144fb40e1480264b14656244c8e383d6d761d723f145426bf5291da3a340745004da553e724e84b47d0a37dd96bebf6954a8c2ec0252c602a0442a12e14055e8c6c77c01ee400e408022bdd4a3bac3b435381f4954aa4684b8d44ac03c71ee554ed52d16db4c39d694874f98bf78e36b5526221263ace0024bbe1cdeb33e49ae4fe526c93e00a7e1295542a9f5580f42cdcfd3c88124523c3a 0x6400022000030001c000150000100037000020000800001010640101601007000380806432014240646206400064 4 = true ∧
    leafOk st [524,235,484,350,0] [416,199,395] co 50 43 0xd725443fe55505e48db2a67ecd9d4690b3d5ca70791436cdb0914ef6d57fa4ed9dbfb236ea1540c8e5b886d032f8788028603a84a6dadb72787f4517f6b4f56c9e0e84bc333ef228f65e9032fc86ce06121cd0f33deffa6647ad6a1a2ba0d92c458d45aa2ad57c764f9f61ec47943355cb60ff4a48a654e2daeea270831b1658c352ce31addfa2814b3efe804a18ddfaf148d8d95cd9c612283fcc5edfa9210ac61c4b729945577dd8b3997f9faf9a119fa06dcb7dadaba371701ab928a489d894ca943aecf16646e69e04ae19e75f43524e9fcb807951f039d7cc53339a2c29c2d4f4993dad652d744f5eccc1fdf6e961e7af4a45004d6b42fccbcf3e546b24f7dd7ce11cb96e7a75a82d5d08cd7be59a60f671954644b8d2fe901cdba633cb44cf525ebdb108101767066a3bb62980804600375c61a88d6fdf12b9871f2cf81fb6b35463132a4bd63838f67384602b4d137d099bd6b603fb73548a81ff739e437441949b535e6e41ed3dea09fe718752216a51e7 0x3200008030010503201011020083b00524032030085e03200032 4 = true ∧
    leafOk st [235,484,350,0] [524,199,395] co 60 61 0xb579e33172fcb8475a43ba53e70fff68010b9c5456ef9cccd665a59037a01aee9ec9e6170b9305fb4a15aee5f2bbcc07ea82379281e524e9fb91f49ebca66059451c60a24d8164ffc9f4b0479b34ad0ef8cdcc70fc96b81b88e27e8504b87d8f4f07b8659f18d0430e648b73e0e396b0057b1505d829b5212daad7e64a90fbf8a67c87f25b1067bc2fd9feef9d7f670b8a8c84ba629ab29b635c24919a98e7753a17e3e9d267bb332867906f128f6dba32f510cb87e740205c62567aa599f503695200e0c161366c3807da8869878d7cf8a52ef531b804c484cf984113f12da79467685058d7c2407709b5480f9cc941b9da10d7eba493bf4daf8f99dd7b7014809cc9e27ac411388755944ce3c1d6c3471892696b1e2cff5227ee8e50ed35ede2d4174a3e7198978af319a1218c43e2e6fde54cb9e2030fa509289245680a25c9ea66a5b7ff22585a826507ce8891ca7bde16081f3bcf8c6bdae4dc186854e96c94eb0f097e85a5e081a0d59a42cce857239dcab10d3abbd46f5ed4a8eb12ae704f876932f439d46bd8eb26e99c96d6d0e45c6cb23c17 0x3c00009000090000100002000010001c000015e03c6203c0003c 4 = true ∧
    leafOk st [67,484,350,0] [235,199,395] co 31 31 0x6cc97f1d92842eee353baf668f3d1a4a65b77ac9f83b9d8654f5fffeda1103c50af79033322f341537ff30ba0cf2d605915d6f1741afcbe9a8fbe2142b4e8f6e61b1d062db050b81510fbfdfca6b8edbd0a6c80298416fc38ab0edd8644bfa72f95e7c7201bcbab9b8cae43cd824daa18b4340012edbda4b91036c3fd735d257e14a5e4c66f81703e5c378f8863aec754b58dcca6a0f13922359cc8f422bc5cadad14e3b5bc26f0d7982ff42346a869a17d5612cc8c1dea9effa0b18bba2bf96b5c2b80b1c9e8b6ed1aaf95422681157b31c702f1e45cf7ec11296543977821d4ef2db466417df42fbb7625c0b65b74167282826dda47c3bc06d18df15d1da6dad6e970a879ac6dc016339ac80d6b0d4edd141b57dfebeae123d659b0b524f1e961854ae5977796663793030546961e5a88bad0a49aa1dff9fdbb1f3a3f6b458b14af4dd78281706ff0e8ba62f9d06fafe5b7e864 0x50000a00001000052401f030045b01f0201f0001f 4 = true ∧
    leafOk st [484,350,0] [67,235,199,395] co 90 91 0x8698e42a47d10bfde91cf8146aaa14664e75b5dd639553252fd87ea2b3e03be54babd05ef24deddb2a9921034ea0dbb9b08ae77503f0fea81c7810c29f0393d0e5d4e08410b5f7c473c4092645587bc147b016a7cc0d16709c6c50a4c22518eb443d923acb7f38e9bb69346bf44e95fd7d39645c55fa9a917ebb65530ea1e0b3b05f69117868ada2d85bd819e608e80fff5356837609c3e0ca98e024cf3921a82e8ae1ce69f4fd1a93046a331ead06cf4c31ff29729e5af5d8f2cef8a33b94ccbadfa59a66a52e4aeef09a618a6b8b349c6afa27f5bec6129b7944c28aad7b88c58f51212ad20d5719ba0e45face1bfc917e2035bc05b8c9dbd848f968b6917580d6b6c911cd5e00aec77b7c1b390377b0460109eed327da8a2d267e82c0374f8441c2ff59698e165642f4a67cfdedbb0afa54f606557793e973e003a12ec33d0433b2aa2ce248bbe3e1f452c959b9ebf0d18beb00929c72299052c6bf59312d221af005cea4a30757655afc6163935eab7f518ee6418b7676b1331deff3c6b5c9fac71887960c5ebb880ba5bff2c8b3e48c8cf8ed721e06cc7a1e07d63d9bf83f5bed83ea7081bf0ba7b64f2453181a5d50673f9d0d5b55cec8a9c2dcfed8 0x40000822004010202405a030225e05a0005a 4 = true ∧
    leafOk st [171,269,296,350,0] [484,395] co 9 10 0xacfd2902cdc00c47725e5ebed1f51d8e31f747038ed0a64b570246f2e8b7a5cd6e0931e7fb8aff9815be24276344002652b61d357959c43b2e122eb0e90098adb039fd27d5755cba49296517f50606f6143c9e5b4f2be749fb00c363948785dc648972d50ff64080218a37e67a46004fd0b0207814c9c940ead03baed9514d570e576867e24a36aef2b76098627f0fd4ef81f0b0380081ed8fd8126f20f542ccfe7a7490bdc0955daca98bafccbed892151efb3865f4f54001e9e683c37774d7b8df216f1eec44deaf6aec83825b344468a94369b50a3337a8f912c5fbf63b62cc6b8200 0x90000900001000050000200002000014e0014a009020093900900009 4 = true ∧
    leafOk st [10,269,296,350,0] [171,484,395] co 33 34 0xaa8a797506d1e1e09843c18e8e983197c8719e963bcb26546888e461c07de04f168effe110ff5f56f06186c1df41c4ee25f5ed5dd2ff4b249d277eb20b2fc2107d57421c9b5ceb2662fac854736112d6bb0a6272e59477773f2c0abd11873fada5839e52492ab394d4b3361c14712e7139e6ec51a2922cd1119eebd6b239f57d92adc269b8c5f1f35e9b826b6b489a6ec36f80650aca0f2de8b03d830ffcab3c9bed6f9d91c0d931a4edccce95a2fe2eae82b82dc2533592823e337f63d41fd9fc96b515ab44ac2412288e418d9943bd67ff530abf75217bcd41deec73fce447a0817c0016620592c0aa541dc972e8595b04dc2a1424c9fb1b27ab26ebc6450c97aebf8a6d68f87b29a5fc947144c2341a2c78e79741f116b6d9ed4c61b767fea826632202d160d638fa43e1f21fb8f6a9fe7dd77ed3c269887a3170bbf3d87b4811d35d851750e8cf4d37a52f1886e1127631a429c45ccd8bb7e66e00 0x2100007000012d0210100b00005000079a0210100d00010390210002101003 2 = true ∧
    leafOk st [22,99,25,60,126,9,24,6,269,296,350,0] [10,171,484,395] co 6 7 0x1bb973a5bc8c609bfc0ed57c0535fa70e0e91a6a703289cbb7732d1af34ff7994088ea380f098989ecb624f76743cc07e9fbd2b169ee64607b8ed9dda6f6d7694e771c7fe9d326433c7c643caa28df30a4c6fa7ce258667feaa8651d930a8dc5cbeac6487671d13dedc7806d6991dafac7f58d18b55560e1491b3bd8d6acb5dafa58fb66cd9e58bcc7f2a8817e16efaf28998c38f577bc2469a40da3cad8dc9a9ea275cf0de5bbd3796fb10fbee6df642a20f7a29b1c53cfa1277074f51d09dc25 0x20000200001000010500624006150040e0060000202006290014a006010010100545006130060d006290060800601001000062e0060a0060000601005 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g4 : leafOk st [99,25,60,126,9,24,6,269,296,350,0] [22,10,171,484,395] co 6 7 0x20584371fad0550f1c448358af48a5b209f2a5b72d219c13610e151d18edabfd91a05418dc6cd691de6ce99001063652a4d8fa0f0d5e7ab171bbb2c1776d738230921fc498f40a6d104a291e92ffd3f20626242bfbc6014c1c891739673438d3ac64e6cb989cd9d45a1838c0d900a4aa916abc1f55d141c1b0d565d5acc74a5c71cd6cb803575ab5e2dfbdb8eff113ca018273f1bfae33c2caa1afc990dbe40658e0a66975a9e383a6580acbabf87c49a3998c7e08f6ae1b13759880ad252965cb 0x1000050000524006150040c0010100600006020067400603002590060d0062900608006020062e0060a00600006 4 = true ∧
    leafOk st [25,60,126,9,24,6,269,296,350,0] [99,10,171,484,395] co 34 35 0x3ee8c6a56ac19b561a9abad38eb8e1a647ce4cb166c9989ccc1fe4ad3350565caf45a52c8e7c4626affbfac2fd87027e8cb9f3e5bd704a9fd82c30402a81f0277cc961dfe9256c92a988ca566d393ccb9e45ce9e45da8e009e4f162942dbbef2668f0749f5f9d4638ef9b7f79eb2d8e3d365b08e353b205a84ee7ee9fa832623c5067ff4c01affbcdc2699c1788aa88ca93ebeccc87a8d097ee71bc70668c3e5198b9173e83737a097e0ff3db3b0c86d16a531b15877d2171465f5e5d67bf5504306f2fbda43575e0ae7b509f08b428047f1c1a7e70f17d9ab585ce6dcda6a348922e59cc98a0ec559e55f434e1a72d46cf169e5f5196c09ccc704d4345cab46d0562e133c7343cd544f7e4e3bf2264b8e7a6e23d60dc6374e93af528927f13e510e88df616fde612a9ee3076f77c8ff124234fbc3b42cadcb05cf5218741a1049f502985f5ac68c2633aa2cdc2563ba1e64a1ed99edf500b556c0977ffd09f9 0x20800a25022160081102200008730220200247004120220d022020042602208022020222e0220a022000220100d 2 = true ∧
    leafOk st [60,126,9,24,6,269,296,350,0] [25,10,171,484,395] co 9 10 0x133d6ee0ffd235d8bdab77a9cd639c71adefca5b55218aad5e927d3d08d3e99dc22b32c7ee8b7fb16b33e731699665eec83d1457158f5efe07379bb9c6e728adeec843ff7d83eb25b0407183a0b5e15c47d9cf34e6dd426575e2fe1abb1c45bf325212abaf7057d55436c72cd8d01db177049373675034bacf804b5f31feac60983b6c375892b767edcf0c27d73846cc1622ca881438646491f1a5038366aa8cedb4a660178525de5675763a08f14acc82c9656b3ecbc5b74710bf5ae01f38835a62928275c038c35f1733bfa334a3dd6069231094847231826d0a6f46356deac207a000 0x90000215003040030c0097400903009590090d0092900908009020093900900009 4 = true ∧
    leafOk st [37,126,9,24,6,269,296,350,0] [60,10,171,484,395] co 21 22 0x7854c83205088ed87b600a9cdf02359bf76d285e98074484a94fe07556f505882cae3a89bdd9bc86cb5093295fd9c0c0d9bc3e2dcced21d6b83f580a97fc1e862744a4dc08c9ea9bd5c0de1c57b5fe1572aa2379866d91030d479013a6bdd345795ca486623a5b05d1c0e9fa05f3443814b5095454e8e69ce21b53e9c1ffdd2a53b80eae433e930f590c44fd3a45ac2596e911c7317254c1da62e55e637541e65e635e46fd082210de99dcbaf8c76dacd96539cab532dc7b172284a8ad3ad9f9efa9a4bde3d41c332b7639a7145312f4c51b94d2ecbd0c2b091b33c3a8d5fb9f681fd7287955a94837df1b47598bf436526b98a36132db52022abd6426a5fcd30b16589d9a6ef399869918f5a363644b67f6b8d406f253211de2cd77e6eef48c33b2a527e2d7a66c6790e9123aac47b9ae000 0x15000010000700001000020000515015220010501574015010065b0153701508015020153901500015 4 = true ∧
    leafOk st [20,67,126,9,24,6,269,296,350,0] [37,60,10,171,484,395] co 8 9 0x8cb65eaae440eff49dd5132e268bad8f4f292957a223e79a8269c57aa69c8494522c9dc39e5514c83d29a2822511b43b884af7172bfc4c4dab424d6f1b746631d0b634b3997de21ec9c219cbf67f2cbc83262afa031311545fdadab54a8d844376f5e3ff70e95720d438fb04861d6030f5a522d0e8924cf8828d654b316b1c670f7e668a6d59812b807731a4ee8270e4899830b8d7cb1a297ba06c078738b8ca5774f2999ee2d92d34f0cdb5871125184680ad8bb9faa109dd8281d93e38e7b0b262e0cc6c808cf99599cc230daabd5ae4aeb7b9a4da240d05c 0x432008280081d00156008030034f001000080800837008080080200836008020080000803004 0 = true ∧
    leafOk st [22,199,35,67,126,9,24,6,269,296,350,0] [20,37,60,10,171,484,395] co 12 13 0x8d82376801654a36fc5e3bd7c78c4d56e1685c046c10066d308ad2f547e284f0a1b36d210ead8a41dc8c7485d99a5f5643f43f7e2a892f0be22cbbe63d82a9efe11bb7ef6cebdd359f2cd2740acfdbeace495789dfd9e27996cd4485765498bfe1f366245d9270b051a9b74d052a8d3ebb2033bc32df515c6f195c100cee770acb4d116ae6ecdc5dff0d1d0fba0e74c13ae9fa11384624f2e1ecf4ab4218f4e8d2aedead695eba71bd9565585ca68887117b82672c06b1249d054927ec90384f02cc779db6ae333927b01362c98b8a01fbe106500df24432bfd3a3004977496a577305a5d352ca475313d30f3ec2fce2c4dea176ff1a1dd0f27210dc62492 0x3000030600308002040042500c2800c000057300c2a00c1e00c090020900c1900c1d00c0800c010070000c3600c0200c0000c 4 = true ∧
    leafOk st [199,35,67,126,9,24,6,269,296,350,0] [22,20,37,60,10,171,484,395] co 20 21 0x39a661b85f22e426832eff18a1138b52d13c793b86dfa2debb6e95f857ef0902aa9e92283477a4bf63e8ab4587ea0d0910975c70c2fa28cdd246b8bdd34c2ce686fcc1412560b743910c8330c4342e9ddad304ccb0ff9e0cf70f87cac616951ba6f7f3510b240d5ada058397eb7433a7b09f323b170c2edf04d676780eb33d57dc99ea45c25194f797f50f79ccbf9b5d298a05df4baa7e8f59aeb4ffce92c5a44e4d986385e0ae58c27e0bfbe8a86cb7d7a2ba1c3fb68f88c0fa67c6c5770dafdbdf225117ca600fe6d31ef2a0e4148310f3ec7f57dae1a4b631c6c2fb5c47f7a532cf4f882e6ce821f722aca4aa4dd2f9bbbf43099180552417431217eca5f93f6150bd852b7de3ad948928c4629b2c9cb2ba07444f74054cd42d80a64b50991401288eb2c0a14539d3e59c6d 0x20000800004000080000c000080c00a000011b00400006160142801474014020020000a26014160081b014190141d014080140201436014020140001401004 2 = true ∧
    leafOk st [35,67,126,9,24,6,269,296,350,0] [199,20,37,60,10,171,484,395] co 2 3 0x2f28f75440acd5242419b57ad3aa53e883850f32c4f0d70c7e3356ec8a07546cdb1a4f34694f696922d36068b48f7c9f903da61ec327d43a249784176d2a37174cc6af365ecea4f3387f0e89a85522b681d522dd6b3de66323361d419de3d4db4f425ea3a176a6e11e80bc3445 0x13200228002000016a0010800202001270023200237002080020200236002020020000203001 0 = true ∧
    leafOk st [67,126,9,24,6,269,296,350,0] [35,20,37,60,10,171,484,395] co 5 6 0x4e9a932fac5578555c6f6b737423d58bcb07ea7e9c6d2030d79edd63532798bd8bbb78f9df18125e238bb95d50d2c206131391a1974e807502eee61cd03bf3c03ce1874dfae78babd35d7c429cb9bdc3d59f73aac1c2c8bdac5b84621e7a24fe4d36e20238d59271f1f95fc603973ecb9fd9a1c905acc8a1d1a5116c93cb8ca6a35c0163c29373401f40b5dc6f4473a22b194799debcd41bf1aa62e2e9abca59e83f111ec5839f5abe6028c87d3f463e000 0x23200528005740055d0053700508005010010000536005020050000503005 0 = true ∧
    leafOk st [126,9,24,6,269,296,350,0] [67,37,60,10,171,484,395] co 18 19 0xcc0c9dc8ff77741840df4fcb07426d4a0b1f8cad68c267c1faccfd3967c6fd4f408b0591b3695fc060ad9b5516e7de213f27363b63422bc5498e6521dc81fa5358b33a285d208fab57d9bb40fd0ddd6326839267fce8ef5e5b2ee13bf087a42b8075c44410f8c9d57597896e60b806ba54cd703d9523a7a495680ab1b73415554bec75e347f20ef58a11f392be4be19d5899af7a2d05830c561618a7a0edb09610709bb2804f706996595b77a23c9a7ef972f18670a6f810b9a3805e74436dd3340477ef1ce049d0c6a9c8f3e0c8e140965c5f906fbde94ab26d278045651a727ce435866d6eca440de94436dc29c6470691b4f2d4f23ec2a9f27419c0690b1ac1e6693757ac4bffc510e93230701ab03d8f8e7b246637fcac2bc586c4cb68112657bcb 0x4000010000218004020031601228012290014a0125d012370120801202012390120001201002 2 = true ∧
    leafOk st [9,24,6,269,296,350,0] [126,10,171,484,395] co 8 9 0x9c5f7c5cbc71e6c6605e2549371831df675527c4f8f58b4ddc718d16a23683c5bee6103221502b3ec4399871cad07b86e53628ec8bc016dacd459a45e9f4135dd7e00f2948abb41a006afdd6d4d94215f737fd2dde249f837ee490b572127c78f6f2b7ce3186ef086d74f839ab1b3907f3027dd0fac8a4ea0c3463dabac12cfbb3a83a1c34906b012cf605885b6e0605e3e6c1f3c496a3886864a4da4a0b8f04450ddec87c486053d42472d2adf732119462c6c750b02703378723a43dc4e7fd85b7bb92fea1fbe0a1f67efd5801464a49abd4143d7d5160484f 0x3000011100800006280014a008000015c008370080800801001000083900800008 4 = true ∧
    leafOk st [60,24,6,269,296,350,0] [9,10,171,484,395] co 4 5 0x2cc6d3803b9de4e46f5dca1b0d7f431aa6f03a4467a0cffe68d20af7db2bc8dd858bd795ac4d9b120a2fdab04fd73e38769edf95d7ae2b434a6f1bb15074bd10eca1a9e74ca873ebb2516a58a11578c23b555c03ea7a0fa4fd9aab6971cf3d6223ca1d117c64109979cbd78512ab6153dae9032cac5737de95a8111a941e637526dafed606cf0c97b0b212f8f8858d3d602f2775599302551f8f13df1a12075 0x205004740045d0040d0043200402004390040000401001 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g5 : leafOk st [24,6,269,296,350,0] [60,9,10,171,484,395] co 7 8 0x1261061002a0140450820050400020c20150070070026aa180080000e0000001040049800140600000818800604602023890110020120e6002000001c0000a00600818c280000000002000000800000001c0000080e000000202c2000100e000e80301c00000009c00050001000031d88884800004812800000000180000000000046000c0000048a0280440f0070083031060808180c08040006c30c0102010402c0a110a0004000460005b200a000c0000002030000483508007e00000000000e001c0000000000000e00000000 0x700002730070100101003590074000702007390070000700002 3 = true ∧
    leafOk st [6,269,296,350,0] [24,10,171,484,395] co 3 4 0x6001002942c700004020000c303004e30100900000c40004101000200c123008cf0040003800c00000080cc04400000000000000000300010000022330000c03c0c300000300203300034400000c00000000c0000010000000088c0c30303000301a0003c80010c10104030c20900010800208080000044452424600300c0000c00c000000000cc0000 0x3030015900340003020033900300003 4 = true ∧
    leafOk st [269,296,350,0] [6,10,171,484,395] co 8 9 0x5cb223b289865e9f34614266155f1bdb7fbd267a6af2efd0f00b038511ffbf02218d1a2f6acf8fd3cfc2d1269919e056178aa3318bb2600b4662977e4c1c53825a5cb9c9ea0628c3c3f16666a8904b8d1b9f449ab56c0e222194821f72d68096f112184ae4312db90aaae8ac006ae39e2a39ddd55417f5e3a32a32c9cdc348d83fef6eff45a3500cf792fc2c5bb5d09e41c9a71df9758233b13db9e128e63d1be89a07ea85118dc0a849b354a60097978e5644c0aa349894f2b58f11158ac6a89223eb70ced865d75ae8d230a3d41f2d3c5614733247e6bd810 0x8020029b00801002000083900800008 4 = true ∧
    leafOk st [296,350,0] [269,484,395] co 40 41 0xf6ffbdbe2628806fae49f781960898a636583ee9100d59b5124af74272fce6913cb31d98d4857a0e3cc3108dbe35df67dbc440f1f00cf69cf548998f3785d4a5c3a7fb3843abf8423d9572d8686b80178aceea19e9271a8453bbf57cafbd1443186e39d752477c436003f9767845636b0bc14e39852ad521e2238e9c5178436ba5018b592e3c2394c67c7a111ee1f6e22d5be44e4d70e2ad318173c9b87906428e6c3907b7d2f3f95b9646e96c86378f3fd1fa2adbb663a5b08a4733fb1e10a772766f01323684a57ad351985758096607eeb6b4e3fdf5ce1564da58e167e32e837afe64c6615451095ab0b938e1831308b35ec7492514005e38846156ff9aa5eb3b28e154f42646939f9a7da77c4a90c655f5d3cec0348c44a732d518613cf186eb9e58d1aa7cba9d84499b1b43835d9a83c56f7f95e7768456015b22d3e3f7eec9da1bef28f4725fa0fcd1cfa9c3057ecfb278e4ab3279f8d6c4b4202dfd348fc25952e1f2e432af7e5d53e617307 0x280000400005000213902800028 4 = true ∧
    leafOk st [394,545,350,0] [296,484,395] co 18 19 0x83d37bd3fc9c8b50ce52b7de1bc137c6a0767e30aec66a1629a2213244c91ddddf017d45ebacd4915e1fcf635d8e0696ec0f6dd6fee8e878217b5777652451548e6cec9f9ff6e85acc27fe57fe6dc330cbd8464632ef3497888e16d13e747ba71f48221890df4f3a343ea66c50c0c5cac46990b5d32af5d44e73d259b8e73c8040e4594828f50fdaf15670c58290179f71452429a4733a41f36a10e76e86061e1152d0838938bef7e654456ac10a0d13b580f0cb6659aa9630b877626f44bfad98a9a38a516dbd1f643924ef02ffd3f521b8a33a4c08adaabf4320bdca4ae902b2067320b363d3545e633aef2c28b0dc7756f66ad13612d10e645e3644716dced28d91bb5dcbea517eb58fcc5743957832a9be1f70ee7179e5f5fb40e9864929282 0x1200002000020000c4e00226012030040401200012 4 = true ∧
    leafOk st [545,350,0] [394,296,484,395] co 400 401 0x1d10ca5d360a874c1d4f91fe7d139d36a321861f4d6250ed85daee56b3d8eda47fb6c3b9fa9fb9e0a26ca6b4da0c3de56e806923c5d2468e4eb0ea1fb47fd273d8bbd51152d045aa3d4f784185191adcdb444b6b23261fa0904ce8d9a1da61fbd5745bf7d18029bc3b896d611062987a49cd518cb645727d601ea85bef9d573169823d2f7f53381e31305e0c7b145fadbae4b5839aef069231f9c6fbb48dfc92760f07427924a65e9e1302d68207e77ec1c708929ba8544cbc20dc91ca7f91dc1a81516336a873c702984f58de0bbd64f159d69bfbbc800f68e82e47f0a3fb86db1038f2141abe9541510562505bb655e5e6262ecf47f3a317f57961d62daf48b1321ba696c7861575177465eebdaaae268b98d2c3d94401200e5eb34a649f686a43a15dd5465b8798e2db98b093189b3f8f7d5283331de1eed1155bfbf91d8e130faef33199aa0208804b5154011cc948902ae084d956c2a1dbda2980589cd97f328b72a0b88c9a1ac37825db7d5f7ac7895d78d131d2a5452610b5a6963c329a2ac91bcde0c1d2e20916189930bf9acd2bcb33bb0bdb3bd9adf20168a3112081e53a8742f38cf862e860b623d523d81935e52310c3d0aa12def287ae9d5baba48b404a5ab269c09e303ebab9bf8f22881caa54701d18b880be2487de24556e9c15d15306231a2d13b00bb8d352780ff7fcda31df70f86ae849e307512b915b2a60e0330396187d4505c29127c7c7a3f0b2fa3f670564d73ce4da1decd4c94d48269489cbf9c02b90bdc7b2aaa32ee3c30e8179e431a9a4720dddbff0e82d02747452995c9214725e828b3293e 0xc00024000c409190020927e1900019001032 2 = true ∧
    leafOk st [6,350,0] [545,296,484,395] co 6 7 0x1080ddfc07fafdaa21e43becca8d10d04c11068595195fa5825ea541312191a54419502d34b0c189eb429114bc920a2a91353a7a0083d905f3dd3d5db9daac5e7e72ce91ec0bc76d756c82ea571edae09356a937f215fb1b1de0c8a4780c02e0628d3ca479e7e62c5c58a4ffcfa288e1dec26dcd85c5e28f8a18a98687682073250393c17454437296a0775852a1b52edcc1c55fe11f25e9544489a5e05b14471c891d7637e60b42ce3029cd9bb43efdf4726ce05429fe08bd1fd30ccc17104203 0x67d00600006 4 = true ∧
    leafOk st [350,0] [6,545,296,484,395] co 26 26 0x1de0bd05ba14997cd958c83a09b18c3ef7bcd7324f283b6c44c6559ad09d5101be064d3ef65e62c9ae530dd79884082dda99c9f8c0e86571269af81ccb5852e12b150c2697ed8af9fa1a40917d08dcf5c7ba3968d881ce827f15d577421a7219d106d2dd743d08feed5804a95250ff8c94ece518befe95a2496dc99f95b44d2a5fe3ae7a41d31eb4a161222890a02cb5441cf924880a01ddebf6d7fdba2a6dade4acafd818afc9dabaa1fa73251858d0b8d45fbfe9175bbabc34a9ccbda1393501f20fd2bb29dac6e712146620e412e44d9f2d179e836778891d3130a95f16f51711a9ac431520ea9870cd8aac311baf94a6ddb89a1d81665dcdf90dd9823f4ffe4291a36dd1c2ed5fbbdcd4e8c43c4ca768b50459211feb38da5d2562c11365223d0f962597fc3b3059f93dac70f894a96aaaee6a7e806bb66f20bf42f4b7efe03800 0x1a0001a 4 = true ∧
    leafOk st [405,74,29,248,468,294,131,124,0] [350] co 48 49 0x3009fd7de150b23c35c7c83316b4c07f80001819601d814dcd042e490f7a79970cb192452b3c742b0b7aae273c00d7fe45c7cc50ff47421541d3febacc7d95214452819cf730073db45fa120e638f7eac489a8a08b5b4fb4498a4bceb44016d9686f9fa59527fe24775280ca5cb871e8ab4d1da34e783595d7f35eb04ed2e094e362074e470d7f3d809e41c412b8e8f962ae3f03d76afbea6d15df247f882b62d75a006be2019199eddb81f1ab6f448e842b64c8918bfb05b98a7903fe508c5f0811deaddf622b0d19185c46004a9c7316130a9c9ac5f8059814081dd4a3b57cddc4be6946b8da7982a67288231231338e4e57bbc4925968878b177680a1fbb661d6125ecd976eb10ee8c7b8e4352af1584f5d0f058dd421952f92183f9e7773658575302b23b8420acc39f0c927271b60f718108eb84177ef95a6be2b72108b410b93716ecf1d7b89d341b73909a825c1d629a89751ee3aabc9fd6cfea36a69a2abbc4371eb5d6fdc0e7ce75f26213f6a4058120f9c15af090eb03bff95ce62685 0x3000006000060000600002000050000c0000b090300402a2203027030090015a0300503010030050300003016030 4 = true ∧
    leafOk st [74,29,248,468,294,131,124,0] [405,350] co 22 23 0x1f0bda999a7c3840c013fbe812d236057cace46cccd81f60abe2dc15990a0e4a378aa79df9440308a95dd223c170f1e55cdfc1f6251da7b41656de68c04568d77cc6600e2aa03228f09603eaf174673ad079b156ec9e9c6a7696676f04dfd9e2945e28d0fc60660f64cbd50dba85326037cb05350a5b24df84e634e6dfbc7eeebdadde5fd8513f7647f3b20bc2dfc00756ceeb6e0c6683473803610cb47a03d8f66559eae2969ae15e12d6b8157bb106bc9bc46bb7f75f2786547d0272fbd56e430b863b9cf7cbe06e3e549abad9e2fc7f1c4227ac7ffbbdce7cdd33c38bf0bc6cba115b6d330bebabab5003fbe43ee4383bac633c2371c4ced4f1440697b203c7b30fb9741d17b4c93f6aed00eab0701a5f0a7d38d8218df9cf650bcbae6016376e25d0fb197db3dfe9a0993619b2aa6ad8e0036a7b6f 0x3000020000400001000010700b050060301604006220162701603002070015801605016090020601605016000160201013016 4 = true ∧
    leafOk st [29,248,468,294,131,124,0] [74,350] co 64 65 0x316fcd0904f078ff3f89b5959b48859a54fa4acf8c63b005c09e710ce3aab6b628b5ceb8d5470cb52b7c610c8d187b193e3b543cc51607b4b6bdab292e8e4e72fa080da5f5ab391a3ea84f9ad1bb9941208c948123f3fd7b507432a5441e7b908bf8c5bc1ade62b5fd7ba18bc37d67f7e1e1a9c205dcd333765f6c21910824c0ce7b54780b3435ee887fce1f3be1d77fb07d49f308a3874f5127ccfbce111c8d3edbcc78daa7adb56d4a0b5f00a5546b78cc77fb9a3c74eb6aa0d27c9edf5874880302565fd75c853aa895be84dbcc760145ade51c7cfbd15c135429469f5ef76d77c14d86116e73c377a48f4494ec85187f9368839af63c1a8c10c042197c53af82c2bb9b8eab67d51dcdca5103ff39997195b3cfde3659b5a95d1ad569d0af06a534596b2aed60e96930bd6cdc1ef3cfe8e35ef152a375c17a53ffc78ba2667d3c70817288cd66f9da8f7cbe016aa80ea32b41a2ce40044e4e90deb87c40ad0e28d2f7ed056007219dc41881053be15a03859da2b28301ab1fc340a488a9c894b56058d9e7ad525e7175005ee0ad45d196208af554d4cbce25efb4aeb 0x150000d0000f000110002b0402522040180090e0400900b600401004005040000400200513040 4 = true ∧
    leafOk st [248,468,294,131,124,0] [29,350] co 300 301 0x10e510fff2ba7301cd40b2912fe4076baa9e342a011a24beb3179e274e906965e3f27411c531837589d560c5a1d6f192e1cc9b33bedeb458ada8d4ed7afbe57454477854556e25cc853cd19117bb28fb3943f23510be77012ecca4899cfecfbe147efab883cc309ef0be1d6a188e57d304e53584cba931aaf50d163317e621723b6b200bf0f31aa3b5188e8961aded4c51a9cc21b914e17f3f027701268bd4d202bb3f4d21a4e90e5f93f890ce3e4798c9c6565d7d5e5c7354bd8ef2b8e5c26bd0e825072f6483fc969cb12d895864d1a385188e847c9c779c34d7563be28d834e2cb5b1542fe0c93aab5f14505d3035e63b76aef5d9fd5f42c81bd557c00b170864f0b752b0c09554cee083e5d226f56cf98fb821bba167ddee1bc443d57e6749733c3cabf68fbcaa18f6a628a12b42bd04db9cf00ac21eeda7b4f4bc3d351bd3af63b73bea96dca6f9bef113abdb86554c3a6a4988fbe58a68833be14fc2c367daf0aff55d3241332b3caa5c5ee482e06760275bc56e60d22dc2c885957522f842c328eb4e205dfec0cf23c715fc1bdb1e965fa9f02785c78eb40084bbce1633f030bdc47508996515fdc556f97cf9fbab7bc9a68de8802146071e5514818638c6de85e0a33400bbd6ccb86d9ced039a384df82f3250e1d5b5d7cc25a3dcc1af782c92bd10bda7fc15a046b465eaf2b4e23ed5e3760c274ddd33a0caf550bd5d3d6a6c10ff3b80c03585bd1a3c3c3d7fa020f9b0301b059fc98bc4da06bb0c82d3777e7d68b98a3e26232f23604502c064a9fd6508e 0xcc0000e000600000b1f12c2712c010046812c1612c0012c020131312c 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g6 : leafOk st [468,294,131,124,0] [248,350] co 840 841 0x1b44ece58c0ac79be0a9dbc7bded3ca6134d6784bbb86d1697adf040c9bd3bebeb22a7e56b5ca18ace8744737342aa977d20040dbc28c111ed8c96184d36dfe8b9d7e7c5f42afe0c30fc01f673429631a41393b8b304951cf9d759df38f2ef5ff145805113ac37bcbd73b5a3803c292127de24844314d9b8af16460609fa398808a4b138bbab073fe3280a8c19926ddf3af6d8ac5c36ad341ce8226070c05378ac85382a1b23c22bf3d987d9ea8f09c36e4df1179f7a37e274c5aa79d34adf509b44882a63f26f8ff1153e9b9c8723033e5b82fe35622670dac5f8dec43850341f1c3f832ade115ab3b6ca2dc65341cb86141b640a5ba61cef6cdf4b9ac6e36655cd05f18db6c22987539174e33936b3443ed02b5d569fc46481b75e39b66f7deab83a5c68b433118a38661eae773085e5d5e1cff27dbabcbfe59d3d016b790bf910c178fdbb317259473468fe51e1562b859a0eb41155dd324c26449bf7bc25089e7338597d87e98a832ee3a6db2384b397f60f0343db2d7572536f0b4b0330184362927fb3089436b81e2632e2fdee4f6bba71c08c4bd77099ac1bc94b8649580e7d4d236be09030c3c4b3ca367eec8ecb943af8550262d48165e6f9996d5479bb84962720a28b695ed629b4628d01c449e3355d9a7e9aa7f24a45b111de559bf4a495ecddb0c105b3e9be5c295879685bafc9c26b0cec7365a71448352014b66c540bd93ccb27d8fa966a614db70fcd82b580f65348a48e11b713b7ffa06d91efb4396412f8b8ff83b0732c5a5fb90bfe2ef0033d4cc128751bb42a9083efc52d3ae1e2fce71ce881be77198e93a0afc5bb3944ce6d42e9b9b0d6f30b97530077a842f498e15035ab81c71783321e669023eae72414aa30072d8ff6a6d0789166b05529a20aa3d2927147add9f6b6d53499da4d9b582831b0a36b 0x34800003000110003300044000180004d5f0030434806066021910c3480034816348 4 = true ∧
    leafOk st [145,294,131,124,0] [468,350] co 8 9 0xb60e17769bf05a0fce4fe06c8440d31d633b388bddcfccf1df00afbec849212525fba9560db681ab2a95db756c764cbc6866865d48d58b27fae4f2c3d9610eec61de5081b935771a36243224617603e8338205df8cd300c3a4603a29df57537662decdce66a0f12ef6d29fb895eb072094fb78c21059b28a886906946f6fc043c8ad38934a887d5375be6a046bd112a529f9645add0cf1aa459124c35579f5606a381e18f2ff1493c7c8c60e88e560948baaa2ef46fbbe37419e5e110430d5cfbf0e43d5e992554bb9c380af63a2509e45d1dd19e0dbb108b1a 0x80000454008060040f0080000816008 4 = true ∧
    leafOk st [296,20,294,131,124,0] [145,468,350] co 7 8 0xc0890802994893410406c024810609a0116030060180c260820000012000100382068800003018f0000000d800701000001200301a440001000024000004428a4001041a0000100000000040c01c01c01c01c140000281000271c0c0000000004620628000000103822040a2860000000088a0000000100000000000530020080c001402a018800018e050000001c40c1613004185000a004000004400000006088052180000205000007011030022920c200a602002808000c05040c000280a0000000042202e040c0700000000 0x10000100003ab007490070e007160070000716007 4 = true ∧
    leafOk st [148,20,294,131,124,0] [296,145,468,350] co 64 65 0x37bd1143f56304522d029b93aac5f57881a80c3313075e78e787d7e1261f06fa5f5fa6fccd0057024d0b7f5092788251d2ecd50b6ba6d92e6274eed3a1dc2fe48b17386676c8c05a284dc6029482d15a3360e21906ba5c2d0e389718a8322537bfc3ccaecbe3576f85d3c5ff6d1a0a421e195d148e6e1a6f8360f79015bba2153b07ebcb0a3b9a2f99607044b6b555c542d9d9499c629800f87a30bc60dc5e333fbb15be35cec48ba36d9b0082fdcfd943d1709a107e745da69fee23d328f93de4bdd667780990bd2df91349ed47e30ec8d0ab5b54aa92556060f50a677c73dc1a43c14e0472b56b0d50da2f783f541ce718d01a194150db328fd0d60491f43231f319c5ebad9e18c25153484959fb394cecda047abf701ce3784ce8ff44019da330bd90dd92e51fecbc5719644cde41fce4d3b61a69f281bb9249c60e00dd58b9a6931de20b6240e65ba28075a9f68a8e5e761c1ba89a8042f2ff79775f87c0117a7374302c6ac9ada1b2b76017bdc164f87cfe7b713c360e36f404e8b24f8f5e55152ea6b5ab35f5421e7c3f07a51a9a56f6b9f3327e4a911ba4142331 0x700013040408f0170d00716040580400602d0f0400004016040 4 = true ∧
    leafOk st [20,294,131,124,0] [148,296,145,468,350] co 144 145 0x8c1d53a60ff78b75a6caf83badb280b1e298e22484604a29e92ff97e86212398152db138c3ea411c4f143d3df3693b26b51eb68f041a937b8193e8af8f3285b9b91fb968d49077308a8fe91840360c1c2649cd551e880f60d111f51ffddfa2963dd06ef5a48cc34af63b85653cd199e0291758f85bb8e7c256a8170390d924eb4cb4915a77f98f650ef8d5198d9884dca69bea6ed34da8ff327c15863df6a7943523144b92a57b651b0dccd8fecb05a2828ddf581bed9e8177a2789cf5cfa58d1688cb2dfcfe79d86b6fec1962451cbbc8a27c5c701a46035dc3c443a2d1a417e083a119b6bcc3e90461689213a243cae9fa333115323be8e7159a9b0a3c7769acc512d808c666c2fc632b47801289686d22900b403d35d50ad36f8b7f3350cb2b039b4de2007488b292ef5d300cd7aad9b05e02ddc559ea011b37e2de3e7b4bf2ba35831cb33b80cfdd306c1bb63fb17f6a719a6d9c7c776d59f0e2688c0397d2c66feb5a844d573f8fea2e77c9cd534ee1c0521f1bafae54870d2d9e1f8c723d488bfae31bb1e629bfc52a0ada92fa0dc13ce2fbd1a59f18f4b5225ca92aa11c52df2a280bd8e11ee1eb53d06193c13f674cb5ad0ee16d84e74daf5f20b8aff9ff09a41800e7baec32ed5eaf6c5bea78f1506ca0f356a91d3305b1a3e78ca57f028af0879d3ee82711c8c3dc1 0x548015a60150e09058090060150f0900009016090 4 = true ∧
    leafOk st [294,131,124,0] [20,145,468,350] co 90 91 0x4fc6f74ead35bf246d3d6bb3bb462b3a367a7ac8feec94c0d1627554adbf111d83dd599614b37af91285b8be6ef1940864fcfa8fd5bff5c542769ee6616d8cc7e9949a4c27e8755685af296fd03046491bfb5dc1525c5d727edc8d31f293429b20038ca54686b06ae38cf7a9c9da19a0aa1d696eea975a0011316bb4475fbd88dc94b378ad38749a128d56839e0c3b9ed7002a1b6937f794b34f99f33383b7adb8ca548be055c19f503ab2f840241628ad49c68269f6c13b2dad38b6f5beb2a963adb57408d704da3cb906d15822509aabea863aa4ee29665e70b9e8f1e8a3e5c235a1808518473d4b382e8e8a6711224bc497267036873c5dd3178ff7042fe7aa77656b970a2d168cc087af4c8cd5c354d1c613d404b1a70ab3b1fadaf2625f7d44701ad8401d85946a3240155a0bb4b18844dd275201b8a66af7ae9e277e56edbcc01d3f74bf2864e68ee070786630a9104a3e1bbbcd3c5ec7ac6be091f3591e76e4954c92711dac92145366008ce02df554819bd4b21cf7ed74670ce21acb9b25bacd5b75936e7bd35fdc877682c3377892bc432748fa320f9db45b2a78fd90a2056b2aaecbb254172a9f994d196ac3696d5fe81d5c04bd45328082cf9a5 0xa370011005a0300c1205a0005a0201e1305a 4 = true ∧
    leafOk st [378,131,124,0] [294,350] co 14 14 0x3c18bc31db330801302e28d6ae14310fc28bba861c35f98ac3e2c3a2eacff2d92fe79fc5591b53ac9a9f460d9e568490a2100bff3191898ce0a957d40da332d09f260acbedc96c93e749a15c480213b16e4a68ab76f4c4c53f4731fcc5269cf65f2009cc7bc52a78162274020d650de677afcdadeaff53d744122a2a4e0545b6fd11969c7f4876b003776a40d36fa73a6ed441fce67a16768b6cc6d74e78f78bdade16043be0e34484180cc2d1c4b7f66f4bb59da86aa1a62f6212e4394c712477d04a68757b608583e81a1cff2a57584c385a0c6948343763aa16f9ec8680401fa5b12bbb7b62c408a4ad92783c93939d01c8aa407980034ed4895c9fd105da44f10e07000 0xe0000e0000e0000200002000021300e 4 = true ∧
    leafOk st [251,131,124,0] [378,294,350] co 48 41 0x1db8036b3561c96aa89713b15b57f85996e9624f5704e35c970a00ce39f7a7724769c8ad7645cf8983a10ab7d429c10f8f9ea90c54279499ae142f910b8ca96ba85f5f2d4e90f8b0af94d4f41ff6c02c1ddf7538118335c07a98c6f7e61d7781c8364d3578666af23b4ec6a44413e0de124634f9f08d91fd79ebb87324bb08a69cb0c1b4ecdffc9d540a9592f58a035824547357e1531ea22788f001909b51b9a49728782092f94be49600ca55d265553c944620430902f2c7f544d02459380ef4f743cd68244133fa2b1c9bad15445524d225399a8405bf01241917a18497b69796cd86c2e3c1362c271bae92b52f6f4b63571c12f5903684b73d50ab3f2a97b7fa5d118ff6c93472e1026438d2ff6c64afcaaa423a01555c8ec4d3d9af090022fa8d5329769cc7110bf8ca4fd8983f5ec1ace93688697acfaee9aef5e581aaf70e76038230717e52dafe8d94332476e5706c6222d34607bc404c9023dc11c91ef018998914c056f88f429ae1a9d959 0x3000030000080000800009000020c0300003016030 4 = true ∧
    leafOk st [394,131,124,0] [251,378,294,350] co 120 109 0x782221c8e9d12a264d5dbb9cf2745d6331c8728d4cb3ede00ea53d93b52c4c5614409242262e3f2b618dfd56a9dcb106117f6731a95967d8cf0140890d98b731a03969627c638ffdba8cab3f11044289c0f1327f6e15c0032c9308389f8b341b76f346e9c7cdb576d78f84de130dee739a15ad9607ad9574cbb0f861db08aab3da706eec525c7cff3d2b7f3a91910b44abfb48d9a2c0774a0c61507449704f9f6c311b69e4e2ec337625ad4ae5163e896099e7b8c4db306943524084a0bed7df353e71f0e4b70cd2f787c771bf711f45af24a1805263c7480ec4f25fae6142090c2232ce3c544c1c20ef3d96afd83c76aa398f272053a1ce2872fe24588f9f799ca4d06c5f812bb79f08c9e805d8bafe189a1befe0209fc4b7bd302c80a5909e5543d2090552bf1a7889df021327e13df5fd178a3527dca0e77c31bd355cec39aa5658ad1c8233d670b6feea54ac148b144e41825aa73384c7864f10e5a25dcee510a63436f600590e9bf66ba65707696af98197b5537c130a222f51ac0927916efdf158e6787e5cf3ebcc25742b24bec66af98003d9bb61fe9cdf38f81addf1a4a9919741376b2f85895224f5d16d9c6fd6d9e1bf6049820521edb5618634b2712bc950540b0803510393dfd32614850 0x90000e1f0093b0090e02c0c078000780c07809078 4 = true ∧
    leafOk st [131,124,0] [394,251,378,294,350] co 240 241 0x2ef5e20a43d592a5880c52bd03c7dc5476c148b6e8edce445bd6b2c90ea3c8faf45c163c1c601e75cd66d7aeb50c0b008fd0772060d5d4b1719876ec73332c2e0902ea91b7ec65e9f7129346d54bb1a6dc86baa4029fc78b08d4a963e650f76aa8a4623d75791a3419653a502ae7bd8fa05d600c8eb2d1ae5d00f971d3a756e621d7d7c4908d8b100ab1562803729b32296b6ecaee8396545b305b68c9c86e4189c9127f2adb84b018c22c6c0d21767471e67969700c7d7b9127bc4297593c8d45d57465486fea82932d60ff439b1c955580feba9703d0fd2c8592fa10b832d0d19d69de981f34a3963f141904705935c116ce5460840046a09d5efa81f72465180b6ad55c943a69541e12c8939247dead9a7528b78e3bdb4ab5fedd4b1a0bad0a88ac8b56fcdae94e5349149ae16f61b98a2b2783caf325bca55254141719a54aba6a0c183b98eb658c96a7a7768bc1fe924f9a6530e3de4a443727293666a6d668f1a073fbff4152a416cf8a803ea42c2648cfec711b9811586bb25e5581ec8cbbcfbe172171b1d303af202a78842f0de464d28200aa3f1dab9e9e2d9b2b2ff1fab1edc229dd8b32d4f27522717044302e909b4f11c95169d32dd52c29ccda36ba522134c1966117d067c43ea94919c71b549a1b9a3724361ebf7c271e2826acce4a468b572f409b31e775f558e9a496f6f475130f61f06cdd405ca441bf7b883021c11e2fbee2c881e6853d4f838435206378622eecfcb4eb998fabd4939d 0x14000130000b780150c0f0000f002001130f0 4 = true ∧
    leafOk st [392,418,146,144,63,20,271,294,124,0] [131,350] co 4 5 0x1ab2222aed9d4063e504f7007ec0bc8848a45a4a2da8084f95f9cdfb5e581cfd1f5aa7c07e382f3c83fbc1d9bf0c7fe4ed5a8b9822f1774bc87d8bc1476aa2b44343f7a51863a1a3dd49ffd783b726552461e93920817208df89afae7196ad1c0e0ef0211f8996113c72017efee785f70c24963449bba6dbc6df2f63026225a33c4124c6855239bff4ad917f49e062777ac7c41b7f3dd087249c0569c64c5630 0x400004000010000400001090049c0041b004390041d004000041700416004 4 = true ∧
    leafOk st [418,146,144,63,20,271,294,124,0] [392,131,350] co 6 7 0xe276a47d9221b55e9deb1e093200cd6f1226f5da038847c374225c936be45ec013a0a431f9f9f431d558a460af9b32ef128edf3d72a5bdf041e4b90ff0fa5ff6bd8074b49a86357d54148c4e935c8bcb17eaf2874db7a0fa26db8bd29918532d26c8dd0f8653a6ec7c1cb92bea202d1a6ac86dfdc993b9c709dc0cc23848ac834ae15e3d9ebdab0e32e3522e73873ff55ed59c29f2ad006a46175f6215f0482d868cb535060ced66db79e04658192d2c2b260f9f8ae4660ff8966a6ef31e61550c 0x100001000010a0060c0069c0061500105006390061d006000061700616006 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g7 : leafOk st [146,144,63,20,271,294,124,0] [418,131,350] co 18 19 0x1374baf3aa2943f370d4bf50b9162cbe7e3223ed5c46e87c4b489667cd12854a27af25abec7ea945ad42969bea4e8c4e4e39600f910ddafe4d5b8a99cd18a91e2db4a401af84c8f79daaf261ba8e2692b755249d11c5542c188ac8bc0aae28c2d1c4fa3df696fd837cf45b55b94774799674bd1241dc45e41b88dff086d41c5ba606781d336aa5796ba29b49e277fceaef0a04fc807b80f178770746693a847d018d1309ebdc99c5dfece3a41661e56528f5cb0ec68f79cce3be18897ff79c19c1defb6c84d03a79bb129ab69032879f48978b7ff54a2009628242b0eb6bacb3f754abb102223118b8e8d04ebde4cbc2268ab74f9183f2ea60ecb0219548bba9b19cf73640f4e3e31011e020eabb35339850e19fcf29814c2083a16c248b0caeeb5d085a1 0x1200003000030000c990121b012390121d012000121701216012 4 = true ∧
    leafOk st [144,63,20,271,294,124,0] [146,131,350] co 6 7 0xe7cfbcb39da885e4341980497940661adb4fe321de10ac99a43ff6995ff4ab6f569830c0260f824675ba9e4eab4e90e435b02405bea708731fdd018b7f9d11876c0fd4f0612f14764d311d46325b11c454a7fa269b90cf0de51a7bc7d98a0a736c11afef69041534ae2b93778332cfea08b5d93d89cc5bee5c8b7d05d103953def71d0dce5368c785fa94000bbef2b339699695e15f8ce9f82001e42e7eff547a742e2f423749775741e75fbab06fb6bacaa6a6ee1e5f67d948feb95c1e6d20809 0x10000379001040061b006390061d006000061700616006 4 = true ∧
    leafOk st [63,20,271,294,124,0] [144,131,350] co 15 16 0xf0000942a374400200000b00b00000940f010045aa4000106000a000b3c102100007000b0100800140f01002800200004b2d12b1029010040059a0001e1001014002bb2c1000020101000000000000500000000000005208000f00000040e0000000000000210202000a000e000f000000000055300501000202c20081001000c02b12130211e0000008070080004000155066040000729080000041040094010000000000700060010000230000021a09170000000002a101d00000000f0b040800e810000e1a7200000041507004110000000000200d1060000004519010000008000d020d02d020000000901ad00000000107000000e0033300090040f008000000000010007800f0000f00f00000000000 0xd0000a00006770010800f1b00f5700f0000f0000200001000051400f1600f 4 = true ∧
    leafOk st [20,271,294,124,0] [63,131,350] co 144 145 0x1eb26051e090db595536c9a38e2482b8c685d0da7eaf214fad2e203e7f7b81b98313f03b4aac47283d2e81a2a19b6787ceaf2e97a47ec5c4c64161dab1b1b16adde626d03b43522b1f3521dfc7d1bf94626c05e7715ba183b535225f79895477f6a85e93a6d2bd5b8e45a96e4f39e1831c3ad66bf49c88103c313e12162a282e1ed972f0bb0cd1236f9e3e0df437eb68eeb614723af075b33edfb1485d3139ae692281de65fb20a2259da17b3a6acf1d22471e994457a28caeb15341b0d5b109295b378d4f41cd88713fad047a53760a5254b7ff35cf198e5d176d264a3db72fbb38d0b5e7b4e8a4a76ae58c66fc39c76b639f47957fe91ced2bfe903cb6a22a5f551a239fe3a29f19271c95cb3342ade232f6cd8ccb86e52700aa28abb33728f6456688e1ad03f521287cda28c30ec271ef34792d2e6e101539ec0d363bbf1f18c0712d46e292cbb42517d4f47cb4a9d655261ba62115c0599661fa77d0899137dc661e7e59bd5b3e750f787a07a47c4267674d0e6937dc4e72b82a3b8aaf10bab27869daf2cf10a15e94a861f64903ecd3a116dd2789a74f8c12c974892028a15972fe1bf92b9966bce14e17c31d3c8e1b4575a850777efdb5cb30ab61ff8d259affcf8e4e6658e95e699823f533b51ca15928b35bffd3c33be919beccabd6751ef3480c279536ca6129057281 0x9057090000900000e0000700021000071309016090 4 = true ∧
    leafOk st [271,294,124,0] [20,131,350] co 80 81 0x785546499c0b776d1f3689a26249d0a4061efd41670ade94f221b1fea307623ed38d6819328f96e69761973c86308199116047218ac4c56ae5ed4077a0e2f6bbcc05fbc8ceccc05716cefa21c5d80d2003e7e6a4a637ede964a4099dca8e0ba938e36800de077d130622e54ccc44b9b700b8dfca6104087ddb4e49891c82aee530fbc44f7cc51efa88eedcf1c3c8fa61fa058c6f5f67eba6a52ed5e211b7890f67313bbdfa0a4c32a87530733a2fce141d99ee20b46281c7e2bc180128d0f3b7230ae80d00793be7f70aed5b822a3b2901d59419a947b82f1bdddac9e17f87ed3be6a7c87a1ad225693edea52f53b7dee97439840f1633bc3dd85fac15308dc787c1a4877b842a0380c08a6e070bd42578521df437495183736b838976cdcc2826d12b6680c11c63d619c5e17130e8126deec4341cd7942664b078df37d0039b27106cad29d7498fe8d9743ac8f8d01e6731ee1fbfd123d7abd15fc8125250b047276685810625bb6732b6874708f3e805bbf0e501f58c107e9fec50a37187fec08211cb1fc5da6e90cb20bac90ea52069d613800cacff5a316b1c1e347ac095e1ec566838d648ab3ac58288610fbffce1eb216f 0x50000500000c0000600018000031305016050 4 = true ∧
    leafOk st [294,124,0] [271,131,350] co 22 23 0x34e8588da1fec2c5514b48a0b7d71df05791005b78a4c9d75304a183d1445a27aba9742af85636984196dc596a2d5f0461638672c8a1626807029bcc313961da8593466590ade191a325c98b042889d2ad4a23a71ff01c3ffac979a5c1712261180dee23cd4f276170f55f35330877a6f3a3005edf2f6e976f6ce074dde525a1d66d856b1951bd450b0348e317c5c9d9aaaedab7885bcb9ceceeb3a35651c9a63124a8a0036975aed1be752aca9463c033eac4322d00fced3ac556ab77db9f52156a92fd918360bbc9dd830d1cddc3485df02ef3a2ab45150617a42276a2707af8dcd3c31f0b5d6b2bc2a41ab4818ae93b8287469a9a934b53a4f5f80f6401e744380e9a848281912955d37f9f6fc91842f9bb150c4dd61fb01fbdb7feb0e2d23c1a22639ee747119b2c7b42777fbab8561d599acf754 0x40000200008080161701616016 4 = true ∧
    leafOk st [268,124,0] [294,131,350] co 100 101 0x1295d4dfaa420272005f6edcb03f960d2f04d625c4ec04dd0fc6a70e3fd24709ba093bd9244b3ffa8ec270779e3ebdc69119ca7b3fbcc8bd25e30250a04355148ddf0e8760427ae779b20eeb3a6c08b2285f4e8aa655a234a0547fc71949383d2e41bbf5904f8439dcb3da9dd231cc380d06d883504ffc849f2b31efb1ee918fbca25c22bc649a83d0237b64e7379fa2deea1b7c489c5f6689998a1ee4f90c10b1f5d5f8b9c681893e4c0a776791e4c99bebca26f987da1fec54abd59ef1da6128fc82ab41a18c8dc9c5ee9501a58b898e1822c28b59275c769e0a73879ac726b500592f80b6fae3c2940efd4e96d8ca64ccf57a056948e61602cfe59d961656e34b4dd657d76537f53e9549fdda18765b62e0e7e03f97beb70f1c7830b4c93514bbb0c717f144bb5e57f37f9c46701ec310744b3ca015affd80518ced8db9b3b1f77235ed50917f002843223525d082613a4f45ec60163bf3064c1cff788d3fe36a42d8ad3c5e49cc1a8c8183ed9303b3979018b645b5eadbdf25644e80fe44870e29cee768051a1377c60f5ebc5cfd5c0ccb7523922f98e1db2f791cfac5a23f61a0e96cb708144d4cab0ddd6d2be354aae1e182e910b70694b9591b48e60c72ea090cd8416e991868 0x640000e00009000093e06416064 4 = true ∧
    leafOk st [380,246,124,0] [268,294,131,350] co 37 38 0xfd0180aef2f454fa4910426af0395829f54fe00e75e2e60a27ecfaffa892c6391ba4cfd4cf7c409c6a0294e70d427786a98c3c52a2a5239406aa9412dde58a4cd6ac5ba62e87c9450f5d97ce9fab2e7a61f7264ddf541119f34aac9aa74f989157fee2091fb7a0b6a140b4b2fec68bddb4f79fdb2aad863a14c042acb2676183c5f6ebcc32c9eb3b9718613625b7a3588f17ea234d9dc235bcb66f4e8bc6f282f36fd53631f2861f624c74529b4be08b48b6a354747a399a027dc787a261da437c554a6a99facc53327a8e614f21e662010dd7b9955474e34d8bb677a3956a6ca552742faf0506084ede119abf88dc6979707c30d1710d79ca51ed1f0d00f0de8eb9569d00ffa8f27a2d4038e138b7cef81c7b4ccc919735b145cfcd07115a1976d1408d04796d2859565855906d13fd67db754f6e9a4768e50787a44f5fe48a5f64702b24424afb25d17281ee21b0d671ac23a994a27c2f91c896be69f72c587656a9a76c58c400 0x25000250000700007e902516025 4 = true ∧
    leafOk st [223,246,124,0] [380,268,294,131,350] co 18 19 0x3c16e149afb4505cc621f04c6f4dfe9a601dc4036fc3091db39c302afb26594a9cc7baedc89c865bcbef92a8b491ef144964ecd92ee909cc9a97886c6da507a29cac24f12b989b5872390ddce5dda8886dc781b2009a9c200f6192b93fc347d00c91e94c3b3dcfda22a46bddaba35215432deca91045143f22f74ff9899cc7082244acff954f5af6464484aea1ae9f6ea6fa29bf4606ac6de0807e6dd5618544b8eddc4b5142f585f8eb778f0b1a350c270fe37a95b23b0034adc067205d1e4f332e0f33cf9bba2f6043d98531fd6a83a9c36bee94413ee39a169b00c51cb2d7548e114ac699e291533e5359a46c1f792c5dd0933246603e97ffced21d408de1887a868ca7a3150f36dd006d2e4852ce653494cf0c26cd632765e43a50d5c7053a8f4195 0x1200003000022d01201010c80012001216012 4 = true ∧
    leafOk st [99,246,124,0] [223,380,268,294,131,350] co 9 10 0x1f1d410e2de9766f22a55c97acae0fd03221e577f10d2331b0b0c31fd6e55fe84d6803891d9cb32258482901700108d1ad5c4e4bfc3064ef22ef98fc84eadd7b2ef63f450fc550e8af726282e018456e4bfd36afc128be0fff1ca750357891f40b2eef98c7004e72a48ce8d9b863209b89fa05c0b833486a8d3c1f4cf3cd6293bc8032f54dd3e495248e79816c4ca5baabcf4bd54d0eab32cac331b7a82efe974183f6473c64e9266e8cdab656d09a87b45c481eac8b2b09028188aeb9263568a5f54e4b718eff9a55279f723ea6808689000439e99a90924a9712f28721a13d0210cf800 0x90000900002000014f00901008c00022800916009 4 = true ∧
    leafOk st [139,277,395,144,184,246,124,0] [99,223,380,268,294,131,350] co 38 39 0x269c382bd4164c37e9d68e900ca9e1bc4b09437bae32e085120f254fdebf1e264cc92b7570bff27162e2bc470526d35117e4fc031eba2954940d86c94b439e3d1e9adeba06d632e8f3d1e948b8a291dba920fba29177896463c7ac2272007d42515fc5869f3881b8a41a2543d49863362330f253a9d1135f6d0cb3eecea5e93f442aa405ec1027e6e6c6525a42f7befca00e2592b04830a814ea80c0bf477c0000d0a51911e403ee02cafab258bdee6ce350ede7cd4a4d183e9cf1c8bdfa9b57baf7b70cdcffe63169375a4c9961ff7df7d6c25267c74547b4e2b8f4159ca567e7502265defee406ced1ab1684e0c2e563271b8a8b3a7b68725fd88845dc3c853efedef1dea0899da27b3bf50ddd5d14b8f0c5df57e04e59a62f56e4f32dab48a0042550ecd2bc5fba0096589c553d65cf78856e58c5641f679be5472788352276825a666142f6ee6a94c5482fb7e9104e4ddc6e7e8a24a695f274a0fffa2bdf822e289a4b4f86abc327bf6 0x260000600020000060001b0000232026010265401c070072d02601013b202636026030050f0260002601026 4 = true ∧
    leafOk st [277,395,144,184,246,124,0] [139,99,223,380,268,294,131,350] co 26 27 0x24fc262c21ddd694dbf8af2faef714958ab4cd0e48d37dda9af84fa246cacb232ba7f04c90283833c55b0c7f2f20cfbc5345e8d83a23b146642367f531b7778d6131812fe36e281b8d94f11541b4f6082e9617757b207c29b4fffd0bb16a007cfb64705d569e2c66d39c9736a0f5d755e232380017d11ae07ee98f922e741874f4b32c772697766e547f4a812c3ada1fd837c66a24968c09a7ea16c35a1506627563c142bf771bd25993486f5b8f780f989a2d5794c24329c8bc0e70bfa4fa4b5a4e93d3b023f027a4ce9a053633119117dbd3f350797e64654b0674b7468d741d7bf59feedd1766a5848978b4cf913f416f60e76261e0a661e812c67c4b080482a718f858ea77d62717fd7edd02cc3c4ffac43a41ed0926162c05fb3c183aa84ae10063ec56c940c89f61834d0d2118f8eb90c74cbebe1a0f984d474951d82ac99a0837e7f07 0x500006000043b01a010065c0092d01a0100750007160054a01a3601a1301a0001a0101a 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g8 : leafOk st [395,144,184,246,124,0] [277,99,223,380,268,294,131,350] co 37 38 0x79fa78069d98301b13a77c8286b6231f9e9467ac09f78a0bdaeeef3aff44279111b70d19d216b82d8ef40ea21d973414a21b8e741ccc24058f3fab75dbe996a56a7f243d5f47ceb65598dcaa632824a23ecfa7db97072e9075fc9381bc48737ca9609984add890b7d79b16ef3678260c0a7927f2d0f3eae03e5ebda82b796db5ef831ce240bed3b444fd24401363d33a8aca3cdd5efc4ec569c7d37a5999f1554479b3819cd4fabb2c9de07570d8a1f0adf39259f0734ae3e9c8d2d2a1be382c388581e52195b76eed69e59232509727a9d5128f93cbfe677583aa4cf10f4c0d8d955dacfa2a4c97d69b3ba6dc9c4f9ca2bee25dac4286954f7716ad88721fd8027e4ab76463bcd420bdec1adaf2d9e05f3f34f376c52b27656ae5fb4531ee54b0fd9979af627aef8bb88ee26e06b082310f84c2053592e2b7da5c9cf65d4c30ab5176a1d0ac89711779e8f254a37d7e554785c281844db5f6d31519467666174c2c95dabb2af7800 0x600003000061a0250100f54021350250101cb2025360251402501025 4 = true ∧
    leafOk st [144,184,246,124,0] [395,99,223,380,268,294,131,350] co 16 17 0x7e8c490f16223b3a99b48e96d234b20db6678a7dfaba52090234d85abe8c46db817c0e5408bfbe34e1b37150fd8c28db1ef852296c04b9a4165da2c1749e71da7ef60545e1bd377a6da28387a18291f999db6687bc67f7dc682951fcb54ee176787ebd4d7ad6b7360b642b4e0d64cc54b49a9b5485b262b14e9b80c57067f0f79754c86522b3aca845245cfee4be11a12695153f23f7e0b7f5e18372842f478f99231e19737c1f6c0531b6c9395e2e9218f8eba28dd9bf597605b8b857f518045d61a5dc139c4cbd5629cbe59a0c1e1bf0c5e7594b8b8dc8d4c9319ce74bf02fa475df2f19d7c338b4bf1bea9aae311e553913bd48f39c7c780ce0a22bc66cb671a75314d0159f206b2930f2a490c1a633d0e0b4be810c68c 0x100000400004540053501001008b20103601016010 4 = true ∧
    leafOk st [184,246,124,0] [144,99,223,380,268,294,131,350] co 48 49 0x1dfeb239f78e1d09f43f27c4f8c69f6854318b46dbf6dc678a5d2dd4c44b8eb045e84976d5e3d7ab7dae5827676545cc761ec7575fd1fb74688c474df3822c40a774a15a0ba3febb435957d6d612891202085b61c9b29f1d1f582583141377e37157050873bd59ac87285654dbdad2f0494c306b0bf2bb2b5aeb6344233ff12da2ec289f0af1a5364dbe7c11952e48f13bccddc9ac64d5f2ac8cea93c9798f4c7bd780e85dbba21e9ac6d0bae452914bf625869ef72bdf5d06a206c35bc2ec4190d06c94ec0674d8d44f41be5c26af4ea7eadbd9f374996d377b76969583cea6e29fbc57e6a0d146891c5462633ec4bf7e166423fadf3dfe5d51aeec2170d5a3fbe194763c4e544ffbc8cb83405c660e57ba8074dad515843a2e60d09ad0d5a318d0603409509147522d7310bec0c135c1a769c8757e20d03e61b861903d80250a1ea09aae9f7334a33068b5976ee81852d85586dedca7bef0a82c558067fa608c2d7b660a99d037c701f00a1e8fd7b4b8e6fefd228627c196a95cecc91c1e25121d 0x8060308c03001025c00082803016030 4 = true ∧
    leafOk st [246,124,0] [184,99,223,380,268,294,131,350] co 720 721 0x3856e3d528e54bb7e760d026dc8084593b9af1f694518eafcd08fb6d4a8676f6a5df13f215f7592c69995bc0bfd7978fcb6ee22179cd683f0e17354979cfee30421af8fc2e615c1b98f819e6146d9c923edd759c1ff969c4ccc01a52e4154713cd489d0d8be5a30ee86f045cad8348841df95db8033bf926472a8f58e08b8afc1bc89c4fe5150c6e2bc731495817a67af00a1cb7459c6041596802a92bc1208f40a46212399e922f43ce87f8c3231a7b6a823a8566f2021842a42be528ad8636ccec042fcb25d99ccda775f960d7dce95c2e99b1fe4f72c9b27d13870d6775d346f3d2f33ab861a448e95f393d3d81553245aee55b291b1f9aa7352d51d21a4ec20c08bcbf612e0cd9fb509719c2b046d74a847319252ec4c83696d5535fa80b260dc60dbb8c1da1129b631113fe89e8d37b0b5b63e16f6267de14bc14208306ce2b072fafba1478d26a15abf4cacdde451214228134a2bf97171c4ccc0b9e8974f5cfe7d6d1067b06b6fa3163f23d54240c7b8b51056e4bac8b0c132396a557629d7c336f397e478bf7b53c884881ecb310a1b01cc4a4efe68c8ad08c40efd7a3ca6991629bb9b2559f7b700a84f192dd1b70d300ee8824b15edb2069ef98d3ac2980bad1363b02b7ca87c00245d37edd2ce8db44f6ad6202e71beb54f7caf6ccdee519686490a0f26ca48eebb3cc83fd1593a3c0aa6b216226d92637d937b711a258e75656e48a9dc438fc8d8f923204ccec16328cafb23284f51197f2f69778cc8c5bee506547a2433a675ba78f445d33fea0e5cee21cc88cd63a83cd32f87bd68d884130741b10ef8f41aa77efd6831ce63684b2a9a73f299f852762b588c72867c1b63d87bcd83f45fc1349526b141dbc75288dbd7ffdc2e5576c5eccd9894c96d18a9c7e5e929d58f89 0x120004a00025782d001261e92d0162d0 4 = true ∧
    leafOk st [124,0] [246,268,294,131,350] co 30 31 0x59b07c736f2a6526651431895ad5015a25bef4dd3a89f2215e2f55e4369a89427f63c73bb1740509301d4d73263e07f4e99108cc77009e43276a5521b57d92e15ae76b783135b64c64131675d7b9e9d1a3332baf469bc3e2dbc987d895b13990617c13df0094c59fed3f08ff9c44c7821f0ad71aecb75c26f434fb0ffef7455c28c66d10a704d59b63feb7c29a995671ddb98d5eb8a5c43d12ad4d49c05b0bdca384fdf6a2e924e535340a7641b2deb5ad4ffb89628fca9edc209c9d247b51cc3d105895606a5ce82bda4361b55d2d4f72a87477dda09095e3b388eeed85445e09876bce3d5a81f654bf346af9ea1c5b6f66f51f2e30c4c8237d25a3559647d680cf7c7c068fc3c9fa364cf9b7fd028e9499f9b6887ff34bdf4ffa095a8c745635fd8021d99af8152c4061905b2863df7bd15cde676efe4450a6240fb6ebb359ceb412daa112b88f9d5865385de783702772b142 0x2030040f01e1601e 4 = true ∧
    leafOk st [473,416,401,82,144,0] [124,350] co 34 35 0xa522f422f8252d893faab3241aec5e570f711c39be34a40275bc078f30df891f3ef7821572ed56325beb547cd50854aa13d6845515211de4d3285a4866a05fefd9f7ef85cdc46017d936afe7f2cf826ab56b2e56ae919a04e55618bbb9520e1801a371a35aedb5a100c597aa24e762947dca7b881b97b8e8ab9e7d69a32560ff5a18968f641aec30d81380d3eb2c2e3a72c0b96d5168ba11e2d022cd9895e1501334c5d6b76f76d3508873863d9c4f9101cd73b4b495d4464427c196cc79dcf3853dcdee77c644d7d26cbea87e0efe47e26dffa9dc4e4746984c917c14591bfe610361e9fa3ce8805c8486427a452b101974536d1a06a2d1eaab1f299cc4fc5a3d15b4ec461dc3218930ecd5e2a65a645ac1454dc08fd3bfe607b51296a2161975a8aa587c683cd62a603b57d3841bf74a72b13492f80140316904fc8f55d289ce0695b3dd93796d72c89b4e981ed864a2d7b3d9e263d12933b848e01a74612f5 0x22000220000300011000110000a0000b0600151022000220e0220300d49022 4 = true ∧
    leafOk st [416,401,82,144,0] [473,124,350] co 4 5 0x1004a7ac951f116a4a98c8ddbb44ab8da72b898014875412337564ff40e863e2f58511da46949e4b531240d26ff6d86de48052e4bf49f26de90c40de5aa9810db54303d395696f6b3436aed3db03d67eb6553dc90331dabce64ea27b4841ec03d5dd68f1d8a0b94b98da6c12362eb6930825ab93c6a45a4aa358a74dd223f654be37522f090f141c9a44a2a2cf6425b20a3e0e267b4ba4476ec4e711abd39d94 0x402002010010600151004000040e0044d004 4 = true ∧
    leafOk st [401,82,144,0] [416,124,350] co 100 101 0x8292ec7abde1ac08ed829fd8ef43305c745c1e10704d7cfebdc60c63e54a65b3731a82bab1ceacb3e4be1d8d1b9ea3d555bafe31fda1ef9abd4e417617915555c26844757f0744bc5beae21461584009ab11656f6a0c763d4346e3d6e75aebcb4be5b04ea6e707a9d4a506e194b0991555814bd32f1da200339f12c133471a887433bc472e8c298564f4426cb75da9555712df3313f758d749288ade6eea647b07d005526fae49db181a0f108dbe035da7b11881319ccf3fd5e12b11af78e7b20585188020b71be40d1e44a8f762eb5b3d9998005d1eb2f46d4159b0aece5ac381e99227cc3867da77dd472563558dd8d06b925c0421bce3798c77b42e979a6189887393972dc714e25923c55731f78de3c7f34601623d1cd8aea5c3dfa49e49109e0bcce4578825585e6da8c15a9393b3ffd75cebe817e627a129776d524ac688c706fa3d6fa231ea2b6abc984c0f420333a0741fc925ffff53ad85eb0cb92464a2f10c3f0471aa1201e0bfec078cdeab7d800ae7de4c9c3cac2a7175dcc5949d572e2dbe3f46efbd981dea54458d79f1d4e0150792f0c6559eab0cf247fcf23931946493f802dd6b17cfe79d837ebfe35dc9e6fd8699d273bb21b7ffacffd26222a5181c166b94be5 0x64000640001d0000e0000f08039020640301e49064 4 = true ∧
    leafOk st [251,82,144,0] [401,124,350] co 23 24 0x12b2c4a30445d2b7a11fe74bf72115a0423c0a37e545594fb20d5363a63c0f76af1085e6d5dff940c95402b04924b1f89178d38c234c3562a892fbe09e960672095365c95ffce957fd1de1c46084ef6fa8ec6f269a0a1f4cbf76ac07c92325e206b0764e189e78b246a254a7b2c8ff1ffd7090cdebcefde3c637cecb8e56349395da8af8a39256f736a79c786935e042a3ff24916a514a14941c5fdb394682675768b6e0ef63fdbc4698b89c2c814f5fd44a96c2446622ddb03c1a5a5f7a9b18cd363c04be3cf1cb89c637c590a8cc0d675075073a1fee67bd8800a811146b887e111be7bf8e70685cdc7fca4d0fbfadf62c50419a9df8fe43ba9485ad010306cf8d8ee11ad483ce032a37f760e80a944d79b5263804b2e0313bacc082d5fa4ff5424a03f9d18d5650cd2f674e9dd61b1bd0748c36442e700000000 0x2000060000e000081c0170e017030052001728017 4 = true ∧
    leafOk st [148,309,82,144,0] [251,401,124,350] co 15 16 0x2d0092200d006000760014d10113051200410120909004000990409a090dd0014100000d0022400020000201002504010070701020703400008900058702221d00e0b2a300001c20d0001d0000006000200030c20f0000209000000002020900000000062002001000f0008000fc000000d00d02000040000d02000b2004000d02c0200b0270020900003620270d0008020000000800001200000001100200069006000f0b04ba00011000000000000000000c1008000d00d00006009601010e000010c10d02000000d000000200202207000090000000000000000100020001000000b02602040000e000000002b20c25604b002012cb300803004001120100200000c3000bc20a1f0011d00d20000000000 0xf0000f0000100001000010000100001860075200f0b0010200f4d00f 4 = true ∧
    leafOk st [309,82,144,0] [148,251,401,124,350] co 17 18 0x1e8a357b31f0b204dad136b578bbbe627bdcac5b090a4f87c197a60d1dbda51ed1827eab2653cfa463397d689e23b7b3ab8ad9a8ae4b0c1f75984aac829659a3d724f5a6b869c69db6b33df0438f2ef8dc63ace0d59744d492c948f241793e1d215bc2dedd6b2f5dfcd27e76a070dbb5b58aa2777a0333cc5a1812fcae44eead822b90d82dde2fcaa78ee9687cafd91764f9236a08f230b93da95620a3dc480c803b342e52ddf17579beb33e3c5b88e5a1028565bf95dabd63e42a5aa1a824fa289b4b53551f14578e63e28cd302df0d1141f1ddd3ad8e636bd07ba6b0f04985992671541dc9f779b1d0941497cde5debdabaacbf174317a95284b2e21fc8150b1d13cda3ed0db3913243107b205f1f1307e9ef1fad336869671c54d2b800 0x80f003030118b003520110b00e020114d011 4 = true ∧
    leafOk st [82,144,0] [309,251,401,124,350] co 360 325 0x364dc8d30a95d1d5deaaf7a53b32d7bbef322bccd0a2b9c084fb73c6de407f17f4536b1597785d8c5712ecf9ad1bf1fde58cbb04458af9b1705925fc92597046823e1b49b9face5bc828d2b48d18822e0cd7a0bd2c474c8233aca0764d0052c5f126df4cea7b00c27efeb913f8d2eb87e652e9ce86bd4aabd61dbd93defe5255dd42837fde0e7b2dd6926f3f142ae84053d2c0b7a0bb52a716eeccedb4b13f87db46d87b20ba55f9c5b73c49570266e18c3d0961168acca8ac96112a5baf99f86b9d5cc02416c818cd51ab2c2e36f562a93528e65f2d73d017f5648306bac2e0f959701671a96d20638302c687eaa2f6f0d2495d81fece1dee73324ea6829634956746c35701b25f7351979e36a781f798a792fb09484aa6a87f0a804b8789fdfc2d796daf2410b86df333f83fde2d6b87fa13c4159b923feaae99ef3946c467f01769db8729de48ea3b18b2d5f3f2580a4d3052e4ba026edf9a4476e86795e180ab63a3469c48998f6719a5b77fc8680fdb9e58352e5269865084a8e958768dd3a4222467e2cc959ea15810ed50ca591e070c2caf39a627e0a00d39f520477aab28ab088c854b980610796ab474bc270e980e6afc05beaf25e4622706522923710e28a0c4ec67105eee576c5e5adbe4194046c5bb302462160705d7b5a4c17e521f3509d33c374a4bdef7439d929d512b864bc0362343a474d193c8b69afb82db064e35dafbb93ec2e2ee4eb8e3b565e9276daeb28cf8d2cae949c7ae747003853fc45d5e3d693121eede46c84695bec481747daea4937c0eaec627874 0x1a000011b00d06010db1680b00b021680304749168 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g9 : leafOk st [416,248,401,63,144,0] [82,124,350] co 22 23 0xa59472ca0deee7c6a1a7f6becb3adf0621f552c33858f5f2356b928ca8c60671d622527c8876e63bf8d96ccf3b8679e6f10bc631763ae3881611b6f5a2196ad1f658de96f00022ccbb4844304680f61e988763e669caa05da352b46801526b20ddecdf2e7da96740a9731153e35360d60d291cb18cd1f2c00e5cc2525f0826f6d7be7d44da723161302c31c6ff59129e74809b519ce0233e3a6dec17fdaaac34236f931b912b6fcbcdbdef8f1a9d793bddfe6223f2670e883859a09ee0570bb2e78cd891446362dfacfa63a3f09d080e0fb859061fea1a49060a7fefcf5a3084db2605bfb2edb3cc8137def9513091c450be4c00b5efa94a44b3a8b999fa411e61f1cdff39201cf5240d9751c6c7fed698370d334118b3d48dfed1316b028a7d3cc86a158d9336dba008a143629e4d6da8ac5765ed1d8 0x1600009000090000400001010161701603004410160f0164d016 4 = true ∧
    leafOk st [248,401,63,144,0] [416,82,124,350] co 6 7 0x5c6b9aa8fa794496350f07202862c18ce3cfae8ede6d867d0bdbeedefefdeea4da5831e62ff4247848e59d6ad0274ad4069f30d02e00cd8efc25c21f46b5149e0c0c2e340418ceb25f116d00926d87fd07b5535346dd659f83aef335c6802b99786f44a0489d155c7e51e2828bed76ce04d13ec846315f4291e8074fa31c0fcb66216291df886c0d946ef9d08b640c1457e1e1db27b961459111268f5fe4335841a256a012372bea1ccca26b44e03ca1c5dad6afc24b2c629766b16a8fb94bcf7e 0x608006010031b006450060f0064d006 4 = true ∧
    leafOk st [401,63,144,0] [248,82,124,350] co 22 23 0x5cf76c0ea420f2310da38a1a9bda141a487c37b4f99b5f25db99ed1b5b22625c027399b870619327a59ecaeb7dff1e8006bf1284892e3e96d2c4e35478a4c898e9e488bd0e423fd4fa81792fb62a247b8a9337939cf3f353ad4a5a2b433b2cc9ef9d5c3155a437a3ee803cc61bea82f6269a226fa7b43cc1f7b13deb0161652275349e7519b38076d58bdf255fc79f8ecc384f5db482302736a0f719755a79d7ff057a079cd90fdc5ede3b4d8fd388f019e5273cf4e2b0c8dd630a4aead4c06c066980c80b16199eedcba92b92379a8708ec1063ab836805683b3749dbb46681d8e799d7ca8d2485a89227cd9f2dceeda5959ca2eccb9b9e716346ed8fd23ecfacad3abe358509ab79695c1834bc60a744fd02b440dc89f0d9f48000eb1fd37f5515fb1c0b225d3991719448e38487cebd70dd75cd4ff 0x160000900002430160f0164d016 4 = true ∧
    leafOk st [408,63,144,0] [401,82,124,350] co 37 38 0x10453e692b732572cb9e635205345afdce373b28e4ba890eaa41fa807f36564b8842cc180ec1e7f7a45ae09125c6f5b20e47677353e68fb00638ed9aa646ed95c90a8eb34ab58b1f8322ec735ec504cbdbd2911e9cfee7233f05f56a04bfeda3f033e26aec7618f8229af179833cb32a251a09ee820ec9c34a9bebcdedd359d583d981f598445044a5b185301947782c1099a6bc644b9c8a4708e21fa9af6ca6a36e9e33f74c0d6b129cf7c19c0ec1722806041690fffd3a275a4bbb84eaf760497a40bf7d1f19b6111248f4c555057a9dbd27379f9247336a8470caf0209251a21640587b8ed728d9f380943447b4e51e7ac34fcef294f5be1c29e2ba8a3689b5cc52e7ba94a6c187bc391a5f5e15020af4ec6bea4937943afd95d54d47783989a8ac45a771779cb10127fc40e40dcebbc832aebc99abf613e2e94b037d351b0457caf34864744ebaeebeb25a62447abfa920025279e663da0dee12c5d045d9b4a6e89e448792e000 0x25000020000300005000030000f0000d00025550250300149025 4 = true ∧
    leafOk st [63,144,0] [408,401,82,124,350] co 300 286 0xa4130e35dfe99ccd4d17b56906156097e97475df48fa0d2dcbc2a3e03511e2b65a5f28cc46dce2c7bda46e8a8648d889c568ba811b3be317c1e3af366e1a5545c21bbac2f475c2811d2c9a254a664c7d46ceb156cd37b3bf834b30b6f5ab963aa1619d826df9a9ad105210064d54bbe9bd415ecade2bcac778cdbdb17fe23371f9b174ad4d5c306803008babcf989d7a9a1c564b3737ef1bde97a311a93c6c42441ea2ca218844ae04be8634dea0bcb61256a5e46023de8776fade6d8c9c4491d42779b277eae2b1a357b5a0ebc6f52e7c6d5ed67093891ecddda9a47e1e4a2cea6ff79426ac6c62a06103b7863cee353a38b661f575f1e906ce31a990ccbd882cb86ea1ea322c443a323c6efb66bb2666dd42843bf6fb54882d5472c85fb6c93c6bd1cbebaa79eca83c0c8e1ecbe8565d305de6675d648d26180480de509f731c89de935db145dd6576ea27811e84bc8c8c77cf2845194e54a63fd2b35d0b212ee373f7b93958c5153a4e0f7ec093787cfab2c370e3546c8c17e92c295f49da4fbb14f6513336590b6bcf0a02adf022adc0beb88900777fce660cf7d43c8be2180d954bd55e01ada629897c1550ed314111862cad8afbfbdf8d112aaf2d37646abeeb8b0e786eeb93907890374825270211331baeb08eee6d5ac89adf5443861a763235a8a5adc5ca6a4ec870200fe1fc9075733f1c9131568efffd2ec0f6222a2ef3df0d236014dc240d967a93aecb9c8d670170b6a902c8c3138160e2d3635e96a92be3928d362a5b99cc67af6000 0x171112c0101b5312c0000e000130001c4a12c 4 = true ∧
    leafOk st [69,144,0] [63,82,124,350] co 72 73 0x4c85ae062926baf003c995aefe96b0adb833bd9e5e289f42820d0ca21bbc3f9701bddb75a20d7d942d4062863e5e454e8c0f0586b227588688b41895aada269d720fa6ae6c9a58452e91f617ab27db2668c091f5aa17fc6aff8ef88cc69a49b32c839dca37902d59b3fbd89b35b17e43906d8d5fa32ba4996f6c1b15c0cd18b36e81ddc029810a37767619236a39e0bffbbed2293c38994d54998b3e7135610c92a8acfe6d099903f7d20516e1fdb12fb5bd6c10b0657e58110453d1d97ce24ca3d181dae77589858a13a2d1c983054e7bf3d5b6a298143f43f91d18418033f2f8ec582b95163b4ab276493843de32cebf4316b7df71a7bdce67d458feea407c85f6f1b0c2b9b2cb8345fbafd32c119b4dbf5ae5a76a51469b46f00d71b61e19833e50df7fdd9dcb56df1201e811dd596c8d045070f77051b8e340f42c6ebe04a5f555897f0468c5dd72a623d1ad2d9149c4964485dcd37f202a29f9a65738d0f5b87676a12e72003e52878a010773bbbc89593edfaaa6059630963ff18567d677722a86c50eff214c1cf6ebfa07ada7663373a0cfa1cd073b36bcf13a8f590671586cbd02242681dd4 0x480000400010000170002c0002000011000484d048 4 = true ∧
    leafOk st [144,0] [69,63,82,124,350] co 600 583 0xbffb06ddf259b03c0c3e45861db5e98cb3eb8827b6da046d99d08ccbabf001804af1b0807b5182ec7ed7cfc8c711648625e95830b5421ba0a3a45ad62f86e20f3d89a446431ea79b45d8b48a7c95a40b7d6cd61ac576fb303b63ef631750901c67b1aa0286fda90d54dadb2d9d7c0cf9de3ee3b614fec728b366cef7a1a9dce1ba219c951baf0e960bdc6e434afaf3c5f35d41df1b44cd86fbdaa759744a5ab224c2400bac194575cff27469c07dc75b47a603804a84eb47b24365ab465c823250b6297125a9572f45e66143644e72beb3e07db86dd1c89c13764ac50e644485c243df2553b5a6b51713062246e9c45e4a18351900583b5a11dfb59409bb2860dcd5b4275954bedd7857d48d117e1e08496edd635205763789166749303c41ca737ee5f28208b83871b8e03839ea2ec3f7883d3307ddecb360a8c2515fb6b97670f5784701c4adc2908702b3417eac3f393f81895c1a11a337b69a42a306d205c94c4513f9ca1a994f09f63785425ed5c39be47c046d60995d5f0d9b636a4f3eda1bedec009b1b7ab92c6a616e403cc3b690251bb8cfd24dd99422b16c0faea0b6a94fef750fbed42c6cc5c3c49c77a92b0691913a91fa99ce66f56c119160b3d74d4efaf0ca7f6dfd923566c1a1863336f1d6d483dd0085445924f871201791a76fa0c63150385aa5fcc6ae8699f46657c19faede4c6204e3bdcd3718620d25a87547417a838be6b81a25465cc34d81d6a61d5d58cd2e17a10e1789b4870b119fc7810384247173c2d2cdbbb89d4ea7ad5b927e787c24a7fc3184f844eebb61e903a47063bc856c825f068f9b3551714fdb5bf8901e0e63d11796beac273b84ff3c5dbcbc5fd7ceeca20e78662ec926f65f34957f15c 0x2580000900009000120005f49258 4 = true ∧
    leafOk st [401,60,403,63,34,20,4,156,423,0] [144,124,350] co 11 12 0x15a07bb8b4c068b62de3a946a0232900e4757a45ec53d10c3263f824abc5d5fe6cfc8fda0e88c808dd6a13d83087ee06d9ad184906dd5809077aae246f7721f16b7801cd039504bdd56b780d7b86b63d593912950d8649354435b2a7f46bb7657adbe792c7190a54a0024d5165a6676f756394ec772f57ad1e783a2ed4cc38b54927b075bd90c29a8ef57373ede97949c172dcd02e9cd0aa23006c56801a1e49738d0e85767803cfff599edcaf8bca103e6e114cfeb1a1567322f55f894c5fe946292fe3699a33b70f6b197d9c6fe18b66cd5e696b9d70196274cb1352cb3bca9ef384fb290d36fe88d357adb884a9c10fd837040000 0x5000060000100001000040000b3b00b7d00b1b00b1000b0500b1200b3900b0000b00005000062000b 4 = true ∧
    leafOk st [60,403,63,34,20,4,156,423,0] [401,144,124,350] co 64 65 0xb892ee04b9891cc7c02672f6a315e90efe2feda900c23a50c01faee2db0504e44f0a7676af4756427db6bf3dd642ac77fdabfe751e4f2259bad6f912f41018b51d27cc08651c34e7e03a4d945771177cff50af82ed76ace20f0613f2deec60432047c8a325cd9a8129395a8432dc5ef8e4bdc7030912bb35e432f3e1d1e8ae8d4a9b2245305e270d989ae04ee562056acf983c07b939c0e6e7b9276f56540e387b5f598fadf934028ec1c4f4832652f6df3a466f4569cad10ef44f6bf9c2779d706ef1ba7336993640ebe26c3e38753b599e45c91df7d63fba31933ed70918834de42c6575985fb93bd277eb97319117094d79a076a07415280ee921c6b9bade84a42215a57e9cbc2d167101eb691fbfb78a5901725574350ffb3cd87e192b7e669fdbcb0c1dbfdfffc0041309af62a262b0c257f4bb4c48ed3470e3b2c350b67d281e261a120a8f05d883b6043390c75d6e3f8e4a5d8202e4e13bbf209ebd19f9352c70ada5cff363b899fa84e8d4d61425485bf5128b066275b329df7704b2694e791111f59530986ca540757b67699c703d95c8724aaa605da1ab5774 0x60000e000081e002010403b040000167c0401b04010040050400e0063d040000400104020040 4 = true ∧
    leafOk st [403,63,34,20,4,156,423,0] [60,144,124,350] co 10 11 0x5db1b4414e7e0e2ccf062d976d79c100fb0333199b380d592ce2e2761e744ce4d7082e19e875233ba61cca0245bf01a2df286ca0ef02d5203ec24dac23b3691d6921ae637994f9759fcee5647db5ee79ca4593f3a2b2fe0a9a53106f77ee194e416495659a1ba752522d135d3ed1fde58b2fb6a767e55a6d02dd1c3daf2a5fdcc4e79f5c122948f0877f412e3a3baa97721b1f80688c54395c741fdf5cfa16dc1e97637338f196964a2fcbf8d33e13f7daeacaf207ea747dcdf305f40dc90f907e6ba717727a08fd49e1ca12af35bae5b9f9f91eaf59c460455a765ce14d4f11f139704ce14d47c2f0c65018be60 0xa130052700a7d00a1b00a1000a5200a0000a000050000a2000a 4 = true ∧
    leafOk st [63,34,20,4,156,423,0] [403,144,124,350] co 12 13 0x5d6bfcb561f39b1c5061b75bfad35f9fa334c873e9af7e8ca4f4ea692ee275d646e329ca4eaac39983609b73415f46b65a8bb25a3f25586f4b8ae6281eefef29114a293e09639a81d3fba20700a5db35be8d5d7b773acaa01febce6d076a916631ff6edeafb88654204b9872cc2babd32a6e85243a1d995313a43e0d8354ffdca008b84cf7fbd5e9b13d05b01fcfbe29966f4d461855a9310ecd2ff072fb3f90ed11d1c3ac22364288904768283eb7301c3ffc22c4245d4eb29f3ae21677af9dbc059dc27c88e136c96c477d2685c65d8d61c85adfdf3dee3816226b95efe1294a023a5e297db84c3b1ea89e96a960b5ce17cec7ecdf1a7e99b4c94db22d0 0x32700c740030800c1b00c1000c5200c0000c000040000c2000c 4 = true ∧
    leafOk st [34,20,4,156,423,0] [63,144,124,350] co 13 14 0x2a8c7b3a310d45075195d1f190451e918e54933fe91a0decd3277b24a103e44f66745328020733c4e9c397bb7f771fd5d4cf4509abcbc3d30b1632aee53bd13914b5e9abdf734fb214bb362c933b44d40cb2330d732b9c708f3cd6f8defc4990320d71f29420dd3bfbf062eb5d2beae30fcf71d01b9afcd2171075c278bc6b07e3546c9f6701b269cb267a9219da5c68d6d65d26e12c4310fb14d140695775e897f2db3dedf53f2531da3817cef57b63683e7a21f053b54c2669edb9697bf9dbe019ccbca1e408296a1acdd6c9c3a99cf307b7c162e2d8fcf187276220bd657d0c7cf8cfb0e5b75381c0b32ca6f020155e391983c87aa4eeaf969e0b9be6c15b42c2abfa3600 0xd00002740092300d1000d00001000015000d0000d0100d2000d 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g10 : leafOk st [20,4,156,423,0] [34,144,124,350] co 5 6 0x4b543340c261bdb1f94e312bf14144623cc8ec695ba29dc5fa462420f69a3776589878ef2f070cdd3da59581d03800629f33519315640e1b70bf55f377e761da43219ff64e99231ef218a8c1263c9428e9efe846efa0f8fb601f38b7d3b1be0d290801d9ede6172b86371026611ea37f6668a14cf423c50a62fd24199c1d3f629dbb99fc8dbe1fc96be22fa4593813fd4e9bec2de7726ef65f7c527028ccdb542de181efa5f07883b7ac4210248997d0000 0x10000223005010010e005020014f00500005000010000520005 4 = true ∧
    leafOk st [4,156,423,0] [20,144,124,350] co 11 12 0xa21ba0b736aa9917aeda4068525583112a4f7d8883bbcb28a7b1a379cc96f7c20f5ff189c1404a7b6f778881d591d3c21ee2d84598052ad980662bb6b8b6dafb31e88fabb718cc7e12d7cf5a5ece962fc38926de71e6b9133e2e5fe7e277015bc94fda1e94a25cd67725ce576618f488cc938fe1228131a8fab1ae2d842a4c90901f567a2f8bdd7ecf5b2368c28467fed12909495301804d35cadebda7acf279a70135574103b1bba8a92c3600744a7b4cb9d48021c92b0589387bf47dfef2c4cdee1c3b046b81dc7aaa0906bc82f6804256ff7dcea3ee27d957e6b9b78ad929345c6c59c9076d133753ce78dd05e0367da0b00000000 0xb00001000010000200002000024d00b0000b00007000042000b 4 = true ∧
    leafOk st [156,423,0] [4,144,124,350] co 4 5 0xababebda29f10f3c4f4dba47f9b775b090cd2b204b00ddd19b6882471d129a6618c7b58aefb47a119066c9d31f50bc7e150131e959988c6f29d55df042d0824ca318519615f07c11de7f66116fd144a457120da0060230127e6548c80633ae52d98fd2e3f824b8264e5f82739db2c596439047ded4a57e56d75008a7e1e8a139314b64dfb74f92f23e9ee52d6261478f837df4a58cff9f7551dc724ced61d3 0x400004000010000220004 4 = true ∧
    leafOk st [423,0] [156,144,124,350] co 4000 4001 0x7acc1c9690f34a9c139d4e28890f3b23ecb02f523a0e7d80910699cb17708e2e1b0879a923127eb0d6ff342285a824b49210f1d41b7d4af661b0bfd4c643465ae8c64a4307370f8ebd28dd236f8cd89c3da38916c0241e9d00ae727545da87175eccab7a79cffba319ca88548a39ef4eb804b6ef685a90efad375c9db66aa823c02353ec459bb795b4af866139f3b932447f45a9060bbb5a93ec0ee3e96c43b764e3169131b28d52054cc49c94dd5a419a3d9c8fe1da50ae0ea46a0d6da493a11c70b840bb594b0486c62269a86b3e5765db560ff82f3eca0093df14694054dfc854ed1dc20505e7b245c34a12a8a8df9edc884b844e14aa32f9fe8a294673259c635251e3139c6b8e944befee33096cbbd8fc88daeb505888a0314f3fac11d3d92a4ff22f16e98fd226a704d47ac715f48809089af26a57d91c8e6550fbe302a4399e89ad3f5986dc20809415e720e0758d4fe7cd625cf3ae8f79be209ef8b3a54106977dd048253b4efd69be9f35c7702fd6384a5db7848aac3ccd57855f72ceb2c2d364072ecbca99bc4bb3a0402e258eaaaad1a1a7300e9b874b3a8e4c945a0b78040683da9a29000e036942434406c9d19dbdfb5c45c3c225bbdaf22b5c01debf916b40fc778a9e2e14ad20ab7c19c751ffa1b8883c172e2f8d735a18f6199334d96237cd66144bdd88594687ccd045730769ea0a0972f72cd9fd265700d940cd56ed7c2647ee70a4acc05dedc79bb6eab45642abdeefd1ef19b11d67cfb8e09e7aff2b61d9dc2a1431eae7a946d4417aaff01d1f5362abed8ae161de49331c52d3173f80c2e6fe1c7d5040361c3ce309fcf92ce007cb2b30d4b8e892112b010bff5961014774c8225b5bb351e03675c4409e746481211f184c2d3e6c0cf14929d6a49f9cf72c75c63041d85ac43f05e67efe08e58f0dbe88c2f46eb43aa5e05cdf2cd1066d40a810628c9f58c09718c26d36c322b8a721a8d516f9b5e457fde307b901959fa97210961d82279440851512ae106c736b193c4f12b4d65b4c4ef38d22df5a49f3f8f5c1f833502dc425e30ba1133f3e2ce0ea36bc1ef304d207fda08a4e4104a7b335b4aa44c83f66aa0b29cc032e0dbc970db6121fffee95d25477fde3519f80d145ddc08955796cd5864a0fcb8 0x3f0001f1bfa022fa0 4 = true ∧
    leafOk st [84,128,58,163,0] [423,144,124,350] co 400 401 0x7b57d30748048e12cbd797204f6dbf11ac8da1d76bdd4dac56bc369453431c9aa3a6114a925d9551f470e0ddc8b9acbab29c1c3f97fc5ce4c0bc107f137882a375394970a556f6c6c96f6ae26ea7498ec05fc6de12e932b3ba612dbc58116754c4fed231b84a073f4df50823a9ca46bcef644425db84740511d8a0cd6acb5134771174246bdceefe25534a84ff97328b3a6900407d1434919ff1fc2986a565dca2a1ec96193a02f4ba830f93f6b7ed44bd8dd47e7d5b0e870391118199f32c89926cbf297354d67a2ccf26a3b5c7c9b8e04c716b614dc0ed38eaa81d61b434afba2a678df2298707bd3d28d0461c0f3d0f0555dd369aa9b41811d95ca099a360221507fe70a0b4b30158ed92d441c6441aac02c3a8998a861ed534492454573bd66e4a78df41c1ae0034b8dcbb8d14674b13d26ab64e510dc27ad1848158154c47c74b7871deb9e7e0b077af0ac26a6c9611a9f6db5c9a6ca11860721f8f33ad9876dd8f7e33c9aa1adbdc811b689987bedbbb40d44ba46dee50bacab0dadf4e479081179a45da234998e22d59d7a898a3689c4c7bb38f732461c3d03481923f441cbaf0d2767faae60e0e4a5ae5b19fda6f58fc12f537b540bd2dba389cc3709b1ba143a3b58b069c75eb7a757f5014d87b810d4e7feaeb121665d3df817ff0140e85c33dbcc7d201715e9a9e20d59d279075c539e63e5f549583339302b5e1ecdc4913839b1a0b479112d39f3d541808e0c8968d9ce04acaf8738c724ba5d2e2bc2d08a596a12823f4581fbb75d461780516f68e7520a350affb65d9617ba282cd303a0bd3db5caac80e99c664ac6e05fbf 0x1900000e0000e0001d00064000b223190010812b1902b19086190 4 = true ∧
    leafOk st [128,58,163,0] [84,423,144,124,350] co 16 17 0x478daefb8f161f5d92230d5e5dcb38cf8a870786ab28dfda8197850d1238c176dcca849f703f714036231debf3606b4210f350c015abcad4a45f4f3dbb7f5fcf0aee613d41bf12b1f02b200487e4d21a97f7988f6ed4baad4454e8c19bbd5e29ef03150dfc26afa81c059ba0642b7904f2f80655f9ea1c960859d00464ec40f8e95aa8c36ea46eefb43e1bdadaa08cda5ecd503c6424074993b727048b9f35c8ffe4e99cabe421d8d90b8e5189b95a751ace0033518c047ba7030fb09b9d96bd3d9288e488ccc0b93129cf90e30c865d49eb0ed0a981ea443e6cfb0c1c74350bac81d5505707827e64ae98a4cdb7c932d33dd10e2d06417a63a62a59787be8fff2aea6f496d808372ff332c4adea03637d6cb0aacd801a10f4 0x1000002000022b0102b01086010 4 = true ∧
    leafOk st [58,163,0] [128,423,144,124,350] co 10 11 0x280de3f3edf042855cc98280d03ae931650665c1704ada7a1584bdda3ede273f73e32d47e7532dc554453c10215eee9f8eac83830cffafa7fa7413ea8b43f05ff01757b5bcf754b9427042ee59df50b720d4f6f240a3845b81cbf39003ab6bb971ffaf0ccdaf879b50ef706cfe9d184ec00e0e9425d24b787ef7354df6facd0d0224dabc98f1c2a4df4b148a3dca78f25c28806a093544498ad6b23199d14f41efe89d98a8d0c1486e6d11188b2df77cc668a24a56d7d5dfc30e7fc5438976931df2c6e255fd1c7fcea96e2fb0260e07788d856db4d1b9f9a19b89c20e1903a5ba1513c2ad60e0a2979cc615efc1 0xa2b00a8600a 4 = true ∧
    leafOk st [416,402,74,73,63,527,163,0] [58,423,144,124,350] co 24 25 0x3a75c98e469b2b8d5dbb89a75be4b58057779d73247255c38b9d0569756d63e3e1b00e5092b81dc767ccab0bf90c775f70e3d94fde872c2e123a1fdd2988773856e22df463c7b000c6f45527a178736ca7ce92bc7a87dcf3479876c01a80f8ff28ebcff97373d12502898bd142d759e36903548d61c3ec29284879ac1776f306a6341f280d4ce9ae7ab1f0d0454426746259a0ad23442cc8b3d87c3a60f2785db101721ae34841f54dea20f80dd0290680e87cc0bb201b9ee85de8a884309ef01fedf61a3b7ba86c4c1b127198909b6fafbb0e82287ddb4f3bb0eabf6392eff9d680044a0bbfe08cedb8578b82a4d38a56eb9f499962c6c55811c5c746f4037d7655f76e97dad273169bc414d32dbfc6c29ea12caf56e1ca77242d7e5d675f5be7ff8d253d7003aabd7d844668cefe9d43a74d0828cd3dc0ba89b11c933382f 0x40000800006030180101453018710181a018170181c0185101834018 4 = true ∧
    leafOk st [402,74,73,63,527,163,0] [416,58,423,144,124,350] co 26 27 0x16f1c183bbb537b18a7e86629663973cecfec1d6070b876889a69f6952e44fcba48fd23b7d85cfb6eff537a6d805bbb154f70d8e7a5af5bb3d2bed0f84850b812a959d4d7fa5dd0e6f36053712b9a62477c9039ff4c923d97c37ef6b79245fd94eac528507ce7e98d8646c29573fcbb4299e88effd1a9ed1c0f9b55006ca5793cddb9115fedad92571da5ff29dc723eecd6a3625f0be076a43ed94c280627a8431ae1d5080565324a15bfc6bd8b8805b2a98e8d480a877bb3de08cbb4e9b046632377625bbeba39711ec69e5f7c45e483635c2d17b72caa8f1ffce5402f1247b2ec43b1426a097f6d3a3445a8ba03d98b8ae8cef0a5623cb486dc0714eed25a829bec5a5dafd7b55698ca0180710b88c5baba9e512c97ccf29764bfb85801eddd22d86978339e9cd5b649914a777fdba69d6e6ea8424134e4652a542d366c3e65d778d1812efd 0x1a000040001a000045201a580031801a3201a1c01a5101a3401a 4 = true ∧
    leafOk st [74,73,63,527,163,0] [402,58,423,144,124,350] co 30 31 0x1a34a6e08e5e6bb9d2b98b746ed3413b0bf3e1a595c78291fcf2f05b75d353501b13c984a868bcb2eec43813c140db18729ab2d9e54dfdcb70687dbba7308d51460c832c63394d731d6baaa62bd51615650ae78fbc49bdb904087bd48bc415f8b4e088ebfad5712c06dfc7298fe1c44e350d4fab6525192b3a68a5f75427037735f9fcc042c8c278538adaec2225acf8b33189bf9475343c1bfbdcb1177d9dc6394fa96d2fb5a26cbdb093991383e4014e127002d0ef8b76a8282be4313038c7340c5a4a5d0dc145f2e118175124f0458af4e9f4e3ead2344b808c18c3c60a7bca52688bfac60c2818d0c1137e85c4b29005ce4b1408224cfeacbbcc3c5202a165746d389b19d9b79689a49423b1624eff1c14e966f96f7329c4f38321c254dc082293a336af411c77b7b87b3656788ba8b9f9542afbcf846f23a641853d50f8c382aba08d07c31fc58ce068f7990c268499b05856 0x7000020000200006000072201e7101e000063101e1c01e5101e3401e 4 = true ∧
    leafOk st [73,63,527,163,0] [74,58,423,144,124,350] co 200 201 0xb565384dc97ceeac10c3f4842980ea30c8e99e7e91bdad392fee4af2f7c69b32f64db65470dc8381422db761a09ef989e82fd0e2a2830f5e45496a60592c4bcd98a4beb9e328be9345470996a910f86f9718b402789abd4e9d16c3dc1a0af3327d59a051929cf5c9af959f878a8ac4effa695baa2606349700bf1e682d4db47001ff6623487caf8755a440627594f89c8dd1381f229ace1ed947aa8cd9e8fdedad94dcb3efb7b6db3e5b5d9829cde5aeff3773f7a5778554164266f9822a35d0a81bb6861526547953f88fdf93cf16c10d81e970018dd62014b26a3024dfa0d1c3a936356b32179caf4b7ffb3c9b1992a4d1bbbbd44db701873ac6c0c0c6df98dd1ec69fde99d5873b55b5d29c9be9cc7028f0142f3130223cfb8ca693e5fad50264cfe5a43885062081bee9e6e322dfea16a1efe6b8299e7c3e6b6c7e2085059925c5843606b245a60a184bc70c2ecc3998b828f12a7823faf8f4ad6edb8a67467bfbee809c3e8a5390212aabc700fd06e3fc799397e4ca8bdf59155cabdf3a2309c1a002c9944fb0e14d7874a615456e0823aee55857144d5869da062f21bef2d99c3f8bd129075253194977fd5f77ca3c47ed12eed53800a32d2a7d7470fb17c2dad0f8f7bcf05c3bd6586bfc10e828967ace7554a510f50a991440489c7484dac8993387c15e7f8d6d1ec143e3bdc0e8cd97386e74bffb1a6b585225cc6486620083388726f5a1346df3e43 0xc80000e0000e000380000c0005e5101d00001190c82801d090c81c0c8860c8 4 = true ∧
    leafOk st [63,527,163,0] [73,58,423,144,124,350] co 20 21 0x4f71cbf9f72ab682ee4f26325e7cb5e4a982fd7619753c5e75dc575dfb826bb23accfe105c79f24dc96f97cb996db389dd9e67427baf5134f3471399f2931662a969a5713a341ff5f3a65222a1dd624e861ba80f2cb42eb1b75e03e67471fa2d305cda2bca58ea3460ce5d54924d4707b5b8f28f9d125f26db60918ced11a9d7de5997222c1189874d420ad1331b2827477a9930b815122502c47840c8264b82024cd7a41bbbbcef170ce33e8cfd3628ad5378bee2534671e64deecb9e32ce51ac8c43032d251489a2674cc6df00a21f7177f83fd5ec872aba410f4794c23790dacafd6ab2022bde997972c06f8e5552e10117c54bca89e75b7b4808f2e7f7d80bcc78aa9a0333907e452935853eac419cc0337c236befbf01b3bac4acdf33d7d88344486f5946d6ee85b33eff5c 0x2000040000100001000011701400001310141c01486014 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g11 : leafOk st [527,163,0] [63,58,423,144,124,350] co 37 38 0x10d6c5c6c186d87ecb77b6f9311451cbe0ae079be6a33d19a3ec9f455a05219a10ab123f5d4e6022e5b54fb1deb478ff5c96704c9eff6a73c0c2a50fc889afba9e5ba84959f966036a0bf5ef7f1f6da74564dc27b6ac55086ee7bd7b73a778fa00785b569f44acede2b93540c5b75df8e61e3ebb8e6d50f2809b7e4a3576c5081d7bfc82676e373a1316dec4eaa86dc3d252015ed0e76c8d3f77445a2ee48c88725ed3159facdc94a23743d3c216b5a8a2217d28cbd273fec35025b32d830803d1bf98f689481e9b7f716efca8306fdf692fb3805930f6a91b46ac0512157ed710fcca081a3f414e1659d60422c5a9d5ba0d8f66a63b263511cf7320e2a9e326b8ccd6481cdefcc9b6711b2c8f52f24848c5d30172c14a8b60e5c4a324d501080b5108f1d3fefa2f9f682e3a92145ca1e874b12b99b8738298e14190cad390637c8a1406f0af494e4797ca6e59ba93a8cd8962496981e955ba5d717e7d3271220f15c051e08b9f4000 0x25000104e0253d00148025 4 = true ∧
    leafOk st [163,0] [527,58,423,144,124,350] co 1000 1001 0x10106d255c52ed04b4de59869a076631ea880c7ea900328684489241481cac5074e1949267148b3414f7fe6f0a7143d14783b0a113faa9625e14fe2e1dcadc2eae09e7889d589255a49ad25981c8f89a7e92ef152d27562e36e911e9fd114b8fb15e73460154ac96614faafe66db65bf9e060b7a7d46875443bd7946b2b87ffe1d058d5fd2f14597e9175a079ed2d01e710eeb4dbc794f99d0199bc27ed469b738c6617c766d562cf7f54d23cdb6690bad23861b8cf17a3f0c091552cd5e56a03782fde07466476919515961ce01c38021847ce9e0145cb0648fbe2b12c1ab58d811f3376cf08a6d7d417e54f19feb17811792823a2166964ec04bb870f10456fdcd7dcfcb658d6877fd2c6e528ff03e804ea644365ebe0d8951455df6f8635933078c527aeac1301465b39319d24b07464a2614969279970e078a1426a2eebb84f7c651fbc41a9db546c9b8879ab35f7048f9df80a5e81d5444a70497e60c8a155aca68178ceac2b415d2dec3122961309fd6f876ad5b03e7fe59bcc13a4adf45c33557565b50c36b0399685723c2ccd343ccbbc58136303ec46a2e243c9cee40b69dbef33d07c4d273b074785883c9ad6914a972a9b5e86991d9184aeb7beb8d09a9eedd7f77e977d642c525d8c85dcab7afbcd16ecd852f1cd4f455036325083b9aa8f8972b6e5b604c199b144dd6f7107c9d1b32637615346cb730cac4f509eae9c46d35068759f93be17693be48ee1d9c0ee6aaa068b958878d2f047bf00be02c5bf718b7371af390fac11559670b22aa16a26db62b8440a18a827d868c95cd8d26685e4eb1b459f15ad6054a0399103a17191ad8d1c7120fc0b2740a6d59857ab55bfa57936166d2df40a4f4bc273874ed9dbf9c5bdbfaa17870c08182105d511a02c61509f9b07d1a554df31b192d7e1f6b9ef3d7caa9498432c77fea400535b3539a99a11cbc6be2f 0x3e80000c853e8 4 = true ∧
    leafOk st [123,0] [163,423,144,124,350] co 25 25 0x23a59e69c3f4daa91441b00a74874dccc87cf3375ba0089d86082713e84f0f71e04cfdf962d9e94991ba68a1d536ab79f310935d4f1757f816c7422fc5f8034c4d05d3eccae9318a14fce12f0fde27d45ee45a22a6836e39c45a50639102734cee2e564327b79c69568cbd928f0e3ac8d4e9f2b59b632258fa92d3bb3fc652a4742b07f7b7d627b54144fb1d64ca12f7953036cdf30afae2969bb10147640b205f5c0e12e839086b8d656501ce190264275c3d121ea911f948a61ca66483140159b1cc68163cc568c32933ce5e45af4c3cb2bdaf671c82a589de6d3530027927369ed5bdbab49ae417b32eabab4d61480a040c68a14b4eb081c8eefcc6cc210ff903bae6fe4e54e97506b61f4904c18470ebc6bf474586b36838fc04c54022640675034505dfed4d7f6f85ac6b11360075d94fa98054497e6c2915e7d86e3a 0x190000335019 4 = true ∧
    leafOk st [0] [123,163,423,144,124,350] co 1000 989 0x4f9033f80dcbc70604bded0ee0165f3a82002d74fbe39696132d69a275d7cad0df58288f156c0a6f93feaa08f14222dec944926c01229558753683a04647e7ad6dca86cc7a4fb7c945870b680fd6457d0f79f3b53ea94d4cfe829326dbbc52208ce666972dbfc8e5fd666a08e53f5698c497ee1de5d436e4915134c63f7b8963eca07e74dc58a52929223e72964bd6bde68574b1f63dba3c6a9a37e07def007e1e960ae9d4443da07febe83fc93374a0fc0f3965f2915e320c1445cd0984bd0ef8cbc0911276445ee5d129f8d9bab921ef278c7e8cfe32b36748c9ff59f2ed671ec5c735817ac81f6a77421dbdd363cb55a2a0aea6482a719024f6cd369a41438616eaf0fc56d2d0aab937cc682f19525209296579079aa73e433acb132b77127c038a55e7adf8b2dca510169c6dff745d125e0114ce883696dc5fa088760aff9f9a140ac662901bfef6d9b24a9bfd61df25de24dcc4ad9677afa5d104d21d16c5b903cc129252ed59aeec2485e46e2554bcde81aeec7164fcd0aab7532b25e8f952dcff54b839f5769458c70576e2fcd09b3a2da5ce1ec24bcff0d8802fe004e341dd9382df8298ab9cd6f3b53f8116d507e68f418cbb61ec4c0ed062c73eb2b7e4ceb90a9c211527f109e7018c8b97437e622700d5f68aafb84c71b83bcd8775a1f83b64c28553ff7ca0c3ff3d1c497a0778a315ef44c845245c49de48b2f78cbf6bf700b08f2d07119b0d7b05bc97391143de1760603907e6ca0191dc8dac908978b95f67adc535900a76a3b47447edccc9c9afbe19497dd9d5f63133633dfc99626ebb4f916788642de3d890b10932c2775ca4dfc7397d410a3576fdc2695ee778695b14c6cb3f0a2aa77ff8254ea6f148e698a8d2d2332c2f96c0e47afb14333271ff90aaf58519d7876a937444a0e3d0adb6cb47c0769c326056acbeeb53e660cb4305002769fb29 0x15483e8 4 = true ∧
    leafOk st [] orb0 co 6 5 0x8b76b8ac82eb925c17936a6033d3300a9fd728ced54102a0028ab3a7e691c3dc4426a81d67410fbf94aecd98635e37e3cc0d975d3e0c3e3128a0c2bd1094adc9177284f12455d185d0599c6c7c142195086e454eab3b63882a28506aeceb56331e314b58c8a570f2e09c5328cf5335631d013517cda8d38ea1315e66426de1011dab32091aa0e6f891172c1368acbe028709b949c1265a485bcaa89ce0fa31 0x0 100000 = true := by decide +kernel

lemma n8 : Claim [75,9,25,463,394,277,395,350,0] [] := leaf st_ok co_ok _ _ _ _ _ g0.1

lemma n10 : Claim [22,9,25,463,394,277,395,350,0] [75] := leaf st_ok co_ok _ _ _ _ _ g0.2.1

lemma n11 : Claim [9,25,463,394,277,395,350,0] [22,75] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.1

lemma n9 : Claim [9,25,463,394,277,395,350,0] [75] := branch 22 n10 n11

lemma n7 : Claim [9,25,463,394,277,395,350,0] [] := branch 75 n8 n9

lemma n12 : Claim [25,463,394,277,395,350,0] [9] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.1

lemma n6 : Claim [25,463,394,277,395,350,0] [] := branch 9 n7 n12

lemma n14 : Claim [29,463,394,277,395,350,0] [25] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.1

lemma n15 : Claim [463,394,277,395,350,0] [29,25] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.2.1

lemma n13 : Claim [463,394,277,395,350,0] [25] := branch 29 n14 n15

lemma n5 : Claim [463,394,277,395,350,0] [] := branch 25 n6 n13

lemma n20 : Claim [22,9,25,74,394,277,395,350,0] [463] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.2.2.1

lemma n21 : Claim [9,25,74,394,277,395,350,0] [22,463] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.2.2.2.1

lemma n19 : Claim [9,25,74,394,277,395,350,0] [463] := branch 22 n20 n21

lemma n22 : Claim [25,74,394,277,395,350,0] [9,463] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.2.2.2.2.1

lemma n18 : Claim [25,74,394,277,395,350,0] [463] := branch 9 n19 n22

lemma n23 : Claim [74,394,277,395,350,0] [25,463] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.2.2.2.2.2.1

lemma n17 : Claim [74,394,277,395,350,0] [463] := branch 25 n18 n23

lemma n25 : Claim [233,394,277,395,350,0] [74,463] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.2.2.2.2.2.2.1

lemma n26 : Claim [394,277,395,350,0] [233,74,463] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.2.2.2.2.2.2.2

lemma n24 : Claim [394,277,395,350,0] [74,463] := branch 233 n25 n26

lemma n16 : Claim [394,277,395,350,0] [463] := branch 74 n17 n24

lemma n4 : Claim [394,277,395,350,0] [] := branch 463 n5 n16

lemma n28 : Claim [67,277,395,350,0] [394] := leaf st_ok co_ok _ _ _ _ _ g1.1

lemma n32 : Claim [144,35,60,277,395,350,0] [67,394] := leaf st_ok co_ok _ _ _ _ _ g1.2.1

lemma n35 : Claim [235,76,35,60,277,395,350,0] [144,67,394] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.1

lemma n38 : Claim [46,22,76,35,60,277,395,350,0] [235,144,67,394] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.1

lemma n40 : Claim [133,22,76,35,60,277,395,350,0] [46,235,144,67,394] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.1

lemma n41 : Claim [22,76,35,60,277,395,350,0] [133,46,235,144,67,394] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.2.1

lemma n39 : Claim [22,76,35,60,277,395,350,0] [46,235,144,67,394] := branch 133 n40 n41

lemma n37 : Claim [22,76,35,60,277,395,350,0] [235,144,67,394] := branch 46 n38 n39

lemma n44 : Claim [124,263,76,35,60,277,395,350,0] [22,235,144,67,394] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.2.2.1

lemma n46 : Claim [512,263,76,35,60,277,395,350,0] [124,22,235,144,67,394] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.2.2.2.1

lemma n47 : Claim [263,76,35,60,277,395,350,0] [512,124,22,235,144,67,394] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.2.2.2.2.1

lemma n45 : Claim [263,76,35,60,277,395,350,0] [124,22,235,144,67,394] := branch 512 n46 n47

lemma n43 : Claim [263,76,35,60,277,395,350,0] [22,235,144,67,394] := branch 124 n44 n45

lemma n48 : Claim [76,35,60,277,395,350,0] [263,22,235,144,67,394] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.2.2.2.2.2.1

lemma n42 : Claim [76,35,60,277,395,350,0] [22,235,144,67,394] := branch 263 n43 n48

lemma n36 : Claim [76,35,60,277,395,350,0] [235,144,67,394] := branch 22 n37 n42

lemma n34 : Claim [76,35,60,277,395,350,0] [144,67,394] := branch 235 n35 n36

lemma n49 : Claim [35,60,277,395,350,0] [76,144,67,394] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.2.2.2.2.2.2.1

lemma n33 : Claim [35,60,277,395,350,0] [144,67,394] := branch 76 n34 n49

lemma n31 : Claim [35,60,277,395,350,0] [67,394] := branch 144 n32 n33

lemma n50 : Claim [60,277,395,350,0] [35,67,394] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.2.2.2.2.2.2.2

lemma n30 : Claim [60,277,395,350,0] [67,394] := branch 35 n31 n50

lemma n51 : Claim [277,395,350,0] [60,67,394] := leaf st_ok co_ok _ _ _ _ _ g2.1

lemma n29 : Claim [277,395,350,0] [67,394] := branch 60 n30 n51

lemma n27 : Claim [277,395,350,0] [394] := branch 67 n28 n29

lemma n3 : Claim [277,395,350,0] [] := branch 394 n4 n27

lemma n53 : Claim [370,395,350,0] [277] := leaf st_ok co_ok _ _ _ _ _ g2.2.1

lemma n55 : Claim [74,395,350,0] [370,277] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.1

lemma n57 : Claim [201,395,350,0] [74,370,277] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.1

lemma n60 : Claim [25,167,395,350,0] [201,74,370,277] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.1

lemma n64 : Claim [157,58,261,167,395,350,0] [25,201,74,370,277] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.2.1

lemma n65 : Claim [58,261,167,395,350,0] [157,25,201,74,370,277] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.2.2.1

lemma n63 : Claim [58,261,167,395,350,0] [25,201,74,370,277] := branch 157 n64 n65

lemma n66 : Claim [261,167,395,350,0] [58,25,201,74,370,277] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.2.2.2.1

lemma n62 : Claim [261,167,395,350,0] [25,201,74,370,277] := branch 58 n63 n66

lemma n67 : Claim [167,395,350,0] [261,25,201,74,370,277] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.2.2.2.2.1

lemma n61 : Claim [167,395,350,0] [25,201,74,370,277] := branch 261 n62 n67

lemma n59 : Claim [167,395,350,0] [201,74,370,277] := branch 25 n60 n61

lemma n68 : Claim [395,350,0] [167,201,74,370,277] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.2.2.2.2.2.1

lemma n58 : Claim [395,350,0] [201,74,370,277] := branch 167 n59 n68

lemma n56 : Claim [395,350,0] [74,370,277] := branch 201 n57 n58

lemma n54 : Claim [395,350,0] [370,277] := branch 74 n55 n56

lemma n52 : Claim [395,350,0] [277] := branch 370 n53 n54

lemma n2 : Claim [395,350,0] [] := branch 277 n3 n52

lemma n75 : Claim [22,244,25,65,199,484,350,0] [395] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.2.2.2.2.2.2.1

lemma n76 : Claim [244,25,65,199,484,350,0] [22,395] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.2.2.2.2.2.2.2

lemma n74 : Claim [244,25,65,199,484,350,0] [395] := branch 22 n75 n76

lemma n78 : Claim [22,25,65,199,484,350,0] [244,395] := leaf st_ok co_ok _ _ _ _ _ g3.1

lemma n79 : Claim [25,65,199,484,350,0] [22,244,395] := leaf st_ok co_ok _ _ _ _ _ g3.2.1

lemma n77 : Claim [25,65,199,484,350,0] [244,395] := branch 22 n78 n79

lemma n73 : Claim [25,65,199,484,350,0] [395] := branch 244 n74 n77

lemma n80 : Claim [65,199,484,350,0] [25,395] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.1

lemma n72 : Claim [65,199,484,350,0] [395] := branch 25 n73 n80

lemma n81 : Claim [199,484,350,0] [65,395] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.1

lemma n71 : Claim [199,484,350,0] [395] := branch 65 n72 n81

lemma n85 : Claim [416,524,235,484,350,0] [199,395] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.1

lemma n86 : Claim [524,235,484,350,0] [416,199,395] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.2.1

lemma n84 : Claim [524,235,484,350,0] [199,395] := branch 416 n85 n86

lemma n87 : Claim [235,484,350,0] [524,199,395] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.2.2.1

lemma n83 : Claim [235,484,350,0] [199,395] := branch 524 n84 n87

lemma n89 : Claim [67,484,350,0] [235,199,395] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.2.2.2.1

lemma n90 : Claim [484,350,0] [67,235,199,395] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.2.2.2.2.1

lemma n88 : Claim [484,350,0] [235,199,395] := branch 67 n89 n90

lemma n82 : Claim [484,350,0] [199,395] := branch 235 n83 n88

lemma n70 : Claim [484,350,0] [395] := branch 199 n71 n82

lemma n94 : Claim [171,269,296,350,0] [484,395] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.2.2.2.2.2.1

lemma n96 : Claim [10,269,296,350,0] [171,484,395] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.2.2.2.2.2.2.1

lemma n105 : Claim [22,99,25,60,126,9,24,6,269,296,350,0] [10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.2.2.2.2.2.2.2

lemma n106 : Claim [99,25,60,126,9,24,6,269,296,350,0] [22,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.1

lemma n104 : Claim [99,25,60,126,9,24,6,269,296,350,0] [10,171,484,395] := branch 22 n105 n106

lemma n107 : Claim [25,60,126,9,24,6,269,296,350,0] [99,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.2.1

lemma n103 : Claim [25,60,126,9,24,6,269,296,350,0] [10,171,484,395] := branch 99 n104 n107

lemma n108 : Claim [60,126,9,24,6,269,296,350,0] [25,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.2.2.1

lemma n102 : Claim [60,126,9,24,6,269,296,350,0] [10,171,484,395] := branch 25 n103 n108

lemma n110 : Claim [37,126,9,24,6,269,296,350,0] [60,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.2.2.2.1

lemma n113 : Claim [20,67,126,9,24,6,269,296,350,0] [37,60,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.2.2.2.2.1

lemma n117 : Claim [22,199,35,67,126,9,24,6,269,296,350,0] [20,37,60,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.2.2.2.2.2.1

lemma n118 : Claim [199,35,67,126,9,24,6,269,296,350,0] [22,20,37,60,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.2.2.2.2.2.2.1

lemma n116 : Claim [199,35,67,126,9,24,6,269,296,350,0] [20,37,60,10,171,484,395] := branch 22 n117 n118

lemma n119 : Claim [35,67,126,9,24,6,269,296,350,0] [199,20,37,60,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.2.2.2.2.2.2.2.1

lemma n115 : Claim [35,67,126,9,24,6,269,296,350,0] [20,37,60,10,171,484,395] := branch 199 n116 n119

lemma n120 : Claim [67,126,9,24,6,269,296,350,0] [35,20,37,60,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.2.2.2.2.2.2.2.2.1

lemma n114 : Claim [67,126,9,24,6,269,296,350,0] [20,37,60,10,171,484,395] := branch 35 n115 n120

lemma n112 : Claim [67,126,9,24,6,269,296,350,0] [37,60,10,171,484,395] := branch 20 n113 n114

lemma n121 : Claim [126,9,24,6,269,296,350,0] [67,37,60,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.2.2.2.2.2.2.2.2.2.1

lemma n111 : Claim [126,9,24,6,269,296,350,0] [37,60,10,171,484,395] := branch 67 n112 n121

lemma n109 : Claim [126,9,24,6,269,296,350,0] [60,10,171,484,395] := branch 37 n110 n111

lemma n101 : Claim [126,9,24,6,269,296,350,0] [10,171,484,395] := branch 60 n102 n109

lemma n122 : Claim [9,24,6,269,296,350,0] [126,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.2.2.2.2.2.2.2.2.2.2.1

lemma n100 : Claim [9,24,6,269,296,350,0] [10,171,484,395] := branch 126 n101 n122

lemma n124 : Claim [60,24,6,269,296,350,0] [9,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g4.2.2.2.2.2.2.2.2.2.2.2

lemma n125 : Claim [24,6,269,296,350,0] [60,9,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g5.1

lemma n123 : Claim [24,6,269,296,350,0] [9,10,171,484,395] := branch 60 n124 n125

lemma n99 : Claim [24,6,269,296,350,0] [10,171,484,395] := branch 9 n100 n123

lemma n126 : Claim [6,269,296,350,0] [24,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g5.2.1

lemma n98 : Claim [6,269,296,350,0] [10,171,484,395] := branch 24 n99 n126

lemma n127 : Claim [269,296,350,0] [6,10,171,484,395] := leaf st_ok co_ok _ _ _ _ _ g5.2.2.1

lemma n97 : Claim [269,296,350,0] [10,171,484,395] := branch 6 n98 n127

lemma n95 : Claim [269,296,350,0] [171,484,395] := branch 10 n96 n97

lemma n93 : Claim [269,296,350,0] [484,395] := branch 171 n94 n95

lemma n128 : Claim [296,350,0] [269,484,395] := leaf st_ok co_ok _ _ _ _ _ g5.2.2.2.1

lemma n92 : Claim [296,350,0] [484,395] := branch 269 n93 n128

lemma n131 : Claim [394,545,350,0] [296,484,395] := leaf st_ok co_ok _ _ _ _ _ g5.2.2.2.2.1

lemma n132 : Claim [545,350,0] [394,296,484,395] := leaf st_ok co_ok _ _ _ _ _ g5.2.2.2.2.2.1

lemma n130 : Claim [545,350,0] [296,484,395] := branch 394 n131 n132

lemma n134 : Claim [6,350,0] [545,296,484,395] := leaf st_ok co_ok _ _ _ _ _ g5.2.2.2.2.2.2.1

lemma n135 : Claim [350,0] [6,545,296,484,395] := leaf st_ok co_ok _ _ _ _ _ g5.2.2.2.2.2.2.2.1

lemma n133 : Claim [350,0] [545,296,484,395] := branch 6 n134 n135

lemma n129 : Claim [350,0] [296,484,395] := branch 545 n130 n133

lemma n91 : Claim [350,0] [484,395] := branch 296 n92 n129

lemma n69 : Claim [350,0] [395] := branch 484 n70 n91

lemma n1 : Claim [350,0] [] := branch 395 n2 n69

lemma n144 : Claim [405,74,29,248,468,294,131,124,0] [350] := leaf st_ok co_ok _ _ _ _ _ g5.2.2.2.2.2.2.2.2.1

lemma n145 : Claim [74,29,248,468,294,131,124,0] [405,350] := leaf st_ok co_ok _ _ _ _ _ g5.2.2.2.2.2.2.2.2.2.1

lemma n143 : Claim [74,29,248,468,294,131,124,0] [350] := branch 405 n144 n145

lemma n146 : Claim [29,248,468,294,131,124,0] [74,350] := leaf st_ok co_ok _ _ _ _ _ g5.2.2.2.2.2.2.2.2.2.2.1

lemma n142 : Claim [29,248,468,294,131,124,0] [350] := branch 74 n143 n146

lemma n147 : Claim [248,468,294,131,124,0] [29,350] := leaf st_ok co_ok _ _ _ _ _ g5.2.2.2.2.2.2.2.2.2.2.2

lemma n141 : Claim [248,468,294,131,124,0] [350] := branch 29 n142 n147

lemma n148 : Claim [468,294,131,124,0] [248,350] := leaf st_ok co_ok _ _ _ _ _ g6.1

lemma n140 : Claim [468,294,131,124,0] [350] := branch 248 n141 n148

lemma n150 : Claim [145,294,131,124,0] [468,350] := leaf st_ok co_ok _ _ _ _ _ g6.2.1

lemma n153 : Claim [296,20,294,131,124,0] [145,468,350] := leaf st_ok co_ok _ _ _ _ _ g6.2.2.1

lemma n155 : Claim [148,20,294,131,124,0] [296,145,468,350] := leaf st_ok co_ok _ _ _ _ _ g6.2.2.2.1

lemma n156 : Claim [20,294,131,124,0] [148,296,145,468,350] := leaf st_ok co_ok _ _ _ _ _ g6.2.2.2.2.1

lemma n154 : Claim [20,294,131,124,0] [296,145,468,350] := branch 148 n155 n156

lemma n152 : Claim [20,294,131,124,0] [145,468,350] := branch 296 n153 n154

lemma n157 : Claim [294,131,124,0] [20,145,468,350] := leaf st_ok co_ok _ _ _ _ _ g6.2.2.2.2.2.1

lemma n151 : Claim [294,131,124,0] [145,468,350] := branch 20 n152 n157

lemma n149 : Claim [294,131,124,0] [468,350] := branch 145 n150 n151

lemma n139 : Claim [294,131,124,0] [350] := branch 468 n140 n149

lemma n159 : Claim [378,131,124,0] [294,350] := leaf st_ok co_ok _ _ _ _ _ g6.2.2.2.2.2.2.1

lemma n161 : Claim [251,131,124,0] [378,294,350] := leaf st_ok co_ok _ _ _ _ _ g6.2.2.2.2.2.2.2.1

lemma n163 : Claim [394,131,124,0] [251,378,294,350] := leaf st_ok co_ok _ _ _ _ _ g6.2.2.2.2.2.2.2.2.1

lemma n164 : Claim [131,124,0] [394,251,378,294,350] := leaf st_ok co_ok _ _ _ _ _ g6.2.2.2.2.2.2.2.2.2.1

lemma n162 : Claim [131,124,0] [251,378,294,350] := branch 394 n163 n164

lemma n160 : Claim [131,124,0] [378,294,350] := branch 251 n161 n162

lemma n158 : Claim [131,124,0] [294,350] := branch 378 n159 n160

lemma n138 : Claim [131,124,0] [350] := branch 294 n139 n158

lemma n173 : Claim [392,418,146,144,63,20,271,294,124,0] [131,350] := leaf st_ok co_ok _ _ _ _ _ g6.2.2.2.2.2.2.2.2.2.2.1

lemma n174 : Claim [418,146,144,63,20,271,294,124,0] [392,131,350] := leaf st_ok co_ok _ _ _ _ _ g6.2.2.2.2.2.2.2.2.2.2.2

lemma n172 : Claim [418,146,144,63,20,271,294,124,0] [131,350] := branch 392 n173 n174

lemma n175 : Claim [146,144,63,20,271,294,124,0] [418,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.1

lemma n171 : Claim [146,144,63,20,271,294,124,0] [131,350] := branch 418 n172 n175

lemma n176 : Claim [144,63,20,271,294,124,0] [146,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.2.1

lemma n170 : Claim [144,63,20,271,294,124,0] [131,350] := branch 146 n171 n176

lemma n177 : Claim [63,20,271,294,124,0] [144,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.2.2.1

lemma n169 : Claim [63,20,271,294,124,0] [131,350] := branch 144 n170 n177

lemma n178 : Claim [20,271,294,124,0] [63,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.2.2.2.1

lemma n168 : Claim [20,271,294,124,0] [131,350] := branch 63 n169 n178

lemma n179 : Claim [271,294,124,0] [20,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.2.2.2.2.1

lemma n167 : Claim [271,294,124,0] [131,350] := branch 20 n168 n179

lemma n180 : Claim [294,124,0] [271,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.2.2.2.2.2.1

lemma n166 : Claim [294,124,0] [131,350] := branch 271 n167 n180

lemma n182 : Claim [268,124,0] [294,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.2.2.2.2.2.2.1

lemma n185 : Claim [380,246,124,0] [268,294,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.2.2.2.2.2.2.2.1

lemma n187 : Claim [223,246,124,0] [380,268,294,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.2.2.2.2.2.2.2.2.1

lemma n189 : Claim [99,246,124,0] [223,380,268,294,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.2.2.2.2.2.2.2.2.2.1

lemma n195 : Claim [139,277,395,144,184,246,124,0] [99,223,380,268,294,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.2.2.2.2.2.2.2.2.2.2.1

lemma n196 : Claim [277,395,144,184,246,124,0] [139,99,223,380,268,294,131,350] := leaf st_ok co_ok _ _ _ _ _ g7.2.2.2.2.2.2.2.2.2.2.2

lemma n194 : Claim [277,395,144,184,246,124,0] [99,223,380,268,294,131,350] := branch 139 n195 n196

lemma n197 : Claim [395,144,184,246,124,0] [277,99,223,380,268,294,131,350] := leaf st_ok co_ok _ _ _ _ _ g8.1

lemma n193 : Claim [395,144,184,246,124,0] [99,223,380,268,294,131,350] := branch 277 n194 n197

lemma n198 : Claim [144,184,246,124,0] [395,99,223,380,268,294,131,350] := leaf st_ok co_ok _ _ _ _ _ g8.2.1

lemma n192 : Claim [144,184,246,124,0] [99,223,380,268,294,131,350] := branch 395 n193 n198

lemma n199 : Claim [184,246,124,0] [144,99,223,380,268,294,131,350] := leaf st_ok co_ok _ _ _ _ _ g8.2.2.1

lemma n191 : Claim [184,246,124,0] [99,223,380,268,294,131,350] := branch 144 n192 n199

lemma n200 : Claim [246,124,0] [184,99,223,380,268,294,131,350] := leaf st_ok co_ok _ _ _ _ _ g8.2.2.2.1

lemma n190 : Claim [246,124,0] [99,223,380,268,294,131,350] := branch 184 n191 n200

lemma n188 : Claim [246,124,0] [223,380,268,294,131,350] := branch 99 n189 n190

lemma n186 : Claim [246,124,0] [380,268,294,131,350] := branch 223 n187 n188

lemma n184 : Claim [246,124,0] [268,294,131,350] := branch 380 n185 n186

lemma n201 : Claim [124,0] [246,268,294,131,350] := leaf st_ok co_ok _ _ _ _ _ g8.2.2.2.2.1

lemma n183 : Claim [124,0] [268,294,131,350] := branch 246 n184 n201

lemma n181 : Claim [124,0] [294,131,350] := branch 268 n182 n183

lemma n165 : Claim [124,0] [131,350] := branch 294 n166 n181

lemma n137 : Claim [124,0] [350] := branch 131 n138 n165

lemma n207 : Claim [473,416,401,82,144,0] [124,350] := leaf st_ok co_ok _ _ _ _ _ g8.2.2.2.2.2.1

lemma n208 : Claim [416,401,82,144,0] [473,124,350] := leaf st_ok co_ok _ _ _ _ _ g8.2.2.2.2.2.2.1

lemma n206 : Claim [416,401,82,144,0] [124,350] := branch 473 n207 n208

lemma n209 : Claim [401,82,144,0] [416,124,350] := leaf st_ok co_ok _ _ _ _ _ g8.2.2.2.2.2.2.2.1

lemma n205 : Claim [401,82,144,0] [124,350] := branch 416 n206 n209

lemma n211 : Claim [251,82,144,0] [401,124,350] := leaf st_ok co_ok _ _ _ _ _ g8.2.2.2.2.2.2.2.2.1

lemma n214 : Claim [148,309,82,144,0] [251,401,124,350] := leaf st_ok co_ok _ _ _ _ _ g8.2.2.2.2.2.2.2.2.2.1

lemma n215 : Claim [309,82,144,0] [148,251,401,124,350] := leaf st_ok co_ok _ _ _ _ _ g8.2.2.2.2.2.2.2.2.2.2.1

lemma n213 : Claim [309,82,144,0] [251,401,124,350] := branch 148 n214 n215

lemma n216 : Claim [82,144,0] [309,251,401,124,350] := leaf st_ok co_ok _ _ _ _ _ g8.2.2.2.2.2.2.2.2.2.2.2

lemma n212 : Claim [82,144,0] [251,401,124,350] := branch 309 n213 n216

lemma n210 : Claim [82,144,0] [401,124,350] := branch 251 n211 n212

lemma n204 : Claim [82,144,0] [124,350] := branch 401 n205 n210

lemma n221 : Claim [416,248,401,63,144,0] [82,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.1

lemma n222 : Claim [248,401,63,144,0] [416,82,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.2.1

lemma n220 : Claim [248,401,63,144,0] [82,124,350] := branch 416 n221 n222

lemma n223 : Claim [401,63,144,0] [248,82,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.2.2.1

lemma n219 : Claim [401,63,144,0] [82,124,350] := branch 248 n220 n223

lemma n225 : Claim [408,63,144,0] [401,82,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.2.2.2.1

lemma n226 : Claim [63,144,0] [408,401,82,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.2.2.2.2.1

lemma n224 : Claim [63,144,0] [401,82,124,350] := branch 408 n225 n226

lemma n218 : Claim [63,144,0] [82,124,350] := branch 401 n219 n224

lemma n228 : Claim [69,144,0] [63,82,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.2.2.2.2.2.1

lemma n229 : Claim [144,0] [69,63,82,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.2.2.2.2.2.2.1

lemma n227 : Claim [144,0] [63,82,124,350] := branch 69 n228 n229

lemma n217 : Claim [144,0] [82,124,350] := branch 63 n218 n227

lemma n203 : Claim [144,0] [124,350] := branch 82 n204 n217

lemma n239 : Claim [401,60,403,63,34,20,4,156,423,0] [144,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.2.2.2.2.2.2.2.1

lemma n240 : Claim [60,403,63,34,20,4,156,423,0] [401,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.2.2.2.2.2.2.2.2.1

lemma n238 : Claim [60,403,63,34,20,4,156,423,0] [144,124,350] := branch 401 n239 n240

lemma n241 : Claim [403,63,34,20,4,156,423,0] [60,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.2.2.2.2.2.2.2.2.2.1

lemma n237 : Claim [403,63,34,20,4,156,423,0] [144,124,350] := branch 60 n238 n241

lemma n242 : Claim [63,34,20,4,156,423,0] [403,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.2.2.2.2.2.2.2.2.2.2.1

lemma n236 : Claim [63,34,20,4,156,423,0] [144,124,350] := branch 403 n237 n242

lemma n243 : Claim [34,20,4,156,423,0] [63,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g9.2.2.2.2.2.2.2.2.2.2.2

lemma n235 : Claim [34,20,4,156,423,0] [144,124,350] := branch 63 n236 n243

lemma n244 : Claim [20,4,156,423,0] [34,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.1

lemma n234 : Claim [20,4,156,423,0] [144,124,350] := branch 34 n235 n244

lemma n245 : Claim [4,156,423,0] [20,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.2.1

lemma n233 : Claim [4,156,423,0] [144,124,350] := branch 20 n234 n245

lemma n246 : Claim [156,423,0] [4,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.2.2.1

lemma n232 : Claim [156,423,0] [144,124,350] := branch 4 n233 n246

lemma n247 : Claim [423,0] [156,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.2.2.2.1

lemma n231 : Claim [423,0] [144,124,350] := branch 156 n232 n247

lemma n252 : Claim [84,128,58,163,0] [423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.2.2.2.2.1

lemma n253 : Claim [128,58,163,0] [84,423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.2.2.2.2.2.1

lemma n251 : Claim [128,58,163,0] [423,144,124,350] := branch 84 n252 n253

lemma n254 : Claim [58,163,0] [128,423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.2.2.2.2.2.2.1

lemma n250 : Claim [58,163,0] [423,144,124,350] := branch 128 n251 n254

lemma n261 : Claim [416,402,74,73,63,527,163,0] [58,423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.2.2.2.2.2.2.2.1

lemma n262 : Claim [402,74,73,63,527,163,0] [416,58,423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.2.2.2.2.2.2.2.2.1

lemma n260 : Claim [402,74,73,63,527,163,0] [58,423,144,124,350] := branch 416 n261 n262

lemma n263 : Claim [74,73,63,527,163,0] [402,58,423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.2.2.2.2.2.2.2.2.2.1

lemma n259 : Claim [74,73,63,527,163,0] [58,423,144,124,350] := branch 402 n260 n263

lemma n264 : Claim [73,63,527,163,0] [74,58,423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.2.2.2.2.2.2.2.2.2.2.1

lemma n258 : Claim [73,63,527,163,0] [58,423,144,124,350] := branch 74 n259 n264

lemma n265 : Claim [63,527,163,0] [73,58,423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g10.2.2.2.2.2.2.2.2.2.2.2

lemma n257 : Claim [63,527,163,0] [58,423,144,124,350] := branch 73 n258 n265

lemma n266 : Claim [527,163,0] [63,58,423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g11.1

lemma n256 : Claim [527,163,0] [58,423,144,124,350] := branch 63 n257 n266

lemma n267 : Claim [163,0] [527,58,423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g11.2.1

lemma n255 : Claim [163,0] [58,423,144,124,350] := branch 527 n256 n267

lemma n249 : Claim [163,0] [423,144,124,350] := branch 58 n250 n255

lemma n269 : Claim [123,0] [163,423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g11.2.2.1

lemma n270 : Claim [0] [123,163,423,144,124,350] := leaf st_ok co_ok _ _ _ _ _ g11.2.2.2.1

lemma n268 : Claim [0] [163,423,144,124,350] := branch 123 n269 n270

lemma n248 : Claim [0] [423,144,124,350] := branch 163 n249 n268

lemma n230 : Claim [0] [144,124,350] := branch 423 n231 n248

lemma n202 : Claim [0] [124,350] := branch 144 n203 n230

lemma n136 : Claim [0] [350] := branch 124 n137 n202

lemma n0 : Claim [0] [] := branch 350 n1 n136


set_option maxRecDepth 20000 in
lemma root1 : Claim [0] [] := n0

lemma root2 : Claim [] orb0 := leaf st_ok co_ok _ _ _ _ _ g11.2.2.2.2

/-! ### From sign words to configurations -/

def encodeBits : (k : ℕ) → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => (if f k then 2 ^ k else 0) + encodeBits k f

lemma encodeBits_lt (k : ℕ) (f : ℕ → Bool) : encodeBits k f < 2 ^ k := by
  induction k with
  | zero => simp [encodeBits]
  | succ k ih =>
    rw [encodeBits, pow_succ]
    split_ifs <;> omega

lemma testBit_encodeBits (f : ℕ → Bool) : ∀ k i, i < k → (encodeBits k f).testBit i = f i := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rw [encodeBits]
    have hlt := encodeBits_lt k f
    by_cases hik : i = k
    · subst hik
      cases h : f i with
      | true => rw [if_pos rfl, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; rfl
      | false => rw [if_neg (by simp), zero_add, Nat.testBit_lt_two_pow hlt]
    · have hik' : i < k := by omega
      split_ifs
      · rw [Nat.testBit_two_pow_add_gt hik', ih i hik']
      · rw [zero_add, ih i hik']

/-- The set of directions that a sign word allows. -/
def msk (f : ℕ → Bool) : ℕ := encodeBits 30 (fun t => f t && f (t + 1))

lemma msk_bit (f : ℕ → Bool) {t : ℕ} (h : t < 30) : (msk f).testBit t = (f t && f (t + 1)) :=
  testBit_encodeBits _ 30 t h

lemma msk_congr {f g : ℕ → Bool} (h : ∀ t ≤ 30, f t = g t) : msk f = msk g := by
  have : ∀ k ≤ 30, encodeBits k (fun t => f t && f (t + 1)) = encodeBits k (fun t => g t && g (t + 1)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [encodeBits, h k (by omega), h (k + 1) (by omega)]
      rw [ih (by omega)]
  exact this 30 le_rfl

/-- The word with the first fifteen signs `c`. -/
def bc (c t : ℕ) : Bool :=
  bif Nat.blt t 15 then c.testBit t else bif Nat.blt t 30 then !(c.testBit (t - 15)) else c.testBit (t - 30)

def chg (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => chg f n + bif f n == f (n + 1) then 0 else 1

lemma chg_eq (f : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter (fun t => f t ≠ f (t + 1))).card = chg f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [Finset.sum_range_succ, ih, chg]
    cases f n <;> cases f (n + 1) <;> rfl

lemma chg_congr {f g : ℕ → Bool} (h : ∀ t ≤ 15, f t = g t) : chg f 15 = chg g 15 := by
  have : ∀ k ≤ 15, chg f k = chg g k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [chg, chg, ih (by omega), h k (by omega), h (k + 1) (by omega)]
  exact this 15 le_rfl

def look (m : ℕ) : ℕ → Bool
  | 0 => false
  | v + 1 => Nat.beq (W v) m || look m v

lemma look_spec (m : ℕ) : ∀ n, look m n = true → ∃ v < n, W v = m := by
  intro n
  induction n with
  | zero => intro h; simp [look] at h
  | succ n ih =>
    intro h
    rw [look, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, by omega, Nat.eq_of_beq_eq_true h⟩
    · obtain ⟨v, hv, e⟩ := ih h
      exact ⟨v, by omega, e⟩

/-- All words without isolated signs, sign by sign. -/
def go : ℕ → ℕ → ℕ → Bool
  | 0, _, c => ((bc c 12 != bc c 13) && (bc c 13 != bc c 14)) || ((bc c 13 != bc c 14) && (bc c 14 != bc c 15)) || ((bc c 14 != bc c 15) && (bc c 15 != bc c 16)) ||
      (!Nat.beq (chg (bc c) 15) GR || look (msk (bc c)) NW)
  | n + 1, i, c =>
    (Nat.ble 3 i && (c.testBit (i - 3) != c.testBit (i - 2)) && (c.testBit (i - 2) != c.testBit (i - 1))) ||
      (go n (i + 1) c && go n (i + 1) (2 ^ i + c))

lemma go_ok : go 15 0 0 = true := by decide +kernel

lemma go_spec {f : ℕ → Bool} (anti : ∀ t, f (t + 15) = !(f t))
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2)) (gr : chg f 15 = GR) :
    ∀ n i c, i + n = 15 → c < 2 ^ i → (∀ t < i, f t = c.testBit t) → go n i c = true →
      ∃ v < NW, W v = msk f := by
  intro n
  induction n with
  | zero =>
    intro i c hi hc hf h
    obtain rfl : i = 15 := by omega
    have e : ∀ t ≤ 30, f t = bc c t := by
      intro t ht
      rw [bc]
      by_cases h1 : t < 15
      · rw [show Nat.blt t 15 = true from Nat.ble_eq_true_of_le h1, cond_true, hf t h1]
      · rw [show Nat.blt t 15 = false by
          rw [Bool.eq_false_iff]; exact fun h => h1 (Nat.le_of_ble_eq_true h), cond_false]
        by_cases h2 : t < 30
        · rw [show Nat.blt t 30 = true from Nat.ble_eq_true_of_le h2, cond_true, ← hf _ (by omega),
            ← anti, show t - 15 + 15 = t by omega]
        · obtain rfl : t = 30 := by omega
          rw [show Nat.blt 30 30 = false from rfl, cond_false, show 30 = 0 + 15 + 15 from rfl, anti,
            anti, Bool.not_not]
          exact hf 0 (by omega)
    rw [go, ← msk_congr e, ← chg_congr (fun t ht => e t (by omega)), gr, Bool.or_eq_true,
      Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, ← e 12 (by omega), ← e 13 (by omega), ← e 14 (by omega), ← e 15 (by omega),
      ← e 16 (by omega), Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, bne_iff_ne,
      bne_iff_ne, bne_iff_ne] at h
    rcases h with ((h | h) | h) | h | h
    · exact (h.2 (isl 12 h.1)).elim
    · exact (h.2 (isl 13 h.1)).elim
    · exact (h.2 (isl 14 h.1)).elim
    · simp at h
    · exact look_spec _ _ h
  | succ n ih =>
    intro i c hi hc hf h
    rw [go, Bool.or_eq_true] at h
    rcases h with h | h
    · exfalso
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have h1 : 3 ≤ i := Nat.le_of_ble_eq_true h1
      rw [bne_iff_ne] at h2 h3
      rw [← hf _ (by omega), ← hf _ (by omega)] at h2 h3
      have := isl (i - 3)
      rw [show i - 3 + 1 = i - 2 by omega, show i - 3 + 2 = i - 1 by omega] at this
      exact h3 (this h2)
    · rw [Bool.and_eq_true] at h
      cases hb : f i with
      | false =>
        refine ih (i + 1) c (by omega) (by rw [pow_succ]; omega) ?_ h.1
        intro t ht
        by_cases hti : t = i
        · subst hti; rw [hb, Nat.testBit_lt_two_pow hc]
        · exact hf t (by omega)
      | true =>
        refine ih (i + 1) (2 ^ i + c) (by omega) (by rw [pow_succ]; omega) ?_ h.2
        intro t ht
        by_cases hti : t = i
        · subst hti; rw [hb, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hc]; rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega)]
          exact hf t (by omega)

structure Hyp {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) : Prop where
  bd : ∀ x y, x ≠ y → d x y < 30
  rev : ∀ x y, x ≠ y → d y x = (d x y + 15) % 30
  tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → T (d x y) (d y z) (d z x)
  anti : ∀ x t, b x (t + 15) = !(b x t)
  isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)
  fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true
  gr : ∀ x, ((Finset.range 15).filter (fun t => b x t ≠ b x (t + 1))).card = GR

lemma conf {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) :
    ∃ c : Conf N, ∀ x, W (c.ix x) = msk (b x) := by
  have ex : ∀ x, ∃ v < NW, W v = msk (b x) := fun x =>
    go_spec (h.anti x) (h.isl x) ((chg_eq _ _).symm.trans (h.gr x)) 15 0 0 rfl (by norm_num)
      (fun t ht => by omega) go_ok
  choose ix hlt hW using ex
  have mem : ∀ x y, x ≠ y → (W (ix x)).testBit (d x y) = true := by
    intro x y hxy
    rw [hW, msk_bit _ (h.bd x y hxy), (h.fit x y hxy).1, (h.fit x y hxy).2]; rfl
  refine ⟨⟨ix, d, hlt, ?_, h.bd, h.rev, mem, h.tri⟩, hW⟩
  intro x y hxy
  by_contra hne
  have h1 := mem x y hne
  rw [hxy, hW, msk_bit _ (h.bd x y hne), Bool.and_eq_true] at h1
  have h2 := (h.fit y x (Ne.symm hne)).1
  rw [h.rev x y hne] at h2
  have h3 := h.anti y (d x y)
  have b1 := h.bd x y hne
  by_cases h15 : d x y < 15
  · rw [Nat.mod_eq_of_lt (by omega), h3, h1.1] at h2
    simp at h2
  · have h4 := h.anti y (d x y - 15)
    rw [show d x y - 15 + 15 = d x y by omega, h1.1] at h4
    rw [show (d x y + 15) % 30 = d x y - 15 by omega] at h2
    rw [h2] at h4
    simp at h4

/-- Rotation by one step. -/
def rot (m : ℕ) : ℕ := (m >>> 1) ||| ((m % 2) <<< 29)

lemma per {f : ℕ → Bool} (anti : ∀ t, f (t + 15) = !(f t)) (t : ℕ) : f (t + 30) = f t := by
  rw [show t + 30 = t + 15 + 15 by ring, anti, anti, Bool.not_not]

lemma msk_rot {f : ℕ → Bool} (anti : ∀ t, f (t + 15) = !(f t)) :
    msk (fun t => f (t + 1)) = rot (msk f) := by
  have hlt : msk f < 2 ^ 30 := encodeBits_lt 30 _
  have hlt' : msk (fun t => f (t + 1)) < 2 ^ 30 := encodeBits_lt 30 _
  apply Nat.eq_of_testBit_eq
  intro t
  rw [rot, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  rcases lt_trichotomy t 29 with h | rfl | h
  · rw [msk_bit _ (by omega), msk_bit _ (by omega), add_comm 1 t]
    simp [show ¬ 29 ≤ t by omega]
  · rw [msk_bit _ (by omega), Nat.testBit_lt_two_pow (show msk f < 2 ^ (1 + 29) by simpa using hlt)]
    have h0 := msk_bit f (show 0 < 30 by omega)
    rw [Nat.testBit_zero] at h0
    have p0 := per anti 0
    have p1 := per anti 1
    simp only [zero_add] at h0 p0
    simp only [show 29 + 1 = 30 by rfl, show 30 + 1 = 1 + 30 by rfl, p0, p1, ← h0]
    simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    have : ((msk f % 2)).testBit (t - 29) = false := by
      apply Nat.testBit_lt_two_pow
      calc msk f % 2 < 2 ^ 1 := by omega
        _ ≤ 2 ^ (t - 29) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp [this]

lemma hyp_rot {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) :
    Hyp (fun x y => (d x y + 29) % 30) (fun x t => b x (t + 1)) := by
  refine ⟨fun x y _ => Nat.mod_lt _ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have := h.rev x y hxy
    have := h.bd x y hxy
    omega
  · intro x y z hxy hyz hxz
    exact T_rot _ (h.bd _ _ hxy) _ (h.bd _ _ hyz) _ (h.bd _ _ hxz.symm) (h.tri x y z hxy hyz hxz)
  · intro x t
    rw [show t + 15 + 1 = t + 1 + 15 by ring, h.anti]
  · intro x t
    exact h.isl x (t + 1)
  · intro x y hxy
    have h1 := h.fit x y hxy
    have h2 := h.bd x y hxy
    by_cases h0 : d x y = 0
    · rw [h0] at h1 ⊢
      have p0 := per (h.anti x) 0
      have p1 := per (h.anti x) 1
      simp only [zero_add] at p0 h1
      rw [show (0 + 29) % 30 + 1 = 30 from rfl, show 30 + 1 = 1 + 30 from rfl, p0, p1]
      exact h1
    · rw [show (d x y + 29) % 30 + 1 = d x y by omega]
      exact h1
  · intro x
    rw [← h.gr x, Finset.card_filter, Finset.card_filter]
    have e1 := Finset.sum_range_succ (fun t => if b x t ≠ b x (t + 1) then 1 else 0) 15
    have e2 := Finset.sum_range_succ' (fun t => if b x t ≠ b x (t + 1) then 1 else 0) 15
    have e3 : (if b x 15 ≠ b x (15 + 1) then 1 else 0) = if b x 0 ≠ b x (0 + 1) then 1 else 0 := by
      have a0 := h.anti x 0
      have a1 := h.anti x 1
      rw [zero_add] at a0
      rw [show 15 + 1 = 1 + 15 from rfl, a0, a1]
      cases b x 0 <;> cases b x 1 <;> rfl
    omega

def iter : ℕ → ℕ → ℕ
  | 0, m => m
  | s + 1, m => iter s (rot m)

lemma W0 : ∀ v < NW, W v = W 0 → v = 0 := by decide +kernel

lemma orb0_ok : ∀ v ∈ orb0, ∃ s < 30, iter s (W v) = W 0 := by decide +kernel

lemma rotated : ∀ s, ∀ {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool), Hyp d b →
    (∃ x, iter s (msk (b x)) = W 0) → N < LIM := by
  intro s
  induction s with
  | zero =>
    rintro N d b h ⟨x, hx⟩
    obtain ⟨c, hc⟩ := conf h
    refine root1 N c ?_ (fun v hv => absurd hv List.not_mem_nil)
    intro f hf
    rw [List.mem_singleton] at hf
    exact ⟨x, by rw [hf]; exact W0 _ (c.ixlt x) ((hc x).trans hx)⟩
  | succ s ih =>
    rintro N d b h ⟨x, hx⟩
    refine ih _ _ (hyp_rot h) ⟨x, ?_⟩
    rw [msk_rot (h.anti x)]
    exact hx

theorem bound {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) : N < LIM := by
  obtain ⟨c, hc⟩ := conf h
  by_cases hx : ∃ x, c.ix x ∈ orb0
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨s, _, hs⟩ := orb0_ok _ hx
    exact rotated s d b h ⟨x, by rw [← hc x]; exact hs⟩
  · push Not at hx
    exact root2 N c (fun f hf => absurd hf List.not_mem_nil) (fun v hv x e => hx x (e ▸ hv))

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1.H1 := by
  intro N d b bd rev tri anti isl fit gr _
  have gre : 3 = OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H1.GR := by decide +kernel
  have h : OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H1.Hyp d b := by
    refine ⟨bd, ?_, tri, anti, isl, fit, fun x => (gr x).trans gre⟩
    intro x y hxy
    have h1 := rev x y hxy
    have h2 := bd x y hxy
    have h3 := bd y x hxy.symm
    omega
  have h := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H1.bound h
  rw [show OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H1_R1_H1.LIM = 86 by decide +kernel] at h
  omega

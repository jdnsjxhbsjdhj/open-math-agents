import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Proof of H2 for sync-avoiding-word-2n-2.R1.H1.R1.H3.R1.H1.R1

Credit: @AdamOl135. Parent reduction by @yizhizhangxiu (#358806).
Product-coordinate bitmask representation inspired by @yizhizhangxiu (#356291, #358186).

We normalize Fin 7 so q = 0, x = 1, y = 2, z = 3 and exterior states are E = {4, 5, 6}.
Candidate rank >= 4 maps split into 432 moving maps (index 0..431) and 14,406 fixing maps
(index 0..14405), both indexed as Cartesian products so coordinate inclusion masks compute
in O(1) GMP shifts and bitwise operations without enumerating individual maps.
We partition all 360 rank >= 4 moving maps into 76 S_3(E) orbits and close each orbit in turn
(banning previously closed orbits) via a pruned explicit-opcode branch-and-bound certificate
verified by Lean's kernel (`decide +kernel`, standard axioms only).
-/

namespace SyncAvoidingH1H2

open Finset

/-! ## Section 1: Binary tree arrays and product-coordinate bitmasks -/

inductive Vec where
  | leaf : ℕ → Vec
  | node : Vec → Vec → Vec

def Vec.WF : ℕ → Vec → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.WF d ∧ r.WF d
  | _, _ => False

def Vec.get : ℕ → Vec → ℕ → ℕ
  | 0, .leaf v, _ => v
  | d + 1, .node l r, k =>
    if k.testBit d then r.get d k else l.get d k
  | _, .leaf v, _ => v
  | 0, .node _ _, _ => 0

def Vec.set : ℕ → Vec → ℕ → ℕ → Vec
  | 0, .leaf _, _, v => .leaf v
  | d + 1, .node l r, k, v =>
    if k.testBit d then .node l (r.set d k v) else .node (l.set d k v) r
  | _, x, _, _ => x

def Vec.build : ℕ → ℕ → (ℕ → ℕ) → Vec
  | 0, base, f => .leaf (f base)
  | d + 1, base, f => .node (Vec.build d base f) (Vec.build d (base + (1 <<< d)) f)

private lemma mod_two_pow_succ (k d : ℕ) :
    k % 2 ^ (d + 1) = (if k.testBit d then 2 ^ d else 0) + k % 2 ^ d := by
  have h1 : k % 2 ^ (d + 1) = 2 ^ d * ((k / 2 ^ d) % 2) + k % 2 ^ d := by
    have hdm := Nat.div_add_mod k (2 ^ d)
    have hdm2 := Nat.div_add_mod (k / 2 ^ d) 2
    have hlt1 : k % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
    have hlt2 : (k / 2 ^ d) % 2 < 2 := Nat.mod_lt _ (by omega)
    have heq : k = (2 ^ d * ((k / 2 ^ d) % 2) + k % 2 ^ d) + 2 ^ (d + 1) * (k / 2 ^ d / 2) := by
      calc k = 2 ^ d * (k / 2 ^ d) + k % 2 ^ d := hdm.symm
        _ = 2 ^ d * (2 * (k / 2 ^ d / 2) + k / 2 ^ d % 2) + k % 2 ^ d := by rw [hdm2]
        _ = (2 ^ d * (k / 2 ^ d % 2) + k % 2 ^ d) + 2 ^ (d + 1) * (k / 2 ^ d / 2) := by
          rw [Nat.pow_succ]; ring
    conv_lhs => rw [heq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have hle : (k / 2 ^ d) % 2 ≤ 1 := by omega
    calc 2 ^ d * ((k / 2 ^ d) % 2) + k % 2 ^ d
        ≤ 2 ^ d * 1 + k % 2 ^ d := by gcongr
      _ < 2 ^ d * 1 + 2 ^ d := by omega
      _ = 2 ^ (d + 1) := by rw [Nat.pow_succ]; ring
  rw [h1, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : (k / 2 ^ d) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h : (k / 2 ^ d) % 2 = 1
  · simp [h]
  · have h0 : (k / 2 ^ d) % 2 = 0 := by omega
    simp [h0]

private lemma Vec.wf_build (d base : ℕ) (f : ℕ → ℕ) : (Vec.build d base f).WF d := by
  induction d generalizing base with
  | zero => trivial
  | succ d ih => exact ⟨ih base, ih (base + (1 <<< d))⟩

private lemma Vec.wf_set {d : ℕ} {v : Vec} (h : v.WF d) (k x : ℕ) : (v.set d k x).WF d := by
  induction d generalizing v with
  | zero =>
    cases v with
    | leaf _ => trivial
    | node _ _ => exact False.elim h
  | succ d ih =>
    cases v with
    | leaf _ => exact False.elim h
    | node l r =>
      simp only [Vec.set]
      split_ifs
      · exact ⟨h.1, ih h.2⟩
      · exact ⟨ih h.1, h.2⟩

private lemma Vec.get_build (d base : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (Vec.build d base f).get d k = f (base + k % 2 ^ d) := by
  induction d generalizing base with
  | zero => simp [Vec.build, Vec.get, Nat.mod_one]
  | succ d ih =>
    simp only [Vec.build, Vec.get]
    have hshift : (1 <<< d) = 2 ^ d := by simp [Nat.shiftLeft_eq]
    rw [mod_two_pow_succ]
    split_ifs with hb
    · rw [ih, hshift]
      congr 1; omega
    · rw [ih]
      congr 1; omega

private lemma Vec.get_set {d : ℕ} {v : Vec} (h : v.WF d) (k k' x : ℕ) :
    (v.set d k x).get d k' = if k' % 2 ^ d = k % 2 ^ d then x else v.get d k' := by
  induction d generalizing v with
  | zero =>
    cases v with
    | leaf _ => simp [Vec.set, Vec.get, Nat.mod_one]
    | node _ _ => exact False.elim h
  | succ d ih =>
    cases v with
    | leaf _ => exact False.elim h
    | node l r =>
      have hk := mod_two_pow_succ k d
      have hk' := mod_two_pow_succ k' d
      have hlt1 : k % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      have hlt2 : k' % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      simp only [Vec.set]
      cases b1 : k.testBit d <;> cases b2 : k'.testBit d
      · simp only [b1, b2, Bool.false_eq_true, ↓reduceIte, zero_add, Vec.get] at hk hk' ⊢
        rw [ih h.1]; congr 1; exact propext ⟨fun e => by omega, fun e => by omega⟩
      · simp only [b1, b2, Bool.false_eq_true, ↓reduceIte, zero_add, Vec.get] at hk hk' ⊢
        have hne : ¬ (k' % 2 ^ (d + 1) = k % 2 ^ (d + 1)) := by omega
        simp [hne]
      · simp only [b1, b2, Bool.false_eq_true, ↓reduceIte, zero_add, Vec.get] at hk hk' ⊢
        have hne : ¬ (k' % 2 ^ (d + 1) = k % 2 ^ (d + 1)) := by omega
        simp [hne]
      · simp only [b1, b2, ↓reduceIte, Vec.get] at hk hk' ⊢
        rw [ih h.2]; congr 1; exact propext ⟨fun e => by omega, fun e => by omega⟩

private lemma Vec.get_set6 {v : Vec} (h : v.WF 6) {k k' : ℕ} (hk : k < 64) (hk' : k' < 64) (x : ℕ) :
    (v.set 6 k x).get 6 k' = if k' = k then x else v.get 6 k' := by
  rw [Vec.get_set h, Nat.mod_eq_of_lt (by omega : k' < 2 ^ 6), Nat.mod_eq_of_lt (by omega : k < 2 ^ 6)]

private lemma Vec.get_build6 (f : ℕ → ℕ) {k : ℕ} (hk : k < 64) :
    (Vec.build 6 0 f).get 6 k = f k := by
  rw [Vec.get_build, zero_add, Nat.mod_eq_of_lt (by omega : k < 2 ^ 6)]

def fill (w : ℕ) (b : Bool) : ℕ := if b then (1 <<< w) - 1 else 0
def rep2 (w v : ℕ) : ℕ := v ||| (v <<< w)
def rep3 (w v : ℕ) : ℕ := v ||| (v <<< w) ||| (v <<< (2 * w))
def rep6 (w v : ℕ) : ℕ := rep2 (3 * w) (rep3 w v)
def rep7 (w v : ℕ) : ℕ :=
  let v2 := rep2 w v
  let v4 := rep2 (2 * w) v2
  v4 ||| (v2 <<< (4 * w)) ||| (v <<< (6 * w))

def pack2 (w : ℕ) (h : ℕ → ℕ) : ℕ := h 0 ||| (h 1 <<< w)
def pack3 (w : ℕ) (h : ℕ → ℕ) : ℕ := h 0 ||| (h 1 <<< w) ||| (h 2 <<< (2 * w))
def pack6 (w : ℕ) (h : ℕ → ℕ) : ℕ :=
  h 0 ||| (h 1 <<< w) ||| (h 2 <<< (2 * w)) ||| (h 3 <<< (3 * w)) ||| (h 4 <<< (4 * w)) ||| (h 5 <<< (5 * w))
def pack7 (w : ℕ) (h : ℕ → ℕ) : ℕ :=
  h 0 ||| (h 1 <<< w) ||| (h 2 <<< (2 * w)) ||| (h 3 <<< (3 * w)) |||
    (h 4 <<< (4 * w)) ||| (h 5 <<< (5 * w)) ||| (h 6 <<< (6 * w))

private lemma one_shift (w : ℕ) : (1 <<< w) = 2 ^ w := by
  simp [Nat.shiftLeft_eq]

private lemma fill_lt (w : ℕ) (b : Bool) : fill w b < 2 ^ w := by
  cases b
  · simp [fill]
  · simp only [fill, ↓reduceIte, one_shift]
    have := Nat.two_pow_pos w
    omega

private lemma testBit_fill (w : ℕ) (b : Bool) {k : ℕ} (hk : k < w) :
    (fill w b).testBit k = b := by
  cases b
  · simp [fill]
  · simp [fill, one_shift, Nat.testBit_two_pow_sub_one, hk]

private lemma or_shift_lt {w m a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ m) :
    a ||| (b <<< w) < 2 ^ (w + m) := by
  apply Nat.or_lt_two_pow
  · exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [Nat.shiftLeft_eq, Nat.pow_add, mul_comm (2 ^ w)]
    exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos w)

private lemma testBit_or_shift {w a b k : ℕ} (ha : a < 2 ^ w) :
    (a ||| (b <<< w)).testBit k = if k < w then a.testBit k else b.testBit (k - w) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : k < w
  · have hge : ¬ (w ≤ k) := by omega
    simp [h, hge]
  · have hge : w ≤ k := by omega
    have hlt : a < 2 ^ k := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge)
    simp [h, hge, Nat.testBit_lt_two_pow hlt]

private lemma pack2_lt {w : ℕ} {h : ℕ → ℕ} (hb : ∀ j < 2, h j < 2 ^ w) :
    pack2 w h < 2 ^ (2 * w) := by
  have := or_shift_lt (hb 0 (by omega)) (hb 1 (by omega))
  simpa [pack2, two_mul] using this

private lemma testBit_pack2 {w : ℕ} {h : ℕ → ℕ} (hb : ∀ j < 2, h j < 2 ^ w)
    {q r : ℕ} (hq : q < 2) (hr : r < w) :
    (pack2 w h).testBit (q * w + r) = (h q).testBit r := by
  unfold pack2
  rw [testBit_or_shift (hb 0 (by omega))]
  interval_cases q
  · rw [if_pos (by omega)]; simp
  · rw [if_neg (by omega)]; simp

private lemma pack3_lt {w : ℕ} {h : ℕ → ℕ} (hb : ∀ j < 3, h j < 2 ^ w) :
    pack3 w h < 2 ^ (3 * w) := by
  have h01 : h 0 ||| (h 1 <<< w) < 2 ^ (2 * w) := by
    simpa [two_mul] using or_shift_lt (hb 0 (by omega)) (hb 1 (by omega))
  have h012 := or_shift_lt h01 (hb 2 (by omega))
  have heq : 2 * w + w = 3 * w := by omega
  simpa [pack3, heq] using h012

private lemma testBit_pack3 {w : ℕ} {h : ℕ → ℕ} (hb : ∀ j < 3, h j < 2 ^ w)
    {q r : ℕ} (hq : q < 3) (hr : r < w) :
    (pack3 w h).testBit (q * w + r) = (h q).testBit r := by
  have h01 : h 0 ||| (h 1 <<< w) < 2 ^ (2 * w) := by
    simpa [two_mul] using or_shift_lt (hb 0 (by omega)) (hb 1 (by omega))
  unfold pack3
  rw [testBit_or_shift h01]
  interval_cases q
  · rw [if_pos (by omega), testBit_or_shift (hb 0 (by omega)), if_pos (by omega)]; simp
  · rw [if_pos (by omega), testBit_or_shift (hb 0 (by omega)), if_neg (by omega)]; simp
  · rw [if_neg (by omega)]; simp

private lemma pack6_lt {w : ℕ} {h : ℕ → ℕ} (hb : ∀ j < 6, h j < 2 ^ w) :
    pack6 w h < 2 ^ (6 * w) := by
  have h1 : h 0 ||| (h 1 <<< w) < 2 ^ (2 * w) := by
    simpa [two_mul] using or_shift_lt (hb 0 (by omega)) (hb 1 (by omega))
  have h2 : (h 0 ||| (h 1 <<< w)) ||| (h 2 <<< (2 * w)) < 2 ^ (3 * w) := by
    simpa [show 2 * w + w = 3 * w by omega] using or_shift_lt h1 (hb 2 (by omega))
  have h3 : ((h 0 ||| (h 1 <<< w)) ||| (h 2 <<< (2 * w))) ||| (h 3 <<< (3 * w)) < 2 ^ (4 * w) := by
    simpa [show 3 * w + w = 4 * w by omega] using or_shift_lt h2 (hb 3 (by omega))
  have h4 : (((h 0 ||| (h 1 <<< w)) ||| (h 2 <<< (2 * w))) ||| (h 3 <<< (3 * w))) ||| (h 4 <<< (4 * w)) < 2 ^ (5 * w) := by
    simpa [show 4 * w + w = 5 * w by omega] using or_shift_lt h3 (hb 4 (by omega))
  have h5 := or_shift_lt h4 (hb 5 (by omega))
  simpa [pack6, show 5 * w + w = 6 * w by omega] using h5

private lemma testBit_pack6 {w : ℕ} {h : ℕ → ℕ} (hb : ∀ j < 6, h j < 2 ^ w)
    {q r : ℕ} (hq : q < 6) (hr : r < w) :
    (pack6 w h).testBit (q * w + r) = (h q).testBit r := by
  have h1 : h 0 ||| (h 1 <<< w) < 2 ^ (2 * w) := by
    simpa [two_mul] using or_shift_lt (hb 0 (by omega)) (hb 1 (by omega))
  have h2 : (h 0 ||| (h 1 <<< w)) ||| (h 2 <<< (2 * w)) < 2 ^ (3 * w) := by
    simpa [show 2 * w + w = 3 * w by omega] using or_shift_lt h1 (hb 2 (by omega))
  have h3 : ((h 0 ||| (h 1 <<< w)) ||| (h 2 <<< (2 * w))) ||| (h 3 <<< (3 * w)) < 2 ^ (4 * w) := by
    simpa [show 3 * w + w = 4 * w by omega] using or_shift_lt h2 (hb 3 (by omega))
  have h4 : (((h 0 ||| (h 1 <<< w)) ||| (h 2 <<< (2 * w))) ||| (h 3 <<< (3 * w))) ||| (h 4 <<< (4 * w)) < 2 ^ (5 * w) := by
    simpa [show 4 * w + w = 5 * w by omega] using or_shift_lt h3 (hb 4 (by omega))
  unfold pack6
  rw [testBit_or_shift h4]
  interval_cases q
  · rw [if_pos (by omega), testBit_or_shift h3, if_pos (by omega), testBit_or_shift h2,
      if_pos (by omega), testBit_or_shift h1, if_pos (by omega),
      testBit_or_shift (hb 0 (by omega)), if_pos (by omega)]; simp
  · rw [if_pos (by omega), testBit_or_shift h3, if_pos (by omega), testBit_or_shift h2,
      if_pos (by omega), testBit_or_shift h1, if_pos (by omega),
      testBit_or_shift (hb 0 (by omega)), if_neg (by omega)]; simp
  · rw [if_pos (by omega), testBit_or_shift h3, if_pos (by omega), testBit_or_shift h2,
      if_pos (by omega), testBit_or_shift h1, if_neg (by omega)]; simp
  · rw [if_pos (by omega), testBit_or_shift h3, if_pos (by omega), testBit_or_shift h2,
      if_neg (by omega)]; simp
  · rw [if_pos (by omega), testBit_or_shift h3, if_neg (by omega)]; simp
  · rw [if_neg (by omega)]; simp

private lemma pack7_lt {w : ℕ} {h : ℕ → ℕ} (hb : ∀ j < 7, h j < 2 ^ w) :
    pack7 w h < 2 ^ (7 * w) := by
  have h5 : pack6 w h < 2 ^ (6 * w) := pack6_lt fun j hj => hb j (by omega)
  have h6 := or_shift_lt h5 (hb 6 (by omega))
  simpa [pack7, pack6, show 6 * w + w = 7 * w by omega] using h6

private lemma testBit_pack7 {w : ℕ} {h : ℕ → ℕ} (hb : ∀ j < 7, h j < 2 ^ w)
    {q r : ℕ} (hq : q < 7) (hr : r < w) :
    (pack7 w h).testBit (q * w + r) = (h q).testBit r := by
  have h5 : pack6 w h < 2 ^ (6 * w) := pack6_lt fun j hj => hb j (by omega)
  have heq : pack7 w h = pack6 w h ||| (h 6 <<< (6 * w)) := rfl
  rw [heq, testBit_or_shift h5]
  by_cases h6 : q = 6
  · subst h6
    simp [show ¬ (6 * w + r < 6 * w) by omega]
  · have hlt : q * w + r < 6 * w := by
      have : q ≤ 5 := by omega
      nlinarith
    simp [hlt, testBit_pack6 (fun j hj => hb j (by omega)) (show q < 6 by omega) hr]

private lemma rep2_lt {w v : ℕ} (hv : v < 2 ^ w) : rep2 w v < 2 ^ (2 * w) :=
  pack2_lt (h := fun _ => v) (fun _ _ => hv)

private lemma testBit_rep2 {w v k : ℕ} (hv : v < 2 ^ w) (hk : k < 2 * w) :
    (rep2 w v).testBit k = v.testBit (k % w) := by
  have hw : 0 < w := by omega
  have hq : k / w < 2 := by rw [Nat.div_lt_iff_lt_mul hw]; omega
  have hr : k % w < w := Nat.mod_lt k hw
  have hdiv : (k / w) * w + k % w = k := by
    rw [mul_comm]; exact Nat.div_add_mod k w
  have := testBit_pack2 (w := w) (h := fun _ => v) (fun _ _ => hv) hq hr
  simpa [rep2, pack2, hdiv] using this

private lemma rep3_lt {w v : ℕ} (hv : v < 2 ^ w) : rep3 w v < 2 ^ (3 * w) :=
  pack3_lt (h := fun _ => v) (fun _ _ => hv)

private lemma testBit_rep3 {w v k : ℕ} (hv : v < 2 ^ w) (hk : k < 3 * w) :
    (rep3 w v).testBit k = v.testBit (k % w) := by
  have hw : 0 < w := by omega
  have hq : k / w < 3 := by rw [Nat.div_lt_iff_lt_mul hw]; omega
  have hr : k % w < w := Nat.mod_lt k hw
  have hdiv : (k / w) * w + k % w = k := by
    rw [mul_comm]; exact Nat.div_add_mod k w
  have := testBit_pack3 (w := w) (h := fun _ => v) (fun _ _ => hv) hq hr
  simpa [rep3, pack3, hdiv] using this

private lemma rep6_lt {w v : ℕ} (hv : v < 2 ^ w) : rep6 w v < 2 ^ (6 * w) := by
  have := rep2_lt (rep3_lt hv)
  simpa [rep6, show 2 * (3 * w) = 6 * w by omega] using this

private lemma testBit_rep6 {w v k : ℕ} (hv : v < 2 ^ w) (hk : k < 6 * w) :
    (rep6 w v).testBit k = v.testBit (k % w) := by
  unfold rep6
  rw [testBit_rep2 (rep3_lt hv) (by omega), testBit_rep3 hv (Nat.mod_lt k (by omega))]
  congr 1
  exact Nat.mod_mod_of_dvd k (dvd_mul_left w 3)

private lemma rep7_lt {w v : ℕ} (hv : v < 2 ^ w) : rep7 w v < 2 ^ (7 * w) := by
  unfold rep7
  dsimp only
  have hv2 : rep2 w v < 2 ^ (2 * w) := rep2_lt hv
  have hv4 : rep2 (2 * w) (rep2 w v) < 2 ^ (4 * w) := by
    simpa [show 2 * (2 * w) = 4 * w by omega] using rep2_lt hv2
  have hv6 : rep2 (2 * w) (rep2 w v) ||| (rep2 w v <<< (4 * w)) < 2 ^ (6 * w) := by
    simpa [show 4 * w + 2 * w = 6 * w by omega] using or_shift_lt hv4 hv2
  simpa [show 6 * w + w = 7 * w by omega] using or_shift_lt hv6 hv

private lemma testBit_rep7 {w v k : ℕ} (hv : v < 2 ^ w) (hk : k < 7 * w) :
    (rep7 w v).testBit k = v.testBit (k % w) := by
  unfold rep7
  dsimp only
  have hw : 0 < w := by omega
  have hv2 : rep2 w v < 2 ^ (2 * w) := rep2_lt hv
  have hv4 : rep2 (2 * w) (rep2 w v) < 2 ^ (4 * w) := by
    simpa [show 2 * (2 * w) = 4 * w by omega] using rep2_lt hv2
  have hv6 : rep2 (2 * w) (rep2 w v) ||| (rep2 w v <<< (4 * w)) < 2 ^ (6 * w) := by
    simpa [show 4 * w + 2 * w = 6 * w by omega] using or_shift_lt hv4 hv2
  rw [testBit_or_shift hv6]
  by_cases h6 : k < 6 * w
  · simp only [h6, ↓reduceIte, testBit_or_shift hv4]
    by_cases h4 : k < 4 * w
    · simp only [h4, ↓reduceIte]
      rw [testBit_rep2 hv2 (by omega), testBit_rep2 hv (Nat.mod_lt k (by omega))]
      congr 1; exact Nat.mod_mod_of_dvd k (dvd_mul_left w 2)
    · simp only [h4, ↓reduceIte]
      rw [testBit_rep2 hv (by omega)]
      congr 1
      have hge : 4 * w ≤ k := by omega
      have hadd : (k - 4 * w) + 4 * w = k := Nat.sub_add_cancel hge
      have := Nat.add_mul_mod_self_right (k - 4 * w) 4 w
      rw [hadd] at this
      exact this.symm
  · simp only [h6, ↓reduceIte]
    congr 1
    have hltw : k - 6 * w < w := by omega
    have hge : 6 * w ≤ k := by omega
    have hadd : (k - 6 * w) + 6 * w = k := Nat.sub_add_cancel hge
    have := Nat.add_mul_mod_self_right (k - 6 * w) 6 w
    rw [hadd, Nat.mod_eq_of_lt hltw] at this
    exact this.symm

/-! ## Section 2: Moving & Fixing Product Spaces -/

def movFull : ℕ := (1 <<< 432) - 1
def fixFull : ℕ := (1 <<< 14406) - 1

def movCoordRaw (i t : ℕ) : ℕ :=
  match i with
  | 0 => pack2 216 fun j => fill 216 (t.testBit (j + 1))
  | 4 => rep2 216 (pack6 36 fun j => fill 36 (t.testBit (j + 1)))
  | 5 => rep2 216 (rep6 36 (pack6 6 fun j => fill 6 (t.testBit (j + 1))))
  | 6 => rep2 216 (rep6 36 (rep6 6 (pack6 1 fun j => fill 1 (t.testBit (j + 1)))))
  | _ => fill 432 (t.testBit 0)

def fixCoordRaw (i t : ℕ) : ℕ :=
  match i with
  | 0 => fill 14406 (t.testBit 0)
  | 1 => pack2 7203 fun j => fill 7203 (t.testBit (j + 1))
  | 2 => rep2 7203 (pack3 2401 fun j => fill 2401 (t.testBit (j + 1)))
  | 3 => rep2 7203 (rep3 2401 (pack7 343 fun j => fill 343 (t.testBit j)))
  | 4 => rep2 7203 (rep3 2401 (rep7 343 (pack7 49 fun j => fill 49 (t.testBit j))))
  | 5 => rep2 7203 (rep3 2401 (rep7 343 (rep7 49 (pack7 7 fun j => fill 7 (t.testBit j)))))
  | 6 => rep2 7203 (rep3 2401 (rep7 343 (rep7 49 (rep7 7 (pack7 1 fun j => fill 1 (t.testBit j))))))
  | _ => 0

def movC0 : Vec := Vec.build 7 0 (movCoordRaw 0)
def movC4 : Vec := Vec.build 7 0 (movCoordRaw 4)
def movC5 : Vec := Vec.build 7 0 (movCoordRaw 5)
def movC6 : Vec := Vec.build 7 0 (movCoordRaw 6)

def fixC1 : Vec := Vec.build 7 0 (fixCoordRaw 1)
def fixC2 : Vec := Vec.build 7 0 (fixCoordRaw 2)
def fixC3 : Vec := Vec.build 7 0 (fixCoordRaw 3)
def fixC4 : Vec := Vec.build 7 0 (fixCoordRaw 4)
def fixC5 : Vec := Vec.build 7 0 (fixCoordRaw 5)
def fixC6 : Vec := Vec.build 7 0 (fixCoordRaw 6)

def movCoord (i t : ℕ) : ℕ :=
  match i with
  | 0 => movC0.get 7 t
  | 4 => movC4.get 7 t
  | 5 => movC5.get 7 t
  | 6 => movC6.get 7 t
  | _ => if t.testBit 0 then movFull else 0

def fixCoord (i t : ℕ) : ℕ :=
  match i with
  | 0 => if t.testBit 0 then fixFull else 0
  | 1 => fixC1.get 7 t
  | 2 => fixC2.get 7 t
  | 3 => fixC3.get 7 t
  | 4 => fixC4.get 7 t
  | 5 => fixC5.get 7 t
  | 6 => fixC6.get 7 t
  | _ => 0

private lemma movCoord_eq_raw (i : Fin 7) {t : ℕ} (ht : t < 128) :
    movCoord i.val t = movCoordRaw i.val t := by
  have hm : t % 128 = t := Nat.mod_eq_of_lt ht
  fin_cases i
  · simp [movCoord, movC0, Vec.get_build, hm]
  · simp [movCoord, movCoordRaw, fill, movFull]
  · simp [movCoord, movCoordRaw, fill, movFull]
  · simp [movCoord, movCoordRaw, fill, movFull]
  · simp [movCoord, movC4, Vec.get_build, hm]
  · simp [movCoord, movC5, Vec.get_build, hm]
  · simp [movCoord, movC6, Vec.get_build, hm]

private lemma fixCoord_eq_raw (i : Fin 7) {t : ℕ} (ht : t < 128) :
    fixCoord i.val t = fixCoordRaw i.val t := by
  have hm : t % 128 = t := Nat.mod_eq_of_lt ht
  fin_cases i
  · simp [fixCoord, fixCoordRaw, fill, fixFull]
  · simp [fixCoord, fixC1, Vec.get_build, hm]
  · simp [fixCoord, fixC2, Vec.get_build, hm]
  · simp [fixCoord, fixC3, Vec.get_build, hm]
  · simp [fixCoord, fixC4, Vec.get_build, hm]
  · simp [fixCoord, fixC5, Vec.get_build, hm]
  · simp [fixCoord, fixC6, Vec.get_build, hm]

def MovSpec (f : Fin 7 → Fin 7) : Prop :=
  (f 0 = 1 ∨ f 0 = 2) ∧ ∀ p : Fin 7, f p = 0 ↔ p = 1 ∨ p = 2 ∨ p = 3

def FixSpec (f : Fin 7 → Fin 7) : Prop :=
  f 0 = 0 ∧ (f 1 = 1 ∨ f 1 = 2) ∧ (f 2 = 1 ∨ f 2 = 2 ∨ f 2 = 3)

def movCode (f : Fin 7 → Fin 7) : ℕ :=
  ((f 0).val - 1) * 216 + ((f 4).val - 1) * 36 + ((f 5).val - 1) * 6 + ((f 6).val - 1)

def fixCode (f : Fin 7 → Fin 7) : ℕ :=
  ((f 1).val - 1) * 7203 + ((f 2).val - 1) * 2401 +
    (f 3).val * 343 + (f 4).val * 49 + (f 5).val * 7 + (f 6).val

private lemma movCode_lt {f : Fin 7 → Fin 7} (hf : MovSpec f) : movCode f < 432 := by
  have h0 : (f 0).val = 1 ∨ (f 0).val = 2 := by rcases hf.1 with h | h <;> simp [h]
  have h4 : 1 ≤ (f 4).val ∧ (f 4).val ≤ 6 := by
    have : f 4 ≠ 0 := fun e => by have := (hf.2 4).mp e; revert this; decide
    exact ⟨Nat.pos_of_ne_zero (fun h => this (Fin.ext h)), by omega⟩
  have h5 : 1 ≤ (f 5).val ∧ (f 5).val ≤ 6 := by
    have : f 5 ≠ 0 := fun e => by have := (hf.2 5).mp e; revert this; decide
    exact ⟨Nat.pos_of_ne_zero (fun h => this (Fin.ext h)), by omega⟩
  have h6 : 1 ≤ (f 6).val ∧ (f 6).val ≤ 6 := by
    have : f 6 ≠ 0 := fun e => by have := (hf.2 6).mp e; revert this; decide
    exact ⟨Nat.pos_of_ne_zero (fun h => this (Fin.ext h)), by omega⟩
  unfold movCode; omega

private lemma fixCode_lt {f : Fin 7 → Fin 7} (hf : FixSpec f) : fixCode f < 14406 := by
  have h1 : (f 1).val = 1 ∨ (f 1).val = 2 := by rcases hf.2.1 with h | h <;> simp [h]
  have h2 : (f 2).val = 1 ∨ (f 2).val = 2 ∨ (f 2).val = 3 := by
    rcases hf.2.2 with h | h | h <;> simp [h]
  have h3 := (f 3).isLt; have h4 := (f 4).isLt; have h5 := (f 5).isLt; have h6 := (f 6).isLt
  unfold fixCode; omega

private lemma testBit_movCoord {f : Fin 7 → Fin 7} (hf : MovSpec f) (i : Fin 7)
    {t : ℕ} (ht : t < 128) :
    (movCoord i.val t).testBit (movCode f) = t.testBit (f i).val := by
  rw [movCoord_eq_raw i ht]
  have hlt := movCode_lt hf
  have h0 : (f 0).val = 1 ∨ (f 0).val = 2 := by rcases hf.1 with h | h <;> simp [h]
  have h1 : f 1 = 0 := (hf.2 1).mpr (.inl rfl)
  have h2 : f 2 = 0 := (hf.2 2).mpr (.inr (.inl rfl))
  have h3 : f 3 = 0 := (hf.2 3).mpr (.inr (.inr rfl))
  have h4 : 1 ≤ (f 4).val ∧ (f 4).val ≤ 6 := by
    have : f 4 ≠ 0 := fun e => by have := (hf.2 4).mp e; revert this; decide
    exact ⟨Nat.pos_of_ne_zero (fun h => this (Fin.ext h)), by omega⟩
  have h5 : 1 ≤ (f 5).val ∧ (f 5).val ≤ 6 := by
    have : f 5 ≠ 0 := fun e => by have := (hf.2 5).mp e; revert this; decide
    exact ⟨Nat.pos_of_ne_zero (fun h => this (Fin.ext h)), by omega⟩
  have h6 : 1 ≤ (f 6).val ∧ (f 6).val ≤ 6 := by
    have : f 6 ≠ 0 := fun e => by have := (hf.2 6).mp e; revert this; decide
    exact ⟨Nat.pos_of_ne_zero (fun h => this (Fin.ext h)), by omega⟩
  fin_cases i
  · change (movCoordRaw 0 t).testBit (movCode f) = t.testBit (f 0).val
    simp only [movCoordRaw]
    have hsplit : movCode f = ((f 0).val - 1) * 216 + (((f 4).val - 1) * 36 + ((f 5).val - 1) * 6 + ((f 6).val - 1)) := by
      unfold movCode; omega
    rw [hsplit, testBit_pack2 (fun _ _ => fill_lt 216 _) (by omega) (by omega),
      testBit_fill 216 _ (by omega)]
    congr 1; omega
  · change (movCoordRaw 1 t).testBit (movCode f) = t.testBit (f 1).val
    simp [movCoordRaw, testBit_fill 432 _ hlt, h1]
  · change (movCoordRaw 2 t).testBit (movCode f) = t.testBit (f 2).val
    simp [movCoordRaw, testBit_fill 432 _ hlt, h2]
  · change (movCoordRaw 3 t).testBit (movCode f) = t.testBit (f 3).val
    simp [movCoordRaw, testBit_fill 432 _ hlt, h3]
  · change (movCoordRaw 4 t).testBit (movCode f) = t.testBit (f 4).val
    simp only [movCoordRaw]
    have hm1 : movCode f % 216 = ((f 4).val - 1) * 36 + (((f 5).val - 1) * 6 + ((f 6).val - 1)) := by
      unfold movCode; omega
    rw [testBit_rep2 (pack6_lt fun _ _ => fill_lt 36 _) (by omega), hm1,
      testBit_pack6 (fun _ _ => fill_lt 36 _) (by omega) (by omega),
      testBit_fill 36 _ (by omega)]
    congr 1; omega
  · change (movCoordRaw 5 t).testBit (movCode f) = t.testBit (f 5).val
    simp only [movCoordRaw]
    have hm1 : movCode f % 216 % 36 = ((f 5).val - 1) * 6 + ((f 6).val - 1) := by
      unfold movCode; omega
    rw [testBit_rep2 (rep6_lt (pack6_lt fun _ _ => fill_lt 6 _)) (by omega),
      testBit_rep6 (pack6_lt fun _ _ => fill_lt 6 _) (Nat.mod_lt _ (by omega)), hm1,
      testBit_pack6 (fun _ _ => fill_lt 6 _) (by omega) (by omega),
      testBit_fill 6 _ (by omega)]
    congr 1; omega
  · change (movCoordRaw 6 t).testBit (movCode f) = t.testBit (f 6).val
    simp only [movCoordRaw]
    have hm1 : movCode f % 216 % 36 % 6 = ((f 6).val - 1) * 1 + 0 := by
      unfold movCode; omega
    rw [testBit_rep2 (rep6_lt (rep6_lt (pack6_lt fun _ _ => fill_lt 1 _))) (by omega),
      testBit_rep6 (rep6_lt (pack6_lt fun _ _ => fill_lt 1 _)) (Nat.mod_lt _ (by omega)),
      testBit_rep6 (pack6_lt fun _ _ => fill_lt 1 _) (Nat.mod_lt _ (by omega)), hm1,
      testBit_pack6 (fun _ _ => fill_lt 1 _) (by omega) (by omega),
      testBit_fill 1 _ (by omega)]
    congr 1; omega

private lemma testBit_fixCoord {f : Fin 7 → Fin 7} (hf : FixSpec f) (i : Fin 7)
    {t : ℕ} (ht : t < 128) :
    (fixCoord i.val t).testBit (fixCode f) = t.testBit (f i).val := by
  rw [fixCoord_eq_raw i ht]
  have hlt := fixCode_lt hf
  have h0 := hf.1
  have h1 : (f 1).val = 1 ∨ (f 1).val = 2 := by rcases hf.2.1 with h | h <;> simp [h]
  have h2 : (f 2).val = 1 ∨ (f 2).val = 2 ∨ (f 2).val = 3 := by
    rcases hf.2.2 with h | h | h <;> simp [h]
  have h3 := (f 3).isLt; have h4 := (f 4).isLt; have h5 := (f 5).isLt; have h6 := (f 6).isLt
  fin_cases i
  · change (fixCoordRaw 0 t).testBit (fixCode f) = t.testBit (f 0).val
    simp [fixCoordRaw, testBit_fill 14406 _ hlt, h0]
  · change (fixCoordRaw 1 t).testBit (fixCode f) = t.testBit (f 1).val
    simp only [fixCoordRaw]
    have hs : fixCode f = ((f 1).val - 1) * 7203 +
        (((f 2).val - 1) * 2401 + (f 3).val * 343 + (f 4).val * 49 + (f 5).val * 7 + (f 6).val) := by
      unfold fixCode; omega
    rw [hs, testBit_pack2 (fun _ _ => fill_lt 7203 _) (by omega) (by omega),
      testBit_fill 7203 _ (by omega)]
    congr 1; omega
  · change (fixCoordRaw 2 t).testBit (fixCode f) = t.testBit (f 2).val
    simp only [fixCoordRaw]
    have hm : fixCode f % 7203 = ((f 2).val - 1) * 2401 +
        ((f 3).val * 343 + (f 4).val * 49 + (f 5).val * 7 + (f 6).val) := by
      unfold fixCode; omega
    rw [testBit_rep2 (pack3_lt fun _ _ => fill_lt 2401 _) (by omega), hm,
      testBit_pack3 (fun _ _ => fill_lt 2401 _) (by omega) (by omega),
      testBit_fill 2401 _ (by omega)]
    congr 1; omega
  · change (fixCoordRaw 3 t).testBit (fixCode f) = t.testBit (f 3).val
    simp only [fixCoordRaw]
    have hm : fixCode f % 7203 % 2401 = (f 3).val * 343 + ((f 4).val * 49 + (f 5).val * 7 + (f 6).val) := by
      unfold fixCode; omega
    rw [testBit_rep2 (rep3_lt (pack7_lt fun _ _ => fill_lt 343 _)) (by omega),
      testBit_rep3 (pack7_lt fun _ _ => fill_lt 343 _) (Nat.mod_lt _ (by omega)), hm,
      testBit_pack7 (fun _ _ => fill_lt 343 _) h3 (by omega),
      testBit_fill 343 _ (by omega)]
  · change (fixCoordRaw 4 t).testBit (fixCode f) = t.testBit (f 4).val
    simp only [fixCoordRaw]
    have hm : fixCode f % 7203 % 2401 % 343 = (f 4).val * 49 + ((f 5).val * 7 + (f 6).val) := by
      unfold fixCode; omega
    rw [testBit_rep2 (rep3_lt (rep7_lt (pack7_lt fun _ _ => fill_lt 49 _))) (by omega),
      testBit_rep3 (rep7_lt (pack7_lt fun _ _ => fill_lt 49 _)) (Nat.mod_lt _ (by omega)),
      testBit_rep7 (pack7_lt fun _ _ => fill_lt 49 _) (Nat.mod_lt _ (by omega)), hm,
      testBit_pack7 (fun _ _ => fill_lt 49 _) h4 (by omega),
      testBit_fill 49 _ (by omega)]
  · change (fixCoordRaw 5 t).testBit (fixCode f) = t.testBit (f 5).val
    simp only [fixCoordRaw]
    have hm : fixCode f % 7203 % 2401 % 343 % 49 = (f 5).val * 7 + (f 6).val := by
      unfold fixCode; omega
    rw [testBit_rep2 (rep3_lt (rep7_lt (rep7_lt (pack7_lt fun _ _ => fill_lt 7 _)))) (by omega),
      testBit_rep3 (rep7_lt (rep7_lt (pack7_lt fun _ _ => fill_lt 7 _))) (Nat.mod_lt _ (by omega)),
      testBit_rep7 (rep7_lt (pack7_lt fun _ _ => fill_lt 7 _)) (Nat.mod_lt _ (by omega)),
      testBit_rep7 (pack7_lt fun _ _ => fill_lt 7 _) (Nat.mod_lt _ (by omega)), hm,
      testBit_pack7 (fun _ _ => fill_lt 7 _) h5 h6,
      testBit_fill 7 _ h6]
  · change (fixCoordRaw 6 t).testBit (fixCode f) = t.testBit (f 6).val
    simp only [fixCoordRaw]
    have hm : fixCode f % 7203 % 2401 % 343 % 49 % 7 = (f 6).val * 1 + 0 := by
      unfold fixCode; omega
    rw [testBit_rep2 (rep3_lt (rep7_lt (rep7_lt (rep7_lt (pack7_lt fun _ _ => fill_lt 1 _))))) (by omega),
      testBit_rep3 (rep7_lt (rep7_lt (rep7_lt (pack7_lt fun _ _ => fill_lt 1 _)))) (Nat.mod_lt _ (by omega)),
      testBit_rep7 (rep7_lt (rep7_lt (pack7_lt fun _ _ => fill_lt 1 _))) (Nat.mod_lt _ (by omega)),
      testBit_rep7 (rep7_lt (pack7_lt fun _ _ => fill_lt 1 _)) (Nat.mod_lt _ (by omega)),
      testBit_rep7 (pack7_lt fun _ _ => fill_lt 1 _) (Nat.mod_lt _ (by omega)), hm,
      testBit_pack7 (fun _ _ => fill_lt 1 _) h6 (by omega),
      testBit_fill 1 _ (by omega)]

/-! ## Section 3: Set Masks, Fits, Rank >= 4, and State Cuts -/

def ofMask (m : ℕ) : Finset (Fin 7) := Finset.univ.filter fun i : Fin 7 => m.testBit i.val
def oddMask (k : ℕ) : Finset (Fin 7) := ofMask (2 * k + 1)
def tMask (tc : ℕ) : ℕ := if tc == 64 then 126 else 2 * tc + 1

private lemma mem_ofMask {m : ℕ} {i : Fin 7} : i ∈ ofMask m ↔ m.testBit i.val = true := by
  simp [ofMask]

private lemma testBit_movFull {k : ℕ} (hk : k < 432) : movFull.testBit k = true := by
  rw [movFull, one_shift, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk

private lemma testBit_fixFull {k : ℕ} (hk : k < 14406) : fixFull.testBit k = true := by
  rw [fixFull, one_shift, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk

private lemma testBit_ite_and (b : Bool) (a c k : ℕ) :
    (if b then a &&& c else a).testBit k = true ↔ a.testBit k = true ∧ (b = true → c.testBit k = true) := by
  cases b <;> simp [Nat.testBit_and]

private lemma testBit_ite_or (b : Bool) (a c k : ℕ) :
    (if b then a ||| c else a).testBit k = true ↔ a.testBit k = true ∨ (b = true ∧ c.testBit k = true) := by
  cases b <;> simp [Nat.testBit_or]

def movFits (sm tm : ℕ) : ℕ :=
  if ((sm &&& 14) != 0) && !(tm.testBit 0) then 0
  else
    let a := if sm.testBit 0 then movCoord 0 tm else movFull
    let a := if sm.testBit 4 then a &&& movCoord 4 tm else a
    let a := if sm.testBit 5 then a &&& movCoord 5 tm else a
    if sm.testBit 6 then a &&& movCoord 6 tm else a

def fixFits (sm tm : ℕ) : ℕ :=
  if sm.testBit 0 && !(tm.testBit 0) then 0
  else
    let a := if sm.testBit 1 then fixCoord 1 tm else fixFull
    let a := if sm.testBit 2 then a &&& fixCoord 2 tm else a
    let a := if sm.testBit 3 then a &&& fixCoord 3 tm else a
    let a := if sm.testBit 4 then a &&& fixCoord 4 tm else a
    let a := if sm.testBit 5 then a &&& fixCoord 5 tm else a
    if sm.testBit 6 then a &&& fixCoord 6 tm else a

private lemma and14_ne_zero (sm : ℕ) :
    ((sm &&& 14) != 0) = (sm.testBit 1 || sm.testBit 2 || sm.testBit 3) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, Bool.or_eq_true]
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne; apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j < 4
    · interval_cases j
      · simp
      · simp [Bool.eq_false_iff.mpr h.1.1]
      · simp [Bool.eq_false_iff.mpr h.1.2]
      · simp [Bool.eq_false_iff.mpr h.2]
    · have : (14 : ℕ).testBit j = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by decide : 14 < 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  · rintro ((h1 | h2) | h3) hz
    · have := congrArg (fun n => n.testBit 1) hz; rw [Nat.testBit_and, h1] at this; revert this; decide
    · have := congrArg (fun n => n.testBit 2) hz; rw [Nat.testBit_and, h2] at this; revert this; decide
    · have := congrArg (fun n => n.testBit 3) hz; rw [Nat.testBit_and, h3] at this; revert this; decide

private lemma testBit_movFits {f : Fin 7 → Fin 7} (hf : MovSpec f)
    {sm tm : ℕ} (htm : tm < 128) :
    (movFits sm tm).testBit (movCode f) = true ↔ (ofMask sm).image f ⊆ ofMask tm := by
  rw [Finset.image_subset_iff]
  have hlt := movCode_lt hf
  have h1 : f 1 = 0 := (hf.2 1).mpr (.inl rfl)
  have h2 : f 2 = 0 := (hf.2 2).mpr (.inr (.inl rfl))
  have h3 : f 3 = 0 := (hf.2 3).mpr (.inr (.inr rfl))
  have hc0 : (movCoord 0 tm).testBit (movCode f) = tm.testBit (f 0).val := testBit_movCoord hf 0 htm
  have hc4 : (movCoord 4 tm).testBit (movCode f) = tm.testBit (f 4).val := testBit_movCoord hf 4 htm
  have hc5 : (movCoord 5 tm).testBit (movCode f) = tm.testBit (f 5).val := testBit_movCoord hf 5 htm
  have hc6 : (movCoord 6 tm).testBit (movCode f) = tm.testBit (f 6).val := testBit_movCoord hf 6 htm
  have hall : (∀ i ∈ ofMask sm, f i ∈ ofMask tm) ↔
      (sm.testBit 0 = true → tm.testBit (f 0).val = true) ∧
      (sm.testBit 1 = true → tm.testBit 0 = true) ∧
      (sm.testBit 2 = true → tm.testBit 0 = true) ∧
      (sm.testBit 3 = true → tm.testBit 0 = true) ∧
      (sm.testBit 4 = true → tm.testBit (f 4).val = true) ∧
      (sm.testBit 5 = true → tm.testBit (f 5).val = true) ∧
      (sm.testBit 6 = true → tm.testBit (f 6).val = true) := by
    constructor
    · intro h
      refine ⟨fun hb => mem_ofMask.mp (h 0 (mem_ofMask.mpr hb)),
              fun hb => by have := mem_ofMask.mp (h 1 (mem_ofMask.mpr hb)); simpa [h1] using this,
              fun hb => by have := mem_ofMask.mp (h 2 (mem_ofMask.mpr hb)); simpa [h2] using this,
              fun hb => by have := mem_ofMask.mp (h 3 (mem_ofMask.mpr hb)); simpa [h3] using this,
              fun hb => mem_ofMask.mp (h 4 (mem_ofMask.mpr hb)),
              fun hb => mem_ofMask.mp (h 5 (mem_ofMask.mpr hb)),
              fun hb => mem_ofMask.mp (h 6 (mem_ofMask.mpr hb))⟩
    · rintro ⟨a0, a1, a2, a3, a4, a5, a6⟩ i hi
      rw [mem_ofMask] at hi ⊢
      fin_cases i
      · exact a0 hi
      · simpa [h1] using a1 hi
      · simpa [h2] using a2 hi
      · simpa [h3] using a3 hi
      · exact a4 hi
      · exact a5 hi
      · exact a6 hi
  rw [hall]
  unfold movFits
  rw [and14_ne_zero]
  have hmf := testBit_movFull hlt
  generalize movFull = M at hmf ⊢
  generalize movCoord 0 tm = c0 at hc0 ⊢
  generalize movCoord 4 tm = c4 at hc4 ⊢
  generalize movCoord 5 tm = c5 at hc5 ⊢
  generalize movCoord 6 tm = c6 at hc6 ⊢
  cases ht0 : tm.testBit 0 <;> cases hs0 : sm.testBit 0
  · cases h1 : sm.testBit 1 <;> cases h2 : sm.testBit 2 <;> cases h3 : sm.testBit 3 <;>
      simp only [testBit_ite_and, hmf, hc0, hc4, hc5, hc6, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
        Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit,
        true_and, and_true, false_and, and_false, true_implies, false_implies,
        IsEmpty.forall_iff, and_assoc]
  · cases h1 : sm.testBit 1 <;> cases h2 : sm.testBit 2 <;> cases h3 : sm.testBit 3 <;>
      simp only [testBit_ite_and, hmf, hc0, hc4, hc5, hc6, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
        Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit,
        true_and, and_true, false_and, and_false, true_implies, false_implies,
        IsEmpty.forall_iff, and_assoc]
  · simp only [testBit_ite_and, hmf, hc0, hc4, hc5, hc6, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte,
      true_and, and_true, false_and, and_false, true_implies, false_implies,
      implies_true, IsEmpty.forall_iff, and_assoc]
  · simp only [testBit_ite_and, hmf, hc0, hc4, hc5, hc6, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte,
      true_and, and_true, false_and, and_false, true_implies, false_implies,
      implies_true, IsEmpty.forall_iff, and_assoc]

private lemma testBit_fixFits {f : Fin 7 → Fin 7} (hf : FixSpec f)
    {sm tm : ℕ} (htm : tm < 128) :
    (fixFits sm tm).testBit (fixCode f) = true ↔ (ofMask sm).image f ⊆ ofMask tm := by
  rw [Finset.image_subset_iff]
  have hlt := fixCode_lt hf
  have h0 := hf.1
  have hc1 : (fixCoord 1 tm).testBit (fixCode f) = tm.testBit (f 1).val := testBit_fixCoord hf 1 htm
  have hc2 : (fixCoord 2 tm).testBit (fixCode f) = tm.testBit (f 2).val := testBit_fixCoord hf 2 htm
  have hc3 : (fixCoord 3 tm).testBit (fixCode f) = tm.testBit (f 3).val := testBit_fixCoord hf 3 htm
  have hc4 : (fixCoord 4 tm).testBit (fixCode f) = tm.testBit (f 4).val := testBit_fixCoord hf 4 htm
  have hc5 : (fixCoord 5 tm).testBit (fixCode f) = tm.testBit (f 5).val := testBit_fixCoord hf 5 htm
  have hc6 : (fixCoord 6 tm).testBit (fixCode f) = tm.testBit (f 6).val := testBit_fixCoord hf 6 htm
  have hall : (∀ i ∈ ofMask sm, f i ∈ ofMask tm) ↔
      (sm.testBit 0 = true → tm.testBit 0 = true) ∧
      (sm.testBit 1 = true → tm.testBit (f 1).val = true) ∧
      (sm.testBit 2 = true → tm.testBit (f 2).val = true) ∧
      (sm.testBit 3 = true → tm.testBit (f 3).val = true) ∧
      (sm.testBit 4 = true → tm.testBit (f 4).val = true) ∧
      (sm.testBit 5 = true → tm.testBit (f 5).val = true) ∧
      (sm.testBit 6 = true → tm.testBit (f 6).val = true) := by
    constructor
    · intro h
      refine ⟨fun hb => by have := mem_ofMask.mp (h 0 (mem_ofMask.mpr hb)); simpa [h0] using this,
              fun hb => mem_ofMask.mp (h 1 (mem_ofMask.mpr hb)),
              fun hb => mem_ofMask.mp (h 2 (mem_ofMask.mpr hb)),
              fun hb => mem_ofMask.mp (h 3 (mem_ofMask.mpr hb)),
              fun hb => mem_ofMask.mp (h 4 (mem_ofMask.mpr hb)),
              fun hb => mem_ofMask.mp (h 5 (mem_ofMask.mpr hb)),
              fun hb => mem_ofMask.mp (h 6 (mem_ofMask.mpr hb))⟩
    · rintro ⟨a0, a1, a2, a3, a4, a5, a6⟩ i hi
      rw [mem_ofMask] at hi ⊢
      fin_cases i
      · simpa [h0] using a0 hi
      · exact a1 hi
      · exact a2 hi
      · exact a3 hi
      · exact a4 hi
      · exact a5 hi
      · exact a6 hi
  rw [hall]
  unfold fixFits
  have hff := testBit_fixFull hlt
  generalize fixFull = F at hff ⊢
  generalize fixCoord 1 tm = c1 at hc1 ⊢
  generalize fixCoord 2 tm = c2 at hc2 ⊢
  generalize fixCoord 3 tm = c3 at hc3 ⊢
  generalize fixCoord 4 tm = c4 at hc4 ⊢
  generalize fixCoord 5 tm = c5 at hc5 ⊢
  generalize fixCoord 6 tm = c6 at hc6 ⊢
  cases ht0 : tm.testBit 0 <;> cases hs0 : sm.testBit 0 <;> cases hs1 : sm.testBit 1 <;>
    simp only [testBit_ite_and, hff, hc1, hc2, hc3, hc4, hc5, hc6, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit,
      true_and, and_true, false_and, and_false, true_implies, false_implies,
      IsEmpty.forall_iff, and_assoc]

def triples0 : List ℕ := [7, 11, 13, 19, 21, 25, 35, 37, 41, 49, 67, 69, 73, 81, 97]

def unionList (l : List ℕ) (g : ℕ → ℕ) : ℕ :=
  l.foldl (fun acc x => acc ||| g x) 0

private lemma testBit_foldl_or (l : List ℕ) (g : ℕ → ℕ) (acc k : ℕ) :
    (l.foldl (fun a x => a ||| g x) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ x ∈ l, (g x).testBit k = true := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨x, hx, hg⟩)
      · exact .inl h
      · exact .inr ⟨a, .inl rfl, h⟩
      · exact .inr ⟨x, .inr hx, hg⟩
    · rintro (h | ⟨x, rfl | hx, hg⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr hg)
      · exact .inr ⟨x, hx, hg⟩

private lemma testBit_unionList (l : List ℕ) (g : ℕ → ℕ) (k : ℕ) :
    (unionList l g).testBit k = true ↔ ∃ x ∈ l, (g x).testBit k = true := by
  unfold unionList
  rw [testBit_foldl_or]
  simp

def movRank4 : ℕ := movFull ^^^ unionList triples0 (movFits 127)
def fixRank4 : ℕ := fixFull ^^^ unionList triples0 (fixFits 127)

private lemma triples0_card : ∀ t ∈ triples0, t < 128 ∧ (ofMask t).card = 3 := by decide
private lemma ofMask_127 : ofMask 127 = Finset.univ := by decide

private lemma testBit_movRank4 {f : Fin 7 → Fin 7} (hf : MovSpec f)
    (hrk : 4 ≤ (Finset.univ.image f).card) :
    movRank4.testBit (movCode f) = true := by
  unfold movRank4
  rw [Nat.testBit_xor, testBit_movFull (movCode_lt hf)]
  suffices h : (unionList triples0 (movFits 127)).testBit (movCode f) = false by simp [h]
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨t, ht, hfit⟩ := (testBit_unionList triples0 (movFits 127) _).mp h
  obtain ⟨ht128, hcard⟩ := triples0_card t ht
  have hsub := (testBit_movFits hf ht128).mp hfit
  rw [ofMask_127] at hsub
  have := (Finset.card_le_card hsub).trans_eq hcard
  omega

private lemma testBit_fixRank4 {f : Fin 7 → Fin 7} (hf : FixSpec f)
    (hrk : 4 ≤ (Finset.univ.image f).card) :
    fixRank4.testBit (fixCode f) = true := by
  unfold fixRank4
  rw [Nat.testBit_xor, testBit_fixFull (fixCode_lt hf)]
  suffices h : (unionList triples0 (fixFits 127)).testBit (fixCode f) = false by simp [h]
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨t, ht, hfit⟩ := (testBit_unionList triples0 (fixFits 127) _).mp h
  obtain ⟨ht128, hcard⟩ := triples0_card t ht
  have hsub := (testBit_fixFits hf ht128).mp hfit
  rw [ofMask_127] at hsub
  have := (Finset.card_le_card hsub).trans_eq hcard
  omega

def movCut (mask : ℕ) : ℕ :=
  let comp := 127 ^^^ mask
  let a := if mask.testBit 0 then movCoord 0 comp else 0
  let a := if (mask &&& 14) != 0 then a ||| movCoord 1 comp else a
  let a := if mask.testBit 4 then a ||| movCoord 4 comp else a
  let a := if mask.testBit 5 then a ||| movCoord 5 comp else a
  if mask.testBit 6 then a ||| movCoord 6 comp else a

def fixCut (mask : ℕ) : ℕ :=
  let comp := 127 ^^^ mask
  let a := if mask.testBit 0 then fixCoord 0 comp else 0
  let a := if mask.testBit 1 then a ||| fixCoord 1 comp else a
  let a := if mask.testBit 2 then a ||| fixCoord 2 comp else a
  let a := if mask.testBit 3 then a ||| fixCoord 3 comp else a
  let a := if mask.testBit 4 then a ||| fixCoord 4 comp else a
  let a := if mask.testBit 5 then a ||| fixCoord 5 comp else a
  if mask.testBit 6 then a ||| fixCoord 6 comp else a

private lemma comp_lt {mask : ℕ} (hm : mask < 127) : 127 ^^^ mask < 128 :=
  Nat.xor_lt_two_pow (n := 7) (by omega) (by omega)

private lemma testBit_comp {mask : ℕ} (hm : mask < 127) (v : Fin 7)
    (hv : v ∉ ofMask mask) : (127 ^^^ mask).testBit v.val = true := by
  have h1 : (127 : ℕ).testBit v.val = true := by
    have : (127 : ℕ) = 2 ^ 7 - 1 := by decide
    rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true v.isLt
  have h2 : mask.testBit v.val = false := by
    rw [mem_ofMask] at hv; exact Bool.eq_false_iff.mpr hv
  rw [Nat.testBit_xor, h1, h2]; rfl

private lemma testBit_movCut {f : Fin 7 → Fin 7} (hf : MovSpec f)
    {mask : ℕ} (hm : mask < 127) {u : Fin 7} (hu : u ∈ ofMask mask) (hfu : f u ∉ ofMask mask) :
    (movCut mask).testBit (movCode f) = true := by
  have hcomp := comp_lt hm
  have hbit : (127 ^^^ mask).testBit (f u).val = true := testBit_comp hm (f u) hfu
  have hmu : mask.testBit u.val = true := mem_ofMask.mp hu
  have hc := testBit_movCoord hf u hcomp
  rw [hbit] at hc
  have h1 : f 1 = 0 := (hf.2 1).mpr (.inl rfl)
  have h2 : f 2 = 0 := (hf.2 2).mpr (.inr (.inl rfl))
  have h3 : f 3 = 0 := (hf.2 3).mpr (.inr (.inr rfl))
  have hc1 : (movCoord 1 (127 ^^^ mask)).testBit (movCode f) = (127 ^^^ mask).testBit (f 1).val :=
    testBit_movCoord hf 1 hcomp
  unfold movCut
  dsimp only
  simp only [testBit_ite_or, and14_ne_zero]
  fin_cases u
  · change mask.testBit 0 = true at hmu
    change (movCoord 0 (127 ^^^ mask)).testBit (movCode f) = true at hc
    exact .inl (.inl (.inl (.inl (by simp [hmu, hc]))))
  · change mask.testBit 1 = true at hmu
    change (movCoord 1 (127 ^^^ mask)).testBit (movCode f) = true at hc
    exact .inl (.inl (.inl (.inr ⟨by simp [hmu], hc⟩)))
  · change mask.testBit 2 = true at hmu
    change (127 ^^^ mask).testBit (f 2).val = true at hbit
    have hc2 : (movCoord 1 (127 ^^^ mask)).testBit (movCode f) = true := by
      rw [hc1, h1]; simpa [h2] using hbit
    exact .inl (.inl (.inl (.inr ⟨by simp [hmu], hc2⟩)))
  · change mask.testBit 3 = true at hmu
    change (127 ^^^ mask).testBit (f 3).val = true at hbit
    have hc3 : (movCoord 1 (127 ^^^ mask)).testBit (movCode f) = true := by
      rw [hc1, h1]; simpa [h3] using hbit
    exact .inl (.inl (.inl (.inr ⟨by simp [hmu], hc3⟩)))
  · change mask.testBit 4 = true at hmu
    change (movCoord 4 (127 ^^^ mask)).testBit (movCode f) = true at hc
    exact .inl (.inl (.inr ⟨hmu, hc⟩))
  · change mask.testBit 5 = true at hmu
    change (movCoord 5 (127 ^^^ mask)).testBit (movCode f) = true at hc
    exact .inl (.inr ⟨hmu, hc⟩)
  · change mask.testBit 6 = true at hmu
    change (movCoord 6 (127 ^^^ mask)).testBit (movCode f) = true at hc
    exact .inr ⟨hmu, hc⟩

private lemma testBit_fixCut {f : Fin 7 → Fin 7} (hf : FixSpec f)
    {mask : ℕ} (hm : mask < 127) {u : Fin 7} (hu : u ∈ ofMask mask) (hfu : f u ∉ ofMask mask) :
    (fixCut mask).testBit (fixCode f) = true := by
  have hcomp := comp_lt hm
  have hbit : (127 ^^^ mask).testBit (f u).val = true := testBit_comp hm (f u) hfu
  have hmu : mask.testBit u.val = true := mem_ofMask.mp hu
  have hc := testBit_fixCoord hf u hcomp
  rw [hbit] at hc
  unfold fixCut
  dsimp only
  simp only [testBit_ite_or]
  fin_cases u
  · change mask.testBit 0 = true at hmu
    change (fixCoord 0 (127 ^^^ mask)).testBit (fixCode f) = true at hc
    exact .inl (.inl (.inl (.inl (.inl (.inl (by simp [hmu, hc]))))))
  · change mask.testBit 1 = true at hmu
    change (fixCoord 1 (127 ^^^ mask)).testBit (fixCode f) = true at hc
    exact .inl (.inl (.inl (.inl (.inl (.inr ⟨hmu, hc⟩)))))
  · change mask.testBit 2 = true at hmu
    change (fixCoord 2 (127 ^^^ mask)).testBit (fixCode f) = true at hc
    exact .inl (.inl (.inl (.inl (.inr ⟨hmu, hc⟩))))
  · change mask.testBit 3 = true at hmu
    change (fixCoord 3 (127 ^^^ mask)).testBit (fixCode f) = true at hc
    exact .inl (.inl (.inl (.inr ⟨hmu, hc⟩)))
  · change mask.testBit 4 = true at hmu
    change (fixCoord 4 (127 ^^^ mask)).testBit (fixCode f) = true at hc
    exact .inl (.inl (.inr ⟨hmu, hc⟩))
  · change mask.testBit 5 = true at hmu
    change (fixCoord 5 (127 ^^^ mask)).testBit (fixCode f) = true at hc
    exact .inl (.inr ⟨hmu, hc⟩)
  · change mask.testBit 6 = true at hmu
    change (fixCoord 6 (127 ^^^ mask)).testBit (fixCode f) = true at hc
    exact .inr ⟨hmu, hc⟩

/-! ## Section 4: Normalized Instance and Bytecode Stream Verifier -/

structure NormInst where
  d : Finset (Fin 7) → ℕ
  top : d Finset.univ = 13
  mono : ∀ X Y, X ⊆ Y → d X ≤ d Y
  zero : ∀ X, d X = 0 ↔ (0 : Fin 7) ∉ X
  tri : ∀ X, X.card ≤ 3 → d X ≤ 10
  growth : ∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)
  p1 : d {0, 1} = 4
  p2 : d {0, 2} = 3
  p3 : d {0, 3} = 2
  hasM : ∃ m : Fin 7 → Fin 7,
    (4 ≤ (Finset.univ.image m).card ∧
     (m 0 ≠ 0 → (Finset.univ.filter fun p => m p ≠ 0).card = 4) ∧
     ∀ X, d X ≤ 1 + d (X.image m)) ∧ m 0 ≠ 0
  stateCut : ∀ S : Finset (Fin 7), S.Nonempty → S ≠ Finset.univ →
    ∃ u ∈ S, ∃ f : Fin 7 → Fin 7,
      (4 ≤ (Finset.univ.image f).card ∧
       (f 0 ≠ 0 → (Finset.univ.filter fun p => f p ≠ 0).card = 4) ∧
       ∀ X, d X ≤ 1 + d (X.image f)) ∧ f u ∉ S
  movSpec : ∀ f : Fin 7 → Fin 7,
    (4 ≤ (Finset.univ.image f).card ∧
     (f 0 ≠ 0 → (Finset.univ.filter fun p => f p ≠ 0).card = 4) ∧
     ∀ X, d X ≤ 1 + d (X.image f)) → f 0 ≠ 0 → MovSpec f
  fixSpec : ∀ f : Fin 7 → Fin 7,
    (4 ≤ (Finset.univ.image f).card ∧
     (f 0 ≠ 0 → (Finset.univ.filter fun p => f p ≠ 0).card = 4) ∧
     ∀ X, d X ≤ 1 + d (X.image f)) → f 0 = 0 → FixSpec f

def NormInst.ok (inst : NormInst) (f : Fin 7 → Fin 7) : Prop :=
  4 ≤ (Finset.univ.image f).card ∧
  (f 0 ≠ 0 → (Finset.univ.filter fun p => f p ≠ 0).card = 4) ∧
  ∀ X, inst.d X ≤ 1 + inst.d (X.image f)

def mEval (mIdx u : ℕ) : ℕ :=
  match u with
  | 0 => (mIdx / 216) % 2 + 1
  | 4 => (mIdx / 36) % 6 + 1
  | 5 => (mIdx / 6) % 6 + 1
  | 6 => mIdx % 6 + 1
  | _ => 0

def mImg (mIdx k : ℕ) : ℕ :=
  let a := 1 <<< mEval mIdx 0
  let a := if (k &&& 7) != 0 then a ||| 1 else a
  let a := if k.testBit 3 then a ||| (1 <<< mEval mIdx 4) else a
  let a := if k.testBit 4 then a ||| (1 <<< mEval mIdx 5) else a
  if k.testBit 5 then a ||| (1 <<< mEval mIdx 6) else a

private lemma mEval_eq {m : Fin 7 → Fin 7} (hm : MovSpec m) (i : Fin 7) :
    mEval (movCode m) i.val = (m i).val := by
  have h0 : (m 0).val = 1 ∨ (m 0).val = 2 := by rcases hm.1 with h | h <;> simp [h]
  have h1 : m 1 = 0 := (hm.2 1).mpr (.inl rfl)
  have h2 : m 2 = 0 := (hm.2 2).mpr (.inr (.inl rfl))
  have h3 : m 3 = 0 := (hm.2 3).mpr (.inr (.inr rfl))
  have h4 : 1 ≤ (m 4).val ∧ (m 4).val ≤ 6 := by
    have : m 4 ≠ 0 := fun e => by have := (hm.2 4).mp e; revert this; decide
    exact ⟨Nat.pos_of_ne_zero (fun h => this (Fin.ext h)), by omega⟩
  have h5 : 1 ≤ (m 5).val ∧ (m 5).val ≤ 6 := by
    have : m 5 ≠ 0 := fun e => by have := (hm.2 5).mp e; revert this; decide
    exact ⟨Nat.pos_of_ne_zero (fun h => this (Fin.ext h)), by omega⟩
  have h6 : 1 ≤ (m 6).val ∧ (m 6).val ≤ 6 := by
    have : m 6 ≠ 0 := fun e => by have := (hm.2 6).mp e; revert this; decide
    exact ⟨Nat.pos_of_ne_zero (fun h => this (Fin.ext h)), by omega⟩
  fin_cases i <;> simp [mEval, movCode, h1, h2, h3] <;> omega

private lemma and7_ne_zero (k : ℕ) :
    ((k &&& 7) != 0) = (k.testBit 0 || k.testBit 1 || k.testBit 2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, Bool.or_eq_true]
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne; apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j < 3
    · interval_cases j
      · simp [Bool.eq_false_iff.mpr h.1.1]
      · simp [Bool.eq_false_iff.mpr h.1.2]
      · simp [Bool.eq_false_iff.mpr h.2]
    · have : (7 : ℕ).testBit j = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  · rintro ((h0 | h1) | h2) hz
    · have := congrArg (fun n => n.testBit 0) hz; rw [Nat.testBit_and, h0] at this; revert this; decide
    · have := congrArg (fun n => n.testBit 1) hz; rw [Nat.testBit_and, h1] at this; revert this; decide
    · have := congrArg (fun n => n.testBit 2) hz; rw [Nat.testBit_and, h2] at this; revert this; decide

private lemma testBit_oddMask (k i : ℕ) :
    (2 * k + 1).testBit i = match i with | 0 => true | j + 1 => k.testBit j := by
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    have h : 2 * k + 1 = Nat.bit true k := by simp [Nat.bit]
    rw [h, Nat.testBit_bit_succ]

private lemma image_m_oddMask {m : Fin 7 → Fin 7} (hm : MovSpec m) (k : ℕ) :
    (oddMask k).image m = ofMask (mImg (movCode m) k) := by
  ext y
  rw [Finset.mem_image, mem_ofMask]
  have he0 : mEval (movCode m) 0 = (m 0).val := mEval_eq hm 0
  have he4 : mEval (movCode m) 4 = (m 4).val := mEval_eq hm 4
  have he5 : mEval (movCode m) 5 = (m 5).val := mEval_eq hm 5
  have he6 : mEval (movCode m) 6 = (m 6).val := mEval_eq hm 6
  have h1 : m 1 = 0 := (hm.2 1).mpr (.inl rfl)
  have h2 : m 2 = 0 := (hm.2 2).mpr (.inr (.inl rfl))
  have h3 : m 3 = 0 := (hm.2 3).mpr (.inr (.inr rfl))
  have htb (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
    rw [one_shift, Nat.testBit_two_pow]
  have h1bit (b : ℕ) : (1 : ℕ).testBit b = decide ((0 : Fin 7).val = b) := htb 0 b
  unfold mImg
  dsimp only
  rw [and7_ne_zero]
  simp only [testBit_ite_or]
  simp only [he0, he4, he5, he6, htb, h1bit, decide_eq_true_eq, Bool.or_eq_true, ← Fin.ext_iff]
  change (∃ a ∈ oddMask k, m a = y) ↔
      ((((m 0 = y ∨ ((k.testBit 0 = true ∨ k.testBit 1 = true) ∨ k.testBit 2 = true) ∧ (0 : Fin 7) = y) ∨
        k.testBit 3 = true ∧ m 4 = y) ∨ k.testBit 4 = true ∧ m 5 = y) ∨ k.testBit 5 = true ∧ m 6 = y)
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [oddMask, mem_ofMask, testBit_oddMask] at hx
    fin_cases x
    · exact .inl (.inl (.inl (.inl rfl)))
    · exact .inl (.inl (.inl (.inr ⟨.inl (.inl hx), h1.symm⟩)))
    · exact .inl (.inl (.inl (.inr ⟨.inl (.inr hx), h2.symm⟩)))
    · exact .inl (.inl (.inl (.inr ⟨.inr hx, h3.symm⟩)))
    · exact .inl (.inl (.inr ⟨hx, rfl⟩))
    · exact .inl (.inr ⟨hx, rfl⟩)
    · exact .inr ⟨hx, rfl⟩
  · rintro ((((rfl | ⟨h012, rfl⟩) | ⟨h4, rfl⟩) | ⟨h5, rfl⟩) | ⟨h6, rfl⟩)
    · exact ⟨0, by rw [oddMask, mem_ofMask, testBit_oddMask], rfl⟩
    · rcases h012 with (hb | hb) | hb
      · exact ⟨1, by rw [oddMask, mem_ofMask, testBit_oddMask]; exact hb, h1⟩
      · exact ⟨2, by rw [oddMask, mem_ofMask, testBit_oddMask]; exact hb, h2⟩
      · exact ⟨3, by rw [oddMask, mem_ofMask, testBit_oddMask]; exact hb, h3⟩
    · exact ⟨4, by rw [oddMask, mem_ofMask, testBit_oddMask]; exact h4, rfl⟩
    · exact ⟨5, by rw [oddMask, mem_ofMask, testBit_oddMask]; exact h5, rfl⟩
    · exact ⟨6, by rw [oddMask, mem_ofMask, testBit_oddMask]; exact h6, rfl⟩

private lemma ofMask_eq_oddMask_of_bit0 {a : ℕ} (ha : a.testBit 0 = true) :
    ofMask a = oddMask (a >>> 1) := by
  have heq : 2 * (a >>> 1) + 1 = a := by
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    have hm : a % 2 = 1 := by
      rw [Nat.testBit_zero] at ha
      simpa using ha
    omega
  simp [oddMask, heq]

def gThresh (gi : ℕ) : ℕ :=
  match gi with | 0 => 12 | 1 => 11 | 2 => 9 | _ => 5
def gNeed (gi : ℕ) : ℕ :=
  match gi with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4

def ckMask (b : ℕ) : ℕ := 63 ^^^ (1 <<< b)

def countGe (hi : Vec) (thresh : ℕ) : ℕ :=
  (if thresh ≤ hi.get 6 (ckMask 0) then 1 else 0) +
  (if thresh ≤ hi.get 6 (ckMask 1) then 1 else 0) +
  (if thresh ≤ hi.get 6 (ckMask 2) then 1 else 0) +
  (if thresh ≤ hi.get 6 (ckMask 3) then 1 else 0) +
  (if thresh ≤ hi.get 6 (ckMask 4) then 1 else 0) +
  (if thresh ≤ hi.get 6 (ckMask 5) then 1 else 0)

def pop6 (k : ℕ) : ℕ :=
  (if k.testBit 0 then 1 else 0) + (if k.testBit 1 then 1 else 0) +
  (if k.testBit 2 then 1 else 0) + (if k.testBit 3 then 1 else 0) +
  (if k.testBit 4 then 1 else 0) + (if k.testBit 5 then 1 else 0)

def initLo : Vec := Vec.build 6 0 fun k =>
  if k == 63 then 13
  else if k == 1 then 4
  else if k == 2 then 3
  else if k == 4 then 2
  else 1

def initHi : Vec := Vec.build 6 0 fun k =>
  if k == 0 then 1
  else if k == 1 then 4
  else if k == 2 then 3
  else if k == 4 then 2
  else if k == 8 || k == 16 || k == 32 then 1
  else if pop6 k == 2 then 10
  else 13

def symPair (sym : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  match sym[i]? with | some p => p | none => (0, 0)

def checkTargets (hi : Vec) (k v : ℕ) : List ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | [], um, uf => (true, um, uf)
  | tc :: rest, um, uf =>
    let ok := if tc == 64 then 1 ≤ v else tc < 64 && hi.get 6 tc + 1 ≤ v
    if !ok then (false, 0, 0)
    else
      let sm := 2 * k + 1
      let tm := tMask tc
      checkTargets hi k v rest (um ||| movFits sm tm) (uf ||| fixFits sm tm)

def takeN : ℕ → List ℕ → List ℕ × List ℕ
  | 0, l => ([], l)
  | _, [] => ([], [])
  | n + 1, x :: xs => let (a, b) := takeN n xs; (x :: a, b)

def run (mIdx : ℕ) (sym : List (ℕ × ℕ)) :
    ℕ → Vec → Vec → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _ => none
  | fuel + 1, lo, hi, km, kf, code =>
    match code with
    | 0 :: k :: rest =>
      if k < 64 && hi.get 6 k < lo.get 6 k then some rest else none
    | 2 :: mask :: rest =>
      if 1 ≤ mask && mask < 127 && (km &&& movCut mask == 0) && (kf &&& fixCut mask == 0) then
        some rest
      else none
    | 3 :: gi :: rest =>
      if gi < 4 && countGe hi (gThresh gi) < gNeed gi then some rest else none
    | 4 :: k :: sub :: rest =>
      if k < 64 && sub < 64 && (sub &&& k) == sub then
        let nv := max (lo.get 6 k) (lo.get 6 sub)
        run mIdx sym fuel (lo.set 6 k nv) hi km kf rest
      else none
    | 5 :: k :: sup :: rest =>
      if k < 64 && sup < 64 && (k &&& sup) == k then
        let nv := min (hi.get 6 k) (hi.get 6 sup)
        run mIdx sym fuel lo (hi.set 6 k nv) km kf rest
      else none
    | 6 :: src :: rest =>
      if src < 64 then
        let im := mImg mIdx src
        if im.testBit 0 then
          let ik := im >>> 1
          let nv := max (lo.get 6 ik) (lo.get 6 src - 1)
          run mIdx sym fuel (lo.set 6 ik nv) hi km kf rest
        else none
      else none
    | 7 :: k :: rest =>
      if k < 64 then
        let im := mImg mIdx k
        let ub := if im.testBit 0 then 1 + hi.get 6 (im >>> 1) else 1
        let nv := min (hi.get 6 k) ub
        run mIdx sym fuel lo (hi.set 6 k nv) km kf rest
      else none
    | 8 :: spIdx :: rest =>
      if spIdx < sym.length then
        let (b1, b2) := symPair sym spIdx
        let k1 := ckMask b1
        let k2 := ckMask b2
        let nv := max (lo.get 6 k1) (lo.get 6 k2)
        run mIdx sym fuel (lo.set 6 k1 nv) hi km kf rest
      else none
    | 9 :: spIdx :: rest =>
      if spIdx < sym.length then
        let (b1, b2) := symPair sym spIdx
        let k1 := ckMask b1
        let k2 := ckMask b2
        let nv := min (hi.get 6 k2) (hi.get 6 k1)
        run mIdx sym fuel lo (hi.set 6 k2 nv) km kf rest
      else none
    | 11 :: k :: tc :: rest =>
      if k < 64 && tc ≤ 64 then
        let ok := if tc == 64 then 2 ≤ lo.get 6 k else hi.get 6 tc + 1 < lo.get 6 k
        if ok then
          let sm := 2 * k + 1
          let tm := tMask tc
          let km' := km &&& (movFull ^^^ movFits sm tm)
          let kf' := kf &&& (fixFull ^^^ fixFits sm tm)
          run mIdx sym fuel lo hi km' kf' rest
        else none
      else none
    | 12 :: mask :: k :: v :: n :: rest =>
      if 1 ≤ mask && mask < 127 && k < 64 then
        let (ts, rest') := takeN n rest
        let (ok, um, uf) := checkTargets hi k v ts 0 0
        if ok && ((km &&& movCut mask) &&& (movFull ^^^ um) == 0) &&
                 ((kf &&& fixCut mask) &&& (fixFull ^^^ uf) == 0) then
          let nv := min (hi.get 6 k) v
          run mIdx sym fuel lo (hi.set 6 k nv) km kf rest'
        else none
      else none
    | 13 :: k :: v :: rest =>
      if k < 64 && 1 ≤ v then
        let loL := lo.set 6 k (max (lo.get 6 k) v)
        match run mIdx sym fuel loL hi km kf rest with
        | some rem1 =>
          let hiR := hi.set 6 k (min (hi.get 6 k) (v - 1))
          run mIdx sym fuel lo hiR km kf rem1
        | none => none
      else none
    | _ => none

/-! ## Section 5: Soundness of `run` -/

structure Inv (inst : NormInst) (m : Fin 7 → Fin 7) (mIdx : ℕ) (sym : List (ℕ × ℕ))
    (lo hi : Vec) (km kf : ℕ) : Prop where
  loWF : lo.WF 6
  hiWF : hi.WF 6
  hlo : ∀ k < 64, lo.get 6 k ≤ inst.d (oddMask k)
  hhi : ∀ k < 64, inst.d (oddMask k) ≤ hi.get 6 k
  hkm : ∀ f, inst.ok f → f 0 ≠ 0 → km.testBit (movCode f) = true
  hkf : ∀ f, inst.ok f → f 0 = 0 → kf.testBit (fixCode f) = true
  hm : inst.ok m ∧ m 0 ≠ 0 ∧ movCode m = mIdx
  hsym : ∀ p ∈ sym, p.1 < 6 ∧ p.2 < 6 ∧
    inst.d (oddMask (ckMask p.2)) ≤ inst.d (oddMask (ckMask p.1))

private lemma oddMask_subset_of_and {a b : ℕ} (h : (a &&& b) = a) :
    oddMask a ⊆ oddMask b := by
  intro i hi
  rw [oddMask, mem_ofMask, testBit_oddMask] at hi ⊢
  cases hv : i.val with
  | zero => rfl
  | succ j =>
    rw [hv] at hi
    dsimp only at hi ⊢
    have hbit := congrArg (fun n => n.testBit j) h
    rw [Nat.testBit_and, hi, Bool.true_and] at hbit
    exact hbit

private lemma ofMask_nonempty_ne_univ : ∀ mask < 127, 1 ≤ mask →
    (ofMask mask).Nonempty ∧ ofMask mask ≠ Finset.univ := by decide

private lemma oddMask_ckMask : ∀ b : Fin 6,
    oddMask (ckMask b.val) = Finset.univ.erase ⟨b.val + 1, by omega⟩ := by decide

private lemma ckMask_lt : ∀ b : Fin 6, ckMask b.val < 64 := by decide

private lemma zero_not_mem_126 : (0 : Fin 7) ∉ ofMask 126 := by decide

private lemma or_ite_lt (b : Bool) {a c : ℕ} (ha : a < 128) (hc : c < 128) :
    (if b then a ||| c else a) < 128 := by
  cases b
  · simpa using ha
  · simpa using Nat.or_lt_two_pow (n := 7) ha hc

private lemma mImg_lt (mIdx k : ℕ) (hm : mIdx < 432) : mImg mIdx k < 128 := by
  have he0 : mEval mIdx 0 < 7 := by simp [mEval]; omega
  have he4 : mEval mIdx 4 < 7 := by simp [mEval]; omega
  have he5 : mEval mIdx 5 < 7 := by simp [mEval]; omega
  have he6 : mEval mIdx 6 < 7 := by simp [mEval]; omega
  have hsh (a : ℕ) (ha : a < 7) : 1 <<< a < 128 := by
    rw [one_shift]; exact Nat.pow_lt_pow_right (by omega) ha
  unfold mImg; dsimp only
  apply or_ite_lt _ _ (hsh _ he6)
  apply or_ite_lt _ _ (hsh _ he5)
  apply or_ite_lt _ _ (hsh _ he4)
  apply or_ite_lt _ (hsh _ he0) (by decide)

private lemma growth_lower (inst : NormInst) (hi : Vec)
    (hhi : ∀ k < 64, inst.d (oddMask k) ≤ hi.get 6 k)
    {gi : ℕ} (hgi : gi < 4) : gNeed gi ≤ countGe hi (gThresh gi) := by
  have hth : 1 ≤ gThresh gi := by interval_cases gi <;> decide
  have hg := inst.growth (gThresh gi - 1)
  set S := Finset.univ.filter fun x : Fin 7 => inst.d (Finset.univ.erase x) ≤ gThresh gi - 1
  have h0S : (0 : Fin 7) ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]
    have : inst.d (Finset.univ.erase 0) = 0 := (inst.zero _).mpr (by simp)
    omega
  set B := Finset.univ.filter fun b : Fin 6 => gThresh gi ≤ hi.get 6 (ckMask b.val)
  have hBcard : B.card = countGe hi (gThresh gi) := by
    rw [Finset.card_filter, Fin.sum_univ_six]; rfl
  rw [← hBcard]
  have hle : S.card + B.card ≥ 7 := by
    let emb : Fin 6 ↪ Fin 7 := ⟨fun b => ⟨b.val + 1, by omega⟩, fun a b h => by
      ext; simp only [Fin.mk.injEq] at h; omega⟩
    have hunion : Finset.univ ⊆ S ∪ B.map emb := by
      intro x _
      by_cases hx : x = 0
      · subst hx; exact mem_union_left _ h0S
      · have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx (Fin.ext h)
        let b : Fin 6 := ⟨x.val - 1, by omega⟩
        have hbx : emb b = x := by
          ext; change (x.val - 1) + 1 = x.val; omega
        by_cases hle' : inst.d (Finset.univ.erase x) ≤ gThresh gi - 1
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hle'⟩)
        · apply mem_union_right
          rw [mem_map]
          refine ⟨b, mem_filter.mpr ⟨mem_univ _, ?_⟩, hbx⟩
          have hd := hhi (ckMask b.val) (ckMask_lt b)
          rw [oddMask_ckMask b] at hd
          have hxb : (⟨b.val + 1, by omega⟩ : Fin 7) = x := hbx
          rw [hxb] at hd
          omega
    have hcard7 : 7 ≤ (S ∪ B.map emb).card := by
      have := Finset.card_le_card hunion
      simpa using this
    have hcu := Finset.card_union_le S (B.map emb)
    rw [Finset.card_map] at hcu
    omega
  have hS_ub : S.card ≤ 7 - gNeed gi := by
    have h7 : S.card ≤ 7 := by simpa using Finset.card_le_univ S
    by_contra h
    interval_cases gi
    · simp only [gThresh, gNeed] at hg h ⊢
      have : 7 - S.card = 0 := by omega
      rw [this] at hg; norm_num at hg
    · simp only [gThresh, gNeed] at hg h ⊢
      have : 7 - S.card ≤ 1 := by omega
      have : 2 ^ (7 - S.card) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
      omega
    · simp only [gThresh, gNeed] at hg h ⊢
      have : 7 - S.card ≤ 2 := by omega
      have : 2 ^ (7 - S.card) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) this
      omega
    · simp only [gThresh, gNeed] at hg h ⊢
      have : 7 - S.card ≤ 3 := by omega
      have : 2 ^ (7 - S.card) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) this
      omega
  have hgn : gNeed gi ≤ 7 := by interval_cases gi <;> decide
  omega

private lemma checkTargets_sound (inst : NormInst) (hi : Vec)
    (hhi : ∀ k < 64, inst.d (oddMask k) ≤ hi.get 6 k)
    (k v : ℕ) (ts : List ℕ) (um0 uf0 um1 uf1 : ℕ)
    (hchk : checkTargets hi k v ts um0 uf0 = (true, um1, uf1)) :
    (∀ f : Fin 7 → Fin 7, inst.ok f → f 0 ≠ 0 → um1.testBit (movCode f) = true →
      um0.testBit (movCode f) = true ∨ inst.d (oddMask k) ≤ v) ∧
    (∀ f : Fin 7 → Fin 7, inst.ok f → f 0 = 0 → uf1.testBit (fixCode f) = true →
      uf0.testBit (fixCode f) = true ∨ inst.d (oddMask k) ≤ v) := by
  induction ts generalizing um0 uf0 with
  | nil =>
    simp only [checkTargets, Prod.mk.injEq] at hchk
    obtain ⟨_, rfl, rfl⟩ := hchk
    exact ⟨fun _ _ _ h => .inl h, fun _ _ _ h => .inl h⟩
  | cons tc rest ih =>
    unfold checkTargets at hchk
    dsimp only at hchk
    by_cases hok : (if (tc == 64) = true then 1 ≤ v else (decide (tc < 64) && decide (hi.get 6 tc + 1 ≤ v)) = true)
    · simp only [hok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      obtain ⟨ihM, ihF⟩ := ih _ _ hchk
      have htm128 : tMask tc < 128 := by
        unfold tMask
        by_cases h64 : tc = 64
        · simp [h64]
        · have hne : (tc == 64) = false := beq_false_of_ne h64
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
          omega
      have hd_le : inst.d (ofMask (tMask tc)) + 1 ≤ v := by
        unfold tMask
        by_cases h64 : tc = 64
        · subst h64
          simp only [beq_self_eq_true, ↓reduceIte] at hok ⊢
          have hz : inst.d (ofMask 126) = 0 := (inst.zero _).mpr zero_not_mem_126
          omega
        · have hne : (tc == 64) = false := beq_false_of_ne h64
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
          have := hhi tc hok.1
          change inst.d (oddMask tc) + 1 ≤ v
          omega
      constructor
      · intro f hf hfn0 hbit
        rcases ihM f hf hfn0 hbit with h | h
        · rw [Nat.testBit_or, Bool.or_eq_true] at h
          rcases h with h0 | hfit
          · exact .inl h0
          · right
            have hsub := (testBit_movFits (inst.movSpec f hf hfn0) htm128).mp hfit
            have hstep := hf.2.2 (oddMask k)
            have hmon : inst.d ((oddMask k).image f) ≤ inst.d (ofMask (tMask tc)) := inst.mono _ _ hsub
            omega
        · exact .inr h
      · intro f hf hf0 hbit
        rcases ihF f hf hf0 hbit with h | h
        · rw [Nat.testBit_or, Bool.or_eq_true] at h
          rcases h with h0 | hfit
          · exact .inl h0
          · right
            have hsub := (testBit_fixFits (inst.fixSpec f hf hf0) htm128).mp hfit
            have hstep := hf.2.2 (oddMask k)
            have hmon : inst.d ((oddMask k).image f) ≤ inst.d (ofMask (tMask tc)) := inst.mono _ _ hsub
            omega
        · exact .inr h
    · simp only [hok, decide_false, Bool.not_false, ↓reduceIte, Prod.mk.injEq, Bool.false_eq_true, false_and] at hchk

private lemma run_sound (inst : NormInst) (m : Fin 7 → Fin 7) (mIdx : ℕ) (sym : List (ℕ × ℕ))
    (fuel : ℕ) : ∀ lo hi km kf code rem,
    Inv inst m mIdx sym lo hi km kf →
    run mIdx sym fuel lo hi km kf code = some rem → False := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [run] at h
  | succ fuel ih =>
    intro lo hi km kf code rem inv hrun
    have hmSpec : MovSpec m := inst.movSpec m inv.hm.1 inv.hm.2.1
    have hmLt : mIdx < 432 := inv.hm.2.2 ▸ movCode_lt hmSpec
    unfold run at hrun
    split at hrun
    · -- op 0: contra
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrun
      split_ifs at hrun with h
      have h1 := inv.hlo _ h.1
      have h2 := inv.hhi _ h.1
      omega
    · -- op 2: cut
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrun
      split_ifs at hrun with h
      obtain ⟨⟨⟨hm1, hm2⟩, hkm0⟩, hkf0⟩ := h
      obtain ⟨hne, hnu⟩ := ofMask_nonempty_ne_univ _ hm2 hm1
      obtain ⟨u, hu, f, hf, hfu⟩ := inst.stateCut (ofMask _) hne hnu
      by_cases hf0 : f 0 = 0
      · have b1 := inv.hkf f hf hf0
        have b2 := testBit_fixCut (inst.fixSpec f hf hf0) hm2 hu hfu
        have b3 := congrArg (fun n => n.testBit (fixCode f)) hkf0
        rw [Nat.testBit_and, b1, b2] at b3; simp at b3
      · have b1 := inv.hkm f hf hf0
        have b2 := testBit_movCut (inst.movSpec f hf hf0) hm2 hu hfu
        have b3 := congrArg (fun n => n.testBit (movCode f)) hkm0
        rw [Nat.testBit_and, b1, b2] at b3; simp at b3
    · -- op 3: growthFail
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrun
      split_ifs at hrun with h
      have := growth_lower inst hi inv.hhi h.1
      omega
    · -- op 4: loMono
      rename_i k sub rest'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrun
      split_ifs at hrun with h
      obtain ⟨⟨hk, hsub⟩, hand⟩ := h
      refine ih (lo.set 6 k (max (lo.get 6 k) (lo.get 6 sub))) hi km kf rest' rem
        ⟨Vec.wf_set inv.loWF _ _, inv.hiWF, ?_, inv.hhi, inv.hkm, inv.hkf, inv.hm, inv.hsym⟩ hrun
      intro j hj
      rw [Vec.get_set6 inv.loWF hk hj]
      split_ifs with heq
      · subst heq
        exact max_le (inv.hlo j hj) ((inv.hlo sub hsub).trans (inst.mono _ _ (oddMask_subset_of_and hand)))
      · exact inv.hlo j hj
    · -- op 5: hiMono
      rename_i k sup rest'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrun
      split_ifs at hrun with h
      obtain ⟨⟨hk, hsup⟩, hand⟩ := h
      refine ih lo (hi.set 6 k (min (hi.get 6 k) (hi.get 6 sup))) km kf rest' rem
        ⟨inv.loWF, Vec.wf_set inv.hiWF _ _, inv.hlo, ?_, inv.hkm, inv.hkf, inv.hm, inv.hsym⟩ hrun
      intro j hj
      rw [Vec.get_set6 inv.hiWF hk hj]
      split_ifs with heq
      · subst heq
        exact le_min (inv.hhi j hj) ((inst.mono _ _ (oddMask_subset_of_and hand)).trans (inv.hhi sup hsup))
      · exact inv.hhi j hj
    · -- op 6: loM
      rename_i src rest'
      by_cases hsrc : src < 64
      · simp only [hsrc, ↓reduceIte] at hrun
        set im := mImg mIdx src
        have him_lt : im < 128 := mImg_lt mIdx src hmLt
        by_cases hb0 : im.testBit 0 = true
        · simp only [hb0, ↓reduceIte] at hrun
          have hik_lt : im >>> 1 < 64 := by rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
          refine ih (lo.set 6 (im >>> 1) (max (lo.get 6 (im >>> 1)) (lo.get 6 src - 1))) hi km kf rest' rem
            ⟨Vec.wf_set inv.loWF _ _, inv.hiWF, ?_, inv.hhi, inv.hkm, inv.hkf, inv.hm, inv.hsym⟩ hrun
          intro j hj
          rw [Vec.get_set6 inv.loWF hik_lt hj]
          split_ifs with heq
          · subst heq
            have himg : (oddMask src).image m = oddMask (im >>> 1) := by
              rw [image_m_oddMask hmSpec src, inv.hm.2.2, ← ofMask_eq_oddMask_of_bit0 hb0]
            have hstep := inv.hm.1.2.2 (oddMask src)
            rw [himg] at hstep
            have hlo_src := inv.hlo src hsrc
            exact max_le (inv.hlo _ hik_lt) (by omega)
          · exact inv.hlo j hj
        · simp [hb0] at hrun
      · simp [hsrc] at hrun
    · -- op 7: hiM
      rename_i k rest'
      by_cases hk : k < 64
      · simp only [hk, ↓reduceIte] at hrun
        set im := mImg mIdx k
        have him_lt : im < 128 := mImg_lt mIdx k hmLt
        refine ih lo (hi.set 6 k (min (hi.get 6 k) (if im.testBit 0 then 1 + hi.get 6 (im >>> 1) else 1))) km kf rest' rem
          ⟨inv.loWF, Vec.wf_set inv.hiWF _ _, inv.hlo, ?_, inv.hkm, inv.hkf, inv.hm, inv.hsym⟩ hrun
        intro j hj
        rw [Vec.get_set6 inv.hiWF hk hj]
        split_ifs with heq hb0
        · subst heq
          have hik_lt : im >>> 1 < 64 := by rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
          have himg : (oddMask j).image m = oddMask (im >>> 1) := by
            rw [image_m_oddMask hmSpec j, inv.hm.2.2, ← ofMask_eq_oddMask_of_bit0 hb0]
          have hstep := inv.hm.1.2.2 (oddMask j)
          rw [himg] at hstep
          have hhi_ik := inv.hhi _ hik_lt
          exact le_min (inv.hhi j hj) (by omega)
        · subst heq
          have himg : (oddMask j).image m = ofMask im := by
            rw [image_m_oddMask hmSpec j, inv.hm.2.2]
          have h0 : (0 : Fin 7) ∉ ofMask im := by rw [mem_ofMask]; exact hb0
          have hz : inst.d (ofMask im) = 0 := (inst.zero _).mpr h0
          have hstep := inv.hm.1.2.2 (oddMask j)
          rw [himg, hz] at hstep
          exact le_min (inv.hhi j hj) (by omega)
        · exact inv.hhi j hj
      · simp [hk] at hrun
    · -- op 8: loSym
      rename_i spIdx rest'
      by_cases hsp : spIdx < sym.length
      · simp only [hsp, ↓reduceIte] at hrun
        have hmem : symPair sym spIdx ∈ sym := by
          unfold symPair
          have hget : sym[spIdx]? = some sym[spIdx] := List.getElem?_eq_getElem hsp
          rw [hget]; exact List.getElem_mem hsp
        obtain ⟨hb1, hb2, hle⟩ := inv.hsym _ hmem
        set p := symPair sym spIdx
        have hk1 : ckMask p.1 < 64 := ckMask_lt ⟨p.1, hb1⟩
        have hk2 : ckMask p.2 < 64 := ckMask_lt ⟨p.2, hb2⟩
        refine ih (lo.set 6 (ckMask p.1) (max (lo.get 6 (ckMask p.1)) (lo.get 6 (ckMask p.2)))) hi km kf rest' rem
          ⟨Vec.wf_set inv.loWF _ _, inv.hiWF, ?_, inv.hhi, inv.hkm, inv.hkf, inv.hm, inv.hsym⟩ hrun
        intro j hj
        rw [Vec.get_set6 inv.loWF hk1 hj]
        split_ifs with heq
        · subst heq; exact max_le (inv.hlo _ hk1) ((inv.hlo _ hk2).trans hle)
        · exact inv.hlo j hj
      · simp [hsp] at hrun
    · -- op 9: hiSym
      rename_i spIdx rest'
      by_cases hsp : spIdx < sym.length
      · simp only [hsp, ↓reduceIte] at hrun
        have hmem : symPair sym spIdx ∈ sym := by
          unfold symPair
          have hget : sym[spIdx]? = some sym[spIdx] := List.getElem?_eq_getElem hsp
          rw [hget]; exact List.getElem_mem hsp
        obtain ⟨hb1, hb2, hle⟩ := inv.hsym _ hmem
        set p := symPair sym spIdx
        have hk1 : ckMask p.1 < 64 := ckMask_lt ⟨p.1, hb1⟩
        have hk2 : ckMask p.2 < 64 := ckMask_lt ⟨p.2, hb2⟩
        refine ih lo (hi.set 6 (ckMask p.2) (min (hi.get 6 (ckMask p.2)) (hi.get 6 (ckMask p.1)))) km kf rest' rem
          ⟨inv.loWF, Vec.wf_set inv.hiWF _ _, inv.hlo, ?_, inv.hkm, inv.hkf, inv.hm, inv.hsym⟩ hrun
        intro j hj
        rw [Vec.get_set6 inv.hiWF hk2 hj]
        split_ifs with heq
        · subst heq; exact le_min (inv.hhi _ hk2) (hle.trans (inv.hhi _ hk1))
        · exact inv.hhi j hj
      · simp [hsp] at hrun
    · -- op 11: trim
      rename_i k tc rest'
      by_cases h1 : k < 64 ∧ tc ≤ 64
      · obtain ⟨hk, htc⟩ := h1
        simp only [Bool.and_eq_true, decide_eq_true_eq, hk, htc, and_self, ↓reduceIte] at hrun
        by_cases h2 : (if (tc == 64) = true then 2 ≤ lo.get 6 k else hi.get 6 tc + 1 < lo.get 6 k)
        · simp only [h2, ↓reduceIte] at hrun
          have htm128 : tMask tc < 128 := by
            unfold tMask; by_cases h64 : tc = 64
            · simp [h64]
            · simp [beq_false_of_ne h64]; omega
          have hcontra : ∀ f, inst.ok f → ¬ ((oddMask k).image f ⊆ ofMask (tMask tc)) := by
            intro f hf hsub
            have hstep := hf.2.2 (oddMask k)
            have hmon := inst.mono _ _ hsub
            have hlo_k := inv.hlo k hk
            unfold tMask at hmon
            by_cases h64 : tc = 64
            · subst h64
              simp only [beq_self_eq_true, ↓reduceIte] at h2 hmon
              have hz : inst.d (ofMask 126) = 0 := (inst.zero _).mpr zero_not_mem_126
              omega
            · have hne : (tc == 64) = false := beq_false_of_ne h64
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at h2 hmon
              have hhi_tc := inv.hhi tc (by omega)
              change inst.d ((oddMask k).image f) ≤ inst.d (oddMask tc) at hmon
              omega
          refine ih lo hi (km &&& (movFull ^^^ movFits (2 * k + 1) (tMask tc)))
            (kf &&& (fixFull ^^^ fixFits (2 * k + 1) (tMask tc))) rest' rem
            ⟨inv.loWF, inv.hiWF, inv.hlo, inv.hhi, ?_, ?_, inv.hm, inv.hsym⟩ hrun
          · intro f hf hfn0
            have hms := inst.movSpec f hf hfn0
            have hnf : (movFits (2 * k + 1) (tMask tc)).testBit (movCode f) = false :=
              Bool.eq_false_iff.mpr fun h => hcontra f hf ((testBit_movFits hms htm128).mp h)
            rw [Nat.testBit_and, Nat.testBit_xor, inv.hkm f hf hfn0, testBit_movFull (movCode_lt hms), hnf]
            rfl
          · intro f hf hf0
            have hfs := inst.fixSpec f hf hf0
            have hnf : (fixFits (2 * k + 1) (tMask tc)).testBit (fixCode f) = false :=
              Bool.eq_false_iff.mpr fun h => hcontra f hf ((testBit_fixFits hfs htm128).mp h)
            rw [Nat.testBit_and, Nat.testBit_xor, inv.hkf f hf hf0, testBit_fixFull (fixCode_lt hfs), hnf]
            rfl
        · simp only [h2, ↓reduceIte] at hrun; cases hrun
      · simp only [Bool.and_eq_true, decide_eq_true_eq, h1, ↓reduceIte] at hrun; cases hrun
    · -- op 12: cutUB
      rename_i mask k v n rest'
      by_cases h1 : (1 ≤ mask ∧ mask < 127) ∧ k < 64
      · obtain ⟨⟨hm1, hm2⟩, hk⟩ := h1
        simp only [Bool.and_eq_true, decide_eq_true_eq, hm1, hm2, hk, and_self, ↓reduceIte] at hrun
        generalize htake : takeN n rest' = pr at hrun
        rcases pr with ⟨ts, rest''⟩
        generalize hchk : checkTargets hi k v ts 0 0 = res at hrun
        rcases res with ⟨okb, um, uf⟩
        dsimp only at hrun
        split_ifs at hrun with h2
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        obtain ⟨⟨hokb, hcovM⟩, hcovF⟩ := h2
        subst hokb
        have hdk : inst.d (oddMask k) ≤ v := by
          obtain ⟨hne, hnu⟩ := ofMask_nonempty_ne_univ mask hm2 hm1
          obtain ⟨u, hu, f, hf, hfu⟩ := inst.stateCut (ofMask mask) hne hnu
          obtain ⟨hsM, hsF⟩ := checkTargets_sound inst hi inv.hhi k v ts 0 0 um uf hchk
          by_cases hf0 : f 0 = 0
          · have hfs := inst.fixSpec f hf hf0
            have b1 := inv.hkf f hf hf0
            have b2 := testBit_fixCut hfs hm2 hu hfu
            have b3 := congrArg (fun x => x.testBit (fixCode f)) hcovF
            rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, b1, b2, testBit_fixFull (fixCode_lt hfs)] at b3
            have hum : uf.testBit (fixCode f) = true := by
              cases huf : uf.testBit (fixCode f)
              · simp [huf] at b3
              · rfl
            rcases hsF f hf hf0 hum with h0 | hle
            · simp at h0
            · exact hle
          · have hms := inst.movSpec f hf hf0
            have b1 := inv.hkm f hf hf0
            have b2 := testBit_movCut hms hm2 hu hfu
            have b3 := congrArg (fun x => x.testBit (movCode f)) hcovM
            rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, b1, b2, testBit_movFull (movCode_lt hms)] at b3
            have hum : um.testBit (movCode f) = true := by
              cases hum' : um.testBit (movCode f)
              · simp [hum'] at b3
              · rfl
            rcases hsM f hf hf0 hum with h0 | hle
            · simp at h0
            · exact hle
        refine ih lo (hi.set 6 k (min (hi.get 6 k) v)) km kf rest'' rem
          ⟨inv.loWF, Vec.wf_set inv.hiWF _ _, inv.hlo, ?_, inv.hkm, inv.hkf, inv.hm, inv.hsym⟩ hrun
        intro j hj
        rw [Vec.get_set6 inv.hiWF hk hj]
        split_ifs with heq
        · subst heq; exact le_min (inv.hhi j hj) hdk
        · exact inv.hhi j hj
      · simp only [Bool.and_eq_true, decide_eq_true_eq, h1, ↓reduceIte] at hrun; cases hrun
    · -- op 13: split
      rename_i k v rest'
      by_cases h1 : k < 64 ∧ 1 ≤ v
      · obtain ⟨hk, hv⟩ := h1
        simp only [Bool.and_eq_true, decide_eq_true_eq, hk, hv, and_self, ↓reduceIte] at hrun
        cases hL : run mIdx sym fuel (lo.set 6 k (max (lo.get 6 k) v)) hi km kf rest' with
        | none => simp [hL] at hrun
        | some rem1 =>
          simp only [hL] at hrun
          by_cases hle : v ≤ inst.d (oddMask k)
          · refine ih (lo.set 6 k (max (lo.get 6 k) v)) hi km kf rest' rem1
              ⟨Vec.wf_set inv.loWF _ _, inv.hiWF, ?_, inv.hhi, inv.hkm, inv.hkf, inv.hm, inv.hsym⟩ hL
            intro j hj
            rw [Vec.get_set6 inv.loWF hk hj]
            split_ifs with heq
            · subst heq; exact max_le (inv.hlo j hj) hle
            · exact inv.hlo j hj
          · refine ih lo (hi.set 6 k (min (hi.get 6 k) (v - 1))) km kf rem1 rem
              ⟨inv.loWF, Vec.wf_set inv.hiWF _ _, inv.hlo, ?_, inv.hkm, inv.hkf, inv.hm, inv.hsym⟩ hrun
            intro j hj
            rw [Vec.get_set6 inv.hiWF hk hj]
            split_ifs with heq
            · subst heq; exact le_min (inv.hhi j hj) (by omega)
            · exact inv.hhi j hj
      · simp only [Bool.and_eq_true, decide_eq_true_eq, h1, ↓reduceIte] at hrun; cases hrun
    · -- catch-all
      simp at hrun

/-! ## Section 6: Initial Bounds, S_3(E) Symmetries, and Orbit Cascade -/

private lemma initLo_valid (inst : NormInst) :
    initLo.WF 6 ∧ ∀ k < 64, initLo.get 6 k ≤ inst.d (oddMask k) := by
  refine ⟨Vec.wf_build _ _ _, fun k hk => ?_⟩
  rw [initLo, Vec.get_build6 _ hk]
  have hd_pos : 1 ≤ inst.d (oddMask k) := by
    have h0 : (0 : Fin 7) ∈ oddMask k := by rw [oddMask, mem_ofMask, testBit_oddMask]
    have hne : inst.d (oddMask k) ≠ 0 := fun h => ((inst.zero _).mp h) h0
    omega
  split_ifs with h63 h1 h2 h4
  · simp only [beq_iff_eq] at h63; subst h63
    have : oddMask 63 = Finset.univ := by decide
    rw [this, inst.top]
  · simp only [beq_iff_eq] at h1; subst h1
    have : oddMask 1 = {0, 1} := by decide
    rw [this, inst.p1]
  · simp only [beq_iff_eq] at h2; subst h2
    have : oddMask 2 = {0, 2} := by decide
    rw [this, inst.p2]
  · simp only [beq_iff_eq] at h4; subst h4
    have : oddMask 4 = {0, 3} := by decide
    rw [this, inst.p3]
  · exact hd_pos

private lemma oddMask_card_eq_three : ∀ k < 64, pop6 k = 2 → (oddMask k).card = 3 := by decide

private lemma initHi_valid (inst : NormInst) :
    initHi.WF 6 ∧ ∀ k < 64, inst.d (oddMask k) ≤ initHi.get 6 k := by
  refine ⟨Vec.wf_build _ _ _, fun k hk => ?_⟩
  rw [initHi, Vec.get_build6 _ hk]
  obtain ⟨m, hm, hmq⟩ := inst.hasM
  have hms := inst.movSpec m hm hmq
  have hd_top : inst.d (oddMask k) ≤ 13 := by
    rw [← inst.top]; exact inst.mono _ _ (Finset.subset_univ _)
  have hd_ext : ∀ e : Fin 7, e = 0 ∨ e = 4 ∨ e = 5 ∨ e = 6 → inst.d {0, e} ≤ 1 := by
    intro e he
    have hstep := hm.2.2 {0, e}
    have h0 : (0 : Fin 7) ∉ ({0, e} : Finset (Fin 7)).image m := by
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, not_exists, not_and]
      rintro x (rfl | rfl) hmx
      · exact hmq hmx
      · rcases he with rfl | rfl | rfl | rfl
        · exact hmq hmx
        · have := (hms.2 4).mp hmx; revert this; decide
        · have := (hms.2 5).mp hmx; revert this; decide
        · have := (hms.2 6).mp hmx; revert this; decide
    rw [(inst.zero _).mpr h0] at hstep; omega
  split_ifs with h0 h1 h2 h4 h8 hpop
  · simp only [beq_iff_eq] at h0; subst h0
    have : oddMask 0 = {0, 0} := by decide
    rw [this]; exact hd_ext 0 (.inl rfl)
  · simp only [beq_iff_eq] at h1; subst h1
    have : oddMask 1 = {0, 1} := by decide
    rw [this, inst.p1]
  · simp only [beq_iff_eq] at h2; subst h2
    have : oddMask 2 = {0, 2} := by decide
    rw [this, inst.p2]
  · simp only [beq_iff_eq] at h4; subst h4
    have : oddMask 4 = {0, 3} := by decide
    rw [this, inst.p3]
  · simp only [Bool.or_eq_true, beq_iff_eq] at h8
    rcases h8 with (rfl | rfl) | rfl
    · have : oddMask 8 = {0, 4} := by decide
      rw [this]; exact hd_ext 4 (.inr (.inl rfl))
    · have : oddMask 16 = {0, 5} := by decide
      rw [this]; exact hd_ext 5 (.inr (.inr (.inl rfl)))
    · have : oddMask 32 = {0, 6} := by decide
      rw [this]; exact hd_ext 6 (.inr (.inr (.inr rfl)))
  · simp only [beq_iff_eq] at hpop
    exact inst.tri _ (le_of_eq (oddMask_card_eq_three k hk hpop))
  · exact hd_top

-- The 6 permutations of E = {4, 5, 6} fixing 0, 1, 2, 3
def permFun (p : Fin 6) (x : Fin 7) : Fin 7 :=
  match p.val, x.val with
  | 0, _ => x
  | 1, 5 => 6 | 1, 6 => 5 | 1, _ => x
  | 2, 4 => 5 | 2, 5 => 4 | 2, _ => x
  | 3, 4 => 6 | 3, 6 => 4 | 3, _ => x
  | 4, 4 => 5 | 4, 5 => 6 | 4, 6 => 4 | 4, _ => x
  | 5, 4 => 6 | 5, 5 => 4 | 5, 6 => 5 | 5, _ => x
  | _, _ => x

def permInv (p : Fin 6) : Fin 6 :=
  match p.val with | 4 => 5 | 5 => 4 | _ => p

private lemma perm_left_inv : ∀ (p : Fin 6) (x : Fin 7), permFun (permInv p) (permFun p x) = x := by decide
private lemma perm_right_inv : ∀ (p : Fin 6) (x : Fin 7), permFun p (permFun (permInv p) x) = x := by decide

def permS3 (p : Fin 6) : Equiv.Perm (Fin 7) where
  toFun := permFun p
  invFun := permFun (permInv p)
  left_inv := perm_left_inv p
  right_inv := perm_right_inv p

private lemma permS3_fix0123 : ∀ (p : Fin 6),
    permS3 p 0 = 0 ∧ permS3 p 1 = 1 ∧ permS3 p 2 = 2 ∧ permS3 p 3 = 3 := by
  intro p; fin_cases p <;> decide

def permInst (inst : NormInst) (p : Fin 6) : NormInst :=
  let σ := permS3 p
  have hfix : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 := permS3_fix0123 p
  have hfixS : σ.symm 0 = 0 ∧ σ.symm 1 = 1 ∧ σ.symm 2 = 2 ∧ σ.symm 3 = 3 :=
    ⟨σ.symm_apply_eq.mpr hfix.1.symm, σ.symm_apply_eq.mpr hfix.2.1.symm,
     σ.symm_apply_eq.mpr hfix.2.2.1.symm, σ.symm_apply_eq.mpr hfix.2.2.2.symm⟩
  let conj (f : Fin 7 → Fin 7) : Fin 7 → Fin 7 := fun x => σ (f (σ.symm x))
  have himg_conj (f : Fin 7 → Fin 7) (X : Finset (Fin 7)) :
      (X.image σ).image (conj f) = (X.image f).image σ := by
    ext y; simp [conj]
  have hok_iff (f : Fin 7 → Fin 7) :
      (4 ≤ (Finset.univ.image f).card ∧
       (f 0 ≠ 0 → (Finset.univ.filter fun u => f u ≠ 0).card = 4) ∧
       ∀ X : Finset (Fin 7), inst.d (X.image σ) ≤ 1 + inst.d ((X.image f).image σ)) ↔ inst.ok (conj f) := by
    have hu : (Finset.univ : Finset (Fin 7)).image σ = Finset.univ := by
      ext y; simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨σ.symm y, σ.apply_symm_apply y⟩
    have hcard1 : (Finset.univ.image (conj f)).card = (Finset.univ.image f).card := by
      conv_lhs => rw [← hu]
      rw [himg_conj, Finset.card_image_of_injective _ σ.injective]
    have hcard2 : (Finset.univ.filter fun u => conj f u ≠ 0).card =
        (Finset.univ.filter fun u => f u ≠ 0).card := by
      refine Finset.card_bij (fun u _ => σ.symm u) ?_ ?_ ?_
      · intro u hu
        simp only [mem_filter, mem_univ, true_and, conj] at hu ⊢
        intro h; apply hu; rw [h, hfix.1]
      · intro a _ b _ h; exact σ.symm.injective h
      · intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb
        refine ⟨σ b, ?_, σ.symm_apply_apply b⟩
        simp only [mem_filter, mem_univ, true_and, conj, σ.symm_apply_apply]
        intro h; apply hb; exact σ.injective (h.trans hfix.1.symm)
    have hf0_iff : conj f 0 ≠ 0 ↔ f 0 ≠ 0 := by
      simp only [conj, hfixS.1, ne_eq]
      exact not_congr ⟨fun h => σ.injective (h.trans hfix.1.symm), fun h => by rw [h]; exact hfix.1⟩
    constructor
    · rintro ⟨c1, c2, c3⟩
      refine ⟨hcard1 ▸ c1, fun h => hcard2 ▸ c2 (hf0_iff.mp h), fun Y => ?_⟩
      have hY : (Y.image σ.symm).image σ = Y := by ext y; simp
      have := c3 (Y.image σ.symm)
      rw [hY, ← himg_conj, hY] at this
      exact this
    · rintro ⟨c1, c2, c3⟩
      refine ⟨hcard1.symm ▸ c1, fun h => hcard2.symm ▸ c2 (hf0_iff.mpr h), fun X => ?_⟩
      have := c3 (X.image σ)
      rw [himg_conj] at this
      exact this
  { d := fun X => inst.d (X.image σ)
    top := by
      have hu : (Finset.univ : Finset (Fin 7)).image σ = Finset.univ := by
        ext y; simp only [mem_image, mem_univ, true_and, iff_true]; exact ⟨σ.symm y, σ.apply_symm_apply y⟩
      rw [hu, inst.top]
    mono := fun X Y h => inst.mono _ _ (Finset.image_subset_image h)
    zero := fun X => by
      rw [inst.zero]
      constructor
      · intro h hx; exact h (hfix.1 ▸ Finset.mem_image_of_mem σ hx)
      · intro h hx
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hx
        have : u = 0 := σ.injective (heq.trans hfix.1.symm)
        exact h (this ▸ hu)
    tri := fun X hx => inst.tri _ ((Finset.card_image_le).trans hx)
    growth := fun i => by
      have hcard : (Finset.univ.filter fun x => inst.d ((Finset.univ.erase x).image σ) ≤ i).card =
          (Finset.univ.filter fun y => inst.d (Finset.univ.erase y) ≤ i).card := by
        refine Finset.card_bij (fun x _ => σ x) ?_ (fun a _ b _ h => σ.injective h) ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          have he : (Finset.univ.erase x).image σ = Finset.univ.erase (σ x) := by
            ext y; simp only [mem_image, mem_erase, mem_univ, and_true]
            exact ⟨fun ⟨a, ha, e⟩ => fun h => ha (σ.injective (e.trans h)),
                   fun hy => ⟨σ.symm y, fun h => hy (by rw [← h, σ.apply_symm_apply]), σ.apply_symm_apply y⟩⟩
          rwa [← he]
        · intro y hy
          simp only [mem_filter, mem_univ, true_and] at hy
          refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
          simp only [mem_filter, mem_univ, true_and]
          have he : (Finset.univ.erase (σ.symm y)).image σ = Finset.univ.erase y := by
            ext z; simp only [mem_image, mem_erase, mem_univ, and_true]
            exact ⟨fun ⟨a, ha, e⟩ => fun h => ha (by rw [← h, ← e, σ.symm_apply_apply]),
                   fun hz => ⟨σ.symm z, fun h => hz (σ.symm.injective h), σ.apply_symm_apply z⟩⟩
          rwa [he]
      rw [hcard]; exact inst.growth i
    p1 := by
      have : ({0, 1} : Finset (Fin 7)).image σ = {0, 1} := by simp [hfix.1, hfix.2.1]
      rw [this, inst.p1]
    p2 := by
      have : ({0, 2} : Finset (Fin 7)).image σ = {0, 2} := by simp [hfix.1, hfix.2.2.1]
      rw [this, inst.p2]
    p3 := by
      have : ({0, 3} : Finset (Fin 7)).image σ = {0, 3} := by simp [hfix.1, hfix.2.2.2]
      rw [this, inst.p3]
    hasM := by
      obtain ⟨m, hm, hmq⟩ := inst.hasM
      let m' := fun x => σ.symm (m (σ x))
      have hconj : conj m' = m := by funext x; simp [conj, m']
      refine ⟨m', (hok_iff m').mpr (hconj.symm ▸ hm), ?_⟩
      intro h; apply hmq; exact σ.symm.injective (by simpa [m', hfix.1, hfixS.1] using h)
    stateCut := fun S hne hnu => by
      have hne' : (S.image σ).Nonempty := hne.image σ
      have hnu' : S.image σ ≠ Finset.univ := fun h => hnu (by
        ext x; simp only [mem_univ, iff_true]
        have : σ x ∈ S.image σ := h ▸ mem_univ (σ x)
        obtain ⟨y, hy, he⟩ := mem_image.mp this
        exact σ.injective he ▸ hy)
      obtain ⟨v, hv, g, hg, hgv⟩ := inst.stateCut (S.image σ) hne' hnu'
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      let f := fun x => σ.symm (g (σ x))
      have hconj : conj f = g := by funext x; simp [conj, f]
      refine ⟨u, hu, f, (hok_iff f).mpr (hconj.symm ▸ hg), ?_⟩
      intro hf; apply hgv
      have : g (σ u) = σ (f u) := by simp [f]
      rw [this]; exact mem_image_of_mem σ hf
    movSpec := fun f hf hfn0 => by
      have hg := (hok_iff f).mp hf
      have hgn0 : conj f 0 ≠ 0 := by
        simp only [conj, hfixS.1]; intro h; apply hfn0; exact σ.injective (h.trans hfix.1.symm)
      have hms := inst.movSpec (conj f) hg hgn0
      constructor
      · rcases hms.1 with h | h
        · left; simp only [conj, hfixS.1] at h; exact σ.injective (h.trans hfix.2.1.symm)
        · right; simp only [conj, hfixS.1] at h; exact σ.injective (h.trans hfix.2.2.1.symm)
      · intro u
        have hu := hms.2 (σ u)
        simp only [conj, σ.symm_apply_apply] at hu
        constructor
        · intro h
          rcases hu.mp (h ▸ hfix.1) with e | e | e
          · exact .inl (σ.injective (e.trans hfix.2.1.symm))
          · exact .inr (.inl (σ.injective (e.trans hfix.2.2.1.symm)))
          · exact .inr (.inr (σ.injective (e.trans hfix.2.2.2.symm)))
        · rintro (rfl | rfl | rfl)
          · exact σ.injective ((hu.mpr (.inl hfix.2.1)).trans hfix.1.symm)
          · exact σ.injective ((hu.mpr (.inr (.inl hfix.2.2.1))).trans hfix.1.symm)
          · exact σ.injective ((hu.mpr (.inr (.inr hfix.2.2.2))).trans hfix.1.symm)
    fixSpec := fun f hf hf0 => by
      have hg := (hok_iff f).mp hf
      have hg0 : conj f 0 = 0 := by simp [conj, hfixS.1, hf0, hfix.1]
      have hfs := inst.fixSpec (conj f) hg hg0
      refine ⟨hf0, ?_, ?_⟩
      · rcases hfs.2.1 with h | h
        · left; simp only [conj, hfixS.2.1] at h; exact σ.injective (h.trans hfix.2.1.symm)
        · right; simp only [conj, hfixS.2.1] at h; exact σ.injective (h.trans hfix.2.2.1.symm)
      · rcases hfs.2.2 with h | h | h
        · left; simp only [conj, hfixS.2.2.1] at h; exact σ.injective (h.trans hfix.2.1.symm)
        · right; left; simp only [conj, hfixS.2.2.1] at h; exact σ.injective (h.trans hfix.2.2.1.symm)
        · right; right; simp only [conj, hfixS.2.2.1] at h; exact σ.injective (h.trans hfix.2.2.2.symm) }

private lemma permInst_ok_iff (inst : NormInst) (p : Fin 6) (f : Fin 7 → Fin 7) :
    (permInst inst p).ok f ↔ inst.ok (fun x => permS3 p (f ((permS3 p).symm x))) := by
  let σ := permS3 p
  have hfix : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 := permS3_fix0123 p
  have hfixS : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hfix.1.symm
  have hu : (Finset.univ : Finset (Fin 7)).image σ = Finset.univ := by
    ext y; simp only [mem_image, mem_univ, true_and, iff_true]; exact ⟨σ.symm y, σ.apply_symm_apply y⟩
  have himg (X : Finset (Fin 7)) : (X.image σ).image (fun x => σ (f (σ.symm x))) = (X.image f).image σ := by
    ext y; simp
  have hc1 : (Finset.univ.image (fun x => σ (f (σ.symm x)))).card = (Finset.univ.image f).card := by
    conv_lhs => rw [← hu]
    rw [himg, Finset.card_image_of_injective _ σ.injective]
  have hc2 : (Finset.univ.filter fun u => σ (f (σ.symm u)) ≠ 0).card =
      (Finset.univ.filter fun u => f u ≠ 0).card := by
    refine Finset.card_bij (fun u _ => σ.symm u) ?_ (fun a _ b _ h => σ.symm.injective h) ?_
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
      intro h; apply hu; rw [h, hfix.1]
    · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
      refine ⟨σ b, ?_, σ.symm_apply_apply b⟩
      simp only [mem_filter, mem_univ, true_and, σ.symm_apply_apply]
      intro h; apply hb; exact σ.injective (h.trans hfix.1.symm)
  have hf0 : σ (f (σ.symm 0)) ≠ 0 ↔ f 0 ≠ 0 := by
    rw [hfixS]; exact not_congr ⟨fun h => σ.injective (h.trans hfix.1.symm), fun h => by rw [h]; exact hfix.1⟩
  simp only [NormInst.ok, permInst]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨hc1 ▸ a, fun h => hc2 ▸ b (hf0.mp h), fun Y => ?_⟩
    have hY : (Y.image σ.symm).image σ = Y := by ext y; simp
    have := c (Y.image σ.symm); rw [hY, ← himg, hY] at this; exact this
  · rintro ⟨a, b, c⟩
    refine ⟨hc1.symm ▸ a, fun h => hc2.symm ▸ b (hf0.mpr h), fun X => ?_⟩
    have := c (X.image σ); rwa [himg] at this

-- Conjugating a moving-letter index by permS3 p:
-- Note: if f' = σ.symm ∘ f ∘ σ (i.e. conj f' = f), then f' x = permFun (permInv p) (f (permFun p x))
def permMovCode (p : Fin 6) (mIdx : ℕ) : ℕ :=
  let g (u : Fin 7) : ℕ := (permFun (permInv p) ⟨mEval mIdx (permFun p u).val, by
    have : mEval mIdx (permFun p u).val < 7 := by
      unfold mEval; split <;> omega
    exact this⟩).val
  (g 0 - 1) * 216 + (g 4 - 1) * 36 + (g 5 - 1) * 6 + (g 6 - 1)

def orbMask (mIdx : ℕ) : ℕ :=
  (1 <<< permMovCode 0 mIdx) ||| (1 <<< permMovCode 1 mIdx) ||| (1 <<< permMovCode 2 mIdx) |||
  (1 <<< permMovCode 3 mIdx) ||| (1 <<< permMovCode 4 mIdx) ||| (1 <<< permMovCode 5 mIdx)

private lemma movCode_conj {f : Fin 7 → Fin 7} (hf : MovSpec f) (p : Fin 6) :
    movCode (fun x => (permS3 p).symm (f (permS3 p x))) = permMovCode p (movCode f) := by
  have he (u : Fin 7) : (⟨mEval (movCode f) (permFun p u).val, by unfold mEval; split <;> omega⟩ : Fin 7) =
      f (permFun p u) := Fin.ext (mEval_eq hf (permFun p u))
  unfold permMovCode
  dsimp only
  simp only [he]
  rfl

private lemma permMovCode_group : ∀ (p q : Fin 6), ∃ r : Fin 6,
    ∀ idx < 432, permMovCode p (permMovCode q idx) = permMovCode r idx := by
  decide +kernel

private lemma permMovCode_inv : ∀ (p : Fin 6) (idx : ℕ), idx < 432 →
    permMovCode (permInv p) (permMovCode p idx) = idx := by
  decide +kernel

private lemma permMovCode_zero : ∀ idx < 432, permMovCode 0 idx = idx := by
  decide +kernel

private lemma permMovCode_lt : ∀ (p : Fin 6) (idx : ℕ), idx < 432 →
    permMovCode p idx < 432 := by
  decide +kernel

def IsS3Inv (ban : ℕ) : Prop :=
  ∀ (p : Fin 6) (idx : ℕ), idx < 432 → ban.testBit (permMovCode p idx) = ban.testBit idx

private lemma isS3Inv_zero : IsS3Inv 0 := fun _ _ _ => by simp

private lemma isS3Inv_or {a b : ℕ} (ha : IsS3Inv a) (hb : IsS3Inv b) : IsS3Inv (a ||| b) := by
  intro p idx hidx
  rw [Nat.testBit_or, Nat.testBit_or, ha p idx hidx, hb p idx hidx]

private lemma testBit_orbMask (mIdx idx : ℕ) :
    (orbMask mIdx).testBit idx = true ↔ ∃ p : Fin 6, permMovCode p mIdx = idx := by
  have htb (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
    rw [one_shift, Nat.testBit_two_pow]
  unfold orbMask
  simp only [Nat.testBit_or, Bool.or_eq_true, htb, decide_eq_true_eq]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨p, hp⟩
    fin_cases p
    · exact .inl (.inl (.inl (.inl (.inl hp))))
    · exact .inl (.inl (.inl (.inl (.inr hp))))
    · exact .inl (.inl (.inl (.inr hp)))
    · exact .inl (.inl (.inr hp))
    · exact .inl (.inr hp)
    · exact .inr hp

private lemma isS3Inv_orbMask {mIdx : ℕ} (hm : mIdx < 432) : IsS3Inv (orbMask mIdx) := by
  intro p idx hidx
  apply Bool.eq_iff_iff.mpr
  rw [testBit_orbMask, testBit_orbMask]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨r, hr⟩ := permMovCode_group (permInv p) q
    refine ⟨r, ?_⟩
    rw [← hr mIdx hm, hq, permMovCode_inv p idx hidx]
  · rintro ⟨q, hq⟩
    obtain ⟨r, hr⟩ := permMovCode_group p q
    refine ⟨r, ?_⟩
    rw [← hr mIdx hm, hq]

inductive SymMode where
  | none | swap56 | cyc456 | full456
  deriving DecidableEq

def SymMode.pairs : SymMode → List (ℕ × ℕ)
  | .none => []
  | .swap56 => [(4, 5)]
  | .cyc456 => [(3, 4), (3, 5)]
  | .full456 => [(3, 4), (4, 5)]

def SymMode.ok (mIdx : ℕ) : SymMode → Bool
  | .none => mIdx < 432
  | .swap56 => mIdx < 432 && permMovCode 1 mIdx == mIdx
  | .cyc456 => mIdx < 432 && permMovCode 4 mIdx == mIdx && permMovCode 5 mIdx == mIdx
  | .full456 => mIdx < 432 && permMovCode 1 mIdx == mIdx && permMovCode 2 mIdx == mIdx &&
      permMovCode 3 mIdx == mIdx && permMovCode 4 mIdx == mIdx && permMovCode 5 mIdx == mIdx

private lemma permInst_d_ck (inst : NormInst) (p : Fin 6) (b : Fin 6) :
    (permInst inst p).d (oddMask (ckMask b.val)) =
      inst.d (Finset.univ.erase (permS3 p ⟨b.val + 1, by omega⟩)) := by
  rw [oddMask_ckMask b]
  simp only [permInst]
  congr 1
  ext y; simp only [mem_image, mem_erase, mem_univ, and_true]
  exact ⟨fun ⟨a, ha, e⟩ => fun h => ha ((permS3 p).injective (e.trans h)),
         fun hy => ⟨(permS3 p).symm y, fun h => hy (by rw [← h, (permS3 p).apply_symm_apply]), (permS3 p).apply_symm_apply y⟩⟩

private lemma symMode_achieve (inst : NormInst) (mIdx : ℕ) (mode : SymMode)
    (hok : mode.ok mIdx = true) :
    ∃ p : Fin 6, permMovCode p mIdx = mIdx ∧
      ∀ q ∈ mode.pairs, q.1 < 6 ∧ q.2 < 6 ∧
        (permInst inst p).d (oddMask (ckMask q.2)) ≤ (permInst inst p).d (oddMask (ckMask q.1)) := by
  have hd (p : Fin 6) (b : ℕ) (hb : b < 6) :
      (permInst inst p).d (oddMask (ckMask b)) =
        inst.d (Finset.univ.erase (permS3 p ⟨b + 1, by omega⟩)) :=
    permInst_d_ck inst p ⟨b, hb⟩
  set c4 := inst.d (Finset.univ.erase 4)
  set c5 := inst.d (Finset.univ.erase 5)
  set c6 := inst.d (Finset.univ.erase 6)
  have hp0 : permMovCode 0 mIdx = mIdx := by
    have hlt : mIdx < 432 := by
      cases mode <;> simp only [SymMode.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok <;> omega
    exact permMovCode_zero mIdx hlt
  cases mode with
  | none => exact ⟨0, hp0, fun _ h => by simp [SymMode.pairs] at h⟩
  | swap56 =>
    simp only [SymMode.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    by_cases h56 : c6 ≤ c5
    · refine ⟨0, hp0, fun q hq => ?_⟩
      simp only [SymMode.pairs, List.mem_singleton] at hq; subst hq; dsimp only
      refine ⟨by omega, by omega, ?_⟩
      rw [hd 0 4 (by omega), hd 0 5 (by omega)]; exact h56
    · refine ⟨1, hok.2, fun q hq => ?_⟩
      simp only [SymMode.pairs, List.mem_singleton] at hq; subst hq; dsimp only
      refine ⟨by omega, by omega, ?_⟩
      rw [hd 1 4 (by omega), hd 1 5 (by omega)]; change c5 ≤ c6; omega
  | cyc456 =>
    simp only [SymMode.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    by_cases h4 : c5 ≤ c4 ∧ c6 ≤ c4
    · refine ⟨0, hp0, fun q hq => ?_⟩
      simp only [SymMode.pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> dsimp only
      · refine ⟨by omega, by omega, ?_⟩; rw [hd 0 3 (by omega), hd 0 4 (by omega)]; exact h4.1
      · refine ⟨by omega, by omega, ?_⟩; rw [hd 0 3 (by omega), hd 0 5 (by omega)]; exact h4.2
    · by_cases h5 : c4 ≤ c5 ∧ c6 ≤ c5
      · refine ⟨4, hok.1.2, fun q hq => ?_⟩
        simp only [SymMode.pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> dsimp only
        · refine ⟨by omega, by omega, ?_⟩; rw [hd 4 3 (by omega), hd 4 4 (by omega)]; exact h5.2
        · refine ⟨by omega, by omega, ?_⟩; rw [hd 4 3 (by omega), hd 4 5 (by omega)]; exact h5.1
      · refine ⟨5, hok.2, fun q hq => ?_⟩
        simp only [SymMode.pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> dsimp only
        · refine ⟨by omega, by omega, ?_⟩; rw [hd 5 3 (by omega), hd 5 4 (by omega)]; change c4 ≤ c6; omega
        · refine ⟨by omega, by omega, ?_⟩; rw [hd 5 3 (by omega), hd 5 5 (by omega)]; change c5 ≤ c6; omega
  | full456 =>
    simp only [SymMode.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    by_cases h0 : c6 ≤ c5 ∧ c5 ≤ c4
    · refine ⟨0, hp0, fun q hq => ?_⟩
      simp only [SymMode.pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> dsimp only
      · refine ⟨by omega, by omega, ?_⟩; rw [hd 0 3 (by omega), hd 0 4 (by omega)]; exact h0.2
      · refine ⟨by omega, by omega, ?_⟩; rw [hd 0 4 (by omega), hd 0 5 (by omega)]; exact h0.1
    · by_cases h1 : c5 ≤ c6 ∧ c6 ≤ c4
      · refine ⟨1, hok.1.1.1.1.2, fun q hq => ?_⟩
        simp only [SymMode.pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> dsimp only
        · refine ⟨by omega, by omega, ?_⟩; rw [hd 1 3 (by omega), hd 1 4 (by omega)]; exact h1.2
        · refine ⟨by omega, by omega, ?_⟩; rw [hd 1 4 (by omega), hd 1 5 (by omega)]; exact h1.1
      · by_cases h5 : c5 ≤ c4 ∧ c4 ≤ c6
        · refine ⟨5, hok.2, fun q hq => ?_⟩
          simp only [SymMode.pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> dsimp only
          · refine ⟨by omega, by omega, ?_⟩; rw [hd 5 3 (by omega), hd 5 4 (by omega)]; exact h5.2
          · refine ⟨by omega, by omega, ?_⟩; rw [hd 5 4 (by omega), hd 5 5 (by omega)]; exact h5.1
        · by_cases h2 : c6 ≤ c4 ∧ c4 ≤ c5
          · refine ⟨2, hok.1.1.1.2, fun q hq => ?_⟩
            simp only [SymMode.pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl <;> dsimp only
            · refine ⟨by omega, by omega, ?_⟩; rw [hd 2 3 (by omega), hd 2 4 (by omega)]; exact h2.2
            · refine ⟨by omega, by omega, ?_⟩; rw [hd 2 4 (by omega), hd 2 5 (by omega)]; exact h2.1
          · by_cases h4 : c4 ≤ c6 ∧ c6 ≤ c5
            · refine ⟨4, hok.1.2, fun q hq => ?_⟩
              simp only [SymMode.pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl <;> dsimp only
              · refine ⟨by omega, by omega, ?_⟩; rw [hd 4 3 (by omega), hd 4 4 (by omega)]; exact h4.2
              · refine ⟨by omega, by omega, ?_⟩; rw [hd 4 4 (by omega), hd 4 5 (by omega)]; exact h4.1
            · refine ⟨3, hok.1.1.2, fun q hq => ?_⟩
              simp only [SymMode.pairs, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl <;> dsimp only
              · refine ⟨by omega, by omega, ?_⟩; rw [hd 3 3 (by omega), hd 3 4 (by omega)]; change c5 ≤ c6; omega
              · refine ⟨by omega, by omega, ?_⟩; rw [hd 3 4 (by omega), hd 3 5 (by omega)]; change c4 ≤ c5; omega

private lemma permInst_noBan (inst : NormInst) (p : Fin 6) {ban : ℕ}
    (hinv : IsS3Inv ban)
    (hno : ∀ f, inst.ok f → f 0 ≠ 0 → ban.testBit (movCode f) = false) :
    ∀ g, (permInst inst p).ok g → g 0 ≠ 0 → ban.testBit (movCode g) = false := by
  intro g hg hgn0
  have hfix := permS3_fix0123 p
  have hfixS : (permS3 p).symm 0 = 0 := (permS3 p).symm_apply_eq.mpr hfix.1.symm
  have hg0 : inst.ok (fun x => permS3 p (g ((permS3 p).symm x))) := (permInst_ok_iff inst p g).mp hg
  have hg0_n0 : permS3 p (g ((permS3 p).symm 0)) ≠ 0 := by
    rw [hfixS]; intro h; apply hgn0; exact (permS3 p).injective (h.trans hfix.1.symm)
  have hms0 := inst.movSpec _ hg0 hg0_n0
  have hc : movCode g = permMovCode p (movCode (fun x => permS3 p (g ((permS3 p).symm x)))) := by
    have := movCode_conj hms0 p
    have heq : (fun x => (permS3 p).symm (permS3 p (g ((permS3 p).symm (permS3 p x))))) = g := by
      funext x; simp
    rw [heq] at this; exact this
  rw [hc, hinv p _ (movCode_lt hms0)]
  exact hno _ hg0 hg0_n0

def checkOne (ban mIdx : ℕ) (mode : SymMode) (fuel : ℕ) (stream : List ℕ) : Bool :=
  mode.ok mIdx &&
    (run mIdx mode.pairs fuel initLo initHi (movRank4 &&& (movFull ^^^ ban)) fixRank4 stream == some [])

private lemma step_ban (inst : NormInst) {ban mIdx fuel : ℕ} {mode : SymMode} {stream : List ℕ}
    (hinv : IsS3Inv ban)
    (hno : ∀ f, inst.ok f → f 0 ≠ 0 → ban.testBit (movCode f) = false)
    (hchk : checkOne ban mIdx mode fuel stream = true) :
    IsS3Inv (ban ||| orbMask mIdx) ∧
    ∀ f, inst.ok f → f 0 ≠ 0 → (ban ||| orbMask mIdx).testBit (movCode f) = false := by
  simp only [checkOne, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨hmok, hrun⟩ := hchk
  have hmLt : mIdx < 432 := by
    cases mode <;> simp only [SymMode.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmok <;> omega
  refine ⟨isS3Inv_or hinv (isS3Inv_orbMask hmLt), fun f hf hfn0 => ?_⟩
  rw [Nat.testBit_or, hno f hf hfn0, Bool.false_or, Bool.eq_false_iff]
  intro horb
  obtain ⟨p, hp⟩ := (testBit_orbMask mIdx (movCode f)).mp horb
  let inst1 := permInst inst (permInv p)
  have hfix := permS3_fix0123 (permInv p)
  have hfixS : (permS3 (permInv p)).symm 0 = 0 := (permS3 (permInv p)).symm_apply_eq.mpr hfix.1.symm
  let f1 : Fin 7 → Fin 7 := fun x => (permS3 (permInv p)).symm (f (permS3 (permInv p) x))
  have hf1_ok : inst1.ok f1 := by
    rw [permInst_ok_iff]
    have : (fun x => permS3 (permInv p) (f1 ((permS3 (permInv p)).symm x))) = f := by
      funext x; simp [f1]
    rwa [this]
  have hf1_n0 : f1 0 ≠ 0 := by
    intro h; apply hfn0; simp only [f1, hfix.1] at h
    exact (permS3 (permInv p)).symm.injective (h.trans hfixS.symm)
  have hf1_code : movCode f1 = mIdx := by
    rw [movCode_conj (inst.movSpec f hf hfn0) (permInv p), ← hp, permMovCode_inv p mIdx hmLt]
  have hno1 : ∀ g, inst1.ok g → g 0 ≠ 0 → ban.testBit (movCode g) = false :=
    permInst_noBan inst (permInv p) hinv hno
  obtain ⟨q, hq_fix, hq_sym⟩ := symMode_achieve inst1 mIdx mode hmok
  let inst2 := permInst inst1 q
  have hqfix := permS3_fix0123 q
  have hqfixS : (permS3 q).symm 0 = 0 := (permS3 q).symm_apply_eq.mpr hqfix.1.symm
  let f2 : Fin 7 → Fin 7 := fun x => (permS3 q).symm (f1 (permS3 q x))
  have hf2_ok : inst2.ok f2 := by
    rw [permInst_ok_iff]
    have : (fun x => permS3 q (f2 ((permS3 q).symm x))) = f1 := by funext x; simp [f2]
    rwa [this]
  have hf2_n0 : f2 0 ≠ 0 := by
    intro h; apply hf1_n0; simp only [f2, hqfix.1] at h
    exact (permS3 q).symm.injective (h.trans hqfixS.symm)
  have hf2_code : movCode f2 = mIdx := by
    rw [movCode_conj (inst1.movSpec f1 hf1_ok hf1_n0) q, hf1_code, hq_fix]
  have hno2 : ∀ g, inst2.ok g → g 0 ≠ 0 → ban.testBit (movCode g) = false :=
    permInst_noBan inst1 q hinv hno1
  obtain ⟨hloW, hloB⟩ := initLo_valid inst2
  obtain ⟨hhiW, hhiB⟩ := initHi_valid inst2
  refine run_sound inst2 f2 mIdx mode.pairs fuel initLo initHi
    (movRank4 &&& (movFull ^^^ ban)) fixRank4 stream []
    ⟨hloW, hhiW, hloB, hhiB, ?_, ?_, ⟨hf2_ok, hf2_n0, hf2_code⟩, hq_sym⟩ hrun
  · intro g hg hgn0
    have hms := inst2.movSpec g hg hgn0
    rw [Nat.testBit_and, Nat.testBit_xor, testBit_movRank4 hms hg.1,
      testBit_movFull (movCode_lt hms), hno2 g hg hgn0]
    rfl
  · intro g hg hg0
    exact testBit_fixRank4 (inst2.fixSpec g hg hg0) hg.1

/-! ## Section 7: Batch Runner for Root Orbits & All 76 Certificates -/

def runBatch : ℕ → List (ℕ × SymMode × List ℕ) → Bool × ℕ
  | ban, [] => (true, ban)
  | ban, (mIdx, mode, stream) :: rest =>
    if checkOne ban mIdx mode 500 stream then
      runBatch (ban ||| orbMask mIdx) rest
    else (false, 0)

private lemma runBatch_sound (inst : NormInst) (l : List (ℕ × SymMode × List ℕ)) :
    ∀ ban ban', IsS3Inv ban →
    (∀ f, inst.ok f → f 0 ≠ 0 → ban.testBit (movCode f) = false) →
    runBatch ban l = (true, ban') →
    IsS3Inv ban' ∧ ∀ f, inst.ok f → f 0 ≠ 0 → ban'.testBit (movCode f) = false := by
  induction l with
  | nil =>
    intro ban ban' hi hno h
    simp only [runBatch, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨hi, hno⟩
  | cons hd tl ih =>
    rcases hd with ⟨mIdx, mode, stream⟩
    intro ban ban' hi hno h
    simp only [runBatch] at h
    split_ifs at h with h1
    · obtain ⟨hi1, hno1⟩ := step_ban inst hi hno h1
      exact ih _ ban' hi1 hno1 h
    · simp at h

def rootOrbs : List (ℕ × SymMode × List ℕ) := [
  (8, .none, [7,7,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (9, .none, [7,11,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (10, .none, [7,3,7,19,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (11, .none, [7,35,6,63,0,35]),
  (15, .none, [7,13,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (16, .none, [7,5,7,21,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (17, .none, [7,37,6,63,0,37]),
  (22, .none, [7,9,7,25,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (23, .none, [7,41,6,63,0,41]),
  (44, .none, [7,7,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (45, .none, [7,3,7,11,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (47, .none, [7,35,6,63,0,35]),
  (50, .none, [7,7,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (51, .none, [7,3,7,7,7,11,7,13,7,15,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (52, .none, [7,5,7,7,7,19,7,21,7,23,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (53, .none, [7,39,6,63,0,39]),
  (57, .none, [7,3,7,11,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (58, .none, [7,3,7,9,7,11,7,19,7,25,7,27,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (59, .none, [7,3,7,11,7,31,6,63,6,43,6,35,11,33,31,2,64]),
  (64, .none, [7,19,6,63,0,19]),
  (87, .none, [7,5,7,13,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (89, .none, [7,37,6,63,0,37]),
  (93, .none, [7,5,7,13,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (94, .none, [7,5,7,9,7,13,7,21,7,25,7,29,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (95, .none, [7,5,7,13,7,31,6,63,6,45,6,37,11,33,31,2,64]),
  (100, .none, [7,21,6,63,0,21]),
  (130, .none, [7,25,6,63,0,25]),
  (218, .none, [7,7,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (219, .none, [7,3,7,11,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (221, .none, [7,35,6,63,0,35]),
  (224, .none, [7,7,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (225, .none, [7,3,7,11,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (226, .none, [7,19,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (227, .none, [7,35,6,63,0,35]),
  (230, .none, [7,7,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (231, .none, [7,3,7,7,7,11,7,14,7,15,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (232, .none, [7,6,7,7,7,19,7,22,7,23,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (233, .none, [7,39,6,63,0,39]),
  (237, .none, [7,3,7,11,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (238, .none, [7,3,7,10,7,11,7,19,7,26,7,27,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (239, .none, [7,3,7,11,7,31,6,63,6,43,6,35,11,34,31,2,64]),
  (244, .none, [7,19,6,63,0,19]),
  (267, .none, [7,14,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (268, .none, [7,6,7,22,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (269, .none, [7,38,6,63,0,38]),
  (274, .none, [7,10,7,26,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (275, .none, [7,42,6,63,0,42]),
  (303, .none, [7,6,7,14,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (305, .none, [7,38,6,63,0,38]),
  (309, .none, [7,6,7,14,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (310, .none, [7,6,7,10,7,14,7,22,7,26,7,30,7,31,7,47,7,55,7,59,7,61,7,62,3,0]),
  (311, .none, [7,6,7,14,7,31,6,63,6,46,6,38,11,34,31,2,64]),
  (316, .none, [7,22,6,63,0,22]),
  (346, .none, [7,26,6,63,0,26])
]

def ban54 : ℕ := 930422619781264269524094215136123721786418661970740966341671938026378283826485076286919241692643074473985349291015162669729296128

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_roots : runBatch 0 rootOrbs = (true, ban54) := by
  decide +kernel

def stream54 : List ℕ := [7,15,6,63,13,18,7,6,18,11,18,15,11,34,15,2,96,7,47,9,0,11,50,31,11,50,47,2,96]
def ban55 : ℕ := ban54 ||| orbMask 286
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_54 : checkOne ban54 286 .swap56 200 stream54 = true := by
  decide +kernel

def stream55 : List ℕ := [
  7,15,7,56,6,63,13,18,7,4,19,18,4,23,19,4,31,23,8,0,6,47,11,18,15,11,34,15,2,96,
  7,31,11,50,31,12,79,36,8,2,31,56,12,7,34,9,2,31,36,7,47,11,50,47,2,96]
def ban56 : ℕ := ban55 ||| orbMask 281
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_55 : checkOne ban55 281 .swap56 200 stream55 = true := by
  decide +kernel

def stream56 : List ℕ := [
  7,7,7,56,6,63,11,42,20,11,42,36,13,12,3,11,12,56,12,15,10,5,1,7,7,31,11,42,31,12,
  15,36,2,1,56,12,7,34,7,2,31,36,7,39,11,42,39,2,15,13,19,7,6,19,11,10,12,11,10,7,
  11,19,7,12,15,20,2,1,56,11,10,20,12,7,34,5,3,7,12,20,7,39,11,42,39,12,7,10,7,1,
  39,7,31,11,42,31,2,112,13,33,6,6,33,11,34,12,11,33,7,12,15,36,2,1,56,11,34,36,12,7,
  10,5,3,7,12,36,7,31,11,42,31,12,7,10,3,1,36,7,31,11,33,31,2,7,13,34,7,11,34,12,
  11,34,7,11,34,33,12,15,36,2,1,56,11,34,36,12,7,10,5,3,7,12,36,7,31,11,42,31,12,7,
  10,3,1,36,7,31,11,34,31,2,5,7,39,11,42,39,13,9,8,6,9,11,10,12,11,9,33,11,9,19,
  11,9,34,2,7,13,10,10,11,10,12,11,10,19,11,10,9,11,10,39,12,63,20,8,2,39,56,11,10,20,
  2,5,7,31,11,42,31,12,15,44,2,1,56,11,42,44,13,10,6,11,10,44,12,7,34,3,1,44,7,39,
  11,10,39,2,64,7,31,13,20,4,11,20,56,12,15,49,8,2,31,39,11,42,49,12,15,50,8,2,31,39,
  12,7,41,9,2,49,50,11,42,41,12,15,51,8,2,31,39,12,125,52,10,4,31,39,41,51,11,42,52,2,
  5,12,7,10,4,2,20,44,7,31,12,7,34,4,2,20,44,7,39,13,20,3,11,20,56,12,15,49,6,2,
  31,39,11,42,49,12,15,50,6,2,31,39,12,7,41,7,2,49,50,11,42,41,12,15,51,6,2,31,39,12,
  125,52,8,4,31,39,41,51,11,42,52,2,5,12,7,10,3,2,20,44,7,31,12,7,34,3,2,20,44,7,
  39,13,49,9,11,49,31,11,49,39,2,112,11,42,49,13,41,10,11,41,49,13,50,8,11,50,31,11,50,39,
  2,112,11,41,50,2,7,11,42,41,12,125,52,10,4,31,39,41,49,11,42,52,2,5]
def ban57 : ℕ := ban56 ||| orbMask 347
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_56 : checkOne ban56 347 .none 524 stream56 = true := by
  decide +kernel

def stream57 : List ℕ := [
  7,7,7,56,6,63,11,26,36,13,10,7,6,10,11,10,7,11,18,7,12,15,12,2,1,56,11,10,12,11,
  18,12,12,15,20,2,1,56,11,10,20,11,18,20,2,7,7,18,7,55,7,15,11,26,55,11,26,15,12,15,
  28,2,1,56,11,26,28,13,10,5,6,10,11,10,28,11,18,28,2,7,7,55,13,15,6,6,15,6,18,11,
  10,28,11,18,28,2,7,13,36,3,11,36,56,12,15,41,6,2,15,55,11,26,41,12,15,42,6,2,15,55,
  12,7,25,7,2,41,42,11,26,25,12,15,43,6,2,15,55,12,125,44,8,4,15,25,43,55,11,26,44,2,
  5,12,7,10,3,2,28,36,7,55,12,7,18,3,2,28,36,7,15,13,41,9,11,41,15,11,41,55,2,112,
  11,26,41,13,25,10,11,25,41,13,42,8,11,42,15,11,42,55,2,112,11,25,42,2,7,11,26,25,12,125,
  44,10,4,15,25,41,55,11,26,44,2,5]
def ban58 : ℕ := ban57 ||| orbMask 381
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_57 : checkOne ban57 381 .none 272 stream57 = true := by
  decide +kernel

def stream58 : List ℕ := [
  7,3,7,7,7,15,7,56,6,63,6,51,13,18,7,4,19,18,4,23,19,4,31,23,8,0,6,47,11,35,
  7,11,18,15,12,15,20,2,1,56,11,18,20,12,15,36,2,1,56,11,18,36,2,7,7,19,7,23,7,31,
  11,50,31,12,79,36,8,3,15,23,56,12,7,34,9,2,31,36,7,39,11,51,39,12,15,20,2,1,56,12,
  15,36,2,1,56,12,7,34,6,3,15,20,36,7,35,7,47,11,50,47,2,96]
def ban59 : ℕ := ban58 ||| orbMask 245
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_58 : checkOne ban58 245 .swap56 200 stream58 = true := by
  decide +kernel

def stream59 : List ℕ := [
  7,3,7,7,7,15,7,56,6,63,6,51,13,18,7,6,18,11,34,7,11,18,15,12,15,20,2,1,56,11,
  18,20,12,15,36,2,1,56,11,18,36,2,7,7,34,7,35,7,19,7,31,7,47,11,50,31,11,50,47,2,
  96]
def ban60 : ℕ := ban59 ||| orbMask 250
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_59 : checkOne ban59 250 .swap56 200 stream59 = true := by
  decide +kernel

def stream60 : List ℕ := [
  7,6,7,7,7,15,7,56,6,63,6,54,13,18,7,6,18,11,34,7,11,18,15,12,15,20,2,1,56,11,
  18,20,12,15,36,2,1,56,11,18,36,2,7,7,34,7,38,7,22,7,31,7,47,11,50,31,11,50,47,2,
  96]
def ban61 : ℕ := ban60 ||| orbMask 322
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_60 : checkOne ban60 322 .swap56 200 stream60 = true := by
  decide +kernel

def stream61 : List ℕ := [
  7,6,7,7,7,15,7,56,6,63,6,54,13,17,7,4,19,17,4,23,19,4,31,23,8,0,6,17,6,47,
  6,38,11,17,15,12,15,20,2,1,56,11,18,20,11,34,20,12,111,36,6,2,15,56,11,50,36,12,7,34,
  6,1,15,7,38,7,47,11,50,47,2,7,13,18,7,4,19,18,4,23,19,4,31,23,8,0,6,47,6,38,
  11,18,15,12,15,20,2,1,56,11,18,20,11,34,20,12,111,36,6,2,15,56,11,50,36,12,7,34,6,1,
  15,7,38,7,47,11,50,47,2,7,7,22,7,23,7,31,11,50,31,12,79,36,8,3,15,23,56,11,50,36,
  12,7,34,9,2,31,36,7,39,11,54,39,13,17,6,4,19,17,4,23,19,4,31,23,8,0,6,17,6,47,
  6,38,11,17,7,12,15,20,2,1,56,11,18,20,11,34,20,12,15,36,7,5,15,17,18,20,56,12,7,34,
  8,2,15,36,7,38,7,47,11,54,47,12,7,6,3,1,20,7,15,11,17,15,12,7,34,5,1,15,7,38,
  7,47,11,50,47,2,7,13,18,5,4,19,18,4,23,19,4,31,23,8,0,6,47,13,18,6,4,19,18,4,
  23,19,4,31,23,8,0,6,47,6,38,11,18,7,12,15,20,2,1,56,11,18,20,11,34,20,12,15,36,7,
  5,15,17,18,20,56,12,7,34,8,2,15,36,7,38,7,47,11,54,47,12,7,6,3,1,20,7,15,11,18,
  15,12,7,34,5,1,15,7,38,7,47,11,50,47,2,7,7,22,7,23,7,31,12,15,36,7,3,15,23,56,
  12,7,34,8,2,31,36,7,38,7,39,7,47,11,50,39,11,54,47,12,15,20,2,1,56,11,18,20,11,38,
  20,12,7,36,6,3,17,18,56,12,7,34,7,3,15,23,36,7,38,7,47,11,50,47,2,96,7,22,7,23,
  7,31,12,15,36,6,3,15,23,56,12,7,34,7,2,31,36,7,38,7,47,11,50,47,2,96]
def ban62 : ℕ := ban61 ||| orbMask 317
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_61 : checkOne ban61 317 .swap56 496 stream61 = true := by
  decide +kernel

def stream62 : List ℕ := [
  7,7,7,56,6,63,11,58,36,13,10,7,6,10,6,18,11,10,7,11,18,7,12,15,12,2,1,56,11,10,
  12,11,18,12,11,34,12,12,15,20,2,1,56,11,10,20,11,18,20,11,34,20,12,7,34,5,1,7,7,18,
  7,10,7,39,11,58,39,2,7,7,34,7,39,7,18,7,23,7,15,11,58,39,11,58,23,11,58,15,13,12,
  6,6,12,6,18,11,12,56,12,15,10,5,1,7,7,34,7,18,7,15,12,15,20,2,1,56,11,18,20,11,
  34,20,12,15,26,9,3,15,23,39,7,42,7,47,7,55,9,1,11,58,47,11,63,31,12,7,10,3,1,20,
  7,34,7,39,7,23,11,12,39,12,15,26,6,2,23,39,7,42,7,55,11,58,55,2,15,13,12,4,11,12,
  56,12,15,10,5,1,7,7,34,7,18,7,23,7,15,12,15,20,2,1,56,12,15,26,9,3,15,23,39,7,
  42,7,47,7,55,9,1,11,58,47,11,63,31,11,63,55,12,15,36,2,1,56,12,7,18,6,3,12,20,36,
  7,15,12,15,26,8,3,15,23,39,7,42,7,55,9,1,11,58,31,11,58,55,2,15,13,12,3,11,12,56,
  12,15,10,5,1,7,7,34,7,39,7,18,7,15,12,15,20,2,1,56,12,15,26,9,3,15,23,39,7,42,
  7,47,7,55,9,1,11,58,47,11,63,31,11,63,55,12,15,36,2,1,56,12,7,18,4,3,12,20,36,7,
  15,12,7,34,4,3,12,20,36,7,23,12,15,26,7,3,15,23,39,7,42,7,55,9,1,11,58,31,11,58,
  55,2,15,13,15,7,6,15,6,18,6,34,11,10,12,11,18,12,11,34,12,11,18,7,12,15,20,2,1,56,
  11,10,20,11,18,20,11,34,20,2,7,13,20,5,6,20,11,20,56,11,34,12,12,15,26,9,3,15,23,39,
  7,42,7,47,7,55,9,1,11,58,47,11,63,31,11,63,55,12,15,36,2,1,56,11,34,36,12,7,10,3,
  2,12,36,7,34,7,39,7,23,12,15,26,7,3,15,23,39,7,42,7,55,9,1,11,58,31,11,58,55,2,
  15,13,20,3,11,20,56,12,15,26,9,3,15,23,39,7,42,7,47,7,55,9,1,11,58,47,11,63,31,11,
  63,55,12,15,36,2,1,56,12,7,10,5,3,12,20,36,7,39,12,7,34,5,3,12,20,36,7,23,12,15,
  26,7,3,15,23,39,7,42,7,55,9,1,11,58,31,11,58,55,2,15,13,10,5,6,10,11,10,12,11,10,
  20,11,18,12,11,18,20,12,7,26,8,1,39,7,42,7,47,7,55,11,58,47,11,58,55,2,7,7,39,13,
  15,6,6,15,6,18,11,18,12,11,18,20,11,34,12,11,34,20,12,7,10,3,2,12,20,7,39,12,7,50,
  5,1,39,7,26,7,42,7,47,7,55,11,58,47,11,58,55,2,7,13,23,6,6,23,6,34,11,10,12,11,
  10,20,11,34,12,11,34,20,12,7,42,6,1,39,7,55,9,0,11,58,47,11,58,55,2,7,13,26,8,4,
  27,26,4,31,27,8,1,6,55,11,26,15,11,26,23,11,26,39,11,42,15,11,42,23,11,42,39,2,112,7,
  42,7,47,7,55,9,1,11,58,47,11,58,31,11,58,55,2,112]
def ban63 : ℕ := ban62 ||| orbMask 393
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_62 : checkOne ban62 393 .cyc456 788 stream62 = true := by
  decide +kernel

def stream63 : List ℕ := [
  7,7,7,56,6,63,13,12,7,6,12,11,12,56,11,10,7,2,15,13,20,7,6,20,11,20,56,11,18,7,
  2,15,13,34,10,11,34,7,11,34,12,11,34,20,12,15,36,2,1,56,11,34,36,2,7,7,39,11,58,39,
  13,34,8,11,34,7,11,34,12,11,34,20,12,15,36,2,1,56,11,34,36,2,7,7,39,12,7,10,9,3,
  12,20,39,7,15,11,58,15,12,7,18,9,3,12,20,39,7,23,11,58,23,13,12,6,6,12,11,12,56,12,
  15,10,5,1,7,7,15,12,15,20,2,1,56,11,10,20,12,15,36,2,1,56,11,10,36,12,7,18,7,3,
  15,20,36,7,23,12,15,26,9,3,15,23,39,7,31,11,58,31,12,15,42,9,3,15,23,39,7,47,11,58,
  47,12,7,18,3,2,20,36,7,23,11,12,23,12,7,34,3,2,20,36,7,39,11,12,39,2,31,13,12,4,
  11,12,56,12,15,10,5,1,7,7,15,12,15,20,2,1,56,11,12,20,12,15,36,2,1,56,11,12,36,12,
  7,18,6,4,7,12,20,36,7,23,12,7,34,6,4,7,12,20,36,7,39,12,15,26,8,3,15,23,39,7,
  31,11,58,31,12,15,27,8,3,15,23,39,12,15,42,8,3,15,23,39,7,47,11,58,47,12,15,43,8,2,
  23,39,12,15,52,2,1,56,12,7,50,10,3,31,47,52,7,55,11,63,55,12,31,51,10,2,31,47,11,58,
  51,12,31,53,9,2,27,43,11,58,53,12,31,54,10,2,31,47,11,58,54,2,15,13,12,3,11,12,56,12,
  15,10,5,1,7,7,15,12,15,20,2,1,56,12,15,36,2,1,56,12,7,18,5,4,7,12,20,36,7,23,
  12,7,34,5,4,7,12,20,36,7,39,12,15,26,7,3,15,23,39,7,31,11,58,31,12,15,42,7,3,15,
  23,39,7,47,11,58,47,12,15,52,2,1,56,12,7,50,9,3,31,47,52,7,55,11,58,55,2,15,13,20,
  4,11,20,56,12,15,18,5,1,7,7,23,12,15,36,2,1,56,12,7,10,7,3,12,23,36,7,15,12,15,
  26,9,3,15,23,39,7,31,11,58,31,12,15,50,9,3,15,23,39,7,55,9,0,11,58,47,11,58,55,2,
  15,13,20,3,11,20,56,12,15,18,5,1,7,7,23,12,15,36,2,1,56,12,7,10,5,4,7,12,20,36,
  7,15,12,7,34,5,4,7,12,20,36,7,39,12,15,26,7,3,15,23,39,7,31,11,58,31,12,15,50,7,
  3,15,23,39,7,55,9,0,11,58,47,11,58,55,2,15,13,28,9,4,29,28,4,31,29,8,1,6,28,6,
  47,8,0,6,55,11,28,56,12,15,36,2,1,56,12,7,10,5,4,7,12,20,36,7,15,11,26,15,11,42,
  15,11,50,15,12,7,18,5,4,7,12,20,36,7,23,11,26,23,11,42,23,11,50,23,2,15,13,27,11,4,
  31,27,8,1,6,27,6,47,8,0,6,55,11,26,28,11,26,39,11,42,28,11,42,39,11,50,28,11,50,39,
  2,7,11,58,27,13,28,8,4,29,28,4,31,29,8,1,6,28,6,47,8,0,6,55,11,28,56,12,15,36,
  2,1,56,12,7,10,5,4,7,12,20,36,7,15,11,47,15,11,55,15,12,7,18,5,4,7,12,20,36,7,
  23,11,47,23,11,55,23,12,7,34,3,3,12,20,36,7,39,11,26,39,11,42,39,11,50,39,12,15,26,7,
  2,15,23,7,31,11,58,31,2,15,13,29,11,4,31,29,8,1,6,29,6,47,8,0,6,55,11,26,28,11,
  42,28,11,50,28,11,26,39,11,42,39,11,50,39,2,7,11,58,29,13,30,11,4,31,30,8,1,6,30,6,
  47,8,0,6,55,11,26,28,11,42,28,11,50,28,11,26,39,11,42,39,11,50,39,2,7,11,58,30,13,34,
  6,11,34,12,11,34,20,11,34,7,12,15,36,2,1,56,11,34,36,2,7,7,39,13,31,9,8,1,6,31,
  6,47,8,0,6,55,11,26,39,11,42,39,11,50,39,2,112,13,36,4,11,36,56,12,15,42,9,2,31,39,
  7,47,11,58,47,12,15,50,9,2,31,39,7,55,11,58,55,2,15,12,7,10,5,4,7,12,20,36,7,15,
  12,7,18,5,4,7,12,20,36,7,23,13,10,5,11,10,12,11,10,20,11,10,36,12,7,18,4,3,12,20,
  36,7,23,12,7,34,4,3,12,20,36,7,39,12,7,42,7,3,15,23,39,7,47,11,58,47,12,7,26,6,
  2,23,39,7,31,12,7,42,6,2,23,39,7,47,12,111,52,8,3,31,47,56,12,7,50,9,1,52,7,55,
  11,58,55,2,7,7,15,13,18,5,11,18,12,11,18,20,11,18,36,12,7,50,7,3,15,23,39,7,55,9,
  0,11,58,47,11,58,55,2,7,7,23,13,31,8,8,1,6,31,6,47,8,0,6,55,11,26,15,11,26,23,
  11,42,15,11,42,23,11,50,15,11,50,23,2,112,13,34,5,11,34,12,11,34,20,11,34,36,12,7,42,7,
  3,15,23,39,7,47,11,58,47,12,7,50,7,2,23,39,7,55,11,58,55,2,7,7,39,13,36,3,11,36,
  56,12,15,42,6,3,15,23,39,7,47,11,58,47,12,15,50,6,2,23,39,7,55,11,58,55,2,15,13,10,
  4,11,10,12,11,10,20,11,10,36,12,7,18,3,3,12,20,36,7,23,12,7,34,3,3,12,20,36,7,39,
  12,7,42,6,3,15,23,39,7,47,11,58,47,12,7,26,5,2,23,39,7,31,12,7,42,5,2,23,39,7,
  47,12,111,52,7,3,31,47,56,12,7,50,8,1,52,7,55,11,58,55,2,7,7,15,13,18,4,11,18,12,
  11,18,20,11,18,36,12,7,50,6,3,15,23,39,7,55,9,0,11,58,47,11,58,55,2,7,7,23,13,34,
  4,11,34,12,11,34,20,11,34,36,12,7,42,6,3,15,23,39,7,47,11,58,47,12,7,50,6,2,23,39,
  7,55,11,58,55,2,7,7,39,13,41,8,4,43,41,4,47,43,8,0,6,55,11,41,15,11,41,23,11,41,
  39,11,50,15,11,50,23,11,50,39,2,112,13,42,8,4,43,42,4,47,43,8,0,6,55,11,42,15,11,42,
  23,11,42,39,11,50,15,11,50,23,11,50,39,2,112,7,47,11,58,47,12,111,52,9,3,31,47,56,11,58,
  52,12,7,50,10,3,31,47,52,7,55,11,63,55,13,28,3,11,28,56,12,31,50,9,2,31,47,7,55,11,
  58,55,2,15,13,31,5,8,1,6,31,6,47,8,0,6,55,11,26,28,11,42,28,11,50,28,12,7,52,8,
  4,31,41,42,56,12,7,50,9,3,31,47,52,7,55,11,58,55,2,7,13,42,5,4,43,42,4,47,43,8,
  0,6,55,11,50,28,13,42,6,4,43,42,4,47,43,8,0,11,42,31,11,42,39,11,55,31,12,15,44,2,
  1,56,11,42,44,11,50,44,12,7,50,5,1,39,7,55,11,58,55,2,7,7,47,12,15,52,7,3,31,47,
  56,12,7,50,8,3,31,47,52,7,55,11,58,55,2,112,7,47,12,15,52,6,3,31,47,56,12,7,50,7,
  3,31,47,52,7,55,11,58,55,2,112]
def ban64 : ℕ := ban63 ||| orbMask 353
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_63 : checkOne ban63 353 .full456 1681 stream63 = true := by
  decide +kernel

def stream64 : List ℕ := [
  7,7,7,56,6,63,11,58,12,13,12,9,6,12,11,12,56,11,10,7,2,15,13,18,7,6,18,11,18,7,
  11,34,7,12,15,20,2,1,56,11,18,20,11,34,20,12,15,36,2,1,56,11,18,36,11,34,36,12,7,10,
  5,3,7,20,36,7,15,11,58,15,12,7,10,3,2,20,36,7,15,11,18,15,2,7,7,34,7,39,7,23,
  11,58,39,11,58,23,12,7,10,9,3,12,23,39,7,15,11,58,15,13,12,6,6,12,11,12,56,12,15,10,
  5,1,7,7,15,12,15,20,2,1,56,11,10,20,12,15,26,9,3,15,23,39,7,47,9,0,11,58,31,11,
  58,47,12,15,36,2,1,56,11,10,36,12,7,18,3,2,20,36,7,39,11,12,39,12,7,34,3,2,20,36,
  7,23,11,12,23,2,31,13,12,4,11,12,56,12,15,10,5,1,7,7,15,12,15,20,2,1,56,11,12,20,
  12,15,26,9,3,15,23,39,7,47,9,0,11,58,31,11,58,47,12,15,36,2,1,56,11,12,36,12,7,34,
  6,4,7,12,20,36,7,23,12,15,26,8,2,23,39,7,47,9,0,12,15,27,8,2,23,39,12,15,43,8,
  2,23,39,12,15,52,2,1,56,12,7,50,10,3,31,47,52,7,55,11,63,55,12,31,51,10,2,31,47,11,
  58,51,12,31,53,9,2,27,43,11,58,53,12,31,54,10,2,31,47,11,58,54,2,15,13,12,3,11,12,56,
  12,15,10,5,1,7,7,15,12,15,20,2,1,56,12,15,26,9,3,15,23,39,7,47,9,0,11,58,31,11,
  58,47,12,15,36,2,1,56,12,7,18,5,4,7,12,20,36,7,39,12,7,34,5,4,7,12,20,36,7,23,
  12,15,26,7,2,23,39,7,47,9,0,12,15,52,2,1,56,12,7,50,9,3,31,47,52,7,55,11,58,55,
  2,15,13,20,5,4,21,20,4,23,21,4,31,23,8,0,6,20,6,47,11,20,56,11,34,12,12,15,18,5,
  1,7,7,34,7,39,7,23,12,7,10,8,3,12,23,39,7,15,12,15,26,10,3,15,23,39,7,47,9,0,
  11,63,31,12,15,36,2,1,56,11,34,36,12,15,44,2,1,56,11,26,44,12,15,50,10,3,15,23,39,7,
  55,11,63,55,12,7,10,3,1,44,7,15,12,7,26,7,2,15,39,7,47,9,0,11,58,31,12,7,23,5,
  1,15,12,7,50,6,1,23,7,55,11,58,55,2,7,13,20,3,11,20,56,12,15,18,5,1,7,7,39,12,
  7,10,7,3,12,20,39,7,15,12,15,26,9,3,15,23,39,7,47,9,0,11,58,31,11,58,47,12,15,36,
  2,1,56,12,7,34,5,4,7,12,20,36,7,23,12,15,50,7,2,23,39,7,55,11,58,55,2,15,13,23,
  7,4,31,23,8,0,6,23,6,34,6,47,11,18,12,11,18,20,11,34,12,11,34,20,12,7,10,3,2,12,
  20,7,15,11,26,15,11,34,15,12,7,50,8,1,39,7,55,11,58,55,2,112,13,26,7,6,26,13,18,6,
  6,18,11,18,12,11,18,20,11,34,12,11,34,20,12,7,10,3,2,12,20,7,15,11,18,15,11,42,15,12,
  7,50,8,1,39,7,55,11,58,55,2,112,7,39,12,7,10,7,3,12,23,39,7,15,13,19,6,6,19,6,
  34,11,18,12,11,18,20,11,34,12,11,34,20,12,7,10,3,2,12,20,7,15,11,19,15,11,42,15,12,7,
  50,7,1,39,7,55,11,58,55,2,112,11,26,19,13,21,6,6,21,6,34,11,18,12,11,18,20,11,34,12,
  11,34,20,12,7,10,3,2,12,20,7,15,11,21,15,11,26,15,11,42,15,12,7,50,7,1,39,7,55,11,
  58,55,12,7,51,7,1,39,12,7,52,7,2,39,56,12,15,44,8,3,51,52,56,11,58,44,2,7,11,26,
  21,13,22,6,6,22,6,34,11,18,12,11,18,20,11,34,12,11,34,20,12,7,10,3,2,12,20,7,15,11,
  22,15,11,26,15,11,42,15,12,7,50,7,1,39,7,55,11,58,55,12,7,51,7,1,39,12,7,52,7,2,
  39,56,12,15,44,8,3,51,52,56,11,58,44,2,7,11,26,22,13,23,6,6,23,6,34,11,18,12,11,18,
  20,11,34,12,11,34,20,12,7,10,3,2,12,20,7,15,11,23,15,11,26,15,11,42,15,12,7,50,7,1,
  39,7,55,11,58,55,12,7,51,7,1,39,12,7,52,7,2,39,56,12,15,44,8,3,51,52,56,11,58,44,
  2,7,13,26,11,6,26,11,42,23,11,26,39,11,42,39,11,26,15,11,42,15,2,112,7,47,9,0,11,63,
  31,11,63,47,13,18,5,6,18,11,18,12,11,18,20,11,34,12,11,34,20,12,7,10,3,2,12,20,7,15,
  11,26,15,11,42,15,12,7,50,7,1,39,7,55,11,58,55,12,7,36,2,1,56,11,18,36,2,7,7,39,
  11,26,39,13,11,6,6,11,11,10,12,11,10,20,12,7,18,3,2,12,20,7,39,11,11,39,2,7,11,26,
  11,13,13,6,6,13,11,10,12,11,10,20,12,7,18,3,2,12,20,7,39,11,13,39,11,42,39,12,7,36,
  2,1,56,11,10,36,2,7,11,26,13,13,14,6,6,14,11,10,12,11,10,20,12,7,18,3,2,12,20,7,
  39,11,14,39,11,42,39,12,7,36,2,1,56,11,10,36,2,7,11,26,14,12,15,28,2,1,56,11,26,28,
  11,42,28,13,10,4,11,10,28,12,7,18,3,1,28,7,39,11,42,39,12,7,50,3,1,28,7,55,11,26,
  55,11,42,55,12,7,36,2,1,56,11,10,36,2,7,7,15,11,42,15,13,18,4,11,18,28,12,7,50,6,
  1,39,7,55,11,58,55,12,7,36,2,1,56,11,18,36,2,7,7,39,11,42,39,12,7,50,5,2,28,39,
  7,55,11,58,55,12,15,44,7,2,55,56,12,7,26,8,2,44,55,7,47,9,0,11,58,31,2,112,7,47,
  9,0,11,58,31,11,58,47,12,111,52,8,3,31,47,56,12,7,50,9,3,31,47,52,7,55,11,58,55,2,
  112]
def ban65 : ℕ := ban64 ||| orbMask 358
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_64 : checkOne ban64 358 .swap56 1431 stream64 = true := by
  decide +kernel

def stream65 : List ℕ := [
  7,15,7,56,6,63,11,49,33,11,49,34,13,17,7,11,17,15,12,15,20,2,1,56,12,111,36,6,2,15,
  56,12,7,18,7,2,20,36,12,7,34,7,3,15,20,36,12,3,17,8,2,18,34,7,31,11,49,31,12,3,
  33,8,3,15,18,34,7,47,11,49,47,2,96,7,31,11,49,31,13,18,7,11,18,15,12,15,20,2,1,56,
  11,18,20,12,7,33,8,1,31,7,47,11,49,47,2,96,13,19,7,11,19,15,12,15,20,2,1,56,12,79,
  36,7,5,15,17,18,20,56,12,7,34,8,2,31,36,12,3,33,9,2,31,34,7,47,11,49,47,2,96,13,
  20,5,11,20,56,12,15,36,2,1,56,12,7,34,8,2,31,36,12,3,33,9,2,31,34,7,47,11,49,47,
  2,15,12,79,36,7,4,15,19,20,56,12,7,34,8,2,31,36,12,3,33,9,2,31,34,7,47,11,49,47,
  2,96]
def ban66 : ℕ := ban65 ||| orbMask 29
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_65 : checkOne ban65 29 .swap56 262 stream65 = true := by
  decide +kernel

def stream66 : List ℕ := [
  7,15,7,56,6,63,13,17,7,11,17,15,12,15,20,2,1,56,12,111,36,6,2,15,56,12,7,18,7,2,
  20,36,12,7,34,7,3,15,20,36,12,3,17,8,2,18,34,7,47,9,0,11,49,31,11,49,47,2,96,7,
  47,9,0,11,49,31,11,49,47,2,96]
def ban67 : ℕ := ban66 ||| orbMask 34
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_66 : checkOne ban66 34 .swap56 200 stream66 = true := by
  decide +kernel

def stream67 : List ℕ := [
  7,7,7,56,6,63,13,12,3,11,12,56,12,15,9,6,1,7,7,17,7,55,7,15,11,25,55,11,25,15,
  2,15,13,20,3,11,20,56,12,15,17,6,1,7,7,9,7,15,7,55,11,25,15,11,25,55,2,15,13,33,
  7,6,33,11,33,7,12,15,36,2,1,56,12,7,10,6,4,7,12,20,36,12,7,18,6,4,7,12,20,36,
  12,7,34,3,3,12,20,36,11,9,34,12,3,9,7,3,7,10,18,7,17,7,55,7,15,11,25,55,11,25,
  15,2,112,13,34,7,11,34,12,11,34,20,11,34,7,12,15,36,2,1,56,11,34,36,2,7,13,9,10,6,
  9,11,9,7,11,17,7,11,9,33,11,9,34,11,17,33,11,17,34,2,48,7,55,11,25,55,13,9,9,6,
  9,11,9,7,11,17,7,11,9,33,11,9,34,11,17,33,11,17,34,2,48,7,17,7,15,11,25,15,12,15,
  28,2,1,56,13,9,8,6,9,11,9,33,11,9,34,12,7,10,3,1,28,11,9,10,11,17,10,2,3,7,
  17,7,55,7,15,13,18,7,6,18,6,9,11,18,28,12,7,10,3,1,28,11,9,10,11,17,10,2,3,13,
  35,7,11,35,7,2,112,13,36,5,11,36,56,12,15,41,10,2,15,55,11,25,41,12,15,42,10,2,15,55,
  11,25,42,2,48,12,7,10,5,2,28,36,12,3,17,7,3,10,18,35,7,15,12,7,18,5,2,28,36,13,
  34,6,11,34,28,11,34,36,12,7,41,9,2,15,55,11,25,41,12,7,42,9,2,15,55,11,25,42,2,48,
  12,3,9,6,3,10,18,34,7,55,12,3,17,6,3,10,18,34,7,15,13,36,3,11,36,56,12,15,41,8,
  2,15,55,11,25,41,12,15,42,8,2,15,55,11,25,42,2,48,12,7,10,3,2,28,36,12,7,18,3,2,
  28,36,13,9,6,6,9,11,9,10,11,17,10,2,3,7,55,13,15,7,6,15,6,17,11,9,10,11,17,10,
  2,3,13,34,4,11,34,28,11,34,36,12,7,41,7,2,15,55,11,25,41,12,7,42,7,2,15,55,11,25,
  42,2,48,12,3,9,4,3,10,18,34,7,55,12,3,17,4,3,10,18,34,7,15,13,41,9,11,41,15,11,
  41,55,2,112,11,25,41,13,42,8,11,42,15,11,42,55,2,112,11,25,42,2,48]
def ban68 : ℕ := ban67 ||| orbMask 165
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_67 : checkOne ban67 165 .none 583 stream67 = true := by
  decide +kernel

def stream68 : List ℕ := [
  7,7,7,56,6,63,13,12,3,11,12,56,12,15,9,6,1,7,7,31,11,41,31,12,15,36,2,1,56,12,
  7,34,8,2,31,36,12,3,33,9,2,31,34,7,39,11,41,39,2,15,13,36,8,6,36,11,36,56,11,33,
  7,2,15,13,17,7,11,17,7,12,15,20,2,1,56,12,7,10,8,4,7,12,20,36,12,7,18,8,3,12,
  20,36,12,7,34,8,4,7,12,20,36,12,3,9,9,4,7,10,18,34,7,31,11,41,31,12,3,33,9,4,
  7,10,18,34,7,39,11,41,39,2,112,13,18,9,11,18,12,11,18,7,11,18,36,12,15,20,2,1,56,11,
  18,20,2,7,13,10,9,6,10,11,10,12,11,9,7,11,9,17,11,10,36,12,7,9,9,1,18,7,31,11,
  41,31,12,7,34,8,1,36,12,7,33,9,1,34,7,39,11,41,39,12,15,36,2,1,56,12,7,34,3,1,
  36,11,9,34,12,3,33,4,1,34,11,9,33,2,64,13,19,8,6,19,11,9,7,11,19,7,12,15,20,2,
  1,56,12,7,34,8,4,7,12,20,36,12,3,9,9,3,10,18,34,7,31,11,41,31,12,3,33,9,4,7,
  10,18,34,7,39,11,41,39,2,112,13,19,7,11,19,7,12,15,20,2,1,56,12,7,34,8,4,7,12,20,
  36,12,3,9,9,4,7,10,19,34,7,31,11,41,31,12,3,33,9,4,7,10,19,34,7,39,11,41,39,2,
  112,13,33,10,11,33,7,11,33,19,11,33,10,12,7,34,8,2,12,36,11,33,34,2,3,7,39,11,41,39,
  13,33,9,11,33,19,12,7,34,8,2,12,36,12,3,9,9,4,7,10,19,34,7,31,11,41,31,12,15,36,
  2,1,56,12,7,34,3,2,12,36,11,33,34,12,3,9,4,1,34,7,31,11,33,31,2,3,7,39,13,11,
  11,6,11,11,9,19,11,9,10,11,11,39,2,3,11,41,11,13,13,11,6,13,11,9,7,11,9,19,11,9,
  10,11,13,39,12,3,44,2,1,56,12,7,10,3,1,44,12,3,33,7,2,10,19,7,39,11,9,39,2,3,
  11,41,13,13,9,10,11,9,19,11,9,10,12,15,36,2,1,56,12,7,10,3,2,12,36,12,3,33,7,2,
  10,19,7,39,11,9,39,2,3,7,31,11,41,31,12,15,44,2,1,56,13,10,6,6,10,11,10,44,12,7,
  34,3,1,44,11,9,34,11,10,34,12,3,33,4,1,34,11,10,33,2,64,13,33,8,11,33,10,11,33,19,
  12,7,34,3,1,44,11,33,34,2,3,7,39,13,51,11,11,51,39,13,9,7,11,9,10,13,9,8,11,9,
  19,12,7,10,3,1,44,13,9,9,11,9,33,13,18,5,11,18,44,13,18,6,13,7,5,13,20,6,11,20,
  56,11,20,44,12,15,27,9,1,39,11,51,27,13,6,4,11,6,44,12,15,55,11,1,31,11,63,55,2,80,
  11,7,6,11,18,6,13,5,5,11,5,10,13,13,10,11,13,39,12,3,55,11,1,31,11,63,55,2,80,13,
  14,4,11,14,44,12,7,21,7,1,19,12,15,50,10,2,13,21,11,41,50,2,80,13,15,10,11,15,39,12,
  3,55,11,1,31,11,63,55,2,80,11,51,15,13,17,5,11,17,14,12,3,21,9,2,19,39,12,15,50,10,
  1,21,11,41,50,2,15,11,20,17,13,21,10,11,21,39,12,3,34,5,1,17,11,9,34,2,3,12,15,50,
  10,1,21,11,41,50,2,15,11,18,5,2,15,12,7,34,6,2,20,44,11,9,34,2,3,11,18,7,2,112,
  12,3,33,6,2,10,18,7,39,11,9,39,2,3,12,3,33,5,2,10,18,7,39,11,9,39,2,3,7,31,
  11,51,31,2,112,7,31,11,51,31,2,112,7,31,11,51,31,2,112,11,41,51,2,80]
def ban69 : ℕ := ban68 ||| orbMask 131
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_68 : checkOne ban68 131 .none 914 stream68 = true := by
  decide +kernel

def stream69 : List ℕ := [
  7,3,7,7,7,15,7,56,6,63,6,51,13,17,7,11,17,7,12,15,20,2,1,56,13,17,9,6,17,11,
  17,15,11,33,15,2,96,7,35,7,39,7,31,11,49,39,11,51,31,12,15,36,2,1,56,12,7,18,7,3,
  15,20,36,12,7,34,7,3,15,20,36,12,3,33,8,3,15,18,34,7,19,7,47,11,51,47,2,96,7,33,
  7,35,7,19,7,31,7,47,11,49,31,11,49,47,2,96]
def ban70 : ℕ := ban69 ||| orbMask 70
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_69 : checkOne ban69 70 .swap56 200 stream69 = true := by
  decide +kernel

def stream70 : List ℕ := [
  7,3,7,7,7,15,7,56,6,63,6,51,13,17,9,4,19,17,4,23,19,4,31,23,8,0,6,47,11,17,
  15,11,35,15,2,96,7,19,7,31,11,51,31,13,17,6,13,20,5,11,20,56,12,15,19,6,1,7,7,31,
  12,15,36,2,1,56,12,7,34,8,2,31,36,12,3,33,9,2,31,34,7,39,11,51,39,2,15,13,19,7,
  11,19,7,12,15,20,2,1,56,13,33,8,11,33,15,12,15,36,2,1,56,12,7,34,3,2,20,36,11,17,
  34,11,33,34,2,3,7,35,7,47,11,49,47,2,96,7,31,12,79,36,7,4,15,19,20,56,12,7,34,8,
  2,31,36,12,3,33,9,2,31,34,7,39,11,51,39,12,15,36,2,1,56,12,7,34,7,3,15,20,36,12,
  3,33,8,2,31,34,7,35,7,47,11,51,47,2,96,7,19,7,23,7,31,12,79,36,7,3,15,23,56,12,
  7,34,8,2,31,36,12,3,33,9,2,31,34,7,39,11,51,39,12,15,36,2,1,56,12,7,34,7,3,15,
  23,36,12,3,33,8,2,31,34,7,35,7,47,11,51,47,2,96]
def ban71 : ℕ := ban70 ||| orbMask 65
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_70 : checkOne ban70 65 .swap56 308 stream70 = true := by
  decide +kernel

def stream71 : List ℕ := [
  7,5,7,7,7,15,7,56,6,63,6,53,13,17,7,6,17,11,17,7,12,15,20,2,1,56,13,17,9,6,
  17,11,17,15,11,33,15,2,96,7,39,11,49,39,13,17,8,6,17,11,33,7,11,17,15,12,15,36,2,1,
  56,12,7,18,3,2,20,36,11,17,18,11,33,18,12,3,33,7,1,15,7,21,7,47,11,49,47,2,3,7,
  33,7,37,7,39,7,21,7,31,7,47,11,49,31,11,53,47,12,15,52,2,1,56,13,12,4,11,12,56,13,
  18,5,11,18,52,12,7,25,7,1,15,12,7,26,7,1,15,12,7,21,8,2,25,26,7,47,11,49,47,2,
  7,11,17,18,11,33,18,12,3,42,9,2,15,39,11,49,42,2,3,12,7,34,4,2,12,52,11,17,34,11,
  33,34,2,3,7,33,7,37,7,21,7,31,7,47,11,49,31,11,49,47,2,96]
def ban72 : ℕ := ban71 ||| orbMask 106
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_71 : checkOne ban71 106 .swap56 252 stream71 = true := by
  decide +kernel

def stream72 : List ℕ := [
  7,5,7,7,7,15,7,56,6,63,6,53,13,20,8,6,20,11,20,56,11,17,7,2,15,13,21,9,4,23,
  21,4,31,23,8,0,6,21,6,47,6,37,11,33,7,11,17,15,11,37,15,12,15,20,2,1,56,12,15,36,
  2,1,56,12,7,18,3,2,20,36,11,17,18,11,33,18,12,7,34,7,3,15,20,36,11,21,34,11,49,34,
  12,3,5,4,1,18,7,15,11,33,15,2,3,7,31,11,49,31,13,23,9,4,31,23,8,0,6,23,6,47,
  6,37,11,33,7,11,17,15,12,15,20,2,1,56,12,15,36,2,1,56,12,7,18,3,2,20,36,11,17,18,
  11,33,18,12,7,34,7,3,15,20,36,11,49,34,12,3,33,7,1,15,7,37,7,47,11,49,47,2,3,13,
  33,7,11,33,7,12,15,36,2,1,56,12,7,34,8,3,15,20,36,12,3,33,9,3,15,23,34,7,37,7,
  39,7,47,11,53,39,11,63,47,13,5,5,13,18,6,6,18,11,18,36,12,7,34,3,1,36,11,17,34,11,
  33,34,2,3,11,33,18,13,18,4,11,18,36,12,7,34,3,1,36,11,33,34,12,3,17,4,1,34,7,21,
  7,31,12,3,33,7,1,31,7,37,7,47,11,49,47,2,3,11,5,18,13,9,5,11,9,18,12,3,17,4,
  1,18,7,21,7,31,11,33,17,12,7,34,7,2,31,36,12,3,33,8,1,34,7,39,11,49,39,12,15,52,
  2,1,56,12,95,12,5,4,17,18,52,56,12,7,34,6,2,12,52,12,3,33,7,1,34,7,37,7,47,11,
  49,47,2,32,11,33,9,13,10,4,11,10,36,13,17,6,11,17,18,13,20,5,11,20,56,12,15,51,11,1,
  39,11,63,51,13,12,4,11,12,56,11,12,36,12,15,27,6,1,7,12,63,33,7,1,27,7,37,7,47,11,
  49,47,2,3,11,20,12,13,20,6,11,20,9,12,3,33,7,1,15,7,37,7,47,11,49,47,2,3,12,7,
  34,6,3,12,20,36,12,3,33,7,2,15,34,7,37,7,47,11,49,47,2,3,12,7,34,7,3,15,20,36,
  12,3,33,8,2,15,34,7,37,7,47,11,53,47,2,3,7,21,7,31,11,33,17,12,7,34,7,2,15,36,
  12,3,33,8,2,31,34,7,37,7,47,11,53,47,2,64,11,5,10,11,33,10,12,3,17,4,2,10,18,11,
  33,17,2,64,7,15,11,33,15,12,111,20,6,2,15,56,12,7,18,7,3,15,20,36,12,7,34,7,2,20,
  36,12,3,33,8,2,18,34,7,39,11,49,39,12,15,20,2,1,56,12,7,34,3,2,20,36,11,33,34,12,
  3,17,4,1,34,7,23,11,33,23,2,3,7,37,7,47,11,49,47,2,96]
def ban73 : ℕ := ban72 ||| orbMask 101
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_72 : checkOne ban72 101 .swap56 671 stream72 = true := by
  decide +kernel

def stream73 : List ℕ := [
  7,7,7,56,6,63,13,9,10,6,9,6,17,11,9,7,11,17,7,11,33,7,2,112,7,39,11,57,39,13,
  9,9,6,9,6,17,11,9,7,11,17,7,11,33,7,2,112,7,33,7,39,7,23,11,57,23,13,11,9,6,
  11,6,17,11,11,7,11,17,7,11,33,7,2,112,13,12,6,11,12,56,12,15,9,6,1,7,7,33,7,39,
  7,17,7,23,7,15,11,57,15,12,15,20,2,1,56,11,12,20,12,15,25,10,3,15,23,39,7,47,11,63,
  47,12,15,27,10,3,15,23,39,11,57,27,12,15,36,2,1,56,11,12,36,12,15,41,10,3,15,23,39,7,
  55,9,1,11,63,31,12,15,25,9,3,11,23,39,7,47,11,57,47,12,15,41,9,2,23,39,7,55,11,57,
  55,2,15,13,12,3,11,12,56,12,15,9,6,1,7,7,33,7,39,7,17,7,23,7,15,11,57,15,12,15,
  11,6,1,7,12,15,20,2,1,56,12,15,36,2,1,56,12,7,18,6,4,7,12,20,36,12,7,34,6,4,
  7,12,20,36,12,3,17,7,4,7,11,18,34,7,15,12,15,25,9,3,15,23,39,7,47,11,57,47,12,15,
  41,9,3,15,23,39,7,55,9,1,11,57,31,11,57,55,2,15,13,15,11,6,15,6,17,6,33,11,9,7,
  11,17,7,11,33,7,2,112,11,57,15,13,15,9,6,15,6,17,11,17,7,11,33,7,12,15,20,2,1,56,
  12,15,36,2,1,56,12,7,10,6,4,7,12,20,36,11,17,10,12,7,18,3,3,12,20,36,11,17,18,12,
  7,34,3,3,12,20,36,11,17,34,2,3,13,19,8,6,19,6,33,6,9,11,19,7,11,33,7,12,15,20,
  2,1,56,12,15,36,2,1,56,12,7,18,3,3,12,20,36,11,9,18,11,17,18,11,33,18,12,7,34,3,
  3,12,20,36,11,9,34,11,17,34,11,33,34,2,3,13,23,10,6,23,6,33,6,9,11,9,7,11,17,7,
  11,33,7,2,112,13,25,9,4,27,25,4,31,27,8,1,6,25,6,55,11,25,19,13,9,5,13,15,6,6,
  15,13,23,6,6,23,13,26,4,11,26,12,13,20,5,11,20,56,12,15,19,6,1,7,11,41,19,11,49,19,
  12,15,36,2,1,56,11,20,36,12,15,44,2,1,56,11,26,44,12,7,34,3,1,44,11,9,34,11,17,34,
  11,33,34,12,15,49,10,3,15,23,39,7,31,11,63,31,2,3,13,20,3,11,20,56,12,15,17,6,1,7,
  7,9,7,15,7,39,11,25,15,12,15,19,6,1,7,11,41,19,11,49,19,12,15,25,10,2,23,39,7,47,
  11,63,47,12,15,36,2,1,56,12,7,10,5,3,12,20,36,12,7,34,5,3,12,20,36,12,3,33,7,4,
  7,10,19,34,7,23,12,15,25,9,2,23,39,7,41,7,47,7,55,9,1,11,57,47,11,63,31,11,63,55,
  12,7,18,5,3,12,20,36,12,3,9,6,3,10,18,34,7,39,11,25,39,12,3,33,6,3,10,18,34,7,
  23,11,25,23,2,15,11,26,20,13,21,8,6,21,11,33,7,12,15,36,2,1,56,12,7,10,6,4,7,12,
  20,36,11,41,10,11,49,10,12,7,18,6,4,7,12,20,36,11,41,18,11,49,18,12,7,34,3,3,12,20,
  36,11,9,34,11,17,34,11,33,34,12,3,27,10,2,15,23,11,57,27,12,3,33,7,2,10,18,7,23,12,
  3,25,9,2,15,23,7,47,11,57,47,12,3,27,9,2,15,23,12,3,51,10,3,15,23,27,11,57,51,12,
  7,10,3,3,12,20,36,11,9,10,11,17,10,11,33,10,2,3,11,25,21,13,22,9,6,22,6,33,11,9,
  7,11,33,7,12,15,36,2,1,56,12,7,10,3,3,12,20,36,11,33,10,12,7,18,6,4,7,12,20,36,
  11,33,18,12,7,34,3,3,12,20,36,11,33,34,2,3,13,22,8,6,22,11,33,7,12,15,36,2,1,56,
  12,7,10,6,4,7,12,20,36,11,41,10,11,49,10,12,7,18,6,4,7,12,20,36,11,41,18,11,49,18,
  12,7,34,3,3,12,20,36,11,9,34,11,17,34,11,33,34,12,3,25,9,2,15,22,7,47,11,57,47,12,
  3,27,10,2,15,23,11,57,27,12,3,33,7,2,10,18,7,23,12,3,27,9,2,15,23,12,3,51,10,3,
  15,23,27,11,57,51,12,7,10,3,3,12,20,36,11,9,10,11,17,10,11,33,10,2,3,11,25,22,13,23,
  8,6,23,11,33,7,12,15,36,2,1,56,12,7,10,6,4,7,12,20,36,11,41,10,11,49,10,12,7,18,
  6,4,7,12,20,36,11,41,18,11,49,18,12,7,34,3,3,12,20,36,11,9,34,11,17,34,11,33,34,12,
  3,25,9,1,15,7,47,11,57,47,12,3,27,9,1,15,11,57,27,12,3,51,10,2,23,27,11,57,51,12,
  7,10,3,3,12,20,36,11,9,10,11,17,10,2,3,13,25,11,4,27,25,4,31,27,8,1,6,25,6,55,
  11,41,23,11,49,23,11,25,15,11,41,15,11,49,15,2,112,7,47,11,63,47,13,27,11,4,31,27,8,1,
  6,27,6,55,11,41,23,11,49,23,11,27,15,11,41,15,11,49,15,2,112,11,57,27,13,28,4,11,28,56,
  12,15,36,2,1,56,12,7,10,6,4,7,12,20,36,12,7,18,6,4,7,12,20,36,12,7,34,6,4,7,
  12,20,36,12,3,9,7,4,7,10,18,34,7,39,12,15,25,9,2,15,39,7,41,7,47,7,55,9,1,11,
  57,47,11,63,31,11,63,55,12,7,34,3,3,12,20,36,11,9,34,11,17,34,11,33,34,12,3,27,9,1,
  15,12,3,51,10,2,23,27,11,57,51,12,7,10,3,3,12,20,36,11,9,10,11,17,10,2,3,13,28,3,
  11,28,56,12,15,36,2,1,56,12,7,10,6,3,7,28,36,12,7,18,6,3,7,28,36,12,7,34,6,3,
  7,28,36,12,3,9,7,4,7,10,18,34,7,39,12,15,25,9,2,15,39,7,41,7,47,7,55,9,1,11,
  57,47,11,63,31,11,63,55,12,7,34,3,3,12,20,36,11,9,34,11,17,34,11,33,34,12,3,27,9,1,
  15,12,3,51,10,2,23,27,11,57,51,12,7,10,3,3,12,20,36,11,9,10,11,17,10,2,3,11,26,28,
  13,29,11,4,31,29,8,1,6,29,6,55,11,41,23,11,49,23,11,41,15,11,49,15,12,15,36,2,1,56,
  12,7,34,3,2,28,36,11,9,34,11,17,34,11,33,34,2,3,11,57,29,13,30,11,4,31,30,8,1,6,
  30,6,55,11,41,23,11,49,23,11,41,15,11,49,15,12,15,36,2,1,56,12,7,34,3,2,28,36,11,9,
  34,11,17,34,11,33,34,2,3,11,57,30,13,9,6,13,33,7,11,33,7,12,15,36,2,1,56,12,7,34,
  3,2,28,36,11,9,34,11,17,34,11,33,34,2,3,11,41,33,11,49,33,13,34,7,11,34,28,11,34,7,
  12,15,36,2,1,56,11,34,36,2,7,11,41,34,11,49,34,13,9,8,11,9,7,11,9,33,11,9,34,12,
  7,10,3,1,28,11,9,10,11,17,10,11,33,10,12,3,41,8,1,23,7,55,11,57,55,2,3,7,39,13,
  19,6,13,34,4,11,34,28,13,6,4,11,6,28,12,7,35,6,1,7,11,41,35,11,49,35,2,7,11,9,
  6,11,17,6,11,33,6,13,10,4,11,10,28,12,7,18,3,1,28,11,9,18,11,17,18,11,33,18,12,7,
  41,9,1,39,7,55,9,0,11,57,47,2,3,11,9,10,11,17,10,11,33,10,13,3,5,11,3,6,13,9,
  7,11,9,7,12,7,49,9,3,15,23,39,12,3,50,10,1,49,11,57,50,12,3,50,8,2,23,33,12,3,
  41,9,3,23,39,50,7,55,11,57,55,2,3,7,39,11,25,39,13,11,7,11,11,7,12,7,49,9,3,15,
  23,39,12,3,50,10,1,49,11,57,50,12,3,35,6,1,7,11,41,35,11,49,35,2,3,11,25,11,12,7,
  34,4,1,6,11,9,34,12,3,41,8,1,23,7,55,11,57,55,2,3,11,9,3,11,19,3,12,7,50,9,
  3,15,23,39,11,57,50,12,3,33,5,1,3,7,23,11,41,23,11,49,23,2,3,11,9,34,11,17,34,11,
  33,34,2,3,5,17,19,7,15,11,41,19,11,49,19,11,25,15,11,41,15,11,49,15,12,7,34,3,1,28,
  11,9,34,11,17,34,11,33,34,2,3,7,39,11,25,39,11,41,39,11,49,39,2,112,11,9,26,11,17,26,
  11,33,26,2,3,5,19,23,5,17,19,7,15,11,25,23,11,41,23,11,49,23,11,25,15,11,41,15,11,49,
  15,2,112,5,11,15,5,9,11,7,39,11,25,15,11,41,15,11,49,15,11,25,39,11,41,39,11,49,39,2,
  112,7,33,7,39,7,23,11,25,39,11,41,39,11,49,39,11,25,23,11,41,23,11,49,23,2,112,7,41,7,
  47,7,55,9,1,11,57,47,11,57,31,11,57,55,2,112]
def ban74 : ℕ := ban73 ||| orbMask 177
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_73 : checkOne ban73 177 .cyc456 2106 stream73 = true := by
  decide +kernel

def stream74 : List ℕ := [
  7,7,7,56,6,63,13,12,8,6,12,11,12,56,11,9,7,2,15,13,17,10,6,17,11,17,7,11,33,7,
  12,15,20,2,1,56,12,15,36,2,1,56,12,7,10,8,4,7,12,20,36,11,17,10,12,7,18,8,3,12,
  20,36,11,17,18,12,7,34,8,3,12,20,36,11,17,34,2,3,7,39,11,57,39,13,18,9,6,18,6,33,
  11,17,7,11,33,7,11,18,12,12,15,20,2,1,56,11,18,20,12,15,36,2,1,56,11,18,36,2,7,13,
  23,11,6,23,6,33,11,17,7,11,33,7,11,33,18,12,15,20,2,1,56,12,15,36,2,1,56,12,7,10,
  8,4,7,12,20,36,11,33,10,12,7,34,8,3,12,20,36,11,33,34,2,3,11,57,23,13,25,6,6,25,
  13,34,9,6,34,6,17,11,17,7,11,33,7,11,34,12,12,15,20,2,1,56,11,34,20,12,15,36,2,1,
  56,11,34,36,2,7,13,58,4,13,60,3,11,60,56,13,17,9,6,17,11,17,7,11,33,7,12,15,9,6,
  1,7,7,15,11,33,9,11,17,15,12,15,10,6,1,7,11,33,10,2,96,7,39,13,18,8,6,18,6,33,
  11,18,7,11,33,7,12,15,9,6,1,7,7,15,12,15,11,6,1,7,12,15,20,2,1,56,11,18,20,12,
  15,36,2,1,56,11,18,36,12,7,17,7,1,11,7,33,7,23,12,15,25,10,3,15,23,39,7,47,9,0,
  11,63,31,11,63,47,12,7,34,3,2,20,36,11,17,34,11,33,34,12,15,27,10,3,15,23,39,11,57,27,
  12,15,43,10,3,15,23,39,11,57,43,12,7,10,3,2,20,36,11,17,10,11,33,10,12,3,9,4,1,34,
  11,17,9,2,7,13,19,9,6,19,6,33,11,17,7,11,33,7,12,15,9,6,1,7,7,15,11,33,9,11,
  19,15,12,15,10,6,1,7,11,33,10,2,96,13,23,10,4,31,23,8,0,6,23,6,33,6,47,11,17,7,
  11,33,7,12,15,9,6,1,7,7,15,11,23,15,11,25,15,11,33,15,2,96,13,25,7,13,33,9,6,33,
  11,17,7,11,33,7,12,15,9,6,1,7,7,15,11,17,9,11,33,15,12,15,10,6,1,7,11,17,10,2,
  96,13,9,10,11,9,7,11,9,19,11,9,33,11,9,34,2,16,7,15,11,57,15,13,34,8,6,34,6,17,
  11,17,7,11,34,7,12,15,9,6,1,7,7,15,12,15,20,2,1,56,11,34,20,12,15,25,10,3,15,23,
  39,7,47,11,63,47,12,15,27,10,3,15,23,39,11,57,27,12,15,36,2,1,56,11,34,36,12,7,18,3,
  2,20,36,11,17,18,11,33,18,12,15,43,10,3,15,23,39,11,57,43,12,7,10,3,2,20,36,11,17,10,
  11,33,10,12,3,9,4,1,18,11,33,9,2,7,13,35,9,6,35,6,17,11,17,7,11,33,7,12,15,9,
  6,1,7,7,15,11,17,9,11,35,15,12,15,10,6,1,7,11,17,10,2,96,13,27,11,4,31,27,8,0,
  6,27,6,47,11,41,35,11,27,23,11,27,39,13,9,7,11,9,7,12,15,12,2,1,56,13,9,8,13,9,
  9,11,9,18,11,9,34,13,10,6,11,10,12,13,17,6,6,17,13,17,7,11,17,7,12,15,20,2,1,56,
  11,10,20,12,7,18,3,2,12,20,11,17,18,11,33,18,12,7,34,3,2,12,20,11,17,34,11,33,34,2,
  3,7,39,11,9,17,11,9,39,2,7,7,39,11,9,17,11,9,39,2,7,11,9,10,2,3,7,15,11,27,
  15,12,15,28,2,1,56,12,15,33,6,1,7,7,23,11,9,33,11,41,23,12,15,34,6,1,7,11,9,34,
  12,7,10,3,1,28,11,9,10,12,3,11,8,1,23,11,41,11,12,3,13,8,1,23,11,41,13,2,15,7,
  15,11,25,15,11,41,15,12,15,33,6,1,7,7,17,7,23,7,39,11,41,23,11,41,39,2,15,7,15,11,
  25,15,11,41,15,12,15,33,6,1,7,7,17,7,23,7,39,11,41,23,11,41,39,2,15,5,25,27,7,47,
  9,0,11,57,27,11,63,31,11,63,47,13,55,12,6,55,11,49,23,11,49,39,13,9,5,13,17,7,6,17,
  11,17,7,12,15,20,2,1,56,13,7,5,13,9,7,11,9,7,12,15,33,6,1,7,7,23,12,15,9,8,
  3,23,33,34,7,15,11,49,15,2,15,7,15,11,49,15,12,15,43,10,3,15,23,39,11,57,43,12,15,52,
  2,1,56,13,10,5,11,10,52,12,7,18,3,1,52,11,7,18,11,9,18,11,17,18,11,33,18,12,3,5,
  4,1,18,12,3,10,5,1,5,11,17,10,12,3,33,6,1,10,7,17,7,39,12,3,25,9,1,39,7,47,
  11,57,47,2,3,11,17,10,11,33,10,13,18,5,11,18,52,12,7,34,3,1,52,11,17,34,11,33,34,2,
  3,11,17,18,11,33,18,2,3,11,33,7,12,15,9,5,1,7,11,17,9,12,15,10,5,1,7,11,17,10,
  12,15,11,5,1,7,12,15,36,2,1,56,12,7,18,3,2,20,36,11,9,18,11,17,18,11,33,18,12,3,
  33,6,1,11,7,17,7,39,12,3,25,9,1,39,7,47,11,57,47,2,3,7,33,7,39,7,23,12,15,9,
  8,3,17,18,39,7,15,11,49,15,12,15,9,6,1,7,7,15,12,15,25,9,3,15,23,39,7,47,9,0,
  11,55,31,11,55,47,11,57,31,11,57,47,2,96,7,15,11,25,15,11,49,15,12,15,20,2,1,56,12,15,
  36,2,1,56,12,7,18,6,3,15,20,36,12,7,34,6,3,15,20,36,12,3,17,7,3,15,18,34,7,39,
  12,3,33,7,3,15,18,34,7,23,12,15,25,9,2,23,39,7,47,9,0,11,55,31,11,55,47,11,57,31,
  11,57,47,2,96,11,63,55,13,23,9,6,23,6,33,11,17,7,11,33,7,12,15,9,6,1,7,7,15,11,
  33,9,11,23,15,12,15,10,6,1,7,11,33,10,12,15,20,2,1,56,12,15,36,2,1,56,12,7,34,3,
  2,20,36,11,17,34,11,33,34,12,3,25,8,1,15,7,47,9,0,11,57,31,2,3,13,25,9,6,25,13,
  17,5,13,23,6,6,23,13,26,4,13,12,6,6,12,11,12,56,12,15,11,6,1,7,11,41,11,12,15,36,
  2,1,56,11,12,36,12,15,52,2,1,56,11,26,52,12,7,34,3,1,52,11,9,34,11,17,34,11,33,34,
  2,3,13,17,8,6,17,11,17,7,11,33,7,12,15,9,6,1,7,11,17,9,12,15,10,6,1,7,11,17,
  10,12,15,20,2,1,56,12,15,36,2,1,56,12,7,18,3,2,20,36,11,17,18,12,7,34,6,3,12,20,
  36,11,17,34,2,3,7,39,13,19,8,6,19,11,19,7,11,33,7,12,15,9,6,1,7,7,15,11,25,15,
  12,15,11,6,1,7,11,41,11,12,15,25,9,2,23,39,7,47,9,0,11,57,31,12,15,52,2,1,56,11,
  26,52,12,7,34,3,1,52,11,17,34,11,33,34,12,3,9,4,1,34,7,15,11,19,15,11,33,15,2,3,
  11,25,19,13,12,4,11,12,56,12,15,9,6,1,7,7,15,11,25,15,12,15,11,6,1,7,11,41,11,12,
  15,20,2,1,56,11,12,20,12,15,27,9,2,23,39,12,15,36,2,1,56,11,12,36,12,15,52,2,1,56,
  11,26,52,12,7,34,3,1,52,11,17,34,11,33,34,12,3,53,10,1,27,11,57,53,12,15,41,8,1,19,
  7,31,12,3,51,10,1,31,11,57,51,2,15,13,12,3,11,12,56,12,15,9,6,1,7,7,15,11,25,15,
  12,15,11,6,1,7,11,41,11,12,15,20,2,1,56,12,15,25,9,2,23,39,7,47,9,0,11,57,31,12,
  15,36,2,1,56,12,7,18,4,3,12,20,36,12,15,52,2,1,56,11,26,52,12,7,34,3,1,52,11,17,
  34,11,33,34,12,3,9,4,1,34,7,15,12,3,17,6,2,15,18,7,39,11,25,39,12,3,33,6,2,15,
  18,7,23,11,25,23,2,15,13,20,5,11,20,56,11,20,12,12,15,17,6,1,7,7,39,11,25,39,12,15,
  36,2,1,56,11,20,36,12,15,44,2,1,56,11,26,44,12,7,34,3,1,44,11,17,34,11,33,34,12,3,
  9,4,1,34,7,15,11,25,15,2,15,13,20,3,11,20,56,12,15,17,6,1,7,7,39,11,25,39,12,15,
  19,6,1,7,12,15,36,2,1,56,12,7,10,5,3,12,20,36,12,7,34,5,3,12,20,36,12,3,9,7,
  3,10,19,34,7,15,12,15,25,9,2,15,23,7,47,9,0,11,57,31,11,57,47,12,7,18,5,3,12,20,
  36,12,3,33,6,3,10,18,34,7,23,11,25,23,2,15,13,21,8,6,21,11,33,7,12,15,36,2,1,56,
  12,7,10,6,4,7,12,20,36,12,7,18,6,4,7,12,20,36,12,7,34,3,3,12,20,36,11,17,34,11,
  33,34,12,3,9,7,4,7,10,18,34,7,15,12,15,25,9,3,15,23,39,7,47,9,0,11,57,31,12,3,
  9,4,1,34,7,15,11,21,15,11,33,15,2,3,11,25,21,13,22,8,6,22,11,33,7,12,15,36,2,1,
  56,12,7,10,6,4,7,12,20,36,12,7,18,6,4,7,12,20,36,12,7,34,3,3,12,20,36,11,17,34,
  11,33,34,12,3,9,7,4,7,10,18,34,7,15,12,15,25,9,3,15,23,39,7,47,9,0,11,57,31,12,
  3,9,4,1,34,7,15,11,22,15,11,33,15,2,3,11,25,22,13,23,8,6,23,11,33,7,12,15,36,2,
  1,56,12,7,10,6,4,7,12,20,36,12,7,34,3,3,12,20,36,11,17,34,11,33,34,12,3,9,7,3,
  7,10,34,7,15,12,15,25,9,2,15,39,7,47,9,0,11,57,31,12,3,9,4,1,34,7,15,11,23,15,
  11,33,15,2,3,13,33,7,11,33,7,12,15,36,2,1,56,12,7,10,6,4,7,12,20,36,12,7,34,3,
  3,12,20,36,11,17,34,11,33,34,12,3,9,7,3,7,10,34,7,15,12,15,25,9,2,15,39,7,47,9,
  0,11,57,31,11,57,47,12,3,9,4,1,34,7,15,11,33,15,12,3,17,6,1,15,7,39,11,25,39,2,
  15,11,25,33,13,34,7,11,34,12,11,34,20,11,34,7,12,15,36,2,1,56,11,34,36,2,7,13,9,8,
  11,9,7,11,9,33,11,9,34,12,7,10,3,2,12,20,11,9,10,11,17,10,11,33,10,12,3,49,9,1,
  39,7,55,11,57,55,2,3,7,15,13,25,10,6,25,11,41,23,11,25,15,11,25,39,12,15,28,2,1,56,
  11,26,28,12,15,35,6,1,7,11,41,35,12,15,41,9,2,15,39,7,31,11,57,31,12,15,43,9,2,15,
  39,11,57,43,12,7,34,3,1,28,11,17,34,11,33,34,12,3,9,4,1,34,7,15,11,41,15,12,15,36,
  3,1,28,12,7,10,4,2,28,36,12,7,18,4,2,28,36,12,3,17,5,2,10,18,7,39,11,41,39,2,
  15,7,47,9,0,11,57,31,11,57,47,13,17,7,6,17,11,33,1,11,17,7,13,3,5,13,9,5,13,18,
  4,11,18,12,11,18,20,13,6,4,11,6,12,12,7,10,3,2,12,20,11,9,10,11,17,10,12,7,34,3,
  2,12,20,11,9,34,11,17,34,2,3,11,3,6,11,33,6,12,7,10,4,3,6,12,20,11,17,10,11,33,
  10,12,7,34,4,3,6,12,20,11,17,34,11,33,34,12,3,35,6,1,7,11,41,35,2,3,11,9,18,11,
  17,18,11,33,18,2,3,7,15,11,17,15,12,31,35,6,1,15,11,25,35,11,41,35,12,31,37,6,1,15,
  11,25,37,11,41,37,12,31,38,6,1,15,11,25,38,11,41,38,12,15,39,6,1,15,12,15,49,7,1,39,
  7,55,11,57,55,2,15,11,33,3,12,15,36,3,2,12,56,12,7,18,4,3,12,20,36,11,17,18,11,33,
  18,12,7,34,4,3,12,20,36,11,17,34,11,33,34,2,3,7,39,11,25,39,12,15,49,8,2,23,39,7,
  55,11,57,55,2,15,11,17,26,11,33,26,12,3,9,4,1,26,7,15,11,25,15,11,41,15,12,3,13,4,
  1,26,12,3,20,5,2,13,56,12,3,36,5,2,13,56,12,7,34,6,3,15,20,36,12,3,17,7,2,15,
  34,7,39,12,3,49,9,1,39,7,55,11,57,55,2,3,5,19,23,5,17,19,7,39,11,25,23,11,41,23,
  11,25,39,11,41,39,12,111,11,7,2,23,39,11,25,11,12,111,13,7,2,23,39,11,25,13,12,111,14,7,
  2,23,39,11,25,14,12,15,41,8,3,11,13,14,7,25,7,31,7,47,11,57,31,11,57,47,2,15,7,33,
  7,39,7,23,11,25,39,11,41,39,11,25,23,11,41,23,12,111,11,7,2,23,39,11,25,11,12,111,13,7,
  2,23,39,11,25,13,12,111,14,7,2,23,39,11,25,14,12,15,41,8,3,11,13,14,7,25,7,31,7,47,
  11,57,31,11,57,47,2,15,7,47,9,0,11,57,31,11,57,47,12,31,51,10,2,31,47,11,57,51,12,31,
  53,10,2,31,47,11,57,53,12,31,54,10,2,31,47,11,57,54,2,15,7,47,9,0,11,57,31,11,57,47,
  12,111,52,8,3,31,47,56,12,7,50,9,3,31,47,52,12,3,49,10,3,31,47,50,7,55,11,63,55,12,
  31,49,8,2,31,47,7,55,11,57,55,2,15,11,58,60,12,7,10,6,2,7,60,12,7,18,6,2,7,60,
  12,7,34,6,2,7,60,12,3,9,7,4,7,10,18,34,7,15,12,3,17,7,4,7,10,18,34,7,39,12,
  3,33,7,4,7,10,18,34,7,23,12,7,26,9,4,15,23,39,60,12,7,42,9,4,15,23,39,60,12,7,
  50,9,4,15,23,39,60,12,3,25,10,6,15,23,26,39,42,50,7,47,9,0,11,57,25,11,63,31,11,63,
  47,12,3,41,10,6,15,23,26,39,42,50,11,57,41,12,3,49,10,6,15,23,26,39,42,50,7,55,11,57,
  49,11,63,55,12,7,6,3,1,60,13,3,5,11,3,6,12,7,10,4,2,6,60,12,7,18,4,2,6,60,
  12,7,34,4,2,6,60,12,3,9,6,4,7,10,18,34,7,15,12,3,17,6,4,7,10,18,34,7,39,12,
  3,33,6,4,7,10,18,34,7,23,12,7,26,8,4,15,23,39,60,12,7,42,8,4,15,23,39,60,12,7,
  50,8,4,15,23,39,60,12,3,25,9,6,15,23,26,39,42,50,7,47,9,0,11,57,31,11,57,47,12,3,
  49,9,5,23,26,39,42,50,7,55,11,57,55,2,7,13,5,5,13,10,4,11,10,60,12,7,25,9,3,15,
  23,39,7,47,9,0,11,57,31,11,57,47,12,7,50,3,1,60,11,25,50,11,41,50,12,3,49,4,1,50,
  7,55,11,57,55,2,7,11,5,10,13,14,4,11,14,60,12,7,22,3,1,60,12,7,25,9,3,15,23,39,
  7,47,9,0,11,57,31,11,57,47,12,7,38,3,1,60,12,7,26,4,2,22,38,11,25,26,12,7,42,4,
  2,22,38,11,25,42,12,3,49,5,2,26,42,7,55,11,57,55,2,7,13,17,6,6,17,11,17,14,11,33,
  14,11,17,3,12,7,18,3,1,60,11,5,18,11,17,18,11,33,18,2,3,7,33,7,39,7,23,13,9,6,
  11,9,14,11,9,3,12,7,26,8,4,14,23,39,60,12,7,42,8,4,14,23,39,60,12,3,49,9,3,15,
  26,42,7,55,11,57,55,13,9,7,13,17,5,11,17,14,12,3,33,4,1,14,7,23,11,9,23,12,7,34,
  4,2,14,60,11,9,34,2,3,7,33,7,39,7,23,11,9,39,13,18,5,11,18,60,11,18,14,12,7,25,
  7,1,23,7,47,9,0,11,57,31,2,7,11,9,18,2,3,7,15,12,7,50,8,3,15,23,39,12,3,25,
  9,5,23,26,39,42,50,7,47,9,0,11,57,31,11,57,47,2,7,7,15,12,7,26,8,4,15,23,39,60,
  12,7,42,8,4,15,23,39,60,12,7,50,8,4,15,23,39,60,12,3,25,9,6,15,23,26,39,42,50,7,
  47,9,0,11,57,31,11,57,47,12,3,49,9,3,26,42,50,7,55,11,57,55,2,7,12,7,10,5,3,5,
  6,60,12,7,18,5,3,5,6,60,12,7,34,5,3,5,6,60,12,3,9,6,4,7,10,18,34,7,15,12,
  3,17,6,4,7,10,18,34,7,39,12,3,33,6,4,7,10,18,34,7,23,12,7,26,8,4,15,23,39,60,
  12,7,42,8,4,15,23,39,60,12,7,50,8,4,15,23,39,60,12,3,25,9,6,15,23,26,39,42,50,7,
  47,9,0,11,57,31,11,57,47,12,3,49,9,5,23,26,39,42,50,7,55,11,57,55,2,7,11,25,58,11,
  41,58,12,3,9,6,2,7,58,7,15,11,57,15,12,3,17,4,1,58,7,33,7,39,7,23,12,3,25,8,
  3,15,23,39,7,47,9,0,11,57,31,11,57,47,12,3,49,4,1,58,7,55,11,57,55,2,3,7,47,9,
  0,11,57,31,11,57,47,12,111,52,7,3,31,47,56,12,7,50,8,3,31,47,52,12,3,49,9,3,31,47,
  50,7,55,11,57,55,2,112]
def ban75 : ℕ := ban74 ||| orbMask 142
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_74 : checkOne ban74 142 .swap56 3988 stream74 = true := by
  decide +kernel

def stream75 : List ℕ := [
  7,7,7,56,6,63,13,12,8,6,12,11,12,56,11,9,7,2,15,13,20,8,6,20,11,20,56,11,17,7,
  2,15,13,33,10,11,33,7,12,15,36,2,1,56,12,7,10,8,4,7,12,20,36,11,33,10,12,7,18,8,
  4,7,12,20,36,11,33,18,12,7,34,8,3,12,20,36,11,33,34,2,3,7,39,11,57,39,13,34,9,6,
  34,11,33,7,11,34,12,11,34,20,12,15,36,2,1,56,11,34,36,2,7,13,36,8,6,36,11,36,56,11,
  33,7,2,15,12,7,10,8,4,7,12,20,36,12,7,18,8,4,7,12,20,36,12,3,9,9,4,7,10,18,
  34,7,15,11,57,15,12,3,17,9,4,7,10,18,34,7,23,11,57,23,13,49,10,11,49,18,13,41,8,13,
  55,11,13,58,4,13,60,3,11,60,56,13,41,9,13,47,10,13,47,12,8,0,6,47,6,55,11,47,15,11,
  47,39,11,55,15,11,55,39,13,25,8,13,11,7,6,11,11,11,7,12,15,12,2,1,56,13,17,5,13,18,
  8,6,18,11,18,12,11,17,7,12,15,20,2,1,56,11,18,20,12,7,34,6,3,7,12,20,12,15,33,6,
  1,7,7,39,11,41,39,11,49,39,12,7,17,7,2,33,34,7,23,11,41,23,11,49,23,2,15,13,18,7,
  11,18,12,11,18,7,12,15,20,2,1,56,11,18,20,12,7,34,6,3,7,12,20,11,25,34,12,15,28,2,
  1,56,12,15,33,6,1,7,7,39,11,25,33,11,41,39,11,49,39,12,7,10,3,1,28,11,9,10,12,3,
  9,8,2,18,39,7,15,11,41,15,11,49,15,2,15,13,26,4,13,17,9,11,17,7,11,17,18,12,15,28,
  2,1,56,11,26,28,12,7,34,6,2,7,28,11,17,34,12,3,33,7,3,7,18,34,7,39,11,17,33,11,
  41,39,12,7,9,8,2,33,34,7,15,11,41,15,11,49,15,2,15,7,23,11,41,23,11,49,23,13,9,8,
  11,9,18,13,9,9,13,10,6,11,10,12,13,17,7,11,17,7,12,15,20,2,1,56,11,10,20,12,7,34,
  6,3,7,12,20,11,9,34,12,3,33,7,3,7,18,34,11,9,33,2,7,11,9,17,13,19,7,11,19,7,
  12,15,20,2,1,56,12,7,34,6,3,7,12,20,11,9,34,12,3,33,7,3,7,18,34,11,9,33,2,7,
  13,20,5,11,20,56,12,15,36,2,1,56,11,10,36,2,7,12,7,34,6,3,7,12,20,11,9,34,12,3,
  33,7,3,7,19,34,11,9,33,2,7,11,9,10,12,3,33,7,3,7,10,18,7,39,11,9,33,11,41,39,
  11,49,39,12,3,11,9,1,39,11,49,11,12,15,17,6,1,7,11,9,17,12,15,25,9,1,39,7,31,11,
  55,31,12,3,14,9,1,39,11,49,14,2,15,7,15,11,41,15,11,49,15,12,15,17,6,1,7,11,9,17,
  12,15,19,6,1,7,12,15,36,2,1,56,12,7,10,3,2,12,36,11,9,10,12,3,33,7,2,10,19,7,
  39,11,49,39,2,15,7,15,11,41,15,11,49,15,12,15,17,6,1,7,7,23,12,15,25,9,2,15,23,7,
  31,11,47,31,11,55,31,12,15,36,2,1,56,11,26,36,12,7,34,3,1,36,11,9,34,12,3,33,4,1,
  34,7,39,11,49,39,2,15,11,9,26,11,17,26,12,3,33,4,1,26,7,39,11,11,39,2,3,7,23,11,
  11,23,11,49,23,12,15,36,6,2,23,56,12,7,10,7,2,12,36,12,7,34,7,3,12,23,36,12,3,9,
  8,2,10,34,7,15,11,49,15,12,3,33,8,3,10,23,34,7,39,11,49,39,2,15,5,9,11,7,15,11,
  41,15,11,49,15,13,17,7,11,17,7,12,15,20,2,1,56,13,17,8,11,17,11,13,12,5,11,12,56,12,
  15,36,2,1,56,11,12,36,12,7,18,3,2,20,36,11,17,18,12,3,33,7,2,11,18,7,39,11,41,39,
  12,3,19,9,1,39,11,41,19,12,15,25,9,1,39,7,31,11,47,31,2,15,13,17,9,13,18,6,11,18,
  20,12,7,34,6,3,7,12,20,11,17,34,12,3,33,7,3,7,11,34,11,17,33,2,7,11,17,18,12,3,
  33,7,3,7,11,18,7,39,11,17,33,11,41,39,11,49,39,12,3,19,9,1,39,11,41,19,12,15,25,9,
  1,39,7,31,11,47,31,12,3,22,9,1,39,11,41,22,2,15,7,23,11,41,23,11,49,23,12,15,36,2,
  1,56,12,7,18,3,2,20,36,11,17,18,12,3,33,7,2,11,18,7,39,11,41,39,2,15,7,23,11,41,
  23,12,63,35,9,2,15,23,11,41,35,12,63,37,9,2,15,23,11,41,37,12,63,38,9,2,15,23,11,41,
  38,2,15,7,23,11,41,23,11,49,23,12,63,33,8,2,15,23,7,39,11,41,39,11,49,39,2,15,7,31,
  11,41,31,11,49,31,12,63,35,9,1,31,11,41,35,11,49,35,12,63,37,9,1,31,11,41,37,11,49,37,
  12,63,38,9,1,31,11,41,38,11,49,38,2,15,9,1,11,63,31,11,63,47,13,55,12,6,55,11,55,39,
  13,41,10,13,47,11,13,52,3,11,52,56,12,15,12,2,1,56,13,17,9,11,17,7,12,15,28,2,1,56,
  12,15,33,6,1,7,7,39,11,17,39,11,41,39,12,7,18,3,1,28,11,17,18,12,3,9,8,2,18,39,
  7,15,11,49,15,12,15,34,6,1,7,12,3,9,7,2,18,34,7,15,11,41,15,2,15,7,23,11,49,23,
  13,17,8,11,17,7,12,15,28,2,1,56,12,15,33,6,1,7,11,17,33,12,15,34,6,1,7,11,17,34,
  12,7,18,3,1,28,11,17,18,12,3,9,7,2,18,34,7,15,11,49,15,2,15,7,23,11,41,23,13,9,
  5,13,17,7,11,17,7,12,15,33,6,1,7,7,39,11,41,39,11,49,39,2,15,7,23,13,9,9,11,9,
  23,12,47,33,8,1,23,7,39,11,49,39,12,47,35,8,1,23,12,47,37,8,1,23,11,41,37,12,47,38,
  8,1,23,11,41,38,12,15,11,9,3,35,37,38,11,49,11,12,15,25,9,2,37,38,7,31,11,55,31,2,
  15,7,15,11,49,15,13,11,9,11,11,23,12,47,33,8,1,23,7,39,11,49,39,2,15,11,41,11,13,17,
  5,13,18,7,6,18,11,18,12,11,18,7,12,15,20,2,1,56,11,18,20,12,7,34,3,2,12,20,11,9,
  34,11,17,34,12,3,33,4,1,34,11,17,33,2,7,13,9,8,11,9,17,11,9,18,12,47,33,7,3,7,
  17,18,7,39,11,49,39,2,15,7,15,11,41,15,12,15,19,6,1,7,12,15,25,9,2,15,23,7,31,11,
  55,31,12,15,44,2,1,56,13,10,6,11,10,44,12,7,34,3,1,44,11,17,34,12,3,33,4,1,34,7,
  39,11,49,39,2,15,13,9,6,13,10,4,11,10,44,12,7,34,3,1,44,11,17,34,12,3,33,4,1,34,
  7,39,11,49,39,2,15,11,9,10,13,11,8,11,11,19,12,111,34,3,1,44,11,17,34,12,3,33,4,1,
  34,7,39,11,49,39,2,15,13,17,6,13,18,5,11,18,44,12,7,34,3,1,44,11,17,34,12,3,33,4,
  1,34,7,39,11,49,39,2,15,11,9,18,11,17,18,12,3,33,5,1,18,7,39,11,49,39,2,15,7,23,
  12,7,34,7,2,23,44,12,3,33,8,3,11,23,34,7,39,11,49,39,2,15,7,15,12,15,25,8,2,15,
  23,7,31,11,47,31,12,111,20,6,3,9,10,44,12,7,34,7,2,20,44,12,3,33,8,2,23,34,7,39,
  11,49,39,2,15,7,23,12,15,36,6,2,23,56,12,7,10,7,3,12,23,36,12,7,34,7,3,12,23,36,
  12,3,33,8,3,10,23,34,7,39,11,49,39,2,15,7,15,11,41,15,11,49,15,12,15,17,6,1,15,7,
  23,12,15,25,8,2,15,23,7,31,11,47,31,11,49,31,12,15,44,2,1,56,12,111,20,6,1,15,12,7,
  34,7,2,20,44,12,3,33,8,2,23,34,7,39,11,49,39,2,15,13,9,7,11,9,7,12,15,12,2,1,
  56,12,7,10,3,2,12,52,11,9,10,12,7,18,6,3,7,12,52,12,7,34,6,3,7,12,52,12,3,9,
  7,2,18,34,7,15,11,49,15,12,3,17,7,4,7,10,18,34,7,23,11,41,23,11,49,23,12,3,33,7,
  3,10,18,34,7,39,11,49,39,2,15,7,15,11,41,15,11,49,15,13,9,5,13,10,7,11,10,52,11,10,
  7,12,7,18,6,2,7,52,12,7,34,3,1,52,12,3,17,8,3,15,18,34,7,23,11,49,23,12,3,33,
  8,3,15,18,34,7,39,11,49,39,2,15,13,11,7,11,11,7,12,15,12,2,1,56,12,7,18,6,3,7,
  12,52,12,7,34,6,3,7,12,52,12,3,17,7,4,7,10,18,34,7,23,11,41,23,11,49,23,12,3,33,
  7,3,10,18,34,7,39,11,49,39,2,15,13,12,5,11,12,56,11,12,52,13,17,7,13,17,8,11,17,11,
  12,7,18,3,1,52,11,9,18,11,17,18,12,3,33,4,1,18,7,39,11,17,39,2,3,7,23,11,41,23,
  12,15,25,9,2,15,23,7,31,11,55,31,12,15,27,9,2,15,23,11,47,27,13,10,5,11,10,52,12,7,
  34,3,1,52,11,17,34,12,3,33,4,1,34,7,39,11,41,39,2,15,11,17,10,13,9,6,11,9,10,13,
  18,6,11,18,52,12,7,34,3,1,52,11,9,34,12,3,33,4,1,34,7,39,11,41,39,2,15,11,17,18,
  12,3,33,6,2,10,18,7,39,11,41,39,2,15,11,17,9,12,7,18,3,1,52,11,9,18,11,17,18,12,
  3,33,4,1,18,7,39,11,17,39,2,3,7,23,11,41,23,12,15,25,8,2,15,23,7,31,11,47,31,11,
  49,31,12,7,34,3,1,52,11,9,34,12,3,33,4,1,34,7,39,11,41,39,2,15,12,7,18,6,3,7,
  12,52,12,7,34,6,3,7,12,52,12,3,17,7,4,7,11,18,34,7,23,11,41,23,11,49,23,12,3,33,
  7,3,11,18,34,7,39,11,41,39,11,49,39,2,15,7,15,12,7,18,6,2,15,52,12,7,34,6,2,15,
  52,12,3,17,7,3,15,18,34,7,23,11,41,23,11,49,23,12,3,33,7,3,15,18,34,7,39,11,41,39,
  11,49,39,2,15,9,1,11,55,31,11,55,47,11,57,31,11,57,47,12,111,20,2,1,56,12,111,36,2,1,
  56,12,7,18,6,3,7,20,36,12,7,34,6,3,7,20,36,12,3,17,7,3,7,18,34,7,23,11,41,23,
  11,49,23,12,3,33,7,2,18,34,7,39,11,41,39,11,49,39,2,15,7,47,9,1,11,55,31,11,55,47,
  11,57,31,11,57,47,12,111,20,2,1,56,12,111,36,2,1,56,12,7,18,6,3,7,20,36,12,7,34,6,
  3,7,20,36,12,3,17,7,3,7,18,34,7,23,11,47,23,11,49,23,12,3,33,7,2,18,34,7,39,11,
  49,39,2,96,11,63,55,13,25,8,13,11,7,6,11,11,11,7,12,15,12,2,1,56,13,17,8,11,17,7,
  12,15,28,2,1,56,12,15,33,6,1,7,7,39,11,17,33,11,41,39,12,15,34,6,1,7,11,17,34,12,
  7,18,3,1,28,11,9,18,11,17,18,12,3,33,4,1,18,7,39,11,11,39,2,3,7,23,11,49,23,13,
  17,7,11,17,7,12,15,33,6,1,7,7,39,11,41,39,11,49,39,12,15,41,9,1,23,7,47,9,1,11,
  57,31,2,15,7,23,11,41,23,13,9,7,13,15,8,13,17,6,13,19,7,11,19,7,12,15,33,6,1,7,
  7,39,11,41,39,11,49,39,2,15,11,25,19,13,23,7,13,25,9,11,25,23,13,10,4,11,10,12,13,18,
  5,11,18,12,12,7,34,3,1,12,11,9,34,11,17,34,12,3,33,4,1,34,11,9,33,11,17,33,2,7,
  11,9,18,11,17,18,13,10,6,13,18,4,11,18,12,12,7,34,3,1,12,11,9,34,11,17,34,12,3,33,
  4,1,34,7,39,11,49,39,2,3,13,20,5,11,20,56,12,15,36,2,1,56,11,10,36,12,7,34,3,2,
  12,36,11,9,34,11,17,34,12,3,33,4,1,34,7,39,11,49,39,2,3,11,10,20,12,7,34,6,3,7,
  12,20,13,9,8,11,9,34,12,3,33,7,3,7,19,34,7,39,11,49,39,12,3,33,4,1,18,7,39,11,
  23,39,2,3,7,15,11,49,15,12,3,33,7,3,7,19,34,7,39,11,49,39,2,15,11,9,10,12,3,33,
  6,3,7,10,18,7,39,11,25,39,11,41,39,11,49,39,2,15,11,9,10,11,17,10,12,3,33,4,1,10,
  7,39,11,9,39,11,23,39,2,3,7,31,11,55,31,11,57,31,12,63,43,10,1,31,11,57,43,12,63,45,
  10,1,31,11,57,45,12,63,46,10,1,31,11,57,46,12,15,20,3,1,12,12,7,10,4,2,12,20,11,9,
  10,12,15,36,2,1,56,12,7,18,4,3,12,20,36,11,9,18,2,3,11,15,23,11,25,23,12,47,33,7,
  1,23,7,39,11,49,39,12,47,35,7,1,23,12,47,37,7,1,23,11,41,37,12,47,38,7,1,23,11,41,
  38,12,15,11,8,3,35,37,38,11,49,11,12,15,25,8,2,37,38,7,31,11,55,31,2,15,7,23,11,15,
  23,11,25,23,12,47,33,7,1,23,7,39,11,49,39,12,47,35,7,1,23,12,47,37,7,1,23,11,41,37,
  12,47,38,7,1,23,11,41,38,12,15,11,8,3,35,37,38,11,49,11,12,15,25,8,2,37,38,7,31,11,
  55,31,2,15,11,49,15,12,63,35,8,2,15,23,11,49,35,12,63,37,8,2,15,23,11,49,37,12,63,38,
  8,2,15,23,11,49,38,2,15,7,15,11,49,15,12,63,35,8,2,15,23,11,49,35,12,63,37,8,2,15,
  23,11,49,37,12,63,38,8,2,15,23,11,49,38,2,15,5,9,11,7,15,11,25,11,11,41,15,11,49,15,
  13,17,6,13,20,5,11,20,56,12,15,17,6,1,7,7,23,11,49,23,12,15,19,6,1,7,12,63,33,7,
  2,11,19,7,39,11,49,39,2,15,13,20,3,11,20,56,12,15,12,2,1,56,12,15,17,6,1,7,7,23,
  11,49,23,12,15,19,6,1,7,11,25,19,12,15,25,8,2,15,23,7,31,11,55,31,12,7,10,5,2,12,
  20,12,15,36,2,1,56,12,7,18,5,3,12,20,36,12,7,34,5,3,12,20,36,12,3,33,6,3,10,18,
  34,7,39,11,49,39,2,15,13,23,7,13,9,5,13,26,4,13,12,5,11,12,56,12,15,36,2,1,56,11,
  12,36,12,15,52,2,1,56,11,26,52,12,7,34,3,1,52,11,9,34,11,17,34,12,3,33,4,1,34,7,
  39,11,17,33,11,41,39,2,15,13,12,3,11,12,56,12,15,36,2,1,56,12,7,18,5,3,12,20,36,12,
  7,34,5,3,12,20,36,12,3,17,7,3,11,18,34,7,23,12,3,33,7,3,11,18,34,7,39,12,15,25,
  9,3,15,23,39,7,31,11,57,31,12,15,52,2,1,56,11,26,52,12,7,34,3,1,52,11,9,34,11,17,
  34,12,3,33,4,1,34,7,39,11,17,33,11,41,39,2,15,11,26,12,13,17,7,11,17,7,13,19,8,11,
  19,11,13,9,6,13,18,5,11,18,12,11,18,20,12,31,33,7,2,7,11,7,39,11,49,39,12,7,34,3,
  2,12,20,11,9,34,11,17,34,12,3,33,4,1,34,11,17,33,2,7,11,9,18,11,17,18,12,3,33,5,
  1,18,7,39,11,19,39,11,41,39,2,15,7,15,11,19,15,12,31,33,7,1,15,7,39,11,49,39,12,31,
  35,7,1,15,11,41,35,12,15,36,3,2,12,56,12,7,18,4,2,20,36,11,17,18,12,7,34,4,3,12,
  20,36,11,17,34,2,3,11,41,19,11,49,19,12,15,36,3,2,12,56,12,7,18,4,3,12,20,36,11,17,
  18,12,7,34,4,3,12,20,36,11,17,34,12,3,33,5,2,18,34,7,39,11,41,39,12,7,10,4,3,12,
  20,36,11,17,10,2,3,7,23,11,41,23,11,49,23,12,15,25,8,2,15,23,7,31,11,55,31,12,15,36,
  2,1,56,12,7,34,3,3,12,20,36,11,17,34,12,3,33,4,1,34,7,39,11,41,39,11,49,39,2,15,
  11,9,26,11,17,26,12,3,33,4,1,26,7,39,11,25,39,2,3,7,15,11,23,15,11,25,15,12,31,33,
  6,1,15,7,39,11,41,39,11,49,39,12,15,36,2,1,56,12,7,18,3,2,20,36,11,17,18,12,31,35,
  6,1,15,11,25,35,12,31,37,6,1,15,11,25,37,12,15,33,4,1,18,7,39,11,23,39,11,25,39,2,
  3,11,25,23,11,41,23,11,49,23,12,15,12,3,2,20,56,12,15,25,8,1,15,7,31,11,55,31,12,7,
  10,4,2,12,20,11,17,10,12,15,36,2,1,56,12,7,18,4,3,12,20,36,12,3,9,5,2,10,18,7,
  15,11,25,15,2,15,7,23,11,25,23,11,41,23,11,49,23,12,15,25,8,1,15,7,31,11,55,31,12,15,
  36,2,1,56,12,63,33,7,2,11,23,7,39,11,49,39,12,15,20,2,1,56,12,15,12,3,1,20,12,7,
  10,4,2,12,20,12,7,18,4,3,12,20,36,12,7,34,4,3,12,20,36,12,3,33,5,3,10,18,34,7,
  39,11,41,39,2,15,7,31,11,47,31,11,49,31,2,63,9,1,11,55,31,11,55,47,11,57,31,11,57,47,
  12,111,20,2,1,56,12,111,36,2,1,56,12,7,18,6,3,7,20,36,12,7,34,6,3,7,20,36,12,3,
  17,7,3,7,18,34,7,23,11,49,23,12,3,33,7,3,7,18,34,7,39,11,49,39,2,96,7,47,9,1,
  11,55,31,11,55,47,11,57,31,11,57,47,12,111,20,2,1,56,12,111,36,2,1,56,12,7,18,6,3,7,
  20,36,12,7,34,6,3,7,20,36,12,3,17,7,3,7,18,34,7,23,11,49,23,12,3,33,7,3,7,18,
  34,7,39,11,49,39,2,96,11,58,60,12,7,10,6,2,7,60,12,7,18,6,2,7,60,12,7,34,6,2,
  7,60,12,3,9,7,4,7,10,18,34,7,15,11,49,15,12,3,17,7,4,7,10,18,34,7,23,11,49,23,
  12,3,33,7,4,7,10,18,34,7,39,11,49,39,12,7,11,6,1,7,11,41,11,12,7,25,9,3,15,23,
  39,7,31,11,57,31,12,7,41,9,2,23,39,7,47,11,57,47,12,7,50,3,1,60,11,41,50,11,49,50,
  12,3,25,4,1,50,7,31,11,41,31,11,49,31,2,3,11,41,58,11,49,58,12,3,9,4,1,58,7,15,
  11,41,15,11,49,15,12,3,17,4,1,58,7,23,11,41,23,11,49,23,2,3,9,0,9,1,11,57,31,11,
  57,47,11,57,55,2,112,7,47,9,1,11,49,31,11,49,47,2,96,7,55,9,0,9,1,11,57,31,11,57,
  47,11,57,55,2,112]
def ban76 : ℕ := ban75 ||| orbMask 137
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem check_75 : checkOne ban75 137 .full456 4406 stream75 = true := by
  decide +kernel

private theorem cover_all : (movRank4 &&& (movFull ^^^ ban76) == 0) = true := by
  decide +kernel

private theorem norm_impossible (inst : NormInst) : False := by
  obtain ⟨hi54, hno54⟩ := runBatch_sound inst rootOrbs 0 ban54 isS3Inv_zero
    (fun _ _ _ => Nat.zero_testBit _) check_roots
  obtain ⟨hi55, hno55⟩ := step_ban inst hi54 hno54 check_54
  obtain ⟨hi56, hno56⟩ := step_ban inst hi55 hno55 check_55
  obtain ⟨hi57, hno57⟩ := step_ban inst hi56 hno56 check_56
  obtain ⟨hi58, hno58⟩ := step_ban inst hi57 hno57 check_57
  obtain ⟨hi59, hno59⟩ := step_ban inst hi58 hno58 check_58
  obtain ⟨hi60, hno60⟩ := step_ban inst hi59 hno59 check_59
  obtain ⟨hi61, hno61⟩ := step_ban inst hi60 hno60 check_60
  obtain ⟨hi62, hno62⟩ := step_ban inst hi61 hno61 check_61
  obtain ⟨hi63, hno63⟩ := step_ban inst hi62 hno62 check_62
  obtain ⟨hi64, hno64⟩ := step_ban inst hi63 hno63 check_63
  obtain ⟨hi65, hno65⟩ := step_ban inst hi64 hno64 check_64
  obtain ⟨hi66, hno66⟩ := step_ban inst hi65 hno65 check_65
  obtain ⟨hi67, hno67⟩ := step_ban inst hi66 hno66 check_66
  obtain ⟨hi68, hno68⟩ := step_ban inst hi67 hno67 check_67
  obtain ⟨hi69, hno69⟩ := step_ban inst hi68 hno68 check_68
  obtain ⟨hi70, hno70⟩ := step_ban inst hi69 hno69 check_69
  obtain ⟨hi71, hno71⟩ := step_ban inst hi70 hno70 check_70
  obtain ⟨hi72, hno72⟩ := step_ban inst hi71 hno71 check_71
  obtain ⟨hi73, hno73⟩ := step_ban inst hi72 hno72 check_72
  obtain ⟨hi74, hno74⟩ := step_ban inst hi73 hno73 check_73
  obtain ⟨hi75, hno75⟩ := step_ban inst hi74 hno74 check_74
  obtain ⟨hi76, hno76⟩ := step_ban inst hi75 hno75 check_75
  obtain ⟨m, hm, hmq⟩ := inst.hasM
  have hms := inst.movSpec m hm hmq
  have hrk := testBit_movRank4 hms hm.1
  have hnb : ban76.testBit (movCode m) = false := hno76 m hm hmq
  have h0 : movRank4 &&& (movFull ^^^ ban76) = 0 := beq_iff_eq.mp cover_all
  have hbit := congrArg (fun n => n.testBit (movCode m)) h0
  rw [Nat.testBit_and, Nat.testBit_xor, hrk, testBit_movFull (movCode_lt hms), hnb] at hbit
  simp at hbit

/-! ## Section 8: Coordinate Normalization from H2 to NormInst -/

private lemma mk_norm_equiv {q x y z : Fin 7}
    (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ e : Fin 7 ≃ Fin 7, e 0 = q ∧ e 1 = x ∧ e 2 = y ∧ e 3 = z := by
  let S : Finset (Fin 7) := {q, x, y, z}
  have hScard : S.card = 4 := by
    simp [S, hqx, hqy, hqz, hxy, hxz, hyz]
  let R : Finset (Fin 7) := Finset.univ \ S
  have hRcard : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hScard]
  let eqR : Fin 3 ≃ ↥R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])).symm
  let f : Fin 7 → Fin 7 := fun i =>
    match i.val with
    | 0 => q | 1 => x | 2 => y | 3 => z
    | 4 => (eqR 0).val | 5 => (eqR 1).val | _ => (eqR 2).val
  have hmemR (j : Fin 3) : (eqR j).val ≠ q ∧ (eqR j).val ≠ x ∧ (eqR j).val ≠ y ∧ (eqR j).val ≠ z := by
    have hm := (eqR j).property
    simp only [R, S, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hr0 := hmemR 0; have hr1 := hmemR 1; have hr2 := hmemR 2
    have h01 : (eqR 0).val ≠ (eqR 1).val := fun h => by
      have := eqR.injective (Subtype.ext h); revert this; decide
    have h02 : (eqR 0).val ≠ (eqR 2).val := fun h => by
      have := eqR.injective (Subtype.ext h); revert this; decide
    have h12 : (eqR 1).val ≠ (eqR 2).val := fun h => by
      have := eqR.injective (Subtype.ext h); revert this; decide
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    all_goals first | exact absurd hab hqx | exact absurd hab hqy | exact absurd hab hqz |
      exact absurd hab hxy | exact absurd hab hxz | exact absurd hab hyz |
      exact absurd hab.symm hqx | exact absurd hab.symm hqy | exact absurd hab.symm hqz |
      exact absurd hab.symm hxy | exact absurd hab.symm hxz | exact absurd hab.symm hyz |
      exact absurd hab.symm hr0.1 | exact absurd hab.symm hr0.2.1 | exact absurd hab.symm hr0.2.2.1 | exact absurd hab.symm hr0.2.2.2 |
      exact absurd hab.symm hr1.1 | exact absurd hab.symm hr1.2.1 | exact absurd hab.symm hr1.2.2.1 | exact absurd hab.symm hr1.2.2.2 |
      exact absurd hab.symm hr2.1 | exact absurd hab.symm hr2.2.1 | exact absurd hab.symm hr2.2.2.1 | exact absurd hab.symm hr2.2.2.2 |
      exact absurd hab hr0.1 | exact absurd hab hr0.2.1 | exact absurd hab hr0.2.2.1 | exact absurd hab hr0.2.2.2 |
      exact absurd hab hr1.1 | exact absurd hab hr1.2.1 | exact absurd hab hr1.2.2.1 | exact absurd hab hr1.2.2.2 |
      exact absurd hab hr2.1 | exact absurd hab hr2.2.1 | exact absurd hab hr2.2.2.1 | exact absurd hab hr2.2.2.2 |
      exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12 |
      exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj), rfl, rfl, rfl, rfl⟩

theorem main_solution : OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro q d ok top mono zero _pair tri growth hasM _drop cuts x y z hdx hdy hdz hmov hfix
  obtain ⟨m0, hm0_ok, hm0_nq, hm0_card⟩ := hasM
  have hdq : d {q} = 1 := by
    have hpos : 0 < d {q} := Nat.pos_of_ne_zero fun h => ((zero _).mp h) (mem_singleton_self q)
    have hstep := hm0_ok.2.2 {q}
    have hq_out : q ∉ ({q} : Finset (Fin 7)).image m0 := by
      simp [Ne.symm hm0_nq]
    rw [(zero _).mpr hq_out] at hstep
    omega
  have hqx : q ≠ x := fun h => by subst h; simp [hdq] at hdx
  have hqy : q ≠ y := fun h => by subst h; simp [hdq] at hdy
  have hqz : q ≠ z := fun h => by subst h; simp [hdq] at hdz
  have hxy : x ≠ y := fun h => by subst h; omega
  have hxz : x ≠ z := fun h => by subst h; omega
  have hyz : y ≠ z := fun h => by subst h; omega
  obtain ⟨e, he0, he1, he2, he3⟩ := mk_norm_equiv hqx hqy hqz hxy hxz hyz
  have heS : e.symm q = 0 ∧ e.symm x = 1 ∧ e.symm y = 2 ∧ e.symm z = 3 :=
    ⟨e.symm_apply_eq.mpr he0.symm, e.symm_apply_eq.mpr he1.symm,
     e.symm_apply_eq.mpr he2.symm, e.symm_apply_eq.mpr he3.symm⟩
  let conj (f : Fin 7 → Fin 7) : Fin 7 → Fin 7 := fun u => e (f (e.symm u))
  have hu : (Finset.univ : Finset (Fin 7)).image e = Finset.univ := by
    ext u; simp only [mem_image, mem_univ, true_and, iff_true]; exact ⟨e.symm u, e.apply_symm_apply u⟩
  have himg (f : Fin 7 → Fin 7) (X : Finset (Fin 7)) : (X.image e).image (conj f) = (X.image f).image e := by
    ext u; simp [conj]
  have hok_iff (f : Fin 7 → Fin 7) :
      (4 ≤ (Finset.univ.image f).card ∧
       (f 0 ≠ 0 → (Finset.univ.filter fun u => f u ≠ 0).card = 4) ∧
       ∀ X : Finset (Fin 7), d (X.image e) ≤ 1 + d ((X.image f).image e)) ↔
      (4 ≤ (Finset.univ.image (conj f)).card ∧
       (conj f q ≠ q → (Finset.univ.filter fun u => conj f u ≠ q).card ∈ Finset.Icc 4 4) ∧
       ∀ Y : Finset (Fin 7), d Y ≤ 1 + d (Y.image (conj f))) := by
    have hc1 : (Finset.univ.image (conj f)).card = (Finset.univ.image f).card := by
      conv_lhs => rw [← hu]
      rw [himg, Finset.card_image_of_injective _ e.injective]
    have hc2 : (Finset.univ.filter fun u => conj f u ≠ q).card =
        (Finset.univ.filter fun u => f u ≠ 0).card := by
      refine Finset.card_bij (fun u _ => e.symm u) ?_ (fun a _ b _ h => e.symm.injective h) ?_
      · intro u hu; simp only [mem_filter, mem_univ, true_and, conj] at hu ⊢
        intro h; apply hu; rw [h, he0]
      · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
        refine ⟨e b, ?_, e.symm_apply_apply b⟩
        simp only [mem_filter, mem_univ, true_and, conj, e.symm_apply_apply]
        intro h; apply hb; exact e.injective (h.trans he0.symm)
    have hf0 : conj f q ≠ q ↔ f 0 ≠ 0 := by
      simp only [conj, heS.1, ne_eq]
      exact not_congr ⟨fun h => e.injective (h.trans he0.symm), fun h => by rw [h]; exact he0⟩
    simp only [Finset.mem_Icc]
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨hc1 ▸ a, fun h => ?_, fun Y => ?_⟩
      · have := b (hf0.mp h); rw [hc2]; omega
      · have hY : (Y.image e.symm).image e = Y := by ext u; simp
        have := c (Y.image e.symm); rw [hY, ← himg, hY] at this; exact this
    · rintro ⟨a, b, c⟩
      refine ⟨hc1.symm ▸ a, fun h => ?_, fun X => ?_⟩
      · have := b (hf0.mpr h); rw [hc2] at this; omega
      · have := c (X.image e); rw [himg] at this; exact this
  let inst : NormInst :=
    { d := fun X => d (X.image e)
      top := by rw [hu, top]
      mono := fun X Y h => mono _ _ (Finset.image_subset_image h)
      zero := fun X => by
        rw [zero]
        constructor
        · intro h h0; exact h (he0 ▸ mem_image_of_mem e h0)
        · intro h hq
          obtain ⟨u, hu, heq⟩ := mem_image.mp hq
          exact h (e.injective (heq.trans he0.symm) ▸ hu)
      tri := fun X hx => tri _ ((Finset.card_image_le).trans hx)
      growth := fun i => by
        have hc : (Finset.univ.filter fun u => d ((Finset.univ.erase u).image e) ≤ i).card =
            (Finset.univ.filter fun v => d (Finset.univ.erase v) ≤ i).card := by
          refine Finset.card_bij (fun u _ => e u) ?_ (fun a _ b _ h => e.injective h) ?_
          · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
            have he : (Finset.univ.erase u).image e = Finset.univ.erase (e u) := by
              ext v; simp only [mem_image, mem_erase, mem_univ, and_true]
              exact ⟨fun ⟨a, ha, h⟩ => fun h' => ha (e.injective (h.trans h')),
                     fun hv => ⟨e.symm v, fun h => hv (by rw [← h, e.apply_symm_apply]), e.apply_symm_apply v⟩⟩
            rwa [← he]
          · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv
            refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
            simp only [mem_filter, mem_univ, true_and]
            have he : (Finset.univ.erase (e.symm v)).image e = Finset.univ.erase v := by
              ext w; simp only [mem_image, mem_erase, mem_univ, and_true]
              exact ⟨fun ⟨a, ha, h⟩ => fun h' => ha (by rw [← h', ← h, e.symm_apply_apply]),
                     fun hw => ⟨e.symm w, fun h => hw (e.symm.injective h), e.apply_symm_apply w⟩⟩
            rwa [he]
        rw [hc]; exact growth i
      p1 := by
        have h01 : ({0, 1} : Finset (Fin 7)).image e = {q, x} := by simp [he0, he1]
        rw [h01, hdx]
      p2 := by
        have h02 : ({0, 2} : Finset (Fin 7)).image e = {q, y} := by simp [he0, he2]
        rw [h02, hdy]
      p3 := by
        have h03 : ({0, 3} : Finset (Fin 7)).image e = {q, z} := by simp [he0, he3]
        rw [h03, hdz]
      hasM := by
        let m := fun u => e.symm (m0 (e u))
        have hconj : conj m = m0 := by funext u; simp [conj, m]
        refine ⟨m, (hok_iff m).mpr (hconj.symm ▸ hm0_ok), ?_⟩
        intro h; apply hm0_nq; exact e.symm.injective (by simpa [m, he0, heS.1] using h)
      stateCut := fun S hne hnu => by
        obtain ⟨r, hr⟩ : ∃ r : Fin 7, r ∉ S := by
          by_contra! hall; apply hnu; ext u; simp [hall u]
        let C : Finset (Fin 7 × Fin 7) := S.image fun u => (e u, e u)
        have hCne : C.Nonempty := hne.image _
        have hCr : (e r, e r) ∉ C := by
          simp only [C, mem_image, Prod.mk.injEq, and_self, not_exists, not_and]
          intro u hu hur; exact hr (e.injective hur ▸ hu)
        obtain ⟨p, hp, g, hg, hgp⟩ := cuts (e r) C hCne hCr
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
        let f := fun w => e.symm (g (e w))
        have hconj : conj f = g := by funext w; simp [conj, f]
        refine ⟨u, hu, f, (hok_iff f).mpr (hconj.symm ▸ hg), ?_⟩
        intro hfu; apply hgp
        exact mem_image.mpr ⟨f u, hfu, by simp [f]⟩
      movSpec := fun f hf hfn0 => by
        have hg := (hok_iff f).mp hf
        have hgn0 : conj f q ≠ q := by
          simp only [conj, heS.1]; intro h; apply hfn0; exact e.injective (h.trans he0.symm)
        have hms := hmov (conj f) hg hgn0
        constructor
        · rcases hms.1 with h | h
          · left; simp only [conj, heS.1] at h; exact e.injective (h.trans he1.symm)
          · right; simp only [conj, heS.1] at h; exact e.injective (h.trans he2.symm)
        · intro u
          have hu := hms.2 (e u)
          simp only [conj, e.symm_apply_apply] at hu
          constructor
          · intro h
            rcases hu.mp (by rw [h]; exact he0) with a | a | a
            · exact .inl (e.injective (a.trans he1.symm))
            · exact .inr (.inl (e.injective (a.trans he2.symm)))
            · exact .inr (.inr (e.injective (a.trans he3.symm)))
          · rintro (rfl | rfl | rfl)
            · exact e.injective ((hu.mpr (.inl he1)).trans he0.symm)
            · exact e.injective ((hu.mpr (.inr (.inl he2))).trans he0.symm)
            · exact e.injective ((hu.mpr (.inr (.inr he3))).trans he0.symm)
      fixSpec := fun f hf hf0 => by
        have hg := (hok_iff f).mp hf
        have hg0 : conj f q = q := by simp [conj, heS.1, hf0, he0]
        have hfs := hfix (conj f) hg hg0
        refine ⟨hf0, ?_, ?_⟩
        · rcases hfs.1 with h | h
          · left; simp only [conj, heS.2.1] at h; exact e.injective (h.trans he1.symm)
          · right; simp only [conj, heS.2.1] at h; exact e.injective (h.trans he2.symm)
        · rcases hfs.2 with h | h | h
          · left; simp only [conj, heS.2.2.1] at h; exact e.injective (h.trans he1.symm)
          · right; left; simp only [conj, heS.2.2.1] at h; exact e.injective (h.trans he2.symm)
          · right; right; simp only [conj, heS.2.2.1] at h; exact e.injective (h.trans he3.symm) }
  exact norm_impossible inst

end SyncAvoidingH1H2

theorem OMA.solution : OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1.H2 :=
  SyncAvoidingH1H2.main_solution

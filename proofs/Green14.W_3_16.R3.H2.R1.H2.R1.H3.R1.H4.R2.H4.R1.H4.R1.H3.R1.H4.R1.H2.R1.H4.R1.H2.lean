import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- New H2 certificate for the singleton cube, using the H3 checker from
-- 6aa8b5a7e02298e3f1373af8e0e91a245579a740. The search prioritizes
-- mirrored cells and short unsatisfied progressions.
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14: W(3,16) upper bound, innermost unequal pair (112, 127).
The search uses zero-based cells and only reflects the interval [112,125].
A zero bit marks a leaf; a one and eight pivot bits precede the red and blue
subtrees, least significant bit first. The kernel checks both branches and
three automatic splits at the leaves. The red rule combines the differences
before masking; the lanes are 480 bits apart.

New trees; checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on Michael Siebert's
lane-parallel propagation for Green14.W_3_15.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def laneWidth : Nat := 480
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ laneWidth) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => rw [show 480 * 2 ^ 0 = laneWidth from rfl, tiles]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ laneWidth) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_lane {N : Nat} (hN : N ≤ 239) : low N < 2 ^ laneWidth := by
  change (1 <<< N) - 1 < 2 ^ laneWidth
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 239 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 239 < 2 ^ laneWidth := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 239) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_lane hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 239) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 239) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 239) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (_M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r d2))
                   (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d2)) d))
          (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 241)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := rawR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := rawR_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 239) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 239) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 239) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 239) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 241) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ laneWidth := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 480 * j + x - k = 480 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ laneWidth :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_lane (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 239) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 239) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 239)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 239)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 239) + tiles n (Nat.shiftLeft 1 239) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 239)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 239) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 239) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 239)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 239)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 239) := by
      have : 1 ≤ Nat.shiftLeft 1 239 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 239)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 239 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [show 480 * 2 ^ 0 = laneWidth from rfl, tiles, shl_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 239), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 239, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 239 + (tiles n 1).shiftLeft 239 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 239 + (tiles n 1).shiftLeft 239 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢
        omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 239 →
    (Bit (Nat.sub (Nat.shiftLeft h 239) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 239) 1 = low 239 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 239 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 239 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 239 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 239 ≤ tiles n 1 * 2 ^ 239 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 239) h =
        Nat.sub (Nat.shiftLeft h1 239) h1 + Nat.sub (Nat.shiftLeft h2 239) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 239 = Nat.shiftLeft h1 239 + Nat.shiftLeft h2 239 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 239), ← Nat.mul_assoc,
            ← shl_eq h1 239, ← shl_eq h2 239]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 239) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 239) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 239) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 239) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 239) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 239) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 239) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 239) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 239) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 239) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 239) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_lane hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_lane hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 239) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 239) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx256, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx256 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_lane hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 112 238 (0x220008000000000000000000000000000, 0xa88c02820a2000000000000000000000000) :=
  (br 123
(br 142
(br 98
(k 8 15 0x3ea64b1a48b9a29494e53aa308348d5e27497519bca29394e84e6d69d5792e57c9ca754617c1fed6730be4ac5ecf4e6a72564ea8ca98b0cacb5d253da2abe5e544a8cf414e73a29235353b499d9ec0428f29dabc653d5185f4189507da493d9ca74f620c5a4c9b0a725751ba49ee9a46c3ca364ec7d40a6c136631e5722649b8da0d8222c7f19483045d769626e8e791363f94948c6c5c9062928ca44cb4507d488fe2c3190fe51ce4f29d5989d095525193d9476b2324eca320c765a5193389b525199698c1947b3f922794badc4b982449474b5350ee53cbca293b3bc089dd3497accaf8c1979dc968b99da26d62975f51e324ec4ac6c8d9122269a46d826312f8d8de7a9f)
(br 92
(k 8 12 0x14f055d3e8f610a928ed749051db6a28f95711251dac51d568fa4c8c2764ecf247d1d568f8b748c255624494f225476b4a48fa4a5c2c4589035d5444093258d5d4614911cbcaa331aba8c544974c447aa32351d1d0e27749276972762c33ba3cc53ed713a4192b52495d4556579195254629c28a7c4a9194faac539561453e546521564fca4f28b2725454fd685f4ecb090b6529e9d3c94154652a39891f12f10f4753d564fd844bc0db6155ceed74915e51c8c13e714584fca67613b5593f692775d3c835216a33144b240f253a6c4d891c649b31a5226cf2835b82dd4799a148112b464d61855131a6497151a3a3c3e8da4c4f28ca25560955b88fa3cc451d124ad253ec1)
(br 152
(k 7 10 0x4b9474f84aac44aaa5264bc55c8c4794994d1d662533346ca4cec525564792b52653474d89f2d2998814a4ab9da4c26d021f556b753b045b9474995646d334ecb0d1d362544ecfe99a74a9cd426647a26a69353b3421e661f4890f29d2a2a5ca421eaeab9784e889559e41fc9f24c9d3e94b44ca6765b4711734a9944cd3b55a26a6c9)
(k 8 12 0x48cc9049a3c9d0f247a0c55a9c28ab724ce29559b349c94747842d0448d0653ce5562be5996b53add411374794b042cd9a13653caca3a468f1473eca58230466982a705f4ed82d71ae6a8a6acd9a46cd560e044b9822562365ecd599af6b0a3acd9a48d828f4a84ed26a70b191926b31614bd2b55a9ac9156544a7978a7136599b49194839957699db05134912e5a9ae2cc9da9d7a28e24d2214f5268e9344824ed269224a2a3646d2671093a4d352ab3166a6a9d9a1124aabc4aa7c4f9261ec933e91212747478b1d265220ca48afc8d067d1068955acc4993e5b94955a5227c41aad3baf88925455cac5255694cee8e9b07d226524789d8ba499f48955a9d833d))))
(br 140
(br 145
(br 160
(k 6 14 0x95264a2a72af13a46849a74acac73d4c9570af49ccc7f0e29123e8d08d38a559a24c755e929574ada8e8fcf582b31265b91f4d53d2bd9a28aaf2ad925ea84d72ba9491f2153ab9)
(br 70
(k 6 11 0x24c4ca7ea4aee5163e11e5f2c813aa4d75552fddd26b30ae408bd478de42a8c948c524c94dd56ba28939cabc2b582ab)
(k 8 15 0x52424cc55695f4fd9b4518a668c556845adcab24f46314de42d74af8d715acdb695f56d233d0aba4d5a575922bcad2cc49aeb336688318c6f62851d14b6d767e2ae2dd5bbfd14bc98b5da395d129ba9327d0cda289daea4e925149722c4ea8c4e8af2d68a930cd50aac2ccab35e8b1b2da58e92aa84edb67f7511613a935986290e9d518b955d5caf771825a92a12f45628b535cc128ac59e8d710ac906f15f1fa2b153a0b2b3142ab17f5be8aaf6683150618a35cc524a74ada66cdc496f2ae93388d731462b36ea3353345156314bd519673f0e624c9fa677d4e8c92cd56574d72ce5349bb92917fad963132b58cd316eb5bbb95b58ede284c518a6b8de40a8cbbac6b3abd1456e8a18a59d16af3912a2d4bd51cff367b)))
(br 163
(k 7 10 0x2ac9f50c60ce46093a33539a2ccc518a32cd26236b35fd6e325562ceca0a34b966c5262c94fcd44f5a22fed135c5155d689a6ee116bd27ac13253e14c64a7cab21d1b290a327cab5c8b5ab6a12e57a2e4bd4b8274ab4a942b713eb6ae6624f447acea7a4c26c3fa74955b88f59d4f49b3566254b91d44dadc4a48f59a4cafa664ad3355cb3a495d5caad8341)
(k 8 13 0xa4a6aa0cac94866a655d4e529a08ad29cc99acfc4ea86515599988147d1b236b329627686970a198b245394b2ac9d59a62cd9a8b90c1a48c12ba60dfe97331834394898d1498d6c5868aabc7cb3898966cd306c22e6af331352759a5ed0e824e428d2e1573fd8d673516660ca4bb92e2455760859c7d43add06d6b7059ade8a236c19c961064aae7eadd1539a089f2846694956e36b313a324bda290155cfe6a52460a7cbfa82a2955586b33317d5553d13d4dadd83431496099255cfe535f)))
(br 130
(br 143
(k 7 10 0x514c124c4e94d334c9a2a661be6eaf11256982648535a27b0ae344c943a4d5f5310232542149a2b3450b251610ecd10e64a85062c29d3044188b13a8364a1d4e5bd6b294c159cbc9e94b56e821672fa48a0aa44b53d50937496a8cd354978753299a99142c9a28bcd155525a9ad8531408a4b545849350b253ab7)
(k 8 13 0xb3564ad05996e1aab75e6b34568d6c498a6b556a2b258cad9cb556e22454d2655ab5833d1922a67a9a848cf6b22549d982ad9cd543d96215158d366ea9889a29532a6b16b85093354abcac937548b124d12b366842d343a8fa6693aa164823c49a253955ab455a6eb360cc41cd37588b13124cd145890e49d4d5e20d3d133455b92d13b4b8b11a29e9ec8751906b56b85153357b345589d57b241dd3d25c936aad45ae7a64820d0b2d515a2b7508a893a44b35674916ea28adade82569374bc598b7ada849b90644a72adb08126d1acad4acab656936106c4d6497d05a2b7282123594495ac19e85159ab309368ad458d5b9e9366694762d6326da2b712350b26931b))
(k 8 12 0x9b143bb95d5356215db1a5d4d4f6a6b703ea5c50d2ead12e9b5b95d5cb542e53ed72ee5098a57c8745848d3498d4d5f418b722c4bb153e2d4cd559471ec564f6629cd672f03987326c8f55926cd598a3a6c9e95d4b6ee12eb32be83b193d12536d113648a8acd5b89f25cd109f6ba752d0b741abf5d5cd04bb98a14a8b14a4ea9a7b16b3db144594520d0ecd57935204cd53873126cda98c520c4b94a8b2cc536af39167312d2a694da28aaa75456694d6ad049c89b6acd42a6ada28b4ab69a15b4d6aca56f1f))))
(br 145
(br 83
(br 151
(br 87
(k 6 10 0x15128d3326e90a3e999942d4a341cf49ead616b3d9bcacb79554e66e959620a986d866628a2d5455cc763e28da72a7379eecc3d94941854d0645c7445907058f88b224ad4ac54a0d9a87)
(br 67
(k 8 11 0x5c93a2af51559534589d2d5071d0ad458b5275070523a8690d5194965cbbd5d0733052d153a2ea6514aad848ad548b5155b9d145a91f2bb55a2dde3a16e651525aab48982d1c1849d869098f8a2a56a220c41c345492b1d9e8951cc9e9ec288b7529098f9499ea2c5a87d5a5095ea0cca16186ccd3d28c1cc9d5e9474f49d54a0d1211d4cd3d86a8c1463a8b13a4cd3d275528356b34848459dc89244ad8690914964c142257a5c88b56c368ed9)
(br 57
(k 8 13 0x3a8774b81d66e9758b14cd12a4f4ad4baf420452c35824f4814358a304715c8449d45cab4488bea5329212e43a92156a3abd07a3a8a2cb55ac54ba2c828916690d535b223b4d29282dae3e294b52f486a3acd9e8d921b3312b6697a54e1a8ecf72e334a11879e8a4b345ea0aa199d4d3fd391f4f42f67a5560b6f9b8a89731d12d414516c30da390daa9474cd92254a2a66c98e9944158236533414a8c75928925a08982b048eb26a2324d94584dc9e22c5e412a29fa5b4566ab6eeab2c28f84bb142f4750dc2f62994898e93316fa2a6648444c76a397648c124282b1427aa2a12c5a9ce44255122cca9e8894f5824ccb4cf59b1d0d94ccca16433553aaccd12c94af667b)
(k 8 13 0xbd17a9d2e42458a5ca2c9eadc86a9a1934d5ae3e21a8eb367aab085519554153d55aa7371553a845c15922e4a2a8e13a4c8a35cd46aac58e91f04c92a5b6488d2549999e3a7b1228e8408ec7b64aac47766244c68b3281329d5191691079519171d21a4693a5a89d51916c93b8cd16e55b2512172c5081266654a90d46886a543661ac144b24a48c5a2a6631462d14b9a8c742257218b55325479ba8c5c95117a424c94891ac507b0b742af58b85328c13146298cee2f4c92920bd2a56f4786a6ecd44a0c4cca2d1ee65148ede48e906c21e460c74971828344aac6f77))))
(br 159
(br 67
(k 7 13 0x955644e8ad548ad51929366b30d2925dc869ed53998b09169d2b63e2930d58553a3c149695986ae49aaea464424d78ccd6b254cb19eaf4584b0d5d7347c5061a2d68b47119a2a1a2be0a654ac2f54786a259225499a7b1910d99a7a49946893a8a9232b52c52212a2d4c6932665794489232aac14a98abd5547546830d4255acd)
(br 85
(k 8 15 0x252c925c416a2648b522282859ddd418cd14848bba83458cc7c88859c1511a2d4488a333d669cc66a52b9aea286c605ce334566d1c5260a86d4458ca6ee3711941466a46ee4f4336ef1928e66c17665f0a4ac52d19b45a3935416a294ceca2a8295824e671920a9e91aa9c44a0c352216a289cc416a299ced5a5d5332b57a514b513248ccc711e48c84652bacd1d338690d283199aa540ce69bb886d84892b6a705648370cd4f6aa8296a7320b3b6093c5ce822556230412a829ccca1cc275030513a958cb240a2c920ac18ca4427a8258ab6ee1629e924a1122568e6cdb1899945a3a2236612cd0bbc65922058256c16766b)
(br 73
(k 8 13 0x4b5090566eb0d649dc254ba8c927b361a890c5aca6a0cdacb268a5d6ab1925a21a913045ea1ac9ac95543456c64aae8eea1d4ad28ebd11948a2d9a434cd4f56f2b2436eb77c59cc82ada8c88cb14549115edd44ac16aa1615ed4e7ad7111d386288966a448698ac92b9372f8c55045aa5462a8cb122215ab5c668a245452dab0d4c56b1456cce1acd26a31546435354a962099a92c944c359a3716a5e90d1d52a16b8cd1464c359a5fbb82b47586a546298254e8f0517b3d105a8ac415c8d2c58aa31412c48fb59adae20a8f4a4628bd5b59b4504cf174523d1aa0d548294566d267663)
(br 61
(br 81
(k 6 9 0xaf15e94973390732e6aa4f5299c89d27ab5669d49a90226a9d9d844c14a2ac309a88af5841329d8ca1b359993594b249a8b9869094150da88b5206522567ad7)
(k 8 14 0xa89b30d151869194d4a8c36b2951692a686b658a8fa67051298ca5a35e0ab112b6c8c7a7657b2666cd15e2a7552233769ec6312a9e35352c4b6e3daf3d0a99d58a07323c148c9b2cd648734ee5610d465594a9852a28fd848fa671910d4a91647d334e98c40e5e0a5555110db089d8cccd9ac90c530495564b1a8a52d7bb864c346ba048ca1a1930d8289915e8b9e9e44f6c66b90d4153d329191926bc15029519226695214cacd1f8cc16b3d6b90d13366a0b3bd38a29b2c53348120a66b245c8cd5aa35411054ae76578956bac4ae335411ae2f50da0a542e479215b2998cd5aa347e06588a32466b22228c8ca9528a5aa669d8295110db0a333366b24516a211ab194b5eee6b))
(k 7 12 0xcd19a82d850920a222c9a48cd414274b999a53358c82658b054b4cd2bddc5e8514b4bd4b886c24c94c99a8d1595e99b411299a9299ea124de0ab12329e88cd1c954f53a13ad914ac55261a5c92d09aca562c51475453a47b34a4b5f059d89eb1464b34629629e924415922958a913984924424af428b19246ee6b18a469355ea8cbe8b)))))
(br 155
(br 130
(k 8 16 0x90d5435cafacce499952cd2c244a7ac10eea8889998af8fb244a90d548835689d1dd614f4849224e8572129d1cd3b4c9629e95aa3097329795853d6ba0d8a4cc5acf44f5ae836098c48a7a66953648448c19e95cb1399614f4ad15ac9147568b19eb05ae2128d28eb19d82a67b5318a449664e52a5757a4ca3a9aaaac211fa9e2ca8931b095d2751256ddca3ced920ada899a7315b3b60aac22546112836b9479d88fb249eb5cb0a7b3b3d849994a392132ced62b7)
(k 8 16 0x12b2ba4e97a3b8a8a34a3e0e5656a8c1dc2af5d58cacad62cd4a495a2b66acd0ea498b32f47751862a355318a147a8a84c5b0d159a2c2c52e2b7a8e51d9b890d95e86cd8d9a364b1b36c3539ec4417a7b13b15b77a895b57a358a54ccd08d5bd536290c5e8b756a72b19e8629dcbda82a9cf42be522c5412ee57d4ca9ad45dea6c5ba8a2a63514eeaead9ac84649512cd8a14558eeb47668a9324d91554291a52c845b8ea16ec1153472a2d9192555b3210bd6cd6752950f65ec99dfc4a9525f17a732bd26cd19a8490aa3448848f24a93aa92bc2ee7309190e16e2b1b143254a4ab04ee11b5928c1596bd5d293d8b7aae94d652146b1446b646bd1e561a46b0d2296429518a424c549a8c5fc16d829533466d1d262aaa8c84cd559cc19329314cd256eeaf569750bd49abc57e8cb1cd67b0d))
(br 163
(br 67
(k 8 11 0xb52744c55a82a4c10d6a8321a96906b927a2c458a1526bd11211b451d5464ac89ac8b516a555314add63a514baccc9ca1a4e68b1d0ca4488b2a4b556d4e0ac92b24a9538297223444d4ca0cf57ad913a2aa2b50b412bb1d23b11868bd2a48ea2c8ea9a88d44a6cb68a4253d414a0c344e85745d1482a124f62353d991d1448ee145861b834143a97a55931575334e89da2c642a662435194a8952eb31219054353152ab41d4e61537520e1a26375a293320b31b0a26ee5148691da294486a945163a27b11c08b53c91e5254aab06323ca5a293d2a4a55aa0ec6cd)
(br 73
(k 8 14 0x2ae12162ab18b0d60c64255824759212a572671d0af5928a34a3b7566a248c9552961a5851955886a2418d17194a92d5197c568c5a48ad5251647545224ad4a8b0c757a47562444568ad4ac34b0a622b42da6689609554c5931dba886a2519ac9cc9e99a5e882aac60a3c4788f19a8d2c60a9ee3c55ddec219a3348162e2462a7b1d12a66a3377a292d4f4b194866aee6923282a341830533556a2860c1454a92cdb0c7423e3a182ab5860ab1bf86299a9e9a4175bfd553da284896a60c14cd4f5571d18ab15bcec54882ab4a515186a55821092b9e53d10d60963050b6ad5b83cc6486ab48cd64a9c14b14f460846d85593ca04a2a1a9562862c3410b554c63a952a696ac496cf57ad7)
(br 85
(k 8 12 0xb923a416a220ad920a9145b045652a55445c760ac915d88a1a999614c53da99554c5334f63a41562474a2d8682cd0d94a856a7b0d528c94f4b088b2896652b368a192952c48e8ad968b094b45a0b34a09498e9414757a5f4a0a95833d39886a54b111d295833d1bd8c8ea0a4b5294cefe06e5acc45a866d5e825746099b3199c74569312537f60cb482364a4a6305476f223ac92ea98c1443531b0931415735694158e32cda2ddc5253d2359a3346692d6096f05bb84e96ab7a8a2b583054f4a48c22f53a2927198898cac268914ec652a2555d56a7acd8e83063ab516660c15633b)
(br 91
(k 7 10 0x21a12a752268acd0f2669292543b336767f1225152a5a82fc6489bb8692c45c97c66a267618ca0941288ec18d8a6697f8e9633b3fa8c22545668656ed1d82946334506533db190d28c8ec145296ab09525ecf5ae831623353a5c8a2b3423345669615160b77172b113a11d4499420a898eb268a9493c949293c8a244a8e768b)
(k 8 13 0x56c34cd4f4668cd4f57b1d1725857b4123a82ac45163a4f52d25a8ed141e5094690958ca58a584b15cb5c4c63a2129d8c87325d5a33513772122763a47572568b94491d4249d8c85853b1da485ea752d61e7a2929d424849094ec644e92d4bab45854566a26fe18a8ca128d1722358a3157a2259a9ec745aac6573b17154c49868a50bdb0a3f3d17a954e972464c54350509251c745658a912f866d14828654f4ada990db1b6462a0a52a443167a82862a44d93c89515acd41592330913c895122554ada2b35056493ce61095e8a2af59a9ec745e8cd316c2336128d2c4314b1334aadd63a2b2c511252b368a5565b7f9da2c968a2d850947d0d66852b0488a3ac52f45e8de7a4b42f51296844c359a18319182652260a37bb8894b4295825ac1411aa5628755ecf5ae83)))))
(br 171
(br 153
(k 8 12 0x11d1972b53a224ada8c34283195861a23375275519a9350c5415830d4891919ac1d84a0dce3a66ca0b049d2c2b9d44436a24ea1d5a13aa8b14c11612ea4ea1e1a585199ab245ccbad86a2a0c74a893aad5bddcac8326ea47583190b12866b61182586a2ad558c155456cd5720956099b1d19a5ccd4ba97f5d63a26262c759b61156ad4ecec475721b254dd5518693a113215650623b5314a8c951569512a2236ea894a8c5112b751c3526d7)
(br 143
(k 7 11 0x2a2608ad66c1460aea66c74586aa265616495a22d750ad4a99a9d8c82ac9d8c95acd8ecd4ba856b366a19b838ed045e8ad564bd116a8b368a5c85659215a8ea2d9b4523a5d51d45a74b904ecd60a2b44ea259a83bba1cbaab2588cda6846b348fa2a125d4a48b9ace6a98b363b63)
(k 8 13 0x254bbaeb1917b2114d648d7aa93b9cc145de630d28215a95d14a6c16776f1825e9059c9611534510d54a65496484741845a13454352643486963a2b34ba94114a44b3506bd21ab9438d7146668cd868cd5760a9090548493bdddcb12c25c9213368a23256a748cae5473b105b0921a2ce58b5b2422b28325656ae498b061a145aaa93214449593156c359a5249cb060a173551554cdcc66992416ab612b456ab363242b095ad72b2565af2b172a28eeb095a51423a818299b6120aadaa884d645e68b2195cec5c8b0cee0aacce58a2433517533662336931d056b36623051e55c156351)))
(k 8 11 0xada4c5889aaad9a2d49e99b45b7d8c476a649953d98a9a0d0e27aac882d16a7b30c94e49c8e627bda4c8757e9c5349a98abd923518e95919aacd353d25b0918a66a7a27a9ab35221574d5ac76c64b458cd43250f05ade1c82866d568a193450b321d3b195b856cb418a64ab66b05105588a8d84a2dfd9a2b4c1bac76a633466d246159b4528b090a8aa735524316c2a4aab456695319b4958c76c62a65b6a2ad2922b68b192a20bd2a59b61a9c766777))))))
(br 81
(br 88
(br 142
(k 7 11 0x20ad135c6a9ae7b12d4edaab3314669a29a86b225aa2149162868a741f4896891ed50cd1a2d5316a23453b61a38d72dd4f4bc4ed1e7b491a29e8b51a256ccd3d4e8b50d182a6aad559c46289cb544bb14f225ac52b4bd1128b4293a3553146489346665d4628c5a4cbd392768eb9)
(k 8 14 0xb0cf44285a6b651e932d6a83e8e2b74e8a8cf5319bb5c2a33762912910508e2285aa4f66ed75b9615258b3915b9692d44a72ad2729bab29685368f378286ad1d295b8a3d2496d6ca3a729acdc9aca58a15b9acdc26f2b9aca4ea0db490ef3726e4ae533518a894883fa5b2b27612e614990f5b0d1a6849b166b3756c241496297b3d949392b5560fad74e435ea2ad094b155b350c56b8af9ccf66e15a95a5f2d5cc845756d4ec99a4692988afaba9da67490ad6ad6e724a46698a576c216ed76aa53491479d8c54889720a8756d6e9a27221d5b5b1723c8ad16ad74e8d753d5e2b46bdb4b99fccc2d4ad9fca66a2dc9ca92d715a355af4f2723886ab5e933f51e7b19))
(br 148
(br 159
(k 6 9 0x8cddc35e569bb543561a31633352569c9126cacc1ec56af46b9936d868b9043cd666b52b45de6ac98cdd462b1235dab3d)
(br 155
(k 7 11 0x21449b141a3552df2b5795f6b9ec57875314a584856b150a8d504a893a2ba4eadc5a55dbba76b384a9a213554ac152b784b5e1ad52c2bb92b35cad15a6bd455d6acd49c9ae9d9394d561272585af753c93a26b214e55f3d)
(k 8 13 0x13b0a8dbe766ba345b4bdad909bfddc2745cd46aa13b45d163256d4d0d12c35d62d5612d52baa895b5b4439af69546130d0ea21d5b2d0bd1aed58695d1aa54d550d568a4b5438a92316b64f213995051375116212c52265a2f4b386845a3468abaa4cb6ee5549595b555a3090b744a562c2b32e4e6106b76bc35196ad641bd616285e9ccbd89db692da4e345a9b286a73616aa833d1722733d112930ee4f676585096b9ed8a5fc471561dd194256f3b083488549e5094493a2dd262121e4aa20ebab72d4b93db5daa5fc4728a9ecec849922d4f6d721d1a5243b8aeaddae1dcaedfcbfb5d8b451ae13b195872e13a62b244eac2d7bfcd6ef5f)))
(br 108
(k 8 13 0x2764f66ea39bc43ab43d92a9b8854381ec8d50c355221c3b90f0d56b241f4212d5aaa0d3212241d3d3b09d2f9dcf621a90cdc6f0e2425219ba4d5a27b1115a25d1a4e48388a434512b18c46a4e124f4f20df114267f37272515351de1288a754ac50ad6289315e6e558ad6a8d51ab4d4f4f2465051615260a2d1396297735633354e89bd85491af3d0c54f66f110974a8d751d3da4c667eb513b3793d24cb310d484839e88359839a2290cf4ad2cc8e6f9b88c9cd0d29e8c9d4832cc90897a6e7326b3b84a7ead4b90ebd2728c86aa145e93b114868a0f7512aa50d153105f3c92e5589735cf64bc7b43a161a15ad54bc9f9aaadc6420d7a56c866ab9)
(br 98
(br 73
(br 155
(k 7 12 0x15117a66cfcaf08db090a48a742bd1a234914e89d6ad5425d1b4d057a44de35cafb0cf49c8aecf539b08ad37a6b051614e99a5788d15cd5ba829592346ab4515aabcd42bd5b39ad8ad14a4ecad348a52f51b4512ad5a3c24568adab8a8a7ad73d9096a8852eaa4c251b0d19a9a8a8d74cd4f444a7a730a56b95f0d3d95b2bc399ad1b21)
(k 8 12 0x11d4b484a955713f57b5ca8884a351da388d1ee7e970d28e9dc0bda8c44a4c75222542b66b5b29e4167f478486926456e128893d8ea44529e6721fc7725d3f068e6484d76b6a497b4796b5448a6a9989e94a7b2469e292915b67e544792bd6e2b51d4fd2e29f514fca7cceae344971ccab8a8b5522d705ecb5aa8ed3e8f0d0958e86f5288ead6ae4653d26a86a32849b4956b90515b9d9af570aa97e766bd1c4891d57e664ecd7a3c64a3cf56e0d28ead44666a969aa6d1229c85f4ed924d42bc756a7b1093ca94ee9d))
(br 55
(k 8 13 0x4c93320d4a9d26a23a9d5783ec76765456b2bcaa9552671d4edde5eb72ee3ba7e9716f56d33111464ae999068ea76ee56c1feb699a5ce656c9996f20a888578cd6c4e633334895a9d9dd5c466de155bfab72d23a66a747925a9713252905474b0a337f166954b8992b4bd23ecce61229795b525a2474add16c28cb544194a5ba745265a4e95b47519a2dfeee0914b6128d5dd1d1325b97a474a523234a3ab74895a9d9dd1ca2a6a4e4adba8556c25685ea95a345a385694a565a3454d6b64e4689512c25f6ad5446d3425ea251d9a545472653920d3b3d889392aa9cd84556a29ccf4a395141b449cab60a4f42b93ad109168d1c6887f51e56569cc1ae56568a6b44237072bacabe1a2bcaaa7268846abe569e95c9ca7a1fe56569ce4337)
(br 61
(br 158
(k 6 9 0x12f28a5269e9fb5c97a7e9706bd14e64acafa931d868796a9644185f20e5e9d89ca8a834fdae4b95125c56eba9cc166f612c2869aa25e3b35)
(k 8 15 0x6328a5a869ab491ae97db46b94fab92eb921aa687753d613460a4bcdca79ae39e5c8e896ee4b243411ac94ae8b214b4a7c750a5b4832e6c22ae79324832e4868af82cdc5f6f15e435212aabd2be6e3b8b94b9ac4b95f09d5cd5dae2575710948657379d8b335c59cdc97a79fc4148c91e76276d1225ae1ab3913b3b3b86a9219d9773565ad71728692297a78aac64b9354848918c877649216bd146b9199d882d85450c920e32b9bb909555ab351096a8d5a296182a4339ab88914ddbb444ed6e1cc68b5c3babcae3f99bdbb2490a9a5de6b71212cb95d2bc9d65cee68d54425a2b0ce66f5b085584fe5791d3545866e5f26eaf2725c9194e84eab647afced6e19241a74ee0d5aa8791732d8ed3c9fa9e5ccec50a6e239cd2f33))
(br 49
(k 8 15 0x8ccfc97c245ea572d0e23352a28a5292aa4d3e5e35e7e57497d3d4996c3425a516771d238fe3249123b3b5ba744b89d2baa52f4a22ef5d2f6b25d4225229d88a0a4bd752754d5261b3717a276322761a17a9cc465a1e496a649692d4baf495a9f2f8eae4b7886a5e5e6a93723ab9172b526ab0ce4f24450d2448c972b53367e292d515b0d12e25d7ab996847482c6676b713b5b94a774eccc9a8d28e9374689d434435a2416c33721ab921a4366e4cd475baf4f253cb087d6b89d9d97a56cdc64d24b92889d26e792b42763a8696195ae5122b4244be51d379dadc21a792e66610ab94dcd6bd4bd44236922f45ea930d0f2d50f3372c89dd1c82db5492a25653b82cdec253d3f4de6b3d)
(k 8 14 0x233354b49aa5a45a74a895d9089d42521a2a6b3712d466c2515114652d428a2a5b47848b8a8f114644ce33354b6ee692a24e545adaae2735b4cc99cdcb68849e5234713999d5d061063cd5cfe2c3390fe13b05426aa426733712d1e4ea1e50927a5ecb506294849e4ff472f884a8e346ae83096a1496c268e5f12da3ddc6e284974643e8914ea5a28eabd8673050a491691a3c2676d504e9e67620c3c9fc41ccd125bca89054ecceae2243aa450d274cd4f68f1d26e3457120aaed56de3f8416aa5b63b6f1fe7a4b54510a848a893b45424a8c16ef37a398b998298d541ddc6e20b371173d4cd5f2f)))))
(k 8 14 0x4e477b68e21e4af4ac744756e3ba7e3c95e91105bc9124dd5e9f91da8b242355e8e83cb556ed717a668c935f021054355266956a227a3261a8caf4b59f8bd2d4f235e5aa10fe20a86cfd3123b4f35d0e26eb54b8a88b59fb24eead29298a0a8e9314b4649493266305172b6a631dbb92d47441a32868b93ad544197235e5ab50ad8e9558cb546a8d7335312b56d2e63a2db081853f59c64a49421f4a18c95ad537841592a10958eae42e63ad710e64912ad42893192569728705ca1c93649ab5727650972b71aa869815563ad79a85ed1c6bc146bc7417d3b599195e9474eca3a856e3350d4166e6f25a414d16a8d14c905bc8d520d1d16ed7a4a73610d733533a493f8ccd67a9d)))))
(br 87
(br 88
(k 7 14 0x256d120a52b5cc5252a78d653eb6132d114ac53b83bb450e1948918a775b9343166a4e491828d127a9ab1643371a22358a31535959053163a4a5ae71135316425a51f4ce3ab90e24aa725c8593350e26b2b4e66eab23a20b39474da53d3d4ac5ba5f39908b716f2948a2c628953163a273374893d11b49252999c49093b4f20b3f139628c59a8d182cdc9ea664f50527b5390a55ae93)
(br 73
(br 91
(k 8 11 0x10527233505a2945d3cf4a29060836295b21949051c486a5441495868bd178ce8399dfc26b539090548495a882328386c84959983daa65e95b219487b12ab6d4d1d9eb5c3446692aad86a0a1755555a9ac86521ed4126b539e8791953d1053293d2b9ec4a93d348653d9214f6a65f0ca2f89e97cd225c90a0a6697cf68362cdc828cd26f053891d4a91d4f5052544f509a994c414ca46502836284aa750956d3719a94a0d5b1f)
(br 175
(k 8 13 0x4ee8a15b35a9c8468ab29092b510245a2584f30d4192a20c952f53b3d03ca35539e840b14a2a6b7713d3c9454f4eaa8d4e43290649d5552fb4d5452915bd394fcfd4e4221a4ea0e7a1539ec44314bda9c844f58a5a57b1d4accc3460a4e67a94882a7b711059ece4d76286690568ccd29166485022ccae4f521205aec53d86499b334a48692a585022b8956bb14669921068115c84b5d8bad46955121aad445461a2eb5190cccaa9516a4d1aca6b29bb89aca4cfcf462a7b5b155cf92a66a7a82ccea73705ac748ca428eab6ee87)
(k 7 11 0x16f54c66a421a321a896f54e7ac50d12b456cd642574baafb2154d6f9eca45564282992689661a2b3254ae1a2a2dddaf331458490f1f15a2b52a66953828669bd610de9d9e8c90c9ba92ead4d53d949451bc3342bdbcde8d2e248535aaddc2baef536290527a82a5c9a841d4e3ac3a1e3f7b)))
(br 78
(k 8 13 0x9692eb54dc5ba328eb5c514914ae1a52632515398eb1412299a8592222914b42de6b48a0464939489b58b052664cd7223b1f23b336889117a2131f6493347d22b725c5a8779583b9ad1f48cdd8b2f13799b349994910948a672f62856b152e10548b14cd0b54ad8a7719c15acd15ac50ad82c7e8a336666f9bacc48a661a262cbd053b8adcf5ae4bd2e314a0902468ee23ecd33cdc4166ed73792929f5b47c05ccd5928ed3e663363f7743a0c2563ebb91d4b899b350d9b886b244f66e99b3542ab)
(br 98
(br 61
(k 8 13 0x16a97a0c9eb5c9ea0a4163e2d67747e5eb719a9c8cda296a4e6673713d9b897cdc7735835c8479ad86ba6f219485bdbc3c92f1dcd6add644dcd62de0a2d8682361264d451f11f4848fc149a35c3bacce24f0da144ee6b23e2f9ae4346d2ce6e792b85ba1a1de232f1192b745436b210d95cdedf210ee35961b79372de668fc15029125e4ce422b620cef592672f47d6e4a55b47c9e8849e4a2b3464a7321ada3e4452199d642f43c9b5065992b40881122b310259cbcae105334de2fa0d6e414cda67213bdbe6e4f4908f35b6ba9423e359c4b912f2ef3799a3e83d981e5071f4dd6e97)
(k 7 10 0x2435b4cc4a9a55912a1354f6b35ba9cdc3353d424d24b63b1f266204b98fcbc254ee2570a52535ac96f27a77978a520a6d12b4525241502918fa2c4692f47d2e25c9ea56950ad4aede2c29ece52baca366e15b86a524a54a7725e435293badd164a4650caa52428123a2551d8f90d2668fa065eb7133acb5c4a8a212b2b1026b47e5e27a958ef5946cdd066f))
(k 7 11 0xa292a5169a9112a4dd5ac108741b34a28cd5095ac917a2b5821b59b091722e50e156972f687bb8951ec5152a8b2b44aae56f1d16e6499b192b6544bad5553338bad46de2347b548bbdd55354533526be1ec8d0f243a96b29685ba94ad2b6554a59baf67b29)))))
(br 89
(br 73
(br 167
(k 8 13 0x8f4dca2a5a2aad99d91d1e460a5666485332ef8b9b99ca8a8e6c9554767a2aa8d474d9908a3b64f21c5629726e2b46ab07554f4568bd354b2b0cccce15c8686cc86aa8eddcee414b12845560a908f21ba0d9f03738e0d2e23b0523ab119c19b994b5871594acccce06e714be0c58b12c191f5ba3e5c474f24de0a20d1d10646522282d947c8ececcf472a256aaa444a0c24b1a3cdd9a23a4767657079419212c6ae97109c496256aab371624193b8e8b19b882d54b1332794bd1d8a7f099c75454d642475624d462c858b20a90ab458666333450d9d5d47065df17559b90d2b6517071928a60e324ce1a19b45b0b5415e66314c6b349e99f571d2328eac68f5f)
(br 157
(k 8 11 0x1164889e97c8f8e8588d182dfd2e4653d33d1c2df3d1aaad3393d4bcdc8e8abc751e9b8d547490a0b37338b155c28b05aacdcef5f0f2aba6e131b095a47d1cb0a7a3655b376694923b612b49e92a5f2c22f83cdfd2e1e4b13bd5c3b8356aa773a87756cdd8a7f133bf8389e46aa84ee2435b2c4559194e9ab33ab895334a4aaab089d58c14316aaa4c742a49d4760a152d54767a5fa38c52b44258a94d54348316136918b456a90958d1e6eb7)
(k 8 14 0x1372954511b8cac33524226aadd7db219b37628954663e232cd13562c85235523e47cc55b88cb54c516f593c9194a8b14886d2943892d4663ecd0bd86a329533d1c263511356aa8a2eb1fa8a66b7ab88cb55333148fa32951568dac68e58533afc741223c9dc971b262c2448ac66e4b1094e42f67aa091b559b91d2443154568aaa3a91148cdc58519a3a3e6704ec663e1531d99adc5b9559bc84aaa3a0b5acd1c4cd9a62c763295bb88fadc26f054b8a3cb51b5bb44554d19b8c536642771395566e25c275aaa0a3ab7a3cf73e5f)))
(br 91
(br 157
(k 7 11 0x133129272a2a76b69993c28b3dad84e9de679f2aa2449ed16c627466a0a91b784a49788d8ca284ec452355242adad8ad13d58b342c52216e5616d5ac53fcdc9bade335111393dc86b623b51588d523aaaae447572b12224e466d56329d99d5c27ad53c9054a4105a2d85aa8ecf53a0b656b549ec7428acdbfa2c12a752b5aa8e9fd8a1aa5c9e52909d8294927496ae63b7f07f82cdd6347)
(br 47
(k 7 10 0x8e9e44ac249ecb42063a48b348d87b3c8c59fd3d1570ff473cc652a10648ddc25522254a6345072f1090bd419e68eabc752e194790f2830abcbd1d3ca5d32c5119a392b13382c6499a8f3d8e854cf49ea32509e5293a8795543cd8499c153d07b1fcbd3ca458a4f44663b331bc488d2c59fd9a9d)
(k 8 14 0x3355f09722d8a58d1c4b87b449631f19b570959ea0a47d9a2b51d12a829a266c7d2944895116cd62d14334f626f05bb91b8e9374a48ec7d123344719ca3a3e8b1dd3a18a9b9ec7725d62910f226f554a53a4656f2e56220a3ca5c58a0a9d20a8c9554de12958f89bac496a6e464cbaaf1daa98d23345b7c7d9a2553719a828ec4e5373cb54a6d64cba8f2d19a82841b551d1aa3d8ef2e28b97af8a2b36ae13ad59bd5418947c688ca568b6f13ab9629fc4b8794145490936b350648652244224f223f194aa0cab905a3a5d8a1529525c4ba45622848ca7a9527a4a8c13560a4b452cf652891222364f58283119474f2849fd2a4d52d354a3a7b1d4bb144b89727a3292e8d972958e92948ac6c637)))
(br 85
(br 75
(k 6 9 0x4142563b5122d2917a3c88e9e65e829334aa741b51f0e73356922354712729aae4958eac4569fc3ca0a266bd4a8d5416724dc45a555a09599af522d9)
(br 155
(k 7 13 0x155bb85eb5541a38ae5f09166866d84adbba822565ca551f97848cbc5ed04be731425498217a95a54f2409bc6a95a409111e5224163e7f0fe8f90d48460a433d94a243f8c1344669fc8fcbd0635484b3656266732665f15a7f23840b34790ac4f68a53e667b1059ea524f4951ab05a39058f93d416664f1b2a38fe4163f2f33a743f92a9aa420fead4e60ab1)
(br 171
(k 7 12 0x17d3b1196693b6aa8297b64b1039a9ecd3f94d0a12550646522cd1224aa1290cd42459a4ac35b22329137683135489068489a9c4d14c63b1f1228eccc47c8ecccc28fa6a9fe9f2f0832459a954e88cb55352925ca6a4ac756257)
(k 8 15 0x232911728b0e627b1941776830913988b41a745292f4e8505b283668890d941c7d826f1128f13b8c89d09d5452241d3ca79315263eb78e76323a4451d465233b668b1365727f0a138905294a9a49494890d4086ac65114c52b1498cd050629a8891f30c652a12271282832557a2932f4f5056090d5c8d547482d3c4f52f41895416fe13d8ca0ad927a97a0a918f9cc6c92a82a5e47e9e2f51d418812546697a911aa5eb65333997c6aa3aafced3a1aa84afea4b651f58d3b25eb93f99c2559a2a4892644250620d16956a94f9793d42682948d55043f93b37ccc6a8de5846f66cf460eaa5ce9f2f183052665ea553a1727f2542451e3fc156247))))
(br 61
(k 8 15 0xa8a758a60c15212c4a4ab618b1f41963631b22758a36441a8ab7b165e316435525e306664cc5acbd21266123514ce5e9d6294958c745866612b3b1cc8e12a79464910cd4ec7466a3e4ac916c88ca449ac758b4f19a629836c8c59d91cbe2631d11d58c7d1e2c4a8972d9306adb144aa3ad51513659a47eb24251d58d8c588d56c9555848c97d4f6ed8b3b3f8c114a27b144358b21119475aab13bd5c514914e92a485622d47929a952944168a5aa744ad3933642b19e88113a5893e52555391224eca43b8484ee91b89630cd9096b770ee751053ba46aa9cb148298a9cac6b6314b129f554e666095a2b14305062a2c530523058f8b10b99cb549583ca54ea294b114a8948b14ff37)
(br 171
(k 8 13 0x6aa1a2559a90d5419b194a84aa74bf1d23e6093a830c58e86e77121aa8c13075125e58d1e3a4655a970bd6c89a9d58a23e73668a8a8ec51aaa0b66b235423e33352a2a3c7563631b2458ad0f2276322755a9bccce6162cd2f43988127516c59d858d6c6296347b191c272d9b1951b786ab644ad3b8eac68e27755077aac65615cd8399d7c4e9371b35526e8f88e73046cdd9a1e4458f28dac93758b16c651415cea8ea7456cdc234a5a293a1d4ad9bb16767f)
(br 155
(k 8 13 0x11f20ab12748f93a3649ea754a424d92129d276294e647d1cea20444a7aa51122848984c7c4f5b244889238ce9d41882c7c5891d5acd106364868d9828dec627a89162ad1124ec344eb34e62433d27a56c1676c10d5ba8975690614a15a954bd3d4bb6486a526ca74b1a3a3e4f490ab666bd2ba66899255aa485513065e1e484a429927a954683c9336119ad14f68e304b0a7b511a2416c2183054867a759c89d13b470399d52a4e9fe5625c4692e7311aa38973fced5a254529fc234e694b0413d2b6c8893f88d4bc8e3ba7506c5)
(br 163
(k 8 15 0x95a548e8cd418a8c75192a266d152b1f13a5b58a5f14113447d128ca54e6232a4a643aa748b8e8142cd8f98a4e9253312a668cda0b6507772524767225483d989d29452b34fe0dd1f63162a299a16275828a2a669d8e8c52f89d304cd47cec6c933266d9253b3bb8bd3367619a36a751e2b28cb34465054ab6409566d149d0cda2a0ad939ddc94a725b4a2a57663fd8e3e6709d458830d91b52a57131669fc369b220d5a19a892b666334ff9f3983ca351d2c4314daa2b443163a2551a20a9d58b348eaf6765a482b644fd9b45129449628fb191c588d1628c5a288115ac10be4aaf5b23641e4ea8eb1462a8a315b271119435b227a8ca1ad9609194748ea33454358a95d987920ab123a17ca08f2956caf416d514a8e2c12aa4651d434f294b16f62533b12939c7cfe97)
(k 6 8 0x4bc515354a8ad9f8ad476f71f1823053a3c91d588c59792f15b3fd981b2a9418dc2758a60ceebe77))))))))
(br 85
(br 80
(k 8 15 0xd92773111a17daa2633d21298cbc4891999a553abd06913b2f82897b652986b246cae4958acc654d25ebbc1499a530d6484ac3572572562324654f82a1a29f058f97d9243573572fe9885865e584d125e4b8fa670526694c359223436a8a99a757a365724444a8bb97e3e99c1499a530d2c486ae4ae10d5ea529309586972d92c46f370d1588a517c499c44493a831194ea557a464aba5ea88a4cbe8f0527f0d2a24150d6c8d924c1ecce3f9ac83a7ccd2914d8c866dde6a225470cd277125f1ac8382c7d9243572871aa20c871533d20a43c7d12414244bed54e9411054e4be9db5526b7)
(br 92
(k 7 11 0x2a24ccbcc90b75244b8aadd553516a8a94aa324b50d14a870a52166f2194a244bc3191a95aa8ad556322726155b219a8bd4641133755eaa5668e8315590a5ead1519b92fa3cae1ad925a23e5b66654549a38799cb563ab1)
(br 86
(br 155
(k 7 11 0x7f23c334de478fe4717a9713d868b182d8c0bd4fe1a334bd90b6486a0a9d338d94cc82a4249183514bd3c529925e93a13d60af4d62f466a74336823365e33468c15626f1fc8e2f4609ad2e731624f458cd6421a24bac60b3b)
(k 8 15 0x829b48119a8523c649fc4f6328299c8ea0b57024e0a5a94b3168835a4d928703367b194e93d49adc266c111999b353a1a29719a875886499b4510d9791b5514766b55b2058c74d56693b82d1c41512b71829096297bf83f91a1f50e344d54bac46690a47c68c65296aa76da19a5e9bc48652b719c183338294f908d158a5e97082a7acd589b225a3669f3149a1c761927f0cd4999c4ed8268a5c68992103312459a87359c44146cb34e6324fe478d93396e3246691f64a74893650e8323e3345e99ad539a76478d92946c8c94ececce23e9d2673b5b93942505224d92c4418d61b2cd47d3a672a6378692748ead46696b1f4194723a3f358cd47a4d0e19cd1086a32d92457a5bb552e95))
(k 8 12 0x914ac74415224743ca0a25e12912f90eb723ac913790ca416b21bc921448c99f82d68e834765a35495242bd326a226f210595aa633d948a9b244a99b0911e2f4cd3892b190c92d692334e21b5332d52b1d8fa4c1c5338c88ed55411e4ae92f1928b2923a9b9194750e4bad67a1e4b516a38939123514a88726ebd84c7c326a29ca2286cce5e9d089256a2478448e24ad5c5aa3e8e23c8488d8296a712552e2d4594384ed6a25d2b1d9c9474dc43ad656b1))))
(br 91
(br 73
(br 67
(k 7 11 0x2a72912a5a99a35c436a23353b97a990d275538eccc415aeb10a9d44ba8cd0d74ad4ea30d14212b1d6ba76675717a4a8b11d9534a5064a468a84be565291614ecf4b16bd1c4191d21283415925088e8d2814a5a31f)
(br 157
(k 8 12 0xcdb08cda281e4ef056a8d5cfd6ca8ac435daa1af1920aad4eccc6b8bad5cc91a37119a356af5516220b5588a435b629359495535c90dbe7b3727a9493d4a76e4dede2557f9989cac4ad8774a8b19bab49a933828ad9ea849e4f44a895aa93da484e5abb7ad9dcb88d1252a2aaed5aacdf3f5f16118b1d828d55152a2729693b0513b1d5886a963052524f1d858c1458c249e962539b8c509d62c744249d62a54255aa8ecf4be254a2cf49ec643c9824e9394dc9d58c144a9458c84eac60a4144eac53d8eeedaf47)
(br 107
(k 8 11 0x90ce44a895566722933558d442a6ad9093558ca42a6992b6422435b1218ed552a58ccca2a92416da2daad2f49d308791aab10da5ea74f6222a95150d21a4e4798ea752b3d20a2b6422550515b21a8856a229515b2199856c86524d468890d46b7055884aaa47920b6124335242b19ecdc4e6daa293709d12b455666f831056a9054753ab1a88a8ab559054a244eab61a43498aab758ea548eac66757094aa5aa6288eaa4ad315594a9394b51d828489e496982232a14ee35619e89ca7b1927a4ec744aa7a9690a14498a166e4ec156347)
(k 7 13 0x355524accc4ac7cb115551d214b88dc7562c512da392a58a844768e96a5219a4df175128f2d8f8a3c6d2d2ae4344e9075b9b8d1a3e148e91d4ba2454e728f89d2568f3d2a63353d3549e99b539be2c5a9224e8b52752a2aa2447bc2cde4377629192724e4f70528e34519425059ca55425f))))
(br 69
(k 8 13 0x8fb34b92528f89e8927a66b144f547af8b12e63e23f05a284e9ab0523a82ac6ae492daab8c48a397a3858ca4669358295a9d8fa444a54755daa4a489649470cd4152d4ea531f09ee344ad172e32f538faaf5529a2568aa3dbd8a254b15c9fc2c42567b9fb78316ea9cedc4fad84153a5c8b91fcfa6a86a9dc354ee7fcfd6c8c972354b9a8ac6ae3145cac44a99a316522e54d4b5637fa3cec47c36a52c923eb94e9293356287)
(br 65
(br 68
(k 7 12 0x4cc354fe21a90d4e7a35e673711b21486c24aab052a1d4a5284f25dd9b471424a8f227a793346e2b69ecdc4252a3c99b472fe7c27a7f23aaaccca2a0a8ea12122951e4cdbbd1cbf2f28a509724f6c64252d284b92f945294a11524aae482937586125092d5c97e5e43c7c25c56906424b435e8ecfc3450cf452c84f22b50f29)
(k 8 12 0x79294a125c3c99a27a829e52e9114246d2a4bad48d9a223f5123a3ad1d2e28e79509333452a20a9e94a415427917523f358ca5647d1d9ea56c63727a2d49e9e59fad8509e49ea566620a90b45614f4b09219ecce6e2730526ea2c84accceae46484a546aa3b0512a3c899255825acf68ed70f251e36415114650213d3c832a7b478da454a0f29125f5704d4291b3c9f4194f32d4c8574142b9e446505aca5ab51a28c9473c83cd1e5e85508aaa6f094f5192325d1090eb472128cce5aa2131f51e5e4b45920495242bd8e9e52e5f1aa4652e294ee1dd2a0da792546e132791aaaba55ae0913b8cb3727a8c8cb471af572f8ad2e4848cc2e4f227a8cb54b94a8dc27a8cb54654a58a5c97e3e7f))
(br 143
(k 8 13 0x56c952c4409732f0a10e2912558a2a4914494c3b8208ef054e905528790ea48a3a712f52e16b051223fb548c93582a752a07158a5c4b92ab511291688951631d5c884a549ea0a3052a7527a40a529120ac9038a458a295124250550881109415223ab552a530ea489125891c6f6309d8e85451d2453ac52860a13ac9244414b94ec74f24251913a5ca0abac752a4b42e53b1d4f4212774e9430514a68972509e4474f21fd051731d4e881085284fe9d84a573e5f142225a287)
(br 88
(k 7 13 0x20b39242b909d21e722e63b3320a8e89520aa14e9735123a29319293510a4abad58286f3db184ecd44d47fa4d455b1292747fa4ab64acf5ae4f55b0d55093e7612a7f56cd13350f5f1ae9aa124ed3927210a7d276a257d5b9eb5e0b3710f2f)
(k 8 14 0x52486d6c5a8fa9512a86cdc82a764166e56d194ddaea12764ed92182afc752f5cccc8890533632908b096b0513acd4866a585219c91126a9cc1448b344352a5853b4e60aa12b641539cba5ea21e43363a9d2a24e9928eddc8eac24d6b6584b908982b56ab3b999332aa336924756d28aa9d267b6312a1f4435454a8ff499e9214f4acce490d16b6d7077adceebe4f4cd19b0915bab96b0520a4154222482a42d1586b657c556c6a99fc41542a68fb5b9eb5c3ba7a213053349a9af3d4e8d10914e60a849e542445214e4d14cc54daf3d5297c82a8a415422452e415219e8d14f4cd13dcfc144b89edc54b21adcee6e4dc7f2a733145648a2dbd22292b8a45424b94999dde5ec5256435121aea525d35909219e8a52248715321312112a517a9daecf6bf29))))))
(br 73
(k 8 12 0x9cd1ce22366f0548413a8d8292d90894a1a379ecf2a5121968718e92d0e353243378290927296a13492127121223a526134739d4c84a8f292724d6124d53d90cdd8ab12424f4b1a386b0d51f4d797a78436b69fcf5212f91d3555948490d5c3551d9ed1d064345488d1ee1b3d26ab10f63153d58c866ebd1371c45e8e289252829aa775894f121949313b9c482a1a5ecdd5a1c4ad0f6bd21a775286a87541a2552c1)
(k 8 12 0x2c25ca8a1aaa2a567a121a8ac51f4f4dc5883ca748ea42b14a8c51222e642b1a88b12d4a8ae5b227a94ad484a0ab19f89d242486529eac66e6b172415620fc58a1f2e0955e96a5cb646a8d1848b990ac44271ebbb3e162cbe3d7735b169e2c427652479bd6c4dcde0e24ad3c2567b37528c555d375a862a1ad91b29090f5110d6c89d4351d21ea3574dd727f03066e6b5e840ad46aa958a1fc586677755ca88ea34a83476c85a98a6ca6e6b3d89d121529124eaf48ca0a475054ead50e83))))))))
(br 151
(br 79
(br 83
(br 142
(k 7 14 0x4ec8b0b5bbadc22e1aaaa9252e56c913b4e9228913a16b29c595122d0e2745aca4f64489d21d3d69cc4a388b4d85534cc99d8832ac98d454d52418b29204b95baa2215169b0c920652445565ccec84a7a5ca922143adcc4aaf4ce5265a73b4895055a88ea7318b3b4cb044c93d608f6154bda883997788e9e76b3)
(k 8 14 0x1472dca59eaf41fd45968a54e5479eb14ae84ae2ede364629d4a1b58831829912ac54d8a51530134d0e304999e46096642491365333c8d673060a0d33528c5278c535a6c529723657a87948b334c2953622ce627a82a944dade66c196c3412a7b12a89295922cd3d6985ba55824ecb314a295314eb249e91227b0d2752ac1828a11833d27a4ecd460cb56a20c4a899a0d821953d2554a1334149e4a9d49f90751599cc4358252a6c9686cd560a2ce7b3b628950ca44a0c988833153332a564fd319e9cc1334ab04b34c67b3b13d52912875ec4452421492305170d15b356c8569a7551922eba5aa8a54d8bd1d43d86552a2ce617aa543c36522e4609675525b4914a6c8254bdcbdb5830d999554ac5683988526537552b65a26c732568386b043287f4d8652351641a94194ea5aea29dacd8b21))
(br 155
(br 163
(k 7 11 0xb6ad2ad96ddc6a98a9b15a5853d5e9812958a4f4a6b1452cb6022cc4d95ac13240fe6cde70252b160b1b18252aa25c875545665095326a614d9b6a7b7ba7860966c514a60cf49e94b96dbd3618259b14136c5b68c55e89ba598cb68b0b14b38de6eef11192304bd568bd598d95c8d90b36caf45990952b14ea048a2652252852529162a6d6e1932908929536c51129895659b65430d)
(br 183
(k 8 15 0x2dd5962cf52d14180852b142d54b019ea5a3260b1b1526a9312ba9105c966d52f6b264da4a3948a934cbd3067a20c19a8c949ac7f146178feb7129599054b54a7514aa6a858a3044d942c926259d65b30d25a58859c35b22ab2d256416aa2d3592dcfeb31225d52d519062445e21b0946caacb4fea50b7869595565ac162c8462a5a20ca15e8c91eca11724249d62a0c364f24b479276953fa6d4a3649e93db8aaac525ab9608d94166311)
(br 63
(k 7 12 0x129364d33144b55a6a9094b58a8904dca5aa64884a5a4ea0c84a5a9b62896c344b58b2112b62c26d2a50c5a7af6a5acc868d94a59269cc4315211aa96a6e765584dcee9607b86a7aa5101c9a56c5d36be5342e452b14c6325574fbdeac9684490552a6e364145450959b14136b362ab453eaa69cb64218b4f12b62a6e1b83)
(k 8 12 0x4a4d925b214342dac10a34ea949741b146ca0295862d3d7b0d5416a34b258a8def361b31129f2b55acc9e880a244bb16221b3294f61aa12764094d529054d4bd155629632d9094b0ea60abc9ed3e1a3145565b21296a7c3546167355590d285a7831924467630486d3656325596146caf33116a57a774da589de052929a9696925e969dc043675218a6cc86a24b67755bb82031bc9d3495a864153d9db06be1366305ecc4c13392eabbd8c518b5917b1132436642ac9695ee229707b25ab92a29b8895940992c110d6ca5331cb844b14a890d94b040d950c358a15562c852f3503155e314894dc6d29a692960b27066b))))
(br 163
(br 167
(k 8 13 0x834049b182c5062cb6d260ae49e98a2c460b152a316022a4b330572752024d8b15c8a2a5c48b058a8b1695698a598c530572173992ad6b2ccc1266bd901b5da5aa1724d56962a5c62ace8b512d2316ba212c53a9011454b982c54594514dc1d7656292ac882a94bdb4b144e8c545b065b0d0955e88322d6b0bd62da52e1728b19225d8a8319262a6d4a324bd988435b2b9172a890645b1582096b596b3aaa2c50ea314b9a8b6567110751425ca027922262a0a4050550905a8e04284964147531a96f625a7960462a5c5c89b628c5ae8c5c2a94418ea45b06a625cc134c3152e832ced71b)
(k 8 13 0x1bb0b944982272cc969516088eb077643686314c15344e18a3161b2b9f92b59dbc25b69448c560966304b30c5b6cfe1a21a4fd72632ae237321ab588ba68b99882f53f4c6d7511727544a1c59a0262a5a9e93f18351106c52845a8a1b98c56dc67b5acc3a9439f2a250a1c2ceda2c25bdcc629676baa8bd41663772021d5516c8a9d552b4f58a9b88860b14531723a942b31b23657a22c6b64a1c10f294587528567770b7324c19489494245ae42e516c16c8a120ab740460ae49562a6e1a0b131582406629b1166980f353c3ad68318218a833a95345e7ce6972aa6997262a6226d8220262a0c4b9cc60a6c5f77151398b74dace3b97))
(br 91
(k 8 12 0x2db0f4920c58a0a9594259864b15473b0d558a6c808960c9809e490859b54b98eac537970c5458b92cc45e0c962e4b39d88312e2e516415064b05eae516afcb90d4755f4ec949125285296b2935676a320cee57202649160c5599de767f0f2a5860c750628c8e91db0a0eee18a80a0d5e23a82b24a2a5ad5294b312a4a51247562c14d82bc9bcbda44b5369dd34347493d8a514d0618d369dddc3d90d20c7b44b244750d3892a418952c5364a49d59b04ef33)
(br 75
(br 153
(k 7 11 0x6cae46caf4446a214a88ab34f96929404b92522f52a8357b14ac92157894abe962e490e0caba7acca9cfc4852aac94a2e50d4f622c118a9494918a1b2b92c2a2b14f69dd3c2c2a7ae5aa1476109da28838689996d3d8b018884b47562c3452ab6422cc58ae488b045c84c973114d4c694b163b77)
(k 8 14 0x121404a597a90a3b51086b66428b0e64051623ab6a5506c5047483406a34b25956b321a404c588a848e935486aa62ea6116c516662cd430b355458a1f5b321a7e0c2022d58b1d9a886a6ad92841518ea54a8d2448c06eec5888c5101bbc445aef62fd784d58b01254ee1722aa9095f7762cd70610d4a58b211b215e58551bbc742463b0d62cd44d63a868c14a4c54192c5a9aa356a29483e9ec710ca44a7a94a0c4192a7504b2bc7341d458a13d9cb154311cb9ac0a1869518eae5aa6989ccb49d42484a5b692cc4b2d2a99cd8a7f))
(k 8 14 0x23b01223292d68d90651951284e64d94950e760cc9a9511c69f834ec88a529d96aa314a32a0cae11b436024a9215669a7b224d64d54f13a82a6b490b39a94b0d2532126b1d99b14c99433a9219d88ea45212b2b1a89114850d6c88694990d54a48f21aed71d948c5434ad2231d99b042750db788d1430d27666434c5909312249b4cc9996a44b163a525550836293650c342748951889629371d94b244854a4d6622ad0d9f8425626ca9489508253979fa630d21a2d48ea1a5c9166d22602274890cb0d94b242b47b12a896caf444b54d623a94a0c4043bca54a44a84868ad5e90d06d225570505ad563a3bb070109d988ef2964881225aa6b14f23ab56a852d3d7a23a86936435427729a2e5214354b4f64cceee87))))))
(br 67
(br 83
(br 105
(k 5 11 0x5cc348e9534452916483328834d85aca4bf3128a5c90d9e85c96f0d94a94234a54f61a89)
(br 108
(k 5 9 0xad28acd149585930542529212828b52f4b90bd9ea945ea2464cc6224365347)
(br 102
(k 8 11 0x89116c91539891355112516630114b0914a14b012b6670d28a28a891333dade9a27454c0455d46631d0ca4d93d26e1a2548b1448693a55a6cad989055142ae7a4d93da2c444d8ad96c354a4344753a86a6d1347262297314fca08a915f6998c04568a54c6aeae8ad9fcf61a4c480a744c4a580abc98d44a3cfe8a1692a2c998c74a287b295174955cac4e942275521530d47454d6f3d534f621aad242bd09d5690d4857ac909132add1244415a7396d149d0b648a662b67b0d21a4e98c47e562670d44911257099eaf54a83)
(k 8 13 0x16126e7e52cac2cf4552c245165651662a913229506112489534588d1c54a7e4490915e419d6ca536aa15e56c24444aaae95b2152ca4485124854b332422944e97b114856a42498aa49f94b474ce1b352662aa45a7602274b54ad2a1e45452a9d2451204a9fca3a8a729d13a4aaa42bb292729d5bad6631d131226a2263552968a224a54189b1131d0ad448b52754a839990d13a5496a19455a6cbf31116a50fe8f92a48a268f05))))
(br 77
(br 85
(k 8 14 0x15923a47496568ad4045f6aad4225aab72624c56e3f93a47c36ab5b24c562cd1013652a41488ccc25505334b5a397e7e3449552835c043f96a9d1114850d4ab66622551d13b0544b249494f80852b25b25883cb25122d45ab441632b9f91147662cd12a6696a366621e512c91456696a334c92d53a1aab9325124c5296c86e8e4846c8d9225aab90a96a9a2b50b580886cfd316c912c93585552a2d69a52b54809311576aa0a975893a5ab4425549828898eb24589b2096d92754a27490b64b198b363e0315a588b5111a4a765213b452d60213a5299a7f51425ef64b2632b8f9052022b50168ad48f91f404d924ae46c9498f89fd1e02cd368b13644ba24649ac274d62744eb363f2b06d4e90a6c89d3659b474a88c14ac91a2b54e91283)
(k 8 13 0x1114744343f9318ea75724756b2912984a42172974c63ab1064aae5ac05294e8a699b014a52158866c04c944854ee646eb228a9d44c048eac44296a6348954daa22593291aa1a2971454e94289808d5274b59486e8e1a2529d48911d94ac42163a669929d2221a29713a66a245de8aa6977536af9b8ee2c58957a6d4e662048eae44e9498284e98c4ea563a528952946d212276665aac44053a89a6b5414996c054a5151b2c49d9889d1332c93b0144b344e85aa766244b263eb70d94b8c92e5122c5014fccd8b92c43e893360fa5c8e8b513f5cc344b9131d808b12755a631724351d4e91dd39ee6623b9b1724e9ecfea3))
(br 92
(k 8 12 0x4b50d1566b16ad5202419a69d0999472d8ea42b12428692151b64149969a71d589b22b50d23ad536603690a334e964b56220e3e1ab2d0d5a5a028faa4d9b4a248f8898884e9b3111b258c866a202a7c4456c865a10b2d25a44ca451a761aa51015a87f22422d6e51a744e96a2d65258b445a962d38e8a52bb290ad51b661b3115513b352ab2d88929364365566b2524e8892b5b236557470449a301324ad518ad55cce1b3f)
(br 86
(k 8 15 0x2c452c041aa97808d546c68ca5634713a58c7c21b01529fc3452e2a466a443695264ca42463a2a4c994ccc9489180c7d12831295291225d3a13180912c9359312948914a4e839c0512cd8f86489236c7c6b45abc365164e8c933602334b1192485b24d162d14a909435339f890b649f9c468c052e1626c92e71162951b2a888fb659b01988bd1054053ac9449011126cc344e66219b31588bd325131d11225c898e88990ccc225313884a4c952a624492f0d12f1d809fc762741b5b244af49ca520e26d6aad4808594a886a767e0929d080cad3a519884152a9d44b24d61474cd1f6491f4e52998a744257a4ea2506ab1920da64c0483868b1101a7cc458a5c41992898e8892744e592588c94492f1d16321998458d196a62710c9868978ec04fea3)
(br 80
(k 8 14 0x2c44a44694b3323f056481ec89a2c0420a8941c7d33669015aabc21ad120ac92668faf4f61aa86a0299880b563e8941adc2527b12b649ab01364898693116e64c04898884c43fa948964c14529ab018f828ad986852a6244c7e0ac91114a912bd2664ce7e989313f898995b24ac86b2513a303647f80c3592512f9311aa21a3da457a64a250612a23e7b2260ac926a9fa6258912bd35aac20219a7d98a7489889052a44eadc99912af12998af61aa3)
(k 8 13 0xa53544686aa442466657a5d7a212912a54a83524212a55590d4442ab1d4aa5c4a8fe21295335134d116968b4ca52d848cd10b2d88a956e15c54a5b33254254ae47666cd578b0cf4579465855641cb45494794c756b0112e4b54a296524a481459011645aca48b578c91094b54a71096ad52e4b54b011054b54a648955ea25571f07b224999518fa5494cc4a285b54b5d94a670d1094a9290a594a453341af44a592a392e4a6624c6228fad556544cd40480a3a4a5333296a771a69511d2f4da48896c456a23a9723b4d99a0d5e26644b24910bd2624c63ab5a38a6d2e668351a745363e2dd4d8e8949ec38a2c989014151238aac9620b1d1c5012c86a95e8b34ceab1))))))
(br 85
(br 83
(br 157
(k 6 11 0xad9eaf44cd925a9513257a3242cec24da5a9ec045296b2b66c4464860ab53166a5b21129206d62d53316b3d5b93d889012626089ea5566b712a60a63116694518298ca430557aaccd931d)
(br 77
(k 7 10 0x56c344251123a88c153a16e88c756a4350552b04445056090d23e88c054a0accf54980c467e23a809ec4e8f24ca0c909f662cd0a54b51d1214768705608c126a82a759281133908529f63e27488a42b59a89d11299a461a2d44ea25318e91d1333ca9452495ad6233f28a868a2c044ea7f2b888aead63a90cc59a95)
(br 57
(k 8 14 0x22d5abd2224748b4b6d256490d249905f458ad96da54a43480c44a4932aec752198b34264f212b114753a17a86b65214589d2628b2851209552499c2935b4a56255131125299a6b2152b248e8bd19248a3bbf2f91d47d332233d66886b6495c8452a0a9145b0484a1a568ad5c830d9c82d455910d95a04b392b4593d4acf2a525647505448671645296a82e35099ec45824346111d9595b3110927f0d21286976575927a29361b498216b019f8a2cf6631120202c94603119e8671fcb79570b95c43441c267a2f9595aa56693f27f3126361484b28b5a23454fe0214b214fe52286670d11299c146088b20a4ad45131d64e2c84845b263a23a10198c7d1da3880c7d2152b3441922c1099dce424ccabcc63ac93286497940b0445a6a97066c05098f8d94ce4294a955a12240b04267059088b203512a3578eb251377)
(br 47
(k 8 13 0x24498a671d20a8e92280a5385222c3901c291d98888a52c92631d404836108fb260a86a3a8927a4baa61928ba1890dcc16ac18ecf533ab896ca53d4066e2f1592267a4151d19a4757b6123b3db489ca3b610cd8ea033d9888b122c10529838350d16c9c2d1c84a4280890a22cda48cd4c84ecc4a389d98b34c18ecac4b505889318ea12534abcc63e325090c998c7c64c070a4251d20a86a3b792622a3559fc448285aae63a8682d60264cfe23670c9889314ce3b57b088eb0480a5247e0a2463a474fec944848a031119b1d1112451d6687d6099e7a30440a6e3b063669fc4851166a3a2233d4351dc3884b350d1931daba2e578b0c950a02848b94063a40464c844c5931d0cd8092984a1a262c98ed848089160847cf69528e94a868b64e14ca12164c14948c9809230d20a27448a868b64c751377)
(k 5 7 0x488b7d29424b61329091325125d4a1ccc99a0d5b210c911369608c14c59b1d)))))
(br 75
(k 8 15 0x11d4345a9ac5296a0d6ad152a695b0516b1d8f9fc4752a2544aa457a891052d65a2d44a9bc5a84aa6cdf478eac42d484ab65a869310fe8f9bc2f59f26cdf47205118ea745c9224dd5a15b4d14d2f5224dd5a898f8bd4e48f8954a612ad16d38957a486d17b334ac753a2525463f092445dea245894d9d51209522e46f1495cda43faced619396ae66b1d5888e9475653d9cac44896656823b094aa44ad4493b3f8aadb44aa528dd053ab711a9cae451ed2bb856d9e9e4e53a46e7eb580b5453c86a44909359bab57a5449fc442b6422f623352025a4792533fb39170d5cb646ca721130d48844a1b4928e22502718e86cc346a96a51e1b490898e9227127248cdd66225724ec671bc476da2491d9d98c8b2e44a48252cdd5ac1)
(br 91
(k 8 13 0x17d2a5c95a266cd4da9426648a9499a559a2768b6aacc2d53656cc4528a1988a14c433522b38083363ea519266cc440a622863e5fc58b5355091671d9d9fc6090dbb8914d90daa8aecec9b958b31229b2e63a2e41e50645b5498a157a4250d28caa92221b0995b554a26e913255a24495324889778d84dc6c85a28244a3a6a9486a3a95282ad84b56024b44a95b1d0914a9822b5930529a244a120c7f2f88524536d58fa248086567cf6202d53f8669f4890e280a528b25899c4459e7a9493d99c76764a44163e94cc43f92b40512d5508cd32294d3531059d9c599fd338eced5a4148923e47e662031d44a545acc464922425499e8a4d14918f94d29666cd26619cfa405121b4415228e89580a269a4048952b548e88ea0a899e94729333868829b4b598b05369d)
(br 155
(br 27
(k 7 11 0x5cb54425225c8a950af4968c184a42ad15aa68b92b4445392fa6c9ca5a252c9848b9326367f172895288db36630121a4844a8ff1b5a82fc35820c1336131b4843face66c355a14b3518298c35721318db34b950b64ac8893053515b092b3018da42b1)
(br 43
(k 7 13 0x334912749512a649ec648bdb4a2486a125a52d4441ed5ebb9071b809895dc44abc5ecee522bccd8fa9458cc46c8d9ab8669bd095290919b51ac97b2248097eee4d444b6490ac69e484ab94fc1c4676b31359090126ad98882fb661ab90bd1b258c1453d454b53d66c0636192bd28e5dcaf64c1444c063e13a669ab011665cb64b49b32986864c04b4ca622a1)
(k 8 14 0x4c4b32e43366226c7336567012624d85ed1d669d08fa0c916a895415925e8c15ca24a3a3654864c7d3ba6a622744153a894c4b120a6ab05364ec41592892af313055a0ad40e0cc1d1d666f08dae5aa21ac933444ab43261286b469a414ad21ab9344cd989012b5050bf0d1838689d88b3426e369db54225aa46ae5667f1921bc83688c12e4d64c54d60c449836708964d4e3eaf12a5790a11acd35492488d626c6aae4c90b388b343259a2e4c914a98966cd4dc7cfe324bd14227a6f2052a1fd1f489725eacc88a425091147e0242521568a12b5925c97aa50a112ab30fead6697b311111be1a5990d5690d5cb05b2294b33042cd4a17a609ad1f368b3324ff7b0a5445920af6697aa59e8bd17aa54d452b263f4529a5566a8894a988a56497a2ccad60b653a67)))
(br 163
(br 51
(k 8 12 0x1fca523e8ecc45066220ad12547352b2421ad99fa62b921a828712a4469b53ac1099acca1a66c1286c94e94d3045cc45056c84b612888c18ee8dabb780ad925ca94999b2c107148933404fa47c6cb34b93facf062746ccac529662ab3f6c9455553b110cd59899acd3b1db9f1c2344da14a9a2a662cd223585eacc3055a914cc998a13283b2f5a25f0d1326523546d8ea361b4918fa6d3a584b92e622c81194ad39acc8d9058fa6db3772925c9492b59a295924244e5aa98ae4988cd52b2602136a517b311229993356b0482949625558e8a12bacd2f4c19e8bd30666b34e8c1accb912c569665c9fc66a0a29612958b320aa58d866da53188a6db34f)
(k 8 13 0x48af53125a60898c04d945ae498a6621b2b1cdb280acc17a9d13a64a269a988a9364c14c57259d3c092cd3088129a9fa35b24343250243459c051b731024350146cfd3a12254b5482a0c86ae41753ac944a6c5ea622048b598c919266cc441b0495933aa8cdb5acce61023e88ea1a3eb569241b041cc82cfd3a56b244889123b334e9b258b35366f0d50a96ac750d5c8cd19289028e0da244d3e9a1a266a748b546623642448d669cc17c6ad45a24059a5ca6c346922c4cdc48d9aa9734f599fc488a11318ea1ad14e8d18088322cc920a5ea8486a3ab9448d12cc516f71f378b912280a24324bda6a6232531509669d1665cb644254a13a45b24b1a6a6220ac950888a1aa54c57214966e24c1d54b9599fe9e57))
(k 8 11 0x2b4b909166acc6b0cd8f93326cb9888ad9088fa860a3045697a5c8ad609ac2b5833386b648089568982514c11826b2ee60c7ed62cd051370d5288095d94c348fc1447cda60c759209b4ab244aaf42f666b306d0d67d4db06229d1114b50d5c90d23f05648436524763e2b4a180b269a1498fd3c88a3e9b13b8091d4849b8fb346aae5667f04ac45229c90d4e57250868d55392570d18298a6b1d21a50b649c95d4d4d18eccd3a475624e484a72a50b98ea0a2e496c91224753a4751214a8939ddc3253a284b9448545934919a475aab3284b93fd3e3f57))))))
(br 91
(br 77
(br 83
(k 8 12 0x94aa71d484acc34484f24053aa526212b1d485129b88ea2c32a54564893c916a528245889a293754e8e1e452a2e7b318687b47ca50f3314eb349490d21b35415025a91d0591a4f2812a6c69952a08b86a548289d86d351228e22ccacd252b51018ea228fa529d98b2448aae55c3627a99c348eae48eacf29318812e48eca6762233d066c468f2d252275731d18a4a895a393d988a3a94c527aa3a62cd25695c6898a748512299a7a9544c36de4f44454741a732d1024e9731d28e4f6624cd292529ed753114a4aaf288d1f1a27a99a55130da9894cf4488653b92b0d0b996d642561a82a266ec1)
(br 143
(br 78
(k 7 11 0x272379e42e66a9526ac92524a9492cca59a929614a4a5377aa9454e69ad529a98a5acd0b99696a254c14c5922e4c917339b98cd0f24a89560895649ec3152e9898cde2e448d2480a045c9b45c86da4a624cc9180a55131d25a2558a668c59494552891609293069b0910932464a266e1228918b093252a324516aa52a269305)
(k 8 14 0x1491593ca0d291069b8cda4994a2a5a3228325460cdeaa33495a4a0496ae49b95941a92a295951d454b6526ac2442549a3881b084c992409be6e525ab050d54a6da22ccda489cb552a10a9512d9c9e5731d095488848df1d1f4409165d0b98ea552e25a999e4cd245664b4cd528b50b99996a792541765a2d63ad13242cc5690aa540b34c24ccb51ab1d085244b58ea5a5d23a951224766252b34eb0125a849010595252d809959a4b43369b016a842d1c64a362aac13266e65204213375268e516aad58290129329101669014aa049587148891808609c692d528a9692d305aab98ea2482a022032d15a5ac765252490cdc48c04c12029bb34ca1b48eb04b5101449773aa5c3ba122260218d2a916a85a63a90cb572b1))
(br 153
(br 144
(k 6 10 0x50cad324528a3419435ca932929aa495523aaaa0d4994851cb5736f1593054daa94da4d4c2871d3261a55549a98329225cc74a594a245ca92b1)
(k 8 15 0x3345a602c50adbb99a60a74344c5969694b4a39928912264a75832904a582a4adf47326ee1834732452d26d225496a14b554c96a949689566922b380880c34914b4c144833ade28a5465a4bd85498092264ddca4a7ac14ec448096166a5a2d48927ab1173968854092ac532e2761a5444493a6896d6298e87774b894b146a8da9d20289202b690dab9453ddce9a4b444a725ca526aa74cd5985cd84b0c35290b9aba52890b94e52a3259a9d2c58213a28b3b65d5780d842af0125280a26d2a6894ae6c51aaab9228960d541ab57a690d2e6abadad5b489cb549d60cf71619aaf4b4325694484ea5b015b6c25b4405134794d344a53a5565ab32da5c93a58a222dac52e652c1b78c50cd1036180a24abd344e9620f648d553d44b06a71d))
(br 163
(br 13
(k 8 12 0x1aa5ca236125a4b52ea69830d2562552ea6d1444966608652e6ea52509257592562586cdc5163aa68856090d9b911145b7c767a9d13a598a35165a12d8693a972c2b4951276f6b31452759b31888519454e945354c942a243550a9716a27495204d1324206d2d54486f59dbe3b0112d4493a2148128d8a5a84e94b62b0418b43b49472d868c50c544966d51aa62b054d848892145a9e462a8c6353a3551251dbe3b29)
(k 8 13 0x5246084737122159494de0a525376699c3a9122530d4097c354da5aa0a588899b94c629025c89d4351d46c2461a224a56282458b0d4158337096cdd8a2cac586a3a8dd9eee11d40972c50816698b0114a669829d2f98c1bd8a1bd1220c418895cb5462a9280906d12aea1b06203838d91bb3a2d2e3454d12242b043ca94488c529652891224484f31a74a68c5318d195a87012f9664b0c517602475625152d4748e91196a8ad523acd4492d19b11101276daabc354a23acd98d4c6a9821d42d44ea54cd888d154e3b7323630d64426ae3244293ad523acda2a26022b4b528a5ad641b5825154a890c9a296a9d9483a9130540484ca44c4ea44c756243))
(br 183
(k 8 14 0x1534ad1d2571b256a52562263a28b2b55444c7652214ad2d2a6cf48e95b29236568b61a122abc745d23aa36a889104909e445d444851d3c8bb29409114852d25a599831d5cb148ea228494d42511a891d21a8ed35319e889056206122461a5d06aace3aa394a748499a15b2d25a94c2496c454a18b2d42448c6c2d94648c75662ae488f63548544c74216d2315231ba68b511b204ea4491b50d3acd98c04968ad534a6a5b2984a4255c6aa62752025cb145c86096c6f6ada43acb438a02b58eac490881446aa6489512b3d07b9edcc90aae898e91d0b58ecf53a4845a46ad5e7b1d588c918a8889d86d545886513a7b44c76524b48523a88b344b5094590a5b08b275022955a98d14214bba763b5723628acd98ad60243)
(k 7 12 0x4349caab29354b111bb4aaf012aaa4921526a22567a325512733d21b294e96223619b452d54a59d7c5a70f5355e038d292aa90943571223395567a32e28aa5afc6c236c2d16beabc46037314590a5248486ca59255c285aa66d160289))))))
(br 157
(br 144
(k 5 9 0x51451573494dca994d2938329e8a4b5455c92d2e563510c12cede2cd4e2b65a5bca7a2ca533)
(br 136
(k 7 13 0x974152d2ab450892752e968d1a2ca4aa89dabcf4a28cd9693722ea64f6af010c94e58a19a62a94b4a2c6299ab38090c9b957598c5948b39e9012029ea97567f12b305319e8c994896a953180dbc416929e94929369518d51a24bd15494f56733096a628b80a524b5454a4ee415122aa80acd31b0a5619a5552b69966a50b59ba52c12eaaecc67aa7)
(k 8 15 0x1534e4316029bab42943fa84b328d8a2955b3d052c06df4505ecf54562a9c406c294ad627ad50c59497369b3844a8c98a567b256b30d5287454590c1455ca749ea552b3d84892b4a9fd6613a969e4b52622467a27656a18bc5aa567f5197c1629116a95628948f2c1344a6a62ad458c55189edb4a2d243684edb5495493219523bb28acd8d51ab6dabcad66770f65183dc053da684ea527b2e58241434602814a4792526559d9ede2e4c51612e582a6d553d13a6aa8a2c3572d367aa854b54c889760a767ab3346b7aaeb38d557c59ec3692c34daa9691669d9ea8e662565853a4ae8a1e44ea66c944d34274b5948aacf59a69cc4334f62e5572529145b045170a51480e7d33b093152c812e45174a651736915280901408c55ca8b55ab8812e45259a65b3acd4f1d)))
(br 87
(br 153
(k 7 13 0x25c890a14ec7c68a3a14252b148eb3602244a109d2458a50a94c1b397c3261a435024e8891954a16a91689014e4d1325427727a584b92235914abd13dac97a20a91255824e490c7d4b67b48488ad528cc7bbb96121a772c31fa684b6cf0d2044aae44850212b1d5cc7c8e8823cca5123344b49562a5c94842b361aa511d66d36028305f3d921a690d52894a942054b010869725f3da2506a3)
(br 143
(k 8 13 0x292890ad4493a9705aa5ce20a6c152295962a54482b90282962912022991d2449494ce29709152905a6a758a515012d4628a2d3593055084baf44ec75727b23a8292b4a905254a1a68ad27a792552e12b450ee56a57214154a2f491256a525440ab462a0aa10958eae5122049532452b3602830a5335123892a80895d25011213ba0c8e8a2c74e28088ed4d0697254415018d96d404b19486d20d0291628832250156836c745e95b2120d728b)
(k 8 14 0x13a970913890157d4b54c4edbd8a1b542224a12e4a624448b14b9102a12f8b529abbaa6829629129448b449494a6892964a84ee7b12a4c5421a2a514a2b079285129886c628c552a62333b889284a694a21b015cda225729509dc4758a809050f451284d1489294047925280a85125f3da8c404ca294a630497202891824492e58a029516294a02b92389cac452c041952252860a4432a969229602c510d3c96223686a948980a54ee8b097448405528925c8694a4dd2ec527232602a13d85092ac514a2d52b01419214f49e8cb452042958b29272b104b448949d55a25d8a24c051643)))
(br 187
(br 27
(k 8 16 0x1292c49491d245625312a2b434a24c6a720a8ea5228434522a5628a912d6898aa5112a1808629434b048a872f6f0c518b45b394118b452c25cd5ee6292c5b5c7c763244092b01050d2f2e57054cb4be25c890c54bd845494a3152e2fb3ccc224c5a2864a86531f2983250d4a9948e8ca10199c359a252c164a254e7b0aaca52e25ec220aa12428ea3646d2a9728eaaa95a23355a21aaa8a2da51b8ea5c4757221296d1e1a8d94a509e4cd1552945e8da51d1d5494ab9284f32923646d2a5295a5082a4f31d5cc7d123144752d5652ed12242a4ad4488948b345344bc75a223ad14491b4c4751318fa255a95808295226514aad0bd3c9094b5014cc98a1b4566a254e830cd1132d8094e2e6422661e48344b542a4f231462a5e5ab98e92d12d4752e52b14b112d424b3c752e98d8425b111a31d6a86362a2652a3)
(br 65
(k 8 12 0x970c6991928e95daa91b1d63e771719b91da494baa9571d4a8d140d897318c986c6c31d2ca4a376ba3a66d123a3a8a147cb5d1e0a668b3445474cd47612aea8a3e29b9b8d91fb58a525c96ae4ca244a55348e8b58d8a5b5d1d33688aca5c2ba66a3b0c04518a3a88912a4a3142c91471d948a323650a460224436922632376b122244f2518c72919a518d53352301a394747529404a3a8aa4b441e62218ab98ed86662f52d474aba64a525a8eae482a863e89)
(br 81
(k 7 11 0x59444d1ca7404488cd80b5496ae4528d5292a3d16aa989554c6c244a745268e80a664cc89202a72aa554f2b308980cc53a1e499a5d731d0c968896a3a894cd73212ba2768a4065a12d68ac34729e126149132642314245662454f6118a8912244b463b29)
(k 8 13 0x82aaa8ec7c1d4caa708683b88d1c908cd88a1a9112a48c74ca24462c04314d180923470f2b08c568ccc47c62ca68e47c62ca6aa42488a52c580e0c2458a474432763f6b4b894a024ccf2508fa9d23a9919a4776630a44eeb305cb253a514b50ce91294a16291d1022d6373780895474c91222252a245421929d19295b28ac508b52453b2909494a850f264942492d455d3a5a8cd488af07012b8a12549099c336222e4aad14abdae3b0110a2d6c244ca54e28a2850a5ab142529d628c512b21414eb550539434d16a9d82850d366ac9105a486762a445c8a6d5e8a4d44896b49b5c763e2928fa74514d1123616294512da4c359b012ce3463e0f25aa7491b0c76667b))))
(br 197
(br 37
(k 8 13 0x354c113ab107d4e9322235148b141b5454490d474ad48ca45b63ab391dabccc3c8abcce1a52c55e025ccce3a970c129442a8432a5c8684bb0486a5aa523b4d2a92d25b0dac9e429582cd62842b44b327a53454ca44b964aa4f50dac9e4cd80868c25052026294a790fea8a6625d05294a18f8b380964848a12950a46d09488a1256c5324f32918a5cb05128315a4a4c565e1a4ae3a1b4a48e277138b49dc86967889491c4ef832189d166912af83122959552af49c19dc4e9062a7450c586d5c5291291808970f30d5ce5cae10664ab462901568ad36d3480b2221ab921286ab43cb1652a51a22759b313f84169a89122c120282a94aba8a36a5c52a9238b44808b2314b194ab48eae63e8b)
(k 8 13 0x29cb7d4458486c46af3315153545b3a961fc5395521a973755e1a10129333b4d9d4b145aad5e23832526290dc181646363b57b7c048eb1462ca4fe18dabc754f6b13a1189526e2ceae232b93d998a529c99da4274a79ea670d189b3ca4ee4b81e52d88c0462cf529109528405731d4bda48686aa0a792d455e66978ed35313192d2631d25a404a0ca56984a3a7f112989694c63aa7b5a8ca6b228f880d34a4a9b91b391f1aa5361b33ab8a12ae2d6521954155c87012ae3045ec51aa98b222d39162955424aad9e527f1225c94a2e6af1fb590925225ed20f266a269b010894c8949fd4a16a755143c91d4a9fc516ceaba9b334bb143152e2254a21497264ba1fc6d4aae4c6474914044369a590b93cca4869614a4c1b3860c76af3304ba163a8094223b615cc7ea683))
(br 89
(k 7 10 0x34c84b5448b34354b94ac748e92a28d3247d474dc8eaf52e07725e1ac10655147fa3c6d22c5272446aa4b46514bc8aba7930a98d563a47d3311dc29fc509dd229d062a470a4ccc51314ec74f6334c52728e9eec223a62d1e7a18b391829118b1d3ba9c6a9475558a99945173558e8aab453d099b09726ae15312c92d17352aab4514ad1357221dc4eb354f01)
(k 8 13 0x4a491529214a51d989fc50aaa2763a9714218a9113a68ce46689162c0448a7233603695291d5253d1094152220a9d9c89d236958eb14b96090512a4ec749ca3b3d23b2909d5a89d4759b01989ec6a9722c31f4dcaa91f9c9294168e0f27709bd1e12d12373db4a9436ac2294993b8779eb058a4749928446d213c922a53044c8bd529425cc7c314a110a48a94ba15252ae4a13cca51223e84ca57b46c425a29e868d4d2e28513694c602831658083ca5b01888b6c3488dbc20e6e7f9482865311474539016a89ecde53090894458a316524a506294971a309446028ecb6d24a4a72e4949e4516024765266a7662a3)))))))
(br 61
(br 83
(br 100
(k 8 15 0x534995ac4d44ed358a9b0a33368ab494d13b4562abc9f8af27e9b988a12742bc4aa6e62a9868b0a74b59a90d5844c6e64c6c3571455e9044ea8a3995c43486cc552996c8d926a2768a5161a4d5455ecfd8a2cf4526a10d66ddd67a285ed1535b4d8426c9552882a6d3b151b3d167f4999c4498a924c68a5dc9b86945364a49854ae1aa2d358a29b492e457912293770ce3e9536d4dc36672121208d359dc3ca24459cc45946142a99992b22642af1334e946408d954a6e1b2913a4869a2745ec866a26e314b540d341fd324ccb5578b0cd5494c5369d82c7c276621e49d1dc8ba691f4a58221a336034d30494cc46693328d3a5488fa529d458e74a2a22d49d8fcc486a8a5552b9d83ba74b54dd34aa89d8fb06ae2530d306131d)
(br 102
(k 6 8 0x13d10d998a541c844f42d964d915e2966e2a4d94ea3623012c2183579b9379a9459096718a9b0a314b459eabe1b2b0c14c6224c66b1d)
(br 96
(k 6 10 0x1325cc8505044c8440c1452c355e4450d2a7054da0c554b588a5a4dd2182ce4528b58884c85d41a6c90abe1b2b13d12a4ea66222546292a9b12a174953ba5c95ad44da0d031d)
(k 8 17 0x11b0d2f442a0a264264eeb31324b8993ca96420ae45a1440b656d2924aa742d4a14ecd4b4cb4a2a132909b52895a2855d4a9d1b34d9ac7c4085d3995e2bcee0794c9024925a754dc3602275494f5452a6b4cdd2926a2768a28aa584c7ca2a52576d25169b219c957514545454366a40994a2a1a949dc86a529b26a20602404ea0653c90a81264cf690f2484b51336926a88e14ca2748d2d4ee19e7ab32c2485014353626d61c7d363a2f46b2d4851dc206c22d4124765d28cee266a59eabc2069a1e54a9b4189ea8a5154a48442c369a215452d67f6727f6b0792754b9f2421b2b4a8aa5167119e94d8ecec17511468ce1f9454854a4a5451469ea8b0d9f92943490a1b674de9aaf23a90967869111322651b0d9f87f0f29d52a6e56c5))))
(br 75
(k 8 14 0x1825ea74254b98eac490a3e1ac419379a95147d85a2c84a4c16aa5245163e833068fcdc3c9052ea0438a6e5ca36721c45ea0c99ace8fae63a1293a9c5372e44e66e9109ab14e25cc756216a830a6d153329a8362ce42c5a220c41d358a4c5731d4e8b523e48840c751f998d626e8da953547562c580abc40a3a4a5624351d365725e87f4cc2954ba79019d8e62ab5190cdc4e4839688390a3ab925a20d45909099c90980a3b2923a4d9090a596c051da7c358aa3)
(br 81
(k 8 14 0x475738311db0ccc5c9452e622584b917b2b2fcec5c93dc28b9808b99982e667b7202a8cacff4f266324a1334b580a5a4fd31b093b26ca48c92867e98abc64ad6de2d4b10c559e029896ac98e91d1a2344c98ec0490b6502266b33145998a9b18a99abe1a29490a3ab523ac9276404d62966623b4914b55bbb1652771664b54a3254b4ae224ae1a0893facc48a564acfeb4c86a21fc2451a41a942baaf95c349a895c354a9d9e8c925ac515e4ea5a9eb34a79695782068ab3abd4fc1931a5c36024e56213abd0a157c3415f2b8683face224b49d2121f8aa55539ae95c7f52b14ae95ec189ba5b265337)
(br 87
(br 155
(k 8 14 0x4f4cd90dafc04606d22c501a7cacaaa0231453c3d2c5087629448b4486a84ef5328a5a89d948812f490a73b30a2771395284f26a7948acd8a4b5355885521abb94262c6c544a16299a334be59a060383142908bd488a2cacc90c9a2a345154a64a844f4f2916293d13d2ea0a9120ab54e92b5889ead498a22b496acd0b56898a84ac6036f0b1276a60ed8a2030d5090118a2c4a128a2c6d2c5528c560cac4158a20ac51b867284d1b14764c462931868dd374bb782d54a484b515b443168a5aa84828405023744a6ca68a15294f06430914e96a508b15c8a10c921b115ea44c114586d358a6b2022f462d3592404c9b7882b25010bd2d6b39bb38c54d462c04a2a9ac916a4168a316435519251496b4d4b67082d550152921145a6c15936fc182868ac514d6489d536ab05a58c912182d56a71f)
(br 59
(br 179
(k 8 11 0xb10d1b693452982289c4325425358b010b5688b1628a293ac510186a872e106c52c5376f080ad5a24a450936246d65154b1b10552a74908e252a058b1f03d2449d629a212964a7448942b521a274a11db169223ac92d4324b540881508b148b16026b18a344c55289d2d2c5335662252911d62c35824044a5930d9f82849b86a3ac9304468c92349a326921ae02c53382161a90942515291236962a946289d66acc244a562b050733)
(k 8 13 0x25a8ead41024ec44225430d142578084ed142854b0d08180c7666cd11d4e93313b1f4a542252b523a5aa525463e44486a034d99a7536c930451692556522448146e0220490a8b512da2a903292194d1023263a3261b61526665151b13b335ae3e29a40d14b4a522068a517473b28a19281d1a768d864d2482d553b5ac876f122324911d90d46c23b4564d36026b29aa2a371fdb88e9931f11a4d23a545450db2164d24408a12349e66c04ce47c336c2a4a3e19a9d43545a7ccd06c5))
(k 7 12 0xa50b95ec7c648a6ce52b50895ca430623334885f23f492564163e174449e6668352b1441862b2464d34d62963e4ad3912b86a23450835ecf4a2ca464a8b1f368c514b1f48888acc246233f99a742e444a851d6490d08135d1459ccc53656a124499a958a20d9b01)))
(br 77
(k 7 12 0x9d1627f25267252809623145cccc5152990a221e5059c8953365610995a72c507962ca50120b1f9ba94ce43462a0486a948e8a54851db7939474314a14e96b010fccc4e982294a8d244ea528d97d3713b0162c7ceeb3)
(k 8 14 0x2228689aa763a6997c959458893d0bd174954ec74bf3b04eccc2890d3ee0c56644689511458b85564ff4f23a47676615a15ad2b28a8e9a2b0a3639ddc628a2b164228b5582a3b4f8f905099acb144a58aa523abd99850a748e98a66a544163e46e12a512aa68c544462c254b3b3f99c151a5b169e39880a977712b90ceede40420281416226156f34d4b3b05ed458a4e67b4fc1880891c1ddc808e6678f8959cc2a355405572af9b19c2458b8388cec9a96252c33e0d8b4f3fcdc1b286a02404c58edbc82a022d4918e9431f08d80961998d9609614353705f6f1024ec7c4c88d52ccd8a2b26e3044e85ec52428ea829becede5de679f2f92b2aa8e991ab8b1121aaa7295b166f831496891b26b4562c7c18b1da295586cce9e11c25291908a95ae3b6f13a3891d8096723cce7677))))))
(br 81
(br 75
(k 7 12 0x2428eac43a9222d2a8c04958e891474426da48a3a2564273a293b2864251db5d1c90a3b3314a3b839b3e0c8ea42a5a46520c6b5d5c84a461a2736d4f484a5a4b54b11091a3c34c1c866ec527aaa909489294252d8e9b22131d5150d3652a1ac5dd8a868d188d1e6ebd)
(k 8 14 0x2750699acc6299a162c53345f9fa6209d8e86d669b0c62b67e9893f67c41af456b3566730d111d4a56633bb84ad673b1661984058a8ea76765fab95c629312ce3a2064268d4316640490d554b8318b3b2b8d60a54eb144753a52b2666274b3324a483631a6c4e9033b1ac52852a759a2959333b38c523ad52a26ca04888c98ea7431676570c93161a2cd1d4ecceae770d542857b161a2f495a0282a349912b4acd49da0490dbc568e648480903119d9fc1114a4369bc1888ddcaf47598794b458a743c8b6b14b12f65a370bd31d1c84a5a419fcbb95e19a5e8ac4a52168ddc404b1688489550562abf06202d113d345223460295b167657528d91b22bc68af53b114866337))
(br 87
(br 155
(k 7 11 0x3148089db165642494c8486a504f61286cad8a316035927212ec514b01b48c527311a289ca56c5909012646294b88a0535046c858a4a5835f21e0c629014e54a4066a0cd80d14a5a7321d9c7c328cd568921bb3618a4b358648c99a862d254b7b0b3d9d2e3e8313a6084730497628275930526a22592cd192bab163e9b)
(k 8 15 0x205291031f13a2951211ba0c051acd3042b51ac514a8f90d14a48ca58a245628b23e3146898a81274369da6c23a90d0ed611dbd8cc4093a609512859262dae3e2346494a608ce668325223a90ace7618a80a52892524449580a04d3c1864d247311b242bd4a8c14c88284b66d146d48502b30cd2551227466224a4a749118b21b5a0c629929b8f829566c513b59af42958ac1998c54a460d8a29b8380c346b0c923c7c9f85265243502c560a6c14b456288180a5240559b782758a60a349923a51496810c5a2881908c540467b32b29b8f888a74c530666b308113aa5112c114a13d02cd11d948894093ac98f862b04a599a0cef673061014751a60a6e6631499b04ee314aaa3b6b8f8c548494b4c4c97a6b12a2356623b29435825eccc2458a22d4a2f6b2b5c7ece97))
(br 89
(br 157
(k 7 11 0x23a809a23149cb6521b3a5c314cd3baae9b91cd31a269a6e22cd3ab95c3666e2622966ead9096b0d131602276db570793460294b1f678edbc4453a4b9292743154db7a04829a6234b4ca4b4aae6ce0d8a97b384b622cd12b9090188b166e7f18a9c812960e86cf558ea4333)
(br 77
(k 7 13 0x2fd1c4154925537528c7d9c314d59ad5d374b8ef1f0fe040ab475c19fe6e2ce9bd1ca291d405aa15b350f260c76f71f0752fa3e60cccc7957183330fa6f834b85644c87d8a474ad60ccc545356a8611e5031f3b86c306562dace0f244706970be8e10152dbc4166e10552933a7a5965566f7471051c54b670be356ae414a389dbd8755ee96c59ba5c60eae3149db39de3e18a9719a63d1160d9cb3d1e664b)
(k 8 14 0x3350948460a3a36445b16435759c27551af92e10ece15c22d9a60d7eaf832cf330848ba494e91606acae6e43203474cc4ae8e8b238c50c54cc758b1324696c18a9923e8316e02274998e85ed8380c7e6e23a41c7ecfb33b894b143660a0f28d255376284ab64d318b210d382c7d33aa83b17a62994d117a0f23b629a39fa39d44a8da9993325299c858b1d0992aa8d1749562c052e5f13229a561aa952663e34c4c91269c7eae2f4c517b2b12a62a266e18b670c14fc894a8899b9d50111f4deaaad4b84692a7f202889012fe7c19b4511bbbb668e484415b3478f99c4a85eb642ca3ac52f8c53f8a112194b154920a8da563e97b58c2945b2ab2cfad71f13323d5c998c528b1d5bd1fd9d9ca389d8fa5666cdc9673)))
(k 5 7 0x2259b492233f19c4e8955e89d936711311cc9b8da556297)))))))))
(br 157
(br 144
(br 171
(k 8 12 0x474d754c9ecdc9aae44e5662f5aed9172ad8b91e5513f89ecdc814d9514249e935b4ab73728a8eae5461dc95a3ab907f95cdd66c528a365534de624757226c4e68b1928b2b628989828f514182a59b8a5a2cac6297aa29353051ed79ea9c5c54e6b853cc4334c12634353cf63a18a82d44608d72c6a26ccc44c54eb68afaf5af3da98c90c15898ad71923655a62cd462cf66e19b194f41feb615c64a2eea2f37147612346a2c5a2a4c3366233575544a8a045298b3da286495a9a965a2b142a260ac431562a795cf66e2c45eaba50e3a5468ac55cadca6895224c14c5929c94d11735568c92b48e931182ad828ad9aac6a20a756b05351922d5a26686495ad182cc49c88ee2d2f4f9985a92ab116660a9c2d5624c4b3294bd14ac153cae7aab)
(br 167
(k 8 14 0xd74dc5eae44d8d7272a51e55e4d49695e2bc9b3293540b5d2b3266e25c56d2e3266f350a36ba572d5cb1429247a5ea65cb646c89ab5c12a7957b14d923ea613d5eb5c9aafead15a64b642babe304bbaa256cb535bf95f2ef35b8b166e932b26c8d95e8d73643055a12e32a5a7b26d4ac50b56ca3ea6182c511e9888b52cd44498252935295632d2662946b28cac93352ac65a4b4b52c4d915b45d4e6a975c93516a52a6b3d0b92f4ad9a89aae2bd9eb642bcc1544adbf8a8dfcb6cae5a0b2e05665954b7f14b719a981295719eb166e9f1824153d6c8bbb449c94960ac44d55ad94b9054d53d0c92b66a9eb666eab)
(br 175
(k 8 13 0x524a49432d74962b0431692b31435882b5af5b526a62c44f8a55759256b166f050b92eb373358a8c83366f85136b91291729f13ea31dcb7ad8d92f2ad95bc2b166ead52866b14ad1724dd5b5b46567351196c949594c2dbca891d346928cacc6489c9eece9b8ad2f5ae2f4ad5bd6d8b452de052ab57a62dd6e2624b4c749bcaca994514b37b89698ea4c12a935ea6eabb3856a9462accc156c4ad8b49166add142c54a95cdc5e95a49aad6e624b51454d57a5ad6c62b042d3ab13e5897b939b829479328d9b6b1458b1a27d8d2a6beac726c3acebdaddd4608b15152a0b14d54549acebd28ac5add0daf3d)
(br 158
(k 7 10 0x315222f46cb153f7115154d826e535adb5c26ab154d8a2c5355e89762452a6ab52a6c4951b4af4f626b5b1b260d4d3e2dc56e6ab526a5f53558af7524d45e9bcab2dc4d56a2c5355e98ad7222a899f2a4d99aa7ee375)
(k 8 14 0xa56b97f5385295f7f68ab44d8c91935d14b5329d5b3512e5e9724f9432ff6d5682955ab99a8bd2b4264b756893304b76bc1535a8ac42e68a2e4a8832662b6af6ea56e86ad9ab645192eae87356868a563053f513362dee35bc284bb44528ca9b09726d729f13651953bfab4a8caeda6255156414aa324da25e4814ddb55d089bf8a54b4d74da7c346a2ad14ac9828bad955111a4f975b2a944f90914a51a7d5a2a38529e56b307b688d12daa564d6e8a5fd652e2498a54d965136d714b714f96535c52b2571b699b851092dd62364b128d3e54cb12126c93651a7d4a2a37f049d2efe9f59ab66ac5)))))
(br 142
(br 171
(br 85
(k 8 11 0x952e4a70914c45a94356b060a2757515ac109d8ca62b366898acc9720b6d12e25daa952e4598b55745aaf582a758d1c5a8b348897568d558931544c1182b1b682dcf73116e8c85998acc5eb054f3d0c138838dd4ad15b052a22ccad60cf6da0beb74a9313045f0c19edb4224912b8cd27b4d4c56e2b52e954e898d1c60ada4a97297588444f64eaa331232b329a20a9d54662c9105204bd8c856b36aa9eb054f33)
(br 91
(k 8 15 0x538c162d2c2aab380b34b68c13154f052ce3150166d4c119aadfca5a7b6d608b6e056b27a28f196684cb15475559858d453d40460962b6a03472ee609754f6da16762ace03332aa99a7a335823142a59a6519ad359a9ec20c5405935d29b0927a4f42b67b4d31eb4ae94b59d7fa6840abac5599e460a9b8127a4c53d5385acf6036bb78b3c04a69833da9a743157f16b4ec0429666d56ef4709d6688cb35a6a7598426f301101b3cae9b452021825adb4b4c067a166a6d9c8296150d47510b3306da5a6033db797f17cb0a72c104dc14be296c560967772569e9550c1aad2d3d6293d80da4a5a56aa9019ed368e464256ea10144d56a369169ba9774e93da8acca0862da6aa59d6d9eb04b4aab4d99b545e8a399962554b08b1988a2b16ab4713a1e46b8f35560cce96404b49836f07960cceceb9)
(br 73
(k 8 11 0x8c9536d13125d5a5ac045a92e4d868cf4951ab013bac45e96a6283fd3466993313b9450a096aad80b552ea3095325521c430666955697a1c4a69fc4b8f27718251a3c6a92a1c4956097a9d58b5c589011dd9a33480ad4809dc58a5daa1e4b11dc66a7a5fd4fa595d8a2eb5513d58a028f0baab67a809debe1ab3d27b014dacc8098a2f5462d42d582c582860b1433667312cf014f41e60281a9862d34b3a28698d3b69af3d19b010d39e8cd8095c0adb6c15612c2b5608c1a18c169d1d1ea7)
(k 8 14 0x2e47d0b526a37ac52e0b1b08811ab4baa8b169acc4b902102aeacd3a5ca8caf010b368859b458a414b917266c06c25de9f510d5d18b526ac4ace033d13d254b16b8af9fc7716a5898a4c572575188494bc4abb7d29662a04408aeb69dd676f0976a89712f515c8b916a774e86a99a9d57c6a8b1334d54e9fc2c462c053a7759ccc598c15dd0254d45648b1109aad2d6913ab48feb35342053ad72ce42696c92d688992cd8093120a4059a58d852ba89353245cdd45c8cdb0d44988c9a6a744085ec653a5c881274b94db06660a9ac331669826b898b34c12bc44669535ecd67aa7))))
(br 167
(br 85
(k 7 10 0x9d59ccc4d6ee9e95d5442d6baa8b5602126346fa9a882a05354ddde66970d52b4aec14cd254369aa9d998b4d9d3d15a98b36020cd344fe2451eb32625c8d123d66572668296a194bd498b591f6927385535aa60a5d6347)
(br 79
(k 7 12 0x2c5052a42c42c696b580a7a99cc42d6b5628a8d267a24e66c112d809011aa95556674d14b60e022bb4d3058a3145b049dd5aa631924d8d5499e6662a2b120ac50f24ecccef7714baaad6146b92544a972b1a88a8b567a15a4eaaac51624b47951ae602172a30c528e6a275277799a5c18ab935462d345558ab30b9aadd546354c58289b2cd0112e2ccff6b1669d13a272d53cae424512305668f58a7b47)
(k 8 12 0x1525aa6ca30d5a8ac45a8b3356d2c509d6289d68ccc5c98a4f533598b510166a045aa8c27666b33bd9cb493d5a8c51b49aac49ea02b54d84f53b311394e9ab4d51b5c4f5016a8c50a388c05724f49118a80d341725ad7602586a377c1827602b92d29ead4b4b145a98ab4d9cfe5a468a6c6a8c55ca8e6697146668a6b3602414a3b358a35d0115ec5a98999a2b31475999c2630131533bb9dc69882ad4629fd669709568901b58fe193315186497b312734d30666d74e8a90da3f8b6ac50199a5c3d9125a850d625ac052ea3136d30974f6ce089339e497292b5a3acdaa2d25a67ab140458d1d1e93)))
(br 175
(k 8 15 0x404b10254f2d52056ecd202c927a6697a4ad92ad0bd54b5c16ea3dae9228b6b1aa794ab14b390154ae419b615b6664f949223012c5262babfda451569a497251a576f2ff332a29c85cd466628b6f4cf3e2d36f2dabfad33351edc516c2334b117fa4d2d2658667775b83ca7a16ac594da440529b489ed143560294da4ce4f4a296a1f3ba4cd19752bed333b39494ac9e8b1668cd95a3c95905a4dfc82a0262a522dd993caeb671296a94b66975292cdae9615fcb0aeb67a2e168eb309eb5d360da5ab5d3e558b5149a5ca45a693510d72c367b4949a8cf52650c2ccb4b1692b6972524a49679f3badc2c34b414b0cf6d24f55d5ab5ede4f41aebd3889ea3d2a16ed52d692b1082a7ad74f96e59b14ae8b912a5ae92b1079b6b16d22924aacd2385a39611732912294d1d410d52acf33d2fe6bd5666c1)
(br 85
(k 8 12 0x2dc96952b920a48b242556e5a936272b15c9292f496a8aae9b45e963091012e4be1732d546862c536d5bba5c5a8b76a8915152a478b716ed5162cd4d822d9a335930128a4fa555a16e42562d12a20b74ec04a7a2b25122d545292a18b1406ce568b54db552f4d26a29e0a2d5850b558c153d688a70b553cf45ea666d66cc49e899a545e93e2e4fe99ac45aa8b3d6a8aecac9113a5486d4a9bc30763b393b3d2023553b330d138961356925e88f5266ab121212223d6b635167aa766acc274b52b54e266a76689716aa758838a9253d8e7ac1)
(br 79
(br 89
(k 7 12 0x40484a02a313a5cac47916329139588f2aaac6570b195dbc948d5809725d52a2e4b7ca4586ab4b16a61473aaa9295b554609daab160a18349256545392572db58f29d2e46098b2958dfc4ad3d5a8b113b3d6297a16c94a4c7360a9c16b012c5852034d6a9292c4488954153d5aa9d828f)
(k 8 13 0x274d516a8f27a9516a9b0d54aab429a7a4a49d6488b32572274b95e9292744e916b909d23d295ab4c252b5b4a72c9172bd36cc43c8c558a0a9e8d53153625b192521e56e8b245260a99eaf4b93244e2ea58a0b612c2d18a7416bb5517349bb94512a32b544aaf42068a28d3ac909d4ab169a2744a6d299af451ae4c998a24569312c6522e49529226d2a5cda4b56b85ca7b292c51e23c5898b292e44a9129125ad2a7ab55385aa66629c426d6aa70a78c8d5449e42d53353c1429ed25acf44e35529584ad1aa2c6529b12ab91aa948791aa5cb1458ca6d25a8b14c666d70b54e95d244b54c45bac6525ca9eeec1105252b122c4a985a294994a8efe4c49a9cc3554658c044e9aa95568a2d55291e43c98ab1143968f2a35c8bd34c36a8a8b044cb4795ca8c4c5162e546dde9dae97))
(br 91
(br 89
(k 8 14 0x2449310548eecb2ad24a6ea82a8c688b1336c3332525a6aa2e466cc6c34b1a2c2a0a99929556964154b2f9452c2394254f7728a9494f630c5275772f8669954e3350520aa3139a492d346c2d16ab9f2fa336c2a294e3465298d2efe334bd122152c6db5aa28d7a971aa27453d159a65b38ec94ad617294cc52b1aa9cd26fe245330306da5eb5545c0854b5653690b99caba5d68b852025a5aaa2d36ce13a59e8b8113da29a528b3d3fdac5e94b4f58b2953e9c2544a9949b28cbe2929edac4f58b29538d2cc498e14a88d566a0b49bf8a716928daab14f6561e4b0b1a1968b85252a4929b0da468d36cf6f)
(br 96
(k 6 8 0x20aa709b3c99ac513634d2226e6626d6a9d1162544b9228b62858933629e44896a99d5536d5131538715245aa9d6229d499eca44cd2ab9)
(k 8 14 0x9d2924e52a2553ab10b52e5624b5394e8d109d5ca8c4e9a29b2fcc4669324f4f2525925149919aa92ab75444864a51128b610c93168a94d54b0d26ee1025cb14254f2d51aa40b35362a4811632919a2557a62d14548bd3165279102c94982452b6a9e5463024da665189b4cc3ca8ec29d0933cb543254e80a5745a68b0a7454ca4589464dae662892d64142f4d16a8c52f572a318a4b68650f0e9b2f894884d156b5b41d4f36162d2cb4ac2699222cb43ba868cc696b10b4b0b55272a8d25aa1c549292b1b0955a2c16fe1a262ac42d65217daa4b496ca58a4b572a31a22568a8b09d2c5aa4b44ad158a9b03ea2c9b569554a5722e481136a29729525a84a8a8b6284b546c55eda44e939634b52d29cde5aaa2d36ce97)))
(k 8 13 0xa91524e8b4b1652b113abd0ca4e838b051e4c4fe9b11e6b9121936d2f66215ad50b6d754994879245a2c5080b465ab512d425a2bd4ba8c58aba2d51e2a4b51ae4b9aab1bfb4c5698a5e8bd848952b4254e23a8a944b3498a7a4f509b0af4a30ad4f56160ad51e2a4c916a3157a9723242562314b59eb045493d5e96b31948c91194f59abd2ba9a90951a7a5a8a35ea5e8aa728a28b558293d4a95529280d86fe16aa2d351e514a2a545867a584b0db76e8f27a4adbcb7dff66344d51a28f029b16c25258520b3168dfcfe31482d848913d629291e6cebf8713349ea557b6f101668a2a757a8f3392918a38d84a4ac438a93051021e53a292655b482ad5aa5ed9c8286098b61292b118a68c16fe574b88f2122f4b547dbc0ca6766d1462ca54eb3)))))))
(br 140
(br 85
(br 171
(k 7 11 0x33482ce450a445897a9c905648ae2b6eaa725c09547acd9a2860a09159982cd0992b6ca46c154e3549cc145c97a2cd9b3558d1c56ab2a08c19c89fab46498305aa8244f2aaacc29d9229d5b3f9accc4c46acd49892e5ba54baac660db45ea9d5b3d)
(k 8 13 0x19b014a43060b33068c0529499611aa4895556d9e66971454d6f20c92ce8a2d65acd808416937f26a58a937720a96945bbd9e662c652a72663368a9e89c93366acc9eb056f5f20a9693a33602335056ca7a1b33929a96c0480e3c80851cb4969b33599ddd2f4f0bbad5462d56216ab160899972b19a95509d99d145b8ad4b88921296a5f06a32d24e5669f8bfacf2b16a60897b3ce69a12e712ee9fae65ab127e4a4b112658cfe5a17b3f2568a25ab1a6d65aa2b42cb63515b2bd28a50ed2a6b5415abdb68b553a92c19e89f272b32b499adcd12ca2253ec92661c566569394cd4ec18294514d8094d4d5b258cfc0a79aab563310955269ab58969fc6725a99adece4046aa02955246a9456c93558cad1e4b69e1646728a1cc8e5b95d4913f48ccd4eb314e99b059b47))
(br 79
(br 167
(k 8 13 0x2662d5052558a9d3549a8bd4792d1c49aa0b490a362c053a2f41636d52666c16a85ecb499a63355cb5c404a69ad8327e3cd6c4fd466c96a96a6777202d76a8b12b4d718a828b358d245a963011aa2cc7b408b388a553a4cc8097a3c840c054617b5958cb44cc80a677756e5a1472d5a9772d49d2b4bd6ccd5729709d306660b330462a8dab4d095525ab059c8b9172d55653d11e2cd3a18abd167355cac65b47)
(br 175
(k 7 10 0x2675916e52d7707b589af51b5e7e297472dd6735059add2a2cc5c96ed51665baf452d3a5697ac551d14ad8c16c8beb0447ace8e09fa758b5b2ce6a51c305aa18a609ab5b4eade67050b7ad9662f5494cd833d)
(br 159
(k 8 11 0xd915b2db476a86ad1d6b2d1aa14f5b96a133528e35eaa18ab118a4a4f224cd558ad42e5aa4b96d24daea3968d92644ab14538c52aad5a3ae46c95b299ad2c28d331926ca67355a84d5622e547291af336a825d4658ae413a7b3ba544a93558a9d8b751825c8b6cb5622c49aa8b294cd7a126a32c4538972534729d632d14f355a851e8a9aa544d65228a96dfe8e2e5aea325a25e6ab162d64292c51aa4eac45a91e4ea8aa7a385856347192608c16c89aa758aa7ad94729e6705)
(k 8 15 0xad26c5ccc46aad62f4b91383ca2ca28d596a8eb6890b11e5164e56b51a5c5c8a39485a54d514fed5b595b2e46a959416b7554a4aeb7acc3546acb5124252d4b93912e9ca673504498ab9b5a532d5884aa5d4d05192a97a2973351832d08dbb92d44862dac2558b55a69334b54d60b569617a6292958cb6b23044e5838118a4cd5b5582dfc406d62b29ecb54d4485aca444a749aae66225a71524b9609011834905acb546b917a69947a74bb5c6ca6627458cb53d6089e92949af50544894ac49ead44989539af4516ab0559a9c5e89d1b296af496ae66256c49a9c96ae51214f054f42d65a29eb25b4a75267a29e0a2705acb54f5b6096908d6aae452e6a9e89eb656a84a8abd20ac11b21126c9625b6a85196c82b4cae2f50553d6c9692dac92d58cad668f))))
(br 91
(br 175
(k 6 9 0x80abe674514518b398284e95f4528a82ce50218a5e8a34e8a394d15135b2664d4aba67554e89aa0b5b9c92914632b14913368ab32b62829d99933aa8aacce7ac1)
(k 8 15 0x1725154f390ad59cd4a28ad0a3a2d36735b15aa68c1b56721aa97212b15666b011552633926acd4e8bece4ad92a2cd3935dab5560ccc66a6619a9535d01b78ad3344e89535d83336aa8b3d059b144bad65a4a67a16696a8c62cf459b368a09da29af3518b2d18a4ea8b05129517774b16611651a9d3acd0a697a5aa8e5a25a5a859b157aa3a281e5669d669a6ee4140b3538af3982869be92db7a7428e5ab917a4f49e95d8a2f5464ce0b45b288925c499095197c519b4172216b6754ad464b53529696dde1211309274954f68a25ab31573cd36722049525aa6a566d55d82c52c628d059cd242da5ca8ccd9684aa929360828ccdb3cb4c1bbccdaa2b66d16701266710792d67296b444e4adcb4ff6b1821b4973c86ba4ca3082ce52db3aced69d26a26b695b55996ca41366d4cc4b9364ca66ad166c596ae56347))
(br 73
(br 83
(k 7 12 0xc52d4a34d4b291b05166316724055b0cd80cb4334ad3274a26eee50cce7e2d4d359425d6a599a462884b14ca8da3d14318cd808d74f5011ae56dd49920257ab94319a992ca5196b2d20a9ad8459d168e8f056d2c5697aa32c66a17ad72b65a17b4b0b3629a48d0c59e8b39aac68f29)
(br 75
(k 7 10 0x2f49692d948bd4eac4588792c57ad317a6a947828794146c922b1b394ba7905147689c42c68f01d983ca0ad128eab922c53facc28b67998b1949a62665aa769eaf11a4b496b45295886890156cfca7a8f2d5a92d25b431a25097d7aa3)
(k 8 14 0x16b010425426897d7a9120ab0a8a2b29e9a2b53345f8088297d22b311e23d42d30c52d6024882d4cd17e02489fd661015a962a169d5c3168a18b4d4ea52698669c5492729519b01598ad29e17a8f0fe669942f4e24cd2a7919aa16a89125acd34ace8e6705144e53aa2d3602304a2a449cb4692c5578d5252c5588c118271568b125a4f68aaf5eb5c60838b0562252ad1aa254f69ea52b513a4d652b16986ab14a09ab3f4c480992891012459a112794a58ab102ba755f50eae1ab572f95f3dad5462d4c535529273051626099a34602ad139998f281266809354049158ddc334e216ad5314cd80d5d6677)))
(br 175
(k 6 11 0x8297b331014a89eb14cd3facc66962202cd2c56655462a52c9518a3162139a2b155e4e5675b20a2349d669015994733b39dc5bcee5fc999dd475727a4f52bb784fd6a8f1fca2dbd3613594cfd46d7)
(br 167
(k 7 11 0xd91664bd5c6c8af808b3958af53593670c12e58a8089723db2d716a629394aca6ad29ab5daa102c54d5723f1725789d1aa95ad4bd26ab90feb3ab88089d9edbc5a98a31572a36b95cad8754acfe2f4af4b92d29ac529ad53653d101a6e0daf8f13315baba5a33462cb6676120a96dbd3a2d55535daa0c580cb418ad75a8d76ccd57377)
(br 171
(k 7 10 0xb10d32baccaa8519629d9aad4cd1613260a404c911e519015395d9a4d6ead906bb566b3d1aaa5ac22ceca9e8c92cc82891326fea3ad96f0cda2a9e562c4a31722e562518d91fd678320a4d6c25c94da2a9c828a34e8a33569b5b9cb145eaea2aad52e67e14275244774e84e5aa6691c4d53a775988093564a745eae54f33)
(k 8 11 0x4a482ccc8290155666b31aa5bc51d6d8a948c518a58a6c58acca399833593332525866767bb9dc518404b169d9c1632db3a8eb620b67122314bd17a8e6697040b144d56ab9808b54d65228ac50b596a8a9b2eea3b7b5c31452d8a810cda2b274e314829025ea849999b8f4684cd7b45416822d4669034518b2916228d6ab91f8c5334a6cac629b3392726ca538716282a9651929c3b5cae19b0129333297290cd808a32c653bb25299d9c274cd8094528abd94866b26662b05566aa396a8a4d56a8284d5934566a6eeea7))))))))
(br 136
(br 152
(k 7 10 0xfa4ea7d3d1922749c93a9560ccca594613f479e84fa6c539564eccd3d829294f56927b5d04fd2d72d99aad4a594652ca39994f14f6494f4fa8d4b9a94b4b54f55e7abd2c2808b0d5db2404abcf7122026ccdc586666ca76ee4f45be14998a76cb26a6cd)
(br 149
(k 8 13 0x3c92aa52d44084f484a558b3755cfeb309bb159a18a912d67aaf25a1aad73596f0b96cb5d572b84b58a4049d66cdc5ab5cfea30317133dab8a34f4cd1f83356a51cdc669899ed5caea70a73659a0a75296b3dc48c1095122b59eaf43652a4f54a5ab351a14ab4cdc60a5b6f155ae901b4a7f476aaac19a815760218aa3a8c598a71a5833dc49690c19edbc28d8a404c5c2d1daab726ea3a5a4b4d90c5255836f14a5bd835f0c196d1e7a9f)
(br 148
(k 8 13 0xb5b0cb44b9693066e31462a4d615389ba246ad853e555613cd2c57ea64d4969a69b5a98a2f43e942b53c825d6a6ccdc6a9574716a27db27959842575cf89f5a9b3631aa2bdae5bd7c34c9a8f2b36a848b54b55b85a9e53f47ad9532d42d692d51aa8914ba4b15833d0b9526baa58b9a885ed466e2f5391735daf8d15a45ee145e96e44d6cadcfc1725eb16aa2d2c5808c54f8b56bcde5a1aaa131460d8a890c5b39ae5ba6c4045ab5daa35d3917a2f56f47193490bda3d558ad1a28a1306c51665466e27c9fb245ab5eeb6115f9b851d3ad55ba6e6a4b545147a2b14aea6ab513e1a297aaaf44f9456a851e8ac5ada94202d55b9374face7aa3)
(k 8 12 0x2129f0b56b8b54fa9c429825796a5185acf468aa29ea8dae414a296b3d2a2565559ea8d3ec5312a58d75181ec8d27d3226d72a36282955ea966c045c96aa5859aa59a14ea3aa8668b39eca751b1462ac335adcfc405362e4b48cd52b170a16ec5688891ae3166e6a8d55bb46b6296b5055a35a2a304251ad151d1434546d5aa862e14c2ab69f3567b4727227ab5172a36b8d731457b360251d33146aaa7226f89146d5a3b146296b014984d5513dadb05272a896d2f68ea3146b68c5508a35cccc4dd47012aaa3a033d4f866c05574f))))
(k 8 15 0x27ab10a558b442967aaab0427566146b32aa96adda22ccb756b544b5a22d2366c77504d66e9fa3d6ca3a9e7abd1693066e15b6914ec1aa92d05d537359b8b35dc6ada6ab4b3c89f16ebed544ad553cd84294c19bab75f16e4dca74fd1e7a4dc27d4f5b27a91159bf96bada8615b3717d56abb799a8afd8c9b8b3ad94f479eda5621614bc04a713d589016aadc80a7c22448b46aab0ddc50d7a34468a7abdb394e2253d17a162979a912b0dfd3f5b175ae8528774987b3556f550932dec30114ead1122cc89b095a9f9686a92d56da456dd42955b439a89f13f55166add867b3713d3b89bab73d515125dc4e4ef5b15a9eabb3752d7c5a6b69a92ba2cfd46c5)))))
(br 169
(br 85
(br 159
(k 8 13 0x29d9b4519b330a79ea6610254b360214eb49a260ccc99a026cd6429e66364c8b268e595452d602cd09f4a9391829f53a033d98c4423c5f498934b89ad8417b87cbcf68f1b05894e8f16a66aa5222d460da4895689329d6954413aa12b50a254adaacd498adaaad15922b4aad1460cf43355aaad0612162d52ea12aa74de9a96aaacd0b5ac9633580c7c4da5a244d9868d916a64a6c8916d49a02d14390958856af49b90e2db475e962d112d538a74e4ad9bb067b29)
(br 155
(k 8 12 0x183050a3a02854d6d2cd0c199a6a29d0528e2a602cd16a60cf6232d0d93261a426c217a84b542456e5e9930d448b52f54d1122f54e56b067a1a2d513556af56329053ad68e6495a2b4abaeec9c48cd304a8b24ad429314ceaa305772af4d2d34127a58ca6123345459b4d4b4ac9633580c7c539b24493d94882a5244ab29b53f2650456ca4556232d4d6d21824d8936895b5515a224ad346ab2d50456912555b258c145c92947c9756cd6ee2b44495aa719256c7c56ac456cd66321)
(br 153
(k 8 12 0x5fd4f2ea17a44dd6d3292b229e2e583479690512d3059a14ec182d1c4153a3353d60d5e63110b7a68b76094d4c42758367126a6a6216399162b4cb5aa2e58297a794f16361101b3a9e355136912d5459b311054c4ad2e4da6ab068e5b5671a2648c15459b314f6af1d0892b61a306625d4829635168a7a5fc449b22b6aa9ed9ebe2bd2d0bf750be97182305b211258da50e2c4d94bd9e9f212aa4c5572ae53d3592182a8b24895689b254d115164912ad1924f5795555b4109725aa556cd6421a2a6b5498b34173416a94aa6cd6022e440844a556ed15a4d08cd5b9934d054d45922dc4aa9d9b3113d5395a5cb063b1f)
(br 161
(k 7 13 0x20a068c1563692d65a4f4979ac6c2c4c116369849511226cda4a8d653d86ca4a8a5a16b2d688b91636d2f4912d58219a27aa79cad6631d1214f4244978ec070e5045067b2d0cd989393067b1dcbade414588b1b496b2d0b16093998c768f4f090a52a525290a25264851d14a4858267b393d0c122642294c19eca56f5f0cd98a7a4c551bb96f0bec7563514f64357)
(k 8 13 0xcd19b314e45066259e72d932e4b89b414c15becf3d0404b1a4b56729a8b3d26535f1050cd80cb45267b350b52f67b29253695dd4a26c58a536929f771394a6d22c529bbb452e16a23a9d3670b3d2b4b960d1c26489568c19e8ad149364a755e9ac99a8a3aaa56b3456b0429eaeb4853a7489a289328e4394e7fa8b266220c3350653ab417aa72aaad6089558d55a6cf415aa3af67b2984828aa566cb45a9621a345535ab291aaac96335808b3d3d3d0c129ad1aaa4453a82948952e66ac906496244ddd57988609936d19b3d556822ab3d94899364a8b266aad90882962b513658ca4a89629a8ad96b556916a24daa6696e192ad344b1948932aab79ed34a8951689692d2a8b24a92ee546ae5f101b19632b6d26d66cc42d67a4f43350a5acc5365c9694c4b13353d56b063b1f)))))
(br 79
(br 155
(br 144
(k 8 13 0x1aeaa9928914a9b0d72f6aa5556e50cb764ab43258a52c366aa854485c98230526d93169e314629125388d49b04a54dc454115a6c8a724d312b6a23655164933544566662bb97a8ddc57726a8d6d8b050aaaf4c5448a896ec14d8b694b751ae5e97735edb552dd5a2c4c58284494ec114b53af4b92da5dd0926ee25955baa97f5569ec588cb426d725b4b1364588adaf5b297568ad2ca6ca9456a9f5b6282b57ad998cd4588a5272b79489b4262216d3a94a5bb5c3654b350c5556123166b114e6b73d)
(k 7 11 0x1830528e294c15394220c49d1cc9448c1574d916e64d353617b750d7325527f2449897ad9ac8d99e8d532424512435595097b3667abd0bd25e6a3560226abd9e87f0ee56937352b73d62ac613291aa29e7e4c52d2aa96b5512b085a8b4a254f5ecb4295124d9723654f5ec36b226ab52f65a9b2bd3046a8b55e88960cb67a2b6a54cc24c894d93d53b04137392729962ad460cc60a4152b11))
(br 159
(k 8 12 0x3643666b4b06b94f5d5157b3d13d53a67050b94393329cacb160a0c19eccc53a7aa5ad42d58a3045296ac5ad84ce1a9eb045ab154f0527a4e8539434b809aa5e9728788cb43653db790520adb8ee17880b4ce618b0545b5eb64f445d6cad95b9ece68f1b14253a024d66206aae4bdb49b30dac853982d9136564ea29d428dad67a25aa70d986cc480a122f4c986d64809426a8af8d94728f5b1b2a75ecf50e12d62ab225ac5566b62f4c59ec256329)
(br 163
(k 8 13 0x16120260cf48f105a4982586ef7f10118b0508eac52f690d39eb06720a56290158da43230158ddcac8b59e962c196d3c2c4608d752b160a0c131ab4a958b0513d5260ab19692d2c418b61424b16bcf6521af0520aad1af3d0b16ba5e6b5b18a9e83154952949b4959adc142c4c582cb42b60a9e8d74bcd63604b57b5b9e9354f563092a29ec36522a22d65ab141427294b154958853ce67ac120a2d65a34ca74f673318ed0c3060a94882d3d49082d3e5a9725b6929ea4b045665a82cc62244454d84a786290541d3eee972c225569aa9052c69ec1161aa8c158853a72c182cc63b33)
(br 167
(k 8 13 0x101101968c517b099e949041a949762ce408352b14b16bcf60a173492bc809b2831b280a2d77a0d6c444c114b219e84858a415633d0a558c065a0d96097b3d23ab198890a3b312032dbbdbc9aa7a4f63a27b1d18a9ec85161630118a4184758ab180a5ca293d90b5d2620a4f63a90b5edf431829a8c12f4565af2d88896b1462993770c12f52629296ddc85628c11d536315024b5731118a18b5b5ccd642172c12429e931162c14d83cc8460a54968f24eac526d710d0c6c590a0a1733558dde3b33)
(k 7 12 0x26b5b3bddc58a4226ab113962c84eeb70a5ada724f63a0d756cd4a082955b5b9ab648e8d72db6fa6935adcf6422951d4345ca1ad914a60b1426cb95b90e8e84f62a2417a6294a9ac85ae2daadc856f3d1216b8315831d4f56e242a59aac6534316235c60e5c18b97b690565eef5b1af554f6422c25b53d6b961554b0aaad7bfd3465cc54dac2242d7536aa9eb063b33)))))
(br 91
(br 155
(k 8 13 0x4dcb45453166d34ac92d58cd45e8abd35aa14a44b14528bd50ed35927260a9b3d1a25a44dcd53d6289724cd726d5ab194c24ba95d554368ff751934d448c9554a3aab754d8bada4a88d55468691ac95d9e8b49e428ea566cd65b0d1aa4e89b539555946490d6aa6d61948bd25253cb41372996929a8c36b2183634e4998c15acb67a4a90113626d834709ba389b80cc59b1109b538913258a5565a1af5b9e860dfc4d8acc45122257a56d544493618a5ea2449b44629826ba6eaa5555b2d0b1adcf6522aaadcf6821ae3155ead0d752a629b4f66b21)
(br 143
(k 8 15 0x2c44494a2551ba68a519254cc68acd29ad505368ad543969292b553563290b96289d6a869cb562accd46aa7a1aa2f67a7917a2aaad6aa1c56a9a9eac653091726893d5e856d15556685158a5367b550a55565a29e7aad948af334c512952a9abca637f0ada68a726c29ea2ad98b244d862e06ee25b77b58af2522bd8b77a6d566b212021847b5c93615a5ac054922c7b26da22cf334a9354b42667b16b296898a5325a9b588c5103334a42528b5892a2b49569a5ed21a6252b5b4aa34b4f44a95a225362253acd9883da7494969999499eb14255aa25d3a25448b35029b12ab9608d508399a8a4c4662677755d0e26c69a74d5c8b34a28d1556ee2b4662aa688895555ad543dd42befeb6aaf4b16d526ded38a4b56af3d16ab48569aa68a1cb1948b59ed9e9b1d)
(br 163
(k 8 11 0x135584b68b6a829b808b6e15833d26ab0896c048eb42c19e896b0569a4eec23ac19e8a527ac19c94994d9c1aeb196a7a354cda089322c2250e4a8bd31516d726a3365b77889595043358b3586d6c29d9a9a8bb94952852b161b358d93d2b24b562608b155535b4c24546b29ec365225b67151948b596ac4a4962669412d4a0d5d399eb044b59b318ed0c2a2baa1e5226c9d524b38f259e5a972a2546c296da4b6a92c128aac92d5159b31888202a96ba24b0862d9d614bddc5399b310c5254cd44b04b08bad8555808b0ddd2e55462d8582554b11a2cd98a4c336c22c4b3b14b0ddd2e32f4b59d6112a66d55823049d554b51a2b11a2cd98a6e3b33)
(k 8 13 0x2b656d63352a280945adce4406b64855b59e932917f06bd46ce8786856d84336c2aad34256da26c952c3775a6ce3354daa9399eb063a5fc5c94a224c560d9ca6cf420536b6a9b5517586853526af27ac1b6886d342b58b35bbd6e43331099a8c18e8ad4f64256c3450d569822b49b17215d064da94c1628c95551d51513210c1316da9ca8b3d1398e89126b698493d13d5acd642b194d0c14eb6cf5824f6624f642274c116531582a8ace536929e9494f6829ac845d6a22eaa5a6d820ada8da6ce2a369306c2274c14845459b651824ead662272c19ec766757))))
(br 73
(br 87
(br 155
(k 8 14 0x223212524cc7334c99a362244642d70b3b162290ce444905688d73244351134dae33c999a2a32147c90d0490a63111399e933484acd54c986ca7ae57068afe6ce8755908aab2448937590adbf9431a375aac861a05edd4c590b5c98b24294c590cb44ad342461a26cd1436421a321316b75588a8235c2b6437f24262a3f559addc4e67a3149eca4628aea96529addc94a6b690bab45519498a424b19e8c59ad6e435f)
(k 8 14 0x4a48709a8adb5d63219e8425621a256e7abd2da208f21e562c590b5c8690d68a1e5343086ca54a2b4955553d608949214744a906d144d9d0e2c4255554f5822553d5fe9b1d12a29a9bb694daaa7a6056d4d53dadc85af332ce27a9ca5d8a23b31242b116d9eb1686262b38c59ac8464862c84956ba731118a2c42428368a1eee21ac121c4e58a485a297b38792db3d2c45dd062ba55af1d99d3cad89115b459e882a5e3620aaa93d56c99a9d5b2d2b215a919e853b250f298688299231466ccefe7112e43d6c6ba5426d8a314cd4ccb59e93d948c94f464cce62a788cfc56856c842b4a2a92c590ca4a292b1dbb82b6822b66a2b529848b1262958eddc4158a448898e9225753829239b163ab11295698a3166b2109addd8a34522574b90921282d551d09ac851d4a50653b2423b29274a647b450f1f))
(br 83
(br 143
(k 8 13 0x4844495c9aa3a8120a2d52a19ac52d5292028e922573b880a3c4c68ec5c16c23248eaf51208f608c198d1e7a5f20a404ad9894a4c48ea4289091485124054ab1242474ee4aad59a2b451cad66c24a39224cd5b051164093d4cd2b1d60880ac51d22c48a3a772028482aac4cd8ed8482935588a52c642ad27e2b51da68ce3053fa3cf58a112ad2c29e95b091099e9096293d1133166c757a731122b456cc45ea24e64f4ad0ea89478b526244a048eca5928716a6286292124593054d66e324c10913bb16524c4950a51dd62cd23a0892dc752ac12b24a50513e7ec5398c127e60b15029b)
(br 159
(k 7 10 0x46a7a99af499b046693382b1428b3d5e8b109b6ca8b3d628c5091365ae4dd2c6ccf43657a8786ca46693d27b5527b475e9823146698b015a86086bd1d7a62cf43256a4f57a87948cd04a952cd80992b520a4f54b8699ac109eb5cc92b94599af66311)
(k 8 12 0x9ea6abd0896097a26d8a4f45ea1e530d10566a724e58227ac14b9223044f673315ac742129c9366badb3d608b55453d27aaeaa2cd9888ea83512633d90d5c4f5824c53d204a089bba8ad35ea30d908b4a9b75101b4a9a20acd152c998d448290540a7a2eea92da82b261ac18e88718a2a5832d25a4b6d2608c198c442b4c9808bbb152e12a9b2b4b6d5d55608b52c5053346097a5a96226cc98299b7f98c768f3319a9989e9759ab1458a7abd1124d84db16b2314bd9ec3652305352973d101668c12f666136834056b2d296828775849b66cc62227ab8a729b25a8293d628ad4f57ad709a98d5a5b55b9e84c66aad2b73d39e9c4f4e627a73d992d414848bdadcf5ae572fe2f6aa2ea8918262a6e22a08d717aacd541ae9b62c465a2629b17a629623652952a62ad9adde4337)))
(br 107
(k 8 12 0x11d23b0123a5691d484566b686cfc3c8ad90cdd7a1e456c85832926a13d6090f578e9294de42b107996a2253cd1909054855a2530d48423b3323512a923a4760a0e3334de42ad609094444f44ec36524352d4f6228e9e486a228ea1c8ea8613d949ee6f215e8c5048d0d8b4713d62a6b3717a52501ab8629827199c74a4a524a6864d45455b050bd4b505b3e9c9adde6f2158a5c4755a445211219bab58a26299c748298b215888692b1113386c8412b338eab410a4ac766694aa490894dde3a444569024e98b1d99888dde7e7711d2c51a242b13ca3d829b)
(br 77
(k 7 10 0x11f16a4a521589fc486be4468e8f21a9895a15aa928e4a94a56c7d8267212648b1948cd1aa9aac6020f6b11219ea52c12533faf8b1222b516ac1080cc73f571f88e95a4756a58c0458a6a15b35908b16363b1f4a6ee7711d404909318eca56a0b594c0453d4798c756287)
(k 8 14 0x4351d087949294eaf48e92d476022631d8f88794ad49b9052252e23f294e44c497a19578fc74eeb1121a78948cdd99cd1e1cc9b901a7d1c8f91f243771ba0cce26f2124305474163219baf494a3ac12424850560a0d2e2831f1635f23a355094d51d8f89aa3b1f4a929908d558ddc55f4e9f86ad066e47d5fa792c1c5018f91f3175726b371f92124258ca6be4d455e3b014a49a890cd51dbcc7c80a3e67bb9cceead192948254b19aad63e4d44f57b1f09ea8a9ad1d7b298492d4d52986810f4794af49892d25a9aa7b31808770ee792628794ad622a1)))))
(k 8 12 0x1318ea74d910d4893a6caf4808d9889294c4a5ad298c063ab5094c353a6c91d1b42e652d95ea2c4c63a14aad6486ac043a9426cc442746594ad298c756a9b2522763a1731d5885c93b111631d5e84c63ab92228e88ecc6020dab3c451d94ad49fa525a466cc63ab14db4c2e4bd86886cce524d52d425058f8bd4342f67b290c9335371f1293257a335365f9f91d16a3295ab923a86ab22a31f4460ac915a2b602adb341aebd9e936336662b61a193058fa9416d7a474cd4d97e622e42b59a47488ccd1f2235b5e91d4b5728334d12a7)))))
(br 163
(br 67
(br 152
(br 142
(k 8 12 0x25299ab4952c54b13a419264a45cac49d3689d44adc296a9a8a5a5aaf4b0a522550520294ad6d252d755845eca455ac25d652a9a885253a54a9c4eb0a54d8672c9146a584ad2d05548589729d9c8589524edf65a2c36d2e449ce4a489d5ccb56ad12f6ab82c65b7d2dd6a25a5e96b4b4f656d32ea345465d66629d2d54499a5aa8d0d7555856c045e901a89654eccc3293619254ab4a210649adc2975149ab4bd44a9e1a274549772f8a944889daa9ec2cd)
(k 8 14 0x54913412e41264495a53d04d1a1adc9994ebd04fd9b6ba0cac5c97aa08bd3253e2b49d346a229d5917a64a7db32914b6c96113f55ac2b16689d2ca4fa9c336c2b1828a726658d3f5393f556fab082f8952f512a7a2b344f5555159ad9a085c899d2d3d5eb649ead6531916a2d4d929cb75e8b12c2a2d059a32452d57a2b36022b4419412c536b70ad45952a728a55b44b686953b260b1f16a08b31a9ca5a8c930b5969a4274b55b99a29c8299aa3198b525a3357a5749cceee2a42037356e5ab71b2b916a14eb56696d29e674520a5a8a766d86ca27a96a84969b2b9053d2e1a82b2422542274a745af53f11))
(br 68
(br 148
(k 7 14 0x13a285a6972ac1d4ad2852e9f0d3489c451511435065ac6aa4da620d3f5b29c5390917aa6c75a2b117a424122835693a6d25a84a1a436b6a4aa4344da43522388a2a5a9334eb6bd6a84892d368d35eb545ed14d212254a0c8fa4c9b1522769ad71525eb463a4252d2a4ad29562b708ea1b6921a616a83697ad53c85ed1488cb45289b2d74b6ac3452daa256d5b4c755251486a953ab91458e85ec7522c9)
(k 8 11 0x29d9b3f1512370116153c26d2119a2b343260253c367f2b16e16f01668d5aaa7b1f0cd8fa12294b709b5bb345b97a930b72f54a9d19aa786cb464a7a2b357998b10d58f94929e1ab796c145e93a13ebd3565629c349aab714e4eae65b110d5518c1c7e8a2dcb935c2c5524893ad199855926ad0d554b5c3565ab90b958829d06a96baf4c904cd266d4d92d5183a92a17b5199c3482a5b4553b36d20ad5593e13e914a94ebd167a2945a896199922c90d7246562aa9d998d596adc569365152628a41ab54625b4553b369b1d))
(br 75
(br 90
(k 7 11 0x25a9a96f1f2aa9e93651b72354b7558558d9328d72857ad513e6a963350ca5e93e53545688b16bcb653191aa9ca668d8912f65220cd71a2652f65b112ae5493e2a53647d5a6b92d1231f68c1456936136b16b9611a29d9991116557732a2c654996858aead1292d7145689366152e52404b926c96b5ed2162d713a96b469b1d)
(br 91
(k 7 11 0x232ad0ad94a749ca5301136b111d80896c651d58856aa48b1424eaf653430f2a8a5a60c2763256a4c4daaeee12b1da6ccc292a14981a552368bd50a4d062046d25a750dab14dc7c8ea5a1676aa4c8eac6522a3292232d10d4b51d49963771558ed36660767f23a58a2c3a8b94a52d58a6c3ea0a5e8a60fad52f476938fb446a895809194a4a63448ed3)
(k 8 12 0x10520b1f23e5a6129e81c5ab4347c6ac665b2914694894cb666212d552495a6c748f85693faab6435e02469b3458c8aea14d98884fac41fcb12146ba7632ad9686bcb46b93f4e89d8cccc6c93a274c2a0ca61a1a6852a4610b5a0dae69a74ae89d28c2ae873396ac41af514a4a94b6021496acb563698eae428d421425f15d4147eb64748eccc68b4d061195cca51f55c5c9b44192b334e89ecfc4e8959fccc3e95a29719435732947db225427499cb5724ac6428c8ca3f69968914ac7562bd)))
(br 82
(k 8 12 0x29cbd09b53ae45cccc5c97a29d3f1aab72f6662e44eadc274a7a0af6870d2fa213694fed63266a5053a167b4ad7415392d2744b55986a9e232b0b73e909415b232496ae46aadc6490d4b5725153d334d75bd060252501069ade7a256930558c6c16f456a89ea7c4fcb41433d4faf4689425c89d5bb56220d12b56ed515a53a8268af6122dca093ebd04fda44fdad4d8489daeb261b2912da0a6a324cd538a2b54cd5b8c92f46a97b29848d13260b1f)
(br 159
(k 8 14 0x6aad4202c9568635c8751624650d6cae5369f17d1d56a5e92917ad74991912640636334809d632b526a4465ab94db4c4e859588b12023892b1f1d88fd948d5042cac4d6478d5325050cd648763356211db27119a3356a26b4164c04415925a9092026cd059a955688fa32d54142b50168ad44cd266c9015a87140562cd4d8468c36722c4655786b6496ac572ab1722b4b5ae4ea25232632ad17a8f35d2607d26e32b52f488a1ab94e83895a4b5724dc6562a303256a233415ea4c869295a90d5ca6d4e4a429e529589b18c4a60264b4632b514243464a671953af4464bd13a64c34c6b95192b14195c3447d1b2bc144cd261ad4247d2b4cd2a25295b254ebd1114e96147e02102c92f54e11a6ac04c94dad45a9192d4bd435b253ae5565f)
(k 8 12 0x519f48f8c92ab512627e7abd05122d3a4653349906274b14aadc1aa47a757a23b3309d8c8ab24e3b2947d6a116b0c7529255624cc4ac7c94ac56ed11629ea3a2d4c9828c927494b650611eb2b342163ac980866c74d52c499ddd2a1ae9322c6b8d14a5175b13a58a3e951298fa0d6e10645b24bd4f88b4255b20c669930151ab4849b25184cd394b63a8fb548ca5b291aacd5894911f499b2831a64751f68869a0d4994d9c6897c4a906cd5a92d4a51f0794a5aa9d2924aac56e9b))))))
(br 91
(br 177
(br 143
(br 77
(k 6 8 0x1375145167a96b546aa5a98a6eb113d336ca2e4cd589016acd43c8796a89122c404eabb9a26358ca4a686498c66a6294ddd1255cb5514d1096d54b896c153d14f7513a53d9d571d)
(k 8 14 0x2945eb049ea0b09634853344152e22f06b59d482aa422f762cc8bc1d5c59e3a255a6475726ed6b1ab8321ab66ed834b9fc9a8978e86ac151d5488b3aa444e63a2d31d9e8345671d669312cc244cd44b44a582d143f84168a9495a5ca5cc6514b927b352525c8b56a93d52cae4d636790d55089562c1506236792629ac158312a4894e25505418c1246363302f4dad5a594d25cc52f4c18ddad663723a4b535474449728b588a12e5351731d3c9371aa8382929284b921825a8ea25620ceb9213373c9614de0a9728a808668f31d28a9bc15128314566a0a20b452e4a4a025ce0cae4048955a2d6619b35116ac99b011aa459455356159c16b64b))
(k 8 16 0x9f26a94d24225573d129a48c19eeec9a858da4c1b692913559ac501b08b520a6088ce449ca334b6a97b2d6cb851aa52845ac501202a0962d113645b152e608b5ac4474bdb5b150159da67b971aa94a024185898d36586eed702ac976a9631923a82963499c8b5334b15265a202b309745966b11364b97d5a5571d9ed9ca094931462c45016bd6c314b19c931a0882a5d319a84f9aa6289b58c1454cb429284a94976285c9ae9b58cd63605ac65aa356833d23226b6953612b1948b10a760d5c60ad453a9a4c52960ddc829629e8d31a7772af3e0d58098a4d90155a4496982a6ad6ce978ed0c6097756c4ba6cb362831ddcb3588a2ddc5996369848adb36025dc4f46adb5439aa5b699489ea54cd12e9b2cc9ec044da742d49f9eca45aa0a314a7304b316a9b66cb42557a828a766cc62337))
(br 77
(br 152
(k 7 11 0x4b485252b51269d0b549896ae562d115123b394e83a8fa9d5ab242549493ab58e8a7444282934ad2c52cf61a21a55a9c26685869564fa4cb108520a229d82b049690d40499a929d88a3e202930a331899a5526a72023048949a044cd26ab1752ea95999469d8e9614b4a5a031f13aa2c64585574e9571da088ca7562cd)
(br 166
(k 8 14 0xa7274b512a9eb14a493a53a02cd1334b5576056d6294b8f94f051392d67a2d5462530d4649ba6a9516a96a32a3bb84e946c52d6ca69049b16369692d4f63e435192129d24e6a46484c3499acc489128b21a84a8e52d5232293059689b86749b54b5948306530d46486a5b59232951499694f05bb84de0a99a52c159a7c4b49ca7a4896b378d92d8f89d1af1b0b6ce52d6a99b1f9a91f2ba96c64405ab0994ac4b0a56414cd4f6861874b6862f98c938d8a1dd44e667054f556314354da9d1128318a345125f0cd224c54b4be4a5458f89d334c15398c586aa8d8b4ac38f8fa4e9627a94dec5a9b3a2ae71f27a96d0c515aa9493d2553a334c153891514ab59caece0f235ccd3681e61ac54b98d471d)
(br 187
(k 8 15 0x5258b2d28a86b3486a942c65a0b196c758a9711d4a58a5891d4eb048690528e5a6684ec354a07996c344ea5b191471d4b8aea5a94894c6696c52328299a9d6086c968b0c759a25b1911d669674652b0d60a4c60dbc19a9d4b482b063220ab312e60ac25861b678eaac2830560a6a14f695246091299b351996a5215694d4455cb49494996b063b43105a189f566524353528c29c4fa660a16a692e29ab55463559b2d88cdc60862b06d2305221949d5a852cd529bd8b3c6482a2258cde961830d51486a0b414a49b831b14b1b3cb452cd7064b5295589b9194de96b325a94b05271b1053368a526ae334668d582d144a56282aeb2dc18ab28b832d25aa8b2db99354a44a68a4148cd665a9ae0e371f)
(br 194
(k 8 12 0x4758a2571d4f5ab4523e0d53ccae3acd20a5159b2d1195892946e3a214588b1949b48da8a8b6a91b47d294b5a2970d5a0862c6e0a1ab3d3362243421b1b49c448fa5b05b693d444356368fc16b235c3c9294493b1b0a7a5c7cb491fab90c9493a214c6274b946d2a5f09d9ea0a5892a978eb04a192b88831b149d19a5952d5aa8b018d8cd25ab109d8d963058fa942aecd172b390d21b59c1d7545d389d18289559594b49692d95c466e2569d07d1e4b64de96938d92d334515aa4d59b19126526f246549b6ab30516755c763eb3)
(br 96
(k 8 14 0x9cccc4f8c59cc6d1f21b2d25a4ad2daa9379e8aacad374f52db692d84c443549f9eca4585495a9579ea52434b95b4a5d5caba9e66236b12864b8b953962632524a5336ba4cb635429cc6953365ef6655ace5625496a7acd88c744b51b4f92d6a90d4b62221ad54f6524f5291668299b5d52433a5a1b05f9987d4b636638e9110d50f2b3ae6665267a96c748ec7c4758a26ec59eca5124b51f0d247d29a085a957338e90c34895a08814b63a5f5392d1554e60a96ccc59ca49687959a7c6920a4a61b4120a5d6ceb0aaa2ccb39aa954142aeba4ab36324a63e5253d8dc75262571d1394b60a5263b1b4dc47519aeca56369)
(k 8 12 0x11d4dc545456aca488cb44b5aa12ad54150a10d586671d6690c3490525a32b368223688c0436ca5aa16195c34813244f48180a52d508194a5ac58e97c4465a2c6522c63e3446891f66d04d510994ac4864b53523e68d0421512d52fa9484a5a2248eac52d46d161014b494c7c968b1263c88dce54532a458a12b46e5a12cf28b245a25452d1aa408cab79572b2233728a9bc7d9ab32528e91d4a5124042e4daa4c6d19475621d482a2482a5ab16886555ca28751e5059685d1167994882e0e36d51199a90194ac42c5059689cdec3ed2e3e8dc758a97))))))
(br 107
(br 69
(k 6 10 0xa33044a9b44e53d60a6319060a9b099e931224a551ca52b096c155a4a9294e93d4b49eca50125696a534d1595165b5b44848a744c92a274da4a522c560820d3f0513e4ac452920a9d12a9ec054b1b)
(k 8 12 0x4dd2929c82a249bddcad9bc5292d449974de62224a54dc86446b67f1595bd6b14a98adf3314a12a9d98929b597c4b6235b3f88698a4350a7904352a429e5134d16a21a794acc44ae5a1e61aa531a8c256363ca5a20a911e54a12d829941e5331912aadcf58212ad128294a5a9acf49ecc6022f448c153d0c18eccc474f32d27a424916a91b4b54b010a11aa52aa4630a53f9236b3c9472944882a7ac120a9ea945ea254e831096aa5a4651d4b6864766610d548d51ab4d84ca4429531d23228cb19988cb56d6a6911adcb512282aac3458d853913b3d054b54c5869624450d50e7b2921a9ecb4274d59ca52354c55644eac6671960856a75292524ec64948bd88cdc4a946968a59525693a9528cb18ecce6293))
(br 187
(br 47
(k 8 13 0x2828e99499c6410cf22460a10c9a9338ca544ec1706414a5c6ed6972328ea664b531a2a6e2258a19432c6566244a92d5a222499a62d11669989d98c652a931016a8930811f526b30f23ea9d9a46c2ce6b1912e19b1934666336631d4a8a123aaa9428923e8e9338ca9e0aab12d6888cc7d2a334a4c14a28cd5165a99a52d120b6119a96a522ccb09aac199c658a2676710d3cd644a92252a62cd8093123a8cccc2b941968ab255aa4c462d2e3a791334b58b0520262b3512830936aac244853a24968936aca43c93a96cc4355124d531b08792632d68cce22157674c42e6c225ac544d0e3a1726a8b935489b38931aac522531bfcb4848cd96d0e32a3)
(k 8 13 0x31535262b3a93752cf29146126d11123352767969051a3453343459b2d306631103ca4cab25cd4a82b9b06ce1662ba89ba982cd2eab1b0882962c117549ac255b36631d0d518a6aa8ccd19a2c52e98dfe5a29cc50cd5648e9ab6762a4c82972ab15753961b3acd83190a7315336695718331055c1583334b63229ab125a08386b3662890d15196b2e5623160a4b6ce97055b36ae588cd19a62a4cab998b996b063a354314898e8c5224a584a8c54444a8cd38e8ad34612b194d0c5995b25c8cac22452d4a6b6b3498952b6b329466a032d2b729418b11622c505b4880a0d6a18acda2cb6cf1b04498ca6112635384326a96e0c314b76b2522468aa7598a2905baa5ab3d6c9ac6c8d98c96850cb636b3dac28b053354e628cd06335451514b563290cd19b455466a1c54956d6b96b544065a9ac6d271f))
(k 8 13 0xc51567928c6299b11146554d113aa33a8968958db15063450128e221099eb149eb366a09d1e447e7acd59a633534d944a6c2448b39e8416872d10649c6d01119294895181e57ac59eca6d247ca2a6f8313a2ccfe4350566d06225271b23343c291f4049b9058d9fc829059695994844a843160a31501b6929a2dae368312d9ba8c28e524f65a26b3d344898da4eb6d51335995633505b0883448b320a53aae7a4e54b2c31b0aba18918db070a515292e482a7a4f6f6ab0911e58a18b3d609131bb483061a94a4caba7aab1614cd9ab32e496b46631d272c1a969ba3647cb2c6d4a274b929d8220282c7c688d580c6c5ad565ca371d13d6a8d12e4a75eca6d22f6b5a031f4a42759a2e4ab60a5b1d183199884ec14a1cb5291831919a1fd662cc6a966d149c6eb741)))))
(br 85
(br 167
(br 75
(k 7 12 0x5353125a5ac044aa0b1f0bd2d5052563b330b52563a25484ab60ab12228e89ca7a1e6671d588b92d60223a214b580c6c8ea0b1fc291f09f15d632d4dc1e449b463b33bb88eac49aaf48fa3217e3ab5a6b542e44ecce324d5058fb6421ab31555995a7115b37828711674925b379e93720a8e9c562c1)
(br 155
(k 6 9 0x6c962344aa24468d0512616c70513da0969b194d335599593596c3433466a7ad9c292d336d2988366c642a578525b696a84c59aa8d8ecb11)
(br 43
(k 7 11 0x5aa23050c92fa548f17a2562f65a8ba6a2499a3ea520a58889274b14aa93311411a252c348fc15922944d63288cc57aa121258882b64b19c86c963394b6c629b1d524524a2cf4958ee2498ae6c1d563e534a6a629d222b2a82d95648eac65623b4d5dc499062593e66b321a22488a32464accc61ad94a8a51318893186b65461aa9cc7562b9)
(k 8 13 0x2e48f962bd3243f99219a649fe3e324bd4e88f6c8689fd6216288af4aea8a99b25134d066d251e224be1b241a3d5a5cb042f9b2116a0b341fe3ab1958589fc828954369a6c97e66b318266895564cd26ab1cc9592c656364b15e858b0480b35452d26cd8e83312ca6aa3a274d95e9652671d6491b1b23652a4059b2b19a1925eda61282c7d4a1655059aaccac4d8cda69b33d2324f4958ea924244a922334ff1dc484155b6d1b295aa9731f20a1b24eaf52b33598b913d6caf4a0b244f63a2c71d46456c0549a0b366223e9116656ccc56a3e1aa48c16669309cc660a9eb658267))))
(br 187
(br 142
(k 8 13 0x544a2a629492d6a9829729c80891339a24d5315385acc60a25d314a97c368d55856a334912aeb5bc859b368a7304ae0d262453a2c496b5458b052e334c153a6c5aa629a8a34c6a24145c8bd2e52ea30da6a952b59690533466ac535abd0c122d52d6862e4b596a6b1b1824c5572c2a1b56a2344d5306fa668a9414beaa24fac4cdcb83585c9adaa60a5ece19a41583575386ad44cd2db4320cb30bca5ca8acd6266e5c12ad52f4c12cd2f67060966cdaba9ce64c44bad4809054eacc6a912b908cb36aea72f89d414334c1b06aea7048ac5aa274b160a5d3733)
(k 8 14 0x1a25729d9b330aca9d9b4519a14ecda293f27f491834327e60d5e0a9682d58266a9cb4ac42aea782aaa6ca8b419886c93153c1425daab10995383254f57c8899136589b69a29cb1988a72c33359b366b190a4d8d6b8c8d915ca758e8a5a4b51695ad843395345989310d1bdac7459b9692d468d165a2122a55960d611619fc659b451429895a689792a583052b229369b5cb6822c419d6619c915382756791398a74d92d58c6429ab38c95a2c53629d93059ac7c4aab246561a28585b3459ba5a0b380b34b6c145c8d12959a84852b361a304d182cdc2c6872da082cd9a3074d49c640a1b0accb6c25196688cacc9b3260ad91195992eb19ac6c8caaa4665a3661a25b590d59f880b465a97025e6ead13ad15ec2546405371196a9015acb44657a5ccd56329))
(br 177
(br 159
(k 6 10 0x10516219a5ab567b350cd6c83460ab1d085aac4a74c8ab8cd53d946ca7e23312d22024c5194354ecda296b2d1aa0f2d59e8d52d50958ca49e8b558901202a16aa6a1636d17d649aa955260b1f)
(br 152
(k 6 11 0x404be9630510561535b099929c8f12ad120ac9bec749ea5a1b26719aa7058b366b79162335b28f1724d54e2718268a5e32162c13343354f5718227aa766ad63b4321a3362337)
(br 166
(k 7 10 0x3356d4f4b08b53049ab36921b258b04bd23acd9ea3c9ea52324bd2946a9294063ab33389ea55014bd9c40562405aa1294f746d58e858cd5995849e9632920860d2483404284cda4a029b479053368b1f21211d5acf46a96ab194882da453ad65a3566b43)
(k 8 13 0x16b2d13958c7447d5b052ae2a49bac4418919ba760a529195f45894f675acf49c91db3861dab3d9483567b6d246024149eb556527b29173396c85866acd1068eaf43366a808bd2c2cd8e945898f88fc14334bd6ca5296c449aa5a94c366e3552d4344f5b253c449493d6ac746c8ad272b34191113b0d112ad9bc158225b11435052524f53580a1ad525a9ad954b851b22533736572689296490925b1113d94b54808a796a53415288cac49e92986b646c906388ce4366ead2e42d65a8e8a0a94b59ea9d820c1be905a8860df5514da3cb0858a82d1304bd9ee5c8e86aa3b0133d9c9aa0a254c18e880d9480c74ce47423b356697a2353c7c809014d5628f8a74d65a4f4b194cdd662525263a25b675ab544f65225459e53376aaf48eab246c54a1b294767a82b048c90d4652d80a3e16ab194b452f69))))
(br 77
(br 75
(k 6 8 0x10d2022252a25b1d588589b4a95ab549ea0a25572245052556a27b294b5051012569a256631d58b448490d26311ba85d2c69213182c443560a58c66661c440a9c2a60a5acf438ac63ac1)
(br 83
(k 6 8 0x5061a4c63a9523e4f82fcc63b05162b90b5475622d50d4749f9e84296b1d23a5f23a9893a47d5b5182b04469056094a23e8cd04b14766225741234a510d466822d5338ecc52acd)
(br 51
(k 7 12 0x1b24254a466634114d4fcdad52631d1aa4f4f22aa7f8292b4b49ba5b052324667a8fcd488a3f6520284919b088f1e52b4fe3741202152569fc6d2463f1d66acc9e89cc641b633838f888a3a3548d8cc166608d8cc15b214b3d2328e93398c153ac108cc158247482b05419891f23686d054ac921a095a630d88b652ab9)
(k 8 14 0x514a194d58c145899a305aa162d594c2494a5646d4a404b5b488960866c044ab6460a246ca3d1a4153f110cd95a5a998c150cc188db3cadb21833d94a630d112989376084e893311b43363a811aa891386d112c910526b0480848b3632336660e6d595ac67e474d111d66a0566364b11122260a5892458d453e10158b44cd172891194756282896a132b66acc1669d66957a8cc4fe01fe3b516a96ab1092306a3050d92c49a2c66e1bca0a3a6d80b351e4347f21a9d0d52d5669f91d98c04328912345d5986cc649fa63015acf42d48d8c846992898f88e992890bb0d4ec1459a7e988989ac1f986021753a44a54be47))))
(br 207
(br 47
(k 8 12 0x4f46cc648ea9cb922250602142d5213419485e8955ca245065625602b3238c116b014752e2d56520a9494986d046099a5e889306571d53da4968b9415018d8a2cd61a2e4c1202c19014f48093a9595acc8e23abd941476565c91d5eaccb290da0a94416824f5058eb054e182a2c7c2dab4c767a8292a9be0c5e973434be149e901434515931927a829a6ca2af0d2aea2c668255cb94ad430aba759b332f6999829719a4144c93acdab88296ac19ea9e3b31)
(k 8 12 0x669823fc346b04fb66222aa99b661ab319233505608c128647ed6cd988910cd588cd4ecc5a24ac6ca031b4cd6620a365722d49d6899b310912359ab33f91c58a7a4749d2828eaf48b668a0c344cd0a58c7447d5a5663305141476aa4756a2328ed0e0b3d608c91b3311624748b82b051216b96a3f4152886af45890143519a093d8eb3488a3a82b0566a720a3546ad65058c882b063a8897b233431837913a5ae5b45be95d12d466876923e4768785b38954146ca9d1697))
(br 89
(k 8 14 0xd914f050beb51195e94e22ccd8e83fc6eb3851a28c91d3048eb45224f48fb64b15e94e566574d19a435b296a733110113a6cc64be20361467360cd8d8acad2cdbf9594f4ce3349eb054f7b1624267b879590519b45474546f7a1165a2b0f318f9053346d2d427e6284c448289d29d9b4519ac393db5cae7fbb15994931a29514f5599c9299b9054e491272a70cd53cfed61c49519a3646f3711c4888ca54f20f2d92453a678d8d914e6ce353f2323563ab10a7c384351166e1467356f73d1b294abe222cd2d6f7599593c4fd9a9693f4b5458286aa536188896d145aa8ab9cfca2a5b2b8c896ad466ae6a6d149ecae3b67)
(k 8 13 0xcd15c6099c808c9224fe16256cdc38a02894c5a24c572470cd1c9429e882b64b52e333608b1415123348fd054aa713a6497a274b4af5121645ec345ac6d1f5282563e82a7b1d12d5ed06621224e912bd5090d112a31b24491d98a55724d50d26b1947c8c899b061b4116a9ec754e5f182304ce304589a2146ad808b11a2894a9bc8e19c8ca44c913a47e02b512b4cc4e99d7aa125a5a91f44ae4be3342d742335331928b1f1755a9194a68b6b0ae4ccac98935416322cacd414baa8b6786ccd4f3f17a4dd8223a4ea5432a6e212d54153f3892ab11114151db3905254beb568933364449b2a311947db29508b8ca3ab15c919266ad2e456a1a47e0a4cd118eb054e97)))))))
(br 79
(br 142
(br 153
(k 7 12 0x20a315472d2a453d34649515ecc46294e29d0512694ac536c10794b482aeab0d44586a34d44951093a8af4baaa2c9988aed442d30da8db45c93b3109b466da0f2baa4c49a6e634b4141c4a7949524a536b160ddc4b58a53ca88f2d7c18954143c8c58292d0608360ab46b94682962c549a5c5dcbbafa5dea34fc195126c6a8c53560a58d3d26b3)
(k 8 12 0x9cd844b96696c149aa54548c122426b69535af61a496b0b3b4a9b39a7ac40976baf6d2525390c5b6a9369608c11828fd194d0eabeda4599828f58c6171a18a59d25636ba7cf4828b5292584d5c2ce529588c0c6d3917d9ce167a16a51cb460cf69a4b44ece42c6a29cdec6497aa30b996a72b59884e9623aad44a5825196aad25a94a0a5367ac52e52f431821314adf5ae224a8cc5460962c5365ad462f4b1a6a249692d5acc4539492d25aa9e7a1367108f4f5aa628855ad24a758b044e2c43047f58d3c9492a9e88f58a6d672b))
(br 141
(br 88
(k 7 11 0x26e4b966a48d750d3726c59cad8b3502ce6b37142955ecf44b6ee47a9e4d43aa6dae0b5bb9af350e216ca15ccb52f190c596c049e85957c9b9b55a53ca7a4d661d48ca6c952856a167491c49513f5acd42d6932d0ad9fcada4702524a6ce49152cdd8b05)
(k 8 14 0xc1948b9304662529741b5c62912315829b1099a8975a89d106c55e85aca4c560cf4355726496a405354b65214217ad55ccd5b21825ab5c2e5b30d4b6b2274d9112a117ab31b2c1202167193a942b59e9e45a89cb05662cc2b5825acf53a24432909b6ab49c8834b9376087120c26d277d2935159e04ad89e9c55b9acfc6c90922c3fa7445b044132853d165326ea7acd22a562c14868529725eaa250d154d0c550cf6222d49d14ac58288ca8450cf41433d88b545a8d74e89162c16724346097b3d059d66a2a68a19ec46562d4b917a5cacc82a942d4b925dae9d126598e69584257b3735e7a2cca54db166a95))
(br 136
(k 8 13 0xb31265c9ab4b4f5392d2aeac2ad82e61a79ac8c52f46097a6c8a15a9e67a35d4729051a2563ad95928eaa34cbd16aa79ecb46c982648a2a9e0a4f45ccb56a2cca32969e9468b15253a857b310b3b19611513061a9ba58b51d4a19e8bb9ae7554546434608b4c3451a97455e9d45a97aa1988a28989d4a15aa6c4c6b2829859ed8c9ea025c8bba9e6ba4cea52d054f5435b96cdc225825c96a358c617b694fc26e7e458b92cea254c344fd4d518c11ad4f2dac8599835d4b453e7cae9492567ed70c531a6e7b2b0a7bb8599732d5194926e9b26e605aab38281e536314b95b462972bd5192b751310a362db65b590a76098b053a8a5ab3290b6b053682ab32da88bbab27916649a5462c154333)
(br 134
(k 8 14 0x970b94bda45dc53d346b94f6b6ca0a5ae7b3f1b260cc429d8214ec1a1946586973314e5ead61015c93f62a5c7907353d8aa39a9492929d0c5266a7b4b060b2d19252d3d4e8c150d6b5385ccc4a514f51a7ab39acacaca8215a608c16aa4c99dd54d5aeee20ec626e53b14b90a762b05363544b8d5608a148af41ab63566d2c59e899a0c97294b1acc389aab914e419855553158ea24ad16c1116c91ae488976c86aaa4d95c8a564d64969226c93160cf4f2262ad14ac52b2b9062cb52e6b9cd4729)
(k 8 15 0xaab0460b540976acdc4d66eb09cd464b44b96735589615096956c4b96735295459eaf44197a4b9829f8974d44baf67a0399c52eb091377112073374bb5d462942bb6d569373750c52c8514a59dfe6ea193695cd456e6e53cf562c50b4ac7291477d968971166aafa3552f394c60a4e52d25b6f27296b546096a2c6bd96ca67aac92d4d44255d9adf4bbad2a6ad64e5720b550cd5aa2d46ba8e5b4b25b5918a6a9aea68628c5be9ab6b9acf4bfa8a58d5bb0945988b1df4c08b5b1b5673059f8aaa8ad528b412da5194f589452d66228caea5ab159cd656305314e4968b36aa8d590c16ac14252c1cb5624b6b213ac182df4589312bb7726e96ac8c514f4eb060a7512e82a7e52c50e52b196a866719)))))
(br 83
(br 77
(k 6 11 0xcd314b54dc4b51d525832919a6281e63ac5295830d266328734466e0d246c6420b574f439cccabc45831d86a542d65211d98b2455d338eb061aa910512b1d6088eb058a81)
(br 107
(k 7 11 0x4f48d314c11455e8b14fcc162941146ad0f2892833d86ca44b58a3152d46862d948dad8a34f469d6e6e2266711182244852349cd2d3325258a5c58b058a4b494aca46a834b4f4b15ec64518ad2f51e948bd1624ab042f50a54e9412ac186d5e671d)
(br 57
(k 8 13 0x4cd455645857a62a1b291855e682a296216329b38b5314b1506b31918a60945ad8acc64891826999c4496af6b5c7c3366296860ab4cdab894dae3e30443512cd19a25ecebae955799c748689ccdc52a63458f90d0c14c98b1947ed64e45ea3259d6f5461b291924c59a334c930522263395ac76860b50ea282bda2b367e60c6433632448c134c442259a58494a258225c89d2c7667b30609a65a889412c5018f814186b36629cd5c9ccf4a2ad71f0cd988890cd2b61b5760cce3b9f)
(k 8 11 0x109263114744d4bd84860c75024744c63acd1829586ab44a61a0eac1968794c42561a94b04c98ea24518d3324c5a288125ac52f44758a5e8c13aafba518aa19484fcb362d2c315825e8c559b34314f22db3360a561b1923a4a91f47447652a3b084363a4752abd3051209992acd32d14629824b5332973f668c522cc14ac34608c525abd51ca6322032d22c4760a4051e476524c462c14cb610bd94a3e444d243501b2886b04bda093131447b063b3d11d5e899a524091f1d60a273e5f))))
(br 89
(br 167
(k 8 12 0x18553458da4c69494bdac6c9896290529ab4c7497588c4b1497b5862e26b7390cd628b14b8b1adcb4ba8c1a49094c6aa28ab3ad31dc48b0c745dd4d6acb4b69554ad17062736114d3fb5482c6c4e8828edaa8da5ed619b4518a7f626b71f21a3353d88941829052825f21a4f62389ada62314a2c3458d6e5b3719a414cd19a5ecc6224e48289d3052a66c4632414cd1832459a7f1226898a1aa4653abd4a99c3471a58a5e3b33)
(br 77
(k 7 15 0x792131f15b6d12a1b55a545098093c17c36a3c9e205228d236829294049184ac4425aa4365220ad121282b0637410a13a9353ca5a4163e5544e9825d23ecd11ba6860ca535bb8c54651bb491946db2999e47219a50a248d8722189679278ca414999e484ac296a324350546486a337752e36cd19a3c9198291f4ab068241412c99244953cb141460ac134836882b0460b351f1f18a4b53566c6e3a67)
(k 8 12 0x1010a70514241a8250522203832f65a183058fcf44062247e122d491123418db4486a3a11a4263ac53046aa228ed549bb460a971196ca028e916474a0a3ad123a8dd8424637193391d09ac6ccf194a858a67671629888dc666b1f1098da523551b4a5114492919b1168cdc9b906688576292d1230dac8c518b351aa59ce31d5886c8da5298b5923e4466e504bd1e48e9199aa4636cd18223a86b057a46d5a19b1b8ca54cf9706d3063e2024193548c64308da952f8570c535602b14b9512c51f21a80cb57b21a88d2c40562ac89aac6f6a5c6e6e47c4d63e814dc48c6c294660cd6aa2466c64b6792228e95a46e329533ecc6f77)))
(br 81
(k 8 13 0xd525b0d2a48ea3c968b1a68b1989fc6297a0bd68a948917a314bd399af0d9486aa948918ad788cdc86a7a449112265a344989131926223d131d588ab97c50993112631d5a86890950ca4129a5cfcbf1927a425a22225f5089f97e32914757a57232112d58e868b542b5228d1229aac511434285621ca1a88cb42ae6d4a563190d59692da68246bb29434d199c758a31435602a11626aaae96c643165b1d5a9191228e90946496c75a2435191aa755097c508d51cd5a688734b61a4b4d11aaa188cdd7a97)
(br 105
(k 8 13 0x8fcdc2a3318fa849ba5c2033d9b8bd3052ecdc6c3052f6b2222f48e9ad2f9f15a608b14b84de12809228eac4760a92b5126099c2f54256a5c15a58a3e4466ebd4b8ec244ce4b9525a8a926ead2d4799483396b1912aad8fa0c6f77131152c92366497a608c11828fc1c7cce4151d1412c6328eaf44eb052f4f1aa52a62222b53051e47454b24295aa9b8a994b04ce9b1625157a8884cab4a0962bd8c858aba6d2624bd5e3ad7)
(k 8 13 0x13d86ca5192528d47486a94445196a85491b29046cde530946454c744b66f3d35821a8ccce52466822763a8327a868a123623373caf4475524753f15296cdc153299b9ae7a21aa93c9372960ac1038b4468dd6cea8a6a5ad43544ad9fc9aa458a4b46d2f45ea749a98b298c86d15a215ab571a280cce3ab10892958a224a56491d41482ab4a50b16a851829b4a91522a61a88d458223a2492947511a8b051e2c488a9464cc4fe9b)))))))))
(br 175
(br 85
(br 155
(k 8 13 0x167564a8a1b551676c9013659b4d27e09d4db56a284cf4a88b33273f19a275aa95a28b2b369a53451566acc346aa9a86a544aa8ab96cc6c1830d1673d6cc8464cb32946c8c9a2a9f4d0cd5668ad51b26aa8b09122a2969516b30d8d95555cd92c53d90d045994256852a6cad4a961ac962365012b24f53a88a02b31665469b83958ad27aa50bd56ac643350b928644884a1526ad6095559864a4d4a554a5ac8af5a53f16e5c95aa55182c769449370d28cacac5aa42456a8cb14866a4e50d2722de1ad1084dd6c6bd0a927e1a4850d5992114b0d56b067b29)
(br 91
(k 7 12 0x14d669822129095c7f0c19ea76520d5335225a95c9e8b3669fe032b11247452c067a2437f27490a8a2124268ad5b4a24274892ba948e9025cb0653431778692128e3a136b313d53622a512254a26022bc9b1114a61a6a8ad8ea9a890cec11458c8c14dacd262cc47519668cd3067a3343363b4d4aa6d3b33)
(k 8 13 0x4fc5b67b2b0d95c8b96097a26d4f6accc242b3998bd13ac14ad439ec746693a4e4acccd3d8c90150d338e8d990d0486860a6c5ea1a939093f183439eca494911243410d55165288a3a89b4858ada808ff2b2424855d8e880a7a44c752743a685c9930d2b2336ca499451ab5999c44999aa4ce1b419f91d09d4054a5253d224b111301a6cac94a428e8d5475264a493528d51931d44d0c9593d11e35c36524256b21b1b9acff0e4a420286a3b97486862030d0c986d051d99d9c4866a29b1d99d3eee8726a4d4b1a891d0d929569cbd8e7a2733d4ae7e26a8ecf686476662c48c9273f0939ed0c3654d159a094186a233f23ccd0f57)))
(br 91
(br 153
(br 96
(k 8 12 0x4a44f92b1d2248c93d466222db0d948c5232b1112952db3d2c28ca7b6927b4d8ea4c12b1d6281e49565d130d5848ec652624d192a2a6a52535438eb142563ab91bddc4748e9c4ee5c84de0a9121a5ca5488a0a3165289419194f495232464798691d94b1526af2aa555396a9814e8934de422da954846a9624eaef19a093d29a5361a66e04a6a7aa50f2272d58ca4c46495c094a9d88883254256ce576de9316d584a5dbd26810429e43490b671225a8f2b13d8bba9b6d06d4196b675bd26d51024a9558ca720ce956496a9d2969093ab98e90d314b95642d63b212c6529b)
(br 89
(k 7 14 0x14d344a90b0c759a4a51d4055375129ad8a32c529b0d444148ed349b9a321086a563acd3c8b94e45850d3cb349490d5664337a8929252575458eddc28e524f5058ed342520e280d75294e4f27b24e3a51632d5037c751259c798cb353a9b)
(k 8 14 0x26e5cc844394390b02a2ca44a6a210ebd5768b113362036159d26254cd31454b545210e4b10ab79929356929514203616695294d450251599aec743163a27b1d6a89ec768b051112524b4190528a6061b292a29e8d54152212b454f57b11498a2dd4436535113a9085594a1c436522e494a6ac590abcf75b18a4353d2c63a4346ab15379482561b210956bc748692990b14b15790d4753a2745753b2913a438d1578c594c4449a022029d5fdaa126956687912a9d5dc404eeaf629395d466d444996280abda31d0792558a0eec594c84f62ef291454899a28c3349d4d90e7b24d2a26c3d8ee6ba1e031d094d15224a53b110a3628795552a146c5556532144d344d43366f4d88856c9f82cdcb920a5cac642286aab14a2c44ae8832a55e4ec3652a5)))
(br 155
(k 8 12 0x20c88a8a7b26a1835182d8c5860b3914d4a852d1452d359a2bb591222968acda0c045460a9aac45199a5a466d36026267a14659e0cc191b5990d6b9fe6a2d301a0caca89510bd64a72aad6e8a27d899e96516d2b5af5b8282b2934dacc568b9b2a7aa59a8a8c14a8a7b3558c849e94628d5d86848a9462da46094a2f53e2f6833d13a4489b52a8c68a7a9aac612555650d157afea1a9459ab45654950efec50b3166adaa842982afbfa4c528c5b6cf4598b152cd64329)
(br 161
(k 8 13 0x505291018d88321a8d92e52a527a20c90ae652c1182909012e462a0c52a8e5218295a433d23aa085aad33d3c89f04335d06524b929536899093d58ca49611d908f22948e9aa7962ca5010b4a9b3d2c652d3252a3b5dbc514514b5438d1434c590a0d499491d21b219e8808c552642a28869aa6ba0c86dfd01b4ca51216a58541aba7255c6ace63290cf45e949465aa5fc9edb5496292123b1b205372960a4ca2a724e63614a5ca8b354f642484d712186b6e315ae8b17f17ad790a8a15586c842463227cbd90d151235d82931aa868a2cf4a09628790dae535b)
(k 8 14 0x524b6cd551172a4ca4324b19a8a6c044d55ec59c8872ee56673350ad346734594d6c406d20cd62e16aa4a45c98a222ab912c52c6d259c76961671d2425b6bb2923b699e9612436b20369a095d091ae99b6313d4066aa095d2d52194a94ae89ece4cdb1866a7b352969eca4b127b0152840ca480d04ae96294a92a0c753d44da44f4b14a9294f6922c56922cb4d8c465678780d34ae2cb29504948d75258b1d2533d062ca67a9a8bfca433603410b6b16533d0b194cd6d2a52ba6691bb48c51bacc2328eca51bb193d022eb2c586a549ea53496b91d2c42d693292036743d34ff2b))))
(br 155
(br 144
(k 8 14 0x2cac10bd5995560b64a496923575596a2c5504444ad6097a566a23a856af42a2ad428ad52b0456b252621242b05b250c5a6b35162ca456caddb4a7af58b450b114b6d4e65230484af4294c13aaa2c588cf44358210d4d95ac199962525552675d15a332bad695d4e54a5d4ad576aa7509bcb95a2aac1aed458b0516246cbd4f58a2b424d5ad92522f4aeab4eac515ab88c588cf54a364a79225455e8db156735)
(k 8 13 0xd521a4366ad913f294c0b550d888ad26cc59a90d28a3661b1113662cd6b2951824d45509d365395994d4e583812733f2b6a562c1413f9c94ac5828c54166ab11513661a304aaa7e3a942c509fb16b35117b099e84ec36822a28db651140488a1a7f2228da943661a80d366b2b169549b24d5599e864a6ad72a2af5186cc34556eeb68a8c36b2a34f6222f44d4a55e9391f58b3d17a27a9f9ec49a22890eea562a8c14ac59a935272c59eac61329))
(br 67
(k 8 11 0x13d4053913d424809b30dadca423a9d9e89d2245714a2e4f67f94cac5ea0a949214772616244c86b7432523c93a9f89f93a41ae4bd44880a7b114354b33044c64acca67ec192919220d7a4484e9632b3dd343da1a4a50126a94c35056487b5ecfcd64f509202325b30d0d99aa53190b9868898c8b914ad9226434306aab335416724e65280c6eb78727e8ea362c64221b4360c6b2428dd6e5223217329436439b2324de0c4357226a50d6e325363a3b9ee6777)
(br 59
(k 8 12 0x9aca53d13d609d4b4a3a304b16a9294f460d449b49129366d2711421d4d344982528a33da549ea021ab3d40672506561e4629358cac40f7195a992a394cfcb7926162c511260c66525145ab063a47545060e4c499d58b2990d0c8ea1a21a48652af27488cfc4a9068921aa5628b6a7a4ac34275062b49d2544ad05271d60ccc948a55c66a1462333558ca67e3044365290921ade6c528a326a8eac65236456a1a62ca64293a188ea4c4a9427b09520c9d9a89fa760a414b18e95190841c651d2872123ab194b141263149256ea3218690d275298eb066777)
(br 153
(k 7 12 0x1291427928a3161a26d2b2b652af2521263a9d162519759493d8693d88cfcac91d648fe31536484124d63c92d06464314bd90c4454a432903caab7f4a64254c7526891aa8691d3892a3147556c868c51d47918ab14863a712daa090d2763a954990d4f5412da4e86292b0d29ea5a7ad5275271d21a8c8f2ac8c590ca506c115a5ca7a24251ca61a4f44367a79254869359ea8e22a5)
(k 8 12 0x283390b15e93d31512608a297a912249eb06332928a9e82d563294f5831d28a0ea44d15b25b51d5167a22452cf445962c51625158b9b041cf57a1c4a32c58a9394c842c6029e9014f6721d4c54d48cab6a4a033d21a436b22d67a7915b9a8c59e849cd632b12128c91a07d3dc656a2d30d4d592465415ca8e533f21a5267a4f62243682484b90b944da63a222951499e93d88e84868959e8b91ab492229544da4aca429e916252c5356924352b4d29a254c5ac9119ecfcd63074925486a233f0b9459a6890a388a94ae4f51d22286a942758a13d4eb16924ad34ff2b)))))))
(br 181
(br 91
(br 171
(k 7 12 0x1834d1ec56a74356c6594d5aacf43060a525516696f4e94b5c859b34c118a60a74608c1a8a92d59e89e92aab354a5ae6731d177598c93052633456c1453a931d5591d4e5aa1829cc757341192668b6a32cd55921315724e49c959a8c04292cd59c75ab3513d53a3e29d1f14f672de2f2b4e34b15383faae3f3dc58274fe2c54f3d6b856a633db195121b3d13d6bac79713d35e1aa7202a88d5b1c7e6b2b)
(k 8 15 0x2f731ac9394b69a870d59ea8294a6a4d6b24f46acd45a67b1d172474f6871213dabeab9727a8e97b0b3a8e4e8228339129c6a4351a6d9c11c96498d520a416d39f41894a3ac520aa123ab90c53da4c2e6822e63a8357896d9418a6aa0e7a3065b290c1629695c82f652972529ca446a9fd6615248acc3f922b492cf63449320d694382e4da48a2441a4c5c9ed5f1d2da3251d3d88e5a5062da475727b20d5f41cb9390a79eca4355062ff2957e148e8d5b684e58b6d24c94a0d5f4db3d2c4992d418a4aead52f480cb464c148290544a4c9caea96a0a83cf84b59b41169a0c149692da0a0a93c5890b145aa732d172b2a52a0a0c43906935784e65b290d59c921a8d06ce4c54128280aab2d54424e82505924d57294c86ef5b))
(br 171
(k 7 14 0x334b1046af67a26260cf63a5444748eaf61b3d9aa9c828c9a088f2125a9226c93a44a0d5a42498cd44d59305509355c9214f45e97254643351199a96f988cd649831d26a41c154e0c14c54156c15352925c94d5ddaa2e5831d4bc7c19b1912f3508923d5a11d924bc163e1054d63e9ec6495a629ec454f3f)
(br 159
(k 8 14 0x404913644065a94a4c335b24f652244d982c7c968be6dc66a625890da1a3c9493e47c3886ca52db3886ca4568b5336032d232a782d6032d25b4f3592926a5ac04bf770be4451b47e1d264046acd43456d52593051354159219aad15ad9244d6274764d50540482866cb535808ef362025cd844056a488eec7770d98ca823260b678fa1c4656294856ca5b2272b3182ad498911724152aad8fa5ca4a5a9a89890ec98292d28b4119a4ccd410ec98fa7b058c8a6cd42b4c943ca44b66b45252918684fe2c66a023067b6310d5c891669015949f64a1e22a7)
(k 8 12 0x12112da0a949e93ac10bd3071657d342a3318ea6a163012a31da68326724770f4db3a1c9aa3a29b41476ce2832125a4b66a8ee9ce62945463ac943a9c6c8a0b665624282a3b8511d9c921366eb4d8faee4ac8fd048fc145892d4e6026c890dd5398fd344b48ecc597242a89924b602113018ea4e362f4b92ea1b521366626b13a3b11d98a5a4866a838fddd0e5050504ac7562354c12572f3d151589216c8d149d0c5f4b4d450e6154db3848d54b4a5b1dbbc7d2f4f))))
(br 171
(br 153
(k 8 13 0x47c4c6971d1566aad44c63b5d0933161a2631d5cc8447c98d0e3a2871d6891db094116a297432ad9a584a92d5ab1d0898e90d475a2b0b245361a6ab5cf375232406221af318e89ac7ca6c748fa338d0c94d919475477566935414a4a6311262a6931586831daea745cc9d2e76da6919a0827536c982961173412c2506326b972331123149d2e63250caedb5314d9196bd2e3ac126a3460a2e4a0c36422e62231498a5486a9cb69aa6b716354ab335a24d464ad3a3b0dd4b99a24c50d34572434a755c84b6a62314b168c163b51)
(k 8 14 0x344ad5d56309d2ad6364d44569625153a3250f4d192b0d645a692274cd5d6a31d11d668cda891917a62c850513629da6b191d0cdb0e06a281a29192c4568632a44ca93516495162c142ce322ce3acd4e93114a599264c5054653acd559192c55915562c85722c4b95642b559a28ad66c645259b1d6acd4568c18e864a74ab668cd0a8d559aab2e6423248eaf42cd5a232952b556cd2328eb566b4126210d5bcb7b3603318ea4343))
(br 143
(k 8 13 0xb10c52b6ab2116aac92d588af325595446499a56d5643352b2ba8b3b0a42515694269a15548d4466d15096a9514866b4116fa695a2a23468b4d64975514b0deeaa334c51495658b351493468b65b1c14ba975a8a92ac8ad173344f6c9a68cd2a2ad202668cd96d84668ad82a434da084eac4cd12d5899ad5097166cdb0d14b6b22b098b354ad322d11aa68adb7512e156b33059a58d86cf5128a6a9622ad9a41575b7d363a54433682a8d84566034d9accc568f2aa8b128aa8d66025564240417a6ad16c65d6aa4b6028712d80ac4969356485ed14ad18a6895b7f536ab219494d21d514b4b0b0628ad155526cd04eb54405a2aab368b19093569923369b21a09635fc6add4a0a6f671aa871a629d064594558483438cc2b44ba456645e0c2d58aaa94511b22642a297c4ea36876487d26a9b962a2d349d489ee0b5b)
(br 148
(k 8 12 0xd54cd753242cd67325137f2d21137f50d23551422aad53253711091aa98b0906ab5d222c6808aa5849b4bb56222bc6a8c52aa6bb5512b0a4613592a24e9519a897274688ea56d063455e4dd54a6ab6d7969554d4aacb59710135da25e880a5d8a9329e12a30ad9a94d28e5ab10a596a6a648d12bab48bd64a2424d5ead0a74493649862a242c58a9b4f95156cb426d8a56cd6fe15e69c44bfa86a709f2049744af426c4babd3ead0a3448934195e6b826cd7bfd2c5d5066bd6cf6614ad1125c98a56abc56a6d3f2d109628b356cd6ab21)
(k 8 13 0x564b4cd4169a8ab75535d46668c520a9b0a551b5e6625c9d2d2a2ad4a8a9a54b360228d59136cd182a6a96968c9828aca9a9b3259b3398c4426cc93552a53448acc3d9269b668aed64152d12968a20d22cda095b13ab6d94a2d44405a34d15ba2ac6cd29ab2ac7052ca60c66d9482d6ec73562884d04a8c15631b026ea24b572a4c4541538b4d4428ea32d19232551bf965b8d142d3511735b96d5425ea2aa8cb9a35114664889b88cdaad6eb22a299dfd55b2c14a297faa95515a97a88c92aab8e14adadcd58a525412b6a8cd56321))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x210008000000000000000000000000000, 0xa88e02820a2000000000000000000000000) :=
  (br 123
(br 100
(k 8 15 0x14714b3e93aa6c445356e2a2a397c7c97a771b23e52c2c260dde663067eab1563067f5f51e322d53b1194e8a744aae621f4bcd24a588951c7c17e8f1914f5583fa32892329d53cc50e11238d4451c7c4be3f4928aa38b1aad1f9f85593e53d455999c64a5a32536a33148c7450e768f87d47e3a4bc23543152be9a89fa1c6ca18a12362345aa87d0bf3eaa497c7c27ca94d6771b0bf9d90e3f97b2d66b1d98a9497885959318e963525414fc2a31d2ce50d66ef330a199d7e324cc4ceb35f51ca2961af88ca87452873b9693b98c6c4ee631d1439dc553e4ad1547c8ea3eaf9fd19438968852747d99c644b8a3cce33450fa59c51ec27d958878fc748fa3652d2b29697c6d0e27ea9a5f1d55cc56eb9)
(br 96
(k 8 12 0x286938cd1c1334dd568a8b72ae4a7d099d7cab8ccf5735908d43850cbc2355f1555d3c9f8b92929503ea4c5f5bafc97abe57d539e83eda499a6d72aba593f2ce2ce674b14995897244f76b29659e7f5f16b0b39ed7e662e429cfa5cd8c17e7dc58b94cecf7709b20f165facf5f9faac26ece5990e49d1e331d1224d446d55415f849d5c9126f110a953c6d42136a74756a4dc50a34a09229b25e4dd4229e9ba6e4b1127a5cc75573b)
(br 95
(k 8 11 0xa5c952b2be41c6c406be8894b12920ebf1b5cd148ca9652ea7310bd4b65612283a5c74a6a521234b8e8a896f1f14f474b18fa2ea64b458c94296ae52d55a7cd49ea224f63b512929292253c9adbd1552d0e769317a525415c9352dc8c96e57d9d4f8e91105cc957ba7a8b5f9b93109125aa2906a38cae424a812a7315192514b57e4aa6adca6a4a8d48c767e15f4094a2951a284af9ac5454a6a4c5224dd3152c444689ea62a59ac7676ab)
(k 8 13 0x96dad1d4ec8b2b245a0c4ca2aa128e57e5a4191950a1c8294210e4fcb447e7a28a8aa7c8da1e5aa116925ea19692da0aad7212d0a3a6d734514229452a829b9bced3f1b47d6ad51672662869f21ebf5951e320891f556a393357c49d1e8b195791b528a388527f5f51d2319091a68b1aca3455a7e4be3e07d37e2d2f4ec57ace59d1e5614a61d4b49a644bd6654d1e919ed463a11aad16e11f439172d50ae5aa0912b4ff3d1374593f3d8a5cdc1bce252e6e599e68f1904fd7e4a2964590e4b527478ca344648ccdc7b4fa85aebd))))
(br 157
(br 85
(br 155
(br 87
(k 8 14 0x60a6ca917f1917a1657260c4492a428cd64aca2252a5c92ab24a51525252c96f250d74ae8acc864b3105a95c9e9425c64b598c850a95258a892a2a8988d8c529aa504d1182d524a2ba82b58c9593744c4aeb5908b52229aae45ab062b0114a374bd1122f69f2d4c62217aa930444d14a79ba52c25059282d5828d16ad38ad54374955c96a5e9afaf8a9978bd0b1285a26084ac457b19183353793508e7d5544657a2f45e9bebfaf518c106b5c96b5f4bcac3e87dc08751f6aa25eb29a8bcaaa9ab556a2aa19cd698c457a9f)
(br 82
(k 8 13 0x82a5a890aeaf95f448571934f2d60b250c94b54232536698b334c609725469e1f56ba12b8d31a6572654e2fd092742b4fa2f53d204ad59d449e8c1aaa349ecd6ae5544f6be7d13d2febeb39290515a64afc5fdec5fd944895a8094964a24808c9404f22354682ad687150d34d4b216f9ed7d35809922fc2e54622a575fcad31bd82ccbfafcb4366bebd12d59875405724c57a571a64552da8a9d12545350c9b692db4e9cb6983a8cbcaca7a4d57e173594bd7e9f11)
(br 92
(k 8 14 0x909464a97f151832511927b5f25a4717e45469d16da5167a96e2480890e05554896d4fa5daa484a8a1268cf52d17e96851a16a3556e828eaa472aaa2aa2555512162b8915f96aa26b4c57b11115ae895465439692da2945afa92122a75f8bd57545a08a325a5892a9725ea7688a09435fc544d9a6a097f11aab246e9254f6322f4a8b02dd16b19286c3b02604d13026892e322cca155623b72b951304a898319af919a4d64d0a965892b2b899304a95f8848faa1b5454aff5a2d52b06ed452da7b54bf12da7aba354ae2a57f812689e97e519bb11aa89ea424b47d51a7c909465f982ad24251ad65335)
(k 8 12 0x121414326424e92169869c851136c946e9a21269aab57e274ad6094526250a863c9a26d57d9215a2a5babf162d10d16a94f56b04a2a0a1632136959afb24fa102acb44b11aa24a8d2a6aa94afca7b042a4da2b325456bec948c2488a6a13f1128381555ba56490cd4556b29a93156682d35a82b52e7912256c148c90553919acad45a95ab16892d25b052125c5094b952dd10990ab44b6ceac84fb543c92a3449f6ac565f5f0d18c8dd88d25922b26b0fb651924bf02aad3cbb94f9797c2467a1ae92970a79796268a7426b3d8a86d90ab4506325752d2b492a9d2990ad5829b))))
(br 171
(br 82
(k 8 15 0x4d49ad0c6992a9797f254f44965e9e88d26a849fd7f5526222b55252ad9e90b17f4392d049e8bd4c53d94898b246eb1636a673992c148aa86988a92fe4a22b4f4cd292c61466a97f55ae95582c94aa9b258e0a416534324a88cc52241451d7494a2b434c67224a6a97abf34c446a284b76565727a18d5a051b74ada18953ec944452a0bead51cac2b54688cc592324a7a55724156a972da9a9052be7d5f854ce51e1f4a90f260a44ad3244e98264ce716304c92b42fe722355a8f10b34f1755a78a1151a7a528ad549996392a52ad9e93d10530440a0abf488712e34f2255a649159cc949e8bd48a7241484afd5b29a19251523266b119895117b0b17a649095f9b4698dd5e97e5727a8aa6a456ca4569e304d39cda444509d093a4967227a3064abf47d7e5687)
(br 92
(k 8 12 0xa79fc98c45352628c9313f91926363ac853eab254653188a4434eb2556223754f2d66a22b5922b1122a5a9bb35c4a632b0b1dfc92a2297a2b4f6aa7c909095f8f625ec94fa9cb1902356221a6dd1ba16b253750235622919593513db1a2b114f8d512a909f46ad748495190b7592485151558596548687252421f59260cd55a970a2b4d7a256d358dba5691513e4895a45703511359597a6ab4c9a2a31930492a63092828cc55a22832513e56cd652455190bf42c958a9ba8124a978a2b4d515e9516ea2b1109eb695a6ecd6aa87)
(k 8 13 0x15164c1427abd376a319444192b193b05a1911485a725166095d6552dd5f846a45436094324a6eb4cb11ba495434a93150d5a12a56abf254ad213eb249093a2732556b052e21669b7492a621927f5fc149ea6341027f5392ab4dd648aaab5827d049aa246afe2a2fdba3260a9153882ab44d55a4acda496bec92966893a56b044099241498d566a2543260a2b66b253774232494aaa608f2ad0dda19154959377ba8273353255b253744d64b77afafd0f09)))
(br 83
(br 159
(k 7 12 0xd34d5625f8d3a492f2feab1d12a979355fc54648588b997b253669a6a41653310914244896ab94090916ab90e35134d92254bf4bd4b2b0b58292f60905aaa622fd1a5fcb130497a0ac920aa56995517f059ac942d60a5f8ac962d11054e8b14156ac930536324b12fc8d48860afd7319)
(br 151
(k 8 16 0xb549490c1440951888716487123458a725ab4c81183110e2c94888d18227592d343c746e85993d0a1b3512c70b3d860c2c9c992d343a9408156d3d8234c69d3c894296ab9159294d35a8d35c83e8b5a1cb414aa4ab6874116a8ed55821ec96c14366eb1512da9931c0c842df9bc58c12750f1d64a6c374d12f63a244b55c890cc5364e45ca7b15485a648464c74324858a880b2643af0b990a3ab3a18456c7a12642d5a2608b9649ee17671a28894a5c815a5acb5827d20b314d8c9256b1a9430b69c3ac7af8592b698b4a0ad11639ea56a527a959f49eacc90cc6a3a71512a3558e9558a8bd1b2a2846d445ad16ab1d1025a4b964c845c9262d29b2e592234b92254f2d54b15a18636a2546ab1d486623049d2d2aad3caa95da7db48a97e609723052658d4a0b552da4b964d0e4b77)
(br 187
(k 7 10 0x16f5459298c1535272a8951c38c92966259ed21318297f51576ab1d2d69c8d155480973214d687150a6c8575a19096e9432fc4da625bd65a1b24326124ea95358290526abfafeaa2428297f435b68325)
(k 8 14 0x16d5897f1d21290cf4b68aca435d69c944251e27509469815be625467a193095b452acab7b4d3db4c149890e528875c8c92e52b23c4393779172a1b69212fca131a4756b2b9a8bf2432b15b3d24331a8cb45a58322a9ca424bb6f8b8592545505485a64052ba8d0496a7a192912e6421b2b52f498b260a5f85cc0555105aab2484a0a2d4bd375059094326e5bb72122fcb15c96d25a6ed46222a27b6494b2bc78b942484a3a930912e6162f4d9a8c4448915212429c686575314ae162fd1aa52b91d1930523ad9064a6db2294c9568c98296c44460962818e8d920602474815690caa8c9568d39883b1824340cad0e2045cc4426c9e0acc64952124b05338b53db253f8723a80a564d85cc85a64c52b85864a6c90a2ab90ad2965a8acaf1e173212daa1c74a1cb44465a294858a88d8ecad0f67))))
(br 67
(br 167
(br 187
(k 8 13 0x101302a6b7464c1482cd46886097b392bec90f252e2cfa57464a7305506622d36f596862953517ab2c1432535c1acb09aac94488b9305a61a2dd5a46cd5526545692db5f274bd263052a2287259c882d0e12d11052f6a22b4c14d8bd69d55925b45ed44d327343202546624e687c52021735134e624e686c9528d32875f5566b1d0c9a88c94d69a9c8aa9a7692d38b484af951aac7535a18296874117e64d7c1fc8d5fd564b15)
(br 179
(k 7 11 0xa1ab4d596a0a30457a4c9990157d651e5b5013cc84aa9552575f2a65a2749b2568d6e9554052b6ac449590197a72184c12aa3dcbd722355f579011a6af12d528d342c8daaae50a2aab950d371522aaa94a3045ccc5361fc8acf52b13a95b26be3647f3444eafc96a94809052457b6893952b26871d)
(br 149
(k 6 10 0x6e898afeab0b0912a92e8d1aaa9302aa92d688ad0a9c09a2aab757227582810f2424aac75a642552c90c9368c12a4468aeaf5f88ace450d511ba81c5da65ea5)
(br 79
(k 5 7 0x90cc4aaa3a1bb1d9ea63110aac45aab91059884f1b2118f69b3c91d1e48eb4c88aa6aac9)
(br 219
(k 7 10 0x139474c12dab2ac48e95a0b6a5649f41b3598ad5424aa55687d8e9154b449a231daacf442c88a7351c592d508c1326ab011922eb553262a5650b406720c9b4c565e1925ec565a173014e4c0b264255481151bd9b2a52a2aab263b43)
(br 51
(k 7 11 0x2847d1421bb439c992376022d3391930126e045f8a8b255a2b68609b8eb24fa4054279152405392b5822b44c55f3908d88c757a8f202b2af66c926409921aaa925e8d8885c9926d2be2a2f7111b269b263b55)
(k 8 15 0xa920ad3b49b35512169cc4365011b35546953112aa80a63390e28097a5c8324b2849bad90f87957cb7430186b282b47693664a9890125a36d0ca1a036d90e049289bb68649b51da18d52f4c169d342a6422a4da234a92d9f41f582305360da5eb051a5488d1c414b09a19362f51ac127492a1288aa43e213430f24ea6c5c97a8d1023c93ad32797c2d2d3928c949511c59115b42e54a8aa42d32424256f5b62b433684e5375117a68992b6aab4309318281d089b2e592d38e93117a5cc94908a546db55134d5faf23a8892514b0113a545ab39042c947140ab43e90288c75822b53907d6987d88c757a214a923a568625497d7243)))))))
(br 175
(k 8 14 0x2032d07996cac96a52296570b28625b554f469c071a524b2c04af292aaaf623901b2ae50a4b5394f5371511564915305723546a9e5494555f190954e9724ad195e939608a52748a97a4aa35195f8a52752b15d4e5b2a290130a296f271cfd0d1964c7450c7d1468908ab2686971eda29484e65a95c444071a5249111c95ded65429394f537150d1238a4aba9cd0d931db39010e44b2222784613496bd15e8e9652d26cce58243346296567b478388da470cc548da4e6d24b17280a22ac9525b5fe1c4662a50c4e6871d4659212fa1a331519ba1c94556861492e4ff438e8a91534392a32c92321736522b39a1cd57f77)
(k 8 13 0x4acad15a2d31d64a6ca5936b917234e3a7d13650d2b1053895b315e8912a5728925698ce4325363d91123a4db2448952244a944ae4be274d3172410d38894364c775e4705cc2ca9188a91c45b44898c2ca99c90b1622391343d7afc44a7226c9ca976e42d2115d20355c8a73150c98aa4305d089b28aae95dc3d0e3a9992d28680c5505090d0cd36491d15b2b20b315ea242871d648aca22af5e91c20b21549a739219152028e8bd448bd30673111a6c91362e51234e72a53dd9ca1a92325462ab155c8d30e261286a328698af469ae5124c672505554143253182aaa894e6ce5554322ab92345154a17a54a94c93f8a522a90d046cd5686894e57f77)))
(br 75
(br 159
(k 8 14 0x28c465930514682931306722f0898c9054de8ca5aaa14bbc8a3416ab352d2aa95582db64a28c5a98254545244b964951514fb8b1a2345ba4a8d11656251de428da282d56337f082d566a556da5e4b8a0355544aacd4d38ea2b4f14d8e820b4fc78a964db42951e327175f0d182962d392864972a311eb195905125a9972b121654a8e638713152a5212a51cae2a16aa6a568d2575f8e8c11052c499dfd929b11564982910b568858ad582af101ac91d64ae63367)
(br 167
(br 187
(k 7 13 0x26ad5192dd20a9ad0d311a2345724d47928321166b16083e975aae0caadb5411ba3ea629120aa50fa488ddbaabf090b184ae593250a8d2d2652ad65c89aaccb96992534d556083c982911213f8bed309d50eda699226d2870964c742e4ad64a822422ce90d0ea62256d47572c94a8d12d60b15)
(k 8 14 0x192ad0d55a93164c14648c63d9e4555012b582605555c8dd4144d973751225c9b5921ed0511ea1c84a187bd5cb76e5b5113245ca545cac6578f12d22b5112652d0da212ab920ab56a8792c582570c98a8565931596884a051132480a2b594f54b92911286a5b263a52cb32b2aa8f6c93c864a23254b450d931d58d7c5c844a44b91ec6764a7c0c1a5c7490c052bb68b9455a6223314ae1623a4860295db45cc2c7e4b5311724c4912e592202d5888a1ae62a671558a915294af96caf1e0958acac3c85cb252a1e43c92b1588cb4528b93062250d8b64c76bf67))
(k 8 12 0x4a4a1cb41e65b1125a193593c86494368cb4215732b4a816b2b96ae5471504aada8acb5923048acb57215980a56d520295cb495aeb1557c645a9225790252826d3ab38897227a58dad116092b2babc8b928e2b4312a51a931964c748a844b44a1b248aad65a3251123e4a2d422a9cd0ecec98e9392cc8a8a52c8fac93c85acb4244b9a196647c9440a2250d931d588929aab925a8ea4ac951e1c2964a28e2a2ff2507d2464a5d49c915a2d9e871d24a4a9625c96d8ec659250c5b4d38e8bab24c18cdfe6b77)))
(k 7 11 0x8ea448aa629b2bc556da25b15a1ae447522325365788ea2b435c8aea93115646325680a9381d391c4455269ce46ea0a1558a95ac1115a1b25363049ca56bd1aa608a95ec45155794310169a872d4f4aa93654c444b555b68c9a1c5572374c12e4bd26c5f99296d0e3b4f12b4685f9728d8aa1645505172324bd3791e333f))))))
(br 79
(br 92
(br 155
(k 8 14 0x2a4b6abe1ad4354836a8b5557cb43e946155a8c44a1c852225e90d0d52dd24aa1896c4515b68888e36d15935a5456c86364a47d554f69712d519599793515b1b2872d90ad44d4952db2f8d8b58c93d8a89aabc9ea652990a844b511b69355687d12b118a896b54528a59a94690c54f60c609d9ac54d73d2551a25a7b50b5c2ce9651c5952e5a1458c8a1cbe42911255154790aa5ba444a522a33a36910f6a950af44862a11197d7e5a13596c44a1a631928a9ac85ba2aa9a89ac4521495ba485118a9ac4955528d216e9ed2e11196a2a6b242dd136a55092f133215ab1c554a58da1214b2f8a921425ba4653522a56962a598ca594397d542c4a39aa94da2375928a88a2a26c8a9dd4a24452aa296c5463c6eab2faf8d5274b545692c9)
(br 75
(br 61
(k 7 9 0x46485d3c51cfc27f25b1a2b572925263a4856b4713db1a2a12d88a336da388c9f4a1c3b544f62a90a5a4b52a4d51d50421ca38acb54a26b154753ad7129ab9ae25a6ecf4a31ba5a8dd9ed1c3767a1645aca64b57bf8b11ae9ec7)
(k 8 15 0x58eae4b6224b62b6d115b693a445472b24d69e9fc54a3a6aad96b5c4893a13b598a89d42581556ee10954642ad16a88a4b632c6a8a125653b15ab82d63a5052b90ab45463b4918d4d6b25454190c569e23a952dad523290ad68e12d5ac642c4914a96b1d147159fb24a09ae27696494949298ea2b432328ea4a24b1d4e95a5a92d28e2b7f11d4553ad7af9194851d2b4b535e8e4549294b96ab496a42b5a7b1c4a94f15952edb473594f262632eaa58a0ab515a7a7e2d5832468e6b648bf943a391522a96ab490ad69e6b63c6ca7a7e15b350adaa94b2514690c56ae53e8e4a45a98c518c75f638566bea7c544b55a5298daf0b))
(br 165
(k 7 13 0x6ad1c1313bb253a84d5c4db1ca8aae9f966555259692527f2d2459250b5c3b887c389d426ae638a12be4b4919fb25af8b09124a9aa749ea4a59cb4a116b4e92251b25ae14b3d494514b592ddd8e15563c64554d7568a563cf68e324aad1c64946d79f8b524a9d426af7f0d56e9924d8989aa9289d9a936c9376ee0c984a1eae242c92cdae49452a4b3d1219a8dd242b592ddd8f4f)
(br 175
(k 8 14 0x37453dab4715dab9751155a9372f1594be2a6e897c96bb57649dc6e94228d921926d4ce9e8709d4395911d4551243a8d9250b5c929422232d0f6dd0faa19e8c95183e93d469adae22b2f11597c9450cf69ec71521edaa244a3649594f55b1496ad0caca7b4fa3845632d50bad564a285558cb244264b8b051b262a18d5592a5343ab92d25a870a1a8eea456b2c9285ae22b4f31631937430319c51196896dc51d5e43892343555ba25a6e9ad433d06356942b12aa6ea8d8e4726a8a8c6aa935286c79e92a0599eab2d71439784e9ae7ac79686aaa5091ae63c544f57a4f62b191ae1ad8f2d5084969ec75a919213572aebd28612224686aacf6fea7b1dba33)
(k 6 12 0x9124aa92aa0f73d48555a7955abb1c90a5eaba8ed511185863a326e97487259664da346e8916aa84484dd3552242d3a27458a4291318929aa914d88cd543bcfd46c90f66a87b648c931e421ed46b5)))))
(br 94
(br 82
(k 8 12 0x6490b2a68237623250ca1e5ba50cf45692a3296a4443da1c9ea86c76e8639fd423309ca5b318292a284859e93f20a3767b4710547d5cae24a4b1ec23a233ca5e4f62b4f22a8f43b4c698569433d50c8f63892c14a127a8ed1dae6f2165494fa08d311f0b888389bb5146c6ba9f0b988d3374509bb11223250d73c9430b9ed2ca19521427f34c51c9469cf62a1bb5125ea58a19eb4c44aa6225454144488a84ad2e2a0c9496cc63737)
(br 87
(k 8 13 0x5160a6992c6327aac848c6559829ac234d32635982d3c568c6464d73f1595de9e870d519d5f35889ce895aa869a16359f4ad2ce5657c59d2cd39e844c641e4d64174695a627156c956b89ea62d325a4b67b5fa7d1c34d122f2b88ce1e5af192a4d68d820b1935b5c6e91a4f632b3d9894de4d728b770bcd160b612969ed342ce5aa2a7a1bb454f55db0c84aa9671ba3854a326b5e5311458ca42d72360f2dd2a223a34d390892a5a9e9e632b316698898c96435bac92d2a33d0735984b24d12d31664492a8d2aa2a258a8e5a4f52590b762337)
(br 142
(k 8 13 0x64a8652e62dd14b499932527223298b4cc9388b529f3124251d0c484f32b6e8674ad1ca7064c6543afa9e4651e494dd465124c519224a2a62242d39e9c4a1a9e415121ed1e2870528b3daf8b1cf531a594353d2b1ec3dacc8f69b7469955a18678ca7a95a3a44326966988c9ec28b054c4e24ab4c584e2988959ed2e8e2c47b1624ab4c928d998d2e7e51d2d32428b054f53b190d9928e24a8d3466d64f622332da2567a3264b4bafb5c6e9a63769e0fa3d8d6dd25b19af87b34d4b1a72f0a19e4c3aef55a79252554b6bd7d922327b0d74b1ae9ea9e4b656a1d7c9ea8695b4e8e87)
(br 107
(br 61
(k 7 9 0x649430b0a1369331928e9893f9287128f3d27f25bf92d4c45890b25a7b4c132718c9bc22aa111196a567a2b2718c88a96682c6443b4cc992d7c64942326a21426d27a564fe13b5919d7c9ea22998c9592328acf458c85a737)
(k 8 15 0x28b3d4444ea431956c0b19f843e8d43a3cb51514790c1632222850d31864305989c420a6c9f48f318854148cd2d264449359c943c93a3f86d0f22749a7f1523f87fc194548525a595d261473c9b4990713693cc73713724a873189d5989b8554c51912a8d324666315cac9ea4a4a4e255c8c9e48d29e34d5f2634f8292ac91a621d1cc60578caae19325a7d2d270b0acc942343c92d46d664b051055664ac928a22b59414e22753f27b2d92c66be11a53c8d49ab24967a49663050a7d553f92b2451446cb4e225b5f4fe4b19a588a915389321334b46c643c91a276322454523321a383cc66b305096c64da4951923359afb266e6b))
(k 6 7 0xd3284a1a525b64305222909194845add2966988923d4b6391123d0f251660d392c85ba146a3c860b37)))))
(br 99
(br 110
(k 7 12 0x3d91218d4b47a945fe9653d2f4dd3d82a6c53d2e28d612b2b0a0432ae291af84ed653d9bc248492f4d93d29f31a58a7c252e26b434c66f2100d74bbf89aead4347d7c269129ecdd3719262296ae296820d6974dca5a6e9b9088d4d429f31a5a6e3aad0f64153d47464c843d8c6aacbd364149ec649ea63110ada1a6321098aa53626b11529ee6ea72321414c53719476969791d1d642b5)
(k 8 14 0x274294f24b9f42c4fb3d284928ad4b92127a9a94f1550cdc14f211372f569155089d2d63253c90c1453c7426b49a7d2e6255caf92e5ee974f08e9f53a0fa9894f2835f6b92c8d06b6ba8d5a594910c248a3a7d5a9e429d6a147315055b5514156aae52ca315b57bf8631ec97111505374ba794ea592892a0a5b5438aab4079929f4ad4dad49891b92a228aa9496a6a88a3228e2a6d0a8c660a284a38ad242964a26c8aa4a51ab48ca36a1828aeadeadc96b222a92ab4494ad28536a597d7e6ec9))
(br 100
(br 90
(k 7 11 0xaf9dc970f6a726225c774aa44989259ba94236328a97552e3a2031d45458a0b19233319f91547498a866f9787d1ec3f85d20a989de7e50c7f97b4d4e2428d1a6a7a3846c9456a2a968e456a2a2ca792964b7112f25e8291e362aa8d3544b602a54162a8cd7c9aa2a8cd266e9b)
(br 84
(k 7 11 0x96c8450a222b642d5125133a890b0598a441235f92a4226edd53942243372428d28d5b09232466be21d47a5a6e495192335f10ea3d2cafcdc85828a1c64baa674d24a9ba872d6a91b4854b4dd5a9b24a1371ee4add3e89bb74a387f9bcb536a5)
(br 86
(k 8 12 0x4dc6b9ac318e23e94d4950e46d4a6bd0c8e9ba35c97a43373f93742a6c10b1d0df050df2113a26cf24294f98d2dae082d5cfe4743892a6b1b0afc55372f26a92d2c49438c54feabc1436c866e4b22a6ea3a14b9ac753a2428dcd50b13123a6e9b428d44d51d3891d9094b243373f884d2c4ad158ec852e10f2f4850a8d092a62692952e2bf09439312969fabf252be3f8572b12b0f3254b9adae4d438c15250ff21080d4480cb62aa50daafc266ea3)
(k 8 13 0x1e432cfc4e479929f49caea97a9650d359683ba46329510b9283ca1c8ca463a29c53911a3a6e914db74489ae8c8d7466ae091464ef5f55e8635d43a786d2135f5266e484baa3b31c08485362629b50e3add3c8539f456ebed7122a8c65319fc144b93513b2d88a0a09ca0b5f4be874914396c0435d1b26e9696cc63a13a24e3a266792765ad709ba5a6e96cc442935999b27d12e25eae25e9e9784da375f9bd0e4aa5))))
(k 8 13 0x14548942484df4724226b212755e8491152cdc61d832b937424ef570484f25099e8e1e4a10791b9cc90879589de6e9b10a849224f69e23a91284ce1deae465219b9ec9b8a7d1c4c9213bcdc962561228a1ba9e9e643471213c9324acdd362921e4f73752b541624b53197a9d4a26eaf26e50d7fa3a6e3212b9babc174af5066e1be8e9b9089b57c4da9c5394f2432bb4d1e3a4d435a5c4b850c64d6a7d1c46d21a39010d6791f4a1ac9010f35922aa3484a19acdc51a5e26e774be36a5080c64a1c841e49135a368e5653529482a427b06a8294157a5a631018da4257ed21ad1a2368e2366a47050c64a0c6d21ac94b4866a2854a779ba6daab5)))))
(br 67
(br 163
(br 94
(k 8 15 0x1733111f3d11b4f2175b23264d0c6b8a15c8ad9732d376879b12d16d888ddb0d16cead853e232d4767a1732d4642e736474d61fa1d7c2f85f9e9631b2a8dee6228add4c6cf4b07117c6ed9e32ad8294e2adcb44754adda19bc4860a42d4a4640d9b6d0e0a4b632649c4469194ac82aaa9cd0ea22875120b214e4f24648cd0e5add8e82a54264cb450a7572a311a5de362b72d8585490b2d3063230482c2c6098ca91722163a8d2aa3a8d111b191198eb750a2deb6aba64d0c4293ad78291f0ea72624aebe28caf9ac8e57c356323760aad91cf211c4ae326e95b2392d1a1baa5abf1937abc4a857ad8d7478471125c92c5ccf490cc42391f2b56c4867a98d3d5ed3)
(br 100
(k 8 14 0x12b15282c648295b2112a5c85550ab90d68d5686c8b76d60ca2cac56a4c7b52c741556cd0d1a8ca42356229b0a92f854b7505b3ab612e4d696b9989194852d096a94a4ac51a214afa74a513b6d245731da1b1c2e6cea790553cf64995f525050b4a94b9a7c7536d30b96e87b11a8909d989054b6869b29696ace808aaa0b6da18894249d95ab44c54352936b98e9314ac96d0c4d91279909511514b5a2aaae4a98ca8c2e68628cc14d891468829054b6ce2a48dbbd0e3625add8c949575550ad4a94b2d2aa4a88d26d4b1d09b5a490a8e865463305c38a5415a6a7)
(k 8 13 0x28b1914aa292956cb456a33051436c853b65ba11aa357d5113743968a2a76324b54569c74233052122965aad6891b1832449b8eab49693111a9ed0e3a54a95bac708f578a52b6a79264ea6da64ac48a75198e846ab468933808a11628d56a942952a25499a5dae4ad5ed596b049a90b46d4a2148da66a54684aab46b8318f6d7389434c536a514352a342c52f1909b58853cac36ad34f52b4e3a0d7235536d15f3d15a3d94f578ad285472d0d2398f6578a1a7a429d536286aa91549238aa91549a7b4daa50ca2d9c9ed3cc08a7abca2a7aa731aaad32a24768ad10f64d8a195b2d5191928d4f57b5496a9240949c08c64b5a2b12628d95a0e254a8e56136a31a6858ea95bab9)))
(br 171
(br 92
(k 8 14 0xdd305092326489d464649edbb872622632b555bad32322daa9324d6464f6928a887b4eb262a37492d3da6970489ad7a5084ea132524b356489d243096eb1c29552356422f448b5448b4ea21418aa945094a31b55823246ea4450c9aa5cc6ad8484eaf4d51227113b19155959ae631d852b5448af455522dd1ba13b5d4c57a5311527a6e993095284891b09568d52f5422f4529b53a73212454bd4c84ad3d8aa4b09568bd549014c4ad4e98c96354c122a2828cc549a2f495c54c69d0a96e88a8d55a4553b0935afc2be7b0918cb74a14e8712a4a132612a3)
(br 132
(k 7 11 0x92a0aa7142a31521b2a8c84afc9457c972b51ab48295a49592b126a5494225c53d74d569b04a8b362630519325242dd4b82a4ef2550ebec7069971d09432a4b1afc953148829454d56bf254c59227b294845566a1b6865e55550ebf2556825ebea5454c915f5555ad514a2bea5398ad35b7656bf)
(br 82
(k 8 11 0x29ea915235ebe4bb645eac64e9a7390bf58c698dd5757f559e869b76622a2bf2343748d5fb5437497a8cf44e49d5f9bb35959351af5f3749aabebf2aa6b94e95889adb4e4b111a21e57a554ad6e95d25c55539aeaf468ac69cac5a61a73d1a7259784953d3caf482a84588bd2c64ad39485eb76570b15b638c15446391b870a356a5cac98e51d7d922f53d82863d442b4bd15a5ec96ee1832563d0c2b42875d6495b2515b0131a3495a022dad59ecd57f15)
(k 7 12 0x232dd08f5892164c146995528e324655120ad39092588af42be9d2beaa8a3234aa92e8657e4aad8a81a25fc95b2b124215b5f92a32c9828a128c92a42ad142c11194c892a6b152a32156afdaa20a928da5b12c2b64a414c94948ca0a6dc39435b464c96be5b48c99325a5b1c8c8935662a828a91ec42952325053696f0ea722a2335fb692a34c9d92825d0cd3adafd7ad7))))
(br 167
(br 99
(br 165
(k 6 9 0x20aa914a5c8b94d86edde3690d453517a6498b318e2a953607d64d7c5b535bbb5d55b297b5b46adaf35b7c946e91d556220b14bb5e4b3d)
(k 8 13 0xad14ac91ae324ad928ad35ea20dd8e9aea52a22fb26868d25a0fb25648215ba82a9422aa8d0c9a3ab255a234a1325729b15a6ea0a59636889053743eb264aa9143a089d6ddba8281f51a548be5b0fa7b0b3cb5055692d8e9434c45f2ca4962a5b64a6c47460953255291d4b4ad414765455550452cb5052d8f6d7c3a5c35835b5c52d564a49505242555995b57b9298d5235c82c755525aaacc6a24b5559a86723a2957292b5d1b18bbb9ae86bf0dd9ca3a2f51d2b6c93e864c155b0c9acc57162fd654cc1f57e212a55c94156952c915a4cd52bdaa82362a1824ec5722bf12d2e49d8ad64adc15ae2fd6d2e55912d5fa6b750bd25addaa8b92f5af1115a44458a5cbdafc96c15af251690dd88a6b515fc767a0b92f65a2b2630b94976a5b6492d9e84b562c9b2edc4943b568c94d8c98eb5e875f))
(br 107
(br 95
(k 8 12 0x2f492a942f4fe9092cb096218315163254754a5b0ad17aa53f850962bd6982c64abd8590114b52963251255ecc498d4482a5aaacd4761b46c9e49d17ad303cc852d50955275514b55a7f25a4c2da4219d2d0aa968ecda1154b4daad2a22e5a64d65aa53f915164b11493fab4f223a495692d8daa512e57d2d58ab5820b192af49aab552630551b248d4426a6d4bcb4c1568c106360c952d414bd58896af55220a96c95150bd92a2a8e9349a91a54a3d3a6b)
(k 8 14 0x11d58899a432d50b045691d60949429522c4a92391d1b256a828ac96be04ab054a274406be7958c743cc8696c914223460a6ca9648bd3260a2b250cb5050f62a536c923a9c90a3a1a298c74a0c86a64551a3551154852c943c896ab49552c7492c145a4a8cce5ad15883c901293675d54b1d24a2963b6923b4b08d8a8ad8ed5490a4b411aa8e915998569e6432d6088a915a89154eb2456975564d50b63da962b2d5ca5c22a1b49eda63aa5608973444989164a43051315289ea95824e52d68c75621ec4550b52a9d724549289c1b4b75b23d7ad3))
(br 83
(k 7 10 0x162d110b1d622bd1524d8e6c923a688d15c98223ac1234495829b136a96496c928b98a8c4b043260ab18e8295bab914a64a345292d23592295725b8d880ae4c18590123a80b043063a80ac4304a996a9214ac11fc9d8eb2536d314214abd6e82d8e343234a9648578fe3b15a2b5825b17c735f8529931d0fd310dd52c2da72b)
(br 87
(k 8 13 0xbd3550511e98b743686e8415636d90a3cc68d056a03212451e5466249aa4376425a63a226aa42521243519892150b4caaa424c490964964055520a92cc5262b45e8da202b92b4c64b23c2c688fa2f66255498aaa63284496aa2f6730585856973311f493548ec80850972d52f642173018d8609114ad7a08ac851e5648e63b685294da64b468d525a98d64930aacf5ab1112d98c6d5367105374fa634c6a444696554da6aa24a8ea6b5f14a6ad554123a909a2dd11d499219ab4e02282dd172d33446e9515f8a569af66377)
(br 105
(k 8 14 0xd523ab124a22a929d6aa495699c858a45698e86ea3a5b1ce56a50dd9c8dd49531aaa02374bdaf901a4d6424ab9989424c4a11215cede3618258992533da5c42552588609525b23f6e3049d2a41d6aa9c8c13763a1b53a58942bf25a4c8295f9291527254c943693db4c758215592b2492c04529931d303215c92527305126648609b54b1d58a6c9ca0217e5cd552d988b955539287018a8c9263391730190858b74d55644262aa525e57671ba90a2a3243eac63a415392aab4c549caf71d2f2a8c86864844d8bf26e96aac766377)
(br 187
(k 7 11 0x9ad555f52c8eadf5123a9d2be304a5c26ab25272608b95a612a88aac5551c7d0c9290962dbaa0909546ab311aa3257a4246e1430150c9a49492c551daa8454c15c8c1589525b172406aa2f6623b319350bda19ace66722a908b3d2c528d75f5563a4755f212608fa217695297554d564a61d8f1398ea43c31ba485738ba18912f492a6b4b504545356cd56624b)
(k 8 12 0x1b54a4e4ad84c2c908a93691d1b4ad20256aa4b66311e98a861b55b469cc568a91b592193432a572274b4d45438e8aaa3425d0ce66712558952374d51bab1408b1274a964816cb298a5d4a192529515bf5f432dea8ab68d39cac526123249d8e84e9532d1224e8b28493442e2ab6d557248501304991923fa74a90c14262a1fd698e87f95a94c62750952d7155452c04b6939475bb43499151714f61321111afcb482a23310a580969312b0c06be12a5c9bb9f366871d342455322ab1516988cb6be8ecaf5e4253113aaa94b1d06aae51d2690baa8e64c51d3199c2b49d212a53f91a35490cb452a1315474c64549d212d535cad2f67)))))))
(br 175
(br 107
(br 81
(k 6 10 0x10526449488a4b2d465a2b112507b2964a9d8e896c9519829395553526b2b22a95896aa32b38c74476eaa5a0b2556952c9192464a95165a22b192853ab9)
(br 77
(k 7 12 0x232c91434965a6c9324d4a49b31d20b2564ab48e8aed654b9289ec7436c95a64f50113d4b9a64ed9492a0339969255489989dae9b3155092d0d98e94b92b255ac1111968f24b5194e9111434053a50cf31d4659215b2d2324b519b68f669c7582b1)
(k 8 14 0x122ad15aa90554c92d549012e4bb9353a7f0c95686d5297b3c8ad548a89393c93d4153596a9496aa4fe6306d3184769292a94b65741b49d3fc541b54a4ec75725b48aae52527a575724a8b19296d7ad304b58249572a52cf1114a58d645c92d3057e415625488d17ea5257355696c609722732d80a3211d589529511d64ab4b9a19390b6a3ac952c54cdb572d958ecc611d49592ad12d304c96aaa41931d56935232c982ac4d61f49528496a3a4b525d191522a9d0b4a96cb2d95ae4256a58ea0ab13da5c5e8b99e92d4646095915b0596c971625aad5643045ccb62a182c98e864a957a22aa54d4c91732d5696c52a32475192c559648ee862aaad2a42b505b690548ac45493a27716495679e846992a927632bd3584ec645e992828bd27633a310592d6cf6c7)))
(br 99
(k 8 13 0x16564db43da449ca3a2e4a946592414414fa54b248e90552d9319bbe2c1625cc759203b4e62a2e4a32c63ac94ed0c414dd9c922564aca0b2520a6ec65935b084a949692db8c555a2e4ddaa8dd8e882aa496a2ab924414564a7572275624457b1d8c94511b52cb42daa4a9496b462a22a5ecb632c91926e8c93765b392326e8aea92a52923457315292575722f5bb6564c7687672ce58e862b6aa41426b77a1ab562135295545893b1d5e91d04ec463b1911d8cd9c474928c18aab4bd1154955b0bcdd0cc608d52d55191154954a35d0c2b5920b25b52a5c4954a50d6ce6bf17a2c4bd17a5f9bb439c87b13a46dbb0948949454269bb430bf25b0552c955a2f4929368cdb452b745f8bd2c633114d63a8f)
(br 187
(k 7 11 0x23b4311d888699ab114d57260abc5c88ed0ca8a12b92a592a308ab4d5e2369ca6c2731d64a8e8623b111725e992a38cd9c2f45ccbd018aa320a2a739ba18faa5929552ab1d46525058a74a58e89d8ca4a4b88851555a1c54b0aaa0b2730fe5b13a6ba1c740e6514b6a5a188d28aa52a6ab2509d8ec65926648cdb446542aa9a75b0b6ab4b98aa325b64a2e427563451795b562d98ed0e6abf)
(br 195
(k 8 12 0x9cace478b13691d284a9115b3ae482ac4b69b07d52909548631ba5a57a4b172294a16a97a5b699250b4c24b12dd0d6303b1b4c60ad294b2632dcad2e0b2cf4bd9596cc698d4164a889112c4dd5c892e342359369252d9849ceb6bf0b398c764e488a728f258d32fc23d9c8c8ee5faf75523c4643ecac7611c9663368bd2ce1ba8cd9cb24798d22af1ba8e88ea4add9c892d6d5a25a97075aa95a95b55722231d13988a32138b68f0dd8e8567132d8cd9d7a50cad9e42bb438ea336724a464f646572549dd92a3)
(k 8 15 0x24542b91ec8da729ea6c8e8455056497a7f258c11fc9d0ffab1155cdee56212a914a415525b2928088aa744ec25727f31863182829ba5e92c12d95ae54a2e57a5b699152237155488c748892d8a9555863b011398a8b0d14b0a2ac98ed0c968798ec648ea2a9686ed56732bd784e90160c748d880b263b9b04f5724ec262a4567262c3191d35eae5b2b4b894c2480a57114640bd88f0c7395b4eb6bf0c12f4964ad01548554f2a4c4480d66321336097a4b22a4463a80905264bd25a3719398aa92d4565646d158092da61ab0124549454609aa5eaa4d6af2562572d568dd8e82332d5163a95b7495b55724b539084a83659694ab91ba272713755a295731d0b98aa3b2b13a4565b19648dd1754e65b2b05cb262a3749cb263b432c2a1915c4c657aa3)))))
(br 99
(k 7 10 0x294a9292a8992526a7872a2aa89ca6e962dac992ddc09ce1d3755bba97a314225a8aa959343192a491d6e8ddbb905192295bb431bb3d14a82a87490dd549ef0f6734ec3a7a20aa920aaad448eb0ea9cf71614a5496e8615355155548a5556a2b3cc4455924568247515aad0eeebf)
(br 83
(k 7 12 0x4b423b4352af45665ab9304a194346860c74a1c553654b24205625e92d1371546c92e9c4d95255515a889ba1e1d92470c12be160ec6096cc60ff4339afc8291559d871929ba1b4c5e8aac75925f89ca3a475929b69d8c90ac6141a8dbc324f763c38516c26ed0c3754b0b0a56eb4c2d9a643131c39eecf2b)
(br 187
(k 7 11 0xa51724c6ce9b182b3abc529ba5c8272bd486a3311365c9134364854a86c93b85a686c90deddb3a8ca0945a4888a34dd14b1d456aa5564a55490c14aaa0b67989295055515a6e963a112524a73b49554168aa51558ea42294616aab98ab2686bf)
(k 8 14 0xa914a5455382953152a8cc6aa54692545539e90b2aa9ed8f462d35123a69d8e56255492e4c917a6f2163663a2a642dd2d25a4d9b1ac686bf2429b02c92e16216242ad4e4c64bc5951958911bb2b1cceeaf20a4acf6143115641d4fa5697d7a23b2d29457d54a15c88ea6c4da56aa95544693512a45463a908aea5b1d485134364a8c5e9520ad2f51b2d050e5ad15c90b23b435eb7458a564d95235501454a294b1da1b25462f45298c284bd5c9012244e9826352c2c2b57ab09216eaa4a4972524de2e6c20c954c851d6ed0c5091d9e952102b928aa5858829bba11726ea6496c7687af5f8aa888a649d95ae44f5315271a139a496dbaa5088a95ba216a53689ca94aa96d33af2864e6923766293098912dd2e49621abc4c54964a6da767))))))))
(br 61
(br 81
(br 155
(k 7 12 0x454a11ba829114553211596a5c275ba995c9155a91924ad724a5acad62d11625293a4885290954a45ba25d72c713a4d94a849551ae2a52297285722bf2d2756ad50f22a61252a2a212aa8f22e49552cd41229d68c6452aa4da28aaea7551a488a925aea74285625554a6b88acbd732d15588a335115258c26bec92a22ab5128457e5aa8b25724547f2a54abd)
(br 75
(k 7 11 0x911ba9b29414a48b7552c710a244d16e87726268a6d4ab1024a8d475926aa6c4d8faa59f8bfa8e26d4ac93565ab51ae1bb2b466a24ad413261224a95b24d7968d7091325bb511414899309ab84adbb511930916a2958f2da381752d2331d64ad464a9496b567eb9)
(br 175
(k 7 12 0x20ab12d45ab24bd1665a8a55e92bab95c8e91d326f2465664e6b60454bd5ccb5925163b19b38dd4b4548fa5e8b12f60a4e65a55593251555c9222e63b19bfb1c4acb32d5aa4b4b92451d25a8aa3b2b648509665ab54376aa8c8dd95b26ae4748e9224767a4cb742a6aa2ce9d8cb258e7710523a996888cd25256a877294326323264b055891913a4728572d7)
(k 8 12 0x7711ad71ae7925635cc98c9333771f5113563c246b896ae509538b963d1c2e4794b552a8cbc2351942464ae54e2cc474fa2ba9c64905ad8dd9ea322e492a96ae5f63888a3b2d20a46d45196b895d5c355222d67e5716a488b552863b74c9a89532f3b8c94ac49592959af8f2aa9c9099595c5c93db3a572f11d31e97b254e354c93b9af3f16a5c8b92757a23b19525922f4b5958b92f45cb26b61194f57a2f6571d1368cab695b254e414d56bd1c8f871195a8b5648a51ba82ac4b51ba8296ac9131a8890b36918caf68e0fa13b1d59d1d8e6f))))
(br 89
(br 175
(k 8 14 0x15468a027f0a98888fab86a9fe6e570ddaa882c94494dd1ba71468ff37489059cb1c2464a8885a91b48a35a26a9dc589aa3041d5aa7f9b888a3282a658e2d45ad5458a449c8b148d9c4cb1cee9b17a25469d5cae37491638a12a499294639332f1bab13bae4488b5609052c46ecf45884eac6cf19638a511c2d4a51a6912ba3c9eb1e8f1d10a48942354bd8c891698a1254489dc5292a414ef672d89ea3a92c1482b64b90ba2849537895446c24f496c451d20b19b391911a9535af450a3282b54fed7)
(br 155
(k 8 13 0x25e3460a2e62a2e4dd88a94468b98c9a6bd1728295135c489aed3528416a23063269b5c90a2ab90fe69a957a182b9244d7071345ba6085e9ab053fd449494a60aa48a8a16a83ccf4375232f52891374a558b4f6e571ba1425a9ba9b1baa906715d220e2bd6bc65264152920a9ec646aa0b21a389ea8abd4562217a69cbc9513654c154a354dd484b14166a990956e96a3460a4156211a6bc14639a6dd2e54a564a50798ca52d74ac8489eb06d25ad1dab49)
(k 8 14 0x1194cc4cc846e8fc4166a4b496c051a374b54053154891162b90bd8e8d5a4b5e33472deabaa2295532f2622f4c76e8dd256aa26cd78c8609dcc7979bc2e460b5eeaa483b98edd12d95a36a22e46a9046a95c6ea65525549135c5c9af478c822b5535e7a58e3ca8952571555c9372f212265555c9af570dd5888cb5c90ae57a5255b4ac5ccf5ab4723852936415af4737e1c505228aa624c69e3b93126a8e91d92e3dae26c84a22354bd9ea3c2f642d72924c8b182880a7a99525aa2e57a6725aaa860955a2c7496c867b7f262948799084ca93671368f8cd6c589829091d98d3e8e24ad707e7709990962bf95eaed3)))
(br 83
(br 155
(k 7 12 0xb92d44e96ac11aebd16282915236dd416ca2e4a4b25125256a0b180a56d11492c54a3c96ac10a96ea2a8288ac84b114b05368c12d692c9d38fc5c8a55e852c0582142c16b95c27484aa5924f521638d12425849a9ae529b549bfb260a2e49aa956a243511628292d3049d9ec64a50a8d164258ae57b470c9a888ab24a9193515c9011155bedaa4b25372f)
(br 75
(k 8 13 0x4f5111929ac950b1626092b64c2412ac98a9253444eb243cac60ad724258ae4282c13ca0a454dd1725ac8460e4b05649054c8b908e3edb50b25a546838326a32458ae6a36b1f8c723a4765635e4ac91ba9e88aa5692b252b551729a92561eda60ea32d0f24a91515592a55216493341c787d1416098ea5162b92bd3c968b525aa54a8548a91fb260a4b44dad4295930558cfc95aaa2629b9693a1364c50954b242967a90b1c58ae5ba14add13146562d109b18632c98288d20a908594c5629b10b96a0aa52e56b47)
(k 8 13 0x35d332126bc146e8d74a8dd588d7828fc6e8b53746ea0298cb4215ae5cc65622f45ac746bc05194aa0b470c91f4a1528b55c9522af2ba8cbc50a6236a924c67295a3a14a79c79052a42e4ce3665618f056be0c5c94a6b9512a482c67773f14b572b83248da883ecae16a50852e962b9978858b15ccb464942aab746ea225ccc446a0a31cb96ecf45a8b15c885415af19a3851e42b922211a854168ed7222242d75e9729907d27e9b828a190921c785ac8505a38b92aa98a6e5ec91ae509478c9ba204c9828465929b5aac48f87)))
(br 99
(k 8 14 0x4f45a9131917a714bc464fa464a944cdc449ac4895142d4a4242d4c946a6a54a966e770b8ae4a99793225e8287d8cad48caa49907753e5e274a98c8649f49e964829dd4a4c87ebe2aa4ecbc4960a97919a4ad41f892c152fafaa41e56a9911b4960a66d6359d831e492c165e1fcb5195051ba793a9aea59ba6c55e322d4dd69c6ea33570dd9e8a920ab12d55b8cd1f0e0a55ec149a84eb5e5ab10bd2c5ae23ab12f60a2a5bb3d16a4951d5e9254144e8fa48acf1d58c66be8f1254c53690849521649f43e9311e5216ea6c5a9254f5216ea455216a4cc8572364b93743e864c9553051ba79529191ae8c8e2d112596a328f25a8c8c925b1d52ae56297)
(k 8 13 0x5247f1426714a214b5244a5bf85f5feae424a59b95c549628e85096b212c5227729e1bd3157cee3042c5321e4b1d38fc16a952c4ef5f122455932f9b8adad46aa3c415526089516794c84aa952dd5c99e8e9b131828ab82c9d66e475572449a952a490a858226c2549b529653128562244a5048975423e9bb21098c74916e94ab114a3548ea94fa4f52d14b1550a5572970955286f20a44a144aac2a10de9d5e820b67179bc51438c94a59b95c775889693d4b62a29e4de6b3d92a3a950e21646a9e44b53d52a55218aa84969a6858689b496a963a11d92a54a112596b460ab128a6a8968a2cb64a8ea94ba2172d13b1d58885cb427a60cb54b251354e96506d1f92d3fd3d4b15060a95a696c752a1629590ae52e0da9525a1b5a73d2849689124a8c9429d25a3cb460a12e3c8daa29b32520a4152d4b9a71d52ac536d7)))))
(br 73
(br 155
(br 87
(k 8 13 0x166912348095b35123191312760248891465215ab4c6ba3635899404912b88cc448a89d8095b35bb8d312257978a0c854559892a027934c80cd5192aa598813e9225726a40632975ab545160a505255a8b1b686e9c4b1a88b5698b526480ac632d1242465355f91a4247d24448a83214b89ea6a8c92b218a95a4d4a926a5491b1b52848db4a72344560256cd448947264eb195ab044555a263215e5458284c5231b12256c85ba243510593394f1b46890a367d24b312ef550e225aeed72628d93d1d4d74c64347698a69b492aa2a0885acc84ddb6e1648d37aef4520a358634a4828ecbe154b32b892dc46720ad72b65e545b195eb25162291242a8ad2275053c89d51505c084b689052ccd71664bc389688990868d1522dd122b52b6d3bcd1e323746ea2492a4246ab552bd)
(br 164
(k 7 12 0x16ad3145828c9988c92b66a9b0dd355223553556c242b6129885f95b096a8d950d51324ad828dd0c153ab66aa51352cd55a8852afcb328a2cea32f6ac44324954d9012b4a12cc951930552856a0a9b1422ce02284b356a94c19638293d28daa20ac9364c152b5e6b1515a6b8d72b54b290b3808a7285922c4c138a823249d13a275665a4a160b55af19)
(br 76
(k 7 12 0x55511464aba43050c16a869cf57a17e1ad4160b5413b5182869ad347a29515167abd8c91988b5c3c96213148a3288b758e08cb74eed331d6a1a650b54a6ad5829b17e18e5fc6dba2fdaa60c241bb2f888d320a914045997aad8a869b75470bf2ce12889a2556629113b010bfa190525ea29aab636a5)
(br 43
(k 7 12 0xaa851c855558e4a82af458c24449665085f967258da2a16a58a9cc60e2b32fc8a8b38daf60a3042c967151531b17e6380a9452882b45624b4a529d7a29582232d128a82868acc9eb062aa50b4a7b2d8893d24a82cc642414155534515253a16321fc952348c91a5920a0fb3d69a94a1a84a78aaf74221442a9c5294ec120ab1079689b260905b094541562b317a519ac909625992f6ed7)
(br 54
(k 8 15 0x5e993210796494e324c14d55a1058c91aa72757a24abd26a90a330558b5c4856a30456b45629b26a489823750526a1c54ead28d9220a9a936ad58c24346ba25e58a8ad1404e2415362c4c19a897962d1255a634d354144d9a72d98898c6d01236ad3e86992280c54609a7116ba948aa0aa2952699154152215b152428cc15ae4144860ad70b5608ad415a29b1924d49b56c256248444515508b12841e6329d5f97751da6243771629ea0b4753b5d7a4b49d0ad92c24344e24da6a325a63e8c91a6bd6b8ad50c54589828a93d2a57b1124a8095a4b535988d32b5013e9350e34550c6d4ba106ac65434441f89735e9c6f6b860905515a2b14d8c730428d5ab1848404a15a8d35ec546a97b11105aaa0298c6d4bb7)
(k 8 15 0x829f46ea0aa72a44958e494dd4154e5495a39125ad8a96e92156dc4a107d46a2a828a96ea44484556871556b5c50ca96e8a1c9515569432a60b0924a153218288aa346898319085a1ab4464f246a9c1e632a12a5aebd24a829054448c95a82c95ae2a4912b46c97129e32b530268c15362872541612b125a4949a9361a3294947fa71051f4b3388b53f90523460cd482d44b64f5054d9bc56a02929254a95151ddc6c982648b336450b04ba34d51a7864cb450db4d35acbe2a07d24b04d916212ed323583252a2dd1a6bd88868a6c60cd45a8fed351c8a97192911495456ea4482896ac41fafcacc1686548929e4b169b2454c041fd7e5388d4bab636a5))))))
(br 163
(br 105
(k 7 10 0x25a849194f68b1d1365094a2973d2763ac10618c931548a925daa16558c644656248a434324258d3e3ac91a2121adabca5478a7c04486b3430af8ca5a90847a92aacfe3b7f2868d53ad48ea7a296864751e10b47abcce054a14b68f10538a7aa1ab65712aad9bdaebd)
(br 75
(k 7 12 0x90b74d74742a3214a5aa2d464d463b6923a94d541aeb1a7cb48e9ba2a65b3d1ba6891d1531164cc44d6423551b6e853a3628e3ac90d6426522ce36d18290527a82c7529aa86e8c953c24485926ab5c1a31d949058da965b430a4b05aa0a3a8b7522162d1304538b548b263a16a2d562d10a75ab055f19)
(br 165
(k 7 11 0x11d2535515e2951d6388eb750559cf4688a55ecc4988918c982324ce5f10123b6d8c864a8e62d71826491db089b0c15a896af5ba25abd344d5aaabc829aa1c45b4f21124b46abd7ad78c86eabc828a56eb1c5798263d546a97a3660a5565ad70dd90a3ab39edfc17b196086e922bd598c10bd8cacc6097a8f0c10b49bc8db6af632af6b8dd1bb3111d485ba5b4a9988dd8cacd8f67)
(k 8 15 0x916ea5aa5406364b496d0d318e92d8c8714c51911198a957a23a5ad551916a8089b8ccb582a7142485ba26e32c704ac76aa8283c8da8eaf63230498a035b2636f96b5c55468cb490b75196395517b1915a16290c657b2d6b9bc19d66374a512d5a85ac7632c124298a3246d198284c6ea9b4265a55531105aad0c60c663ac9538599523eb7490a7a5a8a73260a9b26294a36a513d469314f5368cc758e4742a50b4857a6aa84484a1c757b051554fe3a474bec911d60d7a6ac65ae17a4650b0e285dfd5e16d665723a4751b47b1c484c927b195e890b263a23a6c922d1242275218caf4c982b5cdf87))))
(br 171
(br 132
(k 6 10 0x53ca46e95b21129aa86097ea756cf4909bb310a75686c95abf31e0a18e5fd0dba15a6ea0b4314e2b52e31ef631cb4acabca5e878b08d2a5ba0d6aaa869aa5d5b7564853552c91051dc9764ac5a725)
(br 82
(k 7 13 0xd12b45ac043054269cf432555ae95a31e961553c9635d698ad1d52e3256318e649ae35e964b9e41ba3f14b5e95e72d316d699319acfc639ae36a760b2527a5696a2ba5698e6bc9535649354f60a544494ad94d0c82cd57e2d3350bfa1a17254bc54376aa17e69d567a9a860aab5d52c9aafcdd17e2c8fa972ba4bb4e4a4d66311)
(k 8 14 0x34d5b092ad5a61a6c982c85111925e9ba90c646a8f24658215aa32c50b1ab1912149563054b9055548d0b36a82b4ec649a962bdd0d7e2c5a6155485920f32152ca1afd195ec9452e42182bf0c9bfd2d218cb543c975aa85ed0e82486320f3692535513a5ec657f15bb84c525a0b246ac6505146828d54b96c90a4a2b61614d1e3bd2cd312116d9ac65aa4662a14152f16346eac94664b771198a892b260a2b4c12cc9aa32bf6a8ff4e414d51a65d2243c9622aa97a79a609d5e962d982c94589516489d514b694f3d4957a2a57b28a5d225ab19079648c1569192db311a7251515f9451635d69cf57a17a60a84ad174544fe4bd3dab212a255519496eac38ad4a45187e545753fddc4eb1cb4a33355f8ad2745190a5a66ad54bc571ed7)))
(br 151
(br 83
(k 8 12 0x2a2c9388649f51b1d10514282d0ce23251a214c159c8290564e2c4898fa385a945882b6863520a8e9f454d4c8d64a6c304b8aa646b25366717a4b56a608c9388449e4a1ad51a324c14892d2d505105a19c4aa8dd46ecf0b192928791932da1a354a24ac7304968b5495018a96925a33c163ac92879f2636f4de6c9e91d3ea624682ba79aaace4045d079aaddc5e4f567b1a94af858712169123a568c138845592794b4c185a9686bf20a9e824aa560925475622fa786096b554744551d4d962c922b671515163a8adde86d3)
(k 7 12 0x136d30c15991d23b3d1315543768a96c0498b254b0b23b435f85a8fe609aab3098d45438e898d4492c2c5564a5562a8ed0d4abfbb9dca193150d221f53d11d9ee2c44d0d4a09ea50b527a6c4887d2848ea635150d4abf05eb76a292d2e9e26c5293654955a8b745b62a6ed0c2954b6488e94b435fa9f25bb8dd2a46ed0cb111d4d95223b31a891da1a9566c7))
(br 159
(k 8 12 0x3540a564a8e5b150bf9c82354b558a8bf6ac6c4d8d7a89a62d55134ed22d4365af4b162b3acb69a78b514646d6ac91369aa36a5aac7435e9629cd75886ba5ab14154b4d8d71af4b1ae975487d0bf414fa478ad95d7fc3a9c2b8b4e454fc7b5da65e41dd7f5508f82955bba9c18369555923260ad79ac945894e59cbb91db3a5cb1a9c9ab657e0b5698d729d36b1688a32d454c2453c6c26ea29a8b569c759235ca99465457ea75ecc42fc1f53158b4e3a474c91637f4d8489929b0915dd6251c745e99ece1625a8fb1d1826a9622d4d11f6d246abd2e1ba5156b0126225c415923b3ec745a8c13e8829f63a98a444c5a69b5385fb126aa0abd20a91192a3051a8a9d6a98255491343455e9746491517f450e2915ea25af19)
(br 187
(k 8 11 0x24a8edd435e02c0c8456a3a4764297286a892547463c852edd22a80a3a1af0b34290aeb4392afc2badd908b18eb4c90a2a12f212fe4b4123a929a615d80c745463b3131a426d24d7060ad6bc2eeb255fd54aa86bcd64216b5559c2fed6d78e91109b88d545d555a885eb5da71d06edd63a889a735988aa91abfafc2a4fe2a4b14b8d52042ba54bd10b60a3446992aacd57ed71ba2d436afcfe48535b2b1e4b4b)
(br 199
(k 8 13 0xb36dc6991d5b44b5924b62a34c9b8edd76e5fc98b248ac074ea70ddcf94e2cc47582972174b192809554065a8db4ccf6731a56555ba8d54f4bdb48bd554a5b24d3ae8bd0d3b4ab72d2d29eb1a1b369c3d760a3246093164ab44b52e28599245415f992d52960d392d2c4e2fcd3adaf64234d514844b9a72512d3252e69a1496cd62a2f4a58d14bcb4546d2909b250d7abf17e2fe9623416ce23f8ec6b4bb240bf5289cb63fb4e3ad72b64767aa18dd4c6a25566a49433b24294b54dc74478aed72a2bfc39514d4489af212da6ec7498c6c6b864db62b254b92124226e3add49696c7)
(k 8 13 0x10118291122671ba36501a891da1afc2fe86304d1a894325a8ed447685a5c4152d11d4c5255ed84a1ac57e2170528696d71a634c6ec2d3d14b011524c521a8a164c4a169e1d2e2f52d20a5f97b2520a4b87d5fab434cbf09190d4d1198b24908b5698a15fc054e5452531654662c963890d0492c152d1214c6a25a54185a6abf18b92a42d317e326fe324859a6bd82834e4abd26a9ea02d590d2dae42c6717e49672262a524a7d6492d5049b29602a720a96864c8696495215a52d12d9aa17c32434b5f98b69b5c7e152a731c54aa331076142bf53c0449498aa263d042c6a29acb57e61d050bf5657a4d5ab21a5b5cafa7))))))))
(br 151
(br 55
(k 8 13 0x2cc6092b5e89ea62bd69abc64a6c4ad4a2cd1a13658a8c529314da86b36887d2cc9b608a526d9212550c9b52acc40546b1162123554752552afc4d9665097ec1025616a516a9b51b26ee771924c94618cc90753f85ab44eeb305ed462216c5e992732d62aa3528d11ba988dd9595abd30452895c457a0e755284b360a355e1015aa9456ac4c10b694b5f12dafc952156896c55215ab25373708eaf473488891cc9ba9292b254a2648aa3a4f4dd2b42b66e7faf93122b37a886ec7686a559842dba545393249938a443e8ad4e4e20712357ec92b53985a9546c7)
(k 7 11 0x9b0b53544eddd72579dc5c87916a772973127a990eea54d86b1cd46c716715ac7528dd4449c95aa54d8b91ba9917b1113f6ed6456a0a6e9014ad6a1ba376cf2b698b90dd959dd7ea5538bf0bf34e9ea75798c639112955e2646ea941ba774e54ac70afd552b52d5d462e437502991229597e69a954e57))
(br 43
(k 8 15 0xb951d5cd71ae0c660a5e9eabc4425c73579474714623c9753d350829f52a509cca357a344b8bf25caf9dca38ee6b0b5508a14b9cd5e24411f01a3abc24b556ea5ab951a046885ca562a35d472ba816a8a731c53853cc58e9112e51a6229ca34c50a28d3148ae5ba51c6eae45c9ba915aa645dd415f94e2ea9ea3c51b1ebeab85a84aa34b5318e6af29c57d4b578a15ca8e8ebd11e3054e4b9772e460a3ca72d82a902b9354751af010aa3cd3c608b23069e8f0da0b2bf416bea38b53babc55ceea7172304bf478950b595afc2fe563b2ca5cc62e45cb1c4a9228093d6984ab052ea71825eabce650c5f85cafe5296a72c725d3f12b5c892c157a4052b5ad5c11eb595d1d46a5)
(br 55
(k 8 13 0x146dd0a1a7448b751951b242fcc951d9c95a4a2055a359b24b448c54d94784e9b32513a48ac42b65a8ab053641496a2ac157b5c35c92a330537425b2b51ab4b56488ca553d0792554b254b5829714628e8630532245621921ad2e47ab5ae49456a5c2fefe304dd9e8bf2c6868f0b1479cc5697e366524e65aa352b1c579a65f9922949b05ac5592a3b39194acd33052f3f09b28d926895e25cd12944d92b51b2505568c71a269ac5ba28c9731d6b47)
(br 49
(br 163
(k 7 12 0x2d4dd46452d2c8cd7c4163220b19b6922414b524532529056ba6cc391e194529736d1198d91b82a46ce295a6415ae9708f35efe17b05139310c1bcc66ee2c4dd2d5a6324b52870520b3d182193054899c13b3623a6f0e2342e65ab51359092add0c3050912e5ba5a848b760ab10b96ea644ad316ea0a0c12c656988c72d77636d9e5aa54ba9c1a2b5588b5528a724258caca7c14478f21cca746cf57aaf)
(br 175
(br 87
(k 5 8 0x2951102d57f55c3a5c4f4bf4545faf6224b4478b136a8abf528bf245452c45fa96b2d7)
(k 8 13 0x96aeea525aa926452835e4a95a95920baa52649d5c9dc32440ab51a15ab94e93250c56ca52552b1c16b2b5282d8dac11828104096cb1609531116254d65ae2b4b50e20fb1549582bf37435e4a829324152d58a044b5ae42492a957e6ec444957e9e9635963a3c1d64a54a9624519829324153d528589dc8f6ba6c6ea0a968dd4c863a445fab4aaa724b5a64b4b4cad7e591395f8388f2bf8a96d4065a6c894a4a4ac5572d75283ba5b434645c94ad30b6a5b2b5c92b52afc2956215abf53eea95a32155cd969c3dd65a4b51982b5d922aa80a332d058a3d820b152b5d722e43f939b4a957f2b03f847a96d3255fd3e222c4bf62d1b4b4b6a2a9e9bab396769edc52962478b92957eabcac5154aae858722a7b051a1733d95a32272a52c4b996b5eb297))
(k 8 12 0x1baa72fc64af49ea942f54e4ba020bd47c957e9eda44d8d561d2f4b02d2b96494a9707d4c54a5ea9d7f3f14e1196bb54a54bd5c27a94a86d7109162b94b9a6a7ab85aa2a6eb24889936952c16ab153cfc202595c8d56b864c54b553d5f4e3f092a2b550a592da49b6b8b93245894a2957e5796464b6e6b192496d22bb250b964c56aad74b86ba34529655759387192809018d9051056ba5cbf92da4928972a4bd829254557f555386b4654334c46aaa69a0a8cb5cae92e8aa6a699212f4d126a193095292f258282957b05aa8bd2e632a7ab93114abf26c16b7f9a94aaf0d359e32244b598a9e7f77)))
(k 8 12 0x424d70a920a9d34daf77192414ad2f58e2b43c97a9d265ae05520572d769d7c06f5f6b857e8e48af4296be7363a3c54a965b60a416324c8a0c14b283ea3d5b3d5285d1b256c14b5244a5a383264b4b092a9492b255a589835f10547d1dae9b26a52abe23c35d7dae52cad414b50bd2d6feafa3c239ce8eaf16a5e95e2f4be2fe6b1ccada3c4b6aa56cf4445231911e23efeada322b67b5724252e628cd1d8ea3))))))))))
(br 151
(br 152
(br 94
(br 87
(k 8 12 0x2444ae7b392d488d1455a562e45ccae8f210a2a457e2fd265162220b395154a28a90b4cb5a389cc14b553c2c90a4a24a614453d1459ecad1b41945485721468323b5d5153968adc6e93d415224f47d224b910e4dd4a88afcdda295528e2455358af34508722438912830e2589129127cc2a9c14a9aab2590aa43754a0b3afe3f3daa8568ab6ec7c6ec760a2945ba8e9496f5b63b05d88b742d4616b2de3aa3c142ea2e50aa96ed56421531b0d3aac868b51)
(br 82
(k 8 14 0x28c85b65391526c8ab18f0b106a98f8d931e375115685a22173518dd745385cd46374514608bc690a112915493b518fc1451453ce6560ddaace420c42ab60a216bf2aeab518f89c9224fb4c1bb396993985d554188cf45a8894e4bf106b5a5a0a10f5d27b396982ad4eb52975da18a31bad931c10e5b9665f9138d488b75198f051ba9e98f55a8c744fa3a55d46112ab2a5432aa446c70b6c847edaa1d2d0bae8ab34c88941375726488baac2e8b25)
(br 92
(k 6 10 0x236699522ae30a16a35514b42869d1c192c742d46ab1d08f90a47d5355a8cf41928b34e43250a727e8e214d3085aad46423263653cdd5049f58c1a689b7a53552f228d0a4eb264a4467b45)
(k 8 15 0x53aba5f8dda8d55390da428d313242abb51aac84539464f89fcb94ba19a6b50a59fe0a326aa243051474ba192511b5f8895595190d55055b92169a1c4faa6888c215accc2db216651ce451ab6a227cad484a934c5593e518ab2ccc351428ea46c51a428da168a2aa9c91ba298455a3f535a8a39ba41ad44fa424a56a2646ea16a269d563a1bb4521647485a88d342d5d0dd85d14b5ace2aca92fe3e8ed4507559e95114fc598921442ab50622c21eab0b52d331f10a296dd4c8b7a646ea17626386eac6b3d46731d2724c89909f42933510bf388fa44b4c24d7e8b308c72fc43a9eaba984c8b759d44b151c860a13a41a3aa79674b16e16ab78e87f2a506ab0ab3453a514b1d554fdb890aba8741c2e4a91))))
(br 90
(k 8 15 0x29caf26d214e424cab53eac53a16908b0a9ab18ee544e5478ed4c475261dca953475488755294d574aea9535122a955c8fcdd32bf2424da3a47d1b24a5c6ba9c9d54a42c9123a4da7242eba794cb1c5556ed90b18d8a58f91f828a394eb12a651a72a5046c9b4e4c2a9a4d4ed32921269b53d0c415124d9225695d4e69251d294193929482a6d4eb78e856adc2dcab8e90b41a94a9a8a9114e58853c7483529555753f162415156e9b92b44a594334e9a29d5623b0511f9b94eab5289ab1c4e9352ab1da6a0a771355763e34e4229d055363b5315a4e8475a29da688982a8d3631c0f27d2760a5363a770d390a3b5348b2485854a16752168eca54a12ba28c79ac2d324849d46cc94f921243371369fa9d56b9)
(br 86
(k 8 17 0x11652d4fa8a0ca8c7ca523ed1052d7535085957052952264843a95b221c43aaeae139a5a1d8f511052bd32a98f9514d42957e4d4a563e5421ea2b98d848afc4fb1c2c53657a8c58863a6ea257d4c2ae6a2aeaab990b744d429d495bd549096eaaae57e13543d54d115590ae556554851365f94b63dd421d7e2969f63d446389f5cc8414ac7a8ce5ba296a3297530b710a9b909519cc149c8aad4db208b5caa76f06543972a9d46421c5434d546ab105a893608543a6d46556a74d64c74112a7d2d7e224bf31f561925fb1d3755d3f5194b0b1add12a7aaea631c55a8c558bf29eab8ed4c4d95628e169dae8bf31c3253657a8c22c8316ec74d95f53192326e229e4f99c8b55ae64325)
(br 82
(k 8 13 0x8726421e9eab13d4da6a26cab156c95c427d369ab66ba15669a6e73110aae54aaa642aa87a7aaea255c7326a85d3eba264ab90eab2a6731f1512735d0b9aa8e7954389cd742fd2b5742e50f55a7e55322baa2b4ca9b8c6c2445fb1cd11060f3b153d22122834eb263f050a7aad7e639a221cab648bf264ab4153a324698d35c853aad929dae8c732443a9e29d92ab6c89914eab18e1fd93050ab6494b63a6cb70992ccc934522d39cc7485ae2558c92ac698ab6e9930ba2854b242759214ec9a7aadb325)
(br 78
(k 7 11 0x52d0baea369b29a27cc9aea14136c9ae91f46ea335064dc5722e6820b9baa643b90e3466eb18dd142c522216912169b6493f2505bc94a7cd45bae57e2a67f26c2256eab535921725b9fc9169c74166c78f891494639129cc759305)
(k 8 14 0xb95449b2a49f94e49487549215c8b92aa92aa537710a7a735554d344393617e649b232552875366a2a42bca98da6c9ca44858c92e63668a1c68d368a1a290a6ca92165490b69a464ab1155a692521d4d10e5569aa9648b8a9a54522554a392aa58e15163a44a95ca7c242a12a536484a92c522245a20d1b1a7e546aa54e8a912a688a6d9213f48ac40af90d1457c9522a95f885514ba885a88915f92b245a72112b438a2a457ea95caac6c853b1ca9428c736463aa45f9d6aa1669b2a66a1a214e915f98e5cc6e8a99136579429c8a11a65fac5454e4216bf5898d48455c7d9351488b134d511a69b2bc58831a889157c7c58c955209f54b1c0b78fa46a2d1090aac1f506a94d9555143754d8f8ab2c63b5148b250b05))))))
(br 92
(br 172
(br 94
(k 8 14 0x2ab15484a796695c44c91125469e2a34f256892fd5c20e8a4b63e28b5150e4337121a190aa723613b1d23a8dcb458e8695a3715c89114854710a9ba3f1b3995d23e83054a0e3f1b0832427318e364768f2b44adc47515c896d1a7574491f1bb2b46ce64dd2d2a49bad6d322a8e92b47c5f41d4446e6f5fb18a74dc5455731e7b6b23f1b0dd599572ba79ec2aabf3a9226483e9454ceaa8922b4f16e28355548d1296a31f091c8955a7cf4554a58a8c96dca8e2e9e34d13435597955455643432f25deaa2dca38f921266a8c76865fa5869aacaf55c5194f9f2a2a28d323ec98ae2455642324d38ed1e565b4a3a2b5516daac7e3687121aa890cdd564f49eaa51b08ba1a5b2145542474516a2a1c84a8aa5ba2451b12548c84a1c55929f)
(br 175
(k 8 12 0x375691ba875b6ee2ac9fab88d25add2825293eb52c6bf63c943e8ab598c1aa93d4ccaea8a96a1420eaa958a14faa4a888d4f68aaea45aa10627d3b2d059a967b516ec44a2a569b84fcb4648d54fa57355ac6c69a5a59d3331d8251496aa2856e85bb4c46d2b5292d5bafca8945c5945b3a86c94e82034f4fb1d6b1d03257f43858bf354c9b38c92ac4ea6d2523ac5a174331634e8648e1c2fd4a4adaa4ad93674393d3044ea4ac931695afeae4b4bf3245fac24d6569e87f2d32b1929ba1e441374364945698b0d0cb0cad1b5fa2464a7d6e25aa124aa1b248dafc10b43495929d17e42d9224b4f4fad58f15)
(br 85
(k 8 15 0x4b44592244afc44b4c50537a2aaa9a925456fa49515b69454d55522a53c9f92df460a2b6d3e95169c80aab4f27e7a1125b5075515142b249f9691127c428fac92869ad8ebad515e6995da88d50fa89a289ac7caa95595c8444a7b25548aad3d2d0b3a8c448eb4ca8902c942b744390a4ad5229cb72fc4acc942a1e2a25a8e9844b63e3aa56a91519693751a151222a55d825fa9c4588e9932d429254755725b3360892cad52874de9ea52e2b18dd9586ea5b554ad015bc3068658cc99ac7e6e4b496c5426d831d25a60c854eb5)
(k 8 12 0x55c6e9a618e5546e16a51bab11615a9556e9aa9f1a627e2a13ac913abf34c698fa8fc9447d92183355097e69c554a24a8f8679b18c4da97536a892a6c69935a8cadba27c53eaad3256bf095afcd352c544f52d508aab0446a457e27b55142488fa9ecada6d50d3abace294d1b194524292aa453d4a85aab772a871a69685b87d5554343b4c8d982bf0d34da57255292112127efb454955d10b6997f3d13d495a6b6cb5aa54488a4b5d0d342e4b450a33261650ca1a569ed450e8528a5b50b969454889ba952da8a7427e5a42e4aa96e88ea4a64db44952d3a9254b5930b25a4b4c990863c9616a1a7d6b71))))
(br 162
(br 90
(k 7 12 0x55d47136518a326c51b88a3afb245397e166822fca1504ea46d4128652a5141959ba1dcc74ea645185191b4dcb6e259cb3d049ba8ebe4ac8aa169b0c2508c69497494a8d4a4c9ec8ea5a4851d2669e57d35b095f4a4afa82a59288d58c9d23a90cb68626a52c6e6e4d495c54a38a54d66f1b6a84751b80955a0961404a35f64a7c52e564866e4b44765ac910b350c996c854eab)
(br 79
(k 7 13 0x48490a3b47294a391294935548914ac22a54d7d358dcdc4dd532d508b1a7a52e6f1122290cd55628f516eb54888e25494a50d3a4dc85cf51550848c7496aa248c85bac7092a45aa2869d28715125475228a93a51af89b46c4dd2c8323a4d82754b1da58c78dd7d0e13b0b52c57eaaa5cdc4ea6ea5cacaf921a5a6f435e81f5aa4593751c845e92b151216a97a8ea4556c9)
(br 68
(k 8 15 0xb75fc744da344ad1a648136872debec92fe3a9d10a3e96619258d0c7d85821d924197e9d8e8469f4b38aa9464842aac326c229cb74298f0b0a7b4eaebbd2eaa24448b24fa5983aa944396e5854b21556c9a18a3b4cc90b764a1464d2d41958c920d2b15ea5a56b71216494a52e22ab9baf49487d55952455922a68226ca5aa51a2ac8d2c2a5d057a324889464da4485ae93751ca39529b0ab9ba165ad5155162a5928a88e285192a3a463a5054306543956c951e42dd)
(br 167
(k 7 12 0xbf2bc57d7363a6c3262a6ac6c60d7e4055e50c1931d4ea3777638c7abd2c46ece18c832fd4e51d3557cac6e8afb262a80841a9c8ea2b3db5858cdcb3959eca18c94d5114851553aae544a525aa8d9ca72a357c590124464c855710188cde965545856d9a96dc1cdc64c84326d234cc9aaacf1d95aac6e92b649554048894b6726c34d4aab2bd0e2364ec54a0992bd1922764a9ab754e29c69abe8f0b)
(k 8 13 0x699329d2024ad016a97b1b07f3257b211aa17a4ca8caf2b98e085aac948e2ab2b4f4aa9622bf0694b43253e848b7448afe870b1a614ec934c53b76c634d367b053d5d3d50c24a91aaa832b699012451120248c2d2b2571b5f8aa9372552442cad92214a923664a4a9115e92a87216ea1c2ae50ebe57518528835e95d4e5792b26c6ea8c64a9cc73d8d30a76997f2b2031b43890d1c296aaa08bf808bf2f66f1b26c5cd7108b2764abd18f5f6487d29c3e8a751eaaaf6985726ca76ec2c17a591f5922748dacc9b6991d10a9117b2b6e9ec5f89eb4cdd858c92fe363748314ed7b4cbf95a1f7a73)))))
(br 167
(br 79
(k 8 12 0x4b490a4a912a42acbd908ab14e832be4d657378a8a5484ab8da5e94b154589b9fc8ad5d334e9114752516b46eee4dc552257c4853796aad6ac922a325519086d485525546348850aa4831159aaaeee485352e71115188d2c4d5518aa432b2da326a31b9b9152c64851735546ae48490cad1ba3b54376a250d5157e5a4b49ea0c2d63a1ce2b5f1215aa7a7bb588d2d48ea6e92a0c2d6429aa4a2d63a6b0b58e8b590a6e962beb5173afcdd1d136555739b937b68c9a8c5636c7)
(br 85
(br 155
(k 6 8 0x294afaa2c91415756b352c648c4432555ae955a8c842b66a64921546234b155a8955908afd545e95f56d44c696aabcd62b2b)
(br 83
(k 7 13 0xa89a72124a42cb4286d38e8a150ca09a6872fe2a10b012a33d31641a1cbf444c5c946090aa1c765aa51ba1931526a64c84c1aa845c552122ac1a08a0a94c95aca1cd49ac845f96ab4909439693d2b54354464c8458cb51642af4a09a61b51d9689a92564cb642b5)
(k 8 16 0x10164a235111d64d0c2db15c690154496d0e436b046adadd90a2a5563b2b192374c9aa92d1f54a4ac8aa175550c609531f15aae9f44b63f8114a42cb68110ac9b48a19a6c9205221a692a5b8115a6e99288d56422428eabe7f2a44448aa3b5152cf43266648a428ed0ca89522a2a59ee2c1fca934eab2b23a0a53fc7602475119e84454b3d8583764257e2b55091a89831d95ebc8894a8591d456567bb392528234d2b153745449b34e4234d8b8ab243064a8e95d1a645da5338aa94a8aba8a8aee044969685d56423266735bba1c2a44492237358a59928b4a951116aec84fe2a563223513057e193550d59092b42e2a8b085c9535a58ada0b045564a1032b90b4d0f57)))
(br 61
(k 6 9 0x1150dd284ce28f3db585099e56b30c11d43ab244e90abd2e88d9a2dd22a4ea36c94392121562a7151648a948496963aacddba1fc3fb24995a8dd51d5f20ed6c7)
(k 8 15 0x454d511da1edca9aaf6317ea7142af1924195125ab1d7c64a0d8e9b24ac395e4958e47c92a449ad5caf31c28464a3b1f63a6f06294af0d5aa91da1a4a3551112d2da9435525aaa8735d78bd2fafc2965a4e8a92757e4d95edd34cc74b14a5a7121c42aa992862ad32a50245490d56ce24aa51baca8d319d549a98b26b93aa98eae1555f98c18da613531a95825b03ea94bf31a2d4e5546317a831358ab4c4d4c622a63374a1af9a62757cac96a2a1f5124555530e69e555f0fa33d988fb74d331c6c1fe2a455220c192a2aa5b4911202aacd6424d88a98ca134c4d525456aa69ddc5ad1d5e45490935a8b744d6425552b8aafc9aa2ab5182419165717a528bd296aa45542455a6545216ea1d4f0b))))
(br 79
(k 6 11 0x1212442364ddcd4bc18f61438a93a48a1cb7af9554941ced7435e838a441b4b59a87fa1936a755b249293db18b54d88d9368324b4b1789b20d4ec7)
(br 85
(k 7 15 0x4fc81444c914650d7a17a7f56adcb38409929ad0d494f6e61fd461fd112a2c95e88b0af2d07164a1499b054a8710a52c8a97e22a856493560d0d3d5685bcf45192154593435e91c455352ce4f5355463ea54389e936a717a52592375028723e9ca897e4ceaa2bd222be4212a6d12a859685296f2d25aa316eaf15e914388522d4e8925a41943325354d93550e42b5)
(k 8 14 0x14b26cbd07395b24206aa2b46093a7358ebe4fd498d95558c28e8777a5afc2649d174fe5a49d2054746ce6d326a8a97a4e94a2f4b713abf9689d27aa1af5a613690a14912a29d648c9192699ba9b16e50d7a0d342e1f5f4b46c5f992a5a3634c4cd3a42b2537a72384b50a9b2b49d0634eadc4e9ba256a1a75a6990c22da364d8d3428d36092b46c969a69b4ea94ba324a1ace5b947af101a38a7a4c6c5fa2ce64849125a9d46c2fcc990cac90a2a57c6494b2d4ea6d128714a2dc9b8f91b4ac529674ed7c5a53f95af59228c9b4b5216e8a3add256984d84d9d469937292e946a518e69a656a7b))))))
(br 87
(br 167
(br 67
(k 8 15 0x96a7242ed26d23eaaa44a6ab24ada6a8c84555225550122a48a0c6bb9945c19162aaa555925a5ddc54556544d395d9c1ab21125aadde962947d2d290d5488a42a28ad31b076795852a35350a58faa556dd121246165446b22c82c2d5a23449aa452aadba2acaad2c446e22ac935a4bbd16ab0b928889a6544516235fc5aac52ad22b52253a8f0b9e911295670a91db7485b4c5546ed9e2220d4aab95af4a58a524d562ae1642d4b2b32b698a8d1562d120292a3a2ab25216d5b4892a2b0b2352226ad5908d52345490146c6c2aa8d90d2e5a243414b5424d4aeacf1124c3889341af420c7d3692220e6649492d2d4185a9556c1)
(k 8 14 0x34c5056922290e0c82aab33a8915105636a291223452daa88c180c86d634c549112051a8395aac5ccd3b58830bd8e8dd90b4e56414aaad49aa7ad385d1c555369a8dd236b5698ad0d645d2c5a9bb2b5e8548dd234a91829bc9d8cbb90160e4288987088b75254d7561825acd78777aa89127c6759d2d2629535169aac94556d311306a9c84404a126b55909352846097b5588d2cb48a516b358a9a3152a898240e0e432b55cdc2fc8a8a9b1cde362aa50b444953d414b5aaaf616a7))
(br 162
(k 8 15 0x2a48295228f2b11b4ad2141891485373750a7c4a9524f42695daa94b3750ce44dd3eb312a4ace627a9bb4d359cafc4dc7746883106bf2747d16e52e6f254891b4849d10120e8f2b0bfb492b26e2a4b6433750ad4215374f9351219bb4d6a29c52d6749cdc1129ca95225ac75251254ad6255c857edd0d34c922048d56a31d10e13e8d28e8e53c85ba34c891a65a9aa99139245262a48d0ab5491a51a44559469f90b766e374a5afca70b1846a26ab0baeadc11254d5697379290b27c5b859a45a641552444b14a9bb399eaf4359662c53624b1169896a9495a6ebd10624c9b2ae2b055b937162499569b22a5863a254b10958dabb159ba4a47458ca656b75a8992c49326eab22a95a7ad30d3236a18a91d5aade72d1)
(k 8 13 0x12b46cee4992d48447e9695a450e11a9155afc4549ca56955b93634d052cd2252c9b09ca956eab998a392655a6c9fa2a9689b8f94b47e4a454a31128395add6ad108b1baab236a22556e374ab0b33468ed3059891226ab216e85fc849156a341a2955a8d155ade5612b5bad64a51c8b087374d3a8cac4e6ce20d395baae7abd2aa2b63e021e56734e6d248a957e4949ca95561dc53cd4a394e9b09526c3eaaca5c952baa8958fadd6ac1)))
(br 142
(br 77
(br 96
(k 8 14 0x8092ab7181a994a4954e0a5a5d3c80d24aaa4aa7c181f60292a947b2debe49453a5424d4eada6b2424d3522a40b2499cb50e29f552872d5386896f4b2672d4e89e9b299a1c4e933969692d27d4ce965a4a1cb54f4f16e9ece54aab27aa1b4c2147d27ea4aac994a44196e949576d1573502c8fad95b97563d7eaa5995f264ab09310aab53922591576d0c696a962debe29652559f44a52d5b8a5a48ab1dd4ed10ab53ab4a693295a18958f857d4d2942fa3e27aac3eca6aa09e7d25696b70f65756e4a54ac728608352dc54d0851edb21f43e98c7b52aac52ca495aaa9e4ab5)
(br 105
(k 5 8 0x4f44f54358a1c92962564ab13e15550cbf9749c956aa7)
(br 100
(k 8 13 0x55a9452d3c57d6b6104b439265896a27485559aca296a51535a79f4a685854eb5295575527e528b50852755687296c7358536b2d951416f5f2ae7e5154b791695aa8b9d3e8ab14b112454518e5b89529d56a6ad6ab2514e24d6e2042d9128724f362dd33a584156e49973586a7872c696a0a2e791439054b5262d45aa5ab737e6cc39515b89363d2e9a20a43a96b70b1439751b23462a4049544a1ca4ac3055be6c438875bd4ebe2ce872dc2d56e16c7f5389d1a2275034f27d0e61096ad49165d4e2d56e48453e2e9f5355d0c4cc6f20c5a68f731134b5b8a5d252520c9ca8c224e292ac42e912b7439511bc932d4b12d2d4925525b260448b47165b547a5ade9a14a294fe4ccd954d3a42a1c409a24aadd571f)
(k 8 14 0x20a8714596a749290545a9c9ca5a51ca72260aa301e5128aa8c46933454ba44a460a4165ab7024cf248b74ee28a6f52e8e20a915bacc1eca352943a384152d29557435385d28b614b4a48ab0ab3ca9c55a54a2abb49aa8955242da9c5394aab96a97432be29556a6a52534ab4a5050ef4ba1c9492a931f5bad4928ad11a99295a22965a1e52528624d6656a643a9328290e27d1baf92550e96a56e844c048fc944189f8f25a52525af8b7a5a94b48ea48932224992bed152b756ac7))))
(br 82
(br 85
(k 8 15 0x11b0525aa3106ad4040fad141ad428c92ad438a4a916888fdb4954943712530a225f5ea2468a92414a2b4e7b3905bd143f91b43b18469644e9f4be5246141449906494f36311a9a8fe4997d6a34e721bb432876b1a63e88da19b45fad73d1923767a61d63a1e2c4445a97e8daa8d3b4cae9ea70a8a44c18f8912c97e4051f418a33644f4e2595684eb4427666c13e81f5923252d60922712a2a191f13a7d6489d4b57e7f2344a94e304c93eb4c3e91a47c214fa4ce3e71236a2312304c9429c48da1e2c4891a69880d542fd1b43bbd2cb494e204ad3e83f91b69516cf2ba78a30fa5f8614457a7f234a28a320a916894b6cadd12146711bb351a2a4adc3f96e69cf67287)
(k 8 15 0x1927358d4918f4f17a18f6353da215f59b1c29ea2bd6e82fadda73d0b32dcde41c7ca896e598bf5245fd44af8911e6524c97eb705fb06522fd0e8daa8648875fd44538bf43a369f1b0c7a785fd45351825f89f3ba0a2fcd394c96aa18f4909363c95662cc92afc609455fa1c34ca4ad5a260ade860871fea2c711b4720a5fade3e2a3552ce36143318fe51a1d470fe49543bb8c586ed447746c7c5191b434385f92ca1a6a4151a93a7b1c43939829252f57e106d15aadcb74b05f5193e3b817d5aa327d0e1fc8d13e3067ad320d4e8b11a5994628ca7a7e8e2d4830bd41a7d4e0e76911215a9139af4b1b4c2fc73af8b4a8b551a34b1cc80d8e525e8894cad56e15a1cd7a20d4e4fb242f88b5393ed317a6e858b0447d82730c74fb4967a2afd0f2b))
(br 72
(br 105
(k 7 9 0x29c43d1c5aa8ad1155484c2524a8af355b4a545154b10eab5b88753d2b53c942d5a22ad2a37455b4455aa6954384152653cda53d0eab539515bca8abb6ba3d0c9594e1733ddac9caad6e29c5898227d7b4f4ae8f3d)
(br 161
(k 8 12 0xc94fdcd5f2fc5f860ad428d7ac911f5bafeaa0b15f8bd64adc87afcac12a95a1d7e1a24a912a329c9f64a2cb1905a784e92ac908d2b463050bd828931fd928918264a0ab55b8c12d4bb97f05374c953882b4482ab411a5eb460a545216e91c1c5261ba7164d3c2feb25b87113aa364a2464a7d0eab1925f8612345ea8c9f15638afc448712369e2f53e2f5461568d08d5592b514a57f77438892f451b24568b6bf0b6b51554951a5186492c6128d125aaad6e21d8f4b)
(br 175
(k 7 12 0xa32cc9f15a59d622f4c90c91e4c1b39c422c8388a35564acc92ce8d5195924a4ab253e871324f8bf0b33db752546b1c608b555444aad7e17eb30c94e864a75125556aab928d11639caae7a1cc9d12ac12d6bd2962c6d944aac1f53ac90ad41ac60fac139ad656b7)
(k 8 13 0x1922b4d14056b550b331d822b6aa494c751d6b4b0ad5e95d68c14aaa42dd0ab92873224c116327f6d95a36bd23e47d255eb248d8b7e2c20c7ba6a8b63958793244190153b0556b5aa8b6cf51b089292b5928bd365399eaae0a32e182ab998d13065355156b319758eaa59cac3052bcb8ad3468f1fa5adc5b42b5a264aa74917e1395b98f6b5e8c39076b16e59aada33d82843aac638f621ca755cf41573d82a542ef4953efa31cbf27c5ed3ed3456e8c715b6d17e6ea0a95a5831d5ad9344445564398ebd3243049eaf57e21d3d17a89558bd47d92b715a6884cb44c1558a4ab4c11069eaf57e64855c4455ab505055a0cb35e992856ea36ab51))))
(br 67
(br 149
(k 6 11 0x234a892a2dd0aad9095f1575511a53455d3ed251ab62a57d3ac90b14eb44346be4192a5386496e85a294509f3c91355099aaa54a39925bab6424eaf45e8ab29c53af6d215653ab429cb7aaa5642c1)
(br 85
(k 8 15 0x3ecf46c9471f192499124f8c1908bd32547430c10929e57e60d56228d1214ab4c309465f98247c3ccd46091f51d0ce212645da48fa8c51a743091f51a243646ca4d5a4eafc92925b494649543acaf4fe2fcc14694f69ddc9a9a630469c953d3e8bbcd4d3aa8324fe4ea24bbd8c9fa1a9c429822f54622b2d554aac7c3655a4eafcac9269eaf44053b5f3f85f9822fe7b114690558c5e992b1a24ac9934f1056c8bf56428cfec944e6e876711a13b532355a80853a14a308126a748e2b495182829a73d9c88d2b482a5a2b51a7f28ca487f4cc9a3c882a05b25ea7512b7)
(k 7 12 0x5397b05155469432ee7f2d847d1abbab4a1a9d461f5554fb244855a192ad468d9a1890d0c95bb95550cd3d8d4ebf0b127ebe09d5fa9cafab6a22fcafb256f1b09fafaa227ca35b4b7928d930501aa8d913ac728c15a7f63947512da10aad2772e2b495a3ade3e15a126ad275b2bf27c6497aa30ad2f53e13546a42ad112a8a52b15f9477708927432526ad25adc28d5a27c9335b1e874b)))
(br 167
(k 6 9 0x4f6a2204c9a1aac5991b10669cad3f472e29e8dd4053da892b1824987164aae862d4c92fe6a256dd4953d69a9c4f88d57cf624e3616a56ad30149492a86a88999aa4e96c7)
(br 177
(k 7 11 0x20c4cacc364b559cc75985aa354e7b09aac46eaceb33b87f1668d638969c4d353a4c80a3e8d91f15a4ec96965556714f2907b4aaf49995adca591618f4b928d39e84aad469a9e569f2daa1860da4414a2b4e7b39202c6a8a891258286897c68a02574aad56e0adb4a725ab0462e4aa1a56c93754eab)
(k 8 12 0xfead106b568841c141b53aab64880a4a9327582b711a59e362db25a5b1c50c5ab4f0e16aa74d543a393d24aa1d2c4a8ada1a029eaad1b5b85b28622539a8aac304c92d6aa50c31cac95e5e9632431ad45ac0636274aaa0a314e41fd92891a215cf25192ab555adf165f0abaf9452d5ba156dd15f4d6c23250a2dd3560ad6aa5ccbf34c688ad3456e63d2c8b08085f4aad4895b8b513e449848d53aae86126bf286c717e649825eadc8b145a18b59a8c12256eab9289322c2a3055556eab8fddc6e98e6993e32469cf46ec7cf62d4c98d8a3acc64a9c569324eadc14f4d2f5929f0aaad45eb256f8b0d353e7e5609e8bd4e69a4c53a7d1673)))))))
(br 146
(k 7 11 0x17e5a95f2ad92275b30118fb99b2374c7dccd9aad04648d93e8bfa1ac42ae023252b6889f9a64ead4859a6bd31cb2364fa26cab1a72b59c542ba4397a9f14f71648a92152d5744b56e2dc44b4d7a5916e5f9927daa8bf17ea7aad6711)
(k 8 17 0x203435245f97b3d1476a97b2b05bad4438b52756ebf6a8bf15f2643ea1d8e2656616748a1c995fd5431d0a9cd25ba234c925a24e9ed129296a6ab50a75894963863a44bf3245717f498290126cbfaf85fc04914cb744f8c6126bf4cb541cd6e5492da8ad2bd9b8a48b534c556cebfb6ca42756f390a99cb742cdbb3595c6c5589d5f89f18c27672a7aae6e4e49f2ccaeafe7a1372acbfaaa5a10b20da69150cf57b110a720e56234c92225b96969af49b272ab16e69cae6e11ac92a228e56222b4c6d2b9baf52a0a14d8918ddb426ec617a930bd3a9067d8dd5445aaa2d453d3d93433462f49d42cada22d46497f6d16d5a99221d2b2ad7e8d2be16a64e766e9d8084deaab34e49bb645fb5455cb74a89f2fd4e34ca19baf67b15))))))
(br 163
(br 67
(br 94
(br 152
(k 8 14 0x8ea9c82a0c105a8a429ca0d4620d6f1f09d36890adb053c9422ab21245ba122dd1bb1117248c64b628468cb4489a30514e4fb75062aa9c85b4b7b9acf3da2c446e868d61b9a0cdd9eaa65cc85a70b13928caf20a6ea655258ca31baafa8836506435b8a134cb1acf3d2c2b6c14297224fb749e86ec454a445726512169942828d96ea661659c96e4496ae6674b12daaa82554a6cb4a9947051615cb76421bb4529b2d8c8163754b60b21a1d6c27dba5545c952a5699432a4b79982a543dab74509ba65518649a60de856edd45099208353c2dba1426ecf4b969d564212251b242bd72d34b434d6742aea52890abd4faab76a22c34b1baa30a312d51a0dba69c2c16ed39e841abca76ec868b2b)
(br 142
(k 7 11 0x326731f058a74c1b08b0c6445a34b086b46b1c46a32a3082b78fd2c6e92d46890cb5731b2aa28da218355514b2ada1825b539e42469a244952dca760a0e3247c459068d46428721c3906a7121aaa8ab2a8c246aa57e869f6e84870e41a9c6e951afa9641a7c4591f3da8d9223c46af74f0dd10cc69f1ae4eadda72b)
(k 8 14 0x11f29aa296d20d3f190ada9e56eb34390a524a63f05167b1a96a18b78f9112b4952b2a2adc8596dc3a9e572d02c68b2d1192868b21858a5ade3e4b55912169d16573d0346232b47e5a2b32b47e7a1ba85cae8aa508d374838f855642dd2aaaf90610755469a72d95858aaa85cb5291073312d419291a32d235a653d552cf191551f51a51c85bb2b25a34e4242e573da2abc53d5254446ad242d66322872153da64a5330a94194209d4f2dda72ba28acd554508334c69d664214321a2cadba2cf454cc5395eac9422bcc7566ab1b162698b1a28aa96ed390828c5f5493b5911a54d3e2234c8d20ca72dc4ea8469a9e56d56372b0accad065554f8dc7cb1863c6e9f439695d0a563cb42176996d8c2ce6315f55908419a72195d14374d304fb76174390a3f4f2568fd667ab9)))
(br 142
(br 149
(k 8 15 0xc618d4aafa5c50d4a2b56e146a2ac4b746b442756e15ab113ab74bb042c5a22dd831911aa4a7a22da2131969b5695157217258cb4915153ad305ca7ca72dc5b866eeb5f3457351306662229548a8a1067b51969234b729ca30a8a76669089f2dc42d36d24cc90a7ca74698c25451a151a2d29f29c5393aa39ae0d5a544a31ae4f9474b09d6b87b4f9475f09f28ebe5d46bda44bd16a21ae9f29ca39ae0d4ac909953a9e28ab168844917831727b14d48919c3906a712225d83458b93da7d92dd)
(k 8 14 0xd12e4428dea9b2434d9260973211ba4e592d91928c9ba4b86bdb6bec703d90a44d859257c35ebe53b2505a18c9989058cccc365621632d6096d3645365a9cda56e20aad2e58f1f2326984e6a64e546c9192b782890cf69a34d1994868a630513a60c6666415198f853b2458983191ba9cc7cf77b1921736519260d8632344c914ab998919488af28c57982b0c648ca5296a342636d64895325625b496a5582325729b096b496953505b69391b268a5cca2b4954e522b78fd2c69ac6236cea48a5aaa522dcb1304639922b49560a341632d246be94ae6871b))
(br 110
(k 8 16 0x52cc54512da18a90a354cb65620c52cae8a4ad3526d1913554850aa656a5c7c9aa3f5344662c92724b452d0c90cf6121924f92319216a5c7e6247d212aa52cb490cc55ac709f18f3d4665a35642153bdab721a1967243438d9490a7b3ecc20d524693253abc698a3324a52b6ce50a872d1a33d27a486ab591514c94a265a264cc4b29122c4d513e32c851bb88b0d9f074514245868a0caaa1690b4d4e48490b553e25cd320d5f4f959554d48d95a3da9498a644c8a5389414b4a554854dd662276b2a311b6aabe3eb9)
(br 130
(k 7 9 0x13d0d78f86bc7c89a491f9eadc2a491568952b6864f68a4852d297296bb5444af6ad96e516322dcaf3364f6f74925a244af52d2d5ba563ed106bac22a75b98d0e4228e325256d2f73514bab94b51cc63ec9)
(br 106
(br 92
(k 7 13 0x8dc7caddc45f5a659cc9232d7b68bec847dac8c9242d3a7cac8cccca18b6c65af2924254a124869f35252909354cc4690b298c84a632bea34a591bc1a536d95d148fa422ce48a9f2169943485458ccf46997157e169e89721695c84a38f8a34ccb1cf428f2e2f8aac84a3848a3b6a9f2b8885f2ceaaa576923eafd3c60ece17eaa2cf8395d1636243092175f09f57d5b84ca6872d)
(k 8 10 0x4f51148454c643892b5493352cb4909332a6325a5214ce5a9b153091835355b46e5a84abc8caaa4254a2232b47cd32aaa110638c65522931f2b68da3e27ca395c255ac915d4e63e4f64220321292546aaa5c7d92555492bf3d2d36323e88db65a4cc5265a9ec2cb6cad4b8c8b692128d36a5cb48da5a69d0c0ad26b26aa0c24ea54ad1468996cae12282aac6c59d4b42d6557c653d12a808e6bd89752d295349a4e869a94d744cae8ab7))
(k 6 9 0xa542d4b46c8da128d2164a90b5890b528a923e8546b5c4e63ea78c7848a542425749255ae8d58b04aa8a3858a196f2b28451a363ed12ce2dca395a96141a1dd63653c53cc642c9))))))
(br 79
(br 92
(k 8 13 0x4a48d1115648d95a969484c994758cc7485a3629f214f51a25b3128698c643ac85ba26c15a754a65b215a89b11a3ddac96c6d4b8eb1c242b5969ba4646ba972b8e890d14a51215acb6e246c959438cb745054b8da329aad416e31a766a2746bcad43529091aea1a74b52452a13b2b1cd4622e971dafb248c92213720e9e42ceb552ea32d164235d2b4dc88cc445942b10e6a322241a548cab250e9e11641dd4ad98c865a2c4a34844452a4693141a74918e8c72424a9112552196a344890b63a842174f908a7c855248b767abd12b889378d896aaaa92aab58c93713796c44515525665b195191123696c24914a8a2c667a1378da6c6bc641ed36a19598cdc4488915084f6962be6f4526f4f46853e561ee6e9eaa46141af446e6aa19428c9352bb455aa642872d8485acad3da2ca642d5)
(br 94
(br 142
(k 7 12 0x119162988a2b4cdd9e8afc666657c51a428ba1dac35e661af3398a7b4b15b1b0d320f2e5388329f3e296909628529452cb138db44865aa713d69a55ae4644196246d2ad316a9086baa8671ad6698b755e29cdd16ab10952c5bb5f11a831ba98b4e9f2b)
(k 8 14 0x50e4305242ad07bbd8d3b08d3566862d32d95a162544acde23550b0d2e6e2675115282d149bc85aa5143ca34a5d64aca8ab14865b19054d14c74ae2234c4192a4ac69cdd2d50d164203ca865a90a0c48506a728a5154da5cde333d13da28a2cf49ecae22122958da942ab2d9584ceb258a432d26e94ac3058c9192336d5667a2424855258cb52915535e973314b56ef23034b6b96646eaa2c2c0d2d5b2cc58459d7696adc85bb370a91632d8c8b3044a36aa59c85bb2b2328888cacc831a695376433da2856c6c9695a485bb2b2433da7abc151a2aaa89244af2aa57cb64228a4de42dd29427e474de32af518d315e6baae2bca350e5b1923214283698d34895f219e899945589551a745578c728d4b2d1462aa58b4e8a34e721472d95cf62331))
(br 100
(k 8 14 0x145424445194d921a78a2dd1aa355314da121cc8d9094c6969b31cb48484da32dd4b42d63253c2b5ae9752e571d31e0c88a3246d19a286ecae122d4b5a36b15654b09529646839dad46ad6b86ba54893748096958ab458ab2b5a7cac4e96e5ac642c4918d851dd6d7438ed7c2a4c0aab216a8a3989434c6121ae88a544aadca709158b7445a565b8854689892a854dab4909314854e4a834ed295489314dad63b4d23a52c41a129b46415a9b84c6e6e465092371da184dd6190a844293a8ec64c2b4890a32d71cd4705)
(k 8 13 0x1212b61324ba59212435b3dcdc2146f2596912e9f2b1318c895abe4252ca6932a7cae3ab5026d5a4f53754c86124f5194466252d4f232a5a6d438eb1c4851d8284dc8426e42296369ec1426d4b6ec758ed912b90829a6190a5612214a54268a136acc8452d2b9093a29a834ad53192424149d2a63220c9b2022a5015566f1b1194869a2a6532b5792952d141371b9ba5623695a492150d2b56c256e4144dd2b699379ac844660a2e3014a6424c86ec852252d156ad5))))
(br 73
(br 142
(k 8 13 0x4f46731c16ab1689822330524592970b16b9490bd57cf6fe484912d4bda1b4c212ddba85bda6720bea3272d7c3825547871192356a5ba5ed661c29ce6344c16b96e9714928b3dbfb4e7e7b0892b9056b8b11aebd182a769857ac5214ba2c638b5465823649114eb553592379212d5a62d4c1b246b9bc4c60a60a0e3e465051bc9caba37e1c649825ab4c648c1324de305071fbda6c16b558c8d94e55517a4656f679e89ca44a32d4994a44e67a2dd46bd988c103cb74b348946bd0bd579ae96a7a4a52da8a345e96a638b512ed12ca5ab055e0ea9d2f6b498ebd6bc64208d72dadc5a9224645bad58260c98d35929b8fd2c296aab3967a6a7e0c74d96eb534e5217b2d5545a97a3456f05155bb8c7c394f4b8992f5a77f20a6984d94ab531e5a9aa36871b)
(br 152
(k 8 13 0xa34f49915e465aeb123ea5152908892949d51b2426cb716f29147514b5a24842a55790c1484a4235d414865aa364ab4a29929a9193265ab509b88a3214d90ad5a626c3e851aa50b48c7c4dc644154f8fa958e1224dc843a94a2fa8d1164b74226428f869c86a618e90d4c58c465a5ec82d6c6f23242d42832aa47edaadd2c50edaadb4e7a0d390a23552a269a33450e6a1a3e2a285b1ea626e7351c141af19a28d390cf52234c2d53990a223229cb763e2b48f11f6e9059b9ad32465674b20a5a93d2d468c15064b53d69c2c9b919378a76ea2d5e2960caa89512d6ea9cd2e164dd531f0dd9e8c7a58796992d54c454abd)
(br 87
(k 8 15 0x94a5b0525a4a5418c9215988cca441c156ed52424867a2a2246daacc163e34ca0a7b0b22caa92182a5a5b67b4b8caf4909524a9a22b4c13465a6e8a994705304829a62368d25d5a25da2d53766e414c13767b09090ad5aa34d2d485ba2c45a96ed516a5885aaaa59a6cb782b44a0af45e885534732d5a288cb48097a07d2cd22bd6ec866e1414cb546a859a4459ad60a2d65a35482ad652d114611baca42d32428323659d2e5a1a70552e521bb672cd4122c59d6c34566264a32c2a6da6f25a5672cd05aed2e6ebd8c919354dd1378c8aed6e4234c8385af67b450d34b45eab65882cd36d108d59af60b378d82f49b6edec2f5bb5b1aa4dd2d60c046a9ba5ecf6423446090b46cd75ea0e3f4f)
(br 132
(k 8 14 0x11b1b4f4a1a7ab7071214952eb2912a429366758823522a55986390648a8a8d236a587b10a919bc7ca5a364d8469069142ca56ed1050c86864b63ec90a34fc5bcf63e2c44b90ab7948c6aa2b0c859225ca51432ded251b4453e42c996ab412a56d05295b890946b7968a6a54a993951ab5922b4b329a68b045182c64497c9b8da34a38294b94ade6e24228e0aa6ab4c112eb32728fa42968489a749a689b94ade86d50be4852d15337538914e48d4852d29e4de3690aa58e4142a63e9923e96b4566dd)
(k 8 13 0x484216324b63ed12aa3454913ab78f84de8ab127632c90be4669a116972324baa58248496a325452d516430528ab58bba8b19a5ca56e29769514b4aaf434444c95953e872124252eaf1f59b543244ec1460ad251cb63e09764d3e42ad16b28b5b9e8a9544d35841a74f566ab4302dc8f5092ad3a2cf642948306daa2cf451561828a9305635167b4b106a1a972909bb4e7b21083b1ad618f6d24258d14aaa8a31d1b592ce972d8c96d1bc83272489974fd5518e27a96b04fa4bb690518e9ccb431c96835d6b34b8faf42532d0852b593052f63e27abd10a325ba26ca9aa8bd4a8dd10b05588b32c6031b4a68aa5)))))
(br 91
(br 142
(k 8 15 0xb5175aacc45556a82c7c5a8539b6624145f8c9312629ed9d631058c9052f66234e7ad79f8bd09796c1464daf738fdaca6ac22d49941662416320a796d342556a51ace2d52db693948d7c5fca3649a305a1931264a6a629cd9e3e57c2634d24329aaad48f8971a259efe9e98e8705bda6c096bd419722d7531925ea8cb99f8d710518299418bd5192c8292941465244c69b0c6a6967b5cfe32345192fed39e8829042d69a828b516a655b45aa44829b2725aaf6a988292dc74d99b6b96e3f4b0afb3a9a9f8b594826d6a952c468c143986625a3457da657cbd96ae6871b1125e846ad2b5908892b425eceb913a56d3529265629e8a3534bd29a13a7b5eb24215355153b1934dae2e497534bd0792557b190a2b44bda5b4c28e9a2ab4594868a557a254b160ad55f2b)
(br 162
(k 8 14 0x8310646c853d0a68af99a163211b378db4458519242a39b89d98b24909292375f20a909cc4a5728929b658c8286ab212b615f5b8c84dd9e36465475f2334d08d106afaa8468af50d564252cb2abe33059b857a03212ca46546909216bd3434e4329958d34ac5ccb48cd7d054a67ad52422427358e5a6b89694190c6d0b5782be971915e2bd2b1b2b6a59554b57246d5f219b857c849f93a5295ea30c9294af51828d06baae4af90cb6620a38cabcd712a51cb6560732bda721242069c86d70b8cd9490ce67abd080ac6364a485244bd20a58905b485e92ba6cb448c1632d15785ec845295ea354e62b5)
(br 152
(k 7 10 0x63c7c5cc854d1225283ed452d51a7a4252d275930504eb254647d192a6c996a6ab50992bc44a4642132838f90b48539294af51852a0cb32235941450c84192853988520d4a57a8e5a4b4556431941435ed6ad92185dcc529558ca0b4b04c9235590b4e7abd)
(br 132
(k 8 13 0x85554948d14bae495a6aaab2448a7ea0a4294941237376384694d4ed25214489b5ad4b297299e8d931ca6ada912c63d94d48a7e2542be17594dd4b9ec7c4a87b42cb4a596b52e7a15ab0d2e6e2f69ba1ca5a24b4428586429bbf92151cdc8d97557d374364c1416bb6a54ada08a5ab6524e5922552110bb58b9a5a8e5a2db054a4aac845363e9092125290c16f69b155af889a68d116fb6841a54adaaa360b1b0b6cb53982a9a4b54d2aaa6a44d394d2e6e2ab2d1ae1cc8328d5f5f1a69aca6562422b60a4156673256a3121a697b46d394b456c860a94a6e86d5)
(k 8 12 0x8caf4a5ca4486334d242486324665335089a5ac215134d2355a188326aa0a6e3e17a56d6d4b9484de964e9f46497a918cc145a63214b64c7d19a6919948b3a335f2b7299692d25a951424ae164ae228ccf57a47d290a14f63ed916b8fcb60b6d25210b52e7abd129a8c163225496cf496a7b0513d73c96e6e0a7320abd8b4cb7369b9ec4166e29b2dcd883a5a6e3f632aa4ad4b8c896c7c54c6521a688cd5448696256572d2573d5e94b2a2a5a7e9ea5b1f17ab0941aac860a0730736998642bd14655418506a310a4ea557b2d096d6d2b5ecf57359)))))
(br 94
(k 8 12 0x119514a5cc496a7a9592b5288297cc71ec54a865728a3d896a0d4b2b98eb9088a72a94b5064798ea598a8c2151982890cc56d2daa2dce7a26343464baad32d2da464a15b545b9cf4b615398c845a54596a433d41898846cfa83a2c8420ca18c9ba90731909632d06ed3e425d56d58e5a484a2adab1cb6e63752b484b1cb5073d5c9051ba5165a4c54595cf54aa716d9ea621cc672460a20a7d2547328d1a1cd6a1345c94a73698892da98896db60a699e4569462b44d2e4e68d2d4828a32d65aa294f306b6465052f88ccf50520a9ed15216ba0c962425acc45c92a52d214191a5ad1454e63052d24e491486624169e20cd3a2cf4c6af)
(k 8 14 0x3da6d5f136af9314c94a4c4992954ec712252ac44d90a53c61244a7a16aa4ae8a14f45589634aebe4f5512565398f454cae428e7a9886bda4a39689d29eb4921a9a5c4ba8c98a323da9c5285293696a8e62a964825a98b44e68f25c294c998aa4246322d8a53252ea763c14aa98e324c79893d545215c8a513d4c5624c6a2d11518f89b053a2dae20d375328e42c982909136d714e26c90ae662263216b98c2e52e5194e4ad216b8b9534a6a150598ac46b86d21453946c982a965aad08497d464d91f4acd75688c8a4a552196b5c5365a8ca6c9e89ed7cafa9b2b96abd8225b4b28b3d08d464d3579d49e8a2cf6e2992a29e86b94697146b4abe5b5f5cb543265a2572daf88292b9aabe9e484afcb4242d557c6452890a9ad557cae8a58c5c9469b14e4d947051a23454e48895cb55eb129463a6662b5))))))
(br 169
(br 73
(br 143
(br 142
(k 7 11 0x305ae9716f7b0c12bd2e25c5193a5e982d75fa2ca1a6a1314d50ec909164983974b896ad351b386497f554b56eab16a3795610655cb5821bc2b50e831692ce7f43aad929b06bafeb0d4463a6c3057a5aadf2e112915b5690af55a5ecf4b)
(br 152
(k 8 11 0x892a4b114f3e9429d089a8aae4252d92a944b66e546922ba9d424a94864aad105488b14852d4dad49092d529554866a2945950548d8ea22749112e106a943aac4890ea36485452243aa42a52299109aa95148a958edd0dda59562f7254d892ab56e4b496d24dda8b446387f31dae2bd5215ea95b8a5b5c3c922a5b1c4893a9ea5ab7ae8d72dca5cb4af90882a4421dbaad20a4152d52b249682beda41d9485a244113b7982b5ea2bd)
(k 8 13 0x15a9715a4a8a09235544aac2ba799b95a17562d10ab14a6ad55064552224aab56b046e93720ec614ad1376aac71516e8558b74dcdc8a9bb41bd8b759d4d2ae96d0c5b9373fb2b24a09974b98e2ab3559c859169757d3c4954d4f446a14952164d9513dcb5624948525427516bf64842ac496b24968af68885afc97116859d52960c954a24a96ac453ca5aa482216aecb4da54692c92424b94b22d7e5a5212434196b055a2fcaf050afcfe90cb4bd8bf90d5494959c78abadc7f4383f95590cb53d85d2c4b5824b48741848a42c9a59212437b1253894b4b9ba6c4b9215096e7b6a896905a0a7b6d25a9513a1d56396c945043acf57e83121bc9974392d414d10fb25ac9554f4bcdb6174b09ba4a9ec845095f2d24a9d5fa2c5b9ed7ad7)))
(br 155
(k 8 14 0x4149112e5bab492b242dd376716e10725485224954a0a54ab4c4db24c70954d95ab72cd54455925b95bbb8649826f12155992b74dd0c699923556e32686162ab12a5f125a5ab64bbb9052c469d2c416aaabb1890b042b4da4cac4c712156add3624260af755a79f46495a09528d9260c565a294ad94860ab642a10a92949b4b463a962dd461a2ad58c264a26a2c536dd14abd888a7ab46e8bcaf492aaaddbb86eaa69e910ad0a756a0d929b90cc42dd5a6a84b91ba112a51b546a97a4d49b41c164a25b71125ad92545af484a5ad58885baf4544b75e9ab5b06f56854af7422f5328b15a1525f5dd7a5ddaa2f45ea65174b0b76a8a0b255a9b90b5c68890b752519c4857e572de62485ae06ec86ef5526a4b8ae7d04e5aab7aac24888dd90cc55624246b0490a6253ad43551a5aadd3625c989af4b11a445216ed6d16af)
(br 159
(k 8 13 0x27abd27b450d55b983090a7d6d4b6b8b54e6622349b0a9c58ab51855e2d6262e96c90b4cb54b58b04554d7a589b2ad5ab784c9492892b24b7848a34d45156f2557c545de9ecb9775396e10b512866baaabf14e5a5456bb4cc38c7aeea70eed769a6c50d39cb93124a6eac4952feee24a98b24792c42fa8d2e131ac97e9ed556eabc58ad3753d2ef311434c6eea72dc9893d28669cc70e17ad32fdae8b1eed62026cd54325464f5b2d71515b931bb9254f5af8b16f16b6db4925808b6b653998e5e971d)
(k 8 15 0x495092422f6d32c45496256a5d492ef7f92b5c6a98e2eeab42d924b66230460a2c3c98212aad45afcd36b9592fcd310955a1697121b890bb785c53968ac4559a6c184e1cc70c1458b13048b6988b5fb5caaa022aa2fef7215d6df779285692d6098f098a860a5c35d7a58b4c53858b74aaedd0e6bafc4b8d75fdac364c7438c931ef610eb12d5a69b0c93052e26b55bb81a75590e1c96d9c12ac92f6aa61ccaa6b55dbdec1c5b25e642bb93d243554b76f8b43aae3a574dd1714e6126ba5c41497212d39282b60ad7426424262a1ae60a5e168b056c848295b254e492a42c98489cc9447c854198aaeaf43))))
(br 91
(br 159
(k 8 13 0xa0d1450dab09183648c94e456cf5564c4ab324a3192224a355b642ac8eb2da697252829693617a8326e9620c0ba9b2ae4aad1925594d28cb0aaa51b6696d58494b26a84aacb52f6b252c2ae4a9eab452e4a96ad4146b6d76965567a2a65abd98c7c9b937495924e67a554555564b5555eae6b217f255653da2c54ac850eeb4d649755665a13169b5ed6405314f45545468b4347f169e955aca54aca5a2ab5964a8c98a7a28d724053d4c6aa145aaa2539bb95f556c6bf5583cab24c57e830d95e9925aa8c4c56a9b2aa1f4bf92a7a4953998aacc7b0e61f16bb96c9ed7e971d)
(br 155
(k 8 13 0x15683155a592d444b2c8556d50c996a42486b62bb252c657cb696bd14624abd242d54192124208590af6b35b3d91148488a4256cb49095a57e5b254db5ca4a3eb19ae22b2d12a58c7cac8a558c946c8b156c84991622b6424f5437b4d939325772bc20caf2964b590a1306733d2aa3555b21559554e46c95620d9296ab42235592a4212283b192d12dd0a938329abcace366ab6d1254a5b2914d8ad5553957838a6daed5a5c242f64217f632bd562c456c853629a484b1afd56ad156a6ad45e6ba9c85cddcd72be42bda5835caf1a657d557b21ad8a6956ad2d66a242ab09b2a55a5a8a6a42a94457b4b17a88d6e5b31)
(br 143
(br 165
(k 7 11 0xd13255b2516d96896ab4c9a0b5492a822d45caa65b5925ab69254b54a195aa24aa50825296522552d52582246d2a5065b50ed5519213252d4db5c29ac916341afc44aac34556a509b34556b5929551552971256a9b2d0af909735b6ba2bb63bc84ecb553255ecc44c57e12298ad53626c586664956198e5c2f6a2b6d9d562b4648ab528c15b56a9b12a4894a5d54db6d9cb71d)
(k 8 13 0x9b2e50915a5acd48eccc12a51a0dae25ca3858519c4951a2ba8b5b3a439b175337678ea5c59f36834d84a96a5685f2ce878eaac22a4b9755a426b298975565678ea6cb616a3285a94b315ea0c419ec3f96a64aad532d2624c56a5cd6325ad7b589721cd728c17b3117a6ab5d7e131b2912a9968af5aa0e16266d52b45192a49662b52ce12b674872625cdb96e172d4d89aa7abf1932d19796c2499a6a2bd464a967649679693d204c15fc74aea5a4b6b22babf426ee4f52db3cc5575525a4e97a4f5152f6aa044aaeaad51492e4a1242c94d956ad848b98a5419ec9aa42485429288396a6dae0ad55c945694a5acb66341))
(k 7 11 0x2aab38a5e5e4a9ec74b3a4a9ed144f6124f5772ce59cbfcdaee6453dc5a1e3a49464a8b150b2dd66a9c96a35d6796c7536add0c34dae51469b5e7a5046495fa2939242c95061298aae8652c9eb5c92cc66757))))
(br 85
(br 155
(k 8 12 0x28cb516954a872519335051d565b1126a2bc5e892d2d6b77aac841f55a2b4b16086aa422252b55182528d59aab57224a90e44294a5d55439289b455418f8955dc5455a6ea6e437b2aa1475596ce59309133888496ef55909054844f62a90a848aa4a90d5612105aac9426b77aac855e1722bcbfaac9464a6a324aacd6ef21bdd3c5e97e968d0b252984963092b24f225ac958a6c5e896d8d555f9915dd92a90b16497f358f8bf13558b7449552bd88826d92ad1a6b52f43260a212ad9ae0454ada2fe6a2d4bd69d564331)
(br 171
(k 7 13 0x22a22cd392b256305c9833d18264d063e3746495a536c6974f454c967e5645057260ab53909d3175d097518d143b764a051b74ae43c95418f86ee0642c9a1c24193259f92548469a1339242c9a1d1484ac6425923441528741a92c90876354d64841a1ec6dda88a8b24b99a84e60b2520b21a182928764a43519992508297d92b19634bc7e7f31)
(br 83
(k 8 13 0x3253913d2aabf5ccb4326123252d085aaafedd182b5192bd5cc8457616b78c131e43b26122fc64c8485a2b594f5720c984c1484d672e2f4dd555972430117e90ab31515590a0b6fbbc949691a5149cafcb7dac2636f82935aadeeee204c9272d92b2515938b0c1529024155564ded0f1d2624172e23ac92e66b3308d27b431825ccd6124950928ab98a864a6a4a97e34e0b254f5311314d9395ada6a1efc92935aa93920bbb1b2a2afe862fe63778e8b12fd870b52f5254c60a5fdde533f)
(br 67
(k 8 15 0x2165c8b14f6122cfab0a4a265a45672c94d63a4b4bdc74476b208adee3ac98299c5664a5892d4857b6493d2bb592b2648adc0c848aa432d5c97b36447a0b21988bcc84d92426cedc9ca42535b3ab192294c9dbdee3b871929ca8a4d62a16fbda1684d54456f781909b7098c1521b7dee3b7713190939365218ea1767a7d0cb38a5d855501c5928952e03678e93125b5941418180cb6bf6711daf93182dde9f330d55c8476b2a5205824c56d182aea67352a592304812128eb26c220aac99e8662c50535aa943849635866226add8e9054755523b7523b4318dec286b7c7490cc60a2b4c9a090950d2921290cc6aa890caaeb5590857aeb21bd884a3b7ba18c915e2bebb554766a2ab21988c999d3eee0ad25e5b6d42cb1aaa8127aa8c741931da8d842aadd344bd1a2c9989518ed36cf1f)
(br 75
(br 143
(k 7 12 0x4c460a951d084a54a31056e91d4a9c5926090526a950d14a97ec607d225930510964972952c69e5795c45686589aa2545192ad55c8ad2e49893ab52628ea2416b1d9a8a8c16636312a4749fa630982962426434f26260e3a9b648b115b2160ddca89722a662a785269b310c930577a8c753629e671bd5f67)
(k 8 12 0x16711d4a8b3c756242eef432aa92a7a4953da2ccc9ca5a928aee3e0a57515476b21228ab248a97b90a5b8f0245931d58a7b5fc38b91bb214949cad6bdc7531121213152f71d649252028a9a7212c57233bb91db3931163594143e90598ddc2233dafd9e674f07d928a39891d22b5916b0517249438c7592a3a189cd0d2920a28d05aa8b69f69725bf880c552524b83a791d08f5888f1938b828a35a4d92ab1da5c9422a5aa951d8291dacd0c52d1d649720d15ac1482a5ab1b1cc72e2d450e13252869eca414a92a02915a5a628e871d1b2244b5828af588d151cc70f3f))
(k 5 8 0x5ca3b431a25e8c94d93d4c5550c94daef518e891304a92c6bbd45721bc4cd31a7ddd5f1f))))))
(br 159
(k 5 8 0x13d1629e9014f68a2f66329155988aa931518af4a46ecc57f774b84bae6af1f)
(br 143
(k 8 13 0x9b2aa8713658d0e971435059232562a314b43858a1d2e524a5a94994d8bd20aa6a646e8bd43a2c18c6e9dd065764aa55f8bd17aad25a2d5325dd7b550bfbb89b6385f0ad37a6d2ec951cc4a594b234a1439212c4874b8439374b0d543a5d4654443cb422d55438c9c189eb56e35916959c8bb1d3d7eb92caa58529e42f65aa91b24a931529322632d549fc36a9292856d260a4c898ddca8a626321d7a8b13a2457906d4e9d54a27a29b3196af552835f84a95abf35498a6a2b4dec92a22c452a1e5ab917225a4952d52b04b943a0c37932304b952a2c4152d58814a8796b55727b4b8c90a5d2592ad050b5494a965ac129682a5ab14db5c468a5a2cae20cd10b196b04de1515ecc44857e5ad56ee2d46aae445b052eaf)
(k 8 15 0x1791b36d18334d616bce44e5af451095748297b396bdfc31d455fdaeb3cb49e8a2b5e4a4093d4246bacf45c7ca46bd6743949bb84197263c95af5712d5c8b3cb5924b4911633963c96962c96389c8bf5eddc63ad2aedb4c7ca5ae0d79e9770b15eb5eeb2517e35f1f29a295f0b6a835f64a5c588b59cabaa2a9c4f4b16babaa28bbb5cb945afc64982c385eaa460a3c569fcb95f90921260ae46ab5d2e2f4c917221c175aaecedf776bafc355ae97458b931ec94dc8422d7212164ae54f15a79714e429ca39295190b24648c95c6b2b92e64a6bf4517a24a976482e50e9745b5eaf43))))))
(br 175
(br 85
(br 142
(br 91
(k 8 12 0x43d54488c14e8a29c57b190870faaaabd7b2502f4fb67a5cf49ea96cb83f9674b4f6ce2cd592cb3d1922ceca52d121f56a95169202d9224fe1f506bfb18bf13a2757e7d554326f65b54d4f497c5d9d0e5653d1f55525a5a9836757cac2c2713f94624b454cd392738b1a25987f5183fa44c15f9751230934c6f4bbb8951592556a2fe8a6f2b29e8b90d9b89c4815f9fec62d45ab4459d6a24696c91224558b42592954d8ac92c9e8c14e8895b460c94b95e91c9c8cfcb7560bdb2b259ba5a5767102608a5254199fc5b48afd0f430a5a6c968b54e6b23ea0cbb88357a8c579364e49b64a56ce1f4a555460d9ca31129ca0ca196750e97770915e9556c98209a7d28b5541d8d7f3f)
(br 67
(k 8 13 0x44488b44baad248b24c114623c5fd545fa951a53c5ea3da7871013f91a5d54d1935111ac1a59519ed9c22b452457211cb9408564feb95285892b392737d4d45ea52454c19aae4a5d3c9c939be94b9a8912127f5c92946afeee4e55909738b244e5825f9794e53dac8714e592d91922f51ea3c399733fab4ac52946a28a3958a345672c927359b3d0c245725558229ea8de555649431a26097a50d934fbb8a512b96c45593644f4914b54a11b012e622556b2c104294b4b3f87f26c80d2e8617b4b8c9432a37b95b26cf33)
(k 8 13 0x21269d1469b1739192baa1269d2ccd8648f34b26a2ba5448ac72e2d4c91bf0f63182305721629123458ae502528589845149134d2a58ae5934f0c9a584d592d93c8c92e491192b54a864d1464b64b558a6c4e9594a9622ca9aab343222b3a58b9143a5b270e274648c9304f34b1a22d592950da48ac4a1911324b9588a532543a5e1ca1a9767a78a8a32d13055f2b0c148a2a122c91a2b95c4446973da787909ed9cf648ac49552d364acc157ccc65ec61b2608d9a6a73672ceb1e2c47aee2d577a1969b3ac74b4d93d2e4d33055f3f)))
(br 132
(br 155
(k 7 11 0x2fc6095b3d1066495daa95944a721038313952cf4535365355f790c92b5915fd56f62de4e707592b3630b74a9629bcdc94c6ad25a53d2c53658c8ae3569a7892d67372d1aa6e935566f245542675391b3592feaa15a456f22c29cc554258d152c37922b51aaafcb1a792d2a35537460af25eeab2527a51c555f2b17e2fca1ac45892d9ed8c4d5629b5682e457b56aa92afc92cf54b29)
(k 8 16 0x2af3d24a6e8bfb18dd4546e93d56e7429485ab67aa4de45188d5f87d9ed54aa8aaa72c92391e0609f6c7153746ee244e66aad2969c89ea965215a5c9633d5566baf5fd5d0e0a5ab4952caaa52cfac93162c94b3e8a3aaae411a9143962c124a9ea5a4f4fa478d928d3daae1c344c19e935306b2589795550f574b8ad1423e8ad4183ec55251bc2b6aa835f88325c7b4ad8c2748e1f4a12c75509d4089d7e871154092eaf5bcac94a4a9589e963a5c943055f2b4b84ad253787d55506bf5bcfc8a9ba3749622b3db192d179aca9651c94345594a9471524a56a7ac126a9e9355192529f154aae464a5ab14b8c94e52d2162c68b2505cb746491c8f24aacafeae2fc815070f2b26a24a8117f355685ca4abf52ca50e4b46495a9ccd44e489568ad5cca44e95a29a91326ca13a912b51215b299cc956f43))
(br 162
(k 8 12 0xa32c6bdc9423cb392ccc2fe6a4a6865ae7e99c5443a8610ebd2fe5225e5b0b15220cc927b014289110ac96e8a8cccb596f3f283375e93f1019a92d12a7d64a5d375a858d8c92dec29ebd96aa333888bf2ce9ed449eb4c51892d8d7f9b159b193d69d0d332d73f8a8aa94a326eb4320329286b6acf2d85ae412ab922a8cb4459d355c9a287101b3aaa2848cd9d5568ade6616a952c48a946b79f9552229ac6459d7a17ea159e3228cbf8ae6e6eaf)
(k 8 14 0x49418ea58d519e8fac11514493f2d0835f90a48b749293da8858a165abd192ab92d4a8689f546b5060d0c2d4c1a1d2e4a29659e569796c2c214518a59ed44c1958aea4b972024f657679989b214c113e9ed466f110b0b4ece9a8c11825bafe9225c5fadd2d2f3359f8472fc2fec32b16a5fcd686286aae5c4d92b5796e3050f6799c5488888cb67a4943465b110c9a1868cb667154a9625ec911822f65b3325a9a969525359583452e2876795cb6671501ab69a1b051592c2d0e2fc8a8d54f559a88bf4ce5b119b85571233285e254a455025a492a2a912d458a97874b8a8cb46aa5c9cc56cf2b12d376562572db38b3cb62b332aa9a96992850cce5a2673d8acdd5f4f))))
(br 91
(br 142
(br 149
(br 87
(k 5 8 0x122952e4bd172a4ad2999472d12d5ec6452cc6948b3932952c58220ca314b31a557ab5)
(br 67
(k 7 10 0x192a31670de2c2b49d398a551b5c0c11af65b4afd4a0978b4e98c9694635f125a4835696750ca5a9ad7060da6978bcd96750ccbe2c17f3d52896a14c14ab5cc7af083b38fac593d16c4750c11d92294ad2de2cc69707d4e9670a32ab5d6396a327b)
(k 8 12 0x1f67e8327e4fac4a30bf9fd2c20ca35fcf4596865993f2ccb1ace5c59891a6a7a2d29e9692d57e83106a39fd9c50cee4fca4aaaa1e1d7e1152d67ebf10a494b558e5eb20d92b497c3afe7a29a28ca5202b5b5cfd3db38891b2b3af459e7e274ada68b94652da1ac53d0bd565675567e1c5252e6860832e57b5115a4bda67abfd99cc184815c9a2609252644f8f6955e89e9fd2d182bf5286cacc64a8c6f26abd9462e52d466666c9cc5e9b2409fc5e9ed3a0febf2d32d56b5c1b2bf0e6599dc9e9ff6e50d594f4ac8a525e525eafc5faf2aaa0c36496b3d98baab23e8b536686b14f4a6a7a4f76e9f92ebf095aca7a2f4b53649a96a7d5557e832322f4d95faced62ccacb45292f4f763)))
(br 159
(k 7 10 0x1dca358c5672eb398c2d5054f6ce5e6c64644067b731461bd9daf6b1555e43ee2e4a2cf771055656a648b55157fb3a1c6c5fade8ca929e8699de862fd9759cb389f0de8777048c951964848c953d465829b2bcc635ed74b)
(br 161
(br 77
(k 7 11 0x28a456666c91c64905326ca9c96a1e468c1480ad48e7720a5192e7316abc933609155e46bccd55649bc608ad648798c8b1038a354648b4442922c982858c0448c956a4b28a2e562aca5a196324cc4eb660a245191333ca5a638b125582b5278a2cb494a5b1bb3860a54b92729aebc2d6de9edb41927d38a469663)
(k 8 15 0x172870b5489dc5aab23460a4958b2c7b75f90521c8e0c94896a6cde45c993654e458cb42d6f2cbaef35cd877564414eeb102c653af928a2ca572bfd99cc3645fa729139acc1324a9fc9125cbd82823a1c9cd9c59d2a58ae5922249ae544b20a589cd6a630d12f4aeae68a5a8b527d971922b4a52f57e87132162c9448b5568c15f97377318bf0c92f4e25c9fc5e9253e8d9325125ca1d461a2a32666c84f489dd6624ab682f1b97377192872ce361223f96651ddc0f284a8eee370bd238bd5f8b951a1c2b5724aada5eb5cb74b))
(k 6 9 0x1452cc4e8b94057bb396743892ad492c148296a7b2aa92905246339b4d85e9615983ea4438af46bdaecf1916782cf69733))))
(br 162
(br 141
(k 7 12 0x139167491596897e4ad544a5226c8954e5a245529aad0c5557e8aa5b0112a3656220cbd5fc9436458b46ce19315508951426899305136d5aa8d11a329596861927d5564b0910e4b9a65f9631229b09139afc41a6a2a64a20e5a876a8950649b4e641afe2a324184fa8325494894aaa9192a1d7ab9011b01544c28326c143559bc14ada1daa20cb92ab192ab255e84d95541cdc488914d8a141a549cac5a2af)
(k 8 14 0x16b2d5448a92d929555c8929fd514b5af370a5495a696d0c6bcfc829092c53d928b922a92b5eb649492a7a58ae48aa4a5caf68799864a0367119b6a936325257632d724b5b9f9ec28e5a2ced52a30525b8358e321aed1e0e4a2c30527b25bd91949428e2292cb6b620a4ec54baa0b194949ea5292dec8ca2abaa0a414b93dd6e660d758a7b2522a92d6e7e20b3513a355731922abac942c7154f64a52484db53d94e2c9ea32829195d52dcdd6e869b172324bd17ad78c89c963099286bc644653a2ccd75ec96674b))
(br 132
(br 149
(k 8 13 0x9aae446b24ab922c1091609355ca7455d82689b2a189917287508d9046c6c97609b27d18234cbf46a5b5527a96d0e4aa5064a1e86aa8bf6b8871375293f1b07e43a5c27c793264a25464ae66a3658daadb4fa5244fd4b3ea87251aea1cd4344c2449495f6a25b6526cd551a15928d2a9b83e9cca35fc953a2fc578b92250ea32cea196dc49434bda65ad50d750d553664a495556a8b9494d59b8a11427f10250a746c99296ac66a0b95fca4b693b354b682ad)
(br 161
(k 7 11 0x2b50e245a221d2e0fe4b12a4d572876498c4a4c9829398a9552daa6d8c9f3245fab5b21729f32482892dc5635fab6d27306498e6a2ae4892c8734c326ca29496a39297f15a5f9a7250bf56ae6534b2729a96318f39169829694f7172d082ab4b9cdcd62a564bca7aad2ca595030545412b1553592224812753d82a464a122ad08d4896d6cc144b98e529b)
(k 8 14 0x2e2366aa6497e4b458db21b2d5aa831e0daf054d828e72b19f44153653505b689b48b5e96494495a260cb435e5235e5b6b52e7b3f13d6bac6415550faaa9cc58a7a13a95146c92c4d182b5e4a1059e96363948142912b5a21069164c14b11054890564905258d1325592aa3eafd07630b15664a01f51a97285222ab952355ad110a56b260a73045506d582962b48971a30522aac8aab460a8348abe3614b2d183a6aab2519253460e0b55928d13543da86537b2aa9289f0854895ad115ad51254e9b228522c982967097369055b4ad48d544b9927d4a8a158c6d3737)))
(br 172
(k 8 13 0x9fa8699a6c96d2cb4aa2c4cad0512d9592da5af456e6a0d928d3735a18c13252d155504aed0d19cd895464c69b998b0a24b08b36088564a540954ecd485649494658281366571509529a8512b618a860c555b20aadd2c82adaa08954662a9ba192b25b5b9b89b2744ea552d136a5c6667251559c8d34b67a494d5409b225a4f4b4cb4d95e8854b4816acac6aa4a5ce5b5b9b92d1428ccac8c91596a6e67112aa4ac4dcde5a4d454aa33d13eb6951226572d8c8b4cb63627b695744ce972d13a9eaba4ce5a4dc41afe36a59288ccf446ebb25046a1656a592527425506858c9378dcb57a4d4584e64f8aaa3496a149ed86920b0a1d4259d253d9acac4285fcaeae2f4c92fd2d4d5473f0952fe3632536224abd8656256809939127e6b430c95e95b12e40cacaaa6d0e3046b90ec91929b4acce2ab9)
(k 8 14 0xa8c545062b330a128d9b8ad0c9495d8c90556d8392880c5525466660d55560a5a633259f892a6aad95bb393582c54c5c66869b2724e5439f9835350515d92af6334b1359e882d6c1f5b34b9284154192e0c96a6b6b20ac6a5a9ad2e3220a8d1699ae6c94868a8e5a9b27236696325054dc96865744960b2d26a4164a4e56953431b3d96af6235b9b8524deb0afc6cad2b0d34508c13252a182b92b45e736aba9b7560d7e3067b352c29a88d1826c9bc9eaae609b33526ea0a7b2552843a8c5a4deb0e2450a05aa25abf254abcf57b1117a4e8c12a49d40c66576d1b2b2a3226b058a9059b98b1cc82cdf064148284f6730592ded3f3d85896b5f8bf5ac7673135466d6b308188a7a589ee5763)))))
(br 79
(br 92
(br 99
(k 7 12 0x4a46bc94518b121ca31ce4a21c7328e5221c4ed644769f6b1254d4a7cb50f4b3584651d96d2cac848a34c73d4dd0c9692512e476529a89a98d29929ae9625ca112e509ad631b13d6b88eb5d4f1ae18d11a79ae9653cf625b4b4f537332b624a4b9431b588833749b56e7b37)
(br 100
(k 8 13 0x8dcd480da4369512d26d4bc545b66a9285090297a1c245463a23b5188a7425e3a5168247502b512d4d63226a38b5c8ea5e56424848ad275af359b9192b68cccc6bcac95ad685d0eeaa328a9684ed0d119291146d092328da4a9d9a89725454656a1c24a18a38ca74918eac4216a5928a1d1431ac4a1d8495a33518e895a5d1d2f49d12e4ea544d656aaa86a38a82f636aec951512f1d4886b5fd4f26a95a6624b15476867726a8ad5d3726e28a8d6b5923a20e4a42411a6b99a74a3146834394f13a48a12497068728a8b42c8ca4a4d525a7b06464a2c95177761d2e1092467f2528aa88a8dae5a84c75ae4cd3516a5d68a50d6928b6184c96af4b)
(k 8 13 0xa2cd515256858954d5154e892cac8b256a5c2d4a42ca54d55b2d0958a93a2b44d67b1595cdc2565621c80961a2aa31d8c8274b284cf5591015463a56d2e5a8d0a5a367e52e6656e6e0a3476d6a5cfe3283284445199693f2132b12da2a7ea1a57755192d25a28735a2c642552e2053543c6c8da6711a5943286870ba3aa8c4ad0e21ca396c451b0aba6e7551a36b524a4ad3788a444d65a4892d51c56b228d6d4d49bc44912d625cc65189b9f4a520c9b8a543a84c248c567ad52964a93d05da5c6506163191632d508dd0a5cf4b16bc66ae444556232d0d78ca0c4b55248a844951954922dd4382967b11232466568dd666ebd)))
(br 142
(k 8 16 0x8ca860d64aa7666296560f248a972514648c64a5ccca5937431099292a52cacee40480a33330c743286295af2b438164f609d88a1d09244d69511b48a252e52c1be96b0c940e351518526a383a59431473558cac406969997711e3635e56109293516bcaf062674f256d720a4720cc687143a58b1071a8962d79583eda63627e95da51697568b150ca1d2c244d61f4f6975ab24b5858c653da589e8c927b6b8cd2e660f27116b45d2e865b5251a62ab51445929595864ce435e97332968d8a5d64c74314a52d924552d6bcad0ebd2521292d51f4b9289ad3d6b1192b492af5af4b2965654b5aa6e6617a8711f6b03719247a1cc71b1929e9595aa6e86c7)
(br 132
(k 7 10 0x3e83e98491b8a2252ca3b0c944fd0246d25a194b28c38a9651a5ca8942a0a1e564952d4ac496b608e7f8d91bbf95b51c166ead12d27442c7b429f44b6d256d0b3ba54364faa51b253557bf94d0faa1cd6d211695ab685d0d46ad92ac415b394d5921b33d09b6eaa456a5ab1a1892a6c3ec6cdd28d3d24a56dbaa92c66ec7)
(br 87
(k 7 10 0x145374237059b835a5c51cde8a4dda6b5252998a54fd339284ac944acf49e8da46cb656083b5a973f2b2a5cac95892d6697338c899c9496cac8cd150e06369a332b20a5291baca234f151414b18d88badd166ebd)
(br 162
(k 7 11 0x38c6525232b12cc8aa6e4b5299e843922445622c6bad312aa5b264a41499a6f3d19249686494832b29d99d2e32bd24a46c42e864ccd93ec95621bb2503eb264ab1639661012866f1b28d055a90521695374888958dcdc9989c98c8322e9642d4642d2b2520a4a5422858eab8286235b9bcf57aa5)
(k 8 11 0x26ec723244438b564a1f52d07d4b6870b13a2565a4fd5d4b44ece4fa54633055885193582c541624ece60a14f5b6977f236172556b24ac895a5411a9595d66aa4cd631064ad2b599e820b6d94d0c5b67b2b8584b559aaa5458cdcb696d5092a4e49ca845098dadcb66e25b5999cf62227a9bc44564e24ae2485a975d22aae9112a65a8d28288895ac8b6d0435a4696c919242ca09228ba1858d6e6e56d4b9fc164a4fc92ac49fa6f3d2d6495934b2977714b96db44149ba6725ae92b8a937a893f4dcb5a973396d6632bd))))))
(br 167
(k 8 15 0x15ea1a5c2a509648bd34d5e11ea5162a0af57e17aa52bcae0b1478c918d16bfa19550d3204296d29e8a5a2df46aa83596bd2c40997294b9be8b1acd0c9b2bd0e16aaf14b6950545060972a518258a83596bd2c6494a244c95c858afc4695ac9172876bd0d2f250c611a63928bd1395ec94d5478bd13a5ec543f9325498d16060ce71aa506352c9424516d524a2228b6a8d584a825f6878722b674382562a564b192b24aa9ba50c31b5e4a42431a94a4ae62abf272929ba8a881564a543b4d2e109454da6306d31a2cd3504aa9a6a0a1ca68b1294d3928b92462a22a635aa5d5f2b)
(br 162
(k 8 12 0x2aaaf155439364065367272aa86e9015ca1d36c727a31c96c653d10163aae8fd797b17b5ca1c2957264b5452992bd25b1927a356925f6b7296b85eb5c8093d53444dadaf29b3d2c5897a9e8d7de8b1192a3163b88c958afd12404b95a9672025b4bd64b1c10ec75eb5e5a17b7d0a92c42c6dabd6b8b55cdac6bb0258a02a5948c72e25896a14952ac5932516b2957b299cd0c9e93d17f49b1852afe0250ca68c94dd9e5b3f)
(br 172
(k 7 12 0xa5828d92c716264afe87254b434e4a648a3ab89721ecf2b322645522fd620bf52d76722820d3326dabda76732518e8ccb696116325525f93d2455ed51025788ad546acf52d10a3a90f254ba9656d70dd22451ad68617f4314ab693a59e7ea1c5414a8d8ad54546ceab8d710ea30856ba5d4a58cf65628c54b7492a9451a7e730975198e8914b4ad2e63ad65ab9)
(br 107
(br 161
(k 7 13 0x12d25b7d039a365a8ca3c4e52d94a4ab484adb55d409390951a4d9608ad3cdb6fa15a9cb04a9479410ad2a612494f2813f8894e46aa056119217b7d43a4495a4ad92724c9536945afc2c4b9b58b915b256497d2ae8ac9539bb8b9172c91154e57e8285cb1e5aa5192494a5968c982ac6da192ad20ab112a43ae4e6192a92e4a514a871bd169712d52850697252a592464438a5b4cb5822ba6ca536d245629b)
(k 8 13 0xa51324e8de6b08156949504812b6da631aa142bd1626b14a14a58ce58263b6a3c2e54a4b57a354272a5b48ff6d318d517b7d444d6872824c82355b496a8a688143b5496af4525419697d32672ad0876a97a9db696d4f48d1aaa11aa40a1ec68b12d264c956848ad3496a89eb0464a5ab11724b5627b04aa458225aa5525415ca1ec6142bf292b915a5fb24b10633552da48c12e4b19e93d2fd2da0a96da972fa529622fd559c949a685297b6d183639eaf6102d5294b114b3d17ab6d3496a9a2967a49b48494716a9626f13d37a2c6348abc17a82d8e7a2f6321915a57db1adaadcf410ed5182a52f6bd5f8bdaf5a62f65eafc58c2742274ad2f593390d91b2c9b6d064a119526c6b684e592b5db71a7f17a4d882ac48caf4609929bb6b1e5b4b))
(k 7 13 0x2f34b2c628d299fcf409d64c96ee18d2e4e50e59c2b5732917225d9325519290d19e896a7b294955a4893d34672a52da488686da94ab65ab1169575465965a49672c963d0c295ba142a1e7cb4d8c6ea82a1d9d0e1aa5096287518b934d6316760969244a0a87675fa1d2e5553d5042657261ed248a5d5f2b))))))))
(br 181
(br 91
(br 171
(k 8 14 0x3546acd5af191639e9416a8ab283398a91526a9ed65723544a9199e9494d53d82a0c535059a8792543c8ac82905b9a8d067b20a5b67b4b6b8c935c971515ea0c6bd2c185631924b28d2252aacaa9aea8919b1a0b3d0b955cd6631f058cd768cf6128a8bd35cb9ac66bcd46896a1465cd157b318c8b908c93182a5ec617a6adcdae7b10584a625c482c2531258b94c6c6ab8fcfc9e8ab8a9212948ca0b3d989af330b9aca121154bd15310816a97ad78c915212d50d5a2a7b0b0d56bd349ecd6ab2b)
(br 159
(br 107
(k 7 10 0x17f8eb4d6d23e8c93d8e91da4da4325058eb645fa0a6991d2fd05b489ec15b2830be232d541506a323a9e9462522963aa35f8a2c54a293d206d31d69cac58a7aad898c1496c7c4893f190bd13b058e91ee612a3c9472d23f41091514795ec64464a5489192336742898b6f9351c150620a4f5055ec644f549b4905a2c75a67b)
(br 177
(k 8 11 0x82a2a95c249eab22af16566f31d1352471a1dd6a52db33113d84841ebc1f506bfa282fe8b199893d23a5eafc2fe8a9eab2839584d4958ad14a28b6d0d3d94c245a6b2203694a91950e0a4d5390faa19bc84a6a935fc75562e44167b0912b5a6f31d28282cc4f7b720a28b61525315fda64c45cda44c60b294657e2828c9193cd6446561233498f868c768698c1429298c163e4c4a4da63a22632bf5588c8ab8ed0e9777)
(br 187
(k 7 12 0x4c41933182a6b1f139a1a83151595ca63190beb6a92193493468617e20d47514e662526d250d31698c129a20c9557922b512a518915fa26331d232566622625cb244c593398f90526319b3c6c648a32968632539989312e632516d30b0d1524bf9495faae3a2cf1d8c8a52d535416634b)
(br 87
(k 7 10 0x20a9c8d1568c19ec244f49ede51f55c743b8828ee8368cc44a52b84a3a465054748ca0a244a39ea3ad198e1c8e858cb6b24667a46496a332b2b2a2c2c4b6564e67a16a44d6632ab3e851a0a68d15424f4b92b29ea0ad198edc8ca5a2bb19a2919989191732d3063a28d31476962d5154754d504a2a628ec66564744660a9114b8ead482d163767)
(k 8 13 0x45496af4414b54f6ce8fa362d52d5a6571d17e2d6324667a564acaf65a42e0b3129a131c6db48326341488a0ae5464f6d30911bb990520b9d4c74623ba32029689795e0ecf4510b46daa8a9415292d22ab9ac92d25252c16624f53125369504b4a83492836125b598496946c8ca72ab20ab4d2455a0a2ae5ab4d663a34c8494abf1052d31d5fc6c9ea0a84c2f4e2322ae7a08eaba1c742d32b25a4a60aacaae861472d9ec245665a2967a4e4c91598eaae0b31c38bf34d4d213410b15cc648e9052324660b8d4891d5a8b1232bfa2c6c4f5059892d4c53d84a8b0b11b2835d202a5a2847d4b2d15652c166232493122830bfa2cb451931a2d06125342e5465faac4c53d55c14414a289164972892d557198e92ecf8b)))))
(br 161
(k 7 11 0x1271d1221231d49d8c2f56d5a526282b69fd46d715a6a8d5518d5498415222f6d226a7f5fa4dae5cc2c28f1e4242e4e64ac772f2b29282a2a5065a15b2915aaaa82d5456ee3045ed8c24632a4d644891abfa9305292bf1a249a54524bdd46528caab778e959474ac8918eafcaca8c90a2a9a8bf8eddd72ab)
(br 153
(k 7 13 0x27b2b555152ba9edc4504c95565a8a8ab9eaf457a56172733d94b2a3052548cddc2254a5549d488832948ca7aaaa44f25dd465c92c488f24a94660abd571d0bd17b59a5b5c64882a7a2aa82a44af51af4a50c951ad50628d414f42949d519631d5ca9331)
(k 8 13 0x365494f4b12541fcc62f4e651afcb687b4a8599cc39a8d7f8f27a9aa329692d464e7a71464c642ac896d05310c7591352534958ab31d4b88ed8caf16a23a912d6b29515ea355e5ca6a7216a5fd56f617e51d454d23aa8c6496a7b41c594d2725365b5546484a7a96d055f6712d98a3a213310a5988ad84cb49c9062b2449e4971dcb88ea4c8e972831094765a4b4528a555c76722f42fd7b1d4166397b194125b091394f522aca62244bd8eb4424e3ac15783fcb46c993051aa4b5314f60baf0fe5049125ac9829296a848ad3392cb3d4c4bcdb57a931b25b45e8b2c16da174bf5056dc69fc82da5264b53d23a0febd96a943fb541fcd944acb05418a5141448c9b2c143f9054a46550506d55192daf4b)))))
(br 85
(br 171
(k 8 13 0xaaaa228aa38ca42888d10aebf10aa2a52bd9e85fd54c91929708525d3f4cea31915199c860a4153d0bf3260b511465fcd464a5c99c454b312522aa9c94164b7455672d5548d52aa9cb74d11ba29add9ca82c9a88468fb55454a8a7aacb765617e829aa94aa4354dd4a57e4c593514d67e3242235164b74548b10fac9a8c7c0a354c7d2b649833f4bc245fa32ac88aa34dda48d32fe7a9a935466620bf3d4d54e455591a68cca498955b6cd52e4f52914faa993412a298a56648b5b1cd44ae7a948ad32682292c99aa5e3e15d22a48a5e3e98c648ca63411199ea2b2911f6496d4f6c7359f977232b897c2a5519ecc666b9)
(br 83
(k 7 11 0x2a269cb57321454969112951a0b1485a634f172dd38812f4c92e4914fc745ea0a4b4acc051a5653e4e6ee59c912825156f9a92d506ceb990846a7a4f68aa52e62b430b4d44d325b351a62e66a9fa789ea633534ec611a69864a445a916a582d0c9a8e269cc6ee2448291a34e7a4f68aa52e62a2d4448c15addcbba62910bd5fae6333f)
(br 75
(br 167
(k 7 10 0x444324d98a9153cd6440992262dd88ac458ea258e6a2da5ccb45ccc45ccd71f1f2729697214ad114a1c5932b192911929f8e9598ad0c5463a4e54111a2554a485732d9594328a516aa2b51167e5b2bc7d9c13f27309a8c742e66a90c56865a48d262911693891b1d0c990ae460abc23a8d2e7662c541554aac14829ff564e555bd8be3f77)
(k 8 14 0x2671d0c1a1c245d50917298e66b32b139ac8b999e2c54860c7464ae6863251d2e464860d44df2bc5e1c60a3a5651d5c860c7667770f24a94b1043defcd93044652d052128ea542132d4145a9194ac75922e66a2554a232b9291931d2e484a3a25505489b351093294ae8d172a9c38649831d162b9bbd8c5c9675de3212148a6ab96a8b960abca195134e3adf8c92e5461725a6a269c7531579194552b4e45c8b58c9831db391518218252d726334c6e26ac930451ae4be2e6cf1d0b959e3b312622449ab25723444496a48b24c116ab98ec644663a0918cc769a2e6ea2628ed948912298ad60a474b91614c60a2e4918cecec62e46357c7eef3f))
(k 7 11 0x11f17e1c4bfa191a5441bb45a1d953915199a731f3ec748e915152a1d967eb90914ac4f6a3338e8bbaf6622333108d4663a2730598a445463b335167eaf2424463a635215c93d4c4c68a0cae42b9242afa88b96985ca2a8ed0ca08a0c8457ce552272d5a8c7eee54424351a08a2d5490d065656515a1ae48aabf1f4f))))
(br 167
(k 8 13 0x139bb89cddcc62737741882ddc63458d513d9caf5262444f50548ad3a720b7757c7c6a9a72b2620633f907095f9af6706e9a72b4fd5c2c5ba909058d93d8a858cc45c85ccd62b43b98dd1154d57257c853d41506304b524448a94958b99098c4851198a4d7ea72d247d0546841931aaafdbaab882d5453b756d55c3254e6b9ec2be428da3e93c786cc4490cf4a6a832bd3911131489728ad0c4e535aa891a69698284e5ab55579056bc7eee22ab911564ad53e97)
(br 171
(k 7 12 0x1550ae4f94e699191ab554bab2b91a62929eae5bb091a6464d54bb5ca49ba272c92c5462b2a35c8bba5daf1f2563249f8488c8813b8bd4f94e8334c9ea6a8aa5d733f0c1848bd5caee145c7aee4fca5af4b)
(k 8 14 0xc70b9c3abc2bf0e14a9363d8c1226f578c14b8bd2fc9745837afc974187f1930527a98875b6af43f9394f522d549b5c2f5161aa6f578a3b38c90afaac24565479759c6ab5d2f2b126bb864a5d4663939544bba2cb4a4cc7096b260a6aa5dae5dc8b129bb8ae972b2a35cd0c9885727d7228c5fc58c122ab957852d72af262107056344c4ca2630548d8d398f8a2ad4d594afc4c60a9ca5210548b26328aa8c9888f94a122a398c15921a73112294d0c60883232b4a4d7f1fb1a7297bb8a304896a835f92f8b014541b260b3109782a03295f94b1929751ddece1bb835c44d6ef4528a4660a1638ccf42fd6b3516a4f9625ecb5725042fd7b2d4154a344584b15dd7ebd57cc54f3f)))))
(br 133
(br 167
(br 67
(br 92
(k 7 10 0x27ad52634b27add24a2433d2629ed557e4948125698a95a628b2b2a25f68ab3cc498a3f3d6ed945157a256bd88845556ad152aab750251446e8b3115535e3f3d4544ad8223552274a95ec954b4112b6093d6a93d243556e9558ad64a5a82556122c460aad5a34e2a28650e4b4b0da69957556a8d328aa9275bb35)
(k 8 14 0x499b3052569e955a6a6a48448c7c8b5089aa348889149aae124d48fa4247e7295e1c2364a4e63f77578aca6b4b12260e135552848a8b252ab3d14eb3cac928a0d56564ae8aa52222a5560c29ea22ab088d764aa2ac52213a549fc40952912569ed154b316e9254d458b5c126aca22916ecc5b2bf141888a5cf4274b15f9a7252831f4988f84e962bf34e4a934441bb5541458c948db4c2cb3d90a4aab49892afcab88a466250453cf42c355a094b50557112962ac9ec145fa0b418fa4d5e4942aa95d9dbb314f42974535e4a988d759e3e514a9496574152af427455d0c0d7b4c9521b2cf411e52b5d432ac6bb4e4b35a585bc4bb4e4aa52f50922a5eabe82c1))
(br 79
(k 7 11 0x1ba8a84bb7515046a5e5783319350979ad0c90cc60a255151414d6428ad0c50d4e254ad4bc9488cc556c904795a9ed064a24b4ba18d395943141a5c9469cac52daeb2a56a5ab94320ca553af415aab909712562b64aabab82c64b711622b6424252aab4b92129d7a09d5ec94a1ab290c548aa85aeb9)
(br 187
(k 8 13 0x12ec9304a6ae2bf09d2d36564982193695fa9c1bb71acae429e0a5c5054b905a59695654d5fb5d454fc47e9a20a275565fc94928a1909825a56a53abcb8a9a82b5eb3392b214b735fa962acbf26c8092128b43b9aaaa717e565722fe22976e9ab23e90e560b3117f648a1c16fa374abd0ee62e4d74c46eadb43263110ad5597298852b25056bc969623e4869ad536492856c15ae44662c924a8f951caae4354a757ad6ab35)
(br 211
(k 8 13 0x29c92a6217290d06569727a5ce6a4946ec853da09ec4f5314b9052f45ec851f6ba4c9585ecf490c166217a535623d93114198afcd349c6c18d7e2ac6e8b956c86832b53860cf52b14a375925acc40dd1ae578331956b90c6af4b88f98c2fd05282bd31f1f34257c8696936b89c262c9135649827d0b598a6c8a8b19aa7ab91a634d26af5392b1925f936495414d572579644ad925f972579f46496a243252d573314b85ecac8297a2fe3e17a56d06434b6b8fc528fa2c90549852cc4c60c92ca55562634b578b918b6e95d4154b311056aabc6ea963260aabcb80a52a4935fb76631b17e2fd21a0cad4e0fa4fd416eb24a5ae46493d5ca9eae20a2967ab9a0c4f542932bd2b2426a94192a6a11a2f57e9357d2dae57)
(br 199
(br 171
(k 7 11 0x12b4949734c9095995829cf27d2d288a5e4aab296c120ab1286a29159a9352c55995a9495a6ac48286ab2650256c84b1538992b2588c9604b6d5642155b6b24ad9a8a5242a5d564aab4bae42364a60b0e15a5ea4c4bc96962e29734e56d7)
(k 8 14 0xb91724154a830918487524b0552a4c4adaa39916494c149abcd30a297343929412e63e34c84b24b51725a8f3592d2b195888b2662ab302aa8932552112669cf4192791929555c94a1a431512669c168225692d542ad731f27a82cc6ca125aaa0341192b8973434f46e8ddb8a0b31ace1c0f721084c84b1b89829734c4252a58aae5616aa2aac574b55164a90afe86121496832b24ab896a30464ae6422625cc86b343c3a9c4d6aa294bda09054f4575516495d17e5cd86ab352c3418f91f15e2b93d354adcaa0a2c7415ec9696242a71ab36545138c961d364b090a552509a9289d7e24a46b243a932c14ba4e86d7115a18b2c7e7a50c84ac2cfd16562c4bf0b155a5c95a9c889a25057b3d12e90c166367))
(k 7 12 0x11f454c590c548d68f1522f4b49e4c12454a8323e20b1f50a4ca0a0a504a1a5abc4ad4d4092653506444a913282a943b2f905254609725f558b514b6aae4a0b055e234dd08b46abc6498241482d651a6eaaf2e9701d682c92f6422acb52f52a5344c5bb415f8dd262bd1725f17e5aa2a9772e86494a0cc498b2fb38da9c47d35485ba25c92dfc82d8f06495351596ecad4f57))))))
(br 171
(br 162
(k 7 10 0x35d553746bc142d60aaaa329724ab8a0a414dd5be6b731924a54a5546ea6ac95caac9a925c0a122acbd529292f46a97ad78c8a51aab72f4b5aacac37592529292e2dd2f5722941a6d580ae50e4a464c2492a52b9bb9434f45ec644f4b95eca4649aa324a6abad35ec95af4b0aacad924a52b5288acd46aca48ce25733f)
(br 107
(k 8 14 0x2f45b14a930ada08b91059aa7b6d1595067a9a9eee61531927abd2822f533050bd82a9506b71926a9055693919335bb82a67aa0ae50e97091829052eaca282ad2c4e617a9323287638952c5191630520b2920b35538b0af4bb8d584962b71631920b59192acd044084366d6e5644f5728b4f95b0b94fa2f1e47c393d20a9ed0482cd6e62e4b28589ab25b8b2427ab96ac65054bd0c5e935aa8971639eaf5a61524e890ae52ed52f6332b192344c95895a52483325aa2d22b6428ccd49e9214666ba7b685e8b782c9416ed59ac64a1a923063269ca6ee1d4929066889d64c146097257575524835bb56b34b)
(k 8 13 0x5355a6ecf5390c96ed046a99212ad5326aa6ecac4aa722a55a49455ca455ab5a25895d5a44eabb65056db60aaacd592a085594e14e68946abb2c954124210f592b37192b1dbb4314d2b42155b29122568ad94b55415b92b649833f18f1ba57648c9344a52b56e252ad0aac95a20774a906a4ce5aab7272c14389c9295cd6f550b2aaeda6ea4294d0eef4b2ca9a971a49418f855cd49eb7447dbb41a19419f8dd26a496537721e964d53d52d3f11fa08d5152dda19418aa7a47c485ba8fdcc8fda54b9ae542d4dda1dc6b2b9)))
(br 159
(br 162
(k 7 13 0x12bac8b91292bafeeab0d8c34cbfad8b52f4ac96a5eac48aafec6a7136b7971586c646495172bf2c49aacb5b2336fba88297e4aedeab5c6b22ab75c18bd5542fd7b3113657c6c9a8bfad8ab2fec743dbadc5392e2e556324529bab1965648a5192975aeccde14ab0a9ac18a5698a539e2c8485ed0543528974c573631929b5bd9cbc99280a86466625a5634065377)
(k 8 15 0x55563046d36922455a58b44c9167554a356cb45352a525b217f492934b17e2fe9355488bf192970d1a49655352ab751b542c74d5fb744a5a28a9ba1aa56add294d5b225c6aadd354b4569a329518dd4d5294b6d343192969692ce59eb3556a8bf6ecac2caab4a451cb4b4d2c82ac5a260cf4aa96595a924a9629e92247c57cb5294d49ed849ad0d4616796d0c9ea82ddb4880a564fa5ca7167c184adbb83539d45a8d33552a589464d52d123155b94eab0dd9e89796dc6b2b90d182905595ba5955d4e57a236dd16ebd488b91ba2b60ad109729cad96a6a82b249e8a52be5a4b4af53af5461465f97b5514b356c97513652d742feca16e53aac5cdc455ce6b32d1922bd5aa1a7305058d32b95f9922fc52b26ba6ccd56b31))
(br 161
(k 8 14 0x2b291b1a1ca08aec924ac10914e44dd05922ad82274a33045286ea4526acafd0f870b1ad2912ab294e57e272bf272c951ddc5353d6884ea5b65648915296d4e52b2c6aea52a586d526aa916a9554b4aad354156adc948a6cb55a21dbac71692d250899a8a44488a12651a4eb645948949b256e192911a2732256212f654a4648ba44c154a344c74845f993251225959305568a92dc9c8c6bf2969114dbb94dacc85aa0954957e930a6c957f7705fa950e398c9459775bd4b49db57ad715516f2d5694a2aadda08751ba91326ca2a3770a95fa1c4b50ebba5c2c56e2dd42484ad4b9cc5e8634ba2dae1aa6ea1c9094a122876e96aab064ad64a9edc6b2b9)
(br 165
(k 8 14 0x15d5045c8915f9bb65272b8e8425ad53757e505737d1825ca822c648ae4c1163c7b26ca1aa91364af122c115a48ae4a0b270e9725296a722b455ce55e2b539325364e49125a28e73655072eb725aaa93d1072d28d36b1d9c528d92e55a58d055a8aec957a1362f55ead326822fc6eac46395ebd1a25eade9b3115d6a8af2dd252e55a2bb7f5d41fc916a92d5ee446aa5b3912263a26c62946caf6624b42456f0527a4f6ea5258760e736317a5c982354bd9c9879edb6ca2f42f60b614e414a7541420f36bdb6c9682252aaaf44693641507d7105689555e9396adf69ad70919ca8250451ce52e28c244a36ace541c38c920aa513657ad4b1a9a52b766212e5ba0ca4b245acc5415c875141324d95bc14b694d9cb55af59)
(k 6 9 0x8b0d537abc94ade4585fd554dc3a1c6a9555370e4b55527359cba5c55559db95515759cbadc24255d5561a085fb746e8ab688a516355add7b315667a3769b67))))))
(br 159
(br 165
(k 8 12 0x17950d3126a5c96d26ab9a1a631b16d98894b5daa354b59ac6494a9a2bb291a34d488c120b65536da2fc830a541b6468a82a30c59dd462b4bd4996c16f068ca6dae2db355066325292272912d66216a9b28e8659c990b54cab44c97e1f5468daf526245672625f182414ad295225a92c649829b3185a97e604bfb2d545ac6420a9b2fdb3430b582ace5f8b52f547315585ad0c4e9b331272a1a32b78ad2d45764abd949f4b48934c5b25191932536d7d6828d696bc95191b331055ab4a56c9655bd6a6501dcbf5ae2edeb2db4526522cb432cb5592894ad6321a2a52d662911654a64a8c9392ce4a57eb598af4b71d)
(k 8 14 0x9511d8ca63051aaacb7651706970a89f492d060a466ce46545c1dcc4c60aac92617d478712984a622d2566cf052fc20e0aaa92617d3aa38e88ca5228e4b4524b312629295a2b531a098d4c6ab090d1a1a92928a3988a34c6aa0914eb24bd8cc751214151c952920aac9591e495b38832aa7d51c748288ea0d47315a9254c4566871d9c91529aa0a4a4165220b55b2894a4a912aa649a2a39cc2429ab58c8bf2deb58f965aa91929b554ceb25456353539b3c7756ab11db897a29aaaab450ac22464ac9092e3522b4906d1192566ab4506cd564b1d828d15153519256aba98a8b2520b1d589152f4414c13248348ad30926e928d549602566ab452862ab0592c752b1b))
(br 171
(k 7 13 0x121a0b5c989214c6829ae6c4166333155526824d57213b4117a68c15359892506ac16524d5936d24a82929a08aaca66aad1414d55a49535acae42fd21949929cd1490a6a3454192cc6861a292cc666ab1564c4d7262ab8282aa916ac26525646bd04aaca44c60a999084c526d78c84953a496eb31182574d58cb5e674b)
(br 143
(k 8 13 0x4d5250aadbd126ae722734d506e61aa4ece4a8a7329b1857c955127341bdc242e6c617335bdcc42f2649758cd454d8e91d98ccc22692354c1b6a9a595923549d9c8d54946a993411b2894e55a2b48ad04a891548d6572364b54cca8ca44a535bdd54a8c663b432a268883648c959d2a58820d930509554522556dad5ac96d534c1324a1057d560a64ab68225cb89255ed6572173592c5359881cd1a68ab4689829728456a9ac9282acae6871b24a4857358c9a921416837b6b9052f6b1c966254492aa29124b6912a6a95b210b64173e0c7059bdecb9e2cb91755a8a8ca60a8cc7686043c5535a0843e6c63649594d632d72a245451a44c9829518cc7482cc6669b)
(br 85
(k 7 11 0x26b2117a44c942b686324256aad5282ad908a69077b1a25c9068907d6ace43c9552e512244d19cab65210657d54a695b43296364d1a6ab28914a3455aacce64b0915e3266a224a5abe3250d815564220d3317b4b15f4d5064b452a24265228d59908b59a89cafc8489d2bd7a68e54b91228493a57a8e4b31)
(br 77
(k 7 12 0x276e3250a1253359084ed44354fa354da3255b218284a8c956c84a6a52a3121a8a864d6c6bd825a0eb7058a88329b331824ec64568f213ad9369634189d3455f0592b5c1ae64d34a34862a5c54d6a8aca83715364a484275aa595a2a0a971922aa515527d4246d1968abe0b4504a54a9716290946b5929251519093992b260b31)
(br 141
(k 7 13 0x2b4fa4b15a64962731a24e95a1a3595060ba115d3c95a4a8469927315a122c9345424b82a0c9917b3110541932282d125492a0ab1a2a62a515a514418b3a0c957a17d2a58ae44957a4949f1a2ad2ce50ce45348324d2a568d55c882d3492d65a245583558485352a1435582b54b3959aaaf4509622455582b468a2f662af)
(k 8 13 0x2f4b52a2545a30520a355462f4ccc164a2f62205ec850550a0d338ab5c6b8835162a22abd88a94a1a525568a9a8c1929292a3458aae40d794ab35590857d36322bc5ecc565213290792149d6b94d57c660a2e4aaa9a82db4a6a525ab4e6a262464a36bd74565658286b9e49d5957a2bb0994e8420a51e655d4eccc828a520a94b5cf21232984a0c46922242d74c57aaf928b2c14ad20b3924a2f4b22b4bd9886c4e4ad84939a2e0c9317a5aa0a5297235449505489744a5ab398492c20e0a14641c164a2f4a1307059494d41450926bd8cb5cb74b)))))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x200008000000000000000000000000000, 0xa88f02820a2000000000000000000000000) :=
  (br 123
(br 121
(k 0 0 0x0)
(br 119
(br 152
(br 100
(k 8 13 0x5fd2cb0a965863646d3f5315e1dc894fc8c21cf64a56e46d1d4fcbc21c52d0f2f5394b253430a743a86abcbc86d1c2fc974b5418eced6e2e44a65ea3d84894f8a1123a5891d2ed29c9b452e46a3d14476c29157a2c142b72a653e5ea78d8bf254a9ce4206c32d2af4109753c6d239da4c54e7ea393b0b994a4636296a9a727d28450a44c4a72b99189fd4d470bf2e495b08b2afca3d3e733b15314f9cac33b5394795cb4ab93bb0d04a9adea3c8e3aab)
(k 8 13 0x4bd5347d2344891c1497a468723657ced42b10578fea0aac9b5284d916b7137a99615067654d4b2a2b6a6f3991aad721575309b2962226e9b92cec5cc8d62bf0975c8910eab94f9372772358b145092e58889112a12d497a46974f891256a103da9e5ea526e27aa58d8870a1566a6af296969f4184a622286373b15e9993b21d425ad1d3626ca5cfc23c44a44a7a94ab9231515f299b82847b48a0cac94a2c45fa962252d6994e2e7f5314226d393ea934709ba6d623d8fa12353293415087d8d87b0654da6eb114950d064b3b0b99ea562857e54d653ec8d56c1))
(br 148
(k 7 10 0x256b904d957495ccb4959564acab54afc5054e2ad72141abcfe92c9125448c98e89ba5c45afc9ea6e95a36ab5cd644b95a25cad5794e5f85fa9cad498af294a72b44e5aaa08a0d253d8ea36b9558b917e97172a5055d5d498886d57d3d50636c14dcec48c91afc9697e4ad1f64a5ca0923aaa7a2eb23a4aad7345)
(k 8 12 0x11f4349195e48d592ad732d043aad1213a8b5c844da6c251445ae6a31d0a1928a11665f89b50c96c6217252e6b226c8713792972aba781ad421558da8537259d8a483692a972ad732d12a24495a5d2312a91a2d731d64d0486aa2116ab29d0e47c41b144751fa2a668957817955d57254dced820b753e82ab47c4ad562feb31518a50556141b4a5d23161a48974fe9eab6489dadc2c53d91a7eab5fc7409b55afe2a4eeee26eab276a7855d3ec341b49495644ad574f51cb5733926e9692d292b5314a48a794aab9fafe3a28452542b712316251d3f3757b145792349562bfa2855afc5157e156bf45926af0f24aa94a496a5551d12f255f89b937097b4959369a148d2cbc9120fb795beb254d5d572560a6e7711)))
(br 100
(br 143
(k 8 13 0xa92e4529ec6292b2e50e1949d314f6af145a6a52a584e98a7b4bc23331233454e9728757c8c53894a46628e9452924ad5e4ad331d6289915b8c94195c8cb8cbc8ca3695ca572b715e29c7b8e95b54e62256bf314264afa88a89634950656b91ba629299589d2941d55e5b8b943c66b7311856e98a2e48710f579585bd0eb90bd3da72af416b745918a50d16ea2b314756b0b917257b163b2b97a8c2f450e8ad1172871ed5e3147b21d4611d1a2a52e4be15b1de32b943a8c1726295e9628ad1314519dcf6272dd232b943abe46263051731d122629295ca0c4c572871295cabd6e8b14f57a628e8a5abd3129e44c76a651452f024eabe462865b8b2a669cc8e32296435532fa7abc2a6a69491991cc5a24c51d1319aa9e16ea8c76964c4147171d23b4f286af45d4c2763a23b632be9662caf45c8d7e93)
(br 140
(br 92
(br 148
(k 7 12 0x11d584991324750a972c25051d1f48ea250abf12e52d3125cba22a6b4dc8acad32a7143a89454b8a0d2d59282bf4de462569bc8d4798a2c4c5435f8a3cc6c2544912571d13a8ecc50aa311db384bd2d1ba185bcfc97099216b214ea2ddd2e27c48a2aa2a044894ea2a5e7f430979fcae1615e5b9154fd0c55cdebe59455d41aecac2bb6542cde4683)
(k 8 12 0x1612bd454b49fccc2656e4589f85bd65414ca0c565474c959b084cd650a97518b194f8a9fcb3a9e970a7d962a9fa0d572b0c62dcea27c8dc548925d322865b25c9fa8ab7519394593f0e73327e454974fce72b22a9f93f99a734f55a9c265224c4264bdaca15466bcb2dfd5618a98843d650aa33b8a316e990af3ba1c3f90e26365bfaad0622c98cac41916b71429893155498ab345bb8a2cc6ca2844c68aabd94516ea5167f4195aad7e17e8b214132dd214fa2fe62a0aac41a7e6f2312e48d221514ca5c42c8d464c49716baba8e91a627f55821646a33b8519573f0c62aeae9fc8d0653c9f0b59cd4f9990d95aac4ad56974c42dd464c44bd45573f53898c8c9f9234c6ca2569fa05234c6a222c3e92335a635144aad7f1d))
(br 142
(k 8 14 0xb18e643d944c92f512c2246a295057a8a24488e655d4f3fa46832462934748ca8a248355abc919514a84cabd12a3027646915196ec50a0a6656135abd8486a4502a287f1cd2d12239cacaba6b4f0915155721a87a787f1ce6653c9f8fe4593f86a1e576b5589125c48cfcb762a9c182489073fa5a560fe9a9f4a5a44c19222449566d9c3055fa895f31660daece730cdb3abd4f1455252215735a4481a8891545122668960cac55d221f4916088508960842d5ea2889f4545ba374fa4a9121bc5512ab7368bbd3eae91b586dafcfd561174509128b493e911246f298aaca28a8a96912c74555c2dcfb3f55cae46bf)
(k 8 13 0x15125491a0c9f11b12641aa439a5a1ce560fb35a7aae16a72be46d26459291a494d05565dc9306b94a8aad91a7d09155ab646a83550e634a8217c999cd26a191afc9189bc8d7e48ca08ab91afe6620a9aa5343041d2da23466e24c49a2ca4aac55cac55cdd7f2322229ed629d5faa9a25fd6ca389156cb29653e98aa3cac594a0dd539c09a33791b768a2ac56c9ca6b1562c2e9eaf0c55394b56d4125228288d2e7e252ab99a457e08b57b4457b142de83558af6898b2b13755a562749326a95a6eab3495b4de822ad5b253416688b28a5de96253579584ad066eab157a2a969348afe4614655c8e8f31)))
(br 134
(br 95
(k 7 11 0x5056b99c752914f29e57cc6220cd9bcc6525b5532669fd7e3aa902ae669fa46621173182848cfc4ad15a195d25e7eb905369743a094152ea7319485ce82608534c148aae973f122244e6a5ccd2b8eadc9991b4a446ebf1d46929a1929129a991b504bbd2ca5ca50548cc460866da491a5a362549152c7399c756e93)
(k 8 12 0x4cca2cb50514196cbca58246b2af2dc44a7d732911620cf62bc7b5189498a834f95737161a0a520875cca65e17262cbc94c2d162652901fd2e4cca57262cbd6e14f5c95f411729ca632f2831d1315cca54642ca0ae458d4f858a0c2d728355cac50c55cac97d3ca585895d044990b4be9e95aa4a0a363a14b49cbd4504890ea997895cbd6f31688751565d296710ab95a642acb8da69e29f454b6973929f4912b5b8226ef592dc44a7e87292564ae825bc757253d392bc4bd5f11048a654db494d29a8ba5c758aa7))
(k 8 14 0x14d4e44eb353509d2c4245635155dcd5b14622d5e1532c539548b19aaad7f3746c5457225a9929cab17323a49392822f2aad0677239b83054f4f0aba9afc27ebfa98af9bd444f8bf4895f4398c5454855c2ca9489820feb90fe30552aba884ed5f45132b962857aa248a2c539522165d17e85083a8a652228f51609814ec7f2a2a9c5aacfa2aca696158e76b129b51a089aa4c48ca54fcb1548b153e6aab08707f43ae5464bd611234189513f97a0cbfa8962a913b5f92341cd5572b15221caba78ab958931276718a9ad3ea614d8d9ec3faac2a52655d3e5ea798c7422aa39192d525394a44dea29c885a7652af2942dd7e5392f5252926ea4a7294a8c915792952a2d4f958294afa6cdc9697e4ed2f09399aa4b757c444ecb757849d0d378289d94c5662d1))))
(br 94
(br 140
(br 142
(k 8 14 0x2cc9f94591afc5189322d0a9292b558a714e55caec21614793a94a4dae48ca31029e933b0a72af91124b2b918af0d682a4512ab5f847a4448a8d8aa912662891acce209359ac28f15e23eaf4991f5186b27c9359d15ba204c524cb753a640db4b4f82253e8fb09259481b5614fa3c4488751d1eab6e8972968f5bc9992f292ad4e1647d14fa3a3d2959b04a393e4481e539409b4a085f40d152e14525d5f1f2fe462569709fdce4625ca3dce969f5988f21c9f17722e3e21e572323e161a3a4691205ba7921628b6595a5c9f88b4ae46bf51961246a3ce44ae4625d3fb39511e5674111e51d232467f2dd660d73f0d7235fa445395f4ac8927295cfd235fa0556b9)
(k 8 14 0x4e88ba1d2c2249d4c9374e53e234509327b04693ea1a2d2d27231432a21fc7950cdd3e10e994596b52ca11669949d1c24e464d4a711250917374f9232a57ecd047a4e962ccf65589ba7c49c8c4dc8fa38a8d148f91b75322acbf54abc439524f88f18b1b1b43dad24cd152e2844390294a8b4b16fa5a469493aa2a7cb68a2a864a36850e8aa74ca5d2624a5154e9366923122970c1a1a348b3155e2d297097a399b6d0da21d4e5a55f4f12329dba0af4794e8111ea11bb414bd1421d4e51d1e091506dadda2a8c4cd1e2dc8153aad730b1124c8a3a6f1b17b9b9ed3e48c44a464bc2c0b3af93345919ed264dc5b68e9ba5cb345945494a722c2853eb3156499422ae7e2aca9126a11434191afd9a2467b2469322c1569126f4191afc047c8e4b4513f3748b155f11))
(k 7 12 0x1272511f8295e53d1f13254a9c4cace3add2160a128d8b0b928c52bea8858c8eb2dd0ddb0838a66296aedda8cf44590e9788b5bc7e3a247252cc112ab47c4cd533d8eb75833926e15a152ad4b93b5fa4c4b9528b92892d455316ebf8fca44f84ed1bb0a6a9f4582254246c734ba7d8a2a52d25c9d93ba78a932a8458942bf2cc2a54212e9f9ba2c5089728d5223ab344b164b11))
(br 106
(br 128
(k 8 14 0x5597ea50d7b3809ea155a6e9f3b09f9d84344ec9ea14daac9fafcdd330d709ba5cccac92e1af594fcdebe2fc5f855afeda8d2dc53c4babb5f12f6d0bf57eb69bde4f20c125d56182ab43d3c17f15afd6eb22d455556bf44a6e772527658d332f73b47c95852dee3f415b84fa769b046aaece5166616e55d9e76277678dafc2aeb25567737af827a56c6d3e5bad68729041ade5615b4b5591f142a5cad6a22ca31069f0b514ab915a8d54506ab9bcbc5256a5089da8b295f89cab73b13b2ae925257f375062a2dd554de3f35)
(br 143
(k 7 10 0x4a49708da5972bf152245824754b5f8a90a9689ec2a5a34b57a4ca2a522a572a3252518bf1ae2c57f2929ea2b4527530b9949392c4959464b536b98e89ca52d11398eae68ab70b9578d149868cad472f)
(br 134
(k 8 12 0x4dcbf2529992e52d33525114d8222a93aa1ca3a3848953114a53eb5099a6e9f94abf8881376360afe52cd12f608b515ed123629452abd56bf88d3c9c844a6d11252a95a844ccc8d9122453f52c5aece2ac9b9993d8da4d6ec15fc74256ab26e2de572fa082dc974acd7accb4a8a8226ca5967a0add7f1d14b95cbe7228f632825a8a51224ae82b75fc749f92e21d6aa894b4dd551e45593626d2e26e7eb548d6652b9)
(br 146
(k 8 16 0xa687549c8c858974393b4f8afcf4b11b42fc9391d5c91ccd833926648d224f89727c85a6d6a2769309da4d7e9726a51ad56227ca328648c973fd65720a320d2eb50ee27e7a4992b51c8d53292762855e5044dcdd821635f26c8a9634f48d7e48d0b15250a8c306668584dcd6c125a94952979da6d6b110c12567b5a811a54d2d2e9307b5a952a3918286b14ba4c50d26153235a87b50ca958a8c5a84b5ae5090e9712e4dc2252e8742d46b5304af95fa7afc99a9228555adade224fc88a6e9715f50d26bf94a6e7642d2f16e2dd162dcb151c8d720f655652b525e2fca19dc5413b4bac44bd64a996854a175b4553b11075276be24526122bba0d2bac84a922d72844a68a71a896e0999d5ae8354c8d5ed1)
(k 7 11 0x68a85624d56b2d060c45371b0445364494349588a155d8315088ab67b5787b4b8bf2ae6b1ed472325213950b04b98a88d92d1d53b4d916a119a9588a7c304b99c8968b75f9374e54950ced4f688a5ca63b2b)))))
(br 136
(br 91
(br 95
(k 8 13 0xb3d049d4d846a6d5355ccd2321a4cc5751a5766696cfcadc8e324ce4b591261229394ab629b6116152ee6632c294a4d3666c5260ab0dccb789194d2e7e56ca4d9c488914994dad9573312924e9662d573fa988b2ae47312664a486cfc5261b5348d2229c9b25480a044a4a9a53319991962c46accab56e7e46646916689cc6d552724e60331236ac9339cc354b45048d2e7e24457d22ab2be57d229b9984998251696afccc55c8e322bf3326691aac498faafa9a534bea675f4dd2e4b1d14a2a67d282cd2aa2754a5059b0198862a748a982cd47411b294098a9b9284dcb4274694dc942948ba98b6aab014ecc6b73b)
(k 8 14 0x24a9895f99850c967649496ab3310b4cb64a4e6628cd1502494a3cc61a4e43da9b318db446899a51e624cd324cd314ed6a4c45894275040d668b3b22a9996b148c9824c52d27ea5c6492a1a4cc21ab54990596d2e624c6769b1458694b54d3b98a95a21372d09fc2c7b418c12663a52e63196288dd14516671910d4dc9428a8352cf6136838da76a9cc4969318cb16b6a71334b632157334b559868ab9289f8c155c363a0ab9fc648cc34b125a26632c511a5554ad1a289b12f8d8cd230ea54982ab9884a52548c648db049fac68d94746e6224a39a35310a198a968ad128a8d91b96b16ce12280c6c92a5b0d09149496c051a41896c354b452e25090528450d14258f623291a2a0c8c8d13d8c53468b4b99a8e5ec4e54b4512ec591cc6b6b3))
(br 88
(br 146
(k 8 13 0x26e9da6c59a34598ab26f3b4d91aa126ec125a24c91a1d420af93f3b4dcdd82d70a2a52d715e4daae7691afc1eca9ad89715f469eca2891a3652939da16246b32859a116a12a55e1022d45a896a049d4b9ec93b385f8b59bdec4edb6624b48d0a0d7cf6499cc206bf372929d50ced36d11161464d93f3b26b2f27f2327644de43a89f9dacf599b89da6cb52fc8595e4892d23712892460af91b452e2d33b508b32fcd2122af47513595268a14916d34449d496c2d1ec5)
(k 8 13 0x129586ce4d69f3b2ac25eb325ea16697f411665f8b32fec2ad93b4be9f4b2766695f2668a26c8f136cd06bced7e09b52a859a9315e66aae9e26c4d91e2bd9a872764ed9a9fadcb413e97d155e28428e8d93a4fd435f4daad9a4b53559c5f9462d49f4db145fa86761331b4b529066d863696a534708ab46535f1615b4c596a52a307b0d156d8b3b51c8c96a0a50896ad4a1a3896ad4a19d8c114260d1d235989d8e69751a7daf3714229cb526b37608930af4d49b55ced7e09b96ced4d6293316a50cdc93050a6e6f7b28a26e6e43d6d5348c948c14a466a5b471429f9b9294985aa7d473b6b89311b4a692534a6d1e6e28c519bd1b26e9db6cec3352d9d85ac8e9ac50ca4ec669574e66e8da5323a68874ec9db165a4eaa5a331))
(k 7 12 0xd70af419125f8b3a3a4c60a7c08354b35672f066ace5e5b55f5542ceab2327daf3718224cc1b69372d4bf9d8a3a5e25eacdb66e3087b4493794b45529acc4079525299ba6ca8a8429f3328349a3a5ea9598a792f98acd8212da7a9413357cc54f54d4c9f95e5944dd5e8d91c657eab)))
(br 133
(br 85
(k 8 13 0xa0cfd2b1594542e8d6504ad39cfd722e53f45423b595ca9e9e132ad282a39419fa462c256cfe5220c61584b0961a295786a44a12471d0a79fa472950532b995c648e89b1033b9284f63b41868a0ccca095994b349f81cd6f3316e4b89b1cd033f5cc763212f48aaf1528e47c74b3c942b6961472970a54ae6830d1355393521c31a7e9b1354fd0ea3a3e3a4d55a26d5911e9c9519fa05471478ea642ce8192a73415cc669e26c971f567102a3a3cb38a89371d9fa9329047c76cf410fa9487d8ea649fa8e2aeb3ac7519495a183c29534fa0c34a7840df67e48e922aea4a6e8e2a2b7ac229e87c59f5672de59ec299aca6a1b4a3cf519083ac8df251524194e2659a29e8151d730d24aa1a0b7656c1)
(k 8 14 0x28696a0d5e4a56ad111da095746cad9c81ed4f6750e52c10a5aca4a4a460d66324655a4d58a3168a5046084fd9a3353d60d654594959a0c65724a5234b466ab49199a264266327560ae42e51d4ca9ac59589f94b4fe5a5cd6545474a291d5aa5b2b16b25086d0d2646d0d1825166ac54184fc60a0507291592b2c141a65720c141cfc4cb163b195384553210d21b2b8ec6582c508ea2a991322b67e1d4f2cd0aca06524fd2928532c18cae4948265064693facca6324ce5a10260d64795c85ac9676d14dadc46d6a0c64751e2a6369b6e8b5948564a396b167214250caf51857d2d26a717257a3c24e864ed4611f2d4692d0cd2751b9dd05425648f2b29d23741159a6ca56a9b6883746eb464b4111e5ca732d096a46af2e51568a8c628a191a50a6c8f4552968a2e56b1))
(br 88
(k 8 12 0x25f4f12fa18af5bd14b1a9e48cadd4c45cbe8b5112fa785ba668b4129e97b04336c65fd435455d16e97a9c91d268a2bb4512fa2a9c3364749448d714e35e934556ca4a395253e7213e8fab65228c96a6d1b059d05295295f2f046d169294c8da33716154ed251d1f47523a4859aad5347c59c8d521531d47c2ad1e59c8d8256d1d54c949265463b3b13559c8c4a66aa1894c8d6626e24d298eced36c16b89b22c55d4c8e9392a31d6ecec2451624557235f9454a5530a75bcbcad853ab67611693a182b6533b4d96f150adaa6334af9bd348554c8da331)
(br 85
(k 8 12 0x51d0a569372668f13ead4c937133baacd531926648e3a26e7a48e624e4a9a8e9dcf48ccc6ce47539141549398acc44399a8da8f19a7947233411238cabd3b2322bcb391cc66e1371d4c49994e51d1f4f4dc98ab44de8294947224a8d3e3a29e136a99bd1e62b386b04a9a9254d499f9319b93b4e53723a91cc426ca79c967a08abce67e2a731098add4f3f4de528dc3582169516cf6313f6083ea351d23babb3ccc504c10c1bfb34b38a8d9ca1669cca2a92306ceaf999514f439a7b6d2eea7a9c4f4b322522a910a475414891a4d54252552cd9fdacab8913063a244a123b632aa509cd9a245455dd335783055f659bc8e32bf)
(br 91
(k 8 14 0x3dccd3115b2959aa426d738e849a14595418ca529126e62c10a9a0ab214e4dcccac84194e8da1ca6322cc9b8f826c46acc599375b99a4719141488de1667129d1b1f12d4bd3250452c9bbf94f298fa943d93653686afa2a76286b4c55591412b765a19419f9439689ba3a5f0d1434194b4bd3b538a92b69329040a6d5aa0a46a388329e524bc5696723a4d1662d1252919312a4a2a6254983298f8948a726698ce5829b1528b868a29361cd168d28a4291a29c4990a46a6d8254d04287414d94527466d0d33ada473147632bf)
(k 7 12 0x9d88338a66af2fc46a5e43526b325e9ea3e1271bac9432cd334128e9796324697d163e4bd594ee6f2917e5988acbe864ed37311471672f25257a47372531f10f4f4eca3a5e26f2f8f88b1ec2ccaf22d3ba6cdc9eca6473168aa447e1a9d90d4d4a91d91ba184f8ad344974b0a7689ec4bd3986a3f1b41894c344ddae24e1b470d72529f9bced36c1)))))))))))
(br 121
(k 0 0 0x0)
(br 119
(br 157
(br 85
(br 77
(br 83
(br 152
(k 8 13 0x5a52d27baf0bf474b188cac4757e9ea0ac79114f50513c5e4748ecb54195d3c90b165946ec952d2c23064b052d2b0a364b56992e4d4b20a4152d90939a58be9f770b93d905495624a52121690e2c34e43490f6996485a932c92e4ea4146caaaa0944dd27294a2290e2c5050b609625c9b458a65222c6dd16b552c74109d2d5925ccb63b672821d4aad042d522b188836a4458b6458ce64a1927b12b36932b1908d327b5509ed8db3418ed5c6c9a641539161609925cc2c9a972b14c9112fa4e6d321a48d32c669b75550b790cb63b47)
(br 53
(k 6 10 0x24a495018e901a4b24b90b99e84eb264a121ceaab2b2c64453b25ab8c9a3b745f94124a7b64d3429f49928b221290cf52b27252e232525692972bbd049ea4ab148892d2d2d554a5a5aaad1e02c1)
(k 8 16 0xb912e5c8a0a564a2543d8e69d6eb2464972752524f63aad24a4b5575dd2e26a8292f2146d2d495824b51b4969a55c5256a8920a2256a4eb0496a3692d34c6495014ac304e61c460d1cc70b12d959ec173575de8296c754a4f52524b779494924260a9b3d07b4ba9a2b53960c944f5253c85c9e52e2b51b4b5256089ec6d25a698c5692d8ea948ea7a3264b29b39011932d193251014aa0b771b25aa9464911495b34d08290e6d3d91b49682c1aa96490a92808f65251d4b84e92147522c96e864a5d5a244bf5886d21d2109a52d2d3c82253992e3cab8fd47318dd4b4e70b11b9a8594e487929351baa5c94c6b12522e90e589ed827d)))
(br 67
(br 163
(k 7 9 0x60ab5291bb1d242948dd8ecf416b39193618ecc42e6628096112160c06be193318ee8c6aa622b4c941464982355a63cce6423742e622a5192325a7318ed3c988c1376be516aa242c1614639ab110d5c1d365b2b)
(br 167
(k 8 12 0xc90bf8ea948d8c992a3b55090b5592193215686ade6722e4bf131aab263a4b085ab5824752d5c83cc851d64edc529554e63a324c1928d5192ad4041e5273920225cbe3543cac4fe4c4c9499315eedf1b2de404d65f993250974c4f22fd4a262c92feab1d25882a43812ea8ea0b550c92c63a909fc8e83cb2642931625b6436f1825cc2f6f772563763a2632b07d84c76de282d91ec90b54aa8fa98c74fe324aac74526428ee0cd6272d52621528552c7526c7)
(k 8 12 0x11b49498ad45c8ea364b12e4fe364b149ce41753dd546aca64a1aa3ca5321a4b24374c116260da48d4f6429493992ab4446c64e911282d92dcbf2823caaac99286cd54a4921b4a82aab767a274bf2c4b92c65a4b93f925554b0d0526c998c7494a622d3499089e8c1a4c85295688da5b69292dd22292ac3318e88099294a3b490b780a3a4752964c94496028ecc7164254148490acf29101b69495bd34274b78ec475e25a7d22331262a0ade576f1214a6c2141bbc9716958c12929eedc90921809415b64b77192129449bb6d2763ac7358b152492b2501212808a992a7b1d139444c92685ac76aadd13d8e8a15f96aa5499615552524aaab162a4c195b1c18e5cede3a56d9e175f)))
(br 91
(k 8 13 0x5d0ea89090b251223690b55827d0a58ecc4488ba388894c4f25f28246a62284911d5665b2966a9924f4ba092b24c19898cf23252a7b15a8092d4a525aa84a97d665093d4844859325ab85cab4a4a82495212bd493db26ce304c91494f6525d1123d91db386d508a0b251d989e44853164a56de431695364a959254ad4a4843696c7b3e89297d425de622451d0fb651741e4ad90a3b491733d090e05556485c9b490a65221558dac6c92e63b31b38a0c742e969bc94a4e5113e8d9aa9211b543254aeaf0b08e98cf23565252501354fa509391aa89a68852445f598aca0ac721682a441e6168ec844e9593ca7a90b6450592485b2b598a4c405826a8aa92b0b9892d25a3567a4ac46561052cc82da6128d30ab4b5652524859ab790c19e842d9289a49f495937808a532505a4a846aacc609b264cc642262c94b63b47)
(br 75
(br 133
(k 7 9 0xb7a319f398c0aaadd35caca4aaa485a392ddc4c4366aac992a3a14a46b04c0b26434f0a4c84b894faac95922e490d7d220c1326832511a9ec855a2435f111485aab526246d253caaac92c696ae63b6709ed54445216ed7e5613a3cb64afb044aebec9928d9425411aab52e4b396290b263b57)
(k 8 12 0x55caf1a62a58e90a0a5251d3c89c4aa0a1c4794748ecb5012c9214756641447566324fb213985564ac914990c04909631d3dddc48ace55d6750492a36152c78ee9c4e060d9e4255e3ac937880a531b03ed25925b6032116d9094158c76ee2bf4b4dc57d8f09101506bf2d1822458e555012c66218f413565b11141afaee59d77bfca42458e244244f658c15932519292898b24b9b38b92bec79e85ab543cb25631dd59ac6a8b9368b52e46acdd2d1aa5d1925c92b4b4b99e9e505d38c90da1b5631b079a0c749291b34e629b91d07d364b1a4ab525c1c86ee0ad909218eb24de7f))
(br 99
(br 63
(k 6 10 0x2831d0f3214a4949111228eaa5663269a52c9423a895484ca25b25acf4529372174b4e84757e5260b5312d92113115acc44254aad)
(br 47
(k 8 10 0x98dbc8635cdc59a62c188e9e4a4a3b832191b244a0c74a4a3b833583c9742ca628985d9ca79254c6de2d29e9653185820931abd8cd78f0476434f59a624848ed3d4908eacd3190dbc865251b474246425254f8eeacd6165392ce8ea43491825285a52d44d9ec73185ddc4a55a4452a29696cf44154aad1214454a952c92d4ad1d11d9e929474b5a4a24256aab763a9535852a9e2667a2b69321213291094a9115567b1d5984ae16990f74919296c766347)
(k 8 14 0xba44c2c92941a490b98c85292822c92585ce4224f231898b24e624a792629d112a935c7457d5735cac5dcb3164e616744964f64748d8dd2563ba7149909498eddc98aaa4a551485aa4dd4fa08f64955911251129bb9b41bb59469292c711485ab5f488afa5ab1a244c59284a563bab358892ab252921ed3331121bbc74909313da44bbd5c293a7bfb4614b252cace12a812442ca96ab5f8589d42459a622ca6435532275b339095214d61e5291651242c2db77b3a431d14942d0662c92124296620a90b76624c43cad512914993d2548eb74292c98ed9c90a7a5696496a3a569114ad5494848a347b909492553d8eacc193493d890a5699526166152d8ecc68e4f)))
(k 7 13 0x285312bc6095f1b57c589aa3252b15260925b1ddcbe08994b255e43202255925a97e1e47b2fc5896ac1378405824a5932115560c6eee1bac924b632026a90155593b7d59ac2d5a6097316483db24de17f250d95a9922d5631bbb9fc56992129609929156531129bbabf9352ec2828c11828d2c61210160a34b10af6092b5ab562347))))))
(br 87
(br 161
(k 7 11 0xa12e46b145424326da9cc85260ea331ae16bf23a16280a3c1b51248562bf499613546ac951d2428e90c5fa524775e9335d9c21d425c8a5306be486ee24eceb7082b0450b252223cc9698b9294245bac911ed38e88d18321476534706b51d82484ea252a12e5922c5290a160c86c228ebd28e3c89140652c1252c94497f37)
(br 53
(k 8 13 0x2e4195734f0dd648b960a242f43eb04b932864a3a92a249523ab9bb8a0ca4a7a7b2517264c7493afd9cb094b4864a17f55d196149716414bf050b04bd92e2e7e0c142d425cedc2a57241448e0d424ba791b11f213551d121a0a7a47521a4edc324d5929558ed8c326428e90ca2a523565a494aacf63614fb6b264212544b244eafe3b8317a1624ec75215fa4ece871554a4554c1509294957e37bb92911e5097f5517f0115faa95f80edc35531889112beaab064b63d58bf2449749cdc58aca162a1648b2a3c955e84796b116a880972b50dd44890d8480cf48947905202534a982c8542243351b4590fa5c98d22c10b198a52bd2b85c90b508b142d1d44b2488a3aa6848ae646d5238566c331121555826acf4263614164214944b263b672faa4d3d0f47)
(k 7 11 0x4c97c24e43670a13c92ab712a5c82c5830132512254b9a797f3711d24c5f9425cddd0e21c44a0a43a856e16ea122c446028f11e939b9292425cadc5ba2c872c221e9e9eb54bda388f0ae87043965121394053190a1d7e47a4c5bc2f163b)))
(br 92
(br 145
(k 6 11 0x5052d162326534911db7cc44c52a3646cd3d3158a5c2c54128531959499f8d92d69e52496d3eeea716209160a8b1118329b6a7347145b692a5157e354d9515622fe5337)
(br 142
(k 7 13 0x51c969fc52d0c969ac4e567a0a5412eaba4682b11695acf4a1a92988adaa8ad27f4fa08a2a5d35292a2d05622c511244abec5432a36d54d550a7a946ead74e42513419eb643c945488b0cc4a0a633f5a9515049ca5b674a93542498895516829158b24448b727ea73685bc2c9fa9db24b496cc455e12a53f8539b33f12b31294f22825a6da9ca1c45add52bf)
(k 8 13 0x57d411612de830113d5668e51d455bcb4226629b8aba6e8d2ae60a8a2254b415f8aad05539eca4b6942af8a72dcb0d1eaa4fca52d4afa7eb7a08952fcc13766e112a796a7540417f9ead5825157f852c2aaa0251ca5b056aa2cfe5a13daa94a6c93f5fa345452dc992d9fb5460a7f5394895d64a0a1c58682a9cf46caa655e82bf1b236480d050e5fa944dc87ac88b5fa5454d4160ad6631125a8095a2cb4b1aadd4b67a52d319f8c91fe6e4b4655d49929f5f131448bd0f2652aa98c2e9f7710ba794f4f49891e94a2494ac665b3a1c425013252f371829e845a79636dc9932a9cd60fe972dc329655067a52ca2d0562a75982f65b6725a4b4b1bba9c59e1653adc5bcde871b)))
(br 82
(br 149
(k 8 13 0x12d26246d041654e5b97aa105aa3daa29e8212280b54a0b0616376128724650826a355a5054e2da7d28246d0d3163898a3ca75a84dd2d6aa84a75bc849b96a2d451e9263a9ca0ab6f21a6b530429e5aa0b1e8631cc198941282c10d939ad4a0af4a19418496e213415e94142d82ad3c8dd183234b463860c8cddb696f6f10b5691f5f43cf42b92e3786f53d371313d90f6f2125562298d1cbe28e731ed4e242d55b85092298a7b0908f88a6292b657a9518239aaa9890b073849f460a9f310e6b7141318e6a7d38aaa9eae5bc50909569fe6ebf)
(br 161
(k 7 14 0x6cc949eca490a174709942642829254a521448b6c8490c969e1132918321242609b3259ea449e83f9094394ebf26e4f6822929ea354184b1c42cd550692b727ac1908b711a5a682a4b0448682a4b664a414bf5fc54e128994ab428e2532d53cf4ad60c0429eb529ea494156a62c72de4215a90b1c6aadd2a0b35a96ed52be546aa2b4b3212954c682c79e8506aead2a57f1d)
(br 89
(k 6 12 0x31c538a0ab58f6d2dc2825aa263a4252250509568ad405aa264a16993c51cf62a6822a63a4852523b1148a024250156a545a94f4f49ead4bd48890d055b0505739926212ad1531d404febf)
(k 8 15 0x246a1098c466e20a90964a192931494ea445218ea028910e4dda6405825e90521c5ea3dba17b4718f1d4054f3d10e474fa13d63c75011825e9f54e404a3af5434f16e4f5829494f1f45ba9ea1928c78e8c191ab448525509414b488cde024c63abf262a5a0a2463556a5ea3c8e96e5ea5480a3a2651da391daba9e7a23a2457a9517aa127a8097a0fb1d63a9e9e4a509304306424263b4f1b230653254055a0a190a52ad1531d0e63fc057fa312a2462a64b4142e9e48d29504a7c2d7e4c45092b55087486624864a892629286cc96ab4f488b72626aa24908d54a8a75ad3c8488754afe3a0f224243a9e9ec11216aafe025253729ea48fac726e20541a4b043069282c8c5b490d5e6e18321a4ca42fe92424bfa7c741e4bd2ddb2808234f3214148591a8760c955b8b))))
(br 142
(br 67
(k 8 13 0x7928e8f152950b4a7ea3a3d123655ad51392d512375551d46e955a0a445497d2a4f54311291ac5090b28497d5ac712a20341282956aadca88dd5892db382467f4b85f49ab44ac916ea2496254328952d4b39954f6112a16b4753d3c6e84bd9c761e4dd24b230d94e6cebacff16ad2c29287958925ba8b5908b18b52467e9535a26d228690a24c2c926248ebe55531a792954531425012c41e4a1a628b589524b292a78fa4feaa988a935da42c4d6a1a36ee374891ac589927d1e453d25bacfc4ea7f31d385490ab18a9555162a65add2165396335cfc4a93a5a54158cc6cebf)
(k 8 14 0x3246ea8659ab463955102a725d2164a5450cb712ab356cf453853b74b328659a255a4eafca795a424992a67a5b8a90adb6a724e662b163889112a70a7da52e5b646ad18e26a7948d4eb114e17d4763880a42859ad5f4b89d07939b1c8216290dfe569564858db42249d648b34c5235899490951485ba98cac55566425ba556624f444b54dd1666edbcaf5703995148516952244c6469d64923568dd48d62a7096cc59254add7e7d1529895a2d5a62b5aa11253b759235498931a0aa6c91aa88c852a25c2ef4f51e620f3254c682c70d34a8d544ad453ca1d4d2a31c97448b0cc52554d4ec95885a54f8d8d912aa9a88a984b74a3951a7c8c255622cc59d0d5a5a56b412466e8a3c8d695a96ed52be4c56aa3b4e7a91))
(br 132
(br 67
(k 7 9 0x17b6114b98cfc25a8f4f12d85d7c51e625de523b149af921a784ad3d8e5843758e5ecf490a5a64d3e8e6b0c9828a4d056e2dd0523ec223e8a0f2b75a463d3c6396f5f8d9312bf411828d94d0c9f898d043ccb4555bb5f14111b2db7d3d8e27ea75b92d4c53f2aa9fb768f2b)
(br 72
(k 7 11 0xa7ac29529e2366f4b2c431e9e50460a02b19bcf4a79559e85bea6a0963050c1aacf663112c2448f2ac8c1143612242ccc1aaab60a54d419eca415ca727ab716156c15821bb4727a57e869a92a82ab58e1426ed3c4ad8593211114a8b2b04c92de421bac71babd11a57e82c19e8a0cf53f4c5632b)
(k 8 14 0xeb311822fd924d54556829ca1a797e6eb2463ab60a324ad5bc84a59124dd6518263d569e53d019e94f18343162b356c6c5f8894f4f61359eb051a2aaad4f6a72913718f2d9eaaa595559885fd567e554a75948d11a88a54a2c85bb2b0bd4a8bd14e56b067a183554e41833d3acc414160a9e7a5f89f9413aaf52b2b888bd22425d37648974dd7a952025049956cf636224aa96164a8460a6ead2aa80d64256a140480aaaada08b0aaaad46afc2fd53505825e859d055b3d9488092b4f49ac0652c10978084a943811e66229d816eb24605494f682374c11827d17e5ba849aa0a4f652b346ab64273)))
(k 8 13 0x48cc724688a9d0b1635314e85adc53cf264a5381252a5871284c98d95952e7e2856e4eb6416325b0925a7a57391374e52b6084b64c84439624a894d2ebaa8858c96721235ac4482a473948488b6512284b342c54d1163dfc599424b1623657a64882ce501d38bc8091163992495b289a7880ad490ab2b19e93d48657a11212835992aca5960a2c5514a4d916225aa6c92462c642486e2484b1296c180a270a09358ce523095a99631116f326ca225632115190a230bb08b12dec11930b0dd52d62ae858a16c982c84324b4aa2b18293b2313a2758e42d8311a78c742c88ac52195e2c16b210b590d949e9ecb1598a9a234f242a990b2c62265123486ca858dd54d0558cf458cad4e2c5611215aa473d4ac5ab4d1e99)))))))
(br 77
(br 67
(br 105
(k 7 13 0x1a7252989618edbc4a69252e620529bb21a4aaa93afe2c9890190d6c33602604648ff1b272d5908649f5551622c5024e53b318ed3c24aa9131494f2b1262b56484e9e4b5131589315aa4d5b9cd9c16b558da52305022353aa72421aa354db1111f21609453546ac4498c756223c35657114756b47)
(br 95
(k 8 14 0x2e6830b56c49d7c8e8529bb1d3e89ec76624c492dee5e1fcb5a7a9c9e8634a4d61bb1d25a8ea94fa223850b1e16bf2f126928dd8ed3eaa2954f1734929a8ecf45c8c6949ac529f44b622ad92b58e5e49452c769f31d3b1c4a5314b6223664a105284dda4a632120b25648304dda4a631114531cdda4a632108d2c60b259c84268a6ad24baac33d494889624252d3f8591f6164247fe18794b666556c6972aa4bd1149484a56d2a50a99290958e922c7493e9a15b6aadd0b94593a50555b18aad853996cc63b671b296a6294a4a292988d53ca5321649494b5314a40f2c9a4a63210a93ac967225e948c14a45c9032d4c49711142a7c94949511e5026ac860226a94a5c51692a514949702949ac27445b769253d45929f4358a9365018594a2caa7b25bb550b93c8b95289d132c716b61aa95194cc63b77)
(k 8 13 0x1052d46496a890a0aa4ad90a52192969556ed1c7f958dd2b64b9b0fe8592948531a3d2c25a7d2858221699929a3d2e62b702668f4b32898c744468f4b5ca9c1b59a0c244b044951acd94a3644498c755b42d334e9bca486d1837723b678592948450450cb4d9252c188d7eb648464c752f13d8ed7e662b699ce4a4854c9666c914990a5292ab492aaa989315a83daa4816ea5b1d1b2308b6318aa96c5c92cfe99a972f11d64a0a23ac9414fe4151d9987f2438318290cce974f0d5548c95c856c953d2835512d6087d555bb2b858b3c8484ca6b64753d2db2599d7d8e97)))
(br 61
(br 105
(k 7 12 0x7f56c142c95865288d1c28a4ab24ca2423fe3daa594730798d92964e9c94aab2f9b8a29cc2cf023c8b152b54485aa4dd831111a485ab2913d525556a9013269f1da399c5891dab8a1908fe486b652582972ee242a96498255c4e55b3e881989356277)
(br 75
(k 7 13 0x5164a4a643494746cae4c1296476ce9b9331ba82905bb95b9ba458220a1e6437715553c8e87990c971e46d1d0f294c86ef6723656e433764abc57a923646d07d6aa56161624ac443692b21ad86ac2d214742631d64a0b5720a306cf2f99adc24a486922563ac95390511d97a0a948f32526e4746e950dd3892525a219752ad523aa55492d294358f24ab25723246489699333928435c9e4929725d2556ec7)
(br 155
(k 8 11 0x4ac257216e925242929e52964aa44bd925dc4c94add88898b2636b908d3768e264446aa94a35224a4b11ba990c150c046e0938da4b55162528cd306ab051aa60a84ceb30c9488326eb2106e8f2d52c58311a3864dd42359a4c5926aca46ac44236022c5051430160890c951b64ddc6e2223264aadd5492a43293babc44572608da3055e15f3118eb78449227949c6c3ca92355293ea63216487948458a42c907990b554212124583470631e64292b260ab7)
(k 8 13 0x30480a5aa10916693927b4760c142a4c7b06ce4c68e275471dc59b1d22dd129b3942a4aaa06a9d2eeb3b465bb1c274bdb1ecf799889290998d5c4c6723054d5249c95e99cc56f6727280a5347b0890d2463a533116e2bc98adcf294c977614e9087f29e36c7a7b246a9113658ebd8a180860c144866653b767225ebfddc92d5c3ca829489523694a257b98d9c14f39252306924a499ded3998adece2ab254c6af6108dc84d9538c7a9d8f4f64961139b0cc42e4756e8c782cf68e1f20a608c10da99a82a113a66c1419482a4a6619496a969d0d89d82b256e6f))))
(br 73
(br 83
(k 7 11 0x23a1532d92b1d2925ab1892b246c96b391321f5125289c932c998c758e4045d11d44adc6494a978bce624279364b1408475333129652bf14a4a4a52c84f0ad8d96c773e92f5dc6496b1b20464ca662d3)
(k 8 14 0x414c913164b4c142b32bd9a2aa2a53148a42af64cdc25b255496a5043ca0a8f222272a99091a2a60ab311147ad45a9055996ebe2745b2d42663aa50b59c8b51114ca963a4f0955991d529fd7e254dd53c99294b52a44ea0a54844a63115aa4454b266ec719a6a8b363892c8466cb50528450a0ab3af839a244eacc929292266213b319c8b313139a26020e67d2cca089db3cc63a4f13164844662d94e8276631d5a97d7e202245013ca5207990a92c9404fa1e542892023652546eaa404ad19e52b30794a592486b7319badc8e80fcd6a96e864aa433484a42c998ade6e3788ea42dd23a6488db352123b5720288a43375acc5a677))
(br 91
(br 80
(k 7 14 0x90a5f492af4b2422d5216a8ad6c993371319494a368bf59836a423ca245f9665d2f94b0f3373b8791665d2d864c846a9e4876f202226529885aafcb1958a514b3708946a832926ec6ab2d590d6c95a82828732255564896ae4399bcb61e4af1b52e48464cc57f0b93249998921a4d9d57a59551e44f09d959b57f0b2520b258b56224a494b244b6bea58a59bb56434712d4164a52496c94a4ca64333)
(br 89
(k 6 10 0x52490d6c2e52a35480a3acd46cb42c4892763a4c4b0a5a9baae9cc86b64e4276af1d99afc4ce4a4a5126695a51492a756305)
(br 152
(k 8 16 0x2e4ada8e999bcc5a5e5048d932a742c92cceceaba8e27485aaea3e449693342d2992a2776605292437b4e6c34b23690a52ada8f372222cf1b25a9d37921274556ceb794f1ba58a52435b223479bad45aa8e99888d2d3a506522c55b9bc14a4864c76ce44521ad86090531b1c9d2e490a3b5799a5c3696a59d7223ab9079295730bb7889295112963696a9d0a52263ab912b979518eca54e2d22c6ae5ac4521ad91d11db6a748eae4275518ed5e66bf)
(br 62
(k 7 11 0x4a51b4849cc9490a524749bc86921823c93a6f4de02892429a9299286f1cd1229430912c196a3439a5642e722aad59e839cf490d3539474da2424c93758cad1d529290e721474484c6476ef2525a8ecf512bf14a3249bac513050733c92a4ac652757e256c996a0a2549d0756ac84abc2eb62ce82c9431ecf214766697)
(k 8 12 0x1745fa248ed1ca71256092531c4769292b5512524abc2c31e435b4b81360292b048ea4a8921697e19e42835b4bca4909454dd57959498e8b12b60a0e70b24242ce75b4b84cc056aa5089476921833329e4a51d1d28e5c95b37242354978ed244e63625d4d3058e235ab2511da49214b460ccca792f0cf241426f4990d1c5257e96c754a49444cf4a392553ddc2e6235b94d9c495822f639afc60c14b5528732d4526eeb38c9abc2c364c188d6c929018eccd2e11b2b2564cd7ea50ba4acf29714aad0b9888b984a54295b260c946b55)))))
(br 55
(k 6 10 0x14a88a3a9d14a2959a458c923aa594860ca5111bb4914a85cc53a16264a245888964cc4808b595a942d4ca6b9b93319a3356230666675981f59258a5da72f)
(k 8 14 0xb525e9eae4b396c0ad9ede6be2e4b51322e4b588cf68e2e4adb3d2c496be296ae35492a22dbb375f15b2fb3a5c31cd651e6259c66ecf4b2d91d1ac64d54d39834f192525313044f6714a262a560cbd2ea728eaf28a5a85b2d69e23b5f5bc4f525556bf7f638a749492d545c96a29284d8cd63e86714e8926649561b1a5ed22d299d7d4a49458d86631db3afc20a8d928da23c7d6e86b1526720a9c8dd5aa3c2d51e5baf94757c4c68ebbdfc64931a39494c6ef67a58908a598aaf771925295a15a52c9531bb977d183cb24a0a635515aa4e6ece55e572f2429286b95879414b50f2b94694b5f4b890b542d498d8d5f8e81a8a6d523ab914a475aa475736d06d808531763a65bba5c4ba623c9321b497468810eb252655212e8d5a8af95f97cac4cc754ac75f88b0a96a8c9414bf4f12164a967751d5e4b))))))
(br 69
(br 91
(br 130
(k 6 11 0x62ce4449ec51d396295a8d155c19392fd4f2f15b4128e649291e452512b0d1c5794aad908c92b6ae5444496698c24cd28e59b043d9124ab25233712164a7a1932956d148889ca464a9d)
(br 95
(k 7 13 0x44d253114e54c042a6b653cac4ec2c468d24291112f42ca53a27490ab497a82a739c24276622a50925a7d598cd1556c9f4988aacc4ee32a826d10e274c93ea5c4050994a25262826c9633f2824c65a895388912ed5276171d0a0a625052d44a9e3a5053747539131add5455541ad860d554f5725a44d16225154112da2c4455662155b2d9d2e44c7616b9)
(k 8 13 0x36a54ad0ca56c6c4b495cfcda3dae48d98a569bc47656495492573f46cadc851260d7c4a95e4a44e9724bd4194e445ca528924253a16aba8e242a751e73619886ac86934b0959094d12a58cc526a3895b14ad15f2511256c6cf22a4ad24c56c96aa4bd4148653370c5958aacac90d6cf660880ae499129446aa48501629dc4967e354a2a42cd59866da52160d8418321a38b9306033d12aa2862a96432b96a345c90b4a96950490d2457c955a42e5625321242af2e512324256c2125129eda545252ada56598d54ac865a1cca287996a52b915aa528a90abc4a9114a456a96435b0c584a4e6e97)))
(br 87
(br 72
(k 6 9 0x52c20a935391148531a3c8c358792344949850a24773dcdc4e6225c91a50b5421c4fd0ea727b479182851a9e9123b9ee6ec11255392648d0e51d0b142870b949646a7b087b21cee1ed12c9)
(br 162
(k 8 13 0x284b115a42c8e2fcad43b242c58a5fc242858a405234951d20aad648b942d7ea917e94949246439ed92cd1622ce9bc057e2fcb1092cfd434124b29648b1374a114294972d52fc17eaac9537a0a5258672c9548b1162a1a6ec90879490b21e3abf8492429c8710eb8ab51d15a64887a193992d7eee37462992970c94b9ec5694287b38b0d6cc9126ad9b93d24737a3c844e475629052859a4e458885ae4c643a9c29e029bd057e0f62fd0f6751c2536753d0c8e885a9e43494dd926d)
(k 8 13 0x2c25faa43065a24e6e10f674dd7f010bf3050e42526ad0a94b4dd62849b47771124b93943d9d7f1d2deac89342d8324b4b416ee49531282989745855339b3882c8e8e48e6ec917e18a970f6a110e92afe0250421ec244c6c51e629bc8d92162c90c991b344c541bb8a713935a1ecebf8e8a721c476ee9b9ec3250e66a0a6527e29c7b1054e4ca87b39013266e0cd98a73234a464c768f61192892b69f88ec2c6aa5287bb8a71314063a92a1ece9baff1a6d2461eca721d1d14e1babf4954343ab4bf8872b67220b814a6c217e87a18bf10ead3264b5fbb9290c5326526aa36972520a7614f52e7b0bf3055a5084a57e93cda1ece2849712e9304b9ee5231b2449ab66e14282c2c9e846942b356e46166ad9d66e7b192334c98591c4f6525253d56e46a72464f59a58448d4ead64a1e8f21)))
(br 95
(br 92
(k 6 10 0x3f92f372628888eddd2e27fa725cc70b256446b6979350a1b1d167e475114a5430a742e5e9fcc6ee5149cac658616273499f86a94f39595ba26475256631d32256c6ad25319cc46ce87)
(k 8 13 0x55c4e9fc2b51a44431a5c23511a2a9d024453b0b15a888a0b24aea8a224a1909556c88d3eab6521cd012c425c8994ab4ee4051107d6495b2953a4c4a6de11b299f82833194b2494ab6ee101b2a228127498a0225cc156a7329b3a1c2c4a9408c5948954e855d2e2875753a4ce6274324ad2752e324b13ba4c4fd4e2b4ca2b5aa4ec2cfa3242034595b1698cfca2aaa37531c584b23531a1ddc928a924d0bb49652b5551624994f259f85d6d225d65b0a0458b55ba276636743c742166f247373384253780a4c809bcee4c523183674396619d0b182870ee1fcd943a7552234b486d3b91a87112324d9224e64c464c8c8994a4d4ecd))
(br 89
(k 8 13 0xd34dc668d34dd4b830894f68e253474686c912445299e95c3aa7a62cdd4b2312946d378488d4154a24291a6edd16319e6f0548848cdc91a9c4dd2348a850566a4c378d325a50a0a894f49e5853da5831101506435b2b6a0a8452e7addab9472aa234a656d6f9e912911a650c066e1a75b0cd37a4c829a67f0a4c8d62172a55256132852b5454d14445aa5cb75059e9310a1918cd82d251347252aa96f1fd053767a14b4732848693471430144cdcce105589fca58d3add5ca48a619b49328dd4145c92966c8c58b4e7a334911630519a48a8513470a12346ad5494962328d5448a99ed1d9a374a15c8dd34ccd14c6299b3d225233723905172dd12966a345853d3151a1bb3d52d2c1728d8e850a948da3c8d4e7b)
(br 83
(br 73
(k 6 9 0x46c52a5c1bb1d2968a25ca594b4c5286d29523232463b8ad4a4d30ee56a5e124a4d325d238eb242363627b29698a2c953d149b0cfe46cd)
(k 8 14 0x2c3293258b2b0649b2b94954966cfc2e692234b13585cb245c8b94458a8d11e44572b195d1c17260cbd2e2e53d20a3c98297236335728d2bc2c58696256a9918628691ce03612527712f4bcae1225c9099b238e91b52c95a932315795912795c88f1238e9f448d1ecd2964e5baa0862c7646b95885098b232b62c33f8088eb64c59e8cd25a9ca46c5246a195ae42e67a1733dad897121669b323959f51a285652e495b0480894d1e7b4b17227b1d28a286432b6292b60c8d4a7b15a6085a48db095ac98d8a13749ca3a2b636c95c849692c5b2430692c5ab4326c24a55a334c1326c7672eb47a5898e2c9ed6c5c898c85922c5832b19a316c917260ab6920da48b36573f05d6dec9162c1958c92e495a7acdadd1e460dac906d4e92f142a594b05a687))
(k 7 10 0x2253d475370894f66e6727a44a6e55c3249133cdc5e475432744ed5c404f3373bac4438c59e89b95d124854311d4859a84d5c66cdceea90a59b957424eead0b121eb60fa94ab5262b4b18e824e42ad4ac21cad90b054a97))))))
(br 89
(br 91
(k 8 13 0x99244242ad8489ec049996a34808c146afc2fe1242922a10b9476662e6b69726e668bf8e8a12fc9712e5566e5731e12930cd49888d6d4729c938285fa435b51ca72129350882a44909735b4b8ec5ca3a12ab9ad92d18e504d30920acd20a9ba45262442e6235b12d4690550d1c8eccce62448d0caa15396c539264b8a5a9c9350c6c2e6c22a4c13793da59019b8aacdc529943566e895084467b4b0cd2c3779493d52cdc6098a9e8a527a9188a4b554e60a7b)
(br 61
(br 158
(k 7 11 0xc15bcaacdc8ea9c3355e245834721215ed5a3947306032d088a966e1755469e53d4f238e846b045052f88a451daa8af3052d0a590cdc2be434ba3b7460aca58884a4462aa457922c1aac14244fe4a497d542bc066e4dd55476ae2c452b54489293555245060962c993e437d10190d2427adaa7c768ed3)
(br 68
(k 7 10 0x60c05250c180cdc524a731e3a30492aa4eb232728089511448d62314a590d268ed31234de923a852cdd1b34cd51aac180866a9522a10bd44662142bd229291632334c94a22c5a494527498a934729e7305)
(k 8 14 0x14953452c844c8b94ac4450a6e7509d414eb551a71d14717da6302aaa462aa9128eafa5b7448e8ea115baba8ed39892123c609a7012429191e34c66a42a118a50c165347105596f65d463b3505bb8b917794c2523c191130a44545c1c8e8f559b8cd374b940490ce46ec76920b14c6b6d3058c8d4b6e8c1829a6424b923d1c34e021a63752a82dec82ddc1be0eaa17b091baaf2e68f37082a46cd46a9ca62bc9d222bd172b10b9919a749253372465e92923e6e751a6338669d60b550dd5c9211830557ce42e5ba69c74cb6123a444a92549094a8d11a9120b556384a949588a590b746a962a10a590a368e284dd2ceab98e6a8c748d545c857a9dba31e0b39a58284b15d6424262211a31d626ac454b472ee4992d0a588cbf06183412a311237094885658f11a3d566e1fcaacdc0feb18e93790d1da74f)))
(br 73
(br 83
(k 6 10 0x1554746385ac059a335236125a82a241631b2d5054894f4f4fa1f40ecae916383a9f57a971254f63a335499f95516b296426682dedc6763c769f23)
(k 8 12 0x3744fd6a6e96c8086cd545ad063abf22227ab50a55a93abf8ed7c52889668cd1125096a2d496a5ab8a1222b5a08b6a0a111829c4ca44b14cd48cdca78ca488915e8652be91212bd3360a508910b148b140b1c44ca916299b0510166a866e67132096d9376ae0812b683012a55e2d5232533713191a6eb12524a66f0524a4de2225f119493d2c636bd48858c748ea52ad17e4c9624deae415372c522c52724e652375378daf61297054d054a53e122a45f896a64d3091326e96a24aa7d7ca7c8e3653c5acf4a7c8cbf25a94554dd48db21ba4ba66127d8e8d90fb099c84f63b510ba35c6d090898890519d4a9484460b6122292d3c94cf6ab3709ba9edd338279549d1d8278cf4f8dc8d22c7))
(k 7 14 0x20a892a45ea845eca488a745b46c97202112a556cdc8e90921282a955ac712e474d78317e1631d669292755731c4b52ccc63a8e0b198858cc51db08b19ed1d9a56c2360a4f59a47929253492533d2ca58d6c77470ca2a6822253da388dc84d956cdd4b23))))
(br 73
(br 87
(br 155
(k 8 11 0x1aa94b258a6b2023758a5e88f2986494e3618add324d75f27a4691b27b115a9251a7115f8a1c846296b11ad888af4829f4928b5226b244642445635567a2135582b15225705acc4a7ab6c5809450d52d603114248085f9e46562912b118a24ac5808bf2244495329649292a55b21bb82034f2ab3d6297e6b0ad192bf29890a0a355559eb1480afcd7d324217f5525b0188d6ebe97058c4418d63613292944a7a4a92509794c855ab7)
(br 91
(k 5 7 0x44cb50520b3f24282ab44a58aad92141415c5e414768db152f5f)
(br 179
(k 8 14 0x829946eaf4ada86d302731a3606d4098c36881a2a526b5fa9c4951b5e8a76991d4848ed8c531ba27b1db19ac589924852547531515024e51d1bb116a9013551d9492d7e871aa2fe52928bf0875fc4421d7f21ad8448cb291554b58ad52991d0b30128a94a24ad112244893285e9949d354f2414c93e94c80858c04b207980a058a475051e54e5698c4491d40969176425f1d8b52f48eb14928658e8fa9d2825e92d62ca42c6821018ea64ca3e8909949162b54d64a440994829ba7d0c994a9cf615a6317c2feec448f24396a484a79694c4494f2249eb75554b458901496435f628bd19253539ae3697)
(k 8 12 0xbf17fbb17e3dd6c589311932582882c951b69901213294957e1ed4991cfc4b57e69a46446a634c64c8e374f16a60ca09b492d1592224591b42663ab580898ca4a4d16121ab4f246652620da7935afc409313763689588bf1234b58a3eb551b07d1395057e6bc5880db5392b6d312535a458b5f908952c496a472154c648c9908cd6989096a33521649ae471b11d2b890ab51d5f8ad9ee476f246a097e3243256345192b5ba9454a48eb4c94c8d9b3f53921242892d21ae46a7254286c990ab42031db19314952116180a1290da5111d836a622cc04aaac66b859214fd550ada18d6484b2d5149496f2aa8c9426874520235a632925afd0f77))))
(br 91
(k 8 11 0x29c97a42a118ab5b0c6c82882a254297222a88b11e6424152150cdc49480a54c5b08c5af8a8c857e2631b4866ecd24250a0a2995aaf862a8450d346496118a8950cc66e15a7344480a7e5045750b0198ca57e2b434afc569625057e0b19ba831b2d721dd8ec18a579493a534bc2446ec25a85aab67e1129696b3faf8968ec4e8c5928c5d9e933f09d94cc57e2fc5fd0498cb421cb156843d54b6a83494c57f8b0fa1647d5687d6294d2f1d)
(br 83
(br 145
(k 6 11 0x131242535512fd8e92e2c48a7b5b0a1a0922528949b2a5336ee2944a592cda4cfc1ad221621225295ac5122c990848b64486fe46b259b778d89888d3eb241627d1dc741f6a28da458f4f)
(br 75
(k 8 12 0x2b4c73242fd924bc7717e2fcda3ba858a2fd395e921569cc4c57a3aa022fc949dd9225321569f43589e92d90b14891b2ad3986498a791926b3ec7458961909216e9298288dc8492a36b1648c95a9510d71b6389c9e43cb7494c1482b1c3b91ba7b26120f23b242588f2dd132c711b63ad498a4a18a5ad3d259793190b263a9123a928d9a2892a44489631d639012437b17ead9ce52514555222c63ac78590125b1d3d86ea5ac52f4a0ac636a5)
(br 105
(k 7 12 0xc91cc4b6429292964a3acd1299892150a44325319089192909252abcc63b432624f6422629188d6c96955234775fe9e0695a898da53d58a1ecf1b24a51529908514b59fd0521809213a86294d36890ac513011d4ad07736b26120fb31374506626ed5e3a2145756d05504628c53267e6d084cc4ca3ba7a445215ab74648b5326822b60a89489091625a8992b8b539a442d52258c742149184ab54a3b)
(k 8 13 0x8db2464c0464c747b1498eb749895b3d901234a12368ea544fd7564cbc64c16122d48ea03694386d236dd48d8416b1d648a123ab50a148a1621e3ac9a08b523ac996a0a892b42264a908ea12996c86024c4ad4051114110b01989012b51329848399e48528a870953c90b0928216b415544e58e79b186cd5442b76a296cc4334b5a286d94cfc8489fcc484d0e8240464cc65a898e8509cc4263ac72026390b2916a63c2d4abf))))
(br 99
(k 8 12 0x9190e9504950e972624a897afb244ba634115f53c77238e888c2492a730526288a732348ac4649230b191cc42556264a1e3a26f312629cc8c8dc446491b908c588a2522b518a495214a9124b52308f6e8dd25682871ba9192344a463a122dd0ee9723c3266e950dd439228984aa46c8955492144509125445638281ed62974166e484829631191b15221dcbf23c6e95f4497f0b12e5fa9e9186ed3e5a3748953c4c56284aff163b08f4b4b5af9095fd0e3aa5)
(br 95
(br 155
(k 6 12 0x62a829750ca45052f94963011ba4b84e9411a49d509556c897a646ca84ba44a5e52ad12964890a8602cd050c841cd2e94c255a25a4b56b1125ab292d9290914351abc8602a5)
(br 171
(k 7 10 0x5086293329849211324b52c04449ba2c8968496a424808b2992244b52c74242ad4051d0d54a55b9092d4a2c3212c24ec7452a7a98ca6129720292a424859a1e49d2b4cd162a58e89d23a568ec19280c845894b1da290112ead23aa59492e1277)
(br 179
(k 7 12 0x2254301121a293a274ad94c242155a2747f50602a50dd3c8855692d1e53f5a94a4453a2d5292229db684fdaaa2ac458a946aa8ab5a0c744855a44496c86021032114a9ea6329849634b49f8796eac42cab494a229d05956c247d0b258a942c480ad49d4a50e1654b6d0d551562555315a894ab61252d063a97)
(k 8 12 0x1e49d2b41b5313753a284791fc97092022a8f2969298484c5631d27e96c056a4053aa52522926aa52a1908ea1b48964884932a58eb342b6a4aab4523a9d4a612474532423aa035b1214255a212998e86d1656d506023b1322c896286da5ec2d4a970994263a50602424774446c9934524ad5aa93149545131c58ee7e4044ec9464a3b31948d521256ca45956d077a1c7525af96d496ab0b2aa206da5e951424b79753367f8bb4864cc4a1202509ccee3bcd91d1555a9014fd558499a4250152d1428741588b55699a444aac054ad50cd809015295b2925898da4d1a864b2632323a5291d50e825ec96c687))))
(k 8 14 0x4f56f41414311b1a0337272449422a4ad8e89e912b12a458a428eab6120cb3d2851d2b54a9716a12198a4509588913159a5bd779b91d2ef09152cd27a90a3ab5ab9dc4895f668ad9b89bb342f2b90520aaf8ae2f2428289bcc562262b18499a77258a7a44cd2022b4ef37112b08375631d2b4ef57125aba5c192b1988b13369e4b8405124bc954f5beae32464a035914ab119280b366fbb1624854a25279236b184d9c778b1215a97a4254d2369094158cc4ee2b440b248d91ecd2362fa44a516a2d51e87b38375631d15258c2492a421633d8ea9490a12474b1989deae262cd294234774a8a92959a588a594c246e844ac66252c866f4310e5554a225612033d548a0cf55a91852cf4b10894f5229caf4b588880a720d54de9ea164aa4ad19a6a84b90f6728357a28792966eb11318089bcc52252ad6435b))))))
(k 8 13 0x1632b192588cd958cda4cfc2c6364ed3c25d4a62d5f3704a458c46de324b1bfcad4f471215554aab810252ac4ddab476959fc52a63234b9bc23b2d23aa7a7e774451b1595b0a19491f2b23b3f11b2f53cb601df6e2b53d0c4b855477a1edd4e7303fafe864b15524288c06b6224fe0a1203316091d5fca450555a1841662c194edd4e5bbb87f15e5285631a9c3f92c5beb608d84ca4426d246c6c2c62246d9bb75396ece162244b54a458d14b6a7a3a1c5091e324529931d048ac4a54a91e7f298b1064c852954963092529189553d22a5ad9250c921ddcbbcdca78eeb3a6e59c808ef37b788923e8e532ea51ec24f522a2898a7abd888a3cf4b191894a5b6727347202a3cdc9b82f0ea8fa3b34b59619498ac990d6d5e7b))))))
(br 142
(br 85
(br 95
(br 145
(k 7 12 0x4e9950695b2490a62b129432ada2a68249432d4453d2535aab416c93f4967211739434506d22c51b4f90890a834f98879274649535113d98d8c2229d6c84acfb51649635f1525a5921f53158d3d8e87151649250f3515894a3657248515364850c94c5b2792750e5d5214ac90cf488a835513d909f436525a88a8d3e424867b31b78a52e4731b37719221a792748b6ca1e7ea7)
(br 149
(k 7 11 0x7d26c61e868716398adcb194e43cfca085c963415550f4f13153d8e53aaeb98a54c45396f3f0a952890a1d4f4fa096553d5729ea54c6ab6b16542e86484fa294aaa6c7d1439084851a9eaa58e8755dba4a5212a2c70b939937572de2a2de7f5f)
(br 161
(k 8 12 0x2dc8753d3f12d554b89734143a7ea7edc4c50e262b9968b9a0d9c9fae6102b9173151925ca9e5a32443b66aa4a45ca422e6632d317415bddc6ca124298e5f4c7b685cb6485538a8ca44c58e53d3c37531c38af28cb9bbdbe822ef4faadac8a8af4b53f456ce2a4b34558e14a324e6c70e6b721222aad2943cac4962c67a8749896ae490a3414a8d90845a35b3871b36722a2a446c550e52b1e164252162c4f5b245458a168d4f6438722a908b317315a0adc90921b6a2a1d525a0b1c94d5edf5f1625286545452d04a0cc56e2632d2c4a52e54e29ca0e2eaf53)
(k 7 12 0xc5d8d5313a2a50650545316bbda43995ede4984197c1f662596aa9ed4c98a836385adc5c9924e58332a2a60c54ae48da0888c248889342e72969e43265a852da21a95214c1c9682a9b48d1ae6b1b36c5d7ca79659e9118694198dac506730b6c8a0a230b15fc1a836ba2a1c2dd1617331444373e94a54ce64e5630f24293b6b111a2c2d0ea7))))
(br 100
(br 144
(k 7 11 0x10d2837b46c95a5c9c94953e8e57c3569253c30a0e8e7d958732bc48aae29e912be8e2250e612a24ba1b7414e9c8c729d076b51ed22ef4353c4da874796cc41f53112e4397c25cfa5a50f930dd2b4fa98d469e2727d436be4342d495b4cc68f23)
(br 88
(k 7 11 0x8b494a7a561454d6a7698fa5c4ad35a883eaa692125a891fa2a44a9a082be8f1f26aa489554d0e72dd044abe8e2449a8914aae52e2b448ae4a1ace4ac57af9494ae8e4712a5c925449ad0e244526d25c97529339a3a1d4f3f27224aa8d3c9cd1ca9961a3d9c5aa7292d66d2136d9a0cc42750e578952a2b935843c945787943a2e3e18e29e4b512a24493510e9d56ce4fa17295d466323)
(br 74
(k 8 12 0x2e56ab4cfc9692f0917d4950339246b4935ab9393752363d444d94f496d21e44b4beb55cd0495aa225b3125b2b3e9314d95114f4c6ae7d26c6a46d1f16b216978d8a725d6b9fd3c3c96a48a26d205965b313e898e4d2548d3c5ba4a890b59884b93f4f8d89aa5caea5b318fa6ea6272792624493f5053143ad426b4127f5f9caa2915cd64a1854da47d16ab99f9252ea4d84392eb55ccb68223f6915348b7424682bf9733f9c92d4e485a8e546a691147b4a1c329414b512b90b5a9a3e2c71fa3a6e6367)
(k 7 12 0xb544a449ca5a9f89d4ba56449f43e9395a94f47d694b92d26a9d25a9cad6629b2729a9312256ab91124d8c21f49b10d4c56a92a26d2272790da911223ecd44ae7e98ad572545412e42d491b4972a750c2e6820a74c6833fa7a876b24a9c824adda0a2420d26ad9f849b76875f1ba586622e5391452d68280a62892529cab67e17331a1d1ece87))))
(br 99
(br 145
(k 6 10 0x11b2744a9e5390b35a94a990a7272ad9e8892b456a8c9e8a7cf56698c854a2b50ed91462cc41966d99e84ad0a9c9f43eacca093da7a8e9590aa459859c855a4492a2929ed4453ea3313e90eb1)
(br 150
(k 5 6 0x1068780a2412b215a9aa9913621d554a941256a1c85baa9)
(k 8 14 0x20443ab49c9b228aad84a449927a8492b90aa44e53d54e9e4f68e8fda41274f9ca6aa384f6c68db64294b09d67b09a18a91f46cd0e575f2b220cad12a6b1d5462a2a914ab0aa2919e8a1a6a872a33d6c8a8d1c489b33d8889126662147b4cf495c444aa03315ad54237114893d1214288728e4a21ca39891b5a5319ea2459911405124852ad51662cc954891f21b1142512dd5288da242575d989e44092b46d12575693cc056a23450c9b30852d0d1b210893caa2a3286c2ad33d08fa470a47ede14a59c845294759cf6870916623e972cd2221caec254544c055a236910aa8da1d214244267a908a7a135543a0cb1a9e528a794f9ed0e42b32368492b20c6ed550e50c6ecad4a9523e53e3628edd95a6d5242453e4b1b12a2cd5b51262569e42c94356a1d6341)))
(br 105
(k 6 9 0x32e162919fa3e12558a46469706d215231329c89991a4562a709158858953639e88e16353d22b153d1c4784055e8f262a78ea23d5e47a3888a444dac54e27e4aac43891e4d9e44d9214aaa50eb5)
(br 106
(br 91
(k 7 13 0x2ea127679f8a32e6862933f13db7d0c9fcac2aea5454f25795715b675667f1fb58b3cfc59a2b434aebe2553d2b33f22b431469e92b1fa99154ac56a573f1664ae7f5f1b2488a1d9d7254aa729a3d0450d39445732d)
(k 8 13 0x8929423e42488889633d5782153d47abc8f47202364ba5189b589234ae42971524484f67f0d40480a251e0d75f47d2b10d418ea95a3f474d844d0444c055a8713d9c93daa93f57e825052d15944552952724e6465448b2a39125759a0ac4366ea0d6495a8b1a2cf44588b1f4b12549c8a9a2cf55e1f47326a91d44aacb69e47a393f27a9f8b18fce41b280cf56b552ea2bea64a4571534495b1f9f94f8d89fd7e574113f4ad464acb44587922e822c6a25862247c8fcf673234b8a1a7eaf8a4d0d3fa3ce44ac88cfd6b5516f253770d767a1a562571f9f857256a19aebe2bc4a62a23c9552d0d2b17559ee695cfe8f4128ea794308fa1d85499c94794cb50eb9))
(k 8 13 0x524afd649b2728d2b44bb5245881a8cd45451b3f93f4b9940e240cfd2ea32b2588baab33f57c58917479c9595466a98a1c8f93f5152e53d4e2c73f50d0e58d2b50ebe44531a397326c39d0ea73d12b519512967a27f5927b1115d88cc56b550a4a62892634f0f2ad9f9294c68646c53c549ae7e8da248da6c2371198898a6e56624b6dd66a79ac895854dde7e9711f9f8614c6868723e4491f95add462b55114f4695b152729aa8a6558827d4f2d347c4aea56cd48895aa51313ca36b59ed049f8a53c90ea388f92421ca98fa6a9713f5bec608bb1cfd0e5469ea705f22e224e662a0d1e7a2cd3151429edf35272a4c556323))))))
(br 148
(k 8 14 0xb099b475042458a92ce4978af8fd145ca4a60d3629caea8a9b28b6baaa368f89b3145ee4b4546c18ec5add373328b1fb4a5c25ca980aa22569728a5dd8b8125751afa82224ad46d5e4bd454944959b4153cfc4490a62a8233497d744e961b399b51aacc4958af932c52b426d3f56b244d96612f776289126d5aa99792f25e4f84ba0cf6c518acda9856a6c4d95e9f21e8ed31334d8d326287b58a321c1f41f55a774984ba2b8b43a2cc1cac30b49c5a5699a6ebe21c366d686a2c52a632b26695a6eaa0a749cbea610e9322b552bf4127e1f52643dac26255e82aad4e669b2624c53fa085ca431513733afcad6ebf05257e28abf4bd9ca4d7e5e29d5f151586ee5debeb7a19532a63256f438d95308fa9d85552a61668954e5f492be639924cd7e23eafa1cb74bae5372d)
(br 175
(br 77
(k 8 15 0xcd0dd9ed8c4d61a12e5bac4cd928639154fa4c9ca830ba7c6c525695456325f1646d3e16a64a5c1b85ab7515aa8b12363722b5525a1c5ed153b90e9f13eabac68d98cd615a5feb46316254848c34439d56a791b22d623550795a9629685aa1cb75f85899c268f2876ea24aa95b1512d278ce5bacc21ab53b92d27ab5292bf638cdafcd343a95272f17e9685fc4541aa91e2b3572a32f27c9293f4118e10b63d275e7d027c2d8e27b0b27eae27cd94b70b556e86b27d3505f972c7a8866d5d3e5bd244445a9bab9366ab478acaca799a1b2c195ebf928812348f16a5cd9c969924b1bc96a1d2e4852d24a86901a7da54a1395cafe2a53c86a9f51504a8a7a4369f216e9850b759d842e5ba2cd695b8dda8c342c5b2649396ec973627ab0a2b411264fb742dcaf868874b89327dbac9bd8506aa4fb746cc565733)
(br 149
(k 7 13 0x16a376ae21d4fa3a7c9189f246c9cba5c64a464546ab74a790f23a384ec2d7e3243e94ac534c3549d85afd2e4bc5493db7887a3c8d8e10eb1a373f25a5fc556e8325e10edd0c943c8c6295736572974f8873072f55d7e0dac951c975ba2ca0885b1c639e49d6c89193f85aae971629092d2fcd2b6a822fcdd50d414bd2337b1cb7c584687d4b8b5485aa66c2d33438b942c871aa43d1c99b1e9ea3)
(br 69
(k 8 13 0x9cae49717349672365215cd2e8712e151d1c8d0e27a3667297b1cfc1724550f77b7d0ca312e4f55725ec64e4cd43a7c6699217f43258952865ce46bf4393f4b88d2464849144b268eaf13eab8a8b65395fd2e4fca1a7ebf5b93f1923b96f4348d5e48d4725e2cedd34c2dd7f0d9fa47a325e172bf918ddd18a2cfcafb39ac324bf6e864ade7f4343dac585920b13364b77a28972e45ca1c43c967232f832b2b79f85f99f96ade862fc3993e59848ed64fa1cd79709732466afe8a324bf868bf2dce615a2d297b6a2abf43a4caa92d2aac908786afe8a12f770933989743afc6297f2d09d369b225d3ec9a4e0e5f8b246598c9192ad25d3e2de25d2689093a1cb56f1b)
(br 141
(k 8 15 0x53ca91532310e2d4c94ba46af19a62844b250e4ba7cb0a4a112c94b6deb70b586a462c2dda1886a4a771259ca8223c914056a58d84964bd2122490ad4528c991a545481ad394ba456a9691191b169e3245644e69f2162a5c6492f675784494ac506362a5d3e048cfd068925c12e9fc3506a1ad462cb56e9313e2b4569cd261012c53e20c7749a54b0a3d0e4449f12553d62ac880d854f90a4c2c52a56b252ed302d532c70fa972bd2624d3e50d6eb3)
(br 133
(k 8 16 0x243435293f669dc21a992556a4450120486d055227f014453a8705a8ca8aa650e3e8b5424a924232a2a9952a5c669921cc48a041951a753b8c91226498d2e10944952bf112cd43abc6e92e0d64aa5d8a48c4e98b4766a7c2d54a2c29eb750e998526423b0fa4790e539185a8f22958e29452c8d2e4b2428095a4f5091e5624f46c963232026cccf3222501112a52b6ca4352a404d927a3ca12109449ba6bcc92ab1b68dd1b284ab44ea562a21a99e6486a5682875f82427562a5d3e121a1943c3afc4ab34b1ad61949fa469162832922c5325069757a4c6692d2d55e4954324c2b53d5ad5cee2fc8f287770ada1884ab51a73638dd224ad1435691ac714396888b556ab93350e434a794c1733fbb8b539933a79ac628a55fa0d2ea3)
(k 7 10 0x53cb52e4af17e2d4c94886392ebf3e8c718f3d2fec607d5fa5c5facd15a790d1f4af91a4c2e56a649219985c9612c7162c6c7979197d545634ceae0ae831bab3a3a7c6e92f638c91bac7548c95789fc045aadaa948d7e27f47698dd34c908dd22622808dd58afcc3c8d2687))))))
(br 76
(br 145
(br 100
(k 6 9 0x12aa92b4548fa66a7ca88ad9099aa70fa4ad0ebf0a8c858a4a95ad312a5495a5f95e10e57d444ab354e9303592e95a1d7e25eb92b53e51d5e8b)
(k 8 14 0x16127b510c7c18afa3d2421b5119b616295a3545f9aa8509129e36c79e82958a2bdab51336934f13d4b4478932444f66247cad0659ad58e4ac25c874194f4988725cd695ad57e24259c6c47aa4a88b3153694e65e51d4f9093d4e55521b3f22d46910a3485225a52d54a958b11083090a0cf649a9cad13d2450614e49d3e36b36399a1aa24e16959f43589aa62445314ec2d0645a1d7ed91479eaa217e7da4862d3c6291e63cf457d26224ac8d863a36790f27d5848dcf6a23159b4f19a5791e51c95d3d8f499091f1eca32cc29c314d6932ce9f1b08b4898e66a3c2fcfa9d98ac425d2228d8e2748b5f8315224ea5cb50d695916bf9888d27c276d647d3d9fa8c5fa2e72b9))
(br 150
(k 8 14 0x151524376e22fd15bb98e8f91b58431cb0afca7dcd944394f71b3d0c17351b3ccc4391e5a45f8c54ba8d726acfc90851ae4c73551218e6ac2d3618e9b0a35c86aa6d6a53d8e870b9989ba9f95d1caa8226cf49c1a2a1a6598cd1a663538a733480e55274f8d84457280d3d51203550c95fae7490325aa5cdce9280e6c90ae669a031b4dcbc6693e2957e097b0c7c4b94f3f17e832a2808c729ee343519514045f99b7149897a9c9f34c418c9a1a4e364c51b203332631f202998c98fa4c88a3e3769280cbc97a7d375312e9989d9f8bfa19062752650d2f27ea1c2c9d45890853a26cf438d8bf24298b344c602b5112c94d890ab3312951f1733f10e4dd1e56b7)
(br 170
(k 8 12 0x1492eb5128e2467b0925e59cc459c449eaa212e878a9aab926228f2b84b149f98e4feba216959664dae6624f52f4acc58888f355b2b51b2a4aa224c6d126a72be7e21c95b072f4b8a7977d694f596ceacc2c41d1c958b98dcbca392b9598b2426d8e4c69e15198d9e66454a5a186f11649a1c2e663779f9432e2830cd2bee29318e9ba989d13a41a1d2b08acc51113a86b650e8b21a1b2a716a988d483438529e47f14a8aa1c3ca9d269b97897c4445a569d1164dae56ebf095936b54389b136a725c98a7ea618a46c9b5ac465ed3)
(br 105
(k 7 9 0x355bb2b06ecac9b5aa1c4da228491fb489892f1b4fd4ca98a92cec29896154e2254c5f87b59d8453d8aa4c84c927a54e9311b994953d7b26c2053753192d52c24d85989356a5c4c6faa8a9e9e9ec6ed32f)
(br 100
(k 8 11 0x3da9c3fa669f07b3ba4ca8a9298a6c4be364dd4c5393e4599b4cd2b4dd1c9c95952702292a1ce6c242c9592a9fa8dcc51e421134721353b08dd3149cd840f649cbd2f2112e99a7f51a784e722915863e4fd2f25f610a94d56597d441168997c8692267212fc12257c36162dd2f8dee4488cd9a89162844c6d6e4f96a8316e0ca915c94757a2c5c8b53c916a89538d839a36b53788929cb54183ca9d335fa6e6369)
(k 8 14 0x84d245cd4454693830671e4a5639395458a5245c94f63d4583b59ec6a9514458e31c6298f114c5472b12627a933154e093b1a9ec7a8c6c49b36378ad2a4b5418a4e0d334ad7e9b0c78d8c74cd36364a8c25839789b4fd4c4d8d5136c74396b4acb0a6295a6c62a2f0e27c43b1cd941d1c4c4d52e4a7172a39f94f2a3319990b13dbd8b945937872126a98e83a39334fc5fa0c9aa6c4258a5fa4c9fa9949315612e4d50875fe0c5c8a4c258ac18a8accb907353e12c5bd9ec4982448362a4d4e4f44bd3d671b0a949909419726a8a4a6279262a529258e639b5fa6e5f6912f27daa0586d2abc248dce4f72f27d8a4249b22c4dcbd7f73))))))
(br 67
(br 184
(k 8 13 0x27cd52de1513ca12a3a1b1c54a225c98e1125cb3444936c7a0880a5cc7334a793ed9aaad45c8b52e59a12e6eaa4b963cb45a93a2751a12d5074eb29416cad33f4593153cb7ccd362b4b114158cc45aecf3325a506d62c5aa4ecfd26bf27e6385e67a18f79a7c855208356b1c85856c2d2613b3f45afdb20ad546f34f063ce69231e7ad92baa4925a7cc56242c99b1ccd05fcad1fb193d28ca29b2bf3367e8b5cc8c549b24991b5390b4d8a9aa88adbca1ddc98dac85ade4c68695898dae7f415f831d6a6aa244fd2eb908b5f9724c498afcb9a1dde5ab7)
(br 193
(k 8 14 0x6aa5cc7099a5d8f2d0de224b94b936b52aa16b87a7a664f56f4ad16bf0971ec8b5ae9218eb5d26a22c649a9e7e17e6b0c73da8c52453efb515f8205527d4ba6dba1264dad412e8aa2c54511c5a6db222c6a8e2cd92e9b80afc26c53cfe0262d6b3753fa4b26aa3245f92eb946c14b015257e07552b1cd516ac94ba6e5a12154ad48d9453eac49fb25a72f0753591e28a27f455497758a2c935f98e53cc73364253c7b0b128e7e5254127d1a4b99a4444093ab15fa2c35a4db224a6b25446cd69329247c5254153e2ec6242a79582fcd6556e651657410b4e2ea2588da6cd267e8b64c8c6e94f95896b34b992395b2516374cd4d96b26da747)
(br 202
(k 8 13 0x9b1525852146b1c5a8a92c642d50b14992b4dafc958a9222d94ba6215ad96e84da5cd91ba9fc445c9b3315ad541aa975c84457263152932ab9b4d84bae480d56372d0a95a86ede484d0cb4cc562d30f25497250d8e15224d62b9d0c98ad33f5f8c71114c5b254afc888d998ad6aa35458e86336ca8927ea996c2c59e36b5a662cb675ac4cc95c452e98afc888a93652e98ad6aa2224e8c297172892a488a624c68777152545115ccbe5ab72624c43da637b0a71ad076b55592484c708344854a0e564dad495b265a2a2ad4449692226c4dc856ad52568892146b1c3295a27e561ed2b41936c96e898b246e92a478a72546ed3e564dad5a74716a18e31d7e66c855233442d2645afdb219aa35c851ca94a94f211724ab349f9260d9a8cfd1614e8395afd9323)
(br 145
(k 7 11 0xb511b3391ea91b2cd10d889b2bf16a56951484cd539513355e14f2b5fb24b18a0d251a484b1a4a792c64952bbacfd922e45263e98b259a3355e4fcb1a5e1636312b9edae7ea72c6525259fddd7e8b08da9c95916bf5884369f2154845c352521a928a94ba5592d312e4c54a1067b28e8fcad8e23d9aa3)
(k 8 13 0x22c44a62a7a6c4587d4cd31292894de6c26cf29f9ec3d8639ed462fc98e6c7b17e1e592a70c66b4db74a8a8a2c47ba79639fb4c06b47d726329280e6d362d4a525cdd12eb98dcb4518a326d9a6384ad173f5f93147c6a97f4f09eb55462a495ac68b5fcfdba16722d7e66cfd3396c2c8d9494c6d6999310bf8591f106a715a95946b5106bfb5cfc51a1733a09314ccb1cfcc5dde5ab714a8a85cb6662256a39f8959014c536b5968a7a8c9b11c5ec8e256a32229b5ab54a78de23506c76e8474ac958de9b1ba3d87bbd889242ba9aed615edd308635ad3f18edd46a0d9223c376237913a2c4c9b0cc5a747)))))
(br 58
(br 193
(k 8 12 0x975a9bb554b4449722cc9528d5207ba7aa6422fc92a5db323090aa4aab64df2f0b5aa8b92a65a136b96e889116a9364699ee5e2a4b9146d991a34314de5a8b54acc54b89b5f85fa6c8b0976e9a67b978890895aa42a917eb90b95187b59b6646a51b218a889a6a917e4fcdda8b66aa22469aa65a2d462a2425d8a53e42a929e92b66461115a8de5fa6ea69312e59862aa6423749734e122e497b744bad5b29f)
(k 8 14 0x1154fc8a8a34bd548aa6227e6ca4e82bf12254484a349f5cb744493f5494327c8d5ccb46c9312a4b95f8cd2a498b64669316c9524c572bfa08a92e4548bf5c8a917eb9a1dde5ab70a32fd2e6ea5a22a51936bf1732d21262972dd4683351f4da9c5fb1c5f86ccc6aa404a996ddc8d9366f498bf1316c85ca6d7f55152235732d5b8b928c6ecf4969a6cd4fd4c6998e908a32fc31e9f21548a7c8449afccd6c89e9668d27a5fa957323044a4d6a25cb52fcad6c8792d45aa8e2d73d5869ea8c84d95489f27a8d5c89113e29f2191aa5a62244495b093642a32f4f53eb96e8b525d110b588a62b91a65a897b4cbf54622a919a6ec246e9315a93f246a785c92681d6acf510b55bcc57ed9aa89f2245b93e46ae45c85cc4509aaaa65b95))
(br 184
(br 49
(k 8 13 0x2128d162c50d95889b4693eb92428889f5c899d9d361125cb344db1e8212311146b9136d9aaad458972173334d89727e6ca4c6c88b5ca36aa404d92e46ca4c5794f4cd36b1a0afc46901448518f6972349f5ccb437497518dd3d93d334bf1bc6697e830c52fccdd3862a5cdea3468dd5884da9cc715c2fa364d9bd261a64c59aa1a9c69d5d3f530b16297e2949f22d7215eb93644853157ac4336363d8b945a942576fb18b9a7e3c2c69e9f5396f2374f63c8c2e65a5052d1625cadeabafe661629ea86b3a7eb58d955256aaafed6b7)
(k 8 13 0x25c2a642dd1732d1ba7b17e5048b17e9b6eac4638abace97454dd4d8c711c832fc7e2fcdd12f2dbb8b9146c518edd3d854afc8b2ba344d8b56691137454cb58a2cf334fd7e136a731c9f98e2fd2eab95c2feaa314cd9697b3d93631c34e62cd8dddc5f8bf2f9572fd366fa9a4c5f8a931d4645863912a919ab93d8c722c31c57a79534feee7b19a3e9bd6222d3f528b4b144e98e66b646391b1ac45a5d5eb12425299a57aa52723))
(k 8 13 0x53d572aea7e9c6f16a16add5389799afc9fa5631cde29d7e2574f2ae9f8dda7e9c6f12d62a7d2ea314e27d2e8b13e05ccad8b4fc383651146edf6303fd3cfc24cd63dd3d4e63c8c18a970fabf499a61a74f3d82d4a735a4e3653c37562a79585f8e6a714a29cbf4b57297458b50a75f98edd080d25125ccb5372f29ec58938d855d4f99a3e4b65e9706ca9d2659d5799afd375305ca9c62d3c9b9597334ed747))))))))
(br 152
(br 163
(br 77
(br 105
(k 6 9 0x294b30b1182a51ccce7b04b959292224465337a59535154d1119ba64a4b0aac9672997a7cb3ac659d21bd8b5296962c54eab09655945275114a65e87)
(br 100
(k 7 15 0x18e508c710e9d2054e31c9d5a92d1234b2c6bd82f9ed41a5b1ca721d564b563a49612445c8b7a9cbc2543fa9d565c9ed3220c2e66ea5adcab57c7c96ac297896dfc4b532b98fcac82a9a4bd3257899ab8afa29615352f20a4393e97a64a2abe1286ca4958a74cd2bb0a722569fab82ef4b5bb1c4ad07452c2bd94995aaefe31c82962b727243561829322c34b55a44418c716b61a594b55a9c99d5ed321)
(br 102
(k 7 10 0x166a516e57a6420d4a48447d652d44b0413f37a78a9cdc8110e8f44ac4978a99725b15e5cd2d3e2945c95e5142e5332f8a8acd8447a66429f9b8a0ac497ae50ea105d11e998a89bc56c62dd5e2dc9f5365ab5)
(br 99
(k 7 11 0x9914a5bcdc30b0d99d2c4dd4b5ba0ca594b8590e4cd3752b742cf4b4c90e20cb7ab29688325e9988d2c48448c4696adcdd6eb51b212a43b643c85f8f94b9592da0b04b5418a53742f9b31f25a6ecac2964296a0a6c9ba1cd671d47f5ac2d325ed2b2af4115980c2e92ab)
(k 8 15 0xa12224e50e58aac9b9379cd249ba973316252899414a166c29542435ba6f20a284dd869734b4f845890d448b6e9151332be9697ca4cda9a99c1542414b114a485bb511514cd2d82a425ed6397a846e9f115589052c6c6406f6ab9b89ba649792fa0ca49c9113991f1cd359491124236a261a22a94ccd3b0527a97831a654d20a97a42739b890dbd01868914ead44b56aaaa2a1f52da588326f2d828a5a567b25a4892d5ac2e7a202859e4d990aad6e22b41296b516a90cb41574b4190d4cc14a5858c2dba8b0a54d6424865a4360a2af15435216ed454e2d447a175b5ecbbe6c99d2c8693a6f16a3194a416524093a83159b1a564aca096a6c8b52969695c2c2d6569f41aad0ec1)))))
(br 167
(br 85
(k 7 15 0x15550515193211b2608bd3062b532236313e58959508a55a54e2449aa7aaf6e98e15e4ab0b69649a6564992bc6389954d822f6125c95edd18e31cacb050616ac157d042bd3ed38a8b94865b4320a18e86a0a83a9850c446396f88c1521bdcdc2c5b22e65a54521b08c91f56f4b6fe5bc295827d85c8ca88b2cb642555215445ccb6b32b)
(k 8 14 0x95ad41f6d2958c5528c9668c91929118262a94a293acd14119ac93de1e1613b6b17a66c2d2b10dbda5787438c1314828fa9128a4eb3466cae46a710e5097a62886c85929b8d92169593750b04c5528b53257b13b2b2de3e97f95c8c90cdd9a9f19a608cda09555a8a12c2b78fac19185c505336c323648c528a9bc86f6294c921ed6af053af45eb1cf6424d908950b34c74395327290dec6ea435b0cd96caf0e17243ccc969615bf272b0afa28b921c9f96d6e46a31696e905294295bb59c39114845ecbe6e374bd13aa5b5866a84b519a3316229b216e94527d42374a113a5ca7e5b23adacc09997ded5b28b2b4f95b12b5aa7545438adcdcbda56add164227c4b55e4b53e43d6e46d3))
(br 87
(br 158
(k 7 14 0x2e4ab4445cc8c37516216b5375062d5292e69607d47c2c94d2c48a428b16f4b53eb39193940486a8291a44a0dec9fa7296ad52113e4394347b7448d225553525ab535a86b955b044f8a52dc9f419293744fad69611f52b043753eb914e45ac646c524248d6acd28a94a42264b19187b4f9670b1504d6a1ad556d3)
(br 176
(br 68
(k 7 11 0x13ea120c588bd2d4b4ca60a20cab4de43430b55062a414b590d64424b12128382890a4694a7d425ab345a94b27cb591e20e3f0b82a46c524250494c369628b2185905515212e55624441569b5c8516c90f656443c86b6242cd12166a7c94a1e96122649ac90d0d56d3)
(k 8 14 0x22d654e4b7106116c991c2ca1aac192a182b346996e283631075321b4355d9c304c9419a618b2314ec9858dd324d355864c8c4ccdc3db4eb721272608a1315923261a325098f860ce49ba7c55d344cb0a5a98a29ca12d4c564c345fd9345908b931484a7c4258b0d94945172b588d2c2dd21458c123e90b25061eda620d41086da642c919232506668c990c8e160c9919719b86e98a669eda721ad8aaa6441916439ba62b244c88364945888a6b1652516429f22227e42b54e44c9094a58a22d9216ec520c4facd830da58c1324909a62434360a8491a1a69a3c955590416ab92c58a37448a0cb56090918a4aac5a65050d34c2e52242a2d9216a699932118a325165bd2eb653))
(br 68
(k 8 12 0x252d327cb3ab248eca4e68a48c9093e43b4eb6324d3b59ec668a2b3486a8ac5325070b20a48ca3484a6d159a1070548d8a14f21245928b20248490c56861599094d564db0550901254bd6994564aac1927ba9a522235318a64c34a9cb46688b64d16961928b2965085bd2d0645a7e6e2ca8ad652d20c6268a2d49cd1572c95592921c21cd6ab69e5c4456a908a2c86d6414c948c4860a91dde1626e6698a64c850a25ac94a5455aca2d363e48c5ae8ad326e91a2c90945358c148686ab589290c1c7c344a4c182a1b715b490d6494b134523e90dac4e8c963e8a9ba1a94d369785)
(k 7 10 0x1212c51f1a64f8d33ddac4fa46325070b172418c991894c14c9b5a2c8296290921509722c5212e5924848f255a6ab156a28d34c9452a6a2c7ca2aab23649720b78fb0545948155bdca58266c7d21b583594e59b052918a48545cab269b4b))))
(br 177
(br 158
(k 6 10 0x3055669d045155616b799fd2ca298f2d16631cb3a59a62e448ac46c982832125ca65571f166558305326c972ab18ea988b5cce4d8d872e19a0e66b4facca2b4eb723)
(k 8 15 0x34cb3858a64c982aac8b52c5ea92649b2cd20a30458c44f223e86b05014c8cda49b2a512313e99325163254b59d56b924634ed651491a9c9f8588a8d952d64a28d952d9c489326999305558b71113260aab1925f082c35826690d6292d1618258d951f454d58d3a9c242654955ae413f3751696050a7c974b599a6244a59633743458a96a9a8ad314bacb64a5ab258b1d5711106107538fdac69d5f2e20a5895941506ab0c941ad68b52c2de6ea2aa642e2a53646cd10596a8a33602515626ca943649952556b9c2a244e4c96c5535a60a16b695163e36459d5955aa6c18a8d9454a5985b49b345888b4af462c7c62c443249f2dd0661c59b4ed72f16f670c54494528ac588d2e1248c69a6e6cc5422499828c59195b42e2b6910534e97536689f2b253b74c9111a596eb3159439624caad7361))
(br 67
(br 187
(k 7 12 0x9913251a22a722295336a595691ae4949118694d2748aca464c354210ba1dbc64a470d4a863c8c35aac669926396b10160992a194a0c56652d3cb94909648e228312d2469d6698ea328694a8ad3c2a244a506918dd13241c8e162dca32acd3222669694452a2ac5596a916ea0c558c94e45bc34b5419a62ac5b97a9528612410b4a0c64aae0a2ac60a1283a09a689b58c71a739516b761)
(br 217
(k 8 14 0x484c734c47a22c11b2cd0d9478763644c9b2a725506242aba1a943251655ae432516559424452323cb5a96994cf461442e53e8b0a255a96d3358c1324b7156a5c244ab35062ac82e4e863743753ac7242c90ab4184296aa1376d2c122290b4c28cd35e9562856e41490aae86436970920d842b29faacdaa18b52b2a1aac2e5464252d55b757a21a48e52a727c6ea2c488b55e9b24fd212169165d4e6eaad82304b566899162559ac8369cf4296c7aa93d634b54845b95663d2ec25153328b55b594516ac70c931d06ab34ef72b129435426393e14309364cd3254e50cc931c436168490550860d05236c99263a0d56106cd31d462646b20da689)
(k 8 12 0x10b2976919a52cf4b5a9695c446c8d95293d66af49597a4f59a64ad428696112a16692b5284ed2c6ca944a69691b357a364cd5aa7c858a742ec295b362832943696b721aa592b918669334b0b985a57234f8a5972c95ba2c21223cb99e8b995b757a2e441d84212bd5085ccfd6b2b16b3d10620e9691a259aa30b950db25a4b9648a0a16aca86d911185915404f614f3d4ad4a4b496c14bdd2d2184b04b4b250629495ae4c9a4aacac961a5864d072bb5820ed691caef614bb0da452e531114b94cf44468ab12222c31195a96b5538c952556d3)))
(br 187
(br 176
(k 7 13 0x121139acd4c3062a90d0c5bb0e20a45add062cf1547c6099321559a76b16f565822256224369648a7595baaa99b5be470b2b2324c134e435b1925ea4285943a984c992c72429f282b70c721a44add0650d21559a691b5943486b7092425a512224c92d56e4f828ab4a0d4e890a2da512c9090a654f238592328357516b6cd286ac8b72250b56f365166e9189956556b9)
(k 8 14 0x3044bd2160d2414e45c8582116c13a8b580a64484ead912148e9610d609b24b13f6b4586c992832424f96253a65569129a51491d4d9252cbd6cb344dcab8a8b54de22296a2dfd2f91ae450e5e908a12dc85cbd7a6c8bd2dd8a4dc415215593e53b4cfa5ad795642b2836098f15123c890586a6f654885ab1c4f96a58b4c2dcc796b154a56d652a663ab72d5359a2e482b3459a644fb14699567f0c55287b42c91aad22296b59eca2c2d9a8318e6b1012e56b55856696b5a0d6e5f15622c6b4b456652434b94ccbcbd8c522ccda5cdd3e4dc52e6e56460a86528318245aad6e4b16d2422f59b65566f615669d66a62deb673cb9231b25af6e6d1825e8d91219ba9682b056e515928313f34e8ac512128ab16989f9a7454b58a6ca942169da9a6e5368a48d8ecd16a5152d64ae70a89))
(k 7 13 0x13ea7182998cda9adc5e94e4cd6e358a1a1a8c8b099315665fe160a134d667b10534d6685a270a0b384983052d433566d39edec3260a326429e9612c32132e5ecf4828b5456b290890b058e565b256523485929112a2433d60a950648484973612426c94a5ca24a1923539726c88b2d5a73d4caac63ab25857ba08699925ad852d1a7575eeaa514b0c86472b)))))))
(br 145
(br 155
(k 8 15 0x8363866d55661a67f0c54ba4d6f4fddc183619c8c9a2962192890b994a0b616693990abc60888a5c9f222935e89f2cd3227d720bd49d8d4a0a1a7dc4991264cabca59084c94a9f2bc2658a5284cc855e932e24c94a5cacd6236499133ab2e59b1b13e227522a2c92bb55c297e5c4998d8aaaccaf2fc449218da7ede2fc4497f050b1415125fa3699b1a2c334bf458c72aa414892e672b324212950b259aaf3d882ac458c8448a942fd92cd19266a421332158abd26145b0864a4c8b9c94b050a2d860acd272b8933214fd6c284a8d4d92608a12f4c1578c1528a2a254f273050c9c2a9e3060aaf2e5621e4a2dbd4f0c949adeaf296424e45748464a4d6f07560a949cae57eab)
(br 167
(br 99
(k 7 11 0xad8c1b59ec3e8b14e875494f2ab1b25c83c962ab3e8b1484cd49c6c29cb30d92ca9ec4522938d8283119ea0a2547924a89265629155d8c538a7499250fa950fa4b1695160b535591b083539ec498a73dda59a5cb24a893d17764972cd8d8a8cbc415663350643dde96304d92ee324b4b060a444879ea455755066ad50e21d4608948a1d572b)
(br 187
(k 8 15 0xcd121b7b04b4b4c668cd5c8cd6c9338122258921335326ca9490a6aaea4a791b2c28bd294b996926364c148496a65053b95b17266a374b1220f3052659a6b2ad4e236a52968da4b8126a929e433636a5e1469a366ca424943cc6c87669f43363693b8a7c16a8325aaea4e364b4d3a2ad224abd64505a994b1567d24a9320b534884e9ec2664293579721a69327c144993d94b17f0b41abcb93b8ab1a655e14264ab90a4c3d8a5a9c1dcf70b4184cc852655abcb94b8af05b53b4c20c965ca92ab04bb48ee4d1252fed23b925b89e50ec91324155112f52ed299608a2c14b4a8a5f95149696af28ab49a64952643b3592574276972d5c85bd7a9d30452ca525c4997e875ec95b355)
(br 195
(k 8 15 0x52aac335220f35b64a4c3d8cd4f4ab1929385a8219a9eae4a08fa192ab24b1b49a444e6b0cd95a8c85a9619a8356d4bb1890d84ab2a75b52d92172a3172ab95e3c4e9725a493648b496a8323693b1cbcb79a61213eaac93648c92658a1066c89939c6c9d668b51629eaad722422f5b27b52a7c6099224cbc941b4849a7efec94ac0e69f2ac935e96982d8c9a18a3154f85058c6d8a933185592ac9162c53c8c92c25583ea0e1649864e0479ada7d5e5444fcb44caccbeaa2ab5c883172c5093b1cbc958a3ad9269f52a5cadad23b8ab2e65610b66da455b66c62f4cd03ea9d06c114b4ac3ba0d4e49b24b93185a992a716aa1041ad6c664abccd2e4f2162a714e9f0a1608a76c89d499a61b25cc2d57631565ccad4a87)
(k 8 14 0xb12d4a8a226096aa12a2609a6b30994bda63ca36444c13e92f2d4b1224991e526c517a6992a183555f8589e4a5a658aa52a296899598609f52d55ae4a590620a9eaaede27aab3e90554c5a8ee4bea6832c6a8a4d92485251b490a65a61e434ec292b24544499d642996284bc97af5068718269cac1f582485270b1256c887608793058a7b0912d448a65496093d6caad4a2f4589930517a730e753087b892d4cc6c4c945c78d94f86c9ed1b34ea651a759a4b4c5264910b52853eb33425897e9eaad722427d334c519a51d4d4124ab109289962da4b560866d05b23345894a4c90e55cf52f48d8c92a0a4bea642c43d6cee2bab0c2c8d95ba29ed69236699263dd4d9a2c458a826b0a899b6126448c95270b1691f90e7b57972c90cd96834d6252d14ab90caf4ea7))))
(br 151
(k 8 14 0xaada451973610cdb091bb491633546a70a714ea367d0f7b0a38fb1c2e6a22f73927264b1781b085cb26bb87145b49694c97a5a6723058517abfaaddcc38529644ca0ac129ca48b9a8e1caaaa228e0a30f514cb1f165454514ecd1225ca645caf4a2912516c25cce45c8b94c9612fd7a324c182d56ee0a55f9838b14546c9d41a562a393c5a9c5c8a727d922436195b3e2734913a5cd47178717a5c85397f052f5922e4c12fcbd17e60c16ab7717e51906c743daccf8a3c5d4c4f91f2e495a952e2d4b314a935349e848a961a992163991122d0e445262fc92887d6d871695e9d4e29c8f891364246d2c944716294878da4cb3638437565cafc9f126c7172a709d2e6c2a2c7eef63)
(br 183
(k 8 14 0x1610af41b244f95f5b2baa8961a594bc5cac9e99a2e6a24471a20cab4153d5a8ab6cd8cad98b0ee46cd3b4e35552c264e1ca8a7a5164218311a5cac58a82162c4917054872f5b43824d927b192326968b578d925745256cd156bf2c244656236598b955af72f4b044b04b12e56a156c12e50d6c888b64b9a2cf6c6a710682905486b615eb8aab852fe960b955d2ec655420d8564a243650664afca0992b08c95fd6c52c61445062fd61add8d0e32e2e4935f8a2c86c2c91825fd542d68356e0b5324a324c134c9518269dec629825ccd6aa5570a1b2833257f4b3bddca9961ad88761561a595b54ca5a0c1125c6c34b55a44b964851c2cd9aef53185222b5afeef4b1b264982a6d6eaa283ab4455b52c8894bb094b448b39e8912cd4aabb184c93a8710ea314b888c19091152aae56c7)
(k 7 13 0x30a529734b0d92e61658d8ca4a7a22c60992aba5961adabc162cda5ab6a30b152966304b9295564b49528d0e17363094d2d226f12d192955594687c3a5c4f6c62525c883b09612c7164f4b955d2c57d6c9ed8d0e2c257d6f4ea707db5aa6ad8ab126559464bc58e61722555641d2c49d6d0e24ca59458294aabb1b1cb09452c449b36a6514a28a7a9a245a54582d86c777)))))
(br 169
(br 85
(br 161
(k 7 13 0x8a993489724952dc7d3c9494a5c4c92d522244b95890558492a2a529734fac97f7723620a91418609a777202a52e69f672de34c4893e84a2a929cd4f570afb3ab2225612fd3d968acb2501a0adc254dd2ce58ae22d603414890152b1c22ab144ac225ab95f882a85092945babd2737)
(br 77
(k 8 14 0x192aac9464cb45fd128891163dbc5c90d6c96a18ed92e70a324fa5465a224c92e4b509160896dc53564adede0c19292e5e58f4fac81ed51609a6a70d9282b563d3c5a9b25cd9c25ca8a9d825d9e885a44c716e07b3cb24d953a64af4a8b524a6d2649758c6c968da6c89ad752d6481ee522d4b2c90dac1a58d99e8911225f4a83aad444a444b6ce41482cb6ee7f24ad327a16c7bb38b8aaa96c14b192b044889564b654e1b28296280d24304c9bbabd2e5ec6c982892d45296aae9b23065b591833d1822d5930525a4056a6ca558f1f172415254b5921b24522ab15f8c9414b14b91542482d047b63977282b749864d5ca6d2c4b59305141649b29519280ac63f37)
(k 8 17 0xa78c13255ebbcfc2457757c7c47ec75727a14b3f5fadc2b84cc14be849052fd4a2c2a12feee284bfa788f324478bf49ce55f3704452a58a962bcc982a2488a0b4f129aba22bf2b22228a9f4b95888aa6480a957e7f20a14a9541457ac5122c44b59263c169e2bd7e939b847ac5712970114e4ab2458a0aa5860c16c6306022e4af64a24a58b164d863e5dd3711e49a3f6317a4b583392ae9bb24a32fc4452d5aa2a4a888a3e8595ec13260a588b1b0897a794628ca52bd7f590b78f97753d2e7f8b1b220b4f10a8fa0b3d608a2cfd7e1930511260cf612296a09e4564e6a7c14a79124fd2947e0ac94881cca1aca246c8ba5052d39cf4a310b47c6524a8948a54bf5b85069e4aa4437480ac639a55231f638c11830509147e0a8f11f488a56c98e952fe6e83)))
(br 79
(br 155
(k 7 10 0xa795e2bccd99a0c5099223d8a66891334b62c48ab34589156696da75b1b23f8fa529256695e0fe8369d2c49458c559a435296491543440502b10c994962b93f8812c42265ab28aca96dac12726485b58325a5c344b59b159984b4c982962a112d8ab3486adc88eeeb69b)
(k 8 15 0x182628b524d9a83172609622e4b524d9a9b0dda6da75b0cd8dd0c3353d4183252d34d9b9f19aa885cb370f4b2977f4dab65de86a713627b43c3894aaac94b53d4cc9ed0d060c957a0c968b53270e21b8785a669ba5adc668c94d89e8a13247766a9d061071ba18c14550b46d2e14ecd4f408353b353da697b4129abbd0da74f10622a94ebc94e2d3646c5a8c95ba6d262364ca526e894a6da62729b82a9f4e52cbdb361bac13250649529a5881265296996e9bcbcbc4ce9652c932dc8291110160c9696495a6a7125454b65b84158325a5ccd3757))
(br 91
(br 77
(k 8 13 0x2e4d90a8a5b334a94b2be6ac90669e64a3265aa591b49561aa8cd2bd330f34b0c93656b553a816b6785d2c5f8bfadcde221826ccf4cd296af23e4351523eb5318a12d6ab6155c6691b58c96837125a46e8219a58cde024dc60cb67247c8fd2cb3c6c2c63e8d92f2ffb27911ba088dd2e5b816489cb045f942d912a97b26ab4d1115f9594cc444ca48d2caaa66324b543511a5d9c418b5a5c7e162225ccdd62284c929a93192a797a64608ba2b24065ec1509555f8a2a92cd2aa276b22971b669ec92a8aaacbd9329)
(k 7 13 0x9684ba443ba659205f4ca456a793341dd9a1cd122372948880c2c8090136636a52456aa7129aa929ac85ed65125849b9928997a848091b42e12c588952cac9129129480b36ee0cd5ac6ec657a543050b52afc808bd47c41c6d922c5554dc5aa9c6ca5ea14884ad8496a5c58a86125552d2b7372555e9309d2b6a5cfc8aa22b5aa84fd7f0127f55a08b522250a0c334b9b8a9a4cab7010b99fce65aa3))
(br 151
(k 7 10 0x34ca314a2966e265625a8325624bb4e3e9b33e09cc14c941a9e9e17355172c9132589fc6e929129a49334b20a4a59aa2a0d92a74d9ec32501a7829d074fb58399224ca52c91220a541a9ec629d92dd064d3d6341d5636236c909164a0c5254d64ac440482c458e1927553ad4276224551153afd3693)
(br 73
(k 8 13 0xa7a7aa72c44f6aa80b345e9a647d112d54e910a78999fc054a096b16022f522975198e424192919f92e735388499283062c467e163778fa5d5f0b1625184794e47eef5b39833522a528cbe34ca718f3318f37a78a71ba414912c58a970c95899a31464ac4cdbdcdd5e7b19a58ace2c52e314bd17a5acf4a0a5a69b34a1a7a29ec92d4d3669cd4e56c830a719ab54192f4f6384a592a1848c4466b2506a7064d64f23148958a5d5f1b26e106c94dd5e404c9162203578f8b19bad4ee162c90c9b3ad42c59a244b564c7d4e04c922cd41a3ea72361071b8093788ad58e9b)
(k 8 13 0xa685aa5d8253602a50bf4cb1e5058fa788f905334bf9fe9c82880afd055286098b05488bd20284a948fad248a659b772b8c133452892b259b4f3da9c246126094e444336135552841522434bf4b88699a7725cf77764abc4b892c15624c8a0ac4314b996a66023654d41431c915c89fa5db2bd27ead82fd029729d0699aa84458a6c8a5a5d7a58cfe72a315e2bd391beb25f92a2fc2bcea1d4f7771bee253d2d17757c7e0a0c1808bfaad35055291f2731509d3052e5fc9492a3f052734d5887717e2d459d6b1147e96c703fb3a3e47c833da9d329b))))))
(br 151
(br 170
(br 92
(k 6 9 0x2febb1116a25ca19b88596e9b5fc545b8a14f84dafd0e16a5fce45fd753247d1b4dcbf80e544e67e4e8bf8a84fb74a7a8566bd0a2a2abf3272211ba0a844db253f29)
(k 8 14 0x24a770a2a96bd92a536917e5092b1c4995ab6428581a6c0492a3eab91fb4b0462a6e6996a808dd2d62a36460a1c6e9a65aa0299ca8c731413ab7b591fa5b04544eeb4a3ec98290b594b521655e965311546d0bb49462d4a15ad0b88d3c31cd3888a151cac2d5450835ab1e233d5e85a593911821a6c1256bd5091b629614f5669f94a44ac95718a9f9485fc54b5508a7c545090b5657ab54c8a12fcb58082578b2657add284b56c94b46c948b58d84fc6da641516a7077c285adae7a95c7d82a50bf6c84457ed9236c143842d8eb53042ba4fcddb21f51f29d83150a746d1f60c0429d8230450ad5a680e5532077a8ad28fb244451fa5b060a3248fb04d9a6864e4430481a592baba7e529b))
(br 177
(br 166
(k 3 3 0x5dd412824354b3d)
(k 8 15 0x31cbf17e3694a9b34c2d6229ea0c8496a42d3f589154250d256c7d58c7306220d952ad4bf9e8bf12b5fa2d73411166993634c4e57f4fdb85fa953fc58b529c5fc2c639931b41da44e93e509822c30b47c6ec6c5163e214918db248f8a58db06d29e848ad4438734f96ea1888871614f4bf6e8b714e972fe830b0731068714262a44a5b4a229ec6d2652d2b698cd926b5b02222a12d54b1b59af45c97e136a72e5ba6993d06ccdd7f153c85fa7a9329f8d22a88da54bb588aa2369c0961166b99f9511734f12b3d2953f29e53d921a76588a2b6917217e9352cdf4e4f51b4ac86972192938594f326376929e52cdc86a22699674b5ea645fa3e3149b2649f4e56227cb531d822fd674dd0d31c963244d94a42ec263b045ad622c68b1528b1fb48c727ca591631d367f11634d3693888c71a69328a63daca2c7e7b05))
(br 156
(br 77
(k 7 13 0x8a9e51b2b2a4a654d0d32d532a6d3ca7893b385fad46e8ea456a25bb5a16b5d3ca654dbdcdc324d3a79572545f9a71510b609a61935d8dad5336909f166609ec589927f0f6a719231d693ca4ef7050a6ac57e69858afcd35368a17cb71d48da654d5a96110b60da60b4b)
(k 8 12 0x274a8951526ca18e51d758a990a295153e2b6755ef631d4516260c56d7050c965c4f9625b97e79bdcdca294dab94517ac5b6899146bd21ec34b1666084facd6a2d4b4b2424c9f5ab4d0e2d2c934d370b39bc54908c98690d3244fb4cbdcdebac518e34d8a46c9f59ad53221a63a8c46e9e9e9922cf7b2236b69da459d12a78890b3315274fbdcdc2256d628b30a3849a6c5a2d2d7a0c5b0d3ca88a88f293a7aae586177b18e6084bad34f8895790dac22d4fb48b70dd609a77db0d2e0a9108aa657e13eb52561d48727d7add5189918a4f5322653edd2d566b9))
(br 100
(br 92
(k 4 6 0x59ca2ac32916e4fa649489ac24912d5329b)
(br 180
(k 8 12 0x39d845087d6353f4f47c5398e8fc145148550885304fb2918242850d3d2653da617a9f236a72dce6992f62536bdb8a117e5393e6b50d3229c9f0e63ba8506870a78291f5e93731c63c7d324954594b3429f052661621453a66362649321c5ab1c42d1bb091b44add062cf1b10a4ca4c948838ddada613f0521c994584a4995b96ac513e5b8b743a849616a5ba0c8b08b82a1c53a3e9908b53ca4ee9129e5145fd3ca7dec31d8bc6d2e0a6059b14b63c7cd4c6d324059b20aa28b727c5fa4d0a83266529b)
(k 7 13 0x82a7c49936bf26e6392547d1b31d0eb110d31d36b514242ce629d0e27ca116b3d84ea8a8753e964a682a766843a9c5094e94932b74888705fb5848a5e9e4cc2c2f9ed262829321cb10914cadc4ad0ea7458a8a8aa7aaf7b30a16e4fa1a5ad87374b093ae81ed4e8fd2f034d20a63a9e870c1539375b8c15aa640f74b538935bca53677)))
(k 8 13 0x53a6c995344da6ab50a52e44f9dd4f6289f29e44e5c4cc7d8246c32a9e9f0a6c6c9b5b9974fb04cd5095914a4da656a52d7f370cd517161365fa84b994850b369b410bd2645f98e28b97698c751a1ed62e4c394669e5c50cbf5eeba17b09a8a8aa7a78b926d1f129a682d636a716b1fbed740b95aa1c9b53a3f6105adf57bae8c534c88af6db9715d5870ec708492f16a79166985ba9d1f4dd5e9614e4f8509735da286c97260d754b290cd28cc7a5a9f4d27a4f5822d62211150a5da60bfa2c2429ed73f51af6832b)))))
(br 181
(br 91
(k 8 14 0x1591332147c50e433517e3d93f292b63049d139275831505fda4449eeef299f885a45452ac60c5529a18c12c4418af3db253999c14a298e28a63b26ce324a713e31c8b2ad936fa18c7998d7b2e9f90bb3a0c9aace3622d6d146b541431d0659d363e61444a1abfb249f94d2c1612acb52cedf1ba58424c14395e212872bf467b2cc59d5d5b8f91f456663164d6c76f08bb1d5e575505cd566658e7e2cd5b064d6716566b73f8d84f582ab31cb90eec92aeadd548494231d6a55c063e3045caacb3a966ca849f404a2b24aba67559491b2b38b11655d8cac8c11430943c7caccfe5741)
(br 85
(k 8 13 0x53d3451513292c42cc4890e8353dbc9e8c7a28b16e9015949faa955a6850973a112eaf155d0acc27b7d21d8e324a12954e83a0d3ca684facb6f2726397f4faa81828788a9c21caad8e22c7109606234fa0cac63501454b4a0321b790527c82c549ac870e20b2116315b389a94b211415cc554e52d354a494a2b4163d0c1b9152024515d5e2ee372bd06b19095a464ad48aa3777b78b1a72bd2ce94b2488afd265fd6320b39324934baae4a4a7c453d129b4a96325014ae82b9141b1880a5741a7a9494895ac6229e8b5111a7a7a95b04bf529634ad728753cfc64a0a2c44195f41a584b98e91122c9ab8a6d2c809934115752d694896964c15122c664c1420d0e57962326834bb094155c5c9064e67e871625c8b92733f60abcb2d8e7a27b550b9aeab2604252acb050f5d9ed06571f)
(k 8 14 0x7727a8298a5447764a64505056098aa516a648c9a29054eb348aa0a5292b4457a2d59a8720a668aaa74a2c845553aa2c454abf20a48982888971ed8f1425f982875294547c3da824bc6d92af19a9590d11281509ba274a7a7a7c5aa865393e19a3350e28a50636c957a9d060a0a25934f4cd3f161adc7d2e5b457a9d394cd115fa4c9f91f638a725e9e57895906a58aacad2f4fc785aa0b3929e8fd56ee4f933212aaa566caf45ca0a245012ab2b50b3495a0ac743a8c2bd82375724ad3f5f85fa1c3050f1f5391f4b94532482a3ea728cbfbb9771825fa1ece8b)))
(br 187
(br 91
(br 159
(k 7 11 0x12d12260c15124457eb0d64053b060b393251620aaca24566736110b9cafd574317e4d492d04b3a0a5fc2d57630b50935ac4529b38d92aab8926b52d2a0a24334b16cd86b31b16a9c85eb1492d8c5fe52c9448a758c6cb24bf8c13671b0d2d70a554c94e57f4b)
(br 161
(k 7 10 0x1928b25aa09164361683117372ca40457a6a524b61620b6928e82ab26e29e0a55e8216b1b5fd3e5452d25aa89e4a6a5aa0e048293ea0ca5925fcb9b1e1490b024dca8da54b2e541948b4aac9ba8a52c96c69cafc4b7024dd415c65361)
(k 8 16 0xc91376732f55504aa9092e682b1894a5c41652ddb36172c94ba6cc0a5361adc7c5beb21375514b1f5be9a136c95566a555592b2aee6e82504599eca0a0aab19a598c9484cd15cb33d8cd2fd214d841a2a4164abf485576f17ea6a52324b12fd67a0a4c9485856acd325692e6831fbd8b49733522a2b2bd8d8acaac8daf6d2455734112a589164dc46c6414a6a64af13cbf14d4a5925fa2c5097eb311153512b097e0eab947ca0962285054f86d36272b0c7d210d9b1a5b1159e6c64894b2488942b34489c9b49098266abd364a6c27b16a5f91b324bf3b95517f354a72a2fe2293adcdcaaa1a2d2abac97188955a68aad36ce58d552aab19712af769b0b9b198baae14a698522653678d8770d92d49141c442ae4b354a4636b2a6a522fc5fda6e22931146d852feaa13711b1dbc3d9114a72e4e5215fd6e6f4b)))
(k 8 13 0xb7cb555146828974d981b0c7c495adac8c96e8cd18a5c59359aad3cb1a02324a32fcee28c5fac6ab638809225caac48a02870bf51956c7b3843abcbf28c53aac648c9acda43154e24d92dda7d0c29d925557e58c16b396099225ec7658282aeaa25aa7a1d96ce1732d1725fd54b48bfaa8892fe5aab0b59691bb4dc48f89d60c16b33f1464d98a5beaa29ea35e98526c5596a2ae9f210bdc8955a7c966a4358521ac2a24bf2baaa90d556e23149d828c109bd589b2fc92b06d25ca9c9755d3c46ee215ecd304b6afd0e63dbeb22cf015545b55b809092d6aa0ab52c0555b3afe9b4b))
(br 179
(k 8 14 0x96ad244855ae56b3f1694898faad3c3644dad54faaa02314ab0994dad5234b1433175b151c5936c99689b21264a460a4cc2fe678b31f4faad9458716b1969a1955a78c94b4b094f8dd553229e2d418a91aea66d22e65ac92366c8c996d572a4552113d4892564da4525932d1115aa9f55b8818e55da522c913d558a7a449b6482ad6b3fb1b060b5920258d56515555e8bda58c0e3d892fd0119ac92fa2af1e80d3e4a6845154e558ab5ba0c5b99a304b929c305565cadd233f11f6c8455b33fc5a67710d9a7d5424448af6d25cb26c215d5ec543046c982aba7c96874116e53e229e91e13d2fc5fa1d4b4b0a166d060221215663afdb34b53eab4d)
(br 167
(br 83
(k 7 14 0x11b157014ac80a568720255a7c1575925f165c497b1ecc139beac39541492aaeb25a56344682272972b2ab95e3cca9721125ca73715956a51ad24acf64046ea97632832be58bda434b19a90cac56eb216acd2d2c9a0941156a8d669695f2d3e585250ab5ac44be941486c32b1724994743c7e1c58d912c73d5a5ba8293d33482cfc5157e66cae83a7)
(k 8 12 0xb91ba2756a831ec425ba2569b2564ad36a52573f609592b37d5caac5e99aa3092d8d2b219014ad4a2d492d2eaa52d014ae7ebf0bd5595e2374b18d3e56571506022d5059c8ab374505b34bb1a57cb0b94f6fa56c55d8c2ac55ae6c72ba093982e9ca29364995e2e5095184d697632b32b558ab16c5320d3e26aacde4acdf5334ac5860a5f561ace2c5597f63d99692c69ed0505d39392f4a329ab0afc3caaa264a3a590695a7c27b7d6e9914f68282e9c2ae22929415565620cab8de3f0e97))
(br 159
(k 8 14 0x554556c2405125fd64116bf57d6c66850db260a0d565f91157d2c4b43050f595785853d224bf43e1e9622b050b0917155f8c13655687b1a5c9caaa2ab4b2c359b7959bf8634b158451d6f2e2ab115855b1124b555b0dff0f59c58bfc1418a60a4466a8d33b090533482b1496b2513592b73d106aaafeadb0f4b578972fc8328a9328244ac28281b359b0a0e969e97eab126a28bf5cedc5157e82a7ba7b1adc33559ad8a0ab2ab055ae32d9ee9c17eabac8ab9ea96b7b1841a0a9ee9d5e62cbf139244a3156b5c3d2c5586eaae7aa593d5e99a5a53d5fd8d0ea7)
(k 8 13 0xa6b35593755510e519611365c84eabc2ad6e9bbe8ab2c68915f7bb0d672e2bc890a75b70a31f322d6fa9b2c615f7baad845558e182c79eac34d2e22bd9341c3d2ca6a82958991bc31d338f3164ca1d36b089761cb1cac5368a4153a53499099c3ea4b62dd2e9bdb83c94b412c39bd3d6c5aa3e157419585595fc32946097e82ece862b29b334a6afca0ab22ac9b5ca236306ce17037117ac88d95ad56962ab1b2c72b25a82a82505129588758d7e534b1a0b41c3d0c1830520b45418dba6d7f330c92aa9d2ae4a26d63556362ac182ab8897363a091125a9d1930d1b2554f6abac88326ca8ab2a0857aac994db2571172106d992a2363136c896b55c3d2d6e50c21cacccd3651afc58ab2a1aac58d5656595332a4a6aa0aacb88ab3693553533874dd2d8f6f))))))))))
(br 92
(br 85
(br 162
(k 8 13 0x4b495d2ca8cf4869675662b3923e4f5438d843cd49aa8f1f2a3238695911650567257599fa8c918ae11737af88b4fd3715b23a4ac62a27e538b3a3a6f23888a1a7b0946c958ada4a7b232574194b6458d47a095928c9a9632be92b19c8246831b2829b9419fc7e022aa53d55a389cac66f238889ed1c918afa1e3626d5f4b12ba592b51d06521673d2469fd545553648d3f27e7b2996b544de12969122252e29d47919414a4142a4cb6464b547aa92394d2c9f943273478fa1b5943847d2b9fc2562c90b7456564348a91545a9c2bc8b9ca1a4e623379188ad0c32501afa833f13f53c8e524fd291019fc4453c8e5abf)
(br 167
(k 8 16 0x13957c17f392b67e2b687414dcaf8a5ddd971fe8257d778585eea3412827f42d2e1925e9d4a09b351539592c458c466f1b2c6aa9879e8a8aa4ad326922fd51284c9a093751c3547d1d5515b4d62d56627aa955547a0858b666e9f05f6c993ae93da88aab64aad468291888505496cac4a0afc9b8a315abfa0d5428c59ac683478ac8c2aaa728d496ea7e8d949544a5b053f24648eba592a26095faee2c35582b29f4849496094718349aea8425db2519655fa96048d2ad9bad453fa0a73558889bb053f809090a32fe2251eb35528e5aeaf511b29babe48d51bc8a33655f4dd4349155b58974debf398acac6e94754ca3a6e9fb556a5189f0a79fa864debea3ce4a3cae2a3544bd044f54f538d8354d627d66b512ea3a8ca3860de4a195d045a4b5a0b26472d)
(br 172
(k 8 13 0x9cacb414f49a9925a4b39ca6c4fcc9a08b0cfc9ba96c19cc042be974fd359c8890895ab2682183391375a89b9c993418093d0d6b7cde231b282aa8aab64ea28f410d6a3cdcb1d5593609371f4a1555ba504a162c6c8c13656a57e73559f89bb04a0864d056b3f80cac095b0a1b4128e9b2c24dc6e7247cbf1435fce66a51d7d2862dd7f5f27e9c96e3668f5595c5426e8e1fcb59b85bcfcaa9465ad1c518aeb056b5f958a9cdd3e4f49ea7c374a32d67f2ba092b21695a6f61257550b59fad33d9c8b08b55869227f61a0c7cb4c6d932d15f52d12272bf9f83f94a790916a952894f48091252afe6e25a8926cb4961a5dac96a7eb4d1c96ad26092d449469ed4e3e0f657b0b372a64dcaed2d2d6a9014ad4b3f88939136bbd2c9ecb6364e5554b62b29)
(k 8 15 0x12d23e43caca0a72256a396d2cb294b3d28e554a3a84ca26d2b9a84495ca73a89595a44ca427cad94da451d11aaa52914388d5049fd5465122244e650d3e7527e9a8aaa6a4932846a824fd8c7316c9babcea6b0a3da67e9a947aa955244ea1d49495b6952a1e7ac127a27e5b95353cd4a3cac9a94a54d855deab29a593d15a8dcd4af8a36e9822ab639fcac27f2b51a7b29a08ad4445711f4ae8e88a2c97129a99692568f4b11eaa92b94894dbe8ea9cf44f52a2369f9aac66ed92720d9469636f5ac50edf351372debf4113f43c2e5657ca08fe51ce501969392d250e6a50e2a52915449392b5152967e8d09fa86ad8a8ad4ad4b4194afc9692da584ded258cd495a3e96a552e2c44ae8294929b4d2e7ec9))))
(br 69
(br 162
(br 67
(k 7 11 0x2368fb7415c58d24dd2854e28547232566e84bc465ad52528a91b4fe5a919294b52346b34a388fd1dba12f538651ed6e479f90d47cd54b88fa932d4a646c9222869434ae2a4ae1613a6d21a4ae169715a2b61a95c565e4a5412731128456c3494a1ac912b8aac646bf)
(k 8 13 0x9fa8ec92fc58c8c376965f8b14b85fa34b191c2c4b5ba46d236492d5b8772465795e1615b5fc5464c6c64cb42bcee2c52e2bc2ca35f28e19c968af91a9d1a51c3354796c8d9248c29d1a58cbc8aadd7e18a5b92c9b2bc91a5e13795c54af4f9ac42e5e5bafd2e25b47084a9dba5f8b12fd2f0b1b2968972fe2323b885ba171b17f2f2232d17e2fd1b9b886d2e8f23af98c3999a1b435b54cd96896a5f3f0cd57c8d92096cae16891115bc544dcc7235f9d44b8cd25c97b245062abf5b89589b96a84c925e974f82bd3f3d12b6ab34a315f4bafe4729))
(br 172
(k 8 12 0x12b255692564ae5a970d99ba5a959018689cd0cadcae2abf11f8690d23f2da0821d2339097bbc7c1ed231b94b244a50d6489e9371f4ad0f4723e2365a5f84492f296488a9155392b3fafc25d3d9ca8f2d2364bb250e46c95a8453a5c53b24f72f256af91f4adba5048dc359227288cbca0cad7e2832b18a5a52e5fce4a4b265b0b2221b2799492b0a8c4653375095728e5562b2b6e89cc342751225e37296490b4bc3749795a1c8a9fd6928e5a9f)
(k 8 12 0x192af0b65f8af9fa9c4d8735395e970a1578bf3b84acda9904936abd2e4b132369225395c28f4b25d5e284973265e7b2d2256c512b3cb652d4b92b2524325ea706d4cc2d7e2bc579ec96aae2d94136a5d92b711a2b6d2488dd6c880cb52b12d9fa8695adc8594e3f9b2b4cbd7e23eaaa57410ee959ec9704dd967296a5295d1c29d0db28954bcbd928727a3c9464389d9687921cb498b2d4688725e58b149bb652e4d52942cb12522666e96cbd421ec56a569764a7c8093e3f84cc2c871376090e455329f50822a9b1cd6e43cad7e4ad47043a9ce24ccfd920f6257159ba7c9f89160a1c4ac8d94c8c85843cae2a91afc8fa1248e52c9b694146d1f043d05421496ccad7f1512364cb4a0c06c6cd)))
(br 77
(br 67
(k 8 13 0x4b535ad8b59591599d7c6088fa7288a365a455115a8a16ed1c45542648fe456672f222609093c896c44444ea892ce59e9ec15a8790ea2653f15508ad15a3cd55354b4aa9432b6ec2c3362a5648915a4fc556a6492b25a95d1d2f6e98c25b33161446aa5083a8c22dd546b155586829ce1ebe2d4a7a7cae164252907faa8354ce6b29d82555bb1122214e9998c2caab0b9c8af9aca127294d56571507957c81306724e5458890994c365ebf2be95a664b63e454c70f636911426927f16a968d52d4da426931f23e53cb52b62b339788d1fc6b2851f21a50a3e2851f25c049ca2a2a35f959420bb012be84ce65a5923e6eab61697)
(br 79
(k 7 13 0x8aa8450b753312d8d90b2172b2b333ab9dc4ce5ab726a265119785ab045396f1b9692d326524cc516524ce5aa112d0f32f88b74c90fd2c4556e4354e2bf1599888a2a3369e84a6464ca65e19a9919a1fe5e96993292587519a998592d2245ac548690da3b74c65b12b4b6222228a9e5b2668cd1fd3202662acd0ff2f8490daca84c99488ab749958894a9ea2c566622a2569136622dd115294eab5324c737)
(br 91
(k 8 12 0x22abf08d96d8c5562a406d2254d92531f25660cb52e25592455351613a92b948b19bb64c95082528ad06df372970b4bd7f0923e47e1a12b5b8893906dadc451f23e5d9486ccdd4225e56e53112ab152730d5f813b1f9cc34a59122752f2964845652888c150d1c545414ceb6b4b2450511ada2b2b16623e9aca55faa9699ece65b590c618cba174cd25e5a2562c66ed950886a2458a5d9225297257152257f45)
(k 8 12 0x25a891ba4362a8d2965fa94374c92fe1213c8f17e5faca64326a26684ca72294993acbca7cad7e22a8d11246a64b6a702da34995a896d7d2f21aa76e94b529dc446562ab2b55d1f59c4e2565aa5a5947e5e47d51267671620fb890d12264d9c4052b529155899351afa5c5f92d435922b26edc419a6b2791f5f21a6e9d51a08f3a94b25ebf3fd64374b64bd7f094c88d11ea89435f2aeb392d59c4adba4b5153cd46be4ac6b12d3c9651f21a1e6a35f9798d2e16c2ea5c3252eaf3b92c4b51a47ca4a8b2d64896ddcee47c3351a47d932d538c9122648aad3e56634b8509ba64a6464ca4192c7338dd324ee1f1111d488a723acb51a2aa994a592132dd28567370c180a56234c994a5e5e7b))))
(br 89
(k 8 16 0x4bcb11422c52e6703296aaa94ba3a64962bf471332f4cc9ba675b8a9470bd25ab7119689b92d97a5c848caa1948bd29ca084c97b6351c9b5b17a53dac94b342725dd3788aa2972857a284ea94d16466b14f25a567373751c4e547a2947a7c8eb648c32a7a4492c4b62291d3e965b13d5069e9792f0ff239b9374b4224d6994a52f1b11b3986550896d1447d299ba5b4b0738fc6d2eb725a18e53a8c51e2ab1516460a251c8e9113e7517ba3a72555394f6b24e612999792313f4925e51646a3cdc96915514a51095ed05372836b111a5a375597860c46474f123a792f213473a91125f094f995422023acb4968cad55ba3348dcb652139a7a12dd1018dcb5332f094b34ea4452948c8d1a7b)
(br 145
(k 7 12 0x10f2b2fc10f493ca7e27c2de9f9a8c7aaa8f518689f4fc43862a654e6389ed2d22296974fd541ba50cb6b7471b23555529e9658853d2cb13e84bcb58a2c443cb49d50cae234f29213f518684b52e9f09d2bd2da598f5529650d1e225452d4fc95afc3ba5643a865217e9d14ea3abe7345)
(br 150
(k 7 9 0x29e4f612dd2d484a9e5ad544397e21d6b3915ba28c5284bf53d3229e53d8a972fd4b0114e2b35f4b8286135f2be974382235fa7a1e8e5048712e508979cd644bd156f2b151a390e445155a8d525229f2b88b152e9f)
(k 8 12 0x27a52932132913d93d1234715a48cbd0f0910e4c887af87d4b87b17a878fcac27eb257c58d64f22c4879f85ce8f2f1474bd324fcae1229f2b17a4ea6429e5617a7ba3a1c51e6697a569f9cc544e915ac94f21e8e9c9594e443d1d2242c8ad644f4d73910f474f84fe2d5914e438c5b64d5aa9f425e974f9514884ba7e72c595c4411588cbcf64384bcee7b07797a6a873a9112644b862d3e5e7b13a516128795886a52d50caa7d1c97a3e21c7b94a4494c044269e6e8872127353e7f2ba0a84a7a029c8aa8a5a0ab44a9023ace62a0d6971414bc264a584a2b5f4b92e564548aa8b39253012124ce7e8acad6ebf097318ea257114e532256975291f4ac4063e4465747256364958eb593c93b2f4395925ca509d53e232b15e4ec553eb5)))))))
(br 102
(br 128
(br 148
(k 8 11 0x3e936c9064a7d820fe3ea7d428508d2a6c223495926a1aeb144acb75f94d50a944d87b29526234bf5b957166235836132b3d4fd5421e369589fa9a8e56d6128e9b2564d9135f555924bc97c857e325532dc449675d4251ba0db4a584da4ea629687a3820d12c95b95f4b4a5b54579a74d908d32a6a105ba6eb657e7ec98dd144aca54853e4ad372bcb3112908af43d1c53d4da613e9288fa256e57c47d6f4757a6c49696aaa9d92089a68895bc857f59)
(br 166
(k 8 14 0x1331493ea248fd4d4723e790fa2c4af3063f815549f941b589d5143da8b6997921a391f2962a48fa25071ba9a9c3d912224c7538499b49092146d37a79ed529525a167415166e28b379297755e423144da9c8fa4ab114f92a7ea60c53568650d0f21a3b4c538b1a08529ec9b28c2c4f6a7978106774be6e54d4f1b0ee29ea685c943168a6aaae55cef214f8a7b144dac44f8ca2cd12a795c39a9d26106a7163410964d946858f72f1124d8c5a7a4ca2077538d546d3ec10831ee1634ca33292529512af1256990b1472fa0ac50ea12b2564a798ea9af25beb2792a42954289929330a13154b4b2dc287024ad4b3554552cbe42bf)
(br 67
(k 7 12 0x116afafa34998a2d7c41cce4a57e56bf1524b67e4b512b523e5094347ed228b2d4aeb629e7e56d2d49496a4a8942d3e24b551134304a9bc835288da6695a0c6f44c7d6f4117e16ac7909458f889136b51212cafc24d7ea15292508353c6e7e27cbf09f5097e8b2364ea6d832f25a254515135b304a5908a515e8b20c3050651cac25a95a9745538a5d155e6394b4b5468916a36a92294c141a6e3f47)
(k 8 13 0x9692da5b0429e573f24a54e5aa5a2444a1341136a08c116ab0a245a89b64ade43471474be424bd0b0e6a5a6c2d65b638f826cde28e96b52fd4a23ea9adc53c2c5f96b2f51e7e29d2f51d822fd2129696b053f2d242e7f410a53064347b898c4d943a086492d5acbcaa91e1677742d53b8d063655547146b1d4c5e68ea9d145b8b79f94a2dd67418f85fa5a112b5327072f16a23d82528b729f71add1e427515b4d82d4c12ce5f2d256968af2de7e2854a5644f96e8d59d063627cb715e5f9820c541926bf52c2e4a0935fa5aa52ae63a2426d8e9b89ba7cb725a8da4c5ba2cb49429b5289f09f39a2c50a6d8222c7312699a6d672f1365644d906a5224a2acd3e2bc9b5bd1e435f))))
(br 164
(br 100
(k 8 11 0x13317b9b95353d1499882a9e8b2d266a2ca42464ad06a7438a749c7c4f985ae8f61a69a23487574b5d369e1074f4289ba9f2382894c8e8b2125ea98b741545948b741438ad4a3aa7635165a0e2a717e5154f2d0c7ae8af2fe66a2ca64648d4d18eb2a149ba53052d5592ce8296a57d059b98f4f042a86474590a2454e0a53e5e14221e5f216095f252aacbd632574fa6a7e112af2fcc714ba79291c4b1a2a9e4725)
(k 8 14 0x2f691a82c112392b650908ab6646455255bd8c509123d94e123a79ed661b36345882adca6ad2b6aa64a521bdcbd3615ea7c84455832314f9089494653a250e5bdac484b1c7d1220ab712990cbef69b41d1c116b74ccb0a6e2b6bc9129bac933354aecde9f47908b59ac94887578afb0a2c51d5394a12b1826d8329bdcdc6095ea7826e6ec1a9ccc30652968968ce5ba6e6e505054b666898a9372526514552c3ddce434f2521326c9ee9e2ce7a7d314908c1266a9516526ca264648c91a2c9b246aaac74b92a7c44844c85425896a534b5ab85ac548ad854d9b88a8832bab75f5b921424a329c10ed32d5122425899c999415896a8750a6c1216aa6450642875097fbc98b4fa382654229f4729d82504d3a6c8484a9a60c7e5e14e54ca49b8c7afc844a50f451256cd8c1f71627c9921d424dcc762d3e472b))
(br 158
(k 7 10 0x1795642ce4763122b4dc444a672d2c6a097ed918ea5a561271f6982654a9b5fc2469a4642c6093218b4f54c8c48e6e26f23a28a2a9c91cde9e9fb8860d0485a476d24745958d315e6c8d311a69abd534512d4696a69d3e8f211121f552565822bcb315e29d0e8310e578b31f51aa9166235534591813ec13995ec515f4dd3e26c8714590abe8e1369f95a25a64bd235557f29)
(br 146
(br 148
(k 7 11 0xbf16e97a6c919825ec97a6eaa911125c6c2459618d9054bc2bd059bccd1b4da7c48d3e5794e27e97d85164dd3347d36c92be27d3f57e472b12b5f84fa249b2fd2b548afcfc63848a834b2573f53c8d9345286a5a6e41537256224a98288964adebe112c99791b2dc285152def755182c92965dcaf44ac24bd374da7ea759)
(k 8 13 0xa12fc958a721c438c95eddeaa57c296bdaada463a56a3a78b31661f4a11ae54a5da450d4ec723137509155fd64147555e8aaaf489539662cc42d2b554ad7e24d4d21d4214e50d26bd17b1f0a7c6ea63c8f74d28a8fcfc29e3e13554ce2a71535395295aa84d53e53af42f48144a1d43236496106b47d3653b24a99535499229ca9a792b325571535396691ac9c4204d5548a72488da9d922ccb1a3d3e11f7b9585eda47711f5348a245a49143aae2f66e50d37a984fcde5e46e163244192264ae36991a85834114f18e9be5c53d4e5656e21c40d853797b054d64826d8f5f5043d8a731d0f2f0c92fd0e183595e536b7958a7151a2d5ca18a93265608ba1a1eee58495b5469d16ae4d44dc166f5f20ab714360829d0ea195cbd3f21))
(br 98
(k 8 12 0x1fcc71435551d2b237350a7c8e6e29b4508fb0a8b7123629aa9a2ae34f2be9a94f91cdd3e58427ca531eee57d649bd1434e8ab58b313f23ada174fa394d48c448a3b055b8494d26e96b05094c9cc48d4d4f9232fc25b45a39239ba7d0631d474f95c842bc84d842a77748ec3374f850a3e91db415d9ba475bbb8a5a869f2dd5f61a38c11831f2fc1779ba7d822f6c1536b361aa94d48c4bd6e56d4d29b374f89f28545919ce5729)
(br 170
(k 7 13 0xbf05fa1db282d0412643c7d365f83dcbc5ea2a9f0bd9b97e2354e51c8e5647d2ba292b47c4da571bacca48fa5a4da564992d13b2b85814aa6abea9a6c59a2a574cb619bca43fcb40ca52ca55760cad3f0917eab8c1d854d9184da4e6e46d7517b612c29beac8d54ec623699a564ad06b5256bfaca5a16e598b79bcd442ec227d432d26e2865a284c9536831f0a918ebf8593e4553f5bcae1295)
(k 8 14 0x10b5ec97a2494c8c4b613631299185ea9ca0abe1615e51a249b43d1cb3894a4d4e12146e529f60a7e4b42be42acca5122cd1b54d0bb88a0cb53509f13f0b8acbec62828922a84a7c909292528943d6c5ae0a456830ba3d0c4fc48d12c141464cb6825acb5d1d1b4b6124cc60c7b9791b9197f26882cbd35b5b2491ad771246ad92fb5d1e434f166949292ccf620cbf25219329579ee462f4b12fc8d9368312959a45262b7472651b48c978c19a8b328f5b1360a424b89b284a6484af62a36521416479717a51d3648ec68f25e5c4b32be2a2ccbd2be4654c6cd6d4b04db060ac984890c1535acca53f370ae29cf6216bf212a313f949094a65e85a9c84a5246909518b52128ab4d37474394318291a1ca6ab29909990c5453a6f2d12d8ac24354b8c5535609355eca53f2b)))))))
(br 87
(br 162
(br 100
(br 144
(k 7 13 0x29e48d7cb0c144dd4f52d8b355ad292be50ed660e8f4d20a9aad64de8edd29ea498b9bc8c5b92956caba392929ea751e477f0911ed5b8595b5b96b5250d29ea74de46772525ac23e9752d6ea3ca6b626f3551dba1d529252870a1a7a9c86d1c8dcde468d)
(k 8 17 0x24b5f29d5b26a9695f92ddd4728f232ee9b929a3a7c42d36375125848fa268e9baac2a4971779fa9cbdcde922aab0cfc2ad42a1885cfcbbc8ec3498f825ca79191349969552a691d265305045a9e469a9254167284909a8a0214f2347d09508a79ec6522436a12dd308891121eccaa12b4965dc3e86550912ab07b44adc52cab8fd1c56a9723b482b69622d4f23106b73b848d064b11fa3949919eca394791a2d1a8710512e43cb53950443a1649916a72b655cde4626eab13755d2c2f541136215274f4bc2e4a055cfe932394afc50602236a6d050513f4e58b098f89c98b9f94e9bd26462ac55c2c0cb41489492fd0a631759195614f418dcfe4ab1))
(br 95
(k 6 12 0x2735b1074b10d549628b54c96880da55ba59254ce9e4b67e26a4065b3f538a94e5210bd419162a48b3b8ae4b480c948b43d2c5c53990d0c96cfeef0b2aa2c67280943b39212437b48e6eab)
(br 94
(k 7 12 0x43a7b1b2c2585399e94142d5b1f27b2902ae8e85c7d29489022dadda0a244f9399e89ea4a89129aa923a5946c548c4415b0521cb0cf63e5065a2253d10b27c34eaa5d9eb16222b43165b3d94aa49e891cdc91cf44fc9622b1)
(k 8 14 0xb12b428e5228cb1889414b53790a8485a8e273418d84dac4a4a8642292a188ad452e8e12390cdc52e4291d1d3e22443a844489f50c444fd564868f015ab4c51e462463bddd37253474f842d264f86ea7e12911234993e1a7552ea121264fa4652a99e8b5525292169495a3768e8916a57e72948a3cdcdd8484a49bce5272307b6989e8d09344ad62291147147919ec948d69f2dd0656491ca516a114a296164dd2929add32ea4cb53e42c9bc8d26a990841c8c28f2d84a2448cf61132d5ba854648d4742490a4b011215a9a651d0128d7c48d59908b52034916b59888dd48e724de126328e51e224de022434f9cd3562c5))))
(br 167
(br 145
(k 8 14 0x13f4d4a5cb53314b2fad4a58a94b537aa92d4fa8e4dc55697694889951ca58c52cd472f67a2ae6e9f0f2448d5a489f21d428306aa1a59d767a915a896d5496d1d471117a2f68e2a6aa2d4bf31ab8aef4b1124dd7e50aac5e86b9e97eb36094b1772c52325156a5cb5934110d286de4f4fa4dd8a2369be2561265a626a6b34c7b0ea9327b7114b96a6b770ce285526998b374f97718a544a160ac26ac2c306829bc6d5a4d54106ab166aa0ddca0a9c6e95b371a62df375589729cc1ade37c0855ddd41b5a845696152d1b629952eb6950941b5d459228561314c935462a8c1f43c94aa1609a612d3e941c0a8592ab07b598b0a6e7b69d6e8f21)
(br 163
(k 7 13 0xc14cc2ba1acb3339ee6eb583d9d43e9594ca86b61370d2c2c511a52d0427d4244936c98583597b354f6c1324d3438a094116f436825662adda1888a84a59bb04d32829b90d4d90d50dbac955c841eca1446432d)
(br 169
(k 7 10 0x56522c14cc42cab60967a48b4aad3f8889f93f58a1691082aaa9bb4cccafa8642c9b4f956c19cc944cd3e0b588cdd5627311adcb450464cb5264954116a53cf72e42462862ce64ab119262aaa5064a5065b59bb85aa5b112aecf1b)
(br 133
(k 8 15 0x62892a257e649364b1927b282272bf30460ab74b90829556c10ab5f8ab60d0e4a0c115aa5afe43390c15f855b0490afe872524292cd6ee8726615a49a02b58d8d52be8dea49aa864217590a675f44446d3360e1462891648a0b264246c1230d31a6cab60864a44bd1434154a236909b5fc564a4e49cb55612acc695643642c2c953fc3890b24325562ac835a8b5908bd3249b2ac829575992d2ca5cfc1929192a4335bba5c4e4bbd0d61908306829ac349d2ee4ed0e4a28262ad4546722d34192b2636a7)
(k 7 15 0x4cc4858a59a864de666b0919293990849c86f62a250c8490cb6b699a6c4e4485272dad83aaa288921e9a4c1e4a549d6e6f1b2cea6893969552966b1254da5e82455671ba6497e93a18b52c58b163405553584b8a149497bb925285828a9ae824866bab17e6a922809924ba4c5064a90963c58a0c86f7839b880acf2106b24c979cc6ed6ab)))))
(br 81
(k 5 9 0x4f5398f8a5d0d1f28427c7b5ba265223d2916ea196b14bf)
(br 72
(k 8 15 0x14241844936a15b93d15a9ed06164f48b52c971361ad67374f841652a123c20286c84b14786b5099425c1f63e90d1ca3aa73747cf451c9735a6c9087542947253534dd432533d8290d8aa2556c1153698698ab34e3f4720b399e90b5689e893a98287419eaae8f1f6eaf411b2945a161663d9434590535ca434e861175f2c29ed1e6f214f94347cdd1538fc1446c3596f21afaa73749b14374a1a08c52866a51c21dba50d063e2824f83d93f618287743a84b0b165212ec509fa1a6e868949eeb64ba84a0b7642c9)
(br 144
(k 8 12 0x2825f98aad26aa0a86c92361ad0b10f77a191b16244a2c18c975691b1ad064db0437686584dda8b266e9f296406865f91f1826ed0d924b9012fca0a6ac99baac2253e27d360ee4da849bab592192435074b2db4314b9489ac6ebf3762adc47a869ea92829371d505295355084166e9f6e8892536129a8f16ea6a6c4f4ea82b755615b37698434f645adc52c226b35b9ba7d8a5a50d2d36126e8688531565b0d6d4d26e55b759347)
(br 54
(k 8 13 0x16f4313d9490521a8710e678f9a61598fa248fa6edd5e8b096f1f1425ad6f2962d1c27d8a1539b96e2350e832b29f60d545f894afd0e5892962c0486a6e96855cb4b2d063e54c43a0b610d63d96e772fe52c90bd8a895202b18d9412aa6e98b4718ac908b4e58a9520a5e8a399592878f9552aac921a8726ebf94e349b855d1c2c5565bd0454d8254d37504b1a3cf41553ab0556554c564ce63e04dac2a1c15429f136b717750e8e52d3d2fe6eab20a3eaf42c3052fd42c903dc153d9b9261067b5bb16537b)
(k 7 12 0x44541162acd7c5bab22b6869e95f9bcd415ac12cac9a08a53169215555d4ca5957479b8a09622ad83479ec7c3e94a5e8a162882d84bf64935414a51054fb14bd20ac91e8bf089a1c171a4d5050ada5a6a82b24bf1055b93ec5ae8bd112c51355098a51d6d61602c942ca4584a3ab35385ab64f5562ac4fd6e5256e232d)))))))
(br 132
(br 67
(br 91
(k 8 12 0x14344ab447d5b054b44488996a828289586141d2c2760244cb5054d8a3ca480a2448a432b0ea48489415524b5014acee830855593a9b50b0427aad15b431830da0860cf60a96886d1d2b50af44ea1a3988b16b94aae7e2b55528b39a5850652ab21a3982a51b294b55683252a2ce68628b3f2aa9d25e34f459fa9e56bf09ba3969a1826d3a4bd4f358692b2ad475043d91aa0ca446a8355508854344d8d2a0a84504bf1dd2a6d0b7a3ec29294bec30da589526c94d868e7ba681372f4ad071f21a8fa4d2e0e656d841067ba2c05552aa4a91fa2c340932fab529868a723693a19594e4772b63f7758e7ec9)
(br 163
(br 100
(k 7 12 0x48490d84690ab26e3e95a436524218e55c7ec24d8dd959ecb113a25690a0d5617c6510d194be7b1ba9fd04b127d4256c6cb04dd4d984b0880aad0d58686969012849b182ad9488331cb0890a0b612b506ab26e3f6927e22dba2b445b753e1bb2b2b58e374c7275368d)
(br 94
(k 7 12 0x2749693a7b15b2b15228b3d82942a721a5460a515429f15a50d0d0ad48883a0c7d2d28b2b6e90d47d2d4ad42a313d0ad20b614f683439493d9683a929b0a7a2834356dd42243ea9b3d2b4be2c29e994ea224ad50a0e3e27b3f11f285434f54a47e7edd95aac28b2bb09299e850ca46e9618acad56d3)
(k 8 12 0xa123c94a564155a8b20a3aa424ad4a56895ca50d50a0c9e9320d5115094b8294b4ada6374a134d16a709f57cb7a0e524a50d4093a284d347a6c959494f6424b4a488f296872124248542a1888a46aa5ecb14869f2bb78a4cfd5513d48cac4ad1f21b089ca829ec7c5054b218693d1129e94d4d94d142a0a0b6b5ed071f296a0cac5648bb4a9a23c8930d0e52ab028b214ad068d54847e56835694a0a956a8c2533d47d5256a0e0a294c1968aca42a2854d55362b35550e9f2b0b4a1b214a6864549b8fd044f5298fc14be8a56ecb556c7)))
(br 85
(br 175
(k 7 15 0x90cac3e962d1a86b492b2825f9934390dbc9ea6a47b0a6ea2a5559753e362c2aad04c9ad28aca4c09ce8625741234b19f9ac4f442afcc9236b1a1a4c9685b9589ea958227ab7ac32b5ec2c5690b4d8952b495a7a7d4357a26d929727253e964b5299f85fca490c6c242ad2fe976f24296c2e87770b15667222a6b13985a527d216575515950bc28918ad565614b212533d10b1d88d359d494e4e86c7)
(k 8 14 0x1938731e4217e56d5501242226d249e1cc794d0c2feaa90941282b2d558f2b27a65e7231c1236920d8f21a1955282aab1e574f1424e5924e57a27b8537494a5f2e414aa95a9cd04b12e29c962bd3249497a194ad64ddc569a941a9a94b1e863246eaf42b67ac114160ca6571f0b0d66365856917a64c163e324a5ab4a1afe522b3414146b15a3767295af456505b095a95b2450652bfc3cfca791e25b014f54a3745095a889359ea44d923e48a03699f92b25a8fa56a1146ad2c6a792b9fcf57a25a90890a0d2bc3d0c4f5019095595d3c516573f5f95547cc392158d2bb7d0d8f0b))
(br 79
(k 7 10 0x14f16f4192152d5bbbd0c47936485064bcac8d8a1a7adf0b09d2ca8620329508dd14aa186cbc4787d21a952865e46d2b25a50c2c86a8a36cbd0623d46bd136a7883252569bb77a18a1374979594516180c6c56a03290ad2f4ca4ac365ec9)
(k 8 15 0x15258ce5010dd53cac25d1545ab4508832564a4868b5f8959ad1f4d89111f18e363d8a195a0c9b2c4406522861aa553b04284ca95a8a2561a41456a028594854962a1698274f64da0d2b09b6e93525305608f76903da0e7e8d53b24508b1256a1358b1324f628441c6d2632486ce4515074b4ad7e13d5489da28751533d36a0d4e4e4a2cad46bd1528d86b20a4a8954990529a958faa4549925054950d6332656ad418895ad2b518bf0a5869fc6b47c6491f1fd5b670dd569d4548c91fd5b514db1c126a15694a4049b588ad202b1136a51064d890ab52761409114d52d14f2b4e8b12a4151afd555256a6c122dd5494323f0556a8d8e1158d94aa713a53a2c15aa5638812754e9b6089d0daa2a9c5f94e9314595a7a145a0c7d2b23f055692b50a8d7b0b)))))
(br 77
(br 95
(k 7 11 0xa52a480a8450a34b1202434a123464d04b1b791549adc4688d5458e5bcac1f96e2929c8aba8b1ebe2849d2a2a7a792da5c2c1949d338b1324a52c253a0453a740fb5f59c96266a2c78582954e7314953a169d5b901325272f)
(br 100
(k 8 12 0x12b1f482c7c82d85551219a894cbd2142c04aaa6b0d1214a50a1332f4866a25f292532182a84909358693521442c15421dd691e52923e2cb1f808b150894cbc9586d4c9ca428685661a99c1929bd88690d4cd869747a68b127cba94b4cc2c4cd1eb67b26e126a79785483eeb479a7cbc8295627e5e27c86aae8f379094f9692f14e559f456617550eea195b7455d1b8590b5b81531ba6a0a286527b216b79782b6570b26eb72aa4ace6504b1359214b52b85aaebe0a929cf72f1294165e85add0697)
(br 96
(k 8 14 0x4f54b444b154c908f647a574726e8f8809067b54d6327b2b159468c23d88d1847b1bcde8e5f08f9a94a25b4782a84143212c6de23eab4b4b1a98428faa6aac4a55652a6b212c40f6a0cdd4305a3adc9682b417d5653052c288911afc8542459055b8a1163372dc284ba29cd658d1e56163538da7c23e7a13d2f96eab286820b755cf5394d6960ad9ec7e0a23ea3c845a55320ac7a39538fcf54b96c2c8a8814553220456b1e0a414c614296a0ab70c64c88b20aa13288b40a7f2e0f64fb4cb489ea358f2d14305c084ad0150a64a3a56b71429f12b5095b1509f56c165234c5ba85052c54b2f)
(k 7 10 0x16247895242b14fcdc8da8e2c4f628a948e7474f92f2f1535055626495a942569954c2c1533997a4c969218d851e7b5528e7d95aadba23c22a5b4cc148f84ba460ab723e4847d468951e49ea42914068213d95a37551f51f85aad5ac7))))
(br 167
(br 85
(k 7 12 0x3045193718e9ba0d5fb6ab549162a28283435ed4d4e1f58e295592c66f1b2a259a1a50d5114e4be355a245924368e5350b40469d1e7a50e6a1e44358e28582a50f231d4b5f9bc84a089731eaa12f41556162b4bd324235114b93544707370d658c6bc1b1ebe50c6ee4c518b19b9a715a3cac6097a6498963a8637463c565627d552858b11563d0c485826ecacb29f4638954ba96be286c730460c46a72d)
(br 73
(k 7 13 0x1e5babd314d33250116388a2a25cd33ddac6392e0f256a5cc74894a25c4ba9ce6324a519269a9e9a284b18912b5395e98add14ec910664a72d34cc6c63a2aa18c94b515ad8546c6dd3244196b4bb4c22337628588f29764a7e375f09bad72f3d8ad34c1e69ac917a29d8e1e4b159d923242452ebd69ce637530dd97a6a6289ca9c25d4f216489ac54a6a0264a87212229a87d90a0497a757f0b)
(k 8 13 0xd311b2267295882a0482a859220a86b1cbd18ec54c8c120a46b142667295af4a991ac93e94aa725620d6b0916ece52b5e8dd5ac9cd2d2b62a8ca2a42acb022f49bb14d3528c531cbd18e515537334ed66042e6992f5ba69dac8d8bd54696a79cacc4154a585454ad050a2c468e9aa56a15e85ed150562846cbcb0a8b2113aa2cad9218a5e8fa2055a5494b4512b52a757e14b450972968a4eafc51d39a293a9a94512f5f28b4195af5470b29628f2152ca9d6cf628f615145ec56562b7534be365f47520aa11421d482a8482284d6732942255a5092d3592a82b144b91ba68a1828c1256dd25ce61ec1ed4edd20a4150b56a5cfac929695a361427d8589aa570b2a69ea232f5390d445354b52ba390d2b429622c511b39a1aa19baf50612273434829394ba6a958a996af54629653d8cb587b53ce44de42b58a5add1d669f)))
(br 177
(br 149
(k 7 13 0xdd5943996f6f0accf5bb5714596aaaa0cfc9f92e2549fafd6e8314e17eab5baae8b09e97f57aaa836b09a8dd4fe83370a09d46ed44d6327062f44ab2616970a8a553d6e852d253d12b114d70ac75586ca751b13d5e962a0a6b3726a192ab85d5d3e4553f27e8adbd6f5f14e29d6e4dcb729d3e27da627d5729c64add172f)
(br 150
(k 6 10 0x9e916a728aa58b318a64a9d172f14e97aa69329628aa745adc51696b08b4b04c744854d8ec19eaac9793ec28ab0bd44a7dbaaaac215b5e9534531e7b1106ed857a2c2bd3f89b8ab26e9fb0af6d315)
(k 8 13 0x2fc6097f6d28e4dd7e55d834917eb09430bd2ce8e5bd86d634ca8cdc5f9829bd842b57e60c35162c34b041966c7b59173d88cbca0ace29b01b08a7126b39e8a9a4ca1aacc99c94156d435553d9a8aad04aacd4c196117a31ab52660c63a4d4b2f0892de49ab53e24d1529450a256e282ad564b155d7e6f1b09cb248b538b15dd611634954c5897a1634564cfc4a962a5860d2e162b69b3929a0c760d944fd22b1a385a52258b1c14b4b8dac2c18586098e83a9cf55631c53a729ec2c55a6e2c2bd31e7b53498ab292a3cdc584ad64ce463a6e5842360ac155cf56e2f4d34148098c6298e5ea0a41562a50c9868dd52d34b08abb4f02b5ce46e8dd85905458ddb5cf65f1f)))
(br 57
(br 217
(br 69
(k 7 13 0x9564a5c90a0a414d615b21415924ad1b62a7c31490ab66e484bf242a70ad5fa4e8608e2352dc59218ddbc8895c2b57e1da4ebeb729a908ad2aea2983413261a534a0a9ab4d5d739b9ab29e864844cb1462a8480a6ec98d84fe5d8329e572f25a90853acf064149494b210ad90a9ac9a1864cfe574717746c90dbe865851b9e905629431ba9fcad930b)
(br 91
(k 7 14 0x4f52d282afaa617e59d0553d5856a7b41908bf4f65b430ad82a7a5ed4d50c46943a0d7d7e11abf4f65a0f252a3456a7b4190cdc5087928d123067a56c7c2831f485423b8c5405124bd2156905156c19ec2c2ad665391f4dd42156b39e8828a127b049eb64c5449ec2253d60850b0497b166e2b5931b1415397e1222fe8b3f033afa5d072b)
(br 80
(k 7 11 0x10128f1f13f370771ac4065ea7498bd1ad531672f4fc6c4bc5165e834fcac9fa562f47948410c6b25657a091abf9b847e0aa720b37a985296182b04bd29a4167ec9a3aac9592b9f95a27c29d4382aad822429aa4c25d069f28d8a28f1f4ad7b0b)
(br 190
(k 6 10 0x9ba9a9931460a033d1669fc6d2b13e4ac832b44693795a7ebf55d7c628c531e3e18f1f5582b63e9e992629e6375313d17a62c7d2bab91fa99052f4c13267f0b)
(br 58
(k 8 15 0x1833d2424855a3067aab13e55cac283439598a56911aaa1a27c999e92b242ad0ad82ab3554f7825920a3050290895242ad958ab27c4e5556ea467b7925a34d225693d05746a5b2160895a9c9092a60ab5930109bb658e4849ec15822833d5e863d4d261825ed0451cb50585a242253d377535745e99280d865e47c5d6c3212874d15b154fc3260a3067b5327a324c11834390d7d565855d25e4ad4c48490a552f5f8d89f89ed06beab18a485829f9589eb74505ba56b1c50d3d8292141b046e92182b144855653b2617a90a2a0ab331c2da9e5e2cc9327e3627e5625a952035926f051833d17ba68aaab50d8a8c99fd1c2b86b4b92b63d7d561056098a64a9caa91fa9a5c95b1e17bf)
(k 7 12 0x1333940566405464f94f2f07b59864a9d263253f1b083529214bc834fcac9084cab60a0dabd2aa52a0ac19e92b28c80a5640687211419b97a295833daf86d26464982834f6a6ab20220a0a20ac19e8c927a82b050615721415262646ea0ac527aa1af5470b))))))
(br 197
(br 169
(k 5 9 0x9fc7c2f48fb1d475b13713760a860a519371833f9689fb745157a6394631d2aad4063eab)
(k 8 13 0x14d5048d5fcdc43449d557e46a83432872d47d1b094b14c98285059296cfc498d2a0a5b435fa2c2defe4e6ee2cbbbb78bd17aa3ad8accaeae0c156c7c968c551e0c2258264d667f0b202a49414e549405469f8c95ce8613ea0a8e560ad5edb54d56429d933f8d85391a50d26ad1494056e2b53ec1173ac943a88b6b0569ab939829615953996b14b9aae25357609572af291e69a2864ba4c4ba9c5161ab79fb25172f143314bd5182b456a5d268b31ca18c795a8e5e2550512b2f37485a0a20e5e5183ba569152b14208d64de0a25c4ad4256a2e5ec112b4b8ad4ae6ebd4f8a0a5ca496530b55a0b1c909295f8a0ab27563d0c12b594bcfcaa9832232ba08c715d1a4b45fca6b228741446433755866d072f0a091b5955afc25ead17f6f4593f50d2d25b595590ca182b65e5fd0d168da4d6f5f))
(br 141
(k 6 10 0x62a24193435b8971612b53ec10a54fb14a1adebf210c9406c22dd01af8b32b4bd1279709f569e424c7956a966f2f06514e4bab5922244fd7c3b9129962837282a725d7a95)
(k 8 13 0x20b1f23e4a93790d1c4b53955d3f8fdcc5f94e484bd8f894a42bfaf85ea245ea3e14f2982946504b755e42ad1925e9468f94d90d868f4308fca67e525550d75f2ab619b890accbfa249bd868e2429ccdc27290d868f1fb993909ca26b218263cdc60c7e0a83a9eac638bf5b99232460992ad192499855846094a64d56bebf9b860b243256f41112608f23054b37908c12f56115aa9a9c4497ab78f92f139525858f8a124cab31c4858262ade6e8905092962cbc954866e20ab78fd84f77b096b0496b1692aa8dd2f4c12de606c321a184b88325d472d51454d4ec11ba96a72bd8fc2c41521b0abe28ea622e6e12abd50cac8a3566868fd4d260c75194f2111747139539825ec7e175b))))
(br 47
(br 197
(k 8 13 0x20c2f52ea32cc52945408891f53a31495b1c63a64958ca2fcaab16ca44a948fa5631af5470b0975f8ad27256922c5325168d81fd024e9dc5e8eea3858a3a9a4c8f9432832b639414e4a0cac47eef3f4b93f2729095995d5e1615b05192a6a54a6a8a3257a60cfc2b5822b5932927e2f4c99b98f2da9aac4a8c150456b265e4b4516732f1718fd4e960af2f95a1612b1f2568fc2c4ad2a9717ea588996a3e4fd2b47ed612b1fa9844cb52b85a0d562ad0523695598c5143969562f53b0b518972ac4ac6d26b7)
(br 207
(k 8 13 0x22b6f0ae506df430ae95d5cbb997a5a56970a31695068695890b25394acaeabab93d4e44e5475b1574b13d516af2b4bc2c13996b14b8a72bd5195b46ca3498bd0abaeb1f9be6c4a6ae23e954166f4323e3266e8355d4c498265830118a52d7b395990d4a55327295af5472f09d8f89d8589ec2c9edac9e93d41d4cb9841a553da9cdc22b55498a30c9829294868249dbed628d594f6a61e4a585d0d560b0dbe1a55a0c9b93786a924a55b711222ad0bbb8c142e9b390306a6832ef439494596d56962b462a8456b2636b7)
(k 8 13 0x26f8346c7b0ad40916234bd51c2c28e4a4924e4af4b14d64c6d0b4191f51adc54932132c59c90b56815b1b5bd3592933068d86528cf62348331c4e98ea385880a8c15d0b5f91b42d5a835b86ea64bd46c5697b0b14753236b749899324b305d2ba849093741846ca672bf09bca51f829461748da3f398584c9833946ab43aa0220a8d42d5a89559f4614bfaa8c1515714555a2ae022968da0c9315a5faac4c982a391b22d5b2f86896d544b5322ad8301b28c51d42f5563b842a0d6e21a7f28d8ead18f0144a945856651a164149711f82a8c829056099242d1b25c2252f4b2b98e835b8b717a56b4c3256f2128d2620ca1242950576492160880a1b21639944a8b731d064cab44a57a2870554d824a52163a255691)))
(br 37
(br 197
(br 72
(k 7 13 0xa36294a60d0c414c930687210a1499171b1472b23e9589c857a0c7d2e4ad8e304c914390d049b98f11afaac64834a0e96518b1a0a22116c515a629274315b1f82adc19256c15564fe9610518264cfe8223c5bab652ab11256ab6938fd4c18edd2731f4854647d2149c2c4b93e599ba828435434facd824ac95cdd05638a116e8322d932f)
(br 82
(k 7 11 0x15f54d0b0a4cdee2c88c428e8a6e92fa4a243fa9611aab4bcf251c3410594a5ab710d94d5e864142f4f258dc66e9f05757d5315b914343c9469f9487928e5b551822ad8e156c7329124dc55ca52d5fc044bd062ae7f55855dec9f11655a24f21a68b588b293e9731d472b)
(k 8 12 0x8d2b48b2cca312e12b5fa5d470b20a5894620ca32cc9220a832cd42284b3a888920c8f19c9745a7c62859b16c25f885afd5a316022c4ad2fd92930f20c595a843cab50622cee28ce2264792fc9cacc9322cae2cc9322ca31d8b363adc588a164860a86aa24c8b3b8c1286a4b146998a55d83971164357a69a7c25b6560c05122352f42c8599c97a165250d4c8c760846ca6aa8324228b2186b257e09bc863697252ab0892ce52498b18fadc5189fa52ab24e3f5342c42d153050627d164552624d672f568b727c4f96f110b727d0645cbc3758e41c2e567d)))
(br 72
(k 8 11 0xc52cd3eab95c4bd8a60a5c97b1c162934b89f2dd2fc288dd448b295ba4149327cd3509dc2430d4056625cb313c50ed22dc35a7e6f211662cd374fc14a36286f27d0d085908ab1169f8295c27eaa7721a193054f99543610a10f30d5e855b746ed0c90a5f0d40582222a3cdd451619b8b7a1afe26e9f0b5db60ab7a3ca48dad641652414b128cf33962a2445890a968322d6e236c725d5616251a5c7749a16ad)
(k 8 13 0x56d1b18a304ca44c04869ba6289f32b246493e18241592a1314ee18245a7c4b942b744e5c5ad66202b3278c7304c99089f828c551d844b8306428da7c85a5d0652d665185b92f1b42d26ad2962648b4994950e1618b291170d5bafc4298e2aeaa4bc9717a2c58b374f84bb14dd16f551a69f127973b8609793750d3a8c5d4ce44357a2dc94a2d8a9f0ab60c05122dcc718f153045b8d33ba241a64994ca586590a0a832e885a0c4f91a8b2acf251a5d5a25245a4c4b98f0b09320cae20c49a2e1ab716e2de7e5ecb79baad7e7d1068092f25d374f85ea369f2acb7032cdd1b4fa1a970fec7568a58f249a7cc73b8bd13756856cdd0da3b15124dd294bc9ba529792daaa0c2ae6e2ad2d9f94b97c057ea5)))
(k 8 14 0x20ca303bb14bd3254e315467b11b202a8a04629ed4e18a7b51c2c4b94642d1b4189725b61224f6b711259946ad86495bb0cdcf614c6492a2b4f2832ce369f1462fcc706553a0e1611aa728c51c2cf62369728c85a36831127b5b8328a3449ed3e0bf94cfd49237551926098e2a6a731f0a0d6c144894a5ac91922148d60a0d7e182831fd5b4313e1ad012b49f20ed22fc5fca51a25289242ada3856ca6a737559f420cb34f9011028da0e1616e830ea8089fc2994519dc628ea4dd3e80a24f614ea3d0ca3a0221aad2feab29165aa841b06872d106a9890ab44357a63a268f3755a942c2d328cf61056397aa3858a32368321a50505b0905449ed6e2cd1b10d2528db1499249027b4f8892b5592c256c14a30a356886ab66b151122b69658c6c11ac1135a0b1e861848d9bc855691))))))))
(br 108
(k 7 12 0x50c9511237212aa146892864b410a1588a190cdc48542b524697a5642c871bca7d468e4aca09235f15a879292b51d1b1272346891d449d4b92b1434291246ab4a190a95c6c56d4427512a310b50ca4c7d5a8755b1c13f94ab53d27e4ec95461229eca441941558ab2b2ddaac950ebd)
(br 148
(k 6 9 0xb308d28e46c527ebf91aaac945f842afd5a2472b51c91a458a2445b98b4988a8428d1248856aad8e6293f25b215fc0428d1228c95afc4ad7f3d5e825e46a32fd8aa9)
(br 128
(k 7 10 0x2452109144d0458a42a493723e8dd0512b50872a4549129325eb35a82a68f2d1aa56a1ca355b1c2a65ac51422756210e55a1442caba4a0490ac4b24b492a144ea4359059ad53a95a5a90d25124ac3ac2c95adc43506872ad52bf)
(k 8 14 0xb52fc48b142d5a65f8bf1228962d6431485568b716eab95d24166a3cf5a65a8bf428b531cbf316f248c4bc69aa35f21f1aad14f6286ecbd2343cae9206ecbd0e3550b4dcac355ba34e4a9116a62d1eb2b108d16f25a08d33164629a12ea396b153e0fa51936c726ed30fa55e86bf2969ba5a4b69ec5958a0a572d29e5ab4c3392b96aa2c712b9694f29f2d639a73d4348692d448d3a7b168ea90ab2d4c525e698ab42c8f3e852d7ebd9298a83aa896b153e1a65ecf4c5a388a8da5ad649298a8913f49508d331416662aa5599ed1d6224ab128d050c5868b192a7a4347724b3d2cd648d9a64bd595e8b325f599e869da4a1928a334c46e42a162a2431cb12c96662aa52311)))))))))))
(k 0 0 0x0))))

theorem closed : ClosedState 112 238 (0x200008000000000000000000000000000, 0xa88c02820a2000000000000000000000000) :=
  (br 125
closed0
(br 124
closed1
closed2))

/-- Zero-based cells; `true` is red. -/
def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp

private lemma redAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 0) :
    Fact 238 (cells c) true 0 (Nat.shiftLeft 1 p) := single_fact (decide_eq_true h)
private lemma blueAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 1) :
    Fact 238 (cells c) false 0 (Nat.shiftLeft 1 p) :=
  single_fact (decide_eq_false (by rw [h]; decide))

private theorem one_case {q : ℕ} (hq : q < 119) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B))
    {c : ℕ → Fin 2} (hA : Fact 238 (cells c) true 0 A) (hB : Fact 238 (cells c) false 0 B)
    (hs : ∀ z : ℕ, q + 1 < z → z ≤ 119 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal (q + 1) 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega]
      by_cases hx : x + 1 ≤ 119
      · rw [hs (x + 1) (by omega) hx]
      · have h := hs (239 - (x + 1)) (by omega) (by omega)
        rw [show 239 - (239 - (x + 1)) = x + 1 by omega] at h
        rw [h]
  exact hcl _ hn hA hB

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst F
  exact one_case (q := 111) (c := c) (by decide) closed
    (fact_or (redAt (p := 111) hr)
        (redAt (p := 129) (hq (130, 0) (by decide))))
    (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 127) (hq (128, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 131) (hq (132, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
        (blueAt (p := 135) (hq (136, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
        (blueAt (p := 139) (hq (140, 1) (by decide))))
        (blueAt (p := 101) (hq (102, 1) (by decide))))
        (blueAt (p := 97) (hq (98, 1) (by decide))))
    hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2.result

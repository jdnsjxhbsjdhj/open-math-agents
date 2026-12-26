import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- New H3 certificates using the checker from #358276, commit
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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3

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
theorem closed0 : ClosedState 112 238 (0x88000000000000000000000000000, 0x111111140310100000000000000000000000000) :=
  (br 156
(br 96
(br 123
(k 7 13 0x9590299976a70c35ec949b859aae9f1d143ac8294ada06f2a5ccc5494b690a15e57a40d166a4ec32d8b6908fb38bba3eb3d84b3c6d262e58659ccc6196662aa3578ec4c14aad618bf2dc5397f3b14b2b558cb08f4c902c527695adc26596619feaf15)
(br 138
(br 99
(k 6 12 0x256ab12b2b31b5eb2c2fd262b4a0a9a93ad8bd659492951d8da76142a59592b30ebe7f25a598a4a7ca0b2cb38e9715245050e25aa0c4ee223b13a4b2d4ac52369592b9e88ea4c22d3b8eace26b7)
(k 8 16 0x29c53ad47fa0e4893babaec29636236c5488c5abb2c2ae0e2d5339b92f569372670708f3f96ab992f336ab1b15aa3c8d964ec97c6c4191ed3af856597132ce44d432f46ea22ecdd0ab97a26a15b97916b67089a6d54b3aaaad1a75f22659c5adc6368ed4453ade920b58db2c5696ad32de7ebd19669ab2334dd534acd4e76314a14b43756f59458c513b87b4cb70ff1b16597cdc5d9592deae9b8cb9da7d4a23f454dc4c84ea85072f29223ea73b186698a59dd7c9b9792b2a1a988f286775109eaad4e4bc5da649d50add7b2b0fa5da3a2f5324088ea9b4989829f5b5ed4e5e5c4a4d3410faca765ea3af49fc767a2c349204a492d50447d36a654d41476c22a6b8d368a996286ea5b592c248d7f4115b48e5e2053b89af4408bf48923abcfc4ed6189d245246ea3e99a2cad6eb3))
(br 130
(br 159
(k 6 11 0xa5a770700afda6b69aace76bb7fc94495662ccb569c9c15343629552a54e28683a858650c4dd8a53a7cadabeaa93d27d8a27cbda1da4a1ad24dca126aa74fa45771b)
(br 154
(br 146
(k 8 13 0xa129433542569a665a7c544a16e95ab323623ea62ad421968f156a1638a992634b2c55aae55da6ad4f8c724ebf0d293ad2ac8d624eab5f9b449a4ea159a7454d9646da620f3b598bc93aab14a2b53a38869ab493bc9421a7791c4a13ca7c2f49dbc8dd27542b399a9c14253d76f24cccba893359d43284a74e84eb2c5e4a13ca9d3e09356bfc4ccbe4f93349a7566bb1332870f197134eac22ec4eb2ea6266cb0ad4e9575b4f889d2d8ecf)
(br 147
(k 6 9 0x574cf28b331420d6c727d8a6989d16ea9b15675b0a5898b3236cb18f13a8849b2c32ed2bb063d358a67c4eb75516354eb66995b678286f6bc93a67d16674f)
(br 141
(k 8 14 0x5594d34d9632c8f50cff34d5a1ecab508a12958e34ca132d3e1024794293156bd0a92b6f232cad3894a59c55a86b69f539670932cd548f1034314ebd31c5f8a7276bd65847ab5862ce87d5543559b42ad4e31c9f65891196a756a1c31c8391ebd61956a14ecccad967999335799913a91638a90f64890641d42694f89d25c9315b16799ab6ad89961a1a7da62aaa5199b192d0da9d52aa424d4a1d46d0daa55493324d1350cd29f65b149994262843b4ece5a5510a1b3cceaa34e8608350a7432e66266a732eb7550c354d420ee8332d3b435e83ca9c24d4a4eb2d3ebb)
(k 8 13 0x18ab0cec2ed9667d0d2f21e52d8e31c63b2c6399687a98c754e5e31c29d3e27d67530b3b7aa72fad8ada7c286b62b76f5ecbd9e2cd6b14e619673b0ea2cd8acb1861267765a7632d7a15a49a76cb4f8a5c3d3b152a159a7456d3e56d660a1ada7cae97ab3538d330cbd27c3da76b34ebfcaeaf24f82f566775384fb4cbc8c3c14e89f1fea929cb38cb4f90f59d669db48cb67d1428434a3d3a0546b69d535434b4985e4a1a5a4d662b452a4c294873bad29d65b1e6713))))
(br 99
(k 8 13 0x12661c6c17b3da8855b2c59c3c59c4d52102615ba8ea7b510ee9ba7a30c52b2cabc18f6a949ccc998b1a4c32cce3623c8755d3326ea58b3addfc498b3adda626c50a6a8450b0e26cf05990751898bd196a98d8b316665c942a48365c6c558cb928cb8da4e662d6a5a6e9e8bf20cb3ad8cb302a6d6e4e4eccb97c4c5ae9a536a24be7a2b355173565533d65c6d8a44d9f5326e9d8499667fcce4a152cb1964bcff4dea22cccb93a7422c1d552cb4ecf41aed6ad91d0ca9d14b3d27a55ede9bccd9627448a4cb759b14cf898a123d5f142a925eac8cb9396e197511425ecdd5232c9bd7c899965f8cb2fc97a2aa6669d2ce59efe126a91134cccaa565b16375d)
(k 8 12 0x2a313152a195654452a7d962acaa91ecb9995f544ad2ceab538a90d357eaacb28e1b56951597435dc6c898bb30ccb998c3388cb0a77faeebe33c32e36bba19332ec67ab5a72519628e52b2d9e28b1b2aa29686cb4dd7727113928a551e3641c4fa8a9bc4c4ed529e8a543c6e6623655ccd42102a1c4c4f94b272859e49c50d071b0ff2949da8699a764a1b4a1ac3692b2a394b3308b4ed1636cb13341ca2a67378d90792a85764748daec20d338da2751133266bb8da3aa923689add4f5d0a8c4d2522692c9e66539432872524b275d8c54f4a7a7656e872d13a2bd8a126ac90f2d5035b2b73d96c4c56ca3d0d769995b89c9c2b733939330914faeca769c96a6b3))))
(br 131
(br 154
(br 94
(k 8 13 0x50d3311bad8b08ab3fd4279b2d6455a4aa18cb2851b516463fe66a3d2c54a662ac142b09e6ca7fac99b1f1333c9fe598a111fb087faecb3509e6ca2ad9a056d4e4b3326659d1e96142b389a9c53892a26a127644d42c347b3c67a661871f2df2550815395a36834958655a86b218c47a9c55a84918a1167239991ba39ae965e491d5455a9c47d234b81c68b1f2573361895c7ca995395ccd56a16696f0c350866d54409ad961b4a159cce269d)
(k 8 15 0x2ecc315a668ad52d76ab33c57853aae3e52caf2ad9e811a62765759f53ac92334e9689a948f8614985fa755624699d2c91afc53b4c44c99b353ac30bf4e8a12fe3eab1fe62942284a71e6963fc9d89a4cea14e1e526c517e478ca24cf219b1b58466d4c5391349e9d3b17eabaaccc256b955c7d021773b18b4b2664e9a60f248e5abb2568faad728709da889d99c4c6589fa1d76bf52aa42373365862d0c4ed4b335d848d8a554a599b2c5851b52aec32d9e13b8da957679ac891b149dccc95a3633d02ab6696154ca9b142759e5dcac95252d9e773302759ecb998a1314cfada4e269f099d3caf12599aae9619627e77338984ce274b13b92aad7eb3))
(k 7 13 0x2ec4391fb88972849dacc8c45956358f2569fe5669f4728eacd7c3f8ac94ba3b4d7b410bb3c90e1a687af8d30fe8b958285767f4fa947fa7e5293fa0cb4a1a3643a2613767d0c17ea5a1a8e297679eaa40f2a99eace922e53b50ca1af49da869f2369d91b4ed0e32cb35faa67f1d))
(br 135
(br 154
(br 151
(k 6 11 0x28450b1c2275554b2c93ace89acc2858624d8e5e95557cab31c89af5961975559d1359a7459da66597a44d66a3a9c515961aaa9d4656cf04192645aa62615313658d5514a932e5644d66c5)
(br 102
(k 7 11 0x2044ad4e2ad3a15b433152631448eaa9d4089d29dab3329ea1d1c6189d2e5571f2ce20456a74274eaa714d89a4c479724e94f2ef5f4ed02cb12b3a8a74eaae66204932ad9e29d1b28631502cba3a7c0fa4633c2668f20d864cc8355a754215395ccc4793a8da8aa3b2d4ebd)
(br 165
(k 8 14 0x6195611f4d2467965aa454d5615b6d18e55a45413191354acc59aec3caaa29ab4cad56658bd2ad4f4ec5e9ab132274159849c4c4ad768754a9c34972638a731d0e24cb32f626156b30ab95a1c498935493b599775ec4f2217ab4cac5997b13a0a74355662b4dd5354e2ac92a84d5166658a189ddcdd4e93309d5494dafa932b266cb1aab35dd445593a5d996538bdb9d1c999415a54d5458e29f2b5d8c7282536a24ecf2a565891a4cb728a47899c4d8e5b9d566c518632ca75e8934ad8ecf)
(br 172
(k 8 12 0x4ee9aa52b453af45385d94ebd3c8bb43e34b5a86284a72b676b7b3c44ca75e859c4cda226bda28b92562ee9ea71722ed4e8719e2b49f17ab3538cf49c4f1b330bd237431873b07d54a3a878f9250834957aa128252ae4a70a5ca8cb678b9d3e765554117761966a15ec4e669d12b538bd8f861c7d5229447d7a29ccb529c420d7652a8435495a86a550e34f36517a56853a9e2cca78faf4539768fa9eadc68b354e5a0ad535562853a679335dcac2b49d59ca199d3c13a2e552bb9993361c7d0e2ef6b4ec4994e59d77504a13753b3318ea9b3e2751)
(k 8 16 0x2c28bb887b5eddc22d8e0a92f53a8b61dacb0893b5d0c5385698e9d618b0a9cc516e5ea2d673b13ab089dbb8c72eec3b589d152d323ab39d85ad716396b32edf4f09693b6f4f8a5659673b13aa69675362d4414a9f2cc8e95aa921c46c479fead4f8cb598a12b55227cb36a8a952d35262b44794d4ed3ecb11d12ea52858e11f4d4fa4c3569a9dacd8a474d523a56a7c3569a1ed529329a27e765eb2c1436f9dacd4e0a9aa9b4a113e498a961a1c6598659ceca894931eaabd4eccc2850e4b9261864ba84a732d7a29a7927456a04931225295114f334e95140b2d3ecf18a2ecc36787799861a74c5478ab24c53ea267b4c5253a4acbd5591d2f4319ed773353813a54d1656c30b9558bd61cce3e0d35c452d36a2c5059a9c61966658f69d5eccc27ca9b0e5617ac334ed650cbd65b3e2767)))))
(k 8 12 0x2ac32e7a9d33c4796a2674b5994b4bd3d65b142d293628c32daa6a4e3e10e89da449b7666a9113b3a8653c89d9d4311b898bb3cb1552033e969362c4c67d0d8e27689a96c52ec53ccb8991318b232e26eade973d59d24a0851e7a9d33e86564356b2bb159a29aa3554b230d522e96638872bf4b5dd06561a7592b2bb0bba193369c8c29d9b47143918cda3b54564cf2b45da9d7a63a9428f675e8cf2946197653af55a50d4766d06a612352d4e5dacc67abea3867c4ccdb8853a1ccdb2af49e87f34ece52d13a1a96932518625ec589867c7541a18c71fe8da9499102504ffb893b54b5656334ab2ec89ab3514f46298655b1c2747e408d3a3a822ecac9873d0f297d1d32b3a98b7cbcb5a87670bb28ec533d322a4ada8ec552d36932d))
(br 137
(br 154
(br 103
(k 7 12 0x2a24cd450d63da441ee667950a3c5451e1b4998da9d50b0cbca8a2aa2b4f275b78bdd8553a8828a3ca725d3acb0f223d4a2e53a23c832e447af4a550835a8526c707b27755998a728522a28c51aaa2ac62055b3352435666a49e6ce142d52454593841b14a7081ad9ac14e50d9e662864e7b4992559c528ad40856a3a755c8b0d9d254ed3b3316199d45969f)
(br 98
(k 8 13 0x28a4cd453554ea92666aa8a2956f16953d6c524ad9dccece5153393a7c1c48da3d4a274ae9d41d4db4d508284eaa6aab1b11f4b0b6a2aa249e66af15a8e93331a9a1e4eaa754846ca193945b89d4286a6a788d9d45094a8393d353e930c727cea27ca5a68a52a4b4955a7a7e762e25be768115a549274f9d44894f24d6f6391b99a96a2cb28223cc7122b7091a8a6b578e64895a9f3a8c72dc9f3569a0f69d0c75163e1228badadc515332447bada7e76b3)
(k 8 14 0x831069d2b42dd4ea90799d92e2051b23cb95295246c8715a8ecec43a76a9083a28dabd4eb0c29449d69b8871359d446cff4d50846e861eca7b48c793dc4639aa52d35529308123cea3569a152619d4bd06b1ecea5ea771d4e8548b95b9b4912d25eab62f4919dd154eb31515093b294a9618a515a50a7cb315a59942a90a154a1c11e7fab4a14f8a5a858e14b7fa8552334a16a89f2a54b4d4988e9d4d52ce9f15a3aa9a15a2a5434d4fa4c8da8a479522048f4fb2c23c9f3569a1aa9f9d94b504a15eacd4e2cf2b25c9f24c4993e0fe5494541368a916654b0d422e449eaa29f55a8942a927d0f950f6b387b3ba5625c63a56832ee8f6195528b41658ac9ac50d426ad0450a8a6ad2d66bd0d55393e2e4b48a55cd9d96196a911ec7618bf17aa12d2d559ced3b33)))
(k 8 13 0x2b72b19e9da56a523e678cf2a467b1d4b4d27a27b579593d14a7fb1d2631d3b56493d3497cf51f59b54a88add4d1f598a51675b186cf11659d87ad9751665cb16971f63d04a09832a571bb9712a69a2a4b70504ea975baccb58c53756915262d3696938f89367865aa27f27659926c52769ba96a99994f116bd8c39dc7c5366e32d3ba0ccccf0a72ce3e33c9d0cba0d0ca99997733c5bd9f73506a2bdae85492d6394f52da716ad3ae56fbb8a567d446994b32c1a499b4aa58a16f695eccb1a6a896eabd2d673da4c7413a9f276a5aca82061a754b591513f96f1d13b5b99f416393b0eb4127a4ed3d5ba931d5982d63a52eb33316ea711d16e5be86adc8ebb1f24656847d04274e2a16185ad0d2765b3d7b25))
(k 6 8 0x335250c395895d7c2f5354ed6687330f2b1959496b65654b6589990f5905ea46a34b95aeca59672cd7653d4314ba7cd6671d)))))))
(br 123
(k 7 11 0x61c944ce9eb3c7446d2fa38a14ca9a52d518e86196651c7d5323f4b04e89d31532c328e3f4314a314a5a74a5b48c52dc81a2cae830d15b91951ac932151accb54a4f48112e40b14c8a5a4b69a2fd676ed463b13)
(br 134
(br 160
(br 143
(br 161
(k 7 14 0x26c4d98359d6ca30b6d6d6a5a55b4ed64adb3434cbbbb99e5660e1857fad8bbc4ea256cd32d2adb6cbf2b713da82ad666b6b667a0421cab6d97eaca94d5c0859ab7134be1c6396655976337423146da74d3b4821f02db2b2c0c4d471596d98f6670383ad869cd5552a2adb06ace66ef7b2ba5e8aae3ccdd68b6b6c83d7555c1dbc5a5598397160eb74b)
(br 165
(k 7 10 0x2dcadaf25a54db9a6c5b8c53553653ca7adc62a6db6b313262896b15516db0c30cb362ad25469b131071b769b88d52969a22507475561ec5297ac530707122294b7c18a35ecfd69a79695362623abd13f40ad586d3)
(k 8 14 0x1795145e6a2bb16e62af7830b7a79364b706a32de55a9a5ecbd112ab2df4dbb9875be9ed312250840ad559a8acc16e994e94d285515ab0c18b5d556d6a68812dcbba5cb4acca30b7315676b171b4a9adba782eea533d3aaa8cfa8dee6e274c4abaa6d44132b76d86996a4ea94994d88115d4ea94995999c6997133f699a89a94acf14b71a8cb4618792d59e136cf5293219550a757b5917b2cc3b912a33c8c4a259a1ec6998a8948b56b7132b6a792d5585b98e732f639aac355b6276b2bbb986d855d6d3f40a6c669b656e5f4f69848a6c4dd6cc1d3c26cbdad9562edb7590c53c95b698cf4ecbd6626a62a1c4c8bd2650e97a7456d3f4092f52ad5872b)))
(br 163
(k 5 9 0x2ee0edb2fc599874b0c7b065d97f431674b83cb52f)
(br 93
(k 6 12 0x30c529ab5918edb1874b13a0cf3f9575936c6dad436d59ada754a245ab510a58cf87d46871d041e8631cb595a94d5a88a32ba61a94a19b699146acc3eb72d)
(k 8 16 0x52a24bd94a6ade443e269d102cd136c71866995914a9d2bcd330ece83cd44da8669959838b1aa66195ea7cd42becf4389cb40a5566f69b052a76f658d8f3589cbc3351d41e876f09acae0e54c8ed0c9590f07ac99a54c6695f674dd4f29e4088352cb4bba9f1d89d44336862e2a5d0d0f287131356795d2754a33eb22954d9b8cfa795353c4e8b526ab69fd9e3569b67166a6d2e1e5753521e4ea960f2b0c73a8db2cc9d5282cc9d52c4e1e59d6352c36d4b52d0e0f2da89352d65794ed330c206a66d9864d6f6a5f342766aa2d641ec8948b544b85bacc5ab0e962cd8f4f167335362ce970f0db1b74b565a626cb561c1c5c6a66d98629535b496a638b8d2eae60452a5e9e19a4494a8112eb332cd3878cb30cdb83cb46d9665758134eaeb02acded63b394e2b36758e6a2cd2d638d387cbeb6c5))))
(br 80
(br 151
(k 7 14 0x16aa3d342347b2950f899136d8a52bc97698b561d6c95cfca592e59a7e2f53f9aa74549b64fe7a1571ba3a9c4d4d36d4ea5389b36d2b52d8a4d4d326aa7146245a634d4e750db4189b25da661b1425d895b6e2555719aa76b71f24e5589b0d352cf46996334eab1f959452563aa04c32b69389d9aacc6aa6a6688d4ea6e26cf)
(k 8 15 0xc32cc2ae96a708da8ab2bb0adb6cd35dc9c2448a4fd074e99a1867b17a9753c2b29b699870714354ebea68913349d515a60835ea75871b226545a11a7716dc9eb613ba11b77146ca69672711a4ed45765554f19b0710244d3a66d441ab5b89c9d9e0babd294348bf4087b2b6b30d36d97e8994444e3626d1328da77148853c4c9fa0ebf549d41fd4ad28bd2a8899558d0a334ece29e27714888d0b3899d55229ccf66d44229225484dc4cdb36891a289b66b145f8d24fc2ceee899875b5457a30c61cfc4d94661c1c9743895aa244d1b596786daccac943b4d6c30d0ecfb8a763f3529a4f4ea4c883d0db6618db4d53a26e83091a8a7aab53856d0661d34558db286bfb8cd57626c6698ec1a0c5fb0c559874317713b5b418b5618b9c1e862ec9d50c4dd2d66db8f863c7cab17ebb163a68a1c7cbb2d54a26abb59b6e4f47))
(br 72
(k 8 15 0x20e41e9689a349fb4a46883a7e8718d6a814d46a8b72d69a51453a4e8991a8113a49ed3719ad6c2ab27a68db29649db6512d2469aa93a37719a927354a690755cd4a1a971d1074d51b71a8aeca182cd63ad8b3a1c9db62d426cdb468635aa04998d827ec6a9883afd5620db71b539431355997f271aa6d84cd34d5b1aa6a88a6a0edb13583afee31b5dd1c5c5661b65bdc5a65c42cdb6b5a18972e2b309bb8aa34d898d336ca5aceaaadc6a85adc69b5b978d515bb1d34b989b29b5b59859dfe86dba394d2f46ad54a2a3444c49da659a2769ad969a6aaa14d538bb559d4a7a770220e7f0db2cd7b5b0b3adaaea2510873f8ab53a045ae9aad84d94e753142ceb69d468adb6d132fc598b753946558a4628b34eaf4226a1c6d6334e8a62889acd3a8db4dc66b1f)
(br 168
(br 163
(k 6 10 0x5dc1c2fcfe63cdc5f9676daf66394d5ad8c5a97ec3237530bd3c97e968ab33c2adb65fa956b431965a94d639714b6a647d8647d674b)
(br 154
(k 8 13 0x9b29456eef1f2b6a9852b6cbd6985ec7ccf12d64538fe49eb656e3e44c3fcad9e810ab5d913679541b6d5ad94e2ad760b363c4d9fa51462cebe2ed56564639661fd971367cb4958bd5354e47c55da652c8dd66bf2d628a99a72d5345f8e2ab5daa48997a0c796d6ee25d83fab71367863dc4b8aec2cccb89b3c5238851d6c87a3e690d244cb355eb622659b1d0fd2944528db4aeae51cb444eb75530a742ae81968bd2ae3e2ae3f8ab8fe8155cac0fe814dc4d9ecd)
(k 8 14 0x564334d595a9c62446aa46d8c346ad46a91a2356b27a694b58cd5acaec8993f44c29e262fd59838d39f8a72eeeb4bc886794355cc7bbe246294e29e7e44d9e690839fd8a81d28a5c4d1b040b4d4ebaa355210733cfe5114a59a7e679a452ab238833d8e69107a59fca39120e67aae87829ba90f38a353a1969d1571f33c36c673f84d867c4d3e4e9fcf246cdb52c670fe9d44a944f89fb4d4e5d86994f1b52c67c4d4a24ebb061d3696a1c7db652ca72edfe8d0a911f4d99d0e4f99e5298436e0e27e7e44d9e1e51310e55b6c89a7d1a52d1f29d5f0db69997774fccf529c4286a5a1e0e30ccb50c83d2e7e29771286ab8fa056b1d)))
(k 8 12 0x43c50db71f19b1b0b59ea5aff14e8f8c344d8a67cbcaf94e5b63e62b0a2d59e14b50e3e2bf672de36dba3a94938528c78fa4edba395f2dca533c31d0f3d99e8d9794724f6966af40f6bb11397b3c5d8b4d6db71f4e91f2ec6141c2ed8a2b71f1853aa59686d95b33e5e29eadc7e269d46cd40d3a587b690da44e1e8d9e834e976919eb49328d8f90f56483ace87d2c8399f430cf87dbc36d0fa1c7d6b1d17a21f75235596a8cb09aa6cbd1354da9e262f49b1134db56b72f678cf19ed50a35389767867d54ea19f2d62cd63e059eb7139aa5ecf186a189ab0eb68392e4d5471f06db565e30ccb10e97226af9ab1451d359698acd19e628cf51d4a21f438ead6e281)))))
(br 131
(br 150
(k 8 14 0x59ca728228325476ce10e55abab8d453528ea8d0686bb16a409672cf6f2ce4cade9da0943282a6986a1ad4ada86a3a8943565412d250d4735b0c7c9a935a88994744e94f353885453baba94a6a668211daba6c3aa9d02c523a47cc5528b3a7f5911b629712ae3f35b088fb6c6d93baca94a191f286bbb3aba0b3b6d4ba1aee931d14a699674ed576191f51cd6a213f8e957276a3c3e6ac51675c5514fe3a28c51dc4ab9ac7d02a913d59c59ea29a951a0d0d7623d434dc9dab691a87356795b4d456db636d774326a4f5b7231438ea262b76191a569fd8d8a9f26a2eca5dbca4a6b612e2a4854b0d475293b52e6a61a889d18aa52648fcaca5a8f3f113a1a9735a087919ea712baca266db1451c7d02b3)
(br 154
(br 78
(br 160
(k 6 11 0x15f0d2a2accb3996266cb8994614acf3c95a9f22628c44e8ab3a58ada871f061acf5b50e3e4768e796d94b31489ccd964cc628acb4d0e6dd1656bd)
(k 8 14 0x44ed3431b6c50c328d7b1f1b636c5dd9d3f2528a8e9ba2665ed148fd6ca22b6a5476b210f28cf39d28f1d374d2610db2cd1a28cdb2ccea0ba790c62aa357a0878f93e59a344f96f51566752368e96f2fe3ebd13e5ee07122ec3a91b1f0dba2acc36cb346a3a9f22647966658cb998bf5863ebd28a442363689a3e2771d0a35d93b43c7db657ccf3148f4f8309a5575992b13e19f6747eb27f15f33ece36e3f5bd29bb510c328e3e5d95d1a4f20bf5da575f1873b0c38993b8f8bb17f3344f3a23e4daa2dbae9d55233d451a42b2cf89a35662cc56586c518659a46958ff2b25fb0e37331061a47525c95a3c7b133aca0d8617eac959b0c7d4659e7c46e665f966671132b69da57596187959b3d7aa1))
(br 98
(k 7 11 0x14e71061a5eb232a84b686daf5420e250af6826d0cb2cc41a086d2b656495c4da66daf5435d050566bda589f50ca3833dc4da51c6746e8a8d2f5b61664fc748ea046da342857a2517b4389a44488bd898b0af4f24fcbd1e6d244c792046993325d86bd50aa4244755391f4d95228626d028d11b4da853ecd)
(k 8 14 0x9118d2b34c69a8c14343559434d96d56543518a1668a1aac9b48b6c9193ba193350d564d8db54546a907f34ea2a082a8e35146946508a8a341a6a1c6caec8d42519d5222948d59899a1ca310e1c51a23522db4f96111f0db289b51d17e8d3aa4446db65f8dbae91aa1087a671b099afd1b1f2a89b27c91286bb5154aec69869b6e8e1a71b13f2314669d442ed524fccc54cd36d93334c5fd855b8dd1d4252c8994a55ccca5d1d662a42ecadac95117aa1b795b075addbd22123439d4a8a3491946bd54b6c8d8e651a66918912a29daa55abf12358491dbcea48ca8a35525eb363ea711395a9628691578a161996534a895f1d2f4a2a868d0a6559e56623a91d6432cff1313b514cb2a257a6d4389a4455b353ecf)))
(br 142
(k 8 15 0x9d0a98fa0489913628ab8fa446288d5be3e297431a6a7c7cc52056a2cf472de52d4316fa599ee31f4895d51c69aeaa7a8e9123eb3947aea7452d3dbdda44ed025949ddc5672974f17662af6aed0e3e17655d0cc39e95da3ad6c23145be875d297672cf47a091f2743151f5aa045356a286b5c38a1966b5a5aa44e9021768d236b561ca6d2d53671221471f50c8ddcc2cd4e0d28d5d843dbd8b4b5a88118a91a0dc40c55addd4f9d8b5a193b50f0e177b9cee835da8b6ca38cfb8853c6c5dd9cb314e36ca1d9cb35dd1cb3a8659b3ec216159cb3e1d4ba1aecaf94e2aeb7b0e61d71b38dba5d0d76a913ba596fb894b0d3a5a9d56b3a8d245994e62a3e50ca7186539595dadf1f16a50ca1c7d2259d3b2876f43b16e21a6a38b351d8b4ba097314628d52294db32d674b13e548a5aa5673b167b8b0e2a4b3a5d0ea33f)
(k 7 11 0x59c9127f612b24dcada96cf47e462b3612448da969ba3e67a868ed325653859a9e8e51d9f5f0a58818f88f4f88159ad46995d9e90226c815aa86ca27aa1276b2a50b34d95a1fcdd2b46993626cda9d5282750e8fb4d7b41))))
(br 135
(br 154
(br 163
(k 4 5 0x32ca994db3cbc5cc9d32d674b)
(br 143
(k 7 11 0xa318651936a913a518cf0cf48ced36c704ed845493aa59d93b4dacc15abb29d520795ea844dc692b29ccf176c719e4ed76b31863754e2ac8728d76a9a88a0da434cc329676a927667acc8d98e959a61e5664ed46bd4ed64236bd33c59aae661fca8aac515868795d9c518a32ad522ad7acd)
(br 168
(k 7 11 0x166d31675dd4a4bd666ea745398e27c89a97774e9135545bc7f89cb5522e2a58794ef0aa6b2c4e92b54b0d2e4b54122665a572f52d66c5266376565189d14a6eaa41e51a6aace965dd4d374a113b52e56b3acaec6393e2976f54ece2cec22cd132bb6718e59cbc59d3e7f166ab959854b692474bd0dd234bd599548985ec4d2b97d752212789dc44f9fc658c3638a9a6ccb4ad4b59cbd3acf)
(k 8 13 0x13acb17609d48c4d969f13a618a5b0ca5aee86c713b898a2a769632d4b97acca0ab228495acca5ab343678cf539412d6aec4d8a0a540e056105ea8552c329cbb8d8b088fa08812f54218a53cbd22b32ce294b36288d48d4ea96982272f598c71fd3e751a651865cbd66bd0a92cd866794f44cd328c69acd7a0b3a28b397b0c89a5ecf1765492f59a3434cb3959139da36bdd0a8497865cbd1a5285991b450cb59cbca230cc727d250a5cea3a61166a134848cc72cd428d0fe97a96b36116b19e5eb2d4b8983fb3cb30fea5958b32de32d3e7fa1d053b33))))
(k 8 13 0x5c4811965da446789d9ea3e9b11b16b515d9614eaa419eb32ee661415ecccb8acca0a5e9b898cfa1b144e87f3ca8214e62d04a9408a353c67c4c599463d9571f488a92269b266898c533e874118a81044a6e2651a5e9163d74a58b35c54a2d4b3af46298e59d867a27b61a384ed6f62c4c62ae74b02ce76a5c4d4352a8ecf14ba1b76a349123b8a82566a29e951204375478ed25525347fd64812b34129b492b2235591434ad52d5a88cf565022a31328e8353598cf23f4d177591767118a33eb2810cfa1a763145d9469d16e388bb1c58a6d5281d4cd1126d4db3cad99659b15034163cb491867a6e8251ccf29c519221968da88a312361947595092ba0a757a11f48b4cb7142ac8bb2973d91a832b151586b2136cf2ee83530a8dc4ab8ed256607b196bda3d64c3ac217667d0ee31d2b64ac4dd2d9e256a55dd058f25))
(br 137
(br 146
(k 8 15 0x91af4a7961a4ae31d0a11b64eed2a8ac35b0bd4b966b084baf4b3509a66a296b09227f8e85ecd54b5845ea86b33316e4d8969d54a29461a5c0f691a76a1aea8ccd2457a14ac314a9b6384dd05515c456896d058f67122a8d7512187352245ed619ac8ca0a9425e6a8e9715054ac723aa098e1e4c32b6c79aacca7a76b9a8225d87097b9a84b0cec4bacf41ad8b0decb8ab34519fadcd450d7646bd4ec7c5c68213aad1d66a2e3414d69e61c8916a35536a59d8ada77355989d9fd452cc9aa8d7a17f1d14a59b4cb093eb49464b8d35295b52d6735999230b3a4c767aa72464d4a19993b5068a14333287456189d658b5282a1a6a9d081968a54e92295a6d8e4ac57cd49ac9c4d6de4d64e99b2d3e09dadcd42974334e828e8ada86af34c31d49ada766b6712b295a61a75b5054b2b69d9ad3c54c4ead35b9ac9d66cf)
(br 142
(k 8 15 0x9e94f8f8754eca533d7a4f4cf4fa7425b358faa425aa98fa04599364eca5d9e6659c67cd55d8f88d5a40b3a5dbe6acf1666d93529adb6996950d4b4ec7ee2910b369a6a26aa52cd3a52447966a79e935574274b5bd92d9aabb772ba9ada63e50d5d287490754892f4ecd59f611a66293a4896b9a9432e3370b7bdd855905ba76c2ac94b772e2b0da462d35b62c2690d3489675853b7159862dac62e1cac966566d226cce5a53b7b52d8e574db13a275b6d31632c6c7b382f54a59a04b52743fa46bac509d8f8db32caf276cf3599d04628cb3166a4f8a0deca313acb5e82051b65b158e5241468f3fccc69a9c4ccc7a7899e0d71b392d1b733d392d8dadec517ab7c7d4a23ea4a9636d3ba0dc5665cc96a83710a5b1e3f6723ea094148d769a6e89b0fe4dd742d56626d8f4918f5916f4b676a587f4bd3a32d6f48cd59f51)
(br 154
(br 103
(br 89
(k 8 13 0x2bc6385ea8425b4149d36505514f86d50abc50b1eb61aa9b1a640936a1979e411e552e8a8a66556e8a1a685d4095b2b72f12fad869d156199d9c234bdadae3511a6a7cef0a143331424d9962a355adcbede2764dc7e869129ea8aba9395e2457a4691f59ca094f297715052258e66551421ec772f5235d0a199b0eb6584aedc43d94b576e2a1186aed049dabaa0942bd171564c350a368a0912a9365e94b410c3b3dc5232564da865e9d)
(k 8 13 0x28aa1aa2910f21ad22a12944aeba9d1432852252c7b4ae6633441a768a9712e4e88348abc479425289592c834b84cd435929f2b28250a3d3ac312e5283fa8a8f25d3acb2825288f294a13c8a114f95a3d3a4bd434b46695a1b65a8125a5698aa51592b72d6297b2b3639796b1032d93cac368634e89d50d1a1e502914db1c3f98a5155e2c6c52bc7b29d41968cd544d54b48f938939e459ec6a8a444cd6f54d273f88da2a75969f))
(br 98
(k 8 13 0x2cc4681d53b54e3459b1c1d55263c7e5a53d65169b1a5b5b32c25f5b96b0ce3712f61b69d99861af636a689dd6c4fa3430af52e2a49d13b5515226c9d4f83ca6d8f2d529675117a4692e59875354368d3ad8cb4b966bdc48ad99a2cd5b3351b3b12e65966bd4089d2866aa348fa8658cd32bcea6ada6e29103aa9c9f13e1e54f4d3d89d918a7528a52bc4bcadd9cada8b2b5ea5da610e9d89f36d5147e9a7b25c63895cecdaa54d899af420c9748d7a9d0835e89748d3aa961a8496897d772a56caf23f2d274cdb88af0f2389229d167add1463a8b592a743153509434e94348d757b41)
(br 83
(k 7 10 0x1612fc870eabd2a225e7b50d344ea944794ad329a4b8971ed52a30a6a76a1699aab307ba689d89da29364625e9d5284ba4771040b4ca391cec9192e1d542a8d35520c679246a69412b67f3ca0cad29a9192ea35e8812f45ea0ca693a4ed4d46a45671f)
(k 8 11 0x9150ccc832dc374f21d4630eb613d8478ea799da8c8da76c30f65b9361066192d535367952b6c21c7352879618a0a9536c72a21ee9a9192f5298e20d6e4ed461c48114b516194d1aa6d9ec914daa41dcb7245a6234bd091ad9e448cbd6650c59d6c2ceb6792f6b7cbcad9187f31c69a472f52943142a8d6cc7246528d330d52282a563dc430d52584a35a58f3b14a29497ad8a08ea48e7e46bddb846cd3b8b0c54a1c167511baa1b8a3454966a51662cd2e244971feee33646bd418db27c50acca51864b8acd444babb4152a1c43853d06c3509411421ed0661d6d2e21d611a74152941245510d3236b6a159af4a2ab6438bb887add3ea237434eb6b3488973742358eb350cee669d))))
(k 7 9 0x91893a77716299e811b60db8faa54b4d19ead96e47c4cb1456d8a81b893d27ab7b097118a6d971598a7ab6c59da96a359286296a209d63a9416b53598792954d6d89b1b659a958f5b629672a2a1aceb52ced52e361143ad8c513b6152b1e3f41))))
(k 7 12 0xacaf5512464ba846195f2bf592b335a1ccc9e93da99339592b256832573355936a71539a9675493e04b66aa53f9ab5356d4e1068d294a9153b3a7d964d4999ac912a661d9c27e6a3552355046d34a59aa8656bb1b6a1969b391b2973fa89412a34f4de6624652db73d2ba9aa6f3353830e976715199acd771d)))))))
(br 123
(k 6 9 0x2cc629562ad5959cac2cd569bccc5e64ea18ab11e4ad57690a1a2ac3599a899a3cc52fc5dc7c5d88f55cae3b172ae618b7122c5598abaec1fd56a9b2c65b0e7715)
(br 138
(br 164
(k 8 13 0x4ec559136385e98e51d1728ec7c5b2d1e19acb18ebf18f13bc85e912c888ba64bd66b2c63afc63c4eaa54c5dc3c2fd2287a2c4f4bf5597665ccc5897e2ecbf2acec4991665c4d672724e49e1e8e89dbfd2726e938a59990f49d1d9db1c9b8c719a54d6355999279dc5d962669e97e4ed3d9bc5d7618f134ec54e265f90f17f33b0a644ed235fa26812464ee6648c9dc9eba11eada6a7a10fa998f1321f3396ac566c517a618bf1533fd325ed6d6630c96955a991d254bdb098eb3898c321e63ace76b716a9993344c93a1e49e6e89a3c43e67672277926e5588343d1e5bc6f626f221f33b392719b53aab2c9184ed1e814aa26ad5e91d2551324611d2aa64818792344d6a29a2ac3d67204bd99d8566d3)
(br 172
(k 8 14 0x2ce247779e88edbd458fb4c5162651e3eb7145838ad9970799851d1ecb9188328e79156cd2de99abaad0735da563e0ad2eabb9d93d69c7ea2177230955dacf1f5b89ea5a5aa6496a673b17a2f67a1771f3fd2d11f9da0499ac22ee3ebd4ab4c8f923a2923ab89dc4cb1254bd87add67532be4cd2f5748f2b691832d629f9dacc9994abb62c5c3fc97abb1722ebb2f647d5f9991f0ff56ac676b36297b4ed6e3fc515755863e4ce0ebd11f9191fa98afcccf297acda73f155162b36282cd5f56d550f9d91d044ab6aa60ccf8eb14b727692a5b5357626c7)
(br 76
(k 8 14 0x10f154914997f2313dad99733167898bb8fcb4ae849409ba44d97272aa879224b4c39d8348e648a2e46b725a47d2d9eb4c91af6939275d8a76991f17e97d14b54cc8f927979234cd7f7959cfc5fc286473d30a4ce0e2ce3f894fc197072b665c8d1fb7d4da628ab3176a130a2cccb5f6661a7379de2466a26b8a8f534fe4e0d6a10679191f9daccbb5baf417e58acc48f12aeafe5c45ee26e6cb16665cf64e2451d23c99a469722c9f24ead8cb9d8b115b9dcf646b31335f90f4ce7a116bfa293d9baed8b17)
(k 8 12 0x8ba5462a7e48e2e812a6af93347d231033f69866a27534fe4ebd2b621f2d8996e5564e12349d628fc4c95408b747c97a27270b727b339b99c8fdbc9baaa5d5678f955998d31a71fb7d4d7a102c524e2058b3b1372cc8162c8e2e56d6b3fc47d6ec311f59abe2cd8b331264ed8a2dcee4dc2556e7713f3d11665c9eba126c516649a2ccba9c4d8e2269fa2f2717d5ac8fa476fa9b4c47ea633923b7adc1a70f554b399b6f12ab3226c7a98af4bcc316a99b4e7e2ccab4ed238ba06f289))))
(br 150
(br 139
(k 8 15 0x12b2ba8f296b325608f95b0e7a4ad764ad4b93d7c2ae662ac59588cb498595d8a5a4c65ac51e0ad4752ac32acbb8f856aac12a40cad1e4752b8fb0c41d2bb3a3ebb3f8cb22657e577912b5897d9eace4f51133a48ab2eeb62b4cb2ae5610f4759620e95ab4bf55a74898d59592b99ac49594b65b3ca596330e56bbb3855cac65a573329641e56cf478ab4ac932b69592b99ac42573331aed6630cab266bb1564cd76959fe3f3527a2c74531eb6565494769628b51145568b9b8a3b0719e57c83a1e664eeb72b14a264b9b8852caebb3d13e998669633387d25964f4b9524a9a8a63d64acc1443d26474694c9e49991d5aa46bf112acab64ae922fac56641410e9d2e60f5715b451519ec3d76c5)
(br 99
(k 8 13 0x31657338ebfc8fa6614a23c24e92a558a7b4326aa492b5258b336593b27a5b98b2b2862c58b335991f1625bcad3b0b12de5655a774361c3c577162e49ad64274ad40a258a294a4ac67a0d69f2564f9fc87a56b129223a3aa76b9b3a5e30aaec76aec5998c52247512e9ea3eb7292224d22969998d5a3155b4f53395ac5664753d11222d4b5b8e210f4ad138511d44dc5021625b8b740a26bb512b633cb19d8cf292ada5d0c33c5899f4faccd5862544fdc462c744f844b153d47ed68b08962a7a43e66cb071112a4b161e2d57f3744aa953f5b16a5bab2a4d2d2713)
(br 89
(br 135
(k 8 14 0xacaec62cccad8afb4cc59985bae4ab3567a850b7a2c7c5d889b8959408a198cbe61ac437913b88b12a28fc4c2c56ec34488fc4c4e956225638523e226ada260a225637112a5869e5f11f5bb0ed22b69dc4c5da5572254899624aadeb35312b5b9a65384e8a725572d3999763fc8f17c89aa6b962869ccc54eb697b15028e8bb4cc9ec9cada56b72b6958bec558d249995650c9f5d8b14acbb37895a675f25699aaeb335)
(k 8 13 0x5ae8a6ada44753ab91aa26a9f5ca669ed245feb68fd4ca4a572526618a9f4744ce972b5c8835c51d2672b6a95147ca8d5cb5a9a24a793d6592b47c959574ce92c5256d34c86acacb0cd6be9dd644ad022253b4ad6218b2b999432ae5ad442b2c595a87338ebfc8f82258b512b72547ed247c51e3ec5ac91f0d38fd667e0738fda48fd666b052564ce6a52c4f53389a244c8994cebb592c4afcd49594f8fcfd8a57d3f1728123e348955c8a72ee9247e7e9924a8faada707))
(br 149
(br 69
(k 7 11 0x17fa2d9c5787f5158b514f4a3bfc34d9e34daa2e3517f93534d5618ab11768fa76558c51573534d642ed8a99a28ff13b33eb24cd14ab3fc1c58861d9cb8d8e0e418792258a2a655ac67a0d5acb4c54c55c1c9969d9c5c53abca92c5ad95b2ac4c889b4861a54adacd4e3f0f)
(k 8 12 0x2676723a9ea668f0d64b979516a252d279e84ed9e66d3153a59599a8afccd3a58b0c999338ebfca1a6a4e9729985ccd68a659432925cab335619331063ab3c47a3eb914e99b5447d7247ca74cd15a70711f5b84cc7d4e295962746a9fe2253a870d34cae4438ff5894aad5d89aa04a52ec7fac458cf42e6862ec9d54ece54ebf330812654fa282dd7283a9c7d870f0b918a7f173454f49a8b95d68aafcce264cc99ae4ff043b157345839334f44c9339aae42c53a7fa961e4cc27ac550c62d164692c1ca18ff999499e858a6a870de9aae4d70f5d93351499899a29aa85145aca933513a26a9d1f95a19f5b19ea18db3340c3da64cc428a758875275519a85923d353dc3c21e66a1c1d569f))
(k 8 12 0x4150723a5796e6793347da6294b16591f2a62750732e670f5d8ff28e356669d15a32e1eb126621eb165933275a65d9669229487a9c43d4ecb15ac310f6a9febb3c9332cea9d450743c30e2643e6628ecb227338ea7441eb71f23e7f93350c2956799aa75987aed7244c83a26792a2a391399ae4a1aeca1aaca7967a185d9573350e0e2c26794519e4eae59669cce276b2b25a57129f632b258e92d389d6d3f35)))))
(br 142
(br 159
(k 6 9 0x5a4ad0d58facc34cc7b4aa33b26e17b59b14d38fcccac9595d92ba5830cb3afcae8e18b2b4de66ff11f12ab8d46d234cc55a949166b91962454747da7690b369ad6961aa5cd467707)
(br 153
(k 8 15 0x35459899aaaa2a1aac5655da198b370fe294cb3889d6442ad76618c689aeaf43163eacb1ca584e972c32cc44b02cba18408812558659ae6a21735d1724dcb9a1a04931aa2b35d5cacd8a50d510a54c89d356b35d5e8932cecb1974315928751189c2da6ce2045cd66ba59844b2c8bacf4b49b158e0afa94a8a75867f2d65546aacebed31a63556759967639372969ac5958d5584af8b32cf73b0da4af859d734ed86d232d6b18aa1d66bab99ac4c558b4b2d8a59c41495659675cd0e2e4f551065d9c6596713b0da66b0f0abaca26157439a9472a35f30ca5aac4c9724f95959aee56ff)
(k 7 12 0x62b2e7b431435d95758e7a5dd5f58d6b2b34ba885985cacd8b4bb4cd431e7a1666289348cd335859c8c24d67134b8bd31cb361cf547b4d2462aa29d8ab52cb0b13750cf618b95dd4687170b3b4aa251eba28617343a8b2d3529ea3d261e256bb12b5dd1dff27)))
(br 154
(br 159
(k 4 6 0x4ce3e556b30545c51cbd8fa6645e9707)
(br 147
(k 8 13 0x4cd2b13f1320a89d4cff23e5e8b5c4e7ba50a9c3d5a850c721ead4299b512662ed474cc44ec250cf56616bb1ccd252268bcac48d33b09475856b63cf6f227a99856d46ff130c79ec158a2a70f44e3e0ab66cad0517f65a57171665ad8a678c533ea22ccbcb1d6199c4c19b538796b5fe271f3cda45689f628a519eaf98a9f9e96314a569614fd56666991f27c4fb15660ad33491a2f3d4fb2c57c9f4eaccab0cb2ce96bb879feb91579e9338993d8b92b167172c299c4ed349)
(br 153
(br 164
(k 6 9 0xc5568b19e9531b57a2d72b66c3c87c5c6691733c7f9653a2569d589aa28755354c75ec4c1670f918b0c3e2e4f4a54ac8bd8e2769)
(br 92
(k 7 14 0xb4ab2a2d9cacd6c2ad662ecb330d2b1f51cff286a5a5e52f122846fbc98a47d4b566d24be8a2ad4b5645599e8bd0c559972f0d5b3a5f5128636da67a47c8bd44a5837b0e7b690bb43a953a45d4b23ea8a9422f45b3a5f7d14b4bef252d59b491f57e8b6d5684faad9b0f2ceb08c3b5a9614a9d33d9615a628a54ed9c67abf6b958539aab30c5af89f67b2ec618659996b5d4428586408c32c2cbb9d76ab13)
(k 8 14 0x50d2341c31d9e6f0c752e5691a3ead12f48d13b6af4b18c3a992b63cf4a9a562870f44ec648d1f56a1489a3e3fe5e3fe86cd25e8391f5691f66d4447cde52cafd0c89996b6d867a47d6d23e89a155a2269f2559a1571f5e85859713b1a8e27cc71bc6aaa6bd2a71f45d13958bdc7c61b2c5ea9c18e47b2d3e2beb0b2c50d2d671316b2becb89d8d4715654ca5d157a28ac38f9638ba272b34da4838a998e5e8bd5589d2d2bd5ddae3e16d4e8d35697b6b18eb0b2d4b898d53fc44daa7fe06862870f2c227eb6b58b3af3455859713b191733c2f6d26784398abb2ccab6ad9c2f5aa47d5661d6c13eab30e1f531aa5e4c733cb49675f898a8d4ccb0bda99aabb0a10a14fa9ea6b4aacc2ad2d387dac43daa7fd0e5613aa1b76ab59)))
(br 168
(k 7 10 0x53c58a3e2c51756576c329e5f6f6564ad2f6d6d3162628a127ab95a54e2bf5915ab967d8cb395959c979ff5fbd8cf2cf2fb197d172beab4bdb5c4c8392f6293d4ad8625ecbb1907316274b05eaecbdace3e5ad4b898bd354b589f4e95a2760e9ed665753)
(k 8 15 0x29f2325e20e5eb0e7b430bd67a7a62d2c95a269e94e29cad4f58b6318631696b18c723f5356a1432e864aec631696cd0bcd4ccd8f883d4d570c72ad9f639ed64a59550c797d0d5a668ad3363e52d1f4be8e2ec9527ca70cf50956314bb4f94e6d13ecd22e66b542ed8631f1254d5758eb2a59eae44be8619ab12ce62a967a25f43a3d24918c3a18b0c8c666be2ac4799ec3b1cac2e5136595631cb0972cb162ab3385feb37b58d9f432de31461dbd1e32d56638c3166d525665aac62b1cf241d6f23cab31e92176952cc62b1d734b9e8a191e63cf49eef43165631686cd14bbb97f50ec749b2a8e2d74351c5cab2274ab2f2c0ded2bb699a09531d3b6d5ed4e3f691538f833f7fb38ad2f5771fac82aea71f51d7345)))))
(br 146
(br 159
(k 4 6 0x69c144ac2e56ab4d2da707)
(br 147
(k 7 12 0x15152d5f44c6596a7fa2634e1e34cb344c5e9630fbad4ca8c5c47c5e97669d1ea644cbb959e4878b334d718f9711514f6e2cb2ee2e14233cbb2c4d633d5b0f44e576927a8990f44ea633cbb8bae44f547878638b3a5c3cd5162b7256baa962749)
(k 8 17 0x52c930afd2d8665d0c63855a25516a94a53825c7f11783619a6ad8c3a5d445c8d5ac86ada559156a152d7c34d4b61d0d9e0fec31863fd7c5a5599e87fdd6a34313a61add622a23c972d529630d7a2854a2dd63590ab568bd61d0d772b0a1db55a2b6a250cd328f513c8792b42971350d87511a745ac8678a7aae3ed303cdb4bb2ad438f88950ea2c3b48a2882aed3e29f1f5e90551d56d3061a2d2a27562b75995952c931121128b24e96b750d8e2b266b4c34d5b694f45298e53841916c32ad9e166d550c528c35ed65761136917a9ed65635195d4c5d8bb2cc5e91e3fb0ccba88cf2ec20d76870ab2e4c7b4aca31d53a8b0e8717147618b3a96d2166479bc54ecea5698c354c55996698c32ae96cf16252a8e61aee86163792ccbb51d6f49)))
(k 8 13 0x13d3144ec89566aa2ad59555a7330b6d46862c626554931565da6489ad2c52aaa3b4e3f271624dd1234ccb566c62ec4cb4e3e5ac4de3eb726634ca2aee3e992e2a3da64e2d2a2d653d2d617659dd5a62b6ab330bb8fa8647d794085597643ea34352933b585e6dad332e8f27a9af449aba17faec4e4e5fc62c3d478f92f2263163f33045c4ccba9c9cf255d5d16e556671facb1c6298659a765589bb144c977ac9566ad0d7613ea99569328662aa3792862958a990bb19b75628bb2ae8759aa8c52cc659ab43099b1543658c559cbe1e11221ecb315328108b2c74b8993d2669e9c450e1e7918a992a68965a4cbf9334f455d0ed217655cf532a593c5c4ecb4add762f5552dd865a5455c5472b44eeaa51cb7b48a9aec5dd74ad15d5d95b45acacda62cc54ed2d39382bb5962aee2f3f))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x8000880008000000000000000000000000000, 0x40280000000000000000000000000000) :=
  (br 125
(br 144
(br 98
(br 73
(k 8 12 0xbd27eaf0bd9f9b6a7165b997399acc3da1641499d751a9e8bacce9a28d4b4cd7a0b33da167d4f4598fb4d0b3294f685c3485962bdb8a44424ee5787f5990b16285d9c753284cc2d6a20433b6cb32b69293cd1123051b659dfc3395e84e351aad2829a9519f9678598d4d460b1b454f4b4a0a2f4b646d649e93faca6b71038a9cb78327e9adceb613d2b5b25e8ec4495946b2c214e2424cea71551feb259e829adcc9a8a59ee0e96564346aa554d1a8dcc9bd2c57aa260d6e669f)
(k 8 16 0x2949515a4aa9c86a7c3b8773d84895a3d9dd4f232564885ab252b53829cce8519b566e21aeb6af4fccc5e96542d924fd5a27b8342cb9cfc4a9974b2bb3715ea8ccd3e57c4a94f4d506562ca99cd53f15aaed04a0a6f5727e57d173614f2b28aad24460e6e9f2570a504959ec3fa669f0d6595293f95799e6c91856a7d6b851d93f4a456d944ad0e4c9dc9f955a5a564a74610a6ccdf06db192488af95a5427ea75cc4ae6f83b294594a66bd0fe85ae629737c19254de669fac8bd12a5ecac5ea443790ead17a4fc855a90946a7cfaa31254cd22aa87f0fead03d91b673fa7d9629c556b33357846ccc4f9331f51aa311a4ceb23e9dd7ab3))
(br 88
(k 7 10 0x15b5752455d5b41155166cd139609a6adacccc14959ab29166d4469868d551a4e49166893126d356c14aa8cda88a8c946697b5599cd40d3adab5965a8a72cc32d16ad123458ad599f448e72a9669352d61969f2b6962b49faddc44faea22c9a92a9156d545194959cad7b3d)
(br 83
(k 8 14 0x51460d6c64a0c548ad4297a60a4c2f50a3267e32696a3146c18c930493b9939adc949c9063275552caacfd46cd0a348eaa0a3c9af68a0b9306cb2b27c9f93fadab50a56d514a89f13f64983195560a27256a8ca494691a0d9ad9125529232348b4955a1f44aaa525648a5535492bd2308faf8cb2be96a32925aebab3668b5a96670f27d2be9aaa45494b2b7354f88baaa4c22eee1dc8b46c8c3072baf845a0e96a315f9593eb35ecf420ca3649651933d4fd5a15ec93054a5953f1924fd24a29925deab3d5e89eaaa4faf66b2913e293a964ae229219b49acc9535b992b5ec5e90d60a7e9617bbb9dc5c97a60a7eb733)
(br 108
(k 7 12 0x13e4aa0a4e59aaf20a1dc8357aa4518af28eaa5554524c2bd269f10a515559ba8d7a12949a7d822144feaa56d65a29244988da2d9d962ca28ececb15e4dd46bd9e81528729506af15e10f0b9fa8d9aad0792bd3310a2a35d4aa8ecab9)
(k 8 14 0xcb13eb9060a7d729517292a941338d167a2a7a7f658b2b2d0a11689083649d55e13e64a142ae8328d9260abc59d5751b2e4aad10a5cad42548922eae5588328d9613220d0ead0a34588b41883688206ab594a9d49e99220ca322eaa659a28957b344284fb2e9232cf227a46ab55222c54a0c5ca8c9f3a845abc23d577711620d3f4b26619d068544af464aaa528cb2bd5a554750c95555b3d5e8183555694aaf13e3a90a5254a526aa5567abd44ca45153d4fcb3aae34eb6b990b255684e64aad6096a48c751a29129a9f0852592323552ad5e9551664fa945566e9fab468ad48591a56d3e2bf2321623593b389eab53f5baaaf65242c278ee8d0753bad4494ee52d55435254fb045353eaaa6a27caacd56ad115e2d6a25544ac352560ace6693)))))
(br 140
(br 148
(k 6 9 0xb9a1aaaad3044693e5c86cd567a2ba75215469d10a27ece286a4d9555519822aad92ab4514253ad67abd0c1a195d1965754f632bb559e8a32ceaed568ac5)
(br 158
(k 8 12 0x2ca46a8c51b34bbaca46b2c2759229d9aab1921423ba74f629cc946abc56c9557891146c91229553b1427ead51816b2556a8d8a18a5aa4caaa7ea48e6a32ad6217766ab428d9ab115549963605554fd46c52aa518f6b553b6c15a58d8d9616786a744896aa76496b287552d70d16aaccfd8a9f272499a62ac7d669496a87f2ae9327f250934fa558a3353f525624ecaadac669aa5a8c52d6bb6353acc2344aa8db2255220aed0d465713a2d71b5b15d4fd46a76484f94e31546d914eb5b88d92b451abac50cd53aaf252d456ac4292a36c96b65356c624c27526cb0af3349d8695f9fabaa7055a44b56da7eaed6eaabd)
(k 8 11 0x14541a864ed46cd11a9f27ea2c34a29555154ebd05cd35315161a14b5a6866ad3456d157b65059e9b0d5785e9dc49cfc1e50649b6d4e36c82cec868935ed353f5b051b6c49a7d96514a0d350d28abd27d4e50c730f6af04a8fe539ece69f15e1b6a72bc6da46aa36d3f27ea72bd5a5c45b53436d228493f60d653e93ad8d116a68dc456966b19a3410b514ead5552609f2b69b0d51d0c0db49d6ca71477f56d16cac5)))
(br 130
(k 8 15 0x1514e50d2735d4d4598ad5ab4cd5151b3aba9fb242729d272a96590d15f5d4fd92a70952d67a508254a76599aaf3061a28c4989eb2546a79fb646095228d3d599a227448b34549a73d9aac492a6a29cdb14a86a7e9f0b4cfd3eb59e8d9057cf5b2166a7b4a4450c93578d95a5224e93b9ea4a2666a9f13e4fe4ac9a8853a7c53aca4fca74fcf45955acd04fabe7a3549f126bbabcbbacea291306b230458d3e14e9f9fb6436cd12b2b3489595a4d93049fa6a9d4fd4682c50a2d9582304605654fb14b2ae6b1acea20b4a8ab5b889f556ba932c5a227459ac459b4c58b44aa93ea08cdacb166b33)
(br 132
(br 158
(k 8 12 0x53a944fab6aa5742853eadb1b2c2b53a2ca7529451a554ec9139659633254e34c64a9d5b25155146a6a6b77051a555e2847d59d953a1473f2b35d135b489551ddc22c955795d59d954e152449d459ab562cd09aac6b64a89d146a76489d14652566b10c192aa3afa9e56494a48d953d944954f870a75198329e921b2a7aca5429caed950669d6ec6bd09f2554ea195b2bc4f92aa1d55260d6ae853d04b32b06b29c53cacd24aa44496ba09553d7686c92ba25383359261b2a53fa7c2357a1bc8d4fab54646cb1aab5d0a39ba4a554ca13b51cdd2546ab566c5)
(k 7 13 0xa10d1aab552513e1ab49aa84fa92bd2b64feaaada6b64b3ae2ae86493ea39f89f09f9ba7e93ad859d653fa88a72bc49857a7523550b11bca149ab45a6e2aaa7cb4aba28e5612aa728caf2bab3aa89328d3f5116621546166cd276aa2aa9313b59ebaa34fd966a09f4e89db2cd682c52aa6294658c51d9e7e3145795b4f8c5aca1c324c5538c14fb6cb199262a8e862b4b30b156af456aa2574adaab166b29))
(br 148
(k 7 13 0x29c850ad9eaca4f55e751665ca2c58d9658d8a146c958e7ea4d9c50a7e5e97210e51ab44f4afb1b2c5186dab28553af4a18a32b50ab9b283da9c9f27ea1a8c99dfc3d8a18e73d538734f943143c9abf8159547636289d2b6bd15b9e95b1fd925eab6aad91a25c8b94e93362828d3b65166bb88728d3ec5b1859a76ab51172538a34f59642c9f5e85693e13ecbbaa8d0a9a93d52aa44c6a22ce9227e86c1)
(br 168
(k 8 14 0xd92545796959b146092b0b3545c8c5519562e4a36c8acd9420d4e55ae4b35085958a315a34d4d46688d62d655f2b0c16c8d1306662b35b2b25cd33508cb815acd1628254d56cae45a53514759578a30e651d65b229d0a52c854d53ac5306560af5aed250b14355725ad8ad9306e29f1722cdaa296b914b6cd0d49b2933928d914ba6d94d52b22bc99aceee6aa446056b6c93a27ad9aca7d8b631a21b2cb3455e6089accd6755)
(br 172
(k 8 13 0x524cd085569522aa50ab4aaabd9b450cb54851ab4ab2aa4aa7eadaaeaf66860ebeb5ab6576c62cca39f89ada54557b34648aea56c6a953cf49f95e2b4af8593f2be7a4ac6355b5b143654289fa8cb2acd9ac52b69889f27a79c38b914ebd5343148d35565539462d6c5146bd4fcf6c650c5c9452572e2554ea30bdaaa4e7e42c9bd6d3d0939ea936511a568eb5509f5091a42d3d62acaaaa545092a46826a7ea12358a1432b12b556689f5548d5ed155ed9)
(k 8 13 0x15d1b74513b4d146b9d2caeaae51a97330a6a7546a182853a57d3696d925634c56b26ba2bc53af5b227d2b0bbd752a52b25533d054cf43a9273f5159627acd0cdb8d154228a49a84b39993f16566983450adaf4cb2bd9a355454d5533d0c1c08c1b2ccd4e2cd2b12bb4933451714ae8ac1629433555527f5f4c49f95e36d83450f29f8cb2b653b155e145518db42a9d7b4d6cd84183639f8afaf45edc68a275815542cd2264a8d4b0632cd3553b36662caaf2a4335455955ea1033506bd306bea6a9c3553eb96c84a94a7d14aa919a6cdc46a8d51ab5f54d8e7b49))))))))
(br 124
(br 165
(br 93
(br 69
(k 6 9 0x8712a50a6456942a586b042661ad111e43896c64f227b0d46b54a294596821e1b45ad90d284869433fb2850c8c91b567abd)
(br 159
(k 7 9 0xbd0c98696a9b1925a956a317abc8c655a0c15628593834191d434b8a1a98b5490b0536670955e88c9a6d52c5362944352d464c655af506af11d488c93548eaf6ea2cb3d5b69a356762f49acec2d74621b6d4f75e2d4bdafe0c9627696ad44b50d60ab45a94d869659e8b5255498eaf5568f)
(k 8 13 0x27abd1112f4d94a848af4a54d4f24d499e9c41abc9a8c9a68955e6b2296e3574385ea94ad3f919325370d09edc501afcc42ac5c54db0ccc32693658694515664d2535bc8c9988b8a9b6110e1128755d6c3055664d94569925a8b59ade4649aa9acc4777b17a435364352a19226da6870d88d2b4d52f4ad934b8887afc04964b49ad6ca2a6a2b49d33a5b4923a96c042f51e955584652a80cb4b2cf46a96b359d8bd0ceb5324225aa64a1c5a95a2f5124b10d10d438ff2d64848ab582ab1d89512d46a6c8317a23490b25366714a9a9718097b62eca26d194b4a52f4264a94491d4e95a2b57a23af82f65a8d17ac99da1c5e8a98c886a9592182ad2f4449e521559fcc767)))
(br 81
(k 8 13 0x12d08b96a84438f2af156b18af8e8af67ad46e89aa64ab9f91d52ae4153414651ea18b2d9d3f9e854a877528765a68b5143b2889287655685cdb4950fe214793791ead5ad9c549625593b2ad5a2e480a549d956ad5acfe5a4f42ae7e9ea3cb2896aaece2ae7f438e82965b674fc98942ad0ab4a92d4454aa913fa6aae2b65ab586b24b29693661a1b2889432d4f486a46c6165b38a14c67f2d25a4b52ab294a4c56b0d21a4fecb3d6489fe2d434344a95d336576cf4347891529499fd944fecb3d8e8b2a84b2ac42c6cb1d43486a7b314855abd)
(br 85
(br 159
(k 7 11 0x3c92a49ad42d63a56af4968adb896910a9148490962b58eb04476f62f44786eca5949586858cb56ac9182162914291d374bd23a8693dd7da496e345ec86ca3066a5950d1832d23a56cd4404dd4c65a4766ab126b215a92c5a8dd5e884a4496ad4244b5338b5479e48ec859283)
(k 8 13 0x64c24c11434352a26cf2672f210a4ad14c915ac186dfc2b61a8e86b1e5322d443b25364352a0c1a4adad7c3456a42324ad43de4868428c15ed963b43cd8609930dbf8ec2561a27696ad60221b3d2a2dd0fe1feae5acb592305351a260abc64cb46e945a4a7abd8e8c124260a844b58290af55a0fe594918688e89180d955ac1049a93658e95abd1655ec84595820569fd070d14b1d649492ca835e9e4a2a424b51286a54c6122bd30464a1c6497a2f49a950835e8c156a421bac90dd48af50e2b4b534cc92f52b81086b055a07f41cb4c15a89525b6523ab55e9e4809825e88688996a0cfe578af4a896b24968758ea1ac143a947767096ac60250e3a3055a163011825eab41830d0c15e90b43b2c76f68b))
(k 8 13 0xa51a2b11624c89185ad45a852c34a4cf486a7b634886b4f4435499fd963abd1652bf2d5a8752645aa1b7148896ad63a0bad52d42422d49677c1cfc4b7376714d5261a8ed4d929b1624757a284dd5682457aa90bd6ea5aad318bd20c2f5525a96ea623abd2c5160a15cc04968872c496aa592dd25aa192d58c743750a50864b1a7f96ab53647450ab45691d4491d54ecabd25a8ea761348e9e47616ea6b549b3ca68b90f28caf67a304b5868952e51928a9ea8411228507675ec50a2d9edd09dac65a19e4cc8449936b1132959aad6025756936496ad445919a6a7a5353d86a445a94a4353d4b57a83b189ea5abd21a404c13665a8d25a60a84101b398d5341845a1d725eb74484954c92149906b55693d2325a8a2d953d5ec344f54d5968a2d3513646797b456e8d95165a0793459e5ea0c9b5ad9e3aaf))))
(br 158
(br 173
(k 7 13 0x4e56332464b54bd0b914ec96a8a15ee7464e2c514b16e972143372424e4bb2b5432314286d257a2e48734c9b8bb69a84514cf35434e72bd17a69e754286d2557d1a2cac94517550ce6be1930d28aa1a4850c05931092c6d290e0eca0d517b65afb2461b75b33f2a2b89591455d57b5f9c9011b1362bd9c8c92edb2272dda2d7caec66cb67)
(k 8 13 0x59e7eceabd0d331662cf761516aacf069992d464ae922abb4c59d7c22d3f4186a8aa36a67b5698b3afeeec6bb1aa5384c57b5d559572ee9b27e2f6ee4e6aeaba18ab55e662f4ae9ec509a6932be6d55d69aeec78b0ad0914594fa311e254ee34ca3d1851ab4b4b267f8331ab48a5518ad5caca4fc98d757b8baf86aabab4d243f89529546b4cb490d9486acb8bb38af8c33be3c648b2b25576731e32450592abb3e2eae0a522dbac315a61ae4ae858a865a6eaf4ae94e5756955c9161b26c70b2be31aad58ece2b44dcf2af6a92912252b5572152514a907f598b359e832d1672346b55761e4549b22aeba8f0b28a9276bf675db54a194e559895764a31a3faedaaa50c626c2965ab2a8cabb3ab59258c2eebf230a15985c65aad2ecc9b3d957b3b))
(br 144
(k 7 14 0x429875d5b6e267d4d4117664d342ae6e5b455d5e722acadcdcbb5ccd426e5ca6ea71d12355caf2e58227eabb264a059ad66e45d4e3aad16a5d93f4e6d24fe320ab2d73a9cd6e6e4fca72d29ca7e8f26f316489fae63abd0a72bc9b4c4b30af4dccea62f67ea0850d6cbdab73716746aec5a93150ab66a284b52a68d0995ad7480a4459eb6bba2899b25195069ad5)
(br 88
(br 154
(k 6 12 0xa913bab9872d1baa504dd7d3fba8dd57c2c2ddb98abafd9e8a57d5796ad4928afd6c61d4ece529611822cb5fad8dda9d9d6b392ec3747b16a9ba9c740aba4d56c19b9ba5a4a32ce59d5e5aad)
(k 8 14 0x772ce769cd5c988d359d24ad8c916a54b76773f21634cb4de48f2cd361526ea3cb3ba8d31314ead44e70eddc8d4c2ae72569396ed649f98b4585ace4b3cfd76918d922c6496a255ba9f9712ce6e9ba989c90b7b1b29b028e6f392d57a2933f22d0aaba1c74a9a324e6b24ecaf153290bda1845aa743ac96950c69ad35b54ecf396e95f093365362521677bb2af557430d96e857b74365bb59bdd4e3b45159b397115b59ab94927ec94e445a7eadaf852942b3d24286168b2ce2948b2ce925655f9faeec6304c92b4a2d9c29d820b5b8a32a3649dc46592559762b5019c8374b951d9eeaa2ab33f182b39d855d5c6488b2cd5a566bf499196955c476ce9b15a8ea7e515662b516ab18f518ee272bd59cee872d))
(br 81
(br 100
(k 8 12 0x424a4c353111d4ec04a68a0de5014c64a4fd535361aa911d4d9399dd0c8588f9d8abc2ca1cecee42c8c919479433b9fcb43b95f9c896d267e2933f2eec610d2f6c3392729ba6ea627f2d0dd4b4b655a3ca19d9372ac96cee87831395097a4e5ba1dd3f969194b51d42855a170d2172d29a2765a8edd52a17b430aba1c752d12d4ac36ca4349da164ec9ba98ee8f17a2155b3192d6461cab9d8b21573ba1854e2c594ab9fcee9a54d392c73f157438689b4fd51293832825dd8c449015aaea14add4650147839d95433b1562d45aa9455e0c37ae655d967743968bb54c2f52d55d0e3b67)
(k 7 12 0x2ace4ad09bce4aa4da840ee76459e42b6772910b2793ba981e542429f49dabece2c70b69ad45a93f8e935475322a627eaba1c754ab9364495619c850cb69225b499f9435597619f2d15a2ae72dd9d8914e49c939b4a2c50e7eab27267cb42a672889224e542ddba84fe5a4895b0b2722846ece65b3b2eece0eb53266ab15a266b2b76733b2eeb2bd))
(br 74
(br 179
(k 8 12 0x5153523a5790b61951515562c62ae873902af02b580d16fadd2eaa9a92a6a3a28abd2d49b2b68597b10d36c32a29f93a51486ab6e8a2d9443522a2d249caf50b1375369d7cb29822b743a89650ab8ed0c61860c35775ba2c6450d51a68c32d42d67654e73456e85a95b0b9ad041bb591574dc186496a598b321eac1fc9b679cc8ca02bbb2824c8f61956b510223d862d556435494db2430cabaac8630c9b20ce6ad8582d4378ee8361c2c52602a8aeec626ca28a89bc8f5aaae872d)
(br 172
(k 8 15 0x32480a7264986dd4749d94e55af432676a9a6632457b74bdb088d25ac92f4dd48e32183afc8d334ed530c96a97b251925e8a96e8dd85d84205a6919454d5bb5bcea3c6995e61a6a4899211739156c9156c36e92d5ea840f225b3b5347546aedaa2ad5a15b3b2ed7ab31394fd923645ed155157e4615b0b4e4afac33fb18dd28b23a9855af417b39afcfd454d6b70d061ce5ba4669a2ac91d6e1a48cbda6ca285ca14bd48aae3b43)
(k 8 15 0xd5304cf2f4adaa62d4919f89cad46aaa426a471a25ac925a48af4ea1a7494d53f4252d18345b28b512d6497b1117a910bb26d925ab053a30448d76d5a8c34516c291a7e34c374bd85d86a6999412ed1d282abaa7852aea9db4272dda2a3b6124696d246e8c3a2a4b5bce856d5cb0d7c516af23272568f645d4c2eee73331a9cae35b8685ad048cd351d4b7168f15fa6939a2891ce66a5155b8c92d192dd25abd123a2a5b9d2e2176c1426ca24d2d4ec36924e53517a2f67345b0a841fcf24b5514cd1a8095a11a80b558214b25475724cc8ec8c92a932d5eacccfaae30d1916661c8ef646445c8eb62462d4bd2da9cb39d854d5b37e6ca4a5ad34d8bece54d29b0d2af2d1a251459ad6c2a6893a8c755743)))
(br 67
(br 172
(k 8 12 0x4641ce7622eb6dd15ac111d4e84dcb55ab914257972504c11bab9488b9568a0aa49d2c622eb6d32b6319168d5db542e44b55ac1b397b2175f1bb5b1734345aac1dca1234ad868ab6e91915b2d436ca13186a7454956dd13655ab64a1521225b151549eee64ed5bafa9c26c9db3aedaa2be4cda69b2ec4895aab42b2423a56c8d4e55c60af3434cca28776708cc757955e868b5584e5baaf15a49a9cb3aae76112c92be998c99d98cb1d9cafac68b5d8afce460a7325534365ba22d675dd16b6bd)
(k 7 11 0xa925a64ab4488c6bd10b69848ab6d35ea4c54896ab58221496ab51d5c8c969a6ca6a6aa285cb768216e5a246325046ec652db988305ece6d2d327719adabc8e9ba2b4ea4351d4b54a245724351d609392723765a32d9419a948ed157a276a0ab4488812450a2155a4ed4ac9139488a92459260af476ab2322e455ab65a5e94114a5cb4ca08a5418eec6354bd3245ec66b6bb))
(k 7 12 0xc9272bd17b2d2871d192618a14b57add1ba5e8ddaba6685055c74dd4e8b6a632d434679571d5685dc7450cb57a3748ea5aad23a96af50b65047abe92868548fe86a92bb1713767628616ad96b54ad8c9306761a7531539d8c3ade751e15356d7b39868b19192ae7783277651a733598ad0bb99af6632513a5684eaec80942ad6a8404a156b0dba0509d50155ab58335))))))))
(br 110
(br 81
(br 149
(br 85
(k 8 14 0xbeb10c72f8c931d0701037b0e02589ac5883e952cb326027f2965449db393d2a95a4b48692b652762852a224cb2855351b98b11632d1633b162a1c18a1a195e2c4952b4548aa56a844092a549ac21a85205423252a532122548164a7a38a0cde204649353265a32e12a922cfecf0870b92a97ece5355f2cf3b0be43cff06618aacb4a12ce9fc7496c359221c5f0a19ee0cc1cec2ca96b1f073f80c2c163512b29d1592bd3b4b8894b214a126a429429d2be0333)
(br 97
(k 8 12 0x1b34d2f4629b258a023d2034510136462a030920288a86e61d44357a5467a164087d5158e1925cd34754f862afa364ea0f301445426b4a94c628d90f2c54a84a9d54d57e164054520295999dc4aa8622c46027a57066b4ccee9b1362669b22cee60d3333c4cccf1da5545b9886b6484a56be332e6a9973358d92e75140545173888af314a180a559e444365024fd4501135534d64de1cac8a8d66123649fb16221e4a1316024da570617a3b9424dc450120345142888c92a71186a566737)
(k 8 13 0x109628b1a88c580d4ca59162a6a22f6ca0a145c068a47418ecb114ab3c3e942868c92c5b2425112835d3658a57d7352cc92c6a2152c5116a1808c52867aa715a5e8b2b3d9357d87a9886b6427cb1a9d453d9b82f59f53419fc5a94560ece064a57064f9f9831162f5962f94f53c38ad2e4954344a8d70132644536cbd4c4a8813661a314c980a745a67e27f59282264cf5662393b3e6c27c951ac80a6d8a2549d94c4a9529b64e1cde07f2d552d9434325725896b111222f4fe4a8529495ee94a16c8cebe13e5ec74b3a1ac90d93f89527d6a1b27f12d6ca557b11067932b5b3c05070b)))
(br 133
(br 128
(k 8 12 0x14918a5aa64a4ace9f82449d3e86b1d52ac325a2159e50ab4de089969164aa8acf2669660cb3cfc1d4d74b4cc35a7e6f55b1cb38b6a59560ef9b16a5b52c8318e43aae7e2524cd5c55b2c4891132d3ac712d25532c59aa7c4a68a52caba095d4ec2c4872965a9dd067e151c19ac832a2bfb2e6a2834b2ac968c59d93b65cd45168294a6b3fb0814acf2669655b1c4a68a9aaeacb2eac9a484188d2649aac4d7671928f2867aa9)
(br 136
(k 8 14 0xa5a9d044f8794892d1f4c35c8d325a3ea0455aaec34ccd4af8a52f696418bd27f0e0bf8720d56564994a97b29751a4cfc1bd4b2558e5252d5e8b91b2c38fe4aaf5065646194d0d2f46197a95488b292b9b13f365725ea0c19ab92f5074b4fd8c133810bd6ca946ca4458e2aaee6c5a95130e4acfdb38527661cc9aac6ca567e7d2c69dcb6ce2445297a58d26ea17ad918a364895a9f4448b5575324fd5d6ccb69631c52e1b2d162d9acd54ae93faa8435235da493b2ea4a551b3cfca8d27622ac952844d8a7b0acb0d1658697b5d29633563ae8abaa98720c9bb0cfe5ac9)
(k 8 12 0x2b4419569f15a2ad3eb11514f858ea240a7d530d149a88c7a08a28ab9faf5622ad0d17a2ad969ecfca2d25531d17a4894959d4b129544e248cb92d50248d8d3e145aca3491a6494ad4bdaa85ed8cb1a76a0cb450522418b3d0559aa95b3f8a8b10b19fd645958b52e7f5118a5893e4fd4563d045467ea0db441a96282a8cfc9fd158e264a8ad61a5ed54a989f5c97a13eb9298bd3f858cfd51a2d263ad914257ca62852a2845f558ab1573f4f9295e941153532aa4b57a4955349054d44c5d06ce27aa92f70e5452a55cfe3a4fc2654261cabb0ca4ba92db084a9573f4889d12b3f2aa9292b2d50d261ac9)))
(br 145
(k 7 12 0x22c952ac9e8c99c95194c1453c64489191b305b0af42f51e324b2ce68617b652765eb6612296cf14b64a9ca8aa46ca7abd8ed24584bd9c8b90c765a96d98e84592ac72f6135312d25aab648b0c6427e97516284fa5a5549fa2b2c50c31d1aa9d857a62caba5b834fd2db2364831961fc7b30d56c9163658e232d029f9494b4a4c999c34314bd32d3e5497335)
(k 8 13 0x1099b9569aaa49cae644448a2e6ebd122809922445ece6be4d4bd9ba9c18e6a407461529f2c4bda99414251928a3ec74529325692d5e551a4a7a88cd484a7abd67888cd418b6586b249aa7eb10c99eaf54f4b0414b137d642c4de9bca4d64346b21b376781426f4de1a6b4d91914258ca5010a12c65280dec86b3d564354513735a540a14edecde4453e15f7b47aac5161a26e77222869bd2a9b99b0c588508ab28553019a97a4f480cff0628acb0b14069783054cd602cfa98a113f1634994aa45ea1a458b140480967949ae7eab21a2524769b839f901256a78b2325eb074ba18a9254ab52e66d3))))
(br 85
(br 153
(br 149
(k 7 13 0x66a85391495fd8226ac14e9512bc52c2c9c8b5864e5cfe9fa889f60a9c125a4a7cfa494a1aca759a0c7142c94893932453a159a5ad44af1395244fb44c93e8c9868b5d453950a752a26a2553aa158c44a08a2d64a5cd4fa27aaf5068618f41282accf4a58a5adcd54301)
(k 8 13 0x5459254ab266955c58a8afed12a4bd9ddcd435ac3053982840582cd2223393a958589b11ecd254bd618619ac64a548a9a288a72551a25493930e0aa5b044aabc777b141446022029d2035166a7a32480d4421a752a274c12af110ea88a0226a86a7506154c139a842228292a9d2d7514189aa8511304d66f619294e50d91b1c2b64aa7b3580911434954f51221b4313d8095e26a7d256226b09988a0d3a444c127443535a88c926b01293114352a554aacd563731824e8b12bacd3262216d94aab512561b570a19a85466b49888a6dfe1b4b85829d82bd3443044ed565256e7335151152cd948cda4c36469f))
(br 161
(br 149
(k 7 12 0x514b519ac98e85a90eaf58d445a95e8494b5ed9252e922cf61544b0aa373b58b2b34a8a92afbe8c925ab19d93912a12b734286b33d5f1dac853b2454ad6ac8cfb3a5433ecf4b2c683012da2a54a16acf57aca22ccd3267651485256b22ca64abcbd8e94b19a7f3063fa74b2a5aa5a9e133d)
(k 8 15 0x27c66ab35525aaaa3acf20a9ed745559a254ad4e4aac351d678116afa8c7563491165344e98ccf578a722d679d93f5089d29ca6a3a6b23a1bc8b21e6c32499968a75090142a0c8ed2c969429d8a19fabb3d149a09498e8660c94e91669219010d6852850695639492933b50458b249f99282962a0ce496866ca466b3cb1a4c75524749fcf50527aa72ca2355aaa9295263b150b2c7453a2e9229ca99fac57b1b10d9c9413460221a94ce5011d8809a4b116286b3d162c4ad5cc23a23aaf58b44bdc68ad1a25ece6d22b466c049ca036921e0c80857c06ca5953994d6e7ed323a9e88927652868a14f43ac540af94dee7eb15e90125280dec2867a736389e89f949633f22a4fd62bd1029e97aa6b1c8aaae254b1a48aac54b15e86eb607322e5a2524ad2543014359ec3))
(br 145
(k 7 11 0x2aac7564cf15e6388729d7b1919e4e4344c194d558e304a929d7b05192678428cf2c52ac94e51e294a952e1255caad2c306969ea9c5495752d8ecf13eb18ed2416260a744ea9d3e2eeaeca6aa27ca9152c19c8678afa8b442f51ea8b063b352aaa4868d5d553259e19a82d5cb529282ab35514a43a9a19a9f9bb26530d)
(br 105
(k 7 12 0x11e952e62a4d1122bd2e6247066335882ce468d54a4c06b7672d22a3731a25e8bdc68b148e0cd6adcfc22ad1252ac92311aa848d0448d249aa542466aa9809011d88f1559aa8a9e92b67318ad1559ac05160a0c050e2830147e2cc1aaa556ce292575529ac06b79b9fc2c52511aa8b290ba0b444a8cf42c912d553358086714c5694928b3580d6ccf45812b4968953014f4a4a6b5b0aaab6871fc2e7f4b)
(br 97
(k 8 12 0x25a43142202cda4d6c3ea5a508de9aa5445447ac6b6bd252a68a6c466a4467e09d4fb24969355095b4fc067a19d621331d292acd548e89d889119f94986b24ae89da494916a4ed6e6b014ac2cbd9162caa8a86125353f8589cd9ca1808addec8b0e64592d509322247564c2caf945b594a514566721b683110a544932afb384ed0485cb53550c052a09557864e0e5b011935513a46c9aa2e02a19e9010da489ac9686d50a3a2d6226f2f485a2d632b)
(br 65
(k 8 13 0x912f4a71524157a7f11d688d12f6d2488a75acfca599a4052a2034b12a4067b679690108ec04d6379493fd9d0a22b675e9392530129c4e60a7f50b1c256cea58d12a464da433444a55924457a911a25ead67e2f4d119a4ab242152d6696b014fc2c80b268d85ab34c90e70b4389ca6b672844896b0b326cf4a896c04b28c931e02a19e86396a50c04528af6889534542cfa5cac0dd8e3f8c7ad89d4d59e2f49508eb44c94a8912d57b3f105a0aaa64b1c524af9f88ecfd520c99fc1482a974163c06365044ad246497b4b080d9d2a40696630cda585e90c3b43a7e162d4c74fcacd146396a2235bd3d2c4752d4d707670fe53a8432c8896a64a54e70b135c99450c9a8a02ade4d2a05f88b1c2d62295a5b3e5773)
(k 7 12 0x4fc53a6a9531c4e96a16ad14f8c111227491224d6d1050d04accec58d25a29f438475225ab446898c2d5a29f1922cf2d809512ab2d88b1ca49930d4ac2cb3a7e13a5acfd6220b3f0d76723a7d285354ac6c50854465a2250b06b2d1858c73244896a16b116389d2d5a21229d64c2d2a1ac7f282a2c2c88d44a88c92d55188d544ea85632b)))))))
(br 77
(br 105
(k 6 10 0xb513357932c5267550d6526b62666665b043599e306aa0875c92acf4ce730d1622943166a9cac6b623a4a5350db3f80922b13595114b9ac04589399aa44ad6782af299ac0666a9)
(br 97
(k 7 11 0x22a9926b292169a8a150d8e95ae4858ea95885a032b20d8ead26e4a61a2529cc353599886d0c9accd4a4cd3f2673556c14264cf80a8640450ab72b28667a66836393310195e1c99cdd3f3d14380a22b12be1054cc0509445b240509458cf42c6091584d5480a5a42d0d5a18248c74459224cc44629514b499ce6ab355890150c4c9112c5b30b4cd6a95)
(k 8 12 0x4dc39d6ccf0c54c90d4059e4387f21b593148eb3d2a1cd632b2a24fa5627d2b8083f13ec51b30d298c920a3cac44053e833f92b26a8367d2c475524a94a19e9511d67aa420aa925592833061125ac755218d8f4ba18b10a1299062931d0a2d554e67c1696c70c620a80b2506a9135298e61bf6e1b309149364fa62c065641a56a71b15952cf22a43647f3c92a9f6499e13f6ce1c4c99e8310620d3f4b09f5c8b3a7d8252ca62e506871424ed4b4f8e6b121a4055a27d8213b809b38721a4750d95d7ce613b809b3872575f13f4b298c92a4b541a56a6364526faaa89f589554ae6c9e92a8309963860a7e6a2929aa7e2286d2e670b)))
(br 105
(br 87
(k 7 12 0x54e3620e96cf0d128a48cd5624a448ac57a34436a8a48ac67e18a4e962779185ed9c475633f2036ba193d1629155c5566acf1692229158cfe966b292344bd2ab4d4d4b58bd61901be959b4d0c0ec663dd2ece1625e9012d94594d0c26a6ac050e232b11594d5630119d2e7e0913461288d542f61258ce6a75b080d2f4652ea733)
(k 8 13 0x29505088ce515ad88ca44a19ea0abd16a50877556b68ca1295043d25524d55a102a922246e929aa457a2b42f6ab11153010a9232bdadd0c465112cb495e828553019ad2ece07b50c3456d525ec242a66b01a99051824f542859058daf49f8bdb58f64d6361430185a55868f0f24749112aa51024652288a64aa90944672a15e82c4a1adc04a1a7ea98529433910544ca482a7a3ac545562a465119cac6b685af4255430d618b148c52562a5828ad158c5501a995c5299b26a7b1579ac8c8a9452a6035358d6d968b))
(br 97
(br 69
(k 8 17 0x12b082ca512253494ad62bd1065250da1a56a1129448a12e53a1454e686bd4ad624a60255083a1a566313f436528090d9b842ab4a12c420a2155a57b04828aaa1448a14e96329406f61430d274b1918af8954cc0424602b1959acaa9429a91e31d294f44e57a638b9869c4418d68d9182c63339106c74368614a50c04a8a7b371114054251511589ac668296033d348a5a28a14452a8395b3c465155e84058150a92c7162bdaf90531d4943466a7a9d2325cb3c4657ab19182c57b3921a58a1355060b35059482570260d65058a91558852652a180e6c5961a4e529454b15ecde861598481e6aa911c622cf19eb10a54d49a8e246b3c9ea6a995089933caca7b5fb3c06575b08e8a166b04b1948cd14a950deb1888a0a9363282a4e6c4f4959695b5289ed25435f1692665a3e852cf4cf265432b15195aae27555adcd6030b)
(br 79
(br 149
(k 7 13 0x3a933534bdaab650b1353a933011014189bc75353a883267371922a2d941a6f1da68c511a6290d99cdc99a0d32cd0bdac94d4ce720c6912d499a0c2d4af28667371b285a66bd0832a266cddb24498a99888c1192c58e857a64bd0de5466ec58489bded3342c4755e96879509d450d5e18c83b3a660295132192c52aab3b663a264a18089d47416aa13a933014191d2135528280a866f3d)
(k 8 14 0x11d23b832648caf48a9b2a0886b36539b13f4352a66cdc5ea1b3348c82a8a59d3f555019492927305d590d11e6e414948a52860a1452b0d18b351019a8959b91c44929545052f5b280a0e662a221b1c6684cd552b0d1925ea6ac51196390586a26464153d31c4a5115ed249497a4152a66c34608aadcc9eabca491e4a542ad80cd441666564508a141ca6c60cd57c353f9bd0c9489957860c153d1830d1b3495ea6b2335d6c4d53758cd6514c54a494af535adb2c49485a487716c839f860c066a28b0d0c194aa2889073f11d88cd59a2f4aca930d4746c96a2d5324b5755ec442666b014a93f22ab94067b0b))
(br 65
(k 8 12 0x7794a844a54219d2d1c494a22814cad440a9452c149e91110329222990a14b5333d5a8a1202286b74314228480d26b71b23a132a0a6aa180cad5ac72b69591e5693244515509152e491c6429613611434ae12a19e891444a182af416b0d2f5b24e8bd2462d4a69155eabcb75ba1842ab5351b2bd1015691e284b78314da496a4143a943155ea6b5b8d891284af15e5ac34534bd5796b112745e9415cc5248f6556e22cf1223eab61b28eabcd63995b8dc06561771eea75b0b9c344ea862214275266032b998488916c9122574d22466a656a2d4a15ec442d6ce5089d9ac061695)
(k 8 14 0xe29926665c140fa9999834a8b33829dc218a095a99101449d4d623a752aa50a648ed34bd98a4ccc6779b888b3c998b142484c74ac94199ace50c45226c9acde29aac8ea5547548d6c629599b862cdcee23a6b37cae1a4542ab5b4892b99c44264bdd66cead8b9cae67019aa5418e56218634fcb3a7f5b27a58cac109489b32bb388ab6519424ea95358434d5aca7b5b0d73346c4243ab65334a9099e89ba671158caceebd13950888abca5285233d8d94cca55ae0a4e43a932af1ec5ac2c8da1623b0b8895b42e03354a9371bc9bd6cb5ccc589194250db5c8c284de678cf1d8cf2c523a188a93982d7c82c8c5696243adc6c9494988c2d7a8f))))
(br 101
(br 169
(br 65
(k 6 9 0x3fa1642d15aa901455055094d203055484ac2d7a9f15a8a99e8b28a454f2829050d150d661a4590545486a2ad94a91519b4d15986b3eb6af)
(br 145
(k 5 8 0x525592b3792929cd94a4d44a2945a88d933e730528aa8a930d151669559ca8309)
(k 8 15 0x12a638b623495414b1122c93b8cc808b28698a23ad9404f62567b6489558d2c29284d7c56434952d9514044a9633fa5a1ca58b11635b33d2a20ac93d89514b0d56ceeaf0ea8299e14f0115580ce53721d4b1a29510150cad628b12a365624389bb369a5361622d0b27f7314f379d882ac48ea024ecb2a02a8c154dc38a8c154dbba9e969f13e22286d2c9cc1482d648289f3e89f86d94a491d414fa86d449a94b27ca5d14c1aa89f3ec045ea7e2d9059bc554e151549f42b4a915256c06969f2f4fe0cc8717a238a92f6e69f858872128b12ab9aa28d81f6a31d42696af6798c33c679f44c90e22b3b4a99f591a229677052229b86cd7d37aa959508a1315592929cab2829f52ab1538952c42b33758a1a22ab14ad6c9da1a4ab3d5e15a404a75899f5f056b452b58cdd1673)))
(br 145
(k 8 12 0x6cd955114e23acf4594d314ac99b290cd56652aad453f3719e3153e244cf18e33d4e33d5ed9ac8475b355a8d14ac9599c92933d798c8aba77295160a2128b28a9e8c19ca3254479256129f638a930539159116cf4f6f262c644facb095e8539163355915e66ab2d93153f372ab4586d7414b792f2b2aa3558e899294cf8484a4c722d4359060d565252b3464d2e1b4928a304609a351aa8bd2a4aa957a8b067225b2918355868a5d44a8b063b35)
(k 8 13 0x15956c2d3e45abe471879da9a5ea1a2549f295013e8b3cac57d24bd67d2c2d6cf21b51aca7a1b3594f67623b3d33e973725656d1627e6cab21ed2a86a9c67a2ebe29c9dab22c51612a58d653d53cae6e2b23590525759aa9594fd42284ac8aaac622554c58ecad354a90563a9c284854de76958ad26b1b4ad2a86abee67307b1414750d1b2b5a5656cf16b958549eeb6a557915294cf458954147f56c31db33d0549fdb32b0a4a85419487f2163a4b57a54c2d3e19250428a6368cd44750e545598692b2b67abcb2a0a3f87bad8990a99ac160226421d430195843ab4bd85a7ee683)))
(k 7 11 0xbd2be274a52b696c71226098e5e8914059368e96a70609b4912390d0a635c46969f18218214256d652a9ed7d8e73091294bd53866ae4a5af53e83053ab349608cd3461b2321a8ea0247460a2b495046a982174891cd625ec446094b1cd6301538c110152b34afab6294a695638c1334b122261ca6334bd41d2c86c8d3f53)))))))
(br 108
(br 80
(br 138
(k 8 14 0x85ab494ae5968312a4f5964f572c3202419864ed76658b185a4c15b593544c9ab3f968951473f64937254b9a195527ac999c34578b19f8619475515b49649492a69f5f4526a74d126ada0856d045da9b051055d895405862024aab6c32eeaeaf0ad4fb0667211862eca749864cfd434ed464ec30cd69f236a9893678a0a7f2d3a933828bb25a9328e76332869da128d93b9f96ee6242b924c324ad96a76a3378c11262e571255472d0a72c45da55271b1473baf84fca78299a4ac6d3341b1c20a9f14a7314a4fa0c2b5069ba4d9621a9f2c576d1)
(br 130
(br 104
(k 7 11 0x7324e6e16b4d4a94d41a7c498b511b3bd4c52a4d3e41a9c578a914aaf418589fc5390e52d3b35c8c8324d3ecb2b2a293f4893328a24e96db0a89835b52c53cde464852999a7e1a0f29fa0c4990763266a0b3c32d264de6628a44c352191a7e9abb)
(br 83
(k 8 12 0x2964dc4b4f34b8694b435269f272a585b5153926f4b4f94550501202b0ce58e4e4a2a969f86d4c0f6c93b86496d3b63864a035365a8c1e4912a460d14a887d1ceb7371234b0adc8d4ba8ccc0fa52cde462a667214f8a39faec1c5590a54f90e9fd2c43a72b52d9552aa506865b4dea64fcbb10e9127264d0c90a7248d4d3b5182d47952a7c14e962368d4358a914984343ea7e9652eb64e4add56a6c7052b3672b511a51aed06db)
(br 101
(k 8 13 0x6badb0c4e53dad963a583fa0ece9328c13ac1aa8c1a2820c9f499534d54683530afce54560854460d6e8a2a442d8e7a63459182306e2859ba7e4618261ea3392caa8d16a636c49a7c5dab7590a93044b646993353f51a5c3461846b0551a98a29559cd4c1827f24f26294b62957618249e4cbba28c19ca7e462ecc113e1269fa9cdd41a5c844e55212723126c112394aa53e27293053919269f588a5a461f4a9a42792b93b39a4d4ac7)
(k 8 14 0xa5aa63985047752a547149a7ca98e613f37498c78da6c99849b6c3591e49d6ca1a669b9b85453eb59b69fcf52d2ab21388c92443583bad5b68da7d2ac30a91fd336481930d2a66e30cc94ad347148a8c638936d8db24c6d9ec436669f936b628293094ccc915661a2b30d90a7c499473f9b899d052109348e6e99c3429b21434da4cd2152a3417d26b89676389309f91d661a9fcf4183654f6b32d4aaec54d8e59d33151ad854d6d9b216189f4844f5262a52d9dcfd7701))))
(br 134
(br 106
(k 5 8 0x24c4d84aa6f4d5792b0f68f26d72c309b618e613d2627ca58e63fa6c9329ea6db)
(br 76
(k 8 14 0x55334418db39ab42473d968519cd4e95096dc662c50a35789f13f3d2730b568db5cc3fab70b4f51a216ad3a8a330c689b648d3ebb0eeaf18657b34498db2a8af1b70b3aab68a2eca742839aec39abc3d8e649a9d2a1b6a2cb436ce636d478734427ce649ab42ec734f93d64a9c2565a91a6e51b0d8b592664ccea4a98a42d532a6c915a578c514e735da7c5798ac3918955dc6dd4c4f6466d89ec8d969f1594c58ac39b9554e4a895e9fd1432ea257cc56b4d1761866b9090e518af30d9a1b64fa0c6d9cc931b6651b675568bb247554285d9869f24650cfe51b24618c31866d9ccc14fcdc918c3a1cb58a48c3fcb441946cd4c56b29)
(br 100
(k 8 11 0x36d3aa7146ad29a468638e69b10b3b98ea3569d45190e21d3a27443a354e20c99a6c439cc858fe4391aa356843a7421ca3468db4ea9c39946ad3281869b9ca7451885a32a325a736dab4eb5515f9ca7e4e6b62a4c39e89e93f85a46bb306aa12b4fceabb306ca272bb36ca353a54a19819e9374fca1ca491cf6b2246a1a7f290a39490e21b088717121eb32d1461f92d3a90f613884d9cc2f8e24ce6ea3568a9d8c2a8cb36abd3f1868c8db30eb232cc398a769ac5)
(k 8 13 0x15130f6328a58c9f65d2d4313daa820e7acb0d64aaed3e58d5561c8c9e923272754a9964ad9e214c52b29528d862ec4e5729d6dcdc9692d15a93b29633d8aad35392145569a9ca8d2110a909b491a667b6192d25b3721d21050e732d1e5b690ad420db665ab53e1a263d5485146c30bb58646173334f45da67379089b43a7d1a2d5392876703dad6725db6c4fd069c98a28d72c32425d93624323658db4dd234b48d3344b4a65388eb528862890d356ab929cda19b233da7d0329))))
(br 132
(k 7 10 0x20d324ed3752b2c6495aa330c52e8665986132955189b61449a564a67e9f15fa0b1ca0c844ec871865192699a092b257372344dd5f95b26b29562cf41b6a7196aa14ecb36d4a14aa6d952a252a0e1424e7e95a7c5052952932c712bb085db0499a08b0b2495cf6b295628a324649a7d5b2d)
(k 8 14 0x13361c844ac9d2b68226c90b0daa2959b4509f31d862bec328d9b3d12a9f839d7d8e0cd4f92b2b31c4a84aced473f6494b2944fa653f18ec50934f9451cca363ab6832d2fa4e89336d5a2424a921568c3bfa369a15adb9494131d3f48415ea990894a9ac39fb267a12ac9051b6eaa5aac44f963451062469f658db518cb6194328cc32149564d359a2b7432924f67f1b0a931d2661a6c2e4ad893a58939b87328d34871273b4f94d3a89356b6daa30ccb2b4d50ad3a84fab59229d31334ad5884aa6e9da7c9b29daa1062d576b9b3929354ada4b6c628a76a94da494b172a1a974d18b290bbbf9733bb3b1cb1962a698632d4da58db19231d62a39dcfe5b19)))))
(br 90
(br 86
(k 8 12 0x26e53846a557625499c853627c1153a9ab211314e6aaa0c2d37536d9cca5890ca4859b44f90e46a9db608d8ea524a541b1b6d762432917690a2a990db3a9b46d97d3683077344a94388d4a8c1106556c64dd67a9a874118a54d434dcc48ea523552998c3450d1b94a3a27f4b58d43a094398846d052960c65b636c919cc65aaa9ba72476821a652c12bc356166dcfe42932464b61643433e572d08385cfd52465151bc39a352a277192869cc749da872927f2110b969199fa533127e9689dcfe33416d88324c3b931a59070b48d3ea3)
(br 92
(br 81
(k 8 12 0x3f9d43ac74a0ca44e506585314a57627b4b0fe6f27a7d434a0d0e3a8721a2530d476a2475159f9433c8511ee5a8122226f2b06f9f91f0b2ee3a13b3947652c31159694b0479bca32d0f62634b4dca34d098c352da5a1c9f88f9688f8acee22545434dc5dc8c4fe771913b9b93b96c44889062ed3b9bc565252d230f32b246949fc0f25967f4bb3a570b03aa168fa5aee3a9f2425490a8893b4fc4ed3e2a67f119689fcb62aa5)
(k 8 13 0x52c7f2827b12b476969ba9ccb12b8692b8e91d4568214edb9ba6c13f1929696c354e47453cdd1b4dd0c26e0794fc36964367b515dccc52c21e1a9f5dc8c4ad2a21b2b5d92d2322048d8a88d86a544444c6234b43844d4502504d121a8746a9ca5a6db611f114b42cea1d05316da43155287923a7b2944348593e9687232a092d1be1a98915586872914b2972d8592b8da6d3e832b629486a750616c2dcdc1f43aa34a66f2829b9dc46c7194a0d3e42d365044451ab3d352a5c5114a515272a8a7f4d256a0a471d908ad88326d774d11d869444ab3c6d8db86ca67ac3))
(br 83
(br 93
(k 7 10 0x21b4552d6310db1963a887b21e5a9d8b18cc869243ea1a436c75141b6c105909839b879344888f30da5d46663452114b3cac69683ea8b5ba8c36469f2425466651abe1472d2c652ea30da68a35e888a8e772b0fab1a560fa47e0e3658ccb1b65ecac549b65eced473f)
(br 81
(k 8 15 0x9eaaa98a1a50d514f48d0ee9b19d2c4c50e4b53fc193fa98a99d8875453fa196c2a2512a3434b4ef37262869534ecb24ece4a98aac6486aab512aa9f93b3da58794b44ea5a7726e6f1d18a9897157d1d5348ecf48ed461b2b2aa16cfa2ba9fa268655427f0544d0c909f67a19f512867927420b4b3dcb61a4b55198a0ccd952276722763a4153f4849891a9ec34908b9cfea29ec7501a593f9d88d21a812c4cf95b2cb182f6970da98bd24258b2c2fa42589ecef23)
(k 8 13 0x2568ea034b21a43490962528ccef232762c656732425284de3b4ba98a59fa4cbb8b24285c6ef2d171bbd453fa589f9b882cfca0a7250656aae1ca6a764ea7e3b8772dcdc4ea369faca2570da8d2ea654d4310d554aea7f43a890d4fe7b4b12d50cbe316fb3704a51d1a61b639b8aaa6286d4c68d0cb7390d53e81dcfa2b9b868c15294eca52da7d264f4a5ab6498bdb1c6468a335523a9e87f4f62a3353f0cfa899a238cd0c3d99e585514867a7d1514ad432d95b1a240aa259232aaa5b6119a3e8f285b189d08d88cb55125aa896c469fe970d21a3895252c66a8cc506db058a54a9a9898a76a5d4c4dd4b2972d15a4c52a96836d883106a94ae369b)))
(br 104
(k 8 12 0x2554312a1f4a89de6e732360ae591f60a831124a8a88f24e9fc4ea350628a37a6e7722a1f60a9520d3e0eb0112a41c550d043c369621b5190abe16932161f531438874353a454b14a8831f49b87d41c5424282a0ca8d2ece4854b2c6aa27f554dcfb1d2cea59530d49b2c1f48d9f93311a8308920db658cb19fa4d5210e2829328a7d6d945506ce56d3b46c52cfa8da0e7f05141b18812f4f259e364ed1b42c839fc552a276a5a6e7d1315053bb9823ceaa8cad3b9b9cc4de0a4145360b3714d82d2ea33348d3ebb)
(br 101
(br 84
(k 7 11 0x12a908cf0b48c4acdb2572d3f82da470b3ba8c5d9362ec9ba689b2ee0a26e5215d5b2f91b26c2549b28e1a486630b3b896936db3fa0c4b67e90a021674f54b8ea033f0cf216289fcb66223b2333e1a93)
(br 74
(k 7 10 0x115a9a6c1de5aa323282ce48a84b68b11aa9113e91598a0c54e724f4a5df6624f49cd460a2ab452ce1c6aa9b1392ee8b5b1361ecb0b3d065dd46224453115b8893d98d9c26e725dd469b0d09b2c6aa28ac5a08bb0fac9a589328d5720b532a27791c84584fa9899a0c996a64a8d361b2b)
(k 8 14 0x14139c2c3d8e67fa9a6c21e1610f2d3fa8c5543aa97378ea4c628aed44fa18b418acf41472b52e5a54c33ea7558acc42b69da4d3623a9325acf4ed47190aaa8e3227e516970146642810554878594b2aa7320cff534d82ba0c5f216871067f5195523b4b15333cdc55696446c683498272c1a990b24d869b061a6d4b88885d36629d368992744e88330d3612d4c90e19d7c8348d470b099519fc8e93723b4bb189d1e4b198355a995342d2361a4cee0774989341a642ca969d12b48ec2236962161620a1f69b612154ba888526f2394a8d030d)))
(br 79
(k 8 16 0x82cfc57a7f2111136a424d0a32ee7f01296a182d887a5c2d235188d242812158616d4b5d9c440a7e909414862a2428d86849a7f19283151766da57119d8505b64d07d6da373f26627f3b4ccb6a5aee0a16d0e950fe2d92a546661f40a24b3e92a6f6191c4aa42202aaa873748ea29fa360e7379592d27f212561630c61d05432874b2b639cddb610a4ab6c4acac4aac696a567f13795ccc214a62d8969119f94e9691c2d461cc1cdb73740446a0a95499dc4070658eb63353d9989585a3646c90a7b2b4dc95a422d92b9b9cc3073752ea3335d8a58da7d43460a17214982d8fb3b0eac1937998754ed772b25a2da970b51a3c12ac324e7e2565a133213781d6430b20a46cfe2544aa027385d4c908de93c390b50c809054a8ee9321733a58db1b69325a243332672ba8b0e6e9b)
(k 8 16 0x2a490a5699a469526c4b61654485cfc42e7e95cb5522770b26290c8d2aa30be9b87f2575f4dd2a15b1412b7114a82cb2a3b83a59654753b2cb5b2ca8ea83639b97d261f4438de7112b37a54bf92a23a931a749d8c9e8b2cdea24765a9fe0f16d189fd2d37a19419d97c96a863fa162feb1a5b4b2867112149cde3a2a6a18932ad444ccb4ea5344ac46567751856c64a56a64b5554ac5f255462ab53399fc56c953989551c2c297378ea4d36db153216775188e9dd264dc7742c88d551d4d84dd0c4dca399d3498cf447aeca19439bc761a26e1470b37a6c4aa870d0bb47536a99f82aa3b9d53649d6c534adcfeaa256830b1370ef73a8ccc4a8af3bc8e424f5434754d09548533011464d95b19b37a6847d849b19b374cc4656c3)))))))
(br 65
(br 145
(k 8 14 0x9d3445da9c28d7aad0a6abc8d65861a745ea8d7224c3c8cb94a8c98a427f2435b569d4549466689f2ed1a2eda25381d59666a7c9688d4b4eabd56d142755e2eda22ed4e0cd4fd6ca2a163365248a741969fada8aaf19b2d56d54518a35d853aec53972a35e84a55acb10b56a8d3e61a142ed555353228ca91d5922f57207546abc5da5a648bb4ccc49156a542953e14a9314aad842c84a594a7d5a2a6cf13a4a99b5b578a52e5862545692ac75d89f2a61727f4f98ecb2ed470907528d3e618a3948a72aa51ab4956495152ca30c765a9651a7431d7651ab63a27aa5ab4a715ac730ca35e8a930c4fa8d9b190a6a048d2555e58c9f2055215351176af9090d4f58e14aaf2eda2294c7153a5a8d4f05)
(br 130
(k 7 11 0x4f49eaa4548b3aa58e2a6a71b27a4349d18d3e14b5b6496731d76274952ec51aa72157d2c09f4a94aaf658bd08e23512a95db44a1a7a16196c34a8cf55319a52ea35b638a1965aacfd2d13a52e5a2873f8c93f68b343468627b654e67e968cd7a60c86d455b0bd638a557aa3335d85e8bd38d85012aa36d925dd4468b3636a7)
(br 140
(k 8 13 0xb1a22b922a951639496353952cd2c66486903aa15a29f94ab443aaa3494d4447121a85468692428d56952bd11db98954754d5e555b199e11a4ac34aaab5922e4535729515553952cd21a3f95259444b354ebd126344fa3ca5a17b314aa8a1a363aaab5b74b08d2a59a4a4814c57a6888e9520f36551af4955c863972b399a910f2a5b448eae258cb1a7f4b688b2b26634d13e56f2651891346c7292c741568cf29b5b61d0c5c95e24ca0a3446a7c4a9b6c90db64cb55a1722e54e6598664d342e4a94f98665ca59a19aa730c1d55a68aed7b1b)
(k 8 13 0x1530112a8dc544c89554c342f4176db88c34ea07f4fc44bd09f88c352a0a0c2cfe9f0bb4052a9b8a91552ae41762977d4457b0d22a52ae5b68da9c2edb663a1227ca980ab45795227c9e9a54a0ca3aabca91462eeca8d0754b448d6d3d54a561a2449893ea5176958a90d1611c61abd08d212b19961a4b47f2435b10e94ab7115ed544688d2627119a895ec54a5133aaa2a2ab5b22b335e94abb262525318a9764dc6d4e48531242ad9d44f95b90d5495262ac931349314a833e6295a18aac86b715131538a4a7c87255371b22a4ca524052d52c2e35526295869214c5418ad4ca59314aa2b334d84b6e25c6aa4c52b0d13e555414b4ee4b52b1551c2c3f87f2565a48428c9b989d4a4a963292d3a8b9d6c7f90d5485875b295590a561a56c4b67e55531a0c2c4fd3e4c52b1b8ab2d5ac9))))
(br 70
(br 145
(br 81
(k 7 12 0x484909ad3e10990a7efe712424857b370715461a216531094f9ae4295062a4ea63164218b2131e322929eaae2750a0fa43aee969f28b5331e1acb1524e452676b9aec8e977215e8a2c344857b191059ca3a931ed8ea7162a08a5314af42642ad)
(k 8 13 0x5553ecd314474a58fe9f639392ae29aa52a6b6a5a7e4227c4ad54c5a9c14516a61dc8729625477aca9d9212a43a64752a2564eb4d2a25795305042d666e566929eca53f0d18a14ac72722953f210faaa98b53828569529f868a58cb908bd4aa7e169314929c81256426890512153af6f24753d14f0510e538d1b9deeaa08756dcc64b2c569ac17b61beaa2a78684a9ccc52e45c9ec52b2c4150d318962e482a94f6a7638952f455652a8b44556a21ac35b14eb2103a8c7a8c16ba1a253c14bd0fa5cb16431905ea9e92a591d90c2420a956594e13db0e1efa32c5660b790cb82aa452e7b1d2b6a5aca94d56a2344b92544392acb1222647168887245966b3ac353ebb27aa985dd453d2561a254ad81ce0abba8929506129f2964224242e1a2a52677119908a986a7d96139476429ea7d72c3))
(br 130
(br 101
(k 7 12 0x58e6e9f15f52ce418a60d553e8e951344a892a68a7e8218355a290d9cd4c17349b46ce55501075aad0539a9c6c528b3aec8ca7ee61199cd7c54d3f376d9371cc4dd3e52ace9313f5368cec2ce9f31cacc357629c5449f4054e53a9829ebac754c0bb4fcdea257c842ed3f0d5195116454c04bb18a314fa4d85714d4a9f0d12963a8097607d2b8eea54f8cc21a64e439d1fd3e27d1da9cdd274b)
(k 8 15 0xfe1365f4994b12737244b6c76a227e42a50954f8c74dc6c4dd26296b614b3f2f636405415cc56d2737a189513f0d2f666c30472b3519b94a24e9624559294296e6c70692948895d2a6d81f53f3f479369304f91e954067ea39d8c702968295b99873f8d87515d9ba97512f448c34c799aec1ccc12a53e2768726e59d1b4aa7c2cf7326e532e6b3a3e768d9627307d1cd1b4791b5496293137304aacec868592166e1553c90b2143697514fccd76d10a9ce6be0b69f27b1da585189328d53b289ed2c52ca753122934fd5413d50ea34ba68e31d62885286ada77395e94b0a75318a5eaa6930c7a9a6e3617b3b13e6395e080aab21436969fa8ccd76a7))
(br 140
(k 8 14 0x548b94dc9ca6e754f8b94db0c2b4de1775f5366e931765385326c5d85326d4ec52ca67a825392d4dab5462c4bd13e4d88e9234d2f54ec50a762a1ad10c533c77c594dad936ad499552544faec8699e4f84fc34c5198871fccf6da8c4b55a2b49f868a32b49f62a4d974b08adcc56d2ece292ad344e60d2a59a227d1e4da54b14982029f62cfd462b435a9c4f9cc6884d9bd375684fa9d6762a4c5698a31536a36d852d26315473f19b4965ceca085498c9c96c56992534ea9da7cadac6932d6ad8c14fef69b0b15055a26d8aa39b856b04b114ed14f433eee152a726ed7512c2a88a8a9da34d14d629ab41a58bd2e5874328613d628b18a90129cad6aa4c5c996c39f8c358c61a3c52ec661d54a5d0e920e649a7c3989534526bb09f6a84a9733f62b0ca594b63a6ecf1b)
(br 150
(br 134
(k 7 13 0x28e7ea2d9ca28b9aecaf2a6c2a8d64aca8ac513e13e9561ae4a4ab49b8ad5d9962b4e64f457a54cb27a2a52ab961895514a72b451532515115eb14a889fb16235f0bdb0a236551cac546b2858889615eab2a76d8a8d64a7658c1c4495aa232e235f28ab2aaa4485db14b2b2ec22eea35951856b6ccb49d2d43)
(k 8 15 0x2a2a709f2f54628d8e176db1769518e10ecb4dd3e59c2eceb654a97aa330e7e5644d94a57a549b92a4c8955eb0c4f89f2c860ec2b6ceca5ab2579d45da16994a97aa395b142553e6d97613eb0cfc3169a5ecad86b912a5c8a52545dae4a1ab68215a9328c629025552b3f2c69ed76b22cf1b15b43a48065d358a56a4ecf874dca4aaac3862a4ca3183559da873f4f8ad276cb0a72c6e69330c538cb2b4556233b4aa8cb9d0d8e28c4fd84ad09f61ae44fa9d7b150a34a821cbdb28934fb144aeca2e93e95538a70a726e97435c8c52e4538fe28d2ac715a53af428d4e5c8932e451a9e96db172568952b4e656511504a72b5472b5d82eeb36112b4150c2ed1ea1ae5870904d946649876518651a9741628a3568a50ad51cec618ad519d4568a32558a990bb32d2621c9db14ad51cfd3e29c9529428d41a2ab55301))
(k 8 13 0x951cc4cd414de425352952b0c4c8f62551e12aa505b2573747a7ce64850d11f2b99aec1d6428d9335d895ccd4a9b090cdc869c53e5e92a4549580a86a314a147214f58a5cc1d4c53c90eaf1214aa8ca98684ee024858a9f13e24355316b2952b30d8ab2c44495c36969b88aa9a5650ec5a990d4dc436965ba188ecacaa97a5563a86d2c27b159dcdc456e62566e4f51143697335d88acdc434a75365818cce4394c9ba374310e455514accd3610d3fd54434d23fc548aa76a19114857ac51434067a48511868cb8aa5546a714e398a5c342562a86d4c73658d52424052b1519e1829585c3486a3667941859cc868958dd0ca5ccd36112a4953212c44ac0546ad)))))
(br 130
(br 104
(k 7 13 0x296a992629a5e9e63aa727c2cb3b5e94e24c995480e76d3ea149997a955887d24cb3a76bd06391a766da9c9d90d23c6309999a464742848e42bd2461234ec6a632391e7d4aa7caa811eda7d42ac4f2bb0a92c50a4a82ca9c57a1c54a4d4a2c44494e335628509d95e7d4fa54f2cb)
(br 83
(br 60
(k 7 10 0x31c3baa648e424860248d5314149a4721126a9c353ecb24280862d643dc749191a8c17a2f67f3b5186327c9eb1c96951ad85e98ca8a7e6f0d0c621b514fc864627aa8b1c8098b2117a305514fc3666bb2964f886b15222ecbeb2765086a472751176465233b5190d2a24de3a43522c5a9851cdc46541489518ed2c4a44b4e31db8af686db)
(k 8 12 0x9ba76a8c8c60a762969f31ea33313713f12254d46965ba1b6c2a29cc864612a33545394eea6cb2766da361534b46e8629721436669b27a96a7e4dc1ed8b3fa989fd2d37a189fd9462d4e760bd2567f3b4cd7621a9d27695658a5c3454b1443af496a54409229d91a8c64953638254ee8691d63c8c86a4c24d4162880ce51d2c58e52e1b53658c94ec5885eabc9d6493754c7b27b4b8e923235193f2733b0bed2e3a2ba86b1522932822f4c52732d2766e50697431215058a86d4db60bd36c5ecfe76a321a6092126f0d31886d458f230c621a634ed5ea8ccd7665))
(br 101
(k 7 12 0x24c47526a928c274950eec323a9991aa6a5c34177454e6462a2bba5c84518954f56226ca30ee17362a772d0ef1b198c591a4d4ac72a24f55327d5230c8ca7aa9518a99594a53e5867aa6c8c4eaca2ed5b9ba7b4b8687f304af0c53ed453990b244992a30d4613e28c1f52a9fa5aec67976246bba5abe1a28cbb153151aec8d2a9f5064228c5057656d2a2a74180a7aa52c58e79)
(k 8 12 0xa912aa5091499431cd4a9f2964987f0fe730f29352a369b2d68d899a7c9d5e8919bc4f6667b46c2533336cde9f0de4cc6546cee9326e4dea627e36a1937276669b5491b23c50d3647d6cad89ba1a4616d238da4c4dccd4ac326e3e8f68d91b4ece626e4852a9f918af0aed464286a7e6646cc34cc435025eabca0891a06421cc80a4d8e5ea9448d332f93f9b93748d4b1028923cba133809ec91a4c8f4caa4ca21a812f46188dcfd26952366190d31e669b0e64997a48e4224c99a467363a94f2bb0934893d4b55350cee14b90db4a0a54544ee1e45f49cdd4a4757b2253b23aa0d0c9b5489b4fd410ee4dd0c13b0d4dccd8668c4a94c5854dae94d2cb619fcec31cf3335d8b0af52115d486fe71277372a6584e24f486a9b19488aea6f3390a5646a3))))
(br 100
(br 86
(k 8 11 0x153439ba9c4ad3e7321a4ee6e21d5e42d3752d3e2431525614f65a5c36a61324a90e2f8eb0d9184ed2aa739b2ca588aa559e10da59e48aa56164563636c4a98c6d9bc455b737159214c78acec1b69531e2a869d4e656c4297c3a9dc6310a608c12761b4b0c71ba185249586d2e669b21a4a84354e8718a4a9fd9626e162547725a4aa6c3b8a94352b4788aa1a954dc2cde4ed2b115a0d0ca189fd0e328512d15c9f86a8298a544f6961d6564b5159db2e6e4349ec8465d2d3b42e46a3)
(br 83
(br 81
(k 7 12 0x32d551507baac8c23281aa8818aaf4a19194dc8690d8cc8eaa9d0874893a21c7b36c9d151ae848d0e5f86a44ee2757a10e5548c9fc348ccf491cb552c51435661a4c5114649bc365aa88c52cb0926248c367a16c9dcde2a21b2b05b4de2b3b2764dec6a8ccd762333d27b0d2771565919262aca8696a7a99c364695)
(k 8 12 0x5ed2caaa972b095d56773715f9e9093148ec86e68d8c52133d31e767311d4f57a556926a4a6a7a8ed46422545f56e1b2310e2658a22a793052a2837327a4acdc5790d60d2efa31d499d95544495b16a33304ac369643573398a5315152b2596970da983c90e1e4874e93d326334ac3646cb1195544e98f0d21a488ce9613a779b89de1ca694d4ef0f4b4dea6425190fe54cc494d049490e5307f2a52a2f484a5a9ec344492a5494134c64b74b13a54cde86db2b2596962c63a8a9b64051d4563618b1943454cdd1ba193718a86d2e669b))
(br 101
(k 7 11 0x85a8c6187f4250151cac404bb51cfc2bd864b5461528527f4d8ccf45783fa7d464853d48c48891d4495cb4fea35483fa166290a9f2a53a09ed469a94a7ca952c7448c87579464c891cf4a35493d21ca32a53a2169ba976348c27f2d8587f27d76a325a91ab648ca330e7a4b55b4f58aa94ac345cd37519372244d9672773744a7d4a58c36873339634fe5aa527a96ac49ba8d2b15)
(k 8 15 0x8aa8639a942a67a909211293e9213baa49ea9a94a953e4841d52aa547b0c9b8714de7a42e423d88112b90a7ca6a551e2b69b880cad214aa9428321b992b9ba7ce65354b21c546429f9194d52c5464252e1a9f13e1d480d451f2b99aec4a8792754a27b1921637a548593754657215488d9fd0b26eadaa48dabea62374ba191127b2113b0d99a6ca184aa3e565653b50c9ea86770bea930c1367712a8f61cac14c9bd4c4a896aa2779bd0db626edb14ca88ee4aa3e5657c187717c7110d4f46637a54fe58da314c26cfe25454880d952a4fe0d1f2b14d9f96507347a7e5a5967b3b5d89ecac86a6c255514790ebb998b6abf3f05326e634b1019f899a0c74256b3152da80837a66822a49f9d84fa3c8914c86a6e972d8591954ca6a7a27b7f38a6e264710ea914ac349b8ac9e53d4ac8646a3))))
(k 8 15 0x912554e398254812c66e2f55516e96a706aae4b69f2b6bd8a71aaad2c6969ba182971d62a9cb149b6c36d5a4a89ea96bd5384f57aa734468c6d3e2e6c736d1b3989f46c4fa54a5a364db1526296a70955693d4754e63162c709ea9d7a27aa6c35aa9f91aec36c91a7e52254cd8891558b2c29d7a2f41f52db2ab4556a25957ac5162498bb27cad96cec14f1d5e8b29a69615ab915abd126c59bd0db612b0d31462ced962b4b127c5d93e8e8a1b1c5ca7e7abd91a8c27d7a23691a869f6a84fc6d438a99628c9e93a50d46bd4858ac3)))))))
(br 106
(br 89
(br 153
(k 8 14 0x1011014d95528aad202a29ec5a9524850a12a80a144c50aaf23a8abb2ab3bb9c14406562b4516ab5d484b520a4d52b4e92b56a86e7411538897a242a8abcbd4c8af2b5523045955e889d4cdac8bb2b53d33490a64a099e27d2b668af9eae4aba22a910155480caea6a092b66a7b695a857983210cd4fa024055e4e9054850d1aed67b1110f257c84c14f84ed4e021521ad5f2156a6ca988d29e1a30475266032b50cdc3153e568b934490ad57615918299aac8454eab3182c8c908ab94290c04f628a35abc4c8a613b112b9110b29aeecf68f5d84450125880a0499358f6af23c224b1a990558521b5aaa40549569bd36d3)
(br 158
(k 7 12 0x54b6ca1cfc5391b389495c8d327679588a4ced374f8a4d0463a7e5ea92b1292a156c54578aa94f6b5092326c509a76b36e870d1422d686aa8a7415622a4b545573312d62b6be2d6572106994f6b9f919a484dae44cabc514c1ac7499ba865634e8614b372bab52d26689946943494d67701)
(br 128
(k 8 15 0x49cfcb3893b289357a82274449a4790f25a50b6517337abe7f0527e25451563afb3692169216ca1b45b57cfc12767b28bb29d5f4582a3457e925667e24caad4c49cfe0a27682a12a62d367a2969284af5967e66ad4a49410335782de3d260662da4ea70528449969266a666ad6e6414a4c6d732d73761d0c57d6266a4a59ccdaa89505b30692cd468689fc2da4c3f85b4986690a5b53a360a13ea714566a834928353509530af2da4ca73356a3042bc591fd55a49559f965256ce1fd627928a214b49e6ba1b45b165b3d144e982544afb06d22d9e67f050fa59d5f1329f29e7eb55dcec5851d516d29089aa744fed233572ac8b5b3c42962a7a28b19acdd432b1455d846b34a2a54af9ee9208b23eae5d4cd19a85a491b26c2aa628b50b3ea6116cf3073f52686d3)
(br 168
(k 8 13 0x13b4450d242344b1b6a4a36d4f1913b48d1a2c4cf69c246d83eb448da46af4b60a4556a1b757515212da143b09d572a4c54a29455554990ac4cf69c744b4484ea4ec639d56311509215acac96a324847f0fe9d8293b06891942c163629e777317158e77378a8a4ced2128448e370558a7c31e221522e643115a896a936308d8c863cfd458296b7314557b4e364441fdb69f89da4858db74946c646898e5b561060db6e7559fc148c8aeb460ab59d863ac52134c524a4b1d214aa3490ab30d13790c1646bb)
(br 178
(k 8 14 0x90d6489243191a70904ecdd4968962426aa426c68d9492c676bb121509a286ab45652d1413ac45425acac58e36505199d8988798cc6ee61b7432333b9b8db2ceb1ae74917260a3468c145ca82b51a620a69ac6e657549b1c6d7636c90ad50526ea1a36829492f44d9dda6b112d466364844dc65a6a156c54486120a0a551212b3b60c25119696355459e1286a552114143576569e632287092b290a36bb2b5a648cb10894f93b5db060ac5)
(k 8 12 0xa49a2524a4dc632ad2e6a6a82a4aec5894956a3a5b4a719b25526e33f0c72d576a2a9a1764991d2eebf73a4d9c11a50ad349a0d8c53a824dcbd828a4d063616216266da612ad69d4c4e85b4795e3f8db4693729e0a2e4a29b719173415a85a943710fe82911469115aaec24aa4dc706a996ca4a32538b6c64b141577731055895350549292b1c65b7374f8589422c4a1a489b1c4afd24b5286e319292828b193f196dcdd5b3b0d15066e1b74134692172b534e3a5cc6dcdc5a4b5b5b4ec743))))))
(br 105
(br 86
(br 77
(k 7 11 0x2425d9315060b3d1314ac051b0938a9522a4c54561b43050b3e1a484cf212938a893127315249580d4c9fa9a426a633d150cf86c6501508b928492c550526b010a16da1b19b288ca134d2024361335ab88cc5458c2501a4d6c20b65254a92b6aaa9298c36a733)
(k 8 15 0x23643616631014c90924301489ac35a1a27b21243014a9cc25b1512b0185890a6480a444c890c0525489bc80a1663359dc41450c655350db62a63616754a2b2112b018594342c4d63609137b15654f501a590185d9c454b142e42db3590d1b68590548c8484a429ea16a922a848db1330b9090b5490b36d0548b0c8592142522bd10b90ad4ee930631cc54a4e4217495988a28b9286bf218a94b29249893a5a5602404859274b2021d6973f5d89e90199a166320285b6e770a140509ad8935953d24301a590185d9cd68f06b17a50d6e2a4d6024c450c06162a53122b1926aa4a2b09232a2cb576554489bc285098a931859765f2428a90185826a7f155e9dd268b))
(br 80
(k 7 10 0xbd043aa61a436ae2bc9eaa64221b5399b246da7e4cc49a6771a9854b26621827710ea92349d112bd88a444287b2e3534c447a964d9d44697a4399e3ac4522b909ea62b94783b8d639c2d5e216c149833eb2af408b92c4609734b19b534585cd2d532043c91a4867a4ea566b01)
(br 92
(k 8 13 0x149ad8a5264c667266a68a9448b1488854b52a5f15b4c8b3a96969b61a162854b52a59d3f46d3d13d6da7f5b08586ccd5221258a5488a448891b96a94be870ee22240488e2d0b2235b4391ca6a169197d768b085c744585450f119faed5208b67c754a293212f5328f0952a44fd764fe02404bb4c93f1d5225b2162a484a1a955d98d0e23646d0e952982a4f75b1224a9324050e318a93dc2cee0eb0b10248a024fd7644490c045da033185a1c1d4ad90b3ba1cadd361a2ed527b47abcaba4255c90c553d2429ea2a752c63a2a72180850d16a9c7488a459e484869112227590c54b124454d3f23e6b01ad84056b458879fd2d7612280d4e669b)
(k 8 13 0xdb111ad35121436969fa6c3ea3a564c95351a21c9ba2221e129186848a1c3cc851910d3a90f094aabc12d3ad551d2453613649a053d9090927b2115e96a6c51484c863a934aac44b61a4c89125adb093a8ab69584a94495355961224442522935893abd111226b63d93d111448f75b145ad97c4d6b66b4392113d9094d4d6970d426ce15942d5188da54521644697219f850e1a90afeb6a4b512d2a2a433d8e84297caf0e22f95e871333d842cda4951190cfd768f2425d90d9e957446b62230d99a6d922472127b310af2f4ada4e430d2a3091335446b15bb4aa2878690d44c4522a9))))
(br 97
(br 92
(k 7 13 0x86a875b2b675136c542cad9164b53ebb15ba198a8589f5d9412931940450c46b279085849579690155e321b480d5d33469010f68f22d429504fb14bbad84dad33f8585090ac52ed3152427d765956a2028b50cdd41959755444f87b479512d4a8a9246a853737506663251d91c844295248cc94896a244b51e4ada67218a89aa86033d)
(br 86
(k 8 13 0x284bb46d0b10995dac90905a2a6aa4d6c416b7531418093552435a86662032ba192d85dcc8590b358cf22c6b25a5099c116db254ea42cd6774d9012030b2924c485a065a42c95a166b50a6c8d896a7a79829054b51a2335b42d428b23d7c54a0a8a82853b15a4a8250482aa48a92562b26420a18ac6c389924f553438c8a4c851b26d5f2430526a22d8e4ad04a1c660231d4325a8d2b6c9849bc5da32456a6285092921328b50c065633c64c5501a18a12ec50549286032b153498a95093a9b99cdc555424cc45a860a11f0b648c51936518a5dc36324861323)
(k 8 13 0x2cb1b27c82a828b12a4e99b5313a669419ed2413e57d64235375399c841539092a19e8b2beb3375064a16b412c626ecb379ecac27b2b67890a345acf5333509bd34994f9362664ad3a8f11148a9442ceea94a82be1a4fc567a42ca9152854449baa29e8913a95ba6abe421ed3f4cd2d194bd122af242444a1c34446d33f24721a8957505319e8a9c444dc8666a98289b25457d455b4042be43150af266a990c145a67e48e43193c89b23c4650a8894596a7c21a531dd22af24288af4a6a12a5469051ec1ae669f2428110d536428ca5429b2148932a5126226224eaf48c89bcae42267218289b0bd4f9376b1373f88aa542c5)))
(br 77
(br 153
(k 7 11 0x1bd552a64450d63d2caa90d4458e11198d2d52b5082dd4af4f880959aaa63211824c91154c34889554c4c782860952af86b2495a1a10d88ae52b31ea24ead69633c56a1a6498c444a8ad453c164216b1186a7c5acae6ebb)
(k 8 14 0x13b09153c1488a0b5b0c9829422be9dc4563510b532622a4857d8ac99dc5452a0a5095a732624ef0e61eaa1b6731b6672932baf95509553c3486a7653a585b0a72861a63d2c406aa735ac2ca894980a2a4554229663c056a31caad060b1b0a782b0626ec512a53e4ea21430d9e9051bd3718a39a445aa32ad12182905488a7aa8b54655b93ad8b8b1537062d453da5e4e762b456ad48695588962a1a988ca973f31cad5d8a58a95395a40555a9ad61656cb531d092d25a9522034b63c645a9524743352d8e9ae4c809422a56b538da4c508c6142c549884d94416ca31e5a58d4482cf6962caa892d5461ac50a764c566e29267f06bbd2e3743))
(br 93
(br 153
(k 8 15 0x2a4b93445453e4ed514c8895493b54489276a95395a27c489535117a4c92554abc48cbbd2d4e62b06d22557b0c14492a2227d3591124a5547a7cb121aa918ec5031abe42ad3c8439ac5e9559091186a9c24eaa86ab488a4a50551c5941aa92517b552447d90951868892658a405114352153a7ca89519092588b1d1b05048a553e5cc692550e1523b1ccfe1fc4ea4a416a2556769f2988a9014550a4ee229f21b2b478a6abc456ba4152515e88d464286a7c4355e88cad8a27a56d718695d88c84318a0dcd374fc55724544393d2970521cc621d0d95abca08c113e63c1697110d14f98f3b53b242a27d2a2889559db253e52d3a1c56321b5154911131a5a829db248911198a1ab193ba8aa54e53488d4480a1a44488caea34b4f57224d5ab5)
(br 145
(k 7 11 0x3fa3d55484a598e2be42c91124798a526aa4d48f5544aa424ed4163b16ca121539a355a8a34a8a7a1d44c67b2d6486295b5b26a2a29f9bdcca89213aa3c4aa9c2f53e2b5166b469512964b572569e56b0d0b4cf66229c244b522e6ed1a8aba5545ad145566e5668b65057a7e6e628af53d464305)
(k 8 15 0x15b5509f4889f6893b2a5192b4d74b15e54482d2d3e434af27c86a325f5c87d091aa8fb4b2aa31c9186a354e3304fb2656324b92b4649a256d5677372225695b15ea4d442036723b219f89148682c525a20359438c590a9d92444a72b56a1a229e92c91a29aa8ab58585155ed127e3613a8d155b69592bebb0522a2453ac913ab521222622344c71e63204ec550ed112a9f64848a3c4fb44c782b146898e2125b2b28727e63c159223d6aa711a8296aad9d93f237410d62d51f3b2765794ac52b25aa9c6d8a76496a29c675fb19cc8689f478545533b46c27d1e798289127485a3d1a11a2fc6411b192a67e85a3c26e5f54a256a13b46cbea921a4a93a5a51e2748f8c9e484891224af2760a276322f49d27d0b47a358a2773713f9bad485a355a93)))
(k 8 13 0x29ca115a46c8c56a5a40448a5aa75087520236952772242249980a84448ada5b0d54a9c68932af5aa4c90a320a12a60a91475262768293b2c6a216b414162a7f050cdd175b04de2ab92d9194153735882c54588b99ed2d3729d0c73016a7d8cc55a2152c5508b556a4d3e4f4488cd37109aaa1a2ab2d52c669ba34a0a6228315a49159d89d13a7521d493d886a63114ed6a1229db160a2349d4344893b0550d4c9692d86a0a5246496b1d8a8969635126282cf6965444696a64c566f4327a8a9051d4910aac4522c515abd4688890d62a45422344749188a24a910d9ea2b195aa4d4edb))))))
(br 104
(br 130
(br 89
(br 153
(k 7 12 0xa2aa2aaac44c545bd9591593a943452475516586849d971751b99412469b99e58d46c65b5372f4b1b5aec27d41aaa6a27d452a2a791cec4f88f1fcacacb434982c59a92d557a2a28329c2f58256aaa7f2b23ea869f509291274119a5ea7c60cd4acc9676ab)
(br 161
(k 7 14 0x505590b5aea3aa2acf532b25c4b6d1448c76a75114123b5159ea71515da0ab291aac8aa84244a70a752a4c0de93b1b3e3645abc2856a29d9a2db55a296d10a3fa9f3a46ca9b6d3729e2abd1622c51614ea124d562c4ab6982d652a1214499c455a9ca292642db427ccf29ef6b1cddb765202b988f29c53a7d562aab1cdc5eeaaab6da473b)
(br 157
(k 8 13 0x2ec54e6e2947daaa7c53962a2849a7e9b1909bd4cb1d7455ab52741176568b5244ad2ac56a951a23454d74ada08a2ab49baed622c6aa9c4a705dd8ebb372aaaec8caaafeab4fca4b3856a4e821264fad4b3c658a56438997674fd5d94d9436e6e29c46a4c9b99a29eba91aa829ee7550912d6bb634f854a9ca6cd40fe5ad8d3f5d5dd442c4a52adab3f8ae95b732c44696d5aa94528fe47aad2614a5b06b46ad64f89faeaad4e14a930cd296bea71264f9614d54eab658a2a34aead42a2a2959266ba914696d3edcc2f2acdcebb37152a2ac57701)
(k 8 14 0x2d526a55b420d2650ab45696a4894a20d5e2d60254d8c14a93b991554436d6acb16aafb1d74546e6554a7bdaba050ca57a2c702b99fc8cb1e5655fb9a4c4048ed46e6bbb3d145dac2aa9550cd576e751b3cd40b54fa44a5a0abe4662a1764894a8d62454c76a24a4336e751508474bbb694f295e85da7c14b414d6e69357cfc32d262d4a92cf4524a295964967e14a48d9e8a938085856765d7ca285c52701418a72ce934fdcea226488a627d33298a4c31622ac8c59fa8a4fe636523a8a97157d45c0969566cb516d88b60da75316b2ee58af68a0c1bdc855353460a9b3115e94d16ca54c33cbbb9aa7454c448955659565cd632e6b1a7cb15dcdea323))))
(br 85
(br 153
(k 7 10 0x5ea345eddc9885299b8d579435edaca0a4a2366b3b12a298912545348eca4dd2548c2257b7717a579122bd2b652225557a8d31dec4688d2a44995a46dd4f21528d24d3ba88ad906a124e46c7276224ae9f4226ba470794498d2a544c1155a8983351522a6ea2033560c44244c12985339a851a565292847f0b294a349d98d7a4a456582bd0e641a84254d6224a641abe469f)
(br 161
(k 7 10 0x4ec5aa245aa4c1075b27ea75e8bd2b55549c54ab942cf0a99f9415089533c2c67e45a4d5e2daadca57a4a55d1921274580d9e771b09fb88bd2854e4997b22d9e1528b58c8c5a4589ae7e2c57a2b4bd2c42d59b9fa3d26d3)
(br 145
(k 7 13 0x35a8aae8fa694749f26a5554249a349dad420c936388d458bd26b3b4fd6c2aa47a2e425144fcdc3366f7115566cd6a2b1050b1c8bab8c7a58bdcc537b297b11a58a2eb6cf02eedb6b5ee8a2aa8d27cb19a82853e576ab45ad95722c53a7e6e1768d14e9f152b1049d551a4dcc74fd767729)
(br 105
(k 7 12 0x690b55e926672c287161b290f3f223352ca5968a2f66b15176b2ca42c6a217a8d2c68a514bdad8aaace5f23c47af4504b11b48935abe7f1b16db29674855e2f51110e45acf4517a8891ab2cfeb6595351524a96ab695b4105a98321506ca2d6225755f3f1268b808bb56c1ad26a89654d6b73f1264fc89ada2d634b)
(k 8 11 0x27eaf15aa122a5893f27d4e29d960fab50a623a3450ab5773b1515da6a2cebd2867e4fd5133c9a98ead99ecba591527eaf2f4176af8085ecfd355062b738da0ca8a7e2b7264fc9fe0eca1fcad64d1a2b29ad6c83152338fe67843576b6d96a38326a5ccb128256b7f01b390163b2e9631c478a92f98f3f1512f98e2d48d15d2faa67f731652f95a252adc9b6c59e024d55acb9d8b10d73b0b12f45ea0eceadcfc26b676594b2cf3f418b1ade4c2eeba11b4554515b395d2358e2c4ae95b41112712025051da8a341625dd463aa99fdce3693)))))
(br 105
(k 8 14 0x44a94a2894c8cd6203532ab35adac44ce624793f4748910b19438a292a4691e4748d45af55a2b642a1c4790ec9548ad4c8a2a3454cfc4aa8a548b8d14adcd6468b58aec4763221b45286989438cb148cc5442a8a214ada4687292b6244a2d6e5357568c554456eaf295488ec644cd23a2ca44590a7d18a99846d6e5291232b55e848d44659131515a32d1aa09438eca5335296512544ad44fcd68516a233454d50a7d1521f64210a54db68a8d073448fa2f4951f4be2f67ebb28655e528c943282a1da45d9164a51942d145dcce2a1cc1ccde8b2324fe526190ab416b41514ee45454d15161534b9091b24222e8a992a2a9a9892ad5659fc75629313f5da661064ac548dca5335e82262a94c6d33528872944755227ebb8ca5425880a3a7732244cfcd62547d474e6991458d8fa8ea4d62af)
(br 93
(br 153
(k 8 14 0xbd1255e95f7714e3252b6512a24a912548d568695048d54895648aac953b5e98c5091a2c4a914264963753c95d282b5b18a912941a84aeb2449ac6a2c715556c29d0a9aceeea4d55e4ec2850a9add449a1a26b3b24d1b5126aaf1225088d09546a3c46a9cf264892a3c46a9d523308926b5d3e842d551a2a3358691ee6545310ea24ea22a24d35d6c545429da9c9a8acd564298a5646112494954d0a721aa6a3d43771264348d5097a590ce2a865318594690d2aa95284596a2509f48e1f4550c194a028d126a94790d1fc8d2a54e8512a5eac66e0fea12a44eed26493729ca14ed5217b5911a33aa68b7518a548a1a2937aeabc8697a21c9146b0423d2626a4dd5f4d43702556ca9dd46969f)
(br 145
(k 8 13 0x15f057d76af370539969faecec588b15e850b06ae13f5d9dd1422d5517b90b0442a9b5d9ba762bd4b2c4c75a4638d3592628917f98adb29a2d945e96543867a0c9363828b2965867499d446e8aa12bb3b4f8b117a31d0a551221b491608a2a1cbd284438fa514d641e6c60d56428d1212153e58aa5175b1265793b648af11aa123a46ac51608d41a849db2449ac58e24cc9284aea3a438a2d6caacdd4b908a9638a14dca748a34ad8b9cdd5b5b6aeb08b0d2e62126b0c348d576aa8514b6564231355aea54284359b8c94a93b53ad53f51)
(k 8 13 0x2a36731c63906d3a4c4fed6318adaf506067a5ace9f11aaf941b49533f20d271b15db29512da56cfd62544638f3652ca1aeda7d0a647a353e15a5554bb6cfc56d659faf41f4666585747a7d273b13e594be5d55129aa8cd48891ab2cfd0627c88aa22d53fb29518e97c9f84366f65a8a0e962ba5095f5102c6a3731635b4985aaf45ec748d41cfe362c42a33fb68b2c06ba9f13e52d652c4be5945aac4548ae9f47a4e77831554185aa4c5aa0e7e5e56d5845559657d7636244b5544cb4fc59d96595b741a58db1622b35d23d3f7306088f5adb67eaed7d3705056b692a67e6388f576be40551a58db27e6e930c3a6e9fae89f1418adcd4bb398e7763)))
(br 109
(k 8 12 0x2a52914b151528ad4c4663a20c4597a895289120d42548506c737060c6541b2d2ca1a366b20d5a58d532c6516ab5b2aa8ed4446d064dec7290ad41c5596932ae52d379d89b9cc35877a58b52466e93ad83989da8625537a5c6526b50e6adb289b9cc8323293294398851c50646526ad8a93726f430ad14cde06748b14a99ba4c214935696a8394a7c9f99e2bf3b0bd41d6caa89f5456562d2c314b2d46962cb3f27c4feca91ada77834991508d25491c5b145696915bac932912a58a122c58aa4c17a7f989652859e83a9894a0d4b12941e3cbb90a1518688550e4c8b4188510a910bd94b366e5444fc9149b1697651162f6aa64cee86a7)
(k 8 14 0x1670b52f4c7b38afd74acd9ee6454ac95fb8e4d06932f22c6aa3035b0a541a4ece17320d2767a8d4c27d5541955a8cd457463d46e65a4c75e4a1576c6052a24998ad54a1a9d0422526b1aa6ad84187d5a9655651a932f267aab532a60a2ab55db9912a9b3d0413eafaff7959d55498b9ab456e3555a9cd60233d6326a6791d58a4c5aa6a2bc8ea4c836787f24d6353a8d2cb1852c049f26aae935a8d2c143354fcdd261269f29ac915a2b53f41141a58a916a2d71a3eaab4b4983356355538515175fadc042bf5b8099351a9cec15b452a645cc6ca2af454d48b13164a3b53a888b28a9091a142aaa7d9a8ed4562152538ad45849d7449ab7214fcdc2c53e2bac1aa856d3f71a8cd4568c74f8b1a7cc9aecec55ee2ae852b0453abd5a182934ec576ab5b4fd165323))))))
(br 134
(br 165
(br 153
(k 7 10 0x9f17a448792f6d254ad45c526468a532493a9b4c444af858c1484af444c62224453a8d9589a9ac831931124d8e2a3352a34d2cb732625097f88a9c5797a9d4faac648b8b2463bd98e2f4c9b28549a64ec4490a8463927514681e56a0f2b59895e4c53a7526e53a842a4b99ad453ebb)
(k 8 13 0x5a44f98254aac24d3eaaad4b2942adaab51156242bd294aa95eab698bd326ab242576d254ad5273f04d57b231692e56b714f8a52f4b8ab3735686dae2b5295933114e29e861ada6594a515a565355353e2b4a10a7214c156c66ca14f65a8b6c9f8ad98c2d26c5111224a2af69a5cc5b6d3119a8a2c44a12228bac94d4d491a4d3e424ad232a6a8abd0a14d6469f1265094569a46426aa28450dce56b1a342750e36d261429f4d646c5b282d6aa90cfc648b55e8ab204c90b5b6906bd6996b56571b9cc6164745a91a9316546a84918cb49a7c4dd35b2b6ea2bb))
(br 102
(k 8 14 0x854e942b311953a1c94a662451647a468c894a66b350895a169d579294ccaaad51914335c8d4ebd0a76da4620d42990a7315b65556a8c8a109d14ea19aa8acb196b391a7caf88f22e6e2cca24a50b27489aa84ad66658c529db7375084cc6dd0e521338593f299cd5453cdd6a04eaa33594b2c4e94e85a2e46a51359185296abda194348d3a8a8d312334ea35509122da7390875a55569cfe16122479676948c2b52bb29294453f370c7ab81f54394a72bd4fd5666ab)
(br 67
(k 8 13 0xb50c9a995151646cb10a8c8aaccd92544a8cc4add1646bb0c99595599850a7d3151646ab176496b64a555508a9648ad91a8b558a2c7422e72a9d7d232528a912575275552b4c5457664a868582aee2912e6bb1125ce6b552aa6498a4c61753041a4c6bad91655d0da767135ad8fa176a2a0d260c185ce5424e5435585e94343648910c12d617392acc9af89cd4ca8d0c2f4a1a1b24a192928b1522ac109ad6d45418beb54982151b5b5db4eaa1265095b2ac55a9d7b438cb6c2f68656cb92844fc8b8589f8919ab2d3aab13a1775b6294394af5a627f652be557029fa875b6481769145943092e3512a33115743176316ca2b6bba8d164759)
(br 109
(br 140
(k 5 10 0x1514e44445dd95a74512956d7a24c850c15155b499634254553af48d16627eb610b3753b16cb43)
(k 8 13 0x15b2b68b22a4e4b8a0e86b322a50e520fa774e88310ba994525339ad97d429328a9ca86ab15b54cadc9427ea6b59c92903aca556bd28686c915614b3904894b0b9cd6c378ad3bd4d261252854f3964d7ca88732ca4688dabaec3996523450a7d76932aeacaa2546e22b2bd23672d32a224551acd8eb62b2606735b2ae106b350d4434cc998aa31518556566324a14f8adda55949b16a654447449a7e522da9fadaa357192285822f4c9284d33066258ea365a1cdc598246528a89aca5824d5154a56a235565349ca6abd2429ad948d5dd6da6129b2ab35b15fbcaa2566b739b18d313e29526b516b351162d4c9adb1eb2b3d15a996554494aca5edb44a6cb5b17a568932f63a2d53e3262a9110930469983514745a9929f94a968755))
(br 172
(k 7 13 0x142aaab469955569559fb24428adab6aa1514faed8a594a8b16622644faf41a6a15ed9551a2c8cb98ad678bb5cca8acd422f4b2a6ebb5cd932b172568932cd8a324658ad98a8b2367d4c4d646137b2b24b29519ac8eb621446d5491cd4429239ad44153959d49d2166e0c74ec8e6aa1d959e27e9c95a1bcaf4eb4c928ad2beaa5567ec985893256b32b664aed8a79)
(k 8 14 0x15ab4cfca689faacae95a4495b49a96bf3915f6995f9fb24afab615ad39fd54216ca2d69f56c42d96ba2149f56c60893294793255b65aa957596a2535519896b2a34d0c508d42aed7a314bb44d968b2305ace6aa2cacb4c462d16462b69f8a52f512af1559c860ce54a932aa23d93152b6c569d4c5cd762d365508a8d556a27e67976832cb5364cac5d9515594d2b4a88afa6aee462bc15b69a6aad9227353041a455e47b244e526a52a259aada655c5e8a12acd394993652ca358c756d36ab33))))))
(br 128
(br 85
(br 154
(k 7 9 0x12665aab4b0af419672b087498b9d06162565692a9452d9642d26167375064aad45442e82aa9554ce424453b2ab3911aa94a89da4cd3282aaccd6231c832573315d23cad9fb4c6585dcfda64ae66b919623d26998ae9773f69aa696b5)
(k 8 17 0x52cb1256a5a1ca0a160be671e4d3a5c4452d4363854541a5c652929658a34a1aa67e59a4c85926af1094aa8a504909225aa0cd32cd960b59f9174b46c69d0d26ad0b30ea73588d3438d342c3c9524a96b2b888639d45890f4527eb518e5aa5526162951d491127452d55e9d1264fe16167492be5624c9fc2c399072b43885a0c6495f4324d2aa515534cb39fa6e2ab1b1672ba4835abe86444a4a56292a79dacc57a77430acd25654453f22eb6d322333a2b34554b3588b3a54b388ea567eb14993f565415782d569b3d061615b411762be822bd1e830b1a0ace5628a5295b670b54aab22b5629309ba7ca5669372b2a2ab562b39d93b99c9416293af88eac68a292b1a08a4926d316269d0686254cd08b49a86282ad2829d59ac6764ec58d066715))
(br 100
(k 7 12 0x15313e39ac4a08a7a5a1c0fa62cad1b2a3633984aa7506bb062aab3f4391e16a4ed455ed30b19633b2829dccd7650417773b3ced97152ce9ba7e16a8d2767611155d3b4a93a73b189510e9d4193b9997357d3f1624ed0f4104f94b675667755659534dd3f4cda725)
(k 8 11 0x282928cd4951ab12824191a2c52518a8d9daec58a2a276b16694b41892ab48d93ecd46b2c2648aa54a2a2a19b498ea6a9d57899dad1b1bd6656c5a555add4ca5aecb3458596968dd144695b2503bd7c995689adb53b152ae2be94a74a9a295352e431d49b4c5d88324d2a9089ab2c65865ae66a83a59292548ed2c95a42b32ce1339ad2e76948812347343aed3e4e487242732528321690a4c59e524ae6e90acd4a52c8710e539cc9a92ad309f39a66bb1394a66a15345468a093bb2c94466cb151965d90b52cd6da2335f23254a1c54ac3298ea4d62b5)))
(br 132
(br 138
(k 7 9 0x9f58cec2b56227c950ad9aac596a12ceaf967287770bbb3a7e9a1273b50d67b289309f59aac49d7c126bd9da876558c641073f4a841cfdb62f59b9d8a70bd6daae86c912644895a6850aab53a48b12ab652268618a87156cd0ad2ad1626aad49ac6d2d3)
(k 8 14 0x4d464cac1ce764acc9163238ea9491a5611a933264a3066abd0b334e869f82ed933b928a72eca5b4e6ac5192465b62b55623d3726e8334c58ab2ad5d95f4fcafa764ee6ebb34d8a26ebba689b8a1122245214fa364652c915a4526d21a4870ae8f48a2c48696b4d9da6bd16211b235eb3c13b2853f235d858d54aaabc6daeda6c59ad6c69a6e55424cafaad0e3a484b117650b14284b315e5391a2bd62abaab3433455ac6ae2cc2ed422f556b19dcdcaba362aeb12aac5adb4e6b291928c8a4b2c93cf8ab3f8cb0b191a4d8e48cdbab8b3b2490d2d290db6489369ac49b88d4756325528d312b5985993955d564669cd4698870ca929a4af55c7456eaaa68b3276cb9b9a72966869d0d3f1a61b6932ce7e98c942157613abb508b323ab1126a569cd58b51))
(br 153
(k 7 13 0xb51374a9629284de9ac5274bd5085e4b9add2d2512a58d15631624d6969d5aaec2c52524b2b508a1a0acc928b109d58a7c2852a58c949589d4ad3ecd9b89d51413a8d16ab195847ad4bfada5c93b28692bd4fcd6962cc5a93a64c5682ab0bd2cd7626ecd9c8a12c45d95658c9592d3)
(br 173
(k 8 13 0x12b1925a83c9927d5648aac676bb0a14d56a5562acb0bb5a9378ad8c9a94b5088a91adb4ad56495151355acad761772526f15b184fc2caa85daaab59acaee68313e26a9f52d966d88d2c52545556176c58c93920c9f09d628fa4fd15b18aacfe76bb1761fca9508b11a48d3eb2c20492d76c6b98a9a5c2d6a9302bd1245596225396dd556a29c14ab6d54a18ab2d93530c95c565aa82d6bb679a8872f4c9a482857a5aaab359c85f135589324ea2c20d3a4ca1c9c939508bb6287d106b2a1d3a1123eaec7720d6a930671554e57a5a97d6221d1aab6d85acd45884790f3f5aaec64976c5a58628892d5064d51522d96564aec84b157d5466ce6a6d3)
(br 148
(k 6 8 0x2c74d4e4c91766482aecec9a48bb4e69b5f2929ad545a88c9569ba7c5089f55ac56609f58ad5273b)
(br 178
(k 8 12 0x1552ac9cb24608b9aac9d6485ca1da65749d0d3a4b064aa5179aa8b4d064a60ca5aaca5abb719aad49c9614d696cd0bb9f8b1cfeaa58d5d0ce49a76822cf5d1634ad24aecfd9227c262db44d54a1196c90cd52992588a52c526d3a9c54506e6b183263aa5155338fa59ad65612b5adcc5ad8c65a4c1f4935acd696cf1694493f648698b4a266ea2a04aa993311930ba98b514e49b6cb9aec9b959b6b4e9629c50992bb2ce56c5)
(br 138
(k 7 11 0x1612c6b9ad3490bbafd345cebe143499fb24698d31675ad8e7f550b3aae3a59c57532afa9b6b6995716b671269d1926096b5db98509675aa4ec741058dcd762cd3e1e458aec24cf25ca7d6a162bb0cd1f56649a7d4264cec90844d541e6d25ca7db627493599371623cd55965049b93baab2d4220c9f16a57b36cb64866abd971b783075aa9498ea4da753)
(k 8 12 0xbd265625293b550c5a08a759eba9cb245567e9c98234c93283730c260952872554a255554eaaca08a5cfd4d11e5492741b38c719d3f52cb39e4b9967aea26aab50aea74b4aa6d3a4854b267615e50a24c910aa52d2a914a2955650b045d53a46a9a4c48d536d2b5a0c940a9276e6a5126274935ed2d5620c418a9499773115db9aa7412623e95d5351dbc95d9cd556a554c52aaa514b5da722ed8b69272272bd4e9555285daa58b57262b3aaab569cd49c8ab58696cd))))))))))
(br 102
(br 128
(br 89
(br 153
(k 5 9 0x55413b39526a737242416a76b1432b4ec9592150929a4a76ab)
(k 8 14 0x9698655d744143dac4ab358830b58dcd6ab53cfc14e4652d67d7ee6b1d24b587b1395ad9e8b588a70a7658a72aacf50d1420aa733d433914567d2637533062948aa0a968f25094b5f1055ac9f8daad4e28b292e29ea8ab14de920aaa9d964f85b32d4b0514ab5a9cec5259e33ee612d31a95062eebd91ea714953a7c8294e835595323629237b3d16b1139a4aada606f20e92ab1533789e8b12d55894aaa2daae926b61d0c214834f85d2159e30c9f5a8ad524a2a937314f3f5589f1473918e4fcfe2257cb52929faac9fa73110afa84ab63a8b65528a4a8b730ff5f1459d8c75247fafa844788b29d8e524fe2ca54cee8aab5894514a58d94afc449695e61896ae53e27cc38893952ad4215115292d2b33d51562a105bc18a492d474a52ddccb8aa21628edceb3933f83596c2daf67f4f8358dc64cb67f53aae6f2b))
(br 99
(k 8 13 0x52d0520a31a94a9a7ca9a168b2964b52529d550cf13fb3ca65aa185a8c45943256c9a494519f4942c5a9072b50e5a4ac414d69f0d6998578da56832522575f295110a340a932996a0a8b50b0c4b69625b4b8894628c4a5438ca9665d24a2973a49454fe160fe8ea0ca39598328e96292812c4790fe8d9a529a1cb44ac9141a6620d2ba1a155a4ac9690a95d0c326a2a5a933353896c2d2b28a2a67e9494e5152d29c88b2e96446568325627e6f85a8c56a7a29315215624b452b0e534312b4e959a8ccd42ab)
(br 149
(k 8 13 0x659469f30c4fad4548b528e7ea483fa8cb516aa72b686ab1469c8ab9fc445968a5a8ad31546a50853fa8a5a9862c2a4aad46b10ad5a84b622a50cf45ac5424448b28d330a3428a35894aad09599a9c13f592c90a9689f5893352a8557370b56582854b8315a5099e29296ab4a1c1a8c678fe5394956945acd0d3355d2ca59525264252d6a292ad29c4864aa1b993d2f65ac76865653d998832841fd024a93350d5a25542ab5189bcf52d52451a66968ab9ea8586c9)
(k 8 12 0xc332ca72a619ed35694f1d2c41435b57d8615ac3a18cb6995f1574396ca42ad7b64a54a50c928a8556942324852854e2e482d6c6b29c50d14b54194b4b55318a4b55aa38594b28d5365856ca155b4c20c41a855628b2d28b3b5853d51c2c8e9469692922ca35888328d5652b2d533f186204af285562aca33140ef73a2a048b588a2a72b131458a84449659cad6aa15b572aaaf186548c34fa853f6484fc45ac54228a416b68b65b4ea62e6ab54c9eaaea30aba482a562c52b55e50b4c5955929e8a28e7acba5850ac43255e284b169a8cab182a487d23d5e2a2af628a5153052ad2950b0e6721))))
(br 130
(br 98
(k 7 12 0xd309f34e6acb0a192299cdd3eb30b30aa96b3b51a7e6a2ce7eb11579ba6656e8650ef219653a7edaa90b8a7ea2a59b62be8627d679d8af4ee7f19094aa4995193b2c56661a6630cb30a39ba969d8a8c3667631469a8a79f9a62b6c334e677148c44a8ab611a9f15a4fa848e95a4fabe46a585453ecb13e619a75b196aad4c27d55a8d2e6a52c30ca350b6e7e2bc34e96a32d60918886b50a7eb6c32ce6721)
(br 86
(k 8 12 0xb68b39baa6a5c84619214190b5b28a589423693fb8860d5c57996162cbb6d4e4315059a14a160869d2d5e34cab16655cee733315651a660c92a50669d5d3fad855952a12ae596b653b06864ed3f2764fd4260d6431ece9fd1632304509a661d0c55ccc19e85608c327d42db2e2c71a634caf918d32be6721053a7d824ed6335aa89f3244ed33266519667f34e6a9fac4a1945b89555e66a28b719fb04699352af37918abb04af99c86db29)
(k 8 14 0x60c8c4debb19272a126e28db620c27c9cd86472150a245549aa7d4213e92cd41432354d3f21a8ac49d89da7d431514290a22446ca26e54d0c4ec834889ba25831913e2ca596869da44a1a769f9b8ab28b6b1194ec6c54d0d06a19496313ea18a93f4841fc54647374fa8525588911236b0a94eaaca2a8630460c86aaa113e588b19d89d2c53b55c9666b316233eb65c55d13b5593b6dcfe524ed438a92317a968a95994625ac96dd0ca18ab91b3c14355b04a959cce1a1159093b5c6529f1b648d46c90ab46cdb6793548490a349a96651996595b67f94ce4a1a721b743948a1ace670d10e4fca1b6ca3648db2532315683151a1a7eb34fa731921a4cd821673336c30677359482ce2b3f8c8b284fb04af9482666ac727cb3a8c8cb2aa294b6c558af59cce4355508b3139b2ab68db3c2773955cce4aa7)))
(br 132
(br 98
(k 7 13 0x30cdb1b661a6463ac41624652d54a8d0e2cc52aa51e4c86b4a88ea8c4ca543aaceaa2948523c9956b4c9688d9b68514e99166c19a8a725a29cea94acc96a46c70a329c876d8a326586958e8b114661d96561379dacca330c8ec649d94661c8d3e8d1466184aa7aa39b94325a9ac8c9b932c34f8c334c4a58623da66b28d5aa1)
(br 83
(k 8 12 0x2775350c90a2227b2529542832962c7494188ad253ba1c6452d060b1ca5428352e872d0b113e2429f94c8d42cb12a4355552caaae9612c458a34272559e89acee52a1968a4d0c5091a58cee324ad962849d963510835c89ab1d4256ca646a30b11633d9585899f2b28633e56a196820eb31b1629c9374fcee324e5634ec8da7658d444183fa7d432991acc23b3da5867d2d73958a117a50b1e364fd1b2569c93f3b599494ed4b1175b166638aacd563510a1639164e6b62f66e285619dca64631ca8962326371525a5092d15156d3f2386a7f291699693b38aa22d33f4ad422972b58cf686ab)
(br 86
(k 7 11 0x8147906c325620c6963aac6993b18f1b3889daac7f608a1aac9f1a611e6955acd6234c609754d1a73550c542af594ed9214355cad3f061a8461aacd3acd24276b3559a735588b190cf44fada272a525ac31424ea7c10b574b66ab1aa9552be36156c1284c74fe86059a866b554f67729)
(br 89
(k 8 11 0x50c9f2ac9ca6a5ea84409824e9122b23ea249d2b8a889ba7d7a8ea24d612d4dcab4fcec55d0cff1507f5c9421072314ad3091a77374f87f41a851250d3721a286ab234eca455951494892593d958ab0fe549a61fcb955cf44fd219ea2b193a86d13b3fa324ae6e91a84204d64ed23173433faad3eb12c6a8a3634ea627ab92473713744d54ea36c55c8d06594ab58c50c6c57852d2555b2d4cc4aa63acee7226a9ea844e6aa156b19ecb656cf)
(k 8 13 0x27eab13e27e93351a72513230d564e5422aca334d633d13b358fe5254d4ed3734eb71504d6a3234ea7a224295124d53b39121304a944a7c4d646519fd4329046c7535272a12648ea72af6993923b2317395a0d562845593bb2a153513e51a2652264a3095264a3699571d2a269a36c90ea4483acb502226369f8a9112469f08350e5adb24664a22324711fd42a34e845b4c9ac8c23cae4a4fea31465255628ca4a56ab3f93dadd0d62b9)))))
(br 100
(k 8 13 0x1427b1124e942af04867a3ca5283253434fb6c4c8889b4889e52a1ed650794a9230b454ea4ac9928496c2d153faac4e5028a8aca2a5514b85cb4fe4a494929456b3214482aa8496c453aa315785a326089eb6c48d3328c95679334eaae922429f292c32164fe42a33b83bb0c8328c28e174b24251cad5e1dc8f0fe48cbe47aac2ae662ac7727e1627a9fa530b8a90b4cc8f4fe4a2247f52a0c85894d94ca4ce4a42e2aa350ab44f69649496cf54912d9ed2ca5a7a4b4a19c87f246936341888ce549a996124429506a1a18a5c2c21a972b29250a5a95d0c2967a5e82aa7d425265b23292889112f49f608bd285114eccd56585112528a95450a229d2cb2d09d2bcb1cb672275639e83a97a839f92d486970b133a592d25b5d3dc8d46a7)
(br 140
(k 7 12 0x4a45aa72a2c4469987491222a545a88c52d45453e9e9d6522446595ea2d44244a165ab631545a8d64ab9712867a21693294c814e99b88c327d433d5ec8c578afa885489f2b542489a44f92230d5275948a728c20ca35253eacb6c2d54262b0d320c113ea19486193ea19eacc508519ae46a75ed0c264ad558cb538a75e888a7c51a658b4b)
(br 148
(br 80
(k 7 12 0x5aaa458d0767273610ad9fa7a4e6c2d3273551376d84ecdd8658d39554db69d6c4cac62f4a517a52b0d2213559acaaacdc54cf44b582556434956855ac6a72aab1cf4628c5116a7adcd4598c3628a92d6b32ad4f374fc8c4895a26edb4f9864e462a469f5c9534302b49f55d2457983550f65198627d57373e95b0c1599a6aba187b13ec54d55333)
(k 8 13 0x2f49913750cadb2a6a9f286a8a6a52aa42958a5993d2a3432cccf09d51af57219e45a3c50e3a48a7447a958230c61b153519659a9552d32be59a6e29d3234c4fc8c4dd3e27e66a1a9c1494dd3a53a7e86b312da492324735659a90f29690252d250aad609234b4a727e53d9450e3a1e52d56a1413f6796a46ada67354557220c9ccd419d229693591b2c8eacd52ab15a4c93e1e4a1b4d0a48ca1a6e91d5d5e2ac91a8c996589c90b246994fd465a1568327c574a35c98a9909f29e6e918893d17265da4a8cb45867aa8c8c9baa33350d52b5))
(br 156
(k 7 11 0x15b50d3309f95aa330e16a1cb45e94a5453d4cd4e267114e93d13f5c9861359fae5470b96a842b73f5595a0ada04ad55ae4ea1d4a12b44aa4a4ce6ab9679122cc99a6aa12162ab3599b049a9b624a9aa857ab94eb4c3f95a2ad2d5c895c449babe8e92d9aae59e2e49bc454eb5)
(k 8 14 0x9f34c29d0a4aaac33ad44796633d5155b0430da65596aa916a2e4cf29d561155caac9b95191a86b2990a755887116ad19f49508b32d552a527a9fa2a2664ad9ea1598699576919ea15c80d69f91a844ad425caac4fd52b553af4678a8aa58a28ccf4fc33c99a757283b1830ed2c518a99a752227e9127f2d085a593f3a899cad9eb926e1529d99acc5985aefe9f1664fcde66a75589fc2d330b2a8cc59f86d956528cf27587510c362d4e6ea5cac21cc32958a3149d1574b1573799a441864cb166e0fe53a0cc596a7d422647f09f4fea23fae45489bd4572cf05199e4fd457230c9f548a34cb1427cf21e5221575b25a9bd455d5c89f54a9d6b11))))))))
(br 100
(br 128
(br 99
(k 8 14 0x10b2663f9064d91551a142764a8ac44528fe2649d418b3d0441cf543618c3187434d93150d472d13aaa84a9469d9890b4fc2ace626d3d4188328d3a1567352cae5a24250ea2a51624aa6715a4a9c858a1a5490a9515a4861aac9b28c4c692136c310525479559368334c6c588ab9ea9227ea0a92ab26ce630cab52c98a550651cac51acea091d294a09a4a5a6e3661d0e5a28641c6ca30e61cd364ad06ab42ab44f41569d41a56369991b085b0e7a42d46ad96841a553325a9ea94a094a9fab64a1873d1533f4ce0aa1)
(br 84
(k 8 14 0x30c4c9363f93ea314b4ed46ad10e4a95114a4a9574118aa1acf3b5194361ad42bcad478a3146c52b6ce9b89d2b441ad443996c5a5855ad4afa1c744cd4159d2a4cd624cd37544baac2a8d0547250cb8e96912aa312b1d2d29994725568a329c56cec98b2d6b3d19656865b4d8a82af625aa1b144388ec967aad15b4d95a8d8a75dc16d226cad0eecb082c454e65a0d6a12aa72c2aeaeac52529dab4ae92d5395a65c753d15d506562babb9dc945695d546770551cfc2facba58ad2bca199882d7485ab442d5aa132c9fd7e4a4dc2bea33f8e8a155c5294e2d55b1d9ec8415a952965b49)
(br 79
(k 8 13 0x82d6ca742cbb32ca18ab39dec8d865a0ee632ea6a1da44d95642d06b51962d53d077b3cb616a312a518a320cc1d2d0e2749515eb55585749551b14b54c9430b1568a1a1d8b6914e55a860feab41986b50fe4a94a6591115dc1cec870ee99628a1df485d9c2af073b56a8e5a0ab506cead0835597650533aca1c0fe5aa04e699ac41cc8330d6a99a549d94a4ed3a658a52769d276ad4792d2b43fae24a95aaececb9a1d8aa3928a3266a5169143a0a76a396ab41312e5564cd065a2b55e28e76b59ecac51905a9828ecf3f1873d49616545491325d9574b1573715a61cf52595862b0c850829f48d6294b4f55aaf52446860b0c60aad5a9ea866721)
(k 8 14 0x13327e99b15152670519653899a6ca762a2a4ce0b5d2662bccb82842e67534fe4aad0af5a98a54d2b9b895abc559765395a62b2e7ea4c7433c3a932732764c6caad5184394e4d956730b64290b55936832a2a1b0ca894358d51a0a762aecaa35a82ae829da8c2ad064c5462658630ca35694eb59e8a4dec6288326cab2d8ee26d0ab5067aae86274cf2ad1e2a29962a8e3a5ec2ace62ad0626cab61ad53309d29c96ab51e4b58a27542a392856d334db4d0b0ad558c58590baba148a847c755b49099c551a9ea864295))))
(br 130
(br 83
(k 8 14 0xa12972d25a5ed7427d432125a9097a6393354cc72d8a1050cce42639074b3da76a32729ea5a579210a990a7d4249454a4aaf2964a95257869595255e98ca8921a584c696334957a435429f2629289588942c79989f24ac722aa8aca2a469595473f9daec27b0d2a3214ed461dc9f13d9493b5ed74544ee2735b52d3f21918a314da8cc5392a34b2733ba9b2c92a765e8a126ea61428315e9b125285062f686ab9fc6c50aa29e8a18d8b2c948693f3ec444e9259fa86b64fc62cb462942c9d444c5533d1934b6cb3b519514ecac93b4dd31a8a8cb2aa255454a86721435198b3cb6911aa93f5466315a98a94e45f673612ca54d659fcc4252a959672a116b54652585779ccb48aaba9bcee86db)
(br 86
(k 8 13 0x14d304a693bb68c713e61cfeb31527613661b0686169b694343b389ea86c31129fb89231433d4cc5a94260d0e1a2c53b639712c44f6365713d638a1b297a9dd6e7f291464faa628cab09b14296a8db74352c8ad4d9e14631c9f55c8cfe2ac9b057b4d375399cc45ea1a27d823054221a27f1b54a8415c54b0d43290c32ae1b334e8286b628686db159348b2b4e87671425e98e998cbadd4d9e2ad3f58ce4555316d89b1594da2a4fd8adbb2819e9b2a50631586142cf9c8893167edbad95b273292b64e652ab9186d93f62d969628c6296211534abda69b1822257a50aae6721)
(br 101
(k 7 11 0xb18a34e6a6cf02a67b4b518c52624c59f51456a67f24a58c94d757b16b3d4e5862a4b54ec54ce6a75b1312867a09f4eb0d23ad95ba992d56c2ee633da5c344f53b5193d56c9ed2e1a27a59677291a6aa8fb3927711ae867cc55b27698c56a6bd13e9c8177374fa86ca5345cebb37a88629515dc8c509b739ad9510a3629623142a536cf6dcdd39a994d153a8cde9721)
(k 8 14 0x12d58cbe57cfe12b2d1cd0ebb25a349122635314b52d0ca630c1cd2aae9349bca4a53ba7c88a863f830ea294c44a15487f52a6c4b6ca9eaf6ae8a913b31a987f28494abb2da189d5756554e76a3054cce9a29aa950eae2af314a55e2534324694abc52d4d99c44578a5a9b3388aa6d22beba2cb4b16d94d0e5b0d14a579b623a8752c4fc8d335d931131a9c5486cb4496335d51af4545436da3604dc9623691b69da8c5195f0607350a54b69474b16551ced761a69b111b28e6bb1b650b0eb73f0ee50a7e56d310a1a896d56e7e2a2a39bb6ea654427d77379189fd945095f51a583da3c5a952ad8b14aa6c2569625536a31512964dd36af4faeca885462250cdd362a311286b629a9b444a14ab0e6721))))
(br 86
(k 7 11 0x9b0bd31e7f1b0bd8dd0c558bd65cec90a72242639ccd392890d649fa77256293b2ce5893bb8d554d21ab3a7e9dd662b5b146a6959aea425593f8d8c32ac51b1d3fa189f2c5559dca452e1a18e51b0e7e3153b958a192bacc3432d4641aa7221572b31c95a55625a4a325451aa495b1e821472b18e94a9b4398869d2e433d)
(br 83
(br 94
(k 7 13 0x13752c9f90d142b1cf656832b72314ba18284fe4b4c23c93b0d27a3ea8654e6225a551fd436524a495433941b6ca5aa6564a5da52191b2c4f51d27e364f656918db4a498cf686ab12550a429882865b4b4ed9e94898d0c2864a8ca6f3b8a895574a5cc67aa3)
(k 8 15 0x4fcaecec48a5a9ed2c8a8878ed4ca5d0c4f553a5a8612d28696db12dafa6f2b1224a547233b8a1131584d29136c348ea524ec95cc67a28e8691aa45086d488e64b54b26e86484bb91a7c3694b1b52dae8bb26d3e2ec40a8c91abc6d8dbb0cb61a8d2c62ae8650c928a962d645961a2658b4b3c8ab4aca9296918915d92355c350e48c9e93d95a470d51896a3a4b4a186d2c21a7f9692550a0ca1aadb69d27a286284a5b2d473d8695348cb087b9f87f5f2569f8aea8e4a4fe1a75286484bb918e6872ba67ca396cec51a629b89fd7d118ed444ece64fca186d6ca18cb4ed3151cf58a2bf5350c57cab6d8bb63cec244c72d9571b8aa544549d2853b6d9114d8a152c9b23a63a1a95aae864f54b32cdb0fa46d375313b55d0cc627a90aeca1a6c9092ba1aace6242bb2ae461229287f96b6c4da7c5d95e8e92b92c8506a5))
(br 98
(br 173
(k 6 12 0xb2d0d3f2b2a5a7f210dba1ca45e83aabec3958db2e232c59d834a9b765afb0e7e36c4aaba739dc949d8db30e7e2f45ea7759a1c54575a62bad3a18a950cb2d7cc0969b2d65873d)
(k 8 14 0x2548727ea08b9254214ea9494c54d722da1e86658955c4872f49fd453d95a8ca18c3959969f095b0d3e0f29513e8714b2bb436d94b575239d95d30e567715da195d34d23a5a765f51851a874b28657696d313795b0d1b4d82cb2d2bb69a18a8d743bb4d23a5887052a546f6d9de56a31292658636d2b2969594d469f2be0c48a6221d3b4b54a4ec5b5a74b13b506ba98d4d364f61a0875091ea35e88f1229b1319ea8d2354b3c43a7614e863989daa294c8d96286a5d5caecec5f15115531a59dcb1aa6a8a7a4f52b4ee6ecb25b235194b5753127c950fa529cca092d5453d32e969d9211553195a8c51957a5a37434d9fc4f5425e8919f8c312d5766ea313e1f5594a832e3aa354d44b19835c4872f6e60fe43a54bdafd96562549f08727c43dccb69ba8e762a4cb21a96d953d141b3b4e9614b90a7e46bb))
(br 92
(k 8 14 0x177251431514d509659e848c6d3b276afa5a1434d8689b639d450506504b220c9b28e8698943868832369b2ed8e7f262a198e30e7eb18aa54a88c712db3aeec232e7a4b4a125b6513db2b3e1a26f2b14dafa6f5b27696cf442a5a63b3c9087f4aac64a4b5411644f65b4325b3105da55473f146a0a5aa1b1d0d8aa9446d1e5788f21c4c457b2931a991a75143559114c4cb519fe2abd12d8693114298cf45e93d4ac744f467cc71228531a6c36ca4c43f9224c4bd436d2671472d1464f9362152d50506618c326e37438a931106cf0fe4899c6d84a9b6835d9f495cb64a9d)
(k 7 11 0x4348e8fa5584190e6d8689b54b3c9e89f0faa992ac48689b20ca3928a348d3ebb0fa50820e4a7d4f92554861ce5531762867b2b29b2327b4b86a749fa7a4ad219296552d4d48ca5cf61a21ca307f509512463b3d4e83e8c39ec75621569ed6cadcfd0d8aa544ad0625a4952d3fa854613fb293e92aeeb64c4a19488357443b4c2554298a8e7a464772ce98a5451a862abd)))))))
(br 98
(br 128
(br 79
(br 80
(k 6 10 0xcb50c7311582a4d2b22a84cd4ac90e4cc8452e6b7d026d2b9bc85860cb9ad2c90cdd26ad28642ccb12a859973f12a65a173549895cd5872d)
(k 8 13 0x232934ec549462c33f9d8934ee66bb126a58935d88c8b69363c6cadb0c4da76286a9619bca0a5a445464743fa8cea11554622a39d91b2eca34384fe831b15a5dcee322168d92293216a320ac354830e6a28c872dcb421d3a40c444e9868d92bbe90521d5a772a44ec9d9a8778e83ba8e5ab9237194c89da6661d7451cb417253519866f1468d8a39de1c28e773794ad49d90e26b3b187114c93321ca39488718630d322ecc384a54309372ba9bcad6665a8e5a2554b28c94c6ccb486321bd3723b192ba1b67e133aed666a6909d5ecb513a94cd45793b335d89d16b3f8d89aa7596811265cd6651a6a6185dd652999959126538935d9373f8da444ce7665851c544e976aaccc60b2e6a2cca346e7e90a660a8d))
(br 82
(k 7 14 0x99cd446e5a26a96a369360b1c99c8492aa223a93608de4cc4c541499418da66c70c1639469992d5467735486f2a90b39d89a9ce5a49935485963788d91bb3b1c9d95b99cd499c86f29918e4ed4396a43290ad8a93390a520b128e5628e7eb396a349095a2650910b5d9362531b2530b49b1e5aa1)
(br 97
(k 7 13 0x99c1425526ad92d2af412aa50559b3955ada56162c5055044c95b82a82aaa54b399cd41332d4a82650996a551a0a32a4992830996a55432b1265568a136a1b58b5594a1ad8b5254ac9322652a5495512a992a56b45858a1958a9b4c9bab469a0b6d082a6ea94d9664aab62cee6930adcd6aa4d6a2af2866721)
(br 88
(k 8 13 0x4a4cb0cbb095b51526d310b498a132c9369ab4129a2a4da71d2bea58829334b25ab4969afa524c9430b498969bc2333f908cb96d2d46c701cd328491d90a4da6302a9a7f4b4cd0b0425274b42e3b214ad369524aa2882a8c2b8f2d39a89346c1e696518fa8dc1499a8a20acb28c98a66206a69b9a8af9f81e66a9fa6c9aa8cfad3b684d53fa5a369b50c4159626d1b20aa5a168d9ed6a93121658555a93f8ca0aa38e93f09b42ca5b2e7e16a4dcec5ac2e6a93137432969aa16958a5a77354fd2b65a8e5aa909da83531273f8da664ecde236798c846d9f5350c54ed733698999dc2662a90c1465a4319286514b99a8cf57d8395cb51ab3)
(k 7 13 0x50b4c9aaa665a4c49946c70858f74b54caf2a69b9a895a6e8652c4d91da5c851b153a5882d4e42cb49890d2cb3a429da56cb2962d682099b3cd52b96c2d46a909b286a6172214a126ea74b9aa36143352bc9b12d54932a385a544da76a1882ad450e0b538d8969eca348496a3656b3)))))
(br 96
(br 93
(k 7 10 0x284be930b3afa967f0d339926870a09a67626e6d2670d5787f9684d67737136349134b26e24e973326a0e6af24e4323468a59354c6464a6670d4b5429f141909414753248d5b4cd522044daa4db26691a7c90cfe52a5)
(br 89
(k 6 11 0x4ec93058e6f3b50f062442526956a3a6f23a9096348cdd26771227f0a1cb4935688da4d2d8eac44b63646d3bb99112f73b4ccde56496d0c5eec6aacec49cce6e4ee469f)
(k 8 15 0x4a526c710e3990d49ab4a589346c74484434fe90ca64625b2310d34a4d420439fe5290c8c9494a9346a7c2849bd0c2847754e6e734f891286638489ad3e6f18e31efe31d2150eda47596223352228dad91d2aaa1232adb2d2cab8acab51da98504d246ab45ac74aea3a9167839a42489acaa8246c29aad4a19494a774fcdd26db14219e9127c50d551d3989f2cb3f2cb37056cfd1d554de4766f5315a54eab3b2e24dd22aaa3a4d48dad88cc76cb4b499372ae96d2e8613e8ed2c4f8adaa8a8d063b53658556a75f2834b8da6c1ac16aabd04d2504e6db2c4a556886ad46dd5d218e96515a7127e88a335b29614bb2ab5b7214352246d1e4a40ee6d1cd27574b4cb133a0dfcab95732e43552ae4a50d5aa431d15b2cb214352688a4536d3)))
(br 88
(k 7 9 0x8ea4c9dacc59922aa8ad98d4c59aaa13da8d2e622aead0cbabab69f55653350de9bab64d9554c44dd0c4f51d54d2da61519dd54afca6373f11d6593fb892a133552ab35ad8b2aa29328caaa3a24d5ad3a584f95b3516d474f61429f65cde465b45ea44266da9b9669f0d3358a14dab66721)
(br 84
(br 144
(k 6 9 0x11d04fcdd772309f65a234b26f2917730d7634d530bb49b0d5a1b6932bb514f8aeaea9f0f2ad2a2bb9b8bb17adb9fd6c4c69a3e8d330d7a282b35d9412b6c35685d99c5dd445dabd3f33)
(k 8 12 0x12336cc32ec9f17a9294e9104ea66835d14b14f438e8db489234fcdb21a50b2c32e4649a9d254fd44bb855d26916195d32c6dd0cab9422f522c32ae61902545424354d49522934fd6c4ea1ab6963a98a9cdd6d9d86993761d34659b6a99a62ae48b6d875105dd467e27c49986bb9ada6b62f486d8c2866abb151508a52ed869f99c4452831ea2a5bb937618226baa527e99a085d946bd1964489ad5e624b542c32ae59d8e9fd055a4342837f3889f87738b0eb65054f69544bfae22feaf4eec75d4890d2669dd74a1cb488a5a9dad4c39519ba46444db3793b4456b5b18e4885467723518509aca1b6d1b619c49b95191942cb2864de662bb3b264cb91a9d3e282a8d0e3b29))
(br 80
(k 8 13 0x1769f4ccb38dbad89fa6a1a8a90d2ed3b5113b4fcb421b512772daca24276a227e7626e9f1354fb0e672913e27d6a9908695a9313756d0db624d8e29c92ab429e530d4f90d21a9ea7cad98e9f829d3f3f468af30cada86db86a4463a76a2236c305cd769529e369da7c1269f9db1e2b192b2a8879122aa977510f3352ca5955a244bb5ecfeb6165a88bb3ca4c9faa2a30b51e551498ad51b2e961e4253753395e9f0ad4f97a17b59928bd388bd15594973a8a7eb61e4994ab0e661969f11aa6d4417ac34895a5d8912ed26791378ca5233c255769facabe4721)
(k 8 12 0x26f5924215553a4ca3a8d2c2d52616a933a96354cb1976c3a88bd2a24eda66a29c9d2f67f5b16627ca326eb3b192922551aa8db26a9f2ab1509ada5294fad5773b1592435b468b9c94a8d6c27ea32917b596196733266928db2ec36d6a5ea74a5adb4c698b0b6cf2568519853e29b3b55c238c73993729d3f1548826e6b48a62bd2625198e488b3378cb18f411662ccd639a451a9f4e8a0cec65aaec30db4fe769f5a9231769fd6e4213a1b63ad644b61a34a751a52d5b30d6abb0a330851a66619092d096af4a6c36b28d133599bd3a26e61d6c5d94659cec9b93ab1ccd6a9f0e21b73b2a3339b84fa354e17693086d4666c316ad3ada462299))))))
(br 90
(k 7 12 0x73294858735395aab2428294b528734ca6c2729aa427d5588ea629b2249a9f69652c9d135a5cb54242c39aac96ad23b912416334b53a4ca1a664fd3555a42b32968d895d0d335593514321619332970b46d262a71b4cd2159a7c30c9313e8e932b38d826a8f96b0c2632d9ca4e164cca5c6d0b2c44ce224ccee49b0d3695)
(br 82
(k 7 11 0x1cc9da66bb2429a8a1b0cbb9491b262bb9cab457d4b458a5d5c26a96a4e96c7484f2cb2529c9216590b5247f15b4596a344864a82890a6a9fca44fce430d173756849a1695a5485a76a290b4acfe9f116a5a0ac796a844fd338291d2668ec169630d434592d0476972149b2d52ab)
(br 78
(k 8 12 0x4d44fd371b194236a9a666f598952ce6ad30935493323c571bc498fe910de9b59a3408f96acd1a2226f26735266c782849a5b051534d60aa14ab0c1269fc6d6632cca232871351bc9dcdd670546a7c9fa3695a2a5253f4ac42d0c9f93ba4a6b155987f2a5364ac494db3f25a8ad2457e5b35568639631da58a92aaacce54b2975d1668d8b39dcfca595b093598b350d5667358283f95a23b2ba1a669f2a50eab)
(br 86
(k 8 13 0x855169690c7452da70512624c9b69cd4c71a69a84dd2d3546e0a136af2429346a549a93746642465352424b66a8d4a82b339abc8426d2699933236935998f5309b56e673582b0c9d9864e4c71673f8d8ca122b34849ccd4f21dc82a4c48acc414ada2d319a96695698574cc6f26b052929acb44d5218283fcd4a5d265a8b136415265247f5165a954684b549a1a76b3166a1a96c78cac458a3a266c318e28a932ce7f1b133599336194b659e46598665828a5cb4909459f9339ac151a4cccb46c4dea6b326e31c8796ca499a6e1974b96cd5429f14961a664b4a5c7686284d320a85a4d434586b08599721a2a92c30739f9861452165b1d95d0c1cd429dccd3e096a3b73b3d253f28a9bcac8a9492932d4556224e0b430a2cb5624d60b3b13550a929dccd66ab)
(k 8 13 0x9aaac4848b31d56a727e29d359da8699893277333789969acc32c63d95562360cd56b332d3e03facecaab143538998feab59a7cbb5d13f558498934f9bc9faad66658a9acda71d27650ed29a94b63cb424d53a589354c498bb5b6ceaad2e6a126a5cd5422d6579855b55db29732acd3a18932ee773f0b9d566735266454b2c8425d1454c75624ed1b32d3f5359a342cd2d469352352d5094926c59d1533698a2a4d431373323a96ac42246d8da662bd11236752651d4b4f24ed1b4cd1a9f2865d896a7cf2a72860a95))))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x200000880008000000000000000000000000000, 0x8000040280000000000000000000000000000) :=
  (br 124
(br 165
(k 8 13 0x17b14aa290d51552bd0bba29454d94554b5421da69a8ee0b2b557735868d55453526aa8c353f2d2fec49393b8b9a99615944e982bbd25314e6f61dd5309ea7e5b892637b548ad16fbcaec770ad2ff5557d4c5fd65ad8a4b0450acb6faadec5a8832ad725da7e6a59455d253909f86dc4d592dc5b274fa8c8c2a7129a811a67df55f55155b5d36f609aa8536b9136a928eaaabea6136b92a2545234b51abb4f8d55ec5d97260cd55a6056534d51155a9d34157514fcb4a78a9b06ab355a8a9d552d2a73d27a5aaa57b21)
(br 172
(k 8 13 0x988d75467b2d04dae4a1988cf9a834d2b2d15b4384da559e8daa8a8b24286f62869ed3a6c8426d37325529a85da749aaa4a4a5a9b2c29a936ad8aaa6ea6af69c9427abb15f55698adcd4c5d45579dc8c27ea213655ac49cdec2ae73438b8adac4555362bd537b4d64a34d352735191b744ed55929ba15f252466eded524e6862832117556d579d859b0557239aab4244fe4855e4c42d723a4895aacb42155e2153a58c944a9433d5d89cabc9faeeb62543fb1f4f2f66326eb32929893a52525649760d6ab2d272dd272cfad6adcf5561564f71a24aab58cb4ad92555cdc2ef25918b14e5bb7b1252beb628492a25762152524621d124de734555b4d524f686bd)
(br 158
(k 8 18 0xab85290655a6ebb2d1b25c8994edab230a1ad82853ed50a555af6d73715e242b923cf6ad8b12bc4852d50a62b94d895374abb16b5af4634fd564fd8f17aa28b92aed45568b9f2de9f941556af315d89525a9ca94578aaabeb62ba59a7fa11429d25aae93ac92b7552bb395595d246aaa441230db58a1b2d14a55daf42f51e4b54248eaaddd28952ba9ca4aa5152b915ead96b5949d1558b87f23d67395596b5956955576bd2aa2e4b31666b2ca86a6ed62ab8b2225797b6b5d9554feb6d5c4b4c5d8b90d729572971b2968de45c96ae4a94bb2537176598cf57898a461aa7b4c2ee929d8b5a92b0a571a5ad5baac8daa294b9273236ed442a54a505235c9232a5bb350699376b56c55dba273555eaae2f43)
(br 144
(k 8 16 0x34d251374d9a75509933d72928b32bc91aaa3434d5e15ed39a8d90faafaad7492aaa98931556d629f252a331263554dcb4aa95596a822a4556f6b2abc599226353154a85a74d1172635134cfa2bc69aa331ae8d350469d569a101a785d95658d5d4f536622ac4a8c1589ab97aab4c808bb2ae6228f3153d7351968af0afa99652269ad314d96aa64a264cab0430d3e26e8e186a15dae66ab506cb26aa2be6e2be4a1372d1372554901304579ae3eae66aad1622eeb6558b4d345852a50d55aa2ecaaa624c4d2ab968b94c498cb49b858b4d2d5d94d55c9552bd)
(k 8 15 0x287392874d5145461b731bb410c11834516b5186869b7673550306e3558b855a038988cb4a3826d66d3968bd949a9b4eab251aa5c86aced8207ba4dad5b14a309722f4754691e2e4f62950ebb28a5a94f5565aab699251ba5161b61548aaae30da8c8c948ab5a42457b551a72d8b84ab24dd16154af6222d2aa92ec915d969baa94d45c99225aa533d3626b3f55b4e4aa3272304296aa98ad4a95451115553cdd69953239682a5bb239a89cad25a6f6a91ba52cd43753f2cd562cd7625aa537536d392891aa42556a4e8a7a7e59aad7ad317aaaa462a4aab4e4add054a3dba2d4dd91cd4a789b15e5d9455255553d56bd1424dad426d25aab75a653e6aa1cb6eab1)))))
(br 125
(br 144
(br 154
(k 8 12 0x49afb6d15a6bddd3f19b5c9512c552126d36449cdf6db5718a4f95b732ca2a329bb85cddd599285ea7d59151c78d7a98ad2a6bd4fddef22a78d0b546d8a9f35c5c53e6bcfc4e71e35e7f57b6d6c589ae9c8d34fc34ccf5adb55a5c8d717156e7ead0b59faa29f62d3c4c89f17ad715e29d7aad5497735c55d52adb4cf45367e29b3f689a627256ad485b28c52b42c4b369ce462aca58da6ae505532a74d2524cab4cd132336b33f0cdcda7e50567575786294f5327cb14a57b55)
(br 158
(k 8 13 0x2b54915754a545792ad90ea153539f8a957a9c29d5214a4aa9d5e14aaf56b3c152af569a6b327255d522a59e29d922cc59952cf13653b254a2ca6b8a364d5c449522555b698a964abd5b251b25bca9578d955407ba9c9552af15b54d2a54d533f5396515f6f2462bea6a908d57a7ea7292b159b349bab607f4d927535397115f5b3689fa8cb11b2af03ab254e57c352a264a8b64125516c9f44a96a6baaa388a8aab3715eb4d6d2544a4d3e2aa9315a95871496f28916224c499c5136926566c52ae54cab27eee5895b1492254b5298a2a4c9bad4c64a92adad34dc68d9152316f227db2790d76c952b5152316de254a6aa6a5a9e622ad12c910bb296a28cb362da6e20b159d4e560cda6da444de49f8b1bab66aabd)
(br 146
(br 166
(k 6 11 0xcf2dec533462a4c6299abd033e4457d55365bd465bd9e544b8abd8d16aae95e9b53b2429d92668a75ed2433d122eea7316e6b91555c55e35c314c9b9dc6ee2fb7135eaf59)
(br 172
(k 7 11 0x444588a75c623972a6302ad15e60af53f5b066d555e19b5510a58b1ebd1adcd8c12beab651af11a98aa94ecd09135d62bda4dbcb9a92cd8c5334bd18a3259b51b89af7720a5f55a1265f58257ab6720af56b3c57946c564862993535f5af57)
(k 8 13 0x19a434cdd289f0c9519664353f77b9d44449579c84093eaf215923269209564d5c5cd443254b4988832573490a52f6936f1362e6a35785d946297266ab63349719305b6860a9c932956d0c1beddeba56cbbd745566220f076f09b698a741aa456881aa8aa94acf3067293082db51a66864a9c93aec455e26e9b0975cdb42253626d728518dbf864e449cd572a2b6625b4656e3912e355b7abcc78ad5e5121829b2c467e3d6f9ca4eca27ca734c2c58a163794496f5755293171bb8b2de5625cacd7a1a61376f2a55ec91775c5525c8af648c91736db28a935a52b3cb198ab4314b14d85697aa949b5c2cda6608be95ac1498aee9452df55f39ab9571554a96f55d4a5bd7b31052a6d926bdde9353)))
(br 102
(k 6 10 0x15ed115957922c510a5555ead2a2546e2106b7952af15e41a9c57aa2aaa92b3a9883179449b32b27ec92a6324d9aaab6cb0d2ca6ca564ad8a315a229e92216a9dbd591022ad6b3f34eab4d)
(br 130
(k 8 14 0x891065584aa8d8a2a65966ea7a9b0d4c454aa3494d8a504ad46dac54c4a894b4953b24599626744ca5449d6d8a574a79336d09359c34a7aa73160826db252c3414a93368fa2a2aede512acb16e215d5295ec5292526a2a764a7c15e649a695a4ce48695612aaf2c59e6484f9574a94a506ba24c912551ac14d82949567abc4f91ab1689750c15d53e2bf1a8d0afa9a835d3534d628b29222356560a4c4a89b4888d60abd675513f5993e236912d58a2ab41565822c4b569898a72690751b582891824489b64a16ca24caadf41d5a64b8acdf53655b04629633fab81a4c1bc9537d0acd5e6e56449aae346cb53988c1aa9d55ead)
(br 168
(k 6 8 0x429832b183550c14f84fb05ae2e53fb28a0b06aa950a74f89f09f57a6cce1667b54cd714f56e526b889b8a7d26c5)
(br 58
(k 7 10 0xb3554b8acb4f0a7649713c8b9325a2366ab53155a9957a085ea5c4daaa35eaea30a35e8a75ca16cb3f2965ce82256aaba95b9f86917264a6cce2b69f1556caf4ad95a56eaad11532ceaacf4995b2949554abc5052a0d1a9d76ea3242bc9336ab6ca5d494ab6aad3)
(k 8 13 0x24cab18aa313651cac24c895e98a912524496d57489ca8d92155d0c927edaa7628af216aa14e9514a4aae4c52fea4324add06ca2f4b3aa9411275d25427c9b2cebac5126d694a15a649269e56d6da094f24e976514e26e334f9654d95655d6559d55821a3530d9a9d56ea04db66ab532af4105e97256993539895ba0851982d9326ab659fe4c4492b14ec9469572ef5b1255a5355363460a7cd72562e4c15686bd25295ed950a3042cd26579b232ab4608a49f48d2aaf4609290a3568c153b645395e41956895ea16aa29353594af34c6ce5c2157a3649329d833f192146bd2bc4db05b35527ea0a5628d7a6097d2a152931464994f3f09f2cd2623456a1c956788553abc6b9794a6aa555654ab054b7d))))))))
(br 136
(br 149
(k 7 13 0x5bc6295146d1c2cdaab2841922a72a2c9153a8aa45755153d264a5442a55f5306a942b33153b479a868e4464a6e584d1316d227563c19f69acd0cd13657d4d47ae842b36a218a46b369b591aa2e4c1316a209f29ca23ea7451b369a26ca318a54d5e20d4e315377f9ad2cb28d559706314b527cb32da9d2b2d7abea61ab5916551b66c65767e334256ca26cafa9d74a9b1a9cdf45955357d2edf3d)
(br 148
(k 6 9 0xa7acad918b5114f2e4b386d7492afaa8d25350c94e94a4d56a2cca15e9512d259cfd3562dd427c8dae98b59)
(br 152
(k 7 13 0x60df46b97c75284172a4966c1b2c94574d7be942d529a9f89fa6cb3609531829fa281aa9d41acc4d94ec91824e8c953a7ed21a6a9ace730517a28e50b253a5149fad64a166d382a8c8297a6a8af28c869aa9bbd8648c960c14d5a98c928abd136c11830516a26d8251d3ad54fd2c2d36d575aa1af5d5357b59152578a95a96636455942c912ab6b5d7b3d)
(k 8 12 0x14e52992c114ecd28a66a8c24d82668b99aa5415e3ca0d4e29c28d4ec95a8574f29f956a760856ea7590d74994f49a2af45d55651aa64f57a2f49517bad296920a8a54a564a6d9e304a1182d7498bd244c912227749649dc2f59a4884147960a4e8e1ec9b64d4c3368e2a687254a326d933f53aa4609524a94607960d4eb2254b5097668f251a9c4a9511e54e548792956b4741961574304c649ddc629ec8294e62d4c1e4c1bb862a9d1a31462982a7a9d1c3054e2959f6348acc0a764d452215d51ae426d4e5eb256a2e4bd14ec954846d4444d7429d6649a0a952925ed65829f))))
(br 130
(k 8 13 0x648c940a9c64a8455d82ad192988c1a88acabcb13166a95051aea4cd259219e66d26722d48689d4e67ac91e54256aa40b52a291a9a0c935786355b444e95a4894f2a26acf573508d12ef5313d556a7355795d9d8cd054abd512759a832a2669a291a4acc9a84fd6c57927451522c6b741689814d42b6b741b68c92a4284ad57cd434cc557acab39e89eaa44fd4350936af1224fac46999a19a9d4193e28551162cd48ace931b2aea48c1a885acd52a16ac91595796ac50afa8a7ec14f83052650849b049144d446995129ca89629166d240f27f5095a545222bd3b60d64589425796a2849aa9c48a6a4eea6b1668af122b16984695aa8a4d8339598b32929b26a244afa4e04a516a18ca53556627256acd8293064cfd420f3534fd5e4fe762bccd12a9fb2692a714aaba76215393a81dca766d25224fac55325)
(k 8 15 0x35c5393a5c97ca1193311aeaad442ce8aa8853af45494ab31675514e910952a54ec9a4b344b8ad2a2c51551536327506bd538931dc334c9419265de6eb7d4d5e55850b34bd17a91554ad59cf42a5925e8b931ac9314a8b371e293375bef615ac559a8c13ea1b16a20c5a8d4d3f2a76f9e8a3d14a9cd42ccafa9a6b516695117a9d2de6cabc9b8d9bf8afb7a9c1b37f5bd4e579ec578c5a8862d445ea74c6334c54dd6f3da8c5c9421aa79555b2302c53066e364a12bede9ba5cacb284993ec1596922a6a22a29126aa9518648c944a84326caa7314bc95351142294bd2a49112254b254f4966c94192a9ae84f922c5a895d544568ad5ca155528ea7a8650d3753cee53c57d0c934fb15b20ea1aec5a8a746b9922e53e2e4a39a427e8f9d5eb64599925eaa6eb29))))
(br 134
(br 102
(br 85
(br 83
(k 7 11 0x2529f2cb2b12d184b9949475ae22b325a88863c45492e6ca711a252c4453eb2d1e5627c27d82689ac2e65b474fd67350968d69f18b9b937aad965227e574309f9497253ca389f51d3f64da460d2e2228e9fa5c9d24268d5494c8d4b5e84294339a7c445294f98f512744a5bb3f50812a636ad3f4728f4b246bb8950c6aaa7e8e9fc849fca65b0b)
(br 78
(k 7 13 0xad15b432a456922216ad5084de5a1ad0aad16934e6e92a92b30fe5ea858235c96acc95a85532914224494a859226abd166a160ce442d354f885a650631d424e52a2449a9522a66f2b26f3925a48a6a9f59c443f937a189f9c84ad324ad5335157b4aab39169264fb2957939125a8a7242d7b29508af20ca5c2c9ba7e22d1)
(k 8 14 0x834886f1c52ac92645e9214a65aa9142648954c8992a4831064fa8652dd1521ba9f20d42488af55532d11429c834eaaa121652ad121548a7c459220e52325ba568a8db4a8cac4ab029fc84a189fa7d2b1bb43a889f204ada7ca42f547b4ce5722969f264548f6529554cabc174510f2874f93f48af5a27528ea78a93048329ea1948991434893ebd1a6a1689390c69125b2b0969f53e4704b62290dcd3e95a0d724a48527294a855a7f0a12f6422b4aaad251a86524dcaf15ac9132b91375c82f499b4b44adae55f391a634ca3ae55f213a92d18296acc9c9665c8b9326925554996942d33fc549c90b4c9522872d648052c8543349fd06a159929256494a39d622649a4959ec4953595a8442e229aa54995c90b4a44a8c1a1d244a51e4a5728528642cc194a7290a855acf)))
(br 89
(k 7 11 0x1432913b1135412349948b694e60ca686bd04b54329a198a9f02a4ca5ac855e88879284c3488b5554509aa529211aab9346a24a46ad1d528325231c851524f52a444b54262a7ed67b0a7688a8a84a888325e8eb928ea915321968a112e52b144a586529aaa91722529f294fe16b2962a166f2b)
(br 97
(k 8 14 0x56d39244c10b52bc4cb3c9d8898269d44ad92995d0cada564c95b4e98335099a3969a785ada420d6ad9a884ad2e4f9a44f92e53d4771306530b05a9433715226e594ca5c25d5b8ba0a508815489bcac95cb5329f0999ba0a20a9ba8c54b4c9db4a46222d33712e4291e9f12e23ca34fa641a49d9b95b82a4453d6b15e50d6d3e12e50cde5648b64a3a56244d20d64ca7d2badaa65230ab5d44b5cb49116a54d425965b2b2a65789f96d1e42c512525592304a16998a4f5522b69da495d27e9a98b6513b4915250cc5478c54fdac9289f4fd070b26f2b948a7ca5351294d702af52672ad)
(k 8 16 0xa9ce4c91421a4c9549ec6b93f344a1b2a962e4949229ca861612985aa4b913aa1094c861652482c84d250ab5922b5aa31464862aa6429c91194c2d4a97252296721bd924a4d1554c917232542aace44aa529cab616324d519e91939326a65b252aa89d284a59c8754a5927bad8ad0ad4e616a52f45c9424eb2696af0c92b6aa285359684c96b116e888cd464d94de2753f2e44d4a75ad5415343948aaca55a4a54f2d13e2656a2e2b52a652dd0b7aaf8f0a92e521446ae9f96955324a15796c4a5555a84aab59209fa1a7f296e9bf361698894f4fd5194b742f5b207f94d8d3f64d542855d94a8e1729f324ad14290a239bab8bd09962a96df2d4b87d5442deb8b258e5fd3f2da58c91214b57a52844a5d2d25aad64c2c9693a5297b4b698c915106b6b45cd449d4fd3e5255d6f2a34f90c2c5e9b227cd32bd4964d2e46a3))))
(br 108
(br 93
(br 165
(k 8 12 0x234c9354415aa354f6af098dd56a11ab2cad929b2624f46a99331ba890a62c913164a855e354b8cc545968356637524298abcc1bdb14a48b99098a1729f35536414c929a79ba92b26290b142349f90c155e4158209588df4a3aa46a97d4fa6c4c5496aae4d70ea64a0a5ad31be89f192d5b8911414c9b2b165b6d0bd5be466486a923baad44851ec9bd8649e449936649432d6385ccb4254f22f65ab5324a14fc2c2d523468c501a9e47b5c94eb5889815b4d125aa7828b699448a342458e5b491a451a31d0621d6aa722e9183ca7c815aae5ab51)
(br 130
(k 7 11 0x13d2e6484bbd4427ea3299be0429b210af27eee63d46e627c4fddc2353e9b9bdb44de522475b08fbb93737a8a442853e2a2b696d2b7519ba7d1a56d4527d52d127e26d3e9682c936631ab3f1523993619bbbab69b2da7e6e514ad91a235376d54506314a892aa2aa646a7)
(k 8 14 0x1733f0591429b5ca7cb8ada6b8bd56973732a2354a729951b89ae8332aa48834daa2c08c911a4dad6db551494f90a04fae6e2b51295ca36a22a242db53114e4fae58a2e4a895eb5d6d5216d4693f5cca4326da2d57253c4537370d75494d13f4f29ea6b14a95466235d512a4fa35453a7d7323292b0898ad6c7586e62c250a3464aa464a6d064b6aa29d5108da69aa64aa46496a98aa2c516a64a6e6e2a42b4b53157a64cc5519184daa2b516b9f8b94f8b92d4c9286e62e5072d2da5c94e2cb312e68f370ad2a4a7a9ac55466229cfa235732390a5494841a9d923248d27f6126c28a326dac52e6237317a839689f2342356a85095469869b9b86bdcc13ec529ec2429aca8a168391a8c5ae5a2236b5366e326462d7310a2a34a2ad623376285a9ab2d0994fa2e62d5ba6cdc6ac8ea33d)))
(br 81
(br 145
(k 6 10 0x2a250a44c91922f8b519229f294fb1429f294fae4a62f4a7b1442ab4d617a4f1295ca7d070b0ad15a62dc5555e9311537b041ab4a1b8c2d934b)
(k 8 12 0xa1a8aa3cb4b925a5967ebab745a9ba678dd2b5920956ec4488acac9d79bc64a52379362f6aa5c97113e7714788dd5ba2b44b622ddd7a0c256c52e4ad968dd2af2d4f931253931d5921722f6df2d90a5c275922f4c99082b6e2c92deb284ca7e8ebd96d2c548c9628be2e44a50548b14de4fd2e1227714f3bd0c969756e9ac3b945252dd35b5e6f1294b686978585f18a5c9428f0ec2565a5c9710d695111a8dd5ba6f1425a5baaa8bd51caa91f7196a5cba895468a95c8b525ca6a344ba64b8ca494a42752858b37958948ea4c9dc6e86bd36aa82905a88888c794dbe5a972aa4e97196896a5e8e20a9528a4152add2e67e6f0be47854ca521a893a6dc2aa5b433b9559f8a92429fa5c8f0aacff3677a98a124212b6d17c8fc1d1cba93b5395cdd36c3))
(k 8 13 0xc72a29f0ad5e8bd4f8ad25212aa79d57a9f91857a5abd12ab5aac8454d5e6392116b11123ab923c28dd5aaf53f4b28ea485cd1d496bcde192ad151525aab941883524d54b89f2b6aa1922e5aa17256b5456b26432d1212455b554a8c90ad2bcc164c8418ac9b78ad15a54b258e4fcb6969b15188a9a2734342d7a2a2b514d91aa5ae514b6a8b2d1373112b9ba47516289b27ea7a62a4cb5235c89495f5105ed6e53432724fa6c091286c75b2e3431815c6b64dd3e5226c58d5291a8b160a25aa912a1c6a25487526494cb536b50a7abb37c08954de6212ac90b5a899295cdc5aea2a7cb6dac50a1958954d9719187b2ba5aea32b0b2d1d5195ae25c6529b96ae6422d72d48c5356b5112a4b52e13f6b918a8e05632436b26c2a52e5a92150cae6ec52564d850a7d511ee464e45c6a250cac9b9bae67ac3)))
(br 104
(br 165
(br 93
(k 8 14 0x16a4385ab24f62a5ab7b13a5cb1c6488762a169f0d5a698db2973444576221ad7b6b18a5dda63555b2ad5ea8d34bc8ab5c8af34d9365bd93111b6d31450acb5163862abc10f05b6b0456cb9a696da0acb514fc845955660a62354a13022d4d598af4b7d96f624d8e28498af4ad951a7d9460a8298d5d3f2305cad69a15b4faa68a0c9ab9614dc5a93b6d5ea349aa7e725841d53a69db6822e44dd7365a8c5c2766a2833557947595355e86add49d26a4eaf56a5d49d12162abc2751ab2af5922f4c926a64d045e9653ea34a88a79aa7d432b)
(k 8 12 0x5ea7ca713ea116d554870794f94ebd5ac846095e638b897b7f4fc8caaa7227254d0e938584686b4ece42be162737d286a73115e4e49cd4d27215e931504adc845eae30b27456d37908298f27b1ad3a9764b4c283575de2e272a8a83174e827e9e27d0eb52ca5545aaab4d596f620d51554a7d953e284b2a4d8f2185898aa29d177bd93e3054e16b0b27e62bd14e4ea848b846a175563a4e46183350875a982bd26aa11529a95e4e57a1529ca34b2a6b4150a7656ab))
(br 144
(br 105
(k 8 13 0xad348aad345a95b29adabc468a9234f69715e05da536550d3c9cd4cb5acaa9d571a2bc9316654d26a1bb84889764a721f6aaa10d2afb0af45557a2734d1613ad3d55272aaa344692e479291a526ad3188d0d7b2a9ba32aa2b7655554156e34b586bd36e6aad867e5551559aaca7a163d88924d562cc15e5d44aac318c135ea693bb8a122a21cab4498aaf2a63d92985956932c893324a69937311aa9d56c2a5)
(k 8 14 0x2aab505097a9f6095f2327e0f27f648ada08c1918addcc51cadd36e7050bfdcd22326db411422858257c8c24457db6b61429f60cdd8a13742e7e285829112342ae45957526f3f24ac14fdb51a414a3cdc82a6e67222508b6d053749cfc9891a50b0450862b244fa86b6af5489f1294f933571524fa4c10ac182abc4dcfa9899ea1a8aec4296a529054fcea4164a2bd7b26e57b3ca5548a7123251fc4953ec1628bb2842666208d48d04894fa4cb4ada48d72252a152d945a955b5d5ea2b3111a39475e89f55d4f918c92645857b754fc6797a5aabeaa31c4ad5e9f98ea50cf50ab6821832318f412825dd6120a4e6eeb09f57a555276d469372173f27e9326ea0942245268d0939f8935055ea55482cd57a3859ca6aa8d18e24566a5063983292654aa1061256cf52abea2ab))
(k 8 13 0x1254dd5524426e8555454a0c913ddac6485eb16d607b52a4eb6d329a5b4b52a66a58d6d1535ba28d313e8d11aa92aeb51527d13527d822a48dae95bb4a465227e5d53f34d6a35454a7d835753545988b4a9aa91522a68a56ed31716d2a53f29a08a918e9308d91a144891e449524a4515537f129b2aae8d9b96311ab8d5c499435b91a7c50923302abcdd52cfa8aec5d88d4f94350452ca55a5a53126b292634508d2bed2296535148894cd40fa48da65298af444abc27ed3a089fa2f4746a4d6a11abb1764fa24af088d151aa10bb46a4d52ab)))
(br 110
(k 8 14 0x50a744993a9113ac9094a84a1942891269dad89d252934db044e55260b4c2869f6099e525294e49cd4450cd49ca86142c19a9b488a864466a9f4e822672c12a5a627cc991aac0754dcb5498882758264b0cd39c8c9304d348e0a9512b9b92d8589d13b3542c8d55a0a0c32f6562f5069c9f54224c89142c731455a7431455a753230cbd9ccad224ac8d1569f4155215191a7d2b12b61a6c2862a3f841cb4af44aac2449d6195630d73ae951594c396c44959573913a5e896c2d3e559112f673755c8ab27450ee24c8abb0cb496aa413ac396c449192ab8896b0d3624b2d2a557490af1429d61ce43156d968968b930d3654c94a1a4a737513a91c1592a30c72ff2b415562feb0a7cd31324a93b2b888c727d6150549136b0a82a496d52646a3063c2e5a12d85a869250c5fd8f0ba0aad9217b372745a9824eb4e734b)
(br 106
(br 165
(k 8 15 0x5ad4caa8a96bb1c326de444a9242c9a9888a5a50b2490d5c11a9590a236f63a6c15b0b192c59085acf54920a6492b4156b31ba831ab99d592c542c12362b26b6485054aaa55e11e4d94ec91713196d5062eb9063c855218f0b0a998b15922436515d88a931711a2e7114c6da5ce6a9f121b2cad737d12b256c56484d93e8d2e295d05315c9715bc64b1e1675968959536d12b0b2922e742506da8d141b6898a7c98ded4f056094909f4ad5262c442a4894c4b4a9e0ac116d9584f5b5494fa464ad172049f22e1e53f2d5aae6a2bb2a62bd92111635537d1d49890a246a6c855f7b27aa0951a4c5d7604dae6a72145c56d5e54d422bd17968969428f12a9b54b2498a2218291cc4a8a225ec86f62a4c15442a6db418baed8a2ecc92a4aaa9a5e9437b0a9284c99eaab530a117b3d90d254129a17aa4c8ef618b21a9cc55ad3)
(br 158
(k 8 15 0x166790c5619669910b56d245d95a1aec32cc3c8c335c6ba965a526a257aee4615ebb15a59d4e6e2cc4aab5a629d812aea514b51256adabc5995ad3a0aa49b9420a7b5cb425d8a29d765995b2cda741176539673754c4454e6e96a462bca0ab4cbdc5a64b523858d32d72d55d49a88b5d448596ba8a0c2a2a95db4c53a5c5d85daa4b5c492e2ec549225d12254a5587370adb4cae93eb55d89533d8630ca896369d756741888a8aaf6b595712165c5a7691766b8bb35d2b231a62ed5f4198ae429d4954ad2aa85492b0b0a12552215e751ed52c5618a12b685aa5a6444af0a59695ea70914aae576c9)
(br 130
(k 8 12 0x25662a913654a4412d4d9ed524f8579ec5ed6c9b48b0c51e5a2baa6a46422a521a8848a22a92dac1a0847aa464a7c9931c5444967f57698c99ba6e62bb186498a6cc457a457624caf4d854a6d4248490a6d92ad0954d94951d4154842a6c8d298632a224423a38c1546b69f15264a933f1a331a7eaf9b951526462236d08954d4506a70b59ec9b50883136ad1314daec41898a6d77115489924c2151a10a8d3989528f252225b51b374daed82b3)
(br 74
(k 8 13 0x53f52b693f53d9251d6d53d720c1c4ae56d52450d466f111371a650b055234d231a63152f2d18a95a857226ea930593312161845cc2d5154852aa45058a42c9b906bb16b95a6ea2b90a895ebb5c8b92b55323468536829696685ae44b58a53aa52e07b42d72c30f6958834ad52b35088d14aa7216b914162c44594758598ac3055e6f115d949556169b6494d50454942c926ea09924fca0aa49b0cf419365050eaf5dae45048f6094d50552aaacc5d94d548c3326ca29aa0aa4c93aab5a721)
(br 105
(k 7 11 0x42ca126c7f24421e5a5454927f411832d5483a90e8f2455e5eca6cfd36bb043a9440a6d7210ec156d52234a51428129aa964815e5e9e6d2a08af285935348b144d84d9d44da055e2e28f25d7a64949205420ea692a69fd6d52ad11e0eaa6ae4a94d8a156aaab3)
(k 8 13 0xb93a932af284c70ea4caa45ca922e4de2d549585064bcb4579435515a2b646aaa4c9698e5694e5c84dd361b4a927906b909f5cc8d1a096a7ea2b926e35e5a5067e4b442936b929ea2a95a89b2a426f7156d5e5c65ac52b688971968a7dc499858814dae592bb149266a24b53627ea8d6c96a6d5225c2eccf9ba6c1774996c2c91896ad48d5d947136a967d4572524b912650a6ca68eaa9568c92826b8a0aa32db8ae45c8bd264a9a84a9b26e3370a7d4776a9d6d8ac305699ea19b8a087591ae45349f5c92d1ad329762816b314cb044194e49a8429cc5959365d97133cc193267d1e5a35c4d97737a0a46b9a884c99f4704b56a50b3c3498299a38ada9cdc0f2d730577231ae35f025298a534a5a8d0552b3))))))
(br 98
(br 93
(k 8 10 0x13f5b0a8a26b69bca4988f656c954f8b4a451a992a22f49f90898c853256d2327e2a2912d53f3794a8424cca446b64a8952235ba092107ba88af90a544493f3d89333d6d860ce7f0932f4a1948a590d6d3ea9222136a9264c24a51a4dc4d0899babc24d124ca345493248d3726cadcd652a14fb045b5472ca27edb4b9689114a18e967b15ba6b0c9f8a5db4a59695e9f9084da7c4fd1d4d2f65f53f4b9889bd1e52c9)
(k 8 13 0x1936d90d2c4955b5494d4f56a16d2556b7d0a6aa53725988a79ee522545aab64a9d4ad8a925a954dc96422b74b2422a64a9b56894a22752b62a537251922da9490af522d3122246d62b456a9428f37496524484466f294892d4ca7d36b314225c953784bc94b8d44545251acde9aabc648d6a1488489eed62a42a6d2912d2c926a2cb639f891274444d6a94fca49494211e91568a6a859321ad82266ea7ca427e52a104feb6a190ab42b6a9b49655364256d4296b2536c3))
(k 6 10 0x25b430a9185652427534965125a49dcafa9a6c3888f4a5a6891a628c98982d3358a15592512a6914996942c34da7454e9628495244ad92a7b0a4ca6da9f12d4fa6d76a7)))))))
(br 130
(br 89
(br 104
(br 85
(br 53
(k 7 10 0x4fac463a6a9107b4887f4fcec4fc4488a8429c7f508371229749849a5c6692526b2148a9e8e0ba91222369fc92a9249622978083c8fea71254d67688c053e8d09727d9a92891cd67650926ad111234fe4947d24a914b898d0c58cd53ebd)
(k 8 14 0x4d4d31778d9a74d1014692650d442f66b552ca46962236ee4fcdcb28935889aa4b6d5ec50925b2ddd1a1435120258cd53e33450d4535538bd263111277f4bd1c989629a8bd565314def6bbd0c16335546fe30458d4535a3cec544e2699350a8d266a9f292589269093126b4991a5efe4ecb124c38a02972769f09f2a335aa951a4c6d23151b289ad55425e95128693214688d8a4d1ea2930ad20cfea1679312930126a9f88e7ca8a9224ccf568a722602494bd286ee24b51286ad556ca2225ea6e5469321252a49491a759cd8bd526ef2517b9a8bd26aa1909511265e9433592d5426a9390ab4a483c9833b928acc9623014687f2225091a286424d62a73588ad234526869aaf44064aa89152c458c8e6b3b12146a853f83))
(br 157
(k 8 14 0x4fa027726b111768d2da929255b51a40552445599ae748886b4951a4551146d51a79fc2a67e4fd15aad14809015283ca353e2ab1722249511b48c145c88c951a54cfc98d3f1a4945ac5c8bd44a942880a94a28d6524a6183255d95950a7e6a27ea7e34c6dec14942a36fea7db44294aa91765555345cb9aab3f53d3e4055552cd7365b125c690aaa885808a9568cd11b470a4a8aa9668669534546c048aa8aad588c522a50cd4915e8931825ac049fa9e15992966f609630772591338db6894b3562c52aa45d132c68a52653510365ecd656451e53550b1bfa8f4929943354fa5ca2a622ee924c466a6a15b4554d26fe525513069f23)
(br 93
(k 8 12 0x18e932a453af4b11329496a29373293239aa7ca89492bd5253416b25a696c62c8d3e2b469a1493588a4df49fa93255eda4aea9a3989f2f55e315352a4fb110a13e83dc941e4da3e96d2307d3c8935792560549a8cdd524954920d239ab3c4a6da595262db378892913790a461833744eca930991a50a25285aed26a227c1e4c14f8a967951594bd446da10a9ab0467aa6b2692caa48b2a4c9ad253e27d7a9192935085a6d45428d)
(br 61
(k 8 12 0x2a4a2a346791a5664a2796c5c545a795590c8ca290a33c999a8a934e4a2aa419224fcd469a1702af11a54a84a882354e85355064d446b3d2228f354fd244699e6992516590de5299b84cabca1aa88d0d2a2a644451aa5808892bca1115b98a911aa19bb3d221f47f16ac5222508cd202acdccb65de47354fdec54848d4e85a89424dd5520c3aaa223542916788508d4298f49284808891648541c454a554265a628b1146c05636b)
(k 8 14 0x12e52ab45694a9299b490fe54a84578ee3f17a2b4fe628c52c66a9f33c5693e9a96353d8e27cd542842b54454d662a7d5e2444fa5c46a0ca3c844f8d542a6b495e98c27ea227eaa0c594d3ca7d157a2a28d2a5425fc67963632ff4fa4c8c2b381aa8bd26a4d6a29f1354fac69255492abc556dac0af4405a6336a229ccf9a89720d8e19ead26a9f58d277753054abdaa5e8a5544bfcd6a6294ee0dab52a45ea44489ad1a4045e91a9129ea98912951a9f1aa46a0233c8d4885ea4462a6b7f14a8d4fdcc4d4a9a9848d54a9c051a832d84695b491f44d69226b255ea4442a6aaf4b860d5457ca55109154e6a5451a234912b5534991a4c234bd1aa3f98ccf31cb1a48cf1cc44a0ca4d1cbf97a234b1a4e7eaa444892848110a50a6488949a89428d15a2459a50af43894eaa91331457284992355a2648d80ac4d76b)))))
(br 106
(br 144
(k 7 12 0x5fc9fd544c91a55525aee6c50932a4cdc58a5c0754955e96b04b13c8934b4754cb14336924049b255824951129f2d0ea972556229301292aaac4754cb4c929065d9698087d20225ac12864b593c896a84b1a495929b31524306632d4cd44aca9e988ac9e53f928a741898a5492abc92a9a5aa6d7612549b155aa9)
(br 136
(k 8 14 0xde6909a792a6b1224a125431cafa98af9f9d49f0cd2355128aa8c5ca891b5d80866aa349a384eb35511a63cac4a12a2891422260283054adb5398883a4d1cf76b034e8a50aa3492935db583a942a8dae7e13a92da4b5af7592f74916a9f982b6925a882e91e38a826f1eda689a98c5494acaba314c1b6c068e1e44958289284524da3f9bc2dac14493faca93374fa6c9fae60a0d8ea77f4fd2e5b4a4dcc575513156d80a5e8e092db58250a6ca898b730f244a5d3f3b1a6496bab685468a9d2551257492a633f6089b34d62254af126698b59ba6d52bb)
(k 8 14 0x1251136553c5d8970de932f4db1517614292a6d3b27cbba48d34ca745da145daa4aa896a6d3e0d3b4cfd765545798a544a14d9515b6769f2624c67ebba0b040da9b5882f77da2b4d434e88f25cb4a25432368d668bea24c72ed1b236cda88b122a9d51489a36cd1324496b5da37514285a93e990f25ec9fac9596089d1d48bd45333f09da2aa25145153acd54503495793f525532929b1639faed2622f6b2a6a48c329353106b9dae2e54e4b5108dd4d51c09432a6a1d1551a4a6d425fd47314b4aba2bcc1b6a6ca08cda4a2e2d33f45ea24fd8b730b5428a49698ba16a22c58a1a4891823062a9292c634da5e7701)))
(br 102
(br 157
(k 8 15 0xc513f0d78f408a4d147fa8834a458b01173808fe9aa8494837cfef62033fb68a12e701a89292b4a19ab04495223153e1459fd55498083b11a1a5522866a6b080c44851d8fc11e02628c59a92c628c59aa7d2e153492a254a6a28ea77b152a99255166a975cc52652314a4aa6033f2aa2a69220349b9d1cde4d53991ac42aaa19aaf46285b495422c492aa65216354cfcb6d4ca2973a886f16d534980a9445c58d2602304a7aaab1162ad2866a2234913927c50e269301a8939284ae98931e52a34b1a4c0552ab)
(br 85
(k 8 15 0x13f1a612ed3546fe143cd9ad6b45521b486d14d1a11a58b4c94aa4b5d4622554a50a51c6aa8d2a269a4490929aaac50b491514fe6e1627311a58a7e932d20229aa9526fe9b8a92c5012ca25d1a589c68e13ac12724e53aa917a2a43f9f5224fac45454d96c070630454a74444a91f5224fac4575519f8792a65b0135c94a189724494d0d3558880d250a24aa1a6ac1129b2a9eb196ab49086f29e029c8809019f88590a9c9f46901101556d717253213f92d46d2908d80cfc3f87f46a7317a18a8ab32518294d566a485292724ec94a8c0552a1)
(br 181
(k 8 13 0x304b1b98c1b2d54142912b55254c2d8de42a34c32c6022c4a395a6990d242448d2845b5134522e8dd1e922149109169ab53f9485a51a0d23fb4d2349888b4d2551143559082b5524560254441922a988d253f2ab21618a15e9ac27491044d2490a273780aa5864a51127e2a52988a5a1e4592144e912a910667d89b9d4693015282247910a8d1451fd3ad3a4c043490a34cc588a45622a70133c2948307f90dcd23a4921aad45427b)
(k 8 15 0x9cd44c518a9f2425449f2a2c3a4a246984ec944eb16229114a2758a2964a1379fc055e1214488d61c0469a4692a9242808d34844051a69ca4ee253475a53f54cc503fa34794893f25888d34844fc9446c050ab1202488ac9e4fe1fd1a25290aa70133d522449f9aa8434c8da487b9f8af27ea108919ea14895b49548a14b4549454698f4914250c44aa4b1ada94a8e8da4894e24a3a528d9f84695349a9a94544ee4898a2a6692a2206db4546a7ca4885286aa1525c5a749a9ac6022841d491469a6b125a5e8f44f94a33d5224b514d542122d3292a9589a44d5425456251cad0c356abca1548a12b69e56529aadc642404b2a5a8925a9d12548af44865ab113f568a19a88912f2d62862c950146a7d831b))))
(br 98
(br 96
(k 7 12 0x80a35232469aa4444aee0e3299aabc48ce64d55f2d25a0b4496e691cd51abb11a9692dbe896a364a50cde4452d12d88aeb7d0b6c451a96d4444a53259ba6c4041a66b6d3685669f3596892a7e8ba6c388d24ccd51a15980cd6e64fd174949fdccde4d4891cc914ba473b2229f891a4e3620246c44262ada7aa32d4d89f15a910ee25a6c2b6a6495559f9174d68e6f48e76b1)
(k 8 14 0x4d65a9f0d24aad41d45669b519ba9e1647124289928b59896b1a759265159ea441dc934e9150df69348aea6a9d4865226b3b4a54a4853524c9ac443f92e4dc2dda4d22775d94a7ca54892d2944e922ae976690554c56a954cc045796b135bba829b8889b5689ec452225a9dca49ba5b1115e12b214457615e96d45252a73b1e602489ec90a525cc94b4d37a886f9dd054a126771534a9366f25c90a364dab488a4586a9165a3aaa246a224b534fc122d388dacf617a25d27218d89f51c93242b48994949fa889f4fc90cd69f2d4d93d11a4fd473787f2552f15088d3e6b2d135a3aa676b1))
(k 8 11 0x48450a5b1b12a4e9374951a2354296a6ca29431769dd167e27e9aceeaa494952349a9523f9365b45eed2b6cfcdf3ba9ac45ce7e2bc9faa65cd2d92a36da25a972b373a88b69b4a1a4b2d22296a346f25b374d8565559adcc173aca36a3375d8accd4236a6a3db48b88d2b3259adccb689ac967e54535b99bc9faa25756d9aa5e769f13e2451a26a8d9fa6e26b2da189ba4ab6a7c45d359dab450e2e9fa6a9d2229da36b24448518627d0b2d09a4fe4a9d25a4b66e4d64a8da886d2c49da74495352d65ce6b179da36aaab)))))
(br 93
(br 83
(br 159
(k 8 14 0x17b69324aaa4a5a9642228dadaf69b18aa4a6256e4a1ecbd51aa42f45297ac5adaab3509f6491a28d115484ca7cbd0c651aa427c7b29946354c531a34b21aa68a350a17a9913ea90c6c12765eb466a13e5eb2428d2ab4b46590f2b4b1d3520217a6968a922275168c8531db28d29a31cf64c4b56a95d5257a3153111a91135629f53ea919dcc2aad1b6a6a4d86a97ab517a8954a0c429aa60cd568ada3244fa5a346225e959d19658a53444c44bd96a0cd3e324d53d96b319645e9aa855484adaca929a366ca316b69f4dcdc244908cc48a0d1aab)
(br 79
(k 8 15 0x7924b5146cbd111649b26294bbf8a8b649d953694446c844db6228d68894b4454c457b5d2ca888d596888942968ccc748cb6a5b372226c98296d2d8a354aab64364993e9224a54ac5087688556965566f516cdb51a1b21b351a5cdc3d8f29694b439223326e2f54b98c8d525952d0b6632ca3c982314aca8f3196d2d372114a688856a8a512ac73446ca7a96b546ca8e354d9a8db51a4c4a5242d515190b653628f514b444eea96885b996c88a434b1b2344d24f522494a14c6ff231b234936508a2b64d1356a33754d245569644454d349da92122a1baa368d11e5097543af5a20dac14b424552244add6499122a92ddcc9697a2a52d888a990d2c284bd9093b94c8d8b35)
(k 8 12 0x3152524aaf193491255e8a934693890bd5495c558873657b65131199474ded68aa4a1532152646d51370b3231b2d1d2d8a4dc834d8aa9aa8d1b2d18d59ba6c8da5a3c8d9264a546b152a25a88a5491b54223316ad255209164932c52d2418951b592a922255a35a249490929486ba48696c524a0a3988bf4b908592774ba4aa57a254bd2aac117ad19a98ca4b16142236a3258d8526a2830d114ac92f69233b58c91568344eb62f4c914a5e8cc2033daea6a5b531a4c449894234483adc8c62949a8a5b21a585491ad52f4c911aab16a5451a9a8bedb4509a351b587bada0c4e49c96a9b90d2efe494324d52476dba93a644b548c91db65aa913d91a96c52464469668cd6dec7)))
(br 86
(k 8 14 0x5666247a5445d3f6989326c25b79989313aaa64248490a541cd024aa6c9092a8d80b545e48f90a8a514a2d253f2fa4a24c49aae590bd90a2ea4d2cac947526ee5269765293415587f2549fa4d622934507347c849fb0492b4d1a10eaf106918c6262b59fa4c498792350e47b3d522af29565490bac5d3f5251a8f14b5ea76a4de49494167952122486b31b4fcc146a84ac9225652942983559ab4426f418a8c78092d091aa4ca46a4e424d49fca449947216189b242c75284fd53292ca4693130d5230c8d50c857ac5)
(br 98
(br 165
(br 99
(k 6 11 0x18c3da94bd27a25a652d48db687b48523ad88d732764989ecd6222d488d452d90dfc24e262d6424c6462d489a4679ba89ac453a2036d4c53d96d5c50aea2353d968364ca46a94f62954619d276f)
(k 8 14 0x8d3644ca6c9d27aa92229e85b55ba8c453d34b243d91a0a9b6a2682a527a9aab256ca190af440559b7a6e3054d4d6b69e8c12cb374f4c7a32da3469a11aa12bad92f46082955f5d2cb6da8cdc21db216b51235425ed6e424866244446c84bd9adec60952b497a445216484ea43112f460892a8b651a234bd4f5425b4b6cb436557add0425aa9b896d2a371649716ccf45795b16b6d23682d125abd07a6c86cd446c9d4c65195d544b6b06aa2dac1adc845a9824e96d968c1446d24b4a1ac9775b55b2b73d54cd48a4f456d6d9b93d5a93d50c44bd262d109d4b4a9808a188cd6fa19c33a3c5b622809014466a224d956d31088aa488a24cf3790a6d269f))
(br 155
(br 77
(k 8 12 0x13d5b58b0969ad879b29a366cb7b08a9ad8649d6c988ea30d425a97b8995b534889472992aa4ad975a68ea2f2b2adb7b0cf5ba88750eb315465a1834756d26324649d423531bdd455e4548d4f52d2a24ea7a13f3196aa496a054317179acaca4a8c127e5453f2a2c14fb643c98293192afb682cb7b4aab751304a888d60a4ca8a4aafae8af2a317262354c3abcfc1128d928ea5c495618c1255265655d2aec30ce93cda7e5b21)
(k 8 11 0x11ad1304909a3790bd1a33f27e90a251b5924a484e6c912d4faa430d6ba6aa2ad90113ed90eaa8b246ca5aa1359650c1b6d04366da3065b519088f68828e7d1cca0abd3f210651328d284af4fc5c5e9465f0bddc509463d8c62844f542930a55497aa39f8a11522565a4fd175099c16d12468968ccf60ea8d4452d31a7c45d234f9fc8e036905426717aa30918b9fc4448d1a45b8b9015067e2347311a9190a7cd659))
(br 145
(k 6 9 0x1311a2608d12fdb49a9352ab5d2af5168c94234d9a882ca6a63dcc9a9ae421fcb5a7b770a928e42c798a545652518ed9a897b17a24ca12f66a9f31e5226450b044988d1e5434d08d4988d50d46435b)
(br 105
(k 7 10 0xc1484bd344484be1833f47aa430ca590a2e242a53f91f7714a2665a294be3f844cb4bd17a5462e9d0bea543844929d1cfd26590afbd95b9f8c925a499fc808ea878b8c124a57927214a857dec2b37d25b5198a7b172625a64a9e84ecc53d889254f65a24d5f3f54a6c489364988f4852a2542f88897d414393d49861c45414daa54a2a57b35)
(br 185
(k 8 14 0x8960da439b24bd226a915211ac12d4a6aa6d24449297b69b8b4450947535925355b54c845789fb697a12da6ab78f0336492d306625b446a84bdada7e4377141b4925469112843ea7ee25e86303552a8da3dec204731f4ce10e488ccd65355724b4723a7e4216a96aa4bd11111a518e73b4f9acb494c648a11ad52331a2548a9438a0b45014b4a14453e4713eada8e2d31122290c969ba39f96427446a94f62847b11a634f8236a214b6ba6c84a0aaa4064b5d14daaad224b4d54cfc66c715224c9f8a1bd95e95619115e850d64264a98089188891619ac444d248a3d3e31cc32f56909f30e9a1f4a530c3ec96a22f49fadaa45095b6197ab7d6466264a9182ac86525aa15487f1ac7b1a24065a88a1c7d244634ca7c5491112d90a23574fb0c8f35)
(k 7 12 0x68da4c92da506b6a92f651cc14b53e2835b183558b921504aac944fd1a11b595072f5b09faba8e306836dc6964306b656eda0a5928bdaea7e8f7715e15f5dbd8988c106649cb64b474f8952428a965ada4a45525ae860cc65a9f0955ae5a92ab6a99f85b6af311822355e50d54306835b8ba6c08d60a7d3f9293f2bc4888d52b06aa183170349328d60a7c346d2be8b4ceeba21c8f10e9f5ecfeb735))))))
(br 104
(br 70
(k 8 13 0xd92445886cc86a3011531311721d5621d5252d2318d3e891213ab162f4a5962d9aaa541cd3f55830c84a92453e4eca8d2d2315239aae9a305215ea84558735894d0ba39cd5421b2953043ea24485b2495132d842d5490a9aa19b8a155850aca6ca9321a5d441f448982a134cd53e53087898d6aa86cd552a21c4a899a2a529f16c9b8a5aa6926903318d529ac44fa1254de7f5122692cd44dd25a8891214a99ad3542470ea132751b351bc8bdaa867d445ecd542832920f2a8c8eae5154d165a08a3d24959d883254eb6d28a264d5216da4de9b5112a80a92aacd62e2ca4485b4386921cb25cca15566aab26abd0bda28ab4dedab19f9250ab809214a92192892c04d92373f0ea92c85822432544db41a526508d9bb925404b248d0142825926d95251748e9751094db559928c12a34b222ab8084cc84b54acd53e8f)
(k 8 13 0x214b533cbcda55d1295550a4c69a16285b6858a1498ad6d22c44c69a94a859e7d2ba8a94511e694957a1856a23c9291e690fa5051eb52ee48e9630a5556214bd1315e8c2951514c9f562d30953588533c4fc451e2aca14c48f13167e2541050a7e2267a141ec9f50898a1c9147ad69a2245ade43052a44a233116a10ed544a3c2d4d530ad28882fa848f67d3444af24fd1f5d3689f284a2a633b263112a21626144642a291128acfaea544a4f66788098c31c4491a3d3e4a49096991a533107934e236d58a14faa911eaa89f142aaa5450af2b5a688899f5b19f6d28b4927779179ad867a1692a10a8a7cb142d54fa0fea12f21fd42692428a92952569a2ac451692526222e6a59566b3f89531a7d7b35))
(k 6 10 0x27e5a850c24b50a2434b6392d40a6c9087d13d4b53e85276a2a912a4b53e09f28e96acc853622e90a34c913dada3690a7d52d926a099adaaeaccd52d46896a3446cd52a4fc9d2a245d51a2a3552c1)))))
(br 97
(br 98
(br 77
(k 8 14 0x48d642b56a9929aa8921244b5ab891508b596b2492a261bd372627d3489ec4529ad9318b8aea5b370d9aea9b5b908add344ed053106cd754d4b6e21b35d536b7212a65c69ebd911adcd602494a7c046c9f480a4a6cd74889933d4892526f2113f90a4c90a84948fa4fcde45e6f2d56aa4928ea468b59f8b596911113649119a9a4de1b22459225ac98b850ab55d4b642b50b6ab7518895b222aed46424a4d907d2ca53112b4888eec99f8b8c84acabb172ba90a2f9b96aa66e9f1b244454aba4994d6ca5b2124a3cab634c6f49a225765b358085ae5b112625462296c5cae8d3a681e47d4bd35b2536221634f2d45a92f1129e4ba8e5b2164921454acc9428cb522ac99f93b113652225a19298cfc90cb46c96e6e37ad53e95)
(k 8 13 0x404489a43652371055488892455e364444763648e4d627714baa498a4224255276224fc37c85b2365134ba5426e971624b88f35a56421228f5edac4894148552588a9808a911ebd27cd2565412b2aac0464858d5477214ac6c35891b9a464d44d5231746c6b4a8494d6915e85296c364ce7b0cc1b2a52d8d93d8d92d4b190a6a9507764951808d945cb19dcf68daa4bd4b935080b4e9e0a9699acef2106b06b5eac6a948854c855b3f1012b552485115e880b4d2327d4c5493a2751e0cf37d9901a1c5d262453715488b0294935bed449bcfc4fe2a94d0cc698d8b8a948e6a485350ea91236ea47129485252757a1515059b8b9019ac4c888a1908de335219acfc90a6b29549ac4a464aab2191c6d3f5b))
(br 86
(k 8 14 0xc70cd32552a10a964a14bd26a19a60c05524544d5830146a7c4066a2f6429f890b051a8f2024a44a93f3524301609aa9310a5e98e9f844aa6422f53f10154c855e4048d2f51f6b20250ca1aa4245ba77498c92f51e2548089677044952cd3ba7c9323c2586e9dd262f51ed33785ea3c2f6b73513960a34a99184aa926395301152449ab210a925686c941c6c4a57a29246ce29f252bda1850c850117a4790ac19a89ab044fc051aab26a456ae31c3c9224ec5c4a98f1ba4a5211769a6f5726b2d22e26e934f92add6092125490942968969e4a9a4c04b112a2148bcb5529d6485089d96b249694249c85aa9b)
(br 80
(br 128
(k 8 14 0xab6383da3655a553a2ae7a156c766c5c54d2a6aa5a156c766c84aaac6ac937ad95743137ad9562929f18295166a22b655a7ca69aa60a56428d1820b64995746b04b54f8a6846a5b372aea29f9088dab6971baab0d91d4ee25264d25577b63a6c4a8912c6b6274c71229f558911464f556c727d36234478710d28d4f9ac2aa47a353eab13e24cda2226124d17469579693a9b60cd48d96ba984fd6d1b11a4e96441a36c78b96b9091b2d6276b71113e63ca44f85f5589f25cab2c8ab63c5ca695bb593994c84ad892d6cb5aa31b41d4d9a2529091ba9a0c8b853d075ba9a7413b31a8a5a90a55922549d12da8917a2a3582a9)
(k 7 10 0xd93255554c8d9568d11a55a7c9c91a4fcab4f9295ed0c55894aae9217c948c9a4aaef64e5438b892911525438a849912c1112c994cfc3a927174fa6c18e9b2ac5ed6e724e49b4f846e72bd27e520ab4fca448cd628b39246364da4c26e724aa758335))
(k 8 13 0x26460c6c8d86b46a6a1b45f1d536b119a9a936a52a2156a3202a53e86ca945248d2462242aad36c714958956608c15b51a1b2a4a944bac55b29264aae863243aac4a54d888a94ab1828d0d95291155a6d8e2744ec4424447a754355672b115ec19aa545551a9a8a4c5d29a188d0a4c04c18bd0c2bcc10631a4fb114ecd556224c114942a95369f143123352942464ab1ad8a524a4d49147ac636444287179cac556bd))))
(br 105
(br 104
(br 85
(k 8 13 0x495494444c92b1515e1fcd23da241852a17a7149511448672bd114cac46494157a224445e8bd47933698a864c44bd448a5ab456a97655043591e8d2964951abd4998c32489a496517b555262a404c906b4cab430abc64a63112f5622ab4b11a17d51589ad271722a448755885aab7652c52615ab10b5c4a822d5122249958abcbd1211254a55a486ab5bb29624c68293b483e85ad6d495051f0111e98b26221f4304d6ad554aa860a4d112f4d62c48929a5c526028720256a3d1b3f)
(k 8 14 0x24a8ab1498a42c907d3da9288aa442a225146e97a404ca693b8bd2876b9f91110a5ea2246cfcb8a8a21489348692f637172b888c04c95ac3a99211b6f51e971743890a8e64d2c226026497b1b298202cdab9dc9092562a63112aa4aa14f6b11625e83258b113da942b485348c53357a1454c92c54932113011d62e4067e87589355dcd1907535045444cd54d6b18d93f09144a146283ea14dd44a94808852aa1dceacd2aadd4b83eb254a2ab452aa774cac4f613188a425297ac50773d92348444aaaa39931735ac696af1064694918441d4c8d528a7921aaaa70114f8aa42ad589292351b2d4505119f8a4d56a6a510a5a9ba4685f3e9154846b56ac6b6101588f7211571125aabb7f908a4dfd6f91d4ca1921294b1aac5e9693))
(br 86
(k 8 12 0x46c9b11b498c530536b112e1a4b1139589d4d655d2d273494db24558ab55c9318b315889ca8c34aac9b6492d25a9b24d82811361fcc1335620ea9b64896b2496b04162936097c2bd9224daa609d44b5561572d1dd4657b350321242519264e5822b3554a5564e52125290ac42f94ac1be849ac4c1182419211829335d6c4e56231a7eab92af4242d55885894a93126489ac24e729b60835a5ca30679b6428f11e55a94a4a5a90a6d929518a14790a2e628974e9a5926a835541379ac324de831129c9532369ea38bd57a3c5ea5c5e9aa938d8a0a52c524a96b044b66212d35c0475909253149d9f835c049d49692272af19e92d26a6c909d9889390b5536a9)
(k 8 14 0x3bac424d434d956c109ca4d829515e2be7245d5627eb194880d5d82a915255844a44304abbece6220a9306bb3920e52bd048a2455eaa9958880d2c2c6029b649310ea8956426d4a9909b98a5ac9088a5a9b08966a5a9724d621d49152c85022c5015645889b96b24aca0335146588c99695e26527214a8dd335214b4a996a968fb310759fd04a796a6e94f9692d2bca33ecd42a331263014d89726289a6ee24a84dc94536235b25a959084dc9434abca694d4f49bb8ab71114f2d6b54dcb67ec922e24a9b9f89550c2c63654d37255788f52c4c62e9fa6d265347112e4c56d4dc96234703d9aca324a9b588a0a53434c48d8894dc953d578adc9492a624d553add3426d6b3d889010d2add3488cf4dd49a4552444a5cc52524b47098c84d62222c6435b92a457ac5)))
(br 85
(br 145
(k 7 10 0x4b4bca9f49142cd15527d9b2129260b74374b56485899eaf24eaad10b530453a7c8d89360d55a20c749b4539a8a344ecad1214fa844fb75622b4a11594f8c727e72dd60959524bd15b4f91aa133c304909835546a4c4855a19a991c53eb168cd4588b111ac19c863ce45893a9f94893162c927da2a9)
(br 104
(k 8 11 0x11e5a9625352423d82930cdaaaf45089fab4a0ab2a128abdad945162cda48bd0bd2aa844f84cab2a1a0b0448562cdaacd4524af6482c59b49bc84fa82c116293066ac66aafaa8cd2c4cf1fcaa96227d828d50d445c4d66499e1924f9ac8f588c92c41b4d65b9d8cf2c5255786b28e8f4988924d42a903f91eb52c62e5095913e58d444d6f7ab33ca6959a293fa8a837357853b345088927c6b5499ab1a488d4fc57b1e9f145508b166d257b43)
(k 8 12 0x10a4e9fc9fd0c2253e63a6c4b67aa9286468639846391a8354b349f98e2e68b95990a353ec1096c845a93b3f4f85265a50b1c9ecfc9da5a9b0a15ed0d92215012848d14335046cfd42bd142494c64051a9f66a9c28447db49fd0d3e13e850fe428e6a10a15267e5ed0d922c425ac14fd0d9aad143608526ca596a2c912611b51141aaab73550b058e2a2c94a8a09265093994b1c509495791a5888d9c93915e8394b34276723d93d11f3f58b24469624fe526493b9cb05520a1ab58258953291422c66a234b154ce57add)))
(br 81
(br 145
(k 7 11 0x2a4c931c63850aa592a709f589426cb145085ea858a099aab145b6af315889e9516eaa44fa7a486aac56c84a9514b48f509396e95aa926229c9590b15934b1ba27d8a2aac50ad2a59b4915aaacc56231c9c93e53aa48bb15b222ec512a314a7ae895a4aa5933b)
(k 8 16 0xa12929f9b26492aa715e2a49f9f8912546b8bb144f4a9648a911e96a7a48959506025353d4b5929f629393149cb255a0a154b242b552cda482fe9328552244a7a7e22c53366a11ec518c930c53353e319266b22e4698a9a92d7a054b153e6317a31562931629a8b1468d92c58a4b63d2c2f4c5a78c5ab8b6c042755a4c4a62b4a6aaac5b9c5c5e8c9628c956856ebc7b4f89f17a27d8a648a7afbdcfd573789aaf4a117aa71174fd3e5e89f2a73a27caeaf4809924fc5c4fa23354ab14b617a8d2b20f6c5aae6c336026e98a9f15263aea324d99fd3c2b53f577275718a4a66b7f4bcec276b1648cf3252a25b354fcb133c9d9622b498a56924ecaba62509ec9dac67ec95483494a970d95286964d2d8e9b))
(br 77
(br 141
(k 7 11 0xfec9304292a964982dd1aa169566934364982ad1b290921548a1484d91b29f6384f9fc951014971250aa42533f548af8bd0d9283096b246a992298c63da56424ed2d0f6b127696b55523044958b210956284a91a9160ac4306421a5530c1319753954b255e284c110a96943210ad4294f968c12a542c912d2858a405821a47b64a958e97)
(br 99
(k 7 11 0xa16eaa46a992ad15b4fd926ca9c4b48d62955608c5ae93d5b4404d962d7462cd44c4a1649b349bb824d426eb0496a22c51556ca035d1b264d269e182ad15b6d0d9406bac5abd2cb892a408a1262a4d94d2324d918cadad62ff4b5acc7412354a97)
(br 84
(k 8 14 0x5c67a1747db6c46a25c4bbaaf6d4c65ac50b6a629ed452d6292d58b24ad8abd6e965766ec118355d3e4e4809629f13e4f52d6296371649374c582af0af4892d374b16495acf13d1314aa9c56d42ad64d2414257a7c25a8096a50d2c57a5a6f4fc442bd3e3792f2962850b141fd26dd29409fbba9e024055a13f3b6e85658a49a7d434b25d833504fc45314895b18458da6024dd5a3556a0de9bb14b12b25eee2af276bd93bada9d9215b4fc046e89f80a4c974dd833f)
(k 8 13 0x2767262ac44b59260ab42c592608c113a96982c540abc6296b35582192c5192ad6784e532c19aa544549ba2a912d4488b5285322d4912d248a66222d49194cd42244cac5224055d4b56b17628af15f2d26e8aa442cab614fb2b14a74aad40fa43ad58a1ba9158c5d92101ada9ec513ba2a2246ded3713b36a5a1268d5086d2baaccb4349328d628c524cad98a3f926a16e95b15a4e488a76b124dba1429962dfc6e89962959968c550dde973515b5095d2258a286bcdde965655d4452d9bc5d829f))))
(br 165
(k 7 9 0xad096a718cb9aaeb784b5cc25dbd9f171010a988cd58a315315e862a6f17063bfcd5825ccb9d3d572ba31dfda29f1ba2724fac44054e589f4304d19aaa22df6527b4f62a44d64d4c555c3456231dfc9a9a21429162dbc96c7)
(br 173
(k 8 12 0x1a29f0a51f4d54fad4152a735b1c5fc6b6386e98b110bd488a6d162c5e89aa458217a9168819a458b971291626b629ec198d64196d3e971525897a3f85e982a13172e1ac62b642f4d6836399e15a5272f715554f730c555460ab67e678bd29e346fe2c4d697638a91fd9720c50850cd4c7222bd6e8a19c435a343daa5a227e3b1ec890ce3e9ad8a9714f9a880aa5439f91134450da2915e8a15a89ad3c2a6033f6296d3f9b)
(k 7 13 0x3167eaf06296aa6c054a0d6a12d235b1522c70fe9f09f68892942d15e8a72d4bd63a0c18a52b44a92f480abe7e0a180b144fd4e50b04bf8a1a7b453e5b035aa58e31c9f5095a6f1492bda25e94f638a7b44608a7ca49fa24a6c54fa5c4f95a2a4bd1dc609b2c7158fe0c6a706297aa7318fe3147fcda7cb613edd054aff734fb14bfb1cde0a92f67e4e58e18a689ad3ebfd3c9c95e4fd5d2f3b))))))))))
(br 136
(br 110
(br 105
(k 8 12 0xfb5d24c5ca6c4b89ead4b94db0c24e9624450a5c9313a488592452e533d85a9fcc11226092f392a6a0a7aa4b5d36b10752e4a50d71d56296a853628480d2c3e9429b4b9262cb4952c3a9424d602244b56bac556810a9ac55b4995355c9f9ad2e5595928c51ad6a5cb4b54189f92585850c5d3f55ac450d2e8e494b496944932b54893711a5253558aac9ea6b4b9caf413a4d5327b588b15289c942b1162a54b89cac5263349aaf69fac42359a4d5630116513a8d6693558ce556d1)
(br 85
(br 149
(k 8 12 0x4aabb6f12ab0866a5489aecfc334c1346b34729a305377b0cda38c7305363349d3051b6d2ca2764a27448b244c9929cb352a0893253b3f63d442752a6184cc2d9a5e97352d7d4b73e1734ea5a95186274b14ad46b22cacd10b66895619a29d17ac1b68aea54ac95d9f93fa6c2c52e5aa6db42347f6687f2c592274994e44eb252b51c59f4274c10c74f8b2dbe7e52cb61652c9ecfc668ea4f4b192a7c679624ea5a858a746a56a215ecd4b4b4a529d0b9d452db08d129658e756fade7e6aa128225aa88ea95a392d4493f0b54ad445e8b54acb562d7)
(k 8 13 0x13f27ea152c4b4c9aba973d0d64046f50a8c27ec914ad72858e9504dde466b5eaea48b12a25452d6b92d50b346b92950b1c94942202b147b066a324abb35494f44f4d641a8e7e9f28e4a93f3249f5884eac65227cb192b445cad25a8b59f982224c14d53f96af44a89513a4aa36da2929ec2c9ea2435a2e9d4f89e8a14f67e25559a4c2c3052d4486b4d91b6d2b2b4a524f54f96d458e4f4b12357a1424ea7c56e72276929519e4e850a74d6a3172a0cf4489ae80847aa34922f394a93f4b435d1d395eac66ac3))
(br 97
(br 94
(k 7 10 0x2269f058d25264fdcc2449f89ae6286569712ba6a7e5c67a2852a8315b4ae7a2eaaca7b3f54e2a5ac50cae5ac514d4f435cfd53ada56292b9246162573d4e4c1b6a346092253ca32553d4fa8e33ca3981a9ac4c59595d163151828a92b58dccb6da6b735)
(br 74
(k 8 13 0x3149b29241c2c4dd344d98c41a6e9913d19a5f4c9566eb4dad86b1ed1a5643152e9d3052d17d7d4dc5c9b937579625cc2653f2d3e92d509ae284970b5a69329f12ea38583353e37a8c4ca9b0b1627b4689ba8cbe8b5d465a7d14d4bb5d362a2519365659a4ccdc668cd8ba5c50afa2d4a3ada4ea8ee616a9f2ea4eaa6a3101a895b226b2af9b951335532752f4d12e162972bc7e5458313e9926e4bd34e72d62cac859362345135827546525264bc2d42c713eb99064ac9b19f419c8c1335511426b8c18bdf460d069335)
(k 8 14 0x454892c4b929453466db6b619a58a5e56c50835ce56162b5304cdadcd4b68b59a8c133c9389ab2304608be56d429758a6cad95b4b92653452db51a14241cacb493a608975889166d6e6a2c458a5aa14da043d89ead4a526a9ea4c51cac9e8a551a6dae3593f1acb9ade4b9473509751835e9a6f04b3ba5d270b13d9a840a7440a252e9b50b1c8ba162ca8ba249d5c9515789b0bdcdd37172a253e1613760dc5373f09fb5c4da85121f53a274b54b58b2b142132b52458a45d2629f0b4ad3b35898b9a6f4d4fc1dc529ce6e133714b894a864a2665b2b0c595a34266564ecd49a9292656a1432d52c2d9a5c49b8c53b89b9533bb16e225daf2b518d726a858b535f5e83066b165685a5c2d433285514191716b1328d2f4112e256974ca2f2d0334b224499398cd34b142658aa1959364ad6d14d959323362ec5adcde7a9f)))
(br 81
(k 8 12 0x1237115753ee29f13e4b57a5aa545c85267f6355d3e4b4b54a8a527c7f25a5aa575e6f03e91eb94f86b574b53645d4fa48da52d5ea0c3154a4a48920c6b0365072d5c9f418c95db4a635b153e2e47d2baa6b64b51b25d4fa48da4b88ff2d5e896a94b525abd4aa5d4b256a592e0b262a957211a62cac326164684f2758b3f0c5a5a7e4e4c73169f354f827cfd3526aaf0994fad52a1064bcb54b1b2c5095a56728d2569ccd57b13)
(k 8 13 0x5a6e7351354f98f5122e53d519ab145a982b698a4d4a8abe7e315512529c860dfcd72fec5b4cd53f5b2ba5c58aa88b7abc2d2915098ac72e218efe0bdb6dfc162a15ed6e725fed29f9ad2c2254f3baa64953b2d4bd113a0935256e618a50c4d2e31696a5638a597b3d2c49553852b143c9b294ad4b112a89913a58de252a14bb0489a7ab68d95294b488a5b645aa850625b3d2c54b4baf53f0b14aaca9606cca43f8e675265629e9bc8326b4b4f93f14e58d845396b1518a6b8a72d4a8ac458d665a2d6fb2b4a8b92c4c930448a044052b25d8a2029ccd45ca049750b1c6a8b16786c9332b244c962a54608c1b892a3066a1f4608c136a845355762adb1715b60cd73e314b11329fa4a2764b532bbd2e6ac1358638f2b92445c88b9734b9aa4ac1408c711ec1aea7e269b)))))
(br 104
(br 105
(br 154
(k 7 10 0xa4aeca3a943d9664988aa74bd5dac42c3472ee425b5492c33f51562ab2b656e420d749c2d5b2f2bb5890b27411abdb6c848ba8a5087f59ac557690b54e84cd6d4a55d04294bdb683d9577bad8418a15daf6934b)
(k 8 13 0x574c51533e972bd15db9a82a505c93294d868ea9855dcc55da692cd2d22ccbb2ae6e596b628480b34b597655cdc4e99b69a487f26485ab769a99495d682b1173ad8a52f5495a6c256d0b52c4e4839b939a5a94858d7b2aad9b4d1666482c662bd5d9659f880aac5d9922ae168d19365a68b88b159dec2f562bb16526359bd98b4c67e29aacc0566aba395b2ecb6a62c9262b2aa6a4ac466a9aa4aaed22c4588b75b162bb2b22359a58aae6f251133354b4694ba9856e6ecd52d4a52c235653a8b0accfe2353acd559652bd6b2ecab5a54111aa38ab5b59b4b0b30a155b5d9a13abb92d24a38d7ad8adabc35e92b31666bd66d62cd4706d669525ab5d5628f255dcfca5d4d6345))
(k 8 12 0x62c5423cc5b6a632524aab125599452563056725558a689f29b2b5aacc909215a8234bd4c6274550aed8a2745d95356656b314a2ccb12759aab19b4d0cd2c566162b55d9574554cdc14a4eaaeea2ad6211abb2cd6d6a95b2b74d42c2264ead68a0c94acde9abb16ab36284fd1a4eaec95acc4ea844e895a7ed72cd6aab9ad046284f8a95098ab59a813f4f9aad61617a0cec52756b450ada9e8f284c51737907d9c9729d5acd5762a50b5143044f9429d3024e95eb19592b0af95a9e8f5a88ba92bb139b685cd1d3e5a5632b5ecd5574b))
(br 108
(br 90
(k 8 14 0x4ae621175dcf50b5484bcf6a32d0a8aa67b41131a6a96146a5cb68213e2ed1b3d10b26ea5aed3e30c9ba96bb8b85da7c42ee26092a8f35e572da88296bb0958ba5751b0a632d0bb11e6bcae5a9f8a306aa3e96bba8cf55227a544859d6424ad2d54a3d36b905dcf51e4ad3f256205aa2572d47aeea2a70872569b0f6a34a8b09a444d4b5d90b51cc4519773d5492b095cb6428114d58e5627aa6cae6e2ed2b25a9ea654da0a5466a164aea227f2d3368a28d213369a5044fd7695cde7aa96192b242a5a6c9326ea0a1619b2d25a3366f3d959214db0c26e5a09b5ccb6422572da589fdf48b9275112ba89455465b4b9eaed3ec5)
(br 75
(k 7 11 0x282c52966aa2a9b1318aa7aa305b642c5858c5484a90d5548954854ac7193134d8b92f495b1428f2bb685ea0d314845ecad730b5189fb149fae44858a5c8f76b2a26b95127ea896d66d858b2b12b1724aadb2162a6d872d14a48a0213e5492b3d1464acb4968e6cd9593d0c59e95196cad723142558b2114a4b5466aaa5362f42549328d1a26d862cb710c92953651a567aa2b162737)
(br 100
(k 8 14 0x9ea3452a6ca308f2f52a4d9152f50122a9b1316aaa452c96cde7b515da9cb4a820a72c9864ad36257730eb3730c5493a95a6eea95171a8a8e26e898b8a7dd4b2e0e7ea32a25969e4dc255775153ec25042eee69bd454fb6c84a7a164d8a8acb2b13f175dd2e5a0a751cfd212a251cdcbed2c18396dcc4fefb3751a42c3a694113e548af15257a7e562a5134d92b5195b29aada7f7d17521458ee32d4f953515dcdc4ad464ed7d276becb456d374fafb515dd2e7ac5)
(k 8 13 0x2ed073d2562a447d457680a9c5844794737146a3d2d760a3b096131ee6126b1df4759baec2eec24db0c80c2e7e1d41174a90ea5a8dfc1f4ea2d6a5d450bbfa7cac94a6189ba7d1e420deaf095b098e12b619b89f0f6a5a5aec51d5152d2a3a94ba694b29d329b136535175298e52c9bd8d3e5ea8e56c52764a94e112875485306631a54a5a1c4aa7b152a248487256c24ae7a45edad54f92b26e2d9ab511139fa2f3b5296213a8f11e8595195a7d8651ca3d653d0955d93f2131c31c448ea9562895a6cad36b9))))
(br 106
(br 105
(k 8 12 0x7d4c45965a2ed12c516a628a5a0e5a66a8452d41ae85dcdd6196860aed8a50c84545922148f5d93a1773524a9aa76f62ed3d51421cb1968bb9ecfd1223c874c49fc945098b3518a3aa6e33ca13166b7b13f4399e50a62b50da4693f9692d56e7a895caa44d465525a2ded5225c5dcfc48d4d1226ea5a444d697475caf450875a388919aa8d24a1808a128e751122c275a38448ea9d0afa2a7aa180dacf611aaf14a275528313da8a4a225627f13a544cf54a3d764943cd644ea5ab12ae478af258cf0ff0627a4b642cfb5aec514a1142b112e54e833d8b91328ab12b33d3ac0536b3)
(br 100
(k 8 12 0x2351f5104fa4a8fa893196a5435a62297514f8a5c2c488fa2449d47d452a24a8f27b3154a9c9684b6e34b9ea7e2e32d95892cb4a5cf64252c9d4849fa2e9090a45d3f4ecb52a2623fa7d4f243251214ae973d54b144b52a18e4ad44a9090a2a9f2a67a2429f12e4fa565ac51212549ea5aa962896a7d7263b884aada8d2a4484959689f25e7ac58bb0c1ac62c8496a7b179b92b2d52125690cb696485254b62627b374b4909379ec5d86544970d644e6250d2d8e31537187410c5a5842b166f2114e9d13b251312754e26ebb2758a6bcb52a25b0b14b4de7a27d4f96b144b58a27e21e572d24a9d27f3d98a9d529b)
(br 155
(k 8 12 0x13ec12d425a9eb153e18b3d27552a109f4da4c26e2e25cac9124b53d54a858a09b5490aa1095c849546a5c5ea264b4b59ea249596acf5cb0c12b2b1533f2a3175c8a8a7ca929d6abb10260952a38b9acb5151e56176c59f8a98b97a067cb57225ab966a7b511513364a9eaa56a106a90a96686b586b2588b11728d314669064496aa99e85cb145aaa65b2b16216275958b14f6029b4b8255719e8b129e5a46cac9091a4e8496572d4f6a29b25a4184e8ba4496b3d95aa542b3)
(br 160
(k 7 12 0x17653966a9075225364842a67ab0adb4b5d841a2ebb4389faecb39dae462895c5c6bced66971024f64218a6090e9f31e6a4ad524fca94d52613b134849592f3d2564ea7acf6184aa433d262a28899eaa4b0a5667cd566a10c711225d72b39e85d840aed0e67ae66a4d4a116331098a0d76618974c4a559cf552b5)
(br 165
(k 6 10 0x13d90b15352353e0c72a5436f95a6c4d44796d9aa7c9ec5c6291f2b5caec44d4e2e4c72a463c2d3613d5e66a9f13d549514b5354fa3d3112b4792b98a9d76b5)
(k 8 13 0x53ac44793d545664f662a915220e7a58a2427abb27a4da3d3154898aed3e4f45399e106a76683f952839ed44a792b4eec33559ae44a8892552b177515994f21c5664a4096d4aa258a13e59cec61af46184a9d5366f27e3da56225862544aa1d3b5ddcc479ae0c62162ebb59a0d7214e13f5da161ad66839ea2441a4a18652a256653a54439174185b20d1e6184aa0ca759ae5528d09ab1e16126a92b29f1524f9bc1d47f5ca0d360854489f54b1420c9b9588562ae5864ac908952e62e4192b22e95d8525b9d44a889f26d2bb0cd566a10b94a952638c7498c512a2f495cf512b9618a95752115d4d5ae4d56d2753f3b09d2d6b1486fe315639e8c59f88d2a41729f4a962c5a3cac6b84e9636b1634795a6d6697))))))
(br 98
(br 100
(k 6 10 0x14d13a1fd375d94d2149d399512964da1ca8a656a25ca0aecb5548b4aeb4d175a6aa36b51c2c3375dd2d3e12d58aa4a6a564b2b05d9575856aa7aa45c529baa7e5a1134f952a30a8d05375da569b3f)
(br 105
(k 6 9 0x50466d34aca834515156d5228234932a951cd4a094152e8a9a82bca3a28b596cfc3ea5b35549351236b0fa4693596a6d66b1)
(k 8 13 0x2cca3b6d844f9874f1661669f4ecfc6193229a4caccc34fcac5155b26c9289996cad862c54d4b44a9629b59cdc61966a98b34e828d32266969f2c2b30b92c5664fcfc5ac875c89f4ccae5a8d11aa7a5621d29252a92649e4a4994e9514a48b9329528b1324a4c952a39b84ecd52d15796a6451aa682132bb133451465452d2757628d3254cd69652d1313289a4c4b552a35884a657251534529e146b95149d4c89995cb425b134cd0586b5055e26932ae4aaed3e2df4f9a826587511865ac66da53f4d95813f4d5dcfd3529b3122a5653aa6d6c2d375a6a6b2ba089b14d2553ebb0adad759a285644e92b75ad936c32b68aaee9b17051b369a0a5b8d454d96cae6e14a58cd50b26a85a4ca326a9692d52aee96a1)))
(br 102
(k 8 15 0x2565458e5455215325a6a2aa115229b5155a9c2c4ab548ab0aba28ab92aa542585151ec9f915a4aad665345c92550aa412eb0cfc28458a748d8ad2556b3b9b4c2cd5627cab216558a52d566a90b52e4a1559612ad66d39f9472c4a3aac2ae9ab92856d0a1618a15ad562ac85a3d46572d1171458ba35861427b159a9a3412b2b46b0c5c5494e656a559895a929f095a852a2947b11ec3599c42d347565024f92a4f5458b9599fa928d558592c56b10aab156b91171fc7bb594d5ac974fc589394690b4955acda629aadc5c2ccac4ae524ab249f12b9286f4aaac4ad56b929c54d173d80f695a6d465622f45588b55294d2a32b14b4908d4189735cfd56b354cdc2c5566392b23c63cb56a2aca51a73d4b41571769d15422165aa54b12ad4f4b)
(k 7 11 0xa6a7f2d2624785596b47d453e2ac98a54a95386989553aa67e5754b262a95458e14f2b31c53aa4ae98e54aa22ae6e9592ad42753626d864a96d4f98f151374b5624d52a5293f2a25453f5d2ba69cd4a8a6a326ea24a96a6e6e951a69694eb10a19ad2d6ac1)))))))
(br 138
(br 110
(br 105
(k 8 14 0x469329b4f4cd1265acd6405555ac9c8a180a5c933d850ce427542d71aeaa89d50ab4949d536b10931d42acadaca920ab26dae3ad84ad94a856228450c04566029766a045ca6a2b655b06b22b4a3aad461426b2c2aaab2ab2aa9ba4b4914f5a55aa3cd455849b5efa9bcfd62554ab4d4aaab655a26acb049e9592c537ad91728d56b99caf4526822d6b12aeb226c2bd335b099ad93f4dac4579425aaae6a24c24d2d2b6b29b1265a88f50963352aa4deb6bd60a5454d494a89caf4a127e1a434a24ae6b117509ec1dcd61354e9f427672a122ea9d54f6af1613584d693174a4be27e6bada16935883aabd4915a9ccd45e8a16446693b75272a4984b98b8b99fac49ca5556d1)
(br 85
(k 8 12 0x63d9463ab6b2cd48d1925ecf49d99aba89d335424985cd04b0ab735688bbaab292529ccd57a24d7526ad114323652bd9fac44d5a24e56527b4126d92950af8b92d6397a0bd58b04b90b1a0c0456e536d4683586b4fcf4954d8bd12251ae44f8bd58b0426d4227d5e96c066ac30969433f4f969555a21725097a9f5885e8b14fcfd4609510a50a8d8e4f57ac909d58b469228c9fa542c44fd72a3aba7c58b46830b)
(br 81
(k 7 11 0x25a9b162a48b9326825854316c5ca0c2059a97948a0b142d8531ad2f0b9d93b12962ac4409624ba72b99aa7c9a9724d89d0c694a6d860ee56b24649324fae44fdb3af1224f896a7f712769564a5e16c709f1354fd72830754094258a5e5227d49252972529cc4e76bd)
(br 77
(k 7 12 0x5c9824092eb126aac96d0c52f8ea27294ded3550a5d6202fa852eb140b0c27f0b649864a4a0b26260ad61c04b692d2e66b1341b1c25b3b5067e1424ecd649b0480a52c518a6f20e6a0c1949bc8345d3527e1832d9ac4cb5cf5864d5132a6b5858d5d6bcd8c19a9bc29d924d4795ca0e169f182648a0b24c18598614ec916a83638b132450d822c592c38b896b0c9c86f4cb066a95)
(k 8 13 0x4a54115e9709f6397a6b16a5c84b93f58ca57a25549292a0850982cd94cfcbd4fc2c4793f2f53e27a6692a8318e5ea5e362f437a7c4a67e8b96c66cdeb6252bd1419f97a9f858ad5841ed2e57ac44a5828ba7cc7b6a341ed73478cd129589ed1b0a158a0464a552e4a4354d7174f858ca57ac50a12553e1425fc66df5829f948971622c672b9162576265791ec18d89cd8494d94bd253695cef618266963291736904ca2e9511350a7d5e5c8b160d0409950a34c580dceb73506cabb5ba18aca833f62939097a7cec5798e5a5594e4aead3294fd6e6a18eb6a6a8d314beae6254b140494db43657a94a6f43469594a50162d6d8627c6384bc4cb14f8ab93f2da7caca544fac682c118e2545eac53ed902da7e2658b461693)))))
(br 108
(br 77
(k 7 11 0x2d52a8d16baccb416a64a54b1859866f1922e6164f49561a0c58a7a61cdc255869e8c5060c053ea54685c55d4ac2d5a324b111a378c341a7d6a57431592950b9948a161a7e6e0ad50d242f89b9729f50b16832108dab5922565a14aad30429d4a42d5aa0852a3446d0582c914a11aad3544a946a585840a8c9561cb52ec7)
(br 161
(k 6 11 0x9527c9e9644a8a0a345ed653e42d2eb9b5c96a6eb922e4dd552167ec51422356a45c46ad537ad8b11629727ea127eb585a4c6392d5c85058eadae8b9284b1324acd567ea3)
(k 8 12 0xb124c30ef64fb5cad2ba2b29556b2428d4a58858a8d5a0a32c52ead262a4ae57a2b451a7ea116fa4972142b7ab54649a5d8f2d24228572688c918e2e69aa14a8a6b456a2d4bb13e25a9763a8d5b410a6a54bda482f51f2d0c72c52b555694904fcb69252587415c8bb2c428d8e2ed4e569215ad545d8d7176569aeb18b8525aeb13058f2d047a5490a7cad29d7737b6a34aa8b5236822f5179689f27e50cb4b527e50642c9b991714e63142909419ea7e6e5653d3349eab29693d19b5b9bc5caea7a2869a2a74d5a9712ba27edb299b89f2e2a6a86832125abd6186f2270b06f6389f0dec79fa2e45d4242d2f2d14190850c853eb50b52857737499290bba6842cfd3e13d535e953b4b249888d63898a765cd769f29ebd9fa2f2d18e24263dcd7627cc79dd0429d2a4fcdd46c5)))
(br 106
(br 160
(k 7 12 0x4ed6661a5c5f53e0de9ba7d361a290dcc57cdd76c913e4f53f31d1b4d92127e4f6429f61a841664da3572133134f56a30415a9961d6c21c9930d1b4f8996384ca366f25d669b50cd463826b778da7c32626c74d89f27ac7619475bd6b1722856260a6d674315a286422142c65a57df4242b9579d4908d62c4a3ae4c18d844c04ad4da8566d3)
(br 155
(k 7 11 0x9eb0d3e50c9b4fd5359a8427b175a93eaf55c508cd24ca12f415d34ae55e2d2a9dacb2a6d42b36989ede4c92bb6912e64e244b93d50953b49937162c84509665e96b2ed8a12657d74578b350ab5368985097ad311735acc8b93e285669b0934daed6331050acda650ca1b0c58942334a1598b9046b34a180accf6d3b588d5d8794b48d15a9727c5f242242a1b0d3e27a4f69b0118698a42ad59a853749)
(k 8 14 0x57b151731c4295e534c34f8b130e2e28442cd690a5d8e9b292ba890d756d242c5b99491a30b41aec5259a0eaaf24c4069a5691aa19085db145c91a50ab4242ad50cc57a08da4b341ed42b14c4509492927bb589924b492bd772159850dd456cea2b6921d526404b52b422e6b16d5e3f92ecd50c845c95a2ecad98af4508b5b344489ba6a869217a2b542b198898d1cbd24a66d2429b7f51ed624b71164b54da8642b3b4b4c5653d45d3e63834c879fd65825741768ba6d3e5ea1d721a65daf49f14269accabc5d62284b9136698aba6c85dad7156542b119a4f8a163b26932d)))
(br 100
(k 8 15 0x6909d50a929b18a55d494db0c2ed8a30c9b2ad5a18b4154d0e2844db0cbb519555889728ca694958aac50b0d9a811365d8ad2ae929d82ed46c50d65d956d350a5429b73bb8832ad36234c526d8626ec55d94115946a9a96a829bc4c2e634ae24ab1676a3286ab12d141469477312a51cdd8abb9fa7c568adab55e102ad2ee58a55422bd550812b2a4a5542d3468a115eaad5c5a55b494d8bb1773f13eaf15a30cd354e9aa162c84555494b6da1aca329a9f94233692ab028e9b5d96917576aea4a6e86c702b6b7212c55e495492ae9dad2c55d8af4ed56d1)
(k 8 13 0xa0a5b351598b9172cd21a6a342d49749a5a2e6a0d64a0a5b35155a6c8542990b94b89acb5421a49aa6ea0ae51a4b4a084bcd4a396cec569768da5aa14ca7c46ca12bc4ed5b41ac9411464da1d3b5c8a0ab4429428d26b2d4cac49a9352b64dcdd2e484b926542a50936993234e9252450a66b2254b3052a6cb9942bb4f8bb4a961525632d9ab04969374b5862bc50d242ce933727f2d5581554f54369113498b855d248d956a159b4caa8ab59856c86e62846b94355a49391032157d6562059d25561574996d354acd1355056a4d49aabc53d9aa0a6b49698524ad24ed2b11634128343172a0cd556d1)))))
(br 146
(br 150
(k 7 13 0x4fc62de4a92e43355226d8b3b08f2e4d7316ba2165c9462e5877121cae952a8aad3e2da51973711537918651b142ad3e26d863142af06a3c4d46562ae7e2a676c914a2eebb30c53d52d313e2ac8db9aae548c362a94629a6ad1a62a54a13ebb34d8a0b94fb145456395a9547836488d8b962acc54a569085092b57566a9c7aacb495231656c30ab548a969b249f91230cab648a8956b354a959b4d)
(br 155
(k 7 10 0x33494ab2b112b62a942cd72a689facb54ac852b165656d4d9fa8458656558d516650992c50b1599a2d3ac84eb1462b44a314a20d865593a14aab9f87b34c62b0c9f9a2ab57b369b731a629b5159ab618b295357757)
(k 8 12 0x5645489f2a5864ad574d2a22a4c509fb3552a1a6dcc5758a2d58e31d4630553284a8aa6a6c85860d162d654d5dd5c5d8bb548bb68cec2ad9a19ac5588b8ac6a63342eeaec9a68c92b2b10af2b6b258d5da2564a6a8450ac4ab5994f2a23154558b442e4ad284b36a850aa4625533f18ad164d342bef6548b12ad66152c935464aae7e18ac968d1c518792848d4a9825585ab14c15895924c9fa8450acdab35b9b4cb6ad25a51219b715a4896a858b14c1183399a8689678f26b5794866d64accd419a4eabd62d10755096255acda613f475353f156536b64fd3e68abc68cec61a9a29abb9f94d638a568d5d9355)))
(br 150
(br 144
(br 102
(k 7 10 0xa130c61b249ba9e306a21574f6baaa21755152c958d1caa860b0e9e858286aa4f8c552acc569555098ac3b595511a54a9557290a3555a63150b12a62acd3e1522e51a95555562a454a84379668d217553158635c30db264d442ad66a93154b4d)
(br 86
(k 7 11 0x30cab14a9b29e2ea694a96d429ac5c57da3a9b3128e94854a5453ad6fa2a4a6a149210aab1a64d9fc69a54ea8f10a52a845c59213ec9a3853eda852d4b6a96520a5de51e50d3e6ac12e2a39462969ad906196252d1ee24dc4f8a560d3e521834f9a8469fe9ac5)
(k 8 17 0x7f264a729e6b94f2913215269cfeeb4713f29e8ed904fb268e26c9f2ce5213ea52e45c8ab4f9676d9ab0413e8d2965230ca594246a966a296186c9a3dc4a7ca412ea5aa8c3a7cd7761334716234c4fb0c28eaab4ac68f710d7a78de27cb3142bb9b8a7ae5a7290a9264fa2eb4f1865891b615c8992354b35186a58c3698c913eb92951a13ebb12ac352c28cbb6c9723654aa5a3454b4ea21727b234c906d2a5023f91a4ca7c5a48d5da4ca3216c689f37a6ac314f61b4c24cb5aeeabaed3f4b50d349e08527d937106491a9f063c6d369734e9f29099aa897132b78a335d83a7e6d3630c99234d35d85ab1c2ec97549329fa5cd6dac5)))
(br 141
(k 7 11 0x4aab427d56cd02350a52ca413eab30d02549a74d66acc31576558dd324c5b58c32cec62acb3192618dd5498a950a96498ab1b7a9a18b5d29acd2c68f2b2c28996219b492baa4d06c62cd732aed62d4a0a54cd14164cf6ee156cd19b4919aa4d369ec7)
(br 148
(k 7 12 0xc92c464956cd1136119b490c552825d4ac551851b1563350b092ec5051a5eae5d56bb0ac4b092e55b367e156a329e264dd23546226b12ae44e76a337855e16a330d2ec515da7aee4b8bb58b066a9f10a17485514a56685beaac59aacc31526b589b3250630c52a6d2e1429325cab5885d27c833065684fdb58a30ca54da5c5095aab5189730c575876b1619faad9ac7)
(br 149
(k 8 14 0xa9314bb1522858b6315a64861a85ba2c6dca642ecc3a884bd753f7162dfc648b330d9a3355230c46aec518a32354a73061dcefe0cd5ca36ba1866271f73b48c3172b3b5846993694ea7d8b4d18660827d7661d44549762a4b561d758a234b526cbb374c1a5adf351ba62862a3547a68c1264b99a95631451dba284976299b4d4d54a2746295a2b4eb71264ab2a3472c2478a74d9776b648972ec62d85622aca519ab1192305ba12ea32ad9a5d1565894a891064d98643861d75514c956b55494d14d51a5cab053aeee6335577f062afb75a095d9adbd8e2e4c53345ddac2d2c5a694d545754a99a0a1a6b15763355666c9e951534cdb9b0cbbb5dfcb58ab51962214a515155b24b166d1d3f0b)
(k 8 13 0xc5099628dd61d04ab8c514f56a8c37a6c5a69e5c6c2a964850b141736962a345193618e5995379628b32a59aa5056e25524d976c9a68c5b4d6113e468c52daa95184f98ec55ddcc519525dd8e833f1434a9b226cd3608c934d9b491425896628ab5146c7176b316d5a8bb4ea7d3231d5116a2ed3a2ed875d5c84ec974fd75512ba30c9dac702a8d3d522d4186974da9461a7c2d451a6d8628c5a9474b2969b6384db0d3e9914628d8a31d4a4ed62a96e8a531cb30b327d2e5091a21c639676d2956a5b450aecb992ec32cc26e96c7bca645689f09f2c69f7f376f2a911a56976599862c29b30d4ab95258335)))))
(br 154
(br 110
(k 8 15 0x2d4951260ea50abc933d93d505554dac452d2657942ab2c256e92554aaabc60d6eb22d67a0a19c9454e6829b142ab58b0c16b514c85c53f515495d5f45a95351ad85c5529f28c5a952c7a582a58a2a56a12ea5ce4a960a7c52d829b15154a8e76544a8ab34b2e230cc1acd5460825d861ad0b30d3ec1ac94506b61926c14c9537313e3053651ced422b6c3304608c3306722f6c309ba2a72b1aca5428c9d6286b6186b26c4e52a5689b46a4d829f0f618526d113b58aa55f13162a58ab162c3a189b28c559871717d61d0c51952c557951304994e4a4d044cab37321661a6c4e49cd349961a8c4e98e60aad432b15e0a7a5d82305369f9d8c72a546304d12a56234d3b2db5709f578c751d76ab29)
(k 8 13 0x44c2b6b2af13b51151548a3508af8b8af0ee930934aa342eb59a695aa1908a32bca12449daa913a08a11434b2db552423034b5557dabb044a55f4558b4ca29512a2499432115e508b98b8b9aab7b15a93132aca864295176554aaa8626554a190acda6d510b09962a4cadaa2af28642544a8a8626544a14f468af6a9b4c27d2650aecaba7a5d49d4f5771718a13a56dcd425bd5e304689826ad76771315f2ba58a1302b6abc4ed83132da2cd6d4693a14b210a16191aaec4daa2db210da4693b1360a64599422cd5e284af5855d8b8699675790857c85a3392ba68982126c12ccd19d8d1186ad962c1abca6aa31517284142992e626629392e46aab5a2af1722eda262d5e82b5))
(br 158
(br 102
(k 7 13 0x4dd2a45d21aaaac44e6e486aac30a4aad2a04fa162f750ab8ba76b5b493b2d50b2aca98892d62ed3a5850b0cab34c55b1645cab50aa66e31c11ac32ad43172c2a6c86aac909f13e9bab58628669d545aaa33759b54b8a925192b45d5645c90a2ea128cb3272abaa895b74ad256aba5850b0cab29255acca99ba94354aaa96698a957a93718b88bd5c9ba9749a9869a8a2beab1746eb22a676b1)
(k 8 12 0x1211515dd2c6caa341153909773711253e42d30a1418c34b8a12aeb5aa8852d4a1a08b6a6ca4aaf0b16abba5b1c324b54189dad45acdd7625d550978bd0450850d4e43376185dd2c4ed6b41b68aead4579b31b24caea564bb0e869f276a189dad6829b8a4942891415787f50ad5a6b31460a150e56951569f4e8a1956692764ed568509fc4ca09571ba8a95522c4d55a885a85430ab2aa57aae25db3434ac5c285562aeda216a195a7d86364526169328c0a950c4d36518b561a0c2af4d5062653426d4a50d2636187438ba5c534d9b6aa285d2c958c38b842c6ca1a4aad8edd))
(br 162
(br 102
(k 6 10 0x1429d57aac4ddb2c32da2be969ba944ec50e2e34da2af58d642b223586c1a4a7628749152ab28d5e3053b156afb48af0b156d248b95b57da5a62ac5ada655ac4d14ec10ab169d26ab29)
(k 8 14 0x2942be26c309514656d6f61c4d323456359156698ab0af58b4d6a5b44aa172b6191b13f89a16a114ab784da94a352eda44ea2d963d041329b959694f84fe055e9d8c75191730c9db4457a5668c4c2169f60d656329152a68d14fc162a95367f1b13a152c3a8a36858a946e7ea106922ec32c6b21baa52c450a7d52af0b52362e2863613689946dd2962b626a1528bb2b35b0baad6a222e4cb754d50cad86d91521a4a9ad95b569a2286365fe2e2854b528569738dcfc59c5d633ba08619472b1a7691a2549173452e374974f8dd5285894addc0abd3b94b1429a5ac4cb19b82854d89962b369a962db1327ea11a6a58d346eb2af14bb6cec4d9176192eb6959a8b6682d5))
(br 170
(k 8 14 0xa5a8592d32421a721ab8c34dc61b4e93290ab69ce4aeafa11aa5a88a52bc336162bcc146a85865d42bcfb5d534256b22154a8d4d846a84aeb14a3d466e5f4b318e68c2c366ba3646c91aa5336fb515a815eb1668c12c52aa11025a8af634b126d42b36995d53458a7463c2ca693b1314257b0c42a964ecaf53aec2cd422aec92858aa8cdc2da9b4f8a163966b52ae182955095129aa159b4e62364b145d591b25b4d3aec4e82d514a58a2e2d51714a5ab1e2618f132c4a516231ca3aedb42658eb68d169d344ec5891aaf8bd667215d66d2456d862dab5ac5a7572baa4b1c558ab292498669dd5ed358b4652dd)
(k 8 13 0x1526c993950af2acd38bd654b292a3093638a927699628b4ad5aa28662abc9b18a6ccac6cb1d87130c75189f1528b8a363d5d3b6295726e57a769f28c4ed02cd5aca4699324ad75ac824532b55d683390af5494f29ec32921fd42c93149498b696994934cabaa42855761b142bd52a51865594b399b82955eab156d30ab52ce69630c5790a9b05fdb3515dd2cad8b3a494b5096156cada842ced349bd8a112650da69ed32a253d7b909215985caecbdb4e96095bac5e6f3102ed1b6ca56ea2ecd3a5d05aa36446c95c2db246d52a515d4e89b2d24d94ac5325531319263857c4e56a315d638a934e2e95d2c62862a8d5252537186c566ca4365864caea0a32ad5228d36c725628d36c352ce5bb4d)))))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x200880008000000000000000000000000000, 0x208000040280000000000000000000000000000) :=
  (br 125
(br 144
(k 8 14 0x139153a0953ad95b1a659d06caad05048d1dd5a93ad8b313da492b326caa5126658875b559b2ab6a725093a9892ab4579269515a95acecab514b54d5e16f9ed4c48d2566cd2ca4ad451452ba944f53e935eca412aafa486595e22e9aad669532ca32ea6ad16722d06235262a6832e2934faf67ad92929f88d2b68219632e82a4d4c66d464a15b654a5519a84fb2c5052632ea6ad2d45694959b3454d4b9a8912b6e248dae95af67ab10e64a87f0fe634f84286cd6ea69f09f39a46af3d85cdb44f4fed912aaf4d84c93e2451a4fd5e5eab4a2ade1dd7b2b598bd59d6d19eb3d6c65831a464a8d25c59d25a2891166972d66b7f196213354f6b6224979295115aaed6cadc9456ceaa895b9495b92d146ceb735bfa7d26c5)
(br 130
(k 8 11 0x514c52c4a90912b448d25673d09130682162a9a489328eb316a5994754ac67f25092863162a54a84e8d94ab25362748f4fd43495489b24a65cf49e87524543612f654523490d332e7a9d27a5a4c1498cd50a7e1fc9f19e5454766a4692b159ce456a8e2544aa855b2b465a9347a993d27232d5b4f552ada0848d2465cf53a4e4274cd5a5962a454a7448b3693474f4b093a66a7b515885a93a932a2a12bd8b35)
(br 140
(k 7 11 0x66d14b99a29f065d1e7e27aa3b3692b302c5225acfe4a364b3a96c5a28ab2e2a1a4cd328eb30951c53a5144aa758b5d06ac8d3a589b3499eaf419a5956a956794b28e48b3529196122bd2d68e142bd6bcf53a2b4a3af5393349c9fc5253d5e8b366a44123695e92a50c68a4d3eb558849d6cb282bd7a4fa4eb656d4bbfab44db5c0cb4fe0d2659d1d8b35)
(k 8 13 0x2a6b1028562cfa9accb28b1314915ed1c0e6245672b58d243358a16767245633f0a3db58a2f49597ac54382976d9595192b152b4515933e4b4d02cd42cd67817b4756543250a5a3d245b5495eda4508cf528ad6a9fc9158893126bd15e952b63f873589412852aa182f5624ad1d269f256a3acd8b350cb5490e27d6219e65ac70e56c246a69fb2c67abd5a292b32c457b659a49492cac58a86284b2d1d273509f2be5628465d04b12be6a9515eb3628cb524b0a93872b2b0abaa48c52929d11eb124f0e526969115ed92caa9ab6499653668f451499594713b4d162ad9ada57b3d))))
(br 110
(br 132
(br 165
(k 7 13 0x5e9f4c52932304752a5eb14c62f4a7530cf5ea2c8ba92325061535114a43b16a6af14a2a7394f4c55ea4c59449b2d535267a51672d314a33e729d89109ed4e774554955284aa8cf22ed2a28956cd4c3652a549496a94b4395a6c4593d8b97350e564f53f1072b21c95149458cf2873d8b93d556579f4885ececa1caed227a2466b67c5c5ea2ca1cae8aab)
(br 158
(k 8 12 0x126c519ed30b9558cd2e68614a830b961a5ca88cda1aae568b1654eeaa1b3432a2a1324cb12ec50c96c8d9b2d56569504ba96a28c893a18aab3cc2d4c9320c2873b6487f52a5d36658a6d6d3f142c324c5041feee9fa576550a774355b1cb186ba6cab20c5295693638d328551a2a32292297629114ac7a0aa4698c3628d32866998a8932ed223a112af2aec36948861b1421cfe5268ad312e49895aae8669da542bd)
(k 8 12 0x8b97acb12954850ce5295eb4c548a90a947a95a648c971dc8b12e25343365172b142c76180ea53d0d16d12869dc5ca1cac9494345943958a71439dca5a2549b44c88a94a69a49550d653d0e76252a6a3542c755b3415f4361863d058a32450af4156a10eea9a4d8f010a5639925ea9e7230c2f68ea70a530e8230cbda2b644d99617ac3a2b16562f48aaac6c98a9b9d9232b48a89953aac538d961d346198a5398e6ca9450a7628586c9668cb15ebd0c3a6c04618c54dcac498934dceece95)))
(br 140
(br 94
(br 85
(k 7 12 0x8d1823488346c5448a7e172713068641c2c22e16930d2468a913b48c55122352610a60d0d4f05115b3a54a198e9f826a2d3f4392a1274753d2c549724d41a66b692d5452865cc55233d091358479fc9c9af45246862446f6186f145489ac568b59c96748a4c378b5244cec30d7a2d0e7e1459c93f488969b4c153d0c3f842ca74327b2348a3d16b1)
(k 8 13 0xa5b1ca720c2b535a58919e9634314e27a9163c8c2cb393885b18d2211271244d52721259ca8a6b48ac55e1229cac46b2966321624454a866b58cfc4fd6227eb1568a2ac5222c672774bb4c48cd745b2c42d5a0d6a91d454a0ca2ab50238823d3559e8b392b5621d4833e8b1056b04b146c4d5e0c7a589aae2a99ec2c579528d15e26b3f26aa2a727769ac5229311348849a5d3d2ce955a85151e20a6f1dd26c11053b8c64494349a455a24d471326c9c4ad99e20d2691578b3d1c51d43b49479ca444e686af8914586f28fa5b3d145a66a6b945568d932e8e16d6cd7c6c96b479ccfc59d82255b224ca2c94a18919551e8b48d2562c3))
(br 104
(k 8 12 0x58a76a71621a491ac55e52c8b2bcc908b9aac424499578af64935589aef2cb0a3a73454c8754a9494bb4c2d55e1ac2769a96a915495a57c4d9e4d49fd1434a8a6b0ee52e6a5167eb9894d1692d31164ba9c2829ace626af58a4c5ccd3359233e8d348d1e14e58b35815168623446c14b127eb993f69a466b6596748c5c8b1458956390b53cb7439d901116cf0e641a467b1438292b4107d1cc9ad0e7e48d16b15782466b3f31c23d43a08a912980b051b0507d5a81cd3aada28ad1b47f45ac42d4732be8620cfa2bcb547a5526ab)
(br 99
(k 8 13 0xb926c9c8b548a4c5688349943404405024b532ad4db549696789835cf51319e95a1b24ad94f4fc48d9c6ca5b439e8a1a4c59e872d5a9431064e92922d126b89b214cda1d2420e872d56b0c245869194f658c34952342a7659c7d49824641a16a29d11aa907d20ea238a6491a6a9d99642a459a334266730124649b3e9629ec348c9fde45950a968912152d6184ed238349d9c17138ca65a09348d9e77439e8cd5dca4949a0a6b814fc9c8c9404d225b01215064d4854b5860fb0149d9d2aab)
(k 8 13 0x85ab43ad1cd50fe478ab0cf51e8647ad4a0ae2ad8aa7a62a645168634ece1d53f1868fa387f2ce33c61d1d1f45568cb15e9dcfcb8c4c3b95e8f48ac4b19a624cd31a79d47849aac6a894d149158b4ece19246a82ab1a648e4ab1355ae33c9313b6a9954154524d629b14558b4c85962162cd2e4a0b051642d4131aae86106cb1269db5436536898cb14148abda624aa2b2c4a68a5ac045ace451682699254158a9149ac4304b52e68228a9e9bc34d24af588afa1894b2cb95045ac2d0624aa5a7acb202c149aae7e11aa0ce4514b5a0ab450532468af3098a2d2992367a912e2a08a296a930c1b3a7ed3a38a1a6daed51965aa866995b1a7479c89f92d4ee869b6b865c4c273134fd5ed301fa764c9ad9662a4d22b10c6698b54994111e9fac67206b9fb2d0633d3d05c53d65a4e7eb1488a0a744ee7eb16baae6aa9))))
(br 138
(br 94
(br 164
(k 7 12 0xd350d3b2a735364c911d3255632caf094a4c9cd0d8264aad0f67085cec28a93b3cd5a26c992950479829d91622ca6aba184bc2c284cb4592992a35865152912e50d570b1fc6c91d94a35261727f514b8857927672d2a2a866a92b44b2ace25cabbd8ab24cfe24c972bcc1a2ca5a6b11933d)
(br 156
(k 8 14 0x6756716a47cfccf31c499064bb0c6394730c46981594fe169c0d1d654196949d9c468fe49dde2e53e7eab0a991d9fac49546847b053f60c2cebac5d3fa1ac49555d7ca2ac2284a2d9e869f8ab286284ad23d7ba99fc8ead4b3a8616b67a9d158211d49ac44756aa2abda21fc4b9534396754cf3695cb4cceb0657e7e34448ac468972a12268fa9905226d12e4b4b6257f3a122a291ac316aa2b4c5a4915d50545a7eabb0ac686116cb0b911eb4a8a5aac68650d3f515a6ab28a2d4c730f456088f28ab4abc9168a4ece514b114550ace2c7635f1a25cda6b735)
(k 7 11 0x51450ecab0cfc57d74a1ab73513bae8a12b66b1307d169586868924d5632c2355e938988ea4c475266483fd0c835caad0f672761a74550ece1276755462d84316b6b3d14a2861956b9516d2596ab438b88d1a646d94a18b5a3d867e56c49d9cb49965ad842e5a6619d45592ed71262e545ad965a1ab66ab1)))
(br 99
(k 7 11 0x4caa3714d43152626441a4d36b526a56e864592e4dab446a6a139a9b3d36b91354d9864e49ca452614ccb1928313693538a4a5254e769aa6d5a26aa1139a88a19aa0c4e66a5ccadd9d4fa8a4d57050ad61864a6a46a0ca4a02245934355b342aea24b6865054329c6193ba1aad9229db24d5415ccf42b536498b52b58625a9b2765090649b455618653a6c9c883277439eaad9295)
(br 104
(k 8 13 0x162a712a494da2535b13944d1e8a27294d545a6524fd5350e8aaf034da5458b87f3ba852ed312a3695b51e8a54cc928ab1a88a293248ae753095a2ac66a538a8ac516cb0ad2a6af89857c4daa2bc1f6a23891d2b616579bc970699287745c47673533f9254a48e95f395a925272b52529ca768ad358a4c3da164e63a4e4285a6b9d4453d266a282cb0ad69941a1d24ad8cb5268f352833b82834d24b3ab61ae7eaf27ea10d62beaa2bcfa18542731169d81ad1247c5c516529acfc8b57835b4c3e91e7f22d3f50d0c8ea161b471a290b5a93f50c369c41851e7f8b8711fd16935893b225390a12724cabe8649b3d2aab)
(br 74
(k 7 11 0x2c4c54dceca98af2859e2844896ab1b2943586833912266a5a50434ece266c2a1ce4af8fe48d2562c118a1628d4b586d908f25d864d8cf1229b55b2420b454993a32cb515b45244adada59589414c8b15069335)
(k 8 13 0xa296a9312e49d4c1353794528b5369ac526cb083b78b14989368c833148da989ad7eb6c31860c347ab4af4c8c34ed421329cc15825c86bcfc499bc2847561d7c61a5d629b0a1588525822b652b14983bab4a125c234d34988f25a7724a93202399263da852eb1618524c9a089780896ab4770da3fa8aa115a9394ac5360a1926c13265280a0a870a194b3492a5a9d85947394d141ccbe379b47f50894b0526b155a04578b9172639a9351b33d142cd12eb1468588b1b6a359633c6099f43162c34d84b95e41a3460a4c9e99e5259a276bbce4236724a50f670b648b35824f4cd5c82e5426725c870710cfa2ad28d1fd425f0fe8f58d0d568b)))))
(br 128
(br 149
(br 85
(k 7 11 0xb9a0c46b0c1695365b1d5491a0a946ad3510b4c75532db9857a35876708d5cd060be37a548d26d86a12ea514b519ab3b1c608e2304fe8b28a5a94152aa65a264c91934119b490c14593d1c4836392b65428b52c461a82950855492a6b2d2b98b50b54a963414a6decf122b496b475785069b750b1ba859e7ac7256cb8117158a52a6d154343)
(k 8 13 0xb122641aa4a294552a34a9953a395164963672a254a842a54ec515fb3883132975085689757d9a8b28a22db25695e950af2855f4590612aa125b474b9c68615a418b13e883a194d4f5428b28a505b23da551a12a9762b0c2d48b192a90c396a54b8a9aaf9065b452ce6a74b28a1868b96ac458e2cfa31c64aa4bea5a14b414b4428756cd7eea95061d7c979695eb129a2548b5f6be2a42a5696498263b7d2e86364af4b494a7e1d6822a6be2bd2f1312d4bac42bd2a5054d54854b2cd91b341a98b7a7f652d6874b628a9ab6a5963451864fd8ea89533d0afb3d8633d8e54cb5429b))
(br 99
(k 8 13 0x15a669224cd14b515aa29655aa6c53957510a9a6cab6b893b3aa46cd0ca689342cb3b0e8a27a93089a4e8aa56582ac33556a1a1cf41933da193d49cfc27b4330ca5a2d9c59cc5428c12d5275db28a9514aecf45588530e86cda4ca41dcab498284ee9e98655a4e9e6657915661dc455861b26cb3d5a68618aa6a64c90c5a6d3ca084a95a53d959343ae963106c95045a6cf432c6499874fa4cb42a59e5445a506a9558a924c5967b432c6a1b3c25b5d4db0e522b41d4a6a5536cf20a28696926a94aaad3224cab15613b5350ca1aad26711fc32d4349956a90935483e9ae9fb652d4a9532a74d1435b4f365a4a6d4b39)
(br 84
(k 8 14 0x5345ad75412b6ced14b49436768aaf162558ab163451275d9494528b53576833b14a4ed62a0aba12aab2969b3905155f436694558835d67a58d7a9b2c5155e65ca67a414d9091589435594330536af1052d48296b4b559061638352d2626c93a9b2e722d57326c295365598c588de50d534d94355a4e77170a5abd9614ecb053ced9260a6ea62c458929649829b1129c84699f2919f39324a5b04c6aba182bd96c913982922b9a86ab41945145949672867acb25242b045ed5b2834b2734357b3c4892a4f460ca68ab1698a10d62462eab139a1abca287f24596b110a135291fc9558b052749064b64b5a58b52c489b26d227a8298b6920a9e8a1b054d6694a29257b4c9358d1449ad652283530b5162cb28a52b168294a4e764148d504b11b232d225aa96733f)
(k 8 13 0x5549509b5adb46c92b43066b0ebe126b19f84e8d350d6aab28ab114355986aa8ad2d6bacd4089d18659686c115e55850aac60b0d1acd45ca41629330d1a2b4b515ea9b3c50965a4ac5a60a133da74b196a493d2bf4950d4d3612651d8655963b6a34af8934b823562c133450b3d57431822c6a64f4b161a6d160b5af92f430b14b860d14b5498cf23499122b157b4cc0a7e274912d696af86799a5ad9541a1aac286c3306923055e9b4ace45695e62893060c14b19cae651c93b3d0d56067ce6f74319e49d4d373b169a3a7e56d6722613aab69e768a28ab1058a4ccfa2d0d5e5742959a1329d58d16922a2cb2a2a1aac286af4995165848aa29350d57412ba5a55d162306db45468aada45596345a1ca67614acd0d3579439dac55d13b58d54a989faa69dac6aaaed04669133355a57d3672d1))))
(br 130
(br 148
(k 8 12 0xaf2368ab128a50d4eab067d155e851269daaa8e93b56b0448d625395e2c4af49b6469a6a6488d4289fdbc5156d9fd0c5155a30cb6a8b439fac44fe86a71692cf459f9814747f1874556a4d821455794aa4b0db2bd14e26a9d6186190751558a52b49730c5594e834d89fa723aa94a734461a3ac149b1c3795e2be8b898ad15d9ca9ca2abe462bd06142bd2a29dabcc70674756220cbe31cc552b2d265755125c4750e6593f57da44d449cfc9fd0c49d9d7a163674fd4357867c769345698a2aa34918e5899cad32464a0d36162d327e9319a6597a48d8e9f858af53f31cb3390a8d26861ac9fa3d4349c7491b249c8f6a0828b3f8eaf48eb1d2644a0d56a9)
(k 8 16 0x13b049a44a714b4daa67ac727692854b3c2a68eb19ab442a48ed45625148e88954522ab678a8ac4cf0915a450b1ea33d6493b0a9996a9a88a5ac6db3d6cd2467867a6c53a77516397a2a247a26a193a50c915391358a6cada8627ea14e962ab548c70a5a4a26107495794ea90145b2d9d06af0a1917715155ea95e850aa2a96388981bceeb152aa596930955288b5eaa224c9ea549194a48d62bda1b0c54d4e1935315f67d0c21c8353cfc4f52254ea250b1d529b6c8a196150c65cd52a1fd4554869a86ab5e8a59375350d4f47093a189326ca76382be86c35eb65833915e589522a4a7639432a4a894e54b1e7231ca72c676286d931451d459faa462b1c152b1a88af32e8f3560828553514ec544b154cd5a341))
(br 156
(br 83
(k 6 7 0x91ac4546466b1623252a7d27e4fcc74197b52e465252d1474f4eabda1aac6388312b533e84aa7ac719258aa6869b)
(k 8 14 0x196c7156a92ca324a938982bd196d117a899a22f44b58e5ec4cb0cf552930a9a4c32ea224e269528e26b49a8d2da22873513548986bd0fa344bdcd4b5a1abca899a9293d52d2572125548ad4aa6ca5a86ab64b3c2951628aa957852c8d5e952af152c716a548a952b2d262a33d3358619e75294ad1ac5054aa94db649e92634ea65267e23cab126974fd631375318624d5743458a284ce053f23e6b473252a59c6b2469f9f49aabc57b4c1513ead5a657a4c51e8a5aaada2246af1b289a6c91aac4b56a51e8a48b4c365296594b0ee255291d9bcaf2aece26e8632c91364d647a4d5250c9287535a5c3eb2c459352351e23d434bb0caf9294f4af30cde4d495458a2d1c619a72992a4c6b92623cb96186b53c8b4b68624ca2d0e529eaad7ab1))
(br 148
(k 8 13 0x2a56b58d45143a2b4424e8a2d4b95f4d1a185eb2c45926af1522e4c910a5aa8a39b06862d33f45ca949aad0f6702951663d05b2584b4d05533d0972ad022343051b2b4586cae2a4d444b95681638d332c67aad522250b29c2874953aada2cd136498d932c65b4c659564b9a693408a4d7c524eed316a939f89336455a2e8630c559674da041963ea343ea6d8625e26156afa1a2e565141bd961bd26d911e4b89fd456149ad5a224c3ad5469a865a64aaab044990b24d4344d8345069cfed263d65a2ad4aa955a4cb57a2ac969b29b1414dc4c5a5454b9494db4c4d99651686515a251692143b3d1452b642f64ab59fa4d52b1)
(br 164
(k 7 12 0x2c496d1c18e9192aaba58a8aa67a4b4cd11f3d538a8d2c4a94354aaca8a869b678a8a5a95246a958b249aa8e286ab2c59aa2831e6b4b135a5a9c9598e50d5563522cf126a2ac6a2d117a294cf24ccb0a55486b95a6e96065b44bd56d548b982568992b4cb4525aa2aca22d5aa5588b12a42bcb1a1b0d9a14a58db46b8a9a2d467ad9)
(k 8 12 0x2c45296240a6ca58fe60d7cb892242c9b4091326d7210235a7a9b53b1c968a5d4e7a51c62a9c8b20c8994358a6e565b4162d7a5cf67ea9182264ab588931f448a649f99e48c4ca4c91aad6253aa454b25960a94cd14a70bdcd5455492652d56cf5782c6ceaacadb2d1113a2852d1354d456a16b4716a1ad535165844d9e5a953515789e8b4cfea2113b4a6cab57aa45498e8bcb59228e85d2c548954d4a2aa6a212b65a54c952e8eb160857e575104dd0c8f6789b64d2c8ba7e554c32aaa19529b95ac450d4a22462b2d5208ba9b0e2e30d7f45ca19432a6a35363cf5b341)))))))))
(br 108
(br 140
(br 159
(br 97
(k 7 11 0x5aa549eaa441552355428b24cad9419c8d7948299974d4e529c1a7c415294692951d7b9b1296686ad345ea72a3cf5726f14dc19762f68e1475ecf44a97b155c894b35968317aa687716a8f628a6b35975f)
(br 161
(k 4 6 0x9b648a782ce54d15b1696de6d062d6bf29)
(br 73
(k 8 14 0x65a351514220d4f052da56a7b290b516a83538b55695517653dc66257caad2e76d515aa58ad37ac424458abda21aa835694ebd16253c356f3679d82451a56d042d4c153b5456ac453af6bf13176aa9059c86ad553d20b39a389f2f45b53e6297a655ab21a694717a829bc29eda26dab4b9d8b11069f15b155342853e58cf6538305dc151a5682028d538835dc142b5aa5ed16be0a146aec0af80a368ac52f45395a16aad5db569a1963e95eb5162828a12b5aa6116a568ad8a8a75b60a16b15122c5a694d031a569b150c1aa87523d77054f8ad4156229d7a2845f29daa8d053602c513ea78284fc04ad2844fa9dab699d8ad2f453ee257d51aab566373)
(k 8 14 0xa15d8b53154e8d312c916746af4b99362ec9b53c1bd1b558aa8ab109b5394b5db543251a5e5aa58a422c662234c9354aa973a4c55791635128b210b56acc576658a2952d52c5375f05aa9caab1416b5f53c551a4555a2b5922b5055885b4adafa9c484c54c54e9b16d4851a234b556aedab411554c5aa4c59b052d4ed598aec9baf8cab54bd1956ad5431ccb6696729dab4d14e4f834a357629d37051054f95f28f816485694ebb5ece44097a6484557256d9ccb26d3f29c1880aaabc94dc1979b5a9c2db835569a9f1426497a59c5068a5552aad16aa76aaeccb1550a72e5775f6acc6e683))))
(br 164
(br 94
(k 7 13 0x14b12da5d8d2315aa1885ab58e20d291068f1129cd54b2a724e6de11a5b27283a3d0d4edb2c68993d91846a0d1e20d4b48eaa14e35aab2313b256be27b65a5c4c11e7d27a9189955919e4aa8519093d4a5228356883415a227a478a5c4d1aad28aa96baec20e2627caf245a22bc9f19c579228d56a4c9096223c40a0d3a5155213e6b88347a868b094d6d479ed9d72c3)
(br 102
(k 6 10 0x2b4c7152152c93d94d2e4a191548952c946962a728e948e651e869f29a2bc578b92be9a4b4a994a353e13d514ce96a84a3a8a5bd2dafd5562cb14d5488d2c458d5596c3)
(k 8 14 0x4f53ea109f50a9c6494d5b53d4fa8261aa45d98629d3b1b6da24ca99eac4215766387d24d6232c42a9d525d4a90d12a5765798691a68d131c47acea9b6a349d864a9e7214e11abb6d94154a867a34464a9c538a79ca469a1524f88d58ceeda950936594e252cb54a74b494e4eeda9e93b4f4b14696d1934d1626497329caf2e69a2c6db3b18f3d192a6cb52b1513e1225cd05b61676dd95410c7469435f136399266f5899231c9f0fa5cd344aae23eb2457ee21bca1b1e52b196ab4578918c954464b6e7696d546da8457d4596d0d4e24c2167d45890a828d4db1c4f53bb3945aaaec5492d1f536c956861d1d4d1873d4ec7d0a7cb50648cc34fa84a688396d0d72d5)))
(br 179
(br 104
(k 7 11 0xbd9d93b50e2a9f2869ca6229ea19470ef43568a1c55728394b6c20cb527d7a2275f5894d11abda2810b6d234bda28b99ceaa23c9fa6cee0abb08da697a27c4a95ab112257af62a20c27d1a5ed15432da5e96d234bda296daa82352a9fa6cee0a93)
(br 99
(k 7 14 0x4c49cc14a194b193439895560c8aa8b439cd7c2b4d52f49370c5c9e42b4bd45936515635d9274b1861ec9358cc35dd3e5a24d6330e720b94f4f2bd326634d04f936ad41abe18b454f6b618abba7ca44594b5cd760fc8b26e2626e8644d273b)
(k 8 13 0x4b5514c4a5a2649aa40d541d355258ae440493a693d949295a87b0939d91e8d82a844a5265889351cce1274b296389223caf5290e6359068d43929142b129a8d47ab41768d3367211347a8449aa58a50c47d1c106a91aaa196d34a3cf572c328a9ca5a30d521273b5d89350c64cb4a19261ccc3324d5968d598a558a28f2d2533d2523551661d0c1e5316a85d1e4a1c54cd94a0d721cc21d9251d4394a0c4a5829356a7cb2af2536e60bd5368ac52caa6ab52624c6b95f62857e9ad52c4bd5cb0e8e0bdb69736530c2f58747191b2ade51d874da795f534b88d5a68c95497a4f94d2f526534bd61d3e6229ec3336721aa5e987c1a4c5cb0ea78b9a3b0e7b21)))
(br 144
(br 163
(k 6 9 0x5567a2d6724f52d5d996db27a968b52e5362b5969f18a6a95a2c65a1626aacb4b9e9052b4bd459554e46a9633d2c217b5b9ea5a9fc1a4c3a9ae5c82f4cfb2cb7361428f5eebec3)
(br 173
(k 6 9 0x67942ad15b555345155a2e69ac5155b68b6aeee661c14aa89330d42a697a0b127d97052ab4d66ce448c93568c3508a690e9faa861d359a5e8aa9aa64d3448d7661af58b3d)
(k 8 13 0xb1569655ed154d19b3925a658d5142db27d7631ccb172568ad5db54aa9555e96fa6cc4538c75d99629cc70a163aeccba6cb5061922b53d6ad062627acb28216ad5a294d314b5aca2a6e2bd9eaee4650420e825b4ad4b42f6cb31afe4c4f8ad27d8a2b5aa35662106d52aa80adf4d96dcc6a8d5a0a7b234986a99b4d1524e5422851e35536cf17a1b75f62aeca69056589b36c7716d2362a4d874f0c931c66a7d965849edbc2b4a76a83c91aa75ea2cafb1c5ae7a4f4bda7a7d7657e262b55550453a8305031eaacd469835060a9f15a5559a82b242aab531c45aec89a6d4e1f4a6cc5721f457936a14c4a6d555ad513e31db61b6750d129e468b5daf50617a58a7b655049ca7b830cb2ee9a988ada0dcc5e8a156a2c8289ca9cfa35536c7262a081aa5ecf6ef4dc18af91a7d274b)))
(k 8 14 0x19a56a84b52bf4750c29cada2aa223c23587afa9eaa23c9f398a71cec629aa7a1cec57cd5aaa9a30e9ea1cc429c6052aad648ad2bea714e5ad157a1cca3b0e9a2a45aa8455676a1a9e0b3909f668cd548aaa62935a93b0b1669315ab2d4253c5a97a932e74306a97b3b898bd4989cc146acb6875f0b52f52657c9ea9b3119a5ece6874b0a14b5aa4e5291aaa9668a115250cc4948a1989f49ca52cd5a8a1b34414d5a19021f6628b5ea0d4e13f43334b10a727e86d52f450d3b2df316a8a75ed344c44fa85aa27d295a8d54c46aaa57b3d5c947126a396552cb4a973b6ad5452daa98a734d09cd1cbbd0d0614398b5464af6973d2f22e6b157eaa29b7357e862aa4fddc58d7e8e3245eae6832deafd0c5897a93a5cb55a2734f273471b624d63410bd54686a0c14a08935893b5e94750d2382d545ed35a371)))))
(br 130
(br 77
(k 8 15 0x153112b6a4c6f14e29c9eb15264e6874b10153a0c1124b52a5928e54cb1899862ed29419f442a859622c4ede54353894b140835acf5925d95f52d8aa79faa45553f6298619ea5142a9a98a914a54d9c1f4c553cfcc313b5393f62a4c12aa72a6729dd4cb62724ec6693095539429dd4ebe2cf511976d314538a131466932a25458a16527cc6a713e939d8a1292a8a9c9eaa67353a589352d3f142a9049d3d3913254a7cfaa741b1c6b97751e5a9c8a927d124b4d74a94251c1828baa98aa7064962528a53994e2859f87bd8cf2842c516a7afce428692474afd556d62d06a65b44a94154b142a58b5f0a141aec4b542cf6187d0b53ecb441a24a6a5a3e8236daa8d06aa9511a29f2d80a844a9532f2aad2ea22f8b541a9c54e8254e7e23aa530c1cd4f5298633af91d5b4c711b3f13f2d16d9fe0d53a5b152721)
(br 98
(br 97
(k 6 8 0xa9a434113f10d5b4f86727c5f4996c0ef21197614982429550891528cd1f5f121b084fd44a8d4e7a45e8723)
(br 73
(k 8 13 0xa11acaaa2a94a3a236424eca0c86a6a72429694b9e848a9c53a951a2556a9f152469229e8b6d0491476a65543e95252c758e2a74b57c4c5295e2453e294a9a7f0e1835323446d355912213f3f52ada176a55a465d4e9b4118e29a8d5d8a6a94af2ed1da0c845651746a8614d52b1e9f2db98bd07712a96ac32152b2c276cb52b1ebe27caf2945ddb4c6d348ea833d27a294529dcc70bb32db657d8f51b3cb4b688d5d85789f52a365a53e8321a58cc0daa52853e4857723)
(k 7 12 0x1414f67e4a53fa181ff0f3ba98556833f54c9fd0ebe4f4b550e96a716a52a823054d565419da7a4f4f6129cd9292196d4ba1890d0423e5a29676c396ce69f29627c4b6037351d4bb38ac95f94cec295552cb6da0a7b3f898a1169a6ab37357d4734521398ac83d90e4fd46b73d2972191aec14b9da7b5353917485921dc485768713da98a9d0642a7528506762a34b9ed4c9eaa614f4f90c8d3ecb)))
(br 84
(br 104
(k 7 10 0x835da4c5d88f11f6d1768edcd2651ea74148ca291a51d432b31dc28990ba4ca94a194b7d13e419b6cda485293ece91e8327e3591e931b743b6ca4a19010b5b6aeef219b4950ea2a394919627e92cd13e5ddb652536833b)
(k 8 14 0xa54998e6dd9d4712152d3d412a6a39131063ea969e1872114b53adce53b2be57d4da7a8e30c41a7c579768d9ca820fa7f5167621489abc2369642aed1228e5357b56d47546729dd9d2b491534192a54cada9ea9a0c31976c5db427ce37117645ac40e26344cbba5d44fa44c9318e49a274b296b1a0c5e62f2335cf45787d23d7623d434a8c90c9a58c932c8b2dc4c9dd0c9312d649264fd76838093f2f35317a4056a9322644d262e2a6cfe874b2a7230c927ebba8916839ea9c5d92636c9f072a0b0e7250c2ed1b6731c6188fa7c865a9d8c724c89926bb29a9698ec318e1fcc74192648d76a712a9da820fa8d5d92d8988d21652cba493b2745da26419f4911454192648d76a709dc0913ac971a2b2c619062eccb1229344e965aca4aee475119261d0e7aa1))
(br 161
(k 6 10 0x12d509295aa7c14b39a494b9e84e52b4908538a973db893b6888eb444e67f3d1512867a835aa9c9692d4f96a0db3891652676bd538c12d453cec2d8af418af9dc4da2931b6a488d968adc8daec3)
(br 70
(br 182
(k 7 11 0x9353e432d22f3b25a26576578a2abcbb44d24a8a42147b3cb45d9633ba4a5416349bc949544a5ac6cf3d0bb30cc75293e177130b1a4cb52ad716a5d88f2a3730b1aad4e821621cd3ebb0b15dd06762ec3794a4fa4e52d123a18f4b13da5cfd762f48ec4c9e95f9db2ea62f513499554b46393f31d775122d06a7)
(br 168
(k 8 14 0x4b49ca5a9f2bc12b394b6bec3242bb8b242849cfee6164854189320c4fa4559a5aeca691722e953065a4ee8a56d9a296b08c3a7c860230c4ab1ca0c86aa0b152d2e7a2bcbb03eb1d627f1539ed6c2eebea3891a867a95a4b2c12b23246a55d9864f8b10835da848998641a558ed70b12bc5267252e7a4ab1d96093aa8fea1254b56d8a5d24515b64598e83293235da9ca7aaa5553f90849dcd2320249a26aacee8a564a7ace9fa4e522e7551773f48ca7aaaa4ca63a27cb513b45ac59a246bb0cb9dad69ad1)
(k 8 13 0x9322e968a54b642c327e9688f4b6768b93f1272d90aec2ce536732145d4a22e90a92a54494514733ac41f646bb30421c7560b6c2ed1606f33a952641b1c0ce41a4d4a10620d26a55dc5d4229490aed47176a3852aee9b4914a63a422969b554ab2c47562478a52ce9d92ab50718eac526276b508bd151d39ac576d10c72d50620d13498932551d276b5153524939c849a2e3ab16586da848b045c8d4321142344bd89cfd76a7)))
(k 8 14 0xa692131e5abb05096abb94858ae6a4aee76d12264e48b2850618e5091683293235da9c968e621576539213456a24c9512d1f52b2134562cb1475a848dc495142b553806f48ccea158a2c4e9424a9a290abca5ae615f9da7aa1a98c991a9c1ae794e89ec8c634aa7d962556d2473d4b44b542c106f4aa26b12bd264b41b7394b6be13ea148646cb246d76192d13b5ab44132a14193d2856aa716a4ec8eca5a293089d2e7a056d3b8bc8e7a950c79ea95ae20d210d596a3a22edea3d254e107292933b68aec5390227cb1a48bb29c1f521509a2b14284fa9c1f6a61267d3792191ac52a4f480c8494a76d15ab2cff51))))))
(br 138
(br 90
(k 7 11 0x13145cbd0bd98d7c5d9472524c5066295b434fae218b478bcb412a54d4e56ce462a77316d836e533b0bb5e86dacf53a6ce4b3cc5a22be64849cecdb2f6ca306d1a6ce44f53662cc67f5512662a7e345623167a4ec2b6aa8d04fd4ad12b6ab0b13da9a7e5cc4b4ad24d4f5f9db145a539a9d0db741)
(k 8 14 0xc1172b151ccb2daa38a6c04c52b4c1a1a7ca790250d8250d62c72aa2b427d825352ab9a18cf4a55f0c12c6cf436394f58445b050b1ae58845ab583435ed24a394762abf170bad5430cb94ace462cfd49639394fd17bea9a5251322624e1634686b156854e2ec59e849ced5f1274304aa635fa1d24afc5e5aa104fb2d2a508aaa7c8f1cc0f242b6d3e835685690b4ad544ab0c4aa0c4a906c74d8c313e0927f539864da0c4194f73a194354cc31b6504659373b4c6a62a7559f847a949f8dba9a9cb78727e5e8db45c9fdf4ada0a9a27c952f66250d1796dcd8a21646a3c11aa493f524865ba183d8b679246262347f41a9c9691a45d425253f53aecc326ebec9))
(br 132
(k 8 12 0x183211b64998695274ad2529d832ea7174ed4a18649a553254c65a86a524e973d27ea1840a9c5794f3fa8943a08a728258d43a5a7cbd62830d8a56cfc4ac9d6294356d0426d3a56cc44d8a529ca5a7d8a28663a6d5b1daa831d36ad186cd13b4a9431b75398921242a1cc55ad5a69211329da546597653b6cb1da4486b6b19174eea741029d2a9b2424a9ae2bcb7a7ea7c4b2ea74b06dd8c25536242c565d4e975115aa099a5e9414fc9f12a9ba5d0e7ac92a25158a4c51d1492e5ab510952f6c25083594e50d1642c55d85ca348e8ada3495a2b158723)
(br 90
(k 8 12 0xa950c3154e5fca94d87b20d774b2ca27eda32cbb9589f2a5933f0875a55221cb4b24b6a645d90e20d329fa5cc42a23fcad3f548baad2a91432a53618a7b5dcae9741087264d54fa72294d525450c832ec938ea7e7e68d54b285d9276711d49a7e9630c4995121c9941a7e8e2a425682a1a8ec3272256821327b20e96bb14b51e425492a9b95cb427d2b968990c3b3aa4499869f13f3f0cf265524fa972b8e89f2574b6a8c527ea921c30d8a95a0d14264c94a843a6c4990624e97511558ea5661d0d3e0a2a653621d135d8cb2ed2624c95a8a8d10ec9b4c7461a86438c317661b3c9995d05533d)
(br 150
(br 80
(k 7 10 0x64d949da96b493b4d077afa9ac7062526c1326ca30c2951a93a6c84504a598e4dd96be09552a8b414c84a8b24d9cc4a936c3a6cac5399e1cd3e1bd864e48592162d354a08da6b0d92cd0fe6284ad21a6d151a315320bba5a4c85a86379368b0e64998a26e869f31d4aad)
(k 8 14 0x9b13e20d52cb2a2a715159eaa9d334b089db494b51e4213e2a5364c984a0a8f7f5a656c511e20d4e107434f8a927d9612b1312aa4d0d36ad0a554821c596f34d52c7572276a694d61a943f88723932bb1733983fa968649a7d8a2ed6929b395688b2cf5f29a32d9a14abb3255a8315a2b4af99f1d528b98a5b3b169a932a2aa8c12b68a27ccd18a4f99ead05698b45afa96ca20d5f6487324cc3a6d3c4a8ad29ac5498a52e4c561d1e4229c4f89f6594e5e69a54582a50afd3596cd08baf8a926e86ad28e14b6550453936812822eca726eca95af8954c8a52e6811b630d9b85187211764d95f61a569ac59586ba8a59e9a35c9b60a94648c3a6b34af87927c89a868b528a55054d4aab6928d))
(k 8 14 0x52b0c2bd2a2567ab90a5a184fcf5727f0c327e5663a6c9f84adb75330e9a274a927e13adbaacec1a5c3b6d4ba6cae8ac51366599a30e8ea1959526d250c50d3e2ecaf40b15491aa5954a59d9622e9f32cafd958b51a5818a87b2d442eecf5f2d231ca8aa6be4ccae7e21c54cc32a3131368754d7c2d2a1aa6a9af862a7ca94c8afaa2a567d2e622b4a509b56b1ca1a7cb4aa43172615e53a0462aa6a32ba095357ca9a94afd64cd0bb6dd0429cc326d3b3114e6b98214ec727e631daa94b136a8aa73f155ca8ad2a262936a7a9cc4528bb29d4b9da634115aac943a58a5aa4be4c45da96316d32bb3829ea74b14e57a04528872976962aa6a31d15261b369a504cd1864d8a514ed53350618e54a9418f6354d4ed5152cda5d4452856a55716a856dc6d2aa841ab4a6a569ba5d0e7ac9)))))))
(br 130
(br 100
(br 77
(k 8 11 0x4045b1429da5a7f2446583cab55e1fcad3065a418af16339a9c842ed6a54e762d65a2c491a486ba441f57667b2c851061a99f2d90a5415a42b06d2314bb276a74893b2bd6a4ecb4923491125d94358ce62e16a96a5253a0c44976c390a7c2bca19e9439d85acf44f59ead9c84954f53202628a72d92529d22af122a19f8af28430e9e53e4b2d908cf29c678a1da5067f25212ab1b391e50c8491a4aa49697613f5396c2ed42b38a8dae934b1422b69297898ad21427aa72ee972d2850619ea1125a8867a86734922a53ceea6c7)
(br 101
(k 8 13 0x11d2a29f17b8e962d358c2ad0a548ad2f467a74a93f92314ad30c3b3942a990d244196714234d8a546fe67d864234cb4b6cc52c669c9459da74fa387f2baa3da457ec2b395f13e61aa4d3a7c869a12ab10bb2c6ce50aa46dace588b1d453e7f0c3af8d7276a369a4cb45d89d409150b5438febb4a8a48874ab4ebe2d4284fedba8851c20cc1b2a2aa15e93b818c8b10fe9d254a10bbad8b1a3aa252d434912150c6553391a634ca895134aa46de34fe2935109f809495884ed9d49a8aa6d22a2db0838baa4bd5acf4454b5bf915546d29e85263262af6ca544c513d549b4a49a2526467f4f854d2562151afa9ea73b)
(br 97
(k 6 12 0x13a50d4a588b142d252d14f50e5ac508363a42286699689fca5214b458a43494295ead12e4f41be929d2ed0650c892edb6224bb4f92a2c4e21b4914858a2ac379ec3d97c4b52180a0d52a1)
(br 93
(k 7 11 0xa927eba5ed2434cb4aa50a24285579195ecfc2d6be1fea2575533b0b2c85699fa7a4fc3f8a9b4c049ed4494af67652d29125a38bda5c865a2a33f484a3ddc4864b612274b57b148aa4231d2180841c04fe2449ea728348d522449f92d909cc90c8d8aa123216b3f0c7a4a7f4b898509853d0c29e9fc5a87d2849fc4e72a9418c54ec1a4bd3eaaa20d42c7142a597f9da7e46a7)
(br 85
(k 8 14 0x4865a9506944af44a4b19fb449c8b3a4aa4c8492a92699697a4b43fd248e97b2942ab44a49d5e9a22f55a214af0a69867f733993952c1867e29e7a692524a4fa4e53fc7a7d73419294f44f69ec729e9da7a9f91c649f87f3449fa9e7652490a54d1699650d15a92210d8e712966393e689fc96dcd062428bac45269e90a9cd191d4457a760da4ea7b0148d42a929e9693d5083ea14a15689d2b43ea9d7a35cd10dba7a7ea70acce52d4f54e4b5394f55a4553d5ed949c9a28bddcd217a91b44428bd344fe5aab49697aa78e98f25a2d4e34756c1b55a6b08ad255a4eda27f2a2489a2568569833b4b602214318fead94a244ed2d3055a9d1a236c9db469e0873b169a4af42d676d1a38bd2867ea74f84753ed127a4e53d9dc5c123498ecfd6343)
(br 105
(k 7 10 0x4a5210a590cb41a6d229f2d9084b603692cb21a48429cea6ad04ab45624855a0daa4ab50a45c8b9536918a2c458d3d4956c865a14b1514a54b149d5ea5c4a5215e8690b19fa43195489907b474b19f923a19aca4a5292d1da2272692a66a8d28c9b4b50b29ae7e6299e94c855aaf)
(k 8 13 0x68aa490a5a68a949caca358e62f48510a899b46b1ced290ab4316a624626a10d654d064051956b1c10aa99d838d0c9d90a44c655a244a9294a59a43fad250e5290cb58a4ed472872d286ad0a9c847f41aa45492d4f68644ca42a52196b15429f17a5085ac645ab146388f2644631aa69e53ca4aca6ae1e761aab2ac33baf89eaf4a127eaf8b0d7c57e3269b2cec25a593d93d4744b31d3d2e284a8b149ca7aa9139509ec9e9519d94ea613d2b4d21fd7a0867f244d69725a4b6be4b8912f49dad4a6276a91a2bd318cd524a4cb4586bf3b2196e864e53d50c9ca426693d92af41fea22029e9a47f548b8ab6872d2423692238834af4fe485014a53d54a8506a7)))))))
(br 104
(br 157
(br 163
(k 8 15 0x45c4be2c65d7c2f2b6c66961229f4b8a92d42a4b5b4d9d9b2c557830ab4f8a91b4afd1562162976a851562970b19a952abbf8589196aa5c4f8a958aac17b5553c9adfd6b4b8bd5fc6d55854a6ab1356bfb31765fca945d6257dab93b48588b13567e2028f20253d1e331bf275f202538d53896964cd52026ad7db61b5169712616561809452329aa443dad54e58aad1ab30bb4f84bacd62166972a2b56a84641b5179b59a5d4b57d1a525bb59ed3630936a93eaf8c59626a8d52c563b486a96222f377b58d1a97122405825496a6a854da5635f598894046696aa7101454b5b385ea4453ad4a6254a750a7c2855a5e975669525aac55743)
(br 168
(k 8 15 0x156c7126b55b463913465225aa5216ac5b6a3419753c18ab53b34488cbc1d8c4699a5b48d33459cfc18ecd53d3d3e11962a9cc8a935d09950d4ecd48d5411948a354e12252952c52bcb54982da46dfc4faa6237133f4988d4fd4f7327e18a46a4c46a9efe97149ae9615275657452b354f5f5987f2d5960b39fa9c27f4d57682392861673f5388d1225ad05265355c04918fe48c9fe0d56d7292558a93556d26a526da8dbf8c68993134da2824cd5b6c656a5558e8d0a295301a6adb692e6ab101b996218e5adccab49d2e7e292b13545a98e9aa341238d31eaaa4d76bebb)
(br 148
(k 8 14 0x2b435e2a54ac4668a1a476960949455229f2824fb6c91a86ab15d6cd66526d6404308cb46c4c66d6655d0ece574db286abd59fcc392e2a4b122a586d34355855d9d978317f58d67a28568c748d7eea11b5fae82ac4fa2b5550ecf695d53f1554698b4fac75dc1857eeab4ab455b1657ebb01d5a4c236ba1634908d335673f1575d809413348094324d4a8d488bfacd87048deeff23066a456680a86ab4f8db48ca1aad5aa72825e85aacd3e5756b9185696b410c12d51abd11a8a87d5496ab1af956bb)
(br 138
(k 8 14 0x5a543062a66f2b4d544c855ab6d25a58b4d0a71425aaec169b9aeecf63a293f183bf983b6d9eaa0f6ab2ce5b7566fc2d6cebbb4a7c05b49dcece1af6d9fb569b190f609329d7a53284b697abb4f85ea7c9925c5097a8515a50b1daa2b479284499bc5a566972d247aad622b5ab31c5892256a9c638c72d27f58aeebe2f4ad2feb696d2b4bdb4abebb0b4ac4bb59b5e6a0936ad6627cb155d9c53d7e87492d6b1a864fc5a901b4d4ca9b1d8a14a5a955539775fae9492aaa996931e935f091b4d0d5b41)
(k 8 13 0x9fa9e335513f53d645ad66a1989567064fd4f4d0c194f7b30653a459b812aa2b454eda8d929a12c44fa4b4d091214c5a695b415489109fa9c2a67ebbb6d056b6919a5a56a5a58aaf952089246d254ad6835d143b398114ca1efd26244a92d41228d2a566a1b34ad538a929a852d4bf9576d28258d7d7623417626a451b610bdd567e2cc23c9f469565aaec6a9622353e5aa4ecf192f6156bb24ece29ebe2ad7da1d671a0d24ca34cd0b149ad4609622d8b5498a4dfd4e2d56d5daa6f345)))))
(br 154
(br 164
(k 7 16 0x14354cb48c74f9ae5dd9c58a2c51d3ea9d3433f0242976a6ada12673184952d3412e250a7cbdd4cfe6395b1435348ab40b69fbd9532b6a9a7d2213f7b2a691deaf423562a9054e2ac722a9153b3458aa615a5dd7e522c4bb1962a576b99a6a9dfeb74514754854a7c55aa64fd14bc966b88c7246aaa3a9d9b51)
(br 94
(k 7 11 0x14f4733c5395b5dcd22e6a1a8f5d2875b4fc54b4b145aa8a2b6a3d14a2ad6d2b12a6a58612aaa28d2b133c27d76c5ad8c52c4184c52c70369a3c845daee51490a145fc50e24d2469215153ec128a5fcbf9a6ee48545468bb226934fa473a2ff5b11a4f9633f1222455a6bd0f1f29)
(br 87
(k 7 11 0x912967b16aaa92955522a50bba08f6ab132498936284ca55769f1265d8b8aab51b99532525a6c2aad1d9646521b687b54c3152612a9128f215a5769fae9f467855a7c67d2d76aa89fa3d34aa8b114f4516253b2e8ecd054d4d4ba0929528c524d3ead)
(k 8 14 0x5545567e4fd624649123d3ebb0bb468a28a95aab682cf176568c5ada86169adaa6ada0c54598589f6e22469f5747d2fe8d5daab512f2ac8ba15359d1cc52c59a2822ce334723315568a2945558915657524663a7e31a8d4fd15775b19a33466de5320bb3e99b7154971336b3512825dd5f1455d9575b8cc56e6a12aa52aee555625dcb16354d22a2e74550d044991651562bb0ad1627d296f231b455090661c83143231f4a549a7c2b59e5d95dced56b6564adc5419b5158a7d55a98931269f142528fa5d921aab3c66979163675d8b1aad46961214294560ca4a29452d6db192ba2cf292f3414668aa904cd85662a569b3894a32b55a6ee2a6b32d367b6eac5492a528b4d04429632156a9a242b166e068ecb))))
(br 148
(br 164
(br 84
(k 7 11 0xbb4699f4517659c8456e8a2acfecb1dc23490a0d6622467a955e2b649a7ccf569bc2b51a5d926246a7246bb24d3e23a8d558b352b1cbf88b225965791d27cee1266727d4a2ad231258e9dc9346ac45d9434f9232cc7733c5da426db68cf0bb3e91e9f506ba14ab323c45947a8db51a23490a7d5a85)
(k 8 13 0x15e599bcb131ca297bb096263db46599e63d745fe8a23a58924da1fc38d14c2bd0cf3798ea096d5886f31c9f0933f9a6b130ab4236461628d23a6ba94ad698599768d058926775694a2941dd62adbe88d12646ac6ced336c8428463a654e132c75897ba183da243b890a8a97448891554b9dd32b1698b317a8918e448ab32d32b106d486c251491c856263a9d1acd0a15682354e9f1b434d5f5685b4fc56f65b4ad11acd6387f34c668309fcd35687f34d76b12b259e86336a29f2024f8d232eea2b4bb0c8cb11ebb30aa28da28ae8bbb6a355190a144748d27d7a33d5e1671d12334e425da342fea746b34a1aeaae95d5d642bdb085295a166935e9768d504546ba579765ea7d0a62499214ad33433e46285775f0ab2ed1a4f99a8ed458e91))
(k 8 13 0x1624999e2ac2c4c293b3d0c429435894334c932eec33f0ab5a6deac96d2df255992556d2634c498cd44a35065fccf59d5b2b7912b66795b5d8b359d276da29636145ee26b6e3424ccf5a8cf48dd55919e10a48ab72211acfb6d16862bac1093aeab641a4469c8429d82b6da4ba8cf5b4af2b755bd853b06d343049b4cee4851a306d33f226ad89f29c40ab755126a1db58220489a3491a455a34cbb176a1a7c3f9a6b114e89a350b45ceaf448c54acca1a79791a767ad89099f4f2be919a75bce8bd2a56d23224d52ab0aed1458da726c1d7c52ad20559ff33670feb346b4c2acafb3850a7d0636c50a7d2653d610ab3795eb519e469fd6959eae8e166b528a6096a51552ad142aa84695b4f5994f69c84aa9a6b1955add7682cb))
(br 145
(k 4 8 0xad8b133cb69195154e2c55773526a343)
(br 146
(k 8 15 0x658cbb8d44b8a936f0a9b49215a6de34c152a52456662858b155e50dcc58942cba8d4c45c2c5a75362921306aa1774d2b254ab5420adb8ac6a11835565a935b2326295256563579210a959ad596a4d1c469a662919afaa62ccc55a919608b4d355d5485db142ed8355ad85db1ea9db4a9d74244a95998a12369235774d0c55a9531da88536a37318a890a3b36a2a9509411a6629534d15266a82152b3a69695858a2d3735d963511562c55347579475e866952a8ac454ab6a8aee933f)
(k 8 14 0x95234626cea934c626d2c5155c98ea5348ee56cf5f16162aaa59d4c2357610abbb982a5776715fb3dcd261224f9161a48566a343362ea959849aac24ebeb169d24419a659a8ab08ab2cc66b4c4faa44fb169a34eb2af12624d561aa16d469ccd358d7c5e9aa499a7595dd6c11a54accc52ee9a264b6aa63a28a5351abb5086258a5dd34539776b54c588bbb0e3d5e0b18edad5f17d3372ab6e0c1331d58b4e935114e629520b169d5462d855e34c53ab2b0b146994e5898b815e842aec5d962932cc599761675f2a562d3a4d1c14959ab4aca9355a986ac75551558eac4b4a96bb1625da9aa12bc2c69ecba8834eaaaf2aa2acb354cd3a7b2ca9d268e15ab68ad50aaacb09f93e27d7f3484fd55228d2db695ddcc535425b6ab53176126ad58b4eb741))))))
(br 98
(br 144
(br 159
(k 7 11 0x2655f584465224c9534d29a554bbb68c1152958ed445dd6cac89f9485a95a4fa244fca58222459d6d8eca5636509b13ebb3984a5228d0bb406b24bab5262b36561a84589421129f2c29aa96bb26d8227cb12e72529e32554c346458a248eaa52aaf2ce2bc468ee93252adb0c51c9548acd6251d520b635c774bb0d42bd)
(br 160
(k 8 14 0x58952b302b4ee9b25da613f6d564b68f6b112a9b18e6994754a956661d3cac89b2ccd313ea50d56793e5689ba3aa453a4a546dab1a78548ccaab4c8cd2d5315a5dd6ee617656d6452ef294db456eba56a444a6da2ccad48ac6ca9325236c9fac9558e8ad5b52d4a54a2951917d324a4aac74a39ae448d394a9562176931a651ea69b30c2a69ba39764fa9552cb092aa566a5947556a6af1966d8a55645653f4f182528db48a346da2e466964bab4568ee2329146dcd265654d19625d26ada98d754c466aa468a956d6d86a1)
(k 8 12 0x54aca284a9b7d3c6b93e31c9fa78a15d8679b74f0fe2a57767698bb22559202992ca8e95a6393f4f0bca26caa6d9d274b2a2ac8a918d6d93e931524f94a5651a67acef216958a245ea644a982a92be5e696c184aaa4c169a4c549364f8995651a57ed2b3b395f25c529520c693b38a96db4cac936668d55dc9b5496958ace9e59c54b2caf2f4b08d3162a92f6ce4fa4c5896732cbd3f84dacf2d60ace53470cbaa8c08a1acd5432daf51a99550cbb3d46962a627d769331a5ceaa13254d429f30eb2cb069ac577b9891264a9a985da4cd3a5af6b62c427d5aa9a845859a093a5a7cb1c0b2c4f9632d0d3245625095b54af68f35)))
(br 148
(k 8 14 0x544c3abf650732cd2e9f0f64fd1d430a7a8769544915494253ca3b4f462848ea5a81286e0ab3852f6c22caa78c1aae1d5f4f58f670979d94f4eec25044faca27b6354ced8e2449d96351d3b48aa57b5d0adaf5221229f0c34fb34b0ad54226c932ccdb15559a8ea1b0e50d5b918a3accada8e934ba7d82024d2350a7e7656ea37f0d3bb8974fd1d522a2d72a355049af4b36989f2cd2f4758cd4304c746967c182c6d3012d347598126915aa7c12e934fb042449f31d26b1b28c750cc350858aa44ba7d5e2c447547b4aa57b3f)
(br 140
(br 154
(k 7 12 0xc113ea15345daba56446aecd7256ceb0cfcaf94e6bd0c50d5a50d4b5fc2f686a5d559f6f0b7a86b22a4b1b482be9741aecf411a2d25aa3d769f498bb554ac92661a7d962c35d5ed6c33596166cd04fa4cb353997699d8bd0dba093e9316fa0acf0347)
(k 8 15 0x5fd4e5670e113399669f4b89130e4bd67460913fa8eb316a4c9652b49948a9cacaca0ad50932cd304539664ca46aa9fc689f18d8e5cc555675fb0cec284a92c2b51265d522548ee5851eb3054da4d1c5565586e6a5a7c2357faaa9ab294b9eb1e776714391d744893a5688d16ebea69475045ddcd422c37351d415797a2a24ba7c5098ea717359d1a27cb55a6025cea2bb13e9b142177734f9cc5a85a98f5f8a827d228d536a260e8e29a5eda414e914f97a8d2d83069fb4c4d2e931674692a5385893e9114f7b2d4aaa9b698094d24c4fd8414f69b9aed55a88b3ad68d14f69a3ace773f))
(k 8 13 0x14d182162c12d4f3652bc529625095ea91530e29facad21fc914c91754c59a5c52abe9ba885a746812b2952d35d1664c8dbb4abb872b2b493297a686d8b559b346dd7466abb590b509b4e96b5d59da4aeaa64b3b08108d5da64a93f85693a8134627eeea9b485954d2a49949d2d8e1e4a1aee9d304bbaa45488989b49aa499a5b1ebb2d14a4b92a4896a13a2769b510f21e5962be7f69548c7969634b430a9948d445d89948d74a8e7c4cad45d8d227424d3e5d95a916d85acfc1a5224e9965ad4d676914b27e9f2c6d2a99d9852875d31aac952ad97319657da6a61522a55f699fc94a9a7e556ba1ae5ddcc96da5792bb551776da88bf977592d33f576cb3b13e564a956847a3576494a3db4b7a96add6424d8ea565943968a51474f9a4bcaa55e264a915a2b4db4ea5b5950cd58341))))
(br 106
(br 144
(k 8 12 0x50d643c8a716224d3657acd76a9a394705dacd2a50d4419a59b4e8e254a1a8ac6932d15a57851d66af3a8ad1825aacd260838ca84ad0fa9b11ab317a4d9194954959d1d4e1655aa6c4d8b4d5469d268e49549a8acd622929b202588835e9551f52657ab455506a71265e95f149a3aa6d2264c12a51ab35dcfc50859a855a13252552555255267eb30b328eaf54ab5762cc8cb04a48d659aa459a854e2932d0d3a4a8a48ab56341)
(br 96
(k 7 12 0xa72bc2be9bae85a9b459ebea1979aaadb5d11a176a3aa28d4ca568a1692c5675f12eafa6e4b3b051e2ab39d84699a2cd4263ceece51c498b353959c19598a85552eb3a38af8bbb9acea33b9fc642daaed56762ed4735ca88a99fa9e4b41)
(k 8 13 0xd316359d449f89fa4abc5a85996b515093f57c94284469b42a349292a14688938a8f45598292854cd149fa92a5d442c48529d675f5d84ca7c49ad2575122a3454cacd6b3b13f5489fa92c70b1b685095f3f40ad45d8b353aa6a257d476682ed6235cad2c5514e9533d50e4628e2662ab3202a194759a9c5995fb48a15e8b12858e30e589433da2859942176b358b1ea251d51548a1a9c538a7a8a8eb366d242c56651d9a5a5452a576202b309f59a85b6166b116649a853d63d9c2cd9a5a89f2cc16b0150566990c7a4a82b112653a862a162468b1b4ace8e14293326556be29c5a98eb4aeee6b3a8cfe7719)))
(br 102
(br 83
(br 85
(k 7 12 0x6393b4fd670114258ab24cc8429ec72f494a7e4613e3da8499418a3a8567190c63486b429214fd6228b3f4a44fa8e9fc842d87135885164f719508b128646091ce5294853f8ca849941a344f92113baac8c9da7eb35889f09138c944fab5821292353f2313e468f690a0cb0aaa9da7eb350cd44c94218da3cd450cfd3e4ecc116fa4ac4244d626a5b0e26b46a856627e4e51ab108d3688da2a857b43)
(br 89
(k 8 15 0x29490a92419b667a86710f61ec9f0da5715e8f2d9494b8b55146d41a349d89da94e225ca996cb0d242d8e28546a4428a8352a8627ea4d144eea6216925b149a2a0d1a1a47b2460b24590b0128a832b29ca5291afa34a3a533590a845084bc84e24fca29459f945a4c043dad7210ae97075246532346ac424a71589354fb045089092253539a282d34c051a1ac4b64a31d352028da496c94c8d9e25c4b84ba473944d2491a3a54e0248c9562a917a51cb6918db2f4b592eb11069f3b89d9b4cf27c4f885a4a446daa451d01a48488f65b20db65e857244854fa84b592e2a33991ac51b19)
(k 7 9 0x1b491a1ab45e95a99202a189f406260d24fc64809c48d41a844042f4a1a7ca6262729dc6529a18a4d0c526a72125a50c049697a5fd432941aa44a5b6319494eebe2774954696399551524fa84a886354a4a0c6a99dc042a67251e6b21a9890a2ca91529f0c718ea19c95a2434f4fca646cb)))
(br 86
(k 8 14 0x14942cb59e215568f14967986890ab94859ca4949b6929109fca50a16d94d165ac10912b9212149d378a4a44ee2cd5654c854b48b9dd2eb114910230c6334e93390ab38cee0222491226b6a7ec119e2d65aa493f03b9b52358d2566d394d0c19f3919e2453b296084e922b325c909c56335166579564c89d33c90b2caf2524a512678b331cafce6024a533496184299e2436f33ceeb306b559154592e4051538b1d620da89454252833098230d1301090a26021b521a398d3f1911e4590e4e52d6186315334996832428b30d3e287011454851d359668f21ca2a42af6784851648b0cc1883a3a9eada7c3b98e9d12d1d5861875b1b4b6c853e892864751e4393557b3e52a9)
(br 80
(br 84
(k 7 11 0xa8d252124244a440891c8d2799c94396867d14a5d346d96a63cb53b8989730ca3a86cf0cf37aad664b52525a929a47718e618894fd4c4893f23e428d41c042b696d14bad25861dc55a35062aca196750e8a31c35a4c0444a0c92a0244a45660c2469ac515069d08d418834fa259729)
(br 70
(k 8 11 0x59a7e2ce4329055b1e32244a8b1e529d2422a33951c38a4b2148b3c28ad759855ce58e2cc0b339599b445b1e3214959ce642b11564ed3910b4954d66287398b855d549da9b190b159d7c2c5662ae771513b19f396d8db2ce7f8d36855986db056556cf57e731727e67955a3ace8a22ec30ee4593a1b459214d6b348828b3958b2c5899ec30a295d47588d667acc9f93fa4892abcacb05135108f9c8ab292b39fc664301)
(k 8 13 0x2465ab2cb32aa2ce4b2133c9d0c71ed56525861572915d4716a554f89fa42579669f0b3348b31caacd630c5798659a7c30d7a2cc554fca430d7a4fc55120d659aac658eebd4e88727c8b12180b0cab2cc5e89722d8e5bd66395889cc845254780880a2c89a8e7b48acd9f190c350d5610e7952841966a1aacd630cab272c117b194e8598d72aa99a8c842ac8b639475e96719588ab0c745b0d250819c845ce4b224692a6b1926b2148acd9e71)))
(br 89
(br 88
(k 8 14 0x14754e9296a5c91122514e343035ecb394852db799e4e545485961225b6c34942a344b53ba2877276cba492d17d514db4925a9dd0e72a91a64692d5493919f451a691085a2923290a3a5c3ba45a625d1a54c86928912e638a948a0248442a46a252501129525730f6d32a4ee4ba4521b79011a654a729aa459e2355363427c4fb2e724b55227e932112e4695291a3c944f99e5bcee4fd210f24b95124a914051a4fd245a57d3f28f3b242cb2de545012476351ec24d55f404afdbccf5445f4db479c8915bd4742d273224b4719e246de770d6a3a14a3cecf719)
(k 8 13 0x9727c50d5635a3450ca48ae8d67a9463a7428b4930d2e4e812e36a34af474f92128a4fe43494e42d68f4319e48549a3a354a890a5b799e0a66b22469934d22872911919e8d94d250a1b68d27c3d0d2710692151b479da44484516ba909c423553a3a149da449da5a15c914f82152e8d559ae0212594a029708d12f19a3a7d12233471479da453ac1037a26922a33951caf8c80cf3eb0a6da494357ce43b95f3f292a29255a8cf2d6872d023d5652a368f3b8088b234469f4559ac145a1c04639253ba469257b3c4058e9d27e4fedaa18c18c93f928912024897525a4a2652a9))
(k 8 16 0x2b67708958af49d885489322344f894a8f491c57b1912991c944fa868f58aac5593a6989dc5d2106b20c1e46d3593a5f27d562755e812722ae42b1468b3d34b7d3c41a8a5ad1c1b5065793a153ade25514f86f5152145ce45146998749ad89f22c83a7ca53b548204d68d0b596a762428d35aa454a7422ede22c9fad8c7484d62a42a48d63ca44f953213eac64a0559ad1aa91564f95275152304a9a2a74389479089f09d4593f55a4ac63234c4053e8d15e4e9214fc64ad89f41921458d60de9f3e88b58890a7c8b09f2be8a2c6426b1234f95e7d94aa512cb)))))
(br 159
(k 8 14 0x23491156a7152ad122568ab53c94aaa9e5cd991678d11b9d5764a2ceb229cb088db6a86b394894a345155915990db51a69095589569b1434da9c1396db4ece5b5662bf715a539a1ab52765077564aca8a6d254428de548b5a8d7449a8e2bf455d85dd14a397626d266d4296b6d1364b9569d5995546455acca90da5a9575d1569d538469369f09b4faa4af894a326db689f515528f2ceb9854d366d2a6dab356cec5655fb3ad6516e6514a1d66ca28a8d11aab4e854ae3452a759136a1d955aa11438e8bb1c51a2a2bb5091d539471664a5598c84bca686932955aaf)
(br 157
(k 8 14 0x54d9d43294548a9a294a254a91664a9537b0a554e8472166509b45468aa9348ab2cca14c8acada34922b314b9ca5aa1c4a34569ab51d661676d2a42b7322952b43b3851e86b3aea7cb692257ee65b4a2dcd662b4b3a18ad57d434a81b56622d428d14336ab4508792b53e95bd8a1acebb650167474b85095b6755ce449d168628a9516a2ae735d0ab256869da894357545495531709354849dfd3624cad15528aa149b2db62ce9f0ad19936b10ad9ca4ab495d2a68a2c543173aed452217f37ac5369329d6753)
(br 150
(k 7 11 0x52c46d0c54943598a5509fc27c949844594a8d54d14568ada18bb90aad2ce8f690ad948ad57cafaa68a0bbb3e8aadb48a2aa696594b6a869fa3dc459d74bcae65e4a167973538992a411adb5969e286ce93a58af9a74f16959abe2cca2ad2b169d9e8f212be30d67a29630a72854a4da4e96c7)
(k 8 14 0x8b508a131f0210adb186c7b289f1a661b2c54a42aeb1eb634cdba38b395f5a6e2ada1ca42aa35967210d26d152a88af9a4afaa78fa2ab35d468db2d42d69655b1c0d28d2d48e559b46995649489ceaa4a9abe6994755d753a21c909ac4686d3986da9acd5a1534f8a9a7eba8d15359ab4358aca8b535984dacc1374359ad4a193653a56ba14359d4cb38b52ac95a1c5c516be2cc918cc855a93b286d28ab32be52ab3212be2ad5f61a962554b6d85451f59a9d94126b32a6a68b83fd44a9aa4a5b2db636d1755a7452979a2ab22be54d9c2a6bf53c08349b415fa9d6d67a2ab321b2ab542286a5ab4a1d755f39)))))))))
(br 132
(br 100
(br 94
(k 8 10 0x1431a32916359633390afad3536d94f50cb7d4ecf310d3b39439d89da5267d859b4d0d4d3c699574359da229cd12ca4a68e4a4dba1b16c31d18e6595f5d846a9c18d4ecba989f0c7aeaecab9186dce547234afaa49fc650647448ce436d67b2a9a15ecfa9cc5a725165699439893f1a7215093f4c521488ab4ac9114e0a762b2ea62cf5d2bb6533caeaeda721a58ada9665850a369e1f53128498d76cad309fa8531539a62b4b92563193ea755d0ed33d)
(br 87
(k 7 11 0xd54742b63a8ada45ca445d8b14c5362349b5391d4955a2359b2123a18a9192862c769623a6d5891d29a56c9642d10a7918da5856719a6ad345699a5051962cf48cc964227a2ba429a63ac523a6894ed548aa45093a62892a75564d856942c350cb10da48a74c5ad8689374316262c8cd622e90c8d769f)
(br 157
(k 7 12 0x3349ea944958a345627331c298a1314e69f08a96ebe169aed7c14baf3f93d48d4ca625caea9ea396cc6a707f22e916289ea444fda50a31468d7c5a5422456968dcce635646bb14e5692a9299a4964628f172be6397231d5a68d745c89f2c54e8b8a763b3686ab048aa54e1fccf8b8a76384a9aac7a1a6c62ac6254c5546a631427495689fc9192a7acb)
(br 101
(k 8 13 0x484951fca9a7c4f890d06a65b152d316750565a9d2ca98dba7853d4e7e9e9314ac4fda4678cfa68a9d34c59fa7b2156829ea62b54d9fa7b211529152c94538a915248a9cc65a491b18d32a669d2e7a2a44d9634fa142fa5234d55a8a468206348d4cc39f854906a0a7e2ec852a67b211b42549f5d84ab154e91528c50d6609533f504a79699fca43fa9669cf55a26c4e69620ea652c5492b3d959a27f1a2549b4a889562936914ec744e69e56c48a54a8b6cd1a986d1534a8954d89d8c8c362a467f15)
(k 7 13 0x1219fa56ab0909862bf254551ea511e29686ab275b64852ab906d4b93a137214a9634fb141a654c84c731a056d6d86a9d0642614a1a7ed2c59e84d957435ed6917b4fcfc4daa6618ad3349541b1cd18a93f454be8ada69535367f25b98468fa30d8e4fc844fe9a9ea544953f4849f242959eb144398631ce2255a634e9a34e7acd2a62829f9fc56caa1)))))
(br 102
(br 99
(k 7 9 0x4f42f672a1d7ca18bd9e8d1264bd9cd34565429e8bd2853da1943162c3adcd429ca8a7aaba1858ab5673b0ab6584fcd54213950aac50a2d9e628554c5adcd4bd0aad6c53d0e6aa10cb29d5659cee5323)
(br 144
(k 7 11 0x2955e2b5422859e23456a4aa1092a5d423455f5558cd45097a2f458a852e2555b578b1162b2a84cbaacf4af82cd62d5aa8d529e9a2cc61a8ec5142cf9a85797a2c597350c36794f4d9ec642c66a2c67a5ccb329aa72c45999f3515b9a8a733e9b3d8c8a517aa71622c67ad3a5aac5559e2cc61abccb13ea1628aad6e5323)
(k 8 14 0xcf558cf4795916657d36ab391722859e35d4715e50d558b350bd5951e28765aaca41862857a4cd36722f42ce8ea70a1a3b3c50b166a50c29ea7a1aac29cea51f261574729e86b39dc645993e0eaa9acd9e4a41a25ece49aa7e52ab538b330c61d0d3b62c8c50d4e5e87320d4258c83658951623ab6c468a75ea0c2345097a9f5384fcd563435584f973012929fa84d1142bd08930676d52aaa4a862f549a3943acac4608ad2349758cd5661425c4508bd2e8a1b29976f58cd4aacf450aab296988913e4d566a70b128566cf0b19ab1646287292e219e62a3ebe2846d8a159ac42c702c5aacd453566166afaf4659674d9c8a727c39b2c51e86ab14e0ad8ad259e455552ae8eb39d833d7aa118a67b044ed662be862ccd3b8ac66b192764ed4d14eb6aab359493562c8ef66d)))
(br 106
(br 105
(k 8 13 0x909224c94a4a91d5483b9f4a516252a56ca931431c52247450d258ea452a24b4747552af23a2556d162a2c968ebd16d9a858c745d96291a6285a48a3a5d7a1f452d19a3b144d9258e922b1046aa6420c68348aeca9cc498d054357ae456e424051705d98b3550492a834790aa4a3a02955782c4ef1728e4c6029519ea3912a9a48b10489635b28f256285d92747456cf350b19ad0c8acc57aad26a2b369a082a4bd2aa85a2ac45169321679550cfcd907492f4fe525251766292a20eca5ed53a494912a4bc657b35a39512f441858b3cbd56cc45f69341a78c52c4aea9a2ce5eac55b3148e86b3)
(br 145
(k 7 12 0xada0a349092112a90a5d3e67d9419f4f90ab213a9758d443c8556b7210bd4b91a9562b0c50692594534936898aaad6e6a116598b9a4a1458d66932bc57a822f43aa4d8e2bd175b41831d8a688d659cd5491a24e95a4f8d71fc498d6913cd2cbf95f52e32aa8a5abc93a0c8490a822aa8b496b6524af16693a8a551abb)
(br 75
(k 6 14 0xa18c519c754988aaf506a724a9a88d2244c9b43a9064f947264d239da480aaaa3d15b62b53109d2b677254d562555254d4ca90146d14c74a94f51e42b30a931e8651d669b0f28085ec858ac3)
(br 65
(k 7 11 0x5cce6a7aec59a9c2f4afdcd765cd4f450a74c95b5505cacd1a568c72cd4f410a76fee6a383eaf6be1a3470ad5d9665e95f730b9aeebf49a2c944c9721435c96747538275a2bd0c661abc73595773510e536a331)
(k 8 13 0xb3296bb29a2e662abd5b550cfa6d04aa84997773a69492f6bf2518627f730bd629735f52d761626924236abc4858625566bd568bb06d378b7154fcd44f8931fc49b1d764d9012f48517a4a880a74992548f730fa5e96d673b176316bea38a4d1ca714959c069a2ecc35ceaa13355536825352115fa3ab6bd2e6af2bf4917a12109380d14c75ddce9a524bdafcfe4a1dc52d3a2e6ca851475992161af4618a5aed8215959a6682af28e26c9f60952939a82935fa1a9caaace12aad39aec17aa72da4c255269b151406e61330127cb60b69329cb28a724e03876d94127e1a54d6d85b24d8f22ca4d96cf0151d514aace768d)))))
(br 104
(br 105
(k 8 14 0x474a12549a8659271d12650a355aab23a1258ea4c3e892d163aaf6285f4a4852928d25445d2950a5c15f5a66b158b81de8a9cd6cb3a434f94a4d5ab1057e3a952c66a172a2d7e722e28eac69e47539a99670a494354ed2a2cd563152862ecd75fe6ac5ad95f0bb314d25896d2ceb1a5abe59c5b56369487022ecb1a4cd411291297455d85d92e57d156339a38a1474a2c84a284bae6be49545b489cd3d43c789365ac652bd139a9a9254d26aa8a15552a4865228f2515b9ac84add2c5566a956284b92949ab4579174a4cb49c7562a5)
(k 8 14 0x2b6afaac971564f824d3b3558a54559154f8a124ca733c2855667d351a4ec25e76b30459b5569328659d662ad27350abb9855d1d3b59897166ab49c9562ad28a2eca384fa3576932ce6ac50a72acd24a94324d62122690d2952c4cfb7959115598485499aa3576830a19a54e20d775f24216715234b16da5c4693e29eb15988d49a86aba384f9065589f5792148a4c58d0eb6bd2b6a382ed27356288d24c49d1c95a8e32ea2147544cbaacd4aa9233f49951a1c75574b15b4a4a558854d628d02452146855943455888d2853ebbad846ac653355e824eab3512a5269624b455894b518e83cd644d676b12b617aa14faed8b23))
(k 6 9 0x1664ea7c25d2a15a4ad664ab12874b23a495291475991b1d56b4c2353a2c4a95693b8a82cd2b3b28a48495acac42c56ba2d063236cb150448495a2a824ccc4a1a4a32c6d96765a2ca5a6c5)))))
(br 106
(br 138
(br 160
(br 88
(k 7 10 0x149a1cb424d42ad16a2b54218e96a84b519d7c28526265174d81fd450c2c7568c75153aa1599bc46662628773995fa19361b4c715b5f1d48cd156697286a48794fcee24db624b4914a850752b4fea2a8566d3)
(k 8 13 0x8b2bc1fd6a50a4c5a9425d846942c59f8995c66a9f0c14699250d6a56d434d480a4c9b50b1c5c89d15ead4182c6b9a4a6b19469534fcaf933355a94f4fda646415a7f31e9f4905aa4ca7afcfc8095a2b687532a73550acc15ad32871915a60d95264d525a4827cb553ae4166b9a4d1e5a0854f8a99fc9131d4ec909131d4e42a5a167450feb98ca34a8a86166bb11a2da9ebeb515a5993f5fc64a949153a5e76db276a493517663d26322b6c32ec4b54e56b6c5390a50b1d9216b5313ba9e14a18b357a775d0b1ace33494d5733d17698850a666a2929aa5a8d27ed32a69aa848c89ae34feb49e45089d9e572b4cf56613eb92b496a64a4a5b5f14927ac529253d7c598c953a5f1a2ccb929d0b3b6d88d324a4a6aa1153525933d14e56b6d8f59))
(br 150
(k 8 13 0x14729ca38b551d32b30ad2cd322b5265c54d51c41d0d3e166a15342c57649d3c569934363d9c5c87f5995a2cd3e136d74692e35c4d9669f50a9a2c4d7a195f302668b553458da573671676da3cd4699635989f2c4c1c69815b4509ae59ae6d228458a9b691422e6d2bd2ce686e6afa9ac7a794d2deb18b9b4d1d5fa18a127c5694edb2bea8a86c764d242cd426d8c9ae95da8831d935d526860b163d9c57cc758d269f31)
(br 100
(k 6 12 0x48a8448abc5a6933d060922b38b1a8d7c475225953b691a285a48ad4f5423449f57cc414ac534462a153e28635a5c9f88daf8c5a9a865b538468aeb1551b4dcc1fd8a539a263d7d7628689b1d373b)
(br 105
(k 7 10 0x6d89faa6a159c942b5262b4a15e94f17ba4d1d662e4ad17212ea156af45d8285076f13367a3ace6b1927a214af2844ea7a8e95a775884bab4588b496a9956a4db60ad5884e90ab1b4d24af0b14ea7a09d67932b14f55aa15982646d8c89750ab57b31)
(br 152
(k 5 8 0x9753c9f0a150eb2276b326ece5be7ed713f5aaec2d55a18ea14feb22ecb330e9f71)
(br 154
(k 7 13 0x2ceb30b1598b330d3a4b937432b33f0b3206e25c89336da226c975889330c9b2be35ce241acd42ad0a75985c94eb32fe93b989b08d284b93faccb88b693b386bd65651264ec9b6bd9e8614f599f8d113661dfc61dc6b69f1a25641fda34d1ae59a345c69ab5b98b5af85cdcc41d655f9f8af0ad2e6bf67316b6bb0932ceceb29692cebd0b95b69260ca2d9f03c3419695945fd83b4ab7c34b8b330ebf47)
(k 8 14 0x18e345425794756d7b670bbafd2416663a844bac6933d17ba489356d7a2e2bd524093b3b471a15f6db8dce9a29cb12eca2ab42eece2b56749162418ea6898ea10bbb8af6bf3f09d5d936132692144d8fe42a34a2ad444cfe67a85660bb5e9fc2cd76b50c5608db5c95a8d18a0fa57da56629a7d2ccad5a8c146a4c6389359a844f8d12e49d17299099569a2735d83355acf2ed6647b98a4b26b31664db5c9f13f1261fc93a1d9d4759e6c5c8a74f84fa7ea7598b315e9f49dccb60ad3bacc9d05b59a4c9b15a2938d2da8553851e8b3f13a26d5a66d25662649d26d82a8a34b2a7e2ce8e2ccc718e9b56a845968a166cda8ad6be31c334a2ac67e51c9ec0466a7a274bd286399b5629f057588a2ac6d6ada4acc2c5669b18a568b9a4d43538b1162428f458d43a39d449a7ea3a7c525a251562ad59b6d2f3b)))))))
(br 90
(k 7 11 0x28a51642b32621669990a4c929454fe42599262874142c93c7abc6393e1a6793356627ab90b39ec66422b5020bb6393e34d1959cf50a1862e62e811369f2824f555504f28cacd5e27a4654e1d536c727c3cacd2765176514b11e5268b8588f293688a0941bcacb453344bcf5673b)
(br 105
(k 8 12 0x4889d92a84bb142971625242668a91568a59554eb0460c9542930af24457a7450b045a6de2bd773f2cab389758d4e622c4952ed470ee4aa864b171229f8989869b25cee2ce2e6a6ae44dab67e8113da3931a583ec64a6b14ad9fa555e2c4af0954c93f4094926522ad49858a5c11ac1359069314d2b6622c4b99e867d4d3f8b9dc2973d4c442d0f3f5785ccf4b14b846b05269519a8150c84b48a2a42bb13d4cacb4750d5e28f3f0cfa2d4c4ca9a12a40d453a60cc44967a51e7e4f4aad1ccfa9c85422c55d2a69d2aa554a14cb041dcda678b4d1cbb9fc84b4a7ea9cf692b3)
(br 100
(k 7 10 0x18c8ca8420d3a25c9e9429da489d9da9c12e3fc841ce4ac1508a13150a9f216988cd306ca13aa1a485698b4713190a055ec30c1538c19d8a590769304344a79f9063148d20e9721578afaa34d13ac510eb920d0abb1ae578bb2bd0a4ed314951d6087f25417d51214a1a4b1d3a9b)
(k 8 14 0x1869512244a74a69224ed142ee922ccbbac8b12859a10f5b59d6b2e75f0589435f59b345994257ab68a29c4f8a7a2accca85dd468a930a713ea8aeccaa8a93b9abc29d8e5d99b49a6857a9ec318656cc35cd9429e66a86922b644e96b9b2d344590a2e55ea4a9630cb34bd1e7a19eb35cca3acb3d5044193614ea3e05673f2ca534a6d16e62b28d4fd8214d2c6e73f4ea4cad94768824cbbb9d35419fabe4a13ed1176578a8d25669927e57962254b14f56697284b384baa355a49551a297b68a59367d5b5251874a8b3126959f8db132acace9227da21269bbe899b6d151ac113d5989f27a4f6a2b346942292b34ba7444d430b950a9db62145388d67a9b4913e33ca7468854b9b49fa92608b128e67d649fd354251d2f4559b367719)))))
(br 98
(br 150
(br 149
(k 8 13 0x165a8895a694d51ce661c845393a23c5ae9aa3a6c9d4095251d4d4fda41d5864f861a06822a49f1864da55922969b5894b50d45296a1b2459d1c4d9964295f2d8bb26e9658d0532b514150d4b588b540867a4a811478eac6d229c9d167a6a043190e9f2543c96a7d0c3d3642a5648950c3a3c845054e4dda44db2ca0ad4a0a7d722421a52a2cee62d9cc59b2c5152ab50fe506da2daa2ad6fa2d55a9f4ca3412b65a5899262214b1b292a54d7e8232c4ad946588d1936527d7767a68c727c4fa6e8632c2168250532081b496485a6aec9b3988d264b12be9b61a843198e4f85ca82a3ac54d2656629459ac53612b4d2836f51d8697)
(br 99
(k 6 9 0x29a27ecea1136b525d630a5b98a6dccb62952e9314f4b9415344caec9b898b5242a1165536429749d2ca69652d6be14ab4a4c5aacecf43)
(br 144
(k 8 13 0xd3264cf2ce6259230c2c587690b16db2433d86b9b2d7cc6af22d779548b3ab6ca33cbb36d670c1498932c55b9b1a77716a09369a04afa855a34d8365186137652eda76b94d1459ca124ebe4b81b57666a84ad2a5a1698b38b29ed4239b42bb0992a576d311ab4a4ee61675ddcc08d36952a15db42d3b5d345353e0a12bcf6a529a9f5d89f4d854b6cb5abec9050b6d93652beb3d35a626436cf36513e296cf4d49d2c479924c8976d858abece284d3163692342354b672964ba7d2615e49b4caf92eb126d8614acf2644951a5ad7c33d024693258b4c92a5d6747)
(k 7 11 0x52d7cc4ced551824ed624ed936511a23cc3a629d64d34499434ed4d59834b0ea116664a353e2863267765474528a56170f4dc69fc588949dd422c49946d142367613f47be8b90ad4990b2053ad32be85a842749f5cb26528e8a2b4c5099254e1e9b6909734e9ea194d51eee50d3bb089728f291734d2874116753da6a1b250b5d))))
(br 80
(k 8 14 0x10b2927e4851b1913e6d8814d89533c27e8d5d92edb2424aac5a6324a52544b9215db6c2eee61dd2e9f398db4aca9a5741242a9cc5862429fc644fe337311a5b11a58b4c639629749c944c8c39288f2869f594b19d8499655dceece50d674958e53642093b98856d9334d4a4b19f89095545d9e081b2a15b7292644944bca59a45caf42ac5a613a2aa8166ca56a2a454cc42a6bf3b0a9c953165aca9dc5c6d9224e8811b6a95691324a9db6e9b3f026e526d13a811329529aa98996525d733989761cae83451592c682988939d89317324d2519355a69132eb4d2b6829f9f8b126c934c58f15)
(br 100
(k 8 13 0x7f4fc43ad44087f4fa7448490da54b4d9214f92129cb48b4cfcd790a6d023faa42be9b2d49d4089d4f8536429b27d53250fe2347f4fc544849096989aa5364553e1769b27c4f9363fab4234952c4ada9c944ac9f93695c752a4fad6ca85042a7f69548a5a7ca62d2a9348b527f219293f4c62aaf1554284692e5b538349fc8525d3e08d214da3fa7d961a20e6b59fdcc429a29fd7d764d93f54c5d96b6313f4f9a254da44699eb18dba9d764b3b)
(br 90
(k 7 11 0x27f2519e4c953311524c6aa2a4cfa5b2c5cabc498c3b48c313f4b5c8c708531e3b69465636528e5a51d9f95f33e8a13fa2c64cb579434fc58a2e59a3345b28669629fd16772904ca7c4ccc46595f1d0579972b948cb4ed524ed33458989d8c732cd367d169632caf04db2d3b54d149fa2e2a59657c7495a356341)
(k 8 14 0x2ec77478b34bca445d5a4a566cf0774892a175a2a04954bac4a98fe103212a536cb04ad34a5a4b4154854d04a2a42995694b51525145a5a2e92ab59e554b48732bf4f90a2aa2cc421e8a2a67e2a683255895552c6951445e8a8123aa96583062e2876927f2194ab4948ee4092a484959286da4329a2ac6ca93282a1a9652e424858650d4b282a5d14d1297211212a64a8a8a94a68b3f58abc2355e1969f2669a1777336c679869134415e4aa4ee66dcfc5cd1a4ba7eb103468abca35b658d064a28263d74a2cfc25c58b1e8b6527eaf949650b24a8ada295f58866a8b87a6a342ccada6aca2cd621ccb34fa5c2cab3589452c4a288f589453134dc7b6d1b67052f0ec4d351a056dcd6b46d16822cc2da4c5d8d1245265995c2d8b32bd652916b48aa25ae8b411134994759a5d3e2835514134456acd1b4558cfe7719)))))
(br 102
(br 150
(br 99
(k 7 10 0x324b0949af861d7e9aa909714e67a2ec614e55b25074b2265ad73192a4d8d4e67d3cc88a1b288ea9d3e29c45b3cb90b154cac9cd24559935daf855aa45399ec9a78ab1578318655861a84ab45c2ecf43)
(br 90
(k 6 8 0x5bd6727c4192a30d524f92908d44952a559d1c6598651ece4fd3c8e9922ce8650cb6a874711d5992b5f4682ccee65c75532b)
(k 8 14 0x5584aaccc9afd245855f54d344293e234a955846aaca527d962545592edb15658d9da614a94cf48ca3c2a67a3e91e692bc2970220eee23d62a111258b2d862158b08ce2d515bd1b4d1a729152a512e54adeb159d1ca6942152ab1522ad1b4d2aa4f8a955b242254ea54196736d552ce9569d2c569424f8afdad4e29c9f29aa165855d455f2be54d36e612a285b6ab0695592f470ad0eea147b3da627c832acbb88f58ab494ade6788b25d62a161d3cb396b5dcb127aad32d861564fd9c92d7cb2abe50e6c464b8d553d44dad660cb58b0c5588b50b3ca7a7858a9aa9a59515e469869a06ce08550c2cd3b8ca45991a2069a197954f65232c60a3a58926e257c5395a50d3d4b90aa5b62c2a196250e9aa9958a7a86a733c5c5635f0b5ac6a7a7ca69345)))
(br 165
(k 7 10 0x2d4c9152698a75ab2caaabc0d653a3556595a7491511925c856d969257d0d572b0cb52457996a955854a86ab52811b6555d0c6d952d3588a9c84b2a92c721659686ab0ad50b4d933d057aa67a0a733e73432d54a16b131654ad3d55d0c6d8d1ac8a99eb4d63451965785551acb13946d94466d6153215b657730af4f6574355865cf4515973927b1d698ad15669a7a95a8427e95a8556af4ed934d)
(br 170
(k 8 16 0x13b292659a24e521215420ea57489474f9211424ad259e2928b2b6cb559864e53f13f50c855e1964fb46528d2cea48a1ced674fcd127f211753068b49ac925196a4b1c9ec86e2b12926782059739559392b72157857d65498e88d56c5794259d9459859a150349948a123294b1a972524e9172e29ca52b35084bb455e56d39a4d1440a4a578af4b93d272b8ab32550c846588559a4562d3063cfd4955a764ed292766d27e1a74d9ec842529eb0d2e4188314b4355b1d4228450c8350aad4ec923a1928ecfee61122bd933f4f42168990885a250256e5250cd358ce6ca2bd1722ea1aac5c51229e7294ace76b5)
(br 175
(k 8 13 0x1573f2722849561d2429d47598a12cd5661b2c65a7e2ce764695d5d69a166ab14959b3ca4b0c750a75999e61a368b2913bb8ab25662a5b4cb0855995349196236925258290d668ab10659434d558a1475620b356d622c5975908555a3a1426d9676558cfe4a484cb059a864a0ee6da8450ace8b652eea49974d9c939534ad92167d1411735a34a11bc8755b2c508a2a86ad24a588972050aa16d84bd0e2e5bd4359d942c4c3ad842a84b3678c1534cb16240ab4a1af633e8ab3b2d2652d3041b1e52928d3a694750d722862acc79fd354225295d341655090b4d90ab455a9e92545252a676c9)
(k 8 16 0x525450af6494955d345e551558ab8e8ab2bcb56485adc521585625651d2b2b1a2c941564facc27e7ea12bcda345222ac488b392a7d0a0b3ae8ad29cb3a4a4453833c6b7513e32ab692a1122d113e6193f0df4950a761666122d9632caf1673b9286594f3d27ea132aa68a27e911561675d6584fcfd5f4509f4ee8ab53a87712b4932c4aa4aa1287770a19292b8914eb9142658a395d6642d5e9f0a15256657b3c51d5b5242f38f143219fdcd06a194714325cd667e3c8b59aac28ea7c859625692c313e68aba2ac2ad96d1061d6ccf6090b49a286595e4fcfd6b2946818f259fd353d2424fd3eaf12a1429f94d245393e50d573b648accec51c59ceec2acc9451d5965a76a4cf4ada7e65859957679d8b330c9718242a34b5b4e92524658d3a4a4521acd156319)))))
(br 104
(k 8 13 0x1a7452569d15148556a509fd7d4e505664ac5d87753cfc891295594a91908a70e6ab58ad465869d155a28a5152165aad4b4908d529a62a56a162b5162d31a74994a4c6495a156911a7454e90b0b194b4d6aaf1a62c4c9b3890a348c91673245662ac7907355ac53a1562ac9daaac56a15664d554a1a6b389159ab4a50a2a3a52d5562b50db566a2564b32a2a9d9e8a5051d152a50a9a0a3ab19fdcd262b45694b211554650252a54528b58e8d311e934eac55e234a2ac42cd574132454992a5093126a52836915f466cf4558ad677250a0b4d620cb8cac52613ab1578d31a6ad15aaf0954c9561454ea65a74d9c84aaab190954fd3415a9f2956a12ead1435693a2e54aab6d8b52ac55ab563412824e895a68bbb18bbaf8bb58d5344ea229c9f162aba1b267715)
(br 100
(br 138
(k 8 14 0x27657ab45696a8723ab10852875d1b47f5c8695388d14e50d1a6d10a539fd4a50d3b32c4790223d1a206868525a9d82ce39cb5a68ca3ca38d647a5d0a6d56b6c4294e08d3492ebdcec2ec319768f5ca14da10a8f29cfe4eca18ba54bd8e6a397b1723fda6a2083429b44b4feb929e862b455d0c9288daadec9d95eb59f83f87fb496b5115a5ecc6284fe4ed3661d0e2e9f27e26e624f56712a9e827a692955aabb3d0e5a2329b50c286ab56d9c27aa52a69553d46921c48330caf8851fca5276a2bb25a4b5499ea6d42c7)
(br 146
(k 8 13 0xaea7c43aa281156419621ae839eaa4959fc9fabc41a5a2621874796c85022629b2632d4ed5253d474ec41a14af4f890a56b91724f98e95cb53b4aad44693e4f42a6bf3f3e8a91fc9fc84d61624dc8453643531533f98898a6c41a7c11e4fe62955a8989cc8390d950a5a4811659fc855913f6088354cc54213eb50a99ea8e9fc855e1535f2bf5d9d8a934c699422e6ce1a661d369f21186a08b4a8261ae69b2b29ec796ab44f9522a56716b2b31e5a27a54ad416b2b969fc50a5ac7a894f0a9545874715aa98234a9b99872da6859e5ac3a38ad5367f5f04dd367e534235874796d5642a5)
(br 150
(k 8 14 0x14328e087469f555a894714e8d26d2a296a389ba690f514f84d9844d906cb54c84539434849f255727f0898d22ad835153879136855cb1c11a21572db1572b3f92bb485ca9426d729509b5ca158e9d1965d461b5d2a30ccb5488353c61d1d3e26c4dabe832a2aeacf4f27a2aecf43638ab1768d2864f95150d2a9b03ca0c9b54b2ca19366595ea795ad44f4a693f43428a5143b2a9a85b3850abb435d459e8e59ebe5754f27e8685b487fa48d32e2c5d7450d2446458d7d862d4a91569569d9c4d855dcd1957d062d5a74b1b6b3a325d4a68d2952d5a74f9094b12a61d342d55211f212d4694adf42a4b161a965a69b6710254a842a45593685b48ab13a9b5ad0e5629ca18a1a14c697069256868ca0c41b0c418cf10a58da4aea9f3da1aac5268617c3590241a5485a8675348a5a93434291350a6d8ead)
(k 7 11 0x4391ea927435e42a5054d5f98df5675695f54583652ce2a29f4e89910f170fe419321fc834daa56a1824ea7c4f91a41aa54acb18e554ab528d32d29b59d5a26ca189b2facec11536393e2b582a507f26c4dcad2a1fc9b638ab136ad4fad6ca16a4ea0455898c4d36a91322a506556f6296a29f65a14908a8a74b9182ad4f890982ad29552af))))
(br 150
(k 8 14 0xc728a4b93112e69acaa1dc57231c8525415767a1869daf4345a4842d1d45b4ab4a4859a7c5cb6d2b468db4b8c70a95986956b6c5691650d3e54a1d569d1662e4994f94313e559327f26d8e2544dae569136a2a6656b513e6989f4bace2ac976d890d1c46d2415669b6e876515eb38d32a46989754dc5496d8c35944bdb4d351e434556890acea1b1d6b2918e10a4aace95c753a0db2bf45a1da463ca49ca54a597947529a79692f345a3c84328d32350a8a88f225714ad255a2f298893a5a8f2109b53cad6ab10569dd2e151a2dc44990b4595b5f21c3ca346d94363aac9096a4ba649091a28a3ba3596a918e4aa42486dab095150ee2b98e8db4aca5c84a18fe63a5739033e43476197107fb3b1c26ee24acae86b9b28ad143b3b1c5ad86c6aca2d6da57e8f2114532d52558a74b863d7d4718f4356d2652a5)
(k 8 13 0x2b45694b3110a2e54a5155b43173a292a51459d94a7da6529884cd54a2aab294eb4c588ab53d314acf22574b5ca52296c7226b36584f8b6a34d3aada499166448c72cd3331155b2ca52650c27ed33f1274b57ad4a294554aba2ce7e46973594599b4b2a55622cab12724392a26cc727c8ca5563555a84fecadb2d451c65a76b31d09d599522a44ad950a0d645cee4aab526b169c94265395889f2ce0bb5992b3ba48598fe26d2e95acac6321a498a3a9915a6d88524d2a4c53910a59e934559ac5a715))))))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 112 238 (0x1880008000000000000000000000000000, 0x208200040280000000000000000000000000000) :=
  (br 125
(br 146
(br 88
(k 8 13 0x57956a126ca9c842ad165398a7f0b8d1d4626c975992a0a19ca8f3d529aa28485025cdab3ab88f2e29ad5d3f51d1d7a750d54a82a6939fc842ac93a3d5d7ad7069accc55292b25446a967a147aca7a3e9127908f21c4da3c64ba8b3ac9493ea357a91065a76c53e8a34e48c92e50b167a2cca31473f4857a9f04fd269f33eb624c24ca15993f352542db579aaf68e5653b2f450cd53f948234a1aba775326b590a1669968b13b65a7c8c94251eeabd17a69a567aad)
(br 98
(br 163
(k 7 12 0xa727c4f52a2b37bb28adaba6c4f93fb996fa98ad29cb78dbabd4ce6930851262ca34a56d86924c324752ba344ae2249a952a55d63091214a23e9a436ec6244a2499454fc5a0fa5f28aaea9c928d0fa0fa699a95d21593655e8bd17b2b28a9fcec5e8699dd8d3ea30cd2aa9e99a95a7e95468a3514b3cfd571679fd8e761f495244518914a8913ca5d7a27c791824fa5526b3)
(k 8 13 0x254a32ccbd2ba254b3a8cd45544f99aa1a88aed9cbeacc28d7a5653eb2d8c2cedeae95b539e9630a9a86a373a2cac17a4f8bdaeaa7639e824d4257a54b18e64995e9f2a6b1891abacea254cb1a7c2a64aa7eaa93adcdcb997358d46aba422aa9328d63b395358e7a14f652c7292e2b29b6514919e85ecf6df53db84853f5b091aa95b730a1568ad36eab539a8a32b59a19b532a2a9a4c9593e48a9d673f09fa28aed8d3f0bd53d154654c95d1464d5cac8a74faa7639e853b6c49af429cdb39839b6cb8a55269fad859d8c4ad3f54ec6aee3458eaa648bfd8d3f4fa8c64d5ecb3b))
(k 8 14 0x2b4b330491a8ebd13f2b596609474fc9113e46d157a89057a1d4215e9c9068d15e1340f64d3fcac26a0d66a1669aa0ea64d9464a34a99421d56747272b1a8b2b09b548284ea7f2ac46aa5b73d4842250610645abc4d56f59cf457a2542cd15e875287f26a51ea7572a64d52b54cf4aba8a54a1c54eb695c855acf26e354a52b68a2b48748895a1c5eb6c9f95a5353f5157aa394839d4c22d7a50acc4195a285922cc4fa55827f0bb91b631675310a87112955ed14326b291083468869028d2b592253632c7651924a894d8eee1d4b1b26ca692925ec8c92b63aea7ea2a357aa3a3811e8346acc54d932115e41992a30aed4e56147bb8a3d76cb6351947a2af454d5f958c93f8cb488bda2a9427ea35e8a9cfd962349f28b539dab67aa7)))
(br 148
(br 98
(k 8 14 0x16759256b1d44598a16d8a3b3d04598a3b38b3accfc51834a8d7b4709bac89f13e51d6334ab6a76d96d14ea3846a9ec66951d0c4faaaa38bd9d83d8b139a7c244d21b75d434fe27ce6a7b18b29f4afcdca3a9c28ebdaececb69961b2868d29f2f66e1f47f53d8d4643429d476329e29ebe596d33fa19592bb6d29c25d46b4d8caed549b9634fd4f4759cf4598b3518d755451d1eee2f4166adb4a7e6d1ae5468f7512b51d7a85588d72bb2bb2947326a3cec568b1a392eb315d544d23f891214b64ba8c6ba7f434fcd42754e2567b528af68836ce76325632e76a327ab6ab653d0d3e32c9305f29d1a51d2b50a8d7a4ac53b6c3f88d2454e2c73ba3a8d6745)
(k 8 11 0xb351d439eddc6093d58ca34fd969f2ab4118250ca1843b3cc16cd555e3249fb06ca8d15257947183436d8b2a84af2cac932e7a27e27e6ecb51a7427eb3306ca4dc9bd7460cfd5e15da095d58e7a51cdc49cfd96a528e286a3dd50a2429f5854a2ccb1a8c50963564a353d0eca13ea7242b11619594db193b584eb650c9aea4258d2bb285308343d6d3ea50d918491b493b364a746865235124ad6550d167a1429d286a395c34657651436b93a53a7c485a24fd422864ee8f692873f56ac66abd))
(br 145
(k 8 10 0x62d654908d56a926ad554d0bd51845ab4bd17ac590d14224c50d53cd64b1a0a72484af0d595d045e94d669625342f526952c55f436cdbcaa8a72b682236b2204a91428b668b16a895514608c93055f4312e5794e66c8420d4ebd6c87754c53953579ec1ae733b96fa9a4d8b5b08d678b326aa112ad9142b1668cd095292d1aaac5aa244af15924d5ed112ba2a1a5566a5892b57a549a9452be561464ad153548acd8b51)
(br 149
(br 144
(k 7 10 0xa342d054b05d2155f5114157b3caa8afa884facb59195538a7c9d4e965967ed92beb28b3d94628a76d956627075f51965505662225995acd09f0e6a76c96f57b142c4c5c495abda9cf460965678a327aa75e95328ca9951b9abcbd10a29cb7db453d651a2bd6da0d958b45)
(k 8 13 0xc519e09d51a9d8aa12d251885a899eaf14229d1aa3aa66782352b53608b7a355314659d1d7a2bc5e95ed933ee610aa3982a7038a3457d06da234a14a84291a50d654ec52de306c643b3ecb4517a2f453a962168b650a35095f5162851d66a12a6af67cd4a989ba189b398aca344ed954654c519168d2b262a7d5a25467acc53b149b8a541ab4d914e55967655089d29cb0aa6cd0b353b14b3aa6cf57851ab413e46a8e6ec53129d034965a2927122acb2d16c222c46a8d5aa75ecf4599652da13ea7c282caa35395e598b428d429d4ab145189f5284fa8d8abd9e89ea749ea9cd52bc53af4a389e8ca50a9ea22caa3a5b166b11))
(br 144
(k 8 12 0x16f56c54d0a54d82254ad5ea4c5ea8c29b55a994628d9a19666d4c5699b5515a51b267aa7059ab456af67ab115e5385553d57dbc1cd3e1ed5f5b3121929527ce6a7a98ad162d721a9e8ad9aa7cb893d2b6ab4b0a72bca0ab68a336abab66b73162b888d1b33daa88d0cc7556d4d261936528a86d44b28d65954f7b1554994f4b519452a29ed54ad59b144f8a991a4fab6aaa2856a9453a5434c9f18a88aced62b4d91664ab1456b36a7559e95312b3d0a0a959e13e936284fb166b711536789f15b536c86cd4d9a2a64f5351d53e9362d56b6192cd1665552226b53345555c53e64b16a337)
(k 7 13 0x13e2aaa7a1b145684895b3b15959d714ed5a52eaa93132aa95a24d3f4362d6c314bda188f1969f9d9ae162cd1322cd5ac5aacf45089f181a58a334aca4f9aaa75e850b3c66a9d662b449a7c598853ab343569253a9634cb3ab848ab49abd588a31275b049a153e58966952862449515abd5184895d51a8b4b49966a762d1c4d68e2c67b39))))))
(br 124
(br 106
(k 8 13 0xa193b44593312869dcb45b549a389ba1a769a860949cf9fcafb64a0af6ada775709dd06aa11ad79ad44b6ab6a893ba49bb459184eec6a1cb6ce9511aaa9ba56e6e2d254979afb26762ed374fc57e4b3b968bb1d45dd7c2cd555dcec2ecfe1a7655986b2ef0625aa4e3555af859d5d519da5647591763250e375552aeb90bb2bdb227cc1abc365a3244593ebb13b4f89923cd755576790af609725ecaaa2c9f5da56474b056deeae2ecaaa669e2cca71676b17ba3941649113666e9b2462cda68ba9856d549b952a8b245494d4a89b26eaf5cb4eb634d4d1773129a4d65ab90c998935aaab69721)
(br 86
(br 154
(k 7 12 0x13f13f22cdaabac448e961c48545a1c24cb6d5646a5c844388bab8559d5299084a9d5293fa34a59624ed4bab8fe2aa58d2e429713a94a8426e37ab9373fb44918ab292852be3a29eab2bcb39ae91a876d28691d265ab9)
(k 8 15 0x1412867aaccdc2e48b96843b044ded2c9ac8b94ac8c2ec64dec9ed4e4b3b0535b337aa94955a1a4ec5a4a39db264a2969cc74acc9451ca5ba0c19ba8eb7d5451a544b6ab2113792d6c649ba92d4eda4a49fa93251478ed2c27f559b8dd262875262e4dd4992d4c25d72aa9556e8c9254b14f4bdd664b3bafa6c9d9259b88ba46a5cb4324b93065a9526e48d26579ba324a5a46c196d5491896b052657c96da162608a526f55a4c745088b1164912a7f60895296832d1821f67696845d652d42c96be8d0c14844d9468164923304b9af9231432d86894861ca70b5f428608e261cb52a25c8d304dd051cfd961e48f2bf5728e76c992aa452d5591a52325494a43269723868ab18264b6460a466e860ade851829355d263a2be55a9d1d1574fc8c4aa965a455d3faaa928d58b04252ababb0c45ad2ab9231872942ae65b43))
(br 82
(k 8 12 0x56cd313769a2f2d0afaa992619512acc92e697230c32e67a2e547291566189a9574b6885dcb496d2c5d89748a55824f45d95fa58a329e872d25a5be632364c346495550c96d9d2a2e4bb4dd3f1665cd4c4b4c95cd0d460973d88d45b44a18d38b85dc8d0f4909751ae5623656b26e3267ecb11aa89a7631b3439e8790fe50d22951825c8f37108b659762e4bb31d7c69a6aa186097343b8851ae4bbaf9d425ac94a92d608c125ab9a18bb176a7d955115e5ddbe46871b25d98237572991434def62e516254a39faae971d061468c12e65a25ab90875493fb1896d7ca99db25465547d4b44da5c8d1964888f51b25620ab9f42ae768faf9a6c92769b83ed7ec21a67d58ae67b25)
(k 8 15 0x5db449188ecfd5643b044b6aa92b244fc548a934d76a58a92ae872d12da1a832327f256488d2a421e5aa110ea714396acec31429960a5416130a8d3d928872543f936a127a5189ece52aa91399193e9f94b9e8851173fa44a94393b50c92cfd4628c9b1367523b5123b3d4ab2556284a91529f054cee525464699042ca54210a92d1c9154b3d5e09727a852852aab618a8d9ca12af4325a2842acdf439e89f15e4f9d485b3a1c476864c91d49592a35cb7452da225b4b60850a46954959225450ca96498628d732d156618b9a5c8c1235f9e947256e94326d4b058a5d732d0afa5868cfcb121d82ab143235226c9823049292a5ca5c929728d5893930423582bb286b9a5c8c4de4a4b52a5452542b263a9d))))
(br 157
(br 93
(br 85
(k 5 8 0xa34a89528c54c954a5eb244e95a143592324a4566b7659aaf6462c4952b41fd6246af526d1)
(br 100
(br 81
(k 8 14 0x14ec74dc2cab92a2c7b9919234c72b33f2e6be9ba544e892d751ab292da08acc9411e6946925b2cb4b2880d964a58e7a4f4b1cb4fe47cad174a93715d46a6eacc944fd17a5a469bcb4a59379594b4de2f3d4f93125627e8e94cb4574d29693157563a0cf552c504acc572929411533f21c4685395a2e7f27d8aa51523663212548a3c509fc48a1d8a4548712243b151a464b0a7a96b16ca4dc3588652c94439528cb2d3ebd)
(k 7 15 0x4941fe4a4e942db0aeb164a1ab4d2762ad114ec712a4ad659e84f58b2b2b2d13d8350fe95244a3dd48a9254b58a5ed6492a5a5eaa2a525aa9063a76b24b5655050e47b9835a1c49452d9454d050e47af827d8b2da595552d5912ad518a8bd066e1a2a88d1afa5492a945454eafb543f8a114a7f49492cad2a4f53e2b32568b14e76313aaea9a5945957ab8abb592c64a2b2a5d7c45eb2a5b165b23))
(br 80
(k 7 11 0x14a951414c94146896a554a4fb142c55f4a8951b622a4cd044cd652b2d13e6d9414acf58a28c49a5a8b56b6458849562ad1599294ebd598c5122bd17b5f18b4b18a2557a5b4994b2542b4ac88d49af66a4d64ab19b8b111a1659cd654b9aaf45eb1646d1)
(br 70
(br 145
(k 7 11 0x1512b45eb1435d2c24d82a0856ac759ad8b952d59a8a544b57221c38a558a069554b1a5aa39584c9a52d8ba7c58946439164aab4d65e5552f5490968e24b57ac5ac9472b53b64544c52f66a2d29cd6e4a4d4ad13a4948f5694ebd438a72bf5b1ab514a8a897a26a9f629ae9649562d1)
(k 8 13 0xa931462b44852f5390c58bcdcafa6e0589fc3f9ac4aa3da263ab6e67328251d514a85497ac12e7356d87f26a4cb6c3fa8a56a545244ac54b6c11459a9730d4af1a52ac58082f6c7252a214f356297a17a5ca6aa7b9b6cb168acc305351474a96c9acddaa25448af5a23641a4734793695568bd13edb0d19aa6e9e97a9562a4c9a9326ca8c5155a26aa2a549aa82db1262bb3751a7d8a1454ab054133c4a972163a2a556651623470db58cfe63c55aa24ca34a4958a38ba54bd27a9fa5660a828085194b6d98f5d2f438a029534e24bc987aa8ad399264dca0ab46da9d475f18e24ca39f8b98bc65b32d))
(k 7 11 0xa4a0238880ab5021f4bd18a5cda4b62f493173230d29684dc055a5eaccfe2a2c52b58ed515a40863ab56212258ab44b502a75eb645690229b4b0fa5b15a7f13a4ab1daa2743651ead58849ce4488a4da5661376a90b6924527350a5cd53eb294b16c599fdab4d2fe24c62d955bb4c957ad1)))))
(br 145
(br 89
(k 7 11 0x4e5595e9aa66cd433427d2ad526a4d52566ac4bd4b84fa5458b441a29f9ab351ac528a09d4f95b5760cbdaaf599a89f25c56aa52d15a5eeb255cada78ad0adaba9ea12cab4b4722156529638333c68956645437baacd59b291625ecabd54aace42c6729f5359a2555d12a2c52f2b09758a7dab51)
(br 81
(k 7 10 0x2568d334c917a2f467a965614b2b27d9a57c96cc4c3abf2b64b1414253b1ca0aa451656c56e92b5254d0b14e542256a1aa8a127d5562cd59b5117a50c9babf5995858d3e54abf2526e5488d5e95f63d759257cb1abf551522a4c7a8d744e4ad50855ab463a86ab3566ca49688c926cb192a4a9d8e30e4a6bf5d5144fa86596bf2d9594313edd514a2ca411b434a898b254e1fd724b54562d957ad9)
(k 8 11 0xcd14b6792954852a56a4abea217a9116556e2e9f0a0d8d4e5443ba54874fcad8add18aa88a90a945d7c314a96ed46565469204fd5e52bd18a94b366aa112d589513469624a254b19595b8bb15514f8d117f57c952c6c72b53b2431d3950853a86aa1bb4b2c44d5620c79ca568d2c6a22e48b14ec7b2b359e1a2568a92b629d7a8d6ea1c23446af5a2b130e54aaa11b556892555463d4433e4aa9ae8ad058ab543250a768853a7d4214242ac55b559ab3652ab)))
(br 101
(br 85
(k 7 12 0x6791729ccfc998329e7f190ad2b22b563376899b350d125592465ba66d444047d4f8809627d378be13e80cfc63d4431d624fcd43360233562a93592b252bd1290b94fc56ea38b34fe2b4dd67a8c4d54a548a959454d05ba2b49494b010bd8ca97652c5a2930a9545622b4bd8c8c18088cb1c9f2ae9b8810e29d399fc27d2d9a8bd10ab18ca9d9ab3)
(br 100
(k 8 13 0x3442c5a2a71151ed419b8b1494d1398d14dcd9545651515066ea74fd8c8b8a72c72b14e5e92a52aab25629254ac9ea4aa7af8dd456a24544553d48c9495aa25494b539fcc645c959fc68abc929a2a739d4c2c50a4a89ee255245c58cfe3212b152ba5492ac5a88a927a5892d4fc5c348c54f962a5cfcd6274a520410b531a4de1a50e8caf445cd624a58a8234a148137aa59e1624fcb454cf4951879e93d9292556cac4f91534af4456a62e4952a4ad2f657373f887254a92f44b4bd4fe334b1192057a1a48a9dc734a92da58cc374ad254bd95cdd4ea3)
(k 8 13 0x56ac49aa640e6ad58b644e8b15696513e49c557ad1063ac4e61494d4db3f94eb12f566cd1535794126d5a4a4a35494d4a42a66ea7137538a729d4c88a529313794926a34f92912956a6c28e52a90b1946959e89f968938b92b27c51aa65213e912a64ac5528a59469ede427d1224ca3146ad93749a7d22c50919eaa57add14a5e8bd26e4a376821ba8ad448a83fa7d9b3526e6e233153449b9358cb34c518adb0ae1c44b52ac553a94e6314ad405931bac3aae458c537494a7aad407275f1358b8c52f6334b05493f2d62894b15b22f5a217ac526ca96e9bc6893d2c55a526c7374984d562a0cb494aa48ab64264e6438d6465373f858a6f2b4054ecd0a95eb754626a525352f6321299a94aad053dee6a8ca7e6ecd22aa884d652cd0aa873c3aae7f9aa32b19bb4566a1)))
(br 89
(br 149
(k 7 12 0x528aad1e6aa1b3467a8e51458c94314a72e6d24968b474bb554126a26acd4058a0e6c5344a3a5aa8b344a962608b16895117fa3cd59a9f0cd27e6abd155516a219a4d5636916345a3b552e0a512d56ac49f9ab344d59a2a2a2cd562d15082b2bd58b440a739ac49f4b55d9a89f2c53da8b355737)
(k 8 13 0x5955924c9e8d125475167a293f5544bd1da33546b144b9569c867d2522bd059e7234458e0339c4d349ccd51a11eb1d65392aa4d5559c9d56229d39272b128f354fb341d6e69a8b3c045168e28e7f2543fa4e037313f3546828b3fa3c943fad25a5459f9459ac04b18e666a7d2ed51622643b936b14b95d5951a2c49aa3459eae12f5758c558223297232ab554948e623543b2c0428697b1943ab880a84509629751ce4147839f919272aacd70e404469253fb048528d2e4d5569f6698711a29c4db15434bd1c469152752e9f6acb44c96746a324b5ab41))
(br 85
(k 7 12 0xb94954a287655eb2456e8623d462c42349f3a9298093958d0d7214f27ed263cb539135589494d68f1513596ca54ecd1920915ec6526162cd09ace68ebd14a4e9655eb2686d115926b655054e2a2cd588b92b42be4f6a2b15c93556b3460e522f4cf46827cfa50ca552dd518056a7eab296ed1c61535b4d7e872b)
(br 80
(k 8 13 0x27e27da3351621a35964c9451929a0a74ab931a9836d64e614e972568bd1c5394b54d414a55331518b96ccf430f55514b2a8e6aa08b499e9312ea394858a829f92925385256caa313e4a9cd9214f296ccb445e7a45e5a33eabb14ab8c539b264aa50c9d7d4e4aea625a8ca7ce64949c89526ab1596561532980cb42a51a58c6546cd25228ea395868ce4918c8a9a9c469752724ba7f25a39254c6a649529b2a8d92bd)
(br 100
(br 83
(k 8 12 0x17b24b39202a3a5a4b6569ca34aeaaaa8925c8af6d514aa3aa251cc7246324649291ac54ba976518b4102564fb170e7f9294b4dd4cbda525752b25a8adce8e2ba2995d23294d948793129b2a724a48ca5694d948c9733921d8ebf43062aa531465299e8aa9654ab34b2b165a4fc5e8bd2dcc44a8715044e50d0e1a48d2dd7cb9947ae92d4a6c64667e978a8be9315e95fa9aca6912a4395d3495253d39b0a228d15266ac64aa3)
(k 8 13 0x1152ae4ec954a7325625457cfea52a64a57c9ea5ab12a6869b12d4b94a4c4b4c96a625e869f2225492d235622963bb572d25a2a67a7127a60e2a952cabd82fd970e2a4afa942e89a714b89b37c94fe17b3113138cf4429372d2b2429521a4852d842aa4de4d8aecf4e3256785864b5f52c4064a4ea349f0bd92d944294b4f4d2b1a3a8c2569f10a9ba983568f5f31c9fa18a19bd4b24a4c4c5a58b109a9b379fc8c8be4f88558d1d46b90b139839d4c8ad0d3ed1))
(k 8 11 0xa5125294e72b26c4a96295852d04334fea2ac602a312a92854a4f0e2953a9f04ab557a405472be94d9480d3d8a314a91aa58d0c2027558a8d9aa710124a4d6024fb054a09592c0562334a093e888a34cb149cac2bd202406bea58c54047524f0e9cac54e296a7101b293e33673435ca342e5aa26b011321330158cb58a27c4f94e39ac59a14bb2962a728c68ce4915e8a912654a7c335625ea8c54b4468880946b16683354649ac46aa82996286324c589d5395ea9d2e1365199ab1344668a1b356209358848a4da3350b1122d1498b1505473f628d11a3395ea9c23cc55384d94f5fa1ae51b19))))))))
(br 161
(br 105
(br 88
(br 104
(k 8 12 0x4aa726bada64cc53705cda5375eca49484b9dc2ae6e94af42b516933f8afaa3392ab294deaf1d1165589724d5b2af3e126db2ad5bb796557d559c85952ec5a595b1b622d5b0108d4b9262b5565563a116b98cd1c35cadad972af855ab66e4deab29ab849334c52ae429d462d54d7296125164a4499171555ab6d33516910a8db686b5686d16955a52ad8a88aa52ad15f4de2b395e8ab153c88a59b6932beaa491375e86b579d494a2a8b5463b45)
(br 106
(k 7 10 0x23a8523abd4b48eab6a5a4c9a8b4cd696af22a2bd378ea5a9b1014595e15f1d26b2d4dae4a492d137179a8a3c5ca3a2c935eab4a78ea98a6a1d48b82f68ead406936b3583fc744c94b1523b512ae98a6b01458ad23a474ada49dc3acb536b3)
(k 8 16 0x23a4752d59a6aad14549a6eb589bd2d574d851cb48e88ea536596dc48a893126854a515b689724caad5e3a52c25c9bb8abe28e53652534f96cd5b64dc216aa9bc74b88b99acb52a09b2bef6a7c744d5472d5491d26c4d5b685075b2965b389b9acb566c5142569022b49aa855621442d24a12e5164d49acb494a3a4d50a4d65a970851dd46b9285b61d428ceb392520fe979ea8f1d156d75e8578a396b15525a5491724e42165aaaca602234771026f2a4a50e24a5394b602973ab6c2e4de1dc6f3693d4a4ad2946f3fa2c55c9210a6b368bd2023aa149aa02a12028d26a23a2cfe0e28ba8f691735722cdeab59b349c95e12aab2be2a254af139a5957579e812ec594a14a796d4e5732d2526692996a85b6c9)))
(br 98
(br 165
(k 7 9 0x12d4f5930d344579464c51d3767abd27a28aaf6a91d4f57a26abd10e475925eabef64d52db39ac4d44c97b2d15780a7a2cb1d96e0d46555174c52d2ca96a7b1d49b6c9a85c5930d969352de1726a9d6aedb8e8499ab354de2e9b)
(br 77
(k 7 12 0x6d1dd471924d4ea46ae4b324ca99294c62e12b374c5aa61929475b62b29e9b71d26a32663170b8c5ca964ca50a23ad5282db2b48ea9527570778b93d4c5356d8c954a844c52a0d7172a592af11a549414a95a594a0d748eb54948a38696955e9ec96d8ab8a1b2a9e6ab6e6b2d)
(k 8 15 0x12d2bc45d5ec930c9490e51cb32852a3767abd282145abb0c5197228cb9aba7aa2d941938155d862e53d516cb690d15b6af552ae50a0341948b311d5494a932f4a118357d41809015c56d2cab8d7d41a396daa94114652d563a30d6955653579a828d2624edb0104aa8ea35e8abcf542c9989412aeaacd5672aea2ad371052ca5470d08ea95921d4a51194a5928ea8ea35c9191932950d94aea6a86864d9541948bd5763b4f96b6c0bd94d9d5349843b24935784f57b2917b3517a4d52948d5f7b17a24c2f51e94b0e6b673585eaaec32af4127a868d24b92652d944a6caabcd5b75b)))
(br 148
(k 8 14 0x2f4db0a32f4af5c8af56b348696728d7add1555a6cad1282294c91a26ea16ca2acb3172db9690d1ae5cd95455bd63177ce8d7326cb690b0aad47371926ecb57a7f096aa6ae5790a2cea12bf17156b3346ca22ea12ccd1aa851542ab345ba55d453453556c0417a8717b3d2b251c35ba11b652942f497a38a528cb4a5aad86b0cdb6680ca50a5caf5e8bd558b952d9455a35a2890810ab8ba857a608bd1695eb6da293)
(br 138
(br 73
(k 5 7 0x11735444902509aa28a9514adb68af46dac626c8736f3e2335b2735936e8ac1)
(k 8 16 0xcd55d248b966a11a24c6caa784acdd31bd9b498da426e5cc759a64a8c334c9508ab5ad5a9a9b60e699156cd156c1599a26b1a25988d608993b88eae4b31a298d950a234a5262c950898b24dd0d19aa622e464a8e6eab0d1a3a629c866d1e6eb35e9172cc474775c84b69a3357b4759d66db56c4b5922b5652cf2d6aa6c3357a214409a2a119a50af62e33551345b606925e3a46b3566abcf8db052a1cdb608c94d4354a59690adb5ca6c5292d6a9474e43365b6b27aa9a2d7ab305288d5e97cd16d86eaf4474584b6925951d2e66acd59aaede36c475396da8c52a9a25a9e8d76b27a9cb6d7ab3b19fc232bd2be72192a319a51abc5352a51af66e182cd2b66d8db5284ded269284af55b466a30419367a0c35351aa608c1132d559b6e5a7514d28e6e355411aab316656830d9b6945956bd968b394ad128e43b566289))
(k 6 9 0x9aab417259ab66ad504ab0e6e29b37668ad296af29b31046b6d6652d5b356ac5c518b8d9566a4839abc526f6a914955b4455ace6e156c105ca555a59b566a32457aaea9b367b1d)))))
(br 97
(br 73
(k 7 12 0x1aed912ad515a253590de2fcf4e22b49535c4a97d1add0405458cb55661691dee24068a26b015084aaf51b2d2ba595639686c9e52b1962b6c2f4796e86aab42dabe4bb146ece632374145acb762e55e329518ab19b86bb1445d64b191d6c162d9508956eb561b33d1ba8ca54b69b)
(br 173
(k 8 12 0x17b651926ed04b3a929fd7c3155e534cd28b592c5b25654d5e96b2c42b2cd86abb8155e33371579b845463ac59a29b016aab46d9aab906696d37abacac58ccd43361a558abaa90d534d91b686d96be2f44fd573d15522c818b8a56398acd6e86eaacb118adba093513f6e8a956917434a94d58acd17a9aac66f291ba152ad6685bd06dd22c6b15eb8aaacd08ba48a8ddef7596c86b2f75902666aa156b358a5156323)
(br 163
(br 85
(k 7 10 0x2577b8088dac9414a49d252aeaf480cad46115276af171472b9eb7458942578af2761a28c51a7456ac656c91328b95a598518c2a11472b11d294c34980859dec5997b24d5c5095a116a12fa8d3a1355090a4b656ad09236acd62cd)
(br 149
(k 6 9 0x25a9711f5f16921ad9968334cf5f1b22ba5dba8b10d969ba21a9b14cb68d24a95d2ea32d2648bd2bc476a2c9b9dec3982e5b32d27a25d9add458869cc59deee76f)
(br 77
(k 7 13 0x6c92d17cea8ba54365352a5323aa2ea323260e5a949bc8b831d5db625a9526b834a4c1c5f369708b86a6a5aece19e2e2e451b15b75f0a36c859e0d8bcf8d91ba6ca54a49b2b1bdcdc6d8dbab896b5442942c512add3684b58a6e8a69751898a535f1724dc9751c35b21b252254649baa32d82d99ebe1478362c588b1a4dee6e6b)
(k 8 12 0x27a166cdb4cb46a9ba66963491196693d6eaf433497b18aac644652e564b6cf6beddab89eb643762a1832d6caf6ba375554dea6244a312a5cb661a33422a5b66ce531252dd0a1255b2284bd524d96689aa856337bd8992f5314a429a94da55d66ac7372928690d576cf5fb5a2c8ca522024593e50cb412b2d4c5b225a9f6ac6410db9abea39689d42b257227c968a15b5354b51f7311964d6347d7c44aa64d52db9adeb197112d2b92d2f4c6951aa3ca031947a5d8a3348325b7323255c6296e5a2af2db1a5d66db))))
(br 183
(k 8 13 0x20c91acc1427759b6c40458ab4112c7669b2a19692b335ba2b46ca82a119addaf8449b2cd2c6468b04ab267a04a5428b63a749589da4c059a1665255acd32562ab0a92f479254832ce7a2f4c52cd62404d90956ecf4b14592d3241634bcb56628486d8d07736d95c2d86aab5164d856b35415089b648af26dba2bb3d23a94b34648dd336532b36d0628450d049aa82af2026da0ee619a95ab496a62a4a7e20269256566da846a9422845ecf4cd6ea2c649ba588b62849eb75169baf88ea52dd27a11b016696c11a33652a1638cd599cd56166c51b262b34628c59aac6466b)
(br 53
(br 193
(k 8 13 0x31496acc257369b5ac8098a648acacf9b4dd5c3258b3f1424753e6e8af6495f4d82d2639bcb8a0f5f3f1375fb583267b3f57ccda6c44a02ab2deac949626285a5425f2bc949632b558c722ac92528ab744895fb4b16d627d19324ddab9cc26e5f0dd9f9bf3612ac931c142c56e9be5617a4ea024fc4fe532b50885256a144b748693e1a4bd2fab556a31664d9924a5ba26c80ce480a7208537a8c9f2bd924a52b6ed544a5ba64da7364d4649296ed542c67f6955901314d926a94a025a53fb5b344a5ba4a501568952a46f1dd36a31495563a9aac66f7b)
(k 8 13 0x15f2af2323a91de44ae4657d44469464759a17a8d17aa39cc545e99a15651656a1256892e263a569b51ca45e92b2f6be256a355cf44d62a589299189aa9ab5c566e6aacc4a939ac96226e4de6aa1668509924754d6ee0431dbb5794957162cd302abb767aad1925c6d604da8e62c948d2a5746c9429b9b85785e9bd472b26dbac5047d5cab9435f809b226d5757d8a0b3b991d37abe1b3414c6a2c52c64d54dbdad701b386e8c53746f4d9575718a315bb5f13625664c04c537d9d46274535358c8dd46c541c55ed92925c55f95a7294c0491abe4a6d6c56688ea6a47535948cd8aab4234ab4652366acc2a4b3254de91b15622d36b59c59ed683069255926e86ede44a8dd4599b6dc590d31cd91babdb5d7c80a5a2b5921659ca3b3f6eaae7bab))
(k 8 10 0x1013646ea8c809ba91d64b12be9185e8c6dd518dd4344752e6ed773f8b2025eeb29e96257d2327923cfdac324ddbd841b26c60d7b4a8c6ea2c1d4852859363af95f4f457e7a284d9acb267f2b062cd63228c5b0ea38a5c55d728516986a8592db18a316d24d5398c8a14fc8098b570a14f977143576bd0636431653574be4c13e8525d8a1dc9750a8e5a6ad7b0bdb8abe25a8c51af609751b667ec9057d46d99fcb65783))))))
(br 145
(k 8 13 0x59495a0cd715757b44ad039c5eaa2570d18e6bd566aa10adb48bd4d44d66f7b4f8d14ad1aa728a26b77c08ddab8bd0bd46b744d5425454ecdb2d64968b4ae4d126e4295f554b59a0b966c76a2b10c933452d3e1a9a85e97186d5ef62862e57e5614966ac6a20b9aba7c6299b171ba52af2bd28a25a4b716bcd2ebf2b1622347f23a41a9c4b55a52dbb795e95166823b653faf4b1095a0cfea55ca2db265d9f0adb69737b2d35f1ba1727f29d9a8b09aae44d55a9d6689f4adbaab94a8c5594a23a976a85250b1d6697b22c9b8ad26e58aaeae256bd14ea52c6decd948b1254cd1512c4cdb7cad8ab3)
(br 149
(br 85
(k 8 14 0x28e509455e8c72f67a51b7452d826485967a51a8428d5e28e5a13e4a9533d50b2421e96c16e8c952464a144b592a15692929631ca396c74a5a5a64a54bd946af8b928e9631e5a2e59294d9428e8e31c51d1cea2153d1472d3fa959b010cd32460992852be3a142cd15e50b24bd9e8c90cd0a340b76caa11ba8e99aaf2f6529d2f63365a4d4236bf2d5e89f89131c7f5097ac99e9412345c860d967e304c7336bf2d182850b64592d18285112bdb7af7474f63a334669baa113d6eaf652a71a21932d5697a2bc5095e54cf4a89659ed2c8098e51cb59ab1)
(k 8 12 0xc726c2c59aa7136639465e93ec50d93054162c345193e868a3af45e91a51daa99058b14cdb2c754e972a6336be9f93d58929296495444a53ea56288ed950a12aa327a5c68ea70a30eaa7af971a3b145190f1d9684c52a2e2c551c7f5ca8c4c6ca4c67a4f4b2965b8cb68e9494b8ea9d7ac905e941235729496d4e2aaa0ca53e4d8c907f539b2b917259652cd12953af5064b45ea5a14c275293fae43491aa3a9e1ac951a8414663b34668753358a634a3a3a5c2358a25ca72e2cda3c365ab3))
(br 150
(br 98
(k 8 14 0x152851733526428ca743932614c4b2ac42329aac6028e8a54f886d1c9f9e85e963471630127ed20ea94ac44fa644c94ad909f549322e36d58b35469712e4d8692c485518b928cbd8e87f5c6520eb5f14a9752c52d4e52a6c14e67d57a3cc561b28a7a0a8e1a365692969b2ca94929809625055d4fd4e23c872830d57563a3a8e9e252490b6ca4dea5d9d3ec92aa59d2a5aeba40480ac66a28d73162aea5e8e32480963355053208580a9cb92c4a5ac74f16164c36be2c57a8d13e2f6ca5542c6bf651269f9a814f652cb4750546c98684f96c9314f26b6525e0264a8e52a1)
(br 89
(k 7 11 0x27c9a92b15041ae6c60a75ca0c3aa828d0ea4da5e8ed511a555355585cabb475e901a68aec756528ebd536c612f4709f23497608a54a6025b07f25e5252571a3d8eae5bd3f25213eb98a94e5b173a3e4c5cad6a694e25d73a3d8ed20a75486f58a342c652a1152509292851958a5d46cd)
(br 83
(k 8 13 0xa514a8b284525152854ab911625c694c4b1a38b18eaf49e9562833d27ea38a851c351a2547511aa14e9474a498c545188d8686998942955e89cc542ad731d08d3f96363c341fcb63669653075284fe6ca0d4ac91924693e8e88e91d27d3a52b1caeae2b912aa9808456ca52952c92351d389651473507fb2ca49aa346c98e9fa7d4212e8b18eab116a5956530bd4691d4a447c64a14ba8d62cd19220e9a11eaaa0e1a2e63a27d1d2822dab9aea7ec98a84b91abd11e46ae4a0abab8b268ed5)
(k 8 14 0x53451953292c21b365a586c96c36696265292da0c20ee6334286cad94f696a3b381d54a94a0c4792941942a3162abab8c1162aeb344fa0259e5251b2455c742c5464fd8c418994f94227cb2a759255d5c4184e94a28592365aa834f84a5064eb254657cb8c104fda48ea8d9b0111560a745193e23a9f4189f26d1ad90c951956b11b247458b24d9519fc1b227602354ea50a0d3e28480962a6a52c95195f0657c6ca0c31d9222c6cd2cfe9b169669654e62a58aaede10e8d10a3fb24235b26aa2c6a84690c33a2db283192326721d529298c9284535292ab1a355414a736d941a7c1e6ca4a99a5086694b0114186941aea74b164a8c3059a5a4a38089ca8cc958aae8eb9))))
(br 100
(k 7 11 0xbd2834712e36696c5083aaa82a597aa71466cad2a68a0b167a3543667ac51659eaf6325bc57d4ed9099b48baa9ecabd8acc41634b57d72464d12969d13d2cb478ca9d7a50ce45cac613aadae62a3167a2153d58862a9c62a2a4ba8c628b98aa7a4522a4285cc353d62a7c428c59eac6d2314b8a144753d2c58b5713a529625c58ad9aa842ae4a114e50a94546ae29db21470d50b168329)
(k 8 16 0x2e4c518b65162bd0aea8b1d518b1468c76a886acd822450116259a9da21665c897588b13cb141d566c10b92cd4eaeb44519aa2cd82574599628d68a4eca14153962b9172c11628ab4453851d1d62cda497116634458853b46cac0e7ed212e59b46bb475ecd4535b214ea6962d90b9b286aaccb91716c9a2a7b4af68f311a24d44b98e518b334ac59a1622c44bd1d4ed15ece45944fb458a27d9a2f66233672252c5a0a84162508a72c6933517a50ce44e453c767b4b668932842c68ebd1152c57b390a72e68e4acc458d2da2ab)))))))
(br 145
(br 108
(br 81
(k 8 15 0x11d1635525a5c9baa502f5ba65cb54995d94624b19ba8b2925a9b8d7aa94a29c6e92d35cdda5caeca21a6ecdd4594a344dd3e4854a4c5172e29ba629f6493753c2e337a2cacb0a5698d2d7a064e16c29f0792ed924854a5857a254a52f6bf2b17b310bb5e9614c43f9772b52d14b0a8a55f2f41b29552634f29e6ed0498a9e95d1652c515762a8a2f6622f46ed06cb192caaa9324689f09f94a642ed1a12a8d6194b456284fca4a0b1c51549b8a6eafb06a594557eb32b6e894929326ba436aaa6cdd9a2ec5894a7d07da4d7c8c893aad063b51)
(br 93
(k 8 13 0x3546a8a6b56df4b14dadcdc292ad6ad0446a9a4c52baa8c92354e5c846a2c6bd2c14a8d9095955563378e82e52a750a55384aa95728b32422d62a12c24aeaa162a5556928d96d7c56d371aca7252a1a2898b1c9fa795b06b3a92d50a7e82121b2a353718e2853f4f25a45c3594f2146d052a56ca717a870ea9513e4ca841fc6b13ea74684fd1543372424858e0ea50a352b41ac85be62a089596b24a2a3a0e24ca7d2b9695b256828d098b261a27e5aa1a5b142ab29468a58e88d262a0d2c5550d46a542550646ae5aa654b92828d1375051a9511a086a568a8d9ba835928298d2d8b51)
(k 8 11 0x12122cc91428e99ab10a5c753e5053764963192960f2332852a2969121d5e4a44ca52a70af29f26c9075949214b4854ca853e1dc90a7c2868264a554ac504dd4538abdba8e92b16337668aca96992bca123ac928a4ae3aa562d444a9456e9625c84faf424d5e5ca429529aa8942cd2c632155a4b344debe5bea266ab295162d71624352d4aae51a2bc3acac4b54b17171a2af45147b4ad2e5bca2d6c9357c84226424a890d157b593358ac3)))
(br 168
(br 110
(k 7 12 0x28264a848ea7264a56a926e4de578302954963952a19ca6ecd021546c95492b33556618a2a6f2b3455f591a2a08cb2ca65dbe574b157579424acaf32c68d5e6e28495cdc5758e27d2b9be0d4632caf55caba1565516b3292b6a597117165a7e6e1524695b4cd668a244acd14a5a8aaf12a9ba7c0d6af32d374f8a54a8c90892ba94a154a8c28b592bd2a514cd4dd3ec3958a314a2952b51d058ec5)
(br 100
(k 6 10 0x2ba2a4954eb2cd14c4274c751962a5172579962dac5556829cc740ab152a395a9aa19c857a9e6ecd058b4eae2a4b130c314b9a09219baed5ed5)
(br 106
(k 8 14 0x5652553457d04274a51722e656485174942848c35492752656d6f2575952c45a9c92ae55e8312a11ea9689ae485590d79aa4349428d74984aa9cb957a344ca3a17365958b5d54236df2b678266e73753d762928d314b926e2149362c852a4d54d2329926a9bb3c95a6e3a99e4cb149bc84ca8af469572249962a56b24d4a4cad9a256265169758acca4919ac952449722a44aae5762345ad2b4b8b92651b210cfb296babd658ac3048a56ca15257dacb1d6eae504a0d8d722c4679454d54958c744795e484b1a4aed66d3)
(br 102
(k 8 13 0x2a48d92a7c65966a50b3928a161851b2ca152ce431ca35764aaa84fb2d571965091aa39b95b53c2bda2234c350d566a9d08d508850fe46952a14f8a11fc5995e8d52a9c8e8a3958cb2cd3e27c4fa6495aa5864d6964ac95a9494a6a56c94b2eae9f9bb145982351d55ae42969247572b342846caca9152c51579c8798eae4a989951a9d5e1675526ea5892aad6554cc39acac52a9a0b34093349167559ace542cf0a12cd4628cab4f88114254b2caf3444399f539c8cb2bc5ed572b0c7af863d7e7365a481a4cbafaaca915665d2cb2ce63a167693446889f629255c8d14749f2b6d7ab95513ed7156b3a4a14aa9a25c8519ac8169b2c346aa27d8aaf0ab204c325c5599d8e2acc72cd46196c718e679c8234e6ab156d11a665855214d355a04a9a9eb36b895a72b914e908feab1568ba42b34fa866ab1)
(k 7 13 0x19e639655dd654b0bb9a848aeccb43935a5843b3c4999f4b0cfa285558f3509332ebea9ab345928c79cac63a9d2caaa9358e8aaaae961a71d58a944991a8e8b156d4b528a15d84fa34a512b4693f592d695ac566c5)))))
(br 173
(br 93
(k 8 17 0xacac45966a594b291646d150e9089ad942366a9fa5c3428aa1a5818696a14f833e72a15883c942b4a7c9c94292ac6325fca2a42a591624a8b5095f652d292ac5a62d34b11622d2a2b4c127421d3abcd2461e7365a5823d2b39215634510e9109150c845150e245654ae9690c34a292258c951abd090cd54b46890d144693eb28afd96574b5eb14aa857d564222e969b8c5a09412936308b569722b4d62e44f9d51e15e5e93f354dc5edbd4f2113e4595e4985698b2129ca296590cad7a2f6516bf7d14e344d68ba4d2c27c8b5e88f1cc8b57926954693558c4892b58eb2950912bc54b44b945893256bdb7c8490a92b2a8257d652423aaf6560a5b2a14bd17a2e48eaf45d2d0618abd15a42a928f2421f9265ca2da6d514b2f49ba82af3a94125434e834b5089b875a0abdaa1965ea54b14e64ac9)
(br 98
(k 7 12 0x5553f299b8438d656a969f9aa84ab84c97b59a2a8250696dd04ac94a7086af9b8b2a84b4ac75952ca5b7682c9121a0a8a0d5abd04356af4504b8ea56b466ab10c6d15afa33b8aaa8aafbd9355056532ea6d32aa486ae1aeaac84aa8a14fb366a142b0d644cc84b1a28649d4a12c45bd6922f63b98b1b2d6682c3)
(k 8 13 0x2a6116a158cd45668292b24b1941a5b74b18734ae425c9ba20cdd66b0cb29254696250525649174adba52c4e98658cdc5095a2c442962adaacd426aa1639533966aac549395e86a9dc618eeaf1926692657e3cab568c921c324eeaf2ac6e8cd9ca2d72d3196234d35e8a76488d34c234d35ed945964ac90a2d950eddac8abab425c9ca75561ae50cd5a622cab46af49bb2562234abaa4aa858ab516d32f6aaae22a4d3aece417750a7415a6ba86aab1ab84949d50b5c4855767d4355b2850ac5a614269d558655445a7450aab6f65cd59b29)))
(br 148
(br 102
(k 8 13 0x7f509a660c589ff76cb0d12853e2ad5b7b25629ef75f034c54a84af56a2c699bb6b0ad598599a3555889f2cd3aab15e3f81463fcd562ad59828d569d2a44853550b153ecbabcdc5899ebd84eaacaf32eda1a35d9b95db0865d7c46b4468d742864b75594b6cd6b228c5095e8d0b3205422c5a2d30b1658a1bd97bafcd6ab391215097a57596142ad35c4f94e35c2e64a142a3aae0eae2e6decb9ad3cb0865b4eaa9c8d19b868db45094ecb02bd56d1aadee6b4d)
(k 8 11 0x59a36ab570508bb468bb4fd3e6abd0bb9a8aaa56b32ee8ac50a7aae5da7d8a4d57a3368d27c4fd5c1a6a121a8d5e94562d950f59145699711577bab8d32748d52939514a2a34a789baac4593acbabcd57a1ec27cf695acd8ab129eab8a51325755ac5a09552aec5ac827d965e95e0fec550cdd4655d3913e56a1c27d2b13ebd9b850af672a319695ac64a2b4b0d054d16d62a9b4f96b24409551a70d4ad423142357a5495ed316546aad0e2ad2b26e5c6ba95d6546dd))
(br 178
(br 98
(k 8 14 0x17613ea196b242f576d52c4486ba2f49f5dad62edab751962437baf859986aecaccba98ae863d7cbd6aaee9f3512b08595ac56610abd17b595d97f29c4b4935d9a244895acd2e12244aeda6952c5aa27c619472b0bd30ca395d65bb452da6b97617a86b2464b2cbbd18649dc50ae45891a6e90d48592a32ed3e5b465976142bb4fd3c609aaceb1228d2f559a8b118396b24a516d969babd23a9699a6ed7c57d6fc4abacb2c268992508bd346be5f468e26debb95d2ca594b8b92b52d9e4ac95d654b6e95752c95a54ac9ba872964adba52e5b7133d9341)
(k 8 13 0x139162a5a748e90e58a962422ee968313958a857a2ab212c54b3526a9084ea2d62050d2e6a92af50d5d90d55a345c8b95994e1264eacca7ac8d358823d72bba5b544385152b5ea445e9a6a151868abcb9095a8546bda5b746e8bb5c8ab2ec5ea8d424e46ed06321214191eb90dda0a7252e5aa34682965b2169b24a5867555bdd7c28ebf4b958b30af5851b6d17a28d552858f5f9c843582a7256a104ad428f435562ad2b59ae66acd))
(k 8 13 0x12b31441ae445a56b30bd2450659972bb0d54ae8a2acbb32e6ad112d294c5a09415d91d55b2418a91196b4aaed19a8dd4d5559c9192ae57ab4c518ac9a082455a8329c9ab44c99089ad4d4105ec748d68aecd343d641773554da618a1255eaed1a55d1495845a859653d7655cd421d4252a3a143351768d5ece5a225a8ece4628bb2ae3b4164ac4b0a9e58555b582bca1aaded2b9a8a9acd8b1672b1425eeaeab9cb34509925058a505536e8389ba9a9ac6ea4da655c90a3ac922e95b748b9559a8aaa432d95b355623ad10bd4184d55e836892d5cb55774b))))))
(br 165
(br 105
(br 155
(br 169
(k 6 9 0x1494f42467b1d1aa56c848e88e2593619666c842daad8ed5e7a446a2c511d4d536a88abce48932cc99eac4b9a926457b8e8aeb1462a4ca15264301)
(br 189
(k 7 11 0x53462a931d3031715ea4c8462aecb8a6a3569b79068d54e25095534535ab935a4e0c888c5176b991162b54cd9a8bb0cd9ab3e9b512aea681ab792a266b16e2356ab3590d6c2c4d58ba421ba68d54c58e935508dd3152116d62aa46697619a8f62b4622474952a31719a8ea8b210b155976d1b993115d8eb4447b3c22da2b114647b157b47)
(k 8 15 0x2e490a545d8eaa934490de4356f262e0c474c5908d12f6ba9ad1c5698a525bb3d1726499a4852a23c62a4c679269b549a22236b535359e8b8c86b677112535422245753562a4ca1b997d60d55284894e692354a126b73142aab3c242bd5699268aec3d97628cc9264a117a284cd4ae442edaa893598b5ac954db149c851db65a9a8d15ae8a15a4a9a383088e9d376baaac68e2ba5b59132e422f6d2c9169679475558add0bd558ab2f48932d6d576422c56db495d3075529546cd9e89ea1ac516255955908b9202c532d46cd2f2a6912868af62b56a3171aa4d4d5bc95d16267b367a222d5142cd17266ababd4d426ab188b468e355571626ac86b64849a8cd9093580a7b2d202a8d246e89aac55b68c44ad9392260357e58bd19ecd0cf2c5aa172b166d1c6ad44a4c062e8b)))
(br 163
(br 152
(k 6 10 0xbb2c4b93142f58adb32428aad2156262b44648b13257a344c96289699ebd171b392d5eb145d8bb45991498bb193012a495578a2a9b671768b5eab5ab2117a315a311)
(br 156
(k 5 8 0xb133464aaf2d2a654ec31d055d62bd3366a1baabaf6ca17ad13768b19)
(br 150
(k 8 11 0x3145958a5c55928d9f171635c96562b6c628833762e374cd35516315b7790d72ed62ae8d53366a23db76d1415299e2c59a648b2b34b2b26422cac919ecd316bb3d058ab4c5b6864ac466b5cb6b152a6e82c4a1808cdb6b15b75517a314b116262cd44658adb4d9114986b3246798a5e95558c6464c44315b65eec5462cac52da2c55ad518adda28b112ac5047dc55e5ea32b91725898acd16227ab9b2b2464962aa95a62c064367)
(k 8 14 0x1467924ca123a136756793258aa458a558a554a2a2e8c9795951746a3a2144652a5cd9c59e335b58af406bb3aaa9358ada0bdaec84aec65554a85ed7519adb15a223c5797b790bdbc9112f57bb6ad2202af2f6422f633671262ec790d643abc934a9115455211e5dd9d7ac51212a59e5d98a59d554744a95245c652659c58c657aad6a9792b4554a15685e942d75cac42bd19ad9722952ac566cd45797a18a952f6ca254abe2c62b6cb2af6a60a12bd8a5746d99e5dd957ac919e628bd448a6abd11052a859e8312a6bd4ecacd9082b56236c956285cac4c5b2b366b3d))))
(br 158
(k 7 14 0x57a222ae57db495c898365aaa32d7a4348518a86abcbd18a2b5622f576cb8e8cb33cbb5565a9cb24469924748ea6b550fab920264a84554a951b5c45ab56219657c7465d558a1ec6b1555095aa314256aad9ecd1aeaa8bd2a5412ca91628cf9c9395565add)
(k 8 13 0x11a235626096715ea4ab5ab354e41636d476aa6b976596825c5592b55d2bb7908e658a33555a24ccbbc8ad2eedf672aeb7af3552ba6a9a2bcada2de51927011364997ad70bdaeaeece1425788558c046a94a950cd5894aa3446ab659ab1437464a6c932aa58955c895544d5c5898a6ed14284cd6ed965a15e2a526bc8a112246abca09321ad1a93b38afaab1448a825d98a1ac41aed5a2937914980ab4b3adac515b554db54568c5aab366a12d56b242aca356b34aaaf6556aea2b7672cf08699b710af67859522af6ac046a8d733d9b49189215a26a8c50d7a4ac59b559a8404cf51b367351))))
(br 109
(br 73
(k 7 13 0x1a4a55d93e23a795393605f90c043e91ebb60962c51011dc80a3a5951d4368ea762a5c162d16a86ca9c4690e1f562d15e8346ba28ccfa3cd48e9322664258cb4a3cc416253dccbd9a90129e422c65a8d2b64d54156d4753a5d8b192726089d4c521464a09322aa2c6cb2180cb58a0c19aa728d5ea842428c9634708f11a4ed566a235219fc742748d5dc35a2ab)
(br 169
(k 6 11 0x22290b14a3a722f5550b4d458a0fea3678b3db57b1d2be4f58b0d9586cdb4a394751b15119893d27a2f7124f6a3871655f67b5f13626cbd2a5076f2e231712bd961a8d1c1533d51cfe42c9)
(br 81
(br 102
(k 7 12 0x1514f4ab28423b6596a7ac5155b2a6a405559e93d406738312d4f58acf1324694211b65b6a6a26aa1b384194e6798529706234a120ec765af8614b19ed7c9ed4592162809fccf55cac3e996628a11422c51a5ce32c52b8970c58ea349c91a4d52e2f507191194752ac953cfc23b752a3650a158cd5720b147a5ca125a9a91f19629211b25e850cd6e71918a909552e971476ca5e53d9c96586cb54f47)
(br 98
(k 8 14 0x15565a8e59d59b2cac65a8eb2cfcac931a3c34c18ea5e850c86beb38b6e0e7e2648d1735b5714cd043890ab9ac76510e4ca7e8f2d0cb50656ab8b29b6422431724365256b1d06ba2da7f29d2e506622f48ed5c4757aabaa4b2cb68f3d151504b28d33f8e95f5053f2da908cb95c5e7a50542595515044fd7a23683214c63245c65d7c285765ed645d8aaada7528453b0660cea50d7c5dd9e56284a731288e0e7f6512baf985242a5b2a833d0e211b0d27d334796b6430e4399f652c6438fecb958cb2866a4d4a1a283a93e9726a11a5298ecb83265671739aa8258eca4d5655d84fa5caaabb3530a21f124850b65c1cfc474b12350a3251911db9919b8a1c4850acfb288f4fd1e5b01)
(k 6 9 0x434434954693d13db2d1c9ea629fa9e32bd1721729b12b514e85cd1c596331d152255658ccf57a15f53cb53104e92b2d2cabd53d1c2ca9d12db292aa7afcf61ac9)))
(br 177
(k 7 12 0x10d2caa0cf42fb6f594295b33d6296532d394f6a31d17251d4e11d4354e5db15b2294c51b2bb1654fc62c750d6c886af486b168aa74682361abd11d435b2a2b152f2d0bb548bd2ca6288d734fd4f190a7668cb5a59217b199c8539fc5a67b5f14a555aa66d4448aa46697aa1958cf1930113e35555538a11764354e8daf84697aa728632d90a55397a6ad165a83)
(k 8 11 0x4f9f466a844fdaabb0d13553f53af4545a24855f86951aa85ed1c668a9378a95ecae7a285550bd9ecac6caab1d9f8a1245579cb245488d3546ca7d72354c9147868c950af4aa9423267a7f0a19f90d5eb654e0d53aa9ca1142d95dcb4436ca4f9518e90d6890133d9a55c4296d555932d26a4e9352351d53af68e28ea4a9ca502866ad15daf4910a6c04a76697b699faac95896a963a4d450c657a4b8c90509fe5acd09d64850cad9acf558994b48ea2296b24d9046535a3af556d11a25ea8576554a923b512d2a2cd4a8951b2a829ae1c50dfc3648ca632d1b2969fdaa4b59a464485a3355ed1c1558eb670e1f555c1850c0453632d9d9cfd4f73)))))
(br 101
(br 73
(k 7 11 0x344bd0d9629e46c9a2a117a628b2b3d3d514d99690133e72dd13d6e82a5633568aac6297a2f50631462a1ad9345421194f9411528ca7d472d051b16caa88c52f67b1d6e8dd202d155cfc5454d5095b545a222f5b2aa27ea9c758a315433d545bb37)
(br 169
(k 8 13 0x51b14536a24d5892b4d99ecdc534b7c85b218b2b4fcb395daf8c59fa736516d2e6aed858a6b862c06829fa73518e8ad26e2631122ed995a3a14ea914e7f0a73ca54b794e530ad57552a390b14909176c8a360d6f0a95191d9fa9ebf0d095518531529ba8cfe4c53a3147f679311532153af67ac913f9e83667b179b827ac9b79536d2026796735e7b5f09f538795287f0fe53a1c7948ad25968a0794aa9c53afe9f2dea2a94bd299454053d51b14254244c6bfa7ca52a58a29ccf57d4656dd)
(br 81
(br 85
(k 5 9 0x9ab3464a224fcd62623261a2857b2b3f93f554c958cf4958dd152cd358ff011bacf)
(br 49
(k 8 15 0x18759e56314a529ca6e0e7e12a07f54df44ad8d8b2b13a5292b3f4e6a20bdafb143589562cfeca0fe9f2825067f0118a3167f659683594196ab425458e828eaa6565967e2bf2b33cbb8bb149691d54af67a0bea9ebe4f88caeca7a0cf4bdada5b47fb396325b83af8692542554e9b9fd961ac90a8c353e2f5650c39ae3a316329f17aa79f8a8a7a952a4bd17a4fa6e7f18a9b95150565b39511febecf0a55497a15a6cc753e2f58717b5fb2e0e56dd)
(k 8 15 0x33c5399f9358c2c4bd5399e1b2a733f46466c77927e5392b6785ea9ccfd1ac765202b2864a1c62b3ca895153cdc67b326a6c856a7c2f67ecd4184d59ab12f54217dafd944f95258d2b51554256a2d74dd3905eb16ca27ca927495296a33f06cd7c316433fb2c343153e09562d7d3fb28a6cfe032d0c50aaab63a5b5699bddc675612437d5463a477475f8b8c55948e92db2d7e5625ab6d942553654d346c96243d7e7f3d64951524202a920254cb462c653f3f067aa6a21b2c535e7a4f454d44a8d653e17b5fb2cadbb83)))
(k 8 13 0x5e9b2152a8c75924d4a95785457667c7467b7537171ba545013650d5563a404c92f5213649adbc5d8cf55d7ecb2b0bba88c924569808a56c85eaed353486ca946ca025dadac9095375935115735b2cfc326d24d466c8569808ad15b19173516ca7c5493568a2e282a94d656678cd374c92b6a515164b648ca6acf578d11518eb2577730c586965048a958b4117a8b2ca29ea29f9584f58a9f1452458357d8a9fa6ea78e93f04acfdb32d10e2a5510fe2549124aa2c54dd4e30f652a46e9838ed453f2b6486cad33f8c85eaec2ee7a80aa41b22943fa5576c98ed443667e5e8d94fc650763))))
(k 8 13 0xd517ac517229eca1fd8a22ebed918a5e89527ca8a9db2434d12e486b1522344c5b4b242e4ad33c56af445b075f6c92d21457a044e9522cb0d4c57aa711a868bd8eb45921a2ad192bd50a0c2f55aaf89f13e34af501628349fc8709b3f90f831227b11d8884fb165ab927a548a92229d8e9651654ab661a23ab298d7aa76490d2c4bd33c7b50a8c5d99e80901548a115a912deb2a1b45312b2da467b366a2bd0d13ac93343fad2dda88cf152c92aa594a786b443751a4b4bd8e867886942a553b24596bea899ecd909fc5797a2e4bd6e815f55a8c74a8d95929121a2eccfaa97521b65af8cd3749f346a22f488b466b69c184b55a2f5427f2a42b66aaa89aae6a22b49fd7c8d9e84d67aad4e8a1808ad67b343260267b7546ab))))
(br 149
(br 110
(br 85
(k 7 10 0x13aa122e7a66880a55361cc5d18e276a2cd2551ac309ba889d54846b345459a4ac34b989ed4727552190119a9d29ce6235168306399a6b19b474e95f51d9e31c5089f31e7a9d404cf4695151ca8916bda5222d3b5f3f8cb4046592950b3d52a3)
(br 97
(br 77
(k 6 10 0x12940463a7427d5a1255694ac71069fd58ad18ea2a95173d0d93148b52a541986b3b84a9de6e1accf22c4447735a54de18a3aa54434754ad1d2ea3)
(k 8 14 0x27a9f28a489428b2026ca5463a8aa52e44e9375c5b2678c18a24cc452913794a74a2b3f0a4dd475152926e9d33eb21ae02a3052a24913b89ea457a23a2f68a1d4866f11d3a9cd2a1b49d17a851635ea44142859bb34318631d4bd378a2a3aaf10c739ba553e0a11b53e2857a1424949948af4f33d14acd14a3da552e1514df06770ea428a3dc5459b9474ba7c9ba7a12e3b26f832b91d111c1cdc18e223a9bcd625c6b0f6451e68e952225143cd1caca233d4884a9bc971dd42bd51b145e99a4a92e14a7933452a02954584ad65460834aabca32e41ed5e5c9460cd5153e51d9652891729d282cf03b906afb3c06da4f463b349b92e28a40d650150a8caca0295a890d2f4950adc466e4dd9a4aa7c0f6532554521a5c4f84491135a7c9fa8abd256b21ac9580a8d8a8d))
(k 8 13 0x12aa762a94282c59e8bd27b374583f94f3d1514acdd3e27b370a762a94e763091554a1192af4d89f23b73a888913e9d54a0c3155e2bb3d6270e2a4af26ca713d256a337c993d1b253853d5462d466e9fb18bd17b6f4dd161371936fb6a6c58c95ac959a28c912a506baa52f55f9eb141859eb154a27c8b57d44a61b2aca7aa714eaf09514e29e82c727b4562a94e60cf36467d54a156a6c6c99f51202a941d4c678bd28a4f6be2566e5e95c5157acf09b95d2a6790e2553227a875ea9d8a33c25592a74d8ad27a948a162af4fe19ac50ff671414dd3e809454754167d446b9433d28a9f8a74f6be9b83fcdd3ea0ca552a3)))
(br 100
(br 81
(br 84
(k 8 12 0xd72ae4b3f19a8ed444453f17a88dee4a86d1c176c52ea7260d53474ab5e858a4b3958c53cfc419579f14e29e7f2165cf429e224f95358cb1d7d9613ec50852547f629aecb8e8a515f9095fb1cf43492aa186d0430c9f9e94e23aa72ad7a27f25544428fe0ea714a890d4d6357e1b3d6589caa32509544586558ad65cf543371252842c67f831625db0c314c350963592be436c7419e8a72b4c9a7f0d13762a7e8f2d)
(br 77
(k 8 15 0x12edb10a4e91a95141b28538ee4ad7e7a2cf5f121afad34718a4a95a53965b4aab3f0c33b93d4acddb22be34cfd39234ad1723bb154257c34b3abe252a8d9d5fa084adee8e10a812566e59d5f0c63150e6912e65b5cb3aa22cab3aa35f318c529ccb4ca567f1d27e13a317373f3069faa739aa8c52e4a111d2c54e9e8a59cb2c4a93a31d4b11af8c512acb9bc94485115667a618aae1d3730e67ce70668c538de29ca1314d221b654ae0e7e30c5970e364c524a6b10ebb9f8cf9ce0ece2b44192edb10dcf856a4aa714e4bb156d9fa568f2d)
(br 70
(k 7 12 0x6525451c9ed664a4b6022f52a8f0955ea849290d628fe21b5f4a93f51c3a93d9292b5f28e9fa823fa1a43b165a4fc872c602a7034a84ad0f6950f6d7a38405424b55a6f12d4452a5092d56cdcd6c30733f8a62f47321cc3478950d27f25b0150834b649c90ebd13a254bd6290f2d18a43c054ebb)
(br 63
(k 7 11 0x2c4b91b22c539506521436317aa09632d0b1b1d667acb10e52aec5097a5c8a0ca4c3856a87073d65aaca38de57d53505474b8b1d95291b2c3cf4307632baacd4e7a94cdd9651c254a53189f3dcdd76c522e295b26593a2ad9a4f49d14255b34a59293d0814e94a4ad063b51)
(br 98
(k 8 14 0x5b450cdc9114297117359dc949254890a3649d51c911471da166e51d2e9f26e215114b93754c9fdce8e3d925142770a1af848d745931879244ea6f2a2b0a024353d4b5433735a544dc5ecf50a5748ed440d26fafcf52a504256aab1854cde9521a5e921284acd452b83afcf424b7127a694281cf073d4acdcae0699eaf59e54d371b443af4a091da895303c9a4af5f11d388692bcde7a9553b2c4b55312d52b3cb1abea7a09671674b70653e1caf85729d2b639e896d944bd8c4a93f8324a5892510e5ec76e6256c6a79f85445ecfee62a325af9a4b4aa29fabe4bdc45cc9713f9fba8a0a5a9757ebaa88a74767e95a3b6c9f82f4958ecfc8ea1b411218e8bdac91d96d1ee62f4a39219e8a3a7ab29a47b929514963a9523c1a57a87af8a0a3a63222509ec8f2f423d0a3da7e6ebb)
(k 4 7 0x1725393f6392a4fe3a29cb957453a567acd))))))
(br 97
(k 8 14 0xd527acd18e909b2404cb366be15b5f15b4703c90a7723ebe4b90f564e44ea1b3715a6b2226cd1ef611e854b4a15da6c929ae214a12022ee8f2d5c92125ab156a348e82b67b2d24aa16381ae7a98ab4a12ecb190922a913e4b496a5445eb69b8794acf54a4f55e27aa55ecda0afca6ca8f0da9704b9b67b0d06d9ea7ed227c4fa7a6b27e5755f54e7b832829e93dc39115ce7f5b13d9292e57dbc23c9f4289f5483ad055e23c57ab15e2b68f1dcaf2c49e94796a852e4dc4bcfd3e73056959b6d54494d63791f5f9f95510a5c55f730a94dd7e8e51ca15466f7b2be27e6ebb9088d274286824a82866eaf90c349fa6e4a91a2553b2527ea38b9574a9a8a4a1975f45d2b1d2d208547ac4e62555f4dd7627ccb36569b1cf522c5)
(br 169
(k 7 12 0x57c4e5415396c0f22f4fe8d244b61fc91439376f10a4891aa89379312550886a859e2028d26d3a262d915f92a854e14f3d139afa357a54a0c475b260892a6c4954251589cca0a421212b267da6df41628a16c8b4b15514de3a545399289bb145297a6056562d742f54eaacc4af98a20d52ad2a2868b7e0c2be2f411512854f5f0e73762b667acb)
(br 177
(k 8 13 0x2a46c9225493f5e848cfc6c88db491148a5c66a7025e5252b153e7309f5c941539391434109ca827f53a36be4f49eae6a20fe48a9d52830d92467a344f62e2c511c316cab3cfee621c1a2914391ebe2a2950fe5ccf66e09ea94fea71734885c5b686dcc6dd7e8212b5f9e86ccf66ec53989ea9c294d24a8a53fd7c8e9ab5114e508fe48aa506bb04aaa4fe439515053d27a95538ae952a88d937cf45b5519e9514acdd3e1228713d4a9fc92aa24f44b1ecac8958e963839ba9ce62a46ca7d06cb)
(k 8 13 0x15e508b6c944ac747f53886a849d086a868e4867e9bb448e896dd48ec862221ca146a558abb090a9d3723a86d058a4dc316831da8b2ca0911bd8cd1a26ba7ea0c76a2ab1474fd4e25ab928e9fa5aaaa6ea75d8accfd472cea3a7f69159bca1b3712a3554e4855b554d90110129e434727ab093dac921b6cdd52136b911a2193d8688d9c89290ca39ff56a72ca8eb2c86996404d229c476de7f39aac2cb214754a4948d2cf1d27f655e8d94b46c96db2cfd376aaeebe0fe559554a93f29cd12426cd7d4b1d14e5c956cd28e555474dd76d5a88485562f5774723a86d041fd4e121346aaa72e4506de1a463a567f5f5da34a0a8e2ecab32e02a915f2b2559973751e4a0d15388f5caec53aaccb8ed46e683)))))
(br 155
(br 85
(k 7 12 0x15f294a490a2153ab115a2b516254a12b4202a12b5024adcce627c8d14e7315a8b41858cf4aca52485635117b9294a5452e33cb147aa42d39309f3e9537ba3cd566094a05733fb2c23d3faf89fa88a980ae4588a19aab546cd19a86892a1a8d11a58cd542152a8e04732424aaec9099a17abb868cf24a86aed4373419254d454c845453553b345eaa254947545459aac566d1)
(br 80
(k 7 12 0x1355152d619354b546c5096cd55a1112653f6912939c841dcd24aa8d8a054c955594d441fcc1a3a5a14a5893e7f28ea33559854959628c39acf42949f6293558d4427d520ad51ac49f3fca596cd0c36296222e4c94b3da081dd8ac327c27d8b3d94b64a994ea887f9a95218a9f1355ea0d7624aa91295454558cd566d1)
(k 8 14 0x182c5152889835915e53a54b59595893522e67b168ecd09f62a6b010b96ca02292b92b457abe8b20256a8e8e4059ec32d2314aaa56d645cbd2d76d17aa395a5c9d48b6c8a2b153580aecaf86628d1e1cc5490c7726f0626c4a93e9f9cc19b3d496225ed8eb626e8e35525306add8c1128f435b28b1516ca8d7212d58cd427e5ac508098b69151314e721c1a8e495355e95125a51cc188b143f8b962cd53e494a916d96b14a4d44399534fcd562cd04f8f393908751729f4a90d2254e4844d98b69515620eacd314b1a893552602d50fe48935111629113fa7d9a1d4bd11162a7e42514c54d44a6228b58b456697)))
(br 160
(k 7 12 0x1cc9f087266e6af94e584acacf6d0b330edb476292167b542ceb96a973568d52b6be12a6dd8c59db6a30b9406be4c9013ab0d8ad90b8accc30b4a8a4eac4a759d1daa26cc536db29713a2a55a2cea39aa5a2944e95a30c9529cb1a946194628d2a53a667a2c651c5e5ac56ca84ab)
(br 85
(k 6 11 0xb315f8ea6aad186a50b99ea7e5a4a3a3851d1d5251d3f05ca3706399168330c2b4b94fc9fcf56267a8ebe5bc327732f4d7b48b151d1e6acd)
(br 80
(k 6 10 0x4d4588c328e8e9ab14b18e66585ed943fac4cb519865646598621c9951cfc484a361d1d8a5255531417ab330ed260cc364d47479ab3430d17629621627f1d458a542558651b16b2d9)
(br 75
(k 8 12 0x5160292835cfd4527aa2d8d627327a516c615e7e4049ba3a8c86a7a6289d19a6aa646caf50609b62b6446947475524c87f0ea8f58b3546a71724854528a399452395d8a04ab367a27c7726e7ec5c186cdc45895e732bec1a7ea30c56cb5c11ad945946b9a3b0c306b260d3e9a917a28b91e4db09b3a93e956ac254ea449327318a548b92aa6d5166ab1073628b19aa9e8e444b6d65714d458cf4b48b1518c1172b19a890b0c4aa4a449729f2c58b476694518a4c963474d602b3)
(k 8 12 0x306b33f113451125c82555b5f90a8a12ab344457895599724cc858a15288acd4f4702e4c5619674790b3c4357a588a3a0d7215a355728313f514eb735d84aaf45ce8eb96184da0c6aa9c2e67e1733fb393d45aeca4895434d75cb0ebe5142233d2c3455dd8c2b33f51d2a5645393765b093d5144a89b53cfe42a328e51ece5653d12a38d16c21d56d2e642c362b6427d062ca9c89563962a3172835387308558a8d8a2c458d1c58b3ca3cd4575599f8892d290dce8ec5598cf4d490a4a4852ac561b345284fd1d456295f18253a9458f064fabe57e8ea2b16ca3066b01))))))))
(br 169
(br 105
(br 163
(k 8 15 0x2433d4c4445673711e6b8a3c58528a490b1d4e53567b345c562d110a8e9253ab55677b06ab3e923557a8891d4d531b49112649a9aacfaa9694dcaa8cd27a0c6694a243316a867c84215ab0117a556429eb349e556ceb3b58565662e4dd51915508d524ca388cdc6e9ab412ca3562355c5a2c499375ea6a594bd4949ac55114593512145b0c9a88f1ecb192abef75b15a55d65628bd88bac62245490d5693372da2f7492d35756cc41676916755c1cd5aa4849511da0aa5924e5370af5263a92aa5ba9b1265e8932d2bdd24bd9a9552ab3d4e63a17aab95bb4aab352cb3d5064228cb897ab314511e875c4a29928eaf58a215712f56223d9f572caa4d564adb)
(k 8 14 0x1929bab8a2ab596b58256ae65b24cb996aab36433d0fa5994167963390d580a2a32501136c54394628d691a34517a55c8b56b556215a599626299ed590865b267b3127a485421a293888a88899eac4609426e946cfab84f59321090dfd9e49abd1120240722448d559867cf61b574d82c602b319245d9a2cd622854954642cf0a6ace0240422ab33fac72e62c909aab367a2c2932132602203576284951daba930154562484af135546435716290d259e9bbd845992b113d589171ab214dc04ddefc4049ec54fe525114de5c9e93d8a864cf642cfb5855562930bd3fb345184c942a30bd51b244dac4fe2aab149e0c1464955745ac4fe6e843559519fd933d13d45592324cd58d4596404bd8bd126c52e6b16597115f58d5623252aa9e97a88849ac59616267b250119e88d570e2b457dc555404aaac467a022fbdc86b737))
(k 7 12 0x2f54d0d54d91d62d545e95b628596b6c5aacf6421114db1430d8a63d6c5e9424f48f284c551a9c5c9965096228c9710a5ed74486b6c362da414258d6ca74d8b9e0c51a55712435b62d564a17ac52a45567b6f22a349154f52a3153a2a57a2f45297b7141a9e62c927a18a2f62b3113d90d042e2adc858a2c4d14292550d559347))
(br 159
(k 7 11 0x364bd2b25eb146ad553d19a235496a97a2a54928aa4ac44f642a2af68f2517b39186126b130cd518a33542335963157b890b4a4cc362c96e73522231c3164b21b982f633392ab2105e942a717abb908bd63c95060c59eca40431cd2e596bec59ec842bac5b4ace638bb11ac590c9586c91b2648b94d5aa2db2114261cd58b41)
(k 8 16 0xc32a23258a90a6b4117abd8509561aa284e793a285ee4ccfb4dcc6aad235453a5ccf574d4da6ca931695156562b0e6a365639e8d1097b1af450b367215f6c8b4d7d42c3090ad35f24b5761969b1cf458d7aafce5921a2bd2f6aad5c17ab92cac590cf4ab8aea7ac513d6299aa10d224469509622c572162d162af642334bd51467da466d2450967588bd629ab658c8b497ab917ac58acd4334bd928bd142cd8cce4a6ad230c62973695e82f58b350a166849db58b55abca5a616955d216a992509b2b9192a712e69853a5c86dcc27ad96493d43542c334e42595579ab168347))))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 112 238 (0x40880008000000000000000000000000000, 0x208201040280000000000000000000000000000) :=
  (br 125
(k 0 0 0x0)
(br 157
(br 93
(br 106
(br 155
(k 8 14 0x3146b64a9c1ad4e4657b3d09f6286b56c142b57a2e48291aad29226264d26ea4e9355d49d4b6e6afa9db60bd569a2829e45397a8d458a712dababac518ad12f43051a5acd53f1309f6d83f9a436ae42c4d25cadb6513a7b2be92534b890b4f15ab8d7c2e5632d10258da44297a17ab19ed5e6a164ad29c9f182545419e9b7492ae60cd488cb51a182a7222629498c8992c4ca469b444941ae8b1a49fc60d160a13a96c4c3f8fa4dc149aa2280cf56ab31b65d462da42cd63579a8b9ac76911ed1a4949828bd15b490c560cd51a11a4dd741fda256cd56a93)
(br 175
(k 7 11 0x36c5c8b1499362f4d14ec944c89d6897a276e64989e96c4c97a49b3c499367f59cd46d97226d822e455cf2b3166c19a8db4f42cd73115446d97a4666ac196a3480969b689156a7a0c5609631329e5b051194e9112e67ea8858d156527b712ce9fd064a2e4c716653b6c53af65a166ab9e458a753f15a5ccb66ab511e44c7f52847c4d721a3b892dc6c4d4e44d256898ec9)
(k 8 14 0x14146b1422c995cb6cbd0c94e90532532d10579b426cd27f414f227e21557173679aa0b014451a4c53d36d055044c5732d5aaccad95bc1898dac6da7b5713e4f53636c40d9e6a82a5b83598af1829b10a4da643065b050b33066a82a5a8d13fadaae82a5aa0ad468b262626a9914e31536c714ebd26a4d4d126ab9b38c520b7b1312793182a6e7e9f1054f9ae2d5a2930c19aa5a5a9112d413eb3cd6b3193c89b4b60ab3cd96ca895d2759251d0b1b7515a8b90b1346e22c6cea4da45a6ce8093f5c962b50a2b6e7e60a3431d1a514b95ad046288ca9cc56d89d6884667ea763b264a13eb933d3f16713ebab6da2172b358da42b6db9f87f1ae59d15828d1623c93a2e67eb59a9193155d2b2ae8c5546e2db182b491a5aa23352b2a8aba2cc8d14f8cad66b93232b69119acfc5aaba466ce5e8d90c92c632b59fd8e5b73)))
(br 104
(k 8 14 0xab324649354fa82db093858b59aac424d7a5891923337113989e416e3262a273f5a8b507324c8ca17414dd62ad53542d909f4c88f275622049aa229f26ab15a8b3c95350d2a09194d562935591313a5348ca76c72564c04809013e8a4acd5fb189f26e8b898af35c8f498a88b5b69f4a4af4a4a821568b21562adca8a727c1ec93c3abec1ac76716d15a50d155fb196349d26fe22644e63675245597ab293e63b489358c4c6ce2f692351176908b306624c6221e6d35f15d3e94db4d44fe2bfa331c55d512198f310b6aa2b38b84995eb6e56bb376287d2b4bfad2bd2d2ab1ec808914984452b01166932da18d225da68a485ac44f25a48f7318a3c9425acdcab3e95b2d2aeacc508c63ca4d7a9f1694a50a5a8b51e6da44cb35e87956ac66b05)
(br 108
(br 155
(k 6 9 0x5aa9c22ca358ab424546a2a9296a34219194686496b71a097324ca34fb14899465c5315263228d492928d5695d62af413e6b09f65a4c35a8d8b17)
(k 8 13 0x29450a0a670b1469432d04ccb54a64a6c9697242d424154a8b08d528a55cb6cbd0b18c98a8b91945c45af4c76314a2948f5c88d4a54e14aa10a55ca6c4c54aa7638468fea75e95b1b663c4c26e5b8314ad723285a85262e42aaa7cb54a7f29c628fe2354ebd09b4f89b63a4c2f62633c48a7cd64da8f365b2aab68c92c6324fd7a2334d14d5554162adb8d16d51e325cac5b618a53633672aa64971b6d74536333f638bd0bd538db2f58ac90ad27f2d63a846d97ab598dcc2268f28d62162ac913a0cb51a5a8430e65aa34c690b41628a311346cb4b55c846cb49885071b3f96c4c4b6e6a35384d8d653a8c24e5b736387944ca52d444ca33c8952365aad21646b1423626102989a440a636551a9d7b5f))
(br 128
(k 8 18 0x28459b6c5993fb9a7c09f59a349d9aa64468851e6beb104a9668d9a812b595756d9aa34b64c42cd6335afc1436c9f66c89d7eaf2d0ad82847ab412b352e64b55db2aab054f962b34696525a9f50cdc2853e49aac51ad24168212214669245333514e4d55a238a32b4e71907d5b4e72d4688889551a6455d728d1728ba854a46439946990a71252260865274b3a45324fc306f2b382752260d66f65184e95e913068aabcd6322049d2143fb065a5745e4b9aeab73545e6e8d17359e822660a8b848a5a44ca39ba65199aad496a2e4653706b256329ba34b3cb66aa14fb146294e16a5c91b738985b2ad4628c8d1314de2651a7c3c95942d044dc98a1c40a628f8991951ae49b8468e26989834cfc58cc73751a9db615111f639ba8e2ec9)
(k 7 10 0x1374a44493eb5282468912357a234b508d9f96d374f84aa7c56c694e89ecd5228d88a6427e935289fa6a9327e11b3f122af9ac653ea111a636822528d52827eb9c4c954696c2262e1275b55e6b374fb04232c717a4dc4c8c8f62f4c7b2a8d4e10c8ba54bd1ec28cb627f31b99179ba7d8ac9)))))
(br 109
(br 106
(br 155
(k 8 13 0x3144d4bd3184d632c51194c55abd49a5c44442c658a5e8a8d0d2d5ca3450c864e922634b135b24a3926b523214e49c651a13a46b043c9a27d162cd4b8b194e8d046cd4b1bd85895ec69716a3047923c2c6a2a72c7718c919469d68e1dc4b8bac6549c197523e8f7b292a08a0dc4a2d26336356acc53a8e30456ad4a4aa64c6af130ad3bacf562c41e52e56acc13b43568972b5678306a47967472ea4e89d546860ce53a9a9ef6147a1a34c145a6c4c6f658cc18d116aa7bd94e860eead232a4e0c19375bda9e26464c158ca196c10cee525352d95c60b66b1901307066b10a294b6b1d1c27485468b95aa9d66464c112252a0a3651946b148cad5269f)
(k 8 14 0x24c9b1262da7c136b350572093599029f26d828d0b1398ad29d261451cd5ad113ec10ea1e4dab4a7e3053fa2ac49b59a5c538c1598a72e55a25ca396c4da4d3e2e4ada0ad427f1912e4eb153e1fd5313a9fc4d4e16a53d7c0fec54b9691fca7afd4d36c9166568a1aa6a71474f94f73649512e214eb3a3d7d6a404c95757555c2454e56b1c649755453f8cac453a8ea994759a6d2f311665891a1665ca367e13f49a9ca2ace8e234b52625a9a25156297569750b35d51ac14fc11b732156616d278718a5687951d3f59a5d3f351722c73f538162b549a9c3c932b3a7e2d49798ace8e2cd6324a4654e14ac910e52a358a2cd737309959a5d3e0b329c9319dcc499432ce8e234b553d7c989414c5924c5b246459a866d2f53558a5d5b2d))
(br 108
(br 150
(k 8 12 0x15b670b16689f19ab15685893f7153d54b8d342cf65aa85cb045cc449ea325655a53972b14688d594aaaaeb126e9312e9ba8d376d2ae8c8ad5a85aa8d9229ab38b9aec0414b4d80eb51a28f730a54692e4c5114dca75aa4c4fee65cd376589547a8d3e59c56cf4b3e9682c517ab28a3588a3a8d36565012c5414689331ca30ad3996a8d16b416285aa8d72234b8d95411415744dcfeca5ac4c31eca9c9392b56a93232989415a895b288cdc6724c4b15055aa353d7c4d94658ee613f310b551a6caab1ebb43)
(k 8 13 0x28ecf3f0cb51d8c4785ca3464ab5365554e2c4bd2d45b4989f29ec7870aaac649e1d472aab192651cfd5a58c6b13fbdac755226519628f50d4e972ea504b1b18b8a9cb951d7c2b57a29d620d1b2d0c80a8e9a58c5a7061a2b5d96f6b1d0e922f43258b7528363b88404b1504b951d0c50546c58bcdc5049f6283a8cd4893e1467d2bf43569e63213650d3e50e82ad315920a3b389f28eab1950c56851ab68214f374fb14314fa146a1d055a9b5a8489a2a716928eaa28f1928c28d0f49a1860ac536ad06b4fb152f2909f568689cca350d622c57a574b159426cbda9c9fa194351cdc4fa822f4adb2dcc27c9ba6ca1d1d5ac117353cfd921fc5893f470f29fa9c1c54e27d8a29d3737155bd8b15567f194b8ad27c315264f936c1064d4c9f628934dcfd6b31))
(br 104
(k 8 14 0x9f5044c9263fac4122ad9a81b68aad335622929aac42dac69316347099569621625724c39d1d669f09d5995a58a9e6e970959a88b4fd620a59ad949f13ab19b8b928aa1ab4a51629da0aac4e8a7b18c5a9850cd2ad2944fa149d9bb24a88b327e8e1676553893166a7a49512a36515b418b860ab4555226494356d9427f4524543314a756d041f4a6438ad38859e86cd1475a9f4fe2bba30913056a3055a6f62a7e5227caa9922d53f6d059d955348af4539674fe3254ca727d8aad988abab46682d2b5a8dfc9f9829b96a55d1ca614e5b25ca1aad0e5a42b65293aba7c525664055a544a8de42cef749bfd4e6b050b5588a7a98498b313ab6a4e521269d98a7d8a54d374e4a48b5bf95329c939ba7e6b11)
(br 128
(br 100
(k 8 12 0xa54fb145692e53d8c2757b6297b29ee6af862a9426d1e62ab4e75313614f3f8c85291a975743c93a9562a8c2c75f31456c5c6db4aae3145458acf1726289f2c50b4716250d51274d2a751cdc5593e4b858b14b3d0d633f8c52b4a1d744fd9ed22a3831976350eae2ca23cc55893f472aa3166f5704fd0ca72e51e27d8b5d163b9957671364649b3168e53cfd472d28644d5d14756d5d2e287675194729c53a8e7e296a215da1ab5821fc5193e50d634707f2c8a99fca34da9d3b31)
(br 98
(k 8 12 0xad28cb499421d571153259d73ac828ce665a4c9fa9e635332265d0448848cd6b228c51995329f2824f8a0a6ab13cc6409fa7d23591461c8a343aae999a84092ab11695469b370b310ead60843ab54d9fcd6322c69a842ae6bac69fc58d3732c9f5cd5c56972588b9aeda44f962a396a3420482d4d4156429d024b563693c89f4c446962a094e2354656d314fcdc28ce64fcb5324953f2b73514e56d042049128e995995a9f06a2352d4989142ac63297)
(k 8 12 0x2553a2543fa8b6d46acc2f3459c89f54d6dacab455d5b3109aacc5f66a49972954680dc874688d4fcd4aca6ab1043a34b2ab2b19aa455b19095ae945574aba8a954689aa8a972ba8d2ad3a26a529354f94958ae34555d5a5ccdc6fd475984aa35722b42e66aae84facab94aa344e55a97abcb415a9f1676256653989244ab12ab9a6a34c29691e6e2b18c858a5c34962ab2c637860d8e869294e5ca34172a4d351a58ca358c666e55c529694fd1a56a0446ae455ca3b2a7e12e3c94719b8ac65acd)))
(k 8 12 0x29c31d4f51444949665192958c94d552224456d048d2a2b1a7e9f8cb1459919568b358d4713546aa618e81a0ab48c94761cb6155b39fcb1ad4abab4de1dc9699a48acd2e14a912d4ad91257653579ba7d8ac128652946568a3659492455150c9fa6ebfa8d4e0a3a3cc51914798aa2cb11928d8e4b5364649b50c4fe62a334a9eca262c518aad94f1314a5697b5cd3753d0c3168e3fa8c44cc5488a7988c529e5b8919653d953e55c4f6a29fa9ea6c9)))))
(br 101
(br 85
(k 7 12 0x4dc8bb269fd1c445a2669356ea54376aa11966b76e2c71392649aa853d1425aa32951394a66a4fe32bd6e858a167d2ca5895151ee673141829639368a4c8c88d609494d519508a395a1e53f056884eac411b3f8ca5acd25a4fe32c180acc809192648ba85016695109135a8e57c650b08cd1d0b4884fecf4742d333504ca7d199aa544c9428cb1c4e67e4653596af5baa3)
(br 155
(k 7 12 0x131a9ac5664a5195eab44667a50935ab8da2324a51937ac5469f0629429f0a14fa52ad9aaa6135465429f2b692cd1464657ac914219a50aaea2a7ca6b26a228e9f15b50975abab66a1429f88b445a6a6a0973a488cd45a22c4459474712950ab448a26a98b151a7e6a52494b142453e5395344d164b547355eb745ca921922bd2d4fa8d8a116b127da2d9)
(br 185
(k 8 13 0x2f4498e6c70b380a82b68325b355536333f166a885eecea9b160a27c51b1db232551465a331192141588c552acc325469f09f58b460231c4f8a35e8c9a0b1456e7f196ec94346321513056651d1c5ed3e1cd2627c73c18d127eb78715aa3e4e0a2d4734fd9321c3999eaf113bd913c9a7c9f9474fe3288a8dbb3514e4f85ac5cc70fa9f67c6c8573f498a718e889b234616930bd31acf2627e64d31bf93fa3b444695f170b5284a553b1ce613116335688569b2b1638ad3257aa7080b766a416624fe26a3a7c122b18c88551e0ab3bd8cf574648b99a94e632929a94e678d9414829ba8cdd4f237531a8dec33ece1e6f68caa39f1014b5926c8a4a32dd2da8cb65261352c6321bd929fa38bd53cfd463315320b134f8d920a66cd44166ad15784d632b14144b602cd23251d199ab456647)
(br 55
(br 215
(k 8 11 0x44ca9d6451c2c6899ea9e4c33c9136652a9d8c4b56622d7a545354986c8d7590d12f6a634567136784f91349b461629ad1166b1aa7792baa9d542cec6929193766b49c1e1c49935344b33985a60a6ecd51622c4a4fe5aacca3bd8c51270bb1d9c6e992b196a27db213258b74d95184fb64648b115a951199caf5ba255b2a3359530d928dba8ce0c295196c860af5ba6326d26232a99264654612651ac451ab5ba9f1134f96749b46173f)
(k 8 13 0x19ab34592d5188b13e4659a64a8e7e27e4d5574fd6651c644fd46c9bd91959cd1b1c04898a146415ab18cb4450b1d263251918b170a196a32c751b6416a62cfc5a66a8b1354fd6245e4c62a326897b634996764ca9af73f899193140fa62ac53f351115266a8caf44fd195eb1d46dd1ba688dd4d88d2f51640462b748599f31116c1ab62b667ce5016ecd6a615e8cc94bdb18bd2b4509829f13e62c043162e232b125aa563b640da5acd52a6781e66a9fac442ab53e22335293195eb74b1a7e17aa1a484f95ab185aa21224656add15b059ab452627ca5162c12325ab142c632d12ba2c49fb388b498b6a92a9acf352c72dc1c156787))
(k 6 9 0x192d126c8b20a4588593e45c95a3631a2315ba544325b30b33e62404d115b4f9a280b766b5326a629a23d9055e93e414c5347063459eb3)))))
(br 133
(br 106
(k 6 9 0xa12c4a72bcd126a05b89a84a5142b16bb1c1824ba85ae18e975698725ca498e525a3256e8ad14256b1e5a8b05b6491128689b267a9b)
(br 108
(k 8 13 0x1132c57aaf0c5344bd1a26f4a894b449758a7c5084acb54a28562c70b92f49350d3e0de4ba7d5a089b1d62ad0934fb7542334cf13e2849724c4bd0d8eb10f23046395eb1468b14baf6322f497063ac55aa1988c12e49315eaeaf42b51a2c5424ba86c796a2c498ad2e45553f5765aa512d469324f84bcb54a4b5729563a6c3744c65a9729866ab4c53589527ec51bab92723748d2d6862d8d75f02b4f29f18b3f949192b4b998858d55315765a975e84b6ae9718a4649fcb55f2ae4fe5a97569ac4b4a54ba6d8ea3)
(br 104
(k 6 9 0x4fd9ca11132c44a96d3edd058a9ccf1132c4de286cd2da7dba8b162988c92b4306229f51f0a3e9492d2a4cd686222952c526ab)
(k 8 13 0x2c4c1568b148c642c526314c951849d5c31526b51628898a157811e592a3968ab2224c94328562569561632944546cd12227e88a4536163292e31151b1429cb62852e2329512a589bc50a5d2624d1361c4a87324d626f4d956c19aa7caa8a3569430815c95b1314e952928c83b9426f28250a5d5a2752d4fd4ea36494302333f89e6cb69b18250a4ca34f89519260d0c8c92a9305b286861674fe5aa1b24a135a8d56c712e3c8b4d8e9212e892665a2666a1325b162978c86393f132c6522332d0f2949294665a172ad244675f1531ae22204b18c8b194a5d4613f53172a3149266d3352d222499499472d1132d8b1d252daf8b14bc642875f5194328d675893557627294584fd63194a4183479aa52a4d0c96858973291aa8d56bd))))
(br 81
(k 7 12 0x2a2a9a7eb11191fc9ca9d62cd27e0b6204966931d4ec926e49b5624e7e1326794b354a96755d3f14a5b2a73725d661bc9764853cfd9b0104bcfd3e4fd5d5e93f254c72f52628494a72bd31d9edd2321fc9fa5a972baa9cdd5a5c898ab4916293f27e54e6ead4e54e27f2d13f96dcc359bc988a7dcd5d96a5d8ed9)
(br 77
(k 8 11 0x56ac48d15b5894a48b1467b742d5926aaf63248cb545acb53162816d26c5379310969fca79bae498a02294dd404de252b15d4a59bb1418b0546a5a1ac936e8dd5b416aa7bdd766ec19aa7c58824d623d504a58089f27e9b86915a791268d58c05823044fd433113f46860cdd4224d6b3527e4b446a5ac19ba7c0b12866b194c66ead6aaccaa8d99c9921312e54a6ece41aa8d53b24b619e914e4c9096a94dd9c846a9d9216add23264b553e5bcd8b927e25d6c1a48d569aca988d6ca9c648969fc636ca952ec7)
(br 89
(k 8 13 0x2ce9f29206fb3ce437a864fcd250ab632b1119588ad2853ec11622aac12d2b14f896a7eb156b1459450a7ca514a3890ab114a9fa4dae54c4fcde93252a49264b13e218e66b0e23fa2d5ad11054f93f58a5a2c57113258ce48289d2c52e24c9f2956b356894d5442c6ae5acb44b96a25cb59fcc44659e16d4e16b3f2bc722345c9229f294acac4da13e97b8cd58a0a146a630516d46c652d2baac93f4652d9aa5c5766b3715757e32969534d5493c8488fe6b0fe8b46ac583011459a846af61428b3db067f6b82848db3cd4234fe2927f24c204fe49a5b355094ad708d9a8525673f87f49a84a56b89a975416f767105bdcfd3f9b2d93d27eb5142b285aadaa79fcd4d719eadaf8236d349143312bb350b52bcc18089aa86e29f0f25a8b50f250a7496202792342766aa13589aa848d45ab66ed5)
(k 8 14 0x5794e9c9aed107f6890114ed162a7c638d74f89f9b856a0add19ed9067a56024fb14579c44fcdc3157a4fa5c7635ca515e5299e6f4dc0d94bac4a56bb1c4a4abc65ba315b23448cb6494a32dd4ba6ebd15eac284dd608a76284babc31a9da21621da446f14a976386f0c5344d6971822d4c112ca768cdd3e730a567880b1463538dd464244b59ac053957846c0446b052a4d48d1d44d519232d1112c557a44d75e8d917a11ad953ce4989351ab195e92d28246c154ad7638d12036755c3067e4794e63157299fd3e5b0a727ce23f8d127d82294b114aa714a3456297639654a44fb5cafa6ed50a7af8ad29e32d91359c8589428d948af26e9f8cb757a8b))))))))
(br 161
(br 105
(br 106
(k 8 12 0x2ce9236cad09b5c8a12b458accdba4d1e32594526830d64cb45c942136ada8ea117aa3ac55a1b65ac74ada089b29a51c596bf9b4daccb297ba4b6e033509b22d622e4a2926ad6d935284af1169a82855ab1b291349598b2ab6ad13f4d549599492855b4d26a0bdb5d25620da976dd1e325f480d44b496b6314959c4c59563c6ad25aac68226c96a92db292a0c35933713f162814d85a562a1458936d84c9029aa84af1122a6b11429933ef749598b32e44bdac2e75159860c157b7b2d63a22e5257b6b18a5cb6c2260a0b9b2e048f6d8db2925ee7ed7691b6b5059916ad5082159e5acb182ace9210536ab57b7ba39490adb494257c5c43c359331)
(br 110
(br 104
(k 7 13 0xaa9294d4d75b1268b13f56d2e515260daa2af45166aa124d16b11265e88f26692284a2af54917aa4c755a2a349a3aaa524af058af4a1bd98966d5b5945097b7bb496b4708ba4a831d9a87f2bca10bd2862e9f8a3a851622ca6b12566e474b3d0426aa12cf6fb48b79fcaf5cac672ab)
(k 8 12 0x9faf69b15ea491358d6c2d51e4e67e2c49f8b547a6632ab0ad2e415b2958972a14d866cdc9bd04498aaac543295593715e9b13f9aa6eab3052a0b4e2d62930939fd24505622d280dee6a5143fae4aa89ace4adb4939a2ac652a145c5c5c86092d1d48d5ca2e72aac345a4a3d9d0e898a38feab518972bd5b1723aa3a1fcb49735b0db4556a2c6b949aa8ad8e88b34856d160aab5891d11d5aeac3f9492f365a2a358228c559467115a9913730d565155ac1060a2e926b9471461b517494fd5ab18c8a29454b851ca6b946546b128a4bb043f90d54ed21295892a8ccfd0d51e2c56a3228c28e529fac572514b95083f96a611493f86b5be8a8d60aac2c4b99a9358cd6e72bd))
(br 134
(k 7 10 0xad2f494889544a10a19ad4e7256ae4949662aca55155ac1252609425253928572c913a478695594507523d067f4b8a52b452a5d0a4d44a55a69295262acaaa72931419c95364d9d0e2b43f95aaaaa36554d9ad1)
(br 104
(k 8 12 0x35d1d2f79d55456d15692b64792e27e97428b6ab456ad56749d9451d3f55abc55856e568a3348b112bd2b456acc5eaaef749093b2916596261b645d9457c4d2a2ac5295a55a4c45d96da2a2ab5145eda428e8b5885890aad599577ba4cc45255614abd2bca0956d756825557732d22cef749a3cd4162b3a4834ac526ad8a4ac5165a49fa4c2c67eaf558ab465419c94924cb295e24db645ac42d52657aae6b01)
(k 8 13 0x5eb14135a4c65664a52d5689b62ac45995a4d426d6b2d62b042ad7a2cea4cc459e6257c5c2ce6b1493faae62bd569512bcb4af58ac928a524c52924ab0536113491633709ca9aa19bb3450850cdd9a955595551549142a4b0516079b3a2ca4942214934d949ada544aab6c59a83f946608b14fd9b2d2ba8ea9259d692d223ece9fa8e5a2e62ca9ccd495d2a4d8214951cb59aad1692c45895a5d49b15b61428b14d4fd0220444a3692db1492e65a50aac5966e4fd499688ba2ca4aad42b10fea29321a48510b455893525a9aa14a10fe11e8da2d2556c1102b3ad23996a57b156701)))))
(br 97
(br 108
(br 98
(k 7 12 0x5ea7e86cb48b9599f91721a5acfebe1e428cdb4f97b3f1470d283174bca42f632a08bd9697519359b98db26d2e23ab53245aa3264df4a1afcc413f754fd83098dd6f6b1d1c80901b1a4efa668d61054fdd4af4fc11e9fbdb6c6bad8a31461ac934fcfc51c353737)
(k 8 14 0x11715e5653d4f9495044b54628cb1147599f858a869329858b115e5891c4fc33e6f8b579466311951917588c15083acdd2a41a349fa9228cb196c2d165055f16a2d4acb04b13e93f235421428bafca42f6d219aaf2f445ac51b37ad8b505f25d46c7045ca52d51c3536dd14a4c57a2beb78a349a2c2f45ed64b16ed6e7e56c4a962ad93628d16c7162ad90529516bda488b8bb5c5251327ea322eb19486dd8c6dd1d31163398c8c736d8527aaecc5292a739a0828cb1b185ea5c5ed7e730b11667a8f5d12a4a5470d12e5e92a26d464e56220c4f8b1a3a35b7499684f946b509f2c6328b14d4f88b4689b27d6a534bd4a88b21a9b518526328b26d63470bd22eb145b3cbda7e4f9635a8bad34b1d052a58d6e6eb9))
(br 106
(k 8 15 0x2b29e8359269b56cdb15f898afa493fc084e96a9b56cdb80ab4d719b478c95916adb169afd6e83351022beba58d1da489f22c59b6e6a2926d94d5b172c1a08b29b73506093b7b0cfbda2d6657d2427db627cd649ab763049d8e9236d021164dd253550a82ad151b49515a8b32b59b478c95752442ab6a3d8cbda8e9b2b6bd9ad93371924c9729e8ad6694d9f8db9a8d736ccd0c750982a8b26925754917236e92c1a0cb4504d75089b5a8c764824e028ca5c464b9a3ad4a484ee4e5ac96d9474046dad24892d5aae44b8db4b6bec99e864ab51913a48ad6c5292678c149a6e0b31)
(br 110
(br 148
(k 7 13 0x2d4a10c145abc4e5595c8509332d2bd92a311908d57942cd4144b502a34f86492d5c93950a8d8e1735928cb28a3a28b928eb2b15ecfc40982668932f42b6ae4da2d631714644ca35089b2bf5b20aab60822eb62b68b23556bd58850c14a32c5ae182cd116116ab5eac68f3517b4590d565463260a2aeaca2c0b946c7482a5aad45af562182ab1628b28eaad6d9b49)
(k 8 13 0xc917a498bd2bc4598257d5c9ed768e51cada8e2be3ac1a0846a84588c749959514a4dd57b50a6c22c9b5099b57aac26f26458b7d26be11ea12bd575b80cd42b57a9a9452b693116af0a14d95655eb73580867a2c519169b1019adec828c966a3b6ba48a4a44c1182baa54b12baabab73543683370a3576ca2c458b5e6a13255cd6021ae80cd431d47668c78eb26921829f4349eb1e832d15746aa6232bd11ac79f959868a126a8eab2baaf45096c284ac962bda3a5c1ad4733d7b37bd84d50558a2caf90da399f2d0d6af93596886a2c9f9ba842da4d3651d655044fada458b1334b7d24bdafcd6b618258b3482a2c39916132449ad472dcb49684f9168f4fe6aa122e6ad5b9a95b0e6519ae7eaf1169f93f16a2451ab160845d1ca35caf55739))
(k 8 15 0x106b32b4b0af4a49374b58a9912256b042b68328e3218d0260b2426b295093f4d467835a4563498c82be6a2c69319568bd4d44f93756a64ad936b16295b1570a3b7cc55adb06b98a931764c1457826e622bca19bc5c988932866f534a856a4caf11663cb531ae92d2ac29459ac66f65566922645ad742852a8d156254db564ea58ab49d126284b6ab6ae57c1411650ab49d48858d955ba28afae845decdb1735babcdc236ae264db4d9572d9a8ad9492c9631706b51c53693199b8c796acc26e58d2632ad6684dcdc2846b4dcc4b1946262a3a484dd765a5cb6c15b4926e6215a4ddbc55f06b7d265ac76495d55cb9c5c57acd2d2ae5992d24db7311422665a64d574b5b6274afadcd58b01))))
(br 109
(br 106
(br 150
(k 7 11 0x102bd21ab5264526324c54186b249f8c98cac4233476089758acc648874fb142ca7f1313fad4418ea20f2645d1c1d56b1d4d88f58c8d0aed94fec90814c4ea5056328347af9414669ab5539731b28328e750b320e8e990c58e951a3a7e1dc41b66c74d4fae4a0947988aead44d8b14ee4d4934859567a3cc4a48da63ac632ad)
(k 8 12 0x364c2d042f5492a347688bd608c1546320b960d042e582a8d1d6a1376f1829fb648293a9f9825a6a34964cc44656a5891956c2333fa6b657229a4cb6493568935458a4fc474eb5709d56ab6a3dec5ca2d3615abd162609ac14d8cb3692a8e0cb1a4c2a34926247af6f6233692a2a0ad6c7475989d544524bd459494e949a8dec23446a2cb299297a4a3b6329aa4880a5cb5326625246c95a64d36333f53cdc17b7d22da24fd625258227e9352458aea2f67ead11658983478c856c6460d056b35))
(br 108
(br 150
(k 8 13 0x955193ec92ba4fa6c51916c70b54d895518c75e8c752a3b3109564895468a312b494bac427c9712aa36495d2556a28c8b63d04ab89fb189327c98a52a0a6f2613e1f471ca8ee972828d45b045cc876699123b39b785ea1ec615a5ed945a9395ed861a4c451a6cafa8267ad4b9ad6afb1cb0af6ba29ac708cce57a2caa32358f614c4234b9a8e6e19a8b28d2eb19fa9c4e6cab0a522f41d53eb13c93f4e4a4c74bd136b12ba40d3420d366395f9c8c15353f4146894a6f4716794ce494e4d3f29a94a0c3891aa727e2631d1d4a0ca55fc9a6c94a622055da0a8d6ab917a828a098f734dd1a4b8c98688d28293282a30664ba6e9b5a94d02554ab4c16ce09ea960a94d9f269f96c5199b371573ba5d3ec5)
(br 155
(k 8 16 0x4fb044f89f66dd4535292bab55c96919b755396c2e4ccabb7d162cdbaa8c2b51a5f429b3498a024b91a8bb483891aa71629b0c54d88b0c54b89caf4b77d5398c4a44aaf54e315371319258955be88eb1294e2c5ea9cb918b7d3c91945a8eea1723b8aa44a6c9f60dec6295b5c8b1314ad1295aae53e0bd98d4c9ca328d29a5356ab9538c52e4314af8318a930bd5eca62bf314a716a751cfc3376527e5f582d1ca553bd8c52e59d25452529c19273f5189745d5c5e9322c2b2a82d2c64a0d6e524144a4f24896aa724d9e0b941927294f8b562c8091758a82ad15d80a824752966b14948bd419295aae54763)
(k 8 13 0x5645ad04aca829717282858a9d92414c93068e14660af464962adb2a820c168d063b3913e519a25c88ccfd4e0ea62a6c43a9ca318b05282588b12cf415694162b244fd4e1dc794fd463053f4dad6be13eb92ca102a751af442863af522a0ab44fd4f0515ac909f13ea0ab41e5414fae44fa9ec629b199fad5060bd2c4db192b6505820a343d257b1624fcfe325aab4b19169f82b67f191c53ed12823b97bb48869e53f51b152f291475693f28e792ca975e8bd25d624a4b4aba2b583415a8bd2b2a0967af8a356451d052a8cab463577519364fb145ecd64db045198a539628ccfd9331)))
(br 128
(br 73
(k 7 10 0x12ea2a33634e44ecd4558ad8cac48cad22d30527e9bc6428d519bd5cba565191599fd353ec509b51491568a53c8798c82d861b1acd2e09f9a9639b89fcd6321a49b96acc8cae62932d0ea45cdeae46522ad4683091ab3131c991648ab556c1)
(k 8 16 0x98b142553560ab4629355693556d2f371513066254d5d9bb2408db2a3ab32b66e19ab32c53568859a358227451ab429d4737648235195991956cdc26e974656629c66c6562d109915ab18cb0451860ab662c93bd2414e9551851a5425546adb38535729514663ab6ba132a69fc51ad34757459e9b3f27ea73261a47751d46ad4f85591a11a5329b6955ca35995a8123a272815995a952ae2e58f3f11d13f4d2c5664e49f2c55b496688d2ae9f8b0accc7b3a0446ac44c87f27ea36484c9fc9d28d1a28d2e9f628295725b5cc2cecea4e342e6ca596ce0b34692f399a93513e64a6aada489929264ab4b9aed5c2d916c760cb416319146c9119488b1a2b046498349193579b8992ad0515b193144b9658cb466a28d3f5756d27e466baad086a3a7c5c855ae4fe63b044b91a12e8711a994fb165a85))
(br 130
(k 8 14 0x9b97ac512d569354dc98a5215b314a527571295a93f2d62b04568676cf615563a304b695a8518d56d9d3fb28ab13e2b557672c2b698b3fab85690ab319ebda49410cf216f7292c6bdc64a0aa373155538b32f52217a9329cbdb3e8b4916a629492d4ad6786133d57579b82d4fe62a4cb391659c8bb2af5490c1aba3a8c95762ab464c8b499670868b5ed1e625cc94d5c2f573b48bda4983479ab4426d6a04e8e3694f4d2ab27c5aa6c4ea7e96a8e6209fa8e62bd2a24c53f2d62828e7e4fe9296cc496d454e29b510ad2d485246ca2153f2917a2b6929f949a8cc5a2c9)
(k 7 13 0x12d3155113748863ca6a2b904fce65a568b293f294dca748b242ad721dd5a04bd5d3f2917b3559b04528beaaa9bca53e27d2e64853aca1236998b24609654e6c7192b646575516ca466e65ccbdd973e23365b1864a636554eaf375e8bd060a7eaeb508756a83351195e8b5abcdd0a1c4c52b653aaa1a66eb50b6458b329f264e45957b37b1c6434852b3d69a0aad26d1)))))
(br 133
(br 106
(k 6 9 0x96ab4c91199eb1c35c688af5eab5318c85894e2b4c157af4589aec796a4c344b151d5a6b8d7989ba51cad28e6b95abd1132c4cd56b1c63cc4868c756b665a8b)
(br 108
(k 8 15 0xa69f2ce9fa2c5293e9321aa4a7ea3050ac58e498c74d85ab24468409628f6e96a24592bd0c99f87745b1d475f15a648c9142b90b0a8ccd326333f4f8a335cb91ae28dbb6115a64a457a13ecd24da2831195189328c58947194f851b258e3245967e45b35598690d18245b1c2b4b951916bda4a5c5689fa8cc1649673242850624c5c962a34bcfd3e2e49f554d715a12ead45b0412ea39fac57a2829514159ccd142b1af8953345693eb14ba2c2949f4a94958a4c1379baf8a1293412c42c4a094eae9f4ba8d8f2d17a64ab22d4b6acaaaa3212aa3afab45194a5e95f58a32b99f8b1594c9a4aa7390a35e9620ad51af5062f4b1051b1d4a15f89a2c1d6bea35e9632d4b9414b542083254b14fa6c4f97aa35a8951329f31c2333f4b52ed29422d2bd62a8d9331)
(br 110
(k 8 13 0x4594655eb227cc91263254213aa3146ababb1ca88932aeaed1182b7ac63056fb2a8a58ed2bdb38a31935f146326b3571a258a4c25d3e2c4a3648ad0b1b36cac9afa84475562e5455854658562bd9f88eaac4f956b9156afaf46090f5919209d50aa2c92e58e5ea8c1428b0fe93688ab2cf5f5557ab1a4ca4284950b60b6b9a0942a3649670a35cd046694151b24163572dab5162a394cfd3e19a51ca428d734112a9e8954f536292a1143411678ed4546c96385c983650a12c67e13e4994655d8428d7369b3ca4648ab0a1b3a8c1a556b194d257b2d1575bd3255949688b9143292ac43a7a21e52bd17a24d3eb16b8c53349e962bd12659d7a2acb1a0b044994e1434112a22d634955b468f35)
(k 7 10 0xa3a6a94af453a64489519697ab925a0b937a844e94e9194b2427e529a97a31c60d7e5a2529ca855a143351692449fa85932914260aa32d5caac4c850982a75e8c12b44e66a15150ce4ad94ae65a8b156272aaaf45a66aaaaad9ad1))))
(br 77
(k 7 12 0x8ca5a579bac125ac51826294e19365cdab62852d2c4a729ab525a4b6025b55d9bb0450a5ac59aa7c649294b6ee35453a667e4e52d1d5294f93559d3f49855cfe50ae45cb3c59d6b96b6456e7ea484aab5b2142ad6eb243254e1b3414652d56b55065354918c6ca952ec71359b88d589574b5056293f09d4f5425acc446937505422656b3505c983315ac742d66219f352c457e6b018cab5aab3)
(k 8 12 0xad8cac467abe98b444f88eacb37589a260c049b99a4b456a630150b543558268d748c8d596905bdd9c1229f292bd31e5231cbd1ce6a17a57cd45e8d92958e2cedd4fca4b75b08d6c95d54dba6381b2bda9cdef62c4a6abe29d31a98b2c6531aeaf435d2ec71aec58aaa9ebf5b4981c5a255cc76aa4c355275d14282d4c538d119a6097a97046a3ad5538589aa4c57aa7dbcdea77b2525a55d2d214982b56bb6faf88d29d6932ea2d7480aa6608589fca7688a6d24ad475ab7b9bdad668b))))))
(br 169
(br 105
(br 155
(br 106
(k 8 16 0x9fc850d0fe19acc4b890b3c0fea190aeb4759dec2d56615a64d04af44424d5a64d940b53255a7f33eca51e2215acfa4dec2b47b3f8af678b3444afc6a7f6b90827ead90a045087f3d8794fceeb358a6c28480972a4acc599b53d5894928f11668b32caa49498eb3ca78b4a851119e33d6749bdd1c9390a2c2caad193712028117256a2e422b5115ed6ca49064852e2167e2e34929298af68e44488af6b622458ab526db)
(k 8 13 0x32436e22263495692125542059decb55189958c449092116d2aa162824ecaa4c844a96648516b1242db608a33144093958acc6483f99eb30afaceca88a2d62a116222d5a19e3d9b6b5ac5674966c0422c932aa64db54a554cb1268b5e8971d49d16aa56695f2645993947526cb15baf95b5ea2d6207d5995b58a5c5896a936d862d5baaac426706a389d594aad2562b315b58a4e0232422ccb49af4cd17a49b6e1ad12026897228555a495f1171708b65af4fe5252a0fe88af5462050d14980a555b1464e457b4562cbc188b1115247f458972bda2b11a31d4d59a2b4b12e4b52545a95b9caf67add))
(br 163
(br 154
(k 7 10 0x32d7b3930632d7ad132a67d046d97bbfac22f4af32f1232c579b665dbcada637b5c8d128d7ba4dcc58551629ba6685eb767226259dee93050bd6898a196bdb39615bd731ba6059632edf673f83745eb2f2767a286895ac559eb769)
(k 8 12 0x111282b917ac917a60da22d2dd3451e59ce468859a22d59e8336d349bd862989202b9b9d853d0c9688a132e03559fc845e98b0d16eb2cb7d26825642f616515976f20232cdb5c8c5a84a8b15933fb98c13358932480992a4b445e9a2ddaac9432d82304b1338b1569110af4dab42c4ad9097acb64850a54db22226596c5196132b332f36b988b36c21562b3aab06022164594558af4bd849916ad658db5b45697acbb48af36ccb6496d196116ad59dee9305688a2a42b317b0b0b55eb6c2237bac8a8dee926284ff369b22d5b051b69fa8b410b336e022cabd5c9055aede484db53c47dcc4b93a678bd8e94956ae62e69eb3bdda5ab31))
(br 159
(k 8 16 0xb334468a1468966a118b5097a8b13a5197a15a68c950adb086dcd4617a77598202b382cc6d626228ab1a0a2cb8a62af0b14595e3317a4066a98a8d96172a31315caf5b617ab3105b99667b10598dac5c9354297adb2b9112ab752636b1315c9354297adb21dbc49622578bae7459dc492abf162aab1c949a9115464a8524abd6d939272af2e2a3101b9cd597830486aaaf689aa6ec2c868b6b46425186a98b2143488e2d3637490b46160c180ab416b8b9c8ad47906d16d9111170114558955404ad90b45969320223ef63353d36d6aa2865a2c8095a2b5aa931a2af0b2a82d19c89b21aaf648931269b0cb669aa8b56849936a132e039b10166850926ad405aa2bc57a24aa95a93405a283908628b956542b10d5a096532e02ad2425ace66b5b)
(k 8 13 0x1312aac5ce459559b791d5792e2aab39edac294994f70665c2f67298ded462c45e962b319aa30b13b8b15793d2e262c154731b78a296a56b4440682b792a2d292a43412424ace54568ac44e5ba16282d15a2bd49b2c65a9211a56c86722aacb2aab3a2832ef75547432e8b25101aacf59a4f497106a10cf5ae6241a3ab30fead6a83a90656c95ba8b30257880c846e99244b06b5d24285624c5ab653f8a2abc255ba86886cc6d74905c92add9c856b566365678c5102dd499551626ad9c9cdd4cb2636bb79454e4b2b3ef69b))))
(br 133
(k 8 16 0x4e42bc2bca1acab6aa2bd6952662c918a2bcc514245ab6aa526ae9ca634127ad50c9346829e8d19ab742b456906cb13260565a695b391b66297b316c93108324caf32db321688c5555310a6b2eaa98a848994f2be56d564209356c8542d1a08d911398dc428c4c9595b6e29b0adb897ac52e24cb2d1d057ab6e25ecc5b232c8368d549eaaab68c728e3a0c9942ad6ca6cc998a50a8e635f6484fabeaaa5d356ecfc345555a955263696485ec95356e89a9316cd044c59369192b897b554b89ab74db065b764a196dd9ad5c39839b2acb57dbee747)
(br 109
(br 155
(br 154
(k 6 11 0xbdb041469d246226689355d79688b327d4760a642455768d2468891608b128ed1b48cd0b3c392ad108d5eb06922b6c53057b2b69f51ca49265eab532971826690d2d2c56894d2f5aab5)
(br 77
(k 7 11 0x4443b88567d5c3b8ad42c84a4a2233eae9fa8c4c55a4458a29288945829712688855d8aa514762ad44c5115aa9c3aab59224d1132c399214996a56d5d830519e828a72e6fa45864ab4ea414cf051ab6aa3ea9c67a22a4db482b163a4fcafad43154e9798b6413e93ab8d94467e16a93090c06a220c4fa4eae2bec1c449323a3ab667e43d5886b651114ca49b3471b2a48d9524a6a7bd916d5)
(k 8 13 0x334d53044e9053559a20ab3609629719a29ca3acdaab515747a62c91a260856b051233480a8f512faa8cc53229acd6c84b58ca39cccf10a5364a246a29f29c98aa26c92126492aa285306539b2aba5602a36489317b3f093aba2351222cd2225e8d95a505be8d966c743045e9b33fbeaa33122215b69095a6b2493ab97b254b95f534ab99b0d1124c95164c1482a624859ad95ab14678cf24d661926956c80cfd4e3048b568d551c265aa6094e5cc0453b26a2444a3a03512aa88b358a19ed92aa56c16da29c4f94f512bec12aec5222cd29a444ea5eb564a29acd111292c16cdb63a8d)))
(br 163
(k 7 10 0x1352629ab143345266ad159a0cb0a82a88c10c1b0b166224cb4b44c19adccb6aa2484932f58a524bd9aa5c9a9826c8d50cf4166a62b4498b66820c598b66aab51311b2428d953a5d3626292e34852e2a08b198a4b7324298925429315ea5d8a24a33ccb98dcea2c9)
(k 8 14 0x4f462856d5cbd60951315a33112627227d395995acb2f5822cc9f1662f58aad68cd454456a72c1988d1354d9a093918331aaad4928d9546725b5512a3212af259e83b9969b3042769265d4662c927214649b14334995658aa712613ec553d84568336aaa72b4bd62d6c3445995ac149812e9f66b15b36d90860a6c27d2ab68ad444bd4c9572f6b2c5988d1126c12b5594e66a4c4990b0b1642d94e4888a72b4b96a8c56882b662c56cd0426c66b14197715358a536db1d14e62cc5b3555a9254c42b42c962a7478ad5b501aaa3414e404b1b8d553d0e75b9096f2e2808bd32ede28d4f8d2c66215551c04d592b1462aaa446de15ad9444cb496b6484afcc44b91d5553141c44cb53a6d933f)))
(br 77
(k 8 13 0x36456a842835b29daac903fa85b26aa2c5a8a714f5f314a4d559214ea52c4b52aa62853b151a59c2c9d55ac96c860b766a9516a648c914e62cddaa29ccdd6e7e4dc32e0ac53542caa132e0230672dd9aa7c3f99e18a6cc14c95289cb7572374994156a4043154a3048d53c1482ad41d56a4e572dd19e50505376a2c924a4166a5043060b35ba8c9414ce20aa718a939fe6cb627e98b24dd20a6ed44509bb35418d91b2a52926c905262d953b252ec7058cdd823060a0feaf9659a93e4d53156cdc4c87590a62a0ad4594afa84c1142b198c15aab3)
(k 8 15 0xc9364629b23166a9527cb799e13a669bb354ab0c5889f6a8a733c50b55555a8d11a3651314d5a34982acc6293759dac3264292a6e06ca9d3d64a8321494509926c9572af4182cc498cdd8a5042cc5ab4663050d192b76a2344a116213a46acc4e91a98a7cad4e582294932649f292b4ab5a30503fdcd3f4f82da7cc3ce541608af2722bcb1a89f49c926b7d9ca168b766acb1ba2e47b9085356a36683216282f67280b7480b166a27c62b4427d8a731a24f53f1a3055088d1fd6a34423d8227caf68cd5ba5b49d6c1babd5196619a4c5a305068ac64adda88a1162668d15097b0515f808fe5eb7430f016899a1a29bab5015085897b874ddbacb20a2f5bb5b9a8d53646c84054e49b54d950cdc6c9829ac1450865cd53e2e58e183395eb751a8b)))))
(br 173
(br 137
(br 167
(k 8 14 0x14118e9f94168c946c9a32913da094d8093d15957cd356d05ab2113e34e92669a231c9f0afa2d86ad504d36acd4b88d35064213e69b44aeb765206b6393eb8b0cbb1aa31cbb688b56ea4c688dd50d944f9a68284fdc5396eaf482d266b792d2485924d682325b234d35828d35749c8d39fabb251425caa24a6ca2b5395ecd5bb9d27a31c8524c9e99256b668231c932f46397add928dd506521054fb0c618994faec6389531c9f46a4c5d9a64a60a6eaf66ac5)
(k 8 12 0x50b2ad9b8ab4b3ae2c6b745aae252592149afb26ca09b5695562a36b20bcaeebf8d08d2e6be4cae2ada097116264d94304c557d5b59808ad2ed7d5c44697a184af56d645f4c52b6b2c917aa48b9b28bd2928cab6b2d331a2e38d56d05ab212e6698d33aae231c871226898f716e86099ab8a2cdb344b8af4ddafc9429c46b16322d5321ec4696ca0a32c334c27d8268aed422e39b504dd1a2d3176699716a9716edcd5e3457113db8b144f97662dcc5dae269c8430c8d2e5bb395e85cb546ab4c4e5a25cb76cb35))
(br 109
(br 155
(br 105
(k 6 10 0x172b4a8b013540ea992c5aa4643b91ab4c058a162775a4a0de50d688d516213abb86b46ca9316a4fd354e8b51354eaed8a2c22af1b3f4d5212d5731103ed55622ee534b4d16cad1868ad2e5aabd)
(br 177
(k 7 11 0x2024968213ea099ad915588c16522226585aa7db2c2ca4e611155d6b291a28096b2549b1429cbb192b94192613e5dca4888b58ba52c31a2808918296a936282e6231746d44c585eb0ca2a4a93628cb0b9aea7ed99498720acb2fad9a08935e4a0c36cb19)
(br 185
(k 7 11 0xc1352d951c62c0446582558c12ae1a2656921b1921a8d568d921a37aac93659015c5874fd4732c9f8c93669a1ad325460a9f629cc5e4b291b0d559352b440589a6a8ec54f8c515b1928e970a8dc73e5c74ea3a7d877b13a8684151a5ac458a11ad95685ac448f08d2d6229f1194453e3dae4ad618688b4b457a465b37917a6cc35061565aad319119b488f4351aad2322fb1526bb)
(br 193
(k 8 13 0x770b96c935aba7c970d91ad8a365658c85f2223599c8698a65d1d3636480a4aa8b15550b96c996674f85f1dcb12f42c6225e95c52a6d2f7b0d955d8a44452b652e294ad4f9cc5689d2a264d5d8a14d4a572d955d3ebb08d2af3525c6aa6d5a2ae772ae233296ca7d7213ed91b2cb13e5691155b44e61b2b92a3575da0c233396598a27ed91019ad5d5a1ab2517d6212280b148c87762b4494b3eabb64e62326288d56a3c92aa23768f9fd7d7693)
(k 7 13 0x4fccd252a693f5aae426c735ec6f27db20ea4fe7d7b82b2c173818ca6a62af4628b55cc4445af65351a404cd629019ad5c5697215a659cf3e4fd351cc9aa2eae0a52e5b25e89b2b4a8ae4cbbb82e4cba890192a6f3e670ad4688d478bc08d56c16caa69714066a9fbdecc6ab0e4297aab8bda6d351b21294e5364fb661b195c86cb346caea28b114edec324a6c06fb8755d8ba3)))))
(br 163
(k 8 14 0x60b64d1314cba0880a14cb9285698a355054f956850a0b461acb9adcc26b6966a4a4d7264d53a5a55f26b05ba8488cb5a9396cd9d559f83250a65b265dc9535b982839b59e333909fb3ca6c68314e414b5949052d6ca29ca68ea8d0b4b166b0513f8c8c14fe4292ad6e626abd17a2ab3f5dc643f9aa10db1ce44dca5b2b541855632d120ac52c6a74b87f06160a7f1916958861235830155a4c6290d31572172c14789b24c809b28f3c89355492a6a8db9963555064b93f50427e9762ca53918a86b34d55a9410c56acfc65c95390c56cca592c3172b4969b39350ff4942880962d511e589415960ad126a92b15262ca46ab4c513d4d44bac55a5cb557ad3)
(k 8 15 0x55462d0415751a0c9436683291a2a4ad215b7318ac3a0cd4628ab6588ca83013564a20a994666a18a8cdcec62035f2cf0555466992429a2465967309ab460a1b3798c95922379496ab931196c9a246572bb23215ab6aed1a1aa8d92868a33799adcc4a63363418545415658a8d0d94458b291a22655962cd45e9354e55a182ad308d53167a314d90c53055b051aa609d46aaf51b190588b130c65a2ab0c23655a6595f2536385857e7a568ad948adc1b65360adaaa72d9468a091194b644a4995b66a90c158ab5498aa93d4a58ac92829ca531924a17aad26ac58c88f2b49aa4ac5a0b544d8bd444aaa3425e23294d58b056196517311173350b988862c165218b019adec5ca92344c5498ad1925db14b95ec84524d5469219e8ad11a88c058a49549594558bb58c45a3451260ad49b160a6aad5a73f)))
(k 8 14 0x34d16d518630726b38c34597334da3410d345a1a57ca4b748cd157a22c2d6c76768c942d2d36891958db3390b9d04a08bd8cbc9d9ed2d3689730b945b0c59d7a2b516d36a827d67c9a4c5a57a5a5a25a4b4d9f260ab2f6d311526f6d327a6691644549bdb0dbb350d5acabe364d1aa8a113eb534456b5526314107554c8a0a7cb6b258a2f572d9083568ad292cdb26bed5618c91923255588b44315925654908b4b9275f56b55a636461b74ac9592b26690c66862b66b393619a79b0b15646196a6898ecd6e8286828cabe93282afb0db3710cd13f67565ba24c83126335079b6c841b6420c60ab258a5d3e64b76fa344659a767a0d8e524a464d6494a825c99a3352988b4426cb6466c6499192e586d99c9612b5571a6b3b442e35756b5465aae3449330efa4668edd2ce59ee22acb1242d368d066b3f)))
(br 133
(br 163
(br 110
(k 7 11 0xa4af44f57a2c5a3251326a8c14fc51d9d922b29919a51b2468cb3e6d064bad73f4f8b95549e8b1a1ca32d381b3d744fc2e546812c4aeb06cf19142b386cad367b988b28567b5d257b2d2ce2c5963162215688d9d4925459d7d5a556d1698bad258634c9f1a24fdd44652a688c34fb3413f934985ac449516a2e4bd2d6d2d169d9ee735)
(br 108
(k 8 14 0x17a58a8c658a69625eae4cbb5a92c3292c90cb518cb61d5453d49618aaad45c98a8d13e6dab6e7410a325d622e49328c8312a2c4a322d72975e856ac541508b11266baf46dd0456a7e57d556a1695dc349f2d2db20cb695f5a61ac308697b8b9f95ea364cc42c2bd9f95e57caf6485cd7d41232afded8617a6491e6b868b34c5b6f3f19b1ce42b6e266a7e28ece28ccd26228d67b8987594c887335aa5ccaca64b6883b3ad73f4f8b69735f0c551a5c4c58a525736b0d511eb18c8cb2e692b3d8c5c6c65c4b8a92c15071a53571bb849ab4b958dcdb659ccd2c4b3a924990620d46ad1114c52ac50a34191a4c5494bae57b2d)
(br 106
(k 8 11 0x5256736c8358c2b4a759ee6b1a4c25c5ccfe421733f5e8ad11eb96d8a117a48532ad07590ae516c31674082867ab3d8d16137512e229ea299304b112e2b4b95acc5b61436324c66b0c2e67b11097286d25acc57b2d2ce6dac6096a9db763418293219fa042e65a42b6d86c919a4cabe46535a688f14c41dad165348710e4b51e996d8975e8b4cb490a045c8b192af58a4b447962930994d53f90a0490a2c4f6be1425cc84a4ac496cf632117194b4a198af55ad3)
(k 8 12 0xc3b9cd49f8c32c3639c8b1ce6e29aaf455971509735b6a29a8a730461946a15e81433d5ed8e732d14217aa12e66ab514e13f71509829092d30c608debbd8e72c91692eac91b62bd9b352ce126b56dd06e619b39b196152458cc5392ce2cf7b4866b731754fe935508b5e962524cb13a2755658dce6a274bd58e73692422d29d589425cca51629d55d042e569b38ab4fcaed9e825a6aab515d6989d5d5634a85dd7cab58b2622d1))))
(br 159
(br 110
(br 154
(k 5 8 0x59cd150468919b397d1a2588d1146b156851af4cb48c670628d6132c62d5c4fdf6f771)
(br 150
(k 8 14 0x5544a94151b2424c559ad862b4b8a82c92ad46554a11a9285869b27aab15a275811b3716493244499222a155a8f064f6d6c708eb038351ac29e8d955ece59cc1ac641a1cb9af864cf561b58b3dc464dae322c42bea3b2abb6794863e05950c951979ab9b363186639b36ba4af41b2832b25c50258a8c609755894914759b8d5f06116d91323c96d6ca8cb52ae24db25a94113c3b8f29d51e6c508490f39bab8bd21a5eae5465a85c9e4b522c5e972a36ca0cab9570ea79518a30d2b694c283755875e830a7a36c93d5556a97b185e96b712844f4d6c30954196ad1d8ed69f)
(k 7 14 0x554992e4644892d6bebd155b1a7c2aca36397aa4b24559634f951064af4a8a7e9eb6df4a4adb5f18e16343a0d7a2e53e6985eb24575937d50556192c723abdafd9d4615756a4cb38cb5155abd097499469f5896721a68d3c50ace63d1464d44147674fd859a142c917943706b69b1b3860d8ec22af630a8a8cc358eaec98ca7c5b49d51b1eb329)))
(br 106
(k 8 12 0x136ace6c1b36b1a767a6857a938dacab41d4b3a66b2c915a53dc4b0ab2b8cc4b395eab8b3af4a155cacaaf9b1675ea9aacaaf7156cd45894e5655a142ad69949648a4b4c569a6bb3273627b132b4a7b893d17ad38e8d308b2eda626c50b0cd364e6c30d5a4f4c364858ab5a77198d7c2228d5d89b5b5921b3492642d5929b020506875d850d645dd26c70d1b28eaf57216b935ac5896b63538c70b531ee36d2e357534638b8d9db3590b3b26e234c8f58861b1cd950d246390d31d5d5acc55b2d)
(br 108
(br 100
(k 8 12 0x147312949f1465ac344465ab890d3a94113f2d4ca544f95557eda11a50d7c17d36994a82bd96b6cb6c6136b529481254bd2b296a36261e44fa26850ee9b131949325c496d675e6f0de4c6fa23c77b39435f12a2f6264b6da9751b1432c21a6e262e24344cb3a8250d8d062268f282850ea9512a8c8cd4c4b12865aa0a5c4a53e4a8855ea0c4d86921a1954134c64953a8434df8b5c6ce254836687750d7d46ad)
(br 90
(k 7 11 0x17b4516db3d74ae986262834f96224d7b71093286529cd342c6da5ad5f9896513156d754d0bd5d8ad51d7ecf2d1132d76557e6244e9e28c33a3b1358ecf410b65d9261326f57c36d978351841b2d86264a0b14ad8991196836f074d2c6d12b6722f4618db2f5478b09961dee6355)
(k 8 15 0x41926ad28cc308324ca3568b90b38fb634192651ab4ea9f18a810b956a720af66d545c8db56ce69a14666a7e528d05193f214a8832bda2524a6ce57228c94a3444d1649946970b9688a228f464a50a8356af4668a35684e55b414a51a28cb94bac456851ab4b95e8ad588b095abd418b38b15954daaa5460c3428d8e5e8a35ac49e1c899135f5d96b29a94933634fb1452abe2c2b116345a96261e48b16c4d91f5f6184fa2c4fabd06b914a4fa26498c518349a089524ca358ab51a4c56d0b1a8d2ab6a7c4582c52641a7ec60eab1162bd314cd51ab420c9f6185ec74ad60d46086a7d2a58b0c6287d419615ea1aa3b1ae52f2d19a6189324266b0e9a126ad4a5622d7214a494df4b5ac74d0c75189ca62b189ab682264126953354a24c56a8d62c70994a99a2e4294f261916cd418b149a7e5aa1)))
(k 7 10 0xc3b1ca458eb2992f42beb2c90a1638b1d86af2d16d5649e94ebd9c85ecf56db1850a0c95146558b1a8cab41ae44f56d51a9d935f25a50851a9d9355047aad722acbba4967648bb2c2b38b5486d6d358e820552d5a72106dd25a731aa94d57d550b95594ad30bd295a6930a56995534d63b3a1c2f69ea8abeaab361ad1))))
(k 7 11 0x60ca53d0bd4f845af45eac6e223c4ba7e52a0cd422d3e1276724a9aa8682d10ad3157a045a0c9756af4c9a496b242d1a09412f4d19cb64b897a20c2f6f62e6cf7312628506ad047b1423e32ad5eb4cdd9a857d6b90af67ad5)))
(br 167
(br 181
(k 7 12 0x28319283292ae9e84aa6ccb1422c4bd53a2c60d14bacf426d9eaf98aabd05b2584af9a73d1b245aaf416ac84aa955bd834d9f21a0a5b6723a5688ea44ad688c7648c96c979364d51a6d11a26aacc69975b8992bd9b8b35cca8e0eae28a65af48c91d515376887b5951d2af2d6aacec62a215a68acda7054f4202c7a8cb6df49)
(br 93
(k 8 13 0x9517246a9453632143739a973a096928440a1c4d5429996850d344b542999ba7c50830d3f46a866a1429ab0d1625a8d2853ec116db994d9b8a6dcca6a042163b3713f3d9092154490a6d8ec913a29249906699192e56b354e6ce62b449f94a4dd414fd8a5c49e967af93d62d045b51a9c8c5a0d652a2c42651a26eb156a851623262a8462a824a6328d14ec963848ca494937b29e4596328d1658ca9c6491ac55e8bd2c49fad42c55aa168b645e9a2344bd1729fb9856af4a0b442bacebe08f5eab4d117ac50d6173654096556ace6e2e4d114f7923c4d49b66d5a265736719b58d325cacd06202a0cfd2509eae6ea31b415667e60c845c8932f583351b22cd832d469214b44849bb469a2f57923cb32e64b55b679ac6455cd99face344b3af92d9ad056a09927f2121692204b13065ab315a1169990af5a627cc734592d5)
(br 101
(k 8 15 0xe26c96214a710d952b1c57ab09ac14a5159cc39a1c528b5688ad4b60a6ca9cc984666aa7bda7c8298623aa733c284c59addef6272b3c18d12534923a376e345027d6f61b060a6ecd4b794f3f26a29e7e18e9aa9d3627c4f92cff9310e59856672255999aded3f4fe0f360bd6199bb799ea318e9f8f631a9c4ff0627e7b019a1cb24158a6353a7ee65b15a166b1a495d6299227c7d0f25aaccb1a92a89612b66aa168846451ca53f3513550b44315299aaf5ba12950a2cd16ccdc598964383444a91ab13facf064e4649166eaf4d10b13baceded3)
(k 8 12 0x6ca546a8d5a4acc6197118a6ecd52a6881aad3b8d256612b3555cd9d98d3bbdbc5094936642688509a26ad2566cf12926b05142d36189ca52ad2ab1d25c4651d4e57a354d1a4ddede2c4bd3549b97aa353a2c4e46e8c5529ab356396631490b4c5e6b2aeb02b2cd67e0dd9aa5426add404b60d54066b2dd5b1cb3b78c528251b7429e6a9f1aab31354f96633d438116d4f9924d46790b216ad94ae850582cf90b67264d426ad53255a6e9c48b14226f016484f9673749418ead27e33356ad24324c5809376a84866ed53fd5c22d5594939ac929af86e9931d15d5c68a416932963b66f69b))))
(br 155
(br 110
(k 6 10 0x9b17324e82cb15d6289b2bf1d2b5322f69b1622e74160a52cb4fcd4659261264fb2c58a2cfa34c27d973550b444a4c528b35252a326a9365894a8457d29aea6a5af566b13e519fc4a6be65a4d16bd)
(br 106
(br 77
(k 7 11 0xc9574578a12bcde5967ead08d286f629ed68b0ea3e98a2623a916ad358c54993f28aa6d954929a3bdad4edb14d2d68b14db5a86924fca6daeca0d649a34b5a84b5ab8b130496b4c2e4eab58e8d3234790935aa6455cee96926b1149908af2bf658c89aa74b598a855a33c484c1278fe935daccb296553850a9b7b64eee142c564cb28a4c669b7bab81dcd653b6ca0c86d69f)
(br 69
(k 7 10 0x5dd7db76318613349485676b0bd4f9a21768f5686097693265667915a2f749b28993469a176ad29c3ba7ab3afc142ecbd2e54e1ad5a14ab9264c159a345d9215288f0fe9d295664b44d53258af55ad31664f9455254d4154e2f4abc84d1c5945264bd344afc86d6a1)
(br 93
(k 8 12 0xa52746297c534995c93156a0c9316558c8c9d55a8f14d1d446a74a0e1ee628319b1a9c688c50f246ab57a214f62e46c97aad479455354f7b0b90d998a9efa29d4d4c4ea264569d41d55a819084b2e5a229cad1355694e8315a935ecfc968b1828b12257a162bd163050fe41e4c6664d63126529fc5ea9c9228b5f1a34d093afc841febf31504eab320a234c9a697a535052f45ee4c663147f24c90af492535411418ca34ea9f)
(k 8 14 0x262ad18a1ad5a8f119b18b18ea992745713a1d5326b3b95758d1eb32ae2b4d62ccc54284ed253196a7c5f44051a751452d63363598754fa4c17a834296a2d66a62866cfc9d2b4a0d8ca6b251aa712d4f88f29a13acda4acc9fc1841a14b53142163296a354e5248318aa7069a3caf569423254f21069a3caf5694ebd25a61a7c27512242754c89f6090534d622cb01305312832150accd76b03150a5a96c4296b63538314b58cd8d261fc9f0a14769247b3c23446d24a159a9ef6524534a6d26ea575494edec4296a4f8334a1a494153c65676314959b4ed67b))))
(br 108
(k 8 14 0x1429faec5089711ac92858a9b17618a46aecbe8ea9b648ad1373f58856cfe829505dd7d6229c934b92908d5285dab5635f50a2c589722c458ca445d055a204244f238ac54e504538cf1d55a22ca72b6cb6d1415c882b345ca2d4f5f468596aa5f6becf165aa88baf8b99fa9c292adaaaae5553f55eca94abf832aaab875304d6234a511ab12e59e064ac4b5aaa8b7b53dad361712668294d74aaa8a98898b26be948a72942eebb29a0df411b555154ecd62b6c254a1679414a5264c42b516a158898a9c589268b19e4993258aeebe282a2a9ca562b4415a5ca3c24cbb56d5e522e46493d5da9c3a9652c516ad0b55d8a3459fc4fd764588b5c87522d5a8daf8974c49fafb5f0dbaaca58abd)
(br 104
(k 8 12 0x58ca11275716a56d042ce922ec59d8c598b3a4ab68aabd943e965116cb24d4259d3449824ec765525661626729d7607759a2c588b367aecff5f2c6b8977596da15e5956a7dae95d12b713269a0b18c9237158d9b510b36d8a4ddc6ddcc589277f4f845d7d5a57c995e4cb13f50af3730bd5b72a67d2577350a72f557499515045054dbfdcd575db142d5262ed5e524af24c545278b3e85294d09f8cab50a0b18cd8d276529a2c4b4aeccf2a383af91db184293a669171934ed74912e5ad5d660f24ba9c5dabc1774d4296949d5d8b01)
(br 128
(k 8 13 0x53cfc6196519f5f2bf4d59d24236ae20a67d7cbdd34296be57d62a71622c5a6ada4b6caba4229ad30b16988e94582acec629ab3abd7e936b17b2936ba694907f58a842352d28562a7afa2cb4a6a28e7e5a5354fcbe8a5a8977734989f26d6b5789fa549fa6a9f5085da7cafc84468a8a652edbabb144c97229c59b4e9252442926b12928b14556962db18627f2d2d666d2562b3af8b15742c2bbb9d144f91a284af4b5324b57351030d437bafd266ac129aaa8bb15a97428ad21549b4835a6cbbab9695544cd5c2eeaea48cd2d65da55435f909571b41515ddcd7ba68a1546cb3f4853ec9)
(k 7 11 0xc327e3eaf49f1352853e5395a9908d2c6afc65669f82cd5150a7cad9aac457e7e9ab042f6fe1235db185e95758d3f3f5095509f4da62a0d5c50aba5c6a3351314ca333f6093f58b146289b568b52454e1c49b3145ee9a26ecb3f4f850d249fb157ac9))))))
(br 110
(k 7 12 0xa8a6ad12ae63a7c26ab113558a555e232bd5185866b7b07911a91c18b3cd7366f14646a5a8e9010de992c3199adcd3e6b0d1578c3518c713951af6b36f0bd158bd2645e8ac6337a4c272bd5188d2bebd6195957d5117a8d4993563c23586cb9ac5193961dbef62f6b7b0c9365a2c306c71629fcd89f26a56b1c284c96393f7b3587d23265a7c5ab1d269b)
(br 108
(k 8 13 0x15a5da9c29db65db24518a76a986bd146458a76d8c9284b55dac4589aa15ad527a116adcaac6e33114e16aa76485aa9d622625aa9c44a2c53aed7b2d0a732c55d5598a72b117698b555b412c69096515a62d8e12ab112ac9aaa0b59b685da94b2ab482a8258941b296aa72b26085648153aeec2bd27aa4c745d8bb5c8bb162518595db24556fa66ad54e22c459414aaed4321afa34aa92db884848553b6c90921c682f662c942aeebe12ec716aa717d4692a6890a2358ebb15558d4e4a98ecba08db2ce50aec9884aa3643551230516790d042ed7a28d8363cb6b2c50b920576568ad5896a234b6a7a56853d54c50b1aaab6b2956482b6ab5f29e8209ead4b90cebea70830b590d7c62a5c878313155519569312e262a5d4f7b6d8bb2ce5b20c62aca316b3830c998ded8e9b)
(br 106
(br 77
(k 6 9 0x2e52d0b59689f57d9d570b596dbc96abea7119968c542892d7f36244b520c8c85bafe6d264644855eb32329f1578cb1d778320a469195c89f23c8d0ea3390eb9428131afc959282d254f7b)
(k 8 15 0x872cc1b6c62d90a9f05254a4655a8f6192d4f9054b5662644e9328321c42a7c87830b9618689629d29296a65676f2322d57a2e6c72d65a2f5051c4c52350aa720a5a82d54e56a5b19309052d67a13560c051a93075132b3b7846ad54918a85538b52352610550acc3150a5250559a9ef67b11930ede4b48291b5f53846a9ec657c5998e890c3e058facabf6f0ad37a4c8088e404ba8d34f1655c4f9bd0534c59a0a284c369dbc2851a82a9ef68b0d14c92d568b5a68c9ac8c9628af15ec5162ad6985b1875acd4d32582d562bd0c962d5c514b5316be2d5a7639e8872b319119ab9195acb4439224d54a4648353a1441919649a6af5c8c9304534c18c8c1a0c942e4a2b0632266833513e608b32e4adcd9575ce025a8af698a764c851abb))
(br 130
(k 8 12 0x21459a8468868acd42570a13156614252acda36f1a262946a70938092d2659a5644d51a9310a5e926ad2cd8217b312d51913eab96a5eb149e97a96a9d922f4934d5a2db15f58af66d8619326d8a19ac64c1668d34d5a28b0b65689f274ad258286e73546857a444d6329915f265599aa84ab93546b058a1635f5944b2baaf84b4ccd5a257d3934c2bf579e8bd51b1592bb2ae26250acf2d2b28cd5d8a18f5523cc518e5959714339bd9acbb0b6afa9d929b)
(k 8 16 0x14929469dc46595d4f9622d65a69cd425d3e588a4ac5a75928269853a04a0a652e29c9aa9acb55c536af2d46896a64b385469b739096a2e4a6a665a8d15a5c91a4b47b4ca844b5b6974f831e5aa15288cab44b532a3282ac885285328d2e562c5282336badcc315334d5053e5b45693a975885955f90ac5a626aa0abeb12956ad11a634ee20a14b516b1296be19696a7ca5a6b3459d5a23eda284955bc5dd9c4799b6da682359612a8d5d8db2eda74db988718a46d642eef6c5d36aa29c3594e9b0c526c8d4294d50aeebe5bd5557e7a554b3d3465937570db2af830c6e0ecec5a6a7c4db1e5a34c4d93a62d65410c55d89ea55366dd7e62c9)))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (redAt (p := 111) hr)
        (redAt (p := 115) (hq (116, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 128) (hq (129, 1) (by decide))))
        (blueAt (p := 132) (hq (133, 1) (by decide))))
        (blueAt (p := 140) (hq (141, 1) (by decide))))
        (blueAt (p := 148) (hq (149, 1) (by decide))))
        (blueAt (p := 152) (hq (153, 1) (by decide))))
        (blueAt (p := 116) (hq (117, 1) (by decide))))
        (blueAt (p := 112) (hq (113, 1) (by decide))))
        (blueAt (p := 136) (hq (137, 1) (by decide))))
        (blueAt (p := 104) (hq (105, 1) (by decide))))
        (blueAt (p := 144) (hq (145, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 127) (hq (128, 0) (by decide))))
        (redAt (p := 131) (hq (132, 0) (by decide))))
        (redAt (p := 147) (hq (148, 0) (by decide))))
      (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 127) (hq (128, 0) (by decide))))
        (redAt (p := 131) (hq (132, 0) (by decide))))
        (redAt (p := 153) (hq (154, 0) (by decide))))
      (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 147) (hq (148, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 127) (hq (128, 0) (by decide))))
        (redAt (p := 131) (hq (132, 0) (by decide))))
        (redAt (p := 141) (hq (142, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 147) (hq (148, 1) (by decide))))
        (blueAt (p := 153) (hq (154, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed4
      (fact_or (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 127) (hq (128, 0) (by decide))))
        (redAt (p := 131) (hq (132, 0) (by decide))))
        (redAt (p := 132) (hq (133, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 147) (hq (148, 1) (by decide))))
        (blueAt (p := 153) (hq (154, 1) (by decide))))
        (blueAt (p := 141) (hq (142, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed5
      (fact_or (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 127) (hq (128, 0) (by decide))))
        (redAt (p := 131) (hq (132, 0) (by decide))))
        (redAt (p := 138) (hq (139, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 147) (hq (148, 1) (by decide))))
        (blueAt (p := 153) (hq (154, 1) (by decide))))
        (blueAt (p := 141) (hq (142, 1) (by decide))))
        (blueAt (p := 132) (hq (133, 1) (by decide))))
      hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3.result

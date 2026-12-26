import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- New H2 certificates using the checker from #358276, commit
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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2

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
theorem closed0 : ClosedState 112 238 (0x208000000000000000000000000000, 0x40082080400000000000000000000000) :=
  (br 119
(k 0 0 0x0)
(br 124
(br 90
(br 130
(k 8 14 0x7d98ca4a3a922daa4add8629347638a393aa8d26662c3579a87714e6195165c349f93f286ba4e852d1e1b4910a61996ada18ae93b4916d50ea22de929cab66e2ac9c993350ad254d60c344cfe1a2248512a77a1adc409968d0ad254899faa64a2ad351476396d64c2c508c2224a13badc27649ab6a2a998c8c25448a82a2d6ca8d266651d6d15199d264627e2853bb0ab42b4c3b38c94dd266e1368314299142b72729f8ada256e4fc44d4552c32da276ae55cfa5b491077abadc9b44b266230c2c93142ab49523463a6cb2898b0d12a9098d8d6f3992c5c9ca6a16f3f57848ce49cadd35a49492924aadca3cd57e6593926c4d91a30edaad139509369ad266e16e618c365c349c83badc86b0d2264d245b99223d86ada184993e28e7b2456ec926e0ee895ba6a214ad09356a2552c314a5bafe4b1b)
(br 138
(k 8 13 0x1ac83257590ee8f996acd4495abc9595624b3b4ad3e1734d2b495a3f2564a749585bb253a2650b0bb40893d0d92ab11b9aa66236569f13e6588bcdd92930d6a1adece0ef432149588ea1686ad04dd8d76d92469db2eb2950abd0c4dca1afc6656132772864e464abcd51b0ee15b494951f2723250932529ee7653d272949aa4e31a66162ce3bc6c8ec9d6ebf143aea6e4188ed555949d454a850add7e09f46cac8ca6b1f2870b09f6891f6497e67b18932dc9f2fe361598cd34930ee50da22ee322b6ab3b2c24c89b56c7c24c51a349b4cb2ea22ba95a4a9f216a526ad9095cdcdecb0813194abf5789aa542ea94536329f29a5693b47e4ac90c64954a5bafd3b2f)
(br 134
(k 8 12 0x85ae747125499254794d13a7541c9c608be4181deaf2365a64474ad93856a4c7791adc20e5655e469f28e29ea9abf6726a20c9754d1e5611e41a7441a64a115a24483a3d264e20c4d68f49464a4907271393aa9451672489270de52c7d06998584fc7744942245691de931b28613244ce4913b8890a2913dc9d6ebf041a97459191748d5626b234f93947448e3aa28c220c41d149a996094724c776593949d3512718cf6b75fa5495a3e858bb42d351a3274ac09b68ce62e1b317958ab8f90ea247d5e4d52b2574b14a5fc9d3aa3)
(br 154
(k 7 11 0x156a487daaa542fd0664ae4519722ac64db49d4ad0c4e893d34a69329d5c92f276bf28cfb312364c51f55d324bd1f5584acfd2f46d3e2e6afa3d310cba5d0c2ae7f1f8e897cc54309dac4ab9fc7d764ec992ad3f0aeac67f0b13e2fd2fa68bf4bebb1baa92f48c9794b91a645349daba6ec325225d5e2350a61a7e5719)
(k 8 14 0x2249108f93a74a29128d08f5d53aa31b29f8556a7455b8246635b93cbc93a462057e3049528d560d191d5c9528c63cbd3e5249f17e915bc649b96219247d07512569892b93a75464ed1f1514686491a32d463e26d1f4dd26d116ec14a89bd14b2a4c10a8f58946554c14acec9f89f897a89ec31e9631ea2939d8934dcaaa565e25e6f22e5765e8107b4a9964bd8e934c897b05571f0b14b94b12e538c38bd45024bc57b0c9faccac31c2651e49b2d3729d622bc1dd374cb2e5e26492b442dd32c14ac8c608b32a2c7a0455c8e76297730956898e4dcb161ced261462fd2b518fc9e331d)))))
(br 86
(br 138
(br 92
(k 8 14 0x8527ca3287210c30859ec2cea12f254b72d1279e8a3a1a14a08a39d94397c7d564bd3e26c9742c9f46b244b9864f8aba7e5e2145b527bacec4bd3eaf908972a29910aab15e9f4ac8c8b93d858972571742d1a4b46ba1442d0c51927428ea0eaa31063aa55924ed7f1f5589d2458608d57cad3f5904bd345b3f92f2551a25a44a7a908726312e1c95c8d4295eb709398c993f92e07d319fc9796a3e26ea1cb45593f3b47c23e9698cfe47d3241afe5e35c5f92e2b9571f16e6b8ab8f96d2a14349d0b2ba1546a5)
(br 100
(br 158
(k 8 12 0x8b234b39ae8f9a27928648cd61573b8f9c45352129b713688fa2d2d468a4c8d5f388b8a35053c904a0aae0c7a8cee3e544c327c61d4e5709157978d712e5bdfd432dea88b7bf8c7a1d3c6c9972f9189ddb4236f3510c79d957438f92f25e4fd9c9792f4f9875795855d1f2d22c7934ee19953c8b4468f21993d644eebe27ccb0854bd0e6193f3b958795cca68c7a8cee4e2761975197a1caca4c2db7ba1aae3f1d)
(k 8 14 0x5649b49ca085e6ff599d95597d44aba4255cc712163cecabb2e46246ab090ab28763cee3e48ca8ab2871368faac21d8f3b1b34d938a8a5493a8c65cbda24852f46c21cc79dc7eaa48d2d4ec96d7d4d18e55e4654d4d4ee4e4ee3f6d1413c92d2151f38a9491a665364e2ae3f59a4d0c25526978a1a7645c8482917b3cb424e0aa193babd44519b293d36da30c932dc551178285bc5ecf6d14624ca8c5dae8fa9692136a530c4a92f54d36931498badeab37043b2c2873b65e46a21971da689f535092771fb6851d4432cd755e7655d8743aa89f14a4ed0e4fa8c61afc30e4e2bf4d47e8759a4cac0aba9d0c30690d964e4b51b3b09340d36da29abf28e1249d3b50c50ea649e76a32a624e8f98cc32ae86bf15d4ecaba1cbd4b25))
(k 7 11 0x9b24649a6485a4ebf2b210e8ed0e4645d234c88d26c4b6474352aec9b9694f46d27a9f918a7ab6a194f56d43c39e52d939252864853d36c8d7618c476a6794b50b0db1b5fadc4789da5ea8c7d029196613d91d449ea5ec727ab34f87f24c4991f50d37a8a5443a6ea192b50d7663cbd321c54913e24f2d4d8a121d172f2cd4ad1)))
(br 130
(k 8 13 0x2775b276a4994a994796a922a6776d14656d6e106931068554d5c42ab654d3654c9426eda13c654295115226ca9a9dcca8cecb6d2527372929d9532a693151b0ceeda2a644db54390c2ca8952a1a7a4954328e9fcf42de7b8355c4e87f47afe2868725ea612f6d9e9365a424a927ab7169a191d25a7d9ee0c4c6caa4994b2aa692a92098a5ea74396d5d0a25c25e629eaa4a9a7a9bd444bd0d96153570fe859535313f54c9454ea33715197a6e2dca99fcf527230855e5555b84eadc49d442dc4d8d50a49e54419277f9b89da945ba8e9fe0c9d91d42996871b27630cfa4883196e4b1864d96f692363622c8d28f5319654e5b51053b2e4254e73611565d9968596f49918b726c8d1261a93625ac746c5c5b95146c8e6e176658930f36d2456e24c7d10ac7292c3858bb25a9db1c1e6da5395145926cb46c8e7ab1)
(br 134
(k 8 13 0x51c49e8e870a492b1f49eb2ab2b25468e07f4292b5f5464625c25b5b256b34712b2395893263234cb2c2562e50d3191821e474355aec21d4e2ee9246eaa2ca792b317149a58794fe7b234296954c9fded4349ca9a36bf92adc4ac48e7a8546865d551746cfe1e465a88858594324ab355955262476ca47d2baad2d3228d4ad110aaa8c71272721629285af892a928593a1e9655443a167a24b4b216bf08396a4e0b68724d2a42d7e49d5f24e87a5d944390b5f955a583f45e3e2166311d95a4685a1d5e45c3e9068752d2751529271395242da047152893a4e4a0db654cc596872d24ea48e34b4f50a8710247d7e57d0b54d27a591fa8829e46859e9e556c1)
(br 142
(k 8 11 0xae93343544638cb256a33b0cb9da4c9ca7aa1a7e4ba76ab28e296a2928b116e4b51b4b2dabf99759a19599bc8c2bd3b17eacde49dd1e6e30c46cee871b14a4c962544acd0c6ba875f13da893d19751afcec4eea234451b24c146d1d0e4dc5550e4b68f435458615152d3d659fc8d4fcac9da7e2aaaccfd362da41d54388c141a94326da344ca95a894723f3f4ec1675393a8c5bcbe4a0b797e5429b55b6a4b530fe4da8e62294950a549a6c5554a6190a1fdb35f0712965a214a5495b2b79b854e5a54d4d366be8d08f9c483529554cd2d12f3b4ad4428db29dc9e5717)
(br 146
(k 7 12 0x2a45fa734317ea51529316928d3d6495631ca324d533b14d4ed7f1b1522bd43618a9438c930ea630ca99dcac43a762a4ea4484eec221ebaa950c64ade9723031cfd3654896db56e20c68aae4e0fa752764f96e93a2493976042a4c97a9cc56ed90c9112b742ae6422a49b10a2154a262c9418b955c9d464fc27e5297260aaea614a44aaeb7271b22e9374489fad92db1ade5f17)
(br 139
(k 8 12 0x5548510aaad64a9973210bb2e4ea2aec92e50aa32aa524b9588b95254a2ae8312a9734452ae54617357558a331c55ae44b8b94fd2a8d1729bb693158d2f038ae54b59a8c7c5295552541164acaa627e9a8513e8fd44fe544134d94ed2b6d468a521452acc52906a393cac4b84bac67628d2a2351b54c934d851a55552c428d39aca5ea530ebe127551269512e588b9146d15e6b231e5ea5a892114932aca8507a24eb7550fe64a5426c975892a97a956f37)
(k 8 14 0x4699252d0cab16298abe235432dd0a1164ba92a5d0d4a21c55c7c21eda21c9f3fd7cb70a990e55db4abd26ea21e97434ac8c214bf318abd54ea2928510e95087b697121e925f97251d556249c5f95d2f17e42aaa751161c4c1d258e87529652ae6322c52e4eabcfd5613ab914e2dccb650c33294e851598da3f559894d1733114da4a622fb495370a8509ba99464691f848b75ca544e4a3d7cc611fa4e24854392f12f1f55a76a5052956b98fd94b28b1b89568d853adb712ad4d90d56864253104d2bed6655719fae427d7208763b04619564fae4eb652465b88d3294749d4e526ae324b71924996e73131afaa72327eea2af5916e90946b9b2a145b8ab4eeda49eae2b32755c4fae5a2609651742e6ca4d2bd7e952ae49959589652cb6755d5627f8b90d567b0b)))))))
(br 82
(br 146
(br 92
(k 6 10 0xab4ecff2d1f49d276970ab4ec448f4c19685bcb4559f57e2dd11a5a5413f3b958ab09d9dc564e292a3a0c978ba8c3eaba49d121f53a0bb28cab9dd0c53daf278a89f49e2f2f)
(br 96
(k 7 12 0x19448d4732d9491a8e6127450e3e51e57090fb111e44d5273d8ab4e8b711baa89d18e77471c44e6762a43093a9398e8e7d43afc5964651c8149d1b5ba762a48f91e818b826b4747d768714748d0e4d5279dd2cc249ca1a4e3f8e31d3aa549a87d938adc9e2f2f)
(k 8 15 0x10e3d9dd2745c419552a5434488550cfa1f505a5b0c4d54e4184dcbe2a8b9431372d2864dc75122872d4aaec23f0946cfe548a94d89b30c9d90ebcafe3a21d1511e2a63f0911f110a4489537917eaed253a4bca34688fa6c8ad0c2768f47e4e4249d95715a1cb417661c6885bcc748d3888f9569b17723a8dced7e585478fc9c18e765595310e619dc8b82d0d12157270875d8a4c5557432863f8ab4b9274891f50d131d0878f9528d4a891d0c4592a9aa2eab13b366ba4eaa454a8610eab88843aae134b07b4d90545d3e45c9522d572f286a3a2228f09958585523ba764e8dafcfac9127037c9e2eb35190da59172be5ed1)))
(br 134
(k 7 13 0x474d711f38aec24ea293a161771f42c634ac8595e5d8dd55a3a0c16e2e16d0e4988fa1d175d8930bb24d0f4742d0695043d1e3e8d88fc764e2565651c49d3f9ca8f0b41afc38a5612343a4dae07715e3ba1d2b2314743cad7615c4d6ae93a1c1d043d1e5755215074b0ab389ae51ca3c2d0620e96638acc5d46d1)
(br 142
(k 6 11 0x10e3daec9a96ebf15f9d92d4ee6a225351569b8f8b19b83ba1caba1b2452e3e2772b47e1227e9ba6cb78bb041fc914395151982599273052a48c3898e59c568629caf2be57a8d2f9b89bace56d1)
(k 8 13 0x4392d4ad5430c50d12bb9685b94689aed241bc9f59b4438887a18a18bb518174c69d12ba9a172d5fd25122ecbf11f4dd43aa8bb11f5d95671a4cb48d4ab244ba6a8da4e2647d2763e0d74bcee6e1f412f2d3dcee56504d10b79b989a1d5426c8b9ba875d0ca8d1f48d91b3e95520e5a2dc96cdc88a3f614eafe5e0ea49d3588cb41fc8b25dae8d1ae5f9f52a23f092ba8b0ca4ed1147eda25e8bc7eba9d25e4ec4b9946938a2247d43344d742cb44f90610a711fdae5f9f546b91766185d8ee45c8d1b648855892346c2c5764e42ee468de25932d237554a885b0c2ee468dac5422dc3bb2464cb46ca741932da4a545758648c7558a866f05))))
(br 78
(br 142
(k 8 15 0xa5c9453a8e4f67f0d10aa6a4b2726292c5c4d4a6c949aa6292c6d6e4942235392c9d56bf2da414e24d50624ea59fc52e4eab928a592c8bd4e624ad279eb0c4986ca5a53a8e496772b24b174f8a5c95564b44ac7c51e5645cee9f26a2334b4bd5e995db448f95611744536595614451224d114aadc51afc50e3e5364e8baaca392a50e762868751d178faee4a4245bc4455b4449eca50cbf2ac7f9da3e1fc9b2de2295111559f67a2dc2256e2ad371798b242ccb79e8930e2bb2dcd626a9ea3247a5aa73443d93d539f50e464711567d27a750fa38c957e22eb74ab04888be4266e194852969f826b3b31b0ccb6d0fa2ccc3b295f4ee6b378c8854144cd512c9365bc442888125caf5fc652ab1)
(br 130
(k 7 13 0x12524b3713d4883b9c4a1acc8c8b88bac8fa0e21a5123ec953d4f891d253d112a1c9522c313724a9151e36bf11e2a62e2dcbf8d91b48c5bcdc2dd0a0d285176acd86473d26a4d5761dc9313784de56e54a362462f254a898a4aab26211f3b55e4aa93e89121491cc4488779891ba19174dc9512c909b8d742c2442a56922167ab1)
(br 138
(k 8 14 0x2569f4f421e3e8b93e47d32bb29a4de2e4883792b9aa8c8596ebf4c868b5c1d5a33d10b9d925978d795a8c2dc7f6ba553e18cbb093c44a195afd86b911f5d88f936bb136d1222256775b69abf09ac7e2242a542de4e4b53b959171ee3e1a45365e859ba8d722ec93a3e1569b855a165a69245464ec55245115fa2449c32cae9a8887b4288898d7eb91565d9114882c8d2855c835eee409751f2571124eda2ac5b97e5d286559355ca165a95a49570eabf28c55d3b1fd112fca395d3451a140f6a3429565db444d84daec91adcd609b42aacb74ba567a4b53b16e55d0c2ecab8f937958ab93cf44eeea93a5649c5ea6a8c5b85591f3b54e4ebf17650d274894d344bb5ccbe4ac9)
(k 8 11 0x6f2152527a4d546215253cc9c428ee10ea79e83bcc535acc8c42a6a24f3d35844a7c15e63419134743b0c9689ad1e3610747938a3c94a3cd65651c92a450b08724a91a3c6d6e4b454daf270d79ac7d561d44194f354cafc559255651b053d1e6a92cad3e494a322e872462463e991259189ec8cee9f5db444d64ea38bb51d6e17c834c947212b72125d9e8d751c851472ad4e30d07350d284909429091f66b3d1064292b49c55a0c5dd266a26cc32ae4b4b4394726414f47859475b8bb55cd48d957255f91751cbb2368bc252ac1))))
(br 74
(br 134
(k 8 13 0x9590e5453591a648b88ba46a9559672ad2b45c9aa8e95a2e4ad23ca9548b89fcd5431539592b548cd997619a887a1dd450ec257d2e47454caec549358fa4e4e48aa8735273278589a88785c7c9cb132755afc445555b4fa2342be56234f22cdd63a164bf057d1d0e49d2767a282368e85a1c41a4c85afc57a3aa28b34289321d434b3088c89594f238edd4476a3391678bd54a3a162a327498a915495abd4b91d149a21d172965144998e4e28f458bb5c21e9648e2ebb0f240c74a2a922654b9194959e2e51cce265175d95f45e3a2655f272a2acf17c69345d9275c49ca6496a4e87b693f2e32745c4cae28baec9397e45ecf47a296d59d2346c8ba4caf8ed44a393985835976a3d151d91cf56ec1)
(br 130
(k 7 11 0x4fcf646bb09b9f532bf2369b92328a48eda236b79bcb6921562dc558ab9cd0d131d0aba19492256f2d928ab2dc9796e8508524496a5d6e10a50cb792d3c5bcbd562dc9fc9553239eb249c923a296d0873e8b78ec6eaa5851b1968d8bba9cb69209b2de3b551393251796d266e2165b845b249a8a8a7ed946aec46b2ec223b3f2169a92d5b952c9152cb42c8e7ab1)
(k 8 14 0x11abb08d5da7c3e88da28bb1f6aa992369187721e5e26f1d4c89ec8c8fcd48ea6491a3a4d5239ea7d76d10f622f5f22e234b224a8d47c8d3e4d81de767b42d7e22f371672474396d24287234bcf453daeaaa8625e7a5148746c956e50c4da4e8f8a329327a1cb4aa8a8c9d55a1c74919334764e8591f49d3649c9f10e4b64e7129e4b64e9b6c92127d4329f1f0754d69e1c63f234bcf556c911f888bb4c90b26c9393526d0b49e9e35e46ab14932646b70a23a8ab1d5355852536a7e7a50c378f67f26c142832bc93a2e8b0338df4364a14aa26b1f246d74baac57d1735842aad5fa195f26f176badc6b996ba9354f62292a7e5a1af3522e31c8c418835b65699216889210a33d919193a9191ae4bcae6a9f3e8b727c0ae691ecaf11149e9e8b24697558774f8af5bb5c1dd322af230ef2f4fb2d1ab9)))
(k 8 11 0xa5a7f3d32c8586f27d455bb0c4d61a5554d1f64a27e7a65aa43e9232b641b0ccb86a645b93d388fa4f4929c4a68d99283cc8e7a7d548b29619295b28a98d2498c965ab724a0b7abcc525968a1c94faab44b248596e35d2d16f435089a8a78589f54c8c13eb791a867ab125642a4a50956246559674b28d322a29ac8c4d68e0f347958871e6469f087919458b93526b2345d3e4d4a31454d6474b4caec448a307993a474b4c942b76c841aaca2de44199632e8b510b3359560bb55a1ef22ad81476a34b2b62ec7955cf5822ec48d76a94f4659434f576a11aea194d0bb21646a19eac60a8d))))))
(br 125
(br 134
(br 98
(br 145
(k 8 12 0xacd8d37514959ec4fe9a4fcaf22e8a8d28a2ee7f532b24de9a2bc8ba28bb29d0215b3749dbcabb1e564a794faca05762dc969128121ca0a8d5a05da1eaf5995d4429d764fd5b332ee9094d999535045dd1a244a7a9a83715693f1535bd3d7626e4b94f775845396b536be87b1a573d112a78830a545a3484a8a25a7945d0546196b9aaea285194f2b96a34a4d4c214ad584fe5868a32c659fcb0d151741ac8a4adc4aa9cacac2a4d4c96d067b47)
(k 8 11 0x2122bd12ad26ebb43c32d5a5292b5188dcb5164f52d1462cc89a5c952747296a9a6e11365909222752d266775d92d4dd091254dcae89568a5ab7251598dcb68eb72565249525a4aea6256667320d4e52852a2d4656d332d61e546496a654ea30f15399aec22c93a8d0a2165b475b9374cc9ba9652537276a30f2ec92829d2b5187d4c5ce9646e7a27a4aaccc1a66a7348bb25a92dcd33b2925a08a724b4b4f44f63695a9d1d2735))
(br 96
(k 8 11 0x2ac9d2968d25a2dd4ba0d6c2569f2de961274b13e225269553d1c8ea8e57c42d1ca3c753e5fd472ab1d5b941474528b70cb4fd06ab5f89826d474aadd7e14e4ec745985291d3cd953f5f16e16e95b4849d5c4f9776551622a0d4c3c8aba22b311256a9d2a1114aacd6e2b48d11229d4a7907929622954fd1e97332128ca824f956232934453a48c5da368a14744e2256a7c51d3e8d3290911349d269f0794995eb70a74f88cc756f112ae4756e4f89327d4f471265b95e1118ea8e9353c8d2b3d)
(br 95
(k 6 10 0x2146594f4108b1cd4e9512a5da9415d339a90f5dc92d4c1e49199c468e56825b4799a95764fc9a9022b5174315a14256a1452a22914accd4eab14625aad9e877544a3cb666b7)
(k 8 14 0x4b53328ca2a349987f4cc7ba992ba3a54a382268e9599aaca7a1e51d0628e7928c8d91b4ae2292a553f3504ad4d5a12aab12aaf46c8c24a933b92507743d16a6297450a721c509dc81a2c8d1abb09328c959a93f49e7a504b32e666119ba92a9b88ba2a341dc8ba293729e7f6f0b1a355a63d374fd77514cc9f845a7e8d5788728a23454c752a9356cf6464f51326a4d67a5dcfc9a8125a8d2d2b1113d4acd5673313f4dcabd16f221cbba8a6657ca094eb0a367b232aa9a91a4752a26ea91333315599d0490931b7895a8a66254a99ec8d5a55475494aba6f234744d6ae15e6e9d1654966e8d5da4ea626a9d1e4284ce41a544b94e255324f682ad1463caec5d8bb9e92d4f483a7a8d3c927518b92b52a9f11627ead4a856a56b22ec9f976939ec8c4f52a4f67e29eb22b36114e5952d3213291902ad5da1e8ecb))))
(br 144
(br 98
(br 74
(k 6 10 0x43cc911b245633912646e668f9f47fa77251929fd142468b256af2476da2a34b2a661977522caf97a762468b24683abe8a4cc419168dd6e6b5d2a6554c99a8c92be29d1ba9ce52b91a773d)
(k 8 12 0x26a96ac4449274ee325d93b95a344895b123278c8978d89fd0499a449ace44fe83132829cc6ea60794888d49e73199da4c224fe15a939c91b5253b48adc83a7e8790744d0f0b183cfe8243e6a56c9343cadc6c87cd48da1f295b94326aa346c2156f0f97849d467b0ca9c8a6cf53548a4c48adc28d265ba6b0f9d88725c9eadc57d1a9a832e4f392b67b1914e5695f4fd266ca5b1391a2c9f92ba48aea669fd9549a98a9ab5492334d15f5d978a696556c667626ca9acc38a943d8c9a99f436a325290b4d0bbc6c8bad87152d766a24c8525c5b891ab63283a2c1ec91a363283abc11b1956cfe8a465494947111a1372f4ee3229699bfd12ad4ae5a81))
(k 7 13 0x1f44a9366d0db414d4ab2573b21f2f12655a5ebb12f11ba9a5f3347d36c90a9a9e664bd76bf196046ee6932adb29ed4e822ed1f97a76224a92fcc9127338e85392e4fae49d9fe24d5b4f51f4589290b3347d024bd1b25f334f53ecb0b3205565bafe5aad))
(br 149
(br 79
(k 7 12 0x734ed2f28c4fc9f9cc834391d4467aa71663895a9d2324f542b112a28e8e28e76978b512a9d9aa5ab927a51e4a25f2543d4a09ed4e234725a43a6c8c9664f4e6a76aaec29c959e89d4f6929d8a714abb9285393a8913d10a9ed1d4e952bc2c5673b8e9334f4444831e69646e7a23aa758d1e5ac10bb4d85d9f444576b5236ad92a3ac9)
(k 8 14 0x52443a8497ab4495725f92320e7b042a8507a3a1d8aa320e3150eaf0b16084653d628a4b549aa32c558884b1547233d95f26a4b72f594648f89e9cc50a8e134710956afd0ea70e6978b12934323e23a8558917474384943dcf56b114649ea74878a584a32c55188c840a34a592a3a6f123459234197e87578428e651b144f53327a732134748d8a871094658a27ac12be466b29eb16467b53a5421d235a91151888a1ca710e98ab57622227697ac298d74256233da8a36b59a84bebabf24628d234bcf6d907752a467f87d2d44a53d97a6cad43aec266bf438f6a79289d48c4d93d539ec5696a6492f2d57e878eaa48c919a489ed1e224f56a15596ac5820af9d91996a349525ab10a39692d5892d25503592369684ac26764ed2d58cf58ab3))
(br 154
(br 79
(k 7 13 0x4f5269508c9e4e29d24e13b1999a9c58a6c9993f09d8cccd4e495334bd36bb04aae4bb1927d92a944f4e24bc951338ca757221cb1149266a4a53113ecf438a74b31290a79fa5f2588892cfe322c6369b6a89d24a24d2a24cfa9b64ad412a93a3a4e12719999334f49ed1d275984467b334bd36464a96584aa75931d)
(br 89
(k 7 12 0x232bb32c3cac22529120d4a40b144e84a4c27d3656a2758a23a9d29484a36488919e8a3c2448c6696c53c8d5464273292731948b156232ca4a122335d2ba679c906c54aa4c418a55c97eab11b4a858aba959c9471194a84ec6555a5ccc255528ccf63a5f9371479ea6f252969c89d4e6671915f9c89ea4d2da3c6d8ab7)
(k 8 16 0x2744e943a489b498915894a57c6d2321e176c623e41a750a4cc91a5f5d9cc644654e0ceaece41e4678ca8e576a30f14929e22915bb544e56e518439263da9cfa2a641d8c51b2453d1e7a28e9713d27aa3cec1de1e8ca4d6ea32e4499479ea9c9c939a8a7aafae95d28f3d2924994eb76a90f2e4d91925c9f464848c2676578c94994e6cd754b2502ba0eba43c850db3913924636c66ba51e7b25628466ba4658a538b3390fa1b25894f5151ebb0f1199e9363da457e0d2932929d1264cd3ab727a1dd3aa364ad421632222216668faad924cc9d1338c9332734753afd6a5444e89d49ccc93aa2a393d46666a76ac749e97626cbf5a94a06cd754b251554e8a798c7488a3a0f6a75fad52a13d4c4f6cb176a50a3a1d7eb53e8bb15d55ad572a9)))
(br 159
(br 84
(k 7 11 0x954bc9892f88d5429d6a1dd495da621434794cf42cc899479e995763fc91a762a32320f4ba0a4c4bd7e425768723644d4e4be669f5689184f9f622bb1479ea261fe48a6e5ed51fe4f65e56b24a9911978f6bf5a85d9f45ddb42e6228989399a521334a536599f4b95dd754b25)
(k 8 14 0x48b14316ba3ccf448a543167a96ac43c93d03ccf52a67226b59c913568671dd76153a3cf49ea8b092771962861d8a60a333b2aaa3d349c8ff22371a99111e68f3d157a0c4c2ba9ed1cce1b33b56a564a22655e235313b8c9425293b62ce41e6124f62347226ad96a4c9c96a14abf16a56cf64a4e45fab65aab25e4ceaaa6853c467a0a19e899d544cd433d8cac43192925297c66668744d6a12f9ec4498c4c4bece44d4f195d8256669329c4451abb0a6cbd3d9996625526354899833d2354e1367d2854b4bc97c6497c4d76b52662e5b225f135d8bb4a45da251a4a4c912ab929a8492f89aecfaa523289a7a12b3b4651b6c8934cd3d5054ead9289344cb126c8ca26a728e21d364cc9ec4d4ebb10e306124be26a527a1032f99a1289ab65a9f))
(br 164
(k 8 15 0x4e96289ccc4eca53d12a2553f4708fa4ca74a96339095a3a0c276661b49d9492d2767a46d11a388ca548129c9d916b19cadc27e2624d3a2268fa251958aec4468e226524b5764a4b92eca09125dafe4aa5058a463646c8ca522274d2e246e8f3d92a45395b8b1153a0c4ca39069549b1494919519479288dd4d472a71318a954993d55ad448d29ae80eebb44a76aa03ba7576892545ba8e2376324f4744ca67a46c3d8b94fa942e96312f48d472ed451b5a8950bb449725d0bf949f54b5d11b29c9f5b85d195761766aacb6325e91d451b5acf64aa9)
(k 8 13 0x11b227312624ed132724e5474fc6e7b29084aec9ece5472de52c51395ba76286222835715ab713d6aa7e264f456d3c5698a2e4c5ad8d53167b478dcb42db47a093e848bb13e5db562227294a4cab16b1128294c6c54893236b7629e67a4dcc54cc3167298a133b27616a52a7c9199c452a2ad7e2eca8d0454682b789c949e94e27b114ed6e32c9ccf43567ab717e9eccc58a7b3bab8bf27b1ba382567aa3c2460ade6f1d)))))))
(br 121
(k 0 0 0x0)
(br 97
(br 134
(br 136
(br 93
(k 7 13 0x52c84a314a51d3c2853f51c87a5a4214244d1d472b0a2a349fa964213f47519214cc5189f559334f47816fada364a13a8d9a846d6d6b1708d92846d456a2766b471479acf454c840b53b91f4b8b907a3a8e56b9)
(br 78
(br 158
(k 6 8 0x35a0aa913595acc53c9ad1e364d656bf14741d2b59ad45260e95883aa51965b04aaa8e4d65642d3526691d3ee2237354cc215529acae9ab9)
(k 8 15 0x7d59ae62cd53a7afc555529395549d46151a696ab924aa8acca30a3adaa2a98a32fd6aaac9c554a949d7f47a5cac938b791a2e2ab27828cb438a3c9c49e8f2b5fcfc4ad9632d0e4acb749d7e126b327d1748caacae962ab672dd199fcb41695c6db475fab6177b9d2e2e584ada96b32caa3afca3d3e4e2ccb91b1535712668ebf132173712664e8ba8e573525a9394628d1e12783a8d7229f4b232a3a3b3f05ca2d228e91d9f93f22d4f11773a3c9c6c88b41cb57f0b16a09f5a85ce2f4d9acad720b7b8d3c544b595c5cb4997b9d1d6628f276589aad42056b4b43837d453527c939425ba444fb2e0a24f2b2445c68e48b645c64e8cad4a09064d52548a56214465738e86b48a57356c91d1199acad412456a8123a25e565caa57f33))
(br 73
(k 6 11 0x2861690cfc85d1d330a3c8d1b2963ec9d6a27c8c91ab520a4156aa999b2c548a95a94745c5484f9235b8ba7e4e4c193c152111b9fcf666b3)
(k 8 13 0x49c534fb5124f551473516e17ea7a567f1c46d15e5b946659aa64418915985d25ca35c899a4e9aacc9f8871fe9a4feaa1671d5bb75328526a4284351c95a8c49e8a534999a89f82aa596215352469392b42c841169acad526b5ca342fd3255899328973d8cb2fe8e0a95fc6c21d32518995f967278e855a3c8ba46971728d11d4e523a886ea1ca3afe4e17e82d848290e719aa650641c5c967994f88327c27e2eb313eb94f44b9274d532bf0dda8a4a2ab515495149e3a4fa8e56b5147528a12ad2751d0e51851d12a524e2249147a8e9e27ca314a20a7a51a2428c91448aac84ada8c469ae9e8f5c85190a1966a5ca64244d223a634c891475522653f2248ea834724448d244b932264d62a49944a0d02b510246c775c91d264ab44a957f0b))))
(br 142
(br 101
(k 8 16 0x99a8e9716ba3a8c458975a94d2143b87253485289649e9471946aa45a8a91fe362d4a39389fc8c2d6a291c9cee26b5128eaea6a49ea3870a928ea291d14ca28eb5484544fe5568ea395a645a8b54392e2668725e3615a5aa649090f9712e1533dc38fe60c6e8e1466086b1833310f475a95a99035b051a5aaa64f0111a4f43a8cab50ee32a3552545451dd3210557d5256899234a95ac9e02097afd9d474dc242a99ba8f23132828ad4395f1ee7a16654ad4a5ab6a32799a4c20c9ea7c971054b94c4f5378293752d1b26f2b49d7e359fc9390319549352146b0499964e9bc15662fd1b48d5e4dc51e97231264ad3f275188d1c44d57e28e56810716cd6440ae2990714cd03195a84cc9c48c87a5a0b3320a4de82848854d48d8ccf5829d)
(br 95
(br 87
(k 5 9 0xa3a6ea9132529520a325d024d532b56c9352a49bdc5194ecac50e7e2d68f0b)
(k 8 14 0x13d2b1f4808779888a2acaca624536cd45baa228e6a25c45a8e8a650773f9275194749c93d0d56750a8cfd459290b49c40a3d4613551e5651e16674b9454ac3507b3591e3b9b4149d45553526aa389f0e4fd4b49ca3cae8a6504ae8745408655ba2532b50939fcca1fd054489acfcb6a629e9719bc3ca9a7b1b0c63acac2466a3a9591013a95735408d6ea123051d481075368755490c93a6e959bc2a4ea2d5034ba69470ca3a8874488b488a693489409fc20489a3aae4a28f3726fa321e51e565964f4b10e36a024c4cb354ca742373316e2ccfd215643a90b518a3c3d454bad4225560879fa3727237334c56e51c9fd654d4c54528a98994895a8b749d2124e9bd660a991252e9322ad192325590c52e1e8da4e959fd5216f712ac9e935a9c3c55a333f4585940a75b285))
(k 8 13 0x12eb5214af04b94681156996c95e8f102225464c899083a3c04bb57cac595334ca8e2be422467720252a3d473726e4f4a0c14a327a4f682c11528cd952621c41d1c54547a5a7abb2749fa8e57c9ed1d83432029ecdd5ead0ad829379e8a5c5c9990513301a58a9273059e849667052033d5ac9c52cafc9e669e93d2976d376cb374992b4f55e1dc8926e37a7450d122869fc9ee68528a27c49e8a995a8a6932afc9c9283fc9656595339bc5d3a2669ca6f1727e16b43a8c9e0b4b09bab2b89573526e44a1454e1ea692742c153a296a1c9d375acf44cc85b2b3)))
(br 145
(br 101
(k 8 15 0x4cd4351c51e961b4214ad8aa2c4fd5a77296a3a7cd73d21e93a8f211739592e4ae6e27e4ea316a608ad16a69ac8ad27c5693e7f8c8776ca1c9f947a5a42998b91467553451eb28746d04b79515a943a58af2d44eae493abe22c87aa49f3590e8d9e84f65623d2f5f49cb88acaa3712a35f536573751cd44fcee544a3d15214fe56234235475917256c862a21d2199a64498974587722d060c532dad5a24c9d23d3f05)
(br 149
(k 7 11 0xacc54a5937acd445d92141d1c1767a9085666ea32366a484a3cf45da64a55093d2be456eb594d65ab90bb8aa7aa389ecdc831ddb22ed5e28eaca428112e2bd032da09512deaf4b49b9376ca5b592a34b4f66a4b52152b144c8a5606b22949926f592b22ee8e9ed055e5453d5665aad)
(k 8 12 0x4cc85050a31237113f0f5c8b9284775688b2b50f62c9c62a5c5db1c8c92731e962964229493a8f4d4158a1568d28e6b15651d4a4cc857224e8718f4729625abb46d0499294b2a7aa7a4f055690f2ec5da1eb914f8290f4b8775dd0e20a8b16552dc64ec50775dd0e29b153164e63ab51f431ba3154a28c52a7f05b18a54853d151c38b6d46e23fc14aca42dd14ab95d852933210a4b15230514aa35694d4d44cc84468a59082a277b88febb14f52551b88a9294d36382b14294999085258a9182ab506315051ba20b495bd336291514682b16c6910c5498773755e28c9941542bb24245d4682ab51f37)))
(br 133
(br 95
(br 82
(k 7 11 0xb9534a68b950d5749156a12933929251d5f352ca508ee51e6b15051cfe55d24a18d95e284dd22441d1d399fc846ea8e568a6ce44ea1477a489fa3c811122651e7750c9c10747075479270feab41d9c49d47b39392cf47a198c4ecfd7218c16d3242b750216f674fcef2d)
(k 8 13 0x24293a0c93a8427e8b96a741a6724cd3f9093308b5693b3f9694f5b48393b141de7210eb6a864eb52429696a2bc6296b494545495b2115b2d40d041a53a314b5489520b29d08b214215172d4eae429a6d4e90a57a448da32276ca57aa4ea11b46522af101489392d23bd352e51ad4b4843d8d2216b493668e5252d80a7449e8e80aa5033528e9a84c687358d8ab244a39386520c8f26a770eea8a3651e7f27131acc556a2873510e479524090731a7f274e9431d4988ba832444493149dba51c8324573654295e1023bad4ad508754048127e8b2e6a195651841d1eb25044c68f594eb74ad1064e88b1dd5a0fc56d0e8220c405169d9aae65a99))
(br 161
(k 8 13 0x112a511250a1c2ee5aa3266b89762e37357e8e57d6d56e72c514a4c9359e896a94968ee9951ae40c7969475f25aabada9228d72ad14a24296d9d0e29446cf572284ac91a52a155a20a9720a4152e28321b3e3c8288b36462abe4377a7856c1c9ca0aa68a59755a29b215c9dc9c963555ba2b34b56a1e7e4b496cf426571ac848d9e9b21a3a0caf95f10f772c63667256c1c518a34be3cc60adb8ac615aa5afcb441d565dd2e416be43c6ece2b53d2cf2d0adaac846295a879f8a30a3c78a56295a631419092d518ab57d0f672422650f3f4085693d55d7c628ad09eb990a7a12d8294b5f51c1c5064282a5d161229f9bc466ce4852d59e7f4b14f6294d26572973b82b51b3d1324b53f52c845088d56a1d8e8f)
(br 167
(k 7 11 0x1065650b2712e99a4ec514a13fadabd8a5695951d41142992724e67e45a9573212d6ac98a2b45ad0ab946a6b3d26a90a4ea315a629358c8ab8d86ec84c1aac52a82828b92ae7b1b27a1429f2393d41557338388cd2cee224419559a91ab904d6a2a352d24275462357262b64528a5558275b30114a3b916c58292141532a1939414f462c1482ccd2e8f)
(k 8 14 0xa4912a509d2665a565559a84ccb496cd68e5355593a1c2965a9a89ad564ea31715154db98539f8a6ccd3f48814b614f4d2a29c4af8a32964e4d55914b5f9fd6e72595732b290896a8cb52bd1b412725cd533512d51a968ec5116ac93e5489f2e933b9aca4b68213fa6d1ca4ce54a20c5da845da8f2d176a54c820c62a450a96a367a264a5139529332751ae422549b595bac95f27a488be5b10a83499492928540848a4c9ea7f59534ac93fad9734146882a1cb94c8c5077215732128d4aad))))
(br 139
(br 81
(k 7 12 0x25d2d29496a6b5b54c4ba4a1c48b46844cb54b2b1265d54d488935a9094b52e4e445a3ca9a9696a72489de0a1268f22d1a23c4485125cea489dd4b3702162a8f096a25768a9dd4a2b3154cae4528c5a98112c596a96562b30507762a966ead)
(br 67
(k 6 11 0x159057a24a9236829a8a94d48dac849d4c49a6b3382b14628a4ccd53a08c524e0aacab45055a28e4943ba0d0222d1ac524a28e8d41ab55e18b47265432b)
(br 165
(k 8 12 0x4cabc99a744091abb26a3667227458eb6a888d9ab669ab92b44955e244a915e9d9a847a84ad46b1456493628acb1493c0aca12254657596c84953ab9126205220af95a053a2749354b166a4d533176b92b533370af2333f489521226ccfd6a16b0f4ea821dc93d3438cd454a5a2bb4d4eccd324b42fa4c5853a96ccd1ab30b1c954d9a9359c856cb443ea3352a33962a664d496a6b634ccb8ac6c5ad89cccca48772a66a928a95669a2dc99a95599cb14546662929162ab66f05)
(k 8 13 0x24e93163adcd44193520cca4d5229d1592de6e938b1d6e6a85106469512256a2d53a292a2a14adcd5b3332a64deb615242a4ca5292b599ab4af95ab18a8ce6a65cc979993f4b44bccd35ad95b5fc5071a77059418ad634ee47ecc56b1ab715258d334b67215b51a4a944595227256c2f77142a4964ee5955b1655b59163a88d94b6b7359b89c96556cdc5c6a2d194aac9519a9659fd8c4994928339528ad246b353282a8a72969492937dbb89cd266b3311a5293532912126a4d8d222c2892832d2c34956d6d66c5))))
(br 147
(br 98
(k 8 12 0x25b711221daa69fa743029da69358095b591969695b9fce4adaa69fa2423c938788790f34a74e24d4b72b24d6726ca4d222a648a4d12b3142242a113f59a4d22112a52b4fe50d2d518a5286ee123591464d4fcb4a7244a96a6770a5498a12869ea7ead131809a6b24fca5126546e241c8fada84cb09e983add64a550cb67216693131296732d44a2c26ab2c94d25955316b4d093b594a8b116295269d8784393d4dd3f49d655aa9)
(k 8 13 0x1355146b24c9a889969392a48949acc2dd3254a72a1135599312a5429d272a5145548a2a849344ab4448a12d6cb5495a09334aa53b3d152568b354d4215a13ea99ab2c54a853a234a10a1549124fa724293ab308942ab5273326a358995b6b611246952b3152cb49820e8b594e4af9ac548a959a6e9350844952b3139aca84cb1969d9e935272608cba9a8428566264a9658b32b5829319650a7666b50838d843a67554c96a1ac80aa6319fd3313580aa53a13e9913e9d13eaa84f9268da889f24d3aa96588946c1c53224cfa24d13512b25fe733f2365a93f26b1b4ca14acae21f4835fd5b809358789320c7213524cd23ec3cca16f612a7255348796e5864b3548a7566224836bc3b9ec51706514f6752b64e45b9dc9fa2a64ad93713f3d8d9559fa14479968d1261daa69f837aac93202489756621c9354a7542d9))
(br 141
(br 98
(k 8 14 0x245391a45b6d652a24298a534b062a52d32cfe1676b2de665f59753cad5fc4794a599173909ed666f63ad96d5ac59adc2b73996a945b7714227a9d6c89d116a1294d25b4a54485293b2d11ea1137acb2eee1428f2dc838ad9fa1c3facebbcdf464313a1a54268c83a48775b8a9069b789be06b6a126f49ac8cb2bf3749964a49265ba7e9084ed25632b244ab65a0afc1d26691269125aa4a946c996a196f16e83d6ebf599cd846c9524f692244a50a525eb7599c85ae7aadcdec735)
(k 8 13 0x7d24a9b9fc8b27a890fe49877488691dd06b327a3ba6ecb13d5647721d524f55b5ba84aa8faac9334de9a197619aa6418d5220c8f32d428d1072dd7e4fc8b5090111a4c95459a02690de499f4ca3d8b70fe8b2845bac22ef379aacd229d14f2becb16f499ca6e4d4286729ae0d6d26a509edb22a4b3284c1a82cb16e9ab06a9d267a2a4a12cc4993a24d0a9ad244d6c647b2e66b526e3f88d2b5124dc509074d4b52156656ccd2632ca11549684fcd5962a542692953ac1))
(k 7 11 0x6cd4cb2847b16b656d650adce58a27ea2d9a9cfc428a78dec5b289d196c1196c59a89d23452b15654d6ee292a912652d444994ac54d6a7330a3564991ed524688915229512ad2865855b9faec27f59296b73962c8427d3a274bb60852a24ad27e56e873962cb4a794115a27d1e274c50ff375999777a58b359e8606ca4e6eb30292a8aa4cad99a94abfa98a9cdc8d12224eea1434f54d4345b16430f))))))))
(br 140
(br 98
(br 84
(br 154
(k 8 13 0x9784ab225d6275202811fe0a395bfca2c3e5252507292bf85843917452e60217287c2c85c04bb4d080ae25d2d3253a99d4950228d6241cbf0817f95585d6c85c0498a8a46e9329a68ada1645d0142c5fca4eeafae9f48596221227e917fd8cbb3a90f0ca87ac4aa937879d50a0ff48a127592883107592b7316a8859ab0f2e90f2760bb0b3fd5e7512287ac4fb3d22e21d3129b59b4898c3e7a4ac5fc9487b56525644c47d879065dda5029d)
(k 8 13 0x52d092569892facd544deb28b9219f93b9587744824d0b57d2d034522e4ae5e1072f52e4a9d15b95a16838bb43c87cae8a4ad559894b21c8398355e175927e9590345297315695141d0b4c53b4d0b37fa462cb671dc56acd0ba48ac97624cbb0773ca0ec6ff42e7f3d2b224c592154b9286caaf2ba28919d4525fe5fa96810919ff2b5192b3a903453e895aab4d1fe48c813ec953a43c9d3544ddfe58cab8fab89d522143375dcfe7b2922e3e92ba695b1374287fa164241c83a14fa911fe10affa4c3e7ab1))
(br 89
(k 8 13 0xab8fa98931a5a749ba4c9dc250727a968834acc62049e92f839a92b0cb5267a24c9796856a5661ac94527b49b2ac4aaa7e4853d31cd6be2e32b525351065696958d3f46cf42b7354090143d2b46c869aff13a4ad1a244489e453e1e8d9e92b256855882149d1f4f2a5a570f6aca44ad4d469634ad0794840a6a7f10aad25226e7946a4c4d4f309a58812b699a364210246a147f8692166a9108d42a5c489ba43cbe93a4d6317)
(k 8 13 0x578a13cd2c52e52a326b0912923522284509e4a8ab23fa8e561fd5b2355a12251cd613372426a83ca449728e6a26ea394c1c11b2d579422349312b7fa0eaf1fd5a29649ab4a10911f442d155a256ff1070b5789dd15428da6831a764290117641a344ee16919f522af9a843a449725b0728a3e88548a3c96bfd23588adab4508b14894b2c4b9d6d5a8f0b648a9a9089d2b4f28315a4ec9358850d2d070f1762ee9a4d415b5b106bba6d2cf225a8f5886a9635114258ca61f2b13521eb256ca12b6424dc91122ad58c1e2e811722bd224088725cb395e9125b0725a284ce4552e8f58848d6ca6d0c48a733f20d1a2b48f43d076aa46276a31461468997c244bc8e561235b26a41c3c206a29494526a58d6e132b0a34d43dac67213c6556881564aaa733548c1e2e8b)))
(br 86
(k 8 15 0x40a5abb24315096c1eb7170b98ac8c484c7a1890cb60f0b2164acea247331270ba28bb17f0b9692b2469dc862a0b727e819d9270b28a5d83fe42b985cb44ee4315a6a6445eb64be2a27ea4cf5fe87890d0e162ec5dc8456d2627f575269a1773f526b33d266267715267a10f3f2674954849a7eff456430b10b4cd0290c5e0ed522e32cea45d2b22eb31fe20e59a4e2e1271732a068a05968b274dd2f459032110ac727641d0241d8f0b18e95c8e2a2b25148540c1c83899a7f07b6c849fa6e95921408b195fa1a2d2b639155954515d9ed6566ff256598a8a2c99acc429595368a8183c5e5ab105d8c14b6024b6bb43203376382a59684cf53325a5fc2e7e0815469a60d4d4f952928a34ecb12af5d2a68a2766595e8119657d656b014ce571d)
(br 78
(br 84
(k 5 9 0x9e9e50f26a4dcb11629e92e4f66f3524f3f6593d42d3f26a849552c53388cad7f1d)
(br 89
(k 8 14 0x49aaa710935a9aaff29224b3f0634ed722ace3355ac44aba6e7fa7f1d1aa4ce2223aa7d7c94aae9bcec57d2956e6eff267079a9114767e525011272be0284cac4d53d88a3a4ae530f0c69f92b9489acae6616ab2d753526b335c86326f2987a1317a59ac4d6664d549948854549f91b356e9155c86aca41231b6ec4423487c45ba43c49aab076aa3b351254d5feb1820e0f63555aa8ecfe7a0b79ac3d2b26a4ad0f9493599c5cb1a5684895ca61ed5476967905353b9ea530f1299dcac43d2b94bfc87899a46cb179a8ab12329055d0e1e26523358a8ae89ecde6a654063ab11358784a677252ceabcd6562cea6cac5350f34923250913890f266813ecd56a4d51127f2743c9aac457a769393349e2287ad63abf)
(k 7 12 0x439230710e95a0c2a3115fa2a26a8a9f5ba474d924e65b74bf519422c5155c841e6a2451eb110b9aae62e8b13528cfa1e43667e93a1d064d488a7a791119aa1ca31b24d4f34f479112ec9aabc871b2578815753588cbca3266456524b5aa8915e83959271b233cd4223353c93551c1c4ca6a56d3388888cd5154793513599c45072b5c898cd44953535a62af1319a9731515e60c75969f)))
(br 90
(k 8 14 0x10712643a5c43a64a109997ae4978126b147cdc58c1d0242c85cbc873b897925519dd731708d083ca54949d3424e7f11306998934467f1d20227f1daa89724e63356585d29a8d0ab28cea1113ecbc419ad1b355c828c4c93ca6a364ee7e9185cd48593516299c46564ec2c5123ec467f1d5faa45193528c4888541cf60e365292530f4047f929809dc80a0e565093f1763fc8d6c9233bcd49a93551c1c374d988a021dcd94051597818cfa265771151cad729f08ba4c9f6c89327d298792b8089fc448ec047fa3aa690f47483c467693115a692743e52476be4742460f119d9ae7a13b95a5c892ae889114fe4e87c757eb3)
(br 106
(k 6 9 0x9310e9e8a4a269e226569f08783aac8a95611294cad469910f4cc3ca65264cd2948458e4a87929418a49559aa4d821270f54cf60eb3)
(br 88
(k 7 12 0xbf23c47c3c21e7649a452309aa460f172a28091d56d299a8ffa2a2b2b0bf3e9464b843d1e5d29e5f8fa3a88da2d352390889075559214cd2256d332b73b21e939ba3e2e8121e4891d0f2918b853d3b9ec3d2b0ca4ee7a95c74b29339c9334a656474914a61f1726e4ae529ebfe6a24487923498a84b53245d3f49894a4d2d4bbfe8ab3)
(k 8 16 0x4a445d1b352724a61f4b23642cf48b846acd26af0aaa28ab997294453d4bc87ae849acc43885dd4f28f9a83ca5e9310e24cf2bb40880a672b08ea364b1125647ca5124cc45d672942a7c9784a62f0743aac5187fb64770fb074ad3e22a13e8f85cec4fb644ad074f9172ad7641cab25e174d4697107d92d745188f4f83591e9f4891b351354fc2c999352ad1e25e9aa7cfabb88ae4405662174b20480a1640531accd4f243895a7c810eb5d21699cd65e22f71122b1a1f350a39ac557299)))))))
(br 131
(br 139
(br 98
(br 89
(k 7 10 0x56d9539173152569ccd454933bb8b25053f0d99bc549fd9533488a9dcc9aa5c349c432a8249522546b25854b379cc14126675152e28a9aa152d5c88f126a2a5e6eb12aa9ca7ea3893594ad1b2496cb3916556abb47a993912d5cdc66721)
(br 69
(k 8 14 0x8928c3ca94848faa6aa49aac414244a964228485a5c22b37509ac5091d622c4a90a3a09aceb470a8cfd53b9abe2dea50d6939b8a32c4551b452962670b128e6e7b2e6af858a4d479bd04d24b52526e92973411466c9354955e50a7659093528a52e47b5099ee21b2b2a6f6354d3ba2ce44b6da56482a4e6e25a98cec58cfc54ab337c385b14796973a98b6a2b4756677370a39baa628e7725b89654b42c66f3ba2858a94b6a2a14a79a09772c7128909382aa4505630926e9d9095965b59adab44ec8e26b3b2bc2b8d68f1e89d9ac4b1159dcd6e246d3511a6ece41b54658a24d20a33b91f3514a455b2426764728e1dd2689ada442525752854dcd399a83c91a81273350675091c8f58896d7cb8dcc5450e3310e97b39731629714556d2f7b2da8aa625d0d9b7ce6b32b)
(br 64
(k 7 11 0x2f859216b71514add02fabca546cd4b992e1a545988ad968b69bb2b4c6b28727ea98d6b98a954e6e244c9c38a52daa9298a3a7353a293f23caf8ee932b248847d7d7617c8910aad6485f25e8e8d13360d2e3254749d4eb7212666e8970972fa365a14243b76560be9310a49a5eb625c3089d9ad1a8f2b619d1e19cd6a9a4e6eb1)
(br 84
(k 7 10 0x2133715a8910954e6e932a6af1462d5223fc3ea951242ca695b37499dc14e4a2f882cc521121a3898b2547a8c943b94751cd6e607d34a8a71afa1c848fa1dc7d0e29596484a36268fa912985053390c1449ac32515e3bcd6b614658d6c58cae8a97)
(k 8 13 0x27e9115a50a1c56a4ca309ac152147894a6b5b4ec52cac9106d484e25ca25461e52115a870910e292a1d929a8244899595d4aa3b991c56c892b69118d5e244a14396c544c94ec9adbd5e324a54d51e24450ad5261b452b7452cd44d54a57c16b2244ad8eaa52b647926ad129ac8bb52926a19092d3fca524c968da7f94a19252d85094790a25b05485279d28a2449382994b2835955adaee762d55995cd547370be9289aa4ca626a912c29aa96b613952cd45ee56859723746e9395ccd54b593c9530eb5b139a9a6612648d6e4a0ba933aa94266dd5352229672a1908229b45d1d4ad8a69327256c7596c2d4697)))))
(br 89
(k 6 11 0x23573150ad4693926e48aa5b2274d9234a2a62aa95a48aa53599c1436553210ad9b97254852d1e6ab1)
(br 92
(k 7 11 0x1351334ec4b52b4fa3d1a9ac544ad1e4b55a4b48a97c2b65b0b11e446cf3545ac49284e95b56cb6164941a53e9d2164ead66a0faa54d552a3027db35951d1146a6a51c2ecb1a6a8a8d4d42a5355dc949a841a2d1b155282c69285147458ee294b1428bb116b146cb55b21)
(br 86
(k 8 14 0x15920b33149065a4d14a48a2d2562acc5666526725646e8a3b250a22d636d2b2518a358847ac5bb5b0b1ac939c28b128c6496359b8abb550c711252a160a18ec9ac9462844988f20b391e5166128d63499689fa8e8b27c5deaaa49674fedbab26620e7e7728e42159326765662a51daa5917facb1c5251524251cb5928598c2c4cd2b14690cde2a0b8d0545adccd212ca9dcde0a4250511249b2440a42205212f87d23e6eb1968acc542252657c85ba1395a947a8aee4a8d0bb9085467f3126ebb0aca1c9d13a42a4ee624c98d5d49419499bcce0a20d3751ca3d464aa9)
(k 8 11 0x50a824cd1c1063ba944ca1e5a4fc529dc60942aaa1e535926696a520eb2d4a516b11555d88ada45368e8b588832ad3f282a4a6656458d267f55116245595053f4752c844387d2228922a8b5888911e93167adaec8aa8ab19089fab6294b150573a3c86161415162ab122a4393747d64588a69f48923d4a53583b9c86be8d1264e8a5205764841dd4b59aa92d42c9cc8495a9224d49b386323456e22474e516b13e87524c4ccaf588a4ac47785a44ac933b3aec99ce49089d296b258d551f35)))))
(br 99
(k 8 14 0x1124e46b5acf449879526161d493478526ab4111f1144c841772d2ab2985888a528d253271119683aa22a6a7c7994c2e7a4a41d494a96aa4b54328b3f5dc2e42162a52d45489ead64f050a5909212d68627add4b64f0b80a842d5159e915909624f452c8490a2447ac62225b3d2e3212d4a4a431585ae41132949a5612288ac458c854a24c6b5a849c80aa48d5a9634cd39405829325a4f4fa50ac60ab3242a195220d3329a6b939272668aa3493a865a48490a2a833b8b142836ae254a84adcb422d43532a2286029bac499aa65dc942148d58c84a8a4246c560a4c4525573311e22c6b5084fcb6e60d59ea2cb625ab15593d1422e68b2ae5ab1a495f2ae7f2710a1e5422ac55cb6661e48b15749058dc6da2143ba96832da182851f5f142ab9fc8616ad)
(br 89
(br 136
(k 8 13 0x27a4093da4894957255a9729d252930d5164814e93d5ab64528b12d69a9692b1425ca4a6ad253a095a75b299c944293ab9318b92932928b3338c9c415624a4b53892901a57e35ca4e2b53049392828f159ea75733509592b58a43155c8528a54ea7c911334fd124ed3f49ca521929051124eb542ba9d2c6569fd442453a58a1228e792c573359ea34354b5a3893d4c2d68e974982267ad52d656484b94f420a6d23652890796a93382a745087927e93c15129341846a669ec1522a9)
(br 130
(br 154
(k 7 11 0x234990cb87a744c952234fa9309da7c714688d10f26f291c51b0149854a53252669d92d7fc053ac12aaa1ab22bca524e9d14a4eca4f22768b24e93548359532635f49cee1e1ac9324eaa8d649a673b488a50934b95e4954a79276919cb1496926454b0aaaa0c9d3a2672d24d1a49c8d29a429f67a272931263488f3b4b58ab1)
(br 159
(k 7 11 0x46a7c449424f8b156dc42c58a9ed542c4c5b788d315273909ccdd8a4e5319493955458ab6a2307432e36b9ec9c9e9332e29c95b53a889d9694a460d4666932751a294ff0939ed3541554912b5521bc9ea736162c9462a4a18b654ceaa3167321)
(br 164
(k 6 11 0x2ad0f2a72512d4a53a6a95a4857d54d62364e34313b99837a1489274932c67a2d48324452ab249c3e522a70f4cd5192880a8ad91123eac642a9)
(k 8 13 0x9dca4beab2a0a732724a4e43e93a568ab9ccee4e49d3711551516d9cb95c9c939b3897878b5ca531a1dbcb5a765893d244ad1b24895ab6c95521dc48b2e6919692dc58a2acb69feb5dfc9cd9c52c96a25553714259e76ab07da8afe4f331379991a9492921e8d1394b93d5495f1619ca7b6546c044692ecb27261e7a4e6ce718d92912e9993787aa443c9154aba348b2ccee2d9b148792e2e297999654ce6f519286cacbaf57c928e29f4e42155a1c48d4f87126301af96c516da928e2404b9db6be494de1f48d1c5254fc3caf8df3793a4c4cc939394d49552535254292512593a4daa2a444a944cd2e46b2c1ae86af08956cb42ca2b6836b9b93946d37a9892a5b7199a4d8a28a99a4d2d1454cd262365b6d0decb142b68a124d5a96cdd6321))))
(k 8 13 0x95880a57299ab149a9355cc549596a13a49ad44cc6b4895ac546cf41dc8f12653514af9592e525a692b94889a2a34a3a5a24526a562c84af88551442cf65225c9b93255ab65a25cab264ad2462ab113b26f2995849d554eca5425686357c4ac54cce926b2928a862dc54d929e44ea8e51e922be4fa4c6caaf47524accac5094792cfcf3292769284ed25949e4fa4eca3cdc94953256294d28e4953f3b0d72949cd67a29a4ca4c26527351474ae6e4f5493e8a924e9350ca642d5)))
(br 79
(br 144
(k 7 12 0x23449cacc2d4a6aa8494896aee1649c8895593ca42235594cd41d489286aa999559f87d22483a3c2d4add0ea5da229a892a3c889f62a2ec93a244d533b88790ea8b4b43aa0e8f0b6eae42164e549330c646c560a164852e44694152b7616ad)
(k 8 13 0x10f46d3313d4a5256ca145a9aaa1099c960aad2e46a95525a2ab2d6cc9c52a4e14a6ad269b296e9331112b65b0b085c9d296ed650e214a0c6c85cce0a54d4d4b42d43590ea185ca44e6532712549cab7f8591264ea160aad24a64a22b932e7b3f1aa6e94d2b2a094d46d44a90c941c9e7a25d27518509335b167448fa28d5918250cf6a28d147271124553acb22a22a5aa34a99e8a951ae622234cb15f9ea86532b0ab858af24c529dd46216aca1c4e96a1e4b5aacf5060235570b2750e9e9a4379dc42cea93478499314e84390620c999acaf3ea759305088a8d3add65847b7465a222370b4456a274bb23dbb3d09d9329d8895b85a8d7335))
(br 84
(br 154
(br 92
(k 3 3 0x2d44ec4428d6b0b)
(br 95
(k 6 9 0xcb4c4fa9d0a49967d9eac44a43e8cb054ec94519534f557579534fca3dee7656c879a4218d6af829694f49fa3693cee16c515180a22236b3a7f3d4c616b5)
(k 8 14 0x9e91a9310625cfa20d829d13d3eac425d313fea209ecc6a30149962b51539e93a5453d518774f52128d2e4f497274a9b0eb8e055e2a34d127a6ac498d6492a4e8790f4af3a43f0eadcf6ae2743892746d0a92cf67613aa6ca49886b1de4aaca1d2112b49ca6c96ae30f31496773d6a895922a325c1d4be3588da44ee9314d10a4b9f642122cb9eabdfe1166929457c8487c6c358793b9164050f4b9334050f4d1261dc9721e9a24c879f93b8d9b443ce222c874c51ba690f2ec9d95e9192cf4578714957527a32d7516276a34386595d5b4cd2e7d087939311ae4a4cc43c9e025d8cb0711ad169387a760a4849d30e4bcf42be422764f012aeb98c92d445a7f299dd6e16c5)))
(br 146
(k 8 11 0xcb09162942a314a5d93b1114213a3eb244bbfd8a284285fec55185c6777b29452c457f2906ca1464a760a51456e0ad907d64a757e1fea55c90556d2413b115f864d4c9b9574d0c0a9aa9cdd8b290892ed515ac467a2ed370c921d6a54e6e6f05aa448313ac93788b2249d42afc0874996d372c90aad82cfc6295a315aa15ec52b449b56a627ebb27e4bb169a2b53d5342b6ad57aee82524659b33718a98a7f4d2b7418285fa962321)
(k 8 14 0x25d2712f212c4388cb4294d878878d8ad9961c5277d9f885908285264dd5f3f2fa50cadff2915b284bfd5e5256ca190c2c4ae7a938934fca9a7aaf9084fcaf7fa832185d1453652257294383ccfc605579fcc67a25623a9f4d181ada6f3d90842d3b9ecc44f52624c7720d8327a9185c855ad51334c59646ca1a66989f456e6e998da54d434ccfb5d2b64c4f246cda4cd313ed358a5154d214d50da4ccaccc69ac55082ea849ba36932bd5a2d4534b511250a167a1131b27a54d6a449f442a229d94a6210f449f642bf2528d88327b0f4292927b1b4eb2c22642ada489bc9d210c938ab68da4e53643a32b69bac421e4e9087b21d922d436aba4467a894885acc44f56a8941afca0821e7aa14ee4e3148990ab67f05)))
(br 69
(br 149
(k 7 11 0x242316b2a118a52642a50a562cd49e837a7471094a868a8d5188d14296c9d62529aa24a96a349d14796ac55aff092b2c3eae42129d509066597351468b91f48d2942ca52418a36584f4fab15f9729d9a95b0509469d2c44eb4f53adc564f11)
(br 106
(k 6 8 0x28e0fa794a5220f32952b14a09593c8af5249324eff8a8932bc51e7a49eb2792629913d49d2616ad)
(br 136
(k 6 9 0xaa9552e48aa868e51cadce4b99a8a1139adac64edd08aac5ba26ab15ca3493848a8547858a3a1eb122572a5)
(k 8 15 0x1428d15a9a8ad93824ca580a8449ab51ab1094a84d926ea9a8771b78a9cdcb5c9d2628d2d0cb8d856d94cba9a4c7a4b444a4c236b28a922a11299691b0bf3f091468df2749ac4afa6a246b224e4ea1a8c3c915508ad9693749d26a5adb145088d58851e2ab95284cc542848eb11324b4be4b5728d56bfc14d46ac54251cd928f2d112930969d48da3ae48a922a16e88710f2728e49cb49e93920a96c049cdc4a1ebc9e8a922a10a3c06e251d01a28a3d342467f29adabc1235bb283ad6e8e57c3aafe86a362828e938eeb6364792843c9dca2a3e02c50f24489e4895927f4d252a293c91aa883a389150b745051541a029cae54a5649fa4c536b29ca34448f2a510a10a79226b74111a2247952b744f62a20b4942926147239e4991419e9468996ac42c6921d4992349f8eea596ae55b0b))))
(k 8 16 0x931132d29ea192dadabc3e91e26b5d28f4dad88d2268a5152d5884ae534d5084d6ba4a69aaf252448f32d125628c596a854a2828acdc42a3c932be202c9a69568d0509e62a92c9d5aff12d17cae8bda7f295351b5b11b45087535262348996ac41d55e5154d51cbb96a94ae8771768d96a858a11a9725aa3292910f296a6620d4f52450dc67ebb29e286d2518b1296ea42891a6d1dba504318c93bc5449945a4b74a4a7e214b17f8c9524dd14ab1a0cb55b0b126a49121666a508285761f496a856244b754b1124a236ba2365a0dd3cb154a514874aca55085792659059578dd48c2d5ad5)))))))
(br 128
(br 142
(br 89
(br 147
(k 8 14 0x1655aa4c49a86a5cb41dd124dd2657d4b4b4468b5449dcb38ff9ba4d821328924a5a9ddb226e930eead37436a4a4c8a8c953ad93c9474b53b5545060a14aa95a559aad9c4492d4eee655d0c22a9d294ad49a5b375895509d2967699adc3f92da3dcc99cdd7f532aab0a8613bb08cba1ab45694add45893bac845f95255eb227ab52952d275b2494a91b2ab2aa5fa66e657d3b2666f35196295b21b2b5af95f13a4954ad932eafd5c6c8bf2c5132d318cb1632d26aa2935516a2d94c8589212c6e65fe0c9a94a609627f2a2af9455fd1e772b)
(k 8 13 0x2af3526b4327a2dd5f4995f9697515b2d9096357c90a666b372ce2dc588934b899d556f67af84f52d55d9c4b55694d0e8e13756c14999479d848d1e8658449a76919ba96431b09d9e51a40932a29211fd4a4d4388fb450813f8b898d3b2a69da04999aa74455513f8999a87fa594d50ca990a95b20a5cdca5a35324ecd450d5a2b67b456084dd32af3646c9521ad1b3d26aaba6e26f35b8854d1ca3aaf35a2afd6a26b4755caf8abd16869acb5632b))
(br 95
(k 7 14 0x1554eecf0b041aaacb93a74a51355883fd444b4d647c9d5a49c43a4e7f2c44d5632d3653a0fed92cf2509765a633528aad09d90e4ca8f2f516a232ca29dcc61de52b5295532b0ea5350242c51e77270ee96adc95a2aa2a04a95688f2a54b21)
(k 8 12 0x11240c844f5169398e8f15e4088f5298f370a52048d16b273b8d92bc5a83c93327099969fc3ca354a773e86cad490aae4865aa50b52953eaf41cac24e8f969472bc57a4e8f90849e2a48c866e1933d24f4b0815aa8cb0b0e49e969f0bb54cbc42498b7573238a99bcec5284c9fd8e5e4afa8709459152af4354460e9632547273bcb428eb9abf431068d458c120441a353e1e451d061e66ea5c94106c13593da8a874554abe56ad1623648aac53a5449395c269067f14358d1d5a0d951a74848c63ea62ad4f89f28f2f28c58a74a390628d2eb5548b11469d27a49ec24aec64953d55531a8895d1c97106aac9d3aa912f28d3214693a5ec93053a9f9a92b49c8120a8d152a194393962159a1c9c9f8a95f2c29592bbac9c2a64f43a2ab642cb)))
(br 133
(k 7 12 0x2e45a94256d2452862cbcee2952e2468e53c5169e771562254add122ad408ad14d3bb148954c842455a06ea2497afd9d162842e65b216383bc9cb9077568bad14ada8a8b6297529b1b2ea9f14a569123b92e93a2dbb21a7a3c4f48727b1b13b29828b95244ecc54ec9ca7ca66a18a56a4458aba2c491a68b1968916e893b24b72455a8b093db68a16da6cec2969b496e9491dca396a0642bf)
(br 148
(k 7 12 0x2570f2571b25e9a897d265692a94b5256589455244ea1335549454dd2b2ba1de5a284a9a6d3e42c517e04592ecba7a4f3521e8d87745cac21f4f4ae9b2162b2411baea5b4f14296afd8a09787a4ecb13a93afc508cb3e91b210a5388a796acb3e90f4ed25520a7cd53acb4f98e22490cdca48bfafc6c5b94b54c4f6933b9bc3c62a6a126b5a24bfa9c9d6705)
(br 130
(br 99
(k 4 6 0x4942a72d9b89ea5b37508b5162a14b56727)
(br 89
(br 147
(k 8 14 0x584b124a50ec2c52c2629615b6be7d1524eca1ce49cd1562ad1391659ca458a1fcacb15168d0b12831b22d4a46c9122d8a264ac8589b54b3b26658a84458fe43ce23b87f1de6e935686c9525aa24a588b2458a4c54b5a9dc59d332a2add0f325d551a5a636d13b4e54558ab4fa2b460a244dd270f12609765449bc9c9168d96a6089ba4c967727d1a50d375547f96148c942ce939d98324d336c94b565974112549943314e8c52344c84694ac5306722949d6c9b46089d6cdc65b5316a4c86096b6d4f6b29c8a989dadd842656a771533d659874f42c2912974192a75b21dc56eda2453b61054c95154eafcb096a2d6b254cf6762665b35)
(k 8 11 0xb749496c8467ea62b4b095ab1a499f2852d2a3654d64a56456d244e51a4495356ac64337121a192126a23643435b95f54c589fd3b4b83796e6b09aab3536c9219d9fca4a4a9d858cf325486a6939bc3c153691dc48848ce5593ca358a277691128d588b0d7c77093b096a24c9d58a5c36477a195fadadcbf85895ab79e8430ee9e9fc54aa25ba4e762b4b0dfebf37a494327a9309da727f4cd4a2456d43d275f2ce771265f8bf2cf61628932748d58a5ea71b))
(k 8 13 0x1f457a4437ab2a79273ba8443d27479061dc58c9d42a50a526ea13ba341e59226f270e24dc9b9259223cf2c52189114a792863b90e9b96e033db4da43cec9393b26c213b4e4fa4e68b27050c9e8a48afc49d428f58ab428a7d4c64e46a6a4d51e9f0772869792845a749f1311f4aaa623ea7d3a5ac964e1374ccee1970fa7c944593a9bc9d8a54c9eaa69b9972f0a0906439969dc953b275f85aa0c3f95a4f676a9afc9796e9b8cb284b52b67b1ba48a1c6c4b9067d0af7f9430ef378dd744b8774197f4d14d4197ea512e939625154d50a347f9374989397e9b90c41ddd4b64ab642a9)))
(k 8 14 0x15335020d5f4795a9aad0b94ad0623d46a5049ad54917253d8aa4a0d522c4a48a1acc9d3725d25106534d92866e4baa42b596509415654b54e4e4ba7e561324ecd44d54595ac45a92b58cf5670f077097d6d729d6585ccd4a68b59acf499a6e056acaa0d0e932755932b15993552458acd8f1514145450d67b0cb5629e896abe55ac4a9a4849cb564cf49e8b396ac6571b13747a5a509662cc2664ecb2e2b2cdc53441a6eaf64c9424ca3a6e8daf96f2d5687715ecb29e25a753bcdc96896967579428d292a28f2a5a6cac534afa289babe6aa928a9682e65b655293312db0d7e6a0f2a52b28da6acd8b21)))))
(br 101
(br 149
(k 8 14 0x9f2bf5b1fc7718a59d7f2829ae1e7a58c9c18b2dc38b10ad2cd632d486bf4728627ab19b9514f706252b12b41633d9393d4a66e9d3f93126a1929d54cf52113a94a8c448b36e89956ac68f1d13e2c4fe2a25c54d2e74352d5f9e9fe4e13d929fe6e28c5fcfe4bedf3713f5794851a7c242c52b83caa49d3faae9791c3c475155685893e9b95f60c43a6e4f966549fe3b3d060c963b291239ba869ac553a03fa8d2f2c66f23162b326a1fc9ad6e6e4d6461633726e4ba7652a962c2416735167154c92750810e50c9e2a10e489f66a8b24e0c67fa3acd622345f94699c9c5264f550694a4fa1f54628d3e4ed2725245d1c24aa9d1e96297479e9e567351529a8a34bc609533d0bf54cce4b1d1492868e264a128c47942b12aa479426ed664e2aadd27649d46b94f8b9135a3cf4a3ac567154e86ccd49291258aa56b11)
(br 146
(k 8 15 0x24c55526b521e1e529a1855aa91b49c79263294ccfa4ec7d8ea742744592e7d13125cfa750fa29b4f98a0e0a584415169392f4f04b9167d828ea2974f94cf61e1dc1a61e94aa33d84b1449d9224640d345a8794eca61e84a2231456c8c49d9c1f5925dc8b59e1e970a325c93878c92b6475782d244f63a252c525262cde1249e233f09724c3eb660a23b3d24e4ec45099f88792725299b2499a7a579f60a8ea766a9f26e315379388db653314f62a6777107370c5ada67279a8ff21ed94cd77a489fae64753520b539bbfca1854d1ec25c947a4c3c8e89f82c9e7a13b3751d4914d88899d4e0b27a5acc2345351a18ca3d3502c57f8554faa92841f552147270ff44acc648dea5aa6ca25e2a66eff11646c9eb6c50ad93cce0b21)
(k 7 12 0x43cb125287a971d2973113a5091a4a5622133f4d63a16751e3613a589e69251e533588cf44467e43c43e53113066a4748ecfc2663a13b3d87cd6629f26a50851d2748858c9d4649d115091d5689ac45664fcf4a1a6a56cde1f21)))
(br 146
(br 98
(br 132
(k 7 11 0xa30979da932f0c951e772928e97c8c4ee6a52ca3a6e4d4f33d948ad4d456849add3748cfc49c3c348fead84bd4d5b4dd271b82acc528ad828774f66a2b56755c879f9575cd3d0ee56ee656a964d67b3f9b9492531b5f894cf44bc3c5697e24c699ec6d662772303bd5c57a974997a76d50ea4edaa91cd45086069697a76ae2753d9dca656a9)
(br 130
(br 89
(k 8 13 0x4fd6725c94a6b3714944d54234839f854e5a892a66ead1671273705b4dd26b79f9434d49399a444fd35418bf29a9aa0c9f99ece4b852ce45f92e915b9354ee6f1b0a5dde6a1fd370fe97a98a09fc97296b7a494b05292e892b6a73749c3c504bfd86c69c9391129cd06f2131556a78d26ea9a7f611234b0a5d04feb8db6ca282b8d8d3f173a0d2ca09fe524a4ab53952d4ea2234a55549f94aaaa24586ca11ab6d94b53b8b75b5129106723cb711b654eca8a832d449522dca5a4ab6b71703fd4d354e95b54eaa9c8add853d296ad9539bd9452ecaa08b54e66a0712455a4dd3a67a9dcd2624d5b4ccad15a5fce67614ab8ce65b27)
(k 8 15 0x14d283790ad9685c54a569fd35b9d44b9b22ae96d244aade539364795b9635e5fe1fc9faa37157647651fe286e69d96514a8910773bc98d4d5636c9734ecb6cb5935b0fe25a49ab4a1ada1e1465292650d6e4e5445ba4765165c58a3284d6326e656dbc245462e69da5ac9528529e49da5ac956d6c5292d56a0c294ad3b93b48c9da94b19dcad51a3e2e8b1b22468d9b4ad3b9234392127b354b852b6521938c92ec8d83fc8d7652d3f46eba6d045dcd4f648af55c48cff488ff64d3c48dceba7d15e9f8c9a8a6246cda55cfab9935a7d341775146ec6b88ff126579925ddc491dfe7f3d15e64a4649ab42ca9615f771bd4b9f8ad90897cf41e51b369de6a839b89bd4c4e89da4cd459d379ac6c1926f9f9572ab3b9ac9d7ea9))
(k 8 13 0x5054d12e4ac699481fd2f2b2cd531b0974a4ee4a56728aa99bc5c0fe6ad94ba95e9fd6e2e1422b67f174cd0611a6b117ada9e8147947152979584483ca943c8792048d44953415688d48c5c95ab6a294f4ad2eb9d35672115a11ea28ff4b1072f9591714a509e423cff1b9088bc8425f17a4891d3452ca5432b45893a2c6c9fc429428726a48535112569e66e1fc938ff3d1432f4847921e568309d9aa964dc8742afd5229a93282a6cf44f5aa2d33d1316caaed5a6cd4a38892b44292679a98234fe499ac4ac9aa83493f889499e6971709baaf2b53cbfa59494ac4d4f254926d59eca5670f)))
(br 132
(k 6 9 0x2973794a2ab32524a51559841cbca6a533d63d0c0a1a3c54b39429d10620d5e55cee4a5429f958286569bcbd3d6389d2574b4f56751)
(k 8 16 0x12b94c744a49359a3a8acf4a30c791a4e25229441a74d9aa8b92c6a6b66cf4b29aab9735345be9729a384ea24a1439670bb46d5cee4a54d21d0620ca525c46a858e28c9fcf517510834e89d29a90a7c4f8eea36cc9e564ac2764f334a4a79475862e54535958a49b32b998a3ac72b949e44ea664fea251c4ed5c9faaf5195cf44692b17495a95b249c85660a4d1d3ab3029699d1d579a9355264e9d598a8a4e9d45cad7f11056c54d99084462a949b32b4583c9766ccd45c94b49d1249cd24d5b249d4249c8a93a872aa570a58890a295b27f41cad3e1a56f27a509ac9494ad9d1c2452152a2a7f09bcd6524a69624e9ac5c95a9f292220d25cd366a4d6533d3c879116691ac53d27a9929a59fcb8a52a5d1d7e9d26a4d69a94894cdc3669b514d67a90a4d670f)))
(br 155
(k 8 13 0x2bc6ccf5291322467a4a44e4b549cf49493257c9916f3f4d526b18eacc4788e95a8f409654e56628f452ca15ab3a3cb6ce2bc40a3c246ca9cacc94a8e4754d998ad9fa7279ac9334a447666949e48e89595a79a6a06971707918ab1478bf23a8ba528f9088ea2e94c84bf1598b97f2b458a6ab24ca4cff1619aa624542468e8ad84ad90c5c29a9d2c6565f88f1aa93a5a424ed573fe7b2913551e765bca9953529fc244a53fd1db20d94a6960ff4ba9a42b716a9d8b14ccd5271d59c3c4a4c52534b35915296acca4f212962d2d1e091284a5629dc4767a48c575189483fa8e46c53b97e8b958a3ce494a3b3d0aacae5225729a5a7a792fd66256bb091d44ef2f4f58f09)
(br 149
(br 132
(k 7 10 0x14a51cff5550c5194aa12625994a51d571fd43aa9559ea74132ad12f88a529d3f8a355c4ed3a9eacc94a844587959d0d1b15142252a1638770d68920c4a51aa14084551a9d2e446a84a89dd3ebb22a4b9421e43cca54a4f43cc5c5653daba7655d3b3cca56656529147acc8d16c5)
(br 135
(k 8 13 0x509762149928652871498a862d5e52831429392e6ca53211351433d888a4a8b152c72907f8aa53598b911223514f64e2b49e9234462a94a850e21c972aa2aa9d21ea3275f93d4d4ff45c9ec9c242a52ba5d068b115889b21c6ae12788ad460a24ad0bb46a4ea12385aa6ad9b385cb648d2232722a4ea1c55c8e49d21a795c94a2a4f64e27488d452e7f41a7c9a84293a5f91637c44ff9389f8b8546222c53d7fc9c9a8c517d6213f4b2c65317359351b29f22e97b784554d88c9c588a8ac49d88a5c4d5b222257eb29aa8b15292a9ca562a5c5cfeb3)
(br 127
(k 7 14 0x4b53a994d52914da3a534b15f4a5164b566b104fd2eceaa85cc973b9175149cfa1514fd2c4d4b54fcf5062aa45d4527063d2ca3aa91b2944857a7c4fa8f3d4bc2650659893a0ca1409e4a34e893a6a8b12e4c94725e52b358c442ab112452e978832929492962962b39ec6c3b889518835a8409f49a8ee40a0d4a2d4a510644abe520fa8b2cd631d)
(br 147
(k 7 10 0xa11327f1062ce422964d55538acd3251899d9c40a6a5a933511673b4fb64a6a6a27cb39d8a6aaa9aacea2524a4d54a309959afe2a13f3513ea6ab2792fe669d17e5091507d43afd162446f2fc5091a8b0daa688b5cd4b8b9fd66b1)
(k 8 12 0x2e49d1294e8a34489dd5e7ad50fa94912418b159a941068ba3845ab72950929565214f5671514a31d766c8b216a52d54599169d16ad90a163aeeba224d92ec4c9771d4b5020fa7920cb31769eb546388b31d424f44bac567154694d106459f4589b294a9eb309d31e8e28e8b3e89d27d2953d6715129166d9a397131caeae28aace9f553fd442765e09d99a534b8b85aa0c52d3eb90b92fd16b1043a0d3e1b32d545169db385f91753d3a6ca2c949723b93d132d941a7cc7aa82467a5fd1c4b9225a88353d5752d327127a6094a7f2aea39479e894a7d4f13ba3cf4f256d67276266e29ed1c0f35b94d5d7e9d22e4cd170d240d1d2e29e94d1c488914bc5cfe2aea3a5d1746ac56735)))))
(k 8 14 0x13514243d7791a6b0b0b1bba6b111298581dd1b119095759c859b3559aa7cc725296897478939426ca3e1e424177295095948d5a84a3d8f4323a56891a39414a65aa492952456c761e88afc9caa25b89117eb3cd42757eb7a39472e55b2ab5128eb79f9494fe1224cc51434451d9f911476666b13a1274e98b3f22349288349274295e9d318a13165279096aad298d9354a6228eac5fe1fd671275751c51e3b1b027cfeb70b1889b347a7ca422258d3e534908aa4d3b5882c69eb788a532111d9d911524a5d7c90d36ce1cc252b7a99fca9d1ca4aae94bfcacb569e2c53ba1cd61eb3129938d91de6a6390b21f359090925aa4aba9f92384a3c22d0fa691d142568ad45c3d1f21a19352524cc551d2368ecf4a5c24a496153e6a24d3b9e91da591d90c3d66102103158ec857f31)))))))))
(br 91
(br 134
(br 136
(br 95
(br 133
(k 8 11 0x2d49524f4d13a274754aa6c6092a29e4ac9d2d4ea2c4a9274b53aab1222e2959ca961524a9d45a94f4d9f89edc54d1713a881a6c9e9e53d3f091939394767e954d945245391ba1833993d3c908952765a48a3a9ccfd171314526c5492aabb38ae93255d9e7e364b509b4ec9d3f4895330489ad43ba95279c896aa27b1ac3f8d7670a0a5b8b55d4c2aecf3fa3ccc48a724b4b3ae33528b1d2442d69f399393d484a9cb493d3e8ea3)
(k 8 11 0x514aaa5a2747b2b94f3f1325ace414bafa7f1d4e81b3779f895afc754f3d07b3b826f469d318d9598d94e69e5744ed349935e7e2d4a70c159a7e9d27e9135ebf33053cfebe2bf1d246962653913a7f1229ca9ea62d4cddccc59b34f2e74ba382a56b51139a8860c753953ea61823dd4ceea70c19a4a5599532d4b9489254d457cb4d4eceb9b044aad63a9d99c9c8993f4e4915984edcd6723a91167399989925a9d07739ad44e84ace54e2ad7ba7cf4256ce35c4d9b339a7ccea61679f8b3cfcd73309d13b6d6cace8f1b))
(br 89
(k 6 10 0x153296c146c44d726389f13ead97f51d1d93d2c4e62e5157f112d7476bf1360ccc23aa9d2c27e668ed7d821539f8a72ae8ec18dcf419532264a3ae50a26a9f14d9394b24ea39aa453ad9)
(br 92
(k 7 11 0x1129f14721646a31239ea3412b3927cd62733f4581ee9739608774e8971229d11648a728d6cc4ca587535891448890994a913396093a4cc93a668d26a9113f4d44d6169d3ad5446ce5b29b24628d12225139992304590b2d4cebf139e923246794f457e664ec4d822467921451c89a44a29d2665164689a35b2a7)
(br 107
(k 8 14 0x8ba46a326c4f49ca05464da24329275a8a291635c4d1a378aba9f451273f919532a7274d84e6266f242ab0b0c4e8a2bca2a167f2344a644d53d518871279fa7b1346849a4e9ea3512a92a68da2628b4f9193f4d55209fa2c8c2068a9cc4d6a54d1b06ba79120bad47176116a6ea92899f853eb38ba9c8e8e0a9ad6bf131530f657d0a10a8954ec33f5a89560c8e7aa724a96896dce7e56c4a9362949596d4e2e16b3f2c2cb8b9d052dab84a8955494a774642a56a3754a585494a8b52960a899f8accfe9f511534fc4fd825a9ad134718251cb0cfd6b3d91aec2d5b22ae3649c5aaac93d7d2a12a2a44aa4e2f731264fca504f994d6b55392b5f8985da24d99088989fc8c89d7c8d4ab045595f8994929c9591ad67b33)
(k 7 12 0xa08a1296aa8a543932899f93f0959f971a7aeea2176a50fe5aa545da72a199b1c25a9ca557657c9ca4aa125666c10894e44e5131d998b8a7d414fc52d26a7ccd8e2664e6961bc43a9b4b9f8b8d2e9f132b7175da6c1394c8aa8ea5426d4f9995b4982ae3aa3cce4e91d2d82a7)))))
(br 139
(br 89
(k 8 15 0x8d4b450c4c2368241557506962834b4de26c10f24a9725852d2e6264749f11daba5452d3e8ec4d829d4548989f4d43c8464e244a06da173389128ca625d125a5a266932c753a1955a1473527298ae71d26a52e8a415354e95343ca9d2d0a7720a42a249ba8aad4c972d90898795a1dc52e92aca4d220ef4956535408519dd4a244879355352548a94d227228d22564a33bd252da9848a8d131224e6962b6b28121e9689149852cb6721dd1305a08a094134d95571199b92c9b852cb60a2827f2169642484a1626ad04b9b8e2a593982a264294b28d13aba451ac5)
(br 155
(br 77
(k 7 12 0x1ae9c9052561e4e4ad03cc151b0f3b941a9a4c4695a2352713046d2cd643eb6a3062d9493898a512d46a83512b35ba9aec51c548e93959d5f18a60dae262731d11db9ada5cea34da5844a82bb4e462ab60b33)
(k 8 13 0x105282794e452ca362935294a77313224e3a5051d16b7551836546132d949939b6c76962d41ec8d49b148e91ad982a2449893564f2234bb11ac551c64458e64fc46c149549ab45694b21f355c8a9a46bb2b53912624cf34b15a244ad9194d149a6a45392b66705123828939aa548783a8a2918290f2453952a8d8a24d39095a9a46bb126a4a3a5dccd82770dd8e8515af1d5651a13a469ba8928452e3aad2e4b9976244bb448a5504aca355ac5b287f1129314144ce450526ad11a2b6b2d9141448b694aa0a258a14b530ca8d5055abba884cabedd2e4b8ad6afe5cb29ae4e452a258a5ce145c92e526d63d939314b491ad749dcc5289fb663a46949a0ab66713))
(br 137
(k 8 12 0x25b5547435ab43586b22536b923a5cb04a4a7e4b696ad96a4b49fa8a96a635b6e95abb14a96a7e568448d6a592e9b5c92d5245a9cc96aec2553a936b86ba4ca087b24d3e8ea74aba9aa08a0a4dae5cd2c6b91d4ed7d8333042cfd3a13342a763a474ac9338e934289c5321ec4ca722668a8d0b59c899276671d4489992544aa4a2a7252e3a2973944a65ba5094525a9cd2c4cc544ca93a59255dc755a5cb649f95714bb9d667212ca3a49492923f29244d749fa930bb287f272651424a9168906f28e729b3d8d9565332b33f2ce48ce51a5cca5a4caf293650ca4d9ec48972ac9339ca369a08957d4b25946932bc4892d9c88524d8e4e46526c48ab5168d15a224972b6fe4e496d6cac89bc4d46a62446b95a8925b5915e5665b3946a068224a9cabc1ecd25787f1127b5094c2ed0b0b950cce7256a6d4ac5)
(br 77
(k 7 12 0x1252049526a77095b9c9c4b525a5a8c52d4c1de964b549a981decaa0d2ca0d4d2629296d4d7751454a489157cab4a85058a608dd256ca932c32d28252d26973304b5ae87a342360aacd04aa98a56c2c456be4d49ab1ac5a5e0d26282c512552a56a612e55cd42254962c144ea5a126bb6086e933792e69a50499156a5b0d2e6620ab5cd454e5abb2630f0ee5ab5d475b)
(br 153
(k 6 9 0x135283490e35f16a56aac195265952daf9569503caa2d9a6a7228349141b0cb5760d9b9a1d564741956d8edac6ca933918a1e4c56e955add35274b)
(br 138
(k 5 6 0x5849512b5f1233b90e4aa4c938a52c35f919612c255d1eb6a3)
(k 8 13 0x17354c28b5124e7e4b48793293ad93924ca4c8d130513f56c9183aa4ea68713f429e4ee48c5aa3a715247956d6425a8d544496c2a4d972e5868e1eea61254ecd48e91d549333f25a4c9e44ca244963aad49d2ca29224c5398e97252cada97351e4a9ab6b5296853ba8c2b3414e844a6b652352a0ee4147940a74224ee5966a952b21fea22e68ea53d81e6835928248c3bac359529eea615e4a9e48913a7b2728d2923d8b6c8d394951b4d11a20a8d4ecd44fcf224679469160ee794095e20b3f56d05262b67719443ad4244f24487124465224f6a0c1442a5a0a6329c52545857a252a8d2721e6925949cd1c3bd6e5aa551b144959314ca0a5a1de6b5ba5896d6c1e5b2504d996d2d460d7650a4b66ca526a33f28235d1e464e52d25a9cd9c52d8aa312657e8c4b6ca47565524ac92b2da3e2c2a3599895996d6ea6bb)))))))
(br 133
(br 95
(br 81
(k 6 10 0x1354049aa429129339202489ba628992d4314ee7926240a75b20f299509392969254c9a94b554e65b2725a24e50480a965a8ee2c4e65a55ae343a9832b652d1ac485396c96d96d0d1747)
(br 137
(k 7 12 0x75a99533ba944c6b2a694d5292da095d26705aa9595054d9ca3b3f0911d69aa0973594d94ce0b4f2aa9c8d95954d4c84c89ca9a9993d4e9e5349114b391396cc74a490596a543663a9ca067e9b25a49e9e554ad4748288726482d0e3ad91034920a2c353a0cb67e8b)
(k 8 14 0x4b4a4a2a28f7396cd49c93f90855a9b27a48872ae5aa516a5353a56c742aab0c7429935b0aac304d98ea6ece1526b0f60ff2d559519cdcc1727f35d9c5952dbf88ea82abc5d4e8e28e75244ad15aaaa8f051323d99f48499a9d34a9a2a8ccd69e15d8ed94a4d045b6434d11da6e5d4712a548a9d185aaa4a73594d0a554a1c8ea0a951b291299ec244950f643eaca6ab0a6a6ad924365aa8ab56d3ca0a3aa393551e36b0860a1d565845a5b31d4dd9e7f332369084a9bb214d45326691aa88b5685cb6672293214b413a5adb4549314cb75b31d2b24b66a5b549828d5b64b0d9452d269b552922db3596ce67e1ba7f0374a53690cfe1d55337aac555b24d5059694903acd57256cb4225322e50a4e95ad921a2e8f43)))
(br 77
(br 167
(k 7 11 0x2732111b35121a6a6abb04f2025d9dc819a857c851b2724fd764e64f35142a53a97324e99a8224e792ee6b710a590c0411713b9890a048b4bce69a0d928c9d211614a94316c473b93149d17010b6a58469e4a53b94b9f840d24d945ce49f931295434ccee44d5ead82b1416c9522e0220aa12be7246576c1)
(k 8 15 0x2992d08d808da5cb64969bf0e2b482b1456955a694e96272c131d574303657687a98acac32d484a6a5b554e46ec769629a5d8a6d4d779cb14df13089c1482e070ecd9561b296d643165b414d67225ab2a829ab1eab5b1338e8536334b628a9aeca0dcc629bc2b539a094a3649cb05334b2826ca5d1d0aad051db38c52b45d8852e48f412722eea34d638a6ae53e2649d0b95dd8f2d23a5d85c9ed3ec1a59514b4569228ed9d2f33898aaa725c4dd5da2b351824b9778ca2b3320a414a3555391322654a264d9a2aee6a3049ca9456a72b9a0cb4a59822b58f1da18a2939556969fa2b3526aa09392b449a7e9644e7f2dadd5c416965698231c4c97cacce49114a18e60d3499b8aab4b05f629be264d49a90517e02093acc14a527e49d2d5a1bc82dce72c511a4c8ee55a2631526c72025ccab9cb06b727))
(br 83
(k 8 11 0x3c9cca30b242c4c25a93a2eb69996c568912b482a84a694a2b60b492b2828ad9fd5e9e28aa9a9e9faec14b499f905abab44b54945d1e87230f6234a64e4792a69d5192d26a82cfd261e4a1aec388f2ad25b393b89c9d43c93f4b673050f6a54a88ca42772726b29e7b0f22b65a4154d9fa4d034b1135288e93f3328ea1c8c4fa03575250a2644aa95424e444a32810e644a329910132a965a13e8ed2d1313e9cd6d26c1)
(k 8 14 0xa10a5d5e3aad2e48e9120e6459dd4a21c990b0cfd513bd354214144d5c2b2a6c9ea24f5235367ea1123246733b94b25d1d234d6ad5a87709796a7e10aada69ac4694a48ca0cb5499fa2d72c727213a4a9365a68c3692b89508ab95ab2d2c9748d2625c5193f499b41ec27a7e932984892e93ada045095e4f48949a54be53c9ea9f3918324757acab4d655cad27493cfc48c9cd2eae9fa4caf101b4856c9c5095f21ac9729ca369a31ca2a0456c8c4bccc448a6a734b56cfc22d5e14545ab6474fa0810287398794b4f6a11a54ac523a24d0e4a94d05f49aec5054da5ce58a2153948c98939a5a474d5089cd3572c1))))
(br 90
(k 8 14 0x10b412722fd4921683331739994b4f8a5a9d0a26ca588d9ba9db31d1b249849cde622748eb04126c760cde676b1b29e8bf132c13144fa82b9cf662112c118a932849e9458eb66675f282af85fd1e4a13d89947a1b64938ec3c629335f8894291350c3188db3967549893b93f510ee8e93ea5959474f69d2bea1cfdb2089b6ab248844ad7373db1526274771269ca8f3f1368995a9f50c9c9993e2824fe2626c9fdae6ec54993d4d42349fa69719adb41399fd7d475fc744e48ecf626a1927596c91324d5e1335fcfc776246b97f4127e931b0a79b82668a8927ca4a8a5844fc95499f9dc9f89ad5c44cfceebba89491b37327c525133fa388510a892bc216c214e914fd267a26e7729c1dea29e89fb5e8e26e772da98a257644d227b226206b248a358a525471133d07746b149bb1d5b23)
(br 96
(br 145
(k 5 7 0xbdd5d3714544cfc1269f4fd4f4714e44cf44094a46896db44ddae0eebb3dcc512c5)
(br 141
(k 6 12 0x80a676d16614eb39ba865868e9e8b4a9e671d202bc84fa9c9918a53ce54b2d08db694a87a7211b6d294a74fa8450d8aaf202878b2cdca78e853a24274c59389f46a6ebe12a9ea5aa74de8e93)
(k 8 13 0x9ea152d044a163a9cccd7ea5d5c545529ca4aa102cd1a93286665067aa789e9271dabdac2367a5455b4f66229446aa2bca2446a665a1ec4a9668d0bf9f9271d1662cd262a49950a7e675f0475674723b3d4295f27d255093726f4749c3c0f7335f8a2ab6b30fe1fed64dd4f4316d29ea75985fa9e87470f33d09f59859c749f53ccc4c89944899a8f1d35d3a50c4fccd4f574294f4c4a53128915f9894aa3a64314a752ce65a2246b8a7ada6e5709b29cf27b13d102953cc749ca7a0f3394d90f4051d44a344f889594c48552889b409329509980a66853c8a6a7a47672792a459a6662a251b5f2ca968ab2f8c527d4e56c1e48daddcc4cd2daf474984693f5f4cc4f95146aa49892a468a74fa645152a1e54a2cc8928a9946880a34a54fce54327)))
(br 98
(br 160
(k 6 8 0x714e49b89b0ad98d2ebe93262af1135453751d270f0ad2b7392b21ed4b4f167479693757c9ba267f11257ca3d252243d4712289b2d6d2635d5f1b)
(br 61
(k 8 12 0x15e6329e77121488914e94b3f11a49850d2489292913bcdc4f67ea79499ba9c5095e142499e4af2782d281abb64af318acb64468da4aa843c912236a29e8894f577232a29e89580d7e7e4dc4e5b257d3c80a733f45c4c9fa9aa5a6626e9b29d33b595124646116d72fe8e273510a7b5c053308b6bd1c6ceb51a099ce5433713f6c94313bb84ecfc31d264fdb21af61ac9e4458ee89b2c9c3f859136794a91314ea495e9b857cfc77a7c8dae62489a67772675f9c8bf35c9f9ae8f1b)
(br 70
(k 8 13 0x1230919ba8eaba4c91a36a128e5694240cb427a7e29a4f4fd0244d1650d333b8770ee7126aa3a0248d7681ac92346c7106d2376fb092338cd48da474d48b644995e535572beda48c59a36918ef2d226af52880d3471247616c8969b236493b5a8e28f2d366ee25ad740547b2c9c568ad898a54d54d538499024acfc4a9ddaf2307348dae1cc932ce8f1bac9e46c94ea38a7b58b3bb9772bb2d898a1226af2d689b6489966aecb63646c8b284af27f5f2376f11b5095f2148826c92a12bc8d850c6f132d52ce49f93f51cbb9692351e4a24689aec82204a11dd4a89)
(k 8 14 0x1cc8b25c890e64fd164b923167274e92525d139952c116a793a7b2d2724492724e6663673b992d29b27a18a7919dc1de46af0933f8ee1555940850d23b4ac32511b80ac34d48899a4637933b89331bd4b40a4491850d86375914d408bf1dd615752249a4889954a6ae2496c29110f404ee4a93f4cd215844a9233b9bc5d64690a4b4b488d71be634929e48ceec48d728f1b1af27b0d64f225a92961a4db491ade909491c87728a44ab9ae878932bed2a4cc5121448d83fc6ede3a8a4c954d28b64a3a1e5a480d35225a4919de928114d488555b49094724e4e256af31bc87714bb890214f919dca29118f31a48518ad35cef2327a48d43b090121c6c35d01b095b27ac9e41aa8e51c4bc3eda1dc3995187a4e62495211d43924a498ee5148a24af65))))
(k 8 15 0x91122890779195ea58b0a442e92289b295c08993cfd022466f3b913459ec488e61e46f0e34b11347938a70ee711228991a7c59912b9857d67272a292c8e7e224499469b9b82e9e67b1d21e1d6b244961209134cd27584999bd224b55943c24513652b8266ae495575364f3309bab8a793d0c19489c495724f434fd334c853c9d0fa6dac4ce3627e995353393d7ca18b38daab478eafc59a26137a6d7e4e1e64626c771e471ac84dcdc2aed2accfc44cf63a27c3b9374d890cdc91d15131d2453228a5169a244daa12249f9324e95c1fc6b2ae362ccab9f887459571663b9475928f2715555a8b331476b913a2994aba8a894c93d2be99a7f1327b0f14e29d472fc9d3b1d2664f53323aafcfe264f4770a7516273f509ed7e8503b9c42e954564e29127a4fc8b9bc741e64e1e636518778987791a65ae8d)))))))
(br 137
(br 139
(br 132
(k 8 15 0x14d29b532aa14a50aecdf3f13a5292a2549f60d2cb3aaf2f29a2b6833108d24411246cb6a7734d835a852e4984b96d9fa969b176892932f176a999d25d46b68a3ae8b8c656d46ce5314a855706a4d4c6e9494e53632663732ea44a6297a5d16c52aa63860d35ba2e2a0ce45c65b551934562ae46aa624f898d4c98cfd4b5d9722ec3f93f338936b8a15d9235d2725ce5a5143fcb6da4e6328d2321e5362e69b524d21ac9794a9b50926c71723495e499534fcce4feaa225ae48a2c49922b362d94515394dcae92e13ad52977a5955f57497c2d551212739093afa969f0772bea5a7eba40aed364c4a11876ed4d4b09bd54ea2a5316aa25ae26cd5598a124c25d2657a2cb3046cb66e2852e26f2d32e97a6eaf4589159a6d8b290a4ab5625988d0d68b284569465051a932ae2cd4956d158b51)
(br 133
(br 92
(k 6 9 0xc94c55515535d2c366ce970a11dd3e0a596a5c4dd2d5add13632464ce425d1b454a84bce41d592529bb5512f4d192378c94bd1516c5)
(br 98
(k 8 15 0x428a599d426b0c246a5c3093f5d92212d46ce49112d4695a488cee62daab9828d20a468a665a592d4ba6c4882fa592e9315349c56a4e468a12b527234cb4b2ce46a5c9c8c918885244ca28aad464a291a4292265a58891948d4b97d260b24894cf60ca9132446a4ea9ce443919569922a6c9236724e4c958c13d2643d9ccb4b145275924891c4b54564a5cad89d0d26149c761446928409abea66f4d86f1843c8ce8d0c24b51ac9042a3465a5ab4d68112e3d8c92734b498b2852de4529d6732d15e3247b49c8464cc53637482d5c5da736d0af1a4d783449394c555272b2d145167248ac632950916c90a139324334dcb42b4caa0993312cf27b98c92723495e9b379451755365a98d9cb3cbd2e8b)
(k 7 11 0x27f1d5544acc42b4d7570894b9322050a52cb42b452d54e612e754da844b8a64da4c2545292a16a6b0de754dd5e3a089969374b56b5409596d5e8a21c43a55319f83bd549b0ee4da84de26696d9c2749531e5a4a6af550a596a52a1a5aec96942b982a69b96d9c96a8696c1)))
(br 130
(br 89
(k 6 10 0xad0ad96a72a15244b55ac73044b49bd255a4e5552b42b6829d6a93160ccc2453950837cfc246b649d2e4ad91659c8a5245b22244e489489392255b410be93ac448a3526c5)
(k 8 14 0x4e9ed652972508d4bca2a4aa4d94eea112da494b2864a4fcb692a24e4b4b5dd6c4e89d2964a5088d4c46f0b5b291a5867f2316a56d2c4495a812221ee5a444a15aa557652456a7caaa925252d56a5563510913d848d04b11228d4989125c8d0f649c8d49dccca13a4690e3faec1944e9fd427b12d5892d938d746a4d1206b509fc4bd412c64e5651a93569391379785d996a2af176a113a4889127232d2d3746a4d3625c4e51a9b046a9667137569fc97359274bc9ca3536a11422c4973286535819e6e8d4da4d8e2739d1227f1464b48d49a24b2a725748d5455e2728d49a6d2a2b4184a30cb5135abc5466e2c89522446aab5112f5b298a3234d693048ce4ca6246b44b6516c5))
(k 8 17 0x9525a89163449429c8aea26932915fa2ccc9986f584d992a944685092abb92ad41fd394fd4a16db2cb5321393fa9496a6452aed12176ab92f55534aad2e524fca5ca4968deaf84f8a527481234ee4d9bd5fa0a9a0a13b92c50a4e96bbad8a53649b0d752db4b98d7afcfc26c95285774b052db68213f730d7b9d7e7e165bc942bba5d742db7318f6150d3666dd2ba15f9fa2c4592f3909f5346bd754a4e4d7b2ccdbab90999f89599885255294f8b9256724a49fa72d9253255295f054d251329282af9453193a2935f0caabd2e529f133a5ce5aab3))))
(br 144
(br 136
(k 7 12 0x5ed1b0d6aed7e7a9504f9535f9ea84a5929a993d27aa1afacc9e899d9cb34d8552245f93e75aa90b0eb334f4474693a90eb14a8afa2c3aac40c74d9d6ab0b5c894a7d391534fe7a12b5f99b5c9e94d99a52c750b74968aacb5422529f099dcc8150aec9c85da3733afd746ba165dd3459ab61b33f8593994d55ba4fcaac2c35d3e59a7f33266958e85db664aa5)
(br 133
(k 8 14 0x2b6b3d143544ca168a9ea5456ab64a8952b62a255aa27aa6a85ba5046acf70e790ad2049562891b1526536937517e6a93d18e56d154d6294d56d67a482b646c549a2ca18a14a862d34ad4f44ab544f52953542dd2aaa0929595439ee1cf212ac51ba54b6549ba864975a2b14d55242934156856a5345629296a81d55b416eb651629a07ba9a6d1a1d52a26c8d45b146a88b62ab55f4f172282504875354a163596acb45088754837d5572d96e94515e49a5449b1c56a8a1bd231235d6b22ab53a29737196971057a6c9564d967a75050a6cdea592d29257d0d3958845b64af528dd51682870912b4c729281918af0d6c7a5d358a14a6e92a9b152968b2c74365332d56887534d962a2d7f3f)
(k 7 10 0x31457ea60f2c5b2a4c24d02339151533d3ca84d90d7a9abe6cc742c43ca14d908d4f526b3628a2aaa62d3c429539b9524fcf5432912a4f454b64a9a4c9994d127539895fa1c055a1454286b49826d0b2d23602514a4d352d40b16522544a94f524d929aaf94d524d69345b1418b4d9eae646c9)))
(br 99
(br 136
(k 7 13 0x264399164f92e471ac2bab535852933711335daaa6c0df57aa81d53649cb6964fc5ad4576554609d67a176499d49999a544247326eae4f49b4f9274bc9f13e97a9ea9ca51229b2d2474f4bca694d24729a7a5f532b2254a54ceae2e6a7a069b3f5d8a9ac2b49334b25d234bc5da673f49a848e89fcb51d9e849d2c9799957246524a6a6b307526c2e35749d2f3ad55bab9)
(br 130
(k 8 12 0x1e54942a5ca4cdc4296b96a7e4bd6ba4cc4989029f881a4aba27d2f2535d2b297cfe7a49d3f11d376084fe4f2d25b4f2529ccf451692ad58a84235362b4bb1094c53f524f29b2889524e46a6c974bcd611a919fc42d2e48cfe532ec9392e4dd4f26f3d979ac4e50252ca5cfd27858998d6974de5e24b394244967284cfc849379c9235d46a6d4224e3293f9ed2c974bc48c8c4bcca4fd2f9e9ac245691956ba59412345067b2f9ba6d26c525a46a7a16285162a19994926d61101a4cf5262c24da4d4b93894d269e12958a8462a024053353eba9fcb42852927b2d58d26eeb3)
(br 100
(k 4 5 0xd697a5c9bc743aa2a45646b9)
(br 133
(br 159
(k 7 11 0x12d052c750a295012e2c52e65a2825c94a854585092d52b74b93b9d442a5a22d2a0d6dd5085f1ac8b6289f315726f12aa185d9272d5085252d45d8c5f6288b5cc8c22493b28ad2949929a6523a529336d15a52d065a5c43a962a0a9a19d3635a4d8a1ad734b)
(k 8 14 0x55536a10a15565aad9dc26c773a8569164dcb4934bd9c11d6762862d3573490bbc18b94b88727c5c98a9b0ee62a4ca698abba591522b2d14196dcc8e8629738596d2e661367512d234d65353697978529432d14b5c65aad2524da7c94d54595298486b2e6a5a6c979683065296d2d2349b143152e6092d25e8701ae89714d2c65a94a845f123449dc4a4512e7013baec4b529628dd288ee932021bb4d2c36729ac5b98b9272c5a5852c052e2b63a3753d52c62a5e529ba985692d25b4b0d65d97d0e25d4b54d3d9492d25b7312723a6b1408535ac69ab9a4d5ca09419692215a4fcb6961dc62a4cb39233ba2c8092209f96d56969ba98948a5a6cbe25b4bb3b14a6ae69327))
(k 5 6 0x18a568ad91c544dd3662966294893149bacebb29)))))
(br 89
(br 136
(k 8 12 0x4f4d909d215b225b059e84a94d92a7b1d24666bf125476caa889329e7b4b165968dda8896b541aa6ec7747671226bd6d6199858d6d632ba82a7c48895355af33182274d56cc767b5f20a4fc276529ea734b6a8ae93a9eb56bf4909911649cfc5465ab14f49eca4254a5588a56cce44da4e9e95f306529f6e827d5737a96afcf427b5dab95daf8a4a7b5f15faed2d3e52e73296a9251b292d44a686eb6497afcf63b53)
(k 8 14 0x852bad90a9498d9929dcab91a8d893616ba890b6a74a12a5b22363f93a55516931b2abdb4baaaf5faecf4ae8c546c9b9524debaa1b28a1275b34f25a24d312628913e9babc25490a76b8a7c38a28d794ac494a7256b572a3642fdae7f29d463152d18a93165505ae6aa167a4a496ab539a782b2b59fcb5a9e524e45b6d73d314d599cdc99a1e9cd3eee1ae276869eca41aed5b5894a8a2c54a8927d463554f52d619ecb49498b31af933365015245f9aa6098b4d14e2fca5a9e4e0de5fd0666412023066653916a9029ec33d968a7988a14b4d99999729c988c53665b6556c5397f33c792d266631189ea36b112733a6c6ca623173d3665b6115bb09369ea625965a3327a4f65a98d2c5464e4b51a9ecdd275f9fc145489d112a99e95a0ca3ca4eae044dc453b5db29689eb652d133544ca46a7a93afc167f1d))
(br 159
(br 84
(k 7 11 0x232266622b5ab0b2664cc1dd77239e8a68a6ad67b232e4bf92c44264b53b97e50d5a0898c95f296ab5116a92cccaf8952256b3d2fe22116988d64ca9add0376cb3145afe171d26e15742b054e15f4de7a98b054226e4f63a42c9e851123a8daa121653cc4929492b54e24f2fada16524d9a188598a2d7f05)
(k 8 15 0x12d136235129ea86bf052e2132854b52a529195ac74c92be49555136b1a884aa744aac67a11db3d7e6627aa11274b858508ef3d143336ab743595f999458592364ae45688924caa9e4736e86ec463a0c93295d4b5135f2ee46464a26bf1d808a9c4429cada6905bbc744b509212af2aea4d441cd42b58295b0dd58cb6222f2446a6c5e5c5360a2d622a78ed7ca68b55383d8c132526950caad2244295a4494da4a72224a1d8889286bab110a508f21627b44a9e0b2304896293126a75dd5f829655dd5f8ed2e7a3749347429c6b11d516329e9ba9388d7e66d7))
(k 6 11 0x2ba48c4492b5f267579ec442b5924a54d4f4b92fe2325042cc5920ee6d5341125d50cf4a8a12a30ee4a90a57c4ea9a56cbc53cdeaa2168698a2d7f05))))))
(br 140
(br 136
(k 8 15 0x13545c093afccd3f671339cd3c8e8734cece27e99c7485a669f9aa9c1622c6534f9a935525824cc7fcf49fd644f56db1963acb053e162951a6724d53f8eacc28cb1a2848e3b5125b334f67e0a742cf429e7aa92c66a4a491cf69208d9eacc9788929e7a9f05266b334d93507932a6b3324c8d5993526a6d26a754fac442a2e9aa65ba4bca6a8c46a04508716c9330911ec6b9ec8d4e9f29a9e949a89358d8476a21577f9ec8c8e855c6e7b339faa56ad722e1d442e669fb394e1259fa6a9f6b93926629ea5a770f9ecd45390f4e91b2521e8559ae48ea7251aaa16b335489d21e4ea5566bf)
(br 139
(k 8 13 0x2db6518b4918b73a58316e7519da8c62a5e3142c6a262dce761ac6c94962dce96930a4ca435916c55193525f291b24d6ca97c9492b15276326a458d5316a309296354c5a897358e1e0ad1dd8a93122a308d2c4dd49bfc494b19293ba4d8b0fada6c24cad62862a4ca34d96b4eca5ad69312626a9362aa3730f6315462b4c549d8c49897a522629d9aa4c594ff94922a362972772d60b14d526c5b99292529ab16c69b87a133725228b372b35b051a364a916280f31d3569614d5766f1d0919bcd562d903049d354ca48cde961aab1adca459539a59491734d55676297294c53b65c949deb64d43166524696297352c6c66304ed266a2c54ba69e4b18a699491a5ca66ec5878a5acea8b1612b3)
(br 133
(br 95
(k 6 9 0x274b929296a6cab1494b4abb393ba7ccc6296aa4a5a22d679da8c94848c744ee3b339f824565a1c748da7eb59aaa44a98a4ec894e5624c8dd3141d53ba78ad9fac499998dd4b4812654721)
(k 8 13 0x5d9dc4e65a75091b285da050e4b4bbdd4bad95393adc496b744b5393a982b929a948874a8ad4d448d3529a484a9132d27a42ab44f65abb6e91d12962a041dd6a99808995cb1c5c54d629ba244ad5c85ccb4b153452d769cb54629aaad15a5db767e262d987c84488933a9aa608934f93513eb10a39a92d2b224d2335b896722e9ac52e2a69bad5909870919494c4bae673040a458a80a4d8f5b2ae578ea15e75305726e87535546526660dd9accd3e04fae66a50d31a6b74578ae9ba8115e759a8b127e8d28681a6b143a949a69bad590d3c50d7650d319f88eaa66a4b5499084b4934fcfc266a5c753149cd44d666266a1cd52a54c04b960881244969267514b9987fdc686872b61e549a7a7e1267514248a1d2a1267527e45a1c159469e4ee45a7f4d40c858aa7))
(br 106
(k 8 14 0x166a2cfc1639bdc454d66924d5274fc714f935276b35892d4d451937499674953cf40b19dd249dac7354fc541494fe86c70be9b89749acd5a29f3f4dca75db142ee6a1669da49358a891d2462cfea30918a275296b8dd08762a549f5389d27a9491526f294ecec4a49d95952e53659ba4c29e9e297772de49cee6e08e79165bb8a3254939dcdcaf92957e969dd3cab8d9af93725677433493b494a739b14519628a89d14e49aa449ac67ad7598b327a1e4814c458d158a2c4a96bcd429aacced656bcbe430f)
(k 8 13 0x3192656c9312687a367628ceac5182a9484173438090f25f011d49f922aae0c1dd253aa8c9f9763aa6e9362849c6ecbd275b23a474d612297a049fa358a4751343638934f849ab45d94624eb612f49d6e6a27e9325562c590a6c5c849a46475533f13750e025ccd582091438ea7714396cfc4689fa4d2340c858aa71ba454b116349a184752b01162ad9fa7625427e764d49fd1526b10999a896ac67e4ec75824b49f9459394524449ab66e2b65b5f13d5ad55a492d159969e6425152d9fcec4ed2d9092158e7f4d08157ec655d4358e7e304794fc51aaa9bac49fa067657caacecab926a6824e6e799da3458a061e4f4810933c9639fa35233527658e6e28ca2ac6925642c66ea38087927453ec6aea7e8d48ca58ab3)))))
(br 128
(br 133
(br 83
(k 7 10 0x28440a7e2c52b2d04dac5354a8a49ed5333093d9e6a90a8c4984289949d27354a858ca4994149ac7552c108d27443d25399394927f2d127b9a4c10aad399262852d2982b69e7350c93a2a04a491a96a5642c5)
(br 77
(k 8 14 0x52499855d269e28c93adc9d1d21e2d32f628ad6484bc3bc3e86515354b6a654d3f1227749b16b62ba1b34d4694556b1413fa6b654962b769e294a7ccca35f856b24b99395261ec512f9697f1928d2e5b23751d5249fcb6a653082a62ad6494f11a7715387a158a731053769e4b65ea31452b58a3769327458ad0f246893ae897d6e5ac529296afd2b2113f12f576ea5e9e85295b2d1baab29296cbe422432d55e3a15649cbc414abc3cfc50c6eaae7e4b49797ca44b50a4b502a992d4989317d5727adb1c9ea923ba36376a60bd0f49898cd4485316ed4c908dd4d6e623cce9e9f)
(k 7 12 0x21c2b4a590a0495097262875a8c5294a9408dd49d1d4b52a7b23a27f1d5482c52add0c53ca7ead90a2c558d62b52d4fca631429877b993da7c8459e6aab4a93f282199fc44a1c1554c5bb4fa986ed3cee254a523a9ead67e7b16a374b5279212cf353b89ad3c8dd9c5a9ec2b53d5aa1e7e6b54ccc4a60a49d3124f5b23b671494ee4e8ea5a959a83bb751d1ba8b17234aa62775b97cb642a3)))
(br 100
(k 8 12 0x51926a1cf49e9472712b2112644a7c9092127a2e7574f66a4f643274ac752913a90a524ed214fca9c7490ca64e48493a92639332670547642ad13b4b52ab99b9dc4ce3a8291b4c55a1574ea5b274744764e9f9a95b097c9435c755b4315b276388912d82a54a494f12945c6e5a15ba6a049692d40ca51ac528a579534ce6250e0a54d438eab6429b146939658e89fa9305292ad548a34b4c51278ea548eab642bf)
(br 142
(k 8 13 0x147a1a94a1ac4998b49234759afc294a0a74b1598b3a1849a9c539654983bdce76b36081dd3d54ccca39622649d6ca76b35fcfc294f2214d75886ba4c548ab2fd3a528a3afd6228e930b2cdd2696dac2a64b3b60acc4b4969b36b53d0e7e25a99acd8f270a99b9534fc4f50a4b5622d5374363826e6b3709ba4d521533750e6aa7162054d952d9fc150a25b05468b14e85b0794dd7c4ccdc4ca14425372d4aacd82ff)
(br 130
(br 141
(k 8 12 0x96a94b10b34cd5abf15b1fd4a09bb5d6e660d656d368da18a71229ba6d261634324d161268d4b52a2c43ba5a2529149a3566c509b628b6b1499a86a596881266bf568a52829d09bd1c4ecee7a26e9dcf57eb1165506d25953b3bb15664f4504b19eccd534911a22c2c666bf5689c92629e66c14f8a713d3d956bf5489ea14a0a744f50ab12825353a2de99a8f3d13aa14ed62bf0a99e844a354257ca10794a90b65499679db044ccb7a8e99d9e762724ecee56d84ada6e5889d1e51a9b49b15673f)
(k 8 12 0x1613cb142c692b3266c7152538950aa8d59a6a6282869f332b699acd8f250ad9f827d368d6c89328d3308d4aa9c256664ce9e4fc9fccc97a4eb69b0a6cb6662467e25a9fa34b095ab19dacd8b210774295d628126b3276a19dcf216677364b6894acd229345b151a2cc1dca13cb155a14759d8c549674316b9ba4c9cab24f851afd535712a11a77628a35f89eac49f59cee6a04eacc9558b5c2a6c61299dac566bf15d116ad9081269d94d0566c5a4c3c126b32ca771619da876d3c8599dc3cab2b6a4d1622c2b29b9dca13cb155a26ca0a42b3638a8ce4d935c6b9836d0a9ab9619d89f1edb29d15227c4eaa5b33d14a4ccb66a136930d9a3acc0772fd8a5696ca959cec364a9b2d0c166bf0f2c556c867f27))
(k 8 15 0x15d234b8c54519270f13a84b0460aa415a4ee5aa54a58b2115f14a6321e2a293438794324b0960892d0c9992fad9334be8715638179775322b3324e99a7e9ad6d3e2b4adb1c2b44bcb65e5151b12fc18a2cfd2f5dd4d334092d4a896927534cc4d65a46a566e0f22c4ba4a457d351a812ba95adb16429b21225b0925a43d24c127e6a252c154899a5aa50853c84ce9f4d4a51a2352ac590a9c2ad338a93315b3f9091b4a443d1bafa52127a2a5aad58676b121e236c211a8114a634da544a64e5867649c9b1634ee52779ba8cae87956885204a59692946c5150b3f2532d46c858a26a94c3d1b0792156225a9aac49546b1582b3)))))
(br 146
(br 98
(br 132
(k 7 12 0x12f52493126d51431369382c6c13b51a7c8c58e7a0f3654f54e2ed0f5453d4dbfc9aa0a028f3fb291a919d89151d27058d84f687350aba6b6551a7b530a189e96e7f658283ca754a4151a912b5feb304995b3f59a8641646c7)
(br 135
(br 89
(k 7 10 0x13d094cf6ae27b3749cd44d52a90a7a524b1cdc9e9574d707433194f149a7ab72107946cf69a2933d94bfc52a6a282b1cdcada6f47498a5a45312f2a1d0693052a659539a5983a38ad11a6aaf252d49a2a2494877b6a4f65ad95b54c52912d914a52ecaad1536c8a5d353549dce6f17)
(k 8 14 0x2a2a4a8b6356c5d949519655b49149d2c91aa611b65524a14989d5196354d16273655252b612964e6ca58d53a4ab4a5849d26a628a97d4c27495ce9058da4eb69b2526caa615b6554cb292a536977335c54eca52c95b9a6d262bb6309bb1953b0d94529377351cdca58a3146499374bb18b09376313651dce6e4e417e9ba74c6c92e4a19059ed2464a14b1a4626d699ba4d2b35146a98a326a6ea4e6e24d3624d2f11250e9214f5b49c14adaa65ce6e4dc5d1629f4d4d54722e2b69b292a77fd4c6ad0c6b9363fd4e9340885102a11ae1e54e4da4d2b21))
(br 127
(k 7 13 0x112648c94a83fb249151c5c1cea64992d4f54699c8425e6650e2a26e9328e2e2670512624e6f17122266bba4cd52a24d3312d456668dd3c5085090a8139905536661e45b4dd275b90a6c8294920aa4a5642a71414f5054488122e3313b3fcdc4d102853c85291b48502791a48510545cf2930a491305484ee4291c3ca0a1fc94912938bcdc49a5c4153d9f882cf4f229b05aa96d22b3)
(k 8 13 0x4e4c928f430eeadccc9314ead9692368649a2c24e8e524af14e9ba4e6a9526ab1a72968ad27a919d82967244a34224ce5689348cf68eb3139c1852d26d9a384e5225b9d89dacd3313b59ce58e0b3a3a342ccf2649654ccee5089126e8b49ab46c9934d90851a5464cec4bd929314159b666b271499e8939b94e4e58f230915b4b2d8d261234b5194b149a88469e4d9b2d8e46163256969328c4feca11a793252b23b0824696932ca2051b23568ad2cab095a237650d6add84adab42767e2a9652e35b48dcd262da6c879366cb51919312bc9129546779b9394dc4b66f51139546965948d9b9494bd27236b6931359b92d286b6a34d84994b732249894b391419889da354aad09d5368246a456717))))
(br 110
(k 8 15 0x4f5574744a53a26ea709d9eacd2735484526a61b3539b8932a7372a69bad95b9081edb2b0850ca6cb230a194965536b6930142bb3bd9573a992737182a99769b26a1e53594ace971714614929d5323a592927d3726e5f092660a321d4ea9152a493934a8a8eace7a6089325227b294495b49a6d8eff06cd4c939789328d3d4f899a7ca32a63b97699a9449a864243c45d7649d4d3317652ca5cbd3e1af3343e434f1292ed02a585dd4d3314b8ba1e934f86cc9e435b4d92326a791fe9acf4a3899a94a193c854e54d272957e26a253539e848535a6cf4a4aa729a585fd342fca594d6c909465fd3e8f0f085295b229b0f2769f4e94b2ad4f271726c929a5c5d6711)
(br 132
(k 5 8 0x1772f167535240ee50ca5354f83b95a53d452954c8c649725089d57a931b)
(br 135
(k 8 14 0x49aaf29444254a327493b181dc9d24e5ebaa8eb628b6356c931464092f52cee2d536a19484e6ca60a84516a7115d856d3b414dcb1961a9cbc918ad49965214a514b612b5674b6cc5c9797212763ae8bb545272c7972c6a9a6c5c95397d853a54d5a52ca0c1511599292a6584ada5c5c29d6b1154d242a5554e96a1372f21c4ed84b952854a9e24e96a9d45761374b182b31465faa4355662d4a527552719484993a5aaa4b90a9538a952576959ecd44451757488ae497a854a54c59a955a14d3ca8cb350e2a534ad5da7b21)
(k 8 12 0x53c85632524d48e93a53cfdb229494a76760a16ccf68eb30f256d460651e5274bb1865584a55989fa9a979dc3c8824294b615094b09d3b9424aa8c142a3a58a12b5024ad8d771727a242a314b4d5794e94ab350db32706b5455a27e429514fd4b3db64ee235471e49ecd52a2bc731ec2cca4d91b22865293272948f24f5b2a70499dd43171571b253d3e5214f4f9ecd53f2312636493b1aa6364bb16c968d9a99666f3b896972a52d4adc545a9424aaeec22ecab4d8b0b644994e294b56cd6c6cd4ca9a9260aa333938b924c2360a1ad519ea9c508a287796d8d535183baed2b17151519615265e4fc2867eb59eaa64711)))))
(br 152
(br 110
(k 8 15 0x26f171556aab4598b329e2a9f14e4cce44ca6a22a9526a9b9b84aa7a935986acfd3553c746098a18281a48b5a5262a8e255773b094a7aa96b9299ba4c9aa462a67629d2f50c85aa2764ee469325e56eb36318b73056cbd59b19732b4629dd27370acd2497a2a62a4ec69b0c590827715b2a3ad7306b2b38bc3c4ca5231c1535151e47494fdaa07791aeca992b672a69bcbe2f09292102ad1439fc75522b2409531d9093d48490899568d94fd4c3c9323b92a569294fa1e9328c8ea6a2ae43432fc4f94d90d3d361ab4d17f2909923b2954cfc4a93e1764fd34ee09b60c74a3d6d273529a5554254a6a2b4a98ec854f0b)
(br 132
(k 6 10 0xb1acb2f5244bdab1b1512cac59ac8c5695e2b68e9489b24cb346c4495a64973638a8a4c15534fd2f2a651887ab454d5b3716c7949a2c969922752d829231269b9aa558b17)
(k 8 13 0x558815094756d3b598ad276c68925a27d0a56d4629296a8d2f1269fb1b244484ea2546b514628cb512ac1b1aec12c774993b56c4b5128b25546c50c54bc4d6e7471664bca362d6e2e29c5196552d26c590c9c3c95e4b52a15a792bc57a549fa3844b55472c26a8952747ba889b98279272a8a9289b2b162e09527d3b510c94fcf66b231434aa4613b5d6cac5828a5a5e91a4caaa844e58a5dcedaa18a50c3bc8ca1c563a9512f4ac149498a3241dd3b5110e24d562ee773d4ab566a4a42daa6b164259c169225268ecb2318b630932cd5a2eec33b0b2c8ebe594d918a93b1e5c5ad4622b3b598b095b3b13a5698a93b1cdc8e8a4a6b6515151b558b7306ac5566056d8d931516397a82c54985a98a6ad74544792c68b62d34276b2dd52f8a8c53569a9d51d6e2f0f)))
(br 155
(br 107
(br 132
(k 7 12 0x5ad51374448d5568892be6aa82ad8a88aab4d5a8d2451949a8824e5b638a8c5226528b126b9973526c218c935686ad2545a892d0b1a4c8c46912b08b1326c691a4c64972a38aa545c84ed445f8712c6925cc54499468ecf52b35252354a18d896873a4ab55114251c44a4ed628444cb6c715143298bacc29a8da2f4911757aae45e93514a5aa2bd294f63aa9)
(br 135
(k 8 13 0x1299d8932aa5553daeca6a6b308aa1493828aca52d55992954cd459946284b131445926ad9d8ad9795d2b49ec75296486927a8508b22aa0ace76978ad4f6a69325e94a85ab2116d2b44296d136ad30dbec62436554444ca4a49b29daed5ba9826f566b0ad8ea0a9aaa2141a4ab62a52e527f2428aa535b5982bb635ae2b4912a5c9494858a8512a22b5b398a69e49d3fa854622431ab4448c54555a8b0a12c5ba1753a18d5556acc5ad5b8aa5462879485ba244568b156e2a852529d599523f2cab988aa84c522a95b095320a532aab3569fd2717)
(k 8 12 0x9b1cc64a4c1ec509fe4609a9f8d64da3526c52ba1fd5a24c49e74399fefe14aa0ab489308a294a8951d245745092749ab58a46c62974428bb6d15e4292627717bfab693210934ee4e26c4ea4c529224da8c498d5146c52949da4a2439926ad8ba2c0f3955790a1fc2851a7b91822a7f5898426e5a8a9395095a8d4988a98a892925790a9b51857517a38af8ac8c57a8c309469382b55f7b45d3f91a4e424f44292748d26c92644e917969239ed266a950859ea6a4f5352435baf8ad4d67602dab5634949c8d1b2366ee9a8855bca72c7471622c4d5448b1569433ba4cf63625ab122a9513a2aa655b68e28d656c89b5544e91b618aa841fc734683ca349da88890891e563498aab62eb3)))
(k 8 13 0xa7d649db02ab94d55edb3d1299dc744a54228c9328e4993d94ace77210a36296158cb6a2b6f22b475989eadea9aceae05667b3b4a4ba4a6cab349cd44a44ab14d6155284a6bb1175ba9850d4ce63043034b94a6ac549850ca452e92a98b9a344a521c0adb5349b15362e29ab151d139a5ca4a9ab627735356eb1559c5c4a8a75491b5985065f1518a58e5e1262ed3659cb697298bc248e9330c5498c5ac9e48a95999a5456ea618b5999a6e2e4a4ad474305358ea9d521aa1ab3b9ec54acca53922aad26655e7a58d2960c7566ff))
(br 136
(k 8 15 0x2970b53c85a662e4a191a9c474e60e649d7d4d4a4ca2c69ed717e09358c3dae253552aaa735d3f3514e87ace0879cd4e4dd4c87a8cd73a91a26c29e39a9c9ba9afd620893ab5c3a9124a47553936b11736ba853e09325caf15f3f10ebba4824775afc756d9cac42b7494e5aea14ac84c712eae8588b14ed75aa4285fa169251e3a16d4e86aa748d589538ad3e6a214589424ed727912a255628b908afccc8ecfc4fcecc77f895284b39715ed0f129589b2d7a7855c7453b5e7f532725c94f319211b335a695b142d794ddca7cecada9e1734f8789555834a7494a76b15fd1e36b3)
(k 8 12 0x14d29b571533b17b5948dabb3ba79654eeb7290791531b948a10a9a99671db988daa454a2c61d1b94ace77212ae5a559b994d27757a78d7566873529225ac50aba4a5642524abc74ada87291438eb05524a4aca3a94cfd354f8935248aa524a542969152b6b6c729245896ab73f63c8449a6a4d54d4a58e9f4d81633b8eaa418b4f129a7d0d165192996a93215fc2c9393994a3a4a44b6a699d3d3e474aaa7e6a11d54cfc5493f355393914327e6a49d3b0f2ada4c54abc7447526c726a94b1566ff)))))))))
(br 100
(br 98
(br 139
(br 93
(br 137
(k 6 10 0x26c519366b4c449c9449d3451d14a98da415254e949a6aa4a5a9a10e9b9689b27424230a6d1b458588f1944c53a8925a4990e9b82a044ad1e1375323446a3d265544e9a48f8d5532350e95)
(k 8 14 0x10f08f9da5b3729a21c7f0d28f9d86154d5e54c8d96cac4166e4dd570ef2d4d896d2d0e4b53f1b29d89d26e5b4b09b96cde662975710b9aa961de6f3b26e18c874492b58c4ad2cb1cde732d51846d7c1032d468b5ad921046a6ca396aaf394a9392733538d2c4e65a9d93b2d489ad899889add44754ed1e4dcdd270712d12d1de0a8325aa33790f498a9d74a9db50f08f3ea242a69b612c33b1369889552ada26c817fcb66e23ca5946a99b35713a5768b49091d252a4b546ff9584dcdc0ee876ca774b1b29694d2c72d25b3b9b9774854d55c9ccb4a3cee96a3082cb55b2b73b9b95d139484ee56d4777147412a240a8e8da5a4e0f250a0a8f0e2c62354151c945192658e732da589509cd2e5aa328a2ce9cd5e5b638592d51420d37a8a5aa2b46a32522362a5b68a25eacc5495adb45bd8b6cb4b6d16736325aa5c8e131f))
(br 81
(br 74
(k 8 14 0x2127723e6d13948d5d3b92322cdb2d2a245a6222e924248b36841e737d4d436a965a10b35455252d53a6910b8f884c7cda2bb391259193747d0725e7226e92ce6baa5969d44848aa17079690912f0b8f96a8d0ee368d548cd907a779688522c8fa164d1352965a6d10a3fe4a5aa74d23550b0d26d24a2135d9c814c419c934771a50b52cb4ea1ae9aa2a79134479a4b54698c9b86995925839098f87923f093689b1371f24b2b2130720e349098f9b422a92c1e76455258fa34838c65754718c979ccb54a454516171f24a8fd749a8349764a9d03b9b4bb9e4839a6732d5c88d08fd74da4951a4313547d2534a756a6f11f9195342c8fa0f5d084c1e6a8aa4a8d0ee47c47c4d379ca472d5288a97c23c6b92a3492a756a93)
(br 69
(k 8 11 0xae3fa4cb9939968652b5270911257852a24d2318add4d2f49c14b992d8489ba5e93112af82cc49d9374b6132b0b9aa69b4ae9212d4dd6c5693a2953996cde0b2510a48d0e4c6d62bb3197947126c1947b1ce4a3c8e5a08d15a57c1a0d37306acc8e8a2c49b1dc328ee4bd366f26a9692d2cf4597894adb454b6c68385c7c56d299684dd5b1f2472da28448839ccb42735326e821bc8357edb4585813a93526635149ca6ce42249eb6cb60b13)
(br 59
(br 143
(k 7 10 0x2738318d3b09397aaf1528252e461b48f1d4b9296732d0a55b4da2965a3546155138a6f414bd5b4506f52eba4e53bbb8c0e0c6f24c31cad3b52e83072769ca6a2126d1365295eada28832964b906892c6a5ce65b0b)
(k 8 12 0x26b4915d1fe2a9acecb089d9ac144b6a7091ae9b1261fa5287cdca9a96978639d92d84cac129a8d7448cf34d24621d6a4d95d52d2795a76921aa97a6b2bab94b14952de443b06b6aff511265b65a244a9db5b3371125ab064b6a62a69b3793749d6e0a4b491aa7494a4908d64b4fe2a72da8a53377fc94127639b86ca5b5156e9660c936445370a2b73b92d745aa5a9c88aafe939b856ec35d9dddcd236437cec989745ca968a89d9aad4a590e297514dcc64dd268924a2e4a5969b294ce6822bcad926544ff4d2a20f2575287f98ab4b995a6894baea746ca624c6e624d2e24d219bc5449a765e6724566305a993145452d3b351124ed4b9ccb61707))
(k 8 13 0x44c2af552e92d4d6469d0fe89a6228b138f842c7c2163f2d4688d48c44ea62fb1f9791b452471549ab44787f9d9234e65a15b3726e3e4e54589a942bd572a298ceea62435b4de821e4a8a3457893a8d344c6a2236969d92824e125aa345aa766a15b4115a0da3fa968225cd72b4369ae3ca4d1b3914a8996c1c4695a34c3c9c823489564a59ccb42d4d6a3cd60e555354b6625249ccb4c3cd63f0b10547cf21635b2469328b1f8488708f5251f92d445163f0910728b1f849b6ba0ea82842c4d2b4ec4dd0a48d271fa2c248f9e55a4a54520a1a60e41cad49834cc6775128e9388f9d893a429acc50a499e69aa9))))
(br 87
(br 69
(k 7 9 0x49cbc98a5e48e8a48e5b1f272a2894c8e5b132a6418b9d4d2654e6220cbc8935b6a2a3cde4a056cbd2dc18a4ab54d32d46270515b5cc79145468de4e545b1cbd0649897c1444931293535688323e9b46d1454cb944cb6270b)
(k 8 14 0x9a91392a7491a274d14b918694250b49923505374250b4192ca589134a16918929124b9226f21e2644d364ac95bfd0b4198456d4542e262b49d4560e22aa2a5b0942d3753131a28ada6841a1d3a2129bc8c9ba3e932464ad5a83258568ad274bf1328ad70851c4be6bc8c94a164989113a9342cde9ba9aa42588f30896a0a4388747922618988a9fe8f91885a0e6b10b829132266956e0e26e9895189c15af5325a90a2628b13859212434b4dc5ce3e4b6270b47a352642d052175310ba991a11a273488da289d2348592d83a3f5710ba990b46b54df1327282a0e4e4892264e4898fc2d1a934d92541425b2b7fa16611214b6267fa35068110b2972583a6e4ad379188fc2c8aa170508685d4d360bc1a4f215191c7d0f094141d57311a2e88d174972f0c6798fc2d0677))
(k 6 7 0x770c6a2d4ca98ef050c644a732d04a9bc96d2e6620e131f1625691a4dd1fbd8692c440ab4919c91293))))
(br 84
(br 133
(k 8 13 0x15b2111faeca42771f41ebb312022b66241c83ab64233a9d574ad44e930527e2633f426028388fcfc3baa693d3c1dc57d4e9e47e475d3e842ca5274c449cf24ac7cbd897a7c1d3b350a1da5278f95748494a762126d5193fb4c7eba2cb2149c4b93f93c4c51a4f1f56d149da8e28e4e3073f0a1c852e939270d53ccfd21c8a0caca7e989834ee429509dcc53f107213bdfc21f5daba4e4b94590d263e4fc9fa3ea4890a928b51c9c15a8f82edd4ada7abe42978988fcc424eb72915e479263691f4a93badcd489893ad8958fc860f3d)
(br 145
(br 132
(k 7 12 0x8fa59464bc2bebb4b4e9535c55a2bc7b17351ee252e535d9581f4ef5153c2ec3e9974b4bcee32ea75d2a665ab67f252569f8b1129a9a7e5d3e9715b5314fc518b6a8f2bc4ac26d2963baa67dae8a99d4a9a1443cac97cfd5b4526e95812ba9abe4a98d44fa21453ea20fa2c9dc94d4ebab6c953b35)
(k 8 13 0x29aa8b5c7731957959214589eca49e8ef2509d4f64a8fcd52149848525a9a4c45b2d2e54c43974a6a94bba3f4529b2908795cc49a85b66b254ae9a4ac694c67a7909ed263e44c3bc7d2611f56c4d0e8b5188751c7d15795d3443a633d24a4ac89a575751e9a21d479e9e48f92624d1e9d5dc3cbb977a395751ee61ecc49519eddcabd2e9e534a6ab68653d3709ba9e8b3d9762a34f151a7a6f3d579f45dd53ab931a1a6e29a7d4c41de96afa7a766a2af432de49cdc2766abba7a5b4b6cf686bb9f865534297315b6a2ad12e2b6a2a5cf44de7a26f3d57cfe2705))
(br 127
(k 8 13 0x13724a496424f5219b92551656af0f637a6e8d89526e42cb2520ee6b2550527a4fe0aaf0de1967b9baee4a8dd8c4150f4de4a9384dc953f24f2b479454f44bc6c9b84dcfc9d8de9bc24872557d0c9da43330b2d0d5e53c3ba74ada48659c4a2a14978cb958b2cf456d5e779fc961212e43abe3609fa5643a837323abc20a7bb9b2e42831293c93d1539e8a53cc3e4a2a32513ba6865c967a1973d3cc3c4a4ad929299e9292b456d141dd973d9dc26561dd2553498cf642a3)
(br 151
(k 8 14 0x36a8c89ab53512e43895a1d3b4e88756c9449895d5d3b5192b44d770f2d29293a257134969a165bea7454ca395d74496bb452a628c519365d5ec28eba9887d4bb2c28d0a5ed5e55d967b21e564ad259fcf6120cb4b8cb45c4c9287922e9a292a9a568524a959de7aa303bcad4627ad989a1ca2a7a90a4e1f291464389d2b526126ad9384995b218d89e90ea313d2b66e24536931363e95a1f45fa766a9fc9e4a25d0f2b54d043c3cfa2bd233d1264194d2b4499b257cf50e93cfe2705)
(br 157
(k 8 11 0xbb24d4b15e5853b3d11f4f527312425d94649c3c46cbb4ec2490921a294b46e4a2c42c4fa4ecd499aa651c9449a4f3d8395308b9ea8c1468513ad59ea4e1e24c928fb7d2aa49aa61aa6d51d745d996a28cba991f28b2b518a09c451aa725438a9a14a3c95273d84ca4908878d8ad9385f94727153ae93aa694d9ec6d3f8384a6669d15e5f90e49cfc8495e1ed091073dabd0e12ecb49c6c4ccf624d9651c9e4b05)
(k 8 12 0x1259ec1c9ba0f0f2364253f5264a41d1311ba691b38b2cda2369392798d344d59632cf7254e95b46d254fc65c855b05107879071dca6b5cda2274d103251ec8524acb4e82d4cb9fc1d1b1364dc9b92a0e595af0f9eca44f55349a1e28e1246d2715a9ec953709d1773f92a430724e4852721e93c957e4952183a1e0a21e4fe0f4d20a9d125848a4c951f87cf492a4e27a1f64b711fe0e6b854d7e57c6d27a18aed1420ca33da8325106d58f925286418bf28d0a8fc242e96b0195a1e5347))))))
(br 144
(br 64
(k 8 13 0x12f42cee8d2b642e8a4bd45a6cfc3b90b448859dd1b2d2baa69361165922449e5e2150549c045365b496590b2735d2774d23e7d29a42cb57eb11065887fdb424cab591ff312c43fe4aa4891a5f053fe629120e589769a41d351ff251319aa4b6d20e48dff4d0b25154da4a02b11fe24e0a92a24fa13649a147fd155b112771fe95a2753969132868990b4a5270728a91bfc898ff24e0e3fe4a5927692a247f94d94c051aaf0ff48d5e2167fabd1a564652a693a2d2310548eda5b51598a8a41c91db49242abd261272f08357bfc829533bc2d36ad)
(br 74
(k 8 12 0x25b072ba3a9dc33bfc2da8ac1c7785a5e9312b20d337fa5e870757fae44ecf24ecff48c5849383a4b05b68928ab7522c8f9271bae92f2469707b2260abf1b2a387fa0b674eec20ee3cd55494edaa3fd0592aee5aa52ba9e87b9693611eff12d83c15964b42268b31826a5c853dc2d7eb10a5828a38d70b0eaff1fe85a6a9c9b67a26c9da951a42d052161eccb24cdb5d11328f1f85cf48d458acada1d5730b48c51e0e59602ff0935292328e91bfc83a3f0b31895a1701217073ae0c28f4b7f98385d7c85cecac9252fe6207f9e60283d852552c165aa3)
(k 8 12 0x234499e40ef0b49cfc226172d1221266727649c6d2d4ba9491ab42a7479488580824eb7072774785843dcc4dd4d237fabc2b6028384f6be4d53d9dc2d233c885235070afd2d4383a8f0b96a8c2269351851a1c27a8958a4e5208749c4ccb91851d1aaf2944bd47a6ac4baabaa6cd429513a68a311aaf42cb60220c419261ee0247c3da2a18c7b9ed3e269723f4704b52f1358893c4c650afc4d154b98d5abf0a51d4b959e3e8091fa391f405472bf3193a8e1624e9314d3e96115e7d049a8e1f4d4b54a2bc3ca1c3ea6e9356c0421c49c756b91544a4d5b3115e6355d15e7d1272d52865ada791129356c960a8b)))
(br 149
(br 69
(k 6 12 0x13b43c43cbc928a3a8cb19e8a3ae93a53525808a5878578af1fe6f2f0d751d1c92a77013d8af32d1f146496026bcec28e034743ca40fe0feb13db2c22b5f4bedeaf9b843906afa383ba1e1f23)
(k 8 14 0x848af42907405438fca483a4aa48f654d3d0af2160e51602a314a2834354d5e35c8f51a1e533b2ae8fa1e4950f4393d29441a74a6c0480c7c20d5e28e9babc9151a142755e1379eabd0a536027b1254ea024063e0f6af26ca342a1e532f04194bbdc2497a7b1b57bfc20d5e4789b8f35911b134b8428a5ca43cd453b4eabca504b4d68520d5e4ba8cf64b51f27647d4aa32ec9794b4bede8f8a8c4d4b23f2fc3a8eaf43847aae11e55cae852931f43a8c21d5a8f94697878977fc8c4257610f29576879d842576879783792f3bae4b11628f034a7497a6d0e32d3b8388787aeca392f659479d896d1c5c6ba6265b3b8393d9385265f2587a8dfe0feb125cbb1aa55d2da991aa316223eb14b89da75475d88523e77519ec92a6aa394a25d628706a9dd4610958b2d1e4b9534bc9743c3c4b8cb9bbfe4695))
(br 154
(br 74
(k 8 13 0x14a1264388752a8f255dc1c47c8f9269d5d89351c3c9f94a9e93a5dc718a8839254dc7352afe3632ca3a8e4e1ecb124b331ae83a5c58b2c92a1ebb127b0a72176b52964b4743851c551b1371bd3f83907a39ec41d465d9074e465a0e4c66f255ad4c839369cac52646d3109d87c04438bb35cb1b2c9b4993d1469d93c965f0523e4890747d6212d4ec9383c5450d063d8754ed271f5d8a7c9c80cc4ab8854e9719692d4c64f0708bae9274ea6218ca2973654e4576ca9ce0e5b1f51c2c518fe49a1243c87ae44dd76d19885192eb8ad4a524c870a352842d3cbb4ec249994a176659f4a39e93125ca313d9ba86bb4ec164a50c9312643cf4b112d51c2e3f23)
(k 7 12 0x15e4ed27a583ea943884ed2e4aaf43c1c47d4623e9d5dc3c1659bc1d4623e2355383a8c234a9d7c83c7d467b09d1f6aa9889328e3ea1a1e762fca310751a4c838a9afe8650e3e87a3ca4a1850d475794a4e15e7914a4eafc93a525754796a8e0e28ebf0bb3cd0c2bcf29324e46a522737114b2996a8e3e0a393ca4519158394956e8f3b98c2c5d94f47d4328687518a52869d4dca5cc6122af494c61723))
(br 145
(k 8 15 0x439ac8995343889d4d270912d3daca2cb2d9f8a2d5cab94557d3f6ba6e93a99132272dac92d11f4ded2a9a4c1de3e87978912a6930f677226a1a1e964c5377f92d1dd4785abc8aa4a4f43b9fe89579432133710e47897c249ec3cef1f26e4954d43c4d3abb097ab6a250d134bc8d0f24291a97ab64a24a6928eaba3ead11b6da291328ea5c7c8b96825d0f7f0a29da5422e9e35c87a194397929a5c9457e5f3729731ae8852ec4392e97a6e2be97a1c56a5ca69312543957a8851d0a9357b5c9b9dea651cc1aa6d723c970a5c7d4a7708fa188589856d255d2baa8c5484aa34522a9ea8a8b8fa1e1e504a9cb52725b1f4c616a3)
(br 148
(k 8 14 0x27a7b286879d883979dc89a4c47d0e42cee9ba6c47c939292f21d2e1dd1f35d36b512d1ec7d20d0e4bd360ee47d363dcbca191b4b4f73b42d7ea528a4541fe7797a27254e88b2169d9de5a9e84ed2fc1a4c83a3e52f2abf90b3fc833ba7b63ae89bbfd0b2f645dfc47d57859dd3da493d236832624f5276310b3b90b46e7b439f93146c4394d21d270720f0ba9abc8790fc1ad61ee26859379d90141c1deaf2f1ae4b60f3b3592d4b88fa0e851172da395b43c838a5c950f1f177baa825048d9689d2364a878874dd07405518fceca79859bab621e1f2f12dada022f71fab89dcb60f0bae91328e21e5f0f0b1c3eae4c64f0ba489b98349677072122155b24e5a9720f4720e85cc6a6a3)
(k 8 13 0x51426d4b251d44fe5b5f1458991f15b253a83bc7e769314b4ed462ec9ba186b4c4ad89a1c5191343c3c4ee624ed715044cd5aa4c4ca482baa34ac1c2bd7f479dcc62a49c2b4ea51e771f1475d95e49c93dcebe2ff1f51e77319e96747c24d5c4d8895955e59c7754d46146abc4c2b6ca898bb4a939a4c7cc7712ba9f94341eaea38af12aaeaa6a32489b1768f2fece51d175f15e51873147658085d9476751e633b96c2c92843c948f276764f44de872f27b1b1431073797841a13371364fd07439ec955eff))))))))
(br 92
(br 146
(br 139
(k 7 10 0x27cab0eaa089b49d3a11f07969535dc9b49ecea311b21023623516bcbc5261e25441a976325a4ea2213f5d4c4eea383853495aba5a25a9ba496b5189aec276a26b89518e1a431a352a831394d53bbb8318de77a0a8e0f1f)
(k 8 14 0x34459e76a6c8413f214be629b1534ecee28c8d2ad0b2708f6898e4a89546957431566393e979462352ab50a39098e28c85ab895a5521968a39da94a4855d0e5e13ea4a82ad9e93d2558e276a08cba68754dab420ece47a36431525a468954ed6a0fb0752aec12e77214c61dcea49e765352726d4324ea1a0d339789b29b512672721e4191a26d5f439e93d12fa69273aa0d3325e93a7e7e24e9f10951a2c5aa56569d25a12131ced1a4bca6a7d3a2546b9128d18e3e91b1f09f3e93b8faec44d3e9d5293b1134ea7c9a91218c93ced3a955ac448a90f9e909a58529d4ab0d15d9134e8d131cea4cc52aecaec569a8d0fa47895275ae639fea2274bb2ac9ebfc5d9ff2b31e860a6d5d768fc3e6b23))
(br 150
(br 138
(k 8 14 0x89aa76548c556262af13a9a92405fe91b1d2b0eaa089fa6875c18a8a831f588a32c44f91ad7aca5f1715f4ed0a214f62fc77227534d532266462270b09791cad16112a3146d713297b462e2270b14698c5c51d0788a472b03551a024448f35e57354fa744f9fe44ea628f6d4dd1f8b923959174ad555b6ba44ca891fa0a5f172272368835c8f4ae22acdb66a2c55114323ece2b6a289c2cffa4a94a9aa227655a12bccc4a1d4553b2a4650d3348ca995d54d23af9d488913a9883bfd23aea643fd23aeaa73b638d71074c818e7a8d9da7c15f6bc44fe1971146c8e562acb3cecb3d1c59d3f2b2da2ae930b2da8fc8e6a15f4fa12d72a2a4a3e55c8d574c4d4549b39a71ae9f216132774fcc549acc1e2e95)
(br 145
(k 5 8 0x42c9ecac5168685c7c0968f2bc9f13f63a4f41193546c218f51a4d5e1713)
(k 8 15 0xa1c7c93ada276ae952144faa641ca4c7cfea514b25e2612f13259134f84b9164f965b08a2a9757aac4c8f8fed1b884f89babc4ea61fc8fd1483a3e5449541d3f7157e92c71131acc64045fc4d1644c6b4d8ab6884595e22eaa55d2a1166352c4d3f3f2268f89b44d1f639495c4a5d95598389b4fd3118f1f0b1469655654b07276a2ae2ac836da1628d2ac479d4264ab47a86a515f9ea931314aa2c7e832118e32d372162ac9b9990b51c1e42242a52a64fa5454d2a2c50b3d24e46d3a50d63474ce56ff05c6aa4ad4455d4657a62750af3a84f95e8325d16256a2898988f146770e644a1495838579324fc4d070954f937334e8aaa548989583a156220e8d2724488f0c6af89906255452929ca8a4e6b2a0a95470b2e2a492a254a56889583d463f17)))
(br 138
(br 139
(k 7 12 0x27456cdc87cac52aba2c69a5351a8784fa34af848a4a8caf9b90998b5c58a9246a131f14d2b44d9fcbb3b89da932b1494ecd425cc62b5563b84ecc41fd3b354fd9c3794a568569dcaf4fd654613a57a7c4e95b49588b69e45654da495ead9090b4d49ad749a935a48a342a743a8528ea77acab454622222bb3ba352b07)
(br 145
(k 6 12 0x9d28c95a883f91a9526a9f47a8611a8482227f4ba34f69511a57e129f6b897c25a32b0469172b8889d116abcd4276acdb488cf6568d3d89ed0d3555c7ca494128a4aabf495683ad067a2369b13)
(k 8 14 0x49ca1cc493a6e54e636714da184dd36a698cbc3fa4eae951a994357456d4e633d16297a6620e4da5662c704cb2d37938579d53615a9ec9c9ea6d2a5548f52841d9c8f27aa391f0746c84595325a8b52be7a0572bd7f4749d3a1dd4f12fb2d0d5a10a1333151a7451ab4157679daa2274ada48acd264213b4ea14999aa544c5322555a1329d2366a90a7c468a9ced43a8b1e0e21442a340eeada0aa2d128a2be635311a57c844cd27569419e82bd5b21afd26270b1560eaab6b90b2ad1e07f9ea545d8959ea341fd46419494f4b247a753e29a236a3274cd8e4cd492665769251e7a959093327a4ea8d2f27aab12f1129eaad2b2131e3e555632ab5309d3f916a32aa35c63ced5f9e8cb275551ae9dabf3d3dcbc9d93b5e55523d3a1fc5453db3a748f8383fa6a1fd4a5a9b48d6ba7e5711)))
(k 5 10 0x8faec23d3e23c97c7c47c6f27e768bc1d2a9d1512761e21449d470785cc42153b93a3f01))))
(br 95
(br 86
(k 8 14 0x13b95aa27f039ced2a63a432712747cc623e8b2eacaa904ee3ea99f88350c41cbc39cee570943c938a4d5d3310a3aaaf01548404fe6508b9388b3fc56430524a1633f54d3b1169fa164e25b012031f8e87f22492cec4ee2b4309991f2780c7642ab25a8093d8f92d25b1d11da1c7c9fa3ea484790b3f31c4d164cc8f35857a773f0ff491452067f1d549532e22ac9d95745be94a8920e57c7e44d075551fbbd9449d464c6a699899a8620e7e852be0f0527eb0a7a89c74548a322eda2be0e4f53144e3a650ab8f8a5a4a7a8ed042950a5797128c365492bcc68b89c56430b)
(br 82
(br 146
(k 8 12 0x4053322b112031d10fae857aa637290e2274fa47c24ea1a263f1d6894320b2763843d1faea5b110898fc752a47c1771d388752ed1f174faa923e8eb448e87d4551f88a550f4712aa9a824044a9a60a11ba9a82a99489aa2284c7c5492b1b8e9294ccbb5042247f3992b5dc750e41c51c7c80a3e3e9d48e9fc3e92b2027f8ecd48e92d8aa3f273dcec50e3e4064e1be261fc8fa6c8f893a453a49d0f44c75a211126b1d8f843a6d4f3eaec23b11147098f9fc47c7d419114d91147cbb20d0e1f5569d548a8c7c7d4b447d0e14343c7cfe50d1f44c752b2f)
(br 138
(k 7 11 0x534a4947b6cb44c88232c7442d2da4a249a92d3f87b4cd4743863cb4af5592d10a9d84a1e1dc1cce284cb497c7c20c9b979569d11fa39275465e47e7647e1e898e8214e3550af2154641d0c9695e42a3ca4c4e16d123e4ee5668895c450ba487742cda4ac40676774441ed32558225332ba392f50e771f8e885c1d1347c9dcac9aa570121244a16d11132268985d265a95)
(k 8 12 0x11349d4d24e8983f90f27b385d47cb44393b2268dd349daa90b09d999473b47aa48909ac6d1183a2625aa89130712d85c4e92226609ed57306abd9c486768f80a542c49fc2e2651c2ec894cc2cb9912ab0f250e1250e173b8f8ab23f2f0c64ad473b28a23e95a673b9f9748990a9d90b49e6a9fd9447cfe3b91e10f1f3292144b1c10e55d9cb3a6a95d465a4bc51d1c9aaae3e1332107b2c64e8fcd493a6b2b9da56024bcaac2c54d674dc6baab7311f2b80cec4d52b938ee51d0f4052d2ce95c25471f106558831de5e47d534fd359d91f4ae1247e1e47d1385a748da3e47e8e1363f9475149e5e1cca39d88f554a19471f2a313858318ee28ecf1f87a25a31d)))
(br 78
(br 138
(k 7 10 0x57a1cab23e1fd0f5584cc7c4cc3eba2ab2743ea71d0ee15e85a3885938a4863a9abc4c5468583893d248395fa4d0e270b1322ae5215e9914749d468512d4c90b0785843931559018e89ec1e16851564392242e7a47a3f114acd442a3e578858488b8887f948458fe4d52a254e71d12ab19d87f4443f91f444b14da1e5f2b)
(br 142
(k 8 12 0x99aa5274250f11f92a1eab23f0b0998592f42cca216774a87728d0146d0f92d74ba99649cee878772be175324e8fa762ae1167755cdf139792702ec960288c7d562871f44e1626c41c9c8dc25130ca4ac2da33f07d9292732e0228c55c9d0923e55c3c596c24cc2da223f111438fc3c93a1247e224c61f3b22247c5d9949143cbc8488547e1e28d3388aac1960228651cec42a22ab8fc2d2b3515e4cc835489ed0c83848aaa551f8893517753444494cba1c248088493180cd576739d89b4d455d3b92c2511085afa6a1cc549368384854a0d1388a1e5f2b)
(k 7 10 0x4f5559992da39278089dc950f5da1c939273289183c2c93927ab84124f3b122d92164a88aac9495310b294460e1dcaba1c99c2e2651d3b2272f194439569592888a542544aaae0f2524a54e1e5553120caa91f3393c066a1071b10727042aae6649d253188541c1c4f64e2ae8710e9b0fa4464e43a2c8397c4e7ea9)))
(br 74
(br 138
(k 8 11 0x4b48fc751120f0b084cac44c9d1f8e8914752541d1f8887125ad91fc23a9b95893c764247e6a7b978939dc4f4f296c1c9688b90c4e16a3080a3e858e92724f2d4f6222144267a5565b112026ba3f1d10a202858e92b4d495d554988a1e762149acb493a4295d5450c9b95885267119acf65e2932d4f4a4c4e16b120e4c65a2632d2cf1f8e91126c215628ea2327096d0d3383c2d8e4c50b10a41e162c44bd231f88cf453e932d1118f90158c766a22d0b13685cf44f444d0e7688c7642ab)
(k 8 13 0x850ee55d0ebb1275dcf65dc9155d0ed94750b0bb928ab42e7b0724a4c67a2c63b0110b4063607d97cf62628b13888979f44bd3bae9519eaee4b4905ee7a48a1d5224b3b838ab0aba5b01a990199a26b1939274cd1385b1c2c64e8d8a32c4809622a68e871313d94343cbc58893ac60e49602ab23646e930b9e83da7a4f64f071075464abb24f0b3e851c065b35085cfe0e22ca9c6eba1492ed5652617071b3253e8a3a168d8939533758677018e8ab1571b0f683c2e5b21))
(k 7 11 0x263012026d1f45890b83a6227a711f64a0bab2c749890bb392f45a4b3d13b8da2632d36033f24ab69254069a174cb16285c4c4bcd2a2c043ec967b49096a8d3226cab1951646c6592f32c75523e9150b0c9d0b8e8a326e5b014492d92c849793d8588327a969c47d5588f1944b60e899f562c7)))))
(br 86
(br 128
(br 130
(br 144
(k 8 14 0x2929daac989269d8790933ea868b6591d4ec41946cb23c9cac967a488fa7a864c55315f5950a57cfd4924e4ed469988527ecf4f1075191743b68a1d85490a65260ea1db4cb0b19632ce64dccb999064ccd60f245c9c658ce96c1c49cde62292969270726ec722cfa24d3347896a8ccba19fc4f9268584f8d685266cb2bc4fa4c32e9224c791273fada6f9d3e8a7c2c8713e9315b4fa9333478872ae861468713e97a166b2169695e750814295e9398a6c524ee27d9632c4fa163609f93b2c77458a342c9915e51a669f21cd64eca1abcea15383db44dcc69f9ac4fa3d26a9)
(k 8 11 0x10b54c49d068988a8ff31a992f42d5325e85aa679aba1456e4e2a2a5c4e164dd333f9372629ba9cb4266988aba5e5f0b898a324c8593e4f449c3c4f90e49d165e99c4c15e9f3ec6d53490d64960e0ee4b60eab95125b6755ce31385896a7a899f449cc4a78a5cb6268f93845a044960e496ae6b1028f26624f5125f2549cc5364bd0b25f490d64761693a142166b4d9713fc47ac64f2d6392f42d490ea850ee2153a49c8393193a6d269f2be21e5e27b2f50d378e89bcf63650d474ed2f92abd533f))
(br 142
(br 144
(k 7 13 0x4ed471ac3fa8e2a4d64bd33c2aea8507d93d14938d649d453ecf4549368acc42069a22ebe206ea4a87d27ea6a3d4a28d27a284d94554d348a92a9912d25666a9d7ca98a949d473b4f8a554d3b19623d1a4dd7ca90fa28e772743cac4c9454c6a642c49a1ca9a5ebf13127372be4c95f2653b5293f15e65a287f2bd270af41840a1597471125194565ced0e1132d24e8f26d5743)
(br 159
(k 7 13 0x12a2168e2cf2d4ece77328e306bf330774981de176796847aa35f131a9dceaf1310e21c8fa4da224c1ad267754858ccc1533d44e8a4be4a7d28a929ac92cc53ecb2262629f10e21d3749aa58250d5921713089aa35f22695a1d5268cf68a4ac8724cb3a63130d1296a943d0e5eaf2165494b11f5fa1a6e42cafa9a43a16ae265478f83ba6c4588b21e8693a2493ac65ac709bb1a664cda225a8fb1e86ab)
(k 8 15 0x5467b1b10e99843d14fb2715e2acaf478ff65d0c28e161975f9989d15f1851a54a7c5491a3ea4e5f134dc92851d1ea2938a8d1c4aced268596323d571f055e5a9dc2d1ba1a6e12643d1c60d462be973b08f51aae3f5d2663fa6e12f55a6c7707f43b2e8624ca5227453ed4c589361534d5186b1027928d5e0e64d9fc8f8a1c7d623fa2c9793b4b49dc7cfe23f472a32f0d1659270ef1f9ddcd1654a8c1c68645952af43829b534ecfea34cc1fd467729a7fa5e8328e9d9b228d13226a926d5e4bd3b3b9ac276a3d4458c9e8a1cc3b937534ccfe15e8344e5e7d0a3d2ea218285549373125a214d9afa768f4fcac97899859132275310ea6aa695d5d0a12741a5e87133aeaae3e55c4cc4d4326ea19fc2ae872707f26dfe24e854fcac21c8b3b94b4dd4c588774ad765ac7)))
(br 133
(k 7 11 0x2549b54c9888547847d7c83282b2d2ece49d17131578483ea7d654296154caf957492764f956a98af2ae7f651564cd054ad110aa294b06baba5cc623c8b2a6973a88b1cc45a253209745937130ef438f847936b9a971354e4ec70a327e0e28cee292c5a94a9d158e4cca3a0c52a8ea37f93123427ecea5a7698d94a996b2e89f468c718f6bbeacb450a1a2ebe22d563136722d329da96db21)
(k 8 13 0x7f2544fa833d0ab54e872f12741851a349b3582ac994fc9c4fa6e6220d3347c84a18ce20d1612f433bb1c9f8976387325ca39d88389f4188747a86a5054d36429fcc411e98c854655cec478839f98f574293150cbd93b93ac627ee6470a0cacea26321a6c3c958631d5529393f4ae86836589dc849b0874bd06a91379794d9fa574357c949388126d4349c4395e4fc6e5650d2708354c534ef5d2a6a0a9b49a1c558e265312768d11a4da6628acba9d7e432d))))
(br 131
(br 133
(br 150
(br 144
(k 7 12 0x1594189f89d543ecf44fd2444946565656889b638b114a58a7a494f89f146b8a7f654f4b28a34fb64a4ac4264be8906db427aab9989f418772628127d4751bfc224d15250a22449b448bab655d254b41)
(k 8 16 0x1054548510a4195799a545594b28f59127514a84aac74b41823e968320a4aa4eb656c958989b2144a89b2ae7d8296b1063ea944ec4c0f670fa52d46922ac9516221696216277116351ece9dd66aa4149544c3c92a8526e629f11a44c25a0cee24d134fabc4a84fc5555ac9412ba3692a8f12b1f08fa56a3495554a10b3b98a8c4691320cee5583ec4c5892a2c60b49227312c698aaa93965296afcf4b1899244d90a2c4afa7627672aa93ced3f3f13e50c9e91a4d1dd2e11a730964fa3c39a862566611b1789a5cd620b172932750c9e90b33558b8c4c950fb3d12b3107708e8525cc64f9ac999fd36c7041a2a9d2555652c4e9652962a951262553b134f8428833cd2c4192713578aca5449d1f3fa94a09418acc546d1))
(k 8 13 0xaf1fe4c95e49d1f55cc4a486ad462e938c713b15749a8c5d27b689518f534fc57a77312365451346d4a98d26722bc58d24a4952651754fe924fd2657db643052caa4a362ad3f93893db4af10557aa48fb1e624c6433d163576b22ac8f52959aa85ccfe58d2a23e774912a12a93b9aae9dd545e48fa4953aaaae662769f2bc1b4fe5795355d643694955a549d93a57a8e6214999a629f1334c53f13156a08ab98a8da2227311759899ca98ee12b3b98d458e14b411573109f346829e88f27c4f50aabba99c4f8ee2ad714f50a792b64c53d3aabe4315))
(br 130
(k 7 10 0x57c579511514fc9692a91215587f0838ba6ca949d3e2a28dab69f4fd174eccc27e5a27d7726e9d977969fea22675326698a7d3612d55d442a73ba88834ce5a7f6393750c9ba8775196429e4af90c54156850939ecfc32c93aac864e112a487d659272125a08f9dd4527173f9334b44b62e90a4d36b1)
(br 139
(k 8 12 0x23f3148498d3451931a492626e28d334de774d46849cc4b8ad3332a65f09398d5ca0c7d36524b891f51846a4d62acceca99534a94624caba7753accc42bc935196337a8c546a9474a84ba4e6625c8324ca38f895588952cf712e7591892c6b33b4de2a28c2c67363454235265883fa4cb14fccd361c428d3f5b09bac54635cb146d1cb188d4989b51c56be14b44c7c5194127eb3153644389f3084aa7cee47cb10ee4a9e531519fc4a8eea58a5a08934f9629b13e2c58e2668fddc44ac52a52daa5662a24da28da8cb4b896796a9a4d89b94a98a8c5b6e295a883ca7e9f262950a525546262a31aa43d2d3e7f09321d5e0fb4b4853e51aa5b252c3050e63956830b6d2d21a091a93052d44a9a0893224952a4a546a8e3f25)
(k 7 11 0x15e4cd3d93cc449d3e58c8427c4f98f3d938b1234469475f90cb42a42a4fb279ec943f8988fe9f4a89512e4a9dc588ce5265a8563937106ad8afa4f55a9dd41069f2aca39395328d374cd3627b6723d1a792be4315))))
(br 101
(k 8 12 0xa1c852b29295c944f89f27a98a4e431d054a7f258f93729b4306bc94fea1cae2a2549f89f9584a8954fcad633d04dac426d4343a6e7f95c544392b4c9431623fcac999794312ea99dc7e3b0904fc9d5350e2a2c4a6abec184fa745550eb13fcf410a9f6c849ea6a1a1d634711b9e849eaaa1ac4a1c6e8f2d95891a1e9daa52710f4326e4f887a189f4d89b21ca2a344f91a8990c564aff2a21f6264c51322693999154964305)
(br 104
(br 133
(k 7 12 0xa495e45d271515393a2e8aa832d127051a164e8f8ad3c4e9465248f63a8f431839089598a7a146930a3499c44e88ba8cca24e9d14693aba563a4f5490e2a4d5431e86918a5c5d478314628c992ad3a28d275714952d065b1f116234774d946594abd452a5950a28caf49818eae42abc9f4e89b2be9314c4f89fa884fd45264ea563a24f71127abd7c759e9411334bece6b15e4cabf43127afcc62b13)
(k 8 12 0x24a24aaf8ecf4214af4d93d2772f52541a184d93e85286af98c54a18a8c963a11343abd3b2269312f91a9a44ca32ad3b4322e15757978a9c5d1d087aba5b2f4e92f475269b047cae764ae5a7f8a91512655c7455cbca28b8c8e4a21c9d26e91a4e3aa91231fe8a52c439572f92855a2eb8cbcd58a89da4a872ac4aa4a9d1562ad2a938ed444e88ea7491d1cb8cbc4f64b3b4391d4bd57438fc2497a929d90a4ec3faad238f89b2ac25e872ac44cee9f9391d4da7427cee19c40a750a8f9fe2b0f))
(k 8 12 0xfa9f4b44989724e8f3704b67f2763cf489a9225eada76a31376313e26e5e931262bc93a88934dcde2e49c5792726d273790c549e93da68548792a42752a874bc8e564549722a8f8a94b9368727a8f93147e4e4daac4d89bba91f1fca945a4e422c44dd264ad319d8b150693158bc3c2354396a6ea884acaf4e9271d9e92f48c2a6473f14697851a56472b0a5a8d13aa92b52d372c44da7425672938e8b124c9b96c5e3e4b51f0af28aa8a9a932c7559b84995f5113ea0a5e9b98c5c4b9464fa5e58ca38b94325b2591cae2b09)))))
(br 101
(br 90
(br 84
(k 8 14 0x4953523e91d2497cac47e6a22323a48ff95d149193659c919dd273307791a260ef2341888cbd364983ec1525256405a31da283ba6293938919dc3b9324ad143bccc1de5e91a0c4765e971064ccf69b04ac3d0592a6280a9293b1954809265c47520f4d11a49ca64a2ecb127b111469792f9dc04255765151d9789baee47259592f5b480d743ec9444c3ec960b3da491d13d83cc447e3b4720e4f63e1f488a344c69658a7b1d3dcec98abe8795f1c5498893182cbc4f6624f63e5353d95a0b239ad441ae99d4d367fa4625c2b98c8392e98d4d271b20e25f3d8884dcbc478ee9328e5d962ff15f1c67b118e880cbc80a3c444ee83aec4bd3d808a2cf51d23a9588a4e4b3f)
(br 74
(k 8 12 0x46c8c4f6a226d1226d3a1c6471510ea389d9292307b4ed7d3b87c74545493492250c8d9189d11a4ee4f111114551b2392846aec23577471514384da1d620d3514953b3d22a8f927a3825d0e4be775128e4bd7e7a51c9d92c463b2b25e2773d495262748f26213a7d2451e4b9ec9391a0e25e91cf443cc44388da6d270716d0d2499f67a55c35cfa9891e7b4ec960a47cb108f9589751d2f8fa746c887588874e89d8389328c51d1c439332f8fd540bb43cbc51cf73b95887d1c0c69328f0e4bcee3f3d049d0e9d1771d2465e4ac914f449c768e47d334f4d99dc962335)
(k 7 12 0x9d92243e8a8d14346e7aff08f2575187a872329a50e822449ba98a9a869b9789b438aea9b2f949431c647151265190e0a392a7647351463e92b0af51d148da3e46a4e8e49c4392e47d4795a4ea309393d2ca3a4e8dcf67612f4349c4bd7c4ba4f3b0e2256970daa34691f4d89b24e4e879785da6c26cf69d28626e9b2f095a0d36877f851a5f5d2a24ecd61f1d)))
(br 130
(br 144
(k 6 9 0x23c8b12725287c1cfa9f24e8392745a24918b19a936af0da26c778e89f4744fa3b271dc4c53f073e86c9f64aa9044d25259694911b3ea5b075883ec955295)
(br 154
(k 8 15 0x552470927a48d2741cf67d12613d98a4e1e26247a4e4f0111ba6a22564991470f02aa6553278091515e3d9f662154412a63dcc491a0e2630723eae1dd073d9235793d41d767d091a12794a5551ec8f548919f50920e631557648ca3c6d5e6592a7c1274f60e7d5892306732a755e149155094ec9441c9f1953a27b2736c040ee9f13726e4a839ed3a41d627d54a142a69325e9b5888aaec4c526a92da8da5a54c4393f6724e7d9e89eaa27d0853ec6eaab18383e9231313b91e934eaa4a184d9535d544fa4c499ced0f287234eaee4a95)
(k 7 13 0x25eafc4d114c49e889cc69b0113d4ccd227aff133c4848cb8cbc873da890755e969f09b7fa0483aa24d89ec8c83cecabcbe967b3ec9443c9d949671c4237298389d4cd2311635abf2f899f67a25f131c444d294cd3a7d98869019a7e7a27c9b6c9f64a85123274918379f65f3d8982fa7b6c9f44ccf61a53149a744e92f29e7fa5f513ecf64a95)))
(br 138
(k 8 14 0x12324610f2f2acd47f88797a6c48f0e26e97bfd361ec918aa879aabc8b05da352795931262bb26247a4f019aa7c8e84ee635348c89c76a210f23a188723f4727651e231d043a3d1fa8887a1c8e561fe9b1434951a799094927a27c9998c748fc8e6a08b43936a8c44425234291f1d4c3a1c4ad07c3a1e35d4f56f22a8cee23352864591122d13211439d88724f3b8897122636a1e43552569d9fe48c51e6a8724e23e95a7448cf66b3b88d256295)
(k 8 16 0x123094c3ca1cbe4a8d07797a6c2a72f426aa0bb3d07f9969a9dcbd139283baa67b4aaa47f8a9328a926d2f92abc44d5122289abe4a939250ef2f25e9b2bda21264cc83226a6a4dae29699979271dcaa47e1288d546ba4e4d89398d299e86b3b9133ea14919511a4d71014468e6b9e891906ff4a53b97a27250c69d93b3ba55533f07f4f952988bb425a227c812261a49f4bd1311eb180aa50a13659cd74fabc47909a193ebb2866ba5e89aa64a2771f24b510bbaaa621069b2c6a2085afaa67aff14747d3d589763fcaaa3e7b54c452b2b16225da22760669dd848f4fac64e4ec9795e136b145a1c5894647a629f9589f4bc4ee373d0af2ee4b51848a1aec47d627d23e4bc4fa8d76d112327cc607b0fe47a4ec31f9da561e27d1f13b54895ced3f251474f4bb09ea8f61aa9ec4f533589769f9589da4c878fa562335))))
(br 104
(br 90
(br 154
(k 7 12 0x454930aa46a744688d4ec5c4ea548b8a9d46674b13a27652a32769b81072f287474393d9dabe5614671161b3ced4708d28ec2ac9572f8f91f94c0415763808a4967247313b9474ed238fd457612b232468b9376a88f8aa46c8d17929dd3b0f2868ea0e48e62147adcc4a4c7e7a29ea1a6d312631f9794f23b4310b3113b0727242c7d2a263430d69cc7c4a91a47d319ed44a1a7aaf275470b)
(br 138
(k 7 11 0x21c4a9a434cf42be56899018fc7447e765589d44d3d23e3bc761e21c957f897d747fa833d2525451b9da3e57c74e34323e4993e4ad1f11db9a633d536a21269f8d831a7c9347d3b270772e8af3884fd448514397abdfe47c8ed8c475493ba3f5111397a3e9d87a6c13b4999a4e519432144ea8c4dcbc9dcf6625055128224caf98a7b5313a9ed26270b)
(k 8 12 0x1d414ba4d763e0fa9dd25139ec2c1dd2210b4ed5cfa1dc85a2c3c28c41cbe1611f3ec3e8a12693c1e9a09d939530f094a6eb641a270b9ecc45493b47d1a0a546a8e524f423d52bb13645cee9d7f8a8c8c949573d13d27b4913d91c7ea2bb0a7a6e522467a4a692287238fa761e2ac8f2950f4bc954f446a8a4f6daa1ca6032504da755e1134fd4c43cbc9fa86958ef3b28e50c972a2a39d899cfd571f0d65188f1e8871acfa28a870d671a1813f2f359f43d956894dabc1f62649d5d8f91b2548fc9c4aa6c9249c9dcde4a938095350c2a6874ecf49bca49bcecb183ba7686a88b1aaecf1f879294ecaf4c44e62e1739cc5d262631757c4c5453f27e45ea339899130d26b15ea33895922f51117a89c42ad5d45ea2224ee26d27394ac7e171d)))
(br 82
(br 87
(k 7 11 0x12647d2f44d3b2523e44d3b1d11f44e3a1067511f3bcbd139284b60f1f08744ca38ec043a851c7d138e90196c54e35111392a3a449078f844a1c38a8c4ad1f43c960221c89a0c7725a2567fa263a718ad0c484a39489345d2113aa38a9434aca313b158488728d2b1472980cd428647a8e0e24d1d8f841c7431c56270b)
(k 8 12 0xda1ed1b1f20e8988d8fa4c0ee9f94a740eea327e02071a2877a5a8c255014bd47510ee4da2e3e47d3a28c59603370714bc4c84a020d90b40513b293b42e471f49c7446e7628c84a1d472132f45e3e24243d34ea4048992947851a3c48e768ba563e8d28e9da3627f3b8f91f84c752627c43d372f137134ec94a094796a768d91b5b54111f3ba193b049d1f3ba1c762a21c4a5272108593b8bcb54625a7120c8f4393b24d2d4ac560e1fc44974448fe7d26a9d1494392a23d571467b85a132d24625e9b4e89a917b3a8d2f96c5423d4649d092252a14643cd53f80c763e4ec449293fc7c3493641d3480926544b1e349fd150943e3f1d12f4d9269d22e91cb64aab))
(br 78
(br 142
(k 8 13 0x951373112b9a9614ac0495c244bd361f616a1a6e4c48a92b134de5a42ca192345e6b379d9dc264f64393642c8ba6c7e45ca1cec1ee768b94c31a2e43a552f3bc7c1f6264944ca4b6548e3e930d741936989265e47d0c680961859269512f4fe869992549a6e3eab12f48e1e44e1648d3e2272f48dae50c87cde762033744d2622c9326c125a5a5f3b24b293b8a5a269791f254690f277614967abb10b9ea4e3e892cf5274daae3ea912b48caba1841cac918bb3725e2e88fd848fa9b513cc955247c1ee5f2b495362573b2ac8f92b4bc8da567992aa497a6c23d0e1893b4bc9f95cd6021072f4dc979574314392a5e177253c8d69b7f93128e80c7c8ac4e16af)
(br 138
(k 7 12 0x3fd231064dd2323d469e92f2acd454d2b4047b24e5e8b92f7fa6c17d224191756d2f4f6622a70789c2c9190728624ecf13858a34f4832549792a552861229583c2e6a3fc7fa1f1714633a2e3b9fe47d0e49cbc89c2d36bb0af519ae1fd278f84f6630b0aa9895f2d24d0608398c2d1f24d2a42c8bcbc4aa1280cb49347d36ab)
(k 8 13 0x4d437a8f0907b98c2ca1a1642d362767b2864aa5e8726c7c8ba529d9432447b8f9352529aa873b8388ba5e8f9299ea3494a764ee3f358788ba772d20f292768bcc616772268f9358384ac7d1385a4c4bd1f84a1e4a53641d1307b2768bcc64a9a9319ec7c13b839549792f9dc264a44c97a1c899ae520aa5d246a0aae751b662775d883a26932269e90f41c4966313949dd3ea91064a8954c61642c4ac1d261ec8724c85a2449e6a12b0f9e9f4a192684a6e3eab25221d1e24698c7ca692f293b841cac28e5689ca4a1c7cc645c96a5f1f22e4b4ab24e5f294d889c9489ca443d0c4951f3c90f358393149498cf5fe4a497cc498cf451a0e4f4a398cd4839318988e47d13b28949327791cb616af)))
(br 74
(k 8 12 0x87a466b41c83cb493117839dc8f87747ea21fc3ca361222f1f22f1385a8c8f8a1c7c8fa4e167fa6ca487b21c43a3c92c1c839de7623a266467b0c64f4e28708ba8e127f8f9314d418f3b98cf45ed238fc761623a91c7c8ec4c24a8d4763f0941d26a9083a190f9293b4b60e28691dfca314647a1f3d8f90b2864f6171f3a8519371f0b3c763f0f25b074484d84dc76af1f1518fc249ac1d26ab12d8b86910f8ba46773191f26a859a4859dcf622e91a3c919239ac7d261a47711e89c7423e5689cf43f97344e1641d2b9acb53e13185cf443a2e8f91f49c744993e8ba172d4d892a6b3d127809233a8bb47851c2c6d83cec8393d4790b41d132d09aa8e2e21ea4d0d3591c7c4d90b8391d0e33549c9b8fa4d5715)
(br 85
(k 7 12 0x5463b1f1070713b1b47f47c3c3691f8e89b4c67b0b04dcbe624748f26c8ed0e3e1269b24e8f27a48c793e8934d92328d1f1f85834a3c9183a9a51e3ec7e1e48441c2c4cd1e419b42169aca54d909f60e91049a6c8f0fb0f8f841cb60e9925e23d462452f1e48b91ea38f8a597b9eacf1f87894a1e0e89)
(k 8 13 0x10712347a0f3b24c9190f89849cee0e770ee0fe89236a224a41a3612096cc491a4c7c224ef1385a8c8f88ba532d10e8bc7d1a245fe1032d1dc3ea4c96cc41e4e255c9927a938993d25a89a4c7e169b0ee4a5158b9079a88741e86455131252633d8ad0cea26d26243072529895b90a5e243299a9f44a51fab91fa3cf4126718f93f45e271d85849cd54322aff2264bd21ae8a9927138e88596c2d32af24a8e897c954d4744a5378e91b1f10e235373b92926f1d2351f3b8486d5349da3e8d838929e4a3c7c438a1947511e51e47447d44793bcee1e1dc83d248392f45d4384c7cfe146ada629b88dd36272909dc8e3a46c7c949294fc1d262531f4c494a626d20e8d091a4e3e2535989c749384fd228eca4e24869253c830ba7fd6e621ad3189cf616a9))))))
(br 74
(br 90
(k 8 14 0x12529e9e86b4bc8c22e54545ae9f64a4ed3f083359ec4426d27929278b8b4ada9bcf66b0527a4f66a26d353589e92f4dcfc9dcd63b0113347c3ed5426c9fa98e64ecab99cf62250d2726a4dd36809f493888cd5373d8293d50d2726c8d8a93b2142033555cc65492b9da3e1533f1524dcad3588cf49d8a94d50a44e23558eac45449e88d91cad178a91145c4da7b2b8ea246c87b25cee1069f22ea30690e6774f9564e1b32f20a8fc74454ee8fc5d369d)
(br 84
(k 7 11 0x13618d471709731c8c44549ae84392e5592f4dc467ab122247e129191a157a2c7d0743e7a9311f48d1726b571372b98a7412e639188d4990744c45d364bc7d334e883b64919f48f883c5d268d52c948b9352233f26a99c8d2647d132a28fc242145287cf56207143e3e932c455c9ac7d1313b3286f18d3babded2701528ab0ab93cd421e5e8b92e215570926292a468bc3d3b1d)
(br 88
(k 8 12 0x26b2d13689895a3ebe9f66b1125a8492d4ad5122649c7e235521e4ac4bd2e46d229b23e7f88cf43e93a2436d2752da49354b49aa87279e89ec9e2613d3fa4c1239ecd4f6972423da2e45c90a2e6f1fd269b9b8a1cec8993593cb49fa6a26c7f24a4c1fe7a54c63a6b2796a16030525a4284d50abac8c59d1a4cd1f9aa421364f98c91a3e57119e893a4295c44999264b49d4da4f17aa93d4b4274ab87c8c93c5c1372bae8a89fcafa6e7b11a4c5450d6793a7e2c327908b9d849b2771f9a93f26e4463f3522b2113e4da2a84cae7a49d3f48426e4f350c124f3744d2627e9098ba9a6f2750d0b0525a49a3f0913da9a3e89c46ab1d)
(k 8 14 0x1372526a92c1c4fd353d82d8c693ab89f8daaba26938ec0444d16475362227741c8ba6d271f202225071128ac5e5a8e9231b28aa464552d8ec868636501274454ea4ed3c4c62a55d154993b0711b47d3348d0620ad9a1cf66a2ae9320a2aa7480a3e4153b4f26a4d51d808415073531cf48aa1e8f818e431d80a242ba7a8a92d24c9d13ad59a87d4b623079390749c10b013646cd0ea75b21e93a4c4944b6435b24e0b2f11f4b449c95094e87515b42a74a9a5e9382cd436499a5e9392849cbe3f1123e26a43a152643d3b1d1074962a13a49c25118fc5d36ab))))
(br 68
(k 7 11 0x4d8ab2c64f050aec7e3a52b1c08f1d9395e08e58c9c9b4f88b1176d4b44ed3e24eab45c754b212a28f91fa292757507516522acb52866a8db5d22e9d8a897a6c4dc5cb684dd167d52c860a5448b274297518bb542947f26d3e26e8b216430596d245450755852537115a893aad16157072748da4f054fcf48b92726d3e22e83a1eab6a92b09b5595f174e91d23eaea4e4dc5d6b31)
(br 62
(k 8 12 0x43c975492722e94c1c4bd53114fad413f2121c8bc1c45c3d52a508747d527f2428290555882b1c8b48c9f52a4c26d02458af4cc7f157274f92922691c3c87c75529d12d93957928b1292499272bd16a59089354c2bd4b2146c4e885589454d56b2724f134f893a26929164f93b0512f8f935548774fad6522ac8fad49692da9a9449d3e27cee574811624e92f5aaa5373f04fd8562156b52c63f3509f5887726c9d98e2ad16472768da269f52c863b01042a1cab48d5208b42a4aa94d5094f88b22615e9b44d6215fa4a271113aab26a46abe0e9f6a893896c9c7f42ac4939019a9012755657a7e0a41501135a493349e0e8992741d2b6c93a23a94a5e939294bd1b3f24f3580a7c9a89aa9311406a224a5892f4d957114067e48d352229aa571d8daa56b3d)
(br 128
(k 8 14 0x27a58956851134969a4bc5d53e5aa515e5892d15e8b52c844d4da194389b4389372d42893838c9e6a6d06a9293538cb54a20c419549288323e4f354ea7c26d3da88579028d898774953d9389b1dc2f9173d1272aef620d3d24e774fd544fc944bd0624f2f4d9274eca5cbceea50ee9e9364f556b55489b156a32c44ce5e2c445a8e4ea99a8ab8ee51e3eb50879a91e44c4d8a949cbceea563893a762764cc9cee51d064bd7d22d1b4da96431d0a3a5f1f25e9d92f3baa426a8d578ee9f5a849e7e49e6a9f4e89da7f1d494476428b23a9691e44c8ec9c53e4f2f3bb1c243274d60a9290548499a7693cd4ca1273f24b3538a7d4b29)
(k 7 12 0x45c9b54ad423d522a63aa511a22e9b5ac5426c45e3ea5549fc469364fc83cec28e6b2922289ccc3ba269984dc3e3a46a95529315e4587f49c82cd53e44d0f21f1d54a743f88eaa52647d154150a23ad95a87f13f50db2b50fea525626d2b43d5243d05428a53f8999299faa48513391a2e4fa95271d04fa4d4b2d18e578a549a364a71)))))))))))
(br 88
(br 130
(br 128
(br 99
(br 147
(k 8 13 0x4790ec115a7903e9e49956a2c458bcd863a5687facd679e91d1fe476a69ab049aa7a569e4948f24ca2d965b4a9a6a9495a8e9679eb0494a3a4a67a569e6ae850b3d1435cd58210ab329d163167e2ae5322c990f24cdb4fa09ba14f24cd863a4e494cd4b9cfe7a931169f89c9e453e728b2524cdb4fa0ff45a7f395689fce67aa1165a594ba0a9e11ea50afaa6adacd1654d4285948de9f40ff6712a8bb08a721c8b2f2814d47235c1f516a7284b31425396681167353ca96721f46b967351fe1f4b3a98a123cb39fab4bc9455861623d133fa55332d)
(k 8 12 0x296931539695a8ea66a727a2b51d9facc568c5968b32a69315349b14a99fa6e8ac1c2554aa4a5225c8b0ca56a1c939782fe9a9ecbd531314e4a58a5244fc4c4b97e44d4e264478fa5b5692ca4a7225cad4fe265251353d4d3d9693d4b4aa93f3992d4f66622ca520626a7116243493cab50a0fb290ca1950735c4c8f1569f87d908b993f21b383e92a4cecf574fe26a74993d2933f27f5327eb5ccc17f49568b5d267b2f13f29c9f94e9fa48734ca732113f9689ccb57e116859eca5430b))
(br 154
(k 7 11 0xd72fc629455fd24a193ecb2a651862cdd265553d4dd6613acb4f89eafcc527e172918a614936583393343d3acb4f93d4a8bf4cc544a8a915f39629390ffb6b129496b1b552852da20eb3252812a4fa4a539a2a359613fa699696d4d7f2108b6584eb2cd74f8c14b4cb598b309d4f89f59b2c4a966bf4c8b331427676bf10a13f6d3e9676351a4e96b2d494b067acb54862df44a8fa17f6152cb67327)
(br 159
(k 8 14 0x8ea5a4e55a2268514e56a4e4e22d3608f44c7449cf49ea3a955485ae3b2727a9cc6c4f51a5682b6d7278e96d23a952b637652362ad454f64e1558e8a99ec9c9ec6c2a51729b2a148988b94a732d23a54894952931528513b5523a95272ad93ced66c10ab276879392d1ae8122ea626e6627448463a3c9d662bc59887b381bd2a44c749d45a14a98a7a766649d673b54afc26ea7498935792a21c9da5a4b54f5350c4e4ad53a4d162434d5493b4b44a521bd92120f29b2849d13b2a5a8b24f4724f3b9ca4d66c5)
(br 144
(k 8 13 0x2664996640a861167d13e224ce225171d938ff1b44bcfb4d14344c755224e8928b0707d8390a9329a42a0429d078d95ea92c2a78a2d4d47839454bd368b4689dd244d88b46893a7c9643c5b1026325a8d449327d08b4cc744592d25aa1a26929cd155acb12740840c9d1628f272a44a5426ba04a6a5a54a9442e8e0c68940ab449d3b8e95a42e5a95a993b24e9514793a15662cf53254b30ada78ab4ac2c9b196a9216524952cea72d99afc0913cd255a2762bc93488fa1ecaf52d269a29454d7f3b32c29d223ea4caf9c9474ec59e932d0aa56a721279dce52241cad277394ba4d662fca190f518af31896c1cdf0b14729ccba99467b12d25aa728ecba99462bccb1ce868724e124aece6c2535398389156a4d1609322ebb391252a09332e3629f3b3ed3552c5)
(k 8 15 0x14729d1a54c6d1d08d238b6af8972710a9c842c9e8a4e65ac128296b14878269128d275134748394f1b16d9491d2b4b5a368a2242351329968ad9cc9d8241c6f2964a494c1ca7afa3441c894f636a910a17d1a19c468cebe23456ac31341e9727659414b446983291634ec9528f5d8d8ad15b7d4b64f3962a4c9d93613a6f14296dac4b50ab08a1aad1e4e1394b68f1b27294c3c5691a15a939d9294e65a4a456d1494cb50b2760aac25b13658a31fe36902852742250a112854a95ac193856b05369f1534a49d8ce5b5031b50d965f8974cd292ce25e372d0a7277618d9394d93956a4d8a21f3d2753328f2f27aa78a693b4129b3d8394f1b14d8d8598b3a3a167a4cd2f1479ea153abf0faa6b155349)))))
(br 137
(br 139
(k 8 13 0x4dd272a3490fa0f6955d86723c889ec57672c7468c75564ea111d49a222a49f24c54b1c89a492713946aec445393f92763a4c9f50acc9682ce5b51a490912da8d2502918a548ca11235252da885452b2d46a4d762732d55d5560ab4545264a8adc255a2449787d2948948e5aada4849902d7149a6a4425f092cb4949ab68222c9b28c528c1d4646af2ba254be2542cb1ea228d1693084dcd335952657cdc21d5e529570b344d953349d9c1474b1075054b5196824ca12bcce6ba969a48c930d7b7a9446946165265455e7daede4508912ce50a969a284afaed54a88a3ae97314a9ba694b2a2a6dad2356d2672c5)
(br 159
(k 7 12 0x554a4a954b16196afd1d14a5258b410c5968235ae9524ea12722ab3993b15275309349ea210b31a3c872c6524a19ca2c539514f5ae5253d48a4d8b2317e4b435a858a48c9eb152618abf45cbc85936568a12733d6ba7c446aa524888a6aee925467b2f5f82baa6a4e829ea458aa91425691b9e9274b58a25ac149d3eb3)
(br 99
(br 145
(k 6 11 0x2a2cb4e465cf4a2a6e4e6c29eab4093abce537b996d4dd5aa7854cbd4f9eb149c9512a2cb9e93d244b98914de7b3962d740facb25e9ba16ada895225f3d126910ca9ece4a5ab58b49)
(k 8 13 0x9709f56d24b98ad5052f5712d23c8724d8b4b14162c9c5082b54a9721cbbab86293950a2e4e27ad755483a7b392cc9c9394b49cd464e650a899494c1e72273519e9f462a6e8e8d793a54468a59c97627a6f9b888cf65225a586a2d793a852624e9524ea10c6ad4fd4c5286ba6539508a8b2eaa29a9ba4cad53d8a0bf126d7a8aaa9511a9e95593a844f6a2ad12e4585f9fd0e4b4a8d346b8d74ba6f3d49b16a65450b04695351888d7498cb24cfb3d0fa4e46bcf51a85a8454526273532a6aa916a15fa9e116a132c26f39b2a4e7ac5ae8aaa7248a2c6baaa574459421f6fb3d1579ecb67256b14a7ac2586ba3167a58462aaf3996832cff450d75292b2d56d44a8aa6932f))
(k 7 13 0x4f8854490f4ab2ca8a665753d5365ebf2aab68fa9ea9a27b4d87b14949294b6be4752d468891294b6ca7f339293666e4a42935129253cf65a2233d94d7caf929469533715156c9d964b44752d9ea544f65aad608a741c2355d32e73290bcce6cb2714a939270aeafcdc9756cb58a2233d26d2d08da865252529968525294f6becb306a241d36296cb93d4d3eb3))))
(br 131
(br 86
(k 8 12 0x19610b4163c9d171972122e9e8ff26e9994355909f424f333050aa51555053d8d9551974526e65d064e13f279f8c1126c58b8315262fe5a234bf65db4b28633159632ed35590a2422a8dd4c455ff2165926484a291b18e4da8493909f491aaa642a737598a126e93a4e42127378b852a849f8958b8a53164293aa896cfe7b390791268b90a3628f2145c65c6e5a1971b4b4c745ea215721a188a89fa864214b3396b1c9993354e42bf858a124c99b2d3749)
(br 98
(k 7 12 0x4e54b49c9c468a55f44dd274d9ca2a4f6520894886725493cde1e29b279ca4d675327a35c49d54b39494712b0b0b3a6d5485a3642e5b619c88d9b47d54cd45484f55ea3aa44dd26b38d859cec2cecaaa83e922c7276b39c9ae9313d94a864f3f06399d26578b2d84af488d7b6850ce4a9a694796c84a393b6b87d2352d4495216196a54a694796cde7317)
(br 80
(k 8 13 0x8dce44e51a4d94d9390f25a952cd7e13750e5a955dc844e5472cd7e167215dcfc1272d2cd771721627e4e13f2728b2d4c893cb672c7085948bf8d93750e9a28c3ed45439690f45d3a31c536724e58ebf85887a2c65a7c5facd374904287f4ca5465a2e424cd2917f271aa9b5989c9511fd33274a58e1961bd8e6a9f42732763a969a0faa9ca5174ed54237512fc1aa7d276a22fd37494fd662929ccb49cc9c14f3f858b393ca58f3d)
(k 8 13 0x25293a9c8790a5d91b3c88594b2c94aa21af51236a6584879aea5d2442ca66a1fe9b4fc94cd5765facc04787a149390a88ad57e3fc4d50a9f65aa426696d262a32d33276b393b1c42c54b2d0a5a8d71664ce22bf32c10abf9088594df4fa35cbf32ca39691b2fc46b2c4d85fc3c6ac6d534926e7f95629c88afd524fcfe7a890cb9ca2a15f1b1fe49c9e7e2a424e4f3963818cfa8521e32e36a99a92751442c544cc8490c44549212a28aa6539b08411212a62232d3259b69f41833f197358d849cd64f3d11154a76aa1af1717e13e6bcd5971b1ae659772124224299c44b2548a90d3390bf85936216bf6c95321be9f4878cb35d2651d534ed66998a3854a166abf10f35e6a54b2e373d19699a2e1352a59685356369d0bf28ecb30885a151b9ecb69295))))
(k 8 13 0x13b1369a96b49272449361e48d26d26c509c8a5bcd756d6285291b1f58b5d11591a8eada4c84364a19195b4989ca4c56d26ad4688d578a5151a995e3f9822bc7f62a4d361972324649a1449d5451d8254c939eaab0915349cfa992de46e8e4ea5a46cbdc8e7b499a8a3d4c9f9962258b2325a26d7662a4e42950a8d8d1e2129c994b9a2a1fcca950a9ce4ca14756cda3ed4cfe2c33946a85264d462a7aa714e2349762d1c214cb5698a4eccb19642a54f61424aa5cde7f19607fa9b16e62c69db14628fa46a86c21e5293145854da4cec859ea4e4627a1ec6f3fc8c91a724e6c22a3394a93955491d854248e7a9393b1c90a6aa984acd460a6b53878854b493284a9a6c51ab656ea64553624ca146d7c254a354c969428da389d98ca49bcc7528569375307f56a3527514d62eb3))))
(br 133
(br 99
(br 143
(k 8 14 0x91053c063aa51399a89346535809424fd1350c4f687355fad490a8a50e7a51541404871aa428bf27ab93a9594c823d4b412fd0e59d3f55d4b31c4c4395d524429aa890971fce4c76325ea39aa214a5a0d0d239684e67f132c6ae9572ae89d8d439fa4f018eab451e4648c2b6466347851cbe4798d2e25d232468f4389c92fa292f9e856d153d3ac4c3ac8c5b49148ca64fc4b97f2f8988f2fc5fcbc9dd1e86631394ba4644ca0a5c48c8cbe25e2067313273435fa1d1611f4b2fc47a5c23c973a90e21d21a388f9d9cc9eac64a4116952fa1e724b68f233d822e734511721e724e64f2d4f445e964bc1c96a52a729680a3d26c5)
(br 137
(br 73
(k 6 11 0x2964b91d80a9c55c4b54e9a4a54d1ac8f398850b6a5b04a5d368a27e96a848b12d50897459ac45a52a729a5368b0127ea4917b993f45e96679c845c544fc9cd26fa45cf522c5)
(br 69
(k 7 13 0x94e053d3544393f1516d50517a28a290a53d66aa4a99929c47d64a1d051d5293f5154125f4d10aa6d543991291ab4978aad4e4e159a6afc56c8e7f3962891ab491ae73941daa4bc536a6536aa4fc9e2b2d14a8b92a54cb927327272569394a6da53d149f89197cf58a245732532341daa50ca689f246e2aac9e2b491ab11)
(k 8 12 0x2d91550ab46f0d5a5a5e45cde7f25a9792f17c8f56a1c5ca7c5384094a5b25c2b6af1d80880a149124640455574de15a244ad9fc8cc68f0ad3c852ab4acaaa83a5f3996a5c9c88125d235686f48cea1d45b48d1e8762812a9f4796c9748c2a896319095389ccb52ec5141565535265a54d49a8c55727310127d4e0812ab5996d2c9712740a3b015694b12d3189ccb4429d49137a3c4894108f2565b27409492732d27a56c9c56d06b2870de506b297628a8d641d49112c6347896d652ec5455726b)))
(br 128
(k 7 12 0x2aea1a9ca694d29b074994da48a6c1c94aba5ce9aa124e949194a54e4a687572daaed268a10f3549d2914e94d3412e6b99883a5cc6472664654d49a8612eb949e0e4cd43479cc4d572a995393ce65ac524e26450e8e23d0ab912a62c64a494e2841ce92a7a9c9c11ea511e5f9944fa9e434d0bf316a7419685fa872d8eab494a6a253354754e24f354741d5299a97f3d42942b5)
(k 8 13 0x7b5dd254a50d334ac548893f969224a56a27c49aa699a87558aa9c998526e73350d76b9142127a294b29133c8d665a2533b09a934893b127211439f8b99acb672c5156a4a66096558c68b4cd0a5344e53d4fd43ad8a1c5692a19082932739a6759127aa95b22c97a4d3499943ad8ab1573350e92a10a4a8640aace627b4914345ae4c68596ab44592e22d22455722868b29aaca5c564e60ab52686734ccbea10e699a155a2448aae4214c6ad13b18ca690ead0e64f4d29162973434791526ab50e642ab44288549899cb55a53672c512d56ae54e2b4b917262cb54911514d9ada4b9a48ad2e6774309dce58a12b3b12f9c977495a88156ccd7f19))))
(br 139
(k 8 13 0x49b14b912912da5ccc47a4c364934aab5761194fd145153e27d5b2d29256823d3f3313e27d2b2dac88fa0c55722534504aaecc32d0ac949a09848d96ab5824a42e65b392ab5329a22c466729546a4c4d49acb55306b37ced16a362c1c4792a4984852a5851ed911e4f88f254c2a9cb4b0a857625423d264fb055a5c94d2444b6a64b51a4fd7325d16119abadb452e2accb52b390470ea489bd16a362c4c08f8ea4d8211f6312a1028f44c4d7644c811262adbac1568ab29422e5b454d5725752d139a285cce65b13136204ce48a4c24475379452448b54a8d8b1f)
(br 84
(br 98
(k 8 13 0x60a1f29049d7f1f949ab550a7c06522770f8cd345f55d9492987d1442a9a9488584894c7c51c661f3d11b22e3e0d58fb76aa22c54d5f5da28a3a8aaf524a791f3ba691f51c53a36141a38df1f24d162474d57a448ca3f0f9ec8493843a8e93d1456522a3cf63e10f5320f339d851e8b4d10748a8f3d578406922034947ca68723e809ec515baa688fc8d229353cfc458c620f53117432c2aaa329ea9f339d91f23e9723f4726727a4883a022ed347d07d48cf55e094c06935323e8096a9316a5269f3314f8c8918fc8d4e23283a1449e0225e334920f3b12345c7d4735)
(k 8 11 0x2245466a9fa3c3f87b27a934794d4a5216c88913f449076ca3c479b29b43aecaca9a9492a47c8fa1d27a293d4a447c7424e3f451234750e959f89488f49c1c55c7e6ac127e9ea9209143a53354fe3e8384d6021b48ea552623b232529fa6a938fb7582a714f908979a83ed4c4f69f3350cd9a49354f431d0c9fc4e3e26a9ec7c49d29aa96753cc75350c8ca52449352264e4bcce7628a9e9754d2765363294cfc4f52e41d01a99012224467b199993d27b29a1cd56a2324aa029712752a24a1a264ee024ed1f2452a9384ce33115393d12e53c65019aad63abf))
(br 79
(k 7 9 0x26c8c9339687551499c54998a34cd5b2d909292672d2965292b215dc1c8e93b2b614a8f8988583cb55a49d072223585b22323479cc4752a5165b1311341c4aa9cd629d0747a4dba1499e9634cc938ca6c44527a7837a4e0e8f126444939e88f27aa6a4e0283a9e6ac1)
(br 144
(br 74
(k 8 12 0x10e4d8a1b763e21e264fc8895b2d4560e44c96a1d470a4cb4d24992d4f55b076aaecaea8a44e3e9d8a9aab4fac8365199dd866a4f53344e2254c556228996949031a2ef62bd130726a44a67192b3138a93b1130112d25a6322d122052d29e7f138eafc449024e68e5752dac919277399a88fa5a47d167512224649a2c918ca1d4e12f1348c9191687048c1e8621d078983ac1d3641c4bc4cd66308d4f67280a4d5ec5)
(br 64
(k 8 13 0xa69f447d134b95b5160f39145a784592f45898a2ce5270151ca3a029c9131ac99a267b20257d499ca4e9a08b8c92cea52450ce4286b23747db4c64398dd2b4a68c9e50e29a9a87d2965a2368b0128a8fce48fc3e52a728e9c947524c614f62a8b3b5252d12d3169263808a38a78cd3c44a3e4e4ad8c98e86135a7c0456c6666534dd2944e68a6ea2a8e9ec0a4cfd4fa6c0539629152728718d5a8b89afc8988f2257ea389b404898c6bf4395f52c5292d56afc4793656b560ebb)
(k 8 13 0x9712d56c1ca297b53eaa444913e92741c9729e9b318879225566aa3d3e864448fa22970872aaba8fa462614196a3a45539acd0c96a3aa28a147d4f4e6b31312d516024b496c7d07a1d1d5abf20e20287a3a6a26cc618c3191f5b52f4f4e6864b443a4f1f23ea7a73591459c9226f8991311b2913d8987348e5a7512d808e625b0127f3989a467b13980a861aaac92ca5898a4c6496c4e4647c3da84405153ca14e68717357e7225d3d948dd2846ea0e8c9e50e9353889a3e1bd1f270a39be3e96c1c498afa47133da9c8fa86574ad8993687518a716fa2c7d1316fa2c1ca2abaa6a7a47c5352d3cc4eaaa39d4ada3251d073e89ec7d1310f1946a444ba8e438a726d1a29d4721cfa1d47d1368ca368a96c055ec5)))
(k 8 14 0x13b56487834afece2458b4903647343d0d7621d4f629722ecc52e5361fc8b11da1a3c21e614f62a8eaac2d66627691a1a1ca7863a1a66975f849a1ec104f6970f2449ca1e236e34343b1496896cfe66bf53c6448c7b10e4ca4d8251c9186324cca870349b31924d0e8f5d88725c4e63a530875aa6c3196ab4831c667b435f97219d43126af13d398f649a9c2fc879c88d49cb93acb58b1f01a57f4917e991325c9d68e15529e67be8469734324e5ac59c857b1442aa62151199afd22232969a4a5956932e44465a8a915a1afd77070734391f49842ccc429cc7b1094650747d0e4ca4d4e4753d2e4b3d4c5aa3a93a9296ccd7e49c96d4c49d263a88b122594250ea7046d0cc649abd8b01))))))
(br 136
(br 90
(br 74
(br 154
(k 8 12 0x26d392642fd9128e5fd84c64ccd94e5772b139267231f2ba4c9b29c89919763099a3d4e562a60f5517e659524ec630c6bf1174d89dac72b6b9638faecb1a660bb43b2cd207343b2d22496e91f122cb4ed2495882106a2256adb5c57cc64ad1f9db2c31a76bfb0846ea699b5c6b8bf35c9a5d8cb31a44236634cdae46ca891e8d9572a07a3db2d2249a489dd84d919649d244cd7e65cac99c1d533d11d2edba048a7b4953d5b5863eaaced962728eced7f19)
(k 8 13 0xb3967afa462468bc7d67accad3d02da1c9903ecbea3550f64f95344d0f3d95a2e9b13b95a2e4daa647e272702757f2b31897cad3646c54236262669cd44bf8c825ea9aac4c4688954cf45548d264a92f2aa9533b6597f199f9271fe4695593a240e644cf72f48ea299c642a32f5faa4449526088ca1c43c8d47658af91257d528ccbd7e6305fc9d1232cbf5563211ecb54cec5f9ae54e4e44d5223caa9519da1d272fe3249c8aa669b6ea66571d))
(k 8 16 0x8f11f355d86ba0e8f22556dd0ab9ff5924489c7435eb248c5c9fa932711d8c8919ecd5ba52499927351fe9acf48bc4c304f616d1343cac9a932488cb194d84ee6b1915514ca44ad3608f9fa56d98caec26b3d9493313f99c753d8cb5cfa24e293334db5d4241d271338e89313d5654fa8c8c4f647336ec6430666899331f536266dd3fd238ccac9e9338ccd54e9f12244c26b1d9db2d1e5354e014f51bc8bfb3a56810cb29cca25f51aad763b1909729d1d8ccf51211283d252750b1c1228f1363fd3b47c759623b235388ea76bf2322fc8d29e562665cea349149979fecb12f99afe6b3d3e84fc6f0df07a2cf44ceba4ee5632caeccc899135f89ddcd7f55597519f93f14f2b27f13053b2e7f199ec7512a9))
(br 142
(br 140
(k 7 14 0x27c4fa0417775a5a769524614ecb2ed3e4acb365453a771f4cd3d24e1229f53b2ca892221eaebb0b340afd2b3f13d166bb2feae59d2ba5cd4a897629c5391e9f09fabaee7e47cbb9a93b4d44d9773f2a229e6695a6a9f1232fa262573b478ab53b1dae09318d3f5f2ac47ca8a4f3f4adbb3b59b5411eaaa3f2b2aa8fcd4aa91f15fa8967559fc9d9615d2a67e4d6672f11f9aaad7e9d)
(k 8 14 0x1272cc4fccc4d57715176458bb4f8d74ce82266caa56a28922a27cb39a8b35d92f5fb6448c89a3a7e14e4dcd5820c126d3f35599351d516304bf4fd2a9914e5d97e13665a7c34932956b865a7cffb3899aa263534993fd675914a26d2f99895a7e95a8c4c2fd5655c5faa2abce45fa652a11b73156b39f84cd444cd645467691a2cb395c7ca99662a551277156592f22d954ec8aa64458bb4fb64a3a2b596e93b2acb31664ed26d713acb2764a966dd8f89f0264a99fcbea29589d545986ca6a4ad52cb0cb8fa26bf4e8544a795a26a944891aa45b5512a35facc54ac87f59c692a53acb2469da7e9a89d6589fa6a9d5fc7c21545549662a53b134a915354952aa5444da7cb30d295accac599754e52a2fd1643d362ed1b211664e5594aa4246d2b09f95b5ef6226a21129546cfc2ed3e59cd5bb3d))
(br 138
(br 158
(k 8 14 0x954b4919538393b2b1ae5d92a458d722cbf12d4aaee564ad66dd08fa558e24665a7caf8cb2cd539da5e2bed717244b2e46952465fa7657512668f84fccd1f9085dd7c4b87baf90e458874fcbe569b19624648e7657b5c25f5f3d8b9aca121edb2bb28e97923546764edb244b2d2a2accb0b92259695908cb599234bc59cec44b2c439564aea31f12b9d9570763a345f8bb4f8795989d9769f0bb348bf48ace920798797e6ad24fa2fc2bc756ba7cb30b38797e9d5c92f21c6a491c0cec0b347cdb61348af48aec51ec24ad6148afc4e8bb35d1a32cbf1aeafcbc83a7cc61ae4ee64ea1b31f55ae42bed72fca9b2e570905cd965fd1cff4382c68f2eeee61d73b5dd4b5ae76d9d8b9256c713b95afebe2ec87afcc755d252b35)
(br 149
(br 164
(k 7 12 0x3e9094ab5c5fb744a82fccbaea54fa22c9f173236e90f48cbf4ed44a9851a7cb39d84f9f44e922b35d97e2fc9dabebb2be6388b173c1ced9610f3b5fdb44ec9da1d969d4a8a68d79da7c63c5d73351725f827e76cb2fcf221c9f2e4bf57d17aa843afcd507d5ca94af9539da2e95b68c713e6397eb9a68b9aa623c4aa1c9f9db2c23d2abf4ec9c529424a90f6e97254d3e9b)
(br 170
(k 6 9 0x9da54ae93b4ab5c27d66a7b749693a2fc43b2e7627c27ebb3b5984eb2d47510cb43abe31e2e2769a14a4eae4638895f9961969f59aa6959dc9c27e5e9b)
(k 8 15 0x2bb3b22e276d79193bbecb45f99618d175d8cb14753d7556646d74b40fed7c19f6775123e1769db5e2e1f53f3515f16625d473b4f84493eb34ce2e5448d918c7166d725c3dcec35cda18cfa9f8397ea52465fa742350e21c9b318a11598fa8e8708fd1ea323459664a52f166a98a32ce7697cd44caa651e772726d3e5652d09fb6cd4565514d41eebe91a2e7f4fb5d720891cea6874bd7e2855353c2ce528d26c256761129511259a368f51047cf6d94a93e13e9dc5d665ccd576dd0a3d464654507af9355749acb62e25e51e46cb4c95f0fa91d34a3923a8c5c59947318978bc1c5762f1f529232fd3a2342ce8e1176ba7c8bacd725f98c8b9960a3b3d1d1626b17599e49190e8b9174f91759aedba32cd527441d8e5fa9499a3c4faed4361)))
(br 143
(k 7 11 0x294dd0f2a4c844cdbabf1965fa2c2a28d26d762ad3b4cc879162bd76939084cd7e5db649914f9d97e29e5fcecab5dd2455ac627666b99aa541f52a469b213a3fced7e0df4708941e76bb499352a28d36499aae2948d374debb8bacc25e95aa8b949cda48c6ba8f1711251cbb4ad851ac7)
(k 8 13 0xa3c5d2716796ccca2c84999335d9672ce8f351679da6635e4e54caca8e99c5d2a4ce4251c2fe76bb9aa949d10fa39ae4cd725d95b2eca397e994a9414d42ad26bb8b941135a3a835b17628d334fd3e42dd24e9089f1aea3c5e6a2ac992664cd6d939f435e6abea352d4a9174e93332cbb1764ca5496a6a5dc5ca3a67216e88bcb44eccd4361049e83216e92d277274ad545d97212e852ec9aa4ec7276cb4a85f972a517e197352c93b17ebb51ca55ca54fa5049b1572745c0fb3b659768b84ced73b156bf0ab49a66bb4acd5ba49c6389f2fcfab9a681e494bfd660b39dcd61ecb15659afd3b49))))
(br 106
(br 99
(k 8 11 0x59c89a134928a51e935512b9a947aaa548f83fa24a1aa9131fcaa8fe9536d742267f509331b5358ccb491a7644c2a86fa29347f08512f452daa29769319448872ac34a4c899fd2a0e643912154f242d2496895499fd433d091aae329a919968a4a2493a4719368ab2572d25b3d83a9c6ba8a2268fd1495a3f354a9350b29c977458c86d4ac8bc4eba257510fea122e5da5694aa319969471573b4ac3592b4bc1c9d9ff1944e7ab3)
(br 93
(k 8 13 0x9fcf41be5689889d15193694554d2b4fe7a89226378a29f6328122648d2b44e922a49acfe7a4d556952264acd61559aa0e899acfa2b33d45c9993353e333547889c1c8715b41d192bb2b3ac5d3611795a6c14b9dc5e928c9194d91747cd422e9b359354851747cb502267494e44d4d614f9ac7cc71912f438999d62e9b0cea884719d2d2c85b449fd2add22622e7f47c4dcadba1174dcac47d132da54368fa25313a2a269211231d7c26d354fca46ecee7a3fc6b8d74fd2babcec448dd4a8694e85b51416cd7553ec5e32b3)
(k 8 13 0x4b439cad4747c4aeba2564ad3626cdb5d4482ca54fb490fa96c6444897a6d2a5241d626892569aa553f3d11645c8c936af4a8565ae5b512035cccda894d9049e9351133d4d93d24e2067735479553edd12a4653e13f3d3284fcd445891cfd294fcadba21c39a7c99aae0ea722e53c999375d8984f98c94a6e5651c8ba0f2b09dd762f1f44c1f656ddaa8554fa8922e4a55135cddaa9099acac9d8a98b9571f09ba2c4e924ad3512b96d649d9568b855ccd299a9f44ee668fa6a3e95535e5b458c95f4a5471ba3ccec87aac89b0225519ac913a2a7e7ab3)))
(br 74
(br 95
(k 6 9 0x41c6592744cac5da4e256bb49ea647d2720e5567a93d4c46e72a3a43333dcec9ea3e49e424e55313b334653d1664ee671f9aaac545351359eaa2739591f486664f6272f)
(br 93
(k 8 13 0x15b9c933aecac339833d095b65393a9432d06b9ec6c8ce51cb66307365a1e5751242486264842bf2f4ecf61ee8e2250f51958a3abe7b2b2875d4b34867a8d1138392621e89c852b2572f43a2e9b15195aae2727543e2e2ae59cfe7a1d5394ec9da2eabcfc9dcae5b190a8dd4592768bd86561a4918f8a8a665992f4eeab2b47ed229e156934ce0e21f174ec9d96c3ea3656599c9334f44f963439338b821cfa52d46772b21e55c7e9245c978879dc7e3335)
(br 96
(k 8 12 0xa398eeb2b0aed46aab48a3d7ca3a3eaa895d1d5547e6a872aa5991b3bb69049ca924cd758c8594665a1667a13f1928e632aaae9fc576924920d648993944e7a28e874eeaa59c632cf5f11f4cf633b1244cd3f190c624e77399a88b9178f84fcec639ecd445e664921f190c68ba272a4ad3d2aa4527a49ac9549aa1e4ac1fe575509343843cacc73522e41cc64ecb329e4e26a5b1bcff391235392b57c64b22eb19544a8d5418e568ccd495a0e8ccb5327d)
(k 8 15 0x22691c649993d8ca4e9112d93a7451e4e51d264c91923676b311f54547319514ce26302acd467e276225192aab23ed472a2331f11f35d5343acf5151ca88b38ccfeea2cd1310e27f2f6ba6c44a367a6043feb2a3a779524e9e9479fdd65a2b33d28e97d4451ea6598f62453e2275143c9c899fea9a5e9baacac41c83d1ca4912a9cf6be51c91a562262648cf4a3a7a8d1169b28f274392b4f5279dc8483aa62bc49d1e5e20f512574716195947a4a333daf8d90daafce5193a93324c999275991c8d13e275266309ed4cc646a32759d93d4ac1649122cdf1f20e545479589ed54a75312b554d7a99cc8f847cb27f9c9ae93438579f53335))))
(br 69
(k 8 13 0x8dae87948c8d0f29b90a9441e568b90726e427514e479175986d554b3958599b63e2a6399567b3524e44c9b2a7279595326ca3c9e4249d2327b1323e4f5532c6a99b2ff2a7470fa4dd76ab2b3a88f893599044a6568f9f4a38a751d194f5661f4b3a98d439967129959f6a627a9f499541235551d4e3e8a34f9d66acb141318890fea72b23e8ff559587d23e2e0c24688b6d0b33f9366912643a2e54c8bacc6a3a9f66ac110e908870a9aad4d93c84ea272ab28e9e839a1e57532ce6abf)
(br 64
(k 7 11 0x3fd172529f9829f044a6e565663222f192332ba692156547232acd6e5a44c8c98317b29d4509122cd1a22e43cad074d92f2cd7ea50b243c94b5c51e6649b04bb4f84d8fac18b851d961e5765927655acc60c5e3e1335da6c60929305feb31363c89b21e52609769f958399364ed3347aec3fcd23e96d304ab3fc6a32acc26c8f998b34a533658b35da7e3335)
(br 89
(k 8 12 0x2332d07f5ca322275f4a4afcfe7a6d22e57e7a8f8b98cd742753e2751e1fd2653463489825fd248d8bb55e2e2eeb609f87d3e524e4d7304bb46e665cc56e333b07d5f94f2fe8e1f48d9daac4e4d78c97623583178f94714ec112225db25d84e9378160c5c31a9a3062e948bb0fe4dae4f22ec3cd1c3c93b33488cb3ea7e5643cbb07f489949da42949470c75f4a53b95a7cff2ae7b350ff45cfe4681fc8dafa6b175d97e1372112bafd749f24e2645e3ea5)
(k 8 15 0x59555256a32564b64648d2b9ea6628d33939490ca3a9eea27f0eb1903fc9ea22ae668c83fd448bcce564cd2b9ecd424e4d9d6421464dc865a0a8c8c7d3a8a752eaa7f0a34ccd653cd4aaa6e5613f6b94e4d93347cd6322663c93a22cd67ad903fcacfa41d364d51ebb13348a4e2852d27a5dd745452b4f6461b527b2cfcea0bb4dd4c932a69595f9eaa31322649c4bd5344d375d959d6aa51c56d514a4faa327690a529327252e8f3325251c7f2eea22ed3625e9bb18a9d1d2725a24f53a89fd462bb5351e672b26647c6495a926b929aacf66acb093a3c576b244e4f3f25a9eabb2b3a8932568bc4c4d92726cda7927444e4e75aa93324c107a4d54f29b2a64acd799926a72664ce329ea3e6ac1)))))))))
(br 127
(br 140
(br 89
(br 98
(k 8 15 0x4ba42794249ba572d0854f5233f27a96d6419a1e43ea24b4b60fe9e8d4d223c971bd0a237272cea8cdd2625a8dc84a1a5755048a4d4e4d4adbeaa33f1fd7c5192e16d2225d012452612f0112e4895b3d20256cb4a24dc5192e4892d80c86d643c2430f9e95a21d6c40a929095a1a5224b656571432435b80a566f0814de0256a4d1e25a2e4cb9ecd4a8a4c5252b56a7b5baa92d15a9aaab5b5467f3b26e236764dd5a4884ae8add0aca4e8aad576b628a96caea31712750efa56d434dcbe24e9bd253f9d93b1579ed8d352b7178789ea15224dc6eabb494ee5729)
(k 8 13 0x49d374a41fe6f3524e9b8bb9aa424ca542d69bc867655d3757c9bd9424f3f9ed665aad2562a33f4ad324d672206ae4ad3f9393b544a8d649d9229c95b3d9bb749b89ca9e7e49d3795c744a9379a88d54450d57acca68a2b3294b49ba2f3b2d894cd49fa2e9bd1526127454b55a085b58cba1cfd2b0854eca44e8934ad463ac1091a1a764ec93a2a50d3b9ecb44fd0a9ec755ac709512d4f6763fcdc9ba4d7624dbad5))
(br 161
(k 8 11 0xc51968d09dabd8a15743cfd973d19632d8ab90d956a4e252a749d825c8476a246a9d67032ea31d53c9d2b2b26a49cc1a296a5153562853b2c46a7b358e846a9d27958cb0a88a79ecfd971d08d53cae46276c532c9aa8a40442a776762d2449d9657494d158b2b51aa45252d4ec976295a5c91502d9ac7f39a1d9625aad292971152772d56a2e0e2b48b5440fcb64323a454218febe2d652331972312d568b580aad4ec7)
(br 81
(k 6 8 0x48443a7696847aab1d95896ab4dd5ca2c2e51e4ad3512b939fd969f28a9593b9a823e56cb5a9aa2563ed14425452eac35d10a48cf58aa9)
(br 73
(k 8 12 0x9aa724fb045aa849f93f5788548b1445d764fab4c9a361294fc1c62c5eb69b0aca6ac523a30557639f84f66b3fa589cab2949573f242548a15458e4fd2e0e296c730460b74214ad9fb16b6a708eaa48b6089162894aa42a5822a4912b58b3f5389fa2ead5dcdc4ecc511e1274ee03454f58aa9a486e9298ea7c9ba8a9e84a9ac53aae8f8eaa67e24443eba43e7aa92549ba7e4a93e8f062a167b559a959297450916393d9fb14a289f47c5642cb)
(k 8 12 0x31656a725c4ad1e3049953899285767b062a6b3f4ad4e4fd2b5da1cab11a1d460a028795a2e21cbb32e42811764048560a7c50aa2558454b55db2e765653556c62d4656c713e2be6e4389f0ad4f49c933519fc76f22b58a15b2124262d1490cf542314a88a8a1d8a50b2e5653cc52e4a8929959164fc9fab9494864e1532b22c9f11b2d1e284ad142b513d4f84fcd53f4796a4a582dd063cf50a575299588156b1462ae54f23)))))
(br 149
(br 110
(k 8 13 0x2a651b2ca2813655204f2a79a8b3515825258b0f27b1b13ea19463224facd338b8cb1967f0a7a9a6c554a3cd59662a54255968114759ebe18a5cd1e2e4cace372d28a9c8b39ba462ce3614628f12a9276b3629355550f48c9a8a728662dfe8a48d97494ecaf60ca454454ca922e8691abd8228c2893e7d2be548d950493e8f0227aa8a9e7e51e5343159289329493eb308b51a8659a7a4b569366a294d55971d)
(k 8 14 0xac93b23741908a18a751aa48dace524a42cca994c268a2bea7544a1aba8dcf44895259a1e51e37299ab1457e360a3cd52a59c6d8b2d2a2112a908f5491243a5427cb32a50a152854aa767a27c5b51a54e4ea1d1c6c84aa35133d56c742b6424845695e51e422436d94b168a0b3d7c872cf41284af90851aa4b394b167a13d20972c509ddb53d62ca66a27b2726ca713e2cc8d50e8e0c1d6676b324ea350e7a26d4399ab42050909ba85022852b59398b31828dd44556b28dd1d9632cc7204aa9aa9544b165b071968da864d91b93a822b44d91ac12bca28a92b2549324fcd49a9022cd52854eb2e3a43c23ca35495f1d5a851aa4b315240a77270a7599614693baec3c146a9276b38489527694ace1e4a457d6643452825ca428dcb58b01))
(br 128
(br 99
(k 7 11 0x4a47d0a93ea7ab59a8b94a4a0ab65b2715d15a338ad9fd144cefea99732d62c844d6669793d0b0a4ccb2cea72d2a656ca9dad2a41d5b52a2e4e12e9911699d7c93aae871510e1f5265693f0a5d86a69fd9d4e0ab93ab4a55993f4b4568ad42acc56b2e871d)
(k 8 12 0x12713b4a52643c9da52934ecd44ee4e87a5a8e93e29345475032127657d3b27653b0846d85399e8792652704fc9d0f4b6767f5691d0ad93856c9ea64cc544ca5a8ea144f63b354eacc4d65e93a36143a2cfd35135a1a763a4756308f49cfd6aa9166514b34fe5211b56ace5a49c992d35f0b5c9c59aa66e2b4a9a1cfe3a09b5992f49c3c4fad42be55d6566566c22a737156a9d0d371d9ab0421ea610b454d52653d491cd3327e935395e10f152932716a49abc57c852a4a443c5b4a7d7612a39493328d0f9387d57643350a35253f9493f938a9a4d5d90d155225a87c9d21236969454d52d9090f46caea5b2128d7c50e8e46d474b896c6c96c86c24fcaca4f3583959505452132d56cecaaa8a9f849e675550e6a1832d4dca566c5))
(br 131
(k 8 16 0x1454d40b3aab166a2b5359ec6c628a323462dd66e99827a919d8a0a462ec50aad4c9993b2d6632c628b39ea442cd960af5ca54b362d1c4a972bb9a8b6a7b495441435f5694a2b6aa8b0b35dcd53363c5427cbb9a88d315354cd43638a1b1c156a0a86a4c54a1cf58ead4e46393b4993b599469f938ab28e9c9664fcd63615a599765c9467f26c638b94dd5a8d0b328d5ac58bcb45093d5a84fab2c16e89715259d1c4ed1b598b39fa458b2908d6389924e87658a0ae4c752851ae49bb2c46859a2e4ec714b6598e27b6d468cb4dcb55a0eb3d2b44d92d59aedaa25c950cb2362ceca932be7a912364a851aa449ace7a23585172952ce5b4722a4fe8a4ce5a18e50cf452cb4234a396d64f231c8144ab58b21)
(k 7 12 0x13262c551d048a9e56cec9909b4ca77678a929252cb8eacc9a8cb15fa3cd4a2aca99a533f8eaa4498934d84b5499cd7d352e4c559c5c438c5356b224443a76cba48cb11d55597354f8afa8657e7ecb4a5521358e8a98a99fc76be24f494b67694b2c9da5248b15673d)))))
(br 132
(br 98
(k 8 13 0x1af2912b4388fab35794d1c59946b58b3a38a342c5c94a2e35d1f959232327651e925152f25735639664ad1b4a4a99ae4553548c5c23ec794a2f23b69f48f889a568fc5d2a18f3b2768fc5eaa25e26ca38bb5c8bcae924ec48e2693292598a34bcbf9471722f6d25e8ba7749a289bced17aac7cda4ac2468b579271311e4396645d23bf9471f3ed744e54759a5e918b306359c7e7649ab44ae464ed1e4990ebf849c4c43caea654ca0a8ead24d660ad52c5c56c8d2f0618ba6b0722e26e5f19458a52cd231163192b37895a5ca74398425f5b89d4d2b2d)
(k 7 11 0x1474dca3a2f1f09d4b66b0744c5d87f2a459ebea8c5c96cbdae4b60e5454748d2f2daa9cd491a9ca8a6ab34ad2427ea98ea2a22f374d94928b1f27c2475149a3ec73e92f0811b68b232aa17ea31d4485449fc7d8f2353817c818f88e93b1fa8c5c4f92a9bced671913647e3245d6628696a265b24d2a47c5463e7f25a4bd238fc658ead))
(br 135
(k 8 14 0x97c649f09f6e8fa1268caa54f3545c1178ca05ba24c8109da049f9aa2edd4786e9238fcad124f49ab749d4a9190fe4ad178ca055a26e2bf3d486524f435e7a8ccdd079aa4c8cc5d66bb117448d728f574ec2a52a16b596ecd67a12344cad352be95a6b3d9492f08559c5c4dca794821d3b4ad667b358cb0449890a4d024a89493d54c54ca66a935392b225190d27913b8c849943234ae268b5193b0899ba0e51e7b53252a991941d1f22aabcde773513b8cc5d66c5)
(br 154
(k 7 13 0xbb4848122c90a7c57a5a54d269b182a72924f9160a3aac9f52e929bacc2cc9f94a9e7a7d1678b8c718e7d2ce7620440b5c49a92409f49b26e49acd7637427add49a3c9b126b312946d26a74fc64ac951939691533d31e4245ca1cecaf23e932cc4ee7a9f8ca543989e9ba4ac85ae0a932a962a52e930c71f53d94a44a990f2b9da2e29a9eaa4998f64991659ca68ec5)
(k 8 16 0xb34cc5b6674506ca7c4bd56669b9bc5993b47dba2855aa6a0416737a8937204a54d98b150de2ecad408b3628ad13eb3102c11664a919609fcc530cb42854aaa87d167458c94d548a1142a4d344098b2d639450fe4dcb4a54cc4a9528cacd77211ae25c35628d759852656b32ac50a7ebe5549f16690ccea60a163966ab166285564ba7c31c99aa65546dae48891558b3142dd4f9bc4cd520a159abed72ec918b8d72cd562ccdd4f976d6152dd28450a7c599ba628c750ceeb225ac5374a11429f18e548a9438dd4fced4a2b689c9d212c73f2662ee7e9093f46ebeab28a6b98e1349b93e7d2753d59859aae7f3b18a6ea9a31cb3aa92e22a3ea9a9eb152244cdd1ba242ddc7d7c974fd4d261baa291f9ea2444937598b354c6ec5d827f27629cf64992d2bd1654d1759b168f29))))))))
(br 85
(br 127
(br 96
(k 8 16 0x4ea7c25a7126e7e9aa9c4ce7ead08556d4b93aba0a74daa333049c9d4e24d36c72669384690a9fa38216ca8ec9c8d4990713f274e86913a969c54eb308d27566a99f88d11a9312d93a74a79ac040b254cfd358081fe6b01468829529b41d4a10583a0285569e48ca164fcd114ce627d1724a375528b85345a4c2a456d667e1424fd5b054fcce0e1a492a84af13619aa447602c7a1a1c9aa4a4058e53e6649c8724ea908eab53180b1e872f)
(br 99
(k 8 14 0x13d4744a897a669380a3a24c4851a97a864aa50a4ca446a1711508b35492d26626b152ce934ceb64055521421602aad249ecb6869b978852844e666a193344536419d4838858ea2289093cb51152899a7b1150a9c2664f598552354e1f60e934a92d0898594c8343b7426e5e43883d352508aa6e5e43b75422548742ab44760283aae41c80ca51933880d44416626712a5453f4ce7ab31054aa9c5947d8288d4152b074994f29c4fe7ab3888ad12244ace76b5)
(k 8 17 0x4ce7ea704be6b119e88f25aa54fc9382868d47936958acd60245c23c11e41ad52b4346cd40a347cd56b118cae429e6a254a74753a283254755a2bca1a4e8f15e9b24e9e823e3a23e6b3f8ca624988315285a4c24d1749e6b4b838544af2190b544af419514d93c59d2780a162ae55e168311aa78c853c050b11a85c651e29d399884f51f1d42d5f3fa1a1c9889da1850cc61074341cba9ca4a29e4e810fa1078ca4cd9479194ee868d9aa5410301b3a8e24d3325d4f12a4b90e57d0d372f5a92f25497b7411e29e87193766a41e768d0958aa649da6a4ee0e20f3b92a95724044494227e9aa351d938ad3ccf449907101a693b29d3346a832552c8566d1)))
(br 130
(br 96
(br 128
(br 154
(k 6 10 0x21b2d4ec9d15e96a142344e68f53939392b30f038a4d1a1fd0a4ec9e7613a42c9e5ab324a4a65aa7)
(br 99
(k 6 11 0x5b4db534ce4ea513610614ea6a726c3face4e0b39fca5258392521a5667b2750a140ff27429075090b07142c9d4e93049cdaa14354a21a994a50b2d)
(k 8 14 0x594b2a5b6d29c9da864ee7a29e721275192c1c9296d51ca794c3c5691a51547b9898a8a5694723444aa63b65428ad274516da8d50894a729313a24d5942e644eaa67649494db4a796c9cb295b0a58994c569a1a14516b64b4a1a1a36cb6b099d6d4359845a9415a8745a4d4353896a9452dcd7f539382732da9a942348514f53938b2cf453cb6376ba788b2b4286665b6ca4e65ab325aaa84cc9cb2aa50abf10b50d0a2653996a9e8f0d2624c5329c92d17e4794353c9c51d7e4794f1b4584d9cc37a5ea3ae68311a5693653ccd3e26c8d13b24eda5468e53c6c1172d4ed45a38414e85f10d1c88d2f8de411558ea1aa8d14b3aa296a768f4989d10d38a154f2759844a144c50a28b0746a8483847a4c9ea7424d1e8d93acd533f)))
(k 8 12 0x2744eafcaba5aa717e24d2d53c942533d879114f842aa4153474193b2a3474face7e8ba24639250ba46a4c45c8d41a1e9d5994349c93a16c72724f92759cfd4ea12660f29cc2d8e4f42eca59cc949d942275671b9f9392164dcc426e63572b2a8d062ead2221029924e8894396ce54a224874e889222389136928e878c2269423ca650a22220e5a991a442cc79ca841168941847666992254e852222855249d2d47488a5a594c896a4b31475129d5f8892a74f4d5432d488a5a9d1479296a4751a20d414e93924e891e54f3324e0e2a928e894e94f3d599454c483964858a741d03572165daaea114e2ec49a9d4b2d13342d0a284938a785a4c4693314f51c4cb68a1332289321e163912da1d0442d268198a24988a75294224f2d4c489429e55b0d))
(br 90
(k 7 12 0x2929da2662b3147539321541bd1529e7a690ad999499e905120a79f923292653e54c1c0fb358694311a9ecd52a56891b6486a0e85cfc6ccd54ebb0bb29e62272a70932154e7d11a499494e54e952b60e42c4e62229f23a4a9c2a33359a4e1a2166713f93885cfc8153a4e02c7)
(br 106
(k 6 10 0x23646a709546aec4d848646a712a9393977312161274eeb256616ad3f893842c9ea64b12d9392b11538939332914e91127a9a764a6175549892a554312aa7099968a1cb4934aab57707)
(br 93
(k 5 9 0x1474850f216894c95248d1b0d28629c97d461f01)
(k 8 12 0x45c848d8f653927a2cb449d533d10f42d16518aad1ca9a1c51c9d42222874844c8694190b54c85a8f3f46cea44c9d530d10d28e4e2ba36cf487a4e99a8f0d54c949f8d22b93d2829ec6e4e27b334385b6434d1662a67f3d5091d4c8598a0cfd222550f470b6c869a4a67aa19289f94f107432bd1c2a70b51e7f2713f28f1b99a868713f4f63651e6628b5328f1b28f3f9394324333202999472785a84a3a162566a28659934a1c6c4194e1b52a1b51250cfe4e49c53c6e669986a1450448947a0cfe4e46d2723b41548951225396654c9e6a102d7141a386751e1e4fca9a833593acc9393fa0aa64a14f5326629ea73f155a19529ad1ca39479e8952a7259ac3c4aaee29d33b293350d3f8e82869a99acd3fa3848c04ca9228ec944d64a45a9c9c2b32d107271c89994d2664f5548c2e1a9d)))))
(br 106
(br 131
(br 74
(k 7 11 0x1224ccb329448c444895b0b4484f6a64f9231108599923355395723f352424ce5aab8afa9e227508d8fa228349b1ca1a622b63214aa7246424ec495533f24b4948499a5a4cc892467e24642dd27e8f94799a9e222744b6ae4898447e8e8d28e90921b9921a1892a233b27f4799b5c1533d908298cb74989118f91f9991f11b2da1a9e6a544296af2d056d5e5b4b25a48c862ebb)
(br 60
(k 7 10 0x14b13b3515ad3a7652e2e44427ea994cf51227a48ccd352422aaa99eca5262422965aad85b1c928a5ab3479694721e931299ea2566c1126536428a9479685551e2e1848d9a89eaa41c48954ca490a96a3c5dae47caca8f2d31c90c5d5abb)
(k 8 12 0x3ab5c4ec8aa4849d273e2bf114eebaa112d466b2ad26a11329a9a669f14244925127296eaa4a39492a4fe524b54e93f21eafd4d2609d509135d25c54d1e22147499f42d61e4f9c66ab304199d2d3f8a512794a7c33a7e912b54e12273499292a44b517569fc508913e87f4d906932e89acb43950468c5454e521ca824d4555a3292ea4c44542a759857a44a1a944f67ea915e528934fc9fa3d5245d5a5d5dc8499a6a4649acc61645ca4a3335a581be3e88a24245ba935489d09188a9d3e27c85b444f9432975527d0f2168368d5c5493e47d2968d0487a9624e4dc444cd3142cd53ea7608734cd4326a8595e3b12199a8650d219488324c90ccd439acfc41a42a5c5c2229ea3e7e23c8999a860b59aa2260d33a38dd85cfc888d31741aa4222a799a7d7687)))
(br 135
(k 7 11 0xa1cc498acc5392145d66a1123538a314623e86875a8a70a79ad0d821e494c8456d433f9214bced671f2869195b0e3439d88f11f929438ca627123e8ba25522b414f5191a429ac7c4249d5491f50c9338cc52a1c53114643c7c38912a95a87929c892d566d7)
(br 132
(k 8 14 0x54a8ea1a9f4b1354a94f54947a1cbc26b234a8545ae35e9ea3c8e960714a91754b5e5f3122e48d4f1912228ea328687ac88d2448f29e9624d230de43d0e5e50c39926870f6a7aa246a874714b91a9c2351991c5d2a4fc9fa1d1722e24c5f43b4453c714650623b2f52d1228e9797c874ab5d531f12324e6228a96a34a794f9dc463e50c50d2b230c223ad1554ea5144da331da88d19d9192b54925a2563ad13c88cb74ad286d143c7eb225b43455172325ed4958ea20bb226ba8da1c7c989193763e0dda8a331f49a0cad9438596350e3e9b97b1c18473689192174ba18c734424a83549a31f2528fa6e5ec10d18f917a584753b49c7d2ab3)
(br 136
(k 8 11 0x12315551e93272b64d69e59c644d885c84aaa8e919235da554e59cf41123fcf499c854224ea15391926a36a348526ab5252526a2a14192145c5d9331cd1249d191128d53844a3506c74a8a11fd21255671f09329d4226c4bd36934a945474526a32f448a72424bd369392844cbc8d10e9791aa112a54512a90b229d2a2768954c8e7a4f45391f44d249793b48e7a13b8f9e491d5d26a98c8a8952518475528728e32544872cca488728e52a99ea256a20c8ca7a89091dcc8f8c91927e4fe3f3d44aa427a8d149449499eaa5358f8a7a7b5d27b4792a5576d7)
(br 110
(k 8 13 0x242934d449a4224cbb4acc4498bb909474d4bb4acf42aac72a67a1d493908934a8931cc9094749e628ca554f5b08f5d90a2ee6213b47aecc19ed3c2b37f254a38e8b5568b3ced2d5d89ada4a318f7f47425487b391621c5da554f47988a11bc50d65350954b48ba390e8324228f232ed2aa716a8f9ed0c9a893aa843a4d1e08741a255210e9d24424d0e8f242a709aa9d47a1935919431125d14f23294d221d2695126519194d50611b3f1468ccd51e8baa57607f49a868725e27a9320d0ea96095758c0e7574ac8c5692a246421fd359ed0c39a4649839d0c9390a9d8f1f)
(k 8 14 0x1d67e37a1c9f90e1a467a7a3c639358b8aca6a87a1a9e9b08d24d0e2ed2aa707526b3f439274bc48c849526a4d50f4324f4f4d94f26a8745d2747899244ad2ec49a6aa1a1c50a922265a4b5769553cc41c49e638a3dfe7a24448aee424a84f4986f0ce1c50e93b18875189eb1e4618f592943fcd463d8c2458e11a4899c87b1a4c3f93d9783acfd0f434d8499468712b1727a43b044f69238ad51e2b52d2466707391aeca392d49a8650d7721143398b549a1d4f1f))))))
(br 95
(br 86
(k 7 10 0x12d4544c54d2965a8fa644c64e96a2b4113280a321032d4291950e7650e3f1d1b2808a0a248fa554a47444a3f4140c842e8d923e939725d2aa8a92247d73474c88540856541969538da7e8529a4b51fa08a13c8a19cb054b0d)
(br 78
(k 8 13 0x4653115598ca52d1324b54b1f2aa50e3224499988a55965a28c96a7f438f838a046911f6c8d3114acd49aa4e2151f2ec724c498c9d292e6a1c7e82a928e28f07263535794d50919147a1a62af3766b150a9d1cafaa9678c9532be6222d678f8615553ab64af282a99f89fabca192751c7cc128654b666b1d1473a88cd5487237479aa622b33529480abe9996a3e5081f4a514a694ccb49995996932293274b54a850ea428891a47d245331f0a4cd5760d244a94a4cd68e1a52a0c69fd1c449335545c45ba4451d50488a2c0d2a78ea04153471331d8891d404d20838ea036707d31a2d0b35088a0c889f532404d2404a9a4a958220c888dd3a8889549a9354465a93d6531418e4888a39a33540841cd4854cdb40be758e93f12b338893f4cc8fa1c536869fa9699d1c266ab279aa45b30d)
(br 82
(br 134
(k 8 13 0x808c2850c67f4082054e3a94c4067e83489a4938858896328d438f8409fc30a8c40a165a9910a4ca22264a0cb49690711a88a3214ea892022250613253d0c48a8e3e09cd3666a7509391329cc0451a0e5ad10da5cd1b1433328e4e0de3fccc504b3cce22630a6a31423792d47cc743a388fa5aa39c89ace51b266a714226b3318e5b4780899a87070fa44888a0e444ae7b4ad1d760c66920e41ca736a1506b92664e549132a3c0429a9cce18c7b0c67d0fa8121d7610b274b48e93350e8e51cfe5d97351d1b53603670fa4086329cd257d4506c1)
(k 7 11 0x90cb49fa872905b968a942a23552929f8898d8449a24ad9d3f96d1c319124b485aa828e7628e5a8146d1f0125a9aa5e49c8720448a550649c2998d462429ad1c15341a398c9790ea393530b1d3fa1c7c489425788911349a397315112237674793f4b53b15ed1aa81536350e7e264a99ab7451b463f1d))
(br 74
(k 8 13 0x4b5311062fa041a4b69550650cc62bd1c41c9c1d64eb914798a4e43573150ae3a94edd266515559384cd062bd1d274c87b2442e955244ea44c9c2a6e62ed6718ea652c6f20e67475ca2a6ec444893b8c88b28699a45b21a447a3ea1b650222ca34c9522ed0f4b4af10e1ba9998b644ca22b98a841d1d2750c4391b939baa90af2649fc45765c45d287390c69929e266db11a3883244990ba4ca2254ca9d1e9e1e6667593ae61b3524e29c8934831a86699d84d547ba947438f857cc62a23e44b75531d)
(k 8 13 0x20cc2a8a533511e7521a47cc73aa2498911a389b222a1a263a51d112061a8522a103152768daa6999d63a15421e329dc54a191faca331d1f44eca3b6686999d66a9113b998da1c5160a391e7696a2cfa47c8394f3d1a414f5551ceb0d88ae44590a2ee6a287350899da3e551474c4acc9e1a2267e850fe2865d51e8a4ed1f9a9a63a49c839ec989272ad0447c6aa99466c8451b4ff3510e474913fa1502a928249d479884598e762528ed0e3e23a8151e2a47c98d4ca394747c874327610b7f54e5a88ccd8e215521b25d0b241d363e91f4b49fa5b5920511b38b945a1496a8315093b651f4b6b24b4b1a871f0aed9a3a2275868b89158891128cb90e65a7f07f2a42f99e8e93b6498a768f851eea8aa5b71869434cd8e7518e4348fb1cea539f43a91d19c75318c74ecd99992d519b66a99)))))
(br 99
(br 83
(k 8 13 0x1331f9190b1d11d47d234c84cc7c93cb4d22471f88926a5096c1d3d88a844c856a02aca965a8a840d251923e39a64a1a63159a898cb5431432b943a3c7e3ad1050e8e678f8d12343e93f8fa066a144811031f13386a3f0788ad41ce3e0d3494889489e8523f114482935340cb4a0c7d5a5345549583a7a8fc444f911449119eca54250d4924d2d11d52904aca6a8ea55a3210959182063a959689aa361a204808ad86a958279)
(br 77
(k 8 12 0x4cd5510152c843a888d547da99269524e12193d24808eb2da99510fe752429149d6c5f54a4887f22475428a596d0c9883acc42d663352ab152430d498731fc93969010954c63a3fcb686204a1a54101439d4256e6939aad49a8b580852c86b70d8fb445365224e5e4fc9ecb64213d978a543c04aa92321a1849ca51113e48c860e2345367280a961a223553462aa123a264aba2aa12148e96b1f3a9534f44f44d21a8ec7cba7325a2152da1cccfead)
(k 8 13 0x445432a41554d25a99c45baa12b4a49414a45d4493f548a55252d68885444910a6454be5d14ad1508a52044097d5b2115a7905d9229997c4894e22548449cc40692549125352886aaa48c456a455591152ee7696927356882265aa556a541d696286460ea892867a9087348d3526a3ab751a26a52e46d14a92d37491875a1d042ae48a564620287306871d568ad142299356896a950ddadc846e8f215d2a932024ec8b6895a2b495c7d0e0f1f)))
(br 96
(br 60
(k 5 8 0x24d192e4850142835c88153d2e1aa514a10245a96a58688ccb486d0c86c7e3aad)
(br 67
(k 8 15 0x1110d33527e7326b0112d8093598849cd632d112623a56a4c2b63285408898894b0d26a24eae276a0a6a8fb991623d1d11a9aa0d524760251c4dad449d478e96b4120253a5aa513653cd48e96a4b54a55ca79ad8c1ba38a4e7e24d4f230a58e8dd9a89ec8ca2736889d294a082b5019fa0f0655d2d1019acfec62d4a5a58ad9e94456a161b1f069285ba2bc2be7f1f4b54a13d8f95f3f5a8a716a6916aaf9a88f8b61078355e8a42b75521359f9168d1352965a5088ca9c8f42d9c4094a1a485ab8692167f4b86d0c5153d948832524fdc45494f0151c1398ca634b6888f4c53eb59a8b9a83170509d5069f10aa294aad9697151c5a93ad129cb69ba8d25a6895a59d175fd53a58dd2b51b4128e2d49354e9654d3d53c44a8a6a54a961b07)
(k 6 9 0xaf26b0d23a4fa1a434a921ab9a669f93a6c2766a4d8b92b61a49d531f26a4353554c8890d9accd3e26add54c1c96941a383762e838f88fcb45aa6aa7a86dd2c6a189f5a93d372f)))
(br 92
(k 8 15 0xaf23f2f2461ce7e4f6364591e11f219db749ea548f91f9795a4aa644793d242544a8dd4a3cf61a29d6b358f89f2a3392565a8d1079d94128ca71170d10da3a0c5055b01968a19470d12f3acd41fc28cff591474156cb63ea510d1a27f14a8b0be4595e8e1465351a37623190f21e62298911407064d43cd466651c9c869469714b8c92d9f8a54bd0d1e22280ae6830de4d5313c9354fe4353079256222566a80a634f0a521a8d4aa5d364444c6834527e15d4fa384a9077328e4e28c9b2452f0d04da551a0aad1d0691875209678c9369508b1173ac652aa386854a0d434bc45a8dbb351ba254ad46868d053552cb63ed9)
(br 93
(br 108
(k 7 12 0x1ba345394ce1b5728e2ee2424ac368e6726a4351a4a9ba1da1ece21b47319571355a891234a56e95a879f90d374af868a1b1d23268a0486d6443da33543d9c90abe2d49ab74ad16a6e95a83438dd16b350d19a88d8ec36af3f47d0c26a8728d6a26a911528924640a229514a23287548a7a333526b114aa0cb9957a19468f6e92950845d332d25b414755b1f)
(k 8 12 0xaf8ca1b57131a38c62841fe8e43cb6ce4b54955c9690d57a1e7e11a9528c578af10687abcfc9aa925086943d9d1f431266e96a2435512b2d455322b45a50e51a0490a5a8da0827547159488ca533b4b42551e930a34e8b3d0d3128d2b150874b430946934e88324d1b0d2a221c8f9d847c5d3f49ad66b070fe9a89a92a9328d0e51d673384aa824d5277309aa1e7f43838a0a8651c1cab8af9194609527dcd26872ae51c5d1f1f12a5a9295091513b35147246a3d0e3a133439aa565a205350dd08739a044088739cd67f4312a3d93d39c8e3ea7))
(k 8 16 0x5251f11f4fd27270931a63e46a5452a2a4653147d1749e6b2f14a434759aa922950d0cf3522e4050d4d6c6938fa1c93a2e1b327a78989194c50d9fa1c10dabcfd0ea49a426a869319ea1e7eafa1a0c4c498d449aa3e466ce4741863add20cadabcfe8621c2867143d45461548d4a84fe86871435450e61224b61d4202751b23aa0e868723f175784e63a37495aba831f49a3ca688347e82404309c449a0c49a3e6a504a0c344e89f4fcc2468612362e27e9393cd6961a4932748a88323e6aaf518932352b072864a5154d66216c690ad99a0f3f499670ad9195558e873f8f84e63e8da4c8e8e29ccd52aa7)))))))))
(br 106
(br 89
(br 79
(br 93
(br 137
(k 6 8 0x332bc29d5719c443faae83a4c8892d2bc4a64b1146899a04abc46320ccaf06711afc5c4b60a55e524b5298b92922eab9bc9ed2d36254af24d0f2529ec46bf53)
(k 8 13 0x23b3d48413aaf95c24a9a770f2622348ba8e792b2949c445ea69da044d88bc453b46c265627b53117959479ec448b9359888d51e7b3b2769387b74539119d8ada573b878a77f896d2cd94cc51a422770f297116ed6c88909444f24a9472b8bc644d5498c949266afa8f352329288ca7693171358ca9226b3b2a21c47d8888151d1b17929e6964c40aa891f51a52d334dc960a131464e299908712928907d38ad4174799a9351e6329d9e93f4153b45c95a0a24e6a4adfe2b32b43d199d895d7c4b4ca4b511366574b8bd4488a6296a4a296af24e6a22ea4a4b2d25a329cc7d3f91b471054ec9aa76a51174de6cb614952852cb6af171514d54b3ba5ccc9087d95a8e7f8939a9255260a49446cac3e8989318cd2d5f359dcf52b07))
(br 96
(k 8 12 0x4449520f0526a44692415114491d444526233b8c9352bf111130553cf482a7646444a3241476221ad134154e13d92cec2275f319194953d9dc44ff24aa88929bea689c1527332224ae1e49c4ec444da4f531424eab2285262928915da2a862287d7e2643c92935879c4a11254b51d89a24f2224afd74224ba4ed2438cd48d94b51d3bc092b286b244e8b1125651da253d2b9ac3e7a14744cf5311114daa32513d1372583cfe0b29)
(k 8 12 0x42c8445ca9a7642c3d4624ca5276a126643150854e92b3188ec948d9aca724a93c569a2a2a124e9aa3624f7329e978ca767654c9aa14a109ab7493a329aa153b3b87cf48c94b4866a4844990a50cf5ff33127a981fd0b930fea1af8969249928642112a312b51a269d8489ea0e8514256ca742d5ca7a5651eb73b87ca44a41c4fb1151e7a4648ccf482ca49393d8cb6441489a662a4ec713667a56c9ac5c6ea0e82cee527707194899a049ea26718cc453a1f48d12988d1c88850c455394c4c949ae4c5251433f9391b055389ac1d0f24a6e93b35cf4204a19f8a194c14509334088391b3d14249eb729a9c4d26b5)))
(br 73
(br 163
(k 8 14 0x8ebfc9a93b90c3cd714d2373b7f95318254a5335879af3d23a485a29392187cc42429ecec44a7a2349ba5d5b056293d4ed0508982c26364a4b7aaa9093da68adcf652c58793b0796c8c79c890b6539ad9af0593c9415712e338f2c594cf415d9eca58b218788d26b3d121b992ed705acd67a4f5af2988c7c8487f5d96d57e222bf2194892d848582888d2c44454a93354a892c46961255495fa4cd67b3b090d2d76495211bd4b62c14634858294990935292afa6abb26e92b167b292e9091a35157c53505a8949af9fc2354b4f6764ccd42133b9a8691825d921879e60ac5b28ad0da5695f2ee7aa90dea99a28d092ae62f325b2d4e0a94b151204a6db2546c1457d529acf56b07)
(br 157
(br 130
(k 6 10 0x13712ead0ce4ba6f1b0691f67327125ae85b51a54c967ea485fd4b629c4accdc958784496b532673f56c1c948a4c5529af92d29329a8a1e4f64ed7)
(k 8 15 0xc74dc2ab3f4d4e2a49299bc1c94a1288c7c2ab1988b5c26e8fb766b0f4e48486c98b3741e1e1126ec4483c248ea0e1bb3718b079ac3cf34b24a52576152bb9a89703edc5498ccdc92aedfe525353751d1335494283b5e2246c8eb5c94b743fcbe232c59b8a913a54c1ce2236a96ecd61e1533508ccdd071ae33b04b5d3abf0f08d2a5af1109768a1eff358bb12e5da3e8dc44ff2366b91b25dba3144b98161e6e5de3edd9ac3cf33d1374f58a8d91f13d8fb5e2247e12062c666e565278f854cf5af358793d494ad03f9524f51abb43cba44c4492a3e2633d6b93d8793d15f1927b1f35c52c3ecb3583a549993725d8a2cb190f21e52d8ccdd769c91b13d54a4ed788826f359e93756e322bb358fb161f21))
(br 169
(k 8 14 0x46c4b94e4a6970f11d4861e13d94929485770f6bcdc4a91b4754d2664282a1331088a1f3d486e24248e9ff3d07962a6b21a68d91ae629775b66a88cf65212ead14e1feb6d947fdce6f0f0ffb3c6c56a72aac9c446a293b5e0b2529627ac53786cc961e0df2d9b840912aad94d910f4dd5b15938a5aecd729c594895d94e6bcb53722b27af8c52ecd71af2757c6b88b96939abc241f5b23b93755c7d2355d44855eee7729c4deca6caaf6d1576b94f5f9ec3e522a4b39175f157afc3e3a31ca915d366535714994c9c8e8d75dd7e23130929553154921af9494c55f93a7e4fe7a4c53d4854b242979995f322b2c8495152449335ac155a2253d2dab9921b2cdc4e892cdd3d2e93dab81bc859b9e49ba26cb292ae4a481b2cd49a955496522bf2946e7ac124a25325829292528daa5359ead61f07)
(k 7 12 0x23255e3b3d02ee7b5f8cd244a9495955f9ecd49b973157ac92aad444a6a6b254767b3f0832b4b695b41928c5908b2c149ec6515139265a3219b89eab4c593d6c27f2156a1e8a8c518b211e50549cb9cfe7b1b20e3c8a6c955513f149a8d954d92aec9fab44fd492934d92b160a2374d2bea6b743c9378ea36d12a2aa925545354dd7656c1e7a2ec1023cd964ac52369fb464333))))
(br 127
(br 76
(k 5 7 0x26f3b29e42d12428ac644557620c8aaee0a464a74a896aee4307)
(br 82
(k 6 8 0xa8c443fa666329c84a4a8792541b14106106773c87754c958aa3102107493c952454a714f2b6887920c5489ba4aee0f21)
(br 70
(k 8 14 0x414791174165a2ecad9da242be0a28e77092422b6b1cde2e58e7e29e31a5440a2ab1cde76113634192122f5713d4866e4acee1e2b3212055a2424acec2b32d4ad46571907928c599d95727b3b8790628c831fe2a159959e495a8d3a5354edd0bb9d85dc669a46cafa769f813b3bd653a53c3cbb9ac667a079569773b28642d113a53845a9e8e2866625a88cf521259054642b32bafcf49585312a5b26e4b4788c94788a54ff3b13a16c829cc634a88f1fd4f2d13747abd7626f3d0ef2d2bc3f92a9088f57aec1fea68b87940889aea43155686b5348cc842855244c14256af31a550707)
(k 7 10 0xd141c14244ab58e5ac548c93b089828634ad44548ff4783aeca2a865495a54576254a12b4454f2dd346b290ccc8da2a4acbb8c856c65154792e4ec959075146c41c54c61fc8aaec23cbb9d8795789b2243eab483a4c960a0af4b55a4b6569b12557a325352d3ca3c95a5a85908631bc16cc6bb43c2bcde25a6131a0d2ac5))))
(br 43
(br 130
(k 6 11 0x224ad093a75378ab5c52e8e6b95a2b44a95b513f8a395a4b1dd8a20d53071b2afa4e12d2762c4c2a60e89a648aa8e112c58389ca0f472724e68ec5929252b6b595ec54ce268d)
(k 8 13 0x5456511962889106c58fa34cca2a449314aca8c65764ac47cf28d6284e49520d1ac50b69068d6893962cac55d064ac6706a3152089628aa18a8fdf4d66f4683f92a54c7d022ae490f28b52c4c11d399b8472a33995929898a3a558215a89a8c20cad8f8dd959358c8ad89a358b4b2121355dcb52b9b8e21a47d152a59289923e4ea3413ac547d1a4c9dcd614a4688ca3666264a594cb47703cc954a4cb6626212a51b3131b236533690fa528d9b493329692a8ad98998492919969191658a495094663e8d4a8a9254548794592aa517699161495768fa3643070a9455122552135d13113450e27d9292d1f45da269d8c87944c97255ba1134ad76951763ca421fdae49e27250fedd5281e6a2bb484d70ee8f94b94c4c9592544cfe1e495c4d3add097948fe20d3a14623d2a811525192a6b5dc651b11))
(br 49
(br 70
(k 8 14 0x15a4acb5371a32b09583a6a07931e970788c94494f25192b1921292a6e2bc2964a9b9dc7f12544a32ad838ad8992d4dc9bab44b5129cc944ac642260e55e132ba8b1495937495465064218b3910a276226b14b419fe27290ad6293a2b6969092a42a7613a5dc662228a9dab51382ccc56890ab4d73766e95a4b1522645546374a8b450208362c4c2c976a3254de574ad5454a2b454c94929e456c84418fe4ad8a958382836da5aec44a0ca0a96dd095a2c66231f)
(k 8 14 0xad4953728c3fa542761ed113a274f226c9d8285d19c7f4ac1c4d87f4a888d2c2fc4d054eccc3f879484ee22490a3c484ee9b56889958ad262506a32515a9cc4e0a494854dcabd461ec507f4aa264ac9cc14536322748f256570f62b6411e4dab60e90925424d751c54518fe448a32a3574e9524a879484348d955d2b30a560e52caba564acce3fa5438a3244aa489946b588c7c9286cc95298989b57d359092d4843f985534a8a32565260e951514a9ae89c944eb762215547ea2ad44c56a5615b1f9ba26a312b8392b55d1b62a56121e4951fc54696bb35c6e925518d94acac255b22ec7f9dcde1ea512a829370c482ce535578de6c887b4444e62ad2d4899cd3a4c42149d1f4de6b28c37a551299))
(br 70
(k 7 14 0xaf95290b74a588e44d4b4d91187a0b2514644ca38491187c648491f284b58e21550928c5d41c642e8f325a592d494aeca51f4ce264960a9d0c23c894c64249432d2528fc96264a92582a248993a8a9254652d5d820d2ac11ba8ca12bb8f9fc4483cc7d1908941a54a295735abb1312a137969e495a397d544d74b8491341caf828a5c642a72ba5d5e1ec5)
(k 8 16 0x2748aa6cc513a3f98a6b8a941c1c4455f0ef194e925548a92766624e9d24aa9285b22244d9129c90705628a98fc4c889423153626ca12095f41cd74949ca0e92b160a2a28889ac661e4750912a0a9d13347e2668a846898a9b3581dc8e9d1251658a9b284f34b21e23365548dd49d432107f8f90f55c87cad8a9508ca75768f850c3da2a30894258a838af4b5112843f952575361fe0e5d0a1409b279898a143c4da1e3160e5d22a7990895a1241a1ec54a884b4484c4d46a5051a26d1232b51cd3a1a33121f195d836461389366b2551299)))))))
(br 90
(br 131
(br 158
(k 7 13 0x4a57d13f94c4456a34ff12e539ec19d22aa8912766b2baa9c4dba9312621ca3a4d762369143c9f93faa92221c8d888879ac2c256a143bfca2ac62a7498d8b4a0c49e0d534167f475390b2168d216a39fe871334c492a62ff4167e935693b6baa4a3a52889272a7254ed1146488d25296385d9b254c4529958510a941a1ca3854ac75f51e5699c4450a922b5530528ea9ca67e122dd28e54d3343a9e6a9f)
(k 8 13 0x232103194e8ff26a98c2c9accc3ba4d521314aec6834ce2ebb10649abc6c8dd5d89ac9435a5e661b33341a7c43d52524142a55389b1dd27534f8a29b353888834cd312b454d3f98abc49aec4c5272aa5b49848a4cdec71452934d2a9319faa6162ecd942c859b33f1115d93e464ad4dcce2f1322e0fa9d4f8911479f91aa907d285319f95351e929f53853a1753262449531711217689126b8a8f5154cfc31e1626ca943877498a94fd255b05135a389aa7c9aa4e76056d46664c49149b1e161b246c95354444453b338b8aaa9b3124b1726653c462622f330aaaa54f110aad464e554a291faea9aa985cc451d5223e6ca0e2f251112a3491a33350c68a4d7613f4913f19131a8aa54f354380a9a3c95319f925a4a9ca093f98a4a45d25a4ab60b4b))
(br 104
(br 133
(br 137
(k 7 11 0x872631729a9490ea70ee43a2ea32a6a4a9a99853cf54d988a78aa44afa524a531a6863ac7319e94909bb193a938aaec97a7a8a94d29a4fe3359524a6a7aa998ab448d6550856edaa18c9659887d24531263595f4aca52a19ece49ca7e564accfc60ce63e4f4b389ca52773e8d75727294c7d2652d434f43aa33391593acfd5f1d)
(k 8 13 0x2b7492aea1c741d69ea1ca43fc8f5369621cabc751b9ea7e57caf8e287998a3126157a5a5e93359469bad92f14e978539dd46811299e90a9da34518509dd3f578a331caf478a4dd4714d8a4cfd4e87a19552ae246a735cf4235372f14e3d91aa3a7c6457d262bea3a4e7a4757521f274389d51854a4c49cf4a30564ea94cf457cbd269bad851d23539ac9da52aa975aed2d2f0a347a0451a8e7ba7857d2d2f25e5353b51a045693f27ea4d652f2b94d4ec9fca6ea87a1cc41c449a9e3a4e54315e93aa88f24c31d1e578754d9c449d244988d1ec94a4d4e51d5e6b9e852cbb3ba4c49a869b9793d3744f697492325d88cd9d4e7314b638539ccbb9fd0c4888f5d86f52d63a48a5d8ca913f3aa6d4e934383bd444a5193ba755b0aba2f4b48d774915e2a49b3ba9d471f))
(k 8 12 0x17126e931434dc9f8ca748aaec09f8cc545d9433a975062ed1522a4f4dcbc2d6b1cf6324f64e4665614f1914e44a3315a1a1c91a5e4388fa348f927236535112f49c8d449272365208750cbc8b8779acee329d5189da271927689ca48993d27633154f8958774ae7a57ca98988d519eca9828f5794cf54242a7c5090a7f94326b1fa3a1d4e45c9492f8ca74919534de5f5109ba8ea24644d6624d6334f233434dcef3b0a5d465228687a38549467b12b5193551e86879dc7d770f))
(br 107
(k 7 12 0xc70aed465729039cac91cf48ca52293199ec4d3ea713d9a90226c548a9c5d3689c944d91b19388813eaec9ea262932f0e72b44d0e2849b2a2a38b88d27f1d087a2a3a27f4546cf5528925228c4ed1143aee5e25e9e9762ecdf519186510e7129e6a4ec4444495329456a24ea8e2f0f056a3646938a72524ecfd3e26c2254998c562f05)
(br 84
(k 7 12 0x20c938dcf50ea72264d89b4888ecf52923a43544d621d3d44d194a51211f12677419372f11e4d5062768f20e86872ae8f91f8b9319fc4d762635114f1071fa8cd546129a49299a9ac8ca528d93d4a441c6e6a24d1f0db439fa1d4f0b04a66a87539234ec94a8491c7c5389494f374993d8fcd6a226a499359ea1e370f)
(k 8 14 0x2a3150a39d67a26d191154a5273dad8a4cbd3d0da9aa1ca708543a3e86252930f628ebaaae6b49cf452cee0eb514bcbc56942296933b83191d49d2d1e878f9191265350331262556535d25293d4c1369998a333f89c2c4993f4d4aaab2b188f1ad273b0aa41d1c284e24dcad0e545354645092e4dcac4dd3e5e232196a29ac7c9acad4f9e88f2845555d85a6c94892a6694d75368ca4e271108fa5e2ab2989c45121431325c1ae268f26e164555e23c47e1620506a511f4191329b194d4ee9d12b1de229b5dc5c4ad3a53843a9c25f4f4d57653ce411e44cfabb274e249d432913a25692a6b33408ab9f49d38c662213bae93245d3b444858ca4f2b1119589353cd61e9f)))))
(br 96
(br 83
(br 67
(br 149
(k 6 8 0x4f4284e2734cc44473949359e8a5c1e6753107232c539896a854b99bfc98a52474acd2462cb5fe22c732ce5ceb34326a838484cdaea949e2347)
(k 8 14 0x50e3f09093a990fa3ca49e9394c53dae87623b3117641cb449cf4baa66073baaee5a1cc719e89ece23a9cc4d3141ea64e4a1c3d170b232929278391923292a84afa1bfc13b131cc8ca0e161775f20d0b948899070b1126bc44a3a224448385ca5534908124f470db39093294b64f4a31d0af204a5a185189a0e83859254651d7f889925b2ccc4ce8e530d223a6ba24da1131d6e8dd50a4c37488c1d1246c88c7c40a2307a3a0d5220f2713db99c47f89b83ccc54a368344d3f3f11942507969ba10f42944834e92942c43d0b29d0c2a8da1ae8e9a46d2da4d332168354885b145453d6ec74446662171f27b111dce6bb1532989cb75270f28ed74a8dd35c4188f99c1d3f35))
(br 130
(k 7 12 0x129a9c9c94a7a4953daec8c4de4655c9ea4e261ec509069392b144fc1c91929126919373d4f893055e275942526494f6952b29ca04918ff24e4aa9628ff5554709b9993da9971556be262a9a3a7e0f3f)
(br 74
(k 8 14 0x8b10b35a04215134da7c4450b99a2616c87a141f6564f5136bc46be7b13d57891a223e96d8e1072d9cc57a2e7e1dc88b1c458e73f7f89982858b2b39bfc87927888424b72b47ca1444e62232b3ec8cf6444918b6734f88c952a10ff43e462471d548968fb231a31d38883cfc47e3ad18596d267507f2a6628ca5a43c99bfc4251396a7e3a11d25698c6dfe87d44619a8af11f9a9fe46131a39772d131a98a31d0f647d26dd41e1699)
(k 8 14 0x23a75106992460c598a32853a949246af40bfc2750f3fe563b9ec23b1f42507279233ba4c49d079a92b1dc932570f446464cc95c8c937f91d23283cd494d2616a9098d1c62ce6160f650ccc8ca0e937fb1c93a6620f337f92726b312232b41e8e53c94b5e469f09aa4e0e2762241c9aa2283a7e8e27c49cd5119184191e4b31c51c673a90a23a854a475548689d5394758e464dd41d169318e7b85cf42a454a865243c54a22a19e8a525aa4a4c4ec444f6231d0d72624ec1e524467b534f8854648b2a4a4a5a445ae9f292930a949c7c27c9faa6233d91825a24a7d353d0834c889919334c52d40aec9493f54d322949913f96a869a131499d4899ece494893448995293d2893f41c7452e3eab89947ca11121319e9d542931020e69322d42c59cb1c4fe7aa68a4d343dcf57648c898eaa61713))))
(br 87
(br 133
(k 6 12 0x44c8751c2a63f35047aec4a89b40ce62611a838fc5c24e264f53f8f9574e4978a59fa0c2728ca633f41d0d1f4389ca3aa6c4e2e0d71fa3b443094bb28a1cd5170fa2665ad15d9353454320e8f07)
(br 73
(k 7 14 0x15b51c54e272947cff08344e53072a68c9534d9fe46d194a60e495191518eb4483b748294541531496a6c522688a0f3d20f2922244676446471f54883a324d91941ce298ca53f3f2368f91f919377f894c660e47d1341c48e1288b5c8491191a0d5207183ca53f4913635c9bb15298484ab76222323c9522a5ba184871e5a26bced531734dc41a1c994aa9626ea99ed1c94a7e0f35)
(k 8 13 0x4452327a9507b478814d90711a3bca6324149b266621dc839255252b8898d2b171138b88747652a389b7f84a50e7d10f2d83b443d90e21e0e20f3d1e4a1a327508395a0e46622874a89f12f4191ea928a9513e51e2f0713e4ac451add11a5286f4aa761171322ea484deb26fa3a564624637a541bd2a8d12541a965e20d1312b97883a3d0d0e2cb4b1314ad4d131765cd4b9da8e8783845d19a8cdc4ad375312b3ad0cac85dcde57237f897a473d123273259ba0e25b394c50724737a8883a3c5e0ac509991923888a950d134388bc4d113d84d841cbd234a9bc7b0a551c54cbd068741d8b1f)))
(br 79
(k 8 11 0x45d0754448cd73b1171ceb67720e89a4c4be5a0ef5388907498af8de9d1d4e616daacac95c3c4d67707a8a8edd12b41dba6b90f21f2b27e68c4c95a6b075dcf46e846935929acdd9d889a6a8ba3e224453a13f9ea4ed70285bb119f95f3750597c4c54cff3a8d727a479353596c47855284d74b9da0b0749ccc22692a329338888a0c1174918e8dcf623134494f4bd314ac4e92696c4c4b627072261135742a770f68895c8c47a14919dc43a2621d0a9d12389a1e5551321ea4a773d83a4ca3877526f21b49d22644cd689aaa622474f27b0744d1ebb6e8a49a33d2260d1afc4c8ca0e0f2d13d83a4a89a348790f979239e82ac4626dd1056b8dd524d18989fc144b6931327e8ca4f3d83a4d4329)
(br 93
(br 82
(k 7 9 0x227492744bd13aeadaa6ca45248343899c7d2b9788189c5c4390221e6a628438653ca053644c47e1e7110e4265e21e26c554c9495a6a2571fae89dabaa3dc43ca064a24c7708d388c3099693524b0f27245d473ca4a26b6da4c45ae95)
(br 77
(k 8 12 0x47d2623f2b43cbc2349e8f8c625a81153aba4c96d0c89a7f1f43c2c21d26ff26e47d0514944c465e5251127f1f044a4d118993f8fd5c94a3e88a929ac1e1641dfea92223b907265054992b216a8cd44fe171f1bb1108fc2cff68896a630b4bdba4bd0641c88c7e6a930a5c4505979dd0e9502058b33216888793991f99cbc3164b05378206a60dec535d1b2d24a8292a6ec4441ea24451a77319494447724a4b51195d4c95911111959a41b9dec6830a9cb51f40a231309a903671a35196a3e88ccd0f17)
(br 78
(k 8 12 0x991ec41d0e246832362693093b39139fc7c21e8d9d894c4c35aa70f91891e0c9dc3e5e772261ec878f887cbc87c8cee47c9b87721e3e6f0ee8362897a1e6f28e9d93527707ab84265e77a0a1dae1ec3ba7f131263493b4bcee876eaa421e3e25e6f3fc88a6e3b9ec4793b3ba3e88a1d532b08723cd24cc42d072f44e3e21e221118cc4c20d8b050dd958e64ac7b41a26873bc5c4c519ab8f611e222a41d646473b88b9ec918c6931261ee2e919dd062127b444a295)
(k 8 13 0x1b421e0e22f231a51f3b20e11248d073189a4cbfa3a4a5352cf2510792d751a48d0b9ec7c8ba5224a8d2471d8f92347c91cee1e1e48745e0e7712b9da3e21d07414ee47c828de770ee9511f37a4c44d615264a42c43c1e5241d0b989b6ba11e4da68871dc42cf68f06f1891fb288f1de469312a44d0e47d0744d265d9eb148990691a3e45c879d93d1749549892a529327a9a8a1cf52943cec9d881a491b178396511927f25468919de3b1f14144a9b498483acf49794523b2b4fe7a8908d3185f4988fa571d5252523b3d43a5622d712991a0e12f45d1a6f1354ad0b94a2e7b0814188189a1e3e255230a0a250f2f14743c1c4f63f0ba490b11747891c3cee7b0879de561a686879d84667646c7cabc2c92a329e93d8f9579bc3c988879fc4c4fd499485d9ac1d26dd))))
(br 77
(k 7 9 0x12643cbc44cac858a5c2e3e6ec7492a528b9174bd1f25e49ca61212943a2497a4e22d712547cfe6287b958938e83f93b17127116ba9442cff4991f43887314b211144a1e5621d0613343c5c43a2f0525e3f84bcbaa949c45aea1)
(k 8 14 0x959ec23f33217431a297c4cd62228941a1c9d93d4485d9a92347d298493d15da4826d25139ea2495889550954962253492a3612d73a93744c2773d4263edd11248e3e84b5e3a4442351144cbc8992a4a62282c8d06932263592342cde2168d458532168f1dc44656272a1c2e3e899ac89a168b1bab5a0a83439132a73d1271379ec8eb25c55d94c149192329a2624b2349e6627697c8e3f1122247c88d5c99bfceb5512991a224c5118fd1c888c54440b6a5b44d647c2e2625293cf447b143f9236bc463e55e6f390fe6b91f4165e27f0591a0d26a10959ed0e147a4a5b2b2270742d162168b3f91324b3511a4ac449aa22254a644d1e2272911197c7cee6726e2562692c7526a5))))))
(br 99
(br 86
(br 143
(k 8 11 0x7944c479364a89b20e5f1707555e261531da3a76286972862685d3b98a8397a1c9084dccc83a5c1c9ea422952e204204b6d10a59d9dc8f4386b26c35a3c839494da5ec65155b4bc53cfc586aeaa965a2a7b730a721d021d487ac87f23c47a1d760d72d3143a98a634dd2e26132730a539a5c4bc7f23e9625e90a952e630ac96596d7521b99832fe81296961acc54ba1e860a111353cfce67514e4a8959fa66470b)
(br 80
(k 7 9 0x79103193990799a6c0ff438c854a6697c4e0a87041c1d138291343896a5c4b9ac8b053a9887a189999a6c83a86837fc544e66250e322be4592e738388b12f072595355c9386b23279ab9454fd2fcd96c3a8fe58d2d35d2c9883bd26320d74b89d0d0f0b)
(br 59
(k 7 10 0x7945462c148388d8c84b9cc83ad8c512e53a367a276176869748ca1a0e2aff0f23589754c8c8a4c860f430d647c4cc62a70724614a912346ba5c4c9612da1c1ca491308d239ce0e8b105398d61b444a2c54532739689129692a72bc2c0ae834ad094158a3fc5b20e2a25e49ee65b24ea48794b6af4b07fc66e64c513a5d0e1687)
(k 8 13 0x9f4ad530ac94a8741e174320b2312e9390744c8325c8aa2d1a09fc8d17130d6458e7070d64c4478d74b898478d74b25e0e4b858995243ca042568d3c902c512e4f6860ff4b0f24493297998a1a344b41c1dfe0b28d109468ea71224899a290a6423a4e479061ad153151608e9b39825a2c8f3fa04c61026b18c8aa726ba5615789c2d05256ffb98cc3748f0491d4caabc4e1644e0b4b07fd0c63233334da56971493462a1e48162a0d0e27c4654397c5448d436b98b4718a8ac1c919153888148c40a1d8a2640b2812662a9f83c14564ea26440932d198823503438c835a1c9b23c93a468b286206621028735b4418d1e3a9192af59469175289392747a0444a950ec58992708f9fae626e971327b4383c2cb72d))))
(br 83
(br 79
(k 7 10 0x4748ec84dd4cc9ea124c53d829094652126305a7c8c5ce4a4f63224d5327b234960a88c9c8ca122841ccea95266a3aa691b5e232b12794a7a688d7a9c4c2d89fd2d264ad0611b2141450a0c88a5b4b9993f4ac4a482d6d4b93a4ebe1299093f9ed7c8990594a7a5b089aa5499ed2ea707)
(br 73
(k 8 15 0x4a527165af92f3317393bfc29a3ab4617471471236518b398595b41c8cd34839d5ff4b11d3763e8c9fe46485a471f84a0e23a6ecc46ea5a8ec7c96c1c374612da3a4c4a2a3b37496470926283a4aff127839478fa4b113aa54143292649e8998fd1c8ea5227edd47c9696c973a9cd232328fce61641c9c9ac929d4997f9071478fa4a751bb2988c849e89ea9a75aa92755e72224a923a990eb4d12225b3f9ca844fe728da59651cc4b6969fc1c399169f91f4fd5752da339474b652c5352183923552ae55e9739157a59499bca49ea53112171da9826633392ae8fc74a6a529cc248aa5224f2988b5cb193d9c896c24ea4fd57a6b164713296a993f0b6a5a6f5312b239c93f26e93d4eaa55c9cc9caabfc93d1d23928650ce8d252a3c9caba4e29ac59888aa52a8d7d479ba4a235272467b236b8244e6b2d560f05)
(k 8 12 0x1f42053325abb1fd7c83a7275266264e6235169511a2a48107399aec4cd560f050e220d52214531f8a949c96111a8a5b3322242896834687710a75414a18fc1b12d999064b409ac999764ccd648d0513f6884891b4b83c4c48cea27a0a16c55d8b23899cc89a2c41c88c4e9620f334b89cc4d1a2674b409ac964c4a58889d67f1308d16e26299dc23f2129b135299317d514c88918a85227111112d85b8989125e431f3a9cc3fd114a86723f094886724502040b467313469ac244d62948d4a8c388d4acfe268b2bc2c39a6611aa5ccd76418a89059ecfc554c53765a42a2333a78549066b0ea3991199a565606ba64989d48f9194cd66121d62295095988d792c16464b51114b99aec3a8d1a38d14fc9991c7e167b)))
(br 84
(br 98
(br 158
(k 7 13 0x20caba6a177577f8999ec496b64d4d6939dc1c26c8f21c8911334cc49dca4aa59e7e5cd473c891c8529262a3cfd222268fdc4b1a7eaccc44b8974d8794feb291ca4eb0b25225f331e450cfe260f64b05)
(br 166
(k 6 8 0x1261e67707226524774ecf24c5230b13b56d17959174ec93839131e444e627585934466ca44e461de9e53d23227452195f48c918ee48e774b0d3333c88cbfd0b21d134167e6d)
(k 8 16 0x45c9491f43c249d844e5298d8d3f858930df6360c8cab27b27644d0612bb23f4712e15384d0d13439293dcaca4afe3b9197fa0c9d9fe136439714a5272f84c94a5a424ee522b329849294c484a4617552568b83dceca28eea992293838a99e4a1a3f3f2461735113948b3a2745848aca973b3fc948f61dd1f43c2492a0e9d8ef0536db497a8a4a5310a5c2e63752aaa22168744e7e45c49cec4acd21dd128744c26f534989ba3e9321cef2f8492127682949a89059f8df2512524a874a5271310bbf92f41d0b3bc7c94a2e4a492a1e12d713f426aa5142d9233b92709929d44ed49849ff2b2e9294c441d25a5c148f93134834c4e8a4304b0fe3e26c83348835846513644daf53498871264d88741cbd053bc24d1a7610ba49a493bf93ba98919d53b2167fa1c85cbd053bcfcdb5d)))
(br 107
(k 8 15 0x1e4af92e5d27a8909ea4289d4d269f2524fcd41519e9254acd5273b27694a3f1727e3688723c9ea36322a2874a92110f1f13d8fd44fe2332f0df3d1134f4c613fa3a0d0f1f097d7692aa9754fe7b294483ca549fa25475449e92344caa12a5092357d19b1cf48ca47253c9239f91924a8d2473da8ccc22506107834b88712f63a3a4612b7312e6b9dc7c52525ae91a0aa90a7ea1226a48ae9fa267b2949c4451e46496224bc51cbb5d5369245ca388325e5e8728e4c5254648e91b5197a4e3e2868924a9323e64d516ed64a189326289a8cbe5309)
(k 8 15 0x4ad331269d925a893b24e664865224aaecee3f07246b2a922b297d45479d89348c1273b48cef1d1715465e2472b51e8a8d8f8495271324a4de3aa6cbe53091214a53111b35ae919293311231348e9a50c24d76524914c547a5a471f08d48c4e7a1238fa549e8939f89b0d693abc4e3b0b041a363e2773d9a89f24c9ecee5241dfe48c5465f49246aca5eada8f3b1593d91320d0e246770875d9068d4487b21cfe083476a32f23b3b2768d49c7c20e3e54d2664d514eeb223ea1c9424e3f514ee5f29849214a41dc8f4a6af132529dd0c5c53bb992926355234948c6899dcbead6a3cf6964f6471f13d35a869d8a8a4e21e7a4a8bda4cee2ed134b0934cc8c978fc7413647975239e9125953d136932267e44c1b49598d948984a4616dd049ca60e4fc9493d989d61604ecaa9f49ca4ff24698c2dbaa1)))
(br 82
(k 8 12 0x1132cb214d454d1394c5d3b1169d825a794591e44d0f0925cac9a8a9a27298ba762253b0f647d0f09136ff95897a249a8ee7925e9f89ddce3f0b9ca8e6707985a4a0ef390873bd248fd54a4c961211c20e90a4c8b3c90e77468931a441c929c526254e67736a444d92f26c4a4874dc2e3e2529325243a6e262872f23f0b24c96893859132532b88a6c9792f256464d92f25e4ac8ea2091d465e25f514d6771f88967089d2d0f1f859ddba2432d2665465b172b294c2c3b92b3b12d25b5f53490a272985949292492c7258b84a9de76dd8387b4ec1e6a2205365449b25226cf325388690f6794a84ee3e9324695cbd1344c45aebb)
(k 8 15 0x12b1a3530c595a0f331020f2409ff2d2171f4691f444a59dd222171f4c98c338da4bd13348ff4843f415021049ac24859fe8126e92a27053c83ca270b296ff26e42e969893727cbd124a4468fb2126b253448fa0e1f9548fa6f0927a888aa54d11849fc7748898bfc859fe7f25e77097c4c97c94d73cc152a44c793fcd74ca4c968da3fd053c89305b499ba44cbf0b3fd1222449a269687a5d0d1376a22bad13761249226469063fca223e49448e267111448e26d0812d8667f4a95112713126abc7cff12f8fa0ad74ca1c9d9134984984dcad1388a55ba24c9da2649b460e9f)))))
(br 93
(br 79
(k 8 14 0x48c9b117919171cd1e9692326d5f2b2bebb94d4b62e8aa524661f1311e12a8d99835a268d0309ce6a95969135792952d261273b3bc1c23c56e2eaf12f8c9372d898a9d9d4722ea3d2428d233bcec4dcb65623290d3c2bf579f892a6c9d27ea08aad06a75b4ce2f130f654ca309aca69699c5c45d473d899a6ea78b3e83e8911c4ef351298ba6eab2b888795d493095889172461f6a7572aa98a2e54c81abcecef2b090a6b3b26b11a7a3e1e4fc9fd8c9e93d90a7f1324c4444ba5abe9491352ec625b4b99c5d470d6af9113990f27a4aa3d26444954f4a8d2e673b83b7412998c8cee44448446cae232324688c3dba26b2b2333f0fe9ad1c4a43dcf6231326a2343652b2d20b9b52c6609acb6aa9896c4c65b4ba3cce0ea7)
(br 74
(br 61
(br 107
(k 6 9 0x12b45d0522284cd43c879889268d26a113118b9fc4b51144c8fa1e236232b2922362282cfe46a711711a3ccaea212595a2f518793b45e0ea526a83a0a1de2e1e4e29d)
(k 8 14 0x44d0f3f12b34c24510ee1dcd23c9b4256ff416a2564510a25d9f8f33d09acdcbe23e513ba8c236668991744ca62571721d06246525254b54f8fc25073ba94839fe9189a102774182f8ce6920a933ca74839238f8871b53d474d223a5f4991310b8ea4c476a29ecd447cea9da2f233b90b54d3d27b1f24c91a2e774e895d1d372267f08148ca247e7647e2e7751b4427f197f83bc64918ef1f859138281332385887c8e571f24608189cfe172d246776889fccc958c52249acfe674705b52e263bc2e0ea710e5645121ea242d1d51c28b174ae761a49dd66932320e938482f9a4f20f25f24c5452dab88fc8e6e77519131138b94c1a62e44d2b43a0c8590f062cae1233cee3ea89dd4a42c44656224eb23538770ef2314991aa4525314f52d91cac8fa0e13b8fc661e1e6233506b19c8f349114d4222638fc8c833bc5d3add))
(br 73
(k 8 13 0x12523e5d22448e4a368ff23f0b48e7a0ef23419254f4f2c5092c8e1227b5788b5c919235163223f0b9889ec7d098eb7447c88b5c44c1cc635c44a0c8cb750e10e48e6f1341e0b491373ba8e4ec9d9965e4954521e2620c9b8658fa267526f3b9188710e5b1332323a48cee4c95317c3ea0c6543c4e164c4579332d8389da468e8752649fa3c9b8ccdc46a4b077fb4431555b390b26e3a88a463750f4463e29488a67478390f44d07c186ec7d0f4149894a82c1cca13d8c91968cdc4cd373193d34446ab67f077fc844666e4ec9ea1c9d90f0f8f93d234319e60e09923c9b7fcdcabc7c46861578794ec1da241c544ee43d118f857c660f3b2324f5111dc838fa1dba24a2667f47032d46470923f112724c952848834ec3daf35)
(br 67
(br 65
(k 8 15 0x8d839098fdac3b909689226c98c113078c98a275368125a2a64a3161287a944d5bb110af8e9139692d314dd25a98c1c32c7e2e194919089b9a81963e773444db744e936c5408879dc890eedd1bb1315e96c1d4a88c2c2262243d090bb174146ec451a23e95c5d0f4158a4b499d553126ab1c7d4385d1c8592d8489d4490b4890f4150b15ec510b3b93a9b409130a94ae3e2458b0943d4a2349b44d1f13622552d788cbc4c90b4655e465176c8af68846abc57b4428e8996b1656ff)
(br 57
(k 6 11 0x811024d1fe8bb641c502771353f871329354fc40881446425cd519acb440a6b09858d141c657fa9c4451250d13848dd5388ba2426a8b9c48e4d51787c24eea50ee9d)
(k 8 13 0x8ed1d1f28e8fcbd071194e8718ea8e0e2d73665f0f20f052da8c91f4c4816894b2060e57c27d2e7ea9c2c9693d8892d2232b83909444979dc1ac778487788c7c10288c5c96bfcd64ad3b3bc1e964c50f2927f8dd889574461e4467b2ba991f41d0514a8493b0f23e828d987cbc6e8c3cd6321dd3f8f868abd5157e0f0ba198c9f91920ed99693a13658535b992d25b17a5c1c8ba231fb28316bb519c95f0d94451f4d99c224ce689ae134d9568d752cb4958d29d31ccc446924b51d2a6430af47e3a96a05a2081266cb2d20eaf0a7528dd408cc52e0e43909394c46ed5d2b0175365b40a22752963451b251654e4d62745b4da22338b8d14645953335854c45af5f43e5f13)))
(br 49
(k 8 16 0x52e5b5111a4dc8f91246a0c8cad24651a0dd373ba6d02315492932552d8c274a53396923536544ff330529dc3ba8e3e0a4ab60ea508d95965b6a3a8129335a8c24839ae469314cca4a76d70488f2774d93ac540c14364fe55cd93bc3c1e48d4b6a29989aa0c4d8ff336ec44464ee0c58c9de8621e7703091a55cef17048c5ceedd41d8c55da29dd0e3e13c5f1dca1abc7f07740890a9450e3e81569a28383c2c12da9a67374d9334ad0608328e2f2b04ea0ec7378c86926e41abda227b553446c8be568d1418ff331a36383bfc4dcee4dc87a0a7745d0622e831de321dd178f89da2e9b9dca1a6e836881fe9688a57170b6c7cef376e89922e4c88d20440a0d5ea4d442663e60e4b6509e9e6762663f0f049ae851cad1a3f9254f49ea2553110ad92a6e90c15af23)
(k 8 13 0x41cfc4b4eb2b27e9590229d1b1908329cd214f3757b441c47f3990707262132831119f8eea78c93b26429e7edd12d5267e5c4ee31f35524a2ab33fabc66860830ea7768d5c2a67e1dc8d2648168a9e260f2830e6479064f07352c3996d4e344ad41cfc4b531898e64c5067783c2c4b5464b53f51e4611b05b188d52d0f0668314673ad85499491109388fe81266625ac1dd196290968a8c20e8e345fe58446b5e0b234ce6e35d1125a888e63ba8c6b8d7a583fe6e879194b51191a354699a3c968330ef23629ba839595b414999bb1106e8ea8f1dd023154b0b8985326e546667f1521b216cd9888eea53f8d7468a585a0e0f17)))))
(br 84
(br 131
(k 8 14 0xa5222890a541d0c88913331ba6893f998446935f4ac4f6be21d0d3343cec2b492d442b51a18b3b3bc7e964166e365112941296ba9495a623764a82a050e8941911092a9652872527b8991118c7b11faa974235112447f3d8a8d2c88a0d0e8999c5c29698cfe2652c9fa9743263132277b18898d2c2973f2be4294d0c9eccc0be43438dd3dc4cba1b2888ec41cfc899211e506770ee3fabe15aaf222794198c908f2899ee9e1fc29e0a9e9ec898c644cb62951141a1d130b14b4389d2354711a6cab488d3c894191124b3b2964fe7a892434f99bfc948ad43887a6e859dd3d3c892ab60a2349aa433d21e46e3c4f61e4c66e630e2298874d89e9a2ff4789b27a5717c6626c90b5c438ad82a3e964866f3f21e4d66e19616772e84dc152913d375361e51e8720a8997c1ae87a39fe834dc888ad35e7b4910e89b451293)
(br 110
(k 8 13 0x8987ba5c8c4689b8ce96b3c5c4690e13f41a3487b2cbca5a7e9594b21e8e21c2ce8d28d0f2b97841a27678bc7c9183bca4878f91f23e44e6f239fa4c9f947546bea686bd44a2dc55f5344665687979532b6a9d2c41d9e2f49024d465f0a33d83ca8c9bab72f499dca194335a1e3e21c9bc8d17478a31eca187751a1e573b146419514a6468b92b10f478f84f6a28f94d4a66f354991d4a4accd5571373d90e8b94595c244791a4387b2a61dd46879591f4dd3d4ae6b510933c94324d0e9d9dc3c27f1307928e6b4f8c89aca67a59d2925e989572fa1d261313bd3c4388798d0e929d8814d4632af2912651cec4189fdd471cc90911225a6b3f4891d2ba9fca6ae20cf6872421ee5243a9c2250611b4589c5e3f0b)
(br 107
(k 8 11 0x8348d3b47c43a4ca9a464a63e25ea5c5c38a1e7628d27512468f895a33170be38a1e76499e41be260df1308337d2e46226a9c5ca8acb2397895a8d174bc44e2e959bc5194ba888ba56a3a392597a1e3e224a68c72315a44c5c5466295a6a2a76f1ae5e87a49471535954989a3e525411bcbc929464fe2644c6f2349c24978ea369138e8a2a349fcf44fe3a718c83ca7e6d22646a3b191332e899a1c6f9592f48d519fcf51311)
(br 104
(k 8 13 0x4dd2b28e4ad379e9271d0a723452ea29ea3e4610e4748c4f4f7494185692198cdd27190abd94abc8e8629c77a793d13a0f2879e89da533dbf9c494a6a9ed2451a46a78f95d2474313f0c54fac8a791d343b877c9cf62621ca1a0ca5a6aa6d2429a87b3a2f1313f89a3ea4a9e630b1220f34b44cf650d134388ea44a2a3491a8e44e2e7b2629fa2e44d25978a750e8e878f83cab45d226448ae9d09bd2d1347c774e9ee920eea7a6f4b28c489127523451a5647c9a91f2ba1a1e762460f2772450f1f0ea9492943c4c899132b92f44c94c8cef3749c2441a468988bcc537a88f250c4f6874711a4ea7a4cc8e3e0ef3706947cac43a8e9bc7e770f)
(k 8 13 0x28d21041cfd4e4fe6e1bca3cde2e4fd4391c1455e5627b5d9a8a1a0a8324d3a4bd2324cf30f12ba48872d88724d5a4ad052474b2572f4ec24b18a0a7b059f88ba476312f48ed29ecfc438da4e93fa692f29b239e9a69213d9b9bc9e90b45d3a7b10295a7a875793f24737262948be4f49155e1626c44a0e5e8749c4c9f937a2aaa24c89a8a97a1d5a29689c5c91a76a4c953a4ec9fa773127eaec852915a51d153526a9fa621e53f90cf61609dcf6a22633d4ecd52b87c7c5650e498918872892b4feb2750ff43a243fd5e9fa068a42481928899ec9306f3490f40a53250ff43ed2424a5a5f0f3bcd53a4ad5b257312569f90292d14a58f29f9b44d90e40926ad2a298a745262659ca7a195729e9f0b2a24ec3e9a59c4d545a4d5c518f63aa9c4e936a79214d6ce11e53d8e7eff09d9ac3e7b19)))))
(br 64
(br 144
(k 8 14 0x92a3c414898df4da491a9125a9191f85848cef3f48a9c7f8a785899c662e2728d1bb3f077469e5229b04891f232d92d47c91c4cdd468932169b47c62d754511fb286d5158b3f2b28a8535259fa458a59a48829aeaf09b6bcfe724acaf15f4d1ff2d15ea68a6c5cff96cc442cff968615797f18a8d9fd1449449d167e0ea30d1515579f63224b412a647946c4d248f95e61483d245262add20d6492907535256287722f1f1368fabe2a91474f2ad0e224caf0fe53cb60e23e5347d578ff29e5b078ca64388baa7f4510b4bd4bb3a764ecf32dbc84b6f2796e9454fc8a9e4c518adda489db1488b5c4d8ad36949a2cfc9aa86af0ff3ca92a1cb64aa5)
(br 139
(br 110
(k 7 10 0x23f234cc7906692c4c2691f0ae4d1de26134319dcf28307720eca20ce642c6744a1c22731858771fd221fd0b4793b2171f46ab42171f4ad06216894244189885a2509438ad18a43cfe7721662a0cf2a5111494f242c95c4488c4cde12b41aa71525a83c2d0e9b)
(k 8 12 0x38c9438cc4a49079da3e99c643ca722753522692a515e47e62990d6438859bc49696878f830a0c85c4d235790f21e2524642cb2832268d2da8a88247e3a793b889c2c8f8a4c2d353ba7442ceea315e8f90b3ba6d224e5230713591f3b47cb3a3e83cb532d110691a269d9310d64d91f099681f53185c4c91cdcee52489a1c52e5b0b8f91310f1f0f3491254d89bd44871fe92546770543dae06ba89258fd2c1dd373713685a324643c97489a5a0a8313626e0a041a251b2d46697332664b53185c4e0ead1258988d488a29fc3ea0c41a3e8f03bd267e29292d2d1f3ca455a2172f0ee4ad068744d4a107254b4b2a46770833ba243b8691dd120ef0591d24236961a4f2112834cd0e53498cb627194e841a26af0ba69139968d37f26e41a26479052171337a349b90b419dc92ad621dfe5253185d4d36c5))
(br 76
(k 6 9 0x42d5350c3cc8c5a55385c4c438f21acb73b0ff8c8439f6264647944e0e9328e91a0e29ca34d6171f143898a7167acdfca38f96727e3fa1c8f93641a8e622637f4d60f2d)
(br 72
(k 7 11 0x8ab7454d1d89abc83a4c3fd4e6b9232630b3b90b83d349a8499dc6ba58499de5e0ef0b51cec6b92f47d0b11f51c3cee0ef4b8398c4d8d642e269c89b3c9d44e8da45444e12248d247e5e2b85829e171315e832a8d726692c1c99cac50e7685c7cc629cfe87)
(k 8 13 0x21e771fd0e10e3e9de16a305b1467785a3c8fa5a28c7925a8fa1e167fa6c4da169190b1394fe160ea5f91c4c44e7291a172f2d9094646d2163f984ca26f2f0fb1341a4c892264d897a4b0925a4249a42ea31923e9da9a24d458c93b92889c2c73969842272d859fe7956a349889fc4e162270b4bd3b2f8de46489cbd0e42c754ec42c969aa1c85a5e21e764d8f8ff4bc870f643c4c1ec6321e121ec6321c3e21cc2830d6439bc8985f3183190e61419e55e0ea438c6832347949828d0710f29d0f1f9a91f151a5c1e5a53e630b06b8a8831bcabdbe1644c6b87cbc544a8c2e9a1746b3ac8c3590710f0f42cf21e52f46cecee9d)))))
(br 59
(br 139
(k 8 13 0x105246a32a641a6ca993541a4610735227236887951842ec73544431946889d53691146216a31513c8e29b4392d495214690f414479467591ab4848c618e968790b212611e5062566bd450f37a221a26ba8c3ca0e6a1093786388a6d0b0e288a47193a88fc8c87217132263160a519bc8989bb454682a0cf649435cbd131061d6278f24a5d14b8cc449b9073523e89a0b2346a7452e929b8651ed0691848d75461bc8328e164de4a4de0e11535242b692947e6a26b1f2ae7ca989b25296c2e26246421c485a250f5d6e84d922692a27922489c1c95c3dae14643b149b92141a27070d995a6f0f12d28ca4b763e4552183c2d5aa5)
(k 8 15 0x12d08ed5cf238d64ac9d419483a5a4c8914e1749356a344386f2f92929b313a89ac7e1e0ba49a0c6f30894c4ce22266f4489a837d5e3f5126b0f3ca7455e2655e864a4519bd3524e3e24d3691037ae65e567a5c4d3185d4c4384ec65262345668628e96870de468ad1229db7a4e3e52ca32976309d378526cf3141c4c46a974f2934385889a761f2f11a50c23ea30bac90941d3749891578872245653584a45461ac4711f9a883a3f3543e86425074dd267914b9a91f4be121c44d8588ccf43ccd61e8d4ecec1469d244f60c54663e4be6e9d22641ab52644d2f2a2ad29d1a4a444d3a750912748d1d5293e919a78754a6868fd5c48522448f64851aa78584e9d447d3b2907b4ecee1f23))
(br 76
(k 8 13 0x15f4f08f20d0e53d0c3ea8627e5f59d439689104d9cc8996d9c7d49c4c50c53a2f1357a762cf1328f4396cc426d0e1e4879692f1e422536873888712d379269b8994344c8710e3b12389cfd4f1f2762a23ccdd2615e9dcdd2f1ac879889bc8d3b95bfc8b86b17c7120c2684d252714690759282464e34b43820d5952e3296dfc2b27196a34f22873f24c3c90ba1abc17d6785a2e94cb6424b49fa4e27072460be6b348872874714f0b48e3f0f)
(br 72
(k 8 12 0x4949fa12871362167f1366f4680ce17130d64e9cc42cf21bca1c2c8d84a8d0e1bca33d88709aa1e16a72169b2dc7c3ea868586f228d722e7fa169b3190b18d1309c899072f43884a534b44d3d242899f452e121860f3511e21d070b3dabc41cf61ad1310b2ea0d0e0ff133fc8d0e643d0911b0b9a9fe875388d4d91d2342361279519a48f93518e4644cae1098f84ec2e265f02c89f0b89a0d0e0e28597484ab443a760e93)
(br 78
(k 8 12 0xd72327a18445378c6831f49190679083a134b35822a0cf242e267b084a3297cad061066327e20e630b41e8642d2f1be26870de31a0e2e71341e160d71918c8ba0c893d84c4a3194bc8cc1c51c0915ca215eb3094390b27a630b244c83308833ca1d5f2d0671366f4694942d472166f21e53a2a4b28699cd50e19c6f0f262a168928e9aa1cf6424339ed3b27a0c709b2a3a5266aaca828726891a267b063a1a268757c7c47cff42d133786348d062269b23d1a1bc89a0c44e7f19234633091f23f2f0eb133890754c92a128e8d726c831f89bbfd07b9841c1e8f3f18cf293)
(k 8 15 0x42cae8f20e27e97d2e861b47111e79ac90b2132d2168f08b9e63ea32e90b12b8fa8e8e0f28f7fa1c2da7228e3242ca9c24653a9190eb1308789a5e9196cfa20e48e271920f0b13f8c9b41d632319f4c20be5d21c4266e89d4c41c9199cea9d8d720d0f3f38a4c17e8e348693d8871e52642cff216751157f88747e16934da2448e3e0c289895a2717359061e4d32d24a45e2647c7c2991e9384883859232a641ebaa3c2c21e171f53821e5b2f45cff22655ca78fc2d3642c859fc92a1c25f5924a5d0f251613474386b213372472531c7c2e31f51e2e91947839432b291c4c8c863acc1c1c4a7438c71f85cb48c91384913464e241c5326c8f2ca4d5a8d)))))))))
(br 81
(br 84
(br 132
(k 8 12 0x12352491a4b3524a94a8e147a2c5e3e8711f929ecaa94929345dc955c29179b84aca3494ecd24c491c952b1aeada174926e95cec1ec87529174bd2337c7cee13791c951f2266f26a65498751fc4da1c329a4959ae4acea7711f44cca4dc9bc951f4ba4cbb5d10e9183ba1d062771f23e4994b25489574ed5b4a51f1293b929429ec97a7647c9dca4ee4a54742a1e56dd276282a2c5e3e08e418fc958a4cad253c97482a4a419dd0e23e98d248299526ad)
(k 8 12 0x21d172568bbfc8bc14ab8ae9de6a8b93545d2b495ff452564ae2e2b498cf41d55a1d69a4ae7b4505d3491f1a6620765d94d761e4c60b5105d348874292914f2314e9bcd5262949a9359ba4c95a1e7610e87a4e20dbb3113b988698790f2b68b1910e8b8a7a292393c4e1622e90c960a8b15a9591347e168291f51c92a27412536d3fc3763e89c2c87a4c7b2087520a6d2161070b3fc7ea3a0a4acbb3d34836c3ca6c844b9268f92b0d2837fc954a79))
(br 69
(k 7 10 0x12f43a844a523488f229e6a9322e48e564ad4b3b26e8788743e5e51c9dcde4614e9bc8e6a12fa39bca39ec26aa7a3a1e560ea3dcdca3cac9692d56913190af94ab7138bc241ee8e1ee6256c91cde4a1949b25aadab62624d311715068e49c96430507b286873766245c43a2ead24643d2150a9e3224cad53c8715a9cc9c468f6af90e246932864f210de4195a2448352c5e270b)
(br 74
(k 7 11 0x28f0b3fc1227dae93948e5b1712d3c85d48dff2b147909198ba5625717508416726bc5d214acf28d06b98cf293126414f6a724295a161a47937836a448492f0f3190942c8fa5648a430f9d83c869378f6832462ea5)
(br 139
(k 7 11 0x165234b441a7491106870a4c7d152e91fa392d46ab415e1265a83958a4a0cad51626a528e52c3c2b452ce42b6d652d36261bc56aab4b8fc2c4263e4e66e958834ad0e3fc85244ea1130960cff1424ddfe1f64675568418b3a0e171f21e419252b8918fcac2461287cdd4a77)
(k 8 12 0x494556ba2bd1f95d1c525514954f350ada6f5d48a573b095a0c91528534a43bcec516be15a5f9bc4d262442b65aa2d2456c4c2b949a3a3f2b43cbca49571ae4bd3cd62866bc94ee63d5328b7d06648d944b6569bd1d51af91f4dc4287d489ec468a9a3526a703ba0eba96a965253ca59432b6931f2b32b4de772324a47c929dd4a2271f3782fcec52cbd0f0f13d948a725e87b1896a9c97a1d0629d2712da590687568a14f431aa72d9c89ca1ea72aaac8faad8c842522879048f09144d0e6315a26850a4d4e778f884a268fa44489064255a8728e539ee630b)))))
(br 83
(br 133
(br 84
(k 7 11 0x13f40c4c27a3b9ae8615a81899294143590f20cd28711f46531569d49aa040b6510223e938793d5340b68756cfcea3106b1473591721259fe06b41a6721415134095951c6d1059fa0cf74f27a8c9192068624c51516a99199fd8e264a63f23)
(k 8 13 0x4cd675241a526586bb31093aaa1e5255e1ed3a24c7b98a0f4b13d4b6a64f52d45849ca440926adb8846a2c3a95322e5291129458759fa0ec64c49eca49f94f4fd5e25b3f49d174d9cc4c4f4ea9516b58e524195a25b279c8aaca60e5244b70e4ac2441a1e6998842a6cb3a7e7326236a5a2867a938f90f10687a7424c839fabc25a819fa2e328709ca327556894a4c43ab446d268f9b45367247e528d488969b4a4d1d0f4287353d1347c8fa8f490ce5361f191458ca3f394087509357887489649ca1f194a89109b9ccc44fe9e2465307129b89492bb29aa97329a9ea854f4fe731311a439424e457a5a499d49ca1e9fa1d031945c844c69a4c65243d319e88d4e439c3c4ea62834395508187c6448ca5399088790948a1d2b35))
(br 145
(k 6 11 0x4ac344ee546568124215351959d4408ea732a2468ea82a0c4849595885256a913945953131ae17cea9584a0a7b027353948ea4955313256120214ea8b89c861e4860a93)
(k 8 12 0x494998da5946556cfc6c9524ddae4fe4b2108d4f6e26b92d9c8afc1d0e424aaa7b0543d5224483c146e95228a6eaa67b0f90ca43984ac6e124f443c849587cd45489c9cc838792d2bf4312bb39cc87952838488fa56a5c250f9486ca53071b32520ea98287343c57d3790a12d121e84aa448895b0895a5884c95530515294883a3e8713d54ca61e52c9584cd527470751ec933b90f5265649c4192719a58879a424e4b0927e2b49b15a7320e862be57194387521c57cac4388741927190f643d244adb29289fa1c9320e32819087b2327512b3d8774aceb3d0f63a875498a7cad3f99c8452456a8f3f92c14998d124e8d9dc496c73f41d261dd3f092d1e7e9591d06875487325643f069992b4d85090a879644867e103258da129125a7539a1c9f854ccc509ccea29f331ce567b0a93a88587a4d2aff)))
(br 87
(br 130
(k 7 12 0x13d2e29126e43ab4a39474e9222268724d5b252524c54125e91cf62624d4714784a7a751fea392f51d3a830934eab64b3f24620ede25483a38379369ca066209b40d24a5ce47f8b095a9cdbe46a3cde4a1313baa46c9414c55353839392b4b892a4e5026109ca128bb7a175305693739409394aa3627171164a94d988712ba954dc4a90f4305d38a6e2352a93838a993b12298d4d27651ae49906a1d1e4b21)
(br 133
(k 8 13 0x28f4305d379263fd5717555242a495721e7ead27e4f6af39a1818d074348c256869187ba49399aa5c91a8620d525553b4ad5e9f19296b68914a88ba4295a98a2d556d0ea95159909215690e8648490d5435d1c908754ad945ce421ae8e4855a5d49c1ca5879919491173aa542447537d0d360eb2f4d450a944382b68a3a9dc8d8ba04908a5234758b840943451d4de1dd0e9515a21e7aa9418524a4aa4959e91a6327a91cfd271f12a29b315494b2a6a5a4d5a4a531489434bc979559fa0ca1aa623e7f07438a4a9a9ea4443ab4254d643ce44fe3284aa6ae2b54d2da2b68a1e69a22eaa5155514b4d9c9844587b0ea9c9bc98a5a9ca0537532324b6724a88345a362f13)
(br 127
(k 8 13 0x1229304f49a860bb4312f23959aca19233a9233d9268f0f6a193749a6c4de32286872e88e22f2b91a0c1d6863d9434d84341895a5a56e334b106b8aab218b9dc8da0e9b825cee47cae321372ba991946c7526e860b24dd2224b373a9ae4626c8f499430938ccdc9591ca189b9ae572341aa40bb2b23c913584dd5a9b4aea611b549ac54a5643a18a19512b5259b9ae4613c8f26d260d331049d6e4297c944ea5aa194327e8bd6d5a4d52395c6506810ba4883cc951946cea1749126292af61f53d689d68626e7527a40a4646086631554aceb434d9212763a8d7474989baab1911c46e86465179b863959741026b22e6f95c8d0695)
(br 132
(k 8 16 0x4ec47e5b2327224c5693a5295349d5ca2cde4654d458bc4c5bc9391845d474e87d489ec933588ba8f233cd2c5284dee31326e8f92c1bc674de275349cbc4be26478f628e97d0c2465f133589ca8695cbd068712f9184e6568754d238b9dc9a841d1cad22e1ec9351e466ba59172fe24ea723899132564ac5dae92520d3b294d50e10e8326e931064395d2b68a2472b92e548f887a1a467711349d4e5ea9126466462532328a308576cb6f56ea65751b17898a3aa72b44d0e4ad175152514a4990e7d22e9aa344e66295a2648d2b92d748bcb65e8b046cad134591b23535106a50d6468ae9d51f958911e46926b599cc8cc615d959d45746123626a9c5c4191a4b48325b593ac8cde44c9792f899ac1762e26a92a465e834384e627571a23aa72a3c8c20e3691cd52695)
(k 7 10 0x429ac5164a98a32951b22cb412964a2b6334b086ad8a8aa44b90e8ba385490cc753045a5745b78515378cdbc246ae9b9aeca184a9a6ca9a2eb713226554a52ab210d71aea99092168a4ea62b69b921549a293a38a992b4ba1d3d9dca41ae8e21ea62553d2444aa42252d7aad4c689536b84f55294b5cbab2d1d2735)))))
(k 7 10 0x930ea49c8c25a711e50e8b1219488fa4b394a61ea50a197a4613d4e93b4bd17354981766a938388fc8c871494d65e9384aa414b352cb21838a5ccc94a622b6cb5315320d0e56c25058b91f2a63b90a8fa1ca4a4c43926ad4165e9b)))))))))
(br 82
(br 127
(br 98
(br 149
(k 8 14 0x54a1ca3554a492f1132157c9459d4697a42485b240459953094855f4508ba46c7a58a7acd4651d3390cb42a44ed52b3a8d2f9288728e5a15ea9141add245c840a86932d202688af54d16434d27646d7248d893d857c251a2ecb325a4ee9246db2732134f48ea61b28d15f5325a3c95287b38bb28749246af29e91cb696504d9246524a8c249b41ea64690952cf695276579090f243d3784ced2d39909a7acca68ee53c7b122479a6766caa54618e2ed061525dc3d1b4dd2441a36af97cd46e8af2850e5d55d5364252cb7a97410f6349b29daa4a4a765253bbaa42b35189ba8c5095e830d951a6e5f29)
(br 146
(br 81
(k 7 12 0x3c97294cdc45d3724e8bd24ee15b379689ba455e55d4728ea9c5c455454b68f37b19714b4af24f4926f35a1893a447f20e6f15a1bd76112692be8f379dacc57a929d8af5260a4dcb95262e2bd2d1673b9088797648d74ae8699dae5499aa543d83ca133545cae1fc5720c9114d418bb4d9a6924249111e699d829aa89ba84dce1e48cdc80a3d26a9)
(br 144
(k 7 12 0x2b6b39da8f615542cd5e15eb39da5a54d3bb6d942bd5a2775bb6a5b4125a576ca2849108f27a069a277652a657d046394e15ca7d05674d2672d3cd244089326eaf2ba5e4ec57da51a46c97a76afae98996896aecaf8285da4caf2766392657ab52da0a24a08b39d8a9a7771535419684b66641dc542b91762ee763e89dc6c3eabeba167655a45dd253b07d59abe9aa9)
(k 8 16 0x106bb26d02895244fd3751e12424f24495d1223ccd43ca055e42529174244ee9a929409e67642440a265a45c244833b9a453a2e50d332b52da3d4ca7a525694f46e9a96d0692b32f6919574b6e21dc9da850214249cfc968ad24676b326e121333ca9c9ba48a79ed41091aea3652c707b135123373b8879dd3753176b6a9b41283574989ac3c9131ca398f4f2248baa29493f4cd769ba4849a7e9a922b3112bb9d88f106770f68957aa454a8650ca7b3a1c5493b5c89dc251a0f259c24b99692d23caf276bb096dc68e8b880acd379da4c31d1a20e8d4495287b382bea6b326f1710f2449dd3c9b59c241068d59a244fd2657a122bcae9f6a2a91521ec8b9deba20cbb96d260a236c4d849dae453e8e99d24b89736d01a5773b5ca349daa21c4913b91a2cc775485dced735d9aa540774d66eaf4184b6669729e9baed372f)))
(br 155
(k 7 13 0x12d051aea9d9a8a397935536530f071969a22c24d95b49254a487f5849b9aa8d67150a4aca79569674eca11674eec2792e4a98e256a042e6ce9dace5b210934b5510bb94ced664d5275488ba4f3526b054a8a39764892a15d48acd4394a4f350b2cb676177511132d82c5d4624c4da8c4d52651c9e9628cb9a4c4a51b2d071969411e489569d44cc9396a86430722e9a92359d4610f94aa517a58a926e5edd)
(k 8 14 0x2162533554a8c948a795335485468f085a4e8aa42936389a92d9092ea325e4b4a145666c7a789aa1d0949d1524e949292566aa3a1a6c9498e22a93cd52a1cc40a0c9327e3647b399061d4a199d3e42a712da489dd4c8dd24f249d5226e5223c49e6a2c2798294c2ea6d2a4ed2d4a52751893d6d3b0a69e52649e7696d4c3c9728d90acc5d863a2f2d12d848bb5c92d2a4b9b3cd52a584aa8d92a489a0ccc6c9132d4d4638ad225665049154c9c245662ab2763ca60a1765566612a8d49cb5352664ccf62446ca9d2727a585d9222ec914a8a99483caa5291d49193cd43a871568aa9d4919aa53175189fccc39a66a728c4483ca9db24a4892bb35b2a4c9fa6aa2824d1b3f2b741b38a33aabc598ad2492926651d3cea12aa312a29765506f27910b4aa24a0946b9b3cb45690129d292e69a31caaac33311a9396a864307))))
(br 96
(k 7 12 0x11d212879094cd2a97c942853e57a6e29643d0c8e95a7d2b64958e95a853626659c9f9fa6b05142475a24752552e860a13fa2c7352e568723a4e60a0e224ca31d8484b4e71d4ca554e13254c744ce56872b6999529ac151f01099ae49ba973910f41968bb079538935d9274d4bbb3a564a31c9f88f50e6aa7053976799cab60b07)
(br 99
(k 8 12 0x24e2d53e734cc9327e456674f08eede5e2d4ab96a56c76974320a16ce61f526a7a86a711d4a8b990acc285264a899a02d190849d275b13fa7ab7871336885cc8603730ea25b3380a5d361d5051a32153c948e91d3d91d4cd2a2663dd2e5229da25241124ca563a5ccb6032b13388888a9c939a849a9cad96888c9c56cb525173150dd49d9c3d92624cad96d2d2a1f5252860a19c56a2ca491254c9433916285152cc9fcce4a96ae64307)
(k 8 13 0x8313e4b5154d52aa7099c5642254236669f5392d56c1c45841a8cfa4d51728e5a9b827cfea31494f9435189fa54a32832156cb44dd4190c560e51d3b5349595f90cb450c51a3e2b3580ae424d5e21492a25395391d25249d4f4341c29e5250cae962163b93e832569b9783bc94974bc83a4b2107592a9d720ad5b4a92ce4e6b6a3a7f359d89dae446d3f2eaa69b0126a29b359fccc29a94d94a6a534915a80ced1657c54b295e95c7566d1))))
(br 96
(br 134
(br 84
(k 5 7 0x1375dc8c26c830f6775da4c3ba021947753d06af22241a16bf)
(br 76
(k 7 12 0x101499274e6169b09ccb616a7009b2696736aec9d96c2d7e48c4e49a3495f0b539944d9519a82ce51ea2bb96c2d7e0d743926611264d538268a72fe8f2d08b85abc134ee9380a544990e42d7e0bb2d8091710631d3649d2d5392d5fc2e72a1)
(br 60
(k 8 13 0x53a4c53a1449a22aa829c7749b1442ab69b3312657aaa20c91d5cafa6cdc538af1275315f4762862a4e6e126c52b6674128e51c85a8e8357846d44a8d050b48c41d1d7648d5b51ca3c0491a8ebb6b8af2350128e91aec57c2c85d8456e1642d7741569330429276ba58bba0c2c4989f31e6747216a3a672353cb44cd4e49e028b8298ee672ec1ee4ed70c551d1d18b276b8d741c93b143ba0e9553d5d262be93c0493c2c85b1c92aec27d4792a2e20f0b1269f29e4f575094314f0b4044958a809555e23651e4e50a9e222bcc724c297130de41d8d378baec539270a78dd7d3f0117654d275b10731d8a286b1c1d7624d5350d4f4715a5389f31caf336a7a88ad29d1656d612c39b50c2e5b39)
(k 8 13 0x1272fc08b41c8d5e1dd26c514d12725ab95f0118a202771363baec234ce6bb1c6b885ab492c1d4e235173b90135d8f574991724e42d1ac72168b5089326f170e31d5792717653c1c11aad26f475dc5c2c3012cf5ba9853ab507a3a4c63aa2508398da45d844594f5bcd8a89174331c2e5a42c998a11853e116af4b4ab99b96d4616a718e20d4757845cb4af14245a0e1611744ccec724e2848396a9caf49b145098e458c725aa72bd26127271363f926a1032d865aa74fc04d339))))
(br 154
(k 7 12 0x4a427327498715489ca6e938bc1c2c3393c95209329e375daa8d79ba5462a120ee48d33a9b16723021dc93ae9c65248c9f2ec8b89545d73498d72ee7645d5ec546894b5c127296b9c42ed269db153b250c5ada862fc9f2ce9bcbe1e35c49ace548d74fd5d3b23435e522fd529d12a54c9f9494f59c59d3f750c6b3d86732d939712748d13b99a1f294e64b01)
(br 139
(k 7 11 0x84ab2a08af2f3514cd6f267679c8af4e6aac5141ac89351d2d9c8328f6955d8655044e58b2d4ce27370815a539a889b44c3b9424726f232a42b49b4dc9596aba2b537a3ce58b25139928accb41172d3c953412ae9d92a4dc4dc9492a6f6126639ae834a34506a31324e5b3962959046aee4aaa846aed0b3cce55b07)
(k 8 14 0x5545b6ae5455b53d6d96b14129264da4acb62614793a5f615563b0120225e9389cdc49957948a727294b5e46404b9a76c52764dd2624ca13cce4a993c946b849672c54692510baba773956c1c23c8b80901438c518b2f1256291d2732d80c9c9d92d8094b99c1d2624e8e89996c04999592665b0785d9c1899ccb58a24c4bd27139b92d10b13b4cd3f5550ca60e1af231334ee0e930c591a9e4b5d0932b699cb58a2c339094a4f3962aaa93838d7226c548e6e28f394244ed8a50ca64a4a49c8f25358a49c69508a72fe8e9788b59c4b6b6a1859b44da3a474f295808b6ca4568a3a9cbb9ca53072524b422c5b20dae4e64a49542692724b4b6b5e52793692b014f9252770114380871a08934ec49a769d92b15533f))))
(br 90
(k 7 9 0x8ba4c50c1c87a929fa6b0109b224a18b93548c7786b5c49c6304dc9d420d31ba4c2e1a25e9dc949dc0489a4a4ee3a42e1a8954afc3689ba4a6e15d94c2d618383b942bb2a2a3a4c5a67e51ca3a86a224f3f9ca9e1a0a99d9f4a114293246a792853a4c94d2493a1609fd2617293e89986a8602c7)
(br 98
(br 134
(br 145
(k 7 13 0x53ca1aec969124b692ad29ea185d9ec8710ea10bb35cad9ba4ee653c2557624dae56cdc565af3f2d343ab94f564a7a8689969352ef5d14f224776ba1e1ec3bd4d77892be9a9899f857cf6d7a7a876106bd4e5aada4d445cd2629e56d665a1777726f53a4857cfca7d0d374192d56463d2450ec2a79a54f470f65389355c1dd7653d266f33)
(br 139
(br 164
(k 6 11 0x1dd5b139a8a666913651dae89841b5d134ceee7b1615d95aa38d72ecadad97d51e729ba675326a25a9fabad72ce8e9989ad6cd74dedf4115a998692de959cab70b)
(k 8 14 0x106bb21646a6c46a82b313346a964ce824cd2528eae7726e3d9250e32d46a164cc711063d83b936bb35d1b25a0a4c10b46d2c598df4796a6eaf15bb088d5855a176b8aa73708d59d1e4a55cb0859d1e4a56d2556cb682890831e4ee2455d4694622cb8c9c59d1ea685893508d74956744c2971351d0b2a9534debb7357937167533562cea62ce4f772c6938dd072270b1ae9b93759d1e5a2a3252ce5d8a348a54bba66b7c4eaf3915e2bce25092d5744b5ae2456747a982452b618586ba6e59d1c721614a906bb2169b282b315b4dd5a45aae7725a22638a347ba089556e16930599af6d44e5a9aa6eaf2725b65a3da84f2282830b9d1e6eb3ce42be1626eaf50d345793548941ada8f6134d6485947a090726c8394677ab9414d4a3cdd5ea9))
(br 133
(k 8 12 0xc729c53692a1282af8a094c9b29cd24aa4ca489315f7328f499c84eabe6b1b0755cd2a60421ee739225422555b49844a675d2bb5ba4c84459472c33950883ce535276af2718756e8255d4713f5da8e29cb9c4c1dcaf5b569e6b209fa2cf3610b9d5d07632ed4705724eb6ada4881287b306e8388b28cda15ea122d1a6915ecd8c61ec7512e50a0c9250cb0c1cf295159509074587931d2e1dc8b51d6e72274a99dc9508351a2d132d)
(k 7 12 0x1210ada4c4c564f24b67254c9d1b16d839574fe2655c8926c8b2ce5a2cc16d0f34a9e364fc6b95b79166928a32cee3395664f51093b5d0724a4acdee646e922268dd654996d6c90a3693ccc4d4b3b98952a6ae2b373908a313f2ce969aa365a4861e0b3a4d8496cd6362db534b4aba9c4b53f22d1a256a6d7938518d729d2623543250a792ab258d439c9132d16354d35a4853ddd3596c6d0f14e5fc9d0f47))))
(br 146
(br 139
(k 8 14 0x15d135aece489a6b490f69794d34d84b6d04a5a6eb6a4e27281a98831ae813d8b0b5e5e2249cdcd61a0de4ab94225450a06f62c6d74de464dc4b503414489d08941d772d25a950d7a5a6e9f91397d741e6c3356c883d5cad08d226e22ecd915a7940cb4a98b9d4f2e6397f5cd3f89889a6f231b3532e771b1d76722ed0f5342a6afae9f459a1e55d769d5492f1ae247715dcb491a5f5da4d444b9524a97611a535194b376c5d842051a5067250692ad6b89695b37419371a45255a226da4e65b411734ed2d4492d9ca3567470ee2cd124ed5222692276a93643b9494d97428db37b2264194159a24de28297aa54911a549616cdec2ba824dc9b9789551ca346a25275b)
(br 145
(k 6 9 0x6cdcd4faed453328e51f162b62614749dcd3b9b88b1093b9ee9ec713f448aea9a9aa8c1dd06bba19534bcd9127732266e51ca331e9ea9)
(br 151
(k 6 7 0xd95249b936931b257693212aea4926a904da1d424984db644da4c9fabd5313054b1ef22a54d2753b366d327)
(k 8 13 0x109ae9a43c944285362faaece457673738397311a96ce64ec70f6226da878a726e361e55b3664f21157254898393531c146e7373b90f49ca4974894daa4b98ee5854e226a79f9635ce6e29aa0a1e5d2253915aaf0d9226db73838a94e4b695b5156c1f49db984e9a49ad06c2d92732d93acc2eea6a0839a9d1620496a246ccd52a63857c1d522355b254a90b6b644fd51b6dcea64b51ab31062da46a554e2da9b9738394f53235670f0955390f235671b2722b5ae272a759c9d2747176458f20bb40cfd524cd8e2ba4ad4c9faa4575339c8488f75d94952c71535997d15e48d7672146a9ca55335498949295067ea94388b0a4c8499a12a95f8a9579ec20e5b26b3759a4e3628c31e0e6b966272b33489cb1c56922b346846ace82932662a52151933639ee4f3b))))
(br 137
(br 139
(k 8 14 0xd7103752b34d2b49b8bb2b65e534d724644ab4a88ad449465b491265786ca967f27e4d98f83a88c7b7a662977158c49dcc9691ad95bd339b95941d335bece2ecb3173a694d46a845da0f2d08397abcb9977a5a9ba10afb9973aba962af670fe31f0773a88a8a352f99dc6f25f450c2d331ae2eebb968b32055b511362055aaea9a1d26685aa36fa48aea84aed4559aace4baa9aa49334dc22c812a6da8926e85899d9f52388abcb43cd36f3398393318f57524a8abeab41)
(k 8 13 0x1e4ad12e6f25291a5e871294fe161bc8797894c2d2325253e462565f5d25e456474d34d24a48bb2394929abb292ad3982850f575755b5267225c5f9bca4a1e5e10f73296ad53e472d1575455b9c939939394cd27859151d49191829e8279424b9d74a5d24ca2735d4fc55c46a567294d4e0e0fe4a4ce6d5249c939aea930b4bc2b680a56722564e5265224e9fce4955248785a5e794da4ca69331b257cbe7e1c4aa92218ec7aab2f48d7648e1f5d2476d25ea7d3692a90a0974aece5b22db29a489f9761e53656ce42b66e93a265ab3))
(br 131
(br 139
(k 7 10 0x1c49ddec4092228eb60bb96d852a2cc9111aa0aee6ed92421a4b0b66824cca354f22143552e89dcd6f7591514ee6e4dc713a922a9024cdc96a56c20bbb085195d4156cdc276ba409c6f250552892ce4b6c224ca32cefe2ae8d2a23e9519690b54d7faed85554a8930519bd61aea9ad90a5a8ea2a3cb66f39)
(br 157
(k 7 11 0x890b6aa60256913412032912b391552ecf20794b547279c8808e279312256a7395990b0aca5537aac6c535472754cd4126af8d93526a4ac9d664a52754cfc4d47b047a4eb70b9488b2667b1ae488adcd4959ca4e4ec7)
(k 8 14 0x968a71c5425356c1e65a57891405468b25258d33969331166f50b1c54e7215f6d1b244d74ac9132d908af4b457a5b399aa544fd27ab92157aa4a1a1614685c0446a5a39a9d1651c894a86c974712554754a1c5b5664d459cce2a4a429d37546af392724e66a950792b6b21e4955467217539255b2b329a4eaa64e09544a72b315f358d89c8a39b94e5b55d4ab64a5a8224e8da44792a66a1ae8b534ad9f95d5b4ad9bdcc9fa6eaf9085d24e792b729127b0927adce4939460ef2728ca62b45cd5b93ce54e8b1539c9391464214657ce42e7279c9e66a950ba44aa6164b55b153adb5ca714e226ba96a6a95045c8546a9056643734b51a26e9a95a5d12a8923739a9ace8e93)))
(k 8 13 0x2ec4d98c2ec9d44936832724e5535b4fa56c8429d27498b9a4c9b0723c9211b6725693625a8344a8e2e8b24648c9336489aea5a54d2324c4e51a5e5494e65a8907f49a6e2e29e91d84adaa35925b499aa5496947a9949282a8ce5269385854f9d9ec9c8a8a8f73b0a4e46c7026cf34d9088326d5254d2f0ad53a2c95286a9438714bca3a6e94acca9a6e97aa4b695a26ea72ba5e22c539367946c85261375b50c1dcbf9d9ec5fa8687272272b39a89531d358a89c9e49ddb4ad90a4e4e0d748cbc53426e92b0cb65e2fe767b12a57a4c2429cd86761c4ad174b093739a9acc4daa63629c4de1c5f9372f56c56d4351853093c39e54e8b29e3c9619692723493a932d9aa54a494d1a6ce13950a6eb6c7136a788f26e6a1365d4e82e8afa7c851ba6aa61701)))))
(k 7 12 0x12f55448d17a9a8226e5f4904acb44ad8452e72a09de2e21e865843ba566a4dc94a494920495a883da551a57c96a4b6723a3b8feaccdc0ca952b91d49abe495531759c4c5064a5451a24c96a874790851a4a5750422682930a0c5e4a96a764fd369f59899a7d4f0712d9ba1e4e49f4cca9a4859a5ea192f4d91b0f09599a870b908a14ed1314390c2e7e0f2a8c3e6b01)))))
(br 96
(br 130
(k 8 12 0x13526a2cd4f474a4a99361375393a6608d2b6b69b14b49a9ea79f846a4c564cb4993a96a9e6a4cca8d9c99a9c13a89a8d1cb39451dc33b993987c9c53a8e93893ceece24ea3c96b73f24b3559c0422e9ad64f22bd3354851535a9c05292525d98c49477a997626ab32ee6773238969264c50159cd49d92646ea699db4368859684d64abb2da8dc051b732d850a66930ba284b5214da54c59cd51b010aaaa95398a74de12d4fd354993599c9e9707)
(k 8 16 0x20f0b4056521680aca850934292923b0193d54858814993310329404da11f0b09dc3d1d3595f0146849a9ceb35095a4e85a9ce62572351d0b27628656476a701aca1c9aa4e49c2ce33350af95c760248c3aa4c88a86164b52b2168ecc493a3b0199a548593142ea64ac98a56a742e4647411f29659291d54f1914d8ea5331111969199ac1d264b44d64e8ec0531252444888cd4f2b99d2c475261429394824a42ca6b6934cd3623b0195cbc95a0e465074990799a464ae5e2572343933233354a9254644be4a8d29cb31474a91a8894712b0196cae3a9d2164b66623221f2f92a5b011370b2674146893a569fdcc49d2c5994f4742d338eab42329329c88a766a202b34ae3a16c4e8509cd3380cac4dc1d0e12949a6e5eb5))
(br 99
(k 8 15 0x4f51d09988848ce70b253273c8889d495a7b293591d263350ea4a5424a9ac92a3a2466a4c9e44f51d4ac55a2a723a4c66a47494d1498cd4b2854e036720294cc66a79a591d54ca7ca4a7a1694a669b4ae5e48ca110a2ec74a6a7694a367a43a0aa907531936135419d4888889d67a999ad4e13241e2e41e6691a562ab9090a3b4b23a8c899416e68380893a0c3ec8e2a22a99415421e4812341cd02d142ab41d4f625242c044aa4d2b41821602612564467a4060a439d498a4a4a5ba4160212add83a4d364e4509331433f83c154eb5)
(br 101
(br 86
(k 7 13 0xf2a2cfcd659c643c9535c92353c948ccb42e643152aa4068a485314ac93d1e5a247218a9454b45991990c569a9925a16690c9e2a49493d1d0216653c952d12590c551b414140d659cf53129e7e2cd3129e562568328a466cb4b14b5494f4711a48d399394b13a53cfe333d13315688a289fc9d1b3d137310eaae94b4f67f192aa42a7a9792751cadb31d)
(k 8 15 0x10711d68a544c66a48d322ce8cd2c4be975324a95a632324e3a9d23a4d5b282880a3298cd499256a59319186b1529ad1d071d0549479acc51926251cae3ad94e88a9d49a91a9d20e8a9bc95a3a8c9474653b4b07d9592b8e84c66a758a854623352354b4ed4c4693a4ad311074f519a5a766aa31254748ea32449194ed8c8ca3b739f8509d4892329aa2246a765e41c2f51e568313535aee5653122b73abc8dbaaf094a3235c767a2333513b46cf48ca2a43c4cc566a4ed2b21f275192922a4d52b879e44d51a3891948c44879a67a4ad3b27a34903354aa742527fa887f93a85bab31272770788859d1c4ccc459a764cc666a24f53344a381e52f46d34998089923e321c49998cd53ab9))
(br 93
(k 6 9 0xa34549592b4cd4f011218892129e0a5ac1c54cfa4667a8e8b319d4708f46a3a954bc9da1d6a24659c7459a4d3ad1)
(k 8 13 0xef3524a8d15219e3246893949194a42a3353b9869e9b1339393549e8f2b0dd47849ce4fa11747c651a8ea5449c16d0699ca48d11b99d3d2b4dcbc2764e9f9312850629c9d958b392e7309ac2ece26257cd6968383a1caa89d2ae9fc65339a8808932bd3b358e8b510f4ac9aa3251535292ec7429f579a9192d48493f8cc945acd69a49c9ad5e5215b251262153add9da367a47642b31ba998dd23e9e83812a7d4c507072032b57933266918d28f4ae7614f194bc4ac5532203252ca9aa4b3b4692f4b48bc5496a2b4125646453eab2b3a92f28d6a8ac44419464bca30834ed56562aa7b18c5453aaad353b9e829d3d41c648ca3d1a4c451a3252d2f43eaa28f4d98cacea20d5508d4a92b51a3d315a85aa0ca326ca78acd5b2b9))))))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x20100088000000000000000000000000000, 0x40200000000000000000000000000000) :=
  (br 123
(br 154
(br 97
(k 6 9 0x7fa5c27536a52b64b94aa315f52dfe94ccc14627ab59e0f6a927427ab6b61fd171d43d8ff4d95b5b09ecf52a045693614d32a6d2e26cad5292927566b114b4992ec1)
(k 8 15 0x29a42a449d15f429214b95352516b11fe4ea943dab69f11e52d2b58b044b93a535224ac3928b71588939ec2453b5b4fb14a5848d251623c8b1ed1a2754abf1223991ecf23e2b225e535f123495984e502ad07323d22b309194ab2578972b692b167846539a28ad9bb3caf9453a99eb3139565027f93b5b1fea2a6f4d62848acc23caa40a3445d02a55fa6c4da524e94d0ffa1a6cbba9b4b5888f046522815694aaf6794514d49d1e516d67b14d47d2d82514bb961afa3e93dec8b26c5eca4a4533bb88fa6d2d7e930ee4d853ced2e529295982455a811ec9b0688f681a2d6c525374d9499dac4a9acd9e534a989d45b7499acca6a4ca68ea2fa9bc7c54d5676a55fa8c28d5a29cad4389d2a450c48b3d02ad498c51669d2b459a9ab79512cea6a94688f2b24795a2b503532754acb))
(br 148
(k 8 13 0x2249711ab523eb113626c8b58a4c9ba765486eab33ba1a8c7f95fac9495d53d169a6a7a6927b71c491f11a4fd5c5d5374349cd652d2b4bacc09ba1d15322767f449454b8975c83756962d274312e7d569272335944425cadac8b588a344cd21244d22368a2bf438ca4d66cb13911e206ab5746881498b1296a4a4cad598236fa2c527892b69abf08b5d55a1d5722977b286a5c5c8b4d8a5b2cbda2e9b07b4d8ff5cda52e13349aa445a34a1c642b575a185fd5c7ba5a6d6650c4ca6c4dab432aaeb12962b48dce9113fcfea9a6b0c4ad362052226c8d2456624cb3132408fe1251b5f1454c8a330d0252d26266b3435a85729e515593ea0440932a5a764f4ac4d8a3378bfd154d21d262b89b4787f5844dd150291568a6aaa9b08d2b536914ad62cf)
(k 8 13 0x13930c256b99ec5c4852b9e85ca66733b14b16662a975f96a2e12e2051615ac54d94351cb67613ba49174cc86cab10b6c844dcad3257521183450b94dcac9592b52cf62e29c8b172c3286a308aab516ada6c8a89d9c85fa8cfe274734da9459545469574ae2ab19dd64ad966608b1285194c8b12ccaeb044ed6e9218ab6aba439193044ed6eb3495444c9461867d2b2afd7582265592bb5f59d16663048d2766e514a2a34acaa69d1fea293aa9d76731125657ca59374310a3f89b56b165a4b4619fc61a6d4a0a9b59575169699b0d1a2e52b8b8ad2a4564ffc48ffb692da1a645f6868aac45fa6e7f85fa8cfe1fca34f539548b9172994da9676133450a9a8cdcaf84c9acc332d8a548b12fc35b147fb0ccb46cce234d)))
(br 90
(br 149
(br 77
(k 7 12 0x2a72922252a5b4164c4c9391ba555ccba4bd5f52e1c689325894b6316eacae631d29253391733b18f37ab9731ba83b1f87a592f45c8ba5f3b18e62cdc2dd862e52968d7f066b0b94393e21d2788929186714456213e6f3fd11374acc553222ec713b3eb0d4a7f05cce54a27261ae4ff12ea525ab1a085ca94992c6b2264a9c9e223747f93e54a644f9a28d94d6c2a296a7c974558a34cfaa7)
(br 89
(k 8 16 0x42a7cd30c723e4e6193913a5cc9d3f1106f52c379f4f65151e56d2e56d5234ca292b27445296784e6535b139a295b94b4c88c9d3e8107b8e8408f7454bd5b0f640ae47337899a3c99a5a60ab67ba5897c752d428add053b12b1d2b69d15b33e83452b64e50755e8b2969895514ae89d44c464e56c8e985529908954a941a6954bc7fd6c4e65ea5ac92f2563a4f5271333988939186568c5274abb4cba2aed335d152f29699d6e528d)
(k 8 14 0x9d1f47f19e45ca9ae9332528bb3d028f1525291a31440a359e1024cb14a9252a2a366621c7b1033b3fa5c3f91a23a94c85024a4b154a9c29676454dd8e8dd9487f2343fa8a4a545ada062e23c8712e8b90e7f2dd8e47418f174ec445c83591f4140a22159479fe990d6810d6b1af9fc7fa2222b1d4cd4b2c6be8d2422b659a491559d124cadd2a13343c1c294fe4a6676913388a535b54b0c67ab6204992fa5b99e2167625533370872658223d9eb98e89f49c54ae429327af9333788945274b70ada2496b3d0228b5b28b074ca549fa0857d0ed12a440ad2891395153ecf1524fd6e52d3)))
(br 139
(br 147
(br 81
(k 5 7 0x19e992e41ad66346b611c8f67924a28cf888a9d2e8250488d24b952d442432923d9ea1)
(k 8 16 0x304a4972a51ac514c1998495459e8f09d2956b0f27b6588293a7b28a4aa34a5a59530a5a99cc4a4992956d22252aa34147d2c25696b19ed9e2a2aac442229d46932cb0ef4b35899840aba9da495d2a4b91729da2c44a48469ae2230e27c7b4e95f4540ca6b6b31822a7af23d9e5744e9295798345ad844d06d20cf5d6829914b0c5408c14ed6e2232d5da0d244694a4458244da45169631eb652d2f56cf623452d5ba2a42812648f6791329be89d2b745152102b319e60d0ec20b6b320b43506a6204b32975b94ea41ed3260844b2cc13b8992252a15a468e48740df4be5045748d6595dad94b4911a63a24a2a2252aa6a24a4a91ac276527b50a4c8889d4a4c5344c7a58d131d124154952846a74b91267313ec7296c53589922450972a4a94fe0b9a2c44b48d656ca6b69b))
(br 144
(k 8 13 0x2bf610a92e6c3430815c8cb63d4454932b7879136a563852d44995ccf412a629525f2d6a5d9d262a54617d373711e2bb435c88f2e51a4c89f23499b58b33750233c619367f3054b3b169332b4d5c468fea5be8b48fea55084d97d672c426ebea8a966e2cd7f18a526da7919e59ad652d467765093a58931ec379269b3f8b693d4cdd4a5abe8b290a59965fa06c231452d458e3148d575722af4b0f6525367f1bb4594828eee62aa34b07ba5a6e6e1e4c10f260ac4b6a967759)
(br 81
(k 6 10 0xb9284bb852a3c974b0ef5b13a20559296a33b1374a49ea536925345a19454a5524f459c744089b9c54b41a8b4441cb34082c9c54a4a51a54afc545525465e27459d468acb)
(k 8 14 0x2baa2aa2812a2952a48892a59c0968147d0dba1424b2a27711a4085d254f68f4b888d4543609432a454da423d7e50d454b4b10212b75544f64a48122240881839ac4a9527b4384a502c52524a96c44840a54b63d9dd2e1116287b46a055f5b0b94a8a8d05022af51ac854d454b3b1454093225c9495b5052e47a048e95d5c94988a644ee8a1329d223292bab9ada7d8a23a8126444a955217294d6c9515a9ea2225511b0d442c75f546222b6534546acc236a2545522a5852235197951315820b34cb14b4a34629537518ac1054c451b51a2b2c59982639494a413a811e6828e95ba4897a8a819492c488913069252440a653b1162881102c31026392c15a812dd6c5452a4088f255864f9ecfe129b0a229d05f98aaf58e922b653451693c911a49135146863d1423ca19e91b1111e32d8e9bc74b18f250ca55293))))
(br 144
(br 148
(k 8 12 0x9131c28c932a4c79695eb10a95ca3463ace9ca76a5a0463abe286a655d4354ef64b5930f431eee9727ab31625855940b7696264a91529b152157b3db65aa319ed31394697eb39de1c8ea3e6593630c931977533865c1c40b3c40b74f2167afd0d530a1abe936e9673155f67d2c61838a5ccf51cec27d624ca6e5a25a83a05a67f196a189ba988d286a9a969dcb4266fa49cf59e15f392962fb2d4f6ea9397e9924e46ada5d4bf96a05662dc24e3f96e5d42a05bb45)
(k 8 14 0x29626e6f5f26eb11611fcf22ccb6a7a79292b6d454b3b26e26f5d2353219e51a7c4091a712fca98811fcf260ac4a9ac25847dbe9baa59dd64b098e3042949960b2c0fe52a65729ba185c97da8adf5f0955cb3c575722db7db7a66961436092a28e962e5968714b7f96b5a5590a543aa6c22c261d2c65a1d735f14327d8252d2a99999491434aaa2b917228973152974399ea504baa51e5ca342f96e999e899035926954c89915e619265f15549d9cb7bd9ec314d367d2c2f8b7af9329b9b8c118a254d6c30956197ea317e9b2d6528dd40d8414b2d4d92d518a733da737035a8659b052a48ad66851a0ff61305a1529022fca54cae6771d))
(br 164
(br 84
(k 6 12 0x93294810c52056631c811fd5b52d4ca2ccc5f8a52cd8f2f1394f65f6510e31c7d49eba167339ec4441d5a1c4ad4083fa3d374cc7427a992de4e2b459c9e8a59ca59931a659e3eb6812b6932de5b29)
(br 99
(k 6 9 0xa1a3c40a865b8b695182b296e31462a4e5bad88eb3c25d8b0512759eb729a5a4c1035b25287d2d26204a5a195b93acc4bd6349a0a23a97d4497d0c88a83274389794b2c82859c9e2221d4a9b)
(br 89
(k 8 14 0x93224499533c9131107988974127a9a26228d2222732f4da4ea5222505114eeb66095318b4196a3a4464e3145070acb1ee5e990c5a08a54464e25b0544491a293b1ec914a893c45828f095379054453e4cd5947499c451a1649b1966299e6f18a8e90f5165f5924f114c92719e5fcbd4a7313b8297d8895d4445fa8b052a33bad8d34a95b52d5312a316b741968a5cb63a11d96a728d2a296adea9837c468ac597857d3a2755119e4cd16faaec44274adb08cf32ea74193a04629361274b938c9afb271372d9791134c0fa81bec9ca1899176fa132c52352607d93aa6c515a8d40cb6b614b34d5a81157a58934da645d4a5ab511b3a5f3309b30b4b4c837a655a2caafb0b4b296abb2c998d361d6557e975b40c9e8b29)
(k 7 13 0x19f1113382825c9b398ba7d1a64d9262ea762225488a75622dd2712e5059f4328693b2c3ba2a5bb4c22a6b5b91520b5b62a4d02492829388d304589966e44488a34b14e84ad9c4ad0ca0a5e93b3c3598a519a75b0d3b3a7315409e44ec9d54cfa2948d13b519273725b53b388d2949d9373728353a1a249789dada4e01fd9f4b56d03750cf1964d9265ba5e876196893c448286f19f4b40dd68b29))))
(br 169
(br 89
(k 8 12 0x12aa2d9cb4d0c4c9035b2965854eade2c4494e67ab73d0932bf5b4d8812ae9962d0426e820a54dd0452a83159dc7c9d95b9ea8a6142d8c74dd6e72514adce48a89b9ca96ca4e53b18a2fcc54da66b226c4cd6e232f0934d98a314c3d0e8a4ee5e3752fad88fa6caf8a5e2ece9318a32d4eaba065b29145506fa506a20da5f28aa0df4b1d45264a450686879b4a112aa2c7d3625345161678bc9b4a18fd069631d29444a2df463a235122294a6eb727)
(k 7 11 0x414a952c4a97e415274a49491e5f96e96931128286d12d4f5530552a6c4a494a1cfe113412ce2a481a8cbc44a0b274a526cb04e9fd0e4b54e4a4cf27c5f18abf2a24b529b39273e927a1b2c4a65a3155193d2d262350533d292fa50ece127a1c1450e4f41a8b2c67a0a59e534b25e8aa7250551316294db4396ced462944154a7d14b1f1158fa1e234a59d9b43e95d43e875f31536d1))
(br 174
(k 7 15 0x17d27330f2449ccafa4e59cb79cc4459a7a9b83c89f59d6499ae63a27c59d7d274e6225d00a3a1a4e795465ab91ba8fd6432d5b4392d9d9454dd2d67ce6824cc96dd49d8b34b573618e95f4e52788a049e959226825065ab11274753656c62b2c88a6c2c682137278881fd97338ee550e49cada9649e2258d051d6795143c1874b32cb343eb25052d2fb27b49e4205264baa45064e2cccb99ce60ac7)
(br 99
(k 7 11 0x2dcb319e3c9119c9395ba4c4a4bdcbc9486da0cb450d0f33618bdcbc4e60a25e5333252b725297896ca6865b49d6c9690e474968ff41a891d4a6864a566052cb6828eb3c25b39629530528a2d8b306b409632d4758a4747fcb5532949d2c1532f49854a94a0ab29c8fe54a4e0a2752d1e5390894e53340d44a085ccb63b43438972c443a4e52cb)
(k 8 13 0x516229d4a52d2343d922af22a4a54196adc0fb5b1dcf68aa7c4b48d9ca524e52935881152a5234545021cd1a274bb2c4be862368a9b9450fea1a668fd04a18f61deb72f1028aa671d4394b56d6d34ca1840a16b78f1413dadc6996eb2881274ba46ce425e96ad8f7339492951452aa4b720e9cd0c9491ad39da8ca1882d1488a0a34e535b2b743145a0a3a4ce0b3b4f905529511294296388d144a50a514a2e2d57b0cb48895b2d2add5e533946acc9ba8213b8556e5e2bc4690e9d949414762a57c9c9534510e9d20aa5cdcad95e56d4b62c874eca6664744e53aa2d04a194357e96515436c440dd539adca65a93))))))))
(br 92
(br 81
(br 139
(k 8 13 0x14352c4f93217481449414a5664b9ac1947b11252a0f7b4d84dea2a51865f9374d54bab9d93541c99a59fcb1919a28d5544276fa56d16762be961533d14b5113763978c326a54d9c40a86535b14ba1aa21429b2a6522a37d2068b1f13e4741ecb39ac4461a9432c3dd6cb39a899196b31ee335d4e8af15e911963d9191633559a768a26a8ed742b66a4f6224753d52d456354ccc6a93213309544ba2a4a5cd4576ae48d0c576c22950b512be3a0b3529e48ed4461997070afa18695c6a3699ec849983d93565a9733598a91ec3d9fc9a89d3dccd4a14a21d136b54c3b877449ac1433d5f9eeb727)
(br 144
(k 7 12 0x272356e3350790d53c975673b27626ccb276b316297276a59a93b2dc599d6532d07729cd64eeba4b9352de99ced4a354449864bca6d24a45090ab0cd60f3d14e5557f1221d6ab575992e4ec95186752a43aa4485a88c3186ba932a509769a54baaa4ba9326d0b36588916e9763a165a14f072cd5e0f64da1c294d22946aacd033b08554ca4f31d)
(br 154
(k 8 13 0x12d4ab0c6198e87075ad9aa4b5969f1aa1d434d0e6d5481754f619d4d54a884b553e21296a149d069a1cdaa912d2dcea9da544e8a7a4f096aa7eb67b29a9c94d8489d129244ba832771d5b891274a28a0a149d96ccd621a291266ade5c68996794facc29a9dccd2a1023ca1430cea56aa50e27699b2d3e1294e95b4513a4f9672d58c1c6891d5b8c74388ecec4b5022e98d2a0ba9f2c55a9723a4cc43c9d3a54456d0f27848ad065a7cc743a769d9c89b32c2a5977113630cf632dff4d1a265a1c68ade2cf07ad87f99cee5aa5)
(k 8 13 0x54cf51d09ea3b5152a7447d4a41c40a271e32d4d1629d102a55989d4fcb413b71a09338e8a8ccd3913258cb69a2f659d141e5aa4cce51d1a654ccca88b75ae872d9dd744ce8a9c93953529969334a50e2951da884093b4e6de6b4cc4cb4c3594d6592d14b399d9fe8610b2d5b88ea5aa554d9c84840a24b19693a0d64cd52cb1695363e99933a1d2c25a8c96e5e25b192de535bb391d2228909b44a1c4252d13a96a12b1a0a228edc43fd6b2dd338e92d58d36bac7093d6c50caecb11e4a63e9b4496f56d1f2b697836a6e3f4d29647d368752825a94a7b5ba194d1624c9032d8fa244e53d4e88196a950768852a6c58d2c1b4994d92949e9625b2f9db444253615584d1539a1a4ed50a6d0d122872db7b2d6753))))
(br 101
(br 153
(br 79
(k 8 13 0x29a528a956dd4475322bb1d29a9ea8b112ce4e54515f48d771e93cd4ea25d4a26b4356b04408c11529ad353d0a9aec74ea305271558eaa54a2a49124e551534546854d0d5b5129a1b63aa09419a8a69b440aa49aabe9d9fc9e68cb40a31122507ae83f91a874a43bc5c4762e9aced2e5688d0d18ea22222919ab0434517aca225066a9735868929548ec1f15295a3c528b462869be8694b8c58394b353d95d4d49ab049a92e46d149593b9ac65669d)
(k 8 13 0x24499274a6d54244a5338de08e44a74a514a242854c9bcf6234a913b4a4464f66b46848d75629d2ba95a421b49d8c9111ee4e4e52d4851a990a93488d2a54d97a94eeb30591dc638778ecd4195a23bc448941d3a11b4356869c1cc14c8530a697d3d272354a870369459ab0c44586465635d0da892229ab053a2b28ea222ca749130495a2e4b6bb4d4c88ea048d548548d28152a3c4b5029c8694e851152224d2689354453b174688d03f97496c72b50e4844e8ef1713b599bc1672b2bb174e9231110a814c814d4f439218bb1c4ea34a694d3caa54a97))
(br 63
(k 8 14 0x2041ac6529635a253ac729a488c14e9321949925a9dd36aabf13a506564244ca169a4859e2729698e54d34cfaa91d1a2992244288190b3e864b490a5a4850254c1c9c98e54d358a9b1320969b5334d6d98e54a3c9a9359688d5351225b354859e0c7351a29aa431d6090919f2d4857ba997f58490a6b7b23a57d679af0c68d06762aeafd7487e3c4ed049a92d9ca1e4e71e27683670b12665a46b1e2768243c9693b6755d5325b7d31cca4b536c5958812a71111160aa73593a7c409419a91d908a094126d8ab388167d7e562365e4bc54857504b247cacf62a58628681564acc84b391f2b0d22bcd67697)
(br 53
(k 7 13 0x6f24e454bcee850f6282b11a69913b3693587a34ee9d0994e91a224e63da442b4889129d63a1ca68c14e92113b174ca3c49d121113c9d4ad6086885345b8c9e4da304d12ea3a7513593a35222329125a9ca4e8d22e34a2449e6ac14ea7c889212426f445324444f9673545c4b53e34c9159c851a97)
(br 103
(k 7 10 0x90a4e2d93250d129f15d4fa3c1e51a2348f3b890a572d2350206d4392d40b148d4fa5c95921aa921a194310321438a54d54314a7725a46a052e22e814788d11a9959a1440842a066a28b278891113647cd4852e83acd459a6b0f1114d4eb39a6a3a58ca6a3b514695a91)
(br 183
(k 8 13 0x4b4c325a810f57511aa514a448992455307a52cecee730c3aa98a1024b52f2cd5496b154a44a6c2ccc59d9352772113d90c5d4a1cc6f0cd3222e6561a5c4f555a99550c6c5a78b325e769f09134ec25dd4d9e84ea44d3a58a6cf6a627b2127b171024bca6ae36d752969e8f1219e8c70b22358a9f2429aa3e9e28b3525321252243999ac5e9631e43cc14854b3510a2350259d214492f29a1896d352906f4f88d2652e2a49f4788c4b4b1a6a523d02ce1f359692d4f642a59d90c2751223444a744ea64ee132c12868929462c1d0e10ec71214d51ab30994f48d90c5d2e18cabb6d172428b929abacc94a6a55d4b8b90c94a6a253578ba5d1e57)
(k 8 13 0x166a8c85412534528245e8a45c9b398ff11a4bc3ec64f496d06be145549dca2a1e9f10a4e5454091a54a5ece29aa2952516a367151b3a1f6327aa0d7d1f2b2aa1ed8a243551299088163b152e2a5515745065a3054d9ca8b2b4851f4f14a34cee5553655d4f3fc62f0d3e1e45d0bb5921e81242a54b84ea7ca945c589a68c91da8c851f3b1695165a90941c39218789d294e61397fa248d1526f242879dd3e2954d4d9171635d2ee814788d17446aee8122e90a952f4306d13a774c84e9dd1a2346094a549d44693a52d451234c12daba4e7329a6552932c50c3d7d0d0e4845498b2b31c46acd2e2244c93a2751a770895489d3b9ec2d9a635f69c3a1c4f53b50d098b8a910254b16562048d11a8959a5c60897b494f2a75758c4bda436d365a58c4b6a690d5c53676a8d3e7287a3f0657))))))
(br 97
(br 144
(k 7 12 0xa14e49ca32509d4950d3509b49912e84ac42541ed4ac11364ed2a52d866a5849994cb43c8a9699295144e70a83d96c225c4d6c279be89704d92f35c884bca69f612665a8d1321e562112599a7392645ba724ca36522c5613066b3d12d0fe6d4d9594b84db3c96a56ea2e69b19e59902951662cc7f54a3429e9dcb552564f2a5b084b489549d43fa958212f2d235331d)
(br 156
(k 8 14 0x8d11e44ab43d9124c829b2d9d9b44d69a79529fc4a66a5052d07536ca4a2cd60e2866d449594d54a9d10e2ce872ce7b226522f69b22447d12444fe8da681d7134d5296729a5362294b1421e224f652a19584e9ecc129487875234ad99a1c20e52a6e5a1fd1a4cd1f0f6794e95b3b0a1444a5369891a47fa8a7f4695b4d0a126d2d83856a6c99a8a3fa369a2752f299aaa42a28f225025dc25cd3294e89b22415a96a569b2859e23e9b351359689b25aa944ca4ea4aca0a567f2ca4b4cf9a9d45b8aaa3e9b25d529ad354ac726a509824a5521ec96a5d8a26c9daa54a25f891a41a69b354a45ba2497468992ba52d049995d4cc449992b9dcd41d4a9a370a1d48d548509a48d9aca53ab3)
(br 153
(k 8 13 0x44a549aa5c295299ab1c254a56384d69b2b4b9e4368add751226a8f52847cac892958e2947561441d14a29b4628318cd7415463afa2e9d87b4f6c288cd5665843dc1cb30de8392eb12324b9671d2b62a256e8b179a88bd6e33114aa744b49d2f6a7a366a2d28d8e94d2362223431052cad064bdec4de5625e2fa70a51de574f117a19668933888a529d0ea4453a8d23a45d2b94e9c4a6ea6991a445294e897a0c978edecb092da69b626aa6a847795d3c4b51d4a69a47d5d88a24f647d5aa923a476ce55d3b054a7622529ee2e15a4e94d5aceb1d15fa5a64a5958438d29d12b1d17317421ee74f4a8694e8830d29d11e6d509d496a966ac1)
(br 150
(k 8 15 0x1fc9a8f652a74528a6cd63ea90b14e89aa3d4a54696c713a5354a2a7615351ab313509badc1ca54e87b29a5371aa53f93526ac159834e9a6d275292040db35a6a94b0a521fe9a8d5494d29452a3c6dad6b4ab6a5a758e5346993bc9da54555ca5b1f4e47132183534ad2aae8a5b1c3c93a137434dd4b63d7469aa2aba972b8e8792752b2cca88b5ab7ab52e86c7a094d5144b94a26ca5678a5a6b1ca294d36acc608b32559e31d0e29495ac69bbd9a974474955753a21d5211a52d350f2b6a595b6d91f56d53459a869a9634c67d2d1e952a65614adb13547cad5b11947ab7c310e4a52f4b63d3c304b6a58a88d75b2522ae9ba9b1daea6c54867544d6475374b6394b31c8f2b6a5ace5689)
(k 8 12 0x54458da4a8a8745102504a8a7a7f528b5d058f3727a274b39fe8236ca518e9e95a4e90341a88a92c2990db4cd0459ac68b2f1451533d27a50d329d6d90227463d9c4e913535bca43f94363a3219456d05622b5024dc5c69a5693b2fa88bdd7e962748d1712c48dbdd345c53ac11412351ea1ab68b351539786392a9d2a65613b2b52c4ecc15853ab329a5089a41d3a4095152aa4a68da294a9d853a33c4d92a871834d2eef4a594d2b4c1274c2a9b2fa892baedec2943da752a204a554d3e6b0f)))))
(br 77
(br 144
(k 8 13 0x57d1722f072b245d3b3cacc9914b50cf225e12b10ff246726a90912ad312307c78b393cd49ba7215f378b9592ce765653214e849a642a041253b3caaad519e57ce66a6d12e2bc796a81fdaa795883f94f0733c6791e33eab9f19e1b479599ac97948853548392a11e7f6a90a5d0cf429b66b3d2764ece62dd5e1e507488ac9e491122d3252af9c859a3e790b794a46c2544af2a2b8a53910d673428af25c9ba765866a791a24f89935902265664ba46fa4d4790d6b9a1459ae6af07a52a5e7a8d10714a39a145f94b619a88d0ea2dcbf468b7399128511a2250aba97467aea5fa66532d2beacac24ad51ba8790ffafaafcb59899448a5975a19fca714b37a6a50eb2cf0cfa1932892c2baaceba085349fca7085359575bacc354853c839a149996a95022aa62a96e614a46d8436a5a50eea5d0956798e44a152f1d)
(br 150
(br 149
(k 7 10 0x15b1fc8334c4b89d52b1c4f8c79cb3cafaae34cc73b89733d4e6b0fe6385492763cd449d8f419c863ce4a94fb142aedb31cfe31f0613593b1d9e8f1a2a292763877358c7272af135a9a159e18aafd0493cd6b6b3)
(br 169
(k 7 12 0x1292529f23468a6442935548c7314a0a6b1f18f891f84d66e8f5549cddc9cac258d6d0256a9443e828f86292a65504859a8a5ab64094b354a43166a652b6a5d058ecf0998f94116f2963a2487a8a4e8552258e55440b1dfe5beaeb3)
(k 8 12 0x2c65488336d3463a950718e5352fadac620c9d236ae4f4adcec46d34639129a2966e60d6f14a7f9da3e7318e9f063d2e3e49f22474a1aa33b12e55cd74d3985358f1f11a58acd124fb44a584ba969a4beaa2c6add37522b67614ad10752c6b652b6c6898a9f3f8cf2a441b44a1a76b3276345529f8791f344679a231e3c15b1fadb6c398ba174f656d61a0acc568ad579529fa295b2941e51d10a816792e5dd4d25d4a65286b1a961b4972c72fadd04ff63cd4ab9a25356247c40a149d2b650eae1fd0258b6c33caa44b1e8213e68d5cc88e64f85bcdca6dac67d2d12c78e8b136c9da7c49c9fb5a770f29a33c812ab1e6b5d)))
(br 147
(k 8 12 0x11126aad23523511414098e6897156d2f9a8c743c2456a52888a1d05a218c4fa34ad9a96b2b447c453595ce44dd6b4f93d1068d8b939958a923e549dc9f28a9e91a4ec5c2bb3562caeb67b2a284a72234b1062cd51a6b4e884b3c8ba6b5b06f8ba569a9ae7a0f2812a2af9753d2744ae83170de509452e93b1117125545678cf2bcc52c6b735aeacc206828889cc44ba2a45d10ab79e879469112353a89272549624689ace55a2c29ccd4638fd3aa5)
(br 135
(k 7 11 0xaf945a699e9dcd41335d04eb168268d4e7633d4d14b3b18a2ceba33e8b539ac7c2b66a468c52cd4a50535428264b1ae95b412722c69a4695b354888d272a52c53a272a554cac26a91598adacc9ea3426a6b2eb5b59a75a2515392a58a15acf20462aaa556b62833967a958f2f)
(br 156
(k 8 16 0x4e95b434ec2a53ba6c645291a56c7c528994a6b62853b2b41e58b852e659b44a9a6cbc9b96b18eb4d0c6898f5b112265661433cb549968cec514b768c463f5d081bd98a59859b449e93a56aa6ae224b71025499ea19b8aad34246f6aad6ccf19e33eaab397d4ca5a322b60e19f5d0c743a529d12236e82ad2ab4d1a2295521235b295673b0cf3a8ad2967650867d7452a76aa33e83438f89d2b4c88c72a542314b314259d8e322beab4d97cd427cdb579a6296a29da6a2cda24ec8134483a5f350552d8da4be6a68d351a1fc6b56863a8468ace7a0bdd6d668930f071ab372329dd5eba0da68a6a75264d516661e0e9b93babd748caa233ca7137a89426bc6a34ad489352dc88a1c4d56668a349ea953a27450a1c50a7c41c7b25d0e4f9a456a045a69a9ea95532b)
(k 8 14 0x535b6d52c49917e224a56d95d17b1e6ba6d275674118e5154d1334120e810cfa29621223d2fe9b6b06d5469a5ce7aa58bcdc4ee7a2c53a276e213d2fb4d68889639d46d90254a862e36d3b19ea113a8f88144adea72916655c2cc8948aaf6f141a19427f29e9a5354127aa0d8ca0d46b650450d5c2056b67d14abeac528206deb5b3e8aab9cc1aa4692ca5a6d8e2e36d190db33cb3a2a348fab49db894d0cf509673d1665ad9f45a9cbc56cbfaea8a56d222deb193a8f28a5f98ea19b8286b78727448a8b6b1234da593b34452963516b6c7a18a695b5b13757943afd2c6787fa6ab6cad8e522bf4317e67cde3250c67a84ad99eb30a1679674508d275422b6af59d465f35))))))
(br 89
(br 75
(k 8 12 0xb725a9a96e62ac4990968d18a234965b26a4b58a18cc54c9211ac544c6d109a96c6b31b151b4b14e20458a74969a668a34a208d5bce52194a2e1ac5b98ab10554e98a9f13a42a646613a4a91e2d95c4f6be11f1757eae45d5f18a4c9622b0daaf96ecf33088d2d3546962a72720db7bc18b1236662354e1335f304ee6b31cac4c8994e88d2dc89428b7265820ba3ca344c8eda656ca725a46a3c40899478ecbe96c9587925a8db388d539ad8b3b)
(br 64
(k 8 12 0x314841d5422849f909e44292a912aa285194c850a6745153398889118f3907b93c268229c8ca8453b544e55e9f9a9b4849599caa2424a5ac3212b6508cf8ca9739b289127290b6cb1aa8d31230910a4e622db2c495a28790ba88a46fa8d31abb95d548911e442a341ed56431d0da5386b47d2a29c3114e5d11d4c94a4a9cd0a2344c9ccad8cf419a29f224abce55e4a48915794ce552141a593995a9442a558f2d)
(br 174
(br 142
(k 6 9 0x951553db548c93a48a644d4f695a76464c54e9229f2ae678955b899a753e12acf2dc9927cde2a4b744cb44c917266b2264a93488921499b88752dc349e44ccb52b21)
(k 8 15 0x68954215421ad4d13435975224ab3ca0a4e3048f1829d05d274a2a0a44aa37a7c4a90a4893a2842ea0c912a854a0c9537adc5393e4844866a795052a26a4d52a44b047924226741a2a14ba2769ab049a9e67ad50ea4e9a2515aa13aa2c653e27ca12828c8cf508914f97495ab64fa764e0de4f91e48953449d43aa7673111414468a4ee3e43e569092118e8628a8545c50c464e45ca2c44ff8c8aca15551449a29a466b2c12aa49d2150945486328510a912e895a153b0da19e494250a2b73357d065a4ac999229c95ba1a4ed131493a331108fce6824ae33594ea644a9272829e8a696b95ccec745424a08cf4a88953cb50a10a3c9125d4888f26a93b453ab1))
(br 53
(br 196
(k 6 10 0x63a544c91a95a6a639b463ce4638adcf52d14b4c85e5627aa125a959ab044c8a1429354b49acf52a2151b09272272849566a18b39425325898d0559ad446887b2166b0946846d463a91)
(br 207
(k 8 15 0x12f0f66dcccafced4b26a9795f5be662dd359da976109c8de889629d2128d13f2d9ad6c13599a5f6b2ae97b6c8ba6b3baa899a5f6b1215ba6b3b9e897dec4b6be2752d3fe5e28b5f93cd6b7af19e4c84892dada833b0729a98a46cacaf9114749ae54a0a3a9ad7d17b58c19dccd3e4ac609b627d5f331414f96f3b3993b25a46cac9aa729683f1be569db3c9a8d3379354b51d57cccf7670b79e884a151a06d44b043788a4b50997a15322253e1b6751a2b12648ea22890f67f91169a353a1d458a751d1a63d90a214aa8d489dc8e90f23a9ec853911d6296e07d3885244888f24286d215228dc689dcf496a7a48ac43fd7195d34369a34113a489334ac3dd2f1e27458a44ae13f2da0cd4aaa712d2766a2cf332224b66b5b52da625a4d53b5b13b3b5b888a123c90997a14a89a69d29a5f54d9a911c6a451b1f)
(br 229
(br 83
(k 7 10 0x12da2d8496cf416e88d155146d9c10e764bd3b55e5a59e66db2a2a2a7a5454ba08a6a7ac12cf45998b12825596cac4267a4e82ecb5094688d2c5233513226a911e51a4a5359e89da7b57167b5d2e3b21)
(k 8 13 0x15150527af8b5cceaf2b17b1cd65ce95f4e95719f5f4c93f3d1a65b8852451a55d35132b71228d418995352d57846ccd3f5b0a8cecb5b17570cf429214d5835f9e95f36d3ba191712f99a4f35ad92f2975f24e5ad4bc787352d33afd848b93345d2f17b3dc9e6b5be391c2329996850cd51104f4284cc3d334e9bc509454eadc475221d48ca653a5092d274deaf3d92164c48ccc7f90c4ce3262abd3e18e9518e891129118e5796e3d16f7518e222995793f4139d9c445355b9621b50f46858cd54d0da4266b3d21e33cda8d5090f1b48d4f86890a60ccc95c3c6d4c8b110b4d4743d90a2aa35227711a2353a49c574c96745c58cd5225ac34e965154bc78d3546836713b612964d48d99a4f5b1325084c9bcb74e8ec13546ccd4b49eb6276c2573d8a8a6654533a1dac8b9339ad6d071f))
(k 8 13 0x26a4ab4c27e6ac126a44a444f94526b09233393a92b50ca2a57194c9b44e6224468a27c4aadc9c96e4fc44b19aa744ecdbce9322c5354e93e55c9adac99b6c4ecec8e34cb71629d27c5ba64ee142a0a6490adc4296b368c143d094ecd54f3d067a7c734aa52255621b49516ed10af2129b2b4ccb427ea20694a9e6422744ea246793e5ba5490a665b1d12a3c9355452726a8eb4c2c8da4e66ac54e92d4244b509539423d14327429092727b21468868974859a955228d))))
(br 42
(br 196
(k 7 12 0x1512aaa083ab6c33cc7aa9426acd4db0918a2c8a19a953391222dd1909f29a494890b358495921254d36728d1aa9a88d54885264b115242a3612252a99ccf43694e4a8db4d55e164954d50a235522558f2d)
(k 8 12 0x2148ca54a8a733528a28741849194d4a99c9b45090958844a72792149ab04ba13e75264db3d0915b8999ecdb4f89cd053258a744f88927e5211e535354aa149aa756254cbaafb2b10b29535332d14d9a88568885679454d49a8f6cf8484eec3352772996894ab2a6a5b85091958f6cf9c8ac8919ab3ea28d122509b627ac11b69d23c4ea453e1067b36d6e5f53d12b3a8d3214bb2d0b2256d336ae225b192dd2b4d4c84e6329a9b4286422de8a9ccf5aa08584cf45353542cb49d5888f26a831cc428429dcde26b214b5393995526b5b41b6cbe8de355b636e5e595fe545392725c5a64512242a72d11674f54e48c266a5b0af0ea4eb4c4253d4eb466a29caf6a9ed1b9f))
(k 8 12 0x1512a454ccc488509d4b12950b0918207a754895339042cd6a29c84292c429ee128d09f26582235531d19e4f88519e1d9b532214af2a4959638d4689da566d2a5132d26a9e889488954d43a94a58d4b9a9b41b4859aa34304859acf6121354a87fcad355798e6d26a188ba254e644a149ab065a1322bd1b0913244b0463489a6a46720d38f9cc0ef833998d14f3541cac9a93a9094d9c8771cc950d34e8992950a8396b6c2149141823a24951b695a0e321bda647c48cac7315e6f4696c4251d368912149d2389f1cd2113b396287752c4d676a5c7da6224224ae4ad67ad84ecd5218f93c95469ef3e3f))))))
(br 105
(br 75
(k 7 10 0x1294b44cef63bd74236762ba9cc455b358236226b1dcf76707b16e6b4688d21d524b48ea5a812352b3523a4a91a132810f63586b1ecee8d25696132469eca711a7725a1ed1b679dc842a58a2551e264762341750e5b91a95358678ac4292a6b11e33c763598c53d0e31529908b72065b5f19835a34a9204962b6a685bd36af2d1a254ce6772b)
(br 83
(k 7 11 0x75142af23f094b41d551a79393f87f21c4d642835088d2649a90b2b099234aaaed3d1f0721223f5d9ca428912da688ea1c8ea641d69a6d3584c91a898fb44a7a969489692e764ac3f94218d1edb83a044d69e107735750e4ac9a92b88a1d825749c9d4959354ac948c65547a3453e524e6568183840ca44091a4ac9d9cc4512a9)
(k 8 14 0x46a849da4e266421752713593a849995a543a9320eb459988d96835d3ca2ccc564a15069f5b3d8812ba446a3332321d65339448489ac266db3aa1c810a7acf334b489534d6996883dccc96b3c52e8a8c94b9c945968afa9f450a136a56674d02851b4f3d87bbd8871eece2ce13a6b2869e7b6dd6e6a1429492acf22642135a7cb4bda72adc1c20cb2a9e6b4ab3c888954c9022051e8995abc2b7354a88f896779d8951dc41d6c4a9fe564748fcd48fcec47d395088d5486b1fd2b4d141969a22349d28b2d49e6b5b3d86b4ec24672db29a9bacf2b48512b7)))
(br 82
(k 7 12 0xc710621cf6a9063e9e5a84a142738d2244ec7396a729f3f89d214835b831e5a7f217123f15547e124e96e13a7f18ac74386d4f84ed449e8a79ac244d55226aa74ece4468a19ec84f64d4314ea23e9ad34ff3927b2141dcc5564222f214e51a0a9b088742c746296f4196a04ad)
(br 68
(k 6 9 0x14e631fd112a29d13e4698ea915b2753d948a92648fa9caf56e5f09143488b75445bc7c5b95f436884a552752058f392ea9ca0f21)
(k 8 12 0x16326aa1abc46aa42a6ce2ee9aa9ec6464b38a15fcd55f3914e4643c9fd3e10eaf29c9f3a8a727c5b25e9a93e6b5ac4f99d1a23c9f232a70fe2dafd33090a703f91c9563a7cea2fc9f254af469332d1214e6e640953419392649caa50e2424867a7f5092d26aa9dbc4b55d9e9fd1e2a44ed6c4a98a2468214277398abd0ca1419fd3e1944b6beab9fc21cca632842a855274c66aa3d4f0727a9b8a91fd3e29e21c8d216ae5327223642a113a3fa3d4e2534f4bd1f13e578af1515395e85a28872a2bf2bc9f2a257a35533309f3c9191d453a355e08d57ccc999331f488af173888ffc4a35533909f12abf3a8550aaa92bd1a1fcc5465332da692d117a892d3aa3420484a34fea121296a32992ae4d65a4b4316737ba7862cb4912a43f98a9d99a7c5493a2a49d96adc8c96e25b934cc8d29896a72755fabeb67b)))))))))
(br 96
(br 73
(br 165
(br 127
(k 6 8 0x77539493452a22335525524d454ddcaca0b4f63ccc32c3fce49aaa7495486592aa52c58f2d2b24c9592d2a9aa3371132db8829d2b2d4cebf21)
(k 8 16 0x2fc5491d90889152cb8b8792253959a3c82a229a905444ac95335ae854cd5ba295218eb1c5093947535598b3ccd2727b214d55e52b544f5398287f4de3a143454e6224dc509395293d3751d54b1c564ba52a745790e67b566a4f2c254c7965890ac27925a894e5662253914ad16a93310a4e4ea549a3354753a4b55924f111275c4cf272ace155b629679992d25d7133e933526a99ad25c6ef1d1398fd358f6d1423155e5f820b4f50a546e996a928ab3478a12bc9a98ab36a88bb0c9a95262acd3a7b11d2944399e8ec85aa2fc71117446669a897416725349ccd4772fd162733535a849a89ccd69a82acca69173eac58e4142a25f693338bc442fe9245e13354753a911055366a4dd390b3aa943356a93720a8520aad24259d7b9aa54ae93582acd1ea7))
(br 69
(br 173
(k 7 10 0x4e4c51a32f14993c442cc9f93c5c8b8bf3f8da2330545d23350a11c885b692f4892d22f272c693cbd621fd2714277528938a516db45cd499391784a466ac7111123359386b2730597b549a94d6245099c63d8c59d8ea4c3c58c565eff)
(br 101
(k 6 10 0xb18e33506b9a921aac647faa43cb144165a5fd219ad4ca29151059ca8b7bb39351e4bfa98d120a56d4c427323dcd6c65243bb1e1f2f18e456a6214ad5f8a5272a4cd5111ccf327)
(k 8 13 0x5346550537484d371f3526a909433d26b5327a2329d2b70a46553514ada68a12c7198495106d3166b6318ea4d9e1e142476cec73462b2f2922e7351a263cbe9e5f4ad15b6d4544e57f73226a72714d8a86197c6b2c8a93a93e45d4d455211b74e5c51753497a9b3923b152e28bc871a2445130c90a5e8f9ac2f95a50a3ebf2c64fa9ee65248ad3453d5453c7ca144cdc535059685397f5329b6708cd353db1c24a99a31597884a43532a367115243535f94f7b1422e8911fd7e53d8e6e58d2f0bfa29119bd4e4f8b0c5968a4d9c83c851f9a8a9a3b2d4f43161eb191d6ea0e3569b35a7863ce454d14a298f2d43c2b58d31e7231e5a4b68a31e1f850c563c565e53cb12226b2b443c9e686da574f68a8ec9aa3e2f97f5fdcc82a2e50a264e1ed1522e4e69b8d0a18c95289115a29353690545d221dd8f632229ac9e6f6b)))
(br 173
(k 8 14 0x5504f61e47e8b4f167395493f050fa4a97ea525ab6a2ab118a9a897d9d5d4d47248b540a99cace5e27c62952b399bfc58893a66c5889aa12f09d99d9d66c528ab76883ba54b30a1a7a7c829a2284ad4fce43fc912e9059c9a23fd2a2453e9d10e13ea167b566a4bca692767879143093acd423e2d25449e325d4e5664e527127272bc98b4f47e6ab3ccd430520a6288719c5b4aac58e6b266a48cf9a888d242336123284d14ea13e2732759d14245676182cd40aab32e93f174e8a4859d7c27543959accca49399a86bc7ace3b899415662cd3988cbdfe7b)
(br 61
(k 8 17 0x1397f93b2f2723f911475522229f1decf3323253d4d2854554854a772a9e93323cd511e4ed461e574a7a8a6ad3459a8a4ec14cf9c92f849555144793a9f2549b8a1a2aa64f3526e5a6c2164a2cd51d288c534447632aaaa5324d59f490254e6479d46ab3e6a5853d099b0cccaaa93378ec845f8a928521424ae1ce8a27c579114753f5d266c3478a927d3b1709f538c52dc50a5450a7c2fc9e2a4ee2862e579b899d249ea67212fe9e8a167cd5aa2a49b8a988d243994e529662953e41553351639b8a93144f9550599a4f174792f2a443c2ea66c34a92f28b2720b33598b0a6e514fcd44fb444fc5d3b6b0a51f54547899944974e890ce454c3c54d8c9aac66887954cbdfecb)
(k 8 13 0x4e5ab2f4cc678cf3b9192dc9e2671926e79539454cc91355661ab330ea679c487a6648c9d3f3516623cd54f94f4cc4fa3c5b9334fcde3b2119e8296234a928490993882a6aa1388b12841e66a8ee658a23a75535050ea1d4ce414c22b13541542735bb1c5f47a828f259d8e4b68a4e89f13ea7388c75156ed120a9a8851d6322728e9a55226b394cd5a588913444893599a7c5993e8f1a213d152453a1b52145c9f47d4c90a5e4e686485a243d5350d3eff11942917488829c54a59c96a9b0f58b1ca24b49aa5b5327258e5b432922466a6890f1fd532f20a246224d511548851f5624154ac722e5394a7326a264858c98a1672d21e7d26a87a15624853327d4e4143690587955528f3c8b1a66a18755487726a7152b1c21d8e4f91d44468a6487b6a2a9d4b8b114a2962f550a5939538ba3d7ecb)))))
(br 97
(br 71
(k 8 12 0x29436a849da56ad29e4d4e214d9ca3aa4cd44d55a1c5426ba59351339aa8656c70ad284572226b13a569fe321a76f47c508a52c55b8d0ad5894b599aa2c529a68c8b1474264b195bfc38a942c6331114942445c656252cd6f65148fc3c4469659e773323238916c714a25c8b58c84222a6bff5614a90ded4b678ff5a49ac46672ba7a547f8cb29a82ce44a93bb68b1525399998e6a565110992c6b257c4a8e66a0f76788911abcce32b3)
(br 78
(k 8 12 0x1fc50a22870d74b0fe4d47f4387541cac1a66a20d5a2e33510e21cf66950aa495a6a45d35589352944d5fe88aa5963fc3fe3b2b4d4589f49ac7d5a20b1150a2c4d596445359c8319a5124bc88d4c474d72b27749277351323e8eb191191f4eaa94593522c88a6b2b419051529cc44a5a3f1d0a1426e24e48b348bb353dacc979193fe669687f13d35a2c45bfc3f9756253d19424466b25d116a9a7ab19a92b524a4a334f224599fe9accd158e8a11443fac62295)
(br 155
(k 6 10 0x1172b26a2231f5488faa54a444458caa5418612567f23e3587d47d068b5b8546566b2868357a544d47d0a5a89529ac7d16ad0f65789ab1c8b9ed2b4185726b1f0998ca244c9ad16a1)
(k 8 14 0x1c4b7027a0c879aa840bab14d52a4b54a21c4e47541cd44652d8292d4266a9535d6c88844a5426a71509ad0e2cc5092d2f4b0272999d507355088726a7506b3fac52a16f1d12b111664cd43354b850a5d4b2b11d445120f2775294d08e9d51284cf5490895256e38d442c4879791d96c6495cd52a2231950a2c22d520a99aa227d50895adc4b4ea175633526b114a8ad2a48ca542335925eb74aac49c88b5692a2de90aa445c24ea0ca95a5563354458f4502d9f4549ed661d47f0b33a9ec99242598f6a14487f111599ed2a26a9526ab312a7b1215087b4ad2c0ea44a86663fcad2e53454a9b4b20aa6ada5baa35325a90ce4508b3a9856b1c4c865cb50fa6aa6932f2b61b4ad18c52d371a2c6b335089549112841d6329935899ad8a52645295b4d3fcad16ff))))
(br 89
(br 79
(k 8 15 0x14d26a7504292b3599c142d8d6b127682836a67356e88c9e5054469a8ea4426a889d4d64ccf6af13b31879224d63d8ec4ad212dd12224c656d3b26b333d8b43d88ccacad96c9994e7b4293d2331d2baa4a7a87a4e4f6725d20a2727749e326d449351ac999ec9aa2f2b4189aa4e7920c49c4acd4d75b13599935939ec4e632939399acad5ed52324ed176a84b9dd6254e0a051ac933338e93928687a731924f099a88926a2aa0a4d61e369ec338f6510d33ba564d59635a5cd249c4256234cd488a6b330c63db4c3d945229d07924469a32959d91112ad52c656254f612a5b2aeb3cacb394e7b1187b222255aa254b716e9d6e91d3149d42caeea1ec6b939cc4adfe224b13fcb6399054d48c919acceede45c4b3fc57f1e93cd426a7b3a91d446a2316775d2224ee6b05256ad998ff47499cd44e83d9d53b36d749dc154e8f)
(br 88
(br 57
(k 7 11 0x2251931448cd49ac9c978c5a189797c758c8911229d9a86b135b5cce4ecb26a4b6ae293575149146496b165e93a2c145acc5c174c7498c95912d7fab3535258a24284954276da4894e632fec59a84bc84909aca724225e8b1f5bcec4464e2769acb49dc852735945314b3abf3526b27998b4a7a4b6a63d22a90a2d4f2b)
(k 8 12 0x466b29909d9a8ff276325b94d2748cbfcaa910a92d8a93ca241753a5483c8951cc64c52a4be2541d5fea93e86b292c52dc84a438d29a7fa25228b29aaca2210ab74453a4849dcadfe2974d45c1de3288a6a9d276c5aaeff2e85b952ff44a5c1f5164cd110f24ceba7d4b5fea712b9d93347e6a4d53b2672bae92b2335925699bfc4ae671127aa5a7629b1995e446241482ccca710a5b12282a2c2584e95fbdccca7aecac8e256ff242c487d53a6735266257597f8a727b339aa235d25a13b3599c15964148cd6450e32ff445128f))
(br 91
(k 8 12 0x4e5051aaa2a9d2725eaca9a8292149f5743090b5561a1c7c4a9054449ccd52e0fa75284993bd6c5ae6aa494993a3e1ab4915f9392335ad9ec5256726a526ae416cf7b0993593982dae5e4d64e2645366a3f25a88a6b5da989c9d4a926a97264979454e6229a9f482a6a91ada2c2234db394d3fc73af93929b57d591d444a294d9ea149ccd54e4e52f4447fa64afcd6b72b1164b942514913995d3568fab61cd1697286b22745757cc59a8a2cd60a8e8a4c24a4ce42147b2889d0a27d45912a71093d8fa9515bafa85ab3b)
(k 8 13 0xa724e84888c9e722732b8ca7453632951399392b48632a107d5092a89089539332929cb148b909a4c642974988873174898bc9c2931143e329c95b84cd53a0ba88c649ecd488a6b270ba7d2b2889a69a889939cd2a273330eb2122e9c913271354e8fb19509ec538f657919314be1b44cf229c9135d4151e45521374309a64863a6d399052fe9ed6482ab3531198e8514143bc66b29d2e9215249da577f2729591da4a424874e2734324319ac93325a31d0d19449dc3169a8e939314a9959844792da1953537f9492baa4bfc629528c94ba48d3466b34515229749a2aa739292345495768a5149cd76a644c9e2299))))
(br 105
(br 154
(k 8 12 0xe68e9ad4f191427b13a4ed2b2143ea234510f95a75162669da57194252a20f2b25c3aa55424ac458d29d25d52871454b8b596b9b9679582ba928e9f48ec7e768b53942464426be419d51d14d8ca9284b552ab725611db7a67954f4cf9d94529aafad7330ada18bea7459e234599b2c2b4d5a2caf1e23a6aa7b6b1422749eb569e186cf3b0d5a789cb56cf2b0a134923372fe2b4a1b3a569b9fd161aa4ecce4e0f645a84954b46d06d2b666ff142d50ad41a76b69f)
(k 7 10 0x8788a5c8ea229f111a291d4f83ba7b592ce9cc4532a71271332da29111ec8ecee6eb702653b338887d5b9110ee5ba3a2cf3349e229954d241425bd745bcf6760a1aecec5b85b9f46d9da66b25ad5912ab726ea98ec844f53e13ed54e94d13d4fa4f5f1395393922d3f6b9b8b71324fa3c99b542de5a15287266669d8e8b727442a642deb64e48553b56772b))
(br 79
(k 8 13 0x5d0ea232dd58cd43ac44554c5a7a862248626b4326b533f94d554911fc4d50538a1c544755e5554390547535b394e661c49a9d44ce3a50d279aab4d6c708ec866a29c62a965a4b496cd6a629ec50a94d496b154e139c7aa74d3fd9e564d43f8e2b1294a8a32465492b66a51135359e6761d49114b2d4e686ff0fe1ee661fc3dcccee09199a4f35359350699accc42a6b2b539174145753d54459eba466a36b2a29ed7e671107f4cc99a9cd24cd271c48ca124264e6b5890552cd4ca1499a9ac9a94a7115395909315499aa9c34ab4a223b590e245cd5110ee3887b99a952e9d2569e8ff96888c5c99cd5ba24f110513590599cd53a1059aa236f23a20a699aa2333549114844453a446bb2b07536a3a1a53b35539174d54a8f)
(k 8 13 0x4d50a4e91d1dcd62452123a88cad1614b9689799c744bc1412c7799c5c4663a82a2d5a870d60fb4d4744863a8f22c97a561fe4e2974599c4552992aa13b3524f11479552443f9351447f358c60d73513345e6a9d48a1c465492928ccce6a49e2222e3ecd5228f6391120a7f9050aab6d747f27b339a84e8fb3388a3c44842cb42a9f51ea75484ed2f8cd643f8909cd4e214ad1c89122e9d2ecd44eeb214e90ced539a95d4149d8eb3554bfd1145ac43986529b3920a4d4a6399e6660967d149a68519aab2794b8999a51e4b52f5bc96a6a1f54f9795c9a9491e65a242a739d4c968d295a2e9d23d1613a4bcd47d50c0f69747c5c82a6a26b0547882a6b3343b1ce218a4eccc2662e8f0fa4d52162a2e4e45c8bdbc8b96f9accc47a420a49a8b7052ba2c8b8ea43c3dccd3a0976f22e570f73347a5d52a5))))))
(br 98
(br 84
(br 82
(k 8 14 0x29b33474ce88121c7f10f3388a9a31e3b5123b2118e49ccecbc9790e4cc44204b3a1f553692b23c7b43a77354e826c8f19cb3dd6c6a8b1c3f92b36e5f37a6ce44149724d9616c8332c934f8c354d691263f843d4d69368a423c9f659f7122876908bb7ab654e5f49ba85dd5bb39166249db48c4e16a353306a1989c2a5f49292b796f27d8e59d6f43c1f52b4db1d0e5be77359c83fa1f494753252487971368ff531b64ca5c11e49b2c4d92e273685724e1e29ec33489726ca7d4e5e09b3da7cfeff099d2539829330c54f4e58737136658cb2ccbfa96931969c93e9b8294b4bb1e9b2d)
(br 75
(k 8 15 0x21e53c9f96bfc4b53e24c9b43b1c0f649b2c31d0f4f0e29f9694b0dbb4cb6732906f14e65a4c9084eee290da65adb26a4e437cd5861a6834395c968f2659484b6e294d344fab45169a8ec45fe2724b4e2832729b10665a4c1f4cb96a7d8e7525a31e722772d19563a8b39032cda3ecb49dbf9c66a14321155bfce4414c74acadaab350a19adb6729d04fc86ff2d948969c63a2744ed1450850929bbcd53b3988a044a6724084851729499fe2b49dca94d29a4fbfcc20fa4ece622990afa294d0ea5a4e29793247e9b4f27e5ab1)
(br 61
(k 8 11 0x26b2d26b3326a27d6996a669ccdc9da7225b374ed33aa9574cc969a571a7ca41d6521fca5a4d119ad144e4f28e897ce53a52cb4a4ecb4e65a4eca4a772d29255c8e97ccdfe4b48caca61c4535a2acc49d699c882899d566a4d6db394e8a798769968619d43ac443ed94276814ea5a1029d8889d1a64ea852d93cd68a1f49492b526224466a9d7fd6cb4894a8495a9369889695763a277693e8b395f374a45252b2336b9ba527d9c8525ff051373fa8a6891d1fe9995dfc27d4f9b94f5260a94da65b4d)
(br 89
(k 8 12 0x2d8ce9b20c446528b25a54e7215a4ece4a9cb6522163a8889ca56832329693925a5f56a6ca2a4245d072ba3e8b61a042051e45921414a693b55145485969ccb6a62b496bfc90c74c207d2752d40ca64e4e6229915e459062648f3c82a8be752428b0d28f252a69e5964844a43756c9eca2224e8adc15026d097d352d29640a760a20aaed352d3ab1ca6d149687928b4b56ece45ca6729310a51533a69352af4d1194790a7d07524f2924f354288b49d3241553a6b2e5ab1)
(k 8 14 0x126cb2b69fb8cb46397f9b9632be2339049d3c4da7e5a24c8f4de7227c29e9650a4c96942c3948b1ce622690fe9b89f63a32312a5ac6c79c8bcb3e99a8a2e319aebfc9c89f96b1e6a4e62213f2d1433910ea9a8a9c9549ca5ac3949d418621c9f56cd68a0c315a81a2cd46a0ff1d09f1a47f8e92b4cd34568c327e9b353093b2de8f27430c9fb3ca4aba9e5766f1d29ab134458caed22a6a2cd61e10253d6996ca45750a26ea78c32d1f5021372d58cd43890a185024cc76422568709d43b0c4a53e9313b5153e51526cb99854eeaa2836b6c9328aaaa64814e8752b49db69793465b2912b54d3b1112b47828657119b9371a23c9d4aaa5a9994d3426d0e21c53a053a1174f5554d9484ad035d276a61b49d15d9da9aa1a2cd67307)))))
(br 72
(br 55
(k 7 14 0x6d1ec22c8ab1c979cab4b10f650434c762ab727c2bc83678af908974552122a530fe8ad8c3f9cdb628b1f22eaf68836c5507458af4fa6c63a1e9089d2b45692990a2c1f59ea68a69f4ea52b44c79c89b13a484b145afce616c8e93a589ac57a6d3e931a226d3e1294bce48b56b4c40916454fa3fcc72055a0f24b91f3324c47a0434a7c56a2d4acb)
(br 42
(k 7 13 0x32cdb31c59aa7270715563b210ad4443464f29a29538a82dcff1d90a6493ab62c43ea0449d66add94755368a0d35d206a25362a90c6459a2aa6a22242b3456a615a4cacd1593d24888bb88f4d9d652256cf6a875276d515359c16ba3e8d5568b33553a4acdb23c14e6d6db545b96626d1f6dd74a9a6e6ad269b39)
(br 185
(k 8 16 0x4ed145a54952d441068d2756e29b2f5f845a9452a5d8e4cca9c146aa8a4ecec5dec6a8d366a14e3dd34534eaa58fce422d32345495296253452a749cab68227e3b150b1b289dce66a16e4fd263b21046a967214e4b94b35476428a89f33907454834e94b2b4b11393a8c690a2e4fabcd619e4f36c2663b2145c4d4d69f3d8bf2bcad43ca69ec31ca653aa290a94266430711f2c4c7a0a3b1545a4c1459ccd60e678814b88127d5e22d5ad30d55395e3395a878d528a93d6cf618ead43c4d61f4513e5688157ce59e204c743c639628ec852e2c44cd04a49fe4ec762a9b272429151028552e5629a8b1027f93a9f9aa42274c727267a055a455621e4c3d2431e931512f4d6de2829aa7463ab54da9ce4b6a6a8ec854acb)
(br 198
(k 8 15 0x1174d5445363a4d51d23a8ad36f27912b574c7a89434468a2224453a63aceb6223454b951040d6e234593a2a10b3590c644449dd6e8a4d6a24d4b2aea56abeb315a5895e4d5a6cf5744bcad9ad464e5d6420afa6c762b4912e40897554935289d11f5995321eb681296760790f269c655a538b5c655e812de63a959e2eead90e31d5315f2167a04102795be76a5b28a5286ad936a58afaab3d2f0ad2754a67cedaa54d0725c4693a8733e22515372b697b1234b5456859c4975544d2a5116578d64bc469a4dc5694e52ccc9aa7c4bea6b32ba1669d888a526cb347b1e0b39)
(k 8 15 0x12b15f1715e31d5acf0fa4e8526229ad6cd6256a4d94a4cd55ab307d2b48fa3d664e89aacda70f15eb48afad969a696949d5b330a54d5054e88125ec75682cd8f1d1662958e40ab66620ab3222a5292ad93d44358dfd553b21d021a4818289d90e8125f0552867a04a52b6296cec72b6b38a59ab6c33d0252cad5a47c56eab3515f674ac6da1cc49021ed262bd36cf166338b345cec5553b21d026a94a9d282a498e5a5b64a4a114aada0f4195ab6da23c95a969ab5445adac08d5a49a3630a568abc479aa0d28b14a796395b688c7a4dd42b5428c95331d19c2969504d5265a345a6ce4be95a08b1f532d1232add269a1e49930f498ec545991e528795550210e5296f8716e5394e3b21)))))
(br 78
(br 80
(k 5 9 0x2ce814d47b102974cc4b88126aa783a66276a745cac4088ca729b8ab1c1ec9383a4f17)
(br 76
(k 8 16 0x13906f3dc9c9cd2c2b7274ecde0f688c9e974513988a4e52d393d92f6588d4444b539bbd6c4e479379eccb2af4b2f95d4e52f9dccc18527a0c3c8aa5a56c65a5a9c8968a47d5b22e1f5306116440d665e0a5abd4c8d9695b4bc978875763f4511f538975b94a7f9c95d277392b625e8a2c95b4be9261444aca724b6928d99b6c4b96e4a50f21f335994a1171d41c45a97462dc5752d2c83c9cd02b342830d034123b5d4b494ce443d6652a2e972b083d045f56d56e83112356606593e593595a232490aa6140ace4e0a0b2c9f59c9ebb170928792d454a5ce50f22333ad92d21f399788fa734124f2d2728da285f5f88aa1c83b4c514e62154b2facd4e4b4b68ca96ce54ad1)
(br 64
(br 138
(k 6 12 0x4bd3326ea9a5b3952459087539e4a987b26cc65653954d499dacca9a929cb4454d36b884dab50ec713b56672a50adaca931d)
(br 131
(k 6 11 0x5f683334b4caa229a935ae88891b174ee8b5911a15ed12663690f3596ca42353ba290528b3b153aa8f256555469551e48db6a5b293693b2cea9a5668ca6ae0a73cb449f29696cad0f39)
(br 82
(k 6 10 0x292714452743c5d6932d18e55ea6bbab656e224cc6dd5f3a24ec71065a1e50e2eea725b53099de52bb6b567739)
(br 75
(k 7 10 0x4bc4a4bb750f29488d8ca143ca32abce44661e44445db72f0abb0d9695c6667930ab97c9b2733b8c91943d395b93953ddc8893b19c8343cba1f53e4a5051674ae53579c89b5789c9f45f0c78fa6d6f5b)
(br 173
(k 7 12 0x4a51915fa2abb7b0878966b4d84946516355114191c49f16ab927525192525522359a2aba5d2b215a88d24d2266abcb6524ac4b53b36a1e6b8ca7c4153311b2b32a36da357949334ac43d16d5253579dce42bb199386aa0c6f24e6799846924790aa83222672a2aec9cba24f194f93b2664f8d1abca6722af2929295c9c9391b2d5b91913f4f0799ace55e7b)
(k 8 14 0x592d6afc642b2b5ccc8d49e3261232948c44649998f294295b2d1493c88ba0b278cd742ae97d6431e6693c66822e32f9ad4431d531060a233354167623417ca7b3aa64ad1a939a454d2b46cbe522572f414416f295879506da4cd1faecedaa50452e833babce446a92233414d48d167acc4666233170ab299395f62ca0a235729327a88cacceba23294a144fab65b930a4c3d2726693d752d0a782a7629c7b949054edaa4ed29abce4d229263ccd2726b2d24f5d20a9dce63377))))))
(k 6 11 0x3ea4c4ba34bf2bc9aa949789a92e97a94af4388d2b2a59dce49c8514992446a5a23672272d55794e3549cc1f3e2724e54e8d4bca42bc4ecf7396a93925c8ea9d1a79))))
(br 66
(br 144
(k 7 15 0x2889b136af46a044551aa105396649d5467a850216683a2c4dabd1a1165999e36c9f4bac441c52cf6abacefea9893678cb1966f46a065a25c4ed16b38eca42ce6a5084593596acc4693596a5d63191990db22e532d5894209796ac49aa3a20652a7116af298a995f54efea1cd51d11a5088d356775923a5a48196ca70e167358c9e44a5161f6ba16e8b8e8a999e54cea3fcb746ca4678de3fc765a99)
(k 8 15 0x14f56d4b28450d669b112ba50529a68aeb6d4258da4534976d8734ad662cd962b281346a241cad1024cacda657a344c94d4d6330f26a13556ca4996792919e5695d8ca0415b2946516b1265672726e638c7ac95a18f598e92b2851a58c8b564a6ab279141536ba40c656254c732fc53682d10f24aeb28ea0533150555393e1e4b4ca51a31c31d6628ab356e6b1915a2eeadb1efe6795515b6d15e5bde66a33ea61b6a72a6b318867b1cd119656e666898f3519f53248a9b6c59b1cf329409412ba755344089f116936889f25c68da5b613e53d5c6d98f4133ea61b6650934f92e59bfca79aca431e9aa08aed36d223463cd6527929a5348d4d56614f2fadd2f1958850503452864a6de53d5c15b40d1557a991adb2e2a08cf54e9a46b44a99454cdfe34481538975b8d158cad332d))
(br 60
(br 138
(k 7 12 0x277491334ec9b53a04b1484d1132132979dacc2cc46b6d32a68998e8a0ac490a0426676b37fa3ca48a49b68b3469a29cab8da8b162d1a0cdc9c8a52825269ab16d8b168847ab4994bc68d3483d051753)
(br 144
(k 6 10 0xa71365989ac655e96a0425eba13596a5ce2116b36aac45991616253ca4ff4b8cf08183a9cfe3fd2d8ca644b89bcd54e27294a04daa125a8e87a354a10da812991d4b4fea5)
(k 8 17 0x31c1b5053493b8c99e2532b838aecd52950435cac1d58e9495722cde55c694651e49d2f4a55eb3257074d94e36c14d8e9b20e9d8a64bd968b52ab45252b578d525729b6a349d90e2b6522ba4d69a6d081295164bab5b653414a6da6afc4b895a055d07535cd536ad63a8414f5d5244da68815255a4684da9c4da9452a2e56204a6d246aaa75d59a64538a74cb4431d41167052a629cb382a528d083b6e9e25e67967491672965859d4c4d94ac70b3a4953bac15412eb299cab50218e4a516cb2926d94925d0745d3c4a516528db11e8b1cd2e710b34594e31c8b2354a26a8b26ebcb46fe31d29a588b57d35620534b139a7357599a2970812d8fe8784b94b4912932d0f59a055a41a2d332d)))
(k 8 14 0x27294a0a95a82c713e4ae7307049a2caf9c9194facc27cc341caf19e97ab6c70fe5bc9f6399e9d9a672a525238953415299ca349c93916652d351ad127227c9da2d4240a5a12e2cd16116a52dcfe998e8b31592ca942529726d4e252d31068b59813ece7b26c8b5794a8119e52894abc15f393aa5ca5b682bd9f1927739aea84db211590adac9c5622325d408815091f19f3b49ca71a24092d13f5913f4d27341a999e939fc90a7227d9e9726e09b4d2af2d2b6a693a2d320d34d15a16622d8eada08a4ab63a8109f46a847f881538d34b48d204908e6475029f3f94523c8127c399064091f47acd2e292ad5642ccdb4695aa4d345266f1d45a64c213634ab420d49063d04b339a69591a5024ac5950a941174d50a34db15))))))
(br 106
(br 156
(br 95
(k 7 10 0x90a449923eaa86da64a13dd6c26d194c8a13d98e26caf2651f68d34266aa5b8a6cd521508b71fc9d242a314e47d3a9b9da94574ea1d5164d6765293b4d55d0ea4ce775713aa52824eeaead408909269b24319292a98ea2428ca4d17274c95324f5d4d449eba9a9e446c8542b3)
(br 91
(k 7 12 0xdd29422d124ed4b092926da564be0a2565736cea25edb52676414a4cec4ed375b3d94a15cdb20a4ae775d1b688a568120a4ae7749448aecad35105aea6a575364a49b95b1c47d574087f448814d4f6db50a741fc3ea3f5b688ae8ea82d6c9f509414eca11f450d1f6dab428c9bada7512284ad28c51ced4a91)
(br 87
(k 7 10 0x82d9c752b44ad213a92b2535b536ce99282949353ca42a112f50ca0c9cf24bd2950d352b64d9414d65727129a1d9d3a52b44959419392b979215087926aa1a44a568856e6b2f11a4d52b56aba7912750e82246bad148502256b32b441502889d448a853ecf)
(k 8 15 0x46450e9620549143358ca8c56c8fa089ac7ca0d0cf25284194a811b7352754223e5f48a6c29b49574fa4153b1a695b3c4bd414ed9e504eb6d26a19e3aa6e835d4089dd24810a6d9d3ba4899cec939072f68a8c2065668a2d321a654e4f5d12b2767556a042563da0d9f355085691a815287915d9393ba4a8c8b09ac648d2bb414094931d12ad25e46a4ea584929574a527a2775d4f4f2a19093b13b9a9294ed364ed294f53546d6c88927a09414c96755e5226a5f5267745095d661e5053693a6b2f0ea8c8c60ea8122440a2caea8536c70aed6e3e13f5b999414a44dcee5659c99a573ba4827e664cd433b9ab4d3ab3))))
(br 144
(k 8 13 0x1ba4f54a4f41553e40995092444894e575ba9ea8d9eb11ba5289aa54254a19a8a7a58a13da8c488f614f8ea54a7a5a4c4a535a5aaa4d4d120431a2e7327e864d48150a6d9eaf13b24546588a10e6930b14788d50a6e0e4f48d28c36a6c4d8fc51850962794da054abf276409625084dd7c28e1255d6745ced4ab711a6e86ec24a1a569dc64c24650a4ed354744da34f2164459a44d56e2dd1a4ad9e2dd4e81528aaa7a851ba5249b4249aa2eba116429aca4d767a795887927617e61a2a344289527cf21594a9e55536d74aa83492a6b1f4f2252792151b3d0953c8a5a76d3a18794dc753211b192646e8999e9546e91a0cf292667a6b25213d2b253753391657a146e869cd450d361f5a73bae9655749926b299e9e542b3)
(br 162
(br 132
(k 7 11 0x1bab716e67d84d30ad5bd0c67966588b314623458d95674b167438bcd433cb163867abc2459eb104dabcb167a8e2e162d131e3f372ae639224c8b4d356213a912645a69ab1cf8b331d3556ca450d360d14db769a15e930b145d5e63a6d9e234a0aa6136dd4a8dd5055a4eccf2b25395b7d43d1a8106e91b6d4da86990a226d35a0ac5672f)
(k 8 14 0xa32fcc712b6394b466863448ca53112529da8e6a20494932d14693d26a8891a811063da85a6b313b2866a27c996893528d624658e24c40abe34a32b32567b5bc3ca9a6a465294d92b3d9172c454ee29a935588934d5a32913663a571913eaab0e1250268d24ad8d682b224f8e6498829548c9246140a65672704aa04a1ac92f1a72b4c9358c9196386ea04a15a49ac656e265195884093e9a96346846a0446ad2a69299aa56a169acc4ec8d59820566a6a35b6166812c451966a19aafc253352571959b1e661665c535508afa66b358ca4284b159a57191664f8adc1519b584593a5aeba576c2b8a32b32fd0249a664e85094ab58e2346d98e9328d7e2dcdd12957b3e4e2661e91))
(br 132
(k 8 13 0x56962c714edba6cbc63cdd3b143a691a1a34d5891729adb4c943277554e91731d5b290af4d88f0f652a8d7e4bc52a9ab76d849e969da8cb294a47d0258afc2765297b6c25293a8d3649d6f53598b350c146e2a6adcaba535b2325b8bf4995d54cadacf2f16f2959a2cdb12a2da6d1749f5695d1753a2949d2cd12102ad48a6d8f41143286a38b833d8b639432af7d5742bb5754d178b2cb4b59d064e56c5f6b6b315b26cdba698714eb7df54159d5e5f4924e3d94e4294d5752a25e87accc74e95d07b29c539cc9f59a7459c8f6792759ab41eca74695a1eca74ea950215a4794e09f4ecfa7f28d36cf2824293aa50ad2529db68ada094eb35882c69a2bcad67a6c6795bb18adb3ebaa30aad36c729067d06c72f15a556b652c9d2335)
(k 6 9 0x36e829e95f68d0c9e93d4a882d053badb4caf8b32fe76accd499a564ae7a2cc59cecaf9079dd666b0f0939e85997f170d34a8b32dd1341b485b88babe9559d069327)))))
(br 104
(br 89
(br 78
(br 151
(k 8 11 0x21244a3484ac49ca6421a3e4248946854a7284a3a8d1b67fa824266ab12ae7c4d83793988c9d3226d26213352aeafab7272229b588592242661e6f2124ca9c22cde9b2a2968da5661e5f25291469ac449ba5c5099a843111589ac8a9743ca824d65b3915e894d9112c55b0ee49b2c87a5a2c4aa8b1624e5269b9395f5c51d222446534525244cb444c2494929adce51a8126a2c5524e4b14d89c9b49ac3d1a97)
(br 173
(k 7 12 0x175624a5394253f350de3b8a8a6b1f3d89aa221446b94ce463aba36975264d48152831444ab975629b272889394b6522531f3d85d25c1ed121d672af1599c9f4914c9330fa3bcec41cac17535999ed3ed325225e229aaa455d61257399485d4e66a4e6220ba4fa73350d711cf86d8d69f2b25154b5b4abcb65339225024449493e851392aa652e8d)
(k 8 12 0x4aca0a6b2726a359355384c935849ac9aa9ef647282265158e8a494142969a5a9e5658484b1e6a24e4ecb12d34c8d49d324d6127322a8488d54e4e9f2baa892d54a7284881136b12af39a089aa7b334249dce6b22a5274e6224454126a4d65693d7d172b256469d050a565419ccef0e2a49ac25b15d4456922772d54a1361446e23d1622053b968aca52812532726e8223e9692da1a66fa1294250a9ca7c4993e40c44a0ac250622b19a84ba73292223d0a9da53d21652889448f89193927949271369327e73413a9350a94266a10784a049794a1455c811969794ce494939aca64aca724d93254c451b45)))
(br 64
(k 8 13 0x9b34c9293c1449e0b5d0ce45b7493aa6374921bc5528a156a624e0a2dd7114f53949250a20b273ccb408b4db74923ca3b150fa1f52d25b4349cdb3904684994a165a8a894a6a1cd1a8584ac4b0a728a84d65b094292d25a9b2129ca34daa525650505938fa13f271329b6ea3a2947d29294d844911a8512946ce71a234dd2520939b6835d9ca1275272236524cb3c8e90a4e50946a9caa20c9f08d4195caf26a4e6528e984414fa4150a27d1a6b14510b092533946a9d4691)
(br 99
(k 6 9 0x12d1de66850b79e90a9710a930754b88907799a156210acb0ea3ba6d26a923a1d56e0d67520b8d0758ea25269113945899d36a28491f4ac9ea9242a6c7e4f422d235110a54cb60aa5)
(br 127
(k 8 14 0x24299a24414eab715d4cd213a82f9133342a4c24c8b1588b5b899c14b0954f64cc551052f8aaa724d0a8d15b998143acd752b99a168a256234a6a6e5e799c88b26ca0ccd1d8a88d564a4a3a54eb26911aacd1642992662674542a2a4cc9ac85153c94527a0f545468fa42c844dc5516b10d25788d3693315199c1552135a8ccc99c552142a944142a652973a94a1f4dd2483c894ce5168d08b1fa0aa5c685d03f4147256e528d0fa6e9244851a1f48d9a9ba572a92f4a51d2951291)
(k 8 13 0x1f5211a64164e1a65bd9d5396a428514d2ae53cb50ab112e127454cc42cb60aa90849d50a3ea4449a42588dd2724ca3428d1a970a9a2e4e4ee67055491d154891f40f6b727290cd5a625c5533e1245a3522570b7428369a6429c8db4d5210a742c256208d849a5222b3214545ba221bc8d3a99e53a141a44b96f2946a0a11b0951a4442495add43133271328d42ac68a23446cec9aa521f43ca659e4563e9b1464d54e4248ba12448fc44c154a14a5baae94cb5212ea4464f454ca14215355386d0fd05528b749c1b64e5725aa2c7d328b07eaea0a1e4234d2aec25460da6944a46a673)))))
(br 87
(k 8 14 0x49ca914649a0c588732050a4ea6c132a39387325a814d8424ea4ea6d6221295252855b8a31d55108b51ac47fa5a4bc8eb7c59ac1c66a518a513a164c69313a4a65a53a8ca9588db24d5b10a21532204ff4a9ad6f671461d4a393849d3273122814d893a4c93a8c67a2a274cfbca6d620bdd169a9ba5e29b6c8b0855888aa15326b0afcd68a4b6535b04da650a26d22935b9f4a68634088112263498485454c9cc4b5321b522814d845c925a6ce319ac22444a4c679ba6335a8cb3a9e44890a24a6db0fa485093a8974ea6d62089429ac4c848ca4ff4486b4ba6d6f43)
(br 95
(k 7 12 0x4e66a8ea744c96345162c714a3a96228c8aa6c455379f4e8fc2a68a96c1441d1a4c88d13a9b528915b94558a044c9622c53b5d0a956cf62644ed462a204a8cdc9d5289125432922245163695b1cc913da3434922990f69d87b2133b3f93aa55188b1eca549c0e2913da2a5390552d443dadd261021ce9a7b2821b4e64093aa529a474b13c8a59c92d4cc55371f)
(br 91
(k 8 14 0x13622c9b28ee63fd2ea523e47d498e9414f5495886b23b1f2727523a7d4c8519394092ea530c5428e7625c4dd34ea4683f92d225164bac5354a81eca79a8a7147379ddcc972769aa728152c244486b4b8970d2a68ca4ba2a5751857d126b4996912d3fcd636cc78fa2440c252a454b3a9b2d0a74d944751648f8fa9090596a249b903095284999c49a2c970aea7b99a0c54a2855ea625e8b4141732534518fe8929a46a5e532d4853285139a69394866e2242127541a5e5247c94d6c94a24a294317c8d94a5da614b371132914d4166e949ec8f94e2431f29e6e2731f2735b29e533b51894c7c8b49aa447e2a2d3090eb390998f91f146a59c8a55a6125da684cc7ca1c863a2ce1cc818f9ec4da5d1a2735b11a408db24cbe1468141936971331523a82a24fa91)
(br 88
(br 73
(k 7 13 0x1f44ba428d22a2649b1fc669d1094a88ab2c9b4e924214d6274fa4d91f5397c4690a8a841e6b21454f22be9a9f48d26a0d69aca4e23f87946a1432897576868faa65a234a1e758913596aba8522e29e974d84840915aeb2c96a1225e8652d433185f469ad3b670fe94a9229e12908794252146853c7d5229428e3e97c564e8b)
(br 77
(k 6 8 0xa92744a6124e9ac8a879399024453a33cff2a488a76f27d10225e4225e12548974ed0c528a2a762a07d8a9cd331f)
(br 81
(k 8 15 0x712244589dc5ce66b1641950725cde88896cdd4aa921237696968dd294ee13b3313a772c885274d61ac2767613b45e29f414b2da485361345085a5a772d297218393b4a6676747ccaa084ba0e8553cd4438ba4551f4293a0fe7d23e7725ea0a6a6b8786b0ddaba2a7d0a5a08998ac7d172710213b0f3e8a28fa856790952840cb509448beacf5312e529deb610b055b54116c678dd224c64ced6cba5844cbc87b1c409e494897a2c24949352060e9d3592125e9d26e4d50a41ca54e9294dd532d33220537abc267743)
(k 7 11 0xff90a2a5143eca43ca06124d442d148a94ac710a3ca065a4549aa0e8ad1499a8a9692d4ce0e8a9fd3a9f11a0ee8535a9c1e494c2452a8294cb425e5a909334844e9032d3fd0c4e87f484a525e5b351122daa53e25a7f094c252e4250a3c9ad1f53b6c1fc378fedd454e23b87f0792a4ae3f9dc892c8a594b6ecd48ac9cd64ac2154d444ae3fd113faa4359533fc9cfa48496aa41fe5a90cd5b68b))))
(k 6 8 0x1051d44892e44a8c8f85245d2e4b60a9b089a58890fe7d0f31f4da1c3fa661fd333e9125187d14b434da7c528a53a90514c2da244154a242a5259dece1d55d14a3aa5e862254b1dc48a6e3e93))))))
(br 95
(k 8 13 0x9308fa09554e89d52852d054d4888f26ea5275321172953499da55226454ccc1329da08b19ec9eba0fe46ab4a6aa4488cb4e953330994e840a76fa1029d2c6d727a2c5ca095ba28a50a59ca44296a2a96392f0a997ce458a9a9c8aba2d6e2644ccbd5f4dcb452e3e5ad39adc9d675314a2e23693d3a4cd450f32d588b0c9d510ad5868b1914a13b46a74a559ce52257456ebe43d444094d529632d1514ed664ed473306523c9d4688f2754b3954cd440935196409fd1a1399aa444b66aaca054a1964d926458a9aa89159d8426d523c9c56321)
(br 99
(br 84
(k 7 12 0x9f21c5465e4a6669ca4c6593d10b458792f4d46526a9d9c8aba6d0e24c9d4f8b719626d425ba4e521272d1261274f27d2f218e9a4998a8c9cb5cce8a52ca8c151729e4fa1e6a267672dc2853665a9e9bc2426cfe498b727d5a42d1442c86522972929695a1c1270599d442489342c863a8126a24cb325f530ae99cd672313390af2d1754ce7305a68b326e2e52c23e969312d8ea6d0ea5)
(br 80
(k 7 11 0x4bd3348494d0c9c93390cd44a43b9d4da9b0f24da942b695a0c959bc99a964e2052126a2e8ce33cea25c4559e5f40867499b536b326a4ac3ca1c8b10940a8ce23f8810ea42484a2a8f1fd02273294d53e6d1398289ace65225e27e530940a0d36ad0ee93a0a9a93545485ad92125ead926834d84eab64e52935accada6e56b7)
(k 8 13 0x6d2d65ba568ac74267418ca521372917f9aa3b1908b54e528514f9a95b32d61949e65a5642d916894762a1464591f8b136339168308f8b89f2289b3a9b44da4ea186e2b71735984a08cb59e5a1365d1868b2984a0454509409091fd1d28d0e9116e24eb7888691d5222247528a44ca49b23227e6a465374171628c3593ecb26e8630c8b8fab4a1a329aa52888ce445291893546526b326a4a535ad89b8d24d4fa6b45894acc3aa528b95936b740a749aa424765a0f321ac84ed06121e52b1fc9b0fead05345936b74484250282acd22a5)))
(br 101
(br 86
(k 7 11 0xa912254cd4938a9a98979e4399ad844e8574592f2b10a205222341e4923695c2369693459294b97c548ae236a62466a2a6522c4ff24c58cd53a5052d544395c448aa709409dca0a5212281a29274e8791029d13959a466a6b0de4f89149ac22f8a9252ae92912267a2a0426d021533349a762e13e9c9e4515029d2729128a9ca0a4093e46aa66b43)
(k 8 13 0x10223516a525e4688d95851c9d39889264cc99cad350f63b93f272529a95443ca2c9d194c92663252b0935a8a35024e5412329ccd5224d49d07367d4c909228d52acc7f92e4a452a650212f9cd4c4cd0329273354e8b3ccc999454cc91a694d4a6733528a94c844d4da48a435349aa4ac8a9cd441d1671276948fe45d840a3a1aa7619aa9b2d2b3153c92711999a5aa288cccd454b53f3526624d35a2c5c3f89f444993e89959cad3a2333550495c544c92b8cd148cc85224cd534ac4ad274ce6a49d339ed7495a4e58e674507d4ca52a69452672928a51a673b5366a26535536572d0b0cb6764b4b0a8b172be99cee6a26b2d94c8552b1))
(br 103
(k 7 11 0x4794a0f329296428103ca96420f2a596a544b5215152aaf2b2454204972bd365849f51c84f248490a6d22b11454e535484575096207948ac4e64b5152149095a52a451e252a093b8ad4c52c84544994255a265092354a9108d4f85f51490ca5424b52152a1502b3)
(k 8 13 0x1410c72f4a44dced4b1455b8812b69b9684c902b726e528b29a94899ac65a5454528a2527b40a224725e9da524ed33349331ed294ed1b394e8a89191ed3b9989dc669e9d4acd4479291168f448ac974892528b40845a6c8d5089e9fd4a11c4094a89162409120b12052b7ba2ccd3b171594ca525289b4d54214329598b3099a6a6ea99e65a1fd454de2a514419152b5124e4528d689b3887a04a525a88ac4fa50a2c223194a502232a2d653211b332b3155474e2b29dc545d6be25ecf33bd93526a8d11a999cacc5651958a6a54622954ecac564459c42869dd64b6cd6f62069f613c822ce29cca4aca521173b9ccd5420fe409e54b21))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x10008a000000000000000000000000000, 0x20040200000000000000000000000000000) :=
  (br 123
(br 93
(k 7 10 0x22a92d6ca7a96a74ec469322754b17106598b127673a282794ead948b123220e869929572505292869a9b429e7e26b5b9ca8c468f61cd67454ec7c486a63d8d611b5328d4e28cadd8c5293f433b88d57d4d2ac990c5908c38fd4c264a561ac74341cdc52c922948d3c8a52c447d17a6a36d20ad949414a63e8ba64b1a2aae052a3677594a6432b)
(br 98
(k 8 12 0x12b4bc284eb3510a21c794cd0429d024ad2f2ba96d043fa564de5f4d4c93b4bcb4a93372b32b58c543e859d941cd0b594b562284acac66b212629d82e95a992349ca633ba6939162a99a92d27eb907f26c9daea5a81099a8a3921eba1fe5a2cd3a99a0c7c478a9275864b93129b3b52c25e57632621736395a0c9aab64d67e23d41a6a63434dc5c8f91f4dd5226e8d58840a7440add061322453b2f47d664fc29d4faf93f2cd332f14f37a98a719753152c309997ace9627c5ce9a98a9cad88d214e64788d244a94eace6711)
(k 8 12 0xad15a8b14d21d12224931028b08d56d166b1124091677568529727f2b68b1ac296a22947fa19dd2b1f13a3f9162524eab494a82b9a989d26a2a52a8b1525eeb7539b8992744493aad14a95a1a0ca5a8655eb68f89927488a3e49aa666b30b992a6a4c5354387d4d69611252931b19fc97077518ee8655d314d5439d8b9117452829aa742948951d0c3f837dbd1614ab95143fa776e2a49d17cec274b9b4a8b4b8f8a5881196768b05492465459154e99ca6921456762c51fa59bc3a916779ba6c4d9122463246894c6494c5d32233294093f2868c9d4811294d92d56c51cfe324fe42995c899ab49f8ea46cd49f8752366a2648da6c5c2765e2349d99c455226c99aa541157314d446c5446ab29ac854acb)))
(br 139
(br 92
(br 159
(br 161
(k 7 12 0x31d4b2ba574ca4dc6731ef60cec531c432da48ace971f10a548ce358a6575675b2b631c294ce63dee3e10d63598992857683031c7d5ba59570d6418adc1883ade4c8fd2c449973363856c1c266ba4d5255455a835da1c4d97717763b299626d8e20ccb152a515a529326a88c9d6528941d0ea326eaf)
(k 8 12 0x4957663eccb4aa2c9dcc4095aae9765557f63135252a92ba56c650e26e83a849bd56c657a8c8c8d59aad22bea228a8d4092518a578bf974bfd96c735aeacc9baaa2746aadaaeda440ae68fc848f95b47cf6915984310e5b4df1f4d43790743aa5474b11a0d51b4894893b1f4dac6062c7e9656ec667090d151a236a2495735566a29aaaac31f123738c9cd6626a4c902b341c8494a44919ad9962860e8751cecaaa7a18a2151b91b08a36594d5753d25eb0d557e29b9b16bd9b1c358f6bb15d534ba44a76b328e3e27657d44a0ab227491888cbb5d1432eba5695d88a52a9ad8a6aaaaf28e6f33))
(br 144
(k 7 14 0x1d4559765455dce93211a50ad30908130c8db0aaeac987ae9e49bd46f74327a659354f6e611b2f8f87923b5132e8624450d1b09187b6922ab9e450e3a55dab519d88ed855928623c816a8699aab3510e6a1abe66b324a4c89eca41e5571d429252651a890da4693d848855548d4f6a22a23cc743fcf47e4f48d0fe8e9e525265860f2545aa42c743695242a3502a5)
(br 153
(k 8 14 0x28c579475b111a68ab8e8a11dcaf46acc8ea323fa243b9963144d51ec32224bcb1a764ec5d3795f5b9aa356623a954488d344b990ab0cd54a4d4444993fa242555b9a98ab3aea7422622444ad997355988110b355288d19659912214eb8908932cc346c469a15a692e661cf4abad7550af9ed3529b4832ec2b313a32d67351964493d59c448ea234daeaa4518c38f97e658aca3465a76c22bed611f2b14654d4446a8654abe9a2354d286ada9b5d141a69119ed445052b39abca68cea895e9115b5448e5353565aa44d48d22294b14c317d9ae9cba4ac9aa34e61ec88a6a8d65a756745)
(k 8 13 0x54d14b88c3514815488d29430ca54debc5194d61ac75508761d9cb195eb39ad5c15f35be8a10a94d5877d9e935a08a08c7c98a551b0ea218651a6cbed9cb2912b326b5109d59d06c72f055d12b31a3690da30ec6a296911e44d8ecf4d0d1b48a9abcf4589329d9495b295651ab5d0c357e0e59d1416252d06b7579a859e835b2be59d1452a835197d0c28c59cf455d4a5bd67a6d5453461a94fe21cb35dd0c688cb4e89b30ef630e8a50cb310e5fb0eaf5b9a81d4da1ecb342e2426e6a54954514f6abb0c448a3598b342cf46196644a765264ca52da1871fa1941236c34d1864e89b274b8db6822ccbeadec39ad6e5f4b2a25445ee86206a35d2768250ca1d345a686b3a2826d43546834d167452b73d978b3a86bb18651d6c5dab630c8d146d536d344688d4888fabacc3f865518c3aba966b3b))))
(br 98
(br 138
(k 7 11 0x2829d29aa0a3c4cd3a568691e54a2227d0f28d58d64aa89be945c5459ba345367699d574e22c9dae6aa88f276829165d2456e8a9088fab8bb3184ed548d5984eacc8f9989bab6c311f3320ef62aaa4a3447d343c8c3412e85054a4ae929d23d9699)
(k 8 13 0x5ec8898e47b2cbea3a32e6a14b7b2b6cb31d37ac8a534456c9159c46929d04bb2d3a32d8e295315351147a6ea91425989b91e415024b54897282adacd3b5d15a344a1a694d34e1035bc8acec629b59a88a6ab77b29aa8b2d221632869b11548a915a970992e91123596b34ed149989aa4cb34cd4d88848959c189da0ab49aacd3b1595363250aab43bf8a6c6440d644d54d8c965a4a4499a6a9d4695929a4eaa4506625149d2ce6a594cba1dfeba232ace448cab224696a1a6c2c319b98b9a4e6ea58b347d314de877708da289799ceea33f0409e54a2444b922855888f091215033f13bb0943a2d4566122b3122204f2a52c21d4a5096813888142aa63a276a92c2a528a4ce526d07947a8a8db6943162971333129650d499daea2a491a8acebb21))
(br 104
(br 88
(k 7 11 0x4fe5226ca90e61cd2f33a289faab290a32df57aacd425e9adb50b4584873212b6a6e2a9d059cd61225c54aad3790817d2ea921285276399369da2a344da8a4a49a9e4428fb55073a2a36122530912f4554d3426a94c84a191b45428ab5145353fa58599d6b72984826c734baaa46d1425e53094e84bca54d13a291094e909c492f550be9da35533d)
(k 8 14 0x9aa2a90dcc11a87a5a76a326a2265290d0c276a2544a2a751a08fa8ddca8ced533313258c892528ec84aac25222aea8941a2a742aa466a23a9a945a0d4494a6b09256a0a3b1510a26b094ea9447d2b8a94390a641d51e4e92e13a4492d56914d8ab11240ab29d099a5d3b3f13a2669aa449d9fd144c8ab48c844bd354e839d352309468a2a4225e667526624a2423a973aca44b855ccd1249a3c9d933239129d54acc9e8a994848d8c59d5e6a132529fc58e5e8fa6e9b8a96526ea50d68316d4f6cab39f84feb65463eb324227f63b990293a591523e3fa941fce76304da443989146a76a256e6a23d52b39d89d2949fa8a8d27e2449da2cd421642166795252226ab34ed44a6a7a2ad3723d1a23ef665aa666bf))
(k 8 11 0x46a6b5708b294ba831363d9073f2baa88a8a964226ca8e0e7e1627f0fe73b193511f39cfcada15673b040a3456ed33f485674b07f3c88d4d53a12ab12849d2468a2a3695251f08d2953a58ca0a7531a2d9ce65a53f5343dd6ef73312e4493526ba72267e47444ab444aeeb1a74112ad48cfea24f48f962a31634329294897204a1428a4cd45f9fd2333a28a3137438489ea854b50e42c71669a8b315a4a83fa551291a887309da1566b108d5fa468a4d44aa922868348d444695d429352156250c8d48d167e25298d8c264fa4d53a46acc4ed46a1941286919a83fd766295848465434cace42bb))))
(br 143
(br 104
(br 88
(k 7 12 0xf321514a2c2422a9b8488b4cc94a8b09548a1d65353c9f49984cd439faa68a1538928b43848c51373150b898ad34a992a5056e629474d6422dd4351e124244cd52849369a276d7a57214249acfc51e42891324dd0a264794d94d62c54fb5d14a5c566959692a7296294fa18a7aa4a1aa7299acb44ec5764b098a894acca55495d2aaa2aba99a7f7b53e8651494cb66a9d)
(br 91
(k 8 15 0x28a9109b48a244890aa507d4fd4d448998ab4c2662a4244550a9b52a8c244fa4e569468a2d9559091beaba7dbd88ea44536721d68a8d2428aa8a7d215a6173a2945aaa3b7b123359f95d2824490b4d18d21545a6a36a2b30aba89664492f51e12a293b2667e109356424568b7d3e92f51422499c4c553fa684ca7f414d43a9322ed34a6a6e9fa6a7dae85c567975453596d4c488a9ae89ad346aa9b5d11aa99c8a0d744caa34d8a87f29f4528e5b5b15d9094529b539685ca8a91145a8acc53b4e7f2b11a4886e24536425399d842922772767f528aec85394fd1343)
(br 89
(br 157
(k 7 12 0x485355c448953091e426522548734289aa44a92f89cd9525272a8cd4f226b2113345bea344553969973355459a8a51052952254aacc4ae24e71a42a8a8da8953a1d340fa912a556504c52450227217277ada82d34fd335d15d4fca9a8a2b1d1454a4a8ccefa4ccd51b5093c9454e65e4e4890e662a64a54762a9d)
(br 77
(k 8 15 0xc68a85272a6a5aa913546a442524a4ea9d34cda27485a28a693a3eaad226710a275223d8792144ea44cebf14136a8a185466f272b8941ae8a32452d9a9dc5367e9093f504ab4a6f623448cfd212429f8c6ca4852d2e9092532123cb4a426f4483aca58d4fc88a354d4b6734b06f5eca0cd68a2355d28b4da892f4a61226a4d6fa8d5764229b2f28b418a929174aa9ce5b5313a1f452a429c9d55613940b4d413789aa355d4252d2829aad3394785d5944a66b393bd0c48499428a2a3522294c22728aa44a8d15213a842944354ea4c9e4274fa26a8e9d49d48aacce204a2aa673139a2a744caa4de4a53928ea9c54214ea4553b7950d1f2b)
(k 8 11 0x23423c99629a61751a8513240a6a2ada6132b92051a9108f18aca51672a92a25649cd046ad373a159a8a8399558baa4ab0dec4d53b39a286f23a4d522276828f13a770de414a2ae2813b8de8613a55541aea9b391472d0be2744e9ecee506f650535a1cceb65349fa4234e5a5d109be8a9aedec2a6669fa4289a9ddc2658a4b4a6d451a34d355044ea6a6290546d149692d698a8ccd2d46a6b9fa98a2e4c5654569aa33f13a28f5146947698919ae7e5673)))
(br 98
(k 7 11 0x6d45cfc4cc549ca9a9fd2c53676a79372b0f24b50a5348ecfd229312d9487925281265a60baa7a1479245275327621491a69599fccc485394983a9b69a22c9b21c29f534cd4e4da4e7e4a54d56c9ca9e13a9bada4c4e91f333daa41fc7b99939398911329d499392654e4e4a92727f48536a5)
(br 95
(k 6 9 0x52d445166aa8d1ca8af613b7b528c9d46969311525aa5a8a6a4542967e96cd48a91552d44e64d483a2b5149d4c4b54a5344892d5350a0e73b4ea96a20a6a508f439ed5333)
(k 8 12 0x53d69534207164fd4da7caca6a7f3b54c4d54a1ac7b9f843aee9dd449f94b35a6ccc3692d2a223e87093f8a7a3d4d2228911e25617d4f0746890a35127f3c94326a438733f91e18d4f072528ea25220c67f23d52ab0fe276a62a5359d84b1bc7fa1840933070813fa24548a929b35999ed4e53d3b0fe1feb7510f652cd4408a59d93bbfd0cee20440a9a6d102892951ea3046ce49acb4a314628d2984a26b64a42452fa9a342153246cb4aea6b39a687f4849d935a6a8ca0935a69cd4a4755b12242a3448a049691a35a9ca591a4c9026f256339a7430de536a24d4d32a29a9be7611a91122672a26fa99cc0c3451a488902349e50e2747b37a8e7e9b))))))
(br 92
(br 159
(br 86
(k 8 12 0x2e935a7a77330c731aa6042d1494a45024697ca286b48899204da6f69a6c0994898cbe10a4898cd64d86b0f29b12d8e98d8ea98639ac204d62054e23a4caecc72f8a929cc74498e66871224652d6389cd666a5a4a7cb652515710ea5baa451633410c7aea8aaccd4c5d1eb65a453559a897b53e8b410baa7cb6a624434e9e43a9c1bda69b2a2bb1365b8b7948ea4b44dd052940b1e568308110e8953826a1d0729536129349aa3aa1c496528129506a3)
(br 163
(k 6 10 0xdb6d0da1b4896a97e910d53398e485455bcac23b734dab6832424ee8a5dc28a91274e73b62acc4da969d93b5bb4c5c545b696d9697f34c3c98e83c583a97b4ca0eef53)
(br 64
(k 7 11 0x5649d93662a7284d044d94e59d193a98b292962450e245322148ca462234c99d46765648c9396289169d042a5a71136d74244429229b0d6a79da34b390e9d94f44442d45531d29631ca3ad961a997552cd8d75558e863b1442b4e832d)
(br 174
(k 7 12 0x34a9b266adc64232aaa44ba10ea15553b5129a56c955450e5b884923191236d4c88718a699b5aa12244adc4ac64c558d0456666a986397799e94a12b626cea87ca8a7d6ee250e9b35141635225aed22a58e232750a32a632870d32a4f62a50e959981129d2a58e41c89519228714648a9ab7a181aa9b51a1c3a8b334cd24a9ee971d14e4d946136d54750e122d51231d5b96d4c88492345275633b)
(k 8 15 0x1ec992da4a89936d345456695a8653d5156632636968d0ea3db621ed8e9d2532d145b88911e4a5b2828495598854d94f3b28b719a8ada67458889ca8b1113bbdaa34127631e8a56cc6cee73354e8a2dc49ca8b65504aaa4ab093b9c8bbd84276c371a2cd6da089c5aef5118b5dd194a909b8d045c4a9a2a722cca32a53912a54d16322a571a8cec66ea62c5719d93b59ea29ccd69a5b4baadf55146b38225378b5dca9a689d1221bd474b9dd463b730234489bd375b6989a93250a1c5166aa79984d91d43b1e8634d3b09d31c46932bb438a69753b59896cd52153ccc5352d4da6a53d518ed0f6a49539123112829d95b5c459cee6a9d282495614e5459adb44d6a24ac9aa9f330b35dcee8a9cd3448c76e66b)))))
(br 153
(k 8 15 0x2353a54c75412728e94528b67119316cf5da08a9cd44aa871d3a9392ba5153a96d053250c96cd4a2a7296d0556514235aa2f7618ed44a2abb419d8316ba61d04174be39986752222872da0a644e95d35535506a33bc985598659d5d9dc743156341b4acc9d92a0ab968439fd3b779a8546ce95a144b5514e6ef3554a9418a61acc59a8e6a2762213ac328ca513a2a5131115a2953a96d050e274a9a83454b49525a34e235d4c8a912254a24244beb35596d2a56954d5d135a8a942644ca8ceeb39dd6c69a5610abed1442850acd222cefb5111e4a8c543895468c32b54a58cb66a2248e889bb9ec9da9e5dd3b53d234513714291a8ce428c59aac53e8669a563a589332dae86d1e4a7a551d1a7110a7cb49cd466a53c59b0e568d1519aa95534d)
(br 150
(br 173
(k 7 15 0x4a96d4c963414a4a298e61d4735052d469a09d6990751d9d539485598d51536d32525894aa39ae9c5f65228b619a8b1a68a3a82a6f0c52d4ca326aa6b4c535a7a2ad2c687f28221a6cb72ed064d541535a64d54d51e4cb6aa25194d505a74b238a8d34b6aa341156948ab21d0a51577a6cd4bb912da0da995469a1035da098d31c55a8294a8e6b392a6ae9530ab5854da2b4c3a94a58a8e6b4f)
(k 8 13 0x4d4c1a824c91d2660e59d74ae96151c51a833526b5d838a6cd54b4f26b392ba646e2a08b3a38d328d4151c9495d265292eacf2654463e44a898662da659d9c698b10eb1d5198f5da6d2c9aa8259d215168e0c9dd68345598b3ad6a796252d06d252d6763461acea794fa0da453d537d0da54b0652e86c70b330ecf45a6cac53edeb39819a8b3cbd1a29f434c853d2b410ab9addc030b0e13715d75e5386d2a25ba568229e6b4d52929534a68be619765d26a5b52528e8294929b4895a69cd6753))
(br 156
(k 8 14 0x41d5b1562ed6651c63a199c596b69aa2225275282816284d5475b6a8a0a776f529e494a82b3c2424459d9eb60a241cb348cd416691adc44ea2cd8a50495a87075a48898a28d0959dab5b36d7456daaac94b2caa2d6e22978a50a2b0e76a1c1c6194a5990e1ad575b9a9352954326aa3848d85459dc1c156795d909186a1aa4fe34cb3489114d68b5b5a6da8d15926c51657432b256e2399368751423d9072cceb295485ad67adc46ba079b9ced430a2b0cb3296777718e50859d467b2cea5438b359e7659d5594d6e6a9d03aaa6d212335468811a64ea6682565291034128307253694488d52ab42365656d2b8c843d6d11137c4a228d312a51a68891a52cad5259d6b12214b73b7a8b3b07f31d865996d245465bea22df8d30e54d15a75b9a94f5ac6acec639874d68a9b88c8c3b9ad77fb7d6ebb4d)
(k 8 12 0x5f6e259d4ca6d6d432d22cd69a1ab6186558c33f8c34dd4ca5945b3aa69a1326d10aa94eca4928b3166b1a294b5145f6d25468a8d17db496fa1aa3532d22dcd352f1367a6941153294e97d2c4a6d14354812551212a89a68bdadf433693b41aececa591a4e88d4ecb68c350d1b4b59cbe8226dac3a5d4e9a50413b41b8d2eb72f2aaba90a4c842a4ab39a8929e54a1aa36acc3fa961e46d599594c963472864ec6d59cd6ba30c61d0c2acf254d1c8916536ab2588792a491a3a5e1362ed0c565613ca8aa88af3b9aacc409092c67643a951b21)))))
(br 98
(br 156
(k 8 15 0x3a9aaa718e6aa949b95b295aa14aa2b5452276d5a3a34a0a52294da23c6391ea2a1d299aab4468a0a1d4a294da354a520e3d94a874a66a9d0a54a4f28c8a52c8c718e59a666d07b69d166b4d0f23689d3d81b7134d3ad742455a4aece4596e2349d8894ba38ea15b4cece56d16caab499a9511438b0a8a9d16da2ab44ed744ad454e8b39fa62d511a568794ea967626ca70f22cd551e6da9d13a5d483a836d3cab52d94a044e8912b49d9a852b55459d9291aa4eedea51474d4a195b293a92995cfeda0f69aa1c4c5ab3bae852ab48d1371d4da4d55a79a6a844cca121d1e6a846a5a9d1072cd3a96e64b2115a0a32911aa43887356aa4cd2f1fcf29d4b50251e422b57f27677176479074655a911aaca8b39d8d5a3a76ba9909d889334ee6a50cb4d6cb34fc50ab49d143b4cb6521339ab1c95ca443a649ba969aa9)
(br 153
(k 8 12 0x5149125a46840d3d22a7141429054ec40d3d22ad13f3a93f9dac42b55d9fa842949dbb852a3c9d9d8ad2949da794d27f3b58941535436912b539215287910ea5398aea769e4ed4d11b2127e9d5094d22a79276a6cfd63590469ce2a091a0a745f873599a60e6b34ed1439cb4b25657b1cc505594ed14a0cb5022744eaf68289d9d9dc82a8245712acd4eba4ed2f90a641ed4e4789d89d43dcc3f90f5b2229f8a6a768f5988723d4a31c88a556c18ddc2951f3bbd8c331c52a745154e4d52f5358e7b10254d4e9329a52a3e9ea9)
(br 150
(k 7 13 0x29a535a74b25297983419a75b26ab4935aed4c624b1366c4a66625a541528b69a69b21e7e2cc3fa948107952966b11887f2356926aa8d4cb48b4d7541a9b068334ca290e5292940852d4cb3588c6b62a6b11a6598b13baa7291215b58669a6697911664a5624bc529fd454c899959cc28769948a9ad32931cea27fb352d4356e0a29b5329b69528adca5022b654e7f2910a41ca554a634d588a0d15334f)
(k 8 14 0x4648c9027907959a6420475548564f28159953528ac9e459a651b6d0a99aa6251d35169564f33b59d742cc9d39aba5894d29ab13c88d14dad94d9dac63234d912777b06d2dd3a529cc164fa4294d3cac6b21a745081a2a425d25ea092fad8b334e777b26297a8225f459587d23448a7676734cc5431e325355d11b5915b292b229ead94a045cd472c9029914e8387359ac44d49dd363229b194c8815d4d529ead26b4d94a468a1424cc1428b599da044a6d2206b25143ca051b6d908a6ac42b68253632992a634d532a6734095363d662a28288d1453d8e54c73a2d65691325685d40ca53a28ab4a6d5316960eb6a9a0ca5a76a988713a5d98f5b419452ba7d27463911516393b2868a54f325165231d2954543b4d944d49aa529d2529aab4a8c753654eee05f4dace777b222a98a1b1c3d94a9db4d3d533f))))
(br 156
(k 8 15 0xbb294599220f2b34bd324bc815281b54a91b6a340f33b4bd465868a25f3b998b72343f93679529354ed33296ee60d3310e2ce77674ac50cd6b62ec5ba8c5fa445f942c79f88324c9914bac92faaa24a5136a19b41e4a2afcb79da04529291ed4335c6a74266324da6a5b54151cbf31d0213b9acfc5286d126814d67f6d4889b08123e7620536b32253aad0755997e112b7489322dc9dcfc44a842fcbb9f85dd0566795685ba2410244a6cb79da8e4ceee4ec9badacc48859add4650ca1e0d8f3f4ed744fd5d4c8ad0bb464daaea64a13c85bab48d62551141a8d74528bb31efe3dcd5234d)
(k 8 14 0x50e3a9a9337931a63d64a088f9d976a197d27f599accc638b731eb231cbf488a50735994b590d310e955d98e891765f9129199d44535594a5421664648d53aec46afd325754d589352c42c8c7509635928646a653a2b56d1365be153517e99488588bf2cca12c53b591462cea6468bf4893a9999d14598b75184e9194c962b317e58d368a2554d0b32468a9da885db4d510fa4eadeba1769511ac195123526bf077518b2a64b1a2aceb612a265765bcec5b8b79dd042dedb3f09da6248aeda61414acc42149d58acd6f451459d931be94d4fe8351a98b729a588a54fd6e50576950b74da762ba9fa8c9daeeca1b44da8d12b3a18891133b276952fc2ba98d4676bba5c24838995994a2049f905216b2a10bf59a644ec99598911e54b7d468599e44247959ac45d8b336a66bb21)))))
(br 131
(br 92
(br 144
(k 8 13 0x13f5642e229d03515667e9ec744f6be26cb330eaf291861a4834d95d6295d55d3faf88ea5aa523aaeb56a3472729488d4f67e4d53d5766e1569a9335d142becf68f531712db65a988dac93f9a843a9c9b2c2409468f27eb38e88f1fd3911e4da9c494da449a29caac4893dbb9394dacca2aba34e7b53a3d2cb6afa96b2e26cfe29f2d408a1272a32ed86294b30d33aa8ca5abaab29e4f912ae90c59887970ab30e9e30d136f2c2ac986aeaec2ba9babaee7f8e8284a5a7a736f14a7f1564e50e2869e21d86aeaee6a27d350894d93e3fc742a9133d0796989b3f896e0c478fed3c98478d53fa6cc3ab91e8f43)
(br 142
(k 7 12 0x13b5b4ad2529ed1cb4b0e50d2a5c56954d7450d3bab93b5195728caba3456a8f69549872554b1673b50d2351151187a6d8ca69776727f47b49633f88521c9bdc54dab8368fe8d1764787f4d9cc47b0c4295226ca94d4dab314e3f85923cb354936a39d83faaed32aeb32ce59a8e965745770694d5c9f8c3c696f12abbabd3c51c7f2eeae51a7e872d)
(k 8 15 0x5b51aa911ab39429d09952d9f4e9527f26aa589da096d4689d5754291151286be9b8b1a9ea7572ba53450d75224e4b9d46af3f142409672849ed4e8e2a48515242cf4a9936515525f442ac66a9d9d8508a1afad33d15f508d1b4d349ca9e61cb4a09695069ad504ca6caba38a7cb50285176a38a2ce4b1265869da196d0daa912bb3a75a518a9e8a9257354ea84a7ab74588ca4598bb29d46356baab8a72baabcd5362055d5ccc3af95f574afd5c5ceaea2d6ca2957b9d4c4d89aa149d598a2aaea74ba3853a1ca394e9b29a8d13629cbb46c24aeaa6948d35b682544afa7650d766a56a767e2955d0d347ab4ab8b35d8fe52a34528b6cd51b0906d4d9a257d5915bae95a56d4b26d9f5455d509d66a2b6a1468479fd4a9d9c88514e3f8a31fd4a26d6341186a5ab62354b56ea269d365b25)))
(br 98
(k 8 12 0x49aa695a74546574d09bada9a1534d9ba62234a6aa454ada2866a9d95ce43c840a9e4faa4c2468a93f8c32cc4fcaed25a494ad29d13718511ab849d2c9d2772912737b4aa47fa6e5a4a9ae9692a6a2919fc7456899aeab659c9d4dc9bc7459a6ea9cc676565472720a747d36762668f5309fb4a733729a58d165715166a893fac8ac9596acfd378e82bf3fb4db65229ca91fcb8cb4b490b5da395553d3730ca79052051a95db4415719bd76a64e49913226542bb0818ea6aa91594687fa3502475aa4e42a69f715166e2bb692368e9309ccc6ee51c934daccb68a9266bb53a5929264bb894a5c8f618b151c7f4ddec4a4990de50aa536544a143a7c4d6daaece423d262c443aa58624d3e515295dd3e8721)
(br 106
(k 7 10 0x1530a7ab936b3046d2d53598b352d5b5fd1c2fd3216343a68a99369acec5dd0d3b29286255112ee569291d2a6446568ed5c50d315da46a213b2925325a28a3a754d08d59859a757e2c5772584cfc256d3295321e54222d624f49b93da3a349f95d4f68e8ed2d7e2cd2b50d7721)
(k 8 14 0x11512d90d2ca8d4c2194739953b395f4d4fb2b22a0fa7f24b5b51915a9cecaa8a5929214a45153b25a395547452c9425a92a35033fa58a3a34a2939af891a893954a6aff1329a8571ad47469cc23706234a523b4b1063da154f6395896a951d1461468dab92251d4b3523aa99d87558c4b68f3b13e5d494d367f1d28e5294713eabbbc8686b3166aa925a3890d566e4a5251533f2a6b1cdeb61672511a9fc74a3a3b21a59251393fa945387f39d8c92a535308ea34d623473a3ace76bf2c62a7294b67658d214b65654d3f049aa75f84d152b4b4af90a4b68f214684fc42a8b3b84ca521548abca4adaa695d14adcb4af8afa36a7219a859d476325b3b18351d3c4d6eea7c8686b1))))
(br 92
(br 144
(k 8 13 0x2bea388d56547928abaa8859eccc51afe5658734cb0a7b51b9cec4bea2ac9514f6be5a6a62eb6925a8caa3934ce8f2b11d234854795154d33aa93327b3b0bb2bd1a42cad668915f9a897d563a4f6a626b6d9d94b54c8edcd9646551564476a25f0d5a8ab25468e545595da0ca8ab33307b429621128526d0699a9e562853b2aa34ccc40d4c8e91a96a672b2a6cba793309aa867a3163b731558ea5a819bcfc5566a21499a1cb090aab8e881085a88f2ab21d1a30d552ee61d4446952a3cfe7a137b0881439571d4d65aa5)
(br 140
(k 7 11 0x14d29a8d0a726d66a1c74a1a8e4a48da694d166a1c76a250d11535374d6baa90c520ec6618c558e7e13f4d28ea696369598469336313eb4946b32ce5a4c729a94966a3c1cfe86264699473f0b1b4847b2c9f51ace772d1664d5113a935ae9353569a27f352055a2eca19fd1a50cb311a4cd365a2b68d11146d3428cea2b67f46cd5522224cd3453532ad16626ab35da352339)
(k 8 14 0x10eafa9a44844cac489535b59d4469a6a5488d4bc46aa450533adaa6574c714f3395a5e9da8cfc122558fe8da689b29ac693a8d08d2a48330cf6a159c265354e9224d952b3ad89131c50967519f8a10f4555b53d2ce4d5592cd429fa765215e449675b2b73f97ce4449554ac68d0d662cca507559d753a294a7143bd8a1d4512b3548b3d34ad2cf4724a4f94359cb4c950e26cd33a9875c455cd36954d7495897acca7998955c54b556864cc315062149b59cacaad0d222051128e40a345357595a66a3da553519f8d32ce5e5713a91b430a89d48d279067b26e99a8628f692a24cd8da1d3656a50a332c9fa18a6da54795acc146a7146cba58b5db6562ab831074d0d6152ad4fdc454a9b29a1cfe5b1d)))
(br 104
(k 8 14 0x58d2f14b212771523a4767e09946a3b3f9092f09da4933378a88f4fca6a7f1d2569fc85521332109d9bc554ac52d256e5e4f49ecbc2bb69afcae7e274274a994d6c54a7f2b99899a764a16748d0d5d15250c89274a9a8cce3a17b4d89ba9cbc97cec4c83cd85496283b8f699282a6b16b7338a92f5a4585259f99d0baaba8a349acf44f6a21537bc5869aa251ed29fd846351b494f6e73b2a297a7e1264c97ca74ed2fb9d4c3c8a3c7452a36a229529b496d276acd4459559b6d7e7f2b90acc9f933548b31524ecfe8a1f4132554ba349e89946aa43ea7a5651a859083eb149e8793e9494ea6e2ab1)
(br 98
(br 138
(k 7 11 0x2bb595357d0794c949a697c50532576fb371739f85f6e6b3a654d979692935111e5393f679bd4cae9412fb5f1234d998a51264cc9159936995365e31a8cd7c2c4a5beace995366f5b15d4b4ad2ba9695d4b54e1229b56a044da94ab93356a5ab1a082b6824bece29cad658b3ada6442840a151a56ac6b21855d5244ce925251a52a469b3b)
(k 8 13 0x7d2754d2b658c9d23e9e9bd145355297d44524994aca893554e753a2a69b3f29a88ad2564b12b450d351a1432b66a8d26e9a8f74d09dd351b514883ad153512921551253453a9334d2d35d5493504692e7f4cd344fcb1b491b43135599699fa9b3b96c64959431fcc2536d24ad02274106215672b29a52d0ea2912222cc9892f1114b4d29b4bb4aa67e2a29d1415a6a29108121d4f27d4e166529a47f47aa6671d2a29faaa4fe5e5b52fa98a2aa319524a4db55d9d8c5cfc54d739fd2c26aaea45662649fd8549a9ced964bcb6a5a65a5f5325f3325e4b53fa99962951f3ba78a94bd452b22e761a5971a9cfc5494997a966e1e4a926496ad29709723b73418b12daa799cfc5d5524ca94a9aa2525512d35910aa723a4891d42d1cb8ab35fb58c39e48e91b51bf89faa28d97ace5721))
(k 6 10 0x23a9d057513254eccc56a4a4ece49d9332112e51450e333956b1c568ad4ad064848ca4b5b28a9084153b25adccc5368a4667290cac4e632266433b598694e49f9218ca64546669ca254ebb))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x100088200000000000000000000000000, 0x20040202000000000000000000000000000) :=
  (br 123
(k 0 0 0x0)
(br 143
(br 74
(br 104
(k 6 8 0x1129347444a0492a5a8ea349aa3a0e6a74cb04968759a8758e8a69aca6a4a9723a9b469213044b536854cae4469322666e474a71ad564749d8f67715648485959ad721ec8925d02b7)
(br 90
(k 7 12 0x93a669888d92a5b051561e4ad4b53217371285034123a4689d9bc4ecde734c94b132b0cec5f29d0254cfc54e5a182995a6ba455471f46094320a6d4cd76b3212865757550e8e2ac9d156a2986157314feba4ed6496ae499a7ea28b70ab98a7f59ae88394fcba877d2dcbeae4a7986adde65a99a08ab172810b3be96e990cf2657255d2c4cd565cd663b2b)
(br 92
(k 8 13 0x24a96d1c22473969096a9034112da384893b5d53440cb6822ed334ec20547566fea1d2e3a54cfca289fcb5324b5024fc515332da38915a45bcfcb49473fcb5338e82365b4d29a13baea05224e9472148196d06ce0854c9bc96a045a5655f4de245031d27e4fe3a26d4596d1e9623ac1276b32b1324681e4db5d06d23236a66bb59a3c8495a7e534a0d4caecfd2d3695118639cb455d4e0e56c8d4ec59ab64baae6614142d149dac8754b49da3441d5619eaba9a678f2a699c9e4335)
(k 7 12 0x499225667721243350734c8a1a68399e493aa3190ba24f4539a848ca4a1cd25aea253a51d41848508464264e8d0db5d90acc4ea42848852ea9d5092244adc4aebaa68539663dd1cb79d85b9533f28aa98a72a4da96c860a1ecb7266b08a9a9a4c36a664ce0a9094d2b4f218649a75527513a3c82ccdb4d8cb566a354a94ad358e852e57594ec1cd668c8399b6430527e56433e8b4795d3482cb495c7532c1))))
(br 144
(br 150
(k 6 9 0x52c448d1625321368f2ac8154d4c599769f86296acf2cc5dcfea618a2cd6b61a5ca4a7854aae662ac54aeea735)
(br 70
(k 7 9 0x1e4a10f2515539a96ed1143ac8a99a94326735358586b3292ca20539accd4f2b90539437b9a88ad645994f054d4f2c516a29cb7266b36a8b516e25c4c9e566d5a394328761296958b3a1b444ca762ce86b59484b86b598f254ae42e666d19adf450ca1ce49dd86521e454e4a6d12236a04a2ac2a99a8b0952585030528653d5350ec3295a8911e5590a72ce52509594ca2ca2a0a514b594a058b6d)
(k 8 13 0x26440a4b35054d4e6ac12524893524cea4d4ba97b53e872940b14565324142ae864cca502b526ea5a760a159d1d6a12b4b8eab92dc2043aa84f2b31422454340cedaa28aa9b04d531455922408b34cad60a4ecab2ec2cdaaa1142c10b3609aa919a8b551462844d64815ad4c2ce8e304b582a64ac8828f63cd1d32276b9132b340b5440a4a2cca960881284c16285ca05ab3536d742dc1e5554c942b30a159cedaa16ed113bb0aa6c51224495240ad60a152c507548b442a4eac19a83cacc1327959a8448a6a4c8995bb4440ad6fa7d)))
(br 81
(k 8 13 0x27626d3ba287b4ec9ba8a749d84cced3b3913a4cd43352764d89ba88a14a49913285a286f20444ab613532b625a99a5939139b1adc4ea723cd667624e264811bd375b0992046f4dd2c8489d58e8b3ba9a6ab90b08b994d8c9ba59390ada29299cac3599d894c9c17299204b73b0de46a6ea6b527e26630d6c9ccee6a264810f64767626d321ed1b3f5aaa49d89ca5d024d51e4ed294e842ca448a75320f65152d42a65724249dd3453eb72d0854c881489f44094ea1aa68d5b8930893ea04358f62768f3e88f4da356ad1)
(br 165
(br 104
(k 8 12 0x12915296a9c27f65225522650a51c8148acc14e8f4c91d29a536233355b044a447a6d261fca722556b5093a754d4e62227693ad54d1669da094d49e3a4449fc744891e425395cd351a136b507d47b052629ac14e5327911117c8ed3d275588e86d475564e5329b157275994147450d1d48d344da64b4a7e369328889ba6899a389d4b63a8d5c91d4b4b4d3c95a6ca3903271365a436a675b41d568d112488fa12d476533f4da4d6a6b)
(k 8 12 0x514c5122a2b044d956b50a94a56b2d1599d98393ccc306d2305223056a356122ac6a956accec92a8298c9e667912d30512bd85ca36d2574a9d1c4e4f25ca052226426cd6b91221aee24b6b729096ca44cd84f6815a92953447652b52a6286b594c15533f05cd35560c69904ca22b5a0a3a5ce8eab939393542d673a71724b0915c96aab4d91629aab58c4e96a206729b06354d322a73147454d6b4155c9c54d828b16a4c899aae3a18733a693994aa4f32b))
(br 172
(k 8 13 0xa9b04609419da6a3042ba60d153244e65314d6662baa89512658a9d09d5b8a2d8d32c108d448c151532b59f88eaac266ab5a8ab2653b7d26613b419cb55290b92d6824c53b0ab5ad062a2ac98ddd631aab0cee6684d4c448592046dbdad21aab09ecbdddd3b999610992ee763d8994dd6cc15acfc4cd5621f514e93b5049da870f09d58d5659e77339ccd4f2b305b982994289326d29111468fa895a8b3272b9136b512511a4491da7a77334e56a2cd3aab14e4fd6a931829ca64f2d1)
(k 8 13 0x2d42d6c2304b5a2d1c26582b71114e9033315b4096f43085287192dd833513a9693349444d4421533456a822c88a44a73c94744aac4c622a3a65820da8115646a2496999a0a62992ea9f881a2a5b295ad4c515222ca1f4e635d1436cb53211a4a68a91088d4d3599953a6a3ac15592d234ab26ca2ceca6a3a59a773353823533450b34892d4fd33435b8446a68d54455d04a0de451c8d55aa689136a9953939532368a23a46a6e7f295ab4424e96aaca2d768629a939995118b4d49c46a222ae9b3328aa7d0e6a14e811264c98a9d05aaec9ba1ca67e2645954f9fa4c55896a74939f8ab9ab043ea5a468c149867224c155b44469564ed02688819fad6a6a9))))))
(br 147
(br 165
(br 132
(k 6 9 0x12abb0894095355d214c8a390244d752ab328e9484695eb39a8cb4dea6b916657d499ab042ce52d1)
(br 144
(k 8 12 0x33d294d48b54c4a56a2d54624c8d5d9dc31516153359f867a355da9a6c9a935b58aec151d204b6a3b6b19f3547d3c1dd822e67e94d0c20572254c1be860ad220572d5a3cac54cab18a28e49c77269960a6217251953354a67ecb1618e846df5474c8c5265022d2cfd74be9765a68f7f23aa3e5daa24a750759997c4768f7f558999934c68e3ba6444aad9657c156b95a5ab4795855ddc55a7f6b1775aca686b3)
(k 8 15 0x6a89aaad82b316955b442e494ad5a21f45c977434a8932ed2b137b283da656a9b32d52264ab28695196a4899ab93599aa44393251d572b6084c8dea3a6a9567851aba54cd467b16304a36acfc6a9029ad241dc8f4693552556cb1934c825532635c84ca75aa2453320535173be9ab4755cac2ed7dc19564fed74359c742757655889524a0ae420549448852349d5c89162d4411a4ed258a2aca354d73452b64e8204be6b558a313255dcc55caea62bb6154d299f83ba6411a812faac4a6b65f4ad99e99d45567911a4ca8e92b52ba44a925082b6a4a566b489165f25698a3d56555315143cd2532c159845a4a89156b323a11f2524a9db4893496bab52d265949add14458a2acd3249945125aeadb691675b55b05a22cd3126a2ce7f5b1661b5825c91d2a28d5a9e49f88f26e56871264c91a2cda25ca8d5311)))
(br 158
(k 8 13 0x10f56c2a60a8eaccc104dda6caa0d7426cab5996b2ecab1722aeeec1172cf8e8cf19655ace53211292a4b98ecfc6a8bed5d72264b7af8b31525caeed62e4609737d132136b35c9698eb568e182b9182a99a889344b92d6832b23a22499ae8306ae99182a914759ae414559d5e87291692ed4713f4359b56420d184d6c56d72cf1965cd5b59b066a1978b1aa65ab6b32b6a395b2dd475a9826adfe922e4b4d1c5cb3d355049a85baed47b4ab6d595cecafa820995c84cae52a55acc5497255d32c113b59b56422655f182b4dac5ad06561ab41a48cb56c2cd562ad72a4b066b33)
(br 81
(k 8 11 0x4d6665249f33d339d8485376b13667cee864a53b1092de774909b379161f49b1362f3bd4d35adacc94a22ada2a09d9de6e895b93b09b9dd0d9713a426535b13a2868f4690f4ed333359b4459a7611281ae881454a1929adacea6474adc44167531669988dd69219f1d19611b114dd4cad99f3b9f8999564dd4d3b19e33e762ce671d15699aa650d379dca642b51324451232e9983ac448490329adacea69a82d6b38ed0d3b09d88d6e7e53d352769ad749ba8650c9999c7642b9)
(br 74
(k 8 12 0x213472924ad724b5a25249691995ae4d14092b464a9c25ab4126e2e4992dd7667833d56850cf55a6e8e33cc1256d11515e56b3fa182644eaad668acae671d166142996084cd66ff0cf3cdf51a0da6099e4ae9e3046798369a1d1c9997667ceeba0b34dd1c67979a3d74356af4917667a6e33cbb5854959cec5856a1f48f608ab51d3b4ad673306aacc27cf2c1be93f1494cb04558b92aee6b35ad0e3a2ed3705c982bb33e6ea7d4c59cce6b2114590a6a48535a39359982ee4361496a626a16a60c96a6b3ad833d5753a78c131f4550460c94988995989b11240932b35a93b475832112159859aed825acfc54d1260b468705)
(br 144
(br 142
(k 7 11 0x33cd509b559ab4709bab86099eb92d2d5a3d74306af491aa5c957aea922d3472ec5db2ec255e6f3b16a29ea90a947a7d822a21aa9f6094755dcc132c1132abb9d54a8cad67332a2aa8ab0834ca7c3e8eaa960862a6d9e15611a4cad5726a891265837d16a26572265aa1d557731735ad7755d556743)
(k 8 11 0xa1acd825ad1499aa755176314b5408b549a9f290aaacee64ce9f350b36089962879204995a8a7d4d3b169a9d0cda244459669da844d96e59a04488b94089b292b34c9b5aa2cc67d3c2e59f370cf9bced339ad74277775984ed3250acdaa133b9acc3ab066a2cca11669ab04b5be9f43fd6611635acd4213335a529aacda2454af10250e0a54e6ab36293b29e556c2a1ca49b8b333ea699cd5722a699a86b3196a7a86b5314a78af19f8f2de87292662cd96a7cd6da24ab328729057ace86b5256a18a19e4a10f29959b56fa8d))
(k 8 15 0xa91295aa248eb045596ba2844a4b6924a516cb5ba18a0a8a92acc2cec2c525a92a26775d28a496ba968ab29e3e8932ae86b54493925a13ad551e735b2ea4c84d956cfc78aba3d0cb08a3d5531b98d51aa9d16a6ad7494aa33309d57582575a25749d5ad14b6abb474c6b7111334e95d11a895a89d95b3ba7ca3aad8211a8968c95675324a5fe8e5ad76496a6152bb2524ead45b561a285adaa9d2b71a2d4d52c2aea764a2d43c93b8d116a8d74af88d889479cc96a6b3ada9e16a9b094ad536d1176252b54daa4594cfb596b5d953adace873f099acd3a2cd294895b53d52091adacda215a2b567390b34ea621669dad953a7aa58335))))))
(br 135
(br 149
(br 160
(k 7 11 0x8ca149b10a689315aa642755d42b549a9352ed8a2656a315166882b5022d5326f2ba4c85ccb48cd7502851a22cccf5ccd52b6715a4288915d4aa6ab32dcd1132b94e84c53642d744c55b3795d42a0467a62ada656b591122b35d4d5665b9a221cb72652d5c84daacd127c5595b4c5664fa656b3d)
(k 8 16 0x596da2a667511734d10a2151e2be4daa29caac20557531369f5a949688a9aad4d13b395c8ab27d396a84293ac10f25090a4dad44e9aa8b0b52e672a4b450f5916762d561acacb44a6aa5726a89b15268813a9b5ad7454d4716ab2ce2af16b90a14fb56be3045a9b45c8995ad74236be14e9b55b44152b9a68c3558a4e2d63af9e45a93668855a9d1e2d4c32e6ce2a54287a9cf4988b35d99e516b64f48f275823055b6893915c8ca735b5c8b94f69a11b7d5742744090f390fa46c871a4c54542d6451460d7c42d5eb214eb95bcf5ab3b09d628c55089c976c529a9693a45836b549d3b91ec14f86d0ab99b0552305a214e5daa572304a29ab1911aa929a599a157d9e357522845e68a536a25dc7ae52a1a28d1424f8c116350a752a16739274f2d5ac953172a4d4460a745594e46aa67b35))
(br 153
(k 8 12 0x11123f164a896d0577670be7f87717d76535159d9575b2b256caba082faae2227a4aa658256d8a3149ec4496ab69ed3553492d69d96b5268a2cc3f9f4894ed56166ab5aea6157539282aea73d28c2aea72588846a1561ac8a32544a8b351d745a9673d095558b092551409994ccb682d129a27e86a484aae45d996a9176b32d6a1b122863aaa49f4392ac1b389f255592b2b38c8ff27c5c8b9a88b32ed82950913049d55b464b35)
(br 157
(k 7 13 0x28aa4c649e97d82905ad8585675d10227a2dcc52cea6aee65394cd05a20d1599834315360d3e6b2d07d829614687b2edaa18b6118b352bad5d48a714f4745862d2460d849888daca64b9cd596161c5d1c5868ecb1aa586f627a9696ac1456a6a7a78b74c45d961a3acc2ae5ac105dacd6a608d11c533591612ed6607927c9159b159e60cd42eccf4c4ae8bbaf98ba959b568721)
(k 8 15 0x272a4a7b2149422c45936b33464b8b16661937732eaa29a24f6422ce5ab58a70e64b5354952a26a73b2acd576725b5b09cb04316ab47b464a4d48b1416882ae0ac19aa9e5a1aa5b85ce0f3562a9c24d1e183054d54eab2ee434f11e5598a13e43b169a2d42ad6b475342ad6b4117667ab62b78b62982a68ad9778ba0d4d6613ecb26c255574713655d4c2e4b72d51232c55d8c9b59d05a229a59aa4d109fbc9619cb0456946255565d94d28d97679a9411822ad662e467956c1accd6323045057655e2c5aa6c33c4dacd7229e43a7c9560cd42ccb7b4855b06b22d4b3a08c19ab464a33c4d966ab13659aec5b8952cd7653d9634424d1eb54dd7c136b35a983592a653d562345a9735dac8ab6ad1c11acf1395499e9895359b14afb453611a4e502cf13654b14c161854aec96a7ac11ab31a7cd64343))))
(br 149
(br 74
(k 7 11 0x11aae9598aa645c86f52d5e2e536183590e64dae64ad52ceaccd54117657899598b51027d18657a3e6e34556286aea8e3fa3c5668eb35c8b52ac4cae450c7f51cb35cdd4265475a8b35cd2e5a2645cd643e8b36aa9c6ad1e7e2742667ab53462b1d)
(br 67
(k 7 11 0xfeb918a4756b29096a191e5a8a2a52b52729089da5b1490a960d74bafa3d4e4a494dc44cd155b5789684eca71a4ce6b6707f3e8a9a731124b35b389acb4acc86bf4b55b443149b4e81e696c526a1e50a52d3ac1539212a64ea6ac15089ca62c1344a155a2ca58c125c5b1534a5124eaaece2a6add9c26ea74b9ca7e90855ad63aa9)
(k 8 12 0x304a89833f4542ad7260ce49fa728b27e2ce9d235259cb4459d56c58995355e166ab9293754d259c9113546ad349ba667e35446ace96aac6aabc6a9569b0c54da2c62caf55b44d74b13a274795c8b8a8e8ea644b8854d4e6ab6082ea3aab0d62e68e8d27254cab8aa3a995a8b3132132a167b051615146ae4b5475533d068a66b2564b540837902996a829d02d52faac8af68902995c859ae4995ac46d645ca05562a4235a37d11eba9322f299beae45a9525c8b5ce98b3717222d1d0f2509f45c9a28d4cd642be9615679284994d8af132b3145aeae50214226d32b30e6ab45b568e0c3abda4a4d941e533591696285f4de992056b6d1695663a2be81566da05dc4932b5bea345084dd1ca95c84cd1ca95acf65321)))
(br 131
(br 161
(k 8 15 0x13d2a6b3156d126a1dda228c54692b5598b304c9294dd26b55495159a6c1676bb78b549d2c5c9664d552bb9fc746898a584b0c756a183355094512a50b55661321d542b3102acad647535678953f8549354ad4c3c8952e9a15a6f6565129cace8eb925a4b93f579471325d28f7b0eb3959952c517282a52b54d8a7dac28b7718a9b5995f59081bd89ed5d5f5994fac8b31375a9729bb5c742cd391477bbba9e33d39578b3314b94dcd696344408cf9aa8e398feb918251d7353102256b22a4b915260df66a344b92d68e33d470be3f99f87a985aa56ce3b252af97b0d64b92e8e23a9123eee33d47354b54dacd5618b2911b35182af8aea655924e3a30455ae66a9523abe8b9aca6a4cacd7721)
(br 169
(k 8 13 0xab25446ce56668c949ea13290b59ea4a68c54305aa166d5928c19a8515726acd51a2aaa7cd4abad339ae8d55546ad2e7b210a9498b52e54629c94972a32a498a2a4549ed151ab3129c5a9f216585196614f8b439972111a688cb43c969610e29f8b47c951526a8aa5498aa4a78c32d4829ab4711b29c5892d3d97212cd57332ba62972116628815cd1daa4f652142b930462850aad8225573219a862a2c92d2c478b5aaaada21572127a90ca553371524f56616b3d0b59eaa66209b1374b46ace4a11ab38a86aa625568f3d11aaa96652c82a6f0699db6433f)
(br 153
(k 8 13 0x5cd6c559469d28a28d3ab511a4e94959d0e5348d51aa49c8acd9f3a5268a55acc9f86aabb674fd6731172565825355929b3f29682a6a8f28a20ab5498a2a76fa2a38f9a8c1276b253c55abe8f676889d0d5a88b59f8ff68a34b384acd48f7faad672529251a9a28c2056a55d9e8211ec128d3d2548d292ab59c5459846aced6a5846acc5f6ce59ad448b05561728d1562648117295bda9f5d6a88714299095558996a98a25583050b3609a22651a654b9aed1eb21fcc52ec5aaac2ad6a16abb29eab36db43f83b8feb5166c52e5962a576204a908f5c98cb3acd568d948c12c25c9d4356ce2e6d62a57665a1c469962a577291524a8c108d47ae4c631eb9304d5b389e91e4f54f7759aae6b21)
(k 8 15 0x2ad5f250d126d3992cd4538a9182ab7f8b9262c5578a949454cf6f611ad51395aa8a6a8d5aa9399eddc28a8f4684f27b7b6aabc26b255c8c52d60a9ca6d661532d5744955660945629395ccd45992546aba2ce7ad5b38d11aac13142a582ff20a62a6d172122217260c94a99a91d495a2304609f453c7b5c95e8f0a947b144dab29a9dc4c89ad3c4cbfd822a53551d8a8b3062bb8b556fa408629ac9bb589522c33ebb1da38c118254d54c59adee43370b5356ba1494e9725566ed11726aacc13240ad66210eb553d8a5a53a5ad835366e5caa63a0a39e496a55726aacc21ebe5ca6ed19284cb1438a7228532b50b549893b4b046096a40862a36b3612ca316d69a8c5306b337136b8a3a4750e4cae45feb2a4ad25c8acc151a2e4c19eb56433f))))
(br 157
(k 8 15 0x4cc2b6733513a59c4ed6d396083b9228d5a8b54dcfc2ce66d10b9b38c596859a74c1a48c52b4829724315abb51c51dcc09dc6adb698292b5b32c566b69b9fc648287a5586f1826a98aa4a7d765ec6f2529aac3a90de8ba398727e9b0a9264de3553ebb135b6abf3351ee61836716a524b53156631582156893144fb041f5829fa66b294e0c2523caa51a262c52d44f917594a532bb13196a7a2d4b33055927b29c593db98b92245a9727f316cf476589897b60ccc58717470aea52995d89fa3b2e9e18b311aa0fb594c8eec19bc84136b54cd39598599f4b511ac59089b2044ccfcc53468225459b14d12369b15)
(br 153
(k 8 12 0x2532156c68a434b172a3242b58954f6b69f15e5193ead8a95d95ba1a0c454c14a8ab4f92154894c856b182a6d2c5a6965255dd193eab6894d183350c19ac968626b5912a60c841d63a8aa924766a112b53043a912b990aac50860b4460cd63b4ba7a3c27b3f8e8752848d8a85f9094d5054757c4fe3a4fe2a634afd844f91c5f90dacf622a909429913f37837c872e8d13f92aa23d8abc872e9f5d8c1274751ec9726a565619097d561733f27f7b26a4d64aaba189f9ecab2935915fa9a9a536b22d67b3115f9e9534fd5f82c94a48992d67a4ac56b6b3)
(k 8 12 0x44482a364a8a8d517e42bb2628aa4248493c5b2c68a434f065aa4b35aaba5662a09f2353959c164b5b27a989311531d17153d59b588d27b29b0c85974b04492a5b5981b55fadad53614982a7aa5dac4b566a595d4b44c886b54d8a31ad97830a9658265521327717d2ab54da4e3a2725658a60d595ca6ccb1355655aaed6e334315b9f816a934dcfe3a4fc68c54ae84cd753f305aa9ac86a608154cfd3126a0952b5825aa4c2d5265da6e7f1d054b16624d4d52658218262942265295aa4c5aa8cee1564ccc4499773f4dc869737)))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (redAt (p := 111) hr)
        (redAt (p := 117) (hq (118, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
        (blueAt (p := 94) (hq (95, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 115) (hq (116, 0) (by decide))))
        (redAt (p := 128) (hq (129, 0) (by decide))))
        (redAt (p := 137) (hq (138, 0) (by decide))))
      (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 115) (hq (116, 0) (by decide))))
        (redAt (p := 128) (hq (129, 0) (by decide))))
        (redAt (p := 109) (hq (110, 0) (by decide))))
      (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 115) (hq (116, 0) (by decide))))
        (redAt (p := 128) (hq (129, 0) (by decide))))
        (redAt (p := 105) (hq (106, 0) (by decide))))
      (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 117) (hq (118, 1) (by decide))))
        (blueAt (p := 137) (hq (138, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
      hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2.result

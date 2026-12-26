import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- New H1 certificates using the checker from #358276, commit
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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1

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
theorem closed0 : ClosedState 112 238 (0x288000000000000000000000000000, 0x40000000000000000000000000000000) :=
  (br 98
(br 138
(br 148
(k 8 13 0xa1a9af4c7484a9a4eb314e3388b4eca3dd51a204b117140971204ce8dbe828e8519efb594bd3a5a423562538811e49d2ee24539c43798e285621bc3ca5c9ba84cf755e8a4ac4165162c48d5997a7911a4dca75ea869b2b13a4689d2cc59ac41f6aa4917e48555509235dd5e715e8d11425995e2dea68baf42cc7d589231665fd1f7e0b3a3a463eac5162f56f49a6a445392d0e245cb34acba9d40859a44b8922810f21e52e256c7509742fcaf4e890ddd4e4aca7509c45794e14e21d8f2b50d357a4dd2f21c9bc5d2146a0c0e2bd11b4d3c97e5d44897550af642bb)
(br 160
(k 8 12 0x45c7f10a48c89d8d4756a04b121e3f857c4d222b562274b5162b5aaead40d242f56229a28c4d4a17aa528e812c6b20e29d17a43a04a98a2a517a294bab1a49a4a695a214ad4094d2ceb0936ad52923226b323e5ee470d176655852ec86af763adc5c5dc86b25d56115e912264baeeb0ab4ba89b56a042f4e226d5ab0aea44cbfa688b96a9445d6625ca75eac6927921e292b39ea5a28ec712d358f2b35682dd3aaec3c59b134725e22e89ad5261fd1ead4090d08b2bed212c77a493b5d25a711165992d63a1a0b46140ab54a89)
(br 166
(k 8 14 0x12f2356429eb1c8e32acdc43ed7451d5a488ad245473ed241239ba3c9ba4c5c2dd5d5cc938c885ac822d2222d267da4b1cae92b49e921e4a4a3c3ea46766456b5662eb3053cac53c3c8321d4221d222264391b545134186721c95a268334a86b20af8997e16699d1c99dac57c8d6291a49610b35895e48d4e62495a6691ac52f490b32cac22b4a4cad62538898434194f2b50d64f2bd226236bf488c722d62117491f45896f131372f3492b5846d43444e468b8bf9dd241bc569068b9593b5984d9674920e2e86d64f2a51135091724665cad0117a4bd13368899068b4351725689b1cb2a1ac853eb291dc46d2cc5692f2e35995b1d0d8c9172cd5922e45d666d13b25f7925717acaf4a3c34f28d)
(k 8 12 0x28e5998f3d15a918c72ce8e0fb550c7a3cb42355a11aada8a0521c4a242b6a216e67a2e9e919559dc642b656256ad9d97591824ca544a46ad8bd24a394248d3ab890e10ea1245622629ed84f24f45fc9ca3a4f3b0b15693db0c8e92bd0ad468672ec3f9653a4ac21e63751076117621d5a2b73db09654214e2c93ba4caca48b3470a12cab50225c38a744ed315089d176a138dd448d76284509268f612c28faa221c9d93b2ca5e92ad3c95d197215249d881276b346c042e8bd3c91a2f45ea048d0a15e9e6ea1e56d2050b2b08b964871136397a7f4690a11ba49fc4ee928b08f26cfe25b492771945984854084388152676599495ecaca4c5cf2ad58841a5622d5a8117e7112d58883979a4a492b29f3391841b3d2d16733a392197821d76772fcb39d9e54b59))))
(br 134
(br 154
(k 8 16 0x5d945b0d948da575147c1638da4f395248da9aa9a8859d43b4987a49531b49e8e45c5b8a7bb94d5868e152c3b1c6c122b39cc9eb70519e326cf5354a2757a56cb1ae6838bd33f122e79daba9b51958536a2a512da8a3576153adcacaf97a534bdadc6c5297b1f9c8ad854d6d77170b729eb61075bb1c6e0a47ca8aec32cc354ea32b43d6459ed6a6853cae722e6ca24ca694d48c5c9ca9a61cad27ad88512bb4d3539a3d2c4e454aa6a1ac7478d851d3a48af4878f8a8ce4a4d1e4ebf0a74293a48cbb2372bac8a3a4693d869258cb19c4504b74d91a8511bac8f21364b94f695650b4d5c90f51d271262ed2b439d44eaf5533d)
(br 160
(br 64
(k 7 10 0xc3d1ca5d6c96a46ad11f20e8e2ba9d0972c9c4bea16561fc91a3e9326c9895f9faa22965a7956d6452eb60ba56c4d21c4a2451d5b389234b55b4914b43e8e1375d2975b9594356cc4b3eadc4c26d5aadcae5a624addbc67d742ff4a5a88733ebb510bfb99673f14a56cb63f39)
(k 8 13 0xe2ad2b689484599230f05796739448b724d5b56c4c568619375b989599bc5c57a9a9c879568b6ce49c9395787956e9522151959e487ae58911352e564f54b91a3e712968fd853abd0d210e77448690ee89488a720c58c95d4626c72429c917a89dcf25349c9a4b1a7eb90e2a589b23e93b38a6ce4b93a9398794d2b50f4842f27f90ce516793689fc7ca5c8cc4cad3a56c247494e522692c64ea42b91679c95a89ae8626a2adcac31f12add8d470b35dd84638ea5b8872b68f86391679c2aba752b695a3ebbb3895d8d13226b94bce4226a4a6c9720e8b3c887414611167944ab65aa5))
(br 82
(k 8 13 0x2b343c68a99feba2ba569fe6e1599c83f9e48956c4ca995a3b9171b968a9a9b3993d444b9065b83c9371320c3ca4d4e29b399b8b357c2cdbd9cd364e4e4a4d4c4e63683d665b5b137ac95b2b337ae82ecad9ba7f5996856d5b2d2e337a4c5c53452ee246d373fd26ca8fc8c56d53538839b84e5668393850cb383ce4a4912ad9689ccb49cd2c91a9246e7257c41b3e5b593c8b0c145d90759159c4893e355db0e1c4149691759419fc2be72b0dc64223e1ee3693a449d23e93a0d7f47)
(br 94
(k 8 14 0x21f2126e0afa871abad653d14229ca14592257d2f5b9cc6c2b552166afab67327286a28fe116a1244b9b887961c61aa68b8793d17f50eb254d4d2bf593f8c329a83adce430cfeadcde362742a49d5fa0c458b95253ab39381bcc7acc845ceb25a571baa9b3d18659d2e56029e728ba2afc5cd065668659c84b2ae258539accf63f472b29f9599b8b91139bd668a10ea926e20d5b9592e4dca8cad5359989272d737a4c5c58450e93130795d94556d64a1d2eca32d615c450d065dac24fd213cd6429e574ba39715663e28a8d25c25d722c345aca840c6831d5164392ea90fe46eb2b8a767b23)
(k 8 13 0x27e2bca72cca9937b88fe93a3859916c3d1e1f2115a1875b2b73fac8ad50cb3059d8e7256a4e8e16654d1b39093a9ab2ad4f456449d4d5b5b89cb40ff499b83f949adab45deea56d1e5a24d6b57c5a8add98ad11eafa84ff592d6234a1accf4498caa06be2d450902b7106a7acd6c54d4e2dcfe126a72deb7479cc6c2eca5a6eabab42b28d1129356d6e5a2af6317648d4c245662a6934dd6e631715a44820d6689b48ad21d52126ad048d6d26b30b52b52659d7c2fd5a59d4e732713d14f5b509221fd5b51cacc5e6e55e6215b60d5350831d665bd6d233928e43aa64e1592dd752d6b7390b59cc9cbe95bac882ace4e0b5a8d666f1708556e6e2b33d1e65650c56ace4f47147ac947a58a71e43bae458e37599ec8d1b4d)))))
(br 135
(br 154
(br 158
(k 7 13 0x5eb2c57d0ab1a9c53ac2388b1428cb29cea30cb13e97a24f054e8a72746194f051aabd14eb1d48589f4989b4b0d746aa7732a914e2829d0db4d4b89d2c442921584f24ea4e8d59952b91520875388b54d357a1527d116c115759961548f56349)
(k 8 14 0x256a72ec93256c314953a57532cb4317210246db4b6acabd3c8a9d946596e53d1e3629e53ea6a7092a50bd5387f529e4a7c6432ca9a9d7aa945c842a64e22ccfb78a9c6ca7c9ea214e49d673952460a9aa9a3c14465165255122d524288ba28ba6654514f45c6440976ba2c242aa480a8f4d232535535d3e84599653c64214f2b946859a44a4a5c4591a6a923a6a9d7ab1093b59472e6c658cafaceb1aa7519589d19632d3a972dcb189db78a9b2a6e872f12f609494eac6126c127563cb858c9d4d94ecfb784bf134928660ce46093aa9b289d58e8e1525e96753d1b8d11e54d7497a76a34b))
(br 140
(k 5 8 0x12f0a8a8a8d0b3a4ab67622ca997ac42a4ae9532fbe95b2cca9a4849ace2f4d)
(br 152
(k 7 10 0x15d12f596baa6ce48b96689242276bb43aa45369229a9dace2f0502055b493c88bab55d44d0420a814588b5094b28522097d36bab4a84d223e56a5c61976a128e91a9cf21c430cbb3893da69bd1f087a8d2d52bd)
(k 8 13 0x59d346194e575624e47952827656a76894d1e49c9494e69681052d34ad95a4eb159d0428672978a714a56d5549a8e51e82b3a9859574a3cf4a9196a19532fa4a2f050d5ba967b28792e375596c2a2987414a09419ca9482a36da10743226aa92f4e69214b89ce444d4a5054f493c93b515536528a12eb9a0c7c3fa5eb8a82a4853d26ca526aa61e8b475e83ea44b2b12a10fb714bca0ae4a49622c682292a7d9547828fa8916545c5c85d449fcce3547d28e6268289165c4ac34945e1c11e8e27749b2c6eba2a4badc454b54458bd2a6cab10a95896f3b1750bd6594e8bb88a4af42a5495897a67a9ecb47049a14a4a2cbd58d067b21))))
(br 137
(br 145
(k 7 10 0x2f449aa44e92154a2c17b39908459ac46a0c911719bce6524ac6897a97ce67aaf129a7a3e15d50cdd57bd8569494b6c74f24337459392b6a616363273371625d697574f656a7049abc93a2c45a4642b7)
(br 160
(k 8 12 0xb6a92296bb332729396399af452666b3137ac937578a6aab3359c5c16333ae933a695d133a49e55a2d4b106da694d4da945794e5292758a2e565749d29a34a95a22e236d34b120b2747c49d022bb635889d52ccd6701026ac69a2a6af5e85f95ebd4e89d1394894e2a32b4e742bd408a1a96af29cb10794b92b4e87120522bdbe89d5255327aa745c58b1c458a4df69a9e8694eacd26102b32f5495bca45c8731174f52881295a25256714f5308549b2d661cd4f0a544a9f6341856e9f490a5c7efea9a9289569592b6524892bca743a044d92e5250232d4facac43c96757ce6624b9a795b4cd12a5958970a9a6d02ad23eae951a9a94b914a295362958f2b089498933550256d4d52acc3550252b46732d0b95e85d502bd4cd3d958bd1733d576aa0794b8af488529e6dabd2ea57d767321)
(br 151
(k 8 17 0x15151456cb45460ab28a8a34d5595592b34dc2826d5a52a34b9b8ce45f8532fd0e60c9ca45162736732d262b45beaf852725beae48dc4a2a522b55b96a05375314a11640536a523951515395353db2d2482882a846aa6c4593696a948e13750ce42455b19b2d74948a14192d4655a4a5222aead244a8a8a8b57c5c17e54d5f29b18acd345669b3714b2d9cb441271f69ab18c849ab34d948a4a52839eaa415e912b441de67258c9e891a9d5454d4254d5f3994af4a688b5694d46a7a5365230729a29599c8a6a0294a7a6b15f54c40d3e53832a75b578b8abb5325c5e8de28b2940e0c94abeb39fd972b)
(br 139
(k 8 12 0x815689baaf5d1274d5894d46c644096a4688dbe8830834dd428b28aa4a5d7a2d5592b249d8ca5aea45d569b29175aac842a749568a523846ab4a544cb4a8945233519ba5a4dcbd09341922810535175549ab35394abcaa82a28fabc66662048d14b49046aba265a49c55e5b4d2ae93d14a295b5b69a23eae4b55a296ab3341890a3333488b12945894d46c64458419228dbe82e96b454093352cb5acca656b3)
(br 148
(k 8 12 0x50d4b29693234a793753ec6832969115e11b6d52d2d4094b4984ba345e91a81acce4a288da1846d7e5a53d4b488a28af5bd3d5915f4b9c845a4c53d165eadcafc6c5ba5eab212ae55d062fa2756f7517d2f6eb7117a8dd564e9ed2431d262f56e234a5a74598815396f2d1424996f4d8090726eaf0ca5beae9b1a25e8d12f69aa110280a9e7256c7f0b32bd2746ca1a6a4cbaa929ca04a6a4211a815987f5eadd23532c6ad8a92f4cb136b3ab9491493c94f5093abd2b6344bd1a25ee3eae6fbe88d272bd2929cdb456d53c397fa7857aa28d54eaf454082a50e515634d152bd08b545368d149afc6c4289d13daf9e57a57d5753d1a970a5dd41fe6f6d4688d4e8a5a73755145926e835ea06b32b)
(k 7 10 0xb51164dab4add35552caa48a1296bb332cea48ad5355593acca494915a48d4cb629365998a55e64ebd1332f493ace72143592b29cd25073d272a495156cadab45455b5294b56d26a6294bf91a4e55ba9a92adac8a7d9d5952445abe4055b49d4f9c95b56d4d672d))))))
(br 131
(br 144
(br 162
(k 6 8 0x958bda3d4c26cafb6d0c46895976bd94d644094228440a355f391294d4ee17b47a985ea53479eaa44688558833a5d7ab9)
(br 63
(k 6 10 0x204aaab2a394151c2f57246d64f217244a965b331774315204958a2d7e102730eaa3a568b5388b205431cd37531521e57693)
(br 184
(k 7 9 0x4dc2eeb33f0b99aa834f27a215122f573472bea08a710ab95cc4490ac4b0e8f2b19644b2623ece2ceaf4b79632c894e5274b29e2ec3b91b01b688d9b85ed853917b4125a57d1d7343116c18b9b78acca541538539d5014e52624c53926af4fc2c9392a57a9e97727361aea2e8f53)
(k 8 14 0x1332971f4ad432ca9a9655288b5fc9ca9c45b2cb0a6ab9a3854d54a3abf65d696528ecb142529439a8a9a2e8f39c6af424d02415175288b2be33a5c9c9399a902915e88520a8bd9c94a025f22d1b6d2825565257d1228ecbac9732d141a994bafa862ee6a273534cd273d2a6b2ac2ae894aa6aa2449b5d853af436a342f5235d9c95d2bb010a79ce85021424086746ce4ae8af46c04bbac84e6b211b5911a833328245eb259d3d9ad2c29e724fe03534989b2a4a9a2ea0dac236ea9fa5b590b34d88d2a72927279539291d4bb405533508d11ab39c8a9153354a6022db3f5da4c7b9d07557e6a948a9ca57f29c94c042f65291aaa5787))))
(k 8 14 0x56d3d15e4fd6329252a9d1c5fb4429a4fc939e9d49194a624f4855746d26665a449ecac3da5648d1e6aa911622d86afa7e286ba4e67a56c57523554ac48aab6127aadd6425d8651d5b5794f399a93d19653ac4828da2453b35272a3a662be873f0a76592b17e61e1d175394894afc4ce5656d64549433d98af4b2a620b32fee32d4c68e07953b4496858c04b9318b14c676b32f682163ac94e2c6a8ac5672b093b1a86163011769e962a759cfe522a42967295976948bb5e899a9d0f5905297b594a72a13a53af6d2bf0a2acd1a2ce5a5157ab10bb54a8651ca759cf66b1f0a94396208f4592eb10e287958093add05132d4c55a5bc9fa569b959adb0c98d4ca5931a9848a051a93579354a44894d4526a48ae566224a90f63f91a1653ba4c4ed2b9aa528d3cd6424cb39684eccc939ad2c30c9338a1d7717))
(br 130
(k 8 13 0x8b224599e44dd424ccb3488a388b38aa506bd2c25c52208354af6ab6d28627749ae94912343a38a4d75475551622c4bb2c56c61cdd424b8972cce4a18a79fa92ad2521ce862723dccc389ce922fcaf2663bd266e910f24fd931989ea6a9f9e6a210248ca46914e794589ba9d42835e8a49514bc56c8e919ad8c41a522f6424f55d1b41b4e2a6a4421c6224d96839ad54106a7bb9621b49d3054d9ad1d531b0814b6faac85d95b494994126b492e649cc50622d6b056a9b99989519aaa4a8a6624d654ced69ad242a250d6d26235365454d4b5415695b177332b65d1521a4bb911633c93154d9507599b93126299a444695593a0c4cc89566aa26b515c693670a9a265a9a849e9b35aa8bb1128325b412f49997a9198d6d6717)
(k 8 14 0x153350af9acbc4093f514b346d644bcde4a5022b5335155dac95d13b42dc52f2bb599aac4978b1274add2653271475d68aae8afa06522776d576b24d49a94a4a51b6d93c84485474be724ecb6c86b24b495cbc9f8b3576433b5895d126a1a5e5f88d1527d58dc44e411679b6d654a5384dd0d62cf16d5289d0b33ca96b22757e0faaeacd633b2ba6898e2753b548a709d538a93d977332b283b992714f334995d4bd59a1a1e6a2574b23450eb22b2b346db451e7ea5a74a592f2fca7ac6c62ceb72d948b3a94409635d13952cb416f43ce4f2ad0934cd4e52b44588a5419268b13b5292d58ace831f)))))))
(br 88
(br 86
(br 140
(k 7 13 0xa28bf49caa895acc7e2adb0bf8da1f4914549e033f06392e4f89fa6c55b654549355022930f042902c75995561c56b32b1265663e2b249cdea24ae1e1835915740971576b25754d60d462717091898c38a8c18b899c7ca88a89ac5b4b90e3075129f1522a9145c4c2451643b2d8e2aacb2b24095565b0c618c72551a8725c50d969b95cbca697602bb75a6ab34f4bd16c32ee568fa6723)
(br 150
(k 7 12 0x36c5cccc6dd446392ba0a8f1f46d231124f8a0b06a2172a1c4c5cc7d8e4cd5344c30e2a31c65d06275150e567f095a2cb3112aca05860fe439592b35145cad9623f092a284ab3150b92e359a8a871363a345d92b65a6c524234d6752a34563a3691adc408a1aa28aacc8aa7644e832b2a3175e51214795a7ecb2a69fafd32141a8a3f135c8c745d0114a1e69a2fccba0c569327)
(k 8 13 0x14317b5122f372a244e862875163a2f2f48c4d893566a24fd472b2a8cee3e51e460a1942c789a2f5151c50d7a63c7e5e24c8bccc292bd898a326e2f2f1172782d145549ba8a4659c63d0d47979130fe5c98f4326e3e545330bd89a2f2f28e99c9e0a14336e272f09b50cc387cac2135d639371f17e47d8f2780d04999864ad8e28e8b91f63cdcaca2e44c89d4d8f2f0cba988f61caea242466532ac9644dd7b5f1632c75f4c8c784d144dc254cbacceeda4ed2f1e509a6d451a30d3b48c1ad8f2f5b8cb4d82aa8ba0aa22cd2b65a244ad9628f535fa64277475984ee6e2cd028b2cb51638cb2cd555e8b31175508f2b74d59cecde9965ea9b415fd264f15)))
(br 70
(br 99
(k 7 12 0x1671f0b311249967151359ec463f471098fab622a8ca2c426531f45cbe8988b44494c4d964452123e84cd572910851cd3321c8b2321228b54652b32f92a659215444669a8b8908f4399fd195097c8b8fe4cd3d4b87547ae44796695048d3566cb889592b32d27b11157222592456621cb30b28b50ca4286a265cbe272b)
(br 101
(k 8 13 0x41c8b3eca51512d8988ac064eb313b8a88b4ecafc467a2152d2a496a04a7a5e49e768b80880a4e8b20232a2a93202a7a38599e52d5d8a3a2ca3a76b320e8aaf445a36406cb2948c8490a1e8d827b1145aa4fa1679e91949e02a92a2954791b23291a366354e86122a743c8791f2759cd4a38bb2c347908a7204a92a68b1262a67a8cc9e0227b472ee233f2b222e8a9688b88a9a1fc9a90222353539e43f91143966ce254a929c4aa1c9b1359494d2529ec45528b3e82b94e9995499c6c2026354a04549233f9232d87f39a551e204a88a940551479370fa189112a6f0811f6b64468e28e5937a2c4d522a706f2a90229d0a15d334ea3d672b)
(k 8 13 0x11f4544d566910a78acac565518f9260e68092a22295959fcd6bb11e21c9488cd6c3d222176b65935a2e5651c47a0f2b9b845c841ad172b80827b1195a3c95af572534a6cd51512da3c844583ccf5725651928eb99ac3c28e5388a2ead94f1534d06b4e964a384ca74972cc550f2f888a1e6f2668f266975c84ca74a38de8b2b6a3a5e032b59b0c1471f508755386b27f01122958912a72b90a6c24642a74090f4051f26a879539088fc041f4bb5395a6c5190f91a9d1643c8fa1eb920287c64969121cc7fb092490a3213395c662a1ac39a6e1e5d14e4588f39a652acf)))
(br 62
(br 77
(k 8 12 0x12945c4a53da4cad3e4ad3d47d2abb099898b211d52455162cc750ba8b26e97c542435594a6b1f4888aa5494c7d76bf080cf65e1225dc46521032923693a7e7e04fa1f5f9ec44409168acbcbe93e4095345ca6421165d28a8104a9bcff2f04fd7e5211e4f92b5f9ec46564852756c4a8934f846e575324ea32c34354cf44b63693a57299ab2c4454954e563990f4ac9f40826a919b853adc5c9aaa72b4591926422c7f9594d2acf)
(br 84
(k 8 14 0x1fc8726e89a2c3f9174723ebb20e88a869988b89a44425224ad232441aa22895d8a9c24792463c9fd464ad2308e4312323d1c94a8e1e51b999612673d27b2b24242d566a6f13d8d89aa7b0f4ecf27f4f8750c63ca7c222474f8912fd1c2c95c9a93d4a6464ad3d12295ca6227f459214d44ed3e9592b2b8ff290212b935aea364049f82cf44f9333347b2c43c8898f2b21287a574f18e892564acae99b2d1e121659bd462fc792564897d16b311b2651e0fd0513e48ca475459334ad474d494a6b233f88b5e87f2cc9190e11c963aa2d8222c22e26755fa9c2574712baecce2213232e235d90890a4f0544491905306a651d0f88d768a30446d236090f42d4c59a3f2709d2575d6093365c466a49c37a472121f0510f4286f48d833511e48cb327aae32e564846586360caebe43cbb1972b9ac467a95)
(br 140
(k 7 13 0x51cd45563e95ca424e522d22a4ee6613b2b94d244ae9a4d5aa14d48a2c936398643c6149cab5b183130db5769a22d33ada6e256bb31c8888b6798f5d8f92929e5f405665352989a844468a2cc69a4867c3c598d3119a91519f354e843d9f3525623ebb6092b23d9f11ae893b1ccf12f67cd65a95090c4d162671544488a531348888a55375dafc9aa560799aa472b60889a457ea7)
(br 147
(k 8 13 0xc711e49a04878b2488b643c913ca2c186e2a291e9f0d6a383cc4d262458e5e9334f50160acc6aa6a214b5524d2305329508b8a8eabf06da425ed554522a88d34b0cb53224caaab68b051aaa7c8fa845554d48889a2a9db2d3e27ac780ace5222c9f22a80acc9a935609aa8890f5c487e169a5918e60887a4c9f6597e792224a511aa8abace7a96a26925513e5a92b4d53a60a7e29a9aa22cb122bf09f6597e479a69228ca9ab68b2be9e945aaab69f2aa22d22bf13e8f97e27cd2a19481aeb69f111b0aa6ada2ca12fcf208a90cf512471264852b146474f89f21ea35e91348c9316c889539491c28c93ad9e5160f24ad16c709f89af54229265d1c6388dc4d7a44d16915f8bd305353551124296a652a7f)
(br 154
(k 8 13 0xa7c8c9ba9c8ba375b0958dd1d3d4044468e80a7a50cb327b71614b24cc87a475344480b4a48ec33d3cd244f91e498919269f4293d52e9a22e224ad1f45d6622c2cd968519e5e9e54f29105486524860257d574255550e7a23c4ae52a3a2c95a469f238bd31e9643d2b23e43e130113d4465627d298bd256623d1f5f88517a0b39ec3d01609aa888d3492368085ec6e7b094a98c63937378b650ca6ca4f231c91a7ca9a468b238c7a588b46d1f5f8bd17f4319e8f27a28e80974d527abd0cc252a2f49f1e5291cca348d4e7f)
(k 7 11 0x2264b51b43d3b90b2c123135fb6c4ae525f889a45b620b33a3af4c71b6304aec44aa4bd2119f2d4c880cbca9a0b2d84a544890e4098e44d7e4852b2570f47c48a0b135990510a6927b092652a212bb28c910a9ca522bf246a10918991350b6c84a26c720a31c853550584895cb4cf4ca54ff43))))))
(br 150
(br 78
(k 7 14 0x5ca3c45e2a8b2769aaa66193b4d58254cabcd7224653522b276594126b1f6d93526ac14ac043f8ca5c8bf4d52a4d494932525972717e31c7d67470935991f1367526a874aaec41d2a35442902c1598a9c9d3f0999aeaa59cd5962271722f27133a7933599973547a7c22691a668f2469aa2d96305351439a9356a8d34910ab926b194a88fcd48ac9c9d8b99ac65664d541355372b)
(br 82
(k 7 10 0x17e4a91f49224b92aa918bfa188ac9d66b712a2544aafc95a9c8e2fca78f89512a2557e5391c538875fc7c848cf30e564248580a3c7a2544052abf09595a028f2e9fc47d432043aa2c9f679012ed7e9b)
(br 74
(k 8 13 0x204db11240cbc54c9f6d8c140cec6596e2e5533f91593d1c2269f93c8c83b54bc8b0c049fa4a130522a26c8c9665626c870992a9fd761fc4c954c1166854fd643a840d2491a265626b0952467a2602415352ec9a9729fb093509f44a33271019aab284a32630beb76082cd251923e48e8f096a891c251517244cac44c04849129f428f4293012ee0a2328510e52603619a84d60f2b10ebbac9349193e8395b51e120fe4d95126d192ccac59d1f3faec3f87f2c87f204d62156645d1e9fac8a4973072baa4c066a5d)
(k 8 13 0x9325c8b26456d134fa045b889adcaa16f492049a2ea249588922e95a7d769b032a04894fa9c2fca717e9b3f83fb0c405133fafd1e638892ba5d51c32d372b40890a6a9393b4d6aa8f146cb2323f9215ba9c1b71529eaa26acb95a6d16091a6a593f9122473f4d4d6cb2aab1a269b0c189a4648cd6a70a7329125c93533ca322e93b1cba8f4f9d429db64545ba9d1608b90c1d150db4c92e36d4e75a38970bf23c5ba251620ecb40c8447a3edb28254eaeaf935838638f8812648ad4d3593ace022323fa9c40566992022033b8c8a718eb99a91329cfe9795822e2691a9c2dd214d4ca0de3d1152144acc0ca8146e3226acb93a3d3e85))))
(br 78
(br 77
(k 7 10 0x113444a9040ca493cd4bb01111223298991f9a835c9c94c7d66910a8cd63ebb22217e7e444a1a566a204459743f92a54c4656cb23e87a5610211f9ac3ce65d4a8318e6911d4b192b3509525e22a9cad16cf0b74889595845d1f4ad0ea923e95a5576d5)
(br 71
(k 8 15 0x47d2995acc48c5fc7e12db0d54452a46d8240465c3eb233d2346e124046adc65230c8d90a46d2b88b2cbf348404ba42a22951a5722473d1239e96404737b052a0cb87a033d34d6443c87a2f6119e8bc46ba2cc9fa0ae4919518dc2459ca4ab3525220287a548da7e6a266cb2be4ca7694a6ab316615d9667a2c304d6678a8d65354a6669f95859b0ccf15d4ab062f192769494950480a2a52cee568b85fa3e9529248e528b09387a2e82ace6b2718646c31c4d7e40427a8a944c667cad2a36c9199e61cad167f1174d61e45d3b4d6564293e22d7e1e43f8f335222253119acad96a9)
(br 80
(k 5 8 0x4092a8a92b9e859a7f47406532722a949b68ba567f0bb8b89519e8b2b65ca026aace5719)
(br 74
(k 8 12 0x4dd2f48c97a46c112b3f9521966b14799ace4e0ff33147b6c9cb68b93f9532ba8c44ac92f4dd11848cb2676724eb3a4c5447e122cc751668b5b92b203492e64e111959646dc24fe21c7f2028554cf410ecb126999ae368b8ac8fea99cc88cce560abd253d53e1f2720e21454c5e232b5982ce7b2b0ab1573d39a671b48e862fc87a02406561772b34d644b8feb910aa98fcd48b8bfb3a8645cbe96f3b5992b4bc2cd1fb2c5cb693f4cc2cebf2baec46a24fd170c14f976445662cd4365caeb22fc95d0c22f3395acc87c7e6b19)
(br 92
(k 6 9 0x505110ba88cd51904acd69f13f119a9d49aa321472f464c64accf4b9e422e95996b39aa144c8a1c259d5866a23e7318c8896446e12889135b9adb611c88a6a8396424735659ad3e7f)
(k 8 14 0x41e6a8724e8b1fc99a46939279f846667559aa7c1c88097687ab91544d275e8870c65e88f8b27318db67f329550ff4711b49d1642491404fedb35afc2dcba44ccb8885d127454aea3a3e7345851e228ac9c55e4f3511f9ad6449cb788ca460895d7465cd6226ac6502202ab49c2e9aa8aa6b192a4f210a27a8b2acd4ad8d20d4f227cc61965fa2cab270c6428473c9862568b2a87919cbf4882573523a2c8517e812093520445954b319226202bf93adcd6464632fc4ad524d53f2232b8c91f1ac2fcb26f93a2c8aa3e2931144ccb4888ca3f350a9458ce2ec9e1e24eab97602444c11528ca2c1a9bc9795a04246325582c98d2e7923e8a9534d60249d3524f574561e24e87aa47325e56852f8cb0d2bf0693195230e327912b2575b13e464cecb9aa14cab3))))))
(br 158
(br 94
(k 7 10 0x256b329c9592b4d566632a4304c69514e3c8754a88991d1f1e4bf548a32fcb329295252a193a2c48d2a29cbf12331a566a0f2a75489525291a864e8717e4ac3aa7d7206b4f9e423a3e7553895a5c95943a39b75f115ac9b7512266da57275086b10f9a92341535a496433a3643e6ab91352e91f60c252a7f)
(br 46
(k 8 12 0x14926c4da528909bca642a10fe2fd1e23d8e2429b458a126acb2269b01eb2e6a93a3d3e752d4638c727d9623d7e444ac9730f59865a2425d8e43d114d566b913e225662dd432990a149d8b7a3921b2a6a03fb2e1e19f0f42cd43184ba253619c18ccf95d451b3fc45724055f33c4d60e4d61f67111449352ad16b324e4450f404fe8fa48590fe42c5451e5644d1597c041165dd96645ab5d2161f35ac91f4bc4dc455914313e8f8dcd61295)
(br 38
(k 8 12 0x14e8710f21e9322c972a8bb4d9e42ce565d9520b39597749164aa890c744ad426e224b888afd0e25d8e137111119a9368f6d847afca08cf95a6c4a551548bf5366a2a5355ba9d167515547c8753845967119592b87929808a725280a12db11f5391ea931c8f927809278795b95ace6a173452ac2cd872ad7240653351358088b87c9c95a1e80aa6428516e9aa4e2dcca242bcc44ea51ca89358388784c7d235d822d112b2856588b67cd422d9e1733565c861e0ea438bb32ccf4dc445661e4295f33e23359589092f89d8489a4ec126aaca160295)
(br 74
(k 7 12 0x12b246bb22260c3c2466b23d0e650679fe2246e0a5dcd8e1d952468d9ab8d9a90120e4ad5787cd6b2591264442dd825249b65c3c42983013788b46cfe43c909834347ceaa907fb090f42885808b704fcad1b3a9fe22b901674993c058219f2140505428cf2dc63a0a679fca8a92a988a241531f4d62227c35a872f47d82415594d50b09)
(k 8 11 0x8704fc8652a1292458b22ed36509e413e9b3c94265087508a944ad41fd0e478890a34d929424fe8f6d9794044d54e4113693a25164552916e4cea35d0fe94c841059653cd53e0fe43a9c889b636cca9b12353a2289549d44f92b13f29449721426d93e7f112949732718895a3c23e02bf25643d232391e8fa9c95acd5209f3f96e890b744de487a024067691a22a918e2dd66b92868d8b72fe2227e0e18e7580ca6422568793ea724241e5284ab30114e43ed2acd848489f949945670ece9066a85)))))
(br 94
(br 63
(k 8 11 0x26448c91d1cf29f0a6454b29120e50d1f8492b41c8fa5c47e1e83a466ab90594c93344cb9172998e66b1354a6365948afc91a5e9b9098288d9cd232275f227279088397ca3a573713f13948a3cdd130819b8be5656189d449ba27278aa8451e6e91a5e51d51a4947425498294746c838ce8dae42fe3645a664226509524848b35104fc8533278a82cd4c46e0e95ccc51e3691a5632e1f4347e6a9506520f4799a4623f470a8c6e525cd54ea23f358793347d151b7294d656a7)
(k 8 12 0x21c8989184ae44ad2e43d2b408b91cc2ea0522b32fc51e9246e0a4fd1b2be4295109538a74588b23e43d6653a5cf225c43e92a7408359e4cb2368fa66bf12e45902b348884843d8353a4a0454e9284a1c87a2d2a1612e642122b9256368fc1c8dc14256b347d2b0f31cd444d222429493543d544a53551c7d4ea90b346c2cd1b48d5450a7e521674747c8fcd61e254a115548afc4090f45922b38294728f551224cafc5250220441147489ad16b32b68988b9ba844c8b3a4a562b27))
(br 166
(k 8 12 0x428ea87202888691d50e26a889d4f29b10e1d6aaa7042b2e5680a3c264915f94e4d8c3252999558dafd1edb11e304f212273529271338889140652a924e244adcad0194cd50ab31264888ba27294289110a975c855a4493a1d7e26a8710a9365891404999514a62680cad1ec711395a1e0b325cac29d9f0f08f5492b9ac050a18e9a9968f17e659114d59e9b2aa44cbf6d91119f3595a9cea24eb326d4a8b0f22448f5a84d9cc5f9661fd1e33d36a5a488f11622d3626c87a3cfea5088a45724c88b27e3213219f2b8ca3c6222c4fc64b275ae89f1674f916cb18e45afc4047f4f92b45a6c32d01458b3b2d3e49d8e8f09ba4a0226ebaa51965f9334051e2e5594648094c1e4c195a0e87a035759a166a5d)
(br 82
(k 5 6 0x2fc21e954788f28e955f9fc45daa5f91f27c4f9093aa2d9e9b)
(k 8 15 0x44d4922433e922c90244a6c2de42a124233d171cc80d6447c24808735c9438498e6a45c45ce644ae480a1ecf13e8791f22523110cf2ad0248caf2ad124591c32c22e2acf95a0233e1e638c88922d6e089a5a7f2b26e52467c551995c5c1971350d1f95a1f2f1261575333d0245cd53624697d1519484baa3648e33592368b90fcecd45da1e5448b246bb3065643c5dcacc61bd331126a90d4c4cece46433aa30fa191ecf3fa541fc88d45354a86d98f431fd1e26e97d153519e4d6224ddaa29405365091f08f8493f4111b4050fc4cd44895e8dc843192a2fc6f11d1e1b64fa448f4d90946c4f92b47d44ff115c890adc2be569fa2a2068290a6d120958489b88d141fd9e61c85414c8a8c5c4ae022e61e43f3a255833527eaa933a28db4cc99cfea3118c9d45b847d2b889cd36b5))))))))))
(br 92
(br 94
(k 8 13 0x212424c65f50693a642a283a3a544bd47908832b6829aa44154a3a429c9e61a1074784a5c48d512b50f848ad43cf2a30735f9434ccbe28250e8f0910d48afd06ab28e3f9415867a43d4b544ac8b75268ea09432874715152cff4138cf61a47d552de50d073fa3f0f20e5990f51a6789035a8e3e14341a3f0fce9c4b3a3f619aa7415f4328656e6a83958af91a3e5042be8747908a128e91a3e9724e48c9aa0e569f9e89384ad06af2568fa5cc61072b27cfe5d2652a2567f09d5253d91a569f0791dca8a6a833f8950e67746a5e1e48d3747e12cf149869539ca669589c92e832ce3e2cd0743e421098f94b95a427fa094747d0943ca92de4613941c7c4f53f231b6a6a732b247091664ae3f070a3a3e7928ce29c87967c3e6aa7)
(br 76
(br 160
(k 7 13 0x89a56db101478ea4cd3a2b2b444eb26dcbc25697d7c97c3e0210d5fc253f5b63e67a6c89a3e908a3136579069cc4c95ac7079689d29f2d0febb2470903fafe3e99c4db64cd2147c9b598ab25a7f56c4b49d688969d56507531a757f1f15ecf86d0c80adc1824ec463e1469d4b49f14665ace0327)
(k 8 17 0x47d01344b311bae85bd1e1b210bb093d1d3f86d5497a675d908909660febb6d8cf4644f9fcbb5d11247d4733ceb0d2568f99661a367221a852345399e4ccb509a8d5dd949992f4fd365ba322be7f464ba58caf17f3f8691f32d1a75a2c44a38b79196588895a5f0126e91a5ecf086a56952778758cc1a2a362767f1f1014693a4a9012b459a76bb338c91b4fc8091b52d74918b71762bd9f43a3c342491b43545368bbb2833d1c6794f0f092bb2696d4fcaf80a36422b48d15a612262dc8d88d9490a8e97c067256c5bd1c51ebf0721a9f86b36c4d46947af96f7924657cb7a3897cce2683a765b591223f9a28c92b8784acd641b6c7f26c91d0c26e51c5eb7195d846ccd2311b6d8bf36cfe5bd1d4e34468cbd9f4d))
(br 70
(br 154
(br 83
(k 6 11 0x444b34cc59a3e8895351e1b2b48c99a1212b8dcf48fd1e1a4cd094344ad6699a473d2474b359232469f244f21d496aae42d11233ca42cf)
(k 8 14 0x27c619974315e8f286ada5632d2e0729b27d226b20e958d1a18c3479fc4d8ea50cc73fc7c8c9632b297d0c958fa122c64ad0c4d92b1f878a8d648784aeb2b89b69a4acab2bd0b3d86b3c3ba6e9195128e3ba9eb350e56294a1aae3e45c86cac404bab08a51675b92a56ce47ca8c3447e0245d1f4b6a2791012eac295ac90f2a30d24b43136b3a59592723a9b480a8b3f2bd2d9092b50cb347c47e22a914d879115848fd448a4fd6111fb0d464a84954839598791f889b67abb2a284a1e27c87ace7649ebe4ac9f23691b2cc31962cda34b3591b494d1166c321e84b3c30eb63fd2c1a47f8790156c7f68d64f2136d115ea99790943486a7c4ae3e9b11e1d51741b0c86a124451792aedb69d))
(k 8 15 0x4fc91a5f0941d1324ea3a5e83a26b0c848992f80ce4418dab2887b3ca727ebb26a026348dc3447d2151edb019c90744c428a3d7cb7bc9345ba74a3a0e89d465b5924610659ab62ce8f2b48e1a0f75145d2342445d2386d2cd615195a470d12386b1234d2c9690d26d64f2494a1a961e61f239e82e254b6e332b13d95c3c87d1c4accb5484dc4da32f8089b21213501ac9e49392791a1212f2327e1f3d22f2f67886cac9592b9ea0d3313d68886a326b67c8d4f4d0f64f8ada7a1dc8350cac9994e5cd071f2a84fe2f1f13f8c93d22f5927f4da894fafcacd64ac8f1d4434954da0c7f14b58c99c5e3e0ef332a6b31b6254f68395aed8e1dc4f51750cac4ae7a27b2b3582a6a32b0a5cf65771319338ba7586136792548794795acc2b33f095a8d1e5651e470d1ac496969989fa569f2bea909b2e2afd2e570d9ea759711))
(br 82
(br 103
(k 7 12 0x4444295141c3420d0f44656435358f841dcc978ba6c8b9394b61a7f22f4b0f29faba50c4ba8e794fe1a26e5b21043e86d1418aaa867f25c7722e4065a3b9e5372f09697424a0ca19118694d3625687d752d0ba88c34fe95)
(br 143
(k 8 16 0x31e265fa222566a2265e9b2a4444b3aa33986889b1d2f56491cd65a65d2f4e9fc5389b137394865e91943286772a24da5ed112118386a13431094b70642913134d8731ed1ec7a084a952bf07f398a90a5d06269baeb1e221b68348ca30db4195d99946919fc41ac651a6c8788f20d6350c9cb6c9528e1a3050716328e730d968db4bca34edc66a7524e1fe724b6b28885461a84b6c86a5ad12ce822428326e5e1527f2ec36cfe304db5d286538955dc3450db66892a59cb66aab26e426829f8c7b695231cd11131763a9cc7b6392b68a6ca9222419769595a7fa889b2aa959fc51a5e9d9ac5c256c146cfe28683a1e424da7fae92517e49d47354e851c9d5b3b)
(k 8 13 0x5055aa6a129acdc1674b8bc9415986cde2f2d0fe43d111b70d3c91121b354acac96a1e0fe4dcb42cebb3510659eba1fc8326d5b378b87f1660fedb869e4419669595d6c21b2b48d52287072464d656833f8832aa86cd44850a3dadc46c96c84e636d3541a467f53d1c23e6a4da56095a5cd44acac4da572f8784bb442cd372b09d3f850a6cad9c8c7344639a34196cbe264ed2d9084ecd44acd11fe83134864f0128689a2214b68c1d1722f1313b1108f8889f89d7c2ae0e53aaa2430147cd489d0cfe2b49d939114054d0bf88a755333)))
(br 136
(br 58
(k 8 14 0x13d50cac998ee908398a199cad239ea7c5faac86906548fe2a4a35d93320c51aba2ee7abf27ac155c7c4fd1f4853648d4224e831062a279b187f95a6d8e0b1ab68541a6cee14741a672b48d214f8b3c649b0ce7f0792bd361072b48cff3d1212bd06b1a470d4ab3c3c89f6099e2692323e548eebf33e1aa71358f9359588325691c3425e2ca0c734647f1362bece47cd6baa3a559e12b9accca314195c4c9a895d443caa447a3695cd59626b2b48d9f3d36d3e51d6e9d)
(br 46
(k 7 12 0x4f9564d8b198c730af47cc64ad1f4dcf4559364d678a8b3c8b891cf59e9f3f8519ec4d8c726d9e9f11f67aad129512b4d8cf3f84d90daab3d128511f1372b4a93f51d5b13d41cae1a26adb232b361823e5623c93a0c4223d229512f09b9fcad0623e667730c257355db6cf61a955e6b3d07f466ba9e8c7332671724e27b359592726b2b47b3d3e9d)
(k 8 12 0x86a44898a926e7a891514be921b7492a3719e86dcad2faa89f17cb7868971fc6f1ecb70f65beb45a152c32dc8993d33cf29fb2895a6633cf26da7cb79aa74679352685593ebb12b4d9715244d9ab3e7a13ebb04dc7c4fcad2741a46cf8684ad1e832329387f2573d36e6a9f26626d0d23d064d53e6d9ecb74ea5429d2e49c9b44855cf42a31f9eb3c134b79e83d8cecf86a252a29c4ad36cf087d7cb79ea250a4bd9d1766333c22751b88bb27cc667cf44fc34524448ff516199e5b8a399f5d19e51d6f3dd68b48b8c31ed7616654b0c48d2acf9589ea666345ccf4fdf436cb33991f3186d9829f28eb7af89f8bcd53a69)))
(k 8 14 0x2544aa7c61c852b1564fc3c26d574309f4193693d5455883ccd3e186ab27cba2ac9a8f041a555e0c72b10f4ce4e91a573d4853e4848492743e7a90a146b21a47a867910dc4a4a954db3c4f47721b074f89f4d887d5c87cad430bb0d4a90743c6d2aaa1d34adc3522bb0aea7a97d0c9e93997d8d9e24a9511b4a974a1a0f3d4b436d06b193da19470d55c7c5487328c8dd548fa68918d647a7e7a4f443eaa47d349a27e5a36c8d92239d4c9ec8c6da8e1aa723e48d4e5790d5d90d15f2f10a7903dc953686a559e07b4ae1adb0bf418bf3faa58646d530c7331cca321adb2823890f46d0760851a468f92cf53e10d5f9373d29d6e9d))))))
(br 90
(br 84
(br 73
(k 8 13 0x1314a4b71059edb498a5f5f0f647d5a4a53e80d14556ce3453e56a024a4db29a83a2f05b6abf330a1292cb346669493327c9baee2e4452983880b445da02c78fd442273321b5111346d8489d342563f11639232474549c9192f48e8a4f5018796754c88d26676311e829120b24ac747b3488ea1a7723a954691140d459632d3725307619548291f43abe4a49ba3a3dc5d1fa891748c21d8f1f0f84da6e4463ec720ec311d4ab2cab3f23a20b3d2633320b29658cb4a5871b)
(k 8 14 0x4692388cf491a2f292029e88794d1432d1a26c4a97e7b2a865a341dd1a22280a54f655a289f1014a97e7b99d8c12b9ec4434c74f61ec4a9dd1a26c4ce229543d444f8a54d8bf2848fa2e2a31199a46953d846a0aad0c691a5418e869b43cfc46936404db4acf647889ca511a282fcfa349ee662cc9ea531348c4a52b8991191d1488887c75112228d9ea0236e53632a86da2236d1138a1c4696e889dc8f91f4dc6da232b23a4fca62623f1d2f54923a8fa232b999ec8e97e65a06a22564463f3348e7e21c9b12b27e7b1311d2f50e4f88d658774fc5ecac68a7cf73348e36a7028903314f60a2aa98ccd1b0cb5d94f51089b1c8fcbd02ad102712163a1231f29236ea22568fa46a49448791fa8a367a5466608795a46afcf49593d99d4491d267ebb8884fe3a4fd3d28c14404fa8ea0446d51248bb88a365289))
(br 77
(k 8 16 0x3e94e9f04fa4e9b1527e21cab4e859244899f526aca7211b499378aca55934c74a491d448890930ceaea263a97ce63e80a9410f47ec28092629cd3590f64994f398ea9a14f590d693087174be92c06528d2ec474ba52889c14d621c4690f1711a43cad7611b1f08da8c4ca890d3f20a8889b9a652a123e2a88ac4d1f33a45262550d11f4345dcf62221489ce44aa27118e9a419e3e50d132263b43a942ed158e895a2a67256bb8891121e528d44b1c428a73d85d9745d9a50e17680ce46952932bf094c05a24750f435462252a44495aed0e27f271150fb138eb450d4988ac3532cb)
(br 70
(br 76
(k 5 9 0x15a59d153935aec3b90159b0c57959869018eb3ca196624eb39f89595843aec93c561acb)
(br 68
(k 8 16 0xa3c3d1b49d014442beae9fa237911b2dd434a9a36922a0c745e67132274312a8a8d189caca3c34494b2267134a94712b3f86da4959274fe1a87a27798e94344c30d668bc960a14e52d2b2b30c95849c7d1333b1c408b34ab2e235110d22775496d20bb30d26b31c60a31d0d18e952dc6598f5f88cf42ce0236c89a4eb38288f94f0f1a3132a24fd5119d8e6797628e4b2eccf53c363a27ecb27e33b1c14d5b598da86aee23392268398e12b4b9266b2a6a359851ace2f29)
(k 8 16 0x23a4f9ac88aec82a2213b0d8eb2c88a0a4ad05254a8c363aa708ac3459a6a4451e7aa6a4ad115e12b1d6595a0beb0a9b0d2c249a022a89d404a6d44bf1d6891522a4e93f4ac8580c75021ac8891f8aaec4b946cb04ae2b1d254d651c958f86d8ee25c749f86a9c4e92b899154a91d65899c5432e3a4153a041b747a89479e93d4fd0f113a8a4c4ac95c4d0fa8a9e3ad134d6453a0229d3e2f43a19f4d3e82fa4a93404a243ccb404bb1a2a286d089563451e8691d223518fa9ce223aa6b4467af45da3f0d488ab20aa9ccc27e6b28d056597aa720acf20b01408bd0a3a235153c3447e1a91266678a336d4e80a04922a30519683d4d1f0a365b3c41522bb404b228cb32ce46e1e5b881a8a9cd3391466384f9aca320a915992b2968290f3f539512cd532a69325e2669f4aeb69d0be9293f1cc045393a4995151c1da329)))
(br 147
(k 8 15 0x295415252927e990d12728ed444e55a8ecfd024c9ac2aca38f99613375272434734c954a4932c10819ca535147b3c21ea245465a2b1d13ea3c167a2fc87a08455034107d434b388840ace8269a493b51d2f444439465fa5f1d18254d3f5f95a65d05322845f996479c49b89f8988180dd4519961dc65a056647a64205224fc46529d111a48b3949324a460c0447d7c434d14e9834b8989cc75292666e474cf31e3e2269facccf166cb5244089bb1d422cd972919e65a64aa0a163cdd6e9310f8e863b2c9588859b04cb8291b304559462aca336c74519567d1a30d18ead1569d408c14c889a0424a814ea8c47aac56a7ec711ecf156c1239112044cacc3d9024ca3ca09296599e4751163a4c4a63e47aacaa2948f11eab1968f87723d1f4ea8ce212689b1d6e89)
(br 91
(k 6 9 0x10d46c39afc1ed3a44894c0480a548ea2aad35894c04ad10197a54a3ad8205379492ac749c4c21b37495298984f97a7324e36102bd17aa3b0646a7)
(br 161
(k 8 12 0x82a1ca52644150e409326b23e828265398ec7c1326b4acae1a25caca731f4ae1ecf20a21a828a32ae3a81ac87747435a5cab3490d475322ac95922bd36e529d15a8690d229322754a82852cad3315186b3c994e63a12b4ea3a8132e52891122b48ea469543956bb0bb4f54727b2346c5050212b594e57a2fd331f868439a52923e86a6499a3e91132ad1228292947d024ca26260d3590814ea56cf13a2559f1f12a2f4994e889a8aee1e0952cd650502ad3b4111255c75a227f1f63a0495a660263)
(k 8 17 0x43486c44a3c145d93a27cef1d222828cb8ea5c4757650a1c43d4e4f833e56476968fa9cbf32d3a4542767a86c45050dea58bb8fc752a1dc5d29c8fa752e13e4bcad1f12b8e93ea723abb439412031d20223d3ac111d40ab4b359040ace8691e9d33c9293ea782827ece47cf50d88d242f54e29d3e2b48e886ab68288a9c55aec50a3e4ad4e65b3d0e08fc354265b3c56a9d2e204c121aab47ce49593e29d024ad1f8e94b16429e56a11471f1428fa5c4fa3d3b290812562220652829059e840855a047ad10a24091f4ea563a102157398eb440decf8ea0a958686b47d0d21a9cc7486c155a89)))))))
(br 96
(br 143
(br 84
(k 7 11 0x15d07d3ba6414e811dd0ebd095a748793a99acc64b2ab33117b3d06f2ac55a4cea12b5152893a7f654ca1e225431333d9674b1122fe5f514f6271d2669e88323b334f6ba2ed2f8b94728e4ed65550874ed445650f3d95821cbfa8d744397e575514ac741d52643aa33d9fc4424d2a13b2741c21cab4ec457e5a4b4aa24ec3eb25449d12b1197893585430ab9996649c1c438b355c467b35)
(k 8 13 0x1a2b493f9cc748793931d1789d044193db3a2e254d123b019989dc1d3923b7bb191789d6429602888ab418adb1d261571711dacc042858f1199852ab2ad28443afc5ea9e267f1769f850b1c638e6ab1562969ea0ebb5e850e0c5094b094058f5d04aced772b3fd0c5f85ec1e7a2aca714e31c8f52afc55cbe722753d12b1a53a21cbd539c44e94e7f0694e83cdb49d52c0458d4e29d2a1e49559c3eb3351565991d80a264467e31cb3959114f66b2712aaca5e2acb31d50f8e813b3b4bd0faccac2eeb3174c8a7d64256baa2c5c50b1c599554e85395431d4253a1cbfaecfe2216621cb59265f9d52aa72ac4fe2287a766b19))
(br 153
(br 137
(k 8 12 0x284a92b22a2ad2a63a9f2569908f6391d4fa941ac7fa895254682504a8952bdae8331ec5690a4b2b257ea2812a2a52b20854fd7cfe2a29ed7d4d54c44446bf4195941a4a9c2a3598ea824bc3bac7412825663abdae93755c546af5f183ac93d3462a50e52d46bf112234195941a48830ba992f4a495523c40a2293acea29f8ba74a8a5ea08a96388eaa44bd528cb1eba284adaaa50512b30b0a9b1d1c88f3d927a0a7e2e117536c7115069293)
(k 8 15 0x772553d1425493da9a9c4f552a1cfcb4ab24987513b5151d3953cd498a6a2b351176a99bc5cad925a99399ac9c294991519a8a92654a870ee2a6d34b2e64cabea1a9a21c963b89f536d3590a70d2a943957534a6d7ca94fcf63a2cc9ec748ecd64f010a90bfa489554d1d2b9a89cd1c548fa47cd54e344a9139b687d53cd52609d4e6d21569da4cd64a4c42b662525591565d9fe5b512564985752bb3966955dcd62f0727213ab313f67a4827656a713595a541432b438a8c74206ba9d4ad652f2fe32294cb2551731c528a394bafa554e1f49d50cacfe106a528493149a3a569d9393527d472fc87254a393d8e841a1c9595a9c59907509054fa3a5268e9302ce92a788795d2cafcf4fa45d2b50aed5311))
(br 158
(br 83
(k 7 11 0x1538daf495c754128e9885450e4fc46564fc226232b8ea46a926e4c541a991d958548854fcae225cd53a3a467f096d4d49899490a149cfe3644e46b70558952a5274b54e1e4dca3a6e1e5276328e4f8935461f538d91121e88a0d6313eb32b3539592b53e4735)
(k 8 13 0x548a959d4c93cfc2a4eb3512b2a32f16f43b88a18fb71d492b34854cfd2bb4ab31d21e2232b579562567f49d42cf0b34c42a5671d879112cc88aa44d52a59a7c2a622a1958952851191aec43d134163a8887f0ab8ed0c5992a83cd5aa0b310659a561f351664ac757a4d45d11359b5443d66bda48b30b38ecacbd2865f90f41d67350a15e89a9c53e4ad675917e2573549d67493485e9134b566b725a5ed0c156b354d4387a5e27c4aa86bd8dcd6124444756669083d7e7e4765627eb71fef244692d5448bd13f97a4f050bd21cbf25636958932ce4e91cd450d2b3a8bf2ce0a4d61e8989541495c4eb31d23a44e5e11f499188795c45529d))
(br 93
(k 7 11 0x1f459a766b25125a489d29c49acc52d26a987d59947a1a566b0f24a9a8a126295a88a5d9c256322566b5b59879093548f2a109354cee2a25ed8d06959bc5c50d4226b434452a44487a229552e8f2314a9a8a51648ccd52a17a8306a50a6452896a64aec44b209d87d466a95052ab49587a2226a9580a1eb216654c744451215abd2a50e45d35167114ad455b0a988d1e972b)
(br 163
(k 7 12 0x9ccd42a5962733592c3c2b67232cb387a3b2709912aa912b6909faf932aed663b2b1054dc87a0b43418952941fd431195b3c9281669cd2e6b250549674b9ac761e17f511399f935c9a4c41d8c0955ecd52db38b3cd493ad87d65d4e360b38ec04a589f4ac4656132952de46a7)
(k 8 14 0x41a9e53891a9c792aaa7ce4ea4bc9ba9f5925f494ecd491c642ae1f4326a9392353927a7a6e43e876510650e1e2b2a6a0c97aaa9a89d4d587119588894382a5e8393d6c142a68958e8872553b2b888a4a744fa6a2969a0a197a0d3b2b12f55d0c41a96a787d442dca997a4e24d2d13e49a4b2702f8ee930ee9f93acea615ab4c9e7e4b44ec9d3f2ba4ed641bd5995d353223d274fc49c54a1c932de26496561493dc4d7e153494fc92cad072f14d95a4e4ae4b3b5290f49c8ca5a25aaec652a10e4a9f55224ea92bb194e9d429e564e64a93a966a52c68cdc256a2545a32f1324bd51549552aab316f439fa6b2716615e59d2c52eae97df4de14ea99a8254fea92654a286a5274a1cfca18a79a8a73fd2c4e92a58e5e4c6be4c543a59439fe8c27d2a164694e9335daccae3b01))))))
(br 94
(br 83
(br 154
(k 7 14 0xadd4c53e7b230b19c53dac95228f538d8a9a69519ccacb0ab228d5236ca358e731f0e64f9064a647092664fc1454cb3a393f999530a9aacce362aa5193f532ab332ce522673d958a3a72bf56495a73332cca38fc1c9592b6791b2a659c868e2a72b29265c6d071554c552d512354d367a5644ace279146a90cf3cce63f0f)
(br 91
(k 6 11 0xa98ecf4103393a845d4d3f2914790c3c0eb379ea5220440a2ca99fce71b129ab84ac244fca4989755368ed1aeea5cf494db69e2ec8aab5614266f23)
(br 84
(k 7 11 0x4f490a373311307d89b6c9ba7e44e57599e89fc350f8f898b2c9f99c742368fcf6268488327d2b236284db554c420e1289c7eb21c4994ad1d40ca48da5687895a1e4b3f8d536c8da3f2923f3f4ac8fa5773045a7f0923e8dc357e6dd8d0699d1c84894c263e8689493d89b6ef723)
(br 70
(k 8 13 0x4851d2133f0f33324644e3b3923e51d1f243599b91d48666213479cd9482a3a9083fa64819c8818489092b5e6723d2429caecf24d21e3ca745091b848f33d1668f8da92f232724e5a2818988151e0a1775320b3f84ca499889a7c2ce0e8acac8194887d6494a063a21a8acad33a3d7c4f63627e27e675919e4cdb6409e44ccb3c4d5fac9136d903398e84fe3e52c7945656b31159ba5682a0d33a391b1428acac89c7c8fd1c4ae3a41a065351)
(k 8 12 0x1b7155044ec750512a4ad1d4094723f412831d4e976475475911b43e8f491565291f4091f43e8e23f1343e821163982ce428481899778aca45590e0958e9067b12ba0942876d9335245693e8b20e8e13995c34a123b1f529e45190f2531b11594caea62a7291b73d8985568ea9a2682c6c2a7298da766626294d4c832aa50ccc8e84fa6f392bf1d999554de531314b46e7298c3c8ea520f31d4a5a32190f25313a5cac95a662577526739a0a8e1b71394c7ea27f)))))
(br 78
(br 74
(k 8 12 0x51c4368e91a0b3d0b7544e31d0b711ec225691d0d1f38cd4868b78a8a18aa718e89f21ebb21f1d266819ad6445d0f2cc99d0e6a8a98958487a2a679c61b490ea4389ab5495a2a28e3a13e733f9c6b20a1c3d0d9aac271356925926ac49ab091473569248c86a2b4923a93847d028dc3d099ab54c62fc5f3f90d12b186a31505f43e8644c61a8c7443d053990757cd48aa1a4d50d456b22ac89a46af28d24e279)
(br 80
(k 6 10 0x20d0facc6d27246959525843495323b4c3446ec30916184871586b3150aa41cca45c8ad1c4badcba41d1322a2ab27cd841eeb3dc0955626662922a61388519671341dab29)
(br 95
(k 8 13 0x2264d60f29252a888293fbbca499a3f2fa191f9a84d54938ca49a87194aa436e5299aaa0c2de5e25ea4d564e05eb7082c4d0726b1baa9c444eaa7f948aad0493ca5358f8a487f94d5666911159487f0eac32a655ccc3f9cc60d33aaa1aa1a0e3650d3d434bb949b0c564e5053d26b070a198c7f4188b1fe6f0d4563f472c25863658493a663e27e7126486a7f278289ed44b747d278a87113347eba86a66271d)
(br 89
(k 7 10 0x11f23e998f41331d246266929219d06ab10645902489294ac4a47941c7cc73508bcd4898f3296a91d22b330f31fb0859686ac879a3ca5328d2dc32cf217151ec315a484fc4c2b66fbac56521138ad0427e2656d4f8aca53327)
(k 8 14 0x519fc4cd075597ca193d2b63fa3b134f91f0fe8fc75466b06b94a7a4a53305655e712c87f3ccacaacdea24ac55e573d26694d566a253132529ba8cab93889ab697abca89096da8c21b1b6d89ec2479524c6aba1a0c13b399fc18e3a546529ed0c9e90794cd49ba529e89da450f8fc9d464d44cea24a64f134f9dc1e5352fa9dc8ec20b35551cba23448e3b4321a9fc9d322a42c90218c4acc67f3c9748394b2877d4ee47612668a84b96652993b8a912f319050a3cd60b5b4be4e256869e4913f9744152f1c97d91d84829053f9272134397a650619c7f0f6bb06b20e0fe8386cd67a29249d1b4366a83828690d67f89a7c0869aca433aa88ea4f0544e1a264919232063a6935a2c20c93a466b4f8813b889a2b551519a8799ea2b0f13d86a6b1d3fa8ce2cb)))))
(br 103
(k 8 15 0x14b1f1dc4853d4f849d16a8a8e6e246a343e8683063a88f24ed164183cd0c9ecd4fa50c84a1b35918435059ba9e8b086ce50351938834ec53e6b232a221d1a4366b2b1462c3755442fcb9214f505a7c9d3ecb2464588b50c9ec8d1521a4cea2a19de5610e1c5468d147278f93d1aa9ca8e2671f4acde28d024cc5662f3721e8a90e9ea5f2b388295473ccacff5109927f59918671e49ea43474be1e82d0c1e50e45c791239ba2d464fc9d06a10de24a8632c5191e4e3186f468456a24921a8ad84f22045293e5188146d44294a3868a387d0c147438e91f9a91da890f9e8cb47d5f8a895a3f0f6a915249e48fa7e828838b89f87a2a59ac9271228b24693a7c49e1a87d0c20d4a57cdc8acae9247428e865964f312622a9712bf59a288d1fc9b0d08b93c553295)
(br 63
(br 143
(k 8 13 0x2a21dc204e3414d61e8ea8c42686898a194ce628e6b20d2e4583caa2418eb3943d4628683147a1aa30d26641b1d7610743473a1a665f22e94a5e8d93d485294be8645e668355a84a891b23b43546ba137acc353321a97a0c4b9065452745c4d8ead08ec4cf2287478493b51d232b4424eea55d909212a51167d51a54518a3a0d525c44e676a093da3d7686484790acd7547518a8254c74314a28d3d54cd60e51d4b122145b2aa36d41a6e4d52b438695150c155a1a9771576a31d102205461d49150ca44191d5190d56d0626bf)
(k 8 15 0x54d32792a2a3a469f2528789b9e646a31599b8a8d2d178e9339182448da59e48795ab419c51db7511067995a84a8a9248e120c2554253245c90a6614b5943ea32b26aa1c8cf2950cba489f2865220cad27d325946dd6c8ed84f22b6a9afca39614f53ecbc38a3146cb26ea114dad95b0435dd5b65586927914648d476591328f535fa64559134f93750ca6ea0831e54952942bf27a89a7cab8d93330c1e547130a0c4d3e51c1c2b51d8997528e79938a4c4cc3147b3ccca4ac3538dafebe06b5692a5153d50c4c89850c4c45d4d7f375b8a10e69520c51e93270a4cee1e93b2c469462a72950850aaa5d9dc8352cdc5282c9e55a54c63a0d432b21229aadaca3a2b682256a194c4ea315))
(k 8 12 0x8b28d29146488a324a9a27c5698cf227ca30e2a6a8653271461c52a18f4d508426a27956a34948959b8915fadc4c87946921418a3a2b534cc4f66b234f83caa30f287235187726451aa228a9928e86831458f871a8886a3b1fa1a1c1ac91b2d0e1c4b73b88fa56db0a3a2c8d068d568958f241a6465a4418d233515961cf24c84c9bc454f277ad9294847726b0f1351bcf32b6590f245068d5985ba6e38a443ba0e41c779ba348788ad65474a6a21d45f077348e43bc8c389bd5210563d649598e6f48c8fa56414de3bb6d1a835090d11facc545663e65c746d91f32e8e2650943e4648d0710f0f38d0c9b91545d1d8f8afc565622b2b47ca5a2a8fb6e8e484794f41dca1aca1e286134391a341ac8d6a891d26c242430955220871e4c243e7b592a29ed24e3352dd2abb)))))
(br 104
(br 87
(k 7 12 0x10d50c28eaa869511224c6aa8ea6e6f172861374390841d0c1e53b350419e53a4ca6e1a25240a6e2b2b1524a66aa18a8a0275142a712fa084da0652132638ea76262529b22641a9c9d8dafc4a66aa189d13da5857d269da084ca244f8519ad0249d7e529b2a6262a4215124ea6c5294e41d0d4ecd656282812644f92227eb695a6a54ca62eb3)
(br 95
(k 8 14 0xa6a9424e9b4c9ac1278fc75321c54d4d5294394d23b1f27b2755889d354a25291264a12962a7514a90a5289899c764e1063ea64a31474ca84a383ed1d41a491b4b532a58a899aa454a1c5494256cfaab1271de8651a6428f37868426ca4ecf73951eba1dc44d529cd463a4e48724e9996a963e7f09ac7e3a21c48906a3a6448a050a0a19eca44cd04a3abe256a31d21a5492b353a89aa144cd51a38a3c6e3a23e869a5099a9fd4aa710d3ca524389a91541d25a3a372911f0fc6b94a1cea0ba929e4b190a47493a8e851478fa268ed6492d24f341202a491b8493347d0f3514247c8dc25152664d68f07559014750f294083fcec51ecb2f237351279aa3aa95288dca49495328ebe7f129839294762743052c54a7a8f2da093f4363a2054794c9d329d)
(br 89
(br 78
(k 8 13 0x24c28a4e54a943b9136a935429135491f4f5128d0a92363a2365a99099938accb53d2b2afa2f351464bca51a47d270f294cad365492545c4ccad27109469329e843e128d11a99a59ac92a6a8b9255264ea3b889c24f4127b35af85a5519aab28d9d95927a36d5245c4cedb2baccd41aaaca04f226c8144d073a24e54a944d612495128120244d524493584a36e23d14794a6a226995485290f4ad034122f3512b40ca53627b4724a96cec84a2e13e95a5e272921286a2f3546d6c3389a99e3e93849d066725244cf4ba17c4099c236b2206925d08d96a64f2ab)
(k 8 13 0xa68a394a34969361219d90a45d65394251aa511d2274d29684917294689b24e4da14486b25368e28f2d2b6a3a2e522b2698ea35326b155245252a4998e895a6c85a08529331d056e2693a96828ea6e2a24ad545c495ab4713252c69898a326c9192c7493851a9537418f880a26991224f5432713e4888b4ca6ca9097379024868e8d94a2442a6a4848394d86cad1f2430f0a5d34aca64a5c36560d34d266264f61f1d0d64b921a386b28d032913f51e42a59298f8ab87886b6c7995cd51aa726a4c893a6a4d63e99a9444e9a869299ea155211d8a915adc9c404795490a48c7c52894a44fa27d0b134d845c850d1595594b8e885a3a5284a1b1f0ba4285d8ec4ca5a4224b4b9a95348653072661746b94c5d1a93))
(k 7 12 0x26ab190199848a4ca1c9c2829adcd2652c48a4ec648487254914250da1c7d3626b2750d0627a71214296274d0793a94a2275126a798f9fc37889c754a8924e1e50d2862647443a6c4fc798ea6a949dc8f8fa4d52c7))))
(br 91
(k 6 9 0x48439c6ca6c8d4f4711328444e3a9aa6c2a54993acd3a48c11b4f9094f9ac3c4e4b34854248490c75531353cf48da6259848c4c898d6a71112a64eb34e8a7c444e8c0dc4a9a988d94f3d90c4d4329)
(br 93
(br 77
(k 7 12 0x2a294a4a19737d8c96e0c664d53120ca3b5925122b5cc4a294996a62950eea3a9d6c28d05b1aa737083b188d58e9656c932a24c446cf696b358e7e22f639b921a1c1c0eea3256c6948c70f2b3a08a5acc94d8c4a66b43838a8dcd632b35b2e65193fb196d505674b88c7c22682ac941529592a5439a89520d632cc468aea56c663059d2e2e2a2732cebe5cca8d767f8329648459d2ebe12b3dabd4e232b)
(br 86
(k 6 8 0x141564a3cfc2e95152c5c4fd4754c8c9bc144c5529583cace4a2548d5aca58bc1c8b8a9d6c52d46570f)
(br 83
(k 7 12 0x11128d3348c9a91b2b11a46532b3135999538790f10c3992335959194ae469f24626a1598cc7e23330ab4266a889cd23389232469928e82a251a4248fa472d3fa5443c10e8388caeaa4ac992427759821c9b4d47487cf6621d49f94699a1c8ea642762283ca63ea9)
(k 8 14 0x224348af21335286578da4a66b254689ac3c4ee2e8fa8e3202a9ac6f0b2369de4a41a351944a7414690c5d061dc828af909468346894a1f6522526a910fa785f3ca8610717117adc3e321052492b87a0d1a9911a2bb3f58c558e24fd53992665767a9adb41acf24651222f3f1e428a75527b2463e13b1f292a8c648fcd41ec878faa42a29f358bacf68e8d95898d6c41aa33748c51443db51a1fc7dae9254e8a1d1e5b1f8488d4de0a2943c93b3528e565512321eeb29d9ac7c9a9124c8beb32eaae9354f446d44f22249ea6a7126a4d63e7b4ecae1e2449ad0c24d1f4ea7a0d64ae3e9d28e2962e9acb6a24ec55cd686711354e9214467aa92422571f2bc59a7e8e0fa0f4e69f35a343c8892cf4752896aa3334f9fe0e95))))
(k 8 12 0x122a31354a85f97a0c245025092b3748c4d89527a9789b4aa0ec691cac47d3613d8fa8506089a8e7912b09548ab0ef431061d5371356c7cfe1514ac7c4fd0699a52a927a2ad2a94acc2baa92cc2ba8397ab42b488aad0639966958fc24aaa96a083fd051e0c68122e8d5995227a88aa653134495b4dc54696b193d234954196512a89548a392e7919c6329729598a52a6131f1295093d4bd1d08d50ca427c94a26c73354c4d26c7))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x20a000000000000000000000000000, 0x40080000000000000000000000000000) :=
  (br 119
(k 0 0 0x0)
(br 121
(k 0 0 0x0)
(br 134
(br 86
(br 142
(br 94
(br 156
(k 6 10 0xb8a542a279bc88fde55152e941e6a212651b6429d1a519e49ea4e52e3f7128649d438faacea29c8faa649d53a89e52b7515e2bcb20af899651a0af3a88b176759ed0da258c8b23eaf409434f58345)
(k 8 13 0x46d147128693aaf472465594649c7c22c4c450e27512c898a575130f592ace3753a89313738a2c49eb29109123f439b95195dd6aa4dd2b13351e87915e450cc3a96b2c9ee33d0719e91b5964e46ca3a979130e55947ba9c68759127ac8a646c8da46e22372723f4355d550a0963a8fb4314655d632bd1a909570c657c7eb293913859844689babcea19d63428b7b487505553a268da89668ad923e4ad375d8b72568fd445592328d2b275391b052e5775a8aeca18bad442ad0651c9d4f1fac84dd6e93927aca448fa2c6513111346caca1cdeea75286958b79ba422166468693dc6aa055c6e8e8fd0cccaca28eab27aca15b279))
(br 108
(k 8 12 0x26e55d0e9b2ac9f2ae1e53a44c8c9e46555d0e11e4f24b5755afc04963e8738d44795193749aeca8a864c4ab5f89bafd6e2869baec23e9644afc65b28932864f9435be1ca18bf24f43278bfabaae4a1578596e890fa2ad12bfa297411b93a86775389b9b88745d398985f0ef372a3132c8acd1444cfa26e9b52d076314f1b3089e9a1a8c648fa86ab3883888958c95d450609eaba5653899d422751aba1e44d434deee4e46714e89d463e20c95a9cb1cde96b526ea18a5d8caf3088092389a6f574ac338eea744d15768d)
(br 96
(k 7 12 0x93aee55c86515414288fc2c55d0c2ad27272e89512b1f40847e8b2b1265163f3310147cee51491c155f4313349c9d1a127572bc2ad031f1134995e2bcbaa8b1711eab8fa34429268fc9ed2890579458b9568d11e8142d1215e8d5d899c7ca6cdd271921e8c91999a160b3a8a7a93ab850eaf0b4f55e24c59e97712ac494c72bc5d92a5d24a5792a47a050e495568929652966ced4455cb52550e55cf63f39)
(k 8 14 0x9baec5467244d4311b6152c5ba4ebf12b18d1346b1d124290b49d5c2057eaf2564a94e1ae4a45e2645cab388a8cf616a193d4dd4314bbaa3491286810a7a5a669bdac4692b50d0248d663252d0b157431593895740967519c9191066710655a4689d4449513439dc558ee539d433a458e20c2764e49e1629d512be32815fc7c9e95e03aa9cee8d2063e29d134dd2611a40acc11a75ac8ab59c7caf3c95142cb18a5496a254527572f252d6122e7a29d252d449acea31f1362d49b27b43b8a8aaf9c88bcdc2d8ee103515aa9c0cabb40abc29e662ce4e0afa5c7d339ba4e32d1))))
(br 145
(br 160
(k 8 14 0x224da8a526772c4ab3935f5610a75ed242c283a5860d9460a245291a29d7a4ce4c2e65b7dabc7c58696a292ea39633054b5f6af4f0298d70baba9e2ec9d9b88988b51d3d9baf54eb726248868aaeb20b51255d98ee2a688555ae4c395759468b908d5caec8da254a0ab52ae4acad532524528c3d25592ae2abb0ab5667a0f31b4b6ca1854a161594f255a94bba8eb92af598aa9d7b4317353d43bb899c688f304a29828d2658e0ab2ae8b9dd1a56532b99694516a2eca792ae4810f22ec8b1dc5dd0d72a514a0b941de446b1ca3abc5c3c9335388d5caac5c96a2e6ae998f9131731729c535175caecac889a2a043ca945a97299578535439baec50eb21e4b95284c97357a2a9d7b51)
(br 94
(br 83
(k 8 15 0x215592642950a4cadc4166e2e569525051564553d19d66869388722c89a144293720516335bd4c99a62545328f82169e31e877147ca314545a94995c9450f29521c4a94355e8a81a4c2c47d570855ba4f9b06142976670852c9dc9bd94689515dd368a2a34544cfa29a829f4f214d8a9f44b9a221c835dd15324f54513db8d0d2b2e257e9b372e25147545b4490a5a58d162c68b2bcef1329e968a7a6e8f91cea289e572594a196555e6e8fd144deaea696e19d4721c552be86bb08fd1468d44b7a7a8fcdc81b895fb184bd7e5713256a58a89d69a9092b133438a9e6b28d)
(k 8 13 0x3ac5421e16468a3a3556d908731eae21c6731e8ebb15e2ae6b5b8b7a48236b2758a91704bc2cd7571514688b858972869ea34d6b76c846d153d083abd0c1dea629f3d29f4346d64a7aca0eeb721ea7495dc4c30d47a68f20ee41ddc850f28995e51a35536c8469dc3b946418b7aba9b5114741d0d773708d041a65690ef5946aec4a961a2aa6d9a885dd655330e872b1595142e6bdadebba2cdd3d22a2e457ab2d9a2d5d610bb899b2d16d24f4bbd16b343469515842bca312a9915e51ae6e3454f4ab8caa54abd16e2b2d26171f))
(k 8 13 0x1572bc7928689c2c3ca964654223d5ebb0790f275345721515c92b18f373c9deae52d5ea70f26897663cb71a3271a2a7a4f7f2cb470d193a8e83a195115153aec55d5e4f9195454eb99583e8f2a720c1e5155c959455575ba166ed917644d4221650aed1216e85942bba48ab885d5e8a8960c14aba8a0715d94568abc55e16a10516a32b5ccb454c584d650d068d42d76d92324aca2a5a9bd5d190b8dde8a8ad0d1a1734528e586972d85c7eb231c60d5785a845ca260b3159b846ae54eaf03390e8316e8aa9d76d9a6a64286a7237592c60f2c7a894323759968a1aeca7a49dc6388bcdd4314f4d5662a29e6623d4d5161685055a2f51468998594542ca8d0eb31f5c91f29287172a19dd82a5)))
(br 139
(br 160
(k 7 12 0x1134542e6ca4ea661734529452d8444afaa3a97398fc2c469a24e8858a5a4b05269b1124ad375d9391338fa6ebb226ee20d3713293225558992d2bcbd1864d95e5eddc1dcaf4c8af4697b135c8bb4144e5578fad515ac82f4af46a169908f95ebb46ae42e4c18f8c1499252e55e85a268b51097899124e976b7)
(k 8 14 0x25e67132cc96a264c8b399c9c4cd2d5da3f1920a17b37ac93344d2b93a325717a5288317a979c95fa2a4e0d92756f7357c0ee955ea5e662455f25d2712f572ae5164e98d6d3652565264a4acaaca9457906a3a965cd4752ca5acce63f0b2b25ba32127465264eccd662b293af656c30895c8592dc46582a1172af0852bd73152270b2264de329314699841aecb995b669a12b3909ba3e8aa64b9a2d943646ca0cb9958b71724ad33a2d466e2e53989d357a26ebb113165a8cdd7626c8949cce0a145a8acb370536ea31e8abd55ea32b16ba2aca8c96f2d08f59a26272bd49c7c5ca4e14752d331f9cc2c31cc32ed45958792ecb996c5493a7228ea5d44a8cb63e2bc20d7aa3958af47cb292a5ad2d5f226b79bb66b28d))
(br 130
(k 8 12 0x50923492669c8af25d331320caba1e4cc9badc4e53d9ba668d89aec4c51b4cd27899279ba4c4c51621493a8cb22168b1464296502097adcb5450f4ada5a25cafa28af1ed443b9063891a614c899c9c99a4e1f445a96164698442c43c9e6365106a1ab62e27d133310ee46cce264cc831068b10e46a8e4e525591f637513ca9c9688d42d7655d272169b24e4dcdd2657d4d1164dd4c5da17b9206622af27a2885a04858aba4e4f452c91b0a33913135c2c85aecf224e4f24f575049995793d1512c11762af539e84fa844ca735728349999139289d17e4e88960d5e4e5cc42d3361d2636b5)
(br 160
(k 8 11 0x2af451332250b5f2ae42d34d1126c11456093114e89cccbec7d6a8111f448c1122b5183459c88fad6b228a8acb45a9dcafaae57d344191e3b9764498d728d2aa14590a62af057d5e8a52cb4a2c7d72127332b7312a31f5aa644ceae25e9e4184cae5495f8bf8f899a9f1314952a8b1f5d8a48af4cc7d262667918e99c55550e29c93214c299075b3ca944f515468a523516484b3c7c5b41ae53126290a7214a851068d5cd154ebd)
(br 94
(br 166
(k 6 10 0x7954666516622dcaf5c9314f6921559ed3d579cc4c24f71a4885418989e4a2ce4ea2669ca4e9114541a65b2bf26224e98a2c99a3442921a5a0d7228b330af2ee8b314c95b2e481a494955e72a7)
(br 178
(k 8 13 0x53a0e972d1712557f334c449d33a2a624c4f215f256c33148b64a194622c834a94b50d1a2bf43286a32aea1a370a4cc44c539251b859e933a28a32448d4ccba93d8ddc642345274cea20f28b0f29524662b9186a9a8a9e9130a53c972a7998af90c26693994f2c798d24a595156d4a47cb0af2a5a297254d4b5164e1737117295127366a3459995f53c8997231c872ed4f450ee3c98e1ac9329d0e5da5453d2e50d6e6299)
(k 8 16 0xa7a3e5daae60ce4694c2add245193d4589ea2d4eb92b6d91333c8a89e62627a8b25d7f5f2f2a89725cd5f25e261dc9722d7f532724294a123391e422ca396ae52bb92aa47d334c572244b92944ad5673a111f9c94f29f79a48a14e4b911fa79e6a24e70a1b33923e1e64f51ba89394f8fce6ab89061a489524453b0aa59ca0420d4b5386195189a1c8b09143a0d7e1325ca0d492e6a5ce53d317438f94b1274aa8b3914e9c96f3da785254596a7299a9eae2151b2ab2128620ee65ce971f28617343c395ba5a9c96841cb6c61d5864e4615555ccf68649c9729e66bfa383aa5493d2425c1e491938ea875fc4c899a111b3da193d9091328e4e516720f2c725e66a7af94752d3349c4f64293a674f56cafaae8da43432e64b85ca92a7af95f9095f93c4c49cee2154314c93c4d0e44d2e1459cc8444ebf2d0eb2745afea771)))
(k 8 14 0x15eb91b2abce453e722e43cd5d4e5653989c9cab8d9a1893d5ca13669f332e6a295faa94531c48d1ca2d5d4b5563e2563618e5cd0d4b14f4f51e622bf834548faecd112a47c899134596c833a88dd1c8fd5eca0ee8b2bc47aed1ab99689b0c78996c49d2c61a0c5855557d4f89889c7d2d41afe4e306a124d6522a2fe4ed92e2aaa9e20d5f2b74b93d5e9a9904291622ea239041a14771c98d720eeb94c8b9524a2a664e1dc85344c199842ae5453045c932a4c9c5792249eaea4ce69a545471555163f3928a9c92755cc647d47ca853a16be1dd332d27296b46b2a5)))))))
(br 92
(br 136
(br 78
(br 149
(k 8 13 0x49446a6c8f8ce11aa0d2c9b16b1f5394114b494acd351a4dad449589a0d562e4f4a9ae733abd4442a964da2e27a850f755136b553d7c99ada8f8cf47cee57d5511a61d9c67a6628c83b3971536b62eeab6329620c8db3a4b6d8b94f5bd1f13e5fccd532e68f8bf27e662f6a6773126057116b8946c5eae2667b13ea087c5e88d2f5b34b136832fd4f35056d874d29ab52a355a58a592b672e35b9aa3e678b529617ec3b68bf27cc3b8cd43d94e4faa661d366727)
(k 8 12 0x10b2365463f3d236b188fb654649ea73525a504a792aadcd48a19e5ecd69226a750674d8a726b27a79ecf25049e93626e9f2d23735b1a0c42e3e2d682938a7ab68f91f5c549aac9c54d7eb9a3f1b9a8952d4af8bd30ee630d7f351369ad8e669114f8d8cf0d7971e4538ee8f91892cce26246a5ccc99aab351dc8993a7c45e4a4ccea44c4a8a5c7d2d29f333a9dca7a3ea78588fcf44f6a33323e2a36599a5a750a5c5e8218e6725468a7ab62fd7399c7e6abb))
(br 74
(br 93
(k 7 9 0x318eb231333dc7c3a9334c895a7c3aa3448cf695a669ec7099899734f63e42d134ac3a932c709fa88ea47cc6774684ccef1f4ae6b57099b291944d2b3d87b2daadc642daadd16669ca2456ea29294b9acad1b17)
(k 8 16 0x4cc4fa66a9cad1308d28d7a7708d1de564ae475712b46896a6a95aaa1ecfe48a6ca33a89acac95a8d7a2fc1d48dada669b55c9c5988d95c5c3483aa6cf60f6aba6c1d5372b46831d3227295ccd134d9467b1668d3f87b4f44687928cf615e8d2967b3384d9467b55ceb390a33da4428cf646a472b44c7c5b98e2dca35e8af0de9b359b249cb724e5b98e7b146bd26aa2d5c17eafc9cb731cf644cd9ab851c7d7b553a8a30d993a6d061464dc9c770eac707757af43aadd2205993a6cc72264d94444a653f0b09ea0c2ae9e9e8aba0ee699ce63e49c49d3f332661dd732175541c7d3626c3c8de10a774191e7b10691a7e56cf))
(br 94
(k 7 12 0xab41a2c9592ba8a641fe166ca4433e56aa9554cdb22dc29d4195d7e7a8527a266a242d23b189ea36734511a23458d1aa72aa990f69ea8d0650429ccfa8a643ca7aa395828d0ad91fd233526a227394d61655846cfe578f33926b2b28a47e7a12789c2d064d53da991348ec623e799ca2d4e03cc2d067f2454220c20c7785c7c41a9d4675)
(br 70
(k 8 13 0x11f5763c4c244d620d129b075156599fc20c8ca4e5799d6a5d4afa2a2672226571f041a253e22c83488a5ccd3d958b38b595ccc833591348caf875a892596ccc91aa33daea9c9a93316a55c8c8f26626aa8cce4e9b4f91b48c96a6a8326a91b191f14f3511357d144ccab8f84f9076b5388329e26b59c95f55c20d368506720e9a1bc939d4834d8754fad4af8a68ea794f95e57c831069b29620cea9f5acd656d909f899775c4990891dea28cc8ca5cac5064699b3f0b538264a1a8a0c49533b8933134ad8e26685a8a9a9235dceaa71065153553a64ab8f92d4cca2a820b563d169f232669c93255c7c48c9f2656a92cac31956a2db4266e616b33a7a3f0b23e3649995cd6ae11f56ea2a1059cceb7191414e55e55a2420ea2296a1928999acae2ebb)
(k 8 16 0x256339564ad464da2429e7a2ad12224ce8da4449e3e44d4e1468912745d129b9586333c33ca7a0aad061f53e690892aa835385d9239594c8ca1647d2b58eaa8da0c8f90a3bc4c17f1b2bd0aa115ea32444ae665de3e49cc78584acd2a2d5d276ca6cf655889a5691a4e8da0c4d576914f9d40554db1cea0be7b20c67257175d8a78ee831072b678615773355419d7657d53aace4a8d14a2877256c721667c9e737506b8f833ccf399388caeccf95eb51299)))))
(br 154
(br 82
(br 143
(br 141
(k 4 4 0xb31667734e50e8ebf14353a8f2b)
(br 163
(k 5 8 0x2acbb33c5dcac5052b0fe85dcd062544a8ce83a1afc95a86a7143495393f94eb3)
(br 185
(k 7 13 0x53d37176aaccc404a30e2bba88bf2b6c3871266a27717eada47374e8a2aaa75147012ee5a33c67a14992a24ec3c1ec713b97ebbce90f137012ed83572b2a293a554aadc5419688b60d0c28cbb56ea20ea55c041dd2a4eaee672529e50d1632377a88cf0cebb2282ecef5759c3ac5cf208b3b9011d5365f9cd8f39)
(k 8 15 0x20c688ee405393a9395e9551cc2c418cf8088b1e4ea5d98c2ec951672729eee2cd2712ac72b9fc4e8c643d7a246a73a8a75585ea9ca198e539d77e13ab32a2aca4a4ce7257d38bf26c5dace4e4bb2ad2399984999ec5d89980a56ee4ac95a9f230929dcc7434cd9e49cb30a7809773317156441a36562ce020e2609dd77572472525a52667430bb0d126d565fccea259c5da9d5780ce73e2cc5dccc4cc4a932bba8893b3b510ea7121453a653a2a3231773360d5c99ab72522aa2d0c49e6650d16202a8ccd4360ce76a550991f4a1a6cc228d4348c8e256831014ad3a4e52b538995defc5ae864ae46cf25717a0943151929d460a6ea7ab6a1c04a7aeeca2fd2b28c256a7a7c8cf63f))))
(br 94
(k 7 10 0x992169522a4e8cf9b8a3959dc95a1e0fe794eacc50d7e93a7210ba1c6c4eccd233a8612cc4cca63f9ed4d07f34a825995748cf6990713da7656a72869b95b939439593746d2326f0f07f29da22cf1b49d7f470f6535872b8a8a3a4ebf12746eaa9c94530f43a3a9e1648d274ad9e83)
(br 164
(k 6 8 0x87a3c85a8e9ba0c598cf2ee6e27f2e770cf4183bc9d3e33e1e9b0a3a0caf8cf968ee9f9390f4dcb1976a791d3c5350f8a885a0d0f4e853275274e493a168353976bf)
(k 8 15 0x22e91b3c93a6649e175505349c999d54e46d2719ec124e67c95074740450e461ee562764e2dee64e55145429a835384e92abb9ba87230ae4f82349f5dd44a6c56465344ab3ea72b13e4e8eb2705da3657172a828e462ce2f4122e93d9491a4e9f13a990bf959764de2a7b0c67d1f8cf13b2b147678b192b84b3e2a1cd0b17f474553a8324a51c8d132a3e24a693267d4e570110b456b222abf219152668aafd3a28ea733c95a2b0118e5fd64f254cd1849d50b570995f82cd4f71938831069b8b9634043a90699127ad94e4ad9e3f21660dcc919559385d95367d44a9c053395e2429eb629cbf95d1eae504af853d068f2b48e862fcac99e2fd3a1669953cac26653cad475f9d48a8bf3a8774e94753a0c51cc195a7e3624e85d6c5990b53d1c18357ecf6d95c042a659a9e4e8ba362af631635cd06cf29ebb95d46732d))))
(br 94
(br 156
(k 7 10 0x1a2346561fd6b6c85355a340febf34555a8a642b2aaabdb2910a7ab76b556a215f0b2e217d63acb65220a722da351468d45ac999e446d2747cf28b539464ad0b1471f489d43b828ceaa28ef1fa78af0ff1f10657c2d7e2aad933e5695)
(br 149
(k 8 14 0x143424b1846d4eaea1d641fd7e5995e20c41a354e1fcb32bd2a21415e319ed5342a7431a541ed4e54cb357a36ae53cabd4c2fd4e51d1e87891864cd1f4e99e2aa835389d13ac49ec1066f29caf4ea3468d4eae29ccf063acc5455ece9da1a64a1a9e87aa22bd31146b99ec57a368e68cb9d5d4551c538a3318a3389ec9195e2a287a75668dcd8b30a33da9ca8957ac9e40ea71a8ab381a989b93d93a8e9d61dd4538a331853a74a3c48b3159d3abe51569a3a9c1ed4e2cd5f894693313a55cd14cd449e945adcc6a617e41a75874d)
(br 170
(k 7 11 0x46c6cddc53946419230b30d490f66193db5a87590a1c6c833a88555896957429d54620c419c458ce275079b88791490fa0a153a0a2249d44e90a834ae243f94e26830ccf58caa8343ea224461c3d634ea644df02b98a72ef3d3649ba7563b4ab2276925246c8a39ea14c0aae3ca929d93a2f4d)
(k 8 12 0x1574dcb58f2858bf2cd3b2716629b3d4cd3a85c6cadad6999598dc7cab84eace2e28acf2af379184f54f378d88d94d8bb644de368ba745fc2d236316e27a9d5191526449e7a54e2a9d5f84ab641dede3fa756609d59c6c0febf419476b8fc3c43d6650c6c90f4eacc51a862ad671f2869ba4e8f8ea49d06a76884184ea456727087a8ca8dcc49d5141aced6a1c7e9e0a78593750e361675b938539677728771106c1d263f752162cd874d9e857a5457a4430d63b888f8c67f20cba9d01ae3e7f4ee248f8ae57885a0c755387f11c790c6834ea14538a4c2c3fb0d3b4d2868587f20d3a1a283539438fa657f47))))
(br 70
(br 87
(k 7 11 0x11511ed98babf2b1b20d9abcdd9e4e6be55d5f515694e69a8dd4c6c9225c53d5da72a38635ccd951e1629c53d7c8aa7a6cd4d47959471b223cea4e98e374313e03a9ee6e4dd1f7350d7611f456b229ebb23ca7a8d5c3d847d5d77730a8915a6d5cee33d4ed995c8c54d471331f11ea3c5d76b3)
(br 150
(k 8 15 0x14f0b46c20d9e23d861d47b20c41b0d3a1069d599510ac9d58f150ea50cce455069d1a25653ad94d8a0a1456f5a47a6451571366ae54e367b1b34b53cacad83b9b32346ec645493c6c4e9b35795a7c304a9e26ae2ef4f56ca7dac10a591d4834dd36275662154f578f829c7d26686a8a835785c044ad194c8a89dc99c481dd3e55974419669926e27d8e13b994f2b2a0853c8cb6254c13bd5d433592b2749f6188fa0c95a7cac8e2a76caeca78bb2743facc99a86599515075a33c753c8995da9c29cbb2d9b29f959652ced913353a14a78a726557d4d0455d335168d1ca7ab656d3247d2b14785a3f6d8083b9868b156bb1564d94e35060a3cbb958c122d369929ebe8554c973ac877b8b46a26244aeb7712b75923ea387f22cb3afa45946e258d95acb45b339)
(br 143
(k 8 11 0x24a772024ad476387f0e68f232835da644188f18254533928d6775da749ea565153727a95a3283a196d9981dee2751a2991b291067d0eaf2b91a9c4c8673a875679398b822cea4edcc318755ab650618295d14809b339a197733c3ab1c4ec5c8091c609516c9be669b28e56e6691899d0d235391e11f6524ea39069e1439ca9e322ed0f2e6a1d1e7a1d4a721e808a754672d94daac21e9d2591b275221fc4ca2e9d608a71dc51d4e991253bc5d76b3)
(br 108
(k 8 14 0x4040f26b4fcac5593e8326e53cab5d9474e63656d39939635a49ba8e4e8f35159c51646cf0d63dd7e56a725624f392475f0f61ee8e9ca0241b3ca1a6e54d4320e5620e4e4dd434ae474d5392748c8322e8f55891a9c23c83a5cad3e21e9cc9c54e6e9393720d4f2b4db44a38770911e4ef5751c22e8f6194b4fa74a9abea6953aba6c91967afa8ea795829e8e4e6af2bad84dc2cc299f23123aba8e58c795383c9dd3652d3b2ba7e541dc55d273ba7e5645d2b545392749f2ad062973350c830afd9e664e68641c6c9c89cd6c9d9989eaad07271769ba864dd5f22aa8d5e57235390f14f9cc9c4dca7af933378831c4674fcad36b5)
(k 8 15 0x42c8d95b8b8cfa791529d236313a558d153853a0d674740441a1e216913a89eaed2a14475256cf4f9434ad2724f2524e22b2b91d3493ce54e2a3251665d98c2cb7191951183539592b87b3c58eb62ee57174e826c9f275832b49c95967171765b85459e8acad3e275252654f233584ad9f0911e5996e9d22e8789d456561455959e859d495c0495895ccd0fb1a76e2256c7346b248c4ec5d154049143e825522a8592b8083ca127508ac8e5680b3d4e43c4d3043aa02d14c891932a7106b3132c14e9ac958418f72b53d1d0b57)))))
(br 76
(k 8 14 0x20d010bf3786b22a67cc4ef570a8cad3620cf64f851f127b1665fd4c9f8091917f5115395d662a20c4da8f4307fa3afe1654c9f48d0b0bf3da164d5dcb46795642cbb2d97eaf0c7809012022ecc645b28bb2fc5d98c9b0bf17ebb99946919fcf645c91b1caaa02419de171f216304af15f5110a65ea21dcbf57c56ae19e5cd475d9ec0f7515dd042ef26b38ea1367328d23a8c2e3eb521e808ea1d5065f8635a81aceabf2c68aa0c43d373ba56256a71dd064ac99907275fd5d0a2a32b0c6bf2d55e23c9b9dc3a8acdc6a32b12bac8d2510ee831634547f959414ccc320e3620e4ebf9694f08bd668229cf72b166214ee506566f20c958eeb507d18e8699afe3e9d)
(br 74
(k 8 14 0x414b45b2bca797ed90bf6cdac2de17432871b11b3b9445b87b27c6ca2a794d826d2d426ae2ed06770f248c834fb64da11c7f3e82fd3b1b212262614ed5c5b08228c92d908224abcbb890bf2da322eeb24e8ab136912763e26f590f29d2455e50d370ce790ae9108e26cce129a5596c8578a29d08d9ee3e912edd44d8f622d1b4891749e5650c7b14649d3f2b968999ecab28e3e1466d136518ee6cd45634254507727d8e519772dab9531478fa3695d0ca357ce44d89f958aacac93d3cf628cbb2744c4bad44f24eb66ae55c519367b8f8bf26c91a2f574ad5f25)
(k 8 16 0x2bc831276ca7c19c95c9db227d0b45d5e28d338f87719caf2ad0a216d90d93dc7c8a92b43d376ca3e4341a6c4555e1367b8fa440c371494fa4884fcad372675b3790b2ec28cbb8a94d5b4197e28c6b24e9b0ceb52564aeb66f23693afc1bd1e4d8ac80ab248ea227c7bb8845c94d20c38bd4533add8c2fd1628c8ba5693d6d06452369188f20cba17e8323c93a6e9a07bc489b45cd3510f731929e5b22b7955649597ea88bf2b6833b97456d15186b2719693329ca30eebb175496e21e6b6cf8f829e9a929f4912fc6f11e2dc9f489e55e4b5254f5570fec32ca858f64547b61a0c9e95e618c218639256619a3592b709389bc5789b538630c64ad0f84a6d9e26cbf5b9e50a9d))))))
(br 139
(br 94
(k 7 10 0x8d16e469333facc9cc4c5594635a6e8984ec9c8d106488d254682469fd66d111a8592249c5cd6f378791f33cb74b4899673349eaa365132cc518a59fd671f9c9dc6cd0628c7b13a27506c3106a2aab410c3505675f3f852c549d28e1febe52d86b322a4e8fea39389d087a153ab31453dabd1b2b)
(br 82
(k 8 11 0x1e49ba8e7513767a164deaa24eb3a3a0c26f253baec4dd064cc46caeae26e922669c867a36575710bb9d24ee12b46aec99a730b50d343f852ea31f9c8cf47e56878cf47c47d2d2c69b67db496a3f5123e51d1b4e65b0b4190b4b4226998b3b6a350b8fa249c93996cad774126e43cbba08aacb537d89272aaa3cb467cdca0cad0a55c8fb4467a16aaa1e772832b4c92b14795d5d49a685da16a12ab2d08da8c7e7359)
(k 8 15 0xaf55c1ed9e5d89b85d645b49cd450b8f90b26eb341232aa91e39a460f6834652b639195da5420eca10b552e8b716620cee95a14afa696525b551dc93caeb29d05dd966e4b4d1a3895c7c9ba5b6b25757a291f0af47d6b519c852e669d256456669b09b42d225153322a26d3b2baba144ad3ad91b24ad594e93307b244eb37b289bd44d92267b55c58db32ba292326e54656bb92a842ed479b859a26b59c8a8d14cf09b67a742cd771524647b6656afa69252dc99acc4891592a6c44e4a679324952b2656d59892ce52b4d89923c95a8eb6accab15d44a8f5728b392682ce8e9cd450b34c7c4d835aec959a53a2eca8c968a51cbb8acb42ad9e246ca21e9b8a90b26d4743d2b4ea144ad2367913574495668928b2b5dabe828d)))
(br 145
(br 82
(k 8 15 0x7b11a85a871f4dd764f89f29b5150e56771435d93e0ce67a24a8cac448ae2925edfd1f33d0e8e11fa88504bb4585863a1946772169fab88f942535868d177439b867d0d3793a0c42e9e9b91f137a4a3e89031cfe8509d3f9172d2988b6892547d1275286938a694d7a49cbd24f2d29b434dda255d4947d1283a387b22c67a0d134f90b0ea4ca828914f4de9a775d9252b2a0d0c517124b6822869a8d0a0907475e9414965a143a3d063e7f95a9c29e9e9b88d42d134f95102350b57acc542768631e831f95851c7e1e8f)
(br 94
(k 7 11 0x1b299cdca0a7a6cc4c85a7aa0c7c89842d4e42d9f4f2a33741d8c214f21e54610ba6b45064f42350ba6b4453cf2216a768a0e8650c535a22de7aa79b8b2d0d4f2873d8fd1ca7915284a99dcfe2ae3f0f23e23ea3d154e43d3a23ea7186a9d1c2668b7128b592a61e4af46d5c51d4e51d5e51cff4da88ba9512869aa9a9ebe55cc70d6534afa394728ea6a0a9e872b)
(br 76
(k 7 13 0xb1a8ed1274879378ca5633d0b5aa84a39659babc11f33a7a6e14e63d46575712d47e8a4dd2d21e22d1487a14a1c54ee053d1577378c8af143a2d5c516af2d22a5468b1f958bb44c20e563bd5c4de324ae8b1f5a84295f4d15f312568a90b2d4e87722a3b9473f846d5d53a1caca7a6e4deca286c74de3f194ad64a8957688af448af1348a2262a4e895b443450687a562ea750a2274f4ad6b41)
(k 8 13 0x8da449e89168d1ca3a7441aac9ba5628b4f4dc57ea32b0ab418ab48a56852874b53b645754b4254e28e51e56a7266ab429370a7a8cadb3572862ee6e959371b426a2c8a558a72ac539ec858fe5953a8f3a94743c29e8f2b26e47a568c94743d2b467123649e94785e146cd16b2454250a257474cc4dcee4dc63b3ca795d464aa11139e8bb51e862ed479b8a295fa8cdd4728ea8d5e56af23e42ca7a291f5a8b89dc8f8d7251435dabcc62128315792a3c95a7c2263e4f8d123d0650e56a712b8f92b53abd9e14f5390b5726eababe9a29c2168e23eaf430a7abc7d5741))))
(br 82
(k 8 14 0x15155445ce455c5fc9e722fca7a3a0c27c83a389914755d334b1574cd148dabf8128651c92286cf608a12fc5f9d4832ed335104cafe8e8dc865a55d5112a9914253cf60a67f53d1c3aa7cc498229d32bb99d9410699a389f2ecabd2cabd1420d7f479688dc7c1e64f572ab2d9cd642fe8e13a7f14353d1cb9aaf012263baec53d363ba7e664851b24f57106bd526734d060d5c5ed1e3e51c9f2ee4251c57e27579995f10a2ea64a1b3c4d99e9f2ce9c8cf312a7ab8a72668e8319e4caee5b41)
(k 8 14 0x23e9b09b55eb32715e8da6293a9aa09dc96a664b56e55c9692d5fd664e4cc3a90b2d3ba74ab98e8d8abce54b51e5a51e6220c7753c98a6e4e95147254b55163e2af3951e4e0ee55ec65dd154712b399694330c5bdcc53d7d4728a5ace4a2a7220d4e5153989c9c29ebe51e865c485173a2a862733a68abcb547099969474191b48d945453d8fad4aba8f1515e998b9ab757969578fd16828d09da684accf1217eafaaf4352c8fcf428cc39e8a3a2c9c2fca74eccee208596a4e4c479454fe9d15b96a6255e862166651a9ca1c7e8e0aa2bd1b4507b5fa54535452851a5542be26ba8afa2dc52a759c91b274274ff3330c5b8c74595f130bf45913579471f488771558f92da395551e4e9d1274e823d1e86c3147a1a8c5347b264689ac96e251baa8a6d55459c8b3c6c2657eb3a9b43a3a9d06bd))))))
(br 89
(br 90
(br 154
(k 8 15 0x55618ca30ce2830a3349564c93e9529e8b88ec5d37959592648fc9d4528b750992562e4de5763339532649f8da148f92a47eb647c296575b25537a895747e4a1dc87a46922a28798671ac8ada3e4ad49a8a1e836c846a0c469dc47e1e6523e4aea247e1e4cd86714ca742f93aa492a6ca2a2548ccf515879338d826e2a9127a4d93946c9eb619d1b132770ee8c9a28305eb663693cf43668e8791948933159b93926446883525193eb04aca728cb463e931062148d2a31d10a6723e8d95b51e56833891d0e2aca72a511faca728ca35a2a70d9308a512a46af45291b173889d48895cdc4dc8d37c5d32bb)
(br 136
(k 7 12 0x831f4abc748f88fa56bdab9328baec8bb0c95a664ccb0caeae1327729e3e20c448eebb8b860ccebe8d2be8f939177338bc6419e3e5fa6c5453a2b28ed46725548ed468a4e4a5c745ea363e23a4fa4c26db253a725ac5597f79187618e93f5129a4fa3a24d2b27e4a50a766727)
(br 142
(k 8 13 0x6110ace885559c414e9623eab9989728c2995671a18a5ab29d14d3e8ab38d464e8115724c38a9c609360cec129ce31fa881c6a29d23e47d26c123ebf938ab11f51af44dd4625d3138d0c10671a8c9c9b6c893a9d612142a287a7452e562fa9d7a71ac9a44da4e544651a63e5457650d275394349db33923e50d1a4d8c193893ccc46a4f47156be89b49d271f92927879135c45dc5c50d562ae53a567114f2740b644da269322eaf125318a52728d26e2e55c7ea28912743c95a4f51093a8ccc48926565518b8a755c7d020bba88892ad831f2bd1b19)
(k 7 10 0x9ea4a2934153d5f99c4c2557a4e94e51ca3a0c53a46864cd1b1b1474c93927d861396193ed95084e9270f2a24f52653ce44e94e46aa7475ec9c2721dd3b275e84eaf49c97693a3257bb8891dc82cccafa9611293122aa9deb727465862648fa24bb11f60a6e822445e9231f08961c54133514663e499193baed1b17))))
(br 94
(br 154
(br 143
(k 8 12 0x4dd274717d12b513ca0c5564e4467224c92910a1d1c91564f36514712b39338951fca741a1e21e952447f21e9d14541a9eee0fe52a8b4728f0fb29a49b92a3f94e1c6b22a29d21e916c95125642d64f2546731d27210ad1aca9228737318a321e2ad4e8521e5da44328ee8889156492930a7444a3cad7653d59aba64e2274a70bfa4a734745cff411065393a4ad0f21e55e5679ac88795e4ad0f3ba74a74c82e75995d46728d)
(br 149
(k 8 11 0x2a630ca8d4eb69926eada442a3471c496a9b5b3fc54ada7a2a75b8a883212389075b1b337a88974dd3d4561e9d296506b647498adb53ab82fdb4a0d6e8e1b3539baec9988d54f4e4cc4bd4eae28e4e2ea366d3539b89d264bacb484892a8d5e8e09933d4c606a341afa9c4188ea147d53843d3a831f72a42442d667a2149123aa793848a7442922d90c36c8a5419235928261a65393889720c426a287a741bd329caed1a13)
(k 8 13 0x5ba44a9906b28972449224553234b2cf56f4712228f1d13a915b8d11b261aaaa3a0ea33723a476965f4b75268e58c6cce44e5266cc746c93a9199817e924a92241d1e2a45499a45551564b92217d064c4c36cd1ca887fb2891a087758d4746aeeb62451d16f47175b1c54a8aee6f17126abaa64768e524952369d9e9475d94754e2a4f461a36a6b6446aa6bb05328e61aa671255b28a84ab667a939ba9f0f0b74e8ab0be832468e20c2dd3a91aaa72244a3a9c2dd2287a769e5ad535455b454b48a756eb2a4cf66f27)))
(br 136
(k 6 9 0x61cb53912ba992b45d775b2724aa8a53cadc5d2b5dd445d8d9275221b385429392ec914752a11aa7aee8b3316e8d8b74aeae4aebf3d28a52e3a47545a884ca544cd151b1f)
(br 142
(k 7 13 0x23e999e5391b255e3e51cbf430d99e95552e3e07f8f94e79304be0713cd64d954e1f27139408f24cca1a66775853d388691e4fa1263f8fa711e6aa1f4c1a287123ea308f9c4f2935286092b389612fe72790bf20673094ad444b8519c5220d6a3cdc255225646938cf4b884ada4d2214d93cccd3a0ee9ecdc4f66f2744d4eb7)
(k 8 13 0xbb1762bf3d9883c93a9199c4c1fe8e0ee6720d322dd2226f3d123334e94711b374989ed1c5bcdc27b43a3a0d4f1b0d2969454293943c3ca0d2a5954656d432aa5ba8f1b28f39488811e485245334984894734cf53a4e4a2a725de7a1433da3a0d4f2712d4e6ee275862da99a64529e48aaec294f293a088fd1c2ee5b4b0959c97733186276832b2724565626299d6c1a53b2b339314e44ba832b48d7cfe2652b4dd4727333256a3a72a0a8b1f27299895aed2a2652d4dc95c7d33a285dd1d2d4de2b5107f488918ad7d1a4dc3bac2910ee9bc544c547b2b656e0567136530e8f5b4ac256beab85868eaad94958ee8d11ac3adc542765652c9d48cce4f17))))
(br 96
(k 8 14 0x93c749f125449330105f8b9259b9378992744d3e26b472ae9bc4c5089b8fa7749c3c9292b4953711e57a668a516324dcadd966b175d94d26f5f51c9b93992c3c9bc4c2ded22bd2ba38855154d44eaf1d1474de5735809114d48793580a6c5463a4d68e93aac3597688a648e8474834ad128151e8a10b1d8c84c9554728f659ac5e3e8d1272dd4123e49cfb258ea220e2934460a4dc92ccc24e2e55c7e6a4469224a8ba3e2dc8ba1e5d42c744f63a50c1441455a0b2599a7b1144847d2b4288fd0e4b1d12b45d1b358492d10946a4f1744498931688c323e553ecd5329d272c092d49e8a24e9f2eeda274ca4ac998899e844c16da410bb9988d8fd14a991720d1a7d888ab93e5bc44406724f63243d1b45e128d1173091f4ae0249a666a41499a3e47e8e93e0c43d273191f8bd5cb891f23e8d8bcae3a95)
(br 104
(k 8 12 0xa1cd49aa7c92a4c8911f0aba8b65090fe57cae3a81049d063e9548b9c4388aa3ea635113ea9855428713ba3f0f9aa6426c99c9eca26c4e9264d8ab43c833fd46822bc10713a8a4e931252fa92dc44eaae86939134943fc5c5393aaba8c7e3a47c9ba662463e93115388fea723f5915795a2a11ba1c54a7a3c248f883a891f8788fa66715388527438a45269911f4983fd454e15f1f4ae03399aa9444cc6a691349d2624a296e2631224eaae3e12d23d3345494a5945959455da331f10a2454a2a2bba2cce2e5451b5653925653c2480871536a28783bc3d1b45e129d22e4295b4dd2614eab45e3e9112d1231f5386f29c47d4e8bcb57647c1ac9a550ee914ea666a8d)
(k 8 11 0x495332443793ec32a648535349432373526e8dc9d869910246c8524f1126e1e64f354c88115327e6a995da54928919994796959244489a4a392353938489746907f9284d42a0450e3e20c44c964eab8e895cb53d1255584cc9e5648cce22222911594463a809114aaaca993132a666a13748c6c4193e0e3612c2a5d35232712249d331722e938ba90a89b888b9c49112b92a04ff1d2a2a795529f2d2973393c448886520c9396e53d1d879752227c87a44a7ab711348832c298994714ccd5869d)))))
(br 95
(br 90
(br 154
(k 8 13 0x1254dc4ae4a97014e7b3499d36524a3caca3c3d2e851254394d41a743d87b9c90a2367b82885af4c24e48514319d2541a1c95a722f92b5390518d31929ecd295106429394947d22a8ca152e25685a3e2151f439d5364e89b42d594e54ad113714b494eb045e90a14985a144aa93113485b90e3aa9cbb9c88742c758ca449c9615070e4e68a8c90f51c7b2ecbe5848fe4431977312b2489616468a3230b3491f8c934ab94749c778f965064c4b9aaf152ed1f9b8871274dd853110647d113daed2a99)
(br 136
(k 7 10 0x11b4945dccc61a664dcac1824ec766623b334d89995d5c2ab1b9c848a54a7466575f14944c89a9e9e1d4952642ee872652a53cce32144539d44ccce12b394ad06112833aa1c4ad334a8a8ce626994dc7c14f39a8895089ba8c3a8d54a99513069f398585ae722d73989a0e3e26ca716b3ace44d92b1d12b47512c12565c54d29c958ea766727)
(br 142
(k 8 12 0x20e4e872569ba1e12ba2d1ea29724e438b724e87348a8c9cea9b07514e37a9681a68a5a04a9a8e6992a74a18972561651c41c9d4e26e14c6f1a34b40d3451e8693d64694eaf49e943a3abc25c959e9530aaa7667135b8b49835bea7134ac4aea2a1cf4544ced8db236657334d93d09b6cd44c11333b9256ca764f571753049d0ea4ac644f6970b14a3aa6ca3834a1d377341937898a7254c112a53a744ac64a8867438a7274ea49d4a9b9997129418d06872f460aa24e4ea5ecf44a88129475418835dd6bb88835ec9e871f)
(k 8 10 0x28f3d3654903aa84d224e41b652b392664cc8393868d1ca1c7c61907279cdc463a36256624e4a12551f9388fa932752d644b893dc692284915167223693ce54a49c99ce4b9c4c98a4e834cd34a4a62143a4d1e3628f398fd0454e7a283392ee66292a6d1c5aca5a3ce4a39479b889a9e72b78d8a3adc9b92853959a8ce4a9906a1d1d811474a88720e1610739538994eaf451c4d93218b66a2609534ed5e4f05))))
(br 94
(br 133
(k 8 11 0x9d254529e41e54a4ea3f1d0a8a6489a8679aa931b18b6a3b1f2268ec9d3a4b541545631a4a7a4e7952a0c276669884b96f332ab21a788994941a749a89d99d551d9392724ea594a83297438fa44538a518d2a295062fe93ccc99d4cf20634aabc22d2a4b52741a75b20fe35d0c630bec32442e23fb0d3a5454353a0d322bc9d0a6319e4294a62958681236455334e94a285869122a96916586a258d4e2546952a0e934711f4a88ed0cea5c5450c695a39310b305117450be4c6a2990a1a66792992789a554e1e4971d44b92a9126727266264a725687475b830c6d2d0792652a5247941d442991f8e95141a9c12a79246f2689d54a20a4ad44aa94c7922661a5c46ca635a444a911256aaa29d54339)
(br 154
(k 8 12 0xaaa733309599dcc4aac6aa9339cd0cb1a3a52452a0d861e4b1cb4b1953b6d94bead2a9d26874714a4f53a5396f3723a27a9d61915a989c9614aa935199899266a72aaa3a769e9bc9c106912a695559474dc9b93742c743fa8f272c62452a58e6e49e933d4e89d14a18c954ed1c9bd4e2b0f12a0c7378a8419fd4a4cc59d27c1971a38a5d1cfe8323a950c3afa8f374e88ea826b1516ca725a5393fccc4f70650e8e3fa0d4f2b141a38a728ea5958a72929d11d4e98c47541a39fed62747f13a51cfe83b987f1064a98c318be8ea631f6ee770ea4e9395b45dceb592cabbd14ff691b2accf6862745593a9509d48d24428753c93a273773fa9e671f)
(k 8 12 0x2bc49d2210b274aaac998990d299a164e2645325c679c88514149e8e7f41a9c39a629684ca46662c242cf533165a1a66a9d1e4e9d09da5835ccc1e53a6ccae8e2548344c9ccce3e09544d3b3d0832e69d14ed9958a71334e94a778f9fe8622697226a711b52d479b850ee2851a489a467a4dc9bc4e669d5b91f106a507d6ca7252d2b3c84ad466622c7f10a3fd0d06a70ea2050a2871f366b22b28534850e8e99d343292a853ca764f1d26695883139bbc4d338f848c4d330198f6a7276a6a0caebe4e44869f3d27b1b29e13a9157c286e24ad5e27335b9391451f532273534ad44a589cc4ca13dc7c516a24ecce4f11)))
(br 96
(k 8 12 0x2642656e4d92785a242641331144c2d6e177310bb4cce51150844c75052169912b31a055e950699992d29b338592b1cca4ccca4d4e6a4e44ccb495cd51d25a2932da39490c72d9ca3a49d070b2820fa87106a0aae3a28e1dcf3390d34910199906999ac7cfe50c50d0e2832da3c2c92a1e47d32544fa2bd090ee28932794acd576a52568f899aaf1d808b7296264d66e23f4311daba3695cd61216e93892aae3e0632eaad0b1d099c4d27abc142ee662065711448a521e1960284cd45dc46922152d25b0b2669b90b41cd441c45329d)
(br 104
(k 8 14 0xfa5347a3fa648f8833c9b220caf558a74dc95a8663127968ee8324e3e923334ccd48491357893cd51f2bd562ac2c8afa6d648f95e793a8579e414eaba891284c95031d15e063a19dc9c94e489254ec9e3e49ca147c80883a3cb4a0885ac9592b32d14ea3d0532690c64194134a24284accb4ff398583f936a742c9691f42d0b5926655d0626e6e1ec1dd0b42a3e93d94a1abf1247d0baca6451e568dc244ad1f42d5e96ce66aa5)
(br 78
(k 8 14 0x16526f252a6419472b2b78dcb448a273329a87848cf4a9a9d33186a9e5eaa50d3354e8f2728ea6a4e49d479692728eaccb5314cc2c3aa7a5c66ec4893d64b891234cf50a52c79224a1a677710f5351e4a5b493d5c911e44064a48aae81a68692669392534a1c93a4a1350a815390b26d5e43c99a871f10a20c40a9e9a1e418e868992c9d571d25a112ab113652452b9989b236b79ec4441883939118f88fa1d5e4751126e75087202a3e0d5792a6e4cd4e692225c63a791116191b39a66915b8476874711da9a6654e9f2728e54e9f0f2864a9333497350c4064a53cce3b1f55880d643493320d23610aa29cd2989953335)
(k 7 12 0x12526e9e8b22ac7f12743975224dd21494eb1b11399a4b630b28b2868d92724f219ba662c31b9aa6492a1e28e7b8d8a9a8f2d12d4b8972450f338583d9d491938a3cb53149c3fa66938539fc53aa69b28f0b46d2796c1455c8354e722ee671124e53831abc3fa9ec24ac83079ca8ef3354e0254d6f98cd53295))))))
(br 104
(br 90
(br 154
(br 156
(k 6 9 0xb7d8d1b137251064bd6c2a84dc2c54f12c1caec60bea78da342e6978d8add656957842d5ebd4891b2bd4b8d11f53c8fd6c95ab74dac89b1274aeaea747d4b51)
(br 140
(k 6 8 0x286a5a4456d374d885d6c8dcdd264dca75785550e4d9c443caf4da163e7503499d1b4291b474e256d374994f56e3e8d)
(k 8 13 0x1c419d1bb0a14a189320c9b9bab61374d9884d92f2b29e8fc9426e8b5b12e49cdea27528ea188fdd68a1174aec66911fbad14868d945a6846d4ead9a491a5647d2bbad16c22b6692c695a6e8e9c6a28d145429254c44ad37453a88f91fc392bb191fa8d151a56c910abc2d33ada86246a72466f6313e4d89f26c4d89f41a35b221c3a97a2f50e7123e52a6c27d5f6ca7a8d53cac4cd433892747d1a20ca7c88b19c4a2ac660a36b623ea79bd1cd36905da44e24288315e9713e2989b3dd3420a14ea55cadc7c488be3b91b8f9c49ea151a1373a85146d34a295bb189f8da1411b1d53885a36da0855e91b879b95152eb6716c8d94f42366e11b2bad8add8e1658c4397cb18be572368faad4e7111b3667a4ad0f8f88359d5b85a14d359)))
(br 160
(k 8 11 0x29cb1d0c9b08fc951a20ca724d4a26e8b510918590b46cf48594742d5e1c6ae2f31d15f4311d578a749a3f0b4091f2d34326cadc2c56e16b48932bc85a171225528a725c8592bb4c7c6264a9346a248eace878bdb18be28a8db093d428710839b8d648d8553d445390f42ac33d34d64bc845d3685a4d1f21652abd120bd30b59474b28d14e4989214e932bc728119d053a275747cb68d8e90b2ad5b52a26a339)
(br 142
(br 140
(k 6 9 0x54410351a6cac28c9ba8d0c5192e4dcdc519361364899c5ad39469035153c7c28ca78f9633066e9314e23e939b87134849c7d02af)
(br 156
(k 6 9 0x49c60ae61824bd5e6642d51a9c4c3054752e16938539037d29759a8c7c6c93654e4f3711a5eae26092747d5612e5596cce937b8927559d6ea156d92bcaec7e4a24e8fdd4c12be8b43)
(k 8 14 0x93d14aad0c9bdd493936a193d4decf4d012d0d3d4694b23f434087d0de8128e24f55a19c71229d4354d4705f1f4d22d63e9a4e33dba815697a1a4e54d367528659e4e8192943136a19d42f83dcad4e8d12795927a1a069b5109721e8626e754dcc49b9131759ea5635855d0d02711464d8d649d0325a892509b929d66255429eee4da8649e8a2eea7a3d441c6a249d1324e44e6698a8aa74dcef572262669b9ba4ca8a1642c754dabf1224e89d84a3957938932bd3649ec249266a3ac247d5671bca24408abe7424f9d46cf5371439bdd44dceb553893718495a6e81a689126e8d1475151b61127545559e824e4e752359e24caf85d3442d4bce8a5d0ca5cad37ba875aa9c4b20a795a34d927b6114393a6e51cab92393cf537da9c4d359)))
(k 7 10 0x131046da50b9ea62691615a68a14f7754e7a1233d85dc4468af94cc1127b69237185ce44e51a9388d927586ee546a6711632be8a859191715b85ce54b59081284919c8c156d4a1519cc9c89ccd1a2a2a526e5467215151a0d376c9738ca362e137a2a344684194e9ba35b359466474d))))
(br 94
(br 83
(br 154
(k 8 13 0x1466916925e861a5465a496d66c23512384d346c8ea1a6ea5665a7110e49d2b2f87f22caa23f1d426a339236aa97749c93b656d0d993d1509a394725d37212ac8e21d43caea8db651b9b0c09a545b493d8495b3653dacd4cacd06568503d9c446966b2544388d91c657598e8d91e66248c9e8f61eea72b28e91d36129d083a388325e56ac91b1591fd0b2b849090e3519ca9426ea1c8d76365519c8af87b4b951a5ccc1e4873882ad451f46c8c1ed1a4c4fea3959272a25b24f450349c4f621d1aa0cad0699)
(k 7 13 0x41d1c2aa62791762f32d4c506992aa2b68b296419fd4b3926242e9e9b81a51655d0ca1a9b3727aa28e22128da69d4584852364e858712649711a85d36869ba0e8e234ab454286554cd157613315283432a2a1a36572326242469154a89e43f8f29d0f28491f4dd4b9ca0484d94ea2965592e7f2728da287124f591e6aa4245474aa2ce54b1d))
(k 8 13 0x4d50b592451d21691926af10246aac46a164d63a4d55e475567d216a1137508a18be7157c4c8591716c792648fa4ce223f171e43daed3a0febb509ac46a46859154e8a512d4e6ae8bc2c2ee46a7d0d5e4cc4e66a50d4b8e8aad0eb22474b4cc1254743bf9c4859434e8a7c2d4357c4c52e164e4519be6b5b8f852cd48d23a93142bb1239a935177231396797741a1abc177233191d48d1738a8e6e771434d6124dc9b8e66721d32244873c8751fc4cc8d0b50867cdd2648c2654b3511d959fd2e1bc87544a890a1b2859aa343666a45d1a54535a08718e9fc9a896a1535468792763b270d92094707fa3c765610e4bd5c4bd1e46365391e48e91b2393d0c2874126a52c74e2195351b24ea151b375184b66b471b32717629487a3c8d5683))
(br 96
(k 7 11 0x23c930e648e26770d2a092655c44ce44daaf45151a2d0450c92c8c9347937358faac9baa226e46509a2a4abb91a16a11438e88d9a91d449352ad329d117a2849c7d8551565a0841a4e6a57c95a474315b95843a8b2b80a8f358490f40442e028f21e770771fd365592744d3749a0d3244ca126b2d0631cd1e284af27cee452f280d8c20e269b855a6c8f1dd018fa4c9ac2420d4d85883257019aa6672a5)
(k 8 12 0x11d08fa4ce33542c15516319dc42cf64747b3b8959d4424eb1d4da743e945496a284850d0b2cb17ac9d4286c61b28fd66a22b35150e5a1fc9ba5a831068f8bd1426ea7918a8a9c7395891a3c8310e85a46a796850c96c8eb2a2a9e3f354c8849471acf2752b2256a79cac62463ba3ea73ca13354882064a3ac744092320c8f4cc2c9291f4b43ac8d32226af0772bc81a8a248fc263b43132264ea23a8923b0992a341ac551e498849d34f275ac8932872d8488f0d623d5f2d09153c7c934ccd53abb))))
(k 7 10 0x54d3312a2557612abb8fcd49d24a0a6c38d88d54d33898b709d47b0c4cd2abb85a8414b2d4c53226d4744c3bc6c4ca541dd4d8d89b536268d9c84c93346ce42674f26d459cacaa515757e668dd3616c1))))))
(br 137
(br 89
(br 136
(k 8 12 0x4f49996c27e529ed7c9ea52831175489fc5e32515495555710246a9ebebb13dafa529cadc9c9764e44f51abb6a93312794d5457d6f3d60c14b88c12669edc54d4ec74a495f9e9492934512949d54afcf5aa514c113a3ecac54a32bb17693106535175da34a6a529f928931dc970a93ed363ab515f3f91a4cd4513382d24354b194a3ea8d545b9091073946cf5422672d514a88d9a2a735505dcce0aa2d2457ca73f9394251a5bcf52a2675f5444ace48316eafcf572bd)
(br 139
(k 5 8 0x2f42b4914e8772b4c149ccc499124b44fea3614951a1135f3faeca0a7e2a63e948b75ea0b09)
(br 142
(k 8 12 0x852544a90a9d1a2a51375289d204a523eabac57e26e8d2c42fd37aba75826316e50d65544b79f87910a5694aa9abd34608b7429372c54b29165b589cdeea658cb0dad5d25b53df89b1524de9c99ddece66c9712a404d9b19ac566ee4b4bdb58aadaece556bb3329d6e50c9b2cf371122f67aa71b29697ab79fc14534de56545b3ac65542f5265dcf4aeaab1fbb8a8937774deae1b3411716cacaabcf45b8499764a9833d4e6ae12a366ee939bdec2dd7a59d3917a5bcf5b22b449a5cb7abd46a70f)
(br 148
(k 8 15 0x36493d7cb706f4666e24ca0d5caba7c19d26a7d7ca9d5424c7fba8b6d4d83451429ea325893b4d938509fc508aecf6ae895bb545ea829b89baf662292a5085296929d24e276a249e62bdbaa9a16eafcc4a896f54d36d1abc5426c49a5eae0fed52956f250a9ab96e14e5bb553a4552d29ca109f356ae5bc954a50c52add7b0940426448af49ea9c80901aea86b4a7ab7af8b5264bd10f52512b717aa7a796527c3ed4ca1aa73109bb293e13ea11f6e33d93848976a14049e97e13abf4f5764f48794e5dcc57a691426a85ba857b710835097a96b066f05)
(k 8 13 0x26e48d9492d042029da0a14a4a4a4a89d42a045092a990febb1024ce6e3f93315b2d4693915b152be9bccc4491a2724fa84fe14944a7d0a54cf56ed524a87a724dc57cc62a26e4fe4e931429f9e893a7d399988aa24b7927ada669d5f976b52022dd0924f599e93111a3c9334d5666610198cdd5e57c7f0999b8febb0ee9ba4e930d2a0a124ca765ac126e999339c94f54e8a25b53a484e69333508999dc4b5278a846cdd2725e66935686cd4453adc53ce49b9765694f50e732d14956856a82b2d654948a733312210a83244a12b6b224ca79cc9e7a26f5543c2c761a0aa63e92a912b4bb1655055aa497f9fccca9cf662bd)))))
(br 92
(br 146
(k 6 8 0x9d23450e2a2ecc98f85ddc4285774d97a94aba5ea089d2aebb2a25bc8e9b0f1414d95e26c8d14e4d9b4a93a86cabc4695155c4489d33cfcf6bb8b88d2a293a74574a946a9e9b11)
(br 138
(k 8 15 0x2ed63554b293e2f6622b44dd56435317a51555b3ccc2fd1659d314d93e16c4c516bf13e5654dada0d5a1595965a6cd7c5153dbe873a08a0d86cabd2929685ed871214d5b56d36ab272ca2876527ea65949913e53d7e4e99d5c23f595691f5654a2dcd94b557594a192daca944dd5e4dc5dd4e5ac908d6c86c95ead0d14fcb6ceaed06be0b74e85ba750b5726e5d895638bbb3abaa18ad4dc7c217573ba6e5babc2869580ac62a75faa8c92ece60ee4195b414fcb5324dd2710b49d3a8324e7f15545b1c274995561eb7216af5e856eb4d12c6849a243cb7ae8d142d5c27c9b2b4b2265a2a9abb2d09968abaaf2aa3990b459273f88b6389143cad5b95ebda6cbc526aecd94150efe25b5f14517b49bc94947d5ec62dd1f57c958a72dec757849572929f2de1f23)
(br 150
(br 86
(k 8 15 0x26c538b729c593b8fa4e6ab5715e53aaf1f14eb584fecaa727e97a7ece04a932775791e4fd5ee65b11e938a526445a349f53d7c5b95e4f91f23ea1d5cee0a4c7d43ab96c530bd2c55fa1a3eb19719ca2c2657a6b538c729c4c8a5a4d5d1f2323e9391f4c4c92e2649633918c1f89d3ba65161419fb1d1ebf0758f8775d91f0ef275f93e4e415c75b2a94459768d2654e830c7ad89f2cea729aa0a0c3a9165396ebf9f91f13e5b0ee5354e83ab89927ebe4dc328b7aba836728a7d15e2349ba6ee31f04d97683b2975a0d0e5f01)
(k 8 13 0x1312868f98e2fc7f4a89d42aeb71050e25315fae74d0ee4c97e22e7722e9957b24a4a3e5564e48c5970b3f29a5c499b2d554e8311fb992f31c4c90628517275f8509d56e083939fc56e4e9fa2d4e234991172ae773aa555f39139366ea1934f2b6165b222caf58ce52a20d331069519345b092b4e49d15e6396e952867a312bf5cc4eb248317358ce449caf4ab653d1324e8c71e4a11719ea74ea2755d1e458b1cb72bd2b51aac444c97e55d5e27ea7419652945f96e1d55e959c88b2bc2fcaf4ace4246959cd0e3e4e52f2bf1112b42d067b09))
(k 7 15 0x16e488a72de7e244832b4771065148fad7715555a2b672a709197ead5367ec715ab7459392b4b757c2c2a5163f9554e98e4e5632b7274fd6e4fd5f284aaa754e14d4ea82b787cc457e622bc58b1c4eade5e4bcc923e95a168309266508a9ab8a89fc489428b6392b1dd5e48450a445cd43395b8852a31f11f546aa830bac8ebf2b11f45955a8ce54f11))))
(br 95
(br 142
(br 135
(k 6 12 0xaab651f0816c8bd4e9765763f6d23e9b2dd1913d5e9515543baf6bb2f24a6889daed5ca087d9e85a93ad1162950b56c87f5e9f6a353)
(br 136
(k 7 11 0x1539fa5e891c44fe335d10e9513d17743d467f1f152408c62a35712a54492d4d533f43a9a7d097a88b55495127264cf52abd2ba2a479326a20fb570bd97cac5465f711124d85ab645adceae53a165bcfe7a5b45a9925cd5d5c63e2e3574fd1e2e73faad464a9d)
(k 8 18 0x5a42567e2e36954d463e2042c67f1947ab4b6aa2267512a33f8f91ea5053cfd1627f554c56e11598d4c99c7cb8a9b2f0a755e3e5355f3fa8a7456aba2b67a54cac8ad1175357d0c528f65e891be9014f55527b991945a9ec2d63e9127abd3a8465555b55ad912a4eaf6a21b2ad16550e3e9d45ddc15b438f8a596858a2d7ac70bb8d287214af5a8ad27a56ce42965b4d5885aaa4595164ace57aa713a42a5a1b355438b2a169a10a8b5eade7f0b2da4d96ea1aba1395397743a98a8d55371b25b89d366ff432da5b89cc96875d2fa0a99e9f453ade5493731a8897056a1c97a8aa49ba1d4eae13a53d5c2756a50d0a29d36af1932d0b6a873d54861ea3432873d5a93d08f556a3254eb644c4428b538a733d538854eaf67f05)))
(br 146
(k 8 13 0x49c690eaa127a852aa9d1550ca84d0d314eb24a1a621a5313dad42a4779eaca539774d1424feaa32555a18c90c93ea7456a9e7a14e7b15e27e9e9f5b2871fd77531554ea7a0ad9faa577410524fb5129250adea6324609929d2caa4a942de1ea1aaab5a794356e3e5ed5d0b8a76878f152b8a0ac7d042a49b82d4eaf291365d93aa099210b552854a32427652274bba6a96132f11e0a1abaa576274bb52541aa8539ec872843aa3223e8754aec2a3293e93aa6d556b11)
(br 150
(br 86
(k 7 12 0x13959429c775e93229d075b2a62c5a74b933163cbb0f53b2d7c4cab210f53283752ab4d2e8bbb64c9b283aa1c8b0bd43ddc45a9a22d62a72de733f099b884c532a4a2c832e8648d950aab5314371b28555175315545d6e732715b4f4751327713a3e943272dd160fb27418274b1aa975654e450d749cd252e28a52a86032f1313a87d4c53a2a731ac85ec2d4110122ce3534c93f404a72ee723269305)
(k 8 12 0x284a692a791755952ad9045a553ac903fa554a12b554ea0cad95515545d6e4e254b1a84a5978589428b29aaf9fce450c7f41850a94ada7e97a567295c244ad4e29ea8ce47d24e49eb64bcb1a895b5dcb157e7a0fa7520cb6ce617554a8ac9e45b559aace4aaa669ecad431112e5374e16398d4eca2b755938215065db46522751f1767d203550bbb18b1aad755397c544e4b21ed763a9014c8267479520d3a15e9d292a56488890a9d20ca18a798943395e85da840eb3f49e164fc7f5da5425494dc6028521280a6254f4612b0142a758305))
(br 138
(k 8 12 0x504b71435e943a485393737095a893757a9cc45baee27aaeaf6be29a5e6e363abccc226aa3d8ada0941b88a2af4ad09d5ecc6a72713da98a7988bd27b7799856b64244fe2b4914393145af44c55a5854daad4ca2a7a536935b93c2c4e84ed5ca2af44d84daaf49a9a167d14e84d0da226caf2644c8a70a763a64e2256a73eaf4ab95b57975264715ea76625754d8cca416f315691f2bd3a49cb71325a95ad90a6d6eaa3ea1422eb613a7113a589fea22b5315baf61e0b7b1af4b0a82d90952b49ed7ca0d6eaa27a5795abd3edc44a8b15685a962912b55e1229489d4c9dd3d5ed76162c46493d58a7450d4d68a94a18fe4f49ed7d2a3eaf6132f)
(br 130
(br 152
(k 7 11 0x774ed242a7574eabc157a9a749e93a955089557b04a9854d947b42c2b56354d4c4d92a4f5533f508ad0ad53ce55e18ead1655dd344cd4db1a1e9da4ad49389fa6445ab2aaab49fa7a99ce54e4254958448a8455522879c53abd)
(br 147
(k 6 11 0x216a9d1453ce49c89d3044eb66aaa105ec2eaa23765a18326ab6555d123e90f216a6ce54259450eca951f44e57aa1b88bd0a76c97b7714e4e6b610a89a19554e543659fcf4a0a662f47d28616ad)
(k 8 14 0xa7a7eb713db794117a5bcf54f371534e98223626e1f533e855d8250c7d5acf45290a2ed0f5ad25122149d13a275822757b5516a5e89cdc55d57e162d48707f4b8fbaf21e4ed6ea73d13a43d6a5e90f448bd52d25432911e5154253d654e5415694d5ac85951306ef4f17a183113da16a0acb5f9e863d3c5ea82b2cdca0d5eaa14345274a893a2849d608a1ce4bb5a89d5ecf4509b22757b55ae94d1395bde49cd8d6f0f6b7daca19434eaa3770c92b6a24e965536c74f16b17777a894d5dd41b1d5e922aea6a84ce97aabd0caca925ec2cab97a2e2ac8ea5da873aa695956d94b28bba4c44536be2ed8e10ea926d4e535552b56f450adaad067f33)))
(k 8 15 0x5eca0d74ad87134b729d09512a854e963092728f8a915a8f95b29c970a13b92f772de9e524c9afa2c0fa97a7949afabc525393255b3f908ad13ac927f390c94a96aa29449f9522449764c84244a19c8c7275935598c2c4c53a25c97a2c9d548a15b8c922d21284a2cc4a2a735d858284cb452568584ca4afa56998835155f2ba64c2d1b2bf2baa8aaae30b8f90b2d4324d92521edb3554baa4b1256a73e929564276aa9112e2a3553f897565453a9233913a57cfe54cad4311))))))
(br 128
(br 142
(k 8 15 0x12a0a943a557650c951d55e9d04de86775791f50c20d0ea92868fca582a507716f674c6ae5c63e21c43abc23f3f47b1c9faee42cb14c4438ee89abdccb6304d1054a86af609195d8b16396f71145549432a5930518e0a597abece2bcc74596f4d9b87d10f1f2628fb04438ee1dd829f11e21e8624ec210bab88da1a1e3ebb1365491f2332d60b1d0628a4ad5d2f25e0f285ab8b14665ac707d50ec24db452ead087568ad5288fd148110e9512a9d688a6a86a512d8cab562a7)
(k 8 14 0x176831075b13e295412350e53863a3ca7bb88729d073f0ea505324e69a4e4b6324a6aed06504b2aa6c94bd5c2ed62a689734443b053e09bb8aa6972c2bbb2d7c4c9a22944cabe4f09f53d7547d4a2349ba2d5d921944696e4dd5d6229ea49712de6eafd5e9a14fa1a945c5b345a0cbc2574d4e89d5d84684ccc45466e234834cc7d36c92dc46893afa9a20d32bb1311331f4d896c654358b1d5b1512a50d419c9329995326ea9994a9a6e774f444a7a4f6b33350855e7e0813e9c6a2a1827e928123d434dcb450d3659d3f332ae9b8a94f87763849d4c9f4dcc59215f39137bcab215d34d667a11b5d9cccc4f50a55d3b2907b54d3b310772555d4c937137b8d4d5d9495d294959ccb423d434e65a59c5653e5b09f43d7d379982ed0e499375315255d369f98ab58305))
(br 132
(k 8 13 0x45c9f29c24a9d2442554396ce63e24496a4a9d94abc21d4e4c52f50d3a0753ba74a925aa7a68b3cfca950e3e29b5f1dd77292a2a9b17ad8a6c5ca794aec9c9064f99250d5e18257ca64aa5025e5e9b4e8775289514e29b679792938a7577150813f93d3b8835bc872353a272a6c5c9ca1c2929ea44b9ce6ae8b9dc4ea7a0ef5785d0d5e27e59686a6cb498a0c55e5a2567b39286a688541a721028fcb51b2310a5da723fca54ebd)
(br 135
(k 7 11 0x9d27a908951fc5691d92a36a28c9dc4e8a92f8a1274ee0de3ba56524a11def72f41cdc649325491a08d5693b512829eaa44e9523ed4e3a276528710a2d6520eab58a82d515a8a32775da7c14ab58a96d27447d4f5a9832594894a749488d35b641414e50f6babc7e3a9b)
(br 158
(k 7 11 0x2b4a19365dd7c5e9515663b3f2424551f53cee23a8fad48f91d5a9dd377716a20d5a4fc9c11d3aad4ad4395323b7329a41ab4ee4a55357456b26515d9871bc56a724fe3a871538ea5a12a512170e7757854ee71d4fd5ca19714e63e9889fc7e3a12a419d48fa355a525578a898a6763131ada333945454543a9a3e55d6521c932be7f1d5a9314742850749242b69578e92798ce57aa7)
(br 150
(k 8 13 0x8317c4ca2e419dc9c91d528a556b045255a2933f49d064fd275347f9ca9c93915274a24c895295829f1364fd0e214a8a1c9bab939539515349fce48710e4dd5ca729a9c8be4d90e21c9bab8ad4e54f95309174bc125518e85b56899286a8a7593573b853cfc50d5ea6af099538815093a272534bd19568a75244edf42654e5f1194988ca354e4c87720d3b676a858ea6a709d27ecf2f1513b87d59ea659d3f578a93950c50ddc2845f91906430d21449f3b87d4fd5fa995d2b51b612ae48e7ea1c7d2abb)
(k 8 14 0x50ce4989319cad4b193f9c9315ea9c9f9794fd1755e72af143909579499b45d6798aec2d5365463e1d4b6af35153449a6c5654d30abcaea62238be2a2acc7c615793e06154d268fad53687041a1d364fd9c9883addc7b21c9ca86b58f8a6985535794d2548f943bbce57aa79f89b27e528795ea9c505519fe1c2f5ab71167acaa25468648cca89bdadce7254666950a6c8eb2a094d9982555e1e54f230955791f60dcd439ce145e6729985794f2361e876d17d545739cd86af1d1419994127c5326d0e28763292bd131a994150d5ea4aed4e16a1264ed85764fd9e5e1073113aa8ad4a71515aa7e4e02ed4ebdbc85356a9b586cf4105d9f551948a6d8e67492822eca7a88a9d265299d0eaf15)))))))))
(br 128
(br 86
(br 142
(br 143
(k 8 13 0x13f24ca193650d4b51d143b946950b651e96d12168cafc58b1c2c50b1155d9828d3c8958c8a52c512286a517e2868f63ac4468774994b11b3759b44c771093609335f98e750549d506465511de6651450e8a8d295760d67311c4fecb4b688834cc2992a50e8a5d59446a868964853224a58a74323231c46aeeca31cbb4489b1f931515433ba0c448833ba4c3c93f8c9cd828708da3919192932a37328eb39f8a0c94a8a3451443d965a97c6463a6e9628b1926cb6945a094f5199889141b8ddc23576a725ebfb1ca892daed1e86ab125ae95da58c15863217e2acbf43ddc2c35d4af2747a882bcab64d74bbae2ae977b0d142ad7bbb8aba3d468650c9310aa330ea597f47146a2cdd533b)
(br 149
(k 8 13 0x28a27c9ba6b24a594b52aecbf28e59e964b8c91b243db4ae90351468852ba4aa34818c8814d823582871d5122cca34fabc4d96226d4354592286a8d2c9ba6db251459e9b37167a6cfe332d08d28d0a10a7936442aa4bea4a9bb68c914d64cb45f8c94db66a2364c121c20d6146d4460a4a438afa8a6c5788f42aa53e286a995e870d9468d954e877144d5c23345b0854889a1b249689550e8ac14291550ca2c65633b)
(k 8 12 0x2149327eb314e30c9336460a144ce9b895495d0c311f65a5dc46ca5a42967a5d3633371719b8588d63bb24255831996835a6cab2aec708d4d9664b556c14288128a97b24535479bb055e53447abaab6cd0c4cd6213f8c8c120ac9578a6a9457593456ce446c840c15922a4c99ea63652ae4b94e3648541a26864cd3d1833126658d33b3cfd7f0b1611ac42cb79e9633f2a32f5f8b0a7f512dc4baa5661668325c429b2ab0c15594e2ad674710a2cd5f3fa1857b04c3162b724a648af609772de763057fa3d0e6f1b)))
(br 130
(k 7 11 0xc31c4a193e9b13e54c844cd3e549332a73fa1c9423d524dc3c18e4bdb498a866590c2c96a7a1ace254897a78a99b8a510b52a1483a1c6c26e9b1376d1362966e55d0ca8a9e5b6962a69a2368e296a70f9294313d4b6daaca86b3266418ca29483a1a1c7715254543ac94352cde36c1)
(br 146
(k 8 11 0x9b50c8f91b2f71fa196f3b286879438fcbc28685418a19dea648451a66a1c7c25d36ab97851e2b2b1471f23628e3ea92565952f15d9ba8cab8fd0e76c907d1ad3e5492d46e86284b310687a7c25cab8dd0d4a2a4548f2d10afb6a86c90ab4282a66f4357ae51a50ca90d19bc6459a6e50d9250d4b1b1472e62a53d47a193f54897187378ccae762868315b90a329b15e20c97a1943908b98ccac4de624c55252854d5ca146c3e5f4d10f4d91b548a3c6e860a54b6871f1674c61f4d05cc7e86ab978a7a6f1b192a18a5a8a8754c7e7741)
(br 150
(k 8 16 0x42d1508f1714590b435c8952e53960c6c5c890ae53250e5f1f2862be8d908b2d0e362fd4328ea1c6cab8a1db557a38a194649dc42ef43c1850e8b71546ae7510649a66cb1f8581ad7f1b08352da351a66a19434c9571f97842caca1c84a1c6e76c913f52e320a23a91a851322157295172a4d161626ca1c7e5e51452c6d1522b199d91f50c51a3447e5e9b6485cc65151571b051d0e3f2f0b38c8a1a3ca9ace373bb2ac42042aca1a7c85154688d266ce95715a1840a36321438a8c3456332b0fa5ca86a8c6e7617f1b9789fc642c490d1453a97222e51bb2d0d5b13fc194ebf85d342cb438a829e8f434ac50e8e53d3e362e4b2972852ce4395b4ca9417285b8d14515464c94599863aef71a1cbe3f41)
(k 8 12 0x13a9badccc266c9262b94d82051b4d8ccdc2189911b4d9b94999d0c1e5315994d26259add519b9370b998d0dfe2cc4296259e8ebf1431a2b330ede2ce8e324c349cde3615e4fd5c46a8655eb38d0812e51a850b6b1958b10bb58959344bb5ec2e66f5da0d0c2fe566ba71a0d4449887519721dc875da363f3b0c9b1986a99062c62b3338d9ad315f849d8d530fa2a299506635b4d8b1a6c4ec2eecf63a6ab31929a28d5e3467751958b2a6d6726f530bb15f47a695faccae86232a34cc458b148536418a8a8c9babe76136c755d0e3f2f)))))
(br 130
(br 96
(k 8 12 0x59c9695f47266a7ca420ec6a98a3906a9d5c9e89ed8d53abca50a9dc3ca38655b6ce57d4729f2d99823e5aa5399071b13d4293a0ef371375291a9b9293d2aa9ea769d29a9e93a0d3372253946c961e54459d0ea3885aa76712d42d1e6628e7b1a4e6bf043aad074313dac92d52cde36a104e90a9313934a366e13a46a268e112b0d1c23687378e846a84adaa6931773b8939bd2c4f5395085b9128db2d1c27e7a4eca61e27229d8454cf4508a135937499dc92a7a9c93e41a2450cee9d2544f8b0a7a8d9b88d11a4fcf56e133433ba1636b3)
(k 8 13 0x13726eb712546c8da0e8624b0f0a71b9bb0c43e6ebb0a5a188ed0e6e11b3724c4f50a46ade361214751b375da9c4e91229a9996e772766e4dc5064a9d26ebb87acc554aad1f2a8594d33a38891a693721e8c968819da6f8d0919b9bc4490b34933618d82cc6d274d240c950b151a99519e87f57d0b96c6d2a13b2529b21132af8b694e27e5343d4c59941bd971506db3d54c6c90a3b0b42afc14b679f8a513a52c768e116a924a9514d47a942166a23c52a635792a529d878a3a9452d7c4b56152d44194952c8de4cc8342aa636c9))
(br 78
(br 138
(k 8 14 0x8514a47d3b504818e88354cff5123a9b2924ccd41c49127647455cee8289528998919dd04a694d3c9131d40848aa7434d532b31322063a2ac8ea0499a1857a666abb14d8e88fa3e6a25e8525f252253623e2acd57626d5625a3bd4454d3397a6ca9a5e15e3fb0d1e2666226447a161e8fcd57ec926e4cca084dd769b37ab94d6449f968969595050b5f09b295a34d0831dd1a5ba665e294264a5a0a7b7b18657682890472fece29499a39fcb70773695949450e574daea36760772bd1a52d34991328513742898cde770f2ae9d88f5293b468a69332d0649de9b3b16685398992767f11e8d4fcac1a90a3aa764cc7e6ab908fa5687d5c4687fcf52b9acdd1e4d84ba6a46a4c4de6a46aed6611f9aabc40a923292a878fe1cc5c8e68f2cca9a76abc3d1f9aa157eb1)
(br 142
(br 83
(k 4 7 0x96a048e44abc4f912770fe409332257ed9)
(br 95
(k 8 13 0x364359772b13f85d4c9f8951fe8e8dacc95aae97b0c6c8d9a389fdb46190665246361b242e2496a6cba85991ed992d4458cd6565a4772d23bdcc929364ee7e2aea2b38f89aaa32b0ca428b7257519292b9ab649a8a8da477b995159a671fde97495a5a495b2137732a2b32a3338f8872dc366164d657472572f0eea8c7c8e4d4216362667751e3f6d2364ce3e651364ed599acac6391096ac4a3a6ed95b8aba6651e5b351359d947969b3519595926c929951dda260d463e73102608a5205525b541a88a52049b15e2bd2a52d46562d2a90671dd664bd772e35799d463e47e1689)
(k 8 12 0xab26e9595512ba8cd6c250c3ba969a23e770c254a3c8f8aa9b92abca8835a1c4ed0e469434ecde4a431b248123696778f91f15e4d63e8723e57d5e564d54353450e53254ee6ebb1263b88d12952a6cab8fb044ba6e57937499514fcaba5b376092d2156215f25083a3a6ea526e58b0ca39fec18d81fe96a514b352c4bb14b20d375297126f3b9ab444793e3b8a1aaf71969734de76c19589b234ab13b26cab52d54aa95939cd452e825c4a1ca6af250812364a9a86758aec4a4ba559674ed621572546b063eb3)))
(k 7 13 0x26c578afa6a5b3f0b959ceca88c32cd8526d6315f519acac107632cc554bb9adcc8125c23cae206b6a3a1493ab95523c5469a55acc1f5372f6cc3c0dab99695e23cbf1fea0ace7608f5f9673b94c6c4ceae55896d0caba089f967a5d0676136c9306522b69d93b50edb3f075abd444d966538c9172694bd7e55cce6b1f)))
(br 82
(br 142
(k 8 13 0x13b1371f2ac224fa17b4d6871f1929acdceeaf13642d2623e561dcab26e864ac9ba861dc9b8f9a6b24dc9b20d521075751c49c7c41cac4dcde52c12da4b6a207343a77539a8a89fe3685860adc9fd44a6a7f0baa9332673f4dd1e26a3f9dc2551212b691dd82832a218351b4cce3ebf15547d7e156a6a4abb2ddb25552d2c24493654c44a2d8f4312996a3f3326a9358a9c2be7e4a66e5449d92257d0c9baa63627d2d0bfa3a6f3b9594b21250d1211292e248131dc41fd4e52c9ad0e8eab0ab2fe8e9bcec9ba8e4d953298f87f2a430d1243214063ab97485b88a926e9a26b474de772b1562af41544ba52d3b2ae4a2253b5dc7db24dc4ad1fb6a6abf25a49b0d62b3)
(br 138
(k 8 13 0xa189529cb396c6cada87330b94ce9a2caa6d0d511669b96cdca19a212da1ae5062b6a1a3eb94d88fcb57f2f15e2dd1f2872b0a31fda24de568f5c8b91dc2c51a892865c94d58cac4b66e55b45660b3a8d34b3a6e95cb57f3b26e29ece0a35ccdd1e29c2ad57b0933a69574eef6b2ae686276b11533eb45660a6d268eb31495fd9c23c2eea6b3a6cde1e25e25562bf106a709f20ca75c9f4344afa9f234304fae6762c4c327ebe8f09da55761069f54da220c8d13b1f69a9f5c89b97e5b21562b3959451e4b122ca8a9217295a3847ae44c947526ce3a994a1a8ea885f96273a4a56ee2877d163671435ca2edb2d15751c991327f5c9f45c8d908b4b50ab9b0a363f35)
(k 8 13 0x13f51c2a6362a63f3b1722a51f9dd0446d6646c3dc7d83290b9598b9908458571ed419fae49c972c18fcd4948486761de3eb99a92911f5ccd6da7d13650d7226d1f978bf2cd439d89b287472b6998ffa1cbc47ced9250c5ca771ba0cb414eb950a864382ad72a72ce8e50c5cc8424d4253d1e59c6c2cd7250d831f9d8a1c7c2accfa1a0c8fa6e5e28e9791f23e76b96493b3244b49bcee362cca3cbe3eb9a08b954467ac6a8cac2e567210fa479670f152648a75c82e6736d2a859db68f1f9aa34b494356d3614e59d8cc194f439f868ace7612d64d54a156c68acc9d952a1cae425548f4bcaa91f5716e1735523d0abf0a3dcd3713f2b6cacc304d997a52a1878a11e459d44608c3324c1b890268d0c59aa412f4f4dd1e26f6126ed15983faa57f3b07d57ca6374d)))
(k 8 14 0x234256a75d97f35040aee860849c4d250d02bb0793a902bfa88990439f52d4caec4cafe6ad12764ed472dc774692d0ab4aeba3ee248f8ee1b4bb1cc2ce569f9683b9ccfa9909b8f8fe5448fd757643d2b2ae136abbbc7c6c95f3d0d72d19e28f1f55d76c21cc95ab61ce6ebb4ca366ab927618e8623f5d9a93e10f1f26d561539a936ab5f84cd0c958774ccd44d50a9dcf41cca327cfe4bd3647e6b2d24a16c459dd328d5cb244cd3e57895d0d3b2662bcd7358f9331378ca573b266318e62bd1b35479362325ba5b3354c5667623e6a8e93554d3d96a14af5f91f55c31a5b3726e8d0b74667654e6a4750abf598cf2871d19e23e568fcd54eb1)))))
(br 140
(br 95
(k 8 16 0x42c43cb94ccd49da5e25f4325b338589ea149dace1eb112f53c61d3656252589f53d5366a20c5889144a541d69699a9c545522c4a74a820c8154a249529ee229e7f272962ecd99f986599514fe672b8e8bb0e22695baa84d92e99c44fa23e9b266a725e7aa69d4a6ac6236c358d33aa8995dd9c46d3f48a72b7286998d9122af97c544d44a9de860afb188741a6c43906912864ce2257a9c2671143a567f1d8594f4ac88a36a90d24091543a549aa6448899419294550b4394f42d2ec3115475024d532b326e4f54d5965e2ce765549b285152264a24a489654d9d49909726e7ab19a8a5a6ed94ee3b6387ad42aa56d674d24f59588c3265259791f58c8fd2ca5a3f5d8e8a1cbcb2a9b2d266a48c312e9fe444aa9a31d1e4b97429d733996ac413db8d0e3e47dab048a0d0e57dfc2c68650d5f3d9fc7616ad)
(br 92
(k 8 14 0x4bcff2c24290b43d335915b9b8b30b35dcdec618f5f958852769987cd44fcda2673db2895b64ba28c9f534a6a6c9e8893ea9cea27eb329c4454f4d4696326e87d742556d46abaa6a662a14e9113e831b28aa6cb1a723e96629d2b15e575b339a1a348aa644d8855384db669a4c8d929c489b257d0c29d6d9cc7d1b0b1369da3e13e4d9ac59cec2ad0659c7d1a26f1f4cc3c366ce52eb61b253d9d5ba291f0bb106cfa5a8b5b0ba4d8b30b32e9b52a27f1f46b644cd1b59a3f65ae846a6d1f0d98f8cfb39dcc70ea2368faad1aa79e8d94ac3a946a727ab3a6c466ab525a4bd374862a143909a32d85a1e4ed4d11f121346874d85cb53250d3b276526174d12b42a3f5915d5662a28cb8d0e7a26c63c7ca785cb562ad)
(br 90
(br 133
(k 7 11 0xb7d9c0e277a8a8c8b9261314e5434ac744a92651cd4ef1f0ea4d54347d1a2868d24d4d1aa8e88356e6a750831c4ea2875152e9b673b86b142389d4519271f4384fe6b5b8ba6c439760e2875688d2867226256cf6aa59d234e498d9549a69434cd298a8d5049d8c9a750afa5a86a7a934d1398fa366a27e931464997f24e7e54577a1c7e3aa7)
(k 8 13 0x1060d2a14c526750ada1a1c13d59cdd26bb26ea1857aa337a69439783bcdc9727e771510e5d849aec59a8b25a6a34a6aba5949ecee4b2913f2cf4d9585469b2b137371cee611a3490e25e569ba0ec613d5451aa725c29d1a9ba18a7578b2cdc598b39bd8d271d13eae89b1f46c93e97d345d943b18a7aacf4ea04f9767da6c545393b5dcf5aa364a58d9a1d94a1943a5cf63a2cd3b33c594bbb1a3b3d23ab2869605392c895a72a727e9ba1b651b35045d37a8ced76494d529292d753d94826e973726f3b136599471f8e8bb4548e94f46b644d96651c7e6b0f))
(k 8 15 0x23c9b11e4dc2c3ba4e157098fa6e9311748cacaaaa8c744be3f2d4a8b3a8651d454d5492d45c49d44978a7a2c7d1a1476753d4311f4790e468811d4874a89ccb532a78587320cb1906937f8438eea31174dd473b87aec3e8934689b9f449a36a2234bb9e8a92348e9531f8489daee1eb308343a6e5390f598a2a861c67a4dc874b532bb4ac5414d9ba4ca6c94236971d5d84991a08d24e6f4b8eaee7a126bb2662a26e8faed5913747d771d87851ae69ea5a45d3f2463b1f087149a5a3ecf43286a494b4fe5a50e3ea71438eb0616ad))))
(br 143
(br 95
(br 133
(k 8 12 0x29c9512b094a429ed69e84fd273190e9d4a8b90b94ea556b3506b5a97a2f4c4935aed552a5145864e9eabb4b095b6cfd5b1d1554e53d13a955e8576b2a08bbd9ec36515bbbce55b2d2623ead61e490a72a71313bad66a2cf310b498287b385550f675ecf42f54e13abd17a87b3cb6964c5772d4272ad53cb6b6274a55c4cd87f3eaf44b5322553d2b57a670a2d9c4c66a9e9f57aa717b2566a969352f67a87a3dcc47a822e2c914ab9266ca5de722373d5a8b2d1c84a8a31894acb55eb9dc31d16594c751cc61dca741ae4a78774a83b94f7751441c8573351473f997212b6d1d0e2db735dc254ea5690d161729d10ea3a54c621ca71162e4eb4741cf57a4d4a726a2f6aa95272ad02f55b871225ea54a2aa2bba9ee21392a50eb52f46b14e2f6daad9fcf63b43)
(br 132
(k 8 13 0x13d5e8bd8e9fc55a6c8e8a5929152db1d4d8b9152bd0a926d0e2a5825ec76e6831255485897ac9d468e0b12f63aa085e9fd93a3d44ce294bd3baccb28bba8e9d9da5e49453b444ed2a5c64a9d0bbacb5729e7f3d8e89eac458cbc649631d0c92aaa4ddc8ed1e769d0d131ca4ddcb4973479da962a13d9d93d8ea5422e8e9dae45c91d4aac45c91d21c8ed1d2a4b55d5248659929192a3cbc9ec76f20c68731cb49725d67b4795863cbd3b4768a7f02ed14859eaa57b43)
(br 135
(k 8 12 0x4397b112bb1d17a2950ea39fc2ed0e0fe955886928e7f1162e4feb10fe874e8b91c49c9475c9fd4b3509bdc66a8ea6c9286cd2e3a948a5c74a0a8e9391b43c95525048e9736b4ae6a4549eaf45e8bdbb85ea56cb352629ca6e5a68e3049b17aa3d46971db9a0cb9b4e1ce76bb95b09c2848ea557aad91d2c48aa544e9422c51d4aaf4474aa52e8ea5139fe4e0e28f2961564e7f11d4da6a0b1b9cd49b9b8fc23b511499ecd44f57a7f9dddc584e6c1ab6a5858a624a9cc5297a7f0bd3fc6e6a17a7fa8d1cce4753b4d4a0e3c4d44e95b1d9dddceeb3)
(k 8 13 0x55b249995749d66b12aa0ee95cd5273eae44fd3515255dcc1dd0ec141854ac56627f35112193734ad467a574408b35ce7eaed2c204aea2557332e62aeab99b244a9272a512c19289edcc9392a9ea4b33075999334cae44a8632aeae26c4ee669593ac62a9d07b9a9412aca729ea99e831cd47f4a84f6568e9fc254875593b3513a55e823da2a23a9d1fd2a505779ea0ee614e58cd48d93a3252bb08ab29e928aa8ab92840e6a7a753f9a85ae7295516a33d9994912b4e4fe8e88e92271ab87f4764e9528566bd044c74a143a6a1d53624aa924b2709d4aa4b3517a4e932133514d92523a5c64b515484c92b5504d9d4bd54cf5259adcd062a45d93b5491b2a692951224cae45dc949e8992766a9593d9c97329d258ed448e9824aca8a971d4ec9e66254a12642a31d92a0566b5))))
(br 132
(br 161
(k 8 14 0x13b24b1d183c492540c8c146bd8ea5a2ab1d92dc41aa5edc55940d2457936558d54b515528632165664610e76bb2ac9b4a92923aaecec5d94b7192959a48ab28c630c65184898c31a74a35d9deee870791fcbb8e89ec2c5ec76ee1671dc0a9c648a72adaa14655b262a274a75e92d2f61617a4f5552f4eaa8a54599515c53b2517aa78e92d2945c64a3ea74adaf6535717a3257317b23438b488d3189d2a646875d8b0c745ee3b7325a38c8cab173815387f5c48e91d4894e33aad6747)
(br 168
(k 8 14 0x17ab90d59da3abb04daac9eaa592455764f49ec2c7f5e854b246aa2abb27a46af7269327617a8aced5b17a8755d564ac7755e1e2ab1d4f525a594b0bda3cac4c53964c5c959455e8871dcc96a99f192718aceee62aad542d6b4ec4c62e192712a6777323a4ad1dab8bd3570e6f24a9ea3b4bc9a8c2eca7468a52ae952c255f3aa78e8a91568d23a46a941c55e476ae53a764a2ecd52bac98ac8c276aa274bd8a8bd456760fb554965205599d4a7149459d47a5a9e3ab3)
(k 8 16 0xa33e9314a53abb0c957949254a75d86b29c126812354e50849a9d4a116a74ace424eb65292ac927e28c77a5a92167a5a8d4ebb5ecb4324855189cd2d273d0a3af54627457a94e21949fa8e4f526af28e51e729ea8d2a116bd2c2bb28ea5a8c28e969353c742bad594a5e2acaf29ca32cc28d0f6b8e857c76169b051ca6ba2368a176a31b457646bfa749da5e8d28e26d0ea5929470b35293a710892ce8e2949d43c944994695146598b34ea9e3aa9)))
(br 133
(br 142
(k 8 13 0xaf1551dd46bd0934d946ad047aed3a0eea3d0c35a7a93578a1ad449abd364d432a74a52864dad546126af17349a869b0af528aaa249d26d6aa3bf9c49c9393051e4da8e14b3b95747aec4e5615fd73ab86ba3abe460714385347aeca38691e4893b91eaf2ae9ba194b2bcaba6c16eae2bc9ba5dcd260ee93e8c3788fa59479194c3bd0c5aa6d469530ea58b5c0845a94276e2bb1764fd474583aa55793caf44a9415955d2fb599faa22fb7f4e49cd949cd467a51e62b59194316a4b4792095247d2ca3a96c589516a2d7035d4d6872351851d4b57dcca5af526a7)
(k 8 12 0xbd59449a867517a51959a1ca43789515ea7a585e92a21d4f4b43c29e9614f4ba895f93519471dc73b9cc4123a4a755e609292554929d7653cb956c24ee6a703bd5ca7a7ca4b9a47315e8a329f4956ca717349a4648d0f51cc56b3514e2af4929e5251c48a54a712651a1c0fe875dc8455cabdfce228d57a49554e4bb53ca5aa49c24ca3ca97321126518a3146c94a97253cc57b3d14649a924e5822b298a544a8aa9dd3b4912351a86a75d8bb50c49a877315da394651d4e1775709566e726a4a52e68ea7bba63231472466adf54198d2d7a55d4151d4316cab9762b35711b5b49a877309b1048f2e9592e6ca9c829533654e526a1d2c55e9251d574a847a557629485254b95184094abd21cb892a9953c8d5b2d))
(br 145
(k 6 8 0xa7ddc92925aed1c2829d92a3b572ae51ca7af75792a34559461463c9165fa38952a2a5951abc950ea92eea78b52747713aa32ac5d8a34ea3eaf35)
(k 8 13 0x3547f8a8ad1fe3a2643ba766abb0b59aa6c4688d3789d4d8d92524ca751e5442f6a24492b2349b0851f48d3989d3a6f14a2951a4551d585254e8474f2910f292a3a8d29249696ada569d139fe4e05953a6f8ac9c6093a4d925a8ca49ba521366f93aa22aa4dee3279dc744c9314e8a50b537a4ebba7677353b848af4892755b4744e91294d444ea8e95cd4ceb311d3c833cadbac543fa96b8c7445529477468b05e94ab89deea4f6522834b103718ea764e2bb3b1371ab278a95d11f6b17a93d2e3a2bad547653a31471c62a17b4b57455d2a92dc63b73a889be8c4752a5c8bda7a6f7310e3f90a8f16a43a6c55949293455e9725991517a5462a795d96b26f736794953dad584b323d3b3b24ec1cae6aa3)))))
(br 146
(br 132
(k 8 15 0x28e4da244ec935da3459a5628f2b438a4aed4e29c934ee52a914956c4b6ceaad1e564ae860eb235393b4b53d8aa543b94e24697abc93a8857cac9dacc57a9e8e0ab98c9795a3697abc93949291fcb29896a87fa68a8abca9d5e534326e2a2fd3b0aaa972954d3da19661469ed0c9e94659a472b318514a4a8a04e22532b4dabc4da4e3a9d11e041d5e46ada3e6a26a4dd3c57caea24d4476569192b48e8646c59cae6b4753943166a90bf4b94f6508924d521269d536a22575513ab39a92b09791a7687571662fc56d2b479669d9a8aba8e9da1cee5213aa6d446495eb293b48d2f15f5d4ea5a2e6c95543fd1c2fe8f2fa6d0e2aa5)
(br 135
(k 8 14 0x173832829395b4dc544e8b34de6a275372925291aa626e59d451a2a73d4a66abb094cd52e4db3c26cf64389b4484ba6f1d3a9274092a2ad370fe4facc26c3dcc66a8e9d4283275a966814e9375689b09b5ad548f2b627e8e574a0947948539aa74506a2a3ae71d3facd4ad91295a859ca54a16764ad67a09b98a04678b394a945548f127173a3cd62e1fc9b2a44da0652b352b653a2ecc92955b49172324599729b4e81ad9294cf48d5a82ce52d90b98aa8e2e494afeaa15c519fd1e28eb2c5d1507f51e6a1fd532959a748d5289b36440a755a850b35494a13d5aaa452a6e52a1)
(k 8 13 0xa70755391ea50a695b4953d1c2b4d5539493253b3d12e2ce8e284a3d254f332762c660e9aaed253b52ca4a8a7a4dcb567819eb52952f4394828e99aa6e6b31529991e4a5664cd29ab8a2a66a9b9cdd264dc389375324c9ea52b3136528c92af294e89b678a925c94cdd4f4357c7420e562cf5126a276a3639b8834ac28ab6a3424d1b35ad94926f6356ea2b35d8add955726eada94546b62a3639ba76531714e20441a95662e649ea73706f23d3a52acea229b5129b274dd2f2b64c4ad29a67d566e97d4c214ad49d3b334d84ea6c4dad4479374dabc5791e41aac2ad1e525076305795610a9b2bd729d648539365a9667716a59a1464912af52d542bd4e59d1c2774d2636515652ae6d2a48a7a0ab68715)))
(br 149
(br 132
(br 138
(k 8 14 0xa30d54bd3a2cd4a4aa7aa48bf2cc9d17e64a5459b56760a34a8a728c95ba92f173a3c76c228cbabd3fd444b8b95994e5795fa485292b51524474d54f6e6988bd14ea559d1c51aa75fba898a9c4fae4bf06f54c854eacc2fec651966631725f8a5599c6ae294a32bc2e5065fd5e5f352a61768729daa31f75584b99551465cd7677891695ff0ed510653c8c57a5289a395d27661e8ed50b9479462e54f2325289ab85ed1c5f85fa555e9797d0c28735968b92cd0a1129d2555e9b)
(k 8 13 0x45c8bcec2762f4912d8bd6c4d5459d935a494396d1c060db55542a76ae26a9d9dca496966a711a53846a8c2b6518f68394a744e92350ca341848a73172874759aec286850f69d0b34293b579488554c7b3f91aa79a89ad5d4356e5a1754a54f532aea38a3d3a732f9eaf4a1ae6a994e33c91966a1a6aa75289533d3d14e29d4a9a92b5114e48d2a754e867a94a3a7419ea5276a37f28e4f53a959d89d94f4396851a0c20d46bb26a35459b05064f52a9d1473f91a91a9d7b1d))
(br 135
(k 7 11 0x5749d54ca449e7609db6ca6ae57d5149d7b3d1b26a9412ea4cb645ccb35dd445197e505673d5e89da74a490a275b2b51466a97e3555359af653350a9af566292690a32ccdebd27625e832cd7a7fa88a30d559cee4e16a4e8b507b4ea16922d5b3294d9573645c86add676a49f4649515a9ab3d12e51b066a8a397841dbc7f5f87f59af44bcbf989662e4b3167531674942a766b15)
(k 8 13 0x29c90a924bd53485295ecf425ca75e897106a75a8a72d653351365d8bd0bb59cc66b171353aa4e4b8a99c48914b54ea27b14a46a52835384ba6f330a8a369a94a9d3629aa72b5761514d5069d14d41a5c1fd330e2794a53ab314b2c2a5dcd63a89599a8691e5295981e56341d44b3a8f434d72220c9394d4686952c8321c9538d65295aa9d7a25c8f1599a8a74dd4c4fcb50e28925d4e1b25a912a713d53d2ecea3d0c4dc97a3a7a1767112ea7a8acd5f1d)))
(br 132
(k 7 12 0x2af292529b2aea3d0c15e9daae9d94acc51e4659a9c46ca3a753d4b54e28ab329cfe2376351d4528a8dcf52da18ab28c46d2925f4d4eafc54cd54eacc91a9e6abd0bb488a3a8cbf143b0acca3a36a75e88dacc51e16bd9134313b45eca51e6a29ebe42e5a4117647845eb6aaabd365f975614e9650a3afca7b2af45d8bb28992248bb26cbf2ecd52b15)
(br 135
(k 7 11 0xa0ae4b50ee509374f13653c4ed1e6a2f51d2ae2f68f35418bd2af6d5254f0b56c8ee1474bd3b3513a995ea0ec6bf0953053a3129d264e65488eb3d36106b516a18d3abf106a926a3663a9bb189d23d272a44ea6d47370a99d93d5088927c815a95a2824ccd4bb12e50935489fd7a53d3752cbb2761fd7b151275ecf49d93654c746a9154c8a3a0cb1a9e9bd051d1aa7f5ecd53ab3)
(br 133
(k 8 14 0x4bc875191522abb28d1e2febd2a296d3443a8e8f430a4ad45aa8c55567afd4e4e324b52b573106b9d8e2ea186ac9e9e9b04aa2c835e96a2c72f3b8bd4550e22b339389d12a4c9355852712b1d4e942bd23a1eca4a1e6ab5a3afc4fd47bf93f49d475ce665cd0617a9345527051dab3d4756a1068722ca32657a692921e57a96896a64bd998b5499469509d5f972594a3a0c41a8d335e9fece474830bd56ac75f129b194bbfcfc8e91b5a913670995371a12abdb09219ad1e861767f14b5187f41d54578f613a7f2557b3d07b264a348d7b35a789c9648352ca5a52b51274d9292f6975525249d295ecf44a56a55490d1d7b350a354e4f2d155938ad6356117b35a3c56b6a7)
(k 8 13 0x1665354e2cca6aa6a75ecf49e92959cd44d9760bd2d53b5dace6b1726a155352667f5395124449a742457a4e9fc9ba761fcb9cec4cd4e8f35598af03faf5568315657a3c2cca0aae4ead0b9ad2a896abd55855c9c5e9fd4e2eaa8af4af59d1e8649c20682ad097a755a27572a4897d0d5ec925e2bd922d653554dc54a697a2a67e45cab27e9b2b3350a9bfd44a394da98a79fd9d6619f531824adb44cd26b34d44cca6d4d26a99b92912a33e6e1029b53abc156835ab645b4fe2cd359b8a7a5af6871d)))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x208080000000000000000000000000, 0x40082000000000000000000000000000) :=
  (br 125
(br 134
(k 8 13 0x14b352ec27e9b5d88ea6cbb5bccc5793562cac28f3116ea3cde3a2a31d0859f8631e53f44a9f479193f43c8ecdc4fd455b29f479a94727c20d3f2b0a8caea64ad3f3503ca4cb799a6e4aca3cdc65ccd531db3a5499a569189babe3a246b923a32e82a94685d93f3325a25abb25ab74d94f4148d4a1124da574162c8420d2b26c8229c5965a1068b42ae45965aa13c947438a8cac438a5a0d1d8a5143cdbc55d0f510a79690f4715e62aca2435b17365294c53c8a528ec543d051a28f2b11655d06a394f4aea7232ca43d2ba99513d92b4fcd52b590a1548a926e9b9aaaa475550a754cd4509d4f21524fabd0e1d429c95a8646a3d151a13e26e88c752b54942af28e50adc15753c64abda63aa38a791b052a15e4d54f2b16e53d1d8b3d)
(br 144
(k 7 10 0x4bd4311a2e92a894ac46a9c12eb92dd1611311968b78da6c5392f4ee864993d9184da1ca796f394ae364ec832774354e1e2731b1732551454ecaa2a3497a76a293356e6b5d1398c92b8dcf52a1238ca0c20d1a9315e45a9a2149b36a5ab723ea691a96a94a692346a9d02c5)
(br 149
(k 7 12 0x1492373713b1d1124bd8252c942d64aa12e42c4b5918b50fb1d21a9c294a113d92b14ee0beb118aaf439354b51d12d6288d4b72f594f44750f2191db3d0c9ea0d4e25b5927b1150c83a3a2c8c848eb29dc668a4467a14eb50a799b166a4d5194454b11a575372f4f64a26ec12c4af24648e22a78ea54a993f1358cd9c50d1e66254870875aa9c10e9599d1d069f)
(k 8 14 0x29c87ac424e3e4188fc3eea2b6a2d7672c51495c90f15d88933552bb398c885264a798ad45baa64669646452b24b3a32b93e8772229b155bb96b19ae836483a4d8d473267b251511929d10a4baacaf2c53648d334e4792654f1d23e8884a6373d4885d95143d1b5a85ccbc9552d745d96b3d92888d5429e233d03d85092a77ae8a79ec451b5a92f2554b259f8b529488a624bd4a5a9f45a8b52964a2225449dc46aa92ea44f637318ea544bd6ab99aaa414a7d11b5acf64a46c4f6671914e50cb40871b6c35d5349994f3d13d99c651b5a9331cc9552c967e1338c8854aac42c4a78ea74418499968e4f44f5559fc66664bc27622955cad426e4a4aa966a9f))))
(br 124
(br 90
(br 130
(k 7 10 0x1290892a4a4d466609150d266e10a891499ca844894544adc2866ea998895234a992c5c4e4fa4a9524489cc354214f3927c50cdcc79599fd0e920b1cd526579f415e499056e50d47469528921a35a869a91a54a564b1b)
(br 81
(k 7 12 0x16f172568fc344a9070b11720ccb8ca6a1025ea3f2b11f40a0e1a1f48cb2c41902468fa4663a42d2b869a44750d349393ec7c87511358ca3e1ac8385abc95895c663a9a846c5c5648d40cae2a4ad0ba59354954708329da245e8f1d0f6418698c91b2b23e4e9d)
(br 74
(k 8 12 0x9ba355515e4b88fe0cb49beb25b945554277614be4f4b49c644e4838f89911a6115eb115e9d1323ed544fe3f1d8ccd44764e23b27a591d9788ca2444a348fa742df424493b2f8bc942bc6b26a2ea5c81319354651a474915b824cb7579ac2de6f1b2065e474a1a32276925d2865b8b78ea144694361acc54524d2a2883106412569cb02812a4499062c8734c95211a8893284814e91902ae56722bc938e9644992b4e52e671474092749a0d12113390b1d451a2bd3254cd425e3e8bd1c1323bcd5398f93993a4c51e920c641cad479a9512267281b38852a3390aaa12a6b30d)
(k 7 9 0x11f49d2515f352330b1965b88f29eb227d1d1574794f2b9aac42969319613a9141d66322b727292b71274996f199288309310699aa88326457a7e57199a8b7544ae902af09f6889f3e9252ab194185bd544dd0719509742dd422a2834f91955c9acdcb7579ae2b2f))))
(br 78
(br 142
(k 7 10 0x4d55152c9acec4a92f9a935496332b12b1b222449434a82552f1f0a392c9d56c9041a9d0e1eca74ab04388414e35121b274193711b2b07928e1a9ec9d4e50c93a861ce3f3d0c21467a16f5f0c69f9bce224eb71fc2f8e6713cc352abd1361d53523e32296a8923110b7b992e57c652ab1)
(k 8 13 0x46d1f0a328e839acac20d2b4387d4ac834ab049392b2568fa562220c9f24e9e92b634939be621dca724e83b29d412bafcc54e15b4ae4f3141a141a69224e95955599ea561a10653a844467a58ae44190b4f850c34eb65068c9d061e4875393d2c572852b250d1f27c83858b71fe2e27ca14f50d88a565abd11b4f91b47d22204a320ca6c643c8fa4a9460fb2f41cd6561ec8326a9f13f2b5c82ca3e9727c12d4d94695a1adc10b4304da5e9f1f4aaad9209150cf41a49150a8c86891509e420e1a20c2aa3f2b50a1c524b95cc525648890dacd4495cf4aa16f5f2762bf4950eb26f4de36955ec549888dd0d2a4c51245d560fa4ac955210b2d0999c61a51d424dd2b1712a245431b5e94945d6305))
(br 74
(br 134
(k 7 11 0x7d2bf2b0935095e28495abd3d3799c444855388d4fd1b1474fd3dafcad5f1d11a85843d1e5624e21e16551fc8d50a0c28ce22bca34756e4cd3d23a934688eadc99a561d64f11266a191a1ed6e51e5629c8b9387ebe15151656af1393ca8c1fc8b5095e6707f5088ba4e795192b28f1f57964579d4de1268d23e88c2c51c9d06bd)
(k 8 14 0xa3107270af35946175072106b4185bd2e422968328c51d463e2a27f95c445babe18c49cd6a3a58c9418b1a0d3b2bf4b4ae2220d1f1395bcde2f2d1512de7a47c9f5562f1d06466b2b2576d1359594f2d13b8593595cf447d365466b1d5793746c9ba168d9acaba5aa4d0c50e3a23f4f9692726a9689126e3e979eaad9226419d92aaa5613e6b5cc7a22c4d9358596f6336cf43d93e20d2b27efa47d4320c9fb2841d8d2b27e6a1368b09f8d9fceb2d24e318973f8de13f2b9a9f46484c9bcc92692513f2b31a357211d23a799e9c48d24ea1864a1ca753c93976575f0b78b94354e4e4ad27af9bc21d3e4f52ba8a4e8307f649274991d2456f375ec544b9254753d428ee25b3746d262149ecb5175593d548832aa5095511aa18bcdc90a37435e8aaa9205bc750a9cd5448d266f1b29250c5d6305))
(br 94
(br 134
(k 8 12 0x272aaaca751431514e688e2850216bf11133af9074795939938a3a84a98f8a129c41885afd5ca2d1c53842a9e8f1b149508751a28553c9c22d4254c7eb28714251c932148d106b2a862e0b62671d27ebea707f9ca8637051795267e4fe62284a98f855d474f9475094f5f9589328e8712b9fa8495aa64f3d272106a3d1441cb43ace62e11b4714eaba8f5f0fe46a0e560a742d7d39474539d4a38a1c095955d5b51cf2839383891a6f5cc49cf2aaa0e3ea3)
(k 8 14 0x3250ab689f28d233d0710e23fcac8351838d7d3e08385a4ea32569f488388fea31272f4cc5448a3aa288559d554dd064fc5c8a90b578aa937a2c5c8f9279b937a1c554609f41853cb4a2aab57083aac7ed664c2c13e5194f0baa853cb68b1115121d27518834ad3e53c567a7d26ea79324f84fd84a1d564213f4b14e830a2a7e5e8f8852bea8d56571121653855d67af9072f2bf2b4fc567a11185cf490a9e5ab9049cfaa39688729c4388329cfaa31524f883518b753cf61645caa95128aa38b9f60b312721468327e8a5155547c9fc86d65b858e175508397d162227295c9c29a1fe735510745b596f0b04eeab0b9ec465a20c5d67a50c6f47ec64f4a19fc8dadeaa9117241a769f1495194e9b8a322ca71fc8dafa872b8a8831ec28b9d4567a98ad65d272b72f220c4db289ca44839bc5c4889ca92919bc6e0aa1))
(k 5 9 0x499c45265a89096a4b1744aac388faa909f9eac419c830a133885a56af2ad073d60a0a8d)))))
(br 121
(k 0 0 0x0)
(br 101
(br 134
(br 136
(br 90
(k 7 12 0x13f51ca3c8c53ace2568f2b2724c8a34084cc752b1f0b5a469eab28729e7e12b2312a51caebf190a3cf52a8e8a34f6825554758d1d8d8a0d7d4795cd448c82c6cea46c8fa8c958e9470f6349329595aa4546665cd5f95923aca0a1a47b26691c74438c64ad1e834a9474ac4ae8e9aa754727)
(k 8 13 0x2465daa43c8a2d949a5cd5b47d2b27ea3c8ea251c2a537278291f0998ecaece28ea929c20a3a9f232549767ac12ce4ac95c7d2e4f45489fb6cae8e16db58f6832433348e4eb9127519474b53f46c41c7c1e68e5467f23579332848e9529514734c145494934cf58247c20c8b3528e7525626b2b4f8a3cad273da541a4f62549ea7e6a1359ea574726695c9cea795ca744989f998a9267611533da389d27b350ee53aa67e1055848bb9d445668f3f12e27aa98ed7e462aa54a6aa72e699d9c539533f23aa091d147550f68ea6695a8851d55521334edb66b47958a359d592473d09d4ad2a2cf41518a0ae67b35123a3851c752ea98f93341491ab6a328e56c08e9f5192b47ba9454cecf7316b47eaa0f29541521a389987ba39e483612ceb9973a38a3afcae4ebd))
(br 142
(br 94
(k 8 15 0x4f47f27b2732e9fd446f11f5ce4e6546fcb95149e7f4711a1d69a095d4546531465453a7f2569538821c8b2154e2565167a68d448b518854f8950ea4f896a34e9c4d35918228c9d3fc24043a2ce2a70ee9ea7c2ee7a68a8d1a27aa70e29f23e93a8cfa0ea1a67a43cee714ace49388fd95319a817d072ba39270719ac8c30ce21a5072b236389deb213b350fabb034a8b4732845aa345959c4216567f519671349aa3693a4624ee751061388fe770de2683bc8c6fa8cad2a24e4fef34724f6590a6451d438f9478d8a690a389d4bb27e9f918498930e34732dcc287574de4677236a08fa22c194969310a9f38cf60a11a3f85392e4cd8cfb5107d5392393a2c42c25462f3614ccb0d942a84992c9f13e7142cf642a9)
(br 90
(k 8 12 0x712363292ea90a9499a4368ee4b9528d24e4e6c21c67a12691a3437a47433b89b95187a367710a23d47a6cf553052724e64e8c8a725ce24e4acc651a46491ab28ca5c93348d109738cf44bce4690e299246acc64da50d591332b2560e35991cfcee8709d388431f4b24ae32256a1a324311fa8a4e7d34939264318694649993a74da47c9bcac4691e3e847cac91c7c875154a8c549190b25463271092928fa10f3ba8f619eaa51a14e3e99c9594e2c9393ed449d0f687a7aa9348712343b88d30d453295)
(k 7 11 0x27eaf2ec93905246870a395a369f57a7459c2ad450e10f1926a4650e990612650e51abd3ad10ee5667a2bca2932751464d1273595e5927a519f51a214328f63e95f054e88d68aa4a3976419392bd1a2a449d528d07154a760a09f1a4e2a910e28eabaa60a41a748c8a89ac85415528d9e8771544d9ec9e93d829bc1dd47b0a344689b2bc3daae8d9ec653911f49c879dd2ba89274ac77b3a652ac1)))
(br 145
(br 130
(k 8 12 0x9d0d2c52f455d3731b47548a3d4db22a75751ed230d5326a2a50a51ce2bd316920f34715e3ad4ca7730971715e9829faf94327e4e2341b2bba1d9553176609735ea7eae32f653363c86720eca8b1734c57a60a7c5a9822f50e3053e50d7753a3d8459445a354eb18bb9b82f70ab0d945857687a34235275307932ea9608b0d457a9fab9dc20c2f94f0f458ee21e8b6187714d586beb194d28b61a3a2eca1d49baeea629c428f210a6954b0451ec223533bfaf53f3d)
(br 160
(k 7 12 0x95a9cbf93f572c64b551b68992a68b4709f54ec25bc5dd1cb6cde5650cb515327f0f352a3456884d50a752045ca34a8a86629a43168e7f3c8c3cfc958c5545435e93f4ad6a5454368d1ca88bba1d5d0f591435c854d15435e8a3cad8b2114353a3e4ad355466e58479172ac8c14ad535ed0e8f3d)
(br 154
(k 8 17 0x5446ca04628eaabaa389098ac35727f375dd941d6ae9b9375dd4c0553bd5e1eb1a569f26211f95a668a2a48d628c31519b977532569f5e8a8caca8d4d6a1454fd5c21e56a7c1a8c2757622ec60958a8d1a8d5d5f2e6a8abe12b51516af6f30e4af0a26ecacaee6b0d8c4ac3c9b83ba548710e4a9d43b8e2bbab83c90e4ad5c67173aba6e831574dcee515a2bbb1a1f8921f654689bcac87618a88a3b9a34b7a048aaa29509d43946a28b94a9d4bacdc21cd113a499deae255659baeea6344254ef575c4afaaf632be2545c9b31528aa9dbeaf2b4fd64549a25c8a92e5862e53e2e559a992b2e49b9775324e95a7d7a54427e9a58ea22c36349d528ce8413eb961dc4959274ad3e5d89f49ca787d651b3d)
(br 76
(k 7 13 0xa89dc5443fdc6564b545c1a8c5e6c2176a3d86ca286afcaee32116a8c8a29523fa165614f2bc18b92ca8aaf6434d034d950a10abda285ed1421d6a9516a2ed47a99874316a29d21a29534aaa42d45adb55f50ee2286a32a287a2853a6e574aa34a38bd9b9fe560af2573749d2ab902366e952a29fa1e56b58c94d12b4550c1e657372325bd5150e56b1cfca1c3cef59)
(br 94
(br 172
(k 7 12 0x2870f2c29fd1c1367a3b95f51cb98a3b1cde564ad479fb0c456869b97334575584b0961cba7ec3a389bd45775314d9e9451c54d688a710e4aa2d53338438f34d4b438871438a73c92a7523e53838ac2951e68e679591f19c7711f53aaf2b87885146439c5060f2875da345492a514959874712aa2cf6be5142f284d5e577522aa2d36a25864e9f)
(k 8 13 0x2e43c973650b995ac3712121e4a2aa4854257d26e316928495340d36e6107655c6c254484dc4bcd365609fa3a1ca7c1a8cb0b025c949316c3d44a3c9d3e0eca910a35ae4a3d25864ad634fd47a9842b04c0a8aa928eb91455d4bfa8747af94793cc4af8539425daa68f6121e586be43e4f49b295313e10aa43790ab92d2215722c2428869269a68c110a9f142c328b650fa792a2316be5cd5f93d24a9a3e28693a151f4e93eb9b8cf42c3438a895977534a843c433d2be93b441a5454c68e5dd86ca2a6792e6e22e4b4aa42e67ab0d269b21))
(k 6 9 0x25ca749caf8a7879772115795977592564af061a4a1a4f719e93d28f2b909734fc9fac68343c8a93f9e9794de8f2b27eb28512ba38c59082d442695c67a45441947b9b14b518a20d0f5aa16b361))))))
(k 8 13 0xa9a8d8c2a6da524a913f97b1d1c29cee272c14d9575b706a3d0ca3854a62c52f687211265b55925e862a77f23d8717a2f4b5b0936971269a8934d6c254c43d82934da9ebe4e4504d99adec14e9b9cd7e6e152c52f2b4b04b4af45069218b632b3434593ea9cf42bcc12f51658d3e50c5393f3566ea761a3c6c13f3d548d194726e435350ca9a1e9d08d275164aa8caba9a5ae864d5438088b54e8ea962832a153910a24c814a9e44ccf6a992a46a8456d26a18498d28526a8d80aaa13f734f68ea960854d15350f3552d254d1c5a68e2d2acd1c8361147ac933286b293f593c89f54861a84a3133afa8e9f9ccf57a28c26a4c9ca8e24d474a8a10a3d4c8d49a5483610b0ce4a3a751bbd977b3cf56b27))))
(br 130
(br 146
(k 8 15 0x949027d0771b5091027dae8934ea9a25e9330ca0e95519eb1443c879f487cf6a28dad4a683191ec59e8c550cbb23d3a59c99a475726627e469713e4bd1cfa33a9d53662c9047b261213ac94291a1b436a144a5828d8084dc3d3d4c48109ec3e126d212206629d629550b253204939ec85091d8d0f0f64e91f733b8752a6cea92c99e8753269e2aa751ed2f4db144cec62ce98d353da888f8dad4fa13d3eb24c110154a3446e1223709649274cd232bcbb3ea753e272810f64987b4793db6a625193159d432ae9bc8d76c90b52c902d9192445512a8752d4379273db24fa1929d98aa52b3512a2a495648a7236af14fa694d36aa58b21)
(k 7 10 0xb1d1ca6a872f16a3e94e1f53da3a5f1b08bb584bd8c4f4a0a9d2727b39315168623446c9d3f3525a26d42127127b6d3ea6b14094d2366d548579e4a195e811164f98aa129aa91274d95253502b1468368778e95ea905096d4ba78a1c752d44ac50b21))
(br 136
(br 90
(k 8 16 0x1491632954493a84a4a52a893d49d432b27a8ea4e14797c551d23b190f62c62a28e3b279581f491b49b24c972122c92e693610c64bd3ca38a338864a4692155b228e6f5ccf428f2f475064f66651cac3b922288de1269d0fa257618ed45926c852cf697a751d9385ccbd3f43c87cacb3927a7d2cc72513b29c978f8b123a99aac666a9512ea889ecfe3a2a2a34cc4f63a3e922952e66a11f27266a711b4b93f53cd63225c2452a5c861a5f3d162953ecd455493a3e322567b1d959352924bd4b4ce6b630753e9474bca3a563a59e7a28e9a2ef3da48b90b99ea3a9525e5191e3252a7d9ad44b3a8e9389553cfe4aa9)
(br 94
(k 8 15 0x1551461e52e38d4430d67187474f9494a54653cd453838ac335b38a332529aaaa4162b0cd49792f15b38064cf53e794bcb19aa2b673e8790799aa7a9f26a3ca5c25ecf6309d58e5e9e8454ee9f25c7d3ca0eaab90a3aa88720ca393828d522a4b9a8d567a4bc4192f519fc52561b89333fc9e2aa1266266b14be7a8e86f0f658a3a28eab47267672c2a4a7a8e9c6a229c9794628e8e53d5427d0651831a7e7a4bd73679a83ea3aa307d284f73393a54a7a9228f2f95a3a21c3ca9e7a2a2546aa2ce45a5e8b3d549334764e16294a8ca712ea912fa8962474911e53a454bb9229d2c69228c4ba5e58d267a950a94bae66b1f)
(k 7 10 0x2c43266a23d552ab3f11f358c8c93064a9f13644a322267a46562a90a4ac43f96297ae424ea158a2e5715048c7e6a4f449a7b1f2562cc955255454c951f11f8ccd42cf2599a4641cad8210f4ce6b1f13599cad6221e2c59221e99ac69213651cc7634cd73354946487f26c4be6b6711f9ad1ca3a67275c8a38df3358cae2a95)))
(br 132
(br 94
(k 8 14 0x1511539ea9648cb193787a7487a8e5f351469e8a354d6d2e42eb513ecf6ce25f671234faa60fa9f28cc7579891507d9ec743e923508c34551db3a5c5c89ea8cfa28d43373f8a8cbca313197ae51d1164dc9b92e53a9897cd5464c572515433d54851a9c29d622c66a0f3752af392c345a88216a77529f5914eb18ac8c274a1a88a9274a310e97181abcc44395156eae9bd266a12e509d450a0c51a82c90a9106a3ba8a4c3d0b3514241d667a1464baa4aca868b2f025e5e85a78bcdd66e2a6b6a62a35654b9a851a9c4b8bca628520d4757a284887720d0a28672c30ff4bd0a143379da8c246af539eca58b2b2822db412c65a2c68a272b0cb4b1cf4589434552428d0e2aeb3d453d143454bcae5e095a8d624ad754e54345175d1a7695a7f3d948b14a52f12695a7e25e5f3d475531f)
(k 8 13 0xae89fd749a9f52d53ac451891abca3649632f12f3e95d4d67b2913f9793f34a524bc4791f9bac4ac92e9fca68a0774592f4b9d66a21489256c949428c25e4b2f324b1aecd4da27f2f4a4297234ed2f9592f4fd924bd3f94d1426e53cad6212f2f28ceb353e9251869b94f2b09755e5626b3758825d472b4fd932f11f3267e30c55d935312e2c4faa395ca67aa9097c953564895ca5164a52f25221e5e3fd44a6cd49792fa89674c66a750a72c6568b023e33579192b167958c998cd65e9f8a9190c9a8a3f2513e5788f47d533d09ac95194f88fa6c8fc648ca9c48e32af68a1c9a92f47d372bda2a310a8f89f8cac63a9d))
(br 135
(br 142
(k 8 15 0x29c97a5c50d1a11b67a8a8c3488c9dd1a06946dd56311a890a9928a1a3e69328a78dd46ba13992a36ce4c4998aa548f89fb3851e875d287679784dd8c831d49f4a82fad4a751a741f54628cfe5c4b3a5422c458fb512b2a8a55a35d8faf42654625c53a456a26c4ca8d3a244bb07b5ad84a92b2994a8b0a86a919250eb25448b2b24ca7546d116351cc460d59bdace13ac9264b1b0aea4e5619da464f499324346f6c7d6539a1a563e2349ca449e83ea5c8da8a36a9262a891b0f63ed4552324b3d4672950bb28d920f649a55529d928a32a44ca7a29d62952622a458a545d49ddeeaf3da198f4ee3e9d8ccd450d2b21)
(br 138
(k 8 12 0x22c908234b1a1c666a9509ea9e86bd0b530e628ca7630a2d501b3cd6c62c4aca545892b3509d5d96ad10b2428b92666abda185ed0cc1d8c28b83a184c97a8328ece9705cd4545326c737186193a3097419877bb1d5e572f135a889ea9359a18ac9e4a328b79b1846a54a30fa9f07d4f9dc564f25192f2352a97ab862a343cac54e0a795af4b29629514e17b474ba2e3e12f2b2364b2313b1376351a3292828cb1b1cdc48ec6a725e0f258a5ec514658d457a25e519629d4fd5e5729)
(br 146
(k 8 12 0x91a5ec909da58773267b290851f48c972759ea963244da065e48d7723458d4348c9354cbd2b35097978891f54612f2f4592f046a5c8197cd52b2b11a14d4091a8b97c8448d4e284a725e7a26aa1a74979789e92b46d449d5184a67a25e5f351354992e4d69a297294d4fa4d67a24694a5c1f5472b0975ccd51b5114e49c6d522cb231a295cbc9783e8914ecbd021448ca042e581a8a72b2c8c25d732f46cd52ab5)
(br 154
(k 8 13 0x5ec566c7672477316551cd1cf65f430accbcee13a97b394e0afd8eaf2f9e8d1ac6bdacf2fa893d0f25194f3104dd579eb0cf2588c351d56532b13b4ad462c5592ef3db1a471f2864852929b2f548a30a99ed8c5392f238f8a3097535532f27a4e94628e8216f61a5c17a791029d4bd5e5f311462a44ba6ea3618a758ca65627a589024eaa4469622755db2a7a9515251aee2a48198cbc2c553298cb14548a3958a3095cf6a2a99789528c5653db2a832327a0ee97102a3688a325d6795cbe6214e236ca9ea5428e5660497a1cbe3217a54cf4b128a346a24ea6e29d37163a2d449d95a8e52b5)
(k 7 12 0x9796214b8f9f65252d7b4929a918ce2334dbac8454521a68a9a0a464c46490301263519792f29c58e5e58d7b5794caca3a462c6325354118629d6229d3745ca6562c49514f2323e54ca6420c154abf7955428d52a12c646a5e9b94e58eaec513b51a46162bbaba95b16c71f24648d86a0a368fc84518a350cfe4864e59c9f2b2216cf2f24e29d4741959418fcc57b3d)))))
(br 128
(k 8 13 0xa3147a2d642e4a14bcbca29064b84ba34b1a684ba34b19695d534a3cb65230c50cb43b947a18f28d08d1b5229692b22ca7d4d4323c93a6e8ab109b50c9346a9d032125e9492129a1f63e536432923f2fa292f2baa6c848fa564ed2ba6c666aa91419788ca36528a84bcbc4fd1b1925f159a84391aa712b43a5c224308868da895ea38e92927f352c69f89726a8d97c7c4a67b1b1628fa5e47c4792f2ba28939391f2e64bcac29e574bb189ac7d270de4bcac49a8e2192735d2c57e564d451cae4f3d1474491f9a851a5e572fa8895cf52f8d8a1a3c49d1b9ea5e939fc7552b5)
(br 146
(k 7 13 0x2848a8af8ea748b1925a8bb8c88c922368ca8f145479f44a55164a763aa91929ca2a50ca1a9ca19e83fb25151298ecf53a45a1c28e9ad451954a8c5496a49c5a8fe93a749b8a881234b506293a49a056b199a919262a92ae48e7e958a949d4495a8c65e862a58725683a888d2a45cea375a3d9c11ac90f649aa4a1c66e649d39a394323e373d0911a56a60912545922a2c954a763a9508d2058b21)
(br 149
(k 8 13 0xa3cd43f92a0de61abf475ecb4a19469b84a95294a9b4507b56d2a9bcd58b19106439235388f1452c51e53cf449ea2a3549531eca326aaa94b556c76749c989514c51b649314488f29ca354cf4a19352bd0651d1d2a2ecaf093c66963a8465074b26eaa2666a87146465628b11958aa498af2ac931c088dd554327e96cc68e554710c941a4651d95bedd42c76751d2daeb06a2954e853a1c4a54e252b12a2a33ecf40e2a74389694e7d51cc44f5313486090a9d28d922c7514ca557b1d)
(k 7 12 0xbd127b2a6ab39279e850a6abd19226a959ba77672773da9843d9ca9cf4b3a7b47a1c5424d524397a1324d93591a1d3a24d1b272ac939b3a969fa37530c6a9d0c54c8d2b1d29a1b49d9a935aa8588bb9aa562a2aa5c55511b43439932ae9bced2a2ed53355a850d4e8727aa893d9aa544a93d9a88f2a2a6d2d439faa450d371de962bc4d951a5a1ca8a5450d2aa99f9854dc55e864fe973d9aa763b19)))))))))
(br 92
(br 134
(br 144
(k 8 15 0x29ea1b646c9168da84a1abc30d774113e12f6b41af453a868f86f2dcd6214ba20d7a28641d652a992865354341a024f91f9c88b50d860de750eab71161d49f3ca9e362868fa0c9f4ba94282a9a14c7a38bb4789ed4ca4d04832ec618a52668254d4153d1e862868307752aee6e2a628a514e24ca349f0a7afb0257cc596dd543ac8992bf752a743b8af45498a25b47a1d0454c9f5398e4fd5f9e8d9a3d36572327a9ca4e91a668f861a1461d565627ea49dc4ad27339764d1479392b29f0b28f27998c723d2b919d44da3e9593f4b44fa7e96ccc9e47c9b4acba4ad4709f8da8f3348cf2895288fc2c95c9c8f82de37392ed3627e573348d2b11)
(br 74
(br 136
(k 8 15 0x1332160a942d773facc8c566472726613a3cab2834ce4e8d9ec12f392ec9ca8e4739851d3993a2431965938aac9c772729785d3c31e7259535b9c650618ebb51c5da8f45918754fd471279ca8e6909741c2ece48cb9ce49384baaf3915136672a3c9d0691d3c9fc66b21d4bb0ee4ba0c5d84bc2c4b98d0612e8347ddc419768c8bb5494746c2ad77339ad967b1f2661d49f1593da16834ce4e0ea4f9ee3649d1722e27e4e8313993a7b33ad87b1d4bb0972e8d217cea5d9cd330ee4b89d2149712e25cee510ee75264f64f42952f730f33329e55d5142e7b6334a0e3e9b08b26cea117aea6d064cc4652e23c8ca5cc622e7725d36833d8afa7b332ea9eab218d754f66a49d35a3a0c3fc8d3f2b)
(br 145
(k 8 12 0x15726eb8d8d0f09babcd9c493ea9cac4dec687953959d427d5395a329928e51e6e28f4f8f95327e56bd0c1958ea27c27ce642d077510685aa6855ecf453eae4af1226e8fe56ea27aaf53d1f4acb54689f23e9595327cbb752a6855e94f0bb9b8bb8f9dc2ff5728f1fa791f0c5a2a8656257351771f3be254a51d3542cb708b20d1a4b4ff2b13e2350f458e6419dc42e3e5793e15e8f883aba3420eae9f95c653359)
(k 8 12 0x99c7cb5aa6b9cdc9b86c94a831363646b295076323295937334684e51ad92bc9b4fcd49ba56bd21e8f9399b95b0af296732b2aab593952dcd062944f98a0ba7b46cac2153252a6c9b937468abce54a63b1863273372369b92d9c9329ba9d64b684ccd43ba94e60ef3f49d060eea50993666693a2b35055c9c771b28d2666a52a3e9e1bca5157808eb632ec2ad761dcab3a8774c87552a3c9f93515f191bc96a94ee2952e83a189b156730ee63d0c2bc36a746f3ba0c26e0226d762bc6f41a3439906464de1cc3ba0e6a99031a0d2e15e7514f4f52e839aaf420eca1cc839a841974990bb1d4832e9329b17350eaf4faca963f0b)))
(br 158
(br 136
(k 7 13 0x106a0c7d1b2bf2b09f53a8f232468d9334d80ee4551d0735214a88369166a429ec5cd0620cae1dd473d9d63e26a9f9596713f512dc852468d8a7a39d4f29d23627e4626b4726a9f2bf419594112e2aa9cd3e177117185d163ebd)
(k 8 15 0x236aba149fabcb19771f139939439991f5448fd648f91b57dc5019a91f25a8f9e6828d2be9c93e26a5ae5b43419734e4b5a6a838faf441a1e43d8a316562140ce37a2cbb8a98a43c4fe6e53cad0aa1041a154f6535818e4fdc6ca57a9d2b3c842cb43892e54c7c428a757a3e79a090f23f83175a8cac5d91f878a727c47aee567909f2caa76c897286a78f9ac2acba8f2a78f8a7579d66a47c5790b4b9424fa0c8789598e4b4334294cea4f94727ce627e93d1c53c2c4e94e388af29e9b4127d06791374b94e0ce9fd954126e2cb7ba1a0ca1c7e8e2bea1a154d25cc35065628f2b4f9ad7b23))
(k 8 14 0x1372758c5395f391b25790a9d17647caf4b67250e9a18b39a0a348da5a4e49f4064e13e7350d4e29eb9c9d0612e458ee8312e538ee25d07398fa945289c9a3419b94129537958a3c7c9ccdce62154d31428462d8e562bd1f1354fcacbabd23e5ce6e95a9506504528bb4e4ef371362aea531caea71725613e53a0d3a13a54aeb4714f5333a38d044d6569f5e90f14f54eeb2b21e43d4e95b444b50a38af4a391e346869b85e9b2a70ce9727c1dd5e6ca2c6c95ebb95d344aea247e2a314e247d2b43cab42d051a1d49f25b2b08fd1c9fa794126a9f95a0c43cbb2868fa0cba282a1a16834292b50d37a69dd4b2308f9234ad4e8b3a849d4e7525d0a2c73f51cb1973a0a8f65127465075507b9587320eaab2a153a4e51f2576306393f4747d2b53c8c91845a14b9a6e4e147b2d3e3e5444da7c29c9745d374195a0d4b11))))
(br 140
(br 90
(k 7 15 0x27f3d4bc53a1eae88f1aca927e7a246af1069f2765e43c29e168789da3f0b9e9ac8fa0287cbc8f82ae864ae96acbfd0fae9259e90143d5215e8320a551b3518ea58ea14f97ae35d5365648d3d539555349d3fc2550699c7ca693b2b09f9ea5e759ac4448d2b4f84ea5caf1069f106c79795d09a1075d80a352a31c23e8d95f3546a562a99)
(k 8 13 0x1070b43d2b26e546571731c42e9a42e72272b290fa6c867a18f4d2572321687c5e8ab11364b448cd653abc97a6d1625a771fe4f616af4a895a548b2669b5490b4e4ad9ff2b43c47e169ca56c70834253f25f39858834be0287a2c1e480cb425e0287c7d3619d391ff2b48c8592b7fa0d5e954692d14380c7c48e720de91a461625cc74be0287a2cae87d4ad399684dbfd2357a5563351224d4368fb4d4589090bac92b23f0f9aa2d1a5647d2b3610ff5744cc9d95f4347d1b214aeb29911f3e8acabb0125687dd413e58d761e2baff80d851a404acdd4ea073879dcaf4ccd52a25f2b4d53b15))
(br 128
(br 151
(k 8 13 0x1072b468d11375396b24b0932266429ed645894347c9be251a4c88547d2d6496f350e68d89ad0e3e097a1d3656285432429591a96a148fa65364848fcad060c661a8650cac4d6871f12d28686959358fa0c3652da188350a3e9b92a940ef358f8af2c4c9958af24b2b23e57cd44d48f95f452cb25908a2a95359589da3f2bbea2d1a53caf4ec53e8629542b2a77212caabb1c5793b52aa69a0834bc7c1064dcd63ec709741841d0d1b4d8a508d51ee3438fc865ac50af14b1f9a8959b28586b50c7320e3f3510a8fc944f93527e57154682566a54a373711a4ee8264cae7ab5)
(k 8 11 0x484b156454e6e2c28d2c499a1cd44d962548834ac2564dd0e5ab1087d0d621dcaf46cd52ac50b8d854d909219a8a14ed2d2b68330c2988d4d9062432d4ecd220d429592823c832666a9526e9dc862aa500afb0c566a8d0839aa652ab5095528b0a3452d954d9095347c589533f165968566869730d1a50d4fa6c868a2c4a553487a344ba7f2d0969d6b6a18b158c4bd0e3ec72a48f84bc7caf468b11071f1ac55e3e9796a566a0b3a4e8d4acd453cf56b0b))
(br 143
(k 8 13 0x8dd8d232869193953af4216a0cf6470f17b0910626d6226c5e9749e9e429536256c90794baf50763978bd0f32f0b8cb54552516b19193f4c450687211364b89720e863252358e6335149978c95885ea5cb692f43908c92e691af6634526a1129b13fb2d0d236481dd372f2422157a7907b214ee5791e1eca54ba55062f423d07170bdb8d246492f3b8b14bcbea5537359ccb61651498cd44ad164d498cf4f214a834bc8e1ec5)
(k 8 12 0x14343c0d68f29e164de1e7510a9684f441cbd0a794e87d097a14ea214754aa766a4b49d4cc544b89a8954ba0e6e11648e1f2709a9e67a266430b53af412f13e50cff3541c3c27c9d9889f29e96969359ec257a136c912a26cd92f65f350418febd2965f098acac1de2a13634a941a54b15b3899a929da964213b159ea12286772874913daba9341054eaf373b90a5544aa8f4352cd61e25620d4a234a1846a5e571b9aa549d95e1363ba55924eca14b54a26a9546c8463992a58529524295ea49932b97c24528a90859aa56ae1369092aa5a4c3d8b25)))))
(br 98
(br 143
(br 134
(k 8 13 0x13f1e4bed24a92922a66a28c79aca944fd674394741052d25599a896d654526a1a4969e6b2a52f5076312e438f25ccaba5e860ea9bb18a7a55632e653cea79418975182555e5a87952d644ba8e6a20c97147355e879484a3a0ce4a2a9243d2b5166a51c8723c68a3251d1628b4795a9c85945b28a95166b7551854945a4af4caa9f419e89adcc31e8a9aa7f6117b3d12a518a714ea317a29d4a83468b6b1e832b10a418b0a0d4a2ea7512a31a0ca7ac2a5468a70ea830a951d168347acc8c3a9024e6825483aa56835e838851b0a7283528a38834094512b4bd64eaaf2a4a3a721267520eb2a514595a8e51e924cc939caf52a12ebd0f244a942944b9948941d1c14b4714a3ad151a23cb3d86832b216a0ce54717)
(br 135
(k 8 13 0x1314e521292292a0a6d933d17590939525214c57b4515750ce6287214185a94a539cc52aae834b8c7d0cb2d8d361367927426d0e53a2d460ca1954e3ba4caa860e0531aba8b191622428324d4e51ce5ab350bda58bd276ada97213b815337b5957a598cada2c8308cdae6a49a9c63ed6a593695e4d4663d2b0c695af49aa8a8b146b108326d57bb8a39d88ba3cf45768f4bb1ca445aae524831528ba38831dd2650c951414f57a42cd54aa0d2e5154b4f49e94b45494cf57b5d162a585e963479ed24bda861173d55ec735106abcad4f23)
(br 128
(k 8 14 0x2c4810a758b1c518b19cada7d0c72049558845a6cb536826e72b1205229898714658ce4fb5d15d4394625ca1a055d908b0a72649f4a54aa3427e90a96ca5b4589467d12ea48b19ca966a286c7a0cb42be728c9924e4a3192576b2b8d0e4226ab116158d8c22d6343638a34ec24335a1d75534514fa197531c53e8721c3890d3eaa5d6fa58c2bd229ca8eba52cb113968a3428eea90db458eb228d57a5d768a574a392852a8ca195d51853d8d8f4b0732eeb5d3e8615bb2a9e8b51c865b29025e8651cac38b24b1a2a4a0813252a63a0c8ca564598e24cee2a4af4da5e6a2bca51369728a1e54b2128a5066b2b2ce49539a284ba73459588c840cae728312b4da5e6b7d4694128c25d264da945194a14a8128a588c94e54a974acd449949a1935525364a54258b1c4a91a5268a51562116a4d852552c865b2f)
(br 133
(br 170
(k 7 12 0x96a9452b44bd0ea22cc7566733511e4589722ca628b49255376309518cada2c8f10e9b3792d18f12b174d92fadd7531a584dc5d2ea310eab9212147118ca325aa497a29c9b2ef9390e3c4892d3ab1d2e35463ac464cb6e657463a6e97430ea5a82ed757326c975284b55e449d4518f24b642a545935324ae83a9e48996a952a1933d2823c8a5649d429452a865212eaf12ea364d157a83)
(br 156
(k 7 13 0x53d5b14f7d29f5d149c4a9e28e769105794a538a54ba2d062ee63a3697a1c8431d2eb1a47291435392e3d946324a1a96989d42bca74aa9648e5e3256214e8b45d461dde8a727eaf15eb19471728614f634c4eac72e6bdc4cb49fa9229c5395958b1f7a3254390cf458875639572dabea976315e45a8e2e2c4a129e9eca5315e94b28d7550e4345)
(k 8 12 0x524529e42255e5254a9a96111298a54a3a2c5c48e7a424ea42422ce252cd550ca68abd2964fe3250c8312e6f9094b4fc378b1acc245493f6a97b31b1841c8d270792bd462f54fa1c8448e7f639aa44528975184bd3e8694893a8d2398883425211c44b93a25d5e52552525625fd49cea14aea7e9889720d4390d867a5955d2ca91db53127e448a327f43b289791d840ea83518419e4a35784aa256285969232525254a83054c24e25b5494296d4b7135718d909495b421506bd4baaf4314616295146bd96857a8ca7d0e4228d5d98d868ac9)))
(br 151
(k 7 12 0x3d95d56d495e898ab73752e2e51c9154a8c578c92449ca857a5495b28b4b8ba4c25c8b918a95c429543391371c5255292554b2526771425298358c9ecad164f5614e4b0c5c9ecaca492b8a9474ae7a7912b9ea44958a52c32dc4a857a6252963a0c54a56325265245291663a0d25c18529152462e2958f3756cb392263c96c69b)
(k 8 13 0x2f441936a514952895a0d7b15106126bd96d2c4588b4dac429522575522720fa7929506bd1064dcae8b9686524448a3c9b20cb992e4194c52917718a81f5195491e0faa94d9d44291a1526d4b48d47936c91420af8345a0e8aa32aa438872f517a58a92c413d9bac51e8b2564894a58a6c5e90e9f93dac8a92f517a5a4c5e8accb53d3c90e83b18a3d2c235924f5225157b5d0c920e5a296c9a2c5c9d883564a3d2e8a9ecad47290a2d1c8725e5651d1622c96cad4e5454122e959432d514959455ea2c3aa4aa9ba94128e2f54e8b2822332b4688d284a9aed149594729d172d14a459495e82f50653d84b8db4529ab49969e4638a497e8a5846397b6d5265a87ac8bd24c53883107455e8753252554a8e96292a0a44c90fa53847a8d39464ea64d145e8c945cb56323))))))
(br 149
(br 134
(k 8 14 0xa54dd4c4dc695789ca9682832a608357a366a4cc3da0d7a9515e23cb5106af4697f5cca0a5c424c3186a1accdc428f61746f3486f57a0d7a092cb4afc191a8352a8c9a94117a25a4729a8741d1c51d7a96a9c57a5a2a69a424bc9e4a95edd54654d432bf4d5bca9abe32775051d16ff6f9b8bd504a2a6e83a3dcc050a1d4ea3035a9d467515e5292a13aa143a0d1aa9d5c40aa2312a7a0cabb12baa9e8f2dac8ac952bd12a53cb64227f590af468a3dfcaccdd7b731474fd61accb67b23)
(br 128
(k 8 12 0x51cec30e4251d35410a351d5364921576b2a091915f21a6d1443edaa68a39d83e91a5ac655f35081295060a58da6a95106c7a7cb42bca9d5e9615e2bd637d5342f75daba1e8cd2cae9578cd6521a289ca2c8515ea329257d2c2beba5d55d8cd666b2912e516924554529725579579d959494aca834514f45aaf351194a94258d53346ae9ddf51a10620e8e9bd3c3ba6ebd915a7a84878a531e2b5752435aae9bcee9b2f)
(br 135
(k 8 12 0xa12d46a91a08da2c5d2734a8c272bd2962e4d7062971791929147232949c90a50cbc3ca93414ba0c4851517aa4cf64652421d46bd9a88728c54e969ed5ca0aa74994a9c9a9539489e9a6922935350a6c8ba462a69a28cc39488329c9b25e52d3d94891aa69aa112f52d3d949094f460aa661ca66a13aa9a6a16ae52ca31875729c97a6aa0a9a8112f9492fae8438d32f4e921a6a941a5463b92f13aa54db26932522e58a9a948811deae0a161ca4b1a4854b0c46a9aa31de7719)
(br 132
(br 140
(k 6 8 0x5194e8d17d97a2a45d3baaa752d08b4be2a4ec306bb59a2a5ab110653916469622bc57ac4a5c94a708d57a0ede15ea30a32c51654b0eb735)
(k 8 12 0x5249e831abcf25250e4d53953d4c2350e1aa46a9e969794725a9aa9c794bd17231225268e234aa92f9aa462e56d492a52e4d4468b248c5d294d869478bd2353508d1ec91ab89e9657b2953a8c3794e0eaaf3c8572949baaea39bd464a50e14651d2da5c8ca4aa20faa3a28a396c5d2934828d7b17147293d8872b37310e1ed475717b354f4216472d4689aa7b81137518974de475713591d265e831061534759d462a69613b514ec5284be5d6fbe8a7abe8f499788d28e8b2a4618a12bc57a754a11a97becbc61aa64ed1b3d12354eae55c61abd534b9489d25aa525e4bd4a8b0a39d8f61dea648ca31473b97aa59225ea9986a95244f55251cec14f48e5e8326d3a071246baa34f52f4592f53ca5c8d52af08d5388d518a728d164bc7554a166b25))
(k 7 12 0x565291369a883b38524d25ab24286a2a951c942566a2a6a7153cbafea3a5e7a4b5350b55397f51d2f3d14d51d2f2192c6c4ec5655e9da368a173526b29daa96252d494ee6a0af4ed1b4513b552b32d0a34ed3a18f452bd2d4ed1b4d08da295996ac6a224235abc4096349029b2140b0d5e83ad94528aa315d5368b5915ea2d2e5319)))))
(br 83
(br 140
(k 7 13 0xc112187b544194358d64878d131d1b4d15210ea141a1e2dca6a5a819c840ce44b686485074d4684b8e74328c9cccd630b0ee57877419670ea2450283a589c9de66073a1a6677a78aad0c57d2e7e24c536962554910b4a952afa1c04286af4b67f557f84bd0c9fce63642d490c16aa6e9387cd40af9a9214fe9b4f85a12426732324aaa87928c2bd3f5269b4380a1f29)
(br 146
(k 8 13 0x14714aa4ce4a4c8449a8ea92c24d84092749548a92a74990c3c4d8a9a66c7486722044d93f9ea4d532710e21c9eb1e122553d48482b1e9243c499474727e43e7a4e893406a64f68f0513f5247d2760b4d24225cb5a6a7aa19474154bfc90886a4e4e555478d822d539ba4e1e153054f454cdc4f5262a69654e6f0f46e1213393ab6932be7249ca3a871b14ba0881296a6a1c3e93351462caa1cfe7a4f6362a53787ca49e9464245489d99a2a84dc522434b720b5320ac7a39092a4b2d1caece49528c82cf66e2a61a35128c8b54997294d1a4c3c43552a498f4713587ce68723)
(br 134
(k 8 13 0x12d12f434dcb095996935586934714faf8c4d4e5a2a6a5a4ce49ba9e8d94f4dea64de865853d50cb298ea9d3e8e26c4b48f4de8699ddc9a93690d4e732716da183ca9531908a6aa424d168d29a2b693b09375393c3c51a7e15fa49cca3a78a12bca0cb44dcc496a5e8628cc3cfc4fca393d3c90d0c9aa6627aaccfe5b634184b54945946a9c9c58f373f14958d338d93f4cd5393d3c2947328c968cd33af852d4cc717b4f55d2f439cc2c9e8a30c74d6cb3d9b93d0299e50a848792965aa998f4f14198957ac94b4318e564795266e63c3ca5aa4a2cc7a1a0e8e5344587922d46a90a5b0d261f23)
(k 8 13 0x8aaf52927b47246519061d6aa20440af6730b1235e92346e6a52c5ecf6530929652d35ba90922a79149a29a50a516723544d4f2814e87506942a72bd9ec3c4988a92742e6a85589214e4a1ca54a2a641c84930a1cd652854091b2369bca442d1624e3721ae8a1a1f2929250e1e524ff9fc84a19528ac6e9a49c51aa49483da4e4f353e894927a2b4450d5e4dd3908b2bd4641537499e6cb214689514b54e6f210d10e721a1c2c584d1a49498ac9c4dca6a534390c6e5b01))))
(br 77
(br 167
(k 8 12 0x4b6028a92d92d4c31ca1aa44f6a7099285090196d4e4229641d0e333f09d325554564b330aed2c973443a94208d57d0d2e15e50a356f21808a194321040a2d429717755e864856e4cd52778c850d532de7f0114da49358cce61b0b20a528b63250113397b444b60214b059290542e8699c84564958092d4e60b0d4b91920b25216416730d5b886d8d334be6f1b17d08594db494905346a69fa6b2d80850cf54d08d2dea70185898ab2a12ae3daa7390a1526a614aa19cc2e1b27)
(br 161
(k 8 13 0xee43c2c97a820eaa99ac3c509494d54a4d54d548a315e5190f356894928527878d18d92f31c2161e97cd62a07782aba1dd15a6d2446abc2151b39cb64301057cd616484d14d49120c344eaffaa93f55cb1122a2cd6721fe5253f97ac44fe8b29145588b73b98115785d145165b654e55f358094d16f3587c642a56d2429acdc90c9e0a11b012444169268b2499a5c4060a68a6b3712e52a0dfe485350b298d41548859abfc9a94216e91a4cbc5492182a5e9ad4e1f2525a909574191b4d5419c8a1294afc844b6be57e6f1b1432703ad8d4a98a4212e5bd7ca0abf378da4f390a5aba4e8314914b533b95350c3e0b0d)
(br 155
(k 8 16 0xa34bcff15251c3c909279a921242948939ac3d1bae9354551ba68a9c84a9c9d1b96c0490a5243e6a4a4abacb350a9649059ac9ea62549092ad113d2450143eca0c480a1f6549946a910621ea9294b749849c153d10f49d96a75b27a90ccdfe2b611b0fa5846c3d2a9329659452a0ca0aca9382d8c9684ac3d0549d4c5084ac155e96a8e2e2cb3556c90a6b4b0d1abd4c13554992b0c16c6a9c5e5f251fe4a5358085bcd61e45c52e0224cb187cd6e64bc54ca53521e43ee71751a67191265d6b224d525dd33243539c8b9ad69314a1dd2763126998af296c7398d84694934dac90d4e1e414a128ca52922a54949852aa7494a8a151c3c626a6296c65cede2854999ce62f0d)
(k 8 15 0x15f5522e8da5f091929c8e64192751c2d0f12187854e5b219f90f9785ba5f2d8d9212845661694d1442cd4429a220b5363a372d93c044fe6a26a9126b0926b012530f4989fa5e1de2eaf41894c9c489352461287c5d4699c644cd2fbb96e8b897d8c4fe0b3312f49d469986f364cc5bc6c8da430f49ca5a0287cbc97a365960a52ca091b05b9c5d2628c526ca44a4c9aa829fc6c24d924d6732724e97c050907745d2626a52cfd2741bff0646ca495f214f45ce7e25a4bd17a4a94a3649732848dd26aa49e730523697c244fe364d64e97c044f6ca4f517415294bd41a4c3ea7252724e67e11f3f15996aae4ceee4b6a7399389349e1e12a2960a9324e98931a0c3e2e1e54127e529cc45a8c4fd27a99473904d62f639f8a593a0e170d))))
(br 71
(br 161
(k 7 11 0x13963c2c9a93518eb19c82c67ea11deaa1a3557fc64b3a7a4666a325521493488b0da6928522a925b2182c948c8a568851c6552146d1129638b1968779ac64398ee4294f50c861612d14296d3e42972c3378d89fc1496ca64f012ae968a7a5d3749c908a596c2e02093d854a49f06abc1428e5b4125a8dcd6730d)
(k 8 14 0x1554245184ab45218a8a524691246c91524b6428914a48935649137327264d846498e9acf60a2a52327e9ac6e132513a84a731914a484774652a295a210282a4ca31474d54851cb64e2a63701050cf6462a47780830d425191327147179cc348a8a6c9e16192a9848854b4774ed3f1a230e430b12d61c6c27f055294661c9e0246c2458f231494a8c928e4254bfc9fa7693a37010a316564c8d5309929292c49ac2d090b14aa121629585d544d6173910b49d46116a161c06320a19bcfcc722b0b142b18a193861c6c61c9e17011868d852d24bbac2a185ce61b4f))
(br 65
(br 161
(k 7 11 0x12f4d5470f42c4b98e2bd21829354861f2511a9a85155e51cd67215757b56aa13557a042bdab557f9215353587c6411b0b5790b21e97216a368853d421ce5aa5272a7abe4263c049089d17aa528e4e1414bd5ca0986534a4e3c5f4398f479188c98743abc294af3b9014bd3c3a93da290e5192d14a7514b454bd5e170d)
(k 8 15 0x94a8d230954852e48d5eff094945a3a6abd51c3c529921635b54b2d5cd121dc9fd953512950b1e469389f9028928cd10afadc84578a3528a528d92957fa1224c44aca689659ad8c618c3b2aaf4b1398ba6b7387c94368af40a129c894a6ab528e1f190ee528af295a20ee8d232b52952a4861e14b2d93c044e5595de4e295490f224ca5b99dc1e5425794a89165b1ae62bca53cd641e52644a329508927246b46c62745653968af6d6272acb448952a8e2e1e5714d40df3144a930514ac29a35928aaccf46894a14a891e6ca17a7929aa5a4d1e470d))
(k 8 16 0x22b5513997c250f1120da3eaa463ca5220a5b9c8c596ba2965b179c9572a424e5b17648485264f5154855e4ea442a454cf521579174852ec97f850a5ec707d4f52225f2364aa61248439a5c94ac211a4eaab0552d61b2965535532544e6da3fd2ee659452d1b549ac35553739a96590a4e1f2509314d49cfc959289aa562a30c96abaadd4e42484548b539a5c4d49ad3552236429387825ac3a4cbe370113a1f4ea948758485796a5348154cd5298094d9c84856f43121256962a51735921ad82556a54cd6e69387c64ac959262528a9879b1d46b22f52b179c890d4c2cb7354cb2aa69549c5e1f0d)))))))
(br 128
(br 83
(br 90
(k 8 14 0x9ed0463c54366b29c893548812c49fa3632564acd8d438acd4142a1cfe4a2a6364a99ac961e4f449946225371b34fa98586a7512a757a1c342a52654c46a7b516ccd4a1a7a29f5350e1b3f9394354d4927c4fe8649aa637051428d8a7a851b08343a948fd061a2a454d3ca195f190953e89f9ce86419471f9ac2c9b93fa182a4fa812944f67e95a364a2c48fd7458cf45893e549f447c9faa6868d9aca449883b188352ca5a161613f499474b182429576cd4e4e2a286952434a99fc9ca98ab9fc6c6c92a5498e851061cc8385a36770d128e168dabe8608d49a540aa93a58939faa4a98416a6933667e4a4416a69360c9c9fc6e6e364429b2c7b069aa8f4311a43a0c57a8e5631c6898e5484f470950852be56a3469192a5633509ba4a95468a927e8da5a4c58a963f1d)
(k 8 13 0x2848790f20e968589ac9ea64d48326ab38969e4e753a788da4c08949c364e4361f539b8b75a421aa686c11fe9a844c86861943c9f4893988ec8546b123624c54c761a27e27f1ba6aa446d435491b8ec356e1439fa1450848cdd46a1c85628d14926b431cd6224caf0734cac63a12659e6f1d8691b1424d50a11285398a4a5b214d686b11277fa6a21d3f4d6863981e6a6a5c9c86c3c508869e4a33749b060a9512b49c992263a2572d90886a4283579434aca1a3e95cd447686b76c8419164fc744c88385c34565298e9e4126acc74f29513953e4e9b88593e6d2567e19479127ab95350e5b3986892a5b394a66b05608a111a42c8d4b84b54e6e1a4874311fa1a6c3e85b2165a2547d8a8692151f8e9cd62a5))
(br 80
(k 8 14 0x774541439fc869a8aa345666e46e5a9384deb29b15e96d1420d5e55908bb08b4d906af9f840cdc20e6eaf4a8a34853f1367742c144b49b23c5da0ca6c54a685ba6e5f259092f95a94959294392a5361a24f2511a106854492d11f1b1534dc9c9510f3b91213647e0c93d5cd28d9cc3410a4354a9ba990d25a86a9493a3737498b9a872741cfe0ac10a1cac959788b27c4292a46a3e0ab1106575270939fc6d1e286aecfca50fa2334b416bb299292b8a84fe4e8da868f27e63cdc5493f292c67a1dca52a649d0646c41946299579e9132747c161ab5)
(br 90
(k 8 14 0x2366b2f0874bc23487b9d2d2628e9ddccaf5186cab33514649d46c71d0a39a83ecd65e4d6522bc18e8639a5ca895ea30a9a8a4e18cfa2a52a938e88711a8e8afc76ae970852bd0e3652915e4568f2f4bd0ca895ea3959ac299762bc97a5cd62aeaf25c31aee8621ce625e8d12fa8a7e8daa5260a9499742366a25c4ec54dce3e8da4e3a959b9dc25e6a9ba56174531acee4291526b0b1563590f1d14b8594b25d2946ca5c2cd64dce6770e685a182ad4b4a94b35c748e87fa371d4acdd2626b1d42c4de3b2b14b2ad3b24e3e29f3585d45468f24e2530b4291542c28e4f1d23a052c75299fa1e1697abc878af85a5e770ea46a168611a648af24d278ea54a34be6e254295471d075146a58e92f8aa32af21a46a165683)
(k 8 12 0x4f49a9598f92123f3585aec25b2f9a896cdc9f2568fa6c7911f4d8d247d26998e84dcbc47e5f3525a23c9b8fc75562049909f4cc755e9514b4be3e28c4bc7c934784dd271f3b88f049c7cee46d1f1d11b47d364a2364ba3c4992796a0d564dd1f4348fc942971d8fa4ca4a5a4863eab63847d271d11b47d264ad069910a9589b1cc26e3a938fa1ca192b50c49c7d36418a1a0e4b2f6093713f2430d8591d23a9790d38d0c8a89524464d0c7d8ea1b3595a0d5ea5))))
(br 134
(br 144
(k 7 10 0x8f8a714642955a1a0ed6bd236ae90629c834f91f9ca9429e8e5d943534266874128e9bd944dd1aa6893de53250eb3455e8b0ab251532bd256af52c8ca2a569b92627c9bd9427ce234a734507faa92b50e8a995e81dd329caf43b90b41abd4b1d)
(br 158
(k 8 13 0x106af13e43ad45a90aa0a6a8d131b5af25ae72bd23e57853abd3a29e834dca74ac51d2b2edb25093729ecb4d28e538bb28e6f414688551495a7ca1a6f6514328c8753d4cb88851274294e753cde44ad3eb28a349d434c4b8d14d36911f388a3a4f4341846a4e8528628c875a89f9a91fa29c54d539275366f595ec8c5d884cd5824d4871061dc939baec1c66a24c38a0c539234ad067925653a1ceaaf4e8931274d5069f2729aa8c515462b284cd54553a344194e424a71c4f229d469d5e94711e7112e27c9795a0c4b91e1a69a11f438c9439c89354828f2b9197c25ce26946a9c958be4ad0649ca3a469ad0c57cac1ece29cc7d4e870e242c4ad0653d448c9129d468919238f92b4194f5128aaf34a8d6b1d)
(br 81
(br 87
(k 6 10 0xa72a75751c4e94b090895a94b4513627295cd543a3c7c10e8309d8e93551682a738810eb526f35a891d27c83a29c6b32314113b1d23e919ac9ba0ce2205371709cc7e2e4388153d1d4e54f0b)
(k 8 13 0x41a6449c7426f4d504acc8d1da2879256ada6f511062666f2d2b69bc7c939a89b21e4a8d15236547a186ca149ba4c6c9398ec7e6a47e161271f23a9a92524b414d63e495268d29447cfa1b3354090b48c95a471d4d4a08d99ac7c9b8a78fa4d1a5290ea20a6c9e3a23b611c5258f9268d13528506814ead4a28b3d1e3a2d487a16b226b1d42cfa42d4256c46a46a1045d163a45e4671216ad86f1418bc8ce31f3594321e514a2d64e32b42c1ec7921c6946a16247514e49a92ba2d1c22e466b38c754e159506a2712a24253ea09fc3d9028d0e24d442d648146cdc28a711fe5649e860714ccac95d0cde49d3713284cad4b1d13e26411cde85468692a245d14438d25294542d64e323246a1c2d06bd))
(br 67
(k 8 11 0x306a98a9a8eb56c85966aa3a9d7b4317aa9a872726a539352329d29506135295069914741c257b2b0a3c9493b192525e671f24eb1aa62d4c11375f998a72ec8e853cd4a5aba0e8658e3f0b06cad453aaabda189aa4c5a97abf91953d0e3e1b2b52f453d4e4e50c274a541abca194318ce255d2751d06bd959975842868b570af9aa8a4fc9a8a7a2d5e9b510a95a853d468b470a55fce226abd2d54f1f0af2fe77145a8a3ce22a26b29abd2aea3abd4e505451194ca4f6551d074391848ce248d4f1f16a20d5eb191f466aa2ae57c6576294baad6a29cd0e1759)
(k 7 11 0x3650609c4193f2353a6450d4e41a2f551d44093256c3dcdd760fe91a0c8ba4627e4e53d344191e26f174daec4dd3648d4e4249b88e5d41abcea9d2b64ae6e56d373982666ebb2f4aa13647a649baecbd3aa34a09419a93550d27b288d4e92b4f89f8b98e47c712573720c27e6b2342d5e85)))))
(br 132
(br 94
(k 7 15 0x246834ea9651cd4a5a7a48d1b43d479aa9c5189e9544e53e675393191db6a7b6713a519234fcc50610e4fa3a832a620e969ecc54e28421c3e8da59e6a48e5ad528a9ace491a6a8551834a8c874fa0c918859e9233c8834393520d46a74697345c970455353c8d69f8b81e62e9fa392eb988ad44c1cd546833fcacad94e2ee9229e3a14e859e93d0655383eb568a9ea36a31f)
(br 82
(k 6 9 0xa99ba4c26aaf95a0c929063252b2a29ac96c69b03ecd55e5253624c9b8f94726c4dc7ca19297447551126a90979d5269b8f831a6c1f448cfb3557a0e568712b48c8fa6e4a47d5623a9acad5ea3)
(br 78
(k 8 12 0x8fa1c958874d89b136929363e0df374988d21ca7a6e8f9e4eebb25a4ae4a26c95a2e835192d4dc5192d41cac96c7cf247c41cad0eaf09b22e4ad0f6723e3249ad1e6e19d4c66a8310264a529aa6e572f2164ae6b3d5788b90f6724a4b54d9bcbca6a6b3d5dc544ecbb2bca3091abcf29ec666e04b6ab352aaa8c6506106790dea34dabe562a3252ac1dd619b88713f32d464abb27a43b043b9564990b29c9b51abe3f1d)
(k 8 13 0x4990aaf25a3694d4b50aa713e5593158c95ac68323e934dcbc15e8395a3e8708f9b88f919559591d8f88fc5ca48a72be3e55e9f2311d8fa4c8ea9a24d4d579e696053c75271f2a72b439572472b0979181ae8f5d475271f10a8f92ba99269b9792b5249303dcde3a46c7d46a910e47c4d91d3baa65e12fa4cdca4cac18c8d4755211a7753d371f5d91f26c3390e8326e1064faab350ea9b9592342c9b8fc7420c51a6e568f9f55e91))))
(br 135
(br 149
(k 8 13 0x4a5354ea7a20d3e12950a964ac123e2448fa6a952762abb08d505462a28711a4be862846712f3ed4646972469f08d4f4a1a8a8cd611a2367b231ec47eb22364613b1f9aa8d4e0faa550412a9ea7e6a94a82d925e94a4ea10759e871a1a4e46a1506b50abcd5275195150d5516dac9b227c97318fe55d2f25f49a88aaa8e533514397a4294cf49489ecd5aa4d65e262b3cd5274fc55064c490a0c46c8c10e51cf51b2911a4a91f3c8f63049d1e5064a53151cd54ebd)
(br 143
(k 8 12 0x98a7b0b13a1d67b350959aa5c9a92ebd0819a935a893a4daec28eb53595614b1d2ad37630bd9e84aa4a4b9562ad4ed59a9574e4b0cf461e8a9bd645ea6e928b52ec5d9a45d92ebd4adc4349475d97a26e95aca975d8ed0c538939368717aa7a890b27a9a85cd0f4b17b638ed46ce4a50b0bd42cc7c77474b2a2858a76328e2b8b54b9ac9b3188713549d0b4394ebd45a8c22d4e58551147872babda9d3b161bdd8c50ef7479e89486aa554917aa79a97f12e950c15a8e655a9e3b7b182475355ea2eb2125aed457b0774ea4a60d5c5a95651a9e9723)
(k 8 16 0x42d35216835ea8ea58b551947b18609474b8c9491469ad2c49c4acd4e651d4c8e88121ea6c1928a34648c97b3d25325ada9c9a8fe5096722d4612aa2b46a498c93a8c6caad6a13a6351c5193a8714248c3ca92634e9dd761dca12ad824f54127b351b31d1359ea3ac12b212aa29cd329388b61cb2949264e76785af54e304d908727577154d91d23a9b13d508a78eb048e89712ea4b666a3fc4f48d3bcd51d53ad63259c4f5b2428ee13a63b3a5c255b2ab26a2aca12764610f474becebb304474276df35a581ccef35b38ab28ea62751d2549ad2c9acf582a7182273533663a167a9aecc197a6e4b4324a1cc792857a5a87b5d96b13a1b335b5d0c514fe5d88cc5d6aa328628e6a5aa5d064949aa3a54d492853abb14ac14d8a312a50ca393af454e6a2f63a3cb054f37)))
(br 133
(br 143
(br 142
(k 7 12 0x1229ed5d3b15e9d2f44e94348e969e89b2950e15549d6a6b5754655c532af5d2af2316a7322ea3bf9c49ea5a9c89ba58ab16a55cd4a53997329660d899f86fbba1c55d5c55a96c7a182d4de98c5d275186b2ec9fa86a5b1c4d53f5feb2a5d5e4695156564a50bd9a94b5727eb9957433982cb7f9fe1c5e4bc9d52a2fb3fbfd5c1ae7f3d2c2354b5ae8b5c3aae55d2e4622d46a7)
(k 8 13 0x2b252e62952b2aea63491314aa9335037a6ce2a49594d5234a94b5cca33d94358eaf3d17627e98ae2af242bb9ea44508a12b298a676a2bc4caed2a2ecb9ac252cb448df55d9a97326248df453c8c4a94f599ece45594a2aec61d68652418d1748a8d435785cd5da19c49aa54a1d25775529248d314892352672575190df31aa8bb55539146524a79eca4a4ab65554f319aad4b58a3254a75cd239a9491f4a3297391314aa92bb968a72ecc948452e42912ce58ca348d2a53cc67abd))
(k 8 13 0x2bd3907741d8c2a7213b89ea9ab526e4f4f0bb9f8894d8951425496a2d67e8f63855a921574fc6afec929f6312d6a97b2105ecfd061932d2f52b1db3d0c50cd6139508f73d21d8253c9fa9e8329ea3578af4b457c75154a88aa3aaf4e894a6b3d1469d4756a4fc4a64648e6a9f2be9f89aa66cf1d29ead9337f93d1474b9ad549ea97395ea9c1dd069c877077abc5448ceeb51769ba786ad2d3f14b9a87738a93673048a952c72ce9f8a911a2363a953b8d550ad42bc9aa54b3aaf495d9319c88715e958e84aaee2a9b11d5a8812d426a75aaa722563aaf3b96729250ad4c11fe13a65244cc923779fabd0e0d955cfc5d8af2d67e871425a9592473f579deae83a1841abc5098e48d4357ce451952246af4a84d946af4ec751526a4754f9193509fa7c8e7a4752a4fc38ccc476ce55d499fd0d0e51ad54f19))
(br 140
(k 8 12 0x123a5ce52b12b3589321d82a728624e3aa909354aec95899499214f52b918835643caa24de9b4b4f686af2561271d5488d4f51d538935d9394ac41ab73555495a8624699a8c7424c979b91d20e873d578bb8aa54958938e9372857626e8312653a87550a5c8d072b1371de7ab3c54246832ae8613343a88b2cdd2b24d230f2bbaae9bd0e971d57a7449824638c74a13babd37418aaa77671231b3438eaab3f4787d2749c91b95a34579262b25494e93468932bcd31d4a820e973f0aca52a141cac475356c88e9aa9fd9d5757895b554223ad939d0d0eb5)
(br 146
(k 7 12 0x24ca188395abc20e871523a4289d46c9b84decb43579271d5484dc548d1931d3493726e9312ba892b4dd529cabc4e66f1713b2759315b3a545a8b54dd26544c94e49c8952ad6a5453b435782a539a19424eabc4aad636284915244e92ac98acf45792a3249aabd4b21)
(k 8 12 0x1554844aa6b3709baa9219a8b5272bd9ec6c5e8bb64a9e2f455b268650c6497a3489ba9a56ce25453af6422a6a3d0ca0aa74f9ec545593526a9d17b21099a74f34b26a2a6af4d89b2bca38b599a4d52959b89d106b508343b649e90e5a89fa0d3a0c68326e9b4aabc0794aabd062654ebda1c74908959a94712ab514253af67a8b8b51314e8a389d3f8999aa0d2e1e49711b2308d50d3191a2c4b96a2867110e8d4de468353af424699244e2122715e8a38ba45ec66348d2a2b3350f64353818d2a9d4d852e7451d0f4504398ecea3d0c9e951accd44e92a9b41abe3b2b))))))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x208000400000000000000000000000, 0x40082080000000000000000000000000) :=
  (br 121
(k 0 0 0x0)
(br 125
(br 134
(br 145
(k 8 15 0x14f4a947474ac235762a73da393f95a9ca890a1572128c38a1e8a5e5592b2711652a28a2bd2a9315f9087322d0a8713f51d16a8aaea6ad28e63c99ac69114f2b3d9372ae9baec458ada889d9ed3456a5c5dccc53d73a2945b792b4b443d16a29994525460e8b59a3e6c2b547538a721d777746843ab443cac5693da3adc3dade49abc9087721c93236e22368abba98a695b512924dd49a7cf455d61a2945aca7b47a0b1410f534fd375d8ad2566615f8ea74ac9e4a99619a8bba2aa4b1977499e856a1c3ca2c14f3dbba833f095498aca150f53a3b2c9e8475263da9d2ac1)
(br 163
(k 7 12 0x55cbf46ca583aa9e7b2712d5395b274a75596e6936224e98a9285baac36504a97e5ae92a8c6eea4f4bf4aec3531724f54e4a93d13d4ec6d2d65a7ca993d4f8bf99829d7f339684a89560a7e571105bb167a14ebf2b31b968538a75fa1e574112a2cca35b854d3339afd0e28699afd5621ca912ac14e8a32123ca7a4ab052632d771d)
(k 8 12 0xad841a1561b2cd4bb053cd64e274938dcf48791b55c56cdc90c3e8226741266a75f9332669ea9d824f49b97653d1b4de7b4127b35b5adc5961e486824748ec9d379e89326e43927672ce664ac95cd48992744d52222956089527e4d64ecb4e895cd5b33d09393d53aa52613d9ab2d3a27b356cccd3e2cb3524f3d1356cccd575f2aa5d86cd54bb9e94f4fe5a998953065625a4b526c528b512ab3d145555262fd4a4dd6f33a08932bf634c4aa9772d12b2b9a84de125952b2575f0c149cdd533d1824b93a10f5f4dd52bccce3b53)))
(br 142
(k 7 11 0x4a44f8a3499633515294d5424e52b3116bf212a713a274935997e17f0f5389315251e1ea73ecc4a1a5642ac22c52ba88878f9459e88547d92116b72669f16e43aec9993d0ee87a993390a4d52ad15da88bf0b1a3da42fe22568167035360c2428e8ba98712b526c99e8930ab5f99279aa89eb2ca727a4f48fab526c91e66295)
(br 150
(k 8 14 0xa4ad62eca19493d5445da9f29a995d14e27b3f62942bb14627b3f2a3532a2d9ac972ad918872dc9f0a56295a50aec28c38a9443aec836289d28c8327d725655b5597c4c91879525612943ca7a48ec28d5d91f48d3d5268e16210a87a3c7e5625eadd8428e56850eb3d3e95b15991a571f23f3d569a34ec495845193d5bab44dca75d8875693ecb149a3a56bf50c249e95653e464bc97d4c4dd2652abc4b9265893dae8a514aaf6cd64b9568ad142568a19eac45ca74934f85bcbcbf14361d5b629592fd736d1532c69e5fd244f9b2594c5ac86b27d59aea933da39272b4a12cc41abd5317e2c53d4fd1e571b0a7306522fcb32ba4bea729aa84ce9eada944fa576109f4be8e418329e47d4bd54ad8a2d86664ac95d568ea709acae96b095b51eaa9d5c8a28bb574c2abab1cfe52accf54311)
(br 154
(br 92
(k 6 8 0x43d5523625e9d8f891c7d4f310f6a993e13f2fb087b27d5310aa9cbeaa27c99cbc5865e99d753a1ec95d4c95a7d4f11)
(br 74
(k 7 12 0x56ca7906a8ab6d52b6850bfa3a5691db4adaa217f1b4ae8f4912b51cbb3d1474ac2cdc44f8f3516c8a332d9227e596055132447ce264da6aa24c95a9e9311054d4ed987992364c99e81c622d9326ab2128e8d8b34e89188359a74938f88fa8f07286a8a3e3549fa3c3d4f31)
(k 8 15 0x147a4cbca8ab651d5bb69635d67a2449ea74a5a4c6c177494ec8cada6e14f2b16e9dd8c972c747a18bb58d47b594709daac9e0e24d478f92b5d45954643afca7aaaa4d2c9ba923fc9353ac61e4acbf292b11474ad6258c5bd1d2b4ecf63729176594a7acb535061e252919e95d12948bfc54e530faac844f854e529f498848a383a4490a7d622133f2563aa2d7e0f2d52429f0cb4fac48fa12bb5991f13e4feb65589f548bba4c4509539511671b48c3d8a352daa28c9358893294b128ca62149ea0e87a8cd21470746ca5962ffadca42ecaed565264c858a7d04fca4794e8a35f90709f95c6d6623ea3c1cb1a3e2fe8f0f53827d66931472ae0e146d527cab87a9cfb31)))
(br 158
(br 144
(k 7 13 0x56b14950a31b2ad2ec106a4d359387149a6a762de8249d3bbad6d8a4a8a9222c911a54dd464952afa2e344ed8a4a87fa76c50d23ca55b25d6d22b458992b4b2a952eab49234edb2c5d4851552adbcdc4afa9a58aa69da4632b534a95350e8b2b04f917536c9924ac8fab6912a656d3e559f652152ada0855d4c539669f1b2a9a562355)
(br 152
(k 5 9 0x57d3f47c50523556be97a7e4fcc6b0b51a9c4c6c8b9b0aa8d4d5d64953b184ed4e571b)
(br 148
(k 8 12 0x12251d1b7528f072ab13123b18cba3c6c4eec6aa883e068f53123b1865ac45da74a7a3cfc46ec6a3d24579662bcb34e94647ca1d154f2b2968d8e227e7e2c6a628f53aa895a8d8a1773f4acaa9554993e2d1274fd6aaa9844268e4fd2d661525192e7b21cab5f8c521289a3f4b49c48d53a395d14343ad4c195cfd4e7d1235154b23646d4bba8cb88d745dd4c446bb3fb191b1ab3f20e41daa88d4ca2849a0c9f6a8b4aeaa74ba38a327c5194d53b1443afe56a1)
(k 7 13 0x54cbb324a99622c24aa759229353a38b751e6f1b15e5992b2b12b979474ae771f0a95d91faa85dd244fb65665f85268f1f0b34f9832b152a4c8d4e5d55d3255551d2b04ee8f2b4facc3ca1214414692911230927e7965a74a48f648ea65193e149a3c7d6693149a3a660eb3f91923109399669f95a9d2a51c54a7495ab247d2b54a9c3ca122a6794a91f4be8acb2fd4311))))
(k 8 13 0x4dd4f50907bc8b758cbba9a7e4be5653d1b29e8995983a869329094d2c2467794c4d4e2264e926a5ca54225e7d2575956cc424ca78f94f25ea7d4d2b29f1341e524cc95c3ca3c7d13226b311f44eea44ebaad98d545863e47d2a47d4923ea188a5247c4a6bb0f98943524519772b25e9dc7c1ec8d4bd0e5cc974a9790f6a110e51a34ba9aa95a88872eca74dd4f5b443a7eaed868f2329e4ee568f94f2aaa7d4c5fa9f4914f2b8792b2fca383ca427694a2c5cdd61e1464ae52ff83c858b45))))))
(br 124
(br 119
(k 0 0 0x0)
(br 134
(br 147
(br 156
(k 6 9 0x24c51a8451a442dd7e9e953ac9892da4767ac1baa54508834c86f24cb74a946b51222444dc68bf4fc969a37130b593a8bf2a6999618bd9c8b90656e16a2a51a2af8a1344ea9e8a3cf58345)
(br 163
(k 8 13 0x4b545474b32bea7149439061bc85a0eeaa330e3a8835a8a4dc54a23b651452a25aa4a9495517062c2a4934cda9a31e5c3a92a7912aa294931a9b3fbaafc4b54dbfab6344674750a4a8a6dfd5b14dbfab6851878ea970a13aa32556a2daa4e1c6ca5450d6eca042dfe5b2b56e8b5929a5370a61d2d5454dba8bcb0421d872ba2895d15b54a9712545aae2106c1a292a6b0ce2fca2b1d07bdb6896a8acb8be93add2c53982ad8d123a29e7e68a16ea50cc120c91a8660a9d4912661a9aacd6eca29e48ab23063b654a8d12b76118228da229ca99fdfc60d5e8b3d)
(k 8 14 0x854cc99d344a95b20da23ccf4ac8acd1468d354620c3f850d35074b2b33d0a2d2d068761cac2467a5262e52452d3352d46be297492c26886194f772de7f3d91842cfc48e869f943cfd245ba4668a7f3d27b51ac8d14fe9a0f2255b3590baa8a94a8867546b34b2ca2b7593acc4a5ccc5a561918b0d6eb33dc692314359142a530aabaeb4b1b2968d91d69aa8d0ca5ccc9186322c9192a7948896a3551accf6e2262a32b62975941b0e56ad2460ab43ddca2d7c295465993d5d55b59388a327e5fe96c327ea5c8d060f25fcfd43b68bf0b721e8610f439ec8c17f4d50db256d4c4f50e4fd3d5b93d54d3355d7d4e4fd454f4a5a7ab329c2975f27f535bafd2b1d)))
(br 143
(k 8 15 0x1232ad4b28ebf04ad1d7e5197151e97390a3296da2fe7e1836da596d52ee252d5755672083b6a54286db55296932d06094b2db385fdb697411421d49555469ca955254fa51c9555451ecea7d2c2fcc7568bfa3cfd233d25aa0885254b6ae32d506168d2d61acbba3a3aac9172aca5ab2564f251e154a5662a20d2352d3f4f44a946a0ad45fe8315468a58a599aac5295618f4b5655b233f883106952d417e55a56722bca30f24cafd076d0795f96752d5aa585d44b989d5f863a2c5bd764748563a1e4621c4a88715a8ba4afc3b916a38588755d0c2968e9994753ca7c2d432caaacfd599e8ad17f6d32e82a9)
(br 149
(k 8 14 0x52d2354c4f5971d27265d6429687c2a9428cfa28d4a0df4754c53ac2abc8d2b45454a9ace91923a78b3254a30619169f28ce252d552159627d2a870f24a9164c646a7af9fc29641a545868a87a38950a3d15a2a35662e0e29f1e48729e444a2d868e8b959aba56460bc96b478ea5a950a359c6c90f4ba38abd2e4745b686594e852544299653d2aab88a9c4954388b53a7c4f8af12a9f4388a9e49553c8c4a9412554610a792553f17afa34ab84291aa728ebe5f8aca1c4b51643d1d8622c55d7651d868715f9e94755d0aa791d0c28b3d0aebfa395f0a34f6be1e46ba587928d07474f87713eac9e53d91a2e2aa88d1c3aa842868a4294ac115529545a3afd0ea9)
(br 145
(br 165
(k 7 10 0x13e5b506c7286cb8cbbf89fbb89f5b82b69265a7d8f5f16e50cc72de3b3f05bcb541149afadb714f898ded6d50d76287494c43ad055b5715110648db4be57cafd844fc9f96db6fe176445834fcb499d84b6cc72f47)
(br 158
(k 7 11 0x1332c2a195945545bfe1c5255ab70a2a2d96a4b1c1e4c7a88c7998732665b9567911ad1568d92668aaa27911ad14fa9c5dc9f539433056e29c256eb510c7acd0c53ade3b3f0d142cc6d453e13ead3056e544526bea1dc58f4f15fa78afdd662ac88edd4acd867e5fc53c2c53afea7d7e8b47)
(k 8 12 0xa1d14a8a872d524a3a5a54961a8a0c548fe2928ecfcee57d0ec314f1dea253e5a23b519f95f53ed628f514fec228f312caa8cb6aec7161a886f29ca8a1e8623b45524515494fa9c5455a5253e8709f21cc6234f347af95f1315491b5150eaecb0a7a3947a7a8651d3350e9296843d0d962dcb0d1c0cbb4db68f4947428e85a48438d6bba2d0c50e9250e8ab6cb6ea952925442855b5f1436d96854d5b5198845b2e860d9afd24a8cc4b6a928ecfca8d048aaa2454a2359474750b433c896a8aa8d1c546635714798d7cab95735d0d0e27f5150cafaa21bc87a1b2d2b59)))
(br 141
(k 8 13 0x36420e8e4f94e95161a3afc8584fa9e9e7f0aaa45b2b733ab98ea51c4c922b76cd0c5cd8d8e94a29543439550b2379061c6dad932d2a14b471fc4aadd7e29419671baa56b35127251e92106772be8761996155b5d457312a5b89f5384f98cc343d7ecf3316e2b34116ea8d26b656456d245bce4b3ccc6196f43af87d09f5571a42a948891b6317e2fd050c29520a5fd44b7c6db42dd0b59a390511b4730c4448dc5942b7a7cb44290b29ca4add7e57d0f31)
(br 139
(k 8 12 0x2947f167a9adc56abeab95158e8a1fca9aa856d469228aa918630ee614a8725557511513050ead92b5fb3cccc690a49856943656ac509858e1e6b251d5754cab96d526a7675650e414b54e459cd1a89174551cc43c9065095754ca9a8f674392a5153954c41d1c98a829cb45462b468a8c41495b68c1a2d9c9c98663a2aa2d644e95ab39392b5463052b0ba8856aab5f2a215aa515b51558adafd4cfe27ca110aad167a2a556e58d5309f2ee8ba331c828a2ab3475183ba7d2b5b2a24e945d194542d9d1b2d)
(k 8 14 0x16d22367149438790fea14fb1c1953e5568b5716b292a5568c79c852ab6af4329259f6e2aaa7194fa21c88aa7b75284a9548d65cd11f482ef420eb6a4a96c659d05222a9edc5097ec71264195b083ad92a654fd2eda2eab398e306976d27aaa8c75572eb3a9c28ef35ba2d1ca594ba0aa656d631836554c9cd04ce504a0a7cba94a2ff4bb6a8b474e77227c2fd4bb6a8b4728eab8bf63d8ca4aeab6ce6d73f15ba5963594b3d6c5fa9e7a22c5fd9d462fd4ba98c3dad53286516d7632d6bace67e5ad39063a9e7a52c8551d1ebf31)))))))
(br 138
(br 158
(k 8 16 0x53d8e9b87d31d4e26e539724ade4538a7639f4a1468ad2856f5f0fa5ad5314f5f8ed445589532e3a2ad7fa78a998ea714e5bdfebf430bb9197b1deeeab8aaa858e31c65a9e46d8d430c750e3b232ae43aac5eeee9b8b9a1d8f3ba8c7c9d895b3a6e48d4e29c4fb251a27c4f95443ace9b9ac4393ead15a2b5239bace2b54e7f15a2b5928da88a12b4a759d57a1cac576ae2e55fa185bd0e4218e53d7e4617748dc5550b75c8854889f22cb9a2b24556226496ebf1555095b2e55ac797c2c4e861cac6c4ba42a5431959286634588d256a2add68952e656a8c4594f2308b48a8a247518ea4da25445d2b28523a429a3751265f98695d84539924756e16eb32851f1464ed7e618a41feff41acab4f327)
(br 161
(k 8 13 0x30c91a76ae8ada0a8a42efec92ce97a3f631872b0855142aeeb514a8cb24eab2530b518ad284bb26ea315b9396328d0eab97b4421e462957e3c843987232dd32294ab177236894d1a31d2eec6284a514b6714eabc8c55d72c395d8412b56b0d1617695439560c743cecab1871b19653cacfe137bdddd6e16e952e44854f4f12f4b58e53d7c96d5e17552469b8ab12342ade4e2ac85a8da21c42ad2a855c87f23e871565194a8526e8b5688706b4aadc14a7f6196e48c91d7c9d98691c9d1f43ab448e3ebbbf90b47ec64b42cebf1b17e55c7eaa57c51c9cacb0cacc8e5749)
(br 143
(k 7 14 0x7f4a89564969958acafc932ad5b4926e296764ad1d17f5cc4392abb4ae777526e55d9c9b8ab2ecaeb3655dd6767f49da212b795544dec6aaa0c9dcad722ac5caab41049d8e5e91cdc5c8a32e6ab3b568ad0c92ed1b4a89d9c47956a944ed464aae69351)
(k 8 14 0x13aa32aa91117aa88d24cd659ab445e92aa97e9515aa11861413ca5a4ea8cb5ace2e29e461669128464a54398b49731b4b4fead5b96146d7c46aaa59c4ad559225e932dc2ccc7528599fca34996f1748d5b511535b8a354c526bea9adece049d4d5b6190c9c28e9a566925250e25abf325239b94e4689515fa4a8c3449d5184ea8cb3a4cec4c94a908acd25421435956b0e4e52415a953189ba4e63358fa0ff2f68a93790875507f17e4a98ca5346f249e93b92aa18ca5525555c98b26e43de45da6e439fc4ece243a4f75689bc93afa5262257d5305ca0cad3ecbd4a1a24dd5b2f91d86a32b))))
(br 130
(br 152
(k 8 12 0x153106539c4a114750947d098454e8f79147a99464fd4750d944f906aaca455ca3276a2275525456654455984a32ccfa2a4aa955d59375e6a6c75095314699de427e834dd536507f22c45d4ca33888b0fea33c8c7548439163fd4d335156c5c5487f2750b27aa3aa50655d3923a4fb2d4e1619ed1c42f1a2bf754b6ca4cccb9ece54227cab2a31d1514a6a64bd619ed1c22cafb094729e7a22ea3393e899aaf65544538a8b1d57a7a6e0a49fecb5f42c8b98da7a6f51ca92c2a4a3a5a9cc2c9ca66969feca22c3ea4c3ca5e22e9b9e4fe99a8d4c6396e53a9e978a9cb54ba3cf55b23)
(k 8 14 0xb72cd231465bc5cb896f5505956f39aaa9222c48a729320cc38b93916f4991a84566a2548a9499955b863468545465bb24458a9d44fe54b0e2e5e4a191ab44394e21d562dcab6488b29c876585ba44a514b2d8d947324910994e77a42c6eaa5142c636594b191ce40fecb919390b737a463749147246422463755508a3ac45463a52e5a11d58c84ac962a8ce6c24b6932310a21efeb488718c8d5892d4cd41a8c6d5b430a7b59262e33f0fa58a8b39508a8d84584bbbc9ac5d96e5594f4325a51d37359472dca7a1ab429e7214ec75ce165fd290a74193f6115196ab51a214a8ab5522b56111653a6f6b28e57d6b42ca6f25744fd14459fc18e855767ea2c2f3a21cc32aca7a19f427ec29c95a147a5a7f610bb4fe5aad4e75225aad1974718e96ce4e22c34725aad07fafa873945a86473d))
(br 158
(br 133
(br 162
(k 7 12 0x29cb9aa424e5568f5b4588749c4f8553055e51db42429f28e8f5b4191110643d1c55d61a3a72c710ec1539f415251d1c51b2516468a70aba5b47aaa8c8d419471613ed5497a469099446986754fae4979579493e4844b6436b30f3fa381acfac19c8b8c4490d8539aaa84324d62436b24355b98a729e20d46c915e51afe8e95)
(br 170
(k 7 10 0xb91433909520d4252da93e8c2d1d3b58d732d12d2bd722ea57ae6ee2e78729abad6e620a12e6cb772c2bacc67e254a712ab7171256e6b2d1e9f2132a15abf418a32bd570a145b1c57ae297d1d7228cab087b995aa3afd2b1f27242855d86aed6c8348a6329)
(br 74
(k 7 11 0x23f6d11a5bae456aea2decb8313e2dd5a7f093326ca9394b14f5f91de4418b5ae55b510ad51e464fd24538b729e8e2d6b2d5d478f91f156539467d0d6a193ce40aaa19c8c92aea3ce4abaeb4b8f89cd4447eeb4b919471e4a3dae5b110ad558359e5461f53e2eb3914716f43bad3c5868e50d957f21)
(k 8 12 0x28e4ea0ca72829c9233254153662ad12229e62d128e1225f91f41d1c4ecb43fd2ed66892332451e4298dae7eb926247c20a4341293952724b683313c89f1528b0ba9d5c93910e49ab463a969f5084fce468841a84ab951429123e28450a9d8f310ba22d5a486d647c5191f4592321a386b13e5d91ae4eb6528e5393f2c628d936b5c8486d6b92d69fa4456ca73c92d52ed64b51f9fcc55a2e493cc498ca5a214ead9f4b958cafcc491a624c68f272522e6634bc293115b98ab4b592128771968d14fc5356d6398ae6ca85))))
(k 7 11 0x2bc9f2dd79a39ac4cd4bafaa253c5bd1cd6952be5444b6bea8e152a5b55f5459da29f42ee8a2dc5dd168e5fef610f4b4e49c8969828d5dd145ba56bea114752d6d548b90fe4bd3b5dd0e2aece2aeae95a8c7c154711e6ea0f2aad9c6ca9c9994bbaa36be55cb3aae5514ed90fa5cd56a2214a8d55532b))
(br 142
(k 7 12 0x166951662b251ab4953fd7c14a7f24d5ab70519c455aaa95073469333fab6a31f0a520d3e1c48314b2d2b259d2d55507450e259d07275182368ea30fa9f13f554a82950ebb24e49d513f95f20d0ea32b2c32be545069f56cac554b695925aa39bd7cfe042a4ea6ad5bcc4afa3f11)
(br 136
(k 5 8 0xc353ccb90a27d2a52d7c3194b51116a893a0a33ed454b6d13b5c8439738d216bf55)
(br 133
(k 8 13 0x79284bc95138a94a58e248ef2950ab4ab4415e5fd1d4b147bad0452d46f214151d46a5256dab9192918d21ceda2b57215e55ae50a2545092a831b21cd23a8ab54b491659f8c7596965c4a5de68e2af3913950ca463daca5d96c755052cf28329d5b568a59469d5c83c94d4e542c71471f15b29cf222c8fa757247c43b1d4275b286c8a3154f229c45ae4eaad14651d4b46d5a9c947a69f48f8c251ceaa1aa8af29ca313f4d16338851ac76ba6a868a1264f94753c84a3ad6276ea57ca3a0d2128e9ddd592a31464f93b4b42cc44a94e28d313a8a717252d754a9d6aa11f45d9429d31918a3b2a14a5a3e5ca542e63e5250aa528e8d9472cb638fd555a0955b9572308522d722acb74ad959254cc71628b29658a567343)
(k 7 11 0x45a145bd545095a3890621555aca1c2153e49c844ecfe5655b938855ba8c2b4b92547f236a31f0a315a875292a21c5892ab310a528439cce2a39384c6b6a32cf51167546b227cbb4a8a6aea9f155a8ce5475f3f84ab22d113e9d975a2db51b2b13a2b526a2856acd2a2f35b15b54d276725e4e6b35f3f8c7468953244ace4234fe49ab56f37)))))))))
(br 119
(k 0 0 0x0)
(br 134
(br 136
(br 92
(br 78
(k 8 13 0x12b28f272564ae7f5112365cf429e8e9ecb417f2d0c35fc9e8e4f52395a142e841c9d2230c4192d4acfebfa58a09228bc7e2627c2f27128cb51f9e89f9474fe5a18e4f0b24e1fc8b96b64cb3a8b5c2cd925a93b0d0b5512b9f8bf4fe921467a42c519693d524b727a96c2f2a45cb749c9e8bf938bf96c2eaa9512d47c0ea31c2d07474ad7ea509f95b1227b1b2dd0bb88b5a8e48c2d7e4cd9611b4ad064ad22bf14795a2e6b28d862573d27acb29ea492db6aaa95afe8213349cbe4896e2e33361afd3335)
(br 83
(k 7 14 0x4d5450e65191a2369ca8ebf18e9cc4c7328d1675147909464f53549d4b4fc9e8eb3951d7e8321631c51c2d1fa3953214a595c8c226bf2273d4592748c4592328e9e9e9d68e0fe8d1133aa2e72b70831d51642838a0c459551c50a75908851068b364f2ab2461b27990a26364ee1d442d47419b2798389accc6ca27530f635d1c1fd4b2395891d1535246aa86b51e8a9ab1e7a9f)
(br 143
(k 7 13 0x17e830959ea441dd4663854a2c35a8ea327a9face93a722548ba3a0d7e7511329775515474fc41cd55e5143a89752d6b51d2b390ee51d7f35519458b831d1d0b0a3abae24b897236d61cc3caaa832ce8f4f4f556544a8a8f4591b6414a4ca0d7e236912d6b9a8e834b87922d462354112f0b13da088d504a32a273b9967475587716651cae2e27b474ae467f)
(br 108
(k 8 13 0x12129a0ee9fa8cac46cb4469233927e17f274cc55cfc2b6a995dd69a4aca3adc95d7e7a8504f9f479458b74acd2a7327489394b51b49c5192313151a3aa72b3a92b1573f4f50b551161468322cea22e7b1463f9669f13f85a2696a468b25cfa27d134688b4fd5558d0b4508327e91938a987f20ca92bece918d8855984f55251b0c2a2a9a5a7a9f95cd427d3fa88919c90bca8a3a7f0b27e5468f27aa88d167772144120e59a2849e9e95afc95dd66a10796db44b53e7f0a5db65a1fc919c84fcaea375055afe175515310a4595f0b5fa57351a8579d44d65649d3983a7c48ea22fd07a2855c9eaa4ae6a5924e45d2b9aa474295)
(k 7 12 0x8513e48b1c4d52228a9741afc5188b63845a7ca331e0e2673d4d4a5a829fa5a8d8a7d15712864f55146418a34593548ce4319169992d49d4641d1d7e750aa4b93328d2a46c3ca3645ce431a6651d1cea49c546e618d2f47419271067924e8b27a3ac6d2213f730f65bafc488914bd7c91a664f4b70f2974cc5bc9d7f4f8987922c4f8759cc9c99a724cca3a3cb60e7f)))))
(br 89
(br 91
(k 6 9 0x51444ea31d22e1dd1b45ce29f2729114b56db28b86cd3e37470f24f92254ca9cfc33923478dcf4a9973a0a72274d9514a54f824ee72709928ad9afc4e3a4d49908538b652333)
(br 70
(k 6 10 0x4f5134d49ed14539770528a14e9f2ecfa415224920e8b94e474914ea6414745d77514f5354a83ea7cc18290a79)
(k 8 13 0x95d7d3e55a9c4993d55d5c2ae9e282ab8f86ca54c395d1c9c9334e52ba99332b6a29dc4acad3e52d871720e4f44eb0e56282ab8f9171b293274a711d9593a2ec9f22e916ca0a950d9b9a0e4e4d995d2c256d94fa8c8fa933d38cd42b77d54506484e61e49528c61a462e245564b55b27e96877ada677d0714292a490fa0fa953cd453e1f4852443cccd1f2668f98d264b55b2aab6ab28ed445f1571f10689a924a9053891d2f943334e81f5b271116932ad4f27145a894727e7a514a123a8120a912a296926722144993e9505f3385f4a835c753a106932369f3e9c42f9768ea049aa7226a9ed843e9c63617d3a4e516916c85d893c15b27d1276ca4451e3a51d071b3274f9475293548a4c5d94a4884a94abba9a821f4914fc5c52aacf27f)))
(br 101
(br 78
(k 7 9 0x469028712ba8aec91c7ca8899a564e1861c53e5513e919ad24a8a4e545275a9598292747c99a3f1d04db08e2919aa645089f48d2782849eb3054d4821d44d53e95489e48288dcf533135a59359fa67b12aa52cbf9aa64aa13daa88fcf66a6b2fe3aa9)
(k 8 14 0x2644cc9c8d0c7468c754e4ea1055065a8a7a7d8294528b2727b35a48afc9d139ca7c5468a48d13b18974fd278e8a8d2d21a3aa458463a3a9edcc4a8a95acaca8a47539f8a8a7b2304adb44a96b59a8a6a27d532ba3aec83a8a8e94b9e8475522a67e95c4c89ac24d6564e67b33152a582a549afcf6262273d13d82d2d27534f92b07793ac249e93331591453fd2449a560d7454153ea9afcf64659d2b52ca892b9a95f2a74b998b5a431d504bf26a49d355fd4ce62a72b2972751a1c4fa4e46d2e28aadc9e969320a19c3c8fa49a7cc6af37fb093f4767a28c4f90e952d65723a3a9c22d46b18952426f2c6971414fec29ed2d2627a2a56a079266569edd52a5853da2d46471f))
(br 95
(br 78
(k 8 13 0x524f22ac87264a92a8a49e54b0b10b93b0c505561e450954a5859d4a090b47d27b9850cb5276188dd9d3f998d92646c8f241096b0ece54442e5b673192745a0eda2831f49eb220c20d52216833c9954b4708ba982fa676d16da3a6649ee213254d1cfe8361cac61aa6b98a494912b719ac2c20ca385d1e4e26ac395845a2651c2e3e4f53530c7720b530fe5ba6a93d1d2b99a44959795667e57c792a67a4fd2b4f4ea20c7f10689a4414eab9f855cfc2fd1e4e85256938ab5489fde4a93c9d6aa49c17eda3c9521545f21c3fb0d3283216558a34ce3e95a9e6a1fcac85f1ad32912942c9223c94b2e6a59fd33352689390b17d139f861a0e6a3d26a05f85a0c8b54852c2c873c94c2de7a9a952294873c9fcca2445b8b7ac9e52b1d)
(br 83
(k 8 12 0x4748e8553aa2c0ea533dccc4fe3a4fe722047545c4c11745a3945254759c89922c798ea8c89853408519153252d3f3d93f29e9f9dcae8323623b3f459530798ea733f0a93aa2e261ad39998a2cfc99d9d065141d516b383ccace7530d62987f399451ccea5147541cce8e8729e4fd163994723a51ceb2751839d9c39aa69fd1c14b27a895359e3739998552a4accf41e54b9ea66ab8548f33d1cc9ea2e7f1d0f221ce6519173989adc9387fa38459e6163648b20e859e45b8fe51e4e73a9895107493644a8856cc743f8c73cce666ab)
(br 143
(k 7 12 0x9749c4bce415e979ca4e9128293d2c5463b3f22c515499f8a2d5493ce69ea593f27e872ee9749e2612e2a4f74f2cf4bb9a0c12e93d544bce69e4f539a5a8c1e549256a2579162f7510ea7bb986c8a5b6815275b3c2d077343d1c21cf2518859166721c51e4e21ca385a55b211da3a9ea5a0c116a0a3b4741dcc8ecccfeab)
(br 133
(br 58
(k 7 11 0x96a8c51e5a99a5c16547a2a54aa8a32566a9126616463d5626133a3e445196506a908327e9389520e5b55528a32949ea563a28c6b255221464cd2f1d2aa9aa45b228552790634cca34a8a325d55204529e5062dd3314650c9c4acfe2739)
(k 8 12 0xa2c9c93cd52d2f21e5464cebe5e443d9d452ce8b9fc743d92a25ca61576754c8bb99672669adb63a2d4971568b156b6a4e96dcc2aecea8ccd07471463e97115f454c9331163e9024ca0c519652b3913faaa6614b2f916959c8a3d9cb8d3c5564f6124e959aa44318a12ae6661896a8ca2a84529335099e721877314644cfa4ad7c2a533a99862549ee2ece25c8b2cf33116c3b9d1e3a46c8b23655ccc3c9171308b558eec34894b0ce4cd2f4f09954c9c0c66725ece157730f25595333a891747419fc1fd32525222448b5087f07933a5c9ca844fd6a91998a3a971d2454612eb515125c8b5268a18cfea90ae45a8d066b))
(k 6 11 0x27e99a56a94d420d5251c9c0853fcad335492b9a8a3939272bc2f92741aa50f471468d899c744cce49ea669189adc43a8e4a84fe3a9126651a0ca9a564eab)))))
(br 83
(k 8 13 0xa3a0c8f849c7d27ada8c0eb97859238f885e5eb67712624e9f3c93209f20cf24cc2cee1071b28f27add844088da4f5324242e97330a52ee8e51cd94fc8d2a4854b2a6859eca58d9a9a46b721612ad92b34791a7cf20fb0b153a3c8d474f1711fd462b34ba9951364870a8a1eb28d918258fa484e63dccd4724212ad939d4ca89b246c8d3f2b14b9983ccfd3d485061f5464cca3a8c51d7c3067e42c75a3a0d0e14a52d8339087b18ee8315f939553ad4c548a9ac8afcb6c699aa657c9745d1d260874b0ea4f542b1963a3a0c52c4a90b51d333596c832a8711d54a4f43cd2c3ca0cfa934f88724e4392a590a59992727ea9d2d3d609e55707)
(k 8 14 0x1e54149c4f946185332d0afa7e7e27d3993843879a595e51933551462969fc2d3e9596b649f8a3a8c294d9a5a8e799692d9aaec1214fb64754a89acb6973313e24cb70ee35a7e7e5052d4c95515157cfc5196f396c94f15b5b8d9584c2d3ea33f5045b92d234b73b8b7a7ce5762c2a6883a8a945b9514f926993645bce6671304aa35355795149d235188b2a25aaaa9fd2caac84b9ac6486668ba4651d338392145d233ba543c8a31329524e9a9e68e51e46834f89f953ab8d910759a3d44a8947519535a4d9a5cd5772b0871d54a2355e24f3510f4748d4628c28cb3071556c85951d3d561e425723a8a6aaf2a20a63fa1c93a3a46a3292ab3e899216b9a9f7905f1c68e4ca4e49eb22aeaa2eb6d146919ab649a8d9246579e6ea75176a7a7e1764994773a39a50a7abe7f75918d91b34f55d452a216519567b235431f))))))
(br 142
(br 143
(br 85
(k 8 12 0x28c951352d5463c90928c793eb442cf895544d4ea79689551e67aa72b250e8eb294724eaa3648ba8e8a246d903fa2cea5290a79418a3ab35521481286590ea2050a529e54e11a794aab49a8ad215b2545352149ad1e7a216964aacc31952374528de833f8b090a831022166a954e83ed0d3310a9c88f35286999fd4e27eb3a0c3667f730fea8accb99674b2daa8ac29c953630fa217963647f5998f43a38428755467335272a51699fa8652d519ca0616bf)
(br 139
(k 7 12 0x14a54aec388714984292a830ca9346895a0d52af10b06b38a4d5e26a3f9264e97c5a9aca8a6a7d137388fe7751b4452e7204b9d50e8312f3324ca3548498e2a3085a1c93d1a0c555739fa671310e49a56a2ad09709345a54a2a8e6a0a338b64a59fc146d912a99a74e22751a133b5d2cfe6f2264a8c13ca4ea2b3)
(br 133
(k 8 12 0xbcd1453d0443dcc2a3579a9519f957a09dc27f572733d28f4b579231329cd2d4648c9cd2d4ed12a252cb1a96a8cfd0227f635468e1472727b4b4fed65dd3d5c541a19512a2a2cf4b6c9ec252c28ed652ec67514728ea728ec68b07f5289531eea9ad4672bf27aa0a7e27eaaa8b516c9272caaa8a7a2cf4b294724c7faa8af5e68b5113faaa8b415487f175a8a545f8614ad153222ca2d0451c49a8e95ba8c7a2d2e72ad)
(br 163
(k 8 12 0x59c5f95a7514b9590665a8c0fe955f8ad13f93afd062b5477317e32d3a2ce4d6a26b5d97332cad2c25467226b679fe24568a94d6ce3aaa26b418b99a265cd547630344ad51a7b7b17ec7b58cb2eca8b64568cb5f9fc5fa54c630f592b33955f07432b210a875696550425463d86b2cbb68ad0b5b6ae6658cb56dd4bad86a22e66595aa32ea5955b5912b31eb357a1c8c9e84f518a954696196a921293d2c9aa4e54a1c6895237448ea2cb318a948d16a3a28ad43c46952938a949d0e344f34b1522a50e55535a0cf582296b321c2748b65a8cfe24f4b48d3d11a28e6add1359b96b24f4b20ec29eacc93ab52a93)
(k 8 13 0x14108baca82566da5666acb9dcbaab22829fa86875789321d47732822e375a881c577572ae5d42a48dd4d5d0ea7accac5ac87ad699586b229c266b35713361a8826a38aae8735abc21eae9ba8ca7a1b444aeb22c29528c51a64b5ac24ad61abd666a159abcacbacf44bd86a2274a31614acd143a643792b09935b450f59a188125c5392e6b12ea354b2c3c9464a89ba8db212abb28c973f88b14e3ca14750b2d85523453d596b21a3a2d65b343132b4acaa586cb1ecbdc565a188329ed62c3455944192a6093d4fdb375b7865d57a1d6432eb375594d75143858575bb961abd4526ad)))))
(br 93
(br 89
(k 6 7 0xabd4455ee64d66f0f51c4aeae5ce1e5cc424d9a5cae8e9f26a5554b2b28d2c2aa9fca98c136553a5caea317)
(br 101
(k 7 11 0x50c4ad4e50d8e4ac9f29c2b505a2b1d535706117ca715ac74c8815ccad1ad533f1519fa6f3d4ccac9599e8ad286a71824f94ea94ce4621ca91529f959354ce6e2a5511432269edcea3239fd4c5ce6e4f8415536d4dc31d334391967297510be4ea8c27c53c8ea29509f51aa65747)
(br 86
(k 8 15 0x31ca926455c3c9c95748db22a68ba4c1d50e1dd272354898a676555454ca5c5d26ac93d4fe477527a63ac345a884cb64514e263a343ba46265551d5b2795bc4c5182ac87a2b65092ca5dcc79ed64ac9456cd5cb0a428498f47919232dc9ca9684aae1e2728129461a8f0f04250f5127b5910e3a8c12ad4f7731e7e366ae31e8f23418a50755643aa8ad943c8c2cb0b9f8398d73f91a1eb789d0c3c94e898a3913cbdd445d5f45a598e54c99c5c9ea8f871fcc109ec26f2242acd2ce3455490f30d23a1cdcab9750c74cd5ca298263d1d0e2658618683081bad2e2e2aa1d68b59204584551fca6a8eabd468b235495955c91b0c31d0e61d1e872b)
(k 8 14 0xa928f0f0a9468329c48d146810f2a585957054a1ee73f9185467e99aa479175a8ce4fa153a8a7e9ca66794ac4c9c86721ee614f232a2aca7357b0d0c3b92a0ef2353cdc9a975aba860a9566eb231b2ac95914e9fa9d5ea2998a942450e12950a32f88730ece8311a1e4a955d0e4fa9e8f2b0a5a661626454e72752d44c96a0ee933a8b5b6a342a6a5a4d59baaca246712c299a2d462614e48d47359b8abaa65662e26428e8a8d2aa7fa3d44234a3418546b35791aa636509a3cd6560fe60a9c60cacc3860a1e9614f35ab8a7a3c2c29e9a51561536b2849454cc8c9192107187a467953aae86d1))))
(br 78
(br 101
(k 7 11 0x10525452ea6a187f4d63650ca3938a391a1c3452b91a7c9384592e7b21e460c659946714f84d53e71ac8499fd358484f8832985f3f8d248c93a099452caa27c2f8ae3fa4d0a26e9389883359c5533d13f4f8bf41449d9c89a4e9197c9a86ba5a2630d7e0febf82d453224c4b93e6927a3b8a8c8cd689b045f8654d45f359fd5333)
(br 95
(k 8 16 0x4c4a1cf4a186b20d524ccff1b1523492a22c631ccff2b133b68735392b4192b2726e9f95326f354c61e287311673f2d7378d829aa9de66e7f146a79393729ca1a6f1b07fb694f27a389116a29d2746d13aa89a32d348da4f6108718ee228c6534952194953ca167a29c59cdc951b224567130ee51cd6255672799adc535529884c68f6d4de6a20d311473fcde3615347296a8cd5712a2a59fe562653728e839389aa149aa4e9ba445366ea99e9270be2c9274c9fe66c310a2cf47988852874d9e89f87fa3a0c4f533b3827b535bcfe86a71335ba5636554851064acf4a9875a1a9c3c952a689542cce4eab1274c69a22731428204be8516d99d3493a665392a69b482dcea3294b4d14e8994132a155259d6d29c3c8b268973a5cc43fccc29e635f18b988d33f17f2a2b8db6ca30c3b91683b9c9d330b)
(k 8 13 0x1468110e7524f5924e794256130426b2b4fa644dc656c9323c8918fea31823fa7d433585f294af0fe9f899c44c95e4f546216a3a18a39b9dc4f94736495c2441a650e48d4714b1c646d92b232895a874b9aa6509358584994693538c8d0b518991c4f2a713e0b79bc5c0ef599bc142ad0a071accde0a4dd2726f174ae967926e27e5645c9f93a8c54cee2967f8b87f49c4db2244a1a56488a31acfe559c438982690710e2856c9e44a8958da57099e9434d46ca0a3667b272aaa19715a4d9a58799e92a1b31789d444c8ab6cade66b3)))
(br 83
(br 153
(k 8 14 0x272262bf54c6d3f10544c90a267312e6b4c86b5493513554982831a2732ca65965364752fce641d1d0e1a256a646eaa49bac68dd4c2a6ca8dd1d2644c68aca5a5399eb053f135658d1398cb44d271b0c1aba8e831265949ccf5834b4f8a55a42d29ccd5436cc6c4e5832755d9c21c9f6597e44c63e8e51e5689d55053c92b26b0b28a0f3274d4aa46b1c82a263d8ad28ebf43895a97474d53e919fc8991349a46974c93d2fd1317e89a945f8939ec1493cd67210e712268d147aaa0a1c52b9a9e4976c8ad234358f69726a1fd4528aada3a1c2574ba3a6a9f09752d9615a9f89a4c4fe7b2354d443b8772caa8a8761a5a424dc5594b4f66f272969bc4d66236850f25313fa1aac899139fd155a217671dc54e4e89d44b3aa71b0f655a361524aa7a7b89cfd7eb7)
(br 158
(br 89
(k 5 7 0x714d5471274aebe87a7ca3a3651e4eab16b26f5338982b7)
(k 8 17 0x1c6b35502467155531a1aaca22a449d2b229c489e644ace230da4a1a4f650a3d0e3657cb1d0e1e93d56b252c1e56f3723655c9ee28515224d6e06baccfe862d6566873f5464e5ad572d65653f43c8c388cab789a574528e54537566460d69f54b1ca384faa6461c5394251324f3749b04226a39650e26a59558fa12b49cd74320c93a7e50e8e9ac2c50d134383aab516b7549434d5272f29ac2c1f66aab21e3993f1cc214651d55a8b06945a56861ecafa6e9fa2e2625546b73cafc84a7221c9f10e2bf134fd64305264fce4e24146b0755685f15484ad34532835b0451994e29323687835cfe462c2bb926b5871acd7e269f54b2cac855aaf591168a3c8848f3750fe49e7284d14ea534a2ce56a0f375213350591c6b2849279cd142474da8891977a2a6b9d28b612a34dac95924c55a8b479cad51ad1))
(br 133
(k 7 11 0xa3aa53927eb1a0ca3a8c152ada28810f2a517f359f93fab9462fd7908b51926a9a997555d6127f894c6c76715152e62ab9311329cb4498a72418b745afe7f132beab89adc6ca34531a886128f51c48bf0c7a8cfd5f55e7258498a8e2cb319fafcb28c727f31a8ab55343)
(br 163
(k 8 13 0x65aa6b1d9c5689cafcad2cd6f37059517535f92131e60d9da23448328d5356845939a9afcad5b8d910e90b444d539a9afd574312a27f5324d0e24d3e26aa9d9d37157432cea18939bee5b2143a9ac6bf0b79bab4a1d86cb1b2da34662344932de6e2a36132c52ab4d12ae242abab5b2ab15ab7a1c8c52cd113268db6462a539a98a354d7e1bb610fe60b446c9824aab445afc5f89556adc3655a22cc75faae8727242294f20fe7911ad15188d4a868d347559ca324e688bf39d4c2f8ea1bb75a8c8caca4e2fea34324628d322a35317e51d0d23acb2c2554b5651a2b55221451dbea6424bf566875743875297513655314a48557358acd450e234734ac8ca5acd3f2b)
(k 8 14 0x11b2631321e93927b2cdc5453f116a8d7e565442654d68856531b2a149f91649d5716577a8d155b434382f8d115aa94d5173749c8c50c98c4d664dc51a4323236a19378983cc4ea6b33b828e4e8dd4c54d160e7538da4f430e63d8429026545c4d7e165a995154e7e21c8ba1d549194345943398792df43b88733fa144fe862f33f17f5193a274556adc54e3654e4e2cd530f33527e4d4f32395a7c54e4e46d275689fc6d275f92715b594c45f94556d4686ab)))))
(br 108
(br 86
(k 8 14 0x2629cc4c5b8b72ad0f55ea3434ac4aea244d379c8934acbfd19642a25fc4c83a1959535479bddc988a39c97e28e8627e562dd479bd2c20e86263758982fadcca50c5ce7e566869ec4c5d4eb37bb9434dc9e9439bdd697650715bab22af134993d4aeea24cb248449d7ea1a0c5b8b79ec4ca187f59a2643d2744d2737bb893d655126f75a5d548988703297e8b89ade7e1667120e4e4ad23ab824d5e51c4cbf09351e6e24d3912324d5f7189ee4b20ab48e865fa0c9397f37bb8995c5592a56327a958b7a19179babe974525627c5b94593a56a1acce22472b157434187945c51a4c398489cc39a2cee24d66b79b825d26510796c451b2cc42cd264f64646c8da44795bdc457e468b9312ae9fa8b3d5bd662685)
(br 89
(k 8 15 0x1394c51b43c519271328a619460f3474fcac9ba8e13948c6d574322e45c2a6774993e559e4a3388aba191727c29ae36d95851c5ca5a7a939bcd45593d8da7e26420a994f871499e44fa8ea32712e4ad3e184419c5264142acd52224c516a379126714089ea4c8799c4f93d49c6d0a7f090aa2459a5453288b0a89a4ca829e4ee28a3c8a325cd265018eb29328c9f9e9c50a10aa6ec422d3f9b93f89de44c93728a3bc846b44d26519c502297554d48b882a6a793b96b54c4298d339e9c522b7)
(k 8 12 0x46a4d2328c5189324f239b9dc1e55e2054728f23518919dd3f2b11757845a7e30c8732dce86484acc5ca8c8c5189aa7cf34795a0c499398589ca7ab55154612eabc8c85a8e4ba0c85a46a328e28f4d9188740aae864d451c9391a2ea39b838c5ca2a6a56441cd4a3a6aacd162ea31352b31748ce256428c79389334748d069f95b442a5221fd3226a9912e9baa61e25ca9cde562f29928e4e2873f49c9c8a99f841aa4a393a04519679fcd6162a41fd331b2865466a4d68a2a4ff2b1472715250d4625caf286a32f8a1a8eda50c672ce45a5d070b13242d272da50dba7d2ce9fa0d5246d5e87a384dd31a188589a2c42e860cb4344d169928622e1622e269721628e7993a8d6e266a39274fd3985a4445a0d56bf)))
(br 133
(k 8 13 0x4fca89165187f3eaa4254d654499a627922cee9903aaae93296724c849c5c9ca7b57578994e546d113da093e4b855e833d609321025f22c52eeb514fc9ed5e72ad0a9418b70d7573042a582835695720cab0d69ca8da3430ab9994610651aa299d1c5593d4acfc3190651c9cf213fb5a8e4295a83050d16b79fc4d522dd3d44d4305ba568e93dce7222c459435ba64a1a5c51565a3a4ea31525189122ca3bf97c4b89c935476d152349432588725cb528c34a4f7350e6a122872e63390f472cf2740a0cd650c2b6d681169998c79ca94afa96099a2b74a8a6b6d2541e54a83b38c320ee7272a62eea95e6ce46d51a18b728d5330c51987672caa88a8b75521d4346ea82a83519cd0f1e05154aaad46d29ed9c4b9575309954455ce686619068bb9d1cfebf)
(k 7 11 0x13f4727a20a27ecf5f13f73a8c9c20d7393a9649d5a992465469655d6b27a2b53da8c9d1b8293f90aa46895a24ead20a90aa5973713919645d5aa94f8ad5bc4c9a93d8296e24e6092f51182b74c9134f452e2e938b789d44f2b3)))))))
(br 130
(br 98
(br 156
(br 97
(k 7 9 0x22d590ad9c469aca340e526a50a53493d4cd6649c52afc93a2eb34191b45e924f5339b9270aa491074990752d9eb6912b22172d2d652c9ee220c20e7e52a2ca334885cb43b9064b6b2488a55652f1b0839f8835293f5cd2251c9eb6a1)
(br 188
(k 6 9 0x24ea72429722e93a7a9515b4089521652ea6813ccc44aa5a2175b1c8393883da6e4de831748454ee32722e51cf685907a0cb4f2a5)
(k 8 13 0x2945854a48d045068699946505274712d44e964b8a34cd615fc2c59e6e59c5c39839a9c93b2c658c707a990720f5323741a185fc6d27998a71ec599228d2b74111aa0c3c5391a3dc9d6e51c24f5ba3a44a39ec5668f4105f44d5e0e2a50f33120ea5a6a915988b284591e54f5349845a84538c7509a41a52aad85fa555bb58bf52c97a9cc48393320d7e2be26912c21288dd2448a4293d84aa2d6abd2483d855b96a961618e712c2950af3287f56c4c41941498b799cdca9941a8883d4d41a395354666b38b96c41ec6998a732e821ec96d04488a72cd4a98d4d2614a48da48d43c5f8b3bbc9d6e14a9328c284a33d90214b2da4afccd9434ba66a785898a6ea312a98953a48a8a67779bace2f5f)))
(br 86
(k 8 12 0x48c6c8bd04468832d0911e840a965a20448e7e8da44b34910b46951053c2e5a4de2f4152843966530c641d0e7f56c29d0e3d9893721c29e3625e26438974c62e5725a4f52d8d91b439374b62f4112d93a3644c93a3747439654f52d18c90a1e46595418ba36b216f374fc43cb4584c72177d1965aa513f28f3713385ef47a91042d226321d8e42e9731a49e422c93a088730c2e95c8bd04242575050e7926e2ba8281ac88111349ea649e1653d579190715c41c2f464331c126a7a9a16a0d2e62236771411e9c49f964a5a0522a9)
(br 176
(k 7 9 0x2fd572971746d2313a8b83cacc49b2e4e262529e6424d521149529e4a1117298cbad8fe7141d1c48d2a42d2145ca3a8723124f250aec9aa468d93d27b4793a4223658d5b4ecd5b2246b19a6d22eb6328f234869291)
(k 8 12 0x50459e83172b2a493f9ec8c9fc84566469e8c3b1a0c9aa421a45292334a769222e90aa6830f2264fc9b9de2e45d0616ea99738bcdd35879354849ac3c9389087a2c8710642c87adcb29740845a043195b9fd1cbb54859d0646eb7695649193748d1b3b91ba7d25210aa2bcd331488c309d32e4626e9fc8ee683aec4b9274e94241d7614d0b2fd4f41d1c98897069a4a629d4094b50c3cbb752b248db32986728c91a2e85a2cd218623526c2c5d0bad8a0d2446ee69ed645991b9e923a79ac8dc1d2250c4d6df49121a0a635b2924c7135128250553d8cf61e2ccb4c3ca1a0c45d6665e1c65846d64f22cca76c8b3489532361e95159a9883d64a9a09fc5e6de50ca9b2ca9acee65a42464296d660e54d0ba7dd68e71))))
(br 95
(br 78
(k 6 10 0x4d4429330b2c24fd592950a4cc6c429332707f8da4e49d564b499a4f558595929485cb44ce1727a3a0c4f44394755d8e6a98842cf54793c3c284d22c88da4f0bba86cc9ec24d4999653291)
(br 83
(k 7 11 0x1024cab4898d65191628d322a6531473d96543391474d5674c8a91ed3516502830aca8339898a521767a18992b48dce666b70a12a67aa1a660859989ca0516ad16a26b5554a0e1632c9aa4e730852b5174310656cce8e8705942828e85a2e8699ce54242cd94d4399fc2ca1502ab)
(k 8 12 0x1491f522a92641bcfb214b41fd06489472723649d6a20d53472ca12e81244f6b7147419474a9434e5218789128e99a564eab0c6558632dd1652455a544b5464b9667249cb59748115593cd45452a45885908a396a4f474185bce45ba27332e2b0a732748854922a19868728c48db4569424ba8651e422865b4913f4b5279a893cd4594097110254d168e833589950c5318c4b5465591b4b542284319169513d50d24cf3906b4384b4ca879c913117494091323749549134cab422c50d171b2984d61893a2e2691177a1977a79339382795c2a54aab25a54a8663a3a0cff0b)))
(br 101
(br 78
(k 7 12 0x2469f25a5643bc3d3751e46bb10e085aca9323878ac8a8c8e92714f84fc8c51d2327ce24113f5f085ac92754663792a248e6b493c9230d25d0d285284989062474b237354f9c5533d0a9a489f34856d3ea91a70251cafa4ea8a7e6333)
(k 8 12 0x139272639233fd444c54516b98d46722cc48e7aa895f9ca7cf32713251d275993d4fcd4508fa44e8a27a1dea29ca7cf28d2aa91a8e4c4a8d155a44c28913a0d453d4faa4a8a3646d5a9192715b5f4d43b93156c8d3e11b54ab44690e87c8caa96624e93a593599854a4e26131898a9a5a4d35a985664e879e48daa6469f9e89a891d4c9e9ee4e548ac964a91e51a932460fa931324995a5fe7b233c93507da5aa7272cd33aaa7cafa9649c93a47510f28b5693e87a3a9c0de9e93ea99889acb50fa38a709f2a48db9a862a48d99d5c4d42e28dbad458e1dd3d26777a9cdcb09614dea211b53a1d1e46bb))
(br 89
(br 97
(k 7 10 0x7d07f49c93a15264d52d49d3a7125a46d0fa188527c779385564f610ee719aa6456e724de6a26eadcd62e93a444de6a0fa9f24e4e969374b48792227cd3274ecf44c92e488546727f2a28d15b8ba0f3509bce6a3274989927c5f2853b33)
(k 8 12 0x24e910f248a4eab26e20c9138a4e12f393fc5c8793926f0fbb9370a7612b8a7a1e93d1c49d35b0c5d566924e879474987f49e2e2ac93c5d2b6527287857e73371772d3f9474e64e26e9ec3c879221f6a27f28e87923272b69bcd5265452745c3490339127a7c3c9aa2e93a4557531479ea9e29d0f2441e49299954639389aa4e913f92728f4f26a2b727a98b724d5b8b9dc54e4f0713952d33afa8e2a35351e3696cf4e211b45e5a7f0de49a2e1bc93a98adcf54fa3c9cfa9f26643c9f5384b22e46aec9694793a9cf249c45d1abb049e8e4fcc53a4988d5dccd321434524e4fcc427e7a4c54599a9c27e62a2aee72c1))
(k 8 13 0x1434ccaf9522b71b49ea69308d0a938954a991a7d49a7c4e5261429f999352ca4fa4e7a50454cf499a7b398d8934cc3fa6450926a1ce65ac114b13e96cf52618296d2c975ae66c71311ca9254a8e408c320e86079a592eb7306262ac5590c6328c3c93e30e868312ea594b48e4e22c9ca7d83133f85e6629ece43b9652f88541b0c9cc4c899562a493a1448951264fe5490aa5cdd87334984ccb43c932832729ea549ed249eaa41332d2aea3c8d074321e2b28d0931deca20ea2a92de2e11aabd4543157a8a868391cdc5066652d2d4c49fd06161228720e2e5654991843896a95453f91b3960c4d762864dea323165a3a7a206a327283311474cd2396824f0b4392755a0454c8e627911399a4e42c10e39329e65a0f23914b85a06624cca3a7b27a2ce424ea5899470e6a514a9f24eab9989ea7c4fc4d3791b1d4ead)))))
(br 139
(br 137
(br 160
(k 8 12 0x23e59d76a92624fc2c14a9d28b514c8958f24cd451fac90b2b252d4672d12c698a72294972e6b7276668fae4af829616c73a95f0b952616c7b28adb1c6396e49ccca2893578a51fd8f1f18e1a359b29592a68a26545aaaeea2ad0c12347fa89512744e6a25ba4e660c14991a24cff518facc06b389e5a256573b188d167331592c95938b13519589108d3c85b927512cd6424ea2a9568b38f2d12b242cd165491b9d8c8f8f225c9184a924cd3154ab6ae34468aeca4ab4a8979549515ccae9a2e50b0b7b9d5c5785bd465b672a25354b3fdb424c9712f8da8d644cd264b9575671b95133b3af2958d20975bd9cffa516742d5eb1d1672c5)
(br 166
(k 7 12 0x2a2b1cc4a897268ce45ac1fceea54f8b915135ab56e2ab794e49cb445bab4544a89e4fe5b91ab3498b9182b34eccc5496e4aeb64c616246ac8b540d4459545a89fd0b688ada1675159a2aaf51152a4d955a273332b23fd4566bb14598a662b2d15d8a2a049987520ccb732eaa2b467231d5113746d65492663fa8b3956834a8aaf31cb36acc494ba998e599fc46aa6bb087468f7330a2d651aa9d6e56c5)
(br 172
(k 8 15 0x312a8922d11a3390972727f2bcb3a99ab11a419ed5331caf212b3c48a2a3553adcac4692d5fd2ba9826e972b95e22d6e59d4c968af4268a8da882b91a792a6caad2f62cea2488a8d144de5a1168da2b1496a6ea9ae45448d9695720e8aaf091a9ace5628a850975ba4ea8e356326e4dca9b195ca4ddc5b8af2dcee544b759d4ca5961116a32be8a8d5693714659d4d770a346db4958ad2d70a25eeb519cb645255a11b2d5249b92ba9d14a98ad5494546dbca492316e58f1337a2d95b22dd6d2972b27f31ad95310e8d2629c9393a96a59c99a2b44a292d4c5393b93752c8d27e56b32ca26ea59fc77296b3a9858cb79bd9d1aada8aec9c9454e5a229365568344f6bb30abaaef392caada88ad15b45548596a3632ce568b3aec62aa2adb1d143b8a2b155a4dca32bece16b5115ac54bce51b1f)
(k 8 14 0x17936575a5a7f610b95298aa5d44aa8adab95559e962c33326662ab58e2a25dccd3e2975149cc5598c513f4b304aa8832ce964cd823652aadb584aea2bb05197659caea2c52a293b66a73904add4b507f3db16a2365851b2b50b992f39212ada8b16a73117214ab9556e6b086ca54a8a942ceee2ecb357ea6c50a52e6a35556d24689319f93105c9fda351516662a4b931c4c67ea2d84a295226495515776c91f5cd442e68a2a6c22e6a24dd61a4e355a161b6b64a5c24569669902992b5356e7e312858fed10feb30b748c95b098eada8cc4312a1b088d205b22a298ab5521ac46b44b34cd144fd5ab0d257652c8d514b995a15b4585828c9f4292363ab5533106ca4d7d5af123453251463cc55b5115ac78a2b16d749b1961526ab65))))
(br 81
(br 89
(k 7 12 0x2827147ca0ab2a286f2b6a2a7e6a4dca2d448fa6f350f29f46aeca0a6aba87d5da3e7f12a13f45ac839a7e6a27c39d5e4e2ec6f26a5da7cfe1dc915bb641dea6a09374c549564a5d4d412e85292a832c249d4ba6a72913489bdac1ac9ba2d413c86b3492c849419ccd51a0e29ba344dd2b25c3c9ba1e23541959374af36a6a0c4187946aecde194772456ec5)
(br 155
(k 8 14 0x6189acb4a38c395d14a2ce6b22574d4e696d9312a089c9dc6ca0ea221e5d9dc832caa0cd450d7cfe0be50c1c2752d15db28346b4458d2d848b1a5b094b931a2895aa6a25ce92515512e749b285da57510eea4c3c54d14a2ce69a14a499dc2a70f4e4ef730eed14aece20c48d064b54583d1ca9ac66896383aec625752eb4da89890a14bdd65a5bca0a5b63a2caca995383945688848c31fcd1509775195ce6b21076b15110fb9d266a4d52bacdd53913aa2939187595d939565434da5b1454d6b3c9525ae9a16b46aa6d9282b5aa6c5ac9592a4a9949b2a9ac5a59655046b1092a4bf070a52458a549dd260ee932944b4eebb45586ad)
(br 143
(k 7 11 0xa907995cd50b272546b2ad2722cf45a09453f8a0ad45aacaa0d151a0bb17759a08fe17c7d46d6cb99a9654d53985b441b22ca36b24acada087b1bc134de531594e55a4897cb29dc921474ad0620ee659541a5a1c27341a5a4ece5253921646d9ca2ace5110615b2db289546d642b52b91973b3d052ec5)
(br 149
(k 8 12 0x972b442443a129f0be7b54cfed109127d07ac8fa1c44f9fc918b5216b251c4fd6e6a8d419350a6536467f1164294d9aaa5720834fd1ca99572a3234fd655ad909da0821e8283a88359c44cb12a090e83468833f8c321ca956aec46871b68972ae6fad84b9ec6f4a87f0f23fa5c2c8712551a6f0e2872981a4e24aa34164e25cd040f659838ca3cabc12d23a08692358648d5f52cf67f11a2364612b593da5cd65050f139a088b25c7fac9b36d28a5166a3fae42b8f695282294baab26fa993511d4b25d875b3b90f0573bb127b0979ca9a3066fada8f4110943941534a0a9a4737a3506c5)
(k 7 10 0x1654e54515ab39525b4b95149562d8c5658b57163516165494712e9362939acd4c2ee96515552b2a2aeeb62cea5a75395c93121291296bb4e58b352b621456d6d68a344bb0ac5b18a090ab090b2b51a282296739f62d8cb6a6a62d6eae4e4516da5166abb2cab6abed90a521d76565419c8a0ab35b56b16972d)))))
(br 165
(br 74
(k 7 12 0xb30c524e16166532b56b46c7c62cacbacb48396d8fd24366c23156d57e1226f69166849b361a291f49d3318a5bcde93652662652695a6e18f2b41d8a41d7218b0759cd4598ad46883b653e07b8fc8c15ec583a3e931b2849765b8d94f8bb15e2f96ad949acc921374d6c695b142ee6e95b670359)
(br 67
(k 7 11 0x2ecdd0ab859ba933145095a9a8ab2b51a1847749cb42750620d764e5565255a62ccc1ad262cec518246ab5060cac52b43ba4c314ad418ad35c8c62ccd7641c85b44a4ab55619441b14a4ab58f1f0409074726641b44a8ab5762467b0f62b51a8321e6e91aa9aec41b1c548e26e9333b8bb51d3341b0d8b2b)
(br 60
(k 8 12 0x1f4772cab90ee46a4c6e972374c549cd42e66a6389a9dcb6a35762e4ad55ccc4d5b220c29906d957933234469a22b6b7412da6ed4d772b0b93d87b4188d4998e21661216770569dd8a8d5d8711b2b90833fab5571f14d0bba6ade662ecc74186b1dc364b73bb146293a57b45273712b43d3a5450f0fead4695b124ad8ad9b97cb748887a8f5b41c424feadcdd264dc4cd54a8ce4469222a33949b14bb91a9d9983793756d2656c4891a4943edac50a6b16b2ad94123462d4e57512ca4f95ba092b56d3746cd57620d0f2444b53349eee4dea693194b0a92852ee1733756ea227e93356c9411021fd5a42a363eb3)
(k 8 13 0xc516762e0555061cd522628b3b153aaf26a48da255499b453a9f0f69184893a46b14b38e2ad618d14f8314ad61d9e82bb1354e9353653e639761769f27666315352669f31d27072165486e9ed7611a54a4d8f1f049a345c95a15b3962b0e9a12b53456ce58ac3ac8ad15b750bba3aab4db2cdc122c513a7f618b71fd3e2ed5113a57c4ecd53e619fcb71f848b14691b21379fa458ac3048cd43e9fd769fc8851d729d0832b50a3f90948b14a8c7c12e124caed1ab3))))
(br 74
(br 172
(k 7 10 0xaf41c95926b3046d6e6abb2ca46c7c41a0e5a495a34ad5d8b95448395a8d8fb1c47d379a8a2ce51a93887a575127f3512babc9d664ad39257271234f9fc9ca35722cc8d09320c9baceee5163f512572756b649c947167398f82a73949ae7373b9474e45d8912ec835b16557976598a3abcb346c7ec202fa355e5da4c54e8e4dd7622d22b38385d897273371bd675312320d5e59a3656c5)
(k 8 11 0x13125a9cdcc6cab46c98a5265a18b4798c1c62cac4b44fd8b49ca9231f137a492b4ddb24dd694e4ea1233b9394251aaf2929d6297723411fb4d86c636448b16725dcfd673526a938c59f9094c5272c335ad88598b3112659cd60e3142b56e62949bc9e454cae3028149b643b95a999b90b292c50ad85909468b0d258b9b2123ca5e3f6518a526665265a27c99d2449d4e622ec5da7e5627296d1d498f88aa662352707106499571f1273716e41d0b49b14b99a94517249cd4a9927311064991a9a97655ccc2b527371734dd2655c7ecb67))
(br 67
(k 8 13 0xb4aac96942568b1d158ac326a96896a35a24255a83306b190b49d5c628d114761b16635308d4d5065d9391423894c46a0d5651498d25412a55a62ccc56ad618b2d4c6c64c6a7591065793a11a8315f25c8399a8ec36290f1ba544662a51a31586835d8ad1a2054d15075156aec51d862a2a3e5ca8e042848dcb97fc0d7caba9a4bc8cd629b232eca8a46c33b8639775151d06c5accac4b48d18b334186295a835795726b630a656ccd562a457a349728438871a8b445d92e1dd264ac95a5d06c5246468be15297418c5a4ab6b31f)
(k 8 12 0x2ad3920c4d5ba508469c4469ac7762a4c41a6a2e4ad15a41a2db26383bc8c2f9723653e835783da0ca88ff235dcac2dcee1dd2628f2b24cc7419231c48d4d4b76c907073a99632c75b4988d919dc31526314f6835dcdc95a6a2dd2d4d52628ea9a5ab72af2726e55e4e85137b189f95cd5b224c9aa4426e8d5bab424eca4b537a9a8224e9bab51b4709b9bb535068f391474e49ccdea6a08912b456d2e6f46cad8a26e24b14419314b6b624ca59bd449ba56546b7355dacc1ec7348d2e2852623483093235d87b172831a246a4d5e2e441ab5562ac4892611abb3796b9b9242e5655058a2b491468ad3fa5d671f))))))
(br 133
(br 95
(br 156
(br 160
(k 6 9 0x5b4b92dca71725ec8bb6e7c5398aaaa8b2127f1329683946b99355556da18b0cfd4b31e271f089ab48328675156a75298b2d)
(br 154
(k 7 10 0x51d3f58c28ca525451a9c50ee2b93a85cd8cb797751d7360ec68ba2c7c5b572a48d9244c3b0ad2aa855a0c52b0ee7272864193241c5295355572b6947b1d0cc654da12aa75147b9d44fa5dd531432e775b1d1d2f2d)
(br 166
(k 6 9 0x58d3f13f5b9552aad92e2a2b16ee63945a5c842975616b3f28eb5d7d552c93d2a2d916a316eb49bb98f2716e29c831d4c5dc845e8c871b)
(br 184
(k 7 12 0x1a27d0bb98e8fd1cb745ae45ca26913221d4c749ed60ea6331641ae76ba38969d56e1022876ba3b642e68e25d6f3d1472657351baa545084bdad853c9472dc89a84d22eb2747ca9c4d2212a22d4e5ba04c2a84b5a8e5ba46dac528e5b922b68b6d1e3e5d55193ad454d5f90a4e47ec651d5f45)
(k 8 13 0x53c52d854b2f645987731515dd4f4a98a2de63c798f4318f330a55596918a5aa7abad3d2a14295586362ac8da545592b7752cc796d8c1d626998a52d50617489add1628e5ba2d4653d27051add2aaaa2ca594610651c7cea61decc73fdac2bd3f52840a56ea2d7434ceaa53ca798699d86362e463ccc45a8e4e28c53b2aa505ccf25cd1c814add428d2ac596d7cc494e6c92d5296a24448a558a2ab212aab9c9ca4cb45b8c52565a44e4e2bd270c72d5585eee1fca88a3629d4ad14a509568712d5184a9455a8b219792e755122a512783b16c215eaac84a3cb69753)))))
(br 86
(br 160
(k 7 12 0x28c830835292d98a9c4852d318630f277528a3418a52dc418b7359e52e18650cc650d57472dd160ba7f48ae42f3652d75590a3e4cc45a7f2128f1b47ca6214fe4fd330af4fd4f2147e8aa90a51072d226538b3153f848506a7a2a644b6e2133a396f1522d1b1024554b2d3f85908b20cf240a9d5749)
(br 166
(k 7 10 0x173a396eb95244596ba1aa655949132b7aaa8f3f2c64fe262941e9573f909534fe37332ea1b2a4b145bac263d945cd168e8da27312a228f0e187314ccfe20d562e53316f45b893d2bf33526aa30d3353e8f27)
(br 184
(k 7 14 0xb5d2c17343b5c7c52ed628b4940d7caaa9220ca70c642aab493e84b98c992864194331951aaddcb5d8d722aa29767b5ae68b4716754cc7b596ea48d92e4b7a285cd4f5ca92c354e8f270fa4882edac12f8596a36939438fd1c89a86b72aa5ae3e938e425b55516d65bd457223f6b2dc2865a5cd1e933d2aaaf893a0ed6151aaaacc310e3fd4c2e52e2e53263156c7a38775b8488faa2d250333)
(br 178
(k 8 16 0x4f54528b4714f4fe2699adc5c8a2a67154ca94a39322a68a8127a96899cff124852d515b216e2468f3d515524cc3fc852d14a5ba8f454cd844a96b4fd134888344c512a6266a714f6131d272fe63cb68e31ec7793c8a31472728e40a0c99a3693a9ca9abe9fc4d5251cc496b1c8a3cf56e8531d7230cb7053d1cb7b098e87226a14ccc44b5163c92a31d522e479255b21867f0294ba7f2565ab914796a3e93d1421d2a2dd47b098f314cd44bd927a8a66b1aaa295212268accc294ce296a3270ab21cb74284a9574763cc712294a1adc294ab93a7e49d514fe6347dc88ad149991b93a940fea942cc50349)
(k 7 11 0x2aa366c24fea3872a2ba8a4a96fe4ceaa7f2922ab492e9135b94940a54aa951524ba2e4939513165b495294940d7c89893a5b492e9555b9022aaa8ae422d72aad244ab65564852d49d47530b917254cc67a2a4d9b092da88a8a95551b254575554fea7aac15cd92e4fea7a54256a29e98bb908547d4a62a069347)))))
(br 72
(k 8 13 0x2dc2e5795b8a5dae3f3d17263a96af9692e6d65bc9c204b78d8b757d274eccc50e368f8414cc2e6d6c30774ea8e4f3504b9ee6620410eab2750252ccc4bcd62a59c688f2815acb3ccd358d96b14b4fed73d1619fcd63f631568da422ad8e4d43449d9ac5468c8516585352db1b2c321a992146c8d98e9f9ec9f9ae661fc6b14b8f26a90d9c9aad68b06b439173f6188fcfc90a5c30d2e30cce4850e156672785599c879fd9c9f97c8a89fb6461a74ce8b418ab1e453eea526c73547c54d5e2dd17212a72751d1cba8b73033545527a6893d3535052c9e9a3766aa9b08a396f4d0d6a990893d352158422a9aae5211353fd269bd1288b91731f16b2dd7230ca3a3c9c2a7472de364eccc606365864f35b88a3c9cb0cd4274b79991b49e6b7111b2766649e6a7f4c88aa273329250d33212429fc7e8355)
(br 65
(br 163
(k 8 12 0x242970f24e8fe485454b9d4a794db9a63510d22a46a55549b492d62561558556d29ea1ee64f421c967912d43a96c619caaa1d87670ea51a8a4a89507f46ea299998990ae7f5143da54fa264544af7329ab9a628d9512a2a728b3d8fd8ef6264a530c528a5a1956a719ece4f115b19074ccb091f83d8c969511d4c20ea4ca95071212f88fa66a2975cd0f1e17290dac90d842962a96d8d4314a4e969a899c99a8687b398c43a0e2cf2dd9855d9c2950a1a4ab54c842950a59d3b2d998beb12b0d9c9e9d4a0cb6c73f0ba0a234902d93394f47ca7a3ea722a47cab0728a59d318a8d3c1e5a3398c4c52d4fdb227f1f53aaec62649d22a9692d5c6ce970d253502a718cb9aee338752054eaba182aa65431524e85c4e99c3492da2a5d868b)
(k 7 11 0xa290f672668d96b2cf4196d0d4b23622b314cd4e2834346ecf4f2a2a196b264b5852a66a2b95254b968a8cd483af645dae7b1f0a4d94b0cd63e4d45390f4196cfca493d4b496a8b27096a6693ae53a51976d610f3f2a2545415867f1f04c93ac3bb8b0dcd0f27172a4885585572d9a8a1a5c8fa4e5e65a187272932d9addc2994e0c69729ea22a4793a95c3ca1d4b55))
(k 8 15 0x17290d3446d2a5489229b3317335b4e245345db5846d515cccc22e2651547275b84e91f46d6b42a9ab99adc429ca326a8b23e9d5c91f62489a434d54d045cd3a274a13f8b71fcf6274d61fc6ba1881214216926ca1ca49ac348ab6c9491a269a9a2ca609245a54c613ad910e458fe9913f2950227e872c28b50d258631cdd2541ec7f4aae430d2e5188fa1ca3538b728c51c7d275c8299ec6324ea34a92408b51a9d520d240a55b21315466aa92540c72d49ee29d5c8dd10295093a8d2ab92edd428cdd2f8690b2a915ea28d2a35384b4c76728651cf48d95549d1bb8a7b3506b50d46b729420e9398d46143319866b45e7c2c8a32fdad728513a28f16116b9a192758c98b0d3350eca59cc74ccc317315b9d34eb47)))))
(br 143
(br 160
(k 8 12 0x968a945a8c21cc154aec41d4f2ed556ea9c4c8993483ace54a26539176519dd22d1145a39472e2bba48a553d45122a2aed5225c4894a7551672c526a429354c89959d4b18f3da38abd3cd14f6aa5cd4328cb594b1314aa2d2e72b90add9642157835cece2ae912e67a314aad2499097538f2594c5a4932a516b48ceaaa94ab914a25eaa2a58a91898529d5511733d226a4952c50459e54ac1a78c12a29914746946a9116a8ae68aad)
(br 178
(k 8 11 0x14b27f6115a68c84569233d18250945344a2e24c1a3868cf523691792454648ca8a0cbb538a2a8c6399cbb509232bcbb245a25441fe8a3b94ec756a644e8bac49235ad0a28d132e285aa883a8c3ba7ac54184297515e8da16e33d28f214894518f3d25b23099b5a8e52c84a5a8b5156ae4545462b4b99e83ad1cbb58456d468a27e9eb1642a914e6285167b77246a1d1d55418ba90add29e9e8af28d0a2553f5c6c2c54889a97552e7edd27e2a68aa5b15761765590f4b10ea3c8c9189321d43a5b141e4a9a5b055b49)
(br 154
(k 7 11 0x83156d130eb998ec516958493b1a9c54556538871066324c9d29d8a31cab5c86294e8720e53972ab15693b3a5422e8e938bb48c5caacc61d468d44fa31483ae4774b96355539c183f1068725c6890725d72abb3a8c2a5496296315593dc549545733d)
(k 8 12 0x5f45ab49eaaa1fcd19c87320c9356a9c9cace2b8ad43a8c16d43d0e96b98951fd06bb091459264e4399062e493639394f5767f27b4fb98b928d4b4b4548d2315695ccf6c614696a438f2429eb1e8747296a88d914b519694f2c33d29e9eaecabb7240ab6932325a908b1ae67a1b33915a5ccf49ca429ed0d5665cbb55455d9cbca8a5ccf6e61329315e5dace4e58f59cc749dccbaa7a4e71e14e9363d8e960a32ec49b1e965b456ae68632a5cab6932d0b912295122c55682e54f4b68ce429f0a246d218f4b2467252e9214b62d1c9731ca3a9d733db597512a63d5c5d8c718f5756d2547147c78ad63d2c5c862ab69244d492e456a92b4aee8b432d228ac5a48c70ad53ddd475ccf64771))))
(br 83
(br 137
(k 7 10 0x50452a8a28b71a8893d15419ed244193fa5ce49e852e6652e7e52e4ea51499f93f2356b1c2a9639894f14f4c6c723045a0ec6a55c85064657e6698d8c8adc53214152e6698ad453506a5a9672d1246a7916214a6d2e7e4c498d04a295b516c6206e3495694d08148533a7d2410f4591aa57653d3f2ee9f94d45a0caba5cab94d9fd2e72c5)
(br 161
(k 8 13 0xad26462a721dce62b499b3a545255a2ecb94e4a655c9acfd074b063ab53110656d068e2dc62dc6733d26a5b97641dba1733968a8cb08b9097a3a9eafd96624c54f28cbb12e55d8e6a12eafa8c265a256a1ece131a396e9aae67b151064c55a5545cd1cb79e8ab10e559cd2b1b1521a281aba7e5f541146b9141aba7f49568ad1494b6a64b516a315331d733da3c8cc693951ca3b1e7a1854a8a8a9686aa52cc72ed475569a2e4a3b1c4e572c5b88b917231d5a5dc549c8c73c89943a946e94763d568321)
(br 173
(k 7 11 0x1e4970b2a5a753c8b74aa2c2de722ac689ba79908ad2ac9f4a9cc4d4f25553f2045290279968aacd67a5845c9323ca94819093551ca39e45265a9acf6c68324e2b6ce28f499e83ca5cab2824b9571b49e4231c56932951354f9e44ca932d09f96c86962ac3a93e9e9e4aaa369395695a98ad27e1f4f21e52e55cf44c9419ca934bb1a4c4e6be2b496a5cb0a6a96a0e8e1a23b8b9b3cb45c55e96c8696a3)
(br 167
(k 8 12 0x1634cc4fd8a4c4a3ae2b968c8c4d541c392349ee22c6b2c8c29aab91de53968893a468515335609e42aed14f8d11833f56840a62bb27ead1a2568a514a7f2835741a7cf215b230d12b64640a0c568ad99856c8c56a9481419e64f4b05355a66117471a29f9184ca948114aaaa7f3309f54c8d0651c20d737126627c8aaae46d1374f215b234cc51e46d135c8427d5a0bba49332313e7324690a96536e891d2498a7ab4a93470e625e673962a54b2aa625e6a117a32bf5393841a2caf9087754c41a2e46a3)
(k 8 14 0x1ac9f92e9e8c7a584ba974714990ce6a6532eeb589fa5a7a52d3d3a83052d4fd2d3d5093515b4903acd4a54f9559fcb452c55cfd4a40c853dc182e6fa50d2ec6830f249cc5d4c832be970f2ab9089fb1cb19562565a93b067a2e2a0ce4bca7b490ee63a6427cad35907271392658e194993c95257c86969312e41840c86962ae8393a8c25d4ba384bd1caaa8f8b3982dd5a6b2be4b83c92e43ab55629290d2d76530ad2e4a627c871aebe4b9ce661324f692294a93ad1c295270d71b60843c6d2154932ad03c953211a33daf8d12932d486969f4989f4b45aef25caae26a9f939e43ccf449961172d1a38ab9fc8418234a65a214a409e4a956a1c56a3626a9915b49969359e8a5206438327e4b68e51e9646c3093551d764ecb50f63418974d5212c72d2923bb465e6c6a9a434b08156c9d4767)))))
(br 137
(br 86
(k 8 15 0x246459572af2351a1c9c8919e52d51a5c49a7e25c4b9454fcc591a2e9eb713e27d8e247574fd6e55c9fadc23552c727d0e56d4b09f91d5c52e9a58ecb3f09f4392f5fcb86392f9f0974fa4c81054a1c7f27c989734d18b41a59334badece1234fc9c91a5c4fe4625d8ab7a79ac31e66a78abaec7f0429233f5ba4c9390ea3a5855c815da1cb608b51a1c9fadc4396ea6a82a916516f71938b721eaf499193315225693232669196f4f4b97c48d46296724c8264bba5adc1228d5d557a592e9314b25d2609149d2d6f5312a4c42de7fa12a25116e99b294928b4353d27b8c8db225c4c8a5a0cb452577230b7282bba596391cfc358549ad0e48d1727639dc3b87729290a9a9187748ca5b0955a5cfd0e25a5454b9fa1d5e5194b14b3926496a4e43b053e83)
(k 8 13 0x1dca312ea52624c6cab8a54a693329a651dd3e51a0c9892e2ec911168351b644c576aa8bb58ea251531286ca0875dcfc99d5e82a90ee0f277077919ad3e48a641dd262e3279195e27a989f491194855184c54341922a32bdb221ca0a6257a4491a7c43aed3226293ad44f946a59cb4452d6e5195e24f552bd064f45c646d105c64652b464e4ba0c4b852aab273f8ea48c4e8fea5689dd3e18e4cd2e5d2ae31c97b19494f4a0d96e3230a6b7488955556b2ae9f9b2b7077344eaa59cae4a790e519414c5330d153d2113b33a08afa4eb92969997593d267b714892d12da5ccc68a7b3f090a667b5bd3d7655d4f26293d4c68a9e55d27a9dc420c975cf4a5ceea53e8b4d0a599a9e9fd0672c5))
(br 161
(br 65
(k 8 13 0x13f41d475ca7251cd73d0a7a5c5aee367c794d5c6ee2ab8f18a3154b67a3c849f96a6286b1834b56a1ca29314d52a9e8a50c643a544d5659f967abd2d3d9684ad5d4727e87918812949fddc5c4c6204a92950f672cf4790aec4e497bb86321e7e48c4bcb6ae4f68e51c8722c9d295a231451e4210eabc8e96d94e421c9791a42a95682ea9a7725c9a94b4853f3b9214b98c18e429ed1d72af2fe5ca462e49c9e67a504aa8a5a0c1c3191611a751bb152d2a5b3d1e4215cad1476c94715cbedd4a84f2aa8392368891b655b3f43aac41c98a422665a87b395713520f2d486ce873b9071b2838d941d562bd1d16a3)
(k 7 11 0xa4aec9eccc5055a2ac6895a5cdd53da384f57341596c7311564a8972bc56aae7b1b27a5d97757ca59c9a91a33115e56ae49ca968e524a91529ce86aa5bd673424cd569a2ec5255a2b572a5176a3a72c55568255450a04619776b18ad497347b8c842bcab14628d7275a38a3186992d62c741528af30c22cfea3a3ae46cd255a2b44aa34a314628d5b492657617375315475c428d8b350aba5d06732d))
(br 150
(k 8 15 0x2b4318ad618dd285069f2e6086ad41aec2b692ab0b9205062b52613e2ed325cd1c2b53e5ad73450b9a3a8b31584a3a6a5c55a5cd26ce952662c2bb15b559f8ab15a4c91a41dcc4197320d7655ccc4c820a2c975cb0e8f210a3dc541a484ad7d719c939628618834fdac25d87475ccf4214a5688ea508374ea294c150a7c4c91a55947293352953f67b9835cfc35a7cc72ca29aec28502a394a28ea0cfd5e33f475aca54fa0ec604aab50631426506ad43d9ca4932c7135358d927547295351826cdf475182a141a7ca484f9fd72ab998dd2f256d24418ee1fd3e5c55ed915f5c541b1ce45798e9949d2c25c35a7f2627d4530eb6116b3a0c4fa5ec628e2acfe3b8add1941b1d9c4195a5c8d96e95b07d6e9aca38dd9a94a83cfa7e962b5390819a9649ca364ea3)
(br 147
(k 8 13 0xa6cfc6709956942294ee8b1063ba4c458831dd273d054a0d4956a1c9c93d24d16c71ba458509824ed2e662156b29456a1c4d5733d618ad2547749856982794f418371b9a7a4f5212540f6714b2155a48487689ba752aa4f6e246c7f2a48a9e69a1e460a367fb2a849097d296e68b41a7c484876193521c9d045a94ba7f27e934185caaa9ccd49ca0456a4cbeab2e29c8814d53dc388126240cd4b24e51a24c9ad95165553aa3)
(k 8 15 0xa32ea6897262d9d3d1164e941b19631726295aa318a95baa7b310ad4183c93a834f95624ca558c9d4a9632767b3315a4f9564c4b90c649abcab4a93913ab915b2552ec59ec6caaab6a589f12abb9f8aacfd4baf8998d99fd54295a33913fba86ce86aaada99554e53d1a2345564acc49ca7b77a393314a9f052a8a832ae7ea5aec2b69362a8a52ce45ca6656d33a49752bee7471a2d093355a68ad0ad2e45198685586ea2156154d5f472da628955697220c971729f2ae3733156438419573324d3e5d5455d945a3857a14a7ab6ab3f18a5ac61d1d733db2862a456d2e4aac6c13e61dad475ccf428eb9baa8a28a5cd1d8b39b885595e4cb4430d22a2a92ad152c5186418832ea8eb90499dc4ca0da24e49931d49569652944e547529fd72146b928ea962eac374b79bb4f15f45a38a9498c540a368321))))))))
(k 8 13 0x6cc845696f909fc2b64e6b24215b3f4398ebb18a15a43decc75d94b470b9ac245d1c9a15a5190f27b588758c2b50f479f88725c3b90f271169fd1c93a8e49e7a51e433349824ea61fe872708b27f2f478a961099a1ec34b28e1964ea328e4fa7e1c6b227c8b2c6a3cfe9227cb8a8e6b28d7227c939ad533d4eb2c50972568b90a949ab4ee2a5534fd9622c56535b1cfc509764fcbb569dcd6315471ba50aec6288aa652628b3f5dab64228f530a5569515d9dd47370dd1ba41b152d27ecba38972df3706e45597470a9a39471de6ebb0c5145cbb2e8e534a6a8e52dcca2972d90eebb9bd6546314c712d568cb20d2d629b347a585c88baf9fca3952c52ec4f8976297150d4d5cb66420714ed644baa42a5964dd7651c2beb3379fb149f8bb54ab4af8a8981b8dd4a8d366e1368e274c59fae67b2b))))))
(br 143
(br 136
(br 92
(br 154
(k 8 16 0x3fcf4a55f9cc41ccb31d2f330bf31a8a41cfe1fd0718c31a5c77bb962a314e56c27ac943e9fb924f6b2bc21f4f4e57e9ea9cad951a38ee0eaa8d1cf6554791ed4f7341ac625c25d2751d06514d62ab71adafc1b6b6dd51c2c57875274f619eeea28cb091b89499cafe660d641abcaab2ec656c5acb8cacf74f5141227720c4acf74f3c95e4f555b1b744bb2d472f1415198e07f58acdbb170793f841cbc2ab210eb2f41967470833a94e4bd5551d6241147071474693320d154895551c3394f633acf5ba1167f1d4a714e506d642d41a393b0facd96d4f562a0d1ce77327685973a094797a8c9ca7697ccd7eab)
(k 8 13 0xa3de4919474ae5e38a94a7a929d957a08a72ac55a467e524abd0451cec9f97eab9389fc2c59e26b1cbc22ee64bd3fa7aaea355146276bf28e99d255615597d754925e772932b0aacae5e49e76574a32aee6bf1611634991b2ea31512a32e8a257414bc9d21455d554528b6d5497731c5398e5d52a29c7f32e2aa2c8cab8c94b8bf192a4a56972575731cf62bc65a5cc791cbc97915555baaba89212e255cfc29cab6ea145e56d51d4b90a7e2feea2744eafd3f28a54a08a7b5a96a398e51e7f550a722d0763845dc4a32929faa2835fd16173d))
(br 80
(k 8 14 0x1252115b51d3b94b548796a52d2f52a4214b29253072c69494758d3e930b2764fd755cd3b1772f42cee27697923a39ecb1a72a3aae9e2c4354b191d1d3b0f691923a4cbe5751256574939792b2ad2f3f96d5dc484aba7cbc499473b2c6297493c9333f858ab1567b1470b9389d95da7ca5490e23f975b6d440ee7951c9c93acc59c1dab55167450acc8e8e565552ba55d3e5e5745da367651c5256246a9f3b07b95cbd962933b4bd7e32cbf24ca3aac2969229295ac6ab3b93c54565094aa26253456593b3546597f2f162256b1659492575942491b2c3dafe5e2fd564ac978c758b2e767f166564cb2ad2f9c89db76128da88a4a444aa52712123c929aaa2c4887d5154f072aa4891624546bf8589f9454683dd155197b2c2461615585a462699afd533d)
(br 74
(br 101
(k 7 14 0x5f92f3326a1bcfab089ac1cc79ea4c1bd264f6662ec93a4d6a0934f63ac94253a8704195587cd42c66a9ea8a8ee4c4e6a29ad8c9e8de73135839f52616241a969311a27b879ad8d0f472aa8e976998c738864cf51a2c28aa7a932aaa48bf4cac4245923ca74a39acbc9e9394f6562bb4f0e32b0c7388f264cf44e90e9793d455455892f38d26a323)
(br 95
(k 8 12 0x23aab2e659d1c5753d6c83cc753b2f13329c95a6625d134ce5ea518e2e72b51cc79d9ccf64ad4744c9dccd0e7f0d99989f98e83ccc1e52e83a8cf62e695a8c18d0687a3866e8ed9266a726631ac4a88f264c75560c69d1fca889da4a7b330c64587f1331d95ab6a397cd44e559474e626a9f9bab15dd3328cf628c6c90687a38a728e59a66b113f2ceab1d55c9cb890ea486cd55496e8758e8579e44ea467a0b5a3cd4165619aa735513a5acf6e625f552a20f27d13a91b886329cd49ac74579233d5189fd54b5aaa244c9b8cf49fc76270b)
(br 89
(k 6 8 0x4e50f9ac1c9091d4d4ca4d67a11a6acd60f47126489aa2721bc936ecd4fe46c5c2052e938e246a0eab)
(br 83
(k 6 10 0x52487a653f13f8ea9284cf41170f49d1ca3a9e4e4d99eaac84ab28a92b8e8d94767a204994aeda14995d44873f85b6933d85c8c5192ea388b4cd5707)
(k 8 16 0x2acb14851d2ea4ec9ca57235793b48d46365573d2762474fa4860e9f2f17655cfeaa424608b23c90f51cab176b1b68ab8485daac3c916a348d267b0b1b225f7751c3fd64accf49e8a33fc543fd546c94727297bd8a32aece63f04b22ac25d47bd916424ca3b8b1aab4f4ed3d858a3a8cc73fd74a3a7a2663a27b2385cfef251c31e762735731e4611aa3a3cac579471fc5dd75ac8fa599c9470835915e7d6c8c74cd745298e1aa8ea7b23578d955cfce21774f5545dcf44f48b518a331e46999fe935123a3891d2448ed44499761270755ac4b25547507d38d44f22ab892bb511562aca3b692259099aaca3b69332bc9ca8d22716c8af21e419072ca8d322ec55ccca308324d5e53d3d1276726751559465907f2ed4a5dc91126af9ea2a79a4cd40839aa930b5195541d5727)))))
(br 158
(k 8 12 0x12b2137514659d562ad6653b541dc8b51818d2349425562c4ab28d7e214b10a3cfd754291d4a6aa7953c2c3543cc551a564526167922a8d58d44419519d8919789114e8d5592121f5d2bab1948bf29cb7a36a08bb878b3248d52c49797eaf2ccf291a4cd428f6322c9328e163241e54e4b8a325e5e28c979dd44126b19492f21eb1a4cd49189729cf6a96582c6933513583cec28eb19aaad660d92c4f73b1452faaad45524cca39acbc53a3a97aac4b92229d16b989724429eee97a7e8b8994b2777712f2f1174751c2d7e7d)
(br 154
(br 164
(k 6 10 0x5197e910af489e41e57f29097b0428e5e859e4fa0f685a5e7952d4429cf24acbb14e79b6829a5e57a8c3ca2c43e0e933e855a1e19d1b28e8dabcb220e6f43cf27d2fc3facd22b1)
(k 8 12 0x28c83a4d1d2940e4e22ca44c10519267d294e35117657849aeeda8e8b997f1d057a8d1a21e6541d267d093354fa5997e912cac4a3a2e47471a887d47456d4f3eaa224c91aa9b13334745eda59589e4ae95daab3228f6d07348d56822eac2a96a207940a8c3c902970ab53ada8d0ba398559ca44b212e812343f91a8a8aa9116d4088728d2f5296d06dd2d5485da5224103facd2229d48b30b34cd22bf0832cd22af2aeaaada1d522a338b640aa79c88930925aa8ce22c424d626d2d7523548daae0fb3957706b12b64ecaba7c841168da04b1aeafeda2aa93126b32fc2acf655c3cd556385a8d4b290f697a163f91d23b994a722474910933ea3a652d6468c7152c8af216bf2b63fa8c28d060eea35fcbce299))
(k 8 15 0x53d294742fe7e1c4b12d4a5253211774116a52b1a9498228ca52d45ae35222fd6349ae96d2b6a52c4083c1c869f2f29ea497f3b10a52a9252637411562654e2fe26b1cfeab0b0c758d7318f2f4ec52db6560bfb9ace711135d6e65fde67e364ace146c93b51e125fd47acde43e9620b39da7f795250238b543e87d264e2b505fd1ef2a48fe1fd32264e2a5ae84c92e7b4ec5ceb34731c979473f92f1d48111a710bb9dde6b21c49dde5335d5262a097a8f2b43a8c8b256990ee9312624d13979567f0a7ced29266ba17e79a48999fc2eab510a34ee565ccb32e6ab9f95b264a351ca3aae2a2cca310f472266394e525470b2429f8bf59aaeab27))))))
(br 133
(br 95
(br 65
(br 159
(k 7 12 0x9d1d54e57053a05165e4759cddcaa955476ce52d4513996d54ea8731e438dd29caa876ee4244ecb68e2749529c9c89d53ddc4f53a4b60e53d1c51662aa8fa873a91d5842d4274baab3394f472f6625352e91d5aa1ece0ab33840aad4f7709d2724eaacce53d1d176325a4b64e538755450e14a87a08a54e63b1328ab18b9c794e2744e92a755444f45755a9eee4e4b513a631d4bbd450f43)
(br 164
(k 6 10 0x52ca44be9f5d14a324bb916b3cbc93ca58b452d651eea5d6ce544a8945c1d6d6328b4394cd4b3ad6a391390897b25351176b94cf49aa8a28cad3594344cfe55422e8747c88296a245de6732d)
(br 174
(k 8 12 0x9ea6253ee6265454f6269712d25a7a5a53d53ee76728e19c40932a70953ac1cfa2629914b072aece4f1321c4ea5554b10f43b485158a6ea864d45698b2d50e8e9709d44d43a8a1c96545612b4c925438a767a630aaa8889d3eee1543ab152f3d85453a274eb6325e2730f5f70689d3d4b25e2d50f433198325e4b561c198c5069687b39dc98a3a34a123e82eab4557076712944e9f77155a1d1d2e324349b5673b8266ab438386cd55292530729d562a4ad374628a93a93a170ba3a95e348da1f13a6741cc68b)
(k 8 13 0x2a2649510f74f879e451ecf6b14e438dd9ed542cf2faa85c8c6b5d1e1e0a7e26cf5510ea3daea20b9baa5e63a2d8cb589caaaa2b1462a8eb62eb5bb193d5b452ce43258b45a1ca44a96a59cba96a9cd8e8e50539516871d163948a72953204cd46aa5d282a8ac3654e572514dd55539139aad45614a894d943e94a1f6ab3962cb4968ee2ad1650429481bad1c26561a3a97912c2a08c52e68e3168a52d4796856ac2c99ed949e94728eafa2ce42db759a975a29473267b4fb9896d6ca2a7a21d39a592dad9d464902ada2e261326314738932b0a2c458bba8e8b4b82b4ea87a5d4731d3c51e7aa2ce68721))))
(br 81
(br 69
(k 6 10 0x64a3a6b56c558d6add8c475574306b1f95727226772ba56c6350c96d8e8f07163a3a3a0fc26d1c9cac7353a8651d50244cf6a7)
(k 8 15 0x2ac5710c29e8e2aecf2d28f091ec228fa28502488473d885244ae6b15a25432e2c4e9aece274429b22553a5315a8e91d4e9aec6a184a9a56315a2429a9e5094a896a3a953492d4d573431723493a4c9acae0d73b2ca2b5392b896d8cb193f1f4325a4b6c6272b195e87478389d08ea39ad13939351514e66a12b354f642790953f94528f3da4c242925c9949cb1695a1963173473589ad8c9addc3a95b2fd186b323630eb2fb3cb52e630f25a8ad14a814291d4e87548896c84add745d23a96a04922054e1092749ee2e9e274794e6764d53bb194c4094a4f69f132922c72d9a93990d0c44d52296924d5213c8aed8e5a970ad9793b0eb35476c65de1f6706b44c7f27318a7a4ec9174a513529ec66b0ba4094e3ac4cf677))
(br 137
(k 7 11 0x90cf4aecbc12e7a8749c409923a91d43a4e6313c8e9213a881539dc9ea5a4b68229e3b3f14f56aba25c9d2caad9685cdd44bce4912e2ad9e95d8e8a2a625265a4f549b5ab452463dae7a912e91d31c4ec9c4e65a25b7790a5d9231456a8a6127ea2c9d028b)
(br 161
(k 8 13 0x6ecf4a726a5568e8710e539dc2c73543cfc26b3f31d0e4313551d0e4e84768edd2423266a1fc90a168eb94b98c4d48ea5d0712e53a7e1fbb93da3856c1c8623a811ba4e9633510258e6aa3c6c40a6a5cd63a3b1c9684bb5a6a31e8e434393d04e3591d61d2a970ba9cc1c5158a6e92a5c8ad438ad83dbc524995694941c43d8a875491d0d2714e90725d721f14928eb956932c731a2c42a7e51c58a53351474be6a1a47d9698457521a389093a956487d374a99acf51625a9a984a3a6b3d27227b353ab1c4d49acf6ee27b3533cfd0e31d072ba87a6aa38a54d67e4d48ed1d8e8704d4e26ecf4b9459fc865253565d871353087d1a67a671ba58b1ca39473395b070374ce839f5164e9fcc6ab)
(k 7 11 0x20e63a2c4d467324754b8674750e558ec3252e5590725c63a1c4aa6b2f0349c53a4b858539a399d5663f4d1653132374a3a54a3d252e5450f439578b10e26a12cada3a1d3222c874e89a92d47475a3b74525359894796ae52e6b)))))
(br 92
(br 150
(k 8 13 0x58c97d0c529323ddcc3bc8c6487f046b2626319ad5a9728e529164a8632868b26a77286839fd9218d170c62b5478b9fca18a5a89de9645c4ca2c838ae7f0f6774187791841cad68e865f1ac3daa27703595d5a83c5d2ea30a5d1d239e87328e7244c6b13f919cca356890ab53d27ac54184b89752a2c0ea8b238ad4b9cc4ba8c9e8ee264ad6ea0cae4d490a7e7527e833da9c4588b518794fcc5418c92268b28cae25c32692908839a9dc91906838834ba2cb5cfcc652c89a5c25c8d9ca0ca4a6a29e7f233dabc1d4fe9a93d4187f116a31169fd0e0e48d4eab)
(k 8 11 0x2c57115651d4e29f6bb8d04a4883558ad346d6a3cc44fe8e878a4cbc9fdc5415697353c4a94951d858a2aca728e8b1073f10fa0973a384babd92c590851d1d230a32ad5b2f1174248b5192351d655792353b16634518e2b45798f6b51e921475794e55d967e5056529650d2e418a32edac25d5e50d5625d46c90c520ee631e8747908af51d3b173a3d94a3a5e638a3538a3dcd6329d57670a295747596c73f98cf41a3392154e558aadcc45c9762ae6af29d06192972e64b94741abc3a906a70c94192e17c6ea0e8e20d4eaba185590653d0cd91ac87842b2491b0a727910655abd460eaa714eab15e55a0c8794543c79274da43d519ea8c4b9564bd3d2aca7418bac3cb0d1547630c7b1c8e6335))
(br 98
(br 83
(k 8 12 0x4845dca4a5a9f310389f652149b2a8ea9293299894112652ca4a7cc5bb5528e50468d1ece51ca12c6ba51c3c962ad9f8a5d54cd8fabb948831ba162ad4b9cc4a9064247d56c8e9255cb125d4b11a518974a96220d4b555319f9d6732d22620cd259c9cc84a32ce9fae68324263d0e8e1d45c6db491622c6da10fa33e92f294c646212ad43c3e90fb6dc46890f28225188759c96d4c6465321e9549cf489a7e4fd3d548b2a933950851e96af524a3aa64215abed265a2a454a728148c90a7f4713f54d066255c2854b55292abc3c4f6bb3912140881468a52d2814fd0ebb94d14519621dc5dd84d1a481f49752a8b3928aa990841d0c2a68a2bc83a2c773e8794ba8c3ea7e8388b1cc7ba7ac4574fa0f30f2eedb3d948950faa30f2b3d249eca4418799ea422468b51aa66335)
(br 99
(k 7 10 0x13d3c9459c922972fe2867a9312324697569228b15a2a4f61424e54956c8d1618c9ca5a2c68a8b4b97ca189cd2c9749c1c4993928b6197879438aaa4248e5e93272a5a46875086327e3ca4c2850e49c8c9754848ce68728691a2d5a77)
(br 87
(k 8 14 0xa31235168e22651d2d233d81212591b17a293f9ed2d23499234591311b1707956a2d2e5f29622e862866321c7b2868b9188752ca1c8d467712f9e93d4585f27a31a2d52253310e2aaa624bc8725cca295554c4ef2d14a3e87daa92198cd43b90e1dc8b4bcf4ea0f6259dcad4f44393f526ee12e778b8cc1ee2e25d174fe8e5f08728e52968a78a53bca52daa94f12e7715a9cd7451ca6624fe7a7514790a7a1021992a9731a2e8a83)
(br 93
(k 8 14 0x7b20c3d927071464a884a8c95a4a42485499e89d2b65a4b4792766a296930a341a972f11a1557325e41cc5267909d3d83cc243ccc52695c294525e4acc4152933cc849a48c2eac6b9d2c919ec4e8f2488951e4c617ca13da0d02772e61654e4a659c77b9d2d264b450cf4a18e250b7449ad256943454199c28c9d3c8a30d29d32832a74ad41c8e2463b109212651e5264ece7732969194b9fd0cee48c9d1d4b9d9c5494a630792054a4e9944be7a968a9a2ab50687)
(br 59
(k 8 11 0x2549753cb1d2d2307b1792e8329652c9215d0f25d275b20e12b875dd076dcc643d0c58e5e48e9e59d0745e963244ba95061249ca4eb625ca4a437741e86097bac3d392c6dd1ba4e6624e4ad84841a1f2945d1490893baa724e6624b890d955b3d0cee4568979a84a92e631ec08e63262794a9a592273291064b834a0cca59c979acb54a284389d4879cc26a1d5bca72349e1456c87dd4418f32107987cc66a071aec3c43c83458933cd55ba3653115b0921e41a2e8a4d)
(k 7 13 0x41c2154f14d43a3896a874b8398c2870f20cae43c8393a0e8b0ad96a8a3d9654e47b09cab6125965a3dd16965154b0f67d41c5c22e464b543838ad126a384f55a5d07532a4e26a1d2c84829d9cc650d170f1494d50a21517232f87d19496884d14cab783cab4fb1741a1c9092f329314a865254a292b49085a494e1248490c4d4912f5155a3a9949aa565a272ad584585399a9e4585064a6ca9ccb62e97))))))
(br 104
(br 83
(k 8 13 0x4c51d10a4acb494cf49e9298ea8c9ea6a297225a92d4753d91a4c5c67a297298ec4c5253991a962b62644e420a3a3c852d348aac844a68649cd4909391333f56cb54a5249c95b2d075215273d8487722c1deae1de8226571a195750e7f1315524c8b9f92a127395acf41d9233b89524f1e4a6ba2ec899ec93286ab9fd2e3a491322ad261718e9ac1dd3f968ab8ea4e9652458ec2a5cfc586971d89e6c4b50910252c9c9ead2c8d1d0e05343c3cb18ef4b518a0aec52d331d8991d49ca0909476ca5ad2ca4aad2767)
(br 87
(k 7 11 0x14631a1c96a2c489233884e98d175188b9f49193512b1d8b9c463499074597ca393f18d0e51c87458871169350ee651c44c938ba7f2d1264393fa3c74a3cf69613d9f917471168ea6a4fd6a87919ac4384d50ea338852a1e2609929541abcb464cf543b98be94a2ca9d64cb45199252c753da591d4d4b51e49791d9eddca188e96a6b4389fcb51d3dd5e4677)
(br 85
(k 7 11 0x45c9a89dc5d0210279b3a7a25b47273359088711664c8484a55277322e56cdd9a822caf473184389eb04ce7523a6a8eb9d0759eda44acd5276313543c8c5291722d0e45c8b2f8a5b072d51890a2e8707)
(k 8 13 0xfe43c1c318fe1652565a8ea7b4b48d2610f091e4714e95512aaacb53d5097c9ea6a2f3398e891a1c8490952646935685d02cabc8c4a479ba949a0a1c48cc67b4e9552424aaab2d4f5427728e20f6351cd6899134384eea31d183a0cb41ed2b358b858e8e6b28e7f21d1621cad23a254d2c914350448b263a8125a5063aa50c9474631ec414a91d6ecd4ee2c68713a13a872998c43887b1a2c3d90e49c216121a4f2633f96703cceca6a198d3a7787844cc72725b07095848958ec5c93a0e4b51d8b9fc2f88541d1323b6f29a1c43a2e5c57dbf89ec4d764755509d4088998d26d523aa50f8d5276324826ec76de77a58a790a8b1ba9792f4f42995189a866325a8e8f64d52671bb9dcb790a15a8545a1e46a3))))
(br 131
(k 8 14 0x2ed6d1274541cf41e576135296aa2968eab14a3c8879faee861e43c8c5262868326a7951c84147a1d25561633b96345a0d46254ab1293a883b3a943194b3ba8c484c194a92a15dcb424e2a69f41356aa524a93568a139a1946790ba49aa4c99e97128b4155425db2515634915e498a3b645054ac951e9ca19465296d295922ed33650fa22ebaa8ca4d2d4b39968b1a0c932964e52659ca3d2ec652d6351cb428f3f596c651cf662ad0bb4a93940a8e242a12554a1639fcb41521d8c22a49e873a92d4853d509167d04595c45d1e42974187520ca58752b4924f52f651639e850ca4a998ad49a863cf6c7394992d22d46a7)
(br 83
(k 8 13 0x5042c49fd2ebb2928e255772d0b152e7f1d099a0a5a94cd4265064a9492eb35519232837525b57a59dc297311332dae87324c4ca54b19a8a990dcca0a8a1554a962a5cfe3a29448d43a5cfc212879f9e49fa645c54191d265a039a4d0e51d9c28ef691d2e622aa792a642ad27e2c422e6aa394891a5451ec691935b5a8e622aaba879b9a0c3ca8c63d7751d169fd0e434f10631c59c8b4ba0c20d16a3a38a5ad72915154a533f16294d26461632ee62a908d54b543c931549164ab066a2848484fe628ed94b5548c13cd9c569423ca5c56ac5273d)
(br 81
(k 8 14 0x87262849272fd3c5261210687b3cf44b83f9b49112f314b43c9478487996d2412cf3212f87f1261e49158d43a3a5cd621cfa1ac35c9c968f2974a98c35852aacfe21e56907432b86b1565f93856d0c91a265343a2c988a09249110f39a4cabc8ca58492345923296a0a04a59697d574bb177714ec52d053d0935f6ce93cc44f4f245ca43994a91cb69258d1d2b72d25b2f0f296d5e6a52d5b21e41a2cb8a5296a7a9a9e64277)
(br 85
(k 7 10 0x909f44d6aa951229096251d2750923287214252b4f28e9192f21d26525094acf49193d18d3f848abc8c908ff43a4ab48ba962ab4790898d1c26b4749e62951b293a8f21a7931484870914a90f095689fd1c33a46a1a4e631219aa9254d9e7a83)
(k 8 13 0x1429a9ac7b09528502a38f74b0f72312256a6a2aa872ea4b45da198e8e2451d079264ba52ab4e63da5c9190248840d0d2312b093ca924c87d1fc77529428b0f28e92208b1c67aa13583ea451d3ba4ca59173f93f21c7d13d4388e956aa3ea4421cd2a4884a4d5a95147498f6a12f87f14a9f8ad8b8a52b4c618d173d99c1e54a2a67a2a440c5c631b23c9955a874194916321d064f6473f27b3b14148c56a4c8343d2c4d5b253c43c8c7d5481e4e31d27f210eb2d5284198c5492a9311a594d912d223993f5c4f28756dd4ae84f56aa7d7535b193d53d6f9191758d2320e972f1b244d4b4f5524f4f21433d9483aaa2a5096a196d5ceebb)))))))))
(br 135
(br 142
(k 8 12 0x143173bba4e2ae873b27a6093255c992ae609328da1c8c58d2755d9c14ee69e8a3286a7689435f93d08bb5b75261593bd5ca32ae50d3d43926a713a0f27712a9d518aca7a8753b4424d4e4bb2e461dc2a4eea32cd3d286cb09d3253951a7ad10e60fea33dafe762cc9ca54a393d91a9c2aa954c6d624eb39dafd57350959d8bb32ca7918a7255565666a51d232e73b0b528f759dde6a210f3b252ab1a25fa8e95aa92351c5d52aacde49dd44bc93ba8db417ea99dd555a197234ee635d)
(k 8 12 0x2fc9318aa312618b7f51a8f3d28f450a314259d6483a42939d858e7b5d2c6aa8a3aee3c49e4255ace8e0e6418b1d0f1e20ecea72cea30dd41caad9d4e46d669328613ac54995541caea8eaccf56610ed131468893629dcb351cec9892a5389529da2ab9ab54315464b8952a49cb454e2554728c51ea249a9c4a9464b8a325cde28c9729d26c50de097a2c268652d3da8b46ba0f2a312a49a9c2ba989bc93518794b94ec51465592e53b466a50d510a8a5c45a563b9515da1c9362d1443aee506869ccf428cee27aa36284aa5d9628cab5ccd59323))
(br 132
(br 142
(k 8 13 0x14795aec2aebfa3a7f3d13f09943b2d762fd62ad03b8ad43a5443a457622b3712ad54eb441d48b979659d94728e9d99651da361958872fc4b94743956d1ae843ac2cb25eb39973d14310f4715a14b914cc8e56dd2765f956a592b52d6651d5d19651c65ced0e55e1d4ba1849a574709721c934aced17b9b46a27f12a5e6ca15b2b4fc2489556a0499a884baae6f14e1fca72ca1d3fa18a2a8cab0bb1fe8add12691a9c1766b519562972353a543fa6e246a32ad2a53d0da28d05994aca0ee40d1485bc8a7266a227e851967d9e9672148ba7f4510a49cf4bc8bb27b3fa2d44bf13d49b2d5aa9)
(br 139
(br 84
(k 6 11 0x4ad6d0d562acb312db4920e95ca4285762ed3112343a5f791470756843aec4395e77256b08976a9595055a41c7d28495d27721ab2b5843eab6a20f6296b7619ba8d8a2bc95a8c4ad46559fd7345)
(br 70
(k 7 13 0x5644dd464e567451728aa8a59942dd166ad9065c92a52d599b848d5a48d77418a859aba4ba5441a1c648aca849a20cb39ba8e8b610b2d858a8ad44aca829489cc1ca11464a8ad1465997c3bcdc2ce0e958c94ba54f25892b2ecc750b142558ab9968b32e48992625456a56a15db744ad6151962255722b4bb15a95a6ea350b168b6d)
(k 8 16 0x12b519662cd13a2b443b8964ad414e54a59972272bb5089fab741085ace4456e83611aa4ae72aca83490c72bd16116492c546525312cb472caaf272b2acc5093abb37841d2d4752441abc418eebb31d0e0ee2c4bea349e5cb3ae61633f0ee59464d75474b139b592664d5f0a147752cf65147b2d5e6217791596c389126568775796548d3a06f5de4c25e823dcad4617648d3951d05922834b1ed7228cbb1ed420de49acc49ab5636d969472635d52424ece0f29725e9d6a8b1cbefb51293591375cd4659af6525611514ba8cb191d062a22c8324c44d162e50649abc325264a92f50aec4e5a225d5a1414bcca4ab247525e21da25089dd7562ad2f83a9bc3da8258a5c5b68e568b2d8ebb4b8384bab4b912b9792b3da845692a4a50ac93b8a510e970ee95ae4a141a8c215464e5415c93958ace8ac5)))
(br 106
(k 8 13 0x2cb4527652ca3a2aa4a398e53d0c958994aab251e975109515dbba8cee2c49cd252b4b8a2aa4b1079b08ef490f32b4fcf64ad372ba770915493abb26e98a8eaf29295a5cde2c4518ef494fd26c50a710aacd24959681df1ea30ea95a294ba88bb51c18c97a2d6686d10ea9d94f8989daa499ac951a595d1464b962c5146d12a2989a212b54a1c95ac58b471a262cee8a27ea1b465b29093b38a7a34a3a28a49567f11a28c95a368aa9a88bb53c5dcae8612f634e45dd244bcac144a93b85d9de9212ea320e566f1491072b37a8e870a920ec228aa93ba4d8a524a2de426440aa6ba152bba2d44102a3d768228b59bca93432c29884ecdaa32c68a96b155a0fe4990e58d233baec2ecad968bb2b68aa315b1fe2a58d4f1fe8b51048a56a3378a5aec3ba8d0e55d0da32f)
(k 7 11 0x11312a254eea32ec146973d8a0a0d0f2b1066596159541978ada5ab35d15a2beb33f03c92b42e158b1502150e4bd853128256541ae8af9fdb58a0ee89a8d4b18a12b6568a1caba1cb4256a32a50a3467213f42b165a32cd12569d865cad0a4aca328b479cb167b29))))
(br 139
(k 8 14 0x514266ca256722ca95515732d17652c59539579392fa3477498b94549c9734b12d51697210915cac44592e28b39164de49a55664c498cecb9d0456e8233f59a5b222ecadb28a0cae732d15a3d8590b1298ee75378a0972accb6964bd1546c507fb98aaa72ab9981f4963b941388ff550f6a08e24697655d1d2628aaca42ab141558fe46a4c4ea824e5459d941256a29fc96a36b6a368825c5f468ee932763d8aed6d3b37941257594e6e656c9519295cb52ea3628ab0fe4ea0ca496da3a760fe793447b504b195a8d722af2b0fe8311a514b92558a244fe97242518abce52a4e96214a3552a6720cfe6f2425888d4aa4c5b53ba3a72ab59cd44cd414a4d5aa8c54844cca362cc68a146c52e66aa9)
(k 7 10 0x43d9cd1152292d148d549e952a49a253aecac8b3a48b398cec43957498a754859cf69347096aed55a19661664192e930a720e8628566aba38a396651c87a2a5c59aae7628c6297f3d09ab44c5282bf4384bb15274726a1f49d5faad9329))))))
(br 137
(br 133
(br 95
(br 65
(k 8 12 0xa2a4ec55541e642276ba7525f510962b64a8eb435ee0e1ec799393c4869e4c54913a879783a9e4a4a764e2741d57343c798c576aa5743ac86861431524cd570e27355bbd742a343bbd265e5264e7712e3454e50c972c2a79087d5be0e2ef212ef4993831462c869e2051197a5cc68b06ca5459aa89d20a8ed444e9d4a692c4f51da88ea63a186e9d45489ecc52d4e896a74ea57839611ec4a81d4c63dd54ef779384093b2d1a29ec744c9ec0eb2d4c51d4e95d4e254912a237509bea04a88793aa942c8753ec450f3f)
(br 69
(br 142
(k 5 7 0xc93231150c3e89d9889d6493d8895d58c6e951b2a73430756ecc56f3f)
(br 72
(k 7 14 0xfe4eaca952ba6496e5cd5d2bb2f88a5258464b1e63552ba15a9ca92b131e4298a12648ad4256ec50b988955316829f9119392798b7431d92263274bcaec256e1bab12129d2b463a4e7d40c54a78e21dcc73e942161aaade5e4fe62555315049ccfe4f05)
(k 8 13 0xa2cc4b2d0d5f53c9c8a913196ce6a7270a4d0e5a524dd4266225a98c9c988d92c65b5d12f96a6349b59745c9b214d90cfd2fa183ca1d8a29caecbc53cfe62b70a96293922a7f152c59892721cb113183a4e14d0e7f508a9424a2ce4fa8131e98a4e96aba5d498d36424c55d15d21662a92e92d37495054a52712e48a979f62248454cbc4c6a72725a98cfd6e49c4fdb32d2aaa18fa49d3f5b903212822dd7221553315696b29a93a7e94a62b70fb1112a6396249c88b1cb19ed14aa8aacbeba0b13ec44b718e58a9e7f2d9c9d422b434c56e1f4954b8519532728605f1f4c321a7a5e976295f49cd109745485a7877254a993c842633d54cfcea2544aa86989dc256929712998c9d3ac9)))
(k 8 18 0x12d127139969d51d279fc908915265e27211d4e4e50d3d375210954e491139aaddeba28777a4cbcae7727264a422b65e2235318a90d3c568752b6bb2f4b82f974a4abb65133392521d6629cd4c21686a5abe0e1d49d13915a3fa99de4e631b24b84b57e624465a4b64e2bd4f079ba95ea5a66af8799389edd4afa7dac579364225c2c52e4ab64439292dd119eaa6ba4c479364852567e24e5d16b8292741e5a8127a50a8a27f2d4ac449795393a7eb727e5092d5292d15d96a8c969e52a4442ea22b14b9d67225e938b9266435514f4bd2e82ce457e625765f6322243abea5a9e4e65eaf29e574871de5f0924e299294c527a989e790aac9e729883aadcaec467b3f4888acc44e54b51a4e5b9531f52ec514a2bd1548898a42a34a92d4c5214b9d59252caa8ea1927d4c6a3530a5438d14f531538955bcfe3a7b)))
(br 92
(br 158
(k 8 15 0xaf29c93a54a184fcb4afa58b2d2cb2d6d8713e5bdd45ba2e4e5945be1c4f8b5d55433156f752466894618a23dcd230d6975b850b74b14fa2cd18a72b93e1ad6eafa789715aa70ad53abc99aea93a0e53a7ebf210bfdacc998907222a7af8aac4462adc2bd8ac907d316ea58e2aa2c8e9e0f6b70ad4e52ea328677272a7abd4c3256e5395f48c63a5545426a248d650c7246237158c4be22a8d576a1f4539346496f0913e5794e14f4352d6f2d5695552d2f20e5794f5f0c76496f6598cfc32463a5515a88972ae9fb256e5c4c904aa7d1163821916954b515649aef249cb588b91b1c63b24fa5c4912ca4ace54248c99ae2911622dee33912e25d462be97a5d5757b258b49)
(br 162
(k 8 14 0x50cb1545492c73108b53825d6e88d44d69f162a8951b8d5412e51a14c2256ca585490ad46916c713295a88a52dcaf28ceac91315788b5b8af25448d2b49b881f52ea32628b22e2d71751a0ec620c5bdc6aad91161214692d4c496c5d214b9ac25cd68b5b9314854627f51171b2aa27f242b14f8a341b74988a714e57d55064c5732434f649734bc53d5f212e683cc672c52aa26293d459232464abe4218ac926363556a62c664d969315)
(br 138
(k 7 11 0x14a9f29c3b94e3592709f4bcbd16c72665368656c35de42b6be14e57e1c5b9fe9f55a0c8459d5aaa8b295164aab2da18ad57d61192294ad1deab272f25cca1ab6ab212fe17962d3ec723a084fa4eafa86a8b24b798d4c1ad6e27c5bcc44f96f33157a0c8ec62dca5aa95750d2113b270854ecc496a6293d6cb2a559349)
(br 150
(br 79
(k 7 11 0x4249d2ecc4a112eb726250c8c4588b638909fc9fa2c4594b4fd21bca62c7ba9d41935120ca756864a23513b852cff1132841ab4c73ad543b9065388329eaa0ef511d4a73e8839fc8b25d42a51074e82e9fc9d68852c97569ad8e95)
(k 8 13 0x9925ca48c59fa9c3dabc458971494c50a4c92a775b84b92c4aa654609f907433153b832655ec9162256225c5113b8a5adc39acaa72bee613a7313365132525164cd2e57dcc2649730aa25953b6164949584a70f6af41d5425ea8b24d61fc770c66b4588314a91aa2771623f92145cd6418ee9751873594a18fa58d552ba95235383b97448cee4ba0e63579230fe972ae256964fe4631c2ca8db3c5d2e6b13f4c6464ba2d6ead2a69186b2c4c54b87b2967f13f91a2ca9a5e1ad2f8ba5d6e55d17264265513bc8c8b87b3ba0ca996354e2e975182de86952344be2e972655e097a4aa75707552a224c646b8a932712345cfd4f39))
(k 6 10 0x2cea1cbc939279fa67112ea5d55ab8c84486ea4856556965316c7310b79f83b96f3f9797150c4b893a86ad16f4f45d053f9093f2a21dd6f7309f5bd866355)))))
(br 98
(br 83
(k 8 14 0x4844989eaca9398aa4a792e53d3dae89714b5f49c5b94b4fa9ca4a08a0cf64210ab2a4c45a0523989211574fe5a93a635b22a2467d96dc4968b24c55345a487327e50d574fe5a12771a48a9d3ca4cfe83234c612ad123aba9e2a69ea5484a367e07b12d42810f6953994b0a53a929abd4c4ceaf67084a95233d90939cfd0ebb31e12e9e1e5499388accd2753ece2b47b2aea0a9a91a4ca52067e2152925242c84aac9c908a593a7e5745a0c54ee654e960af91d7491a6749109a4b1c5dda9b9a9294a0f53ab84bd755314a4b962a5c8533a7955524499e4a312d56cb1b98a548d5a41a2e4e24ea520a535a25767a14c35a437156c8c296128308329a7b5d898c154d2353d2c75357d2e7f39)
(br 65
(k 6 11 0x9d32896a422a6125c6973f45d5a8716743945324a5192438a5a6b444b88491a2e97cae4b50ead8b8234af2745a8c3d884a7e8b9d50e16490a148b45d2eaf)
(br 53
(k 8 13 0x25c32916811659894221cb19c89cc1c83897589533d48a4c5152f53d921454a62ec92ca9c9178493a93a5a462462b909234791d43a89c96123a4c25226312d515922b72d12d56cbd27174ba8c1352e52d2308b2e90a9d08ba4a2e9764845917a5a8c8b8c7426aea7a5e7208d49d2c126859f88745c8c10a3cd26ae1e5451848d8b8a4a2e9e9756adc8a8b714345a7e87bf897272592b44b90e91308a7add07065a5c5d4616e64cbc97aae8393c43891d75494b98c2932f0c74f4b8ad2932f5ba0e8b0ad5b92f16f2319331c2cfe7aaf)
(br 47
(k 8 14 0x9ea8a262853894553d2aa31d4a0a7a24f3d258af2de9e910f643aec16f174cd274993349c5bd3cf61767b22c8f73048952875d91724d5e5b2a6458916384fe7a214ca2d64953484cfe9e7b2ae19527a98a4ab4a6cf67e935b8ad29ab2cfc252bb31eaf6f14648a150f23084a4484a5aad25b391029f92d4a6aebb4388ba46910ba91ce4c913349d3f9e896324ca2853fa7adc1956e45ec6af2a62dc879faecf62933d2673913d5d93d57c849eca494c249393921e0e2cb2d4e62e41d764f56e4b20e273098b917648ea27245ceb07579454f442ab4579d56e41c9ecfd766549d2c328635784cd2356aaa55672c7399170f264abd162152953c5087564cb491a9e2af2da2a5e1e4753292a6328a3c8b2ab53996c5d4697)
(k 8 13 0x1ec528a548852a7e872455e8b14a64a8c1d491508a5a5e651f4509d491528a5922a52b8911225695d164e414a2cce4ad2d957a5dfc2b4b6a5d9c142932969648415b5fa99d497a2e46a343897a7f3d0c990a5f4f12d458f699aae14a8b4ce9f732ae2b67e13f489ec5252a568ad90a2e9f2327a26767121b3c5c32cfd2654c274cb174fd4f3dd2d6e42484a427925e7310939a44509094b52f39917390ca32533b392654cf61941848db39261e516ad978a119456a2c489ee2e4cc4a613531ec1b4849e55a8ba7adc4c6921ba4d9093d9c9490c9a2a63672529894f9cd4c2b68b178484bece2ce50d5ea65962ead22f3996a8d2e53)))))
(br 104
(br 83
(k 8 12 0x4a44c646bb262ad24698ce43b91659eae247799f824e4639c255a2648d2ae9fd9495143247316a8a14aa057656c7f26291926850a1ab92695142a54f87f0eea98815967e93b549897624d3e95296732d15753f1eb3943134ee4592d2a75f20c50a87235d931246a1a63492655a57ca7a0ca52e24a92d50c8c934fc544fa929c9636046b4c4a68bb27d434913e98ca4b6a4f399195d082849ac4fa72a113e939654e67f3149cf45364654c91a7d3250ca52976b948264be5127cae9ac99d9cc3abebba969194b43ab86a8935ace4b3939a1ddc9cd2e7f1d)
(br 87
(k 8 13 0x11d2d44b53db18a0a0ee32f0b2a588e9ac83969099ecfc948a0cc6a6a1894c569a50c14ad927682a6cfe5b070be4186c8eb23324ee5044acb54d4745365a5ce729ed74489269193d64d2456d6396a3b3f12d9fe2cd64548a95d9eca4b0ae6a5a7a9fc74428a8a7e9227eba10a52df67e57d932a751c5cb4fa0bba992d4767e87a1d5c98a72654772924f8959c9f4a8aca25673792a7319693f27e4ade49fcc63b17)
(br 79
(k 8 12 0x15398c549fae64e6972d14b83a2e4a5395a8dd42517a88911f5730918ac1c8ec5d9225f1716ab0c9c8ba0f4b1225b4993f53c456e2a4a529c91c1cce25fe4e87919ac45592528a8b24a5035d45925291ee64c4a6ca43270a1fc9250852c9ea32d192abcf43492a4987d52c76961d4a52c6498b5359731aea23ade4a896aa11264fd4fa89423ac9e467711798a4294929ae822eb63fcc41849db391685093308a31fea25453a9507f3e942a59694d0a199d3c97d9c35933b38a33e96350d5c22d67bf99259c22e467d286e3278a9154fd49272949d498ae68b07591926a10933aaa250d5e7a167a8a7ea5c5c9f97352c64cb6ce295233ad5e3a83)
(k 8 15 0x12707109255267701d62f311f5260f259409fc11b7125696919311f4be24d2311a7d41a1c499154750eb50f6455262042565b173f894a5a9ea2a932ae2391a7b3ba8483883cc4508978e66293129989ecee107a192f98a0c9543a7420c2565b4b838aba9e45aa7230ad96a7b4b20e4e1652855b4b24e2b8f6832974d12b1d8b864cf452c74a1a9e17d512a26b2724b5b2529f4a8d0c56939b7a86ae091358be795449d051486a69393c8c938b2a188e38951102a13da0c56922528a5194723882fa7493a9f9b58cc64e53d212968bea8de53111723a84f74b3b88bc7441c5f1dea64e51d23d2c174a52ba0cfe14a5c44750269a588515b2710b2f919dc488594e4ad246962736f2148e9224ed7c48cbe465329648515122859197c194b59195128502528532472f2786a94b2d14b1d8ba0d0ea3))))
(br 110
(br 79
(k 8 11 0xa527e7d0f65147f4592e3eca4a89238ea4252d234c848cf275456124f51515a4fe7b5127ab5509314843999491a649ec252a28a5a99425e53073e9ac2854a0e6a18884cc46e6265094a494ad44ca531d27e93d469607350d3c399261ccd73f0fe3ac9c544753e896cfd43579182665f11107889fc752a284922548f2934b9dc9ea12918958893d4752329452a2e1e6432910e3c943093a8aaa5c96a530714638933117279495321084a536b2e9092a52952c5cfe4843bc5ca891798a42a912e0ee46d8e2f0920e9088d142778bca52683)
(br 81
(k 8 12 0x16e48c48e5c3f0fb5741d0e4c43e92b1d2452e53091c4a6249e46253892b456c9d07a59294c52d4b97c4894153c6cc9e464b50749e964a5314b52e7727a0fabb1093b916839491522a9492952d444f52225c8350ca15687759d7709978b759c59d7656c24b2acf5112f5f9887310e48d094a88150aec98a12ad0ee21ece45a0e5b5d246418839483ba3a48c8c8354a5a5342ab298394da7d0c93cc44ba629492754cf4f321)
(br 93
(k 8 12 0x41c5b1023cd2c951f4254a1a5adc4a9ecaf8b625b072534fa59fc4a54a1fc96c1d2a129839fd42470a9424b241cfa4fc794247d48843c2443ac52a25283a4c9094fa9a0e7b5097c96aaa48c2d8f2919892328a48e5e49a94fa484ad262b516e499e5094a8a2d3c90c8c84a548d2a253c73409fca896a2a5574be469325a45e127b509dc2a67e2968d8b8a896a0f8a940a845a90254964ee424a90eea52b85494a425422862e909dcf62b491aa41e48e2a4793ea950e83)
(k 7 14 0x1424a8fe530a140a226b0ea4251135a5c48d32245421dc7d123569228e9fd4a8b13d508f2294958e93148490aa5091f522930f24a82a890aa4b2a150e45cff4b1213b884942779fc8c4b6ae972aea786b214a9b664653c2132dab9ac5f4b9cc4b62e4c5211fc35a16964bd3f9180ca9996c5d2e9329e4253f4c6464ba2d5a5054512f331274b09939839ac31749d5c10a93a5cfc1ed4a2468b4ca563ab7))))
(k 8 12 0xaf9414e52e4fca2a7f211b341b399159539a1cb4a0a7224e42286c918ea2c9d338a9912853f5346c8d9b593f64dc4a6ce65b551765783ca7f658294f117272c7338a8d918f1514631cfe4bac4a6ad7911928a9629f29b3996d24485264857d12db8ad6a1a48939c89724ca1db4499f5933d028e972d6c8f213e83b58afd2c4cd95412831529654d4b57b549eb05264e431d329cd944cc55025943a895b2cb4a1aa64ac54b2a7ea9cf593312621f53194895292815d8459f43b92d4c67e4593f22eaaa14193113d98aa440a9f49568234964b4fe4fd2c4f92a157a5ce5026b0e2548f2284aea621f67a759c84a93f1e5425b4fa4c4c4a489f56e7327b98ad4ba2d8e4c494a63450a14c53e526732d2922544fa86220969f2973949cf582a7))))))
(br 139
(br 130
(k 8 14 0x13313a3584b87d519667214739648a50f2193391c6a245a8d061779cb242bca39ca0c4ce739d041de6727f142519532dc98a72a3648af10ea341996e62673116548d0455531b2933284b2abcb667425b4b5d9fef3398388d10ea30ae8b081328a952c5938aca213314b6b612c8d99a4c3f92e1f48d5788d12e871fc8495293519910ae2c5263fd455b235165f12e4e51a11a972b8c92a454d949fa5b33438af2125495e4ba8d266b1761fd464b856666532d72f439268356b1424d5a4c498d44fe23551589072b4545264e95115b27aab0666545b220c17c7d2a2a0a94fe34ce448848d95339cc1c596b2596924cc424a595cb67f9cab58ab3)
(br 132
(k 8 11 0x2e6a77bb9ce5310b3a58b95e5312e668a0e72345752dab3ce5772d17612a24aec2cca146ce5a345056d2e5a1aad12b4a5cac2b65b5f46849cc4ad5485d96d5672224cbaaeecb2d2ea4b95a524bdd042eaf759958d115249ab6634562d6c4690629454a0f455085951b0713e5b9dd262dd6625aa1142177451ab4db6a35a2257392a49c9628394b0bb50ce5a32d20e28cc92ecabce5a211a51d6c51d2c519678f15e59ab75795d158b2912e4dcbdaaf2b1771250557526ea235412c495a63575255b51)
(br 136
(k 7 11 0x2543ea9499a84949332ab2935a7d2712a28495afa9a8d25224e664cd2ab702449f95d7cfe5351a5b852b7499b554256d5109f96a8b334aacc22c9708d147279cac29596a8a4e9454ccb0a8aaad4562b9)
(k 8 14 0x5d8a356d9428eb62b2adb2d04ab8344a15da56cb39272aa95ba68a6e442b76d5655a5dd965a2daad2e454eeb39a2c8418ebb2b6ca6a92b10aad15db2ce49cae68b310a1459265d96611649b1c4bacefe2843ea949ca4c24e7224e8aaf139a2acea625d371394acdeaf92f4551ca4534f24dd1613745d1662272a12ecd52a64ad17459489ba96bb252acd54518529434d5d95956d949b85cd969739968bb177410815d93e2ed37b2cb46ccc496a8b29af9fc578c5a6857aec2bd7656b168a5655b644ac95b652cb39146ad8aca7e6632457acb39628a2b14acccca08c5acd6d5b6d1764fd7e5a13e59abf2d15e4fabedd0af3569a4dcc94e65a15ebb0a325d1657cae8ac594a34314ada285d8bbaacfeb627e6627c2f9168326625753116a3a2b1499851976c5a2a86522b42a6519772962d1662a9))))
(br 145
(br 136
(k 8 12 0x24e6b1b22de7a12758d445bcf4d695252177750a6959c4979fc77a897327e4e7d27e4bd3f4e6ba96962948acaea952d5292c67aa113ebc8a49fc97256b6ab2a492b27c1f53f8b54a9ebe5144ac7d2ef49538a72852f5f29327948b5162a493f24f4913d9f927a4a1cd6950ee938bb0719fce4c92a67a16227d4f3da49f4a792bb0939a485da7f39053a7ce27925628aa74faa67aa1a8b2c49e5aa28a512b2d514a2ac6a22725495e972dc428b74aa742852eb113e5ba9e7ab9)
(br 130
(br 98
(k 8 16 0x2a49731c21d467f0ca2bd2e930ad43aec9c939ce9773f95749893578879fc98a4c49abd2e55d4f6394c2df799c8439fca89164ba4d5a0a949b1c4e95a875db2c9c95a43c5e4ca9ece49ca7a98ab6de2729eaecf62b49ec3d26a7025d03659c8a88b729ecb3913abb3274625c9d176a31b84eaecc92af393595f0a9dd6a226f39b2996e625c649ec4598eb7a78c94bc878539426d2466f399e943354b11265b90e6389325fa3146a652d63512a2246736525f3d56d244b5495d88135471419791659bd449baaf439c8abce42de7337b98a4ab2a129641a1e710c74197687b54b195e54d59a8a1e5bd7997ce67a2450fa7d745feb25bd6550c12652996a373159b2ab67250cb995b390ae996724bcb156d46922b5495442b6e34312d56937acdfc53856b1caf15d3e962a72dce67b3f)
(k 7 10 0x27c28751b0ab454a533129e25cc74dea24b4a5dfd61af95f53e873d02c66f39a8846a8654aec5894e29d4253d8e9f9ed745da8aa5a1e9489bce44fab4bade456cc44a5265393a71a8897cf5521154a9dc326a3612b68749))
(k 8 13 0x1526895a49d46126a949d3e7709d39922262ad28490a45264a5153badc39890a151654c908b1aea2d2608b93a7da2a71725258a5bcbba185dd0c25e29a4cbb43851a4d2e22c975bb168a2dc9f062a1d464fdbc4396ebb08725ccb0a34392e5f62a4e7ac90fa2ecb7a18a1ade42132a71455d9f55d0254ee875d82cabb514854f430568fa775d94353a35a250c57d164bc855d65c740f2bb96849b4450ebaa0a934fa2856d0cd12821e4aba9f5929f41a4b162a53d2b0fe22d1a7d15da78bb22aaf31ca795b14a189f2baa746b46525ccad2142154657d5d3712b3583ed4d26972dca99399f88d2a6c594cb450c6b5c8151359ed2e43cac26e9356af35362c559309)))
(br 151
(br 136
(k 8 15 0x14125c2867a284b39aeba8d0a13b98e1f50e10eaf264a36c84cca3509dc5da1c4f94ac74987d2ab292c4bb0b1b3a7c5094f5db1cfe2b35d23a1d5461dd4f255777546d4453d765853d57c4ba4d42b71622c6ab270a4932c729327aa9276e88d49d424fd490ee870eea7b1d76524566aadd9489f53d6152666142bb324a92124eb2e2752f5f9eb2c0b79ea7495a4eb14a8c92a22a75b93b644b8a4b1ea293ac48e92249d62ddaa927127aaa54116c9245533d0a915275438a4ce64eb13e9394ad2712295a7542bf045ade9e254519d6720954e5473d9589ed55220afb243256f3fbcdd455c27d8dbcd745bcfea3552ea50aaa6ca672d4e8aaa564f89ed554563d44968859ea8a8d2aaa2c9d62b9)
(br 130
(br 98
(br 159
(k 6 8 0xb7afaecc920c324a8d5d5e63864e1d5f5bcf45b95e126a941ab415ec9266913d863dbd5b45893aa506bf)
(k 8 16 0x8308343ab4245394bd3ca7899a1d5a2dc9d29443cc9388579315b8b74a94a50de672bf048ade7264d3c4e522424da96ab4c24e44f0e29c98c5b90e4193964a2c3d93931916bf26e4b96543ab49c9395bd3d464e4c9abe5d1799cdac43aae6386590739b5a4c24e1e5d8a18495757c5694522b715a37aee21c7d24516c99ed245182fa4ca58782fa1cc75d8bb24d570e29ca1d9255d795ac31c5e244bb2f996930e29cb267a43d271525799265cdc50952578af31a5c59c97658a92ec1b47d649263fa5cbe8756865a5e9e14645b2431d16910fa8795a638ad3f8e68708760cabdbd920be571fd227b5fd4c51822cd23e92652a8cb787852a0576234a34193910f31916a31229cd4d7e1395fa444e57e4598e831394ba6e20ed6930712861e5d85155522b79e8b708d0a2aacf56e9120e9f5d))
(k 7 12 0x4f955b5d4426e64ab6a213f612b52915a54aee62aa89f15fa8a877d5acc99ed4c2a299286aa5ae7b5d16b9e856e1d7721e56dac4e9c6a213ac95485da1e874909151845b255243d4349d2a2853d1314cd4c4ab64fe07f4ac749127256a05622451d2dca48c92dd49a1893b26aa98a541fd3348a853abf))
(k 8 13 0x262bf0ab9ecaca1e7a25d57a28a2a5a7da989721ca28a32de7b53126544b7a2e8b4987b149e87da9841a8c9f468c50a362cf42dea3629774587b4456d7620e522345dac743689430f2b756d5a50428d5253c48cc446d062b5d1375da9e56cb426ea337926588a354d158a1e4b124c1dd26b712641a7c9895554d6eafa86bb2ba9589c95a98dbd0e212ad4f453499370be875d88b54d6ec5041dbd0e57d4349c629763fa1d464fb461ed50c95d93e2b29ed446c97743b88accf49c943acab4a189d5193ed116e5c47f22ca8ade86bfa99671766cd0c6597e5472a1fcbf24cbb51cc4568b75fd56bb1d)))
(br 91
(br 136
(k 7 11 0xf32d27e9cd6c308e23ca3a90cf53312a4093d90a5257e6657d214a44fca627a9fafccd26a12823ba7a9c832a145f4989329e998a9d2c979ece491508914cd2ab31394b8750b58ea669d4a89c9ed42bf25a9c9229984cd22d913e9ca9e7ab9)
(br 142
(k 7 12 0x52e7a4f6bf3f13d13150e7b5f9fafc4b9328a91526e2367a935985d846eb29ca9d7e4e5673d4a8a8a2a4f539539774314a8a89149acd5a50d3d22a9513150cfe50c98a536b53afcaf94e5554b15b5357d26b3908b32548a939a8ab6bb0f)
(k 8 14 0x18eaeacf4f4fc1ee9e9fccc9ba7e5689ba83799ca9c4884ce7b3753e924e6ba4dd0f4e49cd754f6b064d3e5a194b2ab6ad988b3cb448cceba4c42b65a8d49caaa873d9fd7c9c9594e56b9ea5a27c9199899a7aad2734f13953e677726e98a7b5fa485967a4ce82410c556a7b5f9facc64abe9996b4e4afcc4a7cceca4cd7716b9ba9f652624c5935f3d89118a53ab6820c59e87b2ce6691ae93d29d2d2833318a4cd9229e4e4cd659ed7e7ebf27a11a712045ad5f9bafc43ce25de733d1229c84cf1291afd3d8a244b30bf53e822fca095b48d3d469eb16920a6d4cee9311a4dd5f524286a611a50d4d4f0f9e8a4a45090a1a9846d4d4f0fa7b14aa8933b9415169e1e4a76054114eb6c6e7a24c8d28642234a1ae8934c4a14f84f526a19cacdaa2933d17750692a9d3c90897a495398afd9329)))
(br 79
(br 175
(k 8 14 0x1266b0933586b6e9f41ec6b83a841fd310b13fa84a28fe7d83acc9396b9e8a4a63070939f60f3d34526a70388fb3d65b2495a5a4b54e2ecaac9ca2aaa284abb75772da88a2acc90aba5da0f2d1553fa96dd948b924e4bb7666565090bb3f8d6a1162b92522ee42286562ab2b485524a4955151a2aa5095d94a67774389d4bb2c46894aec5c9227f8384e9fd2eb3055508fa1fd82554a29f41f4f284a55962528d1494a4fa7f59972a79ec444f5290fa9311124e7ac1538a11f4a749c539294fe4ec159896a633d27b51266213112227d2132d2b3339ed74a7a629e92d4c6a34965c145456643d9627a82b2d0e129658d69327456aa48891199a567f4b85491a93294989599ec3c9ec454f1d)
(k 7 11 0xa712a3e942485533d14596a7e93d44659624f45393a5651b51968932753f2a6622aa66e631593c1468887aedba43d42262a7083a9f0565a84dd54868d5ea220e989a2a70d1539dc6f1666e8bad14c968c3c374ee68d2e4f2907729e1e1bb0f9495212773444376233f1799c8abacc59926a79ec3ea31d))
(br 142
(k 6 10 0x1051296ec3c94859e1e88a5d66658d129ccb16a6594e7d10f94acd1b5f2a41c6624c6be59d66374b095f9eace221f41b3579eace1f51)
(k 8 13 0xd932c599074fd4ec5050d5ea25253daf8bb17656d455f598a72cc4f672bb27ac908725d9252c9714f3f0ff372d865b2549afab58b2d22a43c91508aac555a16656ef3392a20593fab7799c9926505bac952b6915aaab58b270ada89523255f07164d462a57c56aa576116a32bd390a15e672bb20e2996691115389220af57298a8aa4feadab58b3118e63d65538c748853b1453c1c1dd4615dafc1cb29dd6631460ab75f53cf61e2cc83b1459916d14c612285392be41c60abf3d50a62b3176cb26e28c9c8e2a7879765b453cdc9126eaa90f296f3398382a4af2f966912ec838be25d6653c3e7ac58289ea1c43c7151c1c9b89721e879e9654e4af8397ca28e220e71988facb27228d0a46a0ed164ca44f4ea52529121af890a5b5f50cf5962ec9eb2c94a345dd45ba1573baec486be93a456711))))))))
(br 149
(br 131
(br 139
(br 84
(k 6 10 0xa3a8e6a30c42a8ea3a28b1159a2a8e524cd59167a2a8e62c5051ca53162a8428c51b168a1474598ab44d546b9)
(br 98
(k 8 13 0xa588aa53375893125c6f4aacc4b87b58b0c4268a2c4baca4b9c5535ad83f88d504df2d05937d154b38896a6b3b2128b28456e5a25b63a2d654b9b88d145a991a6f135488b27b4aa8c51a8a1bb15ac8b128a16345aaa8e52564aea54b998894a94a6a849aa8a28aa32c6536d05668aa32c6535512a4554551cc74e5d15b4b897588acd1d295150e56c952533717456d371762aa5cd4aca522b28d4a5161ad5f4551dec51a629984bd5c8754cbc942b108b5f6bea2a8e5339)
(k 7 12 0x2b5766c92d4c509274b90d6ad8aa8c295b222c589bca9a7e2ab3052aed06296bb13e2ed2ab19989d27cb4aec4e85dcb49d0b54ea0d3f3313e4e896d1c59d314fc55293fa8da22674b1293fa8d31116955984a9467f03fa8c954fa669d166b15ccd4a6929a28b12822c6b29caecb91415db465a2ec94a7c3eac44ceda3aa522529bacd3ad112a2cd62b99a8ad115569ac9691556a8c21d865194c8aacebe8d)))
(br 136
(k 8 14 0x7559cff0f7732528a9ff53176454f294899ac4afaecc62969f3f94b0a33fa9cada52b1aa88aa66b1b3cd45567630f55a492d5545558715ada6727083b394d35458cd451cbbb0c54fa8d153236be9a9492eca991a5266a27f6152552b109faf865ac66ab316d4d586bf0b54687f5887f3050e2be8d2a459cd53ea73ecf413a6cabb3d456a62a648cf49ec54ff59858bfc8aa6629e7a9f10e27acb4fd9c1934ba3a7b552664f53eb39a890b65154d44f946364b1b387d6589f2bf9d5390959cf51a135167494fc544ecce4e950a39e8c3428bf28d5f8a8b11151dd4651d069f30ece2cf4d2be93cb44acf428c954fc543f8af468c39aac4a73e8a38b12167a8a91b5f22b270a5d1d6227d3a61cd566b907b54d465985844acf53eb312a4ee2aa3468045d4eb69d61d24aa94b3b29b339384e8aab0cbba3a76afcf552a1)
(br 148
(k 8 12 0xb15758b3518a5195958d14428a34e485618c518aa15893f3d1555889d12ec518a5a8a961a3459a6a9f0b34bac67b1b2b6aa8a118656d5f58b167b210a9abf9d2af7b628c5598afb14b39a82bea146d642c458a9ea7354f859ac4629665fd3fc1850b0eb7599d86e9429ea42c3286998c5618a141a1c6ea7a54a6a9fa3b543e93b5f95350c4c68e0fe87a9898a8d3f35688ff1539a89ba8ccb197539eced8ac9)
(k 8 11 0x18b6d5268f350c5ac89f2c462b0e6b3d15927c4d70f539ecc42bed912eb11634908db698b59a38b6d667b2d26657c9aab29f9e85694e9f0b330ebe59d5faccf65b272a628c97618c3548186cba3b142ccc3a3d7e5a54c61aa64aaaa18ac354ee35f2a6aa850d4cc362d367b210a6aa73d988316b2a4d1e5a2beaccf52d938951029727aa6922536b27915a5358a29d42a9155a994ba6c9c4b8c329ea659d7e4251c5485dd65662a69f53a8f3128e99cb46e89db16b21673b52457d667a27cb329cc558c566ad5))))
(br 104
(br 132
(br 70
(k 7 12 0x8bd149525e919295655155d354b62e831451069bce62eb30853c8834f894a5ad525a9ea15469d23aad8d528e8bd15ba21c4fd1c21e8f2313591c5d2a0ff3705713b37cdd464d4f317598a30f64a99c7f95b52d814b62e7f13a4bd468741aec10f53139a9d667a4f49ea15393566a4f49f28e7fa1e525153513f4710e51ca64621c3fd47a2d8421c9f4a943a2ab63aa7)
(br 63
(k 7 11 0x2557662cd443d1429e369794556459cd53f3d166a1842a743d90ea31069f64ca42764ba7c7351859e6b15142bb22a455359789ac553ea34189f26a79115a99354fa8d67170cfd455d51aea50ca8a86a52e6afa8747b088730eafa7d5a50c9127ca3a6a4a90256a8d763053a1e49513d39a861cd7930e8a97f43a3a1c59a7d4f1d)
(k 8 13 0x48ca4996878aa741224e9aca3a0d0ebb04f4d659a7d7627cbb23aa8cf4246834f8835d97f3117eb31498aa529ed0d3a13d459e4951eca382fc96a9d1d3da18d598a1c4196621d3d256629f5386a8a32fe5212f7fa1445b067a9d097cc54323a359076743a6e20cb30835b63b43a3aecc735147438839793d4dc9ba767b10653a1e5221c2b27b4bd469714625f375790e0a5519ec3da6e21d472f4ba0ca592aa791841abcb3296a75b421cb3a9883106bb97d2415e42a9d0e5fd534ad1497cf5fe0852b97f3da8c3d8c207b2c9855e515611510da7d3794743b54c1cbc9b9472ca527b51a0c9cace2ec5)))
(br 135
(k 7 11 0xc49aa97cd55b1493266a3268aadb14aa84f967175466ad913b26ab34f8a791849d4e5dd65396acf44beb61675f14153c8e7b211232a27914e996a9230d59a87b97a8c9383fd45499aa7c2ec7fba93eb38bc5413f3d90841ac6a7438accbcb30a327e46a76a87d2fd9221c09741b16a24ea8e2f29)
(k 8 15 0x27cc59aa552f13e1734ea7e4e4b84f92b5353cf4598855394d5b67b2112f26a9f9eca4b382ed3f35ac820d3f4b94c5c4b8971e50624e7d24e8b9c43c9554d53207f3ac9d5a834f865a542cea6990cb25465a66a27f16a489673653e54d333519227c994a4fa1354f9c41cd3348d3e95359064847959a3576161baa55550f290b641fd0e08343a04908bb22c7f43a349391a38a54d224e49e7b550e3353c879485b3591675cef29994b26a796c841a7d232aa792461947939906870e691a56a29913e9ea4250c7f16a8d43ca54e0719ab652932441cbc918949c53e22e715781b2669f48d4f4b0994a54e1aa5326a46cbd06872aa6a832d453210751194e2790af29ce264a553b1d)))
(br 101
(br 136
(br 80
(k 8 12 0xa30ea8d12a7f16b4d129059d1d62978f7513f861e554f28e3fd44a3a9e4f551761669f53887cec3c9769525e4e53ba9d541e5762128712e7b4a8b94eeab513f84f972954692f252acd54b554cf454e7a9389f1ec3c9767f13f539768d49d2a2cd5b2a73d17627c7b3fd4427ea63d87f16661de44ad649dd456327aacb421e5e2ed3e21ca73d86392f2f06f4a8c725e5e599069f0a397a1c53e120f2975c9ecfe4a497a7b592e51a30c187493c88713ac3aad1c27eb63fcee4f15)
(br 92
(k 7 12 0x9993aa3552a246a4e9513e57e8e2554759cf40cf474f69614b36b12a4d1d3daa89529633d1c30e972759cd424f552568e49c1e6aa59d1e6a1492556735998a5cd431a567a9d0639e89559897895cb891aa7973e9fcc725ea3d9c3facea3acc9d95d53caecee8f55a88b9a7c4187d20d8659d1c27d47aa95ba4cee4f15)
(br 74
(k 8 11 0x2a7270878a8a38e6875881ccfe4254e879ed9c29ea258a6649e2a2e284a7c41a1ece4249729c586129cd9c648f229cb13f879656da32427d4e79a8de67a0a758cd45889f5387fbccf451ea293c56927d29208d3cd1e7a29ca3c54b126a4ee2b49079a4a7284cf42934725e6a0f31593a453eb3173a38793267a14e7d0a74cc744750e51cf64191d23a7d5183c9f5667fa894915319347a58b1d449d97aec0fb512a347a48c728e39a1d32b14f66a54c9f1eca98ea87059264f60ea5926463a989d966a2b1051907474f9470c9a39cc8343c564f55)
(k 8 12 0xf27f2ed1509f3fa5c4688727cfea713b8ac9c267393e8a3a1c9f539472a6bfa7e2b6708e9224713f4b5896a1227f151a3a769f8aacc948525634714e576db299a87d2cca7132a795b9d8911e6931593827d62949f4949e48aa645d9c56109f13e39588a73cd26a3552724e529aa8b13fc48a7d6613f09524919460b39aa7c4faa68ebb13e0ea7f0c69aa7d0e525290aea9a3ac44591a22c94a92871ee8e1ee4648cb34fa9cfb3d))))
(br 132
(k 8 13 0x5d94f312c7499a8bba2d444e93e564ce16375143599b93527d4f3d1495466a27d5954c4a93a7721c6293e9a96726b87a9a9e7b1b2864f4a927d0628a2167ab127d4e18a30ebf3d9b8a34d5454c45e66eab89f3ecf593290a4b1431d77319a8ad60ca7054b0eea56e5d3f2c64faa664aec61ac68a0aba8cb162d14538a996261db53162cd65226e7f10e18b5150ef2c98ac8c2867f10aa99483fa64a9a885dd855717657cfe54d455a274bb2965665e15ac9a88c35454baf9fc4890a608b30b131a14a1966c14acd4568b13eaa67b1d)
(k 8 12 0x14d1632913a538b329eb62c653350c33f97f9396d16654d3a53cc70e151b3d4ca9c86e73d292ac84ad658a2e55918b4929249cc5acd556257cacb14628a4dc6aab1a89392e76751c316ceb9d667b2d1351cd0e287532652a2638113355518aada5592b29511a4dd32ad589352b459aa7315d81f552b12b22ecc9aaa54518871f4955dcc6a21627d162b34c43885d93a714ad64a893ac90a75187d58aa67a28c4cac4a18cecfd4bafcf429d473194c74978ceb98792e49f9394d4bc6714d57e7b276297628c9f538ba861dd6be2eca7a6cf64229e9f58c9a8a91fd6246a8cbfab656ca7b1cdc27e62316c6c99485da7c628a7c5461a53512529d3fa5c5892930f3d4fa9e470f)))
(br 132
(br 93
(k 8 13 0x3da5452a1c05d338f637c5d06a128e29f472b3498aa7a912529188712a25547478ed0c418a39f53d20422b234f8f6a127a8a891a7d4f5f888a157e2e0a38ad9cb38faa70875692314e5295b75456c240d4421d5a4898228f67546c3438e9fc4a68a9e9152233d3c8aca233d4896d40945129a2db459a2a7927a8aa44b256ca2cf44467a4f48ea462ce23518a9e49e93d8aa46c222a94c5c28c7d8ac45428d24694881a288713ba3a53458b89ed14a8a7ba90a3d14a5a8d863aa9)
(br 83
(k 7 10 0x5155b23aa592a51d1c20e9610b4547547290950e6a312aa2ce6a62a63b3d28e23b4b3c88ea8a8d2a42868e8e9fd46474754c450abf150f28d3152a7b0a2d2d599488b20c732a7399e94318a60e86831438e8429fe22a32861ba38544a58ed1ca4a86acc564687166a98524a188841d2ec347918a39478ec8ebe4548510e830fa50c8d1a48c3546aa1e8a8e8a1acca48ecf5529f)
(k 8 11 0x54bfc54943231412477535693470958bd6c4b887518ac9473950ca452a2e25c4390aa314751bfc20d3757c5d5220c41c5cc313994a8d43450a110a6aa0e46286b72d18651895598a3284e73d09525d5e5185c943510adac967286233d468a32449792a2c2a1acc5c2555e245372e2b095e41d1d4723628a148c9888ba4a7a4757f5f15f9e94757d53a4851d429f28c5198ac391859d84afcf41f6c2992063b5125211641b0cbf2ccb0acea38ed0cff15)))
(br 135
(br 83
(k 7 11 0x1672cc5ca935d26b55364aa8b13f850ce51b3d4c42cc3fa8d6222c8328d1b292529e93d53d27099a89fce60cc87419350fe1fcf61fd6711af82a27d889fc256222566a1ff513f9cea69f146146afa34a90b1af851dcc8146952a10a354cc4f64a450962a8845a851b114384472e7f23488a8b8b2baa14c53f23)
(k 8 14 0x8bab64315c544952a9fc7b26a939160f29f3f88748c1ce52ff62a8c628a90a14d48dabc46a21528727c4d48dabc4491c5cf24a450c8d82bb10a37ade0f2973f89525d2912e9ea52b17f89730cd92ed4b0aa9fe2a1fe5212f297f8ad8fe97264deb1149564b12362a958b89a90cb113d0953cd4c1f6a225e7ab1095afc5622948bac55298b9fc9d8732348aa53358baed3eb302a297264fe794858609749cf24d52aff07f9a9354ac5d234f91748c2b93549c8b95d3e23523519d497a2e919fe2a252a522eb3246a36282536f59d0e30eae88cbc518f643c8c8a89add4f260c5d768324e4b92758863ea29721c43c9c93d4cfe28cd924eb19d8d92ce576b27f4d65ebf))
(br 136
(br 147
(k 8 13 0x55c992fc909324aacc59aaa2aa7f2d49a9e696297514d4aca7e54d5b52d593fcb52a56d3f90a7caaab6255550c479a885854aaa9fc4fa544aae7471574fd6e5aa32b24a9462ab212b32d4f83b94741a7c4aa8cea2cc0b27d61a8ca11469984ad4cee5cca9d7d6651d069f3fc545095b1fc60ccd3e56c27ca1239fd46304911223c91a8b28c143558b9fe7f13f4895318cfe9f5994951d5b10e7f10e3fa641cd0e955fac4a49b29996a365339c8a351d0e3648aab6454ff5f22a255b35320c56d15afa8e0793fb64a5d1ea6b30fe4a87960ccd3ea7)
(br 70
(k 8 13 0x3fd4f3d27b330a09419ed9db37513b485b28e9592ced99ea542ce7a4f54ed51154f94622a9f28d2a5c89da7b15508a32728712a9f9769f0fa4550e4f929ce8d545543235383f896a714e94853d8caf8aa7c5da2b1759d7c539462e4fa14ea3b38b12ed422db390b24cd64d915dac9b33d055ac932585b22663a9edd52a2cd3d1469e902a76a8a159ca7b025ed4f1734fd9eb24bd73470b9a3d84589423c84f9d491ea5733d8ad449496227d4e22e6b2544a946831634cc999dc8ba0d3e57947152c45190e4cd3ea7b3917186aba8e2462eb12522e533a7a721e53ea72aea38b18baed6735)
(br 63
(br 168
(k 8 13 0x106a30fa39aba9f1874f0a9e1d3f2f1862cd3e6713e4a9465f84a5353c92a9f59d1c4a972204a69e9612e6ba30cb30f68ed565a584619594f53ea7cb4f2970c318647a38c3438a34b8aaa5c955f84fa5c4ad1d66b10ea8eaa628c94ac49614aa13d8b11661ee6626ab3a98a5919e4afaa61f4515983e9e43ca96662847d91a553e1cc3aa8c94a92476bf2343a9c26691a9ebe48c50b1e9e2927d2841e6a63eacc4196661d568ebb0408fa972658659d594f8c728caca9ca191854d669f48ebe1f4b947459e7b599792f1465552ec325e4a8f63ec8e9f15)
(k 8 12 0x2ec971154fccc2862a285772309f3e8b99432d4ba8c3168ed4e5ebf2668e84ba99391cd0e19432d4d334f89f116ce929439f42e4f6589294553ea191a9c9ea2a252655392e4ccc619459ca196a5ea67f8915048aa529f22a45562a5d4e2eb31461dc61a0d3e27a43afd621069f8a899a7c875384552920c774fc5c54d3ea716253d538ad9cfa162c329c14eb12fe5339186a9b02ae8a72db4960d2c13eb15c9b2adcb6aa07948ac4488794bb0c489154f52a15353d7c948d94a4f347a5a7c2e45da45622549fa5c5d6735))
(k 8 14 0x4f94751ca4b91422cd2a284b33c8a128c439475d14651e97559489555e72bb12f4c9332cd3e54c4acbcee2aa2d567874bc59a568e27c992b2b3a7a1669f1eeaa95abb6427d4e27ca75d84fa9e7229d4b948d92e429d7230c539069f6c9e4a5b393d30c4aafc52922163494aaec458bf20d221cd2ad90ea54ce64195329641d1d0e4f49ed4c834fa9eaa57c58ea32f12ab30c3c194b244959e8c327c97b7a67670954194b2544c92abfaa8bf1e49f59d1ca3841d1ece173673ac54438974cd2a25e975c92f10e9928e99a557e25c4087d4fd1d66b10832ce8ebb318b904cb0d5e51848a547720d3e27c4bd53b7ab67714641d1c489321ec734ad5eaa2969945c455220ae914aa7d66d925215b9c9b29514a51a0eaa1229f59aece335))))
(k 8 14 0xb312f4babcd904a90f539ea9c29d2a51e7a0af9a84d4e65b25eaaa70fe4b95ab358cb457850d4e59cd555588a11629718a58a9e7b2909f4a9675658a314c893e2ceb2b109f58cce5a0a162d2c4f9392849927d66b194c5c1163aa44975791749d3d4bd3e20c41abc235272b4ee49d069f3c893cf49392e7d24e569dc3fa8e1fd2e93a0d4648c41a468d2525466691a7c46846c8c94a7d533d2a64195913f45cf6465ec9e9ccae2a37354d2324641d2c9acf53e791451d506042a2e4641aa67a20e52871514f6b2952523983c9434c5533d91a8d4e2bca30e694a7c5193ead15e95161a8a862c2a1d46461e54327aa8c8d1627b5927a99c9c366a29ea527f3992351a9c28e29266b294acd631d)))))))
(br 131
(br 139
(br 98
(br 156
(k 8 14 0xa3266c68a3146a534849accfe711461461b5667f28e69458a3186519a543370dea59659b823526af059235261a45937accb624ca35949fd8531afa543795e529424c4a51f5460eaa32f9475c84c4e25ca6ea33484b8bcdb4b92e737a5a8c498b99da96b33f8af1dc5c96352cde499761bc93a3acca584bcc5554dcea42d4b4debea34acb4aa8a5ce8b1348aaa6ec3a983c929509639d2965d9fc5d95e58a552653428497ac9632999b7427783b68a3344b9b2a660fea52be618a5ce94b4ccff6d13b61a66dd14695aa93f2e757277650a59dd1d33b0cd4049aab532ce96af908dd4cd57948a6acb675d66345)
(br 178
(k 8 13 0x13104914685ac959488a50a342d649aa46535504aa3553498b12b3210a143a42ae93f46d1586294931639b8975cd1430972a996122d3b37926955984de8a4aa4c9aa424dd31a2b0cc29639b937a28b99aa8cea415412b25cc84ad92a585733548d1cada665984aacc4d52a3fa8f0e2636356ebe2cca30953cc8449adaadab3350b39693b33a58af28c56d464d696a2931b1cec4c479ac8a394a866ebb0b3a289bd2e5a98937266519fc51d6c9f937528b1aa94b535b20ff3756d6d5549ba6650c16b3211334845fb693328eb64166f414c4f2ad)
(br 189
(k 7 10 0x94b1c2ecf61d490a62ad459214d4514e35f438a3c8535163452b6914bb0c534509168ac866e2b2692547f416622a7312b6a9cde520afa6cc4988afaa97729a293756d772428aa528d2970b2769ba9656e1221d3abb252c2ada2af3b98d1ca5d566aa3)
(br 46
(k 8 13 0x5341433f5d95aa92e4c928b091338a9559ad645dab2589475194d9b97f54ca2a8cac946d1aaca457895598a9abc94aa6a34d54d3a98956529aa8a328484a557628d9228d5b3126aa693515e24d3759d77456e95d4a54d21252f1aa3cd494a4345b68c928e99a8a9aa2b5926e28d5da2a6656547c7ca6aa2b55d28aa326aa28af28cbf6d22aa2a6aac9598291551547372b284992aea54a2ae663bd2b6989754cd31ac8c7097a2a8e5214c84a62c3262a3a389561c4fe4284d2c3583aa4c953b8b3212953fcdd7604bca537aaa624c60aa36495d5354528a8ad646c959829152b305aad050911684cc55ba7)
(br 35
(k 8 13 0x8b131123552b65887990d1d2e162ad09da5b5bac8549635b9ad5490962a2d1d1651c9ad7c9743b0c6188d569764a5314ec1627f12a97a3aab3541522b30f64690e534aacd44a535ad92a5ce428b0aed1e6b0948884d1430cb1accb5214c55a11a85a427926b0964a8c4584eeb62c4ea9712d2c612488ea8b6186b12a9708b1633b2b9fc1aceea2852e6e573fab452cfebb59897173a3882d4e6e5704de53414292a4ed4d469bc1ed2a3faec94a622ce6e485318292152c9ba969d1298aa2d099aa441dd862ab2d2b64b6c62133b54e8e4b5925888b52cdd312bab547a7)
(k 7 11 0x12958a5c8709761abca591a518a33faec5d94b4850551b242352651c4868e8b21d862434b1bc85a5c849622ecd261cdd466b0484dd416a693578af0699bac4499d4848b14590ead61828a8515b94a434da3aaa751459088598ab5465f12e12e570d25ca126f4a8d928b09568469fd76b3))))))
(br 84
(k 6 8 0x9f90ccc4ce4256652a10a155652364498b3d1db29f90a0c1d4d99093321641a66d598ab4516424c66ab9)
(br 154
(k 8 15 0x4844fd2539061a6645533691335892a3fd6541d268e12a61ac5339cd9c244995883cca44a6225aac485a552628eacca42555e5295b61aed062977d59c2449927d627d256675510e5a48d559671d53e242b3d1e2a2ec2ee8f6715e9489d5a43a9dd7755c18ab27c5593f691dc0fb212934b308ee3909da96774f83ca0d567f2822166b4f973aa9c427cfa8d4994b09d4f86b5d8b6a8a83296bb09f16506aba3a736710655d264ec754e94b5d895164949f557559993b56c9dc54a3896d2d47c9c2cada1656d49292bb8a939ce9f448617310d694abf5551b441e533a5894a2a9328e99a96bb9088aced4616299d552a1675d96955cbb9dd1c51ca662b32ae98a162ae6642d31518a093b4f96285a8c4e8b155ccc25d62c3162b322aa2a4331a384cece59ac672b9)
(br 70
(k 8 14 0x10e90a0c4852b5d061aee434513796841d8d37141828519e6422b2475965b5b5d89312a07d5dd2d0651cb5b25e49f515210c71324aa6ebb2ceca4fcb666ad1296a84dd77094868a146358fa9bde4b293e58e8e27db21069f2ae676715999a52b396b44515622549d0c356a72b196ae41734b2bb339085dcb4dd16d96b4490992b9a089f97268cb45c94d68a7e324b9374d1a0c8468ca6b627f2116d96b448a8c996ae6c30b28e9ba724dd393e88756845545a3c857226f2d345464dc51481909f44f90ead26e829a2a31424a53e4dc9727d5a12b2d68a4cd64e4950bb94a6e4de72a115651b4461ae4a62ed154a5675f)
(br 63
(k 8 11 0x13e5d84e90d57330689434b5d83eb44649559c8c2ad2522ab2d9ca84be2424ba7cee93139a38a1143214e6962e61b697672424a9d496a3641582a1998ad12da5a4d7651c14a50ae65a4b6734b2622e4f25160b3355a0c51c5554a3ed2e5a272a393164cb5725055b4c5551318a8a0a92aad2c165723ed6e5a7922d5aa30b2aed2626e989e49d26ea5cb498a6e2e7474e4c914e5ab91318a89bd6d4b9690b27cd6ad5188a98490962ab1722e5494f99127e6294dac20ad945526354455621a5ab91b5cdc2ab314de2a123554e653530b92ca52672d996d2d675f)
(br 92
(k 6 10 0xa48792bca32568f3109fb3d04509338ad3490857d1e6345025e8f2161822d4a324eb21192954183ea94ad96741d1c98b25472d)
(br 86
(k 7 13 0x61a8b471b264877498c951d2cae8c95b6ab33099326ab3f145254b112a4fe8b0599977192a2cfe42324b116252a8b9129a4a9822aedaa2a7e5b49093c5965a49450b2b44bbb688352a8b2d1453068eb1ccece4cca2c84a493305aad04588b2bb8a5247222ad45594b1a48c12855596ce4aaa82aeb462ae92555495752a2aaa9ce4c982a8a24c4e49f49c14950d6a32c933639490eac93650b31)
(k 8 11 0xab09750563330a153526285555354aa08a6e449fa4cb43e9625254550949558b11e6aa24c3a9568313f99a54a6a8576295470ef330ee930a1348773ca0d3f211455093e1e4bba8aa1aa84f9f56329156456621069f2ae5a122ab54c558854fa0c5593e2aca9abc9f8a8af2b69f96a4e422a62cebad9693312664e53390a6355192276929c9aa4c539b2cb52a3554d13e2ac50a7cc227cee2849f2ae6613e559844f9dd272da58bba832909557ec69daa7312b61ac4fa8367554e2324be5952a204b1d5cb39434741cb546d1))))))))
(br 136
(br 92
(k 8 14 0x5d6934f2928787512a9d13e56e16a32b665adea2d4e8f6703c93a9f162c3a3acc5089fb193a2766b332961d4d91619aac4618c33c93514546d05170ba3a7e28cab30c4d55f4b27a27b61526cebcd1c515b253535514c35894f3f0a79aa7f333e82567aa2c2c9f8794e5475f5093d22a8d13e13f6116b52e8f3d5894f3559c8427cb14aa8a095514c9a597956d3da3c84a28adac53dc28831873d28b6156ed73f8584fcfcaea8c27aaea7c8da3a72b3af83fc54b68c39cac42b6c34ce8eb0a740c3b3ac68eb39acb413ab8d9e6a28c51a7d3996a8a30cab1666189d94b4987a7c59e8227692c98a8418faa50b3a7e83154b5456c935193152766727)
(br 80
(k 8 13 0x14f1673b156292b332e775304593ecb0f6a31aaa4a7aa5ace8f212962ccd5aaa7aae95d9dcb4a79474ed53105a989f59cfe7a5742c59659cfc9fd865a56d3d27b29266428d0525233d0f25569f3f9087d27e3ca44a5998a514b292665a27e519459eca441a732d2669f88b20d3e9cc854e13b332732d292948a330d33516733d5fc2c57eb213ea72ee8a489456a824cbb20ed66ad16aa2bf47153af90b5fcec2e353af95f5397f3f9e851eab291553e922a2cf642a925a28b5b0934f8b1356b66ed4eaa28ad5a493f354242c3aad354527f2d85810530eb753aacec26516b0d14a995529cbf1164eded572a775ad8b52eb710ff0f07f59a7e7632cb52b652a528ba2d262a454c12766727)
(br 74
(k 8 13 0x293712a64cc3c9e909525960595ac7948d24996ed9c4ecf227d225f9099eacc5993a276173313f8585753e27d330b4d6ce1675d0b3236ba58cb39fd7c9cc2e7a11531e775d29627e7e4c94e28d7f0b139326162c4c9adcd6ab2d17e659065192d4e4790539c67264cf41e4ff493e84fc2c564f34728ecb07527d2651a9cd651c5754b4fdb2a48a2cfc51d2d7e2729328d4f0b0b19c99335aa827e1e48cf535235672121e9c9ab24245d14518a35f94f0b26a9c96a6590651875164cb28ea75baa9332669d16616691458b89fc912ab75274b229cbf0fa48b2cf264c569327)
(br 158
(k 8 14 0xd5b69230b25a52d3f359965fd7c27f29afa165f89fd7d0b35e2c3ca665253936499a7ea39ae4296d9c85a6b5528a4fca99fc51a7f2d16251aa721af84a52264a7c3ca8c87ac567253559a84cd3e5dc855216b3f27f2d4856d42d3525a42ac63a8d59a91658d3e8328c90a9696ccd4e28f0f4ed534b5212a6183459d89f52ca5d1e4213f3b9692128e9da7f294e51b5f153a3a769f838c569284cd56627e32e42a90c34ccb328e619668b5894f3525264949325354a6f65a955514a330d294b5339cc2d7e7d)
(k 8 14 0x9fcb456e7e14f15a4c9c48abe938bacb493cfcb6d76b62447f49e924b53349cbaa2a9fabb5bc59ac968a4cd62a24c9aa7e6614a4ccb493a5ad926a96ccc079a493335a3a6693c550622a871478aaac27f354cc6c9332da3c2d7f6724227e5220c5d1b236571b39564fd4bada7e5a28f2909fa5cb5333f915468994a4ada92bb2522a77552e930f15b94ce45886568e87d262b679a93326aa683fc56930f0c199ce64e7d1292bb2da38a7a92295b33f13ea58a59f89da7ea5a7c3eac441a95b24ccb5298585a9625f94f908bf0fab1266da0f3212fd4b299a8d92930b0adcfdb22641175b489327d58b0ca4aea56d1696a8c4ee2a949b25ccd95d4c3add4e4f55)))))
(br 148
(br 100
(k 8 11 0x50d2d2923890614a71ba885ab3310fe55a17439a8b8e2c9d93b4fd554396a8c3b8d61de8650c50d5e8dd566a143c793f5596c8435896c9c46eb335aa8276a9a7d273d3e89aa8c13549a7d822669f54cfe7127a7d98b2c2961693a861fc9d4fe5a54ca993b85d0e6a26a9ec2cfa54ca9cd45595e24f53519327113d4d497266167d98afc998fe4387b32d2e2764153ba9b2d264dc3ba5cbaa9abb2fd3a4dc38aed4a4fc29d4ca0977432a614c6bb29474ed539ca4d5e56d374b4a395b675399dd7442e87210714dc9ea367610a772fc9785cd48789c97ccb272659c44c64e774987b2729303bd6ccb49cde7622a9cd0d2785d4d46c5)
(br 133
(br 95
(k 7 10 0x286ada62a2dac98cd41e5ba68942a526616520a5dbba2e862934313d2b90f3fb1a0c6293db58a1b44c59a93111652c553db193d142a52a6b7a4293a6735aaa44a28a2db4a7a1829ca39aa2c9aaa651a5eb61f4a52a61f553a195daacd5a214aa728a6894b5b0ab30d4b5550a7b39)
(k 8 14 0xbb3c89f96a8c294e258849cfd76555331573f4fc844b642528a327f2129b3d5d849c8449cf53ea10a79e54a55943152529433f5d861cfd334f943518b1cfcae81a53ec15a9aaa2a85435567a831222455e1ed761719394a91518931c4b894b6d1275b29e24cafadc84b64e48b21c58cd6122a129516c70f643aeca3af8484b1619475b11b53eb69113db8a8a28d5fadce52ec51435788314a234a541d0c2a71b2a75d5ed4faaa727d176458932f8fe43a85564cc932aa50a66834f84b4fa50aac4fabe559072707faf8a120531558aa8fa8b41d0d46d11395592e4d4a508da1aec50ca5af92e6885560aa550ce4a6484689352c505aa9539ece4909319ea7d262844f88b1a4a7a7343688aa9aadd50c84aa8fa27cff508ae86aa4cff50a633fb19214d6873d418831064bd0d46a7))
(br 106
(br 80
(k 7 12 0x266ab04356c5f6293d4e848d550f559332ce7629d3d2663fac53f6b09f5984fcf51a4f5215482994f0f2458a1454f6430f244524e20fb5f43d4e9f93a4c56cb393841acc3896554eaac561854e7a98c3c4ccb3938832468755558adc3c919d89ea34a9093538c34cc3faceaa29d4998c9d3f5916b4ed66484dd4f51a30c14f2159aae8610e21d3ea7548931164f54555ea69fb0d8b47)
(k 8 12 0x2a45666b5550caa95e5553e29aaaa7cf21334f92721589f4a19272a4a1a667f5887f13ea9908a2d5455d0c2874741841a1e9f499f67a2669f4f4419568728e498a9cd54713e939e9f662a703f9c4bb20cb54994720d5646c3c95f2ace2491539ac3c1fcab38ced3e4fd491264c9f49f8d61746b4e85d94f3513f4fc9cfb3d98acca3a1e50e4e5552750c1f53e0fa9f49a875f093aa8b34fd4c525665566a0fa526b2aba1d1e42d10bab29224dcb2a9e1e554239594d69e91126b308e498aa91eb243e6a12f35a7aa41ad1687a75862ba63a4c5d927aad642ec59c3e6b3d15e59ac67621ca99a2c0a628486b27a752ec9baccba9315b09da99670f9e89126eb30d6a990b0e8ec5))
(br 127
(k 8 16 0xa184b53953d0d5558ab26889da8c68d66620b328e7699aec4ed4615e4bac5862769159d1cb48a32464f556294716faa8b3a3c6c1875baac9e7b3518a29d0e51d623154d18b474e67a50cd114eb6cf42a67b7127b478d8a1d64d12be2b2a1adcf42c5426898b7193cfc5d9554890e17162cdcaa98a98ced4619653dd462a44548a73766a62c6e7b5d0dd9dabe1dca358cbd8c359d1e862a559142b126b3d8d93d2b625a9ea86e29f28699aeb5593d245256b4dd6227c4fa4ca3539661e451ac49e93f3ad1c27e9ba4eb64de66bb18f596aa2cd5b46e7a9162899d555f315452da0bbada669faacd5a232cb328c30d6b9ea3430d6b4ceaa5ae7b2727aa927e8d91b25d864b54d5566651b154321)
(br 80
(k 8 13 0x5ac879c4244ff4313a5f89f53aa44f966518a5a9890aa654d0e7fa189327cab060acd269d855afeb65649f65d4e4e143676422868ddd69359153b5d149154d5427d5250d279c84e98f3f54d833d1529f927a9cc44692e0d691035a46b252ce5161c4bb0459a6b252ce4658a5a9a7f3b3d937554a98f65d15387922712a6af98631d4a54d474dd552caa9cf4c748ce526126296726727a98c3c1a47f38a450ec5)
(k 8 13 0x54e8e9aa7d391060fe714fa4cbb03fa7c4d53e933889f0b54fa4c27d96b1428afcfd539caccb5a8e2453958afc43ea64f8ab1269f42a72a70c35248328c9aaa69f4996b54c3fd253a2ac8795555a757e24eab1539aa7c4f9fc9a95393a4d66143a3aac22d2699a7d4e1473b13e498ff4913f5324e3f976b32fc55aa64fa9cfb3126e5d9354dd222ec98a46ea53c1bc694590f0f3884b95b48cd44591b591169b8e2a59c93f1c456ebf3911b49c1c5228b9c93d302b186f59cdc9c9475b87d4d2614659a4c5deaaa512e43859d4c65d5d2735126596b75d0aed54d63f963adaca1c4aea667ba7a445561e43eba9faecad97f0facb56ea6ae8addd55d296f3399d90f24ca9946499fc50d5313b54e1ea343887b2ca0aa65d49dd449a7abcce68ec5))))))
(br 133
(br 147
(br 156
(k 7 11 0x2c2c518a459875505ca2ca362d14aaabe1722e542c3b2cf424ca55e6b629ca312651a943ca7e29cc320d4aa1b093f18e9a88b2854aa71164fd4254ef35baaa7b052be14e9fd7cb9d4e0a57e7b312e649852d6d3517f49618a131535142add25472d)
(br 100
(k 6 10 0xbf2ac55ccc3444eae6ce0fe2d53f6713559d3f730fe2753f33558bdacb672aa7513a3f5fa0c558834fa4ca0a7a9a8c58289ea0a9a9666241482a6b314e841d05712ab351314fd265aa3)
(br 170
(k 7 12 0x5aca0d4d3f156b8a7e5967a24493294a7a0c8490a5a485ba4b53127e3cc8496d2d5a242dd6197e4b546d92fead89ad949f5865a5a45fdb662254a109398ab60a10651ac32d0bfb689d53cc696126ad34450d6d7729e429926a29e8229ca1244830ad2ea9e4d0a74593d5a579badae4224ca798aa44994a506ea455895066229a9aa7e5a29ab10a56ed064349)
(k 8 12 0x13d2e461ccc5c93f08b8aa7b21b58b2d25217f84869a7d2423a8fea152a0c909314857268a8c4194996854c849ed254e930528cf795d68a9e8931874f29f652cf4d2db5398854cf4a7d4e82594deacb5f24c50a94ba8b92a517214c4a6a8214ea52b74d5053f2da484c5154f98f4129a5954fa08b92a67b2128261cfcba9aa9e95f5062a5055f5366214aa0a9a9f96d26fead1494f4ba3076d2e55b1733db28b3de53d28abaaf6b28a32571f498a8b5d053d13f9eaa60a2d6a2db41f57253d533d9092d08354cf4514955e65b49126a71863e9679a8c326aa396ae424d354a94622ca5a4ca396b449ea0a28b614f642344a4a4cc396a853e28d5b16563d5a46d434917e2155a50a0c2aca32b4bf286929ea5462a6a106a99ec146293d569424a862d9420eeb6b0c35b561b398b355cc852371))))
(br 144
(br 161
(br 156
(k 6 11 0x584a0abf5515eb0aeaaaddc0c9aaa558a5555a50d3caf95fbacc462861ac6c2aa8b0b14d12e69e344b90be245165cd86c52e65cac6db350a35f972628c54d54b57d145dd933d)
(k 8 13 0xa6cc4a294b492da536ceafaec2d6b1a4969525524cd545b58a5096b5cdc4b48a545577a493598d1c2e6d65d93d57571648a6a94b595a64ae4a9e2c5c93264e045cad731a38d90d952a644a932c9aa8549b2344d24caec8aa7ac9316a2864ddd459e8dd31441ae6db712e24c905314d164d5468972344b99a8d12058b6e8ab2d2b5a0eef472e85ad0eb7abebb2d6afb2443abeb6a8b712e257d935505ccd702535055bc5ccd6634723e445155e618b6d054a5353531e33dd4bbabd761814fcb09e5725dcd4afdaee218a539bb410a754cd46cad2b7a976baa857a8c559312bd46ad0a39ab444d5564d4af51ae59229c0febb28dba63d535393d2d7355cdc428f1e31a542e6debbace62ea6263751315ca2c9a935c89bb53b98b90ea83172a7c7aae8f4f))
(br 153
(k 8 13 0x1670b953dc44994e950d22cb932ab7d59eda2c49f489ac314a782cc46a9313029894f552960a1a531294b98a8bf9ea844b8b90eea1418ad285390830b941b0ecea9d957e2eea79dd4e29f6727b31285561a25ccd464cf53f1b0ada5a9aa384aa66aa156d110598aaaad2e4589325ca84ba155b694a264ab98ab453956d12969e8d9aaa54528bb1dcc74ca840c32aecf31a3ae6ca12e6b2964b94b25cee5e4dd1ba8525d07671b25c9d45389735906a14fcb4438535d8914f842ab46ea844d68eb915a50aeca70a1b5a7d0615a528a5438c753d957e14c8353c9f155a9a8f310ce1d4bb244a6244a941a85573f)
(br 165
(k 8 12 0x43abc5395e770879692d558875fd9c579312e4dd9692d50a7cc3af227c689ba53cfeaa1733d27b79152b8993553a85d9dc5dcfc54a7d43830874fcc729ca630e674fc6355d4c11a3b9ff2d2aece59ca1193874b58e2b47729c7527296a853e59cc70ee639742aece3b8c563d943c8792a54e3ba7f26272a72ac9c8916e9565394c5089fc385f57dcea6931499881985f269dcda324814293d2e335214d918a29e8210aad9ed970e1b275172c92bf5b2621ba77b3a065a0abadcd4aecf49f0fa988837f90fa354d5ea3)
(br 159
(k 8 12 0x56d7914e9a96d6ed5456e7abc8a7136aa75075b58aaa1d7627c8755d9c535baa10d627ca53e95b2b6a92955f6289e9e4a3aab491529cb154210a831dc6e939b6a34b8a72a495b525533d568b3abf5b27cab1454d68e1d4a11313ad1ed6835c856d1657d1c26b91a3dec17331a3aab6526b395fb0c2af160a92948b3a88b48a1c52b1caa939988ce294f6a708b27a98a1cea284ceab29853d7c1538b43aad2753)
(br 163
(k 8 13 0x16714f6505f559743752e53a7c9893d516b662cc0d6cf22fc6b28b5b26a459e49a56d494c502a303a87545aaece26b312ce989313a9436b4f8dd2633526a6e93481bd85590f6704d1d48155a2ede27d454e445dbc57854a72ab25d176927220d3e8d49dcc15335a28ab5693d4d57e4193d28479282d96e8a11b2a297728d69aa935b0b146cad2dd16954a733dad9774f54127abba62bf1469e8b155ab69208e2fa2c989b28311b1e5229708d3e8833aa7d72c310e338b8a9d6f49853a4ca34b89a9e44ba363c9348115b258952a426902911395099d0e8b316630ea31ab6134f25793140a8d7e504a0cf45f693552725267a7d0679ea8424ee64e4b926a79cc89357cc55753)
(k 7 10 0x14a7528454a7240a2c22e72a714a408ce2450e1d49145aac1f5315598c2724fa9ee69306725d56284af2ac3a9429f177aa94373418a129ca9abc688fa50a7d265245de7aa0dc49aa829ead3552aa57d8a4f5433961d6ca08ab15663a98aad04b2897b5cf5874f))))))
(br 141
(br 152
(k 6 9 0x156ad2caaea5a6aa6a4b53513e56972abb3a544096754d925245699367968b2d0c9f8c9a98a9a1ecf559aafc4d4326ff4126b65ae88b2ac55e8c9cd0ea62db535ac5c85caacbf64d967f3d)
(br 150
(k 7 11 0x55445afc4f97eb0d9c5c858ae672648c92c25deb7396284a962b9586ce32539aacd4b293a4f541585920af4ab153d9cd745586cd9d7e828aa92aad588b188b5088330cb1afecf47181b3d542a972adc893356c5b6e2d1266adae459d2a58d548296b9e962a14f8d92c5552867349)
(k 8 12 0x524a9afc326baa4cf44193d5555659456d553d4fd9c536aaa993dae8bf4f4325229ea56e22e4dd5c55da08ad0b9286ca2ac55dd6e29528e55cf45c95ab108ba39929988b61afe933b2ee2ff1ea98d12e49f2a6b2a76bfb398a045a0e9227da24cd7f67b8943315492e22e692951675f8af62cf59335091b48b5a4a724e42c533aa9ec48a2c4e53db1a0d2a0c9aacd438cf49ad8453d23410934a897255621c44a88badd854b39629494d462ce44f88324e728b53858a762fe7b490ba40858afcfa24d22634b0922c552ce542153412ca27d0a58855887baaaab2a7a852c677490b1aa8919e8b19f8b1a4ce55b05)))
(br 152
(k 8 13 0x17f2c6b92ca498b924ee627ab961cd44592627c4aa2d7b1176f0c293b998659ca72e495b1d2455ad69eafe59e9353193568c750aa6594c7575535fa7a2ec9f156c8aca2ac953444aae53f2d28225d3e2d57f630ab42ac29db3ccc9a98e5757e568bf28cc72c753bf89f2aca30fe21ca355ab4a39921fcab56afe922641565351dd45d9b212ea364b1454ca64cee6bf10ead4a8b1a8cc727b53193490c3a3cd5733b0abb3967b595d2cf6b133355d96b149b3d94b50f257d3c28cab6d52a17e56d77222fcada4ea59218a5bc45da52a5385fdbd695ccd4b289528cbb172b4a6aabb39912d36545d24505055a69353a38b91322ca9564d74b5abe5a52aa2d26c743)
(br 154
(k 8 13 0x374992e541322b2d245057259693cb2c2596922676553d738f0bf5969253d7282a7b53175b489f146832c243a7a95a4841a7ca4aada22ea96d257e1064ba8c41a7c52561506ea96afd73672e656c955cb145a499973a3d244a8b4a553e51b44a3afece2458b7109db38d151e864c825a7d68d9c6894f43a4aec4a84ad253d5f93d27b6925a4ed25720a325722a09812d33ba4b44b4949b2a9eb9a195b50d71171a7e145fcf58ac9)
(k 8 13 0x2ef5517eb3aaad118a0b96e926b9b453db3d045197724ee62fec614a8b2e6b1d9c61a7d42aad2463aba3136715b41414b5851d72ad5569b91a4d0c63a7aae8266ab5d322adaaad1b8cecb88dd284c5348a6a8650d2572528a095563d9c59d3da089fb0d742fcad4b92a1f54a535421a25cd9cb8a853f499685dc1443d9c5767a2829fb3a0c5c93d3b94e2544ab74b94fa5c09551cc6a9a5ca9a1cba54eca59d535aafec6504246d2266c35d17f530bf4a9675c8771575350d253b33))))))
(br 130
(br 147
(br 158
(k 6 12 0xc310662a4c0b321ea74fa54c5ac8bf29cc5548a32acafa7d9335143ad82ccad4a94e50dc5392fe9cb0f06314ad326d617ec32cebf3f)
(k 8 12 0xb38c99aa861e42b5264eb26a7312b230d32648c3516b6a189d95a932cece29c9314e49a7cc9049ab4954c89364cdc499599da8aa192a2869dd65435ba9d5423445b0c8756891b48aa83fb2ca73cab6b22864d676a324d922b498da428cc30a33fa1d5b59146c91666595315349cdd869dce6ca22a968a9455354895908e1da96722429aa442951696ce546c30a93253f90a5a3266a29c65d7c3e94a64de44d5473b26e35996c39ca4eb6c51418792228e724853927250d538a84e54e93add552ad91354e4b20a5bcce58a565151574118b39569391323154329eb213ead8a8bcd4e73555096b59c558cbaaa735398898966952a69c95398a8455a6ead2624e5424e6ca9aa9c56ac58232cbf262a0d5462cd53b33))
(br 141
(br 80
(k 6 10 0x1374b693152343055620d0e5653a524a713dac94929cb6ab17e53a1cfe46d0c439264853d4887f568cb4ec9d9ec2954e930d226e9325eb6c39cb1426e57677595267aa9)
(k 8 14 0x50d3513549887a7ca958b2c8a8912a562bf13e1568327d165255387a9c4b8b34888d1334e6b69702ba46deada2d8622d390a9266a55f95f3b3d8a50691fd52529c4a712ecb43865d6c7f2449a9699ec3cc902052ecb29ca632cfe29487a9eb73949b1451d155985fb248789f43a743f86365ac66a0b155afc43956a7a19374e4588a7272b110e9d99cd429d0e4ccb129d5743aa86cd645994759d532c458afe922cf0f2ef55ac849a7cbf64cd42ad7e2ad4f439e89712e631627b15e5389765a1c5991aafa6e1e4599c9924e61e9362a54619525666629c648ada2c87bbb14b1aa82a6ab211862b6c5aace4999474ceda2a49ca2b5f50eab4105b56d8aa19925049329d5214f439ccf6a618b3918b410b13690b3d9f88aac432676ac94e1fd63432a692ad))
(br 144
(br 80
(k 7 12 0x13745422c9f6596651d1c8aa344094a9889fb0c8703bcdd8651a4461aec4994747ac891564b2cc4b0a6224ca343d1c4ccaacfeb6c39cb142b35b9c9761bd6216253947474395316229cb16ad1d57431762aa790871ee8e8b137aacfd8aa9)
(k 8 14 0x28c8727e4bb24aca7e4fd33aaa441176f9b94f5b6865d8b08e279489654cc0f3435194b5b9cb0c5948da59220b1adcfc9cccd86295592442cb37b6c3cb0a72c9a9a4c21c936a9431527f1275bba8ada4e721fc50e829fdd44395f49b56aa364c91933f091295659ce342467264d76c34707f2a54e998a9a655f0ab53d0e2a2875327ca98a72febe07953aae87154cce24e49ca9c3c922a32a464acb872a653946649527f62cc4127378a95b52e8e058cdd3f45b0ca3a6610d4baca1c5552614a7961ce428d0e15f5349b258a26e9998643d64ad838d66664cd336d468469e4852c428d71a3a1c5da723c992aba18934cc24d16bba974754ab422c98cb68e11753166939b879184b1153a3cc66a2c4ad29c58aae864689136451b2464a1c3c9614c6721e57622c79878a364a4d8a95))
(k 8 12 0x498a08cbaad8c489929d1222b4f226f892b59331a998958c9d959a398964cb6ba0d59ed75490b35ae92a9cc6be14e5fa1ca3aacc326ea399353191a4cb4286aa2ad69a38c351ebb33a19672fc3fa9ca9a6657acc14e599a51657da44993a2757e51c9f59947538a7197472ec1fd4e9eda43c95e993ecc45a4a3d4ece50d4e2752d13ac95f9532a6bf59854f0f6729c64afc588f25face7a3247b28a4884eafd93530bb1e4992ce769f98a544ee1e5d465d868e286bbac838a1c9364b166b15))))
(br 106
(br 154
(k 8 12 0x2ce255673316653cf4999333e8b1909336892149d8a911ba5253350d0e5a5622bc9d565499e89babd3f167b0a635913e98a646294ea990aec4196954e92629ba29cc5588c529cb3167499e8122974dd8ab109362a5a9518a598b3a4cf63634434703431a2b314f310b3126a798a64538a7a458aa990d1c2a67a525599693d4b64e26658aa75b1a298a6453cbb6294ea990d5429e1221cb126299263598a8d116315099688a9aac84264a990cc68e4ec4c566ab13ac30bb6294ea912a54d4e6ed667b0f)
(k 8 11 0x87aecb454d0f311479e89ed754996d7cb1845883599fd5ba3d0c143a4cee2a9e9559893d13a995265b1b13d16653879b2d255a0a75890f494f53e524566669ed566227b3f29b4996c9c256aa30c93a38bb5393324d5a2b5791f44feaa9ea44256669f96553d61143559bd64f227e9ba7a790fa5d9262eb37a99fc4b6f2b08d99ea36be4c4a2a633d13351e62a71474fe8a51d4d57e7ac526299947a295f9ea85524ccb2d24b2cf49128a9897fa4a7a9f186bb88b53d564f21))
(br 144
(br 154
(k 7 15 0x1733d0934cd8a2c44fd8b6918aa99ea44b398a14e58ae56717216958ae29fae457a7ea948b16c2162b92a6b30a5e04a9d957224552c59e8cb2e45c952c513ea714f4b98d1c6898a595314f49fb4696314b399aec99aca584a75cce442ac20a72bea6c5ad858aa6a7998a72ecb14c868cce7355)
(k 8 14 0x57d4c2f943330b0d4ee3370a11437522e6f5f15554e6661d894ce9214f551326cac371324ad94f5f9bc9c6593e0fa9f2b50a2a7491069945a6e5789bdd4af1773f27e5d93fa3aa58b4527ec8937a38b9146d9324599539ba9747b28a9986a127f8752e9a0a72ccc3c39576b0c3c38a755d6cb28a362983c3a7f4b93846d9464acec526e25d4b4f99353b68b8ac549292c328e9f8b1597262cab8cfcc715250a2ca4aac2a5429761d6cc3a7e595474b1ab18b659fd4ebf3d2665ad4b16b9ea36be51c2b68f7115a5d89553e662568f5929a52d335d8aca355aa3b64b93258b2d))
(br 147
(k 8 14 0x3154d1655989565d2461d965acf45cd595369212b6728b61087508b3e1d2b491665392a50cf6e29f0a35669a9e8529737507958d9c9eb134d0953193b3c8c3afd645656261dfc2ae764dc79ba89bd4d162ccab1873d8ddc692ad145b395b5157528611695a2a6759a99670b1a29655e68699d66935510e518a9d66aa9e8519967f0832aca34aa7692c90b2d255fb38276675309f30d5a1fd3364933aad26b20a956b168a9a93f4d67b3126a2e664a7d5f50e921936562898aaa9f13ea72aa9d1594fd25b230d3f5267b2d)
(br 141
(k 7 13 0x62862a87550b307fb2962aba1d2677154e4aea862ba2ae873b84cf45896d62859ac459b167a4f4588b925cab9eda42c567c0acb611624f5663744f9636957ecf4913d5989f56c4fa4cb3b3dc62b3516528687b395d57c64d0eb29a9652a7432736d4d67b3122a50eca4e95962943234c5438c90c5b6d667a16343a493312a4e4b3abf4958d1e6b2d)
(k 8 14 0x59d559db2f5d186566a731098d6459d3ea64f6bb3315d9b846acb5d9d85dd95532a6c598d7c58eb22b2a1a48b2ac35d5265a59d5906ca556718759a4959a9d1cb382ad2a51ae4adb29372e4ada9b26634318a594b12ce519669f9d92d998b327cb0a3459d4c37556459664c5499d8c5a98c5c1a8c1e572539665858ab1156c189f598832ac5cd9577234b1a1949ad8b7dcea7672ce2af7730e8659eb64dea73da3841d9d371a2628c551851ab3315253d59cec62ccd7735))))))))))
(br 152
(br 104
(br 132
(br 154
(k 7 14 0x8b8fe85966c515610b675f8a8a16a32cd8a948853067a9d246a72ce598b325e9d22ea39b90b48d4e4dd2926f1722f674f71a4bc97d0e1ebb085a45462869babc35ab64e92685abe45529a2a8c9f42929a6b2446daa91818d165190ebf28650e9e9fa9e1628cb38bd8c5388b146a1afc20cbfb3963a78bf2aeb64f686a785a1e948a30c5ada6eb3ace2f47)
(k 8 12 0x51ca3cf54b15351e7a4f6974f0872e75f2e6838a8958dd9ca3851e2a9d115a3a9c63b18a4d1ca3a9d46bf0a3a53153553a48d7610e21d47672cf47146509654eafca5ace59529c7894cf5677fa4663cbf54c96d9e8ea785d0c51ca328f535387faa64a546a7af91722eb32168da2f731296590b4bd1746ecea5a7b53a885268e293475f90f2ca81096d962b4753c2c43a8e13a51d776587cbd29a19fc31294cde2e4a850d93895f6ce28f0b5f88350cbf97846d4f534bc2feb7652a6baca67a51d1748e5a21f2f1432928650e972329259c5e8ac5))
(br 135
(br 98
(k 6 11 0x274a1cdc0ee87858379454d4ef179ba8c087b1a868b2842548b15d39a3a4ea385afc4a8f24e4519a41a50a53d439a95e16286ff28e28e9610a794e6870b48d0ea715b4862eb3)
(br 63
(k 8 13 0x994a8f6284526172743a9ccb10ebf0bf85a2e4d51d0993cc2ccb4fa0c1bb152555a14f0b4c842d0a37c553d474a5a9e4ee6f354e843a9c8bcdf461379dc744ec5ee6a315a5089acbd3a4d55610f6553855d1c4394f4f4a7cd68ebf0bf28c7f916872ae2a243479e8bf28c39a1cab9aa9e1617655d1c971dc28e1642d354393555a9daa156a31dccb13a55afc51d327f8ff26a90d1d0e4e47355a9e3b4304fcd6424d49ca87659e9212b335147296a8792969da7c25ca79eaae3a09aa7db25dc844f89f9da8e2eb3)
(br 147
(k 6 9 0x9f50d0b17e598bf2ccf2133354f6a2d91671433790b42d262a9e90b0b3b9d1e6a9d242438b327a9a956ca20d232cd3e25521247356a94951c8129eb5cd48348c45a8e16a7)
(k 8 13 0x2ac266baa49475767a9d166d90ee1331d43aec51c4c93b674384ea1d4621d56274a1a5e8b04cd0ca3319dca194b2de55d0ece8706ea2cce50c834394390a93475f84c9034f13d42d1ca7a960854fbfe8e52d028308ed2d0247549a3d8c5767b23123117479085fa8315a48429332128eab0dd8a87342a4287b3d0c069a3a1ece3b8810e516a353c2c2ac9f265b22fc9b9965f8bf59dbc255965f8bf59d1d3a48d3713d55d0c27e7ab35d8875949f2b24f5824cc7490b554e166d91469b8bf21c86157432b91d28c5fd0c8eace8e9d29e9b843a0c519de8659aecc627443a8c43aac0ee43a0ec6a7899276e62927713a5189d459574713a55a1e86bf083b1a961065f883b5d1cb5d2ee62e4909cd6328cb1a462e6e76ba78990854a8c13cd2442932b9a1a9e1735))))
(br 133
(br 83
(br 179
(k 7 11 0x9f10a96c84a190242c543a92a4fdfe165024b69b1d10642902b98a8a43473f94762da4a0941aaa9a504858a94d236c19a890907471069f1439aa42bb34d243994f51d06498591434cce6bb20d0e53c87106ff3b8b2c756317f339f8a9a668722aa11feb194799a0d3e992aa286837f93d28c5593e586caa693321a38ab2656310655a434727e6ab9)
(k 8 12 0x8ea72812a699d1c99a4e54c5eea245a0e8f7326a4ce8e9c8bf58c93a8eea4cd3912991d753f253359e8990ff48d16456c36510a6ed3535909234a494d54518b5a7e467fcf427e4651cd6974f055c867e2ae8e28e9a8aba9c849c9394a6a73d39828643471214f53eff2049fa8f634194b14d9ca533d0f24cc85262a74751d6c45a72409634e69e2729acf5219f8909175f1fe9acfd0e2fd4b48c9ebfca9a6b4f27aa5cfd5623b532469ad3c8ecff0e4842e53d9a96948c9ad3c9ae3e428b25aa8a7a22b7d4753590d4e8f43))
(k 8 14 0x1f91d7f92197aac7711d9f9214bc9faaca3b3a1c18d675d969525354848e91535535909fc8755890a2d5f471162c64f687755854d558b0a8690841d8e5e633b9434bca1cfcaaa3b674393354c43cd49995b54d46c9193399386ea9250ca39add4458f685584299699e975a4961a995c5855650e6a594b5a4949a999c6c8834c885a4a1c648ab266e618ca3a989caaca1998b9cd45cd3539a1c84998a3a9c9c6e92a2f36153443a66ca5a8959cc768ebf))
(k 8 16 0x13713e93053cde924eca3cdd35c4d0c938fe2bcab3493e29c93aa251e6acba98556a6a74ed4343d9c9987922d6609365841a154e584853c8598b9b0d4d1616747bad964e6285c93eb31675b5849baee6b21161a99aa1aaa9d1e6b3d051ea2173479ab2ea62bcab1355599747a1cbc455961514fdcc979354fa0cee13d4ea7c27e7a9350c0a6ae5294ea7e7ab39381e67a90acd2e4e43fa7c2b53926a9f9e9e43566b2107f9c9351fd3e9553c6c9a927177353164231535091b1506af1519a85dcd642b39bc5c6c8b332d3a2a69eacccb13d5992f65d4459ebe2566ea5d0cfe173a89619ed644eaa2ac8a18fea76ca666b1d))))
(br 135
(br 95
(k 8 13 0x28aaae457b146bd97350e9f4d09928d864bec62eb4710763a785368f7b1dc278ee7b28e938a7b39273ba1c4cb0ee658d651462c69721ede8dd9c2de9eb2a2e873512a548631dc8b116a9115a19fd464bcb5d543c9092a68aaad9529428a8daca8d14539b254d955a0ad61decb1a868b25e596125cd4343d9e9b490b56c845aa4a33895a29e7f29c53d432872f3f94f6535b294c85cd06775fc45a8e9b5d0976c9598a94750d4e3655907951952710ee5a9153f8a350ccb53a666b1d)
(br 83
(k 8 12 0x2875946c9eca4314d94a88b519595967b230994a828c249494254a2d470b0438d36724759b297348d3e1a57d0ee2b6289e48145a8c50d5a24d2a51d9c94d2e174913e9b8ff48d4b1b26a9821dd32950e642cee5a686871fe918b72a63aa3b994b0d57f88b85a8c919aa2661695a79751534d252acb067b3514b50d5aa7851a0493af89328c9ed0e8e53cb915562d269a2a44f92651a9e2a6870b9a87727cb5cd453454cd5174311b54b564616e851f4aca044e4c2518ee51c57ef2859e88596f434dcacc5555569e4364a1cf5168daa63b21)
(k 8 11 0x18c9908725e164f58aa1149a390e1fe2aad10e8a9676284d5fe5749d16a30b391e8e14654cf4b393d31ab50ebb15b2b46cdcd2612aad23b735d8848c545ced473726a56c56d0cfe27a4eceea3629152b53d49862977572934791827ca99ecd63acb286498a3628c5ae94f4f4933144cb566a52d3d94894a4c5690a9ab64bb09327ee656c8427d5a958b8950aca8f375b86cade872107f364bbb99599ecd63ab3)))
(br 132
(k 7 12 0x29347167b2a9227b5352417767b288715a5da8e83435395d16e15775a3947b2d257f0b17e7fca4286bf29e16255aa2bea725ed5b1a731b14f4dc5da1681504951972f29ea8d2e92163a7d94a894f85a8c53576a18bba7cbc2c7514a69f4baec8c5b92a3156717)
(br 133
(br 83
(br 167
(k 6 10 0xa3a04a39ec56a861528141a2c3da64458f6455334d493a533f9e9554d696790bb26a59a493f524f24ca549a85d9dcf21723c9d4ad45a8c55552314a95269a1e4a95566b21)
(k 8 16 0x1651324856e9ad542b6aa5551d8dd4c8e95a2b4ab2552d1331515321a389f0f321a5a7e9322a96a7a10a49a7e420999ad564e1829f4844d6ab27a594b455494fec68309e9e4126ad4ca9295b595f8d89351c5bc9d41b0ccc4191da5843ab64ea30a890f7fa38ab9f840a8f6529ab59993f04ccd68e9f8c453502b54182668a5b953bfd1d2751afc94927b9aa60e651c9ca594928e4e9fdfd5a1329509354d5b5f242a990651c9d4b4feaab18752aca48ab27e42586c6830a990a4c2e5274551654e5aa3a3d6c2e6a5d853db39530838da3b67568992ac22cf28715659d0ebb293630a9908ffb3c76be2caad58c59eca13254d955a5967b1d9f8b92d3151492e516a991c5697e8ed94b52922eb5f58642a8c8e8f43))
(br 95
(br 142
(k 6 8 0x2d5434cc36723212c630ee6a1cd42ad5a364ea13391132b097956d94ff530d92aca3c88c7165c7a0428f225adaecea9d7ca38ab3a8993585bccc5ad8ece10e45dad3509925b654596555ade873f)
(k 8 12 0x772528d9674555d97a5c87087b58f257c798aa4490aa643945be96e264a350e5e079a1a66b708a9e4fe812a76ba78a0a9b750a1cfd0e5264f651335bc56fe2a7651414bd6f15b1ab42455259c1fc9e92948a7927ad92ed64cc56d512d546755b8b528cc4a9a752c68307124e94e249936a7b5b10e61dcca9ae690a534f9ad542a569baaaa4fe8a0c5c8af6ad8c35ce9f75155a7d866a28ca1a2c3c8c35cd165cf577b15f5cece1533d45d3e9a28c56ac3532c3352a69a9e428c3d89dab4c697cf856a2c97a8ae42aeea157752eb654294f0c6aad055b492a60ce631e66a998a94d2e73518699d2455ab73f146b0d4e4f47))
(k 6 7 0x4cab4ab25e2ad2abb27e1945d946adb3a1c97a3a51a5c1fd4148d5a27aab63c51a2e6a5cca7a5aab0ce4be3c6186c9346355a2e4347)))
(k 8 13 0xb74cca4c9c0b79bd4ece2e65e13dadc9cab95db4d0eb24dd4349efead12fa18add8497d3c5996a6c89f5ccf66a267594f4aca7aa72d22e7adacb2ea64ed59053d664ead2eb4fa4d1c4eee64bd29ae899d669232c4f53ea724e8b2bc93a5f6518a32cb393d66a75515a22a9cadd354998a2b49aa66933152a4e49498ab315a5791531566959bc5c538a7938954f68659d3dbf894cf4a493294b2c6a8ada992a4d4d554e7aa7aa84a9539ea9e731b27e3666a4553322a954d499aa66e15b53056d66a69528d3d2664cd2a1e67a935986926a56a65296586593daf88b28c8a9e6864dc99d654b11b22b433ccf56e28d535326eb99434cd5a0f3439e87721d4b175354d33d54cfc9b832a65b2a38a99ecd54f1d)))))
(br 155
(br 132
(k 8 13 0x46c59c5d2304be7277509172865a9e8c5152a532c629795296354d5bc29a3590c52a596314ee68d2c62cf527290eea99438e83fc74498fe1fd972351824ca156adca1b2e5e28e97dc51d46d17b3a7a5fc5424e52167538e8952a6ac893a5ca4a596d43d63acd6c4e58ab38b862aa2a3564524d72f32e46bb0b35b93d4e493a39478da5251c9fcf428e8e9e62b2d27b297f8d54748a9494768ea305e63b535268e94d6646a7)
(br 135
(br 142
(k 8 13 0xa1ac419c7fcf4ad5889add5438a9fc909215b9652d66a9313549aec15ab12ec939093d9ab2c6c8732cd153f8cb1f4b2a72554cb4e642b34987d2544d53b45d663e9e41e5264ab0576771324d43cd4d2e265864d4b72de50cb7a39d49aa867f8a8a3d0d3526a7b58afc27a73a993522d462584a547a592951c3bde6b29eacc9c947acd0c2fd3d4592a4cd54456860e69ca2ca196679a994328cb3a3c84a9a8651d67355b8b32a45b91b6d4845493d608b74ccd526a7)
(k 7 13 0x24ca332c29d51ba87797d9424c7f22d4628d960713c916a19fc9ea4d66364b128c9950d4f3526a58a5e3c9354bd32d517626a9559c5c9e8a324e5e0fe7324c49aecaca6ab38bc844585ba4c45a8cee28d4e56c9dab7595987f28e3fadc5b5599ea4ca5ac61fc55e7a93a98b755e7628e5e7707728f3d49a9daa24262a4c1e526bb0b74d6b227293a5ace2f29))
(br 139
(k 5 8 0x9ab65293140f2b749d2c62a2a57a549498a2c33922a8d3144fd2335589354ccc5132a4c552ab3)
(br 138
(k 8 12 0x1cc9388daea6a8b23a2e55a398ad49d4c0ff534987926516cb0799aa3a24f4956acc546ca8e862d251d9a8b32dc57b16e2474585358ea2cfea326a1fcb74c82b4d18ea6448b66c2a883fa4e2ce6a912b69295122469262cc93568b3132a4adc2663a934a826b538e922770a793ab5476729eb38ad2a34fa49452ccc507956add51b89712bf538e865d9c52522b323a196c5172b348d845198a59a3b579acf43f8ad499351e546142aeab56e276919ad5b5787913294a4d972f)
(k 7 13 0x4bd3d16e57a6a6b0f2619467f0b6d667e4bccc518ad9e8d63e82de7ab39989ea973f94a4c3faaa555619a89f9ad559ea52139a1d1c4e6bf3d27b3f27b3559ac43c943297550a39cde42c4a312e721615192b39469534712aa5ccc3f96e99a973da995534424d63794a44accc4292a0d66951495af8b3938599e56e22c35a4d533d9f852ed3472e2b0cf66aa7)))))
(br 132
(k 8 13 0x13b11165cbc0da42a8b432dca1aa67f1d2b629aa95394762abb292ba9f88328d4b1173f13f59d472decb4328e54d3e51d3fadacaa0cb41429fad8b7a1ca54e2232f2ca29e7f1d4a57f0b14eac85fdd543a3947147598ad56421ecb4707f2ccf2b7a1a9ea6197432b6a198abf979112cc59d6d5d94c3c5596750d7e1d454e3a7f8a8a92cd262776542c9cca58a10e21d2a5ed652ae8e594735b87324ece0f29559d4c2152ab2cfc2deca0b7a9a56221e5651430f2b7a9a7e958ece4a998a1435bd4d5db2ca54f1b)
(br 136
(br 95
(k 7 11 0x4bc7123aa3947598b52e529aacd45392e4aadc51895c88914bef6a787928e51a2c97a8e830c320ca3a38972aca3aaa45722424851b20ef6246ba9fd1e9294c2c58ae6a3a529792f1865ca9335172a4c2ece4848da5eb94a42544aa5ea651add5112a3895d5ca5335aa8912dd670f)
(br 101
(k 6 9 0x27f510ea4aa4448db4af923256a35915d91a5e456a2236911222c458a456d3cd9e6b492ba3c85b4f37525f55af8ace1575556a33926b29)
(k 8 16 0x4b490d24b90835ca934b26a5ba5a51d492e6173f173331065c9495a96d2de731b173439264d45aa72a313560a0e8ea5c3c5892a2968a9629f255334a69242d5f5cea642d519f90f28c13e7985a0c51a1e99a5a2ae3659b38a9c3d1b1355ca530baa85ccaea97712ed472a70f4cebe4cd1ba89fc4f92122cf213e95b688aa2d730b1155c89fc8d33aca35434f28e4e51a54535559475b9294d494cfc50ccdfe51c9aa7e830e69f09f5cd2529858aa89f5b543211432987d6c1c55bb1aa29692911aa72c67e52529244b19d8792544fae2910ff4914e3fae49a96e2345ccd4366da23572b73c8b69229307946add17211594696e234b79089327e6ab3c7435485b6953ac86adb559adca61e4a4255b2a49735128e61d155ca922acb921f49b98b929291adcd4235415cade36b3)))
(br 135
(br 148
(k 7 12 0x12eb70f258a7c51962ff2a658c97a6a362dd4d46ecaab95d2dd4d0735bc6d57859397fa9c5093e2735d525fe4863acb16e2154d85afc519472c53e54d5d4989f2a69353949575fe28cff24ca6afe175b)
(k 8 14 0xabd2462971ba97565835516a9d6687231965fcbc45ab25454917f73153a4969b9accbba5e29ea6292bf85d9c5cd0eea29ca1d65ab35272a3963ac93948ca1d66e228d5951cb9a4c4e5161525c5b28791ab2a3981182bb554bc976518e6795bd0c2dd516c8b728e5bd0e721476196f43acacc214f25355222a792a6a29ca8e5b551acafea62b2b314ba89525d4bae1ed255eb36711a54957acd0e6b1d0b9a38baa8683286a48b93ca8c5369e2b7533994654c2e69b4fa1adc3ca4d4e2b7435c462aaab3d345c54fa187951add7e3034318a25c8329e86b92a4598a754b566a284bb28c508458ceb721e86a713ecb9194726a499352dd7e65d54a38b75f9232dd4e2bea39715ba9c9a96e976c8bad1cb79c8515177954d0ca28856c83f94eb73489727c932762de87791ab393cace3b21))
(br 133
(br 95
(k 8 13 0x146246fe555714a69e4fc94d3d06556b653d1d29b29a18bb6b051a2d720ab90a5e29f219fd0d335682cb4345cfe3ab72a661a76554955154d27771c887929aadb0ca4d4d73bd85caf285152ad152a495556d045baceaa98b4da78b4ac249c61dce82b92e3498a812ead12f1bb88ad59682b917956d265a2aa4ae45274fc5aaa49fda63b4729253d15b8858572a4c568e8e96351d8a2a4b18d153d15a3ae529a191d4a6ab35)
(br 83
(k 8 14 0x13f61c28e4e999fc5b9269510699da49a96a4194627cb54cca38c19aa0ca335aa4998f228f355c84acd6931513f176a3d24a3dcef64cd3f266a3a6a8329254a4d3f212dab28834cd41a487528e8da149f5945ba8f415ccb45c97150535a4885292ad3c8aa94762942b918a50af27914d50aa428e41ae4a96294d50dcc284952c68e3169a3168349908bb0b5305429f556534f26a146b751d690a1a78934faa4399063155251ed37313e2e54d5068f499084fd1ca0ae2a4828ee2a0ab68eb9968ff55453542aaa7e535b0a7d1e42a2890db4b893fb28b892b3f91c74f25149f9455453fbc9615e6ca21d6b1d5484295331e462a72351d1cb894f48ca3a3ae6147472deaa4fe8a8a94748d655065aad12351e422354d9aa7e835c93f11b9fa8b650bb9fcb41ae7e9ad5e5343)
(k 5 8 0x24221e7e25d16a12b40bb473faac90a5291aeca3)))
(br 142
(k 8 14 0x5ad9cb3a6a15143abe7ed90fe5cd065188351c2a6e7538d85ad8d4d0955ac6d392e69a9565ae8a832e6739f9672721e4876c8e6518971ce3753133accd434906a29561a4d12a44d6e27908d2a6be55ac5162dca90a9429aa1526b1cd5a41d1456aaa5a90aab439594e52b3fa1a9c5396216367b49434fc9fa8654d3fafa96a79c84fcd61fc8522e86a7548a1cfe52cb0d21274fdccf24e529266949e526129429e54e4fd62b3)
(k 8 12 0x1591aa25eb956d742d6c7350a4ac44a9629f9a92d2b696d5cb7999492b73593acc9a935b1927458a127ed248d43545352e248ea7793c923544b0aaf270913cac335a4b2c15f43568a14f9494d64e2b4a1ab7632872d99a9cb393554c9adc54e5749d9479ae0493aba32cb31677116665d8e6a91b49475c8a39e4912a6a8dc4b1a8f35a49432e5391735d162b8d265a2153918630ca4d8e9a596736d13f4d563a6e06531b)))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 117) (hq (118, 0) (by decide))))
        (redAt (p := 115) (hq (116, 0) (by decide))))
      (blueAt (p := 126) hb)
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 117) (hq (118, 0) (by decide))))
        (redAt (p := 109) (hq (110, 0) (by decide))))
      (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 115) (hq (116, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 117) (hq (118, 0) (by decide))))
        (redAt (p := 103) (hq (104, 0) (by decide))))
      (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
      hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (redAt (p := 111) hr)
        (redAt (p := 117) (hq (118, 0) (by decide))))
        (redAt (p := 94) (hq (95, 0) (by decide))))
      (fact_or (fact_or (fact_or (blueAt (p := 126) hb)
        (blueAt (p := 115) (hq (116, 1) (by decide))))
        (blueAt (p := 109) (hq (110, 1) (by decide))))
        (blueAt (p := 103) (hq (104, 1) (by decide))))
      hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1.result

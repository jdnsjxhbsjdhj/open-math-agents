import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Port of the identical innermost-pair case in PR #352868 to the parallel R2 reduction.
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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3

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
theorem closed0 : ClosedState 112 238 (0x2000008200000000000000000000000000, 0xa8ac0282080000000000000000000000000) :=
  (br 125
(br 159
(br 134
(br 147
(k 8 14 0x1592a2a31615659a2a559a8e34554b590d976905292497b2ec257465b067b29092cd93d5557a55597210d5ae8d5a88ace341b6d72b27a216b301a285154256d6cb95e98b0f627c8729d4b5f12152832e34576d6acc068a6d658c6929b4aa5510a52f975bec84add155f810ad548ad3259a9492915f5d65221662a95440a9c6cc786cd518b5d4415f0132662cd0da63457a17126a93d2c6b5cc6eaa90c936b06d26e4102ad80d84c3b364c4b0e3456841526ad6694f56d6742c04db6b085b5cae8a24c252bd2e4e20c2a52d6379b55b8d2eb7715a29aafaad2e43651729492fac92b2b2cd15bb285cd6ed701518979836b55497d642f4c14fa035bb49652b759159c6a561614e99b6980dae8b2d2ea9797f68ed25fe422035f1834dc5880aff61ad98d14d40da6c749)
(br 83
(br 187
(k 7 11 0x234649214bd4a2fa2c4585f97cd64bd2139a0480ad20d2c9095a48aea503b8af1646692813984693164dd4969010eec988ccc3056764d246e1d411aa95fc0488a525fe42c909d4094abb2f98c90866afe0212ac140454b344659a732bd5a015265a2b3623314a4578651825285f6e225192caadbfc85929314b908a5968b1afd221652928b2d8082d9232925a90d140aebf226d232cbd7687)
(br 87
(k 6 10 0x5857e58485af9dc4095c4a99aa5a1c64a4c409269712f4084053a812b895cbeae0d68111a25e82a75024b0a96699293d397c10e7305dcbd454392d02a5)
(k 8 14 0x13f112a618311ad842d9511c395c8092d446564ad7228aa55d848afc88aee96404bb2564052b5f8a95d97ca5428bf099cad0b65202959014ad720b648891514af875dc47668722212ea9a28816084fb04e60575fe9cbe0c2b3a4c63094aff4e5f17616d7e870a5a285acc681608255829f3985d97ea543901222cd2fe34498b91f8ae15c60a7ce613c54afc324eecd25851492bf28abb43ee4b22ec3054a2eca96aca4aba232b2b619b5934f6ba288127d832db08bb1762a603291052b4bf40821d77453b8c121d3f2d2ce2af45accad0b8b0ac9454cea6306be19ac9d3c46622ec12d2eadaa4998d548b065210b6523260c445650b579588956c4b96b44c642c96bb09755650b450c7afd024fb065b63)))
(br 75
(k 7 9 0x2a494b2cb954449ace0eecb258b3ddc11ecf8b398b9a7dac2ce9d659224a56b56d8c334adc465e15957854b2d7e7528ac2ab65a222bf27c889d432c52ae70aa8ab643550bf66a5244432cbf498b9336238517e5ca065b01)
(br 67
(k 8 13 0xaa9f13ea11224fb2c1967520546b928a10b012495d4892b3160fa454a10a6b202d9ac649204124878b12b5ca02b187d52bf05c92d5fece5e294cb2e68abb25214a42da4b5d16564ae424044fc842182f8da81172a542caeca2536948490d6490d14172a9153455da56274cd80cc6238705cc4642152bf2e65a1115fc8494d8d22335291051d45fcccd22d363a2cb6021725fca4152bf2e65b45172658172a9d4acea55fcbd77770ee1d501658cb2452b5e8c6cac3f10111f2b3aa05722744b53a52b2c5493a1f8514bea540ae57757)
(k 8 13 0x23c15a8f1425fbba4c5c85ccb6c6a30bb326ba5c847b2496a42935682fb341cc8e47ab41b55ab940895cb4ad5e866cacada332d12623eef210be3dcbda2af19295894a42495d8b0b1a9325933a78a329a81b1856c86be17e5d97c5d94763378ad2ec44af53e066abcae14666c049556cac569465d882aeec619a5711a6f57cb4568af37c86ae2a42425fcd86695233542c95e839b3501119368e6cb066e46429556a4c0be93809521263756afcc38449532d4868abb11a2f9014484e92a8913ac9234de0c9c5edc1223b65a03633dabeee77)))))
(br 130
(k 8 11 0x2c30108927e5b3115e2d4e516ba2aa65b3d02d99489c29779ec7c04eb074b3b4fc6465e624c519a2c842ee622ee8a40447e02812924a92780a3d52bf0b5584609654ed93454f853b54aa96598836dae03455486096b3b39632025a268a9e97598a9c2af2da9849dd68b018f8c69512b72d2cd64acb2425d5e25e3f5512e0c645a047353cc4227364ec4dc683792629d93659888c9938db691f19a64d5eab4590ab4ad9478f8abcb42d32796d850247caba8e56c49a5643531579692d93d851ed1)
(br 114
(k 0 0 0x0)
(br 150
(br 144
(k 7 10 0x102b903aa1d732b1969f14521d96bb02ca9e56cd0752ed0e6883aa1d72294c153ad45b55ba2844abca35c81947336d14a9adb77089a2d5cee5145cd544a6da659738513da2967c6dad2e0734093e4b12614a6140abc59f1a58a973b2ea24d522641265718cc22d4e7b740ddd4ead)
(k 8 13 0x9e9764ac12d0f615caa42fc35552a795b34509724c49ea853e2b69f2eda2b50d0dc50ead96927b29389692ee4baa529659670a9aa9d572bd081a2945668bfd1c9d99aacd5c2b4db676a8aaab415d022b526438f6b56883456243a8e53ad53e4bccd19a9e89eab6ee17656a4d771629fb39dc13acb5d8a12e6ce2d311bba1c6593e5ad5a9709f10223d6a571aa8738808f8b9ed15962b41ab69369d573475ec6412936a8c2e553753a863652b29b5331b1595474b1524fdd50a51c9f0b951844dad7ea9a29452a62bc854eb442495508b45409555146668a494eaa59a4e424cee4397221d7e4f8b8aa659e527706b88a1da27b25250823eea270ad94893479dc47972875482eaca494ec2ef293b90f67689b56b01))
(k 8 12 0x10f29129b5d142fd6a193314a6b6252b50913254345a4955182a507327496324cb4565c44625126483252a5dddd1e2949f2a4464c9498cb54ab415aa932afe8a2b42b71a93256bf94c84889559092140895c44c2c653a47c5398718bc392c9c8a764edd27210124ead18c8a9266d113354d94a588a767a1953b147a0c7c3190e21d52685172b0e928450a74405964c4ee12f01539955311132324874a864a4c48b2cbf5ec6424d5a5e8f3126438ad4be6d2a05757d4e8b14a64864ab526951261b8933b8cb4b8c924d4ea9328e913b15f1f9381cd2a893bab50321a2b345c887051a059a635f82fd433d458b9262306c73d0875d94212bc6d5572a90a4cf5425caf62233456d343054e5357f4511258d4928f3ba6899524acd5e8a8b19a51d2b2ecada2af632d5)))))
(br 96
(br 144
(br 134
(k 8 11 0x5dc95a96a70225529f13d52a4e6614b4913d49af696d7153bb9459588ea9c4cd3d53ddc5e8894f526d7a5d5c25c5db5d7a25ca894ad708b08b544777f6bd2d274f17a5faae5c52e12ead13e8905ea2d4abb6b8c6d146bd2c22cc698d4b7753cbc05d56aed7a10351087a36589512ad70b3afd3d6ba942248eafe96a714bd187318c20eee672e61126d106a9b29bece1134545ab42b4de254a712aada5a7d2727)
(br 148
(k 5 6 0x35c4ae8a49eeaad059f1aad8fcb42d6596bf3d53d5b1d)
(br 162
(k 8 12 0xbf1129f15abb19a96a042ec9f23e93569ccb595323c5e9e69ca963e27c8898c3193f6b0eaa597a5c23c04d56c971aa59d89da952d17414b259da5aad052a2ce6cd9780ae6552a2c3991e95171a6a5a818fa9c9e9bb13d5289ee35975327f262b4bda5a9e11132c965ed704594b3fa957615347d2d262f55322cae0953a912a912a4597a49ab42b4eaa54b824d5a15f569d4969954a8b12632cca1966324ce69520a8153d5ca588f97abb0e6932928fe8d160c617abb4587349e6c4f4c6b5882ab4bd5ddc6ce34e3f23a6f95820ab4499bc4f63b4b3cd3f27)
(k 7 13 0x8eaef3b05f9ecc920a6364a939d89e87f92a4e96d753c24d4f1f0be49495cf67617c2973d529ec9ea56636bd5c12c52a4c56a5424d5a9f538d0ab44263a79cf6ae67c2b4a52554f57958a7126ad0a749a54bd8f9cc15ab5d292d29e9895b1db29334ec9d8d7a7a3f3182a04408ea528a75a825d2737ab43aa964a0a740ad63ab9))))
(br 134
(br 147
(k 8 12 0x1973d12a5fd244f6a22b4cb94ec44e97a2760a29daa5249eb254a11e12ad749aa4a493d32d92a508292a93529969f3692f1973d12a3265f4948da42cecb9e822eef3da8849cf69357063418958c6815385dea37363cc7949bba5216937b5c4e1ae6f05fbba9c7767498cb13d499ed3f3329217f49d084fd46d613e98c1424ecebf5d89f179b9e8c4ad25925ac5257349905525928b0c9b092a9f8e96b19249a2c4995156865a049353d9c15a93828bd24d2a9fb885c8cd34dac336d6852f65745)
(k 7 11 0x1af4b0adcf94508153aeeee5249f2ee20e82a4da422eef5722227d67b5d15af2f1672a71158d4e294a723a2fe4a496ce1e4952fea6930934aa7dae19a2e34514f49b38bb2fddc25cbe928a72237b31831a5c408c6a7b396d2553ed79784297a49a5ca489727d7a5452910b1949b5e9e06f6b8fe12ad74991d35d2e2ec4b12ad71036353da453d2e4f54e4f466a0b2da9ddeaf33))
(k 8 12 0x93324534ac7411d349ad2e4451d53b544f52f849020d66725e522551e16227b1d09339c952b09a995709f4ba5f092ce4fccd270ca4793a9789f2752a24e9f58d2466a3a12f1d998672ae970953352f1f84d4d9625ea5c644668a28b0914565a26533d2522c33d2134b47c941b49292b454a696275631d13e274d65889ec752b49056cce3a163250b192d2e13536baf45689ea5e8b6b849d5a2b5ae8b37835d0a631ae93892a5b4749cc68f0b16a832a3a8d05cd163a8156a2d7e027a394593ab42b56227b1d4ab5d3e0abb56928e840935292944e2944bdab49c9a2c938b4d5d2a09a34d5c356ae3f0abb56932f2f8a547452d24951398c4449692a88a949d92958ab64a2233d8ea7d4f2b)))
(br 152
(br 144
(br 134
(k 7 12 0x1650592ca6f6baef3352c35c526f6a9dde662924fdae974f033742648d7528ec9f4ad5e24a9f1af7b658a53257b2f0c9548c912b6b296a8d655a192ad192ada2c37a7eca56c9f4ac4fdcd5e324a5a498d0b29f68d964acb2895dac878d0953b917772d649516515254fd2d7b27)
(k 8 13 0x14b127a594b47d2fbd8a50bd93df517250d73696b62e9f1d19a12aa735ca58e693929650893349ea96778711d9dddc0815ace63a0db3b8293b92b5efa13352d26d724ab2a7a5290533512a76485ce1c458c6973879db5c5366777a7857296297254b73ea720a9697154569c9af7778fd4c4b54a08144c152d568b92b40fccb255e892a9444a3e0e68bb2a5a2264aad05f5d67a11fb8a264abd36825736512fa92aa24d4f56a177a9c7c4aed72f093a4d5a2a4895f8939558fa4c8f916a5539944bc15e65a265e87c3854e3e9315a89bb856e8cb5cac2a2add1a4c15f73d1a568993a059b45))
(br 147
(k 8 14 0xcd575490b5a068a19b6b4f5aa51c3368b6b96cac25456d94a1495522cb4f52d9a2b34b5265a292a92caa48bd524c6d971668427ecb6b4ed442574f546cacd0bfd8c5693f5bac84fd2c20d8bcfd46d72d5185cebe4f6caa93422be932537d094df6cb8b54d44b2b36662d75120215f014aeca4ac5095f01448a764b341752a52aa24a57a29e53d51ba8db6b2a29ed66e62d75109f4ad0b4fb28badf692a92b656ca910751b5cb6d22bf4b1ae8096564d6cb584794b5f45e8c2f50a1928b5453a2b7652035f2a250dad529f12d07e43b345e8b4e7e5b3db5cae8b0d)
(k 8 13 0x17d5461a4ed5109fbaaa428ad63ad729a4748e88ea1da2cb526f62771da9ddc47511a993d4748882752b5d8eb44549452552622488d4d5f0d3b88709c216c625365446ee49529445125154b0d539252a29596913b5d36c745453a296aedf4a2c94bed45530d6bd7c82849aa31d1513373a51622bda9a923542a2bdc8c76574720a4e8d70974ad1e3a28f110a7b5d474a8b95246b9ed6b1d688af4442952a2fa9c4be222945f53b56573912b5386897b53bb8829166d13d2e4a2ad2898885fcdb1d16a52d0e2957e24cbf66c45a3531253460a2ff5364468c163b491735be22087a98a5c2e7efe564b9959b7c441464f96f3f6b138b98bfb7c4402a4b75343aff3f6b21cae8f2d)))
(br 82
(br 173
(k 8 14 0x12e6f12e29caf2d8a74195c94a3e53c86d5c29e8b1f90a4c02b5a28593a8cde51cf335d0e1e65f27a972525c9e66bafcf61fc539cc5f9bc649e649dae5f49812f2857b3d2fcf697039a1b214a8d754893b5ca3a5d7a931dd9c35e424942f4ae15d933d82b4e6932054f21af9ee175969095ec968e28f2d2ee0e6932054f218fd4c5e85ea7657568239bc486764864e570be29a1d7210ab908e298753d87bab4aebd4b8b90852e64e0ea39b34b99095d4e25c90a9c5152990815dae93c861a54b2468ac4438a592790b5cae24ec924215e4ed72faf5268b10d0d747a1b254a6be4869e0ad16f3e6bc854f3de76146bd021e7a56c257b25a380ad6bc865b2917a17b4b90c365e146bd5245757b29414e5052d7b3d306276a6904cb25a2c8456826abc6baa5924b4b0d144a697215ec364e9f)
(br 166
(k 8 12 0x2bb254b42ec2868a89928b1c96a654e930908f4a6124459a555494465a2a70949e0ad13945d844c9d63a2c34a4aaa728cb2f456afa8b9283cd1325a298735cb3a3f2d3965224f6725e1675fa4e4e6f093b386bdee662f65f77099a26fe4a45c956ab4b868f755cab94f2ef574a849ddcbb90cb16bccc2beca8893dabd2cc58ae516eea5aaf1fa9c843353928f2d8892f10a5cd161a172bb06f86a3e55e5a4d10d6baae54c72ae6768f82e563579696c3a525a2855d126f86abcafa4ec68bb8faf6432b)
(br 187
(br 69
(k 7 10 0x54e7b1f066cf45271aaad161b2721a2f61272ca415abd3461227abd888a2c9c2e54e1726d5dcbe1b2d0a72c4b917397a3e167a2cbe5abb2685c8bacec9d95d5aa72d829d5b454a429d5b0d498d12926892468dd49797268c444b867498832bab57b21)
(br 49
(k 7 11 0x41419249ec6cb095a9ab67a0bf32d133d88af4252bd84a0a1063d4bcd796b44e5352515ae53d5d9484cf5266b462938db3cbe5a14f3d524b1e8c4be7a1772fa4856577735ad61a2d9e4f0d12f968d714997cb4e59493d27a4f676d71059d89323e7a95a982fed7a9ccc35e674f49c2d856aed7a554b997f4988cbe1a29697dec14f9f8faab532ea23f2fbda9617e5daf49393d9e8b21)
(br 169
(k 7 12 0x32b5c9729d065727a1459e9a3111af0d96872d14d794872ca488aae083d2b5e670d90a4c1ae571ae67498d757819c57208d732a0cbf4b9ec1ae8f17a9700de42955396c2554e17b454b9ccbf9213ddae5f49858e8a4aa5c9094b96b5cf605ecf4f790b5c8688499a5fc44aac857a72d14ae3b27a345111af0d968d139499c36520e65721c35d5e7b10d6b8729c4ad4aa4e4227)
(k 8 13 0x10d2431f4cc1ae832b87525c86abcdf2f1ca298e5a284b95c6f97ca4798ce5382f68a6ba4cbe25ca621a6593b4ccbe93021a976b9e65397a1c35c871213a99d7e25ca62669328cbe7bd383aafc435969313b4cc21b459384d2614593a669328cf65f196176516ab275f90c3d8f31e72751d0e53c58514ce0da3ce93272fa4c29a5c909caa73982a4e5428cb4b9bc0d7868955e9d4b14b9ec4a86b9ec4b68e734b92139493c34de1aebd3950d2fa4c7767))))
(br 194
(k 8 15 0x84c9492c1458676a389ed1c2253da3d16a612f14244b2e533d28b2509488792d8e8b5352612bd109949278292723f051579da8e9ec465ad106b9531465fae68f2d8894f0a15d97e28abf43d9c15d5f570a6495ab2719a588875d9254f82db552aa784cace50aeca6960cbb4aa4b4b1acd9e9552d6a91122250a2aa8954d668a14b94c9c2ab6b9496da0929a59571538d041aa62355a2cbe5b0d15f08b56d5c9dc44cb9284ae7757116b3cbe5a2cf2f396520daad0c91b5164f8b927a57d1a6554c942b52a22c3392ea9328e940b34e5a28516aeaf4446b95a5ae8b2731a224afe8c444eb8da2a9f2f10620d5e28a9313eaf92d2e1b21)
(k 8 12 0x1a24b417f2ba28cb94cf57a72c2428e51e56d196c442aa94cbe5a72c84149b0aa6d18f84ad2496aba39b46430517a6354f9786355597d2e222aa28aa4dcdaf2f968b3890a8a8114588d75af5f32e2154fb389f10a5e88529f8d2694540d9daf2f2c6a78a7cbecea9890d4e5757998aad152d4a45568a4be52851224e99a515292e9454a54942e745db5494a8a3462cecb21e342bf226f9ee24a286bcf495d16d620b3d32b4916b65d565e52d6325b5594d864f0d)))))
(br 75
(br 187
(k 8 13 0x1053545c88311a23572d714546ab65e2042b57e9318f3c863c6e932e4c75715a06354c45af2f99c34e510d5490d568810815f85e4ca9356d1455d5b0d66854cb44ac34e55cc8421c4a9495c98e3a25a870b9a498e322ba2e6931d0b9d9d0e2e4c719138226433d4344f6429dd5c948ad284ce58ce5a8d34514e58cd1c51e5a1ec2e6ea4198e5f6b2e88c942750a12b8b931a242bb1950a750225b472aaa39af2f1424386bae4c68906d1433341a742b8a156cbe077a2a8506435550f745659d62215b2115a6bcb44657e5089135eb65f0fa44821513532c4a35f92950d24a99524e945355422bca783b9e9ac53e1a32c855a8311d9d8a9c7ca9d1e5a4348ea1b6528f4599b2d26bd)
(br 173
(k 7 11 0x35432cb997c34e503b93e6f2528fa4d5a2b57e1166f0b137c942b65f0d39572296a786f8fd150d66c8447d2911e9492635e2211f9fa3c96124648886ad1e321969f35c936913e0f64389c9fb3a8c22353a3d149d91635c9321ecf57969570936ba9f4b25253c3adb61b2f09356945aac7e42bd)
(k 8 14 0x94a7d965cab4126ada2b34a8a8a12f37a96b990c34e52325161229e1f8aead112a13391fa8957b5850a750212521dae99a7757121476674f11d2bc7d262e444b5c2bc7e2212d8c884b548f92d744765a11f8d55e1349a3af4829aa336422a6464465038f5cccc31ebf2e6674f13e1235535d7e59cd75ccbe1a72815289a3d24484ea950fa2a48921413b0db699506a49334852ad71474441b68a75355064a896dac8fa4a843b9452328e911869d6c228f1d428436ce4347c44a165a2564225e9f84b2c54e8e25f2d2ab214189090d42cb5ae72ae57b69)))
(br 68
(br 180
(k 8 13 0x121096a3d0ad10b910925899379094aafe56d510196a4e0d593cf440cb5191ab099595590b344f52b0cd57cbd2a0b5d25765ccbe5a10eb2a22bf1afcb9aebbabc579aea297b0bba4d9eef2f0f64990e526ce275af4f31e5f5725f5115d92164d5e6613d31e774ad9aaf1aa0ee8732482a053abb0968afbbc0496a9d9a334a94aafc4b5aab993c343465a5143553a1ac97acf4742885ae8bf336572d8c929122d508f9692b9eabc27a8fa3a7ca486d4f68aa18485deaa3acb44aecaaacf6425844ce222ff3349ddc3d927498a7a4d112224cd2749ddc53731775492649c49eb7290ef77579ac2bd9a0d732d5421a96755493a8186af4e5)
(k 8 13 0x3441456bca67a55c2b8bf43d1e4abd2ae2f692415a258466cbc55ea22ae933255966cf4565922b2cdaa86055ac92e6034586c9c688564b993c354617b492b30da28d5434871a38f1a25ea2c2f4b9868a324da367abcb4e5167a084aa9cf733e8f2067615b25395721655567abd9484face8f92593e6c2bd778f8acad79d3348b252acd9c9f93d568a2ab3d192aad14a4a9f2f0ad446ca828b2d5c4fcbeaa29f41bfd2e1b210589024fc665a2af196a843a559a42493c15a21254515796c4424aada992fbd892d4cd5ab85c4ced1e4b5da2c257a2ae302aba464f5122210b515664f45869ca13ebd2b417756aaf1f499cc4b6aa8112b5784fc657a2571906f19a9339c955b4509e9957a72ca424a9312549afd5a2b54b5ec349297a2b457a561a72ae6434d))
(br 61
(br 166
(k 8 11 0x5c8d74f88f9fcb124d2ab5051522a15f89d485730d39454d9a21291334a32857e435722729510acd395055893913f2d25a5263abea74b9292728accbe5b292d640a220961a676773dd27535ab4449c6b8b92a919ae87759cd77d2e847d27267b73bace6b0d157a750225a9d88872a5b7113f5b24ed70d7868d7689424345ab44a114ca48fa431913e55c4ac9e3a7295b11e94c95276bc243384edae3ba991635cf721b274f9e526bd)
(k 7 12 0xb3ab24855788a1c92a5a15eb524abd90b5cf7242a7ace27a16abfc9c854f6b80ef0135e5ad10bd5cc86ae7bcec5ea1a7bace2fd1617a5a962d74fcbc344bbafcef1f1459083554592d7e924a417749af4baabe7b0ddb8a7ae4588c95e9ae932921afa390afd162f449893514ef852ba2be7717ad749858977549dd973d093244d790afece0a5c3526bd086a4d7aa100dc9e935eb2d3f27))
(k 8 14 0x1014749f04adac2d6929ed1e3b270b96a919233675655a4fcb44ae8e252a12e6225264e444a3947a4858d9e571996846502ad14792a8450d24949aab112d409428c96728f4b92925284ada98a1a4a4e12bd11d5a91d6685ac75059384eea6cd11f23c8156963058488caf4ad093579462eb1956a1458959162b0c255b05027622b94a7220931da49674a443ae632b596b44939190874eae68b0d3944f6ae5ad11958ad127578f874df511212a4a4d1e40847e32ad0bd1024ef3655e5aad8cd968a049d953d8cab61a39455d2713251d9ed688839532811cd944a95749c4c94767b28991ca81d0984929cab15c8bd2b5453942eead499462e6fa15a93b3ad65321))))))))
(br 123
(k 0 0 0x0)
(br 124
(br 92
(br 138
(br 149
(br 107
(k 7 11 0x2dc12d35d356e1acaf81f4d74f578fc96924409428555a54216764f62217f5f96831afcaa0bf3fa349797e6d40829942870925f82690a630fe5343d7d2ea5156345110ff1216e95116bf2a85f9615ba7442aacd6bd)
(k 8 12 0x4f54f1595b92f3f322908a52be739ec9c53d6e2c6a7d355f939ac4fcb4d3d6e2645956ebd159af9d64e1975592d61d4a9708146a9c5e8bd4f6be2d65b272c94f12c2c96fa727e908a290aa797e5c4852fb499114f2f2773dafe1caca7a1ac9da06d214b915653d96c9cfb7913215481af853d7c5514e81258bd1548125d0627b3b2229dd7c4fef29ecb4b21195baf51115fac8a30b2ab93cb4d76707d5b887099a792ab7358c3a1c4ed4aa718729e772f1a33fc4855a1cb71113ea9453ad502204b2c84205112ca952f5504d439119396e0abb3888c9c7e87cf8b725a46a145f9b4539272bad5021615369eb721d2ea1))
(k 8 11 0x12d46459e3229cb759e7b2f30a5a9739ec9ca7a7e12952a9c9fade5e12a992f42954f251a288ae73d3ad54c4aea4b5469089da9e5e504a796e6b1114851a5ed564a146b992f6717b5189d538954b964b996b4ba84b3848e9ebd5b9ae7ac913b0979dd3c25ad136ab22957e90c9c53f1e2f58545cbe4a5ecc7af72317325ef691d3c309731910934f27e3d67b48a7e3c63e9ec9d9e8b2f13a3052a3184e8ab4ada5a2254bf52c9e7ad7))
(br 106
(br 128
(k 7 11 0xa6cc493cf42fd1a4a5279e8b2abcde25caf2ce50c9e960fa4a887256374d2569485f93cf50b451324c5275185f64ea33e85555ebf46ad49d9424f6569493b4963629ca11436d1433d93b0446e8a49c554db4f579259d8abd152724e2bca2a1eae7dbe84c85cd55a79f506a10fa29e8d488aad3d3136abca7898ace6d9a845a3cee9a056bea8449d575087d57a76610ee0fa8d5785950a467b21)
(br 149
(k 8 13 0x28aa11422a2b5aa87d2cea1a2c642fd3da8965a2cc45152227b51af85a96525b4c9cb68226aadd518b722255d3b4454e4ba1c44443df4fa4ed456ea8ece123552224451b7d08d57a236d27688b757f0913daba222f53d9189dd3455c9d97d5ed1c97458c84eece1bab550d349dcf6d2102285112ba9cb72ae8716521311a3aaf8b18f9f85ee3e8e426aeaf0975355e2dd7b4faac8490921408518c459d2132a0cb588729441912a32e2a7a392e6259c12f8b2bc87c9825c6f975af3f4726a316630c76bac8a359d2184d5c51ad2b3c9cd6215351ba4ee6a2775942d942a5ba25d6742cf421eb2204ea204aca7a174b551d5ca6971a2a774725e3542554aa8a72d6d230890d549b8d1829094514f3f0a329cb8d1559cbd1cea25498c8cb530de422f2291cf4b32d)
(br 100
(k 6 9 0x7d30655850a14b5ac955286772d25e908449b6da484b2aa21b48544a8e5b3121212311be9094851a29690c2490ad65b2513b50850891986a2988a3d153b88cb50a24f450a8ddc8a37883a5c85233d)
(k 8 12 0x13b4842d6e29dcb4484bd9684d4fe77451531bc94486d628a4d9fcf49f93f59d47968b50a740ae231b6788cb67625b114868a15252e131125e2d68f21928c8828d42a988cb42a69f219ed5498a9e23367978a14c4515424b663199f8af24a2dcaf2f6434f05ecc69f1b2ce59c88d165a14f2d6e7254c6432f0bf17b2198840d645ecc6333faa97117a1169f2112127f2da693f27e96af68b192a65285e95e3593f1654c1be04a5bcaab2506ec461214d2f4974510e58d3fce842af496a39685793c9915550d34284c22dd52bd90cc68e832da6eac610f5f0a2509babda386052993d8d47a68a88a5a14af446137b17a5a91ba8a534506edd57a33abda88bd536cb21aa8aac84486aa631162434754c6e948a7242af31e7c3b87757ad64a16bb1ca4ac9519f96394c9c2d7319f9311062dd7a17d5f4faa85edad7da3c867a91))))
(br 110
(br 149
(br 152
(k 7 12 0x266cec3a1c2ce5d43a8c4b4b525345529094ca9c14551a1487a3921c3ac628a51a167eb716a42652439512caa4d14a2c25322a41750ea35e8855c490a045167e3bdac52861428a914685aad456e8326a544afaa309486aa5268a2142c6e3892ab110b7399479196b7596964514b5146854c85150aa35e94516b9129d5691)
(k 8 12 0x12751e5a28f2dc8afc4fc5b8a5439635751e5b5917a55c842ac21d0ab7968b717f47242486322d72196d5e8a2ac4f6aeb7848a2a1ca32dc2d565bfaae4e6b2429a9694668a0b736abe4b10e5e9655ba0e5a1572d043c857a1ce5b451455bc2420e8a55c9cd62d496cd455e8a1742054e4b9cc28d4ab596e144b9114eef73d2cd9c44462caaa7af642214b524a58d14ab84be3ec73b9684ba1c2b90ea31472da22bf27a1f5462957e9929e4f521abaac27a871478b27b63aba9eb784d54939674a68a28a94adca2a1c5b92e21c4ca52b7b3cf612107670b2adcabb3a8cb11b1389098890b3d9684bd3c7529a5ad61534ab452d642a1))
(k 8 11 0x8b10e8c8a592a8c1637945892a950ea706d22c88a165a4246050a908ab848cc52ad64b550b593a121bc8752852aa449e5aa35e88c96993aa454c7793842c667f2d05393c256e1739888592d7c17f2798a642a49e262a921d7ebd14a1b48505835a140dca55eaa4762a451632486624b49e7eb7a3884ca42a51a5ec843456b2510e948b50fa5fc25322a443a8d7a1dc90a045490b515bcc6aa8314e28b4d494ee4862228b19123a28775a823a1c9790ea728d0b314c8939ec8726492aa410f4790a8d7a48491cfc2d53d4964f631238491190d555691))
(br 94
(br 150
(k 8 13 0x464b6d5c5794524f2f58d7e51632097795564b471514450a59e9659d57aa975444888853e842e2c39d9f631913a3588e5fc968e10b65147bcc964e032a8e4f632422cf6310cb5cfc962fc43a8ccb4798a0c559271fc49c7e775184aa745253a49d46855bb24438518ae43e26aea38b5adc909232950e2a33dc4d5c4e8c5a1c43d9efa10f67cbd1e8a242d3dac5ad6e2950f6717e20c735b83264b51d9cbf43d1e6255c92b6e3116e10ebf2de8a595466513db2da64f2b0da0e230aa52ee342591643d2d52112919fd4714a874e892a744e92a1fd4b8d08710e83548ff4b13a21d4a855b84ada4448a29dd4755d3a4b57821d166d089358a543aa42de8a2bc87ab8b1b4a1556d7)
(k 8 12 0x54458d238c850a62a994d1448c4be9f735968a0a96bd165327055aa84ae34a5954a391158d15222624c54f2ad542c38d50aaa328246d6994448b4536975045a7d542474508ad74c9b44a8454454da587b21d62915f838a0c6b906432234b2566b9454c42de9b4faa954419942348628cafa59d5532124e2f6b757caad1c5184e92221c0844d1c9d09da3abcab3184e9654b27a29572c4bdd2c4692a2c46d296a90cee4578a39af611af4b54e7e4325))
(k 8 13 0x4bd2c28f2d649af8f1937b1574f65a12ea3cf4fa2c4abcb6aa4b5af2b03ea164e1f61235d270a5b5ebe57e8f450bfb17754386ba1cb14bd5e5a13a1f50b27088cf4fb09073c7893b2434b5ea624e6d2af5535c6bcf6572d19ee48491a1765a444acd1cc9342305092d29ecb6be1827541de410ec14467b8b3e92925b4725a84b26625a54507f3493d1fd0a4c429eaf472dcb5af8512b12b36b051196821d8231f5f3ad1c2bf3d8494796853a773dc5cac4262258b24fa2bf47276c99884bc55e8fa74386098ca3a9c2235731a5ebf2d6be7c20c9583a96380db4da4ea8c9596d27602af4c89d29d920852be032755828e4ea508d15e7d93aae4a14e29d2741afc4ee8e1066f93a8c0b3273793b49c4c64e3f3b84f26b2110625a8d4ec914e164c906f4a9470193aae5ab5)))))
(br 107
(br 94
(br 147
(br 146
(k 7 10 0x4e409345d2ebb9f0b7968afa38979632d122a9d2ebb572ea2e347abab612b61a081dd62af0b1d1afebe4c50d18f45d3e974505971e770b2a4f2f531568ba5c84498a5514a292a54d263fc495758c22ec6a5a4ca794b3b92155d6395adcd61046096379079b694a1e522d10412c68a215222a6bf529c4488912727955965548c1528318ee93589f6bb69)
(k 8 11 0x17f4916d4a85892b75a4cb4292276da4b16265a2cc45796e31e5f478b72bd0616345256b388b26d6c1267952d241dd6e835098f2ca8305898c8fa28c11832d52db46dd16b3a575b3e83068a65246b2da4528c1a2c542654b2ca91d84f224cab51d1f2116245a57394acf442852cf5494e4f24f5524549e92fb9a949223ca9adc1e54a2965e215614ae24526a773ab89d05d4eb244457eadaa44e94a604a55bb068a254ba94aa29644aa141546bc1a9e1266bb4d2d230d))
(br 138
(k 7 10 0x1577b9e8286b73da2c8c5fa7a04dc6e26772b04971f3d0c690a9f9ee7e461a3952346b0bfa4e7e574f2320a59ed6d4224a55a142bc57cae9e792b610eab30282a7ebe490e2ad9613464a6db48a7e7e4211a3067a9510660c968b2f)
(br 150
(k 8 12 0x4b18d50849625050872565612a2ea0e979f4f9fc0d76395a776918d20b972daa99054fe7e462eb31434a0a6325a5d14223259093d2224464a9e9968a2dcadaac42a2ca4ad657492c16b629285b9a7c58e1b67b4cbc1639f24b4b98891c941637192a348c84fac64b110950c1c2c972656c58c973f3da2820c71b6e7d210a10da8c9c6da2978509faf923a9e7e4b452599f2b62b745cfac73d0833a94942c66d34701639f4fc94ca16233f25436b69f59e5e5244f85f2226b55e7e565fd255442fa565fe32295474164b859d8a0c3494aa33d071a8982544c125d249593e318d613e7d2426096265a3c968a1439f0a568a74c11423453a12b43a9495608b490949248509b42325d68a753e2745bb06cf4b0a997c77498389b4388654aa753e12612d126d12a9d57ac6db57)
(br 144
(k 8 10 0x184a9d6c52d3e8324656d53a396d14bb69865e710bf858a4edb3bab8b6da65f19091654b2db4a9929add16965b4a29348c9543ed767628a266da4d20c5b49a419f42448a30526635753ca569e554aaa8a4d0509368a7d04d53eaa98847aaa7da2a0cbaa8a95a3cf4a29059d8a2a775d28b9fa589523c9f2dc5a5625969693a794b2aea5de48889f49ac65e0fa4aac48c89ed16979f15d596960e26d57575589368f25)
(k 8 12 0xbdd24a3abe712e6554514a2d5d3f73978ada86520ada7f0e0bfc5d2426d6ef75f14531614b45ada7f0e0fb5b254bf81f4c777c5936f747918b197b98d7d5795cf48296920b5727a14a4d13f57c6c465e34607197db71b894c6570d25652c2766323dc94b296a53249884c5637b52e8b2326814b5f0a5afa1f034b0a9c155db489d2c6f73ba799d1622c458e75237b0c19ed168e4f54b0489f5635d0a53c94b48c16af25)))))
(br 96
(k 8 12 0x5746907d43a4caf9472bf5d3a95d9dc9c24f3b17f5fb4818c6da9a1eae09324a1c318a298c9212a633fd7d2e33f6d2c75710e10f57958abcacc75f2573ba3cb41273d4a849a554e24e48e9296a556e4ac95d3c496764ed4933e9d8aa4bcf6564ec46cad3da79fc08d31afd2f929730a13e8a15fd7e7b4552c542554e1274990e21c3ea4d4e952923694924e3fa690e9d5b888afc4f4790b6955381fd73268b72d27293c457f5f09398d262fd2f96ca46353d9792625e938a93d2145b2ce5169757106ae853a2f3f2f96a1d4b0d)
(k 8 13 0x428859d88543cb4528b6ab8932144aabcda1264f451ee32d25a6d4a94914f51d266d46c9613050a6da64e4b65e8684692a13e8d256ae254429068f252aea3a632345416d2342842cf44fc952b2d829390fe13f0542cb4428ff1552adc12b3d318ea04d3d8c69f24ca75887912e955592d29250a743c86b1e53a2752d49492c9c24c6e52cf52aab8a879292255269d04052b2d3a911095c6a972dafaa422249ce4f20d72d24d3a28a9ca2a93071a0a032d4aaae1a4b44952a25a95429230f7573ba5c1b52a4e9230f75725a9d3b892cb50a9f07d2764a848276af2596a429304f69e3f09ed3d3e79498ee09f1de72930fe3e89a3bcb53a27492a2a3444d96a7d0ab70d61268b2f82f8c625a4d4fc967610a9f919394848aa433b06d42aaea4c8e9e214a4a4bab21b690b13465b3d97aae0ac9)))
(br 132
(br 110
(k 8 12 0x4fa4612229a9e568713e9589553895a4495a8456656a543d3c495224948148d3e5142050ea127a4b9035595d5c4ae8e2459607748a569909948a8daa49d5505b31d1c08f195022ab112c840c447731b3a44a2832ebf8713b8888730f3b2dd1eaa11132f0f5f088a1cb74749e620a3939bc3f92e63222444832d95f65a1ecf2b52afc3e8a108736aa49e2e34729ea385d256a6252a5111a3cc6ce3b0a1939dd060a59492992a474f24a496c64969f474f97104c8f3932d82dd9ca2dbd7be3a1c4f6ced393228d5355c9ca494550d3caaab248450a5e8a02cecd0f6710621d42979e850aaa87a3d5e56b7)
(br 106
(k 7 10 0x52afc46a5a2bcb70bf57db490cb6aa9525a4b496a25522ab5d4b420b6d388893ea657e105559f59331044a1cb24c43590598a25521e455cc3612aa3cc84914a88329a9107141922a55f8244953eaac46890a565aa96492d1526b11a2965a2f34b153213285b14a934aa3c528ab29e832438b498a5889f58325)
(k 8 13 0x2ac5a6564f69eb714220d6ec10d19289ea9ce6c91826892705392e7f95a4ec125a958c993b467a14e576aeaf12d98adc98ac427b9f36836cb52a0c6bcd1d2b24e48863244cabf1699e857c9a970bad5f4f4796a551e21c5752d3ad1c0f6fa55e5b3917e4ecabd7e8f2b3eb04938973041f54eb1af87d15f3e91f3d0a392e9560cb4ea28f3d2a4988fab112e262b153858a9c2b750304fa9519654a3d2e09731ac54f5f9d84acb49e92a7d55b264aa5055eaaaf5285293159d220fe1052285122af4fd3c294951064b475b84395e6d155929d4988fa9f588a5068a9447a565a2a4b112105ab196a5429d62a53ec9453c13f8b57e77570913e94b4792cf59305)))
(br 87
(br 94
(br 147
(k 8 12 0x7d07db4c953112d5b8f2a324a2dd122dda2b515d92a1a16b0d9f841adcee1233b9319fcf45a8672d50a24d6325098d4d6b0db8a442eb69bc8a29f6422140ae8fb9de4139078b2e65854bbcb166308fba88f90d4e4a0b28f20c92a43531073f98d1c5f65e2e6c5cf68e15ca287948a1ebe146bac352516e91cf448eb615d9ec8d11afe8cee15d52a3c518a5b9c345ce1b7507d0fa98d764b21a98ce85a52b494b71698cf4524b5be8b596838d8452b46d30d9fce496a4a4b5250b74a9a228f2d92e2cd634435a8f25478a7abe57f966b1713456e88e261a0972d988a0c96422bf894c4c4a62a5085b2a82b711e25a85b2d1e7b2b)
(br 152
(k 7 10 0x14b2474f0ee2457e1c421a0e5e122a55f69f392aa53ca7e8e722734fa9891ce4b5cfcef771214489f13f1b4ad062aa5948429e4311d069f978910be7d2724865a27e0a891aa9696b4b632594fa0d63ce555312d68a8f02839fadc82a8a9ea56414594e33d44427d46646a7259c81dcf52520ca9a2467519a2a4a28cc8d4e0a719088322444e5c14a873892b44afe5b47)
(br 167
(k 7 11 0x1219e84f4c68f04390d564a2433d242a9a7b2523d1c247878a9470c248a564246d23869394344994b5513f5702c6f6a2e2e720fb8b0a919c875590d1e4a21a5555c5564b4795a1c0966b8a890a549194b909f67a27a24485ce9f4244fa595154a891096b528a52e426744d564a20c5aa24958a91269514524a26727102fa4d122573f46d069123620b3f5aa2a2d4919cb461ab7)
(k 8 12 0x1110b72f5dc20b1911e2460b252b896cac2c3059cc954a4b49692d9ee2492d76235709319cfa0fa931d82ca4c4b656875f813dec9298c2bcfc4664296cad1f4724a8689cafc4372e9f2c72b9784353e95e5c959192570dcbcfd6e247531dd2f048a0cbe58c24647553bcfeee4f495c6424697ddd4b48c3423c90a567d9e9234ae1b5b11e33a914a92d1230d44d24b1896a1e5655539ae89cd2ee725ab81c443a0d7e48448a0cce9c51e23d2b3d0832384389edb4d78b27b7912a41d557e1236d0712b90f5b47c644497e113558d8c3c84592142397eb1cec968f45))))
(br 104
(k 8 11 0xdb4f8aa5428c6d96853d3e2aa50594c65a82ac44b6620a35a656184419b69f154a886ce451841cc4db2d2561066da7c554ab70519649f9683b23c47a388ca4a9f3b84b6aa50ac54e12b58a9c4e72e4ad4f2f0b15396d25a82e5c829dd6f3f2725d50554c4f906a320a64f2e5392e5b479888d99c49a0a2733549562a71058690d21b058d897c36722578f4162ab7a784f28c28c959693f4ae9a4bc80a8e52b724a2553f9c83ac9496a1b3f8089508f9ad6656ab26212a53722256eb2b2f301968a3db53192ac64eb5)
(br 95
(br 147
(k 7 12 0x16486d3c436962d6bf013060912d9bc63b98123394396eb609143835379aec61433949450c0746771299884bb1931a383ecc4254b6518815a86f165230d9cd4c21a599c82d9bc53a4d224341d52986da431d7e033f03ed6c632046b4387d434de21c9ee768e96827259b49225b04ac34439f4b6359bc254991ac2ca06d2103595a98ebf2b)
(k 8 12 0x18c4ee565b454081c6cee572f2564552131d3c18e9e0c6579f8434c74f131434c73fc3a5c91a76b082da1c5a932632c92b978914ec2338d9d9642768b61202586639720225a935853598e9e7e1024b09e2fa4c9a886ad4b21653263a7a9c48a52919238aa5e1275303ec867263a785a93248a4c17d262430131a5c80a76989de7f77047a649a244fa101a2a64e212d988a716b01a2dc443d7c439464fd273b2c89124c9285b95a1d2a14d90849cfe3225a5b95ceca8a721f64296cc50347))
(k 8 13 0x968db31434e2a90d60b26f488790919eb3a7d20248c364e21a6721c63d5333a4c27b219fa568324263c9e4e521959ae9e95139489394b54627b711f64212b3590f7f0a6cfca21e50e2035b949de4e20c3e8a91066146c869e146852444e922950ce27b4f41883adaa495929938948a36b9f9de8aa10a796840922598695b20b3113a7906a9105196502a712624eda409272ab21469278683b9e49a0ab24e93c09390ab86c9eb279102a30554f35d46c84b28f808930572caac5ba0c558a22dc6f1acee29c5131a448288296f314184f28d210a24bcc73553a04fa106a71327712d0e69d9d83d4369a8108596875868ee0ba3ecec95a03274095c3e841a069a14a8324e7794add42b5))))
(br 82
(br 152
(br 100
(k 6 9 0x4f92d5ac144faf42d60a5e95c4ed0538851597053e9624147d1468f55a5c8282c72aa9cec4fe5b055a896c1453c8b9c9e556a712d58824d468f5e96722c539e44492b47a8d5727)
(br 94
(k 8 11 0x7b47afc5165a4b72224b391472d2ca7c5fa7a514a296b259c8a31479723c20c96bf9695c245ba4468a1461524ba2d1e5a13241cbc106a9a797f5f091d4d7ea792322e5f771226152d8884ea8c489364b479ca1ccaa5e21c95a0c20d469f968b1a7ca5a0b972fc4fcbc9eaa74f9c83d8b5025e2d7e57135065b9fadc5a86ea4b5d545220b5adcb456e7e52ea74513f54e8a91a38afcbc4feb628a7d18f473d9c8830bf419644f4e64345fcb53d2c96c43eae5727)
(k 7 13 0x4ad552ac4e4b248896cad06871424ac832788351ad451830cb429d6b392c840ad50610d9c850d6d49a296522bf1525b9295a894cfd3e4882d6bf2d082932852a56e29d6a8309327e21ecebf06acbcc6b58da46aa17e5a923270b54fcb68e14e2d50a65d4494d142fe8a5ac9c51ad61022c984c8aa6eb2d95b7428d624e41fe0a36cb56e4e5272765d096cac9353842a9d3eb124ea3027e4b4796c156ad1)))
(br 147
(br 149
(k 8 11 0x26a9ea84444b2ab2f43e887508bd3a86ea7bbf494b33b2ae54d7a375259dcb421cb221aabb04b553816ed28722260a0d7e16c4b4b6428875e965475f17959e8221b3921ab521a53d1f8daf84785a9654620c31a3c9ca1d7f5f0b5508ab88cb71210e5e97e164b5325572d25a2fc96de6924b67b5fcf9546a9412a450ad5ba1a3698a8d102fe776915f9dd677e28682dd968ab1599cd7e1a8113d5e856d4f2d928bfcb52516d96abf592d33d3229ee2c928bdbede4fa21cb516a5ea8c2dafd1e27b3516e5fcb54347)
(k 8 13 0x2f6d2abdcc51d74aea4447aae4571a1271555d450bd4986f55aae29f1a13b98a12f44994315aeb243e89122d4223c50a2c122a11f4a8e2ebb3f5ece46e98b1a260de46898b3e87d50ce57b472a62f44a94ec1a38b517c5aa9d9244445abac12222f5822d4bd25aa296ac13ad1c5a82c70753c5ce4a98ae5585a9d55322d4ec93e89dad45fa7643b04608c13a922bd17e4589528cd7afea7390c12452a5742bd1c0bebaa3d4c54b3e8b51b251f251295a849aae87608b513fc4a8d7a25e45dcca4a0417e3c9434b608bf5ad75222fcb50954fd7e2fd6a910a35ab444f68a0c72f5a89ed145fad50625e2febe591266f48b042c8a482c9ec83b9d4d7e2fab9d7e7a22c8dcfe5ebd9c87512a1554647af425447a8ebe12a13b984a97caa22429d26791120ae5b15336a4d1ea3aeaad930d))
(br 162
(br 149
(k 6 9 0x9ecbf0ea725b573025192f59d5743850e0450e1caaa1a4f5435717bb55b9543741ce7b8706f65a77679f93913b608caaad3ba8cb6ae970831ccbaa1c22cee5b47)
(k 8 12 0xbd09cb04fa13960a9c648da60d745550c54060a87175f9c94f21c9c8afce54e4bbb8c38bd30f77d1888def1739a3c8c68543290a1064b054311ab86097b11a3cb4246aa2c72d04fa0e5e4bd2daa8616e7112bebbc6e7287050cbd064452229f2f9cadd7a25a830b514e8b97ce5822232d2be829822232d12b2355a5c2ae5e3052a82a9d930d0bf4394e0bf65a5c46d7ab7a78a7d565e09dd4d7e873168d8ace2e76a7043ac55565955272246aa875ed3c64cbf0e29631e4fb2716971414465f732ba162c93052f39ab8c14443067b8b10ea7860cf7168f29f552c64f888e76e62bf9f15549dec2c5929fc5cec5e4b2444c13e8a5d051128d3d47af68f25))
(k 8 11 0x27c27cc5d9d474717a64843af53f570bd4fca44454e9a8d12ce9f050e3592a797c544e44fc6ebe27c58d3f2d979150faafce4a7a5ca7885192598a82d5627d57e72a7c3862ea6c920a556ba2aa93c5868c16fe9f0b1c589f2c2bd82827d9260e2d2f39ab88d5545d51b8b5fc4788e538a7648bcac42c6ae51c453f2d13e304fa1f4518fa9fc5ce68f250afaaf259c8c6d7c1f4af965561838d5f9552054e3052f872d2636ab678a99f16b3f12e2d22d2dd4f6239fafd9c2c4bdbc887ac8b38c143af229c48b121d7940892b242c48792b052f572f22b2b79f64a33b5714ebfda412d0f112b32522d1e5b2b))))
(br 147
(br 72
(br 134
(k 8 12 0x42b7423cd643b0410e595089311135843d749e96542ab13d2c88742a9d8211247aac559e449942bf5ab54958b52c92b4092a2d5a20ef392a6370a12250e4ad5679028eff5d4c5573f2620aea148d4baeca5aab70f25252a2e295095a4ad71a2d43cadc4a8a3888a349aacde28cb70935a9462852aaba5b24889262a6775b9565245add495d1454cb3392a84aea2a313a548a2d9d5651c45232c64bee69190a0a1b4b04a6cbc354e371a5a4cd64e44e90aa5a4c1dee29cade361e4bf2575115357cb339059229ba24cbf5a94b64d1662bd)
(k 8 13 0x42b456510a4bc64ce4fa2532f0fb3950d14bba965897727e592c672950abbe92a31849aada22748f0854a88524cc6162a724cee7d648345269d28c23d5651a145255f121989e449ad5124aac454ccfa24a9ad6f251e634b5ec9429c4aa841654e2748d50afc1f6d2b717e90ad6024ad4917f0117e5a92f4e8d442b4617abfada027d167508de0e289406976d98853a9731a68bd1820992ca4c775fc042f5565f877126592154e7d08fa38d695045b042c90ebf2f51e48c3bade525945bd241dcaed24bfaf467b99fa867a2223b9f45aa3c5b96ac696423d3a3b92628cab889bc404606ba47e8c5f91f5398d2e4ad51210a292ceeb10d242aad6a08fa3d94ab5e82467798ad53b444146538ae9653b313b96727f479d95d88b549884396e7688ac44594608f45d1cf62634726251e4aa943af57edd))
(br 94
(k 8 11 0x2dc9293a6d1113ba8c929261a379142284a95f99d1629745131a588fba851a63971528f90c96a74715251490c954f49886ddc7513a5909d28c548f25bad891cf4a3afe8cee1319099d16106a4dcd2517386dd492c86a73928a0fc5d662595185d07f65060496a9a28a116564c96a990afe8e59d212ce30a8323eeaa321a49642bf8889d08aa0ca2b76ce37643812824f547b49e42da3edfe7a4552db3b456f2b)
(k 8 17 0x146494db2d0ee319015488b1d490a8b012768889d2265b2b5880fa81b4a8a9d03ece4f2a283ca6642a16aafc8694714626b73ab949135292925bad95bd184ed240e793a485972b491193c14510e04793472a28a4d49b8126a79347064d545949dece13a2113a42964969452a90aa9153293449a9e6a70113a0d2592a4516ea2d335516ce4d1459a8a2a74aa2022ca74ca59d5942887025a4f268cadba13a0f349a9ce4214b9945b4a7693010f32b6aadc9094512a55d4580d4c1ad4db4cac8090146aae1a0512868a4f6433906d54d5628b110c7731114e90b695392150c0456545968ac8b4429427d32e156371b51e69b4cadaac1)))
(br 159
(k 7 10 0x324b5193052be1963892d3e2fcc927a93bb92103e97e47cecf68e4ad3908342acb3d07152e422d68367633055baf427b45a38a3ad5969d95510a5556b510b2d9ed6a3d16565ac82e242f7029ddd64209353e54b585aa6526778db74a296a416c621ab5808bd57c3757e4ed4755958276592f72a3bafe3627b654ec1c69624d476eaf642d5)
(br 144
(k 7 11 0x309429db54185264ae761755aa9d96dd093308376ce932b7234394b5baf413da5a4c2dd06a16a85094d9d971284b8ced4eb52aa2c64a17597a9d6acb6e89f12c6eaaa9332414241d55ba377424bd7591a1c2a75bbb841dce96b75ed3c5345cd4d50a773d6a8b50a9a9cbf498929643e8da5aa9d96b16e85b88706eb7adddc44ac428a714cd2c9d9250d5a8a8c6acf7220d59e99c17f05354c287bbb757b47)
(k 8 12 0x53dec9f1922f4aaac5ba10ebf6ad9c2fd6e2dc10e936a89ece4f85e8bf21daa24dbb6727c2fd4e43eac9643420562a717ab70ddaad44c34f029d556ee34aa844b562345b38b54fcbc52c0ee4d92c15921479292f4161ac95a90553c88a475f14208aa1a2a0a44482c8cef7725653c554b32b97adca99055967a28622112b152e4b475e829d172f46c53c8c2754ebb9052aaa15b95d2930d5a897adc5ba8fa30be46d07775e964978934468e6f0bd58d4fd199751ea62ee9dd1d4fbdd2dab39)))))))))
(k 0 0 0x0))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x2000008020000000000000000000000000, 0xa8ac0282280000000000000000000000000) :=
  (br 118
(br 130
(br 132
(k 8 13 0x72d25312c6618bd2b449ac58e30d63abc646b976504a1a494516f5156251543499a83bddc142bd2c6ded71065f91f67989570abd7f0a1aec5b9856d5cd755dbc5c6ae2af3b4c50259c9dd5d1f61060d85422af3b56a634590d0c5d98250d5a2c34d4c68a2b531639450a2a86876118212a286a8d8f0b615153a63cc62a2f4ad1622c5ae6166228d422fc56a64c9262632eec29d0ad6b81e526d71aebb58b1e332f05853d28b2f14513d25d4d7a97bbacf63418ab5ac558ce43d345150e63a945b561a0a7ac1060d8e7a18f639da5e9756828583571774bd0649a5d9206d58d342ad5a2ad622bcb12aed22ad6bada2456d264f6c62c3774f6a6972c626eb60e65ea5c5897aaba9cc5af1f)
(br 100
(k 8 11 0x121267471dc55ce699a5c54d333dadb31060ce64a286ab90919486460e69724a2ae42c19d91f4844e477bba8f23a29231533d8ef770bf9987b27edb4798abc2668f908ee0de8f125b495c99a3e23e42c1ab9eec32624c64a494d5d1d9f2d2a8a4b6391850ed33120254e62285014c5571f2c267c274ab5ed8c50d1692044aac8f5ed4ca9abf6198c8e5a15fa1ac213b3ed2556890ab4488f1cc47b0d6a4bd6c4bd6d61a873128a51451c87ab28aa38aba796f0e292a1a150d51547c9c8e42d7)
(br 96
(k 8 12 0x11521a628c5668d36914596a2a8923e92d646690d529123488f26a448b29d31eb25a4a2c7e5b010a797f67b4853ed347918a1e5444da5590a3a26e3231535eace1375380953a3c7e5a14b591994c82cd1eb2a12ce4f96d5668e898acc453d2550c55b0e76988a292ce52624796d4c55615a8d51ce5a2de5121574f161a1899c07333b14728fab259013334731eff314c8202a555d3c629612ae033b0f65d94f50e022ff3314f2be467ba3cc6d22b50115e5287330d124da3c4055e6188926d1e28e5905950e8e5752aac4c666c7acc842e725478cc8b58ad8ca3cce620e743097abaef251433164b4f0a1cf6474508f25eee48c629ed15a3cc55e4bd2311246a5e3c93b2c72347ddc15b434f89f449014951f5721af76187304ba25219884bd4e4a812626046392a759b39)
(br 128
(k 8 11 0x1530f2c7b4b35191626056a0652c6ba9d6695319a86da458cc64b3904e90289668893142c698e7498e1512b58fcb4aca9e584ab9d8cd29e58676a52c2b1156276ab5a89dabd9a89b48931469710a568b6aac96d156a66a242af519d84ccee5aa5ad94f1933cd24a126444852d44a2abcc24ecf2ad28a53d45c394f516eab114a44a8a63b369a4cc8921b852fc97a76998cd26cbf1ce6499a5e4ecafacf33c29335fdb4162c7999ee6321)
(br 88
(k 8 12 0xb499e8f230f6274cd5e843ddcc719b4728a314b59eac2d791ce40ce5dafd3a2c26f2fd8e35c6bd1d571513a63848f52692460cb4d48d8ecd0aaa77564ccc39d84ee76e216495186156936baf71f319c81af731af23668a3afe629d091b5d31a3aac6bb1e2b1929235ccd1af75232296935108608635cb78791946af15a98a72a4d150210b3b147a8cc4224b6af95f9d857a33472bed798dbc246d7a4d151e4c44f95a8724615f31b4891c6410ea21ecf28514f91abcc2d7559332b454662bb3349d88ccef26079195275f91b5d8f21)
(k 7 13 0x2955aab09a10639b354a2636f4795614aada285055aab0616b9cb45c4a24a78d798847dbca18cd294aba7a6361bc86b857d868f31cca6416a8926d1e2b55651c52a634386d645850d62872d14395370d5a8225ae52aad0d1cb4556d242629d9c886abc48e7290b5d5a4c486abc9c92390b5d6a1555ecc45e9395fd84c766898ccc1af6d9190d5a99b2116a3356119b2f19b330c251cc53a55c554319))))))
(br 140
(br 107
(br 145
(k 7 11 0x2c65c926b119b4710d12eb9b1cbc57f0e4bd35496c606363d8c2c64a21d6a3378f5f33925091365622c45598f5f4389d06f58b1e5f6349ce462cc621d2e4fa9f1b115c282775b85669510bd49b0acd18e2d61b3daf81e5629da7821c971295151ec78515f588cbdad5f0aed553b4f2d29ed8d7a9397ccc49987a38b529a2d6936daf8ab46e9f21)
(br 138
(k 8 12 0xc0b369c8cd98d8c16f58aac0b94b95687b79cec65655761cacac8f75e8f7559213650613eb911e55ac45892543d64f7b18b5484a49eeb91732b2aba4ac5874708361849e2c14706a6ebc46d428310e49b8697b1846e9e8716250d341d4870874baf4e60b62845687619278b15a25c61a7d7221c7958dd446d4283b9cbc4bcd9418509728755c2e50f4f0b9438a15ecbd2e29eb1195978b9669d4a0ab21728dd065e25f63a389d46e9e8725ea7af6e733)
(k 8 13 0x13d17a21299d7455dd562850ab5e972e527a31d9a46d4246c37ccc96972c39dad42f65e2645ea1cabb184b65ebd41828450d8e5ebd49832ae45c99a86af418f5f4c8530e6993785e93497d550eb59985e8cfaaf5f3799f43cbc8f8b0a644cd546beaa8797d8c12d43cbd7a8310925e9d5090d5693b55a4eee97033172558aca5f2d485427320ee625f8325e2d446e5e2d642a1399077325e5665a2c439ae4cd9c91f4be1363368669b27525e3365a0cd39db64247d2f84a1431d6f908acdcd638d9212b2a196ad5124ac5a97b2f16a5550e55d8c53c50cbd7a8312f5e95a934bd349d84f5219de4c4290944ded864acb2a6b2f13d5e95995cb49790d0b966dbd6b3913da785a93faf25c1457a8397c6ec6165a7a0c17287b7a5c546429eaca4f49e9d6aa5fc86adf395ad7e6731)))
(br 99
(br 102
(k 7 10 0x264bd08fa6d1a095cc66a4c62a4b24532b9025d22b9469262623892c2a8634d8714b96449a4532b52463c84b1653206b9f98ce348d2222471518af92c9faab3b0379acca1bc37a1d12b513baf8af995221bd5f809e526b1)
(k 8 14 0x7cad4ad0a8a561b576995a85589325e5ebd09555ac421c954b855905331414ff6a4e6da9eacb5f44ad5233127222444a444ed12995a843afc5597ead6c862ebe13a8fb1c8c48d31afccc5d5b2164ab262bf4e93b2256b3f047d8e469993555421495baaacb59fa45631d04b9cc4ec3c8894a90f6339946ab5685fa1c2fcd45f922254246766d43a4c8fa7e9a817e7e9155a8d621cc48a4c48a8d7b09048d0e9d2569ea8cca11e4397d3b9a96321c955f8654bc8a839c7cca8710e25a8c4ec4a1f91d147091aa1a4d5152749598afc12c1ce76bb404da23d122664b10e734bad53228cad26a4a92e915e93f272969cce31559fccc4e89d9c8ba9446c96abf9fa5b1d266b48bb96856a1c998ad651ab9))
(br 123
(k 6 11 0x1154cc58cd6508a1b789715595aac1cd3347a1a11e6d50a66b2b909caae2a037956b9c59ad12c309fa36935095e26572cd08f9992e15623d738b1515cc367f1d)
(br 163
(br 67
(k 8 14 0xe662d6f51e1cb785ca258656d4db9dec44866a256a929355ae5e2d45cdf50d9ed8c48d723344c59ab911e67662b1c89732e691e1c1422fe62b9c0d8e5e64c95a5f7325e98d8eb31507305acc58bd1a8d72718732b2a3b78e31727187126525d6b3498cf48a8b595d67263e4978b9acc549eaf6c72d0ab4be620deb9668489b4b5ac8244db59c98489137b1122fa8c456b3936191d9184e732b94342d5228ad642e716418c39197f2fb1cfc556de13355b0847c8caf8795fcc72227e2e4b8dce2b61ac8918a35ea750d2aacd0fe21b15b994f58e46b997ccc5696a66850abc1436f57aae9e112c34cce39d88a90a2ad2ab133486ad66321)
(br 51
(k 6 11 0xc39d89aac663212b232491ac642246aca4331b7a3c2fc86c996161861a468a85ec8e66b116f98aff222c2c34ceb29d1363255e1394fd935f8e89ca42c961c345a8b5969314ee42e3)
(br 43
(k 7 11 0x7f5652f266b19639ea5f39163132bb27e5e58c4ccceb3151562fc73b19c62fc5fa76672d083031ae6627f4e9312af2d14d5cc56b20895596b2d9e8ad156b590b0c26431a744cd3a835f8b1ae53ecd2667c915b9890eb464b0d5623c519188d2b42628190a847c8ab0a1acdce2a95036ad4f29e93190a3c664f47c9121c75f48d320e6919b48955ad448e42c91234c93ecd35813333919ed7eaf)
(k 8 13 0x58d334fc9792f2439b28921b784aac4b5accc43791e17e28e5f312664bd734ce2a55d1596d671603fe2e62bf27296cf427d332f25a6244c70b615362b59b185fd8ce3161accce76b92464e82e4de25e2c5e85c92ed62fc6f9fd8d462e45cd8d3ecd0b147819aa139a34234e699369214092308147ac422a2fdcce662c5fd8d2351a640cd8adcce648d468d3189120c8adcc4b53f9e91516a8acfeb36312a246424fe3b23558456c691a8c28c868324620c866b4fabc58539484649732d4a8752f92107f5f8b1dc55f28cce467c8ad334bd0a697a7f4e87f55ac498a5e25b4dacae62ac3))))
(br 171
(k 8 12 0x30c9dccd7212763172c3cd9bc1728f6185657266c566629a4fae65f7313b11f335351215eb97cd7c5453b848b54251515a79ac9519e856992c390aac618c338c09f35ae58671e1cb60d395c9f8accc4054faaa1b2fb9849cfc27f8b1725b35892b0c2d6d33b2665b47a245aa5af9af88f0a33582d512c322b3347ae48ec34de7726628c12651aae7e918e89e946bd0d62b5465a45ecf456a8ce6ab8499a0ab35d8c4a8af92cb495ce663c4cd7c673338d5e424969322f11e4beab2b0814c97a1029925abd2b8de0d73d2b29555d8c9a97a0cd322c35f4bc979ec399be7e334a7af62b3311f4ed2ae300bf16610a13692c9f4c8912055f1237727d7a0a2952deaca449f55a8d7297)
(br 187
(br 59
(k 8 13 0x24ce353c4e6be46e9f2311db4a5a1137b9c8bf897b9a4ce38dcec4e716115aaa74b9a7909131aace6d64544c50d61ce6f612c71a6caa9235890103566d556a56a4e372f0918bf2664ef646d0dc198320c71b2643706bf2baaac8efe2e523123b7e0e9e23a2e491476ab9338c8a915969c7592724b7267185cc76477506b5ca1a919c72f23619a8330c8625ce61ac8f51e0f160a366dbd1b38c409c646c49a74e3aa9648d9c64b497aeb3947716146b0a7451ae51b38eaa6b12e2750638e7a127390a328871e2d275597871accc7473f)
(br 67
(br 159
(k 8 12 0x20c2de6c4c7376f2628e8971226daadec4bd7a23f7540e2c368de5653d559b74b856a448e99ab53997b2b38b51e4c1598faae368e91b66836afe47f32b929e66dbd4783091122535589eaac9e2442463a66e5d1f4b8122b98fe6c33486d7f2e9703aae4919e8b92d6b2ab3982f5729704f2853111daaa6b1f488becf48fdd42c2b927d64eaab518aca44366fb1d13d5ec24cd41d8c2b54224451939bdc54a228cbe0b548dc4246fa246c36316a8a91fbace512c3091baa7a185aa848d5573636686b284ad2ea2854662d9b8dd569e5d462eea091badf562ab04614546b94363b23)
(k 8 12 0x26230c2ae3a809ced223e891565d52e732ea93b1cec58ec226b635ccbca79552a2a6d8e5f15175a68cd8099358d6f9d90106697355b0d8e5f2d109ba99a089bdb0c47925c88535564bc7c91bad8e761e4079c5afef662d6bc3b0c86b0f730b9be955b093186d8e5e5bcc3adea317ebe8aecbec2172cdb7d8e47392729da5e4f55da7847eb69daac8fab64bd5b3671faab2e97b1847eab3b11227bb78499b730b24895a1b56a27abd4b8912b7092ea9eced5763499c62c7550759c92f25f514f52331131aa93db8d3e460cd5acbc9889d2b45559ab597d7c9e8aed5662164a1b9d3d071b))
(k 7 13 0x2fd92af0bf57880c6d9ab50e39d99219a15c6692ec67338c2249125a8d32b90b509135b267a51aac1324dad65e15f0d38d7e09671ad48d669641cd7209655ae5462464b099258e47b5fa043a8b52e5922e4172a3289094eede28e5b754f48f848d8e7f5955a54498899e8a314673146918492f48c4889125a8d72173312841076f142938da459abd)))
(br 75
(k 8 14 0x1cc566aa50ccc5d67e23f2b968994ac43cfc99cbe2a1ac21d4639a869eb917a718264adecce643923a7850d56c6b5132af8d9011226b0e6a1043caec71f5cb345a4aaad34f998c1d8c4cef60e6b9436c6872722c975c690b5f9fc7495abe978b92f4aca7aabb191b0ad97dcc284915e95b6341836922bd1218dab4ab49850af48f15aab2c6c899312dafd8ce6b951c24499464fc486370956835a648726d1d0a1498930ee831cd3271b356a01aec71b49cbc28636cd1694e84f50e932d2738dc257a23a21ede38ca21ec8727ccf235793946c2890c98b8c4c82f65a871291f123b58f33923f2dc8a8c15557ec64b0da6f4c8af92d7a04baa9b412f32d54da9914656922bd439cd7387)
(k 8 14 0x93262b1c8cb1a1298cac3e4556c74d08961991b19c7319582d526bc8b598ce6475f2720cd96d342e69b23b18102a390aaa4c45ccb4f34d23741131d49631732366ce6b71f26255441833e63bfd8d7f314e8644c35fcc572486462d53d5cc9ea63238dd3c2846da69f22cb2b988aacc58338c4e273319183cb0d7b27251e2ed6424426fa9d13a3c86b4c67284ae51ba784c52a8a898d951524df42627f5f9065f08398b34a0a9e10691c7e9a790b996839ae6122b4b98d92317286c542d507313188ad3d1f4348a9355eabf313ce049ca2ac5dac669f29888d5a43782b5fae62b55b1cbc474a22ab5fada9e5654f2632bb79314344753123a745aae71617f8b0565753996d72a3c98b7a0f0646c335434f17228e1b1d91885244730834894628c41a46c29d1430d039a8cea28d5a1423991a5148ae5873f))))))))
(br 145
(br 107
(br 144
(k 8 15 0x14999dcc869318dd6c5150e10d5aa1c9eaacb0cc7565cc6910d4f92b4f49ec745863a4ccc55787c993199d1c3192d1637d285565f45ab1c9ec348694950c5d5633d5590f564c54321aa2d6ca1e2cc58a2966b64b575a1f0c2866555eacb606f55d0c1ad562d4c931d14586629e89898cab63a1a4f4a1e0d2b4c4142aba1db487ab286cb8c63c94528acb943c0934b69e6b618f43c580b24dadd144f88755d0f8606f55e7c6387955a1f565bc39511264b99c55cb42ae5a4f4ca4889ea8689b696c96943c18a2cf4ca5d431e7aa19e6da43c98528af64d1e63cc42bd930d99d7c2d850a966616c444b61925b32e1e8a2bca1316d5d445087d6aea387558ab5c4988add3d44cd18a988c53c88720cab52a86374f)
(k 8 12 0x1439ead5251859996112f2b16a2f52baf9632c7538fcf65a2daa0d0ca496d58e5f1503c95f5acc67a132b566a5f2d9cae4496722a35f2ac18cab57e732558898c6c161afa3e9192ce41e451a8a8251495d7c5cc7e632d9e90d23625d732d97b24a0892ce6ee2831b4569e156b914b311425d51b55c9458d5630aabba8b0a852509355d269f15588b94b4509154b5735514da79615288dd456325236294b192852a252b96cc59a2b42755a4b4a15ca7c2755a9310d10db1c555a4ccb193358d0e535ca5e5ed906c973478a94796a7228a1565cb0f85a099330b630251f55775a3c54122469f6eb395882558e156bd0bec7cfab92c5222e412512675ace42bec75a8c716354f26b50c73692b5ad7d732d9e84b90c589424f8bd4b96c6397212eb98aa5b630a64f84cad429ae414d0ebd4bc6e5f11))
(br 163
(br 177
(k 8 12 0x6cc945864a2fe63390d9929450ab5197143c96721436131650d241b34f57987258a892d04b08a2b064b3929f316690d263250d992cb4419b31524a98ce57f91019b975ce5b25a08a488fd16c33f4b6225b4c52b5615245159a6491d335b3259cdd416b9328b9788888af4b9b2f419692d10ec38ab0c73ea8f1f1f11f7318666843a463b979ccf453f0221a1fd3ac34191f041946c25f95b8b04357f8b37b1d465cc86e2c5354a53572574f861d744b623854fd0f2f)
(br 153
(k 7 9 0x9d1733173992d149085cea2d992c74c8a4248410d5ebfe470a18b15f7f3d96f48c86c20992babc5c8830ef5619f66870b7acb7fc887b90e2d7f3124a36515a481629d92e466229a690652450e33a0e434f)
(br 201
(k 7 11 0x2a2d91554f67e96c4455986065a4b1cc3d850f210fe6c90e1fcd9338bbafc2ff695feb59a5a67a58448b0c53732958d231ce314a3caaf0e8790cc43e4122b99ec467e27caf9ac2e4c33f888a627b57afc7cb344c59a112af9e99c9893d8893d7ca1e5a30c9e96198a1e4345)
(k 8 13 0x13933629ea2a1f17750afa7a63210ce6388ecb49ea4381111a89393392157850d165bad053e42afd18832c2a7a37166329e7943e1c61b165dc57e43a362e3b3f1256c8a7e6c9c9022e4d9a8e2f2236511ba848a5731909612b4528ca4755a5f272c305ccf6725153190abc1311b31d55e2cbec70a0a25b28898b5767212da2a9f5b21a63e6ca789198e2e4287c397702c74e87bfe6c2231fa288fdd5218ee2e7ea305cd3e82888958b931e7b3196828ea6aec7421d129ecc67228761161a198f3d27b0d0872aec34f18b2d8586873d18e89488c795cc6421416c822aaba1d86434f063afe5a4b458522586576590cc6de0b2abf49908afc85119ec767fab))))
(br 99
(br 142
(k 8 12 0xa1b640b8e5d0f45526c73910d16b3da88ab11a5587fa71bc47c2fd4749d3aa64b151526d687c580adaad06ead9197c181d72eb59ec46c627b7105fd4686a4b645f8bfa4824526b59ec46ef3f13d4789ea62b1365264fd1b25a8debd830b52c527a315a0ded924d7e4e511cb93f95d8c2c526194ad5196a4852e0dea35fe2c964f54909d5f8952256b312363365a50d3f19f58ccb499cae44f4c9aa2995a8591394a9b45aa25622d49d4b573112924b8ad5598310da4a86446aa655fb650f5f)
(k 7 11 0x24a90b64495b222623631f26cd5425b636ccac9582765e2756287468a315a5465e1223151a1d2e2748ace496cac4e62aad5fae46c96f1833d0c143c86562fc2557e3ace4b1843d7c4382b90f9fb7afe5b2b5c890a945ca8c908226be8750c44a4e7ab527a90aad23311b27c9255b5311f35558d2248429b994cae4b1b66561d4f92da4f41464b43cac5ecc65ab91224995f46ac672cd))
(br 187
(br 67
(k 8 13 0x2871d0c1aeb558ecfd2d15e5694547cb127ebf8ed248d93d22b55a2be4146b99f8578a14eae68a1b33f1b3451b24f55e61d8d060b7d567f4f0aad867e29527454893d1465f81dcbf5cd56ea09921a9149ad67b3f8ec44c29b209eb057b6341a3a2c6830a5a7adb1d09366a7a97a463731131afa7e08f60d14afa7f1d145ada8613479c38cdb7a7fc311d27a4bf1731afa7fab2d91d28b1115e8ea62d917a5a91d55ae546244afd14a1a7f1d3221c6cdafa5f318d91d14944a7b110b7a46626681d512b513a5313a8324a4b67aab61b048e99a8a9254c522d911f8e96f475228a856ca69725abf5eae6c739)
(k 8 12 0x27a099579733faac44294f90b9aac4457ce4ea2e42c5f2c35ed14446362e42fdb253d3d889d4519552230dba888ad67a999f8bf236086b125abebf1d0a364d7e25b5f9e82bb5548c6e5f3127e9e81463dd56233f06cdd67f155c86ca8c4e49628d56b90d60f79358d7eafa28bd173390c9968b92bd1f9ccf4aa97224d222e6732f9885c827e995cc4706a316a4e4b55c86b255933d13f5c939af8ea5253953ca890d88cfd32bf8e8a2abcb912d2f57331262d93e59a97))
(br 75
(k 8 13 0x58c6ca8c90982304a12b5b27ca1c258a3559912fd3d2569ccbd0e27f110be50a56444358bf2cd86ab15a7ae4908f92f8f94850e13960c943a97a5f2427c91b3067287a28d94fc27d821472d5cce6c61b25cc54f925721a7b34b183651143d8e7e334a4c8466d8c525b217f8d5862287af84fe82d94448dc869f1d03064acda295f8e8335025ca26622e45c8b9216bf3d052d144fa0d822f41365aa35cb3495cbec602665e49c6e629129451ae69e0a34cae466a4cb18b997a7e6f2f93d4845ab3428ed64e498a8b2b96a36b911b28d731d0c518ab9988b9669e44ad9a57c88d3e3b3f193172a395851ae456b663a17311366c6a54389fd3c8fa5a53e7f3d139af8f620d0e2735f53d3ecd0a2325564fc9fd3cafa9e53e7fc32dc855f87)
(k 8 16 0x3153e5c67a95c848d9827c973392562c3111565c96e2a19ac519aa10f227d5eab15ee3908a11f290a7cb98dd3c528d90d9a1d7c16d4f9228d23683af8b9a798cb0a7a1132156cfee22f3210b6f99584855e4d146235725798e73452be24a79a796127b5f53e422c3210631e6875f2374f083434ab908838ddfd3e16ab92bf3d28a7185b28d5721958af28c908f2ab0a3958ab46e7ab59ccc418b9c94b510244c7719c855ce4d990d0c92a7aa1d16be46c2e557ad22246e42630ab519218da969e4f48d93d55c844861ad929e62a1a2c4be91a9123eb59ec467f1d0892e4d9a085ccbe224bc9e92b5ccc498b6497c465a2e4cd24ad929e9ec44979912bb2f44858d3e7b318d8575125be56cd1620f2ab8fcf495cbe7363))))))
(br 150
(br 75
(br 153
(k 8 15 0xb1c040a4a1e57a7b1cfc4c6564ad5516195f1f06406e75f098d8c571728795898a96036f08ae7c4982988f0143e9ee614c4e8535ce7c809b20d4564a69d5ca1ede584988bd92e1492e8ca6dcc6ca9a586632bafb5c29ab08d94050f639f8cd514958b94f8a4a57cb43d66de27b4123b2119a17287a29618ec06bf9727a978b8c059a14931656b91496cb5eb2090d8585d7c967613bb4d845a9732b8ed5c173316b8a4a62b9648b52c2b92762e49643a04c7808b94bd7520298c6c5e90152c945a9724c5ae8e81924c92dae43ad4a4a94b980eec6a12c930c5cc67626498b06c2cef5e6f05e92ec614dae9f095495ae0de53262939dd7ea65242fe4a13ec10534fae6c33104394c93328f7014e945047b5c975f2c66ba7c6c91d51502364304cb014e9018da1d0767)
(br 81
(k 8 12 0x157a2e0c5c8b980a4b630456aa4b0aac267b970c2a4a7b83bb90947484a3b4908ad667331c5821d062e603110ca5fc76c73f101b18962f501080a64815c97a4b029d8c2e4045e2f4beabbb84dae45a9d45c89b40c04de1135b203833068310611281808ab0962e47555e0c5cebcca5ed8d0f1f08485f67b8798e8d83af815737944875ca953629b8354c64d0f6f06f27f262ea6f27ea75711a0b9c3cc50960ce343819b87a9cc4e75fcf89f84bb7a1cb7d7c5d67e2a64bafe9c37b4e203452a66f8fade14c849535c92ebf97183438a6e0c878f8259bc25a1c2384467b31259cebf870424e64baf8d942408125d4d3255ae4de554645726f4fd5ec72b)
(br 113
(k 5 7 0x4967684b044a94a57ad45552a5f887808956493eb9)
(br 73
(k 7 11 0x35c432024257a5a9cc1119eddf3eb7cec202a59dc6c052b1e7a793dc5e844c056acd3983ca945ab3637532424c86cced7e5591d4ed6a2fcf62d4abab8ab445095ee4c0f2654c83cb25560898ea1c22602cd5a9414557e1e497b5c3cb248889ecc4a18fc257b63)
(br 65
(k 7 12 0x6691e4b2125253f4ea1c2593e43052d144f68b3f4aebe2575f28b3f439cd1b021ce79f0878dd9e5f731454aebe264a2a965e0a2c265f772b85a4b55165e584bf0d9a29967e51656a51ae6086d84af50e2229ecbd3f6317e3363e19baf8d93d197b1cad1baf8f60e75f05eb373e0caa58dddcae0d7b3c6d3f53)
(br 57
(br 169
(k 7 12 0x3043eb243291f1326d5aae4182bd248a52e58e55c526ae639bc1d4c9266e21725955ddeb2792125849ca775595a4a1d44c4d76c8b0cc4abcacd75c992abac8b93267a9515e205723a90118f09256d952857e56b93648f8a515e570922a3d867f0e2bd7e57314c86ba72af92c9c93942656575eb34b48af256b964a22f7)
(k 8 13 0x12b2ee18f2bafcf495a7e35f3b4fc5ec7eee4fd2bafb345a8c2a65724054b2f35e8f82958f5f9593b47cd623f5d101abe165e570995c89ecbc953356a46cc2b3495529bc304b92c888d55251364fec25855f95d652a031cf37dafcad1f33a0d6aa8fe0c8f9ae7aab0b94e93f2038527e099d7c070b2f3287556d1f9e99730a4d18e79336124b55172e2ad8f3f4498760c69f2f3f172272b91825caaeb22d5452025cb1c4ce1d9b6f06f5a93d6844fd31b7ce4328778763d7e56872021ef5f27a7bdde762779f2b2d38c19d89cb4f41397591617bceeb68714d2b2d3e7cae4f42e4c7ac9e455a54df572aeada9a13b2cb1c6baaf42276acb3f5b53672334ab21d3b5f958c919b012745cce43356a065aaa6572404b1e1d4a6f1ae27280dde76c385c8bcd7ab9ec4ef3e406c62d4bd6ba1e5f73))
(k 7 10 0x17b2b5dc2df3195b5c2ad365b1364ec5cddc2f8a59d95c9f1724d9ae7b89b2573b4aaac27930890fac92e556234a5256ab18e324c755cf4f22ae8f95c528b93796755cec5c9569b4a89f2942baf49592bc1d7d9a15d7f630cd60855a6c3cb5d922624fdbc13bccb3602476636713e98d7d731b)))))))
(br 85
(br 123
(k 4 6 0x1153f946b908f9f84ee433d24250d2512c9)
(br 107
(k 8 15 0x4456116116a6cc46575501e4c288a95b32501e54ad9928d902c74750c3b85b494a89163236a0d4db29b98813d0661c0422586b92c649846c9e83a1b650f670896c86d5c8648b1941a9cc5b29b0d929662892c62d5864553165cc9931456df5539cad2a29298a244c592132a6953ddcc454d2b256ca6cb9aa64c6de534c3222b7d8f6e262734ccacf3592224288914144c056a0c2b4a242d512236b54acc592112952626d13258e22bb9318fad5733d1424a8af262795288508544d6d316493122213343b384f9da256b21)
(br 99
(k 6 9 0x29452cc4988c1848aca427395a3a59088cf61210238c242233b52c944c8aca554b316c89887395a95827508926e628e82c6a595cc490c258301)
(br 67
(br 163
(k 7 12 0x3f4196714a44a0d02b50e658c456c7314184f924a286b02f9b6c62b4789ed8c759fa2498841ad521c588348559b79e586c12922953b92841c545fd0ca398b640ff630b53a8c14f96d860eb3d398329b51d175408262799597c89369d49aa7d46b9)
(k 8 13 0xa0983b1cac90931a09094876664d09c1d0c262808eaa502da7d7a48707932435ba187328c485633994627075518c398d6e575f101a6a7a242592129e9d429a41a8f06b197e8612659109baab275adc7c5c8b98e8932c893172c309e2e6564acbea33a8c131648686c19cc2f7162f686c1a8d073f0204cc9b4cab9808ac9cc932c89eadf3b2c6afd0cba955ac93da1c7c5d53d5663e146b98ecfcea202609836cd0c8098228cc1d8db33f41ddc4c5727c9b21b244531182c39fd8d06187434f8890f9a2a762c78361b0428e3e8dae60233a444ca89262d916a1133f2c34351ae63b67))
(k 8 12 0x161504a4a4a4952b591f26085ccad3e4ac60c7d933d14a8e8c14f88ea134315961c7d932110151a422ae41256e629464b0e56186c9199514de3263eb99e8988c661eaca318652898d063a2e4d98ad8d7e1218eeac54ca4dceb2908c99e9cc30c5fcc75612b59484e76f1114a93a4c45fa768627a8f0c14499223c73dd8d419289ac97e9d618132bf5798cac9779e9cea7932b230b459e9412f51d1824c6d22bdb3155fd8caf47)))))
(br 95
(br 99
(k 7 11 0xcd06321d3a4dae40c643ae53a51af45e96a9313613b5c936bb28e9d85943d0c98d8cc62ecb54988e9314db641f4be44b3420475368be44ae5469904fd331d13288cc6023e57a3e4165020b33144c059a0a733257632c699a6d822766d058cc7472fa6c14c634ea1c10136a64de316b1d1d4331a8d72a5)
(k 8 11 0x16aa2d8c618b62d6c75f1c61325b58edf430b64047fb1cbc30d7220c6d4eb261738b30cb73f0932ef264c5931398adbe8662d439784c6a64c622811012fa7430d46b99f82f527632c72f12661cfc22ad9498236df6341d0d0f7704ed8c6f3f840a949d419332753661c9d1839fa66424e3496c6832c69fa7699c04409012d53a1b4aab0e7f22227e6580a75731d43d9c6c8a154d0271857a0c5c726b1a6c64b0d3a01d4869d619fc2e45cd8c80abcc622a7f2342e4da2c66f52a0496284b961a8c8e02e5339317333579ec2c6b94c9422762e6c663043326b198d72c34e9fc30d3a2ec61ccc60d8d4a832b8d91426ca046ca02202893668a12b98b0432b6495c06de9d08ad8cc618c274c763080d553b333f8c34e4b6b938d0f47))
(br 90
(br 175
(k 8 13 0x13b4c480b1c6c9924c549047a6d933d40513450c2a955b978c73134504054b993692ab99e89b13759276a097b3d98c44c29f217287ad85c90152cec80d1686564bd98c6c292b928666ad3015294920220249a4a267e31d995043536799a829b98c7413199b5cc31550d74c98731aca5418e6d5c85ccc52a52cf455d864c5ae2958f214794629a772424e93d0cea6d709999b1d3626c222d747dbc2d9360ea6b9cc3a9af7d37ae41014c5723399844866a51ae9939b1d0f2b)
(br 65
(k 8 15 0x8fd8cf72de71a379b0af30c4eb5e925167b73202294c19e95310f4798e1c5e9ee3dc6bd9c2bd1ee651f0e430a3dbf361c6af0c3a399c77262183535438fa268a87c3cfc566624d9014c70a2871b9e93d028e8b832de14d8fa268b63439833bcfc9ed0c224a56b9ef53e19494c43b98ba3dbca1c6f364f41af3d8dcbc9e90eb1d1c6c98380d0ee777185a1a5e404b3cc4137679891f6f1b25253123ea4c051345438c97b81bd371f2c72f16798ccdafaf)
(br 55
(k 8 14 0x4ad1f4312a2550e4db0c2892b3688f52a8c4c4a22635b3691d4c54a614abcad879909bb184dd8ce66149b6187726d478b11209fb0a8744a5673a188ec0526c72c62ce6324c98e16871b067b3a8ee31b235d3221d72295435253114a28eb62e4d7a4e5cee35ca131c16c734c8f721d4a8f1679888780a4d12718439ef3f22a376354e44ad4d1e51d5e561724051f57167167369d572870405331f398324e689a288fc05318db5cf74debc1aea1029a94996bb1d0e22a7ca5435cc613d5cd1ce69910e7ba951e33471b0c5093b80a952617247d5c873dc398a50e689a293d8db5d37730e618ecd18e7330d2662c529ccc33dc77519471dcf708946d5339b5d36163328e68918612a16d36c313632a8f1625432a8ce6b9132112990ce9539926c70e6142752ce6749c6d0f87)
(k 8 11 0x10eb910e319462cf31c2a5743136c2b0c98b8c9e95e4d94626ca33183ba8c71a6d862bc6306d50d72a3136136751434ab5d72c343838c42cf68e3babc1ac63a38c33f8c33ba8c2036332a7a95a1c8f870d7478d71dcbb9cd5e28eaf0a3dc51a4ca6cc61dc9b61830d42750a12e62a31c9b44b5d0e2ee770770736bd1cc69b0ee64cc64855712a90a7b472ba3c4058e14b013ba4c528733145ca84ea17315295ae871991513d0ca5092a33a38ab95ceeaf09558c43192c3a389ab0c27a7561d1cae8f0ea6b90a304d79aa1c8f73))))
(br 80
(br 123
(k 3 5 0x16956d5f2122b11)
(br 107
(k 6 10 0x50c2ecbd47cc4650655ca1c67c5dcad2a06d4ad76d913e61ae4f3592362f53a13e655ccbc4c9335284acc4a55d88f6484f88352abc4c94abb62c845e89927d5e27d72cd)
(k 8 13 0x13b5141cd869da8b7319a5bd4561cac5c98657b8c4184ce575928b21af895276a2c852f13ecdb98c32762e49dd84ca4492195b366f21229b09908a6c049f66844c94a6caeb37308f9592b668cd97823c9f612774590d7eae5714a6192a515013659a4ed4538e42186719bc5ea0c619434f830ca34d12a7537e1c0bb52a4e7658586305375fb399c979361824d8d944d8d0630ccd28c97dcc5ca6c16d5e60a260238c364a31124cc9f7328a3c8c14e947afb1a0c41a7ccdabe24ee6448c171c06ce38c8f96c4aede71a0c958a2c96ce24b414aeb220d4590d7c40433492b068bd51a8334e96308992d150773a38b928c1fca3809b2cd2aa92d644fe3e61489584e3a189fa8d2195c2422a9d46d1251d364865671cc451d5e3e5724c5014ae7e195311ecf9aa8af080c855e7352d170e87)))
(br 100
(k 6 11 0x35c56d316ba7c8487730536bb098a553e27b315d83b91d3ab9041c95121832546e7a2776156d3f051583434cd1e5707344b5ca2d1e42225eeaf)
(k 8 13 0x2944e4f9408a2c9492ce512af80b342949980b146b95e29692d9090d14cd08e5654519d1c20c82318654fa1d5e334638cdaf98c26c8faf84786cdf3b09598c9f63501a292b405731be768752b04133438eab218631a7c43a6c1b6c61579cd8ce699276438455ae754f9570b6874d8304fe0fe873698c734cebcde35c9b60c750e6990e6870874d8d7186874f9434c96c3b92f47c4fee343b09c654c444f94fd14609f3639e91f0e4ec870a635cc69f26c608da40436b04e69910eca8cd51c60d9ee25b09980977176c72661d4e687c18f910eacb06e203a9b50e2758ec115ef9111368f243a967633047cec8752863c6d827c9498a91ee613ecd0cd59d0f010899f94b1d14597852936c79ec44368f24ee7a27d9a2e6734fcf9accaebeb9)))))))
(br 160
(br 85
(br 123
(k 5 8 0x494f24852550c448685106dbcd648350b0430e422563ac922a4e63ab9)
(br 107
(k 7 12 0xb12b759135b983662325083b3cc6c62c629f254c6d246b6498ae687151b2192732185fd116ca945b1222eb6f2b648e1eda454952d6b27307345575b984aa24a561decf20a139dcc20c8639d0d5f210ad28495909575be2a2deaf9cc9ecc65656d8316f39d0cbdd4e3f0913d27b8540597a98536eb87242a5a196312a58d4c2c521e3d0ede1069f2ea8e906872a797121419754f6c62c53da9e9e9f1b)
(br 99
(k 7 11 0x80a244ae424864ad91b223e736088dc4439860d0d5b2152cec09fa36956c9d5015293f0da2c759afc6d233111213f44ad6024e49fa248da1d62146890a3244879fab5b31d0488b0d6495dd4eb554a84f4ea896084aa456209e9ce5648a257a27f2b10e073c1947a7a9c7c4869a8a91f2435f5470e05f51a4460a2a73abd0d5b09)
(br 75
(k 7 12 0x496c76f38c8f8795c92b47e12a315584a3e18339c7d632575f12bb1a1e7f5911f84cf42a6b1d3ce623b4f109aaa635f95a3e564e329f839fe1c53ca7a8e3a909259d8b954e3f5713b9091d0b09131198821e9ea38ed8e7f67)
(k 8 14 0x4e5155791f3cd6454d7b8fcf430e3e09f21abc6194a27eac8e992569ce87210b9247565189fa8db33988acc410e2a2fe7f1db1817315b190c56642c16193d27a90994bf5795b172112af14f989e6b26ad7b1b24e573635fc545791da18acb0587212bd1c48441d8e56242d99214af0709a18165b1cc4ad9475584cac9084854a738d91b23755848c0c86b743af89ac54c5c84b1915487365f17290898a9498d56132b083d393db18732439b17e871ba79210a361e0c8e97516139946a514a7cd5613438f97d48495955023518e72b618aab0caad3d07839f85fcc51d1823cc8461af64851d29e7951834f4f1236188cc4809622b5b31db1cfece3046095f5b11d2bc7bbd8c10b715182486b77b618acc544370f2139dcc90a2a988618e71529e4563b21c3d0c2cf1d9f830d8209d5f2530e2c2d930507318ad8e8e87)))))
(br 95
(br 99
(k 6 10 0x2c456899cfc4a99d6284a1c8086ca3546cd12e5196206310cfead25d1ab918249a6ca398797a4248490a3b3b1472b143c3ac72f8495338c95d8e7e484b9043cfc43d7e3b0115a95b0666a5)
(k 8 12 0x21b151698ed7c2588ed8c86ccd0f3f14599cbc25a7e2a628cb99592ebe12c52a8ca2a4e5e4fcb92c30d28671886972c338f565b2e64992b6182dd3dc77b22a2e45c96f3fa8b099580c6b998c24569995ef1641c565f6343e1c284619bcfe2b4a6abea54190d4d899cec99a6c51abe060a9507639792c202b52859a52a4d2e5cd432864fd43d596d7b2c29f93f03f9055a41cbe2b6328a404c186972080da63a812e45cc371615ab9486df3343d9c1154ab0cbd3f84692c5ed8c5cb0d4657d5e11a3dabc9b10216331abc9b86d7cbd3382e4fe57b0ca115e8d0a541d7c284febd2b8b0c34a194338f0e9f94322a9fb0f565b02da8586485c77b27e4349cae62b63081a28c1868af5cccd0f47))
(br 100
(k 8 13 0x25c6b88e4b9ec238f7418fc4192ea189780cbc426b60ad4bc24c39f9bc4fae6136b52b4af27d0611f3f3798c9e9ee484187454270ac10f78496d90cfc5aa125cbe48da7ab3cc4c771212cb9ee4042b52f0995a4a24caf4c415e8e485ae893e4a39eec11f9310ea13148ac64a8915e2b8ce7bb043bbe4c75f1ee2397b4cc9f9f357242d73dc55d1e47af89b0bac76668f66c9fd5c23a90da51298b5cf73792f17259cd75691d293215a9bc932367182d52b1d486661b04dc056a26cd7568929cd5e754bceca3ace27ca2a5d72263256b8ad1ae7bcac4bd3d4bc6e12bd)
(br 80
(br 75
(k 7 13 0xf7399851212bdbe9a2d040b34e64194409688c6e5e7b92a751ae5c84268a4cd720b12a652b4e61644da0506245c6870ea15e7515a87418b971a7c42479328a53356a2a6439655a9307ba9492b35825852b172651ae8988818fb0d8d272f524048a4e5e89b1cc51f0a2cbce651cae12bd)
(br 67
(k 8 13 0x11b1363dccc579ae305eea39cc999f2256c360857ccc9b24cb69ee24f0e7352d7c7c87b9cd8238c7b9cd4a13511e6928a99db68e73b981954a730ca2452125f1539b0c2f9f2a3c391c434b96196771890a374311260ccce3af82f91f4bf8645521a1b0c57b8f0e454e31cc4cc84cbe2a1347990b0ee65b10d38ece46d3f0a5329022bc594708f38e129fd9e924fd21628ade5cb1a7697a67672db47b9839cbcf721a27e5b61a66479c767d792f60c9f8d70ae9b8b24229ac31d8a3d153f39b170e4acf916a89186c11361cc9999c8d93d26a5af9bc2bca22bd25454b544871b04f24ad1e0de3893c478ae675289111ea30b223c9ec12f895a3ce33d8b3d0c206de7bcac2c673a28acd161a71cbc90ccf5e2572f21b21101a2a633308fb38c353f0f8326223e2a95d8e7e83)
(k 8 11 0x20ca18c39f8ea9d9bc8aa421866f9fa3f872435f27647c9f6689f21293978bfab4a293357aee435724223ae64bc4199c2b62a475e92b4cc86a8b21afd1ca68a2dce4225f092bf212128891b90da4888d98494990d35122224cc8380c6c8d83ce154d168af46ca32152839a66294bd41c6c97abe2c448cbccd5ec266246c172951732fc19d499a5f4d1721072f888a1cc40e76141cbe12bd8ab5c5288aaf4a588869276a52f582f7)))
(br 75
(k 7 14 0x12b23f1b38c90a033305ccfe3a2e59a54c90cce769784fe3b532aab3ccebe3355f0e73b2b944978d9306be183594046138cde2b9d4305722988925435b1ce651a1c51875978b9af82e6bea6a8cde2b8298e651ae50ea5182bd2024cc0d68fcfe02cd449b2224668ea9d90f013e52293)
(br 175
(k 7 13 0xb994fb1cbc98947266c79f9013e6732b014a44a4c9b66c045cc342a701c29c731639ef1b2024e5494f5122b489099a1d8f2b9f8a3abd1b2573f98c7431c4ed133d02bc3f3b27ecd44b15625449e98a56ced8321)
(br 65
(k 7 12 0x58d0147493286c32c6296378314a49d34609f2bd08da2602225b20b49b54447d9d828710d439eeb18c1e18671dc112734351bc1a1f0f3f037a9aa524cea5e90c4bcc1cfc60c348691f67438c17b852c05afaf)
(br 55
(k 8 14 0x26d3f173153044d99a6bac45193f47b0c4ad214792f0b946912272cfaf4da944d98623d4a752b651480d8e5e0608a6c7d7ccece12baca02cdd8c66ecec3b0e7e8720226c964563a2c68f334d72369b5889b28d8626d2626ca3146c31f2933a9153353118f1d0b94d91f4e51ec313f4563a98a4ca21b31503ce1e8e61c79b38bad8cc39fa2498b050f711ae33497a56c3b191f1825cc368a46e634d0f761921638f78d9c63dd9f1494f64367b98f713f8ea436755f5f3b)
(k 8 13 0x15c872374d182bd38c6088fa1d7271b0c0fd4728e8e9451a5e851d3431da78ea9b5308ac76a6a1a34bd3191556d0e316a6a6ca387ba569aaf27247d12d98c18692f4d49b47d7287618468eeaf0c33f8c33ba8ca185c9b45ca95461830d26a8fae5868723e1c55cae25435d2a15cee8d3993307c94a7346cee634d8a398ca395d1e2764db1c2b5b27c9dd2608de0d73150c726d72a51ca2355ac143880a3a632c4c309b61d34bd09b236b1448d9222a6ae62a30d82872d855cae0ee4aa34e6af167c78afa38ae51d868f0b12e62a30caf6088f52a1c8f73)))))))))
(br 100
(br 180
(br 144
(k 8 14 0x30451d830d29e7bc6c4356a38d0d61a9e8487b09735e3686a46624944ce3a062ccd5f1d40d844893615e914b9ef1b1675ac36be5110d61a9e848c350e620d74fd0c57cff060af9fb0c1ae8f58861b053e5f52557d0ebe630bb928bb8e8b12bc42a866a10a4d957c2d7c3054210a489bc60d7d6255d4757d851e09b99d7c970dea1b5cf78d8b12c2a171cec4ee92988c52bf892633515f1d09b5d8e557a3ec22bc913dc9895ed78d89fc746296b3186a6430d09a194313160b0c6195e8e24ce34b8869f44eee6af30dee0a1429434acc44a96a2ea8d95f3b42a2449a5daeab)
(k 8 14 0xb955d8caf19c4f6ee9727abe8c37cce426e622e44b9aeab9ec244d898af413663c3abeb1848a2c044ac244ee024f613830d6314f205328ae49f2ad2a9113d98853053b1cf612bd4b9ee2acb513d8482d4db3d80a5c448954d89527b0d488596873d5ecc5af1b0919889b2bd2e163316b8c335c608d912331af9446089b5f92e366ae6bcec2a2976baf6664ec255361e4bf57a5c9da7aacd5cac8792552ed79cc94254b95886717f3b808af23eaaa9f534ccf62aca8a02bf3dc9d956b12f82f94f9da4b39163491564e96b014493f12a5fccc2fe6612ab50531ccde4ccf6b928ceca89222e9ee2e442a057e991ee254e63dd26ab4b82beb112a9748c6c2ce91288b0d9e7651d674cccc2d4c55897e0f6b6a7425eee4ee8e914ace6631d))
(br 175
(k 8 11 0xb52c52331086ce53197854d23314aa5cf713398a721e455a54d913d4be62d712f9f9f24fc3b92ef99ed5e132b1224b8684b301153bda8b319993b2aebbb04f91b251d9f5f899db43ba46b3319cc949c89e9ee732aa939d9810ef0129280a2480856a0c93a8a5e7e2fc8dd741af33958954884aa452f510d92d6da2c48692aa8cf5233998c746196d515421ee5d5af931ee739d86f2ac934b91d4ecaf0ab7b8eec31339d95e1dcf761a2439a7657a5e7e08dac5224bd9c2b89e99d23470af4496115e772873d48943584ab95b5e6219c971679992e9b2ae4bc2428e73b990951cf7a187b8ae7399abcad847d0c516af472b85aa8b0d2f699a3ca7993a292347338ab7bb0d8321)
(k 7 11 0xabaace72b0918da022af2b47e1264d574952f12f868b0cf6131f27a8097a4350948c6eee9711f5c9452b29ec7e1a25c4f52f1f1ef2b849332766713b3793bbb9dc3988497e9927aabbb8de978ecfc2cf5d0b3d8e3699d463a545450955f953acce64a156d72fc47daea2cf4162918dd9e13310c32e56a12f1b2633948897175abcac4bc7e12f9)))
(br 95
(br 175
(k 8 16 0x2a7394fc1c7879c821d4a84e0e7f2f033293bbe4cb4aef639d9690cd4a89da876d5acc6722e4cd0296a210ea54ed9e03690b11b3552ce4fcc89d364b1a8eb3ad6db31998b2aaa1dc6f21eee52531554b2445394687727e6432eb3c045c96b119ee0c588606eab5808d93269eaceb598db44eece2cf0116b119e9967f1d17660863d6426d8e30c87b3da60221c63ace936c84bda4275b21447958cc4f910d19baf32863dc50db6b0673251465c827b7b84871dee726d061ae672b5439332124da8d8e0b5d44a8c066333a3cac24ee6a183574343e1c329434c6574709e424c2c74cb6709e5cd4332d150216c61a8787106664ca28e5747558b6d0c27f1d32a5c4b93f4ccad27e99c750f6723a98852c74cb4786847409eb152aed273b101c9852ab44c91d52db42163a93a189fc75314ee668714699a6d8f21)
(k 8 14 0x4745664b4d19a173698ec040d9ccaa347332a883db1efe2e712b0d9e3a2c463b664b313066186ce4d5398861c46562d4a8ae414a992a2b95ac4432972164528c743a644091a4cd0eb95a99b010b112f51568b12228d5c84e9c51198b663b3f25e1867ce1e562c4bd087c3aef4f92ce4c9a7e0b4a96c73b1726c94614a8728d8e88a873f8e87c8e398945b79839fa1c9fb1e57090952f6222f509508a17c8931475582ca1d3ac34240ff47338ee0369f5869999c5ed86b1a66594382b2c32ca1d5654c4fd0f3363cc5624cc29ebd9ccbc2136330ce34398e30e8f2b0a34cd322646196454d63b3c7451967a998675d389792f9c964439d57b315c971142874340cd9fa12a34c95a2128758b1c4cd0e2678346ae45788e6393143aadb315))
(br 124
(k 5 8 0x1314ac98a573926a203772be720f248942b113663cbe631b25f15)
(br 136
(k 8 13 0x15d29f6917b1b0d795a5e2f67b392562b25ccee3617d6b97dc3cad1b9889936421f06af0ce50b0cc2877c18c795ae67e6d086cf428a65c29459ecbc9ec7c9ecc52b9f855cec5ccf4388a13ca44bd25e2a32f4f50e5899636a5095a845794ad90499950e29546990e64752b51ae67e35d3d1ae9e9ac97a1c2a38312a9139ae6361233d25e0a6918d86524c40a0ec68712b5c839aad2295172a39ca5cac84a89bc2ae65e5651d2b2a11639793facae6561c4a10a3a555613fc9a54a1b8d640aba7c6d376734e5ecbe6315)
(k 7 11 0x1150e20c799a36514c84ca54c38de559c62a27e145233d0a3511321567125e99d3c5573311394b814b515c95b3f0e3318e899d6412b47956d7acac426cad10da6cbc4ccaeb2a127225446d36714ccc62ad9131162668b910e99a790d5442e9514cae67b3f8e93d60c6513d48cc4388a8a1d32a5036a667a0c748cf4d612640ce4b9668912e44e4ca9943a5e3701))))))))))
(br 124
(br 132
(br 110
(br 143
(k 8 12 0x15656d4c5185f55cac20d5267155b3987959862c6aaa44a0836a4676506ae4f027a95065543fd8d5748d4c245a228d4a28448946a5abcad5630c053b184c1fc275755d4c918c3a454a6198cbe851a965a61d57aacad5a8714a5482b4dac915a2b692a51382bc14b1826ad05f09356a1ec6aba98ab3244b6c6a5091b187520d93651562b6925dd0663d33559f8a92fc43d5ca8aaf871562acde2950f2d16bc3aae15d672ea53caf87c78992acc33784a83909a950f5595a5c25c91a1d5a2aa910531338743ab54ac7)
(br 171
(k 8 12 0xab1264f95aa51634f95b3f28aaa82ad1ec99dc844f9755545568305568ab20a55a5c1ad2e9f15d9231c4995f52a7c8289faaab6520414969f2b85721eac31d0e21e4c2a6ab3f91e31d0e5b91d0ca28ab53c2ea81052e050305aa8ab1dc1dca34fa5d938b9d85697764d4cc70a5b4835b467a25cab08756975469fa1c949d95f13228d4a570b3d553d52a1c9e8835285312caa84712e86a343a7d5a27a87057418792552ea5619212429ea840b6950bea34b88148c2d8aff0d9b16c2351a950f4327a90d55572b)
(br 159
(k 6 10 0xa298f234a4aa9450abc389f5398f55c5c8451464c6ece90cc45692d69468a6365516c6556433d0c33b82b53e295876705928587874b8ab28b4f2cebfced4f2b)
(br 167
(k 7 11 0x4849f2ce61e5624d23092a4d22a52c69f568529552aaad3f8812844f48192b442b37b27906a548e1d56870a55f95a1318db244ea9858e7b434f8ab2c6a2d9c5692155843a957f8795a5c4aac22548dc14ba5953d929054857f2c7534f55a20aad08748a944b922c95f9211211232310f2bc396c2fe5763040c95222ab6995ded56a7)
(k 8 12 0x21cc35fcc452858efea594815d48a957f1b2aa5554b11988c58bf56d0e21c529deee026d557ea563a4458d3e0f2c72b25fa454a28c5fa4592a792cec56a8a14ac741663230a35693eb388ddc4aad4c59e529f4b827ec6ab12251ab427e4ac95392312558d2256d875fd6356a94439634967a495469f63d0c29546619630a509c8ea35597e2c650d2458d474308704743a7775519431de7a4ec875fe1d2e1479f155bd97b28f0f3b029496bf2873dc3898cf4bfd3d8d4e19f30e7b51186cfcb6cf2b)))))
(br 130
(k 8 12 0x47c8f89547cb099158c94eb550ab4a89710ab12ad422c64a9f085589254d5430af2ae3f3d528ab418439573eac455d5e1475755a545895ea54f8bea468714e21d8ea51465387963a7c36853aacff4f0519950e21ca563c7c4d5569495592811ca551a7c528e6a72a61fc52a8d3e87a1891a1c51942a5087a9aae3f5756b444c6462a4a528c98a5c2b4fe51a9e4a4851b06d5688da42ad54a9c9e9255a53d4f85b58ea697a7868cb45867228c28ebe7725e77251a296896a54ad90812d3ea134412d3ea9ab6460afac76e7754c2c4fa52a7e4b43ab836cec0bf539ed5c9d8279e84aaa42ef6d27b572b82bd5c4eada9a5e3ec9)
(br 86
(k 8 12 0x29c4ed2ea195b246caae387579ed0455559ab9572af590c79fafe872309125d1f5c85292b50e7ac1236b9af81567fa992f4f1759dd5c3052e27a7f28d4f5f648689e4bf0c75feacc189731eea2c6aeb912a58858dd4abd64b647c50eb357c9d4e4725028d92a79296b0a764c96862a72552463d0e4618248cfe345478731a3254628db29718267cfe32546a7958908872ad8795a5c21d4195d9c2a68752b1e3e2fc5c88ab1ac9519559084da8db29727a518c990a9c18c6f528974fb1e7e156a725c5392f5f0a5324b94ba7c25ca124a9e8c6c9276aba9868a94c914268a42ab9593b09e9f45fe7aa1cf9472b0c99e84d556b951d0d3e5709f47cc10275894ad15082eae427a7127a3960a952e50c09ec71f246a1a7caa94a295821fc13b36a973e40a8da32b55a1eaf2d)
(k 8 12 0x48c689b32d2463665b2b25b3d2464ad923e941a68d14d67b4f04ba7c5c9a2ab96860ab32d918619732d0a33a89f9d88f27e2451e9729d573d64d5c918183754a8d151d5e5a17f231466c85250ec11b2d1abcb656143b4b242aec9aacaca98a9aae56324ab182979d8752ae7f2d9e860a0c3057e58c8c55b24918c8ac511344589f5935d27225e565c81f55625ca1dd6775708a55e563045b3e8a9ddc11d62609a357a1d7d933d0c7a98206d2345472b3063065622260caf0e9718216d92a731ebe2e44e563a995f12e8795b04648c94ad56d1abcb64aa5))))
(br 97
(br 163
(k 8 15 0x17b2469f0a6ae460c956a2460873c8ce915fcf57a13da28216eb3d98e4c58856a467a51415a21d432b41d5449562569695add4ce4c44397a9ddd49e931aae1cf22b369446a37b6ec84398bf4985697abf09188b750e434b4972b50b55fa42dd4b9112aa16addb6cd6ce4855961c4797741858b750f7b0afcedbb673183652b0d4fc6c086a6d0f878d8652f7260dd42a1c8da3e276a512ab5b6a5c26c2d51e4721d1fc998c0cab6a5f3625d7e1ccbd47f2614b6db189ece1bb59242a295f536b243242a286cdb541acc6c1b67a25c4ba0ecf634f806bbb2b759cfd7c1a95b29aba90767a28baa9b5b2d35fac88725eae08e8f21c4aa5edf9b04bdae3f8795cb4cb8b51985ee4e460bd48a0c2c57a2bca15aa3d7e06c9d6d29ea9a9517e86828a541cafed25cad4908b55f8952fed29eb752f3f)
(br 171
(br 67
(k 6 8 0x12395b041dd2b0512b96896aad72ad1424985b91af4568adba8ad3c880a868fd9caa8f2284e72b159b1a7e5add)
(k 8 11 0xdd27a6e9e41771e0abc7ad5bb2125a2e5254b56a0c2535723267b4f07539a3e2a4b4909853d6ea5419227b3858e76534fc141927552848d4ac98289fddc4fc39cae5b5f5a895cb44aceb3f6e92b31663e573f1ba3752e25d2321e4cbbb1ea1891d544bb267e5b13fbb92d4febe73a289713eafcac418954bcfec627c27f175f16a6e84e4c992eef1697052b242d5938f192a1ddd2e23c47097958cebe7309f23896d9d2f639d9dc182b59295a9e84fd0c80c944fc8e0a2b46085cab6b2952324ad933d0c998fb1a7e87058a8952030517f2fe95ac95f40425cdaa19ecac48d3b257ab21943c984a8a19ecac42d0ec69f969435ec25ce65153bc39190ab4bb76f72b12b9de9c4049e324833b86496a56c54bd156dd95e3c0dda1c8e9e12f3b11537657236ac8624743c98dd1355592f3bbda7e4257))
(br 179
(k 8 12 0xbd89c1860a6ea5c8289ddd44b99c39af6796ea1c82830ad5ba4ed2b43c7ca2a7603b9de1c6cab3ab958b19b4878fcb4828123695ab7464c152e2fcbea22870339856a2d44e970972965305a7896b2464984b927c2032d0bd30cc6fa4b6b28714a5665a25ab5195aab754398880b767677afc6c4b498a1ab5131b8a762369bba906dd379294ac30842b767b2155837a448317a2856a8f5f84b54ac910d528bba9552bd26211f2b9692b2ee4adb2bf86ad4988a542852cc52b4852258c24537314ad6add3b89698257cab64a54aa8c99690d0e4b95f82e5932d1563b8c30d4aad45f86f25a5b4a8bf2d652a54c212aa50aab53b8a1122a59eb752f3f)
(br 187
(k 7 12 0x416374f0dd9e8dd4346e984b916d2461a434c2455735919248e2a6ecf52a48cc94540eb1564a94454c25cad41856add5fcfc4e482c6e9e0b14169f1b1053769f7b31a1c58e4a9d98726221eac929315eede462725568b5b17a86d0e3613d91a94918a564c34329198a898afe1ab516a2d424ec62da457ebd1b24889158955262915ab767e77)
(k 8 13 0xaad8d2b0d4849184ac36568dd7c63e0a1f64a22a416c7434f84ac545a9bb2195d3c6e91526add182b1c342576f57c95dec664543bb7707594a8b529add9081de1b5f5fcfc908b19be5a101908dd4c636571562fc29a3ed54ae958acac2e4c94a8c9829ba9fa792b13e3bc6c6e8bf95891e8d2b137433bcb6be4f43b9820eb3d64837d549dcad72950c14f457cab64d652b0d10dac92d9098f25b5f5fad4aca7a5a855c8706244afad57edd9f84b6c72b06e963becad23968829bab15ec48d7a9f8dd7c48e424f52b8a89f13e42af60a5ec4fa564aef7216ed3d0f87)))))
(br 92
(br 138
(k 8 12 0x12b61cbf2ab7712b9094a2ad2a2bc5192aabac95512b199da5c4eefe2feaac70bd106a5aa86b648ba96336b244ec48d8d7e1ad933d18917f3baacaece0c2d8d3e2b6578706365b639ea57674393d13f46e8a46e775563cbc8c890c8e5616336aaca18eebd6489ed442f6a2912477324652a5eaa10eab04395151cb54a11a28a7c2b495ba86b36aad92979d825e5aad2772b12d10e95b182f95c4aa1e56ab07291843a5d4a56a7c55943c184fa5e76c9acd5c57891abd3e236912bcb395650d042b6568dc8d0e1f42ad5a6b15a14a7b5f856a950e59050521369ad5a9f0c1439234f80e4d74113e16e5723558ab64a552f4f)
(br 94
(k 7 11 0x5442fc7731d222fcc754d14a7a4628b6b087a7d56a213e2fe8f4553e7f2102a57f4509f2fe8f218dc9428ebe2fc294da42a1ece12d210bae7c9f4fd06a3a381c50ebf638508874f88315687518a111a9f639b458cee27d8ea902bb254614a8755a168a0a343aac31d53113244388e5fd1e772d)
(k 8 13 0x875fdb46888d549474ad8257cafd1e625ccc70872aee60c2874bd5d4713150f0aa9d7e8a58ca331c256a34b98f5f0c712f2b2f8c75fd1c5589ec052f579dcb432455d064225c21d2ea51064baa446854e3e87c18a9c9431897439571fab8bcd5c9712e55d568795a143250a13555d5cae0590666d51aad0e21c9f2fd8e494952af3530e9f06f36b2431d8236a952f3b09f2acb128e639d4afa8f2504ad6755a1d460e49763a94da2ac2ceab43cad0b3196ab428e2ad5b4112b558fa464048d5363210656a64c98d88095556a645450156b264204bd5d57219287731c4ed2ebf0611d4de277530eb2b2ba8c3b88115c379dd4607e255375f13f2364c6eb6737ced2ec91212b656151b193b5693b64a5412b37d9e76a34baae5ab5)))
(br 152
(br 82
(br 150
(k 8 12 0x43cac43d9ca9b1c1b89dcaeea20c974f8a3146ab4ec4ecab4bd9cc737cfc8289f27b2b1754156a771babf0a34f975958a3364ee5fa1c06358dd42c5935909b64c156aa7c384b362b512e2b50ed9043d6e3745b386312c259d48da7c444ad27f0f3b1b22df8b27c67f03b7ad8d910ebdc3ce421dbb011b21c9522993f6de8a4ec9ed0f0f6363d7c2f5055a8b16c8870a1dbe4a5b059d45c4afd7a4960b63a98b3a1cb12fe2210e82abcc9096bd03caf4e63745faf6c6c70852a57b459e87321d051ba5b52b9da0b010b1438c3db4c3cae7620e0a18420f22a906394f0e11c2fa0cbfad9e57a4b0d9b6a8230eb7cec8795e754747)
(k 8 14 0x92ad44395f53b745395f6382d5bb872bec7baafc5764a86d6404193b3bd7c96244debf091a2a1dbb67064d161a24c4d90116aa29b35549d9c2b5b22e65157f6748a1c3b8aaa8a910772590131ad6cea702fd2691b18750277752646a7749a46aa2a3551633bb2b4580b1dbb2f11faa88dd566a514c95061a27663d8e16abf61e8f7512f1077d25f5fb1a032929e545759dcac29cc715fc5d9d7e316bbd544db1c244b525a9e5f1b6ecfc1f4a1aa895d7d9231c3ce1e465ed7710e15930ded53bbd3d230c958828d935dac83e8792d512bd5fd7e4a2d44fc799eb261a15a79112bd15118e795ec8e0b39))
(br 72
(br 110
(k 8 13 0xad26a1c5f50f6731c5557a534bd17b5551d1ca2a4a515253694f51d064ec556ce48c4398ca6d570f4f0859ed1eea6716a14753f0eb1929e40a7e857b75aa883156569925157d5edd50a5d4ab28ebd5ad44177c4d1c5d496715e812d7a28d5a2edd6aa026dd6ab2b3a8559518f9ac2ac9dd563e153758ca8c2a6332f147be82acbdc5df68a1078b5d6ab21428930c72d67797a6455642ab119a283bdd6aab15acfc1674998eb59784b83b95f4792d8eb55f825aa59224cbf1527711e2fd26c7155195216a24b56a1d7a514badc49b24c16cde0575f47837cbd260960888d6aa7d37a6caa96a93b39dc5146a3a8775dc15b7d446ab672aa1cbbabe3a97d48c93246635aa9d631b)
(k 6 9 0x1b325090a367d6483a87797b261ab517e5165e23351233459fa7214faa9548c9928505b9198723e91ddeab3919228442b26aa147b5d16333f9e8bf1235885aa257e7929e3cc8417f5f63c6e4abd))
(k 8 14 0x54b242ac9284b1fe0a792165a16255cb5b2484d90a34965b410a396a4220a4157d52a764ab49092e1dd3207ba3cb56229c4b68e4b672b16890557c82ab50d26a829055687986efc1652e494187a9c1567afcb54e4bd3f3be2c9088d9f4ad9291b868378a1a9ebf870de46ebf6751e5b7164ad41b49f21f0e09faad9caa98e43883a88c93ce1e5e4147b175b98a3c3a9e8e5acc92b2648b188cec4841154ea9648551ec54d476d13e27eeaa758d1e5a0775aa8253cbc53b241deee29e5b538b52b453b26ceb18d8ab28ab10ce4f09a8a33ab655a4d4a3588a3ac4995adb451d043193e2c499132632d92e18ebe162b555a9e7edd15a096e1c63538bacb68eb15a89192ea3a7c0c747479562470d4cad5b2af)))
(br 157
(br 82
(br 141
(k 7 12 0x36432b55b3a8345187978b5b3cb42a5ba3694f5a857db4876cc1425e0a5562a0c7baacf2d0974fb1ebb8a2e6ecf05af8d92d266e0b3518e2ea57ed39bb3cb68f430d94a4b4cd5ba324ad82c7c5f94e27d2e0bfbde1cc3a5c61ec6c78f85569e63e877516a5543eaab8b13f43c3992c7c142babde2cbcd0f0f59af8dd5552d16d6cc1461d5fbd93e344c163a368f25)
(br 150
(br 177
(k 7 11 0x15512fd1b3a5fc31ebb2f55eaa2be88b1d4203ce548f75b3cf4af8447475f28e591a3af9452ce16f269d5f55eab2516a34f75b38b50b49b4a39ee1ebe27ab3e1c0a329a0414d46ad43aac496a6c38d0de74e97abcac9cad251d2f2b84f6575751f423376712b55d5d47ba894e144f70eb7caebf43)
(k 8 12 0x4f8b52bc9faf9dc4e51e1e48f4fb1cad855d42a395ac72beab9b7c3d9e7a59c57eaf29a195715f555473a88d56b1e4a21c2d54e11e2154eb121c8f5f11e439bc304f2056754a90e97959ccaf81bb1143caece57c92b1ccca8b2ba389cc9480d9c12f8b31e4a25c2392f9b95d1ede2eaa3cae7e0fb3d2de31cbf2726493e77af85fb1e8f2512e143157116e9929728650e7a2ce7988a1ebe0872392e5f2fe8f2bc38ad10f53199568ee9f13e3750f2b0c28c2a7d5323e2e4a21cc391e575f2869582b5a32b43aac57e5628725a08ad126b580a5eaea3))
(k 7 12 0x4145a97e346ba3244143cb256260d74fa2fcc6ac7530bfaf806a3568b0889489e4c15ec942d2afca5bb3f2a23c84398e911224bd2b5081dc5db19472f68ad42fe7eab8a72eb579286891c244f2a797b26aa0c7aa98731eb3d8e7b2f31e0972ce1e9e156ad05956a5eaf25a082b557574d40d15450b87aacbc2a2ad0abb1b44c997cf60b15)))
(br 87
(k 7 11 0xc1156d1026b575fdb32d4fab451c8f92a2a2c4a7a7d1f24227e028d6cc1480905a392e4d5824e5054b5594d42fcce27f7b23d1ca381f1dc4fe8e47af9475f92c61cbf2377f1426891e8e6f588955dc1a2759a86b4bd5d56b5)
(k 8 14 0x972c6ab0ab5662a1473948453ace526ab15648550ab3e9b449547324aa1926cafeb3db4a73ed7ca3863cbe7a1e4a730379928c71935f121c0d1e864196ab42153e082791b55a2b62a2c6ab2c5b215f92cb53d16355a1429c97cf94690ab593050de08d58d1ba39bcce3b825b59af8399ec8ed1538c74c88f92e4d49353d8d5646451e8647c941f4ad8297196896a8d1b92896c64bc92f51e8725ba877156a709f9ccde97c590449515468b9c6d15079829055b4905c54ea3c665a14f2d46e4b5f64ad4147b7d0eea28f0e147873696732464a8c31d67ba91136d8c1b4a1dd6c7470e632546324a398e9fb1d7e5a48451c667e2d431e86ad09754b242227721ebe0675adb459cee9137ac636dd)))
(br 162
(br 82
(br 110
(k 7 10 0x2ef0d14180a9f2b09780ca41c552928a0cbc1dd0e2be8758c9522415922fcb5214435222525d0ee995a85ceaa77548c72d50b2f80c6c4b96220cbac056a4044b9f41c60329548c90a3af4ab5190e7110ea10ab9794643c050b2d)
(br 94
(k 7 12 0x326a26124460a549c9a1aaac2a11552a94996cac3051e4fc82d444b553110a764b04fa1b49fa44256a3cb712c150cf4a0a2296848afe3621c9560c949182590ebf273058d92b48eae0b1d7e5b8946e7e46d2d16b4465b670c14465b3d25b05a391b0ab2d9465f0559849120d82518918da1c8da5a8284f28d6a29c93649cc182c9416c23262227e95ae78da0d8e5f0d)
(k 8 13 0x4949292591901829f44060a8aa342d482882ad4bb75446020725928f1128e97c04b192cb463a5e286b496b3992846c94b39151563710f6f97c368213dafc3425c2da1e2b2b13d8a8479b454ed22fd6a7d92ce64654d3f51d2b28e5f91b50e5e57d695e64a2fcab28e2376711a55cbd0ab7a1e1b0196b04ab93e27e7713f91a36a7bb92307312a9b86cb42c49b1ce5a8dc96be4f42fcf6538de27b23bbcfcc7aef572562586d27e7711b5398eee083b19dc7b9792f18254e5b572be0c25f1b2dec4a232d868d1aa72d92d7cea01b526bf60a9c2c8e21544dcb52a9755886cb407d96c050db4c6e0ac9)))
(k 7 11 0x27c3b93f2f09fa3c6c0ba9f50821c7797d550520a51d7f234cc34142ab28e5dcee4fa661a950ea4b83bc053212b2558ad43a843afc809228d2ae1a0bf86d1c972ac5341663247a38478fa6353ac56ac1))
(k 6 9 0x48cab5a847a833952c94056a1eaf2b91c5456aaa9f9019085ac842ad6b3992891a5c1f54b258a890a732504bedb478dc060ad900fb5795a7b238a89193992ac56a504a72ae91c560ad1)))))))
(br 125
(br 134
(br 159
(br 177
(k 8 13 0xa528a529249694a4aa84515522b4956ca5a75286262853384ba4e446bea3a8c969114a99c988a38c88ccc52b6b3add4256d2161ab9d4a1a29272c3236c95b17f4515a314d9509614655b3aa642fd4b6996d64315823165a12d62c643794a62b040978dae957969850e63ddde8b93169608a53165b7d2495d0918c86b91d145291919ca76284b9b4a9a2cb54256c950a7245535d2325855991d142ef59a284f111bba76332d3acf448a7a51c2f4a7a3c46621524456b6cc044cca3538a321eaead087318a739843a949751d1e5a5145ec641189e93d55d6429afd0e91177aca329e97755ec2ad043b1ebfb093d2825b57523d872f47918a318f4b6c33d0d9558ab51cc64ecd292564ac90349a68a299d7d156a2d64689112d2a499eeb479682fc7533dd425eb660b141bd4627585558bf60a965367)
(br 147
(k 8 11 0x534908d5b3412c9ebfb0d7cdf8584ee35d974e6049ee34c0dd6bf5b0ee4e81a38dadc8459f37456489136450a7a5fd16036b2fe244c489956a96aa1a227975bbac22d053c855257d825964931262d92ee244a952959594db4580decc788e1383b9b713e9cbfe3caa83693d935f49848c053e2d73d1226d087528cd5a4be21d23a7161a289ed16d62f496b4451d7b3dada3c27b470bd1189d2617e5f13c2757a470bea7318bd05b569a2590b6344468543e2f46a32eea386255d5d8528b44356daf1a0d1da6eb77175bfafe9228a6ad5a18a96cbcaf8d3aee5b45b5e345355a5ddfc4f576d586ceac4894ea3c5d1ec25d45d545c9e8c19c95bee2c2552229393a28a899a19b2dc585f99a67c9d16c21b3a93365f771465df26484bf4adfeab23)
(br 187
(br 145
(k 7 11 0x1dc48a662d976a7091309334bda3a3a5c15a5d90cee5585b4640a55fe4cef450b6910a9538c590ceec93dabc4997a1595e156a4e4c2955e5b48836569d1eac5859a97cce8e3644ed149e9822bcab6cea43362a76e933b80cd2b4527a02f3ddbd754f93648dc5fc5795a2bd23550a7c5896cbd3dd5d1cb65fcc5b4624d9aba8aee8d8b97d1e662b2a8d141dcbd7687)
(k 8 13 0xc91931927b290bbac82fe8abb27a5fc06d72d28a5154e2eabf4f65221c4b8d917d2793126578d1a8a6343aec3c9579e8acd1569669ce5b5319219a739795105bb2da41dd925db66522aa25265c6ab436453cf41cd032fd0897961a29ced7011454bcee539a31cc0a4999cd9b4e76bb3d140a4b366db3dace72f43aee5b4319354d8b5fa7a2fcd19a380d84a2ad3492c2afcf65e2ac646ca1d4bea16eabf05fda71a80cbe52262b0dfc1dd2643afebb0a52a745d08a9d16230117571dab68ca294997a1d7f47968a1d7d7f0af3b8c153b2497d1e3333))
(br 87
(k 7 10 0x564a554c56a8652a8c32959bf9772312faa96f1968612fb795743c38ad16f99c04a9e1ce6972be1df4e2be3361e4625e8139864c8c0e701af8afafe33d3cccf60a9901d3ccc6625a2b643534cc90a5aa1e1ce6a543a9c17fac8a55dcb6a666d7d0c542c868650d1925b6d9997932648552a1e04908bb96921a1db4c6b26cd887bfd664757)
(br 197
(br 67
(k 7 12 0x14759c2e470de2709090a2705f0e4bcb6cb68e5b2cea38912a240d9cde2b02b57a6891d4a176d12f9015fd6751cda2318796a6215b210c6bb06d3365a63642732c83185daaaa3d64e72d0aba4d5a0a553926ad399772142d4c499552c288d4f2e5f6ae5f4aacbcbed06ce0214a6bfb6cb4b0a5f19a3ccc0976123961bf8a3146592c2afe5eaa14e5b2db3310a11ec211ebebfa8e8f23)
(k 8 13 0x1e4a2cb44f95b210d3cb42235fc6c86ce770aac84bfd3a5c908bf09a9c4b8908bf5da9cc628a90a9d5715790decbb49d4c18442a752e59c8654c1ed2e233553bb3452aab2149ccc25ea9d55474b8cd2fc5b24266aff3353c8c16831592933b8a3146935fa5e246a325e97c3837a8d5306fbe919c7cceae25ebf25c2036b4a46494daac874e51e4c5f68297ccece464a289166cbc538a73acb553049afe5a0814bcbe333305597549ccd7e2449729d4723a397c25cde14f570aa99e4367af95f1bd4625d570cd96d1c5393ea62024beaa97141c798f97d5c5077e2ab8997d9c96a32ba8d1b394597d1e6673))
(k 8 11 0x5fd6b0c6399192b54659d6b5dd0c51ef7332b22b32156839e1e32295a22b40c6cd56a8c5b6d6bb91829495b6eacb6dee678d1761235f5acbb918488cf6d28f7b17649d9e662f4812ac52b4418d9aad51e8c488519455dd9d57a1824cabb3e8cb3a8f7b9985af3757919bc17d81b391e11cab568b5e9e320c53664294ab4594da52b44a298755eb319a18cbb032f51457ecfa123347999792ab81286aad64bfa8e5ad7f575475ddb64685))))))
(br 147
(br 145
(k 8 13 0x6bcc497d2468c182dde4ec2a7af997b1cf413e0aa48b5866aa27d0329feaaa9b0d8e7a2eac6963b4cf4416c3512c211ea35e94f312c29ed268e5145387f23c5396c4991e43d593d1514394509d2f94e57bb93d14f05c3d844b6b229e0b7f5dd1f4663151a2973a489315d2f093b9d7ca2a92592b62b8759782a4bf49dcebe43c68a2a533d06624d24274a9bad46ee4c433514afaf248666516b607bb5c14afdd663512ea1ed7f49429752ea29e0b3152454552908549ec90af4862c699aa6ee1269d0adba851d8eaaa9b0cf71e77)
(br 153
(k 8 12 0x29c5febe9f12f4f6c26d149ae9612be8a51521a68cd5554506f5269d2bd633b90c3356725e82e653a27caa9dd5eb1a16d2a529a2fe8e13a935e8ad2fd4e63c36b1f5f278a8a9baf0baaa2935edcca2aa254776546e75f3b82894b5f0722957a272e67b4fcc45868a2fb5fa6897dce9227a1fd925fa4c4092664aac0e66553864a9cf615f4899c530674e90d5614cad17c1cd5aa714ebf498eece0f63394c35906a909ee8ebe1aee60f6412c3692be42ac393b3a4d3ec1)
(br 177
(k 8 11 0xa55f95996d24085bd93f596c86324acd2c30525b5952829d7eba836732abd860a6360d1c1ecc618d4630a5a6d6a5c68b39eca52f6b3b04536ce3ba0c55d823476b55d4a63bb84f8c927e0ac11a5a38c18286d244ce35cc1b5a96c33d0b493f1e304d9bd85e8d93da7c828b4cf4da157af3f93d0635e4f29c63ea27b28e6d19a6bd8219b9936dec2f49eac3a3a398f68c42926a36904ad64f6d93193d27aa529c17f51409923693d4731)
(k 8 14 0x9114727d7a4f44f5935f27a68d6c9f310a6d9c96dacc64f86348a94a283b8bd4fd6e6212dab9dc48a7d4a09d528b0cf5837b27a4f53e1821dd469fc58cc97528cc451732a528a68e7a4749eb249ec1bdd7c5a52d9e82b6ef2da284163a3255a14f5f5fd1409ea72d667bb8a2ad31db0cf58223ab0969bbcf4cb94a57ed745a6d9c1b4c1af83d89ca7b39452eab5af64f6bf8d2ea57d3b613b92d20b612143694aa34fd6d27930b48cdb083db57619ea929d28a2d677292a2d9c861b482d15772d5280fe324cf5f27f265d95fbdd1459eee51462a0b1db0cf4bd93f47608a2d7c5fd7518ef7470867b04357e42bd9884e982270bd98a1c10ac1a383f91e97d1f1e6317a274becf43264b45529dc4e92d9e85950b2d10e9da282368a5de7a930c6ab60d9ce773))))
(br 153
(br 163
(k 8 13 0x8ca92971194bda4bbaea5452582a5f4d151cf99a346ea4652582cc49686f5492517f2d3c8b1c942fe932d528275531d1772fe5a79554333770a980afe5aa5b489285fd265aa523a043afcd15c9635dd532d52da45f8bf5db044f671499687925aa54b8b0a5ed22fe24c96dff3ebf0a4cb6ff05988bbcb56306ccb55143e7c2cac224f3ecd2aa58766c5dd4334a4cb57e10ebf53aaf05918a514a653440c12c8a74ca4cbebf098cd0538da932f8a543afc5066291b444f530d19889d1a32d528a5608b1da459d4daa92f52b5ca68b3b5d63b4e5d2e9f)
(br 171
(k 7 9 0x12719121a6921528aad44b9d2646214579bca512f4bddcb18a957c8f1e7731e35cc963c4e4bcbe96120b3d60c76d36715e476d2bb9612c36916d90d3460a4a4f65b77be89084ec1648415a36d524bf97fb18a957d864753)
(k 8 12 0x3b93f7328aa692315e813b93f6f29c4ba9a4f81bd2ea69dc9fb7b5cc89612aa870a5c0a8ad71455549a40e2ed3670cba5ef62c20d752a0692a6e2c2ee937312d52b1f433b91150c25aa55c6c225e23451764b4c140d26cf7719f42ac61dd010651dcf6a9578bea1454c85b1c8c0667757873b1a94b187b1cd5e4fb072e27a14ba3b0a9c1ed5e4f4e617f11057aff3a851973685d0f530a5499630aa3c93bb7439610f6cbd4d5e77bb8bba742b4ab27aa739b06ce54d7d4944a4a33118124251a9c8c53879498731525386f1da4ece29c9ea4ea620c1bc85908fe934fb0424ab3d165e161a9c8e7a2bcc190a95af5f)))
(br 150
(br 163
(k 8 13 0x16328b892b3772863349e9d6c769177a185e94f3d2da53afec6c10d5e7e861778b30e87519052f4a7b1cc429cd75bd7610a872ef6f0b635c879fd5c8cb98d7b495b17e68969bbd0f3e1e414f7711cc6c1146a28653445060acad0ed2a5b1d9c2fcbdbb81fcc6a7c39052956948ca8e2c8290e14b59bfddeae1e505159365053355a2b2872b305c696467eb6b498256468c1662850d1cf94e5a57a292aca949ea5d7fabddce617e98b0a9732f231315c923cbace18f46590bf6098b988cb94d2e62e468528a0e6304c74553aaf77b1d4c19f51d6c51cc4318bd2879f51a150e0d1a3e62a303cb043c90ea5418a551d6c21d4a2949e9e50617a3751a5ec69f)
(k 7 11 0x1672c60c15da0377a9df45ce8a2eebba4a421af9310e4181868a876b9450834397f31c16eebb2ee58505c6949bf8b0d072f63a9c8c50d4e6b8b7aae5da943785d8af77169486ab8752d0c3aa4b233b825d074312ea34f821d7621d478300ce8aaba957635d2f730b4a1d6f52d0ecf2f))
(k 8 11 0x1dc42a7ac9a9c9e86376e93c9862e7a93a9b5c5563aa9d5c5594a5381cd4b875796726254ca39183c95ea32627342e1d0e31e43e7c546461232b9df1e2eea6af060aeea212f9f091e3ceeaf629bc2ed1dcf8ad2ec2ee46c557a16af4319248dae35d7bd49434c64a536ce24685564b389faa9ae55491b5f474d15543b3f433c891e2cb3856a5ee67313e8cae691b5d822475732e419477b1aeab957a4987a1821f0f43db8296ae43dcef6770a392a7d5f2f)))))
(br 94
(br 144
(br 162
(k 8 13 0x12fc58ad9dd9ca18ee97b5c1528f91819573afaa5262fd472712a56852ab460a55262b5763258a0a32a64e152d70a9baaa327db9dc28d2393cfc16bb6e4e7e24c4a94d4fd26670f624d4a77afa5f6721e3403389ece19ca714e9389e7fa713f56a1d26126a714eab95c5e4b9b899353eaa87a9c7c2b519928874be5a4bd935ec730c119d124fd8ac92a26093f6288cd5e5abbcd85c8ca104b94c51956cb415a659f8c99d8c9b3b171a2e64b913514b419d12a8cc496b46a9c8c6858b3faa8afd5454647498ea14cdae2594818c8195833d193254a92527ad717da6dc51d448614649d8b398da99cf26ada7f3d14dcd94db8c955a1ae64864ede7e730853089f449958b09)
(br 148
(k 6 8 0x9fab63f6d1af4925f552aa49caaa045264e93a69831d1098e81564f75aa95d35d550fa1937556e354a59caad6c24f5b84b5d8b3d)
(k 8 14 0x1ae18c77abc942b49f35e5a167b8cec14a8525d5ad79287323e20d23849252471d42a2449cd7aaac448da33182be4fc9c9d33bd89ddcc9ee4c065bacf6d333b392d15f33cf67e93c58428ad52cb419a54d54ca27e973348f962914a829f1ac935c326eb5552cf49694d84847dc58325beaac4294d4c48635cc93c82357e556868512a5488942e2e3a10a870ad138899f93e9712397b5e5ab90bb56ece30460cf460a7b4f6b8a4a7f2d0ad277a92eb55afc9419cc1a7898b249895599c8ebf1d42848d3d13d60c95af430a739cec35e8627a739dd5c5ee3a9ed3c6367b3f8489f9cc1dca7af97435d76122870bed755832912870894394e24a794cdaf5f39a4c4f5ae10b755550f235885353f39ab44f6f62ecc62b4e6a719f398849cf276717fc5d5e3f53)))
(br 132
(br 169
(k 7 12 0x4a52528a928d9e4cbed8e5b1f05dce7574ec55d93459291d0329ce8b25b3a5415b57ba98a47c9348e3a2ae93143abc8e4ab11258eb34a28b1cee4a28b3b53c58f2e24452d16ef3f9489332439a2264cee3a0184e69725487569778d474529773073e0ba43df55a244439cc834bd8e3f3d)
(k 8 13 0x4752d165968b0cf4a690a52cb53a29653671459299358d1d0b1a968b259d9439182af07250d75c54592d0cc7c8eae4a463e8723a792525a14aa32ae4b3b504496c615b52dccbbd8ec258e533d9384faaf2d25a92aac52891cb58a2955649503610a551ca42ef8d9e8d7246c992d165f5d05dcbe4a2fc2964f3d23e47d5792dbd1e25e2254a1136162cb4294c5b0cf53a24ad713d938becf49f7b1225ee3a24497a15ae6327d562469792353d2f0831964757db9dc304a597dec9f17d30576b596352d9e8b49043d8d294be8a0ca3153b670a1cbe8a2cf6951aec258bf9458fd8c664a3c9a876bb3a5ead96957326a350c1929d938cd23e94a4e93c9a878d0ad0a2359ce3e2d761938a294628d3f8b15b5f28ac594d8e7b3f))
(br 142
(k 8 13 0x274cd1aebb94da39474f8c15a6ce15142d552524aaaa044c6aa62a76c22476319ac1a28c92cf4f94d742e569888c1262bf6482e50f7727a58b5e465453dab8cbc8c3177591d5531a3867161b3d8cb3b32baa744ab069f53122668b4d84326c32517591d56ba2a2255833d182c794d2e6c1498c164d9e9327157ae8c1ac4428eebfa4894b14d1526ce10e24da545266b49332eb69588aaccd7e66d1c2468751d6266d5ea72d)
(k 8 14 0x13b4962d144e95328b31af8775de5f3d123b88b9964b1a53770609e6e24f6c753af85fac35d2ea5872353a3c94584b4843c7e9e4bec29d3368a28b4758ca386495345336c613164a9c91d1c98a536316e344cd31a994924698b268a065b1d1653772aaa2a620a9a2994cdbb828b979195598aa6c761175545225c4b8ddc64eef23048ddd12626e35317751cce51d5363a2c7e7b3f2aa1aeaacec94cf6ba2df5d17e2fccd0635497217bb8bf334b353a3812ea3b0a7c2c7851f6eb312665dda954a533d0baaa7125186895244dd4c5b4d567f2d145a495709f60c94bb96313ec1afa8f45ae95525e1569fa3d74a38ee25e9ed1d3f49968a398a2ef434ce5f2d15604aa5d3a2555747123ada2b344b4cdaa862a76fa948a3d8caba9e2fac1b181c53a4921e34156915f89d19c19d82488b4e3772af1fa2cf67f19))))
(br 104
(br 130
(k 8 12 0x293091719393e24ea1e4ecf2d0a58483bc86de8f28e8e80e7579ec7cb4857c76af23848a1c8c21caf52647570fe33e64d76732d37743963a385795c4255a5da1eaf1f9691d052ab4bbb3aae7390d4c4854a213215ec3fd4eae15c91aa428cae4f867b39631cea72da396754c28e37a993f2d25e4f8abcb6a70913e54eae336cf21438b12122b867bd8a5b3a4c425464384fa8ca913a24b3a124c43694b7b14b6766d864eab)
(k 8 13 0x242486ab230994650e232939090920440ae50a6d162146b19095317251d9e02a5121578ad222beaa6af4e9270a3a748dbec652110e418ce4453a44436c86a609119e7f1927321bea54849214252649e02a555890ab4af0af88a048c95a4cc43a8d5e9d242486224850927f19aa9472428cdf421cda21d5a1b4ce9323228e129d4a84c8909941855b5784a4c9d52aae9a14b0117e578ad2bce7530a549923568835c45f50f3f54d5e9d051e7f194843da4665aa833a029306341a754aab96b349092d4e99a33466a26aa2ce6d224b90b94e912504db534a83337bba8666f775afa5b770954f6a747988b9213530ea2735366e144cf46424b924e99a771ea9d56471d))
(br 144
(br 74
(br 130
(k 7 11 0x286a7b5c3bd5c928d74ef26bd86096457a166664d1e1679ddcc09353b054aab93b4c63ead39d4c93830526ada9852abcaba4ec123e1b2a5579821dbe8c1b3847c66762f298ab48f1324c52356d56a3451258496d5355324bc33c8a30d7c790d1e31f510c92c50a549ec928abc76a2890399855a97aa96723f53057664f28498d4aab)
(br 102
(k 7 10 0x62a5cad10e41abc60832b054e10633a1d5e0972b832a9d0ea524d5a7311a2b45ed0651abeaa4fc9199c29e72c114aa8887086939f982ad086bdabcca4fc25ea21bc979fab45686553b0423e87a9abce7451191ed238490915f395286ca1d271b24cd44a1c2420db2afaa89399c4f4d69110e0d339339412fb3d464296bf55a6852d559b10c67a2ab67eab)
(k 8 14 0x4c493b0444837902af4269a24c1cc9a81093398578e64d40d14b960e5ca897d448c1a269a11fa9a9e63550d9a297230ecf9cd5747ea61dcad2c42b4e6a7056d4ce6172ad6c8b9588c76e2b446d142c6ae8f8ee8f2ce31aac3055a44ae70635c569626ce845b4579838d468c1141a293b2831fa9e346c9737d5694349e7b5b06baa526272649cee62faa0d5cb79a1a2d7e8785109aad34caa51579d8a2cf72e28698ae6d60661dea323aac74182a52be4a0ee44c94578af16cf4e613b8ca9c20e4aaf0c125d4e57892d54c9529ce8a30429db4c291a8cd34b684fa069b2547572c5)))
(br 64
(br 98
(k 7 11 0x16d13f4d4742949f4389f4bcb460824e5c44943c295b6796ca41b2c13388e8af82d3d2e2bd4f6b8932ed334fcaa925aea5bb930e48d5e6092d9f905a7e34b22bc9ddcc94992ad0c18ed3d0a65d4f25aad8fd4ca18a72969a1772f15a29b8b5dd5e5a2b466a76a7d4c398a5cc887a7d0c21d27c9c8e7e48c4fa344495b2d31a9c84fa9e576bc65820ada99cc20ca99ceb65c69b25139528834bb355f45)
(k 8 14 0x1dcbf13e5d97eb90c61734d5d87d4b5b265087968bb2fca3aaa24151aac8cca17928b51aac8cc14c50a2cb3f194594c1296db6728a424595679988757a167e4fcd3d4e3ea72ca8c93f10f67aad5e5a1844d022d16aa424a7a6a241454f3124e35b4518cd6c12121cd4e28cc218512a592ab416509a59a6b06324948cb051a5343e92d44cc44e4d7558bc99489a9c954a4cc60d9caaa7c93ade224a7c598c48efa18e761513bc8eaa64c60d46622944bdaeabace6d10926b06db4505da9ed714a60d9cca48c931cc64ecf1f538a6c96af5356c145292e4e42967345938449235515b304cb399283f8cf2727e871121266711287b386593889abd1411287b3925abd4d5acd))
(k 8 13 0x224ab25ab917654c24e8a77ad8649ae27327b9a4c4b6de57e8b43c29948e9574c455ea725478ada627d22557050a5929391259c89749eaa7d55b340fe932367a49c49a5d252c860a468d24637a4ef22aa3286549cb6520de975cab41bc49e34824ed2747889287855c8c14c46492949d3c499832726635cde5554a21c529624395e492673b9fcb4105262daf611260b2556294d706f4b9af2f49d7325568498b6bdab493a3c6b84964e89182ad64aae0a24e9312749810b27c9a4ef65cd77674ec2452628c4992d999967611ab6aaaad4749fcb407a915891150e133d24ca4939592952e1853291da7e34b228c4ce5ed7378a358ae58a9f)))
(k 8 13 0x147851674ba7b45147271022d6c9a82a393c049d8b93a93b1d6aaa2c6414727848b4947095245a6135d9492716737963848a51469780ca42239751e6719a288710a4ea76466c7332a62ce87b198c93097b68890898c9b5724ea8e5ac52eea3851a242265a8f2ac9e97d9699612183272aa4aac42268a42491aa3394acf63a2ac514eea9c8ca88de13a77588a9d6d3147458ea723a3ce455d4a8fa3a18f8ed5e47090eea994747eb6177ab957a3d4e462c50123aa396219602bf09f479568942977157471b22fe02972ae775280bbbbd4eae2c753a3c8c2ef01a995305da9e151251e7b1f4ecb60a55c3a8af9ed15551571d4b395f45040a8e4e6db591fa3c049e8d919349d144b6c22b68a2ad460a396d86c7278085f8a3ad8a5b0c04134968938f8b4d86666580d144cd3a28a4899d573d88b367ea9)))))
(br 123
(br 100
(br 140
(br 97
(k 7 9 0x4bca785f61b2f3ba5c978979ad0dbd947434bb95257d0cc6c1077a1a8e0afcb93c5c9de5e0ef4351c278a321ab93bcbec64a51b17294d442e91a2453b7da7c543b8a93785f2829d182b50ce27494924bea9418484be992a4a890d3aad52e57c4291a5f0be1ddaf08dcd97f166f0c55c8c51d4e6975188686535a44248ead79bc44859a7a5d573f)
(k 8 14 0x10d0e6ab5dc31a5608f55df447d4666dd1065597d1577fb18c7df69e2aca29245f1931573335d47173f12b2670d6080acaaf0a1bedf6395a664ae86c116351e575ba284ad475b2562852b4194331b044ea524ad5715a7abc0eea32d90620c9623d5614623c4b4c9572b5dd2e21a4edd43aa521426d55a141d61a4e9410a350e1b2136a644caee5bc4ed654342d3e2a106244bb2879b51894d0cb596bc184bc368699d64a8c74e66f11e0ea6f205462be10691acd0d2e4b2662528fa188f25c519bcab5fc2f91e4bd0eb211f518eddc95a52145418e851a0c28cbe9710663099478a1891d1c35461cd2e6f12e51c2347aaeb3630419568f19da195697bbd3e7eb9))
(br 134
(br 142
(k 8 13 0xa2a7a9fc8511133afa7f4116128f3dbf997283632393d27a99dcc94cacde153b08a3da5419eaac67e832b26624e634ae8f7319e4c958a393d9f93d95da451ee695d05325065249cbd973a9d1e0a5f139b09052435f9e93f14b052f9491474cd23610608609f6433fafa0b3d0e8a49dca392751f1e4e41855733a9d84608c1168ab1835f21cf6fe27aa52ca1f67ac1282ddb989eaac55d052995df45cd56af961156afb067a2e655abf338884f6d2ab2670513d9f89fe2ce64fd864fe4f5f908c32c26ea64074a5b08e62676161aae825049ec9caf8dd186aed8683330995d55657d2b60cfe5367)
(br 147
(k 7 11 0x51888d1bba9515068c456b3f2520cb3f256a54555755145152af608b0ab60c73dbbce54b0507729c7b9f83ba4c61d9c5cd0661d6c2bd069e9a377528650a759c83bbcf4528244feab2bca73e8a50a74894d276160d7c99956061be87fb9aae924854add)
(k 8 11 0x28cab1dc8f0de132814197c246ea28c9d3061b556a19c836c84c6d05331502aa8cbb419830af5b2ad1ea5091504ba121206fa57d426f5de721b4a18de770b22ac7f37cad32970a50c7398d941283119783b9833315fa188325d8255cfe522f72f03ea94a08a396cfc836112948a833d167908b095f90d6e7e5c4be8eb5f22a4568729979deb2c3242282992f84ad1e1ccb392e7e992ad2e12e60ea4146772daa0a5e5a3043bcfe436761895aaa972564852b50b055e13fc5c452113f41a8490d9c15f50e26433d0ea0eb1196967909dc1573d5085954299908a1132dd1325972a5770761a0cad4b45)))
(br 149
(k 8 12 0x54c2ab394a676a50ab5189da8c4a67757aa8518689b4e73bb4abc9ca7a4e8a8a157a17a5927a6fb489cb4426676acd465ab903e87d3fb755623c3770e2ceddcf9cd4f11e23d57270a70dd53a5ce6285573b5287d13255a76468fb6d2773d161409562855ba2cb55e554506865a455d56b2157553edb4156a7d550ab0af49d9553e81befb3ba1cf4b08b0aacb6ac299ac94306fb2afb619dcb57321156a485398ca7ca4a99512264294aac295564cc90a965367316fa1726ed441567d6ec865a4b5751737d0ce9f5bb5329ea385c9f6a29e98b61071674fa0a355ae7474792113b38d858b49025cfb3bb08979e8ce9f5bb29b48b086152a7eb901854a9fde5728f1590e655a95ba14a9f96573671614b8a76eb16831d)
(k 6 9 0x5652114e23d5262c93a82c5a3ca49334ecac91c8fa0d9d571d16194855d0418d531dd67a0a3e3a57c23c93b9839ced454baf44788550aae42a5))))
(br 85
(br 140
(br 159
(k 8 13 0xa910a3a85fe823ad8d262a4c199a3c23a570d175b1a660b283112934785986a1c24aa2024ea3595f6eb8b358446f341133608c5ddd53754786091d2b17dbb8c143dfe1a9112ba088f94881a781af1623c319526b2e847d3d037d17f86d1e3a10e20c5b583333ae2cbb9022c68328d0f7f11e256994a420d1e86c76c621c21a3e6661acae419c6094287bf97710f7f1455ed0f4fc18c131e0e6a1538af906a143924505114c97909ea663b0d60839a9d426d08e09e9306b279cd4e08e831113991122273239341cc8f1d4386b0d35924d2e91b18611ec564e6470933586ba79362c6bbdfcacaef4f39a9c445422e4da51d111435924d828799b34ac8e656473c590d4751137897c34488814b886d651d444df8bcb8409844446b5518230830b050e6ba783a9331c842e2d1a6b04d472c591a6b0d70d60a1efec3)
(k 8 13 0x30c5667aa2ddc3c91e35ec661d3c6094fc1ae626a37b34c304cd6ce6a727222b55b9b5c40840a0d5204d8aa85274fb1cbcac9522f572414996eccc6684be4dae14f8aa84d797860a1c609bc970d753d2f47618c31737508f6bb74b9aee686be29c3591f750ce618cd4995e9ec199dec2aa7fbdb461af8fb995f0a96be3ec60bdd059b0d22b4f22a544cd0dea96eb5e5e64cbd8454aed700bb5c868fb1d3c92a2a6e99358c97dee1a1bc8f374868af47b046bc571f73a398c2e4509cd7ba797b087ac959978cd5fcd7a39cee61ba94a6b6f21aaa94437aa43755ba2a5e1bb45abd64615599788aa44c7a52aad16de7312240853b5dba1595cd44aca462a23d0d6098ec62bc4352e5662ab95189498facd3cbfb1f471478e8a96bb74aca3a1e4204af21a3e8e4d4c7a848fa7b06672b))
(br 149
(k 8 12 0x2045461aa521b4105cd9c5ec516ce509cee62f2b3a06c72514a204a9b182e44b8519e8a1513089b23e8f738ec3682c12a22d20de7d35ec28111227f0dbe8d753d3baad446691d3e91d8686a63a7d436fac16e8dd23b0d1ba2a51d86b044761a28cc79bc28cfe814b88ec354ab9a0ca454d7314e0fe43dfd137d8e85f63b29b3a1a3748ec368213242a9435e92acb745cd1a2f439a38de409475cc834cd4b41508a6a944ce7e1cd2e1cc9b18d4a25cae0b251a5cc2ab2c13fd0414da99cca34b88156512113592fe566c2a6df4ad52cb57321)
(br 134
(k 8 12 0xbca0459e662c699d9e7e9b2833d0a34cd4a09aa54768224c1f482a50fe816ed8493c84205212a25155990a940a590cfeb32996894cf49f8991fcb1a6729b3a6e82b923a137332c29fc74133b0a06fb27949271a3318cd5453da9ce49eca60a4946c4a21fd5210232d8452cf44cece9b66d8c33ace28f251271bb9d1440947173539e8215733d54ee651d61172532c60df5799a8e9bb3c7682c116335c4dc9d522b78d12e608b20d6c1c6854a5c4bd86c132dcc4c8991332f5291d14d5361266a392115290ccece15260e431d9fa6e820f2a512e0f2611d54a328a513366cfd369913693aa65b11)
(k 8 13 0x12724f1522a2449b8ed9c294a9acf1da0835acf1d60ca45e93f23c48d9e3a0a53497144af54321050973152f2c1a08d74844d99ac16e8a6c444cccd60a42dd0c1a7860b36e622b5535d8741bd8a92e4454c117260e3e82184c16ed3c45572155b4a2515888bd0a3994a3a778fbcd058373318222cd9da4f7b24f9318224ea3d062363035f41b1cecde58d474bb0c96982183296eccc1bec658cb55164e18f99b74c12e6525045caf6421532d05f5838f57e4f418893c506222a4b9096af57321447022b32704ba057ab90895a94249d5311aa8b914619b8f9996306b3360b744f6c7419489ecf25))))
(br 97
(br 140
(br 159
(k 8 12 0x26c0bf634d929a1893129c5a6f5e6f57c53d822e4a917254f0cbe831294356a11d86a4552315729712ea790d25b4553e22106304de4352f8b8ea5420cbe28a810be999483baee434b29922450e5265e1ac15a86f26c23a6f1de522526f6089d06bc5a87292ef332fa0c48a5d521bc2d8de8731e091a18ad40ca41bf171dbe87710e3781d5337721f865faca0c1dea213345484be975c9842d6525c85f5184a535ab8b9ac9e4b5438acca4ab894d6535e197cbd9591cf06183352d4474ba26eb2b9e1a1d077f)
(k 8 11 0x434d797b044bd824544ab050e45410aad2aea937b0526164d7152474bd5cd1c488b72f4bdec10283549971114190f4f4a8871725b28683bf8bd097a6506b98a84cad48daa49b2bc4c9592d435e5ea94190d57dec10ed7978af26e8e41417299ac8a99aa0c44a6e87a36098c0a98d8874fd1883b088d4145c96c1662283ad848d64ace8c121d1d0ebf4f17229f614d6f60bdb0d3f1f2f051502acc6ebe0c554c6c54c345eae65f5b4b8acc34145231b056a66b237ae62a77))
(k 7 11 0x7951d7ab904bca5520814bca5720c6d70976bdec9489b5cd9d82b50a92529f842a64eeb94b929129295531106ba965213fb3a66232d27a8e84ca5ca514b295c8a90ee295369988892b0a654f44a499b3a6d83415a8a512727b2f2795f4bd433192128729b3b060b0d))
(br 94
(k 8 12 0x46daf1d1415292e2a6d7145475af5f60ca419512126d756823d26d753849b5c46cf244a95432111d6080818eb05ba979482b52e0fb1d12940b5d4edd28639946b90b90e6a5968b0cb440b76fa2944337682a190cac5c8456f6456cf11b095b3066a222d70973066b415a8449531108151d2eb99684bb5c126796bc84127298e96952454d0424ebe50c934ad2f296bb05bb251028882f98aa3968dd25d2617353a3d8228c9712f29127454888f2842d32b4fd452594528a29f2b3f90ce616928f15a7cad3f51a5d723044d686791528d30e88a8450c9fa86be930a19432b091516de516873f398a7a7ea149a5d9a51c6350c29d87a196c28f2b398a28478da9cc649dcc498a73182a526dd3bd7c9792f0a949d0cee0a0d1c11edf63438967395a5daf19)
(k 6 11 0x4da7a9795b099a8c9e42189a88a99ec749389b4f4a2e8cc654493ab53da9ce449d45bc84da66a32127a266a189f674d899a869b4f4e25456156ca58203050733b1ca4c4a669093d94c9da30d)))))
(k 0 0 0x0)))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x2000008002000000000000000000000000, 0xa8ac02822a0000000000000000000000000) :=
  (br 119
(br 123
(k 7 11 0x12d2f42d93682899a8aad918b9a0b0429291ab5564144360aad60c84314b89072591848d134905ba1e5f0d5a88913b169448870b66f60d2e4a9b0a992a5557111572542228ea5557231052f53a28e9fd5c9ea455686a25525542f646d70ad409237d2724892d246bdb8e2c4b512b522a273235eaad73192428c92112d558ee891264197e7e5952d91848d3f454358a0b14fd498e92d4fe328914196c8d72c9)
(br 91
(br 95
(k 8 14 0x2844490ab13a44fd0ac91920774655a85115a88f30898ca43494467eb5509413a48b1134d222a8a9432642b29191d321a48873a6233f54c349c8790ea2431995a1424cb211257524eeb550890a84969d43029b42844a6d173b64b5449893a682569a8321d52e306d9d85b5688a96c439b53644479c24889e63ac54808951b4eb2d5189c9d48914a29475448754a9dc3aa2c1b4ad4a844cb4ea8754ae4c583a8755093cd60dc4693c1d4d219289508a13250a5f2761f8d2509bc9996a524b5098c6677332c8da674d93f2aa3f06d9d81dcec4f0923699e7e69089c094528e7e85458a296419e76958fc267199f94b464ad1669212b9f99e221123e99e5a69214354a93585619d452d404719c5ccc86a14388095aa123a8095ab10aad9d332333f27b25269d)
(br 165
(br 144
(k 8 14 0xf313f5cc6bcb92fbbc14374a1a69e6285392caa4cfd1f8287ca1906448c16e9713cd92304c9176c68bbb8a860b6f0c9cc95e60a7e293311ba4f593450f85c69e98ada5c70639089438756496582a44e9b78b4a897315b45dbd4f0d6adcff2e15a8329aa19dc4155e305074f29ea1cfeee5c54d3ce8e57182c18c960e7614b731424d87c3b8774a9165727826cf252a84c9136c1ab8c116bb8a7636982c948b544c498aec6e99289b7a1a244415929522cae4ec32536851de6609b9db24324ad9de3456ce692c709141883a68509e50ee3)
(k 8 13 0x272a7cec2f7096e848a1d3b09b304ca4ec9edc523395acc4b1864a2471ad6622235958d31cb90d4468e5c4f9026d12918894d7cad67215b492bc6496f50dbab91ba64b8e131f0dd609d2304dd1699dcc5922633b18298c16732514997a62254a912b615c87d13a510a93545363ec7cc9814c492a9369b0819d6b8123f6b86a2672214792bc50a7451d5e59c9b9dcc42153add9986b2ea254a9ccae42a4a62d506d50a32a4914c43e534d1aef052bc3443a3ead939116c935b1ca6b8e7f19272b3952c2a921835735452536c7649f2414b38f928531a3dc583139609f2650a351572718c13258f410b99e4a5ac94d3247584d5e3e59cb09c73128a438bb9dcf6224c44c786e31ba60c9e32aaf610899d85d546b9848d51425c93c509726598e66332d))
(br 65
(br 113
(k 5 7 0x91aca54a29233d28e5ae7f210a38dc4ad433f90857a84a0aa52b4d28e87)
(br 106
(k 7 11 0x9190da4649432d27e256661433190c6450b74485ba22a90ddd3f8c8a127ea9968dd2ee9fc6495a2b2db8896c848a88faa490a867f19c19d4256a1142c19692b142c16e88a96a05faccfe42a18cd342d521090cfe56a93065a305ba16aa125644aa63287)
(k 8 14 0x1130120a27dbac13a4668ea79a0ac90911ba8b568e95292f53c48587a1a5faf4f8213952134d2e90f2f2e627f2b968a792b53f073fa0c848a91227f1f2de60e7f213bc154273286304be23ec941519bb8c13a62a2e619cc1a79051af828eed72f2d62e6dd466ef472ee53d773985f283afb78a52bf0f439088298257d3c18257c169f9b0dd1bb4fa895e37583730af5095208d50c141b542dd6097e6625f8b0e915b0569cc2ddf071f2421d287d3c7482cc48881ba8760f4f4190a0b4f1212ab455689091fa2e0f0a2d6486f65b60f4e089a4c84504ddbdc46cfaf0a90e939ad63e59cbde8d431050f8e78390848a3305988f38e91129b2123246642872925049190c169f9b1928c9314bd21508dd326ca2624665e870f324297a8682242a16eded8388e1e7f0d)))
(br 55
(br 185
(k 8 13 0x474a0839934a5a28b9091c9ac7459d8b938e7b1f1922c6ab97c5165eabebdbb2b13b1732fb4844a74b96ec6447eb63e6aa1638fda44db04f9648ade046a87e3b9e63282ce4a19e69d8e34343a9e6c921a71a8682434f98c8ad31c5165f0d829093044f9368489b4244da2c43811474be1abb0a16a9c6791624247950a95bb210e655c871cc304b69b2f8829576ec840f24ea6dbb19c984654275414a6982872ae7721ccc1ae434481e486895282d50a4490c5b50843157aa96d2a4bd450955c9d5054f8b904944aa444a742260aa5458998da5aac20a24f33505a2a743ab544f9421b63eb938d3626c4d8dd143812689d2849b3caaa7508639b5d0f2d)
(br 195
(k 8 12 0x12f0a243d1c21dba82cfc22b63979154868e4c521131a0cae7e22a90d1c1b62a90cbc1b4be316a94390d62c5c9c64861a6d10d90b14ef3fc0a8431e4260c41476324648ccbd212aa62e332b5091d1ba5c54d8cae408319a688ec64ead518b8ca5e53656a1b1cef57183978d59586531c1dc899fc34a69e6a1a093115ba3cad2f256ac8f38e8873ce633f6e83ca2421e628ecfe3311145486e2a68c1ae275414639c62263b67a1967317630316c30190d0e5e2566d4749edd44746dd698b3c8ddaaa1c21f16172dd2258b71175314464652babd368e12ab9256a10962e4ea6b11217275324d68b0bba6a0a142d531c44ae4ea77152284ce2e45caa4a13aa1e7f2d)
(br 215
(br 159
(k 8 13 0x14c0668ba290586b16772762ab192b65e3cd7550f362ca731ac56946324ad0cd1677c18ad38c97896d66eb19c9d6c1cd460dca2a2c8fa8cd666c51676c5b36871dd8c1aca38f98b56d433b97d47c449aa8688f90f1677c181da1c8c8da14c3b48ae6777f25620b452574d256a1b291d2eab2a82aacae924ac63a1a60cf350d044388d3bb762214d5094d60e924acaa8b58cb0687888fc5c8a13994628a6b45c7ec64bc43a0a4852b50d942592156905649e749091439e711ade5c16ca63371d35844a0a9115a9d18aa4a84763754625a82896a75ba3b45d9c256a13992bb28b9254a62e58b172c73589093add2f6326ca13a638fd126b458e92f6284dd326ca44ae419b909d6e2a6b5414651b88accae9a82b1cef57)
(k 8 12 0x31e932123a32ac64748753563639c72d11d2e41b6c2a2cb6c73b25a1132d146e27994582812e8b212e3090b8b761355293192b21bac5474a2a9251b88466fb592b38b66e9b2d9588ca56476c3091ba95a32257594f65ab924208952a2c9b96d1677570bbd168628a48cec5f5ba8ccaec60ddb8caeae177cfd6c465ab579097f5dc5171e5146bddf3f5b10150cca12bb795d8c90955b8895a9555a694582d5e5b1f01b572a1a08b9222c7149ac8abd270b7d5a5ba2760a14d4a88fdd4eab9292c78c9414141ba55ba9830d1ba8cb54ba844ab692c79088c8ef57444b1aae2c357446ea434218b695c5904286826e909829b62a424b3aaf4510a31c54a6ab926d8c6a972c5161c6aaa23f09446c66d1ae1695b4394582d265b2f))
(br 140
(k 7 10 0x58c1af5922a753ce6618e79185c5ab78108b4eb7677572765c8b1aae899c8a6d5e5a2af811e6431f25a8f9334388fd8caca922ec96d671757a68b917c3c83ca2c87c0a24425334eb7677472761ac39a72a31dcacac74d18e12a6b45ceca21ac96942a323a5c91f869dcea5248acb4a4a5a770b6284760ece71f133b08735c83b63ced0f3f)
(k 8 12 0x11f2ae774cd1504a9de233f11f849f21de7e2af2113f55eb31f09b66a424852528cecf3b4b244fe3e2431fb88b99d9e658c47e1b3f5a9092126d4544c67f0d38d43410b59f9118a88fa625b256a18485530431eaf092435b1824ad8e5661b3fa09214ecf30719e6424767e87b491f4c52b28f15177a1ab6b3a8e1d4a1b1eaf21276486af330761941d4f3abcad4628490d2490cec90c7d0e2631516a6399756e1b213bcfefadd12a44844c85ba59d21508b91213bb1e7628c42912b513f4a84d9deb2c90bb51a845c890b5d122256a48480976a350d3428536b097263ceca22843252ac707990b5495946146a14aae4ea5dc3a879a19639dd9c35a4d1e6c62e4d538f27470533385ce156136f2b3acfd0f2d)))))
(br 185
(br 45
(k 7 12 0x4252d121a0a5ab51d3052aa2549b3ca9a25aa143be427c38cf287508f31aa63cec4cd434121b0514950a3f2d4db045a9823046483eb251781142609aa63dac60aec04dd1c9f9929b576a9c6799085a8fa6ba6c9f1213b9c6a196856943411739d08750da612dd)
(k 8 13 0xae931dc4e9267304297d36c109596919998573153390b742c449c843b90a5146435cee4bd2139cb5421f2935a890a2c849091ab57909629313650d2b458b1498fc2c5262924f15d162b4d73b945bb4d3cc86a127490914231d93216e82fa6d8222c639dc254ee4595c4bd163b87739a354b0516a242a17c88296582256979cc2e5af2d09b1b8c738cf3216ea1c03e09563a9576531425292d173333cc63c151a3359116a368c73c82dab0639e6d24be9b334490cee0891129d5a9c35a4c1468f90593cb05424343844a844b67642444c060aa50c1468719e512af08d3e55a0f2894e8593e4c150a1ce61ab190ee589822b4f232c14c09213c8909e6b660b251647))
(br 45
(br 195
(k 8 12 0xd1cc4508c73593d17eaf6b2322239127359988accc65b8b22a5d65a233152eae1cb48ca424862296e9d0e13957c64566aa464f32da69e75b0d61ba6d0dd466ca8721a31ecf05b5896a1c63a1b0510d8aa5b4dc5cbc476ce09390b8c648a133aae376226bbd882c64535098ccbc0ce48a1e233120a2e4a10ea958ccb716464989478cb8623296cf4a3c874e870ad6396586c14f3adcfc9792f368c59088ac145a8a0c859381579050f36ec746e871df4f2375059fc86ae1c6794fc71c54b0c765b43)
(k 8 13 0x1052d56223a77464dd64a544a8b143890b7516ad1219d892ced829b090925137219dda5920ad3cad3213041d56990b25ba09ac11422af3b64d865a4c4dd2a49093f2f9598aa8632d50b4a32a0d1cc9d0e4251e72484c5dbc32519908c182d3e664644e50e2869a82c842d2a92d63e1434d28248c1643591e71d10e2451982cc67f0d23e8a8b3ab28d96821c8d9f97c51da74389693fa49e69b158c9316484d9e45190e79c550913ec16eae4a181dd2b55a6896a8456b750ee3))
(k 8 11 0x4d5211419085051273c78a0ad4c912182e3edeaf05dd160a8e8af11dbe9e4a590d5c504a6c54376e31db79094d51dabcb4a0aca888c19d451a1e5a27290c469e424a6b3b210dd324ee50d549cc641d6e2a6cb6af2b06b57857e8ec622b1908757cc48ccb7160db2d090abe320b5353765b4d3cc31542969212d490c643acb55e87ad88d051a6a8c28f56872fd1c2d4dda68c78296758c256338b0db43968dd60e220d63be5413e6b1dd2a44d341926d3993a86c141cd8a0ad2dc5a1d432f)))))))
(br 99
(br 85
(br 77
(k 8 12 0x17da35ccc1cec09f21a3890aa490a62c99df0ca393d21d5f95d8c1833d8083fcf5934b2024c5924058251c263472f90fc3101a4d2e4216928b244056a139496d27f64a243587f4849a5254b14b9cd8cf2c11fc7c9e8a59ff1e2c652f266b0f264c9e1e4867f2022c97e8e12d5a9e50e1ae80cb49a157b1cacab8a93048655d67b1ced4b1fc4418e76464c10dd358fec9b183fb246ba9221ebf21a5a14b98b3e548d105d3884e1d0fc3ad91104688c849c89c9e6421c4ad4a97c60a1c1d44c65a5fe184fabb275b05f30e87848870c996d64b4a2b09d595749535c9dce8e20a325054f65a4f5058495f0c1b6dbcc5d5e43c323a317570f260db643939d82b71f448c9989e428e798fb046093baf951336c1a4c84808a2a633d64cb6965b)
(br 86
(k 8 14 0x9ea3a8cc248c828741e0c84c20c1b6c867a8b1620fb2160a3460822d92809e43cb067218d3f173a3d64aca8b4114d304f29fdb6421ccdd304b9a32202752568289848518895899214ba3a358321268891e49c985908631214270a5f3893912b2b3ca2c27e958492220a8b1052fa3582730c1ab8c1c785e7f0919e9460f2a3119225621e583632f9ae871fc7c44828c8c898c8a4a8a46c85821bc2567b2164a148a89ece582141a1cac416dea1c7e12bd)
(br 74
(k 8 13 0x489aa1e51f215925711f2ea711b5626151d0f25b6497c2f40932d5ac0512424cf95c848a8c448b17b092b8bc2f612474893d2ea226d21e67a0d43687d3ccf49b2d038cb5212ba1592730b12a6aa06d9cac41b622a99f8a93a909213112225ed548f92b88cfc549d41ba28cfe3e1cc4d5543887395cfe22912999712d548b184d55ae870c92f8a9178a903ca26d21e67ac9098cf4988d5924d96854cfc90b5c3ca422cf1d9fb250a12b2c86ecadaf5725a2730d488d51aa5f14cb22c4b38bc5888daf471524e4a95898b4ac0fd3a9594d233f889bc109c9d1e224549a16a2733d64cc45e8ab8fc8509d8fc851b96cde445092229ecb49d2ba24f22c4afa1296cc484b7458c56aa111acac48e96aa91d40383740f631f81b553111b82883f8ec44de4f454c44ae91112584b14c57f5a46a0e32d0af1f9eb267e6b)
(k 7 14 0x22ab13242c882a748c84d216429164b748a88b28c9fad64213f90cac8891190a45820fc5b2f6124b46b0ba2152321648790c917cf28b16a484ba354cc911be94cf2245626f28e04354cb50927425a6fa5896d2ebe58cbd21442cec5ba38df0258cc60ea5b2145493a571aa5f3c9ac2a65a354398a92d8a6b53ca1dae89))))
(br 90
(br 77
(k 8 13 0xa3db4486df3b13b5d497a774990e4c3191e51c0d251a492d2e4da4f0fcfebb1727c88f9a58214a64b5c5ca3c80c7e5b63101528691dd726487f60ccc294f95490110e6907925baf11e43999dd721a48560858d313480fe666b499e44ccd6850f249860c850a8f08525f492433bc999cc9a562ec90e4e5e03ccf51eb9999dc3f5f10a0da42cb4308d6793b83b8a65112c293771ae4f1ae763060a6923e753f8369bab93050e172770ee8d08d2149e6315a6ba1c174b0a9296c3a24ce4c4a0b0e46732893e4f2087a5c7d82374f906ba1cf25253b0b7abf759ddb4c3d04ce892ae4eeda53464cee9221498ceebec190890b0460cbe2a26387087c3d6c21daf730d7b9cbc51d57c3ab61f359b9c7c55d194c6be35ee73b2922633d88898e66322e4b9d15318fd2e5a5b)
(br 71
(k 8 15 0x10c632568faf49984f8f266a1ace8f84e11126ae4c1439214eeee25b4d25b3b18285a38cc2565a464528d48c860d5e436d428794b49da733f3b8536669dd5c58cfd2610a41527332e2276562434d2c70599d5c9691d15a4652d00e84a0a336d4150a2628ee84466af6d414ee176b1325273fd7890cec8ca873317190860cee49d66660674d95d5c5b50b47b99bc8292a2f6370795692a433b81dc9637090b055a588ed0a32419d0e4752128ac5261333c9332565aad95712b38eaf3b07733219dc9da56bd238f91014a84acb4793bae4808ad4297ac112a808f98cac46627e0eeae4150aad27424e0217a093334ed266b44ac43f5f2a225519588c12c42c4588cefa3053fa8a1c759e8438879fabe7731659495294e68523a64a4e420e331464c116d49b260b23)
(k 8 13 0x8d17256a44869ae2386ed2ca6454dd2da5414d1205b14c9a2463f14c0d6825b3ca241e43a9233f2020b6796bcb512b95488894c24622349ac358a60d63f1a4de0a77d91a253a2a42493a1727746d24a1919375af3b09f96c8cc8cc19c85b2448d90c7d5a0a92a96c431018f94c135550ca444173f29888a249d93f889bcd6910909552d268b12a41b6224e9312eb2345486b9aab5d2a8710190923588796e921272b105b58aec1bd5f98c0457c519889d9bd1257d0591b252a93)))
(br 110
(k 8 13 0x21b2110a95151486969105d47a1a12d35cf4348ef2f115348753b8cebea593b4bd1507535a632d2dae48c9262562211f6121447abe37a4d922468722a22a912ec7f1125a4d8f2978456627535d0e695ca744fd4b2d33b908af93c23c8b23a542392a89849f21769b09b4465a4f612795ca942744ea3d927c98212547b251999a2a2eb3d1432931f4683c975360d25d11d3b949349e491a151ec90c910f459e94923f5908f64ced1ac19083acac4492b484d3490cea3e42958aa91f5f3b850e83215ccb73b08795af455dd33988e2548b2dc7e12ad22a296420478fab4ac8bda189314323af6be24d1137a461226b2d0fa48c548a91d2ec919d65b310a5969238ac448fa5e21ca1e6cb6257110eb2d378584ea8101d4d72b28a5a7709594522bdafc2572a3)
(br 100
(k 8 15 0x15f98a3c4a80a2959c89524a2c272514aa3cd2b90124ee4e4694eae420a0fc5baf9de7e4163e273550ee0de5f8ccfe7695458233054e89d4a9a44e495489dc4490591a151e24a6f12a3f5ac9faef2311248c32d2444d5ca35f1313e67216c4887e6f44cec2be274868f256470549ac428291a5526a9047b9a969189f92117d833b2d8ee30482d1446c850a2be48e0a8f830642739d9a43ca46771824648ed7c41467239f8890de7348e428547ab4b184be7682ab5824e4b9276f908556b0489af85f2e41d55256be44095ac1224af8771ae764ed1a3182c2f97225b75525f20fead608ce962e4890755491f4855af90fa3c90220b1f0ff2156b04b69b)
(br 130
(k 7 12 0x15aa515b0906f21d2356aa4439212473949891037cbef64be72272afdee46933b86f122afe9c989199d84c62b5f9fce40795ece6624c49ca62911639cb5e33234788ac6498ce45dc244ed766ba346b84065f7b4e6ae35c8cce6766f4a8c5c6415f3b9e642a52125ea93151638cc8d5ab110158901528a54d9214ec47af4236425bc8d84c7d5ac1)
(k 8 13 0xad52da71cc6a92a5d4b62e495c3895a5ce440a6a4a9395884b4915ca54a33127229288a1c24d352c7259caf562126d72555209fd251f439335eac443aa4be15a4aaa423b754285ece64ab112ab928c8c58be42c4ce242b16b890ac6ea24d2a1361bc96d7cd62c51f8b1215493958de42c6d36792888aa5aa89095549824ac5852a979419ec24304ea1a53a305154dce4529751be57115c96f4fc518fc56ec650e3a4e63f8f10aa2d1ca4ddc22d721f82c63a5190d7c9ca427501631f8e8752765ab99c856aa4b1908b90ce184952285b13ac45cdc6228791856a1c23c959cac456ae427f6327f1d121a4d7ca210a4e63e88ac427f1d2d89fc7486a943c8c12b5f21d7207728d7c23c95b5d33b8843048ee4ee42946bf57212275af4958c544555a24c48c8625682875488aab572169bac951558a26328d))))))
(br 107
(br 138
(br 116
(k 0 0 0x0)
(br 88
(k 8 12 0x1314e50916a485ba176126bd3fb76c281087509394be121269b28450df6329d088a446e97a50a750eb9079416720f36f5a9330c682dcc43d1cde23231a0b572574916a828b543a844e8bd2856a3310a509755e858eae0cee7199981eaeb199587ebe28428d342428521a1c3caeabd0a4db6325256990d7e468f2324651e1f489a482be0f37a141b4de9d508466d218d728f13a478612e4f2875e83ec8c2a32b6ea465bcba8ed59a0d1e22ab)
(k 8 13 0x55898c153abd2565165ead12f2326ed5d5a3746ecbca1c157a2d41e5515ab7622910ab98a5a4b4dd958d52f65e58417761a1c145be0a95a5ead0ab95839d149d97b7612266d51332d5aa874145853a10643ad5ab2f8c86a8ab2b2d5cc9e4308a1c1496a4818557476a8afd24b7abe1e70f4310e22557476ea2c1e5765845654a288abd5984b0a8a775696a2328f2944bf32464c2796ad4642a112d257115589d0a145d0455d5f16aab95cb4c18aba932d4669a2b4348a13aa3cbe89ccc7329faf8a0c440c6572d559e4988d5133a4a6b19509472de2d6bf2b9692d147b994f55cae2287ac8a10b53985ec8c5ea5b5f359331435f12236891af8fcaca5b993ca7c27e229685a8b63f07322c9a4950a1e5eb9)))
(br 132
(k 8 14 0x285732d4142ad05908be9e40a937d5d574115b058fa5a25f7b12d4f5565cd5d218c94512b2229ec8682ab0b955cb48fc16b64f4828b98ccbc2ad72156492857b2db4a24a292d242a114b418db1f6482260a9d06d4e91148a84448b636922ab5e842a0aab11e23c42a1d576f20a6495f525574558821e8a22d691174512a912892d36a84af8daab5ccc423d225084bd3150e4295a857648490a3c95a74a193d24e3e1171f4ac3ba7b212e92b524aa8c71f43d155a12a852f49d15a27b2b5ea4422e3e6048f98c9ea868f42b2495844d0c57d1195aee42a15584ecb54325b4b11650d221fc914f94356cf44fcbd72dd)
(br 150
(br 92
(k 8 11 0x12a8f0c94f9fc468ab4382491eab092a14aa2c1bb35254d25e82491e8750a7448ca5468449ac3583f37a5448eaa8755aa455836a3c4791a5d9ea5e1dc7f11e23ca3230cccf52b989b437a252a4444ae224313e2828954e044a98c4a8a92544391895cc4da445bb5506a278953b8dd59d428f43ad4808666632313b4beb698c470a2473947d4914a55c5a92b4144c06e62d5012b7112725d623993567a4c44fb76320df1117db198798cf444599a697d5be6257c5c7326f6ed665679)
(k 7 14 0x4d89d43d14297c532898a5682ab16a4ed2f0f25ad6622176136bb6e81ccb783a433ba256a8f08544aac3489b4acf2d5908b51216acc632a1101246952821e4d625480901be9e4de28b412838101fd0486504b67943a248caf55627a9594a91c442554b216aaa49592b28a4612a9b449613555224b452969193c918856e8a2a428512ab544d041bb2130890e767b2b0908e6d204f47a149d6ed5d56c9))
(br 144
(br 168
(k 7 12 0x4f50ac92c4a6ad45897c434d5288a1219115f4508abd6b54f20f25110c21d7d1f230851633b444142851225522d564d1e75a142850856486150ab42b49b50ad49194d285115aac51e0b547956b108510a49a48f2a15db742a68a48d0514213e912c9d2dd202509d2b5478dd2d61a0a9a6c8c50b75aa1524d03e9bd5274a14378f2376220ad45d247930a8556a5)
(k 8 14 0x54aacb544d3482a9419373498ab324a7aa692224a7aa6232327616a48a9289465627489121592dd09ddbf3624c478b55288f6eceebe57d4f918152a16a8c62854b6524711c399c20ca1e0dba02c4eeb519d7c83cc830a228717c9ca865b4c288e2c989369ea237d0891689db243e524813093b29523888a6c46de2251923e2948eda50b3d24711bedd4149baa9a899d923294c2888b129444ad414a855a4a280cf511be89b13142a245a94a9898511b7e65564e42b5ba52cf46ea0254993752026483756b4d50e65aa7904654264aae6211e17a14a927a1926107964cf6b6ad4482b5422848915d0aa0aac50c154a276a53a44286323c3191e851e55ac9159605563c8ab5284dc95312634747c55e8a5172257ce72bcc850ec28f09256912ab14a3c9439a8a51e64ad5d5a85ba8b))
(br 156
(k 8 12 0x88ad505080d2e3e4456a8283fdec82d5cb58c8a593b5a9931f0baced931d20a6a8d55ac66d24ac3c93b5a9931fada24458ab28816d568b368b90b923ec936882a457aab3c8b141482973191565cb253a222332333885ed7d4b0edf42e52a2f480973994e92bb1ced5117a3384f92ab93c8bd4e84ed3d2b9d9b4a5892202ab2e45ea745ed8e76895acc45d53d8889ec449296b195e92b5b4a89dc20b19525629308f829722e492ac632bdaf8c909db68b95e84ceaa9d49c64b19725ec465e0be92aa44896a13d5adf622928a921d8cbe8c992a742ada92fa4a2a42965b55ac45a956b9be9e63f23)
(k 7 11 0x8c9195cda46a8285ab19b4ad48684293d91c66d22cf0d050a2633695a9234968b63246162c942919233235490124613eb96ec656b750dd92892ac66280821c89508bd225536914b919ba3751a16a8724644af6d35d8ca74214b2ac259d4bbfa76322f8b1324a396351c2f7174f2e75f218b9d7cbad3cc5a9f2f28c664648c80ad54a2e45264ac93a44f9362050d0ee5eae5224ec65bb51))))))
(br 163
(br 67
(br 150
(br 65
(k 7 10 0xa11454cd424cc6d5ea740ad12056893caaaa907923d822636f5ccb3ae74bcc96923260ad62a2df69047b0662b521288d157b77242485527c89ea3d832313a0b1aae7a8f608891aa95315524c44466385133ac91190cac4ad156ac65433f)
(br 79
(k 7 12 0x5144ddbc6eb8c5186ea2cb9d8c71d2eb6142af257ab0e317271af7474b0d2284ba4af562855f8708aae51a5a86161c6950dcc864701be04d21970e06f811e42e6b5b7ce48c879b8897d170b875c96c2e6c6172dd1c6a1988dd2629d09a479a44c70387a2c8c549822e47923e724e898ae440573811312d8a122476791ba8ad570eab)
(br 51
(k 6 9 0x12311e3548f60a6c2255e2257a9d1366289d38d7ea91332d49996b6f4e890a333b22a4853395d6499888a056a90cc5aa565217187323498a4bad23d3f0bd88d568aa1)
(k 8 13 0x6d2a4b61564c5466d2a49ab90656698a0f247a86821e4908b926eb48f95c042745aaa45196cbd5c8a323ea94485b4d85aa248496aa1123a0aa4a296ab90b550850a3e8948d521466d23e91aa436952b55ce049a1524e946b913a519945191f31552891722b72b173418fa6c2d86190821ae56a1525f51a84f245495d348ac64238a1c8c241739998c04a2be6aa3864308e919cc5ca02a316a2d49e8a97a2bc50983731bd23399230bd1a8b927aad4793022582aba281724f55d9d3d5a9090da9aae50151d8c5a8c1b98b990c8e274de91ccd1e28c8484496ad58ca849ea4222632a92621568f9eb049593145541cea6a4ccb505b278bd204a6a332ae67e75))))
(br 110
(k 8 13 0x2831f1731d2a22d56319048d753a5ed69608670a14189d3391f4ad1948e7447d3baeaa2651aa4c4acc7e1b695ac443395aac9d242897949accc4e950931131588b997c657a27f49316aacbc15955d06f7250a49d2235597253e46b9cacac9594feaa2b36f586d33188c54182518953151548e744ed31b3a5e650ad6088aaf5727fc6856afc509562fd737d38c95dbef62ca8f9fc4c57e65a291113ad3cbd1d2862aeb31fb4c24278d52c49f11aad3484293c5895a699d848ac4ad095ab6c59348ea5a8c2b73ab493f428b126aae3e28c60aac4f8792252274ad447859559c6b18882b9aac142461cce848c510942d25164d0918488960a3c449495691595cfc56441d3daa719e54321)
(br 145
(k 8 13 0x1733125e13a66a845553aa9b0897aa61a25f515cc64a49720b2284ceb11722aab995dd45ccbe2214967563910b95e862d73c0d8d432f8cc545449f1d57247c71c44548cebdcb8ad17eab38c16692b93c88d1222455eab1635a55f750675e867578671f6c73d47ce460b0216b1122228aa114311c399ca49428b152a48b299ca2a2d42293751236157862e1d1d21a9ed1623ad0a95f95a22cb0a624c68aaf50e049a4c4e33c8b116b3113d58a636947c842c2a18c93d20c86eac8ce2c4f632246231fb182a6cb210bf2e6aa9ec468a1819ec652117228abaae72a21aaadd53dd3c463b3f)
(br 140
(k 8 15 0xd5157a71ab391412f5530d09d2ac9cc7d622448493a755c866a4295a85aa1473914258c849cc74832765e943332fcc413a953544c61a6aad6d23551f2f42f50da58bdcca745e8798fe1c16b1f4ecd2494b55ed8cb2a4a5aabe722d486e1c5ed562d61aaf9085c92b6584855cec909231f1078515dac9695c91f1d4aea861ab50ca95b567e89162f90b90b9c5ac485a488f554b1e5cbdac64d08b6a97223084e5c45a13ad2692faa96c41b162e48b27c462e41d662acb54b781133acd240e683c392fbd81e5072fb1897b54aca7469e5f6399dcd421721737317f9d58e445c8bf999072f5e82c333ac96b5853f02cb56c33390a84524ceb13a55f15)
(br 95
(k 8 11 0x424cccc525263210aca86421e66315256456435b125b697a4ce56242a11314eac4b98a90c2c6624752b848b128466cad1590cfc1645a942673145aa0e624c53d436420f288cc4f992d2c2be3a9092b0af55c86b6988a12a5f2212a115ab91625c98c509624c572798a8b92ac2acb94a91150cc4559721565cecc46d5cac459d25264288c367f4102be3ab51625e9429d988c54752b8484255f1d16a4745b21b452fc467e04919d6213a495cc445585c90c5597235b692b22331c3833c45094ea862b55)
(br 90
(k 7 13 0x13f095c467e6d1594be2274c54516423353348490b06d2988c3867c5cc415e3b26edeb1d3c3061a284ada4dce2a28b211364cd13694c498a661624dcc7163878b58e9e52460c36e715219150f261559b9b04af10d5143cb06424c62b8722b63ad93123e999e6163314351fcb9492b3312b6b5c7f5289121a48c18fab42ae232b9fd049ca021230d4f5398884c61a571523c89144aae434b)
(k 8 12 0x30e5157b3147c98cad332b6434a2a3d827cc8425e90dcc99909b9b0e5bd38cd1072f5e9212669090ebf1522a47d15263853290910d51c84a4c555a22b6123f450ea62a2b0d448a29bca2a0e573f12a4ad21ad9455a461e435b6093d9885917a912b492dd4446635915b218a91d484566622feaf28b8b8f92195eccf311158663639f86526c284d6af0be832724e415e6b4890711103099fc7c1e663251822be41a6c9e51682284ad48c8696ab)))))))
(br 51
(br 94
(k 8 12 0xb5021225d0d12a50d62a49898b8cac46a0872b14ca49935ef166b88a757e7f060c3444b8dba434e319a22b2f869c68950a7c218e927b3f0f933455451bb751ba5acf6468f14513b695088f349111424eda50214450974222a1368b6810781fd7ea523c409335fa7452e8a99a843610db1a8a9684ed9c44a86631113197c544ea126689d11931d5cac38d6a2253d44523199f830469d43119799a8113a28a6ecbd4b5097425e5fda4c10a19797f11408910c12c9129d25e55696a12e80c1c6cd2fcd22fc66b0452cd65fc45021425937438f2f4b2e86e4683)
(br 157
(k 8 13 0x232cd0c6b12d26e8cd486336138c2c51604e9b6a9c65b0cd4854256c8e1429e890a87320d32148e4c48519b0cfd1649419b930fa742fe4fc98b6d54d8b492198a845a776af17f999bcbfac6958cd5b262608ca74885464b4c877618c6b10a1baa53488cac3215093c3e233993a467932ce10ab12843e16ab12328d2336919cfd1f5f15f1426287c4e9522741b509ad16099b277f0fa743277f0fb54bab8d374b00d28931a9434a74fe089549422868a8105150b54349451b5429d4584d55488a943e8a5988a942879555429d0a550b5536bf)
(br 121
(k 0 0 0x0)
(br 166
(k 8 12 0x4ccb514225ac108b28a872a88c54136d5998d538ef72b0dd608afc64bf0a3231ba91884ac4a95f9a69230451656a9968c1256a908b5f8bf31ac62223c2432b2471504a0c5a4da4ad1590895a0d5fa2a2c2fd3624721478656428f969d542230ea44488a7ca1b6886a6c51516418eaa18a96c2054228506243194794b0894f90275162464ea4267a1ac83a5e64ca2d25ac643ac8eda0b191a3c908eaa12fe2aaf)
(br 175
(k 8 13 0x9f24a12e428f0d61ace61b51e08e359cc90a3f02af24217eb54cc5adf53a098dfe333313d47ad495c85aa4968b2d12d2be6658f1623e5621442a745b4d890d24af4b42748f4d93c6695e911824c4af58c57261936111e2428f5850b494b430506af9f98c26d7e18a86dd42a51b619086d22b692d422c9b868ad2951f2127a20c9b26284a3e4285a48d50869d12191a0c5a4914e9316a925a2a2c28b3f426428f0b54797e5042f7952cc56434908d28a8b5f884a2d9a1094688f25a9f6190d954228a90a8491a0c2853a2a4a16aa6c2967a2d4a5286428f9695b090a05426b2c2c592dd18ad0a2d8642a191a0c1656258448d167a1128cda422aa08d5394089e4b90a3d5e51)
(k 8 11 0x2428f28a9f13a48ce6484449b51e27a8f0d69fc7abc4046697f6f4e890a84a96a84051b994ae8b2d062aa40d6915496e222a44e9526f0c55495a812c50a17f332428f2928b12328a98cfe4227ea966a0d420895a9ac4f0356333f48d068d246478a0cc515242a5cfc486c2a5c8d068157861e429f0471ad3e4852323c10c8e35a7f02af13e3155227cb627d4248c8f043238d69f57cb4ea13e27cb71112da589d5fa143e91e15a62944c141abcc771))))))
(br 43
(br 95
(k 7 10 0x15e2850a6144ecec5eabc5b4488903ed146d50a743696d2d8a92cac927a14deab0268d539086424c625a9512294d517b0d22222aad5e8ad2dae52a4045e8d431915262755eae44b602424a5ce4b3114e9fc4297a3f93f2d8a917a790367f15285528ab1fc548a99f96d2a1524c592852f53a83)
(br 165
(br 79
(k 6 9 0x968b934f14425436d28b572e64452d2d44952dafb27266315e16c831ad4238d45664afd04a2d5e5a750af9c9395ce424c5192faa2cf4a2dce5aab24a2a6324f5254665abd)
(k 8 13 0x224370559b6ea5346eced8a8b1424c6225358f8f89d2ec66a2c669d24913a37a2837633739983252aab2e3413a642830756486555d3b047125108926baf9454214a651436d10a5fd42246a14b6be13e9a511524284d8f8611c68c93d42753cd0614c88a4a2029596835a24ad13b5aa563f7515b1365a2550a0bc2d88f5b182449ad435f12d26844a550a5143a67e912be8f8a5b9c854283559bc968892141fb4a223552a1939d92d5dd5b38ca2a112aab03e8daa1b98d50a2a12aeb6470aba869a32556157a6a76a12aee67197c057695353b0a281509ad16af0ca298dd2ac0f2ab8f98596dd44accee663cc792db7e8c4352a324c16edcc8f84acc6ff2325a495210fb2db9ddd067f))
(br 53
(br 85
(k 8 11 0xd9d6cc5888c853dadf0c448955784aa24adcf4afe1cfc464894a8910858c95e9527e4c48542173154a82497d122842fa543c86a4ea27262be7e7304962237448b4abd190af448abad33f4563295ac9d24ec5aaf40dd1e8515216ac12451eaf12a3688f1b4c14881c1b52a28b9710a4f18296abd1e259ed8c4951224711959112849cae45095e464dd88a56b228291c4642244892e484a7e9510a1b8c916a893055e8f10d4a88517a4293c60abd1e2511e368916e81e7b7b)
(k 8 12 0x16924b551428f19a9ed8c2a4a19997c3a4b4c854213db197d533f12a276a14582e49516d34bd4f8a92841172150a3c1d69a9f3791f1524fd6b4d19abd41e6c66a7a4f64218365d1814522a11594e9428f0b49e6b2465315fc3566a7aaf16a2bd9227a9087dba9fc982314254a2c1b93a2d25cd652150a3c3056a509694f4b6af9fd7c9e8a19092111e419bc509062851e6e4245936157d7c958a941d34a22e416aafbfb342bc972109f2a65a0a29951ec957cf4eb23))
(br 39
(k 8 11 0x40942950cd1c69fc85420ab90a84768b05da7628c85421c48b064a1642a15593d142cd111262a1bdc8450a222ac5088f2e33495b1ddc4448ca86f627aab10a4ad42d5121888bbc854361d5866a577f19a9ed8e3f3f419bc4849eddef614b63153234a9fc6e8af64885102204c6af5a8b4c85423742055eb50f290a86be4f5a32b29ed8c52812ceb2150cfd0605a992755794b3d0a1116af294a2284af3ac86460718c8f3593a4285119583250a35542618cc84b1a22446422e4609e65a19275182202c16a9e55e615434b57a3a4c11216aa5ac942cf5568f)
(br 25
(k 8 12 0x274484e940a842f83e5022f5a88cdcc2491c3a8bd429509097d2aab05c91186dcd2a7f15206190a84ea79891a54fe286534abb9868e57215ddbc668953fd8c2a50a1e76912a54e5543332fa0c2aea190919242dd9d85b106853a8485422864773192485435b08cac2406e6a16692a2f15a33456c85423b5784d09a348a991a0cfe8b10215685648b55c8578b550964959b40da350a255c45424b46911521a857295ac8b90b521592950e35785adf556799e8c908b95a84284ea4b0a67183c96aa18cda410aab649833d1822b29dcad4311909d28f)
(br 221
(k 8 13 0x4b45ccec4b57223eaf286e29ddcc0eaa1219061427537d7c165198a84d23ca196aac5e919ab82e5568f969234655708f5a93babcb4f33d27299857d7c4065a9caae3a9d891abd572632d9e845cec0eaa12bee21be777308cc5542578dd1be5b5f15e4462a2df692d43757664d5e5aabaca54649424f8a145850d848b0c69faf88b3784a9d49f918a10a199cb44ccbebd41b34e91594ed414b5422551f27c7f0c628a435083a90d5e8f5a82d2c157dc4f3648af0b4a3d42324b488b23cc2a15790ebe1bb3b0376af953a9e611f939ddcc56d934588518214516a11a51f5f3788f57c47a5a1cd5e75918509e65f0751cd421d6473307591ded0610a8910a8f10a5d86d478d53ca8464854a5464a3d5e0794599350d315151e1b0f28350984aba3e42822d1f7b57cf460a5a28b7b9181164150d24a48ba4aa24e96ec455721)
(k 7 11 0x9512d5ccde4b6be1131928664ee6dd9da2c2f6ae6aebe0f31daec3aa2cde4855f91a3c4b6463272d242a132663af95f5ea7c223735df16185a1e2c9ea42486b24b5354861373d58a192b594873608ab49218adcc23e2b8b2424463a0e715c597cc5ddf6612b59485ab233a35dc90c8ef6212953a44aa7726ab)))))))
(br 47
(br 153
(k 7 10 0x2e4a316c5c9ba7985ca9480d365a17e7f9d9a41769522451a69e658d232324ee43734788ca74aca3256519ca9d44ae434d3cd06a1089358306e68d0ea918cd486e6a139848543734792d48c1216a9d4f350c6506af)
(br 171
(k 7 10 0x812347f22ca30465478ba68bb09a50a2e766f2b74b08d0eaa12e2c9578af18c509bb4d458dd2f45098b6ed3547870af2745ea3c8d8c85364251119909d4ac94d1d6428f05dcb69a8b5081424851ec157dc59373182192889b4c1968c92948eb7458845b75926d11246ad21b4afa2b064262d432e76908f449214ad2d52d6c96b4e5cf36c5d36124ac49512292a156d04accb41637357959c5c662aab)
(br 195
(k 8 13 0x12150a0c16daa1832139abc518a2a42835082054124d143cc84a3578a11061433c9ce42af3a8a328a2564251abcc7710695294610660a9411a74a3888dd20e3e232832fd5e16941c244268b4b48411649a28af1068b9092b5194490860c85067550d34648519b572234b622d55172608a0a26424d8f844972a52ec5b0c1449724d8892b174a3146ac8a390e2c90a0d422c4328a544a841ad6222d92bf57aac1cd56142b49b42b543454181025cafeea41a541d57e41a74fe25546bd)
(br 183
(k 8 11 0x142ab084a8482830654ae760ca952fd568b0a14a9d28f26291a1296856a349514a4e9a48a89d96af76a7f2461563a57f5550488c8e2a17ec6ae65aa32962e73b8e91d48e724c5238a97350e5b6924a9185fcae1218b58aacdd0b1c8c8c2f4fe2bd16bf8a841a8495a8c274fe50450cad16bf96d142eca4a2d424948f57891ab4e305118d16bf09da2d7fbb1a9110aba5a460e74fa0abe7211a7f23cd2222ab0609a54a2555e1d4bb50904305425284aa2c5d0c6c155a241568b50ab50721)
(k 8 14 0x2d290aac23f4d232bd38f476b0afa28ab20d7a17e55ce6db732722f786487362f56dd1ae7c7242515827c93b15745426d2146ab3141d5562ad16afade3c9885ceeab9a284f5823a68a8390d9c17b4148e2a2fce3968a527496af4fe0d45d0cac786569c9e4b6ce8f14a2f50d2e869232d3acebd479fc9a8c5d3935c788eb15654d612614e3969a71065fa5f8f8a926d22d2ada631917323080ab6b9a597e0febd28557090aba08bd524af8ca460a1c0afb915d48c9f457942bfe18ade3ed3150951b4bd5c8a10bb5592ab897ab9becb546655910b9222bd96e8c17ba5c4b1a4572a3742fe734b17b2dd189cc8c47d7b2dc5efc88a5a2fe7617f7159ee7a7047a26d217f4b98a460baaae971f84941223238a8752e34111e5d906bd96e3e8b63)))))
(br 145
(k 8 13 0x1ba5fac45689d27dbac10a2b0f2b90a8490ac623e5a12251516485066f23d424b57514990d844492b3918258c5413d1635890d854b41a455e2962feaa4851ea130a22c6b58841dbd611934540abee220c2855a16337a850715145bdcae9a5113e2e47c9a54a1f2a54e63e1829f23d422623569f21242205129cb04f927a5049190b255e750bf108b13051e222b115149623758a89eb043a89e935394fae4c9968a8858c7517111315a51eaf0a35a66261ca5a7a8642ab14f5162225f638c88894b7cd1466a7a0fe9f20e9731968212ea9e93d41a3c2a325988b9b19e672bd)
(br 173
(br 71
(k 7 10 0x2434d24245cec109bf93d161230951aac28457921cd9219693d16484e6a2dcc51656516424c52b1421cc4b57c86be1098ccc42b2a184cac5095f2155dec8fa329ca5a284532c29e8af8c93d564643acb48c8c99693ee763)
(br 55
(k 7 9 0x1e4d25090c21942750fa1cd1f40895142812be91289e6a30a5288bf4ec5f9442965a752694b4bca5cb5214eca68a6dee925ec50f1f87af945428b1121084aa2d4a2f6a4c542065a52ce9206135509545a95425652b2b2a118247c44e1d1721112284c1146b945cb49aab)
(k 8 14 0x1b543551e6224b6a30f24b49a22b734ed422be36aac2ae237b1023a836cb557872da2c4a820492a1c08a1256aa1034d2ac559429151896a42a1102bf2af3b0335425fa068a1adaa719446497e750c126915aa89eab45871c2490cec38e123368b731424aaacc092d5292d13ee763109988a0d7cab90dec2bf2111319568a1112a326aad10848466a108b50b042541d3348ca8602a323e22b191e74190ab46a3a496d645f4adc094a3cc84938739abc4846d50879284750ad554ba12d40ae546ab2d8b525add172a105d172c1508a1579d48693a122dd5caf42e62a1828d142811724dc0915aaaacd69f)))
(br 33
(br 95
(k 6 8 0xa10da6b4eaac4a856a252b3188d0c68935a8c798752ae5a2029d13a59256222549d5e9fc5cd562ac9a2754d115b9aae22324b15786f11a3794426915aaaad428b)
(br 71
(k 7 10 0x1c628f76353464f2ae4b5ba4552d5aaf4c583b5a816a3bddcc592af2423773358cde5fda327a842847f2428a94d2eb1551f0f163862f4ff8b096c57165656dd1caede27a6d036a85478bb1aac5aa322b455c863e14b212565a55c2c4e93faac96ad57a3049d1b48a8ca1f43a69281b4eec4a9cc2046d55858a056a6493d5e4855958c4eccc0eb1f909cc1b533b385ad5d33ac9592b25174f579093d4373)
(k 8 14 0x52d2b1426e89532281a6828a86bf8b1ba3749a084ad2ed3b29aa485da7495e1ebe5150a2c4a84aa95121171f113150b93252b2d2688108b3098228d3b5f2e6b1d245d9b542ab028a84408754aaacd60d7630d78b095075509af1787024a5716ab1424499a2852b73398c92ac4086b0b6a069b739d86b13ca2049176437355a8516af075a58ab1d6e61a44b582810c596c4d5c95e509d44b5123eaf44081d50221c098b52eaaab359871a445a842e70e1e542750b9c38b98888b50aacde1823cab4950d2458609ad1a4552ab90a3af869182519365a23222d56b9242dd888a2b757a8931a7c28e3e47d1db1896a754595875182bd04fb769a5ea8f165d49f3476fa58b9464c90ea5ea7ee62338b1ad2b09a529d28904fa8f162c6e627cd6b908adccb65eab5567f)))
(br 71
(k 7 11 0x19462d2b51d5c0ad2a157509ccbb90cec8a9193241b56abd298691434d15e0c9b4abc27a8642512f4e619269192af15e122b53249f6315e4552a7331dcc25457a12b1dd89e22b8b2c2c5d0c2c62a2c583735d8318ff8b18b84d0d461fcbb15e96a8ede3046086d84af40ac4f84a8414502afbd851cb414d460e3491b49ebd0a31589ea11462e68127abec6ab)
(k 8 13 0x6d0895285db744ea96a22d448ae676268177111226115e2c4490349509bc3ccbd1e8892d8809e7112f4448bd5ceac44a865b318289e66909a095d4556a521296b74631125a525334ea9a798815246d55a84dea30914a8bfa18a314a718632f4a3c58a132687870894a890a8495a1aac31a7a23489909012852b7339abc51826c44a15581e9a4a10a32e5025b0a3173570a1375125bc38317461f38e96bd296122bd5184093440923552daacd69f0dd51a76294a3289e622b75474bb08940a955644435a044a9453b3ccc3a3e3062a0d64fae45fa265aab2685ca7d3b3cc1ad3e305153751aab2d89d25a9f13a514ecf33492f09d8aac46eb042257e204ab6ec24888ab9c8ab849390f24953b44c44e9102225570915dd427d126d055ae53e4ed257a7f)))))))))
(br 171
(br 59
(br 165
(k 6 10 0x51d6c50a9496b744254a6e9012d49cd6c5aa9496b75034525a5c63e66632b91123744edbb9b908c996b542556a40542374c925aa14585d1ac790913587d3ee3)
(br 175
(k 8 13 0x1158cc2484ae4acb5482905376923264a8ad14b0a7227b93968f325add3e42ee5b25c586ec741c701928dd27af98ccb44953d528479ab696ec875f3b1739286ec746ecec8a92dc28b4a03af90a3ec230b3d22a16b8511f9d6ec6573331aa2c28f9082ef0196a0b21529f22e490a1296a8496ad5058ad0ca6828e12acc662a13d84a8dba0b999b75152a21bad5909492a3198a8a6dcd3396d64374f996cec27ac97ca2a2e4e36ec275e27a90cb54d16a96a12f9050d665a2fa25d66331526625a8aae4e3ac871cb6762e4e384b74872b2c223aa29ace3c188c919cc8415559de6ec26157b4f68a6b38f5e3072130666c3e2dc671618164c7412d1e6a98b08964e4e8b21a18cd8eb991940963f4892f249bc48676a1b54e31196a884b75191d237612655ca8c56464cf73a3285c9ac8ca8cde4b51919a3e573f)
(br 55
(br 106
(k 5 7 0x12f1bb5914627f591bb1d3ae0c96a2a4b52b6e890d0c9083ae6eb32b9fdc46e890a5680d66334d)
(k 8 13 0x2a4ad27c6ea8c565095b6e23872b2ee764ec90d0e0a2c505b98dd0c996d6458919232dd90cef368f192748bda448b20aa38490914a8bb98a11bb1d0c99f94a425bac5c38f326c6ea8d02287715341432d1ae42475633b14390c145d88b8f8b195dcd1f45256464958feb27985dcb6762444887c245461da6c5188e2128ccaef637515b2a2c9e23aa4b74a68b59dc66da0910f8f3c5a8c2eb7125f4d84a2e3e5c4e912d8fe0c4e56274cec455ba4751fa085acfd158c8c8cac31d2451d865b59cd844ce43cdb41e4955a92b0ec435da3c4bd76476669b08e4bef6374c944919326728bb986ea8c6e94d3ccdb450b9cbcb64743f4d91d1ba368fc4b58a2c63a49458b512296a12dd5187c5a9d26465ea19360daa127edd458ec9c9e61372f232a3a6e2f0eb9))
(k 8 12 0x14315192890aa96b74466728a88cceeea7484595c3addc99a7eb2b927e5c686564cd0da6ec8676d528646676e3172518733565630673081355472b139151125d8a15189c6e9aa0f36ea8c4f2bc78a312d2068a71cad3e0a6ae4fe6b10c6e85ca7f1637656a32568b9791518b56d468fe9c1598ca8f1620b21a1882d1450eb39b0dda68cd3aa0a4b8fddc8aa7c415366bef64fd551852f5724108aae69e6dc5cbcb7870f99092d5ea0a584a2c7c4ad163f11d9997605d98e3b33c189f4e454649733304399e0d3e3cca29729f9784595c82a3e22c7cabcae4f08aae496d15761153c8f3acae496d153f2f2d8b5324dd27a66af4f3056c566a0fe28add2976e5728a22c9cede126d1c6a2abe3f7711679cbc6773))))
(br 85
(br 144
(k 8 14 0x1493a4b6a3e3cd8125a7dd092b38ea2dd1619d93fa493f62c5cce6a1a7882abf6d1ba375136f33ab6b0a84a9e319731bb6d0ddcfa273761a19598feac488c93cd4223add4483759260a3c3265a6093bc5848a1442b24b5ccac28903eb76e22259279a841223c648c96e9d2891ba74a547988564a84c3690bba1a723263a79884a772d95cf49584ed124aad6821d29528696224bea441f489b8b04226d2a7a85bb11)
(k 8 13 0x23e95c445489e3249135c64959f25cc54a0a222ee764463b2d1ba1bb1da1a3e4b41a89f3b4d6570923e22b25a09492563263f259685cdf48a8b59fe2e32257092833912b47850a3c66256dd2d2888915cc64d73f0c5cfe320c418de59d958b9282c98fcb52b590427371f9c8a10c9379594fa54bf97f649595153e6b96d2c4891e4447d465aa30511112609f68a2725f612ad2aaa188b1165f8fae48f97a10b7d849191f65a3048c93e7e8f3c827d729105f5ca249faaa4273a3045e81396910a250a3723230512afb1a3cd62331112bac8b93e4a0b26c72d063b0aa247e2339122256637191d2d263b0c252b3d24a4967247d920ad9ad0c968536ef639ec7e124e458d39584d6c5cfd158cc14e9))
(br 165
(k 7 13 0x4955ac1488b94a9fc4146ccdea1b990517b199bc294514dec1509bb4338f5e20a53505509beb608950b046a8a1bfabcd6274b92135b50c4b3cc8284d6e94256d432ef1e4709db088c92572414a1a29bcbe8b06ed84e38c85f6869d38c668d745928b8b8e429f)
(br 175
(k 8 11 0xd5c86861abaf95a842b5ba829051ab21508ec495692e542225526b06a25505b08c91853da29336aa4c6bcd6242a1060c05426b9d8c927b45356862b42258a6b498c52544489987efe326d2a11613594a285f25846356150dce662242c32150ebe864739abc486fa50945929252129ea0b2d13da2c875e4b44f68b21c981aeaaa1a7450eb29eae6662869d2e44589d142b9378718e94f5726b0febc2f48e0c29e91f3edd90e569f0565d9332664b121a18bd29961121a1b7776bb14a193435783c8db2150a2f5e4ac5ce66af0a5958753ca0a1856990a8486232376773d27721121428258851ac8542751729e9015a642116474e4b54a9440d592643434eec24868b05378f92e4b48a15c85092c284eab93cd644ad42b4c84182ad6e96b3d10148496bf8ad287212732560c14668f)
(br 185
(k 8 12 0xbaa18f84f4993e3b0cdaec90a2c2bcc7334f98b58484a332b28a8e890a5643478c9415171f1928c85e96182e6e8611e5cad66334e4399a7f3e07cc066aaccb4f31421d3455aaf415e50d653a0c145c7d1f05eb91c304dd9092d19590dc4ea79824d8490d145166b778285145b4d4145169a828cda848e28aa12e4768b1b7909215c4ea21290ab69a2137782a3e3e1bb590a26545190dc4f311615996a2f6627d36562c335564c995928dc44af165fcb9bed34b18509d505acf2e666f080cd48fd665a23dba08f6ecf4cd5e9e628b3517a45896ad45ace51e1cc4146a9ea3d5f1fbb880d8c4f5737d514458852851e753cc27b1fa2845a3d1fbbc14de33)
(k 8 14 0x1fd4317227eb6254d52e6879f1aa4993e3b1196a899ae53e6b256999754f6c65d46ecf521d98adbb93d16147c8676464276fa4ad64cd11647c8484a664b519b193f2332bd98adbbd34335215085dcb56a485bb3b2886489d6ea2c3150a50a7c4284a90c0d4872150a3cea79849dfcb491f464c217190d0cb29133b47d849096322e3e9ed160a16b111114a8eb5912d50a32cd05ad353b268b623c4651e950b6508c5c652a75ac9d2b908ea2d4d288aca3cead508fac8a19099a214a11216ee54ea2332108f90b767679d87366f))))))
(br 179
(br 67
(br 159
(k 8 13 0x5fcccbf1909997e32515331b5522131f0b550933225531927a2d6622d45acf65aa58a0b04448c11824f5acb4369454496b1f55c46c68313d212898f8c10ab20b7455a264216add20a898c898ad214555cc6820d555cc6971108352c5aaad122ac5add45aa0dbb19b19191565ac44829b42631120b76aa9128a514a2a261253cb52665f0b5aea12898c8ab28c50d5647d469edc642ad3cc889d22834f4f42d84b70ea942926bf3692d14588911a0a5abf175b4a67192f858a4c5483a92aa955823f0d0ff07115ad049da3e5a45d55dc5a1ab588c641d57284cb5122d5093a4518912d556b9111909115aac5bb1d)
(br 153
(k 7 11 0x9d9059285cd865b0111e86c8465d73a7a922774909bb9d3f4e5244ee9ea4aff162766f47c64218a12c4bfad4764185b2aa8ea6c83165a88a8c653a64e5a8f0b94e8a12e65a3bafa9626c830b94d942464b94e8ec5092d5a57f1a850c64c20eb2d5ce2d7f312022d486c164240447c865ac1)
(br 150
(k 8 13 0x11f11c7ce44b5131a1c742e4f2478bba3eab14247d38791565091c285725dc88a0aa4a3449313056a0a12e912792ca4493458c8e2e45dc898db2d545c9828f1e8669824c56aa11c6a933c04554276d25aa8b639791d2de5b2028ed8e8616a9d2ab4535ee328a5149e516eeaba5a0c64e8aaa860dcc83b183e48fa2a83210b96ec76865ccb8a9b6117aa09815568a57c326b932e64aaaf54198aac5c9455eb8e969f)
(k 8 12 0xbf1632aadd2fedf4b1bb2f1319d97d2c76113a58d73a797c641624eafc56b76771d1639d8a2d8cb784148e89b1ceee658d6f145b1cbf0e514b9cece3a5c7c16a8930498d2ede13c916a86d27775445c60d5145c5e1e0279cbc534e380d2f2e2eb0d0b53caac84da43c8b12851684cc456be45b54127c3ca46e224c84cee3a79b770226add5145ec770d09e37522d5b5815b4951d0caf9562186ec74f3bdced1f21))))
(br 165
(k 6 10 0x25a356428b24a2fe22830d590a6c0bd31d0d7e2434356d1617a81282a521a2353a3f41925223714ed378f0ca569054493614d5b23a7c4b53a4b46f4189de3c96971909bd36242b50b52191d3ee3)
(br 95
(k 7 10 0xe344aa434a224291d44a949992f3190a5ea744e852cb44b6c6374a599e2e5e08146aa43a512a50c99997a9d9fa0c0a1dbf02aad6e764c42b7938092db1a2420aa1368c9c044b70363448ee5e56c908775f0c6b264258c772f9fa2cc5837531a2b24f3c9ac62c69d35676434d5131376329d1ba494dd4c490a622752db491a27c7dbc354a927512374a5428ee669b)
(k 8 12 0x15ab0c84b09c72d090a4c9b1391d4647196366cb45ed1e71c84df3b0d28285da0c9da86418ec58849c34748e941d86428f37cfc37541908e34765a16b6054288c84b1cb48c882d951190a5b8b97850cbca19bc978e337a4c8889d96896af63b62cde08cd557b8b97a0e7f871ab3cf1608fb4e8e760dfab1ab37a3c2851e6b1ab86a6e6628b212433b61c90deeb6096e0d1f214342b4892d92d4588b1423347d144c6425949898349868b286123693214b68b2f2624f825b45329ab314d8c94846096c96896cc45a68a9eb04b69b1d82d38150a5a3b27a464d6a18cd1f33c995b1ac18486cf6b6514526430da18ec8c95a29921284d615a284d65bc5a4c4f4ad90a322671905adb49d429271d14a12d83568649e68946425ab5432137a3c4c57aa49498e9451e70d266c1d941428fc1d26421ab211131996a0e7f5f))))
(br 187
(br 59
(br 159
(br 145
(k 6 8 0x48da702142b5326931913d52ca5af57148c44b88754159321121242754159224288a4450e42c9b88f90b948c46ab45)
(br 95
(k 6 9 0x2a50679c44978a1ce4f32f63cd463998a5b1529e509521f254a0ed210c834e45cab56a17a96a72b9172ad51c642862a2c4a99c8a1142392776d649e721)
(br 165
(k 6 9 0x1314b44c72ea7a339950c8c919cb9192e2c1c869ea1b54989315fd4f29e838c8af0cda0ed69cd3ca4d0e430d242e3)
(br 175
(k 6 9 0x1051976ea0a1d98851c265b152aa4b4aa8899ccef464ed2d4e42c298f0e72456ab2fc5c644f6ca3ce922c3314b423cd598cef465b5192632d1922db2f2598d1774dc1d271618364d2464cb68721)
(k 8 12 0x232b911e8d6b05d29a5ea04969398f9d546444988918895596edd0f8b19247e0a2736196d0c8f8918c91982931244d5087a7c36423464f12d5cc5482a46b39b121444aae0f4608b64a0b1f2aab0cb686454439464e69b1f146a689143c47164845ca9a47d2d3a86a8915c96c569223b23d0f59048c851e5d5733bcd9bc8c905648ad29ea99c91941516284829719096c56952509612235539cbf160968c2a1a28cc5a5194b5124b2fe2ab458fa2f06096326d32121a50c6490d94555ba8cc46f62a4f9183aab2498856543318a9119096b2aa45e0e3edd31624361a1cb45867215a142d5a79cf06446f61cc90ab25b1aa86cbf1719c382be433129a335213a9215670643b54465059085a5522456b1f20a3270721ac90598c373683)))))
(br 183
(k 8 12 0x5345b69bc327296e6c47d0d82880d365a15a86c146a8a1a2cb45365b87418a4c8525121b09314270b2daf8a128c4e62a2db2515b151fa2c50890b24ad4592c2a516835fd0c828dd4164224361968c9a8721af838edb215fcec2c5059c9439084e663654b4aa91f9cd6c2bc28d23759c9b76052d90d0e8a079b887364c869f230b5057b26627cc941c6af98c8e722e4404835fb0b459692338ca4a863769f83212176a13261a71db42b5970f34f6a82495aaf868af71a46434b)
(br 165
(k 8 13 0x40abca32fe4d0d7d1496cc5aa2bd4d5fe1a8306ac85162d432ebe5a9b13942692337996be5b5b096ebf0a4972e48cca46572465234b42bf2e2973622caf6bd4341c85aa4644594d3034357c861a1f13148f32246794b4cc93d48c85aa25b2519740c868a0a54594357c861a57098c8e72e3079286af988e1d7d71052d1522142cb95aaf125629e732d52d6a184e4ea1f0a5b685b4895d5f0d90d3cad8b4e34d52e7394589cae61266452555a2ebe5a4b4cb901446124055596a044b49ace732a2ae49694619764ce5165347541b5417652e353945c343f2f)
(br 189
(k 7 12 0x5c45cce49caa24e6ca242af54693452420f3194c4465ab215f939494b291e3768a161d793c6ea45ab21afceca89015441d2a5a891673a28d4b2452c05aa2b46368a8b868bb3ce2a21b6b2ec98d445da2c4c63291a2a315aa799c8c9374456731913152515afd144c4a18cae6132f)
(k 8 11 0x424586d2a288cd8484dce433b28617b8b2ab43db9e6554bd17b4391890a2d091998084f2e5772db9cbca294584896c8496d27161ab2d25a84d16e6213212432da192d2a266d01478dda28a5192916ac86763252d05e5cd715576f4591d7c9c981a285687364c869e1d298c54284e72112307357c870207380c865b5fa184c6424065b4d02869b2d80aab450b596890cc63291ce4116c948e722034596d0e3e6dc44a0ca8a8b8b2e65563e7521b052aa5cd8b9caf44262a116535277310d82c7e42243014265b432422e4b090483a89111771529ad53cd3c4848aa4343c085469f832a38bb298b2434396d7e5f87)))))
(br 159
(br 65
(k 8 12 0xad056abd22a91222f912484910b5b1a2458ed25f242ac8b5aa8b5b18d543192f6b193a4842ad1256c7ede089b1da521292466c6d1deec250d2128614d44aaec71fa2c24e9058e7aab07d9e827cf4caaf4785eaadba123611e689509052049eaf55ac1091868465ba44a445faf53a30411947a44c10e8b5304937d5455e1122fea4274d54a923628e92f57f7d54552123aad3c29649b19e689054da5aa5ac654311)
(k 8 14 0x162bf02e4926b15253cd92f48cdb7b0da60ada304c520aa95eda409557aad6254c842b3618a85196ab91465aa8632174738485eaa49eb042d65a8f8a35eae672751432b89e13da193d4650ce6484b92322aadd464b691c44449722431f9ed0c761565b5ed23156919116ed542eb1f55d8c48d7a485098fd0c315752d82e6325baf88c9737d2c70d2234591f4ca64c4a1ce491d3c9dc64a185ccc6c2466aa01ba5556612345eae6739b119a58274655653e477f05acc72e23eab48ec247d239e8a123eb923eafb7448ed65aa26336335a448a8912d58250c1960b1f848afa4447dbb8d5ec0ae911559ddeca7a3123a4ab20b9e1ce6778b8c846c34a193b298a494d47b714f8a9479b90ab4f3))
(br 156
(br 170
(k 6 10 0x47c2fd1997882ac4b52fe920a7a5676911d2889b6f7311525b45589d5faf4ad2ba36a456258d1116c5597ebd5cc8ca592355854c95235fbe42df43a4af715)
(k 8 15 0x13148490afc2762b0525ea5c6428abd4093a52573232964c6469788cc8e3e444107495ed7c17f995e8bd2be92112c543488883a4cc6df4b2fa5e841df6232f2471fcb8c54c498c8c09d98a0e9238eb61195ae648cc36ff4b08ad273f4314909141cc6962634b0ca48c8eb60bfa49a420cb6afa1dbc20d5a2e7631dcbc418898ca471fc08dc24b635bd5e4957a968968898cd7e7656d430c141973b1d7e460ab3ad6c15689b1c645d4a2cf6c7238fa3c91a9e3a48acc65e48e3e47cb924655def164c55d0b256d242c4572fd5e2b4a1cf57a4669e58e3eab27688a92b9be94b4b5196a8afafd237192124b494ec49677051433a9072d2622bc83908a4e5c9ad0e4b4b0e324abf98c8ede79))
(k 8 13 0x4bc246762c7612e65f19106575714892f4f55a083b1cc42c36355cf4418832b531b1d160a5a427689b0d8e331f060a0cf398a6a0ada7cd45fd0e4606155d50c6511c3d542e4ad5f8509236909150ae4a2c44762e4508a691a44ad2222337350a0ce7633ce5f1515ecb8a124a9ea22833c93b3274347915102dd1523fab258a3452e6a606861e48f46a7b715696d25e9d89b13799278c108d6093eda22523051f319098d7d495095e53e762122686ada4f2a117e1138186abd074b809e721123c28b58c9a71727384919246a92c21838d3691108f98b056a153094468b63418a288f2a5824ed31cc8e423d824f182650c12789dcc73222447b07063d0c1d8e5e09e329cc2d4cb63a18c0aab45a5a0e032d))))
(br 159
(br 136
(k 8 13 0x55ac44498aa911653d2b5fd524e8a8cad46b917e62d5bdb8559b6fe0bfa8877b713d36dfe3a3744c5177b0dd55c86565902434f86aa57e2c42257ea98e86aa842856a9d9599cf30958fe463782708c85124b62b2b9314a10f32d94155d6c6e9e69188b55cac761ba159bc2861a7996ca8a8a52e9f230b6ab35a443a56a6e9822969d05bd4aa4be124113315aa740fd22608662d4c124abc488e62693a049398fc4747e248be2b44aacac923555190cc53d2a49bda9611da7c34d52daa6fa091558914eb76a2159a78493ba33550dda7cad4283)
(br 143
(k 8 12 0x5682c6f23323105ad92150424a451d2b731cd9e65b105ad95bc591d0b36915b21cd8cd51422d5721019aacea2131d56a8e565f2b2b085bb5891584c9a4719bf848839d756b7f23b6b9596b2137fa1959414f3116ab2727996eb63b11d2c816d72b5484ea65cb49724909c3b9723b050d84c25c8ad2209ec74da590435a9d423b231bc5691bf89195675152592468b121559ce56799ac448a9368614f52215b59908a6c854348c16a54d661b6b2d8e9424508da0ec5093d221423b1d26093d6b7f0c21d8a119833143093b8ab3a4c10eea11fdbce621a6ac8484aae9683)
(k 8 11 0x8cd3c8c8ab95c2405af0e2b5f9c82fd3b2f95cc4244c115b09d8891b4a8a242c50494190d2329d33afc24762a28248ea8990ab55e4648c923bfab44be33553cc4656aa2881146ab90cad4381048dec286f6831e75b9890d4e6463a63a1573d1122855a8ed3c48e3b0d908bc98b211bb093a437612bd0a2d061231462c8c98a135f90a865765152505315c860a74a928a51642a1338b51722d63355098ae6871d121989218495ba2cacea0bd98a748ca56a12422da96a907395b05072d)))
(br 143
(k 8 14 0x1351ab4b2975515b44982a5931aaad40c63cd8e9a58eb6274d52e6631913a5f5722d535314f323182a294b98880d0e3a263010f99594d80e048eab24c44d9fc2ac330acbea33164e6b6b5b19e46e8b9989f3553a851603430b598a8b4b28a5a8549b5451e945182b538d8d072d16b1e75b0ab38d074b98873139a0d0c719574b10d37686354e32ae9683ac8f30a996cac5aa626e98e8b2108e518aacf545b194129aa294d0c74539d8e5e2032d5148cce4508da514ab579832e58b41ad8bad045565a82d84aad14a08504e72bc18ddb5dbe862e3454846eb8c226faaaaae9709)
(br 151
(br 197
(k 7 12 0x5353148e32bd0a7c666291c440bdb1ad5422f45056aa2a875a0b55095b63173553cf0a0936329e53ee679bd82e6628ca842fe722e632bd0aadf69f1195c54748c64c54f5150228511868b2a232b6ac841725ec66c72d)
(k 8 13 0x2a42fd239ca5a9d0f37b139af8a941885152b92029cb550d2d85f8ce809069d2a4db690dd5c90548e7221a7714311142b98aa444b6d288895a85aa4461b2114258993c084166301091daecab9cac8887d172889275b632682d994bf25add31888c56ab4508a84384af42dba321d965625a5f896cf46ec4507a32123c915aacac3c888a0f46932824369aaa94d554a68bfaae84da29a4748d8a42448e725568a4f41dcec6445734ac16ee64af560e95f9b45086b5e9275fb1c54606c2869835cdab21a7e9cc198312142543652f6561732355496a0c376123caab2b1223698a1b491b148e2f45a69aa2a850773b19112221e543210acae53e1ac835a8755455a5552b5cc35a575f088e16468350c569e1412432350e04516122864373212b1cb68673))
(br 167
(k 7 10 0x507033523a66a0a5047cd0cf323074ae56aa28e92aaa1b28f94657a88cac4ac5cc657a88846656bd5cd113c87cb0288caeab39088aad62283235494380819d4365446562bd113187538c29b8b5be86a11aa50dc773444f321)
(k 8 12 0x20b3128a4152198d6c5568a29b5b9089cc861a1c650c8421b995c67311302aacb6634b139456aa5968a37490c8d4659511459392a2a28a14e52da0e4455682212dd4547f83b1898a8b6b25b35242444c8a43a1369ad4858b41adcac4c62a26a91c540ab44d2e4291abc4ac84cd62a42480a564d2627990a87020739598390d04909093a5636062b350f323b9884b747cc046566a40706632c280880d1495c849b8129a486628e9632a31dd6b027929b5596d0c68cab9081e6732114590cb430b1598a422631d4865b93a19412626ea82910e72125a23a8ca08632aaa1b29095e8a0afc18e62b5262a329b219690c9c93d18aaad06124545ee056527a90cb6635b9589ce04256f99684ad531d90934262bd9c86097331969e6475f)))))))))))))
(br 123
(br 107
(br 140
(k 8 14 0x2f41fc775aa64c891d4469252c88aac4ce2283bfaa49692d948a5d5ca3cb63a274b0a969f091a3902ab5eae44bd6a0e241ad5322f4474ca7f12fbdac64343b99e9611162a4b498da45521332d0ba22e8e1749940af57246c990bd5a83b10d8897a2f6366348aa44b65224347132815eae6ee97088aa5064455610213a83558978daa410a975eae6f607120d6a992ae8daa423a895488ea0d322f45ed7d2eb93b8a88e241a6414788e2d568d94955e52253571292af11bed2488852eff29abc96b2041ccd0ac5aae3aa9296264949a692122494f24bd2d7ab94fc8c283499489f25c2b8914847291902ab5ec54568ad526365b5498682366341a65722b482856ca5331dd9c236521c482a528d56a7d262ba4ce1a133b39f652a90fa9291b43486ca506b58889718ca492938a7c21c97549f4b396d11b454fab57ac1)
(k 8 13 0x5244b84f5054b2d2b2504378d2b5a49692832928e156a5ad8a52829797c865ab916737894dbe8209fb9a4e0ac112f488a5132a4b0452aae82156a514a4baa65b1112e2c45eae45892a474bd5ca5e820faa48a59625cda6762e6421535588a5c4b8d0cecbd4f8bd0634bd3c5ccf48890d34a6e82c15a84b83c92aab88ac45a52e16158a5e42b99693d0a988dec948bd5c8b93067a0a3572e417b4911b5794b055a9f13e4b858e044895258d245cd5e520a92c72f57889de4725))
(br 77
(k 8 12 0x88a041dd62b917288ad4224972744bc6d520be44a0c4186544d1496a228ac6d320b398b2daca64252a915662d64acd950a0d24f4ad4cd66934f0aca0d3225cb38ad4f67f5715b494b653435cc6456d414b62212ea91464450612d41d662a08141d651144a663229e20eb3152a44150a46448c1526c1568c125297242237414669eab0a09a56a1a4ad88920e86998cd2446d3952939c8846e4367bba872d5cc34e9)
(k 7 13 0x25a8920ac113f82915048d66933f94c6456490ae6c9a4a5a07727a86a16b2990c14571a9996710b3fab95921a5455a69a495196ca48690d3b93d2669d4289796b2632b90775c9210ee2bf2157a5ac98683acd45789722a515599f98f064fc9fd3c14522abd66e25f4512b6be9163aa244b6ce458b53aa5ebec92824d54515a86d644fe8b573b89153c908276c357484c22e52359429654d65a998cb14e9)))
(br 124
(br 147
(br 110
(br 149
(br 175
(k 7 10 0x2c6364535b259bd9bc0dd2a4f4954fc3c92a733b84aac6bd8dd7e831425f93d2b86d0a5a8a44ee8b1674352a25b679e8bda748b3122304617a6ccc50dd58dc529dd7e7f15a43522165b3cf61221aab8ff5951e5a87)
(br 150
(k 7 12 0x2fefe56f0e872ae5feb6ab1574389fa0c57ab08737821d3a529fd7e0874e9b40da6f0da874e8ff910871ff061ff1e3f5589ea84a6e44c1b4e3f08750983d587521f222747faf2b2a08b5ba8b7a6cfd076334e286ca86957d582850dc1d6c1dd065f98f55d8c7e13b6910e2974eb48a5adaae7f32ac1935559b7228b16300ed3a6d43d9cde27b6329b674fcb3aae29aa13bd6d0673)
(br 180
(k 7 14 0x13a8713d4850a4f4995253aab0de025a656e7f21d7e4d53f16a1259aad4a690f0d2cb222747faf418588ff8f1622757e4a9bc8755d8c2ad3bb38ab20d42292ab63c4f4de2750f3bc881aecebf1095fb0e8710e84a7eab1065254f4fd578f13d37884ebd0f3b2cdec9089f9c49091d4228e472136553e3e5161a8b10e14287379593373530f3f10e1951d8fb354c97a1f44fd4359a6ebd0673)
(k 8 11 0x27a91515210da870cdc7d49a69bca697a2f45363e5ea2c5621cbd3683497b7b47e92bf14551d7a0b3e1d4321a6850a74908a1c0d343025da685922e8ebdad8444a14ea1c52af423e915689fc85421bc874ed375e830a2a747fad94f10f572125968a536435b45909534a6d6488e44a6975ac966f62ae21f5f51426c6ab28a9ea420a56bd3fbdafe6214da7db45ad963e20c1434d418d92777b559bc2fd32b7175515224ea1ecf41))))
(br 128
(k 8 13 0xad04c9de7aa50a5286361deeb4523613335baa7653d0d13b55855cfb674c66b5d888559b4d51ab4550a749d94321023e6b572a22bf6714b4b8d852e6aa0a66eb493b84d91f5d2c7571631b50ad4328995a85acc61a2ce59f26e2b3b1b1954e94b61a2850a1c88aacac95d58d51b3d04284f25644a90658cc4d3c7343d9d3b730509e486a77069dd2e6ad906b5f835dd4ee18f4b16a2d59d47856d2d425d61b491433dbf847936b51625fa945256a3b8a2d2d8e39047ad6f2868a2d7e6265d185d56ba311128a2c43a7ac7ad86d15a529fc1a58e4a89ab1d4220d4a7918f4787923d2a2b542b50a4e561a0d783a0a762eac9afa76cf2d)
(br 100
(k 8 11 0x2976508fd2eb2d38fc2554a5709d9a873b98bf9f97943697770b1283b736858cb6ea142a514196ab50620c4867b7708f5692d296505077f5295f067506ca6d4a2b4a55f8bad15622fe1a4c45687752afc4c68ab1929090b1479422954598cb67b5f067634bcd1c59e1296dfc2fd4a56d632510956895a4c7d1f3b067459813f89110aa12786f1f418e4a91063238ce47a2d62224a2c344285745a3d2a2d26cd8c3688921d9c225b37b1b21b3671ba0c3786f2782d9bece277759fa444794f3195f0ce6313abb89ece7f09fe265a8f8a798c8f88a2d7eab)
(br 163
(k 8 15 0x5b058ad6da2d522672778f4fcc70ea9d835886595e93b1d417b7313a466bbd97364d1b23e166e6afd2c6c8b22769d1252f6e69113aef7b3181ad237b0469d99d23037d1d7c4f52247d2a08eb74b9f890ad4a50fa57ca5aca4414cf22be6f52cd6ad63a3c568acc952216c9889a3c84d1e427a7891dcf2e3b13a2c522123794c55a63bd8a1244286fe19dafd64a5cb51e8fab58e87175b9b2ebb879263970bd33d3c0f26798afeb62f42fd7faf8a55e85edcc4396eb77b2791b5ecc626ba365c52f2e4f6ff8f131ad85fc36fe5b1414ab46b1c7e7e8327a47d7e545090d215a3544f872635b0d3812ba2ee5c9a0ba13ab4c6284f287d38692140bcb19ea86be0ae5950ec8823a64b2b913a48ac431ccaab94b28522ada6898a452d1422b6eb2102c51e5fa468a2b4a190ddca2a4ace9878fd757a8b)
(br 86
(k 8 10 0xb1212a1109bd97352d8e20c43aaeaf6718135c94426f61e4bf5a83fd2c23ace7921d8f3112210eabab8baad67e425574598f1f0bf94aae42521a68a5a935106d102b5a5d065a2d45fd95614b42450a2fd6b4d988a535484d3458551b3d5c122a58491f4ee422c65b759e86916248a83792caa0cc412da59fd8e595412caab45c7e4b8d2129690950842cb40d3914894309bc97b596ce4b4848633586947de64a1254a69652c589965b81089848409b49d968acdd45bcb4955ad0453512948b59a88396d463f7f)
(k 8 13 0x52d112ca596222acbfba9752eaace5d81a6cc4ba8a4d669a2ceab21c6cafe630d156366822b2a5d245f696acd7c2ad6b7598c94a886f5645fa96133d2629e9350375f90f310da48cf6ce1bc3786fb38dcb3a1c9e29647e7a7f4589ac7c9ac345655fa590e2957f310a196cf4ee21cb98ec12dcd8fe629e821f06437363f27d9c8b159a48a10b73c90f31d182fd6b31436ce77ad8bf1354f6d36717e8b13d262a52861214b3514b316c847eaf352965fcc56a77bb81c57e6f122295b226d6a7710a9a96a67052932796c9315aade7e83))))))
(br 100
(br 106
(br 175
(k 7 10 0x67c18d4a8f116c69224e68a9b20225b4b92a7a404a489b9dc941de4b4b15a2b4c6244fb3d6b93db39e415c319bdae0c652b5ea21dc529bd362843b544b3848d252d6b9bd561bc31a94ad10a48aad1e9500ddb2894e9220a631a741dca69147825aa56b98c773f8771572d27e47a8516bf)
(k 8 12 0xb9bacf40fad79e9e410c733b84f676a5478c3cf454c34b61437137951272869bc4f4f20da57545168f55a543190d12a50a76924050d36afca4a4a1434530e7f1e67a0ee431cc9d91f4fc4d98ee25b0a114463b89bc378b39bc7eab4a84492647a74a293136a2cad8559bece7f5fcb49e853f1e9fa3c4a95b4fd7e8b55c8c14a8f2b8a92e6e25152d27abdace9f9044f4f225a6ba3d2a57559350c60828fb3880ed5676bcf42457f3112d1bc36ea5942561a2b6e26304fc793db3a3f3b0278f9ae23c5b6ce7f24448a1a6ba2d7e0573ca3cb69226f4aaae934b))
(br 134
(k 8 13 0xa1022d5275b2a2aad20231847e2539afa944547f3683fa2d52454a9346915288f07e52eeeb898c3686c8dd06750fe30231a0c7e1b267bb8a4d8c2b363c4cb44454928d2cdeab1b24ac31a3c959fc8b2387f4b455b646f5f4eafc3f8d9af896c04ea2755614b2cf774fd061dd366312d809d488aaf7a14a40552751450de2dd2d774fd0616d3663d18808a14b706b89d407e9db489f8fe5aab0c1968304c6b50e2ab6c836a3c7750d7f12272b0aa49685dd06a931863ace0c96911a2883526b21f646ab08328a8a9234931850e7cb547dc4478c14542751b47939c898291a48a1404c196d7ca295)
(br 138
(k 7 12 0x17e5253a19d56adb49af8950bf56db41826bd652a5fd265b2b025b79141d798eb2954842454a56afd1e25a2fe82ad2923c89231b415693b5065a956b9d3250c756849ced2d52856a3ca50459d27911663a3d5a17e49ced4a15da885056a1582a0d2415a8fafcecbf0c15684aebead6bcb4c73d)
(br 146
(br 82
(k 8 14 0x3049d975318f4276c1d0845982ab419f458823e76635fa742fd3a3067b410f31833bae8ab2b85e51e2ad3b6b9d33d2b447a76ea09ec113dd7aef832acf32f6634184eafc2acf34eebb59a4d2c52cae1835925741283833a815d0a4ae3d56574c10e2216f2574c16bdd6772d17e2e89b17e8f3783b8771ccba1ccd28f0d8ad03baa4d9306f27d0b16ca5b3110655d164db5c22cee254562148b5683648eb163a3cea67d4b05b9ea969511eb11013fafc2027f5f9014a89b1ae8f58e243e8c71dd1e4b5ae5757b98974c635c9509abf559d35f)
(k 7 10 0x638eea5a6c307421e52141855a76c10c683a583191f1b304989e6be7d23e988a0c7c29cc69623d1f4a89b29218ebe8f58a74989311f6b22e31f2963992b18d828f4a844cc4af9f4226eaa49afafa3d632d18247e7235d1f9091f23e63524639310b142a3cc775a58abd24831496ba3e2634920f867906e22c633f96a63a3e5a26226daed698c96825b6d63a6c8b6b9e41fcc65b58e1fc63348b142a3ebead))
(k 8 13 0x24d2b6d0da47d067d162525014aa7423cf2748e92431f4aab44ad6d2967d9888f26375809491122da8f268c13ec05621415c4ab8fd245151f014a88f07e0ce3f45db447e7e45d040fd1659cc61735b57c632be1ceb72bcf9fcba94a4c49888f80d2cba97542816ebe3fa6d4b3d3c847031dd49a8f58b1ca496d989494c423ecf01a59590c1a4c7d2ab514a11f3fa94318e618d828f4a83184739a3d621071f0632ae3f49282a8cf434acf013cd5d5b2d)))))
(br 95
(br 106
(br 175
(k 8 15 0x27450a1c13980ad61a9909155848e24ee16a48e2437478774b4fea508f086a5a2d7a11e1ba74c62bc6ca0248a843f922ad438a12bc5692a4e98c5086d2455a87408c08f28b077489b219f45a3d424ac489dd5e510af0dd3a6315e2565933e91508969b47f1429156a1c45a564e52b238914b4d91b83ca452d18145a85aeab3787f0eeaf122312913792d3faad4b7d05922d5622c6c934b53a88f25a9506e9d31848ab447ad43a8d91179f1350ea12e825556d92a298cb44a922af11623cea24447558d92450ea13787518c569428712d284ea2450e25457a74c63516a894088f11e35cfe6309d244de3faad4b5911e1426f06fb4a8a645a3c9991ad91d164c55b4acc08f28b43d1c3f92235e1a1ae28e8baddee6323)
(k 8 15 0x15b2f7471472ff3f17848abcfb3d05adfe7e19c5aaf68f0d2625753a849319091f2fe86c0480a3e6b9dc495ae86a2f464c50d0436fe27d38cdebcdf0126347147478fed726215e33cc50d8098c509310d7b4943454e85ea64af9086ba8f3184a2ef62fa5bcf486d8cbea46bb96e5251f37ab461e3f479f8286da9d2d4d70652e29ddb56a26a6d26a5a98c5c4de4f4ec045d67a14c8696d2a4f572149d0ca488cee0291b3d2c5fd1e45898cfcea4c48684fc77495099e721295b9fc5c93a515428b6b8636ce58c5cd6d167f0c6b55697f56dab0de3b90f6328a36a2e572d))
(br 94
(k 8 13 0x35c912eea50a594acb7d51ca2a921452a4fc446ce4feff7741c340c73b011daeadd751747d185d6ba1fb5cbad1ef725116685268884447f252fe95cf44e52c4895ad082cd8f66934450ea3d04514a8ce5159e915868914c42d49147ac64a13d38a0c9889156898cf4e27f03b92d228f2564892b35c9147894abad7296913f8488e27709ccf4e23741e854a49467e7220e1a59a3d7c51ca2a2cb49475add468d064a8ad35e934b8693915a9c9292be948a389eee8fd1a2c2c7322c6eb7b139d1947115b8a46ff3f9ec8c22c765c8a2a2e8e284b118c509e50e5d4b1d243f9b2870a12e8ad91d7c12a9198d529febe2b50e0bd58b4cf435cc44586bc44ad9aeb1d1c96ba2b42b5268713d91d7e52045d7cc62d4f237f6749df4adacf112b6afc8c7f2d)
(k 8 12 0x28419420efa5520288cb55208f50abc58e5aa9c4c341941fda4a1af89ad9d3f292a2a4a5127fa3a591123cb3a56634fe5a9d0b250a6252e028a92b272a6cc48d82965d47db71223e73019692d2461bebf1b07e5b6fe9928ea5d34b1a7e2db77afce61a51c8684e95f4b47c04af8afce501d19dc53682afdec58f2257f572b92ad4bb91f484162874e8474588b05b319744a5162ce4d95e7cff2d5693b275772364ec948086356cb48f86f0fe5a5352d3ba0d6a2b47d07ed712d5697b6bcf4508a196cae2ab9)))
(br 90
(br 165
(k 8 13 0x35cc409dba9ae0345175177bad14b3a741e702ad2f61567993f1f4f0a1d7af2292abca6cf5b8097553663351635b5494189518e4fd56204c76d063ac8be9e6534956879323471755c8f2ad988c13277915f2e9575b58367047b058e0b9ba9bd5fb3d6c51eeb3180cb4a393f4182446a0b399ec73f60a0c5789360c06ea149bd8c60bd15c812523933b067e831356a837a3d8301bf901122bd29211f7fc7851d1fa3318af9f93f5b94d1444ec14ac344a93a2e6ea11f7908f576f286c05823cc8f89523c67bfe4c4191e404ae5bebc3c93b4d81b257dfd57013cd1e27c782c51e4aabc5edd423c4d51eaf8088fa3b045e582c6857cd45e65b5f027bf8adbccee0217f15a3caf64e8fa33185ee3c6bf1e83276af8bfb5f5f4ef1f013b8a3af41ad3623e16207bcd1d0147b058f25)
(k 7 11 0x26437aad2a909d33511f23f361ad1f23cc623e9517947d2aadac94755c60a3caba72a3c7e4274c949a97586c8c8fa9298856c7d31928b91352ea6f10d9c47d721cd636089fd8cab18eb213f86cacadc06ce830418feb924a47a3f5960ab52a142af03bd7ce68f0a1a492b4c64a670479f489929d44a9673e83eabc57ece4d47c05632d))
(br 85
(br 150
(k 8 12 0x10dbfc04b18495b34bbf836d8d4bb9b5c35d723546b90eb9ac8abab56206d508c0a1e1b7f47c5e9352945c9bd2ad7e58d714b36a3c928b19edfcb1c7f1e8b0c7d8e3e0ce37ab49cda4d9bfcfcab852737573375f14957f36149cf88eff5bac8c383ec36ff5b9e959149ac84f574fc88ab20fcc1428a135d735b458b107fc7c7c9e8671b26fc7b5c8683faaf3d608d52b30dc8dfec72b1576092b4c456d25aa27ad72f409d439ff1a4f49ea1eaeadb288506f6b95ad5222bd4484d6fe88d2c364de95102ac8d59a85158335ba88388a1e1b67)
(k 8 13 0xadb542b77b6ba721aa5e9835b10e8b4fcfa2bf8f29e8b4fd633d0d9ac82455dbf9f67b0d0d93c909116c1568ad202595221fc9fa455a6b2ce32e4f18d3f358808afa2a7e6b0d7aca152ad986841883929e42c6eabf8d75d49edfe1b2312548c457a434675349e89586dfd1110e4d87909e88d9cd76312a28448d453a47e1290ab49e88f246622561a23c4ac343591e21a8fcdebc988c18698ef623c43cc50d458c12769125421e226d1422951e2752a4f09adfdb28898ecf01095084a44ae8f10a6f10b670919e4d62143ca44de04e9147e3c9e0de1b42ba451e9527a7945b5dab4b12a23ec156860ab435d733d8a86152aa514b92c457b41))
(k 8 14 0x1df46bd0568fb718a9724fc5686ba63475857f0aed4288d73c828d6c47e8e7221cbdb5efe7d5ecf42a49da593f05ff466b459479fd2c9fb6a1237f3ecf58224d2d15f4ff4658496dd6fe439454b52b4b36a5a6c230491bfcf57b0d14a5fca5ae849a56421169131c1552652af4b98a890b545fd8212945a7e2f08aabcb64a5227d6a88aa438d2b6d70a2c851e15b90a3ccf472ba2462b7f08b4781df475f11660d6d3f3e963395ecf46c847d14aeab465e8b47a59470da4fc7d48dfe7b0d9189eb542f7029d0b3c352a5eb0435c9eda49ed5daa27a792621c443d7c839eaa57a5b0514a2952b58214a98d2c4788fcf8cf3d5e9b48694a13d37a2ca58f28f038cf501afa92875697235c930174a5bfcf6be1e51535e9385296868d75fc52ce67b9f5eb1c11e958693f4e52b6ab665aa1))))))
(br 159
(br 91
(br 130
(br 100
(br 145
(k 7 13 0x1212cb872429edc44846a9ea545b4dda1c240d6954182da5450dfc8c8ab96d2a8309541a5cae6dc4aaea65e9255d0633119dbb0e61c5ac6495ca91925742374ad11924ac27db895c869714b886edc833e94955e324510d4a9ba1bbb7c5957a495741945265fd4b1261d93c13a672d72eab9ad3f592861424eb748cd272ab4a7b45)
(k 8 14 0xbf073a4a5cba919a486b12cee5f8730ce284e73d4b8972846d039509dc95419742597e07d48aa442a3e954191f1cc4aa7a47ca7e9c76834b95c47c954646629e8c92a33b3b0e1cc5f4b89d2457e5b419c56650ee912c68dedc8d8b525519a5d9c8fd5d06930e61d8d9297494d89541821a544890aa11225aa6cee6f131968635695fa977125a10948da67a958f9555b4b68ef3190d944488fd444b937164c48ca7b1f1b3751262a4ba1356a24d5a2431f4ae848212aa907db5a8430fa1a597e932969f07d5fa5cae2fc97a482155223e574aa4405b2ba563e47e335741d645f92e25c5fedcda2965fa4eea2af5b16b1913d50a550735))
(k 8 11 0x516468f826d549494591d245550620ee31f5095924755252acce61ad9089286b62744aa84b21430d4c4428f243430a4d523654555d4355262232b53654363418b39bcbf1434926294890cc6e27109e9747750952830c8877a8d5646909094863e95488912921069136952122932a496a6224d226dca92c55d26868931bc4aa0e3f7f139455233d56b541b31f4852e29490a8557428989578fc2450b66c629491a74849b2424d991a42a14f894a3f094855add))
(br 121
(k 0 0 0x0)
(br 76
(k 6 12 0x20cada62d92824853d918b98cc5420d2a0835aafdb30d2462143bb640339ae834b499310d6b191f46eab415fad50607998ad55a14b3cca49ea97234f87304b5aafc9727a3644c6c6b55fa0e56dd)
(k 8 13 0x1594ab244a92352e92b5159a4a5aaaa324b4c99ec549eaaa34f1f27b21a593d4c65a2972d12198a8b3da3890d2d192425152b2db5b542b52648d3e4c461d4b96d9c4ae627d25a4b63e484bf98edcda25a1af5e6f2b29ec8c49aff1624d4b1628cc8e921422ae5b4aa1506dd25633b063041aa6ee5e565ac6c913838fc850625c25ac12aeb3a7aa14a93d25a6ecae4283d78dd11947f2f590838fd8e9612ed50d5a7ad447daa5ad2c6aa8b1928a182b8c6549b1cb425e56242892c681ba8bfa4850ad506dd168255824b5731543420c41c652a122970954ba0d7ed512d6bcde5fa92039cae42a125506dd28d342fd5a43486942c15a93d059e932da59639e9e449893172973685a922a13bafdaa0ca9e9e4164814bafc2d4f22867a90a7c42879484bf5aab420d4216b214f8b111f909cc47d7e834bcadbb29))))
(br 99
(br 130
(k 7 12 0xad9430d1221c42725748ce2914985284d1c5274b48d3e2628b5685ae624b04fa724b98d2d2347af43993a0638c9356a4c448a630d52871262a523286ad536524a4ab685098936b656c9187745a493942484cb4e2a550898a1427d0a9b08fe549617d1f9ea2c1a4be1a44dd6c9a8f56b24129485274b48d3e364156aa47a4491a7c91a3ec952891a3e9123f094855add)
(k 8 13 0x25a5c94b247455ea8425b5f8692d8ab24a298784a5add115648995e95b25ab95a98315a27c975cdd5ba1728ab248aaf41bd4bad92d5cad461eaa2aab52b6eadd20c845693e9e856b2494b76be2b40ab19aaaf48f860ab61ac91820ee26cb69227d72b512dba92111e49c7ee24d42769b4893eb58cb76966b15b9a93d14bbf96d52531258631d67ac9232a489893592b50a14c6962f8e2bd96955263750baba89f4283aa771f5288f92d5b590bdb18b1cb63e13eb58c97b14a08f0fe54969f05c72a4b184774dad6634b14213f2d26d4a23c9b1164f98d5b3d6e9e417d9213d2be4b26b251e03ba25932d5a85acb57ab1))
(br 75
(br 92
(k 8 12 0x50c47c72604c08e6c63cd3147efa7d2334d2741f52a23e9564818e3e950babf41cb44a9d23a40dac9aaa825347d8ca5a95c18f31245154a995fc544b63e2e8aba431f2852a0631dc5b5ac7d7e17495132bf48823e639e97496942484fa950c650afd92d510a0de85508d529e852d63e515094b460d7511283a6957535759dc84ba2424eb24915882da5a7d0d29d9642aa2671f872b831b244ec992da46ee15c9d9325b0c596d0663a3c7d7edd)
(br 158
(k 8 13 0x4b52a28a5d29a9586b041e6a152825b5f52957574a85d0ea79b223a692a512d25769af9569586847f22950a1d7ce2b0db45154229f23a48b08b61c48548da63f771698fd9c8c8572da5441752b09c8dde3f5782b249599207a772a522484489dc5298c55e0a3caa45085f96d214590d2bcc6091bbc147954e8d062845b18c3c92277b690d0b6244eea1a4896b04b6d1451d825b2464ae8b2124223e3918ca56095255c4845b3a8e5428312da28c12d850d1642c91655264659457d3e4258c55d772bd3e3e914ab5411f0508f9c59295558a29232b2ae0e24ce455148c7d4a285492564ea431f0632ea752ecb562dd)
(br 59
(k 8 12 0x1491921224f9635563ed92da96b260a072091ace4552d911f56552c986a540bb1f149509d3151452e8a9244e30d648c1a542544ac7d43056ca948692a1030d3195512b394d85d10d82a0c2260b491621245d2a90d21a5592b521a4b4aaa8531163b397f0d16a416620bb5550e8d0628420d4226286a0d6b05071d384b542712ce83af841ad4a1bbafeda048a24a15ac1420c41d9ebe16a83142c9246eebfa48968e48695f1c8435b39123286ddcea43522af0c6a525a5089125648d661aa94ab544344c52220c4ca46aa55d931f05d21a969c52a5fcad4a263554ac5d044d34aa2452d564c6952763a8c6bf5a8989638fa448ca3ec914561d428fcad62dd)
(br 48
(br 110
(k 8 12 0x16328f3114a399131f2daba921a2cac82c345a8b1408b2554831058da452a3916a86a6ca292b429214adb29685928e8ca3e76294732245acc41cd4b098f98ca28b529a91b18a52436d47c24ca58fa4483aa895484b5d9c3652a5fa965641482a94bf0e64869eb164e545552d5a92d588afad44d5b25365ab12c629241c7eaa95a56ce2aab519241b648da3e91a5818e3e912af09171293635563ed982eac5a8651f502414b2244249d52a53d0d4d92b14a730b6c7e0b4f20b0d3893b3648f434848b692377a7c7cc769)
(k 8 11 0x1829d2621b377869194355e20aa950b541769a98a32102a8c357e59d194c60a74ad490aaa8aa5a20a485ab558f82851f41b56324ac60c7d2d20a609154aec2d986a5409b595a93a5360a25464c14ba91fab89f326ceb5968b0a54c120ac93a61b49017482dac72a16c90d6093a2ab053044161ac9528810bf448ec192893193418d7e3260a74a0c3e906609d2955a8325565ac145a87198818d06b586942bf1615794203731abd0648a55ab6d))
(k 8 12 0x4645f955acc3474a32152bf86e8c8690d3a4a1418a13a4489d22857f0d26db46aa0a245973a441afe1b490489f4a5828f223d625f8b52c43ca7c82964724d8294663ca4447cd947ac4c6dd1d28c8910a916522bf3a61a20b4d4b4366c2a8859e8a6f12da298d830d4a8d519274c340fad58c88fa44bf20a74d661a83135a6a5a147a6c7d2d0e9508b548d661a95c89194b474c1425a95508c128632d50411c5227497e30460c7c60cb4608c995a5ad94ac36da072950914a92d50b543263e8c9d30512348841db448d1f2ba452a2457e74c3692193050853891f48a548286ca84a8a452aa50914aad42454abf276bd8755a929a7ac5ba09)))))
(br 59
(br 187
(br 65
(k 7 11 0x8ab24dd0d53260a295bb1f0916a86acf49a4645ad353d2e84154b1f6e84566a2d69191dfd8b0f3b5874a844e4d9c8a47071f86d640b0af445cf64755d1971557174523213248aff165256b1b2466d7ab23397a5cc4584a116aa2cc6320a5dfe1a2f6630517565e621537f86afe52109c8931e4c142f60a5ac646454255ec2951b22d4ca06e4b5e82a4a51b92c6a9ba3b48afe3f63)
(k 8 13 0xbf15e2c56a2fdb43653621ad918d5e3555295116b914a4d916126535ab746a90d0992849557b54366c648662bd5f8a492148d2ad517f524cebd828955ace452eca1f48fb76b217ea5b75262f4dd9187111f868d59ea567211921b6d5e9348692347e0a5e8bf48daa952e42c6629093d9189dafc84c8e3eddaa9194a41c4b994d2c17a71258dd1ba7107d261aa6e8ec139296a9ba4b45afec6913cc3756228439a9496152b89d45fa973b4985249582afc47d2a3e8716eac429705919231ca944f50d4aaa5160b898382d653b2d90490d2c8cd7d36c9))
(br 171
(k 8 13 0x50c2bd6447d192babc50a56c18c9358c5a562324d39d24dd478a51d25ca84a945896a528b2d86ae56252914ace68f19d7c2871647c414958fa8a1bb1facf0f06466be1058fb546e859256a16a8b3a32a196d148f96747f06c58f357e57593986ae3f6b2b2ad8549d4a5b593c8fa8a47eb3834588fa822553d54d3447d2a9e8b4c7e0b192524f450a565615e3faf0b24ac4f50b1950d7ec68324250e0a0c7db6432b18fb685adb72743a28cbcac955c4a1c145ae5641593a1d7eb323)
(k 8 12 0x1228f0b548a6c525925b0a13388649afc9889e3984a52664d8f4e2a4b1a845ad6b3105ab252616a93152364b54db2507a7a58fc09ea523d0a14b050dd5094b6505b6ea2452c352212641954244b6123751b483d79714ec2559241922324bfa0c9f63a5a6d6a6f1220de64c1448b75622846f2562fcf38da454a4ac64a563998d6a16a6f554f30a5ad4a196e5ac94d85c6634b0a54896a730f3556631b41d7c2528dc154a2ea2e4daaf895a5a6d6a12b4294d2aad4864ac98a1b2d46c4a52db19210f2d920a3cad6634b0615a9cd069f)))
(br 51
(br 179
(k 8 14 0xda2844846d6eab53e1054896b1b13b164b64ee37752365549a16cb5c6dba6d4d890ab4b5419bc5485b5a8a3b426d2644a5234950842b757f2ee2d92c2137b2465290cf55a2d53e3746e8e26b0b5948bd38971465bb77175265bb470e259575524966f479751b4711224156b4915a464c12635b26864ab43cb54e228eb52eea39b5ba5b4d9294653106198af49ed94304bf8c2b594d245a93190cb5074b13d3746eab4a14897751c5eb7412c72319356a25ac95dc6c8966f27a17a4d374469dd1d3a4a5211325b27a2a4992dd1c4e9bd06bf106649814ec869be6a27ca4a5aac9bc96b24a593b8c89f96cd44365a1029ad8e525ee576904fcd6524b52bac82453e5256b199ddfc6a2d59509a9929b428fa3f09f064d8d3647ad6333b096ad6322d4811e64fcd6525b4dd90eacc226a958bd90d9549192accb67aab)
(k 7 11 0x5261a5365ab524256d7ed51212fd6a5d562dd091a5abf8689b17a830bd41916bf8c85ecb55fc66b60bf91c349aa4319cb8c3a0cbdc8c63d1e31e8f13ac7a0ef663d16bf95da424d5a4d89906ba2a62bd418bd931a5c85234791948d215f82f68a354dd1915faf6632128b19ad8bdc8c4798719196dad162bc63e8abdbdafe573d0135bcaaba3a5c667625add35495d341ab19d1ceeb37f))
(br 171
(k 8 14 0x2d4284ab458ec0955ab0646159488e5566b2561bb2b10213d631cd6b194182e4d6dd9189ad64aca2c466c2a0896caf5f6326a4b52b64aac32a752ad05acc8efe484485bb2b12b64921117439aaac6ae2a22daba1c8e9e9f12631f051ba649ad1612b2b12b63095bf9e68b5587921435aa42c8a9358dc23e792148f90535aa46f630b94c94a732aaac9524651f047cc721569593054a2428c9f482c7d53c311f1f836abc180fc92ad20a5eaa4d68b4197c27b2b12212cf22bd5af6284b527a3706c893c30b8171c8a52b4c68b4184552a376be0dd15a54eb5915ab69bb210b6ae3ab8f97f47f2622d93a1c164641448d445ab56431426eb068b0912d6b210c45934b5828d44a882a42dd279844ac862434f1235926847eb291a8cf5568f)
(k 8 13 0x1832d1d23052b0d075aca42d5045d2d4a0b28f5ab744b523868a9106bf8c8aca5b0d0bc8e51e2d57f19ad890c672e15e4197c90a1a22d7bc8a3c63d1e23c83bdafe562aa4eeefa35ac9682a506bf86d8e3f69072324be1baa10a1a6c7ca28a99097c2d9522f522bf4193eb906cb5696232bf04fe8e334b9d94d0b58cb743a9824ae9a9dcb48f9e70dacdfc90848b24c1869632bea6934242bf4895fa2dadaa4252133216656851218fa45ba14541c6427e42a2b742424d2428c9c5221b4a2a451e16c2688c87ed69141afd7b3d)))))))
(br 163
(br 150
(br 94
(k 8 15 0x27ca5a0c67cda4f58ea11166cafc58906509b2172a16399412a52d5f0a10645a945fdd4c6b573f691211cc8e59cb623c27ac74996c5096a731119282f955bfb1cd727d5f8cd2cca11e47142465265b16a509ced211e4fc648ca86278dcec5f8b58ca4a297191b8d1a2c9e9ae9fb59194941433d3eea42cf19b4e048fa22b48929b419696c79edb4f20c750cf495106bf52d8c116bf2225ce4c2e14a2fe22d9050ac433d2e225d4a5d8c17cf3879eb1cca24c9f1cc90d0c2c455722bf6c847d2d8f110bfb598e27e42b916baa8bf52c33ad787908d1d2c1e51649e1d8f3d25cc413ab90b944696894189d5f88b2d69d508852d2b527a9098e23d62a13989e9212473d42886a473da5a0c59e1a1076b06b3698e8f9ea858345)
(br 157
(k 8 12 0x12e6d17fd0aeb4b021d72dd63cf4c7880c6ecebf1726495a50d690814f92eb95a8a589daa16aad1255ab64138d2d5328c9172b51364784790ceab3b549f9927a366026a8d52977f8c84458f59111baa7b6318e2d425cb532b1cbf98f474b929672d44e9aa5fd6b190c1bfc945c863ac6ea175b4e6ecf438ddb4478970b54ba968f6395f25c5bf234b4fd5c4397909096a412beb36f0872fe1cdeaf97915b6715a5adbd8711eadd7c63edecfb0e4f42fae71655cb90da0a588a3d2ad508ab5cda5ce72b)
(br 166
(k 7 9 0xb9354478b5498756393edd18e14b5cb1e62a285c93131ad4418b9438b55f962dde299452c16f17216e847892d66fedd4fd5cad97eaf97f56d165e55f47ce6a28b9083e18bae2d7fcdd66ae2e42fd215ccc70f2b)
(br 175
(k 8 14 0x2af252ae1ce56b5be84958f7f2ed64ac95760d2c4256936a8a2868b4ac9fabcf452d092325c55792d66fe55c809bac79e884ac61168f25d6222d7f753276733ec9ac73da185a45695172b110d11e23ab5926acf4e611663c94479164958f5711b4798923ace24a8f638d5192ad45db435d1e12ad71694aa5ce611c324de4bb5d172b609d42af8b3767a31cd7bf86b9362b51ec915947ad582316b9b2447ad4e6564b39cd430dd2d53eb3d044f5592d53f57c984aad4dd11e6e9592fe1b6908e6bae4809726082ea94953061a5cdbb3d4b98c309694e9824f4b9569692b37f0bf4588b98ac7436e82b5176d4ac4f57f45957959745f95a5b6ce5a55795a05aa87)
(br 184
(k 8 14 0xb512a5a975650b14f662a29942e56a24aa1975656e89ea978f297676a93c9ea4a5152a4856b412c6a2925acd5c4f91e5acade7cb7b3f2328b87458b7c8c9ea438739cac2852a6093d2e55a50c478adaa91456897215725d142569555cd95ba0cf551e432adb670e645cadaa870a16a9436e89f5a841d2d0915764c6ca2d1eaa847aab6d8d92b22cc725d66fe465011598cb544aeb30d30284975acb76d218ead304908a1a2b5455525ac92198b767a5d4175525718239a0c4389b2d89b428dcba88342883508851bdac5698e5089b42d5572751926092118e56442cc67a22c735cb255a2cec11212fd733105cb5a6f3a81a57325be82e4de750695cdf78a5fc42ae4bb595a8588ad1d5729b1729f162564ea1c6ca9d0ea84d7488a4a2e6622e6139132698d0dba63)
(k 6 8 0x88a74c10a19e890afd72ad0a12fc65d18651b225cdb6db392155e56d530228612173751431198856c26ba0db81111b39e431cd988cc42e4cab4c2722dd))))))
(br 144
(br 110
(k 8 13 0x2ab2b4f412bc3d55752196f27b8745a374f17292a7b310a1aa84bc7d450635692e25d5742943555c84f94355888b9246c3af6912aa5d63f315167b71027d729184a3650cbf55c53d099ea4455ef62c4ad45caeea27a32e974fd5c2a2b9988ad9ea44ab8ad45cad074d13e2f91e12f7b95861cc7c309ea1d5a4988f21eee61c794bdecb4c6c24a5dd0d2d233b143083bd85550d172baaa4a111bda441c516b99e89eab4a10913c925c0a4c46d7e46e968f2969f9d84955545ae4c39aa61cc7973bdd3eeb3d9885093eb913e5d573a7cf68abd)
(k 8 14 0x1171f13b42a7ac909dab54d5c8ad1834d92ad4548a2d555e19f45afd72061eca859882fe1c2fabc54b068a30f4f2eb3111947aab4591a0caa8f22d7455570e031d268f91d1582a117b57828519a2ddd162cf930bba0eab7bba80f233d5463bda568715a2655219d5e83155a7955988a14644cd568a8bc3afe7abd0a6a7b19ab92326219e7b554884388715d060ce8321c2f770838ca157a2aa9117e21c838caf45353b48843afd7a27b393d1d4325199ecec296af2851e19d2641af4a594d2f72767048926bf2325f48d5e20d5262cc595e2748d437b2784c67a99023d54c948919abdc45552228b578cd3498942106a13383473da2a62838c8ad284aad3c11d5e50d149e973315faf51616e3a850d6d692e56a2bc43e1c5e94fc3a2c42722444b37b5fd545e9012b3692d660916b9a6c649e89ecc49e973455ec8e56d5))
(br 141
(k 8 13 0x15ba5ab30d05fc25ba86d0c17f19bd86717e872228c9191da5ece0bf2d25ca5e929114d2cf554895580c44a88b4b0367a2c65bb3b0e909fa59d2b5296af9d2c90a4a947619ca2a3d16bf86ce422d7e2d4a2a32dd32837516bf21b4ba08d537488a3e16adde29941ba8cd9d2a336dd58919a597b32288d9d7f6da69e62dadd2125a8b3da57b4ad554b1ba163695ac6677350bd5f85ed2d164f822d7ebd338b1638e92f7751bb092be182c713e63e6da3a5cec86864b55224edb218c675ad646a1f4ad2768fd2ce92fc5897e5e94b9d99c4f919374488bd548a945afef687232af85ad7eb2a5b1c3e0d242dd43767642c24c58bf5ed157325)
(k 8 12 0x27ac9157365926309d091196bf3d64cec52d725f91f2e4afcf592ad1314ac97af892d2c4e95a9564817331afc8cb3c7c5745cafe4fbd8511728745c9457c4e95b6f45859646f72b5fb5414a939e94d554d9a59712bb4928a5c545a5cc6465045554d525233b2c6a5cc452cbfd38a555455533a704ba95233bc894b55d6931ecb3d8f93d05942a1c514b2971114aa7a2859128a216aa594389ed5d077b2b25c68a5ed579ea2e562be43d5c52c44a2d2c296225cafc2b4a534ac252e233d92b74324bd2961a5edaa21a8b192c78f95952cac93ba595f52c3ec90a0e46f6bf0bdbda9657d933d9294b1165eebe2443ea0c60a843ea941f6da989e57b3d091ac94b4f8b6b5c84e76f614a8f93e63e7c5173b7b9ec964739))))
(br 171
(br 132
(br 149
(k 8 11 0x92a7425d159dcf4445aa12f3b9e8832ad5b551598aa4a11e972b412260942954bc567b5f09aa5daa19d92d653a0c9acc5412eb32556c8c9d9825885ccf49ea94888976093b18349ac85c982979ea562a08555ae4a1a721635f9e8632b96ec9568ab18c6baaaa4a5c2e52f6705a52ac14464b592aa4ee4b216acb4aa96e5551f4b897041ade8a87b39430a19dcb421f2b45ac9594ec4a54217d5627cab5cd16422b44389f132b721f5e8314a47d2a47d721c49950a5e7add)
(br 143
(k 7 12 0x15c2b95b2512add17725257a1a8305048d63255044ba47493260a10592d752d6a85296f416e9dc648c992856b260a2449eb2423ce62388b21cb691ab5bac71550a1172ad90b76821631275539acad3b767a1bab1a0cb2a7aa0b2421d8e1fcbaa928713ab65b67)
(br 161
(k 8 12 0x1430512e828c727a82e3f172d2aa15ac98285cab5aa4ec62d5abad54215722e55b716ec840976aae65a9e8ab12705568b3ab452c975b905d0a7dbb290739697f142470aab265a7745891142d714a5c95a48702172c94ba2c829aa06d82a86ba35cc9969df1e3758e12a50c144154256b24b91164897f6049648490a8572dd4fc8c414ae2e50e2c4294d5829935d1624b84a94ab164cb4ee23c9135c56b02414ab6b8b94ba2cae8d7968b13560a0c8d7d4ab1649df1e25aa505cac54a56b24b4a7a90b758e1ba811ba6c84ab24dd26ae29115a6ec853f25)
(k 8 11 0x1bb291675680eedd4bd9c4bb1d923753f2d1ba09f49d56422aa4ba7c27efe242ddaad9e5b4b18e2aa47a7d560c9b0d7c416f64f89f43aaefe1ba0b123a3d935f30aab0b247a5f161af6515520ad79ae5c828dd1ba5dc89137f06e9937fbc9af17288a0c21e764466b7faa95f2acbfa7b056bdec4851130281aa9ae2e456b245568addcb8b0a22c9156206f2206aaddbfa7e962c4568b196d2435d71acd14ac8912c4d582ce4479ae5e4c092f5545882d5482b5cee4449adfcbf97fc095543a2ef61af9b273810b9569456ee5cb0a22554d7cd86ea07037f4fd2e4725))))
(br 150
(br 157
(br 149
(k 7 11 0x254b116858a545a9628f31a5c2c7221dc6bb06be23c204be47a1c21c7ec8b5d5610e47d64478cc5d452d7dae1e4479676ba5487058791ae47a542fac45697d590c579590eed390ebe27ab3aeba731e2a2bccf57559f4e534b99f0d7c78bc97f3fc32229e8d7ba975b3e9d576310e23c9eab27718b5e6b3afaf8871021d54a950b4203954acd402549a3ba3d935f5aac49083c9dd422c4a523b752e73)
(k 8 12 0x50a1c5675f5f24a57e86972e223e026b83552ed71434b8b557d1ec914a2bec95a9bb013be3c172b56483234bccdfc566be35d2f8b9284396c57caff0daf8b2be646977f9e843e1c27a73648a56ba5c5a8d73267b5fa1b1c3767a564a0a033daf8dd5589727aab1ae2bd587925ce6021e667bab0861e632b1aac17b1924b91cc9194f6534bbf81f67a431ae4789aa1ec6abad89712e7325363a1a7c0569f465564652e0c980a5ce62e4dd24227e233d0976b99227cc95a8b9325bb19ba95511e1895feda80cd6534314a648dd88cf4db67))
(br 172
(k 8 13 0x1416ea7c23f3abcdccb89af35d835e6fe4e46473218f529f46ac31c775af0f1e8fbc8b7b424d6bdfe4b4b04be0cae15c5260ab73b8d7292414ae4156ec9047b59052b96e3750ead6385bd24438a52ae92ad13d1dec683b3c7c908d507f3cb750e62cbfa2c524f26454b635596d514558c6056a1e3e6a5916be6f3e18ed749b888fb54dd16e43e6c5adbbaf2d65ad255273697116b1aae9a465391833d182b8d24466a26649f9e86a943711aec1a4a143e942dd16aba8dd535393641cceeb592ac6bf2b)
(br 162
(k 8 12 0x2c416bd78fd3e324cdc04d7123bc919406cb8f2921f90194a7eb61214fdad652224196ba4c64c786dcda923367721c67d87df929cda7d8f41c06cf4b2421725d4ee4d4933a87759c96b50a538aeadd8092505a9debf55294163052ac4e22c45e3cae1015a9debe8f648a4a6a3778fa5b54588713058e55af4256e2caa029ec15ae555051bb3d18538dc46e94942d449a9ba0b95add525a5c049a8bd2e2dd94c853f4309780982246bd2acb721d6213e5890e970b74d50e8358ece1bb2317a0a11fdadba8b0b94185bad56229a27d7b6b6e9ce422f46ed967b2b)
(k 8 12 0x2ce09760d7e7a48d5f10e4b857ab0a15e9cd629acac07749e9c8763975484b5cf6571f25602ea96bf3d4858e049a1d7a52ca4ddb56c99054bd7d6248456ca4caa0a097cdefe526d052b660b499ad0c9a96eb588ca0c5edaf4e4f4498fca4a1ca1d7d8e0da484f305364b9242bd4fd2cc7a822c4c7cf6be0aa254d257cfad69e463e4aa5be882dc482cd426a87558dd35c9f4bd9e5220a77082cd6e63758b324d74bb1c2b443a0e53678f84bdacb5d34af9565253547d2e5ae9a0b943aac6e96a9758dd40dd88d569b67169429a74b8bdb5843182306f2a8a1443b5eb10ddd0afa67d921d54a97afcf65763))))
(br 138
(k 8 14 0x64d053514ac696a4844ba74c6d055527b5f64c945b64235cc99285b2aeb60bd9496eff192b20ef05a28aea829cd664b2305ed44b62f6c64d42ab2343d3c82d142f4caab60a9aca516244b70ab47b5c1921cd634ba94a12a8799ae7358cf27702ae33772164a17297095a0a0aab9a94591a2f1e0b5a8949254f25709d29a5c6493b9305b4f32128aa7c14afd66461e5511729d4b9cc9285697b059483660b612fb419ad8c5e8ada48d92f49a2164a2f5728b4f8a11933d15a3056b2163d0c215459089d2764ed2f3d0b95693b9ed549e9e61593a5aead2b25452f3d42d7d923a42f56b5368a9dc8435474b16b5268b5ae4d514562e9ab53e93528a3069a854ed663253ca78bd5b68b2110ab6860c95612869adb53a5fca4a875f10f9556d66472b)
(br 144
(br 110
(k 8 12 0x18e134e74326b0127aa1a8b552b20b37b0834f92e73a2a772b25647c13e73a2caed69488302bd0e0aa2dc50147880cec27c5aa5ce72b2196b404948b3d16d72b0fe3eaf6223952e4e619bdcb4375a2d54ab511019a84056e25e545ada6862525573213f2315594da4e61b44f8da8713e27cfa57d5d0c546aa656033504ba8602246ab3da784bdd4aea5611d3f879d9e48f925a182b4aba1e64ae4ad0620292a0ab0905bed0eea2549490ab912b36ac45c95a2b6ea0ad23a7d2b36a1c2aa834ad564ad4d2e53d568478ac256a15e43cd5506550ea3c9a161d753691d3e57a7864aac588ab2c7425ac1628738ca43255658e870e6d0d24f9568317250c91d544f4ae8f5592b58dd68a8b)
(k 8 12 0x81aa881a0ae4b88835067a22d72c92da3c9828f95d53632554579834b8083b8ad5c8ad3cdd45554b3babc4797214fcb8c7479f6d2c192ad44ec4ad05563cd558c89da4c830d7a0aac1dd26b592af42dcf257a8a574173759dcf44f48ba7d559227b3513d56d0711202404ee496f6b3ad45589aa8b7d26b5d29e3068b3d41b269651440676959352033b4acfb4d0b5cae8a9daf4202d79d864cee8b3d8c8a28a2a2eab8f4652b91b54a185b68695aa9554e64a135b68afaead60252cacd0c1dcb53edb4287755ad74acadaad649395149297715f4b80d749dd3424b59a1ab5aa123b08a2d6c27e476daad0c6bc6453d3b49c957b05))
(k 7 12 0x91a3e5552395cd44f656d514fbfa020e280a7e8651549149a2a7e47050d53b84fb5c6ad65062b5231ae2f53f4b5584aaa4588b115f58b04fa4e9590ef5f9ea94a596252cb12595f9eab5922be58eab910b1af8ada08c157e475907911ec1639434fd2d6a12f3b27cb485ea03854f93b63a749d985458bfceef7ab0c9ac97f1de77992fe26a9fa1d8e0b25)))))
(br 143
(br 141
(br 165
(k 8 12 0x6865aad4e42a5aa245ba2b483122569065b3192d4e517a31063b8aaa728358c6d1bb214585ca1c43a0c48963c79dca0a428bc3a5c9cb1e4e72eb710556ac6484b5d34b583fdac5adc6aa55448e445bad69add9884b91143b741852e3bc16761dcbd12e20cef7115a41d346c97aa6d8e5b673063271e08796e0d05bf843cb5055d70e1ba9c92e6221c5b24c2d5832515a4951952593059d88b1dd250b7ae8ad96a4a790939d97f2b65b05052542534885356a1ec6c7)
(k 8 12 0x18f5590b7448916c7c145fd8ec3848a727720a8bbbd641b246494c1523b73b897458aca5d8f631ba41498a72b1b4787458555bb31b38665bb315b85c843a44486e23b6ecc4090a45bb5598848b2672b398c61c9cdded290a2d2f4f06f3b90e375052aa414b4d573697272488b505b48b74de1d4555ba914b9deee15582aee913cc4d5ba2b60a222dd4170e0b95689d7e87063665921930514a5aa42dd48a5ece15a8716382e1c416c6c3887b3a5d8f3b))
(br 150
(br 165
(k 8 12 0x3783b9926fd1b1e121c0ab4565165fc1ff1a90a2d5a5f5591dd07a343e1c3656b0cba74188297aa517a2d7a741a749b3f8328ffa761c0fcfe90882a94bd6ce3cee5644370e6f33e364df6b0873f8cba71b2328a517e3ca1c3255a6f3ff2c558ab568d98283fdacb5cc57b8f45b5c556ea61cc392c6e8b55c85aae4c1bf97f10f75c3d644597f438792d4dd3f8ddc3d8d5a0febfa4b0517f82a8256706d3d2592414a10a15ea4c142bd4987fac9a15d646870adb88c982893127315ee3c2f4c93f8b9328649fc508d982996dba76bb1c20e426c94d2ea418c75697120d936b988bd536c767)
(k 8 13 0x37a5c5fa2dae3548bcf99114d3a9cc45b5f0e0bf439754b90c41b0e534c3a0d2e73b38a49b229375c79492e255d654dcfb5cb5aa20df6ba6e1c316dd5569b67b1cacbf8b2dcc25ce645daf3e18ead0af512d755c395d554a8a934118f65b785bd5ac716bcf921354b5c16ded713d376ba36e6d0dd2b64375aae1e124ac4b8c99eb1cbe95621cc7b78c7c7828443a52c1b68ab21d7a8b31c55caf3ed70ee63a9a27b0518f8bb5e1ec743))
(br 144
(br 165
(k 7 10 0x20c63d26d70d0a2cc7568c75ac944c498e5c4f52225e1cee6848316e495ae77c78536133113241cf6ced50bdb593b4a85697b31b68772dcc711684b5e4b0515a5ad112635516e63ab45b8c7a5cb7368ad2acaec9d09552d74f19341167a6897b5cc506dd)
(k 8 11 0x3749894d6ee1cb708721842682a6b753d39d9c127415e8aa8f38f17a8b8282f60a8bbb86396c6a9ba829cc828ddbaa2c555bb87ac8d524a56c142b6e20ad63edeaa16ec3d5656dd84d0c7992e56495a5ece59c4e4ad39dcd8e0792b4c9ae975a6b74565ae64c170e494322c94aed2dd16aa686ea9ac792d0459c369dcc764856b1daf05b7cec19295b76d24ec365af358286ba1c3f90e5cc48a5ce76715112f756ecac5dd2e2f45ec15ae8bb78a0e3c0ae953cb54325170512b6e8dd4ac64a5627c79754e49122eee971aa2b49eacf5515588cadba1749382a1f0f4f))
(br 156
(k 8 13 0x2740b5bba5c87d5d54256ab3b12543486e1d2f4b00bf5ead6eec3d567634e2f72f2505b71ad7d384bcb895c3b5696505870d56bb0e0f2b539d0c1779dad6ab63db9dc48eee6b864a47770ab2fe8621da70ab5297bcba5b5e4a61c25eab63043a55b20af7725d922db87a0d3c4a8b6b646ce1d2e17abf3249494bcb6bd2e1a8b1236b84a9bc556c6b79a80e76fc69b3556a94f2c64ed6461d06564c3d3c5af0e365af634ad54a78b6d3d59b7d061b2b058993259d93d0e6b1adc91a1e8616b0d13b64826ed2c15ac9696c7)
(k 8 13 0x15513d2bb241a7a5b5d1663ab40d93bb1f25a582cabfb1cec254dad9aab5467cfe2b33b2c7314894916d574489236bac68624677256c84896343297312d22c365a589562cbf9b6773d64c145b93db3859cc764a576905c9ceaa2b577a8882edebb8729aa88ad222c9aedbe7627ac71226c93d63d444f58e2ab8795da6861879eb1c2441494ba9523773b8438a54ba46ce21c9763cecc38566939761d67aacaec658c33ead438d93bb1f872dc5292e2650e27a91cf991b48b76cd9e96dd)))))
(br 167
(br 141
(br 91
(k 7 11 0x1251bb3106cd0e4b0507f5f89321c6e8dd88e1cb62444f20a2fcbe1bb2139a5c94a729285ab752198a0c989312bd114b93141ddc20e62b4931309391bb3188e1c777b292416864345cd5413f5e1b732dd98d9c52d2320e0a5c9551e49cc15929f)
(k 8 14 0x145a5a0b491bb43126127016e813f8780c860b3b10da585f971145b8a774bc789c6ac5e98e97776ecc4909598295913b40a22dd319593740ed2256c8d16222dd2aa2fcbaa42dd98dec8aa4617b0d126d55f8285224070221a80f05b26124649da60a287234a4444e3316ea2c3661a2470d5080f8c25d82a7f0e4349d8ad138b940931be93188b7480a7705b3a1c48682438c931830696a50fa50b54dd4589f283650dd80cef0e1f4a113bd198c9ca2eee1436d374285aa07631cedbb01434124c56d1ab013744e480cc5aaaf2aa6e955988dd1ba64c16033b20a5ecc61246d4592912331b3d24c227698b5498b74988c99cc3622276b5122a6b544a97f150bf55662222408ec634892164b757297))
(br 144
(br 91
(k 7 10 0x13d0791b329b386e942185b3670d991a7ce74312a6e8950f2dd3698710e49e84af1253760b8f1ba414dd1056bf34db67279053424f5993caa2dd4fd2c3f8dd418dd1bb231aa6ee1ce60a16ed04888d5142dd6c8b557d56f72b)
(br 107
(k 6 10 0x27ac930431911aaae41852a64c142972564852e4ac99e8c91933b5cab450905a68bdced5548c45d2e7a24ca156b542972514b13d0e0a59c8b5fa224c43ecf41054f4f38739a969f4ae46bd)
(k 8 12 0x18f20230e6d296ab6ea7c5f956101a5b04136dda593f87368d389de3f0fab5eeea2703255701b4911126bd1826d2d68898e97770bac8d4b459051254d676376226051145d2ef62877341411eddb9dbc21ae650e0a2029590c406865bb7eac1111e75edd95dec405269aa234bb38aac44b8c8c50e8227d2b91c544ac5ed2d7ed5048af480da45e985264c6470508b15ba14985ccc45c8af43ac82e53d4fdc52b918aacae22ddc3a1c173233ea9a0a164e1e7a828af1727d5745cd356a1f5115344a942041b25174bc18c98a96718d233d6a8b122c3186348895c46cf511722ab2b88967cf9112d2b3ceef7751558889127ac94067659c9f3434b1428ba18c92ab1195e1dba97)))
(br 138
(k 8 12 0x287232aa82dec2b44f57a5ca7e4615e814452395e1c5af3e49516172a124ad9a18d9222c909564a475995891a2c5564b7bbb81759ea86c94fc8c0c25cd7c6c973555fcaf0e97039a5d3e057ab13dc39ce460d95fd5439c8e56b7013b695055f6484eabeaaddd7f7b928b9142a0cd4305416497f25a18d92c221af44897a6cd7c4349db49493cc85afb26564f4ac85c9ce861ccb90e6bd9ea7d2b0ab2b97513d369726c887ab2b28283caf67a734f8a4dd42eb4921eac0feb27395e7e46d7)
(k 8 12 0xa58685dd077b6ad2c6c8d94053e122d5c3480882dfc27efe2f746834061b81a58101c3b5d4b0517bbbcd6772917a5dcbbeddb21b3634f8b4dec5555f5fc09321c77ab4eda6f6d79d86b82f57e4f52f7731dec1b2bdafc97bb82f6bf4932a2acda5a50ed96ba2c12c94e9d6e276c913a55af45297a6053a0fec6d96ba7e972524a86835d7f0d04b0bdcfda46cb25af25af8a121ad92226c8d52f5256b9112229db570ebf15e185b23656eb5aa8b716e364bd6bc945eab274c36832b))))
(br 107
(br 150
(br 145
(k 7 10 0x434a2cc4a1cf4a188aedeb2287459ee4ccc9455e931d1d2c4c4a1b6a2a45572455b24f498b1a42c14988a1dc68b4b5ea7c56e62a185c686b956e7a52416f173d24aa191516225d836d9eeac2857a0a19edb55a73cf9a314214ba34b96c3f860e8d1e4ba5b1c5b4e631b6d1fe7a2b73d05f8fe73490accf42f57e92d2487ab07f9e82147e95ac9cf3f2b)
(br 149
(k 6 9 0x1164b272b390d496b22db391637559c589833d36da427a10d2aa51514a94ab94b8ad50cbd5f89d17ea505295b3d60e7d927f0b1528a1159d5984a0aceac9dc5064a86da52ad9)
(k 8 13 0x2b7252b6262addd4878708aa5cb38d54552e5b22a43c3eac63efe41559d18366b2455926b4f8416dba30877f63d8c1920c74d96c73b6e7f564f43267a3260a9fb189f10e4fa844fb2466460c570e8bad83914a342c293dc7a964b6d20b411aa6cb02364b9a093d60c552e5142c64ac380ff8fb1f5cdf7d24a4153e27a82a2c6ca7f4251515c7a942638f6dedaa08c127b418ab272743094a94fe17b4368c94d9e8a12e2ea95b24a42db9f2dac2e4faf4310d3f9256cdfc5e9a75964b8f04c5b2a2ebcca57443b06da0ae4c59325dac98a957ba34585e850e036d2e4a8af73e7f050daca55ed144954a2ad7ad94f98f2e56720a3590e4ddfc5056d64d6c1e492b660a4654207f6d50593af029b24b94e860cf4b952a5d8f4b)))
(k 8 14 0x2864648c50d63256cc1450c1dd232317f2ba4b544353da596b17b99a1825db35d1ab5f60a2b49d64d24529a31837b6c8794145a5165f90982df4489d2c9a4d2c52c576d2c5aff7b528ad276b21827d2b434a75933b92925095868435ac10cfea55e85e9b44a95b25c76916aafc9e8773664a2b29586b2656364489b3052563b8774ad42d50a18654e97ba8cc60a6e4244b14e9839f9284acc74790eb11827d9eaf6473906c97a58e9305948c7877a4b0291192c12c741929292ead597f1029d306f625c64a7c649dec7259d8d53a4364b6ceca4d652a7482152f632f73b9eb242f5b217a8b3649150afe564ac0c1a4d664b4519fa48bf5652a5245edee4b3917a95b3e5641ce579fd58c717539a7f2743182ce860d157a0c750923ab5449598ec1a4cf64715))
(br 99
(br 165
(k 8 14 0x415012924c60b23044af6863661b250b392e625f52343923868c78bda4a3c2b5ba8703b91629d8e862935b989e64a272bfd8c2930d9cd14bcacf3b82c6c478b6d8ceead8d7d8efe50d5b14286ab77fc3898a7c306da15a8b27eb65d5399892c569421429f5e8a125d833d097588d6b91314fa7a5b52556caecc4968f05b543d7d8e0249531072ad8fcb1d0d92770ad4389d98c534f941ad98563c9297186d675f7fe3864c64be86bb5852dd57d06b4fdae023028696da1dd4c164d14a08c90de415929fb889f80cc6cf2d)
(k 8 12 0x9f1fcb4be896a86b28708f96ac4366b24a44e9815261b39a2c144b6fa4946ea1eb232464823a2c975c87516ac93bcb5622f44f8357674fa5f0e1363f98fbf8771bb6d4b8c5dc58fd7f1ec72d9ed0c5884fcb4b12621fc96d6e4b055292d25c6e92d52cf421296c954b05c788ca0b1b1a515a87a088ddfc774889cd049ca478f250ad43a0b15ac85a477dbc944965a61d258acf40632d5232547ac44c6da213251ba5fe4b1b48a2b0564cec1dcb99890902f4ee84ede862f68b759280a89f72a5bceebd9ccc432f95236775087d0fab7e5cc9a7d1f458283cdc49697b5ece43744bc3d167a2739712d20aa123e7c1933d4e65a416928f22a0a148e7c97239393246ea44efb722a1e41853d5095b052390525add47a7eb323))
(br 75
(br 179
(k 7 10 0x50c5a5bb2b0bec0464e8a2db4586b26865ac6f0778696d17198c34fec91924f4b94f97d3245296a5b3bc069650c6ccc46ee873b0d5a6a779f2ea2d23197d39d0d4dc3eae572d2caa49455942468a172343bb3bd1697499885c8ef450c1b268b439690117280cb46e8a2c071e650dd13f8f566036d20a0ba7331e77192636ea46771b)
(br 203
(k 7 12 0x36915214292619ca868a494616ca2c2862a2d545298d9116a123a7c4165229b0946e4a24b5d2926cc3672770d99884c4ef639285a64a287635145a963a2cc4ef8f8d8a490d3bc96734b20a868a1b69395162a5b4dbc34ee41539143acc553f2324a58c6cd65498a8b11426cd645262a86984294b58a8956a8e9869de732b)
(k 8 12 0x2857f3b0592f6c99d9a34798c0da5fe8e460d992b244e5b25c89c96ed3b7a1a2c326861923e91546e1b43db93922ac910598b2723d19dc50e0a8a92b02854ad9b6d0e5a25ab7a024b5bb43ca86aabd3b0ff2d9e93b296c5a872d5c818e5a464639de8c0956496d174327a86a126ac57d8d3b8a809a2b3193121eae5b2b5f88caf2989314e6760a1a2cf4b8a733191e8c5767648db228a5cadac910564c065a2769694c969b21b32346f763b4f923364576373b13e504b91b2a2db59221aa53642ead6032dc7d0c37448cf6c62c4e62c6bf5d458ed258d233d1d969262d945cacef87)))
(br 67
(k 8 13 0x86aab3950ca1d2ca1c25310bf8a92d6ececa188db7676a5ddc43498a76dd8dd9ca184c746b6cb6965945f8ff2d959312734352eee29695cb4968ad98c6ece0d59cacf2b50c37652928d54356796d2d024b43bcc49c9314b53e4052db3d0c21aa1acf2d1aa514ef318da4b4b05eafcfe4887fb3cacbb7d1552b49f1755fe1b4b96845b5486a62d917f21cec27719bf999adcb6362572d06cc167613f5b96c6ece2f72508b92d0c9c9396cc6eef5927a2b539458bd2e4af4fa565144fb646c9455e91f2e374a1aa239346a1a7c0f3315ece49ecacee25b4325b59bf86e8d5af6721436c91520c1ca468b55082cc57b39db9dc9cafe0ae91286ad2622f64b39dba2eef23)
(k 8 13 0x41662d53741cdbb2b0c9baa560f29f3982d68a86b27264ec5d6fa16b4916baf10ed7711b25ac043568a6641fdb56a16b7586b26972d052afcb594b05a29495545496d5d56b015665a4042fe022feaad91ba4d9d20969120c2a496529fd7f459888cc14c7d152d1016e90e771b24a292914962a3376316392ede72374067052fc8297f639490592a941154dd8e4ac99d8365932514992ce567a58a2882ac66309038af60a2d64a1623ccc70f391254168a376123472561e73b79193956417d80d1491ce6b64150d246bda1edc14b05a296536662404dd9dd9e3777)))))))))))
(k 0 0 0x0))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x2000008000200000000000000000000000, 0xa8ac02822a2000000000000000000000000) :=
  (br 119
(br 82
(br 95
(br 99
(k 6 11 0x2d4136935a92d8e8933162212b4b51151926c584a648e8a38893328e4203da658aa384aa4214c64ccf64253b2d526b11028089dc745845bf232b98cb4d25dd3b3b93109b9898c64e6286a8e22b9)
(k 8 14 0x21293126b13a4a99e64188351a04518ae2c5269d143299e651ae4544af9092f4c42a68679c867f0d07b23431a74d22a437d244da743da050a3cd43670be53f561738b13a42aacde05588ec69d89c5597cfe04b52ab95197c172a38894242d3d3b3d8214a11433ce77793f8f641a0410a9b31829a6cde9d1d2a4942316419ed5e88c34ce29e5791153ca6316436e6c114e667b242444435528529821583631114c8c14297c445733b319fc4b58212154982851215eee711a792d21a8514f52ee7112fa0caf4707f6089294596b048e88d26e5ab9a98b930416b2d809151364fd679dcb57225a9926d8353084cec609732d3495f63318b526426e225146d4295ec1419e6a7))
(br 110
(br 108
(k 8 13 0x98a5458e632f25e5052a2ac55adc5583b9bebec751cac9894d0c7b0941baa544c4206aa988d6c24c69aa395cb4063a543ea8eab09039ced594a9472d958a69dc4d9075d106bd1092a93fae94b96a5663110c71773b81dcde511366363d7c56aad4659c16a8131d7c56ced6274c744c58e21463883cc9544195f33d16c609d9bc83a4a06ea54c519313cb1caf8cf45a88c75141f439a6d8e790774086198a8e5a2c4e98dc94284679d97b53dae234bba8c50c63afa76799945cd6e54474a2eae73a285356b3150c506860aed7106b7b9d3e360ad26c675f25b4b0fa6f03da56662be8ba1b4e4705191ebe1f4de73638499466108e5b9116ba0c53ca30e6612f87b20447061a19cd8e950de4689330a855721)
(k 8 13 0x2a4164869e54224c436ee7754c8418ca3a282224953a463628d730908dcbd2d3c9227484f6629112a51caca793d3c92b1b84af40ee9ede4f20a67925521ac86311d629bc4a839a557a49aac958af839a56df2b88943286739d91e121268ec3438af62541dcbd95a8ecb0954839c444b47798898822e7a4d8c6c66325a73889e4a35cb1c92a3627572041cbcf2b54b62260c3ca4c4ee36b10a49655629a3a9e636a118e127a9524968b69a1373324e762149355aa642d7))
(br 130
(k 7 10 0xa12b582a48a4a6cbdd8663152026084db066231d530e68081a70b6998b065b252c221aaf3290d4d8a1ced5a262a19cc41a86ab43542302a4c358a5052f2037307baae769328a2d557436b83161298a8c9dccc27773629015aa4d8f21)
(br 150
(k 8 13 0x930732b9268b0e61ae831ccae498cca283cb1d726c9820e2b9364a3b06be63093199212c3434f4458e65724ebe27b33a583b90c6c86f52c47c8895b294ca198a730d87903ce1622b92225cb6433b04c73b13626c20d32d7808389e43fb5c3c946d95cad44f82bb05161b5212425cb5cd93b87f1739d9ec3796e9b999211b31b4986ba6c17ad73b95c6ca05060da95242790da326a6d164226cf2c12924ad2a5265e46c1d64a24b95a6d1642d939a844ec7353842a62a73c850c570cab790a8418e56578b0a573b257472ba55b2088a4b3b0f24ad33316ca558e20c50b642e5b2202835a9e415d26365062e454cf6d92383db66ca953ddaeab)
(br 90
(k 7 10 0x10d4048089354a6c237113cae4485421dd72d911598850c6e02136a998c9884c4f31b97a0e2214c55a0c4cca626cc62706f3f8a6124489c48531890ccc4362280cbd07af09b429010b1cbe36a14190e82277010864355199886d446c8f31b41c8696d7)
(k 8 13 0x8f5f2b91b37a2d3307b95ebe3dcde7308b1bc8655cf7398d757c6b9ee6f4987729c485b2d7a68b46c9824a962436422dc6b8ae33126399bd4b9d873086398909ee7335d065722a8d84d93ce63dd066f073a2a3693af944909724243ca1321628b92b4656089322a929e4494f6950a1b5cb9d164b216c9d446cf23dc989e582122c584af4a794f848530f21b2afd0e9f318d80415ba0d420bfa86ee834ed4ec114f98b6642364988509af013669e793a46b851e8b7315f4360830946ad254428c2a16cc864a083b9884a3686a12424c68e20d6e15939a8485539e44ad42f72422854b26295142a1c84a195a18cb95196350c90abd2a47a382c9e420e42a15bb644249f9251ee765852b98b652a0feb289528ce6143909848e255212cb655ac7041b669e8a9650d941d3d154a9ee2da41dcc185b34390b5e82ab))))))
(br 152
(br 107
(br 161
(k 7 11 0x12108b21892a42d941aac46e128a820e3709173155596b41059ec295a55b2256955c8952e436a656a2ad6117a254cab0d2cb7a36b094e95c85432d1622c4ca9eac3052429786ca5505b28b19e8b79872428ae7ebeab958950908ce2badd42830ce284ae930ab398a109555b65060ff8749dde9edd)
(k 8 13 0x1bd6b0dd638dda2d7cd19655be5b3b0b525eb74d84acb44b5335f4f4afcbe56036a64675f036a6d326f0b914f46139b7d653d95aacc657d674e40591458a9b75e9b37cbd261333d12a82a7a2d49eaf42fa649eb3d1c09555b664a1570129e4ab663655421ad5058cd2c14243a785ea37091bb11d7cbd076304f70f2b52d6a8283767b2b8485ea0d4f296424a5b6506ab16fa08c5a596752cdab50b11374bb7b76362641425ab65365be56132b59e85a8992d5b283a59e45bc266bf3d958a1055c6ece2ae96d941a550596d4c17a3a86d32d55153c80ee834ad2a264d990cb49096319508afac4bd1b25e88f0de9b4c84ea6d626d0de2c4d79629baf886c8696515a848542b7047a85b293167378b7a58d923c93afac5bb33))
(br 99
(br 77
(k 7 11 0x1330d22cf4957e9651d7e23b471bb5fa99af2be5fb7666630d95192f12f279446d0d95f842b24b5288d92d4db931b26488559c1c5b3475f97cc6991463645328e96b70bbd9c324631f98fb3ccc266ce0c4793fac72f5f827b644e499279224942157f651cdbac91ba099d460251079279b53264ad6be93)
(k 8 13 0x63a1b64115afce57eb104ace4a22c4b2a72bf9d85b24c39a15562fc731435fa4d32c913a628c5082a8cbe95c38b104aac60a2559251376be12a95d8c95d0d7e0bfdaa646c9324712612b2a8c5477b071648bf0a23da4c36716a34cd945e88c92b052fd6212a9d64ce4fa23c649460ae48716afb2556950c5c157a6284157aa71b23da55929939c24414dd519434fce6314366ce8f18b8737858c1429c8ec92565860a29c95648519bca72563251063519920eea349b76be29ca30b52c6223142fa557a53a58a705e97d463249eaf4e69555a449ca6a2557e1433181b4b72d44546bf4c89cc749c9395f9338c83bd7e133b13a5f8992667b4acb592b9))
(br 163
(br 91
(k 7 11 0x60a6c912c6a99ccb791913369416670d1362449b64c90d0c8c89b82cce1b9b15e20d36083a78a3c5d8c3267a74d4ce61cca31424d9bd3a50c247169ca8e1b871369089b4e8af1336ca6e1b4b12d4a8649827d84888b049d8835ea541478b3989522a4d41a852204713e86730da832555eab)
(br 35
(k 8 15 0x2c49ea6657d2d4f6862fcaba9b24121b0e6c9dac75f47943514a34e8a12c69f2328f28a518c953a7468d8bb196fa18c929ea274aacfa414414e960aac82af482a42c939c245bd874f68654e56324a136490a0ab38dd51904398dd51cac2fa6719c5852c47a362c8ad0c6c99466e862ac88d2f46534f42c2324d911aac6cc37461b2a3c5c66c657c9d286ab9d87f0ab4f9ec2f50620ca3c382aa0c6ca549090636546a15597e9e9107f0bfa98d99994e9e4cc9692d30b1532a33630ab11a9e4ce7653d189c8bf96c74b0a9e1b3635fc568659c9996751c6412a995183da64c6bfc5ae409f13dfe6613c255574b4ccf3d19332ff16082414aca56c6ab41825ad9c3aac325614f48224282dbc90aac6ce1ccbbb00e4daab1bb23bc31b290ead564345afe86af)
(br 83
(k 7 10 0x14b296c10c618cfe4acf64b4256127b628a1aa641afca9c15829913b5c92d17e7d25a88ae44ed11ac882cee869160aaca7a568c832d4c60d14fa20ac1398195830557af44745fae42af473d31896cf5060bfb189c90e4e862972527292a572da99e6c9)
(k 8 14 0x276b11929914220d1e284951bb454e88123ca19424468a9d3e8a12875f20ce70929623cb6414c9418835fabc3983c9bd5f5a8a16085fa5ad921ac14c86c9f41bc4e4b53495e635fa74afa3d624ccafd04e964a6c2ad9211e9d27c325454e9430bd64d44e9559f44146ca55562989523290a5ea1419ce1229e20ac1b1a0c36482af42f98a99418951b3772de2f511a99e65f12b24343105a9a0d427355eec2f6c62c343cdcbc2c653d182553d12b192f89c97f2f6341d2d222e2afa8464863266799ed7e992969f31614c29a7a73a99e64552da1aad723cc47e8c1e6995fe2c5589ecb490dbf765fd0d5e57))))
(br 91
(k 8 14 0xe26d4c896a5556c912a1dd4249899418dd3253a05e905ba9ea32831929d09316524a4283649213a582ab3e8609f4265920b0d0e0a4160a9c4292141532c50bbd0e42051af5076397a84e7090ee1ccda504c9415822ac9982faad06bd0a73b4a855d04979471924282926175052ca9541b241060a296bd41506c15085ec2488ad42f7020de4f256ca9db2490c158a91090a0a6553c06d55d2d2141b64077bbd0e4250d7f286770dabf8ef3f82b25420930f28348b2439882a967741a858aaf05c5424ce322a333a58b61a1f4a12d441c6cb89330d3285194f90a5ea10f290a5eb53992d0831f8739d9e6dd26697c158261c14cf3b39bc82a369989512a990f24adc6a68311b11b3aae3534183293b6799d2d929b)
(br 83
(k 8 14 0x45891419a3c988357825b25a9b25374b1e654cf74f4bc15f5fa985e67a62c9ed4e735fb1cfc20d2b3d87b4f8a1abe7e1cc9f0c92f4c61114b6575320a1d67b433989c26e9658cafa1e4c25831d0d5f3faf813f43c0a851129e16ce6bd97e1c02596e8654d06c18281fc7b51ae57e2e42432d414e614ba790539a844168629ced224b572c155832b04828a16ec257a1375f08f1e4bf5c9234315fa988292f2e90d57cae5b121cfaae86730912893f5588dc2491122aba1891122ab1eea6833cd93770a16093246d195e8a198c8364896b24a9a8a3cc3da0e37093e855b0441a843cc63649573b4891528428eee28c63b1cb425ac929829c6e873b5c831b049f031d4cf39d816cc75396b253767)
(k 8 11 0x1bd4679b7479afc25ed95a884a844d897a6cde41b65ba2c4508b14093b095fa4c49446d156ec44d948851b7612bd090d16be9f8b0d7cbf9d89dc74a5c96a6799214741235f8e857dbce915e91909445be42b4a5a4844e95f0da597e86c910a3656257d3e284315424909550a044fa322873bafa3c4aa8a9d13a419e6a98a9c551ba19f61213ab1132296851430d23d3ec10f354c83021a4ccb5f8d919868236b549d7d1ed911e4e88fa09d2484498be74c6c49849d7c4f3332b253767))))))
(br 110
(br 107
(br 144
(k 8 12 0x1d506b510686aa441909b9841a674f50e36a10ada096d27a88d5e561b250d2c50896aa4a1a585d682a92868f7341811e2be7345ab4c2d911e13d2ea3ca653d06a915a10722a790615b7f1164a984e6a1a1aac0ca29ad51e23c37c6e66b12be31d0d25a53e13a929f8db98c72acc2a929e974bd9492e96fa7dce762bed91422a4b1ba9e41898e86d44508c754cb666364a10adb78a9a2855cc345de9742adb2212ad509cc156b795c6721d3e8693)
(k 8 13 0xa49e42f6661252d6e224ea3333caa4275265242d6d2a8cecbd09b9d97a3311b4d98ca7a4e66b10a9cec41cbd6a0b1a4cac2e71b2e69f2f8a8b996c448ca4a968a123493ac87b16e9b141a28f2939784bd334d6b2a0c542ae572d4a9254ad2f15f40a4c55d0c2d65e14f29c96a62ae871b11b0a6a7a053657c6f478b9abe8123d273358b645493d2ce9ed0d4b9688d0e65b836686735585598c558ab156d9a09ceea95031a46bf3d958b198c4d9cc52542830f628ab08eea141af44e85ce362f68aa139adc4892a4e8b2d0e8a274a963a4e5f09))
(br 132
(br 149
(k 7 10 0x13f0b198e760c67d4d83193f5f242ab39e9c4d8a30a3afcf42f4b72f39e1c142a35589dc844e93dc392128d573f05ea854690d3c58cbda2cbce6b71895d44ae749e8d92eac94ad54c539855d7c58e7e7d09139b154613b97abf9112a5193bdbd94378bd3655673a1b1c31555157594f6a6175c3aacbe9598ab0ea9d3c2756e9b5185fdbcc8a9f151464b45bd17739de4e8747)
(k 8 14 0x2cf3d1226c855a4d8e952c2126488a9d44b6c9ba9610c74324d7e2e4244a0891b0a152ac90939d93b4793b62aa67b1d27e0e6939d83988362f073f2de5cd273ba4828b3f41e0c515426285b9271b9ddce9e28e8f1276709348b167a53c2ff22a7cec4f8b74f49de552a828c8cec2a6bf1da29a424e7691236b7850aacb9adeee324d9639ce87212c60e6c5e0c2ff4f639f97fa58c12a5119e863acf4d161b3d2cb18e73f29b478c8b0a8cbf1461c41f6ca815fc7431d2aa29732fcfa0a7afac37739c86872d236b391b62818c5cd273ba2c869213aa2a0c50521a2817a83508fa20cb749e34486bb9b8ddcc538835bd8e9e12239b1c31e4248d9c9098b09b63a4cc590783167a6d8ea27d8c858c4663420a5543612ca596c74505d336736389db246396e61a2c86872f))
(k 8 13 0x53d252ce63c641b4e60fa63082af9cd92283252af1949cb42856e18f7755c11bafada8f63dcd2679c844653a4784989ece1bcee2aa55726c96397352d6f3303193e55c85923cc2d92142aad522acc92364087747b6562242c70f2484774996e24cb756874a7d5220457e9f1b0ee8f58b6418f33b3836521319f48faf85d6a253e427d24258a3e76c94d8e92ae9da3255c46ec33b90b24588ae1cd5f1366f27f773bb646484da4c6491ebe2b4a3378ad1f488a5556c748c7413ed9999632766ccce321473f09f6ccce3a116ab13db1a7e5a13b2d53c6350cf313b4693f332224ce5e2a49f324f274d5cae0f20eb2d4f8289bd62d928a1ce5ac90e626ad958993773b88a98c96a7c489d212d9da2d7eab28a96b254e4442fd5a21a634db64969364eb258eb9)))
(br 96
(br 132
(k 7 11 0xa1cbd2d11f210b0d0c96d262a53c509ccf32df4390858686a4c552125b2b3392d161b49e6a1c852b23d1c3997a1946293f21968e92b5214f60a2e57e2434b414b9121a58b1a0e5a7d24274850e7f219684b62b43829cd561d4829cc5943d514ca484eb3d0514cb213ec0592a71921cc9e9d27d55827ac93e9cc9d4d98a10590d0c20d3c25b4953ce69b4ad42b7)
(k 8 15 0x24b332436702426916cc67d64a9c82bdc468dea5a3607d299bd3a0c93e827d154373092a865a2347d64a0a6f39adc2373d0bfbfb17254d82ae9246e7b21055d1cc62dcf739c96e613d39cb44795a5fce451d7e478b755c851ba185bc6c9f8bbced4728e83b99e6234469ee654f4bf52c86a0256c1687210c524301a1855e875fa4850e427d9ecb428e8d20ee62af2da197350cb9a874b0a39cee655e872d209622adee10d32d1d7f25a28f727c4d87332adc3dd0a1ccca1ee83a5aac49521a094ebf14586850ca4dcd42730fa868ab50a0e4229c2089b3c9cc1e56e8392b269eaf2221d62a468889ef1b4ac7bd2d562831511ca75f92f4f4a48c59e88f470b4ced7e08b9d98c7355a9e5ab9))
(br 138
(br 107
(k 8 15 0x958b997c445652a5889b97b644d52120d63a389aae686364b91362e52a435a92f5cc156c1ab2431ee9e8324d33121398b9565092f897b652121d0d43410acaaa2864a956c95f095b1a86ab5ccb448542292a10ada2ac309a1c149790515a1bd363dcbc97897a8612bd2aea7921414f7a3aac6c81c47b50cbd7a83b98434df6718f5f1615089d31d63734989689b58a0a494b97bd1c2ad627bcac5e857498b9af831dcc6bc6ca34e69b24cde16aa141cbec62dcbd484435b25c9e418cde2f418e5ce551a63b985b672a7df4b9959ab94361afac66719)
(k 8 12 0x2329558834ac4bd56c24999092565a2556ab90ab95c775c84a93eb912a4255a1679ad1d72ab12246cabaca8a1d4ab535722872f84a868212b11585491471d22231ec21114aa35720a3256c343525430996858adc7490d90d1c2c4a22c4fab9146a391b9a8a30c751ac65646c8d172a197c2632d90d95555a18e156a1a2ab455877a298eb1849094d8d92c4a71322ac996c83d99d63475788b286799dcc7099c648898f833a8430a1ddcee530ee0daaf4454e63afa344a919163a0cd4b1cb48e22d4eab0a1999514465a111319fc799ecae10236a8c8898d4e2051163a6572bf))
(br 159
(br 47
(k 8 14 0x15a2c455962ad6cc644ed2ac907636549418bbaa4d91b2c9aa9010a95fb165a162c2aaabf0bf9d8c955f14649ce327d17e5e83cd432147592090a5b43dd95eae62c83346c595c998ab41b1647a3841a849694390b2424291648a19072150b156eaf12ab18b1c660a2f4ad5592d15eab306b1935a7c65b224cbd4b505628ab405190c1aaf169594b18eaba188d92290d952d365069516e28761908731ee53f06b1a0e5620cb1a4e32a128a908b78db1592162499024e9dc466c679d1ca189951b1d7f0909cb1e3231c476ee775f807b96a8d8ebf4c90918b519e6d915d562ac2568bb186fa198c477162aec61dd694b686733cd92b9)
(k 8 12 0x4ed2a62b244ac642926cb26aa4ad49968d913b4ab24a7afe327d050a8f165dcb7a78f752c79afe76050aad6f4f1573b488530c751e2c20c77bb8ab5bd3ca99e73b3e87bb1495e1c64aace709276156a314623c58475335fa346caaca64ce56b9266c585f8bf1424fc19dc648648ff06a70ceb741abc276956486cc646c93953d62bf16290890a9c909651ce5a9580b24fa192559410abbb883a1d2e422dd338cd3c8d8c515fa1b2643451b22433d27a90a9c329212c4fabf64c755e1b31913abf058453c04c72d5fa649689986fab95c3a9ddb21435398c4a9cd8e0ee104ea530a75798d7e8d14e053aca8e576caac5793b28e53abcc64bc9c90196a54a0bdce679b25726d))
(k 8 14 0x4445ab643658ebf05ba84a3a32ab6c84e957475f831642a10b7cac6429e42bfa7858afe8aaf1398c9195f91111996afd3212d88ad45aa9ed94f853cb49692da3b6556b924a90850e372104a9736346e23555a85cc442565690a02ab12baca024ae2216ec5099c96b2d990a865a4b458c860a60c484862f6764b420d6b21acdcc588839785a9e65a2c595162b99cd8e32d703bb64ab2fe4a18a4668f739d890a851928ebfa786ca84969472baac2ac999c89da665abf5c839dcd0512aab058a5451ae4b3839dce8ea18cb642c64218e25f8b5ca542c94e7d8cafe124bc0ab50aef6fa5a5f83172828d912d909b25ca64bd5084ab642572d4aae5564b4b7c640deb1829194b5432f4984451950af4a3a96d941dcc52e5a46d2b24b4b0654ad2a7bcb55682d4dae7b)))))))
(br 125
(br 96
(br 114
(k 8 13 0x49c91ab43544d9bcab95a52136932f45a69255d3653a267a15f452058a55c95abc2147e22485a3d25731d0da2c6a1cad2316c4d9566dab847ab42874539a9d7a2c72b20ca293f4306f95c8d5e040d0e529b0719fab52719049d254b2965bbd891a860df2b27ee6af0ad676522b632bd15f8c89b46d268a11f23126632876706fbe846d641bd1a1187b7dce81edf4cb2babc94c4850cde9bb98ab27e8f0a0ae6568cd942aee749428ad10aa75e8ab9bc5656b9584da7e862ef43a99cc55a0c238d73988d4191f235788946411b454a6869b232bfa4a5e919b6ab52721)
(br 94
(k 8 12 0x12520e4e24ab14789349c41974cead1470f229643430a65695c3291221b2d4854a5698d1614c5ee460cb21a992d1e266a992145a949183ca24be21b3d4854a63418868a2830573185290507211254783ea1a5752854c8386d2c44c855e7915347ac526d706320d1221a84925162d2891459ec24125161948942c3451d45a194935cab9193e5e18c14b0d9f88999924ab842c367e27e665b3c9d23a412d1247cf45767b29131968ad86a14434756486510d329e503650a98ad94a2e7a2627986a941cf161e61a2127314352eef570e71fa9c942948ca14e223c41a2d5a2ac8c9939d15f2d92d1223c9194a8b214409124f04267aad15264c351618d125d32d1642a7)
(br 134
(br 147
(k 7 13 0x149247450de5c97e1b47b69091afc8d2b5564fb645c97e2468b20a815685388348a049f62845c8c539cc22cde8352abc26691d3d73a49691528d14918a538074214f91a2d065d908d92669183629507213c8830a992ab499845d8646a78287f0a66f04fc8bd0d24df2324a1afb2a5ea3dcc2944f6348cfe173234598d7e8518a3c8c52b60a0db255f8bf0f25695c4cd0231916d7489054cc53d0682c8eae93)
(br 159
(k 8 11 0x6398863b6cb42fd364fccd2311e4b6ce20a634f82e4c65d5573685f98db32d2db2345d8c458e25684f10256dfd2f5c817e5a2fe678b1332fddc2fc8fbe84723d1763a395c0c69b6ca5a4ccbe38899a46bfa48bf14799a6ca2a660634ddb65a09bb6afe92850714da8607131a6e66d91490e236db53693b399c2145799d0222c17e2c30532a055e4b1162391857122ab0ae13419a15568102da14f29f398206cf330734088b52c845b0c6cf6a62ae9b5de660f33db1c44c6a7)
(br 144
(k 7 10 0xb2a145171626eeed914bcb857dec8bbb885b3a9c628ad0afa4a96a2b15024cc18d368352b5c4999b6c8bf3169216722d0259c8b49b1424ece20d16a56bd3c5595e5280bf7745a9440916af628b9568c509b6295a8115a1166f116af62a4c24cbe3f9230c645ddcb287962db4dea56b84296d2ff7752a2c0bac5888650e6575787342a054f57)
(k 8 15 0x95d5c4194e4445f31acf2f0a7ab8d72ce22325a9d5c5a63a9885cd3663bbd1e963643b2226c98c4d91153a7e5e790ad05f2ce85b29b23648e9ba384fd1d5715740abd4f05015d27776b9670d9b398e5e24c1b527530c8a23a34dcac8887f0be9b13749364126da2ba4cda14a5584d09a3f4ddb426daf2b29d0263a3afcb0ae2bb94929c799e8d92866b8b0ddd4f698295358d315dc6a8a9528d1a0ca73ccf42d9414acd729cfe0a5b695c134c6a7408216a67f24c13cb7d4e920cd7276cbf7d16dbb97fb4d9ca0a932536919525691fc4698b452465165611a9bb6b6516bf14117598a9e66235b223caba6c132bf266aba6eda5f1574da0c50e626b88910b31bba9ed305a3814e81d498c9f0a3b66e6a18af91a2c64ed62ef33a3852a8f3314799a154e14b336bd9e5f2d))))
(br 84
(k 7 10 0x24b2114a6ad2456a0a12599afe56356923706ac9536749255690524b2b1ab49a38bf24aad9399c5163a26c5295a6f928a501bd632d23512d5a48b9126ad90b5c4e857a667992c2fc9a63568328cc4465e8298daaa7)
(br 79
(k 5 8 0x28e538795ca9492a8e1132d53c143a5059f841046a6d264f05b39a9c4cc9320c9e42c5)
(br 144
(k 8 12 0x6cd148265095b5db2b90ea2350a0827315f5704152a9c5c926d7968b7839a368abe9bc2acb920a949392ab45382ad4a65928d76346bb1a6d23632084db52539d4c12719b6d141354e93aad5b0505663f9f339ae19479538529326f173938ce8d132092af36441529968a1b2a514a56a4e5206fb9a642b84b4f2d76ca9572c525a365722e4b3aa6532669398d7e252988a75fcb4579272992d31927255687904d9b48d3cd4c50d722345c9e6da5a44da36931d0ce4a43c97f5353cb4578ce09a6ca6dae1954e15a65234ba14c4d94e6324d7f456290947c4fd2db6a3ec5044a9d5b3115629c8d1062bd4eada2c645692710a56a9d562676514f1f2b357a9c960a81)
(k 7 9 0xbebf0278ec9c670d51aa9139a9c50d360b18edcc8393826d67979ccce124969b46267a2446adce5e736b9bc6a8c5355b22c6bf969233148518a92b643f9476ccb6125649797ec51574bdaed588856ac493afe3a63)))))))
(br 82
(br 134
(br 144
(k 8 12 0x28a772e422257d74f2a724e4b444ab48127e9115e96a7e49f1a2bd2d959b68a2f42db57524ee5ecfc2ae9b105a4ddcc218479c6cb4077d496d20d179bbb8494f28724b271223ca9f1aaf97b14157271779987791cbd5e05f6deee77266286526676dc6d9e5a0216fa87bba4e10e8524eceab17759e665ad272ab779185565a17e937759e872f10ab7b2628d43b3d167ebf17a8295724c17cab29e5797832d2d27ab45812c433bc8ca9899a475737a0ca98a9d5d2745a4d5e2a74b2ef3318b231679995791cbe5ad7)
(br 150
(br 95
(k 8 10 0x17221c736d1275ccaca7102266a2d24b218d127714218d0110b6d2fa4a4cc3b9fc3f94c93a8d02791634c4c65264650c58cc6919fed217c91c94a1d9c3f8b663a28416ce21c3b996ef2f09b378fe2c67f3385b43d1e6651aa4404a4edcee082dde67012878db3828787bea1c3b882a150f679f892a1451e1d0593817efe92d641371a62d240592fdfd25ac826e3692852b218e82282aca14c22b2852649a5b5412824db2ae68e6d)
(k 8 12 0x21c4caca949b4929461772dc948343aa4bb8719f9025668e79252ad165369572b87928e4e1344d836a6c9b654a454a250eb929c17d46514c1d644ce5e51ca420d46b9368670eea30ae49cc4a4e77d994c3b8772bcda2ca7751cbcf2c528e292a9ab89295d51ca4ddecf339794907f45a242b48536a660a2a44ad0a5c9b40b69b6ef6799cbc516a6b18a3ac68b15936d4eee28f63159a3d4d33b49052a75991d5d0e51ca39b44be7a2226da3da416c9322c773f8acd1cdb5727aa594ba396797cccf2d7))
(k 8 11 0x35c6b8191ae5b262b29b4f24ee645c97e4f4bf6bd8c5c8770855592397a1d7f3f13d1e5ae246af252855fc9c1754e25f4924e931332679397abd8a22c94894a4cf22bd021e4ef336b9634fcb195e5267e2bd4993afc5f883494f24ac770833ce64bbd8e66d754d742ce24d4682d1c6bcbf321bd3b93f2f579672e692a2347b1828ec2a4a744ac775f9054588716762a8d3b9910e2f54691923b9e1e4e2e4a914e9117a939499e83b9bc870eea3978571dc22cb28748b1417365524da224ee16b3ba851124693d25222936754afe7f45)))
(br 114
(k 4 6 0x4f646d7172156ad05b568ad42ae5af21)
(br 94
(k 8 12 0x3a52f9fc4422491438e921d4e11197a477759e93092824feaa55506648649b36d2eb4932c8425f752845398b3f888a9b464bc2490643d154e4bc95d1692c5848568ad6bca412ce64c4ad32d140927d2254e2b4224adbadddaeab90cf425eab6b8a362820cad4383ca0d46c584894a5e292d9a2b1415b775594997b5e432d10e5786bd74f22ad2b54e5a74848a84248a999da2ddce6c5097ddce62ba8756b661235c388964b45692d5df06832d5021776cb5ccb450f22b6ee10ad70d79e91256ddf062eed732aae4325)
(br 144
(k 8 13 0x4c421d026b8d721db2b914e2e426a5285438853a8b94bc558aba9906059baa1d72d945ab46b92da28a712f45b5d564b45f9f6620c6a704b6868b4c94ed756c1427a989968a559720b390e6596d141530ecb265a2956ad1161411955a8b2ce2048babcb50e93ae5b22e493aac5ee5eaf91f2f72fbb92db3a4e815f83eaacb90590b2ad6c86cab449854cb2ad6c995562141e487a1b65728b0ad0d9a1ead162b55e816bc949789328c87a280576b94db2b915d6b8ad96ca42e4da195b22644c86548ab50e1b249132731b2652ed151659d27043e2e5a59d5594cbc5789b2bcf282b5c6c94d2b48d093bd578655542bd7e8d9f8538918cd0e611726d96d1502c5)
(k 7 11 0x3a68b670a343e1e5258cf393b1418a87a2897b146cb56723165a0b9cbd3d6ace418b5743a7b2d888c28f26cc9443ace5395ad515d5268a4a4aea93459e8aecbcf22450ec58482c4a3535b3250e649c4e91c4e9dd46c54fcac5ca022228735c96ae5aa17f014252392882c044392d6aae67e17e332ba2b2812ae1274c944e8a2a05b228a812ad7f05084a25365cb5692a9)))))
(br 145
(br 47
(br 114
(k 7 10 0x4f4a2c641570d3474cd263a2336d2931d64ae4a386a8b9a0919a2d5ef613a47d1c2649d4386f0cd1f579591d14944850db67b77256a4d5ea6d725a25b1da4a324654227eb9518c2d24a2c653ac52ae163776a96d9e9492bca3096cad722ef494f6a6999095d26428d3b810da5f53a5cdb632d1)
(br 94
(k 7 11 0x429853b90da7b14314a73190f8315524e212ab1df22d568884844c26eb4749daeb124e2bd1fa2888a1b511112e90f454e86aa9c93b5d5251c94a8f1196cf46b8795389d0c5216134509d2193faa8c529d0b0d4386ab4441973bda56d70891b909a4a66a755cbc49da21738682bd0b0daa857a168b576b89312794a1aa311942a9d8b21)
(br 98
(k 8 11 0x49c8712749abca708324e6ba4d5e1e439a154e810a36495749cd74990e122c91464ea1c4fd223652d5093a933b84893a8724e4e94293032a9f57243272b90e994594d0bb0512f9fb6453888ac33f978a4cfd7f4514e3c851ceb455f971828a3dcca4e3ca1cfe5f2d0770e68553841a446ba4d5f2140c3449cd749863126770ee84dec8692d0ee93a4dab3f5184982b9b5032d5085b67296cf4b79aa86cbd3ad1)
(k 8 11 0x8117ea91094b6c24c451ccaabcb6a6d102daaf9097f157a8db65ad14c829d0ebf34552344d91b28150c34958abe0d3d6889ea860a514a1189a29724302e4eb2f54b5c97849d47c8cf496cbeaad186a742642355972538d7097963496ba248eae552089559472d1b229c8b0d749d7e6d96a640c6655393d25b2f6baa61a2daa4cfc82a7ea793f27e4fe5b772bd5c3688354855cbd3a25aab53c849119ce7c8e4f4459114b67f7753caf47088ce495cb4a8aa733a388ece497a0b2dabb5cab84cc353f9685897f991465552309a4c9da2d5))))
(br 33
(br 92
(k 8 12 0x35c5449d13b99a3a1c264de2fd478f15e1ee57418f70abbba9e6b95c484ae2747862c84e50e5a2993908e5484736d28f4112139512568b5395a35743d4c4b5a207543cb6422c719728484a3ab95d2708d316fa17e85a89453aa1e1b3f0a7a8c23e9f21ab81be3255a3dee264af0396e61dd5d566f14f2b8206d24c88530d5cde8f6b840a0c8696a72b44bf24224285a48c3d1e5a04cc863a8118796d1f324b662d743cac96a1a15b212b88698b219384710a50a3c55c8e3251eaf7b838e6415756c35b2214e56891c214b22a4853652156afd0e8b)
(br 146
(k 6 9 0x87a3afcd714528e12bd0874586ca2c2fe8a6cd4e8e514a4c14369b28b14982d4eaf0d015ea1a2d7cafe8cee142c545b94478f75087bd5ec61ef57578a32fd0e624850f7aba3daf2b)
(br 164
(br 80
(k 6 9 0x414969ca17ec586868ddc3b8f7d7a3f631cad782e643dd1e1b4f7bb886a0b3f3dec65164ec912f2fd1a35c274853b9af578288d21a82a058a2a6a2c15caaf)
(br 107
(k 7 12 0x1aa291ca5e96a8f0a93b89ce7d57a9a4c95a6455e562da5e9213bd7c90d5c93931aa2f45eabc278de2d50e54c96a9478394deb11dc5f8a9242bd55d4d264153a3945e9522f55e8f0ee2a4bf1215eaaea69316282a74922bc932569d19df42c85aa743baa68317a4ea3da22745492655cb54e984fa1f49d13a5e8bf2c50a21a8288f576a93410ea9274ee27a0d1351)
(k 8 12 0xa306f21c8e3be4c4e84710e249dd477d07721d3a8b062c14fa5e9098e9572328f13f3baae4a5ee49c99575ad3124e5892d82e648ea0b610b5a382ad7196c16af534a6a23548ca3a82d5c969ca416d23947294496a16ae6d0abab872dde53214594f0b5415573f51cbbbdca78b13985aa0aab4387353c1c51e873088289de3a1d4f238e518b0557d5efad11931b95e31486e0c20b3f68a1b6d4386a96ad120aa92c62a65b0da38d0994c521286b564ebf)))
(br 65
(k 8 14 0x35cf714f55daf2113a39542121a1a048d3792753d2627486a8413d02469bcdd94fcda4c2aec1c868a948aa977a1d5e1a87db9dc47877286c1bdcde365212ba2c58e8e2c305aba127b8a7e7d6f151bbd5e435303dec6a7b555a55cd5395a32b30615568cb4f71af211ee8b1ae284e635cde35d2677c78a7b765dd8fa1ad79f10da3890e3e87571ef63a994715eb1bdc728519d58a8795db47b8ee143b7bdd5e0bdaf8eac53450e20b47131329123bd7dae0bd3bd7e4fa3)
(k 8 13 0x3448f2fc5e9a2670519d457a2d8a2bda213aaf18c484e693bb9dc868409d490a2d8a156470ab23ab44e89d869dda28715a355a25158af7086a4e8eaf890c371e0faab0ee8715e43a6439556a11573790d43a3e564242e675afc851158c486bf9310ec791d4858fa192d86d5ea6d70ad86896af40ef0d9790d6b9d6aa07590ab427542116d956c346c8aa35ceabda28772f50d0acd5d6996a12d16a8d927e8ecb484b442c3456c86cd15434f65b0d0499247522d5a51c858a18a4a55b21252a2c65ca394a1056a1c8e12d86a43573dc868a390ddceec5087cba9e51c55a1c8e139aba234716aab478abc652f1d42749a8ea2ceed124221d4768afc486be21a93a38730968f0bf4998c1bd1e53c7bd5d2677c78a7c8490d14a7d8d93056c868757a9899284afa8e21eae8f95b5eda71)))))
(br 54
(br 146
(k 6 9 0x3545fc1435c77aeaa6bd149a38bf4be8a2c682d1cbbcbdb30d2573917e9597a149b188b54d2bacd1c0ee8b97a0a28f534aeb35786cb49693956850a04b962858d5fa4d152d061a288f95d5daee5)
(br 92
(k 7 12 0x4e456692e512162895abd1972d149593f35c54e86a4bdcb6858db656316935790cb4728871ee3f91e47c988ed0f532af2b1984eaa45ab446bb96fa15b21394d13a8d1484579aae545c74a38c1d664e1d4c50d796b577211e5715a628753142e87bb95955c4acea5fd1451b142b3472b35796b54de0754a4c506cb49097e5f50eaf068c9d7e1b21a3579091cbf43a2d0b0d)
(br 65
(k 7 11 0x89434c50d906facac32d86ab44344ed76664364e2be72d10938d796c34de21b053dd27bf1467b9216c89d0b543aa5ae394578ad10ea396c358a2d482d749ece42a60a29305abcb420aafabc8496905abbdda37d06f4e9562758a1026f1eeab56a2c9390520a516b827b5c4be8a72a0a675587babd271a272b5cdea1)
(br 164
(k 8 13 0x4367e772421467762d5c9098af70ab264e62a699d5d26d7082a3da254d7e23c20b2da9a1eae11c8ca3cc57b95708fabcadae3316a6a82aeef3f829777b8af28d8a5dd272bd7e156f7126af0b10e25149a75ae2567d01d95d1e38b4457946c50af68a1a43552bf1990d0d544aa42d552bf0af86b1448512414e53551e1aa89268125267d0e543a243989d49a3c76354e2d10edf40eeb16a9574860a2c49d728d1a758a0d18298a8708755d1c86c9d7e8b18a728c5869392723b8288b0de8f116231056ba4c49d1e1180f463951107762c349cac3052890d21a35e0a4d21a07f5588c73828ed0aa1)
(k 8 13 0x28c479cc68aae9f9ca28b771eed790a4c2f4d14388f7b8436af536b8cc868ad688d115e4e8af274731915e591a26919856a7f2109d68ce4937d11e09923d5e96c855a751ca464e62ac24d2d3786f2ac8ead121499dda22758a2428708796d1d7e8b1a21332d86aae08cce28b197b8e51ca856ba844c65a0c596d6462c861a2b4bd17a551a25153d166425842590e469661ac528a5f439a2e5ad50599ea32e5c893f39486d1472c8413149d4dae3443caf4e5438cc4e529968ce4e90d3443a4845ed14937d12d395a23557e27449abd8a8b1ca86a86da71)))))
(br 40
(br 83
(k 7 11 0x3542b44b4afa2b150321142649aa3242442ba164e18eee8d18a873b95728490c441858b2d062a1c4b198c539a15030d0ea51c3be9d1a1d4478d7a9a34b090557a046609a1aa56d44ee812c69381bdddaa4bdae8d3184b4ea42c341d496198b52b4c6bf43aa45268a8682ea16421e40dd0617b6b93ce72f08f6bc855613f49f1e4fd1d446ee22e8f3d2ef2122293851513516bcbcc6bd)
(br 92
(k 6 7 0xe518a6ac442fd521632d6882acde58d25cb1d075548a2ee5b208731e0c1521743d5eee1aaa9274df0d)
(br 164
(k 8 14 0xb521a7721a54d1c2a61b270f71dc2f547a92485ea748c9ca5ea8efac520a978a9a1eae23dee1218e9dc90d5cbbbdc356ba20e9a157098eea4922ac5190543d5c1cc82a1d465ad1cf70831628f15796e74d210ea31469d8c8cc8491d674d21ee9d8c841912d555926fa09d84b54e54148ea0b571cb2145b44346ae55e56224d10e52f4c5a9a52af1095e9caab2a427bb513b9d4489d3e8aba3c7d1d8abc7484a435517b4538e4c921dc355ca4ea244e9f413a93478fa3b13a225528313a710e5498bd5783391ebd11eb5558d1162bd4e835506d1106895487418a3ecf4bf0e22129d4195747b46a606968a628f958cefa2a49d13a309f45493a16285152d52684f17a9d0c6a9aa50689a8b5c629ca27e969dc398979deae5ec9d66e4f45868bb9dca9b449cb94a3873bbc360aa1)
(k 8 14 0x8b1472118b09242243452432d5e8c528421cb237ab61ad917a35484d55a29d0a32b6422b46f8cb944a55572868c244feab219683ccb4a31562aa22eea8556c861b7f0e56492d21a10f0d37b655a4849eb945493b0d6b8af0793bc343baf496b958a4b4e52ab2115296d843c8d55496428e5a2b4a9909bc256a3a392da1c25a2534b0af62b6a7051530d1ee484c513ad1090b5f0a1d278f71cb211ae498569a4d743c16a61cad11eec595df42b843aa49d21a4fbd84e95c5489e87a992d959d421b7b0d72bd4e0aa10ad909217ba2efe156d11437babc1d58a2674768a1ca38771a2aaa6353afb5c366be27a2460b0da3c9f4683))))
(br 146
(k 6 10 0x1ab050a72ae77aeaa6bd0a8c1575a397b97c341ab05548d95e88b14643ac61b265bbd1c57ab2b187754eef5786cb4548576ee5590f2f5ec240a137d158ae5)
(br 83
(k 6 10 0x25abf56c842063a829ae23420cea0ba51c45054698daaa925a44454cb4c613cbf2ac2a65a630a9d18b6c2096444c66baa42bd7ead07596b54b2264ab42c344e8f218c4b54586d548597855a1642bd)
(br 92
(k 6 9 0x344810dea910d54921085a4c75ca4912d7286f0ad2da1d52751aa1ae6aaa4d18e83a9aa6f15285868852931d72d440c6bf86a4221a90c9c8e2bc909bdee8b)
(br 164
(k 8 14 0x2153a39546c5156416ae4268e7bb442c51e318154bab14988513ad526858b54e221c4e84e9bd564f41b5c829aa2f46a8aeac5ca290d554a0dae0b184b54e568835d26af628629dc519a35718af70ab399260967724c3956273148559cc9338b5f2608d1caab5e8728a48354b5c8286bc25aa35dcad109357946c5be92454947829aa047dddcb210912adab1d2c24bcab6ac15a2275112643460a8520a1cb05cc88ed50e5163554693a6a8a43b8c64388d2f420aaf1dcde9d27a0daf510f782905ab92210a58b96421bcaf62823d1c122d16ac9d7e8b0d7499053dd0624e770de83018c5397122c4589bc72aad0aa1)
(k 8 13 0x354355a25e9ca491a25e9ca7517a938ad338933b9ee8b155728d51ca750ce7ba2e5a28c338de42c861b7f1ca48484b555a242bd395ae117210dee5628416425909248a426f12da1c25a2014353bbb5c9e3faac54d473398c9692786927909bc39490a561dbe90d0ed2b153533aa1efe1437babc4f4f71dc9caf8c6558cfc85473dea6d715a13ad71cad113ac51a249be8c1aa4ea28e49ceed1156d7a8a1f4683)))))))))
(br 68
(br 159
(br 83
(k 6 12 0x1cb612ac5e8bd2d8bd1ca5b4385ed1d1155b5404b3baa61a0c254cb55a13b0d414e564894ddc25a8fdd499bb88290ea9c5d4c4697e1576917f45249236311154ccdaa630a92d872b2454b54c6a3)
(br 128
(k 6 11 0x1b2a90d9274ca222a9087b393397b64968a14b5b2ad1469da28ad42c345dcee17d0e8c8d18f886d8e4f0528624ed986951425a2d5)
(k 8 14 0x79882b44bd1470da391c5dca3c15266711949bdc55e66a99e616c993654607239476d13152687232728a34448883dee3532ae43552433115a5fc665a51c6721e1a484bd2524e888af521a289d1029996b145e90968b548cb9722711ee354470be5b4397749ed217c829b2316429b1dc3458a5ea1c90bdc43a8f2647cb110d8293cf70928714725249b385f91c4d97e674598c1dc711349223d42a3b192125231642870d9868bbc860a3149689b90c17325e9633b92d4a462c850f6715943d5c2ba9b8ca42f7a190d17e1a223051c9b0d09f26c14469b20a90a4ece6713a8684b58c4fd3ece43462a1b4fbb9dc0dea96a8d55f9056889b0de3b10d345365f62a1e67492c613149c4f97e265472d86d1c8e4b5ee12d4fb1454b5496b9423ce628e963648892d314b6a34d92b03a9b4d98ca8b6354c5655e55db34321c350eb9)))
(br 180
(br 114
(k 6 9 0x1439692d5094b25e94a5b615e8a4d14576972f03d4ccb58b19049dce7a2e65ce932da3851e5ab915357573ab8d5dccabac353a3d26571d1624d8b7dccde4b54d97858d4d2929a96ae68721)
(br 94
(k 7 10 0x1e4549572128e2ac6aa75a20be9d62a1ca28c59684fb1642212425a2d5126508874eb150791119a6835d0e4a64f4b18aa593142c861a2c52196dfc43887418a39e4849d4c6065a2a75920c65d212876aa9c2ad261026328f432973318b2127886a226325a84cf44350a62c84ba21411eab6bb556219429c3a1524ed2cb1aab5419d3a2fb150f49)
(k 8 13 0x6bac4c9478a755c850d25a58a024845f4051e0a9264bf7f4061ad1256828a910ad10a114327a2b261a9d0631cc83378a34f836a0427ce241ca427c8196ae64221d2941443a524093b2d6889d4b443c9c968af90859e968706f6b8ce43ddd0649c24e9357c845de8f2d2fdfc0751c4da5b2165a14643a7db2b909d8c8d917564d164e0932fabc64a228b9097d1330596d261ac51ae2c4e6418d706d6bcb52755825bbf63ec727318b3cb511147296b0c9e3b49548a49ae53aa435cb9549e4146b96c8792e4a754c9c3a8834d88118485171a49b532051df4b628c9b3a9b57252441887a4b5c43a9c35cf229d461bc4343ae5532d868444cea92748285caa61b2724e95a530905250ab128e40a761251e220854c8a397d537f1523690ab986cb5a2d5)))
(br 152
(k 8 12 0x435450cad554c869dc51551d791dbbb5c223532bad1bb8d5222bd6bd7c436ea15a3393b0da28296d986c94b297b1da8d1c1430d548ae8baa0b6586ccc414b2a0b0d99a76a217f0d21a9d29286aa68a17b0d6cc9c959b2435730d0c3545b9d2c4ae1a4af86435b3639385974629ec70d0d13196f95f0c41456afe1b452921a253e3c9f8688697b2510d82dfea65665733095c35aa434655eb668f2d0bfb44d73294e102a73642157253b5d5a0d14394f7717386c9c55545409270eb4f49b5d7b21)
(br 104
(k 7 13 0x11f90aaf2d24f33099d464e8893396d1c4268e2750e7b893c247297782c84920829865b570f7a1aa72145909508bd41484b54e52681860b2d2f70912962973728b5d4cab82c84bf492426a9ca4b60a25a874144142b43a8e5f25a53e6777bf92d24e49ef70915d948bd55c86925dc9992b96d1c4e88728e5286c9f468306d6a85f4df49565cab90d584a5b01)
(k 8 13 0x127369b2635fcb4494b962a7c35d622aca2aaa82a4b5924c20a61539ae815684f8771ae5f49a2c9684955f450ee43cb4c21952d11621d2792abcda8162c84a8888d1e8a28e54eaf254adb231448d44b0ab34515199882d5d2bb1933102a310237a0f06d9939572346cae424caf5f8b9495b2ad0be26cf210a9927c934581b5265f0d749a2c93a5f2557b16430d096ae63a2b440a92b99085c8a3e66931d12bab92d5c8567072d56c95aa28f4916140c94ac839906af1172d40c858ae50ab12e4a12c49a0c7b9472050ea76a890b944861a354e50c78312e925f14209f5122c3297c6aa1d568304f194486128705b4392ce6242a2c24c6a76b89f1474e93e6528421d3a508a3a74a1a497c4988d5693e50c944e87949848ab49d43a0d8abd)))))
(br 152
(br 54
(br 147
(k 6 11 0x27e35657010ad0adbeaf64b2127e19643051b25246ab666613254b549d0bf41526adb99472d63644969682e668e9304ed1ed22a525b2ccc969b363329591b296a43655149d0d927f2dacb56570d)
(br 107
(k 7 12 0x8eb452b082e66a6535539586c88124d5ead2d44950249526bda1c8490888c75a215e484ee2c52127599a9a4d7b332922a48b6a8bd908b92844e8af2775e2bd75bbdf6674f2872f0bdba8b53c94b4e88eb46723551152482963c790521c9358d170d1a20d54c93b0db697b532de58ab29ecae5b47)
(k 8 13 0x47e3ad12572d17286828cbeb92a69b6a8accb482ada5197c86ae5a250cf324d7f3f0b90ed5323aa9df69e3449358e5a116ad0bead55697b44589520ca8b5696abf908366daad41496a0a74aa44865a82b4425b434cf322e49db6c3434642bd9f85ed8c931a24369f3328a5bc24ea71f47a1b210a15e90d28a86c86da4150da4849c36033f3bddc3656a415454e892afc3450d5f89ec6524a29b30dba91d23ad19c9490bf8ea232b0a9aa412c875cab57e17c45a6c43aa44d9462b32b43ae4cca56ad6ac34416a64166628ca91465489f8f28220a7d47d4c5feb32bbe95327a8295d42215051596aa0b6945b465a163b5aff2d0d52f65b1123f05111a28b9266d56c8a9ac76b16db1dd42db59366a6416677f96c367f47)))
(br 47
(k 7 12 0x1030d09fddeda2c40634fefe4d86a665ad1043c357e435a2a91a229e0a22293d143a92f1477542b4451e66d786a74a29b21b2998680cb05a8a64b126628f19445469d6888eae49e9479692d8292d4ce3ad11255d68e5cd3393843ae497a9e7e49c14f0599d1e5b0d54b541474524ea95092728ebbabb330794f6d32d24f21688a94bc88a8c32a4e549454eb254e52d334bc9094799c9daebd)
(k 8 12 0x25ad12843461aa905cccda22a60a126a92ba0a754a868ac9172d186a74346329092d4845cb463a08153c84d182850526243192a50b6517251daf2d28a404ca51e56d986ab41a33f889774fe42243776650108f548ad90a9e0a25b2b292a7c849692b149755cb463ab521a51c90b5f22484a1242d10a9868a9aee9390b5d0634496d1d27242d7a493d4bc40c842d6428e9215161ac953af4476925246525a5c8a92149da4e65a20caad0ca12d419d732204223333a9068753aa61a364a916ac8afc4e9533d0a714943d0e7f2f95949152ad162d725e2046351a9d7ad5)))
(br 159
(br 47
(br 98
(k 8 14 0x59e534354ca288cd169a0b3aae8543a6c42a9c2fe8a516329996a044d8a36484e9425719d2617285172a32750e324519224ea1c4d882b65423253a933b824e5b530ac98d0e0ee6f64843d9d7749d0d16484063c3d865a90d4c5a652129c3db497d14298d9978bfa2dde5a3532f5144d94f6755e43430a3afe8a51e3221e5f3340c3484843d5e5a90893a4c4ea1c279236921a4ea64c584b6ba933b896a750f93518579cc872522d26d96a4293a989d24267040cb4665193a87999e6d1099c9a8620642e525268a32486da10eaecf421f03195383ca74b5a7a21da23648cd74ee354faa3146318a30c25b43a9c5de865183ba8d26a1b48930f29d28699a8c4243ba8d26a1a792128410e29c4893a3a7422c9d31a9ccabd)
(br 106
(k 8 13 0x428b78babb441dc8768c7c19537290da958a74445ccb71621b8b415b24ad2949ef61f486ae45264e466d64a527c5a56d1b485661ab5cb486c9d2b4c8b8cb4cdca425b09c5cac1ee6f95a645450968c0726a306d8686d1773df161233dbae24b4d765228e4b6aed18fd4c5dec22d626d278905670e8786b665230f010d9b3aaf0d958ab9bc53a04365730d2f633431194d92d5384dd1c8136572232855e88729c25e8786ae55228e5712624e8e672ce6045fe5b6da390d17496c454617f2d49a1da333)
(k 7 11 0x15d14697d140a3db7468551aa610b4715697d944b68f7599b44a290154899096ccd0ea90bba653649d42d9868870b6e8e1aa3099466db3323f536889349d0d4ec141f41e68651c354e051e267b455087525290c344856d554ca2bc9d28d0b2d68af4146855c83179351a8719509291632112b8c8439bc93126c926726a354da2e5)))
(br 128
(k 7 11 0x10d21c959524ae1b571a2129ae9572c2a4a537796b450e3320a24e1a4bca2897a3493869deae21b633ce4ea128a8886cd0d53ac926153b1cb50d2b29e8a2d66872bab89ca5b6393a2c2ee416c2bad8cf3378519bc9f2389f24cb19264f92d2733864a2c62a7c938d127ce6933b8c52fc4287312c3b2ff66930568e6775184b702d118a689dc868ee8679dac9e89f4368a6cd650f67)
(br 92
(k 7 12 0x27d2113968a8a88b548cb943146c98a1a36d56a1cf79096327c22da258e8e573dc344e61aa812cf6ba18739988f1d546878ccb41176d2c767968a34bc56c846c87358e5b472b84b6576393831a6c26e5ad51574468a5d458d3342d9c31aa68b1467596d1c57845acf651d4d596ab49096d94842a6cad31b650f0d)
(br 164
(k 8 16 0x10521a770a231643573dc3451e4857e0ae8f1aa9bab9057b8cc4d88725290ddc7ba4f26798a3afc9b998bf13ad1072a6d1a408fac524874a6c5aafc4d90520b6d20b3d47b443e9114db143b7d13a4646562927156875f9634a5212c26ac65376717e79831536631aa21d6f27d8a73b19210ee43d9c90d5e868b13d8889d3161a82a846a8b3cccb3d0e1a1ab0d121414fad120aa155886afc88b168a314bf91ea111e13b7d22d3687143459dcf71362866647ccca86c747145828c5286b1c169a2fc1df1627d0e43496a669f4db16c214796b45ab678c93412624a1c0929343df48b04eb55167704152687198bbd0cf3be90545a3da210d43ccd6311eb510568a1ad55f80ae8532a4443886a0a6f3b89332a758a11968b15053944e88124d8b0d508ec4f622909672f428ed196b54e58c8d528aa12ca97b161a71)
(k 8 12 0x18aa0a8a364aca665b0d0b51338d0d12071b6b968d116b10f4796a6caba5b9351842d5c10ed1a3cb4868d5365362f55a6315a649394b5a273b184357e21ecebfac34755e67190874088c9a2990d1466ff4d82824d0eab1d2206ce62d155b210b3a8eb18b1ad4d5acc665a2b442d9456b5429b161a1196a92162d142d6224a6433d1299ea420adb3ad4e50d12695ad58ccb413656cb5aa10f674f44f47750da58b0dc882ae50894e56ceb59685e96328f3368cb5aa72c64408e50934386cd5efa19c7728a87b3821d266545cb55b2113aa290a26daa0876cca440cb52162c36da71)))))
(br 104
(k 8 15 0x4e4415563161b2111d243055f88ea745aa0b2d3e8aea74ee2045aa746665a4e6324b60ad54d92d415425ac969f48f2424916a2f4b52c5264893b7d13a2ad1e3e90520440a0b7d51cca8b25aa11dd24486724b652435025a49692d3cd654982890d4caba8f2b1194165aa1034ab642233910d34996d9c15f8358cde8b2188892134da482a9e16aa13cd648ea5a9091d484934925a4b4e54094f23a90d26bb29bba0c095c7efad59c89c91942ab4266930512b43aaec09494a6eec596c0422d0e4849d8e8810deb14350a1474397d17e4650f6719cb56a129b3a8e22c51d1749056d66ae5668f2b0ad6b8652b50f678ccb5aa10ead72ae46a8c509d8cb567215eaeb14a9a1a62c164210abd2c228f99a492b51c59d2b26d6632d513a1a49d285264657a46502c51695663e31480a669305969ca5f)
(k 8 14 0x55c40c65ab3918a1cc0e7196a90162d9d0e0875c95ad55889398d7f2d0870eea362a7c5c98a2d4c504ae3325568a99732562abc314a5a1ece316af2d4082ae4a2e45cc957e1726cc95aead0d74d8835794520ca2d0eb2236222bcad49b15172104453ab9a28b1a57474bdb2292c50abe0eb345062abe6613f4720b334aec6d9938b90d94586cc955ead049a6cf210e9b27d1624c4bd4354ce64185f49a2c5665f2557b16430d094c955a14747495722b44ae8e5cd4990a4ab96b8810815cc958ae52326c8a12b441a9290c64979ee588f7b78d94291990c95ae0a11dd241953a5097c8888b90a0c24c4d3a4e66a88cab4a140c958abd))))))))
(br 121
(k 0 0 0x0)
(br 123
(br 107
(br 85
(k 8 11 0xa9aa45688e4b5732111220d2d5292908988ad5524b42255f291670de57a0ee612d6ea14afa9c85730d22a6e8a91bab9c182e4b1b3ca48ac46c691c94918731bb531632394889454536cedd0a4ac32d448b9a68214c6b90e6a16ed4c2b37308e1bcc77ba3858a1c509ec3789519137a848e430de63abc8e432b1613992f0de40d2d061498eaa526293052c649af420652b98a824cdf63106492d48e902b96e8a3dccaba0c1d6c6bf8264df63b98a2d7f46630892e6e62a4b9418378a141d5d7f1ddec1b6fa0f61326f31dee8e1732508f548b94cd452131e23c46a1abcae4719)
(br 88
(k 7 10 0x9b6e98c5092116794d8dba9322a1ba63d1893094b75265b03992949b74c2a59becf432f657c21ebe3bd19a3a1c8c0a55ad052d031cecbd94b770e4540df435a8876ec86e603b89f1e7b08fa68772be526f0c64a56a293296ea1c3464a55e432f24a688dd56455ee74590d1e472b)
(k 8 12 0x5789b2b526c11a20d1af82a4c6d1bd89d2e4abaa4ee83125609a32b91822441a1cef5110d48ca5a8ae49188752c849690d2863dc969a13b2591b449694a92c456a167499394a55ec182b54b095a54d5229ca109350c842e9520775356ca5821ba47646c10a2a864721958afa4c91c443032991aa44992b286460d2a9484ab95a53ca5bac1928b091d4b09228b51388bf2329655cb56e92b47646a905f4983eaae36d8e2a28b2b28a9391a843ea3a52d6f478ab87937753630b7814765259c39db458cfa4d569b69b5218d8077674988153b744795a8d1233d926a1a2b0632bd)))
(br 149
(k 8 14 0x20c8f0be23d5613a5465b598a91d21646c9042c745790b4109fc865ad510625b2115990ee4b22ce2fa8423255c55428f03fb48b98ab5918f06949dcdec95cc344da3243523465820998ec657a27e8a9bcaf0a71d447a657257c6592c50bd608a56483db24b616e730bd3184864eb7398cee617263040ae58229450ae592735582bb294854a48c6f5cb24ee0a15caac55842ca5215289d2d2a7890a8493cb706754a40aa7349cdeab5cb250602dca42ce6f9d9cc94a0d82b74db741bb2937806da1e1dbb295b86d112b56a8dd0f25acb42e70d5b9aa9b938d510648d62a10a729e838aa46c95788f48491834a1e5ab52c41bd1e15c6ea4e6f41b2572d1)
(br 161
(k 7 12 0x1425ab44515291bc5164294a7d820df1b06dc3ca5a20d2d158b7405b31824c8506c96ea944546497b458c9a211568b24609934586abc1bcd2478b5435aa085a7a772106ea24b6a584cc852d4a51e15f7714f5093f3b95c4f49c9325f5095e4868a6f41c3491a7e142852662a265234a51e454dd5389e9bb2325a4b7133fa28318ae2fc553fa7c6592b9)
(k 8 13 0xa528c3254a5c9cc1a2b74d840aad732509b3167e5cc643242ae7f595c820e962af6328e7e858e82aea673064ddd564149fcb5535ba0e4f0d21a6e8305562ad9223244a4c54af4b143b763a192d157820caec908564a4a142c986a32ab5c8bd0c560c745d592b917390a942dda22048eadc8eaf5bb251823047d6e95e1bac95cc642dc595732fd794bbb9772dc879f8b95194b32436839ae54288aaec65dc9c95593e1cbb8a14467eaba9c354e1a235512b509fc8532111a5b556b0d1266084a6ce9fb04285060e7259db456edd0c18ec65374f))))
(k 0 0 0x0)))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 112 238 (0x2000008000002000000000000000000000, 0xa8ac02822a2200000000000000000000000) :=
  (br 118
(br 107
(br 100
(br 144
(br 158
(k 8 13 0x1572fa98cb43ea1a5b46ac7531beabc2be9f1b14753ca7b76e64c48fb768615f5f2374f9184a96a474a1ced0a890851cc93b993b4b51fa1b7453ccfd7e87310a2cb6bea7c8f866328e49a462451dcc89723b236a891abd1f8689dd3e3646c44df491ad5250fa1f6ee48e3ad5d684989da14b544da45b54750ce664d4349d6c7984b6bf7da1cc496c8f867930609693d134711f112856ea0c93b99e65143e882435a44192d44cc42448920b76861132d112af15f4f91e049895f48cb6cecb648d312467d08955e876d13c6ea468342939113432477b24679d1d5757844d0c32c8d268f)
(br 48
(k 7 11 0x284f30e61ad267996d0f27320a933cf821393ec14a4949a0a5a85276b5b4a243273b499e697135bb949293518e8a7dcc122412b8df4330657d4fb98244825705d449be87c33184b6e6830a4e4e76933cc6448920d0f021e7474ec44d0d1edd086abd2215f618ea8a28a7525aa1546be2bc4915b512869f23)
(k 8 14 0x416924324c798a729ec2a26873111fa088f499e621442ab4c0d3e86dd0ddd488915ed94b4eb2310a968a1c7d4f8d94f26c42a255e0834f09d935b9a45ba651ba9b20a5a90a89147b994f918dd22687ad319011647d1942d6722db3142a24f22fa891f45a87d6a9b4122d5ae848cc4394d4da112af5a994328fa509855951285c085250db994c4ed4750e6215e6d15e91216c2b99949b079286499b60a5a949175b6d0d0a89478baa144c4993696a2836d4c50b85126798933cf0a9b131449aa051c2a250b611ba4151291d3c3f69)))
(br 150
(k 8 15 0x2b7494942252b55495d4d6a92cc48ca62586461069b5ccf34b01f541584c25060297282dd0da2256a42cc6c62145cad4a8a6345918b91042e56b3109a4c44d2247d42c04ba55c511aab95045a9733124b013ccf4848a1c26c247491ae68222602024d4e628311323a58419552e657731314d9122e65763161286aa928a74ae6353ac8a9cc49f018d4f5398a6c4760220e6289b38376b284d04214923684c9e49184c9b6aa273553c8c58e0dc9b10631049c49056b3106320e37019ea5498850d243e961a2c0452cbd296a7a9cc63e284b0cc4a495328a8998d1e4705)
(br 141
(k 8 12 0x3653b24b4b276376ea0d92f865224ae83a5a5447847b64a613f434ecc6b13a428aa1b764a25c6cb766a2843696354d4341af4a194b2c495a9b6662365450d98ce844f1b21b33129d4cb4d0e77671e621a54e3b694496309eabce64ecc7534b83a57a6cc953b6e965079ac857d55ab9e9635302bddd0617b3d39d0cf398850919496eab114518541b664b4b1255e8494945c8fb5157cf6474f27a14b989e436ac742554791be86798212919eb7452d5527a4927a74e06a731418ace3c283096ed0cb4898e9c6f589319ed4cc71f)
(k 8 11 0x232baa4c2f4f392d2c9e9e71f09552e4a58cf38f8b5514a3a76a9c7513690f38fd6c57ccbac23777ba7c952ba98c3c7525a184b865b0897a7c94a59729ec66c73110520b63a38aaac44f4cb1d0b14163347a883ec644097a6c994b08af36575588911e67a13479a5d7cb1a969ec7e4b2313d98a9610add8e8bbd5c2b485a0b7424eb7390a5a6d3d09382d86a7318f9594f49ecc41416cd546c98ea655c318d64aaf4506871f9eb765709))))
(br 92
(br 145
(k 8 12 0x1b32b8aa5b111b24b57d8faa339111a89b216c31d8d47544a3891366a3759c8910d6af12257dd4a1848d46735f15e364d54b97d544a631d3e2ab12223a8af446a237422487586bf450c2da4da0734ce1cbf94e446575f47d6b31968912c458d7c44488ad59fb1c7c5882d6c71f88ea4b1a3a0d65173f638f97c3c9114892d5ad46733d0d91b25328f398c812b5f224af94ea0cf662b5112b0b665b4b2a25de32f7)
(br 121
(k 0 0 0x0)
(br 161
(k 8 12 0x11216c6d4a8955a9bc578a905b37ad52a589152368ad044c67b2d3ca3c968a2c246ec74a093d95cb55246c448512574126cb51f1154b512d95aa1c457022b6aa1b365529412aa3654a1b53947cb52a284ab96cd91098fd2c61d3e9c85b365132d3ca2c406364ad155e88f11eb1047cd62a237418ea1db21e40f25b2ced9458d9548a92ce4f5aa1e5a5308d5a86ec2522504426824c65b3d3c88ea724c6125d5314d62b411419588b4482fa26ce295319ecb52a2bc91375626314d2032d44a2a4e4aa9554a9413cc56b24e4449bb091ba98cb67a73)
(br 57
(k 8 12 0x4494195cb44c4a4a332da392d2326b25b5b8f955232ababf150da5a93165c6c96b554a8f32d95d648ca5a8d896e5c84c6c446af1f3591bad86ec24abcb6573d232f7101a08426232b9692d14996eb49ca5b811168d8b596d54126724e515a08892ab2b96a549c9772e31f969e6b24e5ee29b194b4425114e69f1b0dd9686ec24abcb6232b0b55368e29b392f709abc7e7b7314996844a572d27216f95d5495cc65b594a84bc24b523e84a4404944ad65a95282969e67a4b5ef53)
(k 8 12 0x3dc1bd121bd1e1b52e790a7c263625e5abd06d96a9612f1d58b64425ba25b314f4f237563112de4b51fb9898ad46ea5e562731d2632d1694c65b1f04ba54b4a62799690f5628e2ae979583b0cb2b21cb7264b4a09679692dd194c9688fd048fcb6d20b5ba95f414b69a2c5bb738d89da9f1b4ac1253b9cc7c4566215f4f8da574116a616120d99592b48c5562dd0b50d7390915ec267a2aa848af8a9b44e5154bb641b6624e66a364bd8aa45622bdef192e226231a488909988cac26ad995d65674a85a6ae79101b49b48f9bab59ecb6c663)))))
(br 94
(br 132
(k 7 13 0x2467a7b9d27335e2fa0c8c9654550598a5a3dcb13a6561127b1ccf31b2831be046e84f8e63dcea850abcf656398be97448dd2620ea4ad0d516ecf4f72324c63f05489312631f1314a891215134104b97dc3b1c6562632d25069a46c8ac66725065646c52d2b854548fc166252c98c145f55328288e15133d969e44d5318a85a53548907633ce3211369a19354c6364f457e6341466568f)
(k 8 14 0x1391264e46111369a1c549d89cd2c48cf506245391259ea734b2eef7918989b4a912372a45422d4a6a6339098d1ed315031f6982cee72931528a8a394b92da482aa292cf6732358c644e48dd9c23f239ccf492bdd224b448d1920cb224696a9496d151213948a8b233ecf491bdd5211341374096de3e812e144f842ad49147dbc7db198c989392723343a3e93089a284f523393e844a447d53d455494f04e870a9a2a735f49c8d6311131495064b496a368330808763a3a0e222873146c50c329128398cb4a18919c853e2218686918a888a965b754a89549492c6492dd44a97509f31dbd1f1b1196e92b4a86156c556215b25247192860c2879193114114662082a95bec20a91e487c0c8e9f2513e4c41fbf931b4c65071b0ca14a53448a0aeea55144643c94a898d96132cc5072da5b64e9))
(br 91
(br 82
(k 6 10 0x10103cb65128b202112616ca1c0be9e51243b6686533cc9889ed054b0889b2a921a1c958d8b9ac7470f30111243b665a5040dd88d04376f73db9d1cc1ad22be7b4b11222409b4844904af9ed0e4283)
(br 170
(k 6 8 0x1b22d4a136d340da9d0da43a85b20f24ad4d6b31041ace876c843b665a1b299105255429d0aa55d2aa984b742b274b75422b456ace873a5b315)
(k 8 14 0x132489cc153470bf4bb1a0a29e131b4d8e8f114aa0cf32822a4d94585acc55e365113cd2b8a839dcc51d0639d8c4ad4e5a244256a626319a5a0e3647d19057d063f5b4c4988a5b65bb1b0a96a888a02895a8b1a1db32d1636c9d315d69341226cad4a10418aca090d12465baa943a0a7486b41448891265361b213ab5a3aae734493c3592d534dd41aa46e1baa90935481b2dd56a2c2828324dbaa920810c7344d0c9f2128e41c14e910e046c8d927a2d622509b69a0e71b1e61e6b5a0a0b210b5399272d0b59c9194065a16b3913941c6c80cb42d6de2d67a88c87b248456dd4b52364f6434b4b7034d1194b5aa202888ca919bac7c9a1cd5f391d28895e1cc8342c848ecb56b694494b14f50c942c86d4194b1b32da989ca24d9a1ad66212aad1d2b508ba08a196b662a79)))
(br 99
(br 73
(k 7 10 0x2ea82c64564956ccb41863208958db4dd417272112a45489588d99690908954c85bb430bace5622220fa7958ce67a5b42db3d4a89685d139f2629ee1e4323242849216a8bde9c369123f0aa971092da1d631f)
(br 145
(k 7 9 0xb993e93214b412bc3c851210ea90f64388c6a9cd2b111853790e0f288c85120e74358c1ce5b314ab642a34990a5a1cc58921248ea890b13788eaa4864b43cb54e6958888aac43cc8489286b1a62956cd7c297554e82fc645f6c7113c844d2e5b1f)
(k 8 14 0x1092fa3f1b284d6c8f81f93cd9895279beae4e40956ca2eeb6d15b09afcac4a88ca65aa4555a0f296a256b471119c844ad65a10f591b23665a366135f27b57959014646ccb456c263e25a4f6226c94d4c4466cf1b58cec8ca9a20ab123eb59889ea631f848a52d65b4731d8c11b52c80cb4f2893786ca943e912b13d813138912b5888896c825a895ac467a794148dac4c609ea251f808126b2956ccb40eb2d4a89ec7d5b0939d4c15255d0126a265a1532d0dd448a984a031f0c2d94390112a5fc2b90e38b755ad945815790aa49a89054a2642226028506ce046ca9642364ad3ca2c5895a0be3ac7c30b6512872986c9e42254a2fed91b2dd56c84429bcc605f47596a256b01096d552a4544aa42dd56b64e743)))
(k 7 11 0x48c9192d41b7553210b6d8e6220e963ca4260c90c8d522771b48d6319089919ba27a6ea24c648c6e84c493234498d62485391c45a5060923acf6468954c448fa324ec52a6236d544494a4c4db4b8d84f54a834664301))))))
(br 92
(br 108
(br 91
(k 7 12 0x4552d52c46afc4751a4585f9642a5120db154757e750e23cab50e1828d13b5fa2c8a88b1164ff375914196d9e3a8729d0c46d15a0a5a4b4f2733cc4fca5449e65c50d2a454919baa3a4351d29a1c57a2cea4749ccd4a9256bd1618fd2c5d5153ac6522a3)
(br 75
(k 7 12 0x52c9592bbaa549593f13f418eac4a593e5453b9586aa4427e5a2449fa59e45693e06e7948a54959a72393f2e848c654b9c93eb1b198c96a9e9d9151574fcb6b27327e2328edd4b78916a91d356eb390a794d77aac55621ad634e44c67229e53b1e5c9cdde972327e2d512a79579587905312a6bbbcfd09488790c89bcbe3998c1e522955684714c547234f07129a1cc3835d4656734fa8cf3)
(br 67
(k 8 15 0xa5c8c9192d556e217e795566b43032cc6462ab7109f96e16875f1159a8f31153c94b43988a090d1591d3c2837b07596cd6b615b5b48e962ab7111d56cd6871f1398da5a2c63a566fe23a43919830ca910e2ad11d2d97d4679cfcac811b1d5f96452d1213124c757e75296ad1cc0eb2d8a83a94b4894b56dd6365552d8e94e8653c52e328f915466724c51f29f438e9d40bb3f4e6329111e8fab5464e44890d56d3c273713a92331056e85395f9492726558c764679ddc27296dceb21318aac44d62a2fe5b7522b59a193923e226625265b5923a8fa5b7515ead8a74b519e610da2a3b7521a5c5115353998d2e47470a0ab4a3cc62a968a0a24bf282ad8e83436f9ad048e83ac749f2d29858683434c48c8afa466268c56d6e3e14d438ecfc44919232b5102893a93f2d519e767)
(k 8 14 0x11945509116534959d6772d04fd265a2572d4ad64a1d2ce92629fa5a12345abe9648d2dba9152731f2e72dac8b3a44456e68b0c63f95f5303fd062b431bbbaa9723589d2023919fc3aa761d64615a08cea63b1a2d7e1123fab4318de674f691143ba975c59cc478fe3782551e23ba3459bc4f9fc46122a198c22d5a489bc7f2f84897c7f39d8c10ec656c8ce067284d3c32891318e6af518a0c54b9973aacb4a9a474b115a79154b61222b4133a4fcb6b22ea53a5a544482bceb233d89193b31a34febf3a4af47))))
(br 96
(k 8 13 0x44453cac958e950a3e2628d97e6311f9e9ce22dd15e0b0d64bfb1c56624449dd7c5babe362849ca7f1195879cfd392ca52c263f410b5d2a8a16753a6c3c97e53a98a12bc0af2ce3135d8c32f63afa9cc7118d8e38fd2c25cb5888f917e43458ceb1f9ec468a4453d0bf328a751ceb3998c8c4396a48d7e14b452d67a2966517f150f24cb54a5a7ab59c82de3453ad49ed5c448bfa1985123a2afe6230a6d2a67b470f916e7a28f3b5f89e9cd6e2864d4daaf96d0f2b3a8634e451e6211131d8ecf5313661ec628a3a96b634e67a6b16a4c53d16a73ac9e45bc9ed1e724c70e874f8719313c90f4b2d20ea7cd0e8a0b3715acf4a28e395afe032d)
(br 100
(br 150
(k 7 11 0x58c4a8f70ae9536a8429cb79d96c9e85f9b4b49e422d7e47a389e9cd6e48deeaf13d3c8b62549589279aba8a089a59ac134a6793dc4e49a18a54da970bf2a93d08e51d4ebf3686348cf213b39a5ca3c8dca7f14348c9b04acc67a731123c89e9c8ab9ef2ba9cecb627b412821329780cec4b87953cc49a0892bd1c973dd5eb5)
(k 8 13 0x11906357c74578b78cc6c8e9627482e9d30d8dd1429d3b8f80c73d4788f470d69757836c7ca993b8f86b57a5e36b516e2dd7a28679d663e4f44c4c62bd6b631653696b238c85fe44a1dd40fed2a1a471f0b1318a8962d53c96aaf8ece427f530a8cf646af8e84fce76348e32e5153173a9a87778d85e4bbd545f5350e3a272ba97e55e7aa70e6b73de5617e7bcad424c4730954bc6c6e93d3dd223dcb198c7b9cd2f2b5e8f70e65bc6c3eaa615732cf67f1d578aa831a294729cb1a5e9627f439e98c9eb8e3f09))
(br 95
(k 8 13 0x19501164750a13f88b15aa32f82643536a2c79a8d5f150fe578ad3cd47090a644889358f33d81d646799ed5e047231114689dcb532633f95c454c23ccf238d231d471a468d3688a8ea3c9c65b21248cf24903f8a94196823886af9192d719b516272790b30901e67223a3c8c2b52b8a8ad84b8cfe23a528f495a3a79a4659123a298d1c60d647459683fc8e727554a1c194299e46d438639d8793176312d36b8cb393ba398cfea704396e5a2231d4ac4aa8671cb5520d61426f22c47631123dd3c1ec88939969d52a4497d46b7)
(br 106
(k 8 12 0xb3a971b1bb1d4641438ece6c23948c9d6a20da21d6a75988acce43ad442d4b23acc49b2d0b3c067e29701a2828e034b2c651c648ec8e72273610fe1d54610e269d56b3196c7c4888fd2c47c658ec8c0cb6130cb6722d49696b1d0472dc71a1cc275246919891f46c51e728dd2e022d47181cec671986ae4f52328e8e12aa35b9d632af1524888aa46621e496aa63280a8425d2d3c891c552d369235483184f868dab58084f65a79163152a4b21992565a6d2329fa464ec51cfd2396a2a7913f278a71468736ad4ab8a35b8a343aa4ea25c46ea28ab74053a99473998967131b1898d8d2e638dd2c234254be73188398c4afc393d2c54e2c4a7a8d3d15f4ba3c8d2311)
(k 6 9 0x2b92e5546d452a44f8ea54cb40c74f4c49722298a45622334f2cf3151c544ba864394512239891a19ac24686879e88f92b8aa440a75f25b75439d54709))))))
(br 132
(br 99
(br 73
(k 7 12 0x8b368c96e9f44884ac7462a523a47498a72c93e890a242a69e98c6b6487d22562a748cec27e5313f299d52a2871d1639f9657e870c98c852c75121bac91b2648bd2a09eaba8615c2f9fb254e732624c4c9031d947364922dd2636f233579da3e9b)
(br 81
(k 7 11 0x17a9102fb654a365228905e93d0872b2254a5f05f295b25e9ccea14b112b2d927a1cca1d06568caf522952fc8ca560459bc7323cac506421ce57436c814b7d239cc37f3f27f2b58c7e47482d8e8e5f27e466c6225992fa1e3ead)
(br 57
(k 8 12 0x7d8cdbc90852a6c9ea565a4b6aa2f4fb4727a2f5833e9411856cc44b7d6464a233daacac5f41995ca69bab7ab84e5573ad6e8e4e547c59471ec569ba24282ab74f6f9dc7c3a97548896cf5820dd4155b1f1f88fdbc95a3f2d23f596c91f23f0525a3ecf57b6315a193551831f15a799e85052d8fa9422b4795a3f55179556560ead913ba0ab63f59132488a0c7d5a2af2b4b5924b57b3d4a84893f56c7e0b5313d4851212d64a64bd5391d47c870875ea3a5063f3d046b643194b1f57dba11b6fa0c855a23e27b2d6496c15f95b754a5d6aad914a9eaf52b43)
(k 8 11 0xa3afc24632bd0893767b111124c4dd224b4edf1e1ac98a6e8f1f1311f4f60d94a9bec65dc0b78faf52f632f91112ad903f8f97c51c6e0ea95aa8893c96d3662c8f8a60471fc5d8c1f63e58aaf3b2d247c799e856c7e0a9b31d4c2a2911bc8b0dec623e245b28b2f8c12dea38b71f14a3caf4112dd30b650e0614a8fed9022e5a5f2ae376573b2d97a7d07d4e49f94a892c86ca54ea37446aff4156a1c8628e4317b9f17a8fd8c6e856b654a14eab96cbd3ececc743))))
(br 100
(br 57
(k 7 11 0x4c42f6abc1702095bba5d31aacec7baaec18a15857b24482a7b57b1cfc4a895bb93b30aa1cf5ba2b449a54f712657cf67f1d0bd4b83d92e95ac85ea9caa90a4ada4aad1455569b2cfe7b1b155376a61b2ab8d9bfaa695ac8852f54504bab4955e86ed0d0b579e9ef2b27ec593fc18632578b286e6304dd263471695095ab713b28493b48939ea9e8721)
(br 77
(k 6 8 0xc1319c65b1f26ea4c2e89dcc69e2149e153989e52ab72ae254dd8e895216be55c4aa44b2b64366c65551d1b22dd7e5753319c697)
(br 87
(k 5 10 0x28641819d1cf7329473dc833d404b9c644c686bf20a909211614667eb73dd06a1)
(br 62
(k 8 12 0x549974a9432e9ee8511941af47c9824c4c111e8e3753f116492456e2f493539ee13d95a335727a256028c8a3cf6636509127a838c87b98c8395af46f6312e38eae484835091b2c72b5e8244b6b70daa70b635a5d264fc7b98c71d5c263552cb3f41a848d8f795af415c563dcfe931185ba54dd38c71d5c58cc62637f4ad1b41af46f4f0952457a509052553953d26284a8af40b1d5d4f162f6c647a38bd24d2e17b5338c5e84a8ad42831224ba4d6e5f16e11e614b845adc43a189fd8c5e94712bd3d4cb6a73dcc60b6a77182728b3194f0afe7f4e54eee2f2da9caaa7e9c84896e9eb73dd273b)
(k 7 12 0x29c479051273d989c4414be17cae04f23d1c9747818e771f1054ca4d4edd2361ba4946e7a19f2dac72b10b1d0be9dc7ea64f451d1b9ed0c9f91f475ba5bd4398d4cc617a6c97c573dc2f8f6b74189cc7c8571a544667e4ac98d5450e9f3f418f738f3ea1)))))
(br 95
(br 163
(k 7 11 0x464ba9b31d0f22932d4ad4a36459aa895a929eb04fa2ea7d26cbd262d9b1a0c17a6cac6832f8143632fab48ea32421474f64e568e87f14f2128c2864251a94afc5818cbe4705f219552948e7f0432c821a355a870432f85f58cae030b64be2b10d0e83b7d0cf3)
(br 91
(k 7 11 0x832334b4ec4285b06e8322cfa6cc5b1164752121edc9aa428eddd0f430a34194b3c8a92b6aa3ccbba0c6e305361077765d5526a8a915be9c6794391d287211472b52d3c428f610b2108d06126419e6106852f46f77126146a2ddc51e9c476305e8dd0620c2b05f41a8c462d85f49d3d3b3e85911d21ab42c95a933cc1b58254a0d0f3f)
(k 8 12 0x20ec72b05920c96e0d5e227674325614521d8c2c906afa1d7ca5afa7192120279cc417b6321cad4a4aeab4f1558892615a4320c959076108996d168679cfc54521418bd38e762df491072d4d44f55b2128a15e8db7c768623a59242ad11d2c95a933cc364af248af366a2232bfd8efa839fddc79820c6e5294543dde8661e56116931c613c8b49dde7609c3d83d5f65c9de9ca5ddc60a6ccb8a1276aa2f4e33ca1c8ea4295a969e276572775f1260dd077713b2babe0da2146e83bba9415a8b498c141a1e7ea7)))
(br 96
(br 150
(k 7 11 0x4adba27c366c683a48a3a02a5a5a1c4fc55e5663a297d1853191e752fa71a14a3a021cc9b95d14d65a441a8e8094795d150f3d13e9e820ec71f98c144ad473e92b13650c054a52c3167395cfc9588126e8f7341895d1cb72578b2c36920267d428d28b3da19c721)
(k 8 12 0x4ac14541d8d738f94395cf4a191e14d46eff4314347dd50a4fca3cf68b21041a86562963e46ca3c7cb1cae7a2569893d48a24a9a3ea1ab5627488d13f5b8a1b996fa1d24b9842dd686dd3a450d1e52cf64341063a2aa628b3908312e63b19e73114f5396e20d0f872ca52898b667f778d8719ac163b4a0c91b2cfc2c680a0f0ea3a963e55d470a72b686a3f0c9a8e33cecb3f2e6a19e6a590d2c748246ca3b17a51ecb43989734c4408b7b78ddb48dd142ad46d0e4250c1b5459f93f5b943a3a0c399314f50691145506de14e83166b227e73a1ab63f05))
(k 7 11 0x2864ba8f4b988812c43528e329523216e4bcac296862ea7321f0b1fa0ab49e93d4393d568a12ee0fb634b9055468e91988538c2cfd6ea3a0c449429f968146a55b8a2a8d0ea3a0c8c823d0f63cfa444fee260c48cf53ba0ab63e12ed9097a0a445292e15250a0d6e2a4a1a8a25e8291baa8ca0a8620d522af9f48cf656dd)))))
(br 142
(br 100
(br 87
(k 6 11 0x13da1cfc48c18d23399e844a7b2390898ce44489f210851f4c6b123d1c06bb1c64c6970a3cf51991bdc2793d4866257c734ba6c276c6063b9c8d161336348c327234c9ecaebf)
(br 77
(k 7 11 0x4b52513ac09253ccec47d492932d27b1bb185265abfa9b1c4b49a1ac8693f024e4b3c6d213cadc2cf3b2b29ece42254e4ad69accb6c65855917ea3ce44a8256cf2d16a935389563c6ea7312a22de486af2b0bfa9d1e5a54c90a4cb7126a9b1e36dd0952d9b23649e93bb48de2766baf98ec626259d754acb40b6959683d8c69542c6ea697)
(br 62
(k 8 13 0x1694acb4ac8918bf639ece42c73d9c9353944ae024ae6295969349c923143ab92354e565f119539124a9ce5a37497097554a6318910f7b99cc5552e5317a57531216ed0e765b089a18f7419314948ca5aa4d46464c5514b4a28f795d2458a33572024b6623de466e88ec62d291cfc92d2557a7847a5c6ed0c98ac606e9aec64717f6524289639ee639d8ab9ee1e4913792163a54e68518e2f9ba4844e53b5fb1cf7329220d6242572de873f242ddab88b2329106308d234f0c722ebe2326392f633584bdcc969bb432dcec25dca224f23dcb99e46b489cd4e93)
(k 7 11 0x42c8490a0c262d5a9a864653913f31cee3e177b39166d2ca2ce6d11d3cb9a86359cc47d12485bb3b49a9c41aae6c8418f711a14d9b193f364be3748dd4c4592e5398e768f2863554314e7b98caa91e53a989ea37314841ce7f570f713fb693123ea69731ced0a5a41b45f9ece63e95))))
(br 95
(k 8 11 0x4b5113a4909d2a909d8893b4288b1168553849ced8eb118e18f932626e9319cd8e760b6c9d4c4050a09d31b1db363a3a6c519b20db232e6a198c6b588a91acaeaf0b71bd0a889212b60274a94569d22233f5b45b67f0d224112598899450d1638845d0e42ad6c841c841ec869d488966461839f90dd590c236836341b64e9548d9059578ad6c90c9ca8622a894e67e931b211622c27d3d1e2224cd9568af0ad46b6409c86029e9c5b4745c44b3233cd6287)
(k 8 15 0x364dd1b212a8754c6447a22809b22028c9955e06d1eac4448833695ad90836eaa50e22280cfc88c8c90a22dd4886ccc41b3318dd5443a73191124c92154b7536b505954825b1f51b642c842d0db3215285943490ad4d90b58ca42a94885254310b2b90aa4fa0d5112b548c441e4b18e6915ac040c611d8c465273b48ac54e088a94485ba875484e63e4fc27e932a4a72388a1d6259024d0f3f888b58fa5b01026dd632466721528ccfd0a1aa3cac6732564adaa47c3992bb1b542eb1f95dbca6464d50de3daa4472312b375aaa388a452a48c54562175b196391c7e73191198fc0427f415181cc47c2a46184a36ed0e42119454c617e46b10239bec64646f2f8e6a348811a862470d1639fc7ca6a343b655a13190cec8c84c4f35910139a565a8dd8c4b4f2245014ad4d36c7)))
(br 87
(br 152
(br 91
(k 6 8 0x41d2d22484519221225941d2d42d5082a0273112224b283508590ba833cd36c10909cc484da83508a58b59ec6d21126798f3a393d36c9)
(k 8 13 0x2eaf436448d3c6527e8950b04718f32968650cf39fafc8c8219074b5e816506a12c606b82cfd434182320e468f6093f50ce348c6083db66aa751c7013cc274d630486835fddc2548f5e8b19e68f031c6ebe9b648733cd822542c663afa3e9bc384a91ebd11e404f34db04478f34db26ee9717a12129e44c14e648646a1082994a1cf4c64845acf6468f60882a42a10ca4494348c6a1433291305a9821c8cf32c6639ea3d922640b29911ab7233cc4c8c919263919ad7e464bd0a7912835088913db1a0cb0a7b2347b04a18219d483919e6bf439191d2bd12150879cfd7b0da33090c8cf3bd896e8ec64f47b242c34b041cfd130514a91c854220b631934310532d8421d63a1a2413c0ea83d1a1ec73d47b040c931d0d160eb233cd0e193230c618ec74335afc8f47))
(br 162
(k 8 14 0xe9329128f09b14a7cd2d425ab54448911c631c04f310520b972687493f02b70269cee692bdd364055738cab88717392adef7918973dcc76320210427996c64f5ee83125b184f6c687418496726591d1d1e08348e4229505243232bd1c135064fe4282adc80a8e1b3474054a48c44a0e7e87246f750b041132d48c91d5448ec2484ae4856f3f5093d112243439eedc4858279890996465a49199479a241f4ca80cf48f470fa3cd129713d91bdd1e121c093c216d246ce679a5d36c90aa90d062253553c9cd7e864867e48c135559c9d4589c7013cc2469fd8c4ed2cd64fc9fd8c90d2c8683bb8b99461d4c956c555937391a2c2c6c9919466b0852264623409a8d224ea64c8cf33d95c2192d496c614f219d4219551fa0e4679a1e8ebf)
(k 8 13 0xe9b792651c494c287a1a543e64a20c4ace64227ea18c8244979ca6a9b5ab54449212427b8b78dd04bc87ba0ce386d2d3613fa5841dcc5cd06296870da0c8428683a5852947ac9cc5b9ee83a0c944870e28721a3c8d42c1121139485126093c86ad2484e6974d848c9191e8f213dc083a1c856f3f50b241b3239f82e6a1a0e9725466721c65915260a0c71c064208350e73250b241a0321c39411b3251b3350f3303638c86cc564b3906b2387548c8343c868ebf2325b4752452a2544645939a848081b4ea2cc651eb56a89e8e52464a38cb780a6cab92da3896d1c97319c68f1434b490b944860b01399c6a160875404e308b23d1d7e1cd3f09e1e5261cd42b73dc1212c8fa734da5d933b)))
(br 82
(br 152
(k 8 14 0x364a31b28712196850b6506808d08d941d2d22b71d209143a3c4392e9501e5072d4ad2ce96caf441a020cca665a49a7474a15ba1554ae5af93a57abf17e4ca4627b21a193d286a72852229e586d29ec849091512321b7d0c07396a9cf22157f534185be5b4725a5fd4c90c8e562fc82a647901cd32a7429054ad434380852d6ea10bd9e92d04f41c6e96a714741a829e9230b5284f26ca0e9636495936a1aca1c4b5322153626543050da3f843c8d42bfb19e6c119d25a7d609b22d432a565fb042253624c4b73b594855f2aa48656994ab64ea222a71156ca55222234b039a14f24b5210e631a6536b50829cd0a4d9535fb0602c7)
(k 8 12 0x4849092192d2c909ca364a141cb44f622257216ea02b50614444b5ba4555aa33a5b2bd256888a9082439468980828e568924a50c8d23e44a8e42ad6cb1c958f93a62a55495be50196848cb2a1224e90e942aa642bf2024152d203112685ee4a83282829cd422b44b60259a49251d421ec64948fa430da3a0c1c896afe2301549112844ad2396a1df2748495475095a873a5b2c1101828892c761888506b31195863829ae755489ca80c463608fb1e82d94064a494ab98f11157b1be429b1163b6458cb1cf6220a99ec46aa284304e711157b1be411139b1d2ad9959d4e50b2aa4b3be58301968b711f6cb1c568fa4163e4ac7bd04ac9330550b045f98e931ba5b97e0b687330d055ad9639014f446e9e5a882ab41e6fa8da9ce77f60d0e433b))
(br 77
(br 157
(br 113
(k 4 5 0x5692e58d4ec1121bb94ec9)
(br 73
(k 7 10 0x2a5ba44a1c2c512a709e3caaa366b24c4dd88adc3aa02bf04c672794488904f8db75221ac13ed279236486ee23763b3cc49893add5bb2418c7944931554ea1b48906390b75221225aa9c96a422fe622932112117c940fc8590f0cf24b48f87d4c72721c0a24486be1aa42c8702aab7592c7)
(k 8 13 0x2c42ca920b6b1afb04abaeea48851625bafb2464a362da9c304d99286c9b65ab7167a592d9591b096cad83570cf89d930bcb7a75394b0bfd38bc8d852e635f27dfd8e15f60cad670b524424582371f860a5c9aa7182f71318894b8f8232c91fd9ca5d7e364c475182215ba29e62c996b1ec66312d6492d63863cb67a828c925b3d416ee4b6ae302aa84f3cadc374b61656e1642d9f52ec90799094725a4b4f2909f51f538105492c9e56e7bb0451dbb3e93d242466727d47f3e07d96a54304fa8fc86dec7b987badc13d6e57c4ab652ec91ee4b4f73c8f720a7b9344c501969e75a13c96cf5053df02c10f2446b2828d916eafcac7512ba9a7ac996b1ec673)))
(br 99
(k 7 11 0x16563d5f22244656a393d0f34b8f8a0997afd2c829119e94113d4444ea731d1c9ecae5a23e59f1e082494f397afd2c19367ada4e3763080cb51f6091f648d925ac925a52d5f28e731be5c2d6024b5921ec976cd552a4e49c98c2246cce4c7474ad7e16b112220da892d63f1b0a5a26026c885084224c622902596085ac6c57d4944c94538b796e573964cb4f353)
(k 8 13 0x9e8941d8c20ec679afc08996d1ece6c8d93c9e6c1075246be368a5c0495a03533cc25a6ce1cc64e4791b2b1a99e75f60879da496d4c1d31bb28a9cae5a028397b1c952b31d4db35f64a5c588d52c57e244a985addd39b1c7c3f93a24c89153afc6c448952895338ce56b2d6494b4f492c7c2fc96cf5068515952e4a28ed7a0ecf11167889258f846ecf9723f052fc3f925368335456a7996d4cf360a9c8d89d354b29b2c9a795324cf34c8a3b2692122d511b8fa5ac94a8c93045a9926086ac451b1322d5072d1be5c2a679d242ea0d8216f6ca0c47d06a4c842d5072d649e4274916a85acb593552c84eb641642ca75b248b54a992217437a3f6341b04dab7)))
(br 99
(k 7 11 0xd651c640c79ac3f31c445885ac46321166d9e88ec627e931831f27b113995309c9aec71124273242242c92c6c24867a273638ca4e76a722a444d99c86ca2258e3e9f94c90a3e3267e732b88fce4399473f2084867e2d50520b39484f2731aa5e82b6ca8f1606c8dcd6a31156c9399ea427311b6491b2c57a21c4feba65e73638894ebe95)
(br 96
(k 7 12 0x15cb708320a993a50a15c909cd42a7246cb890d0ec2276a73cd23a78d93a4dd14336899429040e9b2a154e50d3c59d21a1a46748452156a8904da41b483a0ab213f41d3e9630f4f91c444794f3a506c582b3614795950c14e92b88f4b8e95b8829d2734ec39e5c2096274d852b1055091b9d831ac6234f53d4c50c42d8d4e2c6a726831a3ca88c639a9d324ecbd1239cc46be28a58d3918d6b112f5073d)
(k 8 11 0x14671e8450a0c448f9538f9088cfe96892791b4849cc7cb2b50ba889f209aa2b638c9434a88708741d3c4d67e8dc65bb67111439434ad2db2bd0732b8a15b93b29e13ce68f9219da4c90a854e4fd1b1169f9258de5c20d2a484da4949ac8637610f2276a78dd3c4964224b63cb84d1d21b60a4109a89b092125c9d942a7a787ed217b054ac3c8bd4ec953f14e2b93b25ebe29d062561b1ba992116f1b27e29ea78da4c5451b90cec3c9199fa36bd0f99c85be7cbe9dc7e7ac9))))))))))
(br 123
(br 107
(br 92
(br 140
(k 8 13 0x2f451d611c28e9bee67317357a0c5252da3a1a102afbaccc5e92fbb961147b08df7316722ee77739a5c0d8a9f475e9c273b98319c3471bc4a54717b393694148a06c7151414288151d7a214bd167958bd5065f733982a6834923a8541818d32184818ea142baf666dd1c221c479ad7a2bc8512e51d1ebd2ee6e8cb8449bc97b98fca4b2f7742dec1bc97af8571bc2257a97a3e8cc64741337337a96af284509ba5057fa5af53e155a8d040bda8c96f747087428e16452937d5e5723)
(k 8 13 0x15f6128f49b4a2418e76970891244495795a3e93231624b9512b4abcae472512e23e9212331aaf2b8a91512e9e82c6af854fa5723928a0abd2d86ce45f5f655d339587da472b8a8a4831a5d5e097a2e1425f2b31897c7a057b631bb3309f5a93d4ad5e30a9f4ad7b2392893a672d12e1074b44abe1b29040d3e1a7d8458bb9bd0a57c344b61a4b4b3a5edd958225172f4adf673b99291414295e14b1b96c3429a971c8394596137496d344b69a393992d53442ac2a6b74c72b045d3cc695beea64b496886cb4fbb4a24bb88923cc64b4fb4184ccb56aa508f2d8d20fabd4882f4c68f08f31906a542b766614142cb4a9852a1551aa8b992d31a2692fb2f6438e651434b0f4d0eaa8dd68e089bda141624298e8e8f072872da2d843c9865266f66fabcae4721))
(k 8 13 0x24ab148448cd2e11233284b512a986c442572392831e6549893126dd4d95b255885489b1233ca856325888c5c8c99024a0e464c84189b2350abe32cd0a992491909232462c36929d133d2ea1534984d91d25124a55b217d848e92891bb2924612211d2e896e85d48ca9a4647568a71134970856b748b50c865637463d77919f425dba2af23246970d2dd4789156ac49993350c845069e12f694a48f246a111d91aa4cb110f64b92906bbbcf4ad149abcae46e1928a4a4b230a7b092e10b490c635c9646e118f034a3a6535c96461268508535a4499a05ba25c40b74fa09127b7512a9049a2d4e4d4a74946664a97a4e2a46cbbe2c4e8912749b4928227f1f2591a8632bd))
(br 125
(br 96
(k 8 12 0x1274d083bea8f1d047c852624c5f4531d11d99a0d133d09f8c73349899d1caf2e663e6693093b3d249a2ef3341c6424ce6216c69d8a3dcc63d022bcdf639582beaf2b27c27d0a5b5276799c9420c738c82266632525466c6630fa449cd7a0839e84d8e7338c9f44ccc62a66339a2526a724609b054e429c34d95273d9089fd655d59429e7e932b653af6322cf29076959339da140767fb3a4c27a738c9452773394af64aad081253679292508f91c769208c9f4fe36c94368abc64ff1d276c9923bda662b54dac92523252d94fb2142892a142fa8992d3492892a0494976fa91c755eb9)
(k 7 10 0x26c4dc944a64aad112252ad126a792af44b96123e8e23cab92b49d1f499195b0df4d12ba4c8c25e8e91af4a192ae448d5a8e94d2eeb3a5e2b68e972722c72e2c6fe2853956c8e4a246a114ebd1264b821efe9309dbfa8646ad8cb34529128c889498adcf49ec8c2bc47f0e4653c4cd4e739fc654216536db442af444a471906d2f6c255d1911f4991c7572c9))
(br 110
(br 149
(br 94
(k 6 9 0x12119248d0e26691b044bb24e93ec74b1a76cb83fe2d27bf8850e6971554a4e67fb3ae4528b9298c10975cd54c60fb1d11d64a94508a22838f2dcc99684a44f8f4bcb73eae4e6a7)
(k 8 14 0x1410d2439634ec4b8acdf5292e9514a532853ec74bf9d259e764a42ce5d204ff1d091ca4fa46499d9eb29942942b90fa749591bc3f9230d66f48c7448859cd7594cae50a2e5428307da985650256532b90d38fc87be8531cd0220c4fd32735bc750a50a9c4cc7d3a459ec73b348b2c34b39d35949d3b10243a8e2427306b20eaf335bc750a50a6c3793b448734ecfa23a8516eb388c96897099a66b2855b850a5b673f9cc5196328ecf3b5c890a84286ce1b8a106b15d6e2c3673fd64e610b8f0fc42942b7a7ae42dd493482a37da7ac7490d78b0de2e56f6742c742b321476932741839813d9d2f0a5c796f539d96c2e61a5f452e24c190a854ec917274a3a1833f5eca0cce522c23243e902b9a882dd373348d83290575837d948a8a44b3b06b319ab8586a7299d8a8c665a305253a542cd))
(br 83
(br 167
(k 8 15 0x4942c9d22e50527e1f489146531d0b28c9d3592e89b1211b67e279cd6e10e5321a9d9cd02851325ca8465c86ddc630b6318638c9f44367e2049909f5f04f2e90377b3a6c436a62dd539fa1e3a930e61825c94b3d17293c354209916ec18c9f49ea9526c910d4c8a14750d6484945bc35828524a132c186a4e521fc13260916475ba0c4cd2fb992f4ce1a938cb3446460b24e9049a3d82878e8459853fb254a1251de144651651045a04b7928738c9f572bd)
(k 8 14 0xc993c349f844c35928c8b1cbc93a2c232cd9792193a7ee65543264f0da99cc1274cb050a30419a7349e7ac950a0cf3039a4d120b7b18e6938c88cab240a144cd638ca4c2e90250c9d220fa730739d899132226fa466b25d2b2818ea141ace94084513d32af9334feee49676934d87311d2e902174fa4f4359d48ca648ca06b2852857211d49d130d15950a3a08e734b43a642a124d4a2852d5ccf4b18c148849ccce61cd731964860c647487f64a9408f1ae7b273f9e60a296cf42b5025bc9499c64e6b95e89ea648ea1ac916204ca4d829b868c9126c19eca458d6e26ca89ce5a0d73f05113d32c9009e8535a6eaec149c659b67))
(k 8 13 0x28414c635ca048c9252af191281294649f57becfc3ad4d0e93021667778c82af51bb8a8dde7a850a3d261b27488499433d5281fc9983e328522a21642a15cb24909334964e192912944488cb052664881325224854b7724248a4a8cd1c518592a526878e854cf44a503251460a78f99c6572bd232040d5e1a8524ce912719a795946449d3f7312742942833cc499814a4fe24cce478a3a3c51c6749c343391f8f31893093204e78110a19d27290ce0cf33bb8935b8ec285067985dd1f1d4ed264fb390d4851909c24d1e4d4b124ccf771e649a1c8c91901f4b7571bccd26b79fd3d829b)))
(br 116
(k 0 0 0x0)
(br 134
(k 8 12 0x29d32cd08cc1401cc154e93a7ca59a24ca4d3c53d061272953c164ec10a5a591950451cc7c64c651c8992abc20e82a56096950412e63be97745abc3694aa16489f233632422391b58ece8322a4b8834cc94a83850fe99aa58252dab4f4d8d516c96a426684ce3b195058285127909921ce32a108ca142b65a42d4ce6304d51778d8c9b1864d8e32a141d6c20c419f5826a8591926d192a514152b05434f53841a528ec6426d2f410a8d649fc865ad51575a565a782fb3fabd4451eca4ceaeaf8e94f18552a844d9852a4d6afa0b0415f210acb5643b92c8b3a0c8f37b2656b9)
(k 8 13 0x40ca459475948319ac539f43594f3d4cd6455e7e5d45bd5e660ba4ceef6701bd8c3590333abcfe9e29f335245957599d5c998bacceaf670ba7d15740a3e571d25220cfa12b8ea051eaf0faa10fa508b3a8e731415b9454feb3630af285833313f42c8cd659c7510a214af35942994d8851429917a4b6b25d25a5eadd4ecd00fc7a8e4ceee1f491a7ea110a5e97f22a9fd9c460a1369673fa14e665c216477f5782f62a85a79ac53caf31a3e562ee730e6bd0e68aa854ec9))))))
(br 121
(k 0 0 0x0)
(br 125
(br 94
(br 144
(br 83
(k 8 12 0x2d44f56b23064cf56a0d79e9e516a5027a6531a5e796ba5c21a2d4a59e9f424a1267a7d459959207d45b249eca55ac11ae1576bd54b5918bf224ad35d26b113d46423b3d44d14ca15b3d528515173d3352a089a694a8b25c23cca52b064b0913d9388b15a73b99570839ee7c43dec95852cb55a73a9c7c2628ca1a92dfd5a24a73958892b63a4ac8366899c7449ab57e1168ca0c8c9129312b25b733d95d48c93449cdae85)
(br 107
(br 88
(k 6 8 0x3ead457a541cd5f2511f2d23a4a95b4b459d53d0c76aa2624b9964a9329a57c5f546ea2bf8b2ae546bf538e8aad5e5b23)
(br 73
(k 8 12 0x1b4a548c43899a1c6713d9c15e6623c573473321873057e8e66570d168e66104959199c2753068f0f530760be4cae294ce04add67a2964a655a6868b031d164623c494a6970a525ca6874281ce86bd98c63e868b1bb9e97f99a4613dcf98d931cc17d4a525254ba2e8753bbd5c5dd6d3292a2a7315b491d250a12abaa9a432862b6ea2a44a9e42e117874cc87774267a0855decf3386d3cc390616598c36fe22d4d219258490d24b8720d0b27)
(k 8 12 0x23222d5b77052ddd7222d5b2f045b27434cebe848bf2a24a95b4d4c50a32442a94172814bc6464afeef2524612f3312b2312e17bb93148c91a5fa326691ddc861ec97095a8c8d0b0d12bb984fcc4979995b4bca8d3c5ee575f919ac44495c8e3a5152d978514ba651223ca543c95e1746320d16a524605d45d6cb9328611e52a1e44b6868b5290eee1066527a95848be8a545c3448d7203c98d724ac8e1b51292526d21174929f3164818d735191c750a89)))
(k 8 12 0x4654f0af2b27c4287d93b244ce7e4fca54986d294aa8868fa1289ab96724649c74aa90995a0c1273d8fa449f43856eaa94cf455d4d91c74554a5bbc364ed113335923123219174f0439599c08917c3e45a4ece2952311693bba450e29a9348c670a39184f08b2fa1d26910525131d428bbccc10b7f13a4e4ac993afc22e9e24e764fc6ca942148349838ca4d6c1339251722561a92b652e294295221266d2950abf24a1c4894984295122c870d9192d2254ad943891d544a509326b73d14a2189122eee2e489246d942c3460861d277318333328c9c1c964ead)))
(br 132
(br 146
(k 8 13 0x9ed149ea8ca2a9c51923246adabac428f2356b644f6321254e28f7b5f89f2fd1224652b252a295439d17e32542cd28614348f6ed728b719789ea0c2b69aa393841dec91af6631121254e8babe0c4be329e8d75f858e7ad70d7246f6bf11a9517e892873a2fd3d157a3cbcca20445c8c55d4e535236b98ca5c1d241cc375154e19aa2a9d820d7bdd246bcbc66a5f570bfce98b669a72a3951aec5dc65f4791cac297062dad93292315a55cd932dd5835897b065a3d1435ca29dd5e7a19227b4712f3b1ba9d9b53)
(k 8 13 0x24c17b6bd265f230d141b342472b35f0a25f110a8b5cc7234a848e56bf8c813fa8d86468d2571956d1452829d7f2ba288329c418b11834553db55a1ae6d1175706ad1dae5b6565f0da51a0da2354a3d7460cac6854f3f8c8b1035d0b85449425d4a53eda449e5783020d1e5e4ad7e65a4cb4256da12aa2c8c60941516472b8c8d52544192b50d2b23689230d5a38c1b5646b1111a686b8d5a3cac9394e589128b91afe931d13f4999252453a9249b489314253b26ae2fc9fb243055a509541831f193292ea5623e9217c498e6a79f9968a274aedd4c2926a31235312b464ba88d152a20c9529c55d4e2b7272a60932949ebaa7c6b244495d0e6ad20d4f630bbc7ea62e72713fa9c7ccf4711208315d2b70a73ab8dc22ce64953cad4b3d))
(br 150
(br 136
(k 7 12 0x99d9ca71673894e67043d9d7253a7c0b3714f93348daf2f0cd5385c9663a17d632c6a726653523a993d95a1d064f491cbdaf5707936468ad4d5b492f4f4ca4344713a6c96a285ab692326c86cb5eb65c9945c9332326c9c52533887087b3d8d064bc2a57f696be8c862946ce8c2fdb21714e464d9d1b34626c658db259e6654d630e6b1d14a8ccc5cb67722a4d9c6994b21132f1128ca9c44afc44ae50b47)
(br 142
(k 7 11 0x93afc2bb3b50d1633e336af1fa9b66930516c74db388b3234919ac8aeb53149bba9ab4a8a54d9d264646a969c8d24a1969337232b097bb975b494958e9b6713d1cb4858d4c51c895f8d558cad72306b105fdab9fa3afe9323)
(k 8 13 0xad28e93a5ed72a691859d4b3db1a0c2fd12668931af23c9856b04cd398a4cf4bfb18baa9c29d1369282b95244b451ae35e5e15aa79f8b3aa36917f49a392f334af25ed7098b1aeea71779e99b5719b4715535d4a919675268f2f1bccc2052393848d0769a39264ea8c978894ad724bca3568791ec6b97c6ba257ed90ad9f895e1456ceeae2ce6725e8310e53912ad4083067ab3ab49eaced74992f25f4d25c4f54ec112e6085c9fac64fe6658d331052b588b1d5d439e827e39ccdde5e6505aac44e1434ceef2f2873d2fcce0d5a1e7cb56b88928d2f157b1cf50769145274d93390d4acc141b368f19)))
(br 159
(br 134
(k 8 13 0xbf06750848d257e4d0792672f6099aa70915f824692bf2681b9466cb24be334d9388794bccd538a2ccd2f2c72727a1233dd0c8eee30448d22933640f297a9d826c9945498212abf6cda4255222fc1cd2645a9d92cdc68b46c9333668e17ea90794ab642f88b2557ecd648975690c4a8551b3459584a9acd94893d544a8e9494aa3751113d8a76094a4ad176e2c74956c526c699d9c3545f5464775a7851419cbd4ec11514ab64ca254488889ed2ad928a464c999a9d9a591b25d465093d4512544671ec896cafd2a2b5721ccad0e624c669cc6f450568cd0e59ccd39ccd4e85)
(k 7 10 0x910956c99c29a956c84d19233a754228e673254f45123a6947a283368a25f23a6d1cce5155ad519a3352a6a8cd29d6aa2cf468848a56320cac94c42ce67a399319a2891091d1cce25523556a891312c951c4a89328a73a399c2459a8711f5a91966b442450ea3afc64b6e0be47ce6c12d4ca2c719059584e61cec6c966a9e7b11))
(br 147
(k 8 14 0x3257f19349a8e585934904e91287c1887b393da39494cd274d24a9e95ac12ba60ca2ede9227b49bdc8c06cdeebf45989231834528f25a89231526cd246ccc4529495457b918d9989644f69213a6cd265e31f310a345c8eea43c68b9a665f04f5837999a9c66a5e255499e93c4cc97b66620baa8ac153cf448afe937b15a2e6c9a49228b02b58293a8889064b054f3d122bfa4d9eee4bd4d0a3a9a51dd6fa5d5452fb47b4cc435e9e44891d14d95fd249585397e7b3050263cc117e8949899dd68e5d451a2e475142858d474f26224ea2a6ccc26731bad1c518b2cf49ee04a2d36f63253f5b09e9ad8213b45355422a54509f2f6b82168a17db37b116a694b675fd244ce5e514c928aa5c18a766c96c30d)
(br 134
(k 8 12 0x730ce8eea6b3a1c529263343067a127976684ce6274b1aeec1262438c9bbb346ea717e2767a27a5f8bf21d4e4659c49a2291d45122cf4552b5c5c51d2eb530a5b4d9d0e2ceb94b8d92ea25ed3671268892e98a47516bd3c57d4e48c31ab4c9bb9256b85286713d93771925254588da6cf2f1224b88cddd4e48c9e2328eda6ce2d264c7523a98546ce9eda657572a251468d459a5a56312591d44538a7398c12aa68d44be54d2b43b372224ad914266a74c19785155192a33770f25153a28b972c3554b8d5609454ad4b69b39454c458597306ee546632514d19b31546f65a6a614e5c91369306cf1d14e55498e5ef61e555a9c8eeb47)
(k 8 13 0xb39ae33da459ca3a56cdb0d143355d4eac62c6a760cf4ae8b195f5d9192f2c495a8a5dd6daea9d83252c2bc9b25846b9342769298a5448a8e6bdb451e32a9b368a0d71af5fa9c8c29ebfa3041b5c608f252a9ebeabe34a2a5eabd867a35c4adaf5f25eb3d1c6c866d1d426b8b9d75534c4c1dc964918d9328bf29d9b611534bd67328a7668a4c8c6baaf4dc1a164b111aeabace1aeb1e443369e5d68f7b28e9f119b49192b58367ae8892e5810a8cc5aec08a79db24604b1e5d4e48d316bc444b8baa4ece2ead79dd3d5716140a22ab8bade491a624c42fca32388b256949d1ea628a872cf6555ca88d79887360b24b394daf94dabc44989694c6a20e6a760d1e571d)))))))
(br 104
(br 147
(k 8 14 0x13949c849c895256a5848a580901b0cf448c4aed2276c2a5668b519a5a95e5cd26a580cb44982d522939e86915a6ba4c348d729a9149afe12d514929f3349963a3849b55120b1a4b5490a7a19b61578b5356937b91c7448a1223b09589595a92d2940df7f9f94d4eca6c84da4f52151d415354a53646931471ae9336835c9f7b4fe46b10875489348846a8c6a90143aa5624859289c58891595a4b4ac4db2d122bf89da46b64f5930914a139230ce266fe93c98a54c6f2cdb0c144057e545475c9011aab926852a64488a580afc4854ac94984ac91324bf7f1935b50848eaa4cd314fe0acd083575216488366a955f0d)
(br 107
(k 8 11 0x1110950beb12bd3a2eb3148d6b1d13a3542bed2a554c3424e322d53d888a39b4bd8d5998af5acc454ebeabc8e3b391234aaae48e0a2442af2349ac5ab0913148cb15a8578af49a961a2d4a1cec17e8ba7a4c9785e5126d5894a5aabe0b2128656c63919232d49f14b6799854b544156229458b56d26d0b16a8d54eccc26c3f358d227c086a5b3a1c9ab5a3813552d515eb516a3d91258c8293c6acac6aa0b5391ac6af2d)
(br 67
(br 90
(k 7 11 0x105129476a6b3a4c29e3b54eeeaf28eb3947d194d4dc440ce41cf62224cbec45aa093a3cc4a9c8e3b39272544afa6a0a44449cc424eee58c8e3b212228c8568ce9309b88c0488a3f5327288df67a0934f4cf116a8af24291a4c90a461aec71f82cfc51e7e4e54a1471dd2459eea3d8a952c049194a7133821c8c4049b9f93fbe824cd73fb39b55a09d3da6c55e562227b296ce43418889ed3f2d)
(k 8 12 0x424254a599aa46a844aa54a591521fc862999c23447e7ea58288ea3e936aa4454a3a8680b3d9642ad26a9494869418b39fd5ad596ae428e8d828284939c8499b65a596a84ec8c4583f8eeae425218f89ca324d1674649a6f0e24649a934165a6d56ac43387b4195a09d41abc2755e48c5f49996aa2ca931229d121595264ed4c888569233f8c856a4e437d26619d524cc9cc66471d1260d6830693699d5e06d348abc64a29356d352a3276d142498595897c27f194255a1533f4863e579b4aca467b82888ccc7f1229312142526ad0bbcfd2b808426569d41abd4acd))
(br 163
(k 8 13 0x14d55c4fe333b0fe9b2922ca025f0bf5288b2fdaa5acac8ca0a9c92306b39cae5a07a4897c98a7f5348c7f1f16a334b53585acc45a97ea53f93a424cd2d47e27466cfc66ce45c89f5acb49b1106690ec6a894d1aa82c8e12256d5098b54da7f33498ad65a20b0917e9116235b34b59f9a44493a2328eced6a5353117c63e76bf66852a7449a0ab52462f8519ac935fb367e4648ca22cd16a16b194459b3d1499ec76724fc7f23ac9202545aa2460a8eafe1223e7f0ad2954625eacb54f2b920203d166667f27e18e56a316d51ddcbe2667f14ac7a7e30fa395a8e76bf2c611c9f3987f5fc49a3e76b59695c4e53f369232670d12384c15920a53f90c2946a9ac219fe665f5f8b1cfc6aeda5b6c72d08f90e4624d4a7314d2664cd273f3682a6232b52a6d6a67)
(k 7 12 0x88ad4359266d4b4446d244464a4e424ad2f96a942924d5a852cb6864b44d87e6b1429d998b520ac949cfc48d26090a2d2d4ca12a53f859578518d53ccb486c857208347a4c8f8f6529fd6a5ec5ac84528bba96430d16a27e9ea4e1222417e7e9390c159357)))))
(br 134
(br 95
(br 147
(br 73
(k 7 11 0x3322703289f277314a1029129d83330a3177bfe4e473f0af0c957f14ca164a4e7c609344155e6513f32292374883ce7c9f95e4d4a84f3273f14e48b05037b177a28515126093ebe17c279f8bfd7ca4dee461fd2126265246e68b)
(k 8 13 0x159535759fa92850d6406d32d06f29347429fca4a8e526ce9585dcf7ab9fb6435827bd848deebe2561b33f6488c3fb395f1bc1ad5e6c8af4b4d9b087b244accad0a471474299a214cdd789facf011b2c93d898b652d9589ec621457a94489b34dc1a8c6c852a1c7f0da608a75299c6614736d343ccc49e28ea4a1419ec660b64c65cca5149429b2c1b380c1d0a06a2a3dcc5364a3f2a2a118264a8ed904f408d618129706cdd7c86af95cccaf88fa394734a0a2525fc9e4a4d349db8a2a7b732bc4ab64ba8be508d5147bf93c64a8e6945d26f629caf4b41f54d48993492aa5c92a122a88d500e84489924fa4b667f23))
(br 159
(k 8 12 0x1336ceac134de459234b4ae28c4886f1b279518da5719c48c48cccda33ddcbe58c2026342922244db3312db181e4856ceae66674dd1cc095a2b426a9a91a388551d1115e6b222a3b64660a5c3cac25a6d3668f2315e19ca3c05521b2cd147d5d9cdb33218a915348db28b2220911ed5240ccc4154da3c8db3ab2981b667012b5268707b48c5689e934291148d2210e852229118c48a4d022925f12249a1d16a7)
(k 8 13 0x15e21ece10e8bbbd0c2f687bb85352b516bc8c59d87439af4f17b9184395f87a1cbc22d4328c2a62845f2cfaba19b4861ae9350d23459479f2da5395114f770d731aa73106735f2f23928b929c6c99e8763a3cb42c753af9632b424775a7d4c2c365afa9eee2a4439b2a8d3c244af4988704295e952ba4ea63644395d7dae0f295129b18d7968526032dbba9426ebe244bba345f14a36a6ccec1b3831a147f0593690c31a9ca9853ddcc60fea52541e5b26d2199c132434a8b39b44f1236c892cb4da43428934886b1512194a6f54b5c2036952893a98a514c9307f49d4c5dd4b671d8a52a24c65a4395a1c6092b18c6a8a8c444c6ea536a2d94af64f25a453db323aa826926c10673f84d548db2d5297e8f33)))
(br 96
(k 8 14 0x8927d2b10a52c844193e10596d8e7e1ac96c1432502cd9984ae4299c941e666830576231d2e72b99838cfec66d11a9f2a6c3967d58e65b4b4d06c625b639f831a7f6717d59c9fb6a4b0599d1cce474814ba6c9488cc14cd17d9394a1ad03211068ca525ccb4095198299b574288f19c41a4a139252b891504ce6d24e49c768b4984f9ac49cda24d23324822ec85b2ad22228e959cd0a214a590873073a1d5c8e95a934b60a25a692b439a153e294cd2eea18cd28f9f4997c49a224f86924c6696467d7700a1642731aa2c27f968ad0d527c8d262472142c9d16a7)
(br 100
(k 8 13 0x28a829429d1529484e99a6d0672bdaea9b4a94669aea7853d8d9f4143354f75a3cc4548ad6c8af508a766c8c13a48a6e2226db22b409ac2c8cbea11721892e70a5f4589597c1b25f509352b572b91907350c8c4e84dcce5e296536733888a541ae8a2eb114da7424eae1e44893199a6e2212339d7c9145b354f3f0fa53942284ba5684aa4c1753aa1548af28450a5422d2aa915e2b5264fd429da28ac9842475745a9caf17b4ae6227a8b529659fa859a065c6a542e93f6689fe252aa112aad6cc9c22c45c94af0d729caa112d729ebb11529250b9a2dae538a52264a9308322ca79e5aed92ae5395b48daf114a866cfcb2a82ab94e8b08b41a4a13fb29b4894ab655b21)
(br 92
(k 8 12 0x8b11248eaa952033315e2250a2464a9ac42a2666a9052d1cda089a39b479ac9230a5b3cce5f2d06b428af2b45795142837a1552894a844c4444a154b210f293a7e49c1a444a16ea5a53fb3ccea21064cdaea914951cd60d2d72b5126d96b545de9a888889652112e459168a56445cbd2142925154518710714ba150e8b27e8c92d929b55a08d4195a2b67e8b07320c41d650e4045665aad979b5aa1af2b0f248eab2f2aa4392f430a696721d8cafcb840a8f4d0d754c8eaa0a7d46eb4713e9735cf3332b2218c6a8c2cf5521a16a24acbba255e355251aaacd34f32714d53d3e5441aea34f5693149d2b80cfd2ad9)
(k 7 10 0x872ae4ce4f2b13393c040e73f4ba6c9687f5084b94136a4ca14c89194497097aba542af3f499b6321994381d88e87919441c6ae2ea7132a5c439550de91ccc53e473f4ba5498898d8e6690832a57319f9b5b2ad)))))
(br 144
(br 102
(k 8 13 0xfb2504d3264b9964a9b093c957e544612fa146853f81d9fc4899d27270da4886d294fe1b5268756a042450e26292a4e4e1623ecc432852d5c8357ea725085aaa0a23491a2c654e264206a649d7354c9b1f2460df0958a14bf90e414af8db450e309324a654d4f29e970da84a1c9cc9c7657c38871186a7093254e9314a24aa533824c8252cec389cd2e033a950a3696411ca2369c50ed956a2c4bd1f538ab8978fa3aa74581055b4d8483267b1113d648c94255a93019432e1d17454955ad95295712f5159452b64246ad6cc642ceabcae3259cb532452b6450db3310c26cc655b45084c454e14e43ab447eda47d4e6749cf67e47caf0738fa9c192a7151abc8ca224a4cb24be32464932ad52a4c5290e61d2e19248cce5f192339ed7e1232ca5c2c8c2a556b66aa95)
(br 130
(k 8 11 0x475029704d92a32a7232939512248c90a3f8634fce64d539272053e2a71f23a8514f1d94e9345ab4609524a85ac641168342a24499127d10a0da85499b210b1d44a55ae12b1d089a987b29489be9f54e182892a71f0d649d5744a145a8da29c9fe9c7e1ae8f29f1e2d444a152a14ad729d169356b246091a2254a2943fa1cd710a60994308c126a444486360a9d5a24f2554931324d72328d23e29d0a29cd721d26ad4589dc248b1ae93a3c938235b3232f858a1446b64f62351d10aad44d5454d5ea51b23394d4899221436ced1f56cfd2abf)
(k 8 13 0x9ca823ca9a0cad796b642e4d929e56c1018c9a673f8489952a1fd02bf029d267d458d94ab244a88122c40a46bf262c108998b250a10a950da98a468b2ae98b2453d3142b0526116851aea88a3087a082bd0ccaa545b6432844c250249c93a2424cda6545afc116989fd1210a0ded76ca2d4ac90d9939920c6478d924d4b3b1272745853ced2715f4cd4e2cb7d939ad02c192842a2c48c35c821b50ea545b645388543889093439ae6d45afc94899a14428ba735393f2053e674539944c67e2a654caf7fabced16c196ab410288a471d4b4d6256256af36d34ad1ae4093f2d6c88112624eaa9511e14f5f9ecc49e815b8ba8a9c3e9ee6252c9592474970fe33ab44ae5a2b63aa715a29d679680ca793997197a9d670a7b9a672792a7d82b5)))
(br 149
(br 74
(k 7 11 0xdad91b2bf1b2b51096c96b2314d6c8a115ad9648af5fa945a8854453148d92245095fc744651d4295251d276c88ea14919469110a319461112fd1cd791c24319091473f15c67a390993b657ed5099d1ca397e7e49e622bd4a27eb3a1c5367f4710256c9cd64651122291abc91ab53a4454355c18c9fa2d7e2fcae4fccf4712580c9db222237222117112693f48cd26306913684b24f6529cd4ecd)
(k 8 13 0xc119249451e4ab160ab44b5b26494744488c951d60ad460835d12991016150a29b01a29b57e2fd230a749d62c10d76c884e159260a964a3045f98230414f4591afe3e2c42268abf42ab63a6349dcbcb106cc068a3064e3667221ca314748e3ab196ae46b94910a214df453649392d6b9b4c605689d1327518a7d1e46bf6a849cbe2465197d5e5719c872762ba4e4fc11ce74749cce1238f836ac50a471625343ab449d4606d9d8be33d1db224633d1c8749cfebf0e62b9238e841e153b07e8e906593f93f1837114288d7522a766a2c28d9a475721832508366a67472843f891c950166afcce23ab911180942cd0294870166afd0e4742fe3ab90b591c95aea9))
(k 7 12 0x874dad43288151d115ab0451cad29e322c699d1ca749d930515d424b592895304b58e94724652ace2a67b244919162832d2ab33a9d1d6743afe0a30459e3ab96a85092a28b3103d922674acf6222554528e5d5638fa6c4cd0e2c36393afe02cd09119e22d52ce5f92e25c49a1ea610e9ea5409143d1d7f4991898a7ac904e4048086ea3b1a46bf93c167ea9))))))
(br 124
(br 147
(br 100
(br 82
(br 95
(k 8 13 0x60cd49fcbc60c94b290daf8248b77bb981bd5fbd98ebb1108e3fae44e97a11dbacf86bd4c4f49aaf84724a2689cdf7bb98bdcf48f97557ea725ae8a30bd89cc67f56cec0c643246be244de12218cff7703b08a4f13a633fd7d4e1fd3f0b63a8453f8c6224913dd7c5084e9b47f269bc8e24b7b127350b65086349d4c318ff7713a16c93318a1369bc2851f5f06d1bb75a992d52447dd7722bb69bb8cc056ea635770b66fa485b3164e67abdafd442d847b049d368969b49693b675a413c63296936093b7b3f915495224d13e244784d256bd3f93b52c26b0dbfcfc496eaa5d4d2648c5b5cc318b73b12398af4ae93f9189d2469693bb87f1073f9787517a444bd3a8d2830615e810f56bd3a8238ec4f349fc3f98ebe354632026d0b63493d49d442d84493c2da772b3494b09e454c76712d86d4d279f13a3f934de37)
(br 81
(k 8 12 0x6892d0dd21aa63e570d91a72210a71ae91c95838d9c4e2fe5663e57418ad1161a4d92171e8fa0c8e6f172302574198f54d2be988929696cc43792b2e44b697892bc7ea2092239095ca2c106473795b05996d4caf2bcf97c44559af84b4da5ae24afa16624b5095693f424c1acf2d6c8af9b416c93c4cc4d9049849b2adc891f23f811064f6fe370bdc4a2c2134b498756c89eee2a424ce4215168489292673b7085458dd4f5819f838a5a6c92d49e244e59d3f1bdfc2778f08922d7c9e45e6eba8f)
(k 8 12 0xd74c4989ae56f6f9f0b197cb1a9f033f08335e964c453ca7d8f130dc0853e4ad74c49222c7f1bc37b5c53ec69da9f378f07b86816f6ecde4cb4a5b632382ca6cd73361b53bb191cde0fe41d8c1896d4f671319293a24b313e8cf9366322d5a1263726389868c4c3492a1ad70fe4c50d27d9c58cbe58d4f3f1314373e8b978a4a0298cb4a78be5246245f4195e3e53daf252ba6f46f0da58b0c3442aa20a720a4d827d25a14e715ecc41f57a1bd0a4dab67a7924a88a0221a6c97c849b28f548159c19ecbe37955224259f1522a95a122bd1225ba8e251695)))
(br 92
(k 7 13 0xa109e9b27e1033f908a18a8b2a5612a3098dd57e4a9a22067e2f45e8d54d7022067e6d9082be635f92ad72862a25ad523ead08192b76128b14524a7d2633d6a925515ba125bbcc4555ea442be634a981181b3cbc5685911c6ea33f8b12544a8915946f772ce2ca44a55ae27ea3238fcde25a9525e16596b754781146284ad2052b3f5ba146a8fa254a3568164d13fa8ca8a565ab5)
(br 107
(br 106
(k 7 10 0x9121437d9c68a2c1367a20c840fa6d4990d48851112631228f45afc0dc3d9453a134634293d13a277234b10a4ed7c3453a13463428ff12121a7cf4214d127885318fc5488b70cc61b4916884ee656a5468a4a2461a568a915f2492d36a747e21a1fc444ed225b13a0ec7148a4c80a16ba79)
(k 8 13 0x92cb490942c4831a16e73d2223645877b11549114888895488aa49ca22912894922c8089c9f54588aa7130d085a4842d9c499e849a44689264a364b2820db216527811b9012449abf12b1f8514049a9506ca56c29c94b524489f64a7986a741651e484714a82f6bf2a65f19d26379b44ab653a22a18d4f929e49ea5a53e4a954288a82f9e6ae5b22a29c68d5e5a6d48516ad0893d8a5a45062c683b38d14588928423d1624447a2e4a41908a5a4403759ca23f41a74318af98eba8b5f868a74d5a442be57318a89651e854a9494c44b5394ac34569671a263ba961214b09314298c429f6cb3d149868ad2467b152962696952e1a586723655d5055f1174ba7c94f2bd))
(br 77
(k 8 13 0xa5a3f2523e47c47b2a2db8963c5cb42249792a4d968a5d255f4eb54978b516a4d53b2f254a257c5ad8f130d04866250a049a0fe9d688a92151edd2925265a4b4d529e908a2d3d62dd9894548449a922d36397d3e7a3549aa7429e8aa4ad4b1827cbe92635699e8a4b5561106a4dd696792c2888d92d71229265e8b111ba561b670dd23c8264c4b6eaa49495d76e5b2628facf6315b210a49071f9287f2d4929114b77a3709d419461b4b3c82743acb64ab513a54b756225b1f25b0d14b3390d0ec58d49868dcdf971254b63ed14ad4c6e8dd098a745ac37021bb3113a2bf93c6ac70db3cbc9e365150636cab48f977bf8be4796723c5f1b8b49656e5d4b4d24ced52025d5493392dbf90d262b3cbec64b50da5ad4f20809f65ab5089a2a6add58840a7a7d25b1f0d9b087d80c352b3f)
(k 8 16 0x1739ea544c65a4eb5448c989319ece65a2af3d8a8672064aad09d5f8b2cf52add06713a819285fc95ba4d4222794e92b256a9f41429d17e7d989113548882691e85bacc414f7598d15ba8a83e98c3126704133a2d2ad10a128a7d5e8346cea12427d6a885485bb5d0752157a47dab319e844926b5296bd17e2fca7328bfb2853e74539948e484b12fe9edd18f27aa612bc331841a7444af4f252c13ceda31f07922cc15e8c793c4f4752149f090ca40a2dba8f12f4ed45b999703c982bd272a7884c7d8b9d98ef6242bd45d7423e7681b4845d3c60ad42634f33987c6afe5729e5ed535aa0e9617ab5063ae936be7d9295f29c5e97e4addc408d5322956c91112ad9af9bc6c925a2b7488b56256ef4b2624fe926446eabaa2cc64a6048fe44c68a1364df5f9c93929c4e9316ad762252c792ca1b5aabf609461a91)))))
(br 110
(br 149
(k 8 12 0x1460895194943a956e18c1aefb210a92628b268852a54a8705a9be7e52a8d72d510e36441c254616551cb496a7b095c852a8d6a13a8758b449088529b2143951235224840c506a30a9338d196a1d6e4b53d2544470e1f45acb4b2a352af4908b4cb53a5c9254895f2be4855f45b86b93192508fa2e4284952b922236511af85937a44102694e881548550aa9108134a74a910890a2c91169969494b68a9d0835baa49a87c085363e6f2f623f7b12a6ae44df592ca5cade7e0592da8c2049a34a7447d06a905b47f129da454abf)
(br 128
(k 6 10 0x21450a7422452839294c69142ad45893f4b45694ad95ab4465c36953814e89a92aa9036997029d13896aa42c63bc0a76a6445161346907196aa54a27ebfcecb2a8ad90d5aec4522bf)
(k 8 12 0x1465c8d95ab446c851aa4875b85190ea92d4b3b654abd05b86d43aa5098f8a55e847eca86da4a39681d93a876cafc1ac1acd2d15a9113457221c21d06a90cea8c457a0d997cfc4d27e495b26f10db28a93645253a4d92a044ecd25457aa55fa442cb5359e5aba959083a98b99fade9a4b42d56f4d9890917e6a9095291c4294b4f11652923239e98f1625fa045fa94a9ade4a16379284bdd9c1aef32506c90248aff0259cb3d5ea222c5d71e5bd2d2d68c7c25ab9122b56a8b7146b51356cac5a22957a1a4bd05943922d95fcc6c62f484a84919239fe2c8492d5e90927e915fde43632db2d9c3591e45c942444eadc48ad5aa4d41b173652d5a225aa55ec7efead)))
(br 150
(br 149
(br 81
(k 7 10 0x1672ca942755e0b2a55e8c28ad2950218d94895cafc8885ccc4a156892c445ccc4b2d50b5108a522252af4b50b5358b53eae5061bc5cd642d57335036e4572a55690115e5117a4056b3b05aadd5e6b1aa5aae4b2d1)
(br 177
(k 7 11 0x644bd11d7f65434435a27f1115e90d6a9390bd9ca748894d5b9b44e97a7f3588aa1ad10bf86b05036917a8684d2957214b254345296756506d1408d50aca050e564f227a24ace8752b043c89aa1d3a4586b2b2b3a1cfed156d5c23eaf4a962b51676892a2bd624fcd72be2ff5937abd7ed9)
(br 69
(k 6 8 0x4d4bd15a9e962c106d60a1423ea65e8b4d7cb4a8b5327a588a543d5d83892d2ab83ea9559254c0a7ebfb28b12fd12b9)
(br 201
(k 8 13 0x2241b2af2d4de951692277ed3931a98d14f6ae1aa6db3a1c3782b6aec14394c0d7a9ace953798c0d14aad6b25d46db386365c3f95ed1ab9ac565b20b16bdd4cbd64c88d95d74e21cc08ff3ebfa993d5642b58285087b2912b9ad8438bda2dd45c9110fd0ec79b6ce08736d9c2928759583592b33dab90c21aaf2d6b205aac5a25ea3cc88d9d3887cfafea616ad14f4b1214bc94e0ff790ff315f9aeb9ad82e4b56a8b568d653dab91128a529721ae5c9bcb2a1c83751523550a5a9b6ce5b)
(k 8 15 0x14d0b94469a16952e2e7aacd7c4ee7a179c8e3c47d839bacd5c5f859492a59e9392bf9b19d60973971b37facd6cc581a2d723d7f1aeb1ba88f5fcd1ace6cba93db2e2eae55c21d737517a138d109eeb9b13f2094d36e2ece5d45fe4458e3c5489caff2221c5f8be8fbae2c438b513d9ea629b7910f7516a1bc87cf823d6ad14095a6cdfc1625fa849db2295378d143e1eb629a35457adeb38319bac8a59ed5c2d44e5342e6fa2fd4b3dc597f05c9fcb2bf0595f9ec9ccff075f06bae52a2e4d1438bd9e8bd588d3e0c88e1cbf90e548feb95fd6f865b)))))
(br 107
(k 7 11 0x18b5cdaab708552844aa49ea15aab91254f6ae2929e9b6c614a9199696bd0abcf6ca0baaf68b31448950daa93444eb64bf095a4a964e94b548372d25b42af61b671a26c865a58929957a34442ae4544a2a16ce49696bd4a8499111eebebd588b18d52f71a6d13a54997a5d1421b6752d7ad95fd4cb495337abe14532d2c8514242a95115e89aad2a2afc2b72244a55728b)
(br 128
(k 7 11 0x274adb395e04d3f946ad5cafc2dcb95692f2e45cdd452428d1f5b9fce4a5aa7255ab44a29b20be6b08a870696c92f14b9297397a0e8a8d085a2a961a17536d4c8b1674386d1e54ad9568b1cfc64cd952d9c58d36b127e2db3f11e1e72e9b2961ab3d2d6ac1)
(br 86
(k 8 14 0x2ae0fe2d5ab759883648613520b06c617b7f55e9687182a58681bc67d58529be964316a5c90d5fd4b93318a52e44a8f25cad40f24aad4acc36fed916a2f61aa687f14a79bae345b9721e4869b43061b4943d5c4f670892d69210f49868932de622d460e3f57928ba8b95ad2531149abc34ba97552cfe2dca5c1c971a17e5cd8b928c4afe63ab106a39c8a54945fcc4c98a4c364a52d5998e5c21d5786d9c5672ec782b287cbb1e43208a5aeb8f55c4f1fb1d4c085abb054a2f447eaec112a9a87d609448543855d7f9ede451965c6cc44485f9b4c1b2c7d728b0475c9aa688d1518c105be0d353cb4498ae56a4c4a503cad5a260a6db33f)
(k 7 11 0x5b87152af410f675eb64988a54461a2f45f22d5392b4455e7a2ae8b316297978fd4e4a08246ad43591c4fd6a24cf29b167a9a1cb390a55cbf4bf12a586b0421ad56097a4c45958cbd27a5a42cd5e1ac1c4856706672c7492c6c59ab3d2c73115d56452d7f060b5d8e045a9f6c6adc367e0835286ae0487106a5c4afd5b05fdcd4a3e841a3f1612a5f98c7d86c941aabfc8973accc6a739)))))
(br 160
(k 8 13 0x12b4f048dc4d78fa9765252a592ab7297230adbd972a5028972ad689394ad83350832733b6086ba34c15c8d7344244796895335c19cda915fb64499b221c409266bc58930b226cdad9bc85f90e8b8fb055a095abd4697824edaaf4784eaf775988ad8fb4447cf258d2b1225cdecd6c15a82b539bdaa687098abca29069ed714f6b94b0d7754863e910d70e9724e4a5b6460ab676a50d70abb5e977b4af362f74bc0adc609b2489619586cdec515b34f6bc457b2508b6886089368a46e25ecbd9acbdd3417361bdd9ec60a4a471ab0af45cd160dead48ae5ae1266b0bd6089317248decd7630c10c66bbc91ead2eab198b58e9e58c5c8b9c1d3d162fd5762cc68952fec34fbdb5e4b15)
(br 165
(br 106
(br 107
(k 7 10 0xaf08d9a93c15c9e8b0954590a545226f2fe4c57fbd91e1aca4aa64599c3c9165749af4218b6435733788d2243ca14d60d1469126b0429bd2a27485358eef60f33d1b498dd44893b49b3810d366712a3c9bea6b709d3c86b0b26f4888f2dc19d9f489bc9e142499bcb7093284de9db382db454e93114345489bea64d4931422455e0a291a49bd16bf)
(k 8 12 0xbe96eb9a6cc4c78a7dfc98929bf9c5264c56f3d0f2305512145f9ae920b3a4d826b3892b0d0b9988bacc67a29f319282cf7f44692928ec35982712561b632fac78cdafca4ad52617a8fdd45461b495b8b3d448b24a1e4b52461b9b17a24b1f4352267c689163443692495978fd4c33a9e16a678fcfca4868922b5bad9ec62436727a31a7f1f0a259c9fa45b21ad6b0dbfab45b68a9e94f1832527a30457ad64b7f47848d1492c843655a484d9368512853abf12224a91ae93f18edab598888afc44736c11114899cb2848b05262e6c152cf49e975574cab6cd6ce0d6d90d652949b48b3a1d5d1acfe0b3815b5b25f511214bd8bacf6ce6b48b043c8ce25e9b0d60c66b49a46926c8852f66b57ad61b01))
(br 134
(k 8 12 0x4e9ac7928a35c535ae48d9d3f4e96735c9156880a74ad098e656754d3ad71254e95a9128afc0f2ad6c848d343033580c944946b6c922ad5ab44889515286b28ad91b252a2363488a992548b655a5845d523511234517b59cd6584bd9ae4616f6754d26d96baf431f7314a813698f1e49f9ad6a54d3f6c9452d4246835a9ac17f919ad068524a5a8874294966d6710a4a5495acfcd763488851958f24cadc8cbaa4a0d6915a89310f356cd8c5f8234b59f99cd6528abcd4529579ad9c42a2d0f7f5681e55eb50da13cb5153439b50656a942d4f228b111b2a2cd50e24c2368b114894414ad7d3f1e3c94554c1d8a127d9d0e85091a7819c274d9234fc0888a46f65fe7e4a4272ea49a2291b39ae02c1)
(k 8 11 0x53d652cab748c9896548d8c2957560a42ad17f919212423bbd8932caa7adece69d8f29516d70b6ab5a20fa2e55ad117d5745fd534fcdb6dbcacec180cd46b9823055a2b4d75e84855ac12c6295aebd2ba2d49db063e3045e582b58082a54abd6b93f1e122d9262d10654d6f24ee3f7f0d9294ad6082953b56b06f298c04689722fcd12e45ca2d5a53caea94b2add7ad7bd898b4498851583794c72f0116a16ad9989494c5978fd8cc1b1e988b92f5650de1bd7e47cbb5ea725)))
(br 145
(k 8 12 0x17f394d4050a455ac1b89ae4fcbf09190dfcb9857936f617e8bad9499fce42fca4d6ef6d76a8588b6d72720d739bfb3ec28491827d01fe9c3daddae4faddecbb96253cbad6c8aa438d5fd5a674bbd94bf858a46b6519ca2cae98d5fd5a2bb9d2938b9ccfd7b3d0c15f94f22e5e27ac13e8c13192f1ac60a1460949c0a1c344d94385267e45cbd238d26a24457d3f5fe069214abab067b7f5684ad4c515536cafc6069e0c6adcf6f62eabfa9af5af0d)
(k 8 15 0x13b2b15e2548d6cc342be4a1941654389869724c4b9284508f2af6a89ea4a795a44e522a15ea94509b22453a0914ab6454db325568ad35c3069b2b14dcfaa2910919c891534a4a8aade05161234921acf89b812ca840da8b80850a2dae54522af2022da875695167d22d96a85695e6cc346cc55020911bc3486a842d30dc4abc6ba56508959ae48e255ed511550ae46267207da8cf50dc6818f1339bb97f22b2b4e6c2bd52df46c89d95ec152848a8450ae418d5ad98a89ca4a8ad844952a81050e252a6f868912bc6cb3f614244f45b9d8875785950a945a4869e55e21a956c8b3a56593028b12b2c9178522a3f9b24d509bdab590c1292dba76020c1bdd262a4250114f318afa98bd45b5c30769a4cae4a274910a59ca8b8d5842871a1646f54522d514a2445154bb937b049c939bea5e3cb661b11)))))))
(br 107
(br 94
(br 150
(br 180
(k 7 10 0xfc86459754f6c72b13d6496788cec4e84353dbae7c32f25baa7b93a2c8c4f99f111cf9acd99595348c91ac6da4f488ac4a8a1677571934e89fb18a1464504e2506c70dc6892c44a29454fc8d6227c2bf23437274531e869114fd8d0b2f25627756286c9142a5458528c5391162948e4f6ca9c9b452b66c71f)
(k 8 12 0x16d68a1a98b649e897c3442c8ebf4517214b9114b5b10ab9b188521b5ba28d12968b1a29db6d5cc28da6ca76a292f1171fb689ecbca98d9b1c7d06045d1458d8d0b575391f2a49ea76909634be8a855c8d922258d5d4309ed6f1a58cbc4a906d59171f1571384450b572189d1574290f573b2561114fd7c48d624450b5721842b244f8c72309342a56416475709faf97150ecf2fc992f45d142fb7045a4e3e52d2317e2c963112da8688b92cbca98a5b6845a96c71f6c92544452e4a23cb8a7498b2e85bac8c215239e89f9291186cbe8a1f45490b1129458822d0ea52de3e1953e8895cc450b6316256ca9c969616e91ae4a8d6d2542d1454e9645868d2cb14edb6ae65))
(br 138
(br 167
(k 7 11 0x12b2ca4461ca48f245dee57112f622eee295111688b21d544465e2c72fc68b1cbec34116e2154a2429511791a1c1422c978b6ee274b20b99ecbca4aab2b0b4cbe2290c950ac9087c38a4949429e4a4a7425f8b35abf3e18c978b99ea869fd58af25e6325e0d6af28775e1cacb723)
(k 8 13 0xbf92b2427b2564cec326ea0f311326f64f4bfb1cac4f6f613ebdcf68b232a24a6c630ac7a2eee48442b265608d82d16464ad7712ba8a167757232428af216ae2bc24d5e5b10a57d3a4f4b94955f93125b7951aba2e8a14a9198c2733d528ab97c572de6764a2eee068b244345ddc5054a5ba23610b9aaa0a55e3285282388adcf506555195cedc6a89f28242a2eb614527a0ece10b5546657830a59e89d214af9246dab882a941b51642d568a24a6124b116c9552e3772224154a5914d55702466a28548e7486827c36ce0956ca0b5b192c7dcd1643539958c690ac94fda6c72f))
(br 144
(k 8 14 0x4c4a191a33451225093147e7222c41d2c27a78286523099c5494b48d456e8895753e47552a6b086113e45d5c2455a5392b4faa89d81c5236d97da63231e5b89f91cbc5570e57d4e626b445904b71314eef604f6d45a4e3f051572da9616d4b57849abc1535da781f69e9357854d3d1114fb8945abb251619dc8bd96545c7c29671578d0c7d4b45d3caeaeac928250517112694150caa8f298d2c49cec45cbcbda82a58615b803e906aa19bb9751394c5d4ea30dc5925554188d3ccf25141a195315f452a617c2fb251777a591952d1115d2b4f2c99d89dd042ef55bdadc41ada52e72932f6556a2244f24c57745b263e24a792f61171f64d545eeeac6d0433e9fc389f2a79fd58b72324a22c7910c092792a27d1395c64b322e70e6dd081e53e459f567418b71169357d2e9f3d)
(k 8 16 0x12b04d48c9416e5617bc0c96977d19f9e83c93a4d92b2417f0d4f6571128a16206b18d5eb1bd8a4a7d53a59364a3569f52cbbdec48d444788f289494acd612b454fe7e7b23153a19772c4324bba960b3b09d22f0ec193ea9d2e4a2ee579812c53b259193d95d5c2968b2dc86a7aa5948325177708708782e86f654c4eded4a5dc79275933b1a19d887326be6053b278065438f389afa52a5325164fd2e4a2dcc92c4444b0db61a1b3612c64abf95d3c58c9ea9456cabdcf1b114586ae7b2331a9ec453e434afadf752de48d6fe196c63622585928b09ed85936395cbc10f5612624cda7927448891869239ec449e8831f64aa9bd864b64a58955feab3d15dab9b2325532545848d54556c70d155b1cf6571f))))
(br 100
(br 138
(br 151
(k 7 10 0x12a1436337a44928959ea14b48429267a9d09ec37261b2517426d21a83b1836e4c106d59ea1b6327d9c1c5110f2914a8adc149ea550a0d1b4cb4854ea7c4e837842dd786792d945c9891274274f6254d685b1cac9e858c5b2d4349d278ad5557e5a42fd5c1c8ab552952a254568e488954a89c4f28b)
(k 8 11 0x276f7232f72b3063090db497b5a468a467a7912215b2b4593abf09f09eace9fb4cb68610a6caca9f1b2b28a2c97464f6f66391896c44b1af73d2dab1911cfaa2434e24244322d7b31da6569520a62e4a5ecbd91cb3a7e7a10db990d27dec2564a2561a9f9189f2928b0cc0bf8f458ad4f9e42d967090a14869f31a56862445ca1442868ab67a790ad42c8442a6a4b44d65b1107150eeb694f4da109b4d648490931cf6be9595d5c908136f6790f2ad15fbda764a1a3050b62b46d45c842fd1725a193d50c3196e4612b0943421572ad085b4a76574f))
(br 150
(br 171
(k 8 12 0xf2a52b4868c7d26a69ec1445ace4f656d509d2160a47c565b126a15096a96d2a67121258a9c1ad0ab9568afa2c4aebe8f05887f2bc7888ac72bafa5c6352a27492a7a858295924b3b4bd5a9f0bedc3085692b536c856c84b1368d5548a0b5a4d2943d8da494d6d14e8972aa8c8b118551a4a242e553a2c8c3194982a7d0a12bc78a9a7b2bafa55051a252cbd179d12f8898990921e68589a32b4650dba8a0c35062a258ec541a4cd44b9116c8d10f2a52822db3588a561a1629d21aa481641a560a22c526a72318d57e4b3b117430d62555f4bcadab69)
(k 8 10 0x9d1fdb459e76a711152e1a13abf2462a323cea55ab451114052a14588a02958699d2837f25618c62ced4d5ad90d94a97e5153d1414acae1a1e4b392bcf92b3592e952fdab691b2a58a5b64b7c8458d0552db252e437fa99534ad4158c368c62b50545db6871f193ad8b9a594521a6db182749e5148313ec70db389d2b44e8b19ed0b054f853e7cad84d6b769ae89fa1db40b30db9d14a2888db468aaa670f39f368a56cd8d172f))
(k 8 13 0x913447d274ab93a6cab4af84ad7db23649dab8a59793d254444c8da46472b5f4ab665617e4f4f2a5296244bbe1cf206daacaec62aad91233d45a545491695a763f0d09fab84ececd906924cf24ed5e4b051114a8da4952b4593d2230d54854d26371a24923e6d4e94b1535ed4b9185b95d7c1a64a95d3c37a572f0a886d33d54c8d2ef6556571f48b5422c9309eac6be85ab89886358d4db2244d92ea4198b5d68757031a7e860b6a5d0d31a7c8c4e95a988abdec928a142d94625a25eeab539ec7e0a12549a234f10552d1192a57572725694b36a0a273572724ea464b1f6ac24164413c8791163c9069622c6ca3f532e6aa12285125b69355a492d4caaa3292df50a7d092d5c319428b24a85a9ab60a12f23a72286ba7d14bbb8799d9511e63e2f6a599c3e9e43ea2e9f3d12a29cb9368a145ab5ab21)))
(br 92
(br 138
(k 8 13 0x12b2f7230b627c923685ecb64f4db2b4292245a1c2b5220aa56cad16bf12da1837954af0de8b4b65627b7b1454fedc10ed2bdcae4695095cf4d605b529846d24450ece48e5685056cb6568b43845d0c22e8622457a7e572d2865144d6db7556657234ad5c2bc8b95888c248b2beaa244af63445d0e822128506b346634aabc21c424afe1a56565b04d67a954feae474f04ac44aa58c256465509e31cb50a2466b13e9e82dc8e5695578a52b4466e65293cb995abf286a7a55172f)
(k 8 13 0x13105b43a5c215161165b06e15723a9e81aa858d5e4685848aa8c65b10e9089aac521ab9b41d49a94b9f14a98a424d36a2c4c6ca5440c75991ac6ae1654ae3f81556428596ab44594523a462bc54d5e45d2c0daafaac669a4ec5bd2c8c93ba5c7c2de9691d3e7a2455a1b4ad4842474f2575f57afc0fa46c955e54e3f4b848b286b91da48899d4495391d146882dccb4b90c7c09f995484f18d0a0db91225172f07b152874b91654c8b08b36e448e13dcf89aa92143690a470429b50e31b291113442d45120f65452e952566b91d5e5ad5))
(br 104
(k 7 9 0x256ad14a4f45b4db2d25a27b7b82c2429eab9ae57154aabc1e55a869574bca9d2daa14f47e96d525247d31bdc1612247092ce91a574f2ce95cbe2a91246969392134b1b217c87abcb53a11f84abe0ab1)
(br 106
(k 8 12 0x12150a14ab8852868a9d09e4e5213c909486960f37b59e0a9104d4e884a5ab0a74f2484418871dd2c56c15226d23e55c55cb655ef72b2428faaf539192547d5324a8fc24185223cc86962744293aa10ca4ad2fb49e65a950f254d2a12abad2c07f2d4a9b50e1c44869659d2b96a54d648cabd2ca584ac8c21eaf4ba992147d23bd8ed06a91154992125e4869e3f4a8790b68f509094853216c84a5aa185b1b6566f0b711109a28da264a190d3c9682da862a2641bd5ea190cbd1612a791164494345112404f26d4e86924652abcb3aa6932c62bc9d2be33dc94b1071f0761c6575fcf91f0de47d6f4b23f2333964aa8959a55a0a15ba1257d548f82a54bba22498579426f446be24d110ad37d4450a226797a2d22bf)
(k 7 10 0x36a8413d4286a342265a59c91a4a4f82a7482905968414daa18aa9454e4a1e65a296b3dfc4b50f5336ab425e8fa2d422661a5341be3eaf1214b63e8b2ce235162448d95c548fa564593544488cb5530d4a89693581105c090196c353a4548ad6c95092a2e9f7f25a8a922454930e33545a340db5592891c96be90837844dbc4e8b116bea475f96d4d5abf))))))
(br 132
(br 171
(br 100
(br 43
(k 8 12 0x48448e7f432a72515f2232d958955385c92a6d08f9c4fead15b8124a9e91f829f4476333e278ad3588525c6e8fa8b1bb512579f4a98f4fe0a37418e7aad13548e0a4aa946ea445694b484956a8956e92547e0a7d119230b72127d3d0691f53f2515a6eab290cac6f4f12652c929778fdecc663c6c820f0aa9cf63f771058fd8c4868620b3d8fe7d162431f16354e3e3327a083bbdec82e2e3f519f86e87f110d64949ea54dd4b890cb55a690956e92156b66565f)
(k 8 13 0x9dcb46ec84255059683758345d3e4616ca7a2e434329e58c93a184896c3fab4bd8b70517b34a0677251ba2843e8ff124083c9a55b2b09f918b990a7a0c69f9284122258a426d95865cd72b28624291d0e7f7727a486561f53f4f1b86ec849695327e43431654e49c88f51e2ea64fc945687158dba1252e65aad2aadd2085ccb4aab74da16c5894f6308e47a8ebf2b9d9634fc6e86956834ab482364199a44ef225b36cac0fb2bd39634fc2c8fb2bc78fca998b27b639fddcbe9717f9f820e2d751439f8955653d958dec60b69ea3f3f2b290cae9e24b7b11f68b0227d4c58e8658c3ea0e3f3f2f65ec565aa6ea8f160d33db1cacbeb7))
(k 8 13 0x894ac2c8e213f8fb755254d3f0f32b4aa0c36a9a13a95a494b92a449099f48882a44a9c84da1c4914aab418d553695a9691f15595dd52d5188544423acb2d0af95c8e42043dfcb6ad088ee51fbdd5696b912a294ad222dd5194e35448d5a2546d888fc4895a2feada9a565b2bd0e27c23e8b54c9f1b32306d45c14a1a3e102a39593e20a25155172d43ab5621aa2869ea8dbb2b12557aa64a67e10221dbaa395a0c10f5325b2b3fab410325a5847e7b7b1439483ee45558fcfe0a915bb445089ccb67a25b3d1394ae5a4ee972552823e4b21043b46734b6a88729e53d0e5f6721028791c949aa7618c573585b5889ed0c22c20491e7d177fa19238fd4c16d1e68864539cfcf54b2b43cb55ac1))
(br 91
(br 159
(k 8 11 0x14a9ab6451ac217f234b6869ec540ad2ee5b8f8499268625549a6a45a22749b1659196d5857f8f9f59305083688832569d106a95f8254bf1f123c58b29f4db4324669e576164b749889756895c7d31418932728369c11edc2f8c93d88fd8d261231f41d3c4c506af19857a3e9111f489e441a8c6eaa495890d3e3e95a8896de457d5490cc412a82d8c41707772f8d120a9557c7cce4b494e5db74c44865aa597f1228d82c7d36d5)
(k 8 11 0x20a4e5c7439391aba757d2c0165478f28797aab74a1ab32db1cac24468992ad92856b44254bec96e887247772578325aa1eddab53129b1898b54cdc969637521495920dd88cc44a6ab251ba5664a5a60a2aa9cca6ef1f0dd989559282bc6eebeab25cb93ef61216cab45b1aa2f75525441a1dbb1f2dec39594875723a9955454dd02b6aabf8a9212fdbb8728247ca13657f6307d2b4dbafeaaa08a0d55456edee574f))
(br 83
(k 8 13 0x14905ee9325bba1c1925650e8bb18b1cb70e0a648d0e8bbbd0c5a47f1f97b1118a9a72723da2e5b9f0a6182814447f6343cac22a96cacb64c4b9c9425f3a488bf3fcaec622a3267b2b1929ec96f62fc5ed7ea517b92b26ee28498afea181ed9288cf65763262959312164b7b05fb562215ac107f56afd4a3544bab5925bc3cec4ad164c4a996cafcaf4e1632b1622857e1fe9ec62834924298841575aa8ec57d924d448b24b64998e4b77bd8509273b1319db1e30424b779d93d2b4246eaddd5b26a64544457edd9596c4fa5763090cc45d62b2b2bac595d98833a4c85aac96777bc3d3c48cb15c982484c0a8495ceca1cb59261d5f26214a5b95e9c34942354dd49ddd7f3f)
(br 75
(k 8 13 0x9fb2f1f23edd44495c8c4ed1f5dcb6ad09094a8f929721ac604a5a9a1c588d663096c7d0e90a2d5ac11430fe56495434d92b9f896d8c95a7f8b15a9b8f88f9b28b111959624951f82d8c5a5113664a2ba92e3e3f4ba78485361478b2fcfc4d8b2b16411ba2f9b4de62d632bc7c23e9534926374b115a8a9434ad1f6ea549f8ae5d4d0cff1f052d92bb191f20b3f27e974fc3854e4b3b091b66873f26a9889db7491909438a898cec2765bd5d4c8b92d3c19e7e24a82e858b1c89ccfd222a69fe0c9e8a7c95ba919dc7eeec9)
(k 8 12 0x51cb4578a514b98c45aab925627b2b2bc8e4ac95b544acfaa1c96fec126249492dfe760ad2da949edf4354b60faa515f55bdc4656bf20a2bc88b557224b1111198cec284af528d5376232b5f895c54a1c95834f05fa0d9baaa7215f5516d6ace69617237523554e67620ec61556aae4c12782aa5b5fb7496b56571f0aa8ad4e7425566b3ba781babfaad3c2fd22417433b8f86ca0aad23e1bca56aae411f56c9646c1a984e64b4b22a2977f2fe4b232aadb86cab45fd5646bd89cc9492dee974f2463460a29e52522bf6ec7d1777)))))
(br 92
(br 138
(k 8 12 0x4fd2f15e48d7a3a9235511255e324bd5791cac529114f4da12f1bd8c166ae5f5eb2421c5696b2fb181652e6b12d52a1e565552b1225ba5451ab57e2862cd8c21eae2f68729cb22aeaf31cadaa284a8a144850aad2832d64d644f88e4acbe22367044656bfc384ad472db3d7ca19aa54d2b2f92db3d5d0e063569acd5056a7c9f9b6ce2b4b210d2a15f9695f569a4a1aef6d35b252e0c92d8409fec72f0344db632165a0c58287095d8c56af614281b1d7cfebf53ceca099208b64a832fb186488b117635fcbd23aa8bd98c7d25e2f5922f4af5fd564a1179b27e4ff5612343af517550875085ba1d7b63a180ad40e1c2b58220516a75fd7c2425ea159229c58c5b2a922b75fd544382b56e2dc974a8c143f0cb630e8745c8e574f)
(br 150
(k 8 12 0x2044390add13647d6748425cd63442da950f5760ab411b2b6091f22455e5723428870be2950e5ba0d52d50fe0d195dfc6e27d5e15ac119759cd24db252e49497c854eb52ce9189b29c87a1826936b70b5649aa979f88093f672c659c7ea720291ade5e0895ba468327cc11064d656d516e53854512852d46e3722973e6d2fb26af4514b286a3cb97e51495e7ece26c36992d54b92b514b5539634ac296eb6719297051e5ea625775b3ade3e58c4296a6a88126d6e09b9093cbf53dd67f3102fcfe888164febfc7d8ebe1925b9f92f27e970b69784b8c95696c4385acc4f64bd8ebea7c387b1fc4c4add596c368ff63036d8eb6afa1c4d495b26ea32432686adafa5ece3542f844a1ec625cc12d4b32b135205a29f0c1959029a8853054aad2424856a63d6d12aa52573f4bb26af3b)
(k 8 12 0xa70d6c115ac9131a8af428d06465922ab310bd8cd15220a3a8adc5457abf548a75ab74544b55195a2d460afd4e4c42ab31a8a445155141aa45fb056e2d4a91228fa552ed50554b68b8f9926089f901a8ab525157ac9019ab056a53c22d4f2314fa8a7eb714f29d169fb242bf73255e9110a794fbba2d0f1f0aad3d1622d0e2ab4f88829e85a8d54ad5baf44ed2e554b1ab84c54f42d56a255c5e888a9cc614e4b9148897a5faad3d161249aab45654faa84dadcbea5e8a859fb25ba4d4a1a6b5716b2f15a2bc5192b1f4bcfc2dd5e2ab510b7aaabe3e057d456ea32a2bf9fcc42cab715e979f89192f553244ccaeaf4516a6e8a5ab66a4ae2215131a7e9764cec22f023189eb26d24fcaf27e2df564317a25c4b87e7e57dec9aa22215928baa8aaa564322e465ec872026491f56a5c57ace3249e20e7eb7a5d3dab21)))
(br 87
(br 91
(k 8 13 0x12b121a9a571f051a0cceaf4a49068fad5a2214209467d105208239844351a0dab3f27e1ac9127e83448a9a568305f90cfc52f2e2fcbd8219d365072b2572f10528d06414a3cb848a5491a0cbf3f6ad142464a86849a44a5a0a8344886a0ca1257231222841ae1b3f9cd2d820f2832f60be9111f4aac6c199c8faae4a6c64a706839fc149fa5723041d5404d33a54509f465f961426bbba0c7739bd823e7d9c99c1f905238a912abd20a49a44ce839fd2daa4aca9953a0833a1cab925bb9ac9293e973916a35448cfa47e96b53c895ce4b54552a2528fa445b82cfda34f)
(br 171
(k 7 10 0x125244b25720c48848a573b47926434529268925a4b62249a55b22442568f9da9f11024a24589c64a2474586b650ebd12682827e0b3f4e56a24c4a91e4d65625a8f92ad6762a64ad4a4ac752fe9f88af4a592b8ad3d0ed11214782964a8f3a8bd1f4499aca12423541f64b599ca3d2224a86ce435abf2b4b89107d43450906d5246a0af6f6a9ce48a935a28cfd164611f4596cad0ec1)
(k 8 14 0xa991629e8fa449da9f5325e8b2221254b2b6aafc07148afe76be85fcee224c6464353107120e2247256bf9789580ed27259ccee3e27c91cac9183e9e44492b5588c8420c9ea99161f415d7e71529552f64f7234b5062339a7af43e9420b2d55f89191cbf14248e572fa28d521a5e845d2dab3906065f2395c569ec12aa4ecb49694f6974f47e722454b28b232aa9082dafe721225b91d3caac7ea60955fc54254b616d7e7509512abf2d8711da451777026a3cc621a910b59fc0452e9e10da5ce44667f01bba3d8297)))
(br 82
(br 162
(k 8 13 0x3041828b97a4410e4ab657b550d95e9570d997d3e472b105a78c1478952f886a552e123aeabebf414889115467b2f53b242559253858c835ed5460c050e020d836386d9cb3a0aa72ceb79796755460cac5392b1b92f1892b92f8f2fa76c9abcb42ef254a8bd892ced82bf5382c64ed4d7ebd0bd3664a91b050e193530312bd43d7e4a606534b1875fcae9e30433ec9458bd58e56a72deb1ade5e08b4aa4abd1774be9e4e92f4aec6c90a15050ec1abce453d923049592ba8b24be2464552b5192d25a693652ac94b95d4c4950350da489c59305106ae93a0c12ca4d22bf5392310594d8c96aaeb1a0c94c046caae5ec9a25b5705a964de23b18bfa7cad6f3f)
(br 157
(br 83
(k 8 13 0x414324c12d843e3482ddef62a6bdafd59af84ec16af252ae488c94976e6ac165927918d55e82c12d8abb24aa98baf8c1a7c941e6aa0b2bfafcaef6555411672783cd56572f143928970b27b95d7ec71501312cce431b24f63fe1ebe2f44f543a9b26ae2ce2cf8b167dbd4c95f0f0f5f20a182ad3267a20ac9139a1d4e4a182ad95d5cb628767256a98bfd4c1fe7b2bd3d7c4b83cb241fd0ec156d5ec72d17e9884b9ec8adec9696e573f)
(k 8 12 0x244d125a4b67a0a0ab6a72d9282b67b2d95af42b4f2c1272a991595953bb92b4b6ce6e83caa259ec6912a6ad4ac55d67569672a2c495b5795cb492925a7a3e4c52524b5fa98bf9596924b53bb89d24b534aeaf395e83ea822a75747e972515359e83152ae4ac24b534ad5b57b2895d5e732d60a1c2b48092d25b5356a1d821f49eab4bbaae8fa2b05157968dd9f99f0625956a8c8a90196915a7896a3d1f9ca559297))
(k 7 12 0x1b4ae8da4970257f362449d4f48b54eeebd0a34159297064cf495af6bfaf864a2cc3cae5ea7222a986ad565e4f4bf4ae3eb714e0d1364ca0cfcaf0eb3ab4febd4384db2454ec6b71639597e54d9b59d7a878fcb447c6c936790792f91ea36485aca4a78bf3085f9ecad4e20a91155415231f10120acbd8e521b24328e3e83141bd92d1ba5065aa34f6c6a7cad6f3f)))
(br 77
(k 8 12 0x4bca72ce1bc9320853a4e0b5316a09f4b415222455544490d4cdab7043a75b20338b73f49a9d6a1aa9ca442b67e2733f3094ba9ad56ed1083909432ea485073d9f89fcb51f2cf111879091fc5a92afd4d2e59c5a8832ca7b3f0ad0b2b53cd4d6e0cf3f222588ad2d4f36325a3752227f535a96d4ec912153ace2442da9d261e42b501bbc866a27427f3527e935a8b5b1a9da225ca719c4662a4b85aa336353a44a582da9d6b01242565498a8a9c96961f453e1d6796ab5823744665a2b62a2332d48483752328ad244969e47d3f2088ad3ebe53c12b15a7a3f532328fcfeee4fc47e7e5b28237622bad2c5d67f63b3a5cc7abe6de7e2bf7724296d9c4852f2084bcb43cc56bf872628ccff5607b456cf750618ccfc4bcf75fb1a9d933b)
(k 8 14 0x8124e9f3b0ad23c568ad49d550f1f0710aaad2aadd4392f9197724b4b125aac7d6ebd10556cdd428c3d4e4ac92464ed6a11d46544a98b7438c99d99e3e2ce556f60ad48d6a6498cbd92fa5d570e671555ea7b5115543a2e9ed5058d7d4e24c4469ec92c6979494469ea723e58d0552e9eb7cb9632c6a71aa20b9d5ea1c496761116aafd0f5f0bd43c7c4956224abd23ed5aa85ee77258285f9115ea1cacade974fc385b2464ed25a7a3e31dec1556aafc19e46bd43a2ca585ea1e4641521a7d4eef3920ab2977a193d6ac6acc29eddc95a874f1b975186764140cf7747912a7b252e155498936eafc242d56eb254e17aa32f72b0a74990620b7b52c416f6a599cbf7721a829055d6f64f483a5d3c4673a1468fd55aa5153d82d8d6f3f))))))))
(k 0 0 0x0))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 133) (hq (134, 0) (by decide)))) (redAt (p := 105) (hq (106, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 133) (hq (134, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 133) (hq (134, 0) (by decide)))) (redAt (p := 97) (hq (98, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 133) (hq (134, 0) (by decide)))) (redAt (p := 93) (hq (94, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed4
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 133) (hq (134, 0) (by decide)))) (redAt (p := 85) (hq (86, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) (blueAt (p := 93) (hq (94, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3.result

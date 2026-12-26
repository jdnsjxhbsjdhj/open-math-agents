import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1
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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3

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
theorem closed0 : ClosedState 112 238 (0x2080028000000000000000000000000000, 0x20840286200000000000000000000000000) :=
  (br 150
(br 106
(br 100
(br 157
(k 6 9 0x1ec0d78b68c864298c2a4adba83f5a545afa6c52c7b3b83f4ba8c234b6398c6a8b3d0e62dc84ba12e73212495825b4a83d87b9fe1c9713f1fd7d46a7)
(br 175
(k 7 10 0x50c3fd2c60895a56b2494ad2e67a0fe3fa5a5ca89571ae3bd2cd62b4f2165549437110228d446b90d93b052ac328a123c69fc928a996d83454aa9c88853e747f98850ab4b93791114e731122a8feb92b85aae4a5a0454a96447066907729ece7b0b55c9bca22b4b392e2d4ee4fd4e9b041cfd2e256ce12e9524ab53b99709b989033f539a4a193150f0251eaa33b319fae47ea3)
(k 8 12 0x59d3d484d1d2cb394babdacb3aae23e4f5912b4fe4212134aa416d4ac14aa9c55e7e59e8620c35d064ba589fc84a5931a19fc48586538a75192d69b289b29c9088398a8ea646492b0451cc4a59559fc86b20aba0cee4b8fcab95cb3aae604a5c86ca30492c86b2c30a1518956092f8889ecfe42a7c19d45189590a7a26c3fa7a90a96c3036cc55a25572a33794b15a9b11e526965167a49642c30c1a72a94aa9c1b49b5689554a8cd225e5cc97db95c5c9b45fe962e65e9fa0ca59674f54bb58b95165f495b94326c9085b25d2aa716a24a955492156b0cc624aa92b49b2423689b28e97c59275fcb9ba855edb3f51d06c303b9650610692cc4a1568a1a555215c775ca8cc98e631a4dcbc4dc84ba0da5b25d2a0bacc67f8727e9728e26e7e8351a9ceb71)))
(br 90
(k 8 13 0xb92aaa73a8a141c6429e7725083cb96e4f0ee554408abcfd474bcb6861b3eab4b50c642dd430d41860d664a790a114e4b95ab9aa8a9204c8947a6a8450a9c28f752eae66251d2b28e9590428e9b3aae49f8b9a58c3d9e5615e8e838c9554ac4ba573b0af4792c84224ea1028f224b20de8156847cac142751667f8704da26625095a204398d2a12cd7c348894d95a97538592b4226622043d8b542755c96d1722e5435514750840966ea0d25923c3a99e5ea84af1928e51e432507533d0233cbd34642841aa9d5430d167c39534ad87a3a9652cc3ce49c96595a8f6b9fcc506a3)
(br 80
(k 8 14 0x2729596c2af4baa8b2a2e572108343a4e20d4ea32560eaa728a2b2af90cac3892121d4ed78c843b5c579ae951152d8fe6c96692c112a0b6c64f34b1533d0ea6ba8a952d94b0ea956c83acc4459314f6964c7228318320e325167a9590b0c6443669749988a28a905dad3f348952bc2cb218ca62830aca8e7e4bae749a692b12b13ae60a33c8a9dff2ad389e964bd244f75e59d359584d75f67a5a0d0e12aaf14749079466fe216ce58d679592b9fa0d9eb70a76b8869848ca7424379ca879b6a8b3d4185b10db39fc254a7af86915506a308720d47a32c83c882950d74ad7c3f946449824ed24ab854c842b90ea325828ece693fa0e96bd0af90829e7e5d51897a16aa243470612eacb190ba27ea34868e216ab3d4188ca1c22c9b5710e7f2ab216b8872ca10b3f54a8cb28b2378556cb9742c8656b9)
(br 75
(k 7 10 0x21a95098aa642ad11e1b239a3d2a52cd75282e919494f2223254f52ad754b0c90906534872f88123adc47a1a0af47a54538af23ca795c64ea52c2b35f4aa9c29e3262d2192aa5aec1085908a3c8451f3aa39882ee44d613d35c845193d90cc55a2a46b14a6353552d3d54a1c91a86c68c1446ae9506d09a18cbaa943c85aeb9)
(k 8 12 0x18633d1c59d1e15f2128d2b2b0b74e85b2b2711372554b5c0be9faa586214811e4a694b43aa56e2544aa8c38a7430d3a89242288e24c5111c61a51512a95e836830e9d0a5d29aa59635545edad25a3d9451a25722aeafb0cb725e98852eff3d4c642bd91a0c206aa868951126115e7124a6344355f4bb6a8b111234a95b215e80ff114396711642d5642a70da242850ea6daaabd7233caa886a9b35172859594d10aa5af5af51041d9e562b442ae6ab2112bc195554d7b115b90d15f2b12a434b74db5d828d)))))
(br 94
(br 165
(br 161
(k 6 8 0x19f63e93453646ca8bc7129ba8c908755b5ebe4a69367192225236b8cfb5f22bface6141fcb5d0a84a28d791ac53f57)
(k 8 13 0x11120c3264e4449c92e8e6bdb4305af49111cab02364cfd5e92222252ea2aad988a3445aa6c1b6dfcb6843e1c64c9c4fd5f065fcbadb54932dcc8896d2e3453897f256be3053fa48c928551062192d9d7c4507672eac88aac4441ab539508418ad93aac515064e8abdfd16a161890d9c428cb7f6b96d2e4bfa4e2237fabe0c358a33a87d2e50a4b12117311b39fd933d1ae5c64e51cca17c1e4a9877afa8d932716a32d1c4593e55b5f4657c23d93752be2aeeab92d74905ae8e1aa38a13569ea7cc30eea328aaac86d62ab21a68ab0fe52972c988a0ecf312d655d0661d57c1903053486836ba7cca1862fd1c459561fd454fb5f460aa444f21f4b942d5450ad4aaaaf8330a486aa5a996fe2e4649af5f2aaafad7491ae5367e1b1b5972b70655588507b4d4fb5c86444509475567a0ecf19))
(br 88
(k 8 14 0x3ea14539971128e555951559da8f6d3ec9415427287afa8eaa1b49d13a22cda1b49dd89c42db47554db11a2a84658e615e730af45e1c8e2872f4ed7324b8709643847b2ccf470ba8a3b3d1eda14f4728e87c3cacd72d85184a9d55e7305698795a8d0e21d4ecbaf8ad4acd791a340ce959583054f8f8c84e4e665a9e6228e224a1906da51e8a196627315751d1ec313e29f1e515394be4e7d92ad4478fa4ecb1955afcac3653f5727627e8657e576743845a7ead087afcae4e16c6d1f4b511e2b50e494fac15382a485aba3c44d9c2793b55c21a776335827d8cdb8b9b490d0e9f0799dace11e5b10f63afcadaeab)
(br 66
(br 144
(k 7 11 0x22420f2e56ae40b9b2d1f161af3b1656bd1ee6254b28fa6d28e9fa0ece17220a245cd36ab19055cedaeb98a9aaf3b0b9b2d1f164bc5ca8a2270347aac942ff57ba8d70c3d1ebb8b554fa4ec959c43ca322a32b389f72a041c652ac9a28c91ac51d076735c4197c597321c6e2ad5ccf45ce762ac61ed661e9a834eece106a9dae7e0a75a96c0fc869fa0e8f31)
(k 8 11 0x47a86c928624f9f2938995d45111920b964c96220b9188b29d4e2c998860dc48694592c452b7514e3051a29b2b50c3897243559450b52db0486a331121a51e32195db90e93514a82a61b514c457c833cb3c988712542eae56e35e8357ceec951d9c35d5664919a885ccc0d568f190b8ad35564c962228f430fb192d3251ae2ad934960cbc48d0621cc3558b911e51e7c3e973692cf45648464abb1514ca9920d752aac35b12c95c9845c57f4f8c39581964341d9c5c94b89649c6a20fb191c423ae47924a1253f9f4b9d38951cca51f53ec98889fa468305cd9cfeab1463c9965cb26633d))
(br 44
(k 8 13 0x276228d21a516562bea513a60d1686ab12b889452d582312a6d44435192db048ca5711b3a5428f2b88838a73514470629a38d4457e8e8ca57110f2222831fd926ccc6cea31562623fb5cf21e43ca8c88a75933d28a29a514e343a88aa9579ee2c2e67b678889d0ad55a4c9560cbc49e92364612ab11286562ab3129295ba820e1a9d0a72e622509fc86a32c110d8881e94f1927f0d508a9953c3b36831067f98a8ca694229cb72325b60a56ce51c41d1488d54558612754349222605421f5831997820cfe1a546a114226279246a13fb5c3c87907d3c8db673f8a28b952c453ac99ee34466765168e5151116ac127e51633674a8a4d9d552aa535493f96b19163a2c965e28427e8a0ab38dc5313fb267a0968724e3b8a1438cc464a3b262205acaebf7527e93d9e621a48750a0cb3aad47a3)
(k 8 13 0x12f052b26233d097a9d8319088d9cff3122a262c952ae4c0898cf67232a7910661888cb25e90b044850631283889568a0c32f0f33d5289ca0d2f5aa843ca72909421e5822e5394849ca849583ec6592c1c18c94e5212321e692c10799e982a13fa54364a3aab2141890a0c875c85d4e52111ec14a92f107192733d242b9b48cb13d41a7c43a8c4692141ab4468519d51541ae4962af3b49c4f8be3bcbc93cac2b4b95588313d24ae6222e490a54a22be9560d9cfe20cc910e515aeab24a15393a8e561074714628e8f19b39472ab45494a3c665e0a39dd9c41d1e7b1110e52646b38ab97b0415649d06a3b3953554b39fc24e52b250655a8c64d167b31276a989dcc464a7f3db389daadae14683a3c874643)))))
(br 100
(br 90
(br 74
(k 8 12 0x5542c87347c646091e272b1486ab2505cd048cb044eceeb1baacf4309ca4a41a08cf515830d296909822878b1b4a2204c1186408c36098ca8946be24a792a35523e7616f67679fc28ebac8551aa8b9171bad568655460979515637518263d7558d652192820d04bca8a516cec186e7450d192aa51a88bad54c4aeb194964250ca191e234fb25046d16f30d07367c65824ac2345d20939afc94a58c1c785908d39a3eeb1958e0cb3aea5692715fa19dc53892d54cbd0ee29b15523e76555675d4c6679ce8a2154b2a6cac846272b5529641b2b511b1429671532d9b3436097935abedc64b453e92725c3e9dd7301)
(br 88
(k 7 11 0x24ea5ce426ebe428a79c921ce9f4cba5e2ae2af562acb68f0aacbd36479071629c9de3c47c9d83af82c8ee20e2c3c9279c8a2a73b1c1d7d1325143538c107d60a9c9dc971e29cb8a6eeb1924a08f2d9f437907160ba60a9cda50d4b1274785296c7353d9ebe23c810a5929644d87547936eb01)
(br 81
(k 7 11 0x11ea50ba9d4ee9b0a73a8a734890dd5365d4a095998c961a0de8f19e831534ef1610675b8a6c23e7655a9602592624050a14a564c2564f2909664a890468fe6f26c8095432cb232c9fb888536cc4e61e459e628329cd2ad09f1dc35a182ad06554a6811b4af8b897422779882b6f25d6ab2b2ce5562b4315fb5831486eb3128e216865054a20475aac94b2b9)
(k 8 11 0x60a83250a3a6e830d27e09b53e2cc69036d9c939081b699653ab6ea51d3b92cc486a62056c9f473141898c9e034b0cb2e2592261a2874192855c345553f25808405361b4a37113e03d91cb38d2e216f169b53cecba09fb8957971758c8ab86d9c9f2f041e3c574293f0eb47ba955147478592ea85b3c065626cc13162aeaa15701b3a14ab88d2ca7d609049fa963a8851f475b894b679759d97632057a398c55f8615e8f8b18bab9534ee8e8f25e09f2be4e8f559284050a56dc4b8b3c54e8f252762df595567ea3dd66321))))
(br 86
(br 144
(k 7 10 0x9faeaa9db4b293f51eeb313322a425cda549a6ea424cb0da3c952694a957131b5a0c98d9484a621a48d5cdd50b3d1475ae6262cb5cc67b550ba95770f167923e762e5530b954f6e31263012fe4aeeac5cee8f25)
(br 81
(k 7 10 0x20cbfd2c92aca52cea08f95e76bf470cf9f82caac434b2409be561fcab167679426c9bc4e15f9599e23116d790267a0caf2701fcc4849a506a727e3648333ac19ae5628f2b1061b49580cfd1e1bd3b086cfcae4347e750d995a06ab2f83f1362c9a54e97)
(k 8 13 0xa5cc4a9abeaa8a520258dd64e0baa18acf414a79254d21ad430d24e54eb249e7a978a713bac931a5b5c31aa727d194b2036b27aa4cbece45531153014bcb39ac318813062a15992b04c0c049ea4a3535d566eb313a8319a54a790a1a4a686924d32d8280a573e7f15fa5820d067a868c125f4118b4fac64a10a58c96021622f2b6a7e968ad0ca09418acf4c6a970d3688f0634bd4c6361b3f10a9d901319569f1b89f14132e12429419ea974316e2ae4f673fd5c35cea031989167545424eab3a94b4b3c826cea8d49e5e262aa9d43aa95622934109795ac4b6863a993665b0421b2755c052ad9)))
(br 134
(k 8 12 0x3ca6c3a8631d696a9304978ab5185d16e559aca3228a34be4a28455182b4aae519a62a142a90fa50aacea9d15f1e67a041a8ce35d30cea0dcd722255e962235d979e44ba8d56a5139509821538dab89d09b88aa4c1a28a92e288aadb231b390d29d038dc51155b6451622a0aa414e2d294afd16cec1ce9110b1d05115494552c6b94f6760d7c60b3c0f2515b8b760dc4fe292aaa97392723641f5567938dc449d362de97112be97a462c85396d36a5b07062ae92a82a90a9bc94b88b64296ab9b365d49f4286a0aa4ab950daab8ea55a945d692156d9043b38656ce3fba95792aa4c1bc855b645b942c1b8d160295)
(k 8 12 0x9ac1404a9a8a29cc33fd7c888b9257112d301afcf4ab957b2941a98abd067a16c55e8295172a30c3dc94788a833daf94351458858d5e869eda539c19d40f33d4bc12fab9ea5e25d462bc58a3146b128235c367b18ebe304b12222a56251582951313f946b9bacec153451394ba8eea444afc067a5765eab1194965e141444d6b92d21acfea19e8afae54615725d72a32222ac88a833b97c9428d733d5286089f2c6975c84fb5c9755d5cd92ea156afd26ce304a34be4a24ea32a3579ee7424eab19e50d56b7519b2172970a560e344f6b2545728527a2dd115c64b09abe0c9d89795f9de2e4a222b99e8afd9c5061357a19fd2b15))))
(br 96
(br 134
(k 7 10 0x2b4a52ca84659012b59e5ba34b19632c6ada196395aac6b8cf17980ad48da28a39cd6324e33ce75f18619c87679bc5b94a5bb3a5421d2e4055e2b49392e569ae956195311ad75b86717f938bfc9cd611f6743c043392e0cf673594359d0ead55d2c808ad1ae8d438ad9482cea1abc040b694a36ced75b8b38a2d9ca7b1c042091a14a55c834993ab5572f)
(br 86
(k 7 11 0x25e7f09752d5c14ad95586d50c9cb39496c96a2eab1149b3d2eae19e97157366922d52b674be2a14babdb46c8b152eaf4991d0c15781294fe2d52a90843d9cb1173218086c9d4b51593fa1c4b8cf5aa5425cab6cac49faa721b6849eb27f0ab58b66932b1623fa422b258d5ca999f214b87f55c32e77215587d276a3a3c49d43559e4a195947a556b25)
(k 8 13 0xfe2beabb5cb69705a35d0e23cea35d1ab11572f0aba564a55d191724683994295b3a5f436bc5415e32187930eb5301c965624ace64a254538a714267172539d42ad4e5990847a9d6233c5799d2b1908f90825d472ca3c169afa051e7d5887d29a1c9652b2595855cbc14e8f208a1a29723ec84a189314e9b3eac450cab9781876d28a8d20a3c559f642631194965e156b95164208f3ad143aa948c8b4c668a529f5625905bd0d360e7795796706310a3d8630d7229c26ca215cc6c32dcb3a96cf3ea5602b5)))
(br 108
(k 7 11 0x9583c9c6ceab4ec3452d23a4894a7ca94687955ab4254ab86846a7c3caac20d234fd5c4f86711d1b472a629452a34abb394321b6328d3e8756880a944ed435599d57163475ab2c35d2700ee979c9d54218c755492755a561a4ac29b214192b51d973116d556724fc340faa298cab4a85d90c056ac3)
(k 8 12 0x3f8ab51a7c1529f468554da7f30e8555ab4b50b3aad0a5a8569671caad46a51060bacb92555e76a5c045396f4bcac4b8ab8089741a556a15242c84419fcaba421acfeab0630b1c6a426d2394e9714e1752e25d2ab556b3ca1858d0655d3e958a8b755cab568ab89fa391cbe9dc5f4ef6705720ca5c04fa0aa8350967a1a556ac3143809521b41b50e975889d10e97287012a651ef311153419e8ab978b99574ba1c35820c7fa0a7ca543a743f9414f4a8d0eae958a88b13e7f098a424d10e484d6694f90358a5c1a4da45858d5cc0aab2142aad5ad7))))))
(br 90
(br 138
(k 8 14 0x15515f91a54a32c64fcdbadca88a72ae7f77aacbc324d591815b2364d652a49d464e4304a7dc68b232724e4f24e4ad609934100ee89c0ce4ad6483bb2c3bad27968d565f0d019c9d649412bf2360a545b6ee2c691103afb0686556764ee8279ac94103055a8fa0cee4250caeaaea1860dc68b23182a189f86d042dcac8cf8728363648489e43394a5cd8caf68d565f251350c655c8d674a89f26b3f097566aeb3ced4655c64cec536e2aacfe4207d29f575d0bcd75a2910a7345021dca7ae85c85ceaf0d1ab6720af27741886a9a8115f5d4fd8c3025cc58d3e81eb9dcc0ada3cda4b968d54659562ba915e9670daa79db265f19)
(br 146
(br 144
(k 7 9 0x9d9e4cb997c5b041e6768f0af27618d2ba3b04fa097abcec5ed834747c640ebad568254665ccab27b051f410af5b84be1e9e0f256c81dcd8757b542af4f19f0e2acbdbab265e5743a8c90eab42cad557d3429f0e1653ee1cf257af68f55)
(k 8 12 0x5b55d0acd0c8cb04aaa86a289ad0eaf41baa54282bfd5e762744c59375a1a8c3e8a325ebe2af3b17a57cb8d5ebb438cac42f686304793e8b755e8250caf58c30ecbd74f2a7197b78c9346c6b714fb18b99dcf357aacbcba9592f3759d858dce8a0a73e8a31e51f3bb481ba768f192a32769ad6498cbe832721a9a9652ef57918d5aa865a077715d9da069b6490d50c60c8ca2adaa1d04c6a03550ab91f6511e9d688d12245f6be9d64d652a15e8150408359a08af8837598b254614a7d34440d3a4c5913ed7c5e99650eaf23065d8cfa13bba9b5a258caf0672bf632bf539114f755ed556339))
(br 134
(k 8 12 0xaf23d1cb716e772024056e55d9cc6a621971995853e0557918b6c8d29a58366aa5b683230c1c6c644058329979e49a8bd2a2cb36656305412575191a542865e98a52262bd262aab6656a309fb04ada025554bab93e5e365465546ca8c2ab2fc092a2f546a70afa089794781aaade573909fab72f28e7225498a8ebe2552f9195b2b6156d10ab80b066a574ad99375989e44c59217598b5602a30c19a823ecf71a2a569727)
(br 154
(k 7 13 0x51d5759e422ca50ebcb2de4b2aaf67938abc869f4b0d506d4ca736d5764355036aeb7d536966845de5f8113faace6474325e1b32729a23e4f4724f01a5a4648429ad590cbeab312ea9786cd9d759390115ad19c8256de4bf4e58f2f39aa85bdbe472b051a85aa4ad82156d12f2b3a0c626daa68b1aed54a5d1c2371a5141b51f75b6858b06bb019f97526455cdac12035d5364319)
(k 8 13 0x6cabd5190cc4418a395195cfd4656d65107512a24c6cb2b90c6497829d4629e5f2b9c8ac9315189d89da347db6a9a814c65f3f8c8a6cfc6546397abb0115e2bc68cfb8714d5095b3f4194e13fa6d95732b17a6c8b28750120252d07672ca24ca12f482a7c38bda88ad0a141af67e4044ff3aad25f5d2f4b2d355f3190d548087520d0114eb8976624c5192628ca9c93a33015184fd7a2bd3f246a70baa6d6cfb310faa6c642a2319f6aa5ad55aec064345)))))
(br 100
(br 134
(br 138
(k 6 9 0x146acc942b3452b33dafc9ca193f5045071a5c6ee95ac8d10a1d19641a279b4a8b770bdb5aeb8d9ec8cc086cadcad11675b88569b48312acb12ad955848cf45c507451696897748d557b2f)
(k 8 13 0x4f57b454bc14b619e9820df6514ecb0c12c8c1b0af68a5d4142a3b4d15b32b28a1415868a95ac82d34f55ade9628abd0b729ed2ab97859553695167b231312d23cd26220d598c443567b695482f4ab97d258228c9fb546252a28dab496c854dd42f56e2f4cbaceab27cbc2f67e157014e8a92b2a4d9ebe2744e917a3a5a8cb8867b088f0b3a93114e8de963649119e53b044890160d26be95a2c9c9e9472e23cd6c5bd3e962f45e8d755a2c5595552d7a9f9784bd4a6a9e42768a529aaa31571e67a5fc8894430511c48a39514fa34a8d55fc1fe8d475f938afb65272b297b5c5672e157116b86cd7e4e6f17a4f59612b5f555b3619595f30eaf8a3b2d49baa8c65d664b39))
(br 138
(br 158
(k 7 12 0x13b31b2f2434113a568ad3a95610a910a8e76d7455ec8c4789d68a42050d568a29e8b5ca1428a765e1515c8bda2a14b48a1a2a764785125215726853950884a44a109a5fea3894e43c8b1d2447dc522a0c952a28c51a841e71aabd055b5925e9d92f4ee3291850b0ebed518f0d755ebed15064a13f73169ba9693454136aae5e1ae8527ecfdde4743)
(k 8 12 0x1b2ad2da17b5715a2457b9d5b6ea951235ea82b6969505a215aab4ec35d0a546eebdaacbc5b6ea1755b51a5ecec304d54697b3f9096d5444ed1a952ae5b6769d0916244fd2285aa855e2c83a8af65f1913a2835756860860d7efa9d085d686e304853fab413b4317a5bab94108229ebf3b0a9b06af433f8691dd7d06742af523754a8a0a3cc58afa3e4f3b09ba0d0d460796b84130433dd51f3b908a30d74e95b711064eaac27d5a0af161569d2aaadbacec52822d074f50eaa2aa83a2af65f25))
(br 146
(br 94
(k 6 9 0xaea8aa3060de6d32f28a0a347aa6ea11ea3b4c9c60922131bbac375518d128a3c9222949168ddc1c553619ece49daee575613e97235c6768e8b2cac18c8a2a14224f2a28a38fa8342e1cd0dd6ab21)
(k 8 13 0x2427d27488cf454890c454e1064d986a929f066314651d4e28c90c4503c591140d067507e213435244d94703ac9399ed7c2be9b5488f2e54627b5f53cec09d61a722ae7729cc384d7e7a1629d4f44f6d21973991e0c27546207ad1f481a229d5889c8889f54384d8c799ed7cea28c5d61225cc1d76d206c54dd40daea6fafac4538a793cbc2877507d3d8c75f84cf67649d451469d19629e121f64f3d55a944be06276722beb11173d84865ce454ebf0916297c0c6e276ac8abb467b090afb5ccf32d2a9ece4fe11e4e94132c3594f033cce4409620d33b32d03afc254655c60aea8f0f2bda06d70f21e6064bd4742d5642ad))
(k 8 12 0x12345062457f479db5cc68b19052dd552a88a9a2c9c51553a5a5e1f456e62508a5514433ed7e4e16954d86562ee3e9fc4a8d1218b7a5a74284bba8b31b2aa498aba2acb7bba969191ce43694510a954184455683a598921632175466636514345548a5d943189fb5841d2eaa13e5398c538cf554584592a4c50b6512a42d54f38705753e85aa8b0a0e8b512ca5571a554da62561a288c89fb589f5a451186c28342cfcfb2114214288a554e13aa123295548a92958652d6e4252130c84abab7027ea398b665640cd94c642adaa91914b57d3a59663270ea515521d41be4f5f4eaae1a47914231a46922e34b4bd2b88ce4ab94b888b5d5c42d95110c322d7227ea154e54ea13f1e50b6529711b89759dc867ad5))))
(br 140
(br 138
(k 8 12 0x1dd064fd5c915787d27c915ba54578a150ca1b0c41b46c64846125e55e468327c196859ea9a91aa861d8c3590ed74eae42dcab979aec129a142bcade5e1594852f50b0455e5e91adc22d422768753ae5aed50429476794821522aac867e10c5fece536438d24235cf235d56859d80eec3b0d545de8635ebe9fcf646085ab87d3fb445b9562bcab2c90a21d96911965584fdcc57aad222e33d2c268d34123719e824d22d1a69042467b7941d8c5082aa8d7227d7721d224f421506b90f21e50b6968d543025ce64559555cedcda2af1658cb1aa35718babac658ee74d41b5e5ebd)
(br 106
(k 8 13 0x35c2e53d6bcec5c8b7a28a5b5d83350a9b48b49474da8828ecebd2de8b2b2569e886cac0b7593c8692e54769548a3cc45e93a30d52950832857a2844ba256ea3a2853cbc2f74b25e6b01095a688da2cad833f0c628eb914780b050e28e8733c9a8b713b958af80b068a20450adc5790ab9aae351a10b552033f1821837b4c83ad1d2b0c1a390f0157934808a96189f8f4d75c84ab0cc11423e9aeb9c396e9714255d72142c32dce60b9c3caeca8303aae68e958578eac13985ba772ba88b70bda148eb90a157823e8eaf2796ec180a369a32b0113251d4254b0c07941d2c80cfd4254adc2bd756f4ba91831b5d5225c8311c51cbf651af2342ae67a0af15f4d3ad1c91cac9fb161334560a845968e52cd79e86b9f6aa79095d9420d5451cf448e7a99428819164940b47131c3cad235483ed541f50a52f2b3d3ca0d7b21)
(k 7 12 0x274a3865a5656c128a5454510747988a1a8ab128a516873d928b3d144beaa2ef2328f31a2cf67e2977114bb894b6b82d683c39f531a3d9418741dae8f4512251eae2469a2a37f0f22173a2169ac33ed54979731ae761825b27a1af872d9e40cde64869fabb0e83a3c9642bd)))
(br 145
(br 106
(k 8 12 0x7722d7248490d552b5eabc568d70fc9f8d71af9515a6be86a6334992b35adc6183899d1dd2ac360d5e22a60abc23ceaa58378ea919eb0ebe182af21a9e93d90b0d321dc52cee8b090a9e9548a3c6ba62a727a16c2dcf71610da5b0692b75ea849092f27f215e95729caaa9625aae1732153af55e2fe9cd2d5705d5e8d1d2ceed76184e756a5d4c90cac5561a95cfd6e8324a95921255ae4844aabc57cac2561290b5d72142791421dd5e951221d54b4f4f227b394ad7c9e8f2996196e97)
(br 94
(k 8 14 0x4c6b74b12936692ad2aaa2955a59552ab4597cfc2f6abdfc11783aeda563252d2a2945868c32b64e344a906be7cfe584d1b49e45243ea97653c8954c54b164a291052da5a25484a94522524b497752f3f653caac0f38d274fe29765274aae352214bcfad365368d1b3b87a2a86720a19fa0cb8a732715a12b2da9f0ecb2a652efe61c3cdd69ed790cf418491236869093f161aad1435d55ab883a2c944feee60d7713f9f6bd0e5e2be9fd54322beae2914a94429526a186be3d733e9e46baaa244b59a3691a5636ef5512395091b4dc413f61965237d2882dce69106beacb6930d7c79abb99f4f28314e245ae8d18722ec22a64fe1d3f2ca867b15)
(k 7 11 0x2c42c58211aaacd4236b225c8d58d0eaead0cb2ad5a2b5833902db5eae609b22b457d2a56b0455d2ab9ac8d90b9c9b5e5e055dd6829509d6bcbc5a55755b444689d2b6b235cab97b064a32cd70a55796e0a143a96d22acb730e16eeecb48b467b150ab13e43ab4234ef3f65825e7e93a558636456a5f150c8cfdb215b2f8aadda2234569ae9392b9fcbc05d6537fa4c9d5a6bd2d830d)))
(k 8 12 0xad0ad33ecf352de1bec72f15a5ad552d69d295733d2962de5e16f2f8a94b2524ae722462b2f60c3460865d6445c84bca7255d27978bc9b642c1568659ae8d0692a916ad16997b440c78b0d77956b0429f354a8a4cd6b22b455c56b66c735b38366cf6335e5f4328655dae31aaa31a635555a35d4a2c6a526aaa943b1d5d8d68cf62a16997ce44f56997c5411a56c548895a52ce65ec18693915b40d579cca4b2c9c0da1450767338ad18fc3955595166d2b62153ec795763d16836bc8455cb7978809a335b0460a5cb71b2528a55557b399497f06e953446c8d9149a2dc5226155abd10ab1842d6c3f81dd9d0e4d4d749568339e4428510a127a16ce870be4d6fe2154517556b6335b39ae02c193c3696ab))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x2080008000000000000000000000000000, 0x208402a2200000000000000000000000000) :=
  (br 125
(br 134
(br 144
(br 145
(br 66
(k 7 11 0x57462d6465daca2dd41b331a686290f57a0dfc5b6ae087a7d5d1629f499f88ca9f1a17bab98c8b18353bfaec68cc63b8608ec5eaac506aebbbd98d25ac551575a9b5c55847578a2af52d5392f6bcacb9a323344bd4ad1578a55d9492d6bae8529112949b34d5e85da04d129433cd9419ae9508335cfa96af5725fd2d0d9a6981abcfcd08ea9497d1d48b6cdd55b55)
(br 187
(k 7 9 0xa53142e856dd526bd2e45fc9fd5d1e2aad10eac53babc66893c7830516c9a48d796862ccc62982bfa4c2ea715a2645edd49fab4aa334bd35c2084566ab68a29c22efe93528d71aebd0a745b24cd4aaac5295a173a4d5ca4cfe4e63d7b0a5418bf9947949d4dae2bc9e95a170bd9e9e54ebb)
(k 8 13 0x57cacaaa5c478aaabe8b4fd5e5dc9c56e5ed709fb2e4e12f870996595b2729ed79787d0a8aadae953141d52a65845c9d06adba83652aad0a52a295314d12e8628fd3256cb5cf53f56c9c9e956a78a9a9ebb0beabbf85ea5e5ed716e345155a2058a11666a572a27ead13dbaa56fa0578d52b7519a9914e648cd4bab4ea4b49498acb15d35e82a4dfc56955bc94962d5d4a364cb2feaf2aa972be2935f9f85fea72dcb88b08ba9cb4cbc3a9c4fcd95d93f658a4abe8b155afcfd5f2704b52733a9a5e32ebed7d18acb14d914e4fe4ecb0c552895294c52e92d2bccb4c853b158253da129f8756cbca7865a5ad7a08a5316937f0d9648d76083aa658a15396a9c579456ca54cb56dd71a5915a68d5b4bc55d7dae1b2ab13f6caec9f8eebfabe4e5ccada2ca2951a0decaacfeae6f)))
(br 153
(k 8 12 0x131b7a9f7155442849e3c9ec44aaa16be2b53da59550c1214f69fd4c4997a32454cae235fcba9c53d5a2b4b895352592af3b85764a25b25b89252b6ff530c55d9115259254d3156ea4c68bad4ee33d53ddcb48ba8c13164b4913168d46ca12595d4468eaa1f6574daf95553498aab7fa5c9c545465fc5550a4dda466e9e15eff77c78b6dc45ddfea65241754aa6ceec93160d14de2e5e0eec5edd9b4ad567f570c5296d29882a90abd0dac5a697d14d5a58a29f7727b9f2ee675ea5ca78d9a6cc6ea054cf3774b8346fe85085bddd52598af6a2314a9af44f6a6a510a62885136c54b91117a62e254b690a5a99722ff535ecc65a14f4bb46630ad4bd4cb9ade53d2e9f0855294e3466354d26bb2dea689309c1e6ee223a9538a54b98ea624b5f53e5653c64e4b6f4fa6d82d7)
(br 169
(k 7 10 0x15718abcaa3670d4d9f26554ad2aba917f6bdceef2d15a4ba92a6cf425ad7bf849a5ad72ff8717fc3a572a5c68b3134a15b3dba93d5b4e609ea9f7556e1c5395a182635dddf1a12e53e1c53ddc53e4c4a8d95a70f4d0cf4b8569cd4e15aa719e97bbdd6ab3f0e65bdae33d6928b6f176494674d80fe8ac139e4ece0e635e631cdae2f4c543a7c5fd06af11641898ee4b4a149b39a9f0f2b)
(br 81
(k 7 10 0x2fcfd4b155196bb9fd9c9fa5c9588b29b8759e964ac548bd444a2c99fa9c2935f52e62256c532e9a324b5cf4b599aad4ae7f2715d62888d746495e2975796e154a32c2b32b3cb169b8329617e7e5154d18b2b0c5378cb64cfca6865936c99fd5cee0c53bcbcaacfd2e2cf2b1174b2aadb97615cc595cfd4e29462d3464cc42b3674f592204d930eadaa85e9b36b95cfe4f93)
(k 8 13 0xc1b39762ed8a5ed6765d145af1b3d1aea48750c66f2158dbd852936bb1aeabb38b6ab63ce4ca4d9ca29d43053662c953f2f16b9395f6b8305374d28a5352b9129b25b3cac32d5a4ad726294b1725bc5399d7a24aaf62d342feb8a2e4e14e8b2fe9fa5d6d120c956d153d14d0afcb4594d4fd2c5565a29fab3b93e3345970aae95ac91922f45557756d745cbca2ad25943ee1e9b2b5299e83151ad8ad56e8a5d432eeb5b9e8d114d33aec3657a19d77559f8b3dc55514e29ecf111af5716714a8b6b88b539a13153f7fa58bb2ceab98c2837f6ba7c34a7a296ad98c9ee693)))))
(br 150
(br 102
(k 8 12 0xa30ee49e5665c95dfc42aee7780abc24e0295833eee8328cee142554b74528d164652b6088328a516a2b0aa4a2c64168ea1122d418aaa24aac650a313554aec3695ea9c2f483aa8a0a948cb068e36424cf6a908354a9602cb177998a55168619e9fa9e5614a79366021433b8793660249e56af40b1414689b0828d14cf14689ac8319d493132a528a29d01519973f26695b3cee2bd594647f364224d991a8d1625ccf297410833a9aa2264b59049996ca266a76a8970dc41dac596033f3ad8552ad)
(br 81
(k 8 13 0xad03da7c9888343ab4eab90755caf41d44b9e54260d5a27e4c4466d33fa385feb36924783959d4458a7159b4d1e568315998ab572225314fcad12b1384fd1e812b8894c42fcfd0eb909f8fc6354a9d76d528a51d6727e7a59cee27b4728e9f0ad438ef67c296b27d4398a4611943aec5296b48d635d8c595ea5079baaf4eb6914e3ba642f8871dcda17d2f0532b50e3bd9d4b019fb2c136871dc42a7cae8b39b49fa3a944bcee4fa5ed214e6315a774ae46087b3cac15c2fa1cdabb13e992b2b386da388705fa39b576167379353f692ce17c4a4eb750bf2f05f43d9cda594b2ad7672872f3bc067ec5)
(br 67
(k 8 14 0x52c52da4a5cc497c8c2b55e22c834fb6426226ed2a953b541b4755493d4bd4a28f33989339f898a7e20d52d509fa6daab915328ec3d2e6228b5991ab5b206d54b5454929369674bed2a5153a58a5d4d33a3cc4aba5e4bcdb236baec4fc89538b4ccc52926492669196dae48c48d06ad2e5b2bd0b4a94f22b4da167529b456b64b22b427ebb36a94de2b42ee472f1321ded20e6a2d8e7f6742b2c2bc5d9bc419729b1653c93aa513e97b4865eaf594be461724495a6d2146c823aecda3310a214b61ac9b04dda72e471dcda32e3bd85b275266296852d9b2a128e48c91e1d8b5d97c5d81b5779b398cba1d9e7ec530e32f3fab8bacfc54e7f870a4dfea658e7f57ac89595aabac74315966ce62b56b20365a1cfececf)
(br 60
(k 7 11 0x2aea927e4fea691ae42a53f5db545a68e5a67ec515709f99dced255cd7918b4cce8e585551474daaa5dec3339f8133bbabd8b0114e32cd9bbd5459ed347a1cbc29d762fe936b92905cdb573a9a5c6b86cd9d76c1bb8b0af4caa9662405195844f976d99fd2c53829d0152b5c20d36d55d8ab8b653b5d7a1b41dd079129d8a0db8d19e9fd5cba8861d57a327895954a1337562da5973d)
(k 8 12 0xead93549f96b98af49fb1410249a9d5a6b88b0c6652cabe8934fecec54fb042a54e1b424745189a4a95ae1333aa9daaa95d85a5ae3554ea95e87710c232ada294a6d352b48b4ab3a30ad32e268a1ae8f1dd4aa965865ab4292892855ec50436588ca934527f3317b6962a741d43a8cb4514ed55e87513f48ec74565aa4d73d01ae9b4fb06e62de316ee970a5dc55a13f69a3b045deaa316033fa189f097d18ef7706bdcd3f69062c06ef3f999590a7c6d8465d54d7918d509731b5c2b4da48d522b5b248daebb169539236b88b25db2bd28629e7e1773f91b2c5395a525675d84dd9d3348daec12e933173432ce1775799cfca3b046bc8c9f2f)))))
(br 147
(br 81
(k 8 11 0x2b74642b2c3b8be526cec51924f49ecc49ec8cb5a464f6c73f659752141dc21cf596a505f509764ad72d5b4aa4488bd5d8b2cad721619ec8d97512b2143014e9230ee53a2ca4cfd522933f12b26abc1355e605499fa14a4a758a2a452ab44ea7f6b0a5aface66e7e27ed7932d65ae7f2365d143b9722564af465f9f8d527f9328eb5cbd4b988cb27ead0955697a5258a4bd967791898ab456aec2569aa4b146969642ae512d9044da523056d9c95d86cb3fa285394b6931f231566356950963b2cfe7acd)
(br 145
(k 7 11 0x1dd574fc4e95a430eeac85482d48af67a8f0ad0b6afa2c99a8a835e9631dc2dac73f6596105d5529564cf692a731ebf8c9152c7a0c57e7a978a9c7b2cee6054958c4f702a4d6d574596135f6329214ea928b59b0b2429e5e0cb3d8a7d1dde8b559fabc4f6c62c73d27850ab549516f627b8113d64d2557458c92eebdd544f72f639faac61e7e3c96328ab5ac73f9e85ce937b22c526f6b5cfe5ebb)
(br 153
(k 7 11 0x27b2b1dc0c53d9df1e95a0ca597f27a4c958cd30460e84609a5261dc3bddc1dd8a5a59a7b41a9c14dbfd2d2625f7314dbfd2cf69f018d4b6953456b065e142c99e8c166aac17c578eef64f94d173bacc4f21e54d9e94d3045a54d306f66327e5ebb)
(k 8 11 0x3047b17aa70cd4297a12ab96caac364f22f4d943aec5668e2ba66a967a2cf4d52419a2d488b0aaed33d9fb2c4fece292d9ac89d9e93159c448cb98d64364c1a4947177672ce9fa2cbca88c926432cc63bddc2ed42579bd3b3db99cc5158a6c945364216ca2eca7a28af62da4578abb388b2ff4b4fd6d1229254d744067acd256a48cd80d154a2ced906cb169a7b1b23669a19a85316d2890a4e36ba2c33d66a96c6831964e9521b298d2ca8cf4f265c3068aad4f52a0ace1462d86020d3615655b452020cf615655b3d669651a49d09fad94b3d0ee4f5594fa9651477afcc43c85f15965e8cc61826b2975b4fd1ee693))))
(br 153
(k 8 14 0x183732d251d7b0a7d1dde7f6109db49834f2e655e7f3d195595822e76913f1036960ea4be2ef4550d244d93f32e9fdf45f2fa27e9b649d52a5dc5153a5eeea60d1e962a45d58954d167b3113f18a77518bad855f2c258e933f053703615ee5d4e25e7b0ad55a5cb0a6232432552af2eab0af67a1533da4a9eee53c6cae73129f49149a9cf42aee72f6b85559b4129e53d83518c117ca197d26af2314e1837f2debfb5c53af777a594f14f5b462d253b5d1aed914313fa9539aec197ca491aae1773268a262c95482937d5ccc69b60a56ea48cc92463255f4517322226e93913196f5cc734fb065e2b45690154513891615395b7916153b259b2513f17fb4a7f970c14fd9f55d1d9a2ba3372e6bd7e7b2b)
(br 145
(k 8 11 0x65b1abb19b2b2322443652a5cab72e9706cab5561927b15209156d552657b2cef770c5c68c517d46216d227a5565e2dda43149365a44a098d5867aa3c785714566d7c6692fbdac654f0e06ba2cf4a2cbc24c45b268acdbbabf02464585932f2d6b1cf42467a27ac9359450ca914adde92a70a6b65458ca92a88a28cb6cd55495452a192aac6458723416688cac39797819761cb9492c2a7a1d779b15a21d778d08ca8acbb0d8eb357)
(k 8 12 0x6ca8c1b37764d0c25c27592a71b34714553e4d465a4d952ca2cf6a7112ce98a7a364aaada53b363218a5c97c9e9362fa1c3343a8fe8e9719aa71b20c988b02a766c67462745dd67bab24b4ade366ef55a1cbc404f2192a7192a905f5d92ed916bdb8c931603935192f364364a7bb8c10a33bb66cec94068632c6328c1cd2259ca951d7429cc6c114bbb856dd421d3e51b16ced9b1ca488b4e214e6604a68e711b394d0631ed9ba730269e23671925e8a0c058a17cbd95c6299a7b53e4c33622478b92f85f19b110bf8743864d7545145b082fd1d42cd53e8d465a45970a28f036318a5e8a3516ca326ab05e97d46776cd9e872b))))))
(br 144
(br 146
(br 153
(k 8 13 0x2da2f4f25dd4425b5d57d4e2b2bc87319efeafa6dae2eeaf530f266854dae9b4a9495e8bfa9c4db5d274fe842b43ba541377fa9896a6cef93abb3c5c6a625b9757d4e16a4b55b53096ad5363053b0a9a9cb55b6f153569539dd7dae2f5515655f93cc493997197b7cb43e87d2e32d409735bd3fa95c8d75ecafcac6baf657e56952de9fac8c110abd18296b16934d1a92b6f65654d55c0c9a8a9f1f7331867ad4ad292a8b2418da34db5cee14ec92ec4b5521768162849b5d4a9b0bb2a65aad0ee5d57d4b716d7cf409b53c458218d538ef1163d5e1c3b8a9c60aecd796e5ea777)
(br 169
(k 7 11 0x1755fd6f0631cd4e15abf8ad5fce6a5b7d9cbf97f399ae5fd4d4c5c33184d982a735c5c89b40b14b88ce1cee69eaf4f222c9711649864d9ca694d84dfce6a70b90c6c956a7ad752e1c35f521bb4db5f2622c64e4cbfb267367909a6d5c117871454e70e73538bb1165d98cc3ade736b8b394539b5c59d8aa7c9896d9d9e189b3e4c3332d5ce1e9b2b)
(br 185
(k 7 12 0x15f18367684b3e1c60997669a4b8b273b2f6306ce2933118367056cc59677af94527eb61760bf57318a73bdec635716082f577715546594b0fa6d9c528b8a9d826758a9f9795915b939dc2955a30aa564d9c5c54e569196758a136a764a7e76029c9b8ce1d8b4d1762b64e61d2718b670aea54f75f53b065673)
(k 8 12 0x27a42692bdd7c64b161dd2e2f74db3cbca6cac93cec32c9ed969a2f4cbaf94dab95759c536ce30a8c97c77abdee5e29b67959579d8608ad65d053d28a2b7175f55c65959a2a7b5b0bd3c98f1828b5698f15a5ea2dae1af6f4fced279327a4f69a534578c945d7d4a24f4d33ca299e6ae9b67958c8967cdd5c55d4b7708caf6b656d8552d24938bb14a95eaece3172d22ca2d9eae117a314a21a8b67b7d365e1099682b4ef5764844d5d494ed964f4ab877cba932fbba941deae2b4a5b39719d8294c22948144ab59a2f427eb2af13f2d62d354783))))
(br 150
(br 94
(k 8 13 0x27ec52e44282250b4d3c889948a6a0c28e46716c889296611121914feef2338b655a29b2b0855292ead0a595a6140aa2895cd545565ea99579199551442d54a6ae4a6b16e695d24296ad32c2e55a97c380fca32e52eadbb93f1762c47d9595a51512c15393b13352ede2e733bbd345c8b9328b29955544854cc26556dfdaf31054e7f714af12424cb5682ed4f4b1973f88899ddcb398b3fba8b4b5eaf3d14d97a765a4aaace59e5668e974d41829e9b4b06bdb6af3b0a7a6814e63c3d3677734989fdac5ad8b4d3349fda462ad266e4c1dc9f4be0d4719)
(br 98
(k 7 12 0x53a4c9d9277310e516ce87d2410ebbb3839aecb3a0c39a14a494a9b53cac4d9960be296ce875d8469dc1ace22687120d5a7504bd65126cb355e10eb5246498e6852329793243c8da69e54f5527e8782a73faae5d2e2d4a529609ddcd53bf9ce56a4b054e4cd53097aaa5793153b49d449cedae52c5b4eea302954d979dd47830539cf0f732d2a6d4ece9f)
(k 8 13 0x29c13ec138cc40a7b9b053f1910aba887aac8c8a795b3c8c88d44487d36aad94092b2334b26d3eb911953b344eefe1733436db5967a6d1467983658c8cb5dc2d59e1ad82a7988c9c8cc9cfc878bfd6421573653ab3c226b284b36aa13fa2b2c4feca19789a294b087b2d4efe566eb31548529ae4bb64c983bd9d46cb0a739a322a699a9c4cefed798b053e08d329233a8a6cc55552b644ad3f3396743852db498d4daebb2329e8919c45292e91a0c84912a7aab348c92312f5398b0516ad)))
(br 102
(br 158
(k 7 10 0x52b2c8cd345a996628894642a55f6b56dc4256ae07327fb74ac454ec924e5e927579096c4a0a6442499cfd2a45ab6ae224c3a7f1918156c269b5518749d5ea69671924fe12a788cac658b2d7d5761d1632d23197539f8b295529516ad13326620f8e471dd5a53a544ceae4cd2393b455f39)
(k 8 12 0x5ae156514112b57a7eb54ab6457851cad2a4ac57a06dac51564eca0e3539ad87f24eaf95b44b2832aacaf65973688aca12613025ceb284a2429506157cc9845beae594ab655a12b3f302303594488312b41a55b2af62d542155ac2973aa8c2a171a5545793b5395a95448049cfcd3b50b3554aab5b230ea72bcd162c6427232aac41abd9615f572765357a4e516a78c89327e952728b27e3053f4a9174f14ec690b2b091d5e7e10e93e5c519dd5e2af3f1b297a721deaeaf4a848e5ed930691d5d175513b3195e608abc8e7e6344ecd9c3ce448eaa9cd5d1719568cb159366aa20e56af14e4ae7e12b8ca9d821072b57a558b45))
(br 98
(br 158
(k 7 10 0x26c634d749aec9dabca49923125d446124ec4989351e4c54cce499cc1753f5a95e3ba284252ea52bc5a9527e5793f48a122233fc98baabc25e7f113a8d72b6a6c9e7617393a129f9dc4253f51b2cb9884dd54b4ff2693b3a7c8ca124fc99907c7338970ad9f8a584aec1dc87e98848b44893e49b5a8cfa554a9a7e5d523dc8ccb88796be7c5c67e0f33fba83c90c3c8db4ba699d26bd)
(k 8 11 0x25c95a9c5d88c9b55a556a6526473f0ad0e649a9cbac112f55d5a54c939dabc43cc9ba932608c90a0d542bed72b33a36da62509276af05cce69b95b06ba23495e2495b6452a1e22657850c3a9e5719a6a542d4b26446c973a096a59c28b9b06323052f2825a9936d2334d368c14bc4b94a60db44454a9f89760e34958c187d351a1cc56f2621f5ba6a4c1cee66b1068729a55726a356a7c464399234192314fc6cfd479b2895320cce2eca6aa691a0c2bcee4fd2ea3b797353cb9d2488891b66eb5529a9fc6526bd))
(k 7 10 0x254892a45a94bc48aea962229509ba9f429cfa29d52ad2624a8c9528559f45b4cf6749e564a455b46832f248d3f8ca54938b4c9d5611e9357d6eaad10bac9cb1b885ad47270aabaac6aa2464267ea730e5ac49e4e7f670ba24649568529f4952b6ea1e452c269b27c6b2c424c3a8a49c490956a225dc11693c3aa34b4269a326932c45dea733153af95f5898f29353bbc8eead7)))))
(br 132
(br 94
(br 146
(k 8 13 0x68ec7471069e8cbacf63a3866e44a1a7b2d14ec9c2a944f8952b5165f4a1b0e41b254a3149e92c50d078321ecd44d6c878a1c3c5d94ea3c18a324ca51961070f53a26ce1126d2bc25b710cb44c3f068397d346689ddcce6498b117197d146697158d5e86c117197957a1a8b2312f879470d731cbc878a31429562a96ee13e87a248f106a5ad8938a54a947672ca44cbcabcf69a1134323218d12951261138123e86b1608912ec55e5ed791d245899a4f42568aa72eeee516b6095a2d9c49997579d8a8e7d451ae528cb60d5c59d3e2b5471176753c3e862e745171a1ac4cd91d4c538aea9d9a51d2735cd08e6a760850d46a2a9c97b5e472b)
(br 150
(k 7 12 0x2c53f2cac4d7428d072b12eba90a4fcca48ee62af2356a576d09fcbd5a14ead949454fc50f06a333657611534b862e8caea8aa732d4a3142b51119d8aa715a516c6cb9fcf4b38d797a962c289a696921420d4e7db2841a5d8a08353d0c66b0656286a289751a9c4f58acb9fc640cab1514d58c832a8ad5185429aad714a4f68acb449423521254361354226c26adc4a5851dadaaba89196d2bb0df58b49)
(k 8 12 0x8792f4ac649785da9e4e4fc5d949538ad51cbe32d50cecbd4e2352a29e322c28d4655a27ea30a39fca4296cf2b044da523a1a7e16741e0d7348cb9c3e921cc5290691aec52a8e572f62d140c5c495a97ae9439f9871939fa8d7388852d8cb4856e96d74b87905db1946c952d7432d45c6859d4acb111a2946a7b1cfe522944fd8c56cadb24a3da54b5d28e22451ed2a5b1d2451d4b5ad935196114a4ad36c73f93862d84518c959e8a0bb89079d2947a1d86d2a52d629ce657d67a1895334c551cfe573d)))
(br 104
(k 6 9 0x2bc5d97749d5f6924f57044aee4e2c34995a448c89fa1d272b556464abc8d275785292f49e7e95aac95a4e49c93caed246527ababe7acd048ceecf58888cad235d8935269ad5)
(k 8 15 0x16312773938beac4eecb13935d8225a895db5416343d14a36592f2862bb63948a393cf422367438e6a9967a18b1498cb404cb8ee189b19dc8db393459cef6b51cb58a14727246d5101b0a7aa4cb5533f19e60822d624ab04cf04aa9f0a10e58d9d9e59c1cd4eb160a964a48c1cc979ed4e246a751d140624ca8e7f3d1274189ed1e920da712c4388ee41a8c56820ecea32c65a2b67b85529671673d9cd432ce20367968950ef6b9ea8e7e12a256b2979cd829f6293d12353c9433e4a08352a8d5a0c6419fc192752167e91a8d4e8b146222a39f9651935d3042bd4f2392a559a2c45254ec110e978ad58aec568cd0c153a24ad92aa40eea311aa76288c8caa760a55ab2b)))
(br 140
(br 104
(k 6 8 0x4fcab9af391010674aaaccb668bb15657b36734d111aa98a24d4348d6a6682873fabaacababc4e9765ab56733d)
(br 94
(k 8 13 0x125066d36c6b482169a60d9ccda2cac52ca6cad31a284bd6c0cf45c3889b1d364b5d12e2cf0f5ce9a13d59eee59e9b63a38b3ae69314ea329a98a0e961af8518a6086173e8510acfb15136910a59ec74d13d6bcc68651d2f0d724961355b251d2fb4a5cb1a86518bbd0cb4dcc2eeaf8397d342cf475886bd0e5ec1a48cd286b10a3b38cd44d35310a7a199ac195cb416997a8db26059a0ad51b64488a795b369a147292aac88a3302a795b368a162ad2ec52eaa95967b499a4ac95b3726a314615ea76683991ece2ec66a8e976314db19710caadbbaae526cf4396955092c50492871a326ee2876348d23452d4a1a46cd25252ca3dad93518ad556860732eea34ba9ccbb1cb67b3f)
(k 8 12 0x146cb162c114328d7258d82b50b3c068a101b39de5a2ce8528c4e96b3d19659d0e524e651d6751cb6c61469728a978930eea396d9e86c518207358b056a0f2588b156b064a1674fd474514d4feb2182735883bd9d472d628c14e46b8b15d9832d097ce45388729d472d5c8a760858d8d235db545595e0ee43a8caf568afe1c53546a2cfc1668a4fd472d53b351619e57545a6d9cae8b2d9e8aa70ae93bc6b369a167b1ced49a2cfc05b60b544ecb2cd53ce52b2b)))
(br 136
(br 94
(k 8 13 0x1b3315345265e98d142268a5cd4997a5725057ebb639e8a59475515552d46152a3038a9ceab5ae8a9a2cf6624f45393d55d9c2bbb73367aa395853cf49e99ba397cfc0d710fbbb165f4929731a28974fc9fcac152c9ae8c9a2cc67a12fb0d1460d4429d9a12f779ed4c44ae69eac25853d6bd743369b2b92ccc4c53d3e93d44828e8798d2ccd1333c820e8f45083a397799b5c6bea5533da994b18a54ca35cd544ccf251da928acb5496394cf67e2acc1a8ccd0d754cf6572d)
(k 8 11 0x574aeccc28e5e08d92b041448d44aee66d50a327b316a93332c5c99e2e4a36acc4668cd2d54e65cf65a2e4c1085b19469e93d9784bb64b39b454d0e2cf8551d542d54f3d96b153f3f062a5429e722a49995dd1a567f3d668b917295099d445ad767e9ccf5aa0b53369a147aea54cd60cce4a0c14f4874dad45a9465353f28eb29eb144f4c12b251ae5aa66a2c9e8aca7abb087ac946b96a86bcc44c6b2871373d0b96aa8d6a29d9aa996cac4ac57d359a2d45d9314bd6b3909d272a95d9332b7395acf5aad1))
(k 8 13 0x518ab31293163b2a8e7a16acd06cd859a930a72b56166a8e5a0c518ba396a8d3e25e15a855180dba351a676106db3d0e5ac528651596a994cfc27e29432d4aab2ba9fabd9b3d93a52d12725a5670590b29553ce59a10ebb1339f8a70a1cfd0b679494d4ab14538b1cfd5a14dc2a152a548af49c57a9e72cda28bb2d42c54211c4cebe9f93fc3a9c52a7f2757b367a4e4252c5a2887d659b4d0a1b3b3e4a2cecf022da54e14ad956b342945c96250c29e4d476762a7c59d9e2b416aa39f99ea766aa65b2b))))))
(br 149
(br 128
(br 110
(br 101
(br 147
(k 7 12 0x5ac32b674feac4c67a59c436b222559b3aad0e589cc1ec23a1cc389ed9e1e6353841a843367f0d1415659a2c41b51daca1ce6175a0b3468a1d076755d8c16c73b99730c75293f67438a70c52da7d9a58d4c4c4911354c9e455b353ec30a659cb6dae8a585676570e656a60ef6b1afca99f5358d065ac3f98f638780be43dfe8e09ff2d8f41b3e4c13c4ea1d8e86d8d56a3)
(br 135
(k 6 10 0xa6b5614b933184361a7c31463529620fcd098ec6c999560c4bf5615aa290f26a34f9dc9e8e659c5c67a9aace73a18588cf1ab0ea3549674fa9c50c4cac67b3993621262dad430ea2458a6f5193ec7)
(br 150
(k 7 11 0x61d4e29c64d0347ba84ca9ca990664f3677b3a8c6cb34418516a66f27ec9e6cee1435599e8e30ea353aa441855dfd4630e635381065bb4a1c06761e1f562af279f10e1bc55a1efea3a3883106304832d9432e6671dc87ab027956a996cc7932a660d06cd8b120cab43a8ece9f14614c538893150e73062e0f0e5143ae1cdea3528cd0999e9cc6c8a5448a51b46cdd42fa64e254a8d56c7)
(k 8 12 0x16ea615b31315469f1463141a2aeaaf2743cb8631cca3c3a9c528e6192a75488321c43e6c16c8328d0f874fd9c518a188ed0eca7525345558a1a63693476329243840a1e8294d1462a86336be09937a8ecf1d52b1c4f94d1a213ad1439cece2947720c63aad1909e0c6a931c87c38b3a1d579333659d0e53837a94b3aad8e31e338351843a0cc184472e81439a71a287a0aac21ce60b55a48e5a411d0f97869cd56a70a337846522cd21c1b3675b4de1136d274bea355b1ec61a251e0c5a4e6ab02159ad139d7c60d5625287cd8d118968b3687169122b48a52ad6ad139a9ebf67066984a3558a6acea5b488703088553b34e6abafb1e873f))))
(br 77
(br 151
(k 6 10 0x1a263da45cc596e787398c1e1d462e3650b7b5a8cb9d0f274514564ede5ad8665ccba6b6fa197532f6932e14ac739d16e70f0e630e0a9648ef6f4be4cb4e0d460b2a9383cbda6873f)
(br 158
(k 8 11 0x31cc395251d6b4aa8c49ee7330c9878cbe0c45d7e7e5fd479d854d942958f4118e2bec751cd628a8510b5d2be5c72ea3a548ec996d0c5497512b092a5922d2c91930f9d8af85ad7e1e9fd762214144532c3165428afc4532c70f25150a59485ae863a14a1a955257435279cadc4a0ad621fa7afdd46a589548afc3c5d6bec73cd952ac996cc4162c92bea3a4ec34595216e4fd566b25aa18bf9ae665314a2feaf9ae66c310a4f84f90a752e8b710aab359cc54e1ec3a8d8ea1)
(br 172
(k 8 15 0x2ad6f14da7ccca9a8617fa195d989e52a1f54368c3ca4899d2483b58a3306833b836441daed3434ce9f3f0fe5acee2671126677af95d286a6867d4e6b0fbf8a1c3c29a7999d7c878a0c44a399dbc22333afcff8ec7062d04b7d26baa294d223755a460931aead61b395badbc4c4c525d4e1e58f5f998bfcd4608956c8d5dbc2bf75a6ccca485b9e5b34323cc428699d251153868a54292a6dd6624c535a19e488a8d6e7d16e63a861e4cc536660a1c0851d16cb83a1da4998a6a86875f9fe5c0c56cd0549ae961a2a7e5354905add63a5192ad9156af98bae973a6c4667470c1a98ab2d4af97fb9b453f4a97d43d46303355084d4f37357ca08bacd4f29fa54306e69f628ba9755ced657eff5d988a128ab0b6498c461b27)
(br 186
(br 81
(k 7 11 0x1e58e812a421ecfa2b242658e2d73329fa398884a542eaa58a5351916f4114564c3d0b4906198e79131436bac94e96b11097639470d63996b4199864a5cc718714a9763ade7ed91862eaca2c4c326ac704badd0f63e2cfa25d0f04cadd8f9718f47a18a3dfc1d682324b8b66cb6f30e378b7419495361f6b988732a42a6cac7628812a4991476c9534cc44514b2cc52a595713ab261b2d)
(k 8 13 0x15d0a59ad142a68a7726a1f4a4cc6bb110cba5d33198c14f9310c933f2ea3d0d172d0c133e3a6a833cc745648a0c9ca9a4f45424a099e2e6d5a2a9a850b8a9b3314d99dce624cd452dca9a670f629de922a4810cfa68c18ea64638b7a997354e4ec917330e4e4cd0f0f2c514a314f2c7a98938792a58e431658798e8b679a45ce4e0995b971649e462a96a65b29286857f2e57d8f332be31ede93b0e621d499aa70f14d51666b7629de5a54c10c5330d9f9709925d86a9d1c0eac908e995693f558c50ea98ab439a6411e62c493f4d52b1db2535531874713139986a9c3d3f098b05494c8c331d0f64c9c6094d10f27c7dc5879306635da48a4d74429473ccb43ea1a2de62c1648ab32e2fd1c4fd0d4c556c76ccce2295))
(k 7 11 0xa1cd531ae899a2cec0d564ad331aec44265525758612ab55153560cb449e929a81f62333ae96b50d3b2868a28ac3293331422a429a7c7362d4c4fd5fcbd0e5a4fd2731ca79119fadc0bf3fb5a9e2d72db0e1c30f535ae4e6f1924381fb24cf538791dca18d986a2c324c596a556e83077969514269e2dd4d041d945bda72f439fa5d4783)))))
(br 65
(br 97
(k 8 12 0x2531123ad9998a51b264a065acd059c8e79d790f53c9691d2e4b49749c49f2e2decf7325a939dce613d3c8cba8e4766a5e669f212274a4c24a294b2d9e88eb6488c9c6482975ec93f8a56ccb59a8b0a516a3febe5a1fc434fe770b3c443bdd75e379387f5b8205b263109cba94b74b8b1cb49714aba8cb8ef73adc9ce618c790773f909878774884cc25b2a5458472c21dec6afc9c21a773fadc528755ba5e6695)
(br 85
(k 7 10 0xa93649fa666cad44a94e254a39389522c2fa8d6ecf143295b2508853648c90d6cc456a06954cb42d67e9992940c4468852a8d5243411e7f4345b656ecd1169985f095b1d9c22d634cd9a58d334a91e4e146a90d9669468b085998370d65f51a556e4bc50b354ec9)
(k 8 14 0x3648e508a732e97a1a7c50ca1a868a19a976c94e28aa754b246c828ac99692dc3d9cb4a1e13fa2b265b439e868c3c324cfa48c996d152a307274b47f1416494d192cf96d1450e822c7af0d7d0cea67dbe5a29b6714db3e0c30647cb99bb3d0e7ed966adc4f94a06c8acea81252a535424eb3cb50225d2acf5a8b3cb415d4a8b16a950815aa12d50d62a4849528196a220a545b3c233974f916756cb356e142770ea67a549f1b24f835b8617560caf2d428ba8bb2d84a54be36445a1450d168d07596835cfe229566adca48a54caa592192a716749ed249efa28b3f49ca2d9e5a7713225c4c9dd4a29e52a64a15ba54199254b3973a9296489692d214d9849cc9690eb54ca7c3e99213243cb4d952aa58aa3)))
(br 83
(br 81
(k 8 11 0x10913258cb49fa6659f2611a4cb2686264c711ac92c7423525a3b91632496a658f6d1321e43ca7e6b4a91633d52b72762d65f938a6d9e5a3543589539b267e1925f2770906364cb6a62844ac453b277090c9a0cfc05739a548b64cb72787222b4911a38cf0ee50b261230ec9969692d2dde6d6d05b1f8c62586315f46c1e1e7e970ee1dc5b058c93c877318c52764a50a50b3c4a945066952fb255205b58b3c1ecb63b942c94591103ccb4b60bf673b84b50b240f25fd5826707672cf532db3d8f0f)
(br 85
(k 8 13 0x69c8e2e8910fea166b1cd1023b1e924443493f35a75929509fc459a0759fdd4d209d34b2448896d7c488e52ac798832622cd868853049f94b1119b4d5088508534904cb92dbf91a6d04e96896dff2612d07f69cbe0c2852271d8f5f9fa2c1a56e19f1fa2c45a1f2f6306b19d424fc66a965b33a194c5a864b366609d4accc7e33466cb4192cd96d0cb6212952cea193f4ce221164cd2ac996b34d26326a42881508d09b499b3967a194f04babb979f8c9cb533bf8aee4c31e5b3fb3d0cb632499a4ec10cd0d26364a54668cd528fec7222a1b46e673)
(k 7 12 0x1351627919a33562a56744f70f314345ff26169cbe0e7e51c2d397c1cfd2e5a4cbd8ccb8a5cfcb448ad2337c763cfebe02777f63cd2b713edc3c8cf4ae5e1f4301254521e9534aa5920755159a16d2ac90b616d2ad56098c3265a18e0f9a428a8452a16be4b90f182b3d8c59e866910f5ba1466982a19d850ace59eff0f16787d8cee73)))
(br 59
(br 81
(k 8 13 0x14549c278aca8b194b56f3f0b7a08b7a2827d9c21c66b79f89516e298b74ad44b5d164f9312d4fc4a8852a9d4995bccc32f33b7a7e4fc4fd45cadae4e545451926295d4ea5f3fb392d18b3f18a9d1b2848c996b423153b630bfa82436c6c596d4c4eed230e5a2cf75a29411863f187914ac9c1755a0e28b6193a3225d1925154b65a9b1f5e6f27e27e294c9969d45d65a99b785d4badf6674f062d06ea2c77596dbc18b414bd4dea89918cc196c3153fc3b6cff2e9718a5d52db78c1b16c6334a4b1466a6250860cb69562e5d6e334a131462d4ca2dae4e162cd25a1b55a26552c91315285296b2d5492d09690e8b9354d3ec5b3828b2956b24596625958aa52c6cb8cbd8d53bf95135f492caa4a5b45b7add8f0f)
(k 6 11 0x43a84b71316396e10ea52dce75325ab792d66ece9381cd6f52acf2d0b2cf5419684714a515869327af86f4f89509596d356e133af92fb7a94b18cd2c4b5ba92f84e5d2ec3))
(br 81
(k 8 11 0x1bd6315621455b646a1876b1573fc3b1c55866dbd6b1527987adc648c315664a5e8e3364e2ac3355661cb6955b86490f61826cb5576f0cf28ec3378955588cd7b0e61c549876f87864a55563f0c99f818b969d5576fa196d8e5f0c33785492aab0794a9a3c3826b0f6327c3d6e282b5ccc4b55687d0c2892d67b0e08564cb556286c98788c0abcfcb50fa196d8e1866f2b29aa76b5c3c31ec6ab93dfc5590f0c34aaac4e3144f93d514dec3c1896e7d0f10f2af3fbb27e6c8cf2ac8ecfe5b9b0de325560bbaf25a88c3c9692d54aac7f6308127e1e23a2e922ad0ad8eb0cde604c0cb48ecfd5783638992ca5965b7112d3c92d9f89912a4fb170f8313a1524ad8c4aa767e60cc098b0cd4ae9e7f6396aad6f67)
(br 97
(k 7 11 0x9543cba9325fc4aebe1e2dd1112b2d588995682d74558c3c968474713d2055ac730233ed72750a2c4cd8e5348b8788e43c938409d53d26cb41bece63c8ea15688b38f0f5ba7c08f2d5ecb9cce8e04eb652a13f7fe198c2853f819393512244e0484ca58eab)
(k 8 14 0x192ad12eb3adc6305fe5b9f21f674f81d46f648234fab58e5fc04e89f6f7f879cd6f4324e2ce93a7c88b1f0221a366cf27688d117f02788eff5f5258ea130e93c34c093b68a5a18f1112a63cb45a5a788863e9e5a3f4ee7f670cd2f8c19398ec61b29f8b292acd9696f33f2da390c5fc30dbcb7cfc4b6ffb763831f3f812ca2caa2e0e5b3fb39cc9796e18196b1efe0c6c0a7f2db3d8e863053f2be1853d398c763c9ed7e4e4443358f3f11163dbc44561b7cb4638baa7ac7428175cdaf7119fb1d2b5fe391c346226c854b3450a7ac7a28b19a8888bac4682c704458e43c5b452a5f1321f6226c8c0b1c5cd8ecd42a6a49c2229ab1db2d14adfe66ab))))))))
(br 150
(br 102
(br 101
(k 7 11 0xa927c508b8d0ca12da1eb12c654d3e0b3d851a9f44d3418321946834f941106a931c4098e147753a841aa68a5f55cfc0c6675598623a4754721d0cc34fb0408f673145098b655349cc3502187a696c83284a6c3d3e11243ad44f818b7f2d9cd0ea104740aad8e23484a8a8306741aad52a5)
(br 83
(k 7 13 0x1974fe663190d0b77539b042127312ecf069318e73f64a54286d21ed9221464ccca65344b8952854b7339b1c3f98e21a975287f32e25c3aaeacfcfb1c2d35fcfa942cab3e6c52d7d8f3fa193f12f2108e4b8973bb1ce60661faac4ba865b2c625f4658ec3451924bc84c618ca52a6a2a42cf19210b4d90cfd068b29a2267e30e3dcfd62574a3a5c3a92f3f648e1a0c970a931c3d9ea3)
(br 65
(k 7 13 0x13f4249f99e2f25f27e67d9cd625ccf2cf3fa1c74085a2e0ca309542dd45bd0c504eab2d867ec9156199b0a1295a1824e691dec2c986a946789733d6e474cbac33f0f61dd2f4d1619f84bcfe9ab70a39d67ec9519672dcb3816ed9549d428d6e952fcfccf55ae40b34d14360e7e1669a754f84ba7d7229a4b9d4a5548cf25d0961b143b9474e4496cac919ea1a73418484694a8b0c923aad0aa1)
(k 8 11 0x2be4bd0ca197f14c2fd1e66ab02c2b72fcfd562ad2ea313f6493d17d2e31c4fc3cc9618975184a946cf0796063b4d26633ece102750c7649098ea54bf3f55ab4c518e18e67d7e860be2398f335586795c4499ec725d4650445ac4a699ec761a840ad6487350b1ebe172cf162528b129450d72cfb7867d0e7ec74b8a694b0f03fb1875b79632ca326c73f1434fee36fcba5d46306a6a94cf0cc14a67a85175f0b10a6a5afa5d8677))))
(br 98
(br 144
(k 8 12 0xa9a8e0a753e291420f0e4aa945a9532a6cb30c8a1ccc312e358a71dd6a0eeb525d3ea33a84c68e54f8a4519e51c2b68b6b28f75988b0a8e7e7564dc4b3b0e197b7acecfa2832673bf8c9dc6eb31a3832761a2a8e7e2ce31264cc4b4c970f530a39dd1ca98c956979ba8c931ec34552d9426499d7e8e294c1106c1abec928eafa6260ad6d6524326cf45b0c74060ea53ea9364ea145a117254d8228ac1d088cb0451742d928a7c8c8f22ecae12eb76ca051a1867332c508f628d2e18c235367360a7d32292b4a04991326ce2459cb728db25252a2d279167b0b65028d0c3d968e0f2619cebe972d6a98c6a56beb3859d468318e54d3e366ca9b18ecbc3c3d4b4d)
(br 179
(k 8 14 0x1cc8f27cc314a0848f27352a858e3046320d3e14e7320d76870f643c98ae65b3185b2949fb24e61cd1e0f6b70c65b90ea54186c8db4d0e623d773133d8695057682a39e7263245c7273106db8cfe860daa729a52e0c2950e53d4f0e49d3f26219eb8d967f4318e05894b4354a1d1e31d961923dcfca6aa7310959d932a53bebc65e1cde49d3f0b8d967f430a510ea614b4d29b3fc1e1c16c3f0a5a180f96ea69f5b8a9438434f73f2a731294efaf418a694da1cc44398e60c98d34eea502d50ea75486b63b3e1ea3)
(k 8 14 0x13f4316a4fccc4b94e3046f4f9cc0a139a1d8ecb19ec31715888315db5c9d9227e9a16e8d2d25a587a6c3d4a14564c9c20d6e11e6f20e4e9521e136479bd0f93aa48794286b1d9e32e0c9a2d96873f5bd2ea3098aa6b54f8736598613f64a9c2956e8321e58d9e2fb4119f6528f5f988a3a5e9ac30b741810e625299e8329a398a5b29e61e0851e4a3310734ca94cf64888ccc529cc64c348793f324d5a94b662ca996f43c98e7654b8b116f3f4c56a9b4a833ebab516e93a8ec91315a8576637160d93870a9c9d475a81dceb27649bc5367e2656a5f49f8aecc6e2750a53aa644ab3d92830c9b283b877ebe5ec65944f99e83098dc72e77b7858a9c8fa3a5cb28c9264cf5a898ac56514acb6388328aa9a3cb7a4e774fc3d4775)))
(br 96
(br 144
(k 8 14 0x4f87c4768e52da426d3e4aa342970e021cb6a54fe1f2614a9f65887d9d76192ad2be8797f0f25c992a7c3a951603296d4aa721ebb052898a94b6a7c3a8e9b14713e8746814a5bc3a9d92cb3186ad4e8b2623261a2caa6a95420a2a52c4288c6c956a6c6498ecb39d4c57d4e2b48f16ab4972a75585396caf8abbf84b2e78ec7125a98afa969b9705ca94d2a9d1d373316e0568fed76f57d8e5154db39692e43251dafdac5951a2970b2508d56d368ec3)
(k 8 12 0xad2184753ea739aac568ad0735590d50a954e8b11a398224e6ab6393ecb18649c974788696a434a311264a54d83ac740d923a6d2ea518633d36c95682db244b8436a65b64a2c648c90b6a529831686e1ea65b3184f98c9939a6d4e324b70ce8f0426bea5508631cd92a72a62946328a7353aec2b51649d1ec3b3a544f873458398734faad6a18e8523aa50a739ad59621e6932c93aac153b88db4543d0a8b11d26a5455893aacc3358ab65b1d5ab1))
(br 100
(br 86
(br 159
(k 8 12 0x4f5331454ce7a5255f4ce4283187c1ace17460579a2895ca963b89d4cf41a8cb2933908b8d8ecf61006dd8883dcde68b65cb845d7ccbdc4181a2e0f2e3075f63d967a3376b23a28a85585076503b8e68b63d7ecf430e636521459451569503bb1d1631d567328a2ad2a83b18ab1676e6cb4511639b1c63ac4c995f2c639d95561dc0ee733cb1cd945a5686097b89d4b71413a96eab998632ac29c8f0c6774b8cc558ab19d9cb28c655a2caea8e58e82514b8a8a4bebc98b02a295669167dcaf3870a74583be6ece83b29d54775)
(k 8 13 0x6d08b36ac52111695061369895964227cc758a849d86d2c4a328eb3c85163652a8f0a2c8455a8cdb0d043421f65d0a7ac7a190d3612e9513db1895c9d0d560db6348495418b3a9c2c35359f5f2716f0c0d8cbf6735b1d46cf28eaf818e51d970f5357c214b5b8d76fe0c729f0e2e253e1e8f532e293d74c3d7ed6614a389de1ea76515da4aca5968b6b908c32bec3d4cc38c3b0ee613dcaae387a98cb28f276b12a5c4b8ae6a3dbd5dca95d64cdcdbeca5c565a2d0ece189cfb26ab0d3aaf27730caa56f212b79042e2782ab31371a3d9410fb5dbcb2d9e8612f6f18e2df2eb7d0c9eae267dac558a3678d5f276367a0d740e77318f33a09734ce8e0ea6b1e465ac41cd333a8998e75d8790f67d1695a1d7eeb31))
(br 90
(k 7 13 0x98a7e2bc9c971314a92e1d58e9b0a393ea315118e62959395f095afd1d2e8f0c79e898d0d8654ca9c9d67519dc435360ab4a946712d3250e651ac427e0db6930f31b9aace6c70ba9e52a4489f5284a98d2e9b2d9711ccb12ea3d93f4b89fd0c4bc340a3714ec6651cc67a9b3b820d470d57a9c22546a38b15387728f210a73686f3ba8e1a1462bc9c4c67a23c52a8ece7729d52cb)
(k 8 14 0x5d485141ba97598a5428f0a059c2a8cda595091e52a5453f51e420559354690aa59630ac70db452124c4f3752c43eac228aa3947a9dd4ba1cd514cc854e12f2125428e4ea9061c9d5212f5390da413ecb13a41a9c2754e47b38c329c9715fcfa67474789098422cc72c96231d47596428550e164aa52c209394ecfb0d968a4864a2ce4fca3dc6ea754945d4eb3d4e81dd97671322ad9628288969c4e140df6931f13652a4626d29d2e961655653ccf4b0961b2953125b2ad347c4c854a574b3d04cb8a364ecf4316753d1454989638ab2422ae66631365d956732cec1b0e4ba8d4e22258cdb655ccfc36545b88c4a22c7b2857cf39531365079b2879afdd572285b915f998aba1b1c5d4f29b53cc52b0d)))
(k 8 11 0x51d3f4bc4487902b519e26255b1d3208f5ca5c12e55a6e86c752ab4a28995a855c44888eeb55c863aac5840becf4c81a48eab5299d06bb56d9c5298e2950d0eab55c8cf15667c741569531d2ea55685ce1cb70ab86855c7455a955ac714a15641ab59e9fc9f062d4868832ea419dd6ab9063aad4a8696acb14a14a7741841a5429563baa3ac755ab6cea309f9f6ea18e51d1c4194745263535685cd94b3ac2d0d1454e8a9918e34b125c8b3e468a62cdf863b2f0f67b0a969a191c28fb4d0c755b2c59d96b512e5b85baed161d57132d3e54ca9d34ab63ab63b21)))))
(br 135
(br 146
(k 8 14 0x90864aad9a54d4360ab4418d62951e32665d9e9ba1b4428d2e12146a6d8248484a8d9ec515a14a2426b56b0d8211f511e41838d4a98ec318e484aa484c1c6a2daa425216287320c84a8c156c735b0d9a14ac929a90b141aac1a68a6a0f2e5a54d3c8a8a7c9526d4ac30c5a699ebbb995925ec328a33c60cbd21a6b1430d09948ad30d3e5c41b613592958ecdc0a8468897d454d6082567a23ea2b9344619334db056a1a35d0616be8b50d45aa15d205076329ea6ccc2754e50a8c536d2c3668ba84eaa6d3411632c6c366d358b110c31632ad9a8354840a94b1993a1aada21824330d3e14aa308366884a958a9f3b859da24bc793343c99b67a198c7316767a8d4e544a0a8b930cf9ea8b7357c9ed6c15369a0847b467b63938a6a9415d4a55d8c4f89b558a539d0c62a8d8ecb)
(br 106
(k 7 11 0x267270e612a692d46894d4ad4e762633d88a9c889b2831b2223312dc172d926aa1cba5d2a63b0c50a760f2a119e59e7b1106361d4e16fdb95c3b8d6c55ba4f3b4a829b6ba894d314f2a127b1163a8c294c1538c327b5f20d422632f19e9505bead4a1433cb1c484f2b75684bb0cc750d35b2614b88c1c1d3c60d4c56ea257e733d888b72fe988d129ed3430a7c3a4e29f6e6d264a1d7e768b)
(br 102
(k 7 10 0x75216ca4b8a0acb4352da431f6341858ece8365d6c4254644451a858e2237519252a23634ab3c539462c6a728e761876327461b05422c55b1414a4ce2cf294ea94c165d1429443b19114e854a0c25d06d912e63a85864a41e56eb91334386d63a844396e831432d86d9da9d562c6a908354aac6ac8610d869f1754f9dca7079399464f8afd8c40dd4a955b1d974d)
(k 8 15 0x1434bc20d9e9514365906d1085538956195318e432b3334d8c765b044eccf425465358142429a6d9899f5db394929b63978524a4d066267c244ab64a1895a795367ad450c5352b334d996c1ba819ec9a9c84a1cbc60aec5484db3d92a3049e62a331c9509764a145cce6998b5cc54677ba85d547a3197b8d0c28ceecbdac399777397d244bd36424c3d8d473b0a3b3833d476711a1832956c86d61836558e5e14763274c1a6a8429cc72e87330d6214f0919352a4e9f056a454ac7518a68cf7519e52c24c190b2e8ac5))))
(br 140
(br 159
(k 8 12 0x2e5b227c9da570a27ccb62a345b88b55859eea3670aabb18a396e67f0c2dd2a9710a4aaad471116360e722d6a12f7590aaace0e420b90b91ea552ea39d83352e4dd0c5ba422bcbb4aa0c4e4de61d0603f5ca552ea36cb541dd2e4ed46558d9418a315651ced4e0d946d34559074350860e9a50a86ab6596b5356350c56583aeb0e4a4cf18faf61cde2a43da7d06364acd24a6ced2ea36285255a6c8ad45dad3b32e5ee929dd6451a420d295242a1dc851a5e774d6ad1425f2ec3ace1562ad2f9759ca4853aae2231d967319a56460511bcdd72e0855bd34688cd1fc46ce83b18a394dc3a0cab2cec39564452f930c712f75d3863aad11b3d8c1dcab638c519688de70e13e649dca898a15d2de1d4f11b3e0d4625c66ab2c58cbbaadec728aa48ad15a5ba0db22b349365561cc18556c765e5c5585ba0cab51d9e871d)
(br 144
(k 8 13 0x1cb653b0a14ae1457982c517f51d9f13b3eb2b874d98730f7341853d3b4be1c4ef0f831474be4d46033a2c26b1d42c10b7628c3935429761b545ad922869a33c418c1b38c1b0aeb591822bcc146d358a30c61a3461b042eb6f5196761b3c2f6c3b9862d969e5cecf4d6ad144e6ca6582ad1aadd1c14759eb28d608bfd1d87adcec62862a6dab4d28e3569a83b993b33c276d5c3d34678d5a6e0ca3a7793518a3abccb1823b811d4265b068e4bded8725)
(k 8 12 0x5d5650a967d04b7899638c6b052b591b220c972b5166352ad51064b96350d8267943183636acd4235825758a3042d279346b2cd09dd6d5d9a8cf1875bacb156225c66b04cf6494528a11ad1b4cedab2519a51d2e0cba2a936328ec3042d8d5660c66aaf2743608b3b0ca367c7458cc3ad8cf162c1928a1ceca19452decf29f4d51e0c56ca794fa1b3e6a524d929ea3a6dd4ad94f56c2053b50d8e9b2f6a93b163410c3a2e76a0d141642c98e958893b6ad359b39)))
(br 160
(br 100
(k 8 13 0x66dd55117f57d8e5657f31e88d7f2e1118edd559a3da4d593d51d5e0abc995d5bc76eb311675a8a1668ab23b672c4cd2e630ebe9dcf54a59cb3aac2ed2b7303372b112ce47dd63a19b5119b6992d8c4eccb92d4d9e98c9c64d465d4b14bd524a86b50c276a52d285ce96356a859a14611f75369292cf45c2a94146cb54b3e3b0912f4b95d256c69984eece999ac35a9c58e5ea166862b64cb2a2aec4434a8a3222aecf95888d908b47e3c5e556ce98b675794ac46eb631756c8cd0c5995562c6ab57d2b7588cce3a18f670a9b2d144458f6315d88cce1b3f)
(br 90
(k 7 11 0x4bc51a5e9f2622cf2767a542eb6d2b4b3aa5471d1675286598ca8879baad2836795b169a1c948890e97c3672998b3a0c47cccaca5e99c367ed12ea5d68a2d36315b75679319995d2cf1d09d146adba96397d167ec5086cfd2e162a16191121a850b14ba8d4e29d2710c27cea6790d55a150621b8714ac714b270832c44461aabb1cfd96cd)
(k 8 13 0x1336c9638485cefab6c253f494b1d344359e92d6429ead988b3d8e7f2fa2b144b8a514aa7af85a64b39a1831d4ea524a12e6da2ac4e613e52a14c2c2506039a1d8ea510910a8496d069f6589708d42a12832c54633cb11164cd2e08e8933cd6c715b0961b344f6d29c859e7e9d26627597518e85a54b332c697ce61a0eaad4d45499631d5aa36c858db2ad29a67d0c8890b0d0d243a1242a8450e7613f99c36220794254b7350a9c59ec6a68c761c50c9d095290d14a6394259e1b639fb2c31d4ead85cf4e2221e6e6c7afcce9a111b1e9d0917bb98631e6c7276791d167888d3c463b75594b0aeb4502878ec76c82858f850b1e9f1669c29c7f8b8edd623339f9ad9aab)))
(br 180
(br 134
(k 8 12 0x2de895d431d422bca3c454ecd4f417cafa9f0eb386389731e5c55d9ec626c9e9294f4f266e5c29d9767a1853b366661c1c543450bad14eb830a9334d22eb5932f65a2b3c60f0e2cb4397ca450996ab51cfc2b2566633f17598d1cb0aeb455185ae8aa12baa3a9d9a2d4ba9e4cd3126aa8457d3a5d536b0b2e7b270a5c49aa1aa668db6545861d95825d4ba8a760d1c207073f65893d6c51a673f2cab9d1d5f21)
(k 8 14 0x84a2ca1292319619d8a312f2f2ea97e1c84d9e525f55d54b14578606879d30542cd10a28b6114345abd4e5cd65052aca8b42e75421d4af850d2eaee0e7e3069da8cc390a2c5793f4ecaf5a8a590b45ab3d14e0cd2968765cb95fb389712f8714a31677674f9a22958e0c3afcf43994615da9a9c3c94a97c397354ecf3b908b9a2397999532e632ea745041d9ee632ebe11e335435bb2cf45798ab1866a04486bf5da988119f5d51cee4f2526227f79243315792127a35642691794c666334a39fc44a89655496328d16af539292aca927e0fb3f54ad4b3a5219e55c9d52a56589714c24b4594a7c51ace90aa58b1d))
(k 8 12 0xc714eab66cfc09d999b3754acc44ce9e59498ccc1d6eb73a39590d9b0cce7f21242a18a4c8533c295914757df5511725472a54cbeaa333bf82a495b9d46eb2198888a5466b644aaeb2118e0c753d755966d8c5d59a12b79a8ccc669164cd4e0e68b638c7366cf439fc7463861d1e4e99830ecb472a73b909436797b2f6b99679dc84546e62a2c188ccf0a2ea159bddce4347adc94263514198630d8e2a283073a8d6c2bd75546e7315a9752eb632cf4314339b1e7e0a73b32cc78489749c5755198dcc17586cfcaecc54e4fd3163c46664cc939756bea6cf189cfaea71c9754c5b6cac3c3d6ca9a66b593331373bacc4436ea99cfe433d)))))))
(br 134
(br 110
(br 123
(k 6 10 0x81d34678a15b8265421425c9ac4ca9e06ab60833ecaa31824caac264cf5183aa645cc8b6155cb426546678a720cb2d85570364d046885bb45722ad8329)
(br 129
(br 172
(br 163
(k 7 12 0xc6c444448fab1b218b2d88dfc972de1e6fe16f5fe22752eab792dbfa672b9b18a20d6a5cdcc1472d2d6224b632d5132b88bacb5721ab9557d52c9088a55365c89751b0c505994eaea32e5d6aad9a2864dfc64d32b4c465a1b28532663346a266c5a9610db11c2afac9d9e7eab)
(k 8 11 0x2be97aacc527eb90c95189528d867715f618c31524ab25569b27e27e97b252e27ecf25a4fe8ac99189958d4f0b53369e1225ac46c73f55a9c50d2d2e655d46fe2ad41544b5cb6be04ea8cef2357ede48d5f29c2a34355dff6e28cb1aac58d2da08d9a2dbc474cbb181ad576315664cb6835fcbb1c37963b9a9eafb5c26ca308b538fd9228d9e19ea91464dad4de21c4fc6f5194ec90cd21c9fdf49f9e54ecf418649869bb985053ab55452d09b18664a8cee2d50f3faf89d13a591426c9a27526ca29419688eefdb7a8865683bfb19ac6c98e1b2cb4a8c720c6c93f88b2d9a67169474a8a35a215135b1c9f9511d4aaa74b2cb88a1c1a2cb43863c4496b252a444a0a8b9f192515335d66a9d5767))
(br 151
(k 7 10 0x5a4b4d753505970eb58cae6ecf69a38324fb8717d64d0cbecfc5cdb34dae8bd13a9fb268b310b3d0c55aa4ca961c2acb3fb48d130416aab6898289075277322aaab689829911155b26ba4fc9d2ae8b41)
(br 102
(k 8 13 0x14eb955c740abd6a66c226481ba8a913eb928e63aae3ad90a7a5aa2a666a53c4c9b2a1d442d699a884cdaec3458ec64516322ca7114a4ea6592595820cbafb1c96aa25456d6572257f3f472baa8aca2ba99cad9e862d2c10c293fa2e35331934212b2db2b26c22d2ab09f2ad02c128a0aa5293ab2d9e5ac992d04af8c72c76f9a9515a4d74d69e0316d367afcb428ca7c395fb3d467e0b943dbd4f1322e50e0c9aea9e7e35cb1abac7afe44196c735ebf9f13a0d4a953385a88aeb26cb67a089914621d4a29ca314ecb4f82d2c165a7cc323e1d7314a132c89146c96a794fa0c1468352d7c1ad0e4d54116999cb54e2a296b2cc986b25a7bbfb0ea763861f2b6525a64ea3ad2f625b95c9d9c0ea99b485a5325ce565b752faae8f11)
(br 179
(k 8 12 0x14d12d2c34564d044c9b225b951dc53b3d93310b54c829d3b5d0b2d058f2d6484fcceab6cc444d85e9925f1b26725ac75582f4b787192ab53c64172912bea98e97314a5b6ea2950b69a68b55745c8ab2a58f5112518192c76d22451ac1a08a9283690b5b4b04546862acbdbaae6622d455b049917a2f65a29c5064aab6087928f8d0ab238f628f2de4a256b691822cb5550465f1a63d1e5a5ecc7a8ae62230e41a9c5c96a9b1520d6a95e8372ea5acfd825944ead5a2ab8ca1c2acd60abbd99e6b3781fa6ca0e1c549bc1bfa8888d553b7b35aacbe0b54c9362d4b92f507111723a82048996ae4bd41c650e36464a744fed683087418656ca656d73f19345504df9b1514b68216b113667f5f3b9316842e57a64db42cb51988b2a832d64e1c5476e1f9921111faf4cfcda0d4ea3)
(k 8 12 0xbd40d35351322ac4ccd24cd35356c80f365caea47718e2a54ecf64cc41534f305874b879638c126260b254f1907516b194c8a3cb4c1648832d4a38c733aadb3112deaf84fe46a731e3217ca72a2536bec78894715528b1ca78bda8851e3a9aa65236c85fd8f435142caa953d3c2a6d25fe5b4764cc457c1d69e770a897e7e2a46aa6e9f874b8a2b254e2a37f57d8f1916a28f31968989445396da3cb59230cb5079a3cb5720a67d05f418299f52f4728e546dec76cc46eaa3)))))
(br 150
(br 102
(k 8 14 0x1ad4095509550eb533612a6ba881b09712ea1168b616485c527b0a04514bad1ee25bd454d6c27112a255565aa8533590abb49960ba62a8a18e6b694c8a55143199f2514a4959529513a12dea2982041b4a964a9d2c231e4a57c83b38cfacd959341145388a3dc592584b9182b0a666b192d20d941adf06998c198560ec6b7afe35ad930a353adb4a66cf35a88a15645a66a0e2a3628390af9dd478b3a959135102c5d6934617164398c62ca1b4a97529904fe1d4655ae44953a59ecac9a08cb20c638a757f2f330d6b38c3aacbe31d4ea313263852a6499aacbec3a381dd4683175366c6ab2be62d6516ad9aee14af865e0cc358d56169366ba366b3832b36341d9c4cd32314956c8d9b2d867f11)
(br 172
(k 8 13 0xc72d64e953410925aea24c49d6488354c642a2b54cc444c59244461936995a8a3a7ec91ae67a4e99020ecf839fc4556d9045daea691973133638c841996b513f39906a111651ea2b988a1c48d4e1672ce39ade233f28e51cb639dcca3a63534d8c71239fadc4193e4fd9e649696aa6ab9459e4315326a898865d03315cb54a8859f273f1ab3564d32f474798a663258493ace810eea28be2dd360eac7186815441d586a1209453e8b53157598a65b228a81145b8895516c2d90bfe4eea62c5bed6bae8c4c957939fcc4b298a26462d7fcbc953a54d059232e157630de55e4ecf410a7d19615564e5bc2ad3b63cb8cd95793232264d94a84cadc43b2c5ba0d5783b3cfc29d6fd1b26a9d1e22a3)
(br 81
(br 179
(k 8 15 0x295322e4a592a744a98a5868a6d14538883b2a6ad917a50532a2ae21d451592a7c385c73677379562e27716fbfad68357c26d0e1d4a8b96835b86a96c2db254f87a98b72e29b364af93664d6f5b89928a8357d4ec9a1cc4a1a8e214a9366ca131a18b5d868b651b2a3dc5922634351cb2d45aa163b8ac3439ac64c0b2a5a70ea88aed940c72d581dde1cc3d942972b69577135f9f86c8d7a0ea33515741b18772836d27ea0adc4fd415454f8705c98b9b3b9bcabc98872e2772c683131538c0cd54141e1ca0d7ea711)
(k 7 10 0x17f312b0d95350b5d868a65e86a8c645bd5508361e4f539a9652d2c2aab5f9fc44081b8e5e864d68a28f65286a38515c6cad90a9a19430cbda6cb475cb543468bafa8a29c22ebf97a18b89d429c3f97f16bfd968ec998953187b59316a42e54e8bafcfc4949bafb26172c95396b1739330f532fd1e2375))
(k 8 14 0xcbd0d45055d95b26a8b299767d0c5ad73b2d14031caea527b2d1d9331133a98d4a62c9116c9a62d9a38d91a59515f99cc67f11143516e29a8638b2d868ac9a092718b532a4558abb8b6413f3a93ac350d8e182b08caea6eb65a28d88c4b59fc54e8e31e87716cb26622a29903f9124eb0d8ec90b1a7c9b5a95151c61cfd56d98893528a7314e58ca755931184cf4dd0c50e62307119fa0c4467ec38c839aac3997331a6414e8b1cea628369a1821d0c2be9ba1a2d73310a1a2daa51cb1d0e6b191360feb9458cbb195f132cb282b1aace60cba99abb9ac6b541c450f67))))
(br 159
(br 101
(k 8 12 0xc52d491a9c252abb192912939b46862d4444d1488ea20ca129a88b453aabaca1c88919a2aa231db259450e62c5247931b27508d6ca2351ba94132461ac711156afb66ce95041d8cee2ac4fb14083b1c45569d438b78cdda6cf431c74f90f236382ce7355d0cb1c8d4f2f1114385299c77618538972307754a0d3e50453929ca9846188edd561b19592c729a1da52710e6185a8d93ad66c71155b34538a716b9d18e53aa6322d4cd10e3b883668832ad3a99159b388cd859a2ad83a8a462229c107b162897b16d2a908314e91629752653b45648b39dc55b1db2a3)
(br 136
(k 8 13 0xb71722d54e08768d74d95ba6c24411ad4e6364cd45aac1a7afa9cc6334bd41831dbfc1d9c2450e63897c7e5c630cd1223f31a9c6686c8fece3074d93a0d57630a8d86be2ea511f45a6a2a0e159b330abae8c720d83a885a9b35d546b2159a6b657d18e5b94d5656b19ba858d57670ee4aad4163b398eab35b044b8b1d9d56d9978690674292aab1924a42d53351b48b58c84cf1699a0a0d9ac30835e98630c4195528b2415fc1d545570767638ab61d453a30e448f36916e306b759d594184b987593ba64a8ae56a0a76487c970be31c3f58eceab23a29cb4ab34f948b3d645a503511935dc18438ef6749ec634eb751e66836686f2dc419dc0fd6e30e255565f0ab156b7c1d9cd649c61e9eb3add061bc4a8b78ca0d5f3be2cb0ac651ede3076f17a2f56a7d2c6c1d66d22f44ed9495aa94db2a3)
(br 108
(k 8 13 0x4b897a5d9a2d52ac309e264755b8949339b3782b331cbe2c4c72f6d4b861c6464a544aa86be5849d142b099918bb5edea2b791a8c48d3e18e951235bb35162cf63173755842daf6b1cbc4c6caa689919ec9aca555616e5d662172dac3a4e2845d69a2aeb38b63885554a8c8ca15b97c2bea1151c1e2d8e61cab5bd9c27cb7c1827b0cde2db634b862c6495286be172594fa81252a1919dd466b16e51cb2a9b67093b255622d87594a8a148c2ac8a8cb2460455b46b2265435d6a31d2d6b0ca59a15960caf27183b39dc5d45fc3a5c56448eea54707a704c47fa3ba951c1e1e9e0a11fe0ece594a12ea8ccc4beb751a0c5b8b7a18c35544cd344c716c94a8431676396e5b30e5e03a87cee1dcde252509d52ec30538e87525383c38814b8813067741adc58462aeb31c594550b25469b)
(k 7 11 0xc513627d46c7167564cda892f2cf5198ae4b39aa2a4b90c597a36823352f94b04ac99a5652f4db449499125f4125f31b485859ec90cf64cc68a0b96acc4ac99ad11334094a3aca6a2055ca5476715194d641834314b6194b3702a10a1894d8c18273359074355a1ece5d4a2a0c8cb0e5e594bad4454b242632f183c39575154ca4c0c6546bd))))
(br 153
(k 8 10 0xa3abf4d4d4534a8d7db331131648a8d1ca8d7db31118e57e4e2f4b71562aebec794893d4455adf690c2d458e185b1d355193d7e222d2bd0c704baf50747a8b6449d6a648b9324546e2d9af8a6e5ed311baa8c13e4e8b7aaabf516c8a98a7d47368314fb194fa8a5c53899528b964d7e2204472e97b1857d465bb66a277147888b76ca0d864a431c64a9e8294a84b19751af2917241c76a2d9125ba929be975b484edd4b4b068e14ec158e822e4c0b64a7abf29a8c4556cd)
(k 8 14 0x1351816ae9a9d2d3632a620c45af45650e2ad9acb9a97f5645ced74514666aaa2fe14683c197fc7da77e2c2cdc3cd5b351167b4861b34c3afab9851da707630d9c386a70e31a64a5187519e6d367a88d906fec6a3c78b93671351aa820c615078751ae4c2b640e6cbc3ae666841e1d4769a982d726a30c30be83b9841b2a6555735156afd46d2cd2ea66cabb4abe5d551b9d668f1115151ee60a7b4e1ca88b496f0f6b68d46544c32ca21ea37328a366a21ccc3abe8b438afd442d9078751d4ece199b48c9446eb472bf4d2a60cb68dd56bb9d46b331))))))
(br 104
(br 145
(k 8 16 0x5a65e25eab66d041aed33d19a5342f94f419789492956d6f7f57e7b5d2bea78a514a55c959a35cc79ed44596c2655519e8aed065e40c5ad442d6bb2f2c2bd96acd143668a6a5e590cb4f69a97a16d3972c2655519e94197e1d4e3656522c17685b28b55ea06a7103b58d9a7b4e169a0cbd3dc3a0d6e0f2a116355866c753ecb63cfc2853e1a3a7c0c2c2cd3a9ad56658a5252cd064ab4672a6ca6a8b2aaccb0be1c579556596b282cb8c5c3d3e065908b5e99656d4f818d5a2cc10cba6cff2e0bdb2898d95aa8b0bdb2b2f0e855396127f550852e51a8b11a2ed4261c855e96b81a9c506de3026cdae7e5fc2bcd99fa065923297a7e81a176e6344fecb611aa1b219a891457a16d8414aada6a521b2515ea16ca8b14d546d61819edfeb703c3a0d6e262c0a850309fd553e52b2d8e14f535515eaadaf21)
(br 140
(k 8 13 0xc3a0ec75b01ed4e83b1cbc5598e2aece59c0b561e226d538a79b45f5b8bd16a646d311366cf834185e9975f16a1ccb2ab10653853aaf2eb7196c71752e5b367a1cfca6995a38d50ab32eff470cbbfd3662354cf14e2f4d95b8bd366cf3f05b8f787a68c3d3430f655fedf4798dcd07210b79f8d5594c51479f98ab5b48164750ea7b558c767ad6ba594d5a88d52cb5d0b731c9dba9ab5127e25251ceb3fb494733cb7aead4608a094dbaad420c4c4ea9b5ada67e3041d536678a755ad6ba5355514754b543f98f75a8d9d0e3040be835b8364b52cdd5573f6695f1b34d18216a8d2f441b569b47182234b5678a9a6d0453cb2d1d9263420eca855ecc64303)
(br 100
(br 180
(k 8 10 0x49cc0ce49c93993b2c5a863e5c57f6a899cc0c3c8b1a0c59e63439f8c7d7d4199858f1eaf286bd24ecb9ccf459d6325383418b79c84d9313cad426f0e5ad6e63ce6072f15e2822bca794a0e06f7089ac8b2c9e7a5646b9f8bd594cad0465d1cb2a822f4afa3a0ee65753911657cc4315954c97b47a984fe2257a6c9f8bfd1d5eab9983da6c26d6a89156355376528ec50a7a3abc2dcd79ca822aca7a3a2e0721)
(k 8 12 0x496672127b930793de724e4ba95ead90ebc5955990a7a107632df5340e735b12f5a883302ab40c81cbe724ce433f2ba32d039c899cc4998a732c5aa0e7f5d1ae1333a99688a6d4e63ce67a54d3331c9ee8493aa6819732eb9f9e8bac0e8f5b28e156af9985ea2cc3a4eafa9cc44453616a452b64e106ab99cfe435f103666c25fcf72673f098ad65e7bc0eba32d034bcf79c8f735c99a06c72061e70e5799e9fa6e4341))
(br 160
(br 85
(k 8 11 0x2aa18f115ad649789fabf97ac8cf336873917638e672b75939c84169a3cd5829f863aa56350cb1d7e7a555652d2af16a334a5b2c46433325e4459a908a92b49d334ea48466a673f13a2b642cfaa8cd4448d2a290d3446b3c546ce18f6325e90b04da66da64a29c486cf290cf909116695d97e6ccfad22767a13260d765e5a59b43063a6cb4cf4a3c84ba668b4c950ea95288908f3a84ea0c8fc689293a8330e4e8b4d9e7e754da1c22536b724a57d96c72ce64e862756310e2c8c5a1d373faca9d6b03)
(k 8 12 0xeab714e29d3e678c154c57e43334dc4450d4e3dcb3a9d9e1d479634578f2855b967106890891ec16c3e874188330ea74948e7503dc76299d50e37843a9d06a54dc0c40d394389ca1cea2443aa52875395f10343d9d9ecb2869984d9bce61ed0616f81898c0c81e6cb60bf214cee69b24299921b98b5075b6a6285819211214287b5a9d42faec43a2536835b8909eeac89b9989ba194c59d970313d207215b85ad4416e8581c86ce125b4a045da65ee8367866f0e54d43afa9c6096a4bd6e304be54d03ad92f2a681c864a9b090a9ce633c98a9e06cb1394860640e662d3214cc56d4e2dca22dcaf33c0f36206b54bca396e51cb72e90f213345bbdede1efaf0bfda5eecfa1a0d4aa1))
(k 8 13 0x20c81a22d50875daf42be065e82d1f622ab32a0b1cbd03399a88332c4e50e89888f750c81a055d94a94558b759c81a9d060afce4e687081a1ebe9b2ac889115ca5249c8f19aa79ca0d4a2a7212c73930eaf8d5a3a73033dd6c2ae524464e9993d15a58d03aca1c40ec72f9c82b27981d1c44a7b730f6c395e11b593cb66434d23a06caae9b3390881b54b198781d3672156d940c09b3c99ad955c7481b56b22ac5595b5b85b9e44da1d124bd4a49d67b1a0c29c41adcf215d4d83daaca5659d411367c5947d1a0d0f0388cfc5594e0fa43aec4fece7bc0d060b1a0e4e792be20e4e2e529b3a1d96cf)))))
(br 108
(br 150
(br 144
(k 8 13 0x1ab592be2dcafb5ea7331ae31ccbb58c926264d3164d9465d66cf450fa5c86ad473e17b53a28a999620d7a6adc420d7b650bdb2972146c965dd428f265c565998ac987b290cb931506132c965dfe63471aa17aafcc45ed16ca48cb711a4bb06618cf91b1c63d7d47ac834662af68ab396dafd9559b0961354ca96d2f68b650c348d8e664d7e4ecf59b584ad642d6aa06d46a54b3aaeb2cb2be656aa07ea3156c3acae6233f)
(br 102
(k 6 8 0x6aae4b69ae1719ab55729714225c832ad72cf161a2aa32304ce858e24ec898a65d66c20c7b28c7acae43db2e233f)
(br 81
(k 7 12 0x49d064a8e36107741a8451eea0d24aa5c50d5767b2862d2b592b225dfd9208b2f68eb3a0c3a8c632552956acc427f5f24771586b228f6d044a56b33f888b6b0e63a8e752dc8896db8d9c5c68f5998b142ea5d6e3315e84bdc491d442e369b3893a8f71accc5aa0a2ac92c44e0ca3aa6354972aeb33188ae4236220c52d4a31117f51eb22e277b383aab4bec998a4658d6b2e35f59d9ecb)
(k 8 11 0xa8d8d5367a473501ceea9944488d4e6347049d076348d573f0bd6b931a38c127f1135c5c9af932f818eb91b67f1122218f4351ee257c64d144d8c963d0c5ea2264d1ecb313a94503bb1e87310d5988c751e22b9262d745971264bd077659512a3435c95313655d0f26cf05cb57121821b72acb189aaae6233f0b9d1ca3adf43b88a106555af44d86b137b7188cb3fb26ca16fb9d1e2331b3865d8d512c3532ce65d1493ce40ee50b1e8b233422df232c7272c767b09272ce60d6741d8c2ad72c388cfc55aa60de5d6184ddd53f4e5922465c83ab0ebe106ad67edca3e75aa1afb527e0bf73a3dd491aa60c31ccdb476581cee7754e5af954ccc6b295))))
(br 145
(k 8 14 0x35c5669e97d3453e6b632b232d4f9ad44518cb638d7a789532e5f450ea4a97228c28ed6cd41929564950acaea85948853bae72e19a8319ac50cd556a253c0bda8a8e9e83146979dd0ab95b856a54458b72f546b916fe386fcb80bea3cbd8d56cb63cfc2e4be31497a9ab9a78ad1725f10328d5a5cd3d0629e2e67ea305be9eb9458428d2b99f9df2e071459ac9f8a6aa73151417c38b7dd4a2e1d3f42a0cad98753d451773f41b1422c83a68a6b577223451a840f2c3d3e6255451d3e7e6b0c3d3cf255414783baad74f9fa0d0ab95b82df4512b3f45ab4a68c1a2c5ea8e7eb929a0bb3791f8ecb93f57d56cb6394d1554b81cd3eb525c5caaf0f4f4bdaf21)
(br 140
(br 144
(k 8 12 0x41d14c515615345a3b2c084816180b502c33eae467a6218a306c34530e40ede16141dbe8ea8834d868b31b2861d074528ac50973eb5c3eae69abd2ba9c947a294f51ee22073109598a6c30420efe51dbe63470afb08b794cbbbad16cac9061a54baa7e839893f14f2f93f41d34cd09512a25d07a351cc55a2a3314fca697f27f4d41d1c28cb613fa6a6d06b71460fc23c77e1b0d032584de4461eea3f41a5d72d5)
(k 8 14 0x98aad5f61c2faa2c7064d7545569736728e4c55a4c58a274b3dd68a1655d662b9a8a8c6aa3a16e7bad8ad67b34459875c8b1d356f1175f6381ab514bae4ad19f83518971875b172cf6694d60ca7b0c1dd8e5a54d6bd8e5f3919a2d545518b3e444a6c225361c8b350640eb6304d518248d352a252cd175a69450eb4ddaa543350622497a5d875b6295f222a8d34c72be1ab5f888176c354c469b7518e0be8308917d069b29acd8b5b56be770b637b1ece097afc44afc74646234d05ad453e5594d5bca6eaa30a34b956444446a294a1506cd2aa56e52a6855adc6aa5d3606aa8cc3b39bc30f2e973bcbd724452f31d973f))
(br 100
(k 8 15 0x40c112c8cc546272c73584ba8d36711616689380fcee9bc8b47315189713fb2c9c9fab74790a0c33ee2609599089b146712436722e6295051ca45195b61c867e27e2eab0cfe42c3077388939a5065d49faeb214aa8e62c50446b74790890cc66608fada637533672d7242254a33a8b2c8490c9d424841b4ef3fb3b2c518669dda3419214a811b5951c84b0861581b2d8642830839c939b088390e467e13966a8439a064e50721ad8c3ac68195f25d87396b8a2ad493b3c5aa8e484266c35993cfd975525e6682667938ad6da33503ad8bacc49f897adcbc4b8775fce25149fca42deeab3cc506a3628bacc46bcbc24ec50eeb517e6267a8d9769)
(k 7 12 0x4a433506a119ead92a4e44b99f751434d41c844fd1e59cb3a0ca888328c46a56b22547f90a3e4e33cc9a9e9b08d4a9468f4b86aa8cc308366d5f9fd9c4f93f61c9ceeb912a4467e1d56724259e233f559472c7273d8770a322295aca432767b2ca89724b9632a72117b90b0c88a4303ad89cc44c38a992f910eab9bac869ad7)))))
(br 102
(br 101
(k 8 14 0x14b211356096952c441ecb98b6c14f92929d4b4103a97e2213d5485768f3d4cc454a1353fc4453c858258c09996a725148622a5031ebaa3c44ea244266c30353cfc4896751cfe0634ca7c099a3da6066d53b0682ab0539ee7e0e230a9996c4450a9d4ab50838195620c284088e5cea4739a654eab163559ec31c1cd32a75597e7e12a992f42f68e2f54ea11454e9432ea9ac0d4eab60c64538a7558afcf5410b963cfe525054517a3158e2acbd53cfe32284a531cd70ab639ae7f0b4b055650a9e4323)
(br 107
(k 6 10 0x5a4a9a5c88a5a24297a98a29645055fad9836181b24446b625ac94455b02f4488fd4e97b498ec657c88ad243a96664b646ab)
(br 92
(br 65
(k 8 12 0x27238dc4579394b896dae8e93c840a32fcfe5b1104ca8481b3c53aae8211145cfc679115d67f038c894947a0ad44b93fb39214fe8f1921e34285111119fc8592222cf24257d5988888a8cbf3f96897c864620696a649eb552913f96c4772c69649c893d8c5a9878cc0c97ad893a232d2662de7341273196792d91cd4175b4cfe465bc67d0e8219e968b791dfc5b9234593f0bd4bc8d476b246a0cbe4227eab2deacb3cc289751d599fcb6224bc4bcb42dc3da9eb691c0c0ee755194e28d7a559031838892ea35bcfe3285)
(k 8 13 0xc70cc5b2072306650c1b54f032da46a104854f23206242a791ee4b227e67d7c56c8d8ec927e2226d14f21a992d27e6d17a9f85396b1e861654be4296a9e469705b6484f98a35877192a7af963192a7c3864a9e8f2d4b8b50c73b80d648511d1e1ceac753b244b4c91923d93e639dcd618ec90fa42af54e979f89f85f96a5c31c859fa5a324d531c4ba1642a791a8c1fe0625cf7a089509fb24bea7a5cf712e5fc92c0c92c46838d21921243b90accfe22447472d48cb23052325a99adca7a5d279a97550d110bc2072550e8216f3f40e334f185d8881d064a4fd19baa87670a35b8c12432343dfd0a2ea216429693f4b6862149712d3592e5b9994c4b84ccd65a57c4b9351fd8e22632821d4b58c8c944491ca4b228e4669ec19a8a39eca396c1b6326b42c0d4eab))
(br 98
(k 7 11 0x1332d67f112432314e4fd8727f474f96f19052cb4a190841a844b84194e1ea5d320b2a720d432d88877043a859ea70d2444ea4b5114c896a656e67a0e32a313e2844956d5089fd6e32973b826494a95432113f4c8a914a9996c444fce6b1c6506c3)
(k 8 13 0x13f0315f5f286970af4b8af5bc8c15d2564a461932d2852ea304cc66b6b9abe918909824715eb727ec764b0c304929234fd2ac9969473245064ac18196317c649c464c9542ab0cf8c85794a19d6d92286c7049ec32125ac76495ec328ebe0c9a1b1c9fa8d2e7712e12109748e8a48e436131abc0b32191c0d9233c4b8af91857e7e97282226432334b25465042545907ec764cb49186b678a0ca58248467b1c458d36164c0d56a7103918b0cb494c8c4ba8e91ac242a864240c29cb781c8c3a9616acfc0eecf2c33f13f5bc8e069928ebf8734a6b6a18c82be434749c5b95629d4633d3f3b92727e939dc970b54225c51a9c9fd1c90c9d5e4fc77099254ea48512b70a0d167e28d676783f61e46a781d859283)))))
(br 106
(br 140
(br 144
(k 8 12 0x68c6d4d2759f8cbcfd47578a3d954359147968a3cb7422a4ea284af92d5ea9ea6aa6cb3114ed727e29e9a29a3a85a5069750a5b470baa5451a9e5b3fac818f0f650af306ca19351dfe5b4712e34661d665b3f2ea5d6e74d98b142a2975e8a7d345ad061bef610abedaea214231e1e9f312625ee9a25f2612f7b61d1eca262619a3bfd1c566d73f968baad675106189514c96797d345ed8747b98c68b8e3555afce606b9)
(k 8 13 0xacda459c60d1d73512226083465d6631151a9c446b35b30481ae6d225421ed2183d8c4546a90c1a8e22b5a8cfc88a0627eb903ab075f9fc4546186bd1555cc465f3918e50c50d736928731103afcfc63a56ce10e20cc398d1c58d034385ac44f33fac9590a1accfc224189d4da508b2d0d471a39fd6553310508a988cfeb25654750e62c52a24b811389aa83a92cb3e0eb3119f8a1d9c347979f8d1dfe8f5998ae5472d))
(br 100
(k 8 14 0x99851d7e7eaf28699840ae4248a1a8f75564c5b49b40833492b5f62aa5460956b9954c88b146830ce9a4ea6b98a9510651a9ebea99ecb428ebe5c89fe0c6bda45c9af5f8189ed7c5645acf662ad1592fab598ae65b391a5144729d6ca4f4b2a9cac8a7989d44f4b24dae625c3b9bc9bb2ae425d751b5233a898dc4594eb5bafb155e2e29715f4bccc2e52e3ace457eca2b75f628ac9594bd6ceb47818539af5f0a12e6d257cc50b9ba853e8cc7bf9d6634718a2c2c5d198b2cb755ccfc68d7f5293f5a57203a751894c89914f69afaa6633d96c84968c5b48c535c98ad37131859e8e9ea7f2d0a3cb42bec32162da4ea29c4e662224759fa8c539334f4538eb214db5c25459e7e2953154a8e5a2eb3d12252d849f8b4aa5379790b16bf11)
(br 145
(k 7 11 0x16553d4d5f9eae40cfb2d644b53f14679ac8a330d32c55093127b1d27a4f663890cfb2a5b5903bb0d2ec535d5265cd714e13f96adcb528772590914b72e6b9bc30ca325b0e25e1424d2cac5cff0ea3538a3146469dc519ac40f6e2f54dc3a0d6e6ba157321)
(br 150
(k 8 13 0x564c19f9592b29ea84c1b4ae416d33069254a21a4be2e25f42a8ca98859e8afcf66630f692b451ee2c392d469710a2ed3657d592be57efacae1cbca7b7151ad5733118a0974acfc22c254a734a8d2f31262acb142675f22cc34bb5d52263895642a7615c412b65c4aa6623473facb154251c2bf3d679955667e5e467cf56a2bf3f27e5666235c2fa0ed3474bdd4085becc6a25f5539e85196b3117651da68f7f27a33f264f45c72b47b48a3da55927aa8ad4a8973a3a5e625955f5667f6b5cc8427b3127e67d6552262a915298969a3a7f59508a55646196b312ce90b05ae133a886456b552665ad475ecf0a9897a392d4615954c96a35acc451af2316832aab28c392ceb952f68e107b70b5dae0ebe18390a54518a39d56b03accfd7311)
(k 5 7 0x1031730cf57c0d732124aad9510f243d6c40e7a40c639cb3c3a8bb468a353cfd7311)))))
(k 6 8 0x67d66432d18226428536c162855b5c4d8b2ccc214d70355b05734113d51d5e15ea396812eafca99f61a092104cc877259156968af2829ccb6d21572d9f9bd72c9))))))
(br 132
(br 110
(br 81
(br 53
(br 179
(k 8 14 0x17b20c2e29d9bd8e53e1c1758b2837b3798b2837b3bd7c14f5f9fb1e57d0fcf8b89ee6f25a81d7d0fb58141a3cb53b639ef9f05eadd065c4bd6c9713646cda42cb61b8cb4b73fcdd0c516f69f837a233faf965878a8a8b8f057d7b3f1f8bd67a2d4e05eb64408e29fc396c516f618a9d23baf0c34ad7e7e01fcfebec90d98eabec311d6ca7f0e6f145c3c3d8e514ac945979554b6233f14528a71368b0d158a5755551533871594444aa8baf1f8710464447f3f0bd17b616cd170e835b88885665b114acfc5e8bd3f8b2d852b3d93e0c3ea5a9db424e8c888ee44ba18b3b4fb1cf7c38889bf2fadc2838709faca5f835bebce5856706b7d78fd064b453c461f63)
(br 191
(k 8 12 0x81863c0f0f3d07bd76474106f43d8e7bd24a4b0e1dca4e8d8317a6dcd5a4c0d8e68c558378c6952ae938393d7c605654b716628a13642ad87c598b2da0855adc5452a55c9cf712a2f4f706eb755e3c48d7a8c8c331d0f1ef234a9de93632b2079d1b1703af89ea4aa10de87b16c73b1560ae832ac4f65abd9573bd199d1061bc37d7c4ec512d9ecc607470b2af4be1bf3e67c43cbf97539b7156cbd8d6e5a40dd57c30de255579f044a4a496533b55d8c28475b29ab0f639ef43)
(br 83
(k 7 10 0xc7c3c9185b2cb23cbcfc2a45947d5e8fc97d1d1c9f8a3a7e57c39652c2586cb8791dec97b0e04bc7e1cc7cfd2e4fe4605312f1f9728a9de1e1f6315207e91639495d572035d1b1d9e0816389fe5cef2d0ba4c891e1ec22a64aa112a27f6558d8363c45925944b4fd430964cdd4a1943ba8138ff659eae42671e0ef832b9cd7b5f)
(br 59
(k 7 12 0x1653de473f32e9385158e7bebc017adef72316f0fa2e5e5e3dc973167bc8e7f6b13a4fd2e32f3f3de4644496b54a481fade8b9787d8c5e8de0ae379514fd2d5c83f1ec6f54b242baf4408244ea952f65537b0d8e0c34a9be4f5f)
(br 47
(k 7 12 0xc728ac0aca12e2dcb671b8cfc60e4e62c31f07550b6c39ef2f18e91d867f7b01525750af4649515ec0f0e48c918595932d4a8a2a843667f235ee1d6e51460f0f3f6389ee0e4f6b0b7111c292f8f9f8143455eadcc7c39ee025683875ba0d0f1654a9af65d8e5957aab93d8c1925e95c97d1927cd82079763aaef61525e92e23ac755e8c5873a2eb2d98864cb4d5aac0f0f47)
(k 8 12 0x58c5edac556c65150fb5e1c1bdc7b5a7e4bd8358c30cea878b0aab832ddaf0ec73dc378c19bebe4ec5ba0cbdb0e6fb1c9c12a57939ee292ba983644ba61eca3f2ac5ac7f0f1434ff065b6398358c16ed72f5b881a64429b251e06c916318f5fa186695f92a1ec728603f91e0e7eb7b8a042c6cdaf923097afc0ed618e66d7e8741096a4f6b0eb4712361cea87d7eeb31063d7d494ff060bd25ad69751e062929f92a9716e57d8e3fb1c442f97))))))
(br 83
(br 94
(k 8 12 0x5c457ca35112a5c839a559311171cd969309292ceb4d442b83098c79badc50248c9690fa89844a428b24e64951d25aaf93f91d9572811ad0cb080ca4b92dc4b292f94d850228b2912b514c8496a2610c68144418d025d4c3431065956140a220c34f25325596a3675c9f44393221c4b246835c9920e6612e4c988b14a18c52a654ec257d8fa1d965a50e8a61d7b15c59c87adc17d3387c7d165e079b8aa299171628a7dc483326caa915f59caf971596ce79a180c63581d9410703b29768f2d14f32767cbd16ea13264cb4948b9b2d0c65835b2aa67b310a3abf3d9f854d842ed14288f325be9854b43cc962218b3f1ca314bb890f23475f48e7f61496ca4942ad1652a1)
(br 100
(k 8 13 0x43c4a895c3a1e992068357ca2cbc408794aaa22a44a9e6cb7505cdc5024f4b8d46ea4b496acaa8c0ec2327515a4504b72d1751f90663d2f03322cba19754f4cb091ded67a2c0c4eaca2567a13d369d565bacb662350e5c08c3c0ea207e992079b20d5fa0846c94d50b687a5622277414f40be9528d452512e399716157311aa903206659446593d554c34117281a18639d4188752da542658e32d2a731aa0813add6aab9989640f29913b3ba45521ec2a8b6771e4132cb0c6621d47b889cc65a22914a8c795d978a91d499bacc465d4796c441d47318f1e2ba4606c503a9cb6510254c949a03ac0d8a0e7654acb49792b3d0734cd167e514549032594903204e506a4ca543681cf0e5b25d2b11494c1891a047ba5e9eaf993a3d0eaaa1)
(k 7 10 0xa901e4b63da6552c50b61435f4b888a7440a85162230f09b5f3db1cb3a6207541cfc41d56e24c5520b73122291087489494ed454b662a9628812648792e187aaa64b73b0734c84d40cb40eac548c458ed510f5491113254d759a09b4ca558a25498887d56e2b9043a0c599faa5aab7)))
(br 59
(br 98
(k 8 13 0x153b3eac439b261964354c9b29963f16b58c88e0e7e7b896a836b9392d50459e7e1fe249fa4e2c745b3b6493aa66ae0731d7a0c52a32818bd066a54889540cea27a3071112dd3b062967b6b9fc0ece0ea594de262a541a564f5f1323a816ca3412f7314f8a7dd429cbd7a58d5f3065165f3f639ef2328a5145e945638ff125c46aae291ae86ded77529e97a7ba305d6cb45b3e4e630f28ab19a79f86f0ba7baf9ee28b630b2a934587cbd3f0ea244430ad32122d531931444a95653f4f041a647e594de2f42e47e21b2491319034dd7f2e97)
(k 8 14 0x2c2c91674fcea9192e2c33d5053fafb0c8789541adc529aa1c48164831ebf031fd7231d276193f1730f1924fd16835b848ab5532744ff062f48128ad9b18d5ae606832a6151a0dec14b41ba93d92eac614d5b5cfe075f27a102bda2c3ece591b2173553a85c94abd548baa5488acb5d16e9d6a96b2ba3fd7c65d27afdd46ae0654d0fc9d9e5b3103ab64525b2a50ead55c8d513f63b644a58e6ac3d6e1514c859309fc5d662489d44f97518ebe17128ade46d95e9f42530f638891d5862aa751865be146196f5904aa65b24e8eb2d2a59212a750573c967949fd7aa1))
(br 65
(br 91
(br 45
(k 7 10 0x18b87d58aee1f174f27e0d92fd4545c3dac0c5a2e1d3fb595d5243670f4533ab8a233fa7812a3f8892f2caa7c475f3f04fac2d9a292f5ae7f87b3e0c5fcf7d585c7079725a1b3192cb2dcdd9e7f4324e0754f97a530aa9d6222827596a5406cebed76796d170f53)
(k 8 11 0xbd1b2308bd02cb2370bd888bd2871261ca0a23c3ae8baa834f4b862a7db24b04ba7942183a7afe3992e86572ba6c8a092ca096686185113e83a97a97365425f02ca7cb1af46e0d92e8bc98a1cb38b929ed90ea5e9575e7f2584bd7fd7ae4256a67b2b8429429510a50aa4a7ace59e7e1577d2a72d938a9cc450aba54e627f1453ea62d9c3af4be232a658f2e58c1b3afb196354f0e5f93869ec612ba730787b597e7e4c4574a298d9415240d9592a13061f6c6d90bab07554ac44446c634731c3862a875d1025954345c1af69e12b3f0d99fd0cc184aa8b839f881366c7af05f12a1fc9892d7bafa9927514a8a233fc1e1ece3f))
(k 8 13 0xc931425ac935587b889f4cabeb92861d67e070eff43ba92cbebd09f4a8fe2f42f8bdd79fea612ac92f42a5925e8fc558fe27e7d4fb2ec60ff6b57cafa7f8305497b872fd4caf270a199a81568d55c856b2c88972c54f8184b650b15520cdc0f136701865b31159427522203f32e5e516eb87a7853466fe574a2aba1fd8c27e8b530d7a46eb43b3b157a8705ea073fb5854b24508b2a074754e62bdc38a2e9c5c8c527c628c52a2d9058fcba92d7a2f5aa12f5d58abd54e1e9e262ad2e4a197598af41d6ca4484b097034fb141d5920727d13164942755e97c1b2c95689f2a58a207555c850d14a2a7e5b2ba40ed32f15f988c592862dc531a2dd57b4fcba5cf7))
(br 77
(k 8 14 0x6390e3304b6384c94ab92f854b141d5aab943812b2d53e233f059571c1e5c6c96596d9e7f4305fb595dbf867b242545e2547e75b3e4d6e12c1f97c3a8409d54a8713b3a8b3b658e0eb67254e5c18c54f4a2d9c3aa56a6b7c396cb38c34a90e7b9bc16c8b5b997143bf8cf1cc7bb393c448a5b3a1cb38cb1a9455097d8f0f322398815041d6e2a0d0cba84a9d722324e7311a8fa21439cc457e064ac458a12a54dad530d5a39531aa639536b9882eac93ae5d47a18d461992a12f8d514ac50c63152a40ca154b244aade9e97)
(k 7 12 0x29eab15a14d569f1429683aa84fabd15a1f4a112d1f58b8706330e4b628675f5ed9c54cb6346144a1b189e1e2aa9fe4ca892218d3e50aab6355c9c25489628912b50e12a0f22f4c95d25454c5f432a522c537840932570b3a858a875e84c5433adfc13faa943632ff434497c489631422f17cea6f0ea17c52dfd128755844aac14a91629bd3ec7))))))
(br 97
(br 74
(br 85
(k 7 9 0x5bd16230bf031632397f1b24891cdf270be0be8b244c65ed5f2eb6faab5c4c6060ba911c197db3550614bdb21d592636ba5c818378e7731425d5b3556b88d1b25ea237340c1b4bf3f2ea325b22c28d3254227f8388d54d6c7)
(k 8 12 0x4bcfc81a1e49d06112772351627a565131d0ef7108b378ee3fd7cc60fec91615d595a0c0c6090f136c764cb4ea061459dc638612cf4531cef2d0d527b1d4c445d048f030472832735cfecb4cab417d974b8770d9cb8ee971161dcfe51af8546bf3115f96d84b0c74b08d9ba8aed840d5b375cad04ea31cd948c1fc87a2c8e9b0e64587712d6cc44fe834ca944b5924fe2210631cd61dd172d3a87f28a07e6b3fa0c3b8ff7b12da2911879590d72d91a2d32b70ee398992cf714593d12e45d954248c96a5c488fe4b92d49c2ea5ce62651683528419447728e27a433f9064bcb497c8c3996565c3d3ebd))
(br 102
(k 7 11 0x5695514394c954215a77222833f80ef670ced5d1d4a091dbe869fa656e836ca2c0ff4143cab9390f0a155d1c879572714387adcd62dccb1424a54a282c51b3435bead062dc7f0c5b39cc973ba7c0db252054240c92a855a15b5f25ceec7)
(br 151
(k 8 13 0x41887ab0ee732ca88d8c88c945598f52533450b1aadae4f1652b498a86a5ae8634a475929e4369225069204cc8d6f456c831a5255c96226b094a84e391cb29b288d9cd627c972adae246b725ceec7169a4883a893114298aa37d2c7119e811297b6b5c4ba0c5cedebd8a1b19de8a48d0f2da5bcee971434b89121e973985cccf67b1a0cf20912e763b399cc790691a7c11d8e245aeab35af418cce23823a6e8e13dc391cab1dc9b6394734ecb9dd2f03)
(k 8 13 0x8b1b250d8cb2cfc4cd241fe5aa18d5a4850d2543bf88164ab440d0a192a14444fa0659c2850aac50850aaeb37d2aaa1ae41d5321d5564458e28517991272bf69a08626aab988e14da2e4c50c52bf6ba093f88a86922ea34841a44a1c4d7c12262542693389127ca128dacadaa2a3c4435c41cc523655e820d3f6322c3aa4aad25ab91324a55a40d432ca43cc788cb54b5d15f9298a4449950d2423850cb4ee2b61e43d3e0c550b5d2e43c528a562a442948e2ce8b98a867f41af4f22e444aacbd10f88a7c2b4a155850c9c93aad7a1dd3e7307f939561422f51228492a247eab638ab0b7acc3c774fd8c8e97231cbd1bd3e1426711255542c755c0c03fa656faf4189109944871216cab905ec9522639253fab6be06b96f59c7d8d6719f5f87a2cd73d))))
(br 77
(br 129
(k 8 15 0xea0894396c3ca5d52c707e62892b1d5207e770afb1c8e318d937aeaad18e1d431eceb9c448d18cb628a634ba9d2a4c4638316d3315047ea714f3a8d19dc954597b246486362945364a2888b652a6729c87658750c39752e8763a943041f31d4e31d5a2945484753d652f1479e8b7a7b3197e1cb631447187a3b5cde29d069f04bb659250cb2cc4aeb442a35f88d558e2fec92aac718217d8e87ac853b2c159b48a196dcc2caa5a1dfe8e28250a9423d56bec79e84c6bac12d249592d1187a3cfc6c9966498ea5979eeab)
(br 161
(br 57
(k 7 11 0x64a7ead232b9afe9fa1eb719208ac94f822d74284ba6d63855b1c43cd255adda33d16e6b860d73a2ebd6f28a9fae687d9d8f2f27a306b8cfd0f53816c43d92cb31a9ece1966310f11ad964ab44f592ab6b90f0d9648fcbf8a565432ea2612766ca352fb7a7eab63a54f7)
(k 8 13 0x21cc92944a4874badc1ae97b98c98798c2d39fbf92fb7850a1c429a21b58f3d0d963cbc4b72e2968e95c9864a9ca5060a541e592a953e4c64c3c1d54e9712a51d2f19295c9aacc60b3cfd4ec52e427c4ca54f74292eb74196cbf843b04b7ac8b716e3f21d2e2765c53bbab261e294c9af84fb040ea53b5d2ec9318a72e45bcf7d7811cb48ff2f8325b679fadd068b08760887322ad6385f12ad9034b1d536532d922e48318f0f4f81029da24b68718a41a1e9f5295d4ec9fd649da7f3d1693668e0c69527ccb6b88728e5f1473a96c19d2acb0a0a3468dfd2ad963e4d5643))
(br 169
(k 8 11 0x96b2449e4ab8cec938a196d2454959ae8a5324aec465a1536730a1316499553450fe45873639532d2ecf465c4fe1f0a475522a452d04228db1196887e4c87a2c6298c83ac8539832d1825cda4c9ae74543c83b3a1c61ee216e52b14c1d572616f55458cb087a658a45add0609896d4e116988e2d956b24988d95d5ae1b32d516cec11654b8862baa2a9cb6c531861444324ea21e989d44c48e99b390f4f8aea8ac531a9c638c7238c99896b0c63add5ae2d7451820776c98d932db3ab4e695)
(k 8 11 0x1ee2acc92de7ad117f59d6e2de9230eb714a61d6e7521e9914235aae7a30f6b27aa49e459d6e29d56a597b1c3195528a8798d9209d1d47e1aed931b255a32c4cb1c5854130a22c55282ea35aa89198a9caab5ca2888a5c88b5db2c90b7cc54a564afdd6aac755a543deaa628c5d5862d3c9e8954be7f6716e27eb7aa8b7508c0a851162f0cb6156c906896cd93cadc4fb14e6514d92a4b913f0256233f23ebece28b6f12b3faaadd161f434465aa67b3131467eac29c7e43927b5a8e0b79e8a9a0d9d47d596c558a4a7ad15b9cee683))))
(br 101
(br 83
(br 57
(k 8 12 0x2869528687a0a450f043a452ac525e669111d42d88e994a88904ad4c8e993db1c3c85148e04948993a28cee6af93b8798d2ac927a26450e1e854bc633c8d10a15292d4f4f2c7025f73c496cfe634a8b9e6c516cf2d2d2bad0c304c52ceaf83b4b70e47b48c1a2a14c3809ecf7325aa9e1cb67f43af44881b9868a2467a2048e95b49eb2d12f50e14a991326d14ac70a19650ed166818cfa5ed8798987aa87d2aa55ad830a4f7bafdcc93a2211d4218dae06e23a1c1024788e0eab6327ebf93f5fcc264d3f9ed0d2aab)
(k 8 14 0x1ec2561e5b09e83f5fb19931b710f97ac99a61da797d8e46530546c2ba95128d9c5ec9c53d8a4f52513128896cc53f615d4b4a8b93b3e1cb643d932cec99975585eab3938796e86254cd1874ff1a4be8a8796e462444f97b8712f19c33a447fc689534f2fa2c8c3f922122371fe5e4bc239ae62cf4f215a9f669671927b1229f1925e9fc528c15e99d2b0f0993459a2441af834899d2aabb198c9f99a438f6319434bc32522324cf3dd9ee653c668612c6779794c26467244a79ff1a2552fa298e462ba9fd3cbfd6cada7e33c7f17a87b3e6c3167aa1a5e0d2d0d0403b5da0ab39f151516caac8c9a0e4ecf7305ecf541b3897da69e27c43e3497da67f872d850cbd3f15d3e895336aa98d3ccbd0d5703))
(br 85
(k 8 13 0x2246893daf94524506a109d2d2889d5459787f9ecc44a963418246bf3d81d5433abe26243a5498cf4e6091438954f4e6a104f87343e5c8e10f592fd56c7270a55093d4be622bf9717eaa07f92b3ad7a842384a91f2e334bf55b192f24a98aaa08f2fe0986460aca5e7350911aad8c4f54222266a7a47aad7e06175b1cbc218614f4e77f0d157cea5bd5f66868ede479785bea2cd13f6697311e5f953095f9e8254de430cd3a8c2141a8e4e7a73bff1c254de43875068d559a6114244cf4e797a1b1caca5e21c254ce43dbebe24443ade97b1c18f11aaa544a848a7c953a93d0da4ccbd1263b18979864609ea7ec6630c7224de4312fb184ea542572a6119b69b79ce86d7)
(k 8 12 0x12328a2be2d9cece0672ddcc314675f9ea845085b44889112735681de46530a14a802ece3ba46e62242ca84b60a73d0b212a2ca447767379cd8aa50874e831a54918c6874890319a536090f04318cbb2f14a1fd927914a31462a9499ae92320d02cd549450832aa633d077ae90f20e7a790a6318448a681e1cb691906871ae18d313a8850a648cc6916285b28620ece6bd743e94921cb6bda07312e288a8a8ea7a553fa557a0df0326265d8e6bc8cc3a0631cd79194c4f5ae0cd42b648e13d23d9d43878a2a5ed79198cb190e10fb39436393a0d5a9f)))
(br 85
(br 65
(k 8 13 0x1273dc19a47cfd0ca18f707f5eadf067314abfade2864e5b9ee8b19a1fd6f53d7f1b3a70e60ec2f65e6697cff875b8d93062c33dc39411fcd9d397cc0dfe4e7bd8c439ee19b6fa1827b275e9430ff4f5be0ce60cd53adf4313f66832ea7a1cfd6e2be9fa864e7be0d16111368e52a4fe2ddb2cd08e1ad6e7b94ec909112992a85439ea5ebdb18fc5e8cd2f50e17c98dfe4e7b85bb347bb244f64ebd3989eaf4cd0a19ec9cf71b23fa5e28b23cb8a2aa493a5e7f2f969366feb7069285a225e7f5ea9ec77317a2aa6d668baa5e2aad95a59ac91439e98797af40d73d18735cbd7a671696697a87a385ecf40fe6b648891fd7b2f09fae569368fecd539ef03)
(br 107
(k 8 13 0x12b5d16f4917b45b78bd31cbcbaaa22ea951754458ecdb7d7cba9ee9e9414f437c08b71a7a0abec727ac9aa8d917a892b24f70aa118e5e8fc5b9924bd3d5ee3e520c2d91416c88b88ae4a2a221114ab659a9eb244467a28a6d97af4c763066d7c8615d5a70a32263bad7d161b28d0862bb9739cbc638ea1554a70631a2c6ef2e4a706736cb36de5a42f4c7730c65a487470d9468a2d955d978458338c28b31894db4aae54e6d966dbf26564b2ab35531f29165668cda789531f3d053a858e6cb36be2caa0ca65fb70cda7845a548710a6cb345c502a090ebf97b1d0ca1963a781737129f655e98e5f23)
(br 53
(br 129
(k 8 12 0x1314953f0da6c9594f48f5f292575692cb63a18a2d746092f6967e5e2d22b38fa1d8e7ea71319e9634fe5e555634fd4e334c12a29faf50f87286b78a0a7b8b19b43af97f2bf97075b2866e2c8ed0e4a21c09252929ec44a489ed7e871d6898327a2a89ee1c50ceb970752559a5772fbd13db1ebc8f5faab1c0acc76caa29f73a4b464cbd3d98868b1c347225fd3f7506ded397b98cdbfadf65a1827569ac97361e7ac732461ec25a6eacdaad1cf7)
(k 8 15 0x24e16f2fb7cc4495438113d5093d98b44b78c914ec7afd54a49a24467e3944f5a257e53252925967f9d0546b2c2dfd619e92fa28d12bf2992ebd421b25bb345396e7bb24509870951fe5e22c7aa8f732e61d4e175a0b345957b3d93e2c3dd7229cf764d54c76306cd7cb499b6f2be5752a9f8cdb7b1cba92f16996b36df4721829f1f970a12dcb496c2dcb67163f2f830cbcbd6e0a146b352f63dbce624a6cdfc344d9bf9cc539593442f64a9488c92a7a1a4bd21ceefec719a064d959a2864ac7af81b297d7d7ee62444f68b3f13d39adc13d64a54bd19b0a97c7e5ec7430bd9799a122a2d8c9fdec6693f97e1d4e514d913b7b17fb18a2d8f0e2317a735b9ef23))
(br 129
(k 7 13 0x15902b3c3b9d0f2f695445e98f450489a3430e6a163898d957b3d0a598a862232f6080fb3150eeb2f5ea1c5fd11648acd0d3b0398cf6352cbc2f88d339553dd1d8e953dc545924fc9298f16282504d1a3dd45c8956488ea83874cd86aa504a0da4b4969bfd1c3f93268b1e865ccaad1d42cd)
(k 8 13 0x8917397887bfe5c5e98e17a87bfd1c31ebe307c757cba8cddd6ff47138b48c7ba8db7fc98334b4e8c6058eb4eef2f5f063d9569cbe0e7e8b28a57d8e27e67ebec7a2c87cbd8c6088d5d52a50c2f6a5a2a865e2859b2313f9683fcbd7a254334d23dd7b9d12b55b184a99b2d12abd09796f2747a198c4a99a4fc989857f2d87baf47b8bd40a842859266d54428f75e85506d25ec7cea054218363a54851ee3dd02a1aaceec611152cec528824ed6ecea84122953dd92638c9142c7afd54648396392d12a679e95d5165f31b995d4fc438d16685081567b3bc9dfd8fb7185c79732bab9dff265a4a527b8f9fe5e8673)))))
(br 69
(br 83
(k 8 14 0x5fd934fc28b75a3afe234752f43dd93baa3a33b3c0ccbab650ec617a630c92f6075ba38b919a7bda47bd169e9719a5e8f62f50e5546493d5eb5cc6554d70cd6be7c66c9c4884ab04bd2392e631ae939cea651c1b57a63169c88cc31c676319f3698e9717a2f4d559c9eace49b492217a3f63cfe875f0a15e96e0d75ecf71e69e763046bacebd31849f1f5503caf67ad72ce9dafe27abd27ab7c79cc27b5f17b8f6b85ecf6ce63a9831d7cc70afaff31b28c7d967a142c9acedc3566aebebd31d9c398c932e6aecebd3197cac8286bec99ea5e870f1922dccf324bd1434c41554a92a857a5d15b50d67c19470695ed7c7e28ebd819ae7a7b8b716e324b7b49b44f9fd9a832a265e862f47929662aa8a494f5fd6fb72aa08db2cfe8797ac850dec9fb1d9b23)
(br 91
(k 8 13 0xc1edcd70cbb5f6f4b8d94ec9db561e43daf43143b78bf9af4321ca98d7b1cf61e732ca172991631b3550d9aad672e47b78b1d2487d0efe4c5552ab593bc8c3dd4a4ff06336c60a29aedf6b0668cdb5e5cf7b7d4c516de9fe0c5bc8e3369e0d9a0e5d4f1f86692b833bd8eaa4f6625946cb345ed3c91dfc1985accdb79acb65c4b8899b4e0c3659b6f17a132cd6cd3c7f973de8614a4acfc232d916c8e4b47f431712e3619680fd9a5152a1b32dd5dbea61fc4fe5ad913d4c93f692df45c18b4a8b2d0a55559ad9b1ebece83)
(k 8 11 0xb917a335727b9dc2a435a1e18331a54cd6cab5922e2d928e1b50fafcf4f75eb5c11d7a2f4a395c973c92715c6c8b697668c12f4496feb789781d1d2706721e876735814d72430cdb7c0c9e9bc27b03a386cb36de976ba7c9e8ad1184bdbd5f21eb7abe232be53a9814d3eb914227db2ad12a1735f9eaf686112ad21e25b3daf84c97a44ab4e75315a244a1acc8cee17aa10664b8d587ab40a69f5c836722c9073509b29f56810f3fafd9c286bf3d5ed0cd6c7)))
(k 7 10 0x2c61b491afcf4f72c6a7a5e4bc5ea1f0e08f41152c915566ae4b8932c50b4d165e1d4a19eaf68e9f03fad2cd14136a7a5059bb3b3d72222cd1114ca94565659e96966b3d8a51cb1aa2cfa4428461668f70f27ba458b691327bd1592145b28752868f3d0b1e7cfe4fc28f73cb86b0c66dc3a5ed209767f2f73a2cbd7aa7)))))))
(br 104
(br 145
(k 8 14 0xaf40ce50bdb1817b8f6bd8c2f54262e1ed206baf6b72f1ae6aad217a7917aabb8ac4ce86bd7cd5aed669217a730e663dbc2f54e6be4c2f5022f4acabb7f2ca4bd9741dbd6e639ee8b0ab63b2e862bec70cb2babdafc3c2bf8d368cb87e0c32d5b590da6388d30eaf2f55621ea715f58b1d96cd3de73252c631c90d843698e58eb325af8246b36348458eb290adefe5bc57dae5bd8f5da18c5052643a741adcc7066b65595b8cb63d0e7f1d0879b28d03d3a8a55fd0f364a267a0d6e63887d3cb4a1ec199a29250e5eb37f149d3cbd4e149cbaa6b796fa7d64f72a2b1a9f2f5d82f6dea7a44b48575261e292bd33542a710e52866dbd3ec7658ad0b65261ebd15a29cd75ee0c6c8cb5246cc755b591495685b94a87a0c35ef7495ecbcb7a9e2df5da19438e8a1ac70f3650657b355735)
(br 135
(k 8 14 0x98a76852624c5771114a0da58d06abad857efa64906a1820d0aa767dd4216d229ca1678cb2ba83095156bb4398d945088b3e965a1a957a17b3115f4ece636ecfa9852d96869b62cf4a1a92313439e90e629aa66855d3d4905ee852a6684da34c7532ea18c5590c5599763d092f336d34360865a9c14d375327a17b3d21ece836793d19767155546ce8325ea785ce5ebdb48d5296bb4398cd49e8a98a7cba4ebda48d5197b2af686106a9dbcd50cb638a7cb820d9735b3d0d4a272a485d9368d31d4c53e6ab2b2615687336d343609932ce8b0e399d599e865dcd53a49cc29f0e60d63b3850af4a593a0eb62d33d18f299490ba165b3cd50ea14dd4c59d769096709d5e945599ea0d9f25)
(k 8 13 0x41a073f1aa4e8b12fb2152881ce59f25062cc4c64c4cf418b9b3d313f8ba8c4c9e637354c32d06a990826d4a7363cf49eb2631cae8ab90d1c2eab1529ca6ace53dad863d7cab20c63d0d039f858ace2be42a9b56635526290820c9f42d9493a94b28c4acaa752d0c3d8a72ca33ee6a1a0d36c59e9ca29cd52069eb3c9e850e5e18f899e97453ac6baa592da4485694288350d5e2d33f33e0632481b542750e20721b289b6ab04a48b14e53b81b3e4a17598983690a3a6267da6e68306b93b4da345e99aab60d0c559061495e94946dcc6f19aab60d8e6a19aab33c2cf83418b732e061aa566aa6da1cfe3b19)))
(br 101
(br 100
(br 107
(k 6 9 0x12ac104ad7cda1fc9f9195f12b1d0c218ea72560ab49092d54cb9abe87d0e7a14553c84956082e4c67f28b214be46bd2062cf4311e3dd14908bdb4867ebe8f368f73d98850a4a97a7ca7a3e46c5)
(br 147
(k 7 11 0x2b2951862635f2629551aa420cb1a8ebe2beb2cc467ebe8358cfabd0c14294a5493f2eabc9419ecc52a28c51aa49e8a39fa558a27f672bb3d5ecb467ab62949092ac158c52831969398cee64846791ebf5319ea39d8ada9454b3e7b2519e33e7a31459d2b5512d5e877afdae7f1d)
(br 83
(k 8 14 0x959894b0f0ea4a94b5f24652ace61c9508f36a8ec258cade1c91a1f4f146c397db98a387d9eea0a587a46772467b979532a65b0e6262631cd2a153318e7672d8b4ace630a55e9cc67730a196cc6136c2c84e60a33133d475f28650ca1a8cda1cc254c7435299f0f9eb144f4fa4843aa8d421fc39b045da952a0ff450f258881519d44ca94aaa7e1cd8252a555a2f4b128c5e8bdb8a067907b13279988779194a9562cb4aeae23e8be102a367895608cf09f5892ac1569870f7230b128d52cf6287707931a7cbd0ae9f43ccb57648a554b250aaacead316422b454b156218acf15a62b0f235182b6ce2f742c12c6aea873f15328d3fa2c8d2b1d)
(k 7 10 0x25267c748e8a396ab456894a94cf8e8518d4295475396b14295469296314162aab3f8e862c846259598a54b18629bc5698a3f9fa8e5a83039af6c533c909624aa951e20c9e9033db14cf2d2316426ca95377311dbd814695c18a381cb428ed681a871d9fd7c287315299e095afd0c4d9464fa94cf14a4f93151af67a0a362e14cf2e6625952cb93a1cc65a2ca5858aafa964b0f))))
(br 102
(br 85
(k 7 12 0x7d0fea112128e7e4fe835504650ec1bcaaa0b373508c10a796e06870a15e899142a54a9cf2e5e408e7340d335509a966e6a1c3a9c9692d3e94127f2d5089f8a752a56ab271322d3430954cd54a15292d2739728c65e5b439f8435543fa846124a495436928e46c7029f87e196d9324a5a4b99ad8e46d7)
(k 8 11 0xafcfc48c50e477158c945894116953ac6473517aad86306ab9aba5b9195b18f234fc3c2897a0266bb414fb164618314b6913db1d6d3e77b39555a55b93a0cb28b11eeb615b2150c4a98e618b5c855b8552820d3ea5878528608c154d957a4e6530f0a8d0d395e887ac96f2df3994c8e4a18e4c96987a9487b040fe9f6394e31c63ab458a050f239a8992c492af421c7baf85e99c8741cfc2be87589412ab354c8b2a6b53081b2d0d7b231434fd7ac117a9395e4f83ddcd4e1628113eb394f2102a98a672d8e6c743a965aa1))
(k 7 10 0x36a42992943e923304feb10ab4c8ab5894152a545587348d320ab4ad054a0a337a7c3faad62c704fab5421b487a9428d0650a7e6a060cd493a8cea9f05da54a34fa640f20c5070f2cea14aa965ac524e90863972a51ae2c4a363ab5571d)))
(br 107
(br 145
(k 7 12 0xbd1ece507b3c831a548f1ed1ad51634bb0e12d4a856d65216aa3c8e992255216aa5ebe0bd9a9929f0d9628548954eaf5aa9797b0c2bf2d569432e5210f2b2cbd7a57c526be12d2352b7512b2f9aaf4afc75b22c34156d430c68ca4b2f10231d7a9696518339c959fa1d7c9ab0e1b450a1e6ccd6c74f669caab)
(br 152
(k 7 10 0xb14657b352862a62ae86b1a091162830e870f0baac52161a5c4a9862c686ab5ecb43aaea085c2db67a28f75908afe24a9dc4d8873b89d41166db395fbae552a5d4a9c8412b5f43e873d25a33e67ebf3da1aad7a29c950312652b2d12aadcf49095b0ee95a289543e7ac362b2425a8b618bd12f5e82f68b2f61c3c22e866196254e432d4b91110f6187330ece5894790cb592d5)
(k 8 13 0x1aa509572d02c536796ac64515ab0f0d53159229e369cac55882999240ca76aae450d9a87890b54cd8c84fc944ea84b964af5161195ecbc2e57ab114727d8ac9355861125c8a1c94b964af41f43657263b18b1464649f4589b2b9a1b34e555a5c3255a57d0f5e85687e2e6b13db25361422650fc7b3466a4ac90cd64dcd5624a354afc953614562a6cf6c9818a29639e9aac961d6c3366a17ac9a5413769b38ace852ad50fecd28428f71242b4d7daa242cd0b9b785cda6bed5458bd35586979686a8cd0873368628f2181b551635586970bd5892d5153510a81d652f6a99a8d8c8bd0d545d0c29cbb6a98c4d69208b4ad0d456ab0e1e0959691d15f31cb6daad0e21854f192a69083aab49f169a7a1e12ebdafa9cc62d2cd94c9457c94c7525568b88b1afc95aa9b0952ddaa494616bf2d56b0d92c1)))
(br 98
(br 140
(k 8 12 0x9516e12ea32bb2f4f826d83834ed1b35474b092f98a42bd0cf9a84aa344ee9e9712e771234fd6248cc72a59ea70145b341283214f99e835194712ab712e77097254e643cd9b1a0d86cd27e051e5cb2d9e862cb21a3cc41729f5196190cfe5a30c51e06576b6147b5cc4accfd468336235aea58983183c3a83611537551a9cad847586772342f662a3cba568a18697146a1851e0e8b230a3a2b3e4ac9096ae436a0d466391d4b5524752d4a8a92ca95041cb52a0895965b4351d9d2f9889512a28a2ee5a9546a6d8250c36c0c28b875e84631cad4b6eaa3588c1133550c21853260d14566aa40c57d668aad19e16b51a5c594a24ca0e8abd14728e9fdc458983593994526347b2cb642d5)
(k 8 13 0x1dc832e2b127aa3c444486392a9b60853a55932becf143526bf694bb545288925d3e6798650c5566b11051e5d2ead94567af5ab0f15909146a922f69f2f3042952eb16a82c4a1538a141cd42c441dc5474366c8c5e986486ba0aedc69e29e96a86a35e8489033ba8c248ba51a0d3f9729e29ed8a5aa35e8834fe1d2e28aa3b0c2a41fa9d3651d8697073242a2c0d367bad85954f4b57a27b656bd52a367861ec6a31715eda45a4b4a8f2f4304b54771cb8a32074f17a81cbd4e2f5035bd1646c9))
(br 106
(k 8 11 0x12e830795ba8e6b28e596776713bb3a3c2a2bd636d34314fb39972c4b4c8cc1a18a3da6633514716349c59514d6ce27ea30b1a4aa2d9a1c749888fa489fd9c418c328ed731a3851f226097144da4b0ae33f197ba889596cf31a1cb49692db2851a04ba99a28c8db3d84668b39dc60d758ea05475128f21818770835da1c61857c7e3918d469721e9093b0b63c965419d546b74a84ff07514c450c9fe0d75b892d988cad253f90e5c5ee43470833b96e25a8353d9d1755)
(k 7 11 0x98ac6ad6249a965287355ecb45697a27ead58c7458aea1741756371aa89d5957a48ccf24667af64a2ab3f2c49fa563ac918259cb4d1e0631c7713fa1a9ebe0da6c85363d0d2e26ad9302c796f97103aaa9e462f4d92c6b7169a1d1c28f03aa8bd22d03a1a9d5613e970ab25ee250e3b3f0b735c8d46103a897b250a0c0cda4a8b751c40cda4ad549fd9cd6a1c74aa943a095550cd506cd)))))))
(br 114
(k 8 11 0x2ae060589b55703314559232454615660e74fa16ea362d25922834906b1f546bd94b742ae825365a918af15e2aa8d4f54341187a98835cd76c91495b864a3cceab62ab39b7a0d5e0b7dfea69fa0ca98ad9fa3d772368c8429b2d0cf5884ba0cb1b9d0642176bd1825dac4a0a6691aadae15940eceab03eaad8258d41524c19d9232fea32662e499b04d60c2a912eb16baad7b296e8a12bd030acb3e060811768d41b3d43411034599e2669b5bb742bd9e5bd6e206b715b5bd06af459635dc8da325)
(br 136
(br 110
(br 150
(br 74
(br 108
(k 8 12 0x32aa54fcc58c34cd549389718e1f64e5f18e3164e7751e0c0a3b0b154a204c535d6a31ca68a0abe63b1a66d755b344fcbe50498d3555cb855d042ad9b4d04cd854ac50690eb99a095d5ad5fa6cc430e6214d4b556395531499cc451b2c5572217e6283a3830aacb6ac2989b4319878b14755557716bdd41469f2c6a38996bb0d6a4fc9d99f555893f05f9fb2f3114d398b5334c6d72de2d4b12c6b7a675b5555d64092b54d83388b6baaec621e29436ac6e69b0ce282a6e5dae30f556386b8cda6ae2991b6c6ab398b50ce19ee60dc9f99ec6ab4189f282988c3dc69a730da8b083a8a820ee832ae7e18c6b107ab10783a6d8d861bcc1d7c1cb163713660cd6c71062bb3f64f36af9dd4767)
(br 100
(k 8 13 0x14e30ca7b3cf452d046196720661db4f34718a0b2e267f834f492183c4d549ecc4f212e3343cdd68f9759c62a9f3e2829f93f3cdd58313aa8941b699a165c3aea3198d9f62a30b895f989e5535467b0f155458a704753d4c1e54e9b13d24aa20ea49546c6ab398a728e52898d9eaaab81899112ab6182753d248993ccc4556a2a1081dd6622773a2cf3d1551dc1824cfd9a6b51b1c539ae5875a54cc5d470666498b04989e6ea294b0b324919a52d44a89ae32bb9989e67b33)
(k 8 13 0x31c5058e5ac745296ab11950b2e0c599fe64922d4c3146b73c9991249d05bc935544ad56213ecb1ae8e993b695d16fa5cea24c9965c8875989e583591733984da7cbd818bd6193f58c644c6ba058d9f235da38989d4b3a24b8931bab169a3346569b67a88b10c72eb314758a850c598931d4975175989cd918ead42db856567a31d8a4fc9f94b3d10616c8351b146221f6132a30d4b3d0539cd46c53096b06b8c58ea5a8b34a696e3a961a8857e625b9d4284afcc72b719e9e7320c5ed4cb3add4125512c85bb34eb95155c8879162a88f22d2a22dcb59e8b5589272a304c5baeb43c8c560aa3712622859a1e5962c6ea628193b89ff2b3d2c4c55ae66b299)))
(br 69
(br 81
(k 7 11 0x107672942084129662c9041e0cd61926baa832dc662b90b91325c9e4a3b66aa172832e27d1872645ba0f066bb38b90a5298651d6e2d998e444189b20cbe49c6457a58d9cee2841e4ea2c86d64ac54e5d2ce163b3add069f03cc94d5508b718e5f24e77142a7aa853e1cab0ee990ee43d5353d7c5ba0ece89)
(k 8 12 0x832844d89f53942c104fd9e81b2912083b89d53eb9099284e62e45093273a9853956c10dab98184fae4b38a7a996d59e06c1aca1c565321e572163b3ae45c8b992829d7a7952e7cfe2f45b97a9903cb5d51b18971e6a6c90369ad1259d3eb987829cf2c910a3428929cf2284872bec39e4a7530993cb0d8f3d2a614ec18189f11cb28832853f693f8a11af5330d8e0ab106b9b8d9cd76cb3426369c3abe2be3686987a9c3b8c1167556d26d43d4f633993f13153e1c1e54f4703cc94a553d9e06264551329b1dd86b1))
(br 129
(br 81
(k 8 11 0x53d340fdc341897131aea9f0f3f2aa2f8c38ef3b63dbc3e90609fe0cd64f5063be5d2e4f47763d7c6ad0618babafad631c5e1576f2d21126b63e1cbe69c2be6c2c9922f4753252e2eabd41e1d4f47016712b116a99658afae45ee1c2f67f8b17a274895cead0619b87a6ccf8b2a142acbe89c39ad8e0875e843af4b2225938730e830ace3e7a5d69b0f539414ecc585b1bf361722c9935f4e83f62c1fe6d073f02de6cde5754d87e4cef67)
(br 88
(k 7 11 0x33d1243e244e8a735d325e8b5ae65b43a7cc328e65d67438496cf631694392f97359676b42cf75a3e5c1b48e5acfd4eab040d9e7e304b53242d5321338d9d8c127444ad7024d29418aa0da4b5b3cfc8a2deb3d0459ca5a08979fd7c57e8216b679fd64408ac869b4934b3cfcdb47cb93527cafa044fc6bceeb216d57ecf5da39b4f29b)
(k 8 11 0xbd1125a532cb14a9b044da4bac65820dac15caac204995a85cd369f609733544e96a835c8c7044a8f971b9690815393eb59fb055635460a9c5397119e61a75424cad41679fa9d9e3553625d86b93cd6460f0ea889f30c590b53c9b6b227f5d18e5ad0431ecf4714b5f2e2629b507920841199b8cc43b955ad653221418cc7429ac4f9e4322cf5393e55964448833caf441931248bfa24d62f4f22f4aa93b81186d697a79c48d8974619e413c832eeb6b26d5ccf44c831532a70b687b053e51c4c96a33c43cd69f5ca9d0651d8626427e595389fa9cc735e2c408a563a8414a99538a8da50205953a64a163d9d56cd)))
(br 94
(k 7 12 0x8314e4c8a109923abeb9a9ce641da441aac1e54a2144289727cf2c35c835aad933d0c111389133753995527e366ab634cd5603fd1dae9761ac427b89163693c9b21f43ea84474a53fa642aa7312e2056e7d41b64c257425e8f55147c39474c97225c7720db3750dc9e5733d02da9f0e2be7f0a72d90787a9d9e62294629326d0755c931529e42a3875c8ee1cc9f41a1592a3)
(br 99
(k 8 14 0x26c0d2c9358428fea166898ad45b94c6796e332e69f8989e42e592559aebf3d4dccc266b70539e5333d4d8a105d369321b5933d099539ae10a6b14a7f50b35567313e4d84f93651a699e2d53208564aac3689b3ca667a1026b66b0c53844a9d922e4cb29c55d8c5387b53b389f8abaae0c27eabc1d9c4489b1568964a740ea852070e1d5250396496e3aa16e26157560cd1b0771aa8a6c3c5be0eceb9358c914e295969908106371b293eb9988a514ab90771ea3299628890f45c99387192ab053c39565c6d610b83aad44316b22cb3142864a253a3148566da426732495652cb310b21ac960f4eb99b89e542a3)
(k 8 12 0x608c99e8991823cced62730c1439620c12da1cb1cb88310643192609ccf35318251dae35e7a35c39a656333087c3ac61872dac6c131906cb0a08b5a6b34e628235eb36f02688666d66e74799864cf435ca624ac939ac4204998c45aa666cd749a65d679f98b1b23389e9fd4f670854cb5cc6cdb1aac288409673f9469a2d5320bab919217572512ac2e2acad48a073b3ad4ba999e87d07358ece830b1a0ece770995b927559ad9ac3153418b93151963cb19accb053938a9a0d6e2fcb8870ab5c96e6b16e3f8b7326c683b3841dbc4fc1f6e275266de4fc4cdbd2f972d6b18a63fc9c5c6a658d0616f360434ee4c3fae35387d9ceea3))))))
(br 129
(br 168
(br 179
(k 8 14 0x29455865a1cb4a9f0f5509d2964a214cd03ba8db259c28c5dd4536cb992ca214cd928cfaaeb5020ab33b0b4d09d648ab6cd552a55439056596abbd8ab63a1c2adb20a38cb66ca24427546c7146d9448abbde2ebb41172589954746172b554c8a320d7a5ecc9d54b486597123b6465da726554aa9aef65f1551acb4aaa554d65fbd8a111d2672b55c9b1d56534559060abdfaf7431db9865907b7342a6eaebf4725e5745cd57621728ce65651625c8ee5388cd74cdb175548ec5460913373b1d06aa1d7b55b482faac4d85f4bd5667162619ddb33f17231ccbac863e15592e59a1aac7028a54d5caec4991aab92ba4a92565d65233d)
(k 8 12 0x1731830f1562d2ab28d4f872be4ed41b79635fd5fd38ab28f0ec723221c3347243a9f0e1462fa93755652fa38a30a4dd6fab99754bf0ea7c59f44c969c1985ac8a4a74cd12fa49e466a966a61c5674a5cf5a792d20639570ac966a964a52487ae78b13227d738725e57d4a356d6c79ea841df6eb1abe524a4dd52fb78b918ec90d653860d13899e833af49708ec70c725592a797a449797535e65cbd8ed9c381659252572a30be4ab64b7b260bdb49b231d4f9553f0f2fa3d542972a928a59a84fac9632c6ade1c65d7e7a2955903cdd6ba5d66ab16c89b16b605637516f53e4a278a39e56bb6d658230416d3eb11875c85a4b78753a2d9ad7))
(br 174
(br 107
(k 6 9 0x45af46184c6ea794dac410e4ca7d62cd18751c2dd9d4e0872da9cc309a277253ca6d62c117553897618a6a8e9e899278b1366ea791316c90e4a84d0da7958b0536b5)
(br 179
(k 8 13 0xb130c32b9b2ea7f9782826d9fe6d7b64cbeab1862c5365ec7f18665a444195965b342c53616536a6cd6c10cb4a94120c4a9aec6254be183619829b97b6556670b14d8b52be32d36b15189d3045a9136913a668cd2d5a22826d33f5f60d642c59a0da9b60c655687073225462744889d19db29513a60a255628c276829e836b652a50512ab658684a6d7d3b991922656a2adb37508755b0536c709faeab9abf4116f65a74cd5882b6913c8d964eea30e7e9b09d3ea8d6a77192156672957563892aac6b5887f244cfb24594c4d55561e6ea52b1d3a564b10cf41a456a26c8b1160da8b23e1c32683730da26682baaad82a7)
(k 8 12 0x11927ea4860d254f9711936722536d3872b2a4ad21975ad66334714d5254e32e5a70ea7079275462922cabab46836f2fe5053dcbd7d56c735e2cb489e93d4899389186a39bd63d253a294baa8cd08d09323436d36aae832f6cd546496a5d52f6092f1835929eac96b979f456e7e344f23253a29eab60a9f2e27ab5dfc5a949cb8ab1de5e21e9d304316aba0b66eb6f6383065f692eb190bd3e9069704edb2951572fb7b1c4652fcd8c93ea9f0f31)))
(br 108
(k 7 10 0xcd52963691ae156afd668e57e821af4753e6a57c57d36d7173ac8d7bad1e9b330acd9c2952b55a0941a68c719ad79ad8c28d06171d4b2755cb89b29aaaaac2c4c34d86f57cafa7483519dece0ab33d9cb3d34336b7a6e5e4a89751d568f3f)
(br 102
(k 7 12 0x4f46167f4d24a9eae416b3fa6c64315679f857f2f632bf3f9e8c158ccccfe9b590c5564c19994117353b14a09599ed9cb9916d7b189ed9c29d06c59fe0421ec51f59707f2d682a6d9c1330f27d96d70a6d9d56c7b194f28fa932451e9b59998628c21871aa318ab528f339fdd43068e59e7e16385a095916540d3d419283146296481b88a39d5a27d17162d669a28ec535e6b69)
(k 8 12 0x7903aaad0f190799293f494b1cd632b113fa0a6a4fe9a4f47529b0fcc86bd3487d56b29927a629ae14f3f27e9794799188b19559fa1c27d8aa3c08aacc49fd944d6629d4f4f2b91324393558898d646ba637514e41987633c8b3d64a7971accc4acd344394615998a8c44a1d320a7989d5653cd567f6924a16755a1eb226a64acf4113392d65622e34929f3531a156a735d6a1aeb3d361e524b3d358f632b21674d87553cc4acd356b3f04c94e9b4a95f28e6b94992d656333ba9250cb27eab3ed3449512b2814ea6cfd56752ca8943d6429f6392cbc185ac91d4e26c7d5a98a6a93b5042ad5fcbd264a9aac6d2c1)))))
(br 153
(br 81
(k 7 11 0xb7628a3dc58f0be5c5c58a2e3975ba8f4f32e6b14f2836f2d8628a6b8a5f2e43e4e7724e13141a65295a96f2e27d0eea8d7db2bd0a16695f6c8d917a912993f43c3b89d3354f5fb889d28556c7091324b5282d9ba95f017d57412930f35e2c57db2324d94ecc6ba4fd7d43c6cb167d13a4f67e3ca86a295)
(br 77
(k 8 12 0x1316c90f60adc545425943496eb5989aec70b96c86bc95822e74d1af25068dd69a5cebb315aa7c6745a9134da894928e65d4735e2c2d45aa26a21e46360b5c2d5b249c6ab2b974ecc6ba0c55aa442ba9d989e42ad514895160d24992a213b492a26b35c6c53b31aeb2431d8a2656a192a38a6dcd8f3135d56d9baa544c8996086ba8a6a35ca4cc4a5141c597d04cd055fcbdd6633fae85d6632716e9ab64b7ad5a23648783bdcd0f21a64acca45a93160893b048649cd739aad3eb10c55c8accc4acb5eba2dc9fb1c57d8ea135ea33d)
(k 8 13 0x6f6b84f5726f43cd69f0acdd44fda4b1aeb6f0a134cff2e5cc4a9634f06caf52a2eabd58dbdae9707f5aa7a142b52dd9a5e86cdd498d741fc97b9d1d270c966add2a8316a18e2be9fb1d23513584e8c5a629dacd746b8c597dcecfeb35113164863cc5493252207d35d9291a88995a863cc4b9951afb5db3754a83453a60d1c304bd269a3270bacc56a0e69f60a9c09fa8935225ab5d620be4fc9c4a8aca5506b71063252a14c7f16d3ea714e3449fb2457682d94ab1c349a212b4d496b294927106b712aa7c59f41514191e4e25351638ac9649f344494d64973b6918e4ad454ea1141649b212eb7dcc57ee643b18c709fbed3d5fa8b5d9aab)))
(br 159
(br 97
(k 7 11 0xaad9d2908bb3b3c6c8d25364e0b928a7ca31dd8faf0c7458b3d345709528b1d4665e1c458de4f86e51c4d9976733833a143290a8935eb38d92fa549b63aac51916364589b23147d66e5c4c4a14a8a1639a4ee972d26c8d95e85ea44ada9e18a77b383b92e95c186696f4f1df86b539836da4174cd62ad425d9ad91b2bd15d5a9272aa976ca56c60ce3ba44554da33495b8b651683)
(br 81
(br 193
(k 7 11 0x66992b119a6cae420ece0a620c45b8b66aab7097c38a15a87714faeaaa554c2836caf412e55d55b206b2f94f551552c8d767334b78314a26bb3b670e1aaa714e331726f0cb2faad3ac7048d64b50acd5519a6b66ea23367083afe14c5acf1d18b31367afcf4648c918e91c487d6cd56a229c31d23552b2324bd48831d5767669ac488bd6c9f6ba95)
(k 8 12 0x32c4a98e3ee2c5bc5964d542ad8e31d3214e513559227d633111919198a64b9ba8991f6bab52baaaa5e14d4be1caaded6f16f8bba8b794cab57c4ad56b2d92ea2ad2a095c5d34fa2ad3d50813283cca7c9562b340de7710eabb383bd9c3bb64972ad6e0b3d57367715d13355b3aad3a2f41b2ab28b1c2584bb582857ab52da9f0f9302faae4e19b9709566aad6e2ceaab643b86a8cd4f5f24e6388135aad3a21c3e942b50b93253e03f5bf0d2acd2e21de4e315554b94d15530d9c258d69f0ee8b5bb650763))
(k 8 11 0x2ac2dc954d9b25b02dd6a4a96d37ab2d208755af522055d76ce3e942d15a9cc66ad20ceab29d222dc5bd9db28b15f53996254972ce35c9c16b67348cd067658cb5aa553aa7558c719d5554f5f025e5c2ab9723a1d4ecb0ae9f73a244b5aa95d2bba7175608d3dd59a6b23a5054d555022eb41556bacbb3aace63342cecd5bb64cb0cb488a12e4915a59a57468b2c23d54ae9f56a49c116b719ececd6caad0763)))
(br 147
(br 81
(k 7 12 0x5646aab2c19ac4d6aa564f2a12ceb5967aa9f460f3ab6b165aeaa564b4cd6ce4c464b0e4ab5454e635919659d867daea743b87f2657a4aad459e6a31767a8815763aa8aad8d512a39b1c93b18f41c5d9ca261d63544fa5544a93102e94a0963aa94eb2d92c61aca5a886cd04a0ad76766c5d5515c9b385288592844ab16b224a31eb5471515ccd4facd)
(br 97
(k 7 11 0xaead547524a8931ae8163559b6835d073615b233c4ca868351b3845ace9116722d23510f24cad435b06ea950359bd56274254d6c14581acceab5eac4b4827c8bb4d9ea258c1426b558b1aaca141d9e820d6a13168ecd)
(br 65
(k 6 8 0x10f2d45a53a1f56a2d42836355b652b6701a6d2d15a8b51b2b73c8d92dcbaaa2b54ad645a6c62d367a8aa6a38157afacd8e82cd)
(k 8 13 0xb3b061ea715559d4ecb1222ce65d656a61465d65b22767d169a894d9d89f29c6ba0d9d9aab2c664d362c45b43c2639f19a7b53d7d161835f1830f26c16943d9d7acb31d4c5b863a46a257d82169b3887af96787a9d965a4608c15386096ad165d64acaaa4ed41b3a54506ce344a71594e96a255b2cbaaac5560c948ad23055bafa1ea70aacef1e5d4b1afa6c254b123853dd4a89622c54e43d9ebecba98142c168d6431ea295182b10cbb06b24a86cb44b3b05626b14a2a22f43eb26ea9510eb1538142c168d64a8848a74b5ba82453b5d36551b3a544eece988b55645a82fb453aa8d9eaab155b2c9da920ce9d055b04ce314c1aca7d621595595558a7419b04b3d44a886f6096b754aa6ee673))))
(br 81
(k 7 12 0x21cc32c6b78c9a7adc3589f32e62c70cb13d8e0bec72aaa7c382e516a712a97ade770d6c7b38a72de6a8c59dc9e41d9c638d553e1ec61f46497aa1a98a159c9e8a74f70e2de6ae843eaaa9aa6483b3d8c44a9e4a82dcd68932d8f834ed441734f9a8b91f6c62647dae85ea86a2b517264840a7c8718a9718ac71995c9924a8a163956c62c6318219dd0e1dd6e9f0a1acb1d3acd)
(k 8 13 0x36f930d9aa85bceeb230e6bd467a8b0b3b054e2949ed9d3659c1036753af42f4ce5453d13db39e4608d713367a88b5aea543153ecd53b2ec6630cd276ba276a20cd68ac45e98c5a9eec6274535b22b28c94d6cd756b7506bb2cb54a8954f58f510acb1f6e18f51b3d4d360bd31d23510b19ab64638672dd3a163356cd8d167316a5b82d53f67a9867658bd2dd1683063b796f0f24e9cc3652b63419970953375e13d61d17af35d8c335074f5b858ea2a127c9b6389b01a96bd0ac57a1b2bd1b25a98d2a9712a9ea2dae1ab58c869f13d26d628b13d45b5c9485c9ad1619c8b4db1ecec3)))))))
(br 104
(br 135
(k 8 15 0x16b3b17616f5ba9a07390c5cc95f0c9c860767ba84196a6ad76c6083b18b1d54f2206aea746add4aca8262b1f63539af972ea576c76718aaea722ac53b2c48712b987daea0d4a29c6595d59556cd3de1eb616a275336ad753998cf41634ea0e5e5899a4cc4d85e743754a99b536089ea9c4f6c68329333678aad9cb3a0e63352425653a57422ebaa914133b3416297d56ba9d528b6d75210aecf56a1573d035a0d5741669ec48692484cda082ac84c3d767aa5ad8a90c5556eab508b81c859e2eab4ccc55881294cd81d045ed24485764dd4d8325)
(br 140
(k 7 11 0x3dcd6b60d76cb369b6306396b1d3554e05ad55971d5580eab5ae9b34d0b7cbacf1d05b9b69a59ca78ee0d073f09fa0d6e25441ad5562d2874e5aa61c59d56336d34d19633556c15764a53416b591674ea54a3b369a16b6717fb3d345ad3e635d1aa23466e04c183ee46ce32fb5acd745b94f755a8ab2eab16ccfe3b03)
(br 100
(k 7 10 0x16931cb518e54d625753b97ce52105ca559e296ba575032a7334bed22d2a513b11275ada346788b52af64325282989652767e33d62594a91559fa629d098ad60631e7f6727e1555acfd564cd9eb1ae881d245aa67414fe431d0afa0d6a131496bf5d9986aad429cc76ad7e720e641d6c99cfe433d)
(br 160
(k 8 13 0x40d73a4c84998a6d4d3d90b1420c90a735340d1627c92ac596cd24e0ce29a7560dce42304d91825e55523e0631e6721159b1a7e1b33f262aa8b11964ab1ecf5d8182b275bacc6669d8e8a69832111d9fd8c60c0c8188199d4e4d506a1063ac22676131cf6a9a68b299454a544cf224ac767e26735609ac99b5d9aab2b2b4a62418535b24499c7924ac1187ada9a8390935106106cf19eb4c96b3270cb31a838ecfec62b32715b296be1e69b21a9858c753502627552c76be2a69a9b14d4fcd715fba8b96d6b3318e8d79aaae661525a6b22b65590c94679624c4438dea5167b9add362dccf41831ece9b23c6594e29e6227f59479d45567e1bd1e576628355c7606b5)
(k 7 10 0x61d75112b3ab2296eb5315b92841b3e6b6308327aa6dd6e62f33da9c845bd4d56f0e49c9a9315de1ea635456e5f35b1ce4475965584305ba6d12733464494e5baec8ea7b6341cfc92a8e53863c759606ad6cf62ae624749d52dd46a83c9b3758ecfd3611d157a39f91c9f8472af0e1578d26ece870cfaca9c0f33f4280b675369e4af10f3f4dadd0703)))))
(br 106
(br 107
(k 8 12 0x10fc7a9c878971830f5398c2bea79093124a50da65a27a89087298c131a9e1f5314a484bd2e4aca42c14bc0c4b6322d2a50a996cc56a14a60d4c09513d7d1e13d13d7d4f43cce1ebb090a5d1d2a3550cfd4e4216992aa460a56662ba8ec848eac6075f648182872c6d3038c9475c55f171a3a7793071b694e57cb3abf034ce4b690c714eb5a984a895acd1e673196a6c8ea5a25b319e843d1625a894baa48798221f2fb4e0cc60a187a3c21f2f44a5d7ac3)
(k 7 10 0xcd364c11b3512aa9ac3c28d67a895147a622ea5e91ad9aacfc56d422bea32fa4c6db751874597b2faace4187af6784ad9c5aa8429d465a9b3559f86cb0c2b33f13747c99592b347d1a8e632d24253cc14861e4ec2b29bc9d1c518a99eb3ccb8296ce2a6b2899dda65a29eaac3c526d228c95aacfc0c744d667659c8e8d95cd542e49544d667e4c4b28f4d90899d8b4a26bf59a3cb632c5))
(br 107
(k 8 12 0x13355a1eb927281c648184aa6499aae8233466ce6324c4b11312aa5cd9e9a628c14c57a953361f350cd8caa20ab5cd06662e6431d0b5988cd0715ecc4c5b6866b15960f6cd0974589f31d4c30a2f6bf4d55ccc3696208bb3d3642c35c861acf552c699986c518608d25cc6a562b045d55f5596761899b36c25d455d9cc995330f0e65ec6b5aa84d9595da341b586b518761a5d8b4d0c34b992187670ab61977755e9751562e9bc3cb469b10f4eeea32ece6d0b11eeeabb5acc52b2d)
(k 8 14 0x4e425f559caf45884198e95b3855a8d6b2d05ad365a2f4b59f8a8af5631d083a692d0ab51d344fd6f6735b3412b35878b91a330f034f986830a6b35731d9f84b8ee27cbd5ca8c60d31aaa8e2d6b9ac69f1874bb0e9a9596b14052a353f0f628950834fb163259c5d52f08352b361ec5098a54cea385555d4ad9e4eb59a8770a398aa498931418cf4c4ce30e9fd54ba8c93c8c35c48b31a382c47d2e6ceacd5458cc64e9527e8cb34528ee638c920814d06a56689f2a42d906890a60ae9f31f0ea551857a0c60a34073b3a0d0f44b0c41861ec2bcd3433997a398d1aa5197a38a59f822d9e62c94ab165a31481ad496d1c29556c716a59d8b270fa5c8b58cac48c8a562b342ad4a103555a8cd2d4c962c863acb)))))
(br 110
(br 140
(br 150
(br 88
(br 159
(k 7 9 0x2cf7156451453b2e063642dceeb561947336afd9cc1acf8751dac22cda32d6a565692cf451964dad6062e36760d860ea6b31462a3ab89841d4d662b2459edecbcc54775053d7f2e5ac21d3653d7ecf43)
(k 8 11 0x2b33b1699ad0c4b9963ba8ca3993b398628ed50c259ed335a1a2ca1a8e4d45a68f592295f51e9303167ac860d6492d7e9264d03a39690a36aa3b5f16732b5dc8cd687970a2a2c458a354e55aa5446ad24b08a8e558343d163a355492deb3d16b240c288d781a9cc328651d8a29c776a82de6cb3c3c59e3b87a2a8c163543156e6bd246b96ec385ba8ede18db0c7559b3d1419a5b6588b618cb25d47470d7d0828f2f0f5bd0c436b0b4dbdae1370320637abea3b38d54c6a20c3b1adc5bb142df25afb5e920c52d96b7f12545b0c629965392ea3a385ce54b0aeb1d2de15375af892a9c53a8ccbcba8e495ad2c77509b2796f95b3dc4574bad8f2e5768e28ca732a27f5a9bb3cd68679))
(br 102
(k 7 9 0xa3899a1cd4a1c7415fcaaea956cb248e9b2475754d4ea28b1d287350c530fa14cd34c3612d65aca18795aece61a68b50b508b814cd163a494a2e0434aa9a2dad935128a5a545a69920aba185b43e0665a666a6acb930a9ada4b4d163ac1)
(br 81
(br 179
(k 8 12 0xd7d94831644c945649655c9aca38d9596860bd43a0c3b94e591521ddb27d24a9f96313fb1e0e9aa3963a19ad037109a952b9a6862a642a6cac9a28a7156b7a18831526c9f41cf1a28b87b2841d15b26b4095926ad928aa1d94e36118764ed664e8e58c2e503ad1af35f4540f0e61f276ba681ed34b58de55c7467f0221e1e67f3683a1d443157a151b2af5722a25d17a730eeb54c84eaa27314e63d95922ad65156b710e5ba6c172315339f43a0cd58b718d9fa0f36a7a180ea8bcdadc5456e1739b324de5361e771515956e5343268b65c38b2d146293b4d87a9f2731)
(k 7 9 0x32f4328628ac561cc36114d63847717713e97f1c5b1935c0e5e86810cbe8ebe5ae8a2beb2842d7dab97a196b087e5e875fa6cc41e5a3b784494fa3af83ea041529957e7f31cb96f0d19af1662993099b4e8e637fa3d645d67ea19432de5170e61b0861ed67d50ea2197c59f4cbd0d0383))
(k 8 13 0x534a69ac60a8ac518e654a2996c1cbd0c31c2ca8bafe5e861a1654b8d76877f197a190fb9d7e9b310ce0ea62a65ad3c8b7b58bab64b5d443f8ea325b331ca8c309961adcc264c0bab2cc68661a2c6394f03678b0d14516c264d0398d343669a1954cd34f264ed7513b84f8d7558812d71d08b4fa653611633f269b31d0c14eab609cc55a0c304cf8e86087963a6daa23a8b1655caad7b0343d9cb98304c68b2aec6262b506ba6d8ea918e356ce27dae2d49998ae44d8d74f956354ab5cb06062d6a396bb3dfc248b5a88495459240d527709910ea998b3d2a2046793e4c475205871d136d50b733e3a206d72ca62a05aaa90ea60cb72bec38e8c31ae40cd662a6daac106299773398cb3150618aa918ab5819311674fadc6298b5c662b561a64f359))))
(br 159
(br 162
(k 8 12 0xc111ca3040e9a994a48e1535158592cd2c21b2b7102a7baac42dd62c08a3d86b22dc65b05815845f4cd659639dd06eac50d5506eb311065e96b16242e0cbd5398e5bcacd8c52702606bab4e0f2f4308e11d6254546252314b5ca592a3c08ab116832c4a694dc1a865ad4364a8c0eea341820d7aa329a95ec8a1a8c2f59951eff3a396c81dd460a6995a0e9eea6b55d8e7613aa321c174b55193626c27a8cb610ea705e8fd4e43a8d079b0cd2f85374e6b338b1162bd43866ac422d9ec953aae0767)
(br 174
(k 8 12 0x544c12b38b0acb072f431822d2c1818cd6cd9caca8628c53716d9b3854a87490c1d9f626359b0330660d03358831a2c7a192f9885ed3436833c0f1741b3b672a95064a150332ca489d81f0d46274146854ed258e09fb3a3446b243351b4d26228303cb98e0da1564781d054db3a545696e2dd62a6931206c893f67a09d5b3751864c441d9e521869b5896719e4d9673ba6416fbad9e8259eb2b18185398f31659832632f25f290d911ecf4d5ead4167b1a0c5a96e7709fa6a5e9b19a48a62a36c861864962a951df4608c13e8d2b7a484f8cd53a0c4a9629b1921335998962a3818cbd1c4fb1c1633be9e4648d3a152a3c3a9d96c5)
(k 8 11 0x262b530f833355919da8951147816c8c32a2a381d9c40c6098a32d6b81ac840daa364d5cad9ea34318ea894f546621538d0589d56b710b15ab1b41131b48989d56b592ce0a7c3aa547518188190351dc55f1462c76fb3abf4128620ece16e7558947516cdd419b670cd46a570a504a0e15435a85c5876762971171308caaf52b6732a59d8b2f18a264a39d891132b581862c745070a62a35b2cdc68cbb2b8b32b6733a81d0c6895226d82d52b2979a548967336c260b16d225e51b5460ebf850d92f8c73b9033064ae14d78b50c20c4ae2cb88a3c5e15b230c4c8bd6ce1451b560767a8835d8d4319a12b9146d9cb5a862d4cdb3d44bd8c5adec6c1853996c114146b672f491672cec1aa26151cecc382adb2156875a9478db3c0eeb4d)))
(br 135
(br 162
(k 7 12 0x6a97a81d9ca68c1ba98714ea68c1bae5cc64c5591515e8a781d9ed69504296a31a891629351207314e8ba987b5d84bacc4a18b72f6d694d44a88c6b5a44538ee29cc694a759216bb3881c196b0f40ba5354b0881d9ea25516e8b54a8c264ce2752260b34b18cfba97533eb2564cb0da6a9676790f03146be97db3af6d62c749196a4dae52b1)
(br 174
(k 8 13 0x5acacacb732b2b2c0c5eace2c5ae2c58a2b37f0cb365861626ce54519637181dd6634f197488aca043cab62f6ce919785ea8c5e8c397b6428d9625ecbb995181a66634d1b25e86c97a65dfc40c97b65362de9f65f1d8e1514c962355a4a890358a35ae102cf2c49aa9a4e916819352c466a7597993221975facd8c264c92c6061a224439b453aa76585696f351169aac5b375cb82ca83a8af42c53664d47031864d89b6b89b63b66cf43045e5ccb8d750f7a9dac89d5465e15967a9a9d366eb49)
(k 8 11 0x97af6d217157f2f75022f2f0358da6b22f4b39975916718b20d232f5ed96a34312f2eb59608b14bea34929260e9e2b2c10a1a7e9ecdc093135c658cb60967605b343196819b3490d7819034ee8635f074fba9431aeb3967ace0436692314d759e9e59c6c8d0b5f8fb8e5e8775b18b389d8cbcbdfd67ac813fab5ed9ec74309da1997ba8b9d0e5f49b4cd4b396e4bd860c362cbc60b371a36430c99b8a44b38d76189f65b06ea18aa18a312f0faa3cbdc552810cdc18bd4d7222d63cb14d5d9c409325ee5ee29106ba9d9632caca2e86818cd1ab2f61b06d2286133314add4bfd6432abdd686ce7ed650d73041d957b0398d9ca1ace0cb1973bc1d0f5a59d6394cbea34d)))
(br 162
(k 7 10 0x58c98dd4334a3bae0437ae6d72d69884ba47756294360c4c64650d57753062c6ea97cb96b335af4f0c55459aacd1cb2ab22c75913ab1d064a5944a863aaccf368b117367aa50f41ba855a8c871255bf4a23aab152bd43d442650f75c08274eea308751843a0cc3106a328e6c35b3e61dced767)
(br 174
(k 8 14 0x14f29e53d4f9711b8718219f41325a23cb1c24462b26920fa4d4a8d36629d29e63b2463b66eaa332a5a94992a6a0f2c55270614f97032ab8cc4f335a7a83872becbad650cf2d7baac455971547361debe2474f03ba5c3ca6d635f6b8792836304ca9e86b792561543506be2bfbda7a74c18a7a1d5631c2c5ae97afb072e5ec3058b7f2fa15fd5a7551156c1bfd0e8f59187246d7a78d7a0841aeb7f1962ad7f57f2ec71734f916d7a1959324b50a745b5c26556386b7aad062d6bf4313260962c5a3b34a888331412bab546e6c3a669a26c2f6ca654cface6c51b1a1b7575f32666eb2165d9b469a65ebeaba18cad6466d06ab06bbdb575fa386c98ca1b4458ad4acb2ac0851e1ed785186678c14694364d945388d55ad632bbdaf89b16f594ceab28f16364cd192a30ee53ac4da0d6c1264a89a2b143dd68367)
(k 8 13 0x68b1c9ae5c4968217525556d1a6d9c558f22fec72fe6b941cbad6ea50d672ceaf9e6d359050f2eb3dd6822d415fa4e5cf268da64a1b236683751e66ab12be18eb3d0ca18d086bd3aaecf75a0857f2f432ea2c5a223703419296b18e24a6bb3b469a29e2ae879714f6b8cbaae87819ab340b1c6daec219bb582a71b6198828d7a55e368767566ca1aea1aa5aa35c63d9cca9ad1b2d1a781929954e56d73116f638d92e2a0b1ecf43ba8c385d52aab68b1c6bd7c1ab73656b3471562f461daca214628ceb6515661848e344ce957a95354d62f461dacd142d9e9a2c4af9816b817268a1c2c902a75598b61dec30d1a408ab68b1ecf41159bf9ae53569336c71360e6cd0d99cd6568a1d5773b3d0e4b51))))))
(br 150
(br 108
(br 88
(k 7 10 0x674792945e82646f39a6c3ba8d3e12356d54a39d4a545dacb8852db6822ab91a499551555a8d0c1ae71ce87322eaa13264456964b93aa7c5282e4ea6db3a2e8230ca314348ca545d7c22ceb592661b4bda3d566375)
(k 8 14 0x569335ba6c4c8755c96a35c832e3734da7c0832e4ad98d54ea9aa2c2aa7d29a5ace367ac82d73a7d0b5b136f0ab52dfc296fe816397f29b8b93e0c5eaaa192619dc52b1f3a199c886b44a64a1e24529bf2ac1ad6e63e1f234d409432ab892d79d38d9ea2147a1dd4a185169a812c65bb0e54a0c4ff64721fcabc58b1cfc2053e7731ee367a097f2ff4716e57cafe9c57e9b87638bd22c295525e97e8f750b8b978750d063b816d378750d8f6798a8c628c5cb86477f4db38b3aaa8b3886b69a811434cd54548a9388b52d745555039da89750515494540a24af8815c831767a6a045354aa944e1414b85228830834cd9c6b40e4682cd))
(br 152
(k 8 15 0xa3b24c68c8b1789b294764a8c625525455340ed22a52a1694d907531934d96545d0c4d9561d56a055e5f1a63e26cb030833f82f4515396c6bd6e53a0f0e33e7f2ae862dc77c98832ae06a35c8c3989a8b1c258d2e24d5a88399e58aa364d9c67aa21e467aa58a156b51b46a98aa917fa38c9daecea32ca5a8595c4813a8a92058a795c8b8d4cb7c8c2d54e2aceb030ea2d4c54d875619e4a9a5583591731376fa98b7d4569bf83557b69526d632436952634b54ce6569b383cdfc5b6bf6bac85bccc174ea3683a8d5459b430a553214645d7ca0d8553992820a95b72b6757e8f6906d26857e67979f933a3d66eab1)
(k 7 11 0xab1734f8449cd0355d9c626ce2d55357eb29526a99a8a1126b13ed7316d2cd05127d965d67e13f693149ab12c22de40b1d27a88cba9d27588a2ac6b2182a898ea2d9d7506d544c5b3a8c5599eb12ea516c2c2b3682c9)))
(br 129
(br 152
(k 8 12 0x2a4d928e56409b2d906b93a9e56a1465f16251d46756cdd4308a397da7dd5625a6b2c10d95a6d6294b2a7a851729996529eac9d6d2c10588cefa087a3ac6ce29eaaae4588fb6918f5bf2f593aad42d2b161e9eb384dac4a3a3b66eb3f0a59eab22f4c5a55596496b595594f5724d56218f7f564b2ad3671b14cee6dd826546c94189e963690a764a8cc7c383fa677368dd5524d42f6d22566621c9563dd58214f0bd4185f4bd1ca3b1eea2a4c7b3a8c26a79baac5b351)
(br 108
(k 8 12 0x2c49f8b3e448b28eb3cfeea28b6750c3a9161dd4558ecf75588606cf451a3750a9449738506bdd56a171bad9e8b910b3d8d3fcc840e44b9346eb5566d040d76f04fbfd7d8e17c17eab4705ed54a25ac9b5fcaf9dd02c7ba8b90dec305ee4455a24aa2654d1037518b1ece5145cd913cdd562514a6a94a1863a8c19d06abb39af9d1465ca8628e63aac2ad0ab9bad559b511234f846b2c0d13691d074731d5625c3aa7c4fad4f22bec314f4bd1c3c8af9ac7da8b1d462874759c1e56a3ab5d6359)
(k 8 11 0x125cb951a1aac605511b9699fd9c9518629c5c9ad56cd1692bf25269759fac45458e3042ad4e6be0d62ac8538b1d9d9ecd0955668a28bc966a242e52216552264ab0e2a96695f50c564e3754ad444fd5608b53d9d9eb1a0b24a1859c6b54925acb37021575914e27aab63a7f9919e5c8c716552b50b93ab06eaa48911522a4914382e4d687bdd9c122bda1d5747172548ab0a9b396ef69994355455b1b6748a9c16c5488f5f4d852a444d8226832509e976ea9535aa44c952cd55b1ea2d1)))
(br 159
(br 186
(k 8 12 0x2d4a90a32ac99a86cf54b245cad2c1156143c4d7c29d621a3c3a8f1e152a3b2da662bd28658c5459355a08a91639330d4398b2c688ab59d43ce97108ed1aa87726c1332499a46475881f543ced954610b510b8dbd06618c8d8d476706b3a95a30c6a48cd12e468a34689039166818f99288d68130a31ca25951d56821474dccc26cda5eb0c2f4a62cf5f0c799d56e2a3988a914f1b4ea8b1233b963504bd971c7d5422f3b23cbadc98aaa1debe0d135b372ec709b99d1eb2d9)
(k 8 13 0x59c31551505522d359335832917a59d5565b4462aaa2aa93d24c5d44a2840d54c5ccd6430769b8aa2326a9a0d9d462cec30a320ecea9199b3e141a35568cd65c58a112812aad123d659ad92d227b6998830787b4ca44f6d3315e9234a4c1d9c48d8231cc0d9e52c54c596315691a7c1d44ac98b45a4894d9461ac430683b38c362b34a09690b6b1cef5fc5a462ca5f59cc1a4627c39672ce59f2ab518eb3b16e22b2c559e8aa36cdac29e465bc4a59a53d7d8e11b590c765b345896594d1457d834b99a2aad1106afa5c636e2606c6b7acb672e6053114594b2cc08676cd7ecf43))
(k 8 11 0x6498218e3320cab0c7188f2a354dd42e58e2a2c751ab329028ea2c90a8a8eea9eda66231c539aec8ac652bd12e5c4b9b5d3e2dc5368e9f2deafb1d362ea7702a51b756baacb99a2266a24d4b5608d72dca91735bb46ea9b58825d069f2b2b186bae483a8aad9a2dea0e9c3c9412aefe15137971119acb89debec70bd514a88be9741d1d46d91223255659d5565945544d1a48c118a2a555a89512a3556895f2aca986d6191cc560b2e82316b3d4458ab3490cd628acd8ecf410cd18333516a218b51d7e836b2aa292a0d8cc5941b3d45462c7412cf5166d35b327)))))
(br 107
(k 7 12 0x2dcb786db19492eaf42aca4a2d7b0f2ea5d5961566d25e87d257a4c41c53eb52f65a32c4b9976b07132eba4c6a2568cb5add4ba9862b4b5306872d8eac4324bd05cd357ac396c844b8b9a6896d0c4b5435cd345cc8d560aba694f91a7d96cd)
(br 98
(k 8 13 0x53c43d87972766ab1c63858461cc69b2dbf8c3add9c27d122e5712256e4b4535433f4b81f506751061069dcfe9f8731ca4a5a6381dd073181adeea161a6a632d14d16ba1cc65a5352d28298c742f441b54efc79fae6cea30835188331d960d124606835b85869a8ea244a9069761b3450d6328731304979a89b09728c9b6ad367f2f09f578c39f8af16f578ad2f712c950432ec32b6b7468c3a0d7b4da2851ae69f1024bb0c5fcb8d866230ca308683a6af42b5615c662c99699529eb92b4579619faf49d93fca95a5ed1417fa3a8b6598cb425d4625c4ba8cee147671725ce8e4f4789540c4a9738714681d3ca48a34a9cd362638716f751733f16ba7ab74541d35ab21)
(br 101
(k 6 10 0xb1324a6ad6432d16b1d05f067d428da699d561ec2426da6a34419571d4f93f58b344c53558856aac1565f56ac63a0b9468a69b5429f0511ec5052a8daa9034fd23a188d50aad9ac7)
(br 92
(br 150
(k 7 11 0x970970d54b94d6225c4b9dd9a08f56e5cb75596709721ac5374313514db8d859a3545dd3459e9b8390a0c58cc7b384baf562095a6af498a7e0bf652d69ad590b0c205aa0a126b54a885ba0daa89a68b0b546a854b54c24a97c285aa7b9f8a90de64cee5bb54908c728af4b1989972a2a1cc44ab0e2f4d5cbd7c668832f91f47040dc52a5a85f1dc8f6acfd2ea3)
(k 8 14 0x27f2126257e7e7724226c8d106254bd5197f0e08f4592cad10a83cba5c4fc669e606484c6ab458db4b8b351612e8b12e42a8d7ab703edd67e27d214e45baad1a286c2a549ca43555e8b715f3b848d46835b8cd4bc2f506a34bcfcc68a337851a6f0e5bce44fd0628cee07725906c327ea318641d1c30d364c453eca3f41e1d2e30ca32aa98a0d6f216ad346688b40c98a0c20d9b6908330e9b63878a115eb1d5453d9a5bf1b4312faae1c9796f0b1e159b75a1942b708b66b1e7335246669232f491b5407a976aac4a1b36a231c20d0a16c6f20cee63d9c355522dc5ba16077504bb5555a185b92f032bea097112f8faaab44bb56eab12ea2ce83a18a6d542dcea1b50b7535b367f1d))
(k 6 9 0xb70504cec74aaacc68bda383ea35552d44fa156e83067d0efe638835b841b34c79ccd441a464c4b5588b52db7505941b367f1d)))))))))))
(br 107
(br 128
(br 144
(br 90
(br 97
(k 7 13 0xa51924bdd55104cdcd2e13298d2c18f774b8a3cf54a25c4967aa52de2c13f471754da9451eea972e93d25e774cdcd92167a3e2cafdcc5a59564a524d60cb4969aa4b582a104d89b4ccc426d52a564982cb0556eac986825e77b9877b3b265a2045d0ef5d4b66a27c27ee626e668dcc63ad9)
(br 153
(k 7 13 0x1ab311b2a526a4959227a6249edd6e6c9968aaa9429e9f8ecc5b2ab27a3b93d9d9b24f4770fa9eceed21ab3d09ea9531bfd4412d3ea9b06960476e351abda46ccc6aa11d98b1449463a1b694b809fc2cef133d5549dabe1f4af936fb25528c7153169bfd7f133d24a21489168bb7198b242e2c99284f92c4eeff5398b065a9b)
(k 8 13 0x4c40d9aac753da7c6c5393d3246c9422da7d361e463cb44c4f23265b7555d1c434b4cb68e4369e18477a2cbc64ab64b8bb2ab2f077adc6c1dc9fadd2d4a1ab3d13f47169b38a54fd5c354aac753da7855a7e971b21a5b50dba866d1636346c996cbee68314a354d9988a51926cb440f68564844a1d4ac73264c6e655d7fa5a7c4b68ea5898e55711aa8713196a66368317f9d86c8c996d1c15f98dff273b219762ab3121f3b36452831ee7bb64cb6366305ccf3552e24ccb68e594d91324fcb636734d8c1173639cc18ec196a9457c83478a94db259753)))
(br 106
(k 7 10 0x9ea5c5b828a854f530f60eeb14b94a0a163ccc539635360a6c132a54bcee4f542c30b9a4cb1638cd0b163cf6d228493335822ec2eee6831423987714229d2f39b1ee69308b60b0e9b191572853ba994d4f44f54b6529b3b5d83c93422cc33d6194f52ca693d1769656e779327a27b6529b3ba7d4ca694a5d8c63b9313345bd35021651ce9b2f63dcd270f)
(br 102
(k 7 11 0x2d210ab7adb245a55b64d4c5394a4fb2c64a5a978a529a52dcd06192a546cbb955b985cd2e42b1d4b2d99aac15f45a958e1b234a9a94a9494947549b2ab04fe4c6393f33c5858552a515538a3ab1b9a5e5a2ab712e3938c8605295498eb113b968a960a961e93)
(br 98
(k 8 13 0x49a94529629f049cc6e66514a619dc1ec4fb05325883cb1d4a9b0779993b0d9b2d36a65896109f58dcc99999cb88693f4bb9d4c0f2a52c6660f2a52c6e6774989b13e64d3329b4b3bdcd86970c12c65a27cc320460aea99a6c64949551b66a4d42129358a5eba28aa4cbd3b968c117212e99548a95a4b940b0c31c3b9b2634d9671dc0a6bbb3846f469b3bdcc9aa5b534187712d548ee4bd8f7312a5ccba2a69f534989adec41d9d86a5a6c3c27d06152a529f31a98429ec20c2665a6354a945488312dd1cccee12a40944aea1a969d4364999dd5263a9a5d3608307d308ee9b52aa48c8d9318a14f90d4252d29f3325b4b3ba5d86c9)
(k 8 13 0x15277a49312adb226cab304a9a9627b5f54e673196b24448c22634d5c8c7688b29f45cad34d3461e26cc32e422cc25caac54e9a508baaa67d126c5863a4ee6531941165318ea69b4bb065a30c143454d93bb0df453d3bb493351c3cb0ebf3d09ed1f1657c2be9b31ceea626cab0ba4fdf6672d061a2cee6592f28e58696c3297530b4ac27554982618c755cce5b0d156c195f0c699a986c97396d2c3065b476189b1b2ab1292ac677d0af98d3226586365575199c7592a5)))))
(br 134
(br 153
(br 150
(k 8 11 0x111584b092e55b34324b0d058e0869b5acc2a522d22970a434dd5d3f2f17764cf46e86f57cb0aad9a14118371b6a63850ab6ed86963267b7f01bd5f66b743354a9749911097a9aae4c59fafcf40a3d5c869fcd92f2f4d8cd4bc9f27a5dcdd2959ac755e5c12eab6685caae5e15f64cf4ee254b53743766a19add88aac1d65e19a1d65edda093d33622a525e4a8b55f45a9d5361e495294cd0891aa7a4bd3d889d556c963860ad4a08dd28f314da64335261bb2f4de542892f6e8d3cbd724bcaba5e9b5adc412b35505ba52ccda386399add97aad3f73)
(k 7 12 0x88b345dc31d3b7511298dfdb34b0791829b8e8a8a94ee0305369f43898aacf34b6ca22b516988852da44456a2a4b54bdd42d3572d4a53b9b29d25ea5b05363640f295988cdb4c4556c929aa794db9abe365495065e30557183110b5306ae6cd2caf956cd8e94f1834912688cbc88b3652dd))
(br 150
(br 165
(k 6 8 0x18ea56e8c755a4cb08a6304dd35b0c5d9611725dd4d061baa519aab498585069511a346c9989ba6b61d9c31e82126a526a2248364aac4c4dda0a674e1ba9aa642c2ab4185adad5561b26e373)
(k 8 13 0x17388a6c6e9820ab16f16317655c623a919388dcd122242aec77343d9c083b3911b9aa54a32512cd0a9528b9aa652ddc29712bada42cf93b9945a9cc5933d15632625edf8b6181b6aaab141c798c4996530d2e5a4a3b7556c714749b5e28ea5187af41827a44b0d92a505491347c2945b0b755767b18a094763d8c2ec9319a6ea0d4a186971452d5ba834c818745a3e4cb48a2b7436da6ce16add3186cb742262264da58f6355e9c132dd132c19a852945093b38b530a9532dda0820d4acd304a0830c83b3ad68edd88e5415758dab6ecd5321b34516a4f957478884fa6c4f87967d8eab1ba83193b5897376aac364dc6e72f))
(k 4 6 0xcd52c58c61ac75597a96b5)))
(br 104
(k 7 12 0x11d15b8d94acd2523646ca66a58ed2c2973594a4a1295de6a4457755a948eb066624a4494b410d588858da5122ad4b558dad413d88c6eb62ac4951d5489ec456b1b52b24669aa25e8ddcc2226caad9a424a5ce5ab633d8a6cbc629ab3513b6aa4b1b1ab3960c644e497cf5aa153928c7aad067bad8d51ab356093d4bcaba2325094ad66a10a55d11afd4e4a9b08192aad4b0f)
(br 99
(br 169
(k 8 13 0x9e92e4f57325c4f536c9b88af92e930dd9ea6e6606ecf53633466b64b149dfcb4863ca6d9f5643528a54f53645d0e1f2d0a96e93125ca6967334c92c6bf431361264ddfca74b9691131668d8b6ea4c9e97755d974b8c9a5a6e671d192b892d25b714b89322c49a5c4e50f528934bcf44f6be3261e9ba18d512e4461e931929693daf896b261e9b99c9417725c52c3d3743218d5334b11161aa529e536750775284456ad5295362957365a1c19b7719622e1f6752d34a63543750fb3a1c10a3ca6d4a2d50f6a82a54a9b6ecf465b34c71b)
(br 179
(br 141
(k 7 12 0x1a364cb443d4a1224484f4cb75572f0dd43cc619a9f1bc4fd2c6ac3d1632c9899a1969d12a0b6a543a25bb2d0a596b646c86f5359a530f2116dd6698d574302e4469d1baa10449bc5f1ba773c8994aa9516192a5182b54f8b504488cdea53644bc9537b7556c3)
(br 135
(k 7 12 0x6057330c28a61b74cd49ca419aab0cd559cec6514a694db494d13b45c9af773145668a56e94d374a6b54da2acb12526ca96ea17352b753250452d341b2a53ba558b634988b17364d42175b1ddcde9361cbca69ba3546aeb4a51ba06ea4f277398d14126c53748735049a959a6a852a4dbb3d9785894a9346432d4b3d92866ac639aac6e94a4ea4c14add459565f116534993049893ab1499315590e5b43)
(k 8 11 0xa192c6430c65d8c24ec79b3786aa4ee72f0938c94110f192d89aa4ee624c8b232649bb93afd0c06f55eaf1622273b980de9313e2373175669116eaaec60c09a4e6466af7318a12773116284dd49ebcde3343992a132633db755763978dd163195cc467464c4c15a9731adbac3a587305ba5b0c334c5508a56ea4c988dd398a553494b76c6ab061d2d16364cd1191aac6a5b75565f052b75264594d1933106a12a351133dcf8c94a6c6dd5590c66d261429319a4f5baab3997314a4a5baabb189eaacbfaf293a5dde872d)))
(br 154
(k 8 13 0x12d12db1824d8b2db9ac53d05096212eb8b14aab76232d1861556ea9a9302672add2aac549ddec70fb9cbc96a72ad897c3ee61ba6b1826eb069b56c4be1f7361d2c14c366969b5284dc3d821554dd2d3d6e858cb4c11574995653092dd52a3767a9bcb8366eadd09d3075e5349b1456ea4f4e12763306ef0f149ba94d52555978dd88cb6e73308726252a6c1b4a5508b1162774ba4d8a29b1943daa2968ecb44ea5a98a9b0f14d4396319608d94a42334bbfcb41853d97c3dbb43)
(k 8 13 0x1199692d14d66c972f111ba5d716adcf6c625b1156460ac46a9bb3d61d1c5345a8b56edfe5a2c6b9cb5274b2720dd65dfd1d988afd5ccb9294d2620c5bfd2ccda6c746e93d0b59ea566209755b36d2c913d9884bb36d2b196d0c889524947714b4f5932d159988d53767b115a844512b55d8d9354dd1ba27ac912e6e9de5a2e7310dd4ccf622b561858b346a879a6912262b1163774bc3c54b752627a4c622b53642e65312db4961889953d4bb3464a52334afcf622dd55ccc25586326863044b696262b0d2e86c9528979630f4744bd4a50cb68d29358cb58a1831b0b1182a114e58a5e73196a85fd114dcc43bcb44a6675913eb995d51652129475260f2a561dfe5a15d4b6ff2999d2c30e9614752b0e361571b99cf421ea52ad864b53d9982ae36c3ad92d0ab8ddf4a10996499525b4d52c3ee658519a1cbdbb49))))
(br 154
(br 74
(k 7 12 0x15117da7b65bb3316f0d9b9d8e5e25c30db2ddb0cb5250c106360aae544c188b766614352536c11820eeb5126c14c8deaa74354b765b1d0c114de5967d3dd6e69d8c10a198fb998c849dd36c50ca3ba7ad516e5cd36127670d95a98d86dd9783b8c1287752872f4db1426d625d52f5b831dcd3350d86dd9693942484b1430eae29eb988b064b0f)
(k 8 11 0x6194b4b09a2952d97ad425e58c3d4ac113113a979789b0a2a7443a9b2d97c3d4a0cb96a9449b04b5153218969dd8654c8ca5a7749a5d62c516252e521dd1952d2f26654c659dd26b1968c507797adc182968ecb1963ae8cb969dd26b187b744c4875a8a5099d2ca1cb536b560811b438cc242a562438b8a777310e58d0c5cd3649e158246446696874be9b2d62975544a89831d0a1a9f4b60ca41574da18609877f15260a1e96264556e71197850cb75a9829b32c115829358cb5ba9f))
(k 8 14 0x64a5408da5cb583450ab4a4b4cf5921f54509f6489b60d2e5aa505d236524750a254948aa4aa4d624648327a630854f8631b213e9e838d93d99aac18f5fe370f9e89fa18a7c6d062534f27e669b6488d8994aa0c99906ab1292a91d428a7a0c794aa4d6e11f6320cb991b23767b1aac09eab8d88daaee64990f4b545a1cbc4989352ac596dd065a4dba06e97532b127c49887a4e5ecb25ac33b8a294587ca52f25e1ac872c53f2d8c89dc6499b749692d58dd43b93e4a68a2537d8e8a196d2c3b93e2744ec3c94b768a1dc249429f96cbd36c5))))))
(br 134
(br 145
(br 129
(br 97
(k 6 9 0x464a582e6be979e82e6e75f12f4f99c842357f4f94f584236a2326637507526663594a85ca5c60ad642d903aa7d723652add)
(br 101
(k 5 7 0x5644d49ad5d3ed90bd539534f4102839a883a0d5d3ecd)
(br 73
(k 7 12 0x16ecd35425ca7d44c5a9e10ca7a5eeb3d0a4d7d2f2d909ba2c32d2fe2dec3290d656c659aa90a8d2dba66b044a58a5684e931486b6970c7cc6ea56eae20c6e8909d4cd4187efe9f5e8468cd15bb0a6507752b75709ab350652d31107333cdfd6ed914e2ff3d46842af42634bbf97fab977a8add06d1)
(k 8 12 0x254b51610b9a8d3e9654642bd05ccf632173751735119fb9b165d69f3d15fb9cb642d50b92d5a20d6cd0674492128b457a0f21a2793ad2d212fe5069ecd64a9c2a2bfd2e324959216a5c5724915213b9d1319add57209d0b34f98d2c3cc857a75252187a5a434f5ed45b25844666a2e6837312954821b657a4082f67b531534b90dfc173516c9418c8bd90d3d9a9f26630f6115190ccee64d59f52eb61e466d44121bacccf2484cd242a0b44668cd9ab66a373ab824219a9da33d54c6359a226434b099335b233dd4a495d9eaae4f6662c268ccd3d4c6962b72152c90868c86a6486973dc388c9614cb66ea7904f6a6576972166cb6feb7))))
(br 144
(br 108
(k 7 11 0x1952d4555753ccbc5ce8a2de92a5cb4104891f72a1dd95978629e44196ea8ad6634d15d5456a5443e89956dd6aa53ca7dd413eb555dfe631d09f4195f2be4d12d20d552e2d454932835d82fa2b47753a4a5c5fea6195514b5520f296dfc1f4fa0d2625a9f14553eea27e5a612e556bd09514fbaad58627c9986327e5a6155b24b0852d3f7f5544fd3e660fb150c98aab45cb169329)
(k 8 12 0xa7a0c4b89f7b14a4ab1c4bef657d4f2973da8a5a7713225ab95a84c83f5eaa453f466329a5349eaa2bd04d2f6ff2d54d4d06bb12f1762a25b906a652cee831192a8c7314f231cbda886b2bf8b2677396a5d5211953a5d829313d5e8bd10a35d5ea20b24f6c2c91734fae65a06552a52ab899a9683346266a5a0eff6196aa427c6a14e6327ed24cd57a9b05263568313dafaaeab65b34265aa2d453a0d7a244cc9e45854d3ed45562aebd0c62e6a563aacc11aa144995e9e526d1))
(br 150
(k 7 11 0x294511574f986c2cd19a35662b90b0d2d2f6e8b0ca59ac11526094b9881b4ee954bdba5848901ac829f31e82cd559594bd96c90cba654bac94ba884fadd51064cbd1256b069222abd14b1dcbf454a427ed759197a2b0425f97a299a5154b2c6a999ca5daeb271b085c4eb5f5242eee264d2ca5856ac34b4cd6662d9)
(k 8 13 0x13e7913e33cd5b35915156ca8d5c2ea9f6c8aba7d274f9a94f10757157bfb0460b2e82cd1416488317f536c60d6b9da4b5a8af5a33d14dba94db18c90ab49b468228357065d04bdd36c78b060d3541ab93d5045ca837b19aaba7ec77309316abd3671e24d3e0b93a99a49a7eaf4f8ccbc2a294af5a22d4b720db218f3129697b743e89754a963160304d6995be5ee69f97b65862e458552cd0cd5eb24a8b444f83adfe9e165c1d3ca7d459a978ce13b7f1accdc293158cb08cb7529f5154b6556044a7e9e58d51b0b3414f4fca59a52c4bd134109f66ca5bac109f35a7a978d198c25e71b9b1d5658c2f53e9d27a66d4506d10be132b8af6625cd4fa883baa6535574fdfe9653cb9a9f516686a5028d08d0ee81b9cd41dd6ebd97b652733))))
(br 165
(br 150
(br 185
(k 8 11 0x63cbd512a655430cee5cb1e5f211aa64a942e2990c2aba085a8c23ca64bf8c3611594cd463220c6499555533590c3611354c9655857b516cb7432b594c9415c8a91529513e4d9e5920c34a96b950ca586e2bd2d627eb25c4c33b96ba9b25b224c5aa0ca904f5a9671dd86b90caa645adc586c96acc452592342ca8bccc6e2d5439412324c5496a88f336839520623d8649977714c81acbb11a8f6c9bac30dd4f8dd63a4d7ac1)
(k 8 12 0x5c94164e1454d5a948a4b03298c86b40ed604a6c68d35b0ccdc285eb6446a4c26d2ac3c9b042acb0ad6c354ee21dc5c6d753648255216496ac32c3536acc4a4832632a78185c9ad864a54128353ab860c6432519b8cc6ea18213f536caf43658da9b25655044998729b0b74132d59085cca464b370a4cc4a51a9313535b0c64b349cac230d4708f4ccd632d5608952d42d4ca2ac41ad6e2bd0c525586c9063b0d924ccc35ab566209964d04299414a4d6c11559a8266a3559496da0e1449906505296086b17a3ba64cd64898af44cd65296cd84a8835b1cd90a793498b50bd35b1e062744d53ad961c65bb7f))
(br 140
(k 8 14 0x2d293169306921826b6cb0cb88d9a694d135608d9a6a4ec61826c9ad877f0c39e498ac227e9b51b98cd17a6a9e46a9577f098b56a260dcd2629abd1734b8b960b5587211771716e983759a8bd2a2d50d545da4c19c8c92f45eae4d11725e8f2dd9893d0d9a69832905bdc42e6e329baad62da77a6829ccaa0d6f4d16a64dd5a22d6c92f5bb31b386e93e6b484a49313883acd5ba9b068d367a5d54d9a91d2dcc929abd14d5d56ed117a4d9514fb766283b98dd2aac90516c8cd298cfe0d473060dd5c9b4d9d190cd69f03354e7929adc335122253226add0cdbbadc7b5389ad343d86b548c52f4a3313342a47998b753e830344bd539e4a6057548c126add53af49f35807921b653ebd2a24c4f2b741a4c364c926add35b0eff03)
(br 144
(k 8 11 0x30d7a81b546097a1aa29453add829b81b4440c4c6fe34559a6a0f322f420cc398a674da8881a6456c965cb0d82d9172295732a3330ea2e6c722d4a936895526224cc345984b998654666b96caac5fd398189b12ab0a73032d227c4fdcc4e56b03ada0c365062735b2c331131b0a729b81e1cf20bd61eb61dd5d529aba9a0c6cb0c56e52b0afe61c6cddc52dfc6a8b95ff0f5b9cc0d16253032062d4956ca6c6cb0d82c9)
(k 8 12 0xc1029cf2b72623ca6e06d1083136799897353c4d8a9418bb26cf33199840d0f4f9cb6404fce57b33688a7897a885a53a13b6942dd4b598ccdb2ab173999755fc5dcaadfee65fe9f336c8b989b3cb6417a4cd44c560826d3e61dccb582e4b5baa7cf34f6cc0e62dd0d92572a5d74a3688b5e85e907530a745c0c6cb0c6185dd325ea2e074f9c8a530440efb4f207412062d5b33199b246489308152ac649b457a0c3adcd4c9186b56c949156937b814c6b49853195aaa6a6b55b1c13add35854a0cb088321e9d26224b0b74585ba98e6d569f09d29261926c112f55dbb83186106dd1baab21dfd3f4f9989714e16ed1ada6c669312629b6c85350e53a9498adda2830b7418bacc4b0d6d3629c2a6b69b1315489b56b64d6584586b68b66b260729))))
(br 153
(br 110
(k 8 12 0x115364648c18e9715254796cc41b34f1b23ad7c28e6d6cdce6226d5396c4450426487114f8a9222a50d94183aa7ee6b74988eb6426441aa6c3292e62c74713351b0894d8c6b53f51a7c4556cd09bb98b930652f702455725648b9a249f24c9b0992ae5ac9a0877182a48abda4b0cb6829f0933b8c3292332934bdbc4b93650557574fe5c306fa3b8715844b897b4b053f4f948b08d9b19837349426cab09b2aee6c719a9fb6cb4969820cd4ccb6c3410b2a4ed22e6b74dd24306ba4d549ba949b997b04ba4d829fb4d3e232f)
(br 100
(k 7 12 0x1778a91525eea96c8452a2a6bd775396ecd2224f4896384bc86061734f92f2f14f5ac85b2c313a456ea5c43064231c53e429e98ebf110a4c548add4c190c0c98a5e29d319e8af9a569132a507557d5331306432d6a84a62a14996a7d8231d2f2f2ea0ea95af9493053196c85b29b12f5289f4f4bac857a4448a889b4cbc556ea96c85b24b42e48253cb529da41d4c637906a5272909b296c559aab)
(k 8 14 0x90987030ee22a44aad7a29c225aa4854a9b81b442eb21a69638ab6426d4a2ecb99114f8c9d7c9795141e2d7352a6da266818f1152a2acd033a951529d8e88b455741055ae54a0a3aa6a99889b608a9e04a515f4d8c7b9cc41ad8e8199fa9ddcbb986b9161498afa9536c14bc844ba6227ab9a5c4954b691539ecc55226d2f48583116a82a622a50bb92521c8432c455254c9f60a4c52925254a55489f45572ab668beaf53117757d4798c4445556cd2c2609693057a9485df229712f6d1834788cbc65c31dcd7a2f4b56097f98c85b32d)))
(br 151
(br 97
(k 8 12 0x24288b245c8979c88b126c190c64b1829515e1a0c58fae97c593d09e25d8f47526e72d088aae825bd4702fa66237396b94c9ac616b151758ad55922ea6588d1f573150c15ec86322acaaa9218297a3e2c1632c7a33198f774ba2a327671334526b4960dce5ad9091648b88abb0d8db217b7360841961089a3c454155d8c8c8ab888c1a496f64cb0d8e838b1328cac2525821b363063ea567b196727f274788899324c1a0dce5add)
(br 73
(k 8 11 0x6f28a8c8aba8f2dc5ab697121b3890decbaa42334d996d9c8ca820cda0cb6ce63d5f161a321adaac2728aebe3228a96aa5ba25a88b743765a2f62b1941915139505826ccb420d7a60a2a45717194b92d394dd09966c6409996a959a6ec4417b198a9470cf6796b6452a322f5418ab455763031d4b1166915689156e855cd4bd2da2aebd41b445eb0414d54b56ea3546ada583218c8d53742959a0cd55b1dbb110c8a5ca2b2265a962251ccb35642a92926688caf5bac115626c4bd1622222ab0dd256239504cb1d57719a949292670c65a6939f5eb665b73)
(br 65
(k 8 11 0xadce49cc54446d2dd16770ede116c91bbc30b391711c289f22cfaababd549c94f70c117ab5d6aeab8ac6415c630bb31dbf1e2ec1cd36772ea0efab5d62a14b6945488992d5b765b57b3832475ab8cd6590c649cc0f232d3b198a9199083762290d1d4996ead3f73111a282aa6eaf69ea0ca46a9ba32d922145a922bd68c662a584252bd32c37aef1164d5488d04335562f511a7c667212429556b5052c4576d51522c3410c64fdcc88961226836755b765b63)
(k 8 13 0x6a84b582d9132c9111968ead55a813eddb8cb56e9b04cb56323656abb0dd0754cb36220c7abcb42558e4eb35920ceacdd4a4911bac84525451ba9f2e29096988b1eaf2d6caac4e5674f976458615598c860a34dd96a7c25b67232529bd0ebbb992e1bb11232364da0a3c45194cb74516c237622d996d9c1ba8c9b62a0a3a6622dd145b08a3b7622d996dcc6c969668d13662a2e4a731cdd111a3b665b8b558ada5c35577730adb34b9b76225cd5b25add6482e75936c54b0a2228b61446e72d6caace763))))
(br 150
(br 185
(k 8 13 0x304f70c998d645d927211311b3875dd4c5a8e630c559cf0e243315675656427ac327cc7269f119498aae5642ac89f13e4c55673c3b1c4784c9eedd0b4a0e42cd4fc0c659510b99899b93b39319e9ef6b12a3064213ed92f41a9bac932663b56637519a334c109755b245695148556d9398566a254c6490b04243515eb65260d9559cc6c951505ba8317a934f9412ef21242bd0ddaca9371a9d5c5488326c43a94989312d39543abe4c57aa96a864c157655c727314ad9c0b555a1ed2254ba89fcaad66359183216c8ab0c9bc8caa5126c166840f56544d38b5ca94b69b182af26d94ad9c1369f12a995a8795cd646c85c8c8a0d6a9f8cb35bb11)
(k 8 12 0x888cf96b19669319ec0c989319e89f32c659bcc2a0f0f5319a232cd6586ea93590608cb88c66f2224608ab88888a672319b6b345de233db185d9373115564c853d09b176cbca8dd136c9b89bcbb829a4d7a14c18ac9b8a6f0e97a9e5cc99ee32c83818ba8934cc44c2a3283b18ad32703af8225196ec4557672b266921cf86305f6caaece4f83753e1ba9f37abecb22a335baab036557678a83362385465ba832a218edd8889760866acebd445b293b192130a57d8226dbb670b3c45ba9f04db644db752a12ad990b1d861215ea4cc2aaa243779ee1ea78b))
(k 8 14 0x4447d355732149535222668486069b2229f688b9242484970a931d26a588b349088aaec8ab1d26d155d042a7699c84aa7b15988a0d8cafce64a4c5551363455627d0661ea61373113741819e46c9871715d73f5f4c5418189728229eadc0cbdb4e1ea68b10330ebea0b0642c914f668586e64ab662a59d594443097f21ece175a7ae4c9acc5662304c93de4add2b29e8b9ac3630abb46c73d2ae1a293b9b366a020d3f7366cd4546b29ecc6062c6d511555996444cb39b1655d1162f22345119eb36722ff31272c329aa082fb0673031878b17a2e5b218ed5a8849b55823567aa0dce4319))))))
(br 140
(br 110
(br 129
(br 88
(br 77
(k 8 12 0x6548710f5496a48a6450e4a2a4d09b65b5f1694b58a17fac91496c95833b023d7eea50d1d9e8575323ae5452eea6cdc6622d41b6bf4351e5a2a454925a4b04969912d6eac59d8a5cc4afcb41b65a989d45c55fa1c94b88a952582152a4d6496dc58b3be184f2a28ecf462cc45aa865a4b5a3cb40fcee1aa6d4545ac95824544b55240e1d8b3bd69e41469e2d6960b5bab16766244892529e8760ced0206f6598a5103543d8205a5b1bcd08d24b62ced521bc43855f364d696c19d96d3e8f)
(k 8 14 0x5a4f2a9079358929e4dacd0c54c96d1113ce1e76c106bc393560af4205823057a50c305325e8df2e0d544af41a81fa470ec53ca5c1e59a23c3c92ea58b6760f29748c48f1f3d52d7a9f1472d84cd3d473d9875cc30e6d2d95991d3d0e09e43b365b17b5af0e1d49910e5bb9d1c5443f8b6a95669e306c8e5d7fabc8d3e0147073526359066a91ee1f4f02d4c15e9530f2588723a9eaf4b7430b610c3310e5bb992dafd1c2ea5e9533daf84894451496a92baa8d669e09d46875bfcd44e861b991b41abc8d1ecb17acb8772f4f2173a59dc5c8a5cb512bd4b83f92545523711227516a990d68109ea629ac3e9ea39450be945225acf64626a29dcc476ce6ba5af51ec3))
(br 102
(k 7 12 0x36923495521066345a9c0da48a9eb99d8a70d614e86b92d8ad3783fcb43a89b35a5807cea88b0460aa460ab5262232d07bb9cd416ee74317fab8ad564514c6a9a7c8d9624ab90995a89aa65722a4606ae6ccd4a341096a656a2c7355cc45069f)
(br 158
(k 8 11 0x4c426d3255c26d33311964ca4552c7049dfd2212299548bac528605b9da977f358ab95728d044ccc51141ae4448995ca22d511b4b4ae9e53212227491358313ca655a4d49add488cb4a0c246a88a35511a49e45ce8e2ca12299bfa2cbfa7e966b5cb0c849522650f3c8852b496896d94d253482534a2a910a5496a5c4a29ac629e462514a29998816a99a3cb6222a449a7c19d8625d0620d2620c933c89f19c9312641aa4d78f14b4fa2d22bd)
(br 165
(k 8 14 0xbd4b425d7a83282182759a86396a5ccb5aa182a7098b652e53a0cb4a4d7b81172173516a93116998a0cb4a4d7a4d03aae53e4984fb05368f11d5358a51d0fa28b293fa918f519685cb0c2ae3127f5287e04aba3e6a3034529aa28c3bd94d514bb312ca1846d1771a18531a286a9938163cb6ce0c3324ea53460c758b3113e1ab8163cb4ae8a930e622a409f9db144f9d5820ea306769f6c88430d321729f9d97a4dc0860af43055ac313a3a8939d9169f47cd6fe6b2763145ad646197b4d182304ea6198a26cc35ac7662172b0b5424d7a2b456425b0526a96ab1cb38b8a66620da9b60ad65a79)
(k 7 10 0xa9075b4a2221552c1106b90ea1d506b516a0c3c8d335d2e54798b0c4b5325c9650fcb4cec18760a4e772d54b54b29361376560881444889829b5a9722d416d3665b044b94715721d0d06b94f844da422582b505b4db1c2861822fd0e1e8b53af6ce87)))))
(br 99
(br 179
(k 8 14 0xde9f01ae6d3e9b12d34856a1db228a605b28744aac4ecd64ed2f2e609e91224d71b558a714f0f05494ed5324b6afa1e9b25e3659aaba198c13f5a558a725e3ca6c6ca5aaba19cc52d826a943173d6cbc0c13cd2ee6b1cb45cf5aa58b9e4e870f25a9f54943424174ee35297872e66be969f0f21e46bb694bc3a9d7a1520733eb35332d55a4c4b622488183814a65b4b35887d0c5ce8e13331246873d1368d85eb049996d2cf225b730b54dc3c4f83ccb6e616a9b8786ca6c44cb557ad4a65ec3)
(k 8 12 0x2a4a192e91a7c54aac84a5a7928a12661b065b4b096d1d23b1983065c6e761ae9763bf84b68ec358d23c5923b9cf45ed5761a463546ab866318a4b5aa79b982aedf2543c5a5832da1cbc918a95584296ac33c93125a91e05291864b6e66b2628d861af65a79a594b1594cd0c4c8d74128f111325e8d616abd3ca467a324265118d8c94465aab66931274a6b2288a964f282b691121f49507866318643cc324d7a7913a264bd278b993c4984f55f0cc60d2bd3cd0e5f5d035d2d860c618cd73b027d278135d2ec62644ccc496c4445676a3887a83634ec96d1f8663186126a922a5d9e91b049dfe775952d0e14e932ea8891b4caad9b81b988aa4443cc72f0aedfe623149314b408932ad224dc097f3184b556a5dfe528701a55ad925a9955b368614750e368acf49692d0cba38cb366871b55b372f35))
(br 94
(br 154
(k 7 11 0xa18a910f1eb054e930a191e7196809c436cd0e36ab0d910c8d93496ca51658c4a516c1094a2d832d49827d86c11071b35d2c245520b52475d48aa6368acf4a392da1a9e24d152de30ed25ccc3aec6c498c6306872dcbcbc48d5625d8658d2d49855c6c9a2369689f59f6ea4aacc30ee1753e93948a19cd2323a91aac27d829315691a9629e670eef652cee131a1c3c4896b4bb3b0d1eb1)
(br 174
(k 8 11 0x13e53d0c418d9a1aac4b68e5fca6887a06cb314b686932ce4f92d458b291e854983b92db2a4c09a995ab0cf2129a2cc4bfcb4d74b041b8992568b516b714c8a3cb6223124f9e4498695c5526b48cf431891c252d4f86348d432869ea23b732e92d240da6b5496a31e6b48a0d562ac50e123065a9f619671dc4198c42484ac663b98b9c272e6b020612a94189f5b9e5272f09192d1e48d3e4bd4323723559514544553f875b5261493151e15687a3c7767091e3c94d9d1e4f27a9794b9684b71e978d9dd86b1)
(k 7 10 0xfe3054f43087d8d4e9312222b294963696aac4a46ba28a2845a25aac196d2c35525548d5494f2888ab22cc193b12635a2ec72522b2348cf460aa254455973b4d3636544609852d36542d3460d43b49ada8c96120d5b4b065b2f09192d1e48d3e5452d2ce96d15155592d0d56d49896c9413d8248d1494c5586b1)))
(br 154
(k 8 12 0x32d6223e963185ba2e86514c118232ceeb10ce45adec69304bd966b558a586c93d57671b28b1365598e86023c4f3598d56cb918c52dc33556d91021acc6cb41c6ca5ac24bc9da9677498ab2c2830b7b88c1b299693b185b96b674bc4cb342e65e264cb66d8424daac114b2ac93b3ac6872d091668cd0cd6cd8c35b0c9d8cd6ca2d7232c0652665b341d4c72f6086c996ab13b379561d6468f14f2ff5791963a1ca5620eac115952efe1829325e55a963b126618c355893a59ac51e2283b3d8c55cb4eb59a22363b382c527639d88893460a226397861a3cc12c6977310e0a2949d4996089752cb958d0e5a9f)
(k 7 12 0x1ac9eb2c2cf3b35aac16d3e1936706ab9a969f4d8588b18dd9c9f5585ca1d1617235485315368719655cbcc74308f8d8b932c658c71b55c8c4d95648d2f0b760d174b3589f2dcf243a0c9294b918b9dec4972eb9d5e5e58c58d8a77116b78794b06cdfe97630c2355822529f58d0e5a93)))))
(br 108
(br 102
(br 145
(k 7 10 0x13555c9ad84242431466a29eb9a0a7c5157f3883453ebd26a2439155ca58f37f4fadd06931420d19adfce255cbf91bd198cab8d14846897b35bfa7d0655521212234973188daa484a37434fcd572ab1422852608d31cd455e6ac75592114fa0c0c5fec6153032e763ab840efe35252a1ae48da7cd53ecb)
(k 8 12 0x11649af45b57a4b6420855caf418d72ab9a8bd17251d73b6cd6d29712e25d432061ed6a5c92124289242975ea0c143c28f7355c95acb4f8b9052e6b21242892967b4fa0d6e26ab909aa7d0620cc71720eb3541b46c67b031e6aadbf8c76584fa5250cd50634452c431d66a8326b435c9b5574d1564992f13e2e483559272925e4e4e24a5077168832c83558bd15a6334527730b920d5625c41aad7a2e431b2ca3a0d3f630915e8832ce93bf841a7c0a69f36906ab5c8baaac9f65d0e6a22e4213e49cec9d883a1ca45896e11ab932c834fcd60715))
(br 138
(k 8 13 0x8340c63aac41868ad5569f0bb4693e234a6ac28333246d2409a8b21906b955af45b5a20db6d8199608f5584d693434d926d1046aae861575757e46c70e23444a72a9a8ec949c53626c50a7d9703568b927749149235262e5576714310716079499c6be4ec96dfc2ac9f29a4e457ab1023597432da5cd9d8e4a42c5276d0aba1ae5a22c649ab40b142ab53ecb2466184fb0cbaaac5ea2e86b99acbc6487929ac15a855dd448efe22cbac910332c5b6777fb8840eeab9a082e6aea7dd66ab15689da5ec39e453441cd52fc184bc0e768b195a4893bfb057b21)
(br 142
(k 8 14 0x2e681d1c13e8d24c236929b608b70b955c3c63cb663430ad2d5a2274b581898a46d113656b1d5622cab1564348c45c0c629035aa0d3e25c4bd0cbb26291aac22cbe5252e93103989a259d03109039c92338a0d7a2a49c8c310e55a7e6a131d1931306fec3639a208d619937f0c161ae6069d04f936c9818c12dd26ad182306fe24c60b0e5a9c88d25c93182c31311c53e8381af4d60c3639a33128709262a489330d8f2d0a4b065215a5aa7c314d20832e6e36f3aadc5358a13e27d277faaaf663033cd2c63a0652ed215ac70b59488f9ac0c04f4692e8f6193549af58230cbac0d470a8c3d2db398517265272af8cbaeab465ad6eb4309f2f5724d871498b397296a72bd6189a96a712e6074b989351a255d8ead14b9aaf41434ed5e6a5ace42be5e9c52665c0e46b1)
(br 150
(k 7 11 0x978c1536c64a4c92c686c70c9b9c8427d8230521a6cd44b8c14f841a7c5cd2e4fb0e42b525e43a424a511242c3262c954843a358ec51111134d06931e873117649b0430c9360ac6ce2c54d18aa680d4c541d36bb3113538a92c1a58226d260db425e6ab90c19ad265e0b0cc455d35060cf7f2967749dcc1dcb9a592f1952e69a60d1f165347729ab9b9b0e42bd)
(k 8 13 0x206a4d2c1dd7b2120655850e36b926c3a942834f8ab28660a7ece27e5e1b409a69b6973750a5d36368316d156b936a06422635d0818ace240cdb6d07b306ea40cdacb588418146128da4b44419030311b97840d3642c30b91528321e961977311b099794d1d6429f6285c91ba1cc4c102e646ab368970aba9f7d91aae920db31b3ac4a1976262432ff23558459c56925d2629a7517c1734d989b40fc5d81a5d06304609522525c4252336923a4aac4b85bdfe46424346134d46e62833584bae4559766d1392152f4958d2c24c3bab4da30ca1a46ab5c8b110991aac09a9d8486b9ca5e932f071558499b6da22c36aad7212f4d04fc0d1b0b9429534da5cc40b742c269f2341c857b35)))))
(br 132
(br 102
(br 129
(k 7 9 0x9ad2cc9060a9e8664489a5adc55e86378c1a5a7c96a4a918bd508a795fa1c94a594f91a9d1a93091ac54e50d234f9432c4a72469f50b2c9686aa2434490a2696b7a68afd0cb4a8f2d143358a853d575485cd3d332117aa10b9abd064683)
(k 8 12 0x12197915c0af4bf84bae65f571a22844954ed15e94b53cfe18d8f6304bae335ab87f31e5a24a57d8f675741354220cc168cd57b4324215558cd5219689192320da33550892a6a97058d764a08c36e3e6b230839ac557aab162183255e8a6a0ca0c8e4248c63a9c14e4604b91aa455e46b941a7c18f5518e46ab9ab2c9285a52e91ac49292d22b25a1850c565f6763973123abc74929398aac45c4a78a82d1439992af5a251d4b29ab3e5c37357a68d18ad3c3055252c87ada65cbcee0e25ed4e65cbd8f730c0a842f506d18a88d6095710653ecc2f582588bd50e644fd2d2f4301448dabaa4c653c66461cbd5d3e2db57071abdcc38d0d8f239a80bb25c5d1d4b14d1355ea5cee29b2f63dcc2e61872f579ac8e4293))
(br 106
(br 144
(k 7 11 0x2c449a4698ab41b52e4c420cee97a282a6af23157b9a9e979aaf417b4f9a829ed2bd08f4997897ed4ea2a4b91f45ce62bda886085fc77b9a0d522a4975ccc425d825c84199441ae5532fb2d342cb73a68c30b4a4c7363a0773a3860d9c2a6ce3b94d81dce972d)
(k 8 13 0x5ce5b4725a162c192d0c5ce8e18325a192529e9b2f09320e5e12653d7355d072f8a8bd24e62454c11518a841acb73a6cbc5e92731b3b441e586235825c425e5ec1a692f29697b0c30c6b3b8c6939181831d9ca5b4b0b8d3502235832f0a5e3d2e1fd76b15e809ece872c523246a5ce424e462ae36a769b2f6883469b2f0c12e6e198d81978a1b2e4d555629725e2c6d215ad1a692f919e58f49132535a23049713125d16835e825cc77118241af426d1a26c5eaed064f08d5488ae0441cc4c15e891a3483689ae5e039aec9b60a340c135d8c4ed0d16970a93b8d1262a9b3a0d0e063e5ebd2e6a1b1d269758cd45b8c12dc57e861834396d9d0e1377f117354b4534c19aa5a8712353672969e69624a5452524b97269394b5253ca5c1b43aa3d2e55d693ca6d6303))
(k 8 13 0x12d2633d19646a7b2f11548d5a24a50e2aad9692f5e85ecc422e8715b3b1c8e945968629375f09a7558c0c988bfb064a52c98cf49ed15255e854b0c52e5a9ecc4cac8d8b211561572f6482ae9335097aad2681dc56226a55e962872524b3958c8e3a26b231562c4abcbe4621d83251562aca4cd5625c59315568832351d14221cc1468c18eadc0a70f72528d7c8749ac445536c9628242759ed9420d4e13a20d43b2cbd3d55c9427d062ba85b29431777f628a6a0c4868ea597c29f0fa589ea16d3439acc455d433322055db289d559772f92846a14910d64eaac20e96a7aee6b2303aa4e6a52d2f46b0422e861e4ab5884d4fa2ac2ba0d274729a20cab9ad0e7a24c36aac214911166db483d0abc1a2eae8397c557ad1)))
(br 106
(br 138
(br 129
(k 7 11 0x46c1e642242a15a972970bd304b94ba2c1472049abd5082f58b1e642a117ab14b97f17b570a1c5a1f3b1062c61f435ba4c0a251ee23ca867a57c568c5c95434f1734790b0c2b443a3646cea4ead5a218a5b13ab56089d8a23ccf418aafc95499dc844ecb3d0e4a2dcc1a4a1d421c40da719dc943ba3ca380fd7c5b9db45629b)
(k 8 11 0x53a2c2bb04458c32f2930aa5a9370247a84b11420f2a19e8caaed6349061a84b93c8618f4bfb0461ae69a29c1e4b09d542c303e9e5621823cdec7750a4d7a30ca7850cbd078345c8426d6a5389b09d1866b4dab4a186345a9d92588c310e66a4c21d166188734240af52648421e868bcb87310e8b17ac310e19ba12057a93c093542c716e20c4d67a43d0d4e29c3c906105315ea75760f69eacf4725e0eeb5b9a0c41a926553b322a4dcd5fb3d0d36274638c74e982a116e1dd674d9e526d1))
(k 7 12 0x93b19872d2734925a1734ed532dac81373b38cb5630317a5483365ea90a37115225a93d997353f32bd9a8b181818eb10c219b91c3b46a9b9cd45494f26d6303b4a5c4998646d396891b17b459acc409330d5229d7b2d63939a48a7cbc24ec60a735a2c73c1a1c58af45cd273b9a89a8b996d1c5a65a2049792cee06c1))
(k 6 8 0x4ed3907b4e67a2ac0eb63559ed9b1b0a7d745767b1b136a3a7b035acc466897cd63687866af606c1)))))
(br 146
(br 114
(k 8 11 0x7b0b12e6529720626d3e6189d902cd09b60a343362ab1508889155cd8c4bb0d5741143b49438a830f26979088aac4a988cb42073b4d837a6d3e156bd1515e96313f3355ae42b456a7d26c113615a9f15a3bb34bd49ac652dd1762be976189f5598213ec35dc278978198f09f99d244186b0ee9361c0eff630a4b0cee18b56af42c4a63465308f8b4bb0e075f18613ec32ac126531826b4fdfd4356d5e522c608da4b04b1aba7da323)
(br 132
(br 110
(k 8 12 0xc109387a46b72b29ec74afab224e5ed52be8782b6bf436594710f56d0d2656d831658da8f6304fd95235d25a4babe25c50a9e1e57d9624511091c4a1ca8942285227949d4e7a2049118d292b6cb9ac48d3e1ad564f09354824a7d227924661813e91619372e2f66b13c2ad222da0cc648ca710693106c33cd265ebd28651d433c8a3a86919e8c96682752661ca49ed0e5e28687147b1cf41566be1ab691a872fa49711aa871920a1a1a2c6255250a4d7b3d24664b36a60c3afd1c126c366cde09d49d8c4db0e1f2f0b60ad37a2c5a54221d7a21d9793af8312bd50cf42f516ad12d64a6e1f43b3b1c5157a668244a1beaf67a9193d192cd10e9ea5c59d0e66e6cac9922b53d5ed7e8703)
(br 100
(k 8 13 0x971836312a479313cd0c539233053ecb2462d3232f93d4baac55c56e7b0f4b848cc6c14f5975324658d2319faf877b8d0e5a51e220c74313da1a46ab5e8af831d7d374314750d82c3b3863053a5d7a79077b8abe9ba9b1c4be62016d7a8397da450d4f5f8a8b14c4a1c553612397af42465f5ed7556d1055ebe96d1d8622c4bcf42f6631b22217198a6e5b47a9c845ea8a15b90d1490cc6aa2c44e87f2bf594a92958ce48e877ac8adca563459188ad5426d6266da41a2b14d81bd629b60858a6c2c5379f4bd7e8703)
(br 145
(k 8 11 0x56aa440cc2a89222af4f60a540ad30a5d26b105891a933143ba0d7a2f74d2f6c71264b906bda485a6934d1261acc34b906bd9acbc568bd469762844e95b4904fe3d3abd5580d78f5e93eabc18ab95a57dab39177cf89fab8ad55d0ca7841a9e5c577a1d5d2655cd6b213550858dab4d2f51a930aed255a0d6c793e9d0672f8da915eaae5ed109f9a8a72f42f4815c82e69f3550a7d960b4d3ebb2f068a36ba584d11a2bda9ce413ed11a2c7ae997191cba9ebd1931ceaed1a9d0c56d630b663ddc4690610251a18629069fadd5da22855304fd5d7a8da7cd52618f5729e9ca86bd0652c57a18e8d272a1af5a35d142878285629fab8a15689d15b509ccabc748368cd556cd)
(k 7 12 0xb1d34a9a2a56d1c588973057b431820c34db1c2e29ba9e5d2f19a5265f434bb5415263ac44f52950865079a9a852e60af52615b36d3450d8e9755860e9f1114d49841d3e22a9025ceea9a194d16256d0e5a88b1c24c56b0e5e14588d4e9f210b14b8972c625e58a5e86933b897568a9c84335214ba4cbba7af5aa17a156bd36cc42f4534e6a62dc9ba1b05a30f))))
(br 110
(br 136
(k 8 12 0x5d458b0460aff6909ea52939d929192914c65ea48b13244985ccf68f539687731e30ecf3d09aaa69326ab3b0d6259cb54567b4f87929032dd4f3530a7c3ef6c30b9baaac4555d5a69f2f13ea9cf666bd2526186484f27b872aecf6312e2e4939dd4e5a027cf6c767878a50c9b0aac1e53658cd73d0a5498b8a6e1e525578b026ea72d9e896aad9b9799b1c10e58dee622c421d634912e61ae67a26ca7a7ccb90fa7b0c3c9514889f1ac9730d733d0a549b34182814d8c93a9692e57ab19980abdfe7a4bae4d69f122b4a9c182b1ac858b04d21633d15f25d834f3ca4c1825b58860955c1d3d2e294368a7b0502b1afa6e7703)
(k 8 12 0x1595244daa5630309ed4545a4b248182b49ba1c3ca1c6d8210399da460952a7d46b22d303053ed2872f606c116749a369985ea4c9b81aa5633102c6871ba4ca41e5715899228a12e77978c3a4eceb1948c1091b8cf4b88c31fd1b3044f94ac69227cc32ce2e52997b0448d33a49679799ac9638a79362e59a9f30aa4ac4538afa767958829cc68b2c682c902e34f53b26b250ca7a920bdab7cb87d3ee35903ca5e9e0c9b49e5373b58cc60715))
(br 136
(k 8 13 0x1e490866c8431ee32f1173bb482a68198e768b133a892160a6ebec91672be9dc0c25c99d7d83214d824397596a73308f3bb0899933a9a5c81c567b2d167a28296cec72c7359e881aa2a9d8418f7752a2b3d999530296cf8315dbbd4e7b211921075999a7a4f58703182304975c460af6ee98860a1cbd5ccd69f0f1638aa06294ab16b5315619b6927b49b1c545296b03a08b51751636952ccc2ba6717a9ea2d4b2126258d691635f528b1a675f9e842a2d7b156493d11507552a2aab41d8cb3a6a4f418241d9c46a719a2d2635293d8aaaec60a790936a5306a62f45ea0c2d562316631528752a6e074f05eeb26dba833ad563528baac74917b0b14dc0eeb4f8a85398d5314a9b60cce1ed1)
(k 7 9 0x40c588b163cc44f4b1818122839ed25a3231625657209ca4d62c798943173514e5a22844e6f645b0c9c8306bf3961c0c59d5ba6cbe430f18615ac345857e669b142c36393d2750f57c61e764cebe9b6882944e53ad1afac4cd12e9982b5375f9dc8606c9)))))
(br 152
(br 132
(br 110
(br 129
(k 6 10 0x222992239553432a9e4f95abd0a78885edce362ea29ea72096c8343d9c2e6222a661d73b385487921d4e830a7b9b2e9f1b5ecf4a08992ab71648a717721d4e8b30d7a09f61dfc49d3e474b)
(k 8 14 0x992963153691b549792f9194b179a5e8cb892da6d0c65e8b2356a9e18c7752c8d9692d677a2cbc29d260f263568c33bd9ee62a2adc8d4f0adcad0ca794d09f32d9456a5687671525969e23685a1cf415ac38da522ac9358455d3e474b143538b9a866355831a546b031a9d3260db41953d1dd52830794f8eeb749848aaca1a7d872fae91b52c5154b054a0ee6cb8dcf6a6bd28e2b6862b72317abfd0eba018a4ee7472e6237951861f4308ae4d0f5ce8687b38a0d0c46d5f2cb0fa1d9c50e37539e91b51461a465ad6fa18e198c32c935e9e56bb9d746184993743136c38789ea9b0f1690e75dc99472374dbdeb56bb9d9e5ec7))
(br 106
(k 7 11 0x1212a74b50c25a951b726c85521529563835cbc4b5355eac49692d162bd6283baa6bd56c8526242bb25ea59dc0e229c5ea5aa91eaee435341c8c918d1b9856c858615b5489556d6293638c717a908adaf4ee2c5432b72f63a4c12abd2df35a1a2d2e06544cbc95344b38b3d0c536cf73978b3af697350a78efa3918a7aec53d5253d9c77b9c85070f242576222ce9528ea5c865ac9)
(k 8 14 0x2ce2bf2390d34ba87348d7163ac45689714455ab64648ca799453ccaad878b115775b4851e42b92436512e52490a0d13450ca297214b861d9e1e2a6a197fa5dc42e6bfd7e42a5d36469596af42644997541af64614fa5aea5d52f4b943231695ec3e6a052d3323418934baf65ac509aaad5a52459d7b4396c5487943167418aba1c3c2974955850d3490ad28541c8e6a2c4bd50c2150616741a46bd1629b87cd58a8ab4491a0628a5d1452c4ba52ceb715f64217256c84247715688b3ba545590643cc732d5da18a5a2ea73d5e92f17ab2b2aa9c849495348d114a9714a56218d5590c0c819532e7471366aec2c4d2e432d2a6145a2296b9d7c96d4c53d47b992da9d96433d6292f10b43039dce5e2568650ecec71062bf67a1b4428f712872958c0e2ac9)))
(br 136
(br 110
(br 129
(k 8 12 0x14d065b9d1d3b16b4f1925a9b44c8a78cabd6ca1c538d95292d1c8da4b5422bab514ea78cabd43d9c10f21a6c4d9fd6a29ab54a84db042e72da3a1ca7a7605a9062b4f276286e69ba39e53f5928ea78acd3d474d843d3649d3c49a5b4704a9270fa792da3e550e2d53516a60d7426e8f2d4c9470adc3d274f5e825d834f25a4b59212fbb53d829b9dac443eb253d592e62a2f42d732992a7332cf3b187a985c6a787bface5c4665338d132c7b9d1e5b3d)
(k 8 14 0x52d3ee775574ad8c1ae83395b61dd5b31b01226958dd458b6460a7ee7152929ea76182932bac3a789790604ab053ed9276a49e527731629e949a395d97b0e2a03f96b3da3d4e5a53ca714f4bef604f4fb3aaca7a5e8329225d614f6b65769ec312d65d4e3629ea4dc4053a7c56ba526eab12a73d99af44f549b9a761837330c10e6cdd4c1b9cec24c5599cc1b9cbe2a0d3730b9e1e7b5317359c5ce7b87a9cee5a0264f229cb67b538d8d95cd41137490c1cb8f3590795dc1926bafe5c26d324b5937faecf666c7))
(k 8 12 0x15d2e6bfa76b3cb496895aea3aa53142d44ecbad3e1e6d8a853eaa5650e58ad63b0311da0973095b9dd481ced2f87cd429f1587a5a43cb921e969355d94f4d6e295ba855c6c4ed572d156c929f0fb38c33250f97af440eea56c4f69e4f65e831399ed4c5b8a54dc0e36031ee699a562aab13d476362ff1d998ad9e4d9474c2cf62ab5a09390bac6d6a9cc7425f1b4184a95775998b181c55922ea4dd3c2bb3d9787759e9e831165d53d0b5bac755b4d89b2bb3d9dc0c574bd4a82d52b4f1b5a7d663a31d5d29f039ecce1ed10d12f63627a45986c709edce3645b45921398da245a512a91734ed33aeb1c41a66d129e5553b0c154d3ee735878b38b59ed4c2d65b6e6bfcf666b389b25c1c53649a845099295126b1a9b1e5ad5))
(br 138
(br 110
(br 129
(k 7 11 0x13d3acd45cc749e93db8b0c2b495b389f29e8512d45ab67abd00ceeb4f26d4e1dd2ac926632d3e30c9b3685cd974717250c2d8db4765e550e1612b7755ae1f4f1614d84b6e6776182eb59a7b0ceb331595af0e4b6e747b891b187a39e45c91ec3087d3db2935e861e9f751b2bd09743e9ec113e62975102c1102c93ca6e76b1)
(k 8 12 0x4a42cb43b38c324e5ed90ad9eb248dae23c8c114f49987716c8c359e52b102e4d943dcece13b8dab4619a4186c1356e64f2876714753ca7ccee37558d24ac897af5b24cc61cbc9ea55920eec912b59a48c109b60a4c5ad2a5fc611565eb64b943d0ecec702f56297d3ef64bc9ea5f1bad9752ea9513bbfd644f89da3eb20d20d2934fe044ec9d9a6ea8da3e92b1161ac8ad17a9513e24d7ab1ba99717a6397b644bd86b9b985e8adbaa376717b2f05edd4c295087ad2b7a2d0eb905edcc5ec3ece2f65e1852ac127612965957675e9290bd499579f4fac68735))
(k 8 13 0xb112f2773d4db449dc841173b2c5a25d445b0c4eeeb3390d7c24d6259cc90a149ac58f2d0b99a92f3241c526b1638bd2dc2ecbc872eda25cc1265edd6e74f1594e5433b90c3c2b4f217aacc0e361a2b505cc0cd15ac742553e25ea530e1be36b15084a962c70b16386898eb11ae540f245d0da2b955ab682162045ab4bdba9dd2ac709b5a8774a96958c0c4cefe5d4c304dceeeb33afc85922eac9332c3aeaa530e0eea5ba8a7e1c1dd4b752ed74296069982aece8714ab1a1c74485262ac2c5362837555b44558ab43962c7a18ab2eac79994f05ca1d63430b1baa433b81ab43c99205a4d28755d0ece305670712aa55558ad3cdd5625cc49c0c15a51554c9bad3e42554aed0e5ebd878b3963431624cee34912a9d83bac68656424d433b94356ac69251c24d6208b52d052b43b3b1e5ad9))
(br 129
(k 8 13 0xc31871b13e1e5877516f8d91b1e6eab114eac818a796257b6113e3146b61dce965243c8da95296bd64830a542f57799a1e294fe79079b9b2eb558cb41253e2f49f4584d951315074b1514ae54bd6480f29962a6c4797a4cb2d62a9099308a72b43272a3086fa9a56ce18a9b5c4bfd36b21734f0299d51e26e34264a6a04bd17a75256ea29e8f9ad44c5a588727cb4a3c2651ec314f8788f4a98a930b49e56a314b5255329b58b040a3512a613773a1c6d4a09fb8ad487ac82de8b4f926b3ab4618a95bd3f731494ca9a0771d536b509b2b4ea9fb88c316baa971bad3cad5e9e4a794a29e8324d7a87a5830c9b8d83ca6d82b511ba5cd432e6a4389926a19d35369d72a0c14dd2c30ccb5a84d9b4eb4fb88c35edd562d9)
(k 8 11 0xd90ee27cd6d1cb696c30d9a5856936c110ed9878d95fc21d16b996d0c4d8d932e365c41277f4dd2cbfa9657d4bb3a1c64a565a544c1296304a965c6c4995f20ece27c5873209fb9dfdb293a5cb57b53296608b10ad3cd2cc15e96748d432a2ca98b4b548156876c98e54d4354d9c568aab657a48d534b8d850f2e52d4354a6c54d43b7a96ad1aa36477b3a960cba1c6d5913f4b54dce5b492ea48cbdaeb73a8847b040c358af5b375a5852d83810a5af5b375a1854569b38a99ed4c608c15e891ab5736cd2e3735)))))
(br 136
(br 129
(k 8 13 0x2c461973a3a7611a48a5daab9159a7abe09f61ae6eb330b5456ea0f2b1a881e509b9d5e8e2e430d7375546671d0a516a9baf887b0eafe246bbf844b1cb5b389b035ac537732bea9af220d737f99858972215320bd4c973733fe344d8c3dad634195f04f933c3a9a0efeb385c6b2a9e044ce36e6b51635af2e57efe26c5e932c3b9b1e8f2d16ab3a8ea7aa22d45ad6cc39ab479a89b9d826d6a638b9b3d4c16a83c3afeb3d1e5b1b)
(k 8 12 0x1421568f58c548e8632959a992a25ccb985aaac515f6c699ae62a9f0d7dd636306b9cbe12474b9cce2a173bac6c43d514cad44794258d734886b1d4459b4d55cc566a2b70f0abb9c6c30e5e99844a4636b503590b7397c24c0a122acd513e9348c5487a8e21f634cd920f2a5084a5512310f24296a414c82f2792ae056d58cb6ba08329c5ae15971b19f8495f14f0f20c41d9d162d5972da9af48a973196498baaaf162aecf63316b8ae65cd2f53968c3855dcec654c58ee6a9a65272d9d84b5561276387d9c66856532b5aea2a58d491575d8495714a27d8c2128908927909d0905335d96dce5e2768b065a64915392d44aac658d54d8d5087a2d7b2d29d4c454d52cf2da3b0e36177226e6970dda95324552d50a4c32464c5464cb54e2255921e995aa6c12a29d9a990cdc2844a165ac9ae915a4aae66c7))
(k 8 13 0x48ca896951506546471b54d242ae862b442a46ba15b3322c31b0cb3aaebaaac45b0a96af6931529272ca45e82fac35ce92bd186c78d8c4a92a8af45ea92325512c2a8eb6cec787864a84a1abb419695550443e5e51686a125f5d396523950317a59e962f4a9acf4b4ca4c2af73a38b3a4d03a5aa42bf57a994b57e07431553969654e86054dad5f4cd9ca195353ba8bd17a2f4c73953367c48bd0a75e9cb6714346d7b532c2515334928d4430b57429ca55cb930e06207472ce81d0d8e16e62d5ce52ae5cc0c40e86c7308c304fc0d722ad535728d063b09)))))))
(br 101
(br 128
(br 104
(br 110
(br 147
(k 8 12 0x19e82ab14e111b3aad0f592ce5aac4558b3a9c559aeab3d0ad4f8d78863993d8dd9d568321e1624b5390e27ac74fc274d65883596a673042b44eba8d988a750f67558678e6af9494d4566cf3d87a9c2d6ce1227535973333671554d6ce6b978811fca0a3a91155b3a359aab31852ad44bf1617c9ee2c9e08e6b0cecd31a4f6d25a93ece0bebaa7a17e5f8b16a6c8ccb6682556d3679faad076330e4d6e626a39907674389f668b50cdaa94d6353)
(k 8 13 0x2cf1d27655567a1ca42385d569558b541d8c537164d687199783ad0c5a9b3672c45a85aaae860b5c1d9c2337566a1343af90933429712b5aacf63a0a1d7d8ea514a49ad416566a7aa563c24cda822d6bf5d02959a2c6cdb2d0ebe15652ad5076994cfc9e95d58853a77639488313e35e21a7d8e2954f4397c3c31e8627f295380fa9363ca556554498933b8b553ca562425550ab2259a55522a5152b5163879555a4a7286c755ca459e8e59c09eceab0a531c3d4f3b9e82d33db3aac83063aac9ee66ce111b3d5459d4b4db9a4e5f1b))
(br 90
(k 8 14 0x16309e63ad28ea243d83363a59e1b63a088310e89097c461a0b9bacf5218e9b6ab3f0a1cfd219aa3a0faa1cd61ec12a690a1e0da2731baf8f657c9492da51209ca36b3554d411359aa9751ee331d9fac4909119392124293a1c08936a9c8f39ac64a2cf270b1c9d0657d549fc649da860e6a1dd48348c3e6a4649a846ab4a79fa1c479272873faeac429ea7218eb3c86a4a4351d9f93d93866c94a1cf6364a4d919aab1724bccd6cdcca0a7a868833666b6326a5899b5319a2c494b36cf1b23a4bc41a1d726ccfc436c6135b1cbd0e13b355890d66ce43651bc18686cb87a9935b9c86aa0cd106a92e44f6eb29b3c9411f75b1a864bd2141cd61ea508397a4e2b64246ccf2cea8cfc67873938cb892739fac49fc863a484908b9b4a241cd6290b3c29c87a368fb3a5e237695897d4353d90a964ac9)
(k 8 11 0x435294944d64b4323a16786ca459e6b1db1cfc4feaa528cd4f63a3364b1b167528ccc767e103691679fc749fb36c619a2c325b4a94cfb9c9c929822aaa1aae7e26b3f18267c944d67e183094e64b43568c10b19ad269fac4183435382d2a79f9d6aa242484db4d286c192aad9b1909ea125b2ab21528cf27455d5258a42a58e82967aa908354cfca39539fc861ac928606b9ed9cb3d0d9e4bcb1141a88c9848ab50c8313e5e58d9c18ee7215288912950c47b3a940c7434f825248dd483b3d8c5054b4355c959b0f)))
(br 99
(br 85
(br 110
(k 8 13 0xb3cb4b397f57d679e84b7376797c9c948cd4a52db397f26b6704faa92db3cf64e27e93d6c3064e2644796d9e5e05f4491d489ac2ce7b10294cfc9ec9d3a27ea0a7b2748b345393f27ea7c58d926a226226d1614f522449043e873b6b0e1ec8927a66cf2f31d8c13db3d8e52167b1cb68e284cd21c25261b3d8e7e0379fa9c8d8aac4488c6cc36723653852c6ecf7397a4c584969cece2951d2320c28156ca59a18494da65e4b4474b4ca6cf1b0ea4c852a2499b68994e88ed7c66c64d33f9ed0cb39194f4b7d9c594beb3d8e8e1354edfc55431d053b670446ba75294be1cc48961409ac2949e8dd224497c87bf8219ac489125f21ecf639384c889aa9d4aab0649d1db1a944748e9af1662c44d572625e9fc189d2da4e986c7679f82649d8ccfc294cd178c1a24be58c5d692aee7efe224b2d853db3cb686a3)
(k 8 12 0x1260c68951c7425b6751a424da942641bd1228d0ea59688ca5aa38eab4175b3d8d43929432b44d686b58c84bd4728e43d5a3609f672434714e61ecf2f39dcc4987358831e2c1ccf76797d8c97afe296d34396b0412db3d8d2f10fb39b69a2ce912ce59d2263163a08a78c9b44670625a6525a75b188121c43c66865f9f857d26a111daaab64b6873f05065f732983ca52a19e8549c4398d949a84ca1032910a43b655b67033aa65a30b2d2c73fa0c354acd))
(br 82
(br 110
(k 8 13 0x1dcad61c166362375f5ce86b1d143291b3b8772256a930a9d165a16cb19be7e2e65b939ccaa8935089b06a934d6861275b26b873c89aad50f3d0ee292795399b4380373cd9e1e63063b3a1ec6222a699b94d9c27a371e4c4a364fb3c3c8783a9dc96a37670cc161b1cd5330fca813d85b3c3e9b734986bcdf291830634f9274db3a6b0fa1cbc22573614b286863086cbcc7434f881164a18c550ece206a68698c0df679786f9f9cd0e1122527762aa4252a996c3526cd0876293fc38c38ccb5ec3d9e5e2b5afa1cb4a2a5e0d736c3cfcde4bc4b6873524e29b4349e8a0b198c164f14358c166f28ab183310c6298f067797d9e1ea3)
(k 8 13 0x194ada296250c84dce5ec5093a050e3982b929338a614c86994675f1bd26cd30618b1ba68bba9b1bb988da1ebe112cd26c0c115dccb62c4d93043295ac5b38609b213dcc4f6e72750efe87398d7d34b3a860ae33ddee627e670fd7c669821958a6f49cb42d25c94ee65cc49c853608e9102535531c84b6892521dc533c89294c1cd432144a1c37854d0d0d0f2a10a93b86514d42331123b9bebe9366ad41e53650c26d5b2d05398c932c6ce90c95820ba58a4c4994625aa3a182454614db99358549d9e5e6f1461dd269085197349d9d219696314db9cbc24ee74725f439a9e58a0225434db9a4ca30c618d3e20547081a6d0d46534350ca3b8f2c525a2242da6a52a149d9d9b0f))
(k 8 11 0xcd01b4c197b141b69acdb38c10a749b34f30f0cda0973484cd49a849fae64fd273186f64c3c912265525b252b99694f4de21f3d5690e860ea8912934aa45494353c3d26204378fa9908137ab546dd10f568224e6a7093cb512935a9432fea10399ed4e25a6f49ad449afa3ac3c1cd4214d3e16a6f43d26126b5097ca5270f3dd6caa86d10e49d7d4229c3d8892847bafa4d6b3f66896b04aea5b3f15a24cad3c89360c3c06285518ad4392d3692d10e21d46ad98a84398509cd0e2b607bafcff2e7708706d3c9de6260dcc2bf3f3d9831949ad58ab1)))
(br 134
(br 150
(br 161
(k 7 12 0x204e7839faac66d7c2d84bcdb3f5593f064e6e7f2f334ef7713d58d56a98595579f0cd28d57934fd1c3753fcd8a5668679459fb267b5714a3050e13252b746c90e21d06ab0a5338529b2a4b756943dccca2942768a5a93114a156434e99c82c99e9311564f8a56699c27556a72624d67e875692f36452ad44f83ce4ebe9796127e6f097a0e7f9b51b24ef67)
(br 159
(k 7 10 0x53e1ccd88741e8c1bcab4392f05a9934537e6cee0c99ec4488aca9e93556a1cd582b68b9b519dd078312fc18519dc192a33b93f3660c3250207764cbf0a21ec39b4183727a670cd8895a10e83b0a0497947888ad5866aa09b557630ca9798a152a56685a946811b4c9aa69f16728f2657f065853db1aae2208397a049ea4e33502ab1261576721d469f948afc85632c611e5e831532d90653a8d938b)
(k 8 13 0x15594a8acd0548f35f2e67727d933d2221b3853766a106655ba1b24cd470b35b19111ba1b36130e8167cd6a64459a1baa2d84c2e6c19e8127d0e3ba0cb1aad4616a548b5d166251454e35770abb99e4a352b267b67222326ab2e6c990852b267a4853d29573a995f27aab29c528b1ae6ab2e6a53295a8114a21ee619331192a5568bbe4c55a967a6db398706f21d47530376fea3c38dd554a355e2cb38834384ed9f27734fd1ca4a8e30d3e6ad63192326d251c93608776adba9fb98bcd145aa8b270812d5064a58a2d5936918a2524c9dd938528a2e67328ec33298556b04b9a8a2950e2c7472822968b610ab43dccca14541d8c28b5751862992a314a83b1e6c28a8352449a654b733bb76cf2f)))
(k 8 12 0x1271934dcfc908909964ecf09ca7b2952b342c7675a8a1a5297a948e855d8e533f66d040a755d8caae0e5e2beb4cf63a27b5f039d0ca35395b0a55496b673bda652262d92d430d522a4b5169549755ad8cf33d2b69f8559cc4fd076313a55855dcc9ec3b4cbc5a8ab27b679f833d1b87057c5a0cb0aaed2a3938cf1333f2a667a7eb512fb99862668ea50b52967a97860ad452aae8e60c67d4e7f690b2d6caca6260dce8a14ac39e967167c998c31acf73a396732650d4e7f5f90b2460d6397851cc63a5743356b5f1434d8b3aa4cdb0897ab7633bda6524a57f13597d6ca2d9c30eb666d5fb3b2e77146ada6c30d4a5495330c5391c5295283c384fd4793122334da294822936932d8d56afd840ca73558abac82ae3b45668872644f86d2f90eab97dce4edd))
(br 84
(br 144
(k 8 11 0x6698b4d16a132ad1864cd358b35023d26a5928679333526a67d743ca363053220c7952d358a51449ac49eca446cc146846d06c552d359b0f0a5a68939d8939f8b5106cd29a5ab14ee4ec586ff5317959d9a4fc8cacf3b629deae54cb3dcd1b031d7d0f2ad279317352aa65fd3e57a3858b14cd53cb49e83eacf3d2c32db29311468f0c67dbe8a29dc20e4e30c83b39f446ebe419468f0aba3cc63a1ad3113133ece4c567228a342cb42a6636099f25568b2847cf6faa5056d9e624c485b4c743173d4793db383bd9c3e95a4dd1e632d5a8a78a9d3ee3312b44251b2e85d19f6556d149f8cfc38296cf45afc749fb0e51aae13731a38a72b49da7e77b3cb58ac9)
(br 159
(k 8 14 0x59d57630be55850444a7a4fb1aaecea3051d8c8f2a69f418b3a8c374be59cb5146dd47d8d563711e2368ca4eb63342ad5fb1cf55b938a0852b36c212d4192d59526cd328b1b7466cb67aab0c99e8ab12dc4ac52625b6119a6e8a2b263b3da1d7ece671460c9d0d052d0cd969578c82524f6ea5b6750d260c9abcb43246dabc644752d648586524f6ed9d479b37819ac594963a0b7458ccda8ecf2d23208166b15ba9f13d3c818a3ab079b9683acb43fbbd0c1d65a23a1fd04183a2b14de5154b2dcdd9d46c94181272d6291d9e893668c923b3d0a549b36af431920adad7139349d9ebe7706482f66d9ec50b1c3b75461670fa4ebea7)
(br 154
(k 7 11 0x11914b2d15b4c56b2f10f52861ab65ec119e5a92f8c8cf2945aac4a6cbe5a1dca70a53bd9c33eba59e5ab12626083295c28f064b69a7752cbe1ec52cea3a864ed4358a5e1dca759c1dd32b387751ac494aa33d12d52825b733ba4c96a8d322643ba94c72f8793d0ab58e5e8330e5588343c9e8caabb3a8e4edd)
(k 8 12 0x12f28d934525a60896a9433d4ab1046ed27d52cf5931d24e978a723caed9e7a05d4789398cd78b2cb670c9b9926a1cbc5589397d92a34285592658cd7672532f23a2c693a5a5f64a8c4a4329dcaf8994a61ea74992d15546b1a2841cbc4b65e49c77a2a8c08f51d8e4eab2c233d2d514bab152b74969271ba49e5b9b2529387796c3ece49c528a2a95932dba91b49c575922cf296ed14939bb1d30624e324dda29decf2d5888343c5f5736e8a346e1f450a6dccee29a649630f4f8ad29a5cdba77b3cb65ec5))))
(br 79
(br 159
(k 7 13 0x1ba8da1c6e98c162dd518629ba870a13258a11d2472e8714e6328dbb53c396c50c377064b6861baa325b43cdd9cee6f0669bb6716c336ce53439830a30a356c765b67a1aaca988e18a19b19a184669f8323343e1d5c4b6863752dc18cd25ac90adc1b7737673b852851cb5194ec748c942c50a1c66364b4555131951b343c8ab4e8b62ac1d662ad51b750e83)
(k 8 13 0xa54740f258ab61e143218b1c9ab65ac11b284a3228ca11b251a5f4d11ac196836d3531304b118552a62a387b145769e2f262d3cabd0e321834f9484ca8b8328b7350e5e64c64ece1577dadb0c14767c3d4c2ac4c957956189d41dce4e16c83126b103bd5ccaeaee60a787e56872f3060ca56a1c9d9dece10655a1e86a396b742858216949d361e18b319473b2531d648c115611ac360c3c4ecc99474798931146a56c8a3b0c8d8c637d4d832d568a54c49da3b690a9cee622e46494d369b2a5126c14697324cc320d432d173468f660c644b51a2c4c90bbb994662252910ae307673ba8d4a2359360c3d8a2c48d08d44d342e56146b044492910b4d50a9423683b99554498258c6414f1b3698230661a2461b065228d624ec56f064ef27292aa1b483b398b4d52c3d9b21))
(k 8 12 0x59e8eab08f1c452964aaa326d15567d748ccb66a29f558ead44a4af051d1e628596818d0a3ccc64a13baca342e867d651b5d2b467a7e3525d0bb8928ebad96632d27e175a3aacb3d7e631d5ab249f850cfeaeb395925a8c9ed0f499190f21e5273109926c4da0e62c92ce4188387a96e61eca7b3c588bb215425acb42153653976c9a9815a6787a4423d9eb51479291950abd86c51622c6b62c67e4a54a1575b139516caa515659cab28d4b4d87851d574d1573f0c5b093f55c44d1eaa2aca3b3a965acd))))))
(br 110
(br 134
(br 147
(br 179
(k 8 13 0x13e4a461e6ad91b2915584b6d3110d5b673555b650763474618f22ac9f4a8ab0dd46c9041d8e52182365076347622153a4b2461d065353f5249fdf420f132d55d8ec24448e8913062217a55cbd9349b999421c52b0ec6146c30d988a0f360daa354ebe2a2bd106990955ab642a4bda4b26e67725a488b54c8b5073b9aadb22a29505aa66226ca8e3a15f51e4c98d1457ea63643c96c559cee74964a6c17cc3aa3559a81b31d55a1d3f15627cd2aae6a632d216abd151b4951366aaab9a9112522d623699fa0ec62c6aacd6a6d1)
(k 8 13 0x1d593311923a949266a3112c228f8b9888305fb1aae22a326a1069fc744c8bfdcd5735688b9d8d532b73f0d95584b556d93288368d1e2256c58da3552c2adcfe52cd27e51c5a69b29b1a4658488a0c55b0ca4c8eb651c58ed2a3c44a38ab64d26e72f14991b0a64d23055b666a14323a4d8ec25552368816391b6413ebeb66c6535595361083a9a6c2ad0616a83a98a13355191b46b612ad933c3153e1e49564aa458db221d360d29113ac9058d3e33a546393e87bf8c72fb64a62a3351074768aaee759))
(br 159
(br 179
(k 8 13 0x3492913d564b48741d8c5065f472821b32d1932f888b19478b0c1b1a1e524bc445072d10664ca6c2650b516a91889b2111c1a8d9218388d8c253a7b1d8506097d85076316a2d4b62d506585231115223ac35ab6409127b0ca951818b618c5464f2d8a3051cb529b1d8506c9cd881c4433641a8e5ac932f1daf9dc5a89996888cb5b240c96b64b4903978c9e2e5b11a384cad4c12068715230db2a38e8a914e3bb1655cd996a5425a94b15520b6afe2d8661d5f53a8c2065b539833bcbd929b28216ad913e44556cd8e8af91d81a1e62156832cb1d0c6d7e860b5ad888ad55683b1a1e52094a1d5763336418a712930a1d569350c88c0e5ed1)
(k 8 14 0x1dcc7222a72621038cc748cc8ea219251ceb110c78cc8ca3cc547750abb0a320771b29b4ad56225042a4f251d85922aad11518ec643454ec9918692ad7710f57948a72eb1d0c32acbe3454f4798d64586222ab414764607741d5d1d94b3440eae31a2aed30328d4e18d91d84c7119558c6e6cef57b18b0b645dd361bc833bc4488b46aa28c506c24644191c506c2a755d8e8f2f055d1166dd55916988d1e3251c4468f5998820d9b6394823235a454e14e8e20eaf6397d6c4b4acca55509b6c8bab063216b5968c76ae23b5f12258cd64a91966aac193892dc8c326522b22352a51b24346b31d8ce5d4e129cb99755a7c68d545d4698c8cd68c758f43))
(br 150
(k 8 12 0x29cb0d8d5f064e5cee28cd90a3649495053f57b0dfc668ab81dd3f59b1cd5b2565937322216788d0555419412c621f2e3bdccd5946366aa5144a6c341b1d9d3e29c3bd5c5cc628c3613bd9cab8529decf41010349b8a8277b3d15932f06cd9ca9d5d0617a2ce66ca4ca14e994db0494936d92af194f84fd5c97931586ce4be32a764d0c4c9b259c2c6abb3b6622264a8b645a5322ceab6cc440ab6cc44c9aca5e53b9828b2fa0a643a93e205519ab642adb212aab20c254da3ca7d331112a1e495239032bea353b253618227cc118b5cd3e9988b34206752e69f4c93164d663347)
(br 138
(k 8 12 0x3245e96764cc44c5a255e320cad934519b1cd4aa9922fec733655d5c5a73658d57674fca4648c90c94d81e6d2bd68d9c5463229cab64d66622a28ca646cdd4a484daadb22d2ab2c68768d9e6b470a1d5c19319a1dd54627c4fd8c5c43bd8e6ad911953b26b20a14fca4688bfa7e329966c8c04eda5325eb442ae6ad9a3821d56d14184651a18f1908da0b0532ab1358caf5221d4cd0910994eda556154989e57ad1156d9132246508cd1aa672a2334746b053e50409db4aac8f471dca08aba1a9d932f)
(k 7 12 0x4640c143dcd19a8cc40abb1d642eeabaae3a0eab8d5d3f758c859d0f73151acc666233451b24b1855a1eb22959ad192d0c2e751157b09573bd645c51dab959b1c666a19243d5c18373abb36822b35b98c8c5eac64f9a228c77156a76494118e17d0e27cef7391955141bdd1c276937328e5a5670b3b1d5773a0d8e232f)))))
(br 140
(br 99
(br 79
(k 8 12 0x163a3a072525e4beb6bfc549fa5465c24c9ac0e8e97a9ee62b7034eefe11c9ddff166b087d6e069197b48c4f68f03b9cc40d6915e817e5c81a777f54897a0691d6c4be1e91dcd4ec527e28c5c76ecdb7840cfe4750f468ab9fe7bc7239474749f9244f4a33590f2526a48c3c27606848a9488ab2b5a2cdcb84cb352f0a93493f68a344c4821a52258da33d53931173183579ac5466cb49aa62a889166c0eff43)
(k 8 13 0x6b0794fd22c500f3315394349c3cad4c84c92731548a31525aa4d233d05195b53a64e628634a9c8756848d2648f1624ee67748cbc5fd0e08d2faa67a0d1358d1a1a359a28e9fe2c2d509304a9ba9b34313fc58acd24ac846c96eb031b21a4d1bacfe86598e897d75034fc5fc6a5fc9e5fcbeafa3a58ca340f166b2768e903a3cc45193d8d9358192f1034693d5ec944f4c6818668472fdd67f35b189fcd42369f9ae7a84af44f49d9aa66e2424d90990a739b4446a7a699fdd63b43488872544cb34a313b46efe57ee64fca340f166b11597a4681947310a3305b24bc6ccd42667a66c0f422653a25e4a99a991351859ad93487f2c72f1226b21c1cc66be8739da5427e918e932cd68d0d5aab))
(br 163
(k 8 12 0x5595335043d53699a94324511ae8a1d765ebd2862c6a78789ed0e36d112546c8dcd55246da221f2f5e847a5ebd61854cd48aa1ebd23610fbccbec6d131dec2872fae897a9343689431ada1b3450eaf3d2872f9a963182c312fa8d24a1b2219b4397cd65a25b3d4bc10725b1abad1173478bd6288e90ca324b594be87492c62c73d4bee608e6c8ae43a1cd61e9f13262855a9e6261897aaec6055a1d264f547930ab2f359222afcf65a97d8f173f21e474e22baa2df4489524c88f5ec3e6a2e30f06687d6d51988b55cc27ee6c51518e89d58d0c5396256cd62acb1a1853a658a2d37356c29d32c51954f94155d0f5b35668bc85762dcc2e36996895132b0dc62b31ac8b1a5b731352232db99ac4b62209f1ed4e9944562c52d22d3815044ea453221f5d5a5628e8b196d0c1e53fb4a8a2d35996cc67b03)
(br 83
(br 195
(k 7 10 0x12f25ed10c624d234fcd4ad9751636061f35a7c0c60e46adcfcb1a7609f18e6b3bb989ac0d3fad9acb8a7a978b4dccb9a475d688a798c9f9aa7e48c64cfc24759439474f81cc42a4c93193e18c49a469f9a82bb832dc8d5b9f9231461530f9a8339530f9ed3cadcfe06c5)
(br 203
(k 8 14 0x4bd3f135b18c18d7e0ec70f819032eb3f91d3c4bee66b103060ec73581c3e9e163a7c0e46206ab1832dc8d5b9fa3c9189fc8e0621e4fcd5030ee4f89f9a887d3e0601d090f3243350391a7d3a02373d4be1e9328b2354d2487a37350c196d6391cfc514bfd8e46063a2c8e9e9fc0cd2c50a99a97a11b3aaad0f0ada2092b47867321e35d8f1e13587a46634f89f0ab13e1f4985b318e66906b4984b2535f023cd6eaab39b467e5fc4b4661cc5bbbdcc16aa2cd71e24a96ad26d1634508756ad6eaab0bad655d56d6353e4a0e6b1304692766a96c3e0743)
(k 8 12 0x2933527a46e475f0c5b1cbc48c9f9791115a2b4bcd8d5693263039fd6c8189ec0c314ee18b3d81d8e4621f359ddfc4beba9a8bab13239f9832eb4127f3581849a7c9a91d91c0c558bab24c4c76473f05591d326473f58e749f903408a9c190316391cfeebaf478919a35d4d53f15228c672a6ea56ca8dac43ee68f9ec0e62031c6d53494d42f448992a991cfc0c69191863878ce19218d232343d530362d3c4767e135a282559e731226b81d0ee60c91923f81d0ca18ee53c64d0e07732d89127abd0b1cbc97a2a8db1f433180ccce33b7512227b5919e3ce7439fb449f833eb38f23a34562514b54add687035596328653e37a328a9a9633591b988bd629dc4759d478c9628244b6690b6d1a1cfc9aa7e4fcd64fd8a0b1199474f98c0e4777)))
(br 171
(br 59
(k 8 11 0x10f4ec30cb6476bf3f28a2454f97827e5f15688a0c8e0658d2d57cc194558ab3239f8a2c8c49b44a0c0cc5cfcd779010e8323818baab25d6c6564a9c1d3e7e10940e4617b0f48e9ea31359dae613a40d23232761d5631329d9ac3e9eb1ce93b23a40cb60858ee16bf3fc5a3c2656a58891343230b1a473f48ac53e27e910914cad4919239fac6062e72f48c28c19a7958a4e1f351462469f49866a7d073f26a9189f9fc0d520d24bd524fd469113f48ac57ac5)
(k 8 14 0x87ad4a921e1ddec4545ec24cd68884af492a1ea930e92182c521e61d0e6a9f27a3166a28caccd428e3a4fcf68623c9f2fea391c0c9aa5e19f4315a2b5621631669f7913d0cd8ea5283b1e2cb88cbcd6c62ea8d16b3d8ed0d56d125a0ab57ec73d498910e651e0c8ecf686bd9f846e2d352e6504accfef3232b22aec65055a5d55913d55d8e6a15775197bacd412acd2d4b12a82549168aae133d8ed0e062fe26b7fb1c8c08e5e9e4a18689034356a76c68326a918adc942373735a1c0c12e86162b2d0d1e315592061061d4715593c5b9fd0e9e4b450e462c65b35bfa8d3e87))
(k 8 12 0x1354fd595890f34439ac6bd97a4c1933f5e848f173f81a8c549354fd620919fc8f1606f17527523239fe2d466b17a13fac93f58c0d36087aa66a1b2ad68ac49f8489446b9e8ad43e5ebd4983366f0de839fe2c5e854dd45c64687d66064d53f0a9ba90facc0c6b4f51cc4336c627e8e94f5261ea90f22453d21e2124f48cbd52bd49853d3f58c0c81aa53640d2f23a2a4492741fa0d933f1524257a30cb181d3d46c521e4f426a93b9c3e9e2eab14f6462a28e8a364c8c2f451b251d91e2e7e8f0a7c0d5a08ea4e7ed108e24731a7c0d6227aad27eb1162849222b66262a8d7a26b2f14656c2eb8b98d3c4b531c591e073f1156885e8ea62d8e6a18b4f9f8609ac9fab64718d546634f81c8d3e87)))))
(br 146
(br 132
(br 129
(k 7 11 0x262ad11da2af4cd0a7af6c618b4f8ecf4a6a620aad5f06a3a2c8c5ccab84763d7d5655463a7a58ecf4d09eaaee634431da261afc754a11d43d9c1228757e3b3d5e8b9a9c53a8d93430ab27c21d2253c79087a7e5d3ebdb894f14e1424fa1ca7d69a2bd2ea6282442fa75568741a96c628c29ea91d6e27705a6eeaba18c396c3b94723122aba7a9d932f)
(br 104
(k 7 11 0x488a7a1b249da862c614aad39cec29c9f2bf5b5e94b43b3a1c4f8a9c740c730c76e2ab0adb3aa6a5a1b3405e9ae4f6316335d7553c590f2f4c907fb9d4e8620caba522e6af9fd92ad24e15a7fb9b0f1d2b229efa2b483b9d8c2b2a717b733990629418d4ec907953af6870fb3cf4a1ace48c53d0e1e056af52773263232d287d0ee250d5d0a517587a7cc6498b4a1e9f41d9ec72f)
(br 99
(k 7 11 0x59c43e871d16354d4f110c113a918893d12fb9c4692ab1434ed9a122a99e92f2051112f2061ea927a97a46ba11150cf450e1f2fa48668a15691162a240eec543837a1ce60f262d245949887cbd469106312651931a4d352987a3aa9b3a9448963575539e9230a52794f7350c13e1f4997851ab49f58c938a2d0ebf1d0add0d26091b1a7c14252dcc9e939794327b2f51c3ecebd)
(k 8 12 0x15120424f6134cf428d0fb28a38ea9441911222b2a467a27c4f94e889733bdc40ee9327cc3a9cf30f14e145b9ddc87d9cee2a30f93d8e5e29531204438835c449c3cee9124e5392d106a93bb2546126ad27ca1c756307749d2255f0623b450ee54dc6cea302ad23739384faacb9abe690b4d356593a0ec6165b18c559ee74f1733fab72787cf44f99f4896729cc61129f244f2147272462f6a9b99dc34a9e1f2fa4849ab49f173a1c7441d8c47a3ab1cf49d8fea7923b18ad2063a1433c8a1d743aa051f75b8a8ea6bd))))
(br 136
(br 129
(k 7 10 0x2c447cf45c6ea314b19e8b8b06a3bb9dc5cc51e2e6259cc59ea9c43877638156a7c3d06c602750e53e1e8363b984fac6566aa870aad74c198b4fe1cb6554c3d8d56a7a78c18b1b7a6cb8b06a30d7a4556c71922a2518799b27b0fc3848992abb1a9c1a283b18226d2bd0b4a0d12abaaa1ecf2f)
(k 8 12 0xc1b988955d9c48a632f2f616349b9d1c1129116748d56762e74915654ee689a3b1c31d3e648930d266d8e5e17bb9d24b1b268ed1276a3947a98acd1ca3947a9a858f2d0b9946795e8d10915893e51af6ce1559ad8c689315ed9d4e13db3d8ca4dcd8e1dca7162146790fe1ed9cee28d4ebd0bd167539cee623c4f99c4f4c6a7b1b469e52416289326ba27b1530692bd05398ec6d114a59d3e13b674985ee2d46c7a3c3c608b9b04609e6d2244b9b06920ad9dcf2b12e65ce6aa4cbcb18c13287907f3ca44c93b8b1cec60d2513675e953122a304493d56112ab318a5a982f61f2f16344aad4767055d8c2aeb29131855a445ec3ce77363822b49b3eac4eeaaac833ad49d589ccaaab211d43aaece62c5cd0fd5b1b673184e99aab2d5076330aacd4da327))
(br 138
(k 7 11 0x11e2e65de1f4f3cdc40f34fb88519848da4479a493b3143f90f3cd2652bd0abd25622528d638ad1732e6a2ac6e34921f295eb0455848d46a731858a8aa0c8c506e32f3b8489474929e28d0397cc57ac901d53b3ccc6d22769215a4ed26822e22e27998da42c448973b3cf6e3495e850686912a250d0398cbc1a43c8ba9d53b313fac59250c4e89da4ac498cbc4f96758b3652d1)
(k 8 11 0x27b6346c2a636081a96929123652606a9a888dd1652b1081d06922f65240c81a7eb20d644c0d9a0a749e92a923694af4b4aa221c1348fa7a9e830358b044f64e8d8b108d994ab47cf6a246c47d4459ea2a315151a46b1a29472a2a35e8c10ee53aa41dc55a8a8e06c9162ac8ab49d8211264aacb510fb3855e2c55d9d1ea911b5588d0ab4891a55549ac2ad82183495664e8714a2a5295556ab1a882ae87630a9bac9c1ad531b05aa9559449350b1c9ece6b2074354d442a3438dca59ad1))))
(br 152
(br 142
(br 179
(k 8 13 0x151206c117540ea2771752eb87b99514a8c39ccc340d6267182195498d9126d1b98d93047d0b16c9926781dd62a5cc6aee70f173a783650f734d973555a303a882c487b9c0c5ced6146b9c0eeaad96d1c2f732648c74d458b45b20c9265a39f1b3030c74d8956894f3474a9ec3ea2324cda1e6385890f03b9a6c2c702ad96d0c544a909358854dd52ad1b984395216264c54d9162a933dce0626d813326895229d9218e876cdd44f6e751a18c693da8a541bd2616d4eb11b22e703588b4e4d7a87a9c6c4f8ee312bae2c96abf6b5184a9dc55af657c4caad7b88843b643672b5f8da4c3658e254eea3c98ab66c34eaba7aa375326cdc6c21db2364d1cdb0f6b818366926369fa30ad10ed1d1ebc56843b65a39b4b49e8d968d7e873f)
(k 8 13 0x15353c56a9f3f0b55e89913f4ca6e077715a25b53b9860d445e96981c569ea713f4f85262b4f2b57a12db4aa373087daea34f81d1c689821659fdf431e069fd455251c246a33f64815255a7c0ca8a861b28729e9f3f5193f27e48e9f770454fa54c0e9e2ae8650e7ea716943d3e454b9d445ae2a10f7ba8d3e065567f4758dd49182da8d4f9f82d5a240cced4e9f3f4392d50c40caba795fa1cfc2072d9184dc0d5f53e7e77bb89fd0c28e86ab6394925a5445eeea8af2d56a6c0cbacfe8f592369f829f7d9faa41638b9fda56a103a7dd4648ba9938baacfe2a244b53442e89512aa758aa49fb26a33d))
(br 136
(br 129
(k 8 13 0xb1162c598b51dd4588b52c6ea2f68f3169b33d9c58ae2565323257a456d20c6564ab87aea9c29a5ed54c9b3853e1c58ddcc3d9eb63249e953b3d569f1b05ed4eaa1466f052b154683bb8ab27a6884f6aa5bad8e1ab6557165ba7e1d4e4f4c38abc5aee19c4ab445858677cdd542ad3634468e1cab5381325151e6ceec9b3cfcb7820ca7bbd567e30ebbd756fb984f973aaa1c566e65a53ea7a78a7c54cd8eec92930f1a22f6ea05bcda9c779f97366e3755b3cbc26d8253c25f354ca9b736c8c1b48aa85bc3d6e7e56c66da2a7855d9c59d562c61f4fbd84c9625ec3eb60c987a641d46ca1f2ab12f66c98eab192bdb9dd443c75245625645e83adcd0f58dd497ab3873cda4c38d1b396b5ee9e31c5e8b15599c32b93b38be87b9dbe2a4f4ac89510e992e229e1e639e5362c45c6b20ea41d9f32999edce5b47)
(br 104
(k 7 13 0x4ec4dcfc9f156454d92be9b9fd1c4bc9da7c10c560d9baad367c98cc98367067b393b75bdd1e2a0cc63aae362ad152cf1b49c4eb249383bac5361dcc72920cf75a7d9d4f0f398155b3c9d3aab08f318ee43d2746eceb541dcc5be2a8d9551f64e0b59fa4e7a4feb353)
(br 99
(k 7 11 0x28f7f043aac12a9b4f6ab5f9fd9c2e35f43ed627aab9db260de55a1f61122564a3a7f2d4ccf4b389f51cc39599e937559fe4f16a309fa5b879e813e9996cf6fe27b871235fb3d4c2949f438a64f52f49c978aacbe2a4264e9104aa954f0f398911099e93d10f1546d224f949564aecf61f3b09b5a6ce21e2a96d1c51d558aa36292524d9266baa587cbd2773)
(k 8 11 0x9fa1ec110fbcd745ce8e0a3a9f993ca645d6e74987c541d50fb98a7a7f47ba8879dcae90fbaa6eced90c3b3858b64a3b06e61b373938a4a9f0f149b984da661e2e7756c9610f29bb4d1e2a1578b5ec4f6ce15687a7a8c157676189e86f3bd9d47930a710f4f4f70f539fa7ca38a39e56229e5e14993dd4a4cbc4f96242522244995ad9cee4bc7722aba92d10677b3a8c2a747b49325754d84a46c22d4a4c544394e6194721eb1b9dd45762a576372f26a43eba21e5a8a716dce2a4fd0f2a65d51bb9c54b8a1f093bd9e9e42487a644ca9c32509ae92942586671328d8792667e2662a84a4cb380c9c3dad478b9f82d506990f2c9a9cb67abd))))
(br 138
(br 94
(k 8 12 0x14929260d3c5dd47a4ab44c8b9d249968a1207f539cc916485545a29d47a7b254626b0f6240f347818ada8e799ada451d866666b4958dd45d6e227ca72e287b98a18c1baa9e1e27c5a6e747b0821f7551b2487893b9ac4ee2925cd0ec10419cd46c91734d69294ac55a264690ab41a44558c943d4e73049aac56a1e733fac4b8a8e5c455d1ed240eaa49ca3dd6e68768d9c53c3be2d061dd8614ed12a38b0346e3693ed3e06344a79a3692ba68c3e861822c2b1b49e48d9821e4d19aa6449c914f87f53b24b899309b9cbc1c49a974f214787cb40ba7987cd5321674d686672a2ba97356859e1f7d24ed2790919aa65a284854ce72d2a65cece51c9faeb67bed0d933d)
(br 104
(k 7 12 0x9f2eb6925e2b6ead928697ca40f24194387ab4a181ad224ed1ee6ab9a8ad1224e820675489ac3f9225d9792aaba0a64254858787505d4dd9ca1cf4a1cbcfe123752873d147a1cbd56c90a3d0eea28f0309b81dd415a9b8189f49d9ee2206ab09369147a18b8a6e070f4e887e256a0fb2754c4f967a38e74324c2768e5cd0f0adc3eeb47b883a9569b64c0cfeb1)
(k 8 14 0x136619560f30f4cb6461a8e2661e51e7eb1093c9821ea787a782ad4793b3a862acba94620ca1c3cf2ad043cd956a4f753a84107f2ea6d32c12fe0754eccf47a1833dec9da530f49946b19aa7c5d6b25dc156adbad1db20ad43e1d671834714651e5e0a74dcbd833516a1773bd567e0ca9e68e2a78721f4f53a7c4394e9b60d65322b428cef6729e4d92f19d5b471820da912e2779790f5182da6c1cd5acf2ad2aa7648d399ea719261d67a3cfca3a3c4b4fe1673c9d44feceab3384cc3c2d8fcab5380eb67b8ab4538c3df69e2aecf47439b44bc8792f4fd2387538a7c3cac823db395ba9d42b461eb69b23a6423ee6ab0a7e1d732d97355a1e8e9f06496c4fd366f0a3a7c3eee3243eac37116b978c92b67f9b25f730badc6d697c3ece7758c0c10f56b6529056dd5b294aacea136c11553652a51aad32c7)))
(br 158
(k 6 11 0x1412eaa282f6e767a6a838d024526c73454b5515353b246498e506ba1938b30e7f270aaaad5fae8c6b267f2917a59686326b98266eb4da1a9451926bd638bd17b750a949ca6bb0f)
(k 8 14 0x2b6865244394f03a7c8d270b2a835d17318d03538a563e54a49558198440d4fbb90f40d8e778d90f14656ceec70c787d24a8a9f0391863a837329b5b5264e9517a2f499638c22aa31c63d550fa6a94568309733bd361ebd0b2e55362a66353b2636292bd20caad4c5eb0e4e1459f98f290bd3f841ab45365b614ac9d462b431d4b550c75685cf1aad5ec6c27e93c989fa1ca50f672de93856dd6e211bb9a944a9435cd4a990bcdd5655e96f2dead2362f767cadcd4b498783ad04a50bd3a863d0453ceabd91a5371051c8d4e4fe4ec91a2167498772554f735e85395abd2ce5243bd36e653686a563c3eba29281c8d2927e50d6b91a53710eec90b394f735e8b0d0c13d4b7363c3e8b2f)))))
(br 132
(br 129
(k 6 9 0x2c228e233f143a0853d9d7330e638295438753aaec72f09b63ace59c55556a7a7955222c50ab53e2c53911afd9e7e282ab04394ebdb3855a1eaf7328a58455d8d8e33423d0f93abd7e871d)
(br 159
(k 7 10 0x1272451115a5eb449692724f8d64927aa8c50d65deab8b0ad2a707678ee1c4a441df6c6bc86195b8d2aeb4c74968c755d27bed8f16185b1ca458e532da19271222458e177a1b1da31daaaac6498e30d63939450ab5195268b243468763949432aab3d4463c4414a19a734ad0f1255cc756b463b5f)
(k 8 15 0x22294d8e5ea1c3c4494229c8ea225ce82c54a8890a348b1552a508eb9927476be4441cd26a187af424d4a0a7a18aba1506c95495503ac3d3f1d24e31c918ea52a531a87aae43c7f53831c3d3ec956915053c74e695087a191d49a44b188f87a157ad11275952227697de487d9e2218a3a8a952812f55d0d5a4fd0532711554cc44b39262236317a50d4b0f9795993a458e039a9e1f110d622241d9d4387cbcacac7270d64995f09f35c3ec72968d7413f11638bda195f17b738e818f8559c8f870bdb9863d54c5c3c7637530d6454a5508b9c9efe46c628835494d5054a5357b27b1849b1d2d062a9429d42bdb9cbc30d4d5296516350d357b278785edccb38b9d9e9f1b0b0d9ee62365450f35e2c5861ec521f67b1c9e3b49)))
(br 136
(br 150
(k 7 10 0x28c555292a810e83b5cfc5d4a53cd9d462525527e4ca956abd12a2957a30eb228f795894743c5b4b6de5593697aa14485a90f3bd9c3353f4fa9c6548797b81b3af25ceb3474cc0c2f551448b688724d4abd3c9551032594b0f08266a7d32c7)
(k 8 12 0x167acb342655966955ae96761ea32f033a3cb5a8a8e06893a8fa7d76525e481aeacd0a5246aa61c5645ae148f63b3d7461ec6ad8bd40c772c6c7b3d465f0f15966aa2123512b2b5aaa520a5afaab8b0bd31ebf67126a8ad44cb363b3f2ce224c9293b133967156c74982cfb148c0c55b1c5392910fb3ec4ce31d275d4e89118ab390331ef2991324fc995e89963d4408ea5246aa29433a451f5d5a8c314e6724c07748c0cd1288d131d2661468a4ef2994a59b1b0ab489a224d8e2cf875cc5a95158e1f4f192314a090fb9d9ec74712231d126485ae1c6393264aaeab3f8e90f21e9313b87973a88b3a766168f0fb1d2418f73c297328e9dc3d26999a840cbd48de48782f45a91bca64a8af219b794c9938517a59cc52e6b1de5122842f6c658ee7794ca4cb198e21e9fe2d732e62aecf6381d665f15))
(k 8 13 0xbd282a48afac67ea91515e92208de0561a283d514ca967a2a3ea34954b248d91e1324710f4faf42aa6b4497527e956487511b3a94a5d4caac2f712b50a514a5a9746497552a551e59c64a54d6a9a88638c733d8cb3c9c5884cdd52640d571b1065aca41ad52048c6d56754cd459ad117a21ec0af420d7a055a557b898ea2424e6a1d47f05d1d556c4a463a9923a24712c9033b3562312ab06dc4ac5122744889d4fab41b59a4eac46693a31d262c70359c276cea728ec7a1aad3223b852a6476cf4364d045596248ca8c74d610f2454e63c8d415086488e9b532ab21e50ab493922bdbc935048cd448c76e693b3d25a315)))))))
(br 134
(br 102
(br 85
(br 145
(k 7 11 0x14157e069f85b0da96e5c5065b7f32f3f1455072e07dd997d0703aba1ca8a8a58e7a55415dbfcf653632795b28a94e5c9489156e7b7f4f91d2c7299fc9c3087958e5e9f86149c19d3a1bc7b6cf1c8e282d113b19056a651dac8ad94b672e1fc9fa446713f8c8b9899b09d5a24d5b3632fb1c2c681a663214cad286bfc658218e9fd7c9396c93a7f6306b9fc0da2a7)
(br 140
(k 8 11 0x63dceaf150c79c89f31e2b5b1035dd4e40eae13dc7a062b44ea458f7726a11d3e252995058f578ad0c12d31d145a53b35608d125a18c53a7cc79792120663dc463dee820a19d72e4725a9ea9e6a9914217d06bd8ad1c11d2a8eb55253152f813a9163a8e41d8d03239551959ad1d8330c29e6a63cc2ab249a9f2e4d5bf05f97e9e8e1264d70a5fabd8eb60bd2fd5c238238c2912fb1c4744d51d368bf3d1359c86bb1da72e06b18ec639cf494a3a61bba9e873f)
(k 8 12 0xca56b6448915498539273952b441522a67b4788849cc74cb662a4e42991132a7c50e52ad608b08ad0cdb6507619494551c9927a366c28388d8c2b6b24f46cd84b0ce652147379471336363cf4acd86238b26a5843055a185bfb0d8e53439fcb420ece1358ad9ec6106307175710767819632c64708ae6e0656ec7676380f240d33a7c58adb3d8d4e206d115a32f5726b6768c5481835c0eae172adb3b06860c7349325482a65b3d0f231d52658892f0b4d8d8f39485a2a50c75284cab57220c9ca944d7262c7353aa65a3151224453e4e4b95697359c31a7d0368b068e47422b356885e6232f4b48aca6c363121aa90318268d8ece19588d8d2d2c68aca6c38b094a4f260a3c46c224da32f2af29b1d6e7f41)))
(br 90
(k 6 8 0x14127f230774cc540434cc64d18aaf420c659e93d18e931393baa6421219ed1c1decf3f10624c1c67a993acb6222721072942abc4386348a9c94a4e19e721535b1a6a20eea99fa4da2a5)
(br 80
(k 8 12 0x830835e97c6c97b151734f89f4c9390fe2da7d7ac115a9c94728e5b51443926c788a42a5099a383062287182306869f903290ad2398641a653e4e424e728715a9918e40f36419631867e0ad49b46872952d04081a1e8e20d299fc441b4c10da4d5825ccf7474fe061ed06994f8831064f4b9d1ee21fc839a82dce4910479fa0cbf1505b4f9439c9031032da7e8ec15ec6451a062e6bfd5ca9a7f27b1831d265cd0ebd48824e52a5568551e428b63439932af031b35505b63a4e2077350eaf71e391c4c83591e4e183451825b4385b14c8724d8f9727a10b21a08486524cd04b18b687ab894cf64f7f0d19489ec6452933892a89fc0d6335a9d3f23)
(k 8 12 0x13ed117f9ab646884b6837f4f89f40cd117a5f25a90868a5b354fdfd0f570be13f596c8adcf53f9096356c68cc65fd3f3d4fe532720612a99608b989ac0d33471414d53294d0e2a126d7a066f9f90322a3aca453a7e2b4a781a664627f23304c58608869f4cc557a0438ab44bfa6491aa4a3a461de7ea327e4fe8ec325e9fafe0b981a1c9a9430998ad06477f026b9badd0e2a58d8b50e7e77ab9155cc2f451a662b7fa3a7d0719))))
(br 104
(br 144
(k 8 13 0x12f4fc33d1a5e94a870a22adb233e225e9e44c91a2b430527475293f18e51e4a8d14e1325488347063b068f7349a955629c568889e68eb9a4ccf28ea55ad04818bb54e4e0de31ace7317b532be131badcd565ccaf358ab53c0e8e14e41d4e7ec929a536e615aab2af839f8bfaac17a55cc6f6adc0c5355623532648b2842d962b315edce8f192dea98a8c745285ad463aaacf6be5845854ec92d6b6c7497d567e4f4556af41b98a0e34a095ea8d56b60b653e1d27187a99152d460a948aa5285abd0449d5e10aa7c3cf6ff23)
(br 151
(k 8 12 0x3ac444f167b187b81a1cbd1159498b65e7222a15e7520e07291033ace50ea51039c881ce6ae207390ee4fe064f5a91527e2b8b0d8e4e27fab58cee831394568e3b8af0b62d5567953c0ed2c918b59d565a506554abd6e7214464dbc4ca4cb78b514eab49d8c08773b785ad9ec7438a81727543ad42ae7729d36c908d1fc5a9d4469574da750e11c4e9155688aa74eb67639472b36350cb1e2d4eab81d0428e63d3441d6ec61dc5590614e2faac3ba0eb7632ee63d0e7e0779fd5d5b13da383aaac337573ba0eb76305f2ae774187749dcc2df47218b61dd47b1d0e2b190c3da682163b495731ebb41b994d4c64e155a6b6449ec6aada40d92dd5633439f8993244394ebd1561d4ad4c99217355049dceaf6352d062b23)
(br 158
(k 8 11 0x2e7274e493ca4234bd939e4a3947163b4857d5d63a1cd62b4106268ea0d0e2a0a755abf299f9691e4aea736393b2440e7258cb1cd5318a9312aecf16a55d0367ce41e4914199251e6255c654caaf6e63027555d8e6b15a19570eea3d8c5582faaec6932d60beababc0cab8baaad261579aaaec62f6075b03a9deae1b44e6aa1bd6acfaf95731c474daa755d0e7f1932e63afe17794d74aad44556a3439f931262b52522d6bfca4eb5d163a69355aee629b63add464e58cb1a9cb1ddca1cfc4d54db1ae3511875a56353d062b23)
(k 7 12 0x13128323057d3b3192ce45a8b50cf5acd6325548cd0e473f1394d59e54c4eaa7396482b769635b2a8cd647270234a19ab64aaa873f91849cbb6cc8ca1a722b4afa467555c56d4f879f97348e4eb5679432ae4c68e506470304e98f3591c9c1d5354895a28436936639d4a1cd53a5449188f368f6755acfd5633688ca4cf51c93cfc9489d304b58ea8e4d44c96a55d0e2a454456af29253039fd06ce87))))
(br 100
(br 147
(k 7 11 0x4de544db2f45056cb68b312a627f89afd249691533e9225b619fa8c8a961989619f856c54adb1692106ad26c67d8456923b0dfd46077bbdcc98ab4456e298a6c96891dc55f2cecf3f99525b450e250d5533614ad64618559fca49dc11c75146e2559cee617150d26472f099b98a2ab62a30f53678c319f539f8b0860d86b6c3106318af2b73f54d4c989452ad8373af8c0a8464ee7454fe4721)
(k 8 13 0x4544dcc65a9509f4d95a1372d4a9112ec4db0e433f1424868a5ce5e254afa2a91a8e87572b28a915978a316b56e426358356c51d0f3683161aca4233e875f9f8a348448e3415a5f518c564c7557d86461d44d95a4b53f5784dcb5234ad6437ae6186919d55f2fbb88ad148a8c99473196d0c1c8da28c391b50628d21081a8e5226ca397da42d5860be6f5189541cb7361868f15240f169b28ebf3fb39dc90a5e264b9dc62a2eca323c4b6b267456a66437f9892d05595a4c4c14dd9e5a9512db9818ee68f11e2a4954dd9ebe2b49555c84ce4b45584fa64f32f15a106adc6856a6431a7f5f20896a655f3cc848c92d4666211155cfc446e6a9cc4f6173a9dc4ab8a8b3a6450890d9d375f60a548f47))
(br 145
(k 8 14 0x2ec5f135a9dfc1354adfd0657890aa681dfd4654c5f2424d65b7f439632e64fe87592ff213bd5c98aa69fab6056aeea773acc9c9784756a419de4ec30ea9497f2865ce424b4969d57d21efe121d49240a221d0d467513a5cd44ef572e629249131a69d6fe5f55190c9d0609fd0eb2754a46086d56a6542060a1e6ab9584349c7239594854306b23c9c484c6c718287cb8908c143d5ca4c9efead13f4d4a24d54d4a412c754d4a287ab8694a41a6fa50e5c4a91d8f1912f5466a10ec2584b0c852f939dd1a9f13f03a9439725b7f4f93581d5d0e4bcad95b4bf2e173299491433556d66fe9f30a97cfe4e11b2f1a44a8b1974954891c0de43ab6b3970a34e921286a35697d8eab)
(br 140
(k 7 11 0x55ceb3515b888ad9d66b3f0cf17d0e5358e454cf05693f4697d56c7a18252ababc546384693ec7a1cff06a316d2da5cd54c9d1e7f212fa11cea253150476085b8a888a1d2924df44467e8a9d51a509871dd8612b3525b1127e17eae871422b4a123b1d572f)
(k 8 13 0x27f211069509990c5432936133218a97105ceb2b3a6e4f1108dbe84d95b3fb3c84daab25215a3bc867e22290994ad93b3c68ec226c516cecf2ceb9cc64e25eb8a8531075b8a62ada38c30ea50a5426d8eab1834d96356963b0d9e7e544b88cf4bd3faca842e72715ac755867aa3674bc93a7f5950a646789b12767a55561dd735aa0425f73ac8a114299514559422a6a167a7f59b08b0d9ea22a3674bd828d9a815763a4d9d2f185b69152c6c5b099328cbb16155d8ecf3f15a4f8ab454cf51863aae5f439484da7c30eaa20c9fb3cfc107672ab3f67ad42a2a2d9e4e59cb9cc68e32e7509daa97cc9b06586c7679faae232d))))))
(br 140
(br 108
(br 99
(k 8 13 0x7925aa128658d2350e7e454c5172cd97a5218c112cd31c8c66a522fcb8cd2b4218a294c8c56a530315a9099a63239430cda196c5ce8e24ca39d9befe8d262087a192356a363a21c286874687f21d42ad8a837946a1cfcaa943231435551a10f8b1b5431566ac4519454685f08d28e86b10bebf97f17e865557f13fc1811c677d43c9a97eeb4358ab63a234122244ba6128d622aaa19736b5431477915dd4a2d251aad8a828c8daa9440fe8dbac549189ad8e5e9f92356cb881c5228daadcc40d3f3091d46d0f8e470ad9a88d8a8ad27e461e4aaa6a5111b151788ad0c3dc8c9186ba1cfc8f971119a9030e73b3ddfc14267146ad4384fe3b451631523a0398d55b43bacd52229aa2a2a590339b66a710daa14697d9aab)
(br 163
(k 7 11 0x2065ac74819a31527281862b5b8b9f8871b4a1050e869a3a9635506d1ed3ec59ab342bcd1558d12e631cd6f658e7e53ccb91d3f2f036aae6a30d8a314b995562d571513f455573527e4d6060c54099d8640c9790f734fd351a103b9b2a56d7355c542bc819b62b711318197357cd5622624fa7f2d019e06ad4f88d4ac559321)
(br 171
(br 59
(k 8 10 0x24220d9a9f22ab10b581a2a474baa4315aa80ea9f9add52162c8c60eaa58c54e0c27f079b62975454c1d54908a3beb164665c9ae0c4a494a0d8b9bad9214b4cd2c681894b15079b121968289a254e0e3b5fc5cfc8a9296689f09b27c8639ac496a6a2a420cb8b26469f9fa8f0627f2d09f4a62a43d9f350b109f66e3aa39f827d624303aa0d3ea39ac8eeb430b9cb464c56f219240c84d108d21ead8a88d66a7eaa152913241a49d4692964a7d8b2f)
(k 8 13 0x4d521324256fecf26a68a42630a961a7697dec51923648bfc8d870317343c90a269a4749788d90b1582234c921e3789c4687928d5a1828d3252a438a8a68752855b152523a881a36fa50b1458d03cb88aa434118aaacd6fe26a8323414506c52869ecd91a7c206422fe934bda21621628d286cf9aa5406da18bea7b36c624d6250d9ed19f8a311d5c91a08d66d566a5be9e9f865c8e95b9b9add686ab18b1d91528a4611c4a62aaba1ac6065cc668c518a755e5434685140d43230a2144a665d4f4fc66d0e063342894d46ab161b19030cb88e7566d8ca24d50318aa391865e7e81b3491912a3a1a0d3e87))
(k 7 14 0x1152c447943bab3c8e98a23b23262a68b18e8af8c941cb457eeb1db8858c7647430b1262c99697533491ac63b8b9f8cf19a1648f5aac66aa90cd19a56c542be91cfd6b1d58b44262b14d8b113f50e3a8ab25470302362a95ba8b5206ad90921126d112a68cfc2b6479fa9f03588ad0b2cd19a81a8425f3540c8e56d4d12156d3c8ea6a4d7062849fb169a5191a3415b53e6b2329f3f28a0d3e87))))
(br 132
(br 102
(br 94
(k 6 10 0x89344c115656e7e31f166b2e222535588511b5a221c58b1c6086d5dda2a7559074313e11e72305250794fa7f15a689fa9e2e65e1b67a20efe9f43c5e56dc1ce66aa1)
(k 8 12 0x792ae83689829f09f40d55438d153aac14d0c5288d143c8d3faba0d3e2ab230abb46aac5cfc0714ab467e2ae63b464610327eae7560d0d571d0ee15a79030cfc62c847b1355c946ae8322a30d2127a96c0eb21872113f91c0e9a31ca709a41853dfe065b30e6aa14f92114331a7c09daad669e9f9695de870322a4a915509150e21fcb21fd5a55256aac755a64638aacfcaed0431e7e27644d6c9cc8e4a2aad18adc4132c727eaa1a24fc5419ee323a18c762cd4f221cc718e4710327eae3449f53824cce7110ead63d0c126d127d4e34481a7eae0ad36c553f639ad56344439210da40f0f590f636cd54e9f0ad9fa424568224c556467f132879ab1d42b1))
(k 8 11 0xb94f4ab2c41467a31cab89f55dc56233c4fc9fcf6aa2c45567f3da1aae3a9d13a3049eaf62eb43abc54ea156ac9b4cf0fe5553155863d0d499ac556220c4d4abd567e15538aea6d30686ab8eab4418392c51e13d98a0ca143891a7c832f2a18835e49ed0eb68713e33d0609f3fcf54257ab84eda44ecf41447fbc91520649cf6621b68679121929219a93f40e7aa153af415d4623da22875f22a28e3b239f8af22a57e7e4fe46a38184794348d3ed124721146a1c0c28c954889ea875d689239089ca8323818bd28715242c511dc2aaaa1d7c60d59a1c8e7e77ab8d140c819439f8d140e2a9d1821d51d183254092140cfead2464f9a161e4253c2dd0cc1ab33f81b1428cfe6785d28cda28c992048f2f84c6ca9fcf52f25b2139af54ec9))
(k 7 9 0x4c49cd1caa98f3f26a2633525e4c67b5527e879839ace53a1273560af4c095d989039293113181d1c2c4873aa9f3f8e9632c4c111bb9b3e6ab516320e6a162a72729510f60a7f3511d0c7b1ce52a92e2cd616b3f16b4d4949fad225f639ccd542cd)))
(br 146
(br 132
(br 100
(br 144
(k 7 10 0x57d3b0b9cecb29272edc6ba96cc44f52d54b3c9d9821872fa2a4bb5fa9a6c49d02a367ab457453d969e59553a8887d9d272f855dcc53d3d821528f29c2a64ea367af417b5357e362f45d95f39d4e764ed5525f0f3b93b18b65ab84ecc6950f22be633e8af873c6e1e775340d4e5ccbd2caae95db4cecaf95b2e75f87cf64ea5)
(k 8 13 0x13e539dcb9c9c87a4e4ee23670a54893b88cf45395648d3f2f24e33c33ce62f98d4e2872d06352d7ca185118a9152c3cabc8ceea318209131a96be919891837114b5fb395f9e849e5a8305b15d4a67d7c53c8d475325e131aa9fd5a2872f5e84f9232b28a94b433bd5c9ea76277733993991a86a721eaa931b9c9eba4f4ba8a5afa469513baaa621fd690cfc1d7ce691ac6a60bdb2883a78afa56a7310bd2097b2d353afcecaf833a94294c76387cf42f62a57d2f14e952c54b43b3b4425e91579531715153191d3c263c341abf435182568a2e37314b5fa1a6c57c8a95f52a8e8677b3897a7ca188348e9ea31469c923978afa968677ab8955a40c7395cea6516b61462956345a7c8c16c30ad2abbb973b3d0ca297117b69a18bd17a4f8c4e9ec723a7cbd4f03))
(k 8 13 0x13b6955c4eaae63e44ab8ad63903c1a845587908763a855b5905eaaee2286c72f14355894942c12528eaaccf0e62ae46b1568a1cf49d27b21143978b4d0c63a867a5d11e1535d2885d556c7aa9429518e18e7350ac54a2ce4c4a1b99ccb3852a7c2953f67b18294c68fb9a0c97c8c3989f1deae1dc14a833ba7c39a9ecf435ec3c4eea650e06121a6a96aa312bd9c8c7484a68c7a1c0d5626a81a1cb4a9c346aa10243b4686c7155a18bd9c856cbe060b9a7a7ca9946ad9aa8427cb626aa7a7c3c94640ebe2f42e69e9f2da1eae8391844ac44e543408adcf4b8d0d620a193852d8e5f3d050af4b1448a152d0ecec71239c9679e8a718e53dc418cb2af53f67a1b4414b2fa68112c52854b652d2b3849d9d434d9ec845581e5433d36862e44b1286aab441b4830ad2662a854a50d6906749a858229cc791cd61ecd))
(k 8 13 0x2c7679d98740ca52e65f154845756929a90d651218c835cc9c149a3a96428a852b04cd0cdb484ed8e931504f54a3059b47b9c85035581076f5cad31528f210b1a991d58ece31a9d33460c76e7275ad040ce7f2a4ae8a5baad64e0ce9d1315a8b55e852a62b54ed544e90397da62a2d423d525755ea52f642c90528ef67a792724e31eacbb09da483397553d9e9e61caf97b75a39cee6525410b529c4e91533aacc7b3d1c5a458c56cf4f0cd5589acbeaa14b4f17a52d1d2f0892c8cd35aac28ec1668892554a9fb38c2a2b4722a954798c528a4a836704fb399d560b32f22b4722aadc9d3e83b18bad9c0f6334df6755b1c507162c741526cea70d3af6ab9886adb3bd8dcecda7c5aae82262c5a6d773b855d04baacf3153d3e070f))
(br 138
(k 8 13 0x12f25e90a949cac421e762a68eac6369f8bb20c5e8ab2f4eb03978b94e67b110b8a56ce6267a2f481acf7b09b4a84e97b03978a9e167ab58892f4f4a1a7abd27a97a744e94716a5ec0e5f11b4b245798232464a3b7b156c74a8b4ac433ccec92ce6743f9cca397b5a6ce63a4ee65ecc781aad3a5751d2ba576072f4f56a27e93b5b2f12a10336cbc5d6e64be06476876756aac0569d6ab5d1631db3ad5b3411471e6ea48506012abddd55667b3d3c19c8f588b399d57478182aeeb471820ceabbad9e862743c992952922c69ea3d9c1e4c9bacf4938a7a6abdbaa7a51e5e8309553a7a1624d858dd5a75ed56672d6a7b389d2f45eab6a7a54ba92b672733da38b9d5429ee74797c0e230f)
(k 7 10 0x27f472ce59e369fd54679756c8cf41c3c948b516a838783c94787ce44e6aa5750387ad67abd0295b3039f862eb2b3cfc8d858b667f555a85292a9d4e42cf7d58a7ab564841d741629daec0d4787c74a9a4259543b4853b258f175a7d9cb3a0d43878b8da449d07211675394259d064be464bc429e4a1a1c3e6b09)))))))
(br 83
(br 161
(br 128
(br 73
(br 104
(k 7 10 0x29466d3466863c751bb38295831d129b2b36ef4b0496b2b18d96743446e97775291d6096546cc784399b29b2d2e7eb527e23ab511d5a87556aad831923a59e525d5714a6664a46267a57d09189cbaef6994d967e063bbd9d33524b3cee36dd)
(br 99
(k 8 12 0x4b6c206197aad36a50ea25e9b5291903555dcd62b512a509731b45ab041449939a5d622c4b3ae6a129a25e5b0f52b14a691223b3f25d561452943cbba5c96cfd625ccaf93d94e642134d50a54b2819ebe8996c354acd06bb38bf827b2d34d9e97292d993879191433d10a509ac5aa54cd5585269b732a69acf44b4d221f4d25b29979e4b0b344c99a0f29984a554add31eaf9533a86692f849dee62644c8863233519509590cd31dc42259a58d7d6a06f6726b194743585b4ac6dbad5)
(k 8 12 0x16b0d10611d56a0c9691a6eadcb1548355438125365169b28ea16a8952cb61acd16aa59092332d2d884cc4dd87884e4c418b4ca6973f4f8dd2626ecd45a9ba265294bcfc9aa9a4a67e2cf3f6ea7d522d4dd1296ecfc4f94b2d86b14132dd464b61bb952725b98459e5b538785ce5a99a965b2cf0f2962c5091e61f9312db39ab5a6973f4f862a5ca1052e529f3494f4c89513e44d244391f3558b75524fcb4d9ca48b2da53394b744d6664c89b156ad52cb61ac1)))
(br 81
(k 8 10 0x8793f43d6ec516ed514214b58cb59a10fb3cb459e973f03bad65a0d319a4ac58a2525acb48ed2592a927e4fd064fd474ba963348310245b5e4bb3c9f92e54e8e5845867e58d3fd7a0c5c6629fd2ecec996c34129368aec913f4ba1ecf2324652e466961aac92b84667e9743d9f8150839ac442b74212978cb542250f4eb2692264cd0ad4093250b7433ee21d54b33d2e1cd8ab11ba3767e1bb5513f869d41d61a1d4992da56963746e98e1e0ea1d4d2ad0ea1d512cd1653489f9a59e434ea954bb265ac7)
(br 85
(k 8 17 0x125b3b441833f4f8c10954493619ba12de7ac9868791368914a66a2c6082d6dac99e8a5304f26698c224c15a99a37422444e5592953346a27e2bf5d4ff42576dac99e9cd8f2d1256895d0cda2d9c16794e4d5b3504ce6a52ca58209536e3492da4256ea92ccc0ea63af830cf569b2d15930d13a0b11e6629fab4ea19e790e73f4a8368f30d528a519ead60884a548b12a6089d31d9dba274a513f9e99e9528ab166b1e5a4344a90d52cb4638ad2963a09ad165f2d17f5687952d2e1ac13446789d648b3cbc6789d424c295638b4d1418f7f96cd582dda49a409b40922531659f8cf4bd3d969cd8e25b672962965a8b0373096225a3539a7cb88b3ca4529e4b1298cf39b1d821832d0d233d62c72524a65b0d66a149a80d7299eb742366d2986d46d199fb358e296b499a99a732919213a294cd38932c99ecb61aa1)
(br 69
(k 8 15 0x17f25b6718f1b2769696727cdb9304b72f836ecfc6089fa8f638689f93f9499e0b196cff079b63a5c33c19b695172625c5bcfb265a2346090add325a227aa506ea624bcb5921396ad2466cb5623f09c9a6924e5420cd509ba330eee3a5e5acf63d7c29b2dbf8c9294cd8febe5242cacd94a846093164cb6cf4b052a5582374cf688a51d47718fc1a7c6a89ecb5bacf63c3c6e823cb59210add325a212d215ba508cd8e06d19345cbc3412dcbcfceec74b82965a6a9bac71bad1879cc374cd1ba5c982a514b3c92a31d9ac996814a796383c8d543b758349087a7ca560865c4a96ebf0d0f21c59ac764cb4d2324516c60cd96c36be97193475798c524af688a3886cb6ce6b0374feb4c365a7964816125252cf73f6996c34488a12bd2da2cfd9a83)
(k 8 14 0xa527c4090e29487a7cb79313ebbd2c33c9f63c6c25e5b688d13ca0c8784253f9eb456e27e831a30f4f9cc4fd8a4d61e4351d648630c78ddf4b726231e5f0f6e8d543c99933ac89fdde9627cc797b750a27ec543c8690d54b24ef492368789fa3cec1e4692a287a7c8787342b3d8e52c9925ea516e15331b753258863a1ab55296c2c52e2c5ba696084ba0487a644ba942544fcc7b2b3eef4b0c718e775293f2f16a5493eb16285c68a3f8254c75f99c345c61a07f3cab6ca1ae8a0f30d528cf4ab1c4fd5215f4be5c5a839a5f260b0cbf3697999554fe9777868a598c319cd8e7716e5486b09fcd8a59ea96790a99eaa69586809c7f39a7c1bb531e67a636396d932d083bb99e55410d649d7372d058cb4675f086a5d92514e641dde7e25452d8a165a5b163377354a58d11334b9830d3cb24c6af)))))
(br 134
(br 104
(br 129
(br 85
(k 7 10 0x2958e9d4544a49ead3418acbc1d5158c84a62b779796718377a59acaa8b4d3c92d9e82263670c1a8dde964e4b2a2a27b1d5acc632790accfc8ed1ec6296ad282948a5ca48f6318230696a8c74568c1368c11839f8e89c948a5ca6c62d63b3fb3a1c8e9334946ec76828c858e2a60c645a4c7b3d043a94a60d2e52cd)
(k 8 12 0x6d2732964a44648b73692f2bda44bcf22e24c9e4f75b85756b6743a6cbfaba59e826e8b3a1ccd8ca4c3dd92252c98e83ac745e8795bdde3210eb516ab70d6c94d83cad41dc5b5aca45a8c11b56f1949d2c3dc4bcf24a5ef69649250f243ad3316e84a73f6733e8205d73e9fcc6ce87336322b6f72634725e7b9754e4b5aa9696e88ab363377e187bca4b49297bb242f64a25f6998b7433f6331258f3f69b3d075e5fc9f9314fe3a11252ad4b4d6cba97dcdcfe53672721ee07e6d35b26521b4dd8cdde9683))
(k 8 13 0x14ac10c93693145539afb1c5c4eaa69712e2aad356e374c16a89ccc54a93266496724d4c98aaac5a99e57c8addd921395aa952657c9cddc8c8a55092364da418d9291458b53245aa4f1eaf1424e49ce04b69993f304731063a8409d483c0a1c22712a3b356a4e5812720669463339c096c8a9fd163044e6bf8119aa595f2d3632d26e8b1a0e339f8a9fc336c627e721cccd13e20f02879fad4bbb025df1e555474f9314a67f3355af46e919079c98bbaaec72f2821bb9f58e52cd0b932652f78a864cc4324334c9afa96919b71a2966b1ba24d56cd6386ed8cc9b4ca67e3dcc935e1ee66ca5ba9312f3365212f336ef295e9691820c6639859b2949aae6765))
(br 110
(br 140
(k 7 10 0x1aac124c2ad29b1d2460a5298a5ebd091aca5eb19455463a20ca2b24a8c757b3f06117281bb88114b24cabbfb053e30420ecebd2ced5a392f2544c4ba60aac418b9bb92a66a2c2e5025fd5f52c59552135025c4636798a8d932d15641a9612a51546813059212e5fd5797083b19458eddc55d1e6a28c419576719e57593590c9bb85ec745c546c9b3d2e6303)
(k 8 13 0x1570314d4f90352c5ccbd56811034b5364544d9accd55a6458e2a999258184a8afa2d9a0c2b951a2497a6e5a3dcab1028187350a8ca0897a972d2973334896dc4496ee256ceab8193312e59d5703182a0cb72e9b18d9198d31459f1a9b2265b61a4b2440e2a27e5a5c49f1759fc75824fd3327e4f92e55c0c5197131cafa8ecf2d64899c745dc2e38db3a6e5ac9b089326c4da65895a45097a35e8352e06183034dae44557a1837d08aa0cf22ce8351da54b81b269f3112d2f4c9c88bd1cac13241265a3dd8253b0866a7cc902ab353e5318a2ad825c8c508129b05264cc9994d43651464bca399a2abda792d30427d828701fda4c73c88ad952d66a2c5e8cd2671d3958293066a8592a344872a3ac11513957247582850a30c18eb1e7e5de67490e55c982305611825b64cb53729))
(br 102
(k 8 12 0x284834f94f60ca43699e2dd46304b749c64a092204d4cf34d8652ab608c10c738cb481875147c796983292966388b579612c263aad4b81d0592116c963c32546a28b8b24e260cb428d921926d1719691594a24bb932cf418914541cd8ecf01f98652c930557038cab4a58ad4f6522ee5b1b45c65a5de52890eacf8c8970534f9aa5ea844b4910d2a19c8c715a72d2e82c92a25086d0c14fa843883fa0d42bdc093514baf9067f2bec7969350bd326ef4b0da52c854499e8381c65164b5192dc2892e12e8350af49c9220d225a774c8fd424554b0aa31b1e82c95182450b292524b67222ca1266bda794c10b419688a9834181ab4455920718a9fd7a0c67f2d65a036a6460d2c60a16ef2913facac6083bbe8ed33581c6556b9)
(k 8 12 0xa0cb54628225e52a79dc0eb71a5a24504a5ce65a06db49c4a5ce6528b22a504b2a35cb244892db08914d84cd52488256beb8cb546c9988c114264c5441868e62a364cb6321319c869083beacb3196aa4548ee18e51cc457e6206340e045a88c8c6bf31519a65a1ac36a8d5ec95686486b8cabc64d24131cbc9460a63952d8b5a5a672d19229719119b1a97692321fc4da336996e7cd643a2c4884555ea4b241fe2a9fcb67214412db3cfd064ba048a9495443ae067ea18c8a5ce42bebe57c546cf9f8cc5433b1564a333f13d648a99173da39392b44db272f2d98a8d72d5))))
(br 110
(br 140
(br 129
(br 179
(k 8 12 0x349a29b1a28b14b4598211556a2da28723a5c6964c4b899a6987a4c688a341896e55321a325b8a762968b19a832e22761ea331b24547424c4d1498596a2a2c74594da594b2e35458ed2c9892d3685ada325b9b4389e3b0f458b94c4a5a8c4588bcdcfccd8b94f6635b41af4318d66849d1921ad637587896b24514671d058e7e5a476620c635e7e4b0f458d127e911463253a2e41e502c5488872e56b3113ad5c9428d932d41b3c0ad439b4835e971565625248325a6d648649726099a2ca6d96e346799a64d163a193630da64d9492d671e099a6ab4b2b24334968d1609b71a1a2cd3058e2c68a204b113d2ab44c15ac76ea5d55101831d5add696aecc431ea231cbab26b5b1c9682ab)
(br 187
(k 7 11 0x1a417141b254647563752a227ec98ad64a68a7d463b4b0a2d463a0b8d9592a323ab1ba8c90b622d5641c759a2fe5ca9b631123431d518c941dacc8982a8d96972d192545622c7515359a2c42aec663ea31d15167951b8b26b3250c14585a5237134241c759e08b48982cd5589fd2d1d039ab72e3ce84336e227eab5e9a56335)
(k 8 13 0x34a4cad9314d6ba604c7d4428d323264a9ad749ad2eb21515197b0f039b467a3459aabdbdfc679595756356e7a6692d56c19d8d160d763499350b59eab220c9e8c1baaae6b639f89a845aac55a1ee33d2825066a1a2ab43c3355687b8dd417b4545866f0d064c44d67f711759ad8d578f045dd4bac3e636ba78a35ccbaa5a33d3a2f42f4ae17b3d161a5270f27a117690a31ae622766b5d081aecb59e831220bc47cf826359e1d74acd8f1e18e5f12d368ad5ab3eeaabbfe5c6085eda4d26894d06958cb41a562505573566ab22b420da2314215a258af7124d532a6da42666b5d0698785ec3d16418d126b4155d8e7b47)))
(br 94
(br 69
(k 8 12 0x2e4c909fc252d5ca0487a3a5140e476ee0c55122a7921ea904b4d742c1c8ac44767e0519fae4348692889fa1482a9989a11aa69588b1ad335092d96bb0968cf43265a60828a8996d2496cd4424c8cb54663ad33fbbd2ca78fa21d6e6888115f52e1243c37a11aa409a45a50f8a9692634b43e12d13189fc74c91152167aab095649155891568c3ce614b43c37a1296b75182d8fe690da2a2513fae479035aa4144f2b998887e050968cf4408815ca8d0767)
(k 7 12 0x9f31cbbcfc1d8b3d8d094f8736389eca5499fd6cbf858cf40dab996a134b568b9035ab4db3d64884a3425a9798cfeb91092d5a21b4b558cf6c78f177a593d9a816b1b5494560cd4c7b391d27c59e3b3f5b8850a940a1d061b49fad45a9cda29327e0734d742c716e65ca88c939ddd073f2b8548798a8b7969a131d9c1e52dd0b1c5463a2056e25ab941cfc7aa3))
(br 73
(k 7 12 0x214d5258875bb042c53ec516e2b444858d9d6b1d96820ecf2d4fcfc1859a5890f6089da7acd25212d6ec14f86aa1ccd0b16685d4fcd527d8a6909f62a0c22d3f439821166b66add533513e4c90f6a84a4ba429aaa9264d2c728e59d69244b3ad6c631c31e4aa5c74b498ed5848559176706b48b1e364546ac767ed1)
(k 8 13 0x15d17520d3e2d287adcd545b446088eb55522dc9f10f5ba2da21369f182ab6390f4fcbbacf4b16731c6c679cc245a259d8eab0a92e4f213eb94385159ec94d52a1a3152a5628b34d248aa361170f28f1b057eea732ad638a85589c5598e37676885b22c87a8c2d8915597f51c1ce376745b44978cf39946c7a491b2c659e36ab1155588ab44c787a2c51e360609468b5bedd478796e6b3b0b6325164182e9128b0a5adcba44d9d4622c831673256e4c48141a8c58f2e1567310283b3a7e7e146b71a4459651aa81418812c45896d46a919a60a7e6a2049f069679cc67a5e9e98c0c6696482e4c74b4fa2c4c84acc48164982ab262135d093a4d40a8d8f2d))))
(br 146
(br 132
(k 8 13 0x1831d089b3a5e51b54b48c6458b3c3e5e22c40ab54643c46a7a9f1929ea2c4390f4990f3254767ae94543c2b61e8b2a33d21e2a30f3fa8a29f0fb8a8ea6bd3945b85b9d8b7428b4ac69f558b72a627cb76910e91498d505ee7ebe7f19291018d7b674388e95db2af67b0f10fbf96510fb2cf427ecacdcb9ee526ee4ec43af6cf6945b442cea1142bd9e84fa859a18c97cb53617b5d525564b450b242867a2055abd518cd26d3d27a58e5e27d9ad10f2518a566d4d26c71712af2e2b441956d1bb9af0a364a5caba794d2c62b6e2bd04fdc55ac9968628ab63a9aa525e4f9cabd1594bd674d855963b2cbda22e5af02ea3f5ca8cf2bd12fb88e1dc6ee9719aaba7b26d221c4bee2c902bdc59216958eef2f2ef675ea0c66a5e564b2b34595932fcb963171b4883b197436883235a2cdbbaaee703)
(k 8 13 0x68d9ea2a2d242ced159526152b1a4830516b15ec6c31d269accc29b6331a11a67d666777b9867b5f678785cecf51516922eb630a96beeaa8d9e821825deb375043a1f67b9d466303192a9a52192a32c692146bd4a4c10d6668cd4593627aa12f546c96385ad8cb2973ac9692772f59e82c90b95e8ad43d6218c5eace79156678795ee5d9331818b49696a8c4da563672bb2f02e57ac9c482e65ebd326cb5102ea81b1da4c9b392f2c497b26074113bb4ac7292526a90f5e82aaac36941b4a1e8b58d25a31513627c8192645ac5a2304a7ace4babf3b0b145af652e5))
(br 152
(br 142
(k 8 11 0x2f44fd260f3592a606d1043c6c679e606b906b5dc5ea0627cb549d9e9617729f67c6c0c16399566073318d5972a5ccfeeac1159609592ca566eeb3c0ca4b035f9f868a4c67d0f689659fa6abd0d12f6ce1739910fb3de69e29eb95e6c2acc0eeb1509fb04c72b29194ba495359ee6d1499534fc2d53fa58d187d9d7a157770cadaece0c1bad3eef4b175a396b336d7edc344bab285e57a87a7eaecf0f29a3243cae5066353355dce0751103ba8ab2d481c3c60b1ece040b24b1c0d9d4b2ce2068798f67bae5d5a09f52d5349167a59671726555855a92c13253703b98304c917264d96061a55363d9ec32d)
(br 138
(br 163
(k 7 11 0x9528c24f26d1097cfd4cb29462eaad5e845d9da34933e32b67878bd10f45ae4d5b46d3350834f85661e41a6410e8b609a2b114f344eac9ca90f9d9755a49506e68ac456682566929adcc3272b67558b9ad33525e1a27f426cf650baae4a60b5b49a4b968df57b03)
(k 8 12 0x1891737329f4109b20ee64cc99af42e546c7af89365c4ddcc1a367d7a0d3f7f09fa8d7a14fbba8e06146bd2ce97c0f5e206ad2069b05ed3f2e524a7c0eefaf4b89d89563a069bb992f25ea7e5cac8b1a4a7f7727a35903588914ad9d560ea3c96c31c8b23d7c28e0683bf883167a78a356af4122cf4aa5e20eced1322566ca0794195773346ce1579127c33d2a51d972f03cdb24518a32693d688c78b2af5494d6fe8b12a51b1f6e34432516bd2caacd2422d7b351920c14dd653222ca35e9595ac4f6b37f67c0f2e16240d9275103aca6a9908b68d7c325462b303d5b3c34b569e882595892ea60cd55a096318a4cd569547568b68af6cf0f))
(k 7 9 0x5c98ed52825071a28b672cf4bb8ab42a77f9eb2463a9297a97231452cad1b38b2abf459fca418c3993e354bdb2a4cd1b393b17f4588b28f2e53451d96cebd25a4f5162f5465a4a34f526c7ae85ed94576ce12aa52e6bdbad36930f)))
(k 7 11 0x46c34cb4a13945f55543e5e91822458a65277325f3b1561574758c0e82d10bbc6ea62d6ce5e855dfcc4ae687d9e062ea2ae8e22c55b1cb5b3c0e824fe531d2fe0bdb4aad5da3ace2f4b9d642aca3b1e0741093639a224cd12f6cf0f978b2a8481d065a145afa97671ca595a225a3142f507b5358c94bd8d433f94818ed1b2a4c54ea20b2d2d0fb39fda2bd29a1454b4f8cd31d56594a8957735ec0e3b09))))
(br 140
(br 132
(br 104
(k 8 12 0x2d36508587cd49eb145ea9ad52aa22c66a4d8f2317a2f63668c9addc41d9ec609db26ce9b13d5eaaf3e07555d1c55a7c6a94716d7a83b4858aacc963c540ca8b5e81d6d2bd55b046489e90f5b5e8b1106d54d852c8381c74b89238eac48ab249e92308342cf6ca4f5698a90f2ca87da64abd14d468a59ad06d54585897a7911d534b6476468d23a6a98d5ea0d26193152065c562cd14d4fe071d14d9e8ad4f62a92af5566d)
(k 7 14 0x51c546388a9b606ad0c7359034fd46bd1462f45ead24558e8b1525ea8e7e05e9b6c6a3a7c608276534f9b71a0c13aa7ed227d8e8b041a857aa39a860add4b296a322a9f8feb4aac4fcda44a0e06cd14943d1612d9fa0d4605358a5c2899a830ae23c22c5728cfd06a35eb54284c12dc5485b8186963ac526206b1518685469713154a0daa057e62bd51cfc25d2241841c542f46d41cc415d069751c0d92c5))
(k 6 9 0xb1142a30b3a8e1ec71062c4da19a83b4a1e43c9fa5c4582be559ece67e8351ae43699221d061066d4990f27a36b245e99e3590f97a0d16d1))
(k 8 15 0x39418e976a8ad46c25d5aa3918b8a4c5c52735053ca3315e863cbd6749b561e14fb2aa73112e0a7da6ee975185c6d32f25a8a9774ba8d070364c245ce764ed162769b1ac45ac6be1935d2cad5d9e1e18a14a6d3165259d3d15d40e5e9eda62ac9297230aed957a0d7d9d7a8b2feab9ac3e1243c5ce76af9514bcaf94956ac516c90895056ae52d259cbd4f46389daa8b14f6d2518a95d15dc4865ecb5db4cf4818abafa54b1529775742bf9719377458bd55da42d28bc196931eb2126c766c6e46524508b28b2d9ebea5a48b4cf498ab7472c62cb5d25f71ad96991e5c27b5f4d6d22cac78e79b988c12a331d78594a79f58eb7675ea2c5254228e0bf2e8b27d7aab87c264ad1)))))
(br 167
(br 128
(br 73
(k 8 12 0x374832430f23210f1186ad4285522d4549626b1627d094a7d62a19081bb332533f5ac461acd0792c56a2861229a19aa12fc3c87825ee6b15aa06422222536952e7edd868b525c3c879a4b7458e3226dbb3f54866a0d0f1ba87ccc1ecce48637734fb144a9734f818e6645c3556243738c89996c4fcb69f09f4a4d24c83c9b44d6e65b58aa4a594919a97a971199c35ba3749d898c96e7211520f34d3752a2d4dd0b53695a15dbbaf4fcd61ec11736681466a4354ac10d686b36965a53f27e5a53f419779988dd9cc5b9d2c5899a19c88ae71b5291b9fd556a156c118a2d6233f05058a7b8d85ab1583738c91d4a44a6c73f13ba99092ce2c67627b6797966e71b16246c8edceaa304b5478cd86ccdbad1)
(br 136
(k 8 12 0x2671b5d49d4768ac530e9984c96ac90b3da63ac514b47435894b25071951b35533f2a652e661bb3316b75177456283750f5b976d5119a2b1454d334d916c14a84650fa2b1553350a3334c1a59755153d0c2d9ec6064e074f6328e9729296a9cc67e1759ea6c2eaab6692927e5f690c9baa5e4a59a252cd2532fb48cdafb74377064f86ea635d064a5cc655d7c26d92354beb24ab3193f69c7857652b8a6eef4b99c348782ad6b1b18219a2355c3ec646c5ce369fad46ec3ce64fd3921a19aa511edd8d9192521f929b1aae7eb50b59e99ab49bb0f4189fb24bb85a61ab5648c5879ba9b0d239a7e19a35de48f2970d31aae66d1)
(br 80
(k 7 10 0x90b1414642c915f1ab0f90a2c6290d255921929521a9f8cd4f94d573318225499a7d9a21ac913eb9b157630435c34af93b46d2112e87eeca753459cc4fe1a3353e0799fb1576067a34d566ae48689fe0e42c945a0c4258a6a862b3cc95489fa73298684ee7f4d434cd053503199f916d514b868953552566b2642a3)
(k 8 14 0x236dd26b0f27e236dd1370fa9892b44878752ed6a55c86e6730dd8693e5493f233212523dc3da2830153299fb759e21f216aa8c21a6360820eced527ec58ca1e2a457e42d50aba5abf0d27a9f851d2d5f90c75924246893ec109fb9aa61832999a6c68c83b1aa68b6e89ac3c6a84fa0c9fa8d8b191a215673609334fc2556e87a7ca362b750a0dd5bb54d10b79fae64fd7354d336e997878a909986952dd1ba58c3d46c521a2669b15a6e8794fd8aa35488ea1a792a486aa68b15a6a8792973f62a8e42c93bd244944faf616a34aaecf1b68864a1e9f0b643d3ebb2f62be34c9592ab90890c3d6724a10f9094d1646c92807962d76d3252da1f214de1ea613f42e9c878bfa7e8e169575ba691ba649df4e9b09fa393d375253490aab99919062a6dba212c59aa7ea912e13fc1a5e321ab35a5822dab4d87c85473b))))
(br 134
(br 110
(br 129
(k 8 11 0x4bd4b1362c72fc5aac92a5ebea9615345095a2a04bbd76463344c91555cbc2ae5f25a0b248ea66494b4cbe82d1066da41078fa8951bbd2e66929330f25a94960da458e4b5d97c4433428f1b59649518e94ba08bfd2ca5d8ca58b5b1dd4bac54b0933459ac64608558cd920535caf454b25464756b51ece33c1e59eb93144fe2ac9ac84fdc45164688b246098db48c12f6a31da58b49e44ea8c19cc12e9478d0c14f8c128cb49e5937151e5f31)
(k 8 11 0x25ef71759a95398858652506cb639784fa2c97d8e47150157755ac46322a2d8c463a4442a6d31d54e62222c90c951e0c2936119b11369115a859d071951d8e52254cd129b2a9248a8a8b2c2baa4c255922982057b1917aa2b2506a391cfc8ea4a32464d943257aa317a5de3b4b9894b12ecd0799789791da8aa546bd29663c9f5de5e30460d759a205ef659494b0e5a5ca44a9ee4bd4b4d81455277040944eea151b26925741dc9751dd43052e306bb2f2a22acc94b929aeb3466963324a3a7e5f690c9126cd31ea39a31df2ea3bad7cb8a3abf864a6c648a8a6e3a63c793e474648c771bbd2e2333))
(br 104
(br 129
(k 8 13 0x119183358b6c90b4cbcc1c845b64a6c21c935a82f96a935e91d0ea4c8b52e2751f8a52e33131a6d934b121648da263211926b8e88d2d44863abd49c8c242c5242b99191121d4d0449250e935a85a55948646b909ca3a919e6b2b56789352c4866267c649996a22d5547643235e915117210f622e420c66d1ee966b24248462ec4ce265523144e6e267ad6b2793dd92830f227290ad6aa2c3219189d334ba9398ead49c96588a96964757545632232c10f28caf4272a597a42c917a30532555158c822d4b2164f1cce17a4e9832f0a545845a958321272c59414d8b5418592d4b9288c10553aad476870bd8a9823253a6b0ad22d7250532cdc2941464bd22a52c4dd054ac118223c1b8912d8fcf2b54992124691246cd272c90ea62d066687b05c62c7641964c5a6c2daef4b3cad6b2ab)
(k 8 15 0x2ac5d8bb11c8c2aeb62acd67302454ac9558c924576830609ac81b194b998b51aab791a4c5a4bfaab2111a41aee461762ec472306b559cc558ab245768350899aad192fecb8d18ef334feef2349d944199212128a0c31b165f3c91907723438790b7152a72107fb1c64419314fc61d068523a594ce6ad2e43234582966790a949c8835ad8c47414a83a599e43230a5ce4670c65135831a945dc37c793e9f945065dc830f2338cdc298c7733559333024c696b516b191619f9314a6662b460a973190c8d26bd0a5cfca5ce6c62a61072f52ec73902acbcab2aeca6960f26d8ce0c4d557634189a956a5d8d273f5a89fd54ad86b9fd2c6267f539084da0cab1575f306262c917d648675598f1e20d7f4fd2e6711))
(br 106
(k 8 12 0x11aa488d5ec8c146a4ce4a497b2154c641b49eaa4eec913f30642246b4cfc15f2aa8e93150ce2867f2164898a8cc10da1425551c5428f2f1933f2a92398c8632c50438154a73f51d2e221b4a59dc4183347b419654b51a84a5a7e147392972145c459252c90cfc4590763131454aa32483458b526cb1a5c2d74b26b67b18889b706839fa8e3219a4fd2f2966b90a2c16a508a141cfe329894913fb5b0f4b23a8590a8e46b9)
(k 8 14 0xab20741282c51764fd4605990a85035cb24264a933e320a98eb3d4644458d434125290c8c4a542154a14196f1949929049ca556c13244bca2d8491d2d9218216497d2d16c99082c34191b249ec742899e608b8915b0aad33358cc0d5a13f33e83111234fda7a598d9a93548d9e4d57b192b252e82c913e4fd6326a679355ec0e32484819d442a5290af6465ed692078d2225924225f033a9cb4b64a2c88820d2f3f45425d07235e93f2b2591234fcea5ad2d92a322222d9e4545acfc8898ec617a88b242225360d2e6622c64906a1242bd91823a8b1d921445062f2caaa892e1682ad1353e9354449add6b31981aad72cd))))
(br 110
(br 140
(br 129
(br 152
(k 8 13 0x15110e444666926a8aabb87136156c91990e26c2b4d224d6a548cc60a1d62152c951dd42a5622a59e1623328d8a1e48506667087ada4c459460cca321d06a95ecf4bdae623acf3245d511348b568ac46633c1369fc3b050e1758ab25475921e10e2fded5643cbdaac763249faad364182db444ab2443a0c325718daaee7670badc67aa282d6eb712eb6b8e95910b71514b8cd460ad2a8c76ee5c44450fb8d74326834506c4eb7f43ebb3518220ed2a8c774e5c4ac87522ee35d2ea606ff3516aa8c770f4b)
(k 8 12 0x40b462448141cfc26e4b3b09fac5833526aac9465ecb694d735883edcca324c182932985ecf423ac493ade5f5e8f2ea2f68a5ee762eb995c4304a652d073f14d5ecf646162cd162bd0c288b066a2c45ab3c2db3588b04a59730b568a0e7abd47864a0cb990621ec1288bd4fcd49acecfb7928a152cd33eea514b5d648e296830ce41dcd1e29655e8c9b9d89ec3c558ab4dcee4b67064963592989fa14912f44897a61e76b126a2760dd32b13490f52f0f5b4993b13f4aa7c2d33b70cf24ee7eb14d828ccdb0cfc518cf66cd448cf506c5))
(br 104
(k 7 9 0x16abd4448b10691915b9a4c4990646c8492f8da4ee616b3f02ae7e6741d8c8f670bd9187f21d0607941d8c48c8d161826d23a4fd0eb549a3c46d0fb391b558bd04fa36b588a6d0616c978c77b42459d5b1b498aec6e4731)
(k 8 12 0x28c24f5e8f126518a33e97347d9c16d0e5181a5627727d26c52d65165291a761454465363060a3cc5cbc8d3f3f173bdac65ec60c8d634f8498b55749fd8c467e28c0c7732c71160a4c062d74f260dcc28d8d26a90c10c1b3d8d269f87cd423673b99671068f0e79b2b6319067db18bca626727e7d918b39e44184a6ce6320cfa20d1f6314b369a360d4b2633da2c8d1652cb52968ed1488a5e0ec6720ece56caddb48347858aa58a2536716794a5e2325f5b20cfb6327a628b720ece4f45155a21cb761e1f310b5b1cbeba2baa930497c566b7349887ac45b81fc3cc45884767f095c94c58c872c851628179527d458478b1d2cfa814c5119fa0d46bd)))
(br 146
(br 114
(k 5 6 0xb3aac4590322c66a4d62d10aacce762aa53133498b151e2d7b29)
(br 132
(k 8 12 0x11d0b9a4c8343946d515328e3061e9da8b73498b392711111b18c4d16a6a19e8bdac6939785f21e17d920b2c650aba2eab9286a653167b183ed8d1618588cf545a9a0d46bd142c58499a47fb396958d7b9781ce76c901fd07679ea2c3697a933c98d5a50f0a3dcd277b25f63438a166b445954d1a31d9ea462ac8d8a3ae91b576aa2449f146c9b4e1e760a951cc451b1465ca564e3427d7a5a57b122d102f71769418ba8ae83519e59371246558c562d0610662a446dc385c452df75e83b3d8e5f03)
(br 138
(k 8 13 0x16397ca44c4f2c92635312651916444c92c6ea21f6312773b39119ed2412349588bd07918262d26e213f7143eb2b1988b10c599d64b8942aad045192f338b11512a93aa30e2aea3515440b16e279accc5922eac3d54b4dcc556d3631750f245e1ed33b060a46e25a593332b265e662f67b0f88c0c9e93da49499489317340d63672072f988c5cf421d061719ed2541b98b4d05292c9630cf0323d9c66d543a267111410f33158b24576669dca49e881aacb1a0691a2d63492a94117a399061aa9149d8c5c56a87c8c326caa0c0ea2d1)
(k 8 11 0x5455299b44335a365062cf4b18a364917675485167aa98dd2460973588872c5165a4b3d448b518b12a6a39988703c8ed7549916b18daf4b3a66326922ab1ba087946c58b048d96756552156b3ac423e1e8760da42a6ea5cd77b3ab35198c0cb18aeca42c526c15e88b688c525260af40333cd6662d1999550b4dce62326aa30f8ba8951172b51a7b2aa369b1cbc5c88757662335512cf5d9ec3cae983878cd1f551576e63352fb49752e35d09daec3c2ad8369cb8545076925e588cd4bd0773bbcce0711))))
(br 152
(br 138
(k 8 13 0x1874cc679820c39e46949aa6c14fcd427c4a98ce6254b1999674581e6928495461d826306733099bfacf53499671753c93f31641dd4ab33064c24b09e58a2127d13f41ae4aba351af4b38675593d0b4d9e372f4191b17b439222b1695a98d2630f3f59ea60cc26c66b10673d99b446899243d462f4b2a22c921ca3b38d1424b99e827593559790f17a97a0c155734a8a49937358aac2657a5565e1929b17544592ab4aec4ce304b4c445e9822f4b9519495a5637518a5551d678418bd7b6710658947608830b9418bd7b2f3e8b1055a0a1ec10a4cec9958b1487ad231532175a3df612bd4988e90eb92c427e2206d3ce1d7358b141b90f9d85b5cc43c3d3e2c45890e9b55b0443d4628efe5465e5fd823169b0f22e8ccb4cbc4ba1ea3bab26b303)
(k 8 14 0x515535d5eca449859e1e935e96720caaa4da221c2f68b67a99450bd1feeaa2ab4a098b5507d554f24ab26071b21e1470fa48a8a8e065743271a516e303978b8a074510f5ed7697232665b85e8a3a1e75565a27913368855b44cf81ae45e93343da240c2070f3cb46b2346535d0d1b8820da223681b474a79aada56a4d4aca6620699a7ee22f50364d75821935d2ba68dcd5329651862d56d30384c442f56240d721271b0aa3ca969fccc548b12f4f3036882c430a571b0316b3f29733609032f45e8870692056a62ac606c11756749eaeb659f8c6d2e924f4852d44f4f2588419e546c581aa6d2297494cc17a939a8b3c6e9373146b9841b3d7234462d569564867ae44ab24bd548b4dd5672ea43f5a9fe1cd160c0ea31d))
(k 8 13 0x13b17a99a3749132ba9235cdaa2665cd238ddc4bacd6922d38513293a0b442c5411526ad469246c23f1b032c74917599a365ea9231b1b5d58981d45a2526531d292b386492787a9969819595040c55297b6381c6e5e2c6d1948c517aa4a07512922aacd81d0440c40d73bad9caf91bb9a3f1a5261ed18ec243153e2c45cb348ab160623a8aaf4aa8978ec0c8ea2a2971d81f0d4611d175b3d8d5368c6c27c47b454b2a3558ecfc574615736397824e373f173758ec0d6a54c23cc0b16eb7334e315675e6eb632a71b08b29268c26c6424b38cd456f3350992e62a66c0c2d53642516d1ba89aaf6a31d0d1212bdaeca61e2a243c975cdbb17a0f2534ba8e2a8f2a246c51c3d7347e2c5d51b2856a2b243cafa0c81dcf0a59668558f251ae45caf440ee6dd9468f023b1a862b79081ae58166824c835ea0697207738ab166711))))
(br 140
(br 104
(k 8 14 0xc910ebb20c9308b398b54983dcf52f41d8c9ea5e90c8c9f93f67862adcb12cec90c6bb2ac33cbdb39493ba0c182ab318a59066d2a4913ba4ee61aabd11614d4d67aa1559ccb493f368f683055ded69368b73152293b1847692c6a4458c62dc65e9fda46a82f6977f9ac86460ab8aab2b122ac913d8a939928ab22a831718aa4a27b15a6ec4ce19a8d16536cf526bd18a4ff1a5d6f71d81c24b3aba58e7213d9c9b406dd3d2d26167a59b507639f88eaac933249893d9f8f667a0e06496d240c9aa06c10511ed062f459e971d81cc61f11)
(k 8 11 0x474fb0327a928a35962abd10345aaa4959b26aa9337553585ea6a510bd9aaa54224a9aaf49ac0cfacd10a28e2a0838ab06a348d162144fd0f4184f5073f51c455252ccd1076327e55643230a11ad2e2842a832a5caf3f07a0ae1fcfcaa0fcda8b41a8d7ad50a99d8a927d2626a4847b4ca0c4d506cf1329d946b18189e943210952893f28bb1106a951af4a2a42485064745868aa92775951c0d920c19a841d167e4fd4984aa48e8a1106a9a2858a5cbb050a0e7ea38a935146b184af419cc1b993f5e825d26ad28a5c454d966abd84c85aac5))
(br 104
(br 146
(k 8 13 0x50c3caf95f9d942c90d5225415ab94b483d937879d89d242b4af40b69bc38316d38722a55deee73b399732d2bd4193b276116bd97da6062e6bd13dadaa62eee6731422e73db4a6261cb9d1eb6838785756387cd5312c6103b8e1c316e363b4cbe4709052cbed2b1a425a559394aca0d3b8183952fb4c54a3827d6a51d5787b9a0721a08b1c5411a5ec0e5f6905e9cee654d164ee0721098a6d53ba852cbd21b4ccd9213e2c235d9c8bb18bb26ea663185162ada2ec661ea62d44faeee67309b349562946ac5531d78ab3d89eae69f54eb68305e96387ada2a21cbaad2b1aae8226c61716ab0cdb8ab397998c5d9d5998c0e1f11)
(k 8 12 0x9d19dcc50a0c41aa699d7c99c3c242a9cf4ba906a9a0715648bb20e1e2ab21324a58ad29a50af6433591c244e8c98a82aa7727eba55569b3c6c4e53f0ce7ab3d4c27b5513daaa0c97b262a2babad5459c75bad2e3b035a96730ebb0b54f8b53c85b439768315d4e57a1595ad74b5ce63a26cc2ac4c28cf67179baa733d8ac0e1e1375d2c44eeeb3d09d6496226cb18e975576b26057540c4559265d6b5d9ec3c139bee3d77baaba18f5a8c7aeeb5badc4326ef5d8ed2e6711))
(k 6 11 0x2f422ab4d4e1f111312c57a1473566891cd42e4b15eb561e07d4ad4c4c6a61a552a30bb20ee60f38744498aeea621f5351c8461e7616c830ac98d36972b2a3b4860e5e2a68aa391c0d9309282e5))))))
(br 173
(br 134
(br 73
(k 8 15 0x88cfe8f19064e42a98cab420d4748d4a4647516a2976350ca53e0832d652107038caa4c156b34a48b2a93476093104fc66634b48e062324465e5851998d1c44632445199785aa0e53639fb749392f9fa0605eda6ce27d779ca8e14b11939691ba91093e04d7c450eb59fd8ce188ccc4b3a33299fc0d064fc5293f888a519d1c272b590a4f53af8bad55212ca5951190d1d270911e456b36aa0675ac468f3f2720da8b11663ce65e9391137434f654465f410b588c667f6355897d5419abaad6234719a07527e22795ac9cbfaaa157652f311a3c84888b4aeb11233a79797d1baae965bae9e5228eb54a4c0a23199c8cd2442535d51e22b593d8c15eb590866ad6522637f0ad98d9c9cddc9899abd8cc0e9658c5fe9721296129b1e9e7a52eef032524f46acc7024a531b2c9e46d1)
(br 129
(k 8 15 0x262dd2424c5ba48498b74b78725c949316e8c919b51e62dd2d8c95652f3f064dd5a23265225268b264226b7f5d44a592ad17a648bd9ab741ad921b56ed18cd2ca5a62b194927b63cb8d10d19e9acc6a434bc38a515ebd14b98a8ac9bbc8c2eaa2cc5ba272648a3cc5ba4d42559243cc529cd96c979f82dd6a4c4274f7291332164b4417564c6662dda5a6c3467a336ee1194841aec6d19edff0e192131bec84795bb444666acd119988c91319082469b313cadda24a45c6333566e9cf7282171a6b466216f3d16aa097f98b4653672324666a0d62ea3db245aadcf2d19886b3365377a5888cc4504c9c6a720bad2ec6c3b366b190d64e50e035da74f6366ca67e05a5336127f112f59a9cc6417aa2d2e320b5a5da519455a331282665750a5ccd2c6482bddd7b8768c868e83)
(br 65
(k 8 16 0x4fc9c2434934f11e1cfc37464a7e4e37519242344f2c99f9cc5253e23264d24af24f119fd2c1e59221dba48449da27921f863241bb59689e4e75304763e96232dd06ed12727be3c464ad668d65552f4e71e1bac9222d11fd2e7e24f4b91872b24c0a22c7b340fedd648a11bb11669a22ce7bcbf1e9f08891d9ab4a8a0d12ac456a142b3b747e3444465f193df1f3fb1aac4e63227ad128a44549d1d7ca2b764e25f55066ce6238737497a4e344b24d9296eb267e2e41fb44669131925290b4e93819c4b2723f689747933512574ad52b24394516c2c993b769606d1fc46d14bc6883f6e9ac2f565445a279050d945cc44da112bd3f9112f4ee192679b55ecdb18c382f58390e1e7e5dc485a3875a55f93b249f8cd93b76a652c28acd4f4d615356d941cb9ea83c7c0dfe4387090d959a1219ea63812a76568c9e468b)
(k 8 12 0x1112928896c222afc9d9206d2dabf276ea2c2bd2e10e304c919289b0a32dd24e46494cfd27c2911acb449c82659b293de7f8f5582f52e08f27afb24dd0d1648956ea6ea67305549dba1b4bd6885264f63118bd8c993b74d16398703394cb62c78719b7f11c9d3e2bebd2eb655245d549cb949bbd8c9493dc0941b2e1ca49711b198dff2e526ee2ff77a59651659889eb342be7aa0b47037fc3c846495eaf86d57cafaf414b90b25a2afc081b75f4b51463cf43467b291ba64cc6ca2c2dda4c9d1723))))
(br 110
(br 140
(br 129
(k 8 13 0x60cd4a2e84da1b50fbade49ea9619345d084d4da87e1ccf182b116233d2ac9bacc417a6d0ad64dd66228a16f0f3b92d9c4381d68e3f6288a96b31688344ea4ccc53b088a542eac6623f64860cd4c519b9f98126aa6d2d3fc383cda5814fe8f314fa6c2369a30430622c5288a5898e1eeac1182c53a99526a9926b3b2ce4d5673eb343355ad10879a49fe1e760ee9143d32c55889931487d9c446629a90f4b21e43ce73d5ea4c334bd9a852cd63c99b3562ace122cf1325caf45499e0d2a95e8c53244d552bda59ac16b4b678b4aa4732e49a96b4b5e9e42d59e102a95ea1e6283)
(br 73
(k 8 13 0x344b393f4784ed6b35304d131a4fe8abd98ab4b38d1458b2a76676393b15d5ac467f472ce3b8b3af58f0f06d5ea921171bbf897d75150bdbdd2c5a9231bb8c8c9a9a217b0f51ed208dddcd6236d198ab45ec3cee51c4ed479ae1ca4c3d3e1a29127c25ebdaec3d8f7313e0b555e9e7e25f5d18e88aca4be2b3525e2eb352da1a24acd5573bd3cfef21224f49139aac6897a8318e1cd7b0f26a2febd94a7e7d2524fcc7558bd41a1e6b1a25b4d160812c6e871cd7a8fb3846f526916e418a92c6babd22b350b7a58a941cfc8794b4d567c384a5529f34b1d8b63)
(k 7 12 0x87a7c4550f9db1c979754faac878ee9fa76012311bacd6773f5dc346369fb1e3453f9dd9d57630d127e9231ccba7d7a14b36abebd05cdeeef4945c8cb38b496b3f08d11b1aec7676696ad18893f06b6886b64d8c54b1692214b52123c888b1e44d8d319ea2d7a83)))
(br 146
(k 8 14 0x4bee6a9cc41273bb1a5f290d666b1c2f4b1989232ab3b64c0c12939d8d039d941524a4d4c5aa4c9dc0c5c69240c9398dd56208928682b166858d67b4a4e5e62411f89449937124659c8fc4848e545e9ab81b8d24b4993419eb442dc4ee06b168b944c5a20f35339862d250625ed125e2f67630b634198791a7c97ac691b1d5657d0f2764eeea5550fa486393d3257b5f43ea6730c6a1f67938bd0b2af5699ed26c62f42f4f349a9a0d234585297b3d48cc3acf3b81881b14345aac1066e1c5d4fa521a32f097d36927909f68b354a6ab1ca39858790f10f43d1e7a43c833465ebd49c243990600dccb2739a7c4190fa9a2c978895aa122cf2f87a4d7a0ff6309f3267769326506c6163b39cc4fa4e760b541d8e8f1543c43cb643d162ac9dd649d96ab13989aa93732c7672b35341c9da222a2de1c1925bc3d9e0711)
(br 152
(br 138
(k 8 11 0xc513e55cd421e55c396ebd212c709f2d81cd5627cb6354db44133274bc2932768c3d3e4d49ac9c1552ac75584d64e9f41868d1c5e82b68aee77135c3a5ea3a7c4265e3452ac749dcc6a9094989f31eb216cbf9375f2be930f243a0ecf53182222c59e8b92c25d53f4db06b20a3c3eea9b2ceac8aaa7e68a6e7695648879a3670ce19d064249949cf57a46c68d2417a68d1ed230f4787dd46498a32464df67e43da29b1874f92e1822658b4787a4d6303)
(k 8 12 0x19727ac727aa5863c3e5f29087af70218f0fb2c6c2f42930f97c6d263445ea4cee21e43d7118c6c979cd8f732362a4939ed4c24d5a2caa5aa95352d93032925fe0643c5ed25032076114d556f687b46962f74924e2ee5c74f9549d765f2313d879a29a860a44344f2b59f841b449309aad47393a7ee657445c9caca7b3f0939ec26a60c546ed22f43a8bd41b44f219e835cad4324a3b2e9f4db0461c87b38bd9e8c924569a5c260711))
(k 8 13 0x2b36393a47492e2c485e9938b313551d8bd40cce224994988f285aa2078509799c81c6d3293a0891b54931aaa12478b26b67a4b44292b9a0c5e8c72c6bd8d85354ac72f61e93978bd276aaaad731674fecaa4959534a6af56517b49b1ae6839386d2ac0d6d127f63b2a0c87868d74b0cfec69394c24cf96a58cc51239f2d636296106d187d7487c265217a4faac5eae62d4d127ec683055a1f63b3a7e20d0f4fa4e5f11))))
(br 140
(k 8 14 0x49458c546051652d23819215cc9aace4d6ab0341b34908369529a95548e425559a8b41b5426467c866a1351e4d231c9fc3ac5264844954581a6d92152831825498720c8d8494d2b44baf42da1ec78aa4daac505e65e830bd50c8d161626093136ad42ceb536a0d2606d52542ab13b55dcc3354227d7a272a4e5c52672296af594b1af7499addd17230cda5a46325370325e4bed217b03988c3cd49ac8646324d53d88ab24b9916d51421f92128f3d21e060fd3f55af4da29b034fd2367a0c20d2319aab9a95f2ad3927c36ab56218e8d6a88d0c1314936905597cc1a3c8420cee169b2d1d399e8cd469b57a93848a3a1e8d9359faac8ddcc4e45acf67e2733f6784fc6ee64fc7bb1a0c9c860cd43366b3f4e6d259c58e7b3f07559e3652d939f9ec4fb056a9305a8b5d54b59caf41ed0f94b367a92c0e22d1)
(k 8 14 0x90d4d0f135498af4f44f6a681c55928792131405d45cbc46d4b45c8506d591c248a9155593d13faa9d4314bdaa82eb16969f5a887a0c930b543cba49d15559354550626a2e97ab549a7ee613956567aa94727ab3d5526b501756ad59eb26a61395ec3c24cea08fa5af506b509ea0d6a33641d9d921871e4c9bad1e1f1581c4419a9304854b3d2aa46a8ad549c3c20c731699dc0d36c9849417287320ca9d7d0f16a1ad1697c8c206835ab944ed162777322cab3993b818b1aa7655cd03418b28bda4a2c51ca397fa4b1f5345956732922a6c1a2d7a83878526aa8b08b9cb342f7779a858b367359197a4855dc50fbd94db1cbe47092c697a420a25ca7cba8ac9e5275393a0616a4bed31520655ad321a0890abe8b13d59e2a5ce4216b154868e2ae4e7312fb18a3c864e8330f03648a0d9d272ce45aa627ee74787c45a325))))
(br 128
(br 73
(br 185
(k 8 12 0x14558b7428add2e82e98d3ec5096a7c5a9ba4b53ea9628568a51d8c69508c96e5a0b45a8f2370a23a87e1e9f60cd42c54d2959a5d43266d17e1e175589e56b312958a09f5ae5c2d50f4fa95832107d4d43e94b2d5a84b54d52c3c5283c9cc298793ba965aa115f58ad58a304224ea2bb214f6beb56a80a628d343caad42a5668669952d83d9a6c72d2ba9886689952c465b4b02dd4d4a16b4b98c6c0bd63968a506752aae360dcd5099ca83d99e9aa587cbdbac70cda594b19a52d556a314236cd559b414c595a956c18c863b551d2a62ab3d2d284d365e29a3717c779dc6dbad1)
(br 169
(k 7 12 0x2c4c521266806763a96be41b3457f16299853bb165aa1127c591b26371418263276aa24608a56698b3ba58c135419ac7236d144a96beb502c25ab0452b1c5a8ef4641d2e5a1a2838db7429ac51ba2995ac19a8cd29ac52c2c1909274b449dbbc994d8f0f)
(br 177
(k 8 13 0x31c94b345ab44c11425ab54615425aa941ec54b345ab467e18eb56087706954cb5ba18f291a2b50c4ca54d63cb54a2d51d277276ae8c46dba375751bac50d16e975626b00a935b752ac50b561d2ac19a8304cd94a946094aa39299393d2059397e8c6b63c3c358c601fc467e285ba2854ac76680d727a58ad969b42d5122d632c7608609ac14d4a31c6b60c9c6e911668102618894d6b3f68aac044a956acd3161a06690f3f5ac45a283)
(k 8 13 0x31d8a37463a2d0916a29cfdab4b11943d5fb29293549096a88b446a9ba1295299cda0cedd2d6ea19d32c10fa4a4da0fb29ba9894fd2924f114b6becda58afa1f65086dd59a1ec25a2d824b5191e4b50f62a4ee1f6289ea53650ee5967e98a4f1163d2c9f95fb2863c3e36374c12cb212363753db28c521acd88ca422d8262cb697bb1d8a3c3c63a1b5f25227e66d05195592149d3faf92787d94668d53362221f2113f66b1eca3165a2333f13f66aac4458f0fddc6c66aca29b651aa66c44da19aab232304d194ad6ea21ac118e0528e652ab86b345096ad5af88725b2935450a948892996f24b4a338d62d2ca63443165a447673f2426385ad563618edd98cbc6885319d8e4452d588a127e35476b52dd7c4b68e1a33d1a3419386099a555314a5bb1119b2d9faaf1793))))
(br 81
(br 65
(k 7 11 0x292d513f2dccf6685d6aa2c1924b1923f9f862983c39aa0cf348fd933f368b707e0961fcb4ea4a67e67b25164fccd27ed50a9b07af938b19ee960fc4bf37839fb24ef0d01eec73f9687b1d43d9a592a9)
(k 8 14 0x13f24e3567e5324e4bd199f9ac93896b167f930c933e4e9f93f54f1627f191ba2773f8cedcd787098b24f61aa64a2466992dd064c34b59e84aad6321a4354b21f449ec2d5aa05f212e294b1d92771f8b532466992a9192c70b16e875648dd0d534b24668b258c516ad521a90896e149ee8e62c9298628816a992270c9368c931dba3f1aa2333f649ec12c62ced5231c375524b1fb3c668d50d51fb3e3231cb118e50b3dba4a4cf0a227ea9679a5920b12d63864aa464942c72ea1a25ac72923267e32464cb58e5d4343f6335d2c6a867b14325ba1ad8b4954828f8b68d926acc4a49422126ba5b3e4218cc594d11b56067976526ba582318c533066b9397c3d9dd8f0f))
(br 65
(k 8 13 0x668cd32481398175584f32d36b2427b3f88b36c70d0b5b997366a7c3343353fb187eb588b44315421aa285926d8683db25523148568aec51423a954dc38326d2a519add1722433d51592cf938cd29219b0d888cd3546ad242a68b112ca12c90a2b267a5951166b740d7452aaa2cbc84c85922230d21215a8942c859b2d9f8a519266b7494941529baa6d2c448d152cbc4f6d268a96cf04a5932d86888e352235488a441932d869b6d225e2832f96952c90c996b368b3fb184c593210a525add649e48892196b34a4a5a2844859b2d5cb3ea68b)
(br 57
(k 7 13 0xcfceea65305ab264e0bdcc52a68b2496ad67643c31a5a1ab219db24d21aab5428c90f23249f4652ac550dcc19e6b87864c850f0a288ec9af8c93561e53a9a2c64982978c1938d19d93f19a95222d131c1a5a33b35864e5e3764ec1093a549f648a527d9b210cd37636064c96373b34813b745ac9e22d10610d2c3cb65e3243065aad10ab506996982dd93b1ee6ab)
(k 8 12 0x27cd50d212b2d2db2409534b54f61fd7c3561e2e6c550d3418b4b408d10d5102a5a5c84f612d4a92d90dcc4858b4b4fcec52c16252b365b5f5085b2623a9499dd2c19a51c993110d989d4f649d9f5f648324d16ed4b250c188942d587a2c2559210d64d2c192531926ba5835b1e1e310d65261a2252d5261e69458649ba375222459ac712a9e98727a9de4866e1466d8425b3f64cf7970d0489adba2459a374cd688324ba6511c4899a528cd5a94ca5a5e3754b9384edd65bcb868c430411d3add3358e304cd6881ac8e2994b93f246486b60d24b48c13368a3358f2d869a5560a563b74c91bb0f13d6484f65add879a41e4cd648c943cd253046b1431696c916b3bb983165b0f23a6a8a5314f24c52ac934aeea663)))))
(br 134
(br 165
(br 129
(k 8 13 0x64cb42b55664ca48c94190985304a0a233f96860ddd692ba0caaacc9b0e355b3f94b345aa325a4caa3b4d28e5363b41908a3d345a83cad6d213641ad46b64c44559920fe795ac746496b5863a4669b21988485065d13641a1c275566b1579b05d446ad5586b64ec42de324c4e5485923343a9ad566715a64aa4334bd8c8a521ccd5a8870cd33a0c334913a9ad569394b4432582b0975325a2535751836116ad18e888d1c60c74a2a3abd28ac98c8315025866231632c9594648c9b0d041368cd1cea232bd418bcb529b263610994a98b1964c465add)
(br 169
(k 6 10 0x98af49ec456a4f53161cc164c84a68d188911a28d1374b09a988b2663271826e84c5aab50dd88ea5723769222c4c6426ea6c2a5362229898da4a6dbaa32625304ca8e622c33131b496ea0d932d)
(br 177
(k 8 11 0x62a85491565185ab4527110c566cb44a45dc9d7a24e2303e88dbaab888a2b344a6faa3cfc8c8cd0958c88d56dd968d51aa32488c65ba235182bad19397996c442f3116066a1a65b190cd3774225acd3485f6bb1168ca527a31a367cd16e87e1823067ebd0fb11044593196ecb5561933f0c9b084b593613b82237164cb632dd51911063c45a33f094b454255b042233f948770d31996b75266b0cae8c6d376221818cc444467f3d8e81578d19c811a264d76233f948c0ca5491a214d5ab46bb119388891166cfcc291118b41b09612ef118cb765a83)
(k 8 12 0x3707d9ac525a44652dd0699492d8c8c1569310f269242a52ea51e22cd688c52c28cb7477a31563358a4a433622b52529394757e42ab1478894d90c65a253121689ba8c8c53065a0c1558989e56ad10c13ca5add88a6c9f8c525a891926d6a82224c5113cdc65ac923228eafcfe224851117264cc464b765ad54d82b5933f26226321458bfdacbc8b59edc4beada5aee34796890a22b5136258c6c925a4c488cb5122631132b2d368508a9204348da3f41ae4f7199fb5488a5217ac922264a26c22141e59207964cb52b114d8a3a3b11262889312f41d53a66c45932d8cb7746a3))))
(br 159
(br 85
(k 8 12 0x235a2531818ce8c394a3c45ba555a38b088b348e5d82d622dd05156622d1398dd334bb1f94d1ca31a48a2d9311d5e0c1ba6735897a3ad14d897b24aaa5a555238d0871a2cd41856b34c637443b44b6b511d1932d6e9a369c5c0c20644507192522d4c796ab59a4441a5824a5936112d889263189312a63c58f721d0689182033c459a633485f2226098c462d25cb04489a40fcc681a74d63242d622cd41c65ba2f4304cdc68936382aba39a9ba835ac4416a5994c0da363)
(br 175
(k 7 11 0x464a487c6e89eac26b648969936101fb24d31141e2c46445632dd2582628894743c65ba4b1188cb742c8f6514d61526ec654541b247f6b0f62f4a12987b0d5648c996a6ed61ecaaa8e5bc59811296ed948897a2de2d279316a487121935dd58e619e6aae42da42bd28ac4921516d6c94592123b1906ae5b19c092d52642c91498cd3403f96e259262896b251d6ec454783)
(br 195
(k 7 11 0x90cb42aa56b34d18c8cd6e92d2532f2bb1164a2c68aec44555094cbe5a88d654d1f86492c2324b6e88c968596488532632444648a7196a89b193196e8ff064b5552338319219319c1b74b6a3060f1ac9369222d412267c5b25360875a9929b3065184cb0631b2536dd2d91132497a8225e3f64b444bd928eb7425b59d884750e15b2966c6456592ddc6dad0703)
(k 8 14 0xa0a3b030d14095a29a8128296ab74f6322220497d55922d38925e446d2816e92915597c84b1aaaa2c465b830888c996a6c5089b62ce5192dd88e0d460c997a6c2d56e0f24a8fd9216ad13752651e2e061bb4925298cb4636c3111118c864cb4648bda3c65bb6b1159783f19341949291938d9695d18d43c6442a32444595165acd0875ea3a28c51cb42628ca8f1a4c541a28fd92ddb5c0c40ca0cb65e4bc5a607290d52f63233466946dd64cb6c2252a0a5b614644659ab92d224d6ad101fa32a39684cda59a344cd23240a8d6add88d8c6469207e790795b9cc5159a8b0cf62864c65baa388e0d079b))))
(br 147
(k 7 10 0x106cd1a3811a31128aa4949aa8b492167cf54530641a8ca2d4ebec93062a731c3851b26be4f5116691572cb426d160e5c44d135aaec61a2ab0444c9afa553753398ae96c732d2a6a92a2a2c438f7335175319a1699ab455763418445aa9b30626c8bc396c28ac933d160bd2c72f88993af3ba0d46dd)
(k 8 11 0x4b536a340c4d466cb4222cd96c0eee83119486f62636519288c84c49364c463c5cb4486ca4c45ac852dc5a4f275f121688464d61ad196ecc6064654940c8c95a0838892a890da47c65bb2db1aac051b75372dc9a061923253703155a68dd968689bb5513294b26065bc3896b5f6b14162e064b707870ea5e94114188b743db26062d315222d503f28ea2ddf3628281d7b765b634193d0a0c0e2a1b582ad282aa88caf6c62aa9390921326b1d54326d251ef60c635b1ec74181b4460919b1993182505128cd8e5a32ec2b24306824b6228918217435b1c9564a6c57460da682d181b75572f))))
(br 110
(br 140
(br 129
(br 157
(k 7 10 0x1a67ec917b26d9224ac95348f87036af4c9118c94d8bd498b169cb5536622ea4cab4628a39fb265b4b3565d41166d649a65a4fc9fdb421f029fcc421cbe324f623d186488c649f4455a26491d361826731aa298ead0cd4a9114eb244c963a0a44d6ab)
(k 8 13 0x1628966a138529abab12932d633eea1acbda6aa45c6821454cab45157b0fa68a6aeb512d2c10ca3c982b58ecc4107651454cd355a1136b022a0cd662d95925c45898b9f31d5116bd38c9304ba183755ae344459e5e8bd12ac93fd963b2d0335179942696b18476ca8ad44546d74503d628a8c754dca94da2d2e6214683106930a3b2b2423aca5aaac5e84a895d3aac8e2234b20eca2316b51883131a5a8d7a52c69588f4588ab6483b1ac1d8d71d29631a0d7a8b96d1cc397560d5619ba75a449ad6960b0a236b41e6ca68c6a0ed78729a1a428a36a2cbe2328aba9ac64a0ec6ab2ea2e8bae35461071123b755ad2e5a0b50c896a3f5182a47abd43e6d076b23a23a3d6285d0baa35a6ea223472ea96dc45d6d31d5ad2e633f))
(br 81
(k 8 12 0x7962a6419e812c65a2961134b41d8c5b87741e8e92296b70b6354c1c74c996e1c4488196a0e7ea90a392da5ac4fa10e3bcfd0f08bb684bc3d2e620bb3f19383060663092d6c3cb43e4b4649870f976c74b088cfd925b3594b2c6a5a2c9885d2d477cd86365a5d2d696c1888d2ec73f41af41332d336220be319882b4c996d2c356239360d364fd3b43c01f4092e5a4b46208196e1cbb4b27616e7f8308ee1cba0eec987d8cd6c7)
(br 73
(k 8 13 0x2d40d34ba3896d1c5ed2e1f3521ec727e6068e26347b282cab431cd34726b0f15f0d3313392d06d5ecc55a2dabd8788e97a32ca9f8fa628b54b47d15263b16969b17a9f8c12f55a18d0f10f948c79fd2cfa085264d32d0ee5bcfc4d4d297869a3c3d8a174b50beab2530f21e2bb4b948ab9f9f44631c9118e31d7535f1bde8a2ab491d3974258c515854b1c910fa7c3057a245a219c9163aac12d54b142e93ec19a82a69633a7d8f0f3589fa92a93442d50ebd41d8c6891bb88b52445e9a248aaec62128d841a7e5b710bd41909083849ada363099638bdae89f31c41af69a32b695d4cbdee930f9785ec74988c119a6098e4fdd66b0f10fa6a760ab5ad8c20f2b0f9ac6c4d68a16230a23355a98f2da585ec3c0b26933b1c9692da691521f634b65e0913526a96d3484a2a968c32fb48c73467a3d2c684d068f73)
(k 8 12 0x1b42e91128abd23d2c8887d5e860cb68f0f192514da4b45d12d268c15e91e9631f1151e1e6b2da13e63b34d21b40dcda7b12a66a2c34ab296964444c19f9f4464b466e04d11f48fb983053e64a74910913497a3725aa092d9792da59fcd6ab06d9d85ea5a2d263e9e233f18e31e5268834985119fced5631c6892d16f3e3270f3b0bdcb97b17a68d8d2d2eb1b9daaee67310fcab0e2aeee2d46888c5a9452d446ab0f417a5d1ae7a66a2e7e292a90b588b44a5aaee605acfe22b932401191d6b3f88b444bf1ebd17a5585d226963341231166aacb49234b9fa2ec683))))
(br 146
(br 147
(k 7 13 0x16a5b43a6c8791d0d631cd166c45576310e35807ba4b04d13253e304c94458f73559871a2b100d65f110c667c258e72931077199ada3734d9cca991b1cee64448d8e77308898da36355868a133d3345253d516be043da27f9ec2511d799f8319266d4d16832120c70f1acb29651cc1fd45a9ebcee835e81de5ea2c3d8ea3)
(br 157
(k 7 11 0xd12c7290a4aeaabb196354c61ee60893255773b1b1c5849b225930396c441a26d27a68d255616968a6caa97a1936968d7ea60911b4d6155a0b25365557b62c9b2de1c556ea4c51136888da4b4d0692ab818ab0b6c397b2ea3469363559cc88834d24506f6b1e25a293b9c5481868a5f030d61a35306364c0d365bc3863a6ebe1ccaaa8e12263dec4898f631991b1cb7b2da4ee709)
(k 8 12 0x2c5934917a58cc49e951516922e75198c7440cbda288343c28a838e89387dce7b0903c90e9b878689154b4d666aaec65cc2f48ab4557634182e74968c5456726506c69686987c44688cd638a2912875ec252610f57d92c707f0f61e41af547470ab1576363873195ba852af4c7b1a4c5ea8e1e0d7a0ec65661f3d0ab64a1f490b9975d7ad2abb1d06064c411293b9b1c58d062aa5593793033d06d36349b4419331a88c9089326e2aba0c0e2a40c14b4763831ee7472d8bd0a5b9805f73c999f0ec787a4c0eec72f61ea32e631b7381903c38b4b445354b03b1a0e132f)))
(br 152
(br 142
(k 7 10 0x52c52eea25b4b4acfc1825b49860dd468c56f6344ab05ac6e6a68a4e97730bd4192d5461e156d1bd87b2d2ab10e8329bb7060c56eb7bb98b4a362af12172b5546eb8b5ae7e058a6d8231e5a471a25a552968ad345825d1994b5725cd3db4ad697032c22d25d2d45855226cad5ca92171d1a6d4d587532da5854439d84b773068e3569b9abe1745cad2b5a5a6c52cf243a0e3753)
(br 136
(br 129
(k 7 11 0xc127ea5b3c2e6ca2e56a146c527a8aaf4688cf5cad50631ca59619fb3d2355296336956449f99b9d9cd65ae93b31b3f27e4ed3fd89446367e678a89f9cd650839fa967706252d3b0c6ba296c74aa6e5ac92baa48c1172b5a5c3c2d3738a89b1073d968ab5ac3cd2c8e0c7304ce419929bc88c94fc5589564cb6ca5a4529e452ae56b47)
(k 8 11 0x14b0ba5aaf462ecac71295a8c5b086396b3d3444618e87d553f0ba3456a1b494a12c54fd2d364fcaaa8f5f28e555479faaf165848796563e2c15f64b558e9b51e4cb4abe1071b1a327c38a32129316a4b4934fa6c5aa0e9753236346961945570f3b4b45e9a31b115a485ab46ab273994b1924f96c2d45a9048da962368a0c4f93b07f256ab276892d087d77272f1754ac9d8e734d92d244979695d726a58d131e3755063dd62a96909a5d1c16a60d2c5570f2f5e99352c2f6eb2f63c3d2773))
(br 138
(k 8 12 0x2f48318eb5c3c63851e1f8b5e887abf6526c9fabe4fd4755e2d279304acb54993864dd45d53f879d9551939f2ab7b09531c6caa89edd5932718f2f55864af455b4506554aac6c5449fc98639a3930d218da37bbad1c608c14257a6395551da32f49dcc31f0ea39735864e1929b136730912da4c838dd4c10eb95586099f414c93d03fe2572ad36251cce20c2b49b457a4fcc5304a4a82ad17b558abb9d1ca88b5dc68f0f58831ad1b5cfc5ced64b455e6eeb4713612263a6c18d365bc397555cec1325b4d8bd418acdc53b3d891122b955cbd9303)
(k 7 11 0x2cad124e06996c9d8e73155a683ca0c1a34b9d90639a6e375318e0a56395d20ca2a9b875edce5e3034b4be520b62f507530256cac7528d110f4ab1daa51429b8752f270f5edce369329257cb2c3d8e43d530ad1893d2eaa2ab4bba35ea8c24d7a20c97a6c176966325ea59ed9303))))
(br 136
(k 8 14 0xa3c3c4f9ac31e5a4b51525512334c6c545e98f2d4f8aca44b95aaac878c718a954dd4c3593f4ecb1848992278d8c7968c797dcd561a30f12d1a31b9d857726c797dcd3673064a2cb59f91d43ca9846ec64755ad5a243c5aaad7a8313f1624bd22c54f88dad5a225f0f252b55e92915687cbc4b69651e1e52d0f11b1635d8c26d2b5313b8d8349129905b1cc6752a865a212166ba2665aa53264c96368dd65f7363a4c87896a0c879ccb55e8a5c741ac9b64cb487cbd8ea31553a849d2d22163b9985566aa750b5067c9b1d569109fd5563d8b1a832baa88a3a4ec70f97841a4c43d73b1d1d3f0892d5274b8e8c70bd5c98d18f7318eaba39d4c6836ae56a83312589515757a654bd1738517b93a3c3e5b03)
(k 8 12 0x4d9cee6c72e65ce4e5cc5ed8c87a375396d2497887af5739a8b1dcd27033b1cb181858ee66749cbe825cc41ac7272a624ee735a4b4422a52ea2955148a883549a42c261a8af6922c65d697032369fac74917a2e65cea71b4fd2612654d2e0751688b11469fe0ca4d8e531d0bd8d9850d1a5b3c68af63a23b032a60cebd68811c7607a32066b0fe9f87f4b45ed26c64b6a62f606834591d4b48d85bb443264ec7b99cc54c8e3958a8340d3628a47606cf1275854231e5ac908e946a24a5274b542bd5186b13f4fb141cc6a4c97323b5f43cba43d3ec70a93598a68adc11230c76a26891b21f2f50af52709)))))
(br 140
(br 104
(k 8 13 0x14d9d89309e8f7312f41d8c58e8e20e9626ab516acd1b45d6e73126ac18d836833ad46db1a0c368c7282b5a38b519a5a847a311d6096931d9a6b19a5aaac5a8da83b1a4e7e0ba9d4835a93f66cf525131a5898ad67f1d81c449d97a43d161ac5e93d9293613d64aee77733989fcec66a3b4b11a455929b818b12f42dc54315625e9b44756e589ec297475ea84296b72f4da2aa9ae4d2f0bda5d367e8d49969177b9cc4318e64c5472c72fbb862c0c2f471d3974739f9b48e9921b50fb18d5b99eca5b3d0709)
(k 7 9 0x4cc5431cbec865a24a7d4b606ad0b1a066b458b2c5546bd27e2c68308344c0d162065ea0c2ea8546cd090a233f1525ddcd634186d25a41a2a8b212a906d41af546d523a2c4a120d4652c36a0c16d6315305261464ed9f211473f0a28f67e4189ddd547036491b18f2d63c27ec95498f7513f648992a507090a12c6835e8a163c55aac5))
(br 146
(k 8 13 0x64c8428d424185864ea387993111634ed4750860a4cd5878a54c4a9a8c4c5520c63ddcc54d2a5ea957633d47211879dc0d93090a12d676e51ca2c62c67581cec536b24497327889694ecb1ad315175a3c84aa969b199329a8ea4d6a18ed5d8d57270b59db9682171a4cec41aa75f05ad767618f7558ca9a062c6c73b2072f8a9870f245cec296eb4790813a73b9ac74924254d064f11111a38aecc43153b159d93d09bc38629cc3562abbb9ceed22762767b5d907730b4a2c26cb66330a6a9ce7753afc25921760bd28ab34945845af4c65cd4727ab499f5339852da531090af516cf41c2462c6b5588ad8d060834398764d56b1d054981860d4c39aa6b1d246aec7419382be73badcc3070a2ae2b63a3c461ed1)
(k 7 11 0x12131d7c31e76525377343c938d5418a99855ecf44ed7fa9975556071564c248a95611b22479aa9d427ac5a5a7d6a22ac930ea3a3693aac3161e68d6a2f4b4c5433ad55683115558aec9d1b297a35aa4ee64544f6128ab248aad6a6152b521e5aaf409fa4d06b5aa8bd12ab49446394728f2fb499d925054787c54a38b59f8ab324c1152b5a5c760711)))))))))
(br 77
(br 161
(br 128
(br 99
(br 165
(k 8 14 0xc329286da53d11d18d925589cb6430d460bd9f2d9a828e5b29044cb5471da4933143291b1cda7b2d8697c529420f267a858a0ad6ade63234449b556a05125c31a961b2d06a65aad31cfd927711d999394b66a22539a4dfc8c8c12ea60b745d4f25a4dd4e93560ca66633c8edfc64965628278becf6088b0a5619465097dbba10cf178a333f3621ac933c32692a53b91d06e9425f1df6335bfdde5b5713f31896dae7a30d3d3f886a84d93442ada2dd025edd529e4c626ac11b2dd61eac68896c65296ecf44f8c161ae48e1870d3745bd87ab25a2ef3f6ecf44fca63199261ae40eb2d6e90f21add529292debb85ad771798e7f2d64a8cbe4cc18b4d96d7417cc19684a56d4753e51cb5bb492724e6328e850b043c88e6056d4fb74b996cd6fe18c6d04a67ea318d9261a5c43e6a4b61a16a34a5e639fa94efc7)
(br 151
(k 6 10 0x9fc65569f0b64cd567f1422864a868a493f8caac19fa6d26df0f6e86a9456ea852d9e899dcc9ac3d724727e4c496a96e61b45365a5be6aa58792d13364e6ca6aeec1edd2e77)
(br 158
(k 7 12 0x13f4348516a0ba9d2d61b2d165428634fc1156542b3c86a94a99658795f06baf9de1b3196ab49284ecb61aa111950b5427eb9ad49fae6ab4986493f5ad7eaed10aec6c4a6bf3fb2846ee77765c8da1f7f4993f4a542504c9023d7e533f059662852629564d765add)
(br 172
(k 7 11 0x1334fd4113f94b74464ddab97c1b56a771ba9c9252d4ab8d8dd87dfc4fe3212ea095f99d5d498e843d0b651a35792a54354c9929579c8376bf2926b199f857593250428eeb5af8b96cc76662a6aec94aaa831d8d864c961e7927e6e8376ee506ae232d53268e5f192774ba1ea3)
(k 8 14 0x262dd037692aba644255ad59ac648c84bcceaf1d10f16a68a4ecaabc94bf93f238b514a97628792951d43dba10f52b641fd0d218878d6790ea34b648539b244bb14474f21cd0a22c1cd5b0f6cb759e2942de7e57e62155ab4343c9cd9ec912e5ab14ee29a9ac3cb5033c87534fd4a9710dbba62097569e67ec95ccb46485c486a656f2d6e92d25ac904ce4464d965add8790f25292d5c4282b4eac93165a3251d465b25f1aa2b45c55a6364986774b89fc6496b244fc279355bd5e5add157094d950a6ccfe5a4676e2eeabcb4295ba4fd9329cda5f06a3)))))
(br 104
(k 8 10 0x2d49c8af3667e64b3ca9a7e43c9f94b60ad48ea52dd4f86495b5aa943542b5073f8c845c961ecf3bd5c2553d4bd561336eaac429b212ad9a7c3d3e1b24cd5610c92a3e1e9f438d90c945abc1b292c3d824cc97c3dba9f23d1c4fd822671d6e91919213edd8eccc588dd0ce9e54eef1bb993f294c91b29cc64ab86a8793aa4d6a1e5b2dd418bfddc2de5c474d9a7cfd5625e67cd408516f2e9f9786ccd632dd19e5653d19e77abc961eb7)
(br 134
(k 8 14 0x55d414a4aca7a544ddaa8cdaac77a596555c4b965bb8aca5eaec957c3bd2e533f1576486e95551dd464cf4abd2e3a16f4bcbca5ddca5d5e5333147618aab74b90aba56eacf6c92f25ea5cd412f7797ca58219f4513294957c1a8c26777b08bba0d7325ecb2f0eeabd2d8a297312949eb3ccd94a0833f9533d67d5c2633d4bc8f4713fab833cef7751c5199b67e5d2a5de962e45153367ebea393fab85cf26999deeead9e877077bbca4ab97a5c67aaab289fd5ea61295967f57107835185ca544cd2a9d2d67a1dc6e9839fe5c2f8ef7797add932d)
(br 154
(k 8 13 0x30cab8b296b2d0b543d6233e9757629dc6298219b4667ec529654e1ecfaba1c2e8cf30db218669294b16083bb0c4b546a50ee28ea6b162a5c4253f6a84bcb49fc6467c3d82214af2ca5ab64364a6ab612d55c9450a36199f2d16e2dd163185bd5e7f1919e1169712d45add870f6e93f3746096a0772c52f57c196555e972d4942dc6329a55d9e779682c27796ddcbb97505b5bdc7365c5834bd5e7f190eea38969deae5fc1a9badfe5b5314a679dd6f0f62a541632db9906314306e74f87852cbcc50c55a92f6cb7416e5a0f34d0f29987b072e2944667ec515218ab53656edd0baa66320f299b981ad32790d7a164e1e4648c90c96dcc29f73d0959c9c3c16d1e3745b948c62326ea2d0f21d2d0ec1ab8c516297b044246ecb58a25a87dd4a7cbd828725e25add618968b187dd4999655be5b2f6091e8e9f)
(k 7 13 0xc9177a5c7418c43a7d8225d92dd21e4bd7725f47b2850a1d474fb144a5ba376be59441dbc9ed7cbac765a46450b7447a32676971d062467932851e324ab2fcb42d496a9698c759247429497a9651b26ca5acb58a77bb896a3ac919b6299e87058cb53d9489ec646a546bacb63a97ab825b1dcba0cc7b2e25b29cdd5d3f3f)))))
(br 110
(br 140
(br 99
(br 179
(k 8 14 0x2523467e33c743c821c552dbf909129aca5a84dfeae9fa7c4a85f51b2423639d255a5d54964829a9996a7c9793b358a94ab24b7731223391d16aad43813d8691034b550ead19891324b50689746b9e8aeb453f4aab48f5f26a534d7ca42665b714f94d12db28c1a2ca44a65b7f2066c86a9ac5ca053196dc55a40cafcb428d0b296483272ad940c5c98214d5c756c5636621538114da8cc454435e046ac1cacb63b4b1a24c9451b3514b4869b33f8e91b13f9a85d4cdc4a589ed46071d4886325e4a90c19e7e31d2c2667a255b2454c1359cd3e0d19e9fc68a54364868708540d82235b26b56842cf4514b2a16964b439a167a6b20633d3d9fa5592ab19e23b711734d4f8931268198c818c114681969375a0d96792d24d3335146133954f92d3659f1d14696a7ac9c089ab64c91356cb3da30f)
(k 8 13 0x4d61e5b1a251edc22d5a16d937715a64ade27a474c9a8aaeee7f0b6a588d9f8ab11b4bb7a7c1b5350fed112db892d3fcbc96aba52e920b7a5a7c22cb7a5ab6e24fd3d0b996a7f4b8e95f13597dbe1e790b7c3d6e183c35693521f2f68845ab4a8aae7e95e391c1e6e69f887a7e43d477516519395b88b719e3a87d2ede264526ca06db2cb6e2ad2b2b28968bee22972d29729cdb2452e5a12aab81c76ee3666b05d25556c919252c6b56dc41ac9555c7428d4b2463a2aca594b559aca591d5a28d939bab93da397c19f2d13eb9a1f3505746bb79895d4550f9ab441224faf86321db787a8eea26255d29a4a6b1524a9a84ec7ab727687dbc3c2e69f3cc0eb246c246d28793b8acd44b5320e32d64d745693e5440d72568a349955c0e7a4a487a073514dae8b8c76a32d15f96a077717723ac196d5e977f))
(br 91
(k 8 13 0x2af4f1924185acb4b8a9a3571d94b6697671166092d9f92d2d49787514d620b1218239d506b93cb641e61ec14fcd4c0a524b4236ce97946d9648c1524a58c154531b3b663b0d115459352c67e43c9f16f213719d89fad5265d52f6cd3c6ca2a099ae89aced164f87dff6e1062da7c3062e9e4731624996d3e24b714550f4588316aab9fd3c475358790917192866eeb3b304a5b666b0f459094fdfeae2131d0b769016c835ce6e2a84d5c27d1b4fd26b509acfee203ca0e6a752348aac55a16a5d66b3f8eb66ced1)
(br 163
(k 7 11 0x12dbfa3634454a1b2d1a31bb38c930606ab1865653d8190343c87a075dad840c6ac1182ab19223d6760c3c869f10d0835cc0daa3451b08f609a30355884b44c118a43c4d677c36096c608344876787a2c23d5960c0d3e8721aa79162bf935dc2c58264aae069721a4351b0d121b26095c9c365a8dd9c609922a33168c0d564b4619833522c968c19a8ab424429676cc3da2430992ad5960c0d3e47)
(br 171
(k 7 10 0x10d2524d6e22a63b3f2be64d8b9d88f55c0c689160b99adc67e5c606135b3b3e1e206d509fad5a240d82ab25a59cb16cb3e3a1d56725a5d52d9ad2c6c884d2c58a2ca61a4d91526cac487a7eb521b442d8b512570cb6a5aa486c51162fe6b2d87f04f36b64265a11a9a25b2188eaad3b81b053e87)
(k 8 12 0x6ac0c4b61a57cab81b244348b968968c96caa67e17e077108b9a92d0b154b667e544ab17e071d13f398689923267e432d81a65a5bb986083672b9f1716ceada2438792d68c9490a324c19690c2c58a0db2960a4e96474d91b2262d9568d98eac4568b18eb044a962366fe2a4c29eb255604e2ac96d2e7e9f618d51824fcc6c0da2ab0d2345b2cf05acb45ac0daa2a21b2b59fb4433b05560d91a5532d67c741a4d967c3c304893142e51ad9a5827eb96cd2d061498aa5a9fe6c3044d692183356cb461e8b129a4a5a234628755a92d9aae5b34b21a7d0f67)))))
(br 134
(br 148
(k 7 10 0x978a5ae56d13395b3cb460851e6e2a4fc28f37156c96714b4b1024f96763cbe5ac90b6e65b2a89598a8abaef4b18fbb8a163cbe5b5515754460aa2d9a58a4d2ca5d442aca3b3ab259d59af82dcd7770da0e46d5b9996358143d9e96d99fc7412757688d1d2c930dea5a7d82f7)
(k 8 14 0x87167b6b2a9996a7c9281324343a7e5a22a9112db9899b2e4708e3598d569f97d1c92b94a8a971d22a24a9d25ec1818c755c66d6ea32ce2a7334b2e32f9692f0a38a855cbc57d2ea381c9430450ac2a314255cbf1209544b043048a9db894b4be832da4b243de4a3dc60cbe2a206ac9ef25a8b44978b3dce6a14b9fd64aaa97338e89f1054513e8132ac996b6499967968306e30313227eb76793f2555608bcba5c9f8d92dadf37150c72dd9e0f254a5cb7add462e2d954ccf0b893fcda0d6ea3b381abcab1ac7b8d9e972d648ac92f2ea21ed3cb558b3dbc26733691b213264aac26606b9b4826606b9b9dd72a59c6cdd6bf15063a8d923646154ca316fa09aa87b3cb68e304c718221db3671566094b63d4431e97332b230455b66ce087bab66be6541b4b721db367a5cfe3b31))
(br 146
(k 8 13 0x14510e2cf3155cacd258e850c7608c121c30a7aa9b1d5216e63dc51b68a4c31da259d592837560a8a55c43d9c59e8259e1ec7a8c0c59e522cf2f608b3a7a6b21e43cbe17d2ea364858cc453c630c6ab4b825cc6a363b260635456ca4a0cf43266243ece3542ad8ec981cbc0819fd57673389f51c5693f674389da2d0f5bac5a315018cb7734f80d2cf58d242aeb9d9d6e2ae754ed4920d3f41688cda7c0a090eae5b4fb0458b3e52e50d5629827288125c4fb1443b04152a302eb71af98d47974bb26062d39b0ce43c3cab2e62ce85075064d9c873bcda2ed25a4da87adda20d6c92063fad217c50dfd0e2a6a140d475928a326ba476073d4bc2eac9b4850ab4bab241ac9ddd5925bb989119c44a1c287263327a47af8afb24648a5a6a842bf6526250d354a9387d9d8f09)
(br 152
(br 142
(br 179
(k 8 13 0x6cb4496c0c6082d526306078d365a26accadcd2d27a636973f0c19a9a30f4f8636973f6199c1b22d4d9a5cfd3e2d42374b3c97158b65a2b70c13471a304d1878332baab4c168d3c2b5a2b52a69f6c9654b5032ca45692306063048b96e343453e3459f0f17218b4f2d5522e687dbd512bf3f6895327ee2ae53ed9de90314b8d18268c3cb28d15a93ed9c0a1c9f975a0a5a46d2d1a30c29eeaccf3faf83655a5cc5451d0f6f1494aa075109f439472d87862aa22e45ccfdb25865a9f2d696c7)
(k 7 11 0x499b335133b98acb661ed11464f42d50f0fbfb1c1599fb652d54a0609fd65b33501e6eab5499596cb456e4b5032669fd64afa2b3d63e5c14b9fb652d548c91925caae060b54995929f4b6cb456e25a950fe5ad2c4b4d94f69612aab4b6ca4b4e65f0c993ebe2d6977f63ddca49750d9bac566a2de992ad3d2a35922a1d52d6554dccdd60747))
(k 8 12 0x31d5d52457cafd75491329f63d34b2857ecb2db393b68b2463a7a43d7f184879933dcb857c57d4b0fb2b1ecf1b27e344c7b3ca431c63e5e822dc43887afb1c13d68e7d064d443a658e0b741b44a0ad2c9e6ece9fbf8d10ab68a7c2aeee97020d0b6968adc9e946156d14fd2a57efec76494929ebfcd4bfb1c595494d56e051dd6ba56692c919eb7cd58f9726a0d94f99f3543821d3267cd40febe67b258f67879490d53249a2a227e8299324c7670a0ac53ea985bd57410b2e54879310f4fa2eced11695ccab050b06e659c6712ac755d05323442051f59588b3cec4aaad93030a4b06ce1628b1623ae66d259c81d3cb9a1ea7cec1b3415c94f1b29f4c881926172756ca7d6395bacd68f15))
(k 7 9 0x1671235d25e27681cbd3314335a0b4440c2ae071517d9f8872dee6156c781d45a294c7451d7f59d8e20741324142c7b3c3e5e152b0b2431a07419683955bbfd9c2852dc6cfe521532bf6763a4c62855d041d6af5f63c0e3b09)))))
(br 134
(br 104
(k 8 12 0xb4a729499b57c52d8e52eaf291dd6cadace15759d6f5b8aa0caca5e116cf7bc9459e2a55d2f9988ec9498d648a9155ccf4b4abb2f8188356c43ae4418639828db68b3add731da5aaca8a722ae873de52455330ea20725469e416e2a9988aaac55a74c181a1c94bde820eed183aadd12832e440eceaba1c2cf0355d0e7bca696b51414c62a2a4a095540e531597844a7467aa4988ab4a494d065f15358679314be2aaf02d24ece6b32544a2b033cb244e58251d398a86cab44bceeb390c3b8773c90ecf09fade9e08ea1db33f12927b315bc0ecfa34190313f3c87fbbb1c43a3cafa9613936d2eeeab9dc4d71a26b8d51e2a1073181d9eb61b2365834b16e56467cf6ae13e2356f4b4bdb33f1579e8af16a55b665f1523a98931ac8c10b5b8aef31a585b9b5159ec0d7319)
(br 98
(k 7 13 0x12ea91258aa442444baa59331050ab4c98a8a328e4b98fa396c64e52062cf318e8a485cca53f7109798d1e5a4c4d503ccd529a5a5b710d59692d97d1c274c1a58af8b721d07672934b9fc76320a155d460b8d2d46099a4cfd2d28d9e621075706351d9e2a7711511d4ccc494a2a813c94b02f89928d9e628351adc28a98cb6e21e49512d3aa8ebe147751243a942ad94a5d92d9)
(br 92
(k 8 13 0x52ca4568ad38ad4c12969882d50e4bd1c7b8875a9712d6d6928b53048a9719e9713aa872b399684b5471516a097afa8e2b310811debe5a8f20a3afc552339648b89511d50250983390a39c8a364c54214ee43a641e4a9508830db152a66260e545451221ceab58cb5450aa22ae9f103bb96e3056743aac2451a1e42cec14fa1d6b1da5815777a5cd42aece27cb7a5ca4949aa4d52fa3929aac5498a9235452f0335aa9db0ab1295b9e6ee2a248dd6cf4b1aa5ba8e3b3f12e9a8d5519711aa5ac745c54f1a146e5495bbcd697398c89ca34ad1673adc446843a7d6a11ac156ca43b90e30428cc44c50e16a50cc4eb71cab565ad9)
(k 8 12 0xc112e4c93913dafcc4afc54d612596cc4ea0ada867b39142292a1ca93f142cf34831cb59ee8e632d027395c0d6c3cd2543158cb544667e8a83bd2d0e192991aa87a48639934b0d536c6411b1d638993565a33cb73563252ca32627964d24be554aa8ab0d6c9a5ca4b38abacf75438f31911a3565a2dc5bb56320aab3d2cb3aa61056e7928d934906ac64c9af87921d56324774b894b1c14651b3cc41d5923ba5cc1a5e44e245416e5acc5934b06d5ba1c0ea7764a8d06064d169231c2649fcaafa52c33d9f46c998cb431cc11d66a6a9453042ce77b5a7f3164c652ad9))))
(br 104
(k 8 14 0x5a85cd1d56ad0b5b3c744a95d978568ad8ee64c10ad558ad3cdd6cf0f1629e86b2c6bed512918e2753db4c55922d250cd61f090b7c19739d93daf87530422ececf046b0682b57289d13d2ce9db484ea7a51afc549e95f4a962a50b12b6622351d6093d4d45093db2a1d5f25e50aad4b0f84c942073d9c9922ceab9dc872dc3590e4f6bec75683a982c52628185ccd4c5182b59f85ba3467a7e075d1adcb9989e4ab9312630f18a3056a2e66b3fb3a1e964c49c95527f3556b3d631d15a15e1e6eaad0b3ab50f293a820caba6a55021562e5353cab563156c9353549292518ec2aab3f8e93f18d5b98f4d6a9b4234c59a84953aab8e9aac10ab15ab715a106b7172ab4aa042b4f251d56b19a8ab4ec2549d2e9444bd3b65648b16ac561319)
(br 140
(br 98
(k 7 12 0x58ab458b24c723a1835751d5211d4bac6066392d12f570a29f1459889de2492d662a55d2f0364c2418d2e23ad50a797cee0eaa3147574bb2441843c76969f9f84bb0c0c69761a545b94b9781d460a3483b3dd50e1828d4aa7e6a09adde9a7925425d9220c755ba8e0608e9e5228105197eca399128d0a59ac872551a9f29256b558ed9)
(k 8 13 0x11522b3f25a8e82371a96a562b03272648812c55a2ae4fc834389fd5d2ea90a59068725d460f2b12ca755bc0e12d523a10ed504ac551ac7a4894ab427e53150656ef3996b54368875a8a30b5b3a1d522158f1d9f858afa52428c94ac6924ae355b151825d67e3053f948ad2d6631d818b160ccf09f3ca7f150ea5889fd869a06b60a34a0941309d43c89fbaac71a4e427d63712ef619681ac87ba89f3cd2c4fac63aad01b69e975689541b541b4ee10336aac2b5060e3673683960a7d0e2acd54bad66ad9))
(k 5 9 0x57f22c90b14b88aace7709541a2ab714f16251d7f2e28eae9764c242d53ee5))))))
(br 167
(br 110
(br 134
(k 8 12 0x51422b73bacd45d6b256575b79735640ab4ba543055687b9dd6073117518a60d5e3a47421cb8d9d778edd45f63a366e2bbc466294d2cc184312e73b995527d195ceae30eabdccaa8ab64b0626a648c9c3cc4abd06e715173ab98f5de971181cbc0a340c77ab9751a5aad46238306cd6410f9d6cd46eb4b8e8888eea986ce2e06950a5c0d324b8d92eb155ba8ca5aa70114bb494b656d644410eabbec0c61dac656225de074bbac76623dc975ac5bd2c1ddb28eb0c439ee21e32a5986465872328352d478394cfc1937d193150c14c95264c745b8b8e3c327af7d5544472f5f4ba8eea444889dc222433ca7c09eb740e237713e888770ee790c1b4a7e5357a5888ae427db2b7252a5949b98526222de538fb4a742e2d95252588dd4818b9d1c05e932dadd3ec1978344c1ae95740ca5ef33)
(br 152
(br 129
(k 8 12 0x1fc5d52fc3a7cbf88e8bfda5758aa7f0f590c3eed3e2ad7559d2a58dbc3f93b5890f628265630f609154cc97b24c15585d5335b25e4bcc6444db73619155a48ab6458b04b484ea556936622c9058b649fa463a21ec10dad988b0ece670b16284f1c3c597562e1e26571a58fca598d9204d6e29188d2d8608798d4ac504e98e1e041e563aa9a5b24155b8c44366e21f74f1da5b0ece771625596f036ab471bae1d3e0d933ac4b516b5d68973169364cf1d2b41c8889758e8879e62b7322a2b2474fe3b8758a7d828718a11540ac4a96482a562c1162475114ab25561553a9567d23247497c544e98ee2a68546e74755d658697)
(k 8 13 0x11b14bb99678dc7487ae646ea70923a1b299419010d9c3c750e4baa64766611168e961e4cf6711111d4ca53a3a5aa617dacc4666b74fcfca38794a87914721ee69fc38bad2c0aae8ecf11a5b0d539f8a92cec30c34a85d511b38ee2d50e431cc08769eeb11b3d2d3f7387cd416e2a8d96710f33ece771b24bd670433ac3d6a8703bc250a46d6ab7418b130f0f0b509987ac6ce770c7cf458d9e362c46ca7e1eb73983656f110b78d9879fcf45be2a5a63767a98aca7a3323b4b2e20cf11acd1c5c4f22e30f5a9820f375304baa965c562d98e93d8aade66d1))
(br 146
(k 8 13 0x51b251b464609612955b62c244453ea9862c46673511546d0fa9884a4d33111a9a6647aa821e77a992767075879e43390f33ceeb121d1e0e613358d270232523152e616f73b3969a9c2542d10b1609112c59244586050a7c8397dccc5c3ca8abe57c315930f51ddc3261e61d9cee25e4cd3d4bcf211cc958b0c64864e2ea2465113c84894ac50c59db2612a34b8b92aa9db442c53ec143c0c3065214214373b3adda2e5)
(br 140
(k 7 12 0xd194a6b3f182c3079618c99dc0c8193f346520b7b98b749b465e30cd121ec120687d74a5d14346e60d148dc707150b55b90f40eba43e2a40e8b7917387855da3738ad9e6a7d0c114b3cb0e6a28d5213e10f589dce773688a4b0d3b043e86e6187711829fc7706a3cd6068f1461923663aa31869f9f87923a80cfc1b33f51aa45ce1e608c39fa7e6a2a5454253b1992753f21f773b8b130d2ea3cd606c5)
(k 8 12 0x9a93317555ee735a49354be82d1062aa692293152ae13247dcd2681d45a2514e594c7468a0646e5e15768e0e521032396ed12aec90e5a0b163b0912245532314648772dd873f4f847ae44b93ec52ce8792fae957a89478ab0e062c42e4b7abc24664b3d256221ca391d7243d6f1517243c8f236296f294d56ba354690955bc7423ae6eab568c4427d8214699a3ca16491d307296291d0c551ca499a529f9f8c518a9f155c1aa618b57444ab9b29f2a6671d1862675952d82304a5b1553299a827ab78dd4c3656e2deaf33222948b8ae7338e897dcd531474f88ea6ab55bccef211d4a53eb516ab111b253335aadeaa7d2a619c7799a3da301)))))
(br 128
(br 104
(k 7 12 0x1191515a8d99089ae1c1dc5f5bddc16cbb4381f9e4c51356297d6f578ccfc4767ebb8679deaf4b1822dd1a52d1b5a8635586310e16a435ba7c15152a7eae26b0f14b1b5b9dd06236cf0ee0a52dc6d0f5ba7ce7730b78d890a36a54feaa16f1b2929dc85924d52587d4c043486c14fd5c948d5296d246c5c63b579fd556a55419cb7b4a243393f3ba959214a62c961f33)
(br 98
(k 8 13 0x3053f025d6e41e0e7f19052adceea9c3c16d6216a752de3a14b9fad49fc642d4b1baa970f9aa7c4ba368ca1e8e9414651d9f94119e0cf51e0e7f192baa5c3e6aa91579aa3a27e9faa95d157a596e50d149893baf96d1879dd76d3250ee6c8be31e8536467da56f1d6493f31e9fddc9f9024fe1c9da8a33c6d3066a27f870ee9fddf1aad0a5d6e6b5d0ee3058717360a34834f89da5c5246478610246ea70f5741e0e7f4d8c8528a528f46770ce14798c9460cd6e69f276235772ee0d952adf0f4d9ad4e1f210183574fd2d6a19c79147ba85bdd4f6528a98ef754bccc486d2a5cfd930d)
(k 8 11 0xc3af93ec90f24e982b509330d823042e827c8582a511125f2599a75930d041ade9a14d60b0cc9458c986b542dd760aba7d1ab523b190a9c864b0f60825c8b54cfc45931a5c8457eca19c54a5f162ca27697aed7e632504bd2e662eeabd2e430d6483b84ac852e1dd6b4b0630cf3c8da8127e8b90c65aaad0d92a63a27a25d3156b245a88b085aad5d931d0ad10a215173d4759255d73284a6a8c6c942c38cb56424649988b61c3c8c890a5e3b8530da8343a7d6ad9061a2c33cd95ccc323a5632d59a825db2ab0a5c443f9ddaa2433f09f438ef4b6cad48889fa8c9fccca190b261ab9)))
(br 104
(br 140
(k 8 13 0x16f87116486ca2dc77abc549a8d59cd2c0908f30d5cb3cee59c5c8755a8b65dd5d0e2d51516ad5036ad50f290472aa62a56ae14414696876ccd455e1a14dab9d55a6cc856f3f0a5a36ab1152da7ece0b55dd9d0e3b83bc24929ab1b5b84556a9f0632faec2aece67017d2667aeece14b3dad53e8707b4fadc4548616a433d843456ae15b67678a6c6c316626796c0eb314294d1ed6a435b9dd060bf6f21e26b4922b25b399c2df2127a92c6ece24b1b43d3eb719e4c48db3d6e7739dcc2ff31b991d4550d263473388a8bac767f8b60c8e85ac76220b58ecfe1b6751d0f03)
(br 134
(k 8 15 0x56d251cc8a8b790a0c4fe435340c2a57217303b988708d29606b9266b7a5aac88855c8490cbee624ab9a1e064cc46b65030f22dcab438b996e7b16e89469aa4a54a1aabb1426cccc4fc218aa7543c0f468313340c99a068755841b64999dd3eb9103979295351599c96aa2828ec855b021a7eae7ba06b9252818b79885b99c818ce8713cf60e227aac4a67eb7449114cd032235d4c4aaa3b7352a0e96b5222819112d290c0c8897381d1cce27e9107320d6b115b89fd5c55e66cf0e619e7941adceec9)
(k 8 14 0x4d441921a9b24d50baa0e1e43c84cf58a20d3316eb56a85ba72c9043b6506998a5d9c8781c3c2dcf2438a3ce42acce3b8ab5b9e436440ecf752aa1f462cf5d16e13b33da8b7d1dd52a5cad63b1114a5885a6cf1b4fe2227ab51672937556b6682206ab27ca9a668189522349b399c54d03b39dc4850699add921754f9cc4fccc59d0f032668193340d2a21d73b39034ce7b1187c543dd038895314d55ee72123b03067a86e6e5a082dd067557c1cd3aab95d55e428184eda6671108dd9c05b5bceece73b980b73bc3906b751ea681c2592282d5819f4e4308a98243a0d5d0e27c5d53e7340ee6a9827eeb471755a982b799c461f25)))
(br 134
(br 98
(k 7 11 0xce9fda4526631527e3c8794fe961e6bf2118255ca34c52f8a931027a870f2f0a4d671b3f90c6421d3e20d6e0eea30bf2f0be28cf64cc17d873f5b89f9d5294bd2c98a675f6492f03bb54b8b265f2119252e6b0310e9aa524d71a4c5296484c5076752e3b3f8cb6430e82e5)
(k 8 14 0x509151fc28642756484095b1525acf543390f26493f50c548a8ea2d5922ca754f55222c9fd6c24e7f4950c8632d50da4a84aab6b5a589fa2c95090a56675f2625b8a34bd2d921d48710e08728f022ab4d90cfd078312f90dcc4fd93038cb6424b41818631fcb56193308d8ec0c81a5c99adc3b8773a875255564cd15106b39dc874f813d06872ce4bb0cab93330f0343a7e96b504a93e5b8c3ace512a50f3fc194611a872ae0611a510954baa587196c89fc443192536c84262d910f118e863176871867790d2ca582a9d67e16e3ba45164e43ba072112f9c83d9d643113cb240bd16017c7f3f6caed0e10b3f0753ca2d6e17721b9897040ade7e29b3f4b8b725e963f02ae750ee870eab71fa0e7f8351947036516b711131a5e734b01b29545ddd065b92f3f6189714b9ca2a52c8725e7ea381c65aab9))
(k 8 13 0x2cb312be47aa44eea69f05a70f3b4b93f031094464212ea381b5488973a0b940ef6f8188193f6f2a428d522636f10ea981c7428894a6b8328c11a9aa1d5658c0edf156c86cce509106438a14b9399a87530c832ce59d8341a1c3654661a5e7ea905367ed9aa9422eee659c4bcfc25c7756e8d462b450a2c678ea095349028da6b658721083438c5c54c3cfc18cd650ddd2e1dc64a5d87036a8a31579f89ecc6e60eea951c844ee8e59c9751c0c277752564227a5163b3f14709548a583d18790dd52ea381b540ea8e9aaa323ac31869f9f8a312ec313f5d84bd35869510f126c1b992f61a7e6a28b4128a4eecad50bb1829fbacd46a93ead0989d66b5d13e30d0220c14502c328a9f469731764193c7715541cfdab4d9083a8f69732412e759a86923a7598b0c4d46499e8e9f81b658b19)))))
(br 128
(br 97
(k 8 12 0x8dadc4855121357a59218d893a973508cc6eee3264f21d19dc346dd9a850b243672257eca2975751e32d59094b2926ec9c132a13668e292a14464e6ee8e1a8b0c929a2968ac59086d212c507f938ce8cb046c9492a260b6556544d906716a792ddcc3c91f4b4c94b51652dd9a80d9a59932123d1c08d23b0460ad69622cc1648c1182954bdbb2786a7c21ac916a295927756864c942958208b3054b2164c3467867c86be52d5f3589c8cf90c64f2d550852d3d29652c3be9f072fa4c6c6c864b661a132a1132d99a88b16c129358949af5f83238472529fbf8ef4ba4c9dbac7)
(br 169
(k 7 11 0x59571a3c94c39399f8509b3874ec5cee34764a1f2113f908c727a20cc798b25aa09363cf5ba43c29a7a2bf4590a84649424990f326436592c6c446ea1dc6899761d8a9f31eb227e5b2e2af9ce4224ab1062e1e765261b2112516a95ac8d1588b9dc43661acf90d544359f5f648a3c961e26b49444772225a8b5869759a8b52dd2a0b52da0d0f5905d6e73539ac5bb27)
(br 73
(k 8 11 0x7729652e4e65c93dfd6e46ca590c49e36c53ba7c6a9ba21f2149c13c5f1bcb91929b8713d18b3590d2c39a1ea5c9c2d5aaa08d59ec6efe46c31462c854b0f09921f4d52d2ceec721e2fe43ceeb7c784851e938b54388760aac2f956b79f8b711e23e4e314ef4b1472ae7762c3d3e12f4f96c939fc2d4dd2d93d23693a1d5613da3a4e4f17e5c9389ec6eba16b4b9a821d6ad525243e9ac590dfc4394a1e4991296e83b5aa9696314dd879dd8f93)
(k 8 13 0x13534416b5568b7418b2590b245a9bb2af0e4d4d112192b249ab764e6711918a529bb27bfadcab82c532dd938c53461e7724a8785ff7661084a85933d9090f21a62ad225c43d4ab73bc865e1e4af8b711daa5d450b061ac90795a84f6fe795b827dfd56dd212528a1292dd64c3e4ec703456f1b52c242b78de3cee65c52e4e8699246caf6291c52eae65ca58436e993a7939dd3e0dd5ba9615f4b46f1e771ba48493c35928b0c95cc374ef4bab94b0c53bb764e9f01554bb264247c382bd92479382cb21aa89512ac58cadcbe15546516135a2c67875714a64862d2c86addbb273b91b484909216ab24316d246eaaddcbcff0683))))
(br 110
(br 140
(k 8 12 0x1dc9f2fe0f30f97b1ca5a3636462d5c4bd924d48daaee3679f84d6ee62a1a77b9a0c43cee4f87721e5753598dfd8e2b408d4467ed1b399c06d34ad5a287adcb385d48a1ec7c9a4c44549b38b896d6e16d4b3b989454aba8f3f1479fa7e6a16ec6a8f3f8684ca532f25f091b2324fa32464d96631b0ad0d6c93b8ab0674f949365925bb3cfd8ec327614b409a26b56895648c727ea5ae49aa369fac458b2461cdeafa7e0536ce7731d3331a5ab422d323a8c50ce21260d2c8e9998d1d8630426a2de1efe4c696c726b5718a9e8c51d460a2e9614bb0e6c4d6977f98d1d3f03)
(br 134
(k 7 10 0x1695d62b311ef250952b2b39695d6234798a533f28e2cf4781a534b098e4e8e18f932aec1a08446aa9314132f11aa8aba3b0e7f2f055d25922ad3e5249f91668e6ce5055697a73bdcd0655547083aca8e87292a3aaa95a98d92e71151ca5a8e2849fc46ab2f06cc46aa1574964a558727)
(br 146
(k 7 12 0x54c5a97f608831635368c9d0315564a524f40c99ee0d428329223d3118f710ab97a8f67c9a4c9e9492dd6353688c31874fcee0715087a952616e0631c40d8ea91821aa9340d8e87ac84fa8f7d5a46398640cba2be5d1864f4790335e2cbf8c924f7f51ebe87d9c1936154b167a18659d4952b1c31f26d197c244fa0627c8340da2e5)
(k 8 15 0x25ea4b1c649716a9719a8b9cd69232b354be82d11412e6c928f1b43e5e0d1bf992b9a0cb28a11435963b0e4e0aa9b542c3574d118f3f94c243465230c55526d19795d544b9ae2a3c566b11165b3ae640c8190f8714b33d9ca29926a92f15695b286ab0d0323b1e3621ec718ec39486ad24cd8d563b0d539394b5d4aad7452db219d82167a5b1420c2ddb34b4c86cdc65219d56c354e7e9f06ccfd6ea38d94253e087ad56e7707393a7ee627ea6d116a879820eeb5167a5a8f4d14b0b532697673b81e69647a3a658703888a3cfc253872e727bf849e4e8e07737b144bf26c330f539fa7c0b2a233f33aaece4fc9f0adb3aad6e13539a7ee630eb71875bcf6a6d124e97895a98b513e87adcb3aad264bca4aaa1de7e9561b1c4fc11d3347618c131c30f3fac8acae46299260ac6eb474fc0e2b31))))
(br 134
(br 104
(k 8 14 0x3dc294d990b1c64c9c272b7ab8aeabf3d93836622acc8417d555b9392439b57d553bb243656e303573b89ae3497d56cf199f89f3dc9cb4e6493f5597c27eb7368aead54a77a5814a2947649c869fa59dee6830909ce4e5554749e96048d554763aac50851ecec75589f13f5505f33d1c9f2f1671de5e0e32f18f479f80eeaab5939e4558a523255adc4fc76b5aa888ad53f27c15765b3b1e8f21c9a4ca3843d1c5c64e16d0e14d9cc9d3f90d556a13d9fa4e7915515e88ce64ea3c85935301e48741ade6294921a38b53240bbd356f395a898a82992735f64c840835ba1d6a075639ad93292721dc2eb673db1d920b5b8cc5211aa6c879504bbd34eb395bc669703)
(br 98
(k 7 14 0x28559c6c8455e2a4c441ae6434710349ed2244818a9711224fd52c32062e2973aabe42c9020e627715e60a7ee24fc9f91e9fa393f354908354f2bac0e977118e4f89d4fd87478c95f1333115f90c9c52d872f095a2a5e40e9604c9dd274a825d535f90b0c94c0e7f9b094c0e977125e57e434764b6448682e5)
(k 8 11 0x11522b211327f0818de61d7e42756482865f151574084bd2cb8cf5433927e24c4feb2754699e20697263474fe7b218cb542b26d90860ad69649c93a54a3a0649d3f41c84979422a6730e64fd168340e43550359613cca6074b64890cbc1aa64cff068324c9f860a7c5c4f2b7a5c0e32d90852d58627e16d0681a7c4ab0c3bae615743ca606484956189f91c93dcc90a4e4bb0d574b13926a94cff0626a90cfc54cbc446734b6196751c5c6725c6ea13eaadd6521553cadca3a7e234b81c65b216d0327e7bb0c818773dd874b1033a8419d56e27e0ee6b45a44b561b2452c0f28b5bcff0651c25cef4b0ea2e92b3f61856cd49aabf3908f9cd1d3f81c65aab9)))
(br 140
(br 104
(k 7 10 0x2dc8da8e9f2fe0ad55c24a38ee4c4c5bfc8676c727e52d0e33cee44452e6ad95b85ba7c52eeeab9dee68314739909a58c78d816b3f5b8c72dd23551154fcce14bb2d9c8aaad8f4716721cb79f8eeadc9a4c356fe3b85688716e2ad5638c920c0db3d5ac4458b656f03)
(k 8 12 0x243552071513e619211359fe0c1451ac311a21c28a7c9893eb156c0e2ad913f90811b3f6cc86aa509352af21b98ad2a41d56e4b94b19f6727f573bc8586554770d69727a3b92ec31166484ecf22228d43b66aa20542b781b5455d862621dd2ec39089fd15258185153d9faa451cc9a2c0c40ca3abc2e962ad9090331efb0915a484b13249092e36d1e062b58f156a84f84763cbc2dd8e26b7f4fc8413f4b9a87713546e9a9f9093513f3fc1a0c5b83bd548f4fb269302866a94b1d3e16528d745ad34d53c89f4a86a88da6cec5556e15a752768d4fcd643030a212e75469354befa1d497ca6ba11b211354c69703a6b0db2c5))
(k 8 13 0x2a49f40c4ed5f59473909094ee06d50c3a0b9454d929a9536a93f12751d274b1535791b295075509f5a929325099eb141635327643add6ad5888a52c440e7e979399ec44aa93da38b525ead6cd042b52118f3da9a06c912731ce651e070f8a9312e62dd06750b73b27a63d7c40d272bbbd57947ba8a3c54a3c868254c41aa7211065cd5fa9c9d03648a39cc4f68f5340e1f111060eb4730f3b1879dda463a4f5fa98c718f3b8189e971a3d4e1f090e6819035ab964ad1)))))))
(br 161
(br 65
(br 110
(br 91
(br 69
(br 108
(k 7 11 0x2137f04fc66ff5723a8682ca869a47ea926a3aa7e33670695c94f21ed14c89fc349fcc53e294346cf1d13526b674fc64b3a5b0da59e45853103e40c657a4054a47407e534569f0d13523b0d3a82bdfc2dd9d7b195ca8c404a9153350569d66ad18c92917708f57a7929b3cfc20367b0cb61acd)
(br 94
(k 7 11 0x2ae84dfc215324253e0b63f119349fd53670b39fe3243413f675cc665a4c6127902fb8f98b462a15652b461233e7f43c53d673f88c5c912473c8114c2991926d09f2d83453f673f9a4b293eab84f91cda27cfeb935cf42261264887c25a2952123e80a7312620d50309a7828c64d63f21a4c509a78d6571318aa1219519b39fd72a3)
(k 8 13 0x1a377091d5c4d6ca91dd52a7be5c2562a346127bdfc0b66b178ce152249ac891f8a9296793dcff67192549ca29e8cae61a14a54da50f689971a21f83fcbddc472323de829890f68dfc28e4a28d4594d9e920d129f3f8cc8c648a568c9408e892a67e72a1a48d4b68ca6ae8519a7b909bb880cd4e5cb8e5b5623335c1d5c9a8c972e5c8e4d4e505b27e330dbf8794fc9a8b93272a21a9a9e53fb89d44659a4645b64a640fe1acf13f84864a261a4fcb8cd44a5930d8cd2c4359228c869fd9aab112202cd112c9178b8da44351345238a94347e2a4894f454b0a9e96c84a024d3febecf2d)))
(br 79
(k 8 13 0x142465b27932a8ccb45fc09689d7d9e5b0d232d59970a5b64f257a78364f25bb3cfc2831d0cd6ccd40f2d10cd0fb666a40466b643cb463b713a90127e688b5b3c748d0689fd1a5106c9a2cd218d6142c31a2cd2d9d69a1a46b0284bab52147f34b44284f2c310d544a24093f808851fda2cd9481e4fed15ea4c22454ca499669920eacd1194cb14b610125b3139a643a8964cb341fc98c64e6c9428a8c34cbacf610534067e4a43cc5429cfe1b4f08da6840cb41f69eb3cfe5225b3502dd3c336372dd9d733f3ac65b2424359b3190a7c36520d72d48c53caf3f8c9c44252f21f75a785ccf4bf83e1796f2e33ea590c2588c9f919a585e5bb3cc57aa3)
(br 159
(br 81
(k 8 12 0x12340515064b65525ec648082d4e22db65522331d5e8e519a258d6a9054e6e325b152852ae358b6474388ca358b71954b646e4a4a884355729b09944a51d86a241ecf4868b91adb22f41f503ab1b298e8e960d9b8a032d4c737191fd9c548e52a6ae4a54231ec1d5d6714b2637d8e8370fc5710e32a96c84312c0a7318ee3c464ea5b1714663a8711d4a43a87d6cc6502508752327319da5acf1d988fc8caaa098e7498e3e97778e95d7b4f044b254219280901abc352a7284f51935b2486a0232632d9548aa8c35110d94a12a122a5c428e363253d19233678ecc57a5f)
(br 73
(k 8 11 0x6be7b0905ac756968c0456e023444496aa9b1c64549294b94b21d7a33486b4509129b4c06ca344cba1d4b08765c676891965c23632bb99d52cd6c827b97218cba1cb63f27a218b65712a7b8f73498b119aca7b974399a37abd3c3643657a99428bba04e51b2bd4b8aba1c9ea9643af41b3638caa2408d980b35525f0d13663a3660220246777971b3ab8d896c0419d525e84319da319b185ab44d932f2d0a980da75e0d98ecc5692032d1019aa3a4d443895d5c74b68d97125b2f1573669e1856b35b1c673621aa91cb692524b632b52324a535b18bd0b8e56626119a8d8eb669767)
(k 7 13 0x306c6a9e366aa3376eb3c34112bd3656a09523af50a14b2499ad90cd6c8fc119b1aeecd6c99c8e889b185ea244049238b641b3a323357b18d9d58dc439b266c8ed2c44d8cd63f2188721a6b1b3ab33d9c12a1b6ce3f0d25e90c334d237358295728713548e32cd6c97d52ab)))
(k 8 11 0x2d50d23a2f4e584a0203687d528720242552728df2e17166aa454af7024b47296c72c6c72d8c1ca86aa59a5ed2e52932a2b18a910ebd43486a3b4b0894d552252435ed8e5aab2127b85f5fd5a6891b1096685f4f4f43df86254f71fc7b9f4cd8db44b655cb797a6cd3c5097b3d5189ec250132ea7b4459d9a2134f12d54d9d0e43095336ee404688dd6fcb89eaf49e9ee66b469e65c3f837cb85e90f0373b3c6c7753))))
(br 97
(k 8 10 0x2c72f202364a545b348e945295933f00e33d5aa66324f4a125e2267aad84af48c94b22e0248c9ecfd3e13e245174b0918ca133d5ed5c1196cd9cbe22cae2ad3e4550907fb393d4597c9e95c84a7a675e88b0ce1195cec7672fcb53386d1c8c88ea3217cb86c98ca510f4ce9e4f5192534fab9011b2b50d93cae72e9f9a84054acd2549691653d3f478690913e5cc64123199fcf427f094665e455291731927f099e9e4455196c93d84a557a97)
(br 85
(br 67
(br 179
(k 8 12 0xbb6336421b2925258c313a321d2e3a616ccfc5293d8ec0c16a4381875040eeb3f68c744fca34f83693e43245a20d2b554c640ead160e3a2521d4b58ecfc864a65b0d6cae4344a94985a461348d127ceb196c9192067525225a8d91d9fcd632d95c86cca4284d94fcd44f67ed10d18cc0d5acd1722d5a21a34d2b5b215f48b64a89034fd22d18a8a889fca56ad123a16ab1cfe524fe5ad9868b50d61ada2910da2d26d389120e26d0ce9135aa48d8b0997c0d8c197c0976d3719f85a8279c5473f9491b2e33f988a6ac28125211d27a8e7e7196b6632bd)
(k 7 11 0x58db24317b0917a334bd21cb45a4d9669414c44759b195a8cd12251af4bf0321a68896cd59a2d413db2a35e997335850cd8ccd44745ad65a22f4bf2581894d653d11d05d86e0c0ead18ed65b2b908e8af1623b0902b6ca0719cb86b2b4be4a46ca530d2e22c6d99483672f718ec669ecd10d6caea23b1923b299eaf67f57))
(k 8 12 0x4d72e28335b1c54117199ac6c5eb562f44aeae5a17a2f73f631721fd7bab278951b2cd45969101969179f06cb3f1568d8c324bd978689a52a3652d66eac9ed5d3e324689a4b91924bda2504814f9552aa511c49793d8eb44fecd8190c4344d63222a9ac655b0366897c0d9215142606911124aa2d7a5f27a9299a2f44957a66a4eee254cd45853c8cda67a97af4ba99a4365ec98188cc0c4a4c2132919eb442323667ea925a265b30d6688ddccd968ad48e93f1226b8c84662a9122a0ba9149ad5a213f8cdc5b2bd27a13db2a1b3f26297c0cd6594949b228b1996c3486a3303668465b296e553d08aa44d99888cc365acf4ab26ce67))
(br 81
(br 123
(k 2 3 0x4a61ac9)
(br 75
(k 8 12 0x1575ec244557a55cbf2d1b2294a7a655216c8a9518e9518cd3cc784f6a31d2b931142c5142751f97d7a1d486b3c408431024b07835a44aebd08721a995496160d3d5e97c5457d8e8acc357d948c1f5e334fab832632a91318a87512f5c5237d8caf72f3f08c964536c97a1299fd5c9a88ccff2e2533f19b35abb64d59091072ebda7a7c12d7aa78a52f44c52fd5d3c427862644c53d5e92f56cd97ed651c84c7492e6c6ce3c9994f4645ec264b8bab84cb2498a32bd2fa2a34b8e9691aa649695ec264a2f45ed4535192bac96334fbb83ab245d6e2bd0bd84a7a33c4269e21f4fbaa7abd98c54354b590f48af67a125bbaaeafdc50fbac672f03)
(br 67
(k 8 13 0x5c45ec3c5e84d5b2cd2f4869f0b93656f5ec0c6c8d55485167b095e85ca04465aaa914f171ccc67060e3199eaf67e3144058a5b0ea2a34f09aa7e5d3ac65720a67521a7366b641d5516caf53e0566e2cde5e333517a67a132581d5c3646aae50218ad5548ad3144058a5b18a21b710862dc6572d94f88cad420489425aab98190d45432b1486a2a54ca4818ad8a92920731145b1d8494a5a6586b6432881ae4ea6cc249691d9f93f4358a102793a90323a65e633f1222633f1f84897423a2bab9c49f9b08627a066c49ae8e7f4b6cc657b67)
(k 7 11 0x3246c95384af45e8a5434bd4583ab6443e62bd4fae49aaa646607770a914f989099e8d6bd818c92629eaf5165f1032a2956789f9b21fd4a1459fca436516992faa5922941b32952a7c4c8d940c5b52aa58a4fd030fe324c19fe1a8b12952aa48ca064a49aa1a756ca7d72494a8b642974f86ca494a3a1e45d2a7832073d92c244086b4d5224f89ae055126b7157e7e1228ba5881a7e919ec657b57))))
(br 79
(k 8 14 0x334335b2b92121727598af48aa1f5b10f9e81d456ca4f2b90a110f84b467abdab95c1b2c9296bd3c8d9668508a1aba6acd1b2b927abd23a5c345722530d64bdc62892a1e4f4b7091a2979f57a13d94b144267a52cfabdab93f040cfd9ac515250af42857a0756c952b515250ab59b4f4b84956ad17ba4c1d45c8d699628996482334f9e8b5c265f315e935181314cdb893d5ec640b9b897b199a86297b099ec745ec96ae1e45ca746cad42659210f9e94f97cc57a2e45ca6497af42f4cd8cc3c8e17240b346caf50e432325a6635b2d6262bd0b912f4f662bd8a93d8ea3217cb99725f6b17a544ae2d8455510d95c5457a43d5dce9e97a39ef03)
(k 7 13 0x2844a9155099cb91153644fd23195e88e8454573f8ca446c9713371d8c8d92e23374b4fe3b19c4ad42b4f218d3a274474c2b521ae50e2971914b1d13d8e84eb464a87ab9ef0313f55d9a204a153d7a4b443e7b155dc29f7798b242d6b252e3ad91719ab160f31dc782556b1d4788ea56ee5642f5733dcbc660697))))))
(br 128
(br 104
(k 6 8 0xcf0d55bc3c84b241415ba24a55aa4c499b2116b3a94a691e8e1294667f674386ca2c476aa8ccfd6eab)
(br 134
(k 8 14 0x504332b5abca4544ee27e8e13f29ab94bbbccc36556aa85a8b955d9e962cb67314a58a1b4b26533f056d9d9e1692aeb4d0542a527a2d45dc8552cf54259cabcfc5485ab0cef7756ca59a2644f866ddcee55dcc2a4a5c4cf45de4a297310953bddcabb9815536e254a4a9742556a999eae42eb473460ab33e7cde16bb89de976798819dcdb166f586eb572be9486a706ab2c2b71decb679f83bd2c66a9419f6352ece4fd6eabbbab5925c49799a59ca62636714b4a99b773bb0c129cddd67e33d3fb384bb0eef6119a3358651c4f8ef6751ab58b2d)
(k 8 13 0x3243266294a3a2943ba5d3ec50a352e3a2b5920eb752528ecb46c92d5baac949298c8d90ea4ba8d92ad192a16683b92d2531d64a8d8a016a77a5d9e5b1d0abacf295688ccb496a96ad8eb24ab864a2436546975c85165255e3b19129a294a1dd2f2d56b34948a2ca6325342ae9766ca65a2c2b38972d72f2d14bb3c7459e5207554ca50e65d2f1951b153f3f19e4fccf12e2359eb58c856896a333f4fae63a4e5094bc5b8c35681b3719fa9b095cc65aa28c59cb39dcf21dc9797b0c8780e72da6c3c61dcc87d3ca60cf96c744c5470f3b818d869711d5152d25d6f3f13f5a8b527ea396b3e329503aa552e29b2f2e2284d9a6a55260cfa96cf2d14987cc44765a1d4b3a1ccba5e333f51a7d8b35)))
(br 134
(br 104
(br 85
(k 8 13 0x35c5481830ad2758acbc282758ab34458a525e68e7b158194710c7311f630bd8c8bd64cfc8a94a4657a5a59303b399c58c4cc87738a9192828cdce0648c9a99b152d28ac0c25319c592371d6da791f3fab8bacd4a0d8c2b735b1a829f2c62c7290b9263a36cc76973f1310375a8b523ca69602d6eba3bed8c2e5a394c741294756a6dd1c667e16b29094d2d6b411159485ae8e631921c0ece870a5ddc6caff5707566c5516043a5ddc4703719cf266dfca086362b2908bbacc632534294b58ecc41d48ebb8cd21ca69767818364ea297772ee75b68ba90c2186e4f46caa4cf77d1d3c1b3358c85ae8ccf0da5a9b34b8e8b564d9e7eb7)
(k 8 13 0x2e4b53fcf48c93d6356a87033f1915ad50f6716af714a8c879648c911921a1c47a38cf018efea594ad464431dfe52c97babc9487ba164a4e4579eed7ca44fe72988bad9c52b34f794d2c579ef415a84c9e494bdd922625115b59e7e6d0f259d0ecf8cadc0bd8cc544f6ae573dd3e4641d496244de19a6fab9dc25e246072964bdd5e0f794ce4b4887150bd267362a4d90d95e87f4cc54a23699f1925e60d35ab8349a38cd3c364f2779fc8d6e8b10e36a462ae8714af75a91914ab51199ed5c2959a06690e3315b39dcf74f89156c408d2aa929262336534b0cd3a90f41368a5a1c5e8aaa83033a9e512b50bd6692fe19154fca20f257c0c59f473f36c64568b6297a3322779fc8d6e93))
(br 92
(br 108
(k 8 12 0xa8c742b6af292a210f679889fd9c08d244bf779fadd5630c272b79f84c67f672dd5aab94d2c17551e06ae25357aa8bbd65510baaef4fa8c767f23098ae29aa53853b89cd2c54752d544852e53232966acc55b2d1999fafe4553fab8c325d571396a8852e335aba8eea04c67f9b5e93e27f9b5ba8c9493f40f464553f28e6a87b382e21d4d528ddea2431299fa14b8cd59a30c4fd86970ab1dcce955dad3e7e175949e606b712916f1d9886adc65a29a6066b630c6dd6a31d9fd9c94a7296d5e9719)
(br 102
(k 8 12 0x1332af258ae3491d2c60592a0855d5e6a3243591264d064a2f4a0d5e3a28c2e2c95070a89102a0ab4a884aaf4d550cf65b390fe48a06246b7519033dc96a8367028cc281649dc48f0210aab489232af15a0ea55a2ac4ca72a114b4c8752d29942d067a2cea12462deee326cebd16e25d2326b154fd464fc8755d5e9f291154f8ee4b8604d61c4fe48af41c4ff2d085a892245683575b82555227cea8727e1fd16b7558b3cfc9f97f578a888750cfecf811154fecf2d2464d62a5454f9fd5d4645414b94a7eae16ac9bb9dca58cf9a935a389faaece870cfa8957a088948ade0719)
(k 7 12 0x13d948a59c56ac30b8ce49ead26362b4196853d038110252c81ddd2f71097b4a2b4194b244555a0ee3f922c3b98bbd2c5c64a8eb244d5715696b16bbeb02a88cfb8a867b2d9c96912d22ed299b0c4b6ce4b68ea39889712e3babc4a8813cadcab9355dd2e51d5e5443ca856f030b3daf3e2144b4d6a9b496ac31494d67212e8ac0e8e24751102b8aa34fab915262205313a9133fb3a8e32d5)))
(br 98
(k 8 12 0x2c6c316a96d9c4b4b0a0434a853f571461e5420791dd46a18a8d1a5f3f2632d5494130c15b7f3ba8461946a08b74884fceec312e9f50a659b19292b4851d2451cc62a133612d3714640ef6751cc65a2c25b6832d72b244a632a38a58a18c8c9284b6795b8bd12a12f2966a7c4feb24a59a15e96ca47923b3fa5add2627e0b64b49ac66c73f3b92db392da3a5448eb25dd6794b358648c9fc644b52e6448ca5b619f88ce0494a5b618a92918fb0cfe475723296d1c2457a4c5921c439cc53e09f2f67f1922a98cb50e08c8ef31819e42463264cfc4c4ee262b09c53f2d5bd9d46d9)
(br 108
(k 8 14 0x7766ddc852ef4b094d6d2e678a5e56467525a91d142ac413c8b72f50e2329199ebd2cec95194f51d6712364e448ca475b668252a4d5d6796a46bd129224f227e91a935751d46c904b5576733855eb7193bb34c36104a632b719148e3a4caad9a4a42973fa4c8c9f86062b35b393fa5c657a9104b50ea95b99e16e51d2d920ce8b26a9f3544bab6a5b259aa10679dd5903a9e56f4bbb92d5668e4fc3267e4fe534b192a28b7a59758a852ccb910cf4396fa39fc644fc9fb24861937d051eaed771a5cb6cf31)
(k 8 11 0x4e6b62852d9fa46cd07f28d2d0bd51c5414667dfceeb5508ad9579f93d98ce49f85ea8e632d5489aca475354ab867d865a2c33f05be8ec31533e069922a1129f4c88b157ad9ddaaa166c6425cea15e819d56e51c25b4b3aadd8603bd5cae069449dc7f5f22a9ca6275518810abd7d02af284408a355d432d0ee2bc6781d449dd022667759c2a55f3bd5d43290ce3b92d34361389575143bb551550c648a94bb392d56c2bd03c6c568e12e454ee2d2b7612464a6b74babd059ac9)))))
(br 104
(br 140
(k 8 12 0x16aaba5eaf08650adc33e6a5942e55667cd42d6524fc27fa381cc63a02d4876355c566a87b380f2b75e944cf13e33c6d0da679e56e09faacda67d9d0f1da585a5413acd427ceb290456febba2cbbb2f3f5bc8c4fc2e51b45a7f355b82b4eb292f62a510b399c456ce8755894d342aba39fc756e6d66b6419a5ea7c474bfcd59ad95b81b2bd2ff1d4fd2eae2ae6cabc2dc933a9920ae1e56e8b5ea7c13e872dcea55d922e45bcf4d95eaae2a4d4a590f978a39fcae8859ac3e7abd3540cdcba7c4d59ad95b91d0bd4753f4b13e13f355bb36af230571dd7a55d5e042a2d7a9f2856e09d2e59a753242de7a6caf557152883aae435b2411e8ebd15e3360640cce4744feaf0343aac297a33b8d92cf49115a7aae7e24b4d2fe4399a7324a98d94bace6060ea9517a3aab4206ab91ceaab45adcdb09)
(k 7 11 0xb743c0baa1d570fb3b6451d9221f474f81757b1529723052da57b0f5b94b29687cf51555c244bd5e25f0f48d6e33c40e522b294b3e82b511b4f867abc5dd7fa4823dfeaeb745c8dca5a44f6d25a487151699e92aa51572b84aa95315b85baf5570f066d4d6e55d3e2bc55d2a2ae5b6696f17ab7c3e5e7badd162dd5755c8e1325))
(br 140
(br 98
(k 8 13 0x811815193a27ea33ca849a90256426aa3a78bdc0cf5430323a476062ae9f2866a40c2cebd9acc5aa246254514f855cb711ea45b95225b315e95d473f042922b74a850cb4a289f17b6596cc5470364c249189f2265a0ae23b31438b88ae6964a8c4a99ac3246649318e8cd23aa394a7e7e30c17c204c62bcea9761a544a8a16689761825cea6103add6625151a7e6a19ba7a473f14f26b1502e93e5b90f3fcdcc547670b79a85f1dc24546b79faae28c4c54687029a513bcc546b7b3d2d7a52ccd23a2459ab722a4b8b72865227cbd23a4fd3e4257ab798a8e06d9)
(br 108
(br 129
(k 7 10 0x14b2829882cabd56d9ccd94c545ba7e594b5678bbd2e722dc51d9ca885596f75b3d2e631d0cbd853e6784bab455e82bea54056dc4ea87ab84a62a9f5bb36ea19e972dc63ee25e9413434f14fb8a837567d5e9735)
(k 8 12 0x27296b549189f22e2a2c71522b2db389ca471d04bd46ef2da5af45ad952d65af2b716a85bb34584b5b1b569a2469c8a342dd4b51510a33151b563a4b42d65a5862b291a352eea52d6b1d4f88e8e2d545408eb74595516e3b9d44743ad56479925547830d58eaaa554aa97d6e18555766233bd2c8e8cab565a58e2b675ecfc569aa439462dc2df0aab668c29b4ad04c4a27556a8c9186156a569b6cf4b05b8d4ea1d41464771a0942cd4f88121371584b895548b34262b751836c6c4c4bea343d9c5df2a4088b1dd6705d1aa44674ba81b88c6ad2a6d9e634b5e827f2f612ee0ee4ba8eaf831169f830d9ea13b89cb3d2dabd2c1deee29f6119e8ad06af752c630cee10c21a3c4c4873f43d9d2b35))
(k 7 12 0x14235a8c68cd6264ff350bece5473f05e90e972856e4e4b557939273612153551c0c8a9854557a1565ba542f65a4fe3a5d62aa3819310772bcc21576194689a485c48996a8cb3d5e7ea908e91d9fd44a21b48acd415d467522502bd0da2d34b5b8a898425eeeb3aea8151c0daa5a42857aa31518ed5c56cb8d5e820974fa6410702bd50cd45b94f518da475120a3e5683358ac0d9b09)))
(k 6 10 0x1313944c5aa1694c57ad5878bd4c450b34e591826e45312af5317a2f6d2528bd8a9292f494e45422f4b49c6e228c2f65f6998c0d9309))))))
(br 110
(br 81
(br 123
(k 3 4 0x10d1625e99329)
(br 75
(k 8 11 0x3663aa94342c654e12bda78b1a5b0d1754088795392c2522bdaf84b5b2a90c9292a9c75024253516984d4d22bdbb86493d5ed4e8e6315215b1d2133d5e8a91924f5198eaf4b622b8f0aac571e13d8aa32bdea8d553cb8d910264ab30d1b21b31d4659ea9aa44267a26a91135488c1c7776358caf6af3f10fbaa12119b8aaa87d3c84a335f1a971556a60c52f64b0917143cc9b171d1ac66ae1566aae452962c516b13898dd44c6eb3d25af68f03)
(br 67
(k 8 13 0x101112224ad13aa421f3d84af42e5020d913e331d404ad548ab4a53d0ad47707195ecfc2bebd9284d6e2ad0a95c97b0f0aa40884af49f1d8cc0c2d47555842c8d0f091398da5b628d913d84989307718ca44055279c632b15ea7c81855b657213587a7d8a40c6c827cb56281aac4f61209e9f31681cf6330f5ed1c15aa98c83ca13032a413f192d85493e4355b65720ad549bc474d923b0354ac59e0911b458994b69f06cc7512262d5126b18caa58a2e45cc7509098d3e3a1e4d9589946c8949b35f43e2a52d0f84ab443c9631817d62554244090948f546a3646ca042aaa22930f40cf2b1d088eb642e4ea811b284a44218d91c4aab127c657b67)
(k 7 13 0x435034ec8197a5b061a2e1a232d58190337d7c13f1522ac929f09406ea424a9e2c81d7e7b0f1354353e324812525689321632351298ca767e466062e44fb145ca52c90ca8caf4b60756aae4c315a464baa063a46522bd27e476a64661a819bebe08111da9cf57b0926b01040e0c755e9494d53e172d52f60719878a90c927c939fc64285930d919014345e93587909c7a2c648ea9497a9f1358cc0e9757))))
(br 97
(k 8 13 0x36501c9c3c8c93d465573f1290652b6e29ecc5624f6122ac5693e7910f4f82ead5333d2e28e8d62449ec3f12b18caf45091955c3428516464a136480a329914b3cca491cfd3e01aab51621f354fd2c2463284cf57b57043c47b3cb63211c8c91224a8aa5a8b23ac6922cf0f10fb391c4657b3d27a08bb3c3c488b3b6516ab23a566a08b8ccb53386d1c50858c65b21829512a1b255e1f1958a2c2ab152e319489578ecfd7a25b8f4fc650bd5ac661a97)
(br 85
(br 67
(br 179
(k 8 13 0x2f4c111d609d442ab468a5a2836351e2a2f45ea93630b160d1c2383691c562f4cead8c858c6460a342d5a33d0d98d87560ae63a3313f5a8b523aa95e827c64a29630110147632568d423a2b818230ac9e6160a4c21a754093e4350a5489f1b281ac40da075238e2b98eb667e0c31d2b606b568813e32d9038c65621194767a7527da2b513e0e24f8eaa57a2d48ccc40b21ec75026110a6cae41038ea04c246d3423a6d2795a14181903d08d42d4ce23b033a8bd46d033693e3223a6123b03688858243)
(k 7 10 0x4a5715545653dc9c742b4ac9b1bac76339b2ea4d6b24a4d19ed8c58e3227a912b64a2f4c1232182b9acc941225aedda33d8ec0c1625b60a0608ec257a912d4278b6c1298bd152d117a3a95936b04869f06cc566a2929aa3b154b6c62f4565831518226ab15ecb48616a60c6486dd498d648aa121c63229f1d68cf60747))
(k 8 13 0x8c95f84af42f4698aa12d119257c86dd40c68b489d57a95182087195e84d5236326ab1935c9a2c07545b45b233ec99fc27a2d7a438aa66175cfb273127b1d17a689831981ac46488490d6caf4c9ba827c48c0e325a55d84af67a15426b938a91d4f13d8a835998869f27a344c18a8c18cc0d621a2c919257e32bd1822a486b06329e8bd489ac3659e06b48c64466e2d95e8d9122751b24290d92952c6a38918c891514d98e94712224571c8a9f1915248a8a6cc74662a4464d15494f608bd5a9f48609ebd152609a526b1b399c2f67e10948af6064d4bd1730d17a1a4c73f55c0af8cd578190903bafaef8f31a457b3d3583a9b2bd21a0eb3f9e86cc359ec94a85f14c568860698eaf4a73f0d9b185ecc68e4c63a172350bd33c66698cc0d6297))
(k 8 11 0xeabd02f67b9f879cc1b2b92185c90c299ae962f421843cbc3e7b5716240c1ad92232849d57b3d17a238474ea4f21ac61f4716268992f706b34891a14865e94b1e572206b117a122a2c75634b1192075f589bcce2c5ee1b240942bd0f2b91121a63220357249b2b14bb3c2da1e23ac1ac90f9e887cec142c1a5ca49e8711f696bdab858b1458b049e962a50a229486158609a4b62c4c1454c996ee6162c10852da9696183350b139af61f6733894b0486816d826992b45ee93))))
(br 128
(br 104
(k 6 8 0xabc3c55d5e67b244f95f18cabcfc2c54a9f5aa4c499b229224cd98ea333f4385aa249296743b049e91bb3a968eab)
(br 134
(k 7 12 0x8b5545585caaecf4b1b228eaf3328232667252ae14757a5810eabb3b04286d2c99fa732927e2e4ab6780daaba594b4a51a52ab582146890a5ce8a5c4cf418d4652d1213a25d565197455986999eae412a6f0989decf4b6186906cdd6629ed1c97559572967728eaba5d46ad6484ab0c4c4a53792e12f570a564d9ec2306b3cfdaf10eabd2c9756a8d8b2d)
(k 8 11 0x32464c741929f51b14568097679a546c90a36cae63a2968c864d94b596a8d8a46436593a5c7452e3a1dd9221d820b5a59dc144b53ba8d8b2d062ca65b574fcfc28d722b5820cf25d6225b0f52a8d8a2322ae3ab910e0dab550887957a59e433ac48756b042c526262b516796a630f51b153e19e4b45ca356b19043c6f56a7d262334b21f4725d86c12ae183452b46ca72424d956ae632d514b8c8670b5b39dd3e296771092bc9d31a5d8605b9fd5ca7a32971aa25d4a7751b152b35)))
(br 134
(br 104
(k 7 10 0x1725717aa117ac914237a46cf17a5094755cf764abc388874956a51c714953e9322a0e33d1353ca4b673382c6435cc0c298b92f486075b4a2a43818bec644657383173599fd5c1b2a58a5b6486b99f92927e9884394ae52581d9d0eab)
(br 98
(k 6 10 0x27c1926d9681b4ee3252e956cb0c4885a4a996b26624545c9470c9c0a6367b5cb6322832d728c921d4722a21d472dd7c389724492d43aaf4b13f648bdab92da3a5db2a3)
(k 8 13 0x117476188ad5c4acc431d2546186286923b1155fd465f13196a5632d50c9aca9617a64a8caca963ba481a4f243aac4b89fa5d92a32f8c90bd608919c94b0daafd9e631904b83155af45596751b26632d4ab642d863578ababe522832d12f2951864ab47706dcac64cf0a59dcd625b8d4cd2ac30c617192b244f54227aa15462a9fcb6720b53bd9c2bf3d96d1e622a2b889fc8e9f5751c378379d50f678ca8daa12b1912d28e4bc652ac32bea58d550816ebea5b556a28ec3232bd4ba8c989198a8ad15a955649691617c0dca79b9faaf4b4b8c6a6b151828ac0ccd93309ea3c1cfc1d65aacd1c94963253030854d63b3f8c8a34d42996d304869f2b65b6743aadb2b9)))
(br 104
(k 7 12 0x22a4568e4264ac91b22b89195eae20647a3c6422b0fa396948c4c467a3aaf0f3964a1c49ed5c2e4c14561f478ca7c36632cf0b28188e90f579f84ac6472c956a2d54716a55e4725077ab94b6cc653e9302b57341a3843c3ece2f4338c15241d4c15aae50f1d16259cce05310d5ab943c56321828a93d5e84364d0392d5c17b0f929590da4d62b3d8cd1e12ab)
(k 8 14 0xbd6182f52f232cf0f5183b92f914c44b9313bd4d9309394ab8ab27a8aa8d7a01995cd66d33c0f27f5eb0c2b93f3c92e2b4970bd2b87943c3e060812c55a3a9e4c92ea9fa069784a8daa077678bd4f9e456a5c58e2a206b3c5562296bd2ee22a42af5624d52aad4b93504fac4873f1828ea2b0351c5e8950daad14b4f93c862f4ad476076743aac455394b452d2f3f5e8bd0914bac45257a3a93e959ab0c8a84750f3f57cb61133f11213e5b43d9d57a581d4bebd5593515226a4ae0d4b5ecfc56a3b034ba8db20f21e542a343c1630f51c0c6190327f310975eac54605eae5473f64c2416a954f84baf4063a5cd52e95618b3cc413e87b3cfc8a8c92dd7c4488913e87b3aaf4b17a2a448af67e2f6069751b658b19))))))
(br 110
(br 81
(br 65
(k 7 14 0x4f57b534cc6297b0310f48d1648d3e2b48ccd42f632466539b4cc32633239f8c52e49ea96bd81d5c17a434f8bd81838af48c8ad9e86cc7414e1b7d0a96c97a30c6706466473f123b5b1703ab8a933c465b2b913ec506512319628b93a919153316caf6ce871295285ac359e1d43a95c6a88c83cfacf5e82227f2047525af412f16cbb3e0697192f7)
(k 8 13 0x16751c4240b5e90327c84ca427f3105c74ef4b2127baac5dcee17b6743c3c1533f252f75593d0f2c92a6438eebd262466af03878ab464131b3ac57b0f0bd55a473f3dc409b24fc204fe635e81f5a11aaa64b81a5c18d2e4fe46294c90c7030638aa12588813faf61e7705e2c62e1e0565731981c3cc1881c677723ab8a5b0c1e53f91a96193092124595c9387af40bd8ea53d3a58c1af61e3243aa96c1c65bb91d5cee40c1276355a1ebd19e21e91a7d8a1627d29650962935ed5d0e365150ee5088cc05b3bb27e15733baa970d0c98891517311465096a86c964913eaf451c9117a31c3c1618c425196a8813eaf497034b9ee53))
(br 97
(br 74
(k 7 11 0x40c4461e81cc53305510c8b559752eb7b2c76787cd49981862a26a81c3e2331ba91b223039e82d63b1140481a462d66b19ab95c466964fc5ab164611948a1a9988cd2e6a3313f8cc8eee2228eae74bb39dc8190d999194fc4562349156aca970d21e2f759a3c0e625745a9831d098b6498d8511d1c54c4c666a97)
(k 8 12 0xa8a66b52af1508b2aeaf3f0998c8b399c4cad44cc5622bd09113f27ad45aae63210f4cad487a8e566af1588c0c52c88dcc861deae43e8e247579f91d0b5abc649883bad633591152d46aae63233c51cae2cf4b3bad6233d81967474b392916b31ae96755e6b190d58893124424c9e15c6741c456a464285aa49c462b3d5e9e45584b14d2e3395b11d10f477463bb399cada5d164fd1d24a14b56523238cd5c5ce3252e3b673b80d9d1ae667b38bac3d33a3cc425cb8aea2eb7b9a82899e074798c541e4918a91d5a9331673392f0f929731947725c207758aa674798c4443d0359cfa13f66ca20512c93cfa913b92e5c54759c56a1e26a9ec3ece4d5674f68f8933c657ab1))
(br 85
(br 123
(k 4 6 0x4944f63ac910d496c630418d825ec966729)
(k 8 14 0x4450140c11675648755ea546893e2637b263a381ac422b49648b9c0d7a324446629eaf52a111688bd3449e4fccc13545662c1b9c0d6211541b248189120c68953033f926bd08367893262d95e9929500de3a7d23a609314959e9181ac6ce67088ccd7a244b9122bd818811b2bd0cf1d666c94a85e8cc19cfc23a88d1ee6066352e4770358a5c8c81563ab124481817461365073f13f41c0c86b5688d952d191273d4244653d9f97311954a0e06435e82c53f233160d0c763286cd6e703609091822f6124f125baa7b6313db185d6623bbd89ecd42f4d1306eb31b9c0e8e04665243b1cfc46db2b9129465316caf40cf3f5a8152832188333cfc5493d7a4a49fe2d823042157a51d828d93ee693047562a9106b18aab568888c75252a21524341841a44a933cc57a49422abddce8f3160c0ece87))
(k 8 12 0x27abd17a8717a2558b470818b93650679ab83c8ae830755e90315cf256d630fa3a2c10c3c9733987921af61e2bb290955ec3c0731baf43990e1f7333838af421b4b608d95e9e460a76304a20f27d5ea542c64625454ac58a1e452cf243246735e9deae43c3cd6487cf42f4698799e8e9312a4c4b1c467a2f42f67a792329517a52c8ecf4f22d52a570910569d5c83c8ecaa90c2db16cb85d6a87ab8a5af45a91d9888ecc67e87b39ee48c7b8c9394d21ee3deb70320d22424889b2953dd4a324793dd52bd106548ee4bae48191d103b3d7c5b15b8cc8cee7b8ad8a75323b034bac516cf))))
(br 128
(br 104
(k 6 9 0x10f54c93192cf29627e83ab93f08ccfd076743aec0b5889b28311d9fa4ec659c6324c648d924ccf33a3843db2430889196ccfec64a51d49d9d0eab)
(br 98
(k 7 13 0x43d33163ab841cfd0f27d0ebb02a49f8ca0d4b43f062430fa3843f1641aa45a8b3cc4a587a7d0e064d9e6252d2c297679894b0f3b94b1dc212c952a54a94ba8c2ae5725e1e4fa1a13c55e96772663661f752620ef452574699c6e42c3)
(k 8 13 0xb2c84156859eb2413b3560ad42ad825a52927aa5ccc52d2a30c6d3054b2164c3414b86ad5464650d07911ac14a8ee4341854b3d45c8586d50a95185f12a8712a54b3d7648430e430f17661833c41cfd4661e0e43196a8ab187191652cf572cb2192c3d820a327e3b3f27a61821531b2c3e4a22cab916b3d2e3b212be365292af21a5c3592ad0d927e3a2945a8afced5ac9153648aaa96c9ab8aaad5b31d11d21f4d518d961831a8c1e4c15094d6cb0d2a04fd0783ab95c61aae771869745b56420a661c3c60ca330e322ae5d5036d9085b696aaad5198eb6427f838c94d8783c9434d2ae25f0719458a358c90b0c5189961c3d2ad59a9112664fcd590b6455c51c45aa30db225d574b504888a3116a190b261ab9)))
(br 104
(br 85
(k 8 13 0x3a92a535152329541d8c46d93330a0c861a22b7b27a8317f98dce330318b9e9065d46349887c950d9993327c14a0ccbe4f49deee65ed7323a8ac645ec360640c2f91d81858e6a9541c645a91b17b03988418bd81c3e4b1117a9293f081cc494a073fd1d2d070db399c43c7617c54890ac719ad93d2636492c3c05d6c9ed6a834f9752eb155cc8ac64b68435cc360608ee2d3d81c3d090bb58e7e2e64f2ea9ecfd264fe464949198b60e7f1d45607190545251ae66430d95aa0d3e14bd3a0e06091e0d06b91075b9fc36ae16a5e9316c90c5cdb24f1b255e324a46c96a2db35abc66c73f2962a4be057738a8830d62f4b541c667e932320bad2d7b8ecc408321ad4c187c96222eab1cf5314fc90a634b86c0ece87)
(k 8 13 0x17b1913f296b98c88ea334b5aa1c24323869238c8d3c346a89d5c92352d6b1943d5cf721a246771833389527572838c88cd2d2330633a0d420a5904ce5ca0d2364a2c10fc1a0c90c8eae54c8c8ae83a397305aa9696670a54190d4864614b4861b233bd5c218b552d1d269f0a4dcc4196a87b3848490c5464d24e77311564ccc4a869438874184fc56670fa38242798796abd24ce51474188354e1e91c245056a0838ad1d9222a2b97b472a62eb33b9aae8787c464a1e4f71922e627f23ab95c2f99e427be7490a6641a967f246c186817d07630832f93f732428aa1e43d3e5cd264c54b4fd068713f4188321b219198b2ce4fdcc48e7e8343d5c22b6322a8786a962473d8b51d9277b21e9fb9d1e32bb))
(br 134
(k 8 13 0x14b29622ca19183cc5452ec298ce445c844c67227b6722e42a919e484b561a86321e4a11dc3b942c364b5425413f90d85064ab26aa20c60993490a4d9e7e99ca45aece266c1abc86965cc2f60721206438a34b890d5ccdd9d073f2af4b8cb6406399ca481d0556242ab1dca1648234ab90cfcba91d4a643332ae61854c4460d5c9755d2c9a8bd9089a947753072108343d9e7e18640d0f6727357a5c65b223291d5c4195791a2c106a942854ad5b2bb13f48eee57c8309cc652a1938d9091e8e13f5093f3048321142954bb0c8ca6255e462f4f727ea39ee5721c4382f5620c41b2490c8cb2a36aae45044fe42bb648c32be1dc61a5e96c929630683060d075759d7aa3149b3a7c4bb0e7f196c8672ec1d4f2a324281a9656c4d521ab890d26ce839fc644849096335a8d774b866e7f21abc8daac5)
(br 140
(br 98
(k 7 12 0x22b4727e191abcfe46a31820bd2a5073f13a54c0e8a15ac32ec4d6f626aa14e851a7ab3cd6c6142839faf443d86162ad0f24ec3d47038a85ea7ebb26a919471dc1a9069781a8e12d528e17a9549898a6b7310e20ec73f0b9a55269f5d86b1675e8d59aa543a81449f4d509154fc85860bf3f51c13f4197d7a4fa1c1126ba59dc12184c0c20caf3f5ea5d46d9)
(k 8 13 0x45492c842d6ea4fd25a8854cf428d7b3f40d359c81dcf2ad17b4fd861dc1dcf3754fd474d106bdab61dc97c1a468b025ef62147945c85861e41e55a9720d46bd2724f4aba8f21619391620ee409e48bc8ab42baea6642b9542b3c85745c3d47038a825d07032ec59d7a4fe4648c56a5c15d7a8381a8e12d5061cc57a2344181aa0d46bd548bd40c5ea142a606b526254cd63a2f430e4258a5220c58b0c21d06a35e9f62a107030614a952bb30ca588192cad4b8bd40c0bdc1d5e7e8195c8741a8daad9))
(k 6 9 0x5f087c4531a9841d1498d7552a310f0a987d4d4721040d2eacc26461832113a5d9471124259d2151c261ed5282e5)))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide)))) (redAt (p := 113) (hq (114, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3.result

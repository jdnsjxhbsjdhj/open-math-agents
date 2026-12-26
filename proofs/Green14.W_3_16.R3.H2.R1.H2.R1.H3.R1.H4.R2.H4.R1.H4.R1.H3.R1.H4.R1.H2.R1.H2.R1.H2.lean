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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2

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
theorem closed0 : ClosedState 112 238 (0x18000a000020000000000000000000000, 0x20840390200000000000000000000000000) :=
  (br 98
(br 130
(br 75
(k 8 12 0x2a41de2a90d24072998ac442b6932d1a25c4ee26cb8ab65a2e2c1183971825488d18251cba6cd188cccae8931a311b1a5a254126b09c6c6c18785ed837f1836190cec5bd7f5dc86c5e6617f46ccc0879f39ac7379d8b0cfc90ccc86c5cb091905f60ab4ba64d334fcec4dd82304860a956c967e1bc9ba7e4ff264390d95264dc0ee68d8d519bc3c235716082c9329d3072e274c14d846b05a3330912771a266d10a9245271966cfe235b037b45619f8a9244468fa48b4446ad319066c362e8d8bf9199bdec9f8a9de922d34717b9bc56765a41825f49ab49b1713f9824c9de5b43)
(br 60
(br 59
(k 7 10 0x2cb734cd9712d50e3619986dcc5ce1a90d2667770af935b9c56765245cc60b2f32b2d0c96aa62c8a99aa59586bf3b8dd9c32d1ba190d17311a61ef4ba43d513361b49999332421663699dccb08b2dbee632d792cb49bfc3e77172c69990f4ce1a5e519bdaca45521069466f74322a34ae333a492917f67ea250d7fb18a9cd519bdc542458256abb219d973584526e7bd2a70d5965b37)
(k 8 12 0x30e8fb096c831334d9612d896a7735087a667fb9a6cd24d5964722a9988f1a67616534ab65a12468ac28f16368a322c9bd2622b3321e2dcec266694d8999a55b2d239152f690cec8aa42930519a55b2d2bcdc16551cfe868d97f2344dd731b915de97466c36665946a89b504ba2a30fb29a67611b670b22674359c5e6f0deb0a3c5951a574989dc851b65c5c48a6a4852d24ccb06927e8da4d2253b093f1614994365c6c0d248e34cd46cee3219a8d046cd6766904690d9a4d45948a4da2a7))
(br 55
(k 8 13 0x2c896951888dcd24c89d4b5833312d9dd9c608c113a9d851d0e5a69152935691127715277218c83690f88d6c90ceda22649b26615b33968bfc3e766931a8aa5a3461e99c448e232bda4c3371aa9c444ee33154b45255a2f73b2d846b04a949c84ae066924694991ac128c2a269171ad9266627c592b2696086a9a5329d3bcdc2a61e153114867e32d630a9b29473fa197331b1511a2e76f989511495074a36d8e6f0f066b051b219d84c9dcd788d506e73b1369b8a9b9c442761a2753254d266717)
(k 8 14 0x29b344362e2751b3ba44133299dc9b4e9a246c30e5b8dcec8dc452201fc5a53294ee4da74538ee14c299dc1dd9b994fa4692592a2689112871b4884d8db5d24ad122b35608a8a74d104d8ef1545d3a5863691a485b25a4721e08e4b51bafceece771a24cd22a7b49a409336c6d9a485024844989bd84633f16711153dce771b488cb1172433736a4c2d890904da23677488e4399110db592087713736a4d9a26e77489258319099ace27e6e77137999a4e61a53a45c9f29c304724ccada374913f3b0f9dd22992b68d88e1473f11a2ba4cb88a934cb66e32d218b92109bdcc48d0d2688cfc658934454f1b8c8a9244908b2aa418a467e5ce369315311688b88a334963446b73726e96d0c2447fa1c6cee83))))
(br 135
(br 75
(br 149
(k 7 10 0x8d668cdaf91e2928d175b2d06fe850a6b348e266b1e9cadd96ff111628688d2c4589037528b83b29dca8a9a546c6534a2d8ca2899a990f062237f35ec2d8c18e9b73999110b1c464b8329a88e7eb73714db18d519a8121909464fe4d450502a29099a9de9216440a14a8cd62257d6f31e29b65af9fc2de9fb8cce5b97)
(br 173
(k 8 12 0x266822669a94ccc97ddc2361b17163cf86ae44bfd962f3b0b15065210e620e7219d8512648697b92ca66e1623f193cb840a6c8e213932586c30746213a33984bb19ac594fa21aaaa6525154e64397d5c3a92f4c92f8489f2c6524644c9621f5ab910ee9f9d9410772eca42448bb35024cd36924a5090f22c4d5608b18490c334f24a5837b1194265e334096cd68ac65363b2a143790d594be11a6b1bc0e5825f5681a9ac831495754594929b491a5f8c8991332906aa9ac49d16217c5521a044c860a13971824ccdcbed53ba4c54963133151a2b8b348614566efc66dc43e866924ee4dd5cd56089919a264e6d102140a6d3b11)
(k 8 12 0xd5a6e5cb7aee126969d496a668f531aa0c693bf88d98c199653b9fede29a5fa3cec3b8b1498d5536d22b4d1222472aad287db89dc96e24d29aa34477b8e653224d2d1824ea5a68c45521334d28a391a22ee9f19ab13bdc693330e65c48b8f6c62af7b0ad4662b6325a5688d342b11ee0cd61aaa08ba13548e86cb63091d093b7b499635368e08e9929296d1c5ecde0f37b61460479bddccee1838156a4ea62740958aa536328b751c84f96277b8d24a6cb4334b9a75533b96954d3645465ec74568c466737)))
(br 59
(br 60
(k 8 12 0x12d9ad254d99dcc2665f5b09b2f34d212a4a9b2929a5ee2a5261a99ad9612ba90921a8d6e77570536f25350da4ccc6a8b2d36de4546ad442dcd6ff3bb98c9ac73b22a0a0a3f2f4986cceb643457551b9949b1949bab0765043af8ae90eb6cb95c5c26529193cba334d97899a9812d40eb44b4a749a6cbe36282a68cfb2cb45752d2b725a084c903414bc576f24b541b4a369acb95d9c58ca6e0cd65cc96d8d9e13335132930d2b8b3ea61579aab4a09ac2ca63b18488cc29b65b08def6930695c6fe1291bdeeaecf9d8bdd34669296090b6514dcfcec29b71575652d294c3494a3f2e19eb95e43070dcbca6f757ad85ec72436e3494b66737)
(br 70
(k 8 12 0x11b609fc84857496995ca148d85ccb55126b091284c9a435ae75a9d10946cda2ce931726b609093052b0c197a57673f88116426e8a66c642b7812086b5268a990430b26b2ba4b4cae50a236b9204608a6d2502631722e59717069ae8d6994ee3484820a1299334869514252daeae50a2642e4b22b699349ac248d2814e9bc689822cf2b2a260d6e32848a6a7c4fc455701ae9b2fad82969aa0d9e56cb5cc9456e5e293355366625b4d12d8dd4c5968a0db8f2969b2bb38a6d6eae29a9113342cb418d2221b8135b04524c60c66b4ca766e45466d353526acb29a4ce6b0d0c18c93b84d962f73)
(k 8 12 0x7f498398863fd36df672ae2df2fb3867ece6f5310a4e89dc9929b199309d409327329b63040d34993994db1ddc3f81f86ce627487579789d0b9a653a730a2955224ed8e6f5b1aa288918c963a08731114b70643122cf9b866c44b48a349682cb0a54f89d409332db3cac58815b94ab5266d608608426b64324a7c10c82a2a1243458cb57227cfa994284c8f41ac939be441a5330d09e283572821ec466e09949cdea609949cde777b088ae7771294f911a0cdc6e2522ca04990fccc238812661a0d21a533411339b8535336795cb53e434e8b112baea644c92b21dbc4b5620c6854cccd466f)))
(br 139
(k 8 14 0x869b10a0ad58d6d3312653126308992596c6e0d21b0cc658ac2ecd2530965b23a3c4d53b3496733d267f0cb9d93b4cd360d2c123284a141a6e691498304b64b2666303450ab29a57627060c648ca152631a92d6ca624cb63718d60e660662d9a576474780a8c44a7496ee66119183a72eaca5f9ddccb28b9c366692d6caf8a6d2511cb86356ca4d7d1e43776446cf2b3fa342d8be1a35b17559ecb2b3f895d944aecb670b68f084e4c65e6f63ad97c6e26e214216c65f56d6d2b23a0c2c7419294194a6224c5457634519b1c466e28a690b1cd4d34914da8c44a08b651b2e562ca58a834514d46962a0c545f5194c8a4a2a3d176535156f4ba65e251a2b55d58846dfecb359d89b5cc1113fdcf4e4708d2c45f4d3a7a48b9dfe7626b2b889744688d28269a4c36666f)
(br 155
(k 8 12 0x15a176324b4e65f08cdee76275328f133306b9cecb64ec4ea64e69f1262f94724cbbaf665e5b33479e458d26445a224ca8c46320869f95a0c88a5a5355a4a427e53652522af29568a6d963293129689513063311ad92d25aa6890ecc349837babab469ca29cf4234c6426b21b0921abb46762a3111a7bad34cf911cbd8c5dd9c5367688d6e566f10a18254c8685099429ccbe05b1a5824e9ad3e69d2514d88a5b330e6bb4784ca1442a6c42815982693029d843c5a15365f04b2d8994a499cb4a39773b34881302511d50a8f3c8690d2d11118cd6c085d590d3f2b4195326d2b1361f846b0426e5aa91a29d18c44a2aa64a666276224cc33f03539687310c0e6994791abb9d9a415a68d4f56256995d8466b699b19332ed1e2335b4cc5d88ca5486694f84aa044692ab128a9939a14de47)
(k 7 10 0x9b01ea650a2140acd242dcd365f04ee6a5eeb6694d9fc8c92d46ece15a2115525ada3cb383069b2fad967d396711965d6e4a10a0f284a14e65f0c1274d69f1355353a34453528add353b4f9fee68d0854b6ce0cb97a5296d9e362144287965c66b683)))))
(br 140
(br 75
(br 149
(k 7 11 0xc3c24a6cfcb288d2049911eb139cb4534246c71d9f937534afcfe5b11058932431627fcb866a77210994bf2e8ba77091639bcb74210291419dc2c59a0d5c3e9cba0662d9fc3a8993e90d3e23421a047d0b12048da2a46ca85)
(br 161
(k 7 10 0x4251b11a5a48db293f2d2128d99945e7627c40d965a771061632dc889511a6128f3bbd8bb9dcad887374f9251178ec2458cb6ca850336933f9b84fe2f912c77b237652f881102491fc8da44bdf5cee30c358ee910ba5f0c13e86348b451a25a9bcfc6a92d94e64969478dd96d293)
(k 8 14 0x61c3064a3066b7b03cdeed2afac7152be686c6147b8d8f0f2d29a9289912664d0b4d97866a9c27cea4c892b35622b4cd0de84a389ba8e5f24c24e6e770efad3c85368e5f9f8d453442b36c64862e5ecb1c566e58cb2deca6a168ed1306a382be0c8aa9b479b8932ca518e78329b6f04b6ab6549adf6329b472f9512aaa69756529b7b29b4725a11b65498470ec1d4666b115a6a5a5f42d8d4f879ddcc12139ac7379d890cfd2f11725f9326f7b90d943f8534be13c991528acd536c73b4281ad23372122467e5f0357333f2f945253995966f69057057489ae6e174be8d2c67749817e8a8513736869e6e390626da2b36235b)))
(br 65
(k 8 12 0x84d8c1ce42b39dc49839b2c8f3f2c60852451b8d1355068b5d9fc5c0da5db1aca514b4a8acd88cdc645499b8cb08edc5673b96553cbe120a3b39dcb2a9c2d946b1cde5a10a51a7c4989f9695c11a5f11d2b7c32f85d97173220b6854fa9e7f431aa51e9a32c4fa14668cd88cdc69c9f42827ee6cd88a9e7e4742d7174688d9a8d52163b4932e12135b7a7c334b6399094d4af4714529a5758eca2653f370468c5722149916d3ea796cac4b7260f6ce62d96535292b83f92f49d9cee4b41fe5f750f43b859d87a6d97272b25a57cbbabf4d4a6cb430bea355d4b532596be19a48e35770fa592ea3368285a6dcd4f1b)
(br 70
(br 155
(k 7 10 0x33ef74313e30551bdd2460972ea8a0a6b63348b1d04a886d16cf2470f2498b657c3cec0f50a2ca93ad9515ec4d6f6d12f656d0a28b6b2de1e7721057a182bd0e922a34d24a57c81a299b5b88cfc496ca4f847176732869dd947a28c67e9a0c6bb337072b2c65454dc3cecaf2d)
(br 139
(k 6 8 0x5059aa2c941a597430a2e1eb6b9cec23861e8b2b2ba5cec735b2c2424aa696c15f0ea3b993524bd52be37b446594749e1eb721)
(k 8 14 0x7f4997c4ac6a3e860e57874796c959879d8d22c46908f608ff87659875cc4eee66b1fd0a4716337a364ed0919a1ec6c2be4ccb65657c454f3739d8992778f8df5421291b288e690495451ecee36d1b39dc95895b36be08e28b4d9da1410b3b1d43e16b344c85b0cd0a91b984c99f2b2362365ba192d95d7c6792d1e5099d95f2132b2125ee8f3b07f18c93afa771b2d82762751cb66b0a396c848ce767f23dccd20368fe6905d9b4d658cfe852389feccb73b25e06b4f835d36f61f01ed9cd6a389c498bb1765b358215222d9aef6092a33182e4a72d424fe3308516c34aecd602c27049348ccfe479ddcc2143487f429ac349966357c66214b10fe6923892a9a3a84111cc765122cb1323346d5c84c9ad229f2dcaf0ea7)))
(k 8 13 0x12d61d1e5b0be1fd2a212969fc854d92b0feb3ab660e575f2b61ab2195e1d1e4715b37a3626495a77731412c55f199b7ac7739dc542cb4334cb4266e624ebf1bb39dca18678eb650d2cb9586ccb73b0b2ac4b72bc389fb473b196b2d0c27e69245964b6cb2baf8299dc589ac7b0a39f842d94cb958b2ac6763323a24c91589325b11ee6a723a5d66a32c91286a39f8a6dcc5966b5b90c5c928b1e457ba191da49359085054dbdd244d5626a8336c77ba0cee2a50c9d9cc5343d9d8752d22154763a1d965b37))))
(br 150
(br 75
(k 8 12 0x99133212ae90a238534290d8494a3a07d4ce5c9b2b53b3326a888da66a3a4759711d28d2498a64ee0a9c8a1b334d85a562792a49956d4c8da3a4751bb29374f9ee103290be998696f58c43733331322f8fb8d28c54d621e509b291b13e9d3e90d2e2812fe5cee0f2b11327d2ca7ba1a5f569151471d0a38ed94f71030d4dd0c8491d205521f42d9cc7ba1a5f4c82884d589e4a909a99568750fc266a93aabe5240fd02a9a693751e764d13340a1536204589249dc2440839aa651589e4998be3e81f6e24c6af3339a64ef730922e29b9dcf723a3bde45c6ca5c4ef693c88d2ca28e75b8a76b18489d8eab11213fa8a813dd521dc99c344f9f465d5f28b373b9cd332b)
(br 76
(k 6 9 0x26d332921dec35715729ec24ee6f211459b9374cc3bd5ee651c344ae8a50cb913f098a97328e1b410fa5c9458da434d26e1deae137ab89bcad773328ef22578714695077b0ace9bd173311)
(k 8 13 0x66d345ce6ed695f86a3a47692692922f30d474d24354d474a2790a3cae3a9dc248da222571126e95c74646233b111b2d7cc65059e33c928a24567667d051d11b66a3b4d15a434869453b15acfa0890a969a19128d363b693c8cd19acf47446d1db387766d36928119e57c7511da4885b4b3cf22cb2b256cf18795947b9cee12b12e60b72b2664d91e8e14a475949f12a8693e0d369484af2b086536669b9b89b885b991cc6a436527c8da860fe472769788dd342dcecff650fe9fb994c4f885b2814ebe4193b534b7653fcad4e15f4becb7314d8da6666535436877715f536664ee875714d8d85b1b6d2ab84fcac9da5725165afe346785b0928305a9da68b7c6e77733fd9c4cf4a214434c69dab8c136cdceeb9)))
(br 136
(k 7 10 0x4a4a6a644eccc951a99739da662a214b130423c4ce5d83531323372e9d999dc2a6b6092812a53a4fc2c95333a9a6c1f53205fd2d149299a9d2fa27ed246b06661d525125ad80fc8e5f99b367ed123a9288d27c54c750d13a60a5254c96672b)
(k 8 13 0x4d4c1b04aa9331511a1621bb48ccd146668a3e8c148e7d7b4c8218469e6b6735ee4218c31de4ada620494e9ac43c4a649d8d62764ca52730977badc84474a9c844cc54455329db894d4a6b64543ca531d60cceae1cc9f1aca2899b8a9c9daae4ecd62777b53c84f728a90929869411638bb362b33a49dc1d4a39083ac86d2474adc865254c6b17b90d6c66a3a476b24c91d94cceae264c12f6790ccdccd14cc5676077b1d0c468ba86ccc469451f5ab5117326cad132d18acec2047e2c48d8bb36928522a8eaca2a5291893e0be48a64a4d84ad8993328b9e6c62640dd32319e6f7732b60f353bdc8445d6218243526a64ecccee22ab12665a643292a42ea1a995688d1521de52410b24ed333188d2b8b691129188909453e7d04cb048e8c6f68697b2b73fb297da293))))))
(br 102
(br 140
(br 161
(br 155
(k 7 11 0xa2d252d058b1b6753a8e1754fd246b115b3a9fb65b29220c8fa388f53a8c28f225044ed0544d262a20b499cd8c6dd4707958e82a6d24588e2a0cee2b7b0891b5692e65cf2345b18bb8a760ed749bd811e6f1bb3c41a9d473f)
(br 139
(k 5 7 0x147c9cac0ff472d946b1ce44b86d51726b1837b3d473f)
(br 163
(k 7 11 0x4e484a5b7308da373e5a494a0aa10ea82a37364b6e65b13e52512494c211aa124f32831692d8da3f91b665495ce825ec8daf75911b2538aac2db26b182c65b9320b63b481fe137321249636abbd91c9682350b7b22a96da6a21fc2aa5b3fa34acda4b49462aa5b46a9c1a45b9da3f3e97)
(k 8 13 0x14d23b712e32d2e31b11a2366b5091baf84552db998392a7c58a844f88602db7a7cd613f993fa34b658ca6a2b7b03ea4a8dcfced1b379734552d25b2b46d076725a5ee3612624e3a5f9f8b7cac525ab2f0ab12d3f9ab4d97e7c3fa5a27a6a8be939fc772e9704af3f1baf94d4b515978bdcbc46962cf145b1af71d9f846d1a2543f93ea109f358c68db991c4f87d33f255884169a9f2c5421093191b12b612153f7308d89f3f5f4696c4b48e23a4fdce7a2364a37a5d27cfa83086ac93b24ca1c684aa46c2515154956264d6933f1b0d6238e33f42aaece1a34d4748ecb4a68b9c952dcfae2606f71b20a24b052c59e29a82aac82a0ed61b44bac745106a31577b8ecfeeea7))))
(br 149
(br 146
(k 8 12 0x50b5a451969d97414ecb9fc74a6941878aea9c4fa5c4f89f36da4a39fc444442ca84f60b257d349fced3ed50515667628f3f8e9791975112e2433f538852cf8d1ce84608f22434712fc3a9e7e68944a2aa2b090b59a689fdccb690c26f3f516e665a7761053a870a545a285a092d12e5754e5184fa9ed33f88a342147f47823851a9d0b3f508658feab29c88a768f1414454f3f4693f1210e66d9fe1c58d4e2bf3fc193badcdc46d1d174b825e7e4fed26d25a9c9fca0c3cf2b1)
(k 8 13 0x85146256a31108d0b9c2846d235d0455cd451b414288530c7525a578595093925a57d842726d5782d50e370a8d4a88927e608f221e794f939242772151b3b11a5cabc2553e468951ec8d2c85391c8d1473094e9f42a85ab4d196a3895a496751c5cd0b6928ea39682354e4be14953546150a6ada429d0a911064ba8e7f1d050d351a475293a84a91aa16a817336abca1a6a348e827e2d50d351a4513b4493b09092a8da68b542d5c69ad2e66d0af4ad051d11a16346ced12d5b085d1d4305571d01ca7d42d523a142d5a693f30aa10d2d1a0a350a24429a3cb4a144fdaa97196ac8ea0a50a8d09723442aea479fa856345))
(br 173
(br 155
(k 7 11 0x22ed52724e55a92c1457c9ea8a7545daaaf0f29093d06f82d7c92d067e1dc879419fd8c3c94d414ae283994b95f534a2ac4d3a8f051bded26534b193fbdb555f7312143ce62e32f43ec73b14dc2a7a2bca6a56f60a0e34db250a9282a14971a141c6e15230505eebfd34b9612f75f5aee7459f8972ea929e4a2b061f11)
(k 8 12 0x58d5f0ea2e68da697b109e1a0d0fb3cbca0abe28bb9948a2ca72e58ca6dec3a9dc3aa2a43c7364e7a33f735269b979796327e479da5c2d67711f87908558b14bd14b89936ee82b489dab4c9ac697a2c94a299b828d54164b219fc5c486e61fd5623529197258789308d4997c9fa0cae4bc9510a0ae7557a3c236e6a4850983735270a5f4b842b55051aaaf09f9cd1a28b3f14d87a7f2f12faa9059fc85437310a6ad3e2c7ab47861d0fc2ba7ab27e9793f90dcd1acb0fe4a61e554b13550590d243f855a3f2607f47ac6c615e50a344b91eb139cec8f47))
(br 157
(k 8 13 0xfe11b934791d170c62d290c5c25c7fc989fc96f747238ee46c908852c6375f29a84a3690cbc28c4252e639f85ed2e319093fcbec65ec1fe5e5b4fe1c146c4d351a6a9615881ac5b23ac4358b6d5388a6a342c6c647046c24b192decaf4753dcc3fae65ed73162ab38858f0e162a0d8d57398b88d05bb4946715042369f5089f46850ac463236a0a7cb633c0fa4cdf732366cf564b59f5f3b88d1453b8d71b08f368fe03fb193e7f509a30219acda58cff8709f358c7734691c96a0a2bc4253f87d984fc6c96a36790c64fa36e65b25a10c219fec65a5050feb13893f58e82ab53d9ca6a8a08da2ad2d52c2acaa3059091111b4d9698931b410a0a36d7050f22e436a245ae92431651ad513d526e20f363a0ac62b37)
(k 7 11 0x15e8f27d1a471263554d908afddd7b0646ee8da08bba369b4520a35415eee8da6c854e19949a5c486e244556284bda422df21c2a369aa797dcc4f95ea4929969492844324cee4a4af5252d2225154db9cfca694dbd8536e65b48cbd4f67)))))
(br 84
(br 130
(k 8 12 0x5b5250df490fa8d8484fa6fa4a844866e23a4f2ee3796e86af14e50e2ecb0b650c2e8af3ecdeca6584fe9b210fb89a4e5c27737908cb2722673757997630de9392e14908798b85715e0d68d5085eee11aa12c8af24a9095c5793318c9da66572dc5cdf731129b94e2764df13210894bccc224834985d32d1b8d218469a43d92e46c4451e4acb2c92105b2663146c44af32eee237430b6ab73b909432433f92c5c448ae5ed45485273737b4490a2e31a9721815d0681bb8389021b45964a4534ce44997454d26cb8af24ef657099a055e6791c3aa5c13a12d12af40969092cf49c5cdead)
(br 135
(k 7 10 0x23432d1a56d065f1739d93d226b67f129ada3c9692d92925bd8b1a6725050ca64b7b23cdc3186e484b624ac124a793f933378b1a751bc48a50fe4ccde1be3745065a3529444b237c96db170ada6a5a2228d4a9111835b256445293adb68a256b1102a106fbf97b9ba4c3588d68c464a97)
(k 8 14 0x11d32cf71ca9d868c94e5498d188a5c197772c49d88f659164a5284324ab1426564ce7b171174442dbb91b12a496ef1737a12a11458ba3a9d82fb442081ac9441a95a23749899cacd1888c14a426689578894984a9bc81a089fc96525149dc95631707549921075bdccd5f1d11a928c498999c949d9d5a3114b93d24a892ef414a52109ca567b1150cdc909ee2552e2549ba951a444b112a8d2424cd218d9041fcf7558a0d1c5ce22a7468be7a20450e523aa5d5a0ea46c451d111223874dd1a505114dcf74bd840cf1d54e5b4693b2ac754bac490c26572d)))
(br 70
(br 161
(k 8 13 0x2762a2a7a697b2459f1b26616c9352939aac5c8aa4a426e612a6924c20a152e4545271a2bf332cb2bb99154968ebbc6d4e2673d32ab2a4b2b14ad18baac2851299849b46722caa48692c6e7172ae2a14dac9d4b29334fee668c5c30499dcca668aae3b3708152a9a584772c23b9cab13125cd6140d344aa7b418a8558a3d269b338d84f8dca715d5252e9b8a311ca729d84ce949aa9dc4acae3b2d085117a4a84b222f692db49348851bcf2115a4ccc46cdf2d08128aa11333fd24b2634a4ddcd2214298fe590e291304f3733b91d25a0da14f3a35556731bb0933474216672527645ccb14ea3ceeb2a4c6da25cc56547d1d245162a29315b18a39f8a0dcc58f465a589bbd2667170daa29451b672177acdcd4999c6c9fa671d1961e5171273fb29334fee64fd3368c951305)
(br 175
(br 155
(k 8 13 0xadce4586737b25a566e73305ce356928a346d35b9f85ce7e2f6b9c294cc29dc9fb46662d3531ef339684f525368971aed33f12d429aa159cd944ab92cce571115619f29d4c3dea75796875414446e77b312586f33f17244e16671525a56e7e1a489528c1ac828a85aa4cc73524adce4509494b8a124e7e4ed824ed5e8982c841dcd66ac73ad8614eea114dc88972bc82a8513730950d38528ad1c88d19cc466717)
(k 8 12 0x4ac510496eea73dee6536571b0173989ca74fe272a5267553b8aaab73337c5c3467e65c92a9e564ce2a2e7334ae2e1454ecb0ccd4f7318753a4b2b8daac22e4bd6e7e584a3d6e76112930c19dce490890d867212f5bb4cfe4a18553ceca3e2c9d8a79cd9c53a4a126a79ddce365645648953c948892e7b8ace44aca262f5b99c14494fe24b5b478b9ccc113739992510b4d959fc99ab62e48595a3e2e27468912c1088ccd972393b24d33bfdcc889494291110b4dcbcad2e08199b329d117998a6c5e57632561a3334af3e4ac1b51333c2b04133a6cae2e5ceeeb3c6cef0f13d5388aa233b46ece2ae772665307b94e37492cab9b994907f3b94ecb4e425e1e90d96572d))
(br 182
(k 8 13 0xb65ccdb1b1331bf362252bc38815a509b9c5c1cb2f8886886d51533539ef731eea294799cae360adddcb19291456d33bba9495896858baac408f22e490c25620b9aae671ba08b3945575853acec25725b3aae232d1674789f3a99e2677356c9dd5c1029d9599567cea67d9cee14723ccd3b4ac6882378536b55127511168a56ab4b858e8f254ec2aa0ef6f9edce771b1498a91b9e963adccc3c9723448923959163a6ee4b229b495656942a132b8bc3c1dd42485a20fe7710a3f87f3ba869224b5127e61d159dc842089dd850227f25305a369133298b3ced333b888d45212e677508216e72168d24d24cc4082ca04ef7325b6128245cadc466643d332676992b44f2564a2a1f491423791745692adcccad88bdce6661d179dc842433b2e733ac9330d5349033bb4c951305)
(br 130
(k 7 11 0x30b81223492d2a49a4204b2791220fa813491b3c93f4ec14725486a73729d842ef7359e360b7c6ee7179d91725c5262e1beef739984e8b627542565225911e6ad7b2b645eef331b9a45ce66489e66e7713b6591b47458643851f49993f4ced3253491d23a92ccc9d922526671b3cb442e7338ba3a293332a69da665b8d89dd6d3729a62ec27d556421978f2376527e6255999dce4a89)
(k 8 12 0x55e771114e9d853dcd9f1b18527f252e7554093d5dd094ac5c9da662b7170a565ddda25a4b94267a445873dc65c5c29d96432d23c972850ff0995aac2574d889210ef113a88897337c552b27ed5ac75b2222c88f338b85ce573f19f212b69ca7e2146f28a1cc130dd3b9799c5d4229b33455211332b699dcca6515339e93f24b3395c4557372222ac88ce50212b4de76097b4cac535594167a0433eeea1349111734ae66104aba54b65cd2b3fa04f22428aa05411334aee71d2762ae564eeae24a9f99c45732d)))))
(br 161
(br 63
(k 7 10 0x494a4ccc2949d0b11a9e5a31525709129998a88f2354852c53b338b886cac535032984a844cd259584f53eb15394d4a4949092128552c35424ac7708186ca45262ab109d3b95351e571d4bcb4149bb9dc7b868a168e4799850843489cbda4a312e77a4cce2f05)
(k 8 12 0xd510d99a731703d1e49da2f415885691369525ab153025567e8ac748e9153dd3916906e76103093ad95632d1398b9572c65a214588cfbbc6c99a731706b4f62f09a0a8445562998915ec8aac499c766e25c295a25b115588b1ce50936849a94b7690f296849a4ccc52a4682ab2b29c85de4a9cc6cb61619cc6d1d48825c772199e8151896a7f25b497707956cb48d9a38a9390de898bd2413a1dd126fbb844d642ef0d8bd250b7399c146563a2d24ccee9d40840d1443652173918eccc2e432d0a9296745e2a698e86354e9152837c5c9740d055622e7bdfc1269120d8445c99ddc99e5d3a60899dcd227712e2531d498419dc974888f15637c5c27491af906274a3379dd02ad0a0a3a0fdfca2922778d9732f74999b4457cee5dc49c5cde515060ee930c7b568a204d34922f3b4ba260a63))
(br 63
(k 8 12 0x28ecf95c3495c445ce6717266295a214b092d25c9635a6128595aac534ab99a765845392ea49728595cb414790dce7615717222928f62268e1e451a23970b6778bdce67051159d973999339591112b5ce6717509675cc5cccc2c64229c9788cae5a169a3947b992db3cec0ef25bc92145c3bc96b2284449bccda5eb73382850ccc4e8f227492a25435b13dcb850c942eb9750a2333ad84e90c6b16c889e4294b4a050a58a86571722210289ad9119592908891ee7331299ea9a88caf2e112472820663192d2da172f2b47a5c22eb199ace0baa8460c462f33ad8296822752558c5c4094a4f4d22856367959de1f5f)
(k 8 12 0x814ac44849a46221e4896acdc22f33485aa10b2b0f27727f3d888348f311968791dd3d27a1a4869e4ef772148b89596d4b09a0a8495a424ae662432b25f119b85290a690855296c29d4a42a4682ab13716d50d241237750917379a4489e41e5236129899a6ea4850e16725901b8de9d4092209d1b9bc2966e99ddd42690b6489e4ee292a5085aca9291689331a4af32c3a88352d844994a8502b96d264ed2e2923d4e9bd1305))))))
(br 106
(br 140
(br 96
(br 70
(k 8 14 0x43d21213350fa929544ec9dc84aace57228f2527755849b44c89926f3b90c54d0aee4e49dc6f0a5664a22612049909a2752768dc444472225ce62e94444a64fb452b626b2b4eece27773135ada5647a381d4bf3b26b5b099a2cad2f6d1454a89507d9092a752ec56e6e3b8754ba4ca2a6a51d1790a86e63444dd39a2a5521272b4a4212b4848e9b8b42168e4dcee4852e751ce844e41389b29390fb210a190a1515a48d151c486e623d3987c5cad8852f87f3ba5c8acde774d2861b4829424c9ac4f9fc1b60a93b384cd6ca4a6b4303d9d82fceeb61ae57872b6a191122657974b89cd0c57877449772b21e1fee618f3b9fd2f3b8b81dcd649ea41dcd649d6c1e4d61193b2b90f09521eac1267935deeb69f1392b8793587d498f43e90508f7357aee6f8d)
(k 7 10 0x9307365a683b95eb90ef6d3c9b4889171264c9dcf21dc49933215087f24c992aa689d52e079286ce771264c8ea97b68565264c9e4909361d4fea1021499323aa5e9a7d28a95827caeaf0c2931694bcae7f1d))
(br 132
(k 6 8 0x15eb912f4ecaf5cd3428b2b8b9a24ecaf5c9f4589722e44ad26571d1260939dd15022071a2bc9d95e4ec9ddcca2cad4ebb4c8750eaa70b99fcb642cec144da5d823cda5b53abd728d)
(br 138
(k 7 9 0x2b73b36a5c3e9e44488d243511a275578731549b9f48da487d0da0aaaf3ea5c15e47469734dd4ebb9da64484a33c8790ea58a5e760439ba5cee26e97498810f2073adc846d4bb455ead16d46847d347d040d358d3693790a355e27cac903255b47d05b50a47a388508f5dabe6e0b67f15e6d0479eada8553a3676b9)
(k 8 12 0x8d95a651717356e7f3712e1379e9249e834ced1b514cb4412aaf13256c4fd9d736d368c6904634d2950ee56d558887557ae51a2bc45d766956ce49e811f468d57ad2041a154f4d02c9456550b4d53cfc2c4ad1325a477569e429c7a56a35a21e415f25368c2d353d42a35733bb9857f1a8d2b42361ea651a56d1427f731655c8fb5f5384ba6c5ca168f4d958971329312ea115a0fb45284a2a651aaf04ba4e7e2b42ed728d579b4aa857a35551425c9f69a45cc0b442eee65368eb99ea14aa8b2c5d7207557c94a49259d9f6fa24ab90734c9727da687722ebb0bb3693bbeb1a9a89dd669aaf569e6b721))))
(br 130
(br 161
(k 6 10 0x1174544dc2851317a4a744ee361e41f66e99a662ad10eeaf9454cd2e11b3726e7708d4c851c8f333cabc15946cce4a8da86e62631708d9cc94b9a731bb292545425da2b9c6e76c1)
(br 77
(k 7 12 0x90cec46ccc77037860c44fe4799c5c3b81ce43874fc456225243066311bbccd2e03791c9739cfc22250e5cfe1febe2a31137888ad27916988a25494bcce2f5b0b29deb64fc21c87562bc3046f8895e4722297998c128c0893cb049d92a424452e3062f33a88446b66b2224e85f4286b57ccc4853b498c11821fad9dcad89cc454999a5ef737)
(k 8 12 0x2771b22e274a13b94f730979d99799851623338bd6c43c0df1144ccd3a6896903d499e49da258213d8dd4c508a13489d305124ed333cdcc5de662044e943338bd6cff512663ba2e455215393b10a9ca4b1bb3851623172d2276699cc949f9654ed8321ad859673250c0ce4ea50a2a3053992ccc9f93b2775d43583219b81a5129d2422154e13d9babe2e990267779ed253ac32764850ad116111e8e6062e27f25b382266717ad8a291199c5c86a72acc94acc866ec1a89671158b8a745ee7331a24494734c96da8d)))
(br 135
(br 154
(k 7 11 0xd1e04ef57a6a8e0f2305154ca5d179984848f4716f3b9092652e14ab93fc5e777310d499772af15c184ca4e9a1831730b210b9468d4de4f3159dcdca286b60806bb1c5e1285b288badb398881795470763bf84ca5edf174de772b)
(br 70
(k 8 12 0xea4ccbca12373b25e132b7ab72fab8a6cbd2bb39dc99a765693395892b04ea4ed329723627573999454e50995c5c56ca1236853f81a53b1128427b9799997adace7f2228f8b83450a4727649a677f0449a26960d6d2b4b91b13b284feb90959a6729db04ef5f13b4cee64ec4113b3d34488a772b11e889824e8991323aae50a479b884a14609846b095889426f15b4ce220c7830aa2ed037f9da3c22333ad834f6f61e433b27a88ccee67f8b93313b1724c9c93b4465644b043486942b452e1ac199422af4d4ed3e7f08bd6eae307379db44928becdc9bcee421273786b04ef51)
(k 7 11 0x4293b691a2792641bcaca166e4711e284df17086609dc848bbc453a275a243582972760a18b88aa252f33cb93b3b84372e9711e23d1c27b1199c5eb65955346ece12f3bd4c55e9a9d99712fb1d5d2e282d14f53b58c88943338bd6c9d93b3b8d10f2c14b860a233314263cef3b8bdcea27f)))
(k 8 14 0x8bae48522e9d088d440499998e229b04cc935188a253a0af99c5c468779ac549a857aae61a8c8532136af0613484d9d4f3210579a6d21d4f3150909e66a077569e536b122e11b510f335908550ab4126a798aa6427ce213931d0c8aa8b35579470c6431123a889a2ccd369d68890d750d22a344899991d1a2454ee3d2d23c9d4c74311d688798a849d4e433524a5341a62a09d48992661a6d317ad8994f890a724861a1de2a690f2a49327d09990d647a4e5114541f4ac9c6be0d134d7efb213aa342c6422bcc6a3b119989992418e426b0e23cac47a9b6092b4e42bf330a23aa3583112b628f439c857cf6304de8d1829b99c5c1544da888d578ad3c89dcf40f27586a6c434ea8d5c8c6a350d60c854337))))
(br 96
(br 130
(br 70
(br 155
(k 8 14 0x13f4552149dcc4e53f34ab28e89cb1293189caab33f90d945664b11069c48a8c3c21b51879a6732d33e9f88aa448ad16c654d47bd85173e9f8a2e7cbbae73fe196c465224fc695ae8b6323a8cdeeca5165b4310f92a324954d2bace915a690f2b32192a4ee6464a2ab3211528ca14233812a9220da90c6492a864e54d8cee448e2472ac89cc8490a866a6f72534a4eca4e4634d30f232911598ba334588d6c3a9766149b2b325508a91254853e0460f9bd13590533a95d5664a2b253a8abc5664aa1b990d28a496a38d2a21a38bddebf4d88820a64a996ccca192d2b721a991922a90843a12f2690ad5464359b2887923150d32d19d26b0a56c87133b)
(k 8 13 0x2871b2a20d35192921446b621b734b687331392df438d88d9b45be377322a8db56add7e776726a9f99b266226ff732d84952150d6cb3925adc3c32ec224a968f50b1b2f215e9b15e85b9ccc8f471259f8392ef3388921464569358ca4a17c431ce43879d9654b499aca6958b6be5b7725a4d48d8bf7b9dd1e869715b2b6aacce4250e36f71259f89a935b0dfc8c95517939cd490c675a55490c671373021aac6f8c9159ad9e76285511333599965165534ad8c95930a8ca47133b0699fc94a28514e6567133b90cd4a6981508546429ae2676177a2d7d3512a5770a6054586d462333ad892c6d3f4e4af92e0b6890a96f4ba4751286a4ca1b9cce8717))
(br 86
(k 7 12 0x11e75a6a86af2845fd531de6e6f11b5792112f3515999d0ce24da7c06e719a84ceb2774d854d5206954d4c6e0ba34a6c0664f4d9b4ef370851315648a349b6ca5a4a19b63b17379192a494a321d553370492f8370633b924d218c4d48a2e9c523434ba4c4b91d16bb49a4c60e2699a88b92c4fa3b698c8499144b9261ac96729a536ab)
(br 78
(k 7 11 0x1bc69093388990e24b6e2694b8949a44d4d27b509dc142473d88bace07b34a86e67fa88574d33ba189732ca154a249b805591e675b889fc8883dc44e66f8b86926e0499b8ae667b126999bcee276889a499889379113fb0d2e9b)
(k 8 13 0x8926d348884cd37113c91b2430d509b427d36233114b4b627c137339b8af7f4455e2e6af0a64f91157cdcf726e4455e57498af0db11088a4e32371124463257093bf96507f399367b88c5cde1e44dd7da2c654209bc45126f15e969d415f4344a329f4ba545cc8e564498de6e09fb98cc27ee64725a8ecde4227c6917cb60699b8ef2d14794c361e09b2bc4da325f16919435227b26e7b8751fcee9f5081c526d14642bd3e888bb226a6470990aa9f5791e770be434d212a5d28b4d434f6266a19191aa4e3b17378a99378e9534743e931220fa7d2e04bd0d128ca441ad2e3fa6c4da7c25365489371d0fe298889fd36434869fc3190db4d0c25eda4461a9b449a55685))))
(br 135
(k 8 13 0x5147d232b12cf291974ad2e2e69b1f4b3a56693b834e05459bcd49c8e20f353ba92f1f423b0c2af7bada5654a6a699485ceb3212a445d4d2a90a389391ecd51a1333b81af5b5946d7ca2c64a9cd56325099a68308f3370b19ba5e5a061a249b88934a99379d96c8ba4d1a1114da6a2c44dc46aa26c9b9de5a6f1114d87f1629baa89b5ce5a97057c9ab6d36925b5379aa353a1e44ed5b9081241389566924cc526664de763d0691d6da719aa34a48a49e53651d3b8c8afa3519ac83ad4c9b92d38cee6ab156c5442a6a495354e84da561553b354c8a8cdc2a29d5b6e73324a17992d466e22fad998971dc4b9153bdb65f5b05cd5fd6c5d4265caca383c977730bbb9a666e18c9925c2848f47302526a3179981aec73728a2c6b9eb69b1795cd51b0d)
(br 140
(k 7 11 0x25c4dcae1d4375784ca73430a2e1e6f3b2da34969454b412595a2a4335474ea2d31708bc84913b9e462c8f256ad87cbe4989487cee975884ecf321243150aa2444de77218aa5b6528a0a2acd14514a24eeb321928952449dc862b4d25a249474dc24a4b5b9085dced23350accfc5331f2ba2c751aad)
(br 150
(k 8 12 0x2bf3728a2a3255166f330b4d466f2b26e4debe26f830d69937884d14a1d5c4c97751ef22ac358c299a4ccee73514db993326e8e1725326cafcce6e2349b4b8af9374ca342a333b9a571186a544b87f26ca69855b66a8dab89b11a4dcdc135c8ae549469494bdce662be378c9d0c31899d453357b9a3426a9ba1ca49b89b0992e6a373999534de571186826773a8884cac773ae0c555734d04ddccfe9baaca18b89a6e64d81dee36f4dc84d1e56978ea7403b91475499a65208534a3c2668f23cdd5610da1ca45496915237348a93ac748ea420493bad269a18791dd36b14b88aa8a0eaa93ed3424949999458693790cd4a4949559693c87554c751aad)
(k 8 13 0x293472228924c1ac8e9f2220d2374997c54499c751537a749a89aa362a9d86111e8d428468dd26ad0a89cd365251147b940f246d7caccd6421ac2f68da1a4c1d6a7212f655e8733143a2855e872599a763a06e99a741629b4ed54077a4ac55a790929989a9a49b226ae26c53482a2a3a894a8a4c7430789a4d353556a362a0e2223331ea74bead24ce3aad0724c9492666a4ad119c91129b5799a428d86888915a1a565b1498aa22912caa4c85ca9713511b11728606669aab42166672c44991731aebe45cbb556a22755328a4ace69a9aa361aa1)))))
(br 104
(br 130
(br 66
(k 8 12 0x4f456d599acfc348991a51b334645cc979dc6ca193b5266a1a4524d21cd328d9989b287378c8a1c64b1c3e522ce9dc647f023a9ee62b2593262b53db49a42ec6b39a66768d8dd142d8de5fd474b94327a4f5221d55b199b89928697998bb09dc3ea33d15a13e9748c641e69a264919e8499a55b499ac5452429d1b8b9d846d1c03e39a367699c5c12252a343ea7b989facaa4d4caecee6e2c28d26e770732b2b6e649da9ab6d442f91e1bcfd1b172f6999339d89f1a48db2a5eb7210893d91e5691b4188f468bb2664f4ba930bb9f9216791e6e23c58c3f8dc23c6cbe08a34a4d1e8305a45b6d0ad22d16823d86b0929323cd26f0104ba31a4cbe11b6597c5a06e931258d9fd1e8d8b836a0c27e699289fd164209923922348f41683f418da354ea9)
(br 82
(k 6 9 0x132909b49fa3647521113614d6922871d13da89438d9a55646c166373b2c29ad251a910cb418af32c8e2bd4523b219b88dcf4197773485c4ba9332e3aab125a88544ba9332e822d32534a362ea9)
(k 8 13 0x2765d9e49081aee699a894530a8e91b9ed44d24f499e351928e31b17b9c6c2d2698d82dc669a1cd33451329fa3626e921f4f3219d91723a536333f0c49771b1b08dc669b4514d0d2acd846b2149a449287d2e85397532514ae831a29f62223a5d0592ea452643c9da8f1b11b8b9f5962cadacecaeb6acb2365147946d1f110d629d1e29d96992668d98da8974d2a91262ef1913b39a36365784ecd3191261de3657a4426f19ba84dd778d1b6764ecee26537579967990834a6425cd3191262652e12e9355a449a8b4c649ba496733d3b3b99659c4f9773b24275579e62a1968d1179fa369311b4995e2a69dd95352364dc5fbad24d3210934187d097499d4029a4de27e1be366946d1552ad)))
(br 135
(k 8 11 0x2741a6b22f729ad8117acac4f321b2a1446d452a51a4eb2c2353a2a35b59419f09b2a350a14741aa45c8a3a3d5228f414ea3596a50773f88b9feb61fd5602aa5d3b8cac43c9634ee33410aa08f3b0b9d86a7752928cd8cf335568998a5a89fc22eaba6e77a09331574b9338bd6d3788a6c26533a089950444677373ccd53b1504def69b546b607767cdc94d6c849291e55a212a88a410ea233d1784a354b654291708dadcad970d)
(k 8 14 0x2e4912b48b99629d229d19656848b2d3a451960da930714d5269108948a3c9d91b236478dd267f8b81891d8da449d53a94296a23c849c755222b114e842a4456eae88888d166624b3324a99d163a11d57d0ca4a8b35056d33a2d051d4082c9dd629b8aa74a2935908abce521869450eb218e8b111d3c8b1a0d0c5e4f3358aab52f3707523459e8691a291b4e44689dca5410ee4bc6d0b4501e6b2a2d351a1e45b51a4ee6ab2a1563219291b1227907923d1c50d062bc1d55f5b13534943c6a9b3b3ccdc9083bcec931d5320da691399aacb4558a5e2b19)))
(k 7 12 0x90a22b115250ca94bcb457a5a25a790af48a355a26f3346d530503bd0d2146d62548854443f92b46a7b1b2861fc1debf438d9414851b95cb44ac3dd4e433750888cdd1b054c6e82484a3c6e5b2b5589b22a2a73790a368d12d9ba36a51438daa60acf13746d5a4865646c9acac46e7a33e5741056a364288cdd420ad90d6c9081432156a34a9a9cdc54c6e0abb))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x18000a000000000000000000000000000, 0x20840380200020000000000000000000000) :=
  (br 101
(br 98
(br 135
(br 81
(k 8 12 0xca8f252586777f2421fe6217732a3d4b4f03fa626d2969e22a654643694b4f47841a628ae2cc996352a634f29623677732fd1ca38a8dbd772b935b384695c23452a2a67cd5312bdfe762624795c2ce1737842dfcaecf95c5c648c95c879324aba124ae5a511922573542cf39329aa58ae9e52655edf73988b9aaf3b8a8571314ac57b7ced4b29ea5ddc28b9395841caf061e5264942b6c72f28ac9ac72b85d9c5bc93a58a7dbcb0a9f839d894d152f2b61757529dc15d4724c28caca3a570b98a2a04dd2cbe52c65c7f2b3b9e54ac7)
(br 73
(br 99
(k 7 10 0x532969b222911114d9694469a2749b60aa4051b99e4ee8a92d1e582b125a0da7506a735094f0ca338ad94c61e9e5719c3f7f2fe0d453a78ae25b731949b33da4106b64969e5cc64f2ea8d3e3653c5365f73a59dcf2a5)
(k 8 13 0x52c52cc7cecbf731194797b5cc8488d60e4cbf5b05490a5fb9935a599352eb60ca8f0a909aad37dfc2a53136896a35820da8d1061b51a8f52d3eae20c52982a114f1628297ee76911992925a78a6d3c1fc6d6097ee68d14afba395c2c214d5b29a5817c15acfb9d9e6b4b0067874697ee664ca8b277bbfcee2e4648d183046c970f93ad8244a952a0c25ad952a36e65f0b09e483298b0ca52d3282361b9a4c685a0c349b28d56d9e8e6713a2e685a0c6f2368d48905244349228d6085d525aea5a792771515a4ecda4683edf4cd4b4f2c1588fb006e5910a5e85a653a26a97dcc4bd35b1c2d22832924b42449da5cd5b28d296ad84514ece4d51b4c6ee4ec366ae52ecf63177b492f22ebbcd5b3732093558c5de9e9ddcebe29767297170990b9cd6964f0d94c90d3757c99e54a77))
(k 8 12 0x6f0aec93042b857275921826d0ee6746a9442d4a0c798c2ccf0eeb10ce55cee0f30b63a953673152172a94ac0d8a92b9954a2a42572d9aae5150a395d5228e57081219dd3aa54f9314ac33cf2529cc9791a1332f9899e1dc6752d2c13b31288c70468bb4d5c9dcda3646c9729d0aea952a7ee62a42561b338b9274aea5b1a0c2627fb787f10613b2d28cc485a96562634bab8c5a3c98a2a236831fd3e22a7f0cb6747e4c98a2a0ca8fb389bb997c294be4f9191fd4f4795cc2a2a9882634b4d97ee64b456cc42991e42d06a5b399e8e52c52931172a5b394b2fa0c2969695a3e2ec3)))
(br 125
(k 6 9 0x21a19a7792a9446451ae4da679251470d03ba8e8a4368e0eea397c2d4b2d0ad093b3a7cce1478ccb4516cf2909351c950e585250ada2c2c244cb11069a18a5dcc17d0a48e4d2651c654f3f)
(br 100
(br 81
(k 8 12 0x5331a9c3ba1453821d4f3fa19474fe1642496a9465d0ecf10f3f95821e9ea742c10e53cb69a45c2ba1d4b2bc3832a1c10ea79fd0c29d1a33d0a5848519e53c250f2bb996c4c44ca77153b82a8f2cf43983282cf4ac457064559f438b9bc51ca399e17a192f14a8ad1ca1c5cae50c65d4a67cad0e4b44ae5a4b55b310574be87150426cf2b2196f257972b97755e16a53ba0c6794dc393b476a24340be578b90f1d10d53cc43688bcae3acf8488719ea70909dd4b2f119a383f94f6729ab88db47989475296706353d1d9f2b968cf10e2da8d2fa9c33d0e23c8753c767f4b)
(k 8 13 0x28e23a7423a9451c8ea914b4e94a2962dc5c8c99d53431cc5092b4e8ad9454a1a42b9ec4fe5229a6127f178c97c45e5632a95528310a3f8ce55cee4ac730cf95a7f4b077294e61dc67a5dcd0621c95877a5a0c14a27c3ae6339573b9cea651c67117a5a0c55cee106a5d162e43a1a6c4382c91ee62b4b7a8ea5a58ad5550a2763d84ee044ed54a2b93f877115e19bcabd2e86454438a58935710e6d5c8651dc369454a9d0998a94d369fc8d85b0e232d5caea941a7c33e5a9f947237679d9679592b11ea915a426569d238870ce52c3e9d09d98a2a0bf1baa8873c9fea61fc2dd7c2d92bb3d2cbda961fca92d98e86a70774d9571b42ba2ea5041d1cae9f0da1077326d4a0da835699d3a0998b97c670ce9b20a1572ba0d4a9f5488a9dc41a744ad3a25b4d368998aa7c3ba569b2628aac427cda3daa4fec3))
(br 130
(k 8 14 0x608f220d4a034a8eea79274c1a1cd42cb734998611a9330e6a2b35ba5c8453931306ce57429503691533c8dea99286090212d549b454942c12294b1bd3e2946695a52b051a9326261d4aa30796095b5294d5397fabd4e420f229cc1468a6a949923dcc569be2b3b09db351a4088ca4d424655a1fd19548994ecad8a852d26a9678930c749aa4438e60f34b18e3349a8582061cb4ca584ad1419d899969947b8707966831d4e794a50229a086c32d0b9d370f3b6c94c366765a652690874f9431cd1e234368f34b06d3b98e3349b054b1b)
(br 140
(br 65
(k 7 13 0x18f2d08d909112365a6da696313ea092d888a7a6e6a6d0874793218e4302fb991dc1d2d3621d465f9f81dd229b6794327c998aae44089b23824e871d8b89963896c453514140d34da12ba5cb4b18cf3f27e95b1d173daa415b5cd2623846d2ca38b89128d0e1849921d8e5f9f84d642916783ba442fa662aad)
(br 70
(k 7 12 0x2b4a18671465b11ee615a6721ebe19ead05899d2651e8697470a39d8568912965f58a4ca39fc5c1b2ad2e667824683454d4daa79f92f2774127f358a9a48a8a5a4d820b4ad26c22b3b0c6ad49dfc8f33817d367330c8e26a932e74b15a589473b02fac4ce51cfe2e19ea34384745409f8f37bb9cec6603f7330601f2999c244ce5fb9cfccfa5a4c9693b6794b297830dfd2cbf739fa8d4f87)
(k 8 11 0x28e6b3f27e27f4796828db35d035b892536c246ccb66a7524296a0484a9a568a6a9cad8a85389b0996a644fccf84a4a8a848a8c22e339a86992a4cda051a46433514607751dcd4f155689fa4c9dc559a31cb93365ab124219e51cfe6a22e28d8e26b0b5050f3fa28a8c445544d9fac44fc2e6939f9762210b3f58d159a126c728a66cfc46d8e4fe2e4f132444998d98314649dce7f87a68c315c408b94c8cf3070e870b12045f9f849a6582c719e17c51b3c6786f421b49f99ea3c3a9e5aa1)))
(br 150
(br 70
(k 8 14 0x52a84b10cf8e92452890cfccf5892114a6302ba4d4a6d60915534cd146a5a4890ac42429b5284da95034d0cf14e8152d06d27924267a2a60877a28712221468755e6b6d26a484cfccd14824554d304fa991155692b1b43369a514cd88a3b3f153c3c554e5143e8611ce3aad608282633cab48da4213ba7c866a0c2878eb042f2b0a6a2d146ce204096ce66d263a5262a53c204ef6714e31cac1653a60e142cf611898730d263654c832c219cad2aab094ee629c8da7687a796529e578790d354ad914b4e86d26423a76c60ff2b41833a7465e9a7f0ee3fd0c21d2f4e846e9b153fa0d3e07721d0c4387719d0a834d80a66d33a7405136a7c9da69fd86b9)
(k 8 13 0x2e29f14dc38fe479cc4acad4f886d2c734da0ca59734d93e4ad1ec30a7c867650e162c44f91ea5a395c4185f5185f33d5a2224466a75265821cc53d267952a1c408b98890b0835cc444450b4090e42d465f9f9711fc2e622589b44ff16a689ba184ca6c87b997e6202e637d9e1673439267521649a658221c439cca6abe46c299e473a9a4d4ac725e1b4793289f887679952b518790ea58a8c58a222c4f22237353e7e10e7952d4ca6a7))
(k 6 9 0x53ec745163a2cac2572566851a9d3b110adad892d46e7170815254a3689329e5e102a91171738d36b364a5cd31126cf2945a4d212661a05526da2c6c8b93a13b179a8a5a87170cf4c89952cae1b09)))))))
(br 102
(br 140
(br 138
(k 6 10 0x51ca3aef3f559b54917350e7e2ac912872d2aa15747c5ce6924ee434d384a385694f8751e7705171978fb28c2ace1bbd0d4e5652f6393b2e687dc443e768d15baa893c595952686ab3ee8eb1)
(br 96
(k 7 12 0xaec6d2f0a139926872f2aaa8624c90c9555c590e2154294846d14a2adb2958969514b9cfc4ae7eab8e89f13e5ed2146c6e0b47142558a5ae6b111a43d622c4236b6abc9a3c8293b52d1aa14989cd2c47cad8612949cfc49ce68717)
(br 159
(k 8 15 0x6ce34b9c851b4d11f1d057686ab8e91153429d571d3add41d42c94248994b91b2afa69622c48d2e6a1cbe3b550b9d0e3a90853aacb128e53a36574506b5c95213e31d26a1889c251c33a4c4f917559ac286d155a9d1a0e6472e6173358de2872e93ad849dc6871758c948e8e12e428d1aaf2728eac6aa20c2c54241a14b0a9a65a28a71266389321cc7cb91e6f0c7a7a0c28d4efb92a2452cfb5883ed4b58a4c73b9847d1cc729ec67b12d475622b48eac41628eaae2e122ab539d6ea2e47087329a6d4689c9b4a69231d3aaac4291a28cea96a3ab1aa850ab48b942b112bce9f65bc369ae86234469851732854c7488a3446ac4eaaba2855ab67da4c9588d2c6b783029d1b418d8930ab46d0511ad88d2c5f7730bcd1eb7630ab157775398e1571d2e2b18bd0e4a5f)
(k 7 10 0x5549cd1430f174685db8a528ec94aaa8611e8d2b6770515e4184898e4a68e8bac52651d176182355e2153958d549cd14708796543ee1e5d5889c953413851b25415135b04fae4afb9811a636cabec622ea9618a927292a8b1111b508419271b54c145595ae11424f8504d953c6d560c76350c556c7394855e8d368753845c851ce4b98c32ac855e12147abe8a2bb1b11eaac864a8d272186af8dc15134d))))
(br 130
(k 8 13 0x1254a4928a994d1ca38304c7a7aa6534b1559c856d0e4b170d9968d931e7222a12653d143ba72d95297b5158263a1893186a3863a1abc53d4725b6d2ef43529438aaacaca5a2a36750cb3f154f61672c14693949450e4a53e728911247855d1cc7c288323eeea51252b9258bb05531b1614695248490d3512484b0829a3589506e74d08d3994785528431be2a0d18baa42e76d28b438da3438436dcd1b1508728418cc249a3c18d26a7036a4d4f894682352717a0a95560692ae82631261266f44aa4e1569670feb2855dcd1a7311e508a10ce1bca12baa6ca0cea94f86b13934956224d154a3c29f570bcaea146a4cab8afa4ecf5311bb3868aad738bd0d833b)
(br 125
(k 6 8 0x51c3c2ae7e057c26d32f1461dd265694755c3d4b2d0b143d1214357c269a42c4b65e55e77090a9a3c3d4a2a4abc267f25)
(br 135
(k 8 14 0x15b478b12aece671dc08fa399c47c5d4a0d2636089f5c8b1cac496c7471471755818ec6295868f11e194554da89588554a256e2eb13ba4c58cc11a22c89347a94ceabafa3444a5a25e9c92b888f631d12810c63051e8da6856d1b9ea5a6b0c12269a7d3a89314d46a53790d25350245d1b672363d91160914bc91118f29b39d4638c11d73ab3d7e8a28e8d0b1a3b043fcac28e31d4209182ab0b1a3c5d275b92841d1c4191c498a307133a4d5624d068f52aa433833aa69a19d4a5358314d21aae5368ec34f8afa52b112d15f58c968e5ce366b0ad9dd627d29ea3858a24a563a85264a484881235134d295470b)
(br 85
(br 165
(k 8 12 0x509fc328eaa90af9089ca5629ee76d2575f50e368d23a2434d4748e88f3a8d932d948da428ed551a534a1c747554896a9a5cd67c4af6a922e29e3b4311da1d54236da2ab1da8853c748b8b98ed9432d5686752fcfc1fd4733a861bc5f0d14799c8749b0445cc74987953886d0484c748b8b2c36828ed0ce220c14661a386749a3d5224c228daa717753a8f4110e59e8e0dad953d3453851e4d73a38a70a932a7aaad1e9b210499a67aa0849a3e9b1714934853d0db219c8f54c751aa5)
(k 8 12 0x11d0a56ca9eb9a3428e8f52aa4468935382970f214568e14a8adb55fb3cec11a73608486ca8ea354b2b0a928e3a21d47608236931d2c62a2a453cbc51c743663a8d52d0c8488106540aa450e2e4e4d953a36362da8d12d514ca1277358e4aa91738d97358e4a5cd1bb691123a2368ede4cb4506bb9ac725549b67e1a23507f5886546d0e2a28c51d8c84dcc46ca36c8470a78da86e606353c6ec68d14722e9347aa428e674191508619d271b4686388419d277310ea33888a887470831b28f33a4c388f2a731d0d4b41))
(k 8 12 0x436b64ad174469a651522530badc94469572c4c785a94216a5436561fca994c2430d1a8588dbb8a731c24cc740aa414d458ba369b1b093548b1cae1628cb112632aa458e530ba288b9b48ba040be8163aa64b3f0b18591109ea576385cfcf66091b4854318e102651b32b10251a6a5214cad43c2d4a03fc86bf2b42c29a5ea28b12fcfc16e5629ad98da42364a98e86c98c338ef4d61962a530aa4c54162792e6ba90a921955714ba6a3b4754b051b2d))))))
(br 86
(br 100
(br 138
(k 7 10 0x27763524b1ab66b10f5cd465fc3994773a995d486b622ef61170ef2f17d6e1a9b2ee18747c5c64218cf5188b1b433e2ea3d784d98c31a8c26cb1a36af3191c2bcc651836a8d0a33b98b399ca710ea30a74490a63558872ce3668f1b2825064a26e631729aa3cbd0743)
(br 150
(k 8 12 0x30ee31b2be5151da1aa4286b9b2a8b1904d91e8e1ad0e1526328d4e0878ea1419ca785a334536cfca989d6185c4f325a18b8c9616286859e4b894729e8aa92f88da1a630a7a2aa413b5f2668b0b36cc418c734d826cc68d578619ad3e2349f22c495164fd1cae5cd431165f13e52c6b45d9cce2e34343ca1d5c35d9cee23a4698c469cd0ec1077023dcd1a730870927731d0d5e0635495e8d21d4e5cc418e75314555c92216756cd0d36136a711a8c86fa1a1d46cf10fa4a4229c870fa8698ebe2632112b4ee4287d7d3613f3186ce94bbd16931d021b66922ce630c331dc4db1b14629e5f0da189930e878af29ebe0f2631dd9e8d0e64f90f4853651a141dd4642a0e16a5)
(k 8 12 0x4bcc3bda6c97b8414f2f57d3651e1721186858d9149528cfa2d2e865a4b4b645a4fa2a50bb394ba1a145d436a93996ca941aef2b3917a1d167e2569b10aa91315b5364c5534b90c74186a994818d53a2cec60967464a9a2ca6362769b11798aa6430511a3055226c45ca728c4d946cfb4aa445eaec19f88919ea916961b061e21d174ec53dcc16967d0d0a1438e98d8228e8b9735397c26cc651b3d533f0a942ece0a53b94763ab89b13aa3b9c3e8a5ccc3106619f49f94f25e43e2eae10aa5564ac88352e2e8e4ec22d0661d6e2ea115fa290b0c267a6e8f0d14729cf2858cf54cc64325)))
(br 96
(k 8 13 0x4a449cd52109b0ce8d4993f22e8da1c74858366429b2be21c8f0b528931266309331cd452e869b5585cc35212c42931b455b2125c59f4a190d346c94314352b662a125453661a2f34f90cd40a9a3cac52e2cfa10b24d5d45366ce09349514d9a1c751b2d0459e5622377751d1a08755a4cc3c58b126a10e933a962ab09ab648aa468e8ba36864d45652d9aa354319052d73a399c92a968b0a585351a4395d9cce9f6182fafeb399c338ee1d65245c9a9dd626f26a2ba8451e6ab38773e845e4a575094d0a2c5e6b4b86a35270f1354c642a58abcd40de8a33cc33129336ce6865142ae862876554e4a8c9b52d02ae87459ac54234d6a993128527219d94705598ec651d266b15231d218ca8434917a288bc943194a1a75b394b4db438d81a4ce1a49b3794251c690aea14351a93117a5b0e1f05)
(br 108
(k 8 13 0x1313ec1e662a691a7092f0ab95b3c1e6e7319ac3c236361319fcd4318632367f43a58a287551465d83aecd55631c6a6bb1741d0e331d26a079236cf790d18de4e864840f27397a6c909369acee1e50c43b1652464e7b35a1a3633150ab8e9193866a1571d594386322ae3b3508d9082854346cd6322ac459528d8e97e7e10f70a3a7598818712a0a34e123a2e31d386ca7504518d1a518499468d54d14249524af2e28ca99f8b888db695446ae4f335678a1855d0e6a75264293438e9670795cd0e6a8d8a814d0646a2c312909f51a61156991362874122b354851a2ca7d4c61e7918e15cc78790b8d88d42d652a73590a854b2d)
(k 7 12 0x45405398e871535a1a910a58693b4b053a662a27290c94a3c5716494cf156bb8832ae8f15a1c6422cab3991541c3c8d92911b1b09367aa68a132a533e421268c9198dcec878928c92143cf3358ac143694516711e8e54c961e09367c967221e5c8a724d52cf21a43d72a5051ae53985897ae61a0ef570b1d9ccf478797727f478c9b65ae1))))
(br 82
(br 100
(br 138
(k 7 11 0x3bcb423d0b3d2421dc216ab732c88745c97d4cb9ceeda8d131a39464857b20c418a3dec8f73a98306e67320c4862ec3ada6c4bc45f5ec3418a310d9e9a2631b29b5581c4b6a325e619568308519442b4442d248e4952d24ad1277492ca1a63b9d0ce1)
(br 134
(k 7 10 0xc30a3a6d86c1147438a3cad9eaf936137692e37707729ecea3cae86132af1e494b124ca4a9d173ab8478cf5fa3b06172d25e9592baf84bd16614d94785c8429e5e8b90faf8a318251a6c29ece60e2e63a19c309)
(br 142
(k 8 14 0x2561472b4399f2d18247897d2eab21060a933f6c895b3ca79093f09099e8e53d2ef69b2422e546a98a4b6498c86562748527e46d3f4393f8b8c167d24d11af4797310a60d2eab21468a4a1416e92c138d443384799f4b8b89fa2f4b12d2b88323cac2968b618d941c6e8ea90da45c21e0c5862ecf29e8a0db2b2574922ea3aa5b233ca7117678b3b654f4b9f95503b9772fc5e97830ab31a9e125dca2cfc958e233d3fcc9b44ae8ea9105b689baa860b64bbd14fb4996d0c16ee62a50621451a3caba0e5261c539377320d9f0b)
(k 8 14 0x54e77210c34d82ba8cc354c3c18663a18319074745d531b10b9690b5ccfb848506e70b04198e86616171b1c21661654c268a07d23582041a162f6927b4554c6c30a8d2a454d1636164a985cb4384a9a6885b44a99e895c2e5b092d896c24a190b9685d4b485a76125922ea951815d5242ca3aa51e55811d3b0b2ace76328e9580e622e153a8f85b0c45c589dcb254a8e1e4ac33d0661d6c53a8f530a347a62a90a3df45398ebe67c2c2148bebd4222cc320c61853969f43065a42a3f1625f8d4b4c129a85aaa364325))))
(br 96
(k 8 15 0x9328623cc721c3449b9f99d271d29a31d362569b2530b868a91698d9b454973214550d0656c8b9b135786cd4145215c9528ad342a6a1b3d720fa610fa516cc751a51c32ae673147678874308f4d853b389b4750e5a58e9355cb44691e5589b234236e73b28ea78638ef4f8d83e9e44da848dadc944681de5f7b0cf934d9610775b65e45e6b73a5c352612b8bc3424e4a790c60c24fdce9a4ad4733847cae2e8d61c3c90859d8739a58b0ce686147047aae9b17498a3a4f423924a909a42af4b49a7c24e43892728a95790d4e7605358ea14c69e27c8da385ce63214a6961a49f0ef899da4c8bb0e1e19e651a22c9dc9ca867111ea9167238d14788706949d1d3e10c39a86cf10a363705)
(br 112
(k 6 8 0x15f2f848b902bdcc3bd0e5eaf96c3454833aa6722ac591e45cca632ae421e6551ccea99685c4ef2d1473d2ac276775181e4eea3a1abe1325)
(br 108
(k 8 13 0x17316746cd44d67a4d51b43136293431612c8b0964cb3546cb44d8ab9dc3c51c43952b9c48811445ccee54656af152b9a684c567b9ac72b05ceeb2b175b8cf6374328604e967128d2a4ba544aad0e9b2d083a1841d0c29d2229c87c4a341b51ea92e84e9231714729cc68118e50c45d53932f88d106a9b39b4548c74d9d69a08f34d44aa9d418e7a234639fd9d0b4b55c749a846cd55628c51d8946aae4226a9dc852d8781a677210d259e962ac61c86b629b752acaf4e687358b8770991e994c30226e33d8eaac1dd17499770a74b27b390652267214c43615796317d4f27a968939ddb43471a0c6a7b984344d0d568d12614333aae8e4ed43042d4569a1cf62e63aa63705)
(k 7 12 0x2a8674588b2386d21456c9a9d5932ca76aa057b1a751e8a855214aa91a4da761a8322a54c1423cc647446d048e88d266826d2c70f4e819f73a58ce830a786915a0d0c555418e884a8373869c48d4888311b8290f0ca20d1aa0c7505a399c2ce67105339051ba3d2633c496374116992a7705a1c5d52ab)))))
(br 78
(br 138
(k 7 11 0x17373abcb50f468c7276a1c150f55b0429d228ea1e7db445c88dae506878895590f10f5ca15490ee44964434999785ce9b2fa9811eab7343e776d46853a9b2f0a3a8331b9cec9faf63fa1e1fd0f988bd9fc7797d6d3626c5146d5798c29a6d468cc4952f147a69fd728315e14f3d21cfe1fd36aba19c2c9)
(br 130
(k 7 9 0x96850e7aa98d8adc5cf62769c9514ec47ce6d31b44b642ac61aa61e25a9ed0c96a7aa9021e86ab3fa2636c913646850d1e4d98c8bb0cca4d525287170661948f1b0a64d9870f5088d88d46ec673087a7863a2f4b4ed369313643d0d56c1)
(k 8 12 0x16768ce41599ab655630c9aa34c9385730f15e08d325870f5c8c327287ae6b67b12d51487cd5b24b484a5b250c3578c08c6479d4db4564cc49a935879111356191b0f0e64949b256654790ec950831d8c2352fa5a4c9499296d0d56c10da44572a6826ee6471734b608a09b4a28daa5cfc4fd2d3a8468eb550a18a7b3d2e7f3536885046996aaa2d2d12d92861f442a6d261c421e9e1fe567d26e5ac15593f07f96b042a6cf850ab4be7e224c14292d4c53f136c12ad5488943a694d3d826d573f449290faa92a2a1aad83451820fe893063626c60d0c2268b4114f699fc95931d)))
(br 130
(k 8 12 0x237155588daad4227b1719c3db1d52d907326b438a94354b444567650e3611e50e3a8955896ac67d17c7b1433191751b3d52c91439a821a6955a4e1e0ff1d069b49b48eca421e8654cb6364843592136d740e5892293ea9d34a996715654db482a2cb676c1046ce18aaac448a1c6ca394f3b8aabc2368933d5623690a24299b4cf57a84464aa8e9173d86528e46e2e5f2bd9e0a1a2ce5212360cf176198c57a3d12a96c8d908db3cce1f446ee65f8baa5a2494a3d2c28b219a887a4d39a59572acbdac25163339a1c5c549192b37bae869b488751e5a51c7330d430a3d7686ab232c2a84a99cc6c24d1e042d1cd69306749a3cbe086afae74323d5e1ac49a3c32d9c167b19ace68708f49846cbe93a1c5d564954f119a5d1c39a1c30255515271750ced828d)
(k 7 12 0x4ae6a8acb55e4aca1a9d175582bcdb4d15ecf508878fb1870f36d342733596b3c87c5572d916333d56d1092c8433d36264ff155c8a2cac958c33d92b67c8450e5f1557b2418721256a1648a1c951508aa112595c445ce86172772ae5e0b933a8ed995cd65a2729aa4c4ae6a4bd1750b0e1ec1)))))))
(br 125
(br 98
(br 83
(k 8 14 0x5253543466c9486a524354b6909d8592b524d98692909dcb85df5b512776e7b88d3459d2f859674dc4de67b7888b1cae321b3111064ef0f19097a6e7b10a12cee4da061a8cda42aad98884c9b26309bb49b27986850d474708351cbe33774b84ec2c5a4f30d5288510a5b0832050b4567cb451d2f968a1c9420c63a19472fbb94330b294944190db4cad4a4b53b09141cad9f0912d096a168a2352b26d47258494509d3185951cb4a4899d854396ca61633446a143d8852196125b6331842cb5266529a4cca32744bb665a9b24a28e5b2b8885165a25db2364c7432f65dc91122cf25e8610a48d1456b64a2c941ecb6a5cb6e6930ae4d96b6dc3a831cb6d6235377350cbe0b32d03d2ba75969a5053da8e333f)
(br 81
(k 7 11 0x25b193240a28796ae415cb3a1e5a7b05317cae23217e172d2b50f3f0da4fe4a6685f16d369dc9b968248509624936cb49f89b96c644b632d956a5c848b193b450b49fe7643525abc24ee0ef0921329499b21353884dcfe4b0927e0d9a2caf0a59c3bcacdaa4c2c2f90659c1b69ac2d3d0e4b8830da84a5cb992e793bc3c4c871b4c365aa5)
(k 8 12 0x10908d84c943c89dc3cff2d25248919668434d28596ab426e4188e6507e4c9de5a25a4b4ee7358885a14cd0da4c8589b6332d56a5c9f886ccd3f6c89fccca9a67370f69f99c214da4ce7e14321a159e879684bcb5622744650b2d2333f12996b3c9682c4db2d8c88d6ca5d5a17208187a1a7f3c93b2d2e64e892d5ca14bc242672f04c9cee613273a983b92f7799cb61ed952a6c20e5a4cc834e8186332d1926ca755a2ca969438c93aad9f899a74b13d839cb43b93a6c89d30294cb50625b1936526ad4b9290ca64a74d910d4b9720ff0f6c8d94ecb42570d12e3fcb4e292c254a9f)))
(br 102
(br 86
(k 8 12 0x2bc96a9c11463092cf0349d6d23191e5144792e7567b665b0d1460a0d8cceab14552a9aa39588686cc355697030937b29a5262a7374bb3e5b0f052a840c6cf54cb4a6cce1619e9dce44e71a1619cb3eae14e691925751cfca9cce0a19d2d14d10ec696a8c338474dd2e10d3749b3e1f252eaa2a4a24cada9aaea5c49a86cf9c95d33e5a514a2c945392ea315e4b94528b254989525c4394714cae6d51dcc5055610eaf3989723c4ba9d476312e2e2a7bb867a9c97a1667b3d0e7f19)
(k 8 12 0x28c1a50eab19e4954a4944f52b88899c464a7b28a92b3d52a705250a52cb44b822e721dc97849b4519670a2b30f466e325508a3051cb64b0b12618596a5c4b92d2f92d3dcfd471953ac44b8b4c2c1ad0f6721b379580d34536a56321dc67a1c21a529ecee1254494b0d444a7332564ae5a10e4b9246d9f92b12f2d06d84a333fb9895c2c626b6496ef0d44666730f601b72e579fc9512a3508d91624392e6b14a5b32e5de1a1971b9370cb979f9ee221424451a7b19ccc52d5286854913450a917cce4a22c67a56329314211a599f9694cc494b230b1905934c94af3f44a8d4eaf))
(k 8 12 0x4967e24a4365aadb188cab4aba330515b0d2328694e862cead25b3715a2af2582cfd264e439c242165aad58b3c4c4a58793f8c9191070f67820e1f2d04dc3d0a54ab64a13741b6403ca5663114adb33328e569250c2d1f1243e82850830fe9b157a98c99b6865342a942a655d93a190c3186d41d8d0aad67cb61ab90a129e124ec33e1f572a55a0634fd3b454645767f2582812a82e4e23332e688851d5cab87d144c54e29b45958952b61ed9029d4b2b57c261ac9)))
(br 83
(br 161
(br 100
(br 108
(br 138
(k 8 13 0x294188669c6ca4481a6fb334be1a8d03291349528574d31926c4b8631c5173d4aaacaf9326686915411669af9c47f09f86a7e9b4a8319dc4bc8e7f52b1c4ba5e9b83328c4b8535251a4b4334a964ae833bdc26e628c8d8c89f14d3cc3536c525e57ece5254d9b82be6f4926f0dbb92f06355abf670f24194662e7e59541b1cdc98a663134759e5a1a6324cebe28d3323a57549b2d8e6fa31122be6906a34d9d534a8cd59e922bf334de1b772193f4bcba93d8dad61b95f9f9c40db1b44916636392d27e2779f3c8c49f8559e48bbd93f4917b13e09279b280742a98acacb3f574d29515f3cc3536ad)
(k 8 12 0x4c46ad3457d4b98c24416d2326954dd9e12a5d18b7d1754a93756d96632d14d028a694ad955acf9693d22431505bb9ab4d29b2f9fc64a69675752f167a6caca6a629f14d95d3e5a414a54353119aa8d36662744685d528d54489d1aa89409192ac83056a95566336e641129b3153a4dcc752d5a19443b151b5d0c60e487b28a54f8295578b21cd544d242b68a17d8a5451982aa67f1d08e1679d91d4b4593f4c48923abbd2c296ca44d7cb62b4cd12a449c48294a7f558a52e3311312243fa94b7730a6d9cb74b19a334e2ab298bfe5cd793fc1a776719e44867b34d5416cb5f08d5ecda087b9d954a4496c4aa82334bbacb053489d292a58eaacc61ab714fc95a244f51d9586294cad96a9423a89b3ae254cc5071b))
(br 87
(br 134
(k 7 9 0x5c4a4b0345334a596995c2429a971451a4a2ddf035f99821a8d63069afa93339bc5418d4b569370ad99b3b5f8a937678468862996c998672d977a58ad9b98d4a26c469364317199a8a4cce25a45a4d4ddee3332bf455698d2f2d)
(k 8 15 0x13ad511a5b02b4ee9721c354a92ca34c613ad53349233452a2a8d2dd148a84bc94aec56e619b0b45577c7ccc67a8c46daa10931dce4a294b3c54b61d458c31d7e7f8f04931dcc46ebe11d2361263b9d9d37a291d2bb1510b456be0b24d98d2f8f09b31971a3a6f739991c336328d8a50c6979291d14ab9a6e531559fa8e4cc4769b3f2776751ee64748ecfe6e6323dec5290918cda33484971bb96c29909319b6d22344689726e4ba6c4bd2d5a6322a1ae7e43a282b59e8115a4559a6d51818e36cd095a5e6d6a8a366c24ae88d3544dab68b151897b15f45d9c2be8b36e4ccf10e46e7e153454d8469b41c50ea50d53686752d7c06a8d2972e978498c0c68b9b909456d257d6723a2062b37a290c8f6519a26c4696e2a236cd0da234b7152989fb3420a579bc554689))
(br 80
(k 8 11 0x4b8b70b12e25d3b0d0fe14b0d45862cc42350d3f90d45a961210d96a12a50c767a2c84855b3e366d668628fe36cc4894e94c4ae1628a13e4763b36322243ed14a933ecd8d8314db4b31c11b3fb14da9f0a69b4cd8c8818dd3c9e8c795c365a1294fd8a6d18a9705586895e7cdaa584a0c8299a2a3312253a2530b20a302b997d9b199f8534db1904ab36334f09d9899f0d969294952d12ecd18aa6852e56c598c3612a3)
(br 150
(br 45
(k 7 11 0x1e4772cf198aa549f96928cda1f52ec5077169548694a9052ecd13f92a3617471368b09047718c3f8716394d2aa50da2544692acd8a82e90c832e68487f3099a3694d4a9f12554866e7e5f1b4976292b23ab4d759a42422e3a6d09eaacc62a31b2a71d29a554b4f2ee51c7728e530334f5612985541463a5cef77528529544a871529b4afa9e29656799886357799cf62b0d)
(br 59
(k 8 11 0x2b4a519a424cd31925162469fcf35d15a8119a52c31a5cfe6389bc544087931cd29751a544dd1626e8b298ad255460a5c2c46ad2168cb15066d11526737358a54556f22b9313a276621fd4b4b41a7c2c725848a5cacaecce3a1074d33e334f2662986314142f5f31a583f8da3272b98a2a67d9c85ddd0657ca314624a6c4debc5193328d36ad0494d86352831863cb9246d56ddc4cf762ee33cd819ddc2eead85b3ec6c74b899dc4236be28cea2666328d8b971634cd45bb936a5ab66f0d)
(k 8 12 0x454a513b9b9310ff155590c62a0a988ad4162a52a0cb493f4ce0a33c67a7f898c8aeb3c568ad4b94a8328eb3989ae98e362f2c4cfc518a5638a9a2b3e3b4f0a99298a5688c906a912a8b2ea56da4da5748c90c62e341f4ba3892f5de4b693f89515235152314936106d1778ddc52e136a598c8da324354ab68a294548714ab348a88ea5ec633e9625431a5e36ad639371058e9b44a91d9b8db312162563a8cb3c9299a42c67a0b1d4655a9703c9374ec92ad4ac55476514628c4d88e433c8cf17756a5cc62c6b3c2c2bf33cb92b2b6cf310c756c544b956083b1b3e1625cab99ddf1e1368b26ea310b56d8c98d2c4dcc657ed21254ed7e628a818ebead4bccc4632e20f02ad09d14b569b6622b4cd679338a98c18d5a2b44a94b4155aa315ab9988ad8a89508351ab59e79041ab4aa174adc693392a947f0d)))
(k 8 14 0x225471d20a4767e98c6c8ca0a4c4828a2d959f3f8eaa419e638cf4158951c767e18e99cfe36cd045d7e363549faf682a8e6e99c5458c9d1aab194d356f6a34ce2a77146b1abe59ca8a8c2989ba8dec12431a8daa36d8e6e2f67f28d5f848b4c94212a50c6da64b31b3c6c46eba0c6ab5cef601dc63bda8ec6332375f0d190e36abb38575377b14528daa36d8e6f1534951057486b18ac6c536e25a6ba46573bdc245899f5ec21d7e124548b17c22a693398c67ebe438dd9cb73b)))))
(br 98
(br 130
(k 8 12 0xd90a896e92233756cdec34851d37bd9e732a8cec8a8455b25b21aa321b4b9bcb411ab4a944ccc65a2eaa8a84434f254cb64a14a5469ad94b63a5d426a69bab645d59b4908d4fcb62b3304dd955214d42069568a34daa65a0692cea9a88595538d66a4c51cb45351a5c52e29e8d2fb663a4b44faf749046a569227c4fcb6c2d98a85772b37051c959aa10a32eecadee6f4911d46a6ad98ccfc2183c9236152d26292bb98c48a32934b97b53c96e3496d848a92eb0d1c488fe46496a969a9f9734b5618ad9c5653f6c8a511a63052a55b2530d929d4e5b772d96949427f3a292a53fcb5071b)
(br 140
(k 8 12 0xa906ca76cd46b443665683081235072d25a5c8474f34f19a3c86f42365691b253e5aa328416e9e8d34896a8c2052624d46a112d5cc94e6e9e4a4969b2b94fa0c5746ca0e6aaf8d929e4fa0e9a8d36cfc26a2463b73498418d6cd508336be938d87914646c24d2ca33c8ad285536529614b519e4662967928d074f96b3c5a562276b114d1b66e1bbd866b449a9a4ba5053519f7b26a5d1379da7d1a29a2466a8d1b213335de9743692d1b6362641332de1d34869f41c545a5b233d265dc66904b2995460a93a8cd588c45187d335274f1020751dd26ad2f8bdac59a1bd088d11a9b0ee6c98c3b97b10b4f2089923522936883e9b22677a5d103650a13a8d94b5024cd3d0697)
(br 80
(k 7 10 0x43494c2406d66a934d2d8a485b4ad34336f72549892dcc3bd2492a9b2b41c6c99cdc2cb298585b167b29ee838d93725ca316e1a1068142499816d2aa58494ca2897282a6a0cee13f775245dd4a2969b6729c6ee6083408cfa9c6d0da78afc34af83c8fea52d94c25e1686a8c8584bd3636146cf86a0e572d)
(k 8 13 0x5cc6c858a3534a6d3e3b3f079274c624b0d0929fcc765afa762e4d9a6a941334542946cf29a9b90613f733f93b58416e76af9df325855f0a34d89fb0cdc7b93f734ac542e2a6b642cb45498a6b35b33f8e82ea644bed23dc1279fb9ded333b0d5a283c9dd8b4ad24afa9a58e76d98a8b893f94c2ca6c5451ebb1b102528d92a6da2369310958a8ea62c52912940c2c5a4fea2c6c6229454a528d89328e12b111b36a0437650c64194daeaa65743669a94e2e3a2c529476134f1462c636f70a4d0529409290eea54cc365a97))))
(br 102
(br 130
(k 7 10 0x33d428711da5a4c1a4b647434b44c6a504727e99a263a06936aee89928b096c63112ceae6bb85bcb94e3627f7b26e92a2454aba11265a4ce6328d14d33e3612244d267e3446d2381e49757ccc25d268916152e923b88dd854b49a44c64cc36a24b2a76436929138821d9e690862d283a5a4d52ad)
(br 140
(k 8 12 0x96cfc9685a7033f9289fc2e8a6904bee675a68a5a9e2a4bacf968d10d956972831454995e752f618ead4a8b942867ab4972ae8a2be4a699fc744e4da688969a34d92a2a4753957a3424d422855e14749089a48dad90e224d1297568439092bcaae651a6d5cb544973e9c9254e4b8cb446d2db8a93774b93b14c514d32d4e59e12f4512fb88938edcc25289a2d24b491d6382a4d329a2cb67e2bcb3cec57d3b49b424ed2d9ce64bdb449bab26ad262ab1)
(k 8 12 0x514a68a5456ca9cb641b2cfae86cb3d52b904ecb67f8a99eb111d468955242cc754a2526915a8e9d48d5483a9ac454b63590c35a4c3b91e0753be64b2a3588a6aee564ac9d54d99889093449a2b12b67f1d07514a43568894bca49a5622c51b159ba5c53529496162961a0c7af953bb85c6e777a8d3449b3e369b88d10b4b81465db8c2d9eb108d298530f2935880cc28ddcfe4594c9363a965aa113a4565a295062e45262ab121896b1cb9a4b411226cc7433e364fccf8e88b4b4a49a45eed29ea4e2ab1388679a43233fb3893366ee366821152eab4b996c7448891348cf4544fd77a5c75b224c8eb658ea5318ae8576826da6c6c3667e10ad967c7436733150cf8d849cfe3a292938aac51aab)))
(k 8 14 0x24d5b1508eb54ad0d2934bc642b4d2ab115b4885a28a622aad1294de8a3cc141d55a8294524c8a98e6e975788ca37050994bab423a9731a9482a36034d965aad8ea1a28c4dca6a5137b3a76ad8aa35b2cf0089329a67a0d2635685f1fc568899e98d4b1d15a0c71b4cd4a2b43fa962b415589d041aad32ad08b1023faae2a54ccf2ae3aa59681a67ead8c852c6c6c9320a2b12652e50c65aac70cf19e6519ea6a963a8689ca773529b2f272869fe2a1025890715067cd44f4799ac551ad929a9f84d6bf398a82366a44813e3191c3f9fa2cdad941b563219e8d3948da6e46d372333f2f88b2154ad5509152b2448429a423acf9a96511c314343c87945cd62a8d568569354689ccd65a5848511a56dec1e48b56cd68315056cd51a4d88d4284716c2255a6345895c6cbbd2c2ecb4ff1d52b6556b9))))
(br 155
(br 153
(br 98
(br 80
(k 7 9 0x485110be5c511484f7730930f61a5274f35896dc545486e66503cc16e64443b13b733d87b25cd61e490a440f6e2a2a5d264446ef2e3b2422e39788dcd46770b61ad2e4b43369a96c44296d2a6c34f61533ba5c4fd4dcb9ed472b)
(k 8 12 0x29457d695167f115344a892cfd1534822b751532dbe854a4d9b71328a79ed3f22b490cbcc61a2569f2d11d9fa9a605713362ad93cc14a89711714da8c86882aec86dc64a699697d0499885c5367b92aa29d04764a26c65989a4f6a909fa98baa764b1588898c4452c743b8794dc55516cb244369211d0d9688aa3b7f6c8a49b30d1493c9b31508d6cc44364c66d1b2d54a8889d45894b5f086d7ed20cb119fa2bbb11db9a9207b66cfe22d10f6354a214499354861026c8ee9b31a768a4551d3448ad2465da7238c924a7b86cb4528cda0890d45aa6654d8eb6468d268e8d96a8548e25d19a19ba3bad3cbb99b0d3dc46e297))
(k 8 14 0xcd25a3652d64c344b8f79f95316938cfe4a33466c94d595c449f882cfdb3349572114d4445155e2bc695cdf44365a88c959227a6b0d6b992d2bca77925b5566c54aa972125b8a8a5c642af22a0a71d45545beb65920beb6556b9086cb4d90869a65a5f5b2634b91517192c34d9157114e8434937d25b251718a8511025691a972384e9ec1a55a978698c4481d61a9d10d4e8fcf65357b26be9b22209531b263a36457b3425cfa24a5e59b71254f6c98284fe0b21066a5c89579056cc76f633496b2466a0a32505336e321095649ca0d697105479427b66c46bea9054dc59a0a6aef79b8cb59225d051b2bb14d46ae61a256972ec19b259fae42a5af5094d25ef2c988892c146aaecb912e4d86946b264351))
(br 169
(br 65
(k 8 14 0x3653613134c143362234cfc1a60b2154b24284d520a0db673a9789915305348529c452a346722a3654a570a59a8a50ce2348e51198a52a2512bcfc649aa7bb99350d99aa94529a2571a26a9ecb6bb08ad34cf6c95f14a518a33ba229b648868cf90a34a950ae40cd88c951d9f81f52e25cae3dc442e4a5c4abf0d4765a1936928c2153ed98a8d51b2c925a6cc14a19089add56112f9513f90a2a991424765acf25a476c2929423660b71121509211328aa3b614952e4554b4fe0b9d1e83362325474518a5869618e9691254d9b452ee33188cb427ea382a1a2153f153488ab72992224c890da515a8825ed28ae1f2f7112d8ad365ec5)
(br 41
(k 6 10 0x22ac906caecb950cd413a1e54614a8b909a4d964a6c0a5456762428ab660abb25ab99a9214550d0a2456761b26982aeea21259ca5a5a6423345b2ee2b9f24a8a9b390cfc4fc2e543b390deebe8d)
(br 81
(k 8 13 0x6c83bc54bec903264b216684592d334f6c98284959a3260b21bdaa46688d1927b5d973510d55ccd4a49b21ed324fc54dc465e5a8a9a46ca349290d96931159499b33f908693644c8bb7b8a9e60a1041e48f3497c0ee0a0f29b2f9ec21b71256629089b4344ddee2a776492d1dc33e5b0d0b94c65a254969967f11077b98cd27f73a7a5721508bd9ef1504c9f4553b8f725e652c6771d897c5490d3f161b32d4dd541552d2b8be8f05124c993b8ae0ea3313190a2a4c8fcbe792e2bb896d3c2fab7160fc3e84e5b0754895c26490e0d711e92a5fb988507e5f4dcfd2ec5)
(k 7 13 0x2aa2a59ab12d26c8d90d99fa4427e694891d27f21549941b37b8a84967e3d909e60a4943c91154cb44b43c9dee64bcb9dee9f2150888a1b2d2f72123a4365a13fb9dee2a52c4fee77b908082344b773bdc5406716e2a9fdcef721c39212b452c76454bda9679b99df3a3d2c63694b6c861ee77b8a94b0462d2675d6e77b90cbd2ec5))))
(br 165
(br 81
(k 8 12 0xa8c446a90511f4d66c6416546a3b4dc19190ee53d0d3db174631462a3a0f3878cd348ecc6e633c82aa28cb2419f2bc19650d2cf4c74629b6553cc497da7c7408db2e1e9b19b9b14c62e4a8a32c930e09c77b594d0c6cfc18d2867a9a5f8c9e4a6a3a8898ee6c54dcb4a8a6a25b2b2576314f3576596dcd8a414c911ecd11654deca4952a7af659c41b3712c512f358e97113588a0c1ab9d3e92b20d1e20acd3554226c534ae8362e0cb38d50becd3e8d529acd509355348e94d668bbd37225d30f7b53d8b738ccfc668a8dfd694b8cd1b341dae7e15ac9106cd2c2c5678cd25c4659a62b3c2a5924d5aa4b58b31d192d2a37f5a418b1db5cfc6a92f62cc6e721)
(br 73
(k 7 10 0x11d4145296c82962d112146905285524fc8f28632cd14d8e82f96914db4b65078323a9a86cf224fdde9b738c8c0c648ea222a66a33d4d8cd144c4f24752e2e6974689788b665a544b4d842ef2d9788e9e45766b51bfdce42c5)
(k 8 12 0x25d514d433d69a88cf9a8c91229762c444a814b716ccb58a05d595b32d9ac74b48c1c74314d9d9dce7f19252a8a6a2d3514d41a67e4b59ec5888c50ab6c8d996cd63a5c56912d23b693674e06c91d736719a6ae9c7e26aabd5cfe322141933fb2c14486d6a693f516224b52123a90b3712c525a4b62290d444b63aa6822db33f25ccf88cd44159a33423ab4649aa4f467ae59aa119e48482b667e7dce8d5334155b2adbc84b4d94fcfc4c9213aa5c6694f48b3d8b19c19051aa96d453514598a5e3646ca6b4596b148298962a6a12ed96243658b3596c74414c5b58b2cd65f212d2222c51456686d62d3466b3e5a2d2b5efc4771a33db38726a2ce62c76d608931dde9bab08ed36ce25d8a022dde9ac5888b4d3543b39fc66e683)))
(br 157
(k 8 12 0x12e8cda43498a234c93563236459d93190f24bb144bd8a35633a32189e8d58c9ac62dcc2358a356338d18a35633a32c88d11a4bdfe6b1511966853633876acb2d8d8a33d69062da70e2d2cd2d298b16f7739098718a14ac515d629e70e536a37b1a22c59a5041b6321b4692ea341459a9745ce826adeefe9762d8e2a93097c4519a286252f3193711058e1d8a057628cd079b9b152f87a689b67c665a334e5092e1d8a9718abdb3c20aad574aedcef731908b3e7c3ba32464a61dc6298d377b0649dc6282bb14f297cf8629e45fd7662c142a2693189d1e4eec91626858a97bddcc3152e648c50972b919314ee23d19670c67d0be1622b8be7918d2ec5b9d8e2aa3)
(br 81
(k 7 11 0x60d4f8894f8e853e3ac5d0cb419383a88cd8c92d544c9173a38b1d94f7c1b152e5451d4e59f690a18c987968cd354314c3c651a8ecb4f7c1861e321763b2db9d34357116282cf1d1fe9e32107452a296c44b3c74546220c567c46ca11319a0efcc4850b42898cdaee60c64293618f12564095b2d3e5b11cbb1414d46b34d588d446686cc746cd35aa18dbd34e2c72f4f62c67073f)
(k 8 13 0xa2c3413586a3ad996b3c466722944691d4bb148eb265b6918a35496b162223ad50d269ec2c58ccfc4b73e2e4a6925b48cf295b32d4840c588d7cd224b5f1b3678ccff562cf190a134a33ab25aa2945142366cf3fc689733c4fcfd0a14a4b99f2d119b396757d0b3fd5b14b6142a52be2335f0b2639fead76242a12cf192d214a9f968852c242d949f9f9eec50f64444658aa1111c6964df95fd5d84908ae3147d2948e859faeee6245454743665acf1199c8314cda8c44a2a9f1d96da4628ab19aa91b2b98a7cb4d2c5888c9011f4f678e9aacd29e1b2b9d3b145064a60e3bab2bf738ccfec683))))))
(br 149
(br 140
(br 81
(k 8 12 0x2972d64a3c4869a3243659367121ba8b96c9f45c8d964a3ca6a867ed514b16d1a31d0623b2d3643db1c1a67eb14b86496c63a0ece534892c42e896d9e9e8333a973e8b153c9f8c4589544ed2f631b225e7619eb196e4d1e444950a7dd67f450a7e4d9e25c11373418589752f979fc946a94b3d89cabd1b4d50b34a684be1c2199b1fa0e7e2e6a5cfc9f8b14be1c8486ca23832976329a4ddce7e83de88316246e1c9693b4b497c3d3451e5a285063264968e5cc888c6df2d34b3eca4b4297933dcfc2b3979fb2664d06327a7a5b3c34f4b418b108d96d349d88edbf073fc3a5e9ec5)
(br 65
(br 185
(k 7 12 0x4b4b39ac6c9f43641f73b21a685d9642e93e7d18ea19fb54a6a8a3e86ab65111522ac9f63a873a0f61ed1aa91926ab1c6cab6f204691f4e448c73d8c796d345c98e29a23a47a5a7cda44cfc1b64aa2b3ececd02348fa708da2d97265349f9f8a926c7d10ba706cd9e365d2968da7c36485a691d5351b11d5490a5b4fcfcf62044448fa70a5a6cea0c6811d69b654b811e97a714296d959ec5)
(k 8 10 0x13f34a5e5ac909fc76ced91b23667e31c6caec59285120a19fb1d2ed508d6aa223648ea4b119f86a91c63a85122223ab252e234bcacf1d67b34594d98d8b95165a514a288d23e9c969b29f222a58a6a070f4f9f90b10a50b5448a046aa652e44452c8fa7159c991da5d3c53f2653e976567b143354231cb2881a7b152e30acd06ab36bf9d0d56ca5b672223d8a14452e5954f3b83dd9d6530f4f96b169a343b323b832bf970d95c9752448e9aad988e9c2d263b364a0c2d9e9ad96a9a753d8bab14f628364ad66e7452f52b0a9ec5d3e3e7f63))
(k 6 8 0x334bc98a970fa364d530e11e9655b36ce0f6d904725f0f2d62d343659a334c5c6a1218a488aba29a4356f262b674e0cda68d24723a365a7a6d2c0ce6d66aaecf3f)))
(br 100
(br 81
(k 8 12 0x1730baa6a5c4ed8a516630924a444d953c47a263b3f06acc4a10d5a883da6d8bbd2e81ed36c5b293f10e33d1b091aa21d8b7308d28ac59f92144e1cb619e6cc2418a3697489c18c74249bb9cfd0611acd2b44259a75216d511ac54bda44c74e007e6931a6d9ec5b2811a7b1d59ecd0cf8486233d8786867e5d87a7b14b62b467c946790b56a1a7519e59d4709ba3b3e1a4fccf61e9ec54188591e86ab43a91a584c7a8a16cd0c6c54bcb496867dce3a485111892d2fab3c769e2baa3acf3186847c7453e5a19e692ce5d19ebeacf4f8eb17124346685351b0da299466a1a7513f4db544c65a909678e83b8c6284db3125e1ac5b68d53146a98b211aa2bb4d33c276226c97498b061a59f4f62c76a34b)
(br 65
(br 185
(k 7 11 0x2425e59a6911db484da7462aa42a59ac79fc44a59758488dd159a6a8c727e64565b4c264aa12365159a18b1b6a90913684da4296a22a2b3d358b4b8eb6442d4a217454943fa94a28c7a684854b49536be4268e47d38cf07554a5c2f2989a52ead09719e31a58cf84831a5d36c508a368792853107f3cb1642a5b296752c29ac53682ed354a7f18a5296d3f2d)
(br 177
(k 7 11 0x8895f6cd345494a6a98762da49e886da6ca5a4cf6cc244254219b69888b3c75b33f18e6c8fe4fd4b27e65ed35f348a5a8442e8a16561b49a4164a8d2e3a86b671e084d96beb38a5069afa5f0f6910b50d1452834d7d8ad91f96729e294529fecf4b16934862a1aa53fd7cef2d)
(k 8 11 0x1212428de154d06ca42d5494d33f29ea399e1216cd1e9a27a18cab8eb667f4b2161b6426c890af36547490c969a2167918a9767855892ab4a534c8485d167f2d0d565c529124be1ebe1b296cf46ca5b45b38d51b3592268e62c4daac1f8d9294c52dd145da9652f1e23b1b497561b2d5314b6699fda42bed93c949366a214a4399f650cfbab66121a42a59a9ea4aa118a4cb646296952ea2af96e362a4c3aa2afb145294b27ca3c358bc130f0b0c3d3d8a28aad1675d94d3cb16621e59e3142e4ff213324eb642b49962d154a550a69d52e5343cda54a67c965b53)))
(br 153
(br 33
(k 6 9 0xafcb4a68d3d7e4a6ac445596969c5d4bc742429b6a854df496d463b3113e2ff4b2223646996d7f4ec528e25d474696f628d52a6a6b1428f8954e5b7d22254e5b25336bf0d)
(k 8 14 0x57c348ea1608f2d628b0cb61a42c2cc742d84fdce8ec525b0db4a940b6c523b47b9886d1e962342551a2725a44766296a12a7113f9eebf4d10b14b3fb165a12a5298b2d3c9516c89b51c2227b4d95121a85cb48f5f2aca8850b161a88d2d3b3109ee152e28a66a5c4bcb48690d6690d96d7f7211d356622234f6292d5bc2d3abc4aeaa6d7e1a974d8ab2e25c4694da5c4d827f7123c2c9fe24d242cd58889b1aacd3126ad45b35f21a2a2d957e9a35462aa31d98d2f4e11aa78978690d52cb72d131b9a1aaf242869518eb668e63096b14f2096dc6177318b4b4e82233fb8826f1f3f51e9b7321a948b9d1e9b4b3d866a845363ad92961749fb988ed45572d528cd1735ff2ea3b4e470a6dcc316e77f5bf2e1b31d42e8e19b11287225bc5fea34bd3974a49b218b978888ee9e965365b4f2225a5b25bd4796c352e33))
(k 7 11 0x2943d8b398b1b23dcc2ed870f71b23d7c59ed228ec525b5f98833f5196d9e9b4b08dd7d0b6690b234c53c8629ed7614b3dd341ed8b3109de1d5f52e424c466a3a86da612212b4c94a8abf4d96a94fe5b0969fcb253e1221aa7cb49dc270e1b41b48f732ad4bb393b10da0a3a25e172d0c5a58c54b9dc61d2ea5abe8a594a6b1467acf1d434af98a52e3b3f18abaa1b090a6d9d8757c8e55c6db263))))
(br 150
(br 98
(k 8 13 0x53b28833fae44851d6c8b9366ca7b8c6d4c999fe9e7b1eea28a6d954f6c8515074d2d85cd34364d25cc44db3f1b257d3bb48c3ae6d9a687f169409a4b2b64c621d5f0d94ed366613ab929a474408db4d594c6d941a9442946cf0fe348afa9a5b528869d54d29e86d7cf64c4cf0f2364fea526252aec29a9fb9a965945da3797af9ecb88b8cc54da594db9898c34a6d3ebf332982c66253d0d67b0e19f973dee65b14f8891186d2d465051108894cea4091a2233f349b488a7e13f710a943d169a7b05b428851e58e43546cf05b3c87929a6d5d82434da5a6b933fa9506a114aa786c87b3cd4ca24c8436be7b29a0f69d436e2511d4660a7a668a6ca943653a2635f8686da7cccc6171549d4a2a04a7a644c85b1dd4254ca8c75b2a54188d2da54855a7ac44fcea469327d11a58a6d4697)
(k 7 9 0x26aa114a8d17226a626a25d0fb4d528954d61a26aab1464d4a55c87d5da355ad92220cf8dd0511468972944baa4b28cf5c8cf4cd628daf85498ca11b2999468d14a3889754b1c4951a67ae6a22e467ac4358fa28d629729a1e53f888a2cfccf588b994c8352a8616cd))
(k 8 14 0x3351129ad3aced921a2e4cd1f9650a586d444354a34a3a3fc1829535b3b64e5336e68309f8689a93a0a747a8b663b3310a8885dc75b208d66a1433d9b1108d8eb6408d5cb34d226b1d6c98ec60bcd463ad919b11998a6b345359b1119b0d15f8d83fae43fb1696216cd07f66b1c46d1a294feb907f3d99e3c91b52b14b60da528a53db15762ad490cdafdcd0b1aa15fcbd359b112230d9994c8d93d2bf4d6c8a6c6e22236889b2b929aa4a227ba1a4fc65c3f8dd34cfb2b16c624b1142c729aa4fcc7668af93f4d62c6ee68318a3145367e9cb362233446ac688b161a424c39062c52ecd85a8d4341))))
(br 167
(br 153
(br 100
(br 41
(k 7 10 0x1b3551254ec34b687b629562e71b11ba9c44485533dcb6bf4d2369689dab41a58b2d3c89b09534b15b20d30b2ee18c889b47b22377a5b146c8791fe2254512111af87cf69b4ecc4909213ba76236cd5087913a66aa31d17362c6db24ec9b2e65de96c517390d448d8509fe42079c9ad32586d7e5aa5)
(br 25
(k 8 11 0x9b629e4475360c69ba59113150b07d3498c889fee69d085e9c4460ad3a6e96088a76e227488aa60b3118a5498e23a9d364b6c45374db99ecd38761fc6c93a3fd2d362750b4743c92d154a6a4a793fc86e6a5111548a56290b0a9b4eec76151db9dc55105bcaaa412c27d0754ecabb488ea22d7aa60a6935866c445299a4b4aa494f3211571db984163a86cb419bd2cb4f227b2d4e9dc4a9524fc7d5b5314341dcf6c54ec441860a414ee0f70512aab35b653697)
(k 7 12 0x5887bbbdcc26d3a06c9ed3618a85a855105e9c889377798d2c54ae60ec50aab736687b0ad3b8953d8fc628fe4b4da5c909213482c31b929a4d59d8469a58ea5c2365363b77b996c1a38692582d7eee5ccab2433b0a54c642185359369786d7f125457d8e9a65a0d29d23a4b49d98a7e6d0cdbb82dcc6bea59ec98a1a8913a07b63862e3c25c34929d4d84166a5e2263)))
(k 8 14 0x1110a64dc34131a8e9c4ddddb31d05365e8d0a546aac2951abb05694a9b2652e1e47155b1db20afd34b1469ec5091aa515256894d7ca958a5d9a474b9cfc223a723892d4ebf4d033af81a6635f3594b1119894d52d7ca629b2127f11b9a848eb764a6da204950153a1acb6ae652e148126cda24cc2911b98d67750a5d8b2d2f21771fd435112624d42a9034c452e25c7f50b54296424fce22855247427f518ed544bc3536d96393f13fcb911bbf4c92a626b0fe4a896a54889fcf65443d8d32d989212762065a5312596a6d4b5f11da8aea0d23c94c3ca6e634b08e5dcb6050ddf1a7936488dd4f61259ae6c2551a444f60f6632ddde7e48490a84bba428e9e6620ff211b31d52dccba92a1422a4fa7b1327f0ee9535813b712c88d3c9dcd94da5d8b05))
(br 169
(br 100
(k 8 11 0x79349773dcfc18a85e1f1619aa904cb67779fb16e65b1219d865e9b2d97890a4b972f662a178b18b730692fa6e7e9707f8d88b64ccf1219da165bc38bb14790dec42e36472aa0ff1b6291b8596ee630f2d19f21173238c519b8504b5728d66b3cb71baf94c25b4d97921494cd921b6a1745173929b24962244589082e5f5f6d969a67e19b050a661c8e265053f87f0da4b92c2328a2944b3f96f2ec51691d6e24cc2c18b45988569a65a1a498dcd0228b3104631429a94b72dc2d7e3683)
(k 8 15 0x9fc941454b8652db16e621633d3b6296c88a765eee75f298b99b2b929a57e4ac541c6c728a96682bf1bb996c90a222e73f2da8c46d9e0cf4ffa65bc385cc451bb999319707d021625b67c6ebe53145222539f829a944082ae1f2eafd3636836284754a2e73527e835cb6446ebe4196d19e8dd7d62cd02970f21a685370f219d85b19714142e6cc4dccb6294cfaf94c1ec1b5726ca969a838d867e6d7329a88851c871224acf3574dcbe1e7ec5468c70a154b3420989b295f4fe8a5347b9793b1373f518cbd1450c6c2cab4e5e9b2f41b152f2d10649824c8350b344d642d901ed06cd54c6d8e4952104196c4971aa3bb82fa6c88a4a44488a8ee28304acb62257488a5b6992e6f2e25c6cee65b12e5ccb6a33a64973653c3cfc16436b1cb61ecb991c669214899b12d52a7f736c96ca62942965a7f41c6d8b05))
(br 81
(k 8 13 0x1292e6648b9b1484dc6ee971933113126a4d58719217d369562cb62230f2d0b2ecf4ebb84bc3c164233462a3462aeb051053482a4d2d9ba8c588b263a2aa444db83175b3aaa33d05d584f6cecd3162283031ead8a1f496b17269b25a3666a167c4cd583ba90559ed7738ccfc628444a141ae42c622cd0cf848a4a23839fb163214bc1c84496121aa84e8e42a13071164c2c484a8e2c63c9849c143b9213fb248289564853633b711ac92ee7e5f12d2fb3c8492d88831cb461d8b0590867b3430e5f9f97b67b16325bb9896c4433f47192423363260e7e20ac50c588a42c998e9c5fd9f87a580aa95d9f1958b344659a0b631b355256b24d186dceeb110a31a35364844942fc85922425367f878cedc4b64347b9b152f3b)
(br 73
(br 98
(k 8 13 0x17b2d9071b18713b25f0f7b2773f8ddcc9f97352637632222965e4946cc4425c1e6ca8dc3c867628454a42469214ba0caf9691ad2e53507630a55a4cf3c8a69e4b4a151a59490cbd454bdce372d2164844be43738d88dd8cb892d9ddced21e461e5b3b22225c5d72ec395d48726b9a0d031ba69092d290cb42d92db9c6d9e4ec4d8cf41d2c25b11a5e0c1294d74f4b41d8ca69352e253a591b27c16d9f679ddce7f1934e48511c9ae659498d4488a432d05bc3888d2d87c99114942d81f4fe1ee73f9d848d7c6c8d93c8a54fd225b20c488c696cb20c3e267f3ba5816f673f14a3d99f2d63dce3705)
(k 7 10 0x10542cbb89fd8ec223683b39793e91f1906a97c429ab3f8c8496e70b0d69faac54cb450ad2122334767f1966ac42d319668d3ae6c9c1428632d51520a6a18cb367e12db9c145093d0994b9f632d50cf20f264952db99050cf8897382a85525cc5ce7ea127f51094a226929ae6cf8cb3636c7))
(br 65
(br 141
(k 8 14 0x72aec3f1426cb246c929b3cb46a8bb438694b8e53646cb24c5528d529452ae40ff5152b24c51f850ae44bb14ef6919ab59194b50a18ecd315424e4a4cb5b2354968d58cae452632c5232889b2c91f857d8b2d2bf193bd341931d9e91d9793d4beaa5097118e5052d62869444a164ddd2e064c774f5142cb3b145042371b2dafaa2326160991c4b22cba7a5cb58b8503fcf5b25053d4bd422f2c4aa2afd9c82aa2af94b62c865b77528b8d045a6eeb6a165ae333d119428d530acd50cbc2efa925f49031cf72f5dca78962831f4ebbb156b8c8315036505c993213654a8d1eebf2da696b18e7e394d5314ab1ca57c9762cb44954a42d5a54450c2daa425a704e94c6e274bb1fc6d1ec5f7762b266373)
(k 8 14 0x34f6912dd393113590a955648511466e373055cb6223249aaacbad9e3a366d5e6c4d7124d5aa59e3ba78c9350c534b1c31e232906ca23b3ba862ec4a8aab75c392d2446286291d0ac72a26287d1fb662a37523b674f1d0d5639716ca726ceea08eb376b55322d4b174e31cd916d390c56c8c563c46ef191426c847284c5b5c87064d4aa8b2b66cf1d242414665b3678edac19b2d6cc4c76777055c7767676c95d4c44659a1a51962cb58f11b9cfcb998a33488e1c628c567ddca494588cfc5da9773066c269a122476d3a701fc44db9b9fd8e324a425319a28a190cfc5da9773111223299fd8d930b))
(k 6 8 0x8cc2c3267b1b236770c79f8c55a4bc8c76698acf12e778dcb4314626cf739fa1618b451676698ac718e62b3c6a89762da63711))))))
(br 169
(br 100
(k 8 12 0x62d353b25e8596c96d2c4b6962df152232d12daf95fc3c96765cc23896d36a387978858c2a9b2d216536e731131afcec174b13baf8142b93f9055d95142d8e7bb991c4b6a2af92f4ec4fcb43f98b4d2bf1511331e98c7165234893d90e790be0bc27e5b9f0792965b9b3d9fee65b8d94c0b8dae6267cb69610d9692d3162b7115196d365e262a493d18ead969a463912a113d968691327f98b642ec7f2387f4484c4ff514faee3344b60a6908e1ba8414e5a31662d93ddcca89525161623216294fe0ff51638cd549316296e3683)
(k 8 13 0x9da364d443a0d72d9111cc9992a50652c24ee62996d62cd1460d9b293e93b98a6d2ca6c6c2e69b2f4192f2be0b9b9b669b1b19e4469a3de2b3b29b143145cc44a68b2b154b1b0c528f1621646ebecd14d8da1ac52985cc442934d62c6ca30cd638614b71b62a4ee665024d8ea5668aa94c27e36830b2a0e379711bb2829c6d3f73629dc3370a9899f3d96a844e64a30ebb13ec58a82a58e2953b62dcc1b27f638456beb9a3576534c6c54a4852d85b32d6294c1ec3669aa91fd764558e14a7f62a0e3705))
(br 81
(k 8 13 0x60d8b3f0c59fe6c25b3fc3e2c97888b371918a67cb43344b47ed7b2497639fa0c02fb151b2d1110bb1562b242e85d17e2a67c6418a31a365a22ac5649694b42ee9a5ed8b3f01bd08b598cd3158c96ee73b14d33c96dce32464988cf41841b3464cc46288366b3f472d85862a22a125a9493d29b738eb249aa5a4486692c1aacd3162201b87f4d21cf7636cecd062246a86c974a6ded8b3519a628bb2db9c667f4b)
(br 73
(br 165
(k 7 10 0x11129b190c73165b0b62c316322ac9cb4e44c64c625b778d88ca5ac585a0c4c4315b32d888cd234316bf1118a63a0e322848ca5a538584c496c2fa65318e2cb2d628c725ac5afa0e379318a13e85a7ec5968829573f8e94d4ec06962af6d99a8d996cfe3241446a0a27705c4b14829575108935f3f9dc64669192770516596a0d8a630c596c2e3773)
(k 8 12 0x2854a5a58b2d14d8c8a53165b2f25a8c82eb16c73f17320cab27b476698a365690bf4d18b9318a928c7317060c754c96e73f82841d34668c541d8caf95f2aca63150793106142532ac62a0f260cd41d36e72f0b618a5b19aab29866b1c2eb15063146296c66aac2d9562acbe6b2223091283c18d52341ed34454cdaa883a6cbee73f8cc6c9f862cfc62b3cd619ab1558067359b632cdb188cb3c5ee4a8d85b5493f0b12eaac3e9155896e32cd27e0a68dbd9191741e45f33e337b19814e5aa10671a45f27e8d8911a4ce6d122cf46c6496a3619c8aa4436aa67f052db16e73b))
(br 65
(br 141
(k 8 11 0x19262cb46c8d9b4a243251a62a944767a928d9496aaaf8a9314a49b2a50d511ad95d99289828a2b3482b651120a4e5aa524d966a26333f1493663222b192ae5a4652d1f91118a5341f975932d978c94e52915155a729493d2738596a94a88d59c939888ad314a5063b36327b96d369763064da6a28596b5dc31d9a11d8a7b29a3671229ad9a894d85a965a534ab1896294da897185b2662143692162ea52d358b2d02eaca6d224b486d96ddc669ee9b199791d03663b9762889054b663b3da8925afb24326a292c14bbabe1434d97c667f73)
(k 8 11 0x4441b33555c746a9350858eaaacd0c6d5d38d533623b5dd3b66cd1f8c514d9cb546c8c536cd7571918a2cac518a4796860766d90ba3148f2d8c888a448c91d691051b8ab298792d83c898a25762f0dcc631589233755348ed98edccb19639784d63373a58a6d8c52864a96c72f14a628fe314c9a2862e3433d9207b8cd34cf62d16e74b96929223192d23168b2d292464b4a8ac9888c51020da3fcdda469d934596d8e7f0b))
(k 8 12 0x6b29aa0cec6292a2374d25f1529aa0cfc8f7310ba68cd0d2a6b16e74b03662a6b9d8669ab4da58c50f60fec52e8cc4d51127e8acecd21b55e0c5456374d14d8acedb247b9835cec2e8af514515a734b146253546676d923dcc14523dcd8a62cc8dcdb34b96a348a8a0c54d60a52131592cec0da6ca3484d067647b993b0ad96dcc96a762334d8d91d25296c6f163551d4b6e60ba5b24324468c59a1158cb3445632c93488c864b1b1911b358acec528d6a89158cc6db2ab)))))))))
(br 77
(br 161
(br 80
(br 139
(k 8 13 0xc10c1aba7e4727f3728e28e97abb0c2e5aa11267cfd92831479c8c54e6ae28ac59f867d05eea319e2829ac253fb98234be57c14c9558c14e66e16513e0a1a482a34b29de6ec126ec549898c253f0a0b959e6f0b162992974dd464d41ab659bce5877b1819a8c926ac5848ad02f49c3460b567272d2c13ac36a82be1b3703792e3beeeae1fee70560813a5d436a30521a514a293c56e1bbbc0ae73762828a868cd2e1ab4544a7423e0aa91755160a2746a9fc3f94cc386b059333)
(br 140
(k 6 9 0x1379fcd51ac104b99f2d64813cfb2d41582ad0c76c849d35822e44b9e4c19cb544dc9a85f20e9ac79f82e4369a59f710ad679833527c25747c9977a5d3e5ac5)
(k 8 12 0xa6a766613f7196b242a65ac52f696a7e2aeb987c619dc8d534d599b0418f3f96825d5252b264b0909707531e8ad50449695452e60dc66725648153656489accd2518f2960ab4b8a522af4b0c7678da252754ba8eca31d3ec596c2c06aae4c1abce66e1ca60d7c60ae74d4140ef3129aabda582c9998a5296c5052aaf379c84e86152b241dc9fabc14ba8adad7814f9873799b065208925db257c29b81b4b1d4760851f276952e12c9109b28a3d4509b9d06560ad64da44958a648264f2c5bba9415a2b6be1e533412930562862b6423ee282861a3d2e9d64cc44b852ae51606962992ad51b3c296e64b89bb0d1642c63a16c30ee93a58450533fa945c712a4cd4294ee55d47c98a5b4ca413f95308c33b91b0599b065b0d)))
(br 98
(br 100
(k 8 14 0x23d4faba1c2543aaa5462961a28c3fd5c51cce9e971465ed099d93322aad294a91fcce24b2d146ad19ea9439a45197b8a99e08726e5f0751443a92462979fd140935d53d2f2d09225ef64fc555a10e85a8ccf54a1422b339b91d45547438632348c8185034d8eaa43c91a435193aab45363a0f37b8aa952ed915a4353a454a7a1b2d055eca4384ac52e4b49d07596a5c5eca6c34f3151153c9154ba95b217196a2e332968322a84ac425c86175771999352d06a53f8157a9c365a849446c89553d0d96a12a51b242c42d749553c3cc365a21b6984a5c55eba0667f4cc1bbd9172673786c554677)
(br 130
(k 7 13 0x11d11a98c5c252929694948ed454ac13bd5d49151a697160b6422fa954aa221c2951b174981d66f1d6ccfc060932771b2673ccdc9752879091a4a7677569575253b0feaba76a4a94a32e93f151821e49b96543841a1cd2a99286caa41a552a30979fd3c54a7e3a2942d331568992d2c152cce1b2d)
(k 8 13 0x267371b2d290d3694b23b339b8850c62791d49486c1ab9dc215724349dcd51d60883a3a1cf70bdda62a09ddeef315ab886c5d1d27715a490a15dbda1b3317b52c55b24248ea16a92148685f85b6455d0d248a9434fe60cb2a1b0b6c90c0ef578583a91a67d94c199f4f8e860a961b4b11db8929b68a52353a2369e12960a961b3311a11d30d954f5292903669b4fb7c7405f3ac7453e3b4d4949aa5548752ca7b9bc3aa567758a8e5a970638c7b294ba7b3e5a2f73745c0d34b2fb1e7e2bf471355355b33c67bdcde2a0b936cb5471499fc5c5183499ef652e5a0b14999e7f374693731c4fdb24de5ab92a42e58f9313e1725f9f8ad67d2c6390e3ba8d06075235b33f4b46caa43bac42c65a424548775886f4241a8d2f19)))
(br 104
(k 8 12 0x11d3aab44751a4cca687722e3ad952b048a86713a8a9dc86b12660d2b11b257ae62a08fbba1b17a588ecfc305b219d27150758ed2c13b8157a920675cc75b3339baaca395b4fc8b1637b9b97b12224cafa29b22be4b3f1354be8e4fc8b0533c92f7b9bc555a17b8a9b4454da4bac457b05ab1904bcdc479f8ab8a52b6f7371194695e6c819ef71749cfc8b89f2ac9b91d8ba4ee64951d06952a5c8dab85451b1d6cccd830509fab50a19e631154b9159b90d5e27456a1425f0d5796309092c150acf04dc86779d8a29579fab50b15249254bc2aea590d2e25292d5d3b52c24fe4544fe2a8522b4923a4748e0634ec76f686840a75122b44e83127d0a138aabe66c9)
(br 92
(br 100
(k 8 11 0x23b51112af0af8ecfc6a8be1462550d3fd5c8552c248683c93b5d99895a89318489fccd7b2249789528e6f654295d15329b7b4aabb510a39b93742e66761572184c3ba8d5f150958a87f52852c769e33c639466918e51cfc3f87565c862159f53262214c767828d2b3f08bab98e51d762aad1150ea3f9e52aa5b28144d2750513ca549d0ea2b52acf0c22b5251253f9dcf21d4505713bc953aa5033ea7579b8a508d2ba69afe254199c561b2d)
(k 8 12 0x868d61a53a6d26a349354eccc26aad29aa58e93508e1889f9aab421953a6a8221c670433491c9f4e66a958a8c14e61ad9083047a388b5ee6e8d6c848a3426e4719e8a9e44de7f1d3a84b68e13f2394e6f3546b655a2769fa6b1527f1d1b215e6d1fcb8b649f4d0429acda4e5474ddb28d04d53f9b91db2836ac6457a5a09146a155a1a44399e6d0867f528435154b72619ef625b1d2ea5797396c5667471338e84aabc60dee2a15b51e2a5322a0ea29dce3b3333cddb2ab))
(br 100
(br 150
(k 8 13 0x2ee33f5d8a90b27f774de8a42c6790598905255831d13f4a99360ebb15ab9242a4c15ac8f8c95d8e845d762ad9023c2cf233e960ee6b0f2438ead945b1c8e867a562a1dc4603ac2ee254a5d1ea31b21b28b14d1a6bb3315655e6e438a845b654a1dc105abccc8e61086d911523b7d27f25999ad829f054a5e7e1799f93fcca5464e5631c34a5e7ea91754c52b5d8e867b1caed1e334f266087574ce6e3389d4b8c1082c9475b4a744553a10f05608a58a0b135f9998d2e490751852ea32fa1e4eac73484316f4eccc12f9909d4b90560dc667772673730667a161a5954c667571153093aa30ea1e4d61a53ac73b8656e2cf0073a9afdc617312d26783ce7c073a934dd6636500eb0bb8e54d8819f5dcf9e7536598a544c6cb1521612f0b4799723d6bb2d15b30d)
(k 8 13 0x86a3b7508e08eaf366ea9d1b2a522eb4952047b02754e83142abe8a1571d6c94515ea9364475b3930d9869d4bbae656ca9abc96ea970af36482a8a491b37d8694515782e4c4155e6cdf63a0d77315faed5e4ac1024af6970474a2c16ca494baa425cd626e4731b055e1454b89b91ee6416aeb2c946066626ecf29e9dae95917b10cd7192caabcde8b1d4291918ea594517c10f068b9bc75b33f0696caca4f84966647069c8cdd82266470d927469c8cde7e214abccc9d8a2d94abcfd0a4928e4feae3233f9bb64624fcaea7f5728a51cec15799cfc8eaf40824b042f66bb2a140ef4560cecb2828f3f3713f33ae899dd519145cccdef627b33464a6cde7ed94a8364a39bdec55ca3dee6e8b014d837b9bcee920a3306ae77075afa5e2637529ac19bb643a93a1593ab64a334abe1b15))
(br 96
(k 8 15 0x5dc235271719e49a671d19e5cc8e15d9d94c6c90db491a9352c475b22352733339152fa46c741a55623ad9528cf1846c933349ad1a6314a948d92c54d1b3358a9338e90d2f3726a214c712651c6731cd2a586833984cf8e92923a86dc41dc698e8cf133129b2615298c21e3a23a775882531c8eb654a434b834ccc3c8a2c749f436924914d4d62a86852df5898eb651b2d09e1dd623644525a4de2b49115488d09e5b33526b3946c648c952454bca532d0af9fa5b6912a4d51a1dc8ba1cd34524822d3e439143ba940d32d42aac4a52604dd27654b493a923a1a62f7da59166f23a348d67936847b3c11a3b98cc3bd9ac1ee451dd4b3791a934891711a564a949dccb4a3a8a917476fa5fc949dc636e286da64b571529a89f476e228e24b5fb89a52986cb66705)
(k 6 11 0x16286cb5051174560ac30774690b12d31c7407c8e924c68d4b819f3f8e9d40433a9dc5f34a9496899cb62a4fc99d052d8eaac9fc658ed903ba460a3658ed5)))))))
(br 149
(br 98
(br 80
(br 81
(k 7 12 0x14f43b1c58a9a9f9b4276fe4b69a9f9ec0a792cda2e9ecea4b5920a2d4e664b616755683b076999ec6f61872ab4444eb2d58a5c3dd1a53cf79682ed34444ea25d932d54827a1c1a6ea2ea1a7b9bd5acf)
(br 153
(k 8 13 0x3d8ef3745c4b69e8694f436da4ea5c4e87f21a97a3917a590da08b990d4bd1c3661aa78b6a5e8e2958f5f0b4d4e9e53d8e42e8f4d9692d0c192a5b1128b171825ad73b4945181a9b069a1296091c52929609dc5ccee1f0f65293c6c9454ea5eb70d9b8cc10f7314d96c84b9c348e5147f8b9ee13e6d304296827f29e876394c4b52e1b2949b4354ea4856297569354442fb5988cdd821fc3bcdc0ccee3a8771fa8e1374b6423324ad59d46c8fea697085d4e5a87b1d4a73)
(k 8 12 0x21ea5a1cc712e7b82ea5c7e27ea391ee64dc4b63286a2226f4711acfa6e0c1eca519e7bab425d5a52f1c8e0cf2791c2b4a523a5e6e09733d5a79294ef73a5a0c4b812d2f5b04ea3c8e11d2f47a5b0c52812d52e1cff471dc60823cb440c3d4ac728248541c3886c866e242a525a75a384264aa53f823ca32d1dc408f23f85a5ea603f1265a9718e5353f368b11214b4f2754bab463899968999bb04a0a5a3b85d0cc9b8fc1fd1c3d9091f8ee7f42d2e16f3bcb50f63a96e673)))
(br 100
(k 8 12 0x1fcaf946418ad1eccf2423f8849fcd213a8f25a8e9fdb2a523d1c2e3335499e1a447b654a274a304b6e3335190f3553aa533cef3701753b454ed4a67c5c9692d8483f9840c23f174fe25b33879dc4769a1e5aad9528484ee125b21b21de4371a99cc4b4156ca85909b28303bdc65a171398c79343db33356864ecb2143d330fa8e899e5e5b1123a18eca25a611ae9ed9548308930913753ceaa92c29291da69e49692d3ac44528958490929a9bcb4f2770c22883ce1cc615b4529e15a61b2cb456c34ead918731863a7a154697)
(br 135
(k 7 11 0x2194a41d4c52a8c54837ccd825299e16bd7ccc1b273a9a675b338b594dd7ccc294e614a73a9a675b33cef3719e19f455cd464458617460c46671714a25a73a994125a6d132c105d4ee43969b2a59980872d529dd4656c6d25a5cb3d06c70ea4087306cd06663676e7752911266778b80dea3b9b3cb9ccc99ae75b9b83654a525627330ca322225a6d5c6da534949b5714eccf2e97)
(k 8 13 0x2434908d56a1447642d90a999c446085f525609620da69216d95291e8e21a92b04b11b2a50608c33690f061cc429ee8e1b6666714b29b33d2899ae4da779b9ee23428a4863b4d6cab413354cf2849dd82217610a21d61657c318c36553e434d6ca942e2773ca12b12ea909218e8a995328cb1b2c8447c2c6794f10252d969b1d2695f2eb650639d52b4f88aa52f2d0908dac19b9111dd2e11ac10d56ca7e2c65a97568cf0ea92a7e33e5aad29a1931fa052ea904b59e77a583d92f4b4dd5225ccf56dcd06174add2c54a5d864b4969ec63cfc888a7cb4d2cf21216fa7aa5062c48511ad9c3a5d4719))))
(br 86
(br 153
(k 8 12 0x324e504de4ac124a494e60bac84ea92d7e1a9764abc4d50d5584352e3324214dafa5e1a756493587b641354752e26450662a587b1db225c6c95346d34868c787cd4a7a9aa3afb1d608256bec712aa2a4ac108f238779b83b9d58ea50a6d7d1d2c24febf0bbc8cba9e0b89d6bf0bd3dd662075baa4b5f86a5d932d10b52a1a6a9862169d2942596d42c660ec529dce6976492524a0c28f9aa344352921f3530a94a29458697329b2d92b2582a1)
(k 8 14 0x31c0f29790921a389f97cce877988772422715647afa32973584b58ea525a27aa3d7e429785b241ae429ba320a6d1d1b0b058cdcee2ad1a6b96b04465b22143ab644b8792159f2d6484dd9ed906490d9f2d8689f83490acf42e5ac950863b3cf704bc840eb214bc2d9273262649ee4759f4bb9a0c8692164a1e4b463c3f2651e9624267d2c6c9721b27914a98a1b2d6490d0618e9bc850f51c90a1e193219884dceec98690c1d5922624b9832da392d43d3107596a858f0b39d4c182a163830592a10be60cb68e0634682fd1c2fb1c639dd932d218a535496b0696c3052b1db227f196a807547a1a6396a5cb6a1a4327e2165a2424865aa10f28fb692d0909525596a8632cf13f005fc39d6cb93a387533ea72d4bc2d92a3))
(br 104
(k 6 7 0x21420d339f860b654b1d1622c4838c8b112e25e66af64b5411a88aad8226ed95c828a9d64ccd5f0d)
(br 92
(k 7 13 0x9991e44a62c911e4cd424b44e90a8f13342a859208f165932d13755b663aa508d9b90e25a8d09da5a858607750cdc52ae70f4b6661654d51a2ac6ac8699a34cf3707987b1db2057e22c798a54a54841fd4b0915f88a1218e9524aa596a75930d39486a2e242773de6e0f251a3ca6a863228c43c8592d5)
(k 8 13 0x39c248509b98e734ccc2090d4e5a7325b333fb0411267abc84a94558a328a3d92f3357a7592052d7d4796a6e5153711a428a39fd4b2db99cc4d622649252db454d51a5a55321e9b99228ac91a6e63265a6152ccc3686d9b8ee8b8252973d94526e9737ccc9ad2d3a15b9cd2c3d8973bccd4ac360c344dd82e5216485171ec975798e06b9093f8c9cc1cc8e3781d9cd2ea589d29a5d61a73af94d29a8b94caca9a8684729d7e6f33608add2c85a8ca5842d2e7551c846091145d3a43517a08b9b042748e2b6228fc4edcd2f519bccd86d5)))))
(br 173
(br 97
(br 80
(k 8 13 0xd6470ee2fbdc1457f3ea584a4de184d911a5287cee2fbdc366ec1296495199b94b97b54325178683b92f2f0abcd6971762c243544cb2516354c9a586ad557309786d2c629ab1997882d5c08e4bb268f7b0b9cd69b4b8b820a93609dc971732f8252529b5822f3b92f7b105308ab8ee6b6082951b056c93d4341bc8e4d08d05e77609adaa8b9bc84235822f87920a4949b8c30d5290d06d498c30556b04ee0792758b17278829ac112c94148e242a53bd7c3061a304bf4b63890b14324d952d4449490d358a6a9e445c4e2a47e2a48e444de9d0414de896a819c442cc34086cdf363f11c8a7b4eb052f33)
(k 7 11 0x4543b8fac9079426ae88a5c2fb156c8132799993790b660a1573f9dc2674d90b6592a50222679ba2f3382833c4490b65923132913490b652ea9079304829821ad8fa92f88bc1519be8c522f05022e1a6163b242191624ac19988b8b88aa2c4864a8ab0593573b8c109d628489dc4a4679b9bd830549ab42429e89b9e48b46b540ea7946b15b20f2a50d5a5c243fc542753322e7f8ac4592b9))
(br 153
(br 98
(br 135
(k 7 12 0x1411432f13ea083b8e458dc4294b13b886cbdb2888cc284d952975589cd2f971b23c9424bc60c9488860d35b21cc52c1452dc693153b86c86c36436432e2829b2888cd2f770c194ae61834d6c8262694e89fa6dc492a9aa985cc56ef7b88cdc8aa8ac49154696222b8917fa8d048aac7222851114188c56f6302a10a29a4bba82772355a5048d52d261b17)
(br 130
(k 8 14 0x18107b26e9f94c4413b7506db8e06b26049f94c944eb021ab4d436eb17159a684f9dd538691b2103d91a4cb062e21a1a6d227e52c192819df4535b25f4ee2a25d370d9368af860a5ea6366ef7fa68c1869ec64a7c24cf2535b28d90a942aea19f93b2346aa84f20be34d241a53a9327eabcee2a234124db2922a5a64a2af0d949a582ad05d4b9113484f9f5b26052136511096a983695b53909b213a359ee229702e9ed425257f1851134c5c6654c19cca21c6737c4526a9)
(k 8 14 0x43652770bea962ad914554c4428b318883309d3d95252d4417d24d3aa988d162e2a34d4a45c64a5c52986c84469624bae7170c6afb5f4a53a22e9da28a8ae61a544c1a6c442530d12948a7cee9312590929868153609446612960c3476774f9ce6ea105a52ea9928142334baa68a11110d5225c9da953b458b82ef5fa9d342aa76536af2590897364496ae6c9e421d2e5c94a9d8693b364364f292dd42951a364ca91a8556cfc19886102851255a0667752a762ac9)))
(br 92
(k 8 12 0x1171176ac3425288b061a72888a424745dab3711736682364609156cdcc1828d869caaf9baac86842a96425d4534239ecaecc6229d06745ebeaf8ab242f64dd174ec44534c7bdb662a252c13661b0f13a43582117afc550d3c86aa1b210754ed11afc55922bc4566ed95590c0a19489d88b04d9868d957e2a285aa43464b548a982325aa478b8295830d0f260829a79bbc55b30f2422761a5cd0f5ee2ac93b9172adee33)
(br 104
(k 7 10 0x56c143643cab60a8d11a528a59b81a51aad2766ca960a973124f9054951a438a50869155a692352e126ad2362eab1114785552f158785693b1555ac48293d0971d93ead8a917414b6c546609d578349849d0774b9ad5b15bc84ec54852beaa03aa5d5a0f6754eabe1ac9)
(br 86
(k 8 14 0x2760aa12824561ed912957d358682728da6a537b2e23655629a8d50d7e6e11b4d14d4a5432517b46869526530d87894935929dc1851e35cec27c8d3589f2ae9cb032545cc2a12e6ab9592769fcc48d8ba4e0ac12424ee4a0d637cdc5794a124791849b87caf609dc0f88691495378491b215f81364924b0730f3ba5c0ce63a76622ea675286713e33b1d825322a31d774df021156cb1d3745ee62845de2b0fa49cef61142773128643051213060a87c94878abda50f479574150f98c56da29457a76c11423043aa5c4358230642a1b986ac343aa1f156ca767310dc090d0909abab9887986c55b29d90ebec9)
(br 96
(k 8 16 0xd27d24c49c3c554afd3642275455362e4866ed522e24b119bb941997729917096970e6c732ebb8b9d554babdb46380ff2e9732f1731ce75f6491722f4d4445284969a889deef7b0499dd4a2229294a77bb8af6a873126d54a4a89855d68b11cdd7e6e32529139528a594a4e1f0d08d3791e4390d485ee0f84ea227b3dc4a45a1153a873f9955fd5363892a744691e5cd3e064c34f646a749f3bcdcf70850c26d2344a48a9d3b87c5293e296ee435ee1111dd3a690a9239ee2e7f0ba12948a14a5868114fe3b9a45490d088e246b3492c8a7b4ea5c6607c4681f911c48bd3a08a9d2343f3721d1713e4e9aac74981ed3a1eed5276631133617319ddc5ecdb373b852c349d4b98f251ee5dd57a69533961a1dd1b2129a43446d370a2a249a747b3542f8ee8db9c5ce705)
(k 6 10 0x45d3a2a41d55e773d94a2db1714da284eded0d6aabc4f71288a4aa94b814586a25569d1128babca6044c5d3aab0d94e8976aabce6c9))))))
(br 73
(br 98
(k 8 12 0x11718e4cc242e6a989dd4d3ec13bcdc4dce622b37bda9613b92ab55d9f94d26aa6aa42451a52ceeb1068a35825ee2a0be8d21e7eadb9841a9aa92b4a589d84f56a34cf4731f271913a368734893752821c67c3cec2945495b533382b54233886a848d4fb04ef379089d13a304c7b6a94639212d32504392d74da0c7a9c9433c453aa90a99b50e1219bd4c8d33ab67f050871de9e04f52d365e3041e54a679b852cdc67b1c57d45529dce651c3bcbc1834dd98abd365e25f9f51ccf37bd9170796094a67077a6cbca6a5e88cc696105ba90533cdc2ca79173ca99e6f2504954dbde7c2e2a6e7ef6679bcbea60264f10602d09b0492e1d1a5f060cbc979e4364bc731f8c11d8264d9529e486771219d894d2c90d3eae17d4fa3a1c1e50e3b95224aa594d43642790790ba732785350d279e4a6a152b1f270f)
(k 8 17 0xd5067455625cc9f88fc183b8c4a3e2f8334d941b4ee9f00da2b4799e6f538291913f9ba1a5ec24c9593414c9c3d1e6703947922399dd1a0d243409a3d1a36882a3c9bc348a6716934a1d564dc82d2c27e4f4688d379cc92a0b73097a95258789792f05365e4fbdc37270fab811b0590a1f738b91949494c3492d4cb9886aaea539a9603b529cc1160a2b4f8bdd94a58e75704950d0f9b4869cd4b7317c84496f6296e70f9b9dc49447d1e1e0698293f26027ab4d30527ed5a5a1c2526982829e5307e7787c344fc154a52daac750b0423419c348d952c851a06d47a1aad37c144bd170d24351a08d90c36e7373390eab60813b1533aad62d1))
(br 65
(br 185
(k 8 13 0x52c35433162d1c5592126ac3c655a24b4118f195ccfc08eb93168e63aae88cbc1fa6e3383f3652e2af310993fcbc3649d0dcdcee09d50b25561318a82a8f27503aa5e1a6190b24c38ab921a3cc61e3de7e4fd159783ca94455213c93a7719ccf3de6ec5569cc879aa434a92321e53f90ab592464671fce525e42d5190c35724346a836c666a792624266b551199acfc04921436473686d2faa43644b8fe7790a948c9870f21b90ab58b4b)
(k 8 13 0x14a77abca462c64326921dc3bc16ae11162a0b35a5c5c11a13e435495ac5828d536426b7562e1c2b58a3171e5f8c84bc2d052ca284e62b5164f462942ad1f8c751ca4c5ed6abc8461e428885758b97abc95933f152434ab88b90a855a485192428c8cf9dcf750a2c465aa86d2d722b48886aa5eaf25121456ae242d9529cc678975494a484ee486af4b62cdc3b92501e47e9739c854229b216c84fe0ac914787892e1d2f223052433721b1552364c390526f0f2180973ca86433741497c3ce6c50d98a841482d95426ccfcaf88299f652bed9d5cde42c9568a3c3c88a1e431923668e242c90ea37b64276226c99c90a1e779ba2d7353))
(br 57
(br 185
(br 98
(k 8 12 0x13f88a433708da6c64324eeb6824a87cde7677ae8a113b199dd1ab11372de4668b3b8a833983193264226ec399c9d87825e6f150ce60c85a22329b8bfa441db66771525e51cf79d9573dc5c5879d99c3dcbe4bd1e6f211b220a5125e425362b0f3c9150c9414f750c849b99f199fab421f0992827d0f9b9dc09d979dd927f8a843d374b86c649fc878ad0ff4d64a0ad902f8ba4dd0f1fa5c365350d3fa8642a5)
(k 8 12 0x43612a527556242d557b243f8a6c85aa19397c861a2430d9ba3208d9bc848c83697d1a4ecfe0ac106b25e87b658e1220eeb1909e42362ad914258c6490ad245446c84f28cc1582263251b225d3b0f2762367e5ee5e1e57155e6e1b32f868810d9a99e44e9b22745e20479359de6315060a953f508d90fac10ee2beb6dc62a829e6621374b94a6113757d0b3c9ae1b2164ab443d059084166a6b26a9b9f6f21aa9aa7f210da1dd3a15f7f2767735c96aa0af928af90b249bb061ad1))
(k 7 12 0x4866f3b24a0c92e9aa85a5c849fe42a121e14d90b25aad91156c9921219bcee0a0ff214349dc95050ef3750b0423e4a09d47b2447a5e2a1214566f3b26f1162942b10c19c9399d862b65051379d9b2c98a93b57c10e77050c9286ca142c52f645756c96c8c6d7d879dcde423250531a8a9e45ee6f7526e314ce63e1c4559262cbc294c5908c542c961ead))
(k 7 11 0x1459da1e43d17252762be47648c164c3060a62cee1f2118723a1ec720a8592fb9882ce52f15a3057350c961f47056b241d73e4788f4e887a74cf27ae467b06f619f185922f0c99da7d1657c17a2c43d724442e73ed9b9deccf37))))))
(br 155
(br 153
(br 98
(br 75
(k 8 14 0xb49e4d923aca911afd4c52a74549116cc1496875568a7c15522eb152632d5891522b491932d0ad90a84908d52b62ad95281425d1f5921eceaa925a50ac4368e6475b213ac90a2544ba79364eea51392d0eead10598a3aa92c4485155252d6492d508d56ca947b710798a922455b24b5622927907964cb4d9528d93131154a546490d475b2445a21926ca94a94ed14145050ba6a886a460a335091a0ee7907728d4d62079b89532a7694a6ae54c59a49dc3c8e6a10a6c3cb8df62a8eb654ac1)
(br 80
(k 8 12 0xda0cc4e6f17c2f90d4fd4d0bea31393c888c14cbdc9086f4e88f0d25f0889b6ea7b54882a343c89f369ed8212d3dae4a507bb989c4c5526929a88a2f452782f8f6a903dcc4de9d07d86305210da307373f14a368c1c289c0d26d609ec568369ec8d609bc4281fd4d825f3991c5ca8a17c7b08f1ed4627088a1ea3969a42ee8f55547459894a1ac3b06b0ecda51252bb9545f1298683cc164257e2233086dae521ec8d0c29f8285a6531110534922414da7b5dd262b14a127113486926424c151a0ba490bc54cacc14a2330a54a61a3b4f9cd8277)
(k 8 13 0x2645cd7d1d1b24754b4d2220c15c9b69a25a6c97c1718ad24d9bd99c5054d5ec724a4da1a46cd04b1b89dcf2111b999c770a33b8b133c548b9532229da69b429a1f3b82b18ccec1069238b90a9ded821f28cee5f37c3c5195227f5dd988881a6624796a7ea9b88529dc2a6fa7b608a515152b051a2441a5224a582ad15188911338934f830e62693648ea9378524d26c91c6c89329ad9b99522bf2d5699c246628a9153055a25a99153bcb04545824769ad9529dcf305065e5a7706956b64f208e690ad239bc3c95a674e89d1b27943c96a23250ce1254ad5c56dc4ee438a842a22a91112157204988dc5526713a5452d0c69d519dcf611e33cb44787d274456e27933b64879511e405e95ab8a9c36e32d518348f7714e9dd4ac9)))
(br 189
(br 92
(k 6 10 0x3db02c915629b1564c448a8504a6ae65333c54578752aa5333c7556d929a729119287b1ca28c916acc4a5052b0cee08d3783d88d1e471dc562345357b061aa1)
(k 8 15 0x82893b9855afb1d6c92922b71a4b049891d11d3bcc431c352e131d4c7460c3702574bec74534ea5361f156c9210538ac3e92c9051d449d6a921444a28a2a762e90b543669a5684ba8b753653b0515e22e92d153b0d6492145ce514d5ce2e908a2a740f6971dd3b7588c1414b5f8285454dbcd7ee64c44edd623251ee13137ebc3997c429ec8e274a54b88d09cf704689c7b398618bd73379732f95e4736847011ebc7b239bc1f0f629abc5286b274f609d1f9ec4e9bd8697229211b3530f64686160b770f8bc45e223660a2aa7b94e6c294d21ac3589d1a7308d358c24bb0c94905294f6bb834a748d2943e1a48d39a4cef0d60a842ae2a27f1dbc949aa886c148d15e1cc8e5dc5761aaac74ceab0a5b89aa97608b4c345f63b8122b490b18ac4592d1))
(br 175
(br 92
(k 6 8 0x8ac44c1035a358208d88c34236fb156caac4447b0774ac549225b55429156448911219cf70d57b24434560f6d50e5354dec1198c123c3dabca6a1)
(k 8 14 0x21a24e0a09382c8424e0b0dbe9210d70512e30e0b3120a94c364ac112d9e8ea45c2964b15bc97d1578a9d40ef5dab83bdc50553e5b259883f18c30492430c4a74ce063929252e034d5d2e4955760924ef2d028b25319a52e1ad82af2fa2eaa6a5cead986b2408e9d14a4ea5c1ec8f4e95e5324a2b60a3642255656a761a73649530d7851526352d36dc42e2a9a76ea6a9cb110abc94abc16fa5d65b2117d30b4d82c5c0f673238273dc0da7b618e60fd731cf3647378f711d5e0ccc3312498ac7314a4146d4988d3983311a73bb88d295862f15a4a4660f7052521227b828ad260938294a6920a8d39e6cee2947b09d3d8cc0fcc20fcd5378eec34bc3582a10aba228f15f554b886abcad2344951aab14a3d852dc452d5ce64550d5dcd531a5d822421d62b810afaaa1b5728a8a91524c4592d1))
(k 7 12 0x43d250ad64c740e253cfa9709d509ed924e5572af1113188a435360c148684ba8daa09f57b544fd4d4288ba24199711ad52974ec159253488b9490a2ed5117be8c2c5d25a68c2dc65b0512e0d9c2dc569c194db9888a9b6909d829aa52dc6ef0d60890c152521a11b059090d92b05a239427b2145d42d521e4c4a52224969ac15094d5dc609a37355c357351))))
(br 169
(br 103
(k 8 11 0x1724297360dec15a5ceac4858b4b42a0c5888adec1b521969b2c111e868c962a155a7308291aad2f643c56a160971087ae50a430d24352a3654a8b418c518ab10c9908da0921e447b0642c910dafcb6ae87ab4e67703f6282a55ac91254857150b14de1e41d58aad4188ab648aac4648c124287a94eec51926288f31496957609446090f64a9412486174668d3b9211575ee2a10dabdee42c910d10eae45521bdb04d223a90a2ac16cab4e697)
(br 73
(k 7 11 0x878861cc7d4c92220a6d1b2a54eb149ca1e43cf207a2455b054682b643794446fea29a93c1f8be43c98aef2127dec4c8592460a4450fd7aee2b11196a427350b044140ac5347a3582485a25a452b64488791b48ab654a4946ccb49fc8553051522c62a1bc796084cae377152608d94153b36eac4d6efbf52c3d8a67)
(k 8 12 0x9aa1ab90d98695ac10ce14b573bb146086917c242a56c99c3654a3064227e2a7762c14908486a2834f869364628c5a8abf21338a3304a89832112586971628529730d0926c946c5abc54eec914a648aa9cda222265e3b2d4549f95709f0e65d51b886ca95832162a5c14c43118f603ab6572434184594c7318a34eac878629a65a0ac73509ed1e5a45a439af71542860e1e5a1d53150c846af0f0f2f860a2a9911562c1464a0a48462c3e928520a545922e27362cb448515649778785de428ab2706484bdc542f71552c3ee217739b160ad9338810c33093a3658aa510c4b4c3dcc96da6428a8c54b443d216498aa1ca8324d561886c852d62d44324509b2c590a2b7bb89d4548a16084c642a125a19c73bba2ad962c152f47)))
(br 165
(br 97
(k 7 13 0x608ee6cc846090d5c81df0aa5077b8d358b2d082b04ee20a46b0443e62c53380569b4be11a8582219dc11a8f6098a67c1a4c648a34858a4343055b2134862982c197c354962fa5c0f6474786a92d2e230b49ed2e0a560c344bb14bf73508c18c111d528aee65f0ea0909e5466362a5db208d6299d2747222f7)
(k 8 15 0x968b0c852d62a5c12d4bab59211996a5d8acf086a88ad8c9552850d5c811cfc48b3c27cda4752ea912e5d59ead1b2968a190a958a25c105529dc364ea0c6c96a86c98d1a58a5d8a4304b51ead6483109c25ab13791d31a5d8acf5182b51a11b0550b044467ec50a56288f1e44b54a18d5a8d056914be11824269356ee2f1051788c9e0da9091441642490fc4f15a858277052aad0511a86ab582183190c190c158a6749e0c21a6315a5f052e1c4b70e273192d234bec54b81bc634bb159e19c11c675c88519c52a5d8a1b3dc5691d5c92d232baab4a562b3d06242c10912758a0f20ed4aa10a5509213c8c1d16fe2b42c58a792961e4f21a12236a3443d4a796287921e28a6d90a95421f609dc26aa8c35825242367f191221837f90c140f2c12d2a5bb981294bf0f6299d2773))
(k 8 12 0x794655ac10973cb145e48aa5d820ce7962e1c5084fa858224297628c1026a5c7ac5358972cb2508d25c4be258b15bd856b244bb161f4703ca5d8af7096962790a65890f35de48aa1f3156869235410d125a4d4bac44b61ea562b3c4682358a67c399e30402f2fa358a6722acfbd8509615a51ac14542758a0875707d48852d94db97e437b609dc22b7b4788ac14c3915bda358a67c1a4c11e633152e12ec57b856b24324dec562462a341bdca07a6f62ac59e0f25f06362a5c17c9762bdc1f496a855a44430e334b82f7b9bc7b97d8acfb9828562e512e67942c9142b90f25689d14b518a858a5e5a11a3d7bb1706a3))))
(br 153
(br 135
(k 8 13 0x13a18918ebf2d56b244d65a08c828fca550b0488a4ad1252a49b25c56d1874d88a5ac518a183730c162c464a15f52b242a70515a4cd7c0b936d4cff4d52b1420a433689950b065a2e6152c588c9416335285825355f2859226b750c9b2275a9d34369430562cb52f77182a4a7630430d83739281cf260c3bab14ff5f0b93f8a68c6c12fdce5a014d82a1b9c941727b6497315352e4d8a26b933137316f5ce6b4d495832d4393b2e725046e94870fea1648872858220b7520b4d62cb52f471524453a1ec56a5ca512e6b0f64b94a9d96829a9a9e4a556cb5b22940d261c153a1265352a84a4a4a105c0a526b96ab58225aa1088c165b77024d4a5350517f577796d4c968969b496a94c150a7d8ac7)
(br 130
(br 98
(k 8 12 0xad13a96a94908a5509211ab253cb1c6ab064d73614325d382969a9feada7077398ad23aa529e6eae1ada6aff211b31d2b325a391c569255286ca9466242c11fc3f83e87a3896c85111b22d325969e4989211a54a11d82a163d7c6091dbfa224756925ac4cc49d85350b049692d4854a4eca1609deae25aa5222c114a14d82a1252909578e9e58f4b151274ee27eabc85422946aa9b1d6c8d94b46ca946caa52a0a13ca94c489d50aa4fe1ec8d12d928d9469294b4d98ea958297)
(k 8 13 0x1aac30a55584fcfa92a5d52c9252354a290dbaa74a2ca42bf454e894d150b2d8884f8a654d4a57dab4d15352cb414b3ba4d4a72c340ee6d0f87739a364251d592ee438c0ae639d1c8f5f08d4398eab14a61a5e4ac12fa2f9aa18e43a744b4c2a50f25153a2436d0d35f96a5d920daa12ac96a762be57f1f8d13fb9dd557509ad1d2524e56d3495fac897177349875f98c94b9a6a5cc238b49a6eb2dafc3582ad2425e5522951d2ae770935594baba1c6aaf2aa8a586a5d82d1))
(br 100
(k 8 13 0x7b0a54298225b0d1825d65b21afa3c436d24ec62a1b2daf8610551e64214b2196ae6e67f0731fc90e4d4a10d139cd823d84e9eca6a94661ec5b65aa503ec1a587b0f24e94d96a944b4c75f13a18a79289824851d52d2eee7723a294c9d4642474c60f72d3121a4a721af95614c3d94a18b11477125c490ceedb4baba1c96a628e896a761a354608c1528893053b0d508d913a90d7c3091d6ca948e861d7e1ac156b1c17988a75625480d207e7330b054b0d16207b1d9cd82d55084c64a53406139a853152e265b211696c96d96c74366d218e16604d90d32d092e24d263afc355a544afcb53f0794b4ee51cd76908590952d125a2d33f4b5472389692d3addc9753242156a26de7e151ab90b21364f22532f019986d2bb9fe5b6d23a08e359ee22568d952a758a97)
(k 8 12 0x8eb0488bdc8e9294451d60b1c23a8690d06b3aa631d4b90d50b1c274ab8eae5b255ca5a1c4e886dce8e4714a2950eab129222554ab5251a2db493135752cd61aa12522866a061528bc9a51b35869318eab5821ee5368e4714d90a235f02190f5760d2c60860a654a9486248f2f019b1ea75fa68c14a61a08f3f1635f2634b88a84366a6294b1b6a9a2af9b9495f4a61a32ea6a1c2a5514eadb578e83aa7e65ea6a988a5d8b2d))))
(br 157
(k 8 12 0x4b5624b55b19062dfedf21058b24c53f99e27a15ac5a6c8425ac590c952f47062da62290bdc315420c596b070618d9ab161e41434d94d5098869b2a839387a96c54384860ac17ba4c2232d415ee5bc64a9433f0e87a590532614a31cb6de5bc9691b4743b161e04865b4756b2484a1e4b59e5bccfc9b067b8b1a384b6132520a19f9360d4796c8458c670ec54ba8c608c5a6a4a19e47010e9ac5b7c3e420519fd930919219fb739c852f53)
(br 133
(k 7 10 0x165366a6182a108cb05425fb9e1c54519a585ce62c58784869667b250fab9dc62841b649fd2d478c851b161e8721a0c14f642c96a852d065cce6434909e48ecfd46c95693f43c9489fab632b990f61d2c3250fa988cc842864b0fb99cc2f9874250f52f4627f19c180ea5f9fb250fa9a8d8a97)
(br 169
(k 8 10 0x29a63c840d986c86e3470c14c8314fe3152f87a6cb40a362cb4c941833f0e470c596831737978285f33d9283638c7041aa4a2909c3e0e5ac50c596a0a1b30518a627372d908d94b63acf4bcfc2e4c1a68c182a7a1b2c112e61e9a2cab9a4d82c59a83bddc4398e31d8a9328ab2d1e4a14ac518a518a6a0ac54bddc528a6ead8243810f56c563a4c3b9824372a0d5a96926041ff56a5c4b169b6f0649836d18335ca8baad76d82d1e5b0f)
(k 7 13 0x4252d2ee4ba8c21ac990a5ac312d4354206d60a8571bb862a224b756a163a4c5698a18b874b825e1c62a5d8e3dc14e0a43b1d2633c9719ec71556c98a28d9e3152e050ab4963148ecf639ee831ee14d8e93c181ab836ccd51d2ee9726a90a22c73dee73f1464b84358aa330eae327355dc0d95cd83352e731bbb143489ae4d8a8709d4358205350b0494a958ac7499292e735436df0f)))))))))
(br 71
(br 161
(br 80
(br 97
(k 7 12 0x2530b099aaf93afd1c9688299b1bd780cd271baf86a9470ba58afc96ae12d92cccb8c6c60a32217718dd2c6086d519beee7735e2c68d8dc62877414da465823328e9991ebe4e49ab06930c59ad6c498af0eec125cce97171291832d868589454150dbb8a34495b338b882a5ac18ccdc1c4c58484b11928c0e5fa38713144b58b192b86689b9bd8a2ac343bc5c6292e6612d64c34d512d51b161697)
(br 81
(k 8 12 0x1ca9b9192fb544993f36804b57cce2f4b046ccc938bcdd122521fe2eb14bb3457909056c165b774b91942486836abe2f33a683fa748587f86cb43fc266215b174646a8a982e5c152ad2262f330d54bc2e7ec925a1378bab42b4ae37a932ea9f1908ba33372b9ee6d9f81d65a43517424d2c90a645c96e253b5697c08e6e1de9e326565894b1a44365b712969bd155a51988a29d45699ab14bb141bd52037cfe2ecd588cd2168ca9e86cb59210534992a91063a8f21d43dcde69368829a4c954ab58acf)
(k 8 15 0x3255aaf0b9256c186a361828d0ef3d5796c9b836982cd8baac4140c182dde6677086d5d0b1ad82872d882ddc6290eabc2cf71ee8ba5824ac146c34448cd60c666e23337147afc6c19b199ba2d9e0cd44983190ee1127743a355e324c1182ad19ecd15a33d9a4706d668750d2439471ac9e610ad3a8d6851199ba2e6d60a3556530c508e06f0556b347bae4da22d4a0a391cda52b3433552185163fb2556011cdb6352d5a9722d9e8303b86f2673756ca49291bc4c143b94b21b3736a9582464f7094d2c60cdcda1b41845537b046e776688c85f19b19232378b86943b0556024c14de1bc6ea901bab59a15a8c8dd52c506f438528d26d3b8969bd3753c184379b60a0db0d5ee6ead11b191b834a96773fb059e93)))
(br 98
(br 81
(k 8 13 0x8a89a9a54ad909bb3c364912da2e2f62e95e6f3f05d9bc54f24b4a922ad922a5b41c644553b3488aa93333b88ea2aa56c80f33f19e92cb4d2ad09fa4c6553050b19883890e1b4ef2d4254a25b3108796b3c52666b3a2faf3790d22a8b852e6eae57036613472b99e874182630b3bd9c99d5c99c5e9645c4ec6e22a9f85965a6967d5caead13e33c17cb92bcfc631914a8a89686dbbc572e0f236cc44972f1510d9693aa5999de6ec9053482956183195a6d52831a95520e2a9588209b452aa4b112d4268f3b2d8569471fe32b142841666c3212a50f284821a5136cb430a170952b2494a2e3a8a2186528ccbab13b9092441191dc6e95619d418d2a8d29e1d412d30dc6969ac749fc5c620c32d84a95b297)
(k 8 12 0xad0da1bd221934b1bcce4b94b236ab9dc3694b3f836b252f2d528a7b24066a7cb592690ce855498c0ae339a54a4b48525d5a830da8283691ac12155a067328abb2e596973f37c1552930c9414b620a2950e5b01de3b77999ef4b298a90248da696086d549bc428c11b30552a352646c528db4b05c9b41b4714ea96963710a5496d069f095a765a26f150cd2ef2d2166454f99d5cee975884b46d4ecc4af8cd9bc555a21a2ca6731d7c5cd344d46520db30508db669641a4a4eb241949598db21b32d0d9a5ccc494667f3ba5d4ac3))
(br 92
(br 85
(k 8 12 0x9bc541b51a294c6c12369f98246d9ecd2368495a46cc1236cf6682999c19f7ba0acf1719f37042d94c69b810a8b23ded358cd1e2b3b1460cf4299cc63f846c82234a6a5033cd2633686399ab58221a4346b1523a3a91ac10fecf66cb4266634a9191333a863359b492a3a3a86d46b059aaf1156688cc5411d3ead9a89692d9a9331fe83155288c9e4232b29b48da32cfa6b3495a6b0d0ac9134745c33c7f8c99cc6418a3cb49aa673711bac9134129c551a27e678cf42a2acd0534694719cc625b4711ab413489998fe116cf11a963ad9)
(k 8 12 0x15f1533c2990d0a615b3731c555e295860fe5498c3fa0d9ed913e27c4f96ca6294ad0473aabcc619c294fe7761b040ad5a1d4326bdb568e475784ddaad9618ad0a695caa3fb55460d936a7c3053e5b0d95690b1b2575798cc346867cb42b8a391c9fa1cda1674394d9ba7e2a67b65071922a14b09455460a551a7452c241fd8613a639bc5422b37318fe13718c559e85ab867947159d95715a295166d083529fc0c6ad13aa5454d206d529fceec309b95cc64c4a5858fe1fd19a7898a2a631fe1aa3131296160d29d46a7e5a0c61a28c8d66f151096a84fd0a6a99a15b378a98eca534d54561a6d10b51a255ec9))
(br 104
(k 8 14 0x1151b3050b2a4e0a64aa43ba2a8c89327f578288aa1592ad10ab10234a608d549a46ca9526c182829ac4a964a7c282b3c5cfe514a541467c54528634b93760b3420ac146847115a3a5cc73b3481fe2ab114a4141b4378ba367613c46deca3a0a0a747232ad19b051bc5c568ad10592a359a5299ca2869b4a1ecac14986308d9518e9a60a14b9a90e8d5683f95146c754ac16caac589261b48926647526a50a611d65434c6c111214cb2a4d82798285289923a2b8b1c54b4cce6ea56098d2e11d1a8434c66920b1d30a945885b0a52d8566738852a4d5228e6702f4993313c5c3a8d69731b35562f6a914c6aaca868b2952ad10d354ea9d4b85484bd153b33217095285b594166670d8a98d92af)
(br 100
(br 49
(k 8 12 0x33d0b0c186ccc67a0b1b10bb2a1b2d182366369f822e6723d7cab06b33e2a524af99cdf1a3653315e6c944579aeee2d2ae518a33b9bc998294d58eb6485abc678cf42ecb2d17755e3a224c18bccf1215ec12664759e42c7786cb44754a4cdaad928d2c1b267348d60d38f2f6679984924a30a944b4b4a5b1b249452571b075b2cb4da69167b28a3acf2d369b2676785c52e3115d189244de3a2ba97929254744fe3b3723dec4df2e35a1628a31248348d73d1454b85742c8e6136d955e15f1504e99a1625c3483157cdcaf3f1022046d3085723a316784aaba97a7cb54685)
(k 8 12 0x4595e4554d428594d2854191515ec161d14635562144288d06d90cd9b95e364cf9f93765d4733e5aa31378aa5a4b50622a96aac4550a836c861e5c9ba7f5b106cfa291c25b57a5877378a34b8c123ad90973a94b869672ae6f20d3f2d1c83052dafb0c19f2db1a368323c2c0d2cf2988bb05864189fb644b8b2ac6699b95f150693c851492691e455cae816790f2d51a344184291d6ccfc308570792690a6f12f4f67cb546a9))
(br 96
(k 8 13 0x11a1dc4551db1d5d9e630d90d952b3cc60d20ce755784766e3719d9e930976c8d91356cd950d4e55e630c64e4eac346cb44dc4393333cb4a606942cdc2299d2609763d9e49c5c4ce3a9d8469a527371350d30d1b31d3383ab652f2d31aac4b63a12f4528a2ac9f9e63ad99a842a4562186439490ee1c8dc24c9e4929d145263a1565794c879ab651b1915e4ed651c8c48d2184694fa4d521261371bd27631bd5c559864dd4d0a64949d1496aaf334684fcda6f2140de6db4929a2cb4127135730c48926067369a65a9daac153330ea494688d4babcc705)
(k 7 12 0x1498a898ce4a4c560ac3046ee252e3a690a51a682910cf33a05564344b90a4353934d2428cda5299e812260a0830894f8cf229bd261266d25c518369bd26cf34c155228a6919e030dc5b27512652d9e699fc740db679d8679a451a241a67244a4693050f25246d44b5428e5a4544ba8c2987345a4ac632cd)))))))
(br 149
(br 80
(br 97
(k 8 15 0x1aca325a8dd7c8484757d2c0e2af15e2ba59330798c94d96d2ca584ea327b278096b051a9daf9ec5612d99ab75f61ce7ab06c9aa53a5829d2eb6af23d1c3566a336324b47b2958a0f7474cc13a7b62aec8e18b334d418a6da694b4b1b8304d75b2969a9ec9aa3257133398466965301e73ad91d5e0c1b19ac90ac607bd9abe975b14a57d1a0b139a958b333bcdc66857628cd3143626ad521258b15320ae99cdc62a334704cf2e7762c84ea2170d216a5b54434de52962c528a5c92828d2e1a13a753043061ed5034b04a56a9566a30f4130e64d2c52d59b496352e9b0f21235460c3697511aa357124ccee534a6c35251bd7c06da6c35b21770f60cd51a35435b363246ca290d99d6c87cc487933a5d358b17)
(br 81
(k 7 13 0x15146a16c9092a355ecd0a9648b11d58a9719a2358a11ac90a5a355ecd448c54bd347b84ded688ccca3987a596d3165a9b8c5888a3a6e578ce0c56046d365a9bc8462c4419a893074f2bc672e25e173f1aa5d90d13ad56488b9bc7322e6910922e6f1a5920d2ad4392d5894458a5d8b310988d32d435922c5ca192a909554d442349dac727196686f0d23a8ec66ac41bd92444c934aa58acf)
(k 8 13 0x316165b062c344351a21d8b4712d8692d43d7d372db3c2e51a7baeca583d8609dcb6c59b86296c1750d62c5d76182cd3dc3051a7b96d561828721b4b4dc21b472bf3714752d5f4396d1aaf0a5abec58baec2be6d66872d2cafada852962dcd582ab29ccc43c87cdcee43d0e3045a51a294d9911cbb042c54a609dd8b379988c99a64a5c1b3514659b3728e9b821d17af9179ba359a42c8d64ccd5e1b262d342361a62b045681449946b047b6291c2344cd4546b04c986c5c4cbdd7673094b348e52852c46cd152c9558a69b576057a5ab472aec369725d96d9e2b6238af3721c968978484756972cf18ad59eebba9842c8e970d9239eebb06b6681b58aad67862c5cf75d88c5c90b568b9325565de3ec683)))
(br 98
(br 100
(k 8 13 0x2ec1fd8629b4b42d46771862ce6cd2d47470b3b0ca387c5c0ea85a8c87326a5d1e5a2eca34ec3066921d472d9f92d2b413796c453abb03196a3652d3a9f22228eb926e7728a8ca1e5aa3a69b4999522c58625a34cdd767b13b52d3a28f2d077d3b64969a7425b29d6185b1b3370da5366e7712da58c4969b29d05142c8751e5b0951a94378795894b12da58c5095290906d96d340c72da6a343b896d2d096ca943cac58697096aa45295345318a54186d16c468c60da5496e8e8708e8c5524349b8c65a4ed2d849a546cf)
(k 8 13 0x29483222242d952b0c529524fc796c87be1cc61b3210ae99c472ea3222029aed3eb9a68f6274b48b2da6be3669ac31376ca8d4a21c39cdc26ebb398c1cde669f608a396d5f06d1fd4a631728328d9e2a4831326c89958b0c4682e257569d54a18d521d4cf58a8d2f2d1524fd3e4b8ad6784692e67cb44ed0e6782bd3d2f3f27e6788d2761d65ab14be4d46102548f68327e27eb14ba8ec611a488772235b58a5d87190a330e2e28b1715a102a92229d5d861d9c39907374f9191e496a22b92a5474d368535b2c328c0b7674dd93968c36ca0d4a4cc45e66bb6086adb2a50549634fcb82b65d339ba8d2f0f))
(br 86
(k 8 12 0x1476cd2c8ea42c943c33db248592594428cf52c75832d1b290899abc87b661a0af64c843255e9db064a2669733c6794ad906152831a971219ea5a695330ecac196d7c5d89712e25d92cf4ccc60dabb41842b246c842cb5938951aa411ac109ca35830d96863558b90ab2edb34d4c45da66c187cd4999210c0d1d5f33af89728e18c734bb04aface2be85a3b265a0c93065b6787c2c6690a28ac996846d351725c51e7e678754b88c67eadb214d6a9e415c97a6834b244de96d967cb44b842b34215932d3644625e773f0af0ae4bcb69a6789da5e7f935190b08e0926cb051abb0c9234d61b57683035a16975798c9f896d353fcba1636576a3b18af11da68ee1d41774da2a428d57b058719)
(k 8 13 0x1374fcda67aec324388d697578a90d914a669a582ab197c88ab9cabcc613abb41d8c26ebb878a91069baed93530a2aad9a33455c5c335533788852aacbb6c8a911d334c6ab152c957ccc33cc2d354a86818d9e18d86a52224e66b0d608cf66851a0c1394869aa32a8535b2c346851b6506d58c854ccc2d90e83088ccc836aaec2366e88846cd43066e52b55b2c313b6aa8e1e33c2830d4ecfe08699e838f67c5cf725a439ee1a485366c606f4b2ec889176cd8c46831b266a8c30a8d9b9252a62221cf71533796917c783061a8d0ce7b98d5f33559090a331b34518c6a3c2c54cc321ea33b93b8b9fc5d8c60ae43cb5114182965a9f2be660ef2d61a3592b9))))
(br 155
(br 98
(br 173
(k 8 13 0x2b64b630b1a855a39a0c2339b143631b8a92045694a8d54e42930528dce60775091a2b0ce13f60a845293f60a346e732525a41b582775088cd351b7b498338339bc54a86f693093688c9b8850b64326428786cee7b9cea619c286227b0c13b860c55b210a772c6220c156a84d9860a872e77ab9cc0df97828609cc0de3760855304e67750a4e669f068c444611aad232a113a4c94215a478292122a479dd4c6c8d18883295a47abccce64544715c36a2a3d88ccfd15d5aaf630667b89923d4d0623439860ca6d24648328622069464e6c12751a37142494a136a2a30415b0f60a2a692d28897f0614487a4305a995c1a5a25681a51b838c99d26bb157928772c2d98b96119477889511e4930aa3ca8452b66422a2b19dc5c96152b64338ca3bc462ac3)
(br 153
(k 8 14 0x11532428ce6972fe25e2a0f2b11423da7c058dc4a23ad4d2ea3cb8ab8a1b5a7c1552ea3c29dcd10c3146693075e58d2e284588649439734a8f563048b8b1afafea1498a12e297abab4060a84ef7755ce61771bb04bb8eea149815a6f1ba4d7625c1421e4e637bb8634bab42c5424b8bbcb7122c40a23193ec99688bac4f377cb9dd465ec2843b9bc6e33a4c328ee193153056219c289dd4a730bdb24ce17ba591cf619d261a32543cbda7ca139aec5292e13e9e1bc14a331b93cca1ca8a92eb105127592a53ba8c47a30ad3385b0a141582730b62c4c139dec5686f608acee5854f2b4468c14c8ce735d89d29e2752d56cc43b8968cb0fb0843cd3490d32d56c55866b)
(br 169
(k 8 14 0xae43cce930d919d267b81de42b1679cc194ae3b82baee699a8456c26f086cb59e4ecf733e6a57d98908c925ec2410d27b8574b9942b9df2ea319228d2e24c5099f850a396e5cee2ec2657661c162774bd5d9e73069968699ab6612e3bdc469cba8c1dd42935682aecf2ee2a909cda24143dc57c094b2d4745c5055199e1579099796a8526772423c89fc752139b441b50f242a14995743d1d1924bc5412f97b887960c84e626b154841e60a6922a2af21cbdc546addd8ec2b576118a107b1766fcbc14364d12b60a6749865ee23488c09ddc6437b12d88a439711d3c25a8a97190e5c76ad51e2c171519773fcb833e5b632c212b979acfc8e65dee132972be324f715297cb8a91edc4549ee69328a527e4eaeda224c11d9e4b73a25c2bb3eae19d263d21e9294926a82cb62a176674991d454cfab9a55a83)
(k 8 13 0x4645865a466f70f454bdb16bb0a1b28a546b3c4b44553a7716b96d84909876ce5b4f0b3d8467863a3ab65a3bd1a8c1b62a3b867cb6c26888a9614bd1c7615b15142454ad39b3cd76303cd84484f24750d96ab54625c6ca1e5d83767ac6930ee1e52db0a9ec325a294933b8d9cb6c204ea5b8352a623672d6795e9ea311888a5a18f06930a98ea423663b56812d2bc476623a78536e231e0e32a30bbab9264b44b9774f1474bc6446c3c58a389891d76c308ca85766791119f2906c91d7719d58cf49d8c4b99e33c5db44ad12e67c648e0dcf74fc3295a23526a50a32ba5c8ca3acfd9e0d074b))))
(br 104
(k 8 13 0x18b1059a8c11e63315019d568d464a6415510cf19c5d2c1a48d11a9f60827b3f34aa57619a6f06d17cbd93e428d0562f6cd54888dec14b7bb2c851a675588aac40e68d5693e0cd46ded56c11aa4fe0a07d46b041a6ca6756aee335b1574583719e570da9fd7d760bc9312ecf0976798c5c82fcfccf5d91e968315e6784fe338b4980d98291e7ebb26a2ee33ab24d062af151263b9d88d22b350cd57c642a576ab945464a98885c977196ca0c548a95d8670d98ba3444437928cd8baa55611ac113d3667e8aaec668cd55abe3293add8c1825dc848798bab8b90c14faee43514690f16282b3c4851a56820cab1587aee6a2caabc942eeb72109d1b94a0da3dc15768354d4c36557ad833622ab09d5d8d95582ee9b1755eb75146857643054743660b5b08582831ddd5f2eeaf925bd88f4620b1120a93adebd5333)
(br 92
(k 8 14 0x1ac5d94c569e46ca0c8690d14b3d6aa8458db26322a4869652d8630c4e88283b182db3c289159d99ebb067aee7a8328e5db0ea63344fb542ee9a2be2e559875b0ab6689f2bdaa29ac13561a5399890af6c358c1425b20d9e11296c5577530c6ad92d0f6c92986a94d761156c99c8a9826b18c888c16694d56142969ad8733af8a9aed210da15abba995b61b04a586b20ec60c115b159d99ebb17667a0ea652d5b61b666a8d23aada528b86b55899aacc6294509578b51855b3506a909f238d55d82b6474f9766d33e961134d0232bcfcc5ced4614d60b54183216aa2b5b618834ec1b247668d98a86cc557661d6ec719)
(br 86
(br 140
(k 7 11 0x414d529a82b66c1242224c15788ab5428a90a3786c1b2d6c3052648431a8c31a4f1633c31a4d064b429858decd6c128e76242242c1b2b0c355b21292a8cf814ed9a2c40e68b0526a82afaa6a358293ade0c319061829312db48731826317e2a6b9d8bb024a34d95d9cc07d46aad8211ac11aad95da4c8a915b2b0eb763)
(k 8 14 0x8aaecd50f2969861813986329ccd5ec90c60aba427367977531566257757ccca6034cb55761cccd64544aa1b2527649545b2c86b6c10d266aae306664ce2e54c30577339086ca8c9312624c63999ac234cd49d6ef623a0bb3791a932bc09fb280acc2459c9bd266982b0433d33319060cf969a546c915b4b46994a3a4a867d848b8a3679be4a13e49d2c518a334830b041bb3c5d0b291582679a5266f82b3712a9153909155d822a694c8991a4bc944cf46aedb254cc36a97b0e6bd9ad4b0d946d6c138aca36b6c31651274bd18abc54d633ca11b28d24cc3add8c5086f54839892a852721ad8ac84925b0fa49b28d29d4d8335))
(br 140
(k 6 9 0x46ac6bb30c42b246185e587452c661890b0cab8d46b0457982534831b24f6435b61b54a391141521ad92d33ca308e30c93298c341d2c222c1498c161d6f0620d3b15e61d6ec6cd)
(br 84
(k 6 8 0x5746b04e5106519251e43760b346499a324cd3d99f3d0bb3d86caeeb63347b304d6498c9519946694689)
(k 8 13 0x10d24acd15b99ddc96d2c355865d99e13361abd4b3d09325ac1a98cd2166620b0d2bc3661a45d9ac3ad9dc868d99e8d930490d6cca10d1dab6c13b8415764b490a9586d93541ceb61ccc324277c289d4369ec12acd4649b222ea533d9a434adc94a593bad95999c869e22f05354c92424ce2ecd15bc195999d3ca624cad85752abcdd933358a6c346486f2170aa7c9521adb04ee182530c2b04d73306f5de6624a1f5b29656666306a7210d62ec61abc908de73adc5d1218514d830d060aad9a30ac18281aed29cb061b251862eea6049512afc0d6e660af66cf46aa9e531760a6af999946e24c304e6c315b99abcef212ca9f94d1dca29aa86a246490d41582272af66c44359450ee5458144d36b6d999c5ebe33cd50a561b64486b61cc96b0c27d261cd8677c290d2a696c8525a7b066a8d)))))))
(br 98
(br 75
(k 6 9 0x2a4a52221acee2367756ea673014a4715d433f56a0c509b22095b3b98b2675b58b0c0aa28477288cce64b54b25a52cecae216a996c25b532ba1e28e579d88f1617c6ca9506a3)
(br 123
(k 2 2 0x19f2d)
(br 67
(k 7 10 0x8596ca5a1f33266c38d64cd875286d21699a961e7327e52d0b5285b1cea683010b87569cc8e60c294a7532d93f41b3cad8b68790f4984952dc3a631b19202fd2f07878ccfc5695f98c3d06bb2164ed2d153b0a9661c473f1053254a532d899b160ae2313e425aa85947473105bc584eb24a6a587819f2dcb88ce1e973f13187c2d06a3)
(k 8 11 0x60c5050542d06c3cfc28e973b0695d9294ed466186b56cb493b51987313689d11a9330c85a8d4a1934684b676949a5769360c3c46d062b62f75bc9aa69323654d26c313b989494b53b52a8e1e0a73320c05096f0e53a9a76cf06996942217356cb0c8f4711baf90ba588da4c5154b85a8e1e43cd620a5328c28e664ceb74b0508df262625294d470fab8304d7332a64b51b61d7c20a5b28e6624333add2c1822d94c369055354a73998608e6a149899cc44b592a513398899cb54a5351c3eee77))))
(br 92
(k 7 12 0x13310699a9652ca6a126685b244e9525d90b518a6a4b0b61c3c418a31473b8793311b6c8b68333c1926094e66ab2b64b46ab6756c323d1caf899d6e9605346ccc44499cb4a6a38790f21fa31ac42d466194ece4b44ceb74b0fe85c3eae7705096d9e2ae66318bb08ce3c5b9fd2c2ee1f0b0d66786ab6577630b66792d153875dd4d062163918ca951a1c2a556f7)
(br 86
(k 8 14 0x12d1aa6889330c2eaacaa72550e15830f0c325c4baad826313360896cce3a52d8354d3b1055593b5de9733908d1364969695660ac18d82965ac90b2e164a524b2c865ac18784cc5360c3c9996515360cb61f2525a54d3b097c2ccd832113960842b244ccd6c1928439474ccd6c196c6ebe29721060cb6433b0c182886a3ac196ccc127af10a531ad830f9aa3425e7e9998354c51cec3252f3390817c9741d2d338e86324c838d844b34c1192a310ebb87aa4bb892b04305278358eb6135c1a0c518bca0f06106bb24ecf4b19267ab6979f88730c1936530e9a1ad83638d84ba8ea3147839dc6457c484ee4bd2d9227f8313fb3a8f638c86496360d9456d9258cc360d5c2ae5761b561f0b)
(k 8 13 0xa32ad5f46825e76a38cb344851b72aec11aa5828770aa9721ea56a882a351966b0c229339089d6a88d09751c659a5d88ca1d561a4852744194721c9751b3552237191623ba34275aa86c2d86c913561d5f2d90b2ee1e4b45dd1b0552c2368f0f2ec7baae660308d7333ba7ce62ec52c5ea39ee4396c335120a5469b4a6226ae029cd4da373b9770f0a643aad26056354a9a673511aaf0f1dc6ac14e1f35a391c9990f9a8cd8c90d85a5d86c114a46d9e27d82324cf588d90a549a1c8883598e66975593343c2761a6aa1d76d1)))))))
(br 65
(br 161
(br 92
(br 80
(k 7 13 0x84a54e513e1fd0b51b549f92da792d3b90d29b2d95b14729aa1544a9fc28ee6c52986a92d62a8cee1acc52ac0bb192ba16a39f97c649ca53cbacac4b59277628ab27c27cd6c79f88bb248d82348d94d3e859dcc796b14496121ae36cda69b422e77629165583643b9b4a67f4fa9462a1a11d56cf)
(k 8 12 0x13e42d46a50cf9bc542521b4eac95183686756c5467b355627e8aa8eae852364d467c762e08ba96371d04f48e7f26a9ca362f15a083599f1d16346c566e4dc4551b410ad27e8d8acd42ba26e75baab4c59fc74205465c44fe6e7521d3ed58cb640f28aa7e9f09fa7ceb1d5691d6684767e3a932a31714a481a6a2a9f628a527418d4ad9049a693a1fd9a29a0ae8b1fe2a750da876ca7d1a10a99274276624362a0b61b57755cee7f52b0c1d616046752a8fe1b58a05f2958a57131294ee7fa78a38fe85cc51586a8c529154386d2943f8c543d9c3694a472d87f0c536cc41fca221c5436862a8d3a535293fa94ee9f648a31fc1fcce851473f946cd0694a8a6e35734693f1ad0e22b1ba38a327c4591c679bb65572d))
(br 86
(br 100
(br 150
(k 8 16 0x10ea30719ba5c2543b9b5466f13767851b3f1227f675dedf4b0c60d3158cb1c8a9b20daa36289718aa3678c722a858952a8c731897548d463a86de05f8db1cd614b4d2bb15216cf4286c12e43887294eea3d197742cbbdbc8ea32cfa59372ac1199b97cae17d2e216753ba8d0a4542aa8e1d72f1b29a8a99f19638c41b545b19632186f618855588de0ccf6391c29663cac2a58f3f8e94d326a5b3c5de9a31e3b3f8c89712e25e8ec78dd3c5154763aee5a41b546c5528d7a8cc751ca58a5d9d470b989474be2a31c9718a46a8d9f0d13a3c8c51748da1cab41428c7d8cd3421c863586b8ca173f368a3214c71464298e5128e359b44390e2a0ae43b654a0d2570d646c8ec708ee0d372bd2ccba8eaba6e3b90d2e9f)
(k 8 12 0x214d91370c1a8e6f573b8aba5f654293103a90d46abcddb375067a8c7736444812e47679a549b2a166f6323a4fa2a1471d6688ea2ac728c63a7c4a6163349bd163a8ad945a64a0c0d9583a2c766f5742831d524152542d14858a31534519ec78cb354229b19034b1e2b3106ad36332b145428c728a858c95d2eb192ae971d6ccfc335316389f20a5585f65cb38be6b51d8f6542851d8ecd0becb840cfcd685d154219c8ea1c9f306a3b1db31b))
(br 98
(k 7 10 0x12522e58d4b2aea5a7c3a8d952a8d2f3701538d49c951b6689ad5c55ca34fd262b050a364eeab1897456363646c8d9de9749a935a293524ee631db34f08728cda365374ba7e7f1914b28a994b9575146d6186d25e28a9721e4c153672190b1b52d3e13f94da45092ecf638a508ccfe6a7511d3a94b7108d30d342ca5f43a6216f2fd9425e3b4f0574ba7ceaa903ca1cd20d285a1cea46a85472d)
(k 8 11 0x8dc14ee9108950a7411b489c4a982b9447455d0446d320d33f2ae3b2d09a9a67e0aa876ac65b2c723a5481d6e2690c6a5051c74eaa9968a52831b1292965b0b508296cfb399c45922c714a21e3a7155892a3acf46c5a64a454abc948ac766e8d9c4146699f837cfe4a8daa60a0a95258e46d494b6cf4512e752ee5754567842d1496b1c3a8bb9a68ad99fc749f93f9b9391461a68b37a4c1431ca3a481551349508a58a390d4b23a7cb890ec76cb5632cd)))
(br 98
(br 82
(k 8 14 0x22e8aa4450a2a0da7796a5c8d85719c2132d32a5ed212b53d2f1ba983725a25b672990db0a56674687f322b2d5d6f64c4dc4166b732e8c9868c98487f2176996d8c64a5b4b1174b6ca5dc3fd9e9f1b3bb0c525093b915262958a98eb248e9358ac15b20ee1dd924a451d6795c2cb0c746365137584ee59e561e5330d2120f295364a6aa63a2661b4f96a8c17396e4c8dd3c28e7e1473fa7d5c4e947372b860d0b9fa8f4f10b2d82eb64876743868cdc0ff1ba9946218652dd3d2e1744254206d38cb494c2592bbaae7f0ba4246d38a5c649b212d29b650238a74349090aa4e8db2d64a8cee9f)
(k 7 12 0xf731c65a787b887a7a8e7e30ca311963d3c253196391943a7cda4644091b61946284930dd94f703e9849321a7c102206ca7bd865a4b428c63658c97c25a9f8e9a22961f67e9f8ccdc5a632465b23244fe9b195091b47428e3a6504fa65471996d3d2ea9))
(k 6 10 0x12ecd035a5d9a9f0849698dd1c8e425418b8a928d0eab03fca49f99e388fec96685354536835a1d2ec954b1c6c863a2482a5d9a1b448b5412246cda770ee9749b3445d1a85b654ac3156d1))))
(br 149
(br 80
(br 98
(k 8 14 0x2130d3fa7c7b8c7a9aec21f0d29b2d5c834a1cc956a8c8bb0c3dc96b1d025183acb5294f88b9dd864dcc327c619474f91c25ab94dd3e619dc4b4bb40b1e9a28c23a7c889110d74d60d3ec79f9b40cda391c8754877618f7057cb88785ae54611d173dd767b09e42d5b24337399415d8471dc2ca12731093881b4e247a39fd3ea50536967956853cae43e5d46cf0870cdb2a9a63a049694d619d55216c6795c868730f2574d49bd2e9a1d1094dd3e0ed9e775282965b350ae33cf73b94715c87965a6b3c8f4b10e3a8734cb1d5a97)
(k 8 13 0x294c71375d85461e8da68c30c72faecad1861e5727505dc3e9a8d9ac345155212e6b8d93f179a2d363285945236317739fc8415d8e67842c667f2d25a25b6910b96859ced1485c850aa5928c32ec3fd7d0b86b2412d506da8d2a5355db9442d46030a5e426cc658e05f2aa8d7209d4e512ad10b4d5b2a561b545369e1ed3e4a41ad2e44a1d8e0514969a3da7ca35c82532563a048db249294517363c959218e870aa25ee69f6ac6442c2d5a0d6a923431cf730919358a391c548fec7a69b49b9ee1fc1c47fb9d058ecf0fea55595f2be2a65369086d2ebe2a6535b21642d4a1ec8108e8d54d3586cd))
(br 98
(br 150
(br 75
(k 7 13 0x29a9f88c93fb8a7c876494142ca9a7d32ad29a21c3249a889d4514c3a6a6702264239d4870c788902cd9f91120409fb8da44fd344d4fcea13f4d4c9f4638430fc5711c9a1832bd3cb687cbaa44f9971fd37518996785720427d52652d84f8d44fd4c9b91da7a8db253ca7a7cb2a9ecf11d67cdceea5)
(k 8 12 0x12113f1964d1427d927d08d4e946324491b23b8a6374fae42753e2329f5484caa4a7a757642cf753d467b13e46811e9a9f0ea876489f0b3a1e9eb9aeccbac6b9a8cf73f111289736389f0369fd0b5ca8c075768708751d1d93310a2364c63666e153a7c3c53e1e5b023d4e1e53c8d10353132652dd9d0e0b4d7d4d4699c42c2648dd79fece776185961e0fe690cc0ccfe85b26ce772ce212c9cba1d461fd3726e4968ec926e750da648858fe516c82bc3e6e2e4d90b2c9a3d34548a32a4b61938342cee874fa9414f43b2546cf))
(k 8 11 0x46a8c9f4fca689f649eccf25c545766792e5149f99f191098ba524c66b0f3488799e2652ead13587851c3e2e43e6ea53bd24a687d2324bc7492854c663b510ea23a3aaa632cd9f867d4413e67ae44baa69acd87c444451d9f8a52ec45c7752a8c4de9a4ca7c528ad4c8174569d68aa5518a8a95869764846c66cfc9fdcd3f4d13e27f4d519ec23b3f5481f67e7556a5e3228298cd42a4bb01bae4a29f3683febcbb1419ba7d4a0fe2753ea54bd361ed9))
(br 92
(k 8 12 0x5299eab1566b07f55855dccd767434869aa2ea3f8ab27cd631cf74d1565198f3f33d9b112364261a21b4b14a4767f371b8cd08ecfec7373384a88d27ecf4d08d4fb543f85dd351b0d8789fc7427daa1ab3f8e9f431d1d669aa3551d3ed9e32d914d5284d6f3370ce63d9c529f53156a1a72854a7ca313e518ab28cbf3f156cf6691913e42c7f51a6e570a527c4c4fea3b39dc8706b9f8850cf56956ce27c9d3fb1d932d)
(k 8 13 0xab0356d287c453abb1a2668487167d28b67648cf26a971218e9cb8b1ca25d19669f42a5933119a334fa851de9209754b344c48da3a6d131075639acd29754810a6115cfa32ac735cfcb392e51b3e3210b4724a1f50ab0a5e16c99681372191c77b3a7c86a8c8789a9924ccb5520b1d167f1d13ed58cb1c4d44d48f8310d9adcd171354cb1e1e232156e6464be4745c26b0f4cb1c14a8d55867a363267b3aec25d9228e9f25a2156164a5e162834d2834514535c745184754dc191d3ed58cb35b2ad))))
(br 169
(br 98
(k 8 13 0x1cd5ac313a41482cd55abb0be8795bc489356849712ad5d99c3648a89387e254a624d12b59e9714a56c87eac21a8e5b242a3d2d3e25d4756d863442860a48532ad5d833d2ea513e5db46a229421a8eada7c56b0c68834c1490a655abb9a91c9f9ee2a4a5ac6c349961264b967887a42a50934f92154b46a22eec33562b4c339d6c2652ecfc4ecc55d522b429546c99683464b3f0ca5c8650aeb9519772d888bb1765725c5c53e27c972d8971dc15d3e49ab9b32d8e8c30aebb15a4b8eea31763b867a952e18651d5cbbde9ccf71b215a7328d920a33bb244b8b9649469a4c8a382a7e2a4fc6524a50ab44b6ae7715a264b5b3f0e2a43b8a556a841b2a551a5ee23d050ab4e6415775b1324b451a5c3b92d56a86e32f90e5c21b15484b8ab6ad4b87324a8ad8d8622aad3dc24373649218299d775f)
(k 8 11 0x163499eec31ee1ed153dc2b4a1928a156e424737915494adc84cebb0cd0e59eaed4224c649216c9a2bb14a0ee9d4f89919c294aecf5dae51b510bac85b2485153955a21ad91217297957db2ad0fa4561a4eb45760c2d50cf5d94d33db2535ab0f0d915c535b29d4f89919c2bb3d768d5ccd419b11484334da324f62f9e8e533512092a430550b3428e5a8e95f90b255a04782aeda243c3f186445354f9d572a9))
(br 165
(br 217
(k 8 13 0xaea919a46846b666a126d929a486b641526cd54b0cd11924159a9a828ac9969b27d10519ea2cb5924159aa18cab42bab612d558ae4beb667a36a223a86b6456db2d59a89fab6679f4a69aaa18cae43b87d12d8ea952e274a695c06e773692e0515352ed95294d06e82c4552933dc27f19a687d07290cfaad4b83ac754b834f88e83aa1b2d34a94971bc96896a94ee0fad91b2a54ba7c4477e1192e07590b648ecb54a570ad2bb3d460cab91227723297097b9a5a25cb492d3ba9706932a35b3dd86c5)
(br 49
(k 7 11 0xa699ebb17626286b64c39a86930c9f99e7d8cab464a324b4915a417d7667b644865a8886791db38324242a22294796cdcd563251961ae4528b2a3aa54b93f05f9f94b830da464ce2321966219519a6aa4ad294bf735d83ba945492e434ad4665b473dc194ad9885f52aed86c5)
(k 8 13 0x2ec0aed95da844b850cfd76c504999d562432f17268ddc678d95098a570a8dde42675ddcc6c8572325497c54a5d4243c4bc658ac315a135464da2a48b1bdb2b9558e55a462d14474bed925a232adb491d23a6f6cead76474ad0976297214d66ae44b84b9549d0db16b69f0852a572ab1053563220aa6ead8762888cb44d67f1d27f19df92111d4659e62cb74ebbb98ad0d915b82a86320d93ea5c8c87d4baa4274eea56291923a366334d2328914287a95729f14207554a32cd10a22e6a54a32d95caac29482a354246535568ad6a8378bf3f33da24fca562aef06176486b70535420a5754b349aa32ad2a214ad99aa32b90a53b850cc4a55683a8f6978cb158647)))
(br 97
(k 6 11 0x135486ae770abd4642a118a50ab45c88ce7c8c91d0d0de2b92e364ee3343fc39514d6af2150a2c314568dd26314d93391923315c385091eaebb12524b512bb199c88cab422ed91dd4a56b162b63)
(k 8 13 0x19aad0b3c65b2b91522a50a2eb21465b21dcd110a9aab6aec50571c53e0258879f32f5762a7d5a232c9559cc09f23aacad648a915269234485196ca7d728b0a12382397d562948c8cfb2a849f91b112b82367e6f0dc5295c33a7f5f4988a84ec54ae274a9112a12b4c5239beaebb0a113a714f83dc3b1ee370759f95c144752b9ef9762a7d5a232c95584e915a8e7c909193444669ac58795c55b3e6c8d99f99f9099c2a30f04eb14626f1b8a14c41cca282b14af9708aa439f121367573f33d7c45446c65b221a8519e45556d95c854933196283155a316325f1b227f19629bd42475ddcc1dc43d174955a97628335158cb24454a0a2acd2384597c465736c99d1a0678cb3552b9558b49b3bf233391b2465a20bed94458b1506795c344fa62c54de464bf97119509ca2848ac658a0a182c648c98b156c91d7763))))))
(br 59
(br 155
(br 98
(br 81
(br 153
(k 8 12 0xb1b9cc42c6e715162a89e41caaeb88912b4de2625f62ac31712c8bbdce96a53cc1425a4e9eee228b154289d06d96cc455e865754db9c543372d988248f3734962ac30aa3c8a69b4289e65a6ca952ac91863d8cbae45df2e2c7763b017cdf0d45f2f4309db584a97c7b1b84c97cf37398a84b89830f98345c953074525a2828eda5153cdc6e65fc16371b4941141cbdc62b635cc7629452a548e8ea3662f4525ab4a865452d11558a3a79b9dc45a5718e88adc4b0ac717a091daceec6a13fa3092dc48aa572f43828b1a5a4ae5cd992d2572e2ffb312a45563544456c72db8e5f763b14d5fee22e34dcbcaea697)
(k 8 14 0x10f4542a74d10f64a965a24aa55350519282d0e2a9504fc162a87a4419232572959681773ccb5929552887aa7730b1bd8a893e91828ab8c69564d0e2a1324b92dd9cec5365a15d2c4b5925a4c952818d4a4fda45369fa12e2cbd4d2f2b23a466ee29a6dcfaae2c29f26a86d5e2b4321e0c52a2a25cad06cad3bf96ecc12f714165b97a9865cf25dc2e331abe5e5b531193c879bfd2c9694a1ce2b6336644521cbb562c696ac676262b10f24852ea5a588f4614b510994b9e4bd8bd9e52f1526228497cfcb425d4a297670f2a258e5a25a15e7c5a439c56c7bf4bcec13305262a12ee4fa5e5a0bf3125c3ca961f4bb984bc7458d2f194344646f0c3bd9e60a30d2f514bdc652f15a1a4c2c44ee2a792652ef7))
(br 79
(br 97
(k 5 6 0x3651a1cd42a50a152a4448515338c9366a224c38cce5a97)
(br 73
(k 7 11 0xa5ca4372520af291584a666491b9a497133cb921aa8a5cce529120acb921446aa949cc4b8974e836824a5cea370e25091a7320a468948ac73509a582ad0c1489421b4cd25b3b4a52eb1182a29050c150da4d225a60a844cd43608b297948146f305242a117b0dc4314d0dd45b99cc3b28a5db2a5)
(k 8 13 0x55cf74644690a5d4c108536cb48ad5d4bc19ee5b06d668494886d304562e4c1244ce122b14b85254a9710a4eb24306a63060aa13d894a4494ac4948a6dcdb2a50c1a9ae4b60992953ac90ea2b72952a5c25ea60a568a5d05a196c1f4695684ad929d5c9ac873314a4b86cd346b8785292f9f3de763dc289ee33f3b4149a25c5768ab49d932b1050b644bb2436a5ad92b1055c54a60af65372e5712e364c9cb84bb6457bd8c120a2bdee4220a97285512a3b314a2bdee1f5ba9997164850c6de6ee25c8625f4a36460e27663655b5cef63254d09d4ba6495ca72ead0a9d54d14b9323057b94ac41926cd4d2e24a59344648b69a08ab66b6430d9adae6598298915b4be5d7b94a966673)))
(k 8 13 0x52c43d436046e334699488d488969a4f2490da285224c4bca930522a1061f733ca9412d34c140ecd2a109273608a120a508319251ac148ab42435b4560a5088aac41e60a1e4909cd42a56688a88a9a46cd6d4b051170f32152a8522c31220794698c0dd82304fa11ac148a4c54d1d249320279a88757469cd5a096c3e76019dfe2b7311a2356ec609d9e6f7154848aa5b0fa99cd6212db992d959574b6866317b58c7e218769307643ee643c4c8ec05bbfd5e2a4552d87dcea6486b6735286d02edc4a28b9e4991ee23b4922b572894b2eb33908998adccd2679dd8d424d2d368991d51ba12422aa24cf37b8a8934ce5b532561216c90eb62b77b1532a75bbd9a1b1dcc9787319b7bad951a5c8450e972d498b4992b122e8e8d928971909692825a63a5923ab1dd8d455cd9adc1458886d3656366b75399a958697)))
(br 92
(k 7 10 0x9d08bb07152b84ac5666a314643490b55433508ad6ccf05b52c869fa1891142c115a8b6188ad0c5081a4f27d21e0d47190d910eb64548ad6cd618321d0c43582a1ccc9c8c1c56f660d572191543551999ac488431ac991aa7560b0d3e33c304c655c55ec66367867e3315115c199f2d21d0c4e58256cadb34c13d864c54c131ccd5e8d)
(br 86
(br 140
(k 8 13 0xaf2b6c308d60963578c133d26618609931512661d6f5219a1448d60a7c25c9923abc334c9add8c608c167a4c578468c957d6d82c3bc9ac518791a65a58d5b8a866cecd948424cc3a694d9dc54a68c19d8c133e972dbc8c9126cd30428c9329893b9d2c2b8c33599f2bce9f4669216095e4b4c1182cf498cd5192126a90b0586a11aa92848b0466d260a2938309360d8ca6982305262349724d9f4b96864abc4ed35c1a8c4ec6b30eb649d8c4b8c34f9466b4d10cdd6935c09ac7d49dee2b43)
(k 8 13 0x12155ef2869cc55ce693052a0a9122e829cd8245b0c2e6cf3980eb0d31b26662b699b0464a2586af0c16194614b23b0cf23046191c6793960c34de22c86a8d920cd86a4c52886ccd92a34b8305259cc5c4cc60ce460cb4de42a970d508d10952455ec10759999e4e90d4c84488642c5455e2b8303ac546a86ccd46c92661ac8e9634b4d243434dc55f336497f22b7b52c60834b24324d3a924d8d9e973186c84ba4cd2c108ab64c610cc19579998d82af1573188ed5c456aec911d96a2ad95787d24526cf1ca22c22cdea587c459264960b0d1b430688631cdb2af678a5395862348282a91542468a12358693091618c3508691e40af8333e5ad946abc0da39a8526284aa1cc35cec750f30546a7c458b11ee9f25224954163289e4d68d3987514a124d28d07534a525514a2a8d946b3d26286cf31a5d8335))
(br 80
(k 8 13 0x3241e52d28ccf8cb346c852cb4298a539a35196487328d4307b50ca60858ba94e68d0e651c659aaf05299b4b11a1228d829192359a494986c96c33e1a8ba320f68d9994c0af355293214a57469cd5e0da931270d0a5828a54a49aa8705869c41b3052d83a85b82ccca60d32149933214e62a67312239a4e6a65d0da1a343980561bdecde4a696cd49c653ec11aa354494d5b4921ad86b2435b2383cce5212ab36324b456c1bcc5b2325830d01cd270d60a9486b54304a53084ce2f7752d2643499c5e862969325a798cb34e224a8cabc8b03364b7b578b145c842d8e62b6c1459ac1cc86d0d8205b3ab04ad91744b348b94d86b655f331176c85448b8ba959a554b1a6637082ccc6ca874b0f9b419850e96232fa2c28a6a7360a4d1ac3)
(k 7 9 0x4151a9f11a9a88ea1a46a4e8604339a34aaa1b3550d9e9704bcd450eeb194fac490ac619a82d5482c366608ad6ce6979a8970b6299c4999636791d23b331638ab3d2e23a52a75156498e8658c2b7638ad0e32af)))))
(br 80
(br 81
(k 7 9 0xcd21f0b1fc3145f1a4cd588c50670b61a5ca797318f0fcb84b8f6c5998fe25c2059a629730f85d340fe4b616c9869ca21f0b6a8ad10987c34a0b0221d67b5cb430d2a489b4516822176796a967b13361a5d8b31)
(k 8 16 0x66ac4528c162852cb496b04b69f09ab06663270b18a85d4cb60a587865ee243e9aa53f96c4b726295933f8d7434f85b0cd11286b262f335794c96982224668b3afe1190915c2d8aa58785103762a642c44252d85a94a2330c5534858968bad9628ff5f528793046095b63948d507a1e496c54c86c85ab62948794199ca46a8ad62a66de1254b5630b05061363529fc5054a3356333af8fd2e21f5b1335314a2958a25a5121ac19a8c53356333062a961e4c46482dcb43fc3d8aa50a996e5ac1b9d9d3e2cea50b996d1a85d05191738cb04426164ce2e0d773b3b255e730e60224a7b319b09a5d6c0df638c9ac8c84b2de999ee9717579414646a98b4b10962862c26828c9cc192a5334e21554145d8b3318a21397b1852d7c2523352dbc99a139739c2d2ec3))
(br 98
(br 75
(k 8 12 0x13318c3ca5a25b354f9cc96922218878b89e65ac7398686339761ac46c86cb0e2e175b2a2e632e66ca52133baabf9701f9e69ad9639ce1e09d436bea79ec28285d7c6a0c19455b5f0d83d13210d5b6f1f9cc50c8629e4f90cf6103633195f534a68d41b07a3f27ce79796a9465e12426320288661fd3f2f0b8792d58cbf92db7cc460c96dc72e7bda46ca1287a5a2770f2eb2d988754a4f73064b6e294e5ed3d529e4b6de163973f8b192db7e5e167be846a1624ccb4868991aaa51331fe9eb7ae673cbb26da0a51d6d21fd6f96e5ea6a3)
(k 7 11 0x2980f65aa539c3c029cb68639b04a0951398c11fc3f8874330c6c9ce5aa54686d05396a12a521439a75929f0968f2b914d5c89f288992c4f3312a2a499729b6796a961e0db312950d12d3f85888edbe972d29687a17099885be962761e10d0b10d3fd2c1fe9b0fd78878511a49d199fee72d52d9d92a3))
(k 8 12 0xcf06b4f8cf57b0464cc628d8e66857ccf31e5d829728663835d346ace460cb6ce09f2becec1468639467d053d1b67e5cc651d0d2f1932e4f9460d939a5ca363c3c50c8623b43436662c743678b13990b51839c649987d1b296c2ce69704ba1f3185843662a7cb686a3638a3023a63b9a92a32beb9a9644a1aafa1cce2e33439b6443519578a5b0c42e1e734f8a5d0d0b51cb6cec90d919f435782661a35b053e28c8d1ac27d9a45daa1356099f3945d1b438c846a7c6aa8e1e03fc3e76a32bc4c5462944fda416d4a10d529fd0b98a8e5a216a387d9c12d43e630b51b1d92b9))))
(br 97
(k 7 12 0x25a23488a761a6a94209d53542264cf37629ec64a620c9989824d06aeae1e182bb18b339b89d63c443c8998bb4cc99ece9b3746b65721821933114d46b049b2d56890a664711211a62aec8f370cd368d5449253549560b1d429f18213f611bd9211d17099b351226647608a90cd8ca244448ec1ad8d51aa373dcdd42af)
(br 153
(k 8 13 0x3646cae45794d8bb442bd0a5898a5d89719aab638c70da448bb3ddfca606691cda334beab066ac58e9719a8413f7fb9a92434afae6ad2848ea9225ee77f578054dcd3bc75591c0ad34a5c712a5577f8b850d9a25c42d2ecd6cab45148e22497bf90d13acd356d22ac4b87f239cebea163b24b996bd384752e183635097ede25c2c4754b98a0da60aac9750f1ebe4d54d2ac648f618a9758d7e9e7b842b244d4e6a108d608c13255aab0a8a86cd5597c9a8abb7985537074fa3cb4316223f8d53d85351ad93355606ab066a85ab6334e6a10b16089f548afa5e16ad042e523569ec15093e0796a9637f1634f4bb158f0f09727d5a15ecd09755a36be1770d1ca668c13790a5489f46a86a2284671822a4ad27fb34b89d2fead8b64323a7d8b37)
(br 161
(k 8 10 0xcfa7ca39eeaf2333f0875793e2de9f2ac4e9ff0c569424b4c94655e2cf734f82864a08760e065aad27e2851767b35571b08bb249757867c5d562b4595924babca388e842b3d9b418baae3663182a3837a7e3206f96ab45150eaf28e4b4de9f64969464a7962c508c9b20d25f9688d8ead4b84651a43969a3836636cf8bb3445d478cb446c8d94b4e219d3f12d8cdbc25a6767d8c4b7071bb39252d31ba3ab55643)
(br 177
(k 8 11 0x4de22c5066a14d9879739bab4047b3b150e0a92b50e8d8c82168a8764aec2b66e64826acf9bab52eaf1921774d8b92d0cf66c5cf75c846b046099e3713567c5cc199e9756aac253111aa25ac522ecd58a845890e43d2db98a7b4f2dd5ab52e2e662a8464a1d7625cc91b228a9964819361bcc65354bab43dc8e18266c666e1ef7f2329acdd2ea157846c3424a71a0858d9e32cd18e6488d13746a15827286d06d46b059aa11b29d8c15dab64b4b4c9535388488b3915b2c146ab55673)
(k 8 12 0x64acebb12e12ed564abc8682225fbc858cfecf1966aac8889fafe974f8c90874dd8221d929f5db144dc6918263a6ed94f823b255e4fc9924a9a9c42435f0d24ddb32d09acddb31960a355646463a7ec918e7918e9ba624dd319d8c74de5a6926e55a6a25a879e58ed92f285a6aaf4bab48b8d52b4ea45c629d56225c9fafec143863a5c334da4bac44fece19a9ac648c98a9acdd2e4b58ec14f8c912a36b34394fe21d194dd1ac15590b09758c644fe3285b24858d58cb055e11cf70204a29f62b1d76a1))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x8000a000000000000000000000000000, 0x20940380200000000000000000000000000) :=
  (br 125
(br 134
(br 153
(br 96
(br 89
(k 7 9 0x894b844a5c3b85eee046c9d26c5b08629dd3691049224a62252a1dc3bb5222477a89bd3a49c5c9112e72e37172a4934409224d97f58cdf2962a7c4e98a18a92a4e521c49512f790ae494ee8115ebb84952e9337cdd12ad)
(k 8 14 0x1dcb083bd861e93032966929f156364bb9974ae4e0ce899b94d3eb90ee2f2773187706926eab8dcee6f0693ba5d262449719e2c28d6c84bdbc67449cc067298571dcdcde129bf8ed2e93579770cc4a58a4e8496c9cc06e33c9cc0aaa56e5337379371ac252899b8ed2e934f824c499ae6e6f11c24efe0665ca4b7fa38d906929a4e6e670e6494c61c5253586324c769755ab41f4929732d3f8be1b257d7c1bca631e0e6e60c4695624d4a5f0c951e625452524b31cd95f6255335230311546574d1653493f69c182944fbb1114e88d6c927a9bd81e5b21e4a549ea6ef373384c61e64a9492ab44954a177199bd2556cdc13aa5648954dd2556d5cee24492ab42961e0ef295690c4693a5292912ad95698d2e9b))
(br 102
(k 7 13 0x2bca889aa44f3790ad578b198c7b24d4e24418d4e25b219bab52e09da4a4457af2ad59ddc5bd3a25629d936f5783aa9e5a1e4c91982c35351c59db65a71167494082254e750f291a892b0ad57c8454f2ec18adbbcb66f691262743655a97558a4a44ad5986c8b79ed4ec9032a4e42ad57d6c2bd9219255d6f12e9356abe4243c29ed26cab65a51c3dcde56cf)
(br 98
(k 8 13 0x1290a764a572129219d22444ad96da6ca5b21a2b8a7cad19ec90a7649e454eee67993a699e43751254286728c4ba9db36312b538853372b9089f1468925db2252129b0a2251cd81e6437149acd2351092a483d56c27eb651d0f97d36522539313736652296930fae895a844be930fa28b319d5368e87ca49b969cd8cf33a872ba8a7453aae2ca1a6c73764d9e5244d8ad53b3c56acc294c21dcadcc90f27e921e5b297bb8872b428a7742a9c4a55a970da4a5a95453a1d4f2b30da1250f4e8a399c753ca96d32d)
(br 94
(k 7 11 0x216a301d4d2795197c1e49d43849a1431a754e51421c6729ae46491aad1b249a9d5e8913a1125694eaf908b913a42a9e5aa513a50890ca48912a5d5214a66ed95681e489b4889a39d4b89a54297d6cab54e9715a1d4f2121bb91a934889aa44a88b9969d53ab3)
(k 8 12 0x15a2bd22932a25dc9b9b8e29d09aa84b493275252ad4e92125b2b092ab721bb8929deae485430a725e42932a694cb66ead57b3c2be16214af4e8792a20ea9b5295a8510a4de561572d2bd5b212522bd119592ba884aceab317355d0e53a6e5a9d678751368508d57867ca50aad09f33c3c88710e9bbacc4ea14e7b136cf42826cce969ee6a9d256a4a220f6a129a889e662956cae432711019a9f26444ad3aabc4dc1ef2650a9d5f454e9750ce29d4a224449b55aaf908a126295019e4d4e19e44d0d4226cad91267a9d1aaf11233c5392b314e81d6aa8957ab5b2c9)))))
(br 147
(br 89
(k 8 12 0x58c4eaf420eeeb2a5ecd084a454a106a35e87162448d743f9474766969525090434ca136b213631321c54d84b4420e8ebd29262612cd4ecf449909688935698d4d49ec24658ad1427d24ecad104932b053a10656d94ada8f2f5eca45652db1a561b41dec69103095ec62c677adab44188353d1eee13b5b159addc41ced61fef7479792b12d41ae495c86ca2c74928e2ff93ad8c142460a1385566c6cb147b587f0ff690eea3b1cb53ec5)
(br 161
(k 8 13 0x2bccb52c246596964cc45289d31b096489d5e8a566848a9428ecb2b05f21211252a2c44a16d3775e96e8ea71822354a27449a454e2244ea9452d26c14f825f69a3a944ed3546c50c5aca5e156ca27d2f18a314b94295b650a79ea934705caaca627c21a9d06315275b0abb195e10aa75e9555c8b5a7d8b4d44999514a8d966219649abc568ad49aac9f60b643246b109b489d6cd6c6ca9c569a420eaa365922d2c13655a57b28b2aeac92b7552d61465f29ef747978893040856c94d82ad11260b146292f9689360a953f29)
(br 177
(k 7 11 0x2b5829f0d232c65ca53a1826b182cb6caac42cda182ad0f660b2db2af27a0d665a529d07f60b6556256b4a243fa954e6314a2746cab422427479b3d35b2b94f8d9294172d923a25560acd358ad91225545c8695ea15b28907e615693f922a553a0c668d92b58a21662cb46587f62e154a2a23ea75092b2629475c8c5256b93db669aa3)
(k 8 12 0x14ac511252ae410d3a2e41348e896caac5c95b16c1a50ad95e8c914213e7f96b14568add94ae85af54aa70a8d7d579e8555b2554b3ab61745bd9510c54fcd45fd556c84fdfd0f62d1420c2758a9fb88bdaacf6b62957f17f29b041dabc8298221e575e86756b2c65883106ad5e98aa7a58358caad0bd3154aa70ad609a4304a7a3a3413aa5a5929315829fc1a4c51c5ad970b41862a7c65c2c649721e58a89b48b93145c98a7b14b97ca4b5a573d1871192fdee5f4705faa84eb65496297a2746d65c2e9a2b457b244d5b2b90b5a9e5e2d65f85af6621b24eb24cd31427d0b6285865ac5c2a94565925e89313f652b2c2c2d8b4dc1862d153d216948cb9e8a2c2c42d973db4a945af2e126c527c2f4fa49d970618a1b359649ed4e1969f28aad4ae174d15a42d96365920bea70eeafa970b5ecc726a3))))
(br 135
(k 8 14 0xbd1964f8cb1474dd96630a565a0ec632cbd51a7456851c14d5b3765e0d820cbc1cdd7a93025526c104aa4d829f25e5ce6226e46a4d82cb5685b28e9b17512b4d4fa0d721123048d49e0c51c306533726ecb318b9225076355b645589326c17b33d9d2625a58db2474bab441ae424a96d9ec6aba383ba4c4b5295686f1cc9755d8c20d5a2e5360eead49d4e6ecf08e14a56cb441d4e6e12fb2a8ea5165678292abdcceea502771aa53b92f4ba0ede14b2514b2da3d4d3651c5b0359dd2e16ca11673f9dd4a731122748909d4b6c6975683fcb4124ff0907196a754a834f86ca32232c123237c08cf24b7331a52ad26e14584d1e4a0a3c26cb539694b13f8394a95262254714184a5b291412ae9bd942bd1d4a0be4195cb1d0484a7d2f4bda423285a28596bb294e8b29e55190d3546c5)
(br 144
(k 8 11 0x1ed935fc5367a96e1c3068324d4f772e22befe9ea5b5713e4d9661dcc90c92b6ad3bb642bee70bab88315a2b5b217aad1b29f62dc42f6162b5b3554b8830c3d2e9ba3252b354d4f2f2e6b490b3169a28cb31660c8d452fc9dbd479714a54ca3a68a9c25678753cac2524b58b65b4a625c4cf2f617057ab6f66f26c19e94dfd5a4a4cfaae8d6626dab14e5b14e52d2c1a49fb88b28d946decabaff4baaa4c94862a26d2a3056dec27d8a5ed9fb9378cf4d85d6ab7bbbacf0616d4b2d29e92ba88bddc6b6c5041a9d7a60c56a4d82988c39cd7badb64418b61d457b24acab4e61ccc9ab8ad3259b0ba9555a93bdb3ea737)
(br 150
(br 149
(k 7 12 0x27a988c5598b30c74369d9ea72122830bb484953ec509b858b90e69f6299d826ac538514d953a0c558ee514d953d0c8793084d149ab654f6367d9c366229e8286d311a8cdc16ca3539855a70e0b32d96939d4f3e425859285393151e8c26ca71f94628ca72de7e8747)
(br 155
(k 7 10 0x54462cf41b357a9a7aad09bc18566cad9a9929cf969ab82f5b3771b2c1a5d5432a7aa286c8b362e5c6b29d3e1b3290d9a8a527719f4f3062f4cd53853b142653ab367cf506135b48bacd59ed912e67aaf3d143b48b5a86c4da53e2878528650f469ada6cb2956d8c98959a2856af458f4e5eb04a9856a0ec6cf4c5b218351d0c16c2b6b273a9e1ca4856a1577ba8ada1d8ed347)
(k 8 12 0x252bba95310b956b04528b96786788ca5d7a5cddc83aa93e052a53936096367d9c4c453acb19a287725db37719619eb9a0d5d5b4303ada58a11953da57a2e420d73690ff495285694ab9146bd98852536a517265ab4399269f60d1c6094a043815ac84a7aa56291914e60b64419962954f3d1830b169628a73154a2dec559877494b960e355a2649d0b4af54f290ad19582d915a29d7a274a733453af54b0baa802de7e86a7b4af450d73b4b1494943bb84fb14a354c0b6a7cfd0ed2a514e4670a5a6a60c39d48e51b16e6b315a316a61b3a367e8659b068f2f)))
(k 7 10 0xa1b2c5393f5b36453a4a29e52c91925a57a5ccb4d0db22f6526e7696285ceeeadb164a2eb6936653472d20d94dabc33d5e3053614aa3629dcb499e87b38a28cec10d9bf8b2a84d938842d94d941da68e0c641af42f67a628c512f3184296d06bdb4a94a398a2cb452c3695eaccb295e2168a6cb3d4f2b))))))
(br 130
(br 147
(k 8 12 0x13f3129ca6a0feb4acececb0594abacb5560ab4568b3aab4413b4facaad60c95273324a5968e4ec519654ee873d2ca9d834abe433364851d0c548a384cf596a716a287196482be32c9508a0d5457cf4a1ac64484692b4d57846aad831965b6420d475286d0cf93568930c9999ec5047b99850686d9418a0a4526a55389d087569121b2c9192a73dd34569434647b53cfc4267aa38f648509468ad07f9ea8e83a0a954627a96d344895b3b15b9aa7aa393d51e5b772c65696396899ab6774104ab2c93aa95558d0613a9311a275266f56d95662ba50d3b552b7354b45293f2835db0cf4576fe4ec9ddfd4dad95b2b7934ceab2104eec2b3849b21353f1ecb35a84d2541b566cb60c64908b2ace1248459c25460f659e04c90f659a7f195a92d11249ab48ca128d232b560c953ec5)
(br 144
(br 153
(k 8 12 0x364aa8c1bf9c462c942fec54f95a092a7d8a56dc46789f28d8ac93bddc24582495921d4c9688aaa4451b258a15ecd12e3bb044db142da4c64bbb3b9930c6cda7b3d5b5715a22498a6c1d489ab844d56caad60859d55a26c8988c992a6c57592d103ba4d8229ec1ab9792bf5715249d955e96ab59e30455eab5b1975ed3627eb613f2d53eef7162cdc4b434abd5a24a9686957ab59a2627d19a890989a55ead649551fc3b95b5b092ddc3d93f973b9374d8c956dc58aa7)
(k 8 12 0x14f87182166a74fdfcc9232d91255262232629ee755498c929a2128d27cad49d56ca14ecd8a74fa4eb6554adab4246aa9cacca88495935ed5b97b2997add4d9e14f1909328d3e28d92c56ccfc13ea3c196654e7e0cd56a25822f6931662cd838354ea219615a8949dc427d261cea64456755ad85696546dec2b6f6ade8c236f613924aadb2a35262a34b41e0c648735ed4b09b5ed5b311921cc39a4d5b3fb298713949deeb753678c909f2e2ada0cbba8f0665d4fa9b15b337))
(br 146
(k 8 12 0x14728e0b33fd6ec6ab94796b14678a9d1c2d59f63ac8b54f42b4a98a8e16c7612a69babb3e7337050e7aa3648ad939b2ab44b6a62148719ee747136324b1ce55b571432ccb1a8672648b9c64398b3b1ce55ab5678c11664fc2414736a4d8266dec5692e305375702fd1c2368e64a9e12a30ae93bb089f9ad6cb9d1e32b562cfc9c97301b51b4733a6c2ab5313f71ac9379cab5820653daa4137113d94ab5089648894e55acd53854ab233d1c2d67b390b5538c14db245493f96955606b24d4abd4e72ad67864d443c99a18c2844d4fe04c929a649e56a2cc5a9129f049a5a9f2cab583595258b33)
(k 7 11 0xa764cfc5ce7ecf1822744db067209553ad42af394a9395089504318ccaa953a7593330cf9e98a27e3666ec504cd669fcf435a673762d8d3e33c67cc6732d0b36284b982d99c828f7367ad416a9f628c50cf29d6a6cdde7a5cd4da3cd46794353ce67f19))))
(br 140
(br 102
(br 133
(k 7 10 0x2968350c43896dce8ecb077bb89fd8ce62b526af01ed6b4d5dcee0835a8cbb5d3465cfd0e2434f28625b77979dc5f4ba8c17a97a383dd365616b2d9f825d6b2da1896d2d430b516b2b3d94351d2f634193f25a4b68f7327f434994b4ac890a1a0e5e4b68e970b22f8a198c5f2497725b632bcfd46a7)
(br 158
(k 8 15 0x25b4728e8d025ceb7196a42b15045ce6a5ce8e4e53508f47e8856993932be4869a14725a3dcc9692e496cf43c49252e62acafb399c4d52253c8f56a5c2445369693097092370bcc6554c90c7472f94d2ba8ee615c4465ba11664d4c669b19a126a69a1a9eef3f1123d8a3acc448b5ce54759a345ad667b538a395ab318715683a6b642bc2f68e6915d1214683574489474759883324ae94d6cd8cf6a7bb89350c6cd8c566c6b3a096b0ad49d6cb1a873f0a33a89356922b358c9c9f843a193f15bb55184fd2d3ad5525273852b6aadad6612d4fce655726b30f61672d28f3f24a8d8a11610d2f4327e2b52ea36c84b53fb989fdcc765ac9fdcc92a312d4feaa25a9fdce8e127d1dae72b325a93851e84699fd0d4f2f)
(br 163
(k 8 13 0x2ac534478769755ab44fd56cb041a5c43ab5461a43fb2c49ef69359b1425e5a18b2d0c52ec97122cd1a1259fdce82cf05ab64c596893b0a58e7e5d2f64a24a4975669125319614b5252bdcc106892cd7a0835e96783498a2a2492accd327bb828e7f892ee92a8a3165aa12aa96841992a392c251a24a14725b9cfe82534ad909bdacc9681c4754b98e7e11b2d06351cfd67730cfa5e122d6bbe7e5b4397a9cb0858e86dfcee721434e676752730f8496106ce66c3739f8524c2cee7259146ad1470f9285381d54e29cad38e65469710f65b04a1b3c6144b9d4fe2739951ace5ab1)
(k 8 12 0xeead0ad49906a725e25e7e123494ee4eb32769c93b4e453cae8a162bb9dc972869d88d95a9e5a12e1acb353cfc53acf3badb3c9f88927295a090f4bd7728258b3cb699666d4324443ab54f3f9a93f49c7b0959c82867293d6943bba34369274e52b41146a1cbe9a33d2b4fc1ed4e67853cec28d4f2f4bcb43b8b531441ab52e4e4a0cec2d5472f53d36de4eca1a7f272761ee4e50e5f4d1874ba5e14e939fcd6b6d9))))
(br 98
(br 150
(k 8 13 0x50c4198259cbc0b567c94d21b4cf2cd0615a1066d5ca6c1cd8760a7ccf6712ba78a35ce7e24b2b2ca85a0c85cfccfb3a1cc392f4fca1a7f7727f879285c6ef4310bbb90f28cbd069705aab5660b94f95d2b5466d1434fb042d6b1a0d4658cb5997b19fd3e49aceca21ea30b350eaa13d59a7e75b1a7e53271774b9651fd6627ebba5cb316601d08a5a4cb99634ba8c9f93d59676b3c389d82d9256ab34f824f0e975689fa8ccf07f236cab395895e4c42e576328650e5e9718f5be56cf2c6978a6d9656b341a9c4ece659c20cbe53a5c59e76b35185991abbd3417b69c4daf0627eb2c9427f8753d2c9f89f4fdab2dacc2f8936594d04d92f712fe1cb3cfe4a730ae24a5f9f8750594695d660ea5f0b5a5f873aa9d2ea3b9892cfc29ecba68b3ddcb8cfe4a4129e12f714fe4a75b18c125c67d2ea30754bd8e8747)
(br 162
(k 8 13 0xcf53a0c9da4e93050ad4da9e82ce4f6724e29e77215693d13549d3b87d34a712e50d3b67ab4cf75146448a34bd8cae89b04a94c9a4949536a7e9a28f27599270934f9349dc944f926cb56b0429cba15b9dc9429f272b468a3c945554f3b9e82177751a5cb35ec2488a7656d3b15a88a775515b4eeaa95acc66d92aa8a795a8f2613556e355514f2b31a2f73749a1853ca5252cf494eec60f6a714e29e576f2bf3d155c3d6c9a8cdedc5ed26b392d1ee73f)
(k 8 14 0x49d3f127b2d7424c9751e7e126b30adc097b2d6ba9f93b049d8a4d1e7e27ebad24aa83045a95b2828e8e4b924c1a4e351a2b7634fd7a50d3f2b649965a489fa8d7b47aec24a48934ad3bb288313f5692f4feaab327e93adc84a6867d96ba27c976c98d173c3972bad355d147518ad196a3975addcd2629d81a1b667e14baaa76879e42b6b73f909475942e87d598494db6558d741479796297428b327f4756e4abd84cd433828c29f2683a6d8db253575494b48adc0a844d6b694c445cd2629cb525e8632c3e8f6a751b667e49d3b0c3dc4679ddd41b265a8c56ee2aaa4f2614f5f17753a4b4db9cfe42146a724e127bba7ea392d8c93897a1aeb552d227e49c4935525322b67f15de1a7ea392d1e133d)))
(br 94
(k 8 14 0xb9a9a97ad450cd25a4a397c245867e84ac52910f4fd564fd4656d470a3cfd566d33e33a5d5a2565f10a4188556a5d4ed927e08344a168a2154529a1d67ea384827ea33aa1f0958814eb5aecfc27e8942d1652514a1aba51e8b0925f2185c944bd2e12e672b44a27e5f17350e5e970792d64ab33a84fd46a132cb31432ba3c98966a714e5095a975882872f4b8a3142b559a9c25ed2214c1a395a87ac65213f49ab4588a3cc456a5ceaa3286438a3a3b2c2873f2f82c9d4ad27ea3a4ca395aa328697875a3a0d2ea7858756444ba0c4595e14f594eb3151ae4aa92b2f94d20c32ab52ea76ccb4a389fc2cb1569713264214ec90539246d4b8a751d1e1229a9ac844861745488932c4445473267e24c1564e83598a39d4834ba9d6a0ce8b25c2552ea3093ad92aaf045946c92f897a2d1220c4fcce4eed6ad4ba9db33d)
(k 8 12 0x4ec44b2c4fd968599f2110f94843f06936789751e16c109aa2cda2cca389fa2db251ca3d3443cfe166d658439b449b644ed26a196297678a3c2ccf2ca25e94dd465973656cd744952f2160cb42e8f620d433683ea7ab16882bcfc286ad9c89387d94b16784454e7b15a588ad28e9b85b0450c2ce77879ca1e09353acc2d8b339dccc9d0e7ecf929654fc10e9ba19471364fd35066d083b18534fa83519ec0e28d6c925498d928f0b24b4309dd9cee934d966286d95cb0405346a4e4a2869724d0624a9320d4214746aad722ce2368f2b147b9a769327e1264190f2624c8310777a5d0d4e28f7314e16565a3cec1d54ea3935236cb2b59b3e5ab5))))
(br 136
(br 102
(k 8 13 0x216d113287b1462a72879394dc5393343d8b49a293f2849fb244ff0f399ecbc998c5679332a2a4a84d116613b3312b3f53b169a2bc3649ba42c55395e7b14e0e2a7aeacc2744de6763426cacf051dcd4e146a78580f6a751d2c28d4f09b2cfe7b2b21e4dd2ba88b299e59cac9ca56a19e9370cf5ac3c59834ae33f16934b3cb353cad8b2d19e42ccf3161e33c2675b2c21533328e7b3f3d8834cd9ea76484dd42cf3149095f4de6627a64a8c57c64dccf7339f899dcd5d5992126f3367a9e5725)
(br 98
(br 150
(k 8 13 0x4ea05660a73d9dd2f371339b961928b39e93f24bad4093f0c1a98d653cdf0a253379a9812673f12529e7e59cf42e4d9b28b31b33f9e81b8584eb979fdde6737b8a7c67a763645ada4cf2cc25d66c19b85cf36a3304092a75aace5e484c15a425ea7590972154f0916a5bd0b51b667e2a62cc7aa2cdc29d53275672f4181730b5a94f3f0716c9329726e5cb049b92f3f85b4982dad49d53acd3f550b9b0a4a1dc6c8d9bbad52e4a4b967991494b960c3c518a9ae439a7c5989ec264a7706d5ca7e67a1ece0b931ccc99a7c6ca7ea308d2771215d02b39b85971e595b3670d228ee33f0814e8b4ad4d2cf0c23f83fae56a4eacd4f2b)
(k 8 13 0x1332aa87d941b5b229ab54ba7c5e83453f3ea753e2f6aa87cbc998b384cac87825d0abdaac849f841e5d2e55549538a7c3d3fb385998349173a48b3cea7459db4518a34b966bd97853d2429e7f550b346db454e76a7d345cca4d3d46bd90d1429d6a48992244b5366aa28a6cd8e52366561b39127ec9137a8cae664fd2f0a333c28c91b9acd4f2b8483ecfcb984267f554bacc42c329f53216461194a28fe4b9251a4a4c912e8d48a9c4dd2b9492b6c853a964dd373f64ad6433d2524697a2a34d0612353dba93d536a333018a7efa536a29489564cfd6a11a9b12e4f86d4dad44992b99acd822349f8c1aa955234b3490c159a242e6a34287d5a860a7c9b46ae44fd6a2d53e2d54e14546c99084fc8327d2eb30853e93f1ac9746a9c4fd464baf61325))
(k 8 14 0x2c2989b43d8ce9d30b4d27212e9f9489ca573312e2627b0e297b293110638a5d3f294eb4443d213d95d2573d0cfd70fa7504bca55d3e9314e9312635d4f44214f2b3a9ec4cd3a45b2b3c4f90faca5285827a4399933a6a6228c11a43262196ee9b3dcce7ea76493f1333b89fa9e575d0f629ca1256b9326ca4ce174d07d255933d67c9495841a7cda26d0f4aeaa2672b1353a8bf559f826c9f41d4c3d8ea4fa8c95cce624949bae5821f426e8326243cacfaa707b598b34e4ea87825ec7374ad06a112b99858e56a74183d9d48359ae59f2d266172d9a985cb665e4ac53ccc5c54f0b2564ad0b98a8442a6a217312ceaab99684fd4d54e56a70b356d4f290a743e6695c2e4a13741d8c3a923550cb0a75197e7e29cd99887314f330d953c8512c9089578a35096606344cfc96cc4185464e96ab353cae7abd)))
(br 132
(br 98
(br 146
(k 8 14 0x2ca4fcec9394f2b09a0ee9f07346a6d4a4ac46d1d6624c21927434a4a1c2f26c10e6a9947326763269b29e56cf12e27a97539612261e12ea728e861677b07325a5392ea3a3dcc51d0e5e29c9e893a38be27b5d3ba8cc109ed7547b1ace4f77147598a3a4c51d3e53b093b287975ccee33c9712f41acc11b5dcfa7d120cf4b853a84ff473267b5b14e54424c8546a5b6527a4b557a98a374411aa32b94e4baccabb1b35b9d1cea50ca72cca387b5394729ceaa39584864e58e8ec125ca3a8d3e0a5518c5933f)
(br 150
(k 7 10 0x2ae9fd549fa9ea190650c27ecf3baa897da53fa3ca4524b28cb55c29632cb55b08832bb55166a4a7f479ec9c1830bb6947a4853927a4a94c1a1851d9c42e922cd4f27b0cac588a3bb99e608a3d544183ba8ca3a0eab910499de9ecb19e59f4a2e72f8585ba3d254b0f)
(k 8 12 0x18554d73165b384ea945254a9f0955254aa319e52a9e172b052976ba25c328ced2492a70b360d7410a6553db51a174855ec8414e52976ba5e46d2cad14e89db3a5d14e855eca45397a51e922f52f0c953a8f3b2aa4eec6a3d9c0cb48ab761b1cfcb695d2f54f2b94812712baea5554ae4208932546256aada4e24a6ea56d5703ea8ed769b0d741325aec2a35293f286a553b6434668ec36909359d6eba2ccdc8cea5a4a7f4793cf452a562fe9f14b0f27f55908adb62851679d16d42b3b43167b18b1a3a1f75948a74fc58c274e29f418a3dd5264ac615073d51a94ad93dba85e9f493a3ace4f35)))
(br 102
(k 7 11 0xa353cf451e6a958a3d265b0f09fd552b9e90b68c8496aaa08953d1c5392a106a550b669268858926af15e25546a115620eaa28e72cb177a19633d9471d495555121b34317a8324d4aa72aa959654be724e71227275152448b19c5394ea0eba4ac5f14626a9e8eb39ec9c59a1e1279c93987b2e162bc9320c9d94795acd9e51c20d667f09eace57211472ce562cd060f73f64a8d4f25)
(k 8 12 0x2149385b044f94e25e51a1f67948b395d54caed96af4313dc993db1c9e16cb1362a7571966714e54cae48562750e6c99f86599c15ea61ccb3589d446873a9b267626c3facc9fd1ca795b3c2964e25687ac5a225694d865a2ce830a31a8a3ae9b2216cb2cd232705397e7e1a26cca485ac72752b2456d43978a32cc268cea793d1c4bd4a14ea5127122d2a494ea5b0cae7a25e89023c44a5d67473aa1eb112e146c943d970b09f842a4cce89a3852b2459a7f2b0921251656d3f5488920d0b47a2a4232451ee72b106971060f27520e56b351a9e4abd)))
(br 133
(k 8 13 0xc93e912a706724d5ed12521b59210d652629fd1552ad2560c952af4a7ab467ba8ab8aaa4eb695e4e7e12f5329e9360849e4d6b177338949564f7514628d96555273f9eb144fe9e958adabc5391629d5f874feaa4fcc16282cb6410b5944841a25b355056d552b9f982c515b57b469a14ebd0715693953a4c9fb2c4e5a22667328cab94e9356abe7acd18a053cfd53712eea596b9fcc55a5ce1e4cc30f9315bbba9854f2eada6aaf3f136568a7cb852b14a7041dbcee56a5f4615b5799825d8a73b9cbeaa14dc3a9e572d30e146a7af98b09babdce5e14a214a5ada9c2b54eab856d153dada4c4c58bc982b4eea5c1815b4552e0eaea393897a9c64ddc15e2e39796ab6ef5303055aaf939811fd7153d7c9c89b6492d25eaf12ec156d5e6725)
(k 8 11 0x3444c66a224b992af42c57a96ca456861eaa2f662ad106b99a82d506b909ba4d8222c9713749b06aa98ab65ad91725684948dc1ab52626c4d84b8ef3749ab6a6cf13e2df2d4ed2e113652a296a7d0626e7715a8329e10677bb95b9ba7c678ab9dcaba5ede9ba988926e46b043c927a08d946a945e5932b9573bac41dc89528a9d048d56b3c4dcee43a6c419273b86ca4b539ba7d2629a7904dd2f6b96ca41dca7a77734bd4546c5)))))))
(br 134
(br 104
(br 155
(br 129
(br 77
(br 83
(k 7 10 0x4148d13a244ceab046a4556b920a25e91b88468f34d41422852da4f646a5e8ec5094a9e7b3a83dd6d1a0eb4d121a3c15113c88d2f6a19d53a1a4369d46303f233593a9ed5eb509190890e2c5adc4a2e6eb60720eb7b29c868e0ea14b8329c843c93a534a616a7bb8c96664845a4f6b59485aca4ab156a6edc99139244ce2d70aa1da62ac9)
(br 75
(k 7 11 0x153204a5192449b2690ea5c58ad518a22ac911ac5568892755e0f687d3d690d53a91a274f64b5a90c112abc48c518b898c834e2652224d9046ab58b75908ad2d4182b594a244552922a745ab64204a5228a56ab143636412e978715a6088936494a756b5b21d1c569121ecab2b53a1aa44abc324f69d5a88d29e9d11ad96083dad4a51aa46ab58b33)
(k 8 13 0x17c2e45e1124e90d5e2d4891825ab641e4c1568c15ab14bf47192558863549d31856b0455ae51e2e4b521e56b04bf3327229b195686ac559208b5ca0c3551657b244a486b51412b27b94a744c8d246b644e95a03e83b89858781ed92b529a94ab486c5ad85ab6425245236869d03dad5924961e14434ca52156b16661424152223425305158764cd29afa855ac122a0b24694b554e8910949a6bead60ad5267711a365566483ac54d9129449b36922a4ee0c5684cae506364c546887a7592430f2295061aa15ed53a93b15315921bad85295ac9252890ab3262a94a741828d55b64a28c99894ac5a388d046a7582ab0895781d6b62628aae6f60f715bb92c46e0d3ac999825246ab60a2b4a51b28d55b052667)))
(br 83
(k 8 14 0x496eeab15b9982f68f7f496a28d1512be9a141c6864acb314bd4d506ee638a83b9735b2aab290b151924b8af5ada432ad22c6dfd94b1d071a1552d3635acbe966394d0c0b36330a274455212fa5d92534b1cbd238b14a0dd23433185f12e67052a5ccead29a143a8a5cce3ca45261e4672b21d9212d49dadb24f62628a9a4a1897a652e910515432ac552e252a199ca6d45223253aa541b14579872bd222bca3849ad6735b3d99b2cb7f5dca8849ad4b37b17a2f4b52a98b5b16a15b471eeef4b989770f77b2522f6ca28fa312283bbd8c2b8b5348b2dfd63163a3aa37748d0c17d7a2f45694d48b15263d8bbd0d075b4b87b2eecb0f25328363272a6d6c948c9536ee2d2bdb28b9a0d0e2b19)
(k 7 10 0x232470a1c54d24688d4e99c318be14abd33a4c448a5af5892328d6c860a24a191ad99988d0bf98c8d08d56ebd826749a3c4b8ab1564b98e8624e3213331d0c324a69eeb71922412f33a1a74eeaf02626da398e8629b77596322ac31a53432353a2b48f11a11a67a3aadb2cb)))
(br 153
(br 77
(br 87
(k 7 11 0x4a42e44ba45924984c922c953b54086750f2cf64845592754b825866cf50ab4678b3409251d5562527503d92d6681508a2a8433a872504962b65228f67564a746c87b23a88a9cd907b53989544b4c94ce933481e4ce936a89d11153df44e87b44c9592534273716a9398e9212fb3964e045a662a8dcc4f8219df3757067449664e56956ef61ec8929b2b19b3d9ab39afc44eab5)
(br 96
(k 8 12 0x2836914a6ace446932506d217c27ee28e9dc5a5565e4a3da56a6749dcc468ad4b81e4ceab4983551212662a94d3690da1ccba0da49528c507749ab4d32950d9427c8e2852e11a4e87966c732f24349ad42b63b5cd2613e3b2744a7369339a849c856ca736973bd5c17cce2849718a679594516b392e63a24c0b49323b3b9cd42c54fc4427d6a5585596b290a28be932ad6b1d349024c89f13e85112475260d2854fad60a07d95d345a9458ece44f89c97e3b2127229b1d2fc451ad9)
(k 8 13 0x88b65728d19e6cab450642c5092a4ee66c84752677ab8a6afb5f88ad42d4ea429422ac8511a62ad6222d5b212e3655ac52e457c4acd264b14938887517346a5c474eb316cad4ce23ab52be5560a47557214e4909b229c98b656b113cdd4648d98e8c929a8ed5c8eb66722d4142b3cda3b570a164d965224d0f12e1cd290ba868212e33ad4172755ac7449457cf6755ab245c8b3a28af975516f6752856b3988a743652e2754a1414ece449dcc4f8a11a479b48c1af6a194d942767225d222ad3f5759972415291b38102256933d1d266cdcc39b36245393b8599a4d9086934fd5d6b51)))
(br 89
(k 8 13 0x283692cb29111b88933184490247578b2d45292ac9c60b14888b2aae93a190593965077b1d5c3360a24d5727097ab8b525e22c5c690ca0a220c190d956b2a257d345dc46f206938abc18b7f90b04a1925388ab126c1469e6d22d5723049d16a46d443b84e9133946a8405ed6d3ab538abc24b51388398bb5e88949d451b7318a23490da5125cd9462945176c146c442e286b525c4b9276523a19a9f62a4f1121ddca08c5888bd43cbb27ea22874155ca2c449089f2eea227eaf894c8244eeb55c8c4b55652a6171c1c9e9a51c6294546d36e606946a5ca1b2d4450e2a1c48d8b8bbd44c59e8cf2af5f90d044b8ea31440c9d3e2d57711b480f64f9dd6a0c6690b69f4bd5cad8b69c4c54b8614aa9f50d965285)
(br 83
(k 8 12 0x2ac49d6c5e98a5091555890a535182ee418d6a4953a9091d24b27236725349cc9d2ba8895d44b8aa62e69abd4149ca631d6c8bb0f649b1449c9d424ac244496d29322ac915f3491da2a5cc743091318b50eac9338b549c9d5f81143496a224494c9cc5c6882b46d91434babc8649ccfd0d212ea4ae9b51a58712345d8a6a10f623448b15269742d945c8a6cac2ad735bb69310b598d2c4e89357d145c86357d364e1a44c6e2a284296a7bad954a28b56785a897669eeb7632758b11)
(br 71
(k 8 13 0x971264fa823649324b73bb939a5aac365560ceab4981729d57b24528949a4d928a9d57a5c36444a5d7aab31d0c2edb22acf24e855d7f460bba8b64909b279111545760be33aad262a3056cb045d8d93c93a591762edb22b6bb2e53a13949849aece75b05de5ea2afdcc4fa3b436085eee30545257390bb60c85430d9558c15dd46961a45db64b942a3415456b0417bb90a0c27b0913b96c428851b9cc0510dd42c139ab4a5a953e0dc5097c931921b35b0b467bb8a1429cd76c5)
(k 8 13 0xa8ab68d0c61443b39b14c4898ddd5a5dc5adfd4b430a16088d4757a0d2b53171a16a590c55ac741a686adbba4c5c894b656a2d493a181cd82d9182934686cad45a9326c9cc5aa4e4e10c4a5822196c428a294a60944415292a899c6e148293294e6eb60c128e5ee67312e2442c9cd422962182b339a56a9362a7c24a94e15175a97356d2e0a0a756a24a9d64833d824518d5dd9f1d312694b98e8636489032512a527ca6156b6731926c8c94e98e4eaf)))))
(br 161
(br 138
(k 8 13 0x1175370228a6ca5c57b26cb9f1326797594d5c2cd3e4b85793eb5c181a702b2e7d4e119ba95e93a9f865b11916994b26ca19e3b9362f50697326ae8b17ab9a721668f568912744e82f6ee6333a9c52a6c569419c84a52256b06aeb9a4d6a0bd528ee2b536cf17aa71815954e93165a3aaa54449b05222cb5b17b4724d5ab34b92950432e83551973908f5e849d06e615a365228f262a89d6cb47558b506d45b2c55cc77564deccaa72356a22d29119e538cf57d66b50c967b2e820b4af77f351771665a506d5a3d4432e8e1926320d9e16b895a4caabf1949d06e61bf418c4d6c626b7bf4fca44a6fa0ab6798badc6989157699ad06ae1172f4d3692ac5586364d042cce24bcc1318369226f157b4cd5560b9569bd93290558c994a2c949d55a1e54524494a6ad95ec66cb63)
(k 7 12 0x11d554bba3245c8bdecd9a8e046c84de0d4130652d3626e835b94d5c2089d2bcea0a120b06521834ba89711b339534189a2a2d9e6cd64536bb51c0833eb351175568bae0d313225d72ecd9a32ab9716d20e6f12c1d6d3e8eca6ae232852323aa0a9f0c95453a26d82cf17a19e59d83198e81371d60c6460d460ad91756c52212215aa1b4905822855b66841b3c2ac82c16cca6cb27))
(br 169
(br 147
(k 8 14 0x305314842ed8220c9b0d293197c3d6642cf07320cae1050eac3d66eb2114d21f753a8cdb254a15c8d5ace70212615e731928bacc86ca13941af459a4c64abc10a8d90d9441967115d8bac8461d252b264dd643650da3256a90c458b5b0baa9b69b289b21eb3ab844a0c2469a24571306ca1bd71abacd76106b521f812421a4acc961f65039acc6fd42832bd5d9f5108299d4e11abd99d36274990b52855e770b5306b667a6ce655ca8d34538cb29d1a304672a2a74dad49cb4619f5130762a1498a69b4c3ac6b28c3ae34da88bbada242b8b953b3d06d91aa2f43782b55e754db26ca3175717a79081abad6a25c4181cdd6f5657b266315)
(br 138
(k 7 10 0x2ae2957b0f17a5a52e17b8955d6b2517a4b96a2d357a08bca5cab352823668e18277678b34b84e95acb242af64892aaf5f2724e54a64d34534e6bd94d1277bb9aae4d54dd59d56a9b0546f2b49e52e6488f0475da0ca88574bacc1677b4ba4ee6282512f423852b3d2e991aa5e897a5d277916319ecbdc52e5461f690eec9ab9b2c5)
(k 8 13 0x1252b6928d92af25a8a34049ad63ad9bd98116ad9496a29b28219ed99c8cf0cf9add46cce4414aca842ceb2bd5d82e44b8516a58d3b5967c96a30f19e33d2e2bed514ebd5a867c3d47828bd414b2b3cba95560b646c860a4d9f5f0b95d842d959e10a6ceac30577730b4e2eb365ba9055cc2b2cfd0d96feabd451a2cb4703aad6be4c95b3060ad90a65997b15a3bcd8baa342e51b51ac8a749b3d365941e5222ccb2c3d7b2ad6c564acdd6e7510cf4d95b33d0617b5117a7959e1c828a25e4d9cd8995989919a55ea37928f69136d949b058b21)))
(br 165
(k 8 12 0x32c9aae636597472ec6c94a545199ca9c25f75879754868e11c33aa3215d8a727229d2f7725e9c85ec6452c9d4e5dda4466720d98cce76693d6ec64746cc64468d98ec9c2ec2d5b29b316da1176cce6a26c5110a2a3762abd6c6c965a8d364e891659385948b294e98a29b6553a970683252b684dca6a21b2c18c89cd6caba94bfa22364a891d62ca4eec19085d99ca6a229b1829086ca52c14f9dc16a6cc757fa6a9e4e159c0dfc60c4452929a88b8a3b810b56cc463339b184668f2f55ca8867a3dfee693)
(br 173
(br 89
(br 177
(k 7 10 0xab91a9d05664b5146b3c22f29253574297ac502d653574298950425eaf2912e559a8a0dcca089394d5d8a13d506e6b2cbe33152ee2b351468a0e05118cce49aab24e702185c1e24143a70553eefd3f29ab824eaf29b28cf4a42d6aa4a6ae814162327)
(br 185
(k 6 11 0x1e415ce72b51c18ac15453255c8caf5052baec0b549a6cc5464bbc68b4aec5dd5c0de97cf9777bb894511e2b84997c574bdee8f1504be33150735eb143616a4e9cd9e28446af5770f)
(br 209
(k 7 10 0x2722eeb327464454bb6aabc568679cc1be72bbac98a4be32bd2521aa5ed1e324a4bac661e07949b14bac66436524e90a7224e7d0fa3153949d269d13e5db0653570d52ae9fb8aaa2ee420a18caee7311)
(k 8 12 0xc54558726b5749c3146e418316eb6555cef0f22e2e290b1446b3eb22572788915243872eb0f09d22a5733cfaacc9eca4e446843e52c54f944948ae679f6ae732324455790a1e3145acd45611a3557a57d641cd3e27c948dcde284af5711b11232b8b1a06e37a7e1f6593aec2ecfa4e54749887985cca371253415d7711bb8c12ae88984af6a8a6a2b71554abc3ecb7b15762887d5c93e653a25d5e24c87c541dd3e0ef5787b1582464c54d42ae779ca1e9b18a8aa564a67232c3bd5e1e43d589b0abd461e5444babceb152728a84dc3d2794a742f511c2887d5ca2c5083939512761ecf39894c954d0df39126910cf9cacaad1aa67c3ef7b3))))
(br 177
(k 8 11 0x26a62a331511a5de333912e26a2f64e5524e9c9c55e4a48a9054a582d914a3064e55e2ac54f9dc23caa49c559c48d4e9156c85595f2767b2c4951a2838108d6cc46322728f1dc539566545697b6927ad98c9c45a8c0a9d2ec58a8570ca2ace2672f2888ab30288ad4ce595112fa9c3891a2d54e13ac52d4c14f9de4e932a28c8970d933aae1e2e3199c846d44c54646292927b199784b8972acd4c5abc54469414463339d99593649c85a95d9f81041c4866ca24488552a7e53571b29c85a95d9f112aa183dfa6b29abd964e83)
(k 8 12 0x196545365ac5416a2d4ee734d947629554e54746c8426d568c84d9654451b5551e42136d52228d9cdec468c5478cb2b80e6a16096a9b0561224955a734de6c62894b04e69f3bd5c608b524ac139845dc45654dc0a2339538af15a6a8734fdc4356f6234e7394dc9c27d3a1dca683fc393aa7938baad444a2a7911a9d4d8364ceab0ad2894a9f04eab45291a4fad4ee544659b3872226cc9cce9b3986713a1549d6795c4489ca759e8d5d8bb11a192b94d9dc3670e2f51115b6593a9cab81faae552364e5745a0c57aae314bbc693111b45a3855aec35667af8672b4bbb888caaccb0b533a6e8f7b8a8a8c84284af0f4194728e930778292b51c934db1460af6bb0c51922d5269b4671a5ec5a68357b89191961266725d377ba3c542d53651c19ecb21629875d6321975da4b59a8c3ce773)))
(k 8 10 0x53d4421a743c88890d3a596a2892321b2434d96523a1beca56512d993d34595761ab53d9cac96cb3aee4ecf0bbb4867d442b3515d8e76987dcc0ab938b2a5e1e3650fd0a0d9e1b2cb1b26795e4789ea53395398c448bfa5d9e4f5199c867b64cb93a0ed363159c1a1e272b543ec621e9d48443d76c1d0867ad727a68b2ead5f0d553a4f6b24eafa8f831962759e3135193a73631595d8216b35113acf87dced2b3)))))))
(br 149
(br 135
(k 8 13 0x55af4ad96394831d8d9ecb0ab5ea52304cf9ab6418aa12f6d20e6a12f6b6213530e61accf41a842a28909d46b3d7647af6ce8715b0d663b1854652d99986ab14349032928412d321feb62faf56697063b18596a2ad86c9728d67aec366b667d8c6c8c54d8bfa5d9f73418ab1768f15b50a6e6657c5172617fa8ca4cfb4d8c5a6825068b5b16356d9e2675f07f67d8ca0a8b5bb288d1555466acfb9a84316a2a2899d44a28cfa89a6ca27b5916356e8b651691384eda42735469aabd19ecb59c5c2ce126a884a354a1096295367cd4398cf2950611a52b3d67655082b7656795156cac8facfa9aec678a9ab79d1424ed94de24b6554cfeb35e89a84715f469fd66cf658bd04dccd8226d3967cd5b327)
(br 140
(k 8 14 0x1671114f872c76717b5115146943b7b3c20d35b196361d4f0b19e1674466b5b536c62d335a1b6433947678d912f872a2c386cb2e9a0c1b2af4d51aa5928a85bfd1c4b9872fe16a5dd34f64bd468e83b985dd1c0c3d47274742a9d6721262598acda45a72743b2859a84b495ed518229d66bd5d820ca7b4b541668553af41d94e4c506a1628bd28eb36785392e67831d8c5cd0d828d02faad1a67c74305561748553af5b3090f22a34551d9e594c1b184c54ec507f0b58eaad82d90a72cb67c9b3e8664cb18c3a0eb6a3aec8eaca2f51acf0aca868353b156727)
(br 100
(k 8 12 0x2d41cd6a52d694e8b2dd54ba1cc45394b24a9b0ea92c44a5a83454e85c89a9d112af2be9395f50527c097a2635f13649e97752636988a9d6b330bdad94314e8598d5e2f4cb26229d7a33d96550894d84d94c61ed26353abd6a354cb2a649e6711053ad6222d57a8919e2ab2785888df667793c95b24e2f4cb92da4af9672bca1c0883889bc4cc99e055e50dab1cd960ff552d6229b2be59d31a1d2d3b3919e266cf4c6be16f53ad56532c555611beeabd3c899a9c11e8f0b19e39a672757c84af8e6173a5b144baf4cb4195350ca9850b16435f989272435f67892a74bb0e692973495065d8b2a0d4ec5092aad3acb067a6ea633ea50c69da1abc2f8c524a9d5284a547a1a9cc54b95313a8367af6d309)
(br 90
(br 165
(k 7 12 0x12751cb3a4f4305f8b84717e4f3325226db2cb05cd4527a692751c578bda8cc46ad36a629b27a19350a75f0d5afcc54d16f6cd1c529512238f2bca6222444afb4b54c72799a9ca886597fb9d468e0f233d370e45c4f43654e3fd46c6c1d34b3cc45454e1fec75b9c86d2224451a3663a892964e83)
(k 8 12 0xcba5cb785bc3885e1ea65448559a9c08f0bb9d1c26b6333a2e1639ad9c3666a2c6a785e1ed21aa59aa78715f9ea6b63a696314f872a6b1d9eb739182a18566c73d23ab8d471e13d55ab7632a72126a56e9b3926b51c08d921654d63adce623270949d55e25c9aa9a8d6c8bd15b4e62f8105cc5ea3735982ad1a5b2bcba82169b75544b649d5f812be53569cb95f93e3d4f330b34b95325c57c87a9a9f0e32773a385520453881c0abc53ace14e8bb3d1a19f6745d02cb19e54e17119c96945cb4dcc8b9362fe9708e297035f51d4eaf04b4495f5395f2ec5cab69b8bc466741))
(k 8 12 0x58c85d4c6794f672531712e32b69a38b4d1d061cc6294f87169b9d1ea610a4dd1d67212b6b7afe25c0cd8a59d7d4e5fc5a6db73a3825cbb598bf6d062a3c9b1d8bf5b8bccc32cfe5d92724e65d354e0cb219fc988a6d943669b3d93a9e864749d1966ca344e8909955507f455ea2407f5ea9e873113909c914cecb4ea950627493b64b90a8e3ccdd7e2e8f2a2afa8e27498dd419d7b5193a9e662a22be53634844e94e29ebe5cc276e6afa38bfada4d19e5f09d9ac442b7514e99aaf8bcce82ab)))))
(br 101
(br 161
(br 129
(k 8 13 0xaac565eab0c95c9193655a20c41c5415b15649395ac2d360a55a86f64c2c318decf5791552ca8897a44246d27f8aaad4f7719e4d856b3e0a0753fa74ad22a9b19eaf648cf19e4c62a45652c912967c14ce21667c74859414e4a0d8d9f2522a8590b1386f20eb620d5f67ca50e151828456f725a0aac4c67a0c618f1a2aa96534b53d9c19f312622ad9f3d8e9410ee43b3c64c2e4a09d2b5925a9dc8aa1620eb667a1e53570ad33936479630c98acc52fb98294cfa0ca6be2832f15198c644c4414ce43b05b24c4a5538cdce59f1d15597860c163a122274ff8da0ca55747)
(br 147
(k 8 12 0x11529cada524a55b17a7f8a99e15b17a7f94c54cf0bfa4ec6b5aa8b51635ab3cd982810e531533c8491509327e2a75b1f0e32830cf239091a4c613e9d21929234366a294c7429d4a12f3aca62a67b26aa54431269067b1a356acf11d5aca42d59e23582d9828af11a7f21c3f97b6c97b6791c305b37f0f2b18669b4ce22a669b4cf3187f33486334bba129159a9e32ab2e2414b523b654a5825341554a21ca441b66b60acd34da0ed82d914a2acb5609650ef2fadca5262d40774d9e9b42ae121225a98d5b64c978865b94a954f4b)
(k 7 11 0xab8ca96a719224cc9949b317129ab8b62ee49d7c52a0ec609160d04506529d11d1274b60b649e894aa249aaef6cf8bce453866a6467a962e19baba5f2917dab86714e49a440c76349820d8d934ea0d4b415a8abca4cd87f5590b3195716d6345d2f41da42d32516f41cbf324a52fb1d05920b6c9856a0ec653ddcb9d1c18c930ad3aa0ec6163bbaad4e2c6a7a3cbe3315)))
(br 147
(br 169
(k 6 11 0xa2a738f24256e738118285c444c5676cd2c678a2c54cf2d85bb490bafa9655459d9f5f3996942c14a6745b3d06c929628f5128e64cc59e33c2ab05b305)
(br 177
(k 8 11 0x9cd7c83147b4abe45506c928e5293d3054728e2ac245578552a9cc651d3d212244b594a940e267559b2c149d2c6083e048a9e326b0be08719539fc51cd236482b3d1a732968c8a3c654b348a79786097ca7135b3891538432f99d1a935588aab4bbacaab05f55d1c4a4be1fc5f09c779eace1e15c67046aacce41515082a4ccea51bd9c2164f43810d5641526a533dfc8aa1615d2f42caa2cc33aacfe05599d6acf19ed94697c4f5358a833a74935286bd272912715599dd075b)
(k 7 10 0xb548833c1446c655a21646ad4664644eab4a8ad506305191822b68e8c9a429d19a3833a6ca8cd6aa8d55d6c2b6ca4f63a2d49f98884cf48eca54a05e99d572960d2c15a182938cd96be2530514f19558b292f94a74398fecf8780ae5f39a0ccb8bf0fd18544796794f0528e4697155547b2c644a50909f234869d9e81e59e5fa3c3f26b3)))
(k 8 14 0x5444d6c657d5158cce2bf03abca4305318183fc76eeb3b64ad8a5306422e214b21afd056a4e40af5d6d37398c545e84740ebf216484699c9cd8c16531bdab7030bd2d22d69b358a818293bfd053190dce322526ca0c17a8f9884dc741fd1e0b53fded3729098b6445b3e3a17155d441729d2aef69b9499ecf0323208f8ca0cb38a54789488d13aa59cae41fab5370333d6e1f4713d00cce67798dcd364566a20cb3017e63734dc568e17384cd5293649ca4e97170adcd50bcb85cd265f10bb1aa609b87c0ece03fa6e06d90c981c541fcaf81c2ee647a388aa1703037a4c8aa1683b1d6c43db224d038aa17731738595b09cd8eb79b5ceaa4a6964550b649035cd5b87d5c58d2613703aa90b6490387d9cee14798d2c5a95646db50b10b81885c0eaa2b285c0e836709ca8f7b0433f9276355d6d4f2f)))
(br 161
(br 83
(br 129
(br 163
(k 7 11 0x4c48b575392aa82dd44a6d21b63309232193152d2a8c66629788f1d45d509b4aa2506c79394e6c2a90546455628b1aea555a8a8d55051318c9a57a4c52908eca56b550b5ccd0494c144e7324e61319e1905126572628e9554154194a0f3697262aa9634cd31a0884aab2f2a231b15b1d06525755114a47d04aeaa3058e828315b1ca539212a8cc632ab)
(k 8 12 0x23b7f23a33d53929412839b9795523a546530511d9891d94c66fe9722a99b3642541bd898c7499c969e4952919e466631dbfaac8c91d829752d3096485362b250b1e6e5f2909d10b635ad0492a530526256cda1659e1638aca42f5164896b31cdc650624a94c1454537410b1ca62a2e59e2d4bd98c65564c43669a1b21fd6b3d544364b64331a6c89e631d05add50916a5198985594a8c1512154c2c750b5954b29a5d9ca6a7298aaa2624cd57931925ba088ab254127242592664a6dd55b318c86c905a8cc42d4a5a5aa3392a22a25ba09314e551a5cce3a4e4102bd2962b0915942593550ab0b955a9455b262b414164b77))
(br 147
(k 8 12 0x8ae0414e136522a5456b554649495152a6305052a2b0913a5ae744ea13655e813aa53faf4c09636cad6aa5d4c784299ebd2cecb51828b29b41b24394c5445b3c60460565bb96c2157a43848b3b1f0e328307f8493a11584cbc0fe8397e7484d957a63cb1aa2d917ac9aa8cd2f433ea2d982866a845ab643c8a6c54a259af632ab1b2165e08ec6c91d94d642d55e6ccc4da23b512633d1514c71e20505b2ca45460a2a31d5ab651226694cbc84c742d63a4cc97ca55f8f212a8e044a57a5c90964d954b4b)
(k 8 12 0x1631922d63a33e33771634184c7035f040d8eaabd5a8bae4c5a8671fd07630b6af64c54b2a521b365a584bd948eb641b377b1cf425db22ccab0bdb4a5ecb478c804ee7d4a7f84af4a3d554119f5deaa2f45aa0c0c6935584f57a973addec60d25cda42f556d90bd4b8bd55d968f198acbc20a666ab292ab51129414bfd052e4c529afabf1e19250d0702415b24e4a8c14afa722be831504bb66a22c6a8b0297a086ccc46cad7390d91b2ab5cd46971dbb84a60ad915f57a0aa0d968f33)))
(br 65
(br 147
(k 7 11 0x4313ae1a7c55a84218473faf42ad425e95116c3b99e6bd7f4989333f1e474c9ca6af635ad54a8855ec6b5678b32a2abad44f96559b36520434a557631562d59f516cc14499658a9154f99e414bd1670908659d8f861b2367222c6d9add9d7f55c640364a277adb155a5c8a8a24a55a88915794a953e4c40fe895e927290751fcda0fe470ea8744b65574b)
(k 8 13 0x2969b51c2d2adad54a2953667d5ca384a6829dab8b61fc93a58a0b3d474a6c7171574e8b614121a7ec62f5921169b129b1d9d478c84f9dc11949aaec7673260b997b935599ecf479782a2294bfa4c1a52e4a535599dec757a0ad44d9775eb262f150bd17ac58c842ae4b315ba5aae2f090ceab919a38a519c4e8635aa1d26454369b2ad08fcf9b2bd2c6b51750ef9f988b5192a592ddc22a4eb255a1b3055e821d8ca0929aaa756b574b825c338ee7f84b245d63213a4964ab49489d2442748e3b9fe2a0773a9ab158cae424a8744897ba836871529dc21a8e29643b3a1ca3a5d3ab54d8b1c542957a9309d64b3c1363890ece8716b2d6b1e8c98a2a14194a5f15dde4cfe2d59e59c53ed6b3e8c2d3294c6cf9b43858f46c982f72715b49fc24c9d52a442f632d933d1d5703))
(br 89
(k 7 13 0x24a266af5cc7499a2e9396149c4ba4e9fabca4949aa5dc915e8354eb17c09352b729abce458d9e51c5290213534d8d5b172ae2a22e224934babc272cd9defe4a6b611a9127d735711e5fd2eab15715b17ada866741092d463a50448d45321c525b4a520c194d9433c93b2aae4f0514749e2a22b811278ad9493865c8149d958fb18eeb613e471572733d7319)
(br 77
(br 92
(k 7 11 0x4541d63ad90369d47f8ab544d54d6ca3428f0323a14dc991e8333b9806793a0ccc1d4ee23c0ebe15e81a7455cef0b060a34ee4756749d0ed9a5ad43188619c7710e3bd2c654ab929a3d7e2a47818752744306f5aa24cf57b2421c338b515a6943c560610e750c18ca3459cce0ce474867543ad5b2ab)
(k 8 13 0xc12d6734112999a4e2664a64ec18ec143f844abd6ac922a4664e16b75426621414eabc4555e81ad73624eab25d67a38579515a9dc93d9e7206799c5c07555a1c81a5c2f9710e1ab034b856aaa64cce2e8f0b55de0606119cccbbc0d2e17745c67332ef03af83060a5ad5d170860ad5c542c106ca537160ad52727a59dc775b0819b2ab608c95783190f4f07f51d56a58d940f5f67193998d9a88a52de99a5cea775a857b24998ee2754a2069d2bd518aad4a09393656a3660a1b31d16b398cb072246422ad557b2419ead82882b64438ce9355b04296433b843579154a5056c91910f2981ad6b67123a356722d275948c15442956b150ab1fd82253035ace682169a894755e533313394b060a131baad484a848a93a5a857d3a9715b15ba8309fc3faae130315a1024c44b330811d52e494e8895aabd9325))
(k 8 12 0x10315e8294293296499571b2331267f99aac4a5823249d5e89325c47460ca6670522ac9578d90af21c6c99e729308eaf653030cf364ce3352e8b85eb64662bc8717a6749ccd5671115578cf46813b155eb3c18d3a449330c75f8aabd9236452db26311a22a6745cc651c6cc5c67330ceab88a96467a2a84c668f0355ae42be7219f035590b05e95e9d8aa12630f2252594eccd9211d94b040c556cc41569fab898d5e8f2960cce0b25)))))
(br 89
(br 173
(br 135
(k 8 14 0x46a250918ad525e4962f41326bd99328363b0845d3b27316122d46f0de5ae4d37292660be3706f2367a779382fa7aa2c9d338b8d5415294b88d27a97b5490a5e2d3518bd041442d713279e81fea317a088fa3ca6ae8524e22f2726eae1338ba343d87f26d6540ca53a17c370b52f9632125f3fc5c8b9dd9e2667f2521836582c9d76a10be37851f565f3f8378a3d5cff970d79ff565f1b8cf11a2af27bf9bc7f2626168e99a3c315252f862d5d1e370e61cc1ce4f45011a2f39d5e4f3d378469cc46d1d3347929495573f85e2e4bc6793d4c5334bd8b7717731662189bb91b5199c5c978998a8916291727b594ec9cee2c72f2344e82325f34a146f8a9fc23484b54e64bc97ddd172ea3ca13472fb152ebd)
(k 8 13 0x90a729acbc2f5562af392ae27edb294bccc6a86f579395e894d8c5eaaeae4a44e906bb88c9c315292ae2a0ee3152ec1908252c512e5690677abad62e1dd1711a569294f84f9fc9b50a5c0be91499775382fa4c49ab62eab99d041dca72a2122938baac5a52948831623974f8c556a5e664f40f260ab4de5597558d061e702bd0c10ab99959a39e64294d944ccf260c464f0512116320ee74702457b096280eba7b9d8c51ef7978aa5c2efb31ff8658cb2a441d6ee484a3c26ca88f0d2e2cb7b2139322a84d8d56a797837b54b896397a72bd28aa392f5d4536c7d53a93d5158321363509634c53d51414e93558a741d1f2765155a28bb9cc464f19))
(k 8 13 0x6297c9aa4a4714787cbc25c508c524a49521e791d7b4787d3c5454e2a290a9f02304b8d44ab25292a5eae57c0e293316fe446ee9712e5a6cb471213c84a50b65a8a9e0a2ca28c9547129b2851e536d2ef255ea5e1e224b9135b4925448474ef575cd442d89091e8e2db310ea2d37f48d462f051365e87d23a970472e64b470056273b92ebd286ff17a8c3c245321e4315225da6422f77b49c6fe1474f9768917769b683b96c4f91cab5cd06e733))
(br 83
(br 173
(br 153
(k 8 12 0xaf64a6cb2a234504d91b1164ddd270770913c95e530a8a6db2675aa4c31e49f03555a8ad828cc908a194911094d3cf635662335a8909377b2ca88d7d924d414339afcc45455fbfa7321bb85f0ce5316a2239364a6c6297a5aa4e4f4b0750ce931ee722bf8faa8988f2ad8287b2069b6492916a56d044895b0511a628c53d89d2bc81e6d36c9cb84d5219c9210ea9b64d2c19f395a8cf285934107956888a437564c16ee970791acaa445631b3511021a43f3f8ec9dc284bd2d6317a791ac2732f5ea227f28846c9c82b6497abe52eee2364ebd33897c9c4d93a28377a8e3ca627cc917217c675ab645687f64af48605328abba4e6746ad526ab)
(br 147
(k 8 13 0x1928b20a14a911dc2f60a51d6a67c9856c14554b2a44ad299052d4cf930f93118a2b57a0cec50cebdc9c14244f25791133866b5a5848516bd0a626c8d64c52c5917d1b6333ad5569314a1653699ea8c1436c64ce33466c648629a6d224a5a589cd64a2d95110ad45d7c33eeaa8c1422d9f192ca859815954a4f407f9d6cd1d134bc184588b3b877aaabec90a3b3eeaa8c16a61113b959173115ad546c8c90ceb5449815954b4b1658ac66c683)
(k 8 11 0x2c645531272ba941c3c8606832320f719b18bbdfc2b6ee4470f39909110f7194852616a7b09d648753256a0933dad6333114f50539c3aee19c566febbe64cfab387a3c846487b14d6a1ef0e3243d926b5b3ca6074b1550b58894b169b2c661223242d195aaf62b6341963121c9d044881c6ee976685e9d6120e2758a9470aca5caba3c8515c9c64165bdc64cc8c584c868e42c85e9cced1c0ea5eb163309b1d2d272f)))
(k 8 13 0x16540c2d5695365213a0a64d946eab598d2c466c6115b4b26a6033aaef69b1151236341b150b16a2d6175508aa8eab4d8b1ad6174181cbc14d449055289f98d2d26222222b541d5424e9a537160b5a6a245ea95074bb1885931a8d2c2631557a223628899d5941b24b28a6d1531a8c16a7272421199cc74bdc86062d36309cc854a4644eb244d80f675baeacf24453ab598c0e9608385a13632ab530c5a398785947163c3c2eaa30f0ba09652d24c48b90c2e9703979035a4b1847a326c2bf31ba93a4d55611d6c8afcc622b54d8d923a88ad6ef4b19e33c446bf31ba92116b112df033c86b0a252e069b4eb2433e422425ab26622bf213c8244bd4b9ac9ba8c16674f))
(br 77
(br 173
(br 153
(k 8 13 0x5c45686ce6d83050ad82992414675f098ad6726493990d2c1ed92272c94164a97c3c24c21a7d565c46786cb060b9b0764a66a29b21b6d2cef570fe33850b246096a9320a333b83060a5f5585a9926715aaa97c6484faaac12d5260a16096a9f16b553246677a596505119c0d385608eca895652d987c9c648a10f6b516a3ad54948b53bab4c9198304a0e3526ad282c911a55e835555839a861f170d956850d067215e330fe494b52bc967718a3c93b4f6494141412e06c98786b0661d9cc2183da230539d3c1a47e1555a9d4ad324861b2b53246677ab83d8af398ec198432a90f268451ec767718a5f8b8274afafb241995a22a3b64dc40edb281d54948949d6aa29f293655a05192a75939b1414a6066cc3f2e97)
(br 129
(k 7 10 0x1211675a8ce831923372919b98d9c8c94d16b1198ddcee09c9d48d20d731901dcea2ab29b390d06b543d2c316ee43828b152e33729253395dca0a5357a5882cc41fa0b210d23dca41a4b38fd5a1932907b8ace572670a0c5662908cd9ec2d5134194a1e8f0f)
(k 8 14 0x6cd1c92a1c192af5ecde3661f2710f25e8e33d158b819e8e92c3c16b67338c93b8662d4af2ce67378d91de1f27a99ccaba32554c3ce64226a2d4e75752e2e2d4a5a1c226226c99c8a84269757529de4e28e92c3c43ceea3cbc6c9110b5b3b64ce192ad2e452ad4ef27a9897a5c294b58788aad62e7326a6c90f62852b14fe51e174bb9a0c28f21a58b52ac0835a95715c9d9c306322e6aac55395a9de5e16a554aa9bd830517151cce2ac17d577b156738c89edc547a5e0c5a92509ea96ad3693f7116b55b38ad2d48311a5aaacbe14bb88305b34baaad4ef93939275ec8314793d2c8adce2e93)))
(k 8 13 0x4cc9984ec944cd0b929cc85a0ee6a12a617c87ae666d914d0bec1b68c10c95acc5730326240d73978629b30387887b04818c16cad48595f43e672510b43d062721925c56b4b98c2e06222333250f99ae6ee274c12e68194b99ad4326672510b13e3186733a590b4cd9287ae6ae7702e6437381883172262835ac0e9654c4c5b3038792913981ae4b9c943363060a435580614fad486b9a5d5e66872a6316060a13668f5305162c0e1e13aab21ec12521b2c12f89d0ead938ad4879292070f608c50a29d5a879103444a29d64c966697))
(k 6 10 0x9291c93b9aed4b2b656862a9506206d955898a0d770f08d6c856c1487a7c4e95b8295697bb85cd4b4eb242ace218aa8da52992c16ae2522ac2e751559c6fe92c14366525c8bd92c3e8f33))))))))
(br 98
(br 130
(br 153
(br 155
(k 8 14 0x544baa5b29149bba6303189c6929b8d6c4c56a23d292b659d8d322a2895d9512a349009bcddf585b8d46b698ca523110b8c0c81cc448a9b115a949034d3d9f1113a3138d5c49212d4fc0834ab428cd2772e29b3ccc65a2ba67a62136554c6064c525286b7752ee988c2a8492cc6e32d90b244d97a474bd5386193f290bba8a26b611351a6b64568ad499812942cb85049f4f7149d6e97294f83986f49ab44a55a1262d8d9399dc4a4de3750a7c488133733791ce6bb478c4a2437ca437dccbca532d1294f977115989890f475138913e568102ad3493f3187de427d81a892150b64284a0ab4df8094933ba87369f05964b812f375cdc3eb621e6d113710d21ed2202f5b4fa8e23e1ea1c28445574facb7521e59849dc69f8198ca536c1)
(br 161
(k 6 11 0x11dc4c5cb4cb45fe3a4c92515b2db4cc4599472ae2fd6d254dca49692da49032ae04de24d2791719294f69af8a72d29ba3cb662c90c19484fd2cc10775391d4da5ea2d9)
(k 8 14 0x2451715196969a397f8bb04489275cc49d3e5dc4582324ad0336d9bfca521c29279ed2c889b2242536495b5f5385add498a96a4a745a5824c52164e340bf41125b4a82949a58216ad9157b992923c95a5b053e16a3393aa8c44938be3375757c5f94b04d9489211b24c56b7514919e4a9d64dc44a5b2117a8a9b315045072e93ca5830f4dd6c09fcdcd411d3f4bab8c132494cd68e182510cf64a1f2d073ad98697bb92944433ca564c8487d6c3254b4921e2b50fad92da497c25ac988a5403ca964211f6998cb59212e3ccc4509272960c953625c88a8e222d54bb056651c9494b4fc44bfa9a4752ed924a908f24a4a12bb254e828d47afcc42be9b98c949886059f5f3484a9a7371196b254f4f)))
(br 147
(br 161
(k 6 10 0xdf6904fd9441d1e5ac9196186a59689b065a7d1d4dd2c96a3a1ac4df7e9fb29bd832916630423ab5a8e3d960d64fb06cb192b256c9b28c794488ea6c49cdd82d9)
(br 173
(k 8 12 0x4ea95069f2961b33d13b3141b0c88921508a39edb22b42ad2d0f60a4c5286a93f7151c27c5a94a5f33e4d264d430ecb909b347a982767a56e34a88ad4edc5869b28eaf8cf17aa51213668f53418a387ca8886831750914fd47274b49a9c133358890f0bb88cd443d974760acca998615a8ca0d76232466226caecacaa65d498a7586c9c686915a9f0bb6a8c129ad94fa4c2a311c2d4c60acc6c91928448b26ea17711a8b0ee22af291b283179a6acc90d4e1e2337508324e535702d53e932cceec29518cc46c737)
(k 7 11 0x17f119509b37114d29d460bec158c2fac68349820f2747131509b20f22ae4d8293bf85ab0c15582305b293b3b2c199545b34dc1865b0430a8ea6d82176d9a6e0d26151367074d4c5460d93692152e0c60e9a33aed87370b0c868e0f2c15a4c99886ccd5311b2a7b3888a625653190d9461582ac8c16cd466f53)))
(br 135
(k 8 13 0x791494a68ecb05524d2da4a52262a4a53511e481cb5374f0a4ddea64a60613294d44499aa79adcdc113652f3519b8b48cb90d6c65acc0b0b2d6725add8caba5b53a084d969658a12d4b29e6e61373bdcccb59d6ca3847d1d962b69ba79799bc0e6251c55e8255e8e3066f26e6e9309b2cb370ce3bb2d274b28e51d9626c49a97651573ba7e6f0394b044b65240c81a6ccb28f2d9881e52d4dd3c40ca3a3b2ca98b2ddd318184f93703adcde42c92521295aa6e9e103a3894cd696c1658a8ad45464294d6ca8d341376d9087794b066ed9)
(br 129
(k 8 14 0xb2ab54796da41a55a25eae2c2a5d5d3e658971dd37291295a8a351d2909d14679b297712e9ba3cc65ac904fda4c194b6458e6a18351948c1099539835198c6427cbad1eee51e6225c79546b64c52119a2637f53523512c666a4233491a8a8632077b1896ad5429f14da8a462204fca52f5b535b201549153d9490d1d2f772334d24213b8d51e5b310abcc4246535d5a84d95d3bca5b213632e554a52f750ea66e4a7990d6d9207b94867a3846c64b2ca55a9b0f6135498dc8ce04a50125b8e5eb7579a893a5ca4ee0adc44c18415e6b67794dc5474d88c929ab866d9642ad0c189cd649963948b689e8e2c62b0562aeb19b46e931194995eb6a147a7d8337)
(k 7 11 0x3040ad26eaea3cc5922d7472a2c16c851e62c9051d96635729214b8594d8e8614ed929531111499b261652c1a5cdc3270e2aec9126a8af2c19882cef74717bcb85ddfd87b9d46ee12f772a3311571977f49b0696187870e6a9dd4bbaae55e96bb122338f2142792cac1568bad4c44513511677b52d778d2f60794ddd4badeea6122c117630b2948d46237124a4c559bad1eb721)))))
(br 108
(br 155
(br 75
(k 8 12 0x1424a4935a92265c26d34990dfd8e6b29399dc3a8a1568e6831313a8f24b41be66244ae795e8b525aad08a8e92d4fcccee25b4341a8c4c61e25a0c7ad5aee74724d6a1295a99ca8894a2303b190c10f2e4748ad8e5293064ddc58e56474ce855a821d44a5cb547333b99754499a8e52c3ad1e5aa347b0c25a7528e958c91d65b3351837b240ce85619d44ce5618e8e25751a6a356a262792629688a285aa750c1a6a355a9b29a18d022c7034cc46932792848ca5204ca8e575399d4522081bca3a98af44b6c65444699e07a10a326d924ce3b6d064d64234ce4bcf29181e1cbe44422a659aa7)
(br 96
(k 7 10 0x43cee508690c68d56a4c0a69cd1aa147aec4756a1ad4232c5091a8f08d509721dc8f399469a0a1478a13b9cd3224c39ad4a194a7c43cf229a512568e98d1a2be4669a8d568851114a4949dd26690c2a9a5654c949a531878854fa648e911af93246551a6a356a27c0959dee74d28a344fa65429b)
(br 138
(k 7 10 0x33e1e9b1917aa4a9b2919294929252ad8c82ed92a6d244653e4dca503810a9d9d0f6487726cb69c4919485d6b6918cdc4adaa643cf22da5cc3eeb2117a12f20771b3943beb245d8f30fba864d0c51ed6ab957a9dc65b31)
(br 152
(k 8 14 0x64ccd221d4c95a8b5244ce1372914ec93cdd4888a764a745a8a5a0c61a3d926acb43250f4d84eb246a86ad44eaa1192794885d8f30f0674d84a6eaad21e991e4eeb52524ca852647413f51488ad4e91d3cc3c3c81d546ad9693ac91aa17675156a23565a4ea851e176c305d95ca68deef7312993d0d5318114e79bbaa7032a25d5533c90f4ed6d065123a264c92844dc3d3a0b543e9a9921ed5a8a248e96510f49cbcd5061ccd6a672ca594d229c40d329b979e6ea2065aa3347094a6eea1869ba6c3ea21765d68ec32233350e5a5f)
(k 7 11 0x26d03290918cdc418587e0652204f249c32703294ea842764ebec4460cc199ca4d8c9dc0893a3b490f2b1c66e22674588820d77271aa88c66a220c8f0755ca7c2a3115aa6c6184719d1e19d06bbad82ed072743c28ca1666e27909394522888b98795950a7449d761372b177275a8bb40e321036d17a9110623d86b987d469a89)))))
(br 135
(br 101
(k 7 10 0x2e42e51b21175818910eb29475861330327cada4d5a0778194719d869b1733bab6935acc4a684c5929adce8e3242b53f29adc542b69782897cc719e8e9b252978a1a3a7e060d2284aa37ca4bf98e2344d8d2b53bd2d26c1)
(k 8 12 0x17247262970a126666ad8ae0a5cc506ad43aec5d93a4a54d369334c51221c4c8489adaaa160a7c11f3546897254a688d60db56a4c41828d2fd255a206c12674d5c81447998ab44beda4be62b51215a8ad489335ca345b6420a375988989e45f56b244f8675689ecbd2719cbe27a30696771d89f019cca91eea554fd1e0625ea106f4be5c07760e5d3e97c9e6729ada6cb8ac222f8158652908d53244fccc5364e5362ec310629a9f9992729b1761946622421368f2ee7b5b1aa546cb3109b3989b4a8a884fd46665312146b0d721735105ea44b9a8cf4356a261cc5074d448a6d4c4f846d3446b1d373360858ce60d69f999879715a2f50615a6b99b1d2f2b))
(br 140
(br 149
(k 7 10 0x3245c8caae2a198b543fa8a658b922463951a3dcd06136512625cb554651d874d17f8e97217aa74b8a2a6a831124bb0eb61728d608352f4b2ac2c91064d5514ab56630915f3354e32c57e86b96082cf6f85d0d4712eb9a862b4a3b24bdc9d944aa971198cb4bf97251426d867bad98252d470d5a3e4c88b0d439895f1774b2964f07b5184d9ed8787186596c6176892c67ba881eea31d3ca0e9b27)
(br 161
(k 8 12 0x262a313e45546cb0d28aa9c45d464d9712074d45d9640ca31034f946cb2ddcc94864cc4c1969318b8c751c8aca6075f24e2d63cc9c8f448790a6c0cee17a6953ddc42d1d81d9c94c9e622b44d8f25ac74568a12353fa160d2c4bd4e084e44a4eee8ea311e25347eaa6c6a25a84a8c2b6ee17e8e9b09497e06a7d0a5cba929b18cd45428daa28ea35ecc65a8b82f52250cd44ba2b2917a8494da884fca4bbb26eb318191522a8532696ac6ad0547076b1e51298d2c0d33156963a6f0e4e83)
(k 7 12 0x30e1ed061aaa398c9c9a859eeb7194a4214d81cd68e51cb9a4cb8a12c39785111a6729a2b7269328e535515ab0e4e424246136352c454a6a227bb18a3e4c4a4d34b0f2544bfd8e528349c9d4f5b12ea38b3d2e6251e4214d90d6c3aa534b129262a3a5a9e5f4f003adcc73ad9ac2e8e5354718ea38c751ee74b14b49d6e5e28c2b506931277f0ada59062534b25283b18419fc19cf6b561d6e4ecb)))
(br 150
(k 8 14 0x32c1367f3acac2a67595c44a3a5617d2a1d575b8828e1d4a3430f72bb8a8ca39fdaaa119685853d7e661d4318eb5f0773aa665650c5e64e8bcad490f22b49d34a9c30b2b3f83d1e4569d6e2cb28895aeccb024dc4a243a9cda52c28e17432fb240c998d1c64893cc5335365841d8c2659331a1c5426e564f95a4ad7632c94893cae229b5a84fa3cbb0959ce6a990874fb5542c103aa8c66a9c989454c7524be8e9b998cd2529b12914518731b8eec6a4e8c913747b6ccc4d68a9482f5936511e0eac94ddc6630ba189b0cdaf9475b50657c4cb354f690bd4a8b5d1eda1935f4d84561cc65697)
(br 100
(br 180
(k 7 11 0x29c690d2256a7c0a042da8194d8495c44287314be2a2ef43998cb1150ee97488bea7b192f49f0e6712748a3a14f274769217c813221eec2919494b2573309ba1c56627912e508adc454d2864c5961ed3153d9ca695aa193a744f5295382872953cbc3a9432b4b897a462a4a45f5321970350e532f0a765ab62c283a1c9c2f5223a8badc4a198729b395f1472950cae6309)
(k 8 12 0x27506c313a56d678a83cd6c834b899c441e6b72129a4ceeb315aa6c4192e2672b3d92725626e677528f0998a2aa32422632b01d21d6c3033195a8e4e1314e888cc4d24928666a725e99a862ec47a7479055274ee439760f24eccd4e7b1864842fca53697ad929223331591028890e4f630911464e24448d86524ac97a5787909e4302a1939a9322910368a702a19499359e229da6829ca3332b3270abd0e5228f2b99dd451e5632efa2c3271533c94797caee240c9f206a1cbc51d46c394c26634b))
(k 7 11 0x97a220c6691d6631d11d29d57a1ca45191d25c3053e8ed5d474d85b2b6444ab7708194894a3b313482b6b608e7b959453ba753ccc2ed122234d252888812269a26663512a8a6a5363026e9b2b3d895c7513513c89f2222069a6d2b620d963031107928d36567b1464da253a15acb11a59d3350ca613e7749a6d832712ba6895d370e4c55b14f3325288a6256461e169b2ba88cb09f4ca6d8321))))))
(br 102
(br 140
(k 8 16 0xf35b0f296b3d42244eb2916617459a15722cc9f25d831d0950cf2cd2a2e659a7ceab55c841c9d22206c1060ca5714f96b1a6572d50c448a92e5dd97be8a72b440ccf4554e79196b50838aa0696d44c208a33cea8312e29f2a511514252d4198642454a4a5c8a95a539e52214e792242576996a5c626fa4acf685b3d4225acf287152928180f6e3153ca4484885cb52e42d9ea109f50b066a106b52b484a8425f09a1d2425f5b137b1d0e2a60b2e82304107abad99da1c5420eb6878bac9c60d0e2b490b1c2c63a8e9fa18a8c54c19bc0cbe8a1b3d4260cb6522c660cdc30eb7270c1b185a66f5195cb62299)
(br 135
(k 7 13 0x15a934ac439329f2c6cb07918c55cee4bd7c496b695c5d02b313eb48992262a67837a056624d2b0d6498a195849ab41dd26a147a7c4f8ad06f56d6d26cb15b2b63ca4cd22832b0ee214f219658d7babd043ca834937d6d02b360ca44f8cf252a513294ae65a32c40acca104ae528159a5d83211295094624ca08499dcc1106a1a5a959653c3a94b5b598508eb2914150a6426aa09ccb3a4e8350a965709)
(br 90
(k 7 9 0x50903251028525622a9f419969904512b22cb53223a852044fa5627d2b41996995cc846792d9481def24b99d222961d5299ba7ccf021cdea24ae5ab35c8431dcc332c4ccb1d6cee2b67795a5c25a8395b3d3311)
(k 8 14 0xb3071045289dd4e990ee1294f9dd4a2232922293121949228159b04a18b0a9e5616995a9e2227c1e4eead102b360cb44853288895a429926695c46d225690a64a7a8656ca4264b995c459e08fa3a52991736596995c458228e4ac9fb2c243053e56ca54a2949980d2935681ecd2934fb06d21ec0cb34a4d5a135cbc0c0d28fb8a57334fb0460c86b7290852754e25249932a74b820ecb2b678930734c89994f49d6e529f60c466e3052d183091728112945c4bab667cae1227d2b2570908b2d908478ee9f24d829913e27e6625a56a66424a4b087f4ccac9f84a946784ba9c95b0532106cf13ec15cc4682a1))))
(br 106
(br 100
(k 8 12 0x14e25c919b850a5d4d15a6d22225d42912add45184ba66ad95b0eb759ba6e0679137b18a31e453a44b196726f632a84deea9b3c9de9250c0f29b5d64259e933781c54455464553653c92d0d4a50e070909b53959426d222e3cd0509133af9329bc84a089b1b41de6e6190838d9613695281febe712540eb654a94a1a4992ad1c29ca7869069289d462a34a85392e1dd475f45c958413bdc54a08334a8d5a6d98854e6337262a0d0e2b2d)
(br 140
(k 8 15 0x5a567594c42b4f2acad298a84a3951b4951a1828cc240a0e62b917aba8adacc28cb32089bcb4c297ac853cae621811e6b213e23d5a95e1c4ae9a5feb6ca90b4dd5bc0a0caa972a24de5b315082ea8561a060f250cae9a7b10650cc454479428792f451ed72d95acd7321242a08d24b5274bca8d0eb22f4a1cb66210f2ed0a8d21697a6e0c21568e7f0c2a3a1a0c4dd064d9e573152d259850ed32d9892b2cd31a885453f438a890d250312159af6b6079a18bd95d4443e57410bbad97b31448b3282256b390a3410b5b598989fc98a2a156a2a3289031464ca14c283059c8536545470a36945546795cc2447846a7c959033ca6d72342288734c87343a7d4258d1d0215728d5d89387d6c0da2650a8d25a795ccad66c1)
(k 8 14 0x1365b442da656c12b654e662e4529e451ea699b0657212a240c9f2cd8212e2442652e52956a22940ea9bb4a5cf321093489032634d2653ec150cdc908a1d062a4242226d5d9472eca397695e4c4ae436942acd155c8425792e536265672b09596d7209ab94ca7c4784cae566bb60859a9e4c657470b3958872653ec14b82a737acad22642b4f36952c841339bdc53331039965362e418572872653ec150cb449a6e1732d958b959851af4a117b152572d04fa3e664ac49d6c9759b06622ea52a84ba9514b6621cc7952859d6c59cdd82990a3438a3ab823d4d03a388313252cf4519de6e4b65629e472de3f9dc5ed6c96cad66b99089f147a9a8c23c47a384bd1e9e2faa7a8f3104cc8465d332fabd06b6b316628c4d6a2b35e8b396cae130f)))
(br 114
(k 8 13 0x518e73711a33d33411769292d1423b9038ecc56ab911d9b84cd3626566b50514ca8682c12665384bd669911799a9e2654ea1a08b3a9e9996953182448599472d2a7214ca5c6094d12369565120ce96da57905da25066354b3b937594cad4968891645d933854b6d20df95a48a320c3ba9c0f6831cd12bbaca866f11096a8c1d586244b54f8c32e6456869593124498ae7726f12e8a97198e3547373b825ccf96d0430c9f5a8710f2b951cc430c9f5a8a9d7c96d0d46285275dcdc518bb50cad060a69111508b8a277a1a573137a8c2da221114acea8bcc542bb47850850a04a59d4a3310ef1514d4f8ea0eb31369038a888921b0883a59dd2e9113d4195b99a5687286c384b4ef434b9032db43a59030c66372e770a350d3d3d9b97d4ec9)
(br 149
(k 8 14 0x20c25d17bf9755ccf41cd874ba2f5b1464c64256cc4cc68a141479c4b925e33c8a83b4d1c52c8b8550a54b9b4e341ad8a5ad27114b50cdb61297759486d274614da7108bd6f4b89117248db6121e36dd67b8114e3aa52253590a31dcc4f651ca74b836ad2a28ecb9a8b4352829d2e831061da8d9f6514e172a1cf4538b2e257292da54a57ca9df5410bedad3250f121737dbad1c5d43a93679b88b7d845397375afd966254c9287f5c94e832c29282da1c418a1af9a54ea367cb49394e02969f289fcee56e4e5062eb92860d35f51a9e621475f2e59e4c4505314c8a7b0a443b9972b9415159ea352b2c106a797899a98831073129d2e49c909228ea1ca385724a7f3b85d875a3cc506a30ae47b2cb0a8a2be96d4e420b74313a83b4a9d4a090a952e83121418308a796a350e041e868ea12eb3134a8d9ebd)
(br 161
(k 8 12 0x13d2d347169a3a8cb4a74819965388c8d2a75e95f12d51dce8f71065aceabdd69640ed329041a6d725389b296a74882ba3ca71694b506b9d1d465f0b28e22ee244f947755c840d225b20d4e6d05c96915f3fa540bb6924a65461453b89988b94be831504668e835e84dcb451af4b4aee48a324dc0d4e972c22af419882857341948a3cb45a54741ca40fe835382bd1d46bd978b0a0c4f56141da4ad91d9ed2e4e65d5b4a4125b2da4ef2d25291284a3a9612997a642f62b89051a0c4da5cf325b4cc606a5)
(k 7 10 0x4a6634b051ed35341cbc43c911fd42818830733087320cfea140d4a159b28529fd7a831812f5072f53d6c56d0e4a4a12f4a225e5a142519254b6a6a54d90326277081a96514b4fea519317a96d8d0629731518bd51e06a797d3c1dee615f61c9cb9a1e18729a0cbeb62cf6949ea64bc27a71ce95b1873d4c95d30ca3b0a945195b97861ca55b93cc696cb))))))))
(br 101
(br 108
(br 96
(br 90
(k 8 12 0xb99ccee0936350cc65084ae22812329c94d446564d55a8d4a8c94cabc3f90e4c87f11d339c42f90ead46aac51d2d9587f28e678583d91ca5a1c2386491cfe73a98afd1d7b52c3382aa34ee43a180fa6926434933473f91c194f62526942863129be9a4fa29a514146d25659e16634699c3fa96183a5cdc8677618a197cab89b8beb62ab9b2eea18692366f5b219dca3a168781a6c9385f0bc1e9dc1f42f3bd2e1e2043b82d4da34ce0ee1dd3640c74cb8f21371d31c14b214bb0a6329139288694666a485458ea355a93)
(br 86
(k 8 11 0x5f41277d42a6b4b09b8186f49c3c4d44d4a26955c748c9490ab19a29490a221d17c3c650a1534289cc3c97a73198a9448cac681aa605131aaa559ce244e66e57e1e19c42a2a511372ace633a1a6840e1e968842e6f24b68b89081c3cc621e55aace428839d096313728c0f0e2aa3914673199aa341547d94a4248413663468a1c9d0e55aa84d9f42487330a341cc9f139b3942af4695422e31abd1a4391665a289f1314d91938a2c9cb2a34937a2a362a21c24f494e5952a873a288710e9f98a6d2ac9)
(br 70
(k 8 13 0x2324648c954a243a7c19cc6288a3cde066551d26b39a184e72b3596828d350387a6c0ce63b1842cce6345d864e68622f3907726d79464ab278288ca6c7d2aa90d144e521aa99322d65011c8a3311a2994525219b9438cc55921725160a4ae226720a9f22ac996abc8ea0a4457243d11328674b49309f0918c99e6f03d3850cd719030c66869b12b4649ccd68646606b90c62338519e0646686652a806d47cde8e9599c4bd3726e6b81a441ae069fb9aac4ae6e21545022e844224c72154a29f272918c9211561b4a319206850a68ca561e4b422e2f4ad86466070f136958512ac878ca7c46451342094a221c0855157a110e2f946aa919a8909541bd3650ca1e24518ca7e0a13e26c9921eaa550fa2ab12a2aca65272514558ca5592a1)
(k 7 9 0x10f28e49e869f1278c85940c5464f434dc74618c34fa848884fc155e4650f0c4916329f13e990878c99e14c9bcaea60a69f93b25429510f13643b25421293492fb99952b12f52d2681867151219fc87a1a6d569d))))
(br 103
(br 90
(k 8 12 0x774e86f4acac0b68793d4c10296a749521cc743137b184851b37095b08b391d3756c9ea67312a4c8a8a54bea671211c7320e3a03087c5568e4323817f2626b67b1cacce830632f847419fd1aab12a27b51468bd8872dc9d37a9855a6e63a1a06a71058c9273faee2c7273d93745d2715b21468484ee8d16741a6f27a982c67734cdcb19631a5569bc9e869315f64afa82849ec2cdd0cb0a42185b0b26b29a92110290e269b2b468a8c9c544aaa6f6393cad038e92b06f388a8c851b3710615a739bc9ea621cb3c9e16a3)
(k 8 12 0x24e0ca6124e71b082c8cb5390b241564e95849d0e5b2566f51a8407537a8d429516750e0a0508ce5b7314e286631cc8f5f64811d374319208d31d8e5a7712da99ce6e9d0649a52a204a1082d0e4e1925d22305c4888a54829c6ca69131444b22070543ce31d4e81a431c74e351030a56b299093946552f95ea146aac20cab8883aa0c4da853a49d0f4842149d22d06a10e2428ab90c7426c3faaca24b50324e9caa24787f2748bc0a0d433546ae4476324a5391f469648994a432818d1aaf1e4eac9079879392ab27649c6c243c4a4d22763aab0ea1d65a42c85dd4f208b6707918a5496975188a2754e87d21d5ec998854eaa8cc9c4652dc9cac19353becdc2ea8d42c3e4259496d4c96c2c9910e08aa341b242322c95546064914dea357a3542ad))
(br 138
(k 8 12 0x8cab418d36b515a5adc4033d8e32ab66a4443c1e68f19568af5acc42ad2213581c3c12755e4e871956898957471370f127375a855a4419b478c8adaac1a5576138881c3ca3c6662ad0b1d1e3296857a6ce298ad4eb292b2232695a8ac90b754e443cbf94702ad48897c64a184d94632c08b0c3c64ca31956a442f9274be3215a5cd6e1f21a6a3424f61aca421d4cd0569dcf257ad66e19b0b0aba190bac95350ce361217319689b0933cad4ad0ad1dcf251d379ac0e1e9900b4e24e4cb8103a45c855e594910e213619e323548aad2a0f3211322867904dc2c26ee35338dae5b315a84dcdc96e546912d85d649b9375395b8ca4e11b5585c844dd5e4650b3261c4513ad0eea286790b8a0e176b96cc55ac9)
(br 152
(br 90
(k 8 12 0x52d1d30c4994f3d18697dbd0b21e43c87a666a88895d0d92534ad44456d0b56a64a9a16c9e19e410ead8e82b4d250cd5113a820a7593810694d8694e8758881c72a1c6ea950a73183f3fa7592085d665a9b4cdac10f3ba665e4650f0758e8932665e552060ee99979e6ea30d1d07d8e9a461a66a22d6c39697c1754dc3e522763a24c1dede4d52924f115ca6cea2d72b4441872b41d2c4dc3d3249caf29c0b24b49a3114e71b78269e47d90a6d927b24226a9b87887a6c1d55a9326e26aa1c0e9617b81a6c4d696938795428e64a6e0607781abe40e6a9b879e6ea126475294d9d487a66a226aa1d2c2567fa5ce40ea9bafa6e30c95d4697270470ce93d9cff0f4e90b5ac8597550cf209b38e54ab0178769b389fed6c924e85c465a51)
(k 7 12 0x15ec910314211569284a34b558ab87cd4648c95785a66a8326aa15c89b25ea11294d9291e66a51559d46494309d285926d51420ed63c8c250864a5b4342d192f842cf2c91434650b81ca4a3753a85120627479a5aac07922d3e5150e971904593a93a58b9d1e070f9aab487afa5081deef4b8c856ceaab8884faaca14c824686ab2ca154791c6eaad6485089f88ae4f695))
(br 166
(br 54
(k 8 13 0x25f0f085d8e5642ed327055878af93c642666b0912b4651a30caa173194ad1e1272a927acd6d0baace446902205722be4f66b0f12bad89d32410a367b27508a1848565728d3245ca048b882963d1cf64e58c23586af05124f59ada169d95a8673810ab5ca3a4c895648b940845e6b0f26a325050ea4ccd7320ab5b4f7032710593c649a84220a9b18655b5895a329547ce5437112b878a1abc416b7639392b20a3252211aaf50c9f322845a90487a4e918ca1361040e333745c30ecf2b9c8c354c9bd9430f3230d812cf392a85ab0eb35b42e4f110af2b2995097256a0a2b50a29c46a6c43e5e9594733dd443e5e7909950abd6b21)
(k 7 11 0x41449d4524e7564852e4ec94eabc9a8c34688bcd52b13f6309b13b73a3a56c387ae43393a2b8a157852cae5310250c642a9dd2640d5f12b2c95340d934b538a9c9cb9c3c5149a3e9842a34b93c4446932564f25c82897209393e845a8d2c8fb2102fd1c8e43a8536b5))
(k 7 9 0x10509b1323aa3592af2724689b4aa525c5119a8a3c0e1eb912f14f2b908a5cbc19d5358ecf2b9c8339cc3bc0c64e52938791106741d44828e6419354e6bf5302891cfe274ce52d5ec30156530f4983b8ce9341d8e4eb5))))))
(br 102
(k 8 15 0x285110a54c95650c245593217ab32954254459c9c59c668ea724e284a78c8b93f82c943095281fd195097249d09c9d0c5c83c86f1069b95caa93122a71092764e539fd435b5990f24ead2843f82ac9d5aab24e127b39fec2416320ff610c6ad17b5a64f19a1850ab443ec27f20a87c66b69360ca45c85ca23415a92f133478c94a1472ba4e2b52b4385728e95a1e824d4bd21e32a160c2c1639b9731733c84741d1e1620d0f0a751f566194731ee72f29220d86525272717349cdeb62c62ae4e58ca4d1e5261127ac92f9a9c4ac84f96653512c6135a3a6f63ca9472b65341a1c653246449e3294a6a2b5599083b8b1917478c9fe829903892f909227f8caf49493526f818c8b5127aca5319a89d57217a26e6f49a070f1662332749a062b41fd3319a1aad8315)
(k 8 12 0x11798a6d4315b14796d0e632707751c56e061875bbdcdd364b460c0e8651c26d834309fa18b51fd875b93ca45ed19818a5a182634ba1c9e7a25aab0a3a997b81a3204ddd663392632da1cdc262ad94ea62ae8727a3a9c55ae62732741a0615b2104dab6ca16596b049b906ad586621594dd6e7327a9851ded571069ec5cb1cb41469bb28574589d07fc49a51d558584f32d15a9d2d507271479c8b2a8f2d9889cc76523063303a1b3c4a8244c743529172d29ccac7f12b18c519889898d4b4307b508a6b2aa52876598c9d3a05796c91a1a9426ca6aab273d94124f4b50c1866550d5525609311829b32e9ec9d4a9d94855ee62ad4e29e332f2324c67b270c14c919489394c4a752855a9c41ae67f4a827ab9b4cc45cd044d94132aacb7a2e4d92f3fdcd3b438a8518a7afa332b13db1939a9c9d9f09)))
(br 89
(br 102
(br 96
(k 8 13 0x1054442b4e3412f209138af277a09e412e71a0a2456a1f491271433fe349a27c91a88829c43c9432744ce42aeae112972ad0256c89828269a4b9889852b41fd562d631dc52e43157c2882d0d5a6f14956a9e4ad4f09cd6729d26e49e1e2048790abdaaa4a5bc51d3799a4f438289710f2acd456e1e26f054495b2714fada564890f24eab14326a5d3e7f4e84b9fd3712737a6e1fd2e4dd222053756d0c29e8ca7cad2a87705f5ea4443d429f3fd6d272911913e56cdd2e2b450e82812f556272bd4cc6a92724e6994837c9d195ed6e1f15222256aba0888c9e0af7)
(br 92
(k 8 12 0x14f27294d0c5449d9acac1ec81388d5204ff410949564e29c9d106cf38cdc53d2b2d833ca7479a50a0e527e674f2224fcacfe26a5508f6788323d4e719b83694f4311153cd410a699e842a9cf7959fe82ab15e09f3aabc3acb62a094a0506a1678af1293a9ab2d3124b6bb1153ad410eb63ba2e1dd3303da84cf8bcae6a4cc526521fca3cf4775ed6c96cae4f0f0af122bd8a893e4c87ded9e08491cfeab27288cdcaf92988c9d4e35529222a0a3acf958968bd2ae4e0a15ed246a93d5457b2da38854b652a72f64764e96b3c48c568719)
(k 8 13 0x56e66a884ecce6aab06942a6b372522b64d6927f29e4d6929c9c6670525319052b3cb2ca6b60a73fa42bd8cc249588510b2b2564aea32d3f80a742cdd3e959545384a4dead67abe4e2729bd6d2b1510df6b9c8e532e4d0999dd2ba8dacd22664ae4f65049a4667513c9c44e57399a562732729ead93a4f9cb338294f4ae5a7f8892717a33e6b2b27a2d28394d0c4083fcac4a4ff4319f3552d0417a055c9cf6535b93c3e124143548941af45ea873d111ad95b878a75a65b29127c985ec3ef615a69a18424d34195b3e32a1)))
(br 106
(br 93
(k 8 12 0xbd1265ec3c8a8b9d1d2b17b5b879094b42e74756442d357a5665b5105f2bd37b9a935b8ca6451c8e24c4aaf4b691eb617c2f5324715724cfa6f8791908c9324997eb72782895c64b9a572d133b9899426564dd3382890d6e32af12610f9390f8b86f9bd6e327d46b0493b2a4c82166f4f99860da6560a327ea3110234af33b9933a79871272d90b7195cb56a484ae947b9947a7a6649d1795cb61e4b4b1abd1124224373578c9a165b4702233746906a74289ba3c9b8f60ea4ccdcde8d57d6e32b9)
(k 8 13 0xb5444256724dc9ca5e1e4dc4bd0444c153ec108342919848af16134c8496893d6e7b195a8851464b52142d1c0849d68e95c850a1d47f1061c4ea8596a3420c8c9d446551419553ac850aa115e4e6222165a262466aa75a384ae5b5f02d3d8c73799ad572a7087af6b1cdee6a492726337a194306d49c93d0d331984828f213a8a3a6c9f3c9374183cd1c3b95e9f0a30a751d8e6e83a1c6458cee04de0672303438c9d55e29c9c94351e627596ad41473fdce4225b31998852f6b70f5c919264a084e4ee44cdea61dc8f25c9f1fc0df3749cee0f52e93adc3d8315))
(k 7 10 0x54e6f27234a0a0a2674115b6552b3c49c49d33336789bd4527137a893793a65871112d143379392961ae4889432be24ee6265421371111e3fdcd57330a2a1cae8215e88b1a43142558a1d251a850ab99825c28ab267114a4fa25299a1a6e6e151616435b50c446b6a1c9c113511425fd2721b98794a6ca1eccd9444c83b44e1426e9e9388cce0ac1)))
(br 92
(br 108
(br 155
(br 70
(br 96
(k 7 11 0x13308599aac33c57e8614e66635793914b2dd4d3e77256534d62b55606b9aaae0614586143752329513e511871715acf2961028599aaca615e5599c57ab4c68f2861bc9f9994343c4666aa6ab4a18999aca255a7c8e18621d3455e6610d339598c99b3cee4649c9191ce8499c442198614c1b477bab0e9a51286819352734da389c8937d0a66ad46666303690ca888fb994e6681aacce9b)
(k 8 11 0x93d64959439385524f590aa30eb2a11aa5aa067381186c08c354e725948bb0ab599c4416ad5a881e6a2d52725584de1448707555ac46b615e5a89b0f2d528d445555b5a8a9b072ba8830ab595d46660a2298bba9ca8a6cceb59cc469a89139a694d2caa6c6455a6a2bf4d9c9358ce05225944e4d2b2b56431508b43e9a16a2ed0f42d3425b539a94449e6a71a89171179994c4ae1e93a0c428a6a0ea222e8349c8b3550959266acc7642cf))
(br 140
(k 8 13 0x1510b561b04cf05db0e1e0b3e1f076593d34b29658e963545aa1aa41ae611f832ed87510d5c19b69a0eb47096a0e8f7312da3b0e6214226d6ac360d2c4d93e5d99f0ce3549f23e1d1629a88a26963545361f4bb9911456c61115ad169b02a90c834f8674dad460a85875b047d1d82a5ac6182544a3917314196ad59c88127c5b12251e62a31475598d51cf37b25225281c0983638a8d52ca6adc51d041d8e2a1d52d5aca64f432ca57daa4e6222b74b4442969fba96b2926abd98965242d54d4a1ca62a30c9f2ad8303)
(k 8 12 0x41b0c6aa7c5d8c34e8c31e4834f820d869d1153aa529f38cd4266771353c93a834fc9c27c673a90219d5b0459dea6cf418459d49d254de9b0da19e9d9a90209b519d4154ea0ab514891651136122550912ad353ec16aa841025b4f88929a8a91521e0c11da1b0cc6224e3335185195131a054e27c8113e7514d3699e616224453133e6a5514e630a74499e714183ba0ca8a2422442ccdaa0d544cccde06744b5529348454ce850ce893ab0c10c219d5069f4dad433e222257a17a890ce53ab48e91d44869262bd4755a63a191728c08e754f8d2830abab6622b62b03103478cf26315419c4346ad8a894ab606639a842ccc089a896e66a7089a5a8608e89b1a0e4e1e4851153c8c11e50b2909899cf27512240d2d19e229513106099d0b291131d3484291c673aad536ab)))
(br 149
(br 135
(k 7 10 0x4f9dc4dc9c4f83cca4a6a353611aab1568f8b89aaac9f08da69dc9aa6e4f3314f11a29b2713d9d3e046d35431747823757670d5a674d46b1d36c314dad898cd5293f9362ac46a6cce2acbb29ac38b9292f42b6a148551a6a358e564b52b7552f4a9a6230351a6cd64e83)
(br 140
(k 8 13 0x57956c12a25964f4d16513f313057328e64d4eab2d84d9fc534be93a9e9626cb52be29e968d08b9aca7b1893a9e96ab31893a7c98a9c59d362dac75f1364c52753d2c8b9659388ec9d36534cf4c54eab21d0c1ac516086090b4b4d893a6d6a1767b1aac150b0c6a8a8a043b9d4792ac3543b9d56a7ba68bd222952ac136756aa8413f67544d20ee9b3aad662a323a051a8b56129c888d2c5456388ce42ee96b98156e339b19eeb60cf8705c6bb4bb2d8c2076ab28bbc29693dd441421fecf63ad9851eea33905468e67469476ac869a1aaa12228e8bdb29ab930a3cb509a5b0c28ed54465a35613730a352cbe13f6749c53d2c862ac96af727439888ed1c88ce49ca5b3524e5452dc9d0c9a93596dcd9e83)
(k 8 14 0x13111247460a343747c5c2346da6a6a17a8942a9c9e8a6a3573a389b2deb19dc536c658ece26b4dc3a9e720a68d034e333dd6ebe2a28d55a9e664749ca434d2422366b81182a8ee4a689b3f94d2c75b9ac464e5440f751a6e1c14f7fa8d1c94a9a55461ca4da28c3569b631712f34da994db1d9c07fa9944d5a6e1d4e146778bce43ba6a57ccd9dcbf97ea229ad5a9e8e28e2f33159063b4c7498cd6fe2baaa98d9ad6caecc6222ce2f8dc2f95c9b051a24a89ff06182c3ad87d474c3999dc47502222895651a154af6aa9e9b27a5ad41368d5a83c89d34ad42ab8932779889554e6a28d9a8afa2e8d11ab8a2f936a8bac8460aa33516b116784a8939d56b110349d5060be26f2f7150b56632d)))
(br 161
(br 140
(k 8 13 0x51cb45de728d0ea9ca8410a675593523458d399aa8484929428b1e54b4c266aaba3c0c3066a51e6226aa126aab9cc5c23b67151c9af747238a38d556cb5391159aa5303af93940c4f816b3134c2d0f6714d46b1c4a6b616a9f3fc9e960cf671354a6074706317e8e94860a14b58ec9d569b03386931aaf264b448c54b60ceab22aa589f245565b9393152c33a6a27c569a65216b318eaae06a714b4d9632c643cb6ce2c7392632da3851e63098b8a8ce4c0c544d6eaa8b3c948752d63a2d315425515ecc606544891655c68e2d751a6af460ee2a899f1d2a2b1ca64e83)
(k 7 10 0x22430a4393d6c44a2e7f0a8982cdcce2e8f23a475670eb2743a6cbb94d1128593a9ca8abe1d55616d5f539152c6a8c9d0620693cc48ea4e8926255e5259d0e252476a33309f609fe4e9b2ee1ab4d4a4a896e4ea7a5ad4252a1b8aa28a82b456d1d1b353549c8b59489f6aa6d8208713675b899511e1dc3aa6ed77150b56632d))
(br 167
(k 8 12 0x90a734701519a94d828d96ccc4391a29a8d50841b5460aa28d11d81c649890360cd53e1c481a3556232a110629b355091d870f0b997e668c8bacce5a4a5755361e223714bc81c3c1d66240e5e6052d99846cd4755361f7712926b31206c1a5a5a4d48ec0e1f573b84c5464c6074b1462738751e071925a4b5562b735a586acb68f3317b28e83a9a661356087598c76070f43846ccd190baa067928eada0cea5351b0f63a6c96898d2d46818a699e2b53511d98ab7515de96b54b666a7)
(k 8 14 0x1154b503064e7a83a683556b4d4c54622a8d0bb3d85b52ca60f68733d06b5a9c9c4493d6166616341c9c55ccc1ec89b1a062343dcd57715129c9e674b5a8890cea8ad4a6a236340e3222449d0e15a5f53ccc24ed527311c09733c8a3a72691339889c9ef0a759489f2e2a8881a667b9492f889d4566429a92f49e228d12f4ce421bca8ccc60b0e4ed5aaad4444a3e4d4b9384e48f472e60c13bb56972f2229489f11a3799dab2761898dd41deef391ab4781c64a992724f39546662d49f043ad4f64fd1c3c8691d64f3394c3d375b)))))
(br 102
(br 83
(k 8 13 0x750b68185ed550a6aa0c1d606b5292253034893324b03a08af90b2414ba194c9bc0d920d25ea06c9090d1d7a155a1ca53781c65064dc2235d5a8aec9d93332423255d24347a59199bc0c2d6225090b8190357481d1ce213781c642167581ad4aa833dd6c298539593d1c45541899cdca1a6b4155893a168890b4de3a69222755a9252727129250a4288c9c2dabe5dc5941c2d924ad0b40c3aa6a10341a1d6b438cb3c8ca5e9388340c2f55733ad90325a096ddd7b47565298cd446a90315aab4c90b056ca606832675f15aab206910834c9034b5568498e7164d068628610d3581c644cc51a0919909542ac5ab54bd04c8d343a0b26ee9a9c66f15)
(k 8 13 0x334cc9a95421992509c467864c56071904ea2b33129299564e0d681c56329f0c926a718aa8c16c3dad45318d5e216999ed3e2d54619eab1922ad8207fb1aad9f430c9226b62ad833335cac6788ca25154f840e3251d462067555c54cf2a8cf22aa33882853e55d6c26556cf958a0ca43fa8c3fa329f11994881d05194fd6c1fd326487143894d444c831e071994d053e50430a83190861de16710266af413b9fd4602f88f4749e327f55c54284e24584b682b51fd372c72725a4281a5327f8199d56cfa1a0c6090f325124d44d6071909f41851a249107f519774255f416489f0a0d1e327f55d0e2a0a72b07111e6e8312b3f9431479599c2149ca6669a1c5e821c66eab05320c710774b68263a1b2428f9395a062066d282bba6a7fa1c659e8f))
(br 106
(br 83
(br 90
(k 7 11 0xa65194441a947b0a598cda54d5b127a58b72b3d95f11b370566875f4de2a6d133ad9534ce6e7bc0abc14e724f441a6cc64e4a8c86d228719545418a87f46423395a5a1c9edc441853d2bbe95b4b4382727f289d44f5710ff7d34a95375f98cb499895d4563418b1a428326eafcccf60af9ca5b0b25b5324e2572d02ace4eb75afcce6311)
(k 8 11 0x2cb2d12d36c850907fad836da4853867f28e871522a2d36341841af6b4c56860da42da425e83a9a6e4e55125f41a1c565a8d0fe48851cdcbe2bd4b13320d4d90a14f622c41a154aa112145850d175f146e522a44a44ee1172114ae55088124459657210ea10d09b2cc4a9a66849eca1b0e2675b1414c66743af89b1174908daf9395069b819bc555e09ed4c57ccebf314862222ca79fc50d1650cff6903ad0dca20485de457e86bba136536cc42335fa1a8254c26ea7370a9a3337ca9690b2c6502a34cebf4398c565ac9))
(br 93
(k 6 11 0x4448526a30e3253429ccc42b0d1a0ce23d4c56e328541cdc5790f99986232793240755466e2be2e5399911215868d47851c85d9e632d445072b)
(br 123
(k 6 9 0x1d44da8c5194450d414da944f936c113615f2b2b63aa6e4252d2b13e51a0c969121344898cea9b98ad49ba5628444d2428d4a4f40fe83c69de2b4114d4f8419fd4611e6d57cc686c9)
(br 133
(k 8 10 0x4c48a84c94a7f96ddd471573b8ab9dcfea30c9a394645452eef6910623d1c368d6af04e6ae776491521d478ca8e868f01646f96cc489518319ad5f2b0c92f8af3591923caf3a8a1243030c999d3c64ee646498cb6bf433f8222c93fb0c4b4df2b93861a2d032be1b4a5a58512655722a96d9d067f119a68912ce93ad66210355e724c593438a9d4ee4c52b0794194b3f80ec6da59e498cb4eab529e95903b3973106cfd0c2da79ad84720e8703a3c650e9b)
(k 8 12 0x2067f46481893a0657e66af3a87740cfec90a39e63207f519dcaf25a57ccd92040c8eafd1cf3190ea11d5f12dafce4feb50fe1af36262752ea849954c541969fee6122989d44c68e7fafb25362632d06bb3a8f1910358d9251d2f8ca2411e8e13226ebe7708f4781855ceec98b9fd074316322d062351e4f842c64324ee6351885192324cf034d89b14315e9bc0a45510205472d0da26d22af6492d09b57e556b310775790fa895393857e060b521d7d5ec94dc8454539a38a3cc551a189f2069b32a51e06afadc64eb37)))))
(br 114
(k 8 13 0x2ee82a508f142449174ae829b93781a6d82ab14226c0ee4da6652296632d618264c6af1039484acc341207294c8509fd4a9b60ad456c30e7a4ccc33bcdc90a632b93849eb62969ea714b2b85850e049e92744dc45c5134914d454a68898aa07022bd03296e32913d099c69de2a1869e91e414ac30e967752d049588e034d9d46253694b75e8313e1bd477357cfe0de8f081a0a9c4acdaaf106c331847abc94a7c4a4b20ee7537a8ca594b3b94940d12a738cc686c9)
(k 8 12 0x28c9499e294819d428506cf15e1eccf50a069dada6c3a925988615284c52a6d0ee2f662a59e8c327c96a069504d4d83bd9ce240c7798a941566247af44e495c088ca4a38d966275051988af0a33ba0ca69859ca6e829d8ad0c256625289b50e5249caf0a14acc4a55d8a3a4f5309b3b8bb0ea7f29411ac7ad8fe9d5097a8367cac4ad3624b31456861253aa864e33c2a9d4596432504b4ab41a1c551a33c67c94a1857cee8cd0e63155e820ec6a9d7c1fc79958a1b192ba9c9c9487113638c0e821fc771894f6572d0ee20d37039888b0774194b12997a0ca67f50d0d4aa7)))))
(br 108
(br 83
(br 152
(k 8 11 0x143081cd57b371329697622c9add43c9432fcdc0d765a1cb57aab14b2bc438e32d6aad453e66a5828954289c66e4ac5f4d333af8594d2792523ca5a511652bf15ba834d965a4752d2898c459932725f15f8aa2eea26e256caa30f255969c68650c1b8a210f215795326ea3d0e5a49296a197e4ec9028abd9be8c2f7272b518bd8191d252c712d5ab54419153c897578b2d1e5abd0690da511392a9c6ea5955f96b268719)
(k 8 13 0x4a43cc9c6aad42735f9586a8635aa2420c67afb3e4ec9177a185e92966d0e2a4cc2ae4f434ad9f2d08927d923246a9927d46850cc6d51aac919e66ca4d31914916b39938c935632192d5192b5b483252a5ace464ccc2d4d28ec9d9e2ad2712764a335b14954d5fc09193553566cde2a0d26aa3b191434b592a316a8a93596d652e26a94c64af19c233155e9f423293b3c1a52a6aa2592cd115aaa9696d66c271132083b1c9c4492ec7335564748d2ec12f698eb36329129652eb6324cf9b8993549583492666c917dada5633c56d2e4cd9f7d22e6e8daf82bd6a4cc3ca0d935b2a622b6b3c844afec957cde4e24f5b19b2b0d52f6b6930832f54d95a8c5ec0e3321))
(br 77
(br 96
(k 8 15 0x2d49c8f22ac55ccd6b371271d8854e686498bacc56a40ccb96593cce1e594328f25acc440c49d2cde719bca44a9392549be0428a449b92b458c821119c1956caa8b89a48c295499d251908f8ca6e216514884dd43390a2a2849d39caa8a4fadc6460713492a97c464aa95a68b509cc66861274e4bf43c4d24c49438c8cf90973a387199cde3a8d0a398d6aaa8456d731055b5ce68621d451673c915388a2a34bf43a4849c8d21d0c94c0c22a156538110f8acc4f21a4fa3b07799827ecb313c83ead4afc56521547daa9c6b65ec46c0c46d0c4789998d1a1894e8d66f3e85c3e8ec2356a8a9c66e49d3924e24e97d2539c0954124aa2cd14b790e4fcc52ac9)
(br 100
(br 152
(k 8 12 0x49c970be7910e3c9193890b26445dac1a6ca7996d0c31c17c6234a5cf34f0c749e5642c34a163190bb5cb6868315e464b9843ede9599d7eea0f22d76f2848aa0651418318c494954419e4e375a1e44baabe26616297750d5b8afb2da1d24062954e84312e715782f70f4868e73094d2e1703177afccc4a4b3d7e2a23c458cf678cd0eeb5b2060d7656f53a0facf0ea2867131a5d5e0c2ccebf572676b1aa51efa4cc35b3ecb439688197c71069354a199d7c56ee681c640e3692f6cf3593e4a47128c8eb3cada667728d0eeb37)
(k 7 11 0x267951a493d643a8c234cdc3c8793a90620d032f95d1292ca7520e05459bc845a84a49487746b7d6cea53ca4da42167594d6c1d4fa18cd3713883eb54870c2755094f2664ce2b3715e234f20eea69988b0a99070279818691d5075b90a5c3a92da284e4ab0b1a43cd84e21f44693a651d45788751955424cc51cac3c95f5b03b9995545575a9cde42cf))
(k 7 11 0x22a4b52f4325a25e561314392f4312f2bd1a0c368f25ac8a9e63225eab5b2b2509159096b18e633712a23632284509dc46899d54633aa5e6ecf2621d456e6a4ceeb311332fa5cf20da4b9d53a4c48aca4288a190d0ed522a1e59e8d8c89aa0caa8f223529adc0c4aa9e234284ab29adcce1e4cc678d598cac106cf5096b98d0e5ac7)))
(br 149
(br 65
(k 8 12 0x55aec4863293b240e3714664e27b632767243c63a85211213c885855bfa86c65f2469a2aa4711ac70c946464c2d9a9f14d469aa93aeeb6892c612d8c95ede2868e51d0ba6858e3285a7eb6972329c8b1ce417e6b0f17ad1cb458e724d61e71b08858a34695442d32cd0bb93a5a7d50981064d163242d1934dd48ca172d90b3c5aa6a50d2126b0fba893b253a216bd0c7a1b54147b5a16a1d957a54d0b56565648a3c650b6ae8e5b31)
(k 8 12 0x14d8cb1d3718298cb43683cb1d2f0f19e0919397d563350f4b8c914224e5f55a244dd3e1c44697d56c12329ba5a29b1987a5ce7630e223365938970c749d564b90ec7431274dd3e17c9ab1d3726f2755831ce296d0c1c49587cd50b4bccc4dc38b34c603399a5442e6607e710e246e5ec6736384aa6f330714b894b066e734f89bccc45d2e59c97bf846b0496a2e974a867d9e6e632ce0d767238cd096a12b7174b8cd11aa19b9cd5e1c464cdd4d07199a169708caf4c94a84ab26ff31519dca5a1e1cca38c8859638c8eeb633c9114546b049a8c9858a350e33314a921067a86b33528a18ec6534cf51c666e8f))
(br 155
(br 65
(k 7 11 0x90c54cf176454a5ca70225303b88a5e6481dd6633530e26a64dd423aeee64e6c64e54d176630cd4f88e97d7647a58cd28eadb24a392651af607192c612383a6a6209f3ce65870ab3493e9cd8eb603cd5d9ea315b64a7c4b4de33aeea72720633cea0a391b6355af5223344d6c6cf5085d606a5af438a5aa5b266343)
(k 8 12 0x163075a198c9a9cc90a3254e6a4d4a2dec609436311dc0cce8693013b5b939cd920469569a949cd8266a7c2346b21823475a1a2ca658c49ef3530f333398c196367d0c2358233cea3045de8697becccc6af22a266c99889312ebd13398b24c622a2973398b24e2a3051264c12457a23a91305561a4288d617c3b31648a9aec40e62ab25aa101154bd0ed3315e91d1a582639a8ad8dea191d23a511454766b8914ba1b2692c11336497d6097dad8c0ccc2f2146851975535277309f2428db985147d46b04235826350fbadcc60d8d275b07d608ab5ec0c072975e8c919a5f508454a23eaf4baa5ac998829a3abd03caacbe8d60d0e328f))
(k 8 12 0xab25a8d1313048d9a860a4c60c0c2ed0e4b8d5a3d6e330f083304a5a2e42207478cc2c24d038c885cb46a97b1922ac9192489422ac8d0871f4cac9608a69252c9708ecf2b631828f038cdfe3a232c146aacbe324609471930b98cb440c55358c225d22234c960c652a10ebd31cb090349d4222ed5a5ad493975071b1c9ec214b4ec9d42454a5c0e62c905ecc6062f47593866c0d1633f674e44f92e33ece10f5b1293491acf63c0eea31d2727256d9393a2451d8e56d779ca5c2529ae057a075949aacd2f6c315b1c649492912963a859e28ec998866c5451d7a28d93310a1b1946cf85cb50743)))))
(br 100
(br 102
(k 8 12 0x33c8ea9c4493367d248a93967a044a54947b0481881a0d3a23c2ae068367844ccc24a83c9c0d4f411060838ad0441ce59e22b2d26696ac34911532763819370c6975854b578a518f1596d054e71015642292c32b65594a249d9b82aa8450a751529213aab28d42cf4192d15e34d2496863a492d524e3610a318d5f2153c9c50c3495e4a6075b538b997581cdc81903b18a757983438a851cac12738a9d5e96d0c4b6870367c642653e339034b577147573b92d2ae96a852e09767a0c7701cca363a5cee41a842394765d2e515273babe564554108367cac8ca8343106a58cf95867d8438d06867708b5189729613999a5ce34331abc2437719f61418a5a5c0d4f0b)
(br 106
(k 7 11 0x103077a0d8c283633bcdc3c823371c0c849695357cc66e1959695f31a19d490a62263438a83cce5154494310390d6ca1c541c55e20d2b4965b313ac2c9ba8659cd24c41c56b3d15f9b88ccc687152424cd43b494a146154a2750759ead66204971343afcc4a99339bdc62a6996827a7731ad414ca39692d49e6618e166d133ad899d7e8624f530eb3328257e63439bc555ea7)
(k 8 13 0x8ccdc1c4c3476734313141831d4283938954a499986a1043439370f295999a44cc929a67294853d2b3398a5c8194211f372566249652c14da749b84ccc6970b50e2434b9468301a666c131a3e865144b6629d1319984bcc686c118209f314e955579213b8675328650d5f1d15e4c430ce456cc3213c83cccc99ce499933bc985823133349c2633347c944e52d98a553a694db3c2741f6064c6be79a787719eaf0d303096cccd35f9b840e8f218c9032334509da4894d8451eeb3181ce4b28d2294e2b093d1a9b8a7aa3ddc18d941e4a29b0999e6ca9e9c6632da18a9a673750cad9332b7213caf44a4296536128f31a1cb64ea7)))
(k 8 16 0x10526e85aec7b92d85b540af156b7294499e9592710a6b4b616cd096cc53d2435b5d898cb45652e25a614f663218584994f5b1261f60737061aca8228f2d98d0e2a11241ad52d15b4bc85421492530341d6c52490cb54e2e75b85a5c40eb61cc9340e6e149318c6a5b2935535239843554e710af40d49b1d06871524294841d0e1640c1ccee53abe82cf05a9ab5b2d3294488310341a649395f0567a859b192722429ccdd4a081cdd36ab04dcdcd2b59488d15f2723c45cf290927186720e36594a6e0a0af26aa1949a421556810a54b88ad0443e533507bce60a142c3156532720b199b9dc5592913394c960a03ba4d432901b46194a8526a508524d56639a8cf8ca3d9ac1))))))))
(br 104
(br 140
(br 130
(br 161
(br 138
(k 8 12 0xb312759a0c5789ea8b5fc68636529aa4ec6ad1452d66e5253d9db242054e2f4247225d2d43ab2d5e525312c7351314d6d25f6a34734ddc182bd81a520b341d764e2b4569f4bb8de42a466e17b93d341c506156833e8c4acd22bd2283271293d74262c9c4af4a28673a2af94881abe62ad34d949e99a2cc336c6b5419290a7bdc9c5fd9a215274d6bb4715e2e64df1a9359d8d220d266dec6696331a79594d2b5058f22b2dd73ec6867a9ef69156d042d483a38b564881af66d136538af0e49b49ad55ad51952986cd045aaf6a8d964e5ce6a15e95136912fe8481a94d224da6848acc4aabc246361c483b1ad4276435a9343652a489315a9767a08548acc4d90620c75a3821a0c9eacec6b53e99d1f4750b31a58a9114e41a659a19b6346c0d38326c9324d14b99635ec1dee637d9e761277bb2ad55a9f)
(br 103
(k 8 13 0x14b534af304538a76c8c98aee36f6ab2eed7d2d979d1935ed9605a99d4ecba58d941e3c4586ce66f62a4861376589153aac45a0eee14ec98a7bdaad374d841d9c1275b4debcbdcdcde2ce8314e41cdc3388e18f2398d4e9bb2e97650b9ad55a64848a4cbd5551a4d4a29b33d26e2d592aad46ee2a37b296546e6af059e452220d6abd2a2a2d2425ca75ab663b3f04ba454e5ed4b93892e6ca49b341a38cb156a70acad4d3251b24f6e735bbc6c9f8b2ab68aa88b520c2cb1a97056a44b54191d1c44896aad53d9c8ed1e520a159e96b504f56a6956da448d441225a9a55b4598969304ac95d8ead64b03)
(br 108
(k 6 8 0x6912941d8d5527a9bc744fe6e4fc595238d9388d2bcb58ed34122a72d4bd818b52529be2577038e467a9bc767e970ab12aaf4792712aaf6589f1226d1274fa344688d5ac7536c1)
(k 8 13 0x11d4db0427d475982ce83974bc6c4f5695693e5249ea0c33d9d378ecfc4fcda16956a6c5eb2d822ac46d3fe1a0d3759c9c15ab50b4c0d5a40e3b3f3691b23b3f4dd2e042a7eaacd07193c756642410356d15099885ed3c56ae28ead67e6d0b515f8f9f89fad60605aaf71f3fbba5c2d522246aa54416a48dccb73f8eace7a0b3545572719a19a4ed22ab29283598b4aa4cd2069dad52f1b056cd2bd4b97b2366959810b4d46acd225756914d55dec2ae4f6536c268ea71823051e0a9a4a5d060fe40d2e21cb2a4cdaa927e4bad406f2d6cb274984895a935093715b5b12f4781b053642449eea8496516593dd51ba683491b039f9b4236064ed9a2a303046d46062111aad2652297538bdcdcbd1639bcec5a6925ecfc5445a2f53b527331b0b2af693548929066d08f349fd1a124c148c2566c5))))
(br 129
(br 155
(k 7 10 0x2b4ad89ba3d3451d5a2e74757dfc2b582bd92220c9b5a88310aaf0ee9b8aa4c17d155592211ac108db3d368ed91475483069b475a85aa437556b14214d25069a22b752cb4d0d371145b2dfd5a2f662c5456cc46294b0b53d9845458a8dbb8c5b2d368e4c4c52622bd94a3832dfe2a690af369ed92a7)
(k 8 16 0x4772e979fb3c1dc11a6adfe8e974fd8a03da5cbda431762aa48a9150979dc858aad0873792e29b218b8499b2871472fa5e7eb5ada6c0f79b1b31d29652c7abaad233d226c8a6c2456da4913677a5d08ee0d6b94e4423a5b1eee65cd4b2e797152ac91d063060fe2536b59f8c91658adfc335a3634d627eb54daac26e7e506634b9d8c91294c494e26d26c9744c5064dad45968f3bad92528250662544b5cf63b3f0b651d565067e2834b988c9312b2e1c9eedc30f21b2d1d2f3ba7a9c9e847cc54b67833e9ea751e36cb))
(br 89
(br 141
(k 7 12 0x24ec6afc9c23d1c8882d506a76068e14f5593855a9cc3915a28aacec6f20e7b2714e047aca9d5747d1892823e1cab9dc9ec7670ee28f93538971095ed1ccf27a0d3699489097a9dd1f26a7238970853349f246aaa7d9d3c4ed15b382467b3f1672388327a479faec283514553d9f9159dd554f73)
(br 157
(k 8 12 0x1376a8669234d49c54ad8bd9095b8a893455829fb14acab64fc17cb2ebd5fadc9e4a28a5148e22b5fd1d9c516cf7353836dd4546f72115e2b679c1c9e6ebb0b3da58a5d8498ef678a8b4b15514567e2f692915d1d9c57d76c9d6e4f550b3a6f759385a97d6724b092b65ee6f276286beb7272f7375d85364f672925d891bacde2b6315a424d2539375d8a722a752ec3a9375db048aab6ca08512e4c897569a62a539d429ee611a4cdcc8e9baedaa26481196213b924e8149a344251a1d484a343a85da4d1a39d08adc9d036512124247b995b4ba6ed5a69270add8cff092b21ab59628c52e6bbb2c864b47)
(k 8 12 0x18a23ccf31727210cba6891ba88d19e31582234baded778d11a608cfb5d1e43370a72ed420a75d91b890a75db557a5446788bcd52773526ea17d3728ea705f5ac5c4f54e4f702a122e46869425aabd243499286246688ba4c975ab16c6830b562a7ca285a95e2e53aee233f2c6a393f4f453d1d750b55d8d5b88ab29e8f6bc0894d146a8c54a53f3f8897127b5528ab8e0cb8aaa0be53aac5c61283a3e4c6285fa6a7a9bd8ecb27)))
(br 177
(k 7 11 0x11b13e24caf8a8366b69317fb986ca4eb7154780d92d48ebb24e533f14528ad928ba79f862a4eb59289f888cfd8b97222c6c9eeb5b41cdc49d8215593d3455893a1d2628e75474e6c16c93724f1b0e62b49f49cee2acb)
(br 185
(k 8 13 0x26cd922acb176988bb8acdc65c6c9f8cf8b84db14bb2f6c28ae5dc542ed1f3f9bd6c28e8ba6c9a82b2af2e066c5a3a9e7e60d47056d7eeaa39758adecba890a7c675dae33f9b9211596294798cdc4fa9e28e8711d9b99d3627d5b13dd9d9cb8a3b3751d4f3fa58bb2bca3cc49b97645d37bf88d494438af7fa3b04db9225368e5dc244d94753cfcaa8bb5546aacb47a694729c544c5bdcdeff159d8456ce3169616aad24556244334f69f2da9e369305ddd5159b8a726e7307b5a83386266a57cbad66ebb9f9212633705b51ca387b1b67aa4d9d4e29b5115d5a9b28e94dc6cf66f3fa580f7359f84fd9a7ba7a9e3683)
(br 73
(k 8 13 0x2638d252a3adb3f53c34ea397c60a637f93b2c3368d3567e1ab3f457a62448a9a50627e5353f41a9e9e2972718228a5f1a59ecd856b3cc1a0d1d971b147b28a397d7f56856a9c35456d964347a7cec51c3668f17131286ca1472fb3d1b276591151c5697b59c69356622b48d354b22d490ab58b2705ed5a3fc9eca2ca9fab4d215ac56aa1d3627628eaac84a3ad64a88cfc2aa8d354b220c915096506db2866670da244be594cf4b0349b6ca8362c9d4f5b00c521a0f4ea7a784dd94b291d67dc5212e2b6cfe6e27eab1829fd3c8ab2c61527608bfd9e2b379d86a8d211aab2fcfc66c9fa3b2e3626b2112e25f0f3b0b399d3619952d8b752f651e422844bb156b2553cfc304ee28ec113e1829f5a95ac533846aacb29479f9b4594d246b3d4f270b59f91e4854d2cb751275a91ebbc68baaa32730288cfee2a3cdeb783)
(k 7 12 0x4b6791d10c9b2da472237753d3ca6921678a4b144a6b2b6e2e7f370d94967e65c6ca594b9b965176365371514e4f49bd947ecf9383153d50e049ed242d5931129288b540a15aab3812434919246c47122f549445aa2363e7f5b)))))))
(br 108
(br 138
(br 94
(k 7 11 0x2b4af15e972c617365a38a399c9758aac31238a8e569a556831435784babc50c2ae87655696340ca38ab56d0f12692c649a06172aba1ac51e2ac2878955ddc17d576541cdc4bd564192624e764fc2ad5b3b8185a68e58e72a6c0e6e3143c92f0317f34a0eb624cb529a42a5cc986947aac156711656339058ae4e22c4da08b28cd434d94f21a52ead135b19292d68e1a6ee2e4c295a69b2a0e86a7)
(br 88
(k 7 12 0x1030e22870336a5c5787536aac988b2a4eaa26cfa2144d9f453976ba21429cbb714d67ab509340c51d375592f434788b23c4fa4d9627cb89439c9c54ecd19632c3ea6337b9838aad2625cb3a9c98b2c4b98759529bf847aac949d41f57298d96eb378181b54e8b08f2e89b033ef6539ba3c2aa2eca22c2bab94789bb1ab9b294e6a790ea1d6621654d9d4d266a5e86ad)
(k 8 12 0xb50695a97413e91a18ba06d48a9d8a5ad34a6826d356a25465a86af286b92cea1ad59a0b9d1e62cb14d4beb73704ba7d0609faee04aecc4a69814fe84721972f42c66a8a20d729f289752c75d3065aad227cb4efd5d5ce345a71acd34d0d5b3512229d8a286248bb8905daea156a157032063145aa4d034dd6c40e62cb2c624e07370cecd6ea137b1e36cb4356851d9656d6340e6e02ba2c869f13e9708714d3eaba1ab427e434f8a1a7e839b82cab5962bca38a6e455b3f4dad4ea29aa70fa27c839b86d53ad50329)))
(br 142
(br 161
(k 8 14 0x1733f4e453eeaaecd4bd314a594b5a8baad6720479076555af45964ead0a7b18a7126af93ad69a0ab5cab427b4f53858a34ad65d544d93d093668ad2973db3f1d4e4f596126cb0ce43a6c4990e296870e8a5a1d9aa7ba82359aa714ecbaaad67e6d09b27d5a06a8f17a3aab5562f45589121d962ac870cc8b4dab51a32c2e6ce1c6a29b5ab049f92240cbdcdd4b6081d4ce8d06b38a45560673f4196549caeaaa5766b3f3c93514e8d08b53a0d7a52c4fc86830b941aa215a8306941ae5568d1960f23b9a487538691f506935ab3c2b4ea5a8a5936ad1772ee124cf21e5e7eb54197316a5ea0efe1230329e106b5c8cfc2d607471398182d6ab3d1076f0712056b919fddd4e07d5e91422d7a669944fb169217b65163bccfe6e97)
(k 8 15 0x273472e6879262a30f4fd074f047b066e6598b0bb42c9b19e9718aa79fd3cb293f62cdca6823d9c08ea7b3d3c2d55629d7a94cde7f630f20f337678aa8adba9e55198a1226ebb15a5ab3c2985e96f6661428aa48ea79fdcd0619d5345add6e73f25e16a9b59c97021a0c41ddf065d6e6a79fd3c4793f4c55a4fd315ab2cb38c12533fb189fa3cc5c1cdd274b1270d74d29a63b189b2d4cf424a286714e5b2eece16cbbba947a5856d1511075a28a91364b9f56a62d343354e9bdd7062ab272ea2ecbf3735666a9c6694e97b1cfd072b18a21c5f13623506a910652d36935a93145c45eff4719a5aa62c5cfd96043a6e973118218a2ea832e56a9b32e630f0b54d85aa6f0e06bc1a6d2e52d6b4e459c55a298a24c21d5249d9d6b3d53cfe9f03))
(br 102
(k 8 13 0x4e52ba0a17110a75aaf48d9435a9392e46659632ca2d0d541967933a544a85941ad5562f49508328667238670e4b2b511b1091bb987924e670a24ac5b1bc6b154e8d050a9d0a949398885390b552d57a28285c4453af45a84199c4aa3d5640c31522930ab5aa0d4e8da688f111a0849cdd1a8315608d23a4eab14123556874188f2842c6b78310f630bda97358bdcd26cb15a5065224455ab526a72fcfc21d3e4a5674ac43dcd4e25220c41d2ecea732d2628a838188d445291556581a507294bd4f3d06ac43dce7ea74181acce5ab2c57cb1ca67ea749cd6b63144fad40bba158aa7419444196a751734e52b16a8353a369a7b0830a1315275b5388f046b154e9317a2d4ad4fa0e6e534534a0d8cd67313e83959351622c57b390bb9ad4e2ee674981a6529f41cfe8697)
(br 98
(k 8 12 0x10216a9b12e41a7cfa27c5d6626956ca44f89f1777d3ec44a7ab626e8dd7c4dd273bb9ac61773726f8d8889b926a72567b10e9711e255374f89350d36c1a6a342f82355a9753af426c98a9d6a4fc24c9f56cc5060b228853cdaa748d351a26c0fa834faa49baec0d2a9418ba46a9e2213f9ba0c1b51a4ba9d7b3d04fcbf374184dd1aa11372f982ad478971dc2b5422127346a3c2b52e12f434387b34a0d3e1d488cf49f898dd427e6f3f3aab45156a28ac128a9bcfd5a8d4d8a11e410b3f4997c8885dac73f10f09469ec24d7a17c9146a5d4f35)
(k 8 12 0x88a53a95e497e844c622588989a47b3d28643e624c44fd1b539eccf9e805aa1b69d69a5d033d26cb1434ba6c678bbcfd2e833aab446d725152e0eeb9608670e61eccf41d9ca2819d4eb9678073674dae5834323817d5a2d12e2fd14b28d0ab1565915a7d12e5685a9b5574341820d5a7d50c67d1485131558b16789b9a52e9547845ab49512a1a50a970be0db5533caa1c4694a84712e5dd3d0a8d0499653933976b504b9a50a33d1a835392b256c10cdaec67ac44babd1e23c97b19cc3492e25c2f99ebb5685f558cf25d4e8310e0bb2bd1f3f9b83cabc4fd47338855697d4e9305d2b4f211eaf60820d0a2b67ea708e31abd2e3045694e16a8d42d073f14f1b67d0e6abd)))))
(br 132
(br 106
(k 8 12 0x8d49aa49f064c550b57d0c58825d1ea1ac55e057dcd1e7320d772b041a726d5c81d47fa18ee2143a91a41c0d0eb98598a139819d47d0db1d58a6c24a975e85e91d0f03ada4398be4b5ea5e8e59c24f5e87d6d1708e878934189327d1b475d8a4906850ea2932b8b8a3947a2c967606992cec0d3259da4f1a8d0a9a4c7420cfa23420d0fad97c3c9f52ebd629471374d12e7d083498a3c94a3a0d2ebd8aacc15f4da181d566a69b4a2a8f1d16612c369d686096214eab32f9430963aaccd2bd4b849aa42e69a8500fd728b368456d26942af50624c8d81d57b4736d34418bd49cfc970bd34842945958855d9a58a0ea5ca141777325e766910a3f9061d52ebda3acd1aa7)
(br 94
(br 89
(k 8 12 0x21f3d97dcc454a797915938c8a72cda9d0fa3d9c11a2b28d23d1e4b4f0a724a4d525c4993b2d1e9e24abb22e11abb53e1ece2cb4d494a3a450f08e2848d53aeee73b0c5a29479a8516a25ccb9846dce8b93a3d664b2b0551b43fcd4ca1fe4a11e8d2167a51c2349792c74156720fe69929d5621224185b24e8353a1441c958a2ca852ca914e41232755965418b1d952f478ad0c12e859e8919a89712e918a8a72c420cda3ca4c24b0f58a5c20cab25e2a911c93b24a4f62b2f5c44951597d349acc439c5c5a65e1d67229ccf10abb9293958c5664a9cc3e7a51ccfaf72f0be48c9e2b653f8910a7aca9797a1424cb2a5d0b256289c90f4294743d8b3d5145965e60917a69659ccd442a4e2b3cd16849cf54dcc8a1926850d23737dac9266db2c951b5b)
(k 8 14 0xc1206cf19eb1176ab051e0697b2926326165897751c6922a4bac41fe8e93a0d574315617c284aba3b0576176abb18aba181aabd6350d1e2ca972ecab41cac819268582c65f48c9d5611d49c9d1758b2c11ece8a92b4b885a9e95e754d2b650b3c9707f4b94f33b672de596b622b9db388c928a12e8c2da50bab36d8c2e4cda68790fe669b64a11a6d25d0b734186d214338494b90a5f1733cabc1066db391e50b35264f4456634728f1b22ab4925a2cfc5348ace4ea64cee060f24aaac42a0c0fe9c9e4835344ab262a510978d347248349268a4e44b083429a4fe9724a5342aef725a3925628a3da48ea73459e9392f74d09ca049a51cbdce64b658a9b686a7))
(br 98
(k 8 12 0x14f598cd12f4bcf54e19592a157550dcc176ba9ed94668b325e7a4f6cb3b0a15d850ed2908ff250f64ba154e524679599d87949c94524ee14526c10ea8b85389745eb78908bdd6fb659da15668d2922ce564f48a8e649cd4ba19a8189f49a9c4b8b2a5cb2c3cbe2ca755390f2769fa4acd0a1e451eca6d0db3d075598e64da3419ebe27e76cd92ac428765928850a710aa2d664a8dbe89712553c0eba0e60baa741a8439a873b9eb249298227e67c94d208d5998343499252a492a9e071d)
(k 7 11 0x2bd734304da6a7acb03a9b556b103f9565dae85d9e83fa6cab2ec81a9e9ac91515984288592ace8e8589298433cf50b09f9d9219e83fa562a14ecb859d66a2bd031fc9286da1cf49f9830b8e8b8c953512632c24eaa27b1d92a9cdb3f0fe39926971433f81c527671553cb2ee3150ea07f55a9c55c9d176584b92c1e64a9f13987c5e9227c4e4eb1509f92d6443e8e16723d1f3e13e87cf70b359dacd62cd))))
(br 136
(br 90
(br 89
(k 7 12 0x31425c2aa5dec75d9795d5567e4e49f107a3b389ca3485a7a9e373d0cd4f892cfe564d4539ed2f322d1a7e3729086679761e4c18784ee4abb18ac12be4e07234b14c6af45141853f3562b3414ebb3a827d2f3594d74aa8496053958d060eac510aa74f917106a75dcf67f5b)
(br 129
(k 7 12 0x830ee21687b393d8b8971824750f67a793d9ba6c98a1667b2c4f525aa9311313169e5cc9bb3cfe3a58c989e43d898cf69f1b2164767a4a438aeb3d0879ea527b086bba96cfb3807e173d12962aab25adcfc0cd62c944bcf6c7374193108da2b1592a7)
(k 8 14 0x32c9b60456e7aa2984671e44dd373f46c25642ecf4d12ec5538adb1450b2ce7632b64dd760fb5d46c62850903375d885d9c46b14a153cfcda14262a9d2e1e44307d5da544f4aaa10ce4767e97678859773133c6719e790972ec262b3c76eaa79e82ab3dc4a82cf19a5567ac50cb9b54e4f66ebbadcfc2e2a69ec975387b85c6ee626ebb11b53811c679baec42ece6284b50a9e7e6d2e66282867f375d866c6c4a6ce32e87629433f539ec3a94d958cd53a5ec683063502b9aec3e89ecfd8b6311d59e4e4a4d9cf67f4b41841a1ca5cdc9cd6d361368ddcc418c22d95233cf25c42fd9e36a12b68d812ecdb1a0c3aa7d1d9fb154e4744d51dc9cc49c91b41a859693)))
(br 102
(k 7 11 0x29a6d5a49fd149fcac1d67e9594587acc5167e4d5451fd0fb18a2c3c46b04a2cfd669f04967f1d163393695b4fc8dacc14f3f8e88dace72b109fb1a3ac5a288dacc4b89746d66b187cf446e8a28aa7368a7284a29b42cd0a4d545509a7129784d5259f8b3cfe8a3fd8d3e125b4cfe562cc25eb68191b59ac61f290834f88765826b3fb49ec46e9a20656d078d9f9b54f0b)
(k 8 14 0x12f292aa4b8b159cf40b1c1b3c67c2e6b3903aa3c3aacd1a6783aa1e1694b044688f22e87a4eb3608468db559c83051ab3a2859cdc20cb30978189759ac423566bba2aa67a14f3910ec185b54106bb9b93627d0327e1b4d2835384bd6c25c2f66eb992e832fa5ea4f552eeb73f2ce4ee7b1b5993f13746cfb4d02eeb737419662ec9f2823a887649b413e83649f69a8e9032c681cfc5994f1b9ed15522344752ea909f2ec93a285dd169aa12ca28b0f53493a1e09fc6c3e8a8dadacd82c5)))
(br 161
(k 7 10 0x2cab341d1c3fa7c0755aa7c9a20cc91922d53e4d5c826d6a126b541d1c6297207293093249d56a9f3ed3481883b4a8a12e59a1409a97ca9d44f9f56b3d12e06942d94b5538b52f6970b54b8851b4b553a0e8e2e42d4eaaf9caf41a52e3c82bc81925928b1653a824d067d30a5e8a40c654aa2bd738d04de8d5e2becf65081a6d2f7b36859a5c57a6ca709b9fa3626ca757a4d6aad)
(br 155
(k 8 12 0x3687556acc4bec64bcaf4984192f47171b1cbd66bd2c61f447d8d262f74d057ab563a3a9a750ad3c8794997b1552ebd59d9418a672ed7a53458cea5dabc0ee79478550ea5397c56906574baf5664fd470cebb0bbafae23068f7b25e4c97b6349dcc31436a3d4e1dc97136b54983e87d2b8c64da4c4d85751cbd97323aed1e1dd3e24ebb499e42d90f14d3a8660ccaf47bd90f0fa9f13db496abda929aab6c69759cec1632116297478495394ed4d56d6d47139ad867a3ac42c55ac524d3703)
(k 8 11 0x2ca4ca38b5b18bd2e6368325e2c72f538b7d8c9f29c1fd4e292a68bdae64a473c9255ec2f9cd2f479d87505ba484fa1506990ee53a4c4dae611c5dd7e4e2b55f3b829ee69f14e935aceeceb327625e8e4189d85951f264c6e6b54982d6733f01626b25dfd474bcee061642b58a970b3d8c33dce5e0b55ed8c4c56b739fa0d4e17a8330ecba5c8790fbd94e2f76529ecf2f14e0739cac7874bcec41883538bd06939a3c4195ea7075428c14fd265943adad7a5f4bd1c0ee935aa1e176b8d7d0f37c9d675b)))))))
(br 146
(br 130
(br 83
(br 144
(k 8 12 0x2b4c99bd4c9fa6e4c6061aaa92137f9db1419337a993f53e375126a5567e22e6e126a926a9ddfc10d0681b242f6979fa6f556289393f49cd28312705d54e34d2b35dd6c544ad988796286915bc48d2a917757cabad8a99baec2e87956b271a2cc19a7b54ad4ad8599893756cd2bb057aa66262ab4628890ce792a662c9bf9490a1629653c88544d64c9aaccc65b0618757e9f93165bddcc30e1febf4fc9813e7f2ed1b7bb9ace7649c3f27f730d2564696a82367f7bb982f6133f1562ca67afc9f26932fe137bda36e62133f09341c9f26b3ad82a55bb9cfc61d7badcdea62b255a34574aa57e362e6d5a8d3c55cde6747)
(br 90
(k 8 16 0x54454726932a2b3ad9472eb5b167c785dcdecb51a997502dd972751a1c9c5457656c34aecbad0419934ab6b7310bddcd2650d4552207311075164943069206a9a7903a1b140af9066998ab456b258a315775b4f42ed5ba9965a1d46d204fa8f93498bb59d6c5a4c9adc0c819692da851378db2d0e533f1719e89f287039488eacc26a9eaceeeb3859ace6acf69e366b31778ed9e7e4fd67083cb8f377a1dcea31b0549933f628690d2bb598adb144fe9e9bacc596eab4d0e520f6bb14a9f26e27ee650b145d965313738e8564d2794facc2ee978e95e474b326ea3a4eca177c4c746487959a7ee743a885b5360874dd3d5bc6ab4a78adad95b2c85687bc4a5c9fbb82be3a87cd2ad143ac965a7c75377523a4fd466333)
(k 8 12 0x11b0c09748da48bb324b388ccc47566a1a068d9270b334c6cfe56453d2e18a79b9c742d8c53c840d8a7b649740d4aec6a6959a366751034cfcbbccc1b637672675b5d834b149886962975922e294c6c94849b16633f0694c4664c6be1ac9b34f5b207434bccd5b69169a8a522b456d949fa37470c6aa67f293685463b4328f273f8592ef4f0b52915128e53d732da6e8507f509e5669f0c54b96994ab666cd2629f9434fea24ec59f37439488909f9497f9ea94aa93b5da36d213f66b14ada527527b1d1422374f155c9d95262ca9328693a856659d43578a18c65991cabbdd1cda59d7728ebd8c3d6f1a324b3d56d33b2a6107532ceb628eaba1c9c28eb3bb93db48a7c0cb9accbe28e33d9d4f147368c523abdcba934352c6cff09)))
(br 98
(br 89
(k 8 15 0x4710f8e99b172122ef4345d9a770864f95a0df274268699844a5c6d16909022a0cda072973aaa4be0f2774d8948c6cdcae286b58bcfc2b337a18ad426b7274ccd20f22352ecd22e4baa69246cc4ab33709ec6e2e153890bb0f28dadc866e5722e9b9dee69309712e5f3c88795b39a5ca584af49f8a95666e9e8cd49c4de1e2b33793b0493c245486e2a64e1b62e20c9f4bcfeb63349bcfc9385dd666ec199c444688d60846a5c11cfe69a38479734dcae2fa4d762d212e935acfc94c6d33079ad8a9c6a8f21568424fe4bb349391256840b352e2b269097c3c251ac10348ea93948909648d98269acad53f3b)
(br 77
(k 8 12 0x4ce061b4469e6b6ad2768194250d0653d434bc2409fadc251a2349f508a09a499a435906d0da509a6eb2956b040adbaaa2524f33320cd21e46d2b4835082b4de0daad41a1c484126f74315b5b3780db3f2490d06674989091da8c5c0db3f0da3fd0ece545219b99c5681d587a8d3e3a9781aa4819214fe760afd66ee7703e87152544c1aca5e6627ea38c199d27531270308d53d82a68b8db51d9f88192d4f98cce6e544a89245452949cfc508a3d7d3749ccc94c0e8606d2aaa49085d2a9293245b6d09f32666147bbd364359064d469a27d5b3115f4de660b4b055b319382fc5c24c830fa1c4f937b9a22679f8c1879a6b6b5)
(k 8 12 0x99b040c939d6e42970a566824e667b064d6ce6975a890a665916a1ce66694a5829f16a2d434aa44467e39893a1ea92d6c75b4f8a90b52fa542d67e69015d5fc4cfcacc9d6a1265f90d6d7610334a4c55cfe6685463a669241a6d2ad5496a9fa1a0c192a54b81931b4b926a584836a84b4a52ad60840cdf1d0c137ab431b25523040bdac9e4c190a84498879bcd2a95d8bb0287092d9a5060ae339a526a926e18424c7334b354226b335a449a250946b053e8f)))
(br 103
(br 132
(k 5 8 0x2a6a5304559524d89ea5d478dd3c4f636a381528d2f6cb5b93acc4d42cb63adcf64ecb)
(br 144
(k 7 11 0x11b14730f4f1920d389548a949d31accdeca2ca1afb6d64a946865cd3595ecdea3531823053659857e8eaad645d95aa90ad4db266f332664cc930a1c1a0ca9854e6e668f9b856893e4e8e93056a4e4f5340d9615ac9305361370fcfcb290f65955675b)
(br 96
(k 7 11 0x13101d5291b51151a18ad4d931504177a39a48546d4597992860c2ad4d8ad43d976910f4cd5d44850c9b939a43a91aa9b28b52a4879ac87af45d43a40d0f35c76a35910fb697a50d69103b68b3aaf03a1d055a1975127e26e662d4a5a8d0e3b29)
(k 8 12 0x133133b290f4ce7b490d24754b29192208654a46d1933d348b30d223cbac9528b32ed1a11e41087a3682206a0db6526910e56cc6d94eb3156da42ec34b250a0694d86947b254a0c9658f4c48b332c3aa58e86f21ecb26c0eb1d1a55626d92490376263a1969b64a945d9420d68b2869b0d28f64a14ba0fe43c6935b2c8e94a474d20ab0f474a50219fd56479a732b346d4450e6611b5149c42931c4cfc24f59a8d4c0ce93b1855f27299f8b496994d8d3f81d0d0646c95206a1a34b195b16341d0cce11751cd3438da4c8d87393abd96153291653483194846cbe9354dd4498474d2932346e037499a4a54281a52650aec5e8a946c3c5482caa51a2876324d131dc4d440c64e5d849cd29356da566b5))))
(br 93
(k 7 12 0x24e46ad48792a34aa44687b19c5097d535b01a643594688797cab9530d35b90a4c2c88d6bd0a0d28549ccd528f08f9f90657d0f0a99f846c867699dcc8e46c51d0f4fcd35b8b82d3879dc25510fe24c49cf53b09f13d9d7f378468fea127ce606920d8754a4cbf5b939212b623666545330f256d65a8c9d6a49c2a6b9d455d34a3643594a40dd2624cb2a351e23c06942c9c6e932f87b0ca9357aa66eb3)
(k 8 15 0x2342a55608d2db04af2ae8619355d0e8e10b592a66e8f2be19d560cf599b8a7a6f310ab4dea3435aa6c5245fd934c4d2565492fd3d2e2b4ab9388e95aa9222182692c831a5d0a4dd666eb304bc3d662f414759c6d33a79fea23131d5a48e91d5eb043fb343353e2f42d8fea58ec2686182850d25a67a40e3ab54d82ea7c17566a523ab5196598b32e8b352b3552055d8ece26eaf4315756cdc2c68191d14a9fa1ad437816d3f575a5828f0ae334ad4bacd5223ab51435a99d373f027d1d52d0c4747f5a98277b387f2d68f1b0ab1563ba6eae2a2a1dfe8e1c4a916a182b53ba6e6f330b326eb653e3626a9f9d84fa3b6751c4fa3b57a1c252729)))))
(br 132
(br 135
(k 8 12 0x11b2ce59d9e2ec33d762332eb72b0cb26e9e5dd570b14dd1eb68d88730f5b958cb19e2a58a9b256bb41dcc18aa5419561562ac8fad9cc314abad99e839581dd628f2ac2951e5598cad94a55e5214a9f8599e8365d8c4190b51cb291119d9b2a58b5b4d88f26cbb13642cbb26c88a0d0f671764dc9e57532ce2f726314cf2cf93a989cb3c4d59e5ed44a89599e94926b51152accf6c6546a72b03faf6ce19e8d2f85f0aca34e66f13d3aa7c234be2627533c98af6ce7f13d6e4e27b770b3d44b3959bbcf4fe4f59f530acd8c21e4e7a2c4c52a262cbeee4a4a8cbeae27ab11aac593d6cee54c2f4fe8dd3ca78b1314ff5b14f546b757193039b157b53a78bd0bd62e2462a536dadd1d2eb3)
(br 180
(k 8 12 0x2c610b89a1a9426c8111e795884d90ab16286722b43286536e64a54d8dcf423c6918b033f88f578cf2c42c6861d42d754a5d14a29cbb2220cea781a5c539e48562a341454a558afa18cf49c97958679fc3a916a52ad961fc50d163152ea50ce8d08d458fe4ba842a3434590e087433148f3f83fc0d421a4439d4818c65d409244c4be4b85cd0e2a7953af4678831074317385b2c5451a1645cea29e9858b451b90b314b288e65a6c65a566321642cc662885aa64322d3683053a16594cb31ae42ad969b8a85798c18eca596ae9b4b82ca8598ea27513d2ad968352d0c9213b4ace773256539960a2a54192b39d8c53828c55962f4e62e43994abd41d4c94841b2c32d724d90e2a4b832a9c8517a5152d0cfe9d)
(k 8 14 0x28f9b50c1fd4e58b142c4b640cfe153819fcaf248b911eb142a94409314a94a4fcf2d51152154b4d0956293f514a19961fcba5552c742154a8d21640f366a83515d3aa942aecb15a18cb22b431b8288b2c519e2508ad0d36629268a09b50ca611c6f25ce6b1083659273396553441a9686b914224f1565aacfe9d24e49c9d9394ef3e4ee8b6753893a9596242cf959472ae2cf3928c542ee5b26f3ea289baba968646ccb4ac8d85293b4ba9f3ea2852c2eaf433192b15b4ad1e1fc972229dac4af4d82744eb12f5975317609fa5e8f5b4d8a56593f95dcce656d3f15d3f8529fece42eaf4307721d4acb81915136cf25c40d3653a944b825e870352e3493855c543fa9497a1d5cad8cb2f467a367e14e8adcd038dd144688d628c510a5d14e8d528a11e4855ec85075f)))
(br 136
(br 135
(br 89
(k 7 11 0x5a95b428949dcfe9f26a2525f252cd62a5c49c2ad9ab19984dc5cd58a9e42349f2f576102cd8a82889740b348d62b044f893d64b211b45163a298411b5b24e9bcce8b694481dd27aeccc6ac54f22bf53039cdd174b9593bd6c9b8ee0975f0a3374bccd3607f94cac24f494a62eac8972f63754d6c468a798d2e2a64e24f592a66f33668a911c54c9c99aba771278ac5d729d)
(k 8 13 0x3da0d330b14baac43aec4cd6a6090e54c5c7565a4c1cd931316be31462d7eef334b836ae449d175886745c43a25729d22a54881a8582c521614298ac4c5ba9824c48724eb399d175653ab5ada6c6295b253334f845577530bb548bb9389f2ed8b5b4195b4ccab2e622b832f6a631666bb478398c5456a6172b6c542c436c581d6c988b527494b058b334dcdc4e92915fa7a6f334b90b26c8baec39906b195d4ea243156d9b8c558c8311e62ccf2e97ad95324e9bccd8204f4d25cdd5635aa0d9f2b256216b116a9b2b685a0ee619eab08aac51e559cc2a50b49eb683b1885d9c16a9b85d3c4d85754cde06cb))
(br 155
(br 153
(k 8 11 0x53455d6c66d7c4ad2ea909d304c946824d3eb54d8cd54827d9a8d07bad91ea9d7a845ca4e334b523c669898ea5d523045dd7cc48c4c752ea915340c9f5e13e5d91d1fe245082756b59938b117595d651a812be4753612c753131d54a5f82b313a56cb35d8776483627b19c5a6be5a4ead54eb251d4d8648c9b8b5453d7b8ead553310c1ac8b6ab3694d99a182a2d64a2aa63a12939acd3e0f6a70973da6c730aa335829f129608732394ebb50833cb3b191d60d644fe3ab489b23ac106959d8eb2892d259875625699f842a9c4767e9b1daa4a683ba7d9b295a854a9c19c5da751e7311a235314767e049c48a25a55219d6a7b4ea6d92c5)
(k 8 16 0x24eb5169408b50a966da67e5b4cd908a6da4b4cfcafc86a612164a9e06c50a9e2432d57312b554b35459f9532077f1959fcae433d16ab48b4d54c981ca412ec5cb84db16aa2d44dd15920b2dd5765d6aeb48c5c6b040afa357d62e0531b4862a7a690289538959ae45ecc6eab52fa189c1aec62862e257341a06c9afd144a66a4a58a0a9b4ca44a58b714f95f95b367e2c6b5106262b559aec1069d306d2181a6d656a64b164e08dc68214a9c699edac5021acf5613656566c539cac17b593258b5515347869598284e6c5b9aee435b05c9b4b516a41a76aa4f4b4903bd955169bdcc56a9d648c4d8c2f4b9c4859e1d63b4ad44c6a6c9938b193f290cd94ad49e97a16a9b4eb258b15))
(br 100
(k 8 14 0x4c44ed144fd5362c845aa8a1174ea6eb6262b522e9d65c5493a7e4fc42e62b5ae89d4a68a2d4bd2168ba762a4a50b2169d093a76b745029d373f13f49e8a6745d3a13f4da77631524885d74338939fc1fcb54ea6eb613a5e9fc98ad597153c8316b685a3485a2abd90d5413b555c933988859316aa744ce62b5ae8314c2b525299881e25294cc13703adf24924a49989b526b6c530a7425d1a56c2667b4db153aa9a293f25cb511a85af49fb16420739fa673d17b5d4fe4c5455aa669d127a993309b9fa0eb6a78ad7c2a49fad6ba2d56d18a99d151a3145acc45a90b455e9154ccad93b8a95b4fcd5c56a60bb5b0a94d8a9a7dd6673109b32e2a13f49d368313673ad97509bba853a6e9ec599d153b69)
(k 7 12 0x4548aa173124e85d6456e8a56c8aa163553a42d7b31b48b4c9c93d14a2c86b2891064fd27599271ed6567a164fd4d0cb28a762ab9062a62939d93b20e072912b145adcfc2a839cad8321628b1a7c2c6432b66826e2a9d1278ab355627e2c68193cac3164216944b145ca7454b367f5b23a90cf414f2b9095358ccb2c72b93c2c5d8b30d29f2eed258c539669f166bb5cc556b41))))
(k 8 13 0x5ea0c9f1666293e1a55b6915b266af15f4ce87034dce415e9dd9d4e2a24ddcc4dd6d66312894e43f94eb9a188905289357ce68663312546d2710895c849ab6d21312ceca932a62e2751e666af12645e87039ca6e6eb50af988b6ab4f220caf4e83b9cd5340e8224e7709739cec4c4e6af2ce2b58b03af95f2bf3320c4eed231b3baf8c641d9d4e05aa6c2768a6357ce45284ef12a5574ba29c9b4c5495689b0a731936af4eda426ca73b87f546062d55f41a18ada6c58cef3b09b2d6a615f4dcc66611e5398c99a6e86af02f751a192162d6d334dc0e6ec913e1fc8bd6c3152e4e5314eaf5670f))))
(br 149
(br 136
(br 142
(k 7 11 0x18b21041c2e7e29c53c2e4264d3f93ad43f9276c893b65069993318a3170e93c859219e7d4c425d6741898a9ad953b144c67a99cd4a993f2c6cf41a67275ad2c99a424fc4f5534d2ce1076393b3d6a3649accccd1679ea6a4ce4eb555d045356a2c6cf179a9d35b2166cf908b1c9c2d4c1b664e5558b65306598d962cf67e24f790cdb28a96a9275aacca685659b799fb166737)
(br 154
(k 8 12 0x5a445e66d515b27e66b4b34998c1c4a5e588c12664798259d059aab3126ccdc4ccb159969266c14c57609fb6a7498b6425e626792759c244a9090d3372551a2ccfac162931196c133c4267a49d1799acd7a12e4a4fe45e664ced2b3095998b362a16c166c3cb78cf4c67a262a713194d74b78fb69aa8a718ca696798a0e9607d1726ca0d9f630be1cd83530b497355adace4e284b32a659841aa767a5de45a54dc095b5cd567220cb31bd4198245d2759e4c5554b4195d59cc61e17993b04970cd62a9c2d2a7afa4e8b88ba4f9387ace66b5)
(br 158
(k 8 13 0x5345a8b5198b55897516b3f2ea5667f890fa5b6b75346d7c9c99287c2c21f5b2834d03aaceb64de9b65468a72ea399069713ab308db2a834d16a236cb3faf93343e16cd152166a9879374c50f2624c61ea99c85caccbacc49c845ca799a6e621539515331574c1967399fd7c4d95553c2d6a2e457e7f9590b546c859b36662775b908998cacfe433750832a7d9f82a5069709bcba9e13216485d937091069b884ac5369710699cc4cf021397adee421363cba0d2e2766eb387917133baa542b61d67f8199cdc25e6eb31b2366ea5fe3659c2b6755ccd9b2b13379f8c0a5cadcde428319a0752a8d37526ecd2ce7e3644df022bf9798dd6660da55252cd90a9d6ac5)
(k 7 10 0x24e4cd1b650a153aa60fad993859552bca9d8ab518a42c5ab645ab1552364c58bd049f88f29c3649dbadb6663644789d59ccd5216ad993859cfc0867b5389759ccd8b3716643c4e94f5f167274690948487a122f6435b6284ea9d2143c4fd3153ad616d5))))
(br 135
(k 8 14 0x2a68f14a294a242d421435b54e722950a8305662e8da896593acc54d1e25d3114254d2ecf418bb4f458d673fb3c33eb2236a21975914246d444e0e6526cb6309c5c525629759cd45e8c1173a9d9d0e17b294b883112236cab38b82ea0c38953c4b241a4d9469175088f2cd7a2cd6225c4b9528f26d93650e236450d9507299e89b18c4ba62732622f59e8304bcece22f6da2f5272cb17a4ace6ac504bb152721859a152f252b2dd42ce73b190667b48559cc5ea0c62a2e11aaed964eb3ad817b974b90c62a16c1059a14c1bf8d960d0b19ca4e7eeb699ab3422eb39a88baecb6b168a2ccc522e93aee7608941a742b6c54bacd7ad5)
(k 7 13 0x28a8d2872928650c4ba34cf652860d29ca9507350b499eca097ba983699ab3465982c9865a94ce8d9c4cfd060a79fc9e871d262468faa2821713750a1e26a345216cb2c685a4e29d6ba1d96d254ca7142284b2d7f2e832e64ed3e10a7117a8309726e86a7b2da42faa72d87312e6d2741ce7b7507320e7b615084787f539257a2ca8342d158a21498a42af27657d15aa11e64d9641d2c13acbaacfe3ac9)))
(br 130
(br 161
(br 138
(br 142
(k 7 12 0x65ad726bdd4451ee7570b52ad065d55153867d5d97034cc999bfabcdc999499f8d5586a24a582c52da5469229c2aec3515d606999fc55d5a5456a544a88614f6af894496507fb3c0c3073b579493f5d4258ff516497b55e929b)
(k 8 12 0xaf1aab55f53d2da1b4524f291ba83798cb98de9b579332d44b93737ca582196af141b096fa98692bd9dab8a72cf7522ea9e66d2790913489b4fa64459610d3652af413189bb0455f122d6ca692ae9f4dca71aad1322bdaa1aab5424af1092beee27e7655d3fa9e367a2442a37dc48631ff3a5d2657a2ca631333ca6c316d24cc6d3cdd40d29b3ccfd5ac9081a0ccbb49331667f0d294ad454d3224caf6a9b6da5a40695aabed3994267a2d3732d38d2de9985aabcb68cbc69e6d3992660eb333c96d0d2b2e34da59523750cbc6b055a19c9729c4b95c52441c24beb24ae1696798c5594e7f34d94b7a4e9bd4c41b557b47))
(k 8 12 0x5942f6abb2d1cab883b2b1420c122a762b26ca0ba62cf53f291375a98d01df12695aa6d5a2b4c693765a3826ab434992b51935127b0924e2b67e54666b36293d266ad11e57b245845a97b756485accd5a17a1755232c835ab248189b99ab7126929a3e8812a269a3865b0441ad42d4d254dd45a4d254d155b651274ccb3da55b4167c5c26ccb4de524cd9e33d4b0a767cfc2ca933a82a55a7553ccd6a55c3554eb55241fef62544db1465976ae29f576098d30433d2a29d8b89525230314f4d8b2ded4e29cb52b24a49ac1b6ccea31d))
(br 89
(br 153
(k 8 11 0x18a970b8ddd2ea3d248ea9c8785f6291523acfa3862d448a9595a8b52a4bf6d0ad4dd262e22290ddc2d5525953dcc5382f8ff1713f275586086297c544c1629defe5c5491cc3cd94b5bac5e1e5dd5115aa932e0be43c68bd446eec50ad34902354ea9b4bd6c29c2caec934c8acddeca88975182ac91121e34909837762856a85110b2dfd26430afc08930b6ca2ee238d0af4451e444593dddd521e5111118aa241e55acf3142d4793ba4d3737)
(br 169
(k 7 11 0x11517a5eefe2bcbfd442bd5134893126c50aebb608a9306d6182c5b0dee4337222454a7b6888a0c556229724347ad8626cb2118b1518a315898ad85119bcfc4fd09ad8626b755af8c698131b65b5c84bc951c4c566f27)
(k 8 11 0xc9a0c88ddd8a9751cba89e9fca0cd4c5c9c5cba8c5bd97b9084458b7587cdcb093d5085d96548b157a18b552ee2244490d1c88cdc2b8e717b983162f3d15227ab562c47273f1559f8adbd93d17b8927b65348629f53e0debb4dc5ec3daa4250f4dca395f43f3abd2be87b2c27e9b11d19651551a6ca4faac9e8316ca5fa3c3c4990f3f94f5fc9c9caaace16f87d6cd55062e0be538ef519b90f31257a1256cbdd56eb1522a15eca43d5f1479bdedab21d191522a57caf92e4287d1c07f62c3eb717c988bc248b9770f16921e77628c6d1d77212a256c9f9a8bb22f0f31b4135437a7d8a13da39cd7b4dc56e73b)))
(br 101
(k 7 12 0xea56aac83b293f272534b0ab8acec4566e049ad537158ba9607fbd90f5954139c56777322a15acf06096b7b55d37159b8648c95e879568bd84b3c0f2ad3266e116ad41c564f5305457b2f6b6a268e3fc54a74d93729c51d162ac8f8bb3d5303)
(br 155
(br 153
(k 7 11 0x112af1823c82b583a30e75b4b8b516b5129615b7115b5b21b053ec50793059e27ca5a4d7629e32b04a898230439d6c2f7711d6095b90d2d8a8f0b5889215458a1b41d55b2147552a71115a8b5a88b5285822042a55ac915a54552c515e11253abeca316065d44fd3622b5258ba8c1a6c452117549c769e1e4488a754b24142c5a6b05329b)
(k 8 13 0x14e2fded27211761362fded27151762c224eff21a3d2c14f7b2ee2a908a7549155c5474d9210bd4458a27f1154aed0622abb22a90b1424c499dd8a67a6ce75b222938568a95d831b27b2ab59e6902b365b69598ea4d8a0ad2f6b36567b046796d1925eadb8d6285ecfed75b908bd15e5e888a9c132bb5ea0c8f270bb27d1e1dc3ca9d26189becfc5ed4506c516ab684b8e857c9c49ded3f1275756a6e2b5314e04bb6825db55b154d9214545a887a437556d9412eda45cbac555a692daa69ec5ec912d62a2b55115b7590a9d8b03))
(br 83
(k 8 10 0xbaa4c41d4c62a3b03103888b9a074790cec5497fa885d4bab527e54b262223b5115f65f4657c55abe6bbb95f3145ac746aab5377590ccc8891db988ea22a91224756ac5818536a211168d06bd8ad4e4e4445bea681c567767062c552149a060b54d8912d58b1528e51d934998d51ea72116a5ec467e2d2324daa91360675f25d8b1515252d8a0f37f57cbfa5f2e189a8d34536a2bae34629537fbbc86661e49fa2267222a92f44fa2220ecac522249856d95110febd41d4c5e8a10ccab0bd5ad2eeaa8cce4f5b)
(k 8 12 0x20d5260b14ab103548836285fea31d292adc8666cf18a4f481c744f53388e8d2a43c6291da888eb157751d822f7514accefe33c569032668707b81a5d52c5a49332a41e59ead0cfa6899a8406d439a556454de9356b0481893a7c1a4678bab529498ad54464cfca89827f04d3ea7a89099a4e774fa8e56a4e2ab509784884c455254517454b489f8eeeb115a88197588aa42ead422f03a389d9a61e6db6899b048182d4969799c5c3a8c9a88b53c826a449f60c869a313090c4c3ea221f1184aa45fc45f130fa8ad67a1525aa4d030b5454d279054a4e433f079a088a43cd240ca992735243691d90353c9ac156b16b69b))))))
(br 136
(br 90
(br 89
(k 7 9 0x3142753fad89d46efebb2671d13aa6a724fc62a75761523058b338ecdc3162a18a93c56a649cc54f44fca6365d4c11153aa6c608c10fa4dcfd12c5add549b89b22a62b049393662a76b61371522a3163ac11369b9729d9991725e370f)
(br 101
(k 6 9 0x1ed0b2368311b52ecf1d0fe4d935115ada169b419593648da0c59e371d49dcc364839a88595d2f64f5513d2753b4db262a4dd352cf0b8ed4c4e91756c7f8a95222a9b59cb9a9e1703)
(br 83
(k 8 14 0x99d7d552e24993d23b0b8189ea3a3cdd418ee6475369d99d2c2674b272a69342970b57cea6d0754da74f620c9edcd5f2e68191d99d2cba2669fa373d1a7b88634189d2071bbfd2c937713d46ea64f51d8195f99e5c99a724cd036489fa4eaa2bf33bb8831065cd036486ccd4c532681a6eab3f03f8cd7657d9333cb862d54aaabf532973393d6c26e963149fa6eaa0cf1d27ca584e8da44ae63683b98836640b7551b34b298454eab941c6ea60833262a083cdcfc2a6eb4b8ec2caa89d64b16076718a9ab1a2a7355e935a6862cce3b37)
(k 8 16 0x127054eb6999cc34a4d3ec505daa44fefaa6b16b68184fc9d3a97abba9a0cd19b25c8f20a5c2e3b0314b87abf33ba98243d7523a5bd0bd1a54b9b3862c0d33ab9034cc21821e8d2a2070b5cd9d0e1fc13ac94accd2e08b8eeea3253b7d1934d27e5550f18999b26eb3d27e32666192b8ccd399eb5460a7e879174bc43e07670aac9c3a4e44eea681846c926645e070fc4e753a49c93876ba1929d42c99933579559fd7e7b15093a595309d6ccfeab35ad93527e8188627f5322b034edf54d04fb0441a3a9d3b8a6d4cce9307d09fb88c94eb144e94554f3f15bea9a5340fa4b2eb4fbd8acb658b718ecce6e9b))))
(br 106
(k 7 12 0x15b2b626c44b16a71509b9c82a6fb718eccc09d9ccce6ea126e4f51b0269cd3a9393d5489d4258b5b0c52a52f3359c3c275364249d09da2aa50622b7d2b75d4f493a1c2a47f4d89d28a83539d42c53615b93a36a74dca62eca741d7c4d93729ceea64dc0c5adcf51d548950a94ad6c3d96d3acdd3a9b1121d4574bb3d475522be4f4af3aa6c874ea9e66c9)
(br 98
(k 7 13 0x4ca75667d28a27e2b55060b66671d13e29d76126c12b609d47aee67459ba845d858a5c3e93a8a909212a99ed6d36274ada0d0303b937454752f339b82ee2b3703ea762a45e8b5b027c6e7d4ea3683236274c19991707d4ec553dada5d670f041cdd7626d4e0b28aaa7368553e899cdd3d9f8a78d8124fa9b4ed155254c9b13aa713628aa74189b29ea73d8484e93e276cea70bb9f89b4ecde2ac9)
(k 8 13 0x4dccc9983ab641d66f33bd9412673754a6aab0ca42d2a15399cde72c91662a90312b33bd899d955210f4f8582e2516c976832ce6b0f09eae445ac61e4f592266b3b254e0fec943d961577b4d4a98795553628b7d132793edb499a6b1d9b82676d9ca3a9b23a0b19ca3a9b9baac29ccb264514ce4e0cea7858af92d690eb3726625481b2d6226e3126f335c9245cd964cd9b0aa20ceb5522eb10e613666abad9fd36c90c958903193335c82c60656e669b9b89bc0d964cc135375b136998b126eb67d59c3d3b1503991559c3d6243c0aaa714f9ba9b264e27a0aaa78ab261612f41dcca9a4e56c978acdc658cb4197327b1b59c3e6abd))))
(br 132
(k 8 15 0x28e9cac451d1bb9a87352be29d218590ba982d2a5539b429712a694b9ca76865d45ed8450c9b29e761b54229d17484ba50eea2a4a750ec33d6282c6b68ba6c831274d93b53d4ca6d0daa273530da4ec0c5789d8184e6069d4dd6c488da1b52a2177306655906163732acbb8922ea9ce53acb0ba4e8832f77310681d6d4e174294babd2e254c41aa65dc4a75962745e93b6514a5957b7513a294bd17b199564199b65a74bb89036e56ba2bd3ad5a1da45953927283a989cd4eb627655d178905dae8af4e90b5ed96875f8ab242c53642d96136a526abd3550613dad84bd6ca4cd676c5062af6b69db55670f)
(br 106
(k 8 11 0x2fe51ea78952447460ce686632d215b7b27d3244b149c95e0af56da4d29b27626d264753d5c8b3266474c4ce6866333e56c9da4ca990f564ec44a7293bd833d7c4e4b93aabe669b9bad42d445cfe6284eda4b55ed6c315622666a5aced670f04babc77398274e6afa984babe6611baf9075301ed36af999075b5384d822d367741d4c05cdb4ea9b57cce6e2ae27537a89dc237a30feb15389126f514dcec4790b26e2c98d4e4cc9d2d414c6a914dabe86c9)
(k 8 13 0x1822b5692737d5ed0c23a750f281a6a22f0a14686b1568a1ab4348fac152a6c9d89f982a5beb144c8bb27c5d8af1ea667a09165cf42e6871d529271962f733ada6c5d4c122f3a22c2ad9e3a236793053b22f1b4356965505390a0e355a5f57b4714a56c7408e98d1e18cf37ba1cd52714a19d3f3040ea6799829cd42e6f71da19e55a9b9baac5885ea7256d9d4e26c49ca430536a52c596286a732c092a59ed8432e3ac12163c8c9935b3c74d2ada0841d853350c126af0933bb0686630694fb143e8b1476720831d27e94890cce3a75568474faa560a6e6eb505a8b14b8b925c7933d1e065dd279984dd6c5cc60a72badec1a54a58d6d370308f6294147452932c10c14b8f3754dcce6e26c8314a4dc3c8cf47bd83391f4785c0d970f))))))))
(br 140
(br 98
(br 130
(br 161
(br 132
(k 8 12 0x6697aa1024d1f3f4c62e93850b24a3a44cb0a1c48910912be0c989fc4bd1ca2835ea8c0c9cba5c64c5c98d1d462449f06aaf662149a8e0e7ea34189324a32cf51d4d8a59072765aa4928a34c8cd475522651d19a6a9524c9468217b479888d33466a7d1d6085b2924aa5c8b849b2a9249c995ea0d22b326a4769629f1d2d97136883165c6b253d98851c66a7d1b413241450605fa39927f28cb699132918a848a8e11da8cff365b0a34c8a4a652283598c911dc89746ca074f2fe8dd9423abd3667e4760777024723358d89981d1d2ea7)
(br 138
(k 7 14 0x4fa449514966984093569494ed4e4fa46fe32d494eec632d4926aa4b353b8dd04948b32d45aa0c5996a9fb1927aa92949c30a8337a3d444ed3f5682ae14bda3cc451827d9a610795194e91b0963654184915389ad8d6acda0b64488a691a9b4f89da456608d9aa455ac109b2697a17b5909a5ea46a254662c9)
(br 159
(k 8 10 0xa748cf4494c18ed44a8a842cf1e33b69092c76e75154af4509690c9476a2a3548476a32948d242d52e2d45aa5d3e5456f33d462456745c1275bc6a7c45d52a34788bd6d3653499142cd0a307551e36a227ed2a923a27ee250992b553c0c4dc2f523971429351853522a919aa112e125529f1220d25352257c1897b7a8d0621c2d4ce4be0c9ba4f5b4d8bbd34c924e48aa31d2c21a4a6a7cd5b89b4bb9518ea5d4ed9)
(k 8 13 0xd90979b9772d663752622b69bb3a2e5fe6ec12ea28e9b60d7454819d52890949528141a5c1dcda595291ad22c14fd8c06226506a34882d6c9a6932912ca8eb654e11a916085ecc41f69a5e95c2e27da697b651064db5441860cdd1e94a7c2cf4d9e98d306620673fe344bdee4b1d54d4426369575522ca91225b22ca830934dd96574d956cb2da5068909308141b2d52b3b193b079508989e4b58f34d0cbb8da448d755365ba841898dfc67b2e978f14d4883cc94d50f24759650d35526cd953ba884da4cbd9673b2b66c8143552f98fbfa4d974b0d92c63cd74ae9b37b49cdd83270cd418cd658cd0cd6cd8541538a892766b2c2a6a248da51213548da41236953d1c9addd2e2d45a99aa1177648a0a5e8ea967850551a3aa5662b49f0ac99b2549acc51c87ac86d66b2d831b))))
(br 173
(br 155
(br 144
(k 6 11 0x2f55d142366ba5457abb16593dc4574606ba7919ac1b08c11661e4e78792d1c9f860d65310a1142bb468a1568795ea442b4ce60b36c205515ac150b364a277590a14ee621673bacab6eb8d)
(br 129
(k 7 12 0x2a54758c1559a27c5509fdc53f115489b0ee4d8cb08dc4a3d9a9f60e345659a27a449838da88c15ec5454e27d838db085451f8da6a440fb6327b8d12f5119b755355266c27e6d4fdc4a6d1d4ed90cd324c114da39e696306ba13556e3429c3da0f121ec0ea4326a7d0c69b622cdcba0c9b4fdc67e2449718dac81bebc0af4f290879749a7c2b210ee33fd38a12a49e87b66c472e8332ec6b5)
(k 8 12 0x2a2609969dad45a877bd94d57d825857a58e769129a61aeab1b645758620c60d76b31115a9b2ae83cd36f6c3c694d16516b11c1dd45982f57711c1d46e25c4545815ac949ddd4aeaf761b1c9c446c6182a10c114e83508baaa4a0b052773014141d8d529f66c471a4449ad8cb0841a8457ec293b9835acc4697b510ce1669fb1b36238d4889ee0d6313d13ecd419755849ee2527731769e8a90d291050e24c693234f8d54a7d076366c456a3037313f6314b2ee22606e611c6713d12ecd8897554a7ec683161c085aa6c126b534ea9b19768388b0db33f)))
(br 147
(k 8 12 0x28f9b1063055b650a3dc6963374741d8c2d69a1fca5ad67ac314d6ca2214d5fe8ea928eb50c133ab45fd3e2777fa396556e0d262b4486eaa8d34365525acf4444cf3f61a6c9f94b6797b20c19d9e9fd2c1b347244ce1ecb2af6670f8910a933ab4b0a9b47a584467e910c7364ba2b56b9b2e290d95079349a9c8893b5693b0be935d8bd32d1141888cfc59427b3cec8897a183476591f0e0473789d9a54ebb27a9fdc44c86f1dd83550fe53d1ebeb3)
(k 8 13 0xafded2607b98c0d3659c8429abac0c60a4284b2e6b4b05dda563498cd634b9b0f695983066a9328e57eceb38a8b489bc3d1cc3823f0e5ddfc1837fb4d1f269317623569a3ace4222a234934ba9c448c72b4b58a84862f87378c751ebe0ad3ab5456a352e9b81cec61d2e27c8198624eba364c327e7aa9081a7eba0c9b8e267ab50c350836a1c489826749860da44bad606ad4d94b1216a8fd8f15f0f60fc7b5aaef2e263614968f7324288897bd975a587b14719deca3d2ee618e19ef75524b47c9a4c11148dc4c94182e85d6c96b9b3d8a3cd51a092e35422e2b4c946cad375549b41b696910284a6833684308e1f3dad53f035382c347b4cecaf9634b921a4819d842d46f17161a3a9ee69312211b2124532bd04687d222445d85f48ad62e55415260cd72f634bc45673f)))
(br 141
(k 8 13 0x5cd0315ac328e9f013e6d1ee6b3fb993f02468e5b2985a9473dcfd1541e4c22b3b05bbd8914fcfeab734982451b3b2771511a174b53dcfe0616c9fa0c6789dcfe96123552d93d4fd077305b4fc2d36535a5e7703a7a9c12355538238f68e2c73b9384952e2229153d54293294bd8c2f7462f4496433bc9d1e9e59c04c96e7691aaa9ee6b3041927635ee4e20c17d1541a4c2dace8e126a3b3c20d87a3a7715066a4d5a28f034fb06fe2ee608ad67cd45398f3bb98a3dec19aadc9c853d28ea48c1aeca459cee9ecb)
(br 157
(k 8 14 0x4fc5ee2a51e7f7327e8a931a5c0c4964e2aaa72c629eab27c39a3af9152c71711527e91aaa9c29cbd95d2621269238c11828482484846cfec2928f4548a6e1c954951e5395cb747b9acc818a893116c9790d1d4631c1277f6392fab18e61d2f830ad1834d90d1d365544964347598b2d44596eaa8c84598bd1333d98c2428d92aacfd4f4f13e379661bd461474ba785968e0dec156e4c4c6964c51537a8c93d8efe26b1516533460860cc6cb7f569920a3d6a7c3066365a3c86e6cb18214f67586fea38c1324a6d1ea21aec624cc6acca6dee4e17627d22635475694766b045d6ca5957b31908536eb672ea5cc1ab474dc0eff5f292a88526fe93a0d8e2b37)
(br 129
(k 8 15 0x4d49aa624d4b2aa331bfd1c52ed26c969252d92e8d911a91c88989741f645255a8cbcf49b0912aad99a85dd838ec96a227d891231d9ea9e9f3f13f519920ee5b20d3e15ac315260a7c2429fab5364f84855a9b152454565435160a7effab359514c4aea9b150a6d46e33f53961182c3931b08d9a6d468e22abac84536e25368e4a4a6b24bb915b0a9b47d59675645368ec14576f510adc69591464f94d48d46e33fc18a3c8451cf2ba94760d7429b714f822546cb09b549ac4554db8a9d9226cbbd368f51bd865a7c56a6c147734783ba8d9223ccb4f95c58410c674da7efe2a2cd565311373fb8a4c2a34d2b71a4c4a8d36fe2b34d4c4a8a7b3fb8a9ca8a625655d609854c6c2304a895cbbb669b47a584b89149b0c41a2a3646c897222935aa0e7e244cd60a7ec737)
(k 8 12 0xb2d54508a2356aa26a6d0b5509356c9ed490a6cf547e3a4ee73f067a5c31f069ba4894f1c353514d9a9418d3a0d29dae0c4f78f7353d3c9081e69a17d9ea329a1525fc985f41a4ca383cd344868ec11333149dfe4ecb19eb18cb23ab28cfb8e0d262a3712a2cf68d63518792ec7b2a331618b2851b3f0e7928e159b9d1efec10c2d66e6b0d46422d78305deacc5ace9341d8c08388e05b33d0b9d371a20d4d0619262d491d894d5d4d8e34a38bc194f536e711b8d467f37))))))
(br 108
(br 65
(br 138
(k 7 12 0x1292c65ce7e16194a0491a3c6c818798783270f4d4a64e59c4a56a5f9f94740c9aa53752fa66d8446ac72753d6c4d55a5046268e1724897ccd43856a44b928d351a08d4dad42fb26ad64b2cafa9a29d7a24494d86c661c5dcfc18691206525ed844febe94dd428267c3aeb4dadcdc1b4c4a1e9a6a8b3d352925381408ad58489137a6a539148856c9d5f0cdbaa4f4d332a4ca68215a64d7d2908956af66343)
(br 75
(br 161
(k 7 12 0xa3489318ed757506748d8cb293e6a9318ed441441f4a248a8d7b0908704c56b0bafa8ebb8b195c4d73f479b9d546102bd1446a8772d6175f28e336c737b4cb46192247991a794b23a47663912f9352631d3097126e9f18630f2e40ca49aa1661af4afa6a1f69ad5b484f9176ad6c1ab713251d988bd48e467a0a27d1172f86ac2f2e8727c10b9894461c88536ee47706579b9d5473f)
(k 8 13 0x213470ad2fcfc28a52a082e9f5aaa72428489adde961029b8782f8ea0be752ba8c218818d5d37078785a6c9a9738e987ad84d9ec8eca494aa2bda5a9e7f4f21e39813f7188a8a17ac3334919acfec60ad218f30f29a5ce6a648288d3cd4eacdb8866cd6c65a466cf63b3f29a4463a22228cad289d59a51e632da584f6ca912ca4fcc451ee651eb6b1d1607370bd848cd27c50a221f4cda694b989d65a1f42ba3a6a9d4244ae0a34d4a54e7bc982a53e7524427ca214475308a7889467d0f604753d2cc618ca3a96473aa6c25aad3a8a35e9cee65443e8e629a732b84de5b4d258d54d9d410d364b4d52a31d53a04152513a83aab4e61d464944fa9fc189f0bd3351d23b4d96a12730c216a9f326a8a9d0210ba6a6f2d889f440a46c609b95e7e9689bcfec6a9096916962172db1ad5872b))
(br 68
(k 8 12 0x4c428288ad51a6693f48451b2421d52d5568bb1112143299d86a95ed149f888a1eb615ac944596324bd1ab31a185c54b88cfc5d8c6b03719f833cfed75b9bcf4939639b856dad112e2546d70995a6253d3714b43951958c721d969bc442b41a55b914882a4a285356a2988911465d62454946d52b6e3439fc744fd27474b94693f40c515925151b2111da8a373101168e5f5fe960eec358eb727658d9cfc8dcc4b19979f9771779fe0d5ba5c9e860dab90c34697a56d143077fb3aa20cf679fc744f8ea1451acd9595b40c8e8c315c9399f0e791775123a4ae8a2e34b9e866dc4517072ba8cfe6f4d)
(br 61
(br 173
(k 6 10 0x8711e4f96a27a6d0a23ab3552cb1762baa6aec1458e93a7ec60cebb61cac1dc8709e3b8cf038589fc0c869b0ba4fac658e4e27a0cd42c466aaf9442c7119a8b1c467b29135b9a1e7ea7)
(k 8 13 0x444a5c6ca5b2c24281a9e374f1714741455250b551196cac594c9c98c7ca6c621c5157c2d6aab198cb1c9c4a6a22e543478d896c2d270935fe4f4b65879055253632c75f29243dcd4f1ba78508a39d59b2d079a3951938b553e5b9328ea58a15db0c3343f5390b2cf519685dd2d6593d8ca299a137472ca2056aa728e7519651d3e5145e5a0a2a704698d4f678ddce574d2beaa8aacd6e62d4930372899108ec8d3463d5d8c889426cc1553e5118ee221c28a7c21d3fc76469b73a594d14bd38ba4f59b4756b2981831d27931272c347a5d8c4d68e24e9773659631444d6c647606a696394a9c29d7146ee62cf4bb1a1e9e252a7386c32be2874e32e5163a4e6aecf6314d538a70428dd4f4d4f9960cf4709b5aa9cc63adce573f))
(br 54
(br 166
(k 8 13 0x2a642d52221852721755088e8d3740d9468d3fa9969216a9f446e822f4c4a228d9aa441ab0f486ea286539974b26a2a5ab758d8648c227d0b88dcd4396cc414e67242666232d46828a353e25a87858370d56112b40c85aa2637512b33aeb2114765a6e95cfc5948d27e9685cb4aa93f65a9e95c6ee6155b08d5b8cfc4083ca06c22e2d598cb45868e27c50a9e571ba18438a195aec3a8922e91e9f031a349fb388d24846c968d50a9ec6b90a70535c8ccddd529f2889097788a7cea09fd051128a7cb506712b30c6cc64448da438913f4128a9d1acd)
(k 8 13 0x17d28dccba9438d9031d6ba46ca929d7b351439497a2cf4b8894314b8794f8dc44c9bacf42f42894b30b545c69711b98d52f6872d29e31d3e71ccb4dd4f1aaa3853dbe232b42c94d0e5a4458910e29c8788856ec71194a7c4de228d9e8b513ea913e7506b5ca34b9973a594b2ea57e3773e3d9ca598e04311e234b53d3cb18a78185ddcc6b531a3c0c29e06b9d8ec245c5c9224f428e349227c9490f6366a9e235b2e65c4c686ac46e383a58a5ab771818a12445d6b761126548b92443491acd5382e4cd21aa4669d466973294fc46c737262286aa244a1b1843a7c2b662489a4d5b8d0e6b3f))
(br 47
(k 8 13 0x134ad0c3878a34388751c21cd221ceb0f4dd3c8590b46e9e0bb4d4f4adad83cb0d1b49e96cb08edcc96b0e9628ea381cdc424519ab2da3828552c326c5ea8d92153510a3a6cb63a49d7517a476ba64d4b14b85a8ee32d46d5b4313dc886711a875a8ad0b943a8c4a42174551b242f5462ba5ea455b1d18e44475274388b90e57518ad9271761ad68615b58c8fa7024d86a926c52cbba3abd2ba8c622a49b23e440dc348ea4695d462b610a3719d2763618c1929df95d5b5dad66e2b442e86a30a385a6ca595a51856d2d3787047723833664d6e76fa1b1c09adc707b340cae0eabb23cde9e1228d10eb511a5aa845ca8c3aa7a4b49a1a47566864a44378ea5457140d35118eaa45191a235261271721cca45c50922870f8488c68d63ab5973f)
(k 8 11 0x8ea6ab909aa93a8a123a91648a71514b63a85a8d7b4d13e5197a29c53e7ea34891d53c5c67e53caf9165a8e9a44b722ba9d5531102aa8d7a4f59115f96a3a25aa35ed3c21e9e09b2d4753e755488dcf4b8cb4969d542d52ea354a5d34a5dae5a29e65cfc4b5ab2b0d24fd22ada3693c991d243750b8d2ed628e9b2d28227aa3d2ed73f29a638cb9ac6ee642c15269949929f27f1d8182de859d67e063710d2bd96a8c4394f5ea441471d3a896a8d7a790d21a5920ea8731c4fc64924d2a7a7893658694faa686ad)))))))
(br 101
(br 52
(k 7 12 0x137c1ae31d19a9aa7a334ad087ad6233d44d6c888894451a2b48d64821522c913764c467a15a14c42ac6173a598d5a5f46a466a60d1704466b8345cbe8d12619c874484340c40d0cbeb58ecfc5697516a3cab66a2d44fe2256b267a2233f8ecc456ac2a094114e56d6cb8d759233448ab65315)
(br 195
(k 8 14 0x7927e1ec6da6a84478ad0874220649a84a2c10a11369a810c11d453a056b1d0932255211d33a042f946755ac4428e51ae661cfcb9ac6c1a280a749d56e6b1cee2a13f458880819b54e91aaa8f3f15b90842a9c43ab52315029a4d0363449ab52213f035cb066a0eaa1146870c621ed64ae7e050ea29e564f921568b41445f14e6a5184999c8712643b04498e64d58e5f569411739f97c299b54e9122e5a8514ac9f0be14cda9153b3415b33a6c9f61ae69a44440d4e31c67545134d146206a73d8b9d2d032fcfc5c93e26c9f24d5ac18ea343d8c39e88bd4446ad4ad0a795a4e7b1b69a0ce54b0c1d46f2fa8e7e28a9b2b481a9e2ac9)
(br 39
(k 6 11 0x9f2d45ac4428d6a0a193d1460cb6522d4306ca3d9871725e2853f379a85191130526b58e9d4186b9968b58ea0427e062a58615c7f42d46c9)
(k 8 12 0x2244996b112224c456b066a182b58e9d48ea0440ca39f844b0c44a8e6226f854b4ad8ab245152d0a95ac443d91b2b66260cd424e962629b0c1a5a4d6b1d3a92d16b1d4081527598cb44490b1d11542912ad648989822d6221426d0da56cc44fb066a0449834b49ad63a7525a2d63a81044d169a0ea36cc65a2153115a898eb2437a118254831ad4ad30c19e6f034d9354749b9d44f66f2930d3e4b4baaa4284ea4744fd234146ab4878ce19e6e56e2eb5499152b48a93f4550a1bd5b6b2628add5460ad9b856cd4f24b44c55b35509d496a3a81050972c128851544b485120722c18e9155d4a2a3ac1a08b588a349faea23a9b5a95210a9b56b27aa0c156860cd4f228a36a5a24d5b35509d4968b58ea042a65a8e89f2255ac90a626a755085198c5454d318eb918e99a1479aa9a19e3a9b1353aa9a9f5ca374235))))
(br 83
(br 195
(k 8 14 0x12f23c6c969654b4f72b25c0fe5f11e763566f1514f9f95516c19cbf632f6b1cde2a2454f4b8469734f85353f73a796e3624e27cf69bd34c182ba35470556768d298ae3da7ee73fa58b9b273f32605fc187e97272c737ada4c5ecb79352ee9e33b985e811d3d0ea3dce9626ca78bb53ee73f0968b74f0c6b50a25da6cacf61261f4569451b3b04997cfa1228d3ccdc1e47f1f51a10a5d0ba4b08d12726a8a6c7d3dcad2ea30358b74f2435b04da36b697047adc56764a45a85adacf71d23a0da3ddbc5bee69df1e6b4f1119ad6e7e4fcb8846a452f3513d4888d66d34a6864e24d24f93b1234d46c566f03)
(br 52
(k 8 15 0x206a791da189aa5b3b08ed0d0e5e8939d96c8191ee640c51a074f1352f53bb3dcd5b26a5c5518ed0e964741e4c7712f5299b9611271115b11b7588cf43c89118c49ab7472ed1b353691d17157d52c92524744257c873091d40ad4f73f0fa2b50e444da2bf113d89e98c21d523f90c3f90e21c91288953da8d036496515d0a347ab57b35474f3312064a68656c218432e8498b66d5ad0ebe46cafa8f3b0662f6075b05fb1864cc57a146bf43b985189110b41b1cec949292f74a6a84fece9da52b509d99cc77b36d0c5ea6a94c0e6f15)
(k 7 11 0x1274708e445474f78e474b94f6936711d40cdc9e88e24ebe4f66e6d0bd3c88164c5431840e3a634091d0a1c75025f24526970d5475022871d43851988c98a9290b9cfe9e53e56a3253033d91d4ad032045699a2b4fa934b84dcdc8a94420447318b5498790f33fa588e8bd8aa066e5f10e2965318e861929f818792b49f499b44988ea4c969929b40a5c37a1)))
(br 77
(br 155
(k 8 16 0x98d355a1829f29ab9a76adbf93b2f69dd361f030676189dab4e6182ba945a6ab43053e5155b7f0fa5c8d556dc6060ef4b075056a5675a2a3a634b94b3ba8c1de9743192484c156c0c87832f621eb52b6060b89a56b3129a9489ec1a584f95b8308dbdd0c1828d56c0cce9301e606274786083cb5437032f87540c3ab0c51a066307923a50e632d3a9021b4b83248d5688d49cec60d0c6488a8c19aa3572303873055b0333d1c1355a0ceb5192ad0d9274fd4ba197143c0ea6d2356a27e8d5699d260ce17d52c94acb8867a3dec9ea9b4b618beca4c6a8f450c1469450eb3156cd487a233d28a0ce9f05a8d278a38ce91c3d36075b)
(br 173
(k 7 12 0x5349a8d2ba081a5cc9c399c354c925c9b51a68693549f93f1f586c99eaa49a89fcd68a1d460ca6ba4d5873245ae8a8da68b3a1f113248d9ead411a9fa59154f4484ce28833cd4ea8d619350c70ce23d1e6a8d04d70f3b46cf606b901468ac1468308f2973a9934bc0dcee2a87818327a590e863043a9aa8711a2f99d2618ea3ced310d08d33b182514694725ceb350ea34ca606ad)
(k 8 11 0x306c310e63a4c2b58e2352e43cc7498870be354953a88497c4346a5d473b10e6182b70e3b856d252f73398870eaa4a5d470b2623069a075baddc4d6ef0f3b811ac19a9440bec146ced8e60c6ad1c40828ab51b492552f0311a5683ccb52a24eb92ce2d4b9d590c524b93f8b9a3d2d861dc3db1c9f846d1f4210c7fc389691a3561d2a9751caca6aee2047929a8d639030812358e33af85ccc4c11824c6077727e1733f34a1c568ad205420ad31c2c9346b1c2f8c13b931305833f860d249549c9e961034928e29a953a9021023addcbfa93470de842b51a524569498ee86ee27b0308d1d4be31a544690349a38d52f43)))
(br 71
(k 8 13 0x7b3a875969e49117a46846d1c870793491b37b9813e6e8d4995207b3a91a1d48d6191d1711a4989697c8961cdd42bb052d76c314dbb82a9823719eb6939b810f735d9cc448536e73728b0d923040679dc0d82b910e51e560cf732b64ecd23ea4c61e9ac39baed1a0b9d0d9c2e4da30c8f470b639a1c968554b4da24c550ed1226a469cd833750a7c13f2da1cbe21c3b9492e50e5b4481d4ae23096a13479ddcd2e59d1707757e2a15d848939fa97172f8cc17d7a5c96c0d4ae32464496d5586754a8bd2369297a192d1e45ca244ff2ec3afe13fcba8e350c3244ae534ff87a4a5e5605f25ceb4f27c51e0652c95866e0cea1315369675a3a5e5a0dcbb0b0a6b9726b833a817e97734acde579f8c41d5aa5506aa9a5f3a815d867524c7624cee29b3102b662692b97c244ae975e9e66ea3)
(k 8 13 0x30c7f0e69712e08eb051aad0da60aeee624e5b25e8649c3a85dcdc54ac611b275de1e9a8961a7c0e6add08949ccc307356e84ad85b30d73671723aa9b274f8b912e1a8859ec9f4d06a348695ccc54611d23ba15aa5c2b4ea2b4b59481b91dc19d456d2e50c39d6c43eb64dcb896b0ed74d0619d48ea056a5cca7421d52934a7c8a9511e5122871507944921187a14b90f0662c4a5519883e8bfa14bd2c988ad5092d096ab4be3ee852e474f34349a8e6e77))))))
(br 132
(br 100
(br 101
(k 7 11 0x2433d14e85893a0d525149ec8485a8d0a10b1d48893aa4913d8217133d36cfc22e5f5e814210d84db659686d06d519748b88baa4bb750ea28ca92ea667b311068185fd4b9ec5c9da572715f4ed4b43a9d46cf24a2e4a74c85109230a6546145412c50a2bb3d2f52315)
(br 149
(k 7 10 0x15d2ba9705c64a4cd1e5a30aa736828e8f2528b5b4bcfc216b2af68a57c0daa3c4d1ca28954b8a70a3df4bae5f26a336d965b31091538bd1fc91b9850a6c2a922830da284bd4192524b9712dd8d3c21d525d34a9d46cf)
(k 8 15 0x16513254a7c5e922142015d0b1dc8af6a38342e7e8a93d0db2d189a7acabd98a8c28e83106cf14733e76a3b9ac61b412a8510a7f24562c30fe27e5c6ee9785896cc68ea3a1a3c4b877207479893b6791725c9e96596cc44b48d5c93b58c568615246df42c6075d1439d8c3234429525d50cf6b69b048dce769f91b14b85a377358d061b467d147f262918185e86d0ddec9d82fced9f6513b4ff0e277753484f4daa1419754617a48a0c2ab3b8180eb2196ced46cf2768193b25b0334881c6d073112db0851dcd3b92cfe9e2e73d15236af4a293f92c0eb60eaa325a6d17a05d34af6be13b24e24999e82fd965b310832e827d7bd08d25b20cfe48c54207652069fd3f422f49f891bbd3d6541a5e86a7)))
(br 106
(br 70
(k 7 11 0x4b428b7da48becad155e8c35118da4d049da062b76903d59d157a07b4796c842fb492f461a883b9278da0a24125c6d24bd3f8f21468225a1887921442b390ae42069f0da6349f81a6d724949dcd44f8855dd244b84bdcf0e524ee4ec7549e3445d479589743c5c92b879dcb566c1)
(k 8 13 0xaaa9230851cad0f589e4498c14c895a64613070e972065ca0c60810b3f5489fd0c0f383b4cad13511664b89785a2eb1306924fc4fee29ad0e071d0890834c9137d95a2a22451d15b8e764a146b327ea912e4fd52898e8549b441c542e77d4c88354d166228ca7ab612459a168a9921e5d8835394595aa642115518b2a8d667914e474adc3d660ee51cac259253aacce69758af42546094e9929e6acc25942ef47a7c853151aa49587a2576542f4253c4949539caf0eb14b81de62611895c4c2851712a90b146425c44d13142d763d30a649f9662e331288a18d2b34fc5c6d62696534cc4c2a9418a90f427747a78a3acd3f95c841671db38be1666d27e4d9288f0fe9b5cac4f32d))
(k 8 12 0x12a27c8330a9c14651b184fa9d433d0955265649d15305960a3d3d1b2114f67a854f2d1498a887a435b33c32d064eccb4fc5533411553a9752be25ccf25958892644ed66974f89f13e5548f87cf6820bea665a1764a7904ed122d92895e1e5a97b8ac416697609210839f805a6d41a9d9ea103a90e8f4f84f89f19ee59f59b051a20d4927e8ab2c206832075b5388365c8427cad94f1752e67a0d4ea113e27d1e65b053229c30676968972cc34932a7a39d41667f479420b6ada3d1a4b46724a2e8b3d392d2f2b12e9f2566593d51d670f58cd45399632c59972257b517481c9553512884191ab30eab90cfb0aa4c225c2928524d668d6088b9353aa144b91ac12a267c95631d)))
(br 138
(k 8 12 0x5da9c5893e2ed4e242993042648e7915a4fa5e8f3b24e3b8c11e676184102bb59ae44f9328305d51b254f6714da390613d23d1e0658858a5d5a13256a5c2667e8353853d1c2664208d23a664f49090a14794c962bd10a08e34a1532608bb24f0f3c8496c7470b156e1d2f3b59d6c05f18912970de17d2eb15682e6e64f25c293514ca0d3e1b48513e4d9624b549539fc4b4daa4a8d934314d2b4894c97b2e41277b2c52e106475ddcd7a58c4fcb4568a364d242c55abda197d43c6495b5f0c13e951a2d341829f1625ea8d1e2b7810ce4ba3c0f6fe1b521239e537478181e6069b0b4aceadc0d3611b4526c26d1ab9ea8d45382b52ea726d260da5a55b90a6e0617285304479e49759e1c2e2a3648b13c9a67737)
(k 8 14 0x2cc6861e8ea5c6367e9ea844fc2ef0b5b9bb2495898a54b91454b955afa2eb1b29034dd6912e595775cacc9ba964ae173f42cb49a8a7044d6e6e0bf3f43cad9359fd8e9e83a293f29f45041b1a24a83b498f3f95d463a11d0676e337a5e367ea331c15b41cdd2e59c3c59a2e2c73781a364dd6314f85c767f459e820e076553c5466e5952ba7da4b1a9685cfc9e857e574fb2cc4a88a7caecab396aa4598754b95112b4aa6e971369ba56a196895a16978e89ad145d43ad15667d15b54566b915b5989f5c825c6345f0eb3408adacd810bf4513eb99ae3459895ac84aacab3a28b35ccb51ac1)))))
(br 101
(br 108
(br 102
(br 138
(k 7 12 0xa1d846149555a4428735488eb290a18d271b095b908c596468442950b291139c583396451aac869a15e6512250d552885b43cca58c10d852aab2721bec64e6ab3b242aa836d557204355a0d2b4da0a344d4e20ab419968215f3b908a0d0d6b050c34892626e931373cca49a9d4127371aaad1e292ab0712b557354a6864ed2915a24ce221e71be9473adc6aab1)
(br 68
(k 6 9 0xaa94262450d867f45142484a1c486b2d68215f2128d3450e8aaa91a2a3435a891546d21d48da6c745092724e6354806b4323ca146d355e11b432856b05)
(br 61
(k 7 12 0x54a344f8b50472a53e83b1ae45488d5796a5924e2e4af46a8461849d2ee629e51f174b14f2bb18a394e2ab4729e6b7381cfc49ec60912566b3f2c72729a08da3a2f3f9aa0a59bc8a724c53aa44d5631747843a2f3515f4d0a745e6ab14154215e5a9d482850c869a2e44394ea1a0a34b88ea26a8594ac6ab5b)
(br 159
(k 8 15 0x6b1c94323a140a24742df42351f1112a485110a941ae429d0aa1141508591842c8c37588a551b4d11e2c73da182c6e33d29a56a1675ba96a2828d1a1a1ac6ab1d1396bc49ac5422b60cf37b18750bc6bb9a0c236b606b992b495b1895b980ccce9547829a35429316a174691d55658c0ef22aca5ac49c8a5a9e9e46c90d3441d86e68daa835a0c63969236f29ea4cb08ad52d3db8c0c2352250e06873509109155c74ba4d4a29439aca4122ad2d50e12647aa49155c74d22a441a8c978930ce918eaacea11ec311647a8c55a4d6250c58a3c1175d114589b63a0d7791621b557552c3439a9c45494323c9a9ad56b928a051732ab1ae74516c7852a258d563a1060a27535aaca7a691710320d566d21e6a5924214e85a689c86a9110e839aa851a5f)
(k 6 9 0x2f25a92b1115230a5c5412e8a29f50c14b08955e48f889d42a8f230850c426148455a07112c91111eaaa0d435c825a9caab1c451b110e240aa42d574251053d563614d2a2ac2beaa9f82d05428d)))))
(br 90
(br 80
(k 6 10 0x3d982750da1d6da9499e2c38509316dc662b127a9689314bb8897dc4da5153107b61e849b4d0c14389321d9ead08e9b8938b90b43cb4eb3527a127b2d1ca387526d169b05)
(br 152
(k 7 10 0xad0da4986743d2ab127a55490d955a2d697cfcc1aeb2443d3d15b293486d24c95588cf21c29a593695a9b22e1b4ad2ca4ceb350713a87124cb8aca955887521c38a6c5948a9564cb4418b924c4389f9a526ad3689b10e49ab45553645caa94352c5a7749964ea14e8709ad1eaa9b3886d1726922e2c9d5131d)
(br 161
(k 8 12 0x2fa1d5647458ea551bba9c1268729d56060ab5265f23aa7a5c9ca896b9c8c140c60cfe6a05f49aaca8a0e3b17082a352d9c981515920ca758ecdc2b4c6106ab069539c4a0982ad468af033c98639d9b421d4e4188355b3cc14a8309626d30453ab7270b18a99360d1d364705467267a060a56a9a0bf3f162cf5165a4fc42ca8a9e7e1d69b6b05f9f8ad60d8ca3a4e009272788141d563a59046ae682515624a4a2b265a545955160a3045053f11acf304679319e9f89326d825f0b1b8838c9c58d56ba224c140d463a35)
(k 8 12 0xa284ab069ac91021b6da51d45a6c14679362c526a695a51c3d99e531b51b3526a4d59ea693f3241556335b6a8b2d08d1b8a6ac741c4c749692f8e8af28c9308d5353649afe67a382e6828d2c44fcaa235723245cc46572d05f49893bf8a6dae571d93893a0c710c14865aad0c3938b1163350c99cee661cb68e9515b938c912d19d1ac1186b1a3a6c4690e81a9c8e2732d14dca805a21d0a34306dab19a95496d14938ce0ea9b2365a1634b49c74b355))))
(br 86
(br 142
(k 7 11 0x16509acfe0629f35514b37913fa084fe82cf4896314f75146cf58846a4d2b2529fc0d8355042aac4983497d561ad9146a4423448aacbeb19f945147c99839fcd4588af48d943895e1068d48d559e21442a7c4ac3ec5a728d155a38a2d24ae9b535b2aad834319252c22e9321d46ab28eb2937baa0cea10350e7eab21e9fa0e6b31)
(br 138
(k 8 13 0x8d1299f95da69d460860a55410a64fd0f354695b5044ab05923041235b26b63a0891a6a34ad8c1a6b24b379182292c10a321081b04515c923414684ddcc9da8c2c88da2a4d622c490af25cf6259702550b1a0d1593551039b8ca9e68e64c9ba8f0314651e067594937122ab14640d167958855676a326e22cc1a3c0d93311474d9473184d8eab128e0fa7a8d28ec91989485ed7f15d17319a9d40fb168d1164d95d34b266e28a5e77e5f29a369655352aa49479acec5891a27b99574bba8f3534e4c3692a536ba0cf3721e6a75558488c0a466a2442466b93a0a3498b244a535989d50743)
(k 7 12 0x3253514f9a935aa97c588aaa6aa350b3c2c426a8d5c5420b2a322c935897e7e10ec923464dc44d546b167e54589213426866a64a84b1468b11522426f0559a9d546a16785091a9311aaa9427303a9cd4214246a4e860560d14418a6a34b1aa9292342199eb1a1ae43a92a255551e6ca1162e2a35950b419d439a559331)))
(k 8 12 0x57b0428667139a1a7ca188fa6a82af60a340d5225385069a0c6670a6ea67f439ea4556c926e5c53b13b47a06a1b3d92514b914116cec4e686cf4680875b574d25d2349889f96e8611ca7aa9b556b1121a695606d55d35422eb5b16d369420c6c344d355227c5d08227e126d14393c74b78849346d4d521a6a85823164446936964618d6a18c33191e89039d1d1e08993c768651c7523a712868b94343a2556c1089126c14f94319467983554f49c93560e0433d064fdb4aa08f156579369a89106cf049c853ec1a2a851a146ab15e3d99ea1061c9cf65443dd169a15f3911134b259ea908da18c328a8d3a93e08bd14ea3696b2ed34a2861a6b451553e8d50b052b05))))
(br 102
(k 8 12 0xb311250d3e226beaca3b250ab5095556c97a2eb30853691709f428e2a759aac2aa93ad9555986546c9a9553ea158cf420d12173551825ea850e554bbd0c9593ea15382069f28693589e4534da2c52544a858f0b16261e720cab14f829eef3924e0b24aa64b1a1a7d562f4141a4d0e4e4fc3fd0d8e9941c545e847a26f228289a1875599211ec894c8b3079225669f508c1171508ad161b8a856660c9ca726e8d8a9143715764e89948484ca27d124d444c855ac10fe4d4ea0de9f17a8344855d1c2355662d6a832369dce4185569f2c89ad052156a662b05)
(k 8 12 0x20697ddc588473fc9c55a9c2f8653684fcbea7858ab0fea30a34c52aa78a822d4f0304c67b4512754c9542a367af44c56a40d5d6090315a50d6a9ed349ba762eb39424a8a537ba184dd474781cc54e164bd0c1a1a144c56a51a545685e96a28d44a8cc52aa70e25a8c14a81169560dec34a6371569d49b8c29c85a9c461a887f2d45eabb45609374ee422a2adcdc51cec546f74398a262a2860a1a2d473d34aa440d161fd0323d5250c4790345aa54e02fa2d5284d2c0a2a9a8d0d46bd1034555e54965094d0e8b1d60ab440e6218c31a245590e9508957aa2a3a1ad59f05)))
(br 108
(br 161
(br 65
(br 138
(k 7 13 0x6aa72bd09ca3d7a2b52915656af722910a723939b29aa2c6df884b1e24577029f86a699a8b2af652594b2af52215b350a6a5428e474fb34a6ab66a7526ad5308954a496b543c91655946bd40d846355a9489ad7daa46d8d2d244acb472fab2ce57b310448f2876a8d54093508ba4927ae8b3c9e9a811125353e303359c9451b41)
(br 103
(k 6 8 0x755d448cfc98cb4469354754eb50d23a98947458712287433514e489434146b344788108d2ad5498cd54ebd)
(k 8 13 0xb7c744fe9eaecd4575094fe9ebd07d4d4bd45896af4a11f5464f4bac751b13f5463b3909fbb97726efa27c4f9473ae555b2d54b54619aa2b6812185088bcbb0c2a50e5ea8cae12a8730c4d51a8eaacd628e1626a3ac7413655c74d2284eab51170a95c65b97152875191b61b545698612a48d95560ee2bb549112d196ca9a8c546bd9897c668468cd50cd7022532d13eaaa7335b0827d6b2d2f44f8cd34cd427d6a5e92213eb540c744393e1353888d5b53b56e214209b3cb5503710b59688d66896a7e9f0a796a05ab610cd93d069a175216513a93f9ac741758e984d2284eab50e23a8ab29e6abd14e4fc71296ada8e514fb56626d2a29c8959899a14f394f44c6369fd35aa16b272733102d7327142c9cb3229e976fb88d598840ad40af7765d4ed5a8cfe3a89)))
(br 83
(k 8 11 0x26b1558ab423cce56a6ebd1aaa10876a902b519e2b44608558b3419d62ad0cebd29aac162ad2f66a27c5eab62a2622d6a33f8e85e99c6a8d566a7c5e825af5562056b1d0d58d8428513cac62aad0de844f8675e896d9458a633517b155684f9e48513f8e842a3ccebd08f3c86d2250aad5582b62b411159aaa2711aa814688d25b2b08e308d50bf3538ab44a4da9f10e20440d467e0fa56d9c549c6631d5a9a44f85f6a84fce28b08b10d62cd0673f84099c368b138ab516bd55856cad9b66b3f06695b352ab3c2ad1e4ec58af4b62b49aa449e8588e28b5690ebf154684fb5498ad65c5519fc756b39)
(br 77
(k 8 14 0x81162ab1392c4ce3053e8d23a4748acd4613a89bcfd2d08e33e4f853bdcd66f155881e66a750bd8868199cf2b10752c4f32d12db986b33e7f1d558b113faeb3c0f235ba84f42b045881ccd5832d2ba292c1a6860a568203cac435b071a47141606bb651829f060d7f1b399ac551aad0ea9e96751e5a08ea0436a7e9a7715a49e968713e2b50e1fd5b9384356e6e455032073757e8e473c856e6e1d68e471398a9827727293821d7e8e8746b549695114743cc63a0db2d47425aa12f8a136cd4ea20621e164e43521b051a1fcadcdc3a8ff4729a318ea7728ea587f49c21ae74723a1daab5)
(k 8 13 0xd52da7c1b636236354e48619ecd11a5e8ad8ed964e5362eab0c6a58b62725b183a5c9d3e2d4349422256b315185092d454ae0ceb652d9eaf115c1a8ca68d214d6aa2a6bad9151a539c1a7e6e7715a4dd3e08eaf298141a6cddaa9f6193527e5f2242dabe225830bdb18e3479bc554633c968be60b554257d370ce3055a6303ac2c4de2a13528ab5825731abc05699e6e2db04a69f1424fb0d1a2833921d370d24096246d1c19eb1a391b56ccf21c19cd667cdc3a89ab051a11b2999ccf58d1e2a33c36d1c36898d1e6a752163aad1033588e9ac3a91b4d3687523428e359aac62a4dd170ea4fcc681a2e0d303a399d9ecd02cf1b08d8aab77b2999cd64548a98c81c5cfe4744aa6b310858ea2414cce4688191d6315a3af5568f))))
(br 149
(br 97
(k 7 12 0xbb310fa9a840d340f683a69f42ecc6232d0833e93f98c74225524c546bd17a25418c909d71a8d2f6aa1832709b4794741cfe3a2053f2ca85a8f31969371373582eca39bd451f8b1463049b28d1e19c9b2a44fd8c19d3ebb35d9cad89ba387719ecf55028aa5062256b3113f2f83aa3c234ee9f6086b56d473da869ad5)
(br 81
(k 7 12 0x3ea131d0b50f3276a8c720c6a9214b56a7d0831d5aaa13dd3414f556a88f8e863a0c0fd5541841b5542a73d8bd04795f1629ece29eaad5222106a123dab2d0b524e63a0cfa26e5729d1f1d2fcfc93a7625ad55091d0a79fb542f4a3b54ba3556a4442eb54f6354a32db980ba3a9ed6a0584a395c6283b297d7b2d01d506bd136b596c7405f969d5422dea3909b9e5c9b41b572731)
(k 8 14 0x11ab506755539f45794e4b49394ebd27ecd559ac538a755a3c19a6b2192d51d1b11a8ed2cbe273871ab1b086e3cb6ce13933e1d7546c35502206e290a232daa84dcce63e2c96a3a4770a6ad9c6391d3554f5514d26daa28ed52174d21711968ab26e3a5f9f8c71aa4253f8e9ad122aa888aaa9d7b2d2ce4b6ab3516a16b11b3911aac759e6546168285e2c5051b5503ea056a09f13f8b3e85d98ad6221743aa6267d957b2d10b25b55a6888cb59e46cbd98cd42f59e0fab533c26d6b31968aa94f512ab479fc74144774f80894ad9cc6675d88916a4fd4db3951989ec44af4549765153b56e6525551399ad6c4b5762d44f87d8ed964e6392d0f75f0bd2a91ac749eaa42c6aa4e356735b0c735a243b8675d94e29d9a2eca8a9daa7bb3d3449cc7c58a690bbac76ce5054daacfec683)))
(br 155
(br 129
(k 7 10 0x16535413ed588d6c889634e70a13f114a4d5bacfc0ce6aa7d9d3684fa35820bf631aac150836a0c88ac2bd98cd494a8287929506c62c68f0a7b1d9c5ead331a3833aac429164fa3423d3f630c4d26521ae830fba813f3b6a8d59aa534917b5cc8347823a6ca7b396998d1efe14e988d547d1c2ceadafd067315)
(k 8 14 0x11522a8f12d9886aa3c5aa9e2aa309fdcd1e23c5ea9c5e9aa28f732fcc42d63a6aa254607914660b551e570f2b9946bb11f4761851e5a31771c197344d34b98d9b5777111c681b98eef674a450889b3aa373538bb2ea5f0bf9d14e26a5d716572fa3c2fa87073f0b55393562d1e4d54226c5c51d9ecfcb3cb6e6cf14761896d1ee73141d2c175546962f4d50fe7f3d24315c589f11abb10f4e70e22b391aa3f9fa2ece1aaa5cc6e64fc2824788d9c668bac46cf35156b3c56c64fc9aaf42f67e20cc58bbb3a267a17b2fce69ad511ab18b126f1698c55875b))
(br 83
(br 173
(k 7 11 0x4e46aaab3d15588cd4a3915948a1584356ceb08fc6ab2e11c23b3c445745ece6cfab9ad8c16b35aa843a8ed598dcc334b3c56c72716a20d7a50441ca62a0a12d53e4c55a470bd98a0e6a22a5aa7caaab67703)
(br 179
(k 8 14 0x47c545ce2a27f354551a52c438ec4093b468ad2ed0f735a91c2e7154793f454d6ab09ed540dcf6b5a6888e745088631955252b54748fa713dd98d508f1dd38a10f6a391f363f29a3185aa6a47a38356e3119eeac4d77e4f49ad1f2605b1786e630cad368e47d59355444773a2e395e3cf767739f88d355270d5a694d5567a302479a88d3546a986db3f22427cd52246a9ee9a047478ad8c35662031ad4d53d87b9ad341b5716acc69609f262b536843ad4f7359fdce368305aa0ca1a68d59886aa842d6e65b03f5e8d5448154fad51293eb34f6839f86aaec8aab676a30ad2ca835e82aee288819c8e56dd652850baaa48e0a5ad68721a0cfab58e858ca49ca8251c66d076394cfc5051a11b41aa89117aad55cee2b03)
(k 7 11 0x1354a44311c505b3c3911546ef7306d175354da7d26aa1ce91d4d6ab83171a684f6ab4d4b46acc6e71b0d508e9ed067d1068f1aaa19f88914bd1869b9cc676a317a2b452d5b31131286df3f9a955131b7cd466ad63b03)))
(k 8 11 0x59cce43cfc46b0c2850e26247a3c0cb988d618aaace872aa47847b398f3b2aa2c4b50ea58ab6634781c54a5867086879f9550ea49ccf4713f1ecf493a821e48b204a23aa3586047ce56743cfc3384e48e87c3cec4f6ceaad1e06d52165183ccc435acf3f818a39690309ac2ece7710323942875a8aac0c97ace771422b64fe16b3a8e478184313f3c94298c2d06876a90f11b61ddc46c5192a2b6bb6acfd0633ca317a668cd4a8bb6aa0ece8710f2ae0646c6ac2d0617351cec1870f6ac2cae2c70b46cc30ab5ea6a4e63a305ab0323d1d1f4f)))))
(br 106
(br 138
(br 161
(k 8 13 0x5eea2a71b408e814d9e44dad429ebe9b93b1374dc0e8e236fa031fadafd9e5a6d2f6cb390819685b43b06047a3cde7628f7328f37a6840af65b2826d09d91e8e3b94e7f4684d1b4b31361dd6675276a75aa7c13e15e752c5366d0589551e2c536a33c80c6474dcdaa75aab46688f1392be82a736831b5a368a75aab4d0d34b2965c0aa32d4089694d4b54e4299a7f10a2c59aa3a4b24146891189b28c28e162ccfe77b38a4a64b30fe9b2069f1034f8bd5195c819361d54687a393f12d5468f032c615e7e899b81b4774fd024e66b2d11b3f8512054749040da4da1c4fe1033951af54e83)
(k 8 13 0xa4b0c4783056b3f0a0ce4a08cf8723ceecf0313b13f8d836af6c6832be58d0611ec99da8ecea72762d483b185b11aa71213a80f70f2113f25bd890a357647a3838a0c40a345d9069915e2bd320eec1a6a7c238ee504c14694727c2154ebb5aceece1e53b1762ed062d45ea0e7e2be1ff0ebb176b59da9c23484a7e835381d49946a14242bb468d6af12143d1a1324341af48f4727657abe4f885242af5d93b87c9eb6b329a165909d490aed5e2cc835e85aa9c5384dd1e620ae4d9e51ea311e0a8879c3deee65b17b3bd8d3e27cb50b9e353e0a66d14731b731696d1e8d5d85453e472b67787ace762bc1e67264a6cce9067d06d0409d4f3470da6b4dd9c608ad95fc5c84ea2f44d4a25eac4a8939af96127367a39d4f241a3e0737))
(br 132
(k 8 11 0x2bceb87239875ccb6b306d20546c913195859a647542859c84496a2510da548551166d51a057a83131648bd57c66d5459c74f225b310a3478a306d23c0d3613e5b599e68eb111aa688d16b9fc744ed674d428b9a355e29c429064b5472b11e5792b2d83a93285418b9cecaf2a23aa151ab3a388d5b40ea8d59d3446abeb6bb11e40c81d6c25b5fcfd0d36098d0d468315e2f4419d5468f2b80aa98a0d474304c507434ad464c537673b8af0159e51e27f4317b3141a8c4ac96167a1cb44091b033a903225069b4385193196b245457a24abd10298885add94da1dc853d8852d2bd44a0d4f0b)
(k 7 12 0x236b30c913154a0e7e9da8c142b19128328e7e276a39893b0429d5071b59ad4142b36687b0cd51cfc42881146bd3cacea2b11312cd5229c8dacd6a28c53aaab53049e917968b549e361e4c2c3c8ea5ab595acea213154a0c9c8fa21ec127287db440a4a9ae351a21ea927eb59eaceb6bb12d9884dd6eee0899583acfd37674389f84fec67b2256a8304753dd8a0c5aa3a649076710620eeb2b9fa8d4f0b)))
(br 102
(br 83
(k 8 13 0x679671d1626d25627a6d8e8ab1434491d9ea0f0a850506433d46890cf5922248d58890d04c911a4867b4d2a86711a22532834284b69b213ad54508509871a234c88a6a3499a7a0c27f034ca7e7a2cc6727e59a7d622db470ceb12433d4289c84f50ba146842acd56b1166536ab213acd422485a88d0d3c9f48461d3e53d49225074d054946a31d46846ae242d457a4f4484fa509eccf6489f13eab0ce2ad3f3511a2f50355c7467b2563251065545eaceb61668191c4ed6651e065b28283b38b12f4a0aacc90ea6484d606ab4fe844ee8339103a0a0e8715)
(k 7 10 0x112a314781b3c4483fd9c28ebe11ca31699ac0d57478a844d1c43a8ca884f93303a0c55074314751863d0c7725a51a0e16284ab67cac1b6822873b1dcfe5e8bd4d4ea2f449d562bd5227241cf5428d6787f0ea2162e8f28c28f3587a84508ee26b3b92a7d62b3))
(k 6 8 0x10325a468751fc9a0a3b3cec98cb51e11b032632d41d0c4b662244ab21615cfea31561fd46838a99e0a136cf43699e9e9d428e7a67c940a39ccc4616724e6626d40c554ebd))))))
(br 101
(br 146
(br 130
(br 98
(br 100
(k 7 13 0xb50a93ec86b73705ed453a1e4a8ad3295aa2428709106a9051a1f77a493d84a744ea5a50e1261a894254d4707d4daa642a5152274a94d843ad54e26f532a34351b3ca78a8a9e6e28e764dc96a6f2731633e6f5151ea615b270a52a6075109ba98cfb28a3a3cb429e5b53c26860409e56a1867990dd45496a10f3ce353b510a95e821e9b54e357d4ec26b731)
(br 96
(k 8 12 0x13721e93820536a996cc42864e8d927093bdc6d5a87d04aa9522243ca048d5689bc0e1f2109f9d89f43d430911b2ae90cdd3e2e71b4c63a29e9bc0e1f5114240c891210d7039ba84486764866e6f4f89f26f2714a4df1a26b274deab2156859c9d4f0b8da69f4109b498669e41ad665ed2773bccde1f5b0add484b53621d5a790cda8a26f23031b4b6b249c54cb6622343691a569e4a91755eeb60e737a9d66434704fcde0657e3626e15aa9bd89bb36e29328f1b40e1f29)
(k 7 10 0x43c6f0a8cf6369383f9469518531a1a0c66887a76a29694d33c30d242aa368928e40e622b6b67990821d128319b552370f84a8496a4e25b3749ec65354f06f449375b87893d6cb8a7c5de871d13d93a370f84820751adcdcb8879adab44dd4fa8a3627d37506b70f1938d94f4c6a60f29315b75add1e422ae27a5ad8d319bc0c67ad31b049b1caed1c544de4dcdeb62bb478dc3e52a9)))
(k 8 12 0x8959a7c4ee9aadaa43f84ed113fd6d422244f95b351fd824dca7143b496622582ad2d226f392c659a1263c3eb74f54ca423c28a22634488f149289f54a50ca3136939514c49896a43a184dea60a32da1cc54747538819033dcc498a944d96530ebe2af09a18a9568c350b04a188ed0d3781a9c818c19c8c3237512362f673433f93b43caba6f034da2652106486a69b0571bd4645e06a90558ab41d6ec62a3312ca546ce2b6b73915bc3d1caa95198845d6e4337a9c9c8da5a23b03948a8975546af030c6448a356c9e6227a4da744da9e2867a9509b8de515aa24304c62055228d36ad9cd0d9ec9))
(br 100
(br 98
(k 8 14 0x13d0b93e853d3c94a6caa0fa24e3b975729b20650cb6a73ccc44d8512c52d4ac5450b3c184a15c89f58a144c6ba4543f9ed2a5147f206514c619dcc348953dd7d4e21f9d574116bb315291150c0ff7323a1e732568306314c33b9869afa9d7a9d0a193bc6cc557486ca0b690cfe7a1fc47936670c6a7af8c387aa41d487538a70bd4a54e85946622ee0a2830ef77cb95c263433bc2d4a09b4f4a28310e17b2f2b94f738a84d8fe4f5072729c2f4d28ea1d9ea3)
(k 8 13 0x9254571444a2a6974589464eca993bb3c9c60d0cff2d29a2ba54c44b16790b4a4956082ce144448b5d13f2886750eba4ec9d99d5d0239fc47e148ab1b49942c4832ad360cf3f50ee65cc831732ad6357222a396a562a9d060e0d3a4c54e29c5399e63938a708f284d222c8f3eb3d524a44e92b150653e91e23d3a50843a8546cf3f83bd9ca1d5c20e2a49d9ea312a8a99e3e8bea785af45cd834e9734c54e50c770775889dda48743d3b5b33ca74d8cf55d522c4a1c544f50f4e890d7d0f58d6c456a6a1a9c4f451caec619490abe41a6d2ba9b3e4e23d2f1074328a5a6866721e5453110a1f6ba4aac6ce4bd43ab9dc4ae721f67b2708f57a9e16a5))
(k 7 10 0x27d66b1454528834e52b9e85ea9aa585a8431ab6112afb142cd7a55ac67a3153519c97d5c24cc5adb1e52152892942521ee9ab9b1957127a6d9d869f05ed6c31d434d9782869b6327b5b93877a7a4ca688152a8e170f)))
(br 132
(br 100
(k 8 16 0x28e624fe4e53c2c938a54e88308f548fea36787f0ea4aa8d4f3d05e9b6626790b2449d528c3a950e28d8706328cb619dccb3d2d4e141cb8c3bea9451b3e2e595791476114129e178524e28d4f3f2f21fd272beb9a9eca0a3c98a353d9d2785cc453aa61729b4183fc9d0b51b3e5a14f6749c53821d46a736cfc9395f0bd489464394f6749d172884f9464398553d9cbac9d1736cc431331312614e83bc2c0b74331a9d221dc117c2e4f2e5721e93c2d46a52a61729b418aec9c43cd252cb1a2c5c1a50ea751b3e7ac5111678cf5e9212434b2c7695285167f3d4a84eb3c679462a3894ea95720a3388bd21f124a50b5a6c2a514ea989d295062ce93c441f87f516bb6151b3d8b1d)
(k 8 10 0x5443188f29d0a26d72a501aa454a1cc60a64d089de26ca20e82a59684c586b90c33c8a09229d0f32d28248cf506a587b14858a53058a295b211c30eb75f27c43a0e7a0c552b645396620d4b3d083529830b9691d0a79394b3d0d99a853ace7b410b3588a56ccb55629462b64306830b2aa5d58a1628bca56660cd44186295d0b5096f24f85598a512962a24ab2ea4bd75c2a86d215d93acc598ce63a4e83adcf61ecd))
(k 8 15 0x13f2ab4d2aac913598aac9fa6a1460eaaf28ef32d19ea88afcfe5b3d3e94d0539ee7e67893a166719e5529a6784d8cf79168d6b218263106cf3ecb49b94b26e4e49e3a1472d3eae459e7ea89819acf6aa1851abcacf43fde6ce8b94d0514d99e160fb8d09bc2d9461de64f2d0e24a8c345e1e574b92564f3598ad431a7e3d8ab1ed1e2a2b53e80862ac4fc3cfe83b3855a0ef211e833dd34b389524eab146b5bccfd72cd14e0fe4d828de53ab9368275726d9f98219c3f9b46f0ff31155136332514f9b69a08ac398a0c4b450485cb69a6d22506a98788924e27cc34f4da3daa41fcda3d83dcfcc61a546a76493745c2b9ec8ba3a8907520e5a10d0f0a2159614753122cb4ce19c9ed6e6e1070b0e6419fc1fe96c393a6c3f912a309f98cda534633da9d6ac5)))
(br 130
(br 100
(br 83
(k 8 14 0x53c5a4b39feca26e9f3107749d1ba889d94f5968731968255375133c9baa67b518b2a6e29377102a4a6e9f315744b84acc71a1dd3d0cf1ecd252d3eee40d490fa4fcd3114dd46669d16909d9ed458d2c9330b6cf2a25906396904999334b6233d12d349331472d98ab6ee0f66accc518a8c744de667b1fc0c4fea2888a326f33989a536a92061533f27e09b54cfed3031714081371a790bba9d452a0faad54cb66207da8a543eaa622b501d536a3a983ba6e66137512953181818479b093f40d3b4dd944dea7470d52c8969e4d52053733a793b088d4e4e9fa0c2c8ad218199dd373307b26d2e9d8b52a66f03adc84296d240c81aa415d7b5b9091b13b52a6241d4d030bbc0ea2508bbc0d2e49c546a70398d0cfe54c9892f3b05bb982ddcc519889b4bd0d4709)
(br 77
(k 8 13 0x51c4bcfca8a7f030973f8a3a3ceca692d988a51ec968a54eabe87ddcee534afa1f3155d0e13aa916a4e9dca10a53b9422d49a7f2a21e53f2a731cb84c7562325a3c85a9dc3185f2e4bbbc0c2ef31968a494428c46a2954bccc5189fc84a8a42cf25b47a99212422a30f485526b8182a64b3474f4bc0c5b52f1153488cfc96aa225b530a155f2f030abe5e5b712592d25aa88f481ae375a7cc66737069549422a549204424a981a5a4752da494412e9d54a86a2149a8a75090f2a8ad42891d1f833ecb2d2048e93353cb596944d213a969247f50aa6634329a186773c8c3051ae9fe12206514c53a1e55a4cd3f137338a8a744ccf67d4b898a5c9fb549b8ea52b0c338a7d453a7b1fc0c27b49a89092d281047be9276355a5198a226903588f28d453aa154898a76772621e643030cbea4fa98c456b5b)
(k 8 14 0xf6b50a517199b3d3a14b5b1e6422664a4e69f0b1c0eb65de66c35aa5c2a751989214494dc194d0625ce9f3199a8c5aada095c6a8ea8cb6624c547546422d425ce65dc86b62d45ad6c546a6a3818b508495251a885b988a950b0c53c493f93a4f44c6d2ad5496a9f21250896d240ff035293d9fc26a225a84d942f60614db985fb28c52b5104bc2527b2854e3496e6ea27f0955ab3c84d1e62a3a1a0c43c9e983b9ccea215a6f54828ea62b6673196828533b8cb450aa428cde799089d0a4cb54a52452667514e8147534cc628daa44fd0fa9a361dc9799a742f7723628cf36115317b1b6793f4ed4709a7853d65988a494916ddc6fa8a7499a7a0d22cb3196ab4dea90a54f94751c26868f)))
(br 96
(br 89
(k 8 12 0x14f17c3c44a7c37ab412e75a78a95697c2b94f11aad1b884c3c4c4873715a6f3b9a42b499c3cee9b11a9b917243372b8accdcef730953691a3986d35484a368e5cc895d8b524e6f0de398f2772344684ccd29d127349b4de11a5f4ba4d5a61d7315990cdc2259a974fcec349768786915aa9b2959a381668f599084cee36913799826a04409a6f22b6d27906956936a99894304d21f4f26d1b4784cb45d9513484cc93ea6b70f4d890a25170bbcce1e4dc1a6a29bccd3e77b984deb625d3799a7c213774bc3e9f11)
(br 77
(k 8 14 0x213470b4d461f034ec55ed255d47ac97721c47af846ab52e22369302b4ca61f330a3c84a6e0d265644fcce93a989f2b487d44b28ad4fca60627d31262b9de423eee51e4255cbad3e635909f4767f2999cdc11b37498339520a9b48f46749849aa69a6d266818a12d5269d13325ad284a361e2064dc43e6e2b4996a302a9243590aad64a9228ac91cd36d509b44490f84a353e4fc24c499bed22d2813c881033a3cde1b4f26954cc4204369029f8186f2046913736a7e672908154941234f32156d6c11b3b3493749933133426e69340e3a1bc4d66294cdd3e1532d2d220552294813ccc49fa66b4ca55b43)
(k 7 11 0x56529090ab6b294a4c12739964218931bb0269ac983016b9bada4cd244c0ccb86937cce529f1572a7212e7335682b48934a4c50ac22355a735d856ccc4ccde568930d303b0ca4a90236c237b3526894f8262949bd5b650de891574cc9aa4e6e3788da63732da7e860d284a84849531d01ba866e14a631cd2ead0d2ac94784854c84a8ca50950a7e9e8f)))
(br 84
(br 136
(k 7 10 0x4dc2a299dcd4e2c73f41a7c59c3c09fb8cfd4e4fccf4b66e598cf26e2caccb526e5c484d8e7e830ecf410f4e956a22130f06fa8cdd1e43c06f4eb0e1e7d59a2436833ccd1e4ce522061a53dadcfc23d3fb9ccc1277bad8a72eaa8d6e0608e5519c98ad4449754b4daa199cdee24c54d24d4f54c2756926f4da893753e5b3309b9a49f948a8c0c156a33347d6e1e9b)
(br 144
(k 8 11 0x22e53a4c20c9dc0c9fa4cb35685688c1b4de3c8492887940a4c368369e55aa14dd6c2b73f418cd11e3ca7e6fb995d2072d4d8c333d0325a4c6cb530bd3c8596a6932f67f5b15b4c6e77930e5d6b75956cdc2b6835283695b66a851e544adcfc156a29fccee218f1b6346267f71236c6ae30313fb8ccc3e902c38a12f450e367f5b56847d4d1b13181d4461cf284d6e1e5dca9849acd771ee1c1e6677116527e762844d9e6662ce367f087a4c49decf284d6e8f4f)
(k 8 12 0x103b4a0ca8cdc23a7923a5113a81b491da894743c8ed0c8792650cccb6afe87a3b03cba6c2cd02508409a51b19f3f263030b340942cdba85b67f5b50cad93f1719fd5d03a1e5ed2ad21e2873f506d33d0c74093f33d422b64b33c27f3338dc6ba12eab8f258e668da7e9310298af6d22c70f18f1b0a71066a638932853733a8d3c2cea29884c68ea7509512cc286ca1471da8cfc81cc50629c824fd43106c694753e0493aae63a1f519e8aba7ca313ea1a3c25d26b34490327e56d268194487807d06693090f2e32d28cc450d5ba3831d275b87a853709)))
(k 8 13 0x2a213f51a4a42a514611b3f83b9fd3ea5292197ab95e0638a62a341d0c0d25152a6c146a2908f24187f43d3b0d252af48e46d4309f9da1f673b93b4f44fd3b6bcde4191187d6d439396d544a3a7ed2aa35b28f434baccac9515a8770aa9f43d9a58cbb9695906d2f6b279292534aa53425c96ad3ca6c498a691f472ea968a39b4adab4f333014f2733aa91f1bac94714e590a53c844b347947ab6934f14a2a303988b0af445e6252ab6b63345513156ee2792b6c38cda88b2dc53331a54d11b8d6e7f8944867cb4c3a6681a622b45daf6b679accde4206d9ea4c20c9f528934b5374f14a4f840d2eab82997924a7cfea528d074311a0b2cfee64fe9e5324e8d9dd0628c7f1043c84716cda5311b29a0e8e15b0a73f41b344c4b6295067f4f93120d5b5da9e12a1))))
(br 114
(k 8 12 0x5553773026eb711b9a0c53e22a313a60d0c207111e6d215b90c46b216c59c8582445522d219b69548b192141d6cb8ccc47a62183a2e6eb703acc4543370a794f1b0ea54a5d6209b2ceb230f59187ac9e52eb109712bc7ccca32f6b25ce82a190897033e9e69aca849899e19e4d146974daa6232d1365989a9631b2071d9883bcec1e5632d03ccb562a1908519dcb311d60a6c1479718cee59850cfd37691661f43eda458d666e891064492d0693acdc40e3a9687c494daa622b5)
(br 132
(br 100
(br 149
(k 8 12 0x4ea0c9b1762ba7f3bd9c418b2d7cae97b6725a31907873f93aa705bb29659e8b2d767727276428309f4a35e8a7208a14d95f5142a2bd0e371b2d0c2857a64e5e4b6874fcba5c2e6424845168f7350a2217611ce73b176bd528b4dcc4312f3fd8c3b846ac5367330d2f5b05c68f73908b8dced221d4726c195b9da6caa7a9d4623c4ea9c51a6d4a29c96ec451e5b453262cb2d30f5fc184d9cc96ac365b9c8453965b985cd435ed4450a6f2f694bcfc4e89b3f8a2a9cc614ea2a74486b62f68a9712e7f4186128ad8944a90ea34952aca764b4938aecb54e699f93f64e8f65096d152e20cafa9ecea3d3d46cf)
(br 161
(k 8 14 0xef57143650b893b0322b733ba7a17152857eba5ee5e627712f3db2838a94294ee9715fae9695ea5b31a7a8c4749d528a5a78a7dc6d296a7c295065cd3d6187f51cc8957a795f25cef0b51a3c52903596d296abe146574bdb4d952e12f69067c8d7e7a25aaf92d2fcc42f65b05ee5ed2bba0cfea512d5a42d9f482207695dcee97a7881cc51528a3f98c12a5f9885d8aa8c2e34f288a783caf6ee7f52a0c54e6217cbdc54bd85e94e3617b5381a94fe12d2fcc5155196c0c6a3d3c7d2092f57cb4d9481ddcee97b9a9c539150cea521481a9e64caec0ed218c21a06b1aba5c922cb315ec0988fd57529dca74195f53c3ba9f574bc0cfe0ba9710353cfc574a258c5429d0bb895d4e89d93b6596cc5469b)
(br 167
(k 8 11 0x1ec2c45ea94e6cf08725c77399076313b678b12eee625c77ad82f4188db3ca75328e51d2e9f87725d312634785833d47b996ca3a5e76a301fd4a73b98cfa993b26267d7d0f21f573b887d4c33d473b4393b27f5b28f530feae8eea327f0328ea989da17573b94213b1f9fd0b81a9425b3b51a06a94ba6c8da7640d659f8a28c3d95473f40c2e6a3c48c3ae78990cee5a5cc4c57b1b17b33d473baf95b42c633265c6c69f81e54a4baf6368317a9fa1612f879da8c419733f88d1f4770929b4bc0ed2a7)
(k 7 13 0x1451fca993dc396c818b2d4e5a17b612069b4f6d2832364ed464ed1ba9d7ccf97612a5e96e364ec2091cc651452cbc4dcfe0651446d4a7f4193f32259712bd85f0bd472dced47730fe5da0648511206b994c979dd06088e0d2f3f4ecaed15210589cd039d9fc888fe276e21f49d09723492b1ae89d9f48d4f6436913a2a68a2a681cecfe5956d222cbcf6435f28ea9c3d375b))))
(k 8 11 0x4f92ec10e625e7621d2141a8439ae212f3b33eca12f2b3383ba5d3eb114f29e83b1825ebf3f0d0d967f3d95c44444fe05ddcd5db2873a3cac51cea5ce76b36089f0eab30754d83074f88a8f3f95aa45949fa19534849f51e9e14f3f1c50b27f4795ac52ed51294f867d4c11b476794794d6d661629495b88cf42a4b1b28a15a62349182234a1679534a473222a4a7c33d96d335958609524c5470b56ca39352e75112d3a94f5ed1ea612f3b9d454512bdadacc2a2b32d3119a8c7d4d2da2cadab0f))
(k 8 12 0x4c50f02f642b387ae45c92e5e45cace1ec112140c7f3c898a82a54e841a7c26ee628c9ba0cec5ccfe5188326d3b4907f4ea775b5381dd3b5d13b96d045453a28c9690258a6cf349a18b1a777125a2d33b4b53b3115181c866ec90b1a767e27b3b4f93f27b21958c110623a5f4485503d99c7536a90bd0ba555498215999da4834ea866e2b32b1025d84facc5389f53d66bb13b4fb05728d1634184d89aa94f831e66c195a865a166c11455ea2a4acb31436960a2422b2d36837acc50836943713a90e9f60ae456d515a5121064bd3d1e13a5de5b3d172895995b1676995aa61e28a5dcfc285629712146c54378692251e07e831128f5d84acb412a514d9ec4da5cbb93f4dc554e9d12d9884cc1da2cfe7a2753f25e560a19992a3aa5c29eb8cce5b31083098946e213b69af9ec924ac20cd23aa9c1eccd473f4daa59311)))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x208002c000000000000000000000000000, 0x20840282200000000000000000000000000) :=
  (br 150
(br 100
(br 81
(k 8 13 0xbb270611f83b8fe76678793daa42a85d92892d7d753aac44189567adc16e3f3591e25c5ba0f4e1049e96fbacc4358a984854dd6625d22280a6205b29571dca76584199eb70aa928dab111e4b96eab4489d33c4a93aab222bd202a98697c97886dd4afe0e7e25d57a18ad00af0e57083c392ebea717ab716dafc9e561fc3789c772be41a9c10abd41adece730aa205653a93a5d4d52eab487588d54da0b7359423f16e106772dc7fa70a1e280c4d711204a11f8972de876507107f1135a250ab909749c364c422caead03bd7cdeb13a8989478895d7a23d512ce3725d56a5)
(br 88
(k 6 9 0x1e475529241252e13ea55491113f2513e48ebe494ed5c1c45d4a8fa4ed14458ad4b95714e29cab4b9d6aa6552a16b38e5433d16256e25da29b412d9d989271dcb70774aa5e56d9)
(br 74
(k 7 11 0x4044789f2b8ee223750ef3d4bb3a16f3d287512226d1560f29f9ad6e5bc180fd523eea43ee54a580d5c1c6a2436824f5420a9b8a8423d554285495ce351c1838d473a1568510a97e7450d0d54dd603452e2888ab25e5654e864355128511c18ad2a44364eabce849f063ab0c2764eab80b64539019392717b2fc5886dd65611f57a18b761c6f16e958cf93a0c93d7c4f9865bd2ece7f)
(k 8 12 0x51c2a5364f85acff8d514ce12ca0aca33ed67f5bd9c2dc77bf93e1065556b3fadecf5727e52cb19dc5950ab7b3969a39014943690a59d3b11ab8a749c26d0a52d9c10b67a58a0dd64e554db8d202a08a588d5c2dcbd4289b13134a9cb3d0d53452ecf42f53e20c9b5589faac4faf56e3642f56e8513e4daa4ba2ce9f09b6a89f5eadcabae6cb90d112b719eceab27cbcb8aa2989314042dece13e2de1b67c69fc3a94ad922280d5e9649c4c55a6a94b671273fe34a8a0369223579e854452c457a9f0753fa9c2229f5eade5e79))))
(br 97
(k 8 12 0x515272875713e27d7217a6d569fc2aa6d107455095a852ce33880c34b3cc64e0a29f5ba74294fe428850fe9d3588516c1d50a6d28a21555514da5d50cf41fd5a11e812842cf6b9fa8f315a89f16c5095a6d0aaa62835282bf7593c055a7f9e93140427ece15a4f54b67c69fc4054ad9195a197f11e2e257bfd0d3e40494adc4f9decf57025a7d67a1927988baa7e32b5a59e4a18c8a868f0ad4585ad2d3f7fab85ad2c21a50d8d072b119a5a47573b8a51dc8f4b8b1a0d3d312baa7a1dcab23ecf0106f558bf95c509dd072b9387f28416883b29aa790419450220d434d5ba5422c935e92504745d1cea0ceab08e1b53193a2c3aa5e5630294c9c4ac8e970ee5d5167932239a74938556bf8919f752ead6021d493a2c45d5d5ab1)
(br 94
(br 79
(k 7 11 0x794298c9fa8e4ae7a8b06cd1d57bf9752d749b3821d465adfcbaa93670594714916a6d3cd9c59cfe6b28ea1a2c8f4b0b15382aaa5491714ee2222d626d43aac4f52f65d6e5454bc38a2ac50d17fa598316d58dc50f43abc8c428750fa8510a4af1351388b5a9b8752c4aed73f14747988a39e4b3a5e59e97af1472634b6c859e7b2f0aa2390f473c90e220713c9fcaa8ea6d2d54283)
(br 86
(k 6 12 0x6915651ae42dc554aaa33c8daa114608e8729c43a8cda0aaa36cac45d4964ad8d3f947020c653c95367438870f28353cac1fcabcfc9d4628db331)
(k 8 12 0x51a073b52c61d4b98a1b67142b88a388d5cae93b4fe62a716e4fd561dd462952f2ce97c641477fa5c36a20f32f21b4b8894b2d54925e94d9c88cf542354294f21b30da5c4427f895196a444799ea843238da5a7f31aaa0c2e65b20d1e16c1c462d53c3a965f2b84327b5340d0e835181b516472ce62f0eb996c5ccb66710d16b51cc67e8353d1c428a72ad521b31105b53957674a853a1407e989fd4e7914222c962846b41aa67a0262753691ca945a9d6216f671674950f470a5554259e50f8714e3b8a74585930e4b438950b23636725a1c675f07543aac8896b2ab5f9893f27f9761c436a250c9f060f3552ea61d47b5cc4b587988a867a0a12587e4c4eaa71dc2c69febd872eadc0d530c355287b3a0d472b)))
(br 101
(k 7 12 0x59cafd0c2be4192ecf2b43a8c3394e2147f20d2343a7c6c95f55c1e5028751a944a8a7518b39dc41a032f52ad44a8b5538a11021546d3655a36542a314652895e8495d7d4950a150eab04b98a5612bcd9bc95d7d570afd9e8616c2c8ef5f3c82ad542587d154de2d9e4da87043e1cda1b6bea75188093ea716736aea67548afcac5292b407122949bba97495953a3c956ab1)
(k 8 15 0x14224e538eea11199faaa56a568126ca5518b48ad3fa1c378b20b507244d7d023f28e535025121d065684c4ee1ad02852aa6d0c2085b2cc6125d2228914218662b53aa8d7261cad2ce1de5e9f8a395a0c106a395d34187b39b65635f674bc61ecf2b41a1d6ed52aa9f8b3a7f555089fa7ab3a1421495baaa60227455aa44a89fa0d46254d220d0ea1958a118db39fca5a4ea9a7f57568830e6a723d4b1021428310aa5c04fa2832b34a543d8ea164f214f674086d0a795d7c2dd02833ea8d6a2b4c896955eca2149b2ae972ecf44d9061fd575687f1436995a1d724ec61e77250962d4b21b62209b432df5592853d7c972ecac5a86d1353695f5ae243c95211f3f5add4ba2aa9a9b623010790f2815182e8e6aba5ca336ab562cf)))))
(br 132
(br 146
(k 7 10 0xfe48ab4525aa68adc64943618b8d0d6e792562af559d88532e8608156b2c40922c9ac81d55acb28e11ea99d881d7e86c9baa8c2a75a2ae712af29b0a222e4ab2dda214b112526bbc8c328e55d3b93b251e32cab957af82aeff57b4b46873d)
(k 8 12 0x2ab572ae29757aad2430d22aa85b91aa9a5593450b25596e16f636781dd23792c76716548a85866342e941b2942a90952ce85b2d6593272ce2e4b3aae3cb0e9652cc2ab465850d95066155b632ae2e67631f57a1d567b2924e28f2727e888c993d9d460b78891193e6c3a9ab7128f4d514bb829586d988a5355a58556971115b51ecb279ecc46c85bdbe82446a21b34116927d725ba1ece25549ac8ad1b255b24c2a8629c3bd9c88a06396aae49fadd46292b70ab6496e2cf9561a54504ab649831b3675ba8e8a50cb4adc2e85a50b655bb3cc88bab0945287694285d786a3515699d8a388b2498891515422c2bfa869258e22c3131af898aaaab262a7c38a714f5fb3b2e7b2b))
(br 147
(br 108
(k 7 9 0x4c54528b0d08310f5f52e6230e5b27e21ece83122ab90f4b86af42556a4352b5e94504ad868b0d64aac9592f808ad4ad7a28c8517a9fd1592b703fc0479a582ae6b010b52a8acaad3b0d4a8b0cc562c3)
(k 8 12 0xba8bda6cc53d0ab0c22acd6a35ec345ba824f50d4289acad0d889252dc262c95b93161a145b8ab1e4b1618ab1e4a313192ac59311aea7423e7a3b8c9429314f44ad470d5e842b3c2eb3142a76c91815864a0b73c8bad9546c998af6ba1933b2842f64b7b1419285ce2c8f10aa19ed94809924a54d5ec36d2a9083549975185ea3d861674fd6ecf292c317598851c36d2bd958285522a562cf0a14eb0e022eb310bd45c9423e764bc1b53d98a8d7a4fd42a912a4ecee50a741cece9285d2caa58bad9ebea398a15934525e25f4d14335419572f68e0c3508a329d7b479882f6eb470fa86d8e4a1dca113f948a19ad6c50cc6022dcbaa5492ac4679315ea8e56b5))
(br 159
(br 148
(k 7 10 0x5ed9c30d433d4bc2c602568af9dcafa9d962bb65042dc53e27ab715641d9e57455eaa4516e22969f436c6594b3a5f4595b64a183eb172b12f4352c3b807e7d41af56f675190157c5d131ae880a867359e8a9958840713690d9b1a574d21a98d7465d165eb5)
(k 8 14 0x364a28baa542ddb32faac3430f67a28a4997699e8afa4461c3b9aa1d4b1acdd56a28d5914628e75acdd428f0e55cbdb3551673476f9796b2d6122bdb2963752d61a95eaa459f6291b2cf430e8520d7b2fbe865dd52fa0d16621b2a8a82165b3d068a951426c8a7658b6d4429b675d6d345175afcc57aa3161a28b55159628cab156b76ccbe1b2b29a14ecb2fa6197285ba94d214d52ae9ad753a5344890b7510d95992d51aa51e6b6926b5d549515d4ba822d454609f26d06d128f512ceabdd65f4d1a2588d12c68e20c65c06eb351019aa621953e922bd2c6a3b2e5f5d5a9610ee8552480a4695dd440e576728e2a60259e62324a72dca1d64a1e0c5ed9e56a30a1caf6280ab21c45ea6561b392b33c5a8a748b2c17522c9baac42f54798cf68b19))
(k 8 11 0x55d7b5548d44087bad557a14ab10c3d550ebd12f2c5929daecc452d456485ed168e51e6b1916a535356c84bcd9aa95598e1caad1c649722f50e26387538555226717a65a1d5767a892f25cb592e2eabdcdd1c6490e53821eeb7d50556336a32ae3367a2cac538ad50caacbeae22c27a69a1d8c25d621a25ea9c4f8ef573cad6d2122cf276a1b2451963588bad5e861dc554f2a797ad6ba192a7a5c5884ea9e5f7713a326ea29555b1d5e8b25)))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 128) (hq (129, 0) (by decide)))) (redAt (p := 89) (hq (90, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 128) (hq (129, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide)))) (redAt (p := 113) (hq (114, 0) (by decide)))) (redAt (p := 110) (hq (111, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2.result

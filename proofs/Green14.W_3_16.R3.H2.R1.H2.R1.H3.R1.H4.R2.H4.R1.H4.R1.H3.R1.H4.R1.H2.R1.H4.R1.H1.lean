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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1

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
theorem closed0 : ClosedState 112 238 (0x80000008000000000000000000000000000, 0x28ac07c2088000000000200000000000000) :=
  (br 124
(br 92
(br 138
(br 95
(br 94
(br 72
(k 8 11 0x4dc9fcf420c779f8c30d6874e83589c7703894d1a8745893a84d715617c4b45d0c2f771564f6ee15a3132c961344eea355888ad2642689ddeeaa551573f274aac6e465924a49702035c7a7156a2c56a4b1b9489bde48eac7439f96346c8d82345d0c888352469d955322772356d448886b11b2c8aa7f4c83f9555a8d07f2aa36b7aa9bc26891d0cb79f837ab4992f6b19fc35d16154b1a2cff4302aaad2bb1adeab1f)
(k 8 13 0x24e12c99a2924468964cc8420ca1266421c499249840e34114393c855648d3235cc9509b42b561388992b58734e4253425a36991ae649c5421428b0a12b6aa8d2aa25656cdc9dd56f6991421435546932472921372e2232bc08a1528a8a0d3b2b455e8b6109969899a8c46ab232a81bd0699192a10c9bd91c528d51c5420aacf53ba8cad33230aaa0d3230d4a89309fc3888e4753b658472b29db2cc222c830955695502d946491caaab29db2caaa32ca1bd1f44892d044f6f6a127a9da4f116488b08b24d14b09b430e8222d422dc296766f389fdae13d38d463a48c5a6a3490a11b979444a1d1851284536bf59b0e0488a96569d))
(br 101
(k 7 10 0x51a6451aac0dea34c9573b031a2d3287216c310955848aaeb211b5118655d0e4611a8b07585a8d92ad11a4753b6988d06d69c76fa2353b91986b52c25a87b4b80f6594b83e9654671a889712e505467118e860c9a28da972d4308e2a38588327643cac21d3b36aec60c75a6a5)
(br 80
(k 7 12 0x59a2a5c4448d409fc3d8fe4b8b18753d9fc34cf62364d0ae25954febb4c9b44b88d404d73f93f2424d459010fe45dec4b91723308592026ba2d821f437a7e8d48b5457e7a468156aa36d3436cb49686eca27eb68d448c44959769928a3f93d4c96ec191a54938af9bef6889861dc3bd246d5ba744ae166982364eda76d36a64feb5)
(br 59
(k 8 11 0x2dd224087db287d1b512a323ebe90291a645197d3168113b46a57234cad46488590c895b87d2762a2892d52395c7d32951a622c9a9f92bbe8892fa44cae224f6461bc1fe22111469250f2314689648a304926a7e6b18d6e9d12e5d8970834e92e37a289704749e0238aecda30cc998c3070231aecfe24f3b42d9107a3693b6509d2a92d30a25460613d90b1fd472517680b542389d3184747cfe990f641b056aa5)
(br 136
(k 7 12 0x176516aa8d12b10d4a970fa4b46a9f4aaa320248e5625a91cac6e2cf01a28b751a742443ea2d5628a430550aad44931f468fa35d6d4b5027f529792474956452cf4245768b13b24a8a3253b2768fcacfe634e8c41ae8b5584685dc8cfe99122ab4a92b51409d98d1a4ab5ca8c7caa20495609fd4a10e492034508d43a44a48afaae6b276164d76747e560d767809fd3a4d)
(k 8 13 0xc916ac11aa596d25ad441642479f3f96a6fa8957525832b0a530871a097f55d833d0b540a42484b1d5caba425aa36a22ec9728c4ea5e18d2a8ba18953056e60561484191b4a463aa49234c8b4db56155ce258cbb27a9bdec48e7aa4cacb1a9b3b3fd4455957157a4d8e56b70aadec554ff63358b0aa2630bdc8d553f9ae561324b0aa8498c488da4ea1d762ec910555333bbd9820aa44cdc2054b55b19fd5610231ab4555a14088791a642052323aa4d655aab45d0c9b1f))))))
(br 144
(br 155
(k 7 10 0x69aac50a2256db42cb61186bbc46f6b586b992576aabd1554c88d659615557b81a18c11365bb0eb7450b7bd93f1574316eb5b4d7a02b6f62ae866fb59929b65c7450c26b4f022bb435ecc15444c9564bb4cc628626c4d93ef66090169d76d73b)
(br 145
(k 7 11 0xad1328d11a4f95b7f08755b5c5fd96264adbbdb4285af61181ac8265a66b0cfa66fa950ab42932bda2d5488961276ad8319773ba18a1b0eddae01fcd34c90b9d4457b45aa85757ac7a23454ec5dc9eff3d)
(k 8 12 0x92d142866fa2a642349b55b043053facb0cb682ba193d50f262a6d0d0ca1ceef62b210f7b32f17434582148a3548530cf6a24f421d0c9ea877b28a42e7a2f5ab15a2088932d2b87a1a2c4768650d450b5b2d0b1d9ed448e8b6ab343a6a4a47450e3f5956cfeaac90bfcee4a4ccaecee7a2f4cb14d9d864ceef6659b4082c99dad6860bd8e86d64cf42f55609937b2cbd8e96d3552564d0c5dc9ba1959658ab3244ca4ab50ab64b567701b9961594a2b2c50c2ba9ba1d1596b50a2d4e7a2bb1d35c5ce3bb923a6bd845355777a1af6aad3276566aa2b417aadacd56862fa40ad4b4aaa1821a56b5922327be9274ef1a8d060a7f3b34996ad2aa19d9269af64a49c318d35dcee7b41)))
(br 81
(br 105
(br 158
(k 7 12 0x2768eaf44757a1a288ced0aa50d1529371ae858895516f37508bfa1d7a554410d152b5ca12762aa6bcee6e126671113b648874ee3abd23dec8e9925583450ac90833271e50a2355192173b0986ab59050d54ea215933b085308a2215931d5e92b5fcb08e25f04395c429859203db9d0e3a47097958d18e9f54acb)
(k 8 13 0x127141b1a7e196a4a2345a9864dce77251618e89b17a07f4535e227b17a408bd35842b5d6e2dcbd204973ddaec62d62f622474d7529ee77371aa52aba196a58e852c74c95e893b249d97a51596a54396f4311120eaa50555649ae2d48eb2c938379b6761a2cb2f4b0dce3a4735e86143cfb2c10f9f65d54d79591d088a24b5b1dac6bcac2f858caeb511cff3b9bcbc4eec62ac37cee4e576666b88335c0469db24feab16b1ec7f6bade6e1633d9561ee77371553e93b33808d749d3b2c23b83faac27896b742a24266763b93b37ad422355154979db2e57670853781ca156a12d42d948920295a756e2251d34ab5282809429d649610fa852232b28226e23255289990ac92aaa8c752531207e428ab9f65cad7b59))
(br 100
(br 158
(k 7 12 0x10e8b0889429b37a7456a222a31f4450a50c2449cae1273fa148b5595b1773b3782f485a6893af4a8a14928b068a155b0915f4389dc0442c74de9dbd810d0b5124f3f0713695b09c891c1b4fe294ad1373fa74d20daa507f9d87f6ba549d96e85a74ee1163fddca8ced7a9f05eaae3e42541a189d8beab858952b536cb)
(br 172
(k 6 9 0xb52a28513e554aa49d169faa2bd055a0ad222c55a8ab410a9540a8229b2b5b6a32d26649d0b2164debd0622c5090e9bb992b496be9d)
(k 8 13 0x55abf4326e5ba164751f4941b2d20225444b5450492ad13ebdb184faf6a24ec7f969544dcbda29518e92550e4e8b08916e9fbc93757ea22d412d0e891ae9fd686ba7d2a9d08e11cbe4ac9fa13432c6259764dc47459fc57d7a84c2c35ebe14a8b41c9cae50cbda2c196d156850ef309529c41175f239fc8e8855693a9b4389697a21d3a4725a57d3a895b82f68627737137a8d0cff77095d8d4315b513fa16590a1cde7696838ab597094fe0c554fe68885ad488a94da27d7a534d5294a0aaabd2b4aa28695c744dd275e956a2214a529a16f554a94a6d1960fed142ab612605512575f0bba19439795f9587f0d7b59ac424a137a6e6fad13750c3bad4de021359fd3e954e88ecec216f34d47c2ba9bb6812cfe9f26ebea8cde5b67)))
(k 8 12 0xb19a423a2352a767b0ad52a6c52936cb0644fb635b8ad4db545b93b52885a95961fd3b6acb42756e5e8bd2c7374b5aaa108b978bda88ad2f4b1b54fe1096ad8c358a5238bed75b95114a6a9b42a2d12a996ad13baa967043b3b46c6bda0895a3aa50529fcaaad106b293ebd10a44442a964e2556ed726e8f927b38d727e7ad52768e95985b2e5aab25a4b6ce12d349fd3e12d97c948552852cec9b65893cb5aab5)))
(br 74
(br 158
(br 145
(k 8 12 0x95d65836f17623ebbdbd44b791115664aeea2911613086127693b04222bbbbab21863051a5726677513f8852ff272b25663eb731e8f9519d9fd237b061286c21a6ab2eeee47c5be56a09242df564aea291ac842d44a89fc8d0bb1f8c94bb4e7615bb0b5ca4ae69da5a69dfe4f690ab2c26b6a4c8ac355ac97f9d8addfe4f332920924ec52d3b4845265426089dd546b8d310b7b9dcacd093343a8849674bfb3acb256186a1235af49b085ba44c4b0418f4196f7baad462345)
(k 8 10 0x12284c4448af499a84125564d884a8b1147d6f3713b5097ad322217a254cd0a21450a2309368872f4425a31f213112493710b690674250b9124a5a50b4348b24889420ab61a5e6e222c335e5a25c889fc4b6d2111bd9fe126d0a20fe87248830fe6b6b8889fcb29d049a6a4a0ff7788a45929f0ab6486d1514b9833b4692d10a4bb261623abfb244b91d14148d55561249164c7d36099369bc5fd0e20d2ea50d650b25a6cb))
(br 172
(k 8 16 0x5a855af5929116964d345e996ad19661b043b8779d860a34bfab4aac75969b14d508916495f48e920c35a9921934d2f70291181a6a845a96ec1aaa1432e665f6825152716e2cd5733698bed564761151a6a2260861b076e2d5555a47f123bc93baadec48d6e55edcde48c41d5448ef21879717eabb72c8612d4911a62de5ac1c68a2c8c3fa672d16a918a13065b4912260a2230260add45124919fc912a8a1b0c69aac102d769adc73554294904697b8169d54a2c8ec32b2a22842f50aa6a4430e86b5aa97d0bdbdd54bde36822256d5465a2acc90835b6a27f1828d1ae3d848b5d5695ade471f0bd2d522292a2986c2514abcb62225c40ad491adcbe95796a958247caab0abd1823253a5e860a34ae3043ba74bd41df45aa3f2da0c9415ac3a08a69ac85133a6cec5a69aa16493b285a701)
(k 8 13 0x1220db6322c48d052d6baac2dd3a29b014284284b451767fa88ab48b2442a5a1857ad31ae0d696a365dd3b2a9fc4187f35a744deee379369164a7c699434391f50d3627c4deaa326869b2ee3ba1e8a34cbb9db2c369664f8d32b5562ec9f10aab4084ecd69f13e9b08169aad92b511f6485350ec95d86bb4c1bd37649a6895b84cda62859640512850ce9110210a6b2b4deb55593b50c4ed09648c6d365b2b0a14896a136c90d63db5cff374f8b5141b181ce465a58cc8cb4d2ab1565345bcde5ad721647541a1b2c1a32b405565292b35c35da2895bb4c215222ec68aad6a34c34d573b1a68765850e034d2b44696f114fb24da222a0ccd3b133a0d0c1569b9dc7c536d22774d57da621669ceeab2b13e55827cd63d95623b18d32869f0ce69aae761ec849429f06d42aadae5145591b659a66d09f32d93094dcdef767)))
(br 67
(br 158
(br 145
(k 7 9 0x11115148b443a888aad0b551a222d2d3688b545222ad82ad1761fd4528b611439dc7e560c96998c4fb441ac996983bd74999ad1abbbfa744eada4cd1122c444da4bb4c88a749a2bed724e266876925745a88608cb266a343179565837f2be4ceb2575519d97fa2c473ea5)
(br 101
(k 6 10 0x1591162af5142b24a890a036e1c6faaa35162ada6bd2120adb4a1425c8ea16a22d285a1c24469368b648abd450b9697325c42845a5eab4512e5eccca08833e8a1b249dd551d239b5a6a5)
(k 8 14 0x55d512ae99d7ca18914587134491a8a136902acbbc7a9676216b32d0b7dfe76a18bfcec1a2a54292410ad1529b6d20ab4292e566baa599b4c24f8d55d3355852aec49eb68b2b61b4bb9dc2592564bb2775525ed79693306d9da677330e4eee7436991c22d7a2f48e2955550855ab6aa97787222565538fa2c428bb52c244ce82085319373bb4a749391fa98a0e1d51a1844683a94753a2871f8491c5097a35e222959113ad12768fd46d211684e451123b51aa8c59211d26d7f4954a5fd433b15f958bb1592ff5dafae6a599c4408e7f1166d14a8555af5a77b14212f3b213115665a4ec54509a19c45585ed5c2ef0f3ba1855d6d2baf9fc554d629463458444921fd7d768d26d929f)))
(br 172
(k 8 10 0xa6a3e910fe2840d6eec948a7c0ff554588d4284593445d5522ab069558cb2f45e9510d63f234889712260a342663faad832d06b27647286cb80b250aad092284318832b4e2574b83f284fe5b41fda76125a5ec942af259692d3eb04c254456b045daa2d724a99846b06932d14280b248e92d586564bca2d848ed0eaa0bd3fe7e4ad342a9447d252249f969430a1a19062846ba36937f157a4cae461768d1fc9b2a2a0c7c85649254048e83f1dc6f4517a3e8bdc2ccc5b9fda69d)
(k 8 13 0x9f116cb09f45982ab0d7a082ecdb3b558a8d8d1d8fcb4286ab45850ed34d14d246d35114a488a8ced0b551889d26c47e5a48aac26d3abb449250da11cfe4971a590fe928bd4ee877726d3e1761bd1d45a344cd0a9b65b245159627769224b7b2e562841b556bd17a26e764717a89192183aed154acba1b4c16e915e93a2f44cd2249d633699c32d5ac15588e91136cec2aca8a5f220fa56de71b4d0b4d463b1f968a493a6f2945d956d70ab9393b011325284b1424e9ad6e49ca2ccc889113594a6d5593b2ab454bcada650442d5497a668496d9dc7c091c8d26d28e8afda5459780df4da4da421556295764723b7b282899391d13a4d95f42d7667432762ab3b5161223aafd349dd54bc8972955baa97929b550ddec99a3acb42cad9367)))
(br 151
(br 53
(k 8 13 0x16e65a84554714293f13747c5559231c88648c5136348aac245922ee37b245dd927f9d8c927ea895142d92916ba7c245ae35c234852455631c88a89a696aad124dc509378892c9b111a8916d705a4b536a1aa33b4fb544286bd8c3f8cb48d04344fe42cb5560da9f1968b1368564ab40d75b97ad30de1dd6ec944837911bb9371be76235aec94fa746589b32cd35593b4f86f1325993e816a896820d06769f1519da6d92b5)
(k 8 16 0x6488334c23e8312ec69d9ae6f52aec10aa13d8a13f8d344adc4082ed6acb23a50cded35282248fad5762d5966f64823b24a15ba6c489164ccce1b533244de163969a66d4ccc58d39dc74fe4055702ba950b330a15291a47eae58d572868fcccaa26f6323ad3429fc2a2aaad3639ba4404952a148b244de034e66a537a14911228b2698b26ca1d8c9693358e3f1d287270ad244c9b19a73b3f91f2210a489bd962c7371375e9112144ee6ebd23d5442996047b19bd7b4308ba18cfa44b1d5ea31f133428bd458ad13718af522d7449011639b91c3049db4d0a28a9b65d544d90a65d0cb18556c6c1a18b1caea31f5aaaca195550ece02388d166e0fe1ff1a5935e50ece50e6e6f9d8a12f49d092685228b6b8c90fead276d525a50ad5369f))
(k 8 11 0x6ba4599088cae6e07a851228d6489127c24676a2cae47512664468ad31339dcb4554aa509324b53e2846ba7d165548ea7e7114569a650a1924acb59a2aaded5751186514d74f95547499edc4b55cfd22bd2822dc9996e469ab2d4b9091aeb750425da32d558b0a6648cfd2d12e1c4fe2acd750d23519184b9c44b9166d1360626322d2e4fc8b809a28564ab49b9336493717ad309da152e4d89dc0488ea4a1c748e12e6315f5d9bc62c9bd81fc8dbb87744612276772d71132b253e2dca0a7c22ef69d864d153b35ed61bc7727d777f276244af8c634cd7b59feb2151cfd253ba2cae469d)))))))
(br 106
(br 144
(br 162
(br 65
(k 8 12 0x51d2f26f1b08daff655868f2309b969832450a5f494e5d4226ed75ed6c2cf831ecd3969232472d27a96a3365429472ab5b20256e5a4f6cb3f5095b2f64fe475515bbdaca30e47475ee3c8d8b591a324043ed9542125b8d4cbcd6c8dd9e5a2a454d544288da7d53475e8a88bbd4637554942a323bdcf6223f16562c9e89b98dac556630ba98bbabaa323291a2eb61515dd4d5bc982d56569d4f3e2b6c3155a9ab7319f85ada6a8cdc8092daacc6367712d9ea62544bfc66462635103f2ab779888561c66b630c2e95661e2c80d9e1757)
(br 76
(k 6 10 0x187202d32024fc64abd542d44ddf5425e9190c18cafcd31429f11ab525d1c5aa824649e8faa1b289128d6527d7a6f119b291a50eba285193733b9e85fa44d727d7b23)
(br 54
(k 7 10 0x4b5372f298a336523246531b293529155ab9199dc042324d9689fd5d2d26e8c9194c65b6542a222aca312250d561ad1a9f5eedc1a7113a97d51ef22aedd4b565988ab84faf6aa4ee4779a193b13e09b47c68eb658c88ca16038b26e8c859424aad744fb748caba6ea16ae888dd122ab28c5f6866ea7d7ba1)
(k 8 13 0x111119ab8a8d56233d3745490a15669d54dd48af4abad6085b2a233755ef655cb5af68649cc38bee4cc3ded86ab222254d2bbad9572aeb2c645ed54324d7c9cb6164dc9b9745ee6f1117b9bd1cbd977239d8bbdacadad69182d592ab1bb2342d5c0c9bdaa3239ec44556d68580df7d4faaeb6bdd095c12788aad0e2557e28f199d8bf20264a5c64aae165c45f6aeadac31917dab88b34d7b55a1893cf4b2c654391825eba5d374bd2872f097559368d888aaef63250117a916997c27c4d9bcd392a8667c4393f478ce5c8216a4fd549191948cef3b13d6488b5d8978595756d3b8ccb44f8ab27d226baf46997b9ec44578b))))
(br 157
(k 8 14 0xd31715968e88c94546621776b51e332d1a65fc576f635ea311318695d89b93c96891aaea2690a32fb4e4666f87b5cf496947b291928e4665b652688cd36022eca3a2325069d96632ddb9b425c6baaf863053fbd888aad7655d5d12e452025f6987520219301b4a8209e5fcfc4b9474db4e334d0a6e34a3d96332d28e5e623253689e88cdac2ee3347a696b2eeba450c95584ba6c64aaf8650e362ac46f027f19297bd9016997c18d3fbd92d5dab4822549b4f44a93ed713d6493d88dc48c869c953d8881869b194953d64e34b59930115e2c4063247c406336b4081b48e5a96b1473f2fc668e4dc4fc64609a74730f239ea6447d31a695116ba896bb2c665a46469a46bb1578c84f69923195bfb1ba7a8dae7b33)
(br 147
(k 6 8 0x2f743431615ea622cb5b8cd3450da6888a3b42750db655ec94649654285f6c248ecb3f508ade3428e8bc39a72910ac6cfd7b3d)
(k 8 12 0xa12ac56eaa2fd23156a99ed444592355d0c5faf61934348d57190c9559435fc2c67d772f841d46fa34dba34e5a10b55a1855937506ab7b0c1883bdd567e0a3aad1c596ab4d96c2ca690b322bd9b42aef699aad0e3f090b8d0cea1796edcc5ecde4a404dd147b284cd1ea319a689fa848cc7c80a8e550d3b5a475d2e6a3a465c4c3a7f478ca167a29acbafa4652f0a33d9165faba142d7519985ee8f094fe171f02ed754d8084d5f6ca2a454d744fe168ca145ed165ee7f7d9ea84285524895107548aa6ba24469aa4489d42a52365368dd232a888b246fa97aad0abdaa81fc6b8e507650a19e94755597b2b4cab85f571b5cf45ad96b719041cf6a69f81fd94c59376b0c3e46cb4da3c2cb58a39c434a0506595792d77d99d465b31))))
(br 158
(br 150
(k 8 13 0x1fc4b8bb3fe2c5d9af331aeab8ff2712a346959184ae34591424b9bc418d35da6cbb4510e49c21cec34e77571bb452489ddac55a335b3f84ba6288d14a08561a73b05731ab9114c68a492ae2aeb60bb71295232091948cab25c567fc58b2a472709b51aaf3109f26efa27e5f45af82bb6b142aee7d4617eaf3108717f464d9bb45418c131210c9ba8cec43971aecc666a90d3c5a665442be465e52448dae48d767f292a319228daf2f08e5ccbab2d5e4e55ca304b976ae0c36b1a25d51a0c3136baa98959657330cfdad5f5195b2b6a8dae677d989712e285b124cea36b10bcfcbc4b931418b34c6566b898ec43f306fb65131546d65f62208da8dacd6313114ac8e8a85)
(k 8 13 0x48942a90ab518bb2ad23770aaa46a3311110bb88a46a26085dd7434ebac10c6869e376b6b8c8d3175236085dc4523519d85eeaad3085aa82fb6baa9928548d4663330a163450a15511476e9476986b91d7552154406328504392b1942da42957e122d3429435d60c9ca8a4634d232b8d72eebe2f4a14890128c9d8404a1bfd9517872475117db2a46d3428a12cb5b34c20365ada77192921af7f8cc8d822f5112fa5ea441196bc445ae333bbda46852222aaa12f52257c63eaa40622554aa97e777b222aac8cb8a576542b4c1a73b595234a826e6e91c446baab192eb06661dcb2a84aa9195954220c51a2d7aa914955d424a4aacc57a9121634d1911655e3c17e6357bd8959186e97d7db2a167f45))
(br 151
(k 8 11 0x49c46676bed5494d341033f8c893c6529a685ac9e4b692324ee6216b318d88ccee6628249d6f2927657e4f194c69b5124a0d351aa49dac6aaad662446660852856b318d86ecc42e96a2d5132593d7425741c793fab898a6f1b8886eaf44c67e57e36a126e445566eaa53e0dd5baf469c44648fa3247d374ee554505566f3757a91111292abcc5a6445926ea151240442e4f571519881852edae375594d241de4b3b5ad14a8854ccc6d5ea8223ea31a2889b6da18bb1a179f33e155af979b5a6cbc883a8d8e3737a295b0889525d2d4a09871a44c964e155db9b58b2a22f2c6db4db3729a606aa44571448c1155c0a04aac471a21533a8c66772d)
(br 95
(br 132
(k 7 11 0x25c4b9b44b616a31454b87d1554612225091aad441f5166a4aa48a24631119f09ba767fc68b1a5cb19fcdb558f8ad18da48c1446aaa59693425c609b4286635d9fd4a1a6469b422c974511a8306f458fed725206faae448e1f4359b6ca11b5591a45321242445f35eaa27755ae889a69b41bc28add226b9f41ed1212441984ba1133136cb54677)
(k 8 13 0x1f45f662bd0bd8dd5428c3793191a64ee09437ca4ab24ea35e82aabd949648d83dc6f3e6f50d14293259d82c9dca1a293b4c7224c425291a2951989dc264973bceca18d89903bd44aa1acc31ee367f0b237a8e4eb52ba4a54288a765157d24a50d75919f87d4955d2334d93b044baae17450a2c97a28832ecd73f8409fc081184f6895d9311fd06a52840ef6341a8c2048f9dd06975a8dd2f29b9651f2e2092ad67b6ba95821638fa5c8fa8cb2a96639f23e14a77b88a525582a08a323e9798d9c504e247d0213bbca95822041c851c7d123198e44db2d))
(br 179
(br 74
(k 7 11 0x13b8cccc6366f09069c9d1f4de134d0bea3737888405837d0cebd1a660c9e322db2b11a5367688cde13451a6518c209b3f975820ba939ec5195689428aa8e4753221b2324b945596be236665d23e30a824ac10c66228954832b1b91282a291b23e8c9feca308649dcea5d1095e6229f01188884cad1f68a24db2d)
(br 67
(k 8 13 0x13126309151989311655baa48cb064e324851923775b3147e134d26219c98b4d524ed820c9a8cc6362c73b2832b165146ab9dca6a15a610b7b55dbb3184d5410b19326a218719609570bb989434acd765225a610b19042c657b5128688955675525941766311a777b42b4cbeabac19991121498ad240531aab4c2a542252b2d7e62dd8d8ab8c92cadd4288db4e23312ae3750b2b84d1458d093295a10646aa4374d66db69452b4a8d8eaa20c25cd72acd66dc89911528910622693098f89b234a10b1d2722b2a14a6afa112834cec6a92222229f1452a62289c68b751e525f6ca6d8c87f112a318499b2251533b2a141fd4646e8a28d1b41a66a90bb13e61bc9575142ad52518c91bc973ff25b544895a8d7d257b131ea3d3456d5c99a8b1bb29b6632d)
(k 8 11 0x5aebb31276d30faa89771421376b4ed0b5d0de3faf5a7452a2232550d63b8959acded3a2c9c959439d8ad4d8aaa44ae86da6a1427755368aaa452b3e9dda6262832b4a2875aa9b593092561d46ba24b6847624c455b5ca6c9f2e165226627f568a9e7c55877428fed72325366327af8aad153b0ba2dc7f2aa7b12cc6661026d0ca8507f0e50b510da42ca44b96a16bc09a47736864b450a89a480fd12b702d4496a370da28eb1956621dd9f22244d8e129b0fe56e6e8cb5d072d)))
(k 7 10 0x2223e95a23e3bd05924dda7092ba5756a2d64f251119292509fcecee88db4da2fa851a7093e8a112548b4d7b452561924bb44cf844b24bf11aaa3e24a5921c928da9b09b9bc2415d6a50c9ebe285270894bc26921acaa9436326c5a964ada564deaa8fc25072d))))))
(br 110
(br 144
(br 146
(k 8 12 0x23e4297b43112214bda2d542ad7a192ab9f93b12e187934fc2e5a2acbd6984293e5d9865557a8b02ee769158956d3d095c9d92e5580fd3e27c870b968ab54c8f99f5ed0d1604b97d22b12ada6222b130c2879faaaf41dcbd48b24562f527286699434b4d3da85ed0c85cb4d344d64698abac33f35a3f3b20e2c1765a244a3aaa9f5e8a3cb485c7cb0aaabd98822d7b4714188aee4e44547161a3cfc88aee766d2e6bd955ab85ed1e362a49b0d3c3af7551a6bb2ae5ee6293cfea63029f9f44b4bda2d543089b3acc6b683)
(k 8 14 0x11923b431a584cf49691d9b94d4768625b3b424a6c767ac3069a693e46cb889122529a3d351d2332d61ad469b425ae664cd7f0429d4b1cbe04244aa1d455a250abda190b14345e844fe1683187338f87f24447eee619545598685069cdd3d888569fcea2ac4db0d0a6d153bd82e89f5785830c9fcba86878b17730e1614242dec508ea42c2e7a838494313e569b42ae868515a42cb63a2f45ea7a26e664b4a1122bdc5d3448ab4b516d508ad0fe48e2c45a0e167509b2def62f65ab0e168598d54276972a48a5a94314232c8d1d1162aa7c9689f2a57a474bb22e74e256d232321f49bc6cd334cec4f48aa10b59b55654841c8c4593f54a7caabdb085890731276a182acef1a245622250719a6839246ab91455d2e0e53d50974686f613fabdee7a1069b12d35aad12c910608645a243328b4ff3a326fb7b55af50b45))
(br 95
(k 8 12 0x772f64b2712e4954a20d1b49d32b504b22c835e925122a92d4ee0b53b97b318d8a50915ec9492829577650fa98c94ee9d2d64f5d0b2a76620c361233419d85d96e9d34c5dcfc46d0e4bcec4c858cc53a2c458c949196a9948d24ee22498d94a08fa98a0c46f029f8b115658cc4aa915ed14266e226856936aa0ab9fe824d528911575515d204fea58885c55b48a655524610bb292b91a64ca0b28e9069922d1442c548968a20cbb3fa94ef090712aaad494da1a4bd12547e8289548889fc5064aa92d43f841c955287528959a685a941a50652aa42c55a1768a15b6532a4a6d10b61ad52e2dc1febe1dd06a527a0d2b7106a538d04466ae5a841a4aa5324ee052d664a31165af9c4d3310a5248a5324ff1111621d4591824d7c328ea6db2ac53b2d)
(br 88
(k 7 10 0x48c2364aa695464a466527e2aaf448848c458634cea1651dc3199c454a0bb37a443f0534899277928c92cc21e922ce76bb2769f16798d941848aa1a2a74a493e57eca2cb5f24b49165afa9249ab89f13e770874f8b35f24b49a289f1367b16e4f9f66630cd309f888b4a1d5a651a62b516116ad131c0c44ab5505e9245dc4859061989c4cb452764eef28fa5e57c25da73b1654ec9d45c1c94db2d)
(br 151
(k 7 10 0x93c944f8ab6989f093a1556d335ad45089f2aab75e842a244fe4ac94e848aaca15ad7416398e2e7e10a9114a46cee2250ad112210aab136a55ab4e9234d259d8505521acd355a249f85548a7d7b4511d4d9764756e2145acecb3aed1d55854d0442c457a5144fa7488a1592041a942e89ec9428892956a9b27c42d194fa75a32d)
(br 158
(br 46
(k 7 11 0x131131548bd48b4c5955798cfc92942098a23a524a943246224a6c5286150d250a13ebd54cb42867f122142a4caeae85c286d10a9109161d6c378abcae167fb292b0db8d1233f16e12e7f61895adda757aa937256968c3abcc68b09)
(k 8 12 0x4fd270ab9f9276985dc9d3f4ed744c55a274ea2626d1d6aa2832712f3b928c92f59148c6197a3455b6542cb4a18ab2227fbd9575ec9f14211c4c48abeded0aab13e5ec47429feaa049efed342aaecb091a630cb0a8647ab8ab9d868848cfd2d5e954654f8d34fc2feb8e2e7f494ed2d918509526d2744c994958a122825a844db456e284911a69fb45322ec98ac285cfd862642ae7e915ea16cb451251429dae8aba2c9da744593a2a49123a95a15a7652ff23a284ed0b57262afa8b2308b56a7c28ea2a472b2f89da4f691a35756d965a0d142a86a6da44288a52d14508244d1b2c9c2ad23692c29dd150b7b0b49254a5bd6912f57aa8c3276ad9bc61e8f0bb291f2848588eaecde85bd91c57d4a85a7e1287))
(k 8 11 0x92883123494ed7409d42d0e322744893a8992d14a2965b48694449214345145b2da4aba2249428bd54cb434cb2a76ba0c6d94a998d7636156850c95da629d10a528b2cc656d32c24882ab2b42a86522f6b2d7e631ba294523a93a5285141aa9410bbb15868b2b0afa155db28752ca85aa852a84b2a168b3117642d871f84947554850ea5950aa48476ca8514b49c69fc4fda4369315350629693571124e8715288dcc56542d165b67))))))
(br 142
(br 90
(br 101
(k 7 10 0xdf21186132bf4be761473b96855cbe671917655890aacbf2f86f2949714aab9da342767b5d8a526442885528aaced326f5189d8bf2f0be584989be772155b4c44956618bdad3372a3334b6ce106a5518aa9bc1dd76c911baaa5a698ee13ca337a965e554113559ba861379ddec224df43e188c18743aae3e429b)
(k 8 14 0x4da8c4bd366185dd4519b1cb497a7e5964e17f1b0bfb29432ff4b27a892709f2fcd3afa6f1ba29212c25ae43371a217117f6b2f2fea319232254bf1af1614690b4d664dd19b3da6765442fed33f8f945544559b564ab4ac9a60c3195453e2a3194c5934d3065a6917e2eebb05de0e8aa8a6e8662ca1aeca1cae4e0d69514a1fd86bf8d84da8cbf15d8c8b8ae697d56a3338f95512a1fd3e30f1e811a628d7e55437d153f6b27ea18bfa8a6ea507f1bd4628c9fa7e5e5356190b26764c4988ea2eea254531c4974565864c521545934d2aa61b065a772424a896d8c5549f215586f14a1ecabaca8c546aa5452d13c4ec8ea35293b26f2d55cbda612abb18b1b49e908894052aab1a64b6565d818501369fd562a261167a2c04dea364897192409fc3f85d204c64dc0f4c6971cd641fc9b98c858685))
(br 78
(br 150
(k 7 10 0x51a66b116d9ba928d8a32c531c2a94c18a3b696f29b8d16ea32cf33c29742dc1fc7ea24c70a1b5536f25363351a2a24163193286896e616323d4a94a9f0c32fb33b396bac81c53ed14b858cdcbca56133b5d463298d65a6236b7544b4a8ab130414b9f3f8b751cc57f65)
(k 8 14 0x1634512ac1276254b142b0c849092cb45a18b19871b5b895d45451122577d1762dcd665b29dc5a6cabdafafc9994a92985848b39835e6873ba294554498aa227ca8af491a2d26be29493a37250439ad6e2036716206142d868aa8cf676585518fdec46e929da7ed2c9133b9aa22942e6b19d92f9fa3725b4937544ba0df3f1459eadc9b825e8b699eceef613d9bd14c1d444c8d20e2608f50b7d24ac1ab23067b69b2b4c428b2d0eba50c65216a29f8ae825c8b67a8d96665457b069dae6613369ac45b932c142d942fb83a1812abfb2d0e4f49151b58b5a5ece2cb472c2c9939499fcee8b19))
(br 82
(br 96
(k 7 10 0x31aa2a54ab095d9efe544a8a352a4a51f2ae5f2d07f2c2a1ccccb439495945d047a181850f7d10e5f3eb2e7a25a472aa969741b48dd1533aab2e5ed30c60b24d19643a288d4b4b284187543b4d97450f62686ba36be32da65964f693688d2d2aaced1f2565449a4a551a4cb4febf)
(k 8 12 0x9747cd14c49897159cc2a28596db1f4c762712beb68bf1a2b5a8cb1d291f5ad1bb2ab432c9b87d236d24ec2fb2eaab16993d236cb27b690878d984a1a9232e7a4f55f25e9ed54c35111bce8a1aa3555a6770105f2267611a69a2d96b1648556cf514c4b3dfc95a920cbbccaea22bf31038ab6565566351b5a8c13f0aa8cbc49d9235ccb4688b1ae7b3232b2373169ac65a85064a7a58946711a6545925dce8aaa54a3b08a8ac2a187f26c7c193612c5161c438d152e28ab992ed308764a5a7151b2c9234d2d15f50cee0b0cf4fad3071b0d0d97450d3688658bfb8ac4d156834d96612b6c246d54da0c2a8b240bac9a88590cba2ac2c938cf469a5a1973d2aa612aa15b3d514e35164a8c14653286a8d15921465304b97e7b4569ac50b09))
(br 94
(k 8 12 0x26f450fe25465a652d69d542b54659662588ad4c4ea34c9884cb4e6e652f22b48234ceb55069a66862f2995866f45909b434d46308a3119519c6a2038aae324fc28d9755699bd62252a31840db6b51cc4017eaa3d51b4caa8711aed3b5aacdeb1968117439baacaa8aaa8e8ac990a144ed1b1924f52f69cceaa119a6e349faca07a65b4eaa854a834cea42d56422dcaaafc65951b480f5478f15142a4a4cb2eaad30d628c95378ab42b2450d961bda21922feb5ccf3e59d55a398685a8c668a91)
(k 7 10 0xcb304214b6955a1b2e421375508baaa1612ab0916590908d48b2eba49c196ab09045995972136afc5550a1b4950b758890cf70a121a8a0446ac6aa8584b243a8d12c52a6089884bade3e6509b2dccb551365b8d74ad1fb289b09ab7aaa54da0b79ba56256ab98d94af8afa4eb1958b798e144c6661927f065cbe6695a36a22c44da578f5bd550b2d)))))
(br 146
(br 90
(k 8 12 0x69d55434b68a93a9447e5ac9042cef3baaa868f865d1498cb4988ef27cf95514b775851f23696e7d86bf29207d5fa94c93b8c914aa3428b2da45854abf8d8c5941305864fd9461a74429962753e2cacb13ad152847cc28904998a7592a30c1aaa3e61afe5b59192429962938b32e8a2d21b5961a1aaa94c93bdb4206d3199d8c91933b262277012ee822744ecdebb649dc34d562ec9b2ad9285938cb13e205934130458e823048fd071a751a2528acb4456571688fa6164a242ed4a23ed164a765b2f11f554414295905fc5d5426d3b2391934cbf016593e2057110b4723642e5b8b11b2ea0c368fa968e44f85d10b474d9d496865d55022771b4b68e89197016185183b904834d87d2b7427504ecc64acb716575312b48d418c5cb76a25cadd0a2451a7e9d90a1365d1368d65c059321)
(br 94
(br 144
(k 7 11 0x17f0b46c28ea6d30d3a388896ed717e085a2aa5074710e0411a83a39926b86bc6448b24ce5fca9ab6d79bcfc5495d4889122cda2ca8bbb90b2a60da61c0aa66212275342612f7bd14747d532d11950cae56d1b41a16b234c2dd0bd09842aca32b2abb1f79bd93e752ee30cce2a445d0d1bcfa2434cae444469a74736ac68b55)
(k 8 14 0xbf17e97a7b3f0a5b0a83271818c96169a364c67e23381192a546c4ee5e9ecfd3b5d14a14a8b18628d9260441a957e9dbd86997f4711655b25122c24e8b148848ac706bf17758f3a3243eafeb62f64558e8f598d86ba74464bdc8e7a9799ca0b029ecde7f451921932f1a33dc28d3cf8b49bd1f2b33127e34f02b11464fb46922953107f2353e590b307e37a298122238a94d13f9466f0d79193eb1af9a347c378b21644b4513d4bd3e444715f9fc8fa624c53ea341959075aca7b4528c51cc4106bf98c7d522c6aaa8c56555ab92f4f68a51c445996551b44ae84928da62aa4946ac50a14a184b1aacc4223556997e34c8d58e0cbc8c4a7711aa89f13f696bcbca3941528d768cf4db2d))
(br 82
(br 150
(br 54
(k 7 9 0xfe6269276959dc9d88398b2c659a611c2ca5c57cd35da35621f51f5fe0c215565f89b1aebc97fbd2e93e18d69d4c69ced972f2e25a5a25c62215fb89f4b69695c6bed7a28bca830b1376bdb6761f4cfb5e4f3d)
(k 8 13 0x8582c90b2b1830bcfd645488720d3a42c9c97a7a48d3a49c2fc853e8972eaa44f8870debf91a747e4f442b2c5fa7583451629e87d27497a7a85c285e65642f1759111accf493d24698d3c5cef3e12a13aa950454b057e692b230552cb10e1662cd3ad31668d58a16d2106bf1748d26c20cc5ab75f1f8bf234d29d19f698549f596c1123698b21aeb146a168a490c13b83f24615eca854392307e48d0a8704ad3bb8e7da22a6825b55f889767a1a664a249f192575a65d9784e91a35d1f609a4c6a3e775f9fc4b82cc2d9606164b4d123249f4e83464e3f164ac8e2888b2113271fa74444811f885222408fcfaa94189593649302d88c45f9a4770d74f537aca6232495acad31f80c5a763ae8cb2ca145d9aeae865b4cbf1faa6bea3))
(k 7 11 0x9797f71469c428d924eed2b1169acc6c10b696488569c9c2fd572aaa39f842b4e4e56447d7e97a7b3f0775f88569c9ed2a90fe368ae9feb2276bf9f8216d2d3077beaba2ca77b4afe4ec10851922768311bd864a744ed051248c85162cb24642880d0d973d1559d846cbd3d65a6d379f846a143b817783919de762a596bf0c9a48b1aed663745))
(k 7 11 0x46c5fcfc10b2755b04ac99632c97a167e5a64f5d192304307865da7f3b348a1aacab89fd5d06c942854a17551439b993591828d9769fced97211634d9762a731564aad8e162dcab216378fc59024d66629d05fb0e3ea907555b04d22166d0bf61aa596197b1adc51959559c331921aa9a30b089ac95798d7c5591230559b2c9d0b2d))))
(br 150
(br 90
(k 8 13 0x832ec659a226c98b4c0fb5141b450aa30556a283988a89a75560afc08d959a69a27693aa2814c50a55d31262bb19151cac4d08f8e6a29488d26ab5a223ead08fd8d0b552ab2160837a6ca297c519d44ed472b02fa349bacab596ab25eaca624ec950fa4e93b256545199de349b4ad652fa69514a43f9355a9f08913e9d68aa211ad13685569a8927551ac85d4ed1f2c64db6a544a8ed66229a56a26ab5910a0612050a7f5587f13a9d9dd3e0ba56964a2a629ddac3a8834e883a8d34df67519672a35505dd45022b74d2ab5168c64b1aab1f978464829b2325683ac650a15ba6c676a891075190b245169240a8e0fd922af19142aacac5d9938d0c18ca6c95889a48bb32632850bbc89822930b596ae54495c669b1fac88310c569192b24aec70ba6c7d7e18242c6498c7cb696d98c6c546622cb8b8cd3642c3)
(br 86
(br 170
(k 7 11 0x44957589834910b9095260a0c2c72b5b963859b422e4222d3111721248972db211933136890afd522775130ca8aad824d0922d62aa8e162424c4aba633b51c2cda26d8217ec354b2c5196e4c4d13f9214c552bd16e649562c5863042367ad1216b14861242c34667519d895ccd892430b266689835fac865a5c5b92eb5aaeab16284a422cf95a8b266285)
(br 178
(k 7 10 0x4c449e7a98a1430eb31f042a949f2dda20989b50e42caea565a5c5e49bdb531b3a4255c2c64f7f9e88fa1d824ad370b13064f3d17aab8bd55eba107271464ae6751c8cc50aab13a4dd3d4c4da08b939b5622b3795b41955207f0b0caa936cc63ebf)
(br 82
(k 8 13 0xa3217570a385826d46cbaf9242171fab88fd450b1352e48cfec1095d24306b33d14658a1331af9315e44c6f349566162673b12b14737bc87f6440e4fa8fb2d239ed64ab87103938dad4658cc6a2850269969bb68b158d0916255e7a55e1331af884d241467184cf4426ae42531a4a837919124db6166d0b19986357f792c4da15151de47d1621af6dbc858a16a33747c54676246859383450aa384cf6fe5b571151a4a7a182a8cf71a7f10b3302f32b4f6b29dd450a57e12a3b591f2633d2c42c73e49020ea3598fb0426351ac8cb9e86491c4ed312ba16cb5188b1168d25d6285abe9451aae1fc85b2c9225c349fd824ed3d2629783e9af7f0989c597579ea1c469164bac42af51688189c5562630b2635164a8d0b85)
(k 7 12 0x1ae44d8d3b071518c59af4958cac649339d92393cf42c4af906a3b395f0cb64d5e7a546433127a27b2313b95b2ef2644a4d645a7062a6b37906d4fd9c266b1bccdcac9622f30968cf4d61569f0b1346d72b2473d6b858adc58c24a490b51216acb2c124609feb3238f90927c93a137926e545270d124c267a6b16db582ada25ddfcb6dae7a1836b95b5f0a95))))
(br 66
(k 8 12 0x52952c32dc4593a12d275553132d4719058acd3a8d06ba746b9ec5292a835b85ae7a6b2c4a525566223552a64c6d6938989acab9ec556b24b2630bb1a0c12e6605fa8d8d061a24b1a259e6249d0631b28b59ac2625f2b90e4b2e81668a874ed972b51b4c438890f56e0d349d166f2c69395c111c1de418d46564c6161ac359ff4e5d28a989454c51928a98b4d0e9db2d46c90874bc58d8c83aa858ed6aa9ac1b459b3cc498b2c46722c39585750ea527a28caa32cd6611124665e9ec4521051a94e24f46331648b112c48cc258da42c93d46d1452aca4f6460ae6b1bd13332329f91997c85aeab)
(br 136
(k 7 10 0x49b696dd2cf458a329886894b6d9ed14c48d3c881fe6f2f2c458a8f0290d54166a25b92b2569dcf4989374c6da27e7b955284ac653127b2311a0d76764a7e8a9d262257959e875195314f68a28d2117e90a25511073daa88d1ae2fc7ea513d258ea1d6aa28f551565f8bfb5cc46b8ab20cbf3d5290f1aa9)
(k 8 15 0x23e58850cf465a2821e7a8311fb6a7a7f529b46987e47d314f4ca17e6f2c44f9065907e0b331b5a7e750bf379622c51a65a282d68351b4c41afd4a9d0a33a951262c0aa3651425882cea298e8c8d9bcb11f8b3454e80ea6198afca1548651929d0d34a9843a9462cad32353ab1248b11629d23ea900ea3f31549d42353a4f465a88368b36b095e2ed73d98d14e389090c642ccc4fa1626d24298a3ea9aa851d9d211248ca628faa426397b3a742cf79958b1486320845998d144c521124da51d1f54d54ca11998dac8c9216466347181959218c96b0845998d141633b0ff31369312638d242646631f54d54ea1ae3449fac820d5f95de4a89a31907f27f2b491f89f2ca752b4d)))))
(br 144
(k 8 12 0x16b247270ca24f879496d49e7ed7bf8699b469a776b4fe8f652d61a76b9d9430d34fd42d7252595619fd1cd49619fb26461c4992af3f085648c5e868f6b8cd1434d56326162f74354cc92b711458a8d6c5458b2588cb238734cad953512fdac155a659d6fccd3427f0b1d4a92a90b61988d30bfb58d3c5a2c34d0e61b2c66511cadec67d3f459a65bc6988b122d3cfdad962156110ab0d5ccc885b0e7511bd97c2a357428612642a2ab1c8833246285ce95188df68b55)
(k 8 12 0x2b33f49c55842cc6aa938aacc67e594a514b274fd3b5d0add566212a52d64529558ccec3254a2d68510aa9aacc66625648e164f5113b51e321a31919250e3387bd94750c6888b94dfe46192d1246528c998833e6bbfdacb5a87558cd442459614935b4455c46fe276ab6ba562d7434c6aad399842a34b11776749150e846b84f9434735d6227c8507154a844f8ab42ac7421aee59acaab0ea3190bf56e8e635478c855d3291153bbaf685aacc67f45))))))))
(br 107
(br 106
(br 95
(br 72
(br 143
(k 6 9 0x3d8ef51143ae877b18ad21a2da54519dea30929a5b871a197326f9f5eea3150959da865acb1aad2b5b97b85ce40deaba18bdd561721)
(k 8 14 0x20260cec4ee72909a4528cfa9692296227724288af4b689d8a61da1c5d95cfe0bd2bc551a67d6b8588b17b510ab2f8ae8d04594c5b4389d96c88aecae7f0bddc8a8a2d7e6e525452934d808a4c9e1a10d52c449c9279eaf48598721a81615235064f49c68c1286858a4949a6d8d6f39484b1c5457c9580882a56924e5239ed14809154f69221b491c49e885c369288c06be56cc99774991c9f720af152727f0959e856c5693432fa82c2eee592a258d3d0809124a9eebe91c9e720715da745da94ee2549190d5b88d8a886e8e4ea58885ad16ad1161883c9c6d2ab093cc5124aa757a0a64f1153c96c27a7f5e9827b2aa2173914128c9e922023fce40ef7228c9ebe8b509bc4dd3182923868a33ba2309))
(br 78
(k 7 14 0x93a4640672690ef3b1832d2f48485ea0b0b2de721dc95b065a22c49583652c323101859495bce6d210e0fd071f2f6f66d2321bd82312c1262890b6a2a8980859608378dc5be24e3494ecee2627115138a326156d98a257a21c8b11e3750d14204bd10ca192c5ea0e165ec5bd8c93c2c30ec621ef73b358a11024d17a510d25eb0c871421aeda25b6b5eb1e6f459fc508b596b959ad6ea3)
(br 96
(k 6 10 0x848de8b1fca2a42990c24b547a28a1a16bdced452d8b70ef2721b390b7aa99f92a1b2d36886e7c2d8ef5d08aa364a4e61a813fa9428a5b1fcf628eaed1516a1)
(br 60
(k 7 12 0x4444a89dce456da54a5b22a969b44a933210bd4e55656830d2aab2b4aaa844a97a569437b2d8ad3693923327426428b0b616d864c97b1c41361234a0484c855a10e1a496a425537a2c106ba7b5083711f4457647e17550aedeeab3b06e2c630c2d98ef777125bdc7e77150adc690bcfcb54a7f27617635e051a8c855235561325091d191427f04ac447e8d3d83ba248aa5aa51563da543da856ea3)
(k 8 14 0x2831f4082da04968b6ad4a91f4c9fc4455656a2c0d2254a85543740a2295448ad255924ca8c2254a2b490a85160e289080a2263202869dd1223e8d40a9445a84fe4348695a890eec916ea151851a3e990a38f898a265aad849545093b0aaa13f844b249ba02a151896a1a958484c93f1fc4ca2d433d4b40a19bd32a145af642610631ad5a528a54852d5d92d2f4908e25eab5161199fcec909432de131f0c944cb5466d)))))
(br 130
(br 94
(k 8 12 0x9cd4c3fd0d19090a86870b0f6117450febb1193688ca268aab25dac5d94325943465565ec9bd6d4307bad87b59939265767f466fa1174526e35855459fc2253abb2a28caaed66f11a2426f2327b599190968d4fd1c23c6f55847aac44a7c9d012693b755a46a2177394b41e577430834e9762756656cbdced3f513f827491a8aac2a3ada483ea44a19ec542eea32d4684ed143cc86332309198dad9fe5a123394b4185232198885095429312553a890c21ed3aa10c09ecb2b1eabbd8b65da468a25a4f93a6d0953450a4c4952853b4507b9b9fc5262a2746f9ca46c6b7)
(br 91
(k 8 11 0x2544da449189b648f25145da44de9d26e989374852a0f35f4e83270648d142876b9ba630919b18708e8b6b9bc56928521243404da29bd3b314487f28a84a55a213d155b5932d0b6968ad8a921988a38919fc8c4855a68891e7e93438482266e28e63091a24de93150d151cb6c71f1460aaa3292918a89d032a15472d107219884de2a1de72910ee4195f4dc833d88755a8ec618426cce9fa44b1a426067e52426cc53d96a140ee9baf9814e491a4a768aa1)
(k 8 14 0x5ac9f4b5090798aa848aa12a32861ee5a4ca1425a7f11f1a32d3f9e49d4d88aa5b5f26d462444889da3e9112a8531d0c4047150c41ded0a194a4da5229b04f4ea431925a508d793d154e97b2250a6dc9d9941a6776948c2d56c912150848a4279122a1568ab09163557511424ec64569fe460f247cda7f26250a749694235e4f4553a1951542823cc74313e9b08fa1a770b48aad92c31439187b27441a02919889508937a740f38317d5ad36919c848cc6128a9a4988ab2764685a48c3987a396c2c90aab0f6544fe50c9ea9315c384ec667f239d89fa8298c2456c544955b218f895242ad09d98a2454492db4f22468d4ab465abb)))
(br 100
(br 81
(k 7 11 0x2753657cfe870fe10250c55094695c26d42107112b53e14214311c184b60cb75b10947f072b0ee258832b448a54d613d4ac449ea85176b2baa49b84c50b9399821c438cf362590eb62541a47941a243c82c91cee9d1ad3621c1d8b6772be9b9ae56b70762f88e47806331969b41a51250a763220c434d695285521a48504b96a244285934a0c13a69508652746d44a1d6eab)
(br 144
(k 7 10 0x42c4567a80a6c20e7a4b448863a2cf52a0d73b2853e0959e974466829699560d319e93536a90fe4593e0aa4ecf27f21219662a94dab44a883508214ba434d92d28616b71420864f0ca954293d285411319e99552254a11b42090a509f522ab)
(br 151
(k 8 11 0x10cd628516a905d3790e15f21a1c4e9bd4a2755a20c9ca8a99a1c328d64cc9a9f54a6c143638589bcb53328b2b1070b3599b12daddcdab085a289d48d8cb988927d2751737334dadcb6a2a14a34cb496c44428ad349b43890a1ad525bb48a92744a89693c6b44a168a09e8a9a41ba842230dadaa41bd12605454fa16664346b10d449435d10d888a19e86b11250d776e3111523f39cf8aed6e666509e1f4a1ae899ced1135da522ab)
(br 158
(k 8 12 0x9a6f2aa870433187f378431fd0ea504b6dad13f83fa66871426f4eab4194952b4c62772d4cd0ea911115b2d54a7c4383fa755a49c41c2c4293a9b13a1dd82459fc514b63f8459fd22950c620e164d91f4452715a3edb53b3f9e54a0ae9753665262ad0999350ea1067cae5b459394cd6d51506386635550e4ed114b4fe9554b0c42cfe1f4914d85b2167f13a91b690b2737b25a80cce62247332b7111424ae464ad934fcb68ab7032ce5522db2d12d3c90a1a4a55496ed20fa26d4a98a741972a52a62a9998a92744aa168a0a8a56666b0c413a694aa7650da42547a3e99522ab)
(k 7 11 0x1392565142a5566d1fec64ed2b2dcb45b85096d86277492bf5b05bada0d362445b9369d14238aa557332724e69a2669cc461a5242136d9bc468a1076d2daa0c3427d39b4cae5a2ab3903196f499ca222939d0ab9193f6996cad01054c44c196c36ea95)))))
(br 85
(br 91
(k 8 13 0x6b212ad0a92467284a8a5261b231335165656cb42851a276322a62a773cde7c449a250dae5aa315a0f24ece66e274a2933349ae5a12a6b1123d93d464e5334649890d99859139b6e348595cb50f6725a5e84a9e4a92d8549a26926e8fa854607991ce52210f33106a320291989410913792a5241bd7cd72305b34885529472d9389108798abaa1a2cf496852cb4a3244624544690a2a46d28edb2d8687917ac694649e66a2d051901a465b1a0d4699a8b2d448b9e2c6aec7371ab51cb6732f1094a81b4d69554898c8c5e985224cc8325a5e90d4321)
(k 8 13 0x7907d4ccae13d2ba442baa52a0f22849121a09a9b96aa50f6724b2123248446756aeccd533d8890d0d6a90d62389d8c8254d65dd073354cf45092212b3d54c8646c310e026ab6866f8f844899ac7cb358a9aea362211f3313a6f267118c84d0714e9bc6187122461a5553112a24488754a965a1ec546d6afa1a6b15a3599c54a3c4191e5ec47d076b0de2a51e95d7cd650c67234618d6a94acf48c95a2861ad533d4ac8646bb0f24848ad049092163e824be5b51121388792a943c794563e5b27050cf4b4a672f9694390c64de22a8d242a915d9389146851667612671f54d041648546a4e0e28554cb427a4f68b335492f2673d96c66222448d046a742a33346a44a93582a6f65b19fbb95b93ccc46a44f33d0aac64f215b9ec9d221c447906a154c8646bd))
(br 80
(br 97
(k 7 11 0x2d9458cccc09e9b998a9214b72d09da094596854d048fcb6ea95232464fa0f234aa6da52939456f64642156e54a54b39558c89b26e851b8a926c969522dcc2852d9768a21d3b4ac305064dd0a515112dd0e16d274ecf29b9984dccc9da4f150772304e975373748cf4106919e93142e5a406324653b0b749e7aa18675b9193313620d177b1458884f50745c4a875b4ee6f21)
(k 8 12 0x4ce7a790fe25a792ba8c0913c9fcf61fc911232f147a1c8516121254c28b08cc9e4257422cde553f9e43da7566bd05b3f95b5ad161fc48e8b434ac8b37945255213d8274ba0f3332765e909bc166f65ee427b28228a5d96819e83334e92d3fa1d36c104ce43233f85166f832ca4b27b234182ea5a435180eceea395867cb6b1cb61616c9ca5a5052dbaa543f92b12d48e8b5b2d8a2cdc3ec8ef73d2464f52dad8ad90d072123e8c89d13c4e91e6e16b98a165aa33d87909ac12440ee5d19c8e4ccde9d033d150a28d3a147b2d15831928a3c93312122b332ea0cad9498596d0a10e37ccd3a2da9889d1dd244285d3ca0d472d28a16e5e908ad89e7b07e8351cdd36b7))
(br 140
(k 8 12 0xa317a10ec14d89ed1577331820debb25e68af4c14e897a67110cab754cb45ea660bd54d1e172115fa28a3aec54936b79682ecbda2a740bda29ad3a990999accaa90bac19e81ae4e1a65b69202302bda4cce5e152bb11f448894eadd468d0d25b451a4e60666a9a893d49c3e92f8687d9eccd82152223512f4ab951474eca3b38411565f810fe3453a2a2710c34d816a2471c6c45536d9689925aa913b4faf64279)
(k 8 13 0x4445b4be5d96ed10c2345121849f0b32ecb689958a3c44c186a5438856aec7168837b44848df554a8b709abc84dadd124fa566e163a3da5330c1b4a66950832556ea386d9caaada56d3b57c5e95b5bdb66e276a986d28ec7913369d8a3ada7e4a294a09376d15b5ba8d3386cbca8a4eb6885549694345e68a9560852c9c09f569fca33cdb45e90b4568cf40ff5184a8a8685994ac19695f13b510fe488d4a2ad62549d3dadc3f84b527ad9fcb61ac586b6359fe66b315a2b49a244792933b25a6b928b6e3496a225b8c6a929251d4ac14aaee7a084ded77550c196c3457e663d8a9618a51ac7b5b857d7b4ad144452a2dda36d0a99fc6f4c44892b6dbdc7c24af65fd315de675b5dcf40a9a2a567a98c850723)))))))
(br 94
(br 150
(br 180
(br 143
(k 7 12 0x4648caa39520a9786cc2c28506bfa4bbd10b4996f95c89f45f94717f49859054bea2a52a28cc7449552959911c455542554fa7512b4aadf122550d4f6a22ca858cd6451e4695823b3fc5b277514138c96a62849cac6c76d)
(br 66
(k 8 12 0x13a52adc3e95aab1a22a3599e98914ad39296323b858c81f556a91512dd5a55a34345a64bea2a523e44255a23466e18268d167a4ec58aac589a2d39291d0e22c4fb5917fa2cf49dc8633652b2ba8516a36b2be3464f7f9e89fe5ca2d7e4b230ad255924f4f220c95309193884ee5f25466224f52527719909052163db4c34e4657622464d337aad6234c6992d2b09320ec70b10534c923f9eda29f127564f2566d62a27988981295270b759147438d65d60b456882ee67630d3438d34ad15830d)
(br 88
(k 7 10 0x24c9d15a8d12392c145b5a207d2fdb67a594718c88d1a6939b9231234690457e47451527d92994284f61a68713a8f234de13f258893d0bfd75a725919d4235b20875d86749b4d8213948c492f85fc946e71087248a2cf4aca8b251bb4d3a95)
(br 55
(k 8 15 0x6d07146b6452a4217ea136868d7c6889f2889538d45b27f11a254e223c8d5d84f541addb49b8b32fe5763232257915fea33b3f9e4295762544392aa55b8931a62d87f3da5566c11051a28709543492c8cb224b231f895608de8a8e90524a65254d2194713454a9d0fa49d5a1f4ad8a84ec360a1830d2b469a0ad10871e61a7152860c345b67286e2cba9825d657230c256a7260cf52b8d088888c36a2d925e09dc5c35234ab068a5242eb49c5a5436cdc4bebe4bda725b184a984a092fa89c43f8da2953a2b705246953cb46da494c5afc95ab73d93ee42fe564161a13e5db4486d44fe4445d86b4fb442b52568a236d088db55913b4586d451a4949507f95afe4e304596a72517f2b6992113a3c8a12cd8275276b1c9633a3)
(k 8 10 0x1050c118271869a2a52ea13a3cb46720f238a949d60a542961a68860d5420d3f150c186a7aa53e81c672a548cba9822b2d19ccf460c352a345b72da34eab59142bf1756898234c38aa6230d060a9b47444eb192b25650568a4248ca533f594858325d190c2b62a4360a1835110521c79869c54a4ac5d68260cf460aa30d4a88a92b490d352a8b3d13d91a4e13f2f416c72524a528d93068b0ddc860c950d1458692b6710d4953a4a9192769bc94f35911938a222551950afc92c174659)))))
(br 63
(br 143
(k 6 9 0x9bccc56491cf41bc7b45afe562b26b06f35acc4f4debb99daca885fdae622dcb5d46b2166218bf45e7cba905389316c9514c73e42cbb90e4edb531874deb28289cb22a121695cc57f63)
(br 66
(k 6 11 0x4f9a67d2b438d9c3268a0d6d3326b213ed327a544184197428a3f69a558223435835a5759cfa62d36885ae46b70872593b85a7d933d48442d3e28b0d2762949db5cc5121675317fa8ceda305)
(br 55
(k 8 12 0x13150ccc919454f4bb99dac48d663d8a15dd6c28566b3827f3f6d0b3b5d167a63c4ead6d90a8eaebe546d79f5fcac47533a89458c96f4cda73b017a4ea620aa55d85f97f9ec8c4a94a4c7265b460d268b5317733b596f27d33131b38d99ea0b45486b617ea53569f06b4f8d359871166615fa5657b90569c5210b6414f6a15f8930a111b59eaa549dc153e58c6b1252dd6c2d857b1a673b59843a94a15de8c16cfa48c3c9833d4a8953044a9c55a2244e6a2950594ab0460898dae463c9c459b453a2242936d149394a9844a95ac1166d12564161a989c54a12a4ce7b6b56c4f495d5cac0ad3358ea28c89569ced3f8d)
(k 8 12 0x90942bf13b52acc5088325905254ee9f0309799ec44c1528548f2a520a511054f83c97e5f2220fe6229529851220a3ca7c9d20aa523329304e20f3391c4868519eb052a1e452aa451304528a2890834fb443a93a15b646db3120b0d529c40d3a89c4c18689c9467a9521e345b92624c5fb655a48d311262fe4f0b4e93d4153e525670c14a9234ad333cd64545b25d68b051193894546542bfd187d0c19ea544a9a260ab442d2612635a556e9d035d66d64f50bafab658c4a8d15467b6b56c9e20b3136a7f1a59))))
(br 89
(k 7 11 0xe27b0e289112590a1c08b192894a4a82589a24910d4c60a0b749c15a234c27da63f235628514258886a3437916d34ab044287113ab73c84aa1434cde254895ba74d60713ca744ec9634d56850714491a6b4f8b734c5f08d21465589c4ef3323256d6e305a721095459314e9451233ca5556117493230d82838a4c9d095388714eaae4e1267913144a756ed9)
(br 50
(k 8 14 0x1a2831fa745faa42cebb4ab0414d41cc53a609050839894221da29d2cec1d19640bf1fcc438a844965ed14e89d2842568eb7609bc608498fcc11261b90e9f24a98c8d3a27c55a3c46a4d52b1175988872eda21643760898c143db453e262595595524b2f5480f69f698fcc1235628523e868429c48c8ab37a0c86a56ce1576b262a8985a2c4498dd4a89374c5a6596339158844aaca2c34aac665e254a5222508856092358d14adcc67b330a95f90b17ea95588d0a555c2c529254eadc2ae17a32c845ab49d23425447afd3a5dc9c528a54eadcde2db530bf98d744f54a82d463e125499314e952bf2463c84f4aa954e92554aad62d91425588b304de3049190ebb0ab47926a958813eb798c145b931a8844a4e16ab28e99a7719429332deb9d4c17793156a9a9db63f21)
(br 37
(k 8 14 0x1c51910638cc438afc1136d98c143055a3e89d16ea568cf44e952277194371a24a7d1c412b450a1c498e1c95e7ca9a5793b386f222435838d09f6891e56d253ea14215a26b08360852b04fa509767a11250a7498a221063f21aa57e07186a745255b5fe1a2d689989a28582d1454b1a8f915494529f4f211ad10b75591aad1924551a7d9e8711e445ab4125dacc4e29d14568c868faa57e27213b0d38d4410d3e5db460ad9131ad8afd6d49ba8ab27719bf898a92ad137c68b7bad545be9a16f69d26ea87ac88a84fe3427cfa569a285b5d64adcc4274a94295b0c1c68d142dfd0e34c7d284bb459eccc1e4fa465121e4464f23895513bbfc6512854f93123e42c94216228c91f27a85929f4aaa9a5d662895481528ba9c7c0e37d98a155a1c5192326f16f9996da9c7d4321)
(br 24
(k 8 14 0x15d5642627155d6c4fcdc888889e6b297a7a8321a0f28fab54a156d18a90d8288332423d52bf92b64928c92dd5a29b5550c845d51198a7a56e4a0fc43964c9cf443a0a8d4f81c53a6f0714ee8c92ab68586d1416250974378b2711a3254e8418fcb15498220c7b2ac4f55657c55d6c879311a4150655d8c469828b4291116288d64085acaae6e2ad073d2b62b7795ad072f9983453b0d4c454c9445505294f2295761ac9eaad3a20b51d19644689eaae4e4c52524bcf5b9bc1a2895590b4195142d171f0bf92ac5b22b45895a930ab42d0a9f1765654560a8643b7)
(br 153
(k 6 9 0x9f9ed65575f159c8a6f6f09f358bcae7375589f20caca8aab9edac90895232af96f459edfc56c835d93e23e89435572f)
(k 8 13 0x22b490b5a776d98a929ed6c224d1b6a7a2ec8b56d4c4c5124c55b55106162852a556156852565d6b6a92d8afad66b1261c444c44b14289eca552ab0d1aa4b2a16b65bc988912938e34469828545883152b7aac8ca4a3895b4191c56d0e56d06b70952c6b7275dd144f89f468ade4d262b78712bd5d7d1e24c4fa341d48621a71c692737a3c568559c61a8fa2c4e97613a5d9bc42d0643d1871262892b460a571a2a685a2e3e15da8b9aac5bcf25496c358d15586b24c1bedeab158559e4a92deac3589ea4a4355856ee6792a4b7931494f454c371a2db5342e3e8b2492511a47b4446a4aad0ab4e9769558b642329fdcc566336f9d8c9a4c4f486c99a6ab27eb7aeea61569baa49ea635113dc9c2eb721))))))))
(br 138
(br 105
(br 80
(k 7 10 0x9e945a485fd2746590b9dfc2aed6aa1779f5ce920aea4e765585e6e0f2871569520c2ae665928a5291148ca50db452a85e7b771499583faee869b8c0a55494dc5eeee48e8b3d256256aa9be7caa4cc38917434dee652441cf4484bfbdcdebb61)
(k 8 14 0x10d0859e8e2a0a4295088a949fbf9772a33b9b885143cfa94c08e22bb3b8889da7e427d9294924a7d2b2712f6b4d4541868acc9456666b4d24918abbd92b05b35aae6616eb3294fe610c2524e22ac309fef60e27d0e22d986d3510d24f6e682d04a1a4a5851d9ec852a79046a765b22cde2468d4f4f60799ec340fe79499f45d8611fc5de7caab9a554a10f0d09e8fc551ba660fc9e954fe954eb04208c21a4a50db8d2ce5052bacccca8a2345a4899dcc5593a6b86a2413320a7f3e9e4828771f7024ee66414fe21d05a2a153e04f93d0b2f0aab9a1ca4891a167b055289ba4b2f0c9a2a3a599073d4e81ec933fa94859061247f3da7c9993d4173a0fa79b4aad2ad1))
(br 130
(k 8 14 0x12a688b5a3b69a4cecbd8a4cfec6b71992d7633f949122d1234ad963526767fa88676aa236c37b2c35b16b1a37b3d88d55d8d6f37187918586475b24615b7b27eff3ba892315a2bea4ab523514693f13aa4d7cc1abf5902eec2bdc8e8b5b5ba173d1373c89f0ee4df2b215088505650b7f90a24486b62366e79244ba94133b21378459fe6ea117622c852d8909e4925ec528faafa3b872bf633f8b72be7f48a56aa122491f4bb961544b0e1e475b1454e70e5867e476a2959e859ceca8e449ead22eefe9527a58c9fb4a475b0b39d95737688a8cec113879dc7c5450a10a46ddd561427f5641a249b5b37455d8a1345519dc8ca28b1b6458ed7455594517f2ae8b639dcde9343)
(br 95
(br 78
(k 6 9 0x8950444984929c4149c09fcaa2c33d19f9c855b0d268aa1192a08c95049a1c4b19164d5088b30d2a276a0a867a928859661a91)
(br 69
(k 6 8 0x1747b02a9e4f66f286089c39beb6930952aa161e49146989137c4c94e2ab23a15537a452650490c759257c48471249e4a091f2691fa8a46b2ad2c2516929087f11b43143bbc2eaaa1)
(k 8 12 0x24e5ba4c254aa8eaac4391ead08615ac90498eec6a12a84ecb61c4f6952b43e8aaa10c23884ab0cadb4941061b1cdc6195b51bd9632bf0b0f661caf3ea53c9fc1ec9eaac9e88386d446203155d0d0b286136f73b0a59ea1b2714356f6e1ecad96f073f062598592efab2d8ad434a08debb96f264342b6a1ddf6eab2aa234c8cf6eeadbdd44c283d975394a941568b3284adaa8ab282ad86d8caa2ad0d4f49fa4224eab0bedc276abc3da493acc2253931b3d434b256d2b256adc9c93cecde4949d9fd0bbb96c2355a508ad14a1564956964bea867a5f44117716aba5a4a5be9c64a4aca0a735f1573f86dec5088d56955284950d655ab692156ad8694115a55a3f9192d8cf291)))
(br 100
(k 7 11 0x24c4288d3f8895053a6b04ba1a1658d0642c46a16912169d1519b89bccd2342cb1caebe7f35921224a11c5169f32259e9219c8b21495091929a279a192524b2f292389e4a18aa95938afc9ca2cf40f35b9e8c45153a4850b9d083978f21c4d63652b6985850a748f89d0c56937a44448acc8c894aa156eab)
(br 145
(k 8 13 0x5d957430a0da692bdaa33b04eed343a4c9c2beb7558aaadd420d69f099aaa91339254eaac4cd5abb468bb2dc4896938aac60a92b9986a102dacd828d4a8126867126650d427f0bb52961508868c499acc92da556b721a1052a57cfa50ca1d7ca1a7e93d249299a34f3592b628256cf2ab0deb0a84aa10b5b2ecbd92a154871e6be5864ea13f9491777f0f2584a35b0ab2896150d14444f22b52223e7d418a1c7d43595b860d548f0c156aec266ad1f5226b1b2284fe2b4b70fe37acd8295099d652a654911612a293d272a246b24914148ccd5a1562b32a4942da56b35f222b0cccfa7946cf4a885da8555a1943142beadc1437dadc9e7b21)
(k 8 12 0x12f2bf3349c16eee4cec21673b13e8b3369daecdf430bb4ee871f07f1bcb63d93d4bebe04b16d273b22e873708d338a12544a96caa364a1ab7211862a9b295090955428745892d14a492b334e85ce4f3b2a35b06f5dd0e4ad0c4f6b6312222dd2ab32b690925359432674908d33c950e15a712dd2b6948846a54869c49792f9e837ab44fd86875b127111b1ccece9e8d928733acd248598648459ad291568b76cc94f2484532d213f699789390d0c27c44523519e91197a342250a4e8909e63a2bf2fb1ade6eab))))))
(br 144
(br 146
(k 8 14 0xdd26d30bf20d8b54a2c255a6bb047b68931f4514c94592665bd833ded6e9397907d2b8db6569aac5f80533fa4e3ebf5689ba146f4f98734f160f30534d76574566f64fde45de7227f535dc19ed359bdc7d574305dd1633d5686152554d5a3d56c9162698b155a4c3c83099eaab7a99651624d2339fa3c2c5fda6574a92bad32daa2959bad041638738953576160b6b169c1451ca3d94db1926824ebad3054ddc2baeb1f55d043598719159bf8ab0933c91f87a1c14ce34c558b169e044f8d36dc1275dd0decae2443ea4cda799bcec0f2b72a66e0da26a6f7b045dec6d9bd957e1164708b5688522c4591d577b0f245a7d921c422cab38dec568589c4a9ab6ea2af0f0b1373c8acded6533ade0b5b)
(br 158
(k 8 13 0x535550b2c8d3bbfd148c93914dbfa736d1a71d328b7127bfc8d194288fe451915341a6f9526e50eb7a91571daa9531a72315d91ded3b09fdee46831928cdb40ab938c92de1c33aa37b91d6c55ab69dcde8a7d0f2919924290b2dc5493132afeca17e91474665a12fb9dbacc6aaad06de8291db49a47c91e7d0626f392b65857f91883a39d6ca21683085955064dc4dd5b2aa0f527d00b93537156832aa445d6b731aa8bdc8c5955320e476d199bd97b1992add4c191d6c4fcf6ada7737a2a841828f1573f918a1afcad8bba185dd0d5ba8c8cfe50424592a2d56162db2308555ab73f03073ac7dee8b551655b450d1646bb5b845dec489758e98fa2d545158248aec30f555945b49ce56c3a52a955c69332db67ba9e5a695)
(k 8 13 0x69aad2b554dc54eab3107142ea65fe6e564d28891c6ea5d4713cd46860f3432764ed539b858aa22ef3f53a1ab6c215b5bcdcb682fa256e096a9a24fe1624d4dd421e491154b0b3b45145cea3a854ad0eaa2acb106d4c8d32ab0bba934266a21570b26d6c2a35b4f956830794f96f372f2287955b8c3d6c8385a84134fe3367fa9ab4a3aa65b616216b613b378addd6475142eee214772a29cd4f225f579544216a391045a642af1e61e7775a8db41e4c2a98aca7775d5d6e86719885eea33f4dc9fdfd0b03cdb6c254545151d5aef6dbfcec2ac5455671bf93b9bd0e3305)))
(br 156
(br 130
(br 72
(k 8 11 0x4c583a8852b0cab85931698bb1768714ac32769f3f89dd9498d449dabe2ecc3cee867f1919ea1a98b4c2f7717ba885d13f233f9312474969869a96164f5313162496bb3d277243458d59c0c9451692516cec0cc7464f409a71c8a6f31c6964276ca4ed0d132b3cc6a24dc9d96c5dd0c1eed648d3e20d775f3f827b9fafc8cbdac76b356a28b6ab106bb5b8a4a7b2311259ce331153c29634ef9f25699bc4952649413692892bea4a55a6b1)
(k 7 12 0x9295138a2c5289f38a8226471a89fc5886354a61504b12165d92517530a942564aab69decb642cbb3693d5049b937c3e3424b5fa9a8650cafa8723d58a4d7ed685e7c48efe4f64a091d7d3e5b9ec4fa2e6f7b3f9e4b090d163253892514298adc92c2cda4c57f16f370b1dad6e2c5a685d268a14543525b09c5b24dc91aa67b2460df431273745850cdca9a6e6f3ddad0b2929888f92cecfe9d))
(br 146
(k 8 12 0xbb1522a6462dc2468271604b1ba8a91531f0fa3c9b22cd6948d96b254c2c27d54c8e7aab0716c838aac6c9f6b21a24912247ec27d9eb24b4969b29454eb0209128ed1c0a743ed944eacb61ac860849689bc28a95a4d867a0f29313a0fa932dda4548654ed144aa4562d30a9364fa13a950f2a50529e53a6c9246c9f4e22746113a249c6821928b2ef819887f42c55a761728e2ac8b568fa594e26f1862ac8b54c7d221224e94465169329e562bf)
(br 158
(br 74
(k 7 10 0x17d15f5597f5dc8c4e9555a5222449d514609222b64c2c998515432332582143330dca89253a2da790de8fa84bd977472b522b70b7c48bb1824e8bb2aa86461661542a9e4f72b42c2d66faf86f30d3728891aaa2d7e15a8b0d6b70d69f649fc689492d2bab44f20df49488b1095cdc7f9d31aa29334ad6b9bd27125a42f6374ed154930ec5d968e4cc0de795586f1ad235f1561595b8de79999278596ee6d3)
(k 8 12 0x9fc7c91b3f7f0d3b5cdd312aa648175a634e476d247490d3b5cdd423449bd541a723b6869dae6e5b537888d3257234de92a12ad141b4fa98991111a2911304fa83bf9234c450d234454345b68b6a84508d29421ff537b3ed545ec5ff4288dad43459b9943074aae8da34cab99885afcad34443ccc584d1aa95d699f434cab998aaaa42bad3509e469b04fa83bf868abec90fa0f77b4fc8c2ba793eb4eda284c91424fc8cd29a21223f984999e542d3a4869d4d33145919161427955dec5b9a63d9176b1a615b8d1615095b6d3c87f5fcae6ea5))
(k 8 13 0x4c51743143afb2426773688529e662d32862c6f62caa29b468e96d737266ac8b1db65e256a915f20e5f0b28a122892752ab7071244548b74ad9c5b9532f998b1cbe16ab648958bb14a55ccd2bb3a1c0a4da5334e90bc6dcd4a2d29da2cbc2ad225a5414e85a53ac1c48914cc35a675f0919996ee69569809b9148954a08d9274cb45222554c593213a8926db4b48f349308b3a0c44b24274b2449e522a5222274c25dcbbd2437a3ea4e443c8a2a09a65948a557f0d))))
(br 153
(k 8 14 0xf2d92744f89d55b24595824dc5bb05a298b4c0c582574a8ab3655153b191565243588d5d88555d164612351305a60a55db4c2d291a888516e8a6caac446a20b7b4aad9214555deda695b385b9454653e6b2aa69aec6c94116e8aab97c345446cb45315b8a921a8d12ac91525454586c653e03cd86f6bf97f43c8c91acc3f9522a542c3ad8a11a69f1279184a9bc5fc769f69ace764dc5bb242a4d659825acd3ed39597530457d07190b7b592aa4807e8355487afdec43ddeb649c6088d8696b20e3345bfc8caeafe077a2dfed621a874a99f0b4d161b8ba4b4d760fa26355508b2a853b5d14a4a8651f5520b31d8bd9ad068510e3ca9486a55235110e4192220d0a21cada3c5ee22910fa34cb74aa14b655523293199dd14145bfa0e46688a526e85568918f28d4ab65573d)
(br 147
(k 8 12 0x15a526bf2b0c1b2824e76a4ac68b19091d454a30ad9428ab27e2a769a2b4ca28489834918264d16eb234a8b4aac2930bb4a8ad34665e5845482ca5523512a248e6217c85a4683548a49652345145156c4a56be91b657f0d0a2ab30d4a95b4365e34b615f80c1a28fea70d09358d95a610ba2c3565156c913a34a4eb655d1c8b0decb4d94dabfaf8a2a5edc9bc6c9592fef6b2d86821622f78359553692f6606875d0a95889d14760e76b1bdd16332523227695ae74756c8e156586d2c950492925125acd167719bd931584b10ab6cac3412ba2a448b06d25a68ad30d3a28c150525a1c66ca17f525a6a3da4699515fd7d2b3135b86828a6350b87338bba8d6c3045098215da963752da61eb74317619ca2b4451c24d6d76c18696513bd88b130743458cdfe473d)
(br 162
(k 8 13 0x216875516ba1d24ac97f192c227cab2a3b511b81ba854923235f8b6e2caad4e5f0d049afc4f817cb73b49b4d622ac8d13ed311a245a7812eeb0afc5a5476995523646b1ba98b4ee5f2512533b6b0b70aed2632d3b59590b3a12cb61bddfcce858c95561ac2935d3d855e3d4935b4ed78b9196b1a65fdecb692a48cd192aac9292abba1937adcf44c8ab2651a1c5164dc6993d2dd425d5d427cb4aac4f85eee2929f26286dd4b27104f9ec41aecb21f56299488b7044d26a2588891a695b09249887b5b97f8c9743b906328651661a4c5129904d0aba1a5692049b0c8e1a2ff234de32292a1dac5899da9d6e62714e893038dfe775116ed1a932f119b0863ea3614f5434a9194ec5867b7b1619edaefe1760932fb4eff6ba4c8c1b4b5a7ac0adeb731165b0ac6a181eec6b7b584b2353dadcdd0b05)
(br 108
(k 7 10 0x3245f891dd52f55c940d12c5576992c145b4434a71d82d440acd46470dba8a8c348e96d5461b491a2266a22da55b0cf60a8d0fa48c5fd961a25ec911648d56bf92aa424685ba8bfb2855cbc55ab6bf929255b51d21a0f36d6892408541b464a86e04214d63d9f60ab7)
(k 8 12 0xa93044956213b92a3a5bba91d098dd5559eaa6a37b24a0b1919a6bdc96ea4649ec1411a712b454ce25685f6e19c8c937072513d82e36ba14aaacc4b2aea2476bc6923bdc3450dab5d85264698eded64667656c49cec568d6bb27a21633830f691ab648cd39d82ba0d7699c693d5549be0c5b5319ea4699bdc16a2910b5c8c4adb5598693d27ca1a771f2ea646d72382848d6248c9423b3d828266330548d453a2c45f10d52962570b138b0c236468c83c9625769aec574835d879254f6b76085667a17c835f96d56e5f0d0ab214326b69dd865e09b1f2ef4126f615f82acfb2358c955369)))))))))
(br 100
(br 130
(br 86
(k 8 12 0x9517d0b1c4a31264d91d51818a4d171f1463fcb42429322a7123e8aa5a90c2d1611f45c5445a17090a13462a5243fb6cb4fe6d22a0d18a9fc2729b5196e76068cf6da7f0fcb1934928d18a9230feda5b96885adc9b2868b13658a8e3e7908f927614d8498d6204a155adcda5188aa049686d849499ca84fe9d0989949b8c523262a1036cf51dbdc7e1250c8fd55251365b93c4c6a2659084f5251fe665a3235111d9da6e4ec84a3a9523b378fd54337515182964743b4d24ac89b8e9422a2a523e47ea30968cf62a85)
(br 82
(k 7 10 0x6f49b4c2f9465b0c609131ce4de24c634fc2c4ea6c126319fc5462b439d9150932aa440db3949a7616bf0fe1fc24cb7439d842dec4b6b67f4584e896a850b4522a5b551969fd36277391259dcb616c3063a19366987113d509510898ed0e02858a838d444591286c2ca89a216662d3968aaa77430b7a2c37a46a6276770b0914ab4e72ab)
(br 78
(k 8 11 0x2161742ee251646546bf09369849b4cd609135a7c255255267293858536137b4e536b10a2cfd261842246ea30ca4a8ee49cfc24e8a5fb18a35ec968899faf75b09c9dd2210a6b15b239dd47634d92f51c6ca5b751614aab66d0d39ca2b4985adc27d6b51aa22168a2734325b53037cbf5a4d1312494920d0a4c673810673686710649159e616093214b24899cbd97bad92536123431641ad46810489f5262726f509b56e147490dea4a143e86f1012497d2a9309558cb5a6ab)
(br 74
(k 8 12 0x4e45d4583fa4d46bf10a488935186d4b4d62444bd069f8585d23e912f69e94642d5b2d89697496d6d06854dadc12d69cecb62dd3b35869cb61624a49549b4d344e4824e6933d48ac46c9161ad4626cd348c80a250a42490a8aa886de29944da17151259693d9d92da4b4cb20ce42a6c86c2c4753d9db4eee27b0b126d31155b9a6851399e90d272a8cf4ca23f4d4340f5152f93936cf6d29105f5253b69a8f22242a28a49c56136db4214a34f9134d28a5143c91f365222bc586ca3e632b884cfd454e4db3d13b47cda4850ab69395253b6982f8aea38ac7686ab)
(k 7 11 0x25a519214d90b2929b488674fd2d0b1975070b09f3e8612243290cba9b50adc389193e890a5a4d0914f9f4405218c92d3888a89e6f5b9b542202d91018e8fb4511d9b91d4188e93c4ee3a6580c8447692534544ca9e4a3a1c76031533aa2a632d44aac448fa4f5256c86b292ab0aac76333ba288caea6d0b72033f36d351d9093126f3d848a307d9ee642269292b4e5ab1)))))
(br 134
(br 74
(k 8 14 0x48c9c93d4e6f66d09ec9e1634d3645893a2b01304da42c93d6cb76924e9c8b284a8c4e8c1d7cbbb2369489271232324f338a8bf10b9c86f2669b8aadc26d2752b04ee0d393b04206da274c169ce45a64e56e471549d2415549553699f89fd049fa7b558489d217411122eec19ed567226c9f95548ed6b78ac7ca6854dd5823064e56d232c626d8333a28a52ee914f6731112b312ab938a29539caae165144cd45b094538c44517070113fbba45524f53f18955c9e4640422d52bf27cb593ea309e93a6fc494512339858871168f54aaebed91b24bd75368d9293153c892a6c496d2a2c2c54b4c33a72ac8792a65e71a094124f2b06f26c7e46db62228a9b11626cb693ab43f8e0cf482388a28e53dbcaa495915b3969978d3137279ea95832d)
(br 82
(k 8 13 0xaecf4ae8bf60cfc5065f1513626ea60ae8315536afe17390ab6985fce61628c0b2bf85ab76948e4e1a7694cc2fed327125b485fc2ebf3910b49e7a2b5471534849927b1afc4da4ec13bd2422cab9c87149536575154e6da51c556c72f85c7c106d35485167a9b608c117f459384cf1a611a63ca245cda6afcf6731115f2236d958c18596d257395fc41a92bf0831c5564da8ece17e9d16926a62a9125a096b4966279ac885a235b24f7f9e8b18fc2b6a3ce96d0fed37323e305375d0c193ab65f2d)
(k 8 12 0x25a4991695a8c8a9222666b3c82fcd61c5132b5188a9e44549a9128d36b705f92d3e9d447e1265aa8849f465a2896c7e4aa913f6ca5a4c4d13042cd24698c196a4c404ca0b3753065a0cb3d292bf919492da609228317532c06bed9a28ab156a32462dcee2ac591468934d24609a32d1361036d5256f1f8a8a3097a6d224d27f1f28a97a729fa461f48f15647c9c1de5f3fafb6428eea2836d1a34597931346b32d92a746c9319688fa5a5f526aa0cab4541969b35b1599c8adcb51fa09c41839534941acd262a27434c548ac7c97ab24accfd64fe57d2751cb456c659888b60b664aad)))
(br 138
(br 86
(br 164
(k 8 12 0x28c3cdb42358d3c8694cd83592d21e5471d0cfd45462a27f1513f9471f1022049f519a4f218657d374d9fd821827f1a260ccc6897559ea2a34296d50445b05b22d060cf56323b693f8a09a2509fc9b5184f72a690f226d835999a744ccc111ad9ac860a3452da52a169a8a14b4a669d08b50b641a4fe4cd36c19e831b646d0aa60896c2c283272a9825bc9ac657d4323d55459fd7e5b59113a9f137390e2d90694e99f2ad4547b5)
(br 143
(k 7 11 0x22d3b1c497959544306b2a8ed67a1161bc60a725b4ddfc2a89b6086097523bc87f68ed6aa950426f75d5467a2d34354436c251daacdc2b38b9d96e564572d291e2e8725057ac91d23a71a88b89b54213744d0e436d)
(k 8 14 0x9d215373d13645cdc62d2a28c8edfeaa22ca3b6848516425476d9b845d0c45a344e90a9b2430b9ea4caa951b49514754d08ea56f7552f65a4de5a5376da185b10b7b28cbb8d1b4db430468dd46d2d89d518bae452399d6c3c93a5545d2b32360a567a30f5d0c11837b3f84e9833d1693cc84578b07f318349e4c12082d9e4909233fb0491a142b75928aed0c909b451921bdc766f3b29a1a3b5aa8acd56b606f1fce6da2be346daa8d9c3446db489b51cbe6e2c79f139ac959a092f68da44e492a09a2a39295b54448f2a48d251719dd6d4b2707e50db46094127499b05362850b5902ed7da2a0c267b2d26e50c51cdd42909594840ea412971abbd064a2943f89a5b66f9107f4a8b73c86550d043c91d30f093fb04b6c867ad9)))
(br 82
(k 8 14 0x3fa549e92d3884ccbb3d5093328a5506f2be8799dce021fc55267734aa6c9c8a34e851b463a54442947552d6b3d273e2026f0e2870e2a306d4453d4392a1b49d518a428c8ed54ca55b9842c9c96c2db21468910ea1aeaac2169da349d2771d2162aaa4d7e579f2a893ced0b146abb990b11250d5488860a4d422f691dd47192ceebabf0306670106347d22117271fc1fe769b8084dccd425d9e8a10fec11831d060c965a8edd4244fe0f2609fe6618248a3c4f8fc1fd8222d225d31cf52a05d2f73b2d895859fd7ec3)
(br 78
(k 7 10 0x28a256920912ea6c21d36c39eb044fc8f40428e564593985d2542bf0c10da99a8460c965a142954963e14661a162be774da841e6b25f92b26d468907685828d023f359374da5692b71a299849112b78f8272a3a4a244964e2467a17d469534819d2b4317e688c492c8c68ce5265e44ad24810b9ccc44a8e9226e77014285509599946851014f6f62fc8728d134d2da9e8452ef4da4ce542ab)
(k 8 11 0x2e62a90b61b042727f4985d4580b689ad85b9da4d46bf0c34294626e2928547e66a33583f85635a7c3f96b35a8e564b6161468d0e2a0c7c16d0a072551e54648d24083b4ccd0a51cb536b704fda6b25a5222141acce26cf2910aca145a1e4858483cda465488f67a674aca9abeda4445b24273a215390eb23b4894ce923b49665a2ab091a36d20288cf4889d44e555b68bca7ca2ce67b7d27a938915b89f225a74d368a1a2c194aa1e4550746d34926a327e8f84090d3e44a163aab))))
(br 142
(k 8 13 0x4cdb301044cc65a1b337055addb30199e144fe9a546765451225a3d4f88fa933d9c84ed4969ce468cb70a4ed2dbaa549589ea54bdc04bda9259e03194de7652442913199689b844dd4cb016cd149d95317527ed33b9f8a4d4d3b9cc944f6fe26f33484526572dc28a6a3f09183a4a765a63f3912bb3cb44f61290a724ae5b8512d95dd52a4cc69c5893fac97f4de7b7b8fc245fd6da1c844df321e455b68518bf6b5d6572daa8c1286d91492935305bc1a7b3bb4c9c22db257e8660e773992ab44a946618c309569b06861a662e4f4947c98cb447ef6a2d0c3293196ccd3628a9b2032729296b4c938ca69cccb694969d0d562d2495b3272ce145a4e2eb208d58db6eb2d958c14dc546022da69c967e24a9d24a60e4451e7a5764b7b9385b52734f07259cda41637b1a73360d542d36dba96d9b97598cb676a5)
(br 146
(br 86
(k 8 11 0xa313d8f8a99dda422ce2505315496ed91820a923af7699d8c882ae7b8bbdda45ed575f6cc9c3494a9585b182bf182b12eaa4a76764f44f4fec127aa92929d8f93f09c57edb3109531916c113ab111f20d05b33917b4d8577537ba19a15061615d416c8c883ce2d75bd9d5372f6566ea56483419dc849dab64845a64ed1cc90b49c56f264bec62c70b16326c9f1a6f47c2ad5f1393960a6e822c468a823492752dd457d5b93cf4608c12c8d1428a324f6958d665607968cf5210c6275620add4344f242e3e1e5625709d6887113ad14d8791b29d58d7edb2d)
(k 8 11 0x2b75f2bb432bb1f2f64bc235524edd6db3b1371564d54b644d8aec4455b66be50549277530ab26e775b1526c84d2ba8d18e44a28c5d76764f5b37bb4c9c0f2959e93a02d8f27d58d74346eaa4a76761627d37aaecf49d8f89d3233d18295161589f5b3390855891122258aa4c10a98896260b652a1841844dbaa5f8d0c1468bb79145ce84eeb35db4ac4e24bc16c4ee86d2b125669b04574d99796d9ec44fb2d))
(k 8 12 0xa3ac484d04b6a473d256276db3113b4c6a22673d95893cc428c4d98931a4caeea85109343595a67a0d134a133da093d0d9a4d64a0af22eb63566925a4a368e56560ba3497d3cb44b1075b48b14f6ea2c43f946d1ca8fc5887968a36da951591472fb685e6b36b958bedb662545272a25464f5b0c193d24368b16cdb67a66422e16526a32b0da6cdb45b66e276b6a7e7b7f1491b96dac8c5cac368f36d9ece72a2764ae635157c1c4b13cdb70a283270d1ccdb4becc44f6fa4f458db7332bbaa94bfa6e5b931a88369522863fb519f4e66249b6826a352312b3909a4dc51d6d0a2c69a0fe724916228c58a15a25a43fb0d83b59582d9212fa576d13e5a53395d6caf95faca7622c284aaa3b6cdf3355))))))
(br 96
(br 134
(k 8 13 0x12716b9e945266a2d7d2797a6c42a12179a3aea9502690e85288933d4be8ab70995d8a2aeca8909aaadd1a215770b326d24b0a8a2eeee9528a5ed51528b73d829666a9115bd933add14bd885adc9d76839ec8c176835242671d428a4cf68ab746c6424d5221c1fcb4932cd2a4052f1675d8fa8710a5165a2150b49a553a126712668312749a5449a9257c9ca5b5312d16c3f5dccd065cc516a6934acf43d97616bb9abb2d09b11336874d9630a4da6e70b49cbd4ad3111a286cd153a222a94a8a907b29a2a9027f9594585a5428a9385a756e48c8fd8ca2896b4ec76b25a8f81fc4496c7c77a98888ef452232791aec9ca226465a24eafcb64b2b2c693a3e5cd4149857506498dcc6abad396c2d4abf)
(br 138
(br 82
(k 8 13 0x3ea4f3dc891ca490b4ed279e9745452a5b85ee7ab73d857ca2add279ea557612a7b0e256832843ddd61c196ca48d99e96147eaa0c77713d1f9d9fd2abb46c8c5751a5695d8f8950de5b9741065d99a6e7a12bbeabb5908d1fd7615fb59dc8fa556f3d918998fe5b826cbb45afcf66e3468fb6495abf3396a844950e4749da352a23a9325711136aecee7a4f440a54409252773daedec2468d4a8d12567b9f3f92f4f49e93dcf9549b9429793d27691c950f5da288707f4aaec2773d43a6e66d32ba5691f5dca8cee7a2ab5b4ec9ea82aea5b9358c9e846a4d5a15b3b319252b5037b050d0d7685850d7cad15fa4a06579f3f98d2742ab774ecab3d0ca50d7443926ad48850d249ec44959494449ea84ab9f03bc8e4a0ba5950d768abf)
(k 7 10 0x1229990e21c26e5d48a673d4855a42d2aa124624d7e1234696e562467f0b616eb6bf34cf60fd3648d0b246859762ef3e5527a4b48a0ee3d96ca25352d25a84a3f3d2eb0d4210e0f67f4ab4c0ef3d2e90e154c34aa843f89385afd3ab7))
(k 8 12 0x874cd2121610aa4cf64ea51265a495a3e7f52afc4d8ca21e561fc3f916bb2669b52a34968631768710b48a4d7e2dc0b6b1b490b23e44ad89fdec4ad7d760813baecafcb51b232a626e5a4f59f2a8969b49ca4496d168e2229b25e2c5367112d85896a1d3618b2d8dab1499f6bad32b61a67b5da761275d57ca2b724eec3419390b0b1d7e574917685c7c50ebb3b9c93b33e7f15b2b73bae81fc9337c9d5b6928f4596afd4b250b11757b20e3213c459772b5f82984a9dd364392d28b3b3d81b4b4d14de9b02ad14ee2546e7b49ac427b45b584a9dd764b656b76982da56286875dafd5a1ed2b15f50d765844aa932d959279dafc25769a49699d8934ec162499835fd7677253e82ecbc49a1da22d2bb0de9b4b40df474586f4d94726e8612416d0e37d1e76934ab4d4b1d)))
(br 104
(br 88
(k 8 11 0x28c1daca6529416d6e851653292aab1b2518f22b33328d0a8d051d1e5a26c1ec7196a14b48b314537a6e5a9d698a31239c8accac51ad26cdb65aab56c9428caa4a92d55849b4d4a2f68d12646cb417d734982fa4d314ae5ad30379dc51e7693a2c653b1d29a1a7659e8b723a476f628b3d91a35b207146a8c247254a95a1254699446da5466d24a0cab6a8d5a7912514a2950b92ceed21a6a501f7227bb1add4616e698fc8da2a165a2b45682dd352abb06da692d38850a049356a8c9893728b31a6837c7d379e8b734d0b96a161305)
(br 91
(br 86
(k 7 10 0x494428aca16666c8793fcb491826ec72f9b8870ba7996a84468990349e52a3651a6b06d4aa1d7613d9cc94b3a5e4267b1548aac0ceab156ad96d2610b370919bd2415743b1c7e2a24c851232479f48ad3490722f7438a9154f5231f84858d0b691fe5b05)
(br 82
(k 7 11 0xadc141552a2542acf5a647e0b1510e4b60ad91561851aaa834e35a61549692b88b4c96a3f058a81075b3dc144b4f65842ca244341aadb2a310d0f705a290d1a62868b3d8a9731339e97450a1c4ada6a309e1f5461067b4d837906af883a89eeb62d34785c165a852729f9a60a12acf62a4f45593d125c6a34f73f82a1a91)
(k 8 11 0x1760b2833da8c9b14db1c544c69a9ec2420e2a50e8a25e9bc549bc269a4249bc544fe46424a3459e85ad37ada8d4596a8434c4d9449ba463f176ad92e8a992466c91f365225144194258e9a514fad9042a9b499ba3e48c9ecdd43090ba23ed9a690b2d82a349e885a2850e7b1f287232d64d8ff378494726f630644f669a167b9d5343f85a2ac965a10b2ed9f2a902a124606dc89ae5a1948148835cb40d7913d93c4b4d65f51aaca68a129a85b2836d3448c8b3d476922724aeeacf9542d72b519ae5ad327a9b82aec71f096d8d473723b3dc884fe8b5b1f94923b1fa1c162a95)))
(k 8 12 0x466764da848d1053f89693705428a113b3f947053cab412b25cb496c751a051a162b3b69a74514d34ea1a82a64568671499b84748d5b098285463e82a4448c2d97c67359b2ad3c837cb4d924c2365a6c9273d0933664a245338a9e53aab13a488a125ad39e8135452767f69a144f4aa13ba8a866f34d0a48c560a45496a342153e26e2b8be05f42cb6a76b27a4f6a33b3db4d46a504ec661a28a48db2578286ca44246996ca1296c1418cd39192d10946a046986d3651b2382a548c8379231bf6a6b4c65a50a7450ce24b422a792567b239392d25b0912ad946ab556bb)))
(br 95
(br 86
(k 7 11 0x48424e1658cb4868b19689ccc45ae729fcdc388b5a756e1669d58cb50d32d948592106fb69c44eac65a9523e28232d4e165841e6fa6f9393124c4ea4e9fa456e24e9fa4449ed29d11e7915f56d93263634ecb5632502a96417e868b046cde7e91498a15044389a0e3432583cc9cdf5fac8ac88d849e4919185091a7f12659a456f15)
(k 8 11 0x13f2225bd1449ca4c8e8a990a33d8368d464523a49c55618c5ba6e91d84458ae3bc7c504a1a48a19ec253207b9fa456305126858a4c2c7123556047a2e16ab11a3f86f175214582e9fc8d51a6446922b182821a5b0b25a8b10647aac9596d2ed0b139afcac6e11b4520501c4a661a950ab13128a2e861868b0715acb732aac93caebe1395d4e331968b723c5b9e42468a8d0954085b996021444d165236927e95848cfd572306b37cb61a26f4911da1cf45086558cb414e022ae863f8ab5b847c9617390aba18c490da8aad1a2d66b5bcfe0a9d))
(br 91
(k 8 16 0x2b44f5422ad5b150a395890ab43c9211e55a4c5014ec743c9462447956c5557370a2c351217598a254a224a092136a1d5a4f51f11f4262a21c7f52ab5424351515a4fa951b2d14a2b2ad9283e87950cf425b5b9ea12234244f259aaeb2ad8a88d1e42455a10a9146cf61b232129289127a90995320bf936935d292515370fb2180d341f67e2473fa2a133d5081de7e992c62ecce4de122ed3d9696d5ec489ec91ada12267a6aac3d8ee41aee7ea14689bd8ca4880a15619e9e4576c64f6a3391060318b72f0cb25afa46770c6203a32147e404633ba0d760be51a0d561072556c9ea4b233dcfc47d42272a19e8b192cb54a1949190129323b592524b2dad9ec50491a49398082cd246d508b1a8b3942566ab0a4cbe724352596c2d3b05)
(k 8 13 0x2464ead27a58c6e1fe7609556c9c4ed4a2955a8d55c542549391a47d6b25847c9cdead55893a845684acf6768d52cb43d8ce10e194ce9528a11b454aa661a24e2551a3388ac9cde12a8d43aad5a28612b49ac89122248a541e4fea1a4ea19ec5420d52a1c954b2309e956b14a88713f3c9dd4a2469511f48e86546725465aa53f8408d43391f430571564b51d239fa640f643c8d2ab114318766edaa1a24b0a5692214b0a567a2149fcbe02a546c14176955489524b3d5282167a85a954242c54435cfd5296c344089ec8e1a9d04198e7a2f93d11192cb52aa55589d13aab2c459880ce54a08348d764b6b6a5af9fc22c45a7e792ad4a48597276b12ace22945854a793fd0c4e9624e52d52c2e0ac3))))))))
(br 97
(br 106
(br 130
(br 91
(k 8 13 0x44cb426cb6244a95d9dca88ad5467e3764228672544ade4485885ad8fe5b9525b3d0b6155762469248d3115248d9424aa20b2511c5924f523494284f52a4c5123f9693d1224dd334ec05b242c9b0672ca0c9f93f55636772b6858778da1c5ed334d8aa9de369f1064feba46d3f2c9ed43451764fe168d85253a8929a53692950c942b744d976ada1c24389421acc21c6d203f5f20c8dcdcee0ef1b0ee9b2eca256d9b23646cef37258bb26c358962fcefab0774d89fa0e165dabe1423ba6cbba0dfcba1065ddfc8f942351068d9762ecd661085245420cc83549dd0e2fc5fdf46e8ba364a1a0f146c942b48a925854923554fc20d52bb3be44ca850df6fe284ef5d12a534dd50964f763)
(br 100
(k 8 14 0x3640b54dd262b371158fa4b3f091a4a2a546333310d489493b892a1b77585b221aa950ce447ea223ed950cb447dba2431f56c248c83755ba1c8eae2d448d3a151a1a45565a9a4388dd48a141a53aa1a49494041c450aa67f3d6ca5b4525a8f8ca09ea85534503f96ad6da13b8104dc36722853aa8d245469b1f48843aa4c282a6ef5ba8a2c4b5124e952bb151151cdd0d710d65f963a6ae3ab25a7a1c49ed0ca9a9aaeaf3112115b0946cc68c88f156978581df3e95548ab16a9712e438873b96d3626c255520bfb731a5c09eab0bf565da3c6ca7c56242dd2431911220cc6ea2630b1214569a4e5216ed0cda5446caa33f151c195148c6c4894246e0315a484a93d4ddec2ab7f9ea628fd446e9519ec66673b)
(k 8 14 0x1438125a40672a89a48a955404a19c9f44344f96442cb2bd1534da8672912aa556868ca0226f6315f9bc6c4dd0c2031b9bf04ee5dc4dd3e9cd0c8d8246931ba1dc4226928cd44a491b9b94999c06fe14999c06a6287334e67b450ad9f8a9ab66f09054d4e42266adb56611deea62c9fd8d33112548bda8537539c8850c29e82caf6729d2f690a2ca4ac69ccfe8731322569092449ccc42b6124e471b08dd908b2ce6634312a4c55ac694305f20d13319c8ad21442a647910627d2a91aad44fe143450bd90d5498a7e25489a28bd90aee324844a95b510bd508226aabd8c8a19ed142b6ab091392a69ca0d7613944942bd212adaacc55323)))
(br 144
(br 152
(k 8 12 0x6122c9e8becf6aa8512d56880ad4555ba855086ca7c9b0da26c815aab44056a2aadd42a8438a4aa9d793c4648127b234c8bb54856e33554fc16eb56ea9b9727a2b667a39373767222c8dad6037d509ec5488ca64a9158992a428f3d9fa848a15697232992a4be22c939b496ad496aa55b571252b55d9b9091dc46d06851525b88385a86aa65c27e852d5437d27aad6ea449c8a9286aa37454ce4264fa285528cd5646142dd0a1548679ee44284dd45d0e8ebd)
(br 162
(k 8 12 0x50d54246f294b74a9a46147b2cb4304fa4bc8d2a2843ec8c164fa2fb9950d56b658442a84bea45bb3d0c99d8bd55e4648d066e95512d509842668e64c9c1a1bed54c2acb47ab98d556eb3dadc642f52d286aa8c9431b5ba594aac4420e235b4ee7b372a613d562b7112aeae8b5ade84445578b2b85f9ba912a4da55d1b16ebdd4c4a9525a93d446f75b41c946054250d0b16e85a86aa1335b27aa118264cee322378127ad94ee6f01)
(k 8 13 0x32454d3611f472e2c98594d4dd23a1864a8f3d28e64d363244523232968a12567a6eb272a690a1b269a28f1996880a845ab74aa25b2540485b7496c6483810c12d64a9e95d495ba5466e50e4662c5a68e64d34a3cf6327d06d2838b9281e52a50b24a1c8e7a4941e6eb3d13d3cd0cba879b4c2dba9124651c22f6b5d6e89d82ad0d42dd8095b8c864a4655c60ccc48e76abdd752691018c95b919f4a089514750a875b918ad02aefa56a3eeaa16ea467a2ac23f6e23d56570aba19ba6d92c9c8fa5a5555a0dab747c1d6baaad0dbb09)))
(br 95
(br 147
(br 69
(k 6 10 0x48a3c4e932b315b2a623eb74988aac123475eab40977748a8405948a86be1434715b234c8a2c55090ab238fe911421fc6dcea86e3a629da49445685950850d7c8112d09d5a50d1e1615bad23e566b)
(k 8 12 0x23d569520299202a10895085b18d321642d902a109d96c8e993d92b64c1acf29fded1eb5025c2c31cac5ce161b3ab9590c6c8271b30b318baad46d2223735ded1e0db7b0a62b45bd8cd6318dc1b9b21669259418d9289ce9759890d0e9d246238a53b86e9c4470b627adcf60ec1ec6ba09ba471ba948508a123a24f25b15a558c9b486b16788aae82204c92debe374392b1567115f29c2d930332783ca12473d82aaac6cc2ca617add202444bd6e9542786e7135ded1e9109927a952c81dd4b5f12a16a52c6dbb3924a98abe5f43ba95bb634889696c46c48b76fa91a76969a45452212c6b91af55a12d0b04e92cd22dab42563657d2d8586316e76a506ca3cc6134daab6489d9e49d2369d8a4abfc1adacc4455fadcc44f549afc349d823749afe344eddc5a4344ecf4b227242d1b3bd25116ed9e027f))
(br 132
(k 7 9 0x14a2b5924c46e92264d14e34312a98a1a47d5a08344cc46ccdebe09aad1ba569542952256a26867f12a2449513a38cc498922dd5289692d7f56c2c1839fc7caad0e165a47726f113663615a91274b19118da5e56b7)
(br 162
(k 8 12 0x55a242245b8432aa852e06d64a24ff1515650895264fe2dc5ba852ed90c28085ba252e405ad08917add30a03754c90b2dd42b52563765a2465112b80934d1a9636116c920e7e16319343c5ab68b1190d592ab0b2a1caeae2022cc5452d8c438ff1b9d875112632161656e87101268c68b23285a0c7e9d0772dd12388b7948a19fc67d930b08b3f85eee48c4a8e343052c6eab0b1424eadcb20b23b9235e8bda19fc17b318dc2dba91)
(br 157
(k 7 10 0x9cac28f9fc27592494fe13ac9177bdac67f8a82d9fcdd8dd0c444dd96c643b8971ff724b44e6aa96f154a0912da1c25b694f4b697a381b53b7b05b1a49698c2d8c795529fca48630d25ecc79552a5c4891e4e52d3faad930b)
(k 8 14 0x2d4d92b64f61747085dd56b550b5ae85e8772f6eab56ec6cab9b24ac6ec6d6e5ecbbd7e16356bda169d0d9a998bab8aaa44ad276f68b1656ec6cff3908ceae5651cb3ad61606b349029d13ab56ecb44c5254e8bd169c78295327f142b73bd256a24a86e34596c845a445b89883bdd63e8385ad485b667e434868b224b43bbd7c244b51cd543651f8692511f929e415a915ed546ca3e81be91f1dd4a47c77365927f155959691063f14a509de360ee50d5616b79c886877a4a4b5f06c8ef39af925a088d9dd1f9b9fc50a3eb78a85aa16a103aacce25045b8d1692d502a0835a74b598b7431eb79587f1314e942d9106b585c7e5b63)))))
(br 158
(br 147
(k 8 12 0x40491aec406669da5651e3246495a14a2a6e5a17b5b91647d1d3991a84a28a14e88093350ce4f216557d2398d14b9a8695a473948b741773bba8b3cec3f9163bd6e920a19ddd4436b7492d848a6c4593647085244b39e536458a92766315a794396ee61fc8f2928b9188f09b3b856e5a9b3f84d916a52ed1e5d1161fcad9dcb62ee469517f2eeb60ed2595a1ebec9166b391e0ff6723c1e5b248a545492a3c9763049547a1d9213b358489acff7f2664a85d6ff3335a3e46ab)
(br 162
(k 8 11 0x508b2cce33112326eadc2669f4e71a2764ac926e918aba74509bb759c8b3dec3757655176122bbc79239da74919561f59351998549c41fa52a1969acab93b26f119992d0976093f5ba2205b289da753f1432d4f83db051133abdcfca898d0f68560cb64607d18d2254e1c5daae9d0a19185164b06729516e0f52d554fe8c955256aac8c4acb5194b8a933ab72724e56e56d3b4dcdc4b8b742d0a305372d06ea3a022677daac6542136c112d549c4214c1529f4889391832dc1896d450b494fe80a544e616525312f685dc67ea164825ab730a84339169fa45ba5d)
(k 8 11 0xa522337079b4aea5450ba4b24aeaa3231ab858ab9a632634b4a6c55aeeda32b1928255e236dbacb4488576831122a60b24a9bd888a46ab0a59696955602c9a88adc44649a42fe9da89f633331b25d4baa8680d745559280d466615d4893a831072309bbab767214285142a90a1429bb330fe1c51e8fb665a324dd17b418839189d6ece499831cad33abcb4d627464d444ec046ece45090a54850a16666ccb50f31)))
(br 74
(br 186
(k 8 13 0x1921fc916ece417b20db464a469109b6ea96733b22223f8da0855c7d5a2149cc7c5bcadbb090a0c9d1f8485bb74c99c8b6c9e334d08cb06660a957db2c99c864b055109b6ece64e048d0e47494e6130d2da859110fec98c9192ae6c85dc445089720e223f16db4435922ec4a285111f8791b4d9c89a45b63ea5b186d0b63fc64a4b1a1a6d30d9390b293ab58c42d1e6d364aaada85c7c325830d84cb442ec2b3aaa216dd848a13065a37464859702d0a45bb39a18c913add808215421345d60cb4b4a4e48c898892d49c91cec20c97b39112f8fc6e49d113fa763345)
(k 8 12 0xa6d84a685ba22891765b1915a4ac2ca83888fd912722eb065b5526614e364ce5a4b64e326130d18d9c909a091b101b1b1b391bb09aa860c9c5b6731b13764c269a4e54d2f46e85bce49bc46022229dcce329d30280841cde231b4268b7b2aa4365a25b115585dd1c96c4441888cb4f2b76e941213390899ca1355272436134d0694ea1345041a0a2222438d04aaa1b111f939435832d649b427536136dd109515bbafaf83d90ea1048ce6362ee5a294ad84b743b896c7d39434fe1833b0adc6c6c26f1abb43b24b64cd3902db695152cb458d338c90b95d148591f2172b64c2506191969e488a75564f))
(k 8 12 0x145434808a90a9b1c3480d16662dc80d164ea11122a61a08354c34107634c552894b898934715244ce629b0d94cec71f50cb4a28546b620d2760c340a941c457a2ac2023f88a0d3b4599812e7154a6c4e96d12e7154a244d8ea4fa845ba8a223334da3e8396c644b891185532722868b7d2e8830698494796ab5020a193844d8e5a9d2f6224b442a844e6be26d2e2be36c2450d148e9d5bb7484889276720d954663272630923e98a9339a69312633323e98ce456c26aa111a08d998ccc2a6c73929a364c1a4c9d09868a11063e9429d1338ce34a08a180939405ba5ed338c9541b4dd488bb2ad3a89a288337498a9213b4956836a75bb391521fd73988bb8ca7c20d525095b0d055d8e3e5147f1e45ba4e6d6e89d4da265ac9))))))
(br 110
(br 147
(br 95
(br 90
(k 7 10 0x31a642025b4cadc4c899238955b9ec46d6e2570d279194ac6b16f3113f85c346e2641853331132c4c34ee830ad4889698c794a94347450d6725a471b4c84e4b2245324c55a969a495a021ad32d94e9fc9db261ec35d1c4eb66f60f6471b22957a3b92e368f)
(k 8 13 0x6b2c4599d4950969a4bd568ad4a8d94c8255a3959438dce4a0a929ea6309529fc4c8952f55612b2d485621ac496422c52d484f2bd56a2c5e8a288b9284f16d2ac9121459452aaf55623c1292a390ea58e4a58c754591c9c848f0b393652a1b2ab57d199289c8bb23a29556228e91a1206b15a3e766924abd568425568da3c425567f27a4ad1b9ca8ba308e1ec5b3b8239eca48565347ced4a9116224a81a08910408dd063fa9451ebb2510622eae3f1224b54a4b64a4d8889111e95294436ea0a53feac2cf3f2b10e097ab3fc6e92283259dce422c7e9dd142059f3f8ad11ec922225ab87f2d3491148c43e7c438fe811038512214c834a90d4c4eb6507e9dd14358c93186b2cc326169598ebe1fc75244da41c95b29d))
(br 144
(k 8 12 0x1233b026c8cf248d5656cab48af411f432473d5da844748ecf55a2aca3a9a8ed0d3117a8e8b9d6e8f3dbaa1415743a692311684e142ad235d91d47dd67a951439c947277393c8bd202a1139a18a180954465622b6a1809e6ea56c8c93b2c4cf754fe9a09b11eabb9d0e3ab5083508a113991aad7a2769126c479b73695b41a84419474757a8bc38bd01556a5dad9314f57a23c136b68babdf448eb648d435ee5eea2771950e7f4515bb98831068f5685d6e73b4d8bd2b7751929ca86112c9ada3d5725)
(br 158
(br 71
(k 7 10 0x36445dec36712404ef5b07bbd9455dcec4da177317b5d973212a2dee163657b091406faa3d96b75f173bd9731425edee16275094b4be884df49baf11773ada0c4e5222594a2c48ea5592ab09d2468a96899a44d5aec5edee7323)
(k 8 12 0x41d6c244bb5911641b25231064c4a142adc294ad98a861174324a5945dd170f5b2169d95709b32d6e62a194287d791c6488326cba15646438bb48d6e4ec0f35b33ebd66356bdc8c96c2c5d90f3bbc82b37b43cec285369ddcc16cbb439392cb4545c8c2f73f214d6475233f8c948d0eaba1dfc4d8a14189ca454504bb28ba85ac883649452036504255abbbe9742b479bda72c94395b165ad898d6d06514a523e1cac8ad2941f8dd065954517aa523d7c35aacfe21c7f5cc596b623a85b996c95957bd83692a79b2a72835bd9c364915890bbe8b108f654e6ce2949b988911b25ba4699045a45624acf2a559842a94106a595a72792b61235b238b3cac2ed6d062cb5b16e175062948f2baf84b91aed4277))
(br 88
(k 8 11 0x495312628b02d8db5dc38989426d2ae2d8da8b969e419d1e264a53cb6459d31889251557a444a514c953b8ab26c46d2a8712a4e5192aaf461c8dd7d23a49de8a1253dacc4ad667721c5ce729891b92a3db2910b3cc6ca24b5d125478c43f889754e52d2545969221c8b45508575665b9ec494fa4aa1c4c6be8f6ca74559474d82545ea107d2da6d6e2841458096d42b705b528809765b5ba6cee26c3daec35937730c6145ac9748119885d9d5b23d7c3d8fa40aacbac8d1eb5)
(br 74
(br 179
(k 7 10 0x2ea5528b1b156c912d43c444185ba1850e04bb86adc2d8f64ad0d418ab09c2b2123718d1e18c10709358c6370a1c25765b438bd0c68305ed0f364650d1b343c396cff7b1362d44dadebe2e6b716e528f37f0f39b2d837037ad9fc509dc874192d25a489814ea1d564f)
(k 8 12 0x4249d01b97709488ab20d3a458ff970854184e9ec9e43450cb7870bd19d7c50d76516b7233f9235cc5b8852746f8115a6311935a8686aed0f7f12b3e95f405420dca509b5d94a8b041dfeb73f869dca292d101d7ad6321029693ab5868516932321245aae868f0f64ad0d4188515a4297a50a4456e467fcb8409ac359ec50cb62ecf62842dc35063705dc8cd6184174d6915e891e0463286bb429fc91ae62b4c60650cb792aaacb1adf0228b434357687bf805541ebe56a105de7d424056b0d3b83b94950d14184775ac64244a12056b0d09cd1646154285230955d0d1f75))
(k 8 11 0x2f4c3a854924614485dd9434e6f685cc42153b191434ad4b1d1114e9af57e5655c9b2d42b97341d957598cb45f662d78911b223d3ba555ee62cd314e547afc94489425693a284792449dba828522404a14e9568a122ab25a48ab43655625a4d3650625a69366be9d92850aac5698150dfc509dc91856a04bd55a3d0a28450a5ac912d5e8ba2b5022b42ae229d32d94af8ad284b62eb0d2224b49d40d9556851424e8ba0652390a9d0854e88536aad92264a12369d5bd16ce87))))))
(br 140
(br 144
(k 6 9 0xa298355d1285031b3f42df556910915589fa3af4648c94593125576404bb3c89ed1415d342773fc5c940f33b3a93d2edd522b125a093489d491ab2892b20c522b1b894514d9694dacda68e51602b5)
(k 8 13 0xbb4442227b55eb28502b3494ed6255ba8b0d8d0a2023f4ec854ed14ae94556413a91a2dd52a03badec69928b6114908f65d14d69ddd562b505049b59829264f505429054c44f97f4f55656482a7a9f5e891b2c891232478b35923479dd3158a4448d2624d612c69228f6920b7f9da768a5043b91d30a249d1633b96309b4ee9b1db492557545c185baec58d3ba6c76eab1092892392ded247525574a096345c190b2451dbaafc1dc48afd122043aa471a2053a244790f2351227711fa6da563595acfc4f8672ec7549562222bd4284ec57114c464ccc649242553e7f1620833ed962222565d58942af0b4ceb2596635d2b25d4a2b266229b255962217765588fd3a5d44a9895d57e255762aebf98a049887214d8e9dee21365d3a88111f255dac56b2d))
(br 133
(br 132
(k 8 14 0x9711e4bc14ad1554895abf14256c8456ca42c6a1282c95b8aaa0496a82c9558aba84914a52d2aa5d57e82d054a2fc245962ae8925e54246e201f44d5e837f56c7c55e92a09ab143912b3570a5a0dd65a0b72972a2b2ab2c2a5b4a54a0ac2bfa2cac908a55f95b14a23dec52d942b59252b2c5967e9089d6e57e4bca882a74a1294c228482a94ef312564f931131a395751656993225d6562cb759885d4e24cc7f3e91528712744ad7b98947909e42aa4daba564fe6255642915685052ab713a32d754897d42aac09b31baac2a52825ee6212a7921642ad649611432d84593ca6a467ebd8a52dc15ab0a0d4a5b98725956af5508b5ed5a55d6152d1c59eaf2b16e55d6129a8b2d9571c52b48dfd433d)
(br 144
(k 7 10 0x504556eac5cfc5893e5a8d596cbf25858a02b5b4d0c2ae779285c501be88b46eab95a18bad5464975aad5ca3cb67b4529a6ac64a8f1ba18c9192771622c59369928792c31b8092d169a38b09e593759ececaa8c99d84fdc45ac0686101c3d0dab2590128b4728f553085df16adcfc64cecee284a68792c491ba9d42b6eaaaa167b31)
(br 150
(k 8 11 0xa096e5a68e5c5414ad9c27420f16b54090d13f4e9ae82bf29aa389fa8ec92b63e57d4d95ac4a0864da5620a14beac324da2ac6b556eb6395969162a0d5e7b3b2824f5424ad62256b70ba254bf2c72ac91fa534512a5693a2d4c8cad0229444902224e29d112408892052ab5a08b2a144aecad912ab52574d1b25a85a9e6569ed5d425a433a2c3a8a49e5927705b3ccf5635903f9e6b2364715f8afab657f56bf2585ad345887e4af57753086c9755ad6452afc4b8ea64ac4ee2b67f5167b31)
(k 8 11 0x36441591a49690a1a6b645052ab5acc345fa8b2908510b05a29b22ca9ed1430d8e86064c150a2cb052c4bf48d145156233b642e23bd556220c18506b75fad6eb31286a282d45053ad95fd0c648a54883bd7c64da563459282c56964d14295224e852c1683010b14b9471b37f5fc967616f4507725d6a324611debeb1091a282768a92ee5b20ef5d056e56ba2668b670916ac9609649a3c2ca0cc256cef755aafe631b))))
(br 91
(br 93
(k 8 12 0xf6a1266a2a5a50e129503292db6dbd7ba9a8650e669b06d9690d254254f610b313ba857ba9859e929ba181dc3bcb56282a24968694ea1c8f871363f89b2550e1e48921c13d427b14a2d52a2666ce144aad542770f84d9533d905256a10c24ccf2a53ba24224a2a5a694ea1c8f5f07b16277528529dc6b4f8875686b33a218b11d82e8ed0a131adac521409dc0d677ac81df3b59408590ce77449ed4209d9c8b596a439d25a7f32e50c4288c9696efe142218d63f3bd14ba949a2a4216d5f0b7433fc252b230632055a1e56a0854b4d60fe3ead202061428ee631a51240ad52a1130525414cee2ce594c4b6c7c7e0ee89239e54a4b49cd9c554ef330a54ccf24ac6cc04bb3d07b429315ac842e8da0827b121ad89b164428da3fa2974ef0506d16f22424b20da298b7913b836974368f2691fa554283)
(br 141
(k 8 14 0x274b5102852125ad243c8952febf2d13ad905693a933660a2741fd3a935f8bf59d5f2bf1dd592c143b0a268a4ad29968b1295b21054e90b4516a2147b2536d4ae8b4914a2d68a14a5982b6418eda2bf374ac7e94cb7824ac4b92d366bf1dd598456e920bf25a94fe256a14296756c293674cafd2124280a5604b4cafebe2b7014ad552576d0ff5fb3d149b81fb265571337b38992c4a4a56bf1d00f667c1cdd6210c498867b07f4c92d7f635a9dc2c64aa4850d94404a124c6eaad26722fc851632527292c15b21373ee265a191aaad42fcb15ad2458a6f2d162528714cb663a2729d21a8525ab515bbaa0a08742b652db3843a7482a145f87d58ad7823b0b1baa0b3f09ca74b558c968a4dc4a97f2b84da4133559b8536eb5b2aaa6d9e621559caea9512d4bac6c711)
(br 149
(k 8 12 0x15729257c40d5eb32d14a2af1112e694ac245653a0c2b510e3da75425d46acc69d6c82850e3da74295b27f1232467f2ae83358a528aa13da16137b04b92a1ed62555a85f8dca54e888812c4eb53b943553c9491575090a2b430a94ff551554a8d95fd16121e5554dd45181554a5b3db45f96f1638353541afeac60e6e4e5755f852707372fc1da5f121fc97af8fca082c692792cb55c4e465b630ba8f295cb8b39ed2e30288d8d7b9b8bacb496cc46c896a56eb63272ab852cf5b207f8f96d66bf33)
(k 8 12 0x4dc9893116b01ab836a848ea4e6f390674268e19c5a96673230a13c86cad4498a598942792767216452a0e13530cbac6a133841a94952c6cca84f24e4364a1aec053b331215150912d5adb4b629387a19454dc4ea8a2856b392ce14ab19bcb6c64145a8b5b18954153b9704f5054343999095153f25a9fdb412cb7ab0f2848a4dfe7f4312d5a84aad50608e834bd8c5cc97a1ccf16514a1883a993726e9fad417d0627eb52dd4c3684f1989fad4b743b9a4c4de864ce7aa9945c0836dc469b9a8448509a9a664cebb11bda6c99931908174cf3701f974ce83a289b99d3a0653ca7c2c5219b99c33a0d6a142286f72104cccea142833ccd635aa0c585755a8ae9453a16b7590c04f64fc3656a555253cc852d0b5ba824d7eb59f85aa4c4296aa1908baad65b310a151c91b250a09541d1d015ad14b75b))))
(br 161
(br 63
(br 94
(k 7 11 0x244b50a5489b20b625afd6b1b27a6c893294c20a2d9a0859efaa9d943ccf662312714c482827d5aa6892aa610a5c1b6438b025f55398d949997598cf523391311b6462529ed14449b3599c85d6f2911ab54c45de52359aa8c1d4c8da4e3b21)
(k 8 12 0x9d15a8b091276cb051233d1223663a15a4b09d262b5b2a4c4eb657f1b2632113e325565683722c6ca7d4a424296131f16ad95fa42192ab102b51056caaa42a94c20d94ed1415782ab6461170552c26a68912b2ae1222d264e42fc52c0523451054e94b092b648c529366117e4b8da4c32491a289184a16924e521091cf98117545d06ae90c263e4e45ac843089612c52986736320229430d8482c06362ac8ead6434514523d814e89f2154b096c9544c50aa28795a98b26c4ea82069d5aac55a46bb4ad231f23e40756b18b5338bdc8d5f0b3b1af6ab4e8ab11e9d29516d99c885044ab5171f0671e56ad990842aac95149598d9214bd98d569d19f55e920ba9150444c863ead23e15f95c742b57f414088fce537474a9a9238d044150a5255a47e739148a961359))
(br 77
(br 101
(k 6 10 0x2945287510227a474fa96120c9b689eb190a2c19cb64a6d22968a32426ab6428515a1166324a22e721b68a6758a444486758851eeb213192ab5)
(k 8 13 0x145133baa5484a8b590c99ca1305081c1831a5d05488b512345426ca8506e254be122ad2d49e21c5f05896a6716a5fbddccb60951baca20b658d97c2d41a9b6f6163652ce36679ba4c2d53958975155acccca29b64228a9720b3704e9c467a2f049c8968920a2967b3f08299d66ca139b6ac49cb3e4e66611242a468b05a485b2420c339b1848ce5212944f7121214b3d123059c905909a44e92132522abb9a84294bfd66ca16c16eeac95cca9e1f062ff7b5a68e047478aa5ccf37b0672d82d5454799ca3a7a79bde1e420b78709096f0fab28219d23630da5d88f4889d2f9375948ecf75f7b848c929539494238b519e6e3510e20a69238296f644de452e0cb4d1d2e16c9097c679b986373b))
(br 56
(br 144
(k 7 11 0x8b9ca4c44a7291aac8e882eac9651d59b49479ea7c0eb7542885212959e86cce4acc060a4049f93d9c8558095c272ab27e46499b68aa10badecab0c31b4b92524b310670c215ba86736ce4514db01126ac827f754aa0b73a9c751612aa2c8d76b110a5664a5660a12ed208e2fa2c42479bd9254a5165da1ea6177754967aad)
(br 132
(k 7 10 0x284ad43d649c89ca463a60c30ad361a2a545a54a8e9795b464d8531a2afc5c67e5e464a3b61a288927491d96722735908fe15224ea96825e491d9663052ae948acda6562d3474e4566d32b2b232e731d4880eed32b28b1db0852993392af47988ccb276955e833d)
(br 156
(k 8 12 0x829626708da550e47aec4c94210f5328b3d5884cdc4a2a84aca8ab1c48a292ab128a5167aa135850cf53e8b12a4391e4ad1b32d2e2f56924a4a825a64be5b082d5e628e9b5167905b4b91e43847cf4bb10ead2cc828c924664884aa4fcceab358a98ce594f37558cb2821b48c31b9d8bd0550e57a47d92ab12624cce0f2bd43ab43a89ed152a2ca9ecc60aa1c4836557051b2b2a02067d5c14977f12a828d940419c6a75acda45583cdd66632c9faaef64fc795d823a3d173d4fa44ac92e0ea99d65412a73b3488b25c8f508374fc46e8e8f6c86762c23cd73b16912eca14a5f246679dc6d269d)
(k 7 11 0x2af311699dc6c2e33dac89ea16633303cd94acdd63a10b7598812c61bacc63617598dc498a4b632ca2b2abbac767ed931e5a4c933867b198f4e8d91b22112c15525bcae22fc977f12325293e086ce2482a173a20a85c7882d8676610855292564da6364c423ad9dc98331fb520ba5161c7aae48ecbafbd98f247658ddc67f45))))
(br 108
(k 7 14 0x2d48ea12bea0459881254245125f87240e5c246733f5588f102970f29f5a8791f44792e5d2428158d6446d664e8bab0f394cd1b5891b27c975ad1c2553e2544aa2c4e9168f1164792a975882c5228f0d62460a5fa244e9169f93d84a5556c903ccac958dd3b4b8589d4812373b20a8547822523052549f92b999e53ea5)
(k 8 13 0x4c94484a444cd09ac92a810b54ce725a61208b4eb268a1131b4ad312128113f46c4a90e5ba2a129142d249ca4215a8713eab5d93d514c1992a3933391025a9254154d64c86f615a8716a52a5e365ec2acb52b6f72104868eb52952f1b42828e2311d22ad0ce848618da5cb73b11d998959162dac4226b221cb6919c85d9474e5178b4ee423173f67c2830d4099148da4155a9a255b2184c7c4853e5284c48184a437b5584a94a4fd1b0ac6758a3c48539ba82e903214255a8709552a7d2227220455ac4ce0cf7b9fa368f5a811d22b1192326122449590ab442880d14914fa9516cb)))))
(br 77
(br 182
(k 8 12 0x88a5ab110598cfc58a0a06758a0a93bdcdc968c39b450a9a88c252d9b8770a19e9219893c1dca393e63759fd6ca296a4a49e8933260b3112a58d5d82cde124c53719227eb549dcc2d8b553575bd89bac516cb446422decfcf44a98b5297641c444a8955167b7596d4c5d56a2e7319c8b54dcd5cf65a2d43b96a5b13dbaa7f7b262bb90cecad95511c82a42979d8954b61a12eafac461eb69dc86621fc770ee474adabb47444ce4e4444ce7d0ee4b54533a8706b121305091272b52b4da8ec866f1b)
(br 175
(k 7 12 0x48d15092c280a82424a399339489612369142825f173f24b5b116b192284d4c16b8352c6cef492662c56a2677320a912e7590325230534957639c90515b82a461216246c3bcce0b97048c060b7d13f9ea8e2c54b650b18d92349a2a84a2a1208e4392f7b2128ba989514b052c63624446c7948ce4295593bad666cb2ce2eb311735d6639926f835894156d33ac94532492aeb5b131bacce7b2d)
(k 8 12 0x48d150915398939294b5419450671ac6cb4969b1aa7399b8b4a6f393233f2125653190d6c0951b97d0617cb753b9a4c19c99cc46a0b69721ea60b636d4d339e899d6c82c341b4c2a9cc454cba3d93e14724c6a6d33cdf0254c4fccc84f14a99314267b91121426a658e675db9a844866261cc3d168e2ba8e8498d4da679b898c8442833ac52219d6b452629bc26b619256a8a8510a4a95a19d629112ab59985893c5770e4713f1e56a424ad2c5165f1211095696d16870955aa5ea6cb2aa9093d84937486ee243530214a5b9a766333aec448d84bc6eaa5fcbfa22973160b739bfaac2df6954e722a73f90dce4a156c8dccc39576750490ebe622742ce3cda6eb21091ba88717cb62452116ee62749155c267a4252124377242425321694f4ce9327b4736d766f3b)))
(k 8 14 0x275572f4a283bd7434b061652345a4852a44262915292ab55e8416c74916698d0464859c14bf9b90591d15b31b2468dac6596622029889948a9446d7eb50f2358795d867cf2a545d5cee236612b20eea9d94666673d989e4c89654f66225757ac88b2ba1129e91f227b11b2eddd4a2b3812ca9ecc646915e852a2cc593daca632309d5d6b32b192528a6a4b2b4deb36310552a471b6cce44c52bab8ad17e4c60aa5048afe3645939175767709ea46b244a169217eab11e98a95b30929a27492a9692566ba9489bafc64a8b674f40f2a51fd66e225489175b1a044a95d5fa7ac92661020b0fe5759a08bd13aae9b23c856d7fab258ee9ed66632d)))))))
(br 94
(br 140
(br 150
(k 8 13 0x2ce9d27c5fcac53450b0483aa83ca153e1fc5f90727142478f37f9585da54a2cac608bb4ae3e30562156b10b54ab050b7f02551ec142963251c871156ada57a32ab1f24209f1c9527d24a713ca149759276b6ab212e9a11f59256bf9389d860e16b7579e87113a54b0443a3ea111614239438bf47ac6ff470838592126e2d9e42b6a92d959b1a0d0a61cadcdc3054d9dc75629312a27cbbab85495e8a5171a0f215556bb58899d65270ada3d761e53eab079aca0d0b11)
(br 144
(k 5 8 0x56ca8d5e0b23085b0a7a2b62fe86930ee9ec8e8a2156118325acd54419310bfabd167b47)
(br 147
(k 7 11 0x1452542a2ab2868a13f1075148d14b54ad64b185aa5656bf0935a85768e95e0d7e51ca2cadab10620e8e19c559065995b04338b52cad2aed8eb32516a2c73b5f82d85bb3858ad57f3b498a1aec20d3a558b52ad637b0bf2ac9618243a74b11ccaeb31d00b160e868b7f9194317b9da4e3a122c1286bdab75d2f69d883262bfadd168f3d)
(k 8 13 0x1dc3949ad4b4c94b489124a1ecc10e56b1d49e0c5491d51d6a2444ee3a9351f06bf16a544b0c8d2a5fca2d0e3b590eebf98b23e47f174356c3bafe5d0aba897f4e8e6b22777b044a0d535501dc9a38afd2256d4141d8c9dc752657413357586ab5191c1448d3123ac12d84760aaad452229202c935065ed7f47abd6c183a1bfc8c8ed0e8b3d145888ab0ab88d152a0259e6ff672c3598e8a2c44ca9112ee8b7f28b1d2b291d567a2c7512ff45169b1823a7155c7cb1a62a8a1687593364c6aa27f45bfc8e0b33))))
(br 84
(br 130
(k 8 12 0x286ef395449b8a19ed145453fada864864a26f779ccc424512568b1aa73141898a249158a3e93058d06718692513e7127292a268224a894893913944ad41c6aeba8448fa0b4e3779cd4662a52aa9e8b1929391433d2a30da2957157151abe6d06bb151ba8bbd442b6a37590d545471a4dca890c5d6ca2af551c4ada885eee195633998c8c20e724e424c84a8c34aa9339ccc5120bb552aa869339ece5422669888b1f8f44c6ea5d56855ddc24aec225969f218b1a0caa9f44864a2a296d8d5598a249093f2eea2242cccc4f2ad42891196ad2ee3f59)
(br 158
(k 7 11 0x5556d09e9f945cfa2ca3e4c9c97f5561a273594c55b3314a8f8268d6993390e7d1221944f8798894a712b221d551947991885969f506ab1339188b24c91891ce6ee4e521b0a3e75b28258cb3126e96d66aa0872725d446fe555399bddc498933a86b21c8b61a2a8410c38a74fe5551621c163472d9233fa2cea2aa8fa85222728f994989c42ba3e7d41848d32830d62da1cad9593fa2d5abf)
(k 8 13 0xacc7d43552a25a953242850ea5dac6ba2152123ea10fa588a6d5642b50712c68a12cb1adafc7e1627521458ad42d4ef0b16ac6a3e2d46558db4096ab4294a176895ad472331041d6556043acd145544dac9d54246c439d494aee8fa449692db1a8a58c22c872d1d6da5f03ad1516cb2524fca990b9f85eee2d42b4ea0111217b09638fa0d7f0d1654b4b2ce4f210644d644b489aa95588c855622448825d5420eaa9351d13210ab0ce9344ac56a07f449176111209a89438112511c6c2175635f459d43f87f45ab445811d168dd54b51f5628fa44556624fe1a16b311130d03598a1a17b090b8fa0d7f25)))
(br 133
(br 163
(k 6 10 0x1828f88b58cb44f95f24e90a0d1eb5043965414e88f20d6a2d2939652228327928a2c844e4f247cb14584d9fa4493a8aa0a767a47cb123f5d1165ae465abf)
(k 8 13 0x9ecc522ad08541931afa7c4f59f5452223e4c4b3391132b131bba3e4f4b2914eafc1f53e123255252ab52be21c9f21893ce55509fce66305bba3ea116a584aaad44e67705bd82c67305b18ad2d424f3dbf89edfccea1093dfc675096b732d92d1824b6ce55642b51634293f8f8989651fa0c15061fc911237f2628f8988dd3a27f054887f2455b6327627f3b8292528b61a08b1cfd43bece44491f4888fa454224a9158896c7cb121a595ad557e93048a3d675581fcf2ab9e8830a4964a19c8a147906b5071479774188302b47e8cb18419a7729dd04264ef552c9398fa442c6891d4c214192a743ca772d3893d5dd1f489fd7e4e49c925af925a0d8c13cbf9fcc4478559fc29a3c47d7e934895a4fcee0aa5))
(br 147
(br 145
(k 8 12 0x15b7f15baccc410e551fd762845aa3e8e244771fc5594287ac811e37475fc3461d7747898d6d0620ec20f3152b60912c6b68f558915fdd55a4b42ad3b33b042550e134954790d4187728a456668f5088f20c1ac6e338eea1388ab3faeefe1c4870389b76a58a3c0c186dfef65cc47d840ce8586dfeb68318d2c6f62428badafe8e159d0dfc1435fd1a8657d43d5aeca384aac68651d5fd18a10e343bfdee733d)
(k 8 11 0x11b56c1fc86454b32b236ad84e8fc8a8a15a9665656c1f83fc54b32b2e8ab46d5b041a747e244b52ccac735923656d1612d1e0b6218e50e4ad5b23d1c03feaea32bd1825a3c868e28312b259567f1ba94566924acab1062e965174e223a867a2424a9fc52a22ab13958c5967271bbafe4b4108723cc111ebb5089d089112835fa9438a829514a07e714e8715590f1a15bac892af286d66fe0e4a5446ceab428508bb4ad242ae4a4713a2d8da5a5115589d5f9c5632d))
(br 63
(br 175
(k 8 13 0x302516a24b4bdce6630528a43545a897798afc2b49d5f8615a9251844ce7225b15958c1aacf5564ac9c96455a1460d840612ab51f89d0459769f276ee791221655a4f53abf0914aad4ba122bf11b2c8831618d88a96656bf1ba74449065aa7c20c8f15a373c859256435faac97590711f67a5a8892a69e9e45d92a61086d443cd8636710d095c107a12b9742d85eee20d0a91828d19c4a289caaeee915fa9413f0d5a8b0ce57e54412513492ab0d8288b1c4aad441769552956c19e9912aa266839ccf420d7b9cc166227cd5cac676725918230291304b38d16a274174189f23659139458775fe36172eddc3052a262034188755a14608b209f4492a2c9842d52ac10193927a294ee830c22eceeb51fd86b323)
(br 161
(k 8 13 0xa8b644c5615289cd2417eee4e6c25bc382b6a2a547c8e95b6114c569b66e22a9ca424e6c33b19b9ccc6467912a528b092c448934a96f0e22449a546d9b8604a49dd2b591764c5619cc14226632191ad49b93315a870854888f1638f90a91c495e0a0e3050e26084d48ab42ec9d3582367c8289cf2892582b48f90a910f21e45645884ae123552149705528a4d64ab975bdd5492aea9e89daf7775860b3927ab0aab2191aac9888ea631b498bda37459189d87922eaa16495b1a441e6f645c840d723296f60b6a548e7648c1745ce6ee2570d4744493230c5424e3b210a238ada48e925ec28aab1b9bce6c223a8b2a264523632ae23a3ed6516556c739062e728bacc863ebf)
(k 8 13 0x2573d27b3113d569314f67295d644753a1c5b2294ad8adcc4b78723e5d52d524b0aeb5b98c8c2cf1246e724f89dcf55b373c9310245775398a94ad829d56373723626252aeea647eae21a55e638d2ef55adc8d070520a9185297607d9cc16473144841c8e1a2925d24c2a7755661a41693234aad416b1f2165a0b24f6ef398282ee0b311770d0f256e0b3d2589ccf42b49e122ad15744a72713cc154a0f296cf50d8887121a8920a4164296ab4184918295b9ed549ecac153d1a6f318287d9ece646ab02aea69dce5224ec4ee73535687147444a0c3cab4246891c5061e55a17b08712a71d21855d4b632c73b07196916454294e32db1cae3e277ab10dacd8c869319edec5560a86c6c5595a16c7b4a91d4c91226ea4934830f69548c54b2bf)))
(br 161
(k 8 12 0x13909f5668b2324219f6768b39486473d23a52a824849ece42c68a908ba8db3d9cf1646ab0b128acfa2cbd97b6ad9f45c8e7213b392771f15ab1928770571de36930be3ba2cb0d7e3abf02b88dc8ccf772a2854f84e9b29f17e3c852aae66131acaae7e91b186ac5fd0bcb10a8fecc4ce3e23d0b895592c484f247c9d27e8b5fa4c10a91a8961a2a963a162d91b28f1612c51646d1e9d08b2ac5f88b55a3ca5bba4452a4a2acda17d4f55777489235644fd84b1459e67305)
(k 8 11 0x26286d64528a55da561e6733d14a564aca433da08ba9214cd7695a733d918c8a548512caca569cc8caea1b112965aab26212a8b12a98a765a1229507948a967abf11d6c89194aab086a7db2834284999c5290d4f6fe9f21a98ce486a7a20cbf4994b1d4e84e6625947ca2ab6113775691b2154a830ad92d1e4e44b9f93f4e6460568f52aad225b4b0c7cb3a3f492fe59e724ee3b3d2a61175b25ac68e81693b2acb2919ccc4f305)))))))
(br 100
(br 130
(br 74
(br 158
(k 7 14 0x2e6ab973bfd44a8c54a8cb441a6660cb63f93f4e4c1ada1fcb41e6736109ce0d57afa675138896aa4d950a0221b1f21445539b8aa3772d20f44dce51545e4523590919994932e721fcc8a45018ac749c8854e49ce1d3a1228531333a8a5a29323284c4dc4bfb13515867f451969c89faa5421accb4e436a849ca472215f9b86d2163a71b0841c7c8f865dee86754aaa877b9dc76a309)
(br 169
(k 7 11 0x1011764051fa89fcb38ad266659f50d2a31fbb8b52a31f437221964de777b29280d44b29b07d92a1a4049cc9480c36ee2729fc949cc3722a92422c6720b0c77073911d45c870e2771d11d9cd26a215617c2f8bd16bf02f459365de0e7e32c2777baac742d31faadb61343)
(br 59
(k 8 12 0x2729fa77ab1060ff2d91aecb995f9195711286cfeb68b1494b551a6aaf3321aa6896c949bce70614258cfeda5362a0fe8b2ec4965b0babd8c2c67221b392191f2671d2667d17d5b4fa22b3b8e90ea22c73945937848928db6d04de2ec63169b9dd3412363c589b9dc7442db30d9fe449ca664889dcfc6db689cd8d330bb3f87d266554dcee9a4cc85cfe1b7730e56e7e47551cd87913626d1dbfcfcbfc27565351d4fe6627e477364ed39c396c86c8d761158e9e40ec6b32954476ab09b18a52aa52e1c35b073f02d8a51de1e8b9b246bb24a9b91d9cd8d1743)
(br 180
(k 7 11 0x3aaa27125a516864e53b4764ab112e4963e494a494db242a440b71b9da670122a0795adb4be4382f88b46d0f77162808fd524b4429642c67e968fd6e125b69f52d27f0d8596d2b4bea1a8a94948c6d0910d9ca468ba18d4998519093b8094948886c044192eb5203515484290d96c6c4386341aed6e1f)
(k 8 13 0x13f2c3452422432dcedb49681fcb73a80d5c1b3438da445f9212c90dbb84fcdd3927e4750d8dd168617c3c89c4756d9d8e411d2fd0d264f9448e88f1389f1b98ca189fc347dac90dbb95f8a26c831065b21a9ca2c0db5545afc4296a5da7c7e4b444d656f8325a84942495624ce0210b45425152c8572ec371e48a90d0946c8c8bf85cfeee4053f1e44897160e728ac6d09a191d5248f9574ed1f2151247c85a4a44bbc04ada769988516a2c50a5dd233fa2c6424c832f8ab32d2e4b53925a9cd450ea928a21c835dadc3f7f)))))
(br 86
(br 158
(k 7 10 0x2744c6f685031b2d23429392b36915b41d5d525b1319ca5a64455ef2c8ac45b8e36131a196af31849b431b094e6ae14b2d0f21b54b0938a027f12d3c92d4287f2dca88c69b4e9512af59019a8cc55333)
(k 8 14 0xb6791624c6166d098ac6128505bd5d1280ad480aa45456d40496e34fe525314056a5241fcb66623f2d2873909cd0f1623f2d85d6509286999334b450e1377adcc6ae079a4cb4abce438d444b63e99a845b68692c845dca4a6e6701133ad8ca28721b68a92b67fabcc7564b2b28e909584428ff5138933509374ce024b5092c4b52a46a40413f574e9015ac2cb7142a90fdfc4956124ab0aa24b3893b2c20da8a906db4313b3ac96422dc4e96f252121ad0d624853306b3b80da4214cb4588b388484c60568f2428098ea2ab11f3c9268b3f89d131bd8ab999093282da6f21c19218a96416d21ad88f9e4fe8b4d9012f64589b8f99797131284eb550b6cc4e2a89314ecfd5353))
(br 78
(k 8 13 0x98a4455e668ac04c18428ea8f0c283ab82690757998934c61a4cd5712715809644c64a2771b8089ecec2ea149ba4c244ba86c7d36101244fea515f4daecb147886a32911268fcc4165b3014199458ab6263399ba4a0ff1b0b192a028b12e404da11ebf0b4788ea673b47c9889f2d4d821632b098501245067d0a4ddcd90a4d44c71f4885bb660223b4915b0ffab0c6af311252af336cc044d9514563e525256ca44962a33111e8fa45011567f0913490a9ba984298519693515850130a240839fe0441a9237a2842d145d6325be066610eb76c86754d3d36421cba914584b11c49adcda4f46504dc353d9c90a8305d99c0552a1)
(br 82
(br 133
(k 7 11 0x47d2527f3112dab87d2730d22a424aec5cf6864b443762ceac31f0b5b6923319fd6492a62969254c4aecb4ae2730d4f52d27a4e61a96d6492a6296df4d24b5254c4064b525145a1cc496a4a50e637d10d96a4a98d64bb5f2ba56d31969092fe92cb67b3b)
(k 8 14 0x137ada2c4c512bb2931b11d1853144a020f33d4041fcf227b574289cc75233138d44175999dc9991c9e4f4b14052d09ea168aa1cc8adad47f11b9ba5b45c1810b332ea862a4f531406a212ea11394c6a622d3e22d2ecb24a4267a27cc198e3b3bbd8891f41c4fe4956b2d456da9b02ec949cc34ca47c9e855eda3f96cc44dc34e227a98e749e95798ce49c9314b6da2c5014c6bf253eaa41e5099e84d9de3a515398682a8f277109a2a2c3695b112bb3b9fc4263e515966310d328cb3eaa6aa07750a4b5d4f4368ee1dc368ef8f1f83f936772e84b976bd88f8de6c9287f44e0cc71d9d83ece4489c49890d4f6ee22a474d89eb66c24123a1f5362727d659e41e602388b6a1b7f2473dbb8a18487707f3b91d365d4f93114292d744c4fa245154953144c744fcfa4247150cf50b43))
(br 90
(k 8 13 0x184a69d42db313a8c6cfd230d02ed7499c34ea16427721b69b449536494b31d3cc046052e2164c501aba7c42f0242e7eaba5c9141892cfc809e419f2e4c457d63259f9313cdc44e6c28c82e9dcea0b6775893b80e2c8089fe0cb2013cdc468699cc6394d89f2ac215567f15721a370b0cb9891b92899a36cb80a6c4cea24cc439fc651e7d0674d92e484721264b9f6ae8a807c3f90d1eab11f2156e1333edc44dcfa868e454d0608c96dc66e2d3391e9b11d434413084da3ea6973184c4870b24c54d62973698324c65a1658a5cee89)
(k 8 13 0x27e098a3a5148d448ea7b4504c6fb519ea3b338c9944d84fc746d55854662bf931b8cf552262cb589c427d561719e9c4915482b91e49b2d627d0c60467f91833a0d3642c2934531a6c90afe9895b3c8a4d151d1647d4c4ba9f5b8318dc7f0433fa5c8e92192a627908e98c6d479ad5612223c9731dfc38d4c4b61647583489dd62891814c4bc91355a294546448a125fe8b552aa6d05fe6f55a29375fe327dae82e9569b131adadcaa9552e9b2a9a69452af319692d0addf7130927e4de13912136127e3ea622ecbfcfe8b710cb1761226309be8b78ad567aa1))))))
(br 90
(br 144
(k 8 12 0x105374313bb4c7c56d54174ada1c04266add643087d304ef3b8c89ddb42c50a32e9a5691944d5e632d031a55964b4ad9b8912a6a8db6622a33b0305613ea6d975513b499b33780c740cf6d0ee8ccb44dab4ea46d2d2e9691535311f271562acad31a325a61693e84ae14d9dda450d8296d4c535828d91f26e5a2db2d989ab27e96d4c0fa8f2b4eb699d90428769153535595f161642a62d44cb45676a49d1280ab6ea23ebdd5d1b137b4a4f5b316ad927c992d5d8d91964c4934ddcd57bdd4d0725)
(br 88
(k 8 13 0x9b1969b893aacc18db45a4a24b486d9b91b0ee9b13f8fadeaa951439d9960eecb99a4f0123e60e8660d759d961277759993b145a1d264f191391df3ab39838c92b021aac9731a14676da07f712ae93394483bc7c892163595142e3f4903f152850eec1c1c652b2d24e8f832a335d2e83bce457d279cad33f2d34d13b9fa3693d74fa119aead33f49cb4abf398e95f18240687690b1e74fb390fa95c6c0fcba448268a2204839d3ecb6b211b31a3c3c8ee9b2be57e7e5cc47d7eba7d08fafa740fcba24d193e816dc423c6b16ec5132d12e23e4e24f458c8791f42ee7e49ec6774dc77062328f08f2e89c8f22d44cb40852f8f33b318ab25c31a3d02464bb1d07547a76eb25)
(k 8 12 0xa4a022e9013aab42084ecc5121034909b49eea256ab94481cacc55b2d1614c51223693366022144dc7d5b1d11e4d89b5684ea241a53a4f89d4dab4c60754dab5965a49d9b31b04198cb44ece4fb252da3643668b7d4e827702813065a24460a75514063a1269d3646c93b810ee65a440da934e9b2c10b4d15b2a4c061a293331b3391499c8afb654999d14535456c826d3a6093e932705b9d9962a33349c9e14993c04db1d141545021f88318c3f8b73b96ca49b5832db396913a8f50c4ea4ebaad31b0b0b6489bece447efa1fd5a2be7f24b69a6c5410a8f895021f847a3f490fa209031960cb44ac3bc9e0226ccb09d8aa731f4885ba0c5bd4c10e2a770eebb48d030d1828089d0912bec1a4c5501c58774b45a5221dd031f5dc76b295)))
(br 86
(br 138
(k 8 14 0x1252a2814049997f2d8594345f23c91c9cfec10631d516060d266637202494e860d0d2518349428306ab5332f273f84929a998809a4929d1825a69a8509696c408eb23a98434b663939fd2a5ec47cd27f04ddfe864ee3e5b0b6cb0504ba81a48a1a6e033325a4b6aab6941494b228325c889da6e02493cd64a68c640480d5c921430936828c9cbdc2d162aa4d212426a281404febf08ea14b64248b052cccfe79a081fc9b34a7418e76659e6020da9d215421558ea6c16cc7570954d92713a9b31ccc3c88f3182d974794a88ed251f2473b2c9fd833d27a3f9254f64e08fbdcec8bb6865d5419743aac7d01286536d2a0c96b202e663aaa1686cb4ee3b21)
(br 146
(k 8 12 0xc115365a773904e91d60a6d27c189d106a95f92713b390e32dac885276afa86c105fcfe4eacaa4b769182c189d10645aa57e13b391314292758cb6b225a850af9a67211f0b9688f93a744992b42d06a91b858cb498a14acb0449896a4f9f20516a92dd5c9d886da64e09d4f4d3492b25fcec0c689274bf25a7b1f9c9594f442eae5b6a6566c71f26285969fcb6826e7e5b316a1deea607955e2cb6dd67a56d4316280da42a4ba28701be96d10a9b2a4eb53ac89f854db65b5398943175a1d064f21)
(br 150
(k 8 12 0x13106d3051f091522766260e1a9b08fac865c267a4ac49d035798931157989e485a3f0a8523e8688f08547cf50d0590b4346563e7911fa0962436eb3f1f891a3d0d60a5442cda1578597c9f459312c50a26c126ae1e483310f23691f4a9c42737d24f0d9eb04fea521626285a882a9fca90953691242d96204a92de46851578592112a813f8492628142897562429b27a2690b8f931849fc2629b424eaa9050cf732c1931aba16ba4c45f8bf487564b142486daa8da498931ba93babcf47e27b09169c187f95d644d8ff5f5458355)
(k 7 11 0x15b152a132c5fab24f613551825fa94ac98247d2713b599c845952cb0fe27b43b4c7e12952129089dcf55fba84eda45ee125ecbde0e722928521ac1951b3a76d3952664eccbb4dd52a34b1f2a258c24546d2478952773d3fb054a19142ad2b108565c8442996544fe13b9e93cb48a1b2e43834db06ab1d))))
(br 82
(br 134
(k 8 12 0x6d1fd45106c128a4f81dd435560d0c8fa5aa4ce5112122728b4252225b452c248c255257caad0c26ebf27286c696957e161dd374528b1d608143398a9544b49a38aa4849398fa46b205513cee0eea925a4d0918da12609b46e831824d8aae1c96d7cfe5b12d424da07e218a76354a5ece95202a084ba85419ca221230b0fe44506a91254e6be1dd190b0839386d85a74910ee13506a912d47e168d9fc969112227f9389d246165149c895a2e7c9293553bd09185888a0d524b4ffa31b90b272912864b6167f0fe40511245062224d4baa6aabf)
(br 146
(k 8 11 0x4d848b325d274c689202404c16c9f488847a760223e8f1c52226c38c7c498ae49db24e52d3f9f4f33d28a5163a5044da3ec196860a3c135831dba89f91147e5aa928654916912ea4b63e0fe88cb4fa7911e57d439191f1b27d9c90b0b6a965b067a950fa0b67d45824cdc5b4d88587d54a2c305452da6cee12d3a91f3ba552e48c4712713a45d7c8e9193c42cc62748b2380570b31936751c52f8347ac412a492624f4e28aa5a7f3c83712b42c627f4e89548816d2a4e9fc10cfaba821b2ebe9709d1f6c28fa0d52bf)
(k 8 11 0x25a951424b49693a89286922229d80afc2669b50c33b5f93a3cba19f8581dd83334d975421093690948dd450ce44dc443a8591228f318771e5361348f974fec14acf42da4aceea9a2662366020e24d8533bcc449d83015889131b314057e1966ca4e0f2c18ac04ce8a89758251686b08cb366727d9e9394b515287450f2588cb2133948893aa3691975f60cf417583011226088fb04fe196266771fcbac14dd552b1d)))
(br 78
(br 138
(k 7 11 0x96c3549149c0adb571426d1fc349424da442ca021a492c7c8f8d51265c4706e9b2dd42404f208731936bb24e8088098c9bb4aac11f4dd4d2e17646b74ad642691f5b8b72442a96e6d50afca286923f49489410bac18688f0b29b8084289f3498c88885288d3450874d96f3307988a026d0795b9fc524d2914a82ca3d0b0871a66645a6c43add433d)
(k 8 12 0x654047d18d17e5980b6426eb9ac53927d262dcbc96f690862c87d58d7db32516232a8ccb49a4dcb70b1a4ce49f49a54494ca11958ced2a4c5191886518258a54ba102954f89544a144c5b22c843ac65d5093f106a4c8d5f11e20c7e5d126176590fd126052d524808bb41d9caa23cbb3aa1ca191e20e7e0831be04631f840636b749afe8a23cbb0405616cd7c9fa0d52bf9299f19d9c94196d64a4a8646d0b0a28bc1949504a0cb6ce4b51d2c3099e8499fc508ab40b644268691ace5424692888a96c84391edc8cc5de7d421522a6be60b644183743a84b3c447e2a52303fade3685afd2745127349330d3698083fadca9608959a493365020ea438d2a90358dd0eb7119a68ba555095f4649b48dd52b0d))
(br 134
(br 84
(k 8 12 0x4954d14d6cd8d0921258636b1e0ca0a9a406aa1d5a120cc6cce8b6728a84cf4202d90bb3d2d232aa6da5b21767a33a2ee44389c90ec6515828486ca03452125346cce6ea48d2d3068a37c08d911bc0a44c128a9ec44c60c193a37690a1acc8d7605d509d50128a84cf6ab9f161a28c1ba8b6a8271244ea446025642ec2488d167a9b0c1c0836d36d25361227b113065a4b44b67a5871b09aa89fda52d5664a4cc60cb44b543590c1969111432dc4c9c9ec26ea4d)
(k 7 11 0x609dc56d433be1c4389124ec13ba0c8ca7c608c18585364f150c12ee4ed92a88f24c13f7591aece2a12b24b8fe11f24a5c969fe1244496aec84a5cda1b40ba77a2a6c8487fa2a5d820134b6553ba6ca14446092b2ee131f48adc22cca84838a169706338a2db210938a169705138a2cda0d638dd48b424b382d26eea4589ece471849944594d84da522ab))
(k 7 11 0x23e0d65d47d0e124428aa50d825d3b96c3b8b28fa0c91a7c404ba4f616a114d1971da9847b2c9f9e8bf23e4e4b4144f223d0a11e632136948cf6161244ba4427a2d8e88726a1536ab1122e8912153e0468523a4753749a18889233b9fc2d90a9b35826a924ce7a2b2829b8f85dc7c368911b67b0929aa4959515099ea1542b7)))))))
(br 96
(br 90
(br 88
(k 7 11 0x50c4b93626c7b0ef2b5bd541ec3bd0d361dca984994b433ba6cb7aac044d89b32e86163c1dfc4add676404959384a8e48099625d2b8b99c641f4758ccb4244488b27b23a474b29323e1ecb2974a8489dc24cb660c913b8ce7d0cec58bdd4c8cabe77aaa3e7b4d824cfa9b48d2d25a4fd2db48ee24d4393c651f25)
(k 8 14 0x2aa4ce027d28226eaaad09ca478b57c69296fa23c9b56c948c94226d5b2d09b13749966024044d974a53e89b56c7424efa2055a42d254cd392472723220c114f69191d161a49c50d165a20226771a8d544ec2cab08d6fe93f647227e932cab7c5c663a20c9726745257271632322ed15072d2aa4cd19c5858d2b41cb49e13693a4c3da56b736c76ce20240712106610833f9de9a1fd5b5515a27448f16af9027dbea9b2509a408508218fc645fe33552e84156cb40ee5d3183bcad6e24c96c6d2b32c95997d91c95f237434b480895ade2b55b8811531a168625b1b4ad6e133c7925375525a75e6719c5c76b29502b68759aa9455749dcde0218bac903551193ed74aad34a98aad4c1d4b280d0d0baca4ead9291928b559685b8cba1d54236b7137439bc063b21))
(br 86
(k 7 11 0x48425b5f3f95549553592b65da1b2710e48421e869ed65372e25fcab238a92123c9088354a1e5aa125a197251372d3c89e9e4454f29bc941fd172d1c9254b41a442df65a29292cb6b28708ed0eaa5652792c849292796ac5020d27f528566a2870a8cf67611f3cc552dac9fc4567a86c9e46ab)
(br 82
(k 8 11 0x24f0d0654b4fa57e3a554a2cb61a9725a849712e323a2820e469b936778aa848e86c9f64a127419f42669bac87793a844b441c8cfb251364acabafc767a7912dac92d4545492d5bd1486c9e7a13b8acf465abe32d67a1c740ff159e9695561b2308f24b0b3a91f2cf0d11f2cf0d1be8c4d89ba8d55072d4b88587720c328912e9ed6f3d25a0f6b712791e7e7b0d50a5428b554aa5a4742d91d2ca6d234b64ab1)
(k 8 13 0x13d12346c91a868d96cfe205364f53713d47d072d5ba5c91a16159aac8c9bd349ca4627251a6842a3f234dcbb3d21299cb56ea1077ad94506e48899d14b69b5b888d1493967a29455205ba2cf4a29451c9459eaa6460d995a053d0918e506a912d25b3d25b67a292b8eadd2e514b2c9c84a8a516cb414b452450d27a4c24269b207b5baec5ba46cb45918938bb1568b658cdd42ee4616f694b6121072d176cf85bdfc8f26c8e8b3d50c344a84dac52d0955992d10b3358c652e2055606e27e6748a84405422852d48e7a8709b1367f202b74b8b716e9150a562a20c48e8aa1083a294920e5a093a2a0e32106bb23e7a872461c97612b8ca5b454748e945289452ecf454d9d2e24f452124ce8b414b424509091b2d14a2514bb3d1220bb190f602c8e8b7550a561a9d))))
(br 90
(br 130
(k 7 10 0xadd0c1de37370daa8852aee82184b14a85c55bb1943a2add43492b24b451449624e64325139a18bb4e51da8939272a917f10677a2add430d2721663a0fb39a28a193b85965264e54524b6d28a9d0ff1d5290b0ba7f063a1d84af9124e53b8590eb22728926e23689c690c99a724e68a8e9644e8a53ed856f01)
(k 8 14 0x9097eb7046e9b2b12a835fd2431a5dae8fb011029888dcae0216247d1232cc40b31b5b88dadf1b019bc74bb8b3b093958662514a2acd31809625649093a9f84aa7e364846d3fd0c16236db54d8daa4959698dade6e2724edd4ae8b74ed66462732125690d345b502204a2c0480dd57e22480a56b29da0c94959421fca9ac834a74478f6a127e0eb39bb88dce6c23924a49ec220c8f25d1c2025b49d9cc2eee2871b08f8dc9ec24744e943272ca045ee562564d11d3bcfe36b70838d8f695c8d7f0d1025f898d44a3a1a98aa44f9592fe570b17e184812ed2b8d2192b58c5dadc58e56255775124a51c25d7e4ad8d070b8f89c976a124e2ed6e3ecc4478fa4ac95632d))
(br 82
(k 8 12 0x12daca544b826a6eb7508a1143234dcf21fc4c8bb274acf455a5b1d0795b92d0fa9e9e4b126e42e5a954b8318fe894f423e88e465a49ca99ea5557252da9c8fa4b461151bfa3a4e53a9113996a5423e42dfcb1ada6d4b56ea1a488eac499a72184913f93954a54ad8851ec2ea0d76a19e93f4f48fcb450e7e28777286599ca44ad8974aac64a13258ec3372869d8a2a3a770b32fb433fdfe6f1b05463b43ba8a9bbcccac90b68d6fb18831953a287599ece60305)
(br 78
(k 8 13 0x1e4b1102ab4b4988b19296e5152b26280a4b1b102abaf93196afc4796e40547236b7206d22dc438d65d508bf4f438897aca7a2452b5fda4388ac97f974fe8e95a864610e5f93f02f562fc7fa347d0996c344044957fab2589ca4a80a2ea650c3dded5b9e8a928654d4c54cf4489514f4a8a7ab33887158c9eac339508e421a9e9c6a205145afc406669faae8685871285524bac88dacc23679599c44e446cf247acc9fafce343092ce5630b2a5260e22929e9c523713029fce64628480d6c43ad22fc970b202494ca5f87928450cfebf25c6d6f05)
(k 8 13 0x54448a3b3d11da882688eadd074948c3458d1d92ac44fee24864a1c427f6341a461aa90720faa2dc6468584fee33d5483ea6f7158c4348da7ee2b193d2470d5dd156ea106d4f5564b4969752342d420baa90aa2ee5d54a845597e4acac89ed1559b48f4a2995522122ee8a939c42b397a2aa543230a947d0950cb61a122086956738180aa443672a10a92a2a9d3602153519ed141f53d1424e6a30d5490915448c2c4f5225daa4bb59079a18fe8593f54a4c4fa72a88fe4e42c67a5161abb54c8e0a95)))))))))
(br 132
(br 106
(br 95
(br 67
(k 8 11 0x889234925407748d264e46b748d844a54910d6c99580dac96e9ad3ab7055608d94e84eadc6e93ac93684eb251620a693652aab25a11a4e84ea065a89a4857e5b6712e3c8d31dd2355103432871f6e9551132d0b23b902dd9892b151958a4d56871f1767786a948693182881325051320ff432588ad0e4e5b9d94143531968dd1414ae84830bb268912d809a7f44d2444b77564b2924a87f31a363e2172d089a6d0ca0a5b3112748c35b2ad)
(br 52
(k 8 12 0x51d3796db417d06275760f282a75221b44acb20dca35da7482a451209d5450217d40d4523054b55b4911b5dca2d8e9296a762af11122236c3459589128a8f0c6972cac09652259148d26862e2912c72d10bb8a434d8fb74b68512247dbe84ed25ba26f7d3244c848e7c48eb53adda68a8a640fe4ee166d44aa2ad0ddcc82174925ab485b7522aba760a1baa50bbb68e26ea744e88323db212c85a8c4e947cfc9d12ad96cc45b9a629369a1825d0eee1574313f11b4755d6e698d9526878b0b7a38d927349a1e7cbe0c955d7cafd0c94a5a8d14ad3b184ab649f92ba3cb42b45296e918dd264f0d)
(k 8 11 0x9b9ba9923e88a544e61a26495aa86ea744e95651a64972b222435b2830634e956c913228c5b8f84190448ec2716cab41470b10bc592c6ec441f69a2055a55cecb6374b72929892786a8cee29b1509d5352a286a0c8d4d56d243e8a0ab489a6cc458c4ac9ebe4c41ad5b4991c35b29114121755568bb24e9123c976e90b10b25e2ccf93140c9c9ba633b0bb8694552495c368214195c35824d9684feab0b0bba1a1642d43c592c2583f92f461feaa12cbb1ec7f63056d0e2a23431d0ca489b0baacee3e026a755d44d24aea5b312622af2b4c65a12244b4eaadd888abc3446a5a4a9456ee8c6e828e17d73785153a4bcaca1a4ebb318dc4aa6242dbb3b06e1f49d98c48a36a212aa4c36860894892c303498da565f5b8811844c5ba9185d54eea5)))
(br 130
(k 8 13 0x28c409fc0d351a4a5a7904fb7676a48dd1f4a998b4c6e826cb605d276632d096c2caf1f34a8d5a3646ecec6ec84429b3371a22b43ab764296c7ca88913a9632a41b4a9bc9d551274d21d49d42cc556c906eb4e761bb3b9086886f491bb3b0a2b76929da46460973f14991d0ca4ceca084b9f8dd9da44a1a5a264a1d2676870ee2f6c396c8343826906ad37a6e3e293434848f91f524977715347cff631bb3b0ada49065251f1a73b6ea442b4fe698ad375528705d1069d448a49bc8fa0d5a123490b669cedba9b98aec559374191f4c7164c51fb1931262831579891b9b8952b68648d1f4c7165f0d99b827496779882d6aba4cdd318fd8d2226252531b1c7c6ea7298d0d0e26e4dd0b490a29c66f2d1463b8b658c4e5589fd0d634ac7d36b7)
(br 144
(k 6 8 0x5d534858d39bcb40c92e8a8b26f71faaab46489b5b8bccee86322859d443a7655686bb12943ade3edd132374ad5b855ab4dd5d8ab374364ca25ad9abab59331)
(br 81
(k 8 12 0x12b2f936b7176081a4a24448c29510620d2ad15b823e9541add2f2d1554aa1a5250d59b4c968832561a0834692d5452ab76889b0d2810b6c549d96b455ac909b5b825506b713e12b4910e835d949136835ba365a08352a24a490d2464e950954ca92b36990d2b42452a6d15a26e6e49c9b4ad7c6889b2a4b7868989a440c7cd956a0d936716e256b6a3420c4da551abb1125fd4968858d066926d2ab79684194952a2425b2bb189193a5446a1ab369823427ef32d68868cb55b2b0348eb2d3655b311b20ad989a34796c359375)
(br 74
(k 8 13 0x1135551536b708726d6e57ca95d8256872c69b36add2f2d14918b525038757c4d8812950e835d98b524528d2370d32723649e868f8339b436d7c0fd128395a1c49e862249d9ba6d6edd096cac96c35765992d0b4cb656870a986c9d6ed3031a5d524f88327caf92d47f1a875d92d26c3465a4d54435abe9d5bb242eca6b26765064e1dc3b90a91516462928d1121226b0d6b72cecadd0ad376762b45db752231a8d2b43a8bb44b750f55322a4a222dc8f68888d548f06169acd4a183550699b46896d6e5d9ac5da3d0f2d9582c62250eb76e8bdcec5ba4647550d95d871344c11fc0dcd22f841c2d0f575bcb63e0b72f92393d248fce456ed2a490228e9b60cb61b75)
(k 7 10 0x26c344198d26b74989316cab4c1149858839584493156c2c64d6341cad2e26c3595f4d9c409a9795a0d920a926c34889111067754a25a625b635ec4c50625b6d55d5b0b29288c6c5495758eaa5a557969574b68b2b6eadca994595a1a12d4d92d41c344d93ad16492d29241c34296928969816d12a923e96ab5a128a8fa0c96d7c2255a11291528914ed25babb))))))
(br 110
(br 95
(br 82
(br 72
(k 8 13 0x50d55179a19325953b4aeeb451a749034d12594e343c280f659596fe30b4e93392aa49c3baca99089a1ab6924ac21c9351e868fa2672097286adb49579ccac2bb75858c59e42ca4e871f049a49435d43d93677279ee440aee2e7671a182ee7b3b9384e5129e965a615b494094358c576873b9b93d28a514e2517629913dae89e9a471c6ab454850d6785388711a5452cce41fd12b298d2ab459585ee770b50e3e28f0b50d2b07b9dc9e7b7526d0486a8a9e99f64449d0eca0771aaa4ba8cb24ed70baa8ab21c7b15d4f4e3432ba8d8590c281bac2e7621c18692690c2cb27a9369cc41b8875deaa4f5554683dacc043a7747c3e3579aa895e1e7a5969a4f11)
(k 8 14 0x20c9594365a5c5ba746488127a659c506a913a106cb5483baa420c4eec2989544ad0697548bb20d3a711924b832ec2c9548875d9846f4510ea2894a0511088cad07573c8102634383741934479a53a0b19ee575f50c584e28891d20d03690cb64d152e4908724cb255d064f46498464861b4c2d2e08143cec4eef72710f435d896a76610be92c5f65a76711064ae4e32687570875d91f41ded525b27a498ee6981e6527719f3ccf6aa4acbb2bec908932492224afcf4f231888a9095aa9521756144512bb2c2aab24c22165d9372af61d18dcd33890d0ee44d54b0c7488a8612692bb25a3cab5027f))
(br 100
(k 7 10 0x2c2a908710e21f0e5356d524d12230de436432e166d5598d5e49888b3d548b098498a453b450d91b4e25d61627a98d84bdd3498ce53a1b49d1261b52e4e9a55a2b73127a3b93d5d4d33b13d34b2c276629ec7d530522248838cb44594d48aadb214425c92585527116138a1c3652717d56919e891c445365a65682812453a95)
(k 8 12 0x2c64bb592b2b28a4ac2a92b2d0b1af6abcad0f1f41aa44b926237052aa31a550ead1121b5021fcd224d0b23485a5425846a4c859a67b054882c685cfe0a9115a5ac56971a6cfd22d927a4acbb0aa91a29392ecad10e914a81b8ad3688115a91a4d0e0a694e89108f4189c94432a0522cb24640848d23754a93b67c5b8bb919232df3e6b4c68a23e9114d8faee0a6954aac2d630d854127b3125a3a2dc9d2a50610b1c522ab048cf5569d157418ab2fe51e7a5748aa4459664f53a4f49142d534532830aa4389021c4d2ad4a81dd3b3118f23eb1d1e820ca831399eab662691525053156a1c1a67650d3b8f9479b86cc7c9ca7650ca98fcf72242c48cee06b2e9a4c2069b592c1acd25d9eaa4596169d98a460a99)))
(br 100
(br 91
(k 7 9 0x4e52113d27b7556a14389a2127afd653a49e7a952aa2a5279089d4a91b2624c4978b06b2ae6e98d8e0a7d086a565a4f50d10b7b2d83c90b3d9083fa2a6c26af221b2d13ad9a293d068a86daabd0e0a20aad04756c749585d5ee7b5f42891d0c868da9d2562e92b9ccf52a87)
(br 85
(k 8 12 0x859b32b2f34310a528a1a1452a0d3a5550d47c47e829cd0cea28a9d0584e343a2b641437fa284098ca29c5b39d141488a14e8631c5b3694ad644289d2c285a2831975859d4bea1522041476777b4d8ad157d591739086cb222a0994939362b53e2173b26d97694a8959fc528d11c55a491552393e9cd3421536cb43cf4c694d287852877511fa190bc6d54ea287752869521db2034aaa6d569d4489362fa9123a9b2788f2875543a14a6ad24f89b65a567b211962e6246773dbd84e4dad0cdc4ecc4217225356d626633d5489ec7d31858345619187536642276635b0c89d4a6b66431f0b0afe5591a3a55e63791a2c8a62322918ecf68705)
(br 93
(k 8 12 0x46a3c2ba843f8bbb2d2d2baa454a5657e7a12ad9145918df3ba1a7c3789ec44829bd421fc575484b04748e8624743d5b64afc449192327a6fa1ced3e911424182ba0cf250e0a127489fc572be9f4aa942d9064b55f2633b3b9052773d27b5f4f832d3b82cc45e55b9d97965d0c48890d6e2296893a9a0f29120a3baf9dcf4de9b123a18a1b65110d9a1a548daf93a23a4ad0c4187165d7d4a4b44ecc44b53b2ce65d6cf33d23a1849565d0d3612a58e8a90cb441c7d5287)
(k 7 12 0x10a5b22c93116870cac186ca1d16631934f52f0b27aa18752da429b0f258c8d17b9dcf52a2749dcf60a1167f2ae95a630b13b9e9b3435289ecac8d11622db29d84b22c4598d9743438458ff3d4da7c9094abc9451219bc14c21314d86b4798c5dd1e5708f319452ba949bb264582fa0c9dcdef6939e92156ca55e440a744d857c8294a83c592c95a1eae262a59697b9dcf53ea9))))
(br 101
(br 85
(k 8 13 0xfad32869b26421e164dab4699361d4364de2bedf3e4ac8596c24b4d0ea515a528a52b4e2069296f73b15a204a550a1e160b68710ea56983aa1c206aaa12b536851a6514b2ce4ca47c408ea9dcaed242c6894ad3136698d92ea75b4a56b2294b4c2cd308e9590be9331decd3a1827755bdc7e166b1366983aa94ca06a1c8ea6f15aa5b4a567a13755112ad90a44215222449e99d2a2637b13d33ce4224969ea7e0a10a216aa9102b2b77d25a7e42a9)
(k 8 13 0x8726c9192331936255392053169a4448891698a2d0caf87537d6d36a11053489b9092148aa44c536131a2a6ebe081828f29b01e4e24748cc612279414de9f02da0536514afa44e287a18791030528a255229f0812da8a5fc47131baa736748a1da6a50874a89b21697262a98294310a4b27b3b116918c65ee168709dcf6f60eb5b45a6d3e0872ddec4b93e2452622c6ca7c1165d926d26c95d0bbc3cf522873188715524da53743016eae87428a13652e21c9748c2d4aad))
(br 93
(k 8 12 0x21ce3452444394326d3f3b12ba0a6290cb4488952429b2424aa453e2556ea1091a48832869b0b642d9d0e1a43fa852a1bc874c444af298d260a4eca1848e1db50f249d791c968a1d1e577f0b65850a27d43679ea949d89c86fa69d54225452435c7d3ba1c14d2254536925a63e910554a93b24ea1d25225b4384293b4504da86867f0ba20a9ecc50a4ad970ef6d29a9cd7c48d0b43a493108795b4c5a78648e8b439da453e4f4a296993a541432daad2a8704a6d3432da8a9b5bb443393e048e8642dd6424aaad5a286ab2ea4a96ead438259692bf5923a47432be918fe46a842d295ac88521c959e850d0e0aab48843cf4989fca9905b191f4c50eb70634f97758cfe2ba6325491a250f43143ac8b32854150c9589b619ec9d4ad9)
(k 8 13 0x971571227564e86ab136272752153da19e426f634f93d4687f28ab1a44a513bb1a7e87050698289099c9154895a42277234a99d4208148e770504d9d4f24aa853e20a9112aa14c8429233b149b2a0a1222de1cae9427f9e9e44086f9d8911bc9f3487f50a554ad30a295456c1418656a512bab869248b6224da954b843aaa55414ad0c22b50e9501ee6f638287b4a92b2b50ea53f90526c95a1c3f89b20e0a12d0ea510e8285b0ff7b9eab4958833089f26d12183a3aaa95dee7a954294321cb28c27d030a55213e861cf23f87fa2954256673fa54132a496e568543a8420d2a25521414fa09b451455093251c5f3699c4c6168d82ad149595a0d0ea910e3c8ab42843a5c509e4438f20d28342926ae124a91056890523a8712a168a20a43a1428487309e4b61062871dcf97c4aa0b63031cac96873fa95a6b7)))))
(br 100
(br 134
(br 74
(br 147
(k 5 7 0x60cf49588b2ad2757183af9155a69a5ce7aa11699eb644093913d9ce85424f5832d)
(k 8 13 0x286cb0aada465cfe871f01b6ab1fa1a373905670743a2959a0c8c9c850850c56ab3951541958a11f4a5968a0c545563e17e51caebe7f17649956a91534ae5ad31bd8c5f9233644f6871f558a3256bf1a6abb1849aa427a6b3895224da6ab13a274918a92dba8b5aac5eeb32b9eadc45aae48db220495b065abfc593913db4d845353955ac2810bf52b0450e562de3e6ca473e5f2ea28722284bab070215559a288ad548a8ae5ed0759a08508afb07028ed0caa83ab4d974513b4195860dd4ba9425d58345169516b257eaf41968710e209b2b2ae65a3f430fdfc22a6360e56772e632d5795850d55673065b539c8ab32cbb161bdb428ed0d5b11f4b4de2c39faccae7a871829c89ea3739658a1d05558f85c6a6711025153d60dac0ff5360dd65a9b))
(br 82
(k 8 13 0x2b62a7119632e3a4b42379760b2ebe57d270cb5d91560b4d06286cb2878513454e8496ab62b5975f13965c745ee824b68a2ad459ca0eb2870ada08c8ce4ad87165d7662141d29c6c215b96a7c5165abb1315495a286abd0582cb2e8bb366cb0d365d7c32ee68fdec159d1d5d062832dbf89765cac93ac2abd6c698a147efead95f474698e26d65d0d0f3d12741841a6d963453909e811cdb3d43b2da671558636c25752d25b453a8bccc54105a34d867a71548aaa721b67ad112757f464f9c55aa303065b5f2ae3065b27418aab0448830b04fa26aa596bf)
(k 8 11 0x5d92dbc896aec8f9967b5512b247616c8d10ba60a0c3a9c65b4508723e96a6d7613e256a338a0c1b4c141887204e2a15b850a457f15091b645b4db2d2f82fe46afd5c608a1c4cb5060bf26db460d6c2694249d0e25abb2ad36838aa741e67a1533d65843a4e364cb98d7cb895b98cb54611fa09833d0f21e67a20441a848fa6d461469b659d6aa177af92ba18ab93cf4b197193a8c4b68216c8f9fe7a32d469b2824f4e22fd1b0b4ade3e96caefe27eb64e42b8db4365a1e2aad)))
(br 130
(br 152
(k 8 12 0x54d44588b1509510cab13ed34675632d2f2b097b55cabb2ca68a8aa6af5baacf4516a257d5715765b4e5a55c2b72d516d65e6af9d157ad8c6d5d97610c8d4d06145a99c4616a75765ce67aa509155eb6077a6a466e1235f2bf372ae48a0d429d1539088510ea90969b5193d2a7211378fa76a31539097551f14ca0a951a4c5d5462c4a98975190b2c408f2549a162c7a2d76336c7ca9851d1c7f2db68ab1525d4a8cf4e39109f0e287458368d2439c4a197d576d0baa8ea227a17c8351d44fe0becda8d535b02fa2ee64f425d44e209727cf228ed66954b2eaead)
(br 158
(k 8 13 0xd92ee4ddcc548cb4dd6c5855dbd8db3b0adbc84dc2d3b50856e341c54a57d0b5690ba3d5c5b55a2cdfda32d0576c283bd80af7f42e25525dc26ef6c6a0ea232c5f957658cb25ddc9f85d2ac4b906cbab8a8a0d47173d089141d5f3e1965b1577bc597c568a8d4d3f41a6e165b4a8959d0dfc0ab369c50a10e6d2a2329752b910a9085b4969bd991abaac62eb262ed787bf86daab2e86584ad5745a52a216a1da4578b0659c516389c8da6862c369859b6771f1b22ac32d56d32f69bb9815b6b585563f937518f93916d272952fdec216a209bbfada4ad46f71f364b08d10714ad868a22a429c45692a42decd9095c7d16a2cba19612c3690b4d552a514b13eb4cb0d0c2e8abbd88a90aad1152f28556e44e22c2a508551ab59628b6b5a56f2862daf39f0de4f8be13eb12aefe13a6bd0b7916e3f7b4ad46771d)
(k 8 12 0x5aedb4723ab082b5568304ddee3a95aa8a6d54544e228c7e21669bbab6db3f24215a4552b55312b095a2b43fa55a3518ececc4a9a2f71f2c6b0989586a33b8e939484576aeb6d85420bad45398ee0d570cb3c979242b136858aa321429518ad544563e2a32191db55a2a39111ba6856d459110e4f96332b51c8a5414b4512a56d4546cb8ecec21eaa516db2368d0c475361631d8f91d9d86d2427d0fe5589b5bd854226c90c7d3b0a8c849f611779082ae3e65ddc96d8cd24541fcb5376d568a89c49b0ca52aacb18854dadc2a33b63423d4cfe50c969519d9fc3f8f29b51ab5a337)))
(br 138
(br 86
(k 8 13 0x50c3491f50d364ad4343d9c95a865443f8969fd37679ba8c9c891d667e54491957afa1e564e4d12461556b38aa751a1850e7232ea212ecea30d151a6e6f6d0495183fafd821b5422048fad23fa544dcb3c7cdea34d9394ed2b08128eea2af410fec15f8c1506b34343d549b87f28c8f9e40ae5951a16a210a710711fd2a1c44990a7f51925a242cab17b3fafd8232cbf508c10fe4ec95518b4c746b08eda6d61245952a8d0b5121642e769b84fcb485af937a889ddfc1fd463ab5b2bb4b442762ea8c9f32eff41348958aced54b69065caf22a12ae476f6938abafb0432cb72d85ba1417d567fbd842885499c4af9567f51b4450e3e93d050e0e3412f6d1196214c1bd96c1d5a247ef64ed3e7f071284d1438689249d37a8d373d)
(k 8 15 0x30446afc4def69c8ab2dc559a4da2ac871769b41828b5d11ad95d9743b89da827136afd4b3d14248a9a196bf0c1bddd63a50c46a1c644c8d46771d10b9dcb65609b5bd9c1fc8d52afe6e16e6d16e2f7534da0ca8891429821829b65860a957b2a2a32ec763e091b9831cad3b42d2ea50492750e222872a2446aaafe7c7e57cd62bf1124f416caec2a2a09c51124a9a4753e0715290b04f7b48cec69a1c9b658912a27128672ab1114d8714459f1f91f4b81435995a1c9b35adc4b8a14381fa1c8fadd360fe4be44388a136723592837507a0ea3d6587f5ccd919669a5cbb7952b067a9515f20ece26e7a2855625c0da710af9b4e2979ea8d4a13a8747c8ed0c21c7e57cd73d2720718ea9a6da1857e726b071518f24393632d2f9d19632d2f699eaac1765aba89ccad3750ece26ccf8fc26e72971366b9eadd2ad1))
(br 142
(k 8 14 0x14523e9da544fa720ab9bd0f0aa2b446084883595dd4c158865d44a2ac27119621471cea72b109e32e56155b4a8acb69b04658f21b45ed699d8db45b09221b491588930be49e7582959e819743439475910e1b54634c18a46e73d12e4dccb11f298cb4b68a7151ac5a2a528619649d519dda67a1829d4f70a169a8a14276c28115151b44bd93b4aed28728660e3e5ee7a9b095add434393750d3d4de149da8618349d519dda67b754a8216d7695d436969baac4216b257ed2c12d20599ea877538d841c4954f4fe2a221d625527a6d51b454a25aa313b4868610a8195d445fe7e9da5614690a6e6e0a3a8ded21a1ac42a25d0da42dee3e5452108524a6d96305519dcf6aaad)
(k 8 12 0x4e54127265cf426d033114d5f66256cbf95fada7ccb9e8abcc4908ad989abc2c43d7e573dc2a1447f2a47f0a1c4d121c46a3d3732a46c7eda34465916870d654e3e9b9ea549b8a326e622b67f2b656d1a8706f0fe9fada6e7a4c41bd365fc565a298a8f3e56541c68c590a5f185bcaeb3babcf6162b7311752e92b9ccf64ea52429881b57551b46f2484c4cc4ea16995add0b24251a6d62098a425f2d9579d890e0d370b2ae14bb95e559688cfcad5798d7e7b55)))))
(br 96
(br 134
(br 95
(k 8 12 0x14929241a34548a943a5450c8ac9e9250e7a2854314940c555a21c6c9265f0ca8aa0d1aab27a52483a282fa462a0938dd253a1ec9118949e5a4897c959558da1d2ab728624f4991848d5621d278dd24cbaf8a4c9c24f49b1d7c12355d24cbaf877462dd2711ba4d7c1955f504de2accbb9d0c525565492b5b88757cc5ac741a18952c624e374993f5ca4a5a5252bafe8c6e32c832f6b72c62364d29296a0ccb2594932c659f50f5f02ee4715a4843aed2a1264790e6365d0eaa09e9024bcae5a830839597620d2650a5448d435d82ee872349e3749093259432f895d7c57e575718324c3292f3f4343b2da6a5)
(k 7 10 0x5ed57093927bfcad6f2d1394ac5092b41e444190a25d437f23aa1a56cb52b4c4ad6e17695ade5a22a8319626e92142432369341a95a614a0db438fa56ab0cbaf927ad852aacb795cb42ed2b5b89ccb51d1974312e4b4cbcfcad4ad39ea1c25620cbb96b4c9694312f2b69cf54a4ac4dcb42ed0f2312b273276989b0bb43cae5b670bb10f2b96893aec2ed0f2b69cf56e95))
(br 138
(k 8 13 0x9b90b49e5a19f3e9fc889434569a94528cb143aa94332d23a4aad5a16f2d1a2d3b391f2845696e191559979f52cb42e67d8e9493f91da2b4e7a870bea667220c772aea29654a27aab2561c4b748d24235225d92d0912e87124e7b26cf4b2a550849d268107148a3442c50542714882d893469fcc616d02a556afc48d662ab3d1619e9f5421328e99c2f93d93a0c42c34cff2b3385ecb72b418d35da1c96a6c2aaa09352e5242d89b555f82ede42ecf542915b8bb246282c6d2446d557ead046afc4eef6a2b4eab1d049204445399be7d57aa88d21646b649c9fe932d0374ec46d557e698444939125a25b8325a7fc8d642ab4132dd4aa9a667c47cff6b96a6f792e896aee33e87afafca2b4e7242c43a8ad365cf54a95)
(k 7 12 0x12abf2aa8d09343810f7595cf50a55eaaab246256bf58c95a1cfe4f5361622c657493069585f9ff1a2febab0aababcf616163490fa6547f5f9773d93a949e9a257ca1afc2cb699d96965b4c96869da67a4b4516bea1afcb2a5a4dc5d595265953d65b4eaa95095cb50e4b45953daab4d2ad15285891b4304dd5562ab08d5283f8cb90d0eaabf25693cb55b1d)))
(br 104
(br 130
(br 88
(k 7 10 0x4ec34cb7a6aec5da341b6629e89f2ee5a850ab4b88f9c5462eca3a8cf209699616a33699925a6514612e714996f5742ab43a9760db4d1c51a32ca314649087519b55a9b012d65a1cdaad51816f5f988abcc65a9ea7c2de7aad429f42869f389571b55a0e242c9b36ab5461499ea7c9e846da4a32790b16ccbabab50aa5)
(br 91
(k 7 13 0xa511f9e88398a44858bdc2d1ba397b16fa48b3b9c6e6e4b4bda374715a5285b46d233fc597c28f2d8fa62142ab2e71b9b9555240d938e24ad5597323a56d2637374c5224c45eed623b498d9573752d8c56a5a4c68e4c6c69191d2933115a5dc8e868727e254a4cfc2ccc410a89112b325aa4a8b83b5cdec652636645490b0a563f3d16da4cc44763e28d45a4cde869b)
(k 8 12 0x216570ae4913d8aa864f4da10e6d4da5c5c4e24da14123a1da497249432630b51a7c3a896c8d3e8e850d0e23f3b50ca1b4d471d5288f9254326c9b83ccee3e21d3ba19312772d85a8d5aab024d234b9c5222464905b239fc093a8cdf2291a455a1f49ea4410a5253d38ced228d01a52f3ba189d9a49ea6cfe4ed46ad4f84555b4909eab51d0ad47677438a8bfced49699fc1fd562ae8669a44b5ab62b51d9d856a3b3ba192d143bfa933b69a8d4ab31a61fd5a276259a491a1d1a2629ea444f49a8d123a1a553ebb)))
(k 8 13 0x4a417e16b12522dccb42e7a13617e16a3589544f56e146ada1d628516e2e91a9e90b8f86b47d3627a8fadcd295162196872c52e10e4aadcfe032dd50e525630b1632751a9459851a956e0ad4e686a558856846a8d4b5915f52cf5562da2ab63afcdc294e2568b1d7c56aded624ea5bacae5a4f4950ca96a8c4ae5ab712d34acc51ac5a71d16e6991d11d5bd0c439762e3495ba3f2d03696d4bcb49b94da1b4d6f674a842f3eb182ad5a52dd6929dcac27d6e2dcb350d4ad30a559820e5aa55b8b32564dadecf375184daacb30a54dadc10f2b5b859a944e75626ed614b39a9add42274ad196aa8cb95a72a555cb45b83aa5c4773e4badcb352b4e7b150bb938852fea52b4429272d28adfd5a10e51dfd4b2b5b820d6f45918bb10a4b68ab7038a1d4659893a8c20e56875ba95a70d))
(k 8 12 0x86a5447a16a511d82ac43c92212b230acc3647433882ad4610ea34bcb616ad13d56849e7aa550808d4394b4956d642ad2a5650f0d9184aaac2348a92aab56a1c2b69214243cf4bacc6be0a19eab51193a965a16e27648a9495a884ee3aa514aa129a95a1d2452820d4a5d4b52b3d82aec2c3154c852522a1828246922ee7b051330d4a899123452548690da2c74095a6a46929ec153a242712c50d26e50d374f6c2508236c2712850e26e795042f8b28d2822e966b70b30cb69a4836d26829948c555abf))))))
(br 142
(br 77
(br 100
(br 157
(br 93
(k 8 12 0x8d27427546770916e9055a87f52a7c10580a168a5a8774898ca18428e51516387b39670b5a18a19549ce36cf873b859e2a9524296b743ba941ba799ca5a23e958ae1d0e5b13113a4743877055484ee87a1b4c909432df1f978cb376ce556ee05ac16863520a8f47c5b4a3ba955829052632fc59058fcfc4e819b2d6a2750247c65d9cc61542b18c6e96cee27c387704eddcef43698a51c41a38f5a94acb08acf5054e8775a8b091d4b011553c94548b775e6f)
(br 85
(k 8 13 0x2668117c9f0b52760305484514b549ac48ca862f89d466ce24e3ead4b6d9c2d85b108913188cdbd3337dd5622de5f1555a4beb38dd33979434c64215dcab57431438ab4cd59a73f03792e1b9e49d3582384edfc4e6f04e9f84e89efe5f27dec9893147ef68ccce0b8b14a5693a13b3323f7bd787924285274ca1e43fa76da25ea5275a655497c7caa868dee0b438aa1ca28a8da6de5a4b4aaa61ee751bd8ad2eadd9097315ab991e4e11e556ff013746ee444e9ba471220877542a7c04333a550a3752260b2e673d)
(k 8 14 0x6f25c9e8934ab4c0c6273754fd3346cde17b37ae7754fa45ba07d255a6c1528378ef4513d21ceea34eac425d8224d0a09793c47b9a6e854f80ff159e8727913d34a741e4853f88f4ea1d46ad0b1928851f6320fb9d07d82d0c305622965f558082c6aa19c5fa1b4c63033dfda65166e9f2665186f1f48f16d623443030568d262a181a4945b090528b37aed0c97d5603d91a61f4de1bcc6495014fe94725ed1b25caaa36027bf93ef66f0be5fc4b3b82c45893b451583bac4b7bb07dbf8ee4075e1393cded31254070e2550137893162770913ba034569a7f16b5)))
(br 101
(br 153
(k 7 12 0x2ec59c58e94723067a59d766f082a5e8dd7d773792c4b6bed591fbd91f27babbb88febc5d9315ab4f1647c60eac608b12eda78b43d4c4892d5d819d22b106152962c116225472c5ad4bb8a54b48107616a310655a954360aa8d21aa537702969df5ebb37dac5a90a151d39b76fdc7bddcc634fa12a6742eae7a304850af8b64d42ead0e12c8c99437895214b527cfd2d30443b4f16ab)
(br 141
(k 7 11 0x51d431c9766f06610a3514a612863343e0c0c2a52b5820dc1b9bc2c4b2675aa4cb9808e2c49f8baacfd37bd8489bc1bd6b050de1226f13ac487af8c12d458a8a909155456b950b16e9455286f5a984aa95d2bf4592a6e8da198c0b580cbebe10f5fc18bb0a89a56b050adc1c86864b)
(br 161
(k 8 11 0xb527a9bd144a94670d6a2244fac53d20b15a2ce416a6f1c9db4385a8e46ecf6d616a394f480a7bc727a2d4ee43f6f561bb3d1a645a1c45860917558acbf1721082eb4b9eddaba8a6e03054a8769dcd370670c67d5ac16724dd3d1a6304b5a2f3a21c932ea1398ee7db0586aa6f5ce7b8b90dec16b5fd589bd348ca0359bd85ad3451a4254473a50a337aec48897a2cf6d62c4a30e53d1515a8d34be8a2a2b551dac9e9bfc19477bbb85dd6b588e53d2d72f1194deb237f7baae0fb6162b527b45173aac844556aa2827ee75590cbf173f)
(k 8 12 0x60d2d2629eaef511455287d5a8a2d562a27a952aab590b4ca293d4a8d32445dad5622b2baad546176b5484bcb065167a16abe9be5f5f1623b9562d45a93cded3c5cfc5467a4dd31908988e53d5fd379c93709bdae7f1fbb85597c6983e9125b5a82ab74b50c665489bc2c45f318baac458ce5213791c254b6255392ff2137a5c16247319560c14198c4896aab2f89c890a0e7e4713dbf89cde4f22a2e73d90a1f177b))))
(br 143
(k 8 11 0x17b12fb6cb45fea24958b5aeda2d3914dca8dfd25bdcfc5a8568feaacf6f69c89d306950b6d562a2a26560d237b33a32b0662cbbaca0ab505ac6495b596b5ba8e7f43025563695a85aac5820b6d853b699c8296721056b6d9695131ab496a122609045471379aaa54a8ab44a949544ad388a352b462b6315182905297224648cc1454553bdcf45296b91418aaa7a27a86a4515c8da45562a9c9554f6a2654a8b3a0ab7232bdcf66f33)
(br 150
(k 6 8 0x5e50516d68d9d2113a2cebb0956094958e2d6a2d44e9375ae640b14ad556ad399c649b8b56984ea8cb554edb31)
(br 164
(k 8 13 0xa2cf4455514341debea887746115c5d7ca2435a632f77b7ce43068f9284965f690d3c1ce54586c9c4542d4a3c18b530a9182ec41dcc0ac221cef9b5af07459c8bb2f28ae2c2ded6a318315197e96d65d98345716b50ceaf32fb592fc5d167e1466958b5adcc575515a866f0e69e0e8b1993d0c09d456d339b3915ac9454548aaa3398282d54582cfcb3c9d0a09d2456e3904eac5468710dd2dac5893f4f96f8b10d4c5439ca4e5ad830de2596ad39faecee13f4e60a4174b6b0a3c1672938d3245835642ad220d6370ad8693d6b059fe2d276316a5b95917691318a290d5ab4c2df165da46d6176870f25a8b59fa7f0610f594152f0b5978b52456f6b0b54fd3f830b512b45aca0a6342852ad44de2a4bc41e2d22b705293b395892f0be414b11ce949f8bf8b5ab4d271b)
(k 8 14 0x15649ca8ace2d4beab2deac5d53d9f90d9c931556424e46bc9088123c5e4f9fe2c6092290cf44867a9ca1d577b0b65ec2da633958848de4bf8be5b558338e42f8ef8b2fe5ed8b2f96d6ad305bc5893c0417da627ed31cdac0ee41698b723c4fd2a5f2de2d6a2ac0bf165b12a0c180e2d6ad3908792c4651011b9bf1c8308df16b52a28a8ab0b54ab4e729396c5a9821bc67e1b1e1bb3d27e2444fdb0dd478bf8bbaa4f21bdd0c51ef64e53fc5817d578b488809bc5f22aa389cefc737b27e93877138a3c9ca3ce427a8e17e5f3f20e2d6b630a88d56a16c3054a4e53ab11a22f93e4dc4ad0c722aa5f0bf43c5ad5a621497ad44fd0a16f5e4f13a16d6a65083c5a456f1b))))))
(br 96
(br 105
(k 8 13 0x127558081a83699e8693101aa893a19bd2ab5037c94953b837d142ca596bb458cd0d260ee591f41e4199dcb202e9660219d2a77a1860e4a592e2144db013ea4c079809b4b24a82aa77809642b31b3ba56864646467f25036845213b8908459649c4ed3f20a8a7749c04fa6f5aac44f65e43424c9624cb2872c53a2bb592422f8428f236964ce93058e2c589b4aa0933c9641b5627dae9bd6aab24a11c4bdfc4ecf39d9e849a544eef65d5459f86892acb99cf4165628dc96aa0cb3784f4df45148934ccf20fa6f5a96465865b46aa4ba18971264e53341dcc46d0609623e5ca1a365fa484765c872aa5f65cbe1aa5)
(k 8 13 0x13f4cc16e7e8da6634446d4a5bc04ba12624ec73f27cbc3d84bee25d8a91522a610b641a4d6e9512a6586cd6f3f59424cb2cb80c84aead22463624d1f09137b2d2a05b5ba4c1ecda23c9309f4357cfacb80ac437abe5294917b4ac7d6e0deb123eb7037a55622022f2f66709312b1f1c84aa1433a4ee3c35b88c6892f5ba956a162b52b48fadc230910f315569c427b153ca9557371a22d499d5459ec749a88c4d54d129222ab1a96ab5f9bcb432e66a293d1c50a1ec47e66b74a83887b4badc126915892d24c8527aad3a2678b2ac2c858e7e9393d564fc7d1634cc53735756f2f0f62156b0f66d0f648e2d6e95125404fa244cb4a82938b488ae9dcf6b70f6cb2cac56b19))
(br 104
(br 90
(br 88
(k 8 11 0xcc8f79d60ca9a7226f999994d16e52d4c9bc6e5a0dea59d96c4a8d3c784734eea57c9f0c28db167bac89f5289f13c2c8554f9ecba882cef1eacb4cde4b4379ac5d53996db496859cea024b6367b5b9dc19d374b41ca8e52c6cc61a617ef73b0592785d33cccf607d69e742ee772d143b9a8eac98f9796b28f531773bbacfc3196d0eed39dc6cdecb24e9fa8a4053b26f831ecbf8be0fb8d514eed32c8ba8d4529853e2748d05d3c93a5151a3924e5cd2703913ef73fa188fdec98daec61bd3712a46b4e377124ea2a720837549ea62aec626ecb0f2d38d9b4ce93)
(br 82
(k 7 11 0x32c9d273310690f661d8841e750199dcc4e915544d227f754e49ccc41dcea58d3f73203330fe08e4e8a4113bec4c25d11a3aaa224a2246b7f0bb5324961494b69015273a92974c3051068f85d6ab6b9683ba74164da61378164c27725a9d8b2419a4f6a3)
(k 8 11 0x5d42f8cf05033cce0acb02de2e5a2670565d64256a618b96d4eb241430a55964b4baa2b4354c5d65e22b4582dac15b51b8b1759349bc4e498dc4ce2ce2864fba99d2a2c65f127379632f8dc05773b18b1dd6d6679792d11e23c751b97533cfe0a930462a32f51e765ad4d263759683c954b2a0359061b8861c588f5d9bc82ab24eeea5d3b9390f33f4ec4a88d82f0d0d0489845906a4f379060ba7b1ba4a8d5a77549a7c4e5153c922454d21acb3ada692aabaccc46ee33714616e0b319692f17f2fa4bb724a24a593d84a88e2b9d8f8279e4671af067bdcfcf25b03ce2cb6566f7530594184b60a679b9272da48dd5576326e9684aa0b51b9c6d26b7)))
(k 8 14 0x25416e1aa35768d805d468e2b7bf92b1f99c149d0a4a360a20ab32edba2c42cb1958a4d3b450b73c8499e55613a796993b24c24d665da45bb3902dccd5a09bcc666ad8292a2acbb026a9495b3a0a5d830a9546b715a2b4bb4a8a6a5451ab60a2b456a5d4ab1368bb137529330fd2ab14ecb45b85b9e55616e55cde5a0a1a7d2abb0a352acda62ec70c4628c9138adc38849add1b48855dac8fadcf2ad15a598a35ba960b15))
(k 8 15 0x2626928a8513b3caec9c922244ee9689c86f9d9dd2d5dac44a89dc84954f8406ea99a724ee429f3c8988ea94cbd3212a6f0fa368909ed3e9316b3d87d555313793b1221f6778f2aa98dd5267758ad421d562ee8a242852429156837aec50e0a1a66f256aa96830f6154da721459b45682b409e3137a5e35a1de6ea0aadd6f3434a8d346c28925254de8b089a187598dd67250d39273872ea1bf1f3f2a611c6322d1b4709de3cde4dc1f4eed32ab4349c6e8a9158827c84952949092a91262a292a9909dc6c673784ed2133a5b8708f3a8fb3f0610d4df1b318672a68d87d98991a39bcda1a73b17669849b4e773f0df330de1bd3734d271b3bac56acb))))
(br 67
(br 100
(br 157
(br 140
(k 5 7 0x1512cf45163586a217faa8abb3d8e8b332aa32d0a1635d68b831fd2b2d)
(k 8 14 0x56aab152d32d12a4047d47d4a15b3d1470147a5a2f460ab4b9963c7969517061965316ef62fd832ea8dddcc6a5aa8a2cf51b11e4be3f154b410b79528294bd23a8d1f0538882d8c2ef315597c9eafcaaa5b2b04fac29ec152dbc85ee2b3daadfcaa858f22b6a9abfc560b1f3fd44244a998e722551b0ad31dd64208da3ea3390ad8094968855a440877755a8ea31515a2b5a228c449519caad4a2544a97f775d9fc27d5a5f852e6c4eafc12a80a949d8ae1d7663828c12ee5d6ff4504ab054a568c14051a09fcf851d46f6ad1516a63e89112bf3fc56ab4302ead1bca265a2b48f042a3d5a2c3515291c5367a3069ea3e4b7b1af47ce6d327105a184eaacfa13abb3b82ed3e1c546bd05f988c128a853ea959613ebd0b665ac49c89365aac659435d9dc1625b499435597d2ad3))
(br 141
(br 73
(k 6 8 0x167356b4adcd316e5fda7472e6b38b196f0d4b57e69c9c2c490ab4c605f2ddcc975b8350a56e92d275f89397d7f06158b2da743)
(k 8 14 0x112bb196ad17a225762f57ea5065d7d5a20cd317f308e2828cb20ecf5f5ea7c96865b75620955b9ac98a1abb4e93950c46b2c32f69234d6b7568a189da3af452a862aaad05ba192bafa951acb0b391c44a353a2cf2750ca1d1c23d7d4abb176d309d25576254979694aa742352a973589741adc361235f18144adc2f512bb09d5b996ad0895d8bd5fa94979b24a1772758c32d1a9392f86a4b5fa281ba91468bf3fd7c167a2f1c4685151abf13e2ebf2f13a45852d9cb389d7727a4817f9f9592b4b6be8d05edfe4ad31165dc9e8e5cc116cbcf94592d545164a0cad853abd32c38b66735fa1e0c5b856a7d0a22458a7c95cc65a2b41bc4752906bb0914eaddb22a35f25615aafcaea269d1c11cc152848b75055884e6fe8b56d0d9663))
(br 149
(k 7 10 0x20c51e6ca290d608c158d2b811a614a91a88afd4cab71d82cb155a8c7c2ac9ec35825856710da3da68a5a55151693271962a7551135f5e860d7ccb15568af4b213e9509f5689f4ad245696734ed2cb4295129aa1d8c56da63f15185a39535a447f06a3a48b1e0cc5b3a58ef35959e8a5a4af844aaec7592d298915516a367a686ac98d8ebf4d326c1d1c8a94699868e068a892ce5b498b4d19cfb2eeb2d)
(br 153
(k 7 11 0xa53651f0c1528bd27460a97468325a2c4838fa5452c045b90d4652a0d6b4a448c8435ba0c5fe8641575a89c6e611cb7115569c5b2968a8c14455055e94b912325ba0c21ab7b4a563eab0a32b42cf3d50d0aa5af95f2bf7723e4f50d27b77afa342c546d3a985e9541945192c673068608552cc4246637708515497bb9735edabaff1ea2711774a8a9a948e65d7dbfb4d56cb)
(br 161
(k 8 12 0x272930366732156882ce562bf12156a7c2c4bd4a8aaa8d5b7b10144844b56a3c889f04fd452b7b9e8d33645567abd9086ae93050e2698cfdcd7a6ccf457e924f56d526ef15091b1c7e723646c89ca55a77329213dbdd157b1993aac167a2c664e3748a9770df15af9de7228d4d243471454e9464b2bf8311257d3a51d4c449674a87147aad7a112ab0dd4497f0508929445b76735f6c84acf5554e63ebb28a5441479ba89835534f3e1a6d156434dabcf9052ef55bdd467a11682ac45567aad1160b145e1c15a5b97e7eaa8d17a4ab4e423649f2ef8911651e7c82dec242b114a5f0be5fddd16254a55d84a94abb0ad294be8bcf867147b9a2c5dc16f6630715285b4a82db8f73bdb4e72cb)
(k 8 15 0x49c2b53e12749ac57f8b10d938979dd970274a51da24de4b52f49d076747c4a88327286a553a0bdb3a0d46330bf23e894e8770913ba254a4bcd8d34b52f14986c9f06bb08fce65e5264eab0a55e9462be4364ebfc592d4e49e8d92debd9ca5a47c44a73ab23f7ba89fc4997a3e8bddfc9ca1a5f4ab4c4b6ce4e6e68f847d1286cbd39d5898ce6f64b539b1869ce716b729214aa2de64a514a2de61b2755886e6c5f91f8b04062b872739faf898e7ea24364f67131435564c495b3855b657fab2624c73a28c98a95b249c2944e2558249cd3bbce692969dc978a6a265b1f5d93925a0a598ce6bea2e7c2db9f96a34435319c8214915e92aab0c124498dee72a5c593d4852dcfb4d9753))))))
(br 110
(br 144
(k 7 10 0x5bdd422e8646d6ebf08b0ceaba1b2c9d882b4e629e8bf17e93364605221a617cbae2d2255aa94728e8b82b2e86b112734e76414b79888f13e5592a27d0b751595d961161c3dd68f05147c3af65eeee322bca44c195a126d3b0ac489cfd5686bd)
(k 8 16 0x15f16214b5f5d8b15fd0ca3931a1adc5e96e2931b286750b148c957e0b1406d2ad2aca55dc9c698d39d82aaec2aaaca55e90a6c8286bb6c893abe11c5e6eb67a1aec4ee4e5c686bf48a9422424b5569b2d22b18dd145e91f588b70b734d63692d8b7368a52b4584e268af4fe2863aab40b732d95255685b9854b31055ba825d56b72eec6d109f295762956d1c516b16c8b397ed92f45e93d435764357f270526a6a586882af4b10a9af5061657ea598b4c5d68e17fa5b285286f5c49534d6234d56cb0a527cab3882da55a6bd15622ce20b6a569afee64f547af8264c6ad1052ad5a52afc32d4abbbed0d23390a55d94d12f52aeea617e5b8fe791756897f2d375589b6562f4a2a9ab18c84e6a67f0a55bb66632d))
(br 94
(br 105
(k 8 12 0x8cac451848ac526ac9dc1b4aaa1562126ab27a96a95827d035a87338c9513061a416627113952899a73314e84f4fa27a7986a958209ca8e1a590594154a71488414e331465328301c672790e2915282ca453a08d9ec4f471226f0b248a4d62bf0c227d0a0c33d9093d06f24e8a8518b35a869d588594a2b2eaa4e88dd552d52a4c528eebb2363d976b76095151521085496aa23751484c8a4a5169339a19452a2c0ce61b0521a5fca8ede671948a54287458c8c15161a0b37520b8d12a9d09ec151948d1455899294955bb066628e2aee6799c8a516eb9949aa9e465a665de7657d49287512a7619ec162a5345669a5e6eb2b4c65ad1)
(br 140
(k 7 9 0x15495a8a442cb511569da2b442553a5b9672dc50ecb5955b0420cb74c93a5fc9da28aca459613abb176b70e2644cb2596eab60ccc42885388b2aaccb609334ee5e1838b159b1ace16e7b1824ba3cac59cbfa3cee9b2d)
(br 130
(k 8 13 0x276a32b22669168aac4c522bf0615188f42b2c2583c8973b5185190a6f65856a2d7e58ca30ce5fec61e547895942a268c5676a510a33a6f187c592eee21448b6ece973676ee6f3564bc4d655743156276a32ec5262a096a9aee12d77d0a9559a8aada254c90b37430a4a4a4ba1c6c58d262628fa454a24c16d22a5a1ced7e7f050d13495d94628d9632c659bc998133c5aaf8b77145af865ccd5789a192eb21464c8bb274a3286999de3c518cba98a39d8a3177531f89d08ea32667b2873b138c3ab4a1a8c979ba3a344f4bab4666266d15d9454e486951151bfd955968ccc62c3643466364d1273d7b296110ba11b268e26b34355925025d0ce24e94348afe36b7)
(k 7 10 0x4e41ad16313610ff39364f27109daca8eb104ad461a43455ce4a4c54c4c6cf222d1a911532362b4992c5174390829512569e4b1a36b712156a3523550c118295aa8b1306920ff592dc2569a30759baa35a20b195999aada2b708d64c55557330a555a9b2bcf8bf2eca48b712c2f97f389fda2abb1d463e2dc1c496a99fc5355f3f9491b3915baae632d))))
(br 96
(k 8 12 0x24c294ee46d968d22a1968da2856b2e434311f5291b4aadc274388aa9ee365a656a53b856556ad6c9430a546c6d975f155526a21515296e9505554ab1b48acadccb4ad245b852d6556d195cb42ecb721455a4c2c641dfcfa4acb455ccd3b1904aecb55434b14a830268dfe324664b651194ad0c2556f0d4e8471262926f65893174cb2ca5424c278b6cb4ad0c2a7691e52625454f4369235970d1255f8d19690a07a9697c8dafd26434266612c4b3552aa3d2352d659f54ad3)
(k 8 11 0x2da65ab452cc449562101202894ca3420e0250d1f44a9577051622da49adc20a8914d222dccaab4e851156a396e651635dc9c80c54495631b07598cb55abf0914a9514b48a922d3528469472d56856a8c7920ad91458c89f4e65a9d58823ed999c14414e219c914a91523f2d5691523f2d25ad952aac322ad15b4d14a56dd65b2b5b89d0da0a337a3eab56898b4c8d4ecb45152d4ec64265b29685bc552a47c5bc552d56c1576d1)))))
(br 82
(br 147
(br 150
(k 5 7 0x1bb47159b186057f9dafd24bc8dda28dd13b51b468e2b35fa4dfcb4a8a37451b468f75)
(br 110
(k 6 10 0x51c2cabfb4c6c97a149d84aacd7a2f4e258844afcd2e44770bb254bfc0af42cd7ea1ced23392565d85dcec68af65e58846f46772f41ec8fb4ced7eb505d9765e28610b5f59aecf22ed62d9)
(k 8 13 0xad1648f43486b467727a1e6c260522bd10608e41cac93086e6d761b353959671014ea3e766f5183cb04364c14187f478a31b27feb8dc568f22b438a3d4685021a8d1f3b5584950d48af44ad1bd189ca3c4791ca99768dc346f4904953ba723a733b5f895a8c5192ba99bc2f32524bbd1b92542aac5d8892036723d56d91252a28f5191b5d86ad63c5a564af7a372ce47a155749afb242cc95adcbfa483d93d37dfc1bd22bf5e84ae8f3d2a6ae85fd7e37250952a617f5f8db06920bfafc6d7b0db486097cb3146598c92f52aab24a10d3dafe92041d265f0d9f85fad6871b0de688b08c1a8e45659e860a545aacc4a8d15997cbf92ceee6d3)))
(br 157
(br 105
(k 8 14 0x96cc49ba7a2ef15a1b4410548cc4c13880f2b15a8a2a725948a4c16522976eafc58496cc4e21ec3da7c5a9bc1ed461237f829fda225a05fb9cc496cdf4a7b10a4e5229f6eacc4881fd26c117a0df7b25d8259aa89f304499221e5462460b39182346ee304b315a18911393c922bd59a549793e1514960a183159e9bc20b39a18b192a7a9fbf85a98c5a9ec7f9b84e5569516a13c956493d6085b1823d28a2db2562932f86e93d60a4d7e0411e60aab1054f6fe3f85d0cb36ac4be9305ec14b1bf85e96b2f2c66e9f0dd30526bf2b8ab28c6596a1fd7a9f2388ab4482b24bf1339eb052e7d)
(br 161
(k 8 13 0xdead0fea2b049797eb5202255820ba956c779524428addaa8b513f812b9f5eea33d2fcc6c90d10b3a8d925fd8ef261c5fd745fd8e933728a28b6368880b2363a4871202404fe695b5514e2c9175299999eb46a3050488f3753185d55d58ac3830c9518c7475460b392721925ab0660d1ab119f09112260d14b549e0d1abfaa81b8ee598c94fb06b10b297fc1d1526bf9b89f272a8a443baff451511dd665d9fc488cb2ecc217783d58a8accc916acbbf98c2c2b568a360b1b)
(k 8 12 0xd9292aacfc4059315175a9aaa0d958ab66f2d2929e89ea3e0216ad182a5a2eab509397a562160215b159eb242d57e254bf65b06aa1f49ea3c0add3cf62b1f1a22fe632d09ea62915f83233d2aa8c27aab8f8197231f59a45a24c4246622dabfc563e5322b3d64c14e223d1f08fcbc17b56e1e2b3d648bae8d9f23ebfd8cbfc6d7f55166b08c9aaa7a4e6622fc5f94c5fa673dbf8d10ad648c8cf5a3158fc1495cb4ff51)))
(br 177
(br 37
(k 8 13 0x3642f5565d9fd511661bb5f5d88ad5557430dd5e982b710d3748bb5a562f566256bd3eb4c6e8ab649510b52365d68cde5a50c80a34b70599debe9b975b32f2564ad062632d6c81b57ad30bebfa6eb526e2f5a6364ad5fd7596cac6c9261c41c6ea7f5e88325a5ecc4d95baada21568903f9a6bd9587f55a0c1fd5620268c54af97fa8cb656ad64a8c5e898b441b5a2bd5188d1335e85f98b4d66262bd1124885aa2491c892d3651ad15b81678b69af5163243faf425a6ca35a20d946b4506b78d8d90711fea2a18911228920cb89fd6ed10a61fe86c90fa17a6f59b4d5634cad0ab1bd920ef432a31f6ca2577050da165263b84e52343273518f83fcc65a0b73ba5a49ad45268a50cd39ca45ba034d070d1debeaad251f4b5822a66ad6a4ad46310a8cac6e699c434e720aaa24deb71fd56959311649316e7b8da457abf)
(br 27
(k 8 12 0x1776b17e9312b3057e28c49c6c13151a0cdebb64d4411f97aec7bcd837cac37aed7e0a35eaed5626e5f859cdc76930d930946aba18518ec4f9671b03b17f5337aec2557a519760deb520add599ec12d27cde5e5189589b2d2f57eabaf9fc2fd4617e418eea60cbcaed6838d837443449bc82aa641546835d83f906d9021eac2f88cfe2f5064525a37498cb4fe2669fdcd066912b1365a429056c93f4aca9947315e9bd56146bd1821472b68cb4928a368c142d5a2345315eb74f6b71052562a17ebb9c860aeb2b14731262959365a0d13ead486b046892aab4995327e86a626f272dd131379bb6b2ec1bd2aab22a0ff3e98cad7ad3)
(br 47
(k 8 12 0x4b445b24aaafc28c859691b2deab82895cb4c1116c92aabf4682f656bf24c5f9ec82aacff510a31668bb5859a2d26049b051b5555d0c9685ed550625cbf1d92d3046eaf45f8eea617f6b03b9b2aa8aed6838d905374c11ba28c47d1a37a460a112b113744906a35ab443b8c1968915eafcf63051f1374b5a2609a428da2d90914198b137d1a0cd2153155acdef165913f4bc3e51c7cf6274611064320a2876b9787c4ea8cdebd55adc292c5c157a2a797197a9e2e622fc49d65716966e20abd10d5ea8c9b8279fa4ef620c0da936097a9525a2457ab3458bd16e8325a2ba2c5ea92998a306faca2d7f5d65b5395859c144a8dd4ad3134cb4868fa4aa4c868fa0f6911e566123054aaf556d3)
(k 8 13 0xbb0deab1769f1464b8918282ad46ad15f5da7d93511764f8de192a34b8bb55895d557e0ec8b2ec8da4c51a72aba180eeb56889f1dc8564d244c592375a32d146414a3598ab6486e91d76d9099e444e5bb8148879414a32fe622ac559466f68af6be7f22a3465a324bf2ee7e4cca4caca4a5e99d550501576fa9d26d632225cbfc1d26572da88bb22c8da4c6092e8aaae863445db24589a32d1925db66be8d0970bf3b8ec17e771dd4d461371d9fe360ddaf9dd7610a279a42a61f546d10f24892abdb782d51248af6aa2f50a6f558af93e414dd5eb64c10b56e8911225d8283bad5622452a25b2b20238e944483b968877151b44146489dcbdaaafcf6b70de10a7f1d9760c15fcde95458a31466e9f482acc1237f37a5556d3))))
(br 187
(br 27
(k 8 10 0xbdb57392ec0f2ab5eccc6caaa4168b1b14947d3d57d9210acb829312fd332722f666ab262203675febf1b3fd4416251b2d923741266f65b253e23ebf126ab46cfe18285364bda4c8f99b5ee7241666bb1825ed05a897b9c89f9fb2c6c864a7d96092ad5b3053b8c92cc6e8b19b93ecbbfc6cc7431762545649bcbee71b498518951fe66ab09f9bc6d7a324dd21a1ba913884bb052a751614e56a11b36a4c5fa5d827d0979b860dae6628c24486b067ebfa9a0d96d3)
(br 37
(k 8 14 0x8f9b33f0cb9f9393fd7c17498a8c5d996bfaf8cb4fc38ce60b5108aa733d82a624c537c0865edf39a48a317f519bc2629149946bf65b4c5d9ab65856a8c65d7c5e9761c59705a8851af49793151b2da73326e1a69327d960d35ea7c97aecf21374faf499a6ecb82c6c2f91e2acbf3f89fa0a8dd16aa17e7f0bf4997da64f482d444f60a3644593e47c170e19623cfd144f9a60de9fcfce411ebf65cfc1969f82c6c2e156bd1e432d92a31929f1462b48f42865cdd3e514569839f4fd1baaa345557e08582aaaab17655a738708555cced68d9fc2fd262fe920ab829f4b32fd7a156345466f17e51a4d96d32b8790f2c9042ad5965d8b39b85ab2cdf050bbaaafcef43)
(k 7 12 0x2d51527f1b01931f06fb78febd5593965d4c346ab6887165cce0b5129224c5995d7a09c95d7b3d03eaf67f7f5582457f3921a514fb3d0919ccc59604b9f67a28e62cb998978839ba4e36d30c155a0a2fc23522cb6e81be0acb42845d1428d979f13d65dec305565ed9632cc73f037ac5971baa88b16665d4c17a9545dac0b1a2a2d965712a256360fb552a228e737365a4c498b3122955e8a365aada743)))
(br 197
(br 37
(k 8 12 0x5f93faad4c5be5e375052fe7e2fe8f1b25a262bd6e92d1a2dd9786cb743b8689ecde41c6e0a64c2f6aa41c6d7e4fcaacb52b06ea5ad19783670f3f828bd5fc6edab713d4967e4bcbb3265dafcfe2fc2fcdfab25ebb5b9492fe5fcb65616a9f10523aec32eaabf0c92ee5e514368ee55657495f9fc5a8dd4b65e3645ab460a183550c12c8ee969315ea0d7eb78dd7c2f4b724d064e499af5661154e5335e9e67a1499fc9433e7d5596661c55cfcbf5327a1973998cce0a0b291139a9cc42933f86b045a82cb31a9ce522dd5fb4c46eca159bacfdb2174bfa293d122bf9c8bd1bad91156ca723768b3d0dd9fcbc608771b838af5a6bfaf91522aa2cf413d972f037a462a4fd6a3068abfaa95d4e54547c428d35ab2c2d6ab378ee116b31a27d6994538af4a995d09fd655d42e1cb623c9ca2cb8a0285af88f55b660b43)
(k 8 13 0x12ba4cb4162cbaacfc55416b5558d1d965fc6c0bd6ecccf617197eac6eccd5618cb98aa8aed683155689555f9ee3612d68c6eda0795eb742f66705bdadc2d32da48cfcb68a098a4d7ecb2b28297f499f92b4c42f6599ecab5e9973d9989cdec95a7b331254c5059cb3e2630599e5c5157b9e8cb12622d964f09765afe7387095459561a24aa4cbf22c4a89eab5ea5a07d49ac4488c18693998afd973fa9b4c4a8cb4b85f962cb49824e72952451646cacb6436602254bf48d141b865a45a7391b21963702aea7b748b4e73736e83711b65a14659ba244931228b5eb4e0a10165cfc65c6d5d17b9f8d399b045fe365e87d0b1649828d2366365d14648bf15a851976160c56ab43))
(br 161
(k 7 10 0x1510de5651b1b06f391965eccc46dba375d71b860c6c17ec1b0c56aa46cbd32c60f64b1375a63922a46e6e17b618282fd831b456aa6d05ed460a0cba8b241f596c1aa8cb04adcd7a3660a6eaae660de733d)
(k 8 15 0x32495cb45ad6fa48bfa3c6c9e9792cc4ad4699c7d31968d105ba9b260a23f2d12f51e36998432c496a671f1ce940e097f4996dae56a9860d5667712673d4689982ff1ea49338fd548f8c1b8cb6576b099c7e0a47ca4dc65b533fd440f2dd41460cde663743782b0dd0733b59374e416da2d5cb4a8a5a608989b4414ddbdcf57b335592f4dc9111a82962b512f5ab04a3afe36b72d624c59dce6e4b4196a4d562a2f25e6ab451834996dae565ed2d27a55af49e93da8dcc0a3aad665643531a88aaae6bd12ecb9edae6637416f7b9e8a3958916ad56bd0c120eaacb0cb9e93d3456617a950c1d1933b0b46ab15028d7159aab6b1677f959513239798cb6a6d3)))))))
(br 62
(br 157
(br 100
(k 8 12 0x1621bc254b65f20a1631fe3d62259dd6a9312e13150e36ad037b051ba18b517da63bac526cb0b189d1ba4d6213b052d249db32556afc32d0a6e81ec641eb4d3a244d125ecb2e68c81c6fe6f698ee931220e291b992d236911e66e6b5e89509207695a291e931374ad2a6b5a921544586720c70590d0d5a9f04c53d48c14e22a23fc86860bda89c4a8cfc97cb6322d4b141424d6a25e0acb0de5fcbfa7cce2fe4d2752e9569844d1497a7b2508f214b69a69380ad64eab)
(br 163
(k 8 13 0x5fab4608a1c6cd3c59279eacc09182b456620a41716d15aa7c1271ba18932457e046afcae9369851a34545432bafdb225b19146466e66f4dc49849dfd3ed3069a4c9f5a95c4f8d927c6c9966f5191da211b5fa3c698659195fad4ae9360ac4938571bda62328dacd1e27a5f24e4f6322cda610c2fd226b0bf489d44e05f258e44315a28b19489ac8e6f518598711965aa3519519bc30ead4896a0625f015e8f0e16b199fa4e6f51afc49d19378a39b9a6371375989111b46ad57e17eb16995d261464723241435a34a8a5b1937dcc908b346a333707b9b8379e43888ccfcae93bfb4d3ebd)
(br 181
(k 8 13 0x22b4d5542028d5a8aaafcaa9a2a34c65a0963f88598af5a515632d7a32265af6673d82d446965e5e66e58c2f73d68d460a1bb059c8aecdc5770ea8c16434328a96858d145a94d96afd7a4cc5ea7f45167a6cb5a258cb32ca5e8b15aaad83192424853e098c869a9ca444f89c91b4e6c2a695c514f67749ad5622444eacc11e0a4bd3eb500c25f49ad4ae02ca4d6acb13a27d6a7b3bac5a20559bc2fc77a2a4d629d23232e02484b155ad5824b419886cb1464fa6228c9f9e9ec4f82b08d224f52aab0ae1e5393b89087f82a45562626ec853e11d464b17f378cb2f8bf9bc5f3884b5f89e96b8f1965a962bf3b82460a3caac3056a272dd48ac4259969f2ba4d7ad3)
(br 73
(br 199
(k 7 10 0x608e2b3050e0b1b658a1a35195f8808dd2f8dd5fad5a6036d0d6ad305f92569ad4f617f5ab4d96592324954d69865ad582913bac432ca32f85197cb62d44496ab30cb8296aa3378ad0e292a8ccb224a8a32b55f85f8bf59ad48d9a6cb2b8245a651b2c234de24a8d1fd7e02cac707252a34369ad4eebd)
(br 217
(k 8 12 0x5f9a69123207715cbab169ad40dd6216a2374349c6eb15fb646991b4b55a2362dcbc515226cc15662c21ec14808466026b0ecde6ea7d6a2742a3554f945b083d2a29fa68d39cad562d102356acb0b52d996bf08c8f58b07717f07555ab4d622fc8aab434d62b555b042629ec14e2938892d4c4a9b2d1565fcfe3216abf027ee62f27b7f37ebc518a349d5628c1aa45625f698a313ed31a7270a36595158c4b5aafcee58c24562d32364bcbfb1acc5597e61c4fdcda625f738d93dbdebc2c5a698a3e546333f2b8a2c65510b58ce345456a2ad83611195aaf71f09faad225ab742a8b53f8cb182464b248ad72a28cb505f9fd565456a0d1bf96ccb51964079189c47f5593932d4691182adc49bc4ebd)
(k 8 12 0x25c3fa36b306f318fe2fe231dda6b51a658c544e269b2c25a7f56ac2b5688792fd82ab20a26f7b16d37c6c829c686938c18c81192716cbe4657eb505ad16c2d1139489655ab75a641460a72197378d90538d0d27183190bf3456a2444b6aa2725f2737fa9ad5bad32b8609548d98cb08405222cad582123456eb4ceeb116a49caa0a347d573f23c1053caad2214518b4479519bc82860d16322fe4e370ab428a1c15224e49f3c95ce2233370f24f546ab1213c83ce4539388a8e45392d522bf3f89f97c5fe2c5aa8a60d058c92149e7b7f0be27ce22c57f3724e122b15f9dc9080cf137f8280ac7bc1ad49ca456228a3b94560eff0506edfe0b894f95da6bd)))
(k 7 9 0x365912e912b305d22566196164eed151ac416c7f5f933224b55982460a415965a89c48882e44e29290534d964751af41ba3bb4d6a1965ab44c1558b0ad4d916ad115624a8cad51ec158834f16b30915982d5a26f51ac71e81)))))
(br 147
(k 8 12 0x14358afc6085fa4d7ab35eca28b39bab727e97b4c3756d6c8915eafe1a28ed309369ac4afa8a5cd839fa8ebf9280bf2c56a9369dce871b08cadd82056c357ec9192494b2a4b475fd7db208dd1d7edd28ea9b4c0f75917f83a38a8afcc99ed7c60aa2564cfd9cac9695870747a2c657a0ddbfd9c5f831765c8ac4c196ebf0a759bfd1c4185d322b54a859d6ea3688b56ed365b2b058c658202d522c1a1c642862fb16d1699252a2b564dcd2653412ad13769b2b96892d4ca1aa7a1356498a1a56dd494928174a15f95b4d199ed648c895699ba03cd95a73d27b59bf91912addb38b0a4279232915fadc3c97e4ab257aab)
(br 177
(br 37
(k 8 16 0x4993a276568dadc3465a16ac96c885256b50d68d9a595b167f25b195ea7c6099200ba51a3998914cf5653322596fe92e2d7aab1552ad6a3466e256b716e609691e592ab8f868ad4b326e3c93735addb32f051c8e9f5e80f691688931227b22d7ab301fce2bd1a2d94c9263daded61a2b515f9ba86bd09ba4d696493768ade360b596b4496b246055148848ccda2028b70564d69199eaca654cb70b7b2aa7ab04b539199fce2344ae4593948dacda2dc50f975923e2626b9f8bfd951fa1dad53c5af5570513717d2b2fe9ba568310dd2a56d95e85e91c4146d5e86f5aadc5e86cad436af56e7b10d20a26f058a9c57aab0c7ad65a2d5b228a5ad65154b57b2b68a8c24ac18f8c996856a644c4d6495318d89d4552d95addb210638d443c9256c96b312d655a2a0fea2dac3f9255baae720dead8da457abf)
(br 27
(br 85
(k 7 10 0xb12722dc22b05bdb4e7e4c4b9a0b434dd15050f4b591bb6b69cfeca932da698d1068d356e23958b716ad3988dd25e572fe332d126196fe17e6f518b5cfcc9238272915fe2cfe24495091c5d644ab242fa1a2ba4da63165f4ac92a633f06f48afd6ebd)
(k 8 12 0x264970d2af5465989d13a1fe72990488e57aa35f9bc50d7e16a2f65abf8c8b514658af5a69325a4c57a25a71649b206eafe939f8d42f506a35fadca985ea54a3ac8d90de34cbf5baf62a0975b93eb312a5fa0c4f96ea3968b728c25aa35bd4c761666f09730adc3252e09151af4de0614b947594bd6f6b35cac5e992415665f82feca2febfb9a4e8628693126b316a4157a24d929f3f8a1a4c41869359434988312eb59ac5cece93e09849286b5ae57695bc6c146bd8285eaf6d1306321bad911f4ad53256a3c8b442556ac15b860a72b10b19fdcc091829bcb14996ebd08cb065a0918ca62711270d5edada67b))
(br 47
(br 85
(k 7 12 0x16d0ddaccac5acc44ae9b191194e5a2649824d25a8a982415921051eadcc103d5b8fec926c7c4e8d35a9820bf1ae86911fc6eadc37505b2b4e7213782b462a16ed1454649a36d25e988b19bb4e5a9304723269da5220e223919b4a46b241579119b2a5b4501546db5af7199f85157e913068627498d32a3394b59228c4acbc989a248c143c88ace65e272614560a710e248afd6ebd)
(k 8 14 0x64a5c2c4488832448e20c9112227d2af5466f09128cc99b9192332d65cb29659fd0d7e25da6932da47da228e4bc1428b8f41cbf363266e2146ea623766f2d2f5a6262d94e42c66f2d5fadc1fc971ad662cc59823af4244d11b57a2b51dac17aa315d4cde0bab325a8fa0c3b0bf3f9594b9ac6465a12b594bd0625ad91a236af54625c760bd69d6469c543237132e3468b8baccb4d76b077535bcac498b10bf35a4d660d9158cc6ca0c4ad2e2fdb21b36d4573626e95cb45a6569bb66d66b25e4b8c932ad19b8d6935bc6c2f56606cd0c4ebf182d3324518b11638b5f9a6bd49a2c5f8bd1a2b316a48afc25ad15197f51468b517a2f65ab325abf8c828ed72d0ae931461636b1638b49af5a60b5588b527a4c428b14888fdc427e2d6a950d360a743460a6985a849906b5d291fb8b46d63457195a8d6e7b))
(br 85
(k 7 10 0x17b6506f49a3e1bd7ab517ec12a22c4ddb29373763e1bcd3105a195fc59fc244deb75ece41378fa4da20b768a5424cb768cdd7b150bd54428d7b19256d3ac868aa27f09f5ec6497a6295b4ed61fc60a5c6995a57498d35a47f648a2946531ac34512471466f1fd6f2d)
(k 8 13 0x63e0ab7324364374eebd4f9313644fcdebd5bd7c5a89f5b819dba9f34ab75ecdc518254dd3bad4b149868cb4bd5bb4c9b849ac5babf20a16a48acc5fa8d1a16ad130416a9f28cde25a2b49af6322d44899747d375ab44c10488af16bd5b811d6a5ea8c345375a9ba16a8a9b2d182adef67b17a0fec5afc2c6d67725d26374ad26e23af53e8b1464f8d95b937b386b54c4f83b5189f12eb735dac609375e9eeb247cd90dad552a2de6ebd8a951514999559b895162dda2dac8c897688956ed365b2b050d26b1468379267f07b24d7a8d59812b373f8cc3f92e26e139fc96a5ed66b09e1d8ee25cd6930674a8d14b9ed6f1b)))))
(br 187
(br 37
(k 8 12 0x2f45ee2c698d3c0882d463eab20a1473f468a369b2c27f0e27e7e1875e9a65fa2ed60d31a305a29394feca1150db3f9bdaf02bd139cfc7d5634cc125e9ed441a6bf28f0f391a6978912d57e51cfd97430d33888c9434fe6ebd4f93717ad3598a30d35ea7d963164147115ed62d9194f490b748c921698acd94e337d5af460864c16a2306331f22a60aa22d4c1468489aca369b2d5733196137325b2b518b3f89bcc6421fcd33162b4a75982af53f1b)
(k 8 14 0x32c1319fa6e9358b4c5ea3611a69dad9617b1934ca898265a055733068a3e5eaaccb9f847d562359705a8821b7f19d56bd15620b3d58b2da7530244debd5f864a4cbd698c3939089908bf34e7387058d157f3fb5af693458d38d882ab4a305aa4da654545aa8a382ac5963049094669890cff17730b160c7c609396eb2c60891388ae3044659d519c44a92257b588b14622ca39faf6274984167b3948592bd55d0c2fea3699652fcc9a18306f613fc5d0ee69304a9bcbfa4da634c8c9a76b0d3b9c348cae63061ac999af55641428ea26095113e5ed573f31d0c2f67a27b6b0ee9edfe7e2d57b9c8c13740b9964be378ef3f49ad68628c5ad7a9f192ab99b4d962d5372cc32d929f20a27cb3a19c45a97a599fc27ee63744a8aaaa29cd0ca193f375adcd62162b56586f192b5a7c27e6e935eb4e3637))
(br 197
(br 37
(k 8 12 0x12d05eafd573f1562ad935f15516c2dafd56b713a02537c145e9e556d311f4b438af480e5d561926b20c489055eaae3220a992dc9f1666b32c16b129be0a3c85e9976b5bcd6ab69ccc34e8a0b4af5a73d99830545559194c53abf96cac2fd5a20abd2d53e095ab51abf1055e895b647f5aa7ebe2d4485055ea7da651c96cbc2f4d986a4b05041a461a98afd6f1b05aafe72a2a420bf558c15696acb27a5f85f1a6cb16ba6ac2dd90af6aa2bb33516321459e8dd1c57ebd16a17eaba2b2ca297e0794fcfd0a27dbad9af91f1658d8ad27d1617f69d9556bd09f8d8b345b645ab2e0b43)
(br 161
(k 7 12 0x32c9e85e9327290996c9126126b155af416b015952600dd270158ad59616b3f4844bd215ab2d924cd45182b0c54458ad6586f55c857b552ba156c1998bfaf68b19272909391a72165a3e0ab45e1c55cfc2c52624556d35e96b1629318cb76cc149f8b8cfcb0acb1ba282d6b37f0d35e8b565d4e722d451d391a6b522d26b1058b4d96244c95eaae42dd)
(k 8 11 0x13d90a5a16b5527b219fd4c5985aa8ecb2fd631b045e7e9a2fe8e17b6b17aab99c642ad7a16b595365a14d29b55b9ac67e17ab327a2f4d640aae66166bd0f62046315d162629edac2ba2c4c5babfb2d26b12fe2e73d4967e3056116264d3499a5b7fcfaaea6d333e9f8dd12a24d62d3bd86f2f64f5a6952fd5612f99106bd17ad3042b4d7b4a8d34e9ec97a624b4c18f8951230d5eaae66147accb41822ae5a06b4acb5a76baca7b3395851d5995cb4a38b5afcb9cbd05a68910ee9dacb64a2ade4955924aaeaab739f88da3a4e36b7)))
(br 161
(k 7 11 0x11b12f2113960919a8c7c4855651921bc965a2ac416a97909a68db74959396586e94558a4e360b55eb4c8b1b31b16228d6acbec82b59751374458d328c8b65a36b1d28e41a6932dcb2d163628c2baabb5cbc69c16662a6bf11b5fcdd059c8c9304d90a9b7556bd04e4a9d85bab12b52603749b4d56cb909b4121b9b4d19609211152c32169d5465c15195e8b0ce5933d)
(k 8 12 0xd306ea4e1ab7a6dcc588d3599315bdac53460a5b555b8162936985bd26d1179b48ee635bd36e7370588e51a5ada34dd6f471555666e063eaabd69c5416b55a28bcc645e6e351a6cb6d632ca8829a475ea8e332da3cac468bcdad2b4c65a16655b445192e2d51acb828589660715edac8155b442c556c18c8a32e61a6d60dd4891b6b65aac15773ac832e7a488deab0de1bc6ea3b5af5a61a647cd9b9dc4689a73d25a55460dee3e66c96aa260c7cbdb9aac11b37b783b98c4dd2a4e9eee71b14d556fe3646c91f96b46f24057fa284be6496af496a8ad36edad6f3319990937968344b70525698cb6a21822e2c1aa9bb7b05ea3f7b2d9baab5b849b449eaf44dd315aaca4c4b5cf57a4c5972102d60aab65955564b75eccc374d19582c5bb4d98cb5a753)))))))
(br 147
(br 140
(k 7 11 0x1470b555d0c2558216b4349d9455947575255d8a2965ae8b566ea2ab0b13b9632cd0abba18afacca2971596a34395d2460967595ba1638f163470a8a25624ab256b3b0955a8594aaa31a66b688ac9ad4712544d74429321bb5926485a195992d170213d929e4b11696068e956084ad9459e564ad3bbf8ac9ae874530221a59d294d5dad6a2bd)
(k 8 11 0x37f1c5b9dc46cb1aad3a2dd1516e1bd572556b649592b12b139ee8e4ad3d236c4e056ebd27a49464657494781fd57771568d9b212b815e9be1a09592a3c13abb0feabbb86517a9537c36d2c92925261a28c956481bcd6952c68dc357a10d3797e4e4b5434ef490d62dd666046b46e1abdaf89dcf4bc8c12d45baf56725266b2825593395e89306f4aaad6b4316607b5b83749a74b38d8b3255570db9b4c323654053256854d7a8b5889919147ac4f60dead07b3591e0f66b0d9c8a3ebeb15d8d32fc3d8ee2fdb2b125623c57d73139ee8ebd5985fb648112ba48bf17335b45b250c315a4b4aec68cf44b5ed64a29256cb2556dd))
(br 157
(br 140
(k 7 10 0x202b560d5464a8e2c4c9ba95527b7f59ed745179b18b1326ea5e44b93d66557911a58298f9edced623ebab24b13042ae3e256aab51558281bef6c7dae7abdbfd448faaa25462d1f588535631fa4b76d247cb4a3f4925e58d558262c34468d8eeb790b4c16febad568a12ac91829d26217ed34bc60f4617f7fc7dd6aa2fd055d63eb50a3e0c8faab05bf94569455a3ebbb596b97af6a33f)
(br 105
(k 7 11 0xd1015519965278f5885e9255ac14a3689dc1656a1dc15c4097c7749ac5ba28c1ec7758b757abf17a5448dddcc1060a4a6f5e966aa25ca30bb2f4a69f192415519caae86950feba93e58933c785598c6e9ec4f90a5d177689336e92ed60ce7b25c6e87b5ea7e8eb3)
(k 8 13 0x1551ba56c7c6cc6d154845e67a12ac9346cf97fb197f8dafc5f9a21155eafd5a8daa82259331064ad73daadfc22592525a2256671f11f6895580a342ac8d6896b2cc5ee7a147499fa671f4c57a12aab0ab8fa62bd649c60b512f654c5fe1c51e9b7bba854eeab19c67225c5988d5fa4e360dd3251ab10dd46afc24d7a11abf5a8d117531a559315aa8c10c94e868b24bfb1de4a28bfb1d246488d5886f3028aaba3768a935fc6ca28adaec866e61c3248280871155a363145688c4b229534593511313757a64c84274d90c28de9d449854ab2692575475964a51d656ece4316d15a8935e85dea2d1599471bcaaa4d7e35e6f5dc6e0b43)))
(br 177
(br 37
(br 95
(k 7 11 0x16add10d16b8baf837a75924e5ba16a6ea64ee2ac59272dd49d2456a3222a9d649bb1f0fe272ab46d6e22aab06f32adc5596f5f5685691f4fd57436e8dd22b9110550d5f9fc351ad90e2a6895e455a053ac8b714d15c888ae4716ab04cad632414b5c88d92d6636b9f94334c3f8dd1bd16434dd3ddac8fa622528fe44d6a895f3f8ad23f255baae72374b710d2c84e9d2a21ba9313ab636bd)
(k 8 16 0xdd22b4918264c7c649bad90b59f8b599827703259ca2abd115559826485db75b32f0ad68838b45190d2dace263d2b418aad15a2d35e835af463c715ea0c5ba2592a318b22aab12623ed946adc8f9b2bb0558ee6fa4ad5a22d42a34947d568328686837aec8aaae921baab8fa259227c5988ccdc2cb4c2f8ad1c9bd464e4b711f41a8c266d3c5accf615aa32cd176b0377574347e6615b4347e7e2dc0e21c6b2b32b4ce1a29f9c4de1bd655beaca62dc44eac4e4ad346868fa636b368a1b568fccc3771234ea6524c8adf1fb5cff16ab01fd571f269396eaec2253e555435bc6d7b05))
(br 17
(br 141
(k 6 9 0x772f41bd7a49ab424d5a28693174b558a343daec1fed617a8d3d95149acc0cd662fc5ec144aad4f64dc5fae3b921456ac526b7)
(k 8 12 0x4dd7a2f4dea317a9f166324d317b6b0bd2b8ed4617a37a8c9f35cac69aec0955ab063e6c8afa6eb716e6f5e9ec28c9f5e8a35f8a19a69312a9f5a886afc28d7b1923eb71462d5055bdecf617aa327d1611c4f89f6496e28c8e7734cbf5d8c10b4d657b1912ad31198fb24a29822f5194495a11950c5786a357e9311f2f8b5112b4af4f62545a8bd6ca24deb755cfc13751af48b2ec498bd3788fb24d64faae8609f2ae6e17e5ed960b4302ab75b2564c95ed7cfe2f4b52bebb2922f4de8faad6e1dc162bf6ea4c1bd464984a9bc93459762cd56bd69ce4525921494ab245ec16862ab2b1565fa6e5ae0b4304ab26926c85597e6f156c95ed7cfe30424d7ead4694917ab305ed54f6095aaaf5566f12a2864dd8295a48c180a145e93719225d83554a95a1573768c7d6f15))
(br 47
(br 85
(k 7 11 0x4e50522b590c598b86da4de0f6b70b79b9338c8699aed26fd598b18b37b2462cf65a4deb7b9af4469690b1a194329cdf562dee6d9099d457a17b3f8c84665e58b050224b053049ba322a246a7e4182b456e254d116962eb2464b782cfd3964c7c50e5e4bc8097956d0e6e50c7f23eb734e722fc5e8bf013a8d7a6ba19c42fe1a5aa34828bd5fa3eb70d686b4e7e93)
(k 8 13 0x589929717e589923248f8e57aa31a62f4c98acad1b04648d5ecdcd359a2c1ac1dcd928a9caf6d68b5f86481a6d12b43fa55e9ac34d7a0d95fb2409c2b1c8dabdb5a2d466f0bd588b117e1a6570d318b44debd518811a6b12f5667b0266873f5f8bd119645375a57b3f698c5962042e8e1ac5af67ed308faf5477b3d88c85937446ac686bf162d305eace6e698d320b431a7395fdad7b458a884684c6ba1afe369304663f6bac91934eea1931f0ee2a162b88cc2d4ee36436830811dd62429052c436938d847d2ac116ad11a22989dc5af4f6b7))
(k 8 14 0xc995d2464d0c556565e477af8bb2ae867f11f9782fe3f5595adc4a95109f4352bab1dc4656e5ae6e3bd944f96e2dd57735e82ed3f432ddb2232bd0f6b32ec5d8f6b78fccc6985ea8c0355e9fc4ebf37837686bf1bad3498b13751f1316996ebd1824353130682d25a76b3d8dd1a65baf4c596ed917a5bdcc20a5f966865b9a693559255244ea8ca19675e8dd6ceac50cd34f8d3379dcb4c7d773906ea64a2841af56b195f8bd08caf57e9369882adc0a337a0c955eb4c60837af49569dacf60a341af5492e64734c50c49b1659bf8449bd7eb755cfc6490d8285fa4e862ec167052fe86933f8831ecb4a4d6f1b))))
(br 187
(br 37
(br 141
(k 5 6 0x2d4cb082ab57a23d32bb08d6c9925a889484c0b5664c157a9f)
(k 8 14 0x21a8fcfc5d9962fd5628c2fd567f64d7c326be4e43faec23ebb2928fcf5576b82d445ae62262bf28d9641692d3105ba8a317ebb13d5dc16a22ec6ee06422ac8b10537aeca298222ca32d73d2ed567105dc16d67f9c864dd5054dd21c985fb645fd550520b4517e82d44c0c845666e8289ee2ebf39c39870c65676aa9e445268b55292515935f17e51b2c5f8ad27d9623c9f5d95f25e5fb274906cc16b31f55e2c34c2f4715197645afcdb88aaa387a48d91b3518faae0a082c7f4b5127b458c8c0ecc53723879bdae7f430d3232569bd7a4f94317ad3598d34044fb757621a226d656489d59ab1a60cc6b3f93754519d5daecabd06ae0b3da885ba1b6404f4e36b5ee449e992189b59c5a37f828376b21a391a8c1537a185e99351306331f558119a199cd3559ac5593f2f068b25190bed35ea8d9733))
(br 27
(k 8 12 0x17eab2be35705558c938d44255564c4b5dcc98ce596d30c95e93d4c40debd38c16a22ccbb2ac3257a515bacb6981c49537af410a60dad0d3257aab2d628d624f8609930d55b2e3333069cfd7e2fd9223c7f18c2a31f649bc379a69f5d85aad65889728c51995926f17b34d6a931629f658c0b2d494cc1bcc22666bc5933b5849d96f6631b2524d9119267f12625596d355d0c32cc22d4ee13e64d0ce25942ee0ad93f85ab2c1de6216664a7c939baf5a71b)
(k 8 14 0x162cb098a4d62d310d47e7e1922f55705a89490de49af4a4837a54b35eaaccb69d4c1a66f5ea362d7196593d00d769b59c57b1907165b4c659b28155ccc34cc94b8bd3254634d168d8c609fd4c2742e155336b5eafc0620e23135dad7aa30975685b23613da2b74aa8b5882d7458caf546cb3793f34d7b1555f8b994545692bfc38bf34c5157f8701ba272ad157f3fb5af68b0dd9c86eab40aabf4581adba1369ac4555195ea8e7ecb0cb1bad358c6d26272cb15ac111e5cf1660438dced60e33d1476b13847e7b7b2ab8b0e36b0baf4164ad6088d6ca04374a334ed636f8b1395f94669daf0e2fc5fa2cd302ad157e519a76b32e7e182ad17a11a6b58946cbbda4c464e2448556e93d1a7870b890dad511a753554ca23f3d3fb255743)))
(br 197
(br 37
(k 8 12 0xb4a42aacfc4feaab713f97a725599222abf0dfab192bb5bd7c4c57e4c67e4f45a8dd5ecc642d31555b96fafcac4be0a6e90d12f5a8ad5fd545567e2df4997c156e1455eafc49702659052fe933f20a5feab476986e89f64cbc5d90d4956f050bd378b75685e964808ad6c8715e9bc1fd6add4cafebf1b055e260a0bb17a9fd79bc8315d9f905a2aae320e21c41ded6dd59906bd15590b2da733175aa82de7f2f0bda4996bfaf882cfc1570538af45fb2c9c8c1a29051165597d7a27c2d592ab65ee4de1a66b0b53267f2f48408f55cfd1b6cc150a2fe06b55b667e8ac163e3073f4cc998ac959bedd67ed90abb59a61815e8475da7c5e692c0aae7e8dd14565659e8b55f8b2afca2acb3daf8366bf495960b390bf558b5ac8b52b6aa1122b6f3555ec85bb43)
(k 8 13 0x908bd162cbaacfc2aacb58c6c27f1f8682c52ac117abf0938db26aa4345363ed104eb661b1b82adc16e8fb045b860dacb755af44fd624b90617f5aac4f62b33f55b2e67190771ae9206eb2d26b12de7e06b55b2c037b59ac95559050f6955baf6664c45cd7b3d2fe17a98aff0f390b75e9973315586a622dcab058a2d7e93162cbb9cfea6d316a5949fd4cde42855a55622eabd0b56485595bb72657a6f024cb6c15a992850c15a97ab1aa8b530219644ac6babd1560b12cad596c12ba162ab60cce3209317e6f45822cd3db9bd56bd16e2c51f55b260a2fc5eacc5892e2722425656ba295596b1459bc0a2955628b6598c30f214fc0dd62d365869b2c4e4aabf17ead2cd16243558da4c4f6422f666145214594519649ce521698932f4aaa0a4ca026b2fc13db9dacc9a989edfc8fd4c65c06b3b79faadbb43))
(k 8 14 0xdd27299c7ca996e1dcc632d1b49ac40d365af5461b31b5b8d32dcb2166bd6e864cad391465bcce3e32c5bce495997330ee46c6d63d90a89a7531ba2aa9358d0d960dd90a734307b32d6333b5822aa337af657a50829a6b7b58a6ab3739b80ee6cafe376b958b70795b9831f3642acde2aeb246cab5bdcc544d2609b22ad976b99858b4c32c6f24d5626e69aad6ed12a269b06a77122a8d851a4c3263e6eaac2adba242dd5fa34458a9b255663a18516d6ab8c8dd157330aab7563216988d12c690895e9bc416671f1066348515ab149c6d6e6d082c7d55a98c9416860bd69d54b582b75615babb5d55960d3b5b2c659a7510cbaadeee743908325565ac63b9a0b439c82d64b095515a66f5ea8c5beb234ed6b30a8a331fb584aaaa1c4d3b5af4deab082b6460882deda31f55ade673d))))))))))
(br 147
(br 77
(br 100
(br 150
(k 8 13 0x4e455a73251525bc3411f259c80a13aa1ebaa90b29e93d8a9e61a5b0a53c816ecf0d131b3859c383448f67afe350e0beadacf6324a9891254d6356e1a7915bd595b2d886e36c687559fc255aa0fdba2542ed0e4aa75122eca90bbc191b69b061b4524a559314357624a7d4352a0a493d3a8a93f2b64f68c365e0c5831833ec94b6a373158ad4c18c1d7ea65b4a4dd45045b4bf47badcc434869beeb9729a4194da4d9c32f4922b6716f7386a6353cd90d0830feda17156c34b58a9bc21a2d4b6b7c1915274b51812f367cd847c18febe2744961aad419442d56e85ad85d1124f52537dd67615a472ce494ad96ebe8f0835697c10b5ba490d2d506b71319c8ad86886a63255a9be16a3)
(br 164
(k 8 14 0x12f0d2a3b692a9d02b6bb314e53b4d0ba50b22285339ccf4558794493d27a4add42ad22d59c8c1ce48513955a468add0ad6095d16b750b548d6d791392d6ea5745f04ea8d0e47c385b28ee60ee43a75a783a18698b548d75454e662183a2a1c2d5624e67aab01dc8e9d43941244dea347c94559435a95959c58d8b1477359f7a372ce244b5c38a1ace6f5cd464f56755cec112875d89d5594659d6ad3a08468795693d18e4451ad6d211f252b73dafc544e6e64449d28ac112ab58c92f16a051e6eceb7102abeb8dc5b50e4a88aa048a96547a30b534a8a27a695162a0a3a6a74b50d23ba552251b488aa74b530216eb660e3656ceeb72ceabaf88708799a9466cee05560e2d26b50b49dd0ebb0933c89d439024aaada70d)
(br 136
(k 7 11 0x2da276bf312b64a89d51c649889ccc6badd45423451a754a4844bebb79276a2e2cfa2bf47282a3d4c487165ceeb3b47a632529a1268356e8a2374528a4e44049db4abf451bdd52a0ba9bd3ab72a54626339133afd165f0d)
(br 157
(k 8 12 0x304574b8e74fab524a9ec5403ca1cb7871226f5db743749e87797e1c5a8b54f62ad33787f059256865f2428f55887087c396c8a897c956a244796e9bc8c88f1f43c982ad929baab1215a849686b58a81e642876ab4c838b05dc85ba2a279282a6b462a374576822b6d3159e96d16dadd34b9cf49ea8add8c8bb282276d2a5087c382ee75462a741079c5ded568f1190eebb163730bed337826ac5564f45296a8d13da0ab45db748216c931baab0ad0e4b752c2376322f6ab11e43dccbdaeadd2b256480d76826457bb4c567b33)
(k 7 11 0x40498d344ce42809452c52198b742769a80c54a19391066ed16ce28b5f28a5150f699789d355470d20248539988ada1613c4e6668755b567a27443aa4a513d54982d586837ab4274679793d27b2f50d0eab8a8698b76904ee2ed2ad2864bd4328639d2898a0ee20eed3c5ad49ea82286b569c545a93d4949ca7aabb485d6871b1394aa7b8b69c352773)))))
(br 96
(k 8 13 0x95a486f5d95b150912e6a4848976ff1550cf40b548a72569a4b1a7223c8756a4d5725050ccd3b9e8bb27a484b5b9c062a27458cbfd7c90dcf3a5fc4721c489df167d0f619c5f55962b316a52452ab33b1595f7071bb486f0415aa4ee743929671dc4a83f978a1ace87257164be37692c60a53d957339c93d80dce1ad31264051a24543588b70ad9072f55d8ca1d1e1a0c0a1caaa2aec10a7d28f459ec05ab190b3aae7218b2de1a8316555ab414156d8d567f02b4fb8b17656de64a4f4568a55da732f14a95869b6d234c83032a0ca586aee8a2b5390838da55190ad9792a58c956b2d)
(br 104
(k 8 14 0x6eccc48cf41fc0ff6323ced5662d3315699cee7a6b22a4446f6a8569fcad97c671273d24b59559e496a76a3057e8e872826f13a3cc6416c23d7d0e04b49a3ba1e829d244dedd6aaec4bc888a1a2a75ba1690da44d1576dd2d251ab65ab1115509453563213d396e95b5142da828aad24368a6d0ad2d9068506a90b5b5d8a541a8e5ab712524b2d168ad2750d05bb8cb5562ce9309333d64b38fa37686b74a92d0df4706137a943c8a1a08832b6bb96add46292b1e6d0b2769693b4b45c65a67ac85f15a172b65cd2dd599d26ab0b9cfe1a98a7280a9441ae637525a489cc365ab79796d0ee40526d32025d8bb524ee50b744c64a4c498ce4ce19cb71a66f5dcb562b5)
(br 106
(k 8 13 0x1011dc079c1d1e76670ceab026ce5113c9491d5014e9bc508a19683b942969befa28aa0c054a1437d13b1bda747908404b23a9ec4c9426f51ad4888489c40f63b945234914597a7b015089e84ea868b018c82ddfc284ab4ece44f53a10c17d7cab16a5b42c0450ab5ba5fc5a8b52cce4b496aad96adc2cc9ee2e4a8693b25f2d5a821c6319d7c4c8a93c8b75a96c1e53a4b56a6f8c8b3a1c19cb71199da9287ba925131b3d4c43d6e5a2767710d3cadc4b4f254a1f0e5b0b39ad6e23d0e21c8f5f1224f46b244d28889d4bd3d969bdba28690e6d532a62151111f2e25440a22a93b851e7743bf84ed240cc2a92d038f0989b65a13a81a4df43690a4c486a04b6a5b3a1da6bb)
(k 7 10 0x4644d29406e91589dc079179671bced6267016d4b393c93a6f00eab188a44be2733358cc0cecceab14a2328093b97a6451e861d65a3bac4de1ec670b6349bd56b50693c9454388109cda6873b2d2a2cb5112c6a192f516a650cb39d9bd62bb)))))
(br 82
(br 105
(br 95
(k 8 12 0x12627237af2833ec940fc475d9490fca14391b245260378dc9b2d257110a4dcec64e6369341c3407e4b0c25b9589527b4902cc35129112537896a1a8923aecf61e49d04d16c972b0892da444b4b688aed0ed5049662838593d0deb0c968e1612867a16aa10b2918697398c2c524c1d64488913d8a2c449141d7e1a262832464b1b9c85b1224b02fadc6f2c87e8302a68a4b1f8a2aa4912da1e56bd16916ca9112b59c89d91d222444a8fc222594891d76274165222c4812a65a4d2f42ed520f74530a26ce5225b43821e6286d4c4e61a4e6631b2e64c68f0b0a92d4915ea2207ea996cad06dd)
(br 47
(k 8 13 0x1315190d609315bc2c868896a86092f2c49a5ac944bd570db1a442ce4a494dda1855af61a1f45ea2445acc88892aac9ed457a7912ac10933e8ab24ca344ad4b21ba98897dce1a8917a86a54276dd3d8bd45acd2224486b051b28c2e7315ea36b741ce4a19318583e895a1cec494fa9899f86c2c163259fa871b498122719790d51a2426a5556c90b65644d419570b162cb62c4af535993d10295286262bdac9579ea1d562ae96e7c32f6396cc5472b)
(br 67
(k 8 11 0x2c41c5424355d4c592ab0b68592212dc9d1c81958d52441a271889432bb3adc499315d89e974891599285e92c3057b0b9e9f45ba8412b39516b22bf0b2bf2b9ec36fe13195af44357a85a4c9ca1613656b70b62a64315d488a2d4e625b5eaeece8300974595a0d7a292a1142448b0c94dd123499c8b3aaf3195af42f4913885ea45123227152542c9558a9acf0d091a2b7459c9a59cb61244b663675ea257647)
(k 8 13 0x5e9620bd7622495279ec4f48590bc1a54a3bf843254a3b38954ac7e830dd58a5e166bbaf89da5f39b98a30bd4bd564bd268928686a542ec5ea8e628304b95976b3cb8b120c44aac1bb332d4f258acc2f4e21251c4972b5984ecaca9af506a32383e967250a30794a8b1ced472b598dd4544a94725a1dd414cfa37566276299f42c576b3928cfc9686224b3122950a6a386d642154617a49d0c2ac352a2f4afae70d41864ceca32ac3065a5eadcfa177332565de7c4ee56a359cf6fe177150a3969bb2b139163456e817a9d41a8e5b3125a2632bb285eaac55ccc5ecae733d1062ec5ea5e4aa0d6e29279255560c164c2c4a89541c6d2625425a168351c36ce6f))))
(br 66
(k 8 13 0x5693d508f214256c552524b7b43aac9e8d108b23ab62a0e211d5b4316a8f92a8c1c4f21bd124f54205bb389edccde471e48a8ab91f3d239454f6f687559491a33d0b547c949ea4b3151d7c56a1a588a13243055abd354a889b6105dd1eb7430795e850d562f57626b061a0f6b71825e95a15dcfb041dd82d91e542bb8adfe7b2313d5b886a25760f28300e26d43d5cb190e7f56aac55d5a4f47950aed822cc5685696c4b9584b20d6aa36882c662892843c93d43aac17e564f6a24f6ce4f492ad51e2eaad256a8a24b598a8d932d1312857622c68cb566047b1af4238dec9202b710159841cc41318dd9e8b5f4b5765d9781c4debd0473d8d914d5b30e616b73d0de18d072f3baec285762ccf61dc88a62bd41adcf22b46448e91b242f4d125a0256adc262596caed0edd)
(br 157
(br 150
(k 7 11 0x566fed91b2b104396c2d4bcacf9bba9bd460e367254bc975b3a8d56d10a121d760955d9ed662fc5d93a8755b74544ba646e23758d282191cfde4dabfab82b5665d8d130742570adcca8a6d2ae3744d5de2efe0a0afeafab28c304ddc289abbbacf43254621c775d84459260aac379babcafcfa19260a1c5a8da3245feae8dde6eabf0b52fcc9d08c95e6eaa3478bd344ad8dd0f251ad70e2d6e65595d6725)
(br 145
(k 6 7 0x1833222cc87c188f17687b2b741775fd25762ec46cb6aee92bfbfc54b8a861915a49b5b182a4d66ff3d)
(k 8 12 0x4f49e8569e4a88c72246c4ecf6f63456b1502399f2d4df43037a756a8f5182693964441a1dd41351f495f843a724d2d557250de0f2474385d8f20ee792d8bb37e1d66274630b5274c68f04e98c5b5da1c4f42ec5b23accf27b5f892cfc5f90e9d5588f11b479ec1392d9dcc62d4de2f4b18b6bf3dacc21c2cd22bf92aaee6dd1618088f21c4fd1b4ae03456e8b395b9d059dfd5b8d17e2cf49405b93785e84d56e76ef438a8325b2d517e2ec9d3049a17f7fa8c567a0876eaec44aac2d5462249516417a892c97c21ca34495a47558bfaee6edd46e91d7f430bdb050e06f4ead4c951860b426d17f6362ab4d2464a564aef237577a1dd57e8f05485548b757e344bd3742f4f2ab2b8d91465f8bf48976b5a4ace4b41)))
(br 209
(br 27
(k 8 13 0x244868a3d6e7a830afc04f60715490d4f4f2bd41b74203672d9238dacc1aa6f0de599588f17b0d059418df2d2a60b237ebd7f1572ca3c975f1256c8379065996834a3c5725a6c9bebf0b64a8c28c86a1d064c51516398c9495cf6be2542388386a1c21a834a846d22bd3650f7d2c621d3b5f6e859e63532a6870dd284f63f88908edd43d7c10c5493add43a0c1ed6220d461b2891316cb750e6f9683250f0d0142779caffabafab73d91aecb88dd8083f9253bd4c88a5a56d230ee436da4352257d2d8ad4e926f25a2c92d86a1d7624a1c5519eaf42d5ba21b630dea30ee63afd246355a57e722a68f92849b061b2d858dd29225a83b38bd9fc34a4ab3258d82b6ae54dbb692ae216a4d8c31d5eb2292811465272620f179fa9cb418d3cc461a43486e2d6d968ad0c7570631f8c156cb67a45451a3ca1a4d7e56bf)
(br 1
(br 95
(k 8 12 0x96c35251ba4b55315fb6c2d1b041cb6a60f3112db2d2a357afcae1a2568de0c4b6a70b92ce42af2bcf84b61b672035b8dd1411e569435f8a8ad23c204f6a19695f374324b5afc560221695de48dace4a08196d4c206af2325e9c89cd7f3e1fc60cb55a1514e4d35f27256cb5024e4c14bee70b0f6b18418f72db3c6e1b492be2735f4b40ff49af95f96ab4afdce1610d284318ff3e5252d56d7e560f64725a0f647676e79148eb73d)
(k 8 13 0x8746c9c9ec106a92750e0a141af4f2dd2cc968916e8afce57f91892b74c1acf2d0495b291256ada0dba04e522ddd5d7d5b91cf4f23746e9dd624344f57f59e1a24b5f1b24c6a32d44b249692d3648e1650d4493d25a9ed6c8091b48d1506dd43aec225aa42c37898964972b688b397386a0c405b28f07995ab410d5ad6d2b1f85ad6c60ca4d4c8f2b0de41c2cb32d1124ad0b4787704b51351ada1c762247723e4a584a8a1cbb06f348a4ad496d46b72b096124af0b41d7d92a3))
(k 8 13 0x14907b50cf48883bd251147c94222433dc349caae0f74728a21b0b4ae737da490d88b549e90b86886a4b2b88af451e5628f0b49892ce446f3e43c35064fc9ed4447a1a274972b21a495b30b51841964a11472857f0d5d825cac37c2c3f8ee13b119598ca88962d29cc944e915a892e5615c478fe2b87737d2492b6616a32620b3498a9319289598e7abbafb24a3a5625495af4f6152434f2bd418059bec6e92293019ed9c5e64a8f1225ea230d5f87928e809ec17a7ba2c6d660c77721b4721b531815e83c923392d6926cdf4a49b2988d92fe4a56d2b9ed7d76dd0b7151a3a8a4445a68f1ba4afe1a17f732eb5b2fe3073a434a3a86921bb391437f6caee7b23)))
(br 27
(br 235
(br 110
(k 7 11 0x1ec418f65f1013d83caf507671112c691c6c2a4b55ec2d06bf0f695acc27375273632a889968c920d3a272552a52a13d26b2448952bd4382ad149893196aa488881015a46867f34a757eab05e418de2cc89254fe20c9693a2d91c2a57a20db3674382bf8b43cb57ebb)
(br 150
(k 8 12 0x13d55c942c76755842f173910f2b5fd243176d15749b392b9e92b18b95d7c5d9259c96767e575326292d8d7e2eb632c6afcac4bd3daf9754bea78b098d8c4f716c9b572bb68b1b2539a4d9f9e6f0e242c2fd76648bb324df0d1a25f8ab0fd933106a9a391558ad10e37af57f2bb68988e2bd0bf448b52fcb32b1a21fc3caf57ead0fe8d946131d5b4556c9a48d534497ad464656bf1535587e2ecab2cb264b8d2621d4bb2fc5db264ab1)
(k 8 12 0x5688e6f42cab95a8590d07f86a4e36bf0bf43aec2198221a92b055a2b3254f5b2ab0871be56044a1f5e470d99ed9d760df8b28c24b5795a1c63561438b9a0c20ee64737d9c8597b95a3d5627246cab60c3495b54455254e8c146c9ccae1b1109e90186b04b1a56d555a84b184b8d8c5a0c2da1cb0b1aab858c1c549cc94baaa33d95af57f5f17e6c9311b32bb68bd9e837ab45fd845dd0c5da173d8a88725e08f379069d51ad424d112f4de4c449a17734aec2bf92d048a8b88b9af672ab2ee7a11ba4afc8da222ed1b2ce345dd861b23)))
(br 85
(k 8 13 0x13d09edccfa47c94608c1568a1aec34a49159e888a0c952c685d261a28c8721b7f23e4a4445261a1a64ac135444539273732b61a92af57f5f0d99e8526c6ad4f456c062a12f4ac8ed910ec10ad2cd0cb31828f92d04304c95661a4550d9ec8ca490d526ce2aeafcae7a2a79f2736712bafacf3d12fa4ace4be4a67c9cd9e57cf3793915b49146d1222b990256c3428da33d13d2c953c8c971b2d0873f96a36411f25a0cb552404c920c325b2870fe88afd3add)
(k 8 14 0x17d2b0dd809ec48d824390b4acc13ca0c59c3c92b5f95acc8592524b2d95854c86a4b83afd8423c966f09d24ab525751478d186c2d92a3115494111afd153a5a8fe3056f0d418a2b04b507d2ce3b379fd2628a1832d9e9f49c9392ff5f92a028f2725e8dd17b5fa4849b065b0d8586f0b65b88111ec937a8c5e5919691e223690bd446735f1832d86886b04609bcb72ca0c16e5a0ff5f55e22204ee6395afc46cc610edd3d8dd284b728c14624d4cb26ea1c9988795a863746e947414b6a66fd787b1533d9dc8692d6ea1c0d943962dd449426f1ba9288725edd0c1b3cb61a83cd859c942249525b672c966255432baf97b2553d14343918890774ea5a275ba444a99de1a831123b889599fc5185512d2ac35063f9bc4b4b61ba5d3b8dd1bb494449ecb4b204320c7f574441bd832d86a1d7ebb)))
(k 8 14 0x222a4aef0d21658c9486a7a92b5486886a4b2b88af44ce7a1567d27e13aa3a9a3e4a183124c143a0c608a1ae95aab125444ad809a2a320214988a74c1cf84f6eec126afe1a10d88cac88a0c22a92964a8a3c88c3656a30b250aec9e89ea0c4f51560d261a08fa4a7ac14464aabafb244ae024067a183752eb77055aee93631933d2c2c699d4e879569439ec062a0ad43b04c917a08e44aacb343256648c94ad5616a6f5fa3c519565face4b4122a0366fea15dc567a2ac79156306933d111b68c92b31b17760aee92bf86c8c4057e2225ee14254b6284ff9f5d9430879292f8d9fc49576796c840afc86aecbd11e59b655216214980afcfe7705fc36bb113653a4a45fc342057e58c956add))))))
(br 72
(br 110
(br 85
(br 100
(k 7 10 0x3644f672446422052a4f45353dbec850b7521a4c67a44490a14a1aeb544e88f0fead9549d26822c9ddeeba2f255c891c6cc350221a831627d0751956256d0e8f33c94505b24650d21ad9246cda7331bb8da99d9f179437369ccc447af64ea7ed9a1818c58a3ccf874febb45)
(br 136
(k 6 9 0x29b0d494bbb193ad904acce1b3907b588ce4e57a1aa9d4e57e22c43942d310e06f98b544d5fa75775d)
(k 8 15 0x6968ad4b191e58e7ebd06a96490af4d667c4597b85438d915a1551ebd58aec4a9aa1426c964875d99f514132374fd3ad95f8d32c78108b9ca3cb1a7a6985543aec3396b3f5edf4d084352b493490a43497c95b2812569c8d14e825576876985edd4852742fe4a2ee8a552683ab445d656366c62ea3ad9672bd3386934cad8b1b2af56a1a634da2bd1753a90abb0d11a2872c57613a693657e5d48b272d35ee1459d9712ad108f3f03aa5498ac6728f5e99c2c8853e8854a8696889ce9423d62594d6bb5ead4de1acb516ad108089edff574358d3b358d943aec2d5399090d4e415ceb6543af4273452a8baaf4eabf2594d4942756a692142764ad940d6417ecbdd5764f44fca2de456c6ba2abb438c8bf15ba2d661abbbf965175a2d0c2858b9f95916365a1862e8a4dafcf67323)))
(br 93
(k 8 13 0x51e734934ab4ab88f9daa45f88f1119ca1cd24953d27a8f0b580903670875fcc4ee9d163439169d8435318dd1443c95b211e6913b5f8c61064923d0e774e85d254514ba6f50b241ae462d85bb388dc8c6e2383cd751e1ac953b8a190623e1c20eff5f07b5092a7713d27b6924a9edf75e0a19e9e495c38baab73dafa3cae27a4f64b3908bcfc841767a3a85d5aa84de0f249682356633911721059663678d8d520da604d47d14aaa943af4a28afb4ca617a29acc1542a9dc792d8a9e0c6c8cebe91a3cae2f4a29dc2383bced113645aaf4aa8f378d924b111b22d5126f2224951b6c8358a2dd48e55079239192ad757a8f1021a775166b3da495949ad94db1d7eb24e426275aed962251531356adcf646773d8358b677224358b63ba5448c8e14523954d6448699ad2a7b1256cab41648e2b82f64655358792da3d0eb1)
(k 8 13 0x1dc3b8b38812f925889ec298535149a494f22232b31891d14f67758b4c3f89cc851605b47cec69caeb212b39888d317c4593b61cb68fa38472d4aea768dce434efe48d3b2f85b1635d47d1c4f48d3c8b12381beac471debf2b3daf4569922d5474c89296aa92b57a034c9d419dd320d630a657ab506936532079cfcc5215eab4858bd1dcaa2471105547af516b13785a88f54af45488f34c2f6ba795aa649282a96c9a2572515b9291cf248c77445911e411c775993516154a3af4d911b091d263739bf9dca38a3a337513ba3e1cf228a551d5164747ac4f61aa33f31117215eab46048f184389357a33e268a19344abd9292aa904e6d38105ee1e72792d823e14a38598896cf605323eea752328dc943789c956474535823af4989dc790ea48e864d45ac50ebf)))
(br 106
(br 145
(k 6 9 0x2930d4844e438c569256c37db6625b4952be5d9562acbe5452b4986afc5255b125163d8ad9ed6e2f456e437f17f21a17bb90ac91654aa9339559492beadafe185adacb7fa19c4a195186a55773d)
(br 160
(k 7 11 0x8f17e4f549495923246488769aec5dafc50aac2f7717e49498d762234cbf4082de934d4f77227abf1015f89eafd1f8bc69645b9465a8aeaac5f91234cee9d888478d6ab17613d80d9c2770b312896335afdb212ad3056e2d168d88f95afc2cb3dbfada2eb314553da49214f64aab5e84b1ec57c35d270a8b07140772b710195a8c3386b2b4274d6bdc2aad426f)
(br 105
(k 7 10 0xa4cbc5ba8c0a6871dc855ba8459d0e1675bd248daf4de2dcee9502c9dd6e0d69d05bca4b2a14384ecc50d16e54efa77236bd13b1137afc4053a202595183b8fa5257b391030d4a90d324524b7869645ba15436907b5b9462932f272a4a84955584ed7e509e53f9e90b13986e364b73)
(k 8 13 0x21d1108d9fe1ab70812a71143ddc23d1b5093a458691dc6cab57605ba3a22a13d95b2938d5582d82dee4feab27e434f27b5b964436920a1c48509e7ae7b256372a1c49b758d2b3025e9256cecca2ab5b93d13947a7f6526280e0498931b2b02bd071989392b7454f6022730d4c64ad91424f6b6959252ff894ad566048f262bba99a313a511ac51b647710d3c91e9fa861749be835c344fe162170db9e8e8e4c4a128e2ee932b28b5b101c09754797753889bc2ec43afc928a1ae8716caac5f95d3655617bb855cf50a15c714442ed465f8e250c559468f6890d4ad2451828c3556a1379252bb0d1315d8a15f8508ec95625562fc254d9284a2ab0bddc23c955184a9455616e21c895da74a33b84aa8c98a1aab8884aaadb2037a48ab68e7d426f14d988c19ea16bec9))))
(br 134
(br 100
(k 7 12 0x4444492abd574222a928454943235d9252d49509543b4d562362a4a191aec12a8348d760ce9d4e52516a5eb0556510875d843a5556d30bddca29493042adb25ae46d2364b5156c1af812aa141adc2257a50aecc884ed151aa3d199f19f41a2a92a7455ad4c8982951421f441a2aa14e96a5244e903a516a394ada46054d2b711a2c64a22ec93112ab28c3b91b5ea55a66f)
(br 94
(k 8 11 0x12e1655ddc438a24ad11d1885ad69216c3d9452a5927222cabb183dd248d8d8c0a548d959bc288f2346fe303591655655bbfcf57607bbfadc9eaecba91652636bfa3c8c594b5a8855976870aa42a8e8a0de8b50ca8d8c53495a8a8b2b5f867d765551d83192ce59e8650c546cf1bb493d10e214ee9591975119a8981524c5a17cbb49aca8cc45a55155a1773b18a6d9c41d64256a35f0de889438dda656565112ee5aa4b310b25998d5bc6c5670288816693838dda409b954a90b9283dadc935443d9270b12aab5adce72d3)
(k 7 11 0x428c6ab0c609531cfeff3d15a20ccdd25325dc6f0929e6560de518dadc2c89d37892ab49d35892ab45ccde9d28aaebebf23213d919acd3558bfcf45ac645ab4d6ed116611ba4ad57e2fc23685a4d7eb510e5f849afd6a0f6a14ae8c4a850a54bf4e9bc9790e2ed19176d34aa156e0a2bf2b4b525e0934e9457e4bc28ad6a74a2bfdc9bc438bfc8d7e1428769ddc43a1556c1)))
(br 138
(k 8 13 0x4c9dc15a592896ea115ad90b22c77792a7abd14292b22534c4a9abacf4559774ea8725bd8d1286955a8646929e8b592a3ca48856467aa1afb243267a928bb15abf1012fe8620492b251eab02868787142835d94328450e76935f8bdcf43173b47c94b1a0232563a6a7b435585eee093a4a7a92af4a48bd20480a4eee1a325c6aacb212a17e5ddfc2d5822557b6314d9db269280d0c9db222778dbdcf4558c11aef2146c92a610f8b9daad1e2d2c9d8c6486924cbd55dde872537d04a496d1768564815aaea16b217a6f5dd7f49bf8c1325430c9508a0af55a2f5661ed6e36456a64c90aeb0666bd5ddfe7b23)
(br 146
(k 8 12 0x34490847a1eeec12ee4984d2b25b84396c6b58d7db2bf12a56417eef2f5594308590aac57e9ab1608b102dac6862e70b98adc3b8774c48fa4a76bb13b3e89d2767dadaad92b52f298959446ee235474456223cae85fc2eef3112a689771fc609c4d14785e6baab3eda5922dc438df7f1129c8b35a9dc21d62bf21616b755750a0abb168949ad56373192163835a86f292b19c9432141bd2ab1b2da5a6257751137916a90d94a1cf428d9222264ced7e2b3654f55777a096328651656b19ac107594ecc5af35ba296550c2cd835b90d1c5e68e2428f649210c15da14a3ac686287592872fb1d7632bd)
(k 8 11 0x324272ab37b4491a722beb6ab67137a8491a722845f23230542713791958d948c9395085f2469d8a1b29c4de2325f588689a7392fe32616596b75f28e121bfe26f7190a3a66fe4c6ea143655267323228adafc469472fea4ce54323123bf95b2762464dc5dfe8f192ad14469a628c831f4d16480c1479c4d15ddfc69b0aa2d1e32852caa88bfd1e8a464c917565028f79d2b4365bf850d6eeb23908ba9650b32495947b4859b165fe86ab42ee6d3143598afead766bd43bd8cad7c09aabbb96365c5c8e7295))))))
(br 95
(br 106
(k 8 14 0xda6097a22d2aab046c553796e649fdb211b6ca5a1568ebb22cda2dcc92ce31b2a690dd5068647db47d3cab42c92a1012caac4d0b280993814a4fe06126e0529458c2cf49e8409d4adb6934569c4466ae604b24556756d242428b2a8d3013ca84959b24086b124d9a38bb282ad064aac4b6a250492bbab864e04a1a5b51a28c0c952d6ca2480834c068a3fae6514a283a404a1b69a6d2284abcc65b39a498118c287028b0eebb10b3586b5d88dab6bb3b8bb58c1a5315d82ef3f11324872bab8dc07e6b348fa2166b2ec5d9de8a1f46ecc6ae4911b358859ac2496eab21b6498a821657a2843255763ab9febe1937b2033913964864ce7a6332765e87d6080eebba2d9e021ac558dc630eebb98e7c9ca8251539809346c8bb34a04da9d)
(br 110
(k 8 13 0x12d36aac348b13ba74264f2265b21a46c82896339cfcc53a1b2ab0d358a74eb6513106cce6fb0106b3bac53a116b1264958d98092d2c576a9048ceeb15d899436029d2288b06ce056e2020eebbabee498a039f648d91dd629d17a23c4ecc64051e0eec95d867724ed9720212cb74185f64e04116766caef3e12c5dc8c40702b726aa4ab450bb4788b55864af4468d455089c095a2c5766d302569760945564d7c9688f6c88f0d4255ea0d524442ec92569a420eb220702d915ab71315d898ce50da484d1767736506c91b22b4bbb28759cac53b2511b6c8770c986a36d9548c91dcd91b35f192834e8275562ac3daa4219a6325528b10e046496e1165b5898c5886cd0d0d64aef3e0fe0ddb29d408588fed902c9a56e58a770a95)
(br 94
(k 8 12 0x4ac30a840e2a164aac359561238a9549a46e52ad0ad588929b64228494ab62a8b12d5ff3e26883136ea11e3e84d86a0c9ea5645083cf89a75a290d50c1b48326e5c46c35418892224d3ae049692d22a3e4aa91259890d49672648894c4a4c54458c9a48d941c3441c942c82ca4a6b958ab648890592ac4499418df02156c921bad0a1a4864a84249861a92e049a106959ac1552b358959ac838d8dc888a2cacd64347a748696225b6d56c5fc96a736d86dd4ea2f65647d3fcf49ed6c246acab4ab498a843094650752b6be275078505b1539d478bbd04b1a191186934584b11d4af8ea11548834ee7e4a79)
(k 8 14 0x16ec1142c92022aeee286c2405235068a605591f43ba46a0d14923f811b1ba268a2bf45157726f091912775d87f50ddd929d0af955528a825b8954aad2a16f1b04329aad3a0632ee8a992c2ab0bb559010b2abc08d2107253e849aac95a0231ade8a9d28a23695e056e9560945313252842acbb2ee18c88aec5dd145db1a1546f751685f577570c1aba222ef472b21e7c8da5a928a10aa37ba935529510624e3618d165a4c0d7c1b9d556031a0eaf1106e03f41d5cab9242ff23aba5a6dc49dd769d64c34ac916494d24552658837994951624acb4ac9325bc542dc4c4dab1968a3ac44eadebf256c847cb41039586a549da5a4b50616c608f27f366924e447cb4548c6d9afc9431850983492c83645b7713a11cfe459beda1548b2ce790a49555777acc5592ad))))
(br 93
(br 71
(br 110
(k 7 11 0xb679016cd24f4ab2d68af416c3955d0a1b2674a82a8459284b429c57a0ce649021b70e5b2a75f6aaa4af8da293571246d64a7425422aa4792da464c46c9569213a49236d9afac45485e86d9daa42586d524b6436b69db644ed522f53b90dd4ce2cf3b131b2d4c6c89e9b67631b3142d6e5aab)
(k 8 13 0xd915b152761548937a22bd17a88b54ac85199b6cc357a2a35b282a4d4c0ba5bc3abf47444519bdaa55c62e4a9593db3cecac959b3d4c5feb2889874f5259d886c94d542d6d572d0ad9e8a2cf61a5648a97f20c8d5ecf5a32302368a9d4b4a282b36548efe41ae841d1433d668e145bfcf4aac15e826902a90a388892a8e8e8d222ab6ac6440442a36ae91d3a25aa30435f5529509a0dc433ba761a484473124951948d0a7121a42a8c0cc514b24312d1a134afc948323a7442aa57a0594e86d187199651aa312a0da8923aac9698d4f4e210c5b4aaa5aac9))
(br 59
(k 8 13 0x123246d31b2dd14528b25868163452ab74484c1d15a62686a3aaf4464dd2d91914538b4c86b76ced5448b70d2a1b542158234daa16160a226ce7d930d4aaa412d8685d1b48e89106bd64a8c18986b26461b46097a64c346b699450c2bd03788f676e8ab93b5268b6769b54af891d7e8a456663544049659c879f369010ed46c94486b24648e8a49035d04ded50919b51a1b49292c13495919ada6bd28a4566618c8accc925184d24607e24d14961a76948c879f36b25a22466d2ae4905559cb3150a4e7e8a5a4919d46e157cfd143acc4969571218d5369c3467c60d748cd9cb207e8dd14919561a134610cad198af5069d)
(br 179
(k 8 12 0x610d935adc69a646c84b2da475ea8c22ac94e81c68b2d13b155e8bd1b2c90bd698bd55d0417a9da2c64134b2274df2d6a80c280d14d29d11b5e89a2a92d16ebd6aaa5ba8906caddaa525018a89ed7d492562a7491385b88c428eeb6ab9686ca428d0989a5aa9d6eab454cb66488119271192b716e2a96d5612d34cb6ab17457dba5591b69adc6c95255b244612d46dbb5f25a10a71408d53456eab0856e8810d2b76a97ad335a54054a561ac91522ad2add6c821a04218d9b1e3c56854a55bab712a2561a6362ac9968a2cb454b746e974a988a9318de6cabc79bc28c99132551322ca1a45a290d8a92ab709ed7f3e67c437065513a65a2868a762a4ab257a83)
(br 191
(br 134
(k 7 10 0x56cb68308596888b246495b9696c34d82bd0dda2a152b7524623448db24e97a83091af5826c99295a2cf41b2ab4a8c929abdba83655695156ad2b8a327436556952b69206ee478754464946b65b145c1af6b1863444c0a32bd95d5d0759)
(k 8 11 0x1754948ca4644af44489d4ab246e8bdaf458b752a375595688c275ba1574ed6491cf57a832562662a25aad6c93d0ab96a322ac96c8e7ad12c612b3d91a56d35e892a9363149cd88955cec4ee8a57d3b9ec8dba2f42749ad505d2693d55cb422444aadab19040a55aa254a3e7d7ad315704d9ed7e5617555ac6c64b46f25aab9db77166b24613ac9119505aa5eaacb2494d505148a6a90552dd0b1648b16e85b6991514958b76460856996ca8b6556950b16c8f23755610b15242dd91ab44648c4f57a465aaab0956a8454e292a2421a557ad305e8aa2f482a92751248cab5685b902ab15927268d968b234ab74d743))
(k 8 13 0x27523171a9ab6ac87fba8acd8f1eab1a64357b91855a54d91a65594937646bda18d30a0b66b2abb19ac2eebd255525dca08892548763042c363210b0d96d6d56192071adaaeb30d9188c6c97a17a9d1ac247535ecc47e83132364bd51855264163255e9aa17a791544d6eaa4325aaa31aa1b469649314ceb29d4492d01fb255988a7455b740f655d36564c4ac9a33769b2bab99ba990d2fa3ccc6b6bd418afe3d592b32d286af921be846916bdacb748695b9890d4545d672dda1c8d5a264a31b26a8ab0daa95ea244b52355ab448d123745ec8d5a2749905193b2598af5063f1ba48f0648c91e0e8e2eb9b2b2ab1067bb1e3f2e47)))))
(br 91
(br 179
(k 8 11 0x10ad1192b28d39c8adb726f12b8d2ca8596af46088368826a14c18c84a9014eb045a68a20d6d2a656bd698c12744693a6f2ea8899faf95446cc65249cdd446f3f45c0a55930d080aaec21a2ad03ed35a32b9688da670120241b4495af5a646c4ae3450a159315101256c99bc95a62a2d85562ac34a621a53137ab4558ad966bf2b968214c1688f32b8c854a54a4c6c378b0aa4a13892b2b2661de8a4a886ee49ea1a8550c05a60d3258b72b09531c6ca08136565baf84d22692274891524d2989d1424ae0476ab64b544e86ca842737dc088aa9077327029da29210a118d929d067c086364aa52a1567f142af8ee4acad35aa42c6a10da4d558c63b8d69d6a89eab44f433d16562bf4580d9440532405425d25aa294580c350add)
(br 59
(k 6 8 0xbd3746ec0421aa36496c275a62f498d8d0634c55da6dd80c2c6e8a1e1c4186ecbf175f9c84eb74d380c6c869922b2d36e97a0b6c90d34eeb49a2a45493a1f06a9bb7d5496cc612c5096cf32b)
(br 47
(k 8 13 0x2a44e812c9552bd00b2ab97a75122b552d515a41a5615a9321a92a0e360da9d55b242a432556aca7512495060ced50ab86b252a0a95ea0c6aa243f87f358bdbc96d2f4dda1860992a986a5443810d39585270ec909364d1e36632622a49d28e1a0a386af506156d5156c9568699064b1465b25a20d7aab3e9e435512065a2a2abd41915374d556ca410a9328d920d6952645ea8e5628c6cb7451b4e161fcc107d5ea8d56d1)
(k 8 13 0x1479ec8c2b4428ed92192a1518992845ea8c09b0dab886955255eaa50606ca86922328e28582831bb013dd6c20d7a19280a85aa3248097a6a8d321593813452a56c6a9bb43909631496ed0ca1dec292dda1a8b5bac8509a24d13a3c9a3330da998ddbd8949a24dc5d0c345920556ca5b952f75956d6e7aab1639294227aab2e61aaa19c8acaad5b491a260a0e5a404358832ae7a80d5d63067b997335907476e92520c6ec0492d8c5089ed5f174769c2c3250a1ad3a26469a746e8c9acf0cc61f428daaa1286508fa224a1a38ab5688c1657a6ea0cf2082d30bd5191914769d15334add45493a6091564911284419545948925d1c2a5a66b5ed67022ac1baa13c982530bd60a0c8a99b25b5f096d3429ada32b))))
(br 85
(br 100
(br 71
(k 6 9 0x214c11825184c57a19c377b0675fd7b23429c45ea5a4b50a1b49286d6a97a856091c1239e9c496b750a1b26716d33c352a07942cf49e90c611674f5b298935aaa9)
(br 104
(k 6 10 0x6aa8c284bd1512aab547150bd15ad5519e44351507f55f56354b32d268b4c34419d52622b4d033d161a8a9d43f94923b5542233451473110da29498a9557a9d)
(br 60
(k 6 8 0x22a92af428c2a965aa5ea245e9165fd6721a436fe356ce3b131248fa5f3f8869b44c61a5922caaad)
(br 192
(k 8 14 0x15f20cdd0a65184353a455025ed25422f4dd41850cd2534e50d21414e1aa94a8a4a842762b7323e5c8c8acaeb796e9450ea2a52b75869ab7f0954b5aa224bdde5ba4e44e552950c1bda57452924049599b561a4046a9830d8ad9c968d959e1a25a86a56ea177106555e8548aa674ac344286710b792a87d2842aa5552dda28a6a842861abd0ca4090d2aa562a0fe6ea02a113a34cda89255aa21167868adb750dba92d15b255530d6a8952cea14044ec362a4d)
(k 8 12 0x4548510d4aaa486aea545314b53d6a85f17744d9e2a9d1336a9391b30d4a91549449506d91aa8accc86a2a59daa6d4e8471313669b7b48d0a54d5b4cc92a2b591494352d6a8a18ad9cfe14dba975496b3630a2d26ea434ddacd0c086c9cbd59a98a0a9b7526695d66c613b49364869aa6ea84a49b295a185c4aea6b190d056e6d47252b315b991c96a1a4b44ac36ea08e8a1fc9994c236a8505130114150d13492930d8ad9c6f97)))))
(k 8 13 0xb29654e92551cb45694550835ab5b2dd1260dd42285a25258128a204fad12361a284156578f095d25015091f116a8acd24ac9262f743093bda3cd32507d32a2b232c65a424d0b573e83fa16b32d56b0451a5eac9191bb0db386e9515d6473d1313465b0d2b21478f25a934bc6e87996d64be21b2db3d8c5967a36437c864a113216e8a0cf48915b9ec365a24242cf6477f5693d59c5096ca192db1941af94150c60d7e7a20d6d1126db3e3c44a1a224a6c36cf110830fe674e856d958212c3c9a30d225a6096a96ed665615969c3449ab262d2b96869d7cb2d0e473d22222275afa825665a4f6476d06fbea2215337df65a0689638bafcf6474927a484a1cf5264b4834f6b3251434f4554944f4ab2354b7672bd))
(k 8 12 0x8da5450b04b10796484f5615092e7621b6701ba768b392ff478d89293dbfd1cb089d2c8b999d633985af4468a91310f21e4a940aa25bad95324a57e2b490b123cb60ec4796ea616c6f214972d958850ec6f12d479431128f3c96e76ad648d522242c277462b55f42cada23472b2778550cb41113c9438304ed14b2cb496d195c649c81e50628527392ff478583c9c4c085d859812327925a0c42d06464216b2a3d1496d195b4c22c6c87922f130dad82fa9292b45519d92528a57e2b7b28a92ce4494a2a4ba3cfb730d95b257aa3))))))))
(br 152
(br 77
(br 106
(br 90
(k 8 14 0x203815253b2a62ecee5d0b73b8286aa772ec6c2baa6d54dd3b9531dc284d3aa93d4a5261b390b2a84a6cec549432d05f6ab65509379d826dac3aa84c996eac96325a10fa1d543650faaad44285bb013b84feaa968dd4886f2dc911ecbb5ba9c8444949436725b9922776b15b2d8c99de1ca1a76546d6406b73f171b396b10d48dd6b73325a0b66fbe84ce9ab6cec998d3b1ab72d6489ca24293672db37339a434d3733a1437a86d7ab2585261b391516896350cb44e90d9c8cb92dabb182b775a4c36033f3b886ce52d16c34d323313c5d0f64dc8f04155a6e671a6230d33d9dc9634d5b27296c34df6b06d282753793334cf74710d379a620c4113d56c9a9c140694e8969dceac926420ceaa13781a6a22ee52d1106a105f20cd2895b88096428ab71dc864ea0c17c96a39d4f6a3)
(br 91
(k 7 12 0xad0ca1472d528556b79928cc0851e04f6181aad6cdd40733450407b67b27a80e64872150a144b52f414af89cd9c6ea12daa0b268a524adc153d9984ce02a1081226da20489a0b25469d05d648a117450992a307da2943054489ba84286bac914550c153a91)
(k 8 12 0x514a12662ea5e51a745953250a5a1126f13982c053a0d67b54b4c809391759ccb6daa084de5ad328a5d53d416669d027ce65e4cd450d250ce60a27cdd90a4556284710ad43a8c12caa5165e13a4e7564b26753829539090b0623748f7109a6ed546ece67aab038cb6a24fc19667739ea7d52c90b6418429225b1219fa36833b854b743260a0ef05c391c23842d9cfe214ce3bb4d3e242992222a48e2db74a48b61419691ebec911b25b415487728a444671f8ef414ea0c4e8888eea99284cd029d0a2cb4e26eaa4aa2239725b6744b4d0e10252cb42253d25a8fc16664446908996a223f1de8a414d1282175a2c951a746e847828a2a73053b9058f84bebac988a44debb)))
(br 100
(br 110
(k 7 11 0xa554a7296ccc54a0a1564d42c8456f2a20258aa5962b63f96d145493b4475e650fe968752eab19080aabac060b2112da992d9ed155227b454edb4a2838a9499cb54554d048d83c8774f4ce654f819dcc23a6f3b0ba2a85d42b2d521942933f2738723a7c49422ceb55277059c875908a9d268a6f5d91109da9a22276e219c9d9e994358a1ce60a133ba99d3f9092d5691)
(br 130
(k 8 12 0x4e45d95f51cb4add14ba88941c84514afd46a61578b5d70e25b5b9f89d95f96d6d3712d44b2e664b2762775119745998a9ab643011452b55251456c850a4cc99ce456d3a80d14a695b21d799456856a8c7e5d52d9089283f38cb432c518fe5aad549510ee27e4120eb6bac844971612cb1aec449624fe4b711fcb56b6d0589f421d62499c5521532d42828e5b254044ccb13b90a51d253a54ca49973328a90c041132d2c8ee25a854faec1964b9995380e2d6ad305dd44a88cf21a6855afb335167a1fc86826b174d9d92d6a5d5250ee5169a526eb332e69d8508cac08a31deeb0da4ce53a91)
(br 134
(k 7 10 0x44d653d9689995f9c92f5068acb27aa095d27b45afc444e525ac9399ecb552a525a444afce49c93d88cb54a4e52d929491768316e41896aeeeaa32bf2f25b3da2a745d67e9c9413165ddb65a2bea98ef492a62033f3bb2e5e32c1a5123acb432d2d37aed46b5)
(k 8 13 0xa532c5d50a52d6c5d54b410f228d214e469d46aedd4ea2eab7a8d4b6d139b6868a74895185b45916a264256c3eb4d6d5885d4f2d10a69bcb212d5331a257656c32eeb411765d7576d16d3bac469adb21c5ad49f89da28589f43f8fa7927672112a30bb21d475996890aa651a24329628097415b9fdb43a96296d7cee20d5fa99f4518bace469cb6b297a744848f96280abf5d2e95f4e85d30f59187aca428996aec9ca5a978adcb6421d497a743e9a657ccab13b84e722b14bc69a5aadc86a78b5a84bd6a11615db643ab0b5968969176d90d4c25a75b884e9413cdc4de0551d6db2d43a8d5b25))))
(br 104
(br 150
(k 8 13 0x162dd016e0b6d3cab434d0aa505db69ba4f94a1f4a127cbb58ad4588b15a865834c156aab27a51ac55a16a6f5d820a41258a534c8f30ad53e2142d57628d5ab10b33f82b49b6d34cb6cdcacd7c58b756a9f12eac589251630556882a7cbb15ab742856ac53a62c4e6da2d1ba546be9f28c146b6cfa6654d4a5cd5b5155f4fc149cae22e2509853e5dac56a3f15a2c56a2bea59b8ad177052e2a68b8aab3fbaad6b610aa50adc14b146551a289f4e6beb53d844ad45ac2c4e96b5fa0858a945d5258289ca4b9d58ad5a659)
(k 7 13 0x3bac4555633b877588a551c94979470d0965ce1a56c1417562868c49350d146ad82ccc03d9d4c2b1aa85b4c2b192a1b1b0ad2ecb50b75689f2dd6b3382d4414b052ec524246caa4cfe0a6eadd0a2c53a5d4baadc5d5bab12aab1a372f092594fa86865c345bd3667055ad146989bab6b2196146a524ee6b58681fcb73cd64528a9ad6b2446eab10b5589454ecbca185d1d6ea52cf5bb39))
(br 101
(k 8 12 0x968891c12cdf672be1e4de8f20a1767a0f22e91ebe16b25a767769aa4968969eab42723a9bc556364068a5d5aa644293309f54d157611b4e4f22f8279e4ef2f5aa949f8549544055250a14b50a94948a2b4569150a4056a41908a91a7390adaa7011855321828a143aac0df2110190b4c2a8ea90aecda4bc5da672d25e929332026d82c84f223c772ec4ccfa24cda6706dcea7a266d33ba7d5207b3a976610f65d83c9b44717c3ca3e03530a29746d80976775a888a7c458826f0d3464dea1811b997c338c61d4ad954409163537a3c4596a992720df5fa2975223553a8775ac042bf8f444de34caa903730cf3749c6d22b1)
(k 7 12 0x275630114a0ee912721225dba99d627b04ec14858094548419c9688ce522ab03be5c1119ea94ff6799a424b50a214b148a7c268b64e45d3b86d4389c9e4a2a1d4a13b3bac4a294a42a84438ce10f3b243ab2592d10f3b9e84b6d7334eceea94faec4e8774053e54c2a672614a65e0bb019089f2ec3398437d4c276244460aa91badacde464b2d145ae36a9a7658d3be188c8da7775499dd62b5)))))
(br 82
(br 150
(br 157
(k 8 12 0x7d64d5c2d546d91b26488907f5e9c4648fc5b8d07d64ac43d8bf62c6e2ed026c89f5ab742d5a26c8a92fcd10adacb646596a82edcae2b76b55e67511aa1528727c5fa0458ccdba214cb4dea23749beac2157a2c5ba5d93710acb64d745e96a0bea315782e2e4a215332d5ba9b964329aa21d33214b56ee47660bb5f96216cddd8ad46482c50227c6f8b6ed5c5190e225760de49ac67d2253e2243f64e36dad30cbac98bb381b25ae2eb36d2e620a6d2b38bb7b2e7256d730b9e1f425716d829b433ed90f2b5ac8acadab582e2e4a2deb1acea3364649b24d14681167a38cb1965f2feb39f1ab28d1e17edd13ed13b88f19565e2cd544ad6eb0b)
(br 67
(br 207
(k 8 13 0x2dc41992d31921bb555f851d7a9f17f9d858bf324152dd5f9939d698f4368b74286486ed557ea913d5e89f588835fb4cb71f851d7b0b09d2157a5fb4cb72cd145195205091cf69f15aa35e96e0bd376575534d7e7f15f13db68cb4f5a7536493d9595f2bf452c749ba99b1a61512fe8f57230fe66d6e1a6c58b6e3571d592cb6869966cf9b64d4c648b22fcb296da9af723631922f442b2da62fcbdc8caeae2a654ec79715f5e9520a9a9d9c6fa315daf96e17a8937553550b23757a2476d2db5d6490b65dbe72ab)
(br 177
(k 6 8 0x7f34c69b2428e16d12162936f5bb64ab8bb2fdaa42c2cadda2811a6152ab16755b4d921b23bd7cd35d8b7b6447d12d53456e4d0ee57cb3b667259c2157b0d2cec39a1c2d4eaf51)
(k 8 13 0x51e565b55991d5c55c6342ece5d97ed5051c2d622156ed12b621ac92dcabb4eda2575b27b47858adc6ca3d14c3d5c28b5b32eeb33af9344cece5b6ae2eb2b5cc998b3a3afe144aebe57c66ebf678d8b6ae7592e75f0d13550a5ccb3e6c6f0d256add16af5102db53c8d1eae217672ecbf6a859689672cf4710699d4c9e8d32cd7f0a0895d8c954d7c65c2c2ad9265c99d9d7655d6732f5f54d62d316f6c8226b65964456cb2c8cf5aa165a2b7268afab7952da32f56042b24e2cb56cb251cb9d4f2357055dccaeaf95741ce6a3b32da5087f3c865a15a24f42253ad3648496deb742db225651ea634c6f5717634d7ed51622156ed140855976c92ae5d8ab08ebb3fd7c65c2c2ae65e66ab64889112c93757607b9d51562d31065bdb215365274b7b6450cf5aa2de699b48568adc9b8b)))
(br 177
(br 37
(k 7 12 0xbd3565d956c9085ab592554ad998d33e820da247d13c32be0bf2b69ccc2f9490475ad14c79a747cbe6eea55c698bb9cd2469dd4153c9a16d35e92b42d92544895ba0ecea30bb6ad126ac16e830b741b4d0a5a965a20d32cd4c66d12165a238a8c9b83fd455659da7ab64c143b8d5aac44aecfe193a4a7f0b4985aa2428c9320d6b0b14205abd3c8a1369fc44aa6aa1bc20e56bd375a6bf)
(br 27
(k 8 12 0x2ad5f54455b24064d4da693858f61ed76b110b688ee176893445d86f16556c9a9c144b8754990b2ac93d584fe16933b80ec8337aec644fe1fea2ab197499499ca4b0ba9afc4dd3e23ebd4189f0b55ba0eb60835b8ec2c8de0fe57106b71ddac7b95832ea91bcb7cda0cbf0389df462da92dd72f5f5d8836348534c1bcb221506b715aae856af7227f5585eab4d5105c288fa0f233928e41abf25147cf864ab74a204a617c3ba3e836add616a3)
(k 8 12 0x1b2bd0eec90b76889f648a9a4c8b69ac4324ee10aab192d3a9c144985d9ff561ec9724cee2ac3d9270ba99a6bf16e0eed11928911fb5889af96e698ee924e55b1124596d57cf76b9b8a934c2c72ebb292b6d6ca9ab68fc2e4a09f4288544b24e2a3146326de2feaa1ec55cacad0895187b42a0c2fd076d5b83274b591930512bb5afea241441adcbf064e8e7268c6497e6d356d65bc47e8f9f0d1368bf6adaeeaa3858a32d451cac1ed7e10b2cb45468305982885a0c348fe8951b25a65f)))
(br 197
(k 8 12 0x2f45fa0c36ecb2ff56c915a2fc8541883b6adc2dd065583fd4f56196b14144f68f751b3392da370b0dd4b9162d6724144aeaebf4184f6a7050573e92e54d26b164b4c8582256ebb6c85bdb451f3f5f5e8add7c2d53f0b64848dbaa905b41c2c22cbb32d922cad96ed7c2dcabf1c8e20ca2a7c7fb38a92fb4c376ae2f73e5b8c90c995d5c3fb66be859e67a57c5ac2c4185ace512d30b36996e51d6ad10b5cf4e223c9f859531566f2669f69b260a59c9cd4d572924e48f6ed7c2dab5378858b6a2552bdc68a924dbb550a9418449bdaa1029d6eb4d7e4b)
(k 8 12 0x7ec9051caeaea980628351dac6fa315954e5664dbc5183eb2562224b13757f5502ae6797b5a36b71a35bea62665bea7ab32238b2cb7caeae8d8cb1965b6aadb95c65ccc3260a5557f490a9518a30f33daa83fa8d0a83b5d4428b3d355461473dac83556551dae8e3254715a346a3a389e8bda29aaa395dac28f46526df39a9c2c55ed605917a3f518c8cf56d2f351abdac0892392d46375636f958cba8d3714965ed7532a62ac65e36d633b8db99752c58595d5d92d3)))))
(br 156
(br 157
(k 7 10 0x15d0a32fd1fbddb45f8ee888245a753b98acad57b1672cf53b2b4eaadd28654c244b65aa8da6184acaeb6d34d439196547c8fdb4d30acad70f0baac942c53ac68b51a65496a8914992a74ba933449854eaa3ad0a91527165e357a50c26b4dbb05)
(br 67
(k 8 14 0xa915f99c8cb3b4c558d3388cf9e4713ee4403c9b72aa2d7c67cf3233edb4388d35083eb4c9199faf9c4f2cb0c693b855e9856485b68abd0fe5489ac9afc34556b22b2bd698aae7d7e34c2994311f41aa6b24d152a1e7d93251925083793a69afc3f952a893d26b26be236bf34ca9aab5485aaa42c9289d0fedba46928928a5d95358e168369828ea35f286225a65b65850cde50838b4d43293515eaac5eaeca195169b2d93052861551b5b855af4bb08b4fd0c2389eaf54241b4d221a6b12ecb74e8ab05eb4ce28317a7d54845af4116915eaacbb2fc32c8e5f822c8f3d4fd0c2aa363c8bf4eadc2f4b70f22f4e2bb418bd1638f97b555faa73edd)
(br 177
(br 37
(k 7 10 0x64c945e8bead69bd95a6dd11f1a65daaa1a6ecbc19325cb8d5aa8ab9ba8c2ae6e376be2cadd698246cabd122d50938099f07fcfad6caddaaafc24da61221130d69d2557648bf28c4896ad0a242248369866e930b5fa746b70abed457b05)
(k 8 12 0x12512f2c6bedd4146e8dd3c962828dd8883dcdd0551a7c494fa29292c157a5256186845ac5656eb4c6b5375e8d12cabd928b50b53ba8c50922bf6a8beb03370ee3cadc99acad30fa2be613baa5bb551055b85ec154620aa320ab70196d2daa8cdc5ec16de4145a9ba64a4c488a88af05a992513aa8c1546bd26f116988fb24b2af4225515ec144465e5fb545f92655855a656e2c56569b76aa5f16d5f92f9b91f1743ba8c5756abfaa8418ab42ebe324d3baa8c5a9a642d92b105ed95565555f85afe4a2ad0b077979775fd7e1a1ec57ede8fcbc3d976b10ee4999f1deca8fafdba126d314255886d2616c91ab6e8792d5a1448bb2acc0c2d3a6157da8af60a37))
(br 187
(br 27
(k 7 12 0x12328a99aa491d0c3b87727d529d21a82d44b38dd20d7ed317aa184f8aedd287754fc86a0a97d45522fc79099a0d7b0520b0d133b393d5fb75a6cb09d1e54321a82d44fe0faa31ba54d7abf5485e9e4a369aac5895134e5f1b05ea8cd317abfaf9a332d25356aa1467732c27aa9a0d7e32d46259532a65755af60b0b)
(k 8 15 0xdd65aa50b21641441926a942d961d156b6864c16a22f6176f1054dd568d85ed4d1b548b9afd6f0bfc3d4c82cfe175520a6e8f224d6a1b72b9f451a259232c378a355e6c1bab3458dd65edd222746324c971161baa9146b56595d06d30aa9a68b17e932f851aacbf47882a6f6f2a68dd542f5125097ed33f885865adaa942ede19228d7f0baa88b24c65a3685a0da65f20a28ede2a6aa8f16f388a32fe161125a9e4bf28da66f0cb82886cbe364f465a8e869f0b882a8c828c9415461d0fe48c8d9973754a7c8daa24bcabc8d53548a9a8c9fafe175527e4be6e0f33d197054bc5ea8cbe15150d7acb13fc5c2d7ed32b8bb4bc1bb3d5e89f2ed92790a4942bb6482f53e7965c14a993f85afcee4b))
(br 197
(k 8 13 0x91a0abd2865cd23d5a7499af77516e2dcf261c51edb9f9190b82e8c5b94767c51f3eb79190b82dbc6a8776e85eafc1e53fa9b2ef64449f8dd3caf56e2df2f54d3f85d5450c27a91c6a8b53c3ade4f505ab85ab745e855af4f33d093245bab127a6e89996b5927b6b2af535ec17760ab99c14565051073da9e1c5acfc9e4f4d51229eb757ed30432ed922dabd6987f023a7e8659cbb0f6b369a4455d66a96e85ad5420d6eaf95f2d49edd9792501c522ab1fcaae15a73d08fa249d9285696b57ce2bd9eb24b2aaa2f4cb5a8cbcfa5e1a7555d4a19551435de96bf9f9eb74f22872313a8dd7c9e9aa2af3d2d5bad31961bcb56a8b717a48aa41dc933f957548d348dac12a02b56ed557e292d30abdad52cb13da194927acb6994932e16c9153af95f17e9ed4c41b2f33698cfd7d752669eb4e8657d6185af60a4b)
(k 7 12 0x216bd28650d0bd5a74a3905b5943b9dd42acc982d44828bd324829bacb54a165b83ca5cb3085b260aa32f685a36b70e8a8dec42e0a416476b04188364aaca8b2d525acd15b95385dcc6fa30f2236b7b9a6e055af4f33d2c6462f4a8b260b6f20a2d5aa0913fdeca88f2ab46d6e0a28c4fa41512bd354236776aeda20cbfbdb755355))))))
(br 141
(k 8 13 0x12f06f5aafc34cc91a664a7cb597888a74488774453a6f5fd145f94916217d7fab3085b984a91e43a96380afcb13b83b87754cccb50914085de556abf155446f658c42d7f3b5a8873f8a495355add9c658aa9769de556b2fae8b117a246aabf17e65cbc658aadd5620b2915f92936549216cb978bb32cafafc58848d257eb2d8c87eb9dc0baa456b8b5f8cb17d622ca0e29165d9c101a1d96bf9f43e568add0bd28687af82edba610afaedba770a1e7e8a0eedd5aafeea2d410e4b648b12f56b75576b325192515ba16b51ac99f5445da56d35f85ad04afd165f0d)
(br 159
(br 157
(k 6 10 0x2fd2f2162c52f176bf34c5f8b5aac2ebadd2ea2eb41b692f2d5a7250bdb682b6b6aae345e82ea4b2671abd4887d5adb6a305)
(br 177
(k 7 10 0x4b5d841b7505859dc5b60a2ee4aa30f65d97e2fc961255aafd594bea6193250ee2250ad551d7416b2f0b597ade4ad90554eeb55f8b6a4ab55181debed9282aae3c57f1757978abaec5fa930b54c5b6925ea8e0b45)
(k 8 12 0x324aa8b15ad92a90bdaa85f8bd44c16d74510b5adbad9022506b73d824dbaa9126d36588355ad4aea1a06ed16be5d28a4f9e9950baa457ab596d1756a34c649a6b527d160a20a4050b54d6a57d05b5d14a08932be9f6eb665e28b472ec0b7ada16dd5ad557e4b041b25a62a6d31523248369a86931a65fa8663658792fcaaa0d5641423f75a88baded8ba2d561624a106d35fd4cb9a6f4317e2f42f97f5341aac57d0511f82e359257e02514c5dd45268b2faac2c6e2bea934c6493d1925dc1417aab47a8cbf54817d936b1925fd5da7532ea62ee22eccb15f5da7e03430c93545ec15460baad717555fc2c9777)))
(k 8 12 0x65b742de7ad90c9ae86ad743767ad9cca740bb58b76ba58543292a1c168b6327a18480cf5ba3c8ab2ed3a28c82a1caa85ed571e28e8e5f1466e85ab460b975b8b520a51d145d93d25aa41ddbb630c96aa0a87af8829bb45025cf5ba32e0a9f05acf33d6e8bd2d60a85a1dd46e889829550cb9ec3451a7ad50d28c4854e99f9e89ea229f58b76ba0a4d8d463550f672be2fb8b6e8dd65cf46e8aae75960bb249236b2cf43a4c168ad315220eaa4ad55698aacec5497517591e34e287648556eaa310164cf5aa4f52386844d24264875da0c3896a0fb5554b2c2f50651d755a8b717a5534d22d10be9f5555e832ed77d9e832c85514e2bdd895a2b42ce4bc6a760e28f1dd0ebdbab260b51)))))
(br 144
(br 106
(k 8 12 0x2464f5bb911ba28ec0b757aabd0c5690150c2c3757ad302b6aabd5587d184ad5b8bd5f85eaac5eaff165f1a6549551f43ab757a34c8515591af6ca3255548eae13f1bd7f0b8f8bf1925eaacbe2fc42d945469a6eaaa376475709fafe171f151568699f49eab4dd9c8b59f4509bad317f0baaaf497770c913d5edf5ba404ad202dd2caa8af60a3248dadc5fc2c37542d30bd56d46aa872ee2ea69cf5ba4966e2cabd37417701b58a3a39934d828a3cf6473b)
(br 110
(k 8 14 0x32c4997e2e70146d96b113d6596219d56c91962c4ad5f93d0b51d6d64b559551a76b59af46585cd26bf0a696b558095553636cb5893d196b12ad920d349b2c20d567f28e8c9a6b35e95732c50c8c8b8df6873f658cb69aac3a8cacfe7ac92325e68a4f6fa4e7562d50b464baacfb520abc8baa167b7dc884d2a675145b5cf6ba2f2bb4e4bad1e86bd25e2c162935f88faad922fc22d26b31a64f4feab5e95712655afc2ae7e8db248ca16555a6bd1b9572fc4f5521d53d55b24aaa723a9051059c98475c6af2515559eaf49777056a2c55cee49ac57e2b4b16586313dbac64096ab339168daa5921a6cb2ec2d8ce3c8ad33ebf45830e04bca7b576992c5097e7f1abadc6d7a8729a9e9193a842e5458d356a34c34ea7739282c5a74d27e69db4494eeca858afcbd30dd60b3b)
(k 8 12 0x2243b93b1e53f34ea67d0ee2ac8f9dc4b3e8156ea20ea34d42c1464539b28a131aa3c668a5ccaddac2850ec5e4447cad34c85c883e95156afeb777aa8872c4326ee9dcdc47d65a985cd6dd0d4eba5ed0bbbd564a2aa2ad44388b12f88fe46762326f2724bbbcfc2da8950ce20df55bb88c9bcb12f90e8b0de5896d16325449253234738b4ca88bb4ed530aba99fcba8b691f3b4f93716b25215564b44b260abd)))
(br 156
(br 110
(br 105
(k 8 13 0xb5196b38ca17a9f59cba17d99d9c599dcd73d0775984d0ef6b5ec142a57a05754dac8d947bab22b54cafc17e49aa57a27a6b5586595759ecd595897c2aea6446ca28ab11675e8ef059981577d99d9c1aed6bf9e82d6b34583e9746749ac44f4ceab2f85d97b050bb8297f0117e5ac99eae0b650cb9998b4cd435aeaf3d25ddc5893e4dc5fa2d2659d561665ec1444566b11913d977470b33d92655c04ac85d9de0b651b8b10bd599ec930b3828b358aacbe17e416669d0935fc045a9595f81dd665ad7fab82d94976305ec45aa3285fa745f9944f4aabd03bafd3a0eebf3289e9557bb91982c53d2aaf4ce162bb0a12eaaecf49ed14aa82af49a87316888b2877ace2e4a565110bf54d6a6ad34a9c96e62d58d4ccacd96aa07b24ed6bf2a6565233bace0b3b)
(br 84
(k 8 12 0x1762f60a2ac2d6fabd5fd946597f0125e5fb1212c97a4c82c8eee416862f42fc976b48c93049df482dae9a2d691c7d01aaddd43d59848d965e085fd55752cb8bd5901c898d40462e9a406ababbb9595552310e5fddd912c65963655723d702fe1c5358825ad57fabb68b18dc2fe36872ca4baf9dc558259dc80a1d765652f0b2dad565dc167e24ab124ac8955cfafc2f4b32ecbfb585fd5443aef3f0545d4c5d95530aba156aa90f9f0bd5599777143bb90f8733816ee6a1dde7e50c2fed611c3bc14bfcfe2c2ae6ba1943137162f755cf97c17f552ef3e26a1d173d)
(k 7 11 0x5945ea8a594eb3d2662fd3a4cd768d98b177534cd1b25ddc978bb828bd2ad7e2fc5fe2c5bd656d6aab6cdc462f4ab32ebb2fc9763045a84ab5e86c97aad5d8d91b28b07954d3d56af57e8720a59cc251c4ea7f65a98d91653ab2e7a197c48bf417176520a6109d4fecb532e6196ca1568a2fc36a8abd82cf4e21565d83caf57f652666117617e9db2d4c62eca6455fabcf4ff43)))
(br 106
(br 143
(k 5 7 0x51d073d4dca48ab9b8bf4f67e151cfcbc872dccf55)
(br 187
(k 7 11 0x20c41a8406da4a24d2146896c89d10599cdc8350aac509560d2ab82ad434c7606a6f15269a7a4b1a68755854c14d351af41fd5a414d317a569fd122fb659283fc14d3808a303f9bd7b0521d06bb2a691a8621c5eaac6c9555e9bea2164bb4ec449428705dc053a0d76b519bda62aa4b156c9087206fa197a4aaa4bb5964a98afe5d463b9015081bc04c96c9be16bf)
(k 8 12 0x3653d20a34ede2fcaaa0ab7858ad4ed240beb720b33b1cdc5a96327ad31030b5f855174b52756f0110e2ae1621a41aec4f54213f0521d12bd6981de0b6303d956bd8297c17b555097582a1d6fa317e91965202a6d260a03faaf563bafc2f75642cef0520a2845ba03053d92ec6156c931667f5ebf1a65fd54b2897a4c150e1dc16ea182c0497869d260a2364eadcd35f88d93ab7cf97c10680d55379784046f5f514509515ed557e5342fe1628d6ea128abd82d8c25c226aa8297e921a7730d9c8ebd06414b72c69596367ea6bf80a1f7221c34d7a771465deac43a1621ab52f5a658c8297c82a1d6e5920a2dc2256f9f2f82f4ef050395b9a6a3b18b70a12ac14d343e47466f)))
(br 94
(k 8 14 0x2cca99e4a8afc32cab648de565775d56a2fc5fad42feeec9a2d7c22375698d3bb91fc88a142c50b4d962aad31936d1a6cb0cb2eed31960d3af92f46b2c8d420a1bbb2eaa55a28a28dec917750a17550a1658e3233acf41c5922d5915884ee7ca3ac45d646be8c955617772aa2a73ec8c7d7e0f2b523e21da6cb08969ac6b3250286526a2ab3892c26e894f8449c41c49644a3d567f09f26ebeaaea2285522a29eaacfe17bb851957512dc13b25a7cabbb9fcde1bcb9a1a591c410b45a26aa22d5a2fb511772cc2e1b49048d5751bb951037df6ef65b1cdc0a3bed96ee58c957e5dc42d46590a32c8ba953c6df4e3910a8a0cb216777026eb53b851670d3896309992f1655585b1e8c6de666f071558714eddcb144d244e8b2f3cde58c95a705)
(k 6 10 0xb7509a224a6f64d7c1bd7e58867cca5d61b492c6860aba4a245d9dc55855d2616a1bbc140bee44a25d57d0de58e44cabf9282aeb32568ab4b6a1a5be5e274b1065d7e5f0d13b3e87744c1592b5))))
(br 141
(k 8 13 0x1dd6b755745e8699dd6ab10ad378b1af562bf17a699250cbbaad42dd925ea1eb228ad3163a2d065e16a591922dd455457a6f5fc34404a120da62f4b5106649a6bb050b4d0eb7978284774ed7480aab4528a09b8f7d7259dec659d630e34356d0e50c2745fa2e2ca2b3e2f4afb6766870a2a74ef63dc9bd7ed505eaa57632c20477378b63197349c2c24d96a90b88a677446ba123ba9de8ad35885f2baba877418b537c2c5a830ad6aad31b25095269aec69ace5e2f45e854a64bdd592c21699a490b5e9841ed52595a62b7632ab3b859dca6865b29372c79f92b645d892aa4afaeab381df0f679dad49657d5b6ccb596b8b2ca6e4b585cef2a88d741635ac2cb258d5ba1858e165915234c58d6b0b2cf04ee62c54864d7d6287cad157edd)
(br 159
(br 157
(k 6 9 0x1a6bf4bc4bc5e57e5aee6d342ebadd17e978ddba8b9d75a7250ade372a2aabd15b5ee3447cd156955175259338d5edb6a305)
(br 177
(k 7 11 0x2fd2517f0d15b495ba4bcbf868b892c68e0b6b0464346997eddd29ab0beb9dc649aa5d854ad57e24ad88935aafc96494bf5652fa989baf50d12f54b55475d2ca2fb7516b5fd7e1a2fc3265e4dd7ea90a355ade4ad9075d6a775f946282aae3c57f1757978afb2e4b3476b059cba870b2af5309d649aa0fb65106991061f4e24b5ea8e0b45)
(br 187
(k 8 12 0xbfdbb24494a193da9dc55564854afd3280aac17f53648bf0b8b59bc9ea86934ca02cb18baa85ea8d921ab5514655b24ca08fb7527554c836716bf80c2c24d7e32450d928bb5822d6263171a1a4d9624d550bf8595d2a77155556c932849dc40a8e3ef77585d55322fc5cdbacb8097cc59011a78bba8ab23269e2d37b5905019aae0a32c5e8d52f5568f51832dbaab5faa41dc3b97f8babb4ea627b7516a2d7177117665c06862f49e9dc34d26cb15a57caa97d7aa316b8f869a0c2d5ba93c5857e8b71a1afe164b)
(k 7 11 0x414dd2870d1dc64a0282e540a9b2f6edd5883baa6dd5f96b9ed7449682d92aa5f95322e5e2c4b729256eae5950e0a105adaab8f2da287755ec9ab5d5e7b4521a55e0a2af05ca8202b56eafcba8d5b5cf6ba5ad2557d416c95b2336b15fa9cbc2a45da86d655cabe54abd4cb252557a1c14af90d0556eb2f1e5b4ba9342fe336babcf68a4b))))
(br 130
(k 8 13 0xbd434fe80984868be9d9dc5e868d3429343bbb1abd2695a2af4d28669d261a4b0d55deea0bb2adbb7515b376eb815e96b316addd428ec743b28655762f40ef750bf9f312aad8cb25f6ef97b5b4c2fb67699a92b79bba8a3b1d0e934516b216c61c4b58be2eceedba26920f65bdacbb418851762eeeabd0b1ddd7b491573710a2657a264b326e9f056af4b2ab3f8555c72caf48558d6f5b68825d3416a68934b19f69a5f67a8503bd34fa1dc34975129d1120d31aa26ea2aa89156419f50a246ab09f478d455a24e2bd648868895ea142f53e51eac5e851d8d0b4315b10e835d8ab1575328ec610abb80dddab51)
(k 8 11 0xc9466a285038c45928cd14a0cacb5aeaa295f1979f18fadceea355037dd592568852828cd157a324bd55c378d342d0c5068b631a68cdd5462b6c92b423345c6af67b0d1a62d6ba17ad32743a9e41550ad902eb4e8657c5f2e365bad167a324167752aaa4bac642ccca5a94d5d68ad358b745b8bd2c65d4de8fadd562aa88d74bac359217a894045da0da620c556c6b715621d6e5eb4c47d6e648a117a8369dd5462be0df41376875d080c468ad32aa325ba4053a554406bf115968a325b3752aa64d467ad5))))))))
(br 157
(br 82
(br 161
(br 138
(br 158
(k 7 11 0x80d44d9105b589bbc905a8d143c8d1698ccd445095568b4c626acbb068e868ad34f8364f2bb2ee428a1649a2d3659415fd2b91da4333a1ba860d56ba065de52360d16b2414cca8b55145b58cbaac8ea22b250e4501274d09a2d32fe2f4c9da8d112b65e8465a673351b4e7cc5977a095595d5c20359b497726e82191bbd54646b37f918c11b4a9dfc645b54a95130597558f9592a2acd54b5b42acda6577b)
(br 182
(k 6 9 0x41427cad9ba46d512a62e4a0f2ad0916570f49a8955302d08876334d423172580b2465855568a3599055a8c9292a8c17721b4ad0a33695ac915751ad6ee2b456b2451acc82ad536d1)
(br 174
(k 7 10 0xa087111b5f995423055a46c5902de1cb2ad06f5fa0aa1cdb246749a324ca32a469343051a655085fcdd5b63047cf391488d0ab2c958d83250ad489422b44951291091ba95a42a85922a7a15046b5a16e4de8fafd8355)
(k 8 12 0x1413243268260c9413659225930105ad065e2054124b7351b445f8a3236cb6894110f232829191e2eb234aa358220268810ac937da4971b0b4aab4140592791552eb7b55ea6c1ceab482905428bccdc5d6465d6832515991a822b60b491564de0a2ad825d5650a12addd1f5fd54fe304d129233f7f54c4c9a2a3aaddc1f4415123ed55a2856990515b41151b2e44ba8a1da85947c51a8a6d6ebb74a882e7c428491fcf3690f2a356d245a91fa0c94a896a42850ddd1f304cd892d13f8d10c14a9a250ddc44a15a755d68d10e3251774a9675fc6c55542292aaa1418692c968c140493c947493894110a3c98349183553fab73abd))))
(br 156
(br 146
(k 8 13 0x6e9a6918d351e0c5a9876d63e16ad36ed645ec1458a0a6d069982392ba715e95315d38c6c2fd85488b15ab4dba1226c8c3ab5835d1052fe3669b74822aa5eafd0536e8415332d75820d3b4d5caec6f0616ab10b569b741627dae864d755a34dba410dd3c8b52bac92a6dd588aeb21bb590ddc1da43076958d760b8b0b2ab51f60b022c6911baaeac7221655a63623ebf60e7cae828ab11c7435db4e1f0630e4aac60b491ba60e462cb232a6aae86ee274bd122598ab44b748f0aa155b2324bd3cab45951f5e8cfe0ccfb43656e8848f9551a39fc18676b341b2976fe17f5315a5e83056291aee84353692ecbd977abac95d2aaac977865776b1f0da1a8bf2995a5568a1bb555776a5cda9282d0e76a66a4aedcd6d10945574daa8b550aae876ad48d15073b532ee0f0e0b8decc0e7e4631787acdfc82a8e8f75)
(k 7 9 0x67e92bfc1c8c2feda29351aed54b89672aebfa0aa62cf1bb4846eff65237831758db0723a28a2ac48d9a634cea9111b58aa412448e1c7a09769e14a6284914052a79aab74247221a757b08dd5868e526a2149aeb24a4949b0af421cbfad3a1a382aa5c6597e93c1b763705))
(k 8 13 0x16d5dd7b51bd89d2a6d23456a2c36d6c89f3245a5ba5a6db012b22dab4e84b6c069227c52736b4b255517701b0e0cb68cb306c910ebb6ede45d6aa5575a11ad12fe5d97748af6db51a2c1416aa2b76d20d31c74369ae9452f21bb7fb2da44995d525bb835f82bb835fe9369828c90c1ae9e50518218279414ae90716516929b2d2362c9aeac6b22aba1171ae9711637fac86896345162b5aae0c102bf4889150592375b3790dd2d4d9bfd94ac8d960571918b5aad1eeb25)))
(br 133
(br 150
(k 8 11 0x58b644f895558c8e8546d10aec5b7462da25a4c8d8eab39065ab72aaa8c5da6ce3446452e55b76b357162505ba28c21ca323d9c55cb628d5755a3da21bab10cb40b46ab752e635769059d0a8efe5042caab79ba859ef3752a66858bac87da8dff3e09f64a8c6496c4f98265a5c32c97958dd32cc1568a332d92ab25634442af53e27ccb64b4eaf3d0c917aa3a096232d820c95e74213ed31a6cbc5ac42d3392cb79d0855dfc6597f16c13e8bf13e6597e5745964ac416b91238a32fe3bad4b2d1aa89712bc7882d4efe20a4f082b249e272c143eaf16ab0ab21c8621cb6204b51b42ada2282c9bcdd5476f28e2e759b7c6d1f25)
(k 8 13 0x1451c52fe8a17b558fc142d596122dd5f8a2afc5fc168230431759b495d829f43785671773658326d37f5fa3c41575b48bf1638ba2880afd6b5592c6c202a3324cab8abfaaa0a191b4a0ba109f588acda5a62ba686c2c92f60b8b17a2f6365253a2eaacdecc5dbd57a089d1965fc6e0a8f292566831f18b5a8d1368b1ae8649e55a2445fad57b5592ce4a08592858d64869b2d57aa82af3d4bb24568972b592204ad68d56561936919227a3055b8d4e43048d9bd7f7f47d04488c6d0592192ad25ebd68d564b15))
(br 168
(br 158
(k 8 13 0x12350459842d5593012f4bb8bcddeae1a24c95b551b58fe36d60c940459b478a851a25ea64adbfc145698234d7a0c156b44598a934eaabd17f5685693f69367562cd762b44fb4f3e2d6bfaacd3abedcae246b8d6d6b1937304b9e53e0de32d565052fa710a104f39956dfe672d1232cd7647d7e2b44b57e0bf3cab656710fad35e8504ff1f23e1f6461771f48e7c46834ed79faad15572ea4df2223f7fa0888cdcba93cce97f9bc7eab7b6088f182ad11e2b5698fd25921677f18297256ab11fa4b244f937bd9469b0875597f2ad4603156aacc1326f67f0bfa156664842acc9795b4da315)
(k 8 12 0xad479a6344c3d2646344bd11aadaac5412e69e45a22feaa554559a62c76ed12bcb45542ab7f5e6925b4bd68d160a2da5b6f2d1088a8d925fd7a3365fa0b7f59d245e97e2f7058d8299a6bd5b6fe2ba568adbbe849997d562a3444bcc1688c11fd5b55036f6397afe9f688b31633fd54598c1aae855a5796cdc57428d613cab6725fc2b5a3338284157a11ac156d5426f9f5f8c9828bd4a8bfc1448d837556d2428d9d568c90a4a1d567f5eb462b1f282266526228daa84df3aad5b62a099a368b8d22a8ddb60b01))
(br 105
(br 146
(k 8 13 0xc10b4dd59260c54324c14d86d4a8a344cb4ac91bb0844a355dc195d37460cb6f2272dd28f2d09b32854a2b1144d748e4b4bd05d98d3e43891126b537a248aaba10f7f192368ea5f96a6cb3550b9afe9f2b857aa8b1192608c9306f271d08ae89fa3aae27f5e4704b4f93f4da364e4b182dfc439265fc59f4224de2f98bae91a0693c88d37a7c8d8b1cdeba7f2bacc30636082c912ac18a84e60b8b17e1bb79bfdd4449396e86522289ae91c454376b282e2c958bdbfdd5122f52a59aa9152724e515aa95c454e23246099271cee842b8c94d826efe934f895c573e1e51509a118c94ddfc3697d0f8b3edec4d8b14a95d28288a35121b44d99425b11aea248e0b5b0af45a858cfc4725c1e48ebf90716c93e8bd2c2113615e851ad4916895d676d)
(k 8 12 0x2a7654bb74a285fda692095cfaf431b6768db6ab15196087608c1d2e44abdb52a2c49510e2d53e175b3dbcde58db5a225c21c97b6dbc21c8b476ecb42db450fe5f8bd3052a236bd68d544a967b6d262a33add12fb5836747b8dff3e5e46753f83b1d546899f6e89f2c76e570b16854255464db5a26d96cdc28b7f5e9ba5555d08568d160a192d10e2254609f71a30427ce2d142af44ab542850add0855e9116ee94516ea344dd1bab1abdb65a3245d44bdfef6c117a6952b609f45e8854acbb6087f09b60a1d92a112d0cb55b26a62eb692cebfcccbc897b881db4e7c0fa75658955e9837baab462b3d))
(br 182
(br 70
(k 7 10 0xbb8fc142babab255225e6e6eac9a28aacbcbab24979622c50547b456b251458286e96182d16023464b1b1761955fc8daa2b31f2ab3f0bf478ac9e9b45ecde9e91192dd4285aa568adb5aea88d25931514231ad516ad12b97f17f572ecbf89fab8a15dcf446da22ed9325c58d52842c5b2a0ab437962d12f25e622a0cf42b51e2d5661468f64c96eb2d)
(k 8 12 0x28b0120a354ae0bbc1b252f41716504b113e64a3d1fbac940995868add8088290cb192c6c47c1125548a5606e4c2995fd5602b56e8b5324648b5ace2c2d5b213a8f64dd64b3903f9e888cf44f623250d51f67a141bab264b8d21892b2562283755ac327433709f158bad8cacae3571f8b12ea81c8cadbb2d13723701a288dc056a05f1de5f01202374b6bb6a81b55a518a359c549d24a4f94925e8298492ac602b56896322a8f8b592cfc286c69e8bb5be4b2d27225e82c967e157ab4f65a0fa47c94578b0568ee4725a4ea3e4b75169146416c7378ad25929b))
(k 8 11 0xb1a369b89ba3f05a09554ac1e6ab1f9cb744e9833d0bd58cc12b8d1d542fd7a4885e9fc2fec2875dc7eea13eb1414870fa8fe7f161264fb74b4c145f88e374c91469f4785ea44bb8fdd67e08f31926cb2fe372508accc4e54199b76aa4e505056a5460b2eab158f882d14aac566e2ec60b2464983370c9193153c8c94e82fe87a0c5583339e93d192609f460de43062a9fc7c376b29e85ac6d39829150bf9f08eb99055593c578b06ead5a250582504a0c548a887b9b1615a59bfd544386f51a3d93750b12d5a2609b64a9b))))))
(br 106
(br 100
(k 8 13 0x2026b1dc3be1c26886d30f223e793f8790aa4d12e692f8952429e9e4690952f9d42f05f3c89e4b2daac4389ee1c96b3e11315c3a1cb64042ecef874f83c9dc11a795d84d54a1da65152f2833904dc68add4e021e67b212424be329ecb5564116968825c1636376425b44f86ed04832113f2d9e82a4b5b6a9a5b6aa2d68b2d0ee55826e353d20c86337524a1565f1de5e1a6bb8d843a8c2ae6f3d0b55585153eb52ae6e2ecad8dc162a4546edd6734923e2a48ca02bb0554b37f59d7654b4d0e232a4a02472ce5a952d34f8adc14a4c7c62442d453e2457327c8091ef73d1456e8d39689f9ec655733)
(k 8 12 0x829ba0d5a6bb1762ed1a0509d546b527213d99b4e02b33d8851a6bb0d14690190ad53e2ec405667b0f224255428775da7d020ee4faec243a930f5b5acdc4056a17590a0a67598509e4339193baec2025590ad53ed30428f26769939608908aec060a850ad48456c14be339a56aab25dac275462a4909e5a6484854f843a8434cceb360859da619cd38293725d467b11a1a64d25969236429f5a842885b3b4c1838132ada3440c1ada3e5a5bc385554321dfc2f69996cc691a6913d9da6875dd1c5b53a13d8a9e43da74a9698b990ea1090b4cf6b3272ab608dd2347715543887bfb4d7711))
(br 110
(br 100
(k 8 11 0x12d25490a149d26e31890dd53324a4e6871b3788ca67214e53eb102047d23904c64dd26243751058cccc21b16ba91c96cdd3ea9145233af429634b41f456243ab96e2c9094da0895b6dd45567e9e8655063333548bdd1451633334e89ca43752ea9c8bac6666672729d2f662cbbd16333f48aaca287718d2225b8708e7724296b0e872d92d5248cccc1253a5153948e1caa8912768a244aa9e448e848299ebcdebb)
(br 101
(k 8 11 0x2722e92ab504d90a660f2a90b69e491509bc1bd2208e7754942d35da7c41481548f62b33fa0824cdb2102b67a6790dd53fbd9114fc27c666612ab51222053e2f95924ccea910ea169aac908a18ca4b4a2c86da6f01be8a6d90b4d76155050da2f2ec5b4c634cf627a7b2393734cee9f1a6ac8d32e9211b52667549532aa7701f5a637379d437aec27343139a18d6fe1047db48933b99d6a08c36c849281b6877b9097346667751254651e496ab3f26e515492721d6ba47aa939a182aa231b9bcc79dc3c99cfad308899e6e102338eed30cf374982f63388e6e7d23c4a9a163e8b4337c6d22b1)
(k 8 11 0x1592051128aa184d1dc8e6f22211cee1b450efe216ce6708cd9c8e77548751dd429f05f0ee911524899c484f2515334e9bd62121c891c8ca5b652aa88ad7395585d2147907748ac53eb32721b4de166674a9210ce9555827a4c3c8d26f095b28d49092c406424a9dd3e27c3b8774f974254b655480880e3e327d3b9bc3b83e9dd221ec329dd3e50c3b822a133a4d62b525a12305a282b2779ca45761195d8f32d15a496722729302adb4d337aee8a9d58858cd66f15a9512d169014a8a2c065e9f1559c8ea11e6f5d8ac8de7725a794fac56ad1)))
(br 100
(br 130
(k 8 15 0x13d0a93ecb45155d3e92596ad43f9520e56aad12d2455621c4396d7610e5d0867d5488da432546468aba5d28a5855b908d127e8dac69a406ba7d08990cb56a121bd8b6795685496ad313a5691b11551e86d35a880a75766f30e202b5378b569a7c5684067e3709c4b9a41f5a6cb378ad13a6927ead934be0fa47ad43cab4b6ab15e2c4e9a24e55953490db55a09b212763218b5acb49d3060f3214b6daad92dd48a8ab42868c556a30e851a2aead4ba4e4379a6bb0895150aab122a291eb54e82d3435472b155656d56d2454555526021237f2a32f16b1953edfea2ad159a8d344b55256ccc922ab12a5149138885adebea240459071559f5a7899e94512fa8cf63333)
(br 138
(k 8 12 0x14dcf855c38408aa5d3b860a352d61d0e0aab399ca19dc9e823a193d59cb28769aec0eb3d1234d26aac4384f666d306956cbaded39b497b34d014cd49a09bd761e49527b4927abdccc92dd5569d12280925969010c192a02954bc2354d92c842360229a96a552f1a62e8b4d756d46c864a41c5a6616d47d2b672864e96d536aaa0d6692b52924f6f62eb4da1943137bda673d040dd53a10e813ca8c3454655ca943316a6c94a190192cf450e925271a23ca8882de9e67b4118b92cb44f6f65368755ac8791c4bde2c1c66f490b4b45213c8a34edd6daad)
(k 8 13 0x1552aac583adb6ea12b5199cf4969214b4ea655822f7211fcbdb04a9096d645bb48fe2a4559e6422bc59434b496af6a18ab950a0c2e5b5909d9c87f28e5a0f34390db6eaa4c94318ee0ef3fb69394855a2b43b8c63e9235d2e89f8d346a4cae9419cd652f05d2028db6823ceb69aea9b21069a9b69576b25067270cbb14d506368f908af163449092f68ab423f1657686576aa5d18da295dac94511f8b0bbc6d567e90a36ea2829d574ac85171b199fa344be7f4da48b8d543e8ba1a36dba834576516e375aa8d10d1b68ac487124bc5b46e160b146b46da41c5c9499967556ea2cf755d8aac94c4cccaadd6e213a9512ad10faad8ea56c469a116b6b592b74d44c843a8fa1bd1a2df9d27e5d6b2ade0ceeb1c5c665ab5)))
(k 8 12 0x4ed6492899cf6a21b53d0ab3c8db25b6cb42c706464ad927559784a9629351eea05d51b55a2ac63651c5055b599c8ad1b451eaa0db5515a46d3f8b8588d0debb11a9fb6c9411a69c94de2c5a931699d6c11fb52e89b754fc665ab507f20450cfead1493792697ad53e2447927425c914ab2c97ad5571527a10a46a7d7609f5da168a176ad24c5982db873c9bd7655dae2a147b58852ec3696d167513cab6ff3d0952b6db259689288ddb68b0108d37aec24b6d809250968e6b22931524b2d379e55aab236232a49bd37b191b2fed3c5837a6f7f1a637aec34c6995637bfa038bac837a84ba8dd692368e9f5ac140cba0c85395588d2ae5a2b52f2b257603210592869c99da611b5d07d1bc82a4d3522b115a19d632d5a880ad4246ea2b6422035d091b5825967414b6b2654b53fab4f24e4ad43aae2ac1)))))
(br 77
(br 100
(k 8 14 0x21497b04436364f4b8d0c58c6e4a10b0513d4bd830d99915115376670122a2367d3760b37182828a9101b4abe4cd1baab065e68475143159cc37020c1d7d69869bb43143aea0a2cf0d8dcbc415429ecdc9c9695067e254b491ab18dc973acb13a809379e897c049bcf62a5564a25f412ac5a49ed7e66a90aaacf5f97a7ac186c44929a655899c043798442aac499393bac53a49442d5557f064f5a70d6084693b251828290151c356a2b29ec941c72e436873320a9ecde2b4902d5a26ed9c8dd56e22372f6a94242c549836b1a654a7ccb9e91b2227d236237713ee2cb1ada30617790a35aa222d3a15c4a95898355929112ac51ad456e4a88aa48d92a0cbb3a931b978d39eb061b2d)
(k 8 13 0x58ad44b4e258942bb011d3ebb0d30f622cfa474fac5520ef01176292558093cb15ab2c4f89d2144bc8742a856e07eaea845d28d6a0e3490e32d44576d51058a84b53e1a69f12a14a35982550541c5482a5aa31ba06323c153e112a320b1541a156e588b18afccd63cf9544350a29296a7d0127c14524cb8088697c869a4435259696506a30ea25a614f93949602b15ab4458897c36822c53d9b8889bc4b93a876982862b3728f2d1a68d8d39cac625a50cf4969a369c34bb2f037087559693311b9795308733b3c342f71124ccba9c95a6870fa10daaa5ccb96837934cb07d9291b86a4da695418be974b113d5096a55cde0221a50897c36372d027cbe1a32cbf88f2508e32ecf0d43b4d76c1))
(br 67
(br 207
(br 150
(k 8 10 0x2be254a169c8c54d5f91aac62da662ebe34cb3d7e66304831a646b26a6cb0be8bf79abc2c58da6859112aeb1de4418cb648b14fe2cfa27c3175f69858982d3a9b2c2bec1a3c6eab250a951e22196d1156a391baab050614265a363f10a594f8559962ce9f8dd7c5087130556305968db4d930d16232458b451a2841f6e26eac45e9624e90ad109edc61a494b165b05a60cba98cba3b06162fd6359c214ae30506a4d5c13320ee2c186dfea32b)
(br 138
(k 8 12 0x13e34446d9649692712850b431422857a1c4a16492b16e9768b4cb389ea8699aac5dc89a1aed920c1a1c957f5f089284fe434591966f2843ba358217ad1125bd94986865254257532ca5c8565b05a618186b044352a449427f092c45764ac4aaec4ab2d828d222434a117665a5582d364d542ee4a8e2bb649115457a050af52b494958214248d542ca36a8b244aa921f64a4ac5945ddde934386b057e0a4b4eff531575f2a2ce8c1659b3439ec8c1935597a66404d9151a492fb0af4325a655b468627417acb68b4e7b05)
(k 8 16 0x184bb6eadd0b0dd5da22157436c9115eaa4a1946284fe48cb742c9e8a15e83f96dbb43488a191d5232555414a1a92dd0106dd5d9dcbdaba22a90bb6eb66c65521642c58943436c85da55528b1ba4f52b494fa57d058690b2ec3b8dc2f5123ba7e869d0659289ec34a1aa8aad0c32e4b5f6485bb162f6aa176bf326872591b0414311919556a869b2c4f58225ec164d54c5aff23868365922725f5eaac5e93d6caec0712aa16a21c5a6cb82ccc222bb6492b5f891d2425ebb6cc060a1651baab394acafa52286bb2fc6cade73016e860f175f15f3e8468615ee06ab4715f2bf83588c1a02c9ac8c12c57f43928bb20251d2348afc5f952c90c98890a54511549431965d8b641ddd22bd0d3b3865c952b287235fb061b1b)))
(br 168
(k 7 13 0x525012923665f052562872360c3413d88b25aa182970c146da767868cb05e7630d17fbba5ed8cf71e21692bd1012667ad982ccc48ca1c35825e9920c13447d42cad2e1934327a32e872f828c912386b04a4a1abd8dc54a497f6883450b0508582ece7a2a4216fed1085d9d062ff67a38a3ac7678db061b2d)
(br 38
(k 8 13 0x164832ec162d3139b39631b48b2c165621dd2254afc4e6865585b9644060a46dbb435db642c89d376022849eaaaa94192d46d43203675d91511b44a757ed5091698cb1a69f588b1848b4ef67b12e16522ab25b2b5bb448286cc16c64e8892a4284e220c5f2ca45a61bb25065e2e473d24a05de67a169a867b5d1492678148c14a1b66721679ca0b431a6ac8a92457f250bf375520712ca84a0b02dd48c3636122bf17e38d0c21848afe364eadc8282aa598da449d5fc2c0eaa13f8da4eb4e2abd)
(br 194
(k 8 13 0x2f5632c7432ba8b0a12accb4b891cf68e504d0d2486c46bad32924997a9d10d575476995daa92512f2ba0b0491a1627b23a1b64285a6142d357e22404a1b24a4b4daa0bd4189165b4caecbc5fc3a98242b2da73d86ccc6097a2f6ea524c136469a86bdac8222a14893abd0b21a733b385fc065ec18685097660b4c36576c914288afdaa244cb25e57ecebb10a6cadc2f492d2522bf6ec6c64962688bd1a6c93450a11b69830a364acb2be17f69a0c8d4e8afa0d479ec358216e85c95b32d)
(k 8 13 0x92af42026592b249c860964bb0fac992ac421ac158eaa18325ae94317669e1cbbdec95d8e724ad47968496ab5b246c3b1e48d8fc5d0caa9a747316ad8526738ba1d7e36bf096a55aa287394b5ba0ee194355fd54c38bf8dd0c32e5a8da3e4b750cbddc376f28ac8d33a1c142f49d1b2bb418d350869a8457d7683c587d09d3ea1a8309f4595769a878e176d92f42a6bea1b24ee32d1e4b54356d2b12dd19a7870b196e4d7f3d080c365637486877252c1da6871b23660cae7210164b5446da65058213b6957d930d2925057a6cc16662233d1823063688c365b67)))))
(br 177
(br 17
(br 95
(k 7 12 0x929825ee341dd764161777152808b2d04a4c0522dd16e1271b2ec96b6aaea0aab3f82f4feab12d86a86938584b616930b2cdf6a4b60aabeb8dc2acfe3d88291ab596d25e567b3b88d2ad261fc609ec50e362871b3f8c985a4ca88d5202dd488dd5a88d4358277a49615fd254fc5491b58551308b550e74266a3495e8baac4c110d60d465b550a324a9385976d3)
(k 8 12 0xda95488d751b17a5b9662dcb32383bc945ed0ebe4ada622d2b46e6e5d16a698699375a87d55b5499877b3b251207dbdab6b50d26c89125ce23eaac4297a2f76a2152e4b5b32b68a8c6887b9b8649b31b1672d928af9dc2a53ec916ad1126d36eac43765e2ee661bb2f33aa4ccc3450b2d86850db32f4ce02292ab1ba96b44508ced05616e9a2bd9bc14598c15b87b11650d767716e599bebe1ec5ba8d2e25a5f59db525b05286598ded90a964a5d5604b8aed6a346c599268b17a285827b2f612567448b79caae6e0de910c126cb4a11821bd22bd0de2f4c1496160cfc342ec945a4da695))
(br 47
(k 8 12 0x42c34d373dadc9b92d6eb6aaeaac86a161127b17a835b8bd34d665d12e364bd558bd3756e34d660c15b964559a6b3ba90b0f68dadc69acc5e9b2ab97a54217254982d4d3929ba7b5b8dd34d66b1096a4cd9648a92ab4327238c357a345663741b21ed0a8d80b456e4b455d0da70512510d25522d35e84a88d44adc36602b56a83291142cb30d02caaf3658a2420aab09755e7e1a9564869c3424d1b371125aada416a35b26e698aaaae835adecbc8bdaa92f25b0586aac5e8854b92d6ccada2a31376e8aaa0a7b15693ab93913b254dc9bc146e96686a4c449ba59a1a77a4949374a49416ecac60c944968242cd30859a683cfe8d830d969050ab551c482a5b512569290586d057abf)
(br 37
(k 8 12 0x809ba3b151558b54fa0c64a5b3711b6892d5d9dc3253e5b8d316e83b39119b85ba0d373b974524224a1a49fc779981dd43978bb286b799b66024bcce85c522d3a4ccc3890b2d86855b245b820d2450e772a0ef1bbfaf66f050d32dcf6379551f464c041fd7f2176764c35060835b96ad513ec9448d32dc829a6b32aca8d6d2b2fe2d6b61fcb390dd1aaa83558d995e3c9368a8c6e8d55082ad54a1aaa17677afce54721b05ab90d26e1ec7f9f41437448a0cb31b086b04f63fa8416592273676ea4c9c90d5558249420e6f1b16e85ce7364dece77a48a111286b24dd09328fa386b065a272b5026d267238a443f889aa8415a739389436120a4ae1b5126e928831225ab752586d057abf)
(k 8 14 0x2fc5ba166f0559a45da161462d21556571d9fc1832d8685b9566910db58b7559bc388952fcd2378d6d21569588837d9c7d0bd5dc3546831ba2f66e86896a8e5221aa3ae85d2c488a55827b0b5a8d534185f81b5ba0e3620a164a15bace4b57e835d85e92ea913e2f4c141869a7d67373d8fc5597e54c51c2c29aec4e834a44509d4760fa415427521aacfe28c2de5b531675baec17aa32decf0b25a1fe562cea36c92d82aad064bc2ce52a30972c58294dfc1a69f25e1a4b657673dd5c5482c66f7b6982247d37b4c4c8573e90d545067f55859cdcbf2b2b2d0c2ce6e20b372fe867f8d8d31066f25e504c196d9cb2892da555a4820d830d96afe16932ce4b4bf59a1a1776b24e862365ddaca1876933f8bb17a20c97a895517b3724abbaf9ed5237438a0cc917a25c1b64a8c9694632f0d346cbb162b49afe1677))))
(br 187
(br 27
(k 8 13 0x10b217bd021a55aaafe8685b043884a97f235d8bf3242f4b25561b9f2a9234b93782d445d9924f537aea0a0bf5dc8d37bd89e8cdb2e87232872f19737cfb4c55616bd8afa17531bb43cf8a30cf9de86bb1465fc2d3a54c48d775f0ab246bbcf897aad0c97abf0b60865d0d3712e82d5da73903257b51086d453ea912e152834fb4d961bb430d982d443ba7441b041bc9fb3b4d760bd42d44d30bda89a6410a9a89a6950bd34cb634d96a355ccc5acbe5ed46304a95f90d12e364c7430556e8aad0e4a2fe1aa905fc36ba183154352ed36595f1058095d17b05aacbe173f202c08d3889010d35a885c04318ff436c84ec357b9d0859a6bd868b39be060a27c912cc1b2633f92334d3ebb1a65e869cbe1ac14a8d9032cdf67a1b746cc95631b)
(br 37
(br 95
(k 6 10 0x1772350d0b26e91937c392342f3e82e8c5e8bb5454360d5485976d31a682b0e0c13faed0b2be85e8ca192350d8355cfce43b9a3808cb62d0baa8d321755ae8244c9a4c2d3748e0b3f)
(k 8 14 0x48a84c1202dd0509c4ae284dd3b8bb0eecb1fe7c64942b8862ebe33e99dfda72388d74929ba9b87f27d4354646d90d3498fe2ccbb3b99f3653321b1b4fcbc1f44191665af53e1bc7f10a9caf4cb558d1598b312236602890776c8fea15d88f0ab1668b37846d97234793756c5d8bd45c8c4dc7e2a5971b4f85c46e4632e6e13f9e8b32ee872315737dd8b5ccc2153f1bcf864aacb32ec4fb2e5e5705ec6d3e599235d9dc8248cb30d93faec45a6ead85ea2e46366362eccb2b91b2ecee9f2ec142c8fe0756c9961c57aab47880ad4d30be37ab7372161371bd3ec9a1c942e113432cc6497bb557492a6e50c8f64b64326022d499d6c23e66cb68c14aea3))
(k 8 13 0x499b2ab28224ab12fe46cb26ea1c6c5a5a250c8ab4d824445ab44a891b69b0506068a22555ed4425e86c10bd5592548d96546173f2231b48d54a18a1aae462ae6e4be1a50e4a4348684ad26a3432872f15737216a1c962a25e92a86cb8db24a49b250d96858b38d865a166f1336caaede28c6e93382b2d0a4bcc104bd0d9685cfc2c5971baac0445a364f5371339ea3d0d5bca9d56f632c6589145865a5d822c63755a195350d5505fdae5f058584b926cb08b978aba1e6c25c938ddfc3e92f86a0da739)))
(br 47
(br 207
(br 161
(k 7 9 0x156cb1b22ad97012ab2b192555228092b404b2197010cbaacaec21672b12651b2d0b1512624759596fe1628b0c96997e93c1c6c6086e93b7526ec10bf4ea3660ef46e5243f83eb2d528b058a2d971b03ea1acb5fb06ab39)
(br 134
(k 7 13 0x54c34ed6a38d328ebf65cac34ed6a9cbc9796b604182d3b5953c0b2c5aea35795869cbe661a72f445478dd549e91b5fc8c2a2c141860a0e8e085a89a6d10834b9561a77104ba0da76b5fb06560de8d0b8caeae4446967a97a9b4cbcad30b64cb446e72968d12f41a76b55b2e6705)
(k 8 12 0x4b49eaf48aa341ee668dadc28c9722a4f65b6b182a8d5e56d32aea3a570b08392939153bddfe7a28f230835bc6e6e2c4972ac3465aa3071a8ac2bf9592527a46e4ac926f010bd2fe2a96caef20932dd6297c944cc91d4ef612db8d4eda4b6173d12d25add5fcaf167d2361a2b59688b1632d46cb09828892b54d3365ded521123eaacbf05e9f67a80aa40839bafe361976b9992d95a36a24cc60a237b2224dd7aab133cb911a3c6d6e0cb96d4c55a5a65ccc22c3062acba9c95370bd4f432d2ec18a8bad4c688cb60dae5b2b69d542d71b80896afcb71aa68a36da4f468a5b2b105689376ac06a2236910b196cada6b3)))
(br 90
(k 6 9 0x267553645996e5d0d107b5b9564f868b6a872f4ce03050f648cd31015486e90a63a1a3d960ef1b16c3e9ed6eb128625b2b6e846ca3cac8341272910d3c196b2ab61d6b061a32e02bf)
(k 8 11 0x2aed3247331832d9e9741bb434889cb4d82951921a6c99682c9929d1a6916eac4aba5a8d943274abb4c525aa50dbb1b4883ece42c99680c3582bf1a6809822dc6caac5bdba5d97891adc6caac92a7ad34a8d30a92459669b756236410ab780b4437522bd828a910d2aa4480912d52022f7558a8a3c6d3d4be1ac1093808595894113fb0a0d0154880dd469a873948b757e4d1233d905559490dc82a144690696d56362358712f3456e40496926dd5fc6eda182831824792ecb0c14185265f0d5fc6e162aa8b20245cfc82cce86244bf1a3050c94a67e99d0c9ca5a25d1baccac1bab6a8723ae8c12c49527f83196bf4b82ad933f4b53382cf5a76b)))
(br 95
(k 8 12 0x202b750c9ea0232d49407726f141444afb061a80e349c92ba0859db50b80b7464e0a27491b0495cb73e5252b10185a57671232f61b5f2c2376feafd0e364055728695e7c42f865b2ec958a1c8d8248e7e96e4ca19018585ec34595bc6f7a371ba2c286af44ace24888f80b75524fd1b468bb56ccfb2723af8c14049f8dc51f3e51e7e57d47e196c95a5b9327ea383d964a121a47b2e031b85e8c2a9012856a445015495f19743608a11ba80aa46e9974342c2bac14fe864fe17c32d89fd4d5f50d763748309332d42245bb43091a4982658a921691091afb248ab050618460672916ec349c8304f6b742c6d2a65f018dd54508584fea11433d11b9cc357a1263fa84269964ad070d608a91c40b31b9ca45bad3)
(k 8 12 0x5dd7c2dd06324a1afcb43059659c8c50850aed922444fc457a106b760b4c4889699747366e257e02dd0b54187d6c8ab101c0a84cb13e83cb9331bab5c6ece0debb1762dadcee22d1b0bb3b8775b85d9dc3badf0e5b11b3056e830dd0bb27d926ee7caa1830d8d925375b35f2ecbc1a63f216699657a4e4715859225ab726696b4da21b3710d391d84196d342b467a15f1b2b78da172f1b333808406bf9d0bd67cb5afd24649962f4c9b093f46da3230c1d267f2f2b623c5e9966fb5cce8705)))))))))))))))
(k 0 0 0x0))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x200008020000000000000000000000000, 0xa88c0282080000000000000000000000000) :=
  (br 97
(br 118
(br 123
(k 6 8 0x2ac5592662b50919f88acdcfe4756a45498a7f1d5fae452894ab536263115a84c5220d69143cfc3d8d6495594c4df3755b0411d98ae53a4348fcc494a455e1232906f112879fc7556c9)
(br 155
(br 51
(k 8 14 0x4a7769f1ec09d5fcc515c68a5e2c5fe4ed2cb9fc20b0994a22335052fe2b5b1824e662869058accc486e217e7f5682046147a841f4febf95894a6d92414bf11648536c90c18297e213294952164e9c7e2b4908a282a849b0a14790c486b333109569fcde1293292160c148a9599490528a432526b84856edb6141642a112521b2160b253f83050b04b64897b4ce4a86842d043165282d6c129b6a855a92a942b542b3129509356484e51b4182b06435f172163152ea316532124224262d66521e4b15ec454215b62ab2a2a632164d1c948a1908a398b99d4c5f921cd961c3d6c416c25fdbe620eeaf1fc8290590a7e9e4f488a62a490564e34a3abe2fd7b69b18193bbb195f2f464c16b7972c6326dedde4cdd8589dcafab68913f4f3587f2be8b5fe2e8b23)
(br 59
(k 6 10 0x2e488a42a2c8c568a51125554a9f2b5822b563050b94255abf0bece466a232b588bf22279124989d57226c48a3c479247560ad40fead4584a4d621b21afa455e1ec58b0536242af2572d5653ec9)
(br 43
(k 8 11 0xc192a25568f19723d622ad72951625597d5a848d727f5fa744782862b47111588bf5cc8cb32b06115e4151f5314a28e8955cf58212b84ab2182ab9ea3c04391a74febf5c9d4908bd9688f2145e85e9e6b28960848d153cae41947142892d6512c1558853041e49606560d7c42973b6d1c868f0af36860a24f26b06696c958c544c86520c1ca9851182a2d429f1232e53a274a145830aa67b06d204f645a855e304948da8517e308449fea69d131554de955587f105919b4116af90a244493a42b053ec9)
(br 35
(k 8 12 0x56a349511f48aac588c95692b0948970a28ab5428b16220b15568b109d5aa4566245567f2be48e8e021a35835f1922b54347398324d6182918bede484649aeb75f091648ad50d1d16af07fb7890b24b93e85c90e2a19a5ea8490956c922a1f646b9368ab0194d67f55ae435a856615e6b5bc559435920418c6bb18a1aca3424a96e14ca42484cb45cd64862530957c427072d2bf59ad92d5668e0da3ca848298ede8b60a7c3a895172b52c64868ea1488304de434f8c11829f12355a443053e304b5489067a4949eca54507f88d8c8fabf09328c107f55ac419fafd6d47243832192199a86568f)
(k 8 12 0x26c48915cb84e4da91254aca268e11a489b443444aad23473dabc2e62a599252b45894788ae55615348d77c5aad222c436955218e77716a46acd2a11f589941b45fc54eab91625c82b27921d1c8addcb2ab4d9fc564a2921accacb22d4564d6c13a860a22a12ad228f0734a8608fead598c10ec488da998b13f9953625659082a858275222609090ea35b05429147858d4c3c8829118216650ab4c9428aca44d611259244ff83111b1b6e16363566924b496d1490a1b59bad1d566f0b9304b619221d1cc60ab60d1c215422348f6090c60cccde2a2b93f8a39832198c183472d92910c58d31dd887473184aae4fe25b78368ff11243451115e9058acc437983b78c104337a86b6334b9324ff09968244de3fca4b904331860d1cde324b93faac3070620b2199a3eb29f)))))
(br 163
(br 67
(k 8 13 0xc291d3ab908f2b58258933273691114ed1573230be8a85922d824c51515a32b048e182592e73357c94a8b753791f30ecdd24b9ccd5f2d8276de94b04baa22b9969154c4335832908929e65b4a8b1128b2191a842255e4e521263153c85156582263114ac589720d6c157929406eb1fa58b4a42c122a1e43a9b5465a582b99689ea42c114652d75b48488c68ab9090c55452c8b94883cc855ab191aac5c8b9282898086d131504db39246b7a2ac10adcacdb013a8b930501568aaa97310b94ac8c486be57b042d956a5a468948ad44768a9090d4b495c869a48456c36ea6649996b6d9c8910c156a140db6786ad4868898e9948e91da2885948b5868d6d22d490a84284a6aae3f010ea514ca2749b5ac34c20a656c346527448e1b6f21a73468558b5a4c7c2ae622ae7f1d0b5ba92d97c8d72c9)
(br 51
(k 6 10 0x3043cae4af8ea94c8c4870eaf8ea455115e9219491544494c865a0a2a252b98d2c94b3498a532191a844c6463c8afc75625150d4a642c9)
(br 43
(k 8 11 0x1295cc5ea534b2435f19a9094b3a92954d3e296b995cb45151619b294f8eb231124a8fe0cd5f5784b0ac3a92ddd8433785c9d467730d647452cac675f242164a23ac8d1eb513a14529508b11293dc841458fa474b3da755e18c90ca53ec91314b6b24b67a90894d2d610b93acf41835723b6ba0a5a169358dea1a5a263e0ffab2423067a4f521d59ac5c91d5d5629089f1d67bbb252b0857cc5129ed2e462e45c9628f1624c592851594792a53523ba88f2565ab50c9ac92a58a7656ab)
(k 7 12 0x4f53eb911157ed223e3a2e4ea94c8c4c5598a894d14ca5155a1835b28b31959695143ccae5a223632534514995cc646a10a0d24a087d91ce56216339293310b195d658228c51c54910d6c15caac28c60aad1a25440a8cab3786b0ad409cd5e17c5caac48972b33f8ad8ab988833d2924b6726508aa636f3ccad1eb52462b4de2b4be244b1255565847321a486468b5792f484559b490b053ec9))))
(br 171
(k 7 12 0x17260c54146b99fc752112a2b5164048aae546bf046ab51620447662b94d93ec9060a3d29998609932997c144250b52ca6d7e5623c5cdad4b11daa905479675f13abf9985a9926f52c0c9476d341c58c9b19411129ea57d7b583286f44b26a632432d844159289bbaae3e57)
(br 179
(k 8 12 0x42d2f0b92d9571f1292d85b5fccc64ad662f0611298afcfe202bf2f7af85831292e0e3a6b23a96c2e7e0c185dcc27e5b448a796d835f25aad9695ae629fafe67b705adac56557830de43456ae4b75b0b6225574b8fe6c08e860c946eabc19ac8ea5b0b9f8437366f0c9aa8753265aab52e3e42cb0a3f8b217731425a885ebe8a182a1173c5ad61a6f13a225311318ee2cfe49616bf97d8c24a96a842be6b4582d9ad0ec915f4590b05b50da42be9d3591d85d150ebf9f864c7482d4c20b0da9d2c5c9420a12da1c9b648b1324c182d7c10aa1262474c99fa750e0869d3f84eac4b94dafe6667)
(br 187
(k 8 13 0xad5f99219233192bf578bf51cfc3261a325554068a27280a8c9f358cbb174b146bf3f86495a952be9b172828b95fa8e172f1625c89120a9f648c94469e075a5dc52921b0598c8c129c5e0ccbd8c98a5b0b9f92916a2d53abf2022c4a13789d5fe0c297592de5c84a2a21ab98e76337815a3739d8d7e7f17e1bd5f08a9d67256a02bfdb8569ccbfb1c2e5e05197ad424662b115a4fa1aa794b2172f98ae44f8b78d69fb496a1444c6176f48b04a794fad8a7d0482a9731b782e4574f58c3e90db1e5ca7d6cd609fd5d3cb1a9f6f3fb26462475b1394892d4e56a5d432513599fe6c2849bb48b0912a12b4e61932d559310b9baa5f3991d8e3e87)
(k 8 13 0x869315c8446deb93cc8c478ab16ab9a791d48c2fd3a286d227b234899e7e172b121a80aaaa113f3993f15a75630a1325729f979ac2ae9e446c62829ea62b1d3cf205f55d05230a139a475f1559a8ab2eab9a0dbe5612398aaa556c29d06d9894f8a87991ae4ac8aaa7482b06c70d978bf058df4b23aaac55a46911561d65a44646a3123488b98eda49c92f988aca4622b59fc2c60d23141acdac0ad398ccde194ad2390d2b2b92dd6c2ae8205693c664e53f4c4b6abb5a474bcd91d22a9885d67eaba0a462e6b6a5df44c65a91939051c25574148ed648e976121224651dae636f95856d24309014697224659326d26d15552d9291a4432448d56b99c9694f45ad56b99884dd554b80ad6c71f)))))))
(br 114
(br 136
(br 128
(k 7 9 0x14b155a3c645f8a927633392825b549316a7310b52bada15259ddc44967478c89962cb44a53626b295a8a953d47558a9a0852a2462a642537735b12a9968516e74728a52e53778cccca794f4b94b11224a8954dcc9883faa6ab4f5597318a9ac949a8b362df56b2f)
(br 140
(br 163
(k 7 10 0x10d46f0e46e965f21a514609525ac35ae4cd4514160e7f0d2fdcc4b8975489764d6a578c12b298924aaa1aa4d4460a62cd55dfc99a8a3272d8dd3c0f2b3668b3113714589896ddeb346e33422933264f3ad366546f6ade04bdac729358c2ca486d9498cb4a337)
(k 8 12 0x3051b1830b03f25252cf257598c10549ff4eb30234ee21aa93fd8d6660f5c6e2ac25d22129c6aa4feb353c29652f7e3f15d675928cdc2a4de31f5b4b819f1f4f0b4a44d77f5585590f4101caac9e4ea4453d2f0b0ceb98a5a1e9e63b58acccc66d1464c4d97e1ab50de9ba8a94a245e98b4c89a8fc6f9ba1ac512e12f3726fbf1f82ad226728a97c790d5650e9dc1cfc2fa45a5c4b52f4f16a10e5fd499a2a4b345d2e36059d150d2d8c137dcc5ae1a0bd7f94d2c62cd64a662bf9984cb1643d14bf94b136bfc5ca42f92e17d0e62d522349759c3443a9628d7e4ba767f77))
(br 134
(k 8 13 0x13652aacbf028a6e6962a16b50c214b2d85aa21469726e96ad58a9906585819e66ab25285ad536c106f126ca4e92f27eb3d142ae671d858772bc8ea62a362b242ccee4d8655a8975184d13148ca4c52748eaee1957759a627f16394937629461fd283fd445927f4926e97905b99dc4dd5682a6c98afc25d6a31522475770cab312b313fe949788e996c228e1feceab2d53625ca9cc57fd91c822d92392441fc6f55a6c254bb97e620fb6d2454abf04cad499c14ab59933609971627e495319bd34234fa2fcb2324c293737b189bdee63290b6e0e6e58d3197c14a6a9)
(k 7 10 0x2d49691ba4a542a52e5ab1451e6e828912a56b3118a14932d0444af5562f57e0533ecd44eb150b5a826e52b506b3284dd2c2bd1b3744aad822744cd7f2921613b7332e890ff4f97aac566960dcac9449998bbf1f844aacbf25cae044dbc5ed56d36d37846db4164d22a223512abb6da53197cdd5325))))
(br 142
(br 140
(k 8 12 0x145584a7a5c5ca1ac1161b5a524a55235d724a4a383b876c2dcebf6b59855ca6622ad9721a4358b5fd576b064d2c55d1eff2960cccc79294b9661665112ea9608a5ca428d7eb9172a5a5ca594f4bacc578b52bd0e52d2ec1b5c7c5e8bd4b95621a2786b4ed656a13a5f25c449832fa8c544aa224c6ab648b316b0d06b2c98b44aad8216619c2257e6fc5aac9e93a55d6b8fca454706af98363c4bd1efe5049d5b51fb584ba8e730d548af9dc2b2a397c892da1c264b651b24bf04da44ce43aac11f43e0d472f848ad2a2a244cb16a292a5d733f)
(k 8 11 0x20b3d23f31102acc94266bf2a6afad69627b6747e8223f414c60b0d2d6204a0c355627f0d13fb5c7d7e2a34b13fb3d04a593f40c945f8bfa8c7e5225cb4aac5b55262ad451d534128f2d98ae4a7939af88997899a6e1a4368226d310a2acd056a15297cc4bfa3e2d459d5f4dcccc24cd2f35c360ac1151449290851f481a8a6b53988991fd724e4a4a64a5d358a27f8d27f4b13f4cece14db3d04cb852822974130672316637307faf9414c552bf0afca69a2a5824bcc598d861ac9))
(br 130
(k 7 11 0x9992ed65126ea8a8217b5144d64a8838e24a9cd6625055914b318696b2533513386a529bd442735b4b838cd567414c632a9089a48b09c61a5442da97869c6320d3966da948bf4d53b1f2671998b2446e6e057e6eb5b184da9663298690d021d5b572d6c72926e2b653318f8afcdc8f93124da48f86f9b957571310ef0a26e89acad4868acd7e6e26b4f4c44dd135955cce32c1)
(k 8 12 0x1234b98ac64dc3e89fa44ef59afc34aa8c18f8914e915172b5149bf93fb0a461a1578fcfe8a4fd7713b79267551619fc36b228e752969f9334fefe8fa8e9d98c649f9414a4ab27eb55c85ad8d824bd2903bac34196d144fec212f292c2b9cbcef59648b93064a28a97182173454bd7ca0941326734f2b294853ee635ebe872529b18bac83c9ae9eab60cccad93953c2fac5a79872fd6d2e5052d4d62a14f559ac4d92ed7435834714617e8a21b29253af379614e4cb8ee60e2ebe2455f1bc4d50f4f09135dfd5658462cd5390c9aca72122246c70d94e2c3166b4f4bcfe330b))))
(k 0 0 0x0)))
(br 133
(br 118
(br 132
(br 130
(k 6 8 0x588abab693352cf310c9abc84a2a8651592584b0d0c53e73318acbc628bbacf63419456486392f2f0abb1cf55b1f)
(br 100
(k 6 9 0x136672ee773dc20255dde9e9793114517b69978a0da6434f8d8ad0f24aa6e3e0bd5c9577d12a7bd847bd165697)
(k 8 14 0x9727c3ad7c47aae2952f4d097ae70e2b4b95284fa028de1d628712e5692bb089759e62bd23e98931528d9aa9839f8accfd1f27e8fe1d2e15b1f2428f95eae2232b256304a525675a1d7c8ea435703ae9ea6abc7d8e7baac978b904ae63a72576f5c93f55a1f0e67d4316398a872f6393f4bece22a8ecfc4385caf663a1f0f2baa828b3d9fc7453ca298f0197c842fa6d4850e50cbe991a89f452b055b63caebebf0c12c2bd2561948e4acb6b9438c730450d2b639434fc5555f63cad0eb912b638c7608770da4e92b63a1d72a50c79c8c795af57e0c1afcacb7d0c57cfc0b241afe877709ecad82c7558c72ea27ac760e1466561cfd6c61d0e2c3772b2a0a9b87ad84a8b92f54777a9c7c2955f8093d13d5297b1fb1cbc2857a59d2f5c98b1155c97b773162e6ef8d519532cf01476d2156b9256bda2cfd2f2d)))
(br 142
(br 100
(k 6 9 0x13f48c92a7e51e463dcbf17e8115c6f4bd7c2d4af909ee2bc9585525a5d7e990b3d8c90abcbaa4257a39ee2622449bb4844a449ba98915ca549fbdd2eab)
(br 145
(k 7 12 0x2442888713fc1a7a4917e754cad4a3891639254384f50ec753c55d1e4217eb528eab98ac42fd9a51ea29692d05150f7731d7e9d27a9117527ebfbb896d7d8eb58889fafd3147c12a7d48cf672b927e49531a7843afc4367e53e43874b82657e972622c4a3288fa2a24ed3ca7a933f5fa1eee10f630a8a5c9628b555250f5f6385550d51dd4cd4868ed9)
(k 8 13 0x21d12d912128db2ad15e63847c5458e8eb3cfd0eb113f4ba8e8d9ca46db22873928eb3cc62ab913db489fa8d5909938cc5b23625122a9ea5759888626d2baae45189ecfeea998095f15c872ac57ace66a245ca02a52931515651d5e21e3731156588ad4ac2b5b247d739b288d92575f08744aaeb21729717247d128780cfe82b5086cfd014c89fc449fcc57221c8a8ab98d3c25eee2ad0f3f6c98707521f0f3f033a1e660ce879fd9e8212b4ca5c10db4cce02a50ee404b93652e0975ac442d5722d61a4f68b01272d943cfebebf0a3aceb598890892b5010eab0ee744450e529956a890a4a9495cc53f5aa660222b431ef491639fc444b8974e96a052a7e6d43aac9f86db3a5d4604ea1eab3f5f93f66c045c5674b97751c439376755859d0e15643c56ef3f5fcc5732d)))
(br 152
(br 163
(k 8 12 0x25b2b225425aa1c43a6c869bc9592d26d2bb7a1a3242bd924858305b0a0c5798e12b1d4839689baaad44c89937c150e32457c1482cf52b23e1c9084ad4588a2ab5aa8b3c542262b432c6958b6a8b63b3c4682242af243852c643a6d2b13254d8247d733d9689eb04284896096264abc3050e9b82aacb7aca305213365a2b6af58e8a2cba315f7fc292f2b62255f210b4db447a255f05b0987193bf868d0eabc3abc12d60c163f639ea560fa9f0c93dabcb18fa48505b7a1c28b214155e17b054e99e9f23)
(br 99
(k 7 11 0xb525a27a8763d8791d8c21d6a10f874bd6d53095a1c4ad0f235a84dd4d432c72b5590100976b19f1ca0e7d0f2b5fdbc0bf17f774c92c30ab59192b4b9394044075e4b30f2b5fa1ed635eb548c9b0995c880a56a54392b4dafc3997a1bc4ca1c9592b5f95d4a97b1cbc6c8bf5c941488c2cb42652e50d573d2fe0367)
(br 179
(k 7 12 0xc958a6c4dafc969564b592305550595fc054a0a75517a55d0522554ab0b53aa0a55b25369724a1119faac5a8ab6c85285297d3f55d045aa7ab4c158283b186719a790ab9e97f2d8084b94c5a9729b2025cafeaa87)
(k 8 12 0x26cad9bc2ac5e8f655e04a5d384cae490abd3f4f0df3f0b91725fb58529bc2e5324bb19612e49f0b529636545724ba7cbca096a58e460995cdad219594148505a18536476311225d3667e575b8f85f899e39554e7176b18b9193625644a64834b8c592c83106975fd8e5e17f5b2d65790155717412c2564afadcb67e12f2f16362e5ebf0bf1b4af5c9155584be2c5a956838dd042765f050f22e45e9224116289b1a5723a7a1c5ca023328a922b51558aafd3258813b0591abd9211f17e55ae33faa87b156b8cfe5b5911f64c1418b2bafcc9aa8992f64682cbd2e50caccfc28baf246c69cc8cb4a730511b4c97a2da48ad6022d4bf6c8a4a5c48e9e771569b22a8085ecbceabf5cd550f77))))
(br 102
(k 6 10 0xa12c246d4221d132529e96ae421d425f8b91235352b55a0a4ad910528f23a7a364ad5963852a3651d12a124ad9a2c842e4a22e50e016d0eb14488952d056a59c90a957e5a463a94495025cd165b01)
(br 92
(k 8 13 0x5fd04a8b644bce417b2f9cc543de932d13a2ad2b25f1b5a8894acbf055733715a7262aece5d0c94ed865b0104567280afe5e13e6d1714e857f0b8136c065a1dc4398ebf17e4fd245a9233d91c4425e825067227e50a8741959410c1c284bce45f92f55bbcbca0aab2b1224f412345aaddd0e27d2b4b95110f45a3c8e2212bc2c444ae229cafc244a39470eb77aacbcbcaab2b88c8c284bad0e6a5cc97155c1ac6bf9795525eaad1e47418ad3c4e51f8089fcae22257838a92b22a95d557e435924ac9ca3627f018fa57cb145312baad60288a2b83139c3a564e61a0b1a1e7f2f2f24feab2b88d7e8225656d3f64d048faaa1ec9fcae7b3913e31d4795c465b59)
(k 7 11 0x12513f8893992860a6725143c3923a3c86c28105556b1191a7492880ac3479097725c90a7b4791aac506424e6ef1b28e314a3ac62216a8717e96ddca0a5b4780882905bba5c82a43473dd922af2b51c95a8eb116250492966b2a4891a1ce527b4744c44588bead4a12c692348a11695ad052d44c042b45895725a0890d24519632591b654b45))))))
(br 124
(br 132
(k 8 13 0xc19ea6468aac958a396b244b6564b4d125a5ae56b99e88334c58b246995f1627d64d74959a73d28618f538fcb64aa528229427a609f54b5f2bec9928c7149be8a34bcac958a751cfc1bd2e63859ea6a543c7e5aad2aa50d3e27aa520c21d0237851a05562868731d4aad68856925af9210a5ae95b25abd0c4952e98c7d930515217d43cad5a17e25d5b1f16b9e9555157f2b4c84386f21ec623e47eaa874884ba6420d2e106afe1d6748a1e56bf13e5389957c9f4b91f0918fd0428e575f43ab54a14351a5c928770952da9cc6496be4c60aa90ee5392ebf6492b1229091195d3c2469e566871f2a61234392ddc1114ad3e5614a878f89092195d3cb1a9f1f4ff0e16382cc48fc96ee9728ab48c9909559594f9fa9c409922aa8129425e0a51b264a192571634f54a878f95f2d221ebf5995d5d56dd)
(br 152
(br 110
(k 8 12 0xc3c8458c6c64a373f0c9b38ad0d93cac50e6384396cab53cbc9e8589ec36a9e4288d1c5450a08dcbea219d1b90a1410f4f5582b5075129b215e956aa0f28d8abb1b6431aaae1e9f21928b10589dcde31c975d5a96b0aac6e5f770a6df65629b7d8dd9c53a3290d1e8a911226c91b4b8912d54e53d1b9f84ce55050a348ddc554bbd1522236ad2adb287059f2b45488611dd6aa7175b1a228db1e5e554a9cb458d5628d5ad92ee21ece4095297097b1b1e3e28a28e5a87020cae43a8f0e4bc7c96c468ea5)
(k 7 11 0xc91538f9455765e25ac982a94528a764963a0848536c9828ab0a39568736a94519474db242950e9fa8eb996ab4529922b57218f1f14e63cbe4a053ab536c98296731c324ab4b9a753cfc2c94a1cc9b64d1e5ab515251e42484c792820c9747969214e48cd1421ece63a8f554952223ca317ec70f223d6a42a9c2468a0795fd55059c834c974796a1d4abd))
(k 8 12 0x52ad4528d343c550512e14b2545682c11414149592ba4842cb60207dafa5c8dddc69d5e4ac92564ac96c4431d22a19e9414464abd043cb602143410995a953354b65609143ac44bf2eabd064add52d146091f1478731e5a0979fe0c25c969d495a1f2a4ff06a58a93515fa1c9460cabc68894057d928ab8aa341dcea55855a5d932d5a85554155d5c908ab97e69a9521928912bc2acbfb1d0495b4e2a87048556b506143a964a4f41ec7d26a6b4aaac8895a4ad4a878aa5e9e2ad1111ac9101428c750c7d5496914288d55418aa9452956324ab3e825d924054b25468972822fe02a52ae5ab51515193e29e9fa388510aa544496d1d0e09f96a8497922bf63af68ab9)))
(br 114
(br 100
(k 8 11 0x2ac2752dacae414a9fd05720972ae82b9b38b48246faabced24fa1336162c741cc4a5065f2c89157859558774ad2e2832b12b4bae425e77968b0d0656afa2877161bece4a0ac227f29506cf33161a0cae3b0d27e4cf1663d8a4ad3312bb18abc5cfe1a28ec10a7a18b5a655fadd14a2a724e52bad83173335942ab608ab8ad3d5e2bc20cbe55cfc41929579564e69f151472f88acae9e53c2f52d4a687770bea8cfc9629e6b55a5d7319)
(br 85
(k 8 12 0xa54742961a29657410a3c74584b9b3cac10363b3c9414491b18b908fa3899986ce9b15130cae3b0da0b04a085cd642ce9b6094a9fc761a1822cf1d86860a04a55cd06572914f282cd9783052d669738e99425b67a392d12d668a98ed9e7e9b86c440a944da51515162cd608895f3b474786d50b069e25c2048ad1d7b4f0177173f4b49fc36523165d33b2d22a9fc3533595c899122a91412bd5210f5708760d3c11aeb3fc59ac10ec195a9e5fd41a39631378b51c53c11e2d82879fa3c136a92fa5f6a2c19997f0dd15e30b06e695a3e8e5dc55d361d6c72b06ba88eb8b9fc363a14f7f086a9d3229d426d0a7b166b02467e59acc35321335929f4729f3550c5435a1a26a91122c59ac4aeb30d4cb748897a4d5322449a9ba990919495999e2cd62536313f2ea22a3c761a4ac5ea9e0af8bacccc8aa7a29e7f3550b059b19)
(k 7 12 0x718ecf41be3b392869eca5824a5a30d054b5e3a4e5299586ea0496ce5294464a444c5cb42c2a747b043751e63d2e9114228e5f1525a49cdde874f21c5dd61a2977584bbaa424481bed0e9e4b4bae427e87238c1284b6cd18221ee614f8de1c8d92d43dcd4e544a89823d57c5481edde8643d3c969352ef4330f2b259613d87bc795f47683474bb5e32bd)))
(k 0 0 0x0))))
(br 85
(br 112
(br 130
(br 108
(k 7 12 0x10e33d9d511234e891a76aa65167a394728f1f48d061671b4fcf42094a0832b89f2ef4133d1d662c3354f42b93d214cf473263e61464d3c09a1b70a9d20939324cb6128e41cf646a124697923147c2a0c9192ac93288327e7b0d1472b90e46d214f84ed54a693b4964a2455e3e53cb7d5e460575953ac91923b0974e6c60c1cccceef430b348d4225c4ccf2aaacd234e840a748d6099e8f19)
(br 143
(k 8 13 0x246a395c36a1c43ab426241409522945694b770adbbcc4568968a15a25d2b4d15b312ef2f26e53eaf239988c9ac145a09ae8e6716351cce43a0c1968ac902143ab4da9d192474c9ab8831926da38833241250236a750e424c103697cba5546b23492a92a20da4124aaaad4ba243269223256a750215a8104e660b4a63534bce6ad90a9c97a8e3342cc1132d249b52eadb48d3d4d4728e5af8e87064d4c96daecea3d3c96aae04e6d25c85a3d8e9a2a737163a9ad7572f6b185eea29d1572fb36aa23c66aa36b42d1e6228b4721c56983ab983a3d3ca8931ab8cd1be6e1492a51e85a3d8e467f)
(k 8 12 0x21c8da6f5326f2315e2b92327c53cfead4b87f43cbc9ca8a23a2cf1d11d8c8ca6b4fc1896e3531a0931476af470c98e8ad26311098a16ab1d2621e6ef19a391d4465e29f772ef3708532d1ca79492150f5791ccc2b4c11b8ad3f839cdcabc8c15739e2c8eddc5e21d3f2f9986b19c464b251437bb97c1939f888bbcce324f4306af9f267778e9cc4e93e1b8fe87a3a9c4dd5a8da3a29b5714ea79494c6af1d10ead91821e364de46ad2471d9e853c98a33578e88756c8e6613123ccd60d0c3f85721cdb1b157b18334da8756c8c1b43fc8ec665c12f2e2147f47d8c48c4b47d3cae0c67353859c4e6d43c768eb1)))
(br 134
(br 83
(k 7 11 0x23acd4848e8a2e7d77a3a032f0a3c8d9a19b6902f2f90f8b167336f2284cda2dde5f610914e97a123231234e9568a2c69d122cd9a8672454a62c4bd227314aa89423c99b63178a3ca448c8d1d25ea392fc597c1238b979634768e731225e93e8732cf4918c92529edae7e095c6a6b3d1825dcce267410b34e9831d48b368f1906b4286b1fc37b195319b7712a66d1c2959b2f39819a950ead)
(br 108
(k 7 11 0xa320264cbc4d68ecd135228aa51443955286c7354e82ad851a4acf42c90a48d214bcd6438948434d6473d19280cbd3a10e48cbc4192f48c8d9a21c97a4491b2458ccf3d4a994bbabe4cd23ab84ecf4bbb368f1928e5de5e1cc0d2cdb1d1c8e1cc48e6e0d2cda3d8c66ddcce2536713f514b897035cfc8eb39b50ead)
(k 8 13 0x12f1fc17c2fa1e8ea331a518874889125f3f10f231578e95f2e59d571639acdf0612e3449f43cbc247639acdcfe08e5f31b630a9a2d8451b1b35a3cf425e5e25f6723b572c2bbd1cbe0d1419225f0832f95ca895a9719ce64dd5e01dd1d2f7708e29b475dcbf3508e15b3fb3a150f332664ce7e01597eee296cf2f025cbece4e9355a49aa453335cfd0e133bb92d0a54466745b3cbd2e122cd19a6519aa285a6ce66e8c66dde5aa5214a6897d167e214915699a6b0852455a669fc3349619a6725ce667d772f94514aa2ddca8cd48543a768f01)))
(br 102
(br 128
(k 6 8 0x1114751f0a5328329eca568832d14a6a3a85294da8711f4467e1cc8edde5e29566a71193691b2331d5bd662ee514db3f3291d23a6d42843cbca0c7c4b4b237c454b47)
(k 8 12 0x14955646d925aaac7c6ca464bd418fab40654ab6491aa8398fe43ac43f8953390ed925e43a9d5b210aac7ed64f4556820a2ad58ac31f133abd7e6a47c998b1a1e3f572929995aa7918b14f4598be4682ba74d9bbd1448d2a4c46153b232eeb1ab33fa2d046c8832b89d614a2ac73113b3fa0836966ad58cd68f1915f48c98cddb2194a51b363488a795c8724443922514cf3d2463392212b6d9888d8cb6425f3d46522a7a3c44426ae08e431325511a4899e8e59c9ad5cb1887ab923a2d1c2479f2f8689fc344ff572b8a2d1cce0a32343c7c344be233472b90f334e93510a3f8b59fc8f2629ad86c611f35214af471233d856a1456cd4da875893d0b1c8e3e1949698259a3c6448ab427b8591a554f1d))
(br 142
(br 78
(k 8 14 0x9eb048f933a3cc44c69eabe4c0712bd1c2b646875885f68b233067a4c65e490809a375a38b5d5c48e8b479e896d54968c9196aa9aea65e5f24621e8e14791a8f063444c68e7f091d5666952ae26b3148e8ea3ba84e6c68753d5f61c9aad7579e84b993770fe5188c123a7aee6b2552e05db5889649cc44ddd4e2466512a5ea250e3d099ddd4e554aaccc7f4b8ad22529192d143dd4404952094d48cca2f51212c44a62c9149a28fb236895e5f510a92e83d408bbcbcb107333a55662b53d215822be53d0c4a47f29d932f08797843d5ed71f1a24a6f63443da2d1e9b67)
(k 7 11 0x6b21c43d1c15191cbc954b89143c7c2a3630c1a895e8e12a910f68543ac484982113314650aa70b3aa29797836a5d0e65d6751c3585e9ae5e4ac7c2463e874492f28c4bc242cc344d697a2a4425b4751836a5e5e858086f091378ff6310a44931147651229536a1d624bca382468e6b1fc47632ee2c53da38bbd9c64860dd6ef51979cc9192244a1d4ead))
(k 8 12 0x4bc08285b492f4f68b4710a3688558935544bba8f672a209721e3747b3d165f1f12f25f37948b4905458fc249489ed168f192a629b6bb3929448b3a1d6221d4f21087568ad4cc43d15219483694f51a0c9f4e8a3a229f08790ab54e2b44251956a156246427c21e42ad4292f4ea9c10ead9084843b7d28632b19a9092d72112e2a49f3294b29112439474f90908e43cd522b111226f5528b479488954843a461255caea5a6268b478ca74a2843a753e1ccc156a9e7abd)))))
(br 118
(br 163
(br 142
(k 8 12 0x1b33d4543667a572c6c70d9326aa05689a096396a1cc28d929f935dd66989413642c4afa0a5ab98ad0c968889b3558a8b2cb6632b15a9e9732e7674f55e1926f7b90d4f48693d2b6fb6323e4f6c64f6e695dd496a8a86c44b49734ada625415fa736967cd8ec23fb15c9316c94459d6b01a0dad0f3f162b193d57864c34ad2a21955eb943863a44b921c2e4d988a42251115d5b2909470a32447d46b99684f522b932452531a8ac4fb23)
(br 152
(k 8 14 0x3641b21d9588714286d8490d3d3d20945162a0c55129123e2c2879591126f1544ae41bc7fb3915444ea446563645c8b93d962878fa6c95915a792b5287921c0b12cd9cc73def6544b3c46c7374ad3749060b1cf64f496a25014acae29f2b08e2c58e414892d4ac0d6c12ba25721ec304de6ed4b3fa7cc74da643048e63890ad4d93248a29e1ad0e373d8305212092a112593c95c518d99e8d9129e3cad4f2087b15d1287528950453c9fcaca969f0792fb1c8fa1d36831924a84d4dac9508573263748434e0a90c8cdd85ca54ae7b8be9e2e4589729518215cf22c45a95d324b43ac8d721d09160939589067a12c7b356c99acf72ce306824f82587e34c6e6b588248fc373da1c918c110134cd6b1d48592f864d14a0ad4ea093454842c5a66d5095d120f77704556393318f7673dd36af)
(k 8 11 0x9150c4423e895ac0450843dbd5ad9047d13015a844cf42263f015885363f0107d91c35924542f779284bd95e6f210d6b78589acfa0c93e9acae12c57037c0aaa6b43c8e9eaf09fcb6224de2a2c43f848cf55e4727a5895c4b5771895e879192d12db48879fc063e25a5e56d95c4496c549e9014f495c546a513772b8405136927a959454a52d44cfc26e831543c7eb24ac958af2c4f79bc549694588c8e9eb9)))
(br 145
(k 8 14 0x5253d27b3f03f578c1c767f4f27eb184f56363092a273b4b98c7c6492d5c847cf62b91fb4b24a50af1ff06a7a1a8fae68a07d5897ec9141c297ed98e844c7d4b0fe20a57b7d3e637707da781e53f448cb4f0b91f69f83358a0d2c5267eb1c763e131a7a245c9fc3251da481134935b24d9a7e0c27eb95193182c7eee09fa3e879e89f51852cfb110a8c453e64cb69eb905aae421e7ed99ec772e97047d0f6f6c91f2df2b0fa1fede27ac12c63e9198823f313eac45287f47d0ed98eb1c60ac64959225f060869f0f657b785fa82d9058c573e1fc6b6cc457236407d8a9fd6215d7eb907b6483e97ec9359778f847ac52111e325078bb7abe8a2c615515d3f9fb7d3c92a0a90a242c657578573f883b7afe6337)
(br 169
(k 8 16 0x177848259e42c6ee476cec78d8b1064c961a2c6224544e99258c9458d6311dfa6c58d2d888bf8aae49682ab4bbb89f4d9e505949311125887d56c162b099b9fc3995e2c6254e7093784d9af67e124c40793fdf47522c2428e831dab84dcc51db39bc399361bc4745e5b4a83c82f1124b84d048e844ae6032d518293314db260b774b865ce76317c1cc75cf92526d8b1fe9c1012f93767988ad506138f63c7c20a894f441513778f820b9f3ec24a1880a3b978fa958e0b15063b1fab9310b1cfefc3260a7321a88884ca531dfae4889155c89eca613970b1c25062e4af64c7e6e5722214f88cc54a45572262c9039a5eeeb98e8b90b0ae62a06d50a943da4623319b84c5931d2941cd2e07e4c6ef1d3fae636f7)
(br 175
(k 8 13 0xb9182af090ab48ecace62129537b1c2554a236849e48485acfe3a9539a5c4fcc157839c24476385f6f28a25295b1c95d5c57860db51e41850afc5fddce737848b112553d0e4bd2c2552f2b14557895c45722eea5236c10f24a8954f4669784cdf2e571824b858512a7c6d7225c31e8626b2917f559bb045052e9bcfe1250c0fd124f4e64f52f3f8e9612128e9129e909474aaa4ac5ddc12e3a0671d0b1a28912d63a4b57d9d0f3f19205ec112144b252e46d72554c92c427b294ba7e1337c1892d8c5c9298493d8e888ae5090af62c9625ec71d43cfc3050e297853292544896d2c5cc44c9c769f1bcb9ac2e4c98e85055f119b8a0ae45cc7636f7)
(k 8 16 0x58cc51d08a91d12e626bb3eac17a5726315bbdbc4750e21e9e45521b7b1c47459e82a5ddcd623a2d457a0ecf412534b2528ee0d0e0b9a0c75ef3f163222872c7571978ed3eaa3dcb187bc250f6f03fa1d8e7bd3e832b05c9fc961fd8b5dcbe04e68309a590527a95b165fab95c6a512568b383a92c5facd067f774b8959228e8cfd06125f6384051295d04272b19067a0b15070e58483b3d2d1250657310b1a5a5227b8750e0a11541ea441921584b095e4b13819a0c292ae916c39f2fe1c9cddc202a51739bc3d2c418652255ebbcfc305316389e95d90e15314ff0f2ba0c24aa9090b6dd43670b67ae98b4aeb33fa0c750f1f)))))
(br 124
(br 151
(br 142
(k 8 14 0x91027a153669b2413c4287e9ea5136454aab068607164a14aa9b24894655306a2155b4a144891da7af14a3a8b49b2a53085293d222975150d465f20a14a852869b10a7f649512a32b0856ed0caa60848b74468854da94375223f87f4db24f767048a948d518489b2ad08564af4fe214914d48d578324c29b23582194912a3310096d93fd8eaa82c7c3f83f87f40df535ca91a4542fd4547432a852a44545222468b4369ddc9ab16aa85fa181f47b6494a9b06c9ed36851924cc5ad8d367f218aa8ad14a56c065a9b608489fc48864e1cb63fa6ca1848e1cbe05bcdd0eee8769a9c4f4afa7b8b3ea62f7)
(k 8 12 0xde4dcae5395134d0f1510e164a148953110d1418d6485111acae13321c44445526b7b846c9499c7d0e088a6e2a6ecdc40622f7a2abc9aa222c75118dbc943358a91118d9ac542d4c1929355462b572b9ee4b51125a5ec841a6851435e9fd929ac550e4951503ede42bc7d6a2aab1cb57b373dc30485122958a9ca14a851a6910be10a99c5592889fd7a87ac8d315f37192bd0b1cdd7b110af095d9cdad3438a89a6578dc34cafc19832879fb195e6f15a2ae42bc1379b3f95f631054d6c62d441a96ae571639a8244aadd416a2878f945574bd1b2dd26ae5888bd04dc16ce37505c3a1c1362fa9a9cb98a8ab4dd4d8dd57cde4331))
(br 175
(k 8 14 0x2bcb91694b555a797b5568b250bd122afa7925a2ccc245ba2f5732b06ee5e669b9353943dc9643af44aa5a285ca26e7b92c48a1d7b595cc644a94a2aa9707faacde56396522a49b3dc15b57438d32b4dd4bcac3449ed3c4aa6d2e26cc3aaed3136344fead1225bda2dd43d0c25d4a3dc569ac2a47f14a23b18e5578f74d9f6f217f830d96ed64f7aa86ed66873792c24a8a9e11aa54f6ce294d32228d1ec235821fd8366c7b96d9e5628c9c9b2accf59319242a5a13330a95836728a849224cd825d494a72d315b093f94777a1865e862d69e57d2ca32fe1ac57cb835d0c968d384852b468623a792b1a26f1ad5e2ce6f167a196d369515a2974f1113eaab9718266e5b67958848aac912b64ab459cb61c4232ba9686874b9671f42586f4dcfdef1d)
(br 181
(br 123
(k 5 8 0x50c64246331d0bb95f19a29350247166bbbc663b3323253e3b2b)
(k 8 15 0x23a22ab923a918f92cbb888a42dd2ef1d4888eab45557725af5734f20a4fc54c7dbaaf2ce474358dd2fc640a38edfcbf9ac6e4747922a8ea8cbf43bb81931d4a909286a58295c489bc20b0909552895415931d2be5c0d695ac82ba950982ddc6492b17343529b30b228e3b4337854c2428654a961214b058e95f2e08e9bb5917a8c8e87f50e1305bb97c3043923aa5cb8d13754b59cde23a95416eeaf8f8529058a8954fc7419c8895c1b25784d652b2b096a6a25657d72bc7c25656121a0caf1f6704aa0b438e85f11daca0a6b0af8299e3f77a7a5c5281f4c62fdde3a27e5de8634d2b13ebbd0cfb1d22a17f2b11abbd0e3aa5a7a9c23290a5dba20a1ba5460aa9155a8ac7352bc7d4a324ad0be4a91f35c5458e3e47d215e8326b31f2ab2b8a95d7215237498c14ff1f03fb74294c9322bb92dbaa98f95e1357))
(br 143
(k 8 13 0x11a23a64ab5376d1778ed4442593570a5326a223b750512e63b511383fac666e8709ab9312bd092b29991d9a9bb690856c93150e13052122138d6488315bc524ac9b8d044d7560c1a0a629b22b4318335bdd56ee870332f808d2da955a425939b20b634382950e63d52474b1d35754ddb44d8af048a563a9b3783fcc4cdc750f51b391d01c60aa58e89ad8c829465f6495c58e9e50e1226b2550e3a87cb8952128ea8c84a3a59c50e4b5964da437498db535d5959bdd542e6e20ceb96493faad046883fc255a263096494328685287558ec16ee971354b56a2a3635e8649221fc976326aaf2429697792896b260a9b98864eac3f8dd06d64c1553632bcd380c9829fc67bd882e26c6ad37a6e1337)
(br 155
(k 7 11 0x2fcf78aa425dd5f4f266968bd1b296b749ab96220b537a6caf20a15ac94e56b812cb5590cc42b60a1a27f19ec62b427d8e9e2b469d8c569253e8e598e9c7e14b2d17225d4a6d09552a0a729f490892d8c64e9e6b4f2bcae15a528649fcfb3526aaf2428a897528529b32520b1516321569216ea6cde064cd60b1534229436906ad9a8dd54c96ef09)
(k 8 14 0x47557222908f7082a1eee9bbd9054b44164a7bd566b4f1994570e23c8d0c7090e24776ea553905145db8a2edd4f25067b3c871e2136f474929594166b15bb9051abc3c846485cb24db1517b30f5517b19882dec779764c74338461925ca5c22aa54b95c8a9cb848389a6c98e99c661012ef558aae424387c589ca2b87bdc74b7b70badbe4a4163a4851d2f2374bdac9254754a484d90f890ae448c74cf87d584b62a414aaae642242852463b87c592d0e2df25273151211b494e7d0f9b06eaef099c84254634d0f2564e2eaf4306d29c9a89529d36ad3764a29caf12e7bae49ec262a1432fddc68a7aa1a544b44b5365f89f4e06496c674dac4bfbba9c98bde3b3f))))))
(k 8 13 0x4fd1a7d27ea1017a869e2a4cb2f1633d846a8566143412da15d428d60c659a2a5390b994cac889294d444c46bf2504bcfd6630445111a0e5ca2a9f2b2229483790e47c5cfed653d2b172bcd068f198e80fb2b2fd530d1455c85fcd70d98c642bc449231998c444d551a79515f94f0fa98a1c51e63351ba1f52f98aa65659c2521dbe84c7177758cafb3aa61a08f3f1515df1621d8b9f9ac4cd3fbec349fa1b5f0d6585519882beff7d86d1e331d6491d4dc4d8a98ecc447662c92a228433b05362fca4abc3da6c26d534bcfe4c666cd14117ea3cc426cb2c199a5f1d54c3423ac16691d1414c9425fd82cdbb85ae1a0869b2bd1e1cc98a6c1ac869ed52afbf97da7ccc0db633da82047e6cf731336256ca5728a5866341579635fc5795ccea344c931888990f2a1b0d059b37a3c660ae5))))
(br 79
(br 145
(br 118
(br 163
(br 67
(k 7 10 0x96cc498931d5f1c1062b3185099cd763094a859a11d33d8498d15621ac19ec25169f8d07d318a7730a689578318a67d4b4895c95c52d4d4f466e962aaaf82d86620a586d16e65143574b486c331959a30af2e6f25356198f2c4e8d95ceae9f6f)
(k 8 13 0x2259a9919b0521a989313567d3376f9b8dc584daa589ed2cce05c9ad1e67197b48a565e8a57ad8162675c898a3d9b614f66e098b34d75b1724be6266cdc9614b314741fe8ab91bd8c5c841a94b90676f14a5ccb4335625c9f4ae2c4910d328662142b1a2a9411331589826cb34334b2336c258ae4cf4f326cd8651f77628a653376f0b12e4867d3d8dbade2f3188d0dac910564982830b7d84adc686d519612638d9b83261addd16e66327a0cac9c28327078d27a7d9b9ac8e4f4514ca1965a0da65192533e8ccb9b36a5895c28b952e5a5cc64e34325634516264c84fa630f2c695b52e5a2c444a84c93e9acae5844c5634f29e2e4c9a2829a34a795ac99995464832a86c252450b269e484485934556e3482931668b93a89bc14336632950a24ceaf))
(br 155
(k 8 13 0x242c92e4242c95792f2c57345090a44a7ac66bd58c5d3e67310b96cb3466972334961928306da29452198d5e2e4416aaaf3b8cd223630b1669724b121514ca4a8a10c9a299516304eeaf2b8c915cb90c957d1490cc494a56cd1b9630b93a9214cd063044331abc2845c98c329721822d418c12bcf79f178c12e4a7b343d906af218dc1f6f1052c4b93368a2e4b796f1af528998830f61ad9052c233b7cc4c1ab62e2892e4c9b7d155e2c50520b31105989b2cdb18334b9cb8cc364b94cf2f830b16695e5c9ac1b25c9af2e484909af07c71050f263c595b086e5a579319921c1dbe9e672a290ac65f5655bc6c97266d7c528cd1bddc6c99a163115cd8c82a728896f56e42afa28546ee4b0c9b7abcb18bd24a66ac4963355e5357754ca2d8f0a89988d90d5d56ee58c44675755799b21121b8971d6890dc54aaacc69e7d)
(k 8 11 0x284d909e92d7a62c57438274fa96a1e5e0ce28b4b3ec444eaa72da7ae44389ed8c87af8ad2e69f1d096af8508af2e65a2e4875b04d2f5726ba791d0b98ed7c5c85cabcc74f43e1c28e8a2e65e364b9a7841592adabc2f69eb9968af28d054748ea632f1b220b5b9886b25e15d5ba29942e57a5388d3cfa244a50c9b7ae44c9628292c091c2ca55ba28989f428d32327072da784157188d3c34e0b31b7abcee445314b446ca67d26213ab99688d94cfb4f0324a74f5cdbc5c97a2e444d7c2bcb9aad3cfa2f44a59ac1097196aa44ae65a6b192589724c498e346086d57c96de131b4b0465e5e1ad12b9968a5b24a48d398ac425ca614d12b93e95d0f77)))
(k 0 0 0x0))
(br 151
(br 118
(br 163
(k 7 10 0x13114a66924669940b6a1888a18aae42e62233450ae62a22a59b4e3a4733619a52a0ed62621f66f7b23b4325937063529723705ccdd323360a4bb1890817279509f52d8acde9e570b628531698828c9aca5a5b262d33d94b29298b4cae87)
(br 153
(k 4 5 0x2e496c744752e475054da9f57)
(k 8 12 0x2d6970b94b84bae66e4b029ae52e17a5ca5f0e871638496317a94ae52e0fb4f2cb8b17aaad8e6221d371623b84b1ee6f3116b848c916b3ec255a129296873d94c9492d7297bb9fc32972424b98a8b920b153b869c550e08764ab429826f293e92497090375e825dde525ac4b14d0eb94b82e42e5936b25a5c25a975ca1cd64dcb30b9c28b94482f4fb0917aa50d65eae69e03edae12bd19296ae50e97025d7311a5884cdc33509a5a1f3620a970fb372588eb241830d43b4ed7772be5c26d92414c9bb80f282ab4fb0912946e12a2a952e13652c2484b3452cb466890ab4b1849f66e21c45572143152ce1337172970c927aa5a0b0915129ae52e242cd09764a56b1c266e7d08aaee9716184cdd732d3f8203774bc6d1512da0d3c202975c8b964c741dc6092d4a5729725860b249743c24d783)))
(br 124
(k 8 13 0x3748290554b244469e34c6e1c4a7b4d0ebd12b0b131cde422e62427d2bcdc1b496bba1e9eaf12182885222a92457a1a64d5b3110da5471612c774d8b9cdd5f216ecc428e52c1444498d1d0ed35e8af1622c6872d0ad3f88751b64043a06872d087a1b655a5ea1421d5e26c4383e98d4ed3588528aac707169a1d7a916e9050529f555c1869af4f660eee8710e21d5a0f6875ed1c4584da2ee669a9d931d010f115ed5463d0cda2b4af54888cdca51434de5abd5091d4842ef3750d7b150875ea4592b9)
(br 125
(br 67
(k 7 12 0x80da418ba9c36673f06cda72e3650146c579dd4f10da6e0c6c86cc367f9735e1ca7886a972e2bcb08638dd3d83253973587b0ef0d077b0a9e53cf71d99ddc21b3f3682761aa5222097b3a9a5c4b91f2e15358c15110da545120b94ed552f1da7d1c10464a7e6527aa52257a274892955aa7)
(br 87
(k 7 10 0x112530cc4053a0cd8a6b12d62a3a0ccb99ee1b330609bcd647480c3666066244de6b14386ccf52751113071b358c52bd44c1a6660d33a795118aa892c83041628ee7b153628530823c92e9e5713a23a86cd5111454a6d24b629af2e97162869512a2a30b325ea24b6283aaa29d111609421ecb8aaa97a8b14d737)
(k 8 13 0xa30c53661a3063a412a44b547110194af974b85721b479b90d21b333b8631ed4e13796c449bc6c51e528dc741ed4e2b5b30dd49d407b86e5d2e15c88a1b479b94ea1096b145ee6ebd888a78e8b7a8f378dd445855521aa12d751cb9054344f4aea10972cd8a15e0b519b92c294a9c142f6a9db58a5ec446096628a9daac768e09aac45ef2e60eaac5a8c8401835131ddcaf971774d6f74762c466e06b15388cdd8a6512d15c5388a7414d6b0825c9ed8a3724262a3a36420b160a0d6ad0c135b146c8b362c16a25092d2f4f)))
(k 0 0 0x0))))
(br 163
(br 118
(k 8 11 0x19a566529692d34c23d630598c544348921aaf9896ba7c84648b0a536b54da71d0419ed5e1ee9e484809931dafa9733159515425ee6245469e4ede34cae51766284d30b169a1d360b6871735f1455bd0ed3a7cac2bc4b542b91455892d5094582cc622142b926217298a6542b10c169898a642e53657a632950b3427331588cd2633360c162a15b45163310ae2951556e8a58662af20a19b9d14ac516114b498299cca2642855e4b15e632bd3e4337)
(br 124
(k 8 13 0x11b1424166e2442eaa6324b49b831cdcfa20a31cdef22b6ab21a7abc57eea908a7c844dec71916d53cda1ac90d3d532d5eae44f5ba51496ae57a1722150ebd0b1578af5e67add4164215252cb44d5b2dd88cc41a6875e8c9286dd16221d7ad30872229c9f56210eb15e94f0b1a7a94518d311cc63da1d92306406bea511abd5ccb4da10210e8190ab421d4a60d2b10f2156b2450ca2b4cfa1ec648f64728ad343af50a4c411d92131439c47d10e9569af421d5e0952990f5148495d157a272a528650e736523295af34558b75220871433e90e4da2c916eac42c53643858a6c876eab5b31d)
(br 125
(br 142
(k 7 10 0xa8aa4c109ca76fa2a6b1c69b49112d25351a6843d452d98a8c13dbdd0dae182d7bf8c14042f6d2b14793d21c5496635d8ab194c6c60d53bb84bda4214c1c1961a9ddc6e54437c08a341497182304970fe0c21d2f53aa8b0887a9ddc274c1c1b5e5333)
(k 8 12 0xc530653da6a093d03359d05b25844b69f4915b9b8a095e9e23d0e5a4270975b6bcf56226ad90b34e896ce58229f39529958b0527a28ac5166d99a8a8d2c4f60253d044f4ad538a4a958b059693735c306c73d2eeb0852d8e7a7916b4b94aa304e9b2ad4b94a8794c3452e7a12b3510f4b1173d4e84ed15335385997a2f4836119411763608b1a757b3d86860cf42b93d6ba54294916b8d72765aa3628628d753cb498ccc0608cd4a6562c6e0b11036a1c4ea8c36ac66a4a4a78cea189da2cd452d3a2c66a514d095c44a0d3394cb57a4b53d14b35e7a35d4658ca458cd79f8d74f49528d2e53d673562865d6b0f237b186b5047522dae09d3655a5143d2c969aea2853b652d59541b1cf55986827460a3ec3391661628f606731b1774ecce0b19))
(k 0 0 0x0))))
(br 175
(br 118
(k 8 13 0xcd9494592ab64b17260844abc2c4964369c6c48656097838d8284c960c6cd625a34f075b0964a51badd0eee8729e53e424395b25a92e0eee56c5c8b953eb797959454748ed3c90843642c98eabe669724a494304ef29c5a5699d5c3364a959090ce4cd53364b12ba9466972598c190d3352835c24b94b83e9e2e3210a54d53d4bae4588358aea1449050b12b8c279528509e433243830ad284ba2b4b93cd6c246525c9ad2f090ee6155b4491b14a77bbac6cd258a519ac1266173330b9448b9528636090f06674d86d514446b2246132913382a23250aac27061dc3bd6c5e2126d56cae2138335c6c64a9e234c92de99dc70a2834f0b7d0c31a5383c6ae309b484a58a6b03384e6c4a59383adc855f37)
(br 124
(k 7 11 0x4966f11137649255ec6c0db2d24622a2abc568509934509e92e32a911163911a780966bb1a9ec754cb57ab91724b47d64858c955a46d250ad9b80fa4b18e86b192b260a0a569cac2455256c95bb09085259723755e25a3dcad4329e99a87774385ad92325b2ad12d52ae52e2026c848c66a253e5b330bd6ed0d8f1d)
(k 8 12 0x8d8a1a8e520f71920a94c7666237354144755ba195c448898da7e6b056b66369483dc64a6a531d99ddd0e4a4c9a9494a0a8eb0482854caec594dbc449050a9a2caec590d6c4d4d63150d21286d6c18a89b5817b14f66b94cfc9092112125aa711628a512194952c18688913a54a86c18eccdae1399eb149e8578c10d67b6bac73d62c249e8a535d470d025c15b24445645998221c094b0562c6c2b5b23157f10962962d7c98d9056b5db37d04f2b93da7869a9482b05af93248a7b144f6b68915e18b35a7accc1a8c866efb)))
(br 118
(k 8 12 0x2c4fed306bd7b82a0c2c45725b4edf4309561eb6476669709726e6757082e7d2d88889136412be5212d5cdd448abe2a2725a65b112ee2bf2621359414b4b373f290b9849628284dd559b150d888a2a6d096c45153692c4559a25d725b115369595c8c12c71566882ad32d12e19a4bbb95f2984e5cae098c5562cd25a4c50d8a82246f779489708982c555a16398c55630912e86a22096b109950b362ab93f85c56dc59715b6f7311370d0fa41662a7c566737)
(k 8 12 0x9ea3a11793b7882924315aebbc445c83aafacbb5c9a2c29ab5eab1d9984465a31b3d82b5c10990b1622272c509ca95092c5af3d82d6e3635d5b08262a9c35eb71b2b69683bd653d1ae9993353a1e530d2969e89d266a75e89989d53af50e35c99a1b314ac467e27a9aac48293d94c344ce5a9e93d8692a0bbdc6672d82c444f5626c862d3f264f496a1a4a511aaa6a82ea44f5ae5fe9f932482f4aec1a2441512af04b18d5a4467ad7a8c866efb))))))
(br 145
(br 118
(br 67
(br 142
(k 8 12 0x2551ab509d64ab4978a8a7f6353e6a53ca79aec258e3eb91832a3c7978c1b4e7f262cbc7ec63649c93d88ae44f525234fab124333af85fae45cd544f5b27d063b5911366aa262c198f4e1f555cb9fc90a6333a7b1cafa9e06548a6496ad457d1eb1cb9634fc9e8b1cbd7c12eb9bcd3f0613997a7f4906cb34326c2b1a4d8e3f87172111a4a9488d56be173551f483a78c917eb52aa9fae426a7eb118ba484eafdb22c56388e0c5f84aa5cb1a74a4a65725252558e5cd6555732aa5ce922a349cbdac0d7061345697355d5897afd2ddbd3cfe28aa4d8ca0a733f8fddc9688d2d5b22622bf62510eb2d183a0897964c788a35724c4988a2b513d5251e8fa356248458562568955ca2d9347)
(br 152
(k 8 11 0xb558d8c16ab1b1e3da715169ec68fcbc95891db92bada674f083b1852d06aa29436932b520e576f28212cc9116a7caede06364ab74f3592b25614b50abec24114b92a5a898fe1c325125f84ba79852e45851baad3cd6ad8911227f17e4186993a50abd9257b78412b6b1a263f770b5488c1418486c3b318f4f95888a5ebd2d4b138eb1a5631e9ea5162a78c6946a1b0abc822442e45ab1e9ea50c1254ae2c53a5cabca62c44a6c253ede14caeaf31c5784b4aedead86b20b1fb1a3d1347)
(k 8 14 0x12a6b2849294288a751b17e2ab416c864d065a2743512f25ddc2846bb18bb9aeaa9151c2d5022c85917a5fa86f215c5bc6ac751eab2b88ae45bcb1a5262e92ad9ad1f648b115a86b268e51cb10aea3c4428494c7d5ad95288d4cc2968dc490db2d7c96a234f2c71f27295cbc554634e89d2952e5a8750f7730ea8946b1c2759223f6f489754bcd09294453bb715146d2d9792d2bd7e4baa91f9c85697f0db1ddc8888890488995424e49eca44f61b114690d4a593475cd1499a2a11f6992949495b20bab905ea868e256a11428d5cdb65251e42cd)))
(br 61
(k 8 11 0x15d1f0ee294b9262cd06f370a3c751ac7598b92628ea944ca0a4b4bddc0b950ac4a2972a53380b9cbb0747ad99e6e20c88a358e1116287960a944457a25e774cae52f4f0ba4146485169ec982905589deee27253cadae7a76495c5160a0dd9b779b891193a298c60c7ddda62a79b48eaee3270a29ec93e8b4a43abad85919a829d45160a90b27760ea64d1464cc696571422e4b0a9e9d089a2905a7a85921129ed1450aab4f468a7b042260ab15299e8eaf)
(k 8 15 0x5c8c9868b98f99c4c8b9568b92b97c5c962173bb2b8ce8f53c2c256d244fd1ad5cf63a1633da28d332458cf66223d452c482b263e0919eac443516c9b98cdae6a5a34c90b2172b53aa3cae11ac113ac908d2c67a8f33abc444d90ae4591f315296312b88d3c33a2c5aa3d72324a399c60ebe7716f2b92153e8f3117213a436495f11eddd1d634557cdc364b91729d2a6b1a9e6692f17d632aa98d3d72993f95f28e5f19a23a8d2d5636347897c7c1738f8fa8e5f53d46c716226f5b089b1d1e22243851467d6c81472f88af4b10bfad9378f8c2a7b63a3a966204bab4b36ca64318c74cac45685158a4451cc6888a3d151b31db2a58e851abed92ee06f77aa848b0492b66c7370c72588328c6e304d9b1d1d9a6f)))
(br 67
(k 8 15 0x10a95344448d12ae3468e8b97c7c4287535c35c6742c65b30d06689515dde3e23b352fa48c7c0cf4f99841c142b8fddd3a0f6b1c7d4eaf1724b92944833a0ca11775797704c91e3e8b32882c7d926d09aa44d60cc2788ea39980cc9e35857770da48a2e3e5128a0ea49979454587f4a9354f4bbc7cda974e921028a76831925e22ca225e4724423d5d2f0d6c85b0c61330d2da940c7352545463ac94e8519a42dcccaba8f1d869454ead0a2a852e232157a8cbccd8ec7ca3812f77a2c763e28a848466c6b0d163b1f12e14669199e99c28e6694a132d4e83296c324ca5f2244c65a35e7a411462247bcb947d9ccc9e8a3e163247cf644c754ebd2124852d0db355e89ac659a13a9511f51c2751695318519d51f750ca47cda2ee9d28cd63a1ae8510a66d845de62be8d9144569b6c29d15e51f3228e6db6c6e0ab1)
(br 49
(k 8 11 0xa91525cc7c2b857ab8a288f630a2a34cf4fa3a7447d478e877258244d61531da3af43f90b056bac460e3e10d3cae4be23e671625284b545c1c7ccf4f08faf53a514d954897ae4ae5fa3a2c17237a786cd5c4e98a5dc64ae4af472f886b644de0ab128e8697225a1cd1caec56ba8c2728eb165e20b0d28e24946bd0c94e89e32464c644bd22654584893f64a7546c521a1ec869e4ca21a7906586aa51a4a5121941dd8b0d488deee13a8b564248ae028a458acd4ea34232c5948cd4e93518b19869e4628ae2c48ecf4ca234a8a561a37b189ec344a50d9ee3c436a2566537716143577a8d5c4365209f8758e7a58cb195c2b6ea14705b0ddea3370bd5492251491358ad0bec52c4fe23aad096a34a2c551d1daea7)
(br 61
(br 107
(k 7 11 0x2f52920a5d5355eac46c884ab6a1242b929e9bab6a562a5c2458a2a37727b4f137564776289d3144e88d629b67a94d7f060a2a42144ef850af5962d7eb6af07921b77cb9611a75ecf66e10d090a04cac5c1d6c86b06bbd46aea7)
(br 187
(k 7 11 0x99abc6715b2458a53db29726697a9ca2945b1a660d99a905a2d8d2e14553843592a7aadbe5e2aac53648eccc28b1faa9454ccc58ea5e9e12f6312e314c9538dc66a1a82abe6fb31594dd4e4b50d255054b8364c5aa89d8ea5e9e1dc10648a958a9718a8e84ab044aaa592a71be5c45862b24671336288ecce0a589dd5f5f)
(k 8 13 0xee15e6e41482c7c2747f2bcdd1e3148fa6f3d23e60c152e0ea7f31247e0b371b23166e3f88ea55058f882b142e4af1f20b37c189ecdcd69711dd39572ae7fc786ca54aea71191f27ea721a47d594a9621628f82d5c4a74e2448337cdc6f6308f23a5891d599fcae58c1fd8b551628f9b8418952f497ae63a9d1422a35515197c7572097e5eaa832454ac54bd3c8f864cbc99890e1e5fb35391f326347376f56d332df212444cc90e9cae18b5558cde54c0c547c9783aadbe5fb3133868810949d0d691629334e45152162b24ae2669d33d7e6eaf)))
(k 8 12 0xa3d067abd0a947860eab055782c6b8d160b37097bb860ccf45b1d1f662b4ff1f006b254ca9746c355a2b48126e82a9566d919a908246aa848af8edde5e4bcaf12146acc5992115f0546857994c18cb3d5295e6e091519474f63290a36522b4258beb305f97a3abd2e62b42fd1e5ea528a949b22b4239472b83ede122af122492ae57ac8d70cb4796a361a14a971b34b845a64d9a5cbeb312f3b846d65ae5bd619babd02c51ae51cd78d8475051bd1c94aae47505a3b5d1e4d46ba6b21146578d747c166eb1)))))
(br 151
(br 61
(br 112
(br 142
(k 7 12 0x53cb31665ac2be0c66973869073309ddbb4e5ac3149ddbe0cd6367692eeb4a0e6767579dc33460ece98a755e871a294898aee9d5c810c3b12d3b4f54823f77a2a669d05d40b155e9704a51377a598719a2fe7cc3b2eafa99554cc66c06e62536b33f532ce94aa67f16b80b3f45153225618f8a2e7d7780d5f3610357187b9ad630f532a7735af3e731294346e2af6b39ddc5ea7)
(k 8 13 0x27ac50c94b4b5cf58a1535173633641b0a9ca784d6c32d3ca5e022742766a28b31529d419453a069a53c872bc19489cda9d3ac982c7c16657b1453c4babd8a83aa857d146c98b059c8a2ad215ea7a6b145495e0bd4f0564c8425d3a3254e2c220531a2853d156701668359021b7a2e0d33bbabcc181af06771925757cdc15e6baa8951ae721ae02970e6578a299a650be579df3630e4f73e7309da299b7717a9d8a314315b275262a293d9bce4628faae862983774c53ac982c446c9334a494a7aa7366aa4a4d904eca6ee4a70a21ceea72ee53a521225ceb27762abd922cea71a2871675c8c518a77538a71dd67770b99deee60cb493f25ccece53abe030d))
(br 118
(k 8 12 0xb6b91630514a296571dd7215c18b732ba94b9398cd424a52c447cea2132b245424ad3f64ae50e8b095b2612043a9f2b50c257a212951e42468a84af447d0e4acf798b054a12264af499095c557a4ce7cb08c95e8259dd33771222462a2a2774cd3c65e56032c77064b9689564a1d729712e13d0e4cd474ad01528324ff3714a2e84b3250e975c8999dc8758a6c638f70a3dccaf772f9571376ee8e1129ed1ef608d3fd1cc732e34d7ba395ee7b31474dcc7bdae7773989bd1c2b94782b1e9eb3)
(k 8 12 0x2222a61a262c1262d18f8cd23f1d5e886838c163eaf22a88a56054ded5f058fcc422c94d451204b4b963539f48711232f4b29abec22536915e2bf46c3d2e571d64b94554e51a6bd8884685d4dad4bd8a834cc910f1552869a44c95ea2c64843c554a1924f1756a9b5c8132915e8a908788b4d4a8b29c5a858c85ba485878284e5bb110995a8b16ec86e61bb1116a82c7ec69b9882cf5f46a9441441498b4d0f4758851eaa1be3e8d10ed352a2c3256a069985828711a5ab1d4a1cc2d662771a68758a6c1ce6a26c21d1639d4422d1a9adcc8e29e7d21c10e8dc3d45352da9e3af9)))
(br 67
(br 112
(br 75
(k 7 10 0x23a344921124fda24b998474a525d9c7536a7455eaa08b1ee0d6bbb901052cb602d186ae412e6a4a4d9b58cbcd56b3f825c349ac76660db0125a5aeee2d777b3c344b6025dd3b1da387d1093a9093f909448894ec743f93a4588b2d6a2d9c7536cb63ead01b65b1f568490d67520d3abd)
(k 8 12 0x8dac486967c18fecd8a2c7cbbc6cd1a3ab44e962a308f99b01bbabc26635ab4af868444116c932c354ebd2fcfc3f856c348ed3e8e22e3e23ab123e47e8ead08ed3e8ea323eaf0d9568ba8cd2763aada3a9ca234468c744754653af4bf311720b5d3e8f1d5682b4c71f1931d2221541cd7a9d8ed1d4e0d9ad3678f92d3f11d337060e6a703741c7ed77757a240be9d868b119b014450d4590d53c5565243602a3e5c8097a5f2b97713aa3e0c9faeeaf998cd41433f536882094d5b9b05146dc2ecece0cd6b09d19a0eeeaf8f8246530d2021cd1222c7356c7c1cd5a5160a32622132ad86d1d4ea5))
(br 118
(br 49
(k 7 13 0x2e44255b051ee51d3626c249bc336388fa6ece08f4747d9ab534c12ece4e94f2c7a71314e82f4d3d5cc4c58b9b1c5533673fafc98a3a15a6f11d4c82ccc53abf08eda5120d95fd8e2a0a8ead7f6b17f6398d9cfe098b0acda5f1c18ecd5aa0b878f9efaf1723060a698c5a8d6a0b94e89d172aa91d1da64ff675f97c2fc5fae516172164834eafece1a763a39ef3f)
(br 181
(k 8 12 0x414b65543ee7d2f1f09651447cdb31d986ba7d9c34c963582b496978fddc649295c8a2f7050e6cb620c22a2daaad505518b908eb257289028b263aad4b9113071d11d4b955989fc173672d88ed9d07335fe2c9486b12ea35e825a5ccd0973dd5b09829313044493356a5d9225c2852e4258225c9797105283abb3811eaeee7f1728e91d27e5bb3ccd7e3b0a10c95c8ccd30fe142284b6c12972ebfbb864ae40bf50b26128e91d325739717a5a9722e4a14486b139888d38ee5d7f774b95c25cd6304b6474cd418cd15b098282f53a6b2663320d7ec7)
(br 193
(k 8 12 0x17f15095c557e0fe372ee9fd8d2e25af752d1426c47509015a9a64ad7ecd0ad648a125d5f2941e1ad63092021010a6a54bae65a1627f0b14e9ad7e2c5a62fc17253aa8399fc6e252aaae6d2970b52c4d73f64c745c96a1b4c125d922850d46da613f668978ead41b4c1458b94bb26022f44063ab528e51832c74e51018ea7ec94bae65a05f4d897299fc8489d202978e9ad7e1b177d7af61171fcd85c942f7958568975ca2e3613347d4a5313a6b6395511d35d7d9b4ac6688a94b778ed1ce63317e1fd2e504bf8a83fafc4b480c6d1a971ee8fa968a2d4d32fcaf9a65fd1480d8d9a47c3263e358cc648a09fd7e69ac612094d16ce9712f3f34c27b694a52e52856b24bf9fd7c12eb4a7f015a87f5fd540d6b5808bf05a9af0e5863e975ccb63a4b)
(br 37
(k 8 13 0x1672625ce1c47cf7b1b164c5411eeb3d16f7af08feaec650f1607fb3d054f3dc69d1c51d4582c7ef7771b258e6257c52d8e122ef5565499e9cca9412974f63141bda67671ee99d7d72970f29f88dd3c794ff4e58e9a28a86d8d43699875dcc5af6565012fec7a7a097716a2fc8fa5d7252d8e5a2c50d058e04a5b1b1cbdb2e2696352d160a25c9f9ac495428698f3321af7aff2c0a1c775763236aa88aae4ad948bf23a971728dcc7565251bcbd9cfe082d2464d06f7670b996a0b638f8c11634bae5ee5ec1da6cbbb1e8f9b)
(k 8 12 0x131454c11423594b4ae3e7bc2417f159991f3de564552917e8eb928e5193323e7bcad47398bdca44d0ca9d0b52fd2e5741a9484aee1155c96cbbb1c476ee57a3898ae5ee2c256ddd4712e4242ab6195cc70f4b14d8dd9e3e109a5ddc5e4f294967143774b8b1a376798884a5c8dd9f2e7f0a68b998e1e960f226eab8705ca5eab77b1955534a6d8ecf1f0ad2965f1928b28d72f70a12d62a305211415cc559a28c9b98864ae4aaa7eb58ed1c379b)))))
(br 124
(br 142
(br 187
(k 8 13 0x58c649ba92933a1d7c2c68e648429f42a9a74352c1429dba08ba1df5355f850d4e5b698dd588d31226e9a7591ba69d1d7a4c4aa97992a624c6ce0bf3fd463f6328a416a2379a615ad914b455fd0c963240aaa3a19c4376aa92a3e2a25517ec1a1a3428aa7a1b4c679b0e252d5f4687f26cb61fc6c9828fa029b052d7d364b0cd921fc6487352a3411aad6c983355f9a783296366861b2ad2bc46d5a11a9157a94bd2c5ba0ad4588b4cb64568c75a54ac15f9a663)
(br 215
(k 7 11 0x414dd1825c8bea6a5556afca98dd518a728e22bd15a1029ab04bd5f9a618c8182896a8c916eac41736d8f8c1a18c3a8c46b1e0a24450d7a59d62a30246a2ad2ab1dba0b9969b4404dac111a915f837522bf262a1a9da6a530e58cf728650f562f35150ec767cd85554ac14952b47f062a2a1e1ca7d9ea6c9)
(br 47
(k 7 10 0x29c459730a7459479ba3845a3426a6f0ead1356ca0a6ea6404d46d1d5a55454f175150d46047c397f5128e54d934353af4699357b96323e98d2c9aa8773a3863064b063e9b091318d928d37511ba5ea0b43060d54a79f6d22fd8317ebd48b4f0ea5)
(k 8 13 0x22cd315b050b6dd0bf4155a6eac46e853acea356b24a388f9c6a228c238a72da368628e9969af46988d34cb64ac6ed0c11e868d518539cc469a6a5578cca18d30a19b469a470ebfb18122bf528772fd93873debe08aa8d92ad24248b744ad1aa1936a5b392c18355528a54d63e5545895e96b442d88daf936a56e95530f514d4a59fc2b5b2295829b14fc3acf5f648a54d42442446db392d5e61d168d0c75694e7f5f8a3d55a7832aa6c9a63460a6e9471295fa0aad3756223ec5ab456b44287213655b556488fa861b972712865c9432cf5faaa34414c9458da9b02470e4ba7b4d4b5326a69856d1e0a2b5ba20aad091e1b756229c53c44a7d1d7a2e43651b0508fa354348b742bcc136afc55448ae731a7b4d4a63))))
(k 8 13 0x609ca0c299aefa78aa94193438aa4a1a6afe6c63138a32faf45e86d528e52f4294bdd7cb5420fe5b54c4b51542a6d920c98aa6da63041b65aad06d96af45e95a445320dac73054b155f8dd15f34c96242bf1bad331a649a81646d25d7c3692263469a6a50dd88a2a8f9625a412c8f98d1a69a453352ddd5f4f08da42dd588e50d348888b4d325188a89d42bd5c872869d564b1105fd45ba13948b74e595c6c2f592828d7d9c64ddda71552d1426b1b6e81356cddcf268b756237436441c8536ad648d93944d448b4cca92ca89a69a98dbb1b10526ea29ac7c6cc954a375051771bd327f24343122132915fb4d7b31))
(k 6 11 0x23e9a868c7d1a1831d1428ec457a23b2b0a2abe0a20498ca4226d2a5ae63b1f06ec763e4c657350b58e88ea5d5f5c9fc07d4b6931f2db0d8ea3592e5))))
(br 112
(k 8 12 0xf2089c190d52772664763e474316cead23f05208c53ca5c868b32f64b6d697a39330d992e666ce3e97080c7462dbc4bc7e8a474d94061b57c597c5145f146598a32cf6647a38a3ace6e2b4410abb1566790c2ca63e4351f0a1da58a8fe7e8f6b4b9cc8f8a3a38a30a380accee28eb317a0a594b14078311d23b298fa8f6b4b80cb0d62ace23b298fa5ce64dc84a3b29011d51b157a1bc1821abd62acf4723b1fb5a5c6f7708eca63e10da1911b5dbc23b01a296155488d26df8310d99a0c4a5012b911436df9b3b88e880d16de25862a028118a65dbe0c2058a448966b18a2c42250222767694fc9733048652a290c6bc185ed8b1fcd869ed210186da7673320a514a2ded8b1f25a5ece064e0e0b1f2c412ede0977b8f8432229c84356acc219479b2dea689714a6d2cf0a4bc1b166eaf)
(br 100
(k 8 15 0x4d9a6afa0a34d7af90346d26e9c50d445eeaf0c52f4f72c4a9458f73e546394ed4b838eee0ae5f1c77738886bdd5262a8c0f72bd4cbe3dce68b1ee97528c3a6e15329cd90524494c56a6f75785ab8c58dc6286b1b8c6e4b85ab8cee4b03655a5ab8c718de6e16ae33b92f534dcc45285f0bea32bc1cd4638d365791e8e066e869b71d9c1374d1370571ddcee2946289895d4aa30778694d2a329958a4c34a8ca63eaf7b85842fdce1a1dc9897e564342bec2818fbdc4c89556bbd2f1d012e627f0ae3ba2c608ee9b0809fc3ec7d5a97769ef09)
(br 94
(k 8 12 0x4dc335090cc639b8a963a0c425da970e3aa95566a1238cbf59e3a2d6c79883b52f2938e3e9ba8c1da7cb1cfe26ecd5ad66458a54740fe531ac06b583f94ea7094b9370639b8914258e832d6971bd8c47471b3414753528a36695e8e47450b344463aa37b83b68aa5029c7d530ca40e0ddb091297bc752e5f0a3bb4e5889f23e4768d37ca4662444f96683f96651963050cacadd98ccb9856cdf364dc968bf16284adb1d4d2eed8482454609146a8ed631be63a73)
(br 118
(k 8 14 0x16b0136451860c0460d1c94c1542cd0b51dd362b4b58e89b2fca311d6cad59a25c80afca30c0a52978facc4b8978f9eead84a6431d4622ec6424b328c961dd36b11ee2e656d1cf7bb8ab8f7bb97c51916212ad4b9cf6615c59b1c2b92f1f3dc1ccae256c52b52e25e660e657146c7a39efb3129a3a02406da4dcc7b18b1a5cf7848974ccf7137bdd1e8a105519374798f2c962d5473dcc633e31d1f3df16a32028e8ad8f9ee97131182978fa6ea62fd0158c2c642246226c8c725e034517e1124cc065a69c743152e0a9a6e7362a5e3e7bc2706a5)
(k 8 13 0x21b6d5781c55ed1a2a3a18271182632aea998bdcb10dd689051518f89b26eaf8db766218ead0774dad4546ce1a647a391f7babe3a068cde365ae42dd069922dd578b50368dcd19b8913bb75373108d578dd4d84dd2d0507d4d95eddbb80fab5122dd57869b452930e632cf3f4d91e8e4158f1d588b389baa9679582bf364b0b9ad5361dd5e639bc6c72c4434c1dd36b568c544d4d388818c9acdd5e1dd36dd8d882b743dcc73516a9b8fcc4829052f846d8ca31ba122dd46abc4c56a9b28628eaa2bd7e82865245bb773b91f4f5317b81f4e68d63c754af9)))))))
(br 112
(k 8 13 0x4ad442966568924339b41b4c95191fa5cc49984b90a4ce969d6884fe969d8cc34b4a368c86d5844c6c31f14b1b8289d13a27236276626d047d4d1b66a263ab126222420d3a6d8c89d09d989b431aee898e8b1475411538fd5c829058d9455863a21aa2c75a298851683192aea9a830d9f9b40dab1366360b196c063ea545886a3a9d0d98696c8c8912763a8912d86a954e1454e89d458db1f4644293b051221b65a141c6cb5450d124e64694e9b30d11228b81346024050a3447f225225448b0759c882d5ea3310b59cc7612b33124a7774ec752ead16d147312a6974b652194a553896a14cd1469fa748d9354e9b42ba825de5ab592d5167a9728a51652898c84eccc630972267e4cc2249d96ca6ee8d13f15ca2a672d4e9754cd4f538889d2626d00da6547d353a89094d444a929a6d146d0a64ce96494ea5e3abd)
(br 118
(k 8 13 0x5549cc7d1123e95a5aa112b888444da752462a141c3a966d132918fad4c3a9686b244e8add7c0cee7155cd3c4f5015891f649112665656b1557cadd2d722e4d92666f1b28327a94a435f12956c94da4c7d363f4b34d4b4528282a5a27e96c070e4045368b29a58b91732916ad98a89b2250120b6118f4f23f4590b3423d125edc795936162c92d4de4a4416c321105209370d25220a612c769b0c7d060bd41d04163a72f682b51598fa42c922a2c7618fc170e2572112d95c445a8b14c95e2bcae63c7e962d4b128b2116bd1ab695c45a731066c05724c53f13f2393f37e0c4367f5f0a55c89d6c9154fd3355063a64898084704b4c96d732d5a85a95f6715e5c8af0b6b9cdcc4568b9d9cad2255f3f64880ad446ac2a2ac5a71d)
(br 124
(br 142
(k 8 14 0x15b05032b655add0854a58250c145a2d98294365c4a87525516345465844d6c250d5b8165e426d0d1ba87545b649c8d3b2a8a916eac4304a8a86b9388164f60f65930ae4c14d8186aac123e162631650a2d2b136ae51a3660a0a1d452250db2ad122b109795a6a2451aaf6e85d73664cc72b04a4b753609234369a941be6218c6fa18a7cac28c961bea64f4cdd4cc7436e93d24215a8b2aaa395b7453eaa8f863db555a1cb51a23448ac4237062879b25a8c42982a78c8b129ea5057318f68f69af4545552566c83d966670152860a9c2fa8d7a3948089a404c20c250e6218e032d429caa55c8688d9484c65189548b74bbb0650ea64ac8d88bc9e9cc60b72b47cf6a55893509728e6b2d08dd46d22c44d90a1454cda29d8354d160e4a991a8b31b6447d3612b5898d1a2c4a7a9b055ac9)
(k 7 11 0x10b2d232e511f6e846ebe46da6dd5886ec6c6e92f1f529212bf1b06d16cd331e5abd395734f1618c9199585894aaf2e41a646abdbb01173198dd14958ad082d0d62dd105a18b1285a6bd90814e6d58b7451522bd8c882a6c5ec6490cd63f31))
(k 6 11 0x21a1426b8a117350b5e220af5928c2e7454a5337905f2e5322053ad78ec657a23b6b098c76579b1198edcc476e64c45ed7398b3f1d9597c2d69795d3d92e5))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x200008002000000000000000000000000, 0xa88c02820a0000000000000000000000000) :=
  (br 119
(br 91
(br 95
(br 69
(k 7 11 0x9d2494620e2c58d242b73709251cacab89ba29465115b9b90d73150e5989155043a93626a3f0c53b315c88aa5484a629d589b44fe8a3690d27552b30e60862e68a9d082ca4d5c855a5caa42c4ee93248b113ac93692b0c64708e1d9dd4689)
(k 8 12 0x159355151e64c62b3f0754a92737054c3706ad946094e0d5b219dd1a28c1d4ee9521cb74b192438ade6c874a9291cc5f1626d2cd2615b3ba2490a1c2149d58892a229d50885242b544a4c773b15b44857234960739fccd0e07d5cdbc4a9133351cac9f898a5f674ff1625acbccc484eb4b4ec8693b6a93b5ccbc429aa224a35c888e2e1b3f3b85f4542e76f9985493a3b9784c62b5b0a299e238b9f90c5c880cc5155096d0e2623549db3cec8aa1a2989d1dcbc2756264cfd270b0a15a864b3458886a260274ad4ca16aa111d42b25aa11d3952d989d44ccc6895c8a50b3c2e622248ea72b108798a2ab9031a2662c909ccc0c68980ad4284be31a8c10f315c89ba0b31589b53a9b))
(br 100
(br 96
(k 7 11 0xea2427b4689d4392547cca42c4f92c7b448236427b958adcec56d2ba592c1d6423550d279212e90e7b0ea3a482a14ae5b3ba8490a1a2846393b311aa4e88963c9498c34cb86312a4249444d644293b316387e9625286934612d844c343c89123e7944b544356a99a74de4945569a828c794c7d0d0214f2c744c866e9b)
(br 68
(k 8 13 0xee99ced3f10d4da578326626d272f0f628f1f21a63c86b64a5219583710da08851858fa4a7998b1c19c989e58f214d831a2c2b89d15e911789d2f9ec2665363e3f3184c51f639e49d2fa6c4f9421235986972245aa639dc174b25e4852d95847cda8b4ac9590b21c7b0da48a2e3f5b0a0a72914bd163cd0585da6e64ac9dda44ee435baf91c2539590a1a0b54de2c96cacaba8f4b8f8bfaa6c3ac74b12b4ecb6620f30b22c3b27627e165309f8589145dcc8690b6aa6ed24b48f90d9092d26e0425ad58fa427913b9094b8fca6b60a1488ec285aa779f9bc4d939488a2a4474ca61a1e5311624fd220f26397c1e56a489bd378b2663d9292529145d6c244ee252913d83ba451605f15e2d33263494dd2e3e4ed6918a988e6021d9e7698a6d8e7903e98f3b2eb59adca64337)
(br 61
(k 7 11 0x584a60ef5923f09b992195a549da8e52d6bb985153b1f95a84ba89d23e1f99899a74de13b3331e6e9b27652ee62971f95cfcb58f79d8509bc48943371d8b91222ef614ea54a61bd4b9594913a2743f3313a6f13aa495399cdd373126e9894b438a6ac32d21b391053dd4bb0cc45890f458f83babc2d6c758a5426eaf0af209dd2b94a841e5aa2673763a6e435b)
(k 8 14 0x24c90a54328853ba56a1142284ca958b111d9cae42e51623b0d2da54399092132986a84ee24c8705b439266502196d0e105cd96d26ad0962966d858a121a952d9dc4a90f2b2fcfc9288b8f89310a5aa544a50a48a849b857b1445a542da8697973b826eaf3ba44b910a10a7748a84122436ba772d9a11238b45a56c209d969bc4bcef4b9585a922c72744899a5a9374e8930df1f15e2c1e56a2d53b49125172a9e96969b921a8a5b334d8a5a2c4591c5c9422e4a1c58ec4a94c55cde9b9379791fa589328476254a661d372b629d2f2e77045d2c5e1bc8fd2cee2526512a2f12d8fa4277ad858a444eae448a84762965ca443b87785a54a76107685863a54de1de972b3689d09321d3a1747342a842d92616a5b3ba54254f21950a316a4d2c4a8b53c90b5310eb94ea6cbf31))))
(br 130
(br 155
(k 8 13 0x22231e13830ca235115996f0ad84c7ee615a224ad24d14799b4929265163e91c186725f1f4cc4a582888c784e0d378b057b78532cf0624b6f2524a52383aaa722c631e13834cd377b159af921122aaa727723e94e5474a524e6428d2620f26096c62a2d22798489594696c8b4fc46ee445214a42b26762929aa9ec94a222b37190a2f075b098d8e5e2727b22c2d8a6b99dc45892a44ad3b8a630a5759dbc9083d898ce4b79713990dce235bbb8c59552b6b6770599264284a7c2b4aca2446c34922b48d4e8e932a2c1258a21291aa9ec266912b6e2b182229d48b06aa9bc1d2c42422516a588892849dee2291aa8556132911b21569e73b)
(k 8 12 0xad63a1b0b2b614a60cbc56c7e1609d45c2c516835b2d6306173308fe2d16534c185cbc8f7324a2a4adce6522732956c661261f0f723e2e5e55c2c6f69328b334d9211e623c96775f15b948b3dec59b176b978ad16f92ced0dcd96b2b73f2b73312992ceebe47d0d25e424e98fd16e65b15a2535f15eb61615166315858ad3dc63a1a55563d7921b9c2e5e10d4dd6c4364373998276c69b27e62eaf0b16274a5a116ad54d6c424e9a28e986dce3e5249d15aad9ef2924b5f9d9bc88884cc42b5131f0449b5828f9311ef3b8899415e4fa458a5987993e3da2542579491115f2115290a3e2d49f89f9df2ea12bd645089b13ea14e436a2583318684314c568ad23858d149159a2c1ca3159844a45427b0de17c47c7e6fc58a10fa6d3a0f6b1122b32b42749160a6d8f4b))
(br 90
(k 8 13 0x4c4328913ba84434c7ac858d3662952b42c2a1226220779bd6e4226e9789598c442866260c84b74b0775092a8e931306421132d4742265a9bc84773b12a5189997352e3e5f438488a3449dc50a1c760ee4452142a844dcee8925cac8088939889b98792b58e15ac396c9fab66f15e99844da490d6e8e97dce1a2545ce5e95a8452c04e9aa822443dce8a1d5aaa19690d28c244ad29a1c2253990898a462277a5c2c21a89318c13b8ada3e304cb0d31c60b5463cb474983552d90111247c770d07944b54449aa4053b2d0b2182d53c9d3553786a98f210d5275424be1b11a584c6b218f062c6e301435150890c6c163c844a89d5889da84224cb313cc466e9b)
(br 80
(br 155
(k 7 11 0x244ef592c3311294f890abc90e0cee598608bc4a50ab3129ad9dcb74b1262435b3b9110ee10653211dcec948f2054a54eeb09d6aa253911cc3a9942e96211cf289a384a9dc3c96289809ec338ee13315c96773987515990ca488a134b22aa6cbc4cd5b90a8a2522f84e0c56dafb78d3985b78bf073b3dcac608246b2d594891173552e96205f242670dcec0b27b12cce35462448d54fca45c9d4f29b)
(k 8 12 0x4bd2b0adca67e4a65e23f091715ccc490a4b3bcd96c3061a10f596a89fd6c9890995d1d0bc389dd6d0b2a6adc7f5e6f0ada690b109609ec4d9bca696cea0ee239ec3548e890eac1439e77325299824f172f4d9219d86ac86575f06095c6594895c2495c457227711485aa5c4f307bb987b5992f4dd1e1b4b09d4a5824457227ec2516e613e79e2ca2d6c4fd84ad9013d83aa9617733b8afcec1cee621cdf0b086584963dd2d122743a93ed513eb94d856642d513151ae428d21b9921a5d16572d))
(k 6 8 0x874f428ce6c507359c04e90d54a82259a4a9ed66a909d27d6606d44b5433b1c9d4db04289364e8ba3049da3b330ee47d36c73c80f73354c052a19c9c8a9239d50eb9))))))
(br 99
(br 85
(br 77
(br 67
(k 7 10 0x167928d7630dd8ea5a486960f321b9d1c0eb4d548ad6091d23a1e6422cf1d1ada4486926164cec2aa43c18c090c219f44c4873b0bf0bb79551a11b95527aa88eb83219aebe22a435357914d11d54d1b0ebdcc68f2b30630f4d1830ba594d0baeac87670c1eac7f219d4a6844e0e520574b2d8c92697e8f1f)
(br 63
(k 7 11 0x11f121193259dd5c8fa7624496aa67a47e0ba725615264ceece53511098c46975312264cee6e60d534acb7acf3bd3824b8bab92158ecf3b2ce406a71fc78fc909211059286190b26764044a61a4a47990b266f770a910d64dd454cf4d6193014c4406eb4b16a489533d3c84f14a6e9041936727c742d55210a6164d264347)
(k 8 11 0x8f8569e68ec1192326168f9842633b26286d1e16404c98f98c0b3511933ba38c914964d9c1fc963e7b0d5202b5488928b32b07e4eeee5dd473694b434ddafa442bf4b48c058210add2be4094942b04bb93b9584a8916ec768e7b649ac2ce60e6e6b448f608ed8e776730612144e0cd73714dc1aa71f3c8b3d8c326de324d61936785cecb194b59ca0e6ea71fc782dc952105a5930b92830b26433b04c45f21b7864a038335cdeee0ea792621e53a60895549ec3252a90a0432475388950c24e9ac6a9e4f6890306eb4b35854d552a4c444b04f25b0b56495207990d2435a422d4f375609368e5f)))
(br 89
(k 8 11 0x222909bc4aa965ed4b37d1cc1af625290e0c6feeb47a59ac2238b13a6fc192514b21bb94ba39fc568c19281fd4798a4a91888a3a120d65760a44379093fab6424249e92aa915fb5ac63b3b1b73d873b781224f90b040c13aa2444a44ae7b296609626fa38a91220b74fb5ac4ff230c117c4fa39210bf83cd9470c12ccf4549825f1735ae8e4c5232eb47a595cf6060ca501bad2c2b2919ea961824acf4bf831631f8c1a383051b3d2f891224af6b358b5e9ca5e3c80a7a426422836b58d1cff1f)
(br 86
(k 8 13 0x2c4910c9a39bc4dda71f921bb93737e2c3991f091e2e6e47f4e3f03eac6477724690921a4d1cfe121c1cdc90a474737dcc10d0b47c3064630444c263f7309a302aac2ebf2b3988908913702247730872bb589cb988d11373ba88d2c7178f3f89d13a7f246556562ab2babacf0b3791c60a3a1252cced3731f1f18223c582831f44c043c83cc8ce620b234eb241be6e043b1a1e3ec1b991f11a2548d39d1c8598361e8e6f0c11993d1828d21a1e565f04490cb3c2cde42c4e92351d1d0e3b)
(k 8 14 0x10e59025c858221c32c153ac91394e8a5848359d43d8de11c6f2e90e14b6a895e2eb3111aa496b33d35a4582242c110e9d649d28928e4eccbd3c32647730c991cacae14b372770b091dd6e611dc190e5747378e9262c91231bb2babf2bb7a3f81040b24bd21d545ae56109b9c7f1e2aab593dd3cacb997d95c7cae7b2762ab5f9584332464d56166f238c904ec9b6f42ce611e2c3a88fad6024041e5121ada48fd4d93730e947c1bb830dc768e2b864dbceb95c3249a3a57b4739957043c18aac7531c3d1cde32464d550f2b2f84885f3d11f2b8c9368710bf8b1926d1931d988b18a939159aa97b092fec96ecac376be45464b763a16291324da652b28494712db392ba3cec324a9968c9222914e887024c451e832b47ed60b2370da8e97c2238ba58c5d8e5a4f511a685aa44c92a6d2573ca24d695))))
(br 110
(k 8 12 0x2945ece4551215299c528572471d5a9e44486d2968a92ba8e2eb24eca3a8c82ace729d0a352827721478ed5a2b6a34ac415472f12b51d7c2569d51847c454a4ad5a6f17a26d5a57d4b3748c241ad2226e915a8870aad849b358912222451b3982acd3a2768d11a4ea1c4866623f0985a3c214815993747a6d5ac1076234b64db242d9224f51e528446c26b23c95888c2ee60c66ba58aa94d4b91a1d3a23b3d2672f0a399c0b88d2c43ae6a59312168797a765b22a24459cf231dc448cee23374d87113b610a54563a5451548c445548ecd4f20eb7122b5f4ece42391f4bcb62ab2bafc2546b9)
(br 100
(k 8 12 0x6b0760ecf7234eae42d93125a8935886c8d521ec989ad62424a91212a92196ad49a48c4766216e46b5246a9aaa545c848d729d1d891a54608c12fa34b6ad0a6226162626d224d6404a0c8c48d6b0ab553b9ed521ecaf83bc8e636b14d809099893562930b524284ab58213998a74ad0810fa7b60aa431831ad5122be7715958f1ea397d821fcb93d82e9614196ad417566642277698e9e429b1fa0cb56a8908755cfa113212622fc7d6a47c6156b04b64050d10daaa534d10dbaa66b914990a1a5ca244be3e4b64225f1f5ccc48087b8688d4ec202799097d6a23e7911a670f27756b066e9b)
(br 90
(br 77
(k 7 10 0x282b9276c10c13b99a3ac042f856b051a31ea397c4893cc74b11f3c875969114841d51279101a0cb552262791313acb572276ad6096c203533172f18218c56eea7580d1e3e8a8318ea97a241e6ea4ae5aa90c61e53b3b856a0377277472fb06420c7012462337)
(k 8 12 0x9692d4464655460a627515529c8d3ab909d48a54554a60b930646274c11594e16276959bd231d874a02890e91d321469e4c12dab44e56280a4c2d8c19d8950f34ed2b2d26e4b48089188a76966b3f890aa435c0526b3060a7b5f1e6a3cde4256caddbc5cd1d379185ed1c2e65a609cc969822c4b91197a430ea3ca3e39889334b12741e4c190ab4863b121569492e54a4b9588a9150f88a87eb648676456575f3064467648515af848a549da3cdcd62678f12b565823308eebe6618280ccd2bab84d5ce8e6f17227721609334ae035f2b6b19410b9b1e3c4497287b782c49721af85e8eb3d09b21a3c8e168f))
(k 8 12 0x4f4e914ac10e90d61d4f689598224b3909d52aa903d8e81b676478b4ab73b35a6cce1669d1529ed044382daaa8754b04eab90a3a3c90d7ca21723b90ca30d92115a5c856c86be511727528b292584447754ae43045c97d0ead25a4ed82b32d858a3c4ed6224582b313b1d5665cd0eb93dc8c60832966234a94db04262711f51e1313c93a8f13a952cac6727986f28c58848e16b13286b0f635d6c2bf3948d630b37a3c3a48212c589accab30a99ba6d222cc9da4259aa43396d294f22cc47e931584ac4e9046c2c5b43923123999bc90a7284c2d1e4e50907130a34794db055b05)))))
(br 123
(br 100
(k 7 11 0x2ac9d9dcc4162932eeb6a76632304eaae7e4c6530d1418685ac7c2fd562fc5fe34a9a9a8982c8c2c676584379699da478b2766b55c76629515e918732063a4761ac50915591d058da63b3909fb4ca5120bf9d8b0ced571d9882ae628fc744eca646b9)
(br 136
(k 7 11 0x1050894a97a52aac1253b988f220a10e49bb86f52c7f3144ad4194894f95602da7d37aae77310a5aae6f9d8226766f9bc9536c10ab59855964194bd5f956b3929376294d1373b0fe91a76bf12a514ca2553b0512a09b9bd363b10abf44aae62b10a89bd699da9e4a4b6c8d1da484d9592741e66f6d44aac59a7e9183fc8c2db69b3a2676bf9284fd572517e2fe6f2916b2f8688110286afd8aa9)
(k 8 13 0x1230d1252b6473b13b4fd7f1d13b475155f84e6471d09b9d8892fe47255593925e8913b1f12a4dcab44c8e0ab125a505238e85268f152c296c742ea73239893148c2b646870595de467f94923434c4ac296a471d5a91522a9fa471d22a4ee3a2acbbce64731098ced3f8ea2a1173b4c647295fae415f9b81530d05bb4ce5374b85c941314fd5c94a466f150875c95b235596a09f98a24246530d11f98a1a9b0d294ab60ac1)))
(br 155
(br 43
(br 157
(k 8 13 0x4052b15b95dd44ad01ada8f612aa79c949897520a1727fbad4653230a1b793db68baa4a33a8b6e99b5d6476f2de2a43ba86c25be7b5b95857da6931691a5436f0d3610d5496d20eea12fede36f69add5e02798b0abc27b93ba8b13a4b51755a6b695a87763505a543ad4a4afade8fb09a68f2118ba98b34aec617f013ceee2c73d0894f6c7bf17e9e977dfc052612145e6c4853db888bb198b2ab9320b63359c1cfa44516b29e85aa4d7f013ceb613d3cdc43045fd164a4f54b96c04f32a24b496e7eb654466d8b45b7523ebcaede484c9cf52b11e559bbc1162a588f9edecb4961a295952e9a2d67a691635beb2a5a744f74e547376d3264b6c615e458ed9bb7851522afbbeee8f11)
(br 149
(k 7 10 0x27ead8a14a4dd27b5b9082e613298ad7c0d41a8d2c2b74a2ac26eeea9ed6e4253c5b4b2c2b754d25a22e975b8892129e286139d21266d562b4724231ab0aa6522dea8aeb1116fa898bbac869e324322b14f55711b18bf3245093914275b893d55c868b23)
(br 165
(k 8 16 0xcb84b3be1488afc4f82f162b39747ee7530b6294961e72135b25b983f8774f83ba7cb64584f848d54967711e2ca68caa785b5facede0bf84ca5211bba797f11ad825e2c9cd642b33982c849a8f38896513f110ff530b603749260a453e6b155485394892d5e24359459de0b2524a8881ed5e52a44b924a45a84bf13986a225a64a89ac89f203752eaaace61329cbddcb08b4931bd889bb9ae1a09fd1dcc5dcd6586b3290a1b0cc6222b79b139d1dcc2eaab5984e55769b9e5e3e1459c99788a2456e8b3d069b7d864347)
(br 173
(br 53
(k 8 14 0x799153c844a84b547879121449219ee9c90edef61e4a2ab21a67bbf121ae8baa7caf3c890d6652242ace148aa43614f51fa723e8a94f253613ced222a8fdd573b7c995919abac543a9e72115e2e59219488ad28950ca72f470a6c26524e52920aa6963098a901253391612c6124e6b2a7da4a7a8b3d90d7c252a12455e4a45e28282a53214f85ee132912950c544a6c31fca858a2c9f5c94520b7b2c3630f3e7cb479c84cf85fc26f72988ddc4f6524854709fb8921a39e69e4442e51e416ab39a2921162ca8bdce623059887509f2729188c16c723)
(k 8 13 0x40542bf0b8eed224a44a57f7725290d7e029304d55566224aaa543989549a845e334256aa7520a406522544ae5eaaa13b84f412ab9399372e1a660a86522f0509e60a2e4aca02a1949df7608524d424a8bc2850a4a9dc669f13311598def4e44539326464a6ee2245ea522f9293bb143a9210c9b0b3652a1579473cc098a141434c261be5d124e4f351ec3310f32868f45016512a1a3d651e05e10cee4ccbe23f590a13683748c251e3151f4555f53082ce68aa7c8c80a52314b12897a1bd66142b148464a02cd57ddf3e7b0b62bf69446420a39118264aaea2c14ca2de4172f450a99c921182d380d7c2a67231a286de6d64ddcee58c69e4c94e5c90d7c5172f239e9452e36f1224168b632d2908ea16166a42a194d1f76064d36129cc7c9cca44a6724e62321252282890a99c9dd694f6435f082c46c648511a2c8f3e8b))
(br 189
(k 8 13 0x556225fd145f91e84d7c212b33fddc2ea82c940d63fc257f29bb96120b3920a9e89d5fd142fee2a981b9aeee4153f6391e5c45646ba9239e824afb3990d1ca2aa60ef452aa53121b7b2eb3bb8242af1794547d1c1929cc166265e4632ea10809936f105928c9252a190e5d5e2fbb82baa7a8642af14544a3e8e3b29e20a5d53e1a2be6253dd8a7848a824162294abc505114a55e2fcbddc668b4b3521449154869e48d219ed1cd67b)
(k 8 14 0x64c5f8894584c62254e3e894791f33e6523e8924abf59d8c1fe5a2c5058f96128f95446425253551c8f91fe098451e3eb9446c612160a3cab8a3c846eb0abbc7f762a71fcfa2490afeb37305a64b5f4486489093982d172e7715f5bd92446c62df45105cfd8f522d34920b6357f2e8991891c7c91e5c79eec2436faf8a4d8c144649dd626691182d16479fb995721291091479d228a7d5bd1f82dcc48511918a9c44afaa72548f2f4f2c6a9852acc79a3ee648dbbb786ec8f1dd4c416466ec79a024920a7497cdd91e3ba9ea4247452a759dd8acd4f3f738f92312524ab10be95a9d64e90a4d8d4f918ac8768fa9c172e8905f448cfd4d3a06136a748513a7fb7894a4673112444cfd4d3a7fcbafd578b))))))
(br 59
(br 157
(k 8 13 0x4c4a51425694a732ea9783fdd52fe78bc3275fb798c1272f193615088956924648c1baa5b250af3c820b83bdca5312a32faa9094b43f86edb46eb1523519596f0d3a50d297d4497d142d4da5792f2fd8b2d809e7110585430594929444c122291a8911a2c8c988f3bb97534c915dc3250135862c442a52fc6ab4bab24abc0477d34989314b178c92b71695a2c1f65e1f59bbb850d250247a6c809920932926c8f608c94adba6bc192b2b3255d4cf89148d262af8b21d7c22c9b15a2c32964a4f3632422652a115a64e2c508a540a6c5f77b7825ab6aa4af6285debac92bb2b50ca42d456b14de1aebe8f2024588f138812568f37d5c69ae20dbb3f83479bd5f9592964dd4316da0ddc18fc6f95c46b721)
(br 149
(k 7 13 0xa1050c56532103f1aa4fd1e6fc19250c7114a430725609baad95b94d7d2f90d6452915978cfc440436ac87072f25e56e435f4d8add7c206438306390897d342198cf24b112608a18a921919ad3f4f0bae0ccb8ddc1cbe42324b8c8647450d7d5c6e9fe5e4fcd7a7f8b27e08ae2e535721dbc484935baf92f0a539889588908fead25297abea124a2cbd8a1329729b07f0fe433186b24a7f0709)
(br 165
(br 151
(k 7 10 0xbf14d45dcc5665241498ca6aa183299c9e6414f3212528a598ca4ff97316514aa9e78b101529e77345886a9ea2c0488d55362aa80a6c48509609af338c121a7cd60f352e3486a23553fe0c5289ce2c52dcc82e5c2866387178c1c0442706c5d346cf0ec5cc451509c1b163072e53531c38bd371f)
(k 8 13 0x2739761d375314d1b5491aa5cdd51652432ccc549aa5cdd5378321a1938b8f836d3480a941fc18a285092309514ca565456a8316b2a928aad0d64fd2944a849383459bc2529b5cc4c6539710d2590d4dccea649492a420a5aac26538b1211130994d6c426529292990a6c90890a24c10a160c26526bc1a7c4c417901a6835e5d5b9cc2652404f30a797f71b78a7c154dad8f3cbcc4988a915535a8427eaa9cc172e2a45b1fd7f29888baa6c3c882a6ea2415162b329151aa9599cc14f335e5ca28b9a2c9b3f83c82055e79c472f552230135e0c129bdd54246aa087054f92c6493faaa2f16445376f929594e5352e279c44acca64377))
(br 173
(br 175
(k 6 9 0xb49054e49cd361329272948b12ab4d84c55231aa34cc19a7d51a8c9b68ad3260a2857914248d8b6d416c25143051e949d45b545cfa2e7321)
(br 187
(k 7 10 0x48c5f89190c444844d5d66a48646752a21b5751d8ca2942454a730a5628a53699516194307361248621b975545e5b16a549ad3f051115a901529855ec8aad6ab4d082ce73e26c2dafc8ab36f62a3091759cd664329)
(k 8 12 0x82c5422aa166a0b290cd4162a41450b36539f047c143fd38de1524323c54891479bf3e7b2522d6ea4e4da4a6662c480b3423e8faca12565092d9bc213058a850c1484b36529fcfa6c1f9711ad3e139bac168a4840ff4e4e4de4fc16632306732444c05264a4c92448f3d819d22412526d4d8a91526b202244829b29a64a022c4c5b891125290b2490c06b24068a8b24225369486b24068bbf1f880a84b10c95aa4c092c954922479ec208da40448a02410a2c7e026d1ba6c1b491486b20da650c918b0150929569261229ac51626da2a2cde22a0eb7590904949214a6026d22a9095929a2849309949ad3f83)))
(br 189
(k 7 12 0x1bc4147610994a843752244498ca5439735abc0d61f19d529312919a829fd3e0cb051311fea7299781f87c2e5ba0aadda89313c9a67f1290dc96544c1179aeee244aa9b43f07e1f28a4869e6728a4f85e2ab4522b4f338c12034d1b9ac648c92aa15ba8dd45692369ff065352919a4a6437712984d7ede0a79510cac198c164a20a58b062b5357e669b)
(k 8 13 0xa155460b248fabe9985ac049f304dda98631d486a3eb90961269f13a3f0759026771c9eeea7310aaa44c916339bb817f71414977727290d7e8a5dc3ad54bbaae23f0d9fb24b88ab85f095695708f9b0919f8bd927982c49509649e64fc17ea417d54f3af8a6aaa2f1554886d64cfeee6bc190914b211259fb24f3246326bf6f0f397846a947e7f02b70697d36122c4a0a47b73ce8a32497ce4f3acc7ee665d1f57ca694d8fcbd3322a4a73e5c529cb84e6631533f252526e8b8aafbb2532f98e5d262b4ab982c98f90517198ca453c8f171989960bbb1824e69eace7e6753242a290d84837ccc9292999a4441652496426e8a79ad829fb892910d94c2436c46aa484a7a122426b6a902c164e0d378b))))))
(br 51
(br 144
(br 71
(k 7 9 0x272a3abcb10a101da25426bada2c0eaa156d3e5ec8086bb0a735baf9832eaa2a637b0da516bf5ba3a6c2b60ce8ea56981ad3e8d44421a66472ea296b691a2a6150cac358c5b275b24cde5bcc99ac93af83758258dd4c1a5660d2bbaeec2d2c1e9e22376c23f9a68f3b)
(br 57
(k 7 10 0x102a157966284534f8252a1a3abc57967833dd6c568ad8d75f0ba8d28150d1d5e1426b59ced2b06b4ad3baf9970a3dd6122b67729296b6183acd6f0e0ec50afc46834d7c236bf29508afa854a2f24ede8b)
(br 64
(k 7 10 0xc52cc6294a892fc5f8f318f229492c50ac252d7e14b3ba7852a2c9f958d4afaf62138332e427072f26347a58f32db29ad85f95a7918b2914f3d8ad45a96776914a142892fe8a18e9e28a929a495db6771115a2f87b22c5e5f89f15b5f8a52845e8b9584f96ca614254ca4d68d)
(k 8 13 0x1491615698b09105509392d24b6228962d64586d21272f18b6146895b16233b13627c9b1921e6bf325524d13663cb864dd652122dd34c4dafd4a60c44dec4e68e13e3fe5d472cab4e0e5f4b15f51c35a7f2e56a9f5b248598b3ad9ec2d3974f4adada2c56ebe1ba649068e9b1dc34a394713663c189f51ee20d72b18364eb6bdb169baf88d134a519263a292b14a63147ca8c1142dd469d44ac80a6d3e9c850904bf86ca6b22b4498c246916a109b608ad54894d1cd3c94c1cbf763534e4f68e14750ca6c22de3f8fd5f9294b1fc93979a676d5))))
(br 145
(k 7 12 0x9cd1415f9fa24bf35d8d6f16622347a2859ac2651668998dec369a32bf97a284c542932d85082868e2f579ef761b457eab455f82c2a1bdca54f27228f7b88d149c89eaf4d38494fc16236308887fa72229f82cc4d75b17b94a9e125bdce45ec46c6a2cac98a4a5bd7520a1feeb519493d13da8cac516ea9ed1e233b)
(br 136
(br 162
(k 6 9 0x1014daf6a5e0c40563d38df3b14b2868f3109bc1a961d347ad81723f54c0474d1e772d105bd8a3af482cc69616615383b4c06772f)
(br 180
(k 7 11 0x58858d84ca47835962c53a51201e6ce896aaa4b14db4c9d8f34ee6296832e9fa5af449cee5edd12f498479b49f1cc5e9e74f208e92c44ee5f8513b979d34f32852e8e49accc38f3129bdd1eda6b22a1e65296d6d123546a9853cca4514da844d8315528b2483149240aa4febf)
(k 8 13 0x15b4ac4f656416636327b4b12f82ce49da7a9586ee2c5c582105bb2b4e93b27b0942d4482c544d93b143833593b498409266b1362cc9b498d327edd1262f4baa135907162c44fc155e12fb0850a944fb76575125739628274a99d9ace9136359d214a6558b4c4bd7a7992d9db742772f3a65a2c612a1109b09394484fd8d394dc14da4145f85fca5378b12f4b6c698d2c41662a890196cec52f06456de454ddb1cacff8d09ca4e5e2529f25ebaa6e8e28e4bcd763056e5298d568e4aec70925f15049cbe0b393693918b092a2052ca4bdb6a2b5197a849e86f51c49cbd7a12f9ec2676dd2b69d8499bf0614a9ca4e5f054896727a95a63631055354a5992f4adbb5112f51e6339105489722f50558c54ff7b)))
(br 138
(k 7 11 0x13917b47098b74a1359392856212b979fcafa2d7eb913e131a39ad364143583a9ad42b92728d48a66c1066a0b5317383c692f15b8315fb792fb183fe3569a9a6f160cd0b132c14db8d19a2c6eb69516b6252142cda3a5f8d0c1d8e5f45958508b0a844dab60a5fca42c68f2b19751d365454795cbef709)
(k 8 12 0x9c9e461571b0a730507f336a65d54d0cda9a6f1619ac14fe5620b615d6778d0a12e4f62454a414bf59866d4d4d0da3fdd4a3cbeba3069f4bca6d1e960c5a398bafd6e737b1bba3a7a9782b54a4051375534f20a544b4cc912f1272e15d32d56c2a1668a118a52c04458fead5fda4a9953c589da5a7206da592c4e5828d25226d2626cff53c6894827ccac198d4c4c74eafe6c16798a6ea74b9993158d751634c6a75126339bdc944bc74e0c1ae8a098d4e66c182a6f1604c666c18294597a6ef6203831054dd4cc186bcbcbe965455d2978d0a12fd53692a260cc451e961377b2d34b9792f101368ff835fc26530d)))))
(br 35
(br 71
(k 8 12 0xab56c2b556456567f0f3508a6dcd8b55c7c3ceb695ccc404ad5585aa43019d88ad8e5615ac5cec7b0ad50856a870633ead91a2eb62b52309150856a8458c8d175b2e62b52312353c5aae3e14458d6d2b999bc48490a2c8acaf061438767c4a54383ada669f2561d48b4ec8aa472bcf880c8490ac68b2432bc186e856a7c30ad3b737a2eb61835999d7c8f962908589fc28512274b1162ab3f9eef61bb509cc1137550edc3690c144756e890ca490945428bad9232c32125a798af1fd23119d82d62210e435b25b4d17584c5448676a2c8e5747)
(br 79
(br 148
(k 7 14 0x1aaa1b0a7b5b4ac2181bd562b44551a18b8bb4925164322a449667f2d2a6886ab895e2c60e7e966bc18bdd3515a380a137b0489cf856849219bf064859ba3a2c2bc711270e12706af9aeb70914211622c469ae56a1608534f56610c0d78bc1aaca6987c2d2cc2a9b2b079458451e4d75b44d6451e96454426978544905566c331)
(k 8 12 0x86ab1472da56485053a5567f08d2191537523b78aba3905ada2c1240b95864ccc4592249329ac6eade58d33d781925c905bb8b4ac8614b459adafe198c03f919f410e9e44924d624a890d6dda584b1fc6317a6b958a12b48aae516172285126b0c6224449fcb61834f4f492a24d74b15a12c249ad432b11584a628bec82435b3cd4b35d3c748c192b96b7424a24d709e19e45687f16660cd77b30660e0b8b558a3c44446c260e9f25a5909246ad16391cf6b6213152b65bd87a3c465755))
(br 87
(k 7 10 0xb4ac6486f75f081509554a9134713a4a8648ea6b9d8a12aa95559cc11b290d679ad858c865a5c3a6e2cc5894e2e46129c18a2d8e4b8b21dbc48d213c923aa8750ad90a36535baf81946a16711b6cec404ad2f8a124294a35674b1525a4aca77213c93d2b6aa2b4566424994d6e8e8b)
(br 63
(k 7 10 0x51448c14aab74c18f31ee5e2aab53768f4b16a1ad1a16a91d1eaa2dea3a36533b0b1ced2bc18549153755a1535559e0cde1938b1922a69a8a8a5c1567839783ab74377064a6df2b24288a473ba3a2c5251a47c7e22cde117491213a51b75a3856967832ea359d347aa82b5678317b35d1e52ab)
(br 55
(k 8 12 0x399ec2a5124a860a25220a994a245aa54256aa94a748613a488959b52b551210dcd674ca68e2744d5545086b44ca63eab2aa3cd2b0893ced20190859ca45488d56934b994595a849212aab12964a84da2a479acc48ac2093294489195a84d614236a4279105248db55050c8657292422a4a124860a85226b152256a12b6aa5a52104190ab6522fad8a1212ad162508c3a84a5aaed26d0ad318dbe0eab45142af8a162a44568acca5429c8ada2531c3c868e1824069a15b052865e2e6a1a3d2c558ab16255e54948a197a4769448abedd631343cdcd5b8b2525347515b29a381b4ca4a512a11224152946ad2adc1d6e3e8b)
(k 7 10 0xa59ec455111676950894a844555a2b53b5986d1a318f3324d68b2c6224b1ae6adc5c7c9d8a10e68d3d89d1d25552a730bad2c48657b7c1890a132bc39ad56164c90f28095a2969db1492276a12acdb690c659c2acdb83aad14318ad3c93b18b5994c851747))))))
(br 79
(k 8 13 0x1035515a208cc286522b4254ead511256a073e2f182298a11439706d4cf2e750ad94875122bdcb9341854234cc13ae7c5e730893f905ad8a6112cd59889266b318cb74b03892a918bce61fca62f45e9fc63046a84e6cd0b9aa94c485420f32921a3c972b1214af06094a1473c1885a590c2b4b23a4ca10d127f598952b424b8337a2410cde1baa1398c612a7318f2f731d291844e0c5092a7318c7f21cac5eab05ad6e9a554989e4a3896a539fadd342db4bbb9bb2eb4ba3894a0a6d14733f5336915af9d6b62f2b2989212debdca54ba3959afcccb666c66e9255460c36eb770756a86696d035b0cd948a93a93156460af75f28aace0e0b33379054c44a921a393199933c5e4c3a8594c4f23050a433186a9bcab09297479558541960b331124355264d34225152c85359e6cfe9b)
(br 71
(br 163
(k 8 13 0x1d97c7f2665a9626693190a6c22491cf4d6129486cf9b253bb2a7932da9cacd362530914255cc43595159e72912621ae12753ddec5a83a984822f7290b5379d4da59c6faf94508998a8b67121cd844e4ece51707b728a143b73cc369d726433d9291214db0bb7145e18b1145cad3490d876f830ea112a121a8aabcd224280eedbf0afa28e9b18509b458abf83b78fe4c50844d64922435958e5cd75b121baa22090d84ebc1dd848c46da14c7b048a25426b34cec4cc9dab39bba901a68b7d849993b5673775dd866ec25669aa134909446db2b)
(k 8 11 0x1ec1455a25ab1e456a2b582ab0184b2c1508913055644460c8495c556a6b056edd939d896294a13d81848262a845652280ac4d75b15a80963a98a683096582a1084d5d4353cd8910a1209ac30450c07069badc7c489233cc6bad856582a1066a8737534d8a195cccb1a563992126c90caf0616a4b0752176e9bad9590a1accae665ec62d6395e5c58d3640563bda578312265e724a444c86020d214dbae7edaa1959e616a6ed648112d565124b5babd25d6cd75f))
(br 63
(br 77
(k 8 13 0x14d14db6e2d2b059c1925b185915763c5d4c908ca16490ac6b355cec20575426ceb19594c4454aa26311454f20cdc5ca613bf08964c7ea615321123111570912a1567944b27066f16258f2614b0d4aee62633b22b4d4a71606dcfdcc535938b8f8c925656a94849631508964d37062043a8da152c72f2f222868b159e921a70136865da6a8d24aab2f75bd84a6964a78767156b11aa5584d40d3716324b90b210aab219494053918d448091f64cb45e2eb254442eb25cbded3bb186495480992192892d4aa20264a2488ad4f24d1152c8cbc45668f8c7377722a4065a162ab848b1698b9203911676e15264b546e90d64a043aa52b921a4ae228a93990aaeea29b8312155e6c485564c6537b03590cee922e486b266747)
(k 8 13 0x4a6ee66a241e74b449ac54889062c95124b52a5f2b0f34692a30b7751d222349511a919d93b3cc46a44f6b307995ab30f31956616216573393cd015f82cdcc58acd5b770be4acd65689dd247995b7559d1d1a1acad2eeb32ee5dd662cd5b8b48858963b6e0d4b15a80ac73b183b387965ec66b0f294922256bf15a79acd4a1d259a97066f059b7843296a4b162f17ee658d2d2770959879e0ca58f3c1ca492e5cd777086aa4a5a49294853b0d65fbad1d12ab))
(br 87
(k 7 9 0x425428a84a5124b5a64b771125a464cfe9a48529bd96125442afc4072a406d289bbe0cb092a1d442ca494e5d1347091598913248086d6499542167010d617450997259ae1a1ad5691449114f4652cc1ae462148132a84648a93a8649430d0d6ab48a268e7b)
(br 55
(br 77
(k 8 12 0x16a6103f3556a792128a81f882631658291242828c116889242756a848d7c1a9b50220248aee9d9041e642306535f35d6c224909d5aa374c92850220460a242254279558750b250a0454922ab0a92e8b52a52b0d178b5091c184a55375bddb42ad29bdce4d74722a4e481908c186ccc3694d2c72fcf8792cc84da484d3706098d9f2656509cfd4cb18b19b4235aa40dd73f770611e6ea2450136e0eb625a60897c3084d5d75a090d22652182c94069b8318d64a7252d5780880a96c72f2122c4cd1e49625b83416c753c58b5284568915096b95044b34449e5421d54d5ad4c3aa37371f)
(k 7 12 0x1855aa14ec52542799ec1525f966a1428e91425f8a917a977314d50cac7995ab3448c9192a9192b54a841495db5528910a43552244858281d5528904b54a14afa46daa116d0d6be953582a50a48a841d8d64b509076359e75a07679326bd9ae521e54a891664e6be21488aaab5baa568eab))
(k 8 14 0x6492965c65d528d35aac2598b16b834ccc60632a4f2891928535a6c5091a358c140676284f33d8890ad46dbc0db834a8809e783469acb78f62fc809e61272e8935ddc968f22568d609212a490d24f62568d12b36a54b6a24d7475588891fa6ab62d6c624299db657832925b4ab35cec2578ba5858d556a96440a84556c6a5c34183a18094d64963959af0665ca6e0ccfd8c5a6a6a594d52c80d4f3e32557dbac78b8fcbc8099247ece32452aa5631932d304c59c38f8adadd9c5a8db4d1788aad4236022346164c84454da3d82a8f2b50b5809b4375b20a234668f2755a8aca36431fcdddc80a5a376122349ca3f010b22e51a75db8a09d44090136da44299b450da2855242c842e60288a4212a3986ad6ea22290cec6688d44488a2455986439ba4890a1aa199d1d365f))))))))))
(br 163
(br 67
(br 77
(br 85
(k 8 12 0x96c54bada42d359ba9158edcc5a97d96d8c25a611936915921283691932d2791d2d28add6e64745d6fb2db1e6c3a82860260da49ed36eb4b08eda6622cf1da096796890a6add1216e91db49218ad0416d3e4f4eb2db994114d8fdd55fa5c2c1d8d653d51284cdb4e1b2783a942b68dca8842c85424f3d83fdccbcaab831ba8a8dd34f15c1b476f0755a83acf48d90e1c3aabe6ceeb4b2184d0c1dd45ae1c364f08aab702444bad2d87a690cbf2b2aa4767a2c71d9892113990a3b491614e63b31b383caab1d0f321a79212aadd4c4bdd36573b)
(k 8 13 0x2d54925b75cd8c909f0f5b16a2d6eb4b09aaa844b26533b18210c27354f24cc4356d42172b52623c94994a865a16a8921ac164896d6cade1c5ee5f736ee9c609495550dcda9652c4091d4566a04eb599a5b738593152d4f9ddbccc842e662a989152265a1aa790b93acb56a6482e4db5b1692e6179b075242ad85dcdba3b11d3282b0a3408da27292afb0e35d6e562eaa109aaaad4c98f82d8c60993c376f62304096c132786a9e42865a64ca4475b0d528e8218d29292d596929434d5b488ecac4b56b1fc385316c8a82ce648eb25aa7925663b989f4e4452d324dd1aa224753c93ab51d828e16dd2d51e6f2528e81e622d54a6922631115247c844a436cb62223e435b53e762c43689eb50a62d74e2d51f5b2525144ead6de4790e56d3))
(br 41
(k 8 13 0x2a44e8a2d9d5554ae423d621825b5688893b55435732312b0de918ec919ad1e13a43512914a92311c3b03ae0449919ac25a8948d524a8c14f96d723a4c124623ce9958ec22b41b9abea58c1486470b123baa7e6096d5ab504ead428912434b62a4b51ada45aa352a2d46096c224b76909dca5828d5690d2631d1454e92f52d6b235cb2427c579ac2f55e7b4796f1015a8614e91f613552ad309d9183ac8c698755f6466b172208a327e925bad8af212b796cbe9512437d2b9ae9612357abf3d2463542bcf635a3e435b121698b5486474f9d828d0345192d514d256628487d88a742748ecc646b9958ba96c056ad1982b4f3a71219aa5b6f2ddcc2bd2c52562243496089d305455cc8c9095584d7e16dd)
(br 53
(br 68
(k 8 12 0x549d4b391fccb544f6b68f8549438f95d144aebe2a46791855e3e97610762bf2b55dac355a60a2db5426717286aa64610d54c8d579709d378b1275a6631524e6462d4915596516b1113147e8291c56c22a4a5a8447eb6a59bc283678e9418faac85a97238688f92ba092b96aad5f48e8b3f1424e8bd10c3a87659c6eaf5585591150cada6274510dd579155099d2d91a3c436662a64223cda11198a84e919242556b9a296b2ad5b2472b8a8648c155ae42c90d54a85ab29)
(k 8 12 0x1d28f11a18511236c2222a96aa542e95f4cdaa22b2924299d875657d4922b33468b552622a10c11569116ab1478559aa914acf4157290c1948b586cf4558ab698e95ad851e5649093346a232921b4f02c6da674289d0ce850c14fad4c22151a4854f0b5c2da62361508dd0913a9aaab21ab515648cc0aae532b11548e1b4f11548d421233aa75925a5ba0c16ae3569559234fc9d3056b615c9045165616a912ce2ac4896aaf9eb046eac4e9478b1324325aadd1627b16a5884245691579452a2466716a9512352e6261eaa9f033d9ebe15e9652d2f91a7448846b04b639848c24feab5c9615351116a48c54b0861a6a232328a999ec2535f27f492aa4b5296a926d257c24a7c59488a5a7d6a52d2399b054265))
(br 29
(br 149
(k 8 12 0x115146284e6b532451b748a9ba9fd7c2624d479922d4a322251d2542142d52ea9d6e8ad224c925a448a2cb69a8aa86e6454dd4f42037596a435baf91c274b550847ad67a37498a846adce226f1722e59251488a744b54598ae5ba16b21242a32eab9292bac45432306d24775a288f5a89d2244056a8f122a1888910b5ba915244b588d64e95c88f1bac083acfc9e91091569455ca2e7a11d1b4ea5f0aeb770e30f91b9c7d46ab)
(k 8 12 0x2776911d9d96c0c9374f62dc7ed65ac6f85e1c5ae3e4c44563a98c7e8223c98cee5a2768f9342c71f4495a8f6eaac595129e911858799d8a14c48f1e4bd91158dd43c96a3e9633d55c8c8aa5a6489ed16463242db7516223150eb2d24323112435558a886c8646b511e4e889508b94f55add8588a9bb1d13d6ec844f4eb2d1ab27a598ecfc584820f6a11624fe3ab932848a3c59d7257ddc9e965131f111222b1ba9119e8d5cf5450f21e7574f90c8d5773246224c9a3c4e9ce1607551a2491ab4b62d2ad1234eae5922b45c95e56a44194695c89188a742b48e48cf647cb6a36e891c34444de214b648647611d21235a59a572463cac722b39949191548c91ac6d251ab4a296a42c2e96c2d47235529548d6d225b73243238885b51a25435b))
(br 71
(k 8 12 0x1230662b46f6e923398609d460a7c9eab4877327e9887328e5a2424319aa391830a84ad1aa455312624748ede7925a37a46895a888a7ca102853e7922486b569cac6e92b0f248a5b73508b10cadd256a191822457508508dc334bd4490d5f5b699ec48c96b069a8767a3a485d84518c148cf4ca5689fc752148c22486242574f890c8d5b490dd4852d8585f1d6473d05918220843449d45a946adba9098e8e9109b09041d486892126557c7ee64fc5ccb42383a49eb59f8a32f8cc13d227b28a2638790861eba13f279e51a4d1d2855a90e56ab)
(br 35
(br 149
(k 7 13 0xf2651a98f9d28908b1ec88d553a223556a891a624d1921924d5a8889ed235555a544a5216a8a95d533484f60c16a849948ac7328a8b0bad1782ab308999ec4a64248a2c4569218321baaad1a4846a96b7509f5ad26222023d24546a10fe5a8dd21260aae7a2466aa8a8b1ba3762a4a646ab4682fb7523084b744639aac425ba91a2d46ad)
(br 173
(k 8 10 0x2e4286c2411724a436398ae65145276a2c84861e5290d8484a32339ab463e2257c44b4dc3908794a4568f29490c9490d2e4ba0f2892495e4628c194892b70f490add38b6a24adc3dd63e5b09ec84225431169929129d390c589521940da254257918c92845ca926525a6e92d50a92898f9ec90921cd82e53e644c15096f6e48448f37b70ad5a942242a145e1ce6116dd1d222a8b4b57206d13ad0b5455726a9e74f0b)
(k 8 11 0x98a46b90f6950919c5722a52a4352f1e69e14248d2b55b09041ec64d552a23b3158428dba4b509305573d5c942650a2c75ba57d1d91ab48890d8fa4202723e5732a84ad096a861627a969355628a6535455a54f689b484117c649ec186c23d91f4448f9eccaa12b4324f65585ecb61689a68d312269dac8b10d4b5422844495a435ac2c4852d26aaa8faae2a475450d3c457228b2150c2c9e8ad908d5a429e937022b53daaaae4773)))
(k 8 11 0x2ad7265059d3d55ae4ca3752356c7424623458a30b991dd4508339024d56d24484bae1ec256c7cb6117232bd6c0f44d1422b458bac7c5d63e4261b4b116436122131faa8c99fdacb6090ab5ba4b4918b73350c2ede284458a185c8cae4845d6431f243230fa47444dd63e1f48ec7d5a28d21509e496832c05098f93d91d54476ea476ce141c1c76d625a4e5118ed9c5196b3dd591fa5cfd57731ba4249d5082b04723458f6057730a154c8cae14248511a58ac2aa989b51db087d1925cd5490890eaf022433bcda86eb23b781b2423688fab56a3308aab4667f018ae4a1198ad11a8c65d8361c6495c36246b91948eab4468b0ea2c8fe4c4a58a5cc70f1f3a56a04945ae424a24ada291f0492b49b879090d572b)))))))
(br 51
(br 105
(k 8 13 0x129bd9214a4b4e4d4b6aa6c4784452110ece8f23a5a53d2d34f90b55365a4cd16994a5b110891122f3d93d2244a6d2294cdb262fafab51627b674d8af82db4ab45295a8b15a52a6d1f21adcec4843b1ad1e5ed4514a56a3c50b55362849b1d28f1d2589fcb7d1434ad626c8fc3c84865ed4531a48c44a2c541ad1e2b2d54a450a966915a14b295093d874593721adcac6a9121e4277214a4b379253555695b1a71ceb6a59ac1aa4b95a7c56e42514a22c295b352194a2d4212b90a849091635b051f23)
(br 110
(k 8 12 0x456c2b11aa86c845c93122ab9588d5436425b02f6b69f85821a7e5616256ed2436f66d25662a3a910f3ad8d595c84de169484d75b09f29a3ca6e5f7b2de1c42656272b13a62a2133d2c63a1454ee7a8f1824ad4f50b5499c36435f062cc4968d5276b2bdcae2228b2b3544d8b32bec30d90d2c1930d359459e94b29a2e57a9f9784e5233b44453d7b155894511e22c373b21a285aa273a32775b4794435582649d64323)
(k 8 13 0x23c4720223d82a52a45a70e4f6be44696b90c1aaa1a14b359d458a2d720eb2b1ad1f232522d92b2b62435b4c6564729ebaa925bc38adc353128a90a232ba588499b29292a7c8490ab69fcaebe444a498757eb6242a5cc70a892b6988799bc5ba4a6d4f11599a8a356432b96886af496cc44ae9627e5f1112b16645a749895cd65b5312aaa966ca486895d26764ec1eeb69dabc9fa794598c8646a113b42c8e1432191866a42484bf5b34e6b3d852c5c86550d8489949ad3e2844e89799b29509945892950a244861a1d89dc86b6ad4593306ac85835f1722e512242d5435825b121608b12a4f33d9bd36c9)))
(br 43
(br 85
(br 149
(k 8 12 0x242c93a4213458f9d2890864846e921a6a7f5927e5cc98dfc8a8ad8464835bf880aa67b7d378351533d14b2ca425ac44be950d6297735ec2e90a258239b46b952f711145256ea3752dac9d228b75a5dfcde48422cba1ae5490c44bea10d63f93147cab8735aa544aa2cbeb91425892ddd8b9322b12124896b5924698cf6da15d4fe5b7f2836b11621290cb54119dce3e21296ae46a97458c8c2c8e942ad49e8f)
(br 68
(k 8 14 0x17b91acc6ae3e0b5e65bb1f1ab8ec8e7242cccaa7ab96dcc909690ea50d341ed5e2f075406ea65c7b5797e3e2c49f9741173d5fcdf5f0b6b2f3d91880a2c758fdd5674b0da3d92145890a2d922d71fa089ecee5a484b19188edac616eb4b2424f65b3b1212e92a30563235989cc849ecb4a29219e85f22a750a2d2cc9b4945565ba8b9c99954d4596c7c58a7a5853990c8ee7bb0e91a93a3a49ca3f21d49931e6bd0c15ad1e4aabcbe23a15d55e7b1fb5af7414b48f8c2c7c94cf7ab4b242252c19ec8cea27452e476d05d4548507ed232e2beff4b15f6b25c7d422973111e48edb3d14b98a925b67b7f0d596d3e766b)
(k 8 12 0x2155e910858eac4e91222d51e23c8550c843d891a430d2424fd2345c7ee648d1f59a548ea4212b1d28321858a0dd427c86462425aa541ec6b5082f9ad2aaf27c5f4f0915c82fdcd2a48c27a7619e8c9085f22ed248cff7320240475278165837f1b9ad1e16a3fa3c8b1529524690847a2e3a9159848ae4b3191165525753b22d22951781ed721d47d59a2c6447554a542d572588909d5828f0ecf422b494c6460cca18f9d24c491a1a2be3e6b2cc4a8953595f59d84424af8fdce960912c49e0f284b04e9b98b1244d68f21258a543f835c8d3eb91165a9821d48b48ace7a65)))
(br 105
(k 7 10 0x5b652895494ac51fc284d614244850c7ee6224a74b0916296111fa291f94a25426b3dabc1522845e8bad89099ac504a59a2f45a86569f25606366a9516050b354a8b198a14f46514252cac9e1124ae22a12d6113211233dadabcd68f)
(br 110
(k 8 11 0x5852b8488499295ac8bd58895d353b909bc4595b22c3a9e70bdd845acc9e1428b27cb60ca294a70b13d486e248490cae9a8b19dcc4753b121ada76959bd164ac3309e87c90d6e16426566b4f844c84226430d0adcee433d47d7c474474a375588b94b4bdc467a1ed2b19223ebe3269a51142649d422daa2451f3b90c8c28486a4447d9248a755e2445b3f8b312b2c9925f0c16a8489ad2186abd164444ce1b210eb2324288cad3f4b)
(k 8 12 0x12b16c2c35b13e5b66ca49091f4ad7a79dcc47cf32c244ca55e23e95ca516256bd4a53f4b109336525254f90884cfe575f2963a54bb9921334a4d7c90949af91fa5e14a4dcd12a7834a7c0cee6486be8f95cb4588b0a572966898a24246224c6536128a4a53f2ba582767b5790b4fd3c579bb1a8c134a244793b4c5172b90c8c4b4fe4ec4a8a1b984adcc8e35c2d5e18c88af4485421e46b5c9d53e12c958ac0cc7610c60a5bbb0866f17274875608ce177310b4ac860c11b9acde56d3b1219ec2c52a2b2b19d7c2573b9083064259242912889cc84eb2347ad458895a555252d212aa4367e512421ae9695ca42d34ba6891b36525f5082467b48b1448616145294588906b8f87c909213aa53233da855e48457e162198c33498d2e460d6b995ca53ec9))))
(br 71
(k 8 14 0x374d317258844c8d7399dec284ea2c46986d3287924512a18fd6c225ba284485420715a28b21698a694461d2337ca5431fada2c589699e9a3988589a67fbd923098dad2d48f3a2d7150beb5b4a242b6d7a30162b544da484d37362d339089b492d8ad644b62b09d5dce3eab1a6669314b6223742c6924067b690b1559a7318e95b0ada495f9eb749ecb64219a90cc4485633d91cec25add5ed5691923298245babdaac5fd7b9ec8c4864653d186ea5b4d4eca293d6ea5b5f2fe4f531bd858a7ba7b1c8eb60a15a921ad9216090d8ad043053d3a93f2d16212260aae7a2c54590c8ee70b22274888d64515435b4c6824547497ab511f426026a9154c6dea2a845a982ab9683190c98a2a4453d608cc9883a956a18a8ad16a90dd5824f6984c642a1262c1161a4ac6472b)
(br 79
(k 8 14 0x10b056ab0da2aee61ba2b12cab959fc305024492b948912257a1434d1ba5087e962852b559ac5cc6bb5886dd533a5829e8cc39b3bf85ae1d4bd196b2c647521b5d7f4e34763559ac4a889a690d285822862b738582ad92952f2456aaad2524595625387129b6869a5929c387c54aacd6a19590caf86b5be9655acc519290ea94e9d16374a792d988acc86bfa71421d450ca70e45494c86be1f35848696a105cb751665490d2c5165b5f359d44b55fd3af6175b192605821463fcac3358b310cdd1d143166268e8a2d9486aa1a94aa435b04458c107cd6b93a85c9fc305422e43e6b5e8aa974a30862aa5d25696519bc2e9467f25632850cac58ef298887022969daa8a5af745949ad5723)
(br 87
(k 8 12 0x176b6916e94f2254b245420fa40a84488ea9504c54524d844223f61b5a5289559ac508a1698c991859a466b9d8c3a466b17b90896a846aa1ab53270e326475b13a4a8512427550dce16202951ad56730dd8e8b31ba91908dda595625a90a8418d4d2aee65f14264d6e162536b142b5dcc6ed2c4aaac29a94da542468c6284952e6895597c408a2374ea242c952e535b8f82b542811d4ad945289213a85195b5b94a34b9aae468b)
(br 63
(k 7 10 0x29ac91527b0ae8d7abbfae72313a48d4db989d2a44a646ad95dbc2244c6965f5a8569e74b48dbaa305c9d52917f9ea9f3b9192d1ad6a0d648edf4b6eacc9596b4ace9448b09099ec742d63e8a8b128e47731524689ec25226b5c923374b4a2a3032191dcc188b10a93b42692455238ecad5a4b490aeb4b0a99ea4258c8d66ab)
(br 55
(br 85
(k 8 13 0x1528b152951d222d621b4b54aa244488adcc8fcad5a1b4434a851ab41ad121b52a5fe198c1ad125692a2449e96195a54958624ad42891b81477d95a544aa8a47c48da48ecc6ce25516891164892128d5f4752a23146af851c5692a1108a9121569528b152950b55888b5743696a734aa249b810e95684e83762b2b84a8d421935942450edc8f90995dd495a2a91d7c648a926c752b550749472b568449ac446427494b48d472b5096729)
(k 8 11 0xa91b8e67b0868d62fa556a4244eac4e96e84c65a203294e9738499442616ad13a275298484093b811aa7924729d3898d04a2cb490c8ce72b50a8c3a8f225ac5262a2c8e52026c86c28128a31a745995b299d8319aa950dd51952c509d8f803b4cdd26ab424690d170228b812894148e52a195844aa49092226ab45692f0f22b65321168911b4a2a11d8c12b428b2156891993815553b0d53164329168cd28a84e68b))
(k 8 11 0x1cd1a7b12a255124e88d3a447d6a953989511d1b52b2b03aa851a4116b4a5524e8b5071ba9b54960a24d6ab15a2acf32b52a0f3328ab9593a454dd84a851a0b655a341e8559b4966b0a1549ec2d4f312e5a6e98d12a315a608a35c8ad0f6a9648894ac4a65e5a642ad175288592aa33652c90d9ed421474904d5698c91cec159adb252dc392da59875be4729468268a4a8430ab49e20c84426422e76916c64c863a174c936a541e850cac962467156a8d568b)))))))))
(br 171
(br 59
(br 105
(k 7 11 0x4e55292a63112d71d2624c7764c53606a8fd2653d252437721a6f064044c61329223252631db782a623292ee26c2a4f61da4f6ecdc86b73b13e13f94d7cd64fcae37531b78aaceeb72b01f931cdd4c4a53628b5b1fe0f4e0a93d91e15b2923d160b136d34c14de0c3053118298e6c25d2d3753378949294de2c39afe3d85095b294583dd15314dd6eef1f)
(br 95
(k 6 8 0x2544a8d7772565492b5292b2f35e2d879a147987a2533f3aa24d6a311d4856a2d480a8cd693089c1ad609329ad95f958508ec90d6cafdfd2b9d894cc4c592c4771625e0e5e8b)
(br 130
(k 7 10 0x116af91527e2b6131f32d1411f2395c9fb9925486be22d5b42c92cecde8f08927f2e23e3b5bc52e3f59b084fc84cc522c5518a5e5c60cf54a4fd3d27ea113f509255252c8aa7f5f23f0915fbf8c192ced5b29)
(br 110
(k 7 13 0x99a8c572777727c84a8228c519f50242c2137f9ea433b478c9475aa1442c6768f2668f91f532b2d5cd9bc8f93e42ca3979772172f47cb60a36123cd537e1c1fd7745899aa68f21648509a69e745121a68c93ab54de5dcace6c4245b4d1aa5c9d4f32ddcc2254a24b0bbb8a6a569b978848b4f3242754fd2c3544dc765e17258c767a146999456f1098aa3ab9242d59592b13b47ac458b249db064b5f)
(k 8 12 0x10951ca4afa664855a4fdc42b4755189f6689dd7cc592cb5a169f97d54a2a22262a2a2e3e15b94c7e13013cc4fcc1989311713c9831f809314ad2f8894d29a13e615292123aa511fcdcc7322e44dc7f0e792764845ccbd3e3548aae536c12222b54657c889bd1f3fa085c63e4c622909e490888ae536c1a5ad44752208994b0484ae5423a45b224c156835a72492423064ad55493f0b535a242bf3f588ad9491f4fdaa6f4994d22490b053e424549bc1754b5ccc4848a9408509ac4a6b31f6ab0536c9)))))
(br 149
(k 7 10 0x22c4fb4c4eafc42f1674890c2e3eab04f85f55c2c4593f6b6edcc3f9294259a748e90febf5c8bf88939424e917e16b31302dd55ae45faa67b5552c3591d5bd0b4f91e3749ac5447ccc649bb0b2188b23e7f5f)
(br 143
(k 8 11 0x14bb5a2c104654a8b9c2c4867b6b45835dacb4a978b5cd12ab024572aba9931166894f479dced613dacaaca52e6dd859fc8e84263b738589ea0a41489cdaaed68f16611ee6698b9a24b355882a8250672213418eaacd347e9c6988b1947985ccda8b1ad92895597334c448b159aacff770acdcc9c93955e2c94a0a2528bbfd6eee0a0e6ee6254b98c93a70a651d23cca982ae623bbb1da2716aba994524c2d7368f2c627f610acb3741b4a27161d265272890dd537673db9aae166f)
(k 8 13 0xa52849f0f3b9aac156404c114f969fb984e98f13a7cd7251732bf8bcb96bad89ec76173f090ac57e2c469898ac57e598e8b5112ddb4c8493d484762ab7f35afe021129e9bd2223b3123a80c945591d5fd3c484d0d055f8e84491ed30febf80e2ede0894fd6a2ff3d6ec7424501509110c5a3d22c155c96162fc4057e34c49afe23290f39e88912944b4c49afed321adcec5a85cc75216e88ead4c911d4854b98a4add0b96ecf54f2084a49da3e0b250e99f898a3c9f60c540915cb767b1d32925324add041d9665b0b685dcc11f7385a775f1214fd2d1212a7f262476d2ad91d243019da4d7f33))))
(br 179
(br 67
(br 159
(k 8 14 0x11f11d339e70b0bf8593322d0b33894a673b0b198a230b1118590baf8b4ced1f42f365b12624d119d854c4616bf24a8e96b8f82463b1185aac778b05f8d3e8cb6939d82fafc5f96f2de8e16530bf45888c75560abc5e0ede99884d351d5063f7313d489e6969394249c9e70d948cd96c7987996d13850a4c24b6ad8fd6c9482af573b928c92e4086b955d3c2c56a548de5ad29302a0b25568921657c5cd06d6bf8e8bf172ab09daacda28abf8e964086b95aa8a751a615e6523abf23a869b6d22838356c92cee8a2e56ac91256984452a3f2768ea4a3755a46c62849ca3c5c9524a4a7d5486b25425b10d6488e882da67329548b1192444658ed1419593334eafcce6b)
(br 143
(k 6 10 0x15b2acf314dc5ab65349b109829bac5c2ee655a97630ad4582d4761ba6c8b37898a5b492deb4d044d95b392d8a0a6255c2e979b)
(br 153
(k 7 10 0x82aa45a8b9356ea790a935abc8093b6482a57e6b26ccf2d10d1ee435b01375f2973b94c164a11e891e69b0d56488f5a89b16a891ada53d25226daa15a6347a3642c10bdd867626cb5a86962d32509d2d3254e4cf3b142a893a274cf6b3cd7f31)
(br 151
(k 8 13 0x276535cc9315f1ab5f99e7635667b59ac0da2dca494a4c3763a354f22fe527f4d84db4c1eca622531262bf34d367f112445294da4c252bbeaebe10554a632958d7e6b9d83054db1dcc5b089809e6bf85e9c1525096c6eafc5ceded64a444dac44d7c222a19d9bc5493abfd58db96d6b13a948ddaf9635fced26495112e480cb5052c6aa9e6dd079da512556626eafe163b0d62c628cbe434878710121dce1608930726673263552949896c0617875ccb61369329b0b21642c4333d7c2836385dccde1526b067a485499e1a9b12d80c2c48490e54c24a4909b6d34d1aa8889b8e890a6d0ba789d86b745a8b5509456ad3a111aaa74475729b3f89d0309aed7b758d2685cc57f8b)
(k 8 14 0x1250daa4cc52d0914b466e8325b1aac19e024146712a2c75d5ac04f329623da60d76355a46625553d2c3312aa9c945296d5809e711949450c6354f34f2c33d28a136796ad24122b5888a0aab5d1732db092d9ccc42d6de42575157118586f2fd8b26d2628a84cf464d24d6dd8e88d5244c702b5949a2a52810f61ad8232449ab53d1274f6eb54ba96f9481926b448c94d95b49101c089b3cd3f6e4c50bcdaac5865a2246ed84b691aada48b4d866224c6999cf39ea3e4252d2d51447c8423e42484d64061660c909d30b2426b6ea343a5ba40448d8d833d1216e89160c44488fe2de85a6f6e0a9449ba931127f6a9010dd2fec2811422a4a14895ad50609ad22abc090b62d45354858fe58cd6abaa8c128aa5a26522ac2b48095b8b55dbc245570b1a693085245566b47da64b3b)))))
(br 151
(k 8 12 0x82b169d05c9028929a98a74d73b0a6274d6c5c2d7e7f20a858829bc2dced662843243570e915096c50a72d335a4c2fd662fcd61425b262bf6ac762cc930a91669fe0c276621b67fab5f9ae7613f35afc2a57edd8ee162425b129414b69320a32e5b35d7c2cc59a7f83a290d484c1c05425a45b4855217c54accfebfc5a2c50864da5122773342d82598650d549dec86c2f0e24298e2c436430b12927a3b9994524a86e2e16125bdccd675f21288a524e9051938324d3323a3bbdebcde11149b543054a549290a5a4c34ca6a8777b6985a531d59fca9ccc2da72253393f8851ddec4cd631dc2c90890ce490b242e6d26ec7692193292744a4feb9988a113ab929a1454aa986e2d7e9b)
(br 153
(k 7 11 0x4de0d5b12d90882ace4b3b1362a69dc944edab21c7813998a7482c36a69b37d2c4e9522cc5c93b62d3a6b0c93a64a9085ce2c631733b8e89d2a47e9bc785486eb253a9b37afc0b6b3064e9cb66b498414deb342c9e8c1329ad1e5d52d56c50acc92a1ac111d514a2c2c82ace4a1931d869bc5289d192851dafd375f)
(br 157
(k 8 14 0xd7a2c48516ad0b9195365b0b95494d12d80d153a2c57b18392d15214dafc2e55223496d153a24ab123a5b4d96f1fc2b4a659a4c3c9724b50594a6c14a5793731889059288f90b4c2d85cc74da12d4e9ac9b3fafc4fa72de5bd0ba5905127252b721699054b41ba474ec9521092d153a23a92d15214dafc7e24d6f09b2dd2c3a5119284da3c49b5642d30d5276163585b14d4c53a6b14a9b3fafc4f8f0932fe3a42e4a1fc56d7eb0a2d0224c749630b4783690548cc44c65b1d1494e71a27296e34fe4e5224468b254e85fa72ba8bf88856937c3908449a68f21d6c2fd660a95faced2125a5a24aeeae627f27225a829248f44a4e526f1ba172dd59826ed31d1ba1d48159c857e494649bb1d0b4a84dd59c85265153d101a2aea406722d701db975272d5d5c86b64fcb0c842d3ab47c96175f)
(k 6 10 0x9b53445898dc5378f2d625a94a2e9614cbfd384e48297f8d86ca4516d71d496be0afc250d94d6c8ec2cdf3f)))))
(br 187
(br 59
(br 143
(k 7 14 0x8b20b7348c9192c4a5a660d41b990591837672337596496d23b593913951e2c98e6cc59bd2385cfcb99375315da08a0c84585932d1525a82a5164de7cb64a4a6a525bc394d4a5a621b4db9ce6b2101a6cb451a5a90d0448947398492d4e494ea49cd86625d4ad58458a0b230f60f7754d882f0efed3212578a6a2efe2bc50936425177fcf97f4154ddbdce8b5b)
(br 151
(br 133
(k 7 12 0x15f53448536518bcf3109c2aba6290936864c8e92151a795192d7c80a76439e74940864a035f10564c8ce74536e9d83cdba1549c9e6795fd3e2a2db554e646b92aa17f4f9c8a4c8525648892425fa9602d515a5a9521ac43e2e7e0a93594b4de5cafb0e79dcd170d)
(k 8 14 0xa4aaabf14555436b267f5f26c45cec3cd161829f4d825321a492992a1b8d21a88d57174b123b5955584bf9d890a4613f29a5cc4b0929379e73bd78556b24356998d2c90a4b3bc593b24286d2c51afcb5aab23a784fd553cebe8b29f7b28a9497f3b10d4869e3cc86a2355c5d2f061233cebe8b5ec416476b2aa948c1142649e68bc68372528b0b62592917ce42588b1b420a9f2db045f553cf160a33ace4509524db24608a3292a99c8b4b06aa9f3cc3f4bcb9ac14b8d55696079a2cd61555fca4f3c5d2f2e4a4c592c458437174b25afc82c8f567f0c9a4aaa918509938312ebe57d360b50fd7ef648c21ac9508d729b59112c244ca55f2fe7693))
(br 159
(k 7 12 0x2aab6a0b230c91be4b832461ad26246c9b7dac15c2b51a1b4ad508574882c96234430c924a91cb95c919692188d16496e617f65e632924a15e4a57f7f53f560c1489528b1691529192848dfd3994abf2f0d35d2c4c6221ac49e2c88d3e46082c8c15a8bc6d2edec1e2c182a12d2a994983a29ae4b3b0828e4a5c46629691153e470b)
(k 8 12 0x56d2d27286880e14bae5e8b2515e272d52730d908a89211ad5f0d5164b4f1254b4a4cc53610188cc52daddbc92852e53252969095a9c81ad174b2ab0b2fea89175b64d26be17190850ac2c982d6cadd2e62126c913121d05d59acbf890cc6e2263050d5d4c85935b1219a857a46630b2425ad924b531aa91120b31bf8b917f50c36e34ba7c8cb099fad8add86422532318b56ec321a492958490a4c14b216a98da2c2e4a24725090e2e4aad049b1494a86424a66266d2992b242c321445362fd11486b701b78af52ca59e72d0b4cb57e1abb4dfe972530257f6e34cbf07f0769369edc62e962f6ac845c6424442d78d64c85aa5cc8e9f3b))))
(br 159
(k 7 13 0x3cc85e2c2ac64a2cae4163e2ac2d3255595d7f7316b8f92322293139444b30b0892fd9256891b24ae48d3b49896ae45fcc448c4617b720a24d0b9d82d28955c7d0bace6f163b12368e762fca4c8d4f47c9197e4e4b7a38594c4a531b5a762fd619c93baa9692aa752c2911ab91b271615632647ab2470ba79250c2a2451616d5d85571f03782875246918581236992c369797b19e66b)
(br 143
(k 7 11 0x173454e4105329acab64d244e4358b49bc9cc8c770bb1cbc2e4764582d4b7a73c1308ad2ea531aa9b4684485d4dd65739b2d975253871351dd8c5356a06e9b3086a96cbab86532729b46e6cde66c9cd8e475b)
(br 151
(k 8 15 0x34c731378b0e64a4bfc587305fdacb4cec2fd23aad8c7639ebc809234ec9faad3c9487d0ca5f926ab8bd59230448ac304925bc5d2cf3cb9ac9d8e621abfc589b1ac3d936dd2961ac9b6989b5fcc40b9aad3d6335c8f56019489c5d2cd64da7cf3cb9fc949360f37b0d76b24234e233bdb8446763b2aa6b22a88a6da3b1a4c1729daa85f9494c4f33925b010918893180d576e22355122809ac2fe029b68c92911406ab73b19e70b)
(k 8 13 0x2db25b7a6d5b09ce5d6f92d8c0c95fac331ad83172992a1a272c94a6ab45155217739cd8ebe5a45bed6adc849f07f558b92ac9fb89e42d2c92e66252c9f88d569f23242192a118b90ce69224d0b30294da4b0ac6306168d928a4c95112523e9d22b692172c99894c28a6a95721a4a629b02355a649e721a482aed279246a5ca64a2430112110c76c998e2c3ce42223292bf2180905486635bb792548c5bc55dae422bf2180890ab4c9123b4a438b24248602a14c4f2444cd416abb73ce9f3b)))))
(br 143
(k 8 15 0x21698d6c61561b595953404e5b55c2e96094841526825bb58a0ae617090b55c9421294590d354b76b2022836b64d84ee09fb2539b596d1216d3759136121b5b26c331ade6cf3252808b5baa92162a3090d3541b58b54be978b16b55890d6d4be68a0dacaed2f166d0b264d266252cba89491c376eaa4aaed74113f6ea830b094d048ea5cbe1214148ebb6b8ecac85b169193926b49ad8af246a6a3c3aa0264d54414c9b08a986957693686e92faace46ea473d139458d74b4896b3a42ab3560c04b48c19e9715ccc49aab652c3ccbcbe4f55b48f522e53d22a91e7d69bece56b63)
(br 159
(k 8 13 0x43455657a92c2a4d640cf11a4c747492360923b0891a24952e6834f05fa74ab85885d84ace2caca0b5bb5cc42b63b4984296cad8509579d958ee162535b161b5cc46ecf488a2a5463a84cacd6172162dd3bc2c0a144d649252caddae622ad1d48e9e0da3b19c44aa6566bc6a441428b498a11d296a12dd0b93a9095697e16a316f2181e7598ad6cb617c11f1d95e0d5616c2e6622e491889dc91a1a07748d6662123314b6b63a531958ee164c44c572752725ae629121a475235cb24918c91987523ac921cacf335ad462cc59ad56564935cc88a3ac59aed6475231825c8ce47486a62911de2c1758ed3f16c18b0cc58bb59ae164e4f34b49cca6b769)
(br 151
(br 133
(k 8 11 0x91d7c50901b094f6a91c0db6323dcc246b94f9420a123d8eaa6b043a792317e2fcdb6357f0216a6e91c368a8b769e4aebebf31845523a7ae42fe9ed53ce9c16c50a46c253d638694f10da7c86ea162dd1524eafcda53c6ae4291caebe3b02e6ab39173519884861b59af822b314ad23511314ad7218e1b415344046bce6b9239691d23cc56b55fd56c6162b541495b745f0da9084fa846b5a90c6e9722fa6322b558696c5ed691ab21339691ab212f8b52ab0d35486bf2c63cc8e9f8b)
(k 7 11 0x121374bf16b630a1908a12fd6a731419594da78aa955b18b5afcace60dd909238ecac6e8aad86634b16922c671ddac6aa1a4af0213e433188acaeab4fd592b12395d3c4acbe91d2c324565a52133a4623b4912a508ce4fcc4b62f648a74a91315276e436aa95a84776bcb9ac988bf48d63c58192276639758c760ce22c9d19e6397c5dacd62d51529ed7ded3693))
(k 8 11 0x56d2d263212e221773b18cb92116d29b0cc49891763adc8c5086d98884983b1d054b2224c6462ab6b8ead448d41b5923a5c848613151a435114648c5aafd7255d06172b15b909214544d9291ccd65561709155849014551d5a961534bcc251d9090e56257491219e85c91e6ba4c74cb93d4ae736391d7c5f56a584ab90921242792aa475115a8d50796a8891e557839090c9895f8a983306433191127315aa9ac8a9ba4e531aa9390b55fae490aa2aa9313caae830b95886c84488ab8e8b995c442c369b1885aacb995e049094123b31b08b50d6914752b88e5c88850c2d5616b115c9e6474f))))))))))))
(br 116
(k 0 0 0x0)
(br 114
(br 107
(br 130
(k 7 11 0x167371667107fa889bacd22ad0e224489acad44a61a434a59889bc34bd8c85996b194cc442b692444952b66e0ad91d6d3b09bcee4648e5a8e9c44e94b22b3b56cd44a6769b98ac42729509b94ab66e1374cd05390a5cfea285a6f298690d4742772938cd4869299da6e62126988578ddb45ae7e4d65252d4f8d9c48d8f627d369189bafcde32c1)
(br 95
(k 8 11 0xa52b252d44999152466b0113b46c8d91b94ac45493b46cfeb9928949ad1b14b46e525eae633231614e96d86871524acc965214b4eebf2523659e77315882da5cb5a76a30aeaf9fc47d4a4084bda53f9493b98aa403a902a3449aed6a5c65731d094a5d6a5448d4354a2d41fea24ed36a54488691ac52cc46c6296d2e11a37ca536b50b6a54891b4a4adcec8da7646c4bcee5b0113609498b7740a5e772511b0a52dcecfe23619677a74b86f4ed37375884065286dac37a2c43437cdcc69486725333bba6c92925948459bc94d44628214891fa8caf2d9bcec4d837a251618a9722d2225d6a0a74f26e6f09de3e9e573fc6d5311)
(br 90
(br 136
(k 7 11 0x11b11dbdaa53529a96b144681377b9dc6eaa2533596c0426e762cf3b3786aa533b4b8a9094e5eae7791c9411b43933bdaa50ba08a3c2e5b0d262a691a5249912e8906b9d81bc76978daa418cde59e8e236769bbd8c50bd549f54f0cdced3e51c92cecd29b9acdc51e6e48c21ca321ba924ace6bb5894a7e27e6e494d89748c306670d2922af2399ca616326b3d1c98d3c4b4f231cde3719)
(k 8 12 0x133010406b252a6ebe4966b2909b928389825ad7f5cd2c1374b4b82b53e4b869354b14dd2d83259489b125409354952224a91bba5c8d826cfaacd2e52c18cc2c4d4b198856cd50b0da46ac417d4fab53d85ae41970a2be919e931302989fd5aa994825d7b1b12f291252049e9d652b92825253727ab9aca6406b5064b29a5892ca6164de36a98cc8c524952e64a1861a167a5860d2e4b0b0712e6962764b5f94806f29f4bb7a5b3b4dac49dae41e63646d3b5c8a3d0652a99887114b2fd642d73f868409c54949652a907d94a1ac10c1b9a460ee970814b96c4383ec8d3e6ba592312ec185ae6331d))
(br 75
(k 8 12 0x2e652276b998c744ed47b4a530b18a54a4a314a9868c50b6ac4a932cee0311115809594ec26f169dd7c4dcd65256c23651d391b37e0ca6a522cf31bd96d4d6b617c616f6b6d9ca2a2e374718a2a47d0cac5b082de1e9e0a3995625b448a93141fd5216dbd98d626f11ba6a5a18a65356db474dcee233700ed6948aa6365ad4b28a51cfe3a28b391722d8a92e57748d2c245522e7395cd1e17192b68e8b9122c12922b6655cd8b119b84ed8b11988b1252a913a42d62b9032ca56257d1b355525c85ca535fcb9dc5c89160cf64a18b5c92231659ae4b74b24a4e92954829d7d8b5cd730b29617a53a39a361d7b1411ff03639bc6e3323)
(k 8 13 0x40a5abda3c545e93394b045c9324dca0a8e9bc6c2750e2377752d3eb95e8a49acbbc2d1b3522a449b049192d2e53230a94e8c129292aa65222c9d085ccec21c4a9a5a7c45a8d731d252252654744a4ca7d54844a7c4de52b35ec4486962162c513754c94265530d888b68871b546b109232aa60209f6097318a8988cdc4dd2954894aa494ac494963973b85889da166b2760e249a5a4d832956c96462f40cb4159aa4126ae9993386b0454a2a4cc01f4fdfe97291371b60c2c4dd7a56814b92a937794ab42972946d3eb36089b849697294093a6b14913b2594c2c51ca659c6d532310d27f374c9374a5820c1398ca9f5e88b21b0b1222ccff1b54c46328d)))))
(br 95
(br 128
(k 8 13 0x137155a6c7c4b89b25c47ce2a54882b33786d7d1329296ad94d52cc4adb53b3855e3e9e5653125214a989bc35e3d5767052e0f1f4f166146144ff4dad854d342ce32bfca4d611221a890f98d294ddde6618a9acc42cb19ac859aacb498caca734da2e0e6e098adeab9b1452065b6f131aa87326a8196ddc294975484dd551214bbd98b316d226c55cb6678f0fe4ccd54dddccf4f12e25b3109daa983112af1133396aa4c5c48a6aa5412620a9c6cc48d94d56f61621a48d1fa5c9891b2ca942ad1a89b6d9c4ba2a274536d24b94b5843f89b33da44fa70894d84ea6cbe6fbd8c5a886fd3a5709d98a2a6f9acde7711)
(br 140
(br 100
(k 7 11 0x1573f26260cc64c5571113a4dd2e2bf378aa6256c1bd12ab9fc140ab5ccce6205b4bd2c8a912ab9fca49fa96514a5ca5168d83b0fa4a895219138b1726b5592922c55e534b8f854c6c15f3ee2cfe58cd3decd6ab9b95526e7528a66891b6d7c4ea6e8dc16b723)
(br 92
(k 6 10 0x47e824f4145169d3a85192f5d1168a85148ab5032909cd6eee16ba8e2cfa57cbba057faaa3ebd09b40a6208b5485751dac974c63e1564de0c5592f6b9f87d4c417a6bb588ba5c7e471d)
(k 8 15 0x59a350d13786c142d89d35b1448d5613b0524a9bca460e6e307373e8694aaad66cd0a64fc55ccc1fd573744899d6cad8ab5de672507e2bcdd665153f05f50377a2d6cac97da2cde46bd0854d96b09fa1523594491b4b82748246ce34121a4cd5626b5f8da45664fc55cce62059d9e669fd649ca7f4f26e4ccc5a96ad92e1563f15d67371054a53655cfeb227f8fa7e0c274be1fd12275662158b4d94b20a94a6e7f77888511ad31156a7acca592e598970fe86a52b3b5c7c2b86ba5837c352957d360df6b57d573f8e82f6b67f16baba2c1234925716ab14ba489155c3586b48d8cabcc6ff29316adc6c5995756cd617555d5e620d6afe2d1b56eb20ff1b091c58b33f97549448e2cd6abb1cde46a9)))
(k 8 12 0x9dc6cf32313b2068a159c1a76899b89b89d289a42f66e2bcb54ea252213b2bcdc1fca29d54c44b786bb189ed2531828415136b4963a0a5ad93a22ea7051051e5172311d4de624c51da4845c8e4b295884c445d2e4b2324622d29b580fd16a9116b7a59371d5c9232a63ca5216da4d346bb594d05cda6a329a5c7422d1b2d689a492926e4ed6e630564c7c316b5cfe925666e5fcbfcfc92c7e3a136a5564a088fda452ea216f67a0cfe52506631d5c8914c49c95f13fc69349fa76825b6631d029d2d6e4fd37afca59218a29725a8cfc4a60a13777a5ccc98894acc4d98a89c1cdc6291b5bb24a9a9e4c459977988e420a94ddd364c54f55e2e660d74b31e37892e9494e2eee9b146476a2ab9f84c7168b2e65b716ab29e06c51329c5d441578b52db6b3839baa6230d)))
(br 89
(br 128
(k 7 10 0x4a633770aec665296d1c96d6c2534513a94c651a4a56a1fd7f09d8c82370b19233473fd9d573313252ca955cbc465453384922c9b3b834a9b4b11655e9c7e18b852f76128a2aec7192b8a5a5cb1a362524927696b5112ab9789b0abbddcca696a55d84a2c668f37)
(br 134
(k 8 12 0xbac153ca3a7e2e69f4108fae682b528e1565d2de7e4fe9e52c16c5bd2d1a22d2f6b8fc6424d225a9334c4b4a673946c9993323f3d4893da0dac16a7158e96273632bf599bca5522b64e5192edac3dadc2836da585451b4b25e9e9360c14a4a329481fd479bc65560feab5291962977137a6b1424c656a2d434aac19eef052dc4dd562548982c64b98511f66e4663a594a4a33510ca89a7a35820d20d2c5bdad45a8a5d8d1b2927e1373f14b45cbee616b38e3ca592f7711a4e88b44cbe9e1fcdf8fc5a95c52ef72f9bc141f485252913381371a44cbc26a4b4f147b184ea526513639bd8574bf17373faad524bc4668a273198ecfc317199fd6c9794a63c99a5b779fd3c119a5efc7e3149fc64ae30aacca68e97cdd3311)
(k 8 11 0x7513a3ac7c1f6525068a2154baca643f93e5048b244854dd56112914baf42aed61d44d974f21e4abdae461577d156b5a465be2e7e4a40b69b3a9e44d8feab0754d96a05b4cd2d2e0ba6755cfece0ea2ed7d47097c7cfe9e2474b0ea5a85b22d2f6b8fc74297234c63a0b191cc491a6e4e814448af513374b94d29a9d5ac464a2f44b9454dcb948a644a84fd22994e8990b645a7e970ea795cc7409d92a357a25413ec0cdd1a3704bd6e8a48e6f3f4cc4632c5)))
(k 8 13 0x18252c15010a9868ac9930d11719948ac9f5310fa98a1646b903c96ab1988aeb24246b2998c89fd35191575172ea594b319332f1321328bc588bb9997ade0c2d6c22d4ada5e033b88b141ac449831982a022d4c916b0123a52cada2e47191524c51d15b2d88745c8e3277060c742759209d43b24fa22cb554c8e326b5c8c90c99ca323265f4b0b917349648b925c3dcfe336b0996491926297961c1b26965f26229b1d6489ba8b512e3318c88cd1445ae4ef2362c7c049d7e32c182860a6337948b5808a3ab30d47c505565a94f8cc2c14b5f51e825a8acda44c4f333306c7cfe320c125d03198fc757226628a991335b9ac64968974c44bcfc2e5029fc7e331d21a26602266324ec8da322f73b04ec96766f15258d1e6e634b831a5d470be4bddc9d91927f0d4cd6c4353221a492751b375ac458a9b))))
(k 0 0 0x0))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (redAt (p := 111) hr) (redAt (p := 139) (hq (140, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 129) (hq (130, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 129) (hq (130, 0) (by decide)))) (redAt (p := 97) (hq (98, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 103) (hq (104, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1.result

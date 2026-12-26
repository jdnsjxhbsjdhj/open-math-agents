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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1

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
theorem closed0 : ClosedState 112 238 (0x80008200000000000000000000000000, 0x20840280800000000000000000000000000) :=
  (br 125
(br 134
(br 133
(br 147
(k 8 13 0x9da289fc059aaf1260f2894faf44fca59e844d44f2bb15514b90a7d7a0cdb28cdaaa244feb6a5578bd085ae889a8a7576d10ea27d3a3253113e28b613a8c4ae75549a957a2025d6c73f19a4e9ec584ea1d53ea55782fcfc9fcc4909615ce5e1264f90f679ea95762ecb0a7d82cb08525a42a8c9f9b6af448a914b2168ae44b546165c6aa68a1864252d45202c2a5e1978d12d56ecb01b088f27ed73f1734d36890cf480d144b6964068b3115590d3466851dae033f448aaafecd3253117a5c993211466355590ca54a07633a4c8f1b64aa7d82ad)
(k 8 12 0x2ef57176872ae03adde9ebd56a5cb58adbb8ad21ece2e411265da50ebb12eadabcb4528bd2ed0e21c975c89f24c47aff5714fbbaae97568bb2ae4bab4bb982439774bae65b4b2b62e480972ad968b9172adab5779090119aad0ea2b6ab2117a32cc6c8465cb55b6717a06d65a4d5a4859b13d96d8ca9eec3de2d5f773b9212530109d2f8a95c996bb1964a6c65c8b932d776710106d65aee5a5564357438a2b34bd25296ae4948952e43892a5cd56422aab90cdb0c065aad4bcfc4c55a5c8bd0cd5088356abc58d7a297015c8679dd4f56a5eee2437f25c7705dcb542225215cda45fd4b90d342e4ad9697790cfeaf33))
(br 128
(br 147
(k 8 12 0xb713a66abc6aa84b90b2d2e52414bb20a6a94e7a5968aad0d516e9345843abc6aadc1dcb756a4ece4a484d653e19a27d96af27ab72e4f75b1725655e0a29a6ca0af6544b342babd2613acb0b2b3526ad2e433649d94da26a9d334f6afad836e34c39655aeb769175b2ae614359b5d15773f15a9682e4f6951264fab552151c4aef5f15756d525d6a3354ecc4ac894cdd3db18770d537d5d6b0aba8a77af8a4a04566ae8db195f060f33d4157619a50d944fb2c509976b0cbcf45e19b45279ec4dd4511a20d6e4fcf5421023357a9383ad82ee77c19bb3dd7c20b51bbcd666b3)
(br 150
(k 8 12 0x173674c466a623359f4317f5997215b6110544a156e50553ab94132eabd4e6241482cc45b85253adb153051454eb34eeb326a2d3454172e1b6b32e4c694a5eef3306dacd425c93d1125b851cd566a11b6b94e96529ea5a87290b96dd4d5a166a9097089b4b3d5a5dc3fc25675366cdca08ad948a35c9332ea12ead82da425ed2a0854b355e1974ceef05598a35cf24d20b0abee699d0459905175b2b355a284b5a86ad4495322256e54b0d0553695268b3f)
(k 8 12 0x2ba4153da2a7441454c6dddd43454eccc545420eead2cc15a59e159b53ab8c0ab467a6357024f2f5b448a967adc56eb2a68cdb295d4c4a6a6236ccd67ab6af378797336d05137afaa6cd15354cc54d9984d434d94a8d4d2a12a7717287b3859d460aa90c9509663255a1ec2ea0b5315737ac34115b3794655ccce34db6554b367f25175274ea5d4ad4293d28c42a4a8d2ee42933aaa76ba035946a156cde1329)))
(br 103
(br 153
(k 7 11 0x19b73bfa9ead0a0e3d5a772cc17ea659854e4aad3bedc8792618cb3418486fead4b8b343c2a536c9031a528325722adab4ef7719215b050ad829b6c127ecd92859aaa832ec3351292972ad9694f2cc3ba6ca7892a6ceead90d5c0ada9cb59a0774db245ee52ad6d94f192aaa6cc58b2495365c57fbbab6422e2aac867b37)
(k 8 11 0x66c952d16598ab225a92ab4b766d5c26e4a96d9c55c255822dd9b651b72987820d6656d94aa88316594ab6c6129b5a6e1edb2aaab8bb2cc84ab6c73d9697714a8914a29506112a55dacc3250f4a89752a6c849365ecadd5d262b3535eca9ab757578b2d4e5aad90cdc11e9b95c77599215c92d4648cd145caa624eb721161ab8acd953d96a536315e4789348490a542a6af253b86f3544aeec3a8ae6b4be355a0e6458b2ab63354d1e23e6e57145529255492110a57d9d72875d8a1092d5d5a0c192ab44864a4aaa53628490a6d5e770595484aaa53648572870484e6ad2855e2ae590ef77479210abab642774dcdd933f))
(br 93
(br 153
(k 7 11 0x8d598318795997d0649859e5c2e54a5f3f8295726305f97cfd0f5717a25b3d13f2f50806744dfcc68356adc438ad49856af456a4f46224a14f8830c69f59c9c88a525ecd62a72d9e97f183552f41d52549ab459893568a996c934da964337)
(br 158
(k 7 10 0x18d14932d4a59cb467522b48a9a942eace5a2ccc485edad5aa590cdcad95315e6e0bf5b2929b13a1f54acb43cfc578895e831a0c8288d354ba932bd5a2dc8d17a6354a79057bba5e5d5084fa3c25f3f4e97c27ca6d94b5cbd3a58d1a6d045a7eb62ef5b499b35dc4becf732ef633189fb5a95965342a5970506f4486f549742fa6e3548e121637075b057ddd23632b9e56727)
(br 173
(k 8 13 0x2b56f2124221f67438a0e5c56c856f2f25e346424987113b6b23c59d3a5f2d6b90244665f1b53a52b2d0f3f2a249612a584fc3e5e262aea94504a995d26ad13e4257a16e2bab5270f30a688a9abc2796e2ba4d5b5590cdc1668f45829a2c37aceae2d93f284a2a7f1913e1d3b2dd67ed12c2145a221f4d52c43e9a54e759627ea6cbf0228b6128b190be2eb3f3690559b46cbb3050d5d164f897a42bd0deaf59e0c6604eb2c5e9978d43cfc90acc658733c90e9fb580bc5f2ba2c033bae6caf3f0cb828659a2573ca7d2727)
(k 8 12 0x13148490890e6c2a6436724b8743cfc92a962cc44a82a9b04a5af6433711234552297312ce6a59d63091b4a434ba68d11422f45ca355e41a26b3272a28491a29b672cf2717b466cf3f4382b460a36eb3717a93a7e14a7f09b52b066f6b90987177596f627e6bb18529fcb293ec1aacdc5689fda521b28aac851a1e4874fc9e962bca7da42936753d4b212cf3f0bdb3a6f0f14a0b2a74a52febd4fc689ba7eab4b35ea794f52585292c14fece19390d544f96f0f9bdae5f29))))
(br 148
(k 8 14 0x60b24649d484c94242b360d543243d6352d1d485b29514264a2e4b3aaaf4ad9065c9372e5211060d6af5caa421f2fb498216e6b28e5a85b28bd243650855c860e5eaf1de6f2daa857d750992ab4ae8aaabcbd84856cbc56af44beba4deab11909b30b39b9fc878ad216ab2f96a9499a4a65890d6c56b042b582adc9c2b6b62b58333aa890cdc5ba4e242ad9bd6c13756b05b73387a4c5c9964fc5767e1b6c132d94b48cb446baa564860b6ca30b3519fc214d625ede111b3da6b73f1376dcccc684095b971acb2d6ed299c9ec659460ab7431829317a2a369b2a933326e4dc32f0b439793d326cf8c1a5cbcfe62458e6e93acc9b93750e5f69518ad25f6999cb6aa167b5899cc6eaa3059d7287a78b924c9f9398524c60cb66edb2925554db49490a6cbae9552d74996cbe1e9d)
(k 8 13 0x12f26a55457d765f19157388b1cdd0652c8c8deb34f8a94655b2d06f5265e224cb2cd3e0f6cb2f4baa9a534aeb3b1856e5ea6c66aa15ca19535b648b725ea92b6c90af97c655b272b64a8a4a46e219a898784aa7d0f5b8774d866adc49d2144af5a233430b045059a4c482cb582494c12b640a6ecd90925282aa95b2cb77bf95f54e4b21bc8831066724337b4a2427e4e514cfd6d064a9614c64a182cd878631250d7374b8ec36863448d10d66698d2e83bfaa55a0b76485bacc515425bb26631126e8795a16642dfc88cdc416fe9bda5122f462492b3105a89355ba7d0fa48a2acc9f43c41ab55212faaa0c5bc3cad5ccb42eb3dafa6a3455724c13f8336d1343a6868aaebfd7cabacb4d9894d0b397dcd3da4c9d3b33))))))
(br 130
(br 104
(k 8 12 0x3d93f715bc6c057addfd5a12ab7aac842be4210b19a38b51498da325fe427d4f84bc641b67b091332156ac4106adad66627b970875497e5e10a10f5b5acfe321674396f5b093ad90f3f02fa4c8321eae5bcce4215b3a996216934712644ade362ca4995e8313f55c9fd95275b15b909312bd5a1135d42b2e4ebb0aeaeab50a0abcda13248dad67278c80f6779e93d88ddc57a222bd11b8a92b751c2c3419f8504db3f2cd5e514b365c9e3701)
(br 89
(br 147
(k 6 10 0x2333d25a5158d19b25ad88f4b68e9ac0456e4a4e6429f890dfc486b69997cb62d2123259aa435b3ba5a15b6951d2165ac415b69515216586f0899ea9420d0137ab55ebb)
(br 91
(k 6 9 0x4e52d2d62027b88d6c4e62258cbc4959a4865a2929d2ee9ac06233301229cd26672507799c856246458cd6033b)
(br 75
(k 6 12 0x13f2bd1b28b111314f6233328e4ee7e4fc4fe774792826e8e0a9e5c5f4ecc6ef3319a44899cf4b4a667d4ecfe22293331fc18e7ea9eee370116b9f90127e92d1e765ad214965a40499ddceeb1)
(k 8 12 0x1015bc98a3290b3c27ab133ee280c6c12db8cf4624af9ec0636275630ea4c53d4ec06233325a0feb7c652d8089dc045953b3a89158c945891116b88a77392772580d6c4e6325945252256d6e422445c5236356e4acf9f82a67f4fdc4a9ce49287b9eac44b443a984b53f6f3f806f4ed24f6a9ce6b7018dd9c9f8276724e562699d99619b3313e1fc5b58cec1b71a23d6a226672d32e4a3344eda5331395a6a64cd69a4cb44fa022b576cb8d89dcc4389133d0d544aec4e93311f3f6ab3c54c26a7d6a0de9d6ac06222449f25a9ddfc9f9768f08f9f834a3e7665c64668b4d265a04e8cd1f5365c6c4ee6219626a3e7a053bf8b5479f5760b0a3e7e09926a7e6ab580c44af47))))
(br 86
(k 8 12 0x2034524caf09dad6031916b2527a24c5167aaf808bb0af4b8a0a73573bb3c9384f99a6d09babb3cee126cd4bc064aa923233c8ca74b59c8a58481775b3aa7b1b06d2f2809a5414989fd059f255488ca74b113f8cc053f3519e1835907760ce427e9366c045a842a3c2151e97ab854cef5799b3e4adb08b9399615b54a3292d944988f0d24a92554a5cadada2a6adc95521b454abd2a77b2cfd9e24c5895749d3c968968ef772cb27be8b19d89f20c52a556f310fa33d5e13eb749cbcaea66d5d275517f0ef5f5b94d09f09a7749d6e4e2c43ba4c15c7749b6c1376598a7ea9abc966721)
(k 8 14 0x9cac424cb1929018cad4528bb4c4a55a86d2c4a48b54ce4abb16a589267716210b494045ac9576879fa7c9f82d65a9ecfe620bb3ea745dcbe921019fcf44f6fa4b867b2444aee8e4fecf498d93133c51d4a4b6634903696d3e378bb33d1e122cf1262559f573b81f49580ad43e84980b244492d25e34ef4fabb438af3052f3f92aa4304b598a323049fc04266c95495ecf92b6c9f84893eb12eea25dc2ee7e6d92e19e58a54ef5799c84928b4d1e362d219552bb23227e4e98851a7c84a729552ac66a18256d122e6589f48952aee42cb))))
(br 144
(br 102
(k 8 13 0xb2a6b5b535552b69e92e56c3bddd6ead0d12b6665541d5a259ce44ed2d3b8b305e8b658892f297212a549ab67ab127688aaa12319256724fc5e68293236af145504b18cced332aa9da325dd2d8dcf43b93749853c7749adc49552978dd955acf17a5483bc3d6214d87af5464e55e1262bd33570a557ce45a95f4d6883794d84e5cb291296a4b7f0c1096a0e969dd3526670939f81654aa25274dbb8516e33f212ad8b19fa2441b3eae7705351277519575cd7f15b41d9c4595cb399c49441d55127749892a24449dcaa9659ecfd5f271262bc8e1851d90693a781bd2b3f3ba5d5b0b)
(br 94
(k 8 12 0x2aa894fac49baec3068a52a628cb2c10f0b87ae45ba62162c6a8b4f556524ed4b2cf454c44b92f94d5616ad04f9b4aab465243d752b5624649884dcf29f24566d1119ad869594b194ab57735065e5d122630fb985999459a2432a3249c58a1d1203393c656649d3726ab756d6d7699933089a6c9c2ba9fad90fa68d0ab745059f066744d355b092b649e62b185c94858ada95762babac2d5a1a30b0fa56c516368929b27658ba9d5a2bb192232931765dc9758c6e6a2ec56d530b17794c6e8a0c2c9097adaa45d96259e7693c26eaadc6843092a253eb10899288927c44aa4ca46d4abb0fa4884dd122b9f576b315264898a5aa932616049d6e4a6d8cab6e2049b46ef294fd191064a8fa2d35b2552632444a455a55c870a31e48624d632765c2eab3d)
(br 90
(k 7 11 0xd24795e232692a526ad13767acc5690b55d2642d5e2cc4ed9e9e92785ab772592c49b89f9dd62445769b07f4cd364f4b9345764649515eb909957ab59e2553712a8717799a7e989dc9985f5d911aaa72d11293699ead49cd49490f58843a6e9f5d91926ebb5988715e204b33aa1ecf2a25296621d52bb5c92908136966bb11e2a436eca949a52643d1acf09f9dece2ee77abc2d5b2d)
(k 8 13 0x85cb444c445d973328616b6cf4cd122c53924e9baee7ab312721d1227c9ba36bb9e92f055329674a84f6b64f6e6654fc9e16cb12e438c92c48da6ebb9e85993f1199a6c578b716e8b4989be055716659c2cd63578ccecb383691e95ab893878afade37656789323249f1a9cb2c528a95792727ea949aec8d95731b099db3e7a9983bd9c4b88b254459be7619ebf9933b8484ed9e7758d5c2269a56d739884fb2d4a0969360c9e161133729f1b1679dc64426a65c6773d16e295654c53dbbccc0b2984a29b6378d43e9e28b4f9e94f1833704fdae6f09aaca4b5a7e4f4db23c77bb93b1774b0cb9f9dece0c3551268b36c4cc8f92aaa9719677abc2e5aad))))
(br 140
(br 94
(br 133
(k 7 9 0x42d34c1a3c9429b659e94d4ec25cadad83695a4da6d1e4b09049ca45a84bb36b72f9ecfc15a9759e8e13f472965368eadae843d7250cbc5c94347a494517d490bbab887a3b2ca3ae4a29822e54536ab67f2d)
(br 148
(k 7 11 0xc4b1f3f28e9fcd49fb04aa93f2cd6a2766a28f1b4fe4b5d0a34f8a32376527e6a2c73f59443a7e7b450b4ac51221e292cba2a249728a1d48351acd3a0710e2834eacd6a26aad25eb315a2ed676d52458aca9aae4da1c4a2d24ad28aae945a4b2d832d)
(k 8 12 0x59cbc2d25aa7c91b888925c1bc9fb5ace8f1b05ada6e21aab3536921c42ce5e38e26bb270a16a8aaa8f2f489920dacb0ee51ce251d2ab34fcfc968f232ed22d416a71b4cb5094f8b8c952226ac6c255a11cb328c4fd7f2ba4c1664b14c968968b2389122c4b6ba9fe5c449837f2ba7c65848a7d12870e391e7e49535848411d65a97a3ac49395a109a4cbd3f9291b0cb43cfe6a594d5135a59e41129f65a1c4583b4997f27e4708f274f896b2d0eb10dba7cae43887a7887b3cbe8e4b444887b38979b4895b8aea24b5ace8f1b15bb3850a24b3a49694c41c4f2b3aec9c4f9aa4bc2391f472b85a9e496ac64e162cb43cfe7abb)))
(br 102
(k 8 12 0x93126d556b3c19ec90f643c055e25d0f14792c05622d69725b471124fd2f010774995e4b52f0b28e505261dd5e4b41ae9e2bc8e47cfd2ecf56b6c5256e4e428e7e32eba4fe6aad1253b83f9dd969113b3f9252852f47588a2cec589556ac9c92b6c88893d6c93aae573d8272593ad549eb549da8f2558cfe02273491633529ea3c6c59cd21a51e4b4404d28f2b8276cdd6c675713a2ba7b48d9cef3f67acc4b83d9d4ad2cc4d55a0f69915e973aac67a09dd168258ce4a296727809392733f13957d3616d1)
(br 106
(k 7 10 0x28eb112a58c2458b04588a14b65e2c52f8d9012ee4e9d0b10db015a8b10da5896a875d8a11dc4e445cb68eb115711f472baec3784f3991e2b9392b4eecf13d13d39a76720aea3111b8cf56b0159cfc1b56a2c5422c55a043d9e799c95ab72e52a2ec514b3d5e02968b3c04b19ccec59e8f1b0809dd9e13a5ad5eb623d67a3cfd6735)
(k 8 13 0x182b11829f16225eb384cd44ec2c7069360b6c51a5e494404b8c94da75588b5d1cb10ee59a8d3e25c5189fc0562b39a825d5e27f01599275c9b4c16dcb449c599822e33d51488d74da755353e1266099e4ee7e27b654ee734749db651c1dd46ad0404eeb136a849782bc0546b309b588a3a4c36a84b9858b328456a4d9edb9688084e602d1ad8575dcfc2c52a2dd0f13a5dd3440456d9d264388f59e8f3f4f9b44fc87ca43bc05261633f4a415dcdd5e7f01ad9ec11bbaa84569393dd94b14ab3cb2a7e9784fa5e5b1a44795e8e46d3f3bace6ab5))))
(br 136
(br 94
(k 8 14 0x4252215b849b4a3aa46494291a2cf49e8874f84fef699d1c65c3e5f2529aad8b0d1e8a4f4a89129e96128b3da995c4b8911e512d516aa8a7ee23349f6886893f50d1d0f044d1d4268a346084d68f5b509469f94a4c09fd25425cdcc27d499ab466625a6a896d1596891474182d52d2204554d1592a109f25ede28b2949b467a9d13f4bd2d9ea6207784a5f6705987d1e4a263454b44c533a292f849632134796cf496b724b6c210e449474bd6d4d84c9542044aa49db8cb57216a9992f84cf5a30b0534f4fa19ca3a1d12494b0cbc3c89fa3e8e9bcf5662254b12d0f33525a41b092544cbc3247911f47193372b9314dcce27d6f3d5089f09d2fcbc99821e7e49a28bc89dae9e56a84cf5a2bb)
(br 102
(k 7 11 0x27f0112619ec92721ae4b0157867a3c6725c8093f4993a405255246acd59e7713a4992e2350b274939f87724c579927b67cf552a1054a3454a727d9e89d236a12661ed2325678c3cf45cd61a29779eccc4f6722d4750ea7754cb499867aa67f2580acca394928b3d4e94516a2d48da2ce6022733d42e5ed1)
(br 106
(k 6 9 0x4fcf21c4a543aec5aa84292bb4481ed2624d9f3d0f2a4add422725752d5da6c895caa49289d0893a976a90b54ce36799e827c9a50cf44f53a4dd3ebb97820d4244cf44f53a92c0546b3)
(k 8 12 0x27abb0875dcfc9b8895c8cf02fa1e5ebb4daa426ea99e84dd77093c946b327a5d821e50a4e6f336d83c90e9b36c51c772021c6525c876ba27b0136accbe880a6eba2343bd84a1157b9945a9a6e7aa99f8990ee9b1772f0ee126773697210ebb10ea2c053621ca14f840553454bc4f82bdc4264af4580a8d673f27a6787d2753620d251714988367cdd424c50b10657b3d72db968295527d2622eb314fc044f4f21ed0e274cf6d8bb2c32d13f94aa33d54a8413143aed3610e9b33db6b927a4f67e99852aee5e27a8f25e47a38b0cb66e1b6cf0bbccd47013bacc4f6524bd3d10e4bd3d9897c9eacd768095b0a236d3d24ca49e81d136ba4ced29c9e45290eb94eb466ab5))))
(br 132
(br 94
(k 8 12 0x26aa112e52b444f66a4693ead2ce14556cf43c8b346c96ba89042b46522b71b15b2959a5a2538515d56a52c11225761e166892b68e2450f94d6e4a4d49515bba95b9289f0adadace4f6313e5a48da4b5b4b8ad0ad494ea9724a9f59d1e7ab10fa4f49e93d9a9e54228a48cf55a24aad6093d12f43a6e43e4f250b79294d29aadc9692a127a25b25a9ab4d14482c52f2bc6c58ed209f58ded4592cdc124f225f3d2c5232759aec1432d095449631a256d74b1a8f4952cf64e1a214aadaecf65221c58ceeabcec9e889a692da4c9cb992e28e930d627e8e89153a3a5eb643c9e9224bcdb4954e9aa1097d158260eb64be9a0ef6712a58d5c58ab747a9ab64b0b)
(k 8 13 0x12726c14758d3ea19e85253ebb4dcd4588c12c536db14727a65a440cbaed8d479ea7d624f44889ba84feb15d8750509fe764dd7648ac59eb302c53eb6ca42cd4658c066a07f0d291ba93725a18dc4154fe48d74ae36ac44b8b12554a678a30a1368a1baac5673592ab436e5a4f4688ad11eb367cd63615b35166116a5688d156cf40932bd4ab3cf5a30b166584574eab368c064e0cf9aaa4325015789340562db28e15a9b9fc9bd5d9e2c4b3a3455e7611f579bd4e02b392b342ec24cbb2c68e80ab66a4bc7713b808b12ee93272764b41e6033ba98bba4c9566d5))
(k 8 12 0x16725e7ead0ad16b3b86d2becb3d145659455696b2d27a16aa356a7e7e077aeabd3f68c9c99898ccd5b250a92624dc7724d9f2d09b9a55a2c424d1267ab64acd6d8d509d6a84fd645cd3f755acc45a849a5449b6d5acf9ac3c12936d956a2d5aa4cca9d14cf0ad93a7a1dd532eb651539eab44994265b364b3f548a912ab503b9ed3a1e56ad512e3b8bbace773d89749d5e18d96cd28a274b59e93d668b130eb3dce4a335964e4a3ad436ac4514b554b365b530226b667d159b4959939127b99499cd142d545ac897292b79997d9ccf5a31b)))))))
(br 113
(br 94
(br 152
(br 144
(k 8 14 0x17347162a9061a6d543e8c9228589c4ca1c55345147324faba82a2833eb2e9ab50713694db895b9c84f922cb2324b616833464590b6594d4e6b67d11748ae496aea264da1424e4fb5b3c996aa1329c9f410d069c9c428506649b4858419f4a1ad8a165a444c9526513248851dac508e2cb0bee8d655ce175ba385dd42919c9568b3d0f25344f565cad842e53265aa8575ac745866e419475c850d6c2aab9a5a4461e8e2c2c5ab7559f9392a3552cf47a5a0e1616550ad45d8ada3c1c67a83a3aa632d5137a39555e547a98a9a761b444ad4b19bd9427c9cac66f5b81947089aad84938a799c9fa3ac61725)
(br 156
(br 90
(k 6 13 0x68c745d02249db785d146cb17928add7e1a8e91d9786eb2b1da59e41f6a24e90b275421431713e42d070d474c2a32161132507749b762e1f63ab1)
(br 72
(k 8 13 0x65c5c32d5b50c445bd5d5f6222c455f173d8bb745d54b508b5c2d4b32c50aab5b9e94b10e58b742b67daa95b08885eee2ce8d426ecf4ab4521a175ad8add14e2a114b45b767a4354b0b25d4e25548bdd5433d3c8a5c341c5922b65952d433d071558389346165b750e3749e992475ba7151a94144fa1451228b5530227b11aa8ecd185dbba968ba0d4245cba862efa559ec45bad508bac6ea48d5f1124e9645d44add07d6eac6b325)
(k 8 13 0x584dd2c4495ba0fe5a29441b54aa21c8310ec92dd5c4393d4193dae8a59acb127a2973d3596255bb8a9cbc48eee56f0f3d2d89914b3594b43a0c4b450afcf6224f62f3302ba3ce2194fa015d4b3d38a3d921975313d888695162f6b52c6365aa5c2d06a32ce35622868d12248ba1aa12f6a5df444865225921a487508968a20c689428706b2ed0e250d658892d7cabd2d0e3799822e7a5d0890d2a15b9ac5584b4f82c93542873f8651c41a48343a85469d23a23b5f48e7a56d750cb8b8cb56ca32b7578895412c7f8889f8bb76aa59488d54636970d083bac741c6bac695db2818d76aa6348bcceeb3d528999466527451dd4b29124e9ba0cf175886ed94baac49d12d664a79)))
(br 150
(k 8 13 0x176d50fe99a14274622754354d1415283a397607d54a15921b1368c2a110ac913e5d8a2b2d92a92ecf4544e25c9234ed4b018d2d1250d141137192a7a21b5751e9733172509fd3a13ab9065a29aa891722aa6068a6535513670a55ccf4da0bb2d9234ed4b1bd5c0de963268745125b8a2e9e90da5ccd528709e8c54a1850a5096b22c872a49b887b392e8e1a5432228cdc53e2163a1729d2a45c8e35107143852ce2a94181a6d6831c432d6518ae50a4b2ca2e53a17250a770232cb91c6a27f64a8c2ab934991913b8ba3265e23471253296a2244f42d553e146658a35ca163a21c852a217c8754a2576b1)
(br 162
(k 8 12 0x18122e8c80c67b1941d1ccd9aa2c45880702a8aec0ba1899702a8b2427add4c955232cb5882fb3d8cd1c4f489aa89e9b4a3a3e646228d2f1065d993274cf023258d1196ed1c8ca2f55a8a1442e4e13ac95192558ad42862224c8cddd29142bb91994a7c4f4d642d0e0692ba7c8751a0e8e07a44c44b528428f4b56e4f195d9652744ec9423cfa528659c50a56c88a0ccb3d64aa442eea588a1c5c51ed7199ea5e5dc51c9eddd424f5931127b179994956c25b3b9b125439462e72f2b73dceb24ad8a5dcd5b47b2f4711252e1a5252526617719392517d2b647acf19a3897c4517aacf60691)
(k 8 12 0x14b252518b751e3a8bccc928c986851a0c659de3b3f0bb86c9c63448aee5ba4f719e93307925e39cdb242b33388a1771928b5a96a322f03092cdf23338e8b0b74b094d3ec748ea4e4951d81db49f94b4fe3b195a91931b1723220c895d96510b41c95932727a3257192a2f3354d741ab558c93d8ba1a05be46ea852941c5462c445e86a342a44a583bb2d0a4cad63a1559ec5c6e955173913750a065b2e453a5ac76665d42d61b8d325479388bcf4554a548c760751)))))
(br 163
(br 140
(br 150
(k 8 13 0x29608bb6ac6d7790891968720ef259dcc4f90b43e2c4fd0c13e878584396aac89fc1ac4b5a172f4848f97094d8e7630779a5822d3f632f34bb5cdc15e060b52be7c15ef34b4f93b49d4b438af28ca18b12c82595cfa9f218bcaab4b2868b45d03c988bced9f7f064caf03bf84494228583552968194b9fde4b3b993f27e59cec486ae9fc2f16a1a3cb58c6edd8b9d8a917254c441671a20c6da5a844ab0412e968585c9b67623d495522e1733b42d0ea32b25cc8459844c4507451e96914b90b54c48c9dfe43652d68891141d14e367)
(k 8 11 0xa1a965167b29095a281ad5e932969f6e827e23459ecdc18b519255167a8f2b8a8abc58a9647b3c1aa9f97da4ae9a1a2cf48f3f166578bb56f2e2b6226968b0a324e7717bf8acced4b0bb9dacc60eb6a5a2d1f2702a4d275d4875ac86d5c95b2e4519732faa8a9284609f495a2891051916cab911e2fa8311e41822a0d23890fa54e86d65dd5dbfd167a2baaaac5610de1f5620fab1c182be0d675b2b62cd620f2b3b0cee4b21))
(br 146
(k 8 11 0xa30c8ac6729fdeca994f23e66bb2861f67ecb090cdc2257727a988f998aac847b8aaac643370b3b9c9eb61ba272aa5fc516b7373e8c5b3abb47a7c9682b9befe9b83caed1eb39dc44087bfd5c4de737b32e8650c7d28d8b2aa556febb19343a6ecba9973242aa9552ce5b7f0b358643379dc5c9ca424f5394851e2725fe5b3d25b212f66b0659692d9e96190a3f164bc8b54c10d1f21116374590fab14fcb6f22feb12c221c6758c86ab0b)
(k 8 14 0x4a45192d459394b5971d0bfd2eaa968b0c8427caca2e72dd27619645a7ed72d8b845ea22e4e590d54244e5aa9a345083a588b28d72554856ecb6220b1c1ce5210d2acd5e45dac286bda4d625e5434fb2c908952e65b4b8ecdcada96514b99d8ad93fc5ce40f35d15d489613cd54fa2a44f89f47d6c58886cb0512446d41a8495a28bfabd7321858bf8a14fe0c4dd42516cf5350c2cf21a9e2c22cde4868aa182437f41a7c486fe8b81dac5d5b1589452e6433b8b85cd37a298d2d7459ccbc306a56590b4ed2fab93b2169bdc52f518852a454a868b2d1553e9373252d123552ea13e733689c91522a1a28455cc86222873948490e2c4dca35a6721bcbfc0e42169555162aa9f65c0e8b6b52e3b3d)))
(br 174
(br 140
(k 8 14 0x4bd271652d64eb8a44588a313742cabb8ad67e9f24e49d21b284cc86aa48d270b19549948923247b142b451131321a2cf45b4651567d2d7455567e165166b5b18acd9686ab0b3b1aecc5951596874b93c744f48baae8ed66865653d9b9171629ee2c2de5f5b9f88ee0c649835963aab13fc1a7a5192f60cbb5ad8c50cb397d6e4e55c97d6e43252ae304fe4a54630438921a6982651513889d5887d60a16ca2965456958a1455b06aa1812a5476319b32e5f432ab0b928534828913ac1112b15acb409f3e9739f3f93727cc9518bb58c33f633f83ea7cc951d442167a27cfb71389594bd8214591cf45c955b48931f56b2f689274bc64cde4315)
(br 146
(br 133
(k 7 10 0x4853e1213ce2e727d14f9dd545c4b1de4a288da7d565eb70bfd5672485795554f00efad3eac6738b9d8b8de4cba9f5597d5c2c9126e95f5cd1e2449e93d648a9e8e728f0a9ce6425967a7dc58b10dd48d8c51b26f327)
(k 8 13 0x157162bccbc9eaf207d4fdc457ce5633713e5c86f15597d8512608b9294d1ac22b6a997355c4cbda20f260c9cf70bb93891aec860f371304b3a312f6889dc9c1e4fb9d2b38b0f75dacee28513e729776138c5449f161eeb340c2c4f759eac919593de669bdec5656e50d75939ef8b559271594796671059dce4ed15d9971d145b1aa6ad8f71123598babaec30a895b9eeab999553dc1ef55c5d5e760f799aac28a89a9aec54e66a2d6c5c4e5c58559f45dae28f2cee73b93c44246a1a7d125c82c606890914493f50cfa9f054caeb148acf162c4b2ab27ba428927a90ae4244d6b3558b3153cb95f58ca2d4efe895d89ce2d3f4dc2735fc5c8c0c1c5ce4fa126b128eab53206c898231681c74517073958d0d961ca3ede4b31ef551ca2ace509315ce4fa16339598c1ac6ab8b182272686ab5758d0cb1cde7717))
(k 8 14 0x25a2452d908bd94751099aac862a5ed6b122658f7486f7795563ab91553c939589532d545024cb2851e6ab698ab4419d59e72b18bb74122185527436560c0ce9155ccd62dd8b9512a2b915514a2ad72c997b462a2c42748558e641fc45a96a34ed4442a44b0a965cc526ca5ad2e4e29679272b19bb463b430a94b6163169112daa8919c89159ac62e123394b62210a72a640ecab4f9ca7922e90a229111122aaac86b62a4c9244be44515121ab93993c2ce28f0ae45c22eb7519aed64448bada962ab114b4b39a3aac849c921b2c9e16830790e29113958cb62e88842a7c2d2714453e798a80213ce54ab55048d54aa32d141e53f1590b2cfa091aa9cb170648a2a3a88c990c54aa992243671559dc5d2f65c45722d291a530b2ab110584aa99546aa5459202cd565e85246b89c6d23cc55a33d)))
(br 53
(br 185
(br 133
(k 5 8 0x5dcc955451465b3aaf2d24a4967a2cb3db1c9c8182dece81a0ec640c5bd9eaa1675baad932f)
(br 181
(k 7 10 0xf7978abaae2f3d23a4365e0c98cde488d9e6f4b2320c955947159790d09fa8d93199695122a96a8c4fe6f458ed0c3262a0a31deee8bd963a45c8a8c4516ee8bd94f79e8e5455171725e4dd4f6ca7bc766e55c3063ab7106544914a91d0beab9ec5e1b33)
(k 8 13 0x16e839fd2c16e832f687998086e8d3a5f9385661ab3c9ca943aec4c9922ec86ccd2f438a941adc177278695525ebb8c9554363aafa598caa93f22ea38e93711d3bcfec612327155418aacbd23191225c64e97c442ff0d0ef8f93a6e1465f244b4d8c5ba0e7f1da5a4c45c5b9ef1d9f93f048d257f86cf64e0db154343761aaf27f1d978456ce59eacb39ef7b9b82444767a5f8bcfd2f0489b4ce57cde063dc86cbc4767f271814fef2446cf37a59172cd4b044d854dbc91d38dec0b78eaccb29ef17d59653dd4fc5cf43dc7bdee225d4e50f7bdd163b250a1117a8a452a12a5f23bab9e859e6e5e5ee970d999171252a2b8c9e1a1b493d263291097cfd2d8c8b399c878a821e67158bb2401ea3666b336f3f5b860adc679b9654fe4e10e2cd0a910f2a89a3158bc7686ab)))
(br 229
(br 155
(k 8 11 0x13948c4e6ef3308ace6d3432724cc8aa4bad3c94994d8c9189499d2659d21292091627ba423d0a2c7562909c5577b0c611db1ac4b192267498370da3ca526755b2c326328e8a113d48a72d5396223967e94d2c0b1b19dcb199c7e2b845d42c91331d11522ac9509dc8b8739fb56835b945122246958ede49cd9d5e167a2d25110951b890b256e2322a5152a224956e8e545572192b719d423d12d4852a50d498a86316f3f2f6b1c5e8a71558456877b0ae4745f0f71e9dc9623b59dbccca189eda48acce9213dafe8c1fe3baf2bc3749a77a2d8d676b)
(br 161
(k 7 11 0x92895a8c642aca4d2e4f0d2ce5a4b4d2e4e59ca8c9e3254494d162f63048a4b29869778a8a2aa491099bdc8c5ae675f22a274b22a49d3a8d51bb2548da62f39097c5519b392d495191562ad0b155b865d573322a67e7b230ab68c962ec9394518cba2a662744f4ee990e2a3091a356612a5f9faac9fd2d6e16e9faaca8961a28a2e0e474b9385896b4e95948d148a8649bb6ba2d7e2f1d)
(br 158
(k 7 12 0xb19633bcfd333dc2445fb5811c5f55dac3bd7e4699c5c47a66b195f58e166bd0da5c9c9c9232bf6393845d576f03f9576f8b83ba2e55da6ef6b9984716e519dc2acb7238b728ceeb906f2391e23ca324cee9124abba4e207398b9ee5f9fe2c28b23157639385151d116c7a461b27a5dfc9fb1610d55a1727145968ab42ed32fb1886c9c96c2e9767)
(k 8 13 0x93a8c09d9ca84c1baa5452e72d525ea594b5492f5dd2760d149c92fb48cbccebe2b22df9797d16465fd27a5d8493927246244ee95baab252c52e4e8f12d183754a9aa49d77a297f462c60bb45d169727bf92f27f2316b4a96b97ccf2f49192149b4c9d3fb192d17727a5d9c2936393851551bf929b3c9e96167b1d354b97862e3b514852d090dae2e93b2e58ecf4517634656692b3add93159fc642ee665245ee2f454cc9ca6727af92f133a698b5fe9327b18b4a477b197a3129b190358e9aafe2e7f25))))
(br 196
(br 161
(k 7 11 0x4543c86e96958d15531722a22e9da29294542853a3cc5caa5925a0a397cb63209eaae670d4962e28c2150e5caae2ac93942f7459289512ad515f9e963259c842925a4d16329122e2cc46a8f06068d16969d122a34988ca8d3316651cdc0de9528b3d59951245471709d28d1a63cb927a734caded604b5985dd464b9fadc2977b38cdc1478b9fc9c2753945551ac8b5d54516ff5f9ec5d571d)
(br 165
(k 6 8 0x27e7ba4f1d1554e6521936790a4f0b0b5d1459da196d56224b63b370955a63aa28a6cf6425549bd14d5145188929d089889628512a49d0e3eb065b19)
(br 153
(k 7 13 0x19b12c4348eaef3dc5af6630be3dd661672f86886add8f12708d25ade3a7287f48acc5fe7a5253d9bc5f561733d11da6a9f250e59ea4b2d31e4f61b55c59a73dd0d4def6ab0b79791d2e52d2af551558e945bb9ee172b71492a38f51d14d59ab869775171eab8bdfe7a2c25669223b654e67a710915995e5195e6f6b)
(k 8 11 0x26eab13718d164f53f4dd56cb04889138aae6f7b07bcbc17d561392fe8c55d9eaf179edac5571623291146c93b825672832d6c95b8b4ce44fd6ec927e4b6af552ae1073f5bdae5e1a3af95f4ff173993c2c5465a254a39f8a48959cd5c41a8e4e5554f27f679783de9f2f23a1638b8b9ef3f12d5193f536d3279285fe8b2d293274bc5e6b2978ee07751e0d59c5848947835672e456cf3f8c86745cacacc2ae060ab13a7f952ab25ddb2c6488bce5224956245d15b3dec1bb3911788cb4b0c54b1c1919474a4895bc917aacb6b2122b397dae6f63))))
(br 207
(br 155
(k 6 11 0x5de2e59ccc8ed0c59a2f232ee1ca7f59d8c476aa92aee50d63d5b2c444aaac76150c231218e8234feb98a8f45163a715587bd152145dec15e23c0c5eeaba3c193329a49e236715e2bc0eef4b)
(k 8 14 0x43aeeaf499181494e98f462eecf45a5c9c2db231834915791d2d932d296316954bcabd2eaa22e91a552f2ff4ba4ccc4b696919450bfacf455da3b4b93891ad79797c6497a6648d33a490b1335ddfc48d7685af797a2c9445d2fb596b55c93d2ca5ebc8e2ae9398d0347891dad4b3b9333dc2436b99d5c96aae0b33bdae671711da5c9f1624e81d2cb594b16e8bdad2a1498bdae8a2dc5baccd5ad71755ccefe21b4b0bba5c9ecf3d26625b5704cec2a18ac5c5160691aa88bccc292c186a332d0775b94628d962dd0345d5715649ca1fc99dad7b1660ff235852d12d59cced7b702a391a5cccef7712a4f4b5aab33a28ab0b9b0865cf5a3558ac5c45d56584478b9524ef65a5c9e3b43))
(br 155
(k 7 11 0x58c4cec6710beb3c9c8185563b95496c62068ad8f56cb092d54aac0c92d8d431218e9c55660d6348d177b0f723b45bd8375471d9f8a14fc1831d9fd16464643068b1d0b49a542608a2a0d1db0c56c60915995e11534a85465711dac8a1185d2ace7a7199dac4beaa5e4a6a7a913263239490d562208b4ad563b4b)
(br 161
(k 7 11 0x1576909559ee34b93854569b1c9e324955124b45092e868b558ba44b38a5cb5191563050b155b82eb0d55cce2ec939452e662e4bad442ef15a89c452d2ac15b89d11955523452ab158b92328a96a46ab051e0e8a9fd2e4f1d)
(br 158
(k 8 13 0x9f9ab5af6eb73dc2d34f247498aa427b95f072c8e7f6b8b90d1775f217639385dcfd632c699eac9f877b1c2cb4a2a58e8b6bbbe8c474bb5ae661665acef33bb9ee086b1eab31f45b5cce2e42c5da17630b0c8d0dc7d2e4f7f091dd451dae7e9985a69f3f22b3311d9f96b999deee7b8b58e591cfc31f6f5583f98f55e96d7338b95f216122b34fd576311dbaa9b4b93e2caa917b584b583aacfd27858869555a62b2f21a85c9ec628a96a430b17f86c9e9767)
(k 7 11 0xb1cbc51646b1967a5cb42ed1d5b9238bcfc4754652e8a0bb97c8cba98f23f474b58e9260c5dd2c2936948d8ecf2711728a48d254f4a8b7ad65aeab971574f9795553ca7ddd27a5ccca494965e5e5dc2c38328b79d1c9e9652d6b2b297d8c29b79a2c7452d6e8bd54485155569b8b159b1a5e58ec3979fc6499a8a4cd92266895da167b85ed8bb1cfe2e1594be9a1692fe2c3df1797a4d8e4f25))))))))
(br 185
(br 9
(k 8 12 0x854f9bc3ba8cbf8f72f893a44ae3944f9f450a44ee931662bcb3c18afa993f55526122b3122af0a1489ca939d96c6490e5552d2a72727b2f4183b8939dcc69125e835787d55c9688521c21ade5e834f80fb250a143c364e9112f5ba7c50a5a9d89f97d55270b10e24a27aa48a8d1a28494fb21549374fd214898d3e083a99dc4ecee9f10626e83a9a765721d460bf1711d5a8a3489dcbba2e9bc549ba2f2d1423e8a11227d589574de972149b2c4764e23cb627c8f31848a8423868a44691d9f49323cce07d58947173dcde24cbda068b96c3892a53cfa2e48e24ec927d034790d0eab1278a91516e93a563a21c49d1e712767b859aa68f93c551d9292f21cb70b39dc9e3206341adc245064782b2915ba0d2b270a9292294a9a2d4e4e1066399a1e1abb)
(br 20
(br 93
(k 7 10 0x52c543451f1d25e7b88f11eb393827d1e870b397a962249d338ec941675993841aaab3964b397843d9c4490e3051f279dc64b3841a1eae28a878a82d506b79f852a3ab7998834f416d152d5062acaf479e4950a931a1e4f0d)
(k 8 13 0x253ea329f06f4facc12a9f3ba8c3dc7d465174fa4c97a662dd927288cc5d4306f0a55c9428751b24e59d96c1dd2612a8f6493d0ca9da5f2d097a972db38bcaab2fab98d3e5544493d24265b389fabcb45b93db1c9c59eaa5792140d6e21c96a42b74fcbd070b048552c9474c6418b506d529255a93fb1a0c589375ac752645450cb445ea6b1a0c3b890c5cde22e8323cae16d0ec95192529454d1421cb142883295532d10e4f5253ec853ecb25e2426f8b881a2f154850e2544a8fa9323c819434ce2e878e84f2544964e2792a8f11ea309e1159da664f22b1725f032d9450898ba064f463b721a1d927286f1ee6310a57843079478ac3b3e99c5144492b2121a1d3eab))
(br 31
(k 7 11 0x5dd57306c939493a5e4b52faa893a0d930b01073f2563b538b8839b84b5438bd5424b3f50e2e9bc7526cb24e5b90e2c727126b721cb224cce72825447939bc2af4381a1d92ab08ea42b7418f7978434c6b721e660ba5aa0c54c634184397d2b0d2864ebb)
(k 8 12 0x6588710ec955557151962c42450f490b558b7421e66514b593b45571d162394b9909455e496d9e22344b19cb6109f519ef498a87d25a3eb2cb309365957438ecdc554938dd24858a173210ed1445231da286e963172c6aac465a196a30ab4ccf27109f4c97311322888999e44ccf201b08ac9e4b2a10a1a285d9569f99b462a2ac3e8ab50ebce50cb8b917d994f5de17551274796626ecb0e2ab3ec76433d05150f15978b588ea54c6bb16e8baae661224cc91bab051521651887558a9e0cacdfd9b5d85dd2e3b45938644e2a90dd52eb22a622a196c3449e3a1569fcdc4ed768ec9e8a192b1cdc5dc9e2a52cd51ab8104fcf4ba297575150e5e49e994a5e0d4711176aa8da5a9112146254ac65a22ac90ee9eaee60d564319))))
(br 42
(br 196
(br 140
(k 6 10 0x27e256971d2521437f58e6e302a31799bd648ecf67e1635b52cc92971d93d145ecf24f52f68893aed831513a5c8310bb8150955296bb0c5632d0fabb99321)
(k 8 14 0x1ef456eca45c897d55a315127a5a5a244c1aa9ba56497d554b68c749c8e50bb8b8516871794855f170b93ce4998a2d842ae2ed1a1c76be444a285972aa2a86732124224eab24f8b47a871da592122eb128450b1abb3942556245d1150ce65a4e52d1454ce7296c5c48c7455c50a467296c444753368c56ab3d2724cc295a22b7270f24addcdd5093d4a44f61623d57272cce428cab93b249393fa189599c76be08edd666c111799d149e8792ae614f65e182a594ce4c092f6087d295a315aa82749ccf4e2a90b24a5baa196c344844f6d64f55660d3d65ce427d6290cb62e1ab391399ecb4b18bbcf6725fc52e7b39d7d144f41f71a2467b2f9c9812165b55888aaa421969fb0a54aa992b9099d567a5165ed18a8598a3a1dac34566374fa4aaac454b228c29a56aa25686cb25a0a695a1d2e3b37))
(br 207
(br 155
(k 7 12 0x2431110715aa8aac85175b18118d1d4465a1429f908aac742a75588cb48c972555432125d2c518c6499112bc8aa6523115484e75b0858aacd3e4b515394b615e34450ce6a14febcabc8c489155fd634facc973b0c611d1608e9f68a90a2c428fa1a27d458ec56c3f4591cce0f2b31cab902cc56c628eaa72a843c9f4feab088ac355095aac764214a1b6ab11968a12ac2b8eea328a20d4a3ea7e2acb)
(k 8 13 0xa2cbc5254b9799b474ad92a32f4997c8c21efe2c38d2937f6497f5863b4ba2c9c478ab19ba4917aaaed2a65e5e2ec5fe4f45a5ccc648a5db555525432d15b97820ece93cb6964552da48b3a4f152ce64911aacb6764b496c5d231570b317bf92db3ceca5949558b111e875d9618ec9e8b1922e474277a5bfc5e6643448e1b7f161a5c764e197554445daaa26755b08aa984529e4b2a123a919638c97926761aab462a2848bac4abacf6311758a23559688f0bcd2d22a124627745a59f43167da5c74998a9a338b1976b8bd564272cf42c65a2334545458cb44668a91b1852ca5e6e4f450acd264649e33154b59230499d1458cb41deee05950dd5294ce2f15aa9ca2fecbaac3bddca2a2a57e671714548d2d5598fa5c9e3b43))
(br 134
(k 7 11 0x68d6529534133a5d0c99cbe924a4b51494a5233f2aa31b49555228ecceeac1060a5646979494bc48d2b7727b1799911050d2eeb9b2977f22256cc0d2efe304a4c4736c917fa5c764f45292c08d52c97568843aac5554597aed83150a29c5522b22edd420ec6d514b54c45432d)
(k 8 14 0x45c306aa5c897d54a4981264c1aa96432eaa72d854315077bba2e4b460d16922c5454b5bb1d1638a865e8b438e86094a2c32145c743ca4260c56aa16b2cc5412fb1a7ce58ad84243119696114a598ad55421634525f1568888cb5bb371174cc8be4451ac4aac465a6c417795566c2585a25be222c7610cbb0a8cc38d29288ac3338a96110a88a5256511050a1e2b6118e64446feb1aa494a2291a28ccac2c89f4b094b3c91ea1394584fb1d191c594bbb8bb977c8e2d5bd98b0a852d32252ec27d85d56433d2462437f9da5e48c8ecfeee050cb521bfced4323a4b6c653561aacfe2e2c34515b8aafe0b3154b6c6a129ab2ab2516c65152d8ed0c48a3ab39b8bfd2ca2d6c50d5b8ab242caaba18b0acb43a5c742c65a8ad8e4f19))))
(br 196
(br 20
(br 62
(k 8 12 0x1831d11d18315222a1aa888cb5155c9112231d6ecdc286728b872d863a11dc7d862a22ba9036a875ebcd151d9092d052b265a8ab2c26f4596a7c548f33988cf496a3a8a9453951522a61b09175889c9cb694b6422ab3725a649cb3b25b3d2ab4588c943251da2893d5d119c939aa927139549828722250a8c28672b2a7a5862a79b4897a2f6b083978c18bb2c9e8c19f95797c2e5b0d2c6183454b63a514126b558cb43c86a9b4b5b8c853e242ab0b590a7d9319)
(br 92
(k 5 8 0x509928ecb4428a525483aa89d28687255a25549eaaa8588c54e5)
(br 82
(k 7 9 0x1394a5251824f496ac32538823d268308755b25a31507922b613898250c952868768c74518bccb5159784b6aa4552d59cbe4a0b28312d2a50e8f2867b110c9938419925dc9ece0835bcfcab8ab142bb5bccc2cb5bb490bafc9e7a21cb723a42ccb4f8a15d86515271115389427941da421d9627cc922283858855dcb65f0d)
(br 67
(k 7 11 0x214429829512590955176d54965a2426d27436a5a652549c8a13065ad516db4255624849550921147152082a6229092150b549525a8516d6427c92a337f9d90d9794317f8ca873b4beae13b6914b51956c915386aee4e085304b3552842eea699c3413d55d55925553f438bd144bec649e9623d2509555c366609555c5c55ade871d)
(k 8 12 0x4343c9135521a9f0339e62abb0de588716a92a0ee9f0c2835a854cb44353eb520db49096223290a7c889a33924a216324bd3f86aec5a22aa5d54232b39d9569f2d64348f33aec835924e2c6aa2ed663461a42c4fcadcecef570388df8519d77272aa27d673702886a7c93aec834508f2ecaad2cf31d1156494315651c34b30bb939ee8f125112b56497641b68dd1c443552222dd1c5464e8b42a59241ac88923c72a7260d2451a0c478b34e87f2c5562a4b119271518b4288b254982588bb394e2190a95d8a9649068a12116a7946aac1567968a763a5f)))))
(br 93
(k 6 8 0x1552cc59a54a12aa59c949fa4e49d3fcb93f49eb617e971911d99953969534fc65ec610f69adc9eb256c21e9e21cbf339e843d5c5a4be56c254bf53cbc9e5f0d)
(k 8 14 0x26486a544a9435910d4a8e221d43450794a895265a22ad427d0a12282af2eaaa1d2a15657a545092a8716887a289319687528c112a26e958a9e46e90d688c12c52ab53e96446488c94fa4bca89e61a2d486a674523252e6f2d508454f33d15222b3d3ce7414a799ea842853a1c55224f511599ea9e55c5a94b27adda43ba9f5f3cc367211551a149c9e416e57c550a12a795ab443c90d4656aa1aaa0cb18a3a1af6b5851adc50e4e870fe938a35b90e59043a2cfa5c82f1165f4a99d560b5a1c5c4a94628e8737658bb92d9bd543b8b593871272d19bd0e971d1425289fe0c50d2c25441dacbb0b5b861030ae6a22e622592230d2854612a239bc7f10d2f88e33a2c52d5b40eae0612fa2e4e8755b24e5)))
(k 8 11 0x22eb66745ca1a2e2ee4eb72aea594bc5893a2cb3ad88b66ce5476861a354d5b5dc9f5e470b721cc939556659274bd335d8adcbc979278c89d92d148ba4e97d242cd174323e5c4764e21a3ec9d261eeb331717058d4d4b8e88ed2d47274584342c65b55a9a8717659dca295390824e06833948bad87740c486ab531268ba58509fce5058cfa6745966a58485727f1724a99ef71d558931155ca8c22b53518a99f5263711c5487d4981f6a715519dc54c4756383143214591d4999d9737))))))))
(br 106
(br 93
(br 136
(k 8 12 0x21cabdc6a61d487ad97c5984390d4c4bf71a9e5c598479ec484eab3ad844a1c9889b86a2e960be47c943c89b43c3410e8f928f728a879889b043a265ea586dc447d7ea72721a93847a7c63125434c7a74389693a25b4790a5f252ef3d12f2968752c36e24c5252634b16f3dafccc1e52111c26e439709ea6cb77fa9857f5e434b9bfcf6671722eaa91717e622a411c5f43a948ba6d7210e4f94b552967b8873dcbf31449270f33d4bc92c85660575988c9e53f4712159c9c4968e49418243c5d5cac89d80c9ea60e347021e2cf3574fa1d1f3b)
(br 87
(k 7 11 0x1469a6d26649d679da342a65a485720e248a549688d93c864b0924a24e992e603151325c8812555215345115485324fd21549367a05cc852b4d3684aae42424dc8aa65a027a3e768716951492254db274ec642ae97a1d061d435d34870ea439c552099a0cc6b725a9986393a1d2b0d)
(br 66
(k 7 9 0xf79885cd45014c67b1704f5364ec9c5ce7b3380c544392a172872549a4544052b452a2989367a4c44068a494e826d72871592e6aea2a565b1925e35820d4a6325f7145cf207154871405829b43896d6449ea2914252b0d)
(br 150
(k 8 10 0x10649cb72f8954cc98a1b5343aa44aa2a224958b91710699a1e1aa522e51c21e1b272fe12b6fb3c5ea62048d0fc2e6ce06dbfc962e879da6c8492f609179087ba43179889d28a36a5413a872564f4b2422750e1b52b3b8c9a4485155c826d523dd122d69b5cc5e623050924317928590954e9ac93a5f4b08f26e4226ca92750e5548f4acee32294951d45065e2a55799a1c1fea6304abd9d2a0a54c6faa99ec5e1a4d)
(k 7 11 0x21c8910e992544d88f4c6da6d0c192a34267018a9458ca74224954386724e8aa1d3647892c8423e4a5dae854a1c8f0b3c5d1943a6c4c8c8a1d3622eb34a9369a05943dfc8f09b8a859dce4301468b3dcc2cc4f90c645987f152874dc5c5285926c8f2cd33159e93509bbfc545991f2511e3966246db49a93616498a24954388747a74a5892a032120315b99311528f073479b42250e23d2a9d8cd34d33b)))))
(br 89
(br 128
(k 8 12 0x868b5679199dc9cb3a6609b4693b3b93c542d7155093322e8a82862e9bc56676b3591507d1562aa11579387f4cc8a8b6b21ac9b3ea74f33d0c15163227b332761f543398ba5416e9d8890d5ac4ecf62e2d41ed3a4656b3b9392713b1109d998b509ed266e9db5a77179c83ca6c9bdec0a19ec5e662936359cb1cf66f6b22e0be3b9e48f9396b0fac1a7a799bcee2aa32b62649ea6f5b15bab81e56e7bb9ccd4205726f0727137335798b4ccaf05bc59699997c5a849c9a9b468b5b49278c9812bb6b9bc5492892a342d51a4c9f6ba1327d9e9e67721)
(k 8 13 0x1311253ed7451855c9b094acb41e492e34c2dd09516744515b5cde921471198a4a9d2421326127542284a53ccf413250cddba183594864a4b4a1927c1a8c40a235924f2f86895264a915b3c86e9aed6a19e83dced17088a069b37846502374f29b57892c851e4704c9ad5e4795c4948f3793d2d68b4ecae97a387913767081b39fc1e5365f04b9b81e4de9b13250abe8e471460b990c0c8cabd321cc7b1027f5095c9686e9195c88ba856b2d425462b737909dc398be264a112ac13582b9f5164da5eaa7514245c7d3f8214f2a513d15cf2af318908f24aa924c86f6725ce60372ce466aeaf3c9dc06f678b95759cee73258b513b3ba8c11e764f45b6ce23cee2ea50c6ceece5b9ccf61e41e5427f09e9e4f61e4df470c3cece644503378790ff2123c5c4de4245d372ce4862f3b3c9dd369f))
(br 91
(br 133
(k 8 11 0x16748479044c370227b2119259d072db5d2c3c94924483b392581cbc2bb274867a8c92198cfc14690cfd068082a4c22ab2150a0caa8775192a914045a232a11464aac69114298a1b39404a34d0b3cb450c86aa1724ad55314892d27b219c8a98ee910605424ad26ce134793bc064e2e658d5592c0e5e8713955662142aa8f2834c6424b6320bf531811e603679389524291050d56428cc048c855531cbabc9693915e7aa190a0e7ecf)
(br 165
(k 6 10 0x438c993c344de072125e9b981312436ba9898ee226327438106935decf3767c441f43fc495513db8a9ac998c646482a672833949ba46c9318e51df1e48523bd91909d3199f1149ece6b)
(k 8 14 0x15390cdc27290cde064dc470952097ea71710a1ef1729b21508afd6492c84f788ccc10a63bf89ba862f2322a8c850c06424643183ba0d9f219b850c566655c4a9de462bb8d2669092b7327a9097c5c97350a427b91c48848a84f20b2a1909674a85f0be85285468328a2052a25b534fd4613d2c98443909de2e18f99872acf2d2bc57cb24340bb0a84a25ed9e4f1dc9084bb24255935f9198c2e52a13aa304ba559241cb4d228c80a74ee2a49d25a1733d99a549ba8613c9e93d8097e66a3428326be4e6af2310a28e7258c72a639fa2d0c429ba2d33d48572374d33350c5cd76b1725092a3dc950839b8febe10626e0490d569a232790914193d2354321679532cf9b04dcd9dd03438f72545c8f7ae8f798840a54f7a683ccf4f7af9443c92a27a46a8642cf07793a1cf75b)))
(br 92
(br 77
(k 8 14 0x8c9ca7524a152890a9439ca75969741ac75a3b74a98a107f909a62e11790c059e2426922ea13d87506f9e8753948b8dec99697445e8edd10dac88a2e1748d649caa508d509670bac94063239446c062a0a1b5cf44b66228ecf50c84f78bcfc239194f50e485c10f69e838cb633674c4ce0fe5514d1433d8a953151a4e356922f3396a14b5649ca22a4c4a190d342154f8a9cb3d809344b4468999b55f0117b5c58308dc6a666f03909670ce43cbc1b6420cf4b96cde224fc97c844be8f2d8c9831ec1bd2e96a8d03b9b64a2d51b9724ba590d4c485424862207b90cde077b12d486a6a192199e6c27b9f9683ba2e42a192121490a86676b1323dcda99a924f4f72fcee2f55)
(br 81
(k 8 12 0xdd2953f05f1bc87a99371172fd4c90cccf77b02b90f8310f534587f15c8725d2c1ca64cb4ba245ba1ec873954a25c284b66bc7e404f6779f83693184c4459e5b1905f0be8725896d9cf717aacec4b68e3b898cb4dd1311765a223476e8df0252852d06204eb2d040dfd67a589ea5b712f6b3d368f21aa87b04e6f0be570de2fa5c9893140502143194c56a779fc2c4fcee0d822a90ede6e770ea4092d34c5cd614a5f06d4c86b3a9dd161779f9dc1b1ee594f73ba2cb39163b8484d24f50b338b9acde1fc459379f95cf70be17d160466f26e7f35c5c9626eab8dc3590a5095c26f1741a5ca9a7650496a43559b87d574486e2599f9dcf76b)
(k 8 12 0x7f484a518c324915084050f313185d14295069286a681a1d070b1524f50e2852a0bb311f49aa86427b07d2852a121c5c5d0b43a2c419227283b9214a9ec8b9168750850c0491394834c9ac25cc6484b2a1c1dc1754246a0e4224480c8450c650f4b258988972a677aaa4425c7790c04484176437705d90aaf4b3b9214b881d1d0e8385901095b3848d9c8e404ee8711a244ba2126f4a92708f3b109aad4c939dd0f5b15343854e769fd5d273bc2cb64048098c489674dd19a3a038106d96a120da4895c91e3e4355077bb8919deae93903a3c2c10a95245022143ba54913a8774cdacd6af)))
(br 90
(br 81
(k 7 12 0x3ea845f08342880a63532ab371171a5073f3b87d50dac868830f52715e334b13705993c962a1fc772862e0ea5f2848f09f3b9f6333b13fa3898c04a9c964e1bc4fd06690ea4ee027d3bc2c43486e2ea6a588f9d89d9375089e2e7b852d3b9f8a1aa9d46f27e405559d9ecee9b)
(k 8 14 0x43515464232cf1196796eb65c6160913be2d759da4c3a9199da7c508cf1d4b23b86ec667651c8f28616af0ee2870113f199d88696421a599391c673aa6c86a461bb35041a03759acfd278cd2c5090b419194ec9d96c509070b49896c6450ced3e1bc5f09f8aa8e2765f15e6f9391c8684f27e32674dcbc103aecdc7b2034b1330b4987d1ed3e048abcfb250fa96c645780c67d85abebb01478488da1b69a9685766f0319c4ee6e8b9dcfb250da3e8a996c6426e770eaaf0993693b3ba4ebb014d89f45c8cd3452d478c9195566f2d50c84f7))
(br 96
(k 7 11 0x24b4710d34b249c919435929b28e21cea26d9295045c8786b25361849110e8b9034bb252aa524248824e13a5a166b16d0e4b50d12125b19a399c2666e5cc43d1e3275111486aa86a4427f358c8919388d27e9dd3643014990d2743d9268692109926c668e6706797a421c50ec921a9112743a962354d90c05361d443b241ae96406427710190a2c1ad0e4648cdd4b0a6b213da552ea1)
(k 8 13 0x4347723c0d65f1fa543d92d434d24790ea11061ee63026cb66286a0ce20f68f1221a65a496066b4352a11622cae3d9a426a1d429704d1ed0e22d1e0c226a1d429f03acb49da321c4a188cf4ba4649513190a844864a8ccb445e6690cf49a266a14e9270eb3926624f5b9cc4451a672d86a6c4c91942d06232792ce4848e46480c84ee99122a94d91912786a6c6b2329d8419de7e93c2d2a059d0e519e67296c344e64e5ac51d565b1125b191334f5379c8a29473b80c5454887272a29d4aa8913a9767a1d4619685d46c8542af)))))))
(br 110
(br 91
(br 133
(k 7 9 0x52cf493d4c939dc968a2d5d2d8ccfc55e5252e5a9fd5494a462d72f12597d341076797ca65a28aa112d3ec65552622d633719fa7c34ec1d9c1f6cf2d8c8a2cf652303575744d53dabaa4ab93f51cb45d53a5d553450b139ad64f01)
(br 85
(k 7 11 0x4aad4284874a8faa91128b8a127b174453a146a5849641f44394610e519654ab9428a5a04d1088a167ab984840840a4cc2955ac7417ca2d9ca1c5d0e214b52844651d9f9f546267270b59fa4f1916b1d165274979c83490e8525e8b174ac04e5)
(br 165
(k 6 10 0x12714218c5aaab294fa730d1334f8551967311167ae81b4fb372ba25ab5b8cfd3f1924e9b8b51323fc48aa25ab5266631d27e436aa25b0d25f119c9ca424b108551a1272ae63a6b)
(k 8 14 0x59c9cc943de624057523b599cd4d3711d396a64749ceaebe27ce5abc8c4754942898a6f175089f13b3988ccc8ca3a0958e98d299798b0673726e98877262a19c850a54b13de5b538b84093196c74293754a859a14a157e7a08ea112a77589ef17998854c4254ccb5142216ba2f8a14b49bccd67ab13f57117589de4623a475673727a9b895516333f0a2d666f1709d3f9171473f11d9f8978bd950a2cc4651d51cfe5a1393fc5d4343058cb63a1395090b593dc72ae411a2ecf50a5f2b27b9a62f3321214317338998e9cb2335dac999492842a50e4ac064e406324cc9f13b398893f054a1c9593c0414b693c8a155d53391679fc6452c44b75b))))
(br 88
(br 142
(k 8 12 0x13699b4426ea34ce2281accaa9794a945254e2297651815a66f55889812323a9848ca631112a71bacb4889194c6ea5d52a5284aabd0312f49606b324a0ee9914335a8f179fb2e8a2627d25450e8e24b8b0872c86f21d174335a62cb1318894745e06b39ca44e513728ca29192ca4d964dc9bd55434a849b2c4989524c6b610ab24ee65a491a2c94a18cb62d43a388ba4e63393e89c9f433d0c19e864b48ca6e4dec2929dcfb730af23847a18673ed1c1e47d1194a264a1a6717bacc536b5)
(br 140
(k 8 10 0x197159cbc94a183baccf3271254e94528aea8d49dd8cfc26ea1d764a16b5d2bb259fdc4658775a92509313277aead6e21b4a1a629107748acc4d81ad84aec94fab58189d145a1a626d26e8b87db684e9f64ab596a7c496225793168d8b65d679f867d14a2cdcaea8b358196b1452d6d76d2524f16d3696a9f0e29296b889d65b472d22d432d57548995acd6ba0771f55335a28b28af5ad74b093b3b93f2776757d164e2eb450fa1acda16b3b5d5536d1527116d36c465b01)
(br 136
(k 7 10 0xa5092a4428f254893580c9ca3845cf6b34fa0333aea742f7179ba7a294be8ba52d566227b7507b1962e3ad95354e9310ea52cf49889f0aeb397d5523391659b92f92851cf5319c83dcecab4fa022ca9ea6292d1c9ac044048a604aa5a416557813ad54db2d)
(br 139
(k 8 12 0x15d26745057e0343a29435a9cb290b524499d545ac06ba1236b08ab0d9c24c9dc095232d2375a29cb3103b9969f18b9d8c1d154713bc3aa77165a467e574b4abf452baa2d8c343459b8b5b4a7e0672c9412a7748891558750ee914d95505b4dc9499957928a55968a9d688509651d4ee9d09b4ecb62ab6b4eeae999e41ecbe27c398ea97818753ba45661425d4ee7b13213cae554bfc8e769311240c673eaac067a2a86ca49492a63559d89f81a6d6a14a4d8936910e2b8924993f571453387d2953ea905296467498378ee7519d36b509f3d8954390114332d2531b28a3925596bba50c8c955545954ea2554a9165ce45ad75a393e55e7227c4faa61b6765d13e7113e16b9d2e86727ce36b0575ace66e1553ba7ce51ca1f56b39988b513ba399c303553689b5a9d4658b49f56a9f3964b2d)
(k 5 8 0x4042db5780cb6521425ac044b4a180aae4e2af3b27d270cb4fcb64b0b)))))
(br 90
(k 8 14 0x3aa531d09b8e88ed46329911d9ba7c1971d9b8af9388ecdd2755850cb54723b374f93c45d421ed3a4651e4ed5e4fd1d45d2623b691198593b4d9dc8eccc3a9254ec0c25a2e2ca81c5d3626234c5e77394f8a395d3713657c9c8ca3a9910326fab258509ec33a6c81c2ed29f9788f23a931264da9424480cd6321313ba6e3a99216207191373bc753627681c64319331d106435372925a7e96790938ca165d48f2328e93b8ba4cf6113174748ecdc474c3191174668a8ec05321031d1ec578691bc9c2f8246ea8137c5c59c48896a210c938088525a813099d5619c2cf7540c5c0f6378b88124cce45c670fdfc8ea1a4e847517289543da0602774fa542be5a2d75907d49d2e3a42d3b284466765086f23d5e2793852e52a549c266024fc64a59971d14752c2cae2629bc749da7f1903aa04fa9f3ba8cf7)
(br 92
(k 8 13 0x27a8c8104d7192231dba881c76aa8508528f3521ca3aea749e84467b1d23a9888edae7b75429311fc94a1ca30834748abecf428729519d6ab093941ee5e7b82390e83395362128321cf74b90909d94e132d0fe20e162a298cb63a850ea4e93720c92a6e7584c4546a51094c9091d55e1d4914d8b5aaa8528693a8e470f6244eb6508ea15222865a244ab9174752548a5c3fa6e125d9e91942c496770914f4bc0c475372743b3c888c6ad21b22e4f4293d1299ea1ca3848812cab49461468110ea52792f21cd28526e43842aca6b9e947098e8554992044f6228ee8440cce3542d4498a6e22e93d967b0924e4ba8c15542d46061253a91742d561287489caab)
(br 89
(k 8 13 0x4e4464ea445464aa444b6221233d2562e24428e4e7584a8449e32514958b92724f190ba4ac5d22a9092a7b094e4f2117999e41a55b0f748856ea1e4690d291a481a4f251c4517999ed3a22e730e64b091398853fa6c7290a244ea254fe7b50a7c509522a4be4e5371434de065f11768a5d2255c4f49e5e7b845e0212e6948aa44fa852aab0852725d4bd22091aaa6b393c8aaa6b39394a2875394b64a52751c25425151706b9e9461dd0a9139552091d16d73d1229ea6a793dc4d622a34ea648b91d12384a7317ba8472a49887b56d3ba288b9ec60cae8b9ca440ea48c264e40ca18ba541572ba4f09a19521bc2d9425726c45885284f76b13340eba27e133b8b9e67a048e152d8889bdae3a472b69d95e5e13d889ec3d85789d119dc9c889114580ed2296c467657519eea5)
(k 8 13 0x7588a843f8a923a7c2441b522a99b88ecdd2a671392866727e5497d2227c5499d2b17123247170aea7ceb3911da1a5e273438bc0d222144e62e16e0691528a32124043fa7e5a85212256729150a1c206874881d4911b9ac2226b9b99c91a1d4206b9b99d5227284a442233748cce10b452469143a840ef3d2e8f2a94f894a470928a24672d109b89f3bcfe32a94c848a3b4710a488fa4a85739cdc84886ce491c24fa2865a87528989e426e8f194342164e2029cc9e1a49d392d652c43ceeab2d88a84a2a1a4668e49449495a3c65220349ad2b1980aa59eaf))))))
(br 114
(k 0 0 0x0)
(br 90
(br 100
(br 150
(k 8 12 0x137192e4112a8a04c18c9272de1a4f07d4f880a348ba24c5917c79f5360fb250594d9d44da244f9824dd4792c048223c20cfa9f0771013f964ea62c8be3cfa9b2ec842349293e2ab71339255c4ee7d4d890a6d12b111e4d85d1065f0b89dd3a9b0925653192c344191e1dd37012c94d0b6348c29090a592aa1a50a6d0f6349dd1209b3bd0c449021124e844ef3107f4d87724a7545d060fe571dd0a595ca8c10379a191d04ec7f9f13658e244737aa854dcc3eac4a396e0df174db0458acb2192860a86351565923c2c882609027f0826087d588a8d345dc9c4edd503838c8ba975c095416712baae466521b2aa27d17559e4e5b96c50e4ea387db387d5ba1426e8607e9b3e91e77809732da237028124b0107d658a59f56e4db061a95)
(br 134
(k 5 7 0x1250974b0f6950bea3282a1a469784a946a1c5e725645197c4d84d9352a519de7ecb)
(k 8 15 0xcf2f68d9c4684d946cb4ee2f55196206764cc4ed9721b5c04aa84d976ba40d3a25f5523e9b1925e2dcaf8db6709b4e95f4ce9b594a88b9273bcec1de6ecb51d0c26e022c4fa5c88f14549e0343133a8a2b554a943136275065ccc6064fd23143a6d1c54c775186755cdc16331a981bc9f9dd629b0953ba8e871765c7458a7e2871d93a2a42d1716e484f649e1677ab94709b3e82e721aed4c90cfd1f270ab0be9bc5846a6eeb172be4bc3ea371a45490a8e7d4c6da28d214ce9a6913319d17aea9a850aed5d174f862e432708a904908af17174d823ceb5d11e9d519de7628d4d47420375518529534eeea6f58c5c5889512ab18ece4287598bc544895b22f8ba68b9c5c9da3d1a316ab1538ba6cfb21658af8b14562eab10607d90dc4ee2c490c5425521aae0e2e9b21612a7b55ade0725)))
(br 92
(k 8 11 0x5d89691d371d11d3d91d4d9764f117aa9254c5062632d32e3aa321612a405473f8c8775f58519c93aba5748a25450976fb01908576028d29a09b57c051a950a13b955576024053aa38a812a671bee69b1171dd3703080c84ba555434a93726f2116b0832c8fcef3f51b2e3a990f6025c04ef3b0a12e92a7b9084c922770ba25a5d50a0c85a555ecf11d9ba4e099408db552aa4b6022364a5925ab311a4f9089bace5986f2708ea04df1723a103154b6aa4052d2ab1d2c88e9ecfa674a804f3f37a3b270cb214de0b2853fc5d46ab)
(br 104
(k 8 13 0xa123245e1a8ea6613b254351d9ca7c8c9274e61a4dcaf40e3a2751d4cc45e1a4ece486a2e59c9e4aab232267230af55c9e1a49c55d945b956af40e3b4b04198c434c2469d53b4f92709ba6d5e672dd56494a9a4f1508aa4f713aa531d08ad3457c749beacc246a7c8a8be296632072941942b72e81862a8ecdc4dc9c4766e93aac23b73a385a51d58ee7159ba7c44942b727cbc1678ad34ce22b732048acec4de3a5118cee50d1d4562e27c554be4f8d44783ec052613c9c235431a8fb1723a4799623c9b843409f55e675588195f1d50c4569aa123252e3a0c2818a9f56e9507d93a628c86d0599fa3424c9f3995d0ee11edb174dd0c3693b319284dd0d31151b0a727d09b8b95622e9b2ae4f7303ea5556127b0a727d4dabc1434dc5e4b0308b9dd3649417e2e2523545cef759f84dcfa9b286959cb2e3ab1)
(k 8 12 0x4742cd1a2cc0418c59559f4a12028c849d27018e8b7196ab86d2c4544f3e84ca6c4cace3232c65a3a4f8689924cb750cbc9689b041559f64a2ac9151e321174deba26e5a13b93a3d2665aaca2841468ab9436d9a87732e3a9980c84495224744ed172cc042b8ee4748b95c9da2e77809f5262448b917338938a31d1838ec5cee7d07d369221dc207438b9663b1908e0f645cde673e91719622ecb239bc4752665a5a672c9191371338ec5cb3550598e849c762f431332a71d28a2e7d3bc0536b10673e833964f64743bd7c33cec40e3a96c5cde42d251363ec741de024b4cf3b11a1665a3169b286cb8ec5d260deb30a1b2e3a930a199e3a9b4c867167244ee7b0b3a426d8089a91737c04809dc673da4d9e284404a2770fa266029310149c2c4be1a4882c4b31d206499543b926813e9ed6e95))))
(br 82
(br 100
(br 134
(k 7 11 0x26904a5936714c41c54621d1e45c2a72741a66874dc4427e2ecb1274384b98c65a1e96157c498430a929987bd392d1fd1d527069b97b0412d2f9d64e2661e66220ccbaecf62e2541c6ba9893454a2e49d2f45d064bd13112ae4b65e2cf538bb2d0ebb2868889596897cb5112f89128d1e14337cf62e4453d4b82972d93af649ece4f1428b1439ec5d0eab)
(br 146
(k 8 13 0x1351518265c742a6821d471165832d12a1748d5492d0c29d5c8889644465aab2a706a310a4e85527672476120872d9469b22426cb67dae89d2de4e62e96d542345c8e32d84a3a32d478bd0c2a4794d97331ba89d4b460a720b27596d5496a3a214cb8bd0c26cb67dc1ac42b9152aa3ec46e227ca98a1a6cbf279d84c48f275583e9795565b1128aa1c74a1c550f2f051c2622085b09c44ed3784824ae4ceaa65b111364fac4fa4b4b0a1225b3b4ce22a94788ac5d2d117b4ae28505f8bb2e873d)
(k 7 10 0x9f28c2775597cb44b52a12b4912ad15584dd9c950e2a0a8d734306d1430e3174392ad1087b9a85560e2a0a232d050dfd0a88c5c6882c8da87388a342d0d733d0bb9e840e9e22d7b9ba5c9e98ebe0cb589f496a662e74f31028d1727c1d0d0e28c65857e72cba1a62b114528b4365cf62e1475134426a5450e9697cdc9789d51cc445d9688cf5571d)))
(br 92
(k 8 12 0x136518a326d0f2d212082ba98197c440de8b3690ab196d5488a1242e5a14711223092740cb5e67b2d889f6c61812265f112eb09aaa0c4bd3349c9796254d0f57969278493d8baec4f54628c2392a519fe6e10ad2cf50e146b39649ea8451a4a32e7a7d13d8b9112865a1473719650a233d3ed55064bc938aea1e2f3d5dc54207b118ad22cc7d0cb3150ea252ca1cbd8232c7d4bc594cb51a5f430616588507a61a895568a233d8a9270ca58a973714b0cb45ac6f6195474326e2371a1954654481ac6d33d84822c42e46d6b112922ccb2aec72f14699d2c10e9b2ae6610e558bf271291d5633751d0c4dd7551899a1d1758cc65b1d)
(k 8 12 0x23c45e1a8ea1c4885d978834a90d09f8adbc8a9f50eaf11da88919c81fe2f338a89d24f1516b4ec8e244ae5d97acc2ce7a08343c24272a19e8a143a461a12b4b04aaae7aa5c263a0f685a0c4aa169f8aadc0db553a89ec241ecca9d4f89b8f46d11a446ab452f6459369d8eac44aa6e5541fe5f373a97628e5b40c9332c65cdc454b221d17a1d2419632e969511b2fa1b463a23425cea4746b432aa1c4aaa2a1b6f239969644b436a3a934392e8f0ea0873ec74aaaed360973ad0c1c65a591f52ab112a3e865c768621c8aa3a9516232cea7daacbe4a24e8752c5b95615c4ed24a9ccd0f2f2aa3c8b721e5f1d24e2849528649a1e9632ca12565e91127438a10fe9519687a592712950adcb3896b2d2a15296d4d368797aee1ac1)))
(br 78
(br 138
(k 8 13 0xb59ac938a18b84b9f4f2ab0559f4f29f4bc5593d59c93a67014388727e2ebb12a2764ac073e26b011015b8bba4a54508b74ad652fa285da3ab72022025dadd2b5916f2f99b042563a4f4808404db675da1c077b3c0512a34c8c11ec57a5a4b5113dc056eb909b9989b3f87917c4aa3c26e7a4fc5c3491d4bc97ee4de1253611e4942a1d764bca30d65644f8dd46690de8710e267270d60bf170d7371ba8cd2950593f94509a8543a84439013448ed14bca87332486b1e4134b268a1cfe9b5592f0d2a30359a54777146850519acd2040ce69269bb8a29ad0a950ab0ee6b349452925542a856e49cb712329e91da4b5977339e9ac2875f4286f3684da14fe10b5922f3d99a1c214a10d691e7cfe10a405432869b8113d80926669510e4443bae6a1b282a9a45b8f66b44a8d72c9)
(br 142
(br 96
(k 7 10 0x12eb924e25d36ab2dc46499c9716136aba186897d010bb42a86b9a5a1ca19920b996dd4a1a1b4b166436ea7b21abb5ba544dd565ad6e0d6b723268aae861452fa67272de1b2f03ac649cc952a27f253e851632550b9d152681c949fad625d1610e7724d3695a1880934bb0ee3728692ccc3ba4566b1)
(k 8 12 0x2ac28b6b4c8bfc0d573d16b23cbc4cd0e93899166479572711e8757aec92af626eaec4666292995d449c9babf3388a06b3139b5a9612e9cded4b4991781d0e8ab112e28a2c88735a5d2a095969dc2bf17929230328a5164b114d87f2c428d036b2d67b5b8954b447a628514568c457651503103688872072510343a14b29b27227f4542853e8745818547064fc641a93f0196a5556c92d21d43b95f2548852eca852be7e24a98abcbcae654d4b98c466614b4bc627f12f92a460652c88ac450e7a0a393c6531b2a14a488581903ba943b2a5498cd6a252c2973328e622f2a7c052ac91311ad0aa5adc3a871baa224cca342ac65ab9))
(k 8 12 0x24f012849f10e1ac875794211e874faec246ce2f92e5b8bb0ab93c046896f4b4384883ecb42c9224b4bb75808875dadd2a21c9c8a15dade5ec116e6083052abba96a906b4aadc0d23da556f493b897d14b2a4a1564f0a9406968728e8b272ca27b01a285928ab4cbe4b338889c9d44894b526ea9ca541158222f3310f27808bb4186918259060e7e4f4b4ad154220c2ed0150dd417683297018885d1765596e6b28c8a17683404eb4514632f1197c943e8a904d9747d54b04ee30255a04baa4b013489c9834b50a565ac9)))
(br 74
(br 134
(k 8 12 0x4992d1b4bcd16eb0108a9650e28b271f602a112d80976405664ba5e2ec97a58b2c74afc04fa22a6747485c0449d5342aed0e0f654d2e8512ea148adc112919c9391b4a09e62a4e4369253cc555612245546b7084a8d6e0f6a321610cf6404d6b70f69754d5cee4045d88155e04a08919ad4b24c241c682809b4928ce9d4e207f65175b2e054180aa44396e28b794044d54b065a10e1828745d36bb08ad0e2e4e50eab1173391718c7b3baa5960d7091b491069368389ad094e522ab127368b748aec9692d9c92db293912d849a49c8751361287ba9610e53d25ac0c0413c51388872e9d68aa911a49c7d244f61967f2666b43b0542c9)
(br 100
(k 8 12 0x11a870448cb2499c2aa7a969646b4393b102154b31711a2c91e874f91749c369a542bb0fe20499cb499a428d2a86914d43b445965a8ea050a10b1d085378f40d69a9089dd96026d518234da1373d9b6134d10e8550ae4a18692d6a2a14a6869a4884abf6b96a8cd60da6927b0910e8550adc266b94282150e5c8f67a5243d18153d0142cce5a50d3d286551e44f6a22eb4f175a1ec602858e85b40c9690a475214267a8723268a025951d4290123ca1a69a4508d124851196d12869a143a6e04a142ae4daab)
(k 8 13 0x7527c47436d167aab24e80850e3457c7457943459e94d47457cf55608745cab3d4faec0fe1a666851b69a8e8af40e5e26a1aefa7d10250cd74db389f2465148750d249cc0e7ab70da8e8909b43686eca0852c94297a783e9846d0be8b967338591ad0ebb29e1475134686345219bc744b51225e9e25a1240b652244bd3cda0d26d12ea3097afccd0b015590b2d66b0853dab685d548b8408f6be3d943085408f5571d25a146579ac7b2a8af23b650f64cd572d42c056e1fca307d658b998445ee66d3ad543697f32c1ad0f4f9eaec33a762bc9ba66156774d44843cee9f01032d731e986fa48d4f2a26889b98642cbaac7532b912180939293015082031737acc202872e88746880a4cfaa1067a79963e901468a88f465a3465d563ab94c84c9f43b8f71d14d2a8d62666b25cf7012ed6ec1)))
(k 7 12 0x2dc41c2465942598cb558a122e3c8a143d5d6e9105cd57019384066a0c6972dc9f8404da67b3c9cd6143270a2c9ece4f22d0eaba582fa2c93ace6723ab797b0452e028a843b2c938a2cf62e169a996c2a983454cd0e9b0ea8ba85762248ba7c8aa5a88912a313d4068a4262aa15b841c44a114b8093d24f01328cb1f4a13ad1480ac284c9552c9)))))))))
(br 101
(br 110
(br 88
(br 128
(br 139
(br 161
(k 8 13 0x2bc9b0ce9f17f4f89c9cd665151527a8cce51621c9f27254c5150eb2dae4e8bcb95c3790e464660de8b21ed6415151525b066c164e8a9b49c8ea9aa45562ceaf08db085166a9c8d63251443eff199ea2f066b1162d315439153070f3789f3262ba2c49ed224e5bc9a1c219bf2e2b2b49a4bdb051b2f626ab3abce45a42d81f48921da4cf9f4f882da59343c9efe1a339048aacde43c6c4d53f0fb3d1c2522d67267af86f15c516529c85f2e09f1b9bc8704541435b48335a3454690f2ad459e99ece0d2a29b44f4a2cd4cf0f0a0da468d16764f6631b35e548b56893f39bf8b527e910698a92207f83119bf99e1e8b1414749a948448de7265cb2a6b81878379faa4be93)
(br 141
(k 7 12 0x13636f3f0b533d2d265f2aa59a4e1273f1275398826cbe0794e95ca4a6269304ef6f0a92f8c13ba4e777304e68a570912d67293a9843c9c19d5259ce68e2a61665a4db15416936f10f47183a9ac20b8d14ae7710c346721b5494497eaa939ddfc5790e29220a9eeae966b0ce4a50e68cdf47558a93453116aa3ca406d1d9711bf4cee2a4a29dcce0672d70677218c7aa4b4aab7f0a9c0aaa672fced2767)
(k 8 12 0x2cc26d3e3ba72456e62733d13f732b8abcfc82af7396ad265153927367a3cc4a0ae6a3c9c5ee6a2ad4793855e8e9f273af24e466725fc595515eafd14344ab351224f59b27b3d2cb7939a384d88aa2caf6f13f98a4cbe60d6f161b784d6233f4997c26d61b793f499dee627ab5cc4888ab90c9346a633949ece5a422ede5bc59b468b352b2a49472d621f493cdbe631526241547564554aea49566b3907bcf99328ab4e7cce64c4594c5743c9eff3b)))
(br 104
(k 8 12 0x1474ee1f491679dce4454f2575455485fe8f3b9cc64126b514343cf67f1d042eae4f50bb39dc4e96a879f83ba8f3b87ca45984692767338576b7292533915e105a2ceca296b2949d9cef1b15da1869516a64151555d0f35843e5c4396655d454fdfe8e3345aaae1609fa1c2f97166594b2d25354fdfc334ce15622c46674f85599c2c96c6b16b0b43d9c15d164f89aa925742cfa35ace11519a74af26c3ca7eaa2745141b73f5d1bbbf945cfd26761b6a657599deb727)
(br 89
(k 7 11 0x2b4f29922cde3f88adfd1b2bd1c416a6358a989117d6d3f271450829b45f5b93828aaddfca2ab7272bd4e3613f8cd6c4e813c8e99349220cccf90d3e1242239fa4a6a6d2bc9c8db0622a9fadd9e7677)
(k 8 12 0x23251557968372f6798acec5d68e9d98355ca793d23d1e870f2fe07b9dd9c18395aba8b738590b2bb57516b72715b22285d9cde45806d4723a2e4e19b2724493da44c68b1509b62a87192ce2dd1c38a621b4196ce4b16c4894c8f0b439270b3d6e76432529da4c62929ad82da1c43da64e0994ee8b274a45153b2db3c2cef3f1298d89d9e529939270658ee048edac2ce773297115b93d5d8329a2893cec15d2ad85032907d4f8bec747d3ba658a126252933ba8f1b828a1ce50b14f51e7625b47a1c3ca5a1e067b3aac3e8793ba7e17279a84f90b2fc9c59cadc9e7646d0b2175710babd6c5153185d9e5223b5749c98a37674c9de7ea9))))
(br 140
(br 161
(br 163
(k 8 14 0x10313e1162e81a6c45ab4414e245d034d84b27287cd4c1c5c5ef3703d69e5291278b845aa33125b9f81dac8a89b5a88b8799f3070f263033fb442067f13887abad108b87cd46888b21ed70333d3c40cd611657060f3e474d96d3e13f6b25268aac1579f8183889d3e4b272566d25713eac89f09155acd03668dcfe2ef6967c68a07591515a6f612c9ada53e8be0ccf3709f9a95d4e62e13e4b2ae0645c25c0c454da489054e5125dce29f082a2b49273354f9398b84f92e07ad3c867d3f4915d93c5c19d562459f4f99f45c0ed640c8b8ab26c8b819b481ad5a37f272244ac9a4ac823eac43e759ad1ae97710e8b0cd314ca414c54490f49d2a9f0473780fcc2455391a91c573face9209f12c38aacfe4715c878185aed32724ec5ce62f97)
(k 8 14 0x2fa2c9f8799b8189f068e5cd62449ec75273f2d22ae7b0343d5c8193e3442c926258652566a9f09d24556b315155c0cfe12a6b169ad96945a7c43d3eb596340d562cc9f1664a53f6b206246c6272354faaed22acc240c60d3638a7c967f23893115b4a7c73112af2b8b4c5460d5d5ea6a24d6b056a4d178368dec126c1d245d5838acd46a2eaaca4c22b9fa4a6b8325a7d0333cdc4384fd657a15a87c5529a4868a2cb312945d242d65f4596610e8b156b3a48472bc879fe5cd61676525e1229fb2af4598acdfd3f49087cd8ace6f2f3fadc9c5fe1e30a4e185691458ec9e525ad575fc1b79fa1e43cae8b2f8794e6ff831779ca522afb79f979594ae8f30fbfa4c24b69127b5d16b218b87e0d2728b39aee5e7b17))
(br 89
(k 7 11 0x8b8919b9ad15077ad82b9dca49fe6f390914dc27e4b488bf973589f13f49adc9c8b8813b88aab5392b94f27a27b0fb9c5ede4dc471bc21f9f4fe4e4feae77ad86fa3cec3bc6c11e8e8b82ad221569d68848d64f27f9b848d44488247073f3a93f48d33571221233f3a84b1a49ea4533370c5d5d379ec5cef03)
(br 98
(k 8 12 0x9b14b8ba0667292126a903549af67e81892abc1dd325455b92cfee240d3f2069fe1c206674d8a9579a68e9110b4d494c5e5a24c1aea3231270b9f80df839fa6e071d2765e89dcd421a8f1740d3613c949dc55d373b92b3509e1223513ceebd0f31749c3c2060640d35328a94d5172fb033b90322e4de067724626e4a937329ecba937ad9de0637cb82457b4907b9dc5c9187b2044ca2e779891751e5b03b589ab340ea7f9ab043d90224b4945d12a99488b9bca384894c3a96e16871262463a15d0f9b491349de7e9f)
(br 152
(k 8 12 0x21652d574dd267722c4aa7cb485acf67207785d3ca3d6e2a43c0ef1b8aab44aa7ebad115a46c2ff5751ed33b878d128e2b57a2eb3b4f9e62b3505a6ff574b45ae5b479dc5c1b5528293726e7f087a7dbd0b22b470354ca2e5662a82eb44d917c33c8a5a0b7755d1729ebfd1ed60ce9513219d2aaf10e8b03ba651787a6da30328a0da778a8950f3152444b52a28d378aab6e24567221d3712643c2e3a21caf62e8f3f)
(k 8 13 0x913449ca3b3f20a4393fab94112b599bc0caea5a15266a64afb198b19a995689acee1e8eca426aaca4c9f8a2e0d3e2db3f51d5cee27e9f1755167f5743c2c4fa7e8b9054dd2d8186d132b513b8ba07053884fa067f22c1fd3e4e9a49fa4a9aa455a40ca592d81daccbcfd2b4705720642f5217cb866d2d5142da93b94b42cbe49c22caf9193faba4e77ad927045c9d39aeb44a3cd457c0ca3c5efe4d517093b1ad73f04f523398b84995faf9fd2c1b469247061e4ae5586d1514f7529157c0e6e1393c90f94dec24526579dc8b0ab48a4b3f137bd8933b84f673234588ddec7703cce6468ba4855a4525147159faf40eef624cee4585b15a8e9b67ed113f4888ea8e6d27a91a5c5c49491cf5220ef3f11721d23234595745ccba7f3755c0f166b)))))
(br 136
(br 155
(k 8 11 0x2ea2ce9fb4aab3528e51e2f2d05e99e8e56c2e769368a495d47474fc5445422cae4b4cf478b8a8dd53d2a38308b27ccf479ac3c169aacd6b64a54927b179c8a396b179680c18ba45267708b9dd269f9fd2c399393d860e0c60a4caad6cee1998ea6426cea4cce44e5472babeb313122a48d1e72bd3f93103ec55a3472b73b0f21fd15368470fead9dd22bd1150ee914984722a5b11657a3c5d3f5309e97317a6ba8c944544c9e4fe9fb184896b3d0aa1fcd698c567225b5922f4907722f064d53227d7b518780dcda7b03ec55a20ea48aac6e7f1153e8bd0feab07f1ba665a057a9a2c52c8e7b8ba7c8b84d93e7913626e62d18a9399699e8f03)
(br 158
(k 8 11 0x2444565e9fd646711badddc4b6b2344bd9c844af5224fc3fcb53e04d15462a7d275b11b48a1f033b894b449487749af449d2d3b33d9c9f959ad896a375313f030bd9fa064fa1c27e9cd6eb29691f2e17a46d2d36e3481ad6fe24496e7ca5a5b8d1321be070f0bd4889fcb53e870b52457a46d0f6891b43e0667b3d1c3c896d1cea5dc794f8aa8d12f68e755a8a3b34a5a3651e075d1558dce5222bb3b07bb9c0e1f17)
(k 8 11 0xa9a77172a685c9caca1627c4f89f23d4f2f4727e2f82b3839dc562e0774fc2e4e31b53a3dcc5a491079224fa526b35543e4e13f6893f97a3d6c42d7a9fa061a249cec096471ee4f0b4f868c9c93d4c498d1ad8d185ceeaa0bd859739dc5443cfe8e26a9497a9f40e1f670be2cc8aab2296929fbf95b13b878a9a76794fc54ad93f0b3b85ead40f27d9a8795e8a3ab279264db15b091514736947bd947b4cfcb3821fad3690367a3c0c27e7621f152a77f1793b54d26115d490e9f19c5a982a9a0767a3c5d3624f0f4e48ea1eb517fa390f9d843dfc939deb624e9da7d0f82a5e42c2ab7b5a4b3392d24bcfe9f09ba3a170fb3c55a331)))
(br 138
(br 152
(br 79
(k 8 12 0x4a494e044a9241fd2a1bc670ee1fda2593ece40a799cb2874a8e221e9fd645eca49934b042c8af388438ef4f2b4d29d15a4fcd22f5175553f4c83fa4b4907f08b56e26922b47721c9b4ce649222c4d9244a89524e241fd5a287354149349c083ba0a6908415b592c845d4c3b9363e8e4a9a068b9c53245c93a2f590473fcbc51cfe3734dac524b22935b42c97d4d3355b49b43f87f24cee1dd5e1a2471c493a16774390354c85a774f293d31275b0254c89cd2450d0b25a661ed13e9250156e2aad64db7b1438b9470efad81c3c3f9479d88bc3c15a99a38ce7fa18ec9a935114ba0cea1a48cad644515a928aca6a4713d3235369253679)
(br 86
(k 7 10 0x8b95b3ba6c10eb69510f1992c8be6d8b8510d20e66d2c8ccee930ee56d473784902b98d28a64ee6d27615eb64ed270f3996b1172bdbc50e2e932fa2c29e2529b24c81aae8667b390354c2ae060ab68c0c8e9ba38285275309bca97a949672cf9f0b3eb68f7b55d0e6e7f)
(k 8 10 0x1a516bd2ce85b44255369e9755ec55da687170345377ba4843a841b4f29bb4c0c50e2e344bd0929581882c0ca48774caf41e5264c95b4dd752d2c4adb67b8b44b3390da27294a4d7a28c459a41dcd149964fa29e5929e24d24248a99fef65f56b394a8a98f44fd0e136612d68f510369fd363b8438f52a494cc740eebd4983fb449a88b0ce9b68c149e9a2bd08ba387949c5e862bb5b51c26e9213679aca8e2745fc17dccee9b4f527179d8991fc7728e34686345470ef4fb5a2c0f4673d833d1c9619c1171a99cda7b03f905339b68e4b3ca6e070f)))
(br 148
(k 7 10 0x236a1b4416b5b24d0b9d9dc4e5a24fa1c525665e8a8e5466985a3472465ed672cf69a1c5c928d1978691664fb364608b24d1d5e8ada2da2670b1ab6925e8b1d25a27f07fa3866a8e4615b6907966ad27f50a7e8737)
(k 8 12 0xb3524628449a4112694fe65321fe933711b5e85ea1c8da7677b38348fabda38b543ca9953a3d9cb2d0e2e45d3f2fe46d0cc096a22f8187c0c09f5edecfe5ad4e6f3928a8794543f12336d2103cca3ac6850ceacdb4a668245c1b47f56a1e2663b8b24e9ad9e92123c591bb3dc445e871d9c84919b510ada0da436822a842aa2413e45668aa79b884f88b56b36cb4909db887f43caa08b7104912679224cb6566a8b399289f2bc3e8af44da44bee2277699aa646049f1452867f668ad2871d36e65320a166a64368a3a7c264fead669a6d34109b87860cff434f89a9a6ea09f5089f59983a1926c233450cff0f28e9f4c87928a239667723a7f56d2440ee231743167b8957120ee39d150f25e50e3a7f5681fecf0316921fab338ff43a3ce66ed1)))
(br 142
(k 8 11 0x10b2b206b81a4d1d37105aba4e32f43033d0e2e17a7fa9cde8f3903586bc0d2539a388d2d42ad1aa9a882d6a62a70b399b846893391431166b3aa644aad4257160e235a2e8622c25a3566a99eb4429f478d84e4c25153946c5e862f438b442349968b3442d71c58a2a2e86a99e896d548ba7ec527e45d3f9c93f96d0e6f292524e67a55ea25dca1d5d370d216b399e8a7ddc68d5ea294eacfe25aa9169548911438baa6733d1832927e1a2b518a5ab0495bb89fd4eaf514991b27aa7cfc5489fdd527778588b97b2736b81d0c9c8688ae5eccf4332645c5e077f2724b6a6a5cdc9c90b067033383db270343d3e8f31)
(k 8 12 0x27c4c8a5a8c3c4e93927c56f02a28714e54b0f54ca45494734935334a98a79e59766b03479c84f852d461ea968859c55722b0d5e773543c43d5210f49d6cee4385e9a3672ce8f1b94c9455cad918ad182a2d1e2e26a56d6cbfd1e4e125690ee9a87781d449aa2e53c4cd1d3da198d1366d81868606710fa99a287d13238e244ec96a2a928609ba1d1e2e51ca3a6e06c18782cfab81c3c81a4a2a6b4d9c2ccf2ad0f3618bd1c2541854aa921e798bcf67331))))))
(br 94
(br 98
(k 8 12 0x57487c342a33f434e240c748791d1a4a32629f4288728c24ea38e8874fd45222629793151c3c989031d0828c481479a49f91e13e419dd469154c6402ccfd26a528e9f43851e96a9cfd27518899684f6b298a862b1113e544292a9cf6a31d08525e79599470f08787d21ee33142a7d3220c24e1e24e83528c35120a1f477b892f29f0522f3d87cc55210f5340c3fa7c88a1a8bc3d4221643a943b8771d94221d4a9312ab33120ce3b98d0a1fd0b43a7c4363a1dd2621c47931a4aa67785a8d2309)
(br 133
(k 8 14 0xf24c83fc55a249e1331149126996889f24e128684193ed10ee13f1568c450904fcc5a22d211369aac9c96d1e2215d4fd8e1325068cd4ea4a5559fc350f671573b8754384894f29f4998c26ea10e328ef110ee9387749e6309b3a8c111b39fd3e2135b1114672f472b8b19aca321a59d129f93809f675a9468313f49a4484a1a8c94f1a3673f9094451944a7d0f2f04769224c9998c55a25fc24aa948e2c2d5a263d223443395291c5a3c11b49d3d3fbb891a3cc632126b513315147771225193e0b5419229309fad49f4ccb50e2453b33d9c4c848a3eba24e2a09f43a665b47888a9a85311538dddc4ed1e13e8750d5c4f91e5e455e2cd64c529aec9c0d6774989fbf92925a49cbc94c9ec62eb4f0a5279254a69e670eb2787d9e133d)
(br 138
(k 8 12 0xa7594dc154979e6b33d0da15d47090ae4bc958796ac11424f81a50a9f97887919ca9551d2d3099e88cc3d2ad10c22b662889371443493d819c63225f0325e564aa54d3598cf40a73943888ce66f0950891ace770d34709f97cdc8760850ccf6702da869f97a1c11e5e02bcc6d32f3490f471531534f9f65e1534f9f52b37689fc56843ad6224be3254c54eb21793ccd6633d1179c95b095082b90e8519c12aad398dc3b89b9cd5a7f0fb0f039a543aa1eb215c3aa1e5eb5609171171dea62b4ae1333d4163a731179882bcbe6e7d1424a51925e795aa1da293149479564f84fa842929f6086b19945d834750a1eb249c558c151d3e879780319e4ae7d4fcbe6e16a50d64a4b442855a11f054fc267a04783f92c5ba1a7eb297b063289)
(k 7 11 0x1dd4f0cf6721f3722e19ecf1b0ae2d4cf4309f8b845e87970f33720a51a3cae0f33d2cf0533a94338a3316bbacea93b9430d74b8b97c57e72418ae1195aa0e5e45d4f46c68983438ea1c295a23064a30497ad62229427ece59ebb251424f8ab5162eaecf6122d4a928e3585728e9f47b063289))))
(br 85
(br 128
(br 139
(k 8 14 0x9ecfc9e929b3d1c9899a46c98a366d5160a2444f8cf7f17829236da545828b498c3a99c6f6690f7f26a9ca3767a384f5052fdcc9ea0a9cdfc9c82a4db65236376749cec4a6824e5675ecb64551b105aec9cda4748ed9535488672a46690eb50ce5491d6688143a445dcb392c372f82a67a82c6cce5948dd04bfc750e6d4997b4e44489edfd6737c6c33e3599c20b69c9a1eff27a3d0c4f86ba18a386735e2c8e2d2914d435ae76f06ff277762c2a53b8ddccce932f835a8f454d44a4d21ac7146c6c2a4cd48c9ecf4b)
(k 8 13 0x2525948d8294d0cd46ca5a31b27e4fd221fcaf1a34b35915047da55268c6e0a414b311d548754fcfc948488c28f8db459a11b66a0a9aaa4234b398e36d133d1c2ce819f894d9c2176794a3b3f689470e233cec08151ed2752767f0b4fa1c1a47b27813d1e3450f659f875599052524d5294394582d2d3e414595116689dd9d0d82da427d3b4521844d253507547acc47cfe8e0a632a0423d46a90914799a23c8913a4f27aad88112239d8ecf3f43b4411cc6438874496743466ec459d0d4fd0e66da4b3a8cea9f8590911d32a044889ed8e1627b0b4d42e70532c36ce06e8f17e7ea928648862c27dfe7b638580dc48a1eb68f17e7e4f48da4421cd206d13b3488a1c6746d6c4d522556d30bb3b4448accd727))
(br 133
(k 8 12 0xbf89ea662ad12621a24fa667b111594881ad224f8ff7966c64088d9e4a11d48d8e7a6b688d147468a461a1462229f8dcd691048b467a869d51e34468cf50d21a59c8891cc69d06e894fc9c51e062843fa3da2122d111aa93588485aa4e624f632d14a90d24a8cd1c1a3119294586d9d9a6709fa461a21a488949d62b670a3c64ea059acc3423e8f1948cfda24648492f495a2a39d4464ea27a7568c748c8849ac88a0495289473389d282c1212952042133d8eb46b291818a11196088ca4e84a45a275182525a2891820a66568a753e87)
(br 138
(k 8 12 0x1170334ff039ba2e13e27e2f3d13e3360737888a0c0c1fe869f26a19b0307f28a7e8240c3fa7c8f3713f278ca64a0a524bc33d1cb31373fa7e22a105a9d427456b366e7f5982653b4526e2591a19b37919fd3ec10669ed32082d155e9f4483346e732748ead456856c24998e9b5260b287223370b4aca4712f828998ec0e8e08e5d169169c691d32cd9bd0c1ac4c8cf05a3c6cfe2226b0936906721d262644cd044cc648ec271a446d26d05d08191e86cda385d13a4c8a0a6606cd9b943439fc24c479795d27a36d1d0e2364668e8f66ad4ead1)
(k 7 11 0x12f9fa0a0f6af0fe31a7d33191396887f4c8359b43facd222253f1110d6883facc9b8878c93986b44ea464689fd5a4143287f68b34464fead105239c53e11d8b8cea907f1431acdf171b8590b59f9d50e1678d98cb391b5ac5cced149860c645253ea92122133d9389f2132543b4415f4b3589f43c5d1329))))
(br 82
(k 8 13 0x27d220798ba448ba65661174caccd15ac4440c4f512d188824da30956c2c13f492659a49c2253e871475a469166924cb352211d338b79273d8ba1a9513d8294650845ce29521d229f13d3795b48acc28d225753122f41125288e3054f857e1a4f62f65879255450b091419032831738cf63aa984b142756627acd2d54219a9ea250d848b502b8f64fd54aece61227a875aa24a289cc4430c756a930cd598875a841c9c5aa1c2494359b361a9d6889f4e50f10620d0f49d670521e9c93f45e3a932ba23e0a891310814c61f498290f8690d2169bc9c38906a30e33d8eb155329)
(br 87
(k 8 12 0x3346d28c9a929ad8a3d9e2e2457b5a67e51c93d6c8be0c9fa2f6ba183ca6414d0ea113248b46770128641612415a206da3a86222a4d12336b48ca0a226896488a86522d68ccfcb3c5c3e91750cec9f8cb95d478bd0e02890750711de621ec519dd66998c815c7759a8c4e68e918886d1419fa6aa3051e6f5351c449ab462a28ca2882d2535248872de7751c642361a0932782aa4465154c84399a493ab465228f1126b192fe07b24ca6b7270ee51ecf1704710d074313508f67a38f6222d12250e45c516cf6f11193d6cef3b80a7445e0a223474889b42421eb62b8cda3c4542232cd028a14bb1d1299386d84c1552c5)
(br 86
(k 8 13 0xa12120cf4387b441478cab679238339e5430120a26ea1b44ea175371dd32809fc368ee18254c14ce93127278f20c14ecd4d18290921279256160fec10751fccb95cf220e4e1354ca53431a2939bcbc68a541fd822a67f6889aa643fb4633058a93512907f19d37353ad644e8fe43c4ee2b3535a9dc5e6249c4eced660f31728e1b62f151698bc3c54d0727a1c16026913213568c66161430911987a3a82b042644d4f30f3a81666a994e84666a7541411e8e50e6e993fb462a0a4b045a4fed18acdc5a4d23460b251492cd8213ab313a498ff4368c66520eb2715345e4f05069429173a83f9148510f228ca81a2a0b290fe51c8ba4c7fa1c7602cd)
(br 89
(k 8 13 0x82a144d5a2264a12b9e47d33426e8d1a58228e690ae75509fc51d5b93841a0a66922470fa57a184c92247099219dc334da5195e763fc04888992b218e2f1148882b04194758c91168b36524bd052b215cad9dcfb1120a1473d8ef0f1053291a7f66b042e6a3c3c7f66b462a27b1711766882d6cef270344b2cd41d0c14c2fad837a38828876f0688cca3bf847b3d1cc619ad124e62d43a3c651e45cb390c5ce2eb3dbcb383320a66b124393d6cef3b80a7424e2924921676776689520a9d101429014e9f532194428fe9393c939023f9150ee36c9d0f4ec1422f110ad9de22809a51a234fe0c67f10532865349ec2026946902774e8a3c74238ef2942b358224f19424a3232809271fc0c7499d84745e074788b3522c5)
(k 8 13 0x1ec631293dc9c86823a6e32848434241450b1d9e97431846531859dc809f532a30a39a42886948a6632476020a2990f649d060ab013b9a4a594f5860204d24d861a8194b34a885454d4a4bac061b5b22f47938a1c061e5043e8d22e8691f533311c6130510547855e0b293b886854e1b2745e03054e84a4ca24c939246d1270f3bc158a23d292529307b238814a41de1e93a3e0ac54d85a48d499058086562a3c1550d49882a4e02204297293490293629dc4a51a0b246c060a896687f15c7929e68b3489049da31192a1b0b011e87336e7250874dcc622149b994c2390e9b86b14334d24c843517cfca4a4a6f112a8449533fb3423652564cd88c968e18a690fe9998c54449174d888a6e9653d0b52c9b0578ba250e4452966c0542c1))))))))
(br 128
(br 100
(br 134
(k 8 14 0x13e4a5476716a0ab4a6cf3f5194516a62aaa2bcada3ebf3f9084e90c276ba56cfd319ec9c274b51366084e97ee6c3aed0e27f251732b9054f577318b84fa1608d2749b43a0b735d8acabe870b99649b4ec16b745026e42875d887486b73f93d4c129add9c16abb8ea422426b2eece87253179f8b561c4f9369ecc4b994546b041829b2ead1cd84ea7d560bcd3aef732ca4fd84afcf4f75b93d2c96860c6625c9482cb4ee4b531ab8948abe0d46432cebb9ac13b5735a1e7e4a48ac948a8acc5706572624962a17d15c19ae2e0d2a2c5cc11562e255d645aca4f2274b52a6574393d13ac182d6e4f43)
(br 139
(br 161
(k 8 14 0x10513ec10be2c428cbf1d5a851c958b3f067ed7458e95992c5416b05a29051b69a4148e8b5c9e0a8b60945173a9c94506ba34428cee56d7482e74d26097754c1773ba8e0a2d305cedae8b278a855c8b92b041a36ba295963e4b15c195c1530f4266224a692ae2a24a043c64ad4597e3b3f24b15c19ac13f67829313064a0db4d30636105bfcc48e843a7e0ac19386930413a875595915b3130221d2456d74d29f0d22248755b462b47)
(k 8 13 0x639e887cdd9cafaaa0d6ad176b52589f3196f27a90e0ee73f32e65cc622b2722b3dbf929b3d1c304a3cfe3a27e27505319565fc583064f05b3d2c4f89f0694f9177f9889e8d7c54a39882c858a1d3e45c56ff6f08ad668228a50c567b972b9154fc3053e28c8712192a7e7f7311522b9398dfc1164fc564a13f1598d9e8e0474dcc449462a7c92a1e7f9700f60a9b4f6637f0a937893a750e1313ec14c54fd9d775320a28c51e251a0c145537731bd624f90f1b48a89f828bf8b058c550598dfc829364f85193f1513e8ac16624fc62c5426d6b8b0d18ad9e4a43b789f2628ae2c21c555829f8288b09d5895a9f8adfc139054548767a3844937050da22e2a4708b18a9f8a8a99628718a93a7e0b7f0989f44e9454fa260a089c2a7a9f13ad18ad9d773b))
(br 104
(k 7 11 0x13b43c4693a46ed28909d3d89b468b14f443a368ab6cfcad12105da1d1b50e8a9d13aa88bb9089b588a2987a5aed0eb59fc748791ba689395e58c6c1f55e4dad5130513d2bcb19388713b36abc0ba8f9ea3a9b5a8428fe57a7c6b125b393b27b25a3842a7d6793d0d5a13b057ced0f6731210457248f3479293b5d5431776793ac416243d9c5aa1e43d7259e8b479293f8e831a3c58cecb3a7f4393cf53b15)
(br 144
(k 8 13 0x4b50515b9dcc4ee2c43e8d78b13e4dcc422c98a7e777f142bf95c1af1622ab15093b2777f9891e8e13f92e2c56e7e22e2aa12962b70558cc64e42d31116c127e51e62550afced160673ea253f2506f458892626907f3692d1b479449f53f0515b0ee7f2c67715b3ab423eb654c9ddb66228f318e842d53a388ddd6cf312eb3f968551f41f4f6177272fcfc3e89b5dcc552b528a0a19d9b69a26c238ee7b08e439b67e0ee8f26e62136814fc0be6f479b44149397c49cca525973b9f51e0fb2727f474d9ed520aa3094720a2668a27705ad9f5527b0619dc5451552568938678dd9ca10f62ecce1051b3b5793b439b53ec5)
(k 7 12 0x859dc5148f5da1c16287a284351d47151153c8ab5883c962479384ed625190d0b3bab40c190d0b429dd5e07d3ba156251c2d88dd9c31cecdabb43b143586ba286b28a9d8e8ba96228b1b47697316289dc6d2d1ec50e1f318289dac42ecbe0f6af0c52ed365f5894627a4b6cf0b1b91b18a5aac48f2724a4650b087255a92d162a5c642b546106a396c2d8a163431ad0b8e9de7ea9)))))
(br 79
(br 102
(br 89
(br 161
(k 6 10 0x5d437d044a4d22b50258d242260a20a8911cb6414b8a524741c9c448895d541a3c5c2763393ade4ec466d77713b19f9d8ce4e14568ceecf5b026c9529b38811030d09fca50b758be0c864ecfe77)
(k 8 11 0x28aa3ab62838b56c25b1147d1ee22738b28b5b1122b86d62d1f4782c9c0893d889378de8e11237e5c4f6437f13db99dcaf17077a995359c48953a2c9eb602dc14ab0ae3347d6c2b82b96c2390cde18c6f0de47063ac8753795c677f3465d4de5d4ab2ea6323d9e8f1b053b38bf890dfeae57c1814c46e924968243b39dc2e67721858a37735fcaf17b781bdfcb088e631212436147ae6584486c28f236416426fbf95e8e4959f121cf9219f90c19862c84a646419c84af57056c85022c4fe2ce7f3d98710590e7c5851e332bd1c20b9f13a332b97f67c5fcae3306dd3ace595114173e433b82c48e1b2221dd621b60a2f3dc9eb73b))
(br 96
(k 8 12 0x23449e3619519a3867245a27509483c9a61a0ea349bd8a933b875075948b8c5e0b4344892b4407b62ca4ca1dd213460a6929aa28ab4a64a31a24e9689057ab86fc5b460a8d47aa44353b22e86d0ed218aa9145a1c5cd13a83a9dc7f214a58a30d27e24e2e0ea28a4cef438e8338de498931fda3431173b8fec524ea588b1fc0dc69499de870d82ab42a4ca07f298962d4494f212426d243490d1696699493f05d2c8438fe5925b4bb999421e7e52e2f1988a8444529489294b50a22f4311742b155a1271703cd65058b83683295c6d90c16aa3505b8c8f21e4b4a9265b895528615eab17829651211b4eece18a9393c843d862945273f0b6224864ed732b94509a2a8bb43119414da14522c549c5ceeb1)
(br 138
(k 7 11 0xa102ca3542524a4a434d276a1c1512af01be427d28649cfad182ab43b893b38879f82cd1c93a4a695162e27e6d292448871f53a4fcdb458d84545c3eb443bab6a7c3c92ab256e225be36445398295b2b662aab7f53c53cd145d9e8e599d95947424969a2956cc99d2ac56d1693170fe1fc933b8fa0b6af44b4686b1)
(br 68
(k 8 11 0x9dc5e4a46c92c5c3e94321a6a341d6d649456d1b552c8a1e5c4092145e8f6750ca493849c862b9f67645e86485430579d9f69b0503528652047170c63c9f60aad20a50c9da8725126a3a1727689552a69dc949dc164259c92a8b53316166fe51c93b3cec4168e495192934549d0e2e5150528a0d459948851d5055164e15e3515e5992b4413950996ca4e529a293b5c56592892aaa5924e9d9f60b21ad87b59c50f2f17085d9c9629a1c494b25143adc48b927653e9de7eb1)
(k 8 13 0xb995e760f254c6e4b1727a08cb151ea91528d9dc849092724a8da09452b6152c5a2c9c5cd679dc96222b4911261dca1ab4eaa98e810d5632e17286478b9bc8704b14e1621821843ae91da1c5d267758cfc9093b42d5e52d3b5583b8b39dd629351c3b845cee9358d4cb390e5ce2e232770eeb149890e2d67a3d2c19743ac48ea78969dc50aac93a5ab1b3c2e7e2433b1293bcfc3a8a5c365282c9c1964e2a60a1d44660aa94787f50aac0553baa4a11527513b42cee819491924aa3cfc2068b2788abc9389fc9d21a2887081a2c9ca289eaa74792c854210f212ce065a4cec90c2c8f273e95527f2927f250939d92921e164eecf211254147d12532a0b67554c5908948a29365e7f273bac6b67b)))))
(br 98
(br 67
(k 7 12 0x6d11a32a32a103bc2cda284773da440c29b0ca484a315242a7a32094d9cab45484ca7b4c82da3c6548aec4291d1f43ea162a0fe212659aa14913d8aec840ae7726e13310fe276652b68b9dcaf152ba08e7b16e173f36ac40fe7190a3a1dc6526cda09aa14ca990a63297452e230d0964d8292166929a35420308da7b8ca3c029b3ca51a4b49fa434d2e6aecd5322349982994175320b66546a6d76c1)
(br 88
(k 8 13 0x2166f29659c379d890d9e167b090d9e767f17f9d9971277fa395cad97356e42085a764b87cd428a0b21a789dc86fe27650e1f350fa304ca56c86ce670bae0c5197194a4e7e2870f032b04bf95d5b9a94f2ba56d6e433b2b64a53b4989ad6e173fab88503fc5424a6d288fec1569a442e769126227715c78750fe99416eaad9f6ce7709f9ed0bb983e9a761e6a6709bbea7e7bad85715b42cf647cb80dcf6994ecad93b07b98d2f02306ab35105a58ad9dc86fe1b4ad18214c653dc2c33a4ece0da8a929414661a491122c128a4c17128d9e630b10527682d74da1949a945051537d20a1b4549eccb6d3e88556d6cef2710a454ca2a60a14d09283452aa82c54da4649b051a0a0a50e326d0caaaa0a7dae86d28c855694707760d2c2637fa38494952753115a388a95f06122c149d0e3b17)
(k 8 14 0x49c9fc5c5da4e990b34a5222322ce529113b4fc8bc7496ca4f6a9408a91527d32e9a9518ea453241132548308dabb0671b51ac123a4caa5365d2421b47b21e1fd0fa8a5ab34e8bb17659a75322b42366a2765306d4681b4869da6a8d4e9dd6626a7f569a58246c174819dc852d25a1035b21f7190cc498855c7dadc86761a5531369a86d4347d90d6e4e7b12624f0d478499dc4846d939ed36c154c143b8773e88ca0a695483b9b4a3acd22a3)))
(br 96
(k 8 14 0xb6acc479126d22f1d24f0d12986a2e548238cf2745d769b21a3a90d3f96224e8d91c2da3d76871764a49ac9c15c635da1e9654c93d2e4203c99d1ebb0318af2717735033c9d77214783baa61a05731c9ca9a7637c5c3f889369dd66691123f88f5da1e0a8d0ca2463a29e49d0fc2cd4143cb9947793c34598ca2ac31acd1227621a8dc190c5724cef1782852cca471dc82a250e9d11a43433824c34ee9321a1e4ba7f8283c91c5e4f3315889aa2b5922a86a6a94a3b2107943e2a43c2387f59da64ab10fe22f530909b4de3ccee622cf470ae3fd4cc588936ced661272724f4b868b4ae254c5c8aa53352723ca530d0494997155cfed1a1c14d2ad)
(k 8 11 0x9da4e7d8aaeca2acc2cc93a2443e4e9ac54fab107d44aa4908a92ce0a8d2528b849c93d0eb2795990b52cb38e82ed333510e57cf4264793eac62a9d1053e83ca0a7d9d8794249ac148287f1627d3ccf6864149e9f40fab1416870f27721288428fe869a534ab1a19a43ca1eb48429a4991e60a7d1a909277210fe58a1426a7f2c62a2c49d9fe42791624e86f0ee4322a8295cf20633c9dcfe7d09924a0a90abd66ad))))
(br 88
(br 104
(br 138
(k 8 12 0x51eaa8728a28a93908b8a764b170ad9dd6616967ee38b2e282d6eaa09d43aec4968a93b3c9c127538b949a391718b8bd064a55466d06722643ea6c9f8a997c77aa88bdc6ce9393c6c5a50fa4917b9947ad91727aa4c9f164954705f07d49dcc20b4549dfe37170be2ec3ba4ee65c449c5efeadc9eaa0ee24e7756a6460e2e3f97349cee9d598ae8a49b54156a64668908738de7c9cad4fa1f4b2931321fd720da3fa64e64e4b9c89894e42e64b692ca76cf3b0da3e87d24e6d498872727d22e288da1f5129b5a820a6d448bae4c8923a711a94511da29b4d649cfa936681e4e61fd561dcb945a648788619c7d24e4736a6c248353f8a4a33654745a67693c14da93569270ba59d175cc945ca931d23243cd53b43)
(br 89
(k 7 10 0x2af2746c28f7f8d87f60e87451454e83f88b1fcbe9d0f28d92ab44c83ca644c81555d3ececf28d9083e9dc3b93b2a717057adc9cbe8d54c1412582d6c2b90537d14ee2433b06b274587b07b2b9bc49d258283a96c929b68a7724e3faad1a0f7170e71b0852b7258793b286cbab6331522ca368a771fd3acd)
(k 8 12 0x3691b4502164e6d2368a4f442d1442911b6917126859ec9c5ac84fb0528a4584e62f4549b341a88d2c95d0551f6bab508d8d91193d143e83e9dd1b218286f22c1b6364ed0e0d6679392719d165546b0938b46a673ba4d9a4850f2aa66916a384173f211051279f909decf3b3dd6c2866dab91b1194970743a29214942763a5f568592427d04e9647dba97c8d945036a6c892cdb6aa59489a1c943aa3226d52233551f4f62ec2c8fa932fc756a1ec358fa1ac929d28a0dd170da8746aac90a2c474da23759476aa22e5f28a25a1c2284771a6d329dcd61123cad5453ea4d9b3f)))
(br 102
(br 89
(k 7 11 0x1eeb72727e08b9e95ea6306559ae871700a944c16433b11e8e27a8b1128d28e56a7651e86a38b9bc090d9e7647a39fc0f75b938bf95e2e08d274af538d82bc5d6f0ae05e2bc96de93dcc258ff670c590ace2355d41422d52292494e95e4f5b9d860c8635916a30c19ae7e2342333f6ad6bc19ae2e3f08d274863073f3592e8677)
(br 84
(k 7 10 0x49c27694b152620a388fb3b45c84416424f4a1c6422ccba4e87458b9454144592721ada2419d1a035448ef171ac3c8e245c368cc793bb152616c82c8516c115e1ec24e520ea6b5597e4e12623943cb9bc49893b986b0448dc5e93a197e2e0f68d14325a242c8be44a8c35a2c287173585f1190c18edce2e2f62a4cef3f)
(k 8 13 0x2770525224e0a16a82a4d135b0ad8e8770eead2b361a2cfc1eeb6608aad9c82d6ea621d4b9f967115b58879f9f44fe4a5253f8aa86768b32e949394860a2aaa1c767e4541ae7e224a9a1e2aa31451a836d0c46cd6628c5224928694663a6da18be7e54c9dd24a4d0ca9955b3949a1d162a2777f2777311da4905368bb4315a7d093a4b431781b6e73b50cf21b48c8925f1a5224ec9da864933b1582933b89f97c24d83670b2554ce238c1169a4aab15bf8615828aa4ecf3b32e65caaa4cbe0a3c86ab15bf8608aa99e2a93b3d4c24a6d9fa2a2d315a3822a44339154fcee6d49d0d1717)))
(br 98
(br 89
(k 6 8 0x9d90c6b3b9bc14cbe0e61250b290ae7956a349092111e8e28e2e13542ae4378d62b9f42df3b25879124ae733ba648b8fe12c3dc5c12e866b1fcee91)
(br 84
(k 7 13 0xfa464ee7b0de0de912f8489de62a31823063a1e5050f282d74da1dc494ee6d4895319c278719fc9c27e6dae9198ec5c2d5198b89fc5d051652332527f358ba0b5d3684d20a6d9691b55d4341460a7f178e9dcbe9307749821a044745d3ba4e7e45c24aaec5cdf3f3695328e8b8d33b02d6e64fa9947a5cfc9f8810433b9b47d93d6cf61bc22e45e766d3d8fa6709922e9d9ec861746d499dd829b)
(k 8 13 0x25282c9c3bcec9382c922930b2489ecee1b50f3f09b5697204d82ab4f33104876e932f8ad2429b9886b10a35a6213b50cae850da878aa8c9d93b13b608b66f14b369eee64ed432967b21a6c5156a908b50da5ad0c5e424b5141a19a545988791553296b458a8791053688ccfdad48ab45a94b4ec36d0c5e4d6fe52d2524ab0cec9da960d34b33d9ca9dfc3e0f2b52761785fbf9b4af5d17f14b24c9d225154b50ccf1d60a4cef17)))
(k 8 15 0x13127652cf64304946a0e66d2c8fb5d131b982e793496b28c966871d5a9434541346d114b3050928d15d1b46a3e8435c461597ac836d0e32332cad53a2746d1a4914c492a7e7d56a4c2be82c9c18b2fc164f4b0ee15cfb3b568994741aa3421d3601660b97a195c8c88cd0e0a46a4cee9d1051f67624a7d20b31a9806b832f8fa57105d6aba9482f9fa4e86ad8ba2c93a2e127433b85f1361941bc5cbe9d0d68d82aa44c844a648b9525f468349ec7f117117272fc6443e4e8b91b01b64f972bd0e3a614938ff531452bc5e0a774e80da574583e8ccee3fa742ff4706e24c5c12c6e249dc15cee7f399050e445692491052b9e4be8d0ee1fc7792a455ab3))))
(br 104
(br 139
(k 7 10 0x6749d9c4451d66cbf3f0ceb3d1cb388e178b39bcb3a1e8e20b655049085fcda378297ca0a1d273b087a393d4d4c12f89c99c416de4fe8e47105b783599d265fc581ac933388d1213db368f4d28e19d26c1b3d2c4269a8a82cec14699c5a99a6f064e3ac193a2a87a387d334358faad05c2d62a1c4ad6099c4753a5051d5aa1d2743)
(k 8 14 0x334668d73f13b1527e4c8b50759fb35226f066a7491b39667f04fceb3d2ea0a4748ea448e8c6611661eece7f66a3c8d890c2d1b0eef64949289ad1e430b22b1bb399c047a4d6a4e846c851513ceece4854b14f8ec2c1ae429289d0754891e2eb0b52cd6cd10bae902b594d9c11b21668909f48591c23a3d6b479fa1c19d2652cd62d456886c1686348cd85b0417d271527824d6b0516514b13a3434d6cd64ec670d24f4993585b042b4d250e8315b383591c468b19ae162c70b33627b63859acb9a7611b210facdcd8a59aec6931b80d76348c2c8e5f06b1b8932165b2164f5a91b56cad97cad86e6b66a3c42cd61b5695153a1ac8590bc69644886b46d848e8eb4b66852e828ea4c9ac2d6a879f86b02fa3486a3a3d6727))
(k 8 13 0xcb6722290c9c22e45e4e6982d0c24ece8b8b9d9c9fd6c17d3656a4e4f4b08d86822e674993a9b22e45d1a5f82aa48d82748dad9ac8c912a3a3e4e1326f8bacc2173f939438292710b5ccfe3a2161ac8f2382f9950f3f00ca7b33d9c3dd1e9a0d623c9c879fc843d8872865f9fc5d024152106d47cfc486f648448865469ec828cac1b399c9da229e88f11e4f033a348f32d9d8228e4983735a3c8588e14b8ce6c6e5f9fc9c9d9829f87b1941ac7b3393f2fa367a51c6b05fa1a4e3317548a49fc9e8691fc758ca3c56cd628f192327547c9c2ce8ae368637c5d66cd)))))
(br 104
(br 134
(br 133
(br 147
(k 8 12 0xb527e4fd926d1214796755b044e6425fd679ea9462e72908889933f368c94a62a4f41f6b72f33494a7221cfa9d31697989446b616b2f56e529352d54908b0d8d6b9e931bf849d4c60aae90a7eb72302959b394f6c61821032952ce44a6721ae7f2122a5296b55c862e32942cf7160a59cd4c10b6594911aa898af41653543a96721d5933f10615f5d3a929262bd49a7eb613e20d265d83aa95021576335cd48a89f15594d754b3d10e4fab60d61850311b1cfc9a93f88cc6cf691534c41f5721315ee2571b4ab2304a566d466a172bd32454a42a517a0869d64cc67b73)
(k 7 12 0x5053d1779ec54296af2102d2474fc5417ec703206add5c4a452d062a90d9d0f2f0913a9194989f2522f6435bab89315a5ea7ece2ac48a429f17c2fd6c8e93d24d5994a424d52119b24ec729add5c307694f8a0cbc2d46b0b53a93a30a06d329b1888cbd21aad9d0f3f))
(br 93
(k 8 14 0x91c9c4db043c85123d0e4f52f9187913f47a1e969d0f22a5390913cd444a4828ed2d8221c57476468d0a93d8a991894a3c21cbe1e4ad97d15a9a6d6a26d3d0ae8b9e411c5f4da1c9795b4bcb32302fad50e1679fa1e725747911d2fa1e4f4b4eb249792f4866e1420af6945a7e5f2f284a72c10ac890a2cfa792bace4e4fc4fa72c124282acea245c5f26e8bace7a12f8497441813f372bacc513e890c9cbe7913a878a89784e52220d6a879f97c3f9514a4828eb069610e8d20a9f47646bd)
(br 138
(k 8 12 0x21d6a4fa1f2919a15d0f391065153e33441cbe1ebd04794321ddca9a6e7a10743107271368797b244f887286ab0834d8874ead41b66ead64841d9c27eeb2f20627c4facd062a6a12743e9531f6869f2bcdd7a7f13e0b24853ec1272b5057978849b59a90ab54a15c9f26e43cbd230a227cad8498922f6919a33757379cd4d7a93127a98add068611ebd325231199aa469f16a91a6b530c95c8c952d067a2bc5e94356a7c4f855e0d533065550fcbd0cfe4708b5e94a2f443e86ad4f95c5c6b68ca532706ba18be2875d5cece87978af09356ca4b984266e8bd0c3cb07534a55a9f02ca749fcf93542519b9af44a4aa2c309b981b4ce9356a959a75)
(br 148
(k 8 12 0x87abb3d26eab835d8e7e87b34ab96ab7ab6474ab324d62d4489566b0bdab96a336a25c4c4d5c42d96d35b9388713e6094acd9cd0c1ae2e0eecd9b95a15a9f4c4ada62a5137ad843d9d1735a4443ad67e244ab16aab92f24623c77cda7ed35b93d2c978598baaacf67f0af9799a579b8ee2966b1fc9fa462ae875743c0c5a8296724767e5f8b8609dc55a6255c9fddfa65f9382d3659f8609dd3f27ad9712ef390695282453ec113ea55ec9ccd8bd3b90f3fb3827cee334cec10374f91133a966e15f66a43370cd5693f9296a19aa6c9d2226f5590e2e46334559443f9254888f5a91d2b4214d6915e84095acd4153ec113e9798210a5719d5a09f8295c8715a5493a11f1d398deae4c433ab5220ed690d38d4fd395aa968693)
(k 7 12 0xea7b0eaad0861d63208e753cacc8883586ba59531d1524fe33353a845cd6a9135ac89ad65227946aac5d49125e83aaa72233738e823a83a597e621ad313168ec66465142d4ef430939d43c9cc474eab9a190cada1e93cd420e328559af43589b24e9cd2cea26287a4e0f7319c9e4a5a1d6ac923a05dc6d061e13615d1e5d0ae15d06875c80732ec9c87adcc51164828b34a5a1e72a5)))))
(br 140
(br 130
(k 8 13 0x16b23b8c9c46eee46c9a8b4c0e621329f66856c0c5513ecdcad0e8e2d44da06ad12a59943066da687475c55a9f03368647a395d93aacea1562b53f2725e558ad4fd1d271509b5a898a6d2a11f3d1820f67a4263a954f91511eb323a254d22fab41e5324550a3050e9f5eaec2b456b166b2428492966d542161227a852b55d45e4f439192709fa3a4e49e469dd54c5a469a86d938ad1b45ee5456b368f438a89b1529517622c39a54779ea144c8ee2652abd036cf61228f038a9274543c8791fc8b36d1e42ad988cd073239218b8569ccee990ad3c90a15b3b8fe8566a7d66b1)
(k 8 12 0x55976c90fe4d67a17145b24dab11922cd6242e3a27a97b2413b3fcde6a4dc4ecba3a9b6e2b18aab415b154f9238e8a148c13e8522e7ab313e0ad9b9fe6b1558b3427d662146d10a0da5745ace7a4944f9699ba4f5b22e26e8bced673d5d8b11424fa1c5a58291d5e162849f13150d637709f6687f97856cd5633727a5c6d3278aaf4a393da58576b29ed1e160759ea744753d47c2c4793ac913d50842d0f1d13b4d91ca19f85f10f1d98ac56a4d443e6a929359c88726259ac68a9d16224c9891e9d4396649d2927ebba2f3d2fad44769613a50a1e5ec15e9030bd59c3c3ad142651e27d4225ebd0c1479669f4eca451d4228e6d9f8a3a7c8e8a93aa2d66b11392b73f4385fe6aa1a3c2d9b11))
(br 146
(br 130
(k 8 13 0x4ec27cad9d89f91d5c5a8ee3068f1b11b4f85253f1b339034389da7c64c0c2bc3eae0af1ba3a24234a5b496a01b492a5b4d0cb38490f15b528ef1b2861fe760ff3b438b4d0ccf09043957438193b50c648894fa1cada62919de1357948a5049b1a1f09059a961e8d15604496771849a53ebd032d0d122147f59b3416da1d5e4698c76a2324a8992a4c3c2d4a4b36b71b11a669922a73129eb3d6e9321a3ac40f65d54844a6d6a2247b4a9312cc59a638b06d2b4bf5b212939214267656cb38dd9d6253454cf449e1260a542cc15cd243a3d828d4f890cc42256a952520d35b9092784ab444a1212947a1489609492c509212c143a7d7abb)
(br 136
(br 133
(k 8 10 0x9f17c40eab2f141b185670f21aa89f03fc55214fa1e77673162d6ce1637b2d6aa13a6694936dec28367b1ad6e608f31dec47a7c2f53e18c47aac66a7ccf6787821d42aae5ccf87b56ef68f11e33449912a5338a4ab2672b29f43d9e4347153ba8a3d4c6b668b4a8353302bad1e42121566ab5315d4c6d29fad850d4c5650e47064a271e2f443a4ea65f13e77044a9464a2abd90a3ee629452a1c242bd2d6aa9316ab49922928919c8f87aac5059a2a4b69094187a7ecf27)
(k 8 12 0x13d5e88ab24ff6704e8a26b43a2f3f15b166b18785d2ea9d2c6525545a68aaa858e0eb70f13ac98acdc549624dc564ae4997c17c8f93a1d7a2d423d0ebd2b628b559f91711259af642b1a3850af456d3f508bd59ac48e8aead5459fa767a5a457536c90a3a853ecd2d24bc3d90e9b64881a8b1758a749f93f5568e9b95d4f449a1ccdb8937a6859d0e58d54c92aa2eb41b3a6f478ba9493a5e24f5b26367aa93f45c2b92651577271214fd1f47b98a145c84a4e6ebd8ad4c24c2ce8749cbc8bac62a27e4a62ab1a39674dd3d0870cdb4cde132903f95547508b13357a2bc8b528b14ec553e2132926256c59e434752ac445921578a553447cf56a27d095e854c1fecf2f4d945174ec55921629311e08e9b4c436a8562b50a123e6e1275b2f88f43af5773b))
(br 94
(k 8 13 0x26373085ad331a78bbb9cec98959adc8c27d398d96f22b9f4e4858adb4d8e761434fac4a7c2e1e0869f176859694e44fc3eb628b714e6a71b1698a89f2729358d0cce2c413f7131235d8ed32f0a1988bb574b8cc6d2324bbb9ced0f670cd2b89f4393b48d260d29f116498b49a53e5713e875884f9dc5a4a1c296749a1e175727a23c77858b8c2ece2cf0b486b628433926287630b13585d5ca999321b986089fad8b3d46630b8790f4f450f2e27771adc5408f2b9672ccbf5b9d91509f287375ba9aec98850a629fad93b4f716126a52844c66aa6931b8a7ecf0bb4c9c9889f59828ab2b39e9312cd231673d1533985995cd35b5d85d6762e45d3fcbccd10a45912b194827cd37115d9dd8c9c854d622e65e573f8db7b17db198511e93b8da441d162b37)
(k 8 12 0x5c45357658906c9252137949a48aa52754f8a284fcdcff15649291b49bc8c4f8be55969263370eb67b883bda53794c549490a24e5f45acd62ad10b8e87714224d5b6912b1d4f9151fd1d43c45926ad1122387b0aae7eca8da2542214ab93b9b9fd669f58b34169ae9765e174879e8572bd9a4dd2f0c255c92cd21d260af4fa725b127127b49765e29b374a96715d0e750c12b49236a4e2a59cb3cbc27cba93db9a3e4e9516728a1c9e99a5756794a9a8919a3396928450ab433aae4e43a4e164a42853e49c6c4588649d0c4584991743cb88b2fd5c2b8f60a11d516574f8285165724c4d4eaafa535b33cdcb8833a2c17d16570ea9fada1627c6749c9c5a6864e5423689f669438ea1d62a5))))
(br 130
(br 93
(k 8 14 0x9910e9b10fa8a521ee7aa9152950fa23c7f22a4be4e874a9170ce27a1c9d95b45527a99a536b513d06a7d4993b27a2248a926c288d4d3611249c540be939387303ba8a76998a90fbe9f43d8571f5161f5260fb154ccf50a047a9c5454cf621efa7d2e71d049d0f17bf87b0e687b3cf52a24e136790670e78db386fbf9b68f2104d9be2e17e4e137179dc542a7158bc255ab124e2248f1329b9e8a2c9c5143fced331522e91c3cfa1f50945445d27849278addc8ba470f1328eb052a9f10e019d16fa615450e63d09f5995ea37f09f908379cc7b678b815d1f5b043e2c4fdcd1f5112f2c5265f161099b5d162a13f9b13227d662fe36a3679382c6cea9860c853f27a5855d0e24c9f2042653e8f93d6e46484589154f8bfe7caf471472eb678a8add9c3053f4790a1c456ce15a9307990a7c87bfc5e76bd)
(br 88
(br 163
(k 8 11 0x90cec4f88795a9981843c544f967219ddcca896a2df9954535099b4c5e2b431698a8255570387840e5e9dc552143d3c0daaf26e2a2cc9f13f219d993544a8969c9d0c4393f3b33a23b514c8ad9dc84a89362b56633c0e2e2a3172434b93dfc15b458b85996b239bc6750e1e1f4264429b6d33d0933387f4faf41e4de116558e66f0fa64d7509769a19fc8e1170306db4d0ccead8a8990daad132169bcd84fa1f46756df64367)
(k 8 12 0x21e5a90f84af487863492810a54f95549a1612ad10f3696a16987a1487aa68a2aa64a1e8514552c449396f24e2ead84cf42256a22f0f1e50a212c916a22c9f42c3c9a0c2855fc134938f50ac91922644d567c4a161f3d10fbbdf4fa1e48509f4281f4d2854cc3d7a2c2b58ed445dcee97813f7f2b97f49c5c2b6b727a982b4ef6717f56836ab436b250fb7c5e7647445ab46355a6496b87842b250e13645e344289b56b24b5c3ccf672ce0a2da55b7f49c5c1532cb67c6ab5261dd67adc9e8715))
(k 8 12 0x2b57115b6714316b5bb8acf272124250a0f56a43c4fb0487ad40ea1f095ea245789555856c5787821ed28fa3a9443c2d6d34752df4fa51445d0aa51925154aaf099b394aab14a6251164ad67a09f19c87b3816d3f538bdbc19c9da5e87b384fd4e4f5b012a154a5584f6870f4fd1d7a1933b5dc04ba1ab53e19b87d0cce27d0f67047b38bd15aab2cf2f81820dec33647b3c3c2b57a2648f55c0e86193652ce43a7e77473f88702f993b3d845a8b37f528a49337f5ec5c51c9f5e9675e42fcbd5b2717a04fe36cf27153b3949bfc5d5a8e9272d25a6cf17a3d0c2cea1949266ff1756ced2715)))
(br 136
(br 94
(k 8 12 0x5ac2c2f884c2cb1b3858887d9d3b0b978930f258d1d29a5cd44e4324db454e87929436d161213ac925221e7204d58ce712892ce28f5b087228ab559c8c90a22fce6ea795acf413b3e9e6b613743cfb5b5094707d3cd26d227f0b0553c8fe1f51787ceeaa0fe49ade24e2e93d4ca393f0b07349893132599c90b878890f27d4fac6ce08bb727964885d4e72324b927230a249f9e7135509f9daee21c27e7775b3a2e5fc9da1e8f1454387f43eeb67a3dce7a13f9397c93a8e2ec20ea7272fdcc9389f1268343d9c2a6ad88e54cae7d3fcde5f15)
(k 8 11 0x575351569a945216ad9179dc3e7a4743ec3c21e791565d944fa9f0b3d1d5310f5b28b265e13e1762ca1c6a931924ee1e5d6da43e7b170724c97d1e94215627c6a4cc3cf27d58c544f6160da5066a9d10f3d1261f5370da5d21d3b2f09d94843cc939cf49d8b94106dced543693b6943ac62aa509d8789d5282faec4dc3d624fd7742c9cd1e3a07f64d74beabab124e2f89397eb659c3ecdefa59c42ecf27aea3b2f10e3c8ba10eb908343a254a1e4aace562107171174e9b443a728909bb7a2e7964cf62ab5))
(k 8 11 0x94ac42d35b938ad5a50fb3c2c4f84d5691725258a14511e6fa03ea7d6285b483525e4a6ea5550aec49d76b484295ab12368b89593aeefe5155f9c85d1434eede59eb6b12ec25e9fb3c2e1f3d2ca57565aa8b15741771aaacf5922aa3c82ea86521459ba843cda66ab108b5889b974fec95692f4f456a4c4f47d4f822cdb3d64885514b89b55ab1528a1142bb176284fec92ea272a106d1fd437558854cfa5c9fe5f3713e5689f13e56ac6ce29f7d4d44eefa9adfe7a087cdb243e89f4295b7197da57b15))))))
(br 102
(br 134
(br 82
(k 7 11 0x20c54a46230b2122b58211d93aa4142549964f1115ac1858a920c27f12a11425499415b419955227288af5433d2b652930799e832cf529549829d282216810d373b4840ca4489494a53f111173693f09508908c4cde2211dc4c849b927b1a3b11b98afa5327b09940cb1d3888ed7e429488ecdd1788cf5524a4ad09132a3c948a611788a5281212873286756a7d82c5)
(br 94
(k 7 10 0x918e875285664748591c64a2967111665dc6560923172b39e9890652878960d541951d60c16322a440d2d2323213a2453f433b942c149ca42ab8b5192623aa9312a33b8b9106a14393d2c321466464648c93f8e9279caac4652a9f60c2c938512727f8493749e3206bbdce44ac849ca85726241dd3b0f03fa549d2aa7d8315)
(k 8 14 0x3ac44548a90feb38c8c1568650cead10f91aa527290b394c5448cadac658cbe246cf3f43811ec65f19c4f2236716359d0e223632fcfe4f0b093b147f598552b42ccad94a042acf659c45422529d12993c2cbfb1494a160913bca4a5a171d628c536cfc2b49394a162528120a8f62c8d524dc1046559d0c32c64204ee1dcfead0348812ae3f9a6867756a4c56c54445422475749d5b0b0a1576c22d28521e7f5688ca52772141174a526a93b87f2155a698e8551170a6875095373888a90268aa77196c22d2692864b56ca5021fc94a04349293f8a5a872940ab41b4ba49cd224e77478bc9dd02a982b15829f)))
(br 140
(br 130
(k 8 15 0x2f49920656b0460a4c3060614781a7d7a8915a1d525a888903a924ee484fe4847544ab5822b5321845b112a3484aba4f2900db214990657ab93b93d6c23d82485033d860b725d145134754b1413b35062a7d13216089a8adc9c9dd1e429f1214187f2253ebd4cc541431be5c90d553e0b35ecb255e9212335927438bce48ba060a342917435994940e471d0ea13b2c87562b04ee2156645ca189c98b2311732d0c6f970fe50cb6790591969225e4d196424ec49d0e2f5544a7ea2243555dd278a83fade4b23b6b13f1b0c1a1d5d279484f916ad13256d43459c488859458a19fd3eb3292169b9c9e2e2ce362cc1fc87a1ca607972064f92140c7b5a481984cf4f093d0c49a86c18b8af818a1b2e0da2dd0cf249c93c86aa894fdfe8eb1)
(k 7 13 0x2650b182314c18e93706095aa13fcd4578a1abc2c48cc15488956b15329f182359355081fd3ec120646d3e9ca862abd177a7887ab91da891d0569673d1331d62843c8c899289f40e2a37cb92345c8b903c2a14166ad9e842a7c998eb145ea0715b585261e2a34940ee3250ad4f849e369f2d89ba7e071521e85856d5c2cd5bc3ad97715b378acd4f214259cd493891a7eaf210b39ec5eaab1))
(br 132
(br 88
(k 8 14 0x931260ee935e8895982a526772cc5f0f14a26e7f9c84497a2a4ee938799c11c77224253372ba2d66ad08e322a1a7887d0c2df9f58ed33b1821fd677510f55636155cfac7699dd6ca195b8d84d6d26d20a9a9fd219d99c449710cb3b3f95585a1ece0a67d194b385ba7a244ed23adb2e57093153b4c0e862e2aad6c2b6d2aaace7677ab850cee046671dece93135b3c2c62a1e2b49d882ab6cea51435ee5ed22249dab6ab5b938b32948aa7a9495430a9ee2d973f93d4a5262538929e67d2f44dc6b75d17190a6a5593594ab66e9f)
(k 7 11 0x951fc123879e5529303fd8c44dc66e16960ab66a3063a3142aa862222411ec148d52484609a49094512c582a7c2b5825489512a21d3ea110f20d5b9eaa58a40c62a92416a2612844beb62ba9f43eca536172144a9427d5d4484dd427f28c9f4e62a305395e4a125eae8d757153508aea7d124e4d727146575714f844a7c53d429387d9e16bd))
(k 8 11 0x56c10fdad34da2d21268fade34cb9451228e8952c840894fd6cee20741aba8f2920656827e7281af5121528f0ee5a445cda890d247912a9a08899086940e529f62b042aa89908932b48d90f888a92768990a7eb60a5556429f117bd889abce6a2087d9d6665166166652b49394f19f4fe5ea689adc849088ba251119744c86f227cb34ec44d0c9da8785023acccb5b9cb068e4d50f2870311badd1c8190f40ed2206adadd9e52b1))))
(br 100
(br 130
(br 134
(k 8 12 0x12f139a191749c8b85d1453f4321893d6d362d327a5cc4a192f28677b3846696a1b0487cc6ae13db4a1e5ad6e4f2905f2c367a58b522f11054c5c1e62f39a9927a5cc67a4bc43c8c13b23458339ec3e85747917234f89cd844fa6ea727adaec534409364c61e054f1a9badcc64f695489b43c5d953adc9d6a5842a4e24bd4b88a52a50ad369521815a6e24a8fe6d9ecc65a48ca9cc4a5ca449e620a2871532797d6e42c5)
(br 140
(k 8 12 0x5148d91b5db0416b51939518dc542ee4e49cbe13f5b2ed0f232722764606938d462a2af2346d53491820db3156809fadc9cda951232973113f5b938c109f9dcc68ebd5d9270ada385da551f3b8a95b2a25465e14dad9de775713b5d854a7eb7272763192f46c2a8b33b4fd1d8b2128e54434a2caf21c62a53579191503f2bed7312b6258afb5ca46287794d5c8e97f2ff6b9888a9865347a1c0c426465be622433110ec15d931183a1a631d588c52251d0da2433bbfcc465c49d39a1a777f58b068e544a1cc45d9439cc8e7b17)
(br 98
(k 7 10 0x14a91c3c4e84fc3ca8a2369528a4d44a4a1e464b484a5b5398af488a462a6a1d46631707d274a9287174f87f56d37030b53e89ddb69a4bd531773b988a9cbca9a5f4d01e512bba9cc6a20614fcec53d4653ea731a399d24f3128e2a64f2f1670a93dc9ea63b8a907b3e912bb4fceeb721)
(k 8 12 0x60d74a192fb3c0c2247da489b16742d24a24b6222a30f05952912bd25e184a19deaf0394a7412b0f4e87905b43e8ea53e95d4b44c45aa5aaea94fa22cd2a7d5b479095359ccbb07430fa277695290f4e54391cf49d8a1e5d6760a63478b8951233053b971534a91215cfaa51435685a72f43abca606b1123ab82d8fec112312d3ea94c34927a294c13289f13e670d25253e8744d4d7a17398c9d1b052986ce23d8b0c3679d8b3cc6a7470952e86509f33a257a06721d16127449535d4fceca384d9136915d5d54a6593d4cfb5b9089d953cbd1c2429fa393d9d921137514f42bf514db049e9492c4a4a7ea289a9d9e2ebb))))
(br 134
(k 8 13 0x51ab45a54a03315d176956d045192a254ad36a8421c3594737508534f6b94a96713e988e21754d1d4da60cdd5a7f1160be654787d4f9153041764e5f50931021d3641a9c5419c4da1d8249c9392748cce27d0fa113e9393748cce27d0f75209075b4a89bcbd15083ada6c5162f3d48c4864e57493acf612429b948b4a43279ed2d4abb15f58c5789b5cdc66e52c4dd0c59d37a58552b6872922eb0aba5688be0e865dea73d0b8c866e21e5e05594a7c90d4e4f5b5283fadf4312fa1971122d49fe97290bb8ba961fd6fa1cf411ebd21ea61e44f97a9110e6db48a9af4a1dc50f3fd6e6224e4c52d8b9410a55192b719bd4c2b45e90f73466b222f534a66245e83438a94124e1dc87506fe5151913e087d5d5d4677a1d94586969b97113e7fa1ca454c77478bd4f92513ea143d6e46c5)
(br 146
(k 8 13 0x28cc11472f2624c5113c9827f1462acb3a8d1e55cfe35c2c4591e4f87d52aec4be2a91827e6e510a6a54889f28c4a565cdd9c518a79a53f2f98b14ad8ad2b81dd076714260cdcfe12aa50eea32ce7f858a34bc5f1373b90f2307f21c5751c549e95aa56285f12a254cac127a514caa55dd4c0a19ed6d4a24ec109ba98a159e7a46c670574fb699dc9c5ecdeb6a55d81fcee9383fced82bd0f64193b4f64e12b3b58a961603cd76765d07d309222cb3b4bd3d5752d5e83ecf49eaa45c459aea7c9eaf6b6a509bd4eb64ee162bb3b24f0bb88b3aaf3b10b55cee4ed0f4fb2cc58b2118247456ca54a858a18ee1ac7f43d9ca28ad254ff378a83ba6c949191dd3f5712212cad9ed3632e7f22b832535b4fcdd8b03)
(k 6 9 0xa0a9b3722e858b18aab49e92d2773d98a46263574de062dea1cf5238bb14ab89f485175d8aea2f3d0584bea8d763b236287f0d2a308597cc4c140e2abd))))
(br 140
(k 8 13 0x8e90e1768ec249d276a8cc4d29911e08bd44a2999890915b23040a4d5b312faa4908bdb08aed4521928b7abd5a45417a7721cfe21d47091150515ed44d29d4c9230ae7720c5da2440847c84f617512127498775c6b65768e8f2babb36a6c3b9060ee8f0ee4090e462bb4d20684cc4da0add2e1b270bb033d9a5520fe992248121a40d1b2da4228e8f102bb36aa43f8939b53b40ab45fe2e86a1d829f08b89b8199e8e24a6924b0922a84cf43f90ebd4f8931e48a82075a39cecad97e4331093224da0fe9b24eb649e2b09569170a8d26470913e4dc0e3ab1)
(br 134
(k 7 11 0x11e43d2f4997d2310f988699185da97278882b976810f621f5b36a6e429f1514fa4250ca1c9e5224e87d6c93ca53643d314467aa507924e818ad349b6d22ed5215d5d9e424ebb43d36a9a8847536a917681948abcc4a1a830f26a98c9c938499dc11e933bd061e528bb1775114387d6d36a912712193d6d67a58b8da4cbac357a1ca53ec1)
(br 88
(k 8 11 0x1133109b81ad41f54a0faa50bd879e6622f652a90da14ab0d043695b31bc89391a56cd503b48abc0e52c11821e4114da8956a1e18352a628dc3ea211254a7c3686d448f2adad82b4f214b6744de40cebd2b6b749a3c844f8aa963556769f135a1c3c1fd3e8713513f635567650e1e67b385ea4c25e2f503a1a272e9f0ea1fc574fa1c13e4b24d03a196355676287971264fd3e4677ab8a1e5ca8a7a9315a4d55d2b4a94fd6e4f09)
(k 8 12 0x40ca9acc93a0621f315445dd6e429f05dcbd4a24d5a0c6611f4871674386716e4ebb4faf4908fa2433b2221f6432705d339213ea26b643c08a7ddac869a426461366d224479f4225363e9740da8f4d94493aa22b612699889313e7d0fb6948c4191e1b52628ca7a3cd223c1b53e893ecc57a24d4714d56e233d222c69762d311484b225b1128f213789f21f57153486b72784a244853e444a9c864e8b92145c13e93878448fa9f5dd9c87a22126434733a6d4aa90338f2474f69b548908da6707b4daa5094a8a9254890bc8828f5492a5106745d128d08d4d846c8512871934c51b43e2e26c8d29e9d082ad9a917819a406d27d6e4e8183686d3da6d5211e9b2b61211b3594a953ec1)))))))))
(br 89
(br 128
(br 161
(br 87
(br 106
(k 8 13 0x237170669ccc21cd3a8d0858d8b8a9b1946e7e46545233712562e1e44dce61a75136136cf4684651e5711e06ba3b6d364709b23db615d46773aae456d3b938db8b91d276adc9c9d9b7732362743acddb7973b88bdac1e47725cec9dc6c45cdedb5683592b1711747692850ad254d70906b6d88b99e690d30d4e5460f2ad82c549c8de08b926727728e9ba4e47358e69d4d8ad4d449e0a4b1174d859e731735dac82cec8e89bc555adb8ca048b99e20a3ba2e7508e6b2588b91567a6c267398b9aed6464cf0b528e2b3504b3b8770ee5b2ba8e1cd9f179d88ddec086778aa7c4ce2e8c93313b458ace5b699)
(k 8 12 0x6f46c3c8470993caa4de9b0ea22a8bdad326b1224ec6b22e9b4a94622e93a448b9173ba6d1b82b14254de258254df3b8d84651734dacd6cd2760b6474d93d0df474e84ea64435028e89d4cd644881df069b0b73b3ac15a22324da04a30493ba3615d472445aa2ad19dc158a1dc8cdac224b3a04de0ef27141b3dbd472588d049408774490cb73b1479dc6d9a9f03ba7cea358489326b11e4c9154f9d55a1244312e6f0527722a8ea04a0a653a1124a9bc1137f378249d49d2842ef3382a24ee9f034ccd672fe97378d60dc5b15a4323a2b4493492c358cc13a4b11dbb90e669f3ba044cd678b92e11725ccc7533c0de28b5525cce2e14e3635a6d35282d764a893ba359adb))
(br 80
(br 106
(br 140
(k 7 10 0x4eecf3913d60ca2dad3b938cd204bba5673170dbc199e4deb236e9b3f04dab62a22b372ab39d68c12368ad344fb34b6139b5c5c49eaa2cf39b5cee8b49067a76798a89d1171f5813cab67215d5b2b79b36e7f35)
(k 8 13 0x9fd5c9fcdc2b99e33ea72709dab75393c3c569399e9392c4999394ceea1fc5d6729d58e6d3604e95d63390af271695164e19aad2e73d999ac58899dc67a9bb58cf24f4927a9c95e760c0d5e8f390854d8214ea589ac4e5365f4b89ece4cba24ff336dc5c4955a45c892b43619b499d89709758a6c77127ada8e20cb3d24fe9f0b6b785b3fadc3b83b3fb3ea61fc0d2894f4ff170574495a970f2bbb2e776dc6caf8cf51c4c99f27a989e879a0dce2e2b4afe5d3b09b67dcc2767f3c97350493d97331726e26ee73f40845a8cb594dadcf4dd1739e9754cd469b868cda6d5b0bcab2794ccee6a26a7f4cc56877458ad2267612e3ba04994da8caf879b9845caa9b6e93a08bd94d27956ac4b993b15f3eae6772240f502ad58b369315))
(br 102
(k 8 13 0x9f49436cfe6789f4486ec5c4fad44fa155a4ec3fb6cab27c16d3e5dc85679dc4553e8916a12db693a471b67742ab6828107a36cab8b84aaac27e2f55a083f87f4fc5e7a1061acfecf27d120b47f2365554d8bb6c46eee42977216822931794b3cee8d056a165a1698bca68a2a7412e645d2756d662a2534526622f419bc54c0aca8c88bd6541b9c948d92d42a2a81d689ca3494d15152522a90a155cbce49d9758bd0493d662a8111bb293d216aa23245a284decb178a9b73222f290e20632d2e9546791996929a2a1445e3217245d9424a259f25b884a50b551733b91b45d5a8c9294650b45081568ada088910234ab51b0ab56c9ecb15a49cab1)
(k 8 13 0x13ead2329508d9289ba2e45e9a8d86b6ce51175895922ab19d835d644eac5560472d8fe9f28cf71351359ca762e27e5f1592e8e24cdcc1e5494e6ca13e994e6b3978aac5362648acd44d62aa33dc4d65a13b458d9458b96b0d29c93116b3f8f269a4d941172a9e6929ccd4938999883f9e536081a49248b9e4be2741b9fc4d5327934d662ab1569151564253f292a69a94505f559ac2722f2fa562e8d02b8756e4f82b9ae620b69f4da643c9394e8cc92b592b3358aac67add)))
(br 66
(br 157
(br 103
(k 6 9 0x293271321dd8a24e9b6ac546a8b9d4e4f1b0f22652a0ba8d1bc4d9fc6d9dd8a1719eac4aad059a22c9ea6dab17)
(br 63
(k 7 11 0x2c4a4b341b6b16891b1b7156ad1c2b6cd18b5719a628cda4d9cb62de11ec633066bd915ad8530cc43b7a7c66a4b576d9dc36e1233f094566e3546db4484a2b37084b35568fa3a5c4f98faa8c54154103bb1b6da2354abc3d1bd58b1344b5b546053711d626a9c68f171aad091ba491baf8a4edc8a91546e9367b78b3c56b6b7)
(k 8 13 0x1672e2594d5cf95345e1f3701dd69b2b15626ad5c8bace11551a1f51165cfd166e163a10c536eca43d2db8e4eae3d21eb38b13562e2a7a10d5b8e4eaf8f20a124e6414ee099344c54d8a9a2f9318a4148234da59a9f2d813ce6b71054f8a49e5aa04c9b5a34506db2a92c1589dc963751555c9c4f8b4a8ab12588ae0db6424096b136e1260d3d879deae07124a1e7309f2d9dd6e04ca2d63091630f13e464963046f35517670a096cee08e5b1dd16b717dbc92a325142d8db219de2a16992a321b1a27743eae49459f3f1543c25d3e2cf9f58e2a8786e6e415710c52653e45d9c5a59f1798116282da5674fd4c8a84659ad52cb59cf860e8b19b3d264f5b2922361627149efe6f8b8810cd34aac454cd589bc6a88290c6893c6a9125b478d12d2adb34de9f2386d14ca491b8baae36946479bd2f47)))
(br 171
(k 7 10 0x3dcb70cc0da9f3a8b1949350cd4f963290de0c94858ca4662dc4b8cf066b0be299473dc2a73acf258f733ea616e67cfd0fbd894c650f24e1ab199a866ac65383ada2c204998ea2e25c994f4a32585f0bf173dc7b9dd9e34422475ac9e44ca2e953dd3e9b016d4fda6533386937136424ea3065297177999de3a141b2a1b3519b294fc668336e66fbf886a3b512d2cd3bcce2edb)
(br 178
(br 85
(k 7 9 0xd26d2455adb091238914bac48695a0ff174363a06b10e4e473689745db70506b5484086954c752a49c35d14b3a449492934b041bcb735aa60add04f91e4e4b82e67e4725ee62e4aea34b884faeac67a08f938a0c9e9249486cb43791f27b49a45261e790d63989724e4ba3cd20d73f48ca55acd)
(br 109
(k 6 9 0x65cf70cd4f96f5dcee0ef6f08920cff971191fd1d2f1b0b4ca65a12f3f8e8c58c8469034d23228d727533e2b370cbd8e525756364e6a5043b877cfcdd258a833f1ab4c95298d89712e6b33e7f17)
(br 181
(k 7 12 0xc558b064365282c9c3792a11c4ff064fe5227f27829dc12751b34df1758937147274541de7e15a5f93c5d9e2a43fa544dd276a88966a8d6e6b07b8967724e51e2e6f58877678a94744de8a2a468d1506490dd3592a5b09e3ba8d6e8b24e1d4ee05f25c9d1545d9e18b290f27b9d445d2a7bd453e9b)
(k 8 14 0xb74fc495159fd6c4b48d679173dd3e9b0fe45d472d91725c679dcd71b11543eb62048bb3c8b9ee9f4d9294fc33ee6335124a55b178d86c87af61ee9f25a20a7740b3d364b16e2449ba5c661dc26e149689ded327169273dd229f16e33f371022065220e0b274f86cb61b50f0a96792c3dd6267a924de3b7b1370549de4e6f5892767852483a292449d525b43d6f5b4593724e4b20a23cd241477408b946b3c07582c9c5e12b3706d82b172745c867ba7d378326a27c9bade4a13eb1066a7d62750894fc164e33c92a3b7b20a9a825cdab1928b12dccf93d6d1624e4b08e5488ba8d8a6ab3c9e8510ff174a83fc5c44c9e0a9f4d84fc5c970b9dd62e2f1626aa244153e58ab41fc2b4be97588a3c9ca3c5d3e1635b1627f5b8ec8b87f5b8a91789f4480f367b7967ada7cee5b0d549cbfc5d9e35482c9d174fa6e3753))))
(br 150
(k 8 11 0x3491d28d0212b194f44fa6d32dd1621ee9f4d8a9ac6360eab14349f0b1cc881868991327d4f9dcf76db14348166aa5d8e95d46875236690d2b72a69f44811d9f2713e9724e4b93f25ee65310d129998fe9f6d9dc4360a20a4720b6934a125245a9842d6828e8694f91e52ad408a30ee9f055e5c55dce937f2d65589fa5c3ba7db6470921268a3f96b0be3bb6d479958b344c8a4a1b2913f1d66893a251b24e4baac44ade0a12c0ee6d45daca9c6c49c8e4baad6227c3f93f4701a4c24742771999774649b3fa5c13f37239ddb6c1)
(k 8 14 0x2043bb1440b343460a66adc2de0a6093f4dd9aab1a256c259dd8a66ac48e8d54a6ce1366da0494a366e4dc3592c6299acf3988110540b5451652b11ba1ad9aab147157378a97f19a2b667478d86d2e07767a2c3b8cd569a26b1ba66840b355a6886c13acd3b8cd5686b689cd6e1fc5062b33266b7066ac4d53bd9c8d91599d1c356321aadb1aab18a89fe0e3b3723dec5d49b54840a6cdb628559a44a60a15a6b36c56aae3a81668db23582254c16ac342c4b74a60a45582414829a59a16e691626f096678de996aa2459cee4656e5a5539382ff479986cb3a4f538d88790faca54689533fc15363041626f998b116253b081bc7f23a044a60ab15686915a3eac632cd5593328e45667370d2a886f66a5c9b95133666776da7cf7)))))
(br 59
(br 157
(br 103
(k 5 7 0x55c8ac5d36b107f8ab6c4544ccf4f20693c9174dc5562d524a56952cd)
(br 63
(k 7 12 0x19ab70d12d4c548917067eb73768a2ec531eadd259a9f0cfd5c4b757372326fe6e3562e575882deacaf949b39153448ad276f6f5ba2c4088aa74d505584922c558803362e7d63370c558d5d3e9b09d199190b619c546a8b616e2b7b0338ad6c66833298876f4f8cd2b725ab99358e2edb)
(br 173
(k 7 11 0x2c5272ae55c20b535273f274f90c4d449d5ad12487e6a96e22a82ac48291541562d10cfac692d52ba2c4c96e49c46492e7ece1ab491126d93b353e0b7589494fb34524234e6994fb545e55c589aa415a3272b96c2ae2f198bccd428a2249f36c573f6755c86db)
(br 183
(k 7 11 0xcd3448a9225195c6a845ac44690d9a5b0b8ac6d24d6528784f43473ac8ac727358cd5c8c81e96e3608b8c8a096e2a16e36792328a85b8db473e3152507b1b0991e935a2983152689911ab711540a829f1094573e0793462a27ecbafc188aa7c506d2b1d592c46515c1b6c8767)
(k 8 12 0x8928c99132b72ce23440ac64e9f09951831f0962d5d6255d8f1621aab13cc9d3e9b0d54e98a9e86898a1e5176ac9e0a2344164e9f13e49e92d5668a2b556755c33512b3aae71044e4eaf8f2ba496e2514a2e64cf9255158b65a988cad315a4c9d624b0a2d9419a6ad962b37cf8b14a4d545eaedb10510548ab56220a8aac5a255c4564f49162a486920a589cd33176a8b520a25b3755c8ca8b2758b149a8991f62ed52d89ab546acf40793473e6ac5d5393c142339f25b938499f8a929466ae0f2c522b4928a45505b4b464eb12588ae7cdb8356cb15cfcdc8bd5db657)))))
(br 171
(k 8 13 0x4743ddb7c9e0c58c3caa8182ad23acd58858c755933dab838ccfc171589fd1da991d02599f1ddfc64679ef37c189f33c9fa8cf7135567060d5ba8475ec62d97073f8e8d11254b6eac58786ae44514c192a6635673838bac7369b2328784fd63190b14d866ac46729c1d6c46a5a13f8394a3a25b3518366c337375b125cdcc53f291294fa1b1d99819eec94e0c1d6ee306d267ce486aaa9a88e8a8a361b7762cce2edb)
(br 150
(k 7 11 0x2c58b773dc15a571fd6233d9a7289913d5850966adc414c528a99946cd9fac4d62c458b14e54ddac5c44fc1412f6527d62c5336a71b066dc6ee252690629fd3e31a4da9dbece57cf70692e61b7799867d8c21a4b0c14f90c6095f067bb979f21a8ecce6edb)
(k 8 14 0xd111d33f2e59f073f08aac4679ee4bc1cdc3dc94a677711519f1d589ef37c1aa623ab1267771532d22f917835884fb149cb560b17cda6c8ca52b3a1e21b2928a94c9f06a9d6c2ceb113ab73599e1625bcb8456ceb1033e8acd6a813b97a2b560b392b727a9c6c998d5cdc1ee99629aa2448d66b3c28b058b8274d3178aafa2eb3707e246eb176684fe334526f15b3ac42355a608b8a748d669376aadcd61ab0560c519ad6719a6ac5c355321aa46b356e45d1947458e2e679331558cdd1633d333dc8a8be3defa23a33e2ab145cdca8a12315511ac6ab3e7e1629f99c5d376b0cd0e62a4cc29a9cd4edf678d91d08d19a81a69a53547bd9d514c99f159b92909166b3c3572e9a8a884366e0e6e4d6139f26267c6c435822358a112b12728d66cce2edb))))
(br 52
(br 157
(br 104
(k 7 10 0x374c522a28e9b95d1762b6c4b969465355062a27d8a165368f3156eac42d315a391546e2e2a44491eab0aea47169f93c14468971fd6e12e7522a7f558a2ca493927c5c143fd053e0fe9f17f2cb378aa5d62cd)
(br 102
(k 7 11 0x27cde3b6056b06f6794c14951d1f2787887d1e37610a3c6e928b9271561024d4fc148b8892392eb14a4de0c55253e3b3f833c6e3b19e236cf1d9054a557492c237b6d1ead096dc567a388f9b94529ad54162e163152522c5ab4528e8bc169319)
(br 106
(k 8 13 0x1162247fb3a8c6eac41fd1adb1174e9830513927327b08dd455098c833e2e5f1fc25a5d3625c4e64f6111546cae43ce60ecfead14d8489712e5f8a9494d673190cf1fe2e24e5f28e7f2384b4ba6f5a7909b8b88da74a20fedb468891cc589fc6e22aa312e234fedb1084d62f6146446d2e4cab42f88bc559e6da6cf3810b4d262a28e9bd263207f8ae7c2fc9e2f6b12728e2a26aa3414ae46456e6e4d5a915b19a3c55b68f)
(k 8 11 0x22f5d449172c53626b4749cb5c5d1b0522a4f9174d49aaae0a4552922f056d89f22ea99fc1fd224f95c9bafe9758ab45262a2766a46433c7624556ad0e60f3156793b594a81bed694a742b58212d3a9f8298112e7915219f1729d84a399e27317239174ba6c105b4a75024889cc14878db153cab4a291527294d16929ac6562dd0db568db8c9650a32c46e9f2b621f4167d4e4e054d959e5f01ba7e8e4559e6f1362c44d977222449bb28604762dd9d3e7f8b88b8a7611468289117f37a7d62135a3a3db6ad24e9aa2e11f376dc64aec5))))
(br 150
(k 8 13 0x1272a5322645599e175394caa6ea7b91918325aa622a973df369b3025489f9b6324fe2aab055ab49b8aa336b171a9c6d62dd16b3dd3654e3621aad464152ad147199b95cf76db148d82246b86c9c12d124d55a4757f46a5d565244592c949459fc9c5c63611c974dd4d6213e8d20a62d844ba6c0c2ab4789726a6146ab5b6c10964656e274cf22a2755a8cadc679195ba2ed654e364e413a5308ead4090558a7c82a530d05be6e8a15b8b2dc11f169799cfd5623a4bd8408e81218de58ab494c65b6cd)
(br 104
(k 7 10 0xf723a94b344682462f053dd36335538da7c4559a4cc23afe972671782aac594615696527d8a415374a59adb08b11524a6c264f2549f5ba27d8a22c1e896970929f668791fc3ca641bcf254ce53fa6c5f44d62a493ca5d5ab1)
(br 140
(k 7 10 0x2eb0520aad0b75ad5b1512a8e88dd9d5b09112414a2c5e729d0db15ef61528115224e14ab522b1b284cc249d2453ec52122662a2ac4755727272cf4a85493f6933e0a43c47273690a2dee6e51672cf15bc191555c9d62dd13755a72514a2c7445e73054884fc145356ed54486e8db2ad5a4717582983a2c5d62cd)
(br 86
(k 8 11 0x4a43360c16f338a8c1cde3a4342556edd25228d625bb3420b3999b562f6b09928f058a882b562e39472ac458b54be49d1d13e6ac5efa19e4162e45d27a9b761e9b22a5888ad9c4e8da48a54273678bc15ba23add24e8ea541696558a3b1504fcce2e27eb14bc159aab1453363a16924947371372499b338a84e4f20df394eb542d2becccdec112e21a44cccdecd8bb6c65cdba39475fd67cd882ce46792e5fd678b86c4167293d4c255056e91d45467c159aabd590520a6ddf4cd06b66adc4146ad96731728327c78b70d6678dbcbc5c27e2f330cfa9c9ee71b)
(k 8 13 0x9722e4fb6c5888b88d8accc4fc9d9a23b3509f46c5582ab06b1842acc267a559a628c5489153140f28b8ab7449eca23b35622d2b1030aad9a6da358211558a0a33c54ac52add29a828cf4ab343588d6db54836118214d8ad04a6a528d08da7c9cb6e6694c159a5151b18245d3a28da44c899b6e2e938db8da3451d398d8a8ccc237a966ce62f056aa2420a1329567aa41ef1545d1654c4787ac5ba1629d11558b758254cb2e0c2fa1a06f54b3c102a967c349f0bc5cf76284c99f530baa0b392f8db4157d0dbb989d82d44204b1cb9fc60a1a20a9d9c97c2f1713a4a8b126492256a2254c1276fa4704cd3982a7502117a99344b58a5daa9b))))))
(br 45
(br 157
(k 8 14 0x2380996ac9cf2474fa6c59c2c59a37939bc4f84fb34c53544f91e4e8f03eb753220aa9458d14dd3e0b8ac64f7f3791555d274795c0ea5fcae8b162735bdbc8a88c99ab74d6ae495190cdcfc550f9b8cd20b5d10546962264c54fd9c1bf4fb46ce105b4c9468c573f530818c845562d1bf98928b592d233632d5cfd264f5b066a7c579b82fa6f7355c2e6dbcfd9c337423569262eae2e02fa3583050a4c248cb052ad51ab9b95f23349b3b356e7f2ce4d4374cdb4c5ccfd9d622c466aac45455da73f6715c5886da55aa473f8ab1562ba34238992bb551e127668cd314938bce637162149939e5aa6691c3151e3995d3f47)
(k 7 11 0x3dd364b1367f2ae152dd3364e6f0cda9858982473dd369f2e28caa60bc11d35cfdba66c66d68dadc1529504b9b86d93ac5ba50414ec28cd259aab1374a9ca0573dc836119f9bc658a11db0a33373dd9adb))
(k 8 12 0x991024ca8c4d68a8d8a98eac4848db5c91b13e86b6c588db5c94ec2204b1162735683aa8c5947358a5d36c539444a3a27e0a2e433e4e4b8b29251d2e4a76116e46d3e8913e14730a7c2ae3b371b89f4fcdb2386b13a5f11b4f9cd6ead4090f4742063a8d94c14cad4091646d13450814e9162052eab58b348e91d66915265290a946c75b6099a9a54625124cd742ad130d8288ecfc26f06a38ad2bd4c8ed2562c1)))))))
(br 173
(br 157
(br 106
(br 144
(br 59
(k 6 12 0x11aa1082a732755cae99046e7caeabace5794966a7c5a899142cd579ec49e921623cab6be1a467856ac5572b9cd328b26a0f29290f3e16220b9f21a7e4e2bc994e6ae9b21e08f92da42ac3eaedb)
(k 8 13 0x971821ed2a2baa69e53224e8f2dc9729d845c86d4a9331905c92a6d5348e27e3f4ba6c2ec7f4683c8fe3b478474d89b02fdfdb69758833d1e734cab4132408ec3c8a394db60c2ad264768f2b811aad2bdfd670db4b927b9849d36ad1f63299399670dc10532573dabc1fd6e5253e27c1e73f370b74a93f270239ecb74a83d8ae8f4c88d3353e41b084aae43c8791ec2b9cc82999e8589029f1729e93d9b89f9396e95095368fa998c85f27c1f87504d4c962794f85353d3ca7f3e474d96c2994d8c88b569192e2c49315c4c0e27733d2c86113d2b75a7915b3f9a93f1594d5155684c9f4b99e9e43f8734bb35621e44f434ab4f24703cab5623aa5d36a1))
(br 140
(k 7 11 0x4dc10a8f9b8331fcef670cdb48b18ef67a282725b5899b6927219b9fb0d164f491a78a955b483db35055a973162668adac89982dac66c468a2d51510566d56720da4153b8d0b5829b76d0773687b57858a5db6cd92cfc888ad1b74d848991e62a0b3d5d32b136e7335)
(k 8 12 0xdd9f93f82da55d06dd5d37392721694e6ab492af358486087b26d3ab1077b9ac2cd1674f8c2a73692bf459fc1623270cd575359389d12edb07b3bb367e5a53302f062da73eb3a7e4f532722246684bb34d38505fc2d76d33f828b4cdc4fc9c58b144a8aa9b563351475a4d22ab573bb6e132516e1ecb7b382eed3259b9052b3450795889f66c964e4946255993ad482ab292d15339f969415331626685d9333cabe05a73b4ac45a4f2cdbfc9e922e62e4999e9e40db8d24f333cac66a1b41e6e73506627cff672d211b4592a6b47125b1a1ea299f044a7f3e5c6c725b4cddb715)))
(br 102
(br 88
(br 59
(k 8 12 0x5695f11d6e2f2bacf24227f254874258e6e27f832ba828cc03136e0d9f298ba139395c2b9391245d4687505e5744857508484925717f4cc3e5245eb748862e4c62e7c496ba5f64357242526fe1e429892912baa9a9285cfc9c2087f62927a4d9d3e5b24a5a64233e298869fb39634850f9bb6c548330dd222ff2717f9393c4873eab97f9384cae2444f55c4a43e485491b89e0df3f27999554fcd090a92d7427d8529319b3848cfd5f13e6d93c145e7b)
(k 8 11 0x1870cc8d4ad2b8b7079cf95cf72711554e4a0e69f55cc09a250a5c55cb6b79085b22c3d957490b61136b3d85745c864f7f07d1ec4f96cde20b192321fe2b8b02f3d84f4ada993d175f09f2d916464f7495bd9c06c7b4f8ab1ecafa84fe57d6e36d5d22a93d4c2868e4fc84ae2a7150b4d94d3214bcdc51cfe4555d4b92927319099a7cf610aab22cdf27a496914315053b0c44488929b6d2ab889244a12142471b11a2c667e2b47f1b6970ad82a440d4fe1ed224ba244592227a7f4f96c2b64a2ad3f8aa864247))
(br 109
(k 6 11 0xb29f02bc16437f24a94d9c88a42282810b4a228f2b81449a4094c333ba7e535724208d90d848582815d1e9f94d1c2238d8aa4337)
(br 85
(k 6 8 0x22a6911e9bd7493d9c8a875829250da99d8c4e5a31588cfc0eb459486911a7f82c844164220a698c8239fd2e48490e9c8cd9d6e0d18ac464f49)
(k 8 12 0x2428d05b22d52494a2c64f64091b2901dc453dc967f1104f6c27528a929a6521232724e8582828a458ccfc4668e93d2423d6ad188840a33114142260a586224a51104140a221b9b8dc103111679fc164e4f442c14a4c468e4717f2fe371051be7e4e574b3c145e773d92922a90e7c494aeca4ee4a6435725220a8ca3c8291e434733eab915b3abaa9a43372924f64254c1ba812156a46b46220ee9110248b1448a260b272da7c5fc34d24e64dd673f8a995ca9d7c2c911b0a442ca2a7f0d321458dd5844893a4d12594a226905e2384693a5759c3e2244852917a346ea749e770892543ca7c9e5248e853d82ca341d51a771059390590a2c1fd1a95093cccea1dd37293673fa7cb6b7))))
(br 110
(k 8 12 0x732743893f345353aa7caaa6acf1410b79ccd6321364e8eb1513f4ca6b19aca54468734c884b3c4c91154c8acd4ea9f3c88ad9d531338acd4bb3d24e4b8974e8d112e3bb048a84a9151560b142b453348bfc9ce651ca9c9cf69d4f89d13a735bc14a48cf9dd5327b499393541424e7b0913da53853b81b60a774db0455e6a24e9b82ce6221579ace4948a9689271226096c55d61239de7f458c8b5c642db44459dc3792e17f1782f3d93f273ba6ca487e25cb70bc57508b5afe1e4574fc9c4cadcb601b45f272ba2c133272b96cee732d64e416a0ab2d25353c9454ce7e1164b9b479689a62ab1)
(br 98
(k 8 12 0x9529a94a4a2b5374666b2111530a4e45430a4f19ac84dab44689ba6c4696d33159085a67e90d1c56919182699293515b21bf84ee356d5f4349331588c9e0a9f04fab48e27cae0b297d5a1152fab722854b84f95d9b9a414eba4709a5710a5487d23522773d8ae892a6b094555a6925c15b9f2199167e1e938908fd9f19b27c8783ab9dd3613615c489defa7d0573983ba44489376508e244ee9f3684cc54bb5d0ae26c2b8e6913ba34b6b11574b9159b82fcdc264de4dcbe97428398aea6c9d3f884a3caf4705f13e738acdcd222a4358ccfc3c9289f0517a69fcf90e2b672429a8aac252192d5ceedb)
(br 104
(k 8 11 0xb1163090ae8aa69468970e68b26c5952e6958c8411e8d9392102b8ee7590cd53eb513e0693c8db8c90335232a0a64928b2a6a79bf8594be974284cd9c8b26ceeb15689f26407db89e53ea0b6c9b8971890a1ec3dcdc45c9ceeb14ec542f921bf89922c7b0912da7cdbb386dd9490dfc594d2486fe57a384ce4a1ec2996e428d2669ea156e06916d1a8f1d422d1ab70994285308fae95b8b161aeacf3d3a82bad4398573ca35769f0991dcf25486d07934c555a27c8b04fcf4b6b742ac64f05)
(k 8 11 0xeb211214f80d3354f9d41b73590a3408b9f9653c9de422ca778cac55b2504fcd55a234994a8b9a6a8d1354692a99908aac444ea644dcae2b52e1fcb2cdcee8d6d85b96c234ee4da329d0d20fceead58c5445456c86fe22c7b0b69f2c65162adbb388d0ad90dfc36cd20b721bf95e8e1ec22cd25719f2b9394d826eda8d274f67709d34aac27447876ad3488d0ecae1b49d26cee9f9388507759cf614e6a9d2421df4a2424157ca614c2d9dd2201f3b9ec5b2fa356f05))))))
(br 141
(br 164
(k 8 15 0x3344eb549cab294ac4aa9ba5352926e8d5f1594a74e272d1af9194f5aa6b10f9e867d129c8bebe4a55fb388906e6b07fb3a7c1fcd6cf819a49279dc98dcebe25277b38bf4eb7033499b9d16b267c1dd637f61573afc9c1b8d52b89e84e4d2a982b74448698cb46cd044c159a9f1055a67228642d523d1c589a22544bac44e68f056e8949a45055a8116235a5c2548d11ad39ec5eb7222489590adb2d7e8b2766aac33521359392737f0916e8bcf61ac27672909edaa27294c653e4e48289edfdab21082b349fa7ad59091e8e244d3ccc6aa735f0414ef39e1d9c226664c6be17c2fe1cd611acd37450b56ce8314d6a842ca59a9f5bdac0ec5084657105588cefe33f3d0d590d7d6e0d59ca7ab7c382beaaa6563311aa454d54c8dd3560b3904f45ed5288dd4cadece20b39a38d54546a99a0ee2ab9fb3a64cf58d164f53)
(br 136
(k 8 14 0x16f0551c16f7799cf45d5156e821515b6b767a4648ca73911637523294a14b56682d6d3e66ef4551c16e7bbbccc51c58dae8b2782d741ee8a5b88ca7c275627b19ab79c8af877b5d164f6719716329a383be5e4e1655c72e35882d74cddf86ae343bb36bf270ae19bc723d1c2396e05e77af82da7e8f673d894c655f1694a48f4722a09f8cb368a0da77136d511ecf82c9ed611c970bc4b8cd23d1d573f27a4cd3d3aabe49c7705d9be4e9b066978284c9ab3d139a6b3427a3dd64ee0eed59c9392e668cef4593c153e3542e29d289713ab356e314aaa2add1678a8d5272cda2d7ca289e9deee4f44493697181b3848cf4d5bb9de72175b4ce413f996886a8bcef4593c156353)
(k 8 13 0x16ea916f2909f939673b8835bdac27cb3b564e2a44f1ac4fd9cee5b9ec2b60a6e8cd20b4725cdaafaac254afac662495474c45885d73b695660b4593d4cac8a2b365256459cf75f6a941b984298d2534558b344b8ee0eecfb5956dd2d659cf6d5b283b9659484bc9562cd0588974dd96be0f2b751cf653420e9a57c0f283bbd356f7328e46539a6d96d6d5908b7264679bab124e4b890ab467cf56e4f5850b198dc42e33db3c84eed513d3556ec38588776acc6ee5164f730792e267b356248449d9e1529a8316e484ef5f6ad96a6a108d9493e4f48cb3411a3ce068f216a82529f669ab210d54fd9c2ff216a9290cf605ab2123d1c2ced59fc9ed649c2cf3f66835b541adab77909dcf6af)))
(br 153
(br 136
(br 109
(k 7 13 0x37c1482a8ac519a219124d8432b83b344689379b2f8772e21d9bebe3543bb14448ea1bd3315bf84db1482b56ee970a8dc54d92925b4a83573dc2d2c58689d1cb4d0a14f8d5396e70d988afe7cd38d3dc712afdcc27ee2a68bbafaa77b9295f2bf530f37101b14dcf9eea6afdee2b37)
(br 85
(k 6 9 0x1a4416fe8d358436be7f046b349e7bcbadc9e89f1ae7e2824fb361b3709ab04d1828526e65311a4fb459a4d54958c9cf7)
(k 8 12 0x334334feb73dc094d5cae97588cd1a25f5b9ac1d4238be3f589ee9b0f216c6b2b8cd8d6771492af3f1ba669ca5b3b95caba7e6f5882c4f73499f3dd221d5296696c1ba779e875589ee9b4fdac3544fc54414ef770bb1329fcfcdc2656266818a913372e9f82c9cf72d8bba6eb1162bb905176b1939bc16c4f132779b813c77bb9bb4c447cbc164e9f4dd4c23c6b9b8cd0693793705938cd20b7713d336a63349f370754a59a2ef352ee2241b77677cbd4e0b273dd3e3144fa93052925249f2916994d5c668c5252cd35aa737173a289ab74316fb29a484489f3bc16a7273dd625dc8d0894f53a4969a1129ea76be510a92744e93cd65c6ba751454959b2919a3e9122c47d4f81b9e4209dc3b8a27d0c13b97d3a21acfb0467ceecd48c156e7b)))
(k 8 13 0x21adb1598aa1add2ee2d63dac66ecd09b6daee65d6e45413656d4ee2afc866e1ec4d8f75393b54a6a6a27b359394d36e1e27f378a827ab95b92ed5564569276acd4cb8d5bbd36437329a9383da7c3b862da53e1dc66a7cea10acd40b6e5216d4d95b7119b290cd172d5b9d34554dbb886ddce9a1ec6698adb949de435726a2ea40836f2e7782b3652077bbadc94aa7278783497b2f8ab1dd9adb07fb583bc14f61413497d562b36b54caa885829ec27aaf2eb72a62e75955c9e2a0d5bbd356917dbb9ef052b2948abaeed55569aa122a9496b5dd55a68a9dfc5698a54c2c5527b66dde0a7790d24157a6c86d64844c93d2704350329669dcf606b4bc8416c6f0b63595e436b14d9086b27a379b82e65790d7c6b939edaa354103574dd9b2904c8ae35a5cafcddab211aa66857ee6d59bc55b6af))
(br 169
(br 147
(k 8 13 0x1252d35f066a7c54a2c7b589d487b3c2a43bda64a4c525a38832d254dd68b050ad26dba22add58857cea4c8bc2fb3daa1625bd7c13ed54d9d46a95a35536cfb287533c28ad5908572b29f8aa646ac9427c5702faf9ecee33d212426eac53775b9a84354b1af887ac428642d56789a9354f9ef754e5334916e3dccd4fabe017a6cdeb10772dadc3b9035f13e4084fad67ea3dc4ea1bb153dc629ca22b0f6eac5320ae8bcf68905a8bcbb37a6c354ee3061b73e2d8f6772b9312ed3519a989769ca8f69199334d51785f16d774509b9ca8b0f37ac43e8734788919a773d8a2b448906d489dcb616b771450cc6293f2e4732e65ca2e7c86774da7e0b11)
(k 7 12 0x414b12bad588c949a947928494ea4cc5465daa1636932f5fb28a3b5535b9c854216e20a9fa3c944f5ba65ee21b69ee5cf7af99706ee7419e4f2f473de0b3188cfc2d2b18794d1d62a0c4cf5ab2121e1d62a2c46acf64365179ba81896acf532afdd642334242753ca7ed592dcd4203fa88545739f8aa7f250cbdc55f9f94d9ccc62337))
(br 155
(k 8 13 0x1354a424aad31435b36530f1063165321027ceecd878335623bc3e4a162a2b14d58c9350c1aea9b198a84f90d334ef0f0a085c9d6527787c96ae85302b9a5210acd033cee8d15a3bac59a1ddab2587860b54534b1b9b363209792b34e509b264f25a466cf52ed590a848a875204995688d243296689cc6411eb9264db1503d8febe27c12e6b239712bd1cea08e6b4cc85aaaf18a4fd9a29ac510f9e97b12f3fa2b3632314afb54e598837f73097afe353a9e84fad2359b4c189fd9dcc949292ae329766cfcbdae213b716a867dcc3b9ad9b0f92868da44eb12890abbda1eb917b5c45c6f77d4ecc45c8c5a2cd62b11)
(k 8 13 0x25266c14588baabacd03fa7d9b5794a1419eb10813f8814fca59a29a7f6aa8447a5211f254a62233490a844a6c2af19a33494d853557a3c5162a1aaaf24b73526320af6aab4578b150b364247a39290b4ca59a6d1aa2b4cdb4a7b210ad465aa24b45ca91915a66c86d2334894655788f1c1a4732ae6f0d866e0a94929abc446aabcae8f282416524191520a50c84949a311cd97c112d53162208cd153d66c4652334a10756aabe43974b9ef3f))))))
(br 155
(br 157
(br 103
(br 106
(k 7 9 0x44428d6a1b59b0f19a136b118935bd80d25751c5d13091164d825ab519b38a4d94bdd9c26d5b91588b995b172f7496685ca6b91132b59ec544ca8e1365dc697b1dc2f67736a6eba5848ac659a0811da3c4c9dc2844e23c1e9fc8e1fc8a9e4ee9b569912cacd0aa5c9e49aad67b21)
(k 8 12 0x14d0f62b95315cbf2d091588996d848ac44cb6ec208a9cd32dbb99dc5891a968db1e56bb9846e468211e4e9b1451e562a692196c643f91e1327725890a6423ac43bab34149d365042ba3c2b9cc2588643c469632113315399ddb6ad08aa366aa99155eca2a5a1e62b65589150d31928c4665a2f6778aac6ce28a5ac3d09ac88d54c28b15589cc8c94987d94123534cad67add1159293d8b8a9c9d172a68ba06824865252492a2a6922ab990341888ab2848911c27adc4642aa25465709295d2273292484a327888cf4c4c6449643612ba2c27b158b8508dc569136b4a6427f0a2a24514ae8b54842b0adb524459a5535089291721489dd62cd))
(br 93
(k 7 10 0xb10994a89f6d83f93e3715d631516a2049d1322649f4eb6c0be854eac62ad1232aca422542b8572d94111c5b4c87315d1a8f06d232692d88c95ce69f6db144652745e1e49c8ca4e516ce952ba56ac6121724c9e43d9363f88526d3eb101694c11d325b47b6e2a5749e8530f33d26eba4f023a7d3753027cae9927abc9889b4685326eba1fc8f569a642d5)
(br 163
(br 43
(k 8 12 0x1159aa34d99b3e38dd4276e71dbf1c7c19cc90921bd89aa8f7e242c5336fe3b27a4496f263753517313db2abbb39ac8451b662593d2dc270e22a3262dc5d1b4d2fec985fecaaec86f6c1cd496c473e9f0db4f66a5955d193afacb7f30616a4f93c69c9d8642306a30ad4662ecd069c9c8612d52e69e8962d888e1c9106e9aa694c8508d534c84ea4b32664521bd88ada4e3d14c3c870619a6ac873e8b0cd34a2a96b6d2e0c436a842259a6919a12966a8cd24b6223b25a335427b09f112a16696cfeb1)
(k 8 13 0x336920cd349edaa1362dac41aa711da7c688b11c59aab0b9fc27e2a9684ec55a227dba07b30abc3f9a5aa1baab1fc3f8d239a7c461ec8f0509ed627f17b94a226a8c51627b3fa7ce21ec0b66155834c64db0da3c3d83354225b11349ed6222258b35567f1e8dc2656506134875b2aac081298b7830d84e9a4274d21b3db551e2042c8a11e9ecbd836a2c665544db473e292d5115a4b34c53dac41166d5259aab3f8d51a42b62a0da16f0e9b6a8751021a4f2436e82436d8a6e9aa18a693f9c53e4726a889494d52926b251626ac5e1219a589b636da403d6db07a7bd9b360cdbc38219cf3f4528c335aa19a3f589364f488b35567f8a862cd419a6939ac4d503f9c48b58857e1c3f9a5ab25169c18d5c9d864297))
(br 63
(k 8 11 0x34a045b11558e2e2ae2dede42571212a842ae6ba11c572c86926ca11e9ec244d25095762d7319a2558b63238ab95d8aa5a1ec5b90edc1aa898499f4f62b632bac42d59a0dc4462ad103711cd222b7308f638b9591a642cd36aac5362a38858c55a25350f242d54b7162d4d50473db34da42457563151098a869569c58a29a88e1c90e4c487660cd34c872757034c870e11754d9b154873f7332648466e1c9e64c66d4c8ca422d2b18adcf3e5b2ba7c19b5388892ac4d529a8ba529f0a9c96d219a1ed8ab124ad5c2d8e1224a6698ab12ca5a4afe4e7ad509ea6daa2532d38a7e422d3932d290e1ca9969c9b175726b631219adee1fab)
(br 43
(br 109
(k 6 8 0x1250eec54642c58a5fc516c37b2fa2c53556d5f0a15762cb43456325b4c846a889204525aa8dc6860a7c5ca366a36eb183fcf9dc4487e15b4919b5334a5d6315)
(k 8 13 0x2c52123c5199a23c2796e776a8cd13255d821f4b5a468a7758dfc113498a8775864226424642c12931958edc374cd489122448933e13b986ea448d1328f07766a24aa1c4908dd8ca3c29a1166a8a8c9dd029f19a336c62b48ab7488b36fe0398fa489dd82ad28a4976e28a7504ac5953dbc96d25aca2a4ad15570a292a9edc36d8e2acd22add588dbc552717b849638acd428b638ac5c0d357bfc85aa8b0779093d28dba111cfd4d496693d18b2112194b349e8c5908bdaaf29669dc628abca59a974f8a2c25210993b93b152a64564230b57c5815acf9dc5b15a4b341352e204488860b4e6ad3bb1454e2add58927119849638acd4147638ac5c28bafb085692f93ab93d10345b5c85aa4b))
(k 8 12 0x1b6ad1b72508d6da22515631524a0693cab62ad109f4e92d3a9150ef4558b742c612225455462a162ad90b543128d243659492d22e9692dc4a342592d6dd4e220fc214e65f0bab28969346939a5c6d8469cc89259dd6209d26496770be4b8b12d4ee9b6a9c42c535a988ac5d21068e249725adc8aa42db0b72d95773a888cdad0f64c2c5a39fa29191b72d0b5b5726594b13570b21ab8f4264ee5b83babc28a8d149408aa20482b13bb353e16c68921629cc71c3ce7cb6470f21ba569e562774d8374e6b70c6374c539a7c2b67a3564235494a7d9a5244c96534dc4a4aaf193025fda2486d745589dc960beb126b65544496423766b5922a17c9fb9d255727))))))
(br 153
(br 109
(br 189
(k 8 13 0x94b34d52437325228ed5908d18e8a3c845a5253369a5368f1db9abc86a423545f0c5a0a9b0f08da6b362b490b8b362a0dab8b363a04f22a4f8ae239a59b61298b9a74e51025347e288ea94b34a09491a44ca9345d2929368a9946e2c53b90d39460cae09d319a52ed54484ba74e513a54cea1d43a9ad2ed502050a5f23c8e1ad2e197b8d4c6910a4e93ceec54d85164a5163a1f62a9d2e253582265495a68ac50258dc3f3b8409dd3e18a81478349dc5f4bb35a311)
(br 181
(br 203
(k 8 12 0x7b0238cd9e904d13d90d2922821b1eee6474d97c112334c534936470cd208dcf69f0858e92119b15a492918a66c765a0ab68b346a8476282bb459a811373188a3c0ea571127b6687b628b4b0a8ab34b1b14e508a95d9a4c8c53d8f6e219b15177be8234869f08e7b66b14e53491d2d31116988d24968cd88d8c5262a4b63a102751ca9988a7e8a263110b13d85915d8c4551286edc09d589ec6e264751581d4d37d222cd21a7d8277)
(k 8 12 0x356c23707b16d9a8f29a1423f19a8a9ec96eb5624448aeae827713a1629d8aa1a72827d0a3bc7496c44516225f0474d29b968b9a6e2213b7129269514ef7d6281ad5ead2249c8b90d62f8f77f27c8e9b6a85c9127b1acb8857a29dc3a8588f6e22268a0ea8f5593cd388f1e8896368a55b44b99772c55ab092d4772223b3f14588c571a4748ee9cb4c34891713a9569fc29a59ba522a314d5be826dab11117bfb6e5275f7d25288efcbe4348bb55421ac28a522be2e7b1612d9568f0c5288c59497f8b9dd9b89))
(br 213
(k 8 14 0x5050258c54e5132436ee18c6d23b57c2b14b98ba204b986b544555a55cc2a15254559a5246d21a4351d4f8ef57629ca063478cd4552ead1498aa6c4ba25aa0ea474ef75494293638babf1508f5682f815e0d1e474d94930b573bb14e5060d73a391f4e57c8b92cad8688f44b573a6905f4d82d9048922f4107bcbc759a7291d0aed252e57c5daa95050ab49f096ab4d6972ee58c8e3aa3d9a72aac344f65cc474d8688375fc0da9ba6dcc8e7b4f92d444688d54496c445a2568dd1e2c4525621b2ac869ac6a92255cd53498d2e08aa1a7b45d1b4d2af290668eb97abc74eec1)
(br 229
(k 8 13 0x2846261a23c669de3b692b22530d0ef1db8efc888971df3f5f2b25a5598b85596831a5c13f59668bad3545629de2377115a48acc5c8685150d259de2f11169c6cb6ee0778681a345bb9de2f11af971434acc841d43b997b4dc53e11e3bda61b1dabe0c077a0c44c6b13498a9492ec444eed12228fc29472af69111be8476afbfb8e1422277589ab5f292436af89d182b88d2af1d157b8ac4ee4b15e6dd494b88d21b1d3b98c55d2e4a4abac2c2b1415b04ee6bc18b88259dc096d13bd162f1107788cb6ef630d519a6ae5c11f2e11f4e5f3d94d0f275222694f93d1e4d1031622d11d97c6a858abead1aa893c9ac46a3a6291569db76a9112bda2634b8a4b14cd13e27ca63344fb14f797034a8a266e29d6282369a88e2487e5d826322a4f83498d8a72869609e48a869ec715b88a6c451d6091d524b193f11a2b44ef73)
(k 8 13 0xb4d344755e88d64888ba9de9a4454d526c24851d5244fc46b3970d50c53bdde235f057a235922219b1da694d526c252444c46b3972b2a6840c352d88d46ee2bd2d0c51030dbb8976ac46bf8325a18b114b888a5f6e4b5855373e4b42fe7b2e24b3bc46bf5309e9ef2e25b914f44765aad4b8565418bd252d0c5318cd19a9d258429718aa8acd0ba86b1503113b84edc4456828e8774685c43e773db3425672d557d8c5a6e2ac847746dbd34dbd67062ff1d2c3592b221ba3b4d36ee21b1110d26f06474d55050dbbd34b897fbbd8c45e9b592e22248ea7eee4b521527068bd872e1aaa2ec4888d58bf5c56707b714dc196122f4dbbe7cac8d5a082d29f92dc486c5e23bfa884c8668dd565dd41354c69716210dbba354131866a250d3d9debf73)))))
(br 181
(br 85
(k 6 9 0x15a9eb7456b34a0ab2a6dcc908b115acd8b866da5175342c48d66d062b492bea6929908cd868cd4863b2d0dd9e8d122add5894904fb987f35cf43a8862d84791c9ed1669ef11)
(br 91
(k 7 9 0x50b54948772528996b34564ee9e84295d3a9dc94d2465cee4a5132d6693d22a8ba25aaa321a2b4b988aac4d2774f5ba22e34f1734d244495aa16a87534e4752986a1494856e9e2f492526acad8ecb59a6b)
(br 79
(k 7 10 0x1aabe924a11b72d86e924224b6cd1b8beb140f84e16c511bb34ee1aa25289668dc24347252a6eacb49113a91da6dcd9a47279ee7b0491aaa11aa9c8d2689d48e1e462c84455ba62ac4ee7b898c44729aa1aa473defa490476aa849e9b)
(k 8 12 0x4717c7f045cbe8d3f97d11d5e6b06e1ac8e28c143174692140a6cbe4b0999e8a3102af3595c45c474d83711cfe0dd5e05a559b9a843b3d08e9b2249e0dbc5d425f27a448dc2091257519ecb88852081b8fc575693903aa048e4b4d84102623a6c8e8ea476524f1394f4824da8cf606698b2114266c5cd63f04126c90a2b713a833543213debe47652444cd13644a8466a8e2e7b3f89c88c6e98a728c53973a25b1d0f315b891d10311a292c8b975d794929361d3941db88ad24c528a2849db8b34962929cb74245553a917a29178ab34ae6b11d28942454c53973a1cb2125b1d25aa4c56e245c2075e45f2f11a2921609eceeb1))))
(br 189
(k 7 11 0x1530d566c34949ab2111d908afa8f216aabc868a8d7e424855623a356427b57dcc868ab1aa16266e568219b95a6dd46a8cda6e0e2a90d24314b8b54f6c1941584d7aeac1d7c2c7478ad2445532494bac56bf53589532e65327ecbb3e2053e57d29589dc4f89fcfb444fca4abf732988d27c454c21d48e8f25da2ab669ef11)
(br 197
(k 8 13 0x893149ea42d113e3d9a2b115123b574289f8893d57b54ac8c5356ae177ac88e9a6af75ce86a8b7472b2a8ddee21fc3f87f4bedc62825f6f979cac40d28d14990a04b12f92c1a5321a460c4465e2eab917095a6d5c7633f171d446473f9492c5211976fd326254725a81c188b8dd4cdd46aa229692da4dc73e472da7ea60d6589fc252b12f95313d3f2711147959484fe13c54e8e7f588752a6888ec3c8aca994d266e64f4f91cf73da6ca39292c6c622f415648bd36e628315394a69ba729415362a690cda088ae5466916ea1ba13f4166c5d15a6a169219b2927f1d0cd8ed365a2b34719a4f949536d245ce5acdcc51da21f85f112235a27fb9d8e22ab)
(k 6 10 0xdd455214344c64a22b174368219b17a6dcc6e9ca18966dccb9d362a454e55082c67a6ec5d0d4550b4923aa6cb43348527ab52c60d697afc562e334e52e6b1c569311)))))
(br 109
(k 8 14 0x314348dc264d27306e5b09b2397c484ea485573984cab4d1147ab0d1629ab5741a5ca8ad23564230571968139e4ab8d513479ce9a43450fab8d11f8991a2754fb0756772428e92d0cd31642889114b63a75b892d25b15a68b123ac511d4097f2222d46d34675b767e2231490b066a22397c58a122b11bd9d7065724245435642a126b2d3a8629ab210ad34a5b154cd1c8e87b1028f5c8c1b488312ab89ec15d1a40a3c8e8c5356e29f288471cc8a9aa16c4462a969a48e8f4caecf70428aba3cd2ad10a43e5a9b08ec8522485154c92d34887a6c99b89dd8a22aa0a3496a2a1127b1de42b125a4b4ae3bc759acf)
(br 93
(k 8 12 0x18730f972cf2707b58811d0ad56787b222428d2634fe2c429420cf8add562286427bdec59da3908d559e4e242a6b54f7cb893a14b11aa4769a1ec3498d329f33f1623ab13dc50c86f75721a6898a45daa223879395925b931626a8ccf7cb8d521a7289f6aa2406ae7e2e35532474fa6c24e8ba153ed1c589b484f708926daa72ac6f65b12a9089542a225882c62a2550ad5679731544a9ef4d08a96cf23984db14d54a80b69b23dd439c9d82394239eec534a643983b3f8d11b8d11a43c98767cfe9b23c5d3fab)
(br 181
(k 8 13 0x12d2f67bdc419c5cfe4752d03bcb4eb712644570e5272f172bac464e5a1472d3a92d8a84f0cc833fadc9692155d2d1067a2c4e509ed5448909aa4f3bb3c23b2d6684cb046698b71588b75c5460dc06f97b8a2eb112db889ce5e2f6317b0d119d5f2e25b1d25b4d45f569f3f92147490dc51717145cfed52224f65a44444cb4b6bda7e8e7b9154b450a5a20cf44692d589ca6aa241586ac849e77679ec5c5175894d047cb9212423be5c84847cb9d6e24f69a2862e334f8550d590dc4991424fc5e8e07f0b65fdb89c9683ca93216a93d9e9b)
(k 8 14 0x122dd0cf46890d94afce562cd19e3fb544b4f76e89cac59a411627282784f16cfe16caeb16687f0a4adc9ecf6aa2415d62096b15090aad0ae3f9831fd6ed10972c4be1625f25812a852396d3e03773e472da7e8e22f4728e7519f239ec33f4723997165b899f8bd1c7eb1069c08f255ca693c8ba5a90e7c8e9f3f80b118a6aa8cbe1e4c08f26927c9f6e2707b2791d9e9b1122423a9dcfe17157cfe3f04255b1dc1890c744cc5692133155095f1638ae0e2257589491213ba22456c7832becba1e7f5b840d24891156ea424759a77678909218ed251124a19aa190a244844853e58eacfe2c68e7bb4422b71588cd0aee36feb0c843499a1a4a19093d9e773d8286429f25ca387565cb8d1e420773ac853e284908a1a3dc490d7d627f11d285622864260cbfc748eaae0667f07919dfdab213bb3d377b))))))
(br 185
(br 157
(br 179
(br 59
(k 7 12 0x9f0b758858b353f2716e314b528c8aa36a0b353e162dd354162c18d825410636a8f4a6a366144d2333fa084d4fc7a7b0e64551b6048d9e4b61aa990918da34c6db17dbc5b8c511ba485919b1962dbd3e05316e2a9f13113a4fc962b7b1a231d8c4693e5044698c5e13e5b11a6313dbdb67f02662a7936c315326f1326a89166adcb6091178992458a6aac40a109e6e7e96b34f6cf)
(br 91
(k 6 8 0x90a344f96c398691cd3e27c0f63646e927b178a6a0b1b23218284b5637493fdbc524be399096a84649e7b1fd9acf)
(k 8 13 0x96c65150d133cf60d1a29bc689fd63630cd1ab4d4962a536437b1b318d5e19b9b3d891334389ed3e4b4ad33409d1e9cd8a1c59a7b29a66aacdf3f0628cd1b9bd3e0b1a28b296237db9bc1a46e044b046e6904758b34de36e3739a7d5611c5f009d3ad52f9ec609bc415821a4b096d8a2743db14d5238c518a6920a254b0c158a6a9ec1052a1741ba74b21aa9516162c14a67313a7d7617c4f1521a53216d8a6f0d53993d31417b34f64767c9c4f89f9382c42f92c543793e2349f5a45e19b559bc9f30a26b022fc4c6ede4548ad8e8e0be1bb35494df150be3742d88ecd37c9d9e4d4b5b0eb78b10db58eccb18c5b7e264a0a4eb73f4d9ac54688b15870229a9fc3c844f9b66a95d629053145a692d5b78c7da43549ac084fc15a36fc4c6cff17)))
(br 59
(br 147
(k 8 12 0xd510a4846d62c14790da1b5213cac44c8893796e214af11a224b4a1562cd4f8d51122dad54cdc49289fc7848961d6ad64d0914fb473e5ac58b46ff45132c882c2996a9624fe7ce7192b96c11c4174e1e73e434f85d3764d57135b45c7945244cd1225259b41cfa7c31ecfa7d9a15c3371e4573e9fa2ac4b6090c1712a0b34dd31ed39214149ae3ca290560dff7622a609056e94966eb73e9f19a336e222349a282f8c2d54a61f0a6368dc2746f9f60ac4f733)
(br 139
(br 183
(k 8 11 0xd53ccf4a30c1218de22b1b4947eb113220a992b824b044fe32264916095d621ab3d1ba2bac43cb359e544c1132dd35499b356e2a287c646691b1a24d99b15cf9fc122dd5882b83695c5e91829194959ac14f96c4ce0a4973a20a2f1258287d8212305334388ae414b110e0499b473e19b8ccfd33519ec3566a18b318a8c11330f88d8794c730234e657178c53544e791334c90f1494f45f1b4cd1a63d68629054d7128d2c43885e2368d2bb570215c8accda2db)
(k 7 12 0x26c1825b9095c2b84f96c6a9b65790d448d8c5336a21eec6cf1498a8d2d260a54427cb18a941668a0b6c7b55ce95508ad577f6919b51b8882d554d2ab3513182d458333043c186a9e4b149416cf2b5c6d9e3147f0db8aa24669515fda33d0f61837f5888a98cb12ff416dd56678f1613d9614f949c78555829fd78cd678d790caa8aaaba57928a30e21bac12bac75ec796f073f))
(k 6 8 0x1828d8cd90ccc3190928d1b2b8a91524884d9e11baa8b14464acd0cd4495260c1667b727a34a8d6091920ac14b5ba27f216a8a30b1188e6912664cefe54d49b7a7d9a5b)))
(br 191
(br 139
(k 8 16 0x82d26439f0b8c569327013e5b2bc873e27c1a53e5726e4f5109b8aa1e0df9f8d94908e6d28c37c3cd219f8aa7c6f2d8455633127b1b22a928212b4935626f2829f13e478deb42925382e045e0b19286eac4a9e0663153023c84fb04b652492a444f868c55b76934c6caf6f2d24c6a245415d4627adf95db721c396916ab4c56de1b30892d95d469f93d1c9a8d50a36acd6120989e6de9b1ec14cf657099644b56288d669be2a285711aa669b67317c9e99a6f8db3c5469a303895a44459a6056b6ad467a2a33512162d36c253437b342dcb16681a4c6976aa248a88296c334b6952ad1a22ad5374cd2c93560a7e9217c3767a7b08911d2e0ea3b2ad3e3d8951725d2d4be3746da0ac1334de851821229f115668de89c485059a9fa48d518305b496eab33)
(k 8 14 0x4d68b151694f6931b04fcce222c499d243447b350cf3993edb8a8589bc36ce29f908a298790aacdb16512199e0d5626a69235b663088a42b10b14866783559bd2e4246fe6711133a493d9a87311a9f069dfa5db7152d2584d8d4569df8b2ab2cd53531526f616c9885a5ab659eeff0e0d2db12e2d9596da7f27212bd1c3da22425339283573e5b0f65350513ed52d83d9a74f3390adc27d9a2145b5895151ca88c127f3ebb2a28acce6a02dda4bbac89fa3c946682ba65ab3d9085193e23e9c668cd355122ab154853f3313a609154faec314cda2945909358485716937ac42d3ad344b6235769f8ae0e9327))
(br 47
(k 8 12 0x10c9288aa7f251231bdbdbc4843464b91999050579fa9319266524fe39c6edeb71638aa36c1915236b1e443dad59e2c4d53444569b552b237722172d55acf66615c28c76b12ac4864ab1b6c2be0c36cfe4d9ba4f5aacfc389b0c1142d53995c587223556b339f86acf50528c102d539acadb18f878472d6676115dc1969828d52d2b18ac94456b222ab13567a27a7f82905314508a13992ed56dc6edf170688dd562b89b12526eb23567a7b0dd1bab122a82a42d53d957a79987b0a11366fc1ac57627ab51aa62e44317229b0b1399362c44da8d8a04e9b6ae1d9f27)
(br 35
(k 8 13 0x16f0cd0b783c3adc1ccdbc3a6619a354cd29a4dc08b10b99eb5492b34f216d3315da39fb786a8e65b0de9bc1c5c669763986a9cd5e0735d85da6c73c1ac4ac99acf37c9cae96a282136555731158c553a13f052c4494a3c16d227e4e6956899858d759f1713e136b167c9c07337a6d621022c3272da6d3f8307f15d3fa6e2e5949f15a64e5ab1a3b6d8a20a6dd14416ca49eb31503cc95362221fd7267c5c33ebb4fc9cdb5d12e444fe2ecdb398889fd369d0734d85b9ccb4a5c679fcd2ad6a8526deb713341692aa95d4fe4b170b0e7d3f278de16d3f270b13f93e0d544716c8a0b3f24f493d89f073c188527ac4a4c455627c204e6d532633ce6b16dd1d9bc7)
(k 7 12 0x8dd7c6a8791e85b236573d90f1aaa9c6cc76f046cae73cf89f1252b9cc9bc182bb25398b657062c1416d82574fcce7e2dc4f81bc9f8ad26364564a09039b555e236b111333378f43985b3783b16d3e57b7c5c398de4da660e61b9bd7616e11b650d566a24ae7b04c922b12b9cc2c4e6b28b0d958a28d11669bd9f27))))))
(br 153
(br 59
(br 109
(k 8 13 0x26c57c7e2b09ea3541af8a6a346698b41476fe633dc4ea4221e3aa762a544348a8a2a8186d258a5041ec8d449435510d5c8b144cf4588818688511a58c5446c15134966886a843d9624488d86d2583170754461a4f5498288eab41468a5266b0d088a7663056083194ca487caca93450912428927e9305669311515cc342c2994f8b986cb48894d90834a749f06940dc61b4962ddc9095a1125cc949aa4a8ed453a22211b0d8b9175c63a0b93f8d30d48d442e61b2d07a2c49f3f879b8c858a72886b15252828e9411731d298d39d2b2af847a68298fc638b9fc8b84e9ec9f8888127e3a58dc59a10d5ce149aa224c4b8da63b5102362f0d9ad244690dbb81d53ab98ed358357)
(k 8 12 0x284829454172f110c523949445612825089fa4c5c1d5ba27c3691d8b575ed629b13d0af76bb88bb4e19a9f2deec0470ad9b714f53a6b5b85d2241386e90a7c314c1829496685d2244568227e939f58c5c214c1828a96e89ec448b89fdc60b4966adcf71b1320ba5b4d834ab57d1827522ecd359050b7170ea4f72224e8bb35126b2b845c8e6dc4e8acba9b08e2b5552eb6e6b1f85ff4e4722e3a974152752459a893d8456922dc5c69e3a9381b9a45899ac18b9210376e8491d58ab129245c8e2934d0b1a4c5c6ecdcf9451621a532c505b158289a46ecd519ec2645a89962906421fcf2304454752db74248eac5589ee9b4f8524879f0dd3373e5b20a415822c5050b79f21aa36e90d0c111d0aaad5c8b97182d259a7b1524158220b0d1a5ba2340f512a321a27b17436ae45e929d669ad6f6b))
(br 47
(br 91
(k 7 11 0x15a9515aa1142436ee2429ec36ae7f10d9ea8c1aa5d4367a245a228466a0acba7f11bd9ec1113c9d4d61a37745cfe1744292a509ad065dc50a0ed60d6970ba2a49535a0cc63359b6dd771a26b3dc6c4aa6a17254b34c196846c1446a0a2eb613ab362237542ab)
(k 8 11 0x56936bd8cd86a0449d0212f1d07b4dc5eae8527a518829ec204de16b3d3dc5d3626d2f1122e3ab062b4b5c6cae10d3ac9c2982d5733d48537173da8422e978d91710245e223f4d845f3645c7e9bc192705d1fcd61423f4dc5ed623a9096b3aa0b270cd9e96b2395515d889433d2ec5cf6b108569e9a111bddc4c1d367e0c554c44a6d26fe334c5174a4c36ee7b8690cd304d30d19a19ad11aa9b238ba0d14bb34c186c444f59a2aa5d08566c35aaa18bb6c4fe2abb86467f1d23a2ea1b77968b4dfd158890d046b449bd38a4d07162a30db5c44564d64da864e20acd19b0d11a588dd27acd35846b35b7111b622a6b6e91566a862eab))
(br 191
(br 75
(k 7 10 0x2224d14f36b119158a42223bb117a4a42d531c6c4aa6a3351b4290d21a9088ee0490d1cd79b23a35c6e5a1bab11a23a8431ac8b94d0acd88aac3c862a6ccd2696d1f50a578c1314579115587d2bcde3b117588694c956473589112285089119110ad24d248e69023a65aa11da2af3189d2b41e55e224d2d50a12bee25a549a291d0c77145cd2cd22250b04aedb)
(br 55
(k 7 10 0x7b13590e6c6aa9a444eadb1612c736556f60f6cd19b11a489b1a435536af908af2436b2bd1cafb065275609b23b550db5c9c6a90d1829fd4a1e0f24eb56a246c4fab489668a889f66d245582647428b11636b04d4e88edb19a336369f1ba2929ea759aab08e0da7d11c9a2da6e2317)
(k 8 13 0x93cf4533d95c242b96a91d0d5b89ec19a893dd1caedb050cf42159a890854757222466a14d210ab91ee9087ba359a692782550216d1acd0174b6a91e51a7d0cd4e8a11cb493c9a46eab35818552334f24e9ac23a956693c41488b34d63348e11acd27e6c0d6478b886a265a1ab3d50dac1ab2150892b350509f9788decf6b7013e429386ad25838bdac8e3dc6689ad264e8b9efab24e8b9ef6b03ca0a3046fbb93aec5454188b771b3194913cbb5aca890566814d9b496ee223354317292b5862a6ca4b34508691ab6e8e3049b18a668cd349111a46e11258b34b7498b91cb4a92143690cd3562f49b5adcf69f)))
(br 35
(br 203
(k 8 12 0x2d67f25c18d9f41adc5a8996a831a7e4ebb08ba7c4c9118b9bf3624260c999386ae7e2e0b188c5cfe9f1622c58a1a493abdaa2225789ed5119bed69b12149ed613e7f151555ab1b03f8d25cb545e284a6a7b114fdae2e5ac668a4c14fe115446927f6a8a4af6cd0a1445aa2158a9b4fd1c444226e31b9fadc9e7b15a14d98c460a445a27288eb373f0fea113fb08cfc5e7b1110a1227f8291513f055050245c168d31558d259aab088a3a634b86286928663114844f85718d2f1dab85c55e43cb4b3693152f71d1aa6282259b690feb9aa8ada486aabec321a38b49a409c446689d3488914c629822d61b0c1179ed3a9b8882e49baaa9ad5509fe2edb)
(k 8 13 0x91a899a5a4d236ca6a7e9f5099b15127ed73f88c5d2729266e7e476ae50466c768e143414c8cd06099acdd5cff1709d26ed247573473d94711d4ab3466e2e444669ec8a8cd88d051da39fc4d4d208566d0622445414768e975589b04f4db14336534eb3416bb4a23498b88edc44d73717ab85247e6b20a8b8754149e7b08adc4ea3362edb0b6d86d6688a1aaaae8e7f0d2336ab834da68e6b6d866c4415ac1222cd35d1d5697588a12641adb69716b37c9c90888e6c526d66f4d8456927f3d83a9ac829fc204b94dabdb7471b64d825469358c6db4b81fa6c415367b0f65273f6b044e6eae2868edb3fc5daa088e1466da693175bc4750a3dd5d6fc7))
(k 8 13 0x1124f46a9573f888d55786315c4da9ab5cfd3f1707b2bd7727176254dd3146e882c44de33488c14feab111284fe444dedb8b83ea741128d1bcf6cd029ad4f6444ded51826da7cae7b88ba0c2d70daf85b8baac4f4538b946279ed6e1fc4491a6f25cb592eb104896cfe4750541844a0ed62228331adc6aa4ebb014e2e9f162444b115e88b562e6fcd845c869f05b6a9bed69b04fc85aa22a334d5909fe8e7b8225aa43444abd9a6f1aa1056a9a51245446c1427512d5888d5509fe2e344b1057b54a6b34766f0d53488d6698d2edb027b112238b8b8c1345129f3194913a6e99a9719a14c8913d66ac62317379112146ecc442896dde0ab73dc3348d828cd428cd508b513dbe94266c546898266c1623173faac2f97)))))
(br 141
(k 8 14 0x57bfaec3db3c4f52228a1bebf495dd9c2ee220b3a6562bb33e923564a414bb105cbd5448ad3491621fca2d55ab25a086aa848b9755148bd250a28b7788c7429ad550c867a13258c5445e931d02c4db34ab46d97d59d6277a48db88b142667a59422e7f8ac448aa8562dd0975890917d2a4843d5a4dd2141fccf589676d9de9236d5f45cbb888516d636e9a1debe2c62e7f09ed150a5ab3d42d59889f0a9a2844e371241e5c628a166b3c2189f18adb3fd9c0aedbcba5c0eeb14f5ba19f7119f3d66adc5145e28ab15d8b13145145ecd67c9e5b531055b86a9ec1ed63270335524e9eceeb72786acc43555e3554321058b56e2a6a5db62dc428b4d355f1712e5a62e5b858b342bb55423555f2506dc5c8bac4d5b295d1637536e8331b78828a15895d7620a66c9c6d96e93e5cdb9bb125c79ae2e27b31bb9dd9f3f)
(k 8 12 0x26bab24233eaea391551ed64c5215ed8b19b2f8de970abe6ccda7c8613d8ed5d9e774d9760a198851cb62a445578e8b09d4cd1aaa6a8643973061532d4472e7b97db73f0854867a09f238ae2845790e5c1de2acf1aa90d5d3f98807f50b567b210679de7e4ff172529a13e7f13f889bc2e2f9050a1a3c87364842c490a7f3f9751c197cf9fca38ab3ed7314dc5ca288967889a3890890b54b62424737d1c504becf111239214f850882cb58a47142cb941db97d9f6b4d859c2650a476a84ca0a7307326e0ac109db3842a6444a6c8ed5589bc4d8f61ec378f7055884db559e5f18a6a898a6462e230560c8e4b425b05609aa8910ad1b3a7d7727))))
(br 157
(br 59
(br 103
(k 7 10 0x3dc840e64b16d322424b48ac402344e3dc69cd32db08d4f4f2455451231958b744d4f245442d248aa32995888f2845793d2d9175f15b1990b5411c90a324b4889093c488de5151a5b08b5892c23847d16ba409ed522be6d89e96d1a5520542081508694892d5acd)
(br 63
(k 7 10 0x19a52542b711a5a99a354cda482711a9125aa0b358a9f14957c462d829d26de8b0b4c96ba6a84fc959a0332e6228ce7e5a13f7b13519a4b638a9174652d24a27d8a6ac2430496b141c4e6d54fc6f5611b46a7427a46cc69d4689c8289d6289d6a8cc25ac50e6d58d97b0b7538aa7ededb)
(k 8 12 0x149469321c4449462e5332737ac42d5a2628a2a3428d020836942ac59a9f2324674a11938ac4da13f65d7819b99589c4908f7361e46e89927d8ab1ab84f999a2ad2b10694653e4164211958b14ddabeaca48694c9691a34511b6558ebe4e4b0c2a232d62b6c8ba2a8d882b3e998c81331982945a996c1be0a688796ab6c4609931b54a48829353f6a9ec355324b51adb1e91928c4fd62578f66dd145c7135309cc1632273192d9196dece821199f9ec66a0a465094569241532b722a3463222a8c9bc84a2ba13691533f194c91546692b1458a326446932b716a51842b1444abd532334916246849449034166a7c4ea924c862c14464d157a82cd4f862c94b4a8b1535659707195892c8a8892760a514992742662b056889d115b4a8aa0a7c94a8d9a274a35944e93273036c671e4a6829f62b6c876f)))
(br 91
(k 8 11 0x1124b1123c8b69f13e27e92374854c824f05a2a428d559cc124e61d4691cd3e3442f845924d21ecb7a10dd4f8d11e516992128db3e1699cc5d1546c9b4917dbc6a841642cdd08a9da6be242cd1194844fc6e9ad5a49151a266e8422b0568919454318b71b6a99b49b79fc54a7a8c88cac516132b1398a31fc2250a574ad3cd243991645450c84ff5f6a85562d491cc13da4d74f628c5513da4d75164f121d0921af921a49fd9acf)
(br 139
(br 35
(k 7 11 0x954f5193db3c51d3a1634733c9a33cab12766ac50a2c4952642d363a39762559e7b12a669a2ab349bc0f299224d20b7410e3472ed2224e852dea3976693794133f470d2bb3da7c2c53a4f9051b7254859a27c2329d3d904b7a625062a4856da9d241d4814a93adb6a88ca546da74a0a7d8a7f)
(br 27
(k 7 10 0x3144145b4fc9c3d81c4f79f4f8a2858d1471d9e7c34851ad26958d8cdf470609a28d06960ac4de24f0513a5ab444aa0ac5182635321ec8157b553ebb33e3567274e3658d3920b1b268abb343d9b6d5508ae919a29a16ced39f18a6ad5c8a8d59cd8cd27f)
(k 8 13 0x55dbce65f14117842dbcbb1056888d1b5aa0edb32ee822f39a7c468da414ab2d87916255b447a1b4851565ba084e9a437423348e29f0b616ca28f45eb1a389918257a341345316d82b115e9f5d8a311acd132dd679bc2db4936daa3563227244c6c4f9345b0c1369aa69828c162c6d1826ad2446644db1a2ab2c29e8b12ada35506f588a167c647a27c5583b4fc14829a2628db1bcab66ac46d8661cd3ed5388312b4ac64b151196dce6827f02c9214aa65aa124f60f6d52ac524d545b3cbe5040b62fb78af5da3416c5e145b19ee8eab1112359a25446aa434a65bacf378c534233692ab12a1d8c64658a0be31a041639cd363218c5b449ee92d5105b28aba09196a88a93961515aa8f54146b6cfe27)))
(br 147
(k 8 11 0x375a22bd8a5a462c14b166a7c26b5e10555ef26916c274f92c2686d484668dc4152b6519a0d3451a37f23ac4de1721ba351e0856e8b16691c09d4491a696083eac59a374faac10a47304de1614cc141a60a37023a144ca360ad11194a96182b153e27a7b062e14f695063238f6af08292a691b86923a3c2988e6151509cb609d5e9f6aaec0aa226ba696a95f11b49668d52f86a98a5f0cfb56996a93ce618a6a8ec6a98a5f069a498a146816a94d1e0d2992a41a51e4a8b6c511a88953a0b34de3356550466aac4a89562860d5e996a9cc2ef663753d13ec67b0f24a9190f24ad858a0693ca6490a55aa081298761305e5b66a3c8ecf)
(k 8 12 0x4f91534ab42bc695694db08a696caf26a589a632c5236514a2dac4793f4fefcd227d5edd11b4860ab48cf1ec5c8d2d39fc4d6f68f8cb542c458a16325a4858284ca3dba2f6691fc736a88c828db20b6534888b344659acf3d82562a0693dc668a909bc9098a689fd62132cf2327b05b4a9427f04e6f6a2c65b60d2993da3daa3d0b10fe9f56837ab4589115a5294fc65ba4643daad0509d378feb16681fcd2ab2361fcd212c2598d5e9f069378feb16889f132731128ca3c45692484a4c5632aab667f6a9c46e8165613fb34f6145889341b59a850a1669fd621fdaa8b)))))
(br 141
(br 163
(k 8 13 0xe6d59e93db2a843743eb546e9aa699cd2427ab19cc440b13567269a4939889bc444c60c689345291433dd584451268ce41cd433d2c207b66cf5428896c6e9f1456d8f63789eb541ecc986ce24f593baa7c6eaf069a48cd2165a1824ec14fe19a69578dd10b294444152d0fe66c47367b06db04cd82d95560429733d509ecaf1119c840abd2a525326f6a840844cb49a50eac5b142910cd37905446c26916984815b290db34deaf2c26a84a4c2ad4f59a1a434c44af68dd430496b14d213a629aa1b579c53e47)
(k 8 12 0x1ac05ec99ecac83dc16cb9bb79dc113492ecde11a50ab450cf4fe27a244b67f2621059c9a692889bd624f498a7b6f27bab4f8589222f1110a19c89d17ac5ba29b394c4ad05baacf5aa7f5b8cd414d512d159a4988b13365b711694e692183059690c2c43cb554220a179cc1a3052ea2f39ead3e0869d02f5093a3325a417569f6d9fcef531224a4344c64b6a7050de4f9a2b109f2a749428afda42668b6b57b557727))
(k 7 12 0x1fc9eb542864a96b6c4f4cfc14a4d56624844c50a2fb3c448b133d424546ace6227f27a41490aaad5272dd98dad161aa1bd5b310adab8d52cb1598a14a15dc5c5246a94166a259e09693d1214296a24f6cfb5882cb40b4a7cd32d829ca13a856aa245891e21e1e4b1a49a48510b5737ab44696222a829bc276929f42b457727)))))))
(br 110
(br 155
(br 157
(br 103
(k 6 10 0x5ce1f750731decf2912987ae422b4925b7156a8e1e4b9af749165354baa52b12d8c9b07573bcd61f191554889e9aa2337b58cd458c5e1f112aa53e7a0e70f669291194886c4796f4f48d4709)
(br 163
(k 6 9 0x233650d119a1b2385b2ba7cd51aa9492d4f622146d507b5198268a7e2a9d12e1ed1e11928d3e630cd28d3e7b0d92d42484a443059a51a7caec518d4c8f62321293adec1e4969f8a95d2eb1)
(k 8 13 0x969921f1121e88ca45683b96e1e43e22b103b92e1e4b4b102adf4b70f4253ec516228d2e4473e344949d45c6321de52b1569193042d4ead10d25146d0da9b3b8b6b14f84f9d4b10993993e29eb13b92e1f150d13988aa04ee212c548881212c50778cac53e0d14bc5458a442c4cd5fe2aad4592d22294c550911958a440ee998c98a5252922b1958a7c4b50994894ac62aad2595c9e90f2e29aa073d8c8a8d55032a70f2e29a8d181c656258c98c0c4bea70f16305b4fc3e07190b627e0643ea7096296308bb1ab45886162353162d1aa868da42c4da1d4c55ae7ee216ab49d43dac4264e63a9623b162d5163d7d0c362e25b2ba7c4f91e4d8629629f2d89799a58a7cb70dc3e2b5b)))
(br 173
(br 135
(k 6 9 0x1152d919869390ef11466078313d88a1a0a3dc4998cac4a3c56067b22a2ca5ec567233e1219a7507953497dc4f69d12f4db1434555565325eac62353)
(br 79
(k 8 13 0x18a589ee7308e088a64f2b1219dc60a2a455115884a62ab13b9ee7f0694cd7a1335312a668943cb549c857a3d0cea7b82f52b091194a9ee991470ef7166b058a2524ca061cd7b152725ad235e87927b2381c642f6a7115896c1632788a121aa998a847222d386e4f81898c4454e239f99862c448a881d1c23303a3abb71239d488a6662d349e95999ca4fe7b9ec162bd1b9ee07f5097b1507f2f62ab1a1858b3f1544666ab)
(k 7 12 0x252cd3dc6ac55110d6465150ead53dc0c20684dc522163039c90342515569cb2300dac70616e7f33e4608cac4ef8307715a489fd7a17aabc259e4656f233588cd945b90d3fa8447884a326d3faf44554222ab15ed0ca08f786a23335589e9a240c6b576727526662826607115899e91394f7630f7849815ac25d7aab8a8889aa4c88b13d3dd16575ec56a60f71512e3549cac4ae0f2750eab13dc660747)))
(br 181
(br 153
(k 7 12 0x27e53833dc948334d660cfc5b93f94cb43aaf5627bc744d97223a197a4a855a5c93960dd53d358b1594162a11ae2eb2965a4ce425aab66825a5ca49fcb2a5aa4a6c1c4578b9ad6329c1c5433c7f1493fa5d9a0ea4b1fd621e41d4fe51e7217e3ab14d9535245d68e1b9fc4f71654f2f7123a3fae29b51845cd5a4c542750d9c9d42c4d286c7458a44d711)
(br 145
(k 7 12 0x4a45965f152128cb3cf722a979153f9ee7b1155888a963495189d23215b498aac706465290a4e0ef60cc146bd1fe0ec7153f88ca44849899ce0d9e7ba2c3de3a14652583390b1c1ca62a28a2c343c088e95aa3a4c54f7848244afa4ce52719f3f21a94d5c4548b83bb3e7f8d56a3a14958cf5159cedc5f4754c86067f3d4892c0b19cd267a948ad8ad8e326b)
(k 8 13 0xb19fc544bec613e5b58e2a7f08ab340b77b8aac4ff4722a8cb3c4b6321838eac65228c5ed3958e0c1835895ef7471472d88cdd6c67f8a915272a3c659e7ba2c7b9298e9491d4f78a896983151632922a7bc2472894d263a3de13615ccca4a45e965508b3a5ea194983151ef095691d33c4b63b292c69cc5427349bdd1e326b23a948b12ae2a475090aba4b1b1523929163151accf9f867c348a9153599e47939ee9b13958a7a0ae0cec7153f82eb2d8eac41118be356251acf15a381fd4709679ee27b151119ea2b2f11113f099e897e5e2a7f22a4e4a384b3c2c65a27b2d8891733e12117baa7ab389f97e34a38ad1cf73d888a133d04bf2e7558c546297145e2a9f12d8891784971265178ad1c8a8a384b3d3753)))
(br 189
(br 85
(k 7 12 0x129454b72528a9fc28562214a166b3cf724aa3868d1e320ff470d622268cbc68ac4fe2506e7d8a9ef031751f51d0fb115891d07d50c54454fa09fa4c570b11669ef332323064d606081569fd4315232cf66858d1d3f8346067f25e8f15978bd28f032724e44cd2ec15ec741422349f819fe8e2048b0a13a8695689f2d81363b68d1e067f238a3c0c346eabd4bc556343)
(k 8 13 0xcf1eea4d1c2463216522b612bac63a33d0a1a3254a5420b92ba8ccf0ad346724e6321a381233958aac4f75ee0c4e63a67815e8e4259f750a1a8ca18fab12b99f838a9ef531839483c96515b49cbdd4568fe524af838a8848778ce0c2b89fc65153bdd59e7bc8c466865d6a60fe7b91981a678307f9787f05b999dd63534f8979ef490a15892e7be0c60c975891512eb1a39ef03094d251d33b1158ccc23a88ae2b199d4c969b33e456ea0d715cb9ee28e7523acf1153fa8f9f11d13315a391d67dd48a857a3cbcf7a985d72f19088e5ea2c532e4cc542ceb18c84fa662b473de06252d14448a94988e7c8e9651ab498a8510427d2c4a48a13f997b8a8e23753de667b))
(br 197
(br 85
(k 8 11 0x4f4fe1fc3fcf632b116935875162ad3fc54f70b12f88cac52263565091c6d259e7b881d3c40f1a426ea0b181ec673633fc8c4645096ac1875a092d8ec548cb3d9a1579caf52d12a4a64a0fa9534529b2c64126ca0d6ad4e6d258c56a73690b4ab6cb9f3fc556343094b34f7869292532d09c9d472c9562bd8e8a0a5a50b34a19310ff49ba9172cb499cac62a13a6b0d1a38a12459e27c48cf44fb453acd22a27e7e51cb29d5158bac62333)
(br 77
(k 7 11 0xfe7ba7c22277588b1359ee4b07e162299fd3e33c4fac4f719e519ee253492931d465638325d0c8e9ee22b49589292eea3c473a34458ca467c46e20ea8ea22b111788d645c6233d3dcf733088a8cea444444eaa54e85192c750fe1d4f6a512a9f6293324e4f673494b43a8a487f9cab4751f9472e33325c541fabe069878fe2e51c4b0753f8fe723041dc864e4ff174fc456223a7922ab14c451c259f53)
(k 8 12 0x58a7a5722a589ee4b19e7b815e72b1232cf3dc1199cac4ae1622c57b19679ee4bc1d0c4456928c8aa748a94747451c5672b12b8a3ce421f39a38a3ce622b105751f26146aa8fc1f8ea56da6c60fcb787c54fe4f4774c43b850cf672a7c259e7bd4c1498aac70615cb73591d679ee2a7b7109bad8c7be7cfe1518cac48c909c1b3cf74892943509143650fe2dd9e7baf48c8775882bac4d6272590aead3f8916c59e7bd254723)))
(k 8 11 0x222465622d458da62b473dc465624e41b52f478a9ef8325a8c89151c495a27f07f68c656219a7b23cb49ae2a7bd8caf97faea723deae253572dc7f157a4b3cf7c18b1245572dc55d03589fc9495784b3cf7b1c8c679191033ac545ca32cf668a8d94a3b452927296c742b44a55a49b293e2b4b1ce49fb4c5563432ba025d9b75a3866d1ec64a565c1c569217ab11629ec44a380dcd697af8b1336c7158b894911329a2cd3de1b33))))))
(br 161
(br 140
(br 103
(k 7 12 0x9cdad169dc5c4767a4e5622c447ae491a38a91679cac49dad73d0ff478b8c408f569758ea5422e3acd045c5e07055488acc4a496e8b896b5541b3915aca553207fa38b5d962f030fe22e3a274791fd5a22a798788b9fc4595d2349589a44895212c3c9cc9191751ed66b4cabc4545aa545b8aea30796aa3b3d4c86d1327908bce4f245cfe23b4527eab82fa2e2f392ba4562bd)
(br 88
(k 8 13 0x8ace48b8b768c3c4e5273c8df472d694a6a4767f2d056917299f85a62a9cd1cb1837da68f290b3ce68f17026cb736d9e2ad19d95b13b5b8c6ab50f93c54969274f84d9fc7956ca48aa1e26cf22ac87a6cfe4e44155acd43c8bcb8378ad3f91ecf47a49a4cb83686de39bc20a6b1051fa2ed608b154176b13ad1559fc45822ed67fcb95e8e1fd97167d587f1393fdaf2f3d276576d613945daf2e2726fb3d1e2e0912a2593faaccb97b5ac3f9a422ed60e27f22d5797a391c06797558559fe8f4f4bc0c0d645dacab3f82dd6c30479b39bcb597c0da8b3793e479389f07f51e72913062e0f25f0f2992769f0239e4fe23a9cc9d3b2a28b2fa44ae4e5473044ed46790d251e2a6d2621cc759c86b46c9dce4f22a26b9fa452ebd)
(k 8 14 0x2ac4f8ad20b4955869106b95ed1c20469a4a5a20cc113ed15eadc68929b1a7220c7f23c26b3b4795c608c19a8ab3044153d4f9056aa660640c9da7cbd6891e8e5750d2c62f61e2cabda391ca395e4e1169acec94cb46092f68af56e75085609a22dc87c9c5a60a51d1d32414d50d5188879cd0a1ac9f57a667a2dca39569f94a74478ae6082d84b92d0ac1106a94083591d4d9bc974c8a325c4c5153c91725d0a9904b9ac962a31d0849e4a347d1cae915e86912747c1459c8f12c3996e764da6445c4b26d0a2db053ec5)))
(br 152
(br 88
(k 8 15 0x1ca45e8a28e99c5c1bd253f849537ab3cab67245ca3ce67618d9c8ab6785a6d7399ec5e062648ba5c4ca8a22e5327a1fc72ad9ca444b9394ce2e356ad5ce4ec15ec14a990382ab253cd1a3a2e276b72cf17049eb6732d9174ddfc4b8653c8fe1fcfa04c91cb6790a996c8e7f4dd1d3e45d470fe368972faf41fc8e4b82ba2c7f0da812f80ae409b6d2a2dfc2652eb3a4f8d39a84329331b52e0da7309b1ae2e5bdfc13e3737d1d021564d9b46122e2749ba3b3c4dd4cfe69569ca26c2588b5b83790559cfe0cd032caa13ca6e2f9b1478bcee1f1504172f479c8b743e2a16b2a2a087fbeaac8f4704b828a88a8d1e2a7f55a5c9c88b43e2b1781947125b9a5c9296182858517053cce44a92e51c9725951a9b044588ba388b43e2f155e93f524a4b04a39332dd579fdd65b1d)
(k 7 13 0x13d8daf49f2ac829054f9531176b5e8b906140856b44d25c91d5747045dad7a5ad3e41557170ad27f2e0a14195b971f88327cb6b7099a7681b060a2549da07052e44bd32d18aa748e97209b60c753222f0f0d2910be43c91298cab95e8b904ee8e57488b2c5e1f095284da145193b26e0a910a3c16764db053ec523a4749b1572f50346e3b3d5cb3cf7))
(br 134
(k 6 9 0x833947b95628cf74d8ab1ca25a6e52b9066c5d3e0d2ab20a1a59a9f4e845d369f62b048b9174f8b712f949395ea84ea2f55b22e9b629ef0904fb36522532721eb716ecd8a9eed1)
(br 146
(k 8 11 0x9e8cd29e9e9e5631d09bc2947163b5a7850b549f8795eac67b1510562859163498a82c99a40ca3ab49b8eac45e99a164bd52563159cb041c60a22ecf8e8a7c551d5c811aada492f5ec558226c33ce53fab48acecc2846ab692a10d22aca79e52e2e45597d1a4753d11d2fab516bd58ca42f4a9206cd8e89da06cd828568eab727c34855c0c1a68294a84fe524bd93bb4d0450ca516b125e25d62bd8ab4451d7a49d4728d59355293a8a3ced4f08da76a5147c8af5233d12e9b629ef09)
(k 7 11 0x2c712d522e99d642368bae2792ea915e8a392eb133e071d16214a3cce4bd8e8971330524f1d16247499ad2b94cd045c8c7af42d50fa3c0e3b398ab449c93fa29458d8a2a73171633f8eca43457a3444c9a31d12f50d6427c8badd425a4a34cd04ea2762766fb2c5c8d873594b6571364ed229f099a888e93f6112e8be4522bd629ef09)))))
(br 173
(br 140
(br 157
(k 8 15 0x26c9c8b59fa6a993045b8970970a59ede414fad11564f90f2e4d116982a662a09987a4f494d44c93f039ea748788f1bc5b5e882a3c1ed9b110ba49d2a9905ba3b053ec508b5b84ff0eb70694e67f2708ad242450fa4a6bad3ca5228e6d27c15c66979ff1c8e25c2930f27cb6b7a783da7c9c856d168e2d237cfc3d8b7274f91c348b6b7b380da794fa6c4e67e3368b16eae5702de0c87e7c4e53637f8345cfe4e4fd35ab82453e9b15a37a2c929eece2f3bac41deae09b17c9d0324b3f27e4fd03abdc55a264cd03ba44abcd67eb19c94987848d2413679204de2ce4f3d8cf8dc5b4791e8ecf)
(k 8 13 0x1830a2b3c3cac4f613265cf73d0cf264f63cac6734716213e4759e8e23c771472b8b133cee8b19813dc0a668f390c51bf3bac6aea3cd7065c4b3d1c1dd6233d412c4d61ab572451739b5cfc57848b3c3bac62243d7a5bc58b5415cb7cbacf7105899f270feb71781d5675e96f1541ce4628fa5886b679692cf0309db3cfdab47b58cf1272dc5e41ce4bb89d5bc3c08f48c0ca923962206470ddab473d8568bc1f6222c4ad19e58a46934755c6c27d8a52420a91a8c0d620b181dc539132546e22b59e33c2459e6b60e7277ab85b034af5498aab4a28cfabce56e1620bd9f4917a2ca6ab3cb2ac693392ba16291a4d8e4f23))
(br 134
(k 7 12 0x988f760e4b3f1314967e97867ce467c3e4f5312224f15182c54f82b34994adc8a98a67c9e1f2327231450b3c4464e2eb5d5b9292237309f5ba07767b13a6b1224faad9a20cc13442758227523118289cadd2731449cf64f83aa5d562e79753d6e9d979ef33)
(br 146
(k 8 13 0x2761469249c9dca42672940d3ec5609a22a74713e46ece772d293a7249e673b0fa12e69608268fa36cc522bd27609119cfd3bb3c0d63050796a81e543595e850a5ebd988750eab725ebd948d50eabd2532f055a7d1acd608b73342e65ebd6894920612e695e8c0dc6921d44b964e55cce40fea15584da7c4d8ee5a516ad9d84f95a975ecc43de9e25cb28970a2ce7bdc41f8b21dd06ded109f293875ba8e1633ba8b3bb3ca5631528e879479f875136c528e87ac64e18a58a7c2b89b6299e9113e5cc829dc9b628cd67c9cac8b5a3893ad41f49758da53f159d8b38cc33d23832ceabcee0625eb98a4dcc97da66b570cda49055cc4eee749576c654e1f2799c44a386b17b5a57a793a90501fcf29129936a519a26d1a1dc47895229f27a1ac7948af58a21e51ca9c9d230510f54852d4c52d2542cd679ef09)
(br 152
(br 138
(k 8 14 0x4fc3f8ad0fe9b5891ca7933cba5c15b3b58adcf7236139b4ac67615a4193e2c48daf44b974b84ed420b73b4fac42769f2b56269106b95b9ef6f2669793a27e731dc26d3ec54c84ca550515a5b8829a53e9d2a67f60883394ab050a0d0f3faf57214f3ba070f3948884f96d7a8182dd674f95b6943e76732c21fc972dce5a790f3949f3b95a6928e818ee728a15687f08f273dc2ab53277674c9dd3e9b58d648293e4155620b0910f97a0a9d4c82c8d14193e7f5e83b96f0f07f9c8166d6aada4da2ad3a26cf29f589f40629369fa9b060a54cb909f398fa99daca38adb3835ab49fb594915a4fd4f2e3708b569334fcfd62d5)
(k 7 13 0x5250309f21e43e8a21ea8cce734910fa8c0d6209c8aa7758d256e0b15ed4e4e7bc8c2f69229452aa454d7a328ee994189524f0523646caebd4889512782a4449d2a2474982a653e17a7921e48c159e7bc2487ab218305999593567a2d49cab22e5ab3d4159e4bc0ac9a6e61dd37054fb040fa9149e0b096289f3548797f21e77b994743c3ba7d36c12b25544dc14fa0b29d6ace56311))
(k 8 13 0x152b118958b44589030555084b95562bdac82e4ea993820b8b73de9e2651e3b25e998bd5256e0d6b7c3812adece7bdbda31513b8aa521a254d74246ca2459f49938bd17ac52a6a3a4ecf8dc248d92fab8509729d5b8a510952a44a895784a645de36cf1328499a1fc979d573150b2a83478d8a526497a458a510912ac97a37530b8b916ea3a844b97d38994a3a6c8e1722e536454af4725d1e455410992e62ab7b38ef0a0a59cac46796a43d392d62ab96a92913f4cf2eb3cbeb311)))))
(br 167
(br 123
(k 0 0 0x0)
(br 91
(k 8 13 0x11987cec8d868cf49aa7eb3c667648c92a333b109a9854e725b1b6cf1b17dbc5ea764bd59436533325e2acb7dae460c14fd242191a50aae66106972542f67aa18d9fc22a216324b9d8b4a1f1b13b46e522e487b062a2fb783a91645636b923643e2ac13f8c12624c5831521e55c36669d0ee2d843c9f3b96c234ef1b1539184a96c16d32778d90f1dc526a31913e1de1f159d8bede4545256b45c8c9691d2b48ea0b0fa4c6cfe52443d252d9310ee1dcb6204f7b78acec1fcb623a4f3dc6e66b1056b76ab918ab99892a7256c243b8a39cc66761dd1d0fead0731fd5a162738eeee36cf)
(br 75
(k 7 10 0x1473b46cc398758945818b11398cd5e778306d14c27d658a98e762f45e98c318ce37471622c5561d41061b8aaf4b58752446647525cdac4455475e98c2c49ecbe8eab8d9fc304c52c64a26c96a360bebd55ac63a4e5294c4525a22c431c6ca398e5e2a2ae1b33)
(k 8 13 0x1698c93b9e8ab2327b4e8b3cec4ec9548c24c16283aa44b4aa64ed83b79155d6b27921e2337b23b6b8181a53a4c4f3150d22dc6676496667b58a7c1ab038c8b93467a2948ca7d3a16c4da7c46e5a1a45b9da067b6288eae466a370918305bbdd9e771967a3c8eaf65ed3647427cb14dc961e21e8cdec589318adae062937b0bdc55054d90555c9666304d10cf828bd97c64508294d53d9e45d5c9a33d8d9fca9a462a6b18d891cc42c6631d43666475034cc31891464426a73d19c6d9e2c446706b5b3c23ab1bdc3c58c8c1639b8eccc678c5096b11354d858c0c4a56262cd45f6f0d24fc4b56a72cf8cceeae232cf1398cdaca9c3c22b199f919ab88aac43148cac53e5b094ac4c58c8bacc4ad0b651ce62a2fb792501b5624b569319cc54348354f25892d5a2c6731967cec04896eeab13d8863fc6ece77))))
(br 179
(br 140
(k 8 13 0x4e6d6cf139c185887717dbb1abb367ce6d73d0963064bc58568911ae72cfb5cfc19e58ce6f61626f2738325a9cdae7e58c58e739b02bd2b652d65a19e58e34588b7c39cdae2f4716e2dede1638d0ff39979292d7151633993823d8a6301d5331537b54344993a8691c436a927f4eaae8f1b22a6891558849e52b8a741a4b71df1ab156a72274c522ab109d398eead4e45c5620c69f62834a74b15b86a93e27e7a94a74688ad1369f8a845ab652b11634fb14ee2fb78629ec2c6c52c46e9f084a7d8a4b5691a345589bc5ad025bda21a4d50791bc9621441532693da7d3a27c4f8f58a1e4348b67b08b10cda6f5891e8e424772ca6a81b48e6f16e731225253677588792dc4c9222453677b8ab43788f0d2588ea6f0b67b23d1c59522988a4ac43996299568b79bc2c4de16cf647a3ce59f3b)
(br 146
(k 8 12 0x4f419e4b3df173f4bc6ac7b45cfe194776788299f0f1dc524790fed18aa0b1714a58a0a4e4cf93896ac419ead58c5493a73058be2d37530c131468a52b1828d53344e4ea2a69b2355ab18ac6c949295889f628c13444e51ab18a9152b41dd8a689629f0c194836ca5621dd8a27e121e4cd0de4fac43a858a2d5a1ec58a6d3e770eab78a8bede1ec22b9f1ba7c2f4b18a9bc445054e93d6287b1166f5891e8e15ab1123110b751c259f3b)
(br 152
(k 8 14 0xf716b67c452f0ad8a88299e7b87915b59ef470b2dad9e27acf88855e6c2d42cd14de1a4489ec5153982ac4ff6ba3c5c5ae2a0914de1d153de4e27233ec3a7e2b970838ab3c96884cb73f471153f9154259e444b14542b56267cff4722a84b3ed68b082c259e4240e67f1dd620feb167c555a20a88860a5612c5147888b79dc9c9325b344b49e43fdae2ab14fa6e2f5304162e9f8484e9692dc775889d16e3bac4869f03b8bd62ad8a84b5631109d0689a4f2b14f81b4deb156c542b4de0ad379694fc56de1624ecb42d3b34fc573f17a38a3051ac55b1513d48c459f3b21e4a53d27a979fe224f4265627717a9ca0c1b5622d655ac4d60b18b96f533fab62b1b)
(k 7 10 0x18d2d6236b2233f27288cbc84a2251c136b988a127f8b90919f3fc44a3cbed75305bd624fd262a06d509a29f2dea3b14b2b3e122d448b3c22f2dcf92d5ad1e233b0a9589a20915ed961205ba749cac6a67f25a4e83716a589bc87aaa2c4b9969fe2f478882dd0645d09569cc25b4788ad416a7ba3862cb596d1ed6083cbe0545a9ce62b1b))))
(br 140
(k 7 11 0x2d65acbf3d07f25b6b8b91f470b127c2c4ef9b4d89755cfc197b8cf6baa4887adede33c58a2a162a6e359ead9fc6c96a7e5691787917244ae162b70a6c3d8b17b7893a7e293274b53f8bae2ad24e8b8455652fc9c4d6b2a6c5cf30f6792513e9d09f2d8d527d46c533e8f3b)
(br 152
(br 157
(k 6 12 0x43d0917f568b4ac41b562ad15d564ee566ff0f8bc548893a1598aeec05f1dd5a5fd3eb18aa23a58bccc0f63bc461e42499a12ad2aaac812a4453a7b1b9bc589df3f0f8bb3c445154ba2e15d1f47)
(k 8 15 0x4f40feab0a1b492d143692d37fb59ae2f47045492ab4b9ee3dcbf2f0be15acfb58973dd573f16e115cbe7e2e11f4793af60abb3cef3f15aa3c9c4e89f66d621fc1fd5a48b3f761153f8734259ead05acef153fa7f3f174dd4c172bd6293a049e2b17414d2ad03bc14ae9111d9f9158b9756222b7122b4917f9e888a7d1d20a589dc9edff3e122b135c5d0d017c3c4ea7d6f7b3d82fb22b10bf0525cf722e414b127cee7b2a244488b3d2225b1d0509756315568c508aa64ee2862eb14fdad361822b4d71733c4aa0a9d0ba4f837c5c97bf9174451d2228e85255a2e9ae2f9b2fac4f755ccc0b2cce93151519fc742d620557498a88a8c1246a33f091a8d4e3b915895d15d87a3a16b558ac5c2c55a556222ef518ecfc8492226509569518ed4e7a11d9e856906978ae5e5f1b))
(br 146
(k 7 11 0x9f14966c548ea2ab10b98a9ee2c4ab0b14dd4c2f5573346ea223ab13dc07956a5d6315a4b44275479993d45c19bab9dcf7331173fa8f534d91711d23aa3e2e4e5bccd5633c47d1c51e66910f6bf947066b141eec6b4ac6937f99a7e771128e307272a7473a897ae4a928e51e4ea502bced22bd6291b048d95473b679ef09)
(k 8 12 0x8a9ef2f25ebd951454cf4dd4c33466d253e1ef41688792e4275223049d4fd262333081b363a1ef6f04fc5d334113261d473dede15a879cc3ca7e2f498a93307fa9a671722e55cb717f4fc5c8be2e66ab22ea392d3d8a3c741ad2f2f81971476676b30e19f0f19f2d2e3338ba8f3b2a69981fce78d4cd2e2e44771a1de1e735b8cf13f5cd549d87f99c3e2f1b888a3af451e764ed1b5eb149da36cf11d8da7655927236bd13b5ea658a1ac4ee4e91679cc2eaae92a918b88dac2915e85ae2e8dd4c10a46a861e48ced9f653de133d)))))))))
(br 134
(br 104
(br 161
(br 123
(k 0 0 0x0)
(br 98
(k 6 8 0x26c1dd9a3355eab93745c774da7c9ea0a0ae912b44e92f6b35af425d193a9024691749c13f29998c1ca569939deae29484a457adb)
(br 138
(k 7 9 0x44a94ad9272b6ab4faf45acade5c5ec3d6e197aaca4cbd6e4e32f0f5ac67e825e96343ecb5b9bcbc4a6ca2cabd9396e358a5106bd4581866e7f26f0321e4dc974faf556cd12710717528226529f09f13a56d9652529d55e2cb294e41fd2e830694bab57adb)
(k 8 12 0x1659386dd5d6599da44b9034960b510dbb4c244dd5bb49053046db366619b6984a7c529b61656da5c4bc14a512eab4884dc9bc9eca296aedb4fd8c624c155eb65944888582d442aeb2b6d3ecd99882d460620613551b61b69f66ce49c956978714948917a488eab922e3a9421d55e11b354757b396d9375a42e63a0773faf5160fe48af50355b3456eae173170ef370b9ad96315d4110a9fb4d5e66197add5c65eca15c3ba7eaf6913e0ea77b2cde4edb9489f43c17a77bbaae214af938ab36efe5dd5706b5ec9eb6710aba4ebd458b4c9db68310a40d4a0eb6b0d666a2c9ca4edb5eae67a9d))))
(br 173
(br 109
(k 8 13 0xf6252b53fafe252af1720f2bb1daf51f33028ca6ae4842893a1314f9465357999dc4858a1fc9c9aeae13f1522b55cb8570bd8aa23690bd4895a4fca490ddc27d8a27d3b5799a5c252c53b89aaed424cc5da8b39889154842ed7b1927290d5c628a127d7711094aee428ad944a51222abd628575d8ec4a53a43d8a2845095d7651c284d4ea1d57a466cb150bd8c91111e8caf4aebb3e85da23391770faccdc1354a53e772f511628a127d765fcb497cbb88d279dc9aa9b571095d94d30e2152fb4d56536518a27d77110852f8911b8832b8ec43d3929b815e8c52ee225a44fcdeae51c285297b1513e142bd143112baecfa27d6511a5e92f596529d0a2a7e225eb145095e3785790a734faeeb327)
(k 8 15 0x669ee0d6975e96f3f0ae1228b5e96e19a909eea53dcdc444ae87a4e7b84dca34d0bb3dd420af3749d5e24f71889d41772788c153e284f75b83ecdc3ac9c3bb1448441cbe2a8b00cb8d908c6c86b2792b81cd3f21212139909f45a5314896a20b8d90d64f25793aed7b532429ea6e66ccdd5455d8d222bc574f9414f61e43c878ab93cf53a0a517adc9f0fa9d09f25e3baf42b9f64e2ad2e3358b2cb5f5b9d62a15c12ead35af49f628a10eaaf0c52bc1cd1e1ba7e4ebd5dc8c1fcae4bd373dcf61dc97097a76ae1ac4e6eebbb5823d373caeea6575e87f0ee9b2d23de6e534bda9a461ee891295099a1dcf728dad23c28ab9dede2ae773df365b1293b9ee7b4f89f0bd4f89cd4d427f3dc5092e226460cbc557a970fa2fa86d66b04f42a2a7b9ed6e5550512f2f24e5b897a538516e4b9f57b1503597e4e13ebd4ba755733))
(br 155
(k 8 13 0x2d5a1508af4f521d584e95e7323c9f5eaec6d8ae137393f84f9593bb6c544acc85b65713e4d9fd8a36c2bd4a5e83eb6f0657066a95425e9fe2a0c5449749e9e41314fa24ba4bd3d0fe4f5512bd649ec5cf2bd0a22e247222573a82f9cc8f5eb6d767bd4c478fe0eb831fcf726c0cd348fb153faaf160b73d83ec55567f3def7031364e6d62ecfe11254a755626c5edc48aaacf20ab16e342f5777704470b294f91555a6e42214ab669ee08594939a6d5ca6a8b1123a2734d1731dab846ae4a8a42892d729b28c52ee22111629a52915eb1ae610abbdcf962af56891d8bd1394e97757066a7d8a5dc44a3850b95d94d445127d0c52bcf62bc5f086574b894b14234bdcc98344489a2875206e29d3bc5db733)
(k 8 16 0x9d20a7bcc52518a8a9ef2f25e8b96e3f862a7d3632e976d93f3dc378a89e4ae23d3f275dd4ca6a8249d8a7b82ad3645eee41e4444483c894120c2b96e25db65597efe4d488d348bd06da29a515be4b693c820efe4447297641d345dd06da2232f5954d92da45d941088d154d5053e5d936da13e5dc9cf79290789448b708d1d52eab5483ab6c8ba825b8db52a148e902af177110478ee0a67f8bb6d3abd5cccc535425e8b7878f79780be5ca5ed65582f4eb155b9acbb918b70db9489a89d8e96994b6cef571399a866eda36e4b5794a844eaee18d9b06a6b24adb4b9155baf66602167b9735af48aaae074f))))
(br 106
(br 93
(k 8 12 0xde306fe47aa411ea999d6c23c4151fbba8879254cf45490a0a263214ad448e17b21105a8c46665250f2f4c6a1204d9ca6e221d423b3d5ea90cf2f91e33c8e2d47533e2233c23cae23c8e7557ae48285126698c150a27d7ac1adc9d1725e17caf11e16c85444be0834a8dd5f5302f95f7726e4333548023dd50a7b2f52a5f0429fc5ba9a6d820dbc487f40d4c4844aa249ba996c4493d9993d529371109522c9b1fc8f1384d9d4a523a1418d2a13348cae75478474dabd7337)
(br 103
(k 8 12 0x51d6422d4acd133418bbcfc4555b230a3b590f4581d672794dd0e322dcb593d4ceee15b534dcdc4de1e43c418d617bb90f2b6c211cad4dd6e42a10952855740e42888a38493314944546908a1d46f68b2421ea66a1a6e3a025d0f168b09387a373d8abc8ca9cdcef5b878a11dc494ef5b057c84ea4253940a6d5aa91434d89b2588b242a1a669b05bc852a0473cc8537550de849374cd434dce4ea0974354c242b182f772154226e3d91cb74adac5093f3b9395b85716c6b9bd6d060950ef3da1a2c8193d528854a8776348550d6e1eb9)
(k 8 13 0x79adadc9b0b74d57b19066d4c9b56cdb4fb0406f35dacdb26f5b9c8bd2b6b745e1eb90f615a792b60aa3ce066f394d83cd6c0f359ada149ba869b8c8771b650c3c9094228423a2e9b40ce572750833a8378813ace50f5c856cdb66a7d82051cdec6830cdad9276da7c3890341ab640cbd45ab612892a21d6b210a9b9789f43db61335192e6b12e3dd6c84b6c17b333c9411b74384c744a83ba66a36dc3d7215a28e3a75056a1e7535d6c207211799f8de818a3a1d4488cce3a9b2b65bc90cce3a7b5489b07a7b2233343c6d88490545d13714da7d82c5)))
(br 102
(br 173
(br 103
(k 7 11 0x4dcd24dcaea517a179ca36cf703c3ba3216c8124985225192e95c1a49b9ae221dd027b4181ae5290a04a556a845055e8887720a949ee1e569caa926aa087749d094d6721ed27142570f6770f6284af550ee8494f4666b39419292a62daf61eb9)
(k 8 14 0x419225709120c91a2cae2a4f6a5246418d621ea93dadcc1939127a1d56d64dd27919272dc194a540a0bbb4bcf69f24299814509cb95c27d825cccc28c3eae2166e1424fd649787755d3f4393b6c2f632307374be222f45ea82c101f66a910fa9fb9a7b11999392442b90f5b9ac1830f5b8c14f9ec4d47f508214a156d0d8254aac08999a7d0f27287d3c42843c52694f88540ab5821d4bd5cb6e529d13549d42182b718250a7c2acb756881b053e8124e50a96521bc304fe938bc15c6f2dd72830b69f5e86d139545215eae4eb15122252214949dd5ac1123114083ac243daa54a08528ca4b8881414f649db69117103bd5cd246622db0ee0eee27b948c2c460ac14fb14f7))
(br 161
(k 8 11 0x12918223a69a4872ca54196adc24484929bbce4d22335110594b063abd07f3de120df190d63f91329107155e84bc6944ca43f9395c983153dd6e11d51aa420cfeb967a2c11730b04b93f81fd43190912d27f9485ece42844ba155b2999b053a081c7632a90eab967aac6791518954d7a12a47b3e3b390d62acbdc488953d03295c8bd204a114a5e840da65289848812925091d5ece44fa9e525255688109bc950534a7d132912940899ca53f1512e488775689ba4f294fb1582db)
(br 155
(k 8 12 0x1153dc3f87f4759f2324233e224b51115f88e34862849dbb92916932c450b330b7c197f0fea516e3faf48eb3e4607f84c54f72420ff5784b3ea60ff153dc3f83fab51d67c8c90a224a52d444861829dbb929053b9a7b1142ccd578b22a678f71093ab3ea6153290f754a94bb90a12154c76a6cf3d856c5456b3c3fa2a7bc0c283855c952bb92923a32c450b3355dec0ff098a9ee17b096788a9fcf733cf619ea107f17a6b94ddc2b4bd94c242b32715b0994a164617b2132f290e567c445590c949562acbd35ddc11260e5e52525851dc2ad733d88a16676b10610c2859f215c9820aec53de2233c6157748c44c2a2e2191d4e44ec46ee4a50ab917a9487b27d8a0813b90c4a53e854eb0666db)
(k 7 13 0x1eeab16e3dd572f111528fe678b7bd8f76dd4c5fc524ee55ab4a4a7d028e81ddb6c590827ed67b091b48f2548a9679eeab12209da8da4f21353162e91a484ed5c22e3bddd3a915cb6e233319e4845c842ae6536999867d4d0f0b9485b733bb8db08a9fd572308127d8212960a7557334b88aa7e8b25a33e7e129abcd53d0d38319f8b5588e9d4ad2528a9fc1ad5acfb5c8c2e44eb0557335b9ef4f))))
(k 6 10 0x4cc13b7799c5d270a24cd214b8b4a7d212675127f5993d6c26cbe8b9435ad5b9391145d4aa9127ad9762b529968929276d9a42521de16b71112f034fb04e5))))
(br 140
(br 104
(br 130
(k 8 12 0x28f3b5a8a4ced1b5ea7c4b84eed2694f8348af472b6a1a5d7a27d6ead13e4c89d95ead20f2225c9dadc93dcc2649fb78fb67b685a84ba4e691dd5b3b40eb6752222424792827abd92cee4e17a8f08f2657a0768f4fc9eb613f1b45c4f88327b255ec9ecebb0ee2667646e222ec2d2698483ed6e42ad06d097d6cde7956a5c4be2a990b292857908a4ab52524a56d5a6984a457a13b93a3c2395b4ba2e2d29145c5349088b6eb619b552225e95f478da0c1a56a1d4bd13b34b3523254fb144d92e13d849fc46e8e8ed144d93e40caaa8f3bb38970fe7751e9f6d388992cebb24251ed24844e287694f68aad04b0f24ed0b69a18b751e9e17a7911b3fa14e2214cd14a7e923349b22c07535d3d2e6d0b3da6127f28f219293b4444bd1cbb0794c93658d434bab41dc3f8e24caf4f20fb75237490775e96d0a12e3b66a7eb6b1)
(br 136
(k 8 11 0x6691e81d1ca2855ad73f8193f8dcf427d9a45c8da7c46d3ebd9e89d24b47085a2a733d1399e88191e8ecd588a3c6c8de448d8cd4f8a3c6d07492772562d9c28f350b509f58b370b3d8785ecf4c524a43d399eac6073707924edb5d897ab33d092a6a5797aec077398fa85a293527672b15e8572ac9f1258784e87d4fc3c3ace67a4de8eb16683065e1ec25d0a3b08fa3c6d9a9f13e5481f6769f66ac45dd1e3b84f95c10acd4fa5e7e2649f93b6d8b5b)
(k 8 13 0xab041a7d5a7512e3353e15c24a8e4089fb8da65e5a44bd944ed9a9f0b94b8834f8b9bd836ceb6313720cd25cd1ed32f3faf40f25711d3cab40ea5720d5e9125e5964e24adb0a3d944a8ada53d3fa841d6424f492a449ea4e8f0b687a14f29f5eaec50d599e85c4db3b1432775930d6e8e2073d8e8751b415bbacec51677493fcd62a28f352b42ae922b42dc967651c9d9fc9e96d0a9f0ab56823aacea8b117a4aae5c4909370ea473fcd676976681432bab516a109e9555a08e398ee514fe2dd250a9f0ea1fe7227d0a12c690f258cbf3d2871556a5d7ab100b23bd6d9a8519aad4753e2b436cee2d8773fa1492808f3b1d9fd5a9b15a4943aab4ee3346d42a5d620bd95cf2ad0493e81da365c4b6b142a7c58d474288ea5e790beb156a5c36d0a1a44bcd26b5695b0ac9a4ae564c67992a457ac5)))
(br 98
(br 130
(br 173
(k 8 12 0x668767f1034449266a0c2f52217a7d1a42f522348d6d217a919e91b2d33f88a3c63466ec2b5da6061aa67dac5a622356067b8d9092233f4842b6d61aa4278f611dda67647106244304b121a7c26d5a33d222367f4f8144897c8da0ece7706db35690da488fe7e06226c7e7503f4895ab127e063b87303eda642992c41ae7e8da4215c399069927e12915ea5c3b866afb6906ad44d38d9f9471de424ec1ab8d4e848a7d9b3f8884eda43e96231aaa9cd332104ce367e26612266ba90a457b27)
(k 8 13 0x16b28e28f31b5cfc93c6c9fa42242bb93893a552514d908764864a243274aa3e8f3b0bd40e365a490c949ea567620cee12a9d9552d29ed1e36bd28e8d8b14d8d7034bd3c9881edac779f888d243da7a888f45dc9caa9de3649c1ea2e244ef49009f3da46c76f11b4f9fcee2ee4e4fe8f259dd9c5ea366d842522bd46cdbc88ae89c5aeba1b7970dbcb99e5f147476d791a8c5c2c67a57891123095ea5d2a19ea908f5e9694fa441dd034fb04819039dac64a12251ad28f2c64feee772de2a4db46f2e17a8fa3a5c576125768e2459fa8c5e9343))
(k 8 14 0xcf12a9f1b71d045eaa855196b117a4816dc64b554f93b0d455546554fe854bac44fd624fe364f451d1e764b45ec6c0f68f3bb3887a5a2a67a28cb125a57a3cee6e27c9d03ad167aa9306b612f472ed0f09f9d8bb27e9ac109f8cf3ca6c5ea5d5a4fc3eaf53eb121e2b456c0c1cc8e4ba4ebd05540a0683ad9272a20f2ad0ee762e3270b690d1ece47a4825e9f470b6bb0ef0f5c8be89fb39244f9235dd441e55a0b68f5dcec8188f19e779dc3e6e998a8611466dcc44edb6c121e1dd3eb10ada66420d2993093552426eb61a6764555ba49dc133353cc0d62ad2ce9b89916b36e8f71a18564ea4c8d498962699dcb445d03a39035cc8ba464d9176dd0ea31d37a2fa99a292f2e63a1b6891b64bd0a999890f15bc687da285596a664246c0db4506da4c555a8edac4c8ad4752e7958af612d5))
(k 8 14 0x26aa09d45491e8e97acf1462864b4b89aa861e1c4aa91c216aaa33aac44f6ce2f475ad88ed1d511b65a25d9a5552d4e4aaa8f3f43c3ac6c23c8b5490f2d6ada0d4303678db06dcb53d9b93dadaa41b6769b5d866d5417a3d1d6871d0968184a9fe1e12a7f3ad1c544952428f57a3a96aec225520da8b26d6223c9b25a9990b3e124851b09b9557a8109086f9fa645b4da9fa6c1b4824c8adc855e8f238a1e5c3ccdc2f546484db57a3caf4728625e3640cb59b743b180ea7f33d422d5324707550932570a34ca5e8e831359d8bd0db5a8dc6da3d322b7036049a8cd2f6067950c3c1ee76484ea276474d81633b3691c15e7636d1e36d5f372421bdb7274caee2ad5)))
(br 104
(br 146
(br 130
(br 88
(k 8 13 0x34da45d86956d242f68e28f9b289495a4a3dce2e7905ed453e1513c93b44a7ed243c1a52ead10a0a68534851e6616ea2652ce8b9dcf216d129fa4947362511494ed6e09f3dadeb61decf6f2ca2b6cea3d0e52cd10a2951a1dc3d8ee8d66845a2f038eaa42b49fbf81dab40ecfe9fa784dc3cad085b7ab63fa7ece277692468d887a145b51276a79034ee87295b93b0a1da6bb3d544459522d33ba1d6e4e15b432f64b91b2bb3b90850ece6f87e4c4b952a1d6e8f09)
(k 8 13 0x13f4f11b40ede3b877ad8a4a14a4abebda7adca18a8d253ba7d1c9d93d8d8bd091ad8863fa7cee10346d5b178fe915bd9c2a51a4242ec9d1730449d17348b38b73b215228d0d224e8ba14236feb39a67611a6988ad53e3069156c478694690948dfc486762b29fb391c448b88d2918493d15a164894fdccb2816cd239a3d3f5bacc9c489534ed3f175eaec1e41b4793ba6c97469290fe2bceaad066946120ee88b34b20fe1ce22c12d29487388ad4d28d11a608424ff3b2bc2ed459a8922e46846e6acd3488d193469a40ff8356cee3318b34b36761d4348955e914f88d9a4af15b2be377f2765789b4ee2247109276afa184dc44af54c9c5459a51d531752851e376f45cbaabb3506d4488d0ae4bcc4913cc842355a2453e27c911235b4b86d19f9d9872bb9d8de4c2451e4bd6e8e15b56d64b484fd6d234393c257ac5))
(br 136
(br 173
(k 8 14 0x528a5b69b494956cd09f9da5ea3839a7d2e5baf45d9414d49de244ed164f4bd17b8944e7458a13c1bf8a3a4f152ecf74785297a2c59b8904ba8613c19b82ad62cd09727d0a2bd12bd0735e8a4a12b166a847299a8d19a5cad44b8516a36ca395c66a5d3a29487b6c9baa6334696da7d8a7b8f7c2825d3b2928e27cee27d2ec53df36510579b91a5b956394cd5882759a8324e2c56f0f52aa44865e2434115543ed36d0b1314486a6bb5ee266e0c54fc24a395f4dd77219d8c4abf37998ab03aa358b6d5344e89f628ab58b345886f27c4e97caf5d8af62af64f59)
(br 185
(k 8 12 0x45443ce558a6cab28e22b4728e9f1173f917a3ac5364dc7f6d86da2a456633722b2717b475dd4c163831370af17b4a7cbb8a8424fe2b92eb1037af562bb121aca924fece9fa3ceca497f23e8e7b84d9b6c52d2296925ca74a394951d3a7be6ca22e3570d2528a5c4a2413eb16694a44858b34d3491625dae70a2422759a8f0ea9dac49dadc2be7b9bb6c07e9d8eaad522ece519a314d29f2bb1d0e51645a2d4b8cdcbe4dcd2176c539537691b65e9ee0a14fb34e558e14276ba72cc6b333)
(k 7 13 0x4bd3f1313f89ba3d4c4a48bc553e22eb157e8f3b183c58f7bd854b6c7f1b6bb07f36f064bcf41fc98aed7a2ee2f1517a2128ad8f16486f747a984fec6db5ec6daf77f13655e2c668a2a2a90e2512234515c94d51e538514a589212c5365d866a74b1558bb11e274c54bc75b6a904bd8c4be0db630b4709bc1d4f175999915115239154bd1c39a528a9152b321a3a7c4566227a90a7cb1a3aee7737)))
(br 132
(br 88
(k 8 14 0x4744f8ad9b6b2a7d0a81b3426d8a568db56436d8b654282e75bacab5424bc596b7238181fd8b53137431b6acaca8513556a848ec0f2a144c55b51d206adb89d4878a14f9031479aa855aab2460adad2adc1d0c5ecda56d8b23ab85c55b4348c56cde0729155368854f89f6282483c9252e0434bda50b9316f56d0a0a4fe5b6687923410a2bda49228f59908850bda84ae8b36e4c0aa473f84909b0eed27f628490c22a8ee349fcae28479369d432a8e59cb3d0e52292a1045349b414a16b34556cec30879057ba984e61fc23a2d561cc49c56cdcae8b015cbead459dc5d8ea569fd420e60ca49349fc17669238ee854f81e4730cacd2490a9f092484f215b1dcec9dd14be2146534ab4144652486d9fc6d0ca28924d21fc6d2f9d52ebd)
(k 8 12 0xa3cf4db28e4bcd66daf41b4db8794346d034196924751143ada77374fb345095a0d7693a943147a1b6c2d96f1299bd0cfecd5288319a5c4f29f1b62868a0f37130aa1d8ed27515aa38668f3439b89f0ad2870a2cfbfa1d8ed27f5ec54326a9c3c4ec9d8ada7b3b2b9e6b33704295b15bb4ced1e79acc9d7abb03a9dc974691d1b6750216ae7502d8b59b3b9a89db36528d4f92f137949293da360ec3fa7e76cd276db528234af4892f48ca3c6d2e6b0a39fd4adb04eeb28f4895b18c4f547147acdecae8f0575a6fe8d56856863489212454725ced1b36d2e795eb14f7))
(k 0 0 0x0))))
(br 130
(br 173
(k 8 16 0x2764556e3baf419a4e7b96e1bc6b4b891a455915a2457b9b123a492f5ea063945b6d315426227daa8f72dee609f5dc9cf70b191adc5e2b5530fa56a7ab73de9e49c939ee9f08558adc8183ec5676162bd32a5efe2233f09f62cec54d7a2f58a4444faa63eaf5772704ed7ac556a5cf7478ec9181e56277908399e44bc24b55e92154c42a062169e25d73bfab44baf47615a72c549d8e581c8cb396f0fb794d07787af4a4a065e9273dc5e49ece0ff15394b3c3cefcd29a5e858c2425cd315569968613ea496d22b7d24d1d0f28e7b8bc7b96f6704fac61e771caa3a1ea7893a7cb7bf92739493c3cef733e9345e8b703ca5c915eb145bc794b884a2a9742ac55a728b117a58c9e1e122bd3dd765f16e569115e81174749caebd2ded62dc52c0cf61ef1113d2da7c6281f64e575daf6a618a9743c2b4995ec9db683)
(br 164
(k 8 12 0x1ef3f0f658957472427b8a3a6e2f5310f8a9765b48496d8ac468f3b0e5a394dbba2a17ab6da43fae2778b94521ea397b15396233325248d8a43e664cc4ce46266ad8adc490c752e4ecb48b1bfccd6e22aad12c97d4c4ed332592fa9a5e8e7bd3c55af622f47b584d8bd27d7717a98a3c845d97a0b4db62e4d56c56776716b2a48790fa3c256226c476a2a94258a7b841d1c4fc3ce521e729b42661ebd2f71d1b635a22ea63b9fcf72685ee8f6910f8b96e7b96954c8f9723c879b6316777f1dab62b43)
(k 8 13 0x45af47f8a92117c7b62dac49ece16793aeee7534cc5ad166dd0c544b8aa26929aa8aa6664eece13356a5c2f52ec53de9e294bd1035eb1450d8adb04c95e66bb41dfc97947b5851d365dc5c17b655dc9ea64547f2ec2d3478aa424d9d8e513ba9a7c1fcb12ad3619ba8ced534fda5092a25fd51625699988bdfc8b9de769918a22b4745c5dd46a63146b0992baee668311e0b199c5cf74d97ee65bc5ced2b29175eea3471364f8ab81a77672f22c68a72a3a27cc5879dc2953e589033058a7bdfc1aed66da0e876d)))
(br 136
(br 173
(k 7 13 0x27c27db6bb07d58815cf2b55d8972ed5910a5d9f67abd1b624edb5d9690bd3ec253e21e1f53e13f275db6e8a27c971765f28a84a0e7ac525e25ebd4b96e15d9dc3c9926eab01da7cf22ec3ca7d42bd0ee878ab4fd9c13ebd5b827d7ab7c390f27cb7b389d95e8f3d28e4ee6e4b84fa1ebd5bcbcb38a4c3ca2a93691325ed564e09d4ca7c9d93b3bc3c2d73e2baee6edb3ec54e5)
(k 8 16 0x5ac1154fa6e2e93d4c20e2a17a8bc552f3fc6c4fa8f3b06d359535d9b61acbb1b635977151771ee7b338d88dcf4f736c9d84f63a72aa6665fbf8a39cc979eea517a395528b91d0fa52c54e50be5c9ea3a729dc177a2b13336d915294bd9e9ef7f2363942867a7b9b77f23cfa314d227b1b52a0c4267a8a9ee39472aa472d66665fb691d09f589b6c51762f53eb396745db715396922f45a8b5aec745ec6da763d878db419275dc557373051e1f15396f649c9cd1c17b690bd3edee5e2edb7153dea643ca38aacbd7602f42e7f4fd1c22f555eaeeeb159d88e8a49f4cfc5e2ab13dc8784ead63a2d4bd21f172a6526ea7d8ab6e6737))
(k 8 12 0x94805a79b4e544de77290a49fd42276a2a866e2b73b0852091724d26d3355884195a7f0fedb0853e89ddc49bca55ab1529ca252125b6a527a27d0a4d46b6d226c9701b4fa166b3b08532ca55ab1628b1162ad10b6904f9f4a1909b64847913e4ba158a0f26512e26f47509540ec05269a4da53e8558cd456c9d9e6fa2ec5690a31485be9e4a1b985895b1768328a16d33d26e59458cdd422ec1e4fa58cdefa13d3ca14adb4c557b09))))
(br 114
(k 0 0 0x0)
(br 130
(br 96
(k 7 10 0x5dc445da42848a3c265a0ee9b88a34254895d84daed1a08e4b8be953ab5456a3656c9b889434fd1725e0651c3b894d751a4a59a91034c266a2f27990ab676b122e24256e1327306b7ab7673b8b1c254745c84c9cd23346924f691128b8ee34d649394fa3c265a45e062b26907793ace9b1271474cee3593486d244276e26944dce229f)
(br 88
(k 7 11 0x40c226762b45f24235ade915e89181d6c4683cab5361cc0666d4d9fd3e11b3d9ac7f33c3593f67d6d23672428d8bd56d4f4b8224b75b10996a6c4c5373325a59d8d5ee12054a44add2d26433b23d1c56e222b62a67721bc848a77210a9adc46d254c26e235b46c4868e6349ada4a3c86b73b84c9c9d854cb6624ec4eeca2cf3ba3dce4317)
(k 8 12 0x13f032f45ed3c2355a2bc7f4fd9c4857a2777f2b897a369de4d310d25ea235b23d1c2229dd9db62e27144451cc6a62b33b90c9c4d890d1e7649c2d29f2cd642a26691e8e4ee2f4909ba8a4289b994717a3b17a1dc3b9653e449f417d4fd4e4f59ad95b2b6bd0c60e20f4924d9fd3e67d9c46d5b5e89f02b6b7219ddfcae46c9ea7c46ca25253bb7a9464d5b8d99f9daf48f470af6795b4f8a9c6d3b11256d6d7b2784a4496a2209bac856d6e1321113110e2908bb889edaa50d5336c56d6c9f9d428f0956c3ba6d227b6788f4f4978f68908f8886f28a6cc885b2bd12570b6578889a5369ec9c2e68990c5d4aa9)))
(k 8 14 0x692343491acf025247429126914f9da35829f27a0a2830633093b28a7d2944a940be1e3262d8892967b3b0c8a148928ca53e0972588910a9f25c773b56ac4968d21b5121e6422ed0f0af5da1f215c81bd36bb1129f6082265a6d2f64489b146899684bdcc7726e42b90ea4d92f1ac26d1a164469a53a52512db136b1b9b044783a56cee1768f23a7b4d8b929512a98894724f67095239659392f73146770a33bd3c23a513aa6c474a2474ad3c827731a7d1c3b9376596aa423d521d44fced1a4b5034ab04238ee5694f4a83a9dc096739dab52e27c1f8691f59ead16551c510a49a126aa2b44bc0cf2754dac41d47d2ce306ba8d9d92d11e12b2d239a454851cb6e3111624edb677a986309b4f95b3b33e922548312a58a7c2e33b58ab606444b1222589b46d98430962795ea2612d5))))))))
(br 155
(br 77
(br 110
(br 165
(br 142
(br 69
(k 6 8 0x56b0cf714a08b8ccee6b5cb3c25d9e7b8e518b55707493b95751436aaea29a4c1a52679ee7796a22b1)
(br 58
(k 5 9 0x2c44f9328cc0418aa3ac53f6913e2c5a33921a28f738bc24233019a8b18bcb4e5)
(k 8 14 0x679ec7f27e973dc1278380849c04f7a68a93959e55e527718a062a7e4e869de023fa8e679ee30c7f1acf70c1aa93315eab4a662b10b14a9ca4053154b3f5249079499626294542480a4ee61cb29b28869dc62a1b5315618a771fd32436529fab9392524343bc9e038312a08f2754b3cf7a48771564ca7c80962d1889011a33318227a7e4faac3450d396f69f8e51b4689fd3f290bdd2494cfd5272b3c305014e6ca5de93171981ae038333cf71623f8c5407067b8b1678f7405272f72933eae772128509f6294513398ce5622549f8f63baa59eaf1a31124df4549a21278333e02949ee4cc0cea5bd9499fca452c5c8886749aac549ca12e2ecfbe819d26ab0c180b0c4a662b116254b3f521cacf19e8503592eca594ce0c58bac4ee93202404b168c477e5f)))
(br 136
(k 8 12 0xb1096ac4db03162d11622c51616ab168ce4204c533e5a8496a20436c0c84b468e22c12f5558b4672750679e6e20d7650d59ed267233cb145947408c51819aac6063161a9116a4f6669c8b52ac459564a445a2546c38683eac5a30104c99d8a314142935a90962cf4ba3042d4c18b8b510d5ab06529304f5cd820433b8ce93098c36667f5ac04f219d394b496b32285556889907f4ca2f7728f299aad4526aa40436d55479ab05629f)
(k 8 12 0x16b3527a2b3759ae0ccf14294ccc2a4913596b5dc9f22ca9508b50a158dd4549222c56aafb2891514a1b12d5a4ce4a686a9acc54f45ae8a28a99a6867abdab018b8368fe96c5ce594c24809353565a4cc999759a8af2d5ab018b85a99c7b9016096aab2721dcab8090151b0c24c5d339010671dd26c13c9ee9f94c3467a022b4b54b4ea12a9f33c3aa8b0113e45e022031767d34b8a8e67a03354c8a4cfc2a49fb898180917a3cb6520952a4ce2a53ec5040c5ca956b3c9a8af8bc05aa2b6d128ab882d55f17068d162f49b2ce48ba6a1395c67a6868f17b593545e532d26a2533da48cf28cb596cfc51eca9a83393dc1dc433d1c48944f25449ad6e7e2734768c0d6319)))
(br 157
(br 103
(k 5 8 0x3cc640ee2c65b358ca12a9394163658a84056315bd8b2a228cac44056558d64b9cf61f17)
(k 8 15 0x1292071142458a1234458c0e2aad088c9d15a9858d162f0120244884a029562860833aa4c13696b1908e339275d4ef1558a7c4062a043ea63f3b8bc03ec5486b13ba7da2314b8867cef1987ac4aa88cac61e7b0956291958a7e075b13e40488b1442515ae9e67a4242d69f62c65154a9460d1059cd2992060f9b56a2d90d3e470f69711912d8caa48b0471f56a9f9a9112232d262a49165a4c14fc562e13e4552d36c4422b693cc66066758d1c2e7015884556a4f4f8b12f919454b3aa42c61e2221624f8cc3c304f22ac566a9f10158862cf4bdae6968329e62ab14f8b522ac54ac5c8c90f8a83cac48caa454a5e295629f2329562c0cce16b3d15a950a95a880a7ab53c92a9f1598790f8883153e56c0c27c3e321a26d0794fad413145d8a79bac3e2ab13ba4cf7))
(br 129
(br 173
(k 7 9 0x2eab14c851d333128f119ac5421f1109f889ab159e9ee0679ca235f0d18aa227558c94079a3b152a3168f12661d9ca3b167a5753913f3f3441b4d1b898618a3f27ec3c19d44f8f29f90f3b89110fbe9e43d926d133a656319)
(k 8 15 0xb3c548aafe25a0db2db48d18cac41b6d25ac568e7bdcc51c0ff3968c65627b86d2d62b83093157ab60e3207958c6487c444a96351629750d13f8ce1acb8b1a6d1499c965131b2ce450a6371689fd5a186b39fe1eb18a97132ec302731787ac6220ad25e5e2a0b1889dd2753272848910b1116912d62f39888d52fe9ceac4e4d63f8ce0e7a7be2c8c9358a852c445c836ae556185a39fc3699d321fc27a7c97cb80dad55c9d433a64f20ce99445a315978a8d1d250f2a88a2d9e8f1904448e33c3c1328bdd6634736849c3cad3b8993053e2ac3a93943c8f2f13925e0c1321dd0cad238264ff2f3388ca639325c4c583157673f99c964c405e1b48e7f33d9cf7470ee15aa133a4da315589ef7b))
(br 169
(br 173
(k 6 11 0x10d0a0b45620d158a7d5f151624b909202017a8562994fc550f3bdcc868d52729a83ba035f1d5a2b18ad948080b54e5423f3aac5a20933c9dc75534605099ea5e58a653f11)
(br 181
(k 7 11 0x10117165d6315159808d58ac34162acc053dd5c5c8e8b89154c91da204e4d5c4562474fd9e2f4727268a0245c8beacdf8b2a7317d7eed6205ca5c9661c3546444cb8b18bc76b22731d0a4ac5a3150978bae3119eccc2c43cc2445563018b90f4061acf)
(k 8 13 0x2c423c041de67112122633325b01162aca7b498eaa40b523c04f223a9f4a9111839cc743f85095e2b4ef712887f15a774c93367c21a8f830a13fa667b14150aca8892ceb1558b448099e305014a8771155c94a619fc6184bc1ccc4bb3d470d2724045c96a24d4262c46e211123d54c53f90105a91e029f0a98eb3c8084e4045c96a5d54311b8893272a11395ac44ff3d3c862c7515344a3a2b09127014a9395252d068ce61e1a3393a83b97522c7e49ce55b1522a4993945543010474f85aa7db33487728e99a7d824b49c8d1a393f3307e3d8172ce474fc3cff1158c5c1398bc4451d439cc749c89cc5c9ca86ca132d1a491788c55621336199f0d202848ad8a91533c9facaabc063a9527245e224cc62ecb398e888c5d552ca4ce233f0eeaaa865c43d86d4c9fd42d18aac6ea223150f63fd1c8aa5e5f7b)))
(br 153
(br 189
(k 6 10 0x10d09f9f8b2d24b2c7511688252718aa84aa8a19ca3b654462eb104b8691520257d26b2c752a0889dd3f3f098d962a8e94988b44a091db29414e6231758dd4f7)
(k 8 13 0x5c412715b8d6da272ac4446e6436ae30c47450b0715689cab1b5edc4748ec04950930f275b8cf4456923171d456e2b1689ca3de1a9f07707788a7f2e564f711d88e0c0eb2d0ea21a4e3a4f6229f0acd5f4e23ab89deee0b1aba031d1a311c192f1607780c443b9291a37156a03151622c4d62235f28294d5efa1027ba7c6b1864a53e773a82c4d2a9344bf1db5cfc23a4d2ca8eb4562344b5256b2172a19e82fa4d973450107b2868e28ea1d96e659480d76ee2e31515b6523a2360355c1ac45ceba5ce9a0eeb52ea9cd952d8e92d88d642b311b984e57588a84889aeef3dc593934501171596629ca3a32e8e9de0251d498892928f1125280824c569288ea4888689023f0b69f8aa8706b10794f8aaa8a7758a222c50f8ed648e8b5808b13449f88cf6d717))
(br 181
(k 7 11 0x28315405191156aa526d10186b149fc74848a33de1a50445d0db3ca62a2ea4a4db152ea36849f770162c36ca27d3f45ee6a11098b8bec751556ccf9fabc4e4e508aac4fe7ba7c58aea456ce7ba2ef60fe9f28e671753052a5648aa85631787939404f72ce22e6b3df5e5a76f839fd240f794c35163dd3e09751963833de7f2d)
(k 8 14 0x272a9272d113951da3154348a92a4a4d14742d5a31558a7c2ceb18ac5c12e7e23a68845c753f491578ecfd17588c1c344f99e23ab55588790b176186749a5412c8ea7da29f8794fd0f8bac6ea20262c2428f1761c3c5c5018c9578e8c6d262f3fac9ef8b21a589ee4353f5791521a4e6cf272528acfc50b0c51ece27e4e9faac4a50f4fa4eca60eaf5b02a2af8ca3a5dcbba862ab1a496713957868d1c51da2a18a8d15248bcfc165524fed150c56eab101a34750d962b2f5592f21a8ba142cb1558a5ea16191947428ab18aa1b671627ba2c1b51d8a9299f8c31298aeac7b96e92aba144a61a4a413eb194d2436a93658a84a516b2c562ea123a43467c767231612afc18b3ac462ace0f2a90738ab4494a7c496ca8797312936d962b1758868c550f17368a929f9799d277b)))))))
(br 104
(br 134
(br 109
(k 8 13 0x15e93d944a4ef571272cb15a69212cb153ad4c4ea0255d1162d2c454ee33c0c192ad4b88116a7b2e240503596530f1572d58a9f3b840ceb1516556c042b606c533873034b255a970a581852ca5121d6022958a670d84497c44a026716a0eaad8083d9d53a7717d6c55d5a29ab92b43255f153a80eac9444ceb54481ec8e8f0c14091a0f6af0f6b52e4ea774e89f2d4850339ed928ec44326be223692cb29326e2129609de1ea162ccc4ccbe1b40e630945170911b4d24fca55ac113e4686d22a593a881ca488821ccd1140e5371474d2b53b84a4d246ab40a30394a9431b030d28cdcd5ac504d3a93188899dc51db9ad4ce93)
(br 85
(k 6 8 0x9d99b242eb033f8ce1038a9fc6727cbc5289e49a020a52ec56061744f0ea4492f3f16a9f99c8409d6a0ea4456b4b80864c0e2a32488ad4222675ac842fb115ad2e6679)
(k 8 12 0x7f1063fb1413cff2f0c13fa064758b2118a06299e5321278c52e9ee7b06351d629741b494c85825a93cce93077a594b56c2867a1423a9dd2990cced656c4bd2162a94514d297c570645490ccc26669a9abc0cebb2e87557d94908bba593d4866711129097e0ef7153fc0c9654c8a8b562c0c3c9213b915404af891294b5b8a02c533d6c4567a31515174790c516a771f93caba232990cccf6c9087d6d292b715979ee2958318a1d62a90890ad645521adb148aaee7a5d16a2d62a2357679a983adc54d15b171155a9e45ad1127e3173f56cbb5794c84f799852a232918a446529093c4e652224a59e862aba56ca6425d044582b580976793de969f)))
(br 128
(br 98
(k 8 11 0x84c754b03bad4f6950f68e96a4ec4b5695f2115e32499909ee2a43ea3ab53d83ba344993246a55829f07dbe919486ba2b55d14b4ccbf1d9f88eabc3386d3d81b44992919a2da496774b8af524c08c98eccc494cea4a235302ea642ec96ba1fc9326a2825d4d6ba5075a7756cee2ab1126444a485d266775d4762a08f17e664704469b333d8692658267266975493b13b90957ad949999dc878511a4818aa14454ce304248db153ba4d5adb)
(k 8 13 0xb53948a96a729152d4e5c2934486b660849cfcbecce3a729210514a96a9f36e2a182b53949d9b62bc57a226758c57167d1ca2ba4ee42b5394fa1b71d394559154fad67a049c769624ea7652661b715a9d241a43ba7e2b3b568b53942ac8ec856a729f49d83aa7cee4555e49ab6f227f3d4849ea4224db6ad0935ac7455a4223aad6dc54e5c5a3c4fe9655e6615e5cb6ca4845cff53888516fb259dac4a4a66324c4a4ab19d8b13ea562a09ed04ba7b3042beca889179daac90a3a2233d8ab249d86722a77c09153e8a5cfc9dc548eb15a9cb55095112b11b61929522edb27eb123ab64a0932ad6b3f21217b99abd3a9702b4fe9f3b856b6c9549b063a728a4b24f71722bd3a325452ca6d23ab9a933356b6c338ee2547db286d306b5071c0a755e0ad4ca2c34c3e922ca690b29dc8f8d5f4494adc89ef5d9dac62b43))
(br 114
(k 0 0 0x0)
(br 136
(br 146
(k 8 12 0x1566d8aa97664a7ab18b927151159ea4229b592d38b5085ccf41fc938adcc9e9544867747b388a8ab9f22b8951eaa4cc49ac443cf65599258df54d2671d98ad45c9155a88a9765e0c92e67b15908a3d4d3304562e7fa9a078b19227a673aa535b2aa45c7b6493f3b58a94295093262a4ec6713e5e2768ba942775b46db44ed3e5155b64cf64208b924ff5340c45ea6516677b2520ce8d28f3d3ad6c4567b3b588bab253b1535308a99ea681a4c33ad22d41756a9fb883b8ceb5aa96987d6c5891d24c56ee2bdaa6675a84fa14b49ec534ce17cad99c767554ccdb6c5)
(k 7 11 0x8f8ead427f3d5a56a36d824fcadaa4c190fadb6e8ac508b8fb8d4ea9a52c10fba9f56b338e87d4741f48e9b6dab11692761758a3ab50c95d62e3e87d25e5e22e3eccc3ba4db69d8a894d2c0faa53f96d474ce5d0a94c84f8db15b6a3ab10674fa3a05a9f66b7109f3256b550cea2c3eb6534c922f0f4551d99b6d8b31))
(k 8 14 0x13b1f4a6d0c32426b493f8dab18aab4455920ba4bd6c193752b6771558b14818ad648ae8a156a942ba5dba87f1847956ac66a26b7527227729127175687d0fa195c68c5d6cec20c0d5a7f13b4a55a6dbaac452ada5c6ba0daab4a55b2f8acc4368a69fd036482872f276819fd93152ec454779d894a2a7f819151b4ad81d9fd5b3aa5d42b1569574ec2bcf6ab83dd6e06564a99db249387f4b881a772951e621246d2b62a05d2b53e770508fc93b99718199eb6b16289d8cf2f0fe5c84948481a773d62974649034ed8a9509ae341d6e753508bd89cca6b66781850d5a369fc3699250d5a979dac54b25)))))
(br 128
(br 98
(br 169
(br 109
(k 8 14 0x1a4b120c909ec2143a932a93da7c242a1b58a9ab89f264ad8c14ceac9e39a3c9d90fad921121c3b5f0f678cb8fe665f1925495b0ea3dcce224292d0989ee67110ea969333261b2150a5c5751d9084ce221e5277b8a8b4a92c19692d11a48c4417e5a4cd0d8aa15720da27e672d4743a81ecb5830f1272154811ac19693b8a9a43253e46a148a85556f0211ac147a4d5a670b93684cb06424362a1b4b0c850fad84cc84454d24cab4968baabec124b5b908b4a92798aac5260db150a1bd858dc41d99721afec1abc8425a3f58875243795685cf6eab8fd730f67840ae458a9a3f242a0a2247405dac304b988a3a64a3c60a62a49e6e21e4c9102304f6b9a694455e42969d4429116084faf70f8aa666677)
(br 144
(k 8 11 0x454354b192d7467982267ae3384523464d9467cd42a47b1d26cb413f250994f953355685ca13750f65a2a41595c9e502d586a8458a3a04cad48b9335558a54a9026ac6768b8ea9f33a4c64f06b98cfbf927b095d2ae2450956dd45696526357aea3a3d0cf6487515a9333dab0dbd8c145456543332925262a3265a12ac986b3ed633c49c9c15a8d3c91e3d9d8c1abf75046e36bf25153651354955a19e5d0f2d586a8413f8d33f5d92ceeb677)
(k 7 11 0xcf938ad84c348e8c949e1a4746ac362f4b2663f825cf6b912ec311acf16b0bd86778687b098cccee4bb0c0ea5f1392ecf54a8c2f7412bb753b89960c3064eadcec455333f2ba8ec5d3e2bb2701faec9488a132d24e5ec67c9e971d54ac4969828a91d548aec94bac3ca5c744b6eb159a8771312636bb8a9b4b07533e4f5903cc952d3a9aa25a7764dd61a33f7552c670bda4e7f652a3492128acee2e95)))
(br 165
(k 8 15 0xa9485333114547535548a9909cacf08d1de422431d19e90cd55272dec8c8934b642485353271d549cb3f09fcb6e6146a2cb6320ad67d1449a76abcd44a69e2e6cb2d9092933c33e5b7d27e4459e758eb6c4d4bec75824859e4d4484eb1d9fc5cab93e2fa536e73126b2d88860c9527e6a146a2a85b72d26b3f8c8574b5c0965ac95984cd5458bdd41cb4d4a6224fe325642e735aed5e435b34e26a90a6529989211537d355825749a93294cc42c66a1de42c14f9210a313eb596c44567271d9fc9c476f64cdb61433123ac14f89713f833a91da682677b3b9ec34b0c9f24230d1d99b6e52034ddd822a373a6ccc4fcfe2f0d)
(br 157
(k 8 11 0xf730f2150424eb1909ca4e935394d2484e51ca69276f67704564e15aaec9eb735589ee15d938b5d1464c96b62b52d0de840d6c94cf5b569570cebb8790a7c5cebaaca422c4a2d64d08a9c3c847a56683171622e6cf3b9193dc2c58293339214b490a5ba12a27b8569dd27311921738946856d1c936a8792235558c544b9620eab111b8708e7b9a4be096e2565569a4eecf1e91500db7328f5b7b8ab3cf7a089f242163878a97c28ac1908cfc54d2879dc43f421451b62b9f22b0f34921c399eb6db)
(br 161
(k 8 12 0xf725228cc449b043dcb6419273f13f5d52a30c9358c5c55e6a434b13dd3e65c24c974a9ee2c4f74fe0e7f5b03ba4e2e1dc49919548595275d8bac41a4ee15d5962e7749a56ea7b9354551945c9f9154fe6a8bac48b8a945eea594455867786a8cf7c1decba8779f8d5034b0ceea3067a864f598682bd4733058d26eb0f07751962a18b9ef6b0b9d3666949299683baaf330abd947b2d8e89ae0d3f8c8675243694699cb62a1064b98324d752fcfc5461a1dca1b996ba4cce2edb)
(br 153
(br 39
(k 7 11 0x771623f16290a7c1dc7958a4c4eb6c2c52611754a05b636edb9f97c9092d445b636ebe949458b892ca450c5e7e0a14091adb1529fa69b403bb26d71751852526286d71758925131b8a86425243cac456e22b96dc54284b88afad9de42485aa14257c84f74f93f39425b5f929432114317588339e496847508ee4552d34ab6b905fd97b591cf7888678baa5b67b)
(k 8 13 0x3debf0d4fc2590d33a7c4b8be214cedb23a86c5c0fe1a095564f6c99f861d662e1527b14211a9735a3c222b9324f64091a776da743d92161b4612e3b9ecd59f84ae2c289ab6b8b850ad45aa54f74fa0c868e517b5187bded870d3b8e54353e2c48681d886b14f9dcf79f8579dc446ea5d6d6a356421f15aea3ab18b8470a92526d238d68f075b8a527b8a94fc86b04a4abb158b97c08b9ed729d11d56a44bfa1ea3989498a8994a4948ac3d95a2fa6d5890d827703d8949ec7a3caa6628a8b8cb4a8c45496099db669))
(k 7 11 0x29a3bc3c5654586c844688c93487ac4ee43ca6c645153556a1b2150dcc305458788d092589dc395455acc6c955a61d4586a8643651ee27c949de1e5741736586ca6435727e3deae2c4a9a293f454da4fd221529f33e8adee1f11))))))
(br 92
(br 114
(k 0 0 0x0)
(br 106
(k 8 13 0x3043b95e9dc24248eabd8c9a983bb3d5e2bb319d8cf1433f22a50d4c476ae2cacfa59314567677408cf13167d4c33d1aa12be33d3233cdb3b45c8460d4649eb21443dcfe661831127e755369605f9383a87e7f02adee42cf3bd5c3b9150eb213f8204f32167a84b8abf11a9c341aef65884e4779ea42a127b11a9890a0495998b115d58a7b1514224b5357663219d81b59e4e69a889ac40a842d6cf3b88c5784e69acf25d021774b9fc199835ad7725b3cee3d1422667b578c14fe230d2ca9d93988a2e97171332391e214ada67113383d857d553136c8427e6d98c55624cc4ce2e48ce457a7f21023a14af1de862663cabe1a4942f13bb2c842bcda1b4cf470ce88ccd1f153a915122033abf0e6d8a83687b33abcab8ce7790d6cb9a22578214798aabc8e1447b01b3a8f7812731133cccd6db)
(k 8 11 0x35a1a77469329510d1e6964a8a104ac76a72d90b0c54aac1ec21e855599cd605e776780a26b3ba34994a84a4d27b1250bcd2469dd3a067429a4434ee19e7735a355adb1165a93b16b2d4a91d222a9a862bab11433d48677158b87b1463c8cf1ad0a1d4af27a774ec549093110acf9693b11f7b2423bd9410e6687a42478aab5b60349d65a770773a902af121243152a921454f28d146494574f675454ee4b5156da743a8f6b50ea5aa12908c4ccc3a99f5396a561ac9)))
(br 86
(br 96
(k 8 13 0xdb48427e962ca8525b356dc348b8c321f656dc943b83999c909b64fd29a59dd261dc19c479dca2db096914856daac14479248db92a7cd31d0858e83c899a14ce3bb6c1dcba7f4f886d2c3f83f33e1a1e53e19e6b54c84077ad9ae420b59de1b450f23e91f25454922148f87b6cd2c912a45c1868b1867735c369622c33a7c6192927d264359e7790887a66670249ccee0d28f33a4c2f92e05e273023c91e333bb3c48925ad81e69a512ae666b6da344a46db3c84a3b173b819f2d2e9dc2565a930ee22e773491e6223a1de6624e6a95077498775e6664b44ac7515a1b6cd636c1f865475151498a9e5b65d48b8b9dcfab1)
(br 100
(br 75
(k 7 10 0x13b0bdd2c970d090d1c7e8b2760d3319093f1de1a95023a95249dd9e282a9c9419c34eaa91520d77b56e7e0d32551486cb423d0db4c54920d2cf5194921b2d0854a875549acbf87e4b515249de660eaa9086d7cd53b9e40d325c583add5258698642db)
(k 8 12 0x929ac4091e9d16250d5b358ab4849dc5cfe11c11e866b05f5b9f97c90823ccf3b6d822e772115edb179311b74308f2389891edb338be8e22e6dd0cd604f4791c4a93e67142b9a5aa49de662cb8332e7f24221f3b6dd6cbe11e0ff3b98c8443e92578ef0d09a3c8999ac3cc34ee2664d4fc9d9e48edb21c5452d3bc8a1a0a92fd4ca4a77171388aaa7211213c94542a549e82fd4e42a922a2a4a1a168a2bc50d4c1a51f3b908285024297e1edb2389690d36e2b691093990a54d14869fc9d9490f242b6c670f2ea199421d4a1ce8a2d2c92cec8aa4b539881cef62548d1d4675386c84eecf))
(k 7 13 0x3b9ca0fe994f840abc935d84c9dc930ee0b53b9b52650cc4265264844597d43156182c6f64fc2864279a5a1a770a9a76470fe4893b3c9de4254c90cec0ee6b578ea9d9434b8ba0421b213c8409dc526720926b909a522953959ed5)))
(k 7 12 0x671dcab2ab211332f8551accf3bb6c17d8656cc32341dc5f116da74b51455d5629e81551267abcbb08b1de426db041f445d2da2d2cd65186b0afa28879dd83336da761ac939436cbe2052e3b835a1411d176da7452e2e8694b435213bb3d5e08b3ccf49d58849c34e502e8fb3d434f69f5a8434f34b08b46824ccf3bd7e1b2127e4442fc5e6621a46a666b90b6d82d5))))
(br 98
(br 134
(k 8 13 0x1712bf152af5b2e34b19e285718a92119f0f5cc67abeb753090d7eb627ee3030b233c753c95f2b2cf548acc84a18ca1222421295a9835c4697175d81e54b21242c30ce3b9ec283335085a4f721928fc448471de7e05519eb72113390e552e7512d99a2b176485e6a72114b6087590cce3a36d2d052a8c7964c540811d55a79508c89e44ba62916495b33c20cf2679d5732112240e2a2e44bc93a9dcc4fd5c244b990c0eb70917252423c509e4f6b948889212a54f88524d76c1b8b54e5)
(k 8 14 0x1711d4cf02854a9fadcec15b719484912a7f8a8484cea512a4fd5427cfa4855b71adc0c4ed9245c326e2db988b90773cb26424ecaa992554db0311264a7c4e982db06bb88a39447545ea69d9690dbb892f3f9982e93ac91219e93b7151eb6a98895b12a67d4c1629fadcec3172da398d446b613f8729e30f8d4fd6e772117114ab18a84854ac9243550ae9e49f588a9d764371adc0e12d53949ea5a19f454b467cf6760ee27a779db3e2e8197111d9f867cd41d706db1451ec5e5b4b098c5cdb96cec4b5924b53da3c0c4b4d099e4b6623d5068e2426366aadadc2416290ced3e53433d6c6489356d5a30f5ba3cedb629eaddc54d16911f8d0f371569933b1675847a536b74781c55ab19))
(k 8 15 0x22aad0811d4a5c5d7606b1b696a967850ed24b6d63cd1c61a76bb023f1aad908af1de96cf8486343ba3cf245ab435a8e07533d1e760a39b4eaaf1626488f19e8f3badb6c2bc3d9b68f60c3699e8e1213f86dd9cce36d1f474c8c92cea1d1e77038ab5424943519435cd2d40cfe22a812423c86677679ca16a678cf8ca845d88104fd2b213b9d59ea90692947e8b85523c48606793ab25aa294cf0953f8750ff5351c54e51413a92122e4492112181943413ae35924b5030d23b9170aa4b409fc40811cf28150a5a14290e5490d0606759c9ee1179982f8fe470da67a99d48b8b645d0a2971788b0d764e4951579e9310ff394a8a125c3d881125579b5061d576470509fca93a827ad6435683ace51d07946ab45e079c58fc7b419de43532629e8c592e2d7af23d4c4bcfe433367b55730d)))))
(br 65
(br 104
(br 109
(k 8 14 0xad8430ea373dad40f64f95d8a1454e95d7a9709e8eb45474be349292757a05f9fb141a57362c9494a2b315aa4c9fa9a4867a8aa624fd31a587b0b5508b54997c315526706297a5f5093a57adaec5295721864c0c15cea3154aad075228d245452b149d2baf410a9d10a12e5750b155a22329034ab2773d94a755aa7eb615fa0a6b1510352892a96b631b038aca45285f1032ba3a5a65ea59484e90aa58aaf49c94b14a56cef570ef0394844a94506c7733462b6ee2b8ef038aad42c6a127d6a17c911032f82fa05231916a8a9a55a22481a3a29703b1ca54ac549815c912faf458c98d2cbe930da3da741ec2d4f63707bad95cbea15dc3409f1b45f9fa4c1d4ae49a5d8a0a34904853f573b83168a1a62ac942a5c436528e9530468dcbe4bcfc4ca931562a4d5a5c86d047548934e9ec0ae935697c127155699d7701)
(br 93
(k 8 11 0x4e87bcc4a25349f9d4bf5304cc44af8b834c44928958aa14afa990d2248ecc6966315e164579f817caf27d9d3fa584a8dc5705f2395b2bcfc348854a98ea67b08ecc6960ad2f91c5799ea609eaf0be4bc9e4a8dc368be674981e6a73127e2b421b31ac9e4508a18487930697a849ea5e9d86976a65f2baf460d593c92add88aa1a7b8b87b2d6597064723a86a225f9f82f4f31127e28484ab4ba4bc7b27b1d3cc369610dadcfd31454568ad8085ea8484ab61a5d1224c82fc351750886a856a1430d569e48a87d80a56a6b7)
(br 165
(k 8 15 0x3dc5e9ee630a15687f25d7a9f2dc5e9265b823a2b45955ab72fc365280a4cf79f825f29536ba27d030d448cd19a62c440c5a4ab44a59aaf4fc0431462a4ca68c522f65bbcccf20569a434c46529f1294984fdde66bd669ef0d4b83cc44948bd53462c751199c34f79892c88862897112679491799abc948cd5a85d3358a93868629eea913ab910113b294ce1a253210ce5d1e58aaf6484453a111868938cb3552c5075252164ea4966894b3466c842530d66cccee07590b142b6c58082677788ca61acd1babc98856d9ac506e93868372535b809eeb54f9333345361a12ecd94a4d6e7b)
(br 173
(k 8 13 0x122c52942861a285113f91580adc6255716ea12f43617b150bd2de1b652028689f33b58b52bc21aa1af62a510334ae695e83757a245e99a2dc86acb438a9eea5a9a7c2675340e1a11597a948aa66cd14a388dc8aadd3e2bc98c442956a07ea5102895e8949b56f0daa881c3486ccc262a55a8b51e4671315295d7a17b0d5bc567222ab780a4cb2aae595570d82028586d96d6242570a156816e2a575ea7c214594ae751fe1a43d1180adea68b15e5b866c4480a530d0ae242775793cf79f8abc04a6a530d03167b97b88cbb3652279ef114f82962a90c340a6a4d4a64c561aaf0c564a1a80dcc4c52186d944944cd925b94499b88cd272aac85673debea6c46a619a570be2b8cd33b14972422526766abc4a9ee13994c855ec90cd19a9386824ecf0d8aade067b)
(k 6 10 0x19a7ba06455013dc669ee4bc1d0c0feb78a85c7063fade027bd4c4be8e1296684fb14b242c344f90d5bc0431488ad53e4f999152930110d8a8b780d4d176b)))))
(br 128
(br 98
(br 165
(br 140
(k 6 10 0x4d41b5b74d26a8b9351450aea3a8eeedb9695790a5c1dc9ad9e424862e06d96ab5b6cf2ee8885dee75d4866a28c6d9eca796b773069f968cd28cb51bf2bda63b3f)
(k 8 13 0xb58bedb27ccf04790a3b3f29227f1d9689f579172e30d52486cb6ea435654b69a48433cae54d2f1dab8968869a44fa5eaf290ce25eaf1da791725b211694b99f1d29a6782a53ecd13ea33d8a9358618a2e1d2ea96dc46c221aaf12ea90af409520a99983aaa59a374f9ec4844bc744b93e7bc4552db17131a9a4caeee6650b52bd9e174cd3df0a27e9e13251ae5b630294c351721b4d155c9d5ca699f6b2b6186b52f8b55cd845a834a7d179992713321ad91767dcc4a61a55d6b908cf8ed3cf6770da0c7316190d25213f0d484a22fcc43353e9728a72a2ecf258679d472861cc61a15ecf90d9c3199f3f19f1735917069b48a35147196c742a449b13296694519f5750c85b6ad))
(k 8 14 0x19f3f0cf51c5c57a7f33057328c3242cf3b80cd34aa5469f19c0b30d6193e2790d27d4677999ec4a91707b23cfe4224218d2a673dc650793dd86ada9aec9f8b5a7ccbb0cee4fe324648ccfcd61ee0dac33b9213dc909dcf69f0973dc4f9dcf73f9991106695d424f9dc3de22435153343344f55543213b9ec56aeea75b14265e5a7b89903de5b11475522647b710cf2b9a4ca0c195d46b93b9151932111a13550c85154c8f487833caf3f8e864cb487d262a695691d454476e2a2dcc0aea35c9dc25c5cc573e27e7f1922a4b53fb888bcfc36947153484be7d150ba4fcfe3222b9755c2b8be25c4997f765d4b28ba4f95f2f3f12e5262a45e639fa2ab68612988aa47705356949dcd6527f1154c642f99e486ee2350a43d191759ac849aa1e8a854cd64293b983699f0f2ee5d66a33ca94a52721b2894c3d21abab6b6db))
(br 92
(br 106
(k 8 15 0x19f213075b36c25ccf90d2c8b83a875a1a8e2a424a6c66ae8507b90919a1845c549ac853d0fe2155b679dea609eb3ed72122e90c669611622c7e2f0db279161eccf4a8970e8a73d4646d88b05990d4cdbad85ace51919e4bad721a59df021dc9e95319f4b3bc8519ab9150953d9b6790b7296973d9b73fb9a844fc5dc5e661839fc3456d9f2129a5cd9e1187a1ee1b17a5abca594b22e7a334a899b3314b8bce61a28db711)
(k 8 12 0xaaaca8ed2c45aa70d067c36a643443546254d7330ae548cf45d4ed61170d10d59cf610da0cccd73fadadc15c2ba0546db394968774a845ab677286a615f1d1655696b2da588ac462e2841b467c85435b1424f4ad9dcb2286128b142bb2b6164278579d4b35b3d8af285773315e568ad45d0c4fecaaa890a5b652235545911534f62caada187b12abb93d2e1a15a5722a90b0c1b54f4eaeca392d0d211383a5b349d2ba8db6c9))
(br 86
(br 100
(k 8 11 0x4649fa66a924f2145c4ff064cc5ae665353fc1ea6870d09510c8521acf9f854abc2152a54adca4c5e664feb6434868cf6723a50e1a90cfc3555ea4c5e966b0ae8490d45c8f356960574fcfd174282fa867f52cabd6cee8b066c65424943594567c750a1453688f519a40d34351d262a52c67957869dc92aee5deb651696a19083a99e95097454ea0ae9728d9e6914555c1aa1aa327c8619e691d49f42d0c4b88ca5cae29b19a38b2a8c8ea429767d2e5adb)
(k 8 13 0x9095b86d94436ea24224e1b5bb2aa4395863953e3582161aa5da490cfcb2849c3e4b5b6d9a44850d2a4ad9d6ca5a9ca8194827f6ba1a2c534974f99f4b0679a5261a55214349a973f45502db8eb341accda58c36d84d6fa33c934b242ab88ac8757535d89f5ac5b93161a2c4b92161b6c2b845b0e961eec36dd24ee081908d74b02f93267a06422652abb12219d765347566b6d2629634a54ad97621a908bb4fe2e6d047908778bb3e96815784499f0d46467c84242cd6dddc6dcd44e4c32d62e102cf90d2d42d5))
(k 8 13 0x121a5890d6c8b86b90d2d86485331ac1e61a1e4959f8244793b8793dd4e435b5b9714cc1e61a1e4f75b19e21b2119f173dd2d6ad52228c87e94852d2667a040f70d67b556a27f332423593f3dd6c33cee9f8894fd2d5ecd0bb4a88a94c494aa890abb92426dddcaa8a9a2d2c52e9e9ec2436cb25542beee36d8745a5a74548bb84a9652ca6c267a177732983aaa4ee9586835915486b6b714635abdaa14b9094b86abc09535d347e94aa59ac9))))
(br 98
(br 134
(k 8 14 0x15e0a5b8c860635d6c8e9031fd83949290af3ddc6b74b14a1953da9aec2e24acf66645c51cccd64849527c2a5264fc3c8490933ec620679256e25c449c0ece7b09eabc286325c64293819aeb64f52115e2547b112568ad5798c8e32457ae43c8634aaa4cf535d831abc18d2627a6357a942242452f034983689144ddc0eaa23aa5cc66b1339889f44884b567f048c0cd63ca4c3f921b8ccd2e4b2422ec632b675b8a9a8b9ee961316490b2d0a364c54142932eea6091bfd469657cbd43c5c8bb911a5a5d4371adc85b6d51414752908e32854a7ccf3bc466630cd62941132950a7c4a44fc254b0f13f619ac528a14f92913f03b19eeb629454888aa53e529d412e3da853e07b3bb0c498969fb193f8eca6962524a54a8c867ad622a1146b96db34e5)
(k 7 11 0x44ae440e42c90a92245da984ecf44f6066bad8a945454d6c5c9dc0bf6954a25b71115214a2bb257a2e29a9522ed7a1dc8988d4c4984f9dc893dc0eb709394514bd549510d627d464fdb72da586b27e5a55b35d2c5953d56d52db818265b7430b93d8b96dc0e2a26b5b0d63546adc44f552993dc0c28e51e42999aa3a33d3115d5b545aa0ba4f95d310575eb3d5b64d2e1319))
(br 134
(br 92
(k 8 13 0x56c459fc45b3c94973a995ebb3941dc4ecfc28477b59b71509656cf6af07b0febe94a5d921124ba7428ed6ad9b7155e8852b755085adc94a9894cb4bdb5897adc556e12e4b54c2847f45a660eec904f64a2ea76b0b189f3f3d93f22e86484279ec5ba9d6c4852d274ad2bb6d9ecd0852dd4a0c66b4b8db5189091ead085ada840aedbc1a66a33a8a32c78315345dac45d6cfe7b8953344bd4c358972544ba2ea64f6676b116998a79162dc86a75b6784aa7b531531107518d524454a850474a86d266cf318373dabd76d5)
(k 7 13 0x19e454cfbba9605f5eaed528c819f535eaecf71165dc5612d50d66d9aa4a4cf1b64a4cf16ddc24d2794d2e4248427c89b488c9034671b814867e1273f0c0a434b9fb0cd645ca552296819ac14aa194a2e12cd15e2bcc21d6420eadb21881a2c3bb6eee1b76915e56e0715034d05b6cf0cfb59032078d6d90cb5903455161634bb3db77706ce42295428994d2d9a20640cfe8b33e12c9))
(k 5 8 0x81c545ea0667b342bc4c55311a5836aae8b95184d2d9e2b6b59b7432b66dc0e2ad5)))))
(br 71
(br 110
(br 85
(k 8 14 0x1114e51522b6722b3530240468c466616b1119f1da5cfc1fd870313f4cd7a1b4888b9a0e2e062e480b05030891a5825caa41093aa2652bda59ac19d262844b63a103411031d49ad602126b54659e950d69999e21a2f6234b0bd31dec18c6bb18bd2fcfd2e13386c741ad02c30b98aa024f0a98e9014cc9f4b152808bd8ad9c5a92a24d7a19e7d1ad533f0ea9f1ba8c2223b14343688a0ab6060c14fcd50d0c113319a0a230313388a0626533103a3ad55ed13a88c85f088ca4221a93da275060d060613c40c9e7f68ab43462a287472b606674991d4648c93f3f29f0d0d2578b58891113f5aabcea51515444fe16d3f11da1a664f19d26d18089f91d5caa48ea030d67b34f7)
(br 69
(k 7 13 0x518da9f03387519e8e1a4912bb353ec11463dd4a4741d59b0d67ae42126d2b8a54f84fcf401aaa343154ea575ca8e2a7b854cc5111d4e506b9c893a24549de120ef4b88835aa450caea38ca459ebd0ae1469d08aa8602959a851c6451a24112a1446b62312d519de1a2b4790a3ba9119ec543a835d5cab95c7748b3d7a013e0cd62b4fe334368ad2e4ff3dadc5606c3)
(br 61
(br 165
(k 7 10 0x3952909adc65a18535b0c0f2696096a9f94c342677386827e5ac58189f68c44434d11aaa9b389115d48b16063146289d2064da383749ad53f1915e2bca93b82556a33d527710d3456a0763719a7754a4ca3a66afbd8d11ca548ee688ec67dcea60f73b83749ad44ccf74887719a9354b153f1d)
(k 8 13 0x2128aa8582207194756b7510994a2a2648eb3c2643b68e2c4761233c9f8adcea60b54fb441ad8667888b3eeb0d9989f1d42d49f4cc5606cd3dc16c8e9a277a9886a7c51ecf53b983bcccd76b066ad53e7281862d53f29d6b34f78688699a7bdec6093d1dca1b2862c34cd3deae9f91880d94869393562a4548ac06ca13f15b9a843361aaf068cf4f2434d166c46a6232c504458a91618b53144458b4d4f9444f4f79285cdc44fb163230cd58a9d48896713ec58c8336827516a9f3562a9981d6c549a213ec58189f049ad53f593c81cd3ec118a67932b54a842552223471024caa582404c50a91ba4d6a9f10954b3d9b3b))
(br 53
(k 8 12 0x10d21acf252455467b9154a5864551967cfcbd8e505257b15ba9ef7b3b8773dcc321a8cb3e7f2321a2b6ea7b854df47bb6e5729236ea386b0cee1ef294444762a5722286b0e7f3305cc0e7a40c9eabd7a30456854b549e95d5ebd4984fd525ec645ecef2367827b5d3bace465119faf40eea14ac341d484a222be32916283ab34264fe36cf62b0361d6c5497223aa910131c348cc0d8a11146706b5b14f7028e578ca458a7b98c475522b4ae28436aa503338992328eaa55e935e813540d94d58c862a4e3aa9172476120eeb9246221d57f51e32bd678b2a7f190c59489c9dca4ded3f8e9394d49ccfe221dc138ad4e4ef674fe32bd057319299f819b14892ce4a67ea32521a58a61602a13bc348c848c4417257d75231962c0d874b)
(k 8 14 0x5aa6a8a9129f22a22b35629cc0759a97a9f2b844af42257a9f2996512a51a7cc7470da4052a2f54618268a7ce627c4fc5501278cd17b5340c3c94605a6966a7cae1a4689159aa7c1094a8f29f39af4ee93051c255242451a442e35384ab57acf0408aa52b153e13ec5404ae09eaf53e8904553f3540f26c5a38c12e6bd404252692a59a1b56a1cd7a2329528c368a934b358a9f0a55ea0228c6905acd4f95c21f734a85ed24b9cd53e50e06674988cc0484af59e3344cd3d5e92a2560240cc127abd878a927abd404ae2324661ec533a4c4359a7b8911aa2bad4244f27baf45e54e8ecf086ca49966869254456764cc6d19c5794b35260ae1e4731ba4d6a1e439a4cf75e88ca54f72329d9150a1b8a030d948b52a532cd62a7eb65b)))))
(br 104
(br 128
(br 85
(k 7 13 0xad8b55d8dc455ab5699a26b211b62ed2b15047a3894d1cea11cfecd9d9a416a409f46db34b6304081ada12ad3689da3582cd27827f1da5a778b1b62eecb5b2f85ed9b4305a03556b04d20228cdb75b2fd94ce930c2264815d84fe3b810fa4fe3b655a88ea041b502930f64752a4fd6a7566abc608b951c8aa3a47502795a88d22b47204349fc56cce9315bb392e22ab5409d59b11)
(k 8 13 0x792ec0d2954598c3484eae4ee0fab516a4e9e55e7b0d22155a3342f95d34b1436a2a17c1cc7a338ea6d6691d11d289d44ce3a90a3582ad49816932a911a428ad9cd269d2762350a0be2b8ec2f91539929338949a4af5b49ab57613240aec24a3acce2a1d63a9d27e4b81d4a631b262aad112498670f24e9ecea44529266a1c7502cd57b6c29a3b077949335b6294b4ec9d94c13b111bd6d7614b1ba4c94c4488894b352606e5d0eacd3bd6d6a1cabb44814692db19a0c26964cec3d8c51f4cd9dad44454d289114c96707d6285a4cd6e76bb8a88ead446a540b68d9dc841b87556b6c9118a08acecea2535b3989da3526db569a416832ca47556b35829f))
(br 134
(br 109
(br 93
(k 7 10 0x1152e3bb0752f62b7334617ac190d2c2f842d8c56867182575ee8c765ed830ca5754dd1ddc60f47572982ad831123a4291dbbd36e733129c29655ceb21ed5e15a81235262349d8884e4e7532357a23488a9a512ca88ca48a8a12bcf67507d274af8a83eab49d60af4ae2ac40926454a991ac15eab45eabccf5b)
(k 8 11 0x4eca4b9a0614c5ba1c544fb14314b6299290a71557e0c5e965a590a29455af454c90d955e54d655e9d62a0ea5ec542ba823d93f294e818252a84674f9cd8b5b050d4b394a55e5e8af15e55af46684570a2ae87655eca5120a2abee66307d0eb435794d3a294145427b0a5c28b69f62ccc5e88c9f4369a4456a6b98bdad9cd5a15ebd0c15295f1d0a560a7c90832d95738a840ce4abca666ad2b8bb8814c6b6bd272752522bc304b2a599c7429a94a95829f09d629292959a273331028cc549aca582ad1b80b5358aab45694a2962a0a09a6caad29652c10bba255e52915252c156af4305030a0d6cbf192e66956b14ce93))
(k 8 14 0x573dc17d421d55ebb0f7548a90e62ea9d314bea15d862c8479579ec19d2615cf7458f733490a66a589099a570cd94d8eb6af06e933da942451219d260a52249dad95d160ad3ec84564f215a7d90d4c54eb6304b5908f2935daf43de861dcf63dc4e9ef7516a3169a126cd2d41231db36e2c594866a4cc55e96c5a80ed9b7162894b34ee7b9eeb61522b7292d4ee037adb14f75082d4c2cd08eca5525a8dd267ba58a12f48a982307760f2271ef71306e617b752427bb16b62b721919cc5a8574984566251242895e9f5769f29627856d6e7e2b72118cce0ab1114a296425d03fab6420fead0be756690356cce93948bd1925e9e4312c950424d5aaad9450593739997b81c845ea062f5033f834ab4a1a066749b362a2f44ccb393f4b339e423a3bd1ab62ca0bddc94a22599986515a75222b5a5c8576ab))
(br 136
(k 8 13 0x3349d17a6daec2b67b6683699a60a841263dd6ee64baa5b6c52762677b33899aac0cd1d9ec90aae677b22a13b152a9334bb6f463356927b3f15652c545d894a66c14f8cd5591510f8ac8455b354a5530a2f62a486762ec66a42ab99d1f160938acec66890d4d76174cd9d8bd2a4b2a2a9d86999aedb6c52b22a7159e88acf44567640d335590c499152ed562dc691536c8a93d3c9ee455b6bb428bb2ae138bb981ba24c90bd49866a947b62a7c5a97abb0a93486da4cbe2a49319a4298d9aa7c537314a1449e8b59a9d53e454bb5595430f214f82ed7b21a9d1c2b2db3a9ca18adb64a5eb7252d216b338e899c7696172264fa0a22baed27150ae99a52126648adabd77534762abd0735d802e734eaee2a285820bbad84c99345999f552c56d9ef31)
(k 8 14 0x95485760955283cc857b35629ca4d41fe6b753de2a13e8eaf41d53e2559219a9ea7d7b152768e813f3dc4ced9202d9b497579154fe245dab57ac58c840f12ab0f74f97611b0355e2c499ee19aaba182ad278981866c56a77b09497b03c485eb144e57b03a9d6c9ea522f4ad02ba257a1ed8b47316bb147a198b1764119a2d99339b148a893629dc5c4b65d95eb7bf4f80348aea566ca55a9315a1ed920f7470b62a4f75b4fb142f4be13d4fb14f6bbc492117abb1773d19a5a57a1fd9315a9cee4b09))))
(br 128
(br 98
(br 140
(k 7 11 0xa2cecb2a3b4b23a19f1da583169356cf74b4fcfc0be6ba593e2cf5b0176cf7535ab74b2ae24cc3a596716e77434acd496835ab7579a9671ab8b13f5b9dc8420496a17165352129a9093f535472da58a327c51cec5691d06c9fa4cfca29460eaa315a5186eca28d3f2da19450d5608cf90d94242ad3992143d273b0c187c46b6db)
(br 86
(k 8 15 0x93408570c139d6d3f2110215390a0586bb03715d262ee4f12dbb9828a9a418321454679323d0e70dd5d4c8e850dfe434b149b192dafaae0d3750ea399dc454d24c8ae9308ea42cf3b91d2bd5ea622a939deec4b6ee4750a21676a5e2c7655ca6a62770cfab8ef1d45494a5a024944aec18e8692662a93a19572ca486ae4549a8ef219d9cc94925878992a6428aa4eb6db05dcef0d61824f4630f770d01dd8667eee1b6ba18e50cf2bc740eea295d5b40c842bd7b319aa0ef3161c36964b496c7451693150ee29b2d0b6ee4748ad252db089742ccc5de422530f26a49c86ca4a494c3d21abd6db66b)
(br 167
(k 7 11 0x6752c3985de624f18e6648467c7696db0a5c84335531d6d84faecdb17852db72d1b73b2084ca133b27e475b628c8eaa43d91d548be929d9a46d85b178ce9305e2c5d896ae48eaa4a6877bb90aa16d97d23a60d6b909dc948775263b7b11d67cfe966b0db86a2a24c6692986a864230636f4e932421352dc853e6dcec822427b1ac60b6c87886a86436514b172db868db928948d643572426dcecef5b)
(br 176
(k 7 12 0x14b18d54946db1b7430e5668932be42454a96dd6c3dd522a4466b2224ee6a19f4b2a6572bcb591da5cb49689ad4eb73b909ca4b41d888d3487a775dada7c50d72a31823253590a3aa96d9042e5461215a84ab25534b36c66a423351d999b625a8eaa44851d40ad696152cf9deec7643c5b22adba18a9c846793e5b04f908e5b18cd1ee66aa53e7b36eb6296a32bc121b2a3b4b67aa4d677)
(k 8 12 0x52c21473c68a92a946db24248576152cd06b213d85b4ed7752db62ec16c4451d54a8ea6a5b6c478b054c459a13f3b908909cc5a652bb242a96dd6c509524fc50952db9991d153210af64c36966b0a34cdb62bc8ecc69615336f7f2d9d88ea434b14628cb911b6f4648449972db0a93053e5b1155c8431053e7bad9212e4618b96dccc19aa98e881176425ecd515ec386d2cd606a266a69f2a61529f10eb67b0a350d5b5c89928cb92428a94356d722dbb8b942b6f2e77)))))
(br 92
(br 114
(k 0 0 0x0)
(br 106
(k 8 13 0x142c115baba770908b1838ea726ba58cd0cd3d89945cf54252d5e5fc8af4c3da7a40834c953d45e2ca98a1265175b9dc8445a7a298a5dd417a875f3b8751eca598d5e07b458a6017d7eb75352ceea1296afb2815e63a59ac99d6c67aa743ab84e546894f6230d2221213da4486b0542265764cc619022051268c9d94c8ad0cea575189dab44d677191398a94414e7e4fe422b67518ca6c343a8484a675ad834b0f5b9dd962a6d1760da5399ab656cada334d5c4ae22a1845f5b3b9ed5edb)
(br 100
(k 8 13 0x56d5eb509dab6cb1522c476969daa64b4d22966b3b9429525a08ca54da33d0b2d5698d4b455a144448544a742beee4b4a0cec0d3a9624aec64db6542ab62a1b408f5b348ae89044d94ea6b0ea7b0d21a42995ceaa314d3686b1d62aab06d214a64854211d56cf66b6c508a64481ad2a691b6274d67514b3594bad9ecee284952d41b72d3b8db57ab472156cd15a2b65b15146b5109508db50d5396a571214ca5875ad9ec4e9ac4eb6d1b0d)
(k 8 12 0x2366a55c34869e4868a12a6779a8a989950cd5869525a4b6a654e764b53b559571a31a696a9cb587210ee55896c552a08e7b224ab912c34e8c325b1d1864b4679dc859a8998ef2d19f578e9d44d4d219cee43d0a8d56b6c52cf612da5c76425ac8b54e1a0d31916a8ec849e86aeca8556c35561126b0ae95ca68d15b468adc965211d1786e79234ea7b112a308d9286b569112348150b3c4085b67836a3481359110daaf3a88e9a48102da14d250502cf099a15198e9d48e08dad9d444436abeb66b33aadb6cd))))
(br 86
(br 100
(k 8 13 0x21e8e86b1655d696215171d9faa44fd7bb5827f572d558ad9dea66ac3ba2c2a63a8c91d25a1a6ca9512ed5c49ae961cc77069b289f12a4f9a712ab0d50d23ed963233d613161129fadc97123b9dc8415cee5de66284c187761abeb60eec311da6ecc29b838ea537ba5916073ab4b4d5a85570d21a8a88ab3e764843c99b1555c2427367cecee434d5277255085062a895788a84571349448a4a5a69132af35ccc515659089957d6c2255e50c3362b33a48b6ee474cd23a496760ea01969a496a32878d5125adebe427725a8e8adebe42afb092d0a6e253a67c745165b1919e3aa8a185ab21a59251832d13f668b295c6b96c64518cf19e6b9f92d2af4399c742f88d5785f8e9432cac0eac36abca399f3b34c550adb)
(k 8 14 0x8c9333540c856a52c33e97210eead889a5c34242993ba2c1a49998912595498ab6d86297671b73b10222a511024c9b5b6af067c8502935db5455a4e24219f692161b650b2aae1a215b7253944846dc36ca751b6113658686d3949f0e535b3d524850d1b619f6586a1486ad71281948692a41b655cfcda36e2a818e80ae7744a7c48696cf07224d127510245921455b73b6ab3410adb42521968db92819696c3085c4aca335262253eab24a4b66a4b521b2b6e1a19e4b54928b6c92a529f0db49aae3a232db484696420f3572528ccb5b71d0410d2794f92a565290a1b2a5a2b7659dc65b7353a849a541e4d2ab18652d520eec34a9ac358adc3e4a435498a851693152b3219a8691dc33c624f95d0d8eb6d1ac1))
(br 102
(k 8 12 0x4fc3258296a2232632db24e3264224aa3b05b63044f95ec909f24d82db0dcec3d8608773d9170d618204f6b521a21b254986923512c14f832a9ac31020b3253dabc4f92534b05b7290ae0ae69458484caa7a32693588c8ee329a4f60ae8b6186b1dc2550d6a9ec6a8889926554892b25116d9292534354e1a690db192a990a358221a35642815ab3c3d91a1868d28e35846165c5d1e76c9a786186dced9e35d3ca613e594d261a7b29069214186b6359670b1113b9284ee4b8990823121c4cee9e1ee7ac93282ec440a2ceeb72136e8e35b2632ab)
(k 7 11 0x2366a952d44d5b60a2db8883bb0d212542a8ab4d4d2db46c341664219f211ec90982db187618a9349ac1d4b21d6969d1860a65f0cf549a43bb0e9e13ac39ea561ac93943b877296574594d12e756d90d242db0ee1199c88d909edb6c35793d0793dc356a36c4a9b68d1116da7436c349dc35d3ca267c3582d5)))))
(br 98
(br 134
(k 8 16 0x12356d4b153b5a962c6a12beb67b1425797abb13e2f452a7e1e49d2d193152f7234cc2132119d5a242ad19ee21dd03b1a1f5b121b8967242a10c6498ed5a25b11535924ce3b4b35884c8435dac24c3accee24cd19a6d2c14a9fb887533ec75b3d84a8a34d07b1b55e4f9d417d52bd5d86490b2d0afcb59315192295724cd5b1222dbb81eee2a1a5c848c89f288c6c16db544087b528a52a43b9231ddc41a4470ee1ddc6b67b4f852c0c349028523aa1d2d15049a853e03ba4d82ad20691b1a1f5b6d8b93a8a936c58eb614b2107749b05b6ad67b34e5)
(k 8 13 0x2e5b7310395057264c84c69122e4431733508689b98b8d6c54e341dd53359e95b28c5c953210da54b6ec3110bb6267633d5b2eea656cbb1530a5398f69fadcee42147b0a542f495add642eea69d84fd3c171cfd76a6770d6adadc85aa27c27c1ed3f0394d6c2955a50d470a1c48a7cd4d2a9d6d3f3b66c24e5206a283aa1f03358c92f49aced464b4c105daf6b60f6bb5c8d2a96d850af44ed43030a15ea8c4f8bb26b3b5685fcf2a10fe3ca657b2115a28d0a6089da1ead4c8bb192a35cb6e2a19f1d0ad5487b1525b4fa645dd1d35896d1d232824fcee42c914717b5b9a92d17b51306064ed0313230d6c56e6abd2072d90b561319))
(br 134
(br 92
(k 8 12 0x254cf2ea1ac7f51a7b153940ad8aa9689408ea36c969ecb29166d84862adb0d67b579d59225c1ad6b94a2445c542b88928e2adb5e87b0c98c95a6912134acaa09d4f7558a129e8144435af42adb71d1734e899c4556751414081a4f281358812b6358376d9a556ad09d2c8a1a5a690d2a1359162a684a84f61112c9a445a8556c967b344b5924c5415683ba8c7b2863d9234ccd76b56cfe36ca10f62a7216dabc34a320a0d0caf6b459b6a33a9ee1d43aa2c284ea0ef2356daca7a7a284ea2727756d6d9e0810b67b67aa4ad0f615b199b436cda570da7b3aabd76d5)
(k 8 12 0xd59ad5b1567f2f655b3ce52966d8cf3c8cf2c80bab645c56320989229eaf57721548cf1261d4894557abb8486917d5b22cdb64b54112690c1498368161879324ea17d232524a6ca24d75aba475b67850a94c318250a7c9499275458adca4142890a144d6c1655f15949210b32d0c2409dc35946a167b24348a19a5122041e8eeb49a52614c73294214a6810be398693ba4d9ec16d845490cb59ec909f8da14c6b6d9a59e0d26d2041b4819499d26c11ee043c9f6919e5269205260d26d22a94a056703b35cfca08d2db67a8556cd))
(k 7 10 0x1154848197a1dc3aa2d9ecd12d9089daa6220795daa45e8ad90c259e22c45a6b3b15b3587533456c8d160ae67a2e76bd0973f8b0c84af3ac0c24347121578b451a14ea0daaf07516d5e4d5333b5db6e2ad5))))))
(br 110
(br 157
(br 173
(k 8 13 0x9a8912b9ee9f16e0fa433dc21b153e73212456a69a84fc55a211556a1eb181a4c244ae22b0143d6e19b1515e8920619a998aac4454b122481b159a430799e89ab159a60c44a1faf0a13c8898ae7d62573dd3e5b1a2498d15b8d143ea62c4af10f58a4e06254aeb348186d8aac408cdd73eb3c55621639308a5ce2b9f59d9a4326a0b18ae4e06933dd3e7b015a6d689192450f81ac41b62a87af5261012b5a3152baa9c3d6e8b)
(br 185
(k 7 11 0x4f884e7e1ec521e6890f8bc0467d634f99f54622111cfc3eeb1504273f0f62862c6517808b543cc684fcd61f758af4c45e0287880a1e933c88aab454a2f0143f02cf3dc8098a2dd0f10162a7c867b8262992861eb76796c2c62e2228c89927e2b352022c62b17c091568858c5c4a9194f9152028aac62f813477e4551921ea90b72c7bbbfc5d9e7b)
(k 8 13 0x50ab6c7151638bc04f72aa456022c2455a24d54994a84c504ca1385dfd56c6253090b54975e27cf715b39ef9f2524a61245e025a56314262cf428e13758a888a033520317679ef931ee4d5172123caaa8be0c21e8b9aa2f7f67866aaa9f0734f9012b55e4595cf70bd88b87dfe2e45d5e12cbdc5ce54bb3fa65313e2129f2d8b70b69f13e4594cae27d032a22c4c59e894ab65b190d194c242d5a25e858964508ed5b15498910bd45c96ad0589b51756c542553d5ea2f0f679ef8b)))
(br 165
(br 53
(k 8 13 0x66b3c61ccc2927b24d6209248b3d5e2cab10f22937748abd87390a69ab018b8b492d3fc5ce594c24356021d4e594849dab011864069a9cca70a1ef091276ac06e70d2c242496ae67a21b2745d220c58b3b5555c6a45338bcf67230c57c5e03110af6293a186c52a244acab1b18b122e9f9094b6e2bfb3c45e5a9aca55a3542eec586a9e56bb3c5e7ab1088ddd6762c48d962ecf9c93f26ab2845cd562a9049b0d5a2cb3958862b5eb389cebda768c96cf57c5e0319262869652cabd3949eaca7bcd7464d4809015ce670d396f616e57a6497129b29655ad11b487ba03755af1a6d15e405653493d9ca44bb901df93d4a501c1a8e7e1268121291161948619278b9cac4589815950d57c062f1d)
(br 69
(k 8 12 0x80a52c33dcb18962f586cf22240632555318ea4c5b9ee23ab76791d11d5bb3c45d6207d8bac5830126a0eacdaaca5263dc4756ecf27a132b1809d3213a794a4f463b0258446ab3d21329c1adcfe7b94c232b1061955c1c45627f2322071146562939e822f83aa9fcaaa4e5219b1d22e8ca3b3917b09679ef8b2524a61a4052727280ca6222b4a6ce4568f62b499618ad26ab14994480886ce74259d93163771013ea1b83ba8ce335b)
(br 61
(k 8 15 0xb18cd444a8c58ccf434a7216bd3bbca416b398bb3c252b786854d270d273178ecccf72228e91d589ee4445ed774cee31d16e44425e730158c5c5b8cd608552c4d329498396f71d19a474d24ac5d9e4047b93549d5c999011a32933c88ccf663dc94a3b33d3dec22eb13e884ca5420f575629ef63080abd9e4243062e81c442e2c5c0a531949d9f464f428d3e84b143a8bbb353f29139668c58e85aa4cc58891744563333dc72857b362ecfc58ec4351d5b91d31640511bdc5c4a59b0d4f9ee530c38091727a23a436237153603819688eaa44f6131767816a62dc53e45e031122e2e56986c7667730abca61a10d1774fb4652cd1a281ac6224e486e052909d24d3e2729358b46335b)
(br 41
(k 6 9 0x2850d0569f0b245d422c427e52896190156abc2f4b14b894b34b14f88891d58cf44f909d1ca7067f1622c52e28486a756e2222d602cd222b14fcccf7)
(k 8 12 0x678fe793dc5a93d4a6124a4cd869094044e6ef71058dde02949a4406ef458e85adc45856a690aa4f96a2dd9a2f5627f88a4c3147f33cf225335203530b13e92950899444715d58b632124f434ca6222027d2e22bb01bab1633672524a56522333d3ded2613e27cfe791014f91767b0c8ca028e8795e8c31e48ca22cd5a8a9c751958a4c47a30c53f8976789d314b518b3317a4f96e7f2324b96ecf3c909444628c584a22cd18a2449745d9e7923246606b11623153e4466645d9e236185931416b19a88d15b9e44356a23aa962b34948fe889514f5298cac436828522bd11948a3ab53c9112b4a916a2855a9f0feb766894c6499a531d588ec8e8795e868c741fe7a68c4468c656a1a27f4642d5a31d5888d278b)))))
(br 173
(br 69
(k 6 9 0x4e50d13d5ec544667a455629aa1ac31a2848badee2a9322a18156c557a0b180c56ca3345eac6222c458c961f5302663206d39ab50f8aac52619a554a19eab41d44fec6998c93127f398aac58703)
(br 53
(k 6 9 0x88cfce512915ec3669ef0d1199ea6a729354342f62ab13def7230755889cac44e5627b088a458a1398ca4562c3578c515ac309fc64a221f1515a4d4c548a1f194cac52703)
(k 8 12 0x750b13aa442f50d61a3448858a445e5703b1f62a4448d12a759c88aa235380939404ce24a17aa12662b5387adc9281ab163216b156190d444669154fd0ddd9ef6b094b361ac3998b11622229980c9c58c946a9395885892aaf30a80b34ea1fcb127ac313158abc9a9a24d70acd4c909254b13557b15a988ccf484aaa6162a95050e14af8aac4f791a7c17359563718a82853ecd889ca222444dda7e52cd3de1a11558dc5353947bdec4352a589ee9f9193922a88c049c82c4db158092293272af21a49c3c6a99a2c5a219a51a690142466d340a18aac5a3713a89ac5458c45329fa98f719a22b3958abc6191957c8c90f8aa65629319a7b91958858977628df02a68c1232466e2b13a88ab342e2378aac4f74ca7e067b)))
(br 181
(k 8 13 0x284f718d1eea345e2c4a6b24667a8693f27e23284a44ea456fabd2128ac5d5e0c1bdc548a915c1ac494d653d5b815b1555d7b493948ac348a90dc19ef7b23a589ef3f519ac51887dcd9e0c38aaf4cf111424cbc54fe173154259f8b45d4c8aa3a5791d5b9ee54d462234919b0d17fa4c5c86a8ee615f1d0a2dd45757c5cbe93d23a88ac49618cb8922575197d57af428e2a4fe2227288a03832025cdd61ac31155e9753361a40480c767e45447563314a45657558a3b018badcd733)
(br 189
(k 8 13 0x282a4c54f711549845716456e6931738bb3f5a5cc4ab445892acfbad4c358911ad2601aeeb978cac6a20d6938a9ef031015342e682a6c462e595492845782d0bd6e1ea82150b23e82c53f155084da214db9c045c69b1120254e230d173cb94d4444bce488ca716126b7125504d2b109b475a1622cac18e82572f4180a23171314063a65c2ca8e230d0b9e5d8b126b70a9154752a475712e2752229911db2a231758b46ea7bccc8a99e404868d150c54142b180b3eea2ca88c5428e2a67dd71608ca4e2a173154a5466b08cac59e4248cd9456d262b753de468b)
(k 7 11 0x4643fc556293048cf6324246b1fc3fe0c2b42b4f2b1c1da62ac310358856d7467d8efe14309306ea284c122a9cac4b1adcb1b0ca8ac79f3f95133c58a4d225d55d07f272935ed8c2f4d617b1949cfd472324a5e8b727209c967067f88ac67a60c40d635696343d6e2c687af5467f109568b1b4844726b1e34fe212bd51a4e2a115434239cae44759a9ec259f53))))))
(br 104
(br 73
(br 128
(k 8 11 0x124caad2d4668ad2d425cc166b14773b02e84932b358a2542a6e64a6b6cd5a9ec868cda19734ccf65949aa2353242436667bad890ad4848c1a4b343e8cda1c5676b70cd28ac54b862c86b614966d0c56a422d3414459ac58a8336ea9705ac76873f22a21219b6536c56873b258ad13b8ab349f81f4da518aa55160cd3696a7d088b36ea4fe961b497ddb141f6ce0cd8accd4b4ed8b7319a2c888a76b3c54fa1f433b358b5b3dac44563a3e8694561a2448a9a48e9f494c358219a9723ac11320ea4960c848e93315628c50c58bb3428662a5d9b69066b16435b19a25c9d13a669e46e039a198acd2482b4c534da51936c5562db)
(br 134
(k 8 12 0x2d4b71121952ebd0cd0d2a96296a4442073f66ca56e25c3d12f191fd7b8b0bd998b2ca59b430cd1747619ac5609295a85a8b53a8c1077572237794b36b6272b996b2106748952cd5b9ec4555a25c9084ec759b29033d7eb62bc557a8b12288a4a2765262825c9260a441cd2e245829d5e9152444a4ea4a62acd1259ca52204398fabd8ab0452d7147652334918c894b04d2c55695b26694cc44a55b152524a60656e22432a2508be94a3a5e96440d8a2f62a56c9cc44b4dce677722b350b8d6d8a29b5b14db4dce6694d2d6adb)
(k 8 12 0x22ac12923d87519b299db149299a22c2553e56cee2ab717150c4555a0cd8a98b7124b634f8ee7604aab6a68ec5516bd0495e8adc959a062924be73232329594a5426d0e61b4be975686683693192e2c8ad0d5b3b25847552c527213f5b92b34f62528ac749487d252a18aab516b119a5a91d2f4b54e8cd9493f4758a2671d1670f6c5b98bd554c54ba7e4a56c17d7adb22a0f7172f56214d28ad5b69f0b897adb99c766311)))
(br 79
(br 61
(k 7 11 0x10d0591f60209dabca61b5d0589f62b310b1578b512162888a77018aac4fa4340eab14a602af1620b23ee7c90909cfb16033b162494b5628a29d487ca603116690c334db19b5b628b52528bac6620a6adb348e8b58a9f4ad8cda4aaf5517bba866a3b7bdd892c74a6dd467ef66dd06e64544a59b11adb160215b62c84444a28b822377c5d2c54a035b94b3457894b149d1f56adb86cccf7)
(br 109
(k 7 9 0x1155348a88aad48612eb10b5288b521b14e75b0a73300875b39b14a22661444339b1457a26523ac34669821825722a868ab90d8b5b398ada664b912cd57897175a189de0cae132314a273ad85399c556301)
(k 8 12 0x404c5862dce03bf3dc2877380819b9f84ac4043cfac55f1515e64cfb01ad9ee5305899ac51622e31525d8b01218b14244255a60c045a7760c580e7ee6b18629339318a4ce7eb7153f9ee731ee31479317514b8bd448274b14b90d44cccf72988904062ab1a190ca685e98aa6c252e988b1e7c299435ae039319fa1e0e2a7f3de764b28628629b34863348aa86578085ea244258a80b04cfb26c197360d9b153f9ee0febd162163153f9ee510b58087f2558ac117a1e45ea55829112a04d8aa5486202952882eb141e43cac4aebd44abc254aa145020954ccaa7f09915542c508588c05822a62ac244ed5f0117b0d44b36b65b)))
(br 91
(k 7 10 0xea5a8ba66c344a899255124ec8b3fc542d8ae08b4ac54fe284cd88ac450ea65cc026cd436e7333d8a4d0c999eed6132c1133152ae15d11a9a2c8aa22455551291d5530d999eeb6213430b650ca1d4caf8333e1331522b0fa982662a2fb3d6e7701)
(k 8 12 0x3da74254f61ee667baa43143fcec964592aad1153354b2590d99af47b9093dce6459831ee467077505521343306533f9ef3b22c960c580b344459a673dc2b6a4d54bdab6c580cccf6b10336235b588316e680ab415529ec566c05627b99b6c2c4966d881c8481ac4455034eb6c22b0158886a028916b156de0cae162179cc16a36a74536d880ac4b65710db4a422744ec548a99b016d8cd27264c44b183352e4c99c8613b5d17c05627bad8a10db6486ddc63b311213d844d2d7a0f6891153a8c61d5173da75b70d0f623a2b6592649daa98a7b5891d0b3150c0c753a12eb166d548ad0c2048e9d53b0d6dc0666af))))
(br 128
(br 98
(br 109
(br 81
(k 7 12 0x22b633dc48531455275326223b57bf915b1ccc07958dc4996ad26a5834e5c71069ba87aad99812f7158a4d4b0934549758ccc47a322a4572e22a951a44d12e790b14bcec2c499c097f4c6434b499ee377453769512617371514f64f0da3da745dee28b9498a9a667732528ba3254d1953499ddd2e22f3311799dcd979892d133493067bcee2b43)
(k 8 13 0x1554c4556226a96434922484ab4b0e63497348523350993993a28b3115b54e42cf48834a34868eb1d2ca8eca582ad0790692668a91988aa9ccb9a32798a894cb5192341cc6e1a70223a69949443361e90915af9e582b1088d4cd5498f6039b04f264a344ed222428d39a648c83a91ac1244924ca4d5a3251d23a8d0e6ad0f294a660f23b1eee63589d9e52922b63ad8ad9344ee4279d0949324a48a4ccc6f97121ad9e7763523a4765a1b5338a811e8d732e6c156e435358a5c1ccae1a45b999294989d9cc8a9f44ed29668d49d8ea4b533530454926d244a21b4913d95b399a56218219a358c83ab04d21824eb346994a4c4eee61a455c86991924d24329ad9cd5a9f))
(br 157
(k 8 13 0x45d9a2a56293182686325b19e51811b04cfc5451887833dd3e2c4588ae15f7f811158bb3cf77308d2426d26a908d448a43534f84652a61642932424852753162908b1485267ba7cf75b03eab69f4c89f64973079b99f45cd3f2d302ad588c133c8bc649095ac2921616cf5b126204d515e488f2b1d68496b29aac42e95ad5c0dcc9aa2e1624fcd5178cab6504b11314f8ad58eb42b56381b9e8415294a7c8a854e068ab1668e513e84c8445545d6c5d5bbb1a84d5522b41e62ab18ba4c22e9aa4cf756f024d6529f3487f1522c4e6cf28c33f73df955486b69f376318a9c091756f0a45c2b5ab6099367eec26b21c9d6ec22a4cf890e7eb6678c62c4f3ad0b527cae67ab781b9a4ea63b)
(br 165
(br 53
(k 7 10 0x1870d1866d29a999ec30d2a2c4da1aa324d5b9c34f645c8ba428126a9f8318ba42910ea3489091cc69567abc22ead19a8e9174fcd2a96783699e9128c17b99ca4f667aa58626454ca51758a4c2c46624c54962650b157924ea1ecb1508d526abaac4588b29aac92c4eaaf162cd1a87b3553a97)
(k 8 13 0x5352624d2e25c9367aa467c5c4b88b87a9711d54b3cbb8b12b66245c1ec859fbb498ec3c93e19f17b08cf8c8b15849aa2f1949d0ca98a9a7ccf3df2654d9a5fd9398849a7cb289e19ecda991734814a68c613d53aa9219f9f6c2145baac434a4e9f1525a95e6852ecf8c92d55c4997c86a3b311269f99e4089f3dd2f61dd87baa4b12427294d4fd29548d49d26a8695790a4caf0d24353f28932a68cd94a7eb6243814fc476425361a5362f3322e6053f5491757b3c588b52c4588d217c368ce2f16a4361884868a12656a2855226517588df024444d77f17152cf1534d9fa4ee67b))
(k 8 13 0x1924cdc4c08cd13321cba4c4759a908b14bb3c2c499b88b16042c7224764397498cd25d9f7319a988a4e9ca6ddf2e13c4f9a6c21628edc469ee36329288d4c429638519a8ed877615f889b488a85612934f3588ad054d35a45d4dbaa43a713a57854ac5275fb9ccc24f7151917037588588dd9a9f22e45d6a8697d3353ea39997b6dc619623f22a7b95c0ae318babc3496221a69618c311d5f3335dac248ae338b1094c372e8c929253bb998d4243815cd4288d4d3e13543466af1524a61a93186242b149cccd627458a4c3361aaf252437762653a0f788cfd0d34a7c90a665552644429acd88ccc3aa9a934fd4cf75b))))
(br 92
(br 91
(k 7 11 0x3068a983abd0c678b990d88b36667b0cfb988b89ea761a435822f255e1b3f45d9a6b998574b48e80f55ecd21ed58b8ad25b73869ae876b0d59a9153343dd4e420ff534cc30cd6282cd3d85b0d5509eea62f07ba9ae6abc3e1b5b1aa33d730f215f265162fb3d6e421fc59d5e4cb3e2f3b)
(br 87
(k 7 10 0x2664ccf7172d6092690d27ba59219db3c2362a11a5744846a559e0d20a125a74a73313b5b3db6cad8d206999a966b8b8cd0753dd6c4cd43258a69d4f74b8687524a2165a28e2aad07b50946234d2cd01d61a7b226662b66d8aa75b6c92f6146c1c55b65343d92f1700f62e6b4be0c0ae6b908179ec5ae42484919c9ae2ecfa588ba42cf9d835b6c869b65721a123396d9eeb6d5)
(k 8 12 0x72d2c1fe5aab8729a75e2659e6b0db968dbabd0c868796a83261a9505952e1ad5c08e51b763ab8d588d6c1ee6da18868b1b9a23333d8b2aae61aa68b2421930d999eeb60d5c1ac6cf22eb19212c717c18468937d13351319ac868bab3d9a1179c9acadb3daa7b19a4cca660c72b0e8610ac91179cb54d64ba58531170a72167a2c908cd679ee7697034cccf64cc8a95c8b0ae359331acf7171558ab6d6272852e1b3303ac3686484454eb0d3fa2c22e22a4ae361b33b59170ab0da59ac50c8ae0cae1a466dc44487b4ea5666db64822bb7c1aa6286d622a573ddb74312145cf60c66b3f8db1124b9af074b0f7b988b95cdba1cedaaa3)))
(br 86
(br 109
(k 8 13 0x2b6a5c84ad8a32be86bd88b2bc93b1c54e51431e62e286818e8970871508ad0c9a3ca25aa28c4f92667890ce44954269232a1e5d2e3714335921466b61ad9e4d08b8a26b4b9e56224c4986b21b434b8e549513690a1a5a874d121436ca2c64b5b94b34ad9212148122a9922a8d12d36a2a9d57855eb643086c56b67328613529ad842ca4ae145299994d3e50cb988bc56862e70d22b43c195c2970d449491130d8a89524a8aa26633351855e435b17356ce6cf22a486b66b08bd0cd22bc7d1a40ea69b89154768a4b3594514b8684e8dc5de1a49359a4c7334bb24ad8ad8b1679cc13a46cce1a632c6ad858944c09d6662444e11d649a4c66b4b95b1861d5332a88d3494c734f84b4b9ccc21d0e3a45d639721a1a4759a9624c50d8ee044cd0f2c64a1ac1a66aa13aca526c1)
(br 69
(k 8 14 0x9310d668abacb7190e5c908851aa93b2d6c23ab1335263029309366e5ea654c8a9824576e54cda4fe3b651358ca3a94d240b16099b1d9fd5f0621b8354c5b8b7a9986304cd49d9461886ca70757ad8b121a72b0c289126a99ab7b5d0c0fa9312990849d262ecd5882a8c195cbea36492d24c499ee534c1c18d460a633930672982252575244c92d36d35313046a4a46089e726b0909b6caabd6d874b04852697305626495b0b166c546aa256f3b)
(br 53
(k 8 12 0x454348aec921a72b0c2561a163176a844a741a6929566adc33d9a19ecd8babc2b9b73958615c515121f889319a490a2a526f6c36485262ec957845e931522e4a88bd0c64a530d44b356f331298686ed870d5788acd4e51275ec327073fddc36ca21a3066b83ab84959266c84669930d396675b3062c4c36683495c6312144b0d9247563192669ab8310d648752c59a32517c192c22f7543592634b881112c3028b499cc5c48ab6264912bc859ed5044a06422262e2241d4c69786b255e30c8e92986b048e90dc0a7e0cf1d4d36594b35274b)
(k 7 11 0x6a83f58a5ca307d319eeada7c16e691e45b98daa11c7966eb43066a13ed5909cb8126a19aa1909cb2919e1e5920b5948fa252a143776cd49886ccc22e7f36850ace6961acd44a7c5893364a5ca64cc45d929727e3965222ecd15cf7c1a7c2259a4c472a253ec318122e86ca4476e2356333f66a4e86126a11cb312ce9887f3dccfe994c11584c5d9a72d0e764b))))
(br 102
(br 87
(k 7 10 0x7b2e6cb93b12990b6eb657069a584b2527bd587b146b66b0224976d85321b5b3de5e52253212897727cb103dac4d76b089b489fa6d2c0d64b226d22ee4ba6b6e2f330929082062f6b096dba18db0f62e67b27816760d26b06e4b8d29c9ee96cf)
(k 8 11 0x28c35a5c296409ec52e1ad5498205267b4fad49f8194d2cf1b62934b679acf65cc6b2223b129a5b6c33e96d54982d8f6252936d9443dc5d3ec11333d9166d86b45436cae8906b9f8bddc62a598b89dabe8b1211eeb6db14352e7e4ee2a454cf174987b22ce52a63d93da58cf9dc5c33c358f7336488cda57f22f632c890b3c96db4b92515b9087b9fd4cad8db28cec24b5b6d8999ee7f2903b2e7333dc5d3eb12b6286458f717a5894a4d2122f336d91136cafa532113da5c5f7614445ebe5ae926dd0c448b24a5490d711bb9633329a2c4a69e42c70b558b95515b3dad6534b9c96b56c1ae2eb5d2c486be8bb6c52e2e7915b36e4b293490d5cc3dd2cdb56c58ae61eeb6485b7975ac8b9e4459b62c51736c7636e86add56a6c3))
(k 8 13 0x8b1ac1ec6b5b91758a5436d5e4846b5486b0f6b714b3a94b35aa52a1acb71174b5b604b1ecd777a5abd3b0d099242c911a30c7d4ccd52a0949a526db0f69504a8d645b0c9fa588892a556969aa4db68d8689d93e5b1ed6ac13946190d43c46a1b2160860b6c678b1458bbc861a305b63b1b7732be4f95f2c490a54f6459b75ba98c12c461893c344556f1735dac1ef0d22f2e8cd6c8cb6e861828d27445d3a3709fad91710dac45490bb33553427d6a5bcf4fa36d3a7922f559d87513fb997398c449a9b7192ca5956bd4a8a1ac7f33f02116cf9fc5c2aac146857dc61a56c9715ecf9ec8696d5)))))
(br 98
(br 134
(k 8 14 0xba971462352e6b14b5195e6789f2beb67b07b4b899aa456d6d264a49f86994c4451dc401721371949a4d6ad09554c758607554ee226729253713dd6c45d294b81a652dd8ec1d51788dcc5ce2294ccc94929b8d6cf74b4f815b5b94a22a12e4252ad49856ca53ec16db3448d463252354e4208ac8d466bb58b4aa521306c92437112d306336325a90cf4486e22424b4fd469608a919c1d0caea314260a4db615e7506735ab4568ad10ad62b4972bcce0b64256d1be056b4fdc433cf625c81a2aaf35d8c36d270fadb54e5)
(k 8 11 0xbd588c0ac5b73108d64c84305536d87b0a22a5213ac0c4fb6eb62c35b09fc0cf67711126121cb92966a7c57854962d5499acaa903b1929252934f9eeb62c4a9a7c4f85b1eeb6d52a61fd5b81a42c99dc24e51035888ba06b127827e6b153484f6964b2067b16b1a52248d4645c8ba07a14b9ad92182db27b3b04be0d928ed2cb899287d6ca292151535adc24908a6c0eb61a44992e7624c996d903146db6493b36c6da8e1e132db0d49d4fc55ab19))
(br 134
(br 92
(k 8 12 0x28cb1ab60eaa3459fccf16e2bc9fa8cae2dcf60f63ab241ac649a52ebd0ad9d4f61826b1ee66224c12ba358667b94add3a0691ed2e22cc6b6c7b51b2454d464baf43d9162d66b1ed2a4d53ab78a91d2e7330c93dd6c097331ed3a4ab6c3d9161ed2a1ed3ab7192454b21a4d61640ce66c93da5d9ecd3943254616b2128450cae48cd6a33a851a46ad9ac54c59424a9ac614343c1dec84dad468b3f9ee30d2311d43d5250d4cb98548fc4f48c1d59b4345dec3592e43d176b14215f393a95a2435387d6d9ed5)
(k 7 12 0x619fc5ad5b3f9accf394286c3948a13252e181484a149ca4f79f864c544b9863256f3326a2dc5b90349b0e5212e3330d935b1296189d64d2cd61153ab25162044cc4f8b4ae33549ca4d2033eab77a0a529340b0452eb64a4973053a54c349294f8eb8d22e3adde2a25d9ec96db344e521426b63342c830eb61717a8b8ca8417cfe225b62123b15b4485cd6c98a9eed5))
(k 6 11 0x33c256071508925e7a4d45bced9e16f038ab3425e7a23b4b4259e2b42b5173b26a08ba4a43399188b43e76bd09cd6d3225e770306b5785751b6e2ad5)))))))))
(br 77
(br 161
(br 110
(br 139
(br 179
(k 8 15 0x1a31518a61c241ef4519f3958859673476086a8a9529054fb16120d3470d2ad33c1fc9360a7c2f7474e49ad52be1430fb99651cb350d249b048d8b9d95425ed267f13b378e549c0cf239652292819fc879cb7328e728e5bb8e5d79bc5a60b8d68ac62b312726888da73476084a5628b25210d829f1494e4b4ca49cd0562d18a9cb2519e8a9ee394bd89f5aaae57ce6530d13e87887d144a81bd22af54ce59e12a58ce68e2724e5a2b12e25de734b28e8497f93cec49d0a33d4757dae7a5165319)
(br 47
(k 8 12 0x60c145ccf44258a4f4f75ca94549155c894a029309380a670560aac21f1904520a6940c055222a6952d3d5cb3c828b9214a145885212a10ad2124b35d2d023052ac320a5ae2a33e321036556498c16029293919e351ad164044c62a11e02cf3dc9ca027b96e762a73f2f75714a4057b9fd950f4ec6b0875a92945582351594656a609020ce8720552c549852516948204f30f396631522a3684fc7956c550272c0542b1)
(br 191
(k 8 15 0x4548a983410d2ac9ee45582455a33911b4990f67909a3819d83059989f21c4d0c1aca0a0878795a811829f589e62a7b887942b10170432d91d629f043d63ab679266f0a18a91521a1f2e4cc2ca24ebf7558c54f768cc449f0609a9f1630f4983c8deb116249ce59e13b9395d2bb5718b4eeaf83123059cac68f1910a1d50f498b50b555a1c142c35696a79ac887926c308d8cd0f498b4d1c939db060a7b84724e8716921d1c272cf878b4a1c5964f4722acf9d9a4338a9a1c4699e769309f21f2e33b15396e6a158c04497164657d22ed615643aa63612743e2eae19d390b51beaf8b058ad602b2c6d262d7452ad420b59cac47b86749e2c6891d98a131b81858a7c5ac042c53e213574b88aad4874718a1454cc05195aa4c8ab3e773d)
(br 35
(k 8 13 0x202cf9ddac1bc9f80e0c9493350cfc9e89ed95424ce9249e764f4cfa668aad3490875a9633bc182c52ed1099b4c66f747086286665ed8314333266b5b07a13f8852859f8f0fe21319a39ee9f84e5622867a27461c049cac7434710d50cccf7c5846486b120285202a113a28f19589332eb3d49e03a10c34e8c380813f399d9a4a158da7075709dd842c6929dc0706149286d733101286ca2c45ba4e0e7e27a808b1c19ac5090133ccc9cb3f1faf2022ac9f6087f21d7220a15d2948aa0b7558cc61e20b83929a692159b4959aae0c7b925acdec306b5c5563490395627f67d95422aa9ccf4d7dee0797)
(k 8 17 0x101058c07073b0c3c199c81926314930e6a13dd3e13e5085d5f3f12609d5e3448dad77d22c4995622d86a133d7c0938e8d6d10cf05cc56f7591733d8e8c182cc494a0a7bc344995e2bd8b011014a854c6e7a27c4e6f68da4c5c9a280abeca5644e60305a48cc689454169222b318190526667c055e4907f27e62565050b113ec3b982046f27e62b1b59a69227e070f13d578e513e72cc56227aa93957204b43aa43ca0a1263558a7d821755a7368ddcc4f9633f68c946193e4c90e1fc98a7c54d3f01589ee17268c546189fd7c245897516369b98e52a703019ea842f97)))))
(br 123
(k 0 0 0x0)
(br 75
(k 8 13 0xd121aa12bd5322c619010b145cb4a167837ccc54b3d1e2ac86cccbf3f2b70323268a663442c4d667ab71936e16301cd834ac4d61539b9999f1d20a2ae6666d4f67c367e2775b81d5c5091ba99162bc33cb180c6c33cd22acb157c767e1012be7eab1011d55e0eaad50ac5a2115a9cbc20a5cb3e3a33e033f868b1062a942b51d68ac4ff5311d58811e3ab1a9a1c454689fd624b035a7b1d5886d23a5c9fe2aab81e5c1bd5322c46ea645d25522a645ac5a20c155c5452b14082ab662d18a8bfce4cd99b828a8d5dab17321ea37b55cc63a07f68aad3b8cac60747)
(br 67
(br 163
(k 7 12 0x1191a44759eb912503cdfccad9cb71958a02c121e2cf1921e1bb2849c65120da2cf0f338b75b4fb1458901aa94a4b45ee3a8cc6c5747a5296767c3d52304969420ca1acec949a582b121e92b153f3517b2793e5c8a50858a8fe9f5a8b543c16a9f9dc545cd0f3fa842ce4f8aa4d62d12321a2b507555ae62a0878f6622ce33cc5a31527266c0bdec64ef74f98c745a94f1269dd9cf22cf3968c656303)
(k 8 12 0x4b4869f9ac642c6de6784359eb90cf9a9a2b14593b2775b29e7f4fc3c4f84fa03298693919b9aab3018c8b11639b1626b01eaa4d242b3c3052a0ea41ad5a25448316a4b5ec2a6b521861203532de6d52938ecfc8c8ad849cee9f191526082bf39cbe2e7b1d58c0c809a24061a47458c06a61631d4067e2a4c1119bfb153e35ecb858a7eff4921e808bfb153e8524a8782c6ff4954e762e44fb150a43ad8b11633f3589cc74a9963010b180cfc23b0154885285730d67c9c143155898a2121b5358cb1413b689a563152190d12d8cac42152d8ca12c5b89151036889d33d52b922ac10953449fa7e2a2066899c3489dcc4b69f8cac6722b6c502a61b0962a942a70d5cb3c40e62131819e481942d18a868a0759127358cac61f67))
(br 51
(k 8 12 0x99a7caf16235a66458bfac53e2fe5fd3e60d16b168d241ad5645882a3d3f0d093294b1279162c458b153e4143cac4498769522c8ca5a9997364e1e16b012843fb0453e52b18aa7e6a12cab0ab2fe935893c285628b1124cd260f275266935a8a12bc50d3c22a4399dfd629f68849c3cb92124653ec50cd93982957318e853e62d18a90512613e7679082c56629cb4632b181d1c868d126a1a30997a7d264348790f49aa4c3087c666a25e82c3e1a9f628a4a07311a31b15230606125a325096d1cda13e6d5c58a13255aa49ca1e4e53e794a66a12da39b443d527981849956a92d5a3195889d94720b0f98c0c8795e818579ac819fc265425793181d1c961e47349b440feb16890301637b3fcc606d1a3858b4672ab0c52c4588fe49b066a24cb534a4995e2ad42b168a7e2b67)
(br 147
(k 8 11 0x153424478cf2c5164e6ce4fc645898a67c744744765ab1358ad406b611d35a3d9e2cf5b4fcfc578b14e6ce13ec147b4427e529999e4a67213f834cccf8e813f559ae96518af82a3ca99825f80c344048e8d2b1608a9c742facf196788cb3c8cce42be0b011625159f1d11523282c04b12022bd62b5ada7e7e2ce1ae7eab1129f1332d8de2024fc543ec755eb16889c89f4e51329454415563556a61c0410137aa55e5cb3e1a47)
(k 8 13 0x1bc1946958a7c4eae443c09f0f589a441636af37b3c4e8609bd62079579bd9e202589a44cd9eaf4a85ac044f6027f0993c8de3f86960ac53f350407264f03493e2b675582932f414d27f0feb54f820b0f3fa7715181524fea12bd62d1025a771927c3592a1d6ce04f5c9fd19bdaae2a04b4153b9882ce12c25c145a726abbd9fd5b3168c549c95366ca9b37052fa66ea2ab98c7433e5b4f8de20b9b4ecf266c2727fa0aad3b68c656303)))))))
(br 128
(br 104
(br 96
(k 7 11 0x13d1a6982cec379173388ead50e9326a2d63a0938ead6b22145ad650e47446ab52a1713bc9cbf8695c4ef170244b53bc9d276516d2b4c23f98354cee08d9284399a7e7749d5c5764e5fcab9de2f3b82a7c45d8a9d84ea34ab91aad3b89f26492a350a08ea4b33ab9dc8717f0927756c5d26db)
(br 75
(k 7 12 0x4e9ad5e1a4ad42845e4aaf4ec9d86b57d142743baa67f572484ecd2ad3f83aaa54922a8e854810b7735d1492ad34abe66c912a5f44548f3b5689d23a82aee4ce2ead5f48b1ef3b06637892a3a4913a7f13b331fd5cee0db1509636b140ef459f86d8aa755eb1)
(k 8 14 0x2ac558e522c53d0e9308e24a178babc28b6d1d48b8284653b45092b58e9652bc8cab621c93cdd5e4a7758cfcbe84cac5655249227eaf3a8ad21493266af10a49a1c43d5a2d50a5791e8e23b3d15d64c14b2893a9892abd3bae88ee0e92b193857a773d13b15b4964c1482a6aa0a3adb03be755a524758e93b9eac62e23a82ad418ba924a4ab115a3e96a2e4b542d9420a9f43d5a0f2ad27445cef0f58d2403f9a5625aa7e8e2c407958e7eba9f163539394709d588b127d6b7f8bcec24a9fc5c82c9e8a13b1711727ee6754966651c58c5d6aaf2188eae4283055aaac5964e2cb273b83321245d499994964e4e492cb25498b524b655785a60b17117a0c945a60a574adb2c9e76b136c542755e1b695434e55c82be833d28a8ac14e55881c48b0523442b248b81699d2619d1757ac56a89)))
(br 98
(br 139
(br 59
(k 8 13 0x86a8b331ee9984892954d14db4d2ca9999b3790d2d4d51ca5a85aa4c5e4ccf7cdac4be16a7285aa4c5e21f36b10a9198b621a7cdb3f12a3fa8a436124145153293086bb9fd6a0db999ee811412eac52e15ab11eebb879bf8bdd972f410a92d6a3050a9499ee3dee23dc54a4d2a5dc49e5cff732f945414d5212283bb2e23fdceda2d6bab136cc4af886b2f5f2b272d554227c4cc7be74d227cfea109533e7f58a4ee65d56b36c1b5629fa4810ee78316d0837349dfe771524e434b50da86a7f422d62a2c410f2ebba7cfe27c08ea6a4bbbd5cba86b6e660930509e4a55adb0da2e98f8e819c645156846ab45664a234b9977531d24ac526c131ebba1e1826d20a919f8db52c8ca966ddec6d91d18f9dd75639118836a1e52e8aa927603baba8a499f90587b0458943152e866c6d54c14b9c542a60b0f869eecf)
(br 47
(k 7 11 0x4547f3dc3050f588cf548103a913ab46499ea9868cf29a67e3c6787b9e663579d9a416a950d6a9648a5ae4a90a3147a1938a3ab89cf7678a58f79fd953b6da1433cdb54887204549032706d60a3562930a3619ca1d4c3325521867952cf722a2f773b6ac50226b4b28a516daa6cfc55702544e5b9ccdb6a1)
(k 8 13 0x43467cec9326260cacdce2a672628a8bea4cde30499c54be9433133d7c46b06499513dc5b4f933165c1aa29337cfc0db550ff5f12a256beaf162408934a894a4b3f1425792749cc4da27ca11b64153e936084193c499fc2a55e6f67d9418b37b3e4e29a8e86e620de43aa467abe1a2a73111b334fd242f9713321d826786f19c21a1e625d436f535f1b64754d1275de188eb064e2635d536eb734670243c33d3b349266f0b69993324c86872661055c5626d9881b5b79d2562a266db6099c19d42973c8305154390ccf04990e2a4b99e24c5ee66db10e9f60dcc24d8267c66aa293330de3382d52a43438f729221ee6950f7afd14db3110e12b7333aee3544fddcda21c542ee9337849ac499b6ccec10f73591537b3c3386750a5c9b7f)))
(br 123
(k 0 0 0x0)
(br 109
(k 7 11 0x5a65b0906d3386747c54304609694b4ad8fe49b04ee163a154d2f2584d5c548a38e88cb2f45035d3e3b57214a14bcfc25c77ab9294b46092f771354a58250529252c13b846ab52f578684c68e1dc97bbcb420b7721d82171989dd2f578e90d4b421b2d524ef7725aa4d1e2b33)
(br 134
(k 8 11 0x1dc266d52b20667782b3f373f20a0828cd9f9b9f92d5645a93e3586d67c1449d2c30c9fa5830f36b5cb60b333bddc2a4a791ec14f8db9265a44997ea78b0cf5492d4a6eaac92d1529382e6e7e08fa9cfd2e2d296a6305024b2982b053f332e630705ad86493e4316992882c952d67d4c23a4faa60a93cdcfcef572a64b53e4fc678cf408c306982b3cda4fa3c82992146408a3a9e3d9e5f138653073f067daca5e0e7e33ea656c94ccd3e8f0a96795b182d511d41552cfa995b3567e5f4387509290d92454c16aa1c4fcc327e9729054a7cda0b2d6d53695452d988126329a5529f60c14ef27)
(k 8 13 0x968bf3f1454b67e24e328a9dc17e7e54d3f4b82ab5d84c94878b124e7f191839fc74ef572a74722a1295890f82b045a863e764356d8287ab8b126696a2b05182b9a1e8e0cdc1466252b14984cad50516ab1218c1a3ab106d126c192c16ae56c4a5621b49103360ad60a93939dc10eae879fa7ca583651c8ec9eca0de94c1458b053e19e4f9534b84b563092b73320b0f3bd5c6090e54d2f479a94b0b196ca466ec33546c33e971d1620866d4f92d16249cd63207b9b0498f737058ed5c49a325cc2c47b9b067dc737058ea1ca99838e81de0b1d6791b0778ee6d629712d949252bc65ed2c5cb45a45683e96934ea65b9b56e4b65828cf8ec9e7ea9)))))
(br 92
(k 8 13 0xc3264476ae2b48710a958bd6445e3a4755710a5ac5e6a22e6d25ac386d2c45e1a10e851a63a4c8476ae87125476ae770a11bc774e87767c5d1adb0775a82d4eeaf8e850dcc33efea3cee2a25aad033ded33a38bdcee2f156d89742498ad44ea8433cee455b6af27a06dd7e6677bb93f12a9727e77ab8cf93cb61ac92324fc3bddc8ed5c22cd62849f91c219dcea226e22b26d67c9e1a424cf87fbdc548accc7709ac56764251daba1db6304b9c543a81ad0f7f27a5fab8db9da144c902305b6a12bc454ea27b314541a62b83359772ab5713d25eac50e5cfe0ff1522a4e5233d0919cd2d9e778bb54e5)
(br 86
(br 96
(br 59
(k 8 12 0x33c33e0b0d162db1714d63a11d6d944b8c161a0926b2c4145269f0a2c75524161acf9f89f8dddc10549a7e7e4a40ba61a4eca13e6d96c161b2711d434a24359e11d86a3c86ca42c5173f828792c4db1b62c493a988eb6cd25110d9f9354361ecf08ca3d299a88f0d6679bc8d27e1a1628b3364f833259fc144236c9c94436e1acf10d3c898c36529fc14bb5713e1a53a55d6220ac30bab1252cb83b2fa508ceee9f3f90510598a4ac923a64a7625eae6f2926da348aa1e4feae9dac59e2324692524a9f8287d58cfc4e4d258ca52717)
(k 7 11 0xa90ab3590567c3433cbf1704fc14b19a9b62522160aa908582c364e2c4db1b65587f4fa1464a862e4701a4934fc1449ac66a22a92ccdb6129a584fa149382c364e1634924c588b1414a1498f2b5dfc4696263cfe4997e2e671624a86910534b2552515332841ac8a46a142c43e92491229a5b697))
(k 8 12 0x1a62e812542553f8ba443c81fcf2b13ba1b151421fc8bb3c5f1237d19e8aa848e49c8481fe72cf3cc5ceec31173bad4e508b91d3a55d271573fc5c2af458b90d0ea2590cef3f2f84ce1b3f2664cccf470ac9d61b271429d90d27e9232e7f2fc5e2a0bea91572fc5c27ea9938276694092b150dea98b91c51552092c167e87aa6ae157a2a1ea921f158b9dd9e06942a540ff0927715c884fd3b45456f67712d9f9160929d0d63f83c927364b27f533bc348e88ed5e4a1d46b4cc45e669da284ac74a0c3423b5da7a165a27f4512a3ba8ca4cce2adb02a92b1d3b953114ea19e47a8c2764a0af82cfe8a4346da965c56982cfe5a4934aa52ec9))
(k 7 12 0x30cdb26424e6b10ea68aacd62edb86a343b94d408af1b6c104cd2edb578db5589754822f4549666db60a761ac91829a9b60c16da7f574542bcb5acc9e1a17c7722a27a7767abc8a88aded3ab11153bad44587f3b843ccc9d169439fdb6c18bb54e5)))))
(br 104
(br 134
(br 100
(k 7 11 0x81ad42bd065c81d52eaf272a1998cdaaf69092a846d9deae25e073994a74528972cea5145bb965938eeb645cabd3c1bcce43d9c4b9dd0606908982ad6d257c8194487aea8b3116955d2e21c3fb6d4b0992b14275564bd5a18a1b6754eccc19db6b55783fc943fcbc98a5f77129978b51a4ee43d9e0715)
(k 8 16 0x1154948aa0c20a94a4c1dd267104a4da2f24e4a6ce6749c955ac123a47409292560d5e5277568c18e9a48a9127549819d27333151ab5081c741de668d4e8818aae449482d6d5215e818a82ea0aaf44894d5c948ab9a58b25173144eb155a88906da0a7799845e4aad05ac14ef5794a4c036eaf053b8eeb621cdb0ce5750e6da341dd33171a8c9d270592b15829f0674989324aad24a9d94a2a2248ac0c19c3aa1e4a935a856c5572ab14240d3a22a1c5259499c1c4ce874992511245672226e6a113313f29439ef57049d9d067bc0d6a0ba6d85c6cf25b999c87106878db4bc0c4a58210f0f84a858a3dc10e15236ab6522a4b92910fb3c550e7bc0d72a5))
(br 140
(k 7 12 0x325351934d0494db474b94d1622927fa3cd62aad13145592254ad4944ba8e8b8ed62c515b4fdb60eead608514973fab456b04534ad1f54521881d1cfe4ec670eead2ba06933d9d5b270cf4749ad62a14736a4c3489360a2aad14108a9dd5a6947526b501d522a94b8b58ab248487f2bc2774d348fab58a89d9dc4aa4d829f6282d67e6d08ba8e6d84a5c368368e3473e8309fca39ad3892a6d56c556305)
(br 146
(k 8 14 0x10e93529ee4a45284956859e7681ab4fec98a8e50b3a07298a8a7c0c771426d16981a8e5a503ab9252ead07f4b836ca4e60ff035c8509b42393b4a542ad47492a558836887a3569aea7a8ea945a54a4ee2ac915bac8ad235928ed140dab10a3d7cce4ba967a262792e2c914b3556a3a49122b7a8aab95b236aa2e3572e367b4ca58b093322b6d2a88a6d45822343b90e13e7719d2f60a4e520870693699d26a905a1dd0e19d4747526b516a1a5522b43aaa52e44b244a909033a4cbaa9448545330b593d94ce11aa69a4ee9321293ced829f06721c6db481d63a3d2065da886710ea90da1b51b2960893ace59d27a9d6c49d1cabca451d4940cce4b92612a5629312d26d0a5a888904fa1eaea5948a8c7662b504bab4fe55c56da4da47409ec0eae97c6ab41d4ad8b8e3662adab90f2529eab6d26d24c256305)
(br 130
(br 164
(k 6 11 0x56c5445c4cc756954a12474398614fab62ac50993e9158e830c541fee7092124d212147238fc9306d3f8f29da1e6910f4ee2ebb9ee778a8ed5ab1)
(k 8 13 0x13f22e87d1472a7e4568a4fc8ad1447a922c59e2e8ed5c28eb1558e547527030b54f91564810ece93ab84756a93049ab4d24563adb81a0c3dc092698aa4d6a10f3bab484dc46d91d45d27036290909ed5e124ccf7a288553460a66a317157163031ec7499893a28b9cf4b2c76a3154adfc4487f224455b606924dfd6752a4d6a1dc84d5d030ee1deae14a671de0669213656286761327157848f7a287f264851747da8c5c5ac743137f499450ff518197f51e7659c649dc58a2c2b73b27b2c552a45cf71ee470b49eeb5314b18b8c92d45d68e93abc34a761a606a58adfc5794133727498b2c5eae9d99b43c628ad58c5c2283fad2ad34c560767024d829f22ac956860a7cc95a8729b5627726db49e8a3c0d57568b8d5e4e8784a55a9303fe7c1ef8d4f73f69b3cec2d41bca389a51d078db4ab4d2264379263b58c0e2b5b))
(k 6 10 0x1fd5a2da7f64947516be324648b958ab6d272815fa386d41cf542a527a28e4acf49215b5b4765dba81fd29509353c8ed5ab10ad8a814a492ea0c9daca959eb258b09)))))
(br 134
(k 8 16 0x49e2a1d53d54a12d52822064928e122063bd9d1722ed53f85a65204192a5e67313053a13b4904740abc2cb31262c1229458e898ccc98d94d27767b245184a48797d9d173f9ca504988792848bd04ea2844b4aa50917a0e34fec91673a92e439498bce4f71154b531569513063a1514aa7a284f3571fd339cb3daab92b605964a7f6da854a0eea18a95f19554a1c52e07292ae3fc5e620abd6e63694742db5792ca4ab89399887db454a965a24a24f5bb8834a961f6907734a3a8790f5283368f34c953ea99891d8c840c775b15781c9492c7652c10a9408a4d75222b6690274d2512464a0ef57253035ada49992512a40aa6cb2d98b260a2a50909f608c12b4939318ba46137108cd4552283331055490352d735160a131d13125d8d49c49c92cce935d131b2a672d5493328c24e342be82798a88bcc612c96a9cac5)
(br 98
(br 140
(k 8 13 0x25a45e7b312071526259d034d460a634796a3a4ec649dc2c4a4a8d9225d5adb0b13b8b143a7e2ad52aa1637ba390917fb393b21e8f150b383babb05273f4f88f28f1b01b529bdd1e374924e5792908ed4498d6cee69ab88ed46933f5486085499d23655240eead51e2a93cedb63042bd9e18365a6d742777f3cad6aad4407749dcc1df3757526a33f263098b8649a43ca52b117b1e858da6b7471313057549821ceeb615a930ad49e6c4995b23f1a64ceece26b5bbb9dc56d479d9b6970b3eacfe2ff312f6bfd449fcf52609b7fa3c5e0705)
(k 8 14 0x13f3122e13b6da76ba1b69d16279a4b242589dd9c4a677153b95b097974b81feb6a5163150addc6ba96cc5b636c608bfae251b3851b6e4e771526d82c4ea258175627f1fe5e069709f9a84f99331305b6876ac2455ed22631da8836aa43e8a9b481f5531da89032a65b31588a6c5c96b6c2b4f21a551ac8968ad6d95b81dc535b481151e2c4f3650ee4fd0e53c2b4de9f479a4478ad9fcb5533104fd5e7e4c53f6d9670ef5781ca582544475522952d4753a3083eaa562147d4a3b510faa948d24a48b516a9d16b2d4a848869534b9c74a35129e104fa2d44b3134f34cb44e96749efab6867a666996da55331648a3aba2c6ae55d521699dd6d470ef574fcd427d8255d310dac193b6c5c526324adad858cc45695b60d5cee1b75b0589fc7e25e5d2f0384c14e5))
(k 6 8 0x2ce7f26a071515b4c68e096d1f2a4b0c943825ac487a3cec4c87f21ece3264e12d3f91c204ea87a3b6e2ad5))))))
(br 173
(br 128
(br 147
(br 169
(br 144
(k 8 12 0x87629aa5f182688cbe749a868cd73f750307079f9ad858a7715f2be36c14ee6a9052c5a230e5f27e7726b610a99f95f9ac958b6511515b0d648aca669cc35aa57ccf19e23c77afeec4fe4aaae5eca2fb152fb455c451d3fc184367e77afdd49f8934389fe5ee2afc96e6a11556a887abead8a867b561b4920a5a5aa2dabed7c3e95a2dbbf5758b05b0856da43142b71a0d5d4e2eba8fb48aeb1ac5b9e7c629790c968905d4da51f870ad649aa31ac53bd7e4b3b)
(k 8 12 0x5acd49a927652fa6a90d64d249a8929ba9f6889a9d49cb3e1a18765d6b554d45a992d10a2da58a33d724456b0d4393519e49d946895b4921f3b4ad6433e65e7e774f9114944fe2335375522d4cb888855176aadd3b9f41cc3996b838ab15a2b118215287092e7e6a5a67e77629a22eb2521b4509f6889f56cfc435822d33f4c58a24b3f515a293b284e5820a9b4b167e0cfa7d1f6968c96761ba9a9522d44c6d2a986b145156a0de3399743a3c5a9dd3e314374ee7d58b462305))
(br 79
(br 157
(k 8 12 0x374c9082cd521cf89ab7706c50c51e4bb213559a8649aaa115ac59089ed24bea7a6ecd46294321438629556ecd462c848f7f0935a83756a649f6f20dd3eb46aa3943ab74c9305424d5591575fe6b052e62aebfe6e0b2133e1d95d0e6495615fcdb0519a4c438d15b6420daa98286edfc1b4661249aa7e6dc1e9c414da3055a4d5bb9f5890cf7629dc4567e9a88ca2ac3cfd354386eb467a0b6871dc06d56a4d824559b62cd4062c970769d38b4c970f3f8286096ad119260ab48cad219b999dc548ce9382b16428f)
(br 165
(k 8 14 0xf6a1142c118220b3f4d50d3db149a894d861add21a8d827eac304daab60c434436533f21335baa8493b2893145baa8421e1b351ba43a4329a4882a14a110a5091c2848e87ab8aed1c5a84f82862c148e7be6c1bb35346677788a3c10590d16b20cf5d39482c868e24d572af090829ed8a46aba162ab415bb119adfc5b4d1b88d194858c460a1823048e2f054b15ba525576090c62b7e0da436e85890d8233c184152936b14dd305861290873f629b43150d9480da4956df49aa235182b05261cab5162dd3264d4b9d644a72765d384a50298e4c86935077bb88ccf36302aa90c47a5333bbb14f677)
(k 7 11 0x94df447912138eed118a20ac51989e9118291c32505b2e1d1e5ac18b05b2e0cef3f1739090f2fac522b75a494555c86d2652121aa8ca87bbb8dd07621b07367782d5cba949ab99555eee12582b047bd392129315bfdce6a2922eed3dce6ab13dca28dda8c162333)))
(k 8 11 0x2d6d10f655c9cd24495a260a4c8895f909353949cc87367b58ccca48dd17890b5488ac7363546ab052618a729b49ab04dd61823d53352af21394f74b29288886d243690d48c44ce9123561b57c1858a1c8f19ea19d8435aac133c4369215f589de221deaf9b086894c374f75a4877ab90d39622c3d1a2c56565868596bf0d90818291b28afa44b56ac36ea4342a6d26d21a436d2354a93971a910b1689ca2b2d586ad6220c58290555905514b564d942498ab105f05e7758b46361ba54c451516988a3383145465a3593dc6888716a773e85a992d14782d562d1162a962c140bf0e1028f33677af8e5162c51627d2e65d85e8db687715e524be24ceea10be66ceec520a32433d936534877469aa8f56c86773f)))
(br 141
(k 8 12 0xf6af07d6e8829f4c54e6a71107d5a98a608994e62a9f013f0f2daa194d158a28467cf457943316ac844c58a24d536e8bb10a50a7e7e14da9a4c1524fd358a6aa86428710520a77bfb0e9f8c935457cee0ad6a9dc6aa86a77f61c6a8d550dde4254cbb83146b3d9defeb12ada29718a1926098bc72397b1bb390ab478c508890d6a8f43882b7482ca482acb2523cfd5227d1121e9cd242c6a6111249568f9fa5da227e92b145358a29ac54fa8424ac5578c513ed550d94324c58297d13ea16ad264347)
(br 153
(br 123
(k 0 0 0x0)
(br 171
(br 59
(k 8 15 0x9a868ad41ed8a5a87b02a8ef369360df60a9f1729c982db0306539b6d827e1ac10b13369f3373b9f836d8fb4ae29fe6d4d86a6ac510d16d8216a4a5829fcd8b558b460b2506a6ef35a584fed2c5828c55a45a8b521a589863053ea962c164a41482ad44167ea913f0d050c358adb98c442c64a27d29868910b19dcc60a4145cada1ecdb27e9b0d64894ad42d6530d1820f69f5a83ead49f58c15a21759fa972904fdce1b4d106554b8dcedb3518629a3e8472e9ec3a9b53e0c7db6769f5a8c30da9f568488fb5d16a4ed3f6d58c158b21)
(k 7 11 0x20b9b10586a42d524244521cdac41d505888588dead14288b16524449dc86fedb1a286858b44a0962a98893b909111644458aa907b30494a161a35521bfae5b6214a106896c2d30d60a160b25060ecca6354828a96db148e5a5734c6fe2d45ab440993dc156a1b582c547c445b4d1828d215260b143d982b550c853e87))
(k 8 12 0xa92384eaa4f6c90486a6c554b0ca4a422934f19949484a48cd624849087e7b24a908cf1e24349162192a982c46a6162a98fc1d48287ec9869ec6496257a922c6223310d50a1e7e45486dd40ef5f86c948aa1a191238de9d5767e63444db40f6a160c36bf116de6c41462b4462a62db888b11055695edb8a8db0773d9aa234d56dd34a4d4e437f22252cce14290d2461afe19c46a608f18a75508d557c8434a220ead157c55b618adb0b5be8db50c34a4852d054fcd4315625754582b46221ac88c161b2918229b736283169ac91925369729868629b60b21064c3542344930a13c9a29f15edbb987920a58b446898adb888c5282828c5589244f90da0a845350556862b45630fa4c54ef77)))
(br 157
(br 123
(k 0 0 0x0)
(br 163
(k 8 13 0x90b5421efeb120a455395166a30583013d268d6098a8f2d23049e454893070e27b1922a9eda73f7f90868c3c66caee4f9e5370f2129255d459a8a190dfc23461608d11856a01d8a8f4382c5ba62cd45088aab5922bb691858b2123a7c18b8562e0a2864208ca2ab54fa1c18a9f2385aa7c88aa50f0506619ed56748f2147cfc9091e4e5210ad2bc668f090e4c6621dfce60b96ab045c90c8293c6a9560fec5242d55c94d0e14998a8b1507d5698b210c212146a4d821d41fe2a90b55722e58a8f338b4c541a4db211216a9424550f067a3cd250c855ac910906d33e9b215083390e3f9b4cf34b148edb)
(br 171
(k 8 15 0xcf2422c460ed22a60b11487373f1254146f90b6c9a8d59084788f92d7488a0a31613350a606d22b14b631543214f9192338316db488f181b4b164a09fc5da56b88c149a98a5a462a360b219f8530082a7e4a2e9a4853689f2191d8aa921e6aae5b687105496ba4144f633099a9190dd8ce0c316321bbcdb06c592c167e3153910f62ca4554d584c95b6344c94649aad46d9922b47d1637968c140db34c96d282b543053e8c8aed96d236c56a7ca6856a7f3e29b81060ecd0f6dc790c6d8548b4548ed3e9382b164277)
(k 8 11 0x829ab21139344636bf21a9856c867f25152458c56d99c4d423d5a3142fb5542354c5b9c85b628b150db568d50bec533d4321a9dfc5261e2721a22653eb5176416a745bfcd62a1bb3910520ab59ccfc5aa7ea28db60e73358c89f36caf858c542dd7da3530b59ccd4629b62d4549a36982cfe4a0c998ae42c51b0517f1268f68ad45a98259436e049f9165b1b6a15cb5458abaa6a7e234115526d1fd3e36d534986d93f4d50b164287))))
(br 159
(k 8 14 0x1190a160850e0daa2bec32102a542b58c8a158642871395cc5753f118c93d909390d59ec842d3054d6524f6631147d1cf70b1416224164a354b4ab64210ec933d062844fa6a284b496b6592831467b561aa190a1f0e22a90d946e97bb8a0b1105acf4872a6224164a173239739ea864397a3d4c5a43564a496e7458c9458a827c62a3d423555ead908a924217485444dac500d32536b1552242d550b04444da90ae50e24b4118a82ca424b458a85095ead90892d1457c844458acfcb82c4a992abb1120b21abe6c4458a1d55a830e645456c8428b250af2855b21648a16098bc7238471cc2370ec18df8c923787872439b199ad1f474b9eedb)
(k 7 10 0x324c124a90d7c92d4ca4a7a10562c85b77703491c86a8582252a0c357209f62d348286d086c16283690560b14ab29131b297ba08b8d0737253bd5c8893d20a64a3e420daa9085285825320a2cac16293c1b498a52c162d3c182c549915304c5a499c8282e6af254284864ac55091db747))))))
(br 110
(br 134
(k 6 10 0x22a7bcfc0a99c88784c9d9e272d58ad4c09d93d545aa5f3994d2c2529fa5a0a2a633cef3965d2e04aad4c54f9deae14d97a0b53020b2923b05124a58a9f939ef33)
(br 140
(k 8 13 0x4a4cf058a459e46cd64a4cf47e2c43c87ac58215b3b67d9c097a46f71ba384c962a3c9d3e2529dac61ec504aa0acf20ab8847a3ac5220776ab3d5a0da5aac49495da3b141dc51e524758827367499dd824555705b439154a48f4762ced3f3f0a3c467e27c628ad08762a7ecf6919e10e9fb4d1c11f7f4fc5458a8e4791512acfb3ce6763053f03bd9eca59d4757858d9e92a98dcd44e8752b62a4553e1b488877c58569dc8899ecf1b09dc3c9f3b8a3c6cce7d2228d85b25c9f8adb39de773158b441821e4875cb54a3b0e2a4d4c30a9ab88f12a82a6a47a3a7d8a0779ca8f1b135b4aa29cceca3a36454a3ce676272a3c6c3e89ae6cc19890f62cef5a792722ca88ce4fa2b49dc3e62d127613ea8d5ee213d5aa1cc5d5c9d90f679c967a3cfd6303)
(br 146
(k 8 13 0x26294ac43142ce933bac583050b4912b1ae927a4887b89972ce82cee8f1104c5633b0ee936081699dac4f294ad462a4e49e66c188cd42884fb140ca9c9dd220249a53f6962cc5620b10da10f3134b153f3f6084f90f528414da9f245aac584aa449894c556a13e99c450525e1d49f88c555625e43ad54a4c413f312856b110675c96711b3ba4c4f8ce35988ad2ce674ccd613e56d2498a82b2ce4c193bb3ca5431558b441399fa1f514456221ea90792a562c12d29fc442449f9dc258a4fc2b5621a287ac50f870609de720eead43d63678ac0ce5)
(k 8 15 0x18aa9344ac905059cceaf2cf4940cd62724115a9c95542b168c548d8e593a53092664566a2ce36c6e0613a55a3cb38ee4a50eb511b9c83ace41dd4759ccf15359152daacce542b168c4468a060e56798b2746d2984858893054d6b3b438ee93ac67e9f394414936098610e339274746c0db475fd39b494f51e1f3b16aa2cfd63030772d42d4ee934f8870354f967569dc09f99ddcf73b8ec8199c4f8ad27ece14c5a8fe5b4392e0ef7759cce7bdbc0f22a9dd3e1472eda4792cb39264ce7d01b6cead3b8a133a4d62d18a83cad41dc8e4555d5aac46085aa662ac5162087b4ad58a16ac593947414a3cee2b3509f8a84fa646b4158a4ed4728e911479da7c4148e439269dc3d630315610e59cceb54993a22a1256b3924e439152d4cf0f07d1562a135b49a4439e56a9f58b462331))))
(br 104
(br 134
(br 153
(k 8 13 0x36c76b9b240eb6964abc13b6964c4455aa62b539142c96d87b16a4152162894c862a9f1929c8c5908758ab6cef770cd9ad92192c513a629adb620cbb15288b243a992db0c5298171c51ea7a7d0e13a7b10e3d93b3f03b3d8828f6b51299092515a3b82b05269f0949714a72eb54980ecc27b03b5ab04034b0653711db153e13592a7294ad424e529d0760ecc95a95ac5cdb6cef5704999c829972fa1c32f6988b26a61124999d97177b2a225f13a192b52b58a12960ab4cb8ce44736b5499ddb62d20bb4999c414cf693882af4e28482cd6ee671da3c252a96283b43c9497182a4d824a62a774fc9cf7)
(k 8 15 0x6d866db394b6eae7715f54d42818629b314652dbaba1c62aae098c4736c50f70355d922849c8b5455930313988894ce40433de6d6a8ab2607670c994d5d0e106485154a736c94b9ef3f08ada72622371536de4e4c5455b62df67438c522adb1b62fd5c55db7974bcbcc18ad498bb06c15d596539b9fe0d92088e6e53675583de22ba98a3b03790f571ef11cdd9c49982774f890a9457b248797143d3e10eb5112af0875495e4364b142d8755785f438ba83b62a3c416cb674faeea62345292f5a93a5943b86988ad52729145b2c542caadc692f26a692d24181db04433ba7ee20ef5787b15b727))
(br 146
(br 130
(k 8 12 0x8893143ad427cee36c8927e4e04fd5ceead9488dd9d4702b53e7749e63335aa4c2765d4385aa1d120ce8523404f3493333a3d1ac14faec43cda4695a2351240c568da548775a966ce19c52a4c2346b09aa85aaec1b52684ab662b121227c6497cb6236220c28d1b43249f9d836aa4d22ed268f0486775924d6a2d438a52a42fecdd5e769fc0d2e05a869609b526ad069568ad17552c915703b2eaa4f6235829f16a10936ab52654ac4ee111c984987b4fd26376721e13e938dd1c1a4608a4775fd3e27c125521a56adbb28a3a354d88c9ccec5)
(br 136
(k 8 12 0x2ac1ed2e43ae592510bb43a4ce509d5889d2e9292ed1a1b7273dc3693a77094df6baa6d9c5886d276792e8c95f45d4e89d33aa9a68d6620ba9ea7c0f7594eac5422425167ac9098cccba46a7d1eb513a22642588b8d1c29b218a96327338aaac52e24caaace1928f9ea74b48b4d9ede2a76733927152624996733ac50ea50ba19e5e2a54d2364254c54cceb513aa94392117455d472ecf413b34a8e47a1d828d4f819cbb2f15249d473392f212d24fc9f9d82a6432751c4493f67a9a1d4a1caa10ee36cf4308da515595a8e52d45a0fcac8ce7539a35623240935acfd0e33d9c43d523252e4ccef5711a1dc874e955a6c9db6c5)
(k 7 14 0x753684d1759272843e52a911a21f3d236529f10a1ed520f74f27c3d9767a46b241cc46d0f49c49d1ccf3d2e843d1ce5147aea7a75368648ce40cea7346ac58a27c4b93d51425e767f8ab249d9293682d38d24dc5298a91b18a2a67550ced2eb1568c52c42543aa52b18d850c3d1ba383ab1449942b19399c6290315aa158a5c62892314ba5a449d54da18a4346a1d4b09)))
(br 140
(k 8 15 0x5db241fcba1fd453e8dab119207536dc53558ab40ecaf4f9151679dcf5922ba9e9743aab562c52361b7290f6b13b85d67b3f438b4c6c2625fb38b121eaf3d2764e8dba689f07d1b552b19ed158b110775693d2b5475a83fb36ad027cee9356b049d88f13e27cf67d3a893a8edb17f6da7d26b58a8a6d1c1dcba3ea7c1ecba1dc973eb24a38499741ed221a5262b295152692e83b9ecfb4d0773dcf53e22a46cf74d64ad43493f40c7e5044fd6a2778d8a9a5b6126671494ee2a609dd3ead6286716a870933394d269153ea7d760fec52d45a9344468e5d9b45a8e24a9033382d4f69f324ee7d22a22a7725e420ef150ef213c87d2ac157199ccee9336ab56305)
(br 130
(k 8 14 0x1dc2c4ab8899d590ce9321e5a95605d33b154a39563691625da647bb2e2232725cf74784f992b5192b13b8277675de6c18a58c46cf4718a5dc3c9a049c4ac21dd33212124cc552a13f2075143c2f970676297767418516ee2d2b5b3c4416a4aa1cbb9dd622ce875dc848184f9dc1e53e41a1d6a2556227c1353e875dc56fa7d054d7662c9c316e2134bb60a8a72cce222d4f70d20fa2d89b3b24d3ebb13e818c905d64aa4ee0cea527d26c590d342af3593903879515a5032ce93867a3a4e2a26b574545890a2247f5ad16233d276939032c493962778783f8fab140c0fa9f628ab9e49f1f562770b4953659385f55c93acec53ba4e420ef8d20652503b999c1fd3e1de923de761623f818ec4f87721458c0c767d17317e4eb385f2764eeff673ba4e2aad)
(k 8 12 0xbab2ac41fcbac90791b5624ec3fb25292e858da49d9fe6aad09721cfe1293397539252ad58a940bb7d26b5d276556ca2ca6d94cf54a147339748793f752760ee7f1b652ad588ba92f56c544eece5482eb6590cecfb3d64b142950607b26ac53e2c57657410e7faecbc5ccf41b6ba4ec879eac420ece4bc649418781daad9eba157672ee7713b3f90fa3a1e7ab5058a4cee2c48313d28b252e10f9ed9c1aa7bb11f45d9069343a762a10f3b8a94cddc8799216a8741d9c8aa12515551e9920a458ca46d9631536db4419b61454564a74192dba2d343252e13f571713266687ddcee2ec455092e952c92f82d4ee5d16adb26a4ca1d073d62c44e5)))))
(br 134
(br 98
(br 114
(k 0 0 0x0)
(br 106
(k 8 11 0x27e1824945f54c460b271272420da5f60cfd268710ea5892da5150b2c9ea7219f9059791524a49d4282c8666c90910cf408ea790cf2a92224f3facaa64284811e7e1531182c9c24260cfd264fc54d532788a1d762cf2112143cbc09faa6d3974b892cfeaf33149b4a2a84854a1c2e79b9fa675f416432764e348a8cba5e4214288b6ca9911285b7770876dd5e6607b24c776720a1dd2a1928f99a7c2e522446d62b4f21a54adb169a4a620db21f2f6999d4e4f71)
(k 8 14 0x4395f2f3369ec9c9390e0c3a993f27888245491273ba07310b64893b11b4aa428a060892fa6998da622b513e54a06048da64b333bc859209fc9d2721055e7e7749a06c110e13e187530769f54c9e22bb20613f92cc41124fcd254cc6d2b52c32188b271a05a9dc5ac45920ad2529f3bd5d833313e6493113e2fca5262d427c1d8eedb5aa441123b4fb062327b8881c8449ca0d5d2681b04262a91de9281b261f05)))
(k 7 13 0xb533e4203ac9d3367977215492784b54998551e5093a95340c40982774e9330484d357999dc93c259ec906da94af97857b3cbb939ca21c439d4f710ebb016d4287c3b3c21d772f088a2d3f5d83ab241d4af526722bd5acf087a486350f83888369bc9092137b3d5ebba99b7271ee0bb978bb376cf90c9ea625cf79f8f76dccdaab9))
(br 98
(br 140
(br 130
(k 8 13 0x9faaab113d51d8755cbac5676525118d8bb454c112688a76b59fa7c9da364ec59efe2bb7b5a68f1ba48a3a1d4927b112224468f1b0a3da6fa32434ab71b3b9faa40868f2ed3e1922ae6053f49d574f90d5b3b3b8a913bbf969b38bfdcca6cee4e9f21c9d856ceeae4ee4e7749c8449a22304a6c464e12133d1c90a4e9ead4b4a7e908c14fc6a93f2193ab676db00f69f36ddcee1ecc34b89a967949ec5496293a38be8ea9f2b2948b8ca535ab9dca3a5e7e3242c49b7f1214fd921625d57f1db869fa4d5a5a41629356c84cf672fe2b49f554182ad92e6c0c192e7d3e49dfcef571aa5889e8268777f56da4ce55c136fea6c8455e7a5f5575fd5b6923d1e7703)
(k 7 10 0x574a096727e773d152ae88511e484baa19eb6c9dc0c4fd034e8a913f46d53459e9030ee36b6c3b92e58afaad8489f8dd8d49a93d2b643879da7c9f892ab2a6c9e923249eac44c87958ab676db1459f8c909356d9c486ff479dc0e2ad5))
(br 114
(k 0 0 0x0)
(br 130
(br 84
(k 8 12 0x1d53e470894f99c588da0ba11cda9f479aa8718298a6a50443cc67e15aaec24a399c5f4b13e85a662c94ea1e92690892e96909f47cd4da1866721cfa1f49f9b65913f3ed244fca3d4c87b6c8f9713a5f1f893877352fa7d03f1750e9d093df67e4fc3ec9e6b31030a3d0ea6887a1d3b4934c4429e4fc363f4bc0c47830441cfa3ea66d8a695b210a4a96a74f02b2253e6da3e8e27656eec2370f84cf6ce0d52e98d3699c83182bb058d249e23c4e9a5b70f43a4c07ba7d266615a1249164e6e7e18649e6c49cec87c6ece098e6ee33f1621823b4f8b127ec90864787d67c769f3d89f9258733090a62c9cd859bfceeae2628f26a13e499989f9dc848891198cfe4e77)
(k 8 14 0x529630927e5d93f0ce43d4d920f6c9192b13b852976c10a3a34ceb149c840926d84893c4509488235765293bac9a5292222b677096085883d9f592b50d294b067e4243eb242134708acbc9ea62242264eb3da45d915499d96c589096091222444dfe4e05922457bbb3a4c608490ad24c25621ed927790a7c9e96915b219d8c9192ad0c99da7eb10b116ac99f864ab40f6c9cd893bfac677573b8368b12b6af3b1833f4bc0c34879498a8a75030f2ad090cc4ee81a22b56490f27c8182353e6749a948188d3b88d0b4cc487ca4d27749ab582db))
(k 8 12 0xb9cec9d876516be87aa423d0e296769f12e2d32155cdd8ee3dd9e770315223c1e4e6b1206a53e9454bc636433b468aeca4a59eb6c4fd92242b1324c14f82b4f3212e44fb042c4d21a6764ee06c96d83bacf3b0ea24f731740dac6763050e9f08321d3a13f57e8a909767aa90a99dae2306aa13aa964b6e222fa57d2a4fcd4b4a6aa3b6c90927548a3dc5b649cdbb4cbc2be959aa0626b8d576431b1b654cb2e1e422e6b4c855a2a458c0c2ae7f5891adbbe82c521c3a7c64b6c93dcc36f0f55aecee12d5))))
(k 6 9 0x13b40c67a06ad05daa4b59e8752b40eead90b3c9095abb848ad13d43a2c9e95b030ea9c921649212d49096a4d9e83adb4da1b440a427556b6e2ad5))))))
(br 128
(br 157
(br 123
(k 0 0 0x0)
(br 163
(k 7 11 0x1353441ab214783d962d122a678689a6baa6c84fe09527b062c60b35182306ba116d5a6c84ce22a534a190a2d2f7b26a262c11826aa86424d43158321c181aaa16498b210c92788c64a2c8e4148a90ad10c13161e45cd43554253416d822362c850e9f1aa62912112c90dac598890b159e1215cb5487a4233cc1118cf3047ac543899a132527296c6403fbd9cf6e1a46a8d2a1c9c852edb)
(br 171
(k 8 13 0x33eaa55531dbcd4285ab21084c96ba314414bee3d8ac1375319a8b50c15aa84304b6c590a7c5c836cc490b3c21822e24a625b058adb16999854ab2cf2e3838c9051aa0b66d62d344c5055b58b2d90cfc0fe36e67059282a59f3f8c8d536c828b6ac65a5fd836dccc648a16a8b6cfc299b6a162b3e42970d14d58a2ca6ab6d3509fb170604fdb66a9fe6e6705928930c54c66b6f0db9acb61e096de7073f139344a5a0ac1aa9094b58b358c8c13546090596de42c60a267252d505648cf6acc45965a6883d2ba3569b8f82858ba625ab4e3e6667b042d38f5893e7fb6b164277)
(k 7 14 0x28d831b6b79fc354dd348d514c7f50b3c2d462aa492a2ad19f898b0498ad422a42ad6b2a5b153e315b64944e67f1916b150a6a7d8b21c181b76984c951b1254f6623155d608c5a6c844f8c5689b76f3f80c145a8642d5152dd054da6429f85a64b09485b6c56786acd49f93f52d3ec522ad15d8dd3442a59e27d4c8aad21baa93456a536433f0a962b6d2687))))
(br 141
(k 8 12 0x18a25b3c284c599a7c23a4c4da50ab65a4c4a16a8c9a629fd949fa8aa10cf549824a54241494ac4db2d62c8499b44315264f93da990518b4512618a93b2ad45da7e7e16215331a9867aa67e9304fd358a6aa86428703bac58a2aa54f2f2d4a818acf3be5c31642a11ba5083bb3c30e9a0ef05a9ccf2f49548b12ada2971ba9e896b160a3142869a8ed244f6caa488282da1d9ec596d4c3169a60a7e421624f27c82de494b15a347)
(br 153
(br 171
(k 8 14 0x13f2b2b8a7e9ae6c1dd8adb20a9f8c1524db96a9a0a160869c4b6c2e215269124cbadb2560e6e0a6d82fb0560e6d0e9f94c346257756450aee285ab4dc589acb73629a2dcb40aa4b60a7e31498ad4f6a14f80eaad348a6b54b6b15429706aa858235572876d898b0c3d8316ef4d98849486ad2eec560eac5a577948c52eec19ad2cae9773053f948c54fc5b71ec19ae6cef21060b6c92cfd8a1ec5cb6c6db1610b71cdcff7a1ec42e6c6290adb4b925082a5d83694c4568a6982d1b9929968c11714bb1529b4eac629ba1ba60b1531d48b534ec136c6a7678fbed2c948c556860d76fa565059281b6c1aedf551488dd162d11b73109d6d85cb6c7a20b771b769242618c16ddc71ec52fa305b70ddee6cef1d)
(k 8 14 0x6ac8418b212bf75649216ac341aadb908a936e1a21b1522a53457e9a7f62c84ef7713e29b216dd1c8e868c758aa692124ad1242bda7c87a39ee4549aa9a7b8970876d83393ef74da3c8543732c22bb478797329b691865358b050c51a60a18a77bb9ee5f5440c16ad36d2a1908d12a7690d2205425350529b692b39b3bddc4f9a227d4220ad187d1e2b49063f36c5908a90a9a69ec3d8a925d4c4945a6a70d8281f8c125d7c828ef5390e6d9266d5603f12c92ad086b2542c124286a3ac56d99723c0d2752859255b373f11d6490d4758adb025ab52e5358a265056088ea5ca694d1b49a13d1ec526aa693282b075623b214d44366a23e3a4865361cd8c7c849aa3b75a59deee5fc90e2c48662cd82eb3162892d757560c87169f0f64b8ad6083d060c850fd5dd58adba39ef2d))
(k 8 10 0x484121508fd9f6b23a30682c973631492e6cc5dcd2618b2133621b9b23b3d428725a36c5ce2a18a6ada642a1242cb83f302514c1b4e3f372d67a5c5ceea17759cd862a4e4224d65928869b72d0c5908c196a4c1fe5b6fbb921494b7cb42eb154c98b8282650590ddc9e67242928dd1826ee550596a1e8f0f3066791d428cf50867a8c27b1d49ad4509272143828e5b1d0cf50a5b393364b7664b48edd70647451b2469c97833591d159c1ce52623aa912db5c859e77bb9ef4b))))
(br 110
(br 140
(k 8 12 0x9f54486ca45492d4e5262c42d6529333ece24c9cd9d0e4bcfc25249d9c4146ad9d2fbdd1e921634968c6c27d0e2c48f3168e4e6ce24ab12b4b7849a2b673ba7e7e33c7922b3f10f968cf9caa40eec149915131b7926a3ad56225b5715721dbc25b573ba4c96d1d8a9f9a8b527443a4c2b539b7a8e126a3a1c8a9dcfa16a2d8ee9f09fb38bc43a4c87d1e62b168cec1e49323b6f988c1aeeb39dc4e5a2873e8d52762ac931a249cee62b19e84eede17f4fcef06b38a8a4eee7725d8a276c1887ac52687043d62933bddc162933b849cee7287d9e2a2cf390c0b54b1b39679cc6c3562a27d8a1524b4da6721c972a29c905b49e4d158cee8f03)
(br 134
(k 6 10 0x13f424cf25e87c540d1bdcbe2a7bc0c7b939949092f60fe874fca65f4b2968282534b253056098a9fab955474508ef394b9ef33)
(br 146
(k 8 13 0x2a4d1087b397141454850ac5a287a3c3cc3cfc2c60a20ac1a3957098ca58a60c155272812650d1d63152aa49c74499630568ccc949299c860b4419d3f47998e504fa1c4c4d35f1422b6623de825255528497cc6537b58b462a20ac5394d184cec629aa8ea0a1264bc767e41482aac0cf67988a099d42b168c6cb3a6210f318e860aa30513b82a5f09628d14267a182d510f4987f4b949077a4dc468c3c4fcee4c54168ce6ceb18a9ef03)
(k 8 13 0x39481c742e48193baa89c90440d819c95542b18a881927511268f8eb448d868c6e3b291ca81868a96ce3dcab33d1e3954223a993944754b0362c244d6764ed0f18b1b8485456ba4a5b3f54cb292fa49a31b077499ca25cf7175b292f1b2ee2ef51cdd5e7f3304cae58a4154b17ba3924636f751175a5cfc5dcbad1ef70f043e1e7a0ff77a8c6d63038e93b0baa4cbaac67624c99aceb121e7e9f3949987749882ccd3b5592f15a4b96f2ce9333c6cba834ab4a14b8526f775a3ccc27d0e2729f24ece1a49713e87a39ef3b58b4427693608b9618c110e7bae55610e03b55deccf472369ddbc1d93bc6a4c19caca7c2ac1573bd973564258ce43c6cacceed2077bb83390f75a3dec498338555650f75a3cee1e79302126875aa8b3f58c0e2b31))))
(br 134
(k 8 12 0x4b53d30f1508aaef0e87036ecac52f715cba5c4996d2e59e2850e2ca15a41ae5aacf4bcfcb7976bb92d4f44848750c56cf0f1b6169aba1d3e142c93465235494dbc1ad8a49ddcb797617268aeece8725cf79fd2c192609dd8a4c4c50875292164c55a212ec5068a1d6b153dc5858a7bd2e7e25c6dcf41a3392ea6284be5cfec9bdc565f030a16a94912567d5c157274d27782a5d9212e096872ecdbab9eed55c84748390a1c42854b2542972ae8791d9082cb314a64b576092d5dc484cdb173192d5d93053958a1dcf716a7ba4c0c94bddcf7b6a4aa11772ef29477162d32516543c84f7cd8c516c854f8a107bcdc942685124e4a5ca1db61821530524c2529382e6e4a9f0ad23a4c736b592972db3bd5da333)
(br 104
(br 140
(k 7 10 0x11b29b3b09aac62aad10e07725ce6b19db1446d6a2b4c1103a389da07473f926b58a87f51c46c774fa4c40d3bc192646d03a3aa41f9214fdb619c9d9dd3ead6293f3070312f1b0fe2b4874991521c97a3ced6305)
(br 146
(k 8 12 0xbde1ee6879715ce061ec58a4c455627709ed4f2e97293478d83dc62cd6bb8d28e7bc84b3887a39ef7b1eeac88a9dcf749d543f9764b887b38a545497a39ef5f12e0b194d9cb7a5d5a1935915a932ec52dbd8a7bda677090c99d83bc251b021a7cee13e67a3ccc1dc33d1c27cee13c87a3cc666b54993f2069d9292369dcf6d21de7f672135516a4ed334255b31589214fc90a1f49147a4c6c58849cc68e24cd992663f3629a98ad5b677abccc29a9f9df065545353fc1d5c87498bfc8666a3cec588976d833a9424aa6a22d2b1212a59ec0d8b05)
(k 8 11 0x21e589929493b9a929064a56777f9e9ca68d032525c5294bc6c173673def62cb4915ab9b4cee2b091120eead06d1dd26a9628a5a669340d6a4cc852669311597a1f0313390a2a267572a28ac0e3bb54a91d1475452721266a39478acecbba670fbf856c5451c4cd463a1331d5354a42428f7324c849989fb9a3b1556b144563a22ba74fca989da6715d38f79f91c5fd75a38671de2abe9474563b7356ac69305)))
(br 140
(k 7 11 0x2b4989475d8908ef3b678ad28e2b6ce8b1478d8644ff6714247d1e77038ab542cb3d9d99e090cf52d67cedb64c60646c9295a131b3d9434d1e5b3b15a24b3b4f91b03bab6cea3cee07156a82bb29a4cfc31677c1c0c13f4790854d1e9281c6c25cab9dd5a55d3e29a8ae0cfe554aa9550ad90dfeae7721d2636c589fca68f69f25c81b86232a23da3cee0ac5)
(k 8 14 0x284c99dc844ee430321e8d83b9694fd95479d82438755d9f3b6d83fcee061277140c90a631b0326ba96cc4576af69b2a2a27cdba3cedab092122cf0f2433fb292d4c68e0953db2464cb436c93908566432d1534998d1c1939b5487b13f96e6d3e13134b25b64b8a6a533f2caaac8494a925c6621273fc7e6c988ad60b6cef579986494a5882d927474fc8451e42182a6d1e5a485694fe92a98d8183574f8ff8313e14d4ff07573b90e93169988b4dfe4333121529524d4648a9524b664d27214f931305b7479d898aa498a7ebaaae770d63fa5d3d12f5290f5493f2c5573b87f60d2f5181c14e5))))))))
(br 161
(br 71
(br 110
(br 85
(k 8 13 0x60a1227c56d3f3f8c8b52122d67275036b050e9f868d10a39b63767139b3820a61cd868e6f071d9fa1d27290862067fc7903af8a34ce7e0d7030d13acfec622c58cd73fbb81ad633a93f392061a5a240c9fb1881a4c7f9c99ece2b699a7c505676888ee0d5b9f955869d64e30460c24438fe44d24608998ccd414249b349e1fd1616a754f87527c4746eced105ad07561a287bd8fe0c182d949f0c130973418c85ae3ad1075a096b8eae67b03a3c540ce5ac0c33aa6320a99e9ac034d1ccf038cb3572cf0c12be7e06b6095f3fbb9151a31b1a2232a9126d127d8225a4294149a056a87b388aa67350c19d84393d2657b468e15e466528e95b4fcfc14ba4b04d257435d9c35cfd5ed120a153291226094c6096a82a26c268c364f01)
(br 69
(k 7 11 0xdaa39ee9f10504499c47a3b353ec10573dd4a1e4264ce4bb359eb90ae1a53e224568ea07fa3ae546571129f8a9ee0e31d0f2b91225195123a6723a3391d49cae9154c659ebd094d5cae2866a0a35ca924a65a33d2950c9e1a49c569ac790752ba8e30482a241246d44d6e4f1533d7ac3)
(br 141
(k 7 10 0x839fca552c51a305049aa58b0905dd279f9ad520938cd1e06cf12ec322a08948c24c13460a52c628ad8ad9e621478189cc9e7f050d20cec561d9e3205741cfc998c341aa777126426a74711d19f2330e7f27057a34a9a1d260cec561d9e7abd)
(br 53
(k 8 12 0x167183030cd95e7e1982458a33578236ce670839f9aa8749af412280c64103b2a4632bd5488197b1956849d3f5ea07195cb3c15f27868ad09e5724e232cf316ce675eb0c5c88eaa4bdacf0d40d8a4fc3318b8321c818ce7b95e0db6743a4d7a0bd5c95749d531d03152256ae57a49c3497a49d9d531967809ece9f880ace4f4fe1b2761d2c0a161c349caf64e40434ab4b9142c323a2725767ace4753956c5c9398cb3e4e7baf67e0daa3a5c3dc8c836d1e2a7b95d2ebd0a090f67131548cfcf573478cb3e076b)
(k 8 13 0x9f0bd8cb3c6784fc1481b3c819534f4f254d0382a4c33d7aa32bd5c18a734f99f270cf4a867c6467d7a6ac56061a248af4b54f85e95c2f4ae9f518a340c5aa7d274717a2f67a2033f2025743852c1481d1c67202819154048cc3ece2a6bd40e8e874981a59a43a8433a4cb50a91ee69244608c194a1d12414b399d26bd18221280aca98d84ca21b291a140d6510382dfe4b094485a50f5ec267a0676688543aa404d0d8a88d4ae8748af632c54f820a8aaf53e10516743c557a9fad8304694a53ebd40e8e890872329395d3e0a919d0e4d44d5038295eae33484a32bd93a7eb61465759d0306712733a1c339494d50e0713d438c1232a98295eb622b3540f269fa3b142f62a80842515bda7cce464414a362a7d0120687ab8a313d670bda49199a9091a4ae9f2322d62b03a3a4e765b)))))
(br 128
(br 104
(k 8 14 0x2146910534aa43b90ab90b666d6b3582ba253f22a9fb149f9ad0eaf052557359a55a1190d31d43b04609152ca416ae266371b4ee33b04d20c2c103755e0a6d19d9aad4982750e6b1124ce2a2d82bab43a90e9d35b241ad0e19d26cd57b6c3356708529b6c8ba486dd154720a1a593279d8628c91464e24e8f3b5a9121054688d6696c4688504182a34d29308d8d90d234b6b50184de933a8931dce64eccd13330b6c93a367320a1dc676da4cd2ad60a7c9385f63ac10471fcda4b92960b3415b150fecda3cecd233466d9c0359b59b9bb2cfc1b4db6699c2cf6523a3acfd6a874989cccc435152788ea1e7eb50752828ea04861a45ca049f9d4da0ea6b4bb355eab)
(br 98
(k 8 12 0x4b60a4568e27c20b5b4f9decf3510d3550e22a86ad482aa53e27e84ca527b08a927e9f8c92746451d674fcd6765b093c355e54867aa63210593a044a59a829dc27e9382aa4e55691d094b0e1b272ce24ea91531967cfe964fc4555a4b59e4a467cb6ce0a161882cfd9ead93c34e5b59ac0414e63b499dece56c3355b83938609545943606f0624f65a98474eecf49cfd531b094d963646e9e264d58c8bbaae775184b632a1142c322a454a64fc53a7a3265d151b4eea35c91b47424c439265f0679a65a6b09f6096c8217d3c5049f1826799ece18267c6e8e4bc65522cf1919ebd86d498a324ceea3c5413f2d8e85720cab9ad2e7bcfc105a49932d15b25eaf298686092f578e8bba8f2d8accc1deee0da9306d4999ece1276106d3392e85a3c6d5adb)
(br 92
(k 8 12 0x4759a6b11966aac5588acecc34a82b67284c65ab350d51773bb0cab95e30e7b5b17749d422cec996dacd60c333cef670a1b2867b265b2719f5745846d2c254b596b2420a7a49c34cb55acd55c348e8cd21b2d8a91d19ecd8d86695e6b0d629b3c468fe11567ab43f99ecd9d99c4e4bd9171567a3677b386aa6a96c545784950aad2f6cdb291533492b065b1b22a4551a11a22a8564ab4cdb289cc6426b1951c55ab3ba392513151c34869aa6093d16556cb67f1dabb6ce5)
(br 86
(br 114
(k 0 0 0x0)
(br 100
(k 7 11 0x11d23a46e0b6527c458cf165828cd94e6d6b35815f0615623adc9c774fcfc5ac2972d61cccee12952f3677ab877b3830cde774592713f2d285570d05f0751a67e574293f2674927f2d3792d4643586967c746792d33cd71b23a3795625a6907542abcd7331a9359454b63a5262a77bb814d9f1546c679dece10b3f2be94c3442945d288596a671dab96122a2bc4eef66d8d8670d69799a168edb)
(k 8 12 0x2ce414ee45c9e1a51db6c32d455949ad926293053b83ba4c8906b0ce3ba4cd2408414d255c938e9ae7ecf548752ce1053ba264ec32529389fc9ed6cf089285862853e8b036d943699f294764eab8688522a06da6a4e36a399c8a9158d92533eae126cf11544cceee770a9348d63a86955a5db6cd0a924adb8d830cee6b36e1a29679042ca5b72d8e91d11b36896ca5198eb6c4a9334b51d167a2c65b7353a8a9033aad3e792542a65a869334b62a26696c566a4b63adb4682ba7c1a5570d2529fb6c46cdb3ba8e4364e930939f98627d1623b336dd5c12677b39634e54755e6b3b0d24fa6a1876b13e8b11224e6d34aae1a1d4c317c4d499aae6f1b886da4a924886da4ab24cda696dcb60ac1)))
(k 7 11 0x4561a6da8d8621a5b5ab5492956435861dc5aa246da120ca5aa261b29408225b6af468b52bdaacd1b608da259a2261adb57821db686b355611a6510e950da4b86949d1b0d31967b3552c908b8692946db6236db11a33545455926ac3421b674390d6690d2132511b1b6de5d123351522b35043b2636db077bb89321c55c3eceabc369e11b4fcfc6acd466b6e32c1)))))
(br 134
(br 104
(k 8 14 0x19287092a1d92c5081ca54a4f4cd10254e62bd9ca4c2d73344805acceaf055295c9399d2653493a1c415523348752d9421d424a70615d26416475709143a0abd62a7c5089194b4ea1d5e15744a1c9325291857578ad15c8d49d6c1733fbbdad7a6b0d67b8bd2b88add46704ed6d7aab95cf74fa2c3586b034ab4ee4e4af12992ab4ce93b385455b92b14418d60569df375b49ca6ae24abd0511d4bd25e2b77172173690ee5c88925cd61dc304af6949d6e5225c9ca62b4f2c4e66a31f29b2d6e4b5799b6c93827c775b2e42457a97266ad8636d30520767928755ca1c495273390e9394857d046917b7707f8783ad6c6b24d0f6719a348bd4fc9e2aab)
(br 98
(k 8 14 0x27a2a7274543bc250ec9043b555252a4c10593a1ea98c8a52f61215743b3421c77abc158221cb510554d2484952a12f5929f26227e3360c596af2364899d5d670eeb3c9daa2bcad59c84c9d86054b267ecf04955acf3267e3319f8315743ef63558f3bc8c548a9878c106960b34bd212d556a4cb382246db3889b1a44ad93b0eb62f465d7a6f17a16725ceec924ebd37a8c6485f56b3c56ace232b94264ec3b59ac01a60ac11dab40da935699ece0b923a4fb059b29ab9ee4a441497bb8348b69f25240a0a7725eaec10d6bbaae72b2666db)
(k 8 14 0x8b8a95284b541a6b64f8cf1aaa18c8ad8c256d0222455a4d4329849392ac52c5423305ad92d55c1bc34a4cee14eaf336d86d20556cf24e126a5112810db3b965939a47633c9324e3ba042ae4e2ac52267271d9a6920d23bd9d5792ca582cd2729683bb0c3ba7d9a25212a6998c153a5fc6dccd3f116559b6524953bddd670a12f6b655c9e2a5ac1be7eab0a60a6571deaedb1b606b9faacdba4837d5c6b3b8db2ad42cd67b24b48fe728454973bca48713a43af4224a399b6c25cd2504eaab129ab833336085cda750f579990649d8348c94a8234dac56b6cd61fd164a434a5c3486994a3b2755b3d9a1860b3c664ea3b59ac9392e8b36cf724e1fed645b3daab9)))
(br 104
(br 140
(k 7 11 0xbb8c14f9d456b249a93e156dbb28db5942da7d26594febd0c14fa3a4ecad2bd922b424b3d2babc214a29f5eb144f8a223a91b34b53692560827d5b692ca4fd144ed3e55ad41a44a9dd5a4f89d9555fe369f9384fda44fad68e93056d25567f8a84257aad06d5697a930ae247094557aaf1525a8a22b49dad62a1dc9360a7d8b05)
(br 146
(k 8 13 0xb29562a2c16d8dba39652ae4e27c81903ab91b40ecf6916a2157a2445ea7d9b510adb19711de3646c879f9514ce8e56c20cadadc0c15db73faba4e522a45253f2cb27077c6a6b574f96c24eae93ceca488195f51c689499ca4d1e6b1b034ab58224cab9a449a066f54b6d8b0507517a91b293e6349cd7ccdda45297a4750e2f4ef5727747499292f4c9246626d29f0b4aff67a6d4c1b54a2beb4b6d7a15ea52d2bd66d962a2a70f10591d5c5653e19ab4d96a7270ad2bd7a6b09aa7d2713f4709f93a8e93cf8c9059eae5a64f9fada7cb73b12e2b4af24ea3a952615333d6d2751d3f1b0c1508abc155216c2ba5c20c9f51cae33a4d4adb629ef09)
(k 7 12 0x9e9ee26a0a283252a19ea9455d65a29299eb2464885b48ad0f3692866a5949f2ca4fa0c959eaf58a2f53532436e8b5f0a59aa522b436d1d7a36cf720cb964da62b092d281894d5ccdad29faa765939692af3554e4631aa9d953b28f038a91d25284a2abd1ee4a4bb969a3c557a2f51d0998ead2a9424bba8f15628ee9217a359b6c508ab15b6934182d63a49e12c5064e367e43ea22a6bfa4e93a2c552b05)))
(br 98
(br 140
(k 8 13 0x27c56a066b0b3cd57a1e6073b13e56b6c8e84d6b69f0c19ab6d3227c939466904fd1e76db648a32765b26a819aca3834d1e76db6ac2451e1226260a2a9f9a9653560651d3513f0313f40caba4e9fa06a91521b443a2522bd4fd6cb61779fd2493a7ebd1312bace2d331a3c0ca893540efe59d57a4d2c48848c2449c0d5a2f5035a491834ab5275754d6cd62a4a3c0c1fea24256124a4cd4522bd077135bf8915ed6c5fcee93b382b6915ecfe4e1225ad74a4da68e9f8d80bec1b4922ad1478190320c5b4893f28f03b4aa49fa8db705)
(k 8 13 0x1496db24e50db1b73f40cde4c66a4d4aba069d91d27c1ac9334ab5b7311033794f9aca5821b78d1522a4b69d82a6af334b5b66f64c142cf534f8f709f93c1409182af482b353f97449539e89330c54872af72e894f46a986ad358b3a8e9f2ae13f3db389fa394c13e57a3a8c4f8a156a4c28ebd4899256c9ed1d3e5b9d854a9451e7694a7c2944fa1e27ca548af456e1ea9a8983050b9a8a6227ea6c98d96722b472ae20b574f92f0313d2ab5bab829b249f2bab9a7a67a3cedb709))
(k 6 8 0x2b5354fc214d69c8850ae2d917479dc0cb383a8752ba8d03a3b6c4c851cfedb6490314751b6dab09))))))
(br 110
(br 141
(k 8 14 0x10eb911d065d4715e7b5381c258aa520a8b8ad2862a27a3f4fc25c0c426a74f19751c968bdfd8abd12a5494a3441a48d12f1525a2421c9725b157aaf1525a84f63a112c584aa4164cd5ab454a23a23aaf8ab44439974b94781805e7b978b84699c266a62a5aa87b3c242b854a1dab195ea4c171a8e5e3a8b88ca2f83119105cb9a31d9f9098ba4e5215327b178483fcf572bd153a0aaa12a9ad4d419c85ecf63ad18a90509cb5706a98a12d5269503ba984a91333129c19ac415732f93d4172e2d6ce938b90511d82ccc129b2e0cd60cb650be43d3d2745132b59faa453d179989fb369212c20b978bace9357b4602b709ea2a1025696e932caa10c1e5d672dabe03174a803cca4cf674cc6433905316a63033d8bc257ac3)
(br 69
(k 8 12 0x25c1f81fbfadc454cf5e887e5c7f33cf75b92c5e8975c87f33cf75bd4c8ca8e86a7e253094544657598a55051421fd195ecf62ec31ee2e59e2dc5c96ecf3dc2dd9e7be6c962e44659ebd19e7badf061091731944ca48cb3c5c5458bc05874b08e22abd4f92722abd5b89715717adc2f53e2cb2713f290b98aaf56e1bc185e96f3112e5bc945e96f27a982861a42416c6d44c54cf5ec9d875b13e2946d28d7227c5186d4bc54cf5e810946513278a8b967af58658c44c54689530133c948a2ca50b4927e4052986cb43f8a334436a1e891fe2a67af56f6b)
(br 165
(k 8 13 0x2dc15d7a5bc5c9f8b78be6c6290d5b99e59e0663c2b97caf19eb78bdac40efe13f55c94c5d52bd039652a98badcbe0ce9fc644066a3946d034e8ecb4594c5ece9327e09d80d148097b390af80a5217b29c1c262ec306927e4e1571fe5309081618a113d9a95951652935a85085d6757c062e3449fadd571098b88bc26066790922ed149cf455d274f87511c5f8bc063a4248492f22eb3c245eae6528917a34a5e23b651578bacf293de1218a5aa7c57b0e03612024265a0b716f5799a7ccecfe534f2665a83f96b295e84e71eb296749ca4f75bb461a1329f0beb39039e927a8b149385aa4e7f291674fc0412eb98184756a54522995eb3e324b)
(br 173
(k 8 12 0x33a1b27619260bd93b0c9f6716e24da20b768d9e1a2f5454ce2a4bc55d6e97987678ccfc454545155ea5e624c45e9a32508715cd55ec65270316722b53438671199fa06bf8b529426465229196aaf6ce8749893c342b8cebd6181a25ea662b53080c6515cb88cce43460a8cc06cf3f5b81a2b73f8b74988caa46a3dc939ee5bc55439717a2f45ec262a232b52de02471854f64e49da249c5264ec58cdfc2a30940421f0d84e15120af8ac045ec267a3dc404f7868931fe2ab768817a899391c5e8bd0da1c3f80fcfd26b78cd9d3e5b)
(k 7 11 0xa94342261b0108cae57b152522445188d332b90d0bd5cc544a50554c056f770c52329ca02b72fc9c12da2c056e187194359f670cf59d0e232244ae2ff470da1b47f258af978aaf48cb3d2f0310e5c99e131bf8bf7d06acf62aa15e88733c688ea0cf9cc9ecebd5783f92765e121a51d68c5427f659482fd964e31e5f99c049c9018ab3d6f17)))))
(br 128
(br 104
(k 7 12 0x49ab40fa9506935ab692b704a96eb61269f8dabc1ad3236c66ace6d96f494f8c536cb52dd264ccc90932dd6d5e430d619d5325266ab5266d052c23c6d9a9f5780b2931bd9c8aa2f6b0ee105adc9d0a8b19a4f44fb355e41446b36931b5ba24126b79f9b62dc649725ba1427e36af238b92dc1b6cd568cd5ba4e9e11d3c92c3355a23a8bccd5e5de369f0cd49b6cee97)
(br 98
(k 8 12 0x4353f0be57c5c1526d4553e49c1dd5f15b093f8c8498a98cd9cd75b0cfb3a7e0e567d9c678cf5697e2e4c41deef292ef1d05c6eb298699f270c0cce9a28a72c9d9f1725d2c334953b836e0e4e15a3ba4ece15436b244392e9f0974fcfd5214ca28a7610b520b976189521c8a92a60d0f734f9dc3c91582ab62f1b15798a2a498774b8b3a4a94a1498a3256a844c5155c9dd462a48bca46193f2d25b150fe4f80913bd9d17a2ab527311268c8a4c64bb88ea4f2f4556a5e360be573dc0bea2c5cca4b44bd3c9f8caa4499572b9ee4743e90c1453aaa5265f4bab67edb)
(br 92
(k 7 12 0x17e3a56c8b86adcdb22a46d6a0455425b9ed6c4a8ad22e6d12e7725d2c5092796a2e1a0ff1b27ea36db249a939a59b616f174d452cdb8bd5d0a12e611d48d88b36f020ff812378fa78dbb994c36cbe16e5f25cfe679dc22a7d9ac654207725673170970d57b54e5)
(br 86
(k 8 15 0x3b8d615f172ce2be2f1b5a90f46c244d2579422849a12a84c6c3bb6f2f176188b22f1b5bb54498973488940821c14bbc745bc938c8812b64650549d1436ad41deef338d9169f9f9ca1054fc9c9724e1a6526acfc0c32b6cf94c9ece2d6b79f9ac4a6b68aa7e8b8688ca0a466524159e5dd578ea5c9489325d2206e9312622a933bd9c475262ee10eca93cba5e8b1b6db3446c974f81d4b52b86b5b97c29f4b25a5c2cf6f8c95312e360a34295d169f9f80cd4fdde667727e1de6727054dae7e6b057939428b8685f2dcaf10aa4a2c9493f33e4e1de674b04aa24b3a7e931b8b85093e0d369057cbd152f1b23a8b8a113e85024a164a53d5715c19f658e9265a694bcfdb6c9)
(k 6 11 0x45d860be1cb3d8a8d75b0f22162f1b5b90d52d1b5ab54a691949652186893556a13f3f2970d57b341ab171331ae970d5788ba2ad52130d5b86d08735a5c3b875254da4bc3552c9)))))
(br 104
(br 134
(k 8 14 0x11740c2ba2ebd27e27ea18aadc49d0e1023fa84f75b8bd0bd8a944bf8871fcc53decea515e0f24295d7a894f8ab9595dc8ae0e4f7f06e49c529274fca6e2204a0c56736749855d27030894996f6735d6c0af44a4c5fd26975e85edacf71699fa4d6e27c22e6b4cd3a4a4f75b9b4d7aee5469a3dc4fccda313d2a333a6dfe4e2dc4bca919a9f5be8e528904fccc56b163a17b91949ee0a8cccf27b9de2e9725d2c3dd925e855cae4baf53e2af832076b0a5818a525c1e61e8914a7f5ec54f75ba2c294432caabd6e4e125adc0cad122214febd4b83392f2906d94c54296722724bed293a965215a4ed14529fe2abd056e4f570a09decf0394821ecf0314abd8aad42256a2448a9a55a12734da4a8a2b29097a7acf0952b1526db)
(br 140
(k 7 11 0x13d08528af41d4876481deb7255ea5c2dcea10356d359226b4513e27c8646cdb4b9fc4be9a4beca6d5ec541035ab6d5b23b3f36842af47727f4f4b9090b28ad34b6d266d13f13f0956965206db27d52976287f2b456a8a3fadc8dabc4c81a55adb4989324e2de921fd7b1b36d3e4300671dd5a695ab6d266d11b579691d43f875bf96ba7ddc81e5d5a13f1b5ba5e2b05)
(br 146
(k 8 13 0x2dcb50db81ae2a9b48bd04b94a4fe4d0acda886b2ce0b2b5abb6c2dece3584750eb56dcfc4fd6ea389fb3c6c49d3ecb8b73589fadd478dccd260a92d53e5b0575295312d5e19aa549857a92cd4fc6c55c3686956da552049cdead989a4895a815d26a92d53e27e81aa52edb62c142de2a7b8b4a1c59d8a295395ea4c2f45ec54a210ebd4492752a7c05a43d9d266b0973dd3e8bad8b4a7c9316749c0c147b3a952651cacc9d3e20b5351d2ec507f5e84f59353a6a53158d85a54a9312e5cc542ce672a42b9fd4a17fb2843a7a952e0fea54fb15b709)
(k 7 11 0x29651d35b4912728c911b24d4264af45b8c9a2d7c3255a4f4ad5289328e7f5eda62a04fcf55ec915f21eba43d1b1424f926db9ea944393e52c42da6a28794715a972969f50af58b0915a5e889089a8af55e27f155b8870bd8ad4c7badc9316e6bad8a8c76962b48aaf41fe2a7badd160a581b149f15a16522ea3c0c93155a9150a58a92458509a3a3b5162a4db705))))
(br 98
(br 140
(k 8 11 0xa914230c75b1ca51d2b64c6a24be5a10e12f0335d6c53606142ad143475ec6c4c972db8ab548e8a0a6b1525d322a52f47436e5f51302968b921ea986cc428d7256c96cc5524b532616a9834b46dcbc36e5f5b17aa0943150bd45cfea392d12d6d8df2e27c4b30c3f896d1d46dbc090316c6b12e4f94751b6ed73164c244f55a2bca213eaf1034fab4c208934a4a4c54656af5221475110398c54254ad98c240da9f40ad4545255184b46c35dad5e9164840e6a25cc3a4ab419a9f8195740d12b509106b989229da8af5325743489f3eda428e3a3351255ca34bd4446eb6a6d04126c32f5125acb2a3b0346d2e36cad9776dd8cc916b56cd62b4b4925b77124a64835d3c5f8ed467e9127e5ea064fd032066bad8819ae964fc24e4f6523a4f84fda52f036dcc55305)
(k 8 12 0x2d2aac26a69f212c320a27d038490519a7297a81c272e89181546133d1522a4b20c354c147297a81c251232449a0709569ac648a8b260a5244157b5327a82c0ca4aa72713f4714717b0f4983baa43baf5865a53f6784c6c525927284bc0c1858da8844854da52d5690c549be62c982852da45ce2a112648e2a5b4d4452840ed33dada842e4a13b8bda795d2f5133184b6c0890aead2fc5d4640c2fc5d2e49d2921e618c31929f3bd849890993a533d10354849c0d3f449034fd5abf894a244252661cf47b8426529333ab6ce6bad8c32e445dab0912e22e97b5986c912953512117bbc2416f84b26ef294b81dd876705115e49285929f1094f993039892e96038d8d4a488e5508c19eea35cc2450836ad53e294ad4b88a9ef171158499f2751b25b70d))
(k 8 13 0x7f4d451cfc12f1b25ad703146db099a08db40d92146db40dab0904fe96932241ee819f9169f1ee36822e972f2735b44b0d9a2a41841a52691948b5454d550b363205edac5ea2e2ad50ea1ac409428b94b36124b45786da7cee494a550b344a5124b929057a7e9637cc60a9d117b586f28240cff09458cd6dc542dd0345ed62ae8ba5db6cf648ad1436928c5692a40d4aa095b509fc36c45adc408865e3482852ebd4e88b2b645af434897ad86b1fd16b736e2a22cdb67b34e51338b9672ce6bad89728c15d46750a35b9fd1645c1fe2ea36d88bdac5086d4ba2d9e7bb55730d))))))
(br 128
(br 157
(br 173
(k 7 12 0x2428b27eab2321ce42db031642cf2eea62d3252ee7e11962aa44858a24292b156a432ac4558abb4f840a0b1906db4c942054249c85b68724266e7e15b216d8b6c8420b25ae89cc166a062da633059f85a99a5b26ac526aa190a7c29b6d0e26b0943c27ec582c949aa7f1913e26579316324f6d23149aab60b213bd5c5a48568a6a2d3872c30f9093915f57569c9c84278a623c3db747)
(br 197
(k 8 14 0x4243386929b3c6d862b6d9e0869316c36d8a235da1c8d8b2a16ab0869f0d5b5569a6953c3a96cf908c533c314f6bb09fb161667915315765b08caa58a68a4c9f99e49a844fe166794c859316788caa5ba16a9322abb6888d0f6711942e7e10b354d263142cf909b613392a7c5dd9cdb040a0aa91769f8ccfc9e95d4b6c21ab3d4b6972143d5c649674f5051189f266ab2149368867a2acd2ba11b05c2a9b6132667a625c52da6c264217ba697b67f4cbd86a98b092bb6190e4db747)
(k 8 13 0x8dc2cc3b3c63e525e57f096b052667e4e4242c5a856f4d82932ae48736cfb39dc4fd9e3564233f0e9712121d9e42c24267c3b3ece46442d3f3513542d3e4b59e18ac94bc844859e43b6eae0c518b350ad3bcb642cf24218b0b4cd6a42c90cccee9f0576bf7b18a9f9086783d43e4db747062b3cd518a9f9a89a8814b55f5087725a8156b3c3076542cceab2f69694ba490b5694d0c1abe3d8a9f9097b6dd9fa653)))
(br 150
(k 8 13 0x30526db02b47677608fec1841b15776710619d1662db7471b6bb9ee14690b3c678cf359dc90976035dae42cf3bd9cf7a5cfc4a4c1c792931e6ecd43bddcf65d85347bc36efab14cd590d3df1e9f9ac63c9f908a6a5cf79fe2d5625cf71776089e13d460bb9a52ead31818277bb92ead0eeb91de8ccd87b1933109d43b074655f765310e3048eb352e19a97a39ee29a3055a5c9dccd8c94d61a2b63a97bb9adb7332662eb335a68e29b0f20b69b381051d8d7773b92ead08cd1c368d20d26354a5d5ac919e495561ad7959c226ef4719e55a5d5a29ac9077bbca542cd027c43c686370b8fb0d36cea38971dc67840b3cee07b3bb3d2e55bbb164231449b041b4cf19eb9628ad23a4ccd78d60ddc21ea292642d3576870324d733336cf5698d628ad08342b172e970cd5c855bb8c133c67a1c1ad5a9742d1db71b)
(br 164
(br 80
(k 7 9 0x4642d70d90d2c4c58a48529668668a6b267b21a9c3c182d59a90f2ce6e97d376af459485155ac92ae52e1ac515a05b4d43582d590c2c8690fa680b5ab4d52e4251c6aa9b698accc16b94d158a141a6a0429ac143a3459d0e4ba8ec9669bb1b)
(k 8 13 0x438cd2ad52c10cd4f9922526eb049355843c54e55db442649a9a44aa150e46c28ab656cd2874f82466677518872042f867c650e931053d8cd19b5b67867a1d3221d927721e2cf318d88dcc63a08e7719a51e36cf949a552c5192324674f84c48dca6ce674090f3dc6d97d1a0471b42c4863687d6c6db3c2535b33e36486162430b25298c6ece673dc5586daac35a62c92f88eb6cc9be846cc73306b6d929134429ae7eab66a5cd246c6318a66a169f0cd2a4d18dd9cf74990b2363061edb22c6d835642c985866d9e36304bbdf464c3c8b10bbbebc85a3767d18ec8d8c514b90b26165307330c9585890ccc94893bbc3db645d6c6d98633cc31868d26681198a5cccbea1f0b17d43e162966936cc399ddc9088933e168dd9cc62a4c11cc99b0c19e692049219e693547a1b49fb3ccacd499aceead))
(br 171
(k 8 13 0x314ad20b211264a4252cd16ab456a7cef0f13e6d8376529a9429f18adb879550dd316d32905c94d0b1d135628c52853e255ab199f82b63a94cfc66e421ab3519e6dca4bba6b219fa852e3151d18b2925339086e9eb60d6cf56fa721135628f6449356ec3c5567a2c769948c1d564227c47454b3d8a6b27b5b8ccfcef0b14b5566a1dc14e962ee6ef367b1bbcdd2eb619ac52850e9f0569deb6284f64171285b6e1a10d336dbb4c2c26a9f30cee2b5b7059289a8cd4a47bdded22627b36e96a11925a87b2a58a568ad6d8bbead9b42d5bb4862c2eaa334312cdaeca42dac5ad98335a59de42304db34436ed2a597242c1ad5adb4ba14358306e369dd83756b55171ddda61618b211bb868677d182751b6cda59de3b33)
(br 178
(k 8 12 0x1474a451e4b53024b5b43e1cf7a9843aef1da5cfc4a696494d10ad60cd61e0ef77296b4ca67f0b13e12eb3ab49f89794b15b71b15d51c7762925a98b3d2c4846dd4c90d2f0e873de7e52c87d1ca5aee77121a590fa3a1e161521aece772cec13744a4db5693e1dc6d8ee8754b16369324a8a89ad4cb3d2e4210990d1c90a4b538784fecea6ca41833587c9462ace4f46ad368e5a67ea5c86160c594b3cc910e9f0b3ca42a50a84c958a093b3ca59adb1894259a2b54d0afddc60d2e8acd948a6b1484a96cd64c8636a1)
(k 8 12 0x31b4d12f5590d4c9c89ccd6323556b90d2c438cd4846680e47a3828e7b6aa7a4566b21a9c3c26a4d50d948a6b164277bb864886a7a8b6ac8452e7a3768b2926b25b383564adb1129e8c5a6935536f721a3c2c3d87b6d8299ec3d8d6db0c9ad94d33457e9ac9908add365277bb8a6c844961e534cd90b6e8f3308d2ae521ec876497730e874f82ef4da2b141deee516525554564b3642131a690b1de524a64ac5067d165233c9710a8764b35b71b))))))
(br 110
(br 140
(br 75
(k 6 9 0x33cab07b17b3917aad272264ab56d5d9e5ec5a6b703a3ceca28363f8a917b39282ad67a8f1b08ed5d47818a9153592af4b3c8a94a97b4fd470b)
(br 67
(k 8 12 0x9aa7f3b628b53dd6c474b69308e96e7e0f62dae41ee728ead606cf15627c5aa7413f21aa4b6c5ad8ab49881c8c1535b48cec819ed9e21fb718a3049aad4bd87a7c3173bac89ac76969ec0c4f8c15f589206c6624546b2818ecfe17572162769333c2f61f0b0590307acf27c05a9de6a4d57a9f85c3ee646c4996a5c89158c21c3d7b0b41d9c42d565e8bd318b1a1f0b46ece2749ab14b18b527abd87c2d3e13e55c5465e7b0b2b68db3e0747)
(k 8 12 0x59ca493d5ec2cb38628d53d4fcec8290633cc518619cc6b70313b336f63149ecd468a7b0b4f90533467de4172992e627af67a82cc416d52c58189c9390ad4e59f03c5ae73b0c349c6c8a8a9818bd68861ab4a90c39ea7cf2067af6e62f6073109387cd52b0bb399c076bd8d887cd5651874911da591b21fb74fe7abd858adca424cf6c515b919390cd49866ad9db3c13fc1e2c13f83c5cf54b3c93f48c2a58b354a89fe2d470bab8cf42c9d8ce33d228789321f0b4f82c4a52627256ced9e12679087c0e6295858ec4ed1b4982d526ad678619264f9e443e622aebac3e6a9585dcece77)))
(br 134
(k 7 12 0xc196e4b5b1ee45d4c1eeab94d2c8a915a9c3c4984542f4c52dc3d3f5b4383153f5b062a7eb677abc8cab9ee20b5b082b053f4b020652cd4153e20ac1a5d5c336f6a5a5cf6296973dd57331065463a72821d068e9cb295c84ba54b3a1d8227c4fece873dda30b)
(br 146
(k 8 12 0x14905b4ed1b62843aba715ec14e508da1ccd679395e88db3d0b8182865228e62bd8a9cab921642d0e3159a116bd1675ea1c46b362a13ec513e4ee6a1dc895eca60ac112682843a4d7a24c49c14112875ec553e10e9319a5ec5449c1556d118219ab96784ed3f050b6498d2a5216d5629ca23693149449263349da168755b04b96895720a19e87c3acf1b066b3c3cc2f16adcee0621e55898d6eaf232ae4988728d9e0cf7ba3ceca98346a65d16750a1e7a33d0f087c3acf6982c6c51d2221e41891284a5b9a1ece35ea8a4459e1ea3a84b3b467a7bc2d7b09)
(k 8 14 0x267590712457a33e071d09f5ea825063b291261d4b519a9aa0aab093a49719caf62a2f45ec2c40d567f17a1dc85a1d6a938eb44a0a1e1035c8a8a4449b457b0b8e8b3b44e59484cb14d102463acf5c91d12ea562c0c5950354d4224da219f1d1518ec2d22bd8dc249d8d118a99b064655cabd45493942a2baad526d116a25abd2a58a2ea9c8a9a8c0c549e41dc2cdcd5287679eeb912a42c7721687498a920a9f62b063a24c3bace8703ba4d7a9506155855a4d7b0507ba0499818a31fc0ab592b4f2cf5eae420aab3f9052d42ce733b90b43af526d18a84a90e930a5206ab3f8a0c0d9eb90ab8593d1a28721e13e731d9dd2622b0b48d1b67af41de468da06728b3a8e43d4705c2ca3a1e42c54e0a9ed6d3e5b5eb161331))))
(br 134
(br 104
(k 8 14 0x2636b90d9c25321ad921243690db9493990d6d0f573dc55d0e2ef5b1875eaeea681c3c3595b4f855d6d2e7b89495bacaf485885d5d3a2b70b52a4c5d88385a7c2f576819211ad5785aad0f3f13e0bd4f862af5775b1ad0e32464da462a445e91555e5d5b4b84fc7735c2c10ebd358218b69f0e277adb16af2308e866614c6db2ad7a1b64151555af4909721ec9f06dab45a9b69f1da4eb677bb9ee2165d88d2e57342c94d6d573f0498deb6db0c603db14bb2dd6e4a56d069f3dc52cc6337256da5c2e69f85898a43731726b6d8649ec18236ab5b69306960862aa421ad4f6314b69fad9deaf33)
(br 98
(k 8 12 0xbface476ae59e632139428292aef534f8c33593d09f6ad9d76093add5c13f21adddc96b0e354bb0d9d064a94d5eb6876dc3c988b1c66b63dcad9ec7baeea656c3dec2b59ac2ced543aee962b6a5c846098d90c64e585cfc96a4a36c496af051576aae43dec2a58a98dbafcb6eec9989771696d91da5d5c1256d893adb04a9abc16522a64b6bf8d2a6afa5b61169b088edc4b4ab765a5d5cf70bd2852e23acd3bdde433309fad8d642c2962dc153f5b09fb260a52d414b5036a9aeae13f5b2ecad8ada7d9a52c092aa666772665b4fd6e0b57438530ee858770eec9ad9ec2e5922b45c890a12d548af43b85f2457ac931875679ad2f23)
(k 8 13 0x2165a90b8a82730b33ceec312233cf2bd9084999e5dc855222b2384b54252db3b8a915b6792ec19f855a5e4609750c84415b606949b6eae4bb0666cd055c5492a4333055c8d9e36e6685d2467a12bd1b6a14b86a8ea5eddc4cdb6217671aa82ddc77490db67a16950d63190bb3899b6d0babc94eec9094c854b919ca099ae26931a5c4b90ebd36c4cd2e3a9eeab11d8c8439eea61922af0e90a5c474631a4d643d5e462b64e5216d9dc5586094c324a6a123a776dd5e66cf668bb19e206cf3d8855dcfc4bab62075b22d9e5dc8c4b8bbab9ef332ae14c5255a50b0eee4853f23290d5d0e0c667e3485083318ad2428367d5cdb8cf41ddd2e7bc2daab9)))
(br 104
(br 140
(k 7 11 0x6b09f9da175b18a91a2bd319c8109f156ad85c74339155697127b3b62b2491aca24d3e27d8a27633d1c10d3e875d82f8ee3050e9301b4e67749ab4909479eaac3b90f4567a9f85af44eeae43a362ac59467559fc46ecea3a4e2a2f45eb6ca917a93126a385ea1c77ada7d8b05)
(k 8 12 0x9ab1a256ce9e9ca042cf55256b2456953ae8adced299ea958a1dd532464a6fa3152950cd4879478595b94827eee7725e373d095b3885df67b155ec244fd4905e9f6b65ae9315449ee1dcbd13bab84acee8e17a871deb69f628873dc31b4d546428ecccab95b3b056e7677abc8d270506097a9f0b55eaac9d90e8d8ad15a9ab348ea1c43d1e66930a93b8a55e836ab4bd1678d90ea5498289dcab96c16d6b3b152db28f1b4fb160a0b9a8493c6d8c8e942498670cf73addec2ed0e10ebba98c59069f0ef57067add1e170f0d64f8529395ea4cce4547f56c2a58b974b89e89708d4999f3abd27b49a3c6c22aab3586b062c16b687c390babc8c127673b92e2acbb0875db242f57685e16e61b65a52133b8540d0f8721757adcee1325))
(br 140
(br 98
(k 8 12 0x2843eab49da7c5d9212e4908a3486c29aa8616bd27a2b56125c4cac29ad1e430323a25c6d952cf135ada7d3227a914c44ecee1533d5093b9687718c4f52531c2c9f5ec8421c4ef2747988a12a4771421a676876790b28c5eaa52edb64852d7b3105ecc6170f0819aeae0ad9ac0d2f23147176bd2b5bb1a82a66b31348db2b4bdc3cedab0906da5e06474246534956e96043a7eb67b27e4fc3555b034b87b1499fddca590915b03add5cee6b91804390dfc43d5eb6a3a7c51c934f89f549ecb384f8569cdab21a3b6e762b4a913e186bd4be1d7715549d9ca4929ae99362d4190d1e3705)
(k 7 10 0x13b2849d8cf3bab4334ad9d84ccee6a8b09ab3c67a2e765dc9fcf56715a9fa1f2185af4908993394731aa3ab59e4f4a395b214bc0c23acf12590c2d7a50410333a64819d6828eb3d9a40c36e8e42aec8185eb34609b456d5b219db3c28d0e48490a2c90c0d2e4d44f5b46da97393bc2dab09))
(k 8 14 0xa0a438d0b990d844ecad9095d5449d8a3ea6b7219a8b8a8213b5485b8d586436909dc86c24ce6b5909dcd53e4d5b729608db25b2111b5ea5a5a91b2b73b90d859305394262adaf6e65eebe57d5708f471764f6b64f4bbb38c3d6e8f53147988909b69316798af5ab0b878a993f5b0f685a5c26b650a935c16b7579186d8cc2f5526328a23b8f14290d4e7a06b5e98d0327adb4be1c4f89f24cce2ed0f672caa48adc157b478d8bd99c85d5cc9af74710b25eae36e8e13e770b6319c34999c3b85a6429f3394ecf8b0bd192db2ed0e244c92ec7715267b3967242dba3dcc90857d73398a7216d8db1b69709f36ed22d29f90a1f0e27cdbabd6e7709)))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x8010a000000000000000000000000000, 0x20840280200000000000000000000000000) :=
  (k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x18001a000020000000000000000000000, 0x20840380200000000000000000000000000) :=
  (br 134
(k 7 12 0x3142b677abc94a3cac42525a383ba9c55cfe336c4d5ede13628d692fe1c23d5e8f730abc24e628e73b496d337275397846d8c3c9114eb141d4c534a92cd9bcb4514755453a544a8a74b7aae25c9d2c279b4879276ef2d628a8abc92de44158113a6306f4e9e65b690a113a6996d259b33)
(k 8 14 0x4b49f996a90c3e14bdcde724e58d28e7e14ea3dcca9aeead99b34baa8a5865a2a40ef5751e767f27ecb136958979deb62e695d1c96a9c775182365e774bb14c3828a86ae54e5a28ea308f579f85b0ef6301dec7673fe344685ea327b579d8cf9fc51a9d4795b364b0914e679a2145a6cfc99929a2a7426d730ef374ad3b2d6292b1739ea4a0f6aea9e573f0a75de8a9588d254c08775852b3cd64a992ccc3c9059c8a2914750a792cad532d66c4458c3995e2c6c76766892b361219a62a6b470b1a34a36288d66d9e5a08d9d8a72ce29e8ea396b1428e4aa28a14245151b2d5392da3b365629b390537267f149165c3d1ee69da8d8a525692e231692a366cb65e0a32fdcc47046c249162849a441ecb9a126346a8d9aa7109093b9ac72d629051d4234da65cde2c4e64bceb8566a5e7f19))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 105) (hq (106, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 107) (hq (108, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 116) (hq (117, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide)))) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 128) (hq (129, 0) (by decide)))) (redAt (p := 89) (hq (90, 0) (by decide)))) (redAt (p := 112) (hq (113, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1.result

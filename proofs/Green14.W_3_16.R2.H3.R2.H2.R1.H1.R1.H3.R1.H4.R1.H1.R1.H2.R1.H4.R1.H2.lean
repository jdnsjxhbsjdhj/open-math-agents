import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H4.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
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
lemma pow_dbl (n : Nat) : 2 ^ (360 * 2 ^ (n + 1)) = 2 ^ (360 * 2 ^ n) * 2 ^ (360 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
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
private lemma one_lt_two_pow_n (n : Nat) (hn : 0 < n) : 1 < 2 ^ n := Nat.one_lt_two_pow (Nat.ne_of_gt hn)
private lemma one_lt_two_pow_360 : 1 < 2 ^ 360 := one_lt_two_pow_n 360 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_360 : 2 ^ 238 < 2 ^ 360 := two_pow_lt_n 238 360 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 360 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 360 n = 360 * 2 ^ n := by
  change 360 <<< n = 360 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 360) : tiles n m < 2 ^ (360 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (360 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 360 * (2 ^ n * 2) = 360 * 2 ^ n + 360 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 360) (hj : j < 2 ^ n) (hx : x < 360) :
    Bit (tiles n m) (360 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 360 * j + x < 360 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 360 * 2 ^ n ≤ 360 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (360 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 360 * j + x - 360 * 2 ^ n = 360 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (360 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 360 → ¬ AtBit j m x
lemma low_lt_360 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 360 := by
  change (1 <<< N) - 1 < 2 ^ 360
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  exact lt_trans (lt_of_lt_of_le h0 h1) two_pow_238_lt_360
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_360 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (360 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 122)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 360 * j + x - k = 360 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 360 * (j' + 1) + x - k = 360 * j' + (360 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (360 + x - k) (by omega) (by omega) (by omega) hb)
-- Shift by only one common difference at a time. With 122 bits of
-- padding, the adjacent pair and the projected cell stay in one lane.
def force3 (_M d r : Nat) : Nat :=
  let right := Nat.shiftRight r d
  let left := Nat.shiftLeft r d
  Nat.lor (Nat.lor (Nat.shiftRight (Nat.land r right) d) (Nat.land left right))
    (Nat.shiftLeft (Nat.land r left) d)
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 122)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) h1
      obtain ⟨hr1, hb⟩ := bit_and.mp hpair
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx1 hd' hmr hb
      rw [show x + d + d = x + 2 * d by omega] at hx2 hr2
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
    · obtain ⟨ha, hb⟩ := bit_and.mp h2
      obtain ⟨hdx, hr0⟩ := rawL_at hN hj hx hd' hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      rw [show x + d = x - d + 2 * d by omega] at hx2 hr2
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
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr1, hb⟩ := bit_and.mp hpair
    obtain ⟨hdx', hr0⟩ := rawL_at hN hj (by omega) hd' hmr hb
    rw [show x - d - d = x - 2 * d by omega] at hr0
    have hx1 : x - d < N := by omega
    rw [show x - d = x - 2 * d + d by omega] at hx1 hr1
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (8 * d) (tiles g (low N)))) := by
  intro x hx h
  obtain ⟨hx7, h8⟩ := shR1_at hN hj hx (by omega) (masked_shR1 hN) h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx7 (by omega) (masked_M N g hN) h8
  rw [show x + 7 * d + 8 * d = x + 15 * d by omega] at hx1
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 122) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 122) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (7 * d) (shR1 M (8 * d) M)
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
def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (360 * 2 ^ g) ∧ s.2 < 2 ^ (360 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (360 * 2 ^ n) := tiles_bound n one_lt_two_pow_360
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (360 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (360 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (360 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (360 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (360 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (360 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (360 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (360 * 2 ^ n)) * 2 ^ (360 * 2 ^ n) := by
  set S := 360 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_360)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_two_pow_360
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 360) (hx : x < 2 ^ (360 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 360 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (360 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 360 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 360 * j := Nat.mul_le_mul_left 360 (by omega)
      have hle : S ≤ 360 * j + y := by omega
      have hle2 : S ≤ 360 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + y - S = 360 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 360 * j + z - S = 360 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (360 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (360 * 2 ^ g) := tiles_bound g (low_lt_360 hN)
  have hx : x < 2 ^ (360 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 360 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (360 * 2 ^ g)) (h2lt : s.2 < 2 ^ (360 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 360 * 2 ^ g
  have hoff : Nat.shiftLeft 360 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g)) < 2 ^ (360 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 360 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 360 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 360 * k := Nat.mul_le_mul_left 360 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 360 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 360 * k + x - off = 360 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 360 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 360 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 360 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (360 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 360 * (j + 2 ^ g) + x - off = 360 * j + x by rw [Nat.mul_add]; omega]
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

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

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
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 360 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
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
      let p := splitCell code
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
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 360 * j + x < 360 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 360 * l.size ≤ 360 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 360 * (l.size + j) + x - 360 * l.size = 360 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (360 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (360 * off))) (360 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 360 * (k + off) - 360 * off = 360 * k by rw [Nat.mul_add]; omega]
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      -- A full block already has its lanes in consecutive order.
      match Nat.beq a (tiles (g + 1) 1) with
      | true => ⟨Nat.shiftLeft 1 (g + 1), s.1, s.2⟩
      | false =>
        let off := Nat.shiftLeft 360 g
        let keep := low off
        let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
        let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
        ⟨Nat.add l.count r.count, joinBits (Nat.mul 360 l.count) l.red r.red,
          joinBits (Nat.mul 360 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (360 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 360 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 360 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    cases hfull : Nat.beq a (tiles (g + 1) 1)
    case true =>
      refine ⟨j, ?_, hr, hb⟩
      change j < (1 : Nat) <<< (g + 1)
      simpa only [Nat.shiftLeft_eq, one_mul] using hj
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (360*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (360*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (360*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 360*k+x < 360*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 360*j' + x + off = 360*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (360*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (360*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 360*l.count ≤ 360*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (360*(l.count+k)+x-360*l.count) at hc
          rwa [show 360*(l.count+k)+x-360*l.count = 360*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 360 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (360*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 360))⟩
  exact (tile_bit g one_lt_two_pow_360 hj (by decide : 0 < 360)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (360 * j)) : Bit (unresolved a s) (360 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (360 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (360 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (360 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_360 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 360 g')))
        (splitLanes g' (tiles g' (low 238)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (360 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (360 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 0 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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
    (hk : rejectFast g h c s = true := by decide +kernel) : ClosedState 0 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1 : ClosedState 0 238 (0x100001404000000000000000000000000000, 0x104511c4109400400000000000000000000000) :=
(br 131
(br 99
(br 97 (k 7 17 0x1252149729c3e867a76671545da726bcb49d99eaf15d2295e9d81da49027997a9452922a1965acab45289791f65614555d4f21152f9aa4a4d575494bab92ac0bba4a1b3b3e52f54c33e7297c8c38ac73342d4a9a843ca231a9535495721dcaf15e48a152556a8c23c91234d7928855d45cc955b3d15a9c8af1033b33ce1978812b4b91c4bab5) (br 133 (k 6 12 0x13f352ecad12a47d2d4bd8d4f92d0c69f19ec6254bf5d91f56bac5d95a25e99a7d372ecad75a9452865cbc8f2fd3f5d9432971f56cec5293d5352f4dd3ee1) (k 8 16 0x4e44f95a951aef709f35ee635caba92e1ae9020dea52ac9f2e55aa315e9d846b5d39565565b8af12a91569321eeab204b724d6a2bda2cb0a34f9068788ba5f3f25e8bd8c2c8ceb1adb391335aa0c9aa5f0f70891ce50f9381eec69115e5b9644099c2c8a53587e4bce676e319e2541c4a9baa348b4b44d2862dd8a6924d4a294fa4892324c4991a67ced7245c48d4a54a4cab6baec24d935cd6350cabaf9272fd35a989511ebfa3e579ed4b4f43da7a6312a9e9bc2555a4fd76b70af4aaac58d8f5dd533d8debf9d93b5355f1066b95a99384b1aa6264e199a7c58ebe2c66b977955dd59a69329da4c5e48f4f97656ade5e4b42b4d7b9b06495934eec6a9a674b26e9a93b96a664cc7320e96952764ed4947e969f8e39694999cbe2eeb)))
(br 104 (br 117 (k 7 14 0x4f932af29c51aac7990e2a67b97a1625e8547d3e55afc9ca7e8587d2ea9ca565a27295274a9a495e275392a4ad59525255261473515e95595255595942c56a4a9326a92ced1abb26a2b50e21646a144f9dc9326aaf5184e92e43cb4a6a72478a23a90e9310ea1d2443cec43b32a6abe5e25d3f2bc1650a57a7434ae57ec31865797e5d565bc88d2661a2be3ecb) (k 8 16 0x5fae4a72ad4f16e55c4c91051d5cee499374bd2d496269daec5b97e43d392933355d0a4ccee294d24cd572ec9d96b0c4ecab61c9c578753cc59898b2a935958d27276b1a4e1ad9c8796e5794f4314a7d16723a4b135c8469523e92b132e5761f4810d445155354942455e3896e8523492ae489a9586e30aba770f48cab0ab9daed1b5c85dcecab28d1b48d5e07b23d3a558935195f3b276ba94b6d61827d252a57655ae4af266c346e9e2ca4aa4b393ce4ecf1652b2a54957224a96aecaf266b789a4ef714626697dcd7f5b62628d869383add44e52748d96f230cba963b2aa29cc9e1a48d3b49e3ecb)) (br 139 (k 7 18 0x9692d89aec339e615ea7ce54e4e556254812e4a95d83b952af15ea748bac7595e919e65589348d3f4cc9b3acab6296a0723d9253695e5a89354916eb20c9b2ac96a66f35b8a7ac69fced3548c3b91739276a4ccc49a267596199cb576d71d65b9134ed76e31264d95635ce125d13226bb2bde6bf09350cc3b3296ccca791f235d9c6cf) (br 124 (k 8 17 0x2fc4fc4b9478365c93a7e579d926a393ba985ed5796a1e9fcec49ac651d2d7627a58b0c992ae66146b924c9b0af4be96a8a66bb30e4625e9324699cec93a5eaf18a5796e8589b5c2e67626692a74a96b95e314b54cd864ecb930d278db3c3a8af24e269da4e276aca674715eafd8c9996a9f61857a7f3b0b54793e57b0d7649d9ee3135a6ac2c2aea1ae35a464a14d48d9448b03255689b4352a0b129cca9a8ea42a44694c8bcced1f53ca6c4d6a1639526aa8e0458d658acb) (br 134 (br 101 (k 7 18 0x1e49f1a4810708aa308d6eab08ab2ec55194e29cb4a0ea71c294d5650a302854d6ca9d0a73dd8a1864fb155e5d956911c2579d64e64e9526a2adc248a642729d6543d2726d204cac29a56144aba84ed35392289d244bb4a95153448ce58ab10d728e6bcfca392b6b2eeda24f6b4fcbbca85da04aa27e5d9dc81255224d55d54702b5) (k 8 17 0xa326c24c8f9da66eb266f30873cc5355d5461e9cadcab7589aa3e93bad33146a3c6ca8c8dae266d749d0b7b848ced6326aa8d6455bad2771b142dcab759ee296a89ee5454999bcc2bd471b08d92f3b51962eb6bae449a7624caf759c67b866c63a78be4ce1e9f93397cec3b8f75726697a46932bdaebb093294872e4af9d8af7093349d39266859773b2669ca142ae764ede64fa171f1e6af7584bcec9ca5ef32edae135565e6d749deebf25ea79ae25ebb27357546764eca33866655a4e54527919277184995ea33de36cf0932bd46ac8af24d622cab92c57e28d5927f2f2ea5aac4ee2d49d2c8af2146294a5d562773189314a5ad24af4f8850d242926b5234913145fa5ea52c502c3)) (br 84 (k 7 11 0x24b3b14a5a8852bf2a4be4aeb3dc27b32b6aae99a464bcb55db5c4eeea49ce34ee4a27725228695c56a4ab3c4cd9e2ee4daa6cf38e763dcb7a79334bc46a5ef3267230ee2c5564d9771b6b88fafcc54cd1b75cd416e62bacab0b15590f1b25ebb6b88f95e97bad7e7b9c73f) (k 8 15 0x6598b3b16262d64910a3719ee24caf48d9e264c5658b54bccb5fb845893a12444ae36103cb871e438fb39629224e5612d49d2c4911c5761769cb151f65bac6199671a963ace3b593352c57c4e8e0bf759ee71cb44b976cb0d74892aaf97830dd67bcb51f186cb858267596797eb91962e6b25658a5ab0c7196e5f9861e699b151f65b8432e66a5a46d71625a92d2bc9d6197e65bae6a15e7b8849c98c5f8b1358bf3ea3e790e33150bab8c52e4d75797928e9ca7492ab4baa6a58b5cac926c5658e38fcfea63acab2ec9312f758fac332cd70550ea9ca75720cf47a3eb93c8b223c79449025651a4a9625acd6929f)))))))
(br 124
(br 101 (k 7 16 0x13f23cbb7b9c62154d2ed8e38d9e915a8b5123655698b31098976cf34e368f8db33d2f47d1b7babc6d8ad1a6bb5b8b6ad5855d5654957e2442cd5a5da570b15a95aac99a4ab710e5bd1def1317e8d92267a46c312299932b2889aea9136e4a534750b8a9b13605232510a92d955a224b162862ac6462bcad3163ed7) (br 141 (k 7 13 0x2bd1325cb32dd0b43c43ca72ddb6bb17695b1438c8f2dc55e8e95c4e4e8593b87b0c5d8bb49db6f712d9895ea3a4e2ed2b4c5276d82464e5cd1cc34c52b7191f87b3c16262c9cc34ee8e5da5689a16d3) (br 146 (k 7 16 0x24e5c8a5937b2a92a1a76d34ac52697236bc5cdb1334ed3d276abd344ee67656b9339795727ad39389db5c8f2cd4d1a73d5957e2c2b4a9aceb1e55d26c0acad72bd276193f595272cb177193349db7131334dc96cad8118b230c542d8dae579434cd2b9391748c599a25696e85246932be26f7) (k 8 14 0x1132629da26bb227472268bb5c6da167bc3c1755793ab93a8ca5752d5292a3dccf5aa6451d0f5298a5aa1467891b5d634c5277ba16718d743c934ee262c657a6293bdd0f2630b2771397889a4c699c6858bf34e272fa6a8c8b9766ba1e85a2644cf742c71a16af9869f15e61aed0f07b2acbb89a3ed7ab871abc855244f976879af57b09172ac4290b38e5a8fd1d71164d718663a3e67a170f2ee8612d4c6ca6532a4ca62ac952b5065655129896ac5062b5cd22d66285a6adc5792f50ca6a168fa86bf6d8bb6890f23ea490a57bdd8e16587a174d6194d2dcc094d27572619d42272f50ebaa5043cca935251f2168657485a6d95aead))))
(br 133
(br 101 (k 7 14 0xc72fc4acdb7b92f639534d66e2d54d2ca534755a98af74dc9faba8dcbc9f23663c7d233105696b2112b3f18b2b1665bb45ee9793e1a6875fc4c2b52e69a3651c9f2acb32ed8e2c57ee116a13f5aa5d7e51922c3) (br 141 (k 6 12 0xad34c75a9e51e5e9fa3eb7090accd17589fbacd19d9c25d89f9a33b24d656193f30cd1385c647db70f2622edc2f7) (br 121 (k 8 18 0x1134c5ee8fa1eb338c43d4a43a564cc2caa53165af752c879894947d3b4b54b2430f21ea37089dcdd2d13590a1a96c7c90cbdd60a928deeb1a5f2d3ad3b89afc988f74de264dd3b4b5d662adc7ba6614a3a96a49d253b47d7eb91ee4b54e24d3b8796e092a695a49d24254c54d4eaa8cb487b5e97ced7ebb096aca57c8f63d4f989729abdc75c7c9a90a52a770f5988fbad0f13a49972a4bdc23f314ed4a9a8a7759363dd72a35f9c63dd131525591b491ee5fa4d2d4ed7643d1f226a92ed6ed11375fa3e12d47d655f95a5597662a966225a8fafcc545c86a6a8baddd604d24c955293258afdc2d31a2598a5d252d4ed7e5252d4ee5e1212ccd1a49a4525a290a161ec3) (k 8 21 0x6396b572ea1c259dd50a1a73751d234ad4b490b953ce19bd953118e87cec176eb38e7643c9da7b214d69221f37b28b92949b30d313ad6327698d1cbb968c514a61a8ed30eb27e6e59a8ec713e9bb8c96a6af7aba3eb715f7b8fe126f75fa9e87a3e2ecc331d0f21eeb38d6e2fd1f3acdb31c87add323ac574b55256575c7c932aea4bdd5b4310fb294730ce144e5a3854fa4a3e5942ed2b52cec4b57e9d98ec30a52c57e6198ee117e1a5314ed6f13699131469f91f63d8c11e5cb1ec629d46911c261a6269a27474ac70c3dc62fca3051afd172dc9b44d9b9692616e8be2d4fa4aae8f92145cc7c6a7c58d8e8f94691042acb7f50e929daaeb19268fab450d8e5faeca4926aba770f7592d2ecc52dc5d9a6e158d4f4c5ef2f))))
(br 135
(br 143
(k 7 14 0xe12bd2750d215753d0c4ded6b36de636d2ba7a3617ef37091b236db6b84dd435f95e2fd8af3236db75cd46b98e6d99e2cc5dceecb92e56d595ae6ebf344c57982fcadb6bcc7b5b85bbccc728cd71aeeba194b18b3d59436cf3a9abf358dcec2fcd133de633cbf5988b4e56b52d1b7198917ecdce51b6d98f47)
(br 87
(br 154 (k 8 16 0x695343519e71974799c69914d5c5d6a7c94619a26b98e6d8db2cd5930cf36786d9ae8f2b270adab71ed7613ae130dc765286979e646cf3a694f928e32b270d0cab94e5dd3ecbbf09d6955db2ed435e365b9e65c4f3928c750ce33cd322c4b1a6e5993268dd5a52d49c93292a76cbab1a2b89621aa9a38cf34ca4a16a4e976e131292e0470d656db2e8453f7a53f522d49d7098f29e9daaf63c08f32dd61acada19f1b2dd2f172f319e79c9479a667b97062b5e36f70e345c6dafd3750dc24de763cd434ee9f47) (br 157 (k 6 14 0x18a5cbac9b1aeb344cbb3441767b56dd689afc2eda259b0c5197661b3cc71865893d595518d8b29876d9c93d56539488535219bb2eada269ea465edb05fce51b86a92166bf33e422ccbf33db6f3) (k 8 23 0xa7ce52729205dadea631926db2ccc349461c6ce311b2ddb7139b995525575b64236d3d44cf39391353d0d2ccc7a196d2aea4cf5519f93f31c6196e5c97662baca99768db5cabd3d279cd342de6e9fa7a51a4279d6492a728d89f61830d212e4d18da93374f5274e43e9273dc95b638d436391336dee38cb32ecc346d9e4950d4e462c9de74714ac296a21aa5b2875946e31c73735c4a9a3131c25c9d693a866ba27c532858dae479365fab689b6c67aa44c9ee67b449f15b23db6c73d8db31ca9344799326918e619a285227d50c5a6a722a4d131e7bb910d665212a69a9c8d19ea4bab15d4e54d496f39d1a25498a6395986d952246ceb30d2744cd7ab85191ee32ecf73cd1b35d4f2f12f35ec6498a9926b72e4d1759665da8629eb69d739484709d72f49de717)))
(br 157
(br 121 (k 7 11 0x13525c872dc1029721d6623c695d8a55d5355bb443451e1ad66c316ec518a2dca92e4c3315364193716e5d94633e2d5b5989e9a686cf2c64e4a94bcd148535ab975275512a3650ad4eaa2b1d4c59b0eda1a29aa5c852a4bab4ab2d44a99e45999cf6bf) (k 8 18 0x1132cc28daec526c08b51c34a94fcb38d926166a9a6e50ee6287731f9432ce3656b5dd64853f89adc14ab296a54ab454966a309d24e1a4595256adc2a48b90a7e28d33869671b6baecd122699a5e5d8a308b60cb33593fad8aeb70ae5da1dd6bf17e654b5314a6a05794f45a963356b82ddae9ba36a1a2e1a35cad25e562dc8f2b5662fda2c3052a6ac35190a59890a94c356932c717e4898e689ad5944acb3a49532c64254d355a35d5b4ad792cc2d48b545ae4daf24796739518d726d5b29eadb5ebf2cc2b845b2885619634d5b8b52c69f995750794fdae9ba269121b2b97890a94b12b4226daa9126c30b51a5aeb916f5b921594955691e3e95249aecd18db6c6b8345366baecbf1ae99b6cb35b897a36db16a4a94ab34c8c736d1b25e8d96d46cf))
(br 73
(k 7 13 0x11f2f2b4b719e5fbcd811c63ccb767d5c303252ef39719ee11f396d8db8d89ca6abf315e6e12b254d597195936e5e67b0cc08c7605572ccacadabb959394be661733da56c79bb20eeea4cbd252caa9a93396db5c1d4854f5214e5255b881978f32dc8b9e697acb956058a2cac0aecb56d88f28d1b2dd2f61bac5f9862565e35db6c0897b6eca36de713)
(br 66 (br 171 (k 6 12 0xeb3142a73749d394bdd695afc27ab6a8ed127c9ba86a3a72b379b0c49ceb5f9662cd8668b8c2de26f7166166a4d3586d7) (br 185 (k 6 10 0x2cc2934d4bd6ed71518694d51d2fa4b0c274a32b49136ceb619133dd6ed10e130dc6959662cdae36deec7) (br 192 (k 4 9 0x2b29ea4e90bcd6145c95a7e38513a3c951b) (br 199 (k 6 12 0x4cc759c3251c2ad1d69398662bcc9ca864bd635b6929eaa2af879cbd334f6b2122db43471b1e9a1b6e15652744e8e36ce32cceb35e2f65) (br 206 (k 6 11 0x5453908698f37495494e6cb4d0a4cdeca99a9b591514e5a2868d71b7273ae932f1e636dc26b9d717) (k 8 17 0x31ab7c5c295c32f51cb3a865b9666b98a61d342d6ea52c3451d2f1072aaccf44dd274cde6b0a736d26e8da4e99b4a9eaa29c8b736cc738470d250d97861cdd4b525334f44c8c3798ca539232fac87098648b6c97a4f0d31d49292639c3432db3d4e69a3cc6da36e11a2b398b131b679b0e8e29e68b6c6898ae32cca1b5c629a2eb8bd948ba8e2b49d256a527f955669a869599e89ea66f358539b69514f53914f44e6e50e4e9ea734d56463a9286cbc30ec6a8a366d9ef471c6599ae75c5ecbc72b2a6b0ab8a1a53cd73ae2e53cb335ceb15b4ad4ab6d35590d73d94e95cbc61d1e93b91e6af98697a8e256bf31cc530d71a6a1a25f955667a3cd614e6da4cda55453d4e430db6639c2a4a1b2f1324cd2730de75910d29a922ccc7a1927d2ae29ea734d186899c24898e7bd1c639ee6da9e599ae75c5ecbab)))))) (br 59 (k 8 20 0x1332cc25f53a6a8ea315151ea6598b331ccfada66b71c699a3c4cca9a795b7593370a4ef32b68da9e166f38996e93852ab6a79c2f32cc79c4d2b5f88bd3d27628b313292889a7d4679afcc571889afcc57b9132cdae3ccb74ace135d9f5726aa993799a5644c5f98a37d4d5f2dd1724293a729abccf722659b5c709aecfabe7495a66718e149de6176ad96695afc79c4ce149c49de692a36e317ef7314cf226d7abe3c4d5274cde652517929478de04a3a9a2675938d27978eb564e149ccf7991349cc518aeb3dcd713526d3d79a56709aecfabdcc7989d708a9ab6bf344c5758b34cdae12270adac0bac4dd3d75d654f49cd7aba2765) (k 7 14 0x70a5ee33dc97bacdb4cc166d72ec195165db14c375a666898e679ee4bcb307abac95b6b7186166b916ea518693ac52e166c336c53d6d9c8922e85db1afccf3dd6a53cc3384314f221b0eeb5d89ad64eb49d52f3)))))))
(br 137 (br 121 (k 8 18 0x1d75f23d4f1214aeaeb1a962572d55ccb75afc4852babadea58fe45a469f15e13157c855327d96549726293150d6768a572715736d2b5fcbc4c4b5aba6e18a8511693b2c97a4c6197eb7cb53b958528af5ab0b570af5aa7a92d1c2d59661c9e423ac659732746db6d715122cbb35ccb2de5a8da62137a9a8e49afc5a92a92b2e421224592e13e9125ea6b31535f926a317ea92b4b92ae49adcbb32c65d1d23688262bf2ead1428bf3bd5c534c54c5595f9ae175a9a4ab34c5a32d32e56f70af92ac2aca6ea3a56314b93464eaea4226e95d2d262ca62cc44c4c57bcad274beae17e5d9a262d2c68c9c2eea5a6a4f570d131573b2ade16152d956f56d95a6d4c5f9a32f18b3114b6294d52d7e68d3c75cde5b17) (k 7 13 0x13f5f13e59ae2aea7eb712b4fc92a3677ab85753f68a56872acd76589ec85675755f4715a8d9652d4ab65a8e4c53f49d2d5b9652bcd10bba6add3f5324e57a5a2ae5da9ea5cb5474ae4aa1857afcb2aec42ae6d356c5c2ed256b98a24a56a15a723)) (br 158 (k 0 0 0x0) (br 134 (br 123 (k 8 17 0xf34bd1f46d3725ea5a36999374ce9257a3e4dd1747c8fcad3facae431cbb5296a0b546e9ad6e949529ac6b1448cd6ae46c8da6693b2846e9b572d4c526697a3765428685771b4dd1757897956b53145aa6a9b1a27316a31522871a25aa36af65cc44fd4952d9651a3632caf5251f256b0a669ca96a7a933579935b2933485494e5314dd3faf935256a5c7d3fac8cb197334fd3726a90c6d39a38abaa2f31974b2649aa8e9ca6e4293765acb1b0cbbcc9946d47ab9972b4fe9a264b929446cbb57a928f92642e4c9aacaa6b2652eb232d355966232eee5f13f46d3362b0abaaca42df4565315a94a578a55d91f525727597b5cb5a7214328d6a6898a58b2c65d9549a694b28f434cc9cc6cd397a2f27) (br 121 (k 8 18 0x13551c8b4ed37326718a39d8fe5dcbc6fd93262e31aea7cee5e4c54757d575fabc524af9aa8ea19936fe5e91a571715ea1adc4ec3b8dac5254b5173754d65e2e6a3abc699a2eb15ea4b5cb9cc62e2af4f34cb19a73b14f5b66a9dbae3f3928e678679c298a5465214d2a945290b85276b597a464e435ca569cece13ae3f210c52d4c3718b92acaf18ab12ccb5214d330dae24d815393b9b94f1269dcdc9daaf475b8979b64de433b0a9cbdaea3a9eaf2729da4d9e25f4f51c9dcd5215763f1b1655b66a90a6216d3129e97d8c97c849db09355f56557531389b14c55d4c85f92b653142a6cad8d25212d5854291f23e97cec51d17b6abad0ad4246e2dc8d2c50c3b6a92b0ad3359cccc5be5699a469d93b5669e6168e4e55e2ea98b0b5753d4732c216aea4996a3a77335f93714a3a98b3115f4f5659f51) (k 8 16 0x33d2f1964caa327058ce52f578cb2c4a5264b770850eb347342c4ce64f1f049e8eb19772f5792e32c29d8665972344b993976af6d93951c5db6c32e73275b893b2d215763e14a98895295356dce52b2ed9e4acbb36da71b055246764ed6ac293b156ea9a89dcbd4fb9b02b29358f84bf2e31ad59630ccb42b5c4ef4abaa6a57868cd4a58f92327c91a664fb5cbf13e91c9c4e67652d5d91c7d9619691a87272be6d9392fd439da471f5189090e6d92165b5c4fd659dabb1f8d899a7e4fea69ab5c4ee7253539a993f272ed6eeb2969da6293875cec52c7caf2760d2b5b69a53154a36d7298adcba98a8516e99a3e721d66999eb7ab9355d4b734e86176e336c999b671adc4fa566ba665f17))) (k 8 17 0x1431355f8bf5d96a5b9b6f316a959e64cd2f15b2b4b6b2b927247cafae96aca98a695953146296b57a6854eaec0af6b48d1316c6aebcc8fa8679c8cdb272a3a865c93733b28102bf344bb5298a29495cabcc95ce65a23e5798af32dd3f9acc44e5432152f16e59ab525698ad958ad918b731ccf6d8b295ead2dd761254896ab326a1dd5e4e49b4bafc3ba5a4b57ebb36c8f840a94ad5f976d379b84315335b9566792d6997f27))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x1000008011004000000000000000000000000000, 0x144901c4509400400000000000000000000000) :=
(br 158
(br 98 (k 7 17 0x226a58fb4fd9e53ca72bd5d30de74728a5b8fb53d5d4268f835dc4263e938873ce5f7d25f710a74c5098fa4f6528f5f0fb40e5e79a660cd61a8e575331e56e4e196c333e56142c34cd4f98999196a4b1e49acbb10714c5491651a4566d3453a6621ca11d58723266a7aba3ed4f4cd9ab1) (br 162 (k 6 10 0xcf2291a9514349d0a4692a99286b6a4e2dcaf2ed1a1545a33cf719ebb2e927b2a845d949596ea29c997b8a7a5485224a7a355ecd19a489764a8aa4595d2554f57aeab1) (k 8 16 0x24e77d1d5f316bba42a7d4c7da9e84d3493c8d7113a29b3162d4e57d4d54df64c5a2a792f524cb5351f8487119aaca1233ce29d212424a329cc366a244ea12d12440e491426fa46959424ea6c445425592469aad2b2d4a12a1c28a12649d262d1069246b2d49435255b54d4d84e174a851277d92744e665b4cf49da228f1f4dd2748553a7953848dcd1d775f55f5c484aeea4a0690a9f5348eea951e6a3844e8efb52d43286a5bbe3e2b26bade6e998c1b0cdb16ecf1f657bcc36d032c74e678c379d1e4e49ebe5652713a5650a3ab4449ebeb8b0cacccc8995f60db96a662acd76463bc66c9d6d4c69aa9d943be6248a120f344d6ea19df1f0cf2c6bea19df2bac933a9aa257d5144e5f55)))
(br 162
(k 8 18 0x13b97a4e98e1cb5dd509246485235d9264bd6d48d274492767860e26a5aa69dc849dc9c7dcbcaec8d09628a7aceb0c4d07207374356347127435621c32354d5f2ba7dcec32d3e5896f4d3cd8a48c4ed163ed5d57c852b5d9274c45d6d72b678a548d134dd31536135b0b71494c526b7a8684b14aed1e466784ded6c52c5473ee4f652929da4632d3b899475365e9583e912468ca429326894a44d2b62a8c5898a63b34625253b2771348cb9cbd2b218c52144ed76429e4aa36d59277132b2a9cad23458a1c4d234ae133308d5099a528af9deaf14abb25e90adcbf448a1176a524472214a5266cdd089de853516e5fa9452b44c229f2b16e5dcbd235885b857ade46a311e5baecb325ef332d8a4ed6b54c89a86a49de5754998c8ecaf7)
(br 154
(br 147 (k 7 12 0xa4b84a556481a77331f699a1b832676f1499998b65063d256d53df65f9df4710383b3c6d8db314c77d8bf2648f41e062cccf16ed1276c579c7c61a3e628566a2b7dad9e04fa8d4f81a92668d2c336e66266c33ee0f2b) (k 8 23 0x13b1f2baf74ccb11a98fd9491865caea2b2a42c311f9992161aba25691ccc58c7c8fd944351f5894b51acb5c25eabd858552555839333de564ce3e13b1f14d16562b094347d3b333dd65546b2e10cf3de0ea19de2aa7ba442d52234ea479d64a3e0c36d7e6298e5da94ae89159589aa97586a92cd2eae117641e66d78faae18a7bc1d431594fd89b9adebbaeab5acaafaa2bfa931f919892d7555644c996ac9c3510d75dd57b5b0f6f132f79591f3ee433b07d94e5a96b36d1b48d2b4ec95a0f5f50d494eb355919e6694955d8ae114e4cb5cb5a76afaceaaab3b50c5708a7265ae6119a53aba29dae898f86ba9c9920e8fd749db45ee167a5becef3dcabad67dc7c8fc8eca3ec33d3a62aca574a75acfb669c31fa3db440c579334ed9a6ba349deac55d6e3ccdb264b725d5e5ad6d9d8db32dc2fb8f8c332e574f))
(br 134
(k 8 17 0x14d28eaf94fb986798b0916bbad3d5f55692658a7db4ada8ea893b09a68a3aa37529452b15559dc6d592ea4e96a9998ab585fb169aac8f74cc99aa253cbf62d3637311852d54d678cb5d85b4a5a8ced4d62868b3c67976dbad943315ee99cac26f09565134c56e2668d9970944c5aa6656ebaa4aeaa6ced31628cf1e6f74cebf2f05fd1d5b5895b628c3679495357d61667270bf314cb31cef898ef41ccf848f341cc7a784c946db33d43938b6e942358a3a9de5ad7468abaa5aa2a7dd4389df559d8cb2566dceebe0a134471ba8efc69d4baafa85254a5306a1a566599e5ad4f79e1458d56b31f)
(br 170
(k 8 17 0x95b06a1aec56c8532e56e2b147db3c1b7093454f95bdc499ae1f695a4f42196f731cd7b58ef6d879d0c7d976e11e6c552828712c5342e13bf8a1f6e13bf5b1f32ec3a0e7bc6c598aeb84ef57f43330fb5ad492ce3e5ae3699d948496d5dcbbc254f4ee362e689a9e5fb15659886dd6ca7cce56236bba275b53cf790d341f4695296a4ccf7103999ef2b4842b4b5245c2a19df1f3a830d5a30d4230c95229d4b5d092b1df1f4848fa5699ad4659ae61915625acf74ec50933d49a2a19df1f23f31b2d6483a365651bada6eb7a6633cdb4eeca3153b4acf740d37898f7314cf40e43530e157c7da9ac5ad81c58b31294d744c29742d6b86a2345ee564a8c4e672f)
(br 178
(k 7 14 0x51c3cccf5baa2778ef31676a3abf1f28e50e771b1094ec84ed49dd65465dd59bfaa63cd5f6175323247492664ecb77b93b3be3ebf99e629878dabe15157d43b9b52779a2a3352acdfe473113bb9937c295b59c59dc377245091ee33d6a224a162db41f6c5b6d253b8d8afa669dad6a3dcc8d9eeb3abeaba76a3e5c62a8ebf9885899e5fadc33eda98dacdb17e89d1e4f4d)
(br 182 (k 7 15 0x47c44ab24514719a5a97f1f4e91f57d474494708d8fcec3474b7156585a8a9446f725fcc2e2646af82259a9da131f4dd0323f1311b23a3852c7cf748d6b0dcb34bf8f91f89a0641d6191d1f8a19a7bb8a44e3f23486e2c50934ecf3628892b6c5679134dc89cc68e234e112b46ed6891124cad6a253ca77bd3495) (br 166 (k 8 15 0x2c44264ecf3dc2b662c2ab258d44136accc5074ad9ea89ee337221492855940d3b331f695b3c70bdc33ccb849c351c2a146d96e256e12dd276792f49d4917653cc68e6d461274b1225c5704ac99b9113b3124f4919a77a4f8599985564e16446794e5dcc6a2b519657aae16471285c2e891359cef25f374aeee335579387094385a7a7653d3b49e922771b49cadb8b21c88a7a66619c47d0e23e9a426d734ad4fc68cdbeb126d54f52551645894296b0a4c353d5dba9e4a7aba4ef6a4cc61d2a74b514fada8e99a8662c5) (br 98 (k 7 16 0x2a32346d5f51d2f59d373bd4947c2e6c1bee5ea9a868f8cb50d4991c24799c261575c8991da92f387524bca8d4f3b1307998e65c7d612362ceb681a6749a3d3c8187726c46aaea1e857d91abf311230a5d2e46b6a1a9e50ec246ccb988a562423ac383293c50712254952962614c4ca4bd4f4c6af3b) (br 90 (k 7 13 0x33b1352470b533b151ced6433d7b9dabe97ab2becc49da9e3868e4eee247caf4fc589c351ac8a50eae129f315648a4ece15675a44ce156531beed44eda54c63647d379f94f38468cc6a3d5091b85433bd49a3a668ff14a39626795f50d3b3be3e4c559a8dd46a4e189951aca9f85) (br 194 (k 6 9 0x11f40c8fa1cc1ee4a19367522661a9ef31eea8b8453e8ea9a5e4beb229347544f72471f33cab7511f40d49438ea2dd5130de665) (br 50 (k 6 15 0x2755130cb115b50d4f3ee764cd4781aae146b4aff913463e57f524ed57b09332a31f7549da668faafa198a92a50a4a63432dd4bc532268ac2849512c4d1246b2d092f565616a59123e81cc6ebb5) (br 186 (k 8 17 0x13abb13b1f0d14ebdc3dce2488313c8c3b51ee8fa24b89c253881cc707512c44beb6a899e4ee3e1373b53f2248d2f486c2276f71839dd6d1f246296b351989314be92750f74e8f733c9d9dec8a934747cea136a5448aca9c978a53449933e6383a88149daa60eb598f9495868e274890b60c8e29093a757b92147d9e2b27558833e6383a885442576689964c95a5f986588bb5245fc7c9dbdc8fd44b1528947089a33d1f29e9da1391277612b68fcc461d24ea2944d0c370a74c219e7bced2f1de4eec34721270ac3710a5135eea3d676a47d624c5592b2a71c298e0ea233d494c78a19a579326895a2b2bb4e9d452d4452ac51a526fa3524697a423dccf14b5198b522137133c5894a91664a8df7224bd3b2469255) (k 6 12 0x1332771f08fd44e250d64b11518998684a7791276ac8bdced5f62ca8ad2b8d673bb509d2c559ceea4bb87b9daaf6113b7ba668f89da3e7134499a8cc49da6349))))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x1000000011004000000000000000000000000000, 0x144981c4509400400000000000000000000000) :=
(br 137
(br 166
(br 98 (k 8 20 0x133d2dc55d5d58902bce2e48b23116e491851a104592ccb71848d0850a5a93351cd20d2b730cf224cae8c5638531e58cf75b8f7bee745fa0e7b9de2bd9d594a3c0e4e26e7b9df6b2d4add054f95893b064edef6b90db430cb290a5d4491a2148d5582345d44abd6511e44b2cbf5b8ef4dcc732cd716ef3498ab2744f9265b93a892d4d230c8d2dcf20cb44a7bb95cc4f773576756524e99e44a3cec9358b342665b8e48d428aa234c34e8451f690a667796a751332d4725b90731cea852748d50899a74ae8fa8d0b72a93a5aa84d213ac31424eadc8d3c81366693e44574e5514f246a85635938226c9f0b2ab42840f82695a9624e8520b349a769d13a7d554594ac92785555565556e853889dccd6f56dc559497d54c6aeb3d5b542e111a26f6b45877ade663bca16196b31) (br 123 (k 6 10 0x85224e551459a4422b62aea9e49e12ad1655d59a49dcaa2a64429ca9d13b40eeab2965a2b442650d49d5d4ce8a3a861aaacab1) (k 8 20 0xcd4c50328419169537abc9d2b484551ae695cd035670a851ae97a0e53d7ee516993d945b95a559862a8d23eab2818b32ac35cef19d0a70a6250adeca3a8d77296a5146b98e83a5f5116eb7decaa8aa5ab846d96661bbd27331dea88b726c9daaeef5bc70ccc9d99670d456a28f334c6ca1d4cd2d6aa34c9b545ca4cd8d5968abb2625b5cab2912708639961c97570a14551d4e5508ad488c32dcad4c849cea32dd56512232d15a22dce112270984779095ba4ec6a2477a4e750bf3be365b54793a63650bacc5914c8fa1f5a25b47d44d456a13b61a065f87b68ad493a66988eb651a68520ee54eb8c999caaa96528eada674528a7d28a911cab296aa7db4328eb0d4f55544865ad4e55947d21b4538542154b692266ad46197e66b9722b1)))
(br 134
(br 157 (k 7 14 0x295091f695d654116351186a09f76d2db9d0fbb6b23d514a47d2b4c6a2b08fbb6e944c546799338d8792c5961e4892c7aa234b112f519e68d932a5d2d747787562ad44bd4647c91c68e3bd8653152f638779d56b751ee4d9a677a875525f45) (k 8 21 0x51cbb1e6f72664c5374ad27a9aeeb8ad624c93d6d6f4ce5e3152f1333349e8e4bc31ac849add1b26658a6497bcc9a25f7160c49a6497c6c97bccb63cc93b8d6f51cf7157333494724ee33dca8cccee0ea23475388f2c5274f725e55ccd0b7315b5bd33132b89e747b98ef3dea65c4ab60cf3ac8e34ccf754f3aa11f699a82aeada2dea3cbd373dd2b0b4c9cef97ad6a3ccf0a14a62a632f1ee98d4f4a28eb7cbd5b4dd3149e8a3cd2baad5ca3ad62d6b22a6f7959478d8d35ee5e2acf799b2c35c7532ed6c1893addb628c77798c549c8da4eabb6ccb2124cb5c4cbbca19574fd6e6bbce8e16e335deb50d72d4db5b86de16a2bda86a5254b5b0660db679d5427d5679b6ac5a08719e6c515643932aabbe5f1f))
(br 158
(br 145 (k 7 11 0xef31ce334ccb15e50ae641d962cb7160cab8fd74c19c232ed7870b736d9a5998e699969918a6d9665b9766392f6586d932c72dd478fbec5c4992ad5e50842943712aeca65b0c23ecd4c50a2a8914a8f72ee8ad1) (br 169 (k 6 16 0x2ca7298b3f1c3471a2f72caabbbc4e82ded741cef559c2c527612a78ef2dd037d9a32f2ab371074dd0355d6b61aba40d735569e4fd4f31df7210f738cef2ece136e1245907619a32b) (br 151 (k 7 12 0xcd28a4a9cab116e9d18a50aaa3ce3e555334f12754556318ea2df0633491515322b35570ccc698d33155e938db8f8e15d4c5555455b8932151f77bec285596b44fd4fbeaa3b936e37a9e669b7a755869adf061cb1f275454c9615d5c3093723357d4c6ea2dd0a38e8ad1) (k 8 16 0xd12fcad32c42887284bea158a5aeaaa2adc32d07c1aeec310a58aaa72a8adb2ba49d57a79274c58647d317d9a2f316bb98c5085316d6689f78563eae344c7316061a4a7adab5abb750c793b5aaca8677ae28529eae8ef31df684b1493b963e314e13966e2d775395459888faaf6b171385878718aa2b5b5d3063bee23155d5c5c34f90d1cab899384f3a38f336d6b50c4c899396daa198a70ae23ede7478f8d19b8fb1852b5ad5596ec1af76b162db1a2f31f6688ab98e81b5ac7a66121a56db5985709e7479386296f1f11fc7af6aeb856f3be6765))))
(br 162
(k 8 17 0x41d4f3bc69a62b69df4759424d0332d65b89329dccc6694a51d2354c2ecb791a4293db49da8361555122aab0a2472294a15574214a7796e4cb1c5bafccb344c20a1b4541b8abaa9c8c5fc9d33b2bdc5296a14ab75b4aba065f9a3273bcc2156a121491254d1128725b4b6a7681a942d0b72ed42b69757d16a23c9340d4b8527755448ef1e6a3aa7274cd31b2b8c49cef56dc6b28838d797b4d23624ef1854c90e79c9c3beba2bca15950393acf6da38cb1e65bd7493a654f7b8cb40d651df474ee66b128eb286b96531adc7bacacbc1898a46f720e5cea75b4cc98a676533ac1962aad6432dee48d57ada66b2d0440e672f558a392751d5991a5eaf25e931eecb595317989794a46a6628e7bc8d21b6a247ba6648edbc1286e23dd475bcef1df2b1ee77a8f214cd2f25e99d5676c5)
(br 170
(br 169 (k 5 9 0x2dd7b20e5067e97d6d6f29e8496ea09317093b77a86f71c6b3a6e8d9ef65) (k 8 17 0x11f4c48fa37411c699933acb0c32cea2d5621435b9df1f2ece321cc1d448f9c69938682db14f8fab67b88fa36c52d499a0bcc5b91f5bd4f3bd564ade630cf316a6298679984351c23dd56619e6a323f7f11b8f91ba8bee836b16b3ed098f8db2ae6641cf70e15b97f3edb62d5e71f0c1adcabb58632adb733a0d94425597b9de1ee63b847b94151996c51e67bd0c569c6ef8f9073dcef1de6291271c7cbdd3e661c699c1cf78d8a8963073bc1978960dc55655184a9ea0bdc77b8e573b1325aa9ea08a79f65aa82c52c6e13be3e23e5ab5b5d1c644962995654118afbad87db86de1969db4c718ace945b5898ae11c29dbbe660d336cf3ab9831e533266065857521e76a507d388f247d3258879d5d1fb1a6ecd133312622156b4ed03b0b86a32f))
(br 174 (br 178 (k 8 21 0xf27533509244992d448a9446dee23dc6295474ee6651d412ff430566e73bceb33513be3e23ea51b470a74991a88f9c6a51c2ad2293347c84a6450e3e99a373b0a58fa364c922f3328f333499276ad72884d64cd3847d98599a36a56287d9d4453847086a9d39434b14992479a7119a368f24e98a488b56896434d435edbd1a5093bc9191a66a119a34a122a31f54cef558a1c7d53c1a248fa66c2877c8d1b50913b518b1e7855fe464fcf71debdc8ee61c67bc8e6e5653b61666314ab14a5a9633b276ef8fea4a18f7384b9e0c9f922f3ac9571ef372aeefa9857bdd3f18b1f3be7731) (br 114 (k 7 13 0x2c44ed6d4487f4ca620c379a8d7b23e47d2f9db1d3338d449d8f741e468da6299d0c3de468da669b1762fdc658b4c0eaa11236a4ea31a76894f933322b6a25566196211234ada98aacb130c8a156cd425592668fea6fac5) (br 98 (br 190 (k 6 11 0x3cc7d94643923558a179ed4818a5234dea24b1558694388d564b529497ac5e785384c2858e15e670ea497aa731) (k 8 18 0x212276a3b6a24a79c644a84508fa710894ee3fa94cd3110e21c634494241d4f26c425a99192689558cb35d6260c8393644aad6e07d22ce2308d2a793644aac87c28348fa710fab1285e6162a1709235ad595d49b196628d0aba6631cfb38e3e2c557cea5e98cec1e46120a62448e287116ab126e1518a109c8b1466321c38942e1266a9cee0e2ce362843ee3e5798ce15b8792c44f966d4b0a710d258a5f9111661cc4a179a94588a5388f74cc69295421e7af34d990312854a3482adc589848a11a543ace97222b252a849db067991f58d33b5a5e2870738e4648d2fb88a12d4b1ace4541da869b5f3b3cd572b218e9491ab24cd1f25ea9d3f8a566eb9dd4891aa6892c47ba3683e0c5896af33870a26cbf1f4b52366275)) (br 90 (k 7 11 0x16d564e1584a19362ac57bcd6e245c2a51c245136a189921cab7785db1cbf4c5c2751dea8ac298df4a3ade4ee668f91fb6a63c512f41cef558b750d51c189b50cb7799c3851de40eb6a38bba88b73be3f75) (k 8 17 0x27e58d6ca9a429ba468dbdc9da061ee63ced1bb6d1c4be069db3e4bd8f5128e9dccc5b99d31c3edb6a2645b55b6871f206274891de758f96d2246d8f27099a4488396ec7282a32cd4abb1769da88cb47d6da38a3a3e4eaa37f23e47ceaa35f55371854e4698b1d217b94728ebe89a689851f0c29089af71326889a56afae30a590af69d11f384d15295a4c898b1dee7187f4ed446a4c48fab671dec91484aa28c9d264ad30c9d87bceea2a393b7189dae279d463e47d5181a94cb7512f81ae6aba3e1f71f5b85bc7d514c8818b750e3f83438a9bdce3286a8c7ca1a9ea9ee556162b750c9b545e62435740dc22a37325f0332c81996e30ea79aa31f122bda4255ba899206aba3e55d1f4ca9425ea58faae65bcccb85))))) (k 6 13 0xe31e7473dc24e9bb8cc563909265ae13a2ad8aa3c260e7bc8c30cb5718d72bcbf5d9ef3146c66a129898a93a869dc7c3346927d095c531a38f79da3f33)))))))
(br 134
(br 143 (k 8 19 0x1351c48d116998b338d8ec50c5556822aabacd5a236d070c579a0e7718b6918a8d0b57996e83a366db3cc7a79deaf062a7c1dca33f98abf2bcb31354498a348e258932cf26aa09a25a69e99adde618a58a76f36598e55d3328ea7a771b6d862d056b5744e922575635925f632be97891266d34f18f3b7b9435654b58d331673b77b349d96e57c28d6e4f9334718aa1abaaacedc624c9f2dd960a32fdc62eb14b72359e2b3515b5432a24bd124eadc8d6d8b736d5f091ba8c5c6aab3b14b4cd8a5bcbdee2dcaf2ec8daacb334aaab0adb17663b8ddf0915fa3a7633c51b44bf31c9da6499addc657c9f36d3b7b91b778e34cd2b83c9c41e56a58f79990a4c96e163071632b659662eccb6d82dd339a90a46a74a52c4a788bae8a3a0a665894ec5799334edded7) (br 141 (k 8 17 0x1c7094c42b699bbcbf41cdb38e124d6c698a4ca9951beaeeb8abe314f758ccda094fa6a6a3cc6db3c798f336d9e589775151ca098a66bdf1e51cad9c6a3c24f728f270ce5fadf4f4c77216e6da8f4f30cad9c6a3c24a3c9ca6abea9cc7562635357cc2d043156ac2d3535ceabc8496349cb18fb93951334c584d1ca7a132f2da98a134dba94a0dba395b9784ead69b0915b5456a6294b27266c6aa331d2aaa33451f0e545477dc9e6b49155122b6dd69e123750f733cfba3db55193867dedb119e93a8d9a98cb441d6d668cf4bce336e1231662cb20e28cb52953525e939dec5b797726b0749c83adea3a8884b3cbf1c6a1c9e8e065ae9a257a82a31a2aa94a9aa45ee4bcef3de673b) (br 147 (k 7 14 0x12d16e2dca5255ae69ac42bebea9aa4addae9d98f3314a3c8c35ad6ec528696a765785ba872d5253b6d8b6ab32d5cc68cee56f71a66298e314c318a67266835b8b32dc9936cbf345eee314d142aba5acf1f6ab5ad4655caf2667dcec7bcb532ef26654d2b345336984254f346b6cf1465a98f5127733618c52d4a534cd114ac7162c32ddc625ee35bc9dabf514cdf707) (k 8 19 0xabbed6350d4ba3a7e186e3545472c44db3e77070b6ab2b1a9f4750c679624db1aa8cee0ef30d3186e383bbc3be7642686f70aca135b7da766d8cf798bb2ddde1e74f4253b7b831e9eb1cd4efa38c74edc72f0f741cfb528f7546ab3727e55d3f60d9e4fd37a8a662632d2853b18aa094eaf27629d415792457a5a50a12988d155e76a327624ca0a632d2853b7999c689a62cd8a5d9c4282f357926508a396a767b084ad653a8d8a9acbc2bcb362a14668af2ad8a4cd62cb0bf2c4b332e6a2c686997b89d9b6799964cbdd2f33dc634ccb12f4ee12799865a8f35453b32e82b7b14147516196ab115719ad325eafdbe122ecd3a0b3c2873b54c62cbe12314cba08af68bdc9aa9b33838a7a7e9bac4bb157a8af6b19a63f9164b8b59f9769787f22d3f4cb06cf25ee34cdf72b))))
(br 132
(br 141 (k 8 16 0x33cbf34c8f9b66797e7f19e23d124cad433cab264a58393b8fa8c67a8f3309da92256b53a56d995f56d26e7ded512137449c39d4c6a214f679776f1c6b5d6c979b7330cf4be6eadd470a14eb532849ad66de14a8cc4ea5b5494c5512b6a895ba4b82da95156f0b8dba8c7ad693a8f5b20e50db45f99a70842a8cdb50923491b65fae731b295b17d5c575a4a774720f331d5312636572d3460d6b5f95f5acc333eea6691f4fcef6d8ef41e7626e896356556d33a6877ace83d953356ea7552aa554c5579552b6de4eccb2768f94265e1c1f4bf62acaaa95a52abc51d5b838b78fa6e979de47d5b17f475970e5451f18a7294b475952fc35187799e8726cc319e7797e3be5e6ddecfe0ea46acac5554da5ec992949d0bb3a94b65555224c4b38d33bd9a5f8fb3be5ec55548fa9ea3a6e97a971b5d) (br 145 (br 150 (k 6 12 0x950719a665986752554223e719ee75568659864c9d71b75093b1eea47d31525a532359c68c34ea94839f650e3e3dcfb38d1f9887da3e98a56db65) (k 8 17 0x143524719966d9af1f40cc2912208b2388a595785d489d2d499b6a93070b771cc471a8e2dd438f8c19c4895256164450d377b8c736e3e71e96a24c5715f55923f85da850e0e3dce38fa635128698abea39438f9c631cd3335ee75ba8ad9f650d51565716d63ea523fa952450d51685ee6bcc45293a619666593265b2831cd330d4a5d9ab47c1c3849f13efb639666b98669869a94ab27deea30a3b1d577d9862bd574fdae3171f4c5ee564f771adca8a3e819c63eb2d8a56c4e9335120f4718e629665b9322b499659af1f36c8faaf032b22649d6db8dcb5d25ea393328f594be6e18ab2d656f0cbadd2d2f4cc52ec29bd1e0e04f97659b14db34cd195a86284d19ba8c639a6285435d9a307264a1addee1eea5ab307263474ddc745)) (br 162 (k 0 0 0x0) (br 149 (k 6 10 0x19e8fdd5b52a785185a896fbaa9224e851468f996c5396b2142658d272d6575afaa73d05ab14efac8cf19f59b59b64cc629c252907679b759af8fb3bc51bdd3f5ee7755) (br 143 (br 157 (k 6 9 0x31cb32fc77941a8dd5650a133cfb518a56460e65b1459575cea62e51893a8c26a6ca506a2a18cb3dcfb2bab2b1a3df5341629df55) (k 8 18 0x2aaaea82e327b33286b68fb1ee66aaeaa72a5a1424cd6e428b74795a595ad65aac4e96a511c6779d42ab3d5bb8571acdac5fa966689ea1575554594e11d4e21d45dc89423e93a468e3aeb14b5acb3cd48a5aa8a5968e5554a5ae8af33ccd31cb513a4694a5aadc5099a5ab2eb2db071a066dabba953d6daa9ca5b65a2067d8ba2294ac5133c69d42852a5699a25cef62cf52d0a1e454b5d050b16aad0aa2aeadb75acd7c4c8b215ee35cd4298a922eccf2c6ef35d071c74b50c6798e7095a4cc0c6397e5b9cadb9e855d6e67bed5b50c6294a569330315e5997e5bb6eba1745699a750ea4a90a8396e286db6532298acaa596d1c31cbf818acc0d9640db62b2c2b14e59982fccfa89ca3ed8b0358ccb56c40ea2ad96e77b6eba1dedb58cfb0ad70c0e5b2f)) (k 8 16 0xfb2b3074c4207851f681b95659995913f7d9dedb2fdc62faac96f07276ef4dd9e2153b595ef4d10a668ca4a88f1e58a3ed6e728cf5de0e5685795a752543ecf740d327099e5bd945bb148199ee5a386295afb19cf71757ddbcbf206349cb59af82bca14ebece352456c0c1b6699a256e1606614819c77daba9285207752069996b7d9996e5b1afa0e5bd969a40d5b3bcdb1a6629a2fb97cf47d9de3855940d0757d855d67a292a559585718cd2ddee14266dd48196e83d959f2d))))))
(br 131
(br 141
(k 8 15 0x12354d55147b6d343455daf8f7918d16355da38b2d4ca52674748ec657c68b7e99d1d23cf8c333c68b7eaea674748f161ef5d34587214cb47d33bbb3499867d7541578a3266b128ebf6189aaa2cf4ccf751d233bd9a2fcf72d533186e352cec9d93baa872d1d41968a39ee99b353b2469b4f1a319e7ba3f873eca9d066a57d4f29f414ee5a5953b3344eeda7d19e71a469b2719a5697e33d334fd6a51d7d48cb76294a28299a563bd07611878514748df62bf47618338b2c5a0abb6d2c22ca8ec2a5648859586db8b1867da83272ba99cee6a26bc128428377ada8ea9ae69594b9ba4ea7e14a78e36d17559ccd2fd6a3ed339ad269ae1)
(br 143
(br 147 (k 6 15 0x12b4cd6538c29ea4aa2b72e695a669faa25ceaec59aa7a3eecaf31c679ddc40ce33ee6a9ed7c38d56a1a66959f7410fb2fe6b3b) (br 112 (k 7 14 0x1413ef0b59545694ec9dd244d53b334f3a794f58d3b5a9594ee664bd5f1973b7d87bddd3b5468355155a796ad19557d955a0dd4a081c4794e96ac52c66aa8db49a85b99e50beeb24ed779995f5dd3ba0a8f650b7334cf7d947a7a673d) (br 107 (k 7 14 0x40c0a3528f2c53345292250bcc6397f0315650922cbae9f432e763cccb1e703ae8f3c3a2c91a06a7a645d96e565e6979594f563918c59dccc5d96e15f53d3b30916bb2fcb75289956837db4aa9f55924648cbb51a958b41) (k 8 19 0x2bb591f4a52dcacd456d504818cf32de73551c28359aa8c79a8c7468719567db1cf32c499aecd12d4799766396abf52831d5f35235233b04a9c4ad234a533c9110e90ac5f6157c2cd59d555a22bf2360cf35cd43ae8cfb3e6614a48962f30af5b9ee63c8ccf19e79cbc7dabb47b1863c8d2f18a4ccfb3466a9695f33c4e92252d758d6757d4b7220c557d517d9c5919ed67163ccb52c75d4cc95b3eee16e55e463ceb23ccb7af99e2c6b733e8efb2d491ae651eb6b1899245e633e875db698358d4b50c9eaba528bb33cb79abcd77176659f6a5cbcb1a96a1d7c2f6f320d76a1d1e9e15e5a88962acb5d18e9f9ee99a93351339a96d4ad8aa1d5676cd))))
(br 144
(br 129 (k 6 13 0x57d4d2ec93186a1d4ca2c8cf30d718e56b86baa0a9ef706196aa7a8b274aeb6cf127c1ab6e32ba5a9355a5614dd5fa7945a0b234719e6b89ab0d43a79557093593ccc52d5391abea695d53e8f3d) (br 101 (k 6 13 0x176aad145ba47635b5591761158a27afb515474cd6256b5c25d6e6294748e6a53e66c318a9e94fa394f99b3416d2c8964f9569fa3438b52aaa158a4896d25422d55455895ae1) (br 185 (k 6 13 0x4fd2b1455b55d91a969592f24da6c50d3629f6a7ac44d69ea28712dcd331dc22b653d433593b8c1a6a55349da0862b86baa7bdc9594fbba5e4d6473314fa2a9b47) (k 8 19 0x53e6a70a9aaaccc91d6c72dbc67976a7bdd3d27b4718a4a94a5696a3dce37092253cb55887d3843e9c29d11a538fa4e9c2cd28e7ba94ad0c56193d225f6a7ac4625754153cc794a2c4a52b4ce0b2b1274ad288c5334fa5f8c75654cf333caea9ef751ce34f467b067b9c69ea8fab26862963454d54d2e2a3a9b3d26aa2a7a58d84ae94a48e4772af2467999e7b89a922aeadaa299a891e4e12aaa6ac6af9d095579220f79a92a72abd3a55d6a0f35dabd474cd4a692b6799ee91a8e56547556ae28f57a28a3a46cd514919ea143dcd79194d2eccf3dd3d959e67d8b11f6a0b5cc1b0c38b82d4ada9eb86ae33cf70b13de8a18a59105c357cea4c51eb2338fa5654f2b2a7d754d2b6a3d15554f6aea1))))
(br 149 (k 6 11 0xc32d438ac258ada96d44f716fa0b3c1a2cf3ce6a516a6a0959a6ccc378af3ed2daccf44ecd75bd7672a8a28ac32d4e55055162941345ee28a5db0c629e661bee7b23) (br 150 (k 7 13 0x13d1515d9ee589655767ab18b13df163953d58eeecd1f65898630e7b590c35d8fb588ad504b12edeed70e317668bde6a57ea277a873b16561a9e165ac962c334c61b1dc60c33ce6a5be1ca1d3d416785fa76d153d417b859587235667b27) (br 170 (k 0 0 0x0) (br 151 (k 6 11 0xaea82ba9f6d705291ec52d6bae162c9eaeb591497099a40eb3351ee3ee8e998cb40e7aa4d144ccf348d7b56c5a9a2fba499b19f8b5ecfb819335ecfb2675bb9a7727) (br 153 (k 7 14 0x19f594ed532b6a7aae2c469a48ac962c331e0667551525619dcd479a82a98f7a4a77451592deb62de6e2cacd386934d103ac96e1f6add66cb3d28a6ba4e564bdaa35d276accd5452ca319773d1afaf4f89f378a2ced27c79455253d4dc9de3d1e5955714249aae8f2ae7fb78e14eddf23) (br 145 (k 8 19 0x1495657671bec38d0429415ed74ed4a478f27d38546186d75d93b276c52759a51d6f59537ac8cd18a5ab5a52b855953851a94ab18f57e76c73bcd32ecd12dccd16e35cb762b85ee186b2d653b3ddc75d2b255e7650cbfabe77b1f5b103619f6a0e5c7da825ae0d8a538c558893b16de1966b9f6b14ecbb3226896359a88509a24ed6495186b152dc6047b15ae6996e5d99b5d3442bac72edae93d05ef352b6a09632eac518b6f668c5a5ab23154e5657552e8e2cb5952dc614e628a534ca13e99b5d2641aea5629a65d96e4ca6f41176d17b8bab0d63450a4b3423d8ad6b86ba6b9322ec31d1ecb9776509657d7f27cca4cc0d4932d8617663c0ccb24f8f11e5dabcb2927c7dbdf73d) (k 8 16 0x13bacbed412823ed415254f718f334d034ed9e15761cecab3ecd3186e302d53a38c0cd3c3a9ecfad8c7abeacbec63c0cc3ceea254d8b5ed5bb795b4edef352a27b8c39a33b3ece33dd6f5466a38cf7546fa1c67baa30355c187873eeb73bac9652847bd256f4d1413ecb1b293b40cd153cfbad86294a5bb3e9514a5bb3ea329eb12ca62962c2d65c654d4338d034ecd1277417bd143ecdead95b5b831545618f3539f7030f37dd947dd5eb33d))))))))))
(br 129 (br 141 (k 7 15 0x15f3ec3157b5b63ea8d552d54d4d26e8f8f7544e55365e91cc4979515052b53d4950c97cc59e629a6535a32724eb2a6ea3b0ca38a1a9ebbd1d9e9b8cf9382659e62997358f94133ca7b15eee11ee5fa4e53ca7bde633b) (br 143 (k 8 19 0x2d4c505aa435d615495466a13279cd5ae968d7aa9f4628d73ed8c47a825686d962cb48c5897e53916a327e5dd0453ab5af6d0d12c4b56592d429e63148d28451ac485162cb6bd6432cf32666a55479933356b86598f354f51a911555b4fe9a91a62891aecbf1169990ea32145197ef3265aea50a3a64d1236a229cb5146a52aa7d246d762cc45a98e2d58a98850b1cb12d5320c5b5935a7a66a0aecb32d4d77993d555351212567ab2a6ac52644855e48aca96ac596594a09666bd54b556b845f98e67851b3cdb19ed72d4c719e55b166a728d11ca999e8a32acaf394c72d4c53d868cb46395662cf50a33c6898b47478af2c4a3b141333567ad4d1798e518e5ad1d5b27) (k 8 16 0x4ad370c59bd6c53d41958a1d754f989419bbdc5a92faa931a6a6b33262515854c66f47266a7a6ea3cf45fc9f57daeb394e1864c9f6d79e89930cd1578a3b5c9f2be6295872a8a52b0caf32c28dc279b149998acfabec79b93d51d5155e7e0c770cf45193763d453397856a8aa7265333442b52f539164ca6668cc4639621175d4cd8a68cdc68cadef23266a396b51cdbada9e7d87ba8cf3a28c5186a7d1cad9ea6a59c2d66b26cdb9eb5c7b98a1ae53b0cc7314d19ed6cad9af490c529d86315ae688c563bec6198e629caa2cde4727))) (k 8 15 0x9aa5acf246ef30a95871246831f19f4712d2bc8748ddea396719f478fd8c33e6e19f475063e9f92377a5f8b2d625acd29b6d5b92da394b4f14d48d2d9b8cf4fe8e778a3cd63e2436f59d3719f4747ec62cea3cd73e47c9f9358f92377db716524cb2bcef47c4294b2da7b84a9a9e919239ba7e544e3979553963f3114d48e6e19acf26f4f29e8e4c67ec318a588b771ae6428e3968619a6e31519ab155e4d52d38cd18f9df27))))))
private theorem closedC2 : ClosedState 0 238 (0x1000000011004000000000000000000000000000, 0x144901c4509400400000000000000000000000) :=
  (br 135 closedC2_1 closedC2_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x1006000010000000000000000000000, 0x104104101d6519400400000000000000000000000) :=
(br 178
(br 139 (br 134 (k 7 16 0x516c292a9a12db0a3e9ba5ea1d156d335338916d0579e56e47a969a266979274512fa2a66c2aa8c114b61969712664b790c49d5452969a96a4ab90eb43d2f4cc3adde3fa9e46a3e3624ea2e25752da52a8b6150c2e55d1254a2943db6d356e92875936418b265494a1d1492b3583490879d6b7a693250d83190a2aab2f4552d24919ceaae2928ccbcaad0ec25151950d3359) (k 8 20 0x28e51cd767bed1f207131ca56a3e8dbdc7da1e27629104a123e7b8e42ecd743d135b88335d1e1d3489b13647b5ca55481d21eaa9ae5ab34a94c86d2044cb03692a43dd6e5495a41c48bb3dc6bd74a78fb368ff715c887d74994b4ae903691143f95db4ae4898feb4a96f21476ba26a9295790da22ae6c3250b97b8fe5a8d77da1f490cf51df68fa2647dee4ece335ccf47d0344c6267693bde4a87ce44be074515a2c74d979829285153247ce54311e56c95593060651ce32b525898b92bcbb305ef1924a8f94311eb4d242bcd7349495cc95f64bcfb55c35cd293c961f15)) (br 145 (k 8 23 0x9999ceb8d98265a5ea1d24339d6a184e9d435114e5a6ae49917244eba535895d4c132d2fa4de58109999ceb50e92bc933610cd2969216e8dd35724cd44b0d64b1aa2cdb0aa194f58c670a56baa53b8193b7b93b50d1f7d8a53361e2f30f89c94264a7ab996264c35bc61d665e19d6f3ac591d672a65512e69aa1d148997243cb93ee92bccf44ed9b81a2687ce4a3a3ea19394352547e06718b95649f95e9799f0347df6495ee2f25cc34f78d8d73ee272d060d744b5329db0d33868aca935d7b896b136d564692e5497d8892a551524a4ac2b992c542e4eaaca8a244bb4a95d5154a27c9ca3692b5c9ca4acf47e063ae2a28a60ab3037ba2719) (br 163 (k 7 20 0x182293257ba3e53d638dc34eb31292972bcab3131132955949e3252533185198688cc4ca53364b0f15993a2696a7a87a728fbec8fa4e5354586c0ca694d29226749685915855144d19a691fa2db48c9de9155e1a9ea724cc7ba271b55e2a0b9c498293c34a95e5594e493c665a312a4c35154664b3b) (br 166 (k 7 22 0x514b18baabab1a1f49685912658916d246e272a1ebade581586771b0b999a6f133322e47dced75a4c9d5121e14b0f14b0d2e65f190666ea5ac3d225ccf487ada5ca8a7bce443486ced19528a5ca90343d4946d9a2e2c0aa30d4657325119819f72d) (br 169 (k 7 13 0x4c98252545455ee515598fa370d3aca2c4c8a8a53364a23250a674e16ea8c4ceb516e244ce3af95949d4567c3c44e4a75ab2a2a7a2e2b9584a96655996a730313943626a7beca1a36659d6ad9595262a2c72f55e8a1730d455132a48ad665a9ea7246d0f45513287038c9032f2a4c364b3b) (k 8 16 0x8fa72264ab7dc4d273dc4f6071b11f4f42ae8f5f95f03899632c2c4c4d27524a4a9489a4ecd87c9453d4b55572cc94fbc849d33792e68a4ccef2be5fadea1c9d4f516930d27ab1a4e759638695189c6493a8a4951954545878b986c5492a721833711b5f93e5794660c9ccf8c81a4b992c55ee35d19898b4a931547d037d89fa5eabc551b122a2cf53987945584fb4942465e2667dc9ec22da489a7934563614a66ccca34564b492c296aba306aa25b711664a46d25a4de42e37996aaa8aa4aa8a648da4a49c9b5192551532286b746ea2b908ad263697a865854560c661b3b16155d433acef8a92f55e267da069e903968b5b3abab2d6155c33cab539f638d8623e8ad152d25a8a92b194ccbe1a44e7359))))))
(br 166
(br 133 (k 8 19 0x1134acac9ca5296aa12869595a8ddcc7da7ea1a56b6ac6939d7490a4a255a51a369319a89b2d030ad126b256732c4959227210c57224ec358ceba49524c9492644a229554fd37525634ad4344dca173593343ee9254c9ceb24e7589475996ea5e4939d7491d6899cab92a54b2d1ca5662e5c4e589ab6a18b99592b44c5bb3ab9164c49e4a92575990ad34516aba9caa48935c9533d11e51b32606b24c85dadc8f26475a4f1bab85cd3d5916e51c9ceba498246cc149a06244c344d970d08f52a8a564b914aeb44c528b73070a9095345968eb29448d5b45818519825bb0d775b461a074f126eb614b5a48cd44d9719) (br 139 (k 8 19 0x4dd49149a39c6fb256a2bdc3dd5bb8815ef744e8a87dc6f2249432c8f71450d50fbc96acd4c9473dd5243d7217293a76f72766b96e47bed03a481a6aba573bc6a4ea2b2ef7b4c9424ea3d5c7f245f695a273924a34dee49606898f77dc844ee8e4ecaf679c630443e8e92ab6068986697325294b525b457bc64baa8a7295514ba55d4e52d63623e4a1192dcec2949d26cee5cd242945f6797269a8448d575cd1350e8e7babd6e5b47d2e491139a3ab67babc5ce7448973731866b9729328a3e97272a8467d5d322d525276abd14bc8b2a4e05830d) (br 145 (k 8 25 0x13bbc942a494756d515c8b93eb024885bd24b9528b7264a1c290f1ae679431b728c0a8c0eaa544ada2cadc2cd64995a87d60887d645aa67491e5970d3dc394b52961b030cb24444932b5394619c667a961afb2b27294a3ee4313053e1e779c6b74bcab932c10f2cb86853e8e2ddc70d16e5099751899ee436074521e54a267dcf487a667ba068dce4508fb44c72c351224844d44f73c9035c50db09133121f5430f585725153b44d52183a8b130f3bcf712f4dea2bd9a70327e69aae509971321a7ba073bbc8a799a6bc3cf73ed0d4ee932514ace8bade54f9d94756d75a491b6594727c92a7e5168e2d5259eb5c49596cf819257ba27191514960689a572d) (br 151 (k 8 19 0xb72bc5159657a5654527615792a569ab899c9e930f3bca2bdc4ce267bc0c5c5b15296f51e8a14b5d21e40cef43ee3455d6f25e7322c8aba5745664914c97521ec4c954528a50b32a539572122529732714a5ca4b4f2bb3ba48bcb8c3be4e95bdc93a8677d1c938bb87d6eb30d28e99899943132ed6a03b5095eb70b5448f2a323d4a49cd34895b3dd6fac869b943a86b75555452357339093ae5952a54987a073d2662d4a4c947b2dccb7b9c62d52530d2b8790f19687bdce34cdf6758b7a8f0d8d8fb496072113340e267ba372d035d6a52a4b732a252e7493d2492b2d3b8782ed6b9516b851867ba4e77d647bae457b3aa4a76a586a5b19) (k 8 18 0xc11ca34b19a38cf55d4f3bdc63be662d4755d6a31b0b72864eeb05168e9ec651b4cd2d485256b8a8c6499c35215f841a8c8f67c0d2b26e24292bbd3786c4c2e49116ab5c9d332f24c972a4c94a7cae1a9c8c4ab29ca365b9970d90a5af708f32c5793e77c9e1a9ea56292bc9325cc364a9692d4de26fb28e18265aaf271575bc84a8c6c914ae1a242a8a3693a570d9c8a99e891122b516aa51df451863e8916947d5aebc67cae330f)))))
(br 190
(br 133 (k 6 11 0xad586ab595b462434d8493adccbacc355115ab8d153d15d2c73dbab0a52a8b19113514f749ccf6592715) (br 145 (k 7 15 0x15f23eef5ee1e3bd39b1a369dc94f704dae53992c4cfb13352d754ed4334b6d3ae92a8a42ccc3486a7ac292a929ee89c648cb3315185644c15d5618aa7a81a324bd2b4ec486ea65967432ea8ad849986a7359) (k 8 20 0x952d4e5296730d0b5e8d25555153d1d186a2681c94e8a4b192d28cc5453dae57919879dec321e9eaa277a9295a3e4cd0343d2b89a369c8a7ac7255e555664d2ce4a7b16bcd261a292c292b0d8c919232f74362b2f0b6a6690aae95ce55186a92aaa8a9e91b44c7bd5d2b92a328a9394651527275aaaa2c8492aa2a490f9ea2a9ca765f5f2068794958e1a8ca2a9088fd24b926456d75510b54ad7586ce5555153d15b868d381c9452a4b1945677532aab6a262ea5acec8f32d4b2dec1a3f39868b5294e5a892f018675554b590dd57997ac30da4a8a9e8c15d4b0aceadaaa959ee86cbe2a21e9ea1b2f22ab6d86335907bd661a8ca3e8d9d6496265d4ad23299232bdaa37133e1e4951f4f5f64353d8191f4ace89cb21555454f5254651511987a567da06c311347d2b86aaaa2a7a5d62a8cd667747)))
(br 196
(br 172
(br 156 (k 6 13 0x8be156d3940f2a1334ead68194694a2dc671eccb0e48233d5114b1f5c92fa38412e446a847b23e2f0d33ab6aaa132aac36ea4354b2d) (br 96 (k 5 11 0x514955b450d3f47c4da8a61a1f234ed0ba48918929da174955703152260ea72adcbf85a072d) (br 101 (k 7 14 0x12d45489c2caaa5a56a328acbc5492145492b090d12b2d45532568ad2328aa646333e1795115484924553256a47ad066dd4b555485c5692b095a4caa221accd54955d42495b499684aa652d12b752ea8a8d4ad8c9d44be8a8692a1ef494be2a8d) (k 8 21 0x86d856d575154b41d65a5ca328a95d2aa0d25c9d545236eb0d2bb194546a2c30d465154b4cf2f18f65493dd65e10b72adc3ece597a942dcea52dd65a1d72daaaa24b555616c244d0d21a46ade8a25b75292c2c34e516f451ca5244da2ea4baa8a2928445e5e670b7a2a5b619093b4be2a4922a1d65a9b9152ba2e61a8ca2a35022f753a91a4a96a52d261aa8a8aaa8aa9ca752965a8a9265e7b25a9d903584105553a9025091a3c8495cc34124b986a3e85cb5194565ea30c2b7acecbf2a4693744c2c70d6655544ceaa28af4a952728e55848b2f9692d6062a2d4958ca643ed134565a2172f4564245632ad05d561a4976b75461aaa885adc7ba2848e925cc350b5193256840ceb7529561514ad8c856a174904c9d5ad5b9a62b43))))
(br 133 (k 6 13 0x13256cb489c5519484728a91948f9f689b94959696a44ceb8a854d1575454b55a6428c9742565a8ca428aeb43ad63a4aba89aa2395132565a1d72d53eaa4b5133ae2a75) (br 139 (k 8 17 0x11e3696f252b496b0448d2b4dc4c96f2fa28334b92bdef450d37b9f73f1525bc3d1b92945394a3a3ea2c96722dce326cd323efb44d0312ba28b65999af796925125a49330d24a6bbecf78a856d15694e4e52d5755b5154b6428c9743be4aaba869c94334e3615519113929a4a4a1a8cae4cd1255cce56e3352d5551917257555c08fb25455325692d50d39609d44c8f25c90f27681a3f4523eada2687da56192847e8a56c956d256922e47b90f66c967222456d156d585694e4a9909255b50d256322768dd25691d6a92662a8d) (br 145 (k 8 23 0x2670243c79669722570f3dd3b3ed0da4ac3250c1a5725879de759ee2850d89a07452548da267d99b39485190cb46d123ecc3a4c5419a89d464ab0ada054d1cd787a3e69c9434e4b1340cf7a2a723ed1396a424a8fb5b56a8c86ba7689c944cb0cbaa42a8a4afb8a97486a728c9723953925519455322b628c954f2d45aaacb0ada9ca5a8aa32992e85444e4a86a428a925465394852d4556d2e9150ab9292a8a96a5d0aeb4baac2ce96a90a728cb0a44e5a43d131f689a1eb91f47da27a992890ac2a8ea4910d24ce062a7505d8688ca1ecd274a921e699f689a32b79282eb6a72a4b0d3dd0f8d8449728cc34f727290c3cfb518b9232b72068ca8c6b9c6779ee87c6cf644d5aa5) (br 163 (k 6 17 0x11b3bca2c3d153ac86a331322af740cfb0294cd2e56e46c6ceb23675c7d2b3be1a46d2b3be32899137d9154661e516073b) (k 8 19 0x23f452b625745879453ecd78f91f89c94a4a8b39151899ee7dcb47ba3675925879f72129e75a27192a2899d61748da2895d1519869ef15069bdc90bbcfb24a969f6e356c8da8a7dd44305ee71cac5b672a88daa2a431f23eeb86871ab70d8992d5151348469c960658545555515253987899112691f67baa48ddb55125697a4a899f69b34c659865a932569828da4bad112a48fa488d24c9d4a4ad2549328d8a90d4b5134550f8ccec86a567794535e3e75a368c8eb5161e7d91989a2a5148692a72adabaa8b3923689a57254b5191454956348512c8a928cc56775f1398987bb7b0d58d391ef2d484aac568a525394951956e9e7587d9d6495de34e3f0d0ef34e1a8abdc9295a60c0c9c945456428cc3e7753))))))
(br 202
(br 172 (k 8 22 0xa2aae9093b8aa5acb28aaaa7a86a2a3dd15436ae9910d485976108aa42cbb09214b6eb472168aac28cab48783c9720e92158d4b43d1e659d4952d4395161a2430d43d0b546ba35e5a1f4c38c9198a89384990b0a468b5a2c35554f424c548ac66c249d7b1455549586a268fcb5514f449d2d42e1aae90d08a4898d3f44d3d5a92b1927a9592db39ee4652d86a3f154c88fc2cf7464969964b6ce6b9ee8fc555b2f25e5164296a2a8c89da570d466c22167bcb5614655b1713ba2ada464a4d850b21e34a2e7b9de8fcbe2aaa8b8b0a409532f42d199e85e55589a068ca2b2f25f7522e85d5e5ac1) (br 133 (k 6 10 0x25f494ac6095a8d8eba4855394955d7332d3333d1d6a2a2715132568cbba89ea1a96dd49545636b0c642a6aa2850332ec2516eb21) (k 8 20 0x4846752d86a1e496437925a5697b92ae4436369e95ab090392d2492a436921a4cac256a4b190ef5ec9b34e92cc9724c881c4c6bd2b526a2bdc3c676f2a4c364a44e7a44d0d6665a33a5cc350343e42545993dd0d8a8b0a9292abb0f436332f10d21ac0d55495a64a87abaa8a8a9e9795a64296a2a496321035a56389a1e86a9325575454f4bca932d227194545a64abac865f5f10d455214b63640e4a515515a52dab90f1454de930d4f52d464b39ee86c54a2aaab0a4b2197d4c525458aa7a90a5a8c90d455494664a17b87a3f255252d4545552dbcb32a4c3487a9e5455d8995b1997d1c516ea4854945519b091526ca9226ef25b1913b335f66ba265151586a1eb72325b99c549de44d6e8c9ee4a4cd3749521454bacb63609b2e5ef2544cfb45519568bcc94a4ad254d155d13ba4aba5268accc5454cb58317)))
(br 208
(br 172 (k 8 17 0x13d4b5432b4c155d392726095b171132b59660c2c86a3260a72568c12b62f2f10d9daa62171543521a188acb53d486ae1cb2d4f6c245c5a9223292b0d485239ceb427aa8a567ba5b2f8aa724e64216a758e5349225cce521455518689799775615154b53d8c9394b49cc8486a5b19a38b0c5539485192c224c36460d35ed277da2681cb487c541a4912e6728ac348695a60c662e75143245325c8978b4912e67215a9cd14e590a7a5144aada3684ac2c36322329951c8cdd4c1584b0c8c659270b6062a8d2861255a584ad96a7203492a3aa84b95b94739869454be32a5) (br 133 (k 5 13 0x22a992b4c133ac6aeab6a1ab0a7aa8a2a0aa72de4a996a325d22a8d) (br 139 (k 7 16 0x1192323eb52c0c95152aab687ba2687d142cd217bab7692ab792f2d4d864a1a6a297938d9b259c89c973455b5550b99cc961a28ab6de4a94e65a8ca2a5d08f9ef695e64a22725244cd9ca1a96a2a4b6327524a466724b6360af7b9f689c944eca15e4899c9730d4b5195b9395a4892e45cc852d4655aa5) (br 145 (k 6 15 0x19a8cb0289c951505b34ca7c3cfb44da927aa2b523ede64a968e5544b986a328a974435372cca28fb791f666ce64a90a326062a8d087a26b95e64a968bcae5614b5994861a8ca2a75) (br 163 (k 6 10 0x2330d2a28cc3cfb40c40e263ee9e759d48aa4a8c97249515464ea2d22a8ca3492a32a508fce52b4861a434fb92a5a5a5258aa333b) (k 8 17 0x1a7395b5454f64289c0d0f099a8b255c95d32e42a88f72fd1f35d7b43cef546730d272abcb4486ea9eada52a5a92c64a888dea5528cc544850f92a7a8da72969396a4b986a323dd0d665198a9194e48aa448cb3443e4a9ea7286a32b93a9254f52d4550d28a96aa29ece51921aaaae44e522554e566939435195c9d45a21f254e51b2725cc35194551a20687c950d0a35ee1abaaa3392a454672349532d4654b2f20689a1e12148a57396a57986a5a5b6328a84eac69ba8b395544350f4ea6f2524abcaaa54ad2a2a73212732d4651597d7c96a2a6a43ed8e2649519a79d64b515a292546d0d4651546925465133ad635148ca4a56944cf529554951524a96a328a97492a5a8aa327524a8ca2a8d19139672a2aaabaa5a8ca4a56a967753))))))
(br 214
(br 133 (k 5 9 0x4b45b982eb15575ae4cd18265c4c2af615b9322328999a990ea4ad85964655a4558359) (br 139 (k 7 17 0xb5554c1149576c60abd754b792e5552d5499da272514ac2a3e335473dd1f16aa592aea2d585b693b276b1a26a5336bb391755296a2875d2a49d99b39929a5b6aab210b71fcd3172992a5499297b57e723de363358160cb49caba9695a92c644c95a608b1a774992c544c94747c8f28f2d4cd219c94344d0f585494e5195687dcb5394658359) (k 8 19 0x4955d4852d4e48189ea732587a3286a2ad716392a3669a861436bc94ad5cb32485538122b6d0b0cf53987b0ceb27a8a9157da1b130aaadb792f32d54477a3f3924b498692d4362624af724b374fe065553d879754b53d496324962b3b0ef47d378685ca930d455ee819155755587dac4953d4b519435ae3bd0f61a2a52702456da7592546626435515253d55455549869395253d81a2695c948da272d465159dd7c40c92c3d19435ae66b02b69d643e263dd56678ad32ca4c356d4648ccb53d5544de1a9fa3281c95159dd4c4653d5852d60a721753955547e72a4c3486a072d4f519132569576090da1c5677592c29c93967860c352d2371521e21f633eca9c089cc3cfb89c96e20f747d6e469df0d4651325a9ea3e8abec8ca730f2330315abaac29cd667747)))
(br 172
(br 82 (k 6 11 0x29240ef32f21f552aab6d8481a8c44ec251cb497ac296a8aa490b3ed13a1ab4b6ac2aa90396ce42b52d6165f19145554a2adb494b56e8c9195184ddd130e2e26f5f2365eb728e730d) (br 70 (k 7 20 0x2e48b90f44d5a40ec29cd14e55b43c9725b996a8a8a244494ca721223ed24a12e5512653913220a9345ae939323616048a5176ab6832d14bace70a4e450a65ca292b732c57a652b0d0b732eea23e57982819964add6bab6881d0ccba2c653d2ae658cb47e8632cad2648cb05579d8cb24e16049a4a3ec18b9194f44ca32f72ae65c2cb0c365f15) (k 8 21 0x466c2cb2b4c11ee56d0d3912d9c98256c5c2656e30ccd2b596455830b25a8688f2ac728c9829c9195692d455193048cab62f2f25e85a7632c9da16c12b4a1a7e998b995d869240d0b048af6fb8ba468fa0689a2b2f2568f9ee899618ad5c3361689a06cb15532d5a5596915a8889b94125826a4b94c9a54bec3159e9135567222a5bac2a19245e497e9543ae9ca43d0b15f61aa8d481a2ab0915a1a8c5caaa96a2aad172aa9cb39908a4b62bc8b951a861a6c2aa996352aaba96aa389ba3e5cade2f3909197aaab09967291f3dd471cb3b9ca649cd461a10f166ea10ba5a9e9ddd61a5d5a58a90d4553dc292b2f103baa764aa7a8ad0c32eea5cd498a97596d8415d3ea4f0d43d1730c9da665e1dd6e30d2340d0b6589da17758aa7a24e81a2b0db08d4aea7a96b0432d4385a1e32d1f4ee2a4aab63275)))
(br 82
(br 139 (k 7 19 0x1195d43aa1e6bc9457d1992ce4aaa4a2352534e7290a5b1b24a2bd3b3352d7ba324e5194ce1e89875b7a72a8ac289d5ace4351a55e58d2d54561672aaa5a148d20a4b5a49128cd845cc961ab724a96a324852d465ee899f6ad) (k 8 21 0x2a4d3819c67b9f687a3289c95431614e61a7da1e8c939466272f161869ee8790d40e5e89c6c2a53992a5e8c91925f2d25b61292bcc9539869ee4362644d1f43df6b70a944d1992a8643e7243e36233615d47da2687a332530abaa5aa2ce65e21a8cd857521aa2ce487a328dc944e61a18e063be1ea3169254e47e7b09f4be067dab4a29d6879f63ed0d4e51989dac56aae8d89cc961e899f6868fb43d8628ab1c351b2c70f3ed134665f5f1254e61a46d2f819ee25e5fc95195545e64a4bce3b0a730d3dcfb44d6e25a9c91b40e4a40d46753d8fb56d4c868a4a730f3dd1b465133ee4a2730d46549b0903ba95b4702e51f4ad470d43d139ca5a8c9033dcd33ecef47d134664a15547c35133dd0f8d8495214491f9c939495730d1167dc4d192eaaaa330f5b8fb4655b3b))
(br 70
(k 8 22 0x2e4bc9035b672baac345394a2aa2a49916c459395855d4919c8e55d4911f551665321a97206aa89329cb0375614ea264590992268abace5494ac353d1ae57a6e9c981335451534f5ee1e779c653e3e525798d8cd47d1b7b8a2a874926579869f62730f4362644d0356c35e067dc7ca28ad5c93912f4566bde2e43d1f46d0d3ec5ca7313a98c29493e9530f3ec5c942a4c34bc9529cac2a4c5e8e53c86a1e54a06b490f47d1740e9345176698d34c95ab92062eaada435f5ee1ecd97816ecd2e5ef1744c9eaaec19a703139524d34ae8ac088b2ed2b34d730d9dc9485a2e9da1a45d1348c30cd78ba26a9c0d3b9292b19119a8a4ab0a7accad24f52224a4cac285aa68ac09bd125b18f3812456d15f879eea9d148d95a7da4b3b42e9315)
(br 22
(br 226 (k 8 19 0x3ea87254650d4b4abc54454aad2a327521a81a1ec31f6899454959d5d555868a987a328a8c134d191f8fb5591b44d0f43515464eb2f23e9ea2a4953d46515288ef4647e3ed5662ceb53ceb6b11392a3286a5a8a92d4550d464ea4cd156193d1f73722b215e486a2a8c9d65f5f0ef4de1a81a1e7b8f75592d4550d464f73a88aa8d1b44ccb30492a328a9447daac46626759d65f5325a9ea8ab688a95496e95193a889adcd321aef454a946477a327597d1c4e5754b515d29255d5152b4c12aa3222b1b0f747d154cc952f21a879ee8aa5eb72b49ca06cea5ac12ec5c1d75551642a4a7a44ceb8aa5a8c92d4345aa271922675c54eb0b) (br 58 (k 8 16 0x869f6d733486a2a8cc4c50e1a8cd3ceb10392aa2496729e9753950d4f45c99aad909794e65a525511f4992462a69515496333b119a790d4662675a2a4e53d24a86a7b214b515466775f115466264669e758ad24a8aadc86b4cef466775329e4662675886a5a8aadcd33bd199dd1caea5a8c8a4ac2aeac696a43756161a13b819f689a1eb921a8ca1e899f5819289d9d7494662b231a624aaaae4cd6056e1a5465723eb0325555154c9494b4cd4e58256c5c1cb793054996975584ad909756163255d133ae2b0b) (k 8 20 0x46cc128ccb50c5695c9fa3e5fa1e778fc3ee1a89a2a8ca1eb71199298265a7c86a7a44d039297946d3996a328addc46d157b89b6b97e879de8cefc6b919879dec3206899254e61e5144ad559d8690d8c90d3dd458acbc555495a64ab6aa2a294543e729e945908a94e65a8ca2a1f73728b2119d9292a5ade65f5f25a9e95589955a79d64b50d4568a2daaac353d4552d4643be1a81c96775305cadcef869554f4a94561e81a32455bd4b486d153d1f687d565f4704cc34554f4a948539a29ca8c8fb8a96a0f250912b926539465796444c9f41f6928caa3a929296e0440e924ca73454f4a4a5a44e739d92c8c435151732f5ba862d6722bc8b224b9284a3a3e7ba2a99928f743d038d9155153913649c94f60cd7b973254551956915395694e52d60c5c32a5a9e92d7292a5aa1a23749265993ad138aa330b)))
(br 226
(br 133 (k 6 11 0x5d4652d4e528aaac35494f475a27150eb33e924c9532d464baac22b4a19e8aa9cb995265a173752d6325861a55d133ae2a75) (br 139 (k 6 12 0x173255d444e4aba99b394b51543492c6458d132fe4a96a325b593464eb868eb8a87ba3e8ac9496a2b1b2b496a2ac1bb975394a4c352d4642e5ee8fc95159790d44cfb14986de56f40d33455865d) (k 8 20 0x52d4353c50d5792a9e5a9f627b1b2b4ef4c8f755896a2a55695193addc86a0687b0c7da260f34555495525392e61a5ee1e8ca2a2268abbd434647e454b53ed5658cb52334f3ed9e44d0f435151d689c64eb2f2068799386a328a90f43519454a258ceb19a89c94b53ec86d3c690d88abbc86d0ca7a27191f9033ed565154f3ed9e27b6344c86d3ceb6b0f747c8b929f68da268ca1a96a2a525393a8ef4f4e345586435391f7372668ac857910f92a7296a1a8aa327597d7c4de1a81a1e7b90f3bcf70d8f75591b28ccb679254550d464ea22aa346d1332cc121a8ca2a4cd3d45586511ee7daacb1b3c8190da7919899d67597d4c9ca862d4fb27296a6477aaeee2dd6d50cef34d191eeab19a5cb3ea640d0f619254850d4b539464ea1dea1c350344d0f455191de8c9d65f47)))
(br 58 (br 133 (k 6 12 0x246a89d6b1dd5611553973244c95396f23ae932d0baac289d54e5434b0cf572b4c8425ab9336ead292ac2a271925a899d715) (br 139 (k 6 13 0x2b4b53957510343cf7b4ac22e6f32510f5cd242f73b44e4a48aea66ce43047f2ddf67bcb46ba7675c541329125aa4ae5810ec34bab0a96a4b19) (k 8 17 0x87a1a7db5c8cb344a9ca1a6a1ae47d92a7286a2a8cc4c4f53981a36525435561a8cd3ceb2eab4af24e5617061aa888fdd4b5a4aaa9e8c09723ec3469c0e4a44d0d54486a3681de539969491e4991a47d2462a151586eb0d44c954b5a5455258ccec6b93d4669e43519899d68a85d4e54961b394f486a7b211ee9ccb519456775f2064551989919a79d632cad21a9eaaa96a2692a2ab713986b4cef21b199dd4c6ba9e40e26758bf47c86a1e89a2ab734cef466774707dae6eac29ca8990346e5a2369cb0b038c8539f7754852d57499584b56d5858682dd436b90f50e9e9da268cae48c9f61fcd3155195c9f426cd333e067b8d753e1e89e064a352c09229d9d7494662b23))) (br 133 (k 5 12 0xad5d52d4f4c111396b94183455d59996a7a65254b51137292b0d11ba4932cc9d689c548a96b19) (br 139 (k 7 15 0xf75e5751ee5a9d68997944e4b556344ed6e56d2417257bdd4792a2687983455b434d8d5147ba8ecd92adb3928a5b5f6515ef2d2721de4da3cadadc32a664a5155baa961514a2ce5ca4e52b0d12546d6d2b6924cad2ccc5492a1b19) (k 8 19 0x72c351324b15464a296b0323690a7a8ca730f12181a2634e1a878cb4951b34e2a8cefc1cb396a4b95261a89a0687a328addc6b9de4561ec312146e060af92c0c954e626113a8af7254e61e1492653932d14a1d542056e69b94a2a561a436322aaa8922a2c3cf78acbc44d035256992adaa8a8a23e95c350343e729e89cc95752d5694f56d5164246d1396a328a90d1f737232b4a732110d9292a5ade65f5f10f4568aa797958d37899d62ab0d15b86a072527254cb519456775322a8fa5a8da42172a2aaeb6a2ab73be1a8c9214f4a94551987a0611577a868cc34eb1494e6a28cc3d033ee5f470d730c2a61f4f4ee4a2a2af9df0f4868ab69255b5ee0c72539495899135b5f628b0344e5a34aa8a5a63cb358e924c869d14b9bcc94a4aa2e51329586a321ee24b497d912d74eceb44cc3265994662b23))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x1004000000000000000000000000000, 0x104921d651b480400000000000000000000000) :=
(br 88
(br 131 (br 119 (k 7 13 0x245415ac50a6d2b139526e2af956a6d14579a71353c5167a9ca8e71a673b16a4cd5192ab2a6a8a9ac6443d4f5e5415268e718c5998b5514c59e871a673943e6b211224d545315332673b8797b14d99ced5b2ae8f0d) (k 8 19 0x8c90e31556284ea4b4932bc28a6acb34d17211968c8d244ab2286f632ea6958629365ba8c732d4c128e95abc4d90ebfade978be5b95ebb34cee1228732cd3458934eca11176b292bc972ace0487aecdb0d15a3a89b49cd3465474384f23c6f6b8d3304872ad4e1bc309ab46c67645223c8e64649b1d4c5519823056a8f0c5546be2ba8e9d932438a3d3c9e21cded725ea70ea339474892124576af3b8c52433510ebcc951915eafa5e0ab23c65272351e37935484f234f02772c92711c6b304cb264156321564e4d8a3b5e879d58a8f09b878de57a8e87458b5cbcab28e8713924d47439bc4952151d0e62c3c5d8874861e594c5af88737b5cdb03)) (br 135 (k 7 16 0x71a8e536a3892a3792e471aa3590ea5c50e2868debc65a4676224a51f4b96069a596b3492922243aace97d24992e6a25ee8e2bd5729dc654579526cb2511a2eacad6afa5c6f240d1229f716e57d3aa9a535325ccf4438cb46d4fa89c69984cec643d254d26471e264b35103a2a6a89ce4898a2bbd5a19a5ca734d4d67a32dc72109db94b36b828493acaca4cd0c516e2c4932bec95df15) (br 129 (k 8 18 0x65d1cc12b53914d24b714ee921f632ac93232e7e4cd3f51efe534cb07751a9b2509d659d4a6c6cad14665a8e32e7e870b5434da3ba64fe43535494928eaddac6908abd7c99aa2abe9c2718a46d1e9a51d5f9d9322350e770faac90e81478c123c304912751e538fe750755698265d7c1dc6747cec8d8ce6591e8737b5c9ecbc9293d15747544a89194b465c34a7a39cb273b8e545abca2a6a2955a535654d58258d452c6a7a8a4ca733d27b792a3655bc51b14a78911dc7b9dcce4a14ba3a672f267258693d4d452a66ad08f2ae8e9acbe42ef) (k 7 15 0x24ee50aba4ab1b5d3f49caf72c544962aef2cc14928a86d74bd275944bdae93cb4937294e5995f1b03ba9e182e593b8c93c4c8b579a675833b8d133ec69a7675aec71a0c2652f2edc68d97269b956e1fc92a5f3f182bb2761327f28d97130d2cda5a65c6dae51ce50934ed49a68af728af4cd066badc57a963da663f9a6518a32def24cc94698a334d432f0d39d8d7394993484cd1ce557b05df0d))))
(br 154
(br 138 (k 6 10 0x25ea1bbccb34cd746ceb2ae35e5e6593255d4324ecb7193d15e49a42a4d0ddf0f072c9cd765a36fb) (br 125 (k 6 12 0x206839d43ae543f57c83ac68daac86a4a9096e15e93b2e4ea7c8183a36c524a98a363361a236bb2e9891e559409335109f83a1ae32433d) (br 134 (k 7 13 0x4bd4b14377a3646d27839d65261e49d6346d2f52cb8ac6efadb142e4b2d658b6f05dd9ccd52d122ecb228d7217266c1ccbacd449920e4fd763346b21d592254910f518790f95b8c839de4ca32a58a6d2519979492659b33) (k 8 19 0x17baca5e19a97c0c816289cae35bb79c13356735cc5206a24c9715fcd799c1c52c87276a4cf5ae57899b1e5e18b712077f35d392b699a7b3b83c9441d4641e4a5b866ab29cc1e6618b039ebbc27aef55cc792bac18ebb4e65ae31ae32d8a4c84ccbccb2e67b3105d9ae40b14b8b129c912499d49cae35f2ac408ea55a745da9e0e2de5caed39718534896b959b88759cc1e669ec8449d3f6b8d7839c675c6c0c19fa373d17f5dd4fa5a429ea7f336b95e14f254cd3977866a429c93ec52ae63a36e32e25da733318ed717199aea90a373d83c644ccc54bc53c62baf2adccf4e35949e9c75f27a629c6b2a1cb1aaf4da494f58ceb5bce32c7335c933275516a4e3625329c865999197592e549a8b8d65172c50ccdbd635469aa189ddbd7b58ec225f033bce34cb521d73b40d733d9891b32c50a0e81cf6430f))))
(br 82
(br 113 (k 7 16 0x92c350f0992b53749e128d8c77d9254b48b2049f3be0e41e322930749d1b8688c9de86c1cadaca82cd24e9c8ac9a57919a93a2472a569986a328d8a741df64c5394961f2f24a15a5ba1b2784925878b728249e5a92a32c73be0f13057a64ad46cb72733749e125651b4952f7d88cb1c77a932d4960e79) (br 98 (k 8 20 0x27cef2cc668a48e3032ceea3ca27b91492dd12388f25c8b9779674d10d8ca7210f97a3cb7a49a483887d2519478e2811032dd0d43e92435128c9074892122cb39c90d5272e5271a5250dbc9312e539b790da88574714f90745a9240c0c5199a89c34a4a8a34a5a98972ef2cecb8916677a1a40877d750d204ea2cd5646497a26a5c369b7d1de1dcef29cd72428f83890bbcd75b883a1e9f2429113c2125cc0e0e5ba2c92a4248bbc7951dc477a3284a267595e6b90d46521839079c83ba448b3bc778ee711de79518b33bceb5bd642dca386a3624289242b94e60e2ce1341) (br 93 (k 7 16 0x434a14f95e69c1cb726e9794e093288ea9d93c3f232388cdb296e1f5469f17ca7ade4665f3383b1c2044f17d46ac94f18f2f83b5c12d24e5ec727d2183c4c51bac41ebea19360893b93f0d394c75bbec436a2819d624b51595af0f) (k 8 21 0x4ea73074953112183890a8a9dc1d3749a4a98bbceb159274ab4ed45839d71946c484cd8396e92a364869b0d1d70913131e066b9de1deb2cc6b30f1de699256ba3275a125ba36879fc4e99a9ca1a6b93990a328d9d63bd2731cd7818eb84a1e242a2c1d09a0a2490a3298a1a929094950d4b40b4992ae5e668b327cf240d2d434ab90d1c20f4790a3284a4b7d25e8d9494b56e92dc53a10d424fba6a069dcb83b9e4819f6cd4490f4254543426299496068d9214e525839f64be134dc6898cbccd485390ea869394ed66de1de7d91b27cbcaca967928f21bc883a672f104a3a1a7dc8484b36823bd431ae81a3684a1e209f72f0558839597d644c50d779094f966cd206599e6ca12b2ada62daae50559486670735d1b19aaca43030accce0f093eeb62628ca3684a1f2f20687a0e7920659a36699de75b36a2a7))))
(br 76
(br 166 (k 7 15 0x10746d0f565394254f4dc84cc44eb230d19aaca7298a3687a126461a434128f25192f1e4ea4b531c899a43697652628da124fc8f86dd48ca127da0e87d1484a3227e0e86c968ea70a7cc9036888da26cd24440ee34f2e579928b890268c0d138ccf45154f125ccabb314e61e8d8ef8384959a2e90ec718e9293e8796ee52ce1224e8dc1d2b8c8939965bc4d5912b35cbc729a2509745b9666892b50a1e1ae3) (br 178 (k 7 14 0x10941c84a0ee321a9b92f83ccc81a0e89a633d1f71520e7da2684a1a2bcef41dc68a898a128c90a40d1943e7aa2a9c8c9d69ca6287a13332128cb8c86a1287c57724f4839f684a272d1f7311c6a29cb0d25eb0aaf15ca9194250d21ae34567759) (k 8 16 0x81a1b2514e99a1286a14e54548acec22b2f12925b3aea4cd1551a263ecbaa27314567a669d4435c64262a5d2f221b455393a9e9198a9195d4e54244c51371c352d12f86a1f153a8a8af299d153d0a1a1a5e65aae9dc551a28ae3077de509465ca86c54bb5910771a6624b0341d134c4b59ea2a35c71a2b2f1c69edfc4eaa28add4c29158698268d848ad5ca2a7a4e8eb07ace545668aba9753aa4a4c421eb9cbd07acc35257190d2b2babed0f8ae2441dc699881c94e344d079ea2a4f481aeb31179545c70d1c66993f7d9df15acdf466a96ba90d41d097190799858d4e8da5b0338d0744e7a212c74bceb3bcd38a9192ea7293b2d43497a1e77c56b371)))
(br 160 (br 58 (k 6 9 0x90c1c4e64b0344c8198a89cc43157244c345ca1b152ca62a2a10ac58687172c248a8ad314cd448a49547d4c4b241cad21a59ac85ab1d2b40ce545466c361281) (br 52 (k 6 11 0x45481a0e5961a62a2b490c5a4ea440d0745693990b74e99b0913d4550e41d575912581a2640d139885ca92ccb14acb8d3386883b14cd3061230490d24b94262a8d) (br 46 (k 5 9 0x6295a890c5a49648a98b5922a4899a5ac2419b252125539576494e571889204b9629093162a8d) (br 40 (k 6 11 0x5a98a56a243ed0d31515a49644550d2cd644e9156099b090c5274d133512314891c4d12c86895a59ac8e5454389ca59912c522ac1336121cb09496725249340d728d) (k 8 16 0xa296a3298a514ad8aa24909254c50d31515a488ad2732590bb454e3439569d99b0910d2ca1221a59425575915a538893149d33484a724499a713055e4e5091250a15a688e259225396590d28a72d1d3d81886a2466924b94e438dca42c269a1495e64aa298a90a2a894e4728c143c249088543ae6e21df0d1f6899d71546d0341c93a0f099d8ad31471344608e262c2539272669244eaca8a98a8910a81ae5568d0b284912525991252b5138910d2cd6438d1543c272a1122d61287b283d2b5492770916856a2416c26e20b2909ca9cabc57d248a9824ea142c9129cb2ca3a7b0318e819ae939de83cec81a1221d1386a424262b71468868c5a485a5922453c2498a1a8d9254360e31ce58493d225252ece581a355639))))) (br 132 (k 7 17 0x15f0735c72cbcba8c1136ca5171a3f865154853088b3450d40d753a8a76346110d92b4aca8aa6690aba9d5261d4451552527e81d151272d1c68a1a2ba2a99b2521b7551481b95775113e599a23457672a7441e5ecf9a66bab2a5a36879d7331ca3450d3962639513ba8e5276b241cc166872aaf0f2de96e3) (k 8 21 0xc52854b10272b347d655811a3615e449165991a431626a5ae44ce0e81a1e97d24ac90746d03ad8aca930746c83a8b0344e8e2930746ce599c8409d3c9728531420763605de71a369d9f683c9692bcab33d2268d913a3834972d2a14c59ea673928e2669ea4a60bbcc72eccb0ad3152532cc1a48d25cb8ceb87a36484e51ca5134462d6462a4b9927389176273476346962a4ab2a674981cc4b88ea18aa34cc51e632f4869218a6893a89bc86918a34a444e90aa288562aa2a113ad132a72af3490695258a49ac88396ec5242a74cd730d0a713e9cb145d94e62c1e062ed476384e9766098b036b9d64f456983037791b49dc621444b14d12e4c186a2719)))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,true),(139,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,false),(160,false),(88,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,false),(103,false),(139,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2.result

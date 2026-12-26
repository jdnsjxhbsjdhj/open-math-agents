import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H4.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2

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
private theorem closedC1 : ClosedState 0 238 (0x401001004400000000000000000000000000, 0x401c4009000000000000000000000000000) :=
(br 118
(br 140 (k 5 8 0x96cac96c7cb726e1b7598fc2c859865f99e6393b4e5b70f2a66786d1b69566672b6ad317) (br 155 (k 6 13 0x515592fd96217537b9ae2b30b4bd2375a1ec746c46d0e4aa965f93e27def3f0d32eccb7b9ae75a372b25a8fa766794b3052f69a1e47cbf31e1717) (k 8 20 0x5fc0d5345c9792f3b8a0b1d6d304cf448eb45d033dd5aa90db7b9394be0645dd6d30aface5cd67abd052d4cd3f4e60687c9c112f76d966679966b899b6d3b87adc55d6b9fa4652cbf5c53f968892fd914fe8a5d6770b19e4bccf4d8c732ccf3de4e33c67aacbb548678d6f74bda64fc9b598f79185fa06d318e599a67baa63e2a5276b927544d331cbb32db635e3625a54d14699b71f4ecd78b814e4b1dd536396660976a90c78fa2e97b4c8ba6dd613b51dee93a2ebf28e53a2f5f2af3f2b29f98956591a2a771f85cac31c8e49cfa34ca92c87158c59c5ace599ae32db691a364ee2e2d6aba76f749cb345e1612f698a3dad574e64e59d530318593ae25486154c7749deedb35c6987b819ae34ca96dc5c49db691c3ca3a76a2c2e3f4f12f48d2736d3f42d8e5f8eb24dae8b8db2569fbac85c5c4bf263ac0d0f8fd0d69)))
(br 148
(br 125 (k 7 15 0x254a595b47d2d5155197a9a8da86bd35c2dc4ca1c9d97a79256ce5ad4d495ee64579acb1c5ea6e8fa4e16ecb2f53b87885cb51f4ed8e4bd9e33d1f21f2f52ea6d10ee328952a5124da9e68896d3d554951fcc8b31124ecdab5294a7aa4a7936bd3471e32cbd47f0a27297c7c53d6d5549543bd8d728296c7c8fab739277250b72f50ee2db25e67a3663a86b9a760e1a2aa32f58e3f2b) (k 8 18 0x1455649ce449ce1485ad69da73791a6859d6da9a24be2ed4875cff3b3710ba8a829c8a6c2ceb345179bdb429acb859ae42dee8ba7636d634eccf16dabc2e3f671ae699d68b90b52d3b4e4cf35cd32ae9fbad2f45e3f5b0f7b3aa68b8db5446dd1d3b50442db68bacf578fa9b55216979ee8b8db33cf758d5334ca0aab3b42e3f4f46c9f8bf1b6a9c7e16978d38ba4e8dd0c6d9a667851a6c5453351aa48fb84d30d3166d2aca8a665715b5775a6ab570a9614e255f52c8e24549c37f1c2a8cbdee17ecb5cd1f13f7b9b6acd5d3b50e162d2546daa5ab3572a2c2ad2accbdd645cbf1b6a3ad6d733e372b236152c2b6d3f8f99e2ccd131c24d52db8793336cd32a25c58554cadef25))
(br 168
(br 125
(k 8 17 0x3dd962b54f8f9592d6229db1c09790ead8f936b9de59158543a9953b8af49793231cbb548b518e99d688faae9daa430d2544ab499b891123e88aecb34a9a919e93d8442cc733d433c8c270e457b2b19159d4b8f92697a4e6b854af4a32acd717a54aec54956cb7b859aa454af59f03095dc4874ed522a4611c55635d6e5998630643a9a9da049daa40f66360429d2b36d55120c6aa8a2890f48117553715a8a71e4815eb6cab9035d91223ec7859262f59ed1)
(br 146
(k 7 14 0x52a040aaa2a96e289095bdd123c93240ab422d120f6bb1b71f46c63a56f717502b507ba3eb5a8fad4c8e247c933c87bab5024ac5f98667c0cdb4483aa0495a24715a9b45d855b6cd38f8bb8d863a2497aee0640d1b67833e670352c81cfd4715f2b7baa447d3329e1e2ee06224752d59ed1)
(br 140 (k 7 16 0x35ccb0d75d9396757f5d63edb16752cd336cbf35c9ca464e5266b1847517e898f91f2bcbf4fcd75d97114643912a929454b443e9a2548eabd67c0c95a0632cb51d45aa2450e56b6aee3e47d4e35cb74be66eb18e5ba9e1a66d97f2b52d3f4ee3e47d3f679334ee1f0b) (br 161 (k 6 12 0x63cbcd74fd76eb1b73324c35d770342d270d16d8af29e569f8ab24c6dd1d532972f818bf36d4b3ad234ee1654e1f1f) (br 166 (k 0 0 0x0) (br 167 (k 6 14 0x1ae2f59e99c0cb38d759d524096758ee21f57af70a9679ef0b2569da7e12f3f8ea448efab0bf3fa8ca38eb2742c549a249cd142ca95eb3e0624699a76db31cd787957206b38d364656a349def1f) (br 170 (k 7 11 0x346d6af99f3351d450d36dcec51d0babcfc52d321c47bad43897544a9499408a3a97751b457966854a8b5a8ef70a7baac2eb46c7bc2ca59ee53b3d522be386ae4fd4b88ad68da2455d6b7bea6e236ceb0c5a32b) (br 143 (br 200 (k 6 9 0x99625390c74cb4270ab2950954cb43c11736a49fafc2561670cac853c90b1fd32bd0bd1c92a0e2a5c4ab2d1) (k 8 17 0x42d2b28a42a54b8a046392a4c96a6d0eb35ccf42e5665db681a7ea92e7ad2069f92b5ed674fcdb548da1b6a940967d69c4aca96a2a764eeea97b442f6222b48936cbf3472aa393336cd12fe5e3dd534be7633b57a293bba868dd673790722b43925502248c259d034fc54a172b448a9254db4fce25d52f688a2a769fa0497a737121638c46f3c11024a8c20fe9f9764ba54812a4e22accf4cd4b4ed754bda22cf6b2af3f5fd1151c6d9ef3b5d52f4e6f3b512b5cd522a49a3095a5a8792b436894611498f694872970b4486daa481a04e24ed2f68840cb35694a549a33351ca9cec68ce6f3a91025f8c22d6baaa461207524c88720495214992d4a9273752e25d553a558d0b44855aa4816549933ce24fcbf51d754e6f36d)) (k 7 13 0x52952b6b22cf16762e5e9faec26cb6e8b4ab18e25cd0355ccbb388117e9513240af4fa51d576246ddad2f0e24c96ae09536112ae0e45aef72d6ababe9da8a27688afd5fa3957444b36467f0b19e6da671b0d797a66eb)))))))))
(br 68
(br 143 (k 8 16 0x21642d4357f923871b8527655d6e40e864ed75858952fdc3790e142d2b4fee3912fa2ec59254bf20439386f3192068b98d29f755f4bed15798c9031547fa18db4fcd145d6e36cd193ce42df722a5027095f21f43386e2d4b421c371c897949e72c0c94d4a8ace8b8d16f2c0cb43dcbe3ad7f3a557b3881754925b91740c43b4adb5e6736d16e40e4ea195756d810db2f8ea5be171a2faa2aa59961571d4881c9d331532d0f72f8925be3537b68ab92bafa6ec6ab6bee7440ceb4ad172debeada6f6de4d042d50256932075a254b0a57d6d1b7432d66dc2cab94eb6adee25d49da669bdc5d12e2515ad252675257c99a7f71cc96d0b74bb3f710e7226043988943286b6a1d37a08528bf42a5b710e4515a54b5755494a4a96a813846dc46f355) (br 123 (k 7 11 0x15553c4d9c293c0c93a16db14bb08711825ac9c6b8fb6d386822da70dc4b69c3415a6aa38471322b4c2e8b2b1965d9024febe6055f5855236d6e40d694ac54d8539939c325276969964b56d55569506560cb54a1670b1ea654d2327e7f37) (k 8 17 0xeb3ecdb1f681a2e4b53b2326da2e97c0d11a391746d033ec81a7688d1f2e46ca3bad3743d17d08d746d0f344db0db27e8e5fa5f0320717c6897c0d1b1b70f2fd17c18db46cfb40d17bc881ced1122f2db7aec45cbf8187b65881256229d8d74fd374bd23196fb2dd1b2fd0f49849db695bed0f45c8ba966dbad4f33097aa4e114a54c6454a4f25819174661e2beaa872a0aa49b2dce17db3c9b8db7d893bec999a2a9a7ebca2f37117b8b332baaad21f633d17958a93455345e6e19f2b4dc4abc92b42d56c236d2b2575722ea9a569fced7340e8a1d737392bcd545faa6a3a0743196a1cac67bee5b0b)))
(br 58
(br 188 (k 7 13 0xd70c736cbd45d02489a2a70db878d17da3681a2e254912d47d9c28caf4d1a3aec6d8d19ba2e2b25acdd8f0b0baaf52a5a922688d16944fd7a4a87156e157d5d6b20fe915665a9284ed3f3ba548bab4d1aac7c5a9d2cf) (br 208 (k 7 11 0x43c4d23d813449ba2e8793745d0fb7aec81a1e931ae87a2e36d174acd1538d743d273314f6d98e818a0b4d2738656584593a66e92bdc5c5b63de2e6a49181afa21f19122e931b91ac9a95665a928953a491a0c7c585223c9a25b9c28c96acf) (br 66 (k 0 0 0x0) (br 228 (k 7 15 0xbd4b51122e8d9f68791b3ed0fcb919384d3c191743d1b4b71a2aa74a4a9b9dd95444fbb7aec878d743d76932066ba1e8b8fb2f52d4454e40d1b43d273316a43d174cb3c3ecb0c669a4dd2b466b227e8bcdc6dbed2baac2c81842ec35995860cace9aa8a6d85855553f9b8b8a066dd854d5564af7) (br 198 (k 7 14 0x819b6a3c65912af855f4264e2d29038c939c8d6460932c48e28c899304714670a3a5199cd84c8da4466b24dc8f50c7ba54c10da4aa66c32d024712ac8c2fb1e57a68b0a7490b33c998cd3420917388f70c260932fbb087dd851fd48bd74d04204c7585395a9034ad32489a325) (k 8 21 0x68d2ca1cfd37de86dc0b4a17a811e438ab4912ae149ba8f75199254e274afa5d4d2ea4e9b8971c8823d4fbaa543d114c12d5a5c49995c44c9b43d3049a0e2b52b4912e29588856c7d37c082dd0e6d8f26092a692ea8de05a35537ac08aa346ea51ce9466fa36d17267716b57510b4465674a549bb02d1aad846b722ba989644748e933eb2c0e641d29520712c88952052212a40e253360eb6aa1ee951434895abdb0cb4c0a221b4db346c2302cc85ab6ce9d2d56e325206689b616e539ee679b5a51570ab096134519bea5a50d172330312a5ab6c8cb46eb390d19b971aa92db0a862f499245d251d0b33e325c5892d56192d34c2985e0895614e2d49433eec2254991c5d341))))))
(br 48 (br 198 (k 7 16 0xd72dc878bd318c1269174794a688631348f294d1ada9c28aa0d1d2a3ed2b5e9174894a0e2952f49129666bb0d48958cdd67288b121c29520491296f2be99116ec49c259ce1bcd1519b8979929792f3455c65a1c479304708f260ce491266da1c5a93a6831f1474ed4353eceba9b62f49174a324cd2b257371b717a2853c7c8fa32b796c2c709d23c8e26b47923d323454acf) (k 8 17 0x2c97a229e48b896ba4699657a8116e579265594e851025d8ad2876125a9ce457a91232b89895c68ab4879464e9b0874e15a9645895c4999ef619c82ca0682952c2c890b3dca74292b585c1464591252a254a2a4ba946502c10794a88a40a9496975a6933147c499f1919eb7a2b44578a724c42cd363966a31467918e8bbdc59ba55a3e90a5d45b985409c228943b89a3455a56125b39103889a3554a816f458f94e7ba042ab1f3dd37c4a3238a5453a1642cb767b454a21699a5e6599e699534fdef372ea42ccfa2ac296bec4287a36903bab5ad287bb850b1b675d0cd1a294342cd39694fb6c7d7b7925a8897a505791472d5d85ba1ebb4992d25aa717a819fc6ba1e93999715f5795b45e6db2d49474d05558f85694ad3384b70cb6996f797b868a94bd67ed499)) (br 74 (k 0 0 0x0) (br 188 (br 18 (k 7 16 0x93368ba32aa44901695e70a4d527921421649d155221d0b3dc933caf4549a224a9422f3750d1f5e851174552e6a7964ad54975534ca074ab49ba2adab09ee92aaaa93694a15abd114a5136494ca26d5aa93c8e22dc4895252c2c9315a1e88a2e96a548a2328e2bb29da239) (br 38 (br 94 (k 8 17 0x1f68f1ad191dc2a87a1767bd645192e549ee791f6759eee9a289dc7d37baa042a40da2ae21f6859ef452b3753cab42a95aba8926508e3d83deb2859d2811647912626d9e85a2ea9a2943da9b41646d12502289c22b2a31eeaf3c9f5692863de6e22ea91468a688793ed8428cf72667baa44914e548f48c95575409373ed191ee8c9e55a1527da8775328709e45528a538ab193ed342471950cd33acf71eead3c9c339) (k 8 17 0x68892710adac8a223c7f1446320c9b171146aaa292d40eb2873329336881d64512e87132aa4688da42cd33dc2bcdecf19e7badc6b90e33c727096e5987321c8a3445a57a4d527922e40d175a5254b443abe9fd64da1468cdc4baeb4f21366d69575136708a723a2ebfd1429d7fa2c94aaa2f2d1175fe8e4de66859ef4d2be4de9a43aff59549a28110345d9e7b9964656e851f42fcf73a45d903458f46da7e81a2ec292485408b3166b70bb408bac754824b3c9329da2a5)) (k 8 17 0x46d1742c57e66a3a8616ebd5f4cf9f9034fc5e94667d3c9f94a77152388f2408915eab4d1a293f15ae09a3459693351d3f28645cdb54cb6da2fc774ed2d446aa0a33e95abd1b4a50d317b0a36a44d19cc7c758879d7676390b43cbf2b29cd4d7a3acf79f8518f30b46ceb688eb35e2f370d35650340887a167d3c85e9e55a428811c56a3445d94e811e54b19102748f22a6f71366ba8ce9638e928d662b4bd2872f28da253453af53b6d867a3f334e4beaceb0cbd3b50e06fb16aa2ad251569dca2325))) (k 8 17 0x1051f119b8b02b4919614d1ac8e96a6828104136cf72b2a0a0552249945908f50ec2ac9195650232a825d2b2b4a822ccb0b42d4a32c4d1442cf7b0cb4b094351f6a2de3210e6b25c81c2d642fa2e67afa9d96f41549b41152640959504ba369c4c0ab25857d5c422e8f26ec25d604650f7b0c946790f590e14999f4d21647a9abd549e428293368d116525408812e86d38b0451966538638e17b97e67a8c20546971ee67a6c679eeaf1020c9c260a9d7a7d0749ee97a9d8e14ec7619824597e57851ec22c9368cb1d5229cbd5986097e5395ef70f733e8a2a5931248bacad30b46ceb9585197ecf42c57bde0642ccf3de2e9917118871345022cc348eeb705999469b0b1c388d2d1548d126492a5)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x1001404400000000000000000000000000, 0x444401c4009000000000000000000000000000) :=
(br 162
(br 143 (k 8 17 0x5a9c489304448f227c894c9226d32230499aca82310c2ad16a4f9224c852244993595a590c12b45d3888245d3b33ca1e16f2a0a62811470632954d0b50479b6aea5b782d48bef04c5287a56241e595e0b8a10344d0f4a3105485b12d2a0e62ea6aa50d07156aa9225a8f252caca394b39089528c22353329c8860ca53b4e507bcdc4528a53c8518f263a95122bcab489022accf146bf286b32bc8d4c9913228d564c8a648160891224811e4b88c418d655b5d1715655a628db0eb36e2ea9a177114512224d213ebf1e48591a45c6369ab485a0ea1ad5024e52b4fd5560d2459e569b91336ccf9d96e2dd7d22f671a646aa667e6c51a5eae282b2d9c9726e5568375c992b2b39b25c9b96f75c493b2dd0f59c43a5efe99856d65416a46d99e6bde42dd5a6bd265e34cc74ecb743d33a18ab2de0ea9) (br 137 (k 8 24 0x5665687ae3b910735cf72fe56a1a829ba5e94a6285112b087dc8aaa988c4978917c8c1408d3246ba4dee23f15251934759ee6996c6906b9b6a930499948f7a0a7e1af179b91736cf997a62af1b635d2b42d072fcc336cf7aba4c25e99aecbf30cd37c869cbd3f4c5234cdb635e5773286a0899206622a65e0d324d53614c667650d32fc8f8b96e85a1e8391754d3f1a72b2ddef3b13e2d4c57c9666db2c6997e17ebb58cad51e5e4be767b8cb36cbf3de662a65703) (k 8 18 0x1226b9d653cbc9993e549d68bca4999d70f19650d49979037bc8c9f8711148bacd0b18889dc871735a91539114b614297d2e267a2f85585552686297e85146312ccb62a489204f9614a3d5561348f736ceb0db94ab297c3cabc8c97956ab9a70b4990f48d4110733d0fb8953912c3a91ee6da0e3acdb8799e9fd56763dceb2cc4cda6b6a871756497a9e9fc2e9241cd336c4caba6995af716a6d98e9798a59c2d9634c5d9566996b5fbdc5fb1c7b98e59c8e072b0a78c79796b1eccb5fa1f0b9586569697d2459ceca5897a86d35f9d7038b863c0cf915e52576679aef791cdca387caba6da56a4bde46758489f260abdc116a40d262e264eb3065331)))
(br 166
(k 8 16 0x12748d795549c854ab6166b86bafe2e3ae5e28e6bbde474909cc8ccb7b93935d7e979d68dd0475aae65ca445c638d68bcbd5928dd6273176da4e25e4fa72eb31ccf276db879494dd4332d3f1a665ced23858939269d996db8dc64998ad27cd72a64e3de462a4bf1494fe5e1972f3597ec745e3230c8198ecb48d1ba095d2a4f945e5307165554e2b088130a5912238902db2ccf95c46d9a62156e57966a90a997ac35d2083e73a7112252953c158436e669ba4f55128c1ae2c6e147cd56ea2a65e5f251ebb570b2bcabc4caba7c966cb9488b9664bdb78527e6d9a6a90af9fe649bdc633130ab895b6a9a2e0714e90a488cf36d6a24e8bb5d5a257c95707a3aa64a50e230ab48ba46ba6648545d02294ad096921174e95a48d745698349091164695abe48331)
(br 178
(br 140 (k 7 13 0x59e66a3a762a4a3aa695616b2c725e9d9271532f25585acb6d711b6758b3a9b3251d1bb8ce497865a8eb8ac6c747e169396383d2426485234c527479368993149d1a4792c8db3ad2acc847db6a5ccc5da8f3b1766ba972f49c6d9a63cce693171394c98a408c713240b6d2b31) (k 8 20 0x244af11b50eaaa3c0cd71aeb8bdc63a0659a7eeb2662c73b5052f4fd27a3883aa9033dceb4f8a7bacf71dcbf6bd241b6cca97732feda3e5556b46d5775212a89294b52445b9a646b06f21af973dc7bafe93391d691a362462e204bf2c827d8e459465997e991a4910bf2bd3269522250343490248a7459a152a3dd4f2cc9c95eabc5cb997ea7c7c6dc6d0bae862bdd2747c679af1746df227451e5ea1a06933112f38b522aaf9127aae6481e15715753f246b1b1d61a0a2e1aea3cbd3b2daafaa2a1c8c5bc7d27a4c1c4fd0357599ce847df2b3aba71314a92cd035b752214a92d5121f2b3aba5995f9fb5cbb5c70a0a94e9673348ec22549116427ebfd6a0455d7eb9ac24dbe45d9aeb1d76624cc99a7f1f33254af6b3a7ed3c9c34932d29027ccc6aa49d610e3334bd3bac897aba9fa075f1b681abaab88a1f13))
(br 182
(br 140 (k 6 11 0x525312473956451d8e5ba1e8fa630b332ab84e96a54dc4210e4ca90abea045492a4eafa69a4a6317) (br 152 (k 7 16 0x4a8cb5d1f48d31456872108b224df29d063be55a2c8fa62954b52142bc930c42b4c22c8a242c92cbae85919ef94e88b2550a3e56a99059254f94ad3a5d98a5a89caaaa3abc0d4657c8626bad532693421a459ae84dad48fa74ad7c8a0d749d2152a9113285b2a506bac111342ceb65a2e19e75dae3e45eae8111742d0349) (br 137 (k 7 13 0x2d2f945c0c469ab95dc0ae6428bf3acd38fd1c65cacb4ab3434cc6d8bf2dcb336d3f49cf76582fe4e75a668db6ca5a36f94fe3e197071866dafc5dbde066a42a64e3163e91a44c15855f4103cbae2e959b61b65bd7c2d1448712a47df2ab5768311) (br 131 (k 6 11 0x2972b257371033348c9986ba8646c46568fa4e2c74b3de47491032dccb17ec3938cf5c66610ecb3ae3e52ccf9194b8dd04439474cd3f28687ac8cb7b91718b2b50d7f29) (br 143 (k 8 18 0x10b48d4722e91a8f3f2a73349c5f9ad958ad5c70adcb1b4314b95a6e93b73750bf05f96e852c88b17b88b39665bc5d2a28ec7dc469306922ccd745df23e43c95bad62647392eeafa1659e8e4fdf25dceb62571312b8d1cf92e7239caa75d1f2608ba99e792a6924c8e35912b22e813e57d2677156693550916d9d6608d7286eba484893a60ce6baac875ab339aac444fc5b95e6bc6d596d8acd0d3f4ddee51d3787887b6d5975ca44e56e5784790e9bb1cb324ea1b2cd32fc5fb3e062ddae224a9244b5a86711b65ba1d377b95f24cab48c5993a5ab6dd741) (k 8 15 0xa3a972b48d270cf40ccc4aaf27912b87a067592b43e4e40ca5aaf2b8b83ae232b58533ac917a393f133510bb7bcde473921e7593f3ad1b0bf2d5eeacb223dcd3571d6851b6699d71132e5729059d8b556572748e066da3675d0440ceb33cd78ba2257caf99ef79195f5ad473dc7bc8c91b5cdb13f5f93f6394f7bc2c8597d17db71722eeb95d24918d742cd38ba524a48534d5729265bdd1b42ceb40c45e727bc3e5743))))))
(br 140
(k 0 0 0x0)
(br 186
(k 8 16 0x12b031d5743ceb38ac295314b51e65659d8593d548fa6ecd9b947c60c0d1195895ae31f23e22d5f95e0c38d473a50c2963e4ae776a1a66d9d68dcad373dc2bf6351d1b95c4c8d8e0afac0d767657ede9baaf1f13b40b324a952b3903a9867a76a9c0cd763895d7d3b6dc9eaa48ec34125ea0a868b92f35ca3ab34358ca3cee3e3dcb190e3154347e1659b1c639966999e6d9ae7ba8c2cefad4d5c8bbae5647c9da832333c85a87179b858d4b41e76abc7c8fc45410c526ca9cbaf6a1aa263d173dc51afe172b1032a4db23ec7cae7620e43a168912aa95590335cf767a2f27aad24a88439674f2775b8f88196f1f35cf70ff0f2228fc5d1b49eaa2a35d2150332ec2576f21e4c122e93aa755a489da8eafaaaa4af31f43d1b2572349e8622355584ae983495c66f39)
(br 190
(k 8 15 0x1b6a5d549584c93a52c7e9ebcb52546c22a32b16af90d2c4aa67ca235d666ab3911f1594ee066b9b72705b95f1f6dc6eab4113b4fe2e47e72888a8c457f4e64e45c62966aac2c468d34498a1e54a3488d34d0228f2f5fccf5ad531faed2445d325a902a48cc9a445604815253a12f918c58fbac34e5e525b65fc5c409221a48160c2c9197f8ba3e9cbdebb3112baa8a9c9d172468f8fe48d525b895c8ea35da494954459d5993a3755a0c1c51d3bb5ac22567bceeba2af7b62455c9cc0d76823cab24ec69d762313)
(br 194
(k 8 15 0x352bcdc415a4092a71586575d10750d3f4de2e93ab22d5f21374490234ad46d8888f91f17e7bc2d17959235466f950f24a94a60aa31125e7ca2359aed2445e26959d622f6322f272e769546861b69613aceb2e661598f91f41d2ba7aa32f2573f12334d5e65a3f3715a95a7e4fea260c46bb292448da220bf2b3e415cea92b0826a92a92448dad43d2927be345ba929dd8889a872723e89ccd1bc0881a882ccb738952489b45b87122702a4a752a0da9d18e69a045918463a244d93a69a44599765695ea907544922c515336e568d8819b7136a65e46e6e2ecc52ccc723eab9191f46d072a4af94a56ba20671305134dc1c55a6b8a995c7d49024e679c732a1ac3334fd81ced56b341)
(br 198
(br 137 (k 7 16 0x4ec93a226a4314466e99888ea676a1d544ed47aede5815c4aad642555d449f3690f92229da0431aa818903555c552625d1664ccba2d8a2355565817555320649d1b41d11aababc1734e23e495175b1605122b6bf92746d07316aa577139d1f3116e5816d569d492b556c341) (br 131 (k 6 12 0x25e91d745ba86a8952ac92717f11566ab4926ebc899a86bf12b9da8e99aa6a192b65bdccca5759aaca494a4e6092924e94977557b9435465e556b341) (k 8 16 0xaf96669aa24ad71b0af3392766da4e4ecaec4457622bce25599cd548b93b5451bce8eb0ad7ba36889d63dd11a88f73ad1b4d93b54caeab290cc9527bc9cdb3ad1baaac3410f73ad179488d98a93a4685b2d0395a834f06b99f2f28e67a76f791a82ac82a4d2a0ab2c52ccd7958959b66b9d71113995c5eab4925621e626ab2b2bb615e672548afcad5915f5665755a495546e824ae534332e7550e5993a5c55930491d293b3e559626aad4af2286959474ed3954eabad2be919f3c525e9ba76aae54aad6571a49911f3550b51c91a62d26222ae93a769b95345e8755137aea877960459d174acf9aaaf3392bb595c65226693e7436eaaa95c47b9d6e8b126c511aab02acbaa3e76a4ecb71ef55e09c4257aa328ccb62c0bdd1b3aeaa890eb46d81446aba92aa5560675d26831f)))
(br 202
(k 8 18 0x1c5610a59c47995a4e4ae0f5512755e6e999115ac8bc1c4e8f485b32a8ad65618a89304812169d10b57d2744902b58f92345c4e9668895f8b8792a6172b05de5eb0d46468bcdc9590b2dcd3888424edf2ac89d1e4a22c88934889609031faed251311f41cafa3a6627e83ab4444e2a3b3b55c4b42c089bb4a5aa249ba97110ae93b5544e76e21c438afecea2355ac8aaa26d24ac3ad1b95a2355071aac1ea26b456cad2ee7618b5d275b1aab12b8a679d107ced4485d491f4ad5123f4bc8af3290bf4cb02348ea62982409226656a314b51ea920b742c3dd8eb56912a59544812168be65815253a2774a47cbfac28daec910c77b9d6858c74c922ad22eab91733e36b0d542bf575ad619da7e33cf7a8a932b12345ebe6296ea8b5ebb31)
(br 206 (br 174 (k 8 19 0x15538ac32b23e958b3c1d1f15bd4b82dcab32b9d883a2462ea569aaaa2151564e2665132b4ec95c4e9646c628569c6a32b31291c7e7e246bfbdd0f3ad171f28bcbc89a47079bca42a2814e8b23089d4491f34d226292b18b1f18f3b2bd5234d2b23e898a395bdc4adb71b23f0311248953074a86d1fceb2ec5295ac72464fe569b8c58fa4495871314cf8f95ea912871acd047c929505b93e53a4682586bab5fc249dca08248d15bb911bad1452a31c95d5d4a2a224872288b24e91a164d727cdbad12b69aa3292a3a14c8a56e46b90699348956b50244d0b4884093246eb54160cc4348797c902dc97f35d632c71f3a257d4be2cae222571f44435e3fc5a09413e50b4c47cc5d11aaab349) (k 8 17 0x5042ca5298a168be641b7294c4591452bad5c549252a0aa410495a0a628109fc7d3727eb1cad1154466551c4b032746e828b830e567c9b6932869bc7c95cec6298311948eb35c832a2e4b332ba48c74fd173e48130485a7699246626d22e858691e52ab8952a48ab3329d34cc51ee81b046152469292629e44f9576453b94a92a90b24ee62990c530e8291368944ad1154489c6d27a0a2e1f239204c1282acaa551a4a62b517166499aa4c12644d17454a76525aa63a5)) (br 210 (k 8 19 0x17906d96a711e57195a4f5529eaca7e44e225a45d294b57648913744ad22cd755156471664cc9a4b8b12b4b324d14a389824496a44cdbaec46aa2573b47d474449dc8ca434d27143c19a6add77223e712332aee46b2a8ae2b087c85fa57ad2444469fa1aee447ce2430723595c5a90cfae89a42de63e9bce40d2953e4811375a948206d250d514e7722d2dcb338347cd3ad0cb34b724e4915794f46e3fa14a6bb31) (br 174 (br 170 (k 7 15 0x47e82a7a969f8f73ad1798a7285e6569262b8e444c722b0ad2a3b1251d3926e499964e783894ed69949a41a747c4a724ad39a0aa2b0ae2b493958541da91f30723111995a75a9899195842d5f95a73915a6234926381) (k 8 19 0x4bc47e7615a5f99f1f56d4fa3a7e4ecafcfe0e55e6f29137488f260ce4282d7c0b422448113b97b262bda1a1e6ef247caf6056930341bfa7295cc4264a515491304a78c12290e59ee4c7966318f88faf3ad133a1988c188931a8a0f9111f4e75a4c4f9c8b82d4ad2c082dcd342c69e89839109cc7ef3ad5a622a0d2453d4b51d3f1a6c4b7267c7d374e6f2a0858c692e7a35fd4faf86325f2e8593f53d0bdce65a935a25502348714c983815a424481dc983799888144448d174475a12e64f95056111f36ef27cee5a95a48fa1698a2f81a4f15590d32de3e23e81a2e8da46a3e45a1a1a6ebc99123e2d2c0aaf438ba4685eb46da567ca2e8590b26723a1988dcc7eb22355b34d1f888a51824ed314ff72c0a22e0de65212b3156683b5)) (br 78 (k 6 13 0x1039caa3ad20571362a8a729891f1532b4cd51b8ad2bcb334909ceb59940d492a722b0999b481b65288a73ad664a9207126911ba0b1288e049da8288a73b5) (br 218 (k 7 16 0x1270a1e45895e552226e27cca5314e4a3a762568b96934d5ca5a6e98ab2d4ae224f474c732d8c7c959f2d6b52bcad33b94a066243891298e06826254156561665799c9b420862ac871c08164d249a76a9256b8ad652889ad98a723d) (k 8 21 0xc8ca541445812e29ba5693872889994444d94a7260682891a414669add2a4f9e481069a482ee6652a094950502c10311a75a2fcc1224b491f24f32311666994991565899ca64bcb22cc99156599348d6dc5796652756692a8b025252ba0aa4559529124ea186288969199c8b12694465298a72505711a4c12a6920594c92b6656950d1247d3b32ce25658934a232923e999915459995a4f4911f44722b0af2cca9339d6ad40248a5286a2e89526479244448f2489323914144922c5252a936834147292b2c4ce53230cf2629295c5821a54960541549223e57106994922a95256a2505feb4f915660ca5394c98a1a54960541549220e38144434a23294c539524165a9124515e4292b475174c11c46944652306929ceb56a3d))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x400000001001004400000000000000000000000000, 0x400444401c4409000000000000000000000000000) :=
(br 148
(br 152 (k 8 18 0x21e6b51d8934cc4aa6aee95955540eef92a4d11f2694e8d13e56a35d5f34eba274f9aad5c6890fae8639b6a91949b2fc5a952f92aad149d94528db1b68dbe43b93656aa4d14e88d068a93447a2bea8b5c6bab491dfcb98caa797e56c3cd3ae8f95aabc596c63a8f9666aa59e8e87a1403abe4d75a894850eb5d4c8ea9c4b51855a2badb4e8ae94c639f27726c4eab552274a92b5a2cb10fae95db28aa42a8e15d4c9523ac3cad2cf47eaaf452865333552b552609515e5a2091a2228b2348d136c348ca428f4d2b3355548d2b32d1575820e22cbe4d1568855757a411b62e6b28adaba75f222e7c9dc651b67ca6cad54983c9) (br 125 (k 7 12 0x2aad1132f90c32b4992d5f2599b641c7b33cc6aab6568b029318e7c966688448e2aeb6cd14e8690d1d6aaa891c56a1c56d28693ab2591b6ac8f3854cb2c0f2349824ce15b5e0985688c136cd1ce830d5a429e4d1306f2bd) (br 131 (k 8 15 0x59f5a2b49d3c842aa4ad27483c10a424d8e2ce3e90a4cb2d657ca2e71143b1afed122e2c89d7c9d559c874bd526897a35eca0fec397e97cdca3aae8da7f671aea3d0f5a14ac745c48eba42af4f2acde450d5250caea7e8baa4e115a4e91a792c85215abd22e42aa4e13e461bc8a9448ad68e742c687a8e598982ae2669be53f7b8f931cd12f57eac8bd22e689969d372c0ad55b6d09933aad7c9a25fa2eb3ab355) (br 161 (k 5 8 0xa3bdd0b3ac2a4d15790a3e563554db1f2d765868aed472b57b13) (br 167 (k 6 13 0x10b35d0f45d233acc29394bd47b39660d346e5e99aed0f4e4c0ae747566f211b34e5e9ba66bb2b49bc3f3a45d532b3853e6ab13) (k 8 18 0x45d0f3128bb5cae9f28b9a39d11a4e9522a4e12e644c6bbdd2fc297fc12c8899d669abc7727ea9a2f812149faa67cb2d5738891b5d9d45d123ada33725e6b9eea5a2e9ca8e21e85b42931d685add23123aed1c43d0b3ad7a2475d638eb9fa2e790cb7b9473e5a62f46526d2f345d66b89442ebb599bde47c8bb66e1675a2e28e5dac6225799c95a6bc5c35e6ea09572f68ef954e276d0ceaae69c8d4b32dee878659ef0f2af7f0a96597abb858a3a7373304d72249b1b6d10d7979ee87a4e91abea58c1926b9b5cd39ba838510f35e6eb9b2e4d95aa597fa09a39d26ea0a8f6d89d9caca8e91a2e22ea394aa926d272aed721eeb42cd389d6c7caa68b97313245d7eb995a592a68baa4548b52259d56be62755))))))
(br 140 (k 8 14 0x4e5318ba5edb41d0f2926da068da468b8899a683c8c41d7a81a9317384a4cbc9da385268f2f45d230d3a3ce531b2aec36ccb34d373ad0740c759a681a0f235dd4418eabced2783a367089fd2c35e72a79279da8c872fc5fc5e0687b3c19e659a6bb22e679d44fd9675ab46dc3c6d9a2a4a7eabd1e5e2f51740cac926b589332d495baeca4a068be34acad62dcbf45d5b7116e8199e7527e5e98e65c3c81d1e6e196db45d53989472aeb1a7ec718ec6b3e470b) (br 164 (br 141 (k 5 12 0x12f0891d4cb9b92f67a870b266eb40c5957156d4729e5e51a4e6bbec4cd275fc1cdb) (k 8 17 0x19f4728e8ba6e83831df683ba4a3678b6a8e70a72a0a76fb1aea393a386723eeae9fcdc6ba7f4318eabac7077bc8c839d67d8b734dee63cd63ed461f681ded6d34dd26d82fd3a34d9ee93dcdb8bccc818d751cb7385f6a18aebdceb55e6e56d473dc699c3335d60e50d5b57cf74de2f2f06b96f2350d3332dee698772bc99c5db61b6c1ccdd65949d3454f7dcc42fe665f575575799891216ae94be6e3dcc733ca3dd4a3cfd5718ead2636391c2c1f68ba766635c29caf6d96e5f9969d7b90367868d5498d1cad8587ca4459204d128e9caf41e57a8d2b45b8b729edb998cb4dcc341f2ec1917556de32cc130eb63ece9a38ab304c345cb7858e967a74ea05aa82db34ccb2dc9f345ee85bec7b99f074486de947ba67b1724a3c2c998d132cbd7ba16fb41ecb27)) (br 160 (k 8 19 0xc74e6267dcbd074dc97adea5c5c97a2f1b25e9bba41c71a1af1324f4b28c2f62e70afc585aead9f6a1cbc820d762e2693a476156d6d10745d2789d548ba3743236fb22e5fa473722f311289fc8d2714f1774ccc1d32346e0e989237db3c2fe4fdae9ccdca9abb071b743919f240cdb4fd27979233e66216f3354d394dd3b4c42bd8e35e7f2389881a469ca4f134bc3e4779d90a57cc62ef7074cdd4341e4649e5e41e3751) (br 152 (k 8 16 0x48cd34ed0b3ac85c4c85c9c24ccb4089d32c935488daed335e8bb3de7632c43c75246ea1e8bf5aaf465b039985b6c93aaa276ab96f232fccb49dee679d64bc91bddb6d121e7d855d8e2bdb7237b8d33de268d8aba1e89bde7643cd7246f734d1b678bf31ccf53cf72b51b0bf16f2f48d7a24db70f0db59d373de4689dfe175d1d6999b6344db7ba4e89a7658c93ae69da375585d4c1c4a9bc94358ea22bd574e897aec51cb7b28c23aafaf72cb0b0b77b9866d9f699a169d89a9e2fcbead70b44cfb34c99b6e363dcaf19f572f64ef919e4cccf1a6f742874c2ca7a86f736c85a66eb19ed39d8bb2265d9b6f733d5e50cbf43cb29653aaf30b4cc2de26204912a5b697aec2ee1699b4c87b3d7b17) (k 6 15 0x4bcd12476d1ee113853455991a5e8bcdc0f73ad7a68adb3791a369d9034ce2f793a54f55422e9d24ce14ec69aaaf9998bb5b4e134d27a385e9a3231f33349def13))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x101001004400000000000000000000000000, 0x4400444401c4409000000000000000000000000000) :=
(k 0 0 0x0)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x400000000001001004400000000000000000000000000, 0x4400445401c4409000000000000000000000000000) :=
(br 170 (br 152 (k 7 15 0x46c5bc3cf709d47c851226d349321dcb21ee8553c77236af55d1f5488dad631fa55f672b49a4b59a67ba069223edb33cf768c5c4a92236d3f31d021b71b29f6b22ea8a4f61548db22ee95ae9260c93d85a30b15746d498bd041ef6126cdb34e2635ca733df685a1e42d0f33cd78b90f3ecd333d178dbe453da2d69f28baa62a54f54d1722e67be63729) (br 148 (k 7 16 0x294f24c893aaedb54d173e51254ef33953cab889266728dd053b0615b68945c7bbe46dde4d19c88dae2db1ae679eef945e831f0f74d8f749d1b5fa9e2f688a4edb1ee6bbe51754e3f431115c5436393b52c93d0d11112bc9732cce5b616db3a76a9ce47bd0da21a3395053b53cc733cd750df2fb29ea9a2e3e517a19535c459ed6f99d87bb0ab3b7ae4aa2f95c4b3c5e8307) (k 8 18 0x85a0e4fe76a3c7c8fc5c29ecba0e8dcfe3f412762e23867f1f3a68285a1f51054a92e110744a92b090738ac659be6828d9572c34341ccf2871f4ec8d85b9a76d839c25fd69a1d262e17f173ee168791f42d0fa8ccc23e7b99f034fd49708c58ba17271a216134933330d1bf99f1f46c0d333a4a26e98b9177091350d61254e94ece1a08d4b9259aa29d9a2acc7d5345d1b7cce455c5fa0f490448f248e14da4a997614bfa49a954559625f3391f24a9829fa934154e3e15f6b5b71b43d0744e4f11))) (br 148 (k 8 17 0x1b73f10fb9acebf8a8cfd414e70a4ed3968887afeb198eabcfcbf9af414ece22a263aaeb19a33f4ed414e76a0834154c9793eb3ced39d4885cfc8db1287ced39bcc7ca89f68daae58cd73ee5e9dd3cbfae2b19575667229eadc3cbb4e676a586b92f5dac67122e89a0c4c69aa246e7e47cb8d3d5b59e76616830716753d13879ae58c5e5b99fb52a8c3e5e216a8952db152b729523bf8d4d45415a45fe06d643ca7b5eaf31) (br 152 (k 7 14 0x23eadc3cf758c759f62877314ed12fe1e4fcdb8d8c547e272f54c47d1358e5f4113b899f687a36f913950d577b863ac69cbdceb286adc3ee63ec9caaef733da247cc533e9f2305ba72eb43c4bd132fd5ed7629392763bd8d0f7b97353cbf8f8d348d9f172464bcf725f7b45ceb286c7b18a98eba7a869fd8d2245d23246bd32d1f22e63a3e91bf85fd44759f7430514ed7e68cfc8da4632cfb8fd3e1f0b) (k 8 17 0x19d23f2f3a4858ebb1a8e28e8fd0d079191f48d171f65ad5b50d4b8f97b634d350d0791a2e635698daec48cebb3891dfe3e20675c8d1b7d9c3a91878fa3653d4341e4747152889b646cbf8fa2e45e0e74b5e5e20f1f3ece942c41d8d50e3f171771b23eb4a372f9dd24a382ecd76d63e7da0f7317b198923ad6c899078fa8f672c644d0c83ace1598fdfe265668636d3f45daf8519e50cada877f51cd78fa2e3a63749978ada86acae2dac7c8f966cdd2428d771b58e762277b0d7c297fb9c7c51ef74941cbf907a4a8f432875191d043537b65d894fd51564d128e319575b8a5224c169de63e1ef2346ccb951c297e3e5a31fa491b11158d59c2b6aa4c7e861ae69a871f51c4492346ef2c52f2688d24c9c2f7898a3a831f0c534e5f132be8dc5d4311b4ed4734d25d339))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_4 : ClosedState 0 238 (0x4000000000001001004400000000000000000000000000, 0x4004400445401c4409000000000000000000000000000) :=
(br 170
(br 148 (br 136 (k 6 12 0x22f395448b9362766ea390a4ad1b49d5750c448f33736aa2254ad30673ad16736ea2abdc434895388da3e895a55394493a60869305b75d) (br 143 (k 7 15 0x28c9f2dc16e6d6955d388ab2dd1295382e105d1452ac110b34cc1ae853966c7304bf36a64286a8a829be355d4a9372eaa46b8713e9c257ad4aeaae93867a2f99625599c8612d57f54d27a1a629b9a446eba59cf7a8a4e54527a1a629be742a32bd6952cc90b12b9ca8edbb395150537b8963a9a2e85) (k 8 20 0x99c1d0f20eb5d1c2ac9f08a28e352a094ba3e883a4d325a92b4c54346d39348eb33cf736d0a50f3aaf10750d312beb8cdcb39b69d49931ae8b50db3452a62932549374e531ae96a931884ad747d264b52747ba26b39a26da4cd20b5276267b9132766283d1d4f4e59d2bf373b895bdc7b96f67344a1b6d0b571a22869ba62695488f0d2859769538828a54451a4f226c69175121569329d0b4c8a95658a384893eb7a56834892289f433d52712b449a64348fac895a895a81896e6d892950d2791414aa24a91523eb14adae8a1a62db4e84a936254d2250ba891b6991f44c5414a86d8c4fb5d6f4ad26244a742a256b3a54c508f548f24498a5d152b3ae24c5a29d0899eeb8dacb79ba36a0a9f5dce91b0f7b5ab32b2aea8dc55313ea99ee41a5687b6d0acb))) (k 8 18 0x11b2571f16a49d2b4eafac68f747d7dd698b17256bc98d47d791273a53abcdf62e811338babea99334ae8e26ed2c5ef262dc493af3591378b9715658d95b84999435d63e51c62cccf711b6299e7ba7e93abc939ee67c0d1f8bd0455d3f8f844cde36c698a23737a09634fc69b1a62d2656f92569ba6651e3611f1c656f9a0a4f5125685a3e6368646ca1a9e17ea7e0ccf3868e42c3ad1251f82a4a74a5a92ad112c5b8afb2ba887cc6d511515d78267d76821474e98b492935193c44664e9644d24ca9268b12149afc7d5156e223dd5b635517cab257488be4e9a0ce48bb4aae854c5d75c48b5b131722f532d6abd1d3a292959a29d29317332c8b12c0d1efa5ad47da8c5309755246147e82136a942c611f5f217db5c2ea331))
(br 148 (br 136 (k 5 10 0x5654f29eacc4cfb0f241d2b4a8fa1c51a448eb3ed3a31d821e4c133d7b47) (br 152 (k 4 8 0x6d9ef3f56d531a27555a7bd45372ce7ba6f57) (br 160 (k 7 12 0x5ea546991a59c9546d521ee54a5581708cea548d0496495a3e6d8cb7d9d634d2b3ac5fdcc91b2d1f83a367110765a6e18a3eb2e560db89dad0746ceb8fa247b8bf4fcdb3dd96224d3234c52b4eb23675aa63e15a4698a7593a71144591d63291aa9578f70da32aa57a41) (k 8 18 0x3dc1870f3ae261f6f7dddad9f2e68fd64859966985b9a6ad3ad7f31675ae6d74ad0f898b743cd15e6b244d0b43ece44d5b5fd5c3dcdb91ac6858f75cd57959d6ad9573ae6e4ad5b7d96756cfb8d9592dceb83cfc2e76b9595383a6f51057adf133dc91d5e6e959b68dd3c4aceb9f92b3aeaeac8ebad8db564b7a7891bdd1756ceb9b8b736c5cd87d49a9e29a2e0b32265d5c4917b8aef575662615acb47df739036cd35ece5895fe267d8eb44d895fe0e3eceb1f6959d76b6257f2cf1b41e3e4dc83dfc838e38923e2fd7b6bc08c3b16afa1e62cceb5c4c34e2667b3eacc7c2fcaeaf47)))) (br 152 (k 6 16 0x9ca87832661e9b8997ba3e67aa7235ac656475f2d6afaa6e293f52d496d4a9d472a43d6357d4354d2bd0c2c4e949cab43171ee8f98b41) (k 8 16 0x2967bcdca3a364de4623e85a7451d165af26c595e5440e8e67850dee51eeb370c77ba97079185e9972356e262b7378d8eb4fc9baeaf936c35f0a44ee6baa0ea3907d4c8e3e44ca59ee47ed69fa272336c5ea271795d042763e74885a8f23634a0b262498d41d6f505172ba48a191651eea62c8d3fbcd647caeea381ee6de34ad3898d448dbd4c8c8d912e1a0d44624265758fd0487d7df2ac9371331f26f7757c18aa25e88fa6e67a277236d13d4951bad05ad09d3177234e2447f22a89a3599188fab2d6b13239583e63e47d1253e3447d2bb8991c4a82c523ea4a742dcf98fdbccf0db8fa9274a56f717aa4de62f3909d95883a3ea3871a5a932ba8895d1c5dc5c9d46c8dd44cf159c6a8e544d395c7e820d2ab49144b6a48ef234ab3b6adb32d3b1f2f24994e40d124ed1c4e91f449c35133e7311))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_5 : ClosedState 0 238 (0x40000000000001001004400000000000000000000000000, 0x44004400445401c4409000000000000000000000000000) :=
(br 170 (br 152 (k 6 13 0x14716f3b09585be541069548751f6ba51e8211b54c5f1221485aa4a57cb1415f5ae56aeb02a4c2d024c885cacafd9f1242d675268e0c7859ef1f276a3c3d7d46df351) (k 8 17 0x8799e254bf34ccf29d0ba396a20c8394f4762a972b0d313b53ce2953154b95c7c20585314a3abe9595a3f3712a6dacec2c9c46d635e44d1d58d0f7cb97ec50e1445a7518f90b2a49d9eeab9118b8a35a5f2c51173e4b7c2d8a7511185afaace3485a7642cd33147988d46562768bcad59a19512168fc451b2e317385599b847e770b38451d7d859ae6da0f111b688d4c3de56a1c5c33d3b859c247cd736d0788d664f49070c9d5731a611f275574aeaae93b14aeaae93ed63e46c67c9d37a396355c8b9b7274ddee0f733cb346cfb7c97b575716dc7d3702d55262c7cb31c5f2748b51856394e51a54c588cad27a8d04ac87258dafc7cc533caf8c2c292baed462257511a0941708a0ab31f0c52463e81c44505598fc4c4ee3e87c6df2095525a6282c5759436d99f1f2868fa4e87bde2f39)) (br 164 (k 8 17 0x2570b2569cc8c0629d8794aa272a5e88de55525112fbeaeeb597da3a7651e1681083c8d0bcab8447d5a98a365ebe49c90b4a8bd408794694a70939295131123e22e59cac85cbd39be885a2e9d885d6d5191cac8596e56e477f26f6310b3acf766656a797f47288b0cbc97a869cd1c8fa373b0a3c2d379791f4a9577bc8c3a444e558e488e9655d6abc5c95a5e9b93b48d0bbeee4a39179d91f50e47ad3492345d7d50dc247d4711254bde824bce13067ba8f23ac9230ab10ea32dd125e94b1f4c5f2c52629da8e4ec8fce6222872323ecda173b2fecda8f2f1853ac46b379) (br 160 (k 7 12 0x4c44c47f55e2e63d6391adef7272959d233a95a249b90e59f047c9ae959c4e962848982c51d4959c4e9da8c0b15a198c7c89a5688d1c1f231605112fe95937b8e75124ac4c9527592b3ac7a3ad5b9d389d351) (k 8 21 0x3136707596f1757d3b8f8b190f1f51e5f4f54c3e52f629675b0c4c5d3b8fa474325e91bec45f432b2468b9234bd5b89a57610890c58fdc62ee922e56cf747df2c4e140afc5e3ea9af71297de41d53950ca7c2f4250ca1d7d3bbc8691c58a15b1f2bca79f28baf4cb6ac2f4c1859d497a46a59f2c54e431581349024cceefa2b685d2c2461e95cef2b3124648f12b89c20992f63f91585f21a71f43c3dd325489938c8c65852a04511c4a9bec2c6550242d329ccec197836bcbd8791f3edaebfa72f998d447b9a274d6491a8e4ed4b12a44d8585958bc9d2b0a567930a815e8bc96e69b6ac2c7ca3c4d2b1792f63e95d467311))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_6 : ClosedState 0 238 (0x400000000000001001004400000000000000000000000000, 0x444004400445401c4409000000000000000000000000000) :=
(br 174 (br 152 (k 8 15 0x17a60c2cb72164bda764ce95869ed596f9ca82c0e8432cb32fc51a1eb78f90f28d6921eb09d37b7b92f69d93586b6246a7c7ca9b2c5da56aad2497ac33b85a7457d535053b2dd23759a6678712f4639165ea4421cd2a930616304a97bb144fd4f879ae2f6c6757224fd49d390f58cd73ab91c994f35b4911feae46feb0a7379034e3e5bbaccf23efb3dc2fcfb9dc3e5e3aea66849792fbf9778da061646df20f7959aeb1a1f2f1af1b25ea5dac4cce64751) (br 160 (k 6 12 0x48cbdcbc31692aad1c6da8f6f2aa7db3c0625ed854991a2e97bdc0c4bd6293a6049cc5cf931248c46aa2a4d317ec5a4c7caad445b8c2225a61c58a45f12a8a22e92a23169359) (br 156 (k 7 15 0x91a9e8da1eaabec1b723446a2149d293ab1c8d177bcacc4869b13237bc4c33ce9bc979a4b22aa87929ca4a34513a47c95a6899e4e9965fa2499a88518bdaa2db27d174ea24e92b4d12f56e11230a946924420679bcb52c2a92a88d2bd112996983c8821e4a53b97f91117c2a24c2ea42fcf7644d2449f349122ccb2252551665a15670ad4ba48bd558b1f) (k 8 19 0xa7c1d5b52c8fa4697cfc1e63ebd29e839079197b610613a47956913850a5ab77f2b74735e5e1d6a59772f55d6b20747858275763491a449226090740d5a6bcbe221af2f41d478b8a39ae35df6d4cbd078d83dd5acc8ebbfa8e6b97b57d0b545f72f0fe2bd4bbd98f0791834da360e5e83a468dac27de348d9f683a2eb0a47479d881244792b4d11362eea3afc2a5d27dbdd17858f770a747090e2290b2a4e14ea2485b4a3a95217f0b489661525ecbd5f51d3b1ef1729723348979d27bee5a91090b66497abe8da2e9d94a91ee4a22168bcbcbf09d3c952f746fa22fd4b70825a9f2f55eb2c5043cbd2342f7229e7db5b2f51c97a46838f73b30b0b4090746dc2274bd88d46574914b95a3e22f3b22e55e1688cae9355)))) (k 8 15 0x4ccfb17f074fc6286dd5e1655d1b54d935671b2b11f41e36b5b1b3b22e31656f924e7b92b47e2e1eeac97f1f4ad1718d2d5852cc4dc246c9f9c2dac7c6113f89a3695895a24a936b15f34111b85a4e709f21954ee3edb3dd27384e9a0d443850b958838db9fa9ea5caea21d351a083a6566dd44a5b1b4944d1746e7633c55e570b41d1f1b6a5d44a8d064f110f74cc34f56bf99f1f2d693aa7133a62eacaa230b1718aa8be6820d270d24d19d836e923170a7cc7c3e512c2a9270d46233909b2764e6928fc5d3a117c4a9236cd145e361a31f6757345d49b5ac29d85868a74c27c92b31c8fc5d3b504246169cd24f9628a931c54b6d49344b5a8e81264a3be6a331))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_7 : ClosedState 0 238 (0x4000000000000001001004400000000000000000000000000, 0x4444004400445401c4409000000000000000000000000000) :=
(br 170 (br 148 (k 8 18 0xbdaa256cae7299c3d5f50d070d326463c6130499d48b2c8cae72a0a8650e0e41cd33ad439b893d04a5cdd433473aaf10f49e72a098f0957c87b5058e68b936b2e3599b93995885cdd273de868d87bcdd5153d594ad4183887a4f3950431cd1726d6accdcb5cac9ba56a0e249ca837f12695ab2a0c1d1be3899a4f3946d4150c87abf2b41ee62566da14a1e3450e569d5751b0b2a0c1cd1ceb2c5ac6996b93aa2db33c6dc5e72838f94ac51b6ca5c5d272f693d4e8654d391eeac96745f06d79d76b9b842a24ad2747baa454b6c8b927ce84fdeca342a56831f2368ba4e53d278991f33df60b55463e93b6c6da0f17a18b52c6bda4e87a0e859a75320e7d8b2a9abe8599f2b0d789ace87c5e6f11) (k 8 13 0x2a2acc7c8fb2e6299eb7aa32711f43d79acabe4dc8fccd2b23e99a571356682f90c5696664cd53a1a7e9ba4e2747badce9204a51d2dba085b94a6d9d34132268af3899cc5c9c844cdb60d59a0c7f1a4e41238d56682a4c7d8a1d2c52d59e47d39bc83a58359ebe2d59f2b4e52747c57e3edba8c4415b2b46c5aa3f37b88aca7f1f3a423f955c6d6a18db3a622accad1b22ea9ab3330db6b4f7afaa6acc9e930b)) (br 148 (br 136 (k 6 11 0xdb5dc4cd747cfb4ad0b0711648995a9e5b8b783860c2ceb8fcfc20e52cfce24fd13510f2349822dd5134d1339) (br 143 (k 7 18 0x13f06ba56a9a08c53ae7f6b0d32b4bd2ee95b3ea9a08dba78eb5ee96a8cbd0718aa89a6609a256ce40e24fac66ba56ccd3c9bd44bcd2c959af419793f25741b593f8394f4fcc554672950cabc8879d69512a7cb14a91a6ad294e21c4593492f4fda29c84df1a716a4d12f4a96082457c6bdcd4b9796b9b977625519c86296e85b065ec3cc79f9e43465e9fa0e9caf359) (k 8 18 0x27f2b52d233ad5b42d2f46c4fe56fb236a5adf1327f071399bab64e51ba793753d1b7d891d3d3f5060e14120f0431d2a368ea3c9824cea656bd26e8d94b5be2683854d656928260933a920e56b444bf1b790b2349824c9a2acce57b8f282ada7e1412fd599baf53f83a378127e25f4b34ceb3dd0b48e6e3ed4b3acdb42d3f43d1b48e9e0b7564dba797f2f35cf743ca7ab33952c7bd06260b797ab291d3d512373f5060e2a76b6ac49e84b59bd23166db17397ad69cd6656cb065d2cd34bca99a3595466e4be829f87bcdd0f45d2f4fe72bc8a0a9713b3913ad91343d23a7a3621f3735cc6ad275d053f838546e695055a54a9296e6310e2e09a412b414e53f566e6141386e695d4ee4609325ace2e084b1dccf548e134cb39d0e130499d4af656af))) (br 160 (k 8 19 0xa1cbcfb287074fd37081a0e759d4b9e4cf9a184ab6cfb41d6e224d098d44a55a62dd670e4f95481d4e2d49538d0e54916e54a74131f0ad36c3ea271a342b3c7d2a2558321cea5253b6f25e95a6e7c90791a2e0b76397aa4cbc6b9d7171125ebe63e10f1f2fedec505e905025493225e9cc7d434ad3f25e5fcdd124ad2346cdb3ace21c4e12258b51063aec62b5e460c78faec91a866d9f6d79793750e722f46d292c7143bd98f1f9585ec8d2b8993914b2b8bbdccf0a896e872067163c9d8f91f89a2e22f1f545b61135133e22e90b71f295a729d0713a9f274e35a11d2a48ea5b9f2c58f897a56294cf889c6a359) (k 8 15 0xadc8c4fe5f07306cdb42ac95f4bd599fcac6855397ab21aeb3cad0791a3630f2f2f63f43157544fb50e4689a368b889cbca1a6ea8c8ca8a871f23f1718a0911b45d1f449224123fc57c84cb7234c8cc8af317c482de3e68c8ccf0b78fa46c5384f912f4acf351ac8ac9775656e565a71f11f4497a70d44cf88ce44be3e83a869b88fcbc8fab683c8c2763e3dce91c29d85cac97a967bcdc83a36123afaef2f4092b70a167cd472a10256c2c97a7274de415a75227a3518883ee87232c70b4fc2878d8fa172f09d8599797a3f2b23e6791fbcc46b349))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_8 : ClosedState 0 238 (0x1001004400000000000000000000000000, 0x44444004400445401c4409000000000000000000000000000) :=
(br 198
(br 170
(br 148 (br 136 (k 5 10 0xa8ad2bca72a51d49d0e2ad0cf4e96a31c6122489c5d5a6d2ba59) (br 38 (k 7 10 0x1c46109d6da2e63a24ad16638a64608934ed8ea9895eb51613260c7cb3d5cbfcedb61d71f8b9b463aaea193b33d0b959672af2b6da2ea904a1e95a1971336d5211f3fa24448ba34aa56a1a685afc7936d32f9) (br 52 (k 7 15 0x4cd39273370827913b4cd3750e0e87a16bf2162d668e25b16467699a72a193b4e54342d6e4de8ef71174ad2aae9f22be93d1d43cca72d8859a54c11522a52a71c489d2a723130f749e76999274ae722772ba192750d3b24f398fb6c369435488fa8e71cc82a47d65c1da359) (br 10 (k 7 14 0x95d454f49d5715749d675485a4cfb5cacdbae95746d077ccec3dc4a8b3132a453e265faceba1c4a9225f28bcdcab8548f49d65a773322f430da4ac638ab2fcb32be568b9c457b04a9aba95a2ee14a8896442528d5918e578af2cce2954c826d7636cf92ceba7112acc9517cb2289528ccaa207a71ac947c8a544a914992245104d8f4e251f2222c772c9755231) (br 206 (k 7 14 0x15f41e575153d270f945e2675a0f572568fa1e6260e41ea253d0759ed2bfa4e16e6dbdccf49c8998707aba373b27685856be4c12a6265df3ec1ace2af8f2d36b95a2eaccdcc5aae2a4d122439a546da647d275963ee773305bdb6f75665647e2f43) (k 8 17 0x11b4e543070cae8e9c893a0a9e24e0e42e6ea1d5d59107abafe44cb39ca3631c83a7c89a36859a66dafc7d9b70f1f6cf4984a95623a7d7f1a6859b6bf0b72cd2a60c3ccf2dcecaba4ea1a721325a953c1044293823a8da4ab7a89105c9a083887d449a2a530499387522f6afb5adb1f2f759ea250cafacf474e7224e547acc7c38951565912a65991f8ba565073222ebb2dcb3ae9c52a255c20eb388a295688b7385821433e8ead13e56a20e9329ccf4c8b7aae4b9c42e8a24ca54389a2a554abc1071dcd64bb1c24c97c7ab2b5cacdb4a92b63cb736eba7c8191245168839936951f512164712249935d6a1c4972e64baba952d552cb)))))) (k 8 16 0x8daae83c5c99a768fa570b3848da668ba564deaef920e7cd641732b666aba0e3dcdba8c7d2b2067da266dc6df2938bda57331132fe66a8c7c3df3254a9327708d340c99a3f133dce923edb8bd04af91f9d8695e4d1c4ab2132f9117254db449d256532608c68339074d1c57d0ca89466da16acd24a8d065659cb39b6a1ab349226acd063e28e85a3eacd2495977b39d28fd466e0892463e23e89a8be434e3ea899f5d526722cf514e4ac9d29b9673a6166b91f83a2e6dd264f11))
(br 148 (k 8 16 0x16735241ecf575cc83a365a457da55bea5716852b35244a949dae2db5665f4f07bb077346d074bd4f9dd4489a5e42d073ac9f16e85c3cd731fb5abaa22aeb59c6b3372be2b6767d889dce0ec58bfa3ebddacbfd7d8b9585da566bbdceb2fc3dcbb38982dac4e6f4101965eaed7f89ac72fa7aae0fb44e5f4f25f1fa98b3a5ecfc7c3463f1320e97d3e8e64cbf11f4ecbd5b92652ab2a3cbc839ee52a464ed0b48eb39d25e85dfca397f8910b41d5a758b75661e6bd5e6e0f736d3734c9b89a3ebd4467379) (br 160 (k 8 20 0x40d1326e9ca5717256a8b6c624e983a6e244992a4bd9964eb12c09c42dd3ba93a45c687b51d2d08d3da8e46db0674a263e4bd574dd173a495a2e9d96e7cc7d8a2e6bfab644cbd8328ce95659e3a5594bd7f41d5f4dea22b71f0bb8fced3750c979b5296472b44c95c5dee48d172765b92b62840ce240cbcdb308f71734de772f449d2564897cc7c33f2f28ce95663ecfe2e7446d3745c6dc8e8e32f7750c6a65e74ab2c1decacb336f8f92f36ce9ad883aecd72e6b1c8d1724641cc72b7bd24313375254341d8336e461ef2336d472956b9594733ce98883ed1ccb24695bde2761) (k 8 15 0x2fef2b9c7c8fd0d070e24494a5ecace92774728e83a7691d848d8add3e5e29f1f4ae2e16ea8c7d4f2f669c4df21f297aff1f44d4348c7baa32bac85293b1f56ccf8882457a287898bc7d1b4bce148c5463ea1a2711bc8fb1f6f911795dc6c25e48bd1d51565d3392723dcbf9b85bc7c8fc2e5e2771f4dd078d8bf4bcf78b92345d1fe2897c6c5ed8356e5f1f2aeb0aee51cd733cf7089d4ac2b9beca8c1c56b3283c7e5f2328e51d5f858bbae72f23f07586472b23e8d91b83ac33bca885cac9db1ebbb731f4e46dc8c2a3a5c199fafb1e48e8e6e579bbcbc4ee5e8595f8f97e6d91f5e5d3c523e35b2f2fe0e4bcbf36e5674e56220ad23ed123f0791d0c83a173b206a18a3b877b2f7a5656472f25ea190726e4711372cda6e2177b5bf4a64c8b4ed996295f5ed83cacaeb349))))
(br 202
(br 170
(br 148 (br 136 (k 6 11 0x1b436d45470792555152d47d68d30a45929689b8cac4492bc4ae259ea2a5d746ba3e838d39bc5cdb) (br 131 (k 6 12 0xd1505174a8835d226b52768f9b55912a32d523ddf230ceb68a2e852ae2a452ab2c5152b749e76385172a4d1a38f945e666918324f7330d13566768b9374ecc745e663e52b45e839d) (br 141 (k 6 12 0x93b6c1af972fd736dc7c93a8e679d6d11b6679a6f945c60ccfa8a66a0a8f2b1ae93c4c8f9966ba4efb) (br 191 (k 5 8 0x32c1eda2cbc7d734eca3a679927651d4b4ee2651d0b8fa6f57) (br 196 (k 6 12 0x67a1e93cecccb52cba5656c7ca5ad3730f749d0f44e8e51e62a8875cad1349e7634468a56859bd5d411414deae93971a8971344f9b488fced511173ad0f47ed737506bb9d) (k 8 16 0x12b54460cd39ba6695b2ca3dcc6d9f675a1e93cec1ee96b1a4ea8872aeb3295c7c24eb598a3e5c5699b8859b72b28eb3a67174e8c1c2d1334c959a2c1bdceb23edb429694c5c1666bb571374c52b658f73eceb43d279d95d1175f9a27b6652b8f9331a74b576e60e262a2479344c12643de568f8f73ae624acd19ba146298236cf93450a3d1d693a2e8590b8f8eb9b90b89ad4a0a625063ec7a6e85d76ae32c3dc7d734ecb9cacd326e98aee47d0b4dea250732b48a3a147a47d3744d6a42d73aed5f4e3124e8ba7645d839ba6623f3b277374ce5649da64ad175051347c61d7b95cdca8a8298a3e9b8f42a2a995a2e68a745bd699bb82b8a835dabe742a33b47e564d95a3ed5147d0b49da2b992b3e4d10f2689824c9b444f5a2ead46891347cda4dd4b4c569506bb9d0eb958eb689b68510b95ae6689a6af93)))))) (br 152 (k 6 13 0x9dc2cb749c5ac8bd4cabd1c85cecd216f1769712a08a9295f2c51361771343ce92fcc323edb33c5dbde2e5ac526d62a63632ec26923eceb03891529985a744ed1f5ad498596b7ca8f51) (k 8 16 0x1d2c1885ba4bfa39b660cdb9f94736e972b062a163f29d0f95cdca3a6e5dd3b9fc7c59f5a40c9c0bf2dccf9ba7f0b56e36297113155d545472771b55d070db2fe228da0f3f8f874c5c52ce934e2ea8c1cfb22e9dab31f9990b16b55e1670a742d688a7616709a6751eea5ab27491f88a36c50db1e62241ca99da17519591b55ce141c22616a3aa28da6e8f9ae6da0f1113a95c5e4f4924e70a227c8e149ce90cf49e2e7c8cf88911def24e491f939d2b54492b1d4e1ae9c9665110f55d3091f1ee5250399a3f172924aab2e114793c453a46c47e8e52c5ce10857cc444ac9b899ee3d1472962e88a7447e2e7cd758a1b6ae9d31120e88a36f9386a341)))
(br 148 (k 8 15 0x565695049595b36e761667ea88a926683c117b7058952ca5a77515065616eb9cfc9fd452f4ed418f95921f3b095979eeabd062625675a1e6bd5c35cf9b4ab2a8cbe6e712824fee6bface42cad1e6b62772b56df64acd75fc759af579b87bcddad83a2456e7652e5e4bd7f59ea21f72b2a31f41e7ed10cbace951bcdb5ae56082ccb034b4fccea3ec0d461e65d516b8a8a770f4aca8b5e366054130351181a8b2efe2577b314d3ab8a8c3ca8b5d2b55d7fd6cc409236ab49d15a4ed4155c923693a9538828a548d274a530b5a1668ba54d11573889228a94622758243cd74c835c52cae6f574c468a2e9b92336e574b26f5113a18f2f41d574ad073ba9) (br 164 (k 8 18 0xbd9c34722ecf12b58d9e5f8e18bc2c55e46b4a2ef70bf858fe41d6f1f0af92e53aae9f97e8bcad6385874ab32b2fe8e12bc1ab6a3c8d177b9632fc42d41c9a772b8fb140848d2f4f22887a2c9c245c5fd1d5b0799597f1f4891b4ad522f628dc3471636796e5fc2c59c6391ad28bbdc51d63b38c63acf74bc7d3a3912ba3ab64ae162de3e28eada3e9116420e56328af4d96e793058a7512ba39ad678fb859177b85f9830b234b78f99751d1f10b3de5651cf79b8695063e95137dc9f27923f9162a24708a39ae26e4ea177b95cbd61167bd96763c1e4618b95895cbd47bfa0e749444ae5ea3a76813e63e13ba3ac6959af7b3ae3641c4da172b0754a94a49256b0944e9384958953aa262351) (k 8 15 0x2dc8d4ae3e9d6847d8da2dc8247f06c533c8fa0eabbdc5eb3a4bd3a28f17628cea249d22ec5daba4979d27da566848927627612d69d96e604cb4ad3b8585bb4acbbdcbfb5287a571f56c9fa964ae770b4e848e1ebf9236654b959176b9a44ae77b92474121e4f9aef9628e928285cad911d33715f47d0b3a6970fd0cc48fd642b66994681cbcf98f90746e460c348e5f0f1234ee1f1b47c8faa62d79d47e169dcacc7b3ac0a3e7cb5c63c699a31f9791f85dfe63512c259ce92cebfc7c449d30709dc3e567488983d86a20ad7d9d351acb2311))))
(br 206
(br 170
(br 152 (k 6 12 0x7bc5d4122fad2ae1a6afd5d0b95a2e7c95716e295a685b4ba9665695feba36d2b3e5178dca49dad646d6b7c8f7236f9344abad72b5a447d4bb5d765351) (br 164 (k 6 12 0x695416b4afa567092b57d433862e24f170e4e1a0b5a47d2741d41ac8cf16e939c31f26e95a4f0b88a742955da091fb8ab25c56988b14afa362e283ad32b2e3372be6a6e31f88a4f51) (br 148 (br 174 (k 7 14 0x36d83444bb9f6aface7596757e264ad838f8db3ed1333e2233e36256f753ccfab9112aec7b1c52be4d183cec44c8fcadee75a0e8ba363ad1b4ed07abd047c91318ef752ed657c89dae56bfa2e353133de0f37) (k 8 16 0x1c571294c53042e85d8d95a528714dcf2a92646d90744d43504b4cdd2618fb4aa2accacc7be4db9d91b55d4b31444932d49a3512961c4d1a8e24a1927a0e64a8a86a5e45598f8891f4793048bab6226d10744d43504b4cdd2636c7bb22b596e6dd44b59b6acf2460da676314d49a3511825693389283990d68de45598f89530622252d2999d63dd0730ccf258b4a4c5d564db2c87c9b695cec549668bcdd338787da3e712770b22e67acd0626e3f25cc341d3e8523ea19117d85a526889b6aceb4a0e643493244b237118a591f646d9ea99592b3ed074ccb8d0da250d3747d118ba74b49695c6a2938a8ad2f92d2c3af72b9d8f945e6e2e2cb5653b99899aa371287992a5173453ba5)) (k 7 15 0x46c4451755ce14ec7c74b3c93bdc5862e709f230b933322e8888de65817c9114e87cc7ebac523e08914461266e31f4ad5d1c5f2749c2938b8885afce936e7636e86a5a832b25613a5ba2495ea4e9b8abea0cdcb393b352a08e2b56d96ba5c7c5af5aa0c9e2351))))
(br 164 (k 7 12 0x35d631ceb4e10d3a513a2569d8f92b85ab711075d8d7f8f8eb95d645fd2b8fb06add04c88514e91fd68b1a571f13acf56e222571f60d5ba0a244f9ae0cbcee571f60c749675ba091f504f925723acb146383cab622d49116a7ab51) (br 152 (k 7 14 0x1b5104a1b6bad13a5e95a1ed44a1aa3a115727743bcf1443e5e2967b2b4d3b595fab9775ae5657cb5d45ae2a495a770b2dcd35443893221da8568fa529c4c10e29906952adc4fd4fafaa4bfa564fd13b5c2cd3e282ccfd512a37fd2ca4adb066792b715b534e3e0a5b5d2be2d7c5ae56d35ee5341) (br 160 (k 8 15 0x3ace123fa1286549c21fc7caa543176b7287b58fa7491a2e22e7cdc49122ed71674ee5e8bcae3e48c95c7f06c5071628c2749123a58360742daab2cf0a1aafb59192b8b8bb35d2b6843058a4eaafb58fbdc979f212fd4f5646226225ee375104a8ca254b2a9267822fe69c7c75cace225771165121af1356cfb47d371376ba7cb5b429187112a592368911241d48712a44110cac4c91b45d07448db9587baa4899bdc7ab29083dfc9bea454a86629f37118a24cac41cadbf8c595eac2b6fe958e41c4916298462a86bfa562977f4af5689171a19a7b5257a18f86bdcc5fe3efb2e70712fbdb16bfcac306267b97f97cde53c5) (k 8 16 0xfb18e31d766b93b2b48c7c90291c1c6d51240a3691a9c204c795a0e5eb3c4ec9dab33fbc93f57dd219e9ded4e25c5131f09d4097a4bd590d45521f1f29d0b568449d32bb8e94639f6838bb60c9fb88db2b4fb41efe959ae23f712be70a16ab907a792f1f71336eb70f107ad8db44523a797160eb32b9d8446e68da5e2b2c1dce0e4bd1b41e9e4bd07adceea253cbf9af1f2bec1a2e6a5a15454f979b65c6229190f22f8a5ed51dacac898f78facf3ba58db19e6d9ae9193b31cbd7d9737ba364bdd72b2af4f10b2e76b878b397b6b5fd8e758b3c3e36abc7c56d263dd1757d674bee661c1e7e16e6ba5652d3c5c57a95d2ca7b0eafadeb3d445e57a95d645c6b2a59ae9fdad89226b5a477f12b7ba3ebf867cae1630d133de1e43dd63dceb57db56bd5c9797e43c56a1f57899b5acc1e6f29)))))
(br 210
(br 174 (br 152 (k 5 11 0x9d0ad246a1a448146f7379292bce44526f3c50cba1e84978a7b2f2fb484a93b2f306f25e6ff29) (k 8 19 0x4bc56e24b092fa1887ac6a3c7e762ce97c7d0791a377911fd091f23e87a272f4ac304758fa5717b888fc8c8f9ef2f4ad51ac917c48f911f8191f7b922c518e30933515e834d124ec7ccf888db684e145d230b734d51294bf8fa861a71f26e2711bc87bcbc34d65792f317749b9d48f93431345d2b25e95dc6c3390b588936ce9b8cacb3c7c35b79625518f99f3988d549d9374ed2f45d1bd692fc8ad2257472570b35a1d7ad6e55fbcb331f23e47f5b5188847e5f914444ad638fa8f2322258e3f79acd2441e3e43c87b126928f6946d079d89db1e8fdae6e224590c5899c9711b689304a514bc1545894e6223277346d3f21f3b0a3d3d392fd7341cf20b28d6889541c39565821e552bd10b18e5e99efba7a0e42cd32946da244aab25fb063e2265f982c745c9d982dbaac46f329)) (br 152 (k 5 8 0x23e8b91747ea6a38a8aa4819d9f38929ea8a7729) (br 148 (k 8 16 0x5ad4325689ce449e864acb5a86c4e3e6e25791625799cb2ca1aa2a799620e93999799cdcca19435e5f28b9395be56a991754d2b2a69eb8aa20db2fe36acded51a39719bc7c215f2638bda4ea8c7cfb34db65ad070f9b5a87695453995cec54e66a3a72545635ed391395fcd64be3ca8adf471395edf2a99775ed399592b3bc889dc6c5cd969dccc32d1f3dcdb448998c24cdad1bd4d46e22567dd0d4f4cc49e869bb2ca3e3c50e566d98e7cceed23119641d519d9662644c8f22cdc5b62d4c516a2cdc58e2169dcac99aa2c72a2b1a66db549714dd392a51f8b9349598e6da2e19c9bc8af245f822771b0a1cacdb44da551b888bda5c15e462dc4b311) (k 7 15 0x2073705fa25672cfa936c85ba6e23a42878363d1240b13713e6d2b0cac4fdb64decf1f3832711f4ce162ce7bcdc8fccdf23e4b89d30b95850d3a62dc62e4adc2939372c69bc7c42d7e749b61c29dc8cacb7ad2a8a8f278889fa0f1f2de9baf31149eb34913b13469c4ab216ba49f3915e62339))))
(br 214
(br 170 (br 152 (k 6 11 0x46ca9a898b915841528510af96290b4ecdba889fa56689b70b10b174e8f736cd38914b8fa761b445cd2a8e248ba146da2fb128f991b66890a8bda6ae6a6bb29) (br 156 (k 7 14 0x2b483290fb94a74bb33cf75446d9f21b6511844994aa2d11114e80756a891e4ad274c493a9509542b4652257293e6a3915843850aa98b5c7d5154e229991736cd157653790cb2ba70ab31f55cd7e265231329565f399) (br 164 (k 7 15 0x42c9ba7699be455e168dcac5bd4b55ee2d4c5ce111b9ba2e14b448f35195c445ae2e8da569d92b88ec43e50b6c63e4ae235926e70d7442d538d830f71a8cae225c5798bda46c63e8b9b154657910a3aa36988c9d99) (k 8 18 0x207523a4bf36e7651d43b589d2d4c509dcfa164dd0bc5a245296a7094b44ea48599e62ba6e32b2ce44b124acdb4df52bcc7ca3c9c2bf133ad1743e8e93aa285851cdb95bdd0f3ad0b33d279d97999895d1d518f9674adb1575695e4bce3e6e254a954d173448fa77bd1175c4b20d289385f21a5523eda2b51996f5275463e5a6766d0a8e456935d715a8b8c7d3b368c420da247ee64d97e95a16862668998f30d5f33d7eb3a4c9b85dbdcbf31e76b715d57aae3ed2b3ae768fd1cccae2689524ed3763d660e22f434cd3b1bc49d17a1a6695b6c5c551664cce25792f75d8f8bbc7f569dd1e361123c8db2b0699b6569f0da9ba87170691e4c13696ac714336b6c22479b882d4da891e722312f23c89d1e6e2569649b86da74c1386d21c5b1565a9e49895c6a242a541a71f33d6755d079daa2a3d762329)))) (k 8 17 0xa1b6ab9c7d2f23f23247072576103463fb52569d3aa95d472247d1b4bd233842fe3e89c46f226ef751d51b0ce44eef232f6a4ed394fe3e4fd3750d3b85835fab790e391606a22770b47f8b312ae3dd0b28e52f8b1f45d1bbc97962b72a8b52b091f4c72246cc5b488f9a6679c285de48fe65518891f23e91de4bc98b81acd24624eb28e9ca775f34c9dc2db527e9da739f33db98f93b4e53fb389fa722f9d71f5cdf64bd7354d3f83887ae26bd5d89171abf548b8d12a5695eb732f17b399b9514fc9ff14629ae95d5cc0b33930d72f5b9bcb332f123a5aa69fdfe6329))
(br 218
(br 174 (k 8 17 0x33687cbc8fcec97c6c8fa0f2358497a57a1123d094f50d172a31f51c3e63e0eb1f8ba561a71f4ae5f7113669a4695a8647d4348d8a48c91a5f2b3a4d1a8d645da568f99f11c894764599d485465f7148c19d518f99f11bcce4276b8c7d2b4e62355302a886a63f8123ec0e66aa1ef174aca1c8c48f4267c46c3411325298a41ea252d47704e142f32b4a222248d344bd11a38a545e9e4a3d644a9666d93741ce22551225582d31575fd1bbdaa451d55bdf04c0b725eb14a7aaa9ca7e55d399b8a91e53f5660ee113f2233b8faaa4bd55898bd55d559bc2ef32918391aee32cbd47e5e8b84e8d248e45819d8825dcd342cbbb06b5e04b5b03a130369157bda17791a68597f5af02a896b18381d490652157cbe6569604c0d0e8331) (br 136 (k 5 11 0x4e4b51294ade561645810274b5449c230ea6566a63e1b6852d6537112ba8a82f9) (br 156 (k 5 12 0x12a7c895ca4f945d5968a63892527ca2ea0ea5611f2112f911399256d194ab39125379) (br 152 (k 7 16 0x33dab2366dced470d12a4613167657a3f170b5aa2d8b7a8dcaca7a56db23edec5d521ee85012b5545a2d4857dacbda574b32d8f31eb59264296b8951f322cf574eed32910ac096a5446d6a5bd23e65e6652f9129c49173e70341) (br 148 (k 8 17 0xb8964f90db5e4e25e512a92869d9f2ccad266762322d8aa6e22a712690e233cbf47c593e4c497f716656934824b8d644ad431535145ca8be599c88f9b4854912b4e4551b8971d48c48f9ee75a0e60df61524a9a252ea389296a1aa391564a5b22acec43de8e6798685e64b89a2ccda656143abb62a8c7cf749db651d3750d4b505a95c4b1e6533167c8ae3515a5f24ad4341d8f4dcb19d71f8ba14959a219f2ba38d15b9b620e9bafccf43d2628235371cc943c8af357352c8d471e163e09372b5a3891f3a90711a4d1c4e65591275468e4ad51a1b63912c6d8de63e36c6da86accacf9544b89f3a91517c9b6688d14acd3891713e4d1c8b13695e6766d09dc6cb3d448ba574b34450d8742e3771c8846ea371d48d145d1b4cef21719d9a391b4893c7f33bd) (k 6 14 0x11346d27224a1a4ee0ac249f3249d1fc4c5c89a4e4a899ab68fec48fe656f2669bd5d51b8ab2c48592a489c0b8445d1f46f32a8899c6f02f9))))))
(br 170
(br 174 (k 8 17 0x20f044e52b25732a891f46d51c0d0549322c48c4c7e8233c8f99f915467242d615a5516f57195c45310af9b73b4aa3e6084dced5255d1f2ae8da0f3b53c899eeb3cdd4b388792b4a38dbe09c6222765ecf7a3f0451f8311ec94771483b8311e88a3906950f4751f4a5305a229773069a24d19ca96a094f98c7ca5a82cb226c5a9e53e635728255ccb98b822c82420e93b98c542c7d2a483a72698f98b4c54fab907321f695294ad184c1bc89d2b77a296a3b56c7a4c2c8ea3e932af12a4cb2d1f0af4a904a890762dc75329) (br 222 (k 8 19 0x5f9d2a594b40cacdb47c8fe052711f445b120f3b8d8346769bdad4311311a5a4e9989dbe4d123e9dcad67a8991446b209921662dc456a36d19de44c8e3c44c46d2644c8cec1a3918dc7d11bc8a5aa3712771b296a8c4468de752127a194b56527a3c7d33127a1ad299b2f332902146d7c9a39194a223155144752b0af33909d4a4e154494e65b1b893313b99b0a2249d1b54511c0d0413247c89e3d3b54828cbf4aed6bfc7ccb71f33912d67cea65331) (br 78 (k 6 12 0x12b2366a62f711c245ce1c0ac244d17cc91fc4d0407391564c8da5c1322d4ad3b15e6931122339042d2b2bcc8dab88acb22c4cad520e295a546d5c4c4af243f32a96d8712a5a247e2e5c62329) (br 90 (k 7 17 0x505114e4c49a215298cad9145cf9e486934468b8391d88f9727521a26931ebfaf6a3abe4c5474e6d6579074c6af91cc8c4b62c8b44f9b48cce44896c58970569b89995a571ac8a9d0d474c4cc9f270da5415644c5474ef23c9383712e3a918a23290a95c4f944652a4b0379) (br 30 (k 7 20 0x1713e51b23e7bab274d05110f9c4ce4624697ccc4136413445954868e24591a29c9f28ba83c91899cea454b5268ec4ab8da3e4fe99e6559312c8b3371183694284e50b9110b695c4264e2b89c29cea46288ca410a68e4652a0a22b0949b48a927248be511204d1c48e44c8f23e92a1c4791f491629d4254ad949840f78b9f28594999a4b0379) (k 8 18 0x8daa702b8d05114e4859f247d2bb89173e4ccd65612567488bcccccd1e2771a0b126a59150581889911f3899c8c4c5d490c0a14711871234be662c50a9706e222499b48d130499c48c50ae93b1ed8aa72218aa9626762a7933e4d14c436d17cc9f268da454a2e0ee4d9c5f246da3c90c168ce4664a9272d1c4ec48fd641d7996c5398fad24e5964c44a9532bab8d154cf99de44625a27cb92ccea4ccad24c8893058a20f997058920fb154dc50a1f24a98a19641eaf9942a769ce441b732689f36908544ad2e0dc42150738a7641ee29c9c3a918844ad37188ca41070eb43ccad29ca1652644f956599a4b0379))))))
(br 148 (br 188 (k 8 17 0x184890c22c89d34cda185666d9a3a94e4d495256a73892e6aba3e6d9c547cbfd5e6e295c5988a5714a99f84bd6e919b70f58e77b928ee28e143d47ab8a3d5efe196f718f132fe0f811668ba0e36d3a1c54b1102c9b66d54af4184519c931262db2cd17d4939d092f38b314fd376257f2264c53787aff57dc93f45c87a8f572377fc08714fb30b84d15e9b97041c589a7f155b13fdcb3f1f88a54226bd3ed116652a14ba97049514adb6f45693a4fd2a9189fa55b652ee451eaebfa0f8118e23fc528f134a94b11388752349d1b9c491a754e29512a2caf5a20dbc51c43891a210e4bd548241bd4736e5ec4947ab91336e722b4a9de9133ed07d08a39f683e849cb13bd8890746ca3d5f024ecabcdd3f35f724bc8897a53f731312fa7c1caba7297a9737e29e453d1f4fcaba0f37dc9374bf4359) (k 6 14 0x389530f55ccbafe52d534bc629a75719797aaf4fcc8bfe668260541de94f604d342c7d314a503a9c52ac13477208ba5757af9a685a5e7131753c529655e9e71557c0e84b5b7a53d0b2dcc534f8b69)) (k 8 18 0x28f6b9587997e85811434ed1b48f7247d23c4de446d2323ea19d225f71247896291748d1144e3c4463e6798a97a567ba1c62acc9191f7cd472218a45f425edc41eed12b64670a2e137714c18bc7d7b8915f71491e7e3ea899f11bc9172569ddc445f426878af9b0ce55912267d3bc889dd4ad266d774ec0b23ca74e11a7a3915856923e0be5b9169d09467a8e75ccf16221ef2347c91a228fa5f99606b3490c58b8c5755a15465e44cd0b1267c4448cbda872b51f42b8923c4f56c22468fe648db3291e0693411914e8c20fa328e224e46a2c098a22ed72468bc3c4cce7422082f49930b023a98a25e29a1604bfc7c8ff168331)))))))))
private theorem closedC3 : ClosedState 0 238 (0x1001004400000000000000000000000000, 0x400444401c4409000000000000000000000000000) :=
  (br 166 closedC3_1 (br 140 closedC3_2 (br 178 closedC3_3 (br 182 closedC3_4 (br 186 closedC3_5 (br 190 closedC3_6 (br 194 closedC3_7 closedC3_8)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x1000801004400000000000000000000000000, 0x1511c4009000000000000000000000000000) :=
(br 117
(br 148 (br 158 (k 6 14 0x53d4130cbcaba1a4e9064b1514e153a82275878114fcab0257d4f30e8b2d0e9b5aba285793a54ea0987491e649a831f23f35) (br 150 (k 7 15 0x4e9a4b10b455514629625da94534d2de8aaaa84ba28c52ed4a1e6a7ac88b50462c5c50962a7049a37f068aeefe5e8d407a4f9d45d275423bc694285b97669164aca8a714a8c32ed4a688b72ec9f588cb344c32ec6b9517a3148598ac350862a849d2baaca54a5388c33c9a27706942cef344852c435d6e58b12b8a572a254b1a28b12ed4a61) (br 154 (k 6 11 0x4dc5c5535a722aa9a9644e93473aaf286c8e048795daaaf49b9a949d59aab2cd494353f2646e1f1f) (br 166 (k 8 20 0x191344acb32514a5c8a8452ab24d09f5796c616866b9a456c7557f0443d2b629aee09dc63b160eb8562a142848f314d7b9ab693133506b664485a7a8649e042dd0fada9e95b2ca2af427c8b31d425eba463722748ebb50bb50ed618acaabaa1346b243d8d2ecd750d6e46d2f4fc9fcad279d14268962548ca428349de4fa747969465214a92f4b10642dc09473eab2708b12ecb752d241969d2f4853483249c823e8549624ea2cb7708b72845bd254b55) (br 162 (k 6 12 0x618c75296ea715e6899657ce1618d75ba4cb1a26708f232cb74bcc3878c3959aec542ca7879bc8c207a548a2951846d538cb2bcfa8ba82b12869f8b764ec6bb) (k 8 20 0x3a474d1d59302b9d4d4138ad2d24458ceb1aba699635a5bd6955d57862a4e7d2d2c8b855965864ef2b8a2e99ad2bfad7472b23e9c3435055db99475063e2f23eeb5a92b3a56455da4d54645c2d48a4e6569346b21c2c0ab337266acd3d49506bb9d26ea7b6aa0a8e3442dd426baa6924dd4110a5089d214d2acb2c99a839d0af34e8e3bd27a0dccb5a56a9ae6acac693d24a3a8293c7eab95266a3a825073a51d1fbc8a1344e10ca3686aa9a48688bd5cc191051f38963a92a41a596b9a928f833951932f89351d49458c3274b13aa1e1627543d6ee115ea492f35d49065963473a51e3f591422a4e1a4a3ea5aae342bf81a3a3e47d81a0861996a1384d12a69250c9317b5768ea0a6ea1b3aaf266b987d5668ea0b2cbfb2a5feb23b9414ce4f49159a4a8ea0a8693c7eab85)))))) (br 133 (k 7 18 0x13551451eb258ae21633fa6afaa1a4eaea8a53e7a29ea6ccee651d4349d455752fc7a844e81e53a4ad54ad5b89d5d98e2ec7531c9abc97950ebaa28c72ee7a2ed634915d4d53d27b492dd8934af25e4f24f4b13155230ca72ddd2bd1175d98a2eda22a4bd6993d4d55963c7c2c545b8989313911763798668dec58d36929a97b174538ba68dfc4eb7a58e56b32d) (k 8 18 0x1865489f5bc5c65bcd350a9a38a7d0d5f978e92a589a094913aa98b852ad2aca766abb054d5682979498ba9a25f4956461969691e66a2d31718576b12e2caad2548c3ac85ad255a68ea90a55daaa51d22e95666a25ea93a68256541625355a5c25c4e1176a909d29c75a392d48ba62ec515d54892a685b93f55159aab2cac9272eeab490f30329265e14555624e9777d29325574a4ab32d97853af4c32ede61424297a96adcd30a9d3b1481b862e05eda562309a4791968197aa918ae99accc969529fa4a2a599654e95265e1a299cbeb224e590b179aa496ba6824bc62d05257082c68aaeaaaa92be699c3493a62e49c8d564b118462ba66b1f13a51c539265e9865dd25791e4e9798692f4b4ee48789db489381103549651f1e5993a66b3d)))
(br 107
(br 154 (k 7 13 0x2dcbb177c092346d4a93a8ac5123a7923bba4f3d0a0ae2baa8a59d4933b0ac4559e6bb85a3dcb1207773487170da42dc52aed3a15643a947d38461a834562848d3ca7b85779ebe422d3330ce25747d30d4228299d6d1fd493330d41aa8c3b087d50563591334b586658a2e15914f6464cd1730de626661dde37290a549d4594952284812a67ae9) (br 139 (k 7 11 0x91a36a48a981a86bb0ab549f2c512350d7661943818832acc34bedecf25e3ce9228654d269a46d3f31d42526aaa2850547c4b2f1b44cf396ca4beaaa5760628763a48c59690370ccc152bb819567996f1f) (br 145 (k 8 16 0xc0e95596d49998662d859128695a822bed2d259d50652695615ee675d15d999337bb423098a57652bce545cd5d99a8218b5d3e8c261e34a79865ed7399a8256549282cf5e4f7292a0ca533aee145ce6650533aedf45a92baea82575ef750fa6196a589762ae87a4eaf2eca7862afb2f639494f58e8e505ef4515f6582ef2abed25995e45dba5295a8c213a3ab849154d5b57461a089f23c93b3d4f999873d08da0663d3cde2b29eb1461999872d) (k 8 17 0xb349052b3cc72d5222933d4a90a2153aa9051e82afab2a1aacb54ce562d4ae8b7cba5a93ccd960cba9a8e5bd04a6aba7d2d4a3cce26116b708b5597747141318e6a1a66cf8d84e96a5da2cc761ca48f8cf2ed339595357d2b0b7a9a8f3365831526af31cb718a7bb2cafaed33898a3a4c9f0c549527579765fb3e0628e94a7a96a744ea44c7206bb33d86f923e4989b1bcb54965624ccb9c2b1a4f332825aab32b659332928131d872f15e4e95255894a2c9494a9f204a95a92628f251f53315294ad5624946124492abc54ad59e4bcb52829996b4316b5f16a57b857e1299393670a7586f3))))
(br 112
(br 164
(k 8 17 0x8b506ce5d6865694a3e81e964654b22ea44b51a45a9f6aa32cf34bd179291f634f7117a1a3f895f559a2ac55d04aadcd22c95a92955589d4a3a9651e16799532fb472eabed054db38bab1b4129f0b8fcf42d5ad565225dd5516ad6afb3d2b2bed156258d775157504d3cd0a40d555d2c656903a3a1640b5abecf553791965b9474ad7d1225bd353d34a745553d3a85a97b555353d516567995d51441d548fcacad27cf354879a9c5b8da42a548d16e6396aa92c87d07a4e8fad296b5514f4a95a4acf33696a52d14bccf56329)
(br 188
(br 146 (k 5 9 0x2d48d294c528a40aaaaea7aa90a9658e462858a7a91235525927a79) (br 158 (k 6 11 0x1b9144811349d31456af419491ee465af52232cf72dcef2d55a2448d2053ea9063a4552590751349d148a21c8b25895329246859e661a6679) (k 8 21 0x14e9114533d223aac481234ad21627d9e1b4a558885206aa4eaa426da448952c089a07d5a984711863ea44308a248af4a52a50a07a91164712044881a62e04a9de8aca15776074a1e669bdc65c2ccf13ec5a286295a54d044292252953956b45292254d171a25ea0a15816f5a5634528cf4891a5498b45c28b510aa96f58d1ee67d16fa20669bdd0b33cc517a69a7ed691f33cc5a0b0355ba93af908597ae24cd435df5a16f1722cc3a2afa28b3747d0b4bd896b6ea516b2790c3798f391a16a193355c619e68510acb1a6af1a71f21661996698f258952bdaaca4a3a162f5815cccb40e6632cbd9794757d2fb4879ac9032bcbd14a5e9e4720e4c51e4b2275521e6aacdcaacbcb3aab4517aabd1e535d)))
(br 44 (k 8 20 0xb7aaa6a2aa91204855a98414eb5d091aa092a7515a5b98f3d0852555ec508b0cb1e6b1a9e61ae861a284aaf4a8b53e88babcaab22b52aace8715156b41604d0b22abb034d42863d753d1b51a2baa2aaad32d55a62869b0a5ad554d58ca42555e5892279099a547d2c4b52b6aa5370a10a5ad5682c0a6b992aaba90f5566aae857a548f31cad2d4b79e85ae15412af5d4f46752a5696a32d0a3cb63551172d6aac0a6a9e8b5a6e44a6a6a9e865a16abd994aa458a52244ad2a442eea1eac529aa861a82c54a68a9a81e90b555f57518a56a5254d77522bc8d2b457a44e359) (br 56 (br 172 (k 5 11 0x134aea8a9aa3e2bc69986bd47eab2918a4e8eaf906288a850c44d276aa2485ea3f5594abba9) (br 180 (k 6 13 0x55dad0fa5a8b55ed5465ae69ae14254ad2767abeaeaa6895244adaaa6af9155429024893a5a8e446922569243a93a5b96a1d4952bd7a69) (br 196 (k 4 8 0x5758d6057d5d54151525) (br 204 (k 6 16 0xa54f9de5e8b1e359510b4f095f213a5a97b293498d134bd3cd545353f94e15815f535494cadd414a9f3beaa19e62d55f29aa4b41) (k 8 25 0x999334af1a12a85c2d55cd6d57d5d53519e6289ae6d146190332d168fa673d4944f4c55e89a42e44c88bae8595aaa6a40e8aa6f645557d5157aa69455f5756454d2750bc117a42ec432d1faa86196b55c884e96ad8d572a22ea7b629ea6aaaabc61b2c8bc7f0a062cb5cd5731eb9af6bb2904896a56d153dc2a6a9293d49535c8afbc92aac2839a285ed558f616ba0efaaa8aaea7a39ca9755f53518a48d155d11358f1acab0abed55257c85ebdccf248ca9f355125350c532cbd47e53454f575ec929e4d044f543aeafa9a93da2a4a25f5d45d254d7225059194873b960416f553153d2d4622bc6d5ea6a14b51f1aaeb0b552bb9105e94a853143d55dbd57585aad042b6bb3d4953526a9e93b7d27a97a6b757c955505814f53524ea45e96e4e8b72149d234b52bac0af652690a56293a2748d314bf2aaa52f65279))))) (br 200 (k 7 14 0x2146d4f49d16a4297adc952c4845a2ea921475234bd2d652691294f552629249e93ac495262a445344a96b6934b12dc984294ad2d5023485acf49d6255229f5514faa984794f53530d45147aaa6ac4c5e5241) (k 8 22 0x4945e872314a52d5f22b4922ab29548a2ca525c4d04184511a6aa9a941144694d65399171aa95226654d754715371099a54adaa95d54e3452c4955226a785a9225ed7457b5a9daa94715565a07336b71a69124a9b494b4dc2173353d3751cf27cd56b24cc99aae55ebaccd1c5773b37625810f3599495527569244a9124aa84ab7a588614e8fb550b1aae5452c4b0329a092f2d2acd1c2a6ba20ae2b4ab258cdca3a6ec0ab32915341c282c552348a0e35f355be8ac9532f4deea2d27ca74175523c90facac4c51552c449acb0ac0ca66a2a40f52a4e95a288811349d255522905269124549e5416044e95a3489254da4ae95523d1fc68cb6e51fc2b03299e829505996264ba90a52d5f2c493a348722895211))))))
(br 137
(br 121 (k 6 12 0x22ca91cc87143878febb0de9b17a4965a8f096d6d294f5769f0f727d76ab092aed525ea869396aaf12da18f751cbbafa16bf1369388f2fe16c3) (br 139 (k 6 17 0x246af5fd5f4fc7f2dcbf15e5fca57629b2958881d1d8a17e96cfd2985a66d313e489294b5764fd2d85b1c62a6658a16ef) (br 133 (k 6 11 0x4cd4b18e618c31fcb131cb769a842b48f26cc3638d14ccc35d9a7571a26996e5f9861225d95af94a4a963af46898630e8aa385fd36662d53330e7acb312a6933949336a55d30cd15e4775feb32d) (br 124 (k 7 13 0x286c746ccb4cc9e8c32adde5b89f4f5965f89f43d8e32cc7548529534769b142ad232dda65f89f48d336598ebb159534692ded6122ab0ad46d96b7af8a1aec49afcb732cd3a38c72dea64dd414f646f717e619a6819332eefaba94754e4a1a49155e7a9d) (br 148 (br 158 (k 6 14 0x504deb5ac2b6aca981d4877e06ba604b1a08c25a84ee058655171615815e51660557ae8c25a8c52ed87451963dcef32e9e31d6a2f58669) (k 8 19 0x22d4f30d43454cd43504a2a66a1b44a3a6658d0f51cd3286bba2de45768a99a8651d332c6b3aa6a1d16f2a087d506d3c126ea3a83b52ae43cd32ec5b98a779a779a28d19587f61d9d9ba6651683a928acc947ca945c6a569ba6651533ceb6a1a745bc8a9d15474cca28a3796d59db89955e682e90d12d68e14a3dc4abeb8e4451c699863bcbb58cd3a3d155e2dcbf31cc3429274ad4f4dd3328b4165e14639a67794728e61d14bdabe939f55965895aa7450f777abe69d1d33b98a0d14b5d647d28353196c3ce93351c52a8ac357eaf551ab2ecf734e8a99a8617355ed2c0ac795294c0d1543c88a1a8eaf15f812cec58c72a4b162b2f0a504aba9559aad34a6aaaac8ad20c9fb58bb6197f58d43919555e49f5febf2d)) (k 5 11 0x9330cef274b10d15e4b5a2a8255e865069a5054396bdc576b2549d2a6d1c504b55355261b333d))))))
(br 147
(br 146 (k 6 10 0x40d34a91e687b32c4cd541266adb332f1e44f8aba8b4d54e565693d79a3ef9266ad9ee16a3a98681295e749) (k 8 18 0xada96819ee2473350cac95bb3cbd412b2f948d8c274b148943525a5ac94aad28224652ccd3fb093334cf74a68632cb1a4bcc85ab6a09597ccacada5694c3c47d0b184b156861ca461292b0ac5e65354118a42ec2f99592956d1f87d145ad417bab633b59604a5998a5604ad858c8e34b1a2df4b7a921868a3dd4d5898ac1ab615b4585a3f750c312256b2e6632dee196b9ccd6bad9335153f1d2a48b1aca44aca92749d4ac962ad858a9197493a68232ccf1f458a946599eaf13a27616c3798348c33e94b3342c3ad0c61996f394d545af2a163cad26467991f48df21639195a95d25691d2606d2f31571876b24481ca96ef9a69493a4f3122f9a090b2d6f30aa34a8a61c8e533d246398ab818141c08d29d2c5a548d64505a12c5a5488d3990d3693a529aa8618f947d6a9d15eb9a3e9bca4c0cf5e632d034f51f52e1f35))
(br 97
(br 172 (k 8 15 0xa1aeca193a25b5b97b3cad9f2c52a6a1de4a3aa76f08e1569dcc862ad2a999f557caba3bccf3165b3309d488b2249a2a4d042ae8e999475bd333147718b95a686998acf6565a51cc5a2c8c33d43ad8d32af43998bcb4c47174cba3bcc3cccf2ed69236665c58b350ab34c8b14ac714abb678689f29d047509d4c5ca93555d7332ed24685a6aa3c9f29aa5a9d6849aa5ac5ccc2c6556954cea274fa468920a11054a5e98a4eb3c4ea6b5328a516f29aa34f213a2bc7baea6aaaa8aa12c848d4f43d8e45a848d2148791636a74bd348692ec59688a1ab74532a0ccb4a6973a2a6a65e140cb2a1a8eea9a5a67d54e329) (br 162 (k 8 20 0xbb24ccf27a85dc54f67433c91c2c5aaeef242f1a2bcd32ed8a29e53a8481142919ebe443c9f2ed8a24679d1d0bbce249e9a4679798594756d3542d8a48e7ae903e86aa52f4ad3c96a0c553cbb52a6a717c855a14a72ecad2d452234a52d46217a8d294b51c8a52b4921c48514b2d288b20e296a94b53081dcbb389d2a5234b534856d0c65b3b2b1a6a725669a86c50c734d3f9595b0b5089731cf333cbb68ca42fb79656162eeb62948d2d4592b429ccf95aaa4f95aa13465257d533cc95ca67b49) (br 187 (k 7 15 0x27b71282ba947a6aaa96a862467af926ea6a86a0e24a1a669e9a497a2e34e1691ba4a6a4a6067b691e691af29ed2452571c2a5a615959e850d1b528823e9ccb527eab2914955d76579492f499b266761d5717aaf699de554bb6394733d3381a1f4f) (br 192 (k 7 15 0x9a95663ab681aec949d2ad93d4d607472829e93d94a6b712f2a0850b15f29ad550f1f23cb12b4867a17891c71a1d4f9d0925576f20a6ccd2d91b12a0d25792c2a0a5af91e53a282e9143aead2baa9aaaa8240be58a292ccc2d53504748f2bcc8e7a5c5415a43c8bd34cf45259e3b874a2c9f9e94fcad365363) (br 197 (k 7 14 0x25f7121e29d0b274792b52242cfa5ad23ca94af919e5da16e910f348fa52ca4b5b1f6927aaa8a11c45e96aa19a4a6aa654ed64f52dd094da3a469128e859f485a95f216a50a445a9a4ae9f481a95d225f5550442f2b4d4f6d2654a51f65363) (br 202 (k 7 15 0x10b4cd031337c9d294d549f09d4f579a490b7494932d2f94d1c7c8a194aea9ea4b7143c504c55c66634d5f2dcef3167a57d23535178594d5d55d4b53d748b8ccd0b4f4e9ccb122e22ccf6f20e9aaac2c2afb335e54750525b489d0bb91a833d09d34b12cec2e92123509d30b234b711a52b4cc53465363) (k 8 17 0xeaa12148d2d49d2ed0f2d2a4a52284852765a929295f6ab632d242df274a5255d4155549675d56944e98b8d252b8ad2a4a83855f57525335497527d0c729d0b274ad09d509a1504722750b2a8e24b47d4959d55753637c8f93171231c96abaaad8ef24f4750f342eba9295d4952d4f6e3793c862a7b4d25b894d5d24f541625a9a4a44b9aaaa0a92948aaaaf295269a3e65a9298942ca9be45e6ae96ca481ba4bca524ed269e5c4f91a49aba529de8e9534a6d24aaaf2a0ae2a4aaf29252555895c4d22ab63a49f32d1f32510f94cd76618a99a16f91a44925a9aca494a6ae925292aaa4ed27525555750571575354b4aeafaba9295f6aaa0a4b792f24e92d556534929a94aaa9aba4a78eee0be73ea5)))))))
(br 87 (br 172 (k 6 12 0x122c5252315792c5353cd29b5a2c349615e56233c7b20c8b50a9c6289a1653558d0494a6ad109fa6b5356d4b698379a32f2b735818a3cb487cd6474f) (br 177 (k 6 12 0x6598ea965cc52dd433bc658e9628a7504a4c95a65b8d3a19de4b1a677a5274a92311497b917ada3f9d23632cc791a0627b231964dd4d4b69897a2e4dc0d5b46ef634d1ba19df4f) (br 187 (k 6 11 0x33cef206a5afead95aa3b4c52da67baec34d6e679de8bc6c51da68198f232862f2a4b3cc73be062acb791943253232fd4b5d84392691a9c7d45da619e5eb3aa92d4bf19f4314e8bb4de745) (br 192 (k 6 11 0x2a5493e4a4ac5790d34d5e61a75b91a87291d294a86c524679a4b3d0a9a87476998e7797354d439485ee8e94b4cef7c84eb729ec0cf952d434a66a3bd3d17634cefa3a1f434d6474f) (br 197 (k 7 11 0x2ac9b3bc4895aa3b4cbb206b99a6a3a52cb0d33dc8b32e8f1b21f2311f51d8a1c82cea56158a7a3cd2f25f4f246979e6f2286f348ccb3bcb394253b4e52177791845db1491ca53d7c854bcd2f4d5d345) (k 8 17 0x8da0ca3a06752ed0f48cbda7e22c9b3dcc73be064be86a59764d54b659178d979524f991a44a3a525d4ba3e4cb4a66a919f48d97647d554a477d1cad69a946771222f5b47c81d1d8a1c8488b3a92b6a3d85629e8a9956bec8c5951c51f12798b3174bc978f38bdc4c4b2e77d06f24ad430f791ae65faec55d3591af6cb2869abcc48e2ea094ed3948bb0c2cf1ef7920649aa69192b2eda6c515529d412d65729246cb9df3d7c8ef34cbb40c69952f34d5d24bd1712b5555db58d3a9ca42aea7ca6468be2693450b734e5e8b8d39489eaf32915394a7b49918b1252d32a5e651c51da75311f97a827c9df0352c3be8e9ec8e9f95)))))) (k 7 15 0x12b2b58e5b99f0b0ad63a1f2328649a466797e9584b4d54f47deebb17e3a58a308a158c0c33c8d5d922a395a31cc5134b11238b94ea0ca4960fa8ba8525644e904b94d27a212a4d8fa53aec5496e83162912b69e18a58cacad189299ab4c5d8bb8b95a9291653956489522fcad4a5a66899e5a86999e7919e5ad25612a562f3))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x3004080400000000000000000000000, 0x109c4109400000000000000000000000000) :=
(br 133
(br 142 (k 8 15 0x909211c89b791ef51172751a454a323a931348bf254f72979b262694c93128d944c53250ef25ca32eb82a184bca32391525ca32511f62731a69cdcec244d18cad25c952464d34d0d24289a4c496a144d4c8725a5213088cba2395946107298a66f3c50a8d85525c9655c53d8c8a92e4e22e4a11a8a916a911ca8a969655199e8a3b2b0c457124a89a8c9f4b923e9891f4c6a63dc9894468a667d8cecaa54ccd41c5525ca3216a7daa5690a2b94645ca7c5ca32630c26952e8454a32125722e4e21a8b527a4dca75f94646b0c9b2543df1226a327d2e53210a389e45a9f6a910a24ac238ae4c4b3aa8ac31913729d7e4dc97519194adee4aa654b8f2324b826aa2989516653154c72991d4690953dd3250da4594d2389a3192a54a1f6972a572b7) (br 82 (k 8 22 0x12f146525794665f31152a4cb498a5f0d1723ef1a49cc2d0c844c5694c9720186eaaae243d6655d4ca9254973312932da8931da89a8c89dc65512e4ea4b5315a426661a8cf254923192e58b35137a2ada5ca368fa76978bf50ca9132a4a3254a8c2a57e53152d9cbcbb2866231238ac34530d6d4ecb08a65d8bbba969aecc66a25e7bc6d19869794c5991a49da63192a65b65179a49523ed336657929a2ed2569988548e4515ca6a11ba4cecc34c61a263b94ec6897238e2472a9ba128aa8b3a38a06337d) (br 91 (k 5 9 0x1213dca3214a4b948c9f29712f2717e508bf4b94e2fcf754ae47f) (br 64 (k 6 11 0x2e9f642aa4990fb548d24d53225e322a29aa2a62aa519266629b1522c8f24d532348993ec9c455452492d4854d4c5413485d214f228b4d18b9d174718c9450c226a3249e2a9ecd497d0532c3) (k 8 17 0x11912f3116a3ec9c49df2a48f998a1a8a9571dc978cb0c998d3619f668ae447c8fa5d225d4bf1376752e6e5392b47c1f268932915a67a4f6973127a8fc8495c5452e628a9f64e59c8c96798cdd572669bc3d6314f4f096ad33d286628a92b90c9c244d1284b17c8d12c63228b1946d2d49d315059527d321527e435319b94eabac6a7890be5699389d8627a8aa32878a7999195053d9bd149ea3e8ad3c9b94f3149d7229ec324527122b924e5c9225d119a289729e624f51f93df424662939724c527bee2449e622a5734d0b9a2a9f711cdac45a82688c24c8994ba6e5a5494851909729d2154a928ccc5362645916a68d24791522c8f24c9f64e22a86a5a24428c3d989ca5ad444d59515c4a649baae4dca7a7a5f192e21e4d128712a0d25862370f40cc297e2fcfa971cc4b94e7925e5fa42a922c9097e4cb4d7335)))))
(br 129
(br 87 (k 7 14 0x1b6958f7270cf470765d93b1ec9ec6e4e0de87a46670dc378fe47a381f4ad4b11d237bacc25691bdd665325c9d92b2323b52c8e3d8a08ec6f3b47b338ed1f45aa2d2e831621154d2ccdb10a8b162aa9ec6da569184e8a25f451b94349d6747d2f90848d1649906429e49cad27c984995196a1e4a92c4a5ab6b9946589ee1ea7) (br 97 (k 7 16 0xa3a4eab8aea31bc939ec7f27c285194bb2c658ae5f53c21b47a78ae46ccb9392e8f09e945595631914b1d4850f4890a5aacc59851a44b92d4b1264b31223e90a9fab91b4850f4652ebf12743d46232cb4ad5b46d2ea7) (br 92 (k 6 10 0x1625095475232c52143d96316d219a83da371f4ae4e514a54d63224d1a9711947a564854e3b57ea908b418be5045f8fa9e53d4111f52a651e25cf74857ed3) (k 8 19 0xa3264a92845093e4c9535712a5093254d1c509529706fa79b616665906b3d3cb3d8ca7a8299cecce1075736c93bb88e28363127774ed2e4ac2fe9e65966959f499a47197b837a6b4f43c8fa636353834cbb24eae671266dddc472324ad22f729cbe3dc9729c4894e6f36c53c8cd21975723e65a5c919268ca6aa7196f739c746d93b8ca36283594d65612d4844165cf46da3a8dd3c9ea9f430f9389664f48290c7c51b443da36264a9a188b394992d4d1598a917c9f2d533264d1658712cd218fc641bd358e8b325ca38fa3634e432b48c9c59eca4ad3b9788b345334b63a4f8518fe4fafcb347eee2cd1f50d2b9387f27cbb24cb3257271b85d9a4938d3774bd53a3890c6490a1e8da32bf12145a365dc7c25a4e9dcad2e11f4f2fd4313e97a3b2b7b893a5cb54d440c64993154ea5))))
(br 134
(br 97 (k 7 15 0x34c8d525192e42e67e9ba8e0755093240a5cbb2be5e5d0cb38e5e48519b389787a8e4f0509d47d266b24dc97b58a13148da391940ac4699ac58c9b4b52b0c64d8a73f46d2e0cea52c49f69afc204995f8d61327ccdd674da8c87a369096223b1b43d4628cc5398a31acc54295ea7) (br 92 (k 7 14 0xb153a347d06a1e8929aa643b8c2508fa5891a234614ca5c4993e09618b3b454d45ba95154b9e4538fa49932077528ba9b234b74ba14909627b8a1bdc8a8c3212c52e8b2321ecfb1c4851f4ba2090f4ccf23593343dee1ec792149b5f91d5054d90aa495a462a4af2c6822bc9b1848ba794f5149da5ca7c6c5fa4331998674dd4f2ddf6d3) (br 87 (k 8 16 0x22d4129e7dbe45ac646d8f628c8327c269f48da9e9e4bc3da9ef22552125e8796ea7d642edc4f97d88fd64988844b93e39276a79f68da4771769e41f56a418ee7d8ed29cacbec8e884f93c96428df2116538734f3b462bec53de4f93c9842549fa78a7768b7234f97d87cbec8a89ab5389a451c95718ae5ba567d87b3b8775989fcc497c6d362349b539ee4ba6497a86958979f5f61da7759c4725d36538973b4a79092b7baa4b69b61074fa38a7918b531ea6d3eb236d8f1749f9774714f23a28db0e51b48e3ab1) (br 82 (k 8 19 0x16ea32ecd3139a9a6a91a5e7312c2665eb2a323493e9b1320cd674dcf7a98c52a4ed1527bd94d21e5712a4811527d9a25a9a48ca644ca4e5e544c54fcec47ea647d2346eca4652b47d234f93b26cf746d9997e2c8caca228d3812e2afa5eb2921a685ba6eb39ef5329ab29a44293225c4f24d525a9772f0a9594cace9669f9dddc265492a6a627691bb476d3565314d22427baa469344a14fdb496a429197925a9ace5499dd8c5496a5393268862cbc54e6e7bcec9ca9b7724765198fb3b4769e4a129cd14f8a2bb475594c512b48519769f6d334d6447ea63493e9192b3de5e1ee9bd4c5a9a47ba5b2f27e774f2cada8a9ca94da28aa2468dd950a13254d965a25f459acc416e3fde4f214e79ac9420e5a2b483ace4d222ca72d469346320c2a322c852d5322421553126de42559412d45531d) (k 8 17 0x4644cdee3dece9b8a94e519ab9f4487522aaa9ca9a4b39b69094d48d358789bc6cd39792f4867f311623155234a3224df22a4f998e044b8769272f485525d897264a92ee63770abcad1b7b9579ba4248d21878c54d53f4e6636d12f548a91c891d24d27c9329c897aa4f94e49998d8c34cbbab92f48d4648e1e1db15908458ab0f98d645497645a6646d4613254a8e634f0994e5193e5466985da1f37548a94b890aa4d14e49998d149c8f27c9321bc1bc8d35548b9bdd6729c9a9b75747e9e23293715a14d52336e760e24ca4cdbbb81c9c4d12851926442a6aa94d9393e5191e49916aa9214689424c9529b2589b1c4a11e45f8f297a421289aa92a87929cd1284b12649b2f84d5946f36d232dcd22146923461254752c4d12642a4852d472d08b5c69454d4b53444a268c23a9627d39c7547)))))
(br 125 (k 8 18 0x4aa7a25da761c9ad5d4729ca1cde5f3126a2dca5345353c8691e4b92a5b60ea71124852652a58c742a5c62e5a23b56f4d93b1a54d5a5494d67b211434f66a29735988a4a869b2ae5baef3d5ce766153d99826d734ad499db0e9727630cee25eff572764d573679f871a575936cb10a2cd51d16f3b4f61e1b9622a6425aabc8ea62ab92e910ce3594e5b92e90962b98f9572dd3d0bbab96e952aeb1a78b0a56a7ae4c3a3c5412eab94e9bcbc954cc9a9da54c853d989214f44f66a52a472f2c63a2548ecbd3d2c69f1b) (br 124 (k 8 18 0x28f3116752d374ee7b2712f312a693291988992a52f1ca998de22cf73956a4ca4472858ad49539522b6a5a7d938aca969ec9c2d56759a56f743d2f578629e4d125a9ea9a2aa8a910bab28ea48ac4488d2b504512d7da29ca5aa65864f5510995347d4b9524511654994754bc54b1573191865f8a3a76c329e7a5a853a7a61d14753942c465a68d254ad633210af87a4e5cc7c9ba7a8f8b6a59761d4e51c6324dd432869da6e99cc51f1337b97e1c54dac989d0c64de28d213dc5fc644dd27bcb0e34666312491c54d8cd64962a4a74ccb50e2545794f44d4cc65262329b47caf5bc7498a3a90a928f83171a2a8af5ad3454532a6cb55d8cc6d41) (br 135 (br 140 (k 8 17 0x145654ed4753524e8ea638f11da1acfa516a98cdc9896c9d8d1a1a36b311f29c52acc5b5796b459654553d729ee8df149db2ad09694c63a768af22cf7ac91d3496d47425cc3a9d15355753146d324d4ed5c44254d21575593b52f4d4689b69ac74924f527485494c56d2b254d334525f352eec472a2aa2a6a564a54d5864d52faea6254d212a690d655d4c48acbc4c475666ca76a2b352a2aca6a98c74e231b59485514c55d5246a544a9a434528b7d5c56d3b5154c498cbcb2ada594393168a98cd4bb9d0c322a62d156d9aa5e30d792d4d19d838d65655b439549ac962b28434593a3a26b3b038d662ab2c9d1d1aa624ed6d4dd354749ad149aa5f5d4c533891439a8a52a7654ed35a28a3d153d938db4d63a5152198ce4659354858d04b4961af26958d5154e59caca3b435e440acd6a16b3b49dda4c49ca6e7bd16bb4d) (br 138 (k 7 14 0x49c2a4992e5364ccee1335d30ca74cd7e36d35475c7312ae4cd5d98d549a93598d24133c5a2d3b36cbb3b871abcdb484a62e57f1f02e6ba99d640d4e52d495acde48ea6b312bb5123a97dc42d4e555495acae298ec5324c55130c8b29c4ca92b54cd0a52579576eb3d) (k 8 17 0xaaa9b2751c61972939ca51e8aaacdc9c972b88a49a4794e4b9a6cf4528a7345731f16e9e95b5e5454f65ea395d4f5ad4be461e448d479ce84a3ee49f9a49f951aea64bcaa4aeda42fd2f34b722c95349b292f25ee5517122eab292a72d75552aa72cf6b22a4bcacab591699d24db1b630d6597a475d14eae9869ec869b3126ec8aaa8fa7a47d654f4a6d256915eb92a430ea262465b294a4aa7a9998cd4295339394e29c5ca66b70c3bcacb6d1ca90c9c4cc6f24ca548d0cb2cd66e2649c972d1272b5136daa365cccc4fd53346b22e66ac39e82dca56886f61a673f36c61b946898654c844f53238cd6621973f54c2652252972d1116ad996a71a29c8d24c952b51392e73e4c92e98cce3f1d))) (k 6 11 0x9b24e5aacc938f2cb2fc76891acd5e5a4a94d94f8e89953d1d3b5732b1419396a2a676ae657492b29a8b92be574325e122b332d2b9392f4da9e49d214f49b48e8a9a859c9d1b4bc53d672b1dd5f19)))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,true),(138,false),(142,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,true),(138,false),(142,false),(146,false),(150,false),(118,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,true),(138,false),(142,false),(146,false),(150,false),(118,false),(162,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,true),(138,false),(136,false),(140,false),(144,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,true),(103,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2.result

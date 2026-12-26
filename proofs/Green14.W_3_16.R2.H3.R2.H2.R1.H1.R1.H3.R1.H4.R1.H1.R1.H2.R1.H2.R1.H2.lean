import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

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
private theorem closedC1_1 : ClosedState 0 238 (0x40200011004000000000000000000000000000, 0x14144101c4509400400000000000000000000000) :=
(br 114
(k 8 17 0x26ea59b697a2ed3156bf1374d91f3ccdb506168c848a66abde52150519a78fb36c90a828cd3f1642d195ed6f3128cd3d2126ea3c0855d21a7de57146541bb82054a4cde5b5224b10c258914626f2a0d96dacd10b45d219b88bafd4183a333b19e9b82dca97ba0671afcd333e2e8f8b2d4e3247df731069bec66cc52b8b8e332cd336c932c5035f90b2c59ec32ae3f93bbdb6242d0728f433ee9a33cfb47e620c7a9712295324ef3a2fdd15693bcade6da594ad534a695b7913238d0b56db6822cb474ed2f8c8a6a0f4f5e4c323efb15ae4d069327)
(br 82
(br 97 (k 6 9 0x14713b5fc2ca393785a662fdc71711e4869e9d97f070f34dd078584795abf36dc621775465952b5655456327) (br 93 (k 7 16 0x1555042dcba8c90b36cbf909072dcdb1293b3871a1eca73ec5d41d22384b94c4fe51dd4174b94c4fe48947890d0cc521466ba2835dc2b1a465315e6da6c74aa89173ec7f28d336643fa86518b7999f779b2aaa20683d0495c5cfb466ea3ef127103b94e37a452128dde4995e819e622dee45d41262a728d7e29c99a2db6ad) (k 8 21 0x122ad2c54e4b8a34855edb41cfb15eef0db2cd7541e8e7195a959e65047bb3e38c5c8593a595413bd717ba642ad5a4c9e6a748815a53a449d2bdc68fd8c38522a4bcd71d884ee163890b779c2911deaf0e29dc6853bcd172325395ae33bcdb41eae2ccab28edb3bce32168ba833115e4b952e112e9584caea59b6e8f273f88b94f7514f892b6420e33b4c485a06839de9950546bf0f3556629395a15aef41cbf3dcfb1627ba16f366adc4e94654ae499aaab890740cfb38e8e2ae562dd4f33498afd3b7983ceea38932bf1752147130b1a1c53ab34884c8946697239342a8b8a4d56b44938911d52b718a3a5ebf29d2741cb73ce169982ee24908ba85dd562d3)))
(br 74
(k 8 15 0x83daca8e3d2322e68a82282c0a92a8e541d72aa8ed42b5413add4caa4355121b6aaaa8a825d0822a4b12b52234d969eaf0854e8ea568cf2ed1f5798f48c9b439553e82d17475049ba8ba42b3d233113a549562656236c67d1d7e5b9473cda633c992acad2dda3270920d21699e2dcad4cd32896d416a744cb1216d472a1475d4adbca42b8d55495042ad322655a0fbaab2a992b54699d44ea185b12827515a9d32a90ed48a51cbb1557ba3e29cef2fcab8596c5399e4916b4c9f6a094ed897656a8c6d99e910e2102b7122ab264db56ccecacd)
(br 170
(k 8 16 0xcd48742a4a62b88a8a62b8d5c7f0db4c52295def122c78a5d05dc49c5950b7448e23353b545315c5c5344baad107bdaae999dea18a3aaeb59b779a7ac698d3497aa6b2a9a3034d625c56556525f51a78890bb79594a19de6dd35911eea19df892f38115b519d85acb75c94256e359519ab39ee56d955198a145895a30c42d33bcaa33b216a8cc5262629b54498c2c5e521a7b4ed621b3b30d3142db62fd5133caf34c69aa34fa39d42b5795469eb68ad146af9d8ad2a66245)
(br 178 (br 66 (k 6 10 0x8ccec1de8fb35236319e5996e28cdb619962250753d9b4716e2dcdb2acb32459a69986f3166156b8b356e5c90745d86ad) (br 34 (k 6 12 0x1524e9763895ae11a53116256b0c5693acd08c9b6996c461996ad274a1708bf32cad988d251c998e2ad15a811e43855a9d2c59a75) (br 26 (k 6 13 0x250e470861a64bb145229d15a2d6991746f4897634ae45c922a90cf458da36cab30c6d986b91c4e14e8db384f2408e10fb3868e24483b1ae4cb4c9315c5422fc8ba0ec332d5a75) (br 18 (k 7 18 0x4ece10b1488914e99b6305fa645d1c5755c8917099b471622c59af320e51870a449728d7e658911ee7166ab441c7132d22368fe30d4699aec19a9336d234ca2e3783895a1c8962e8c3a3a46772f2c3a9e19a9953a6661b6c5c99666b025915a6d1474ca9a38eb46e1965d59f475c4f3186ad318669646798c4c842569b6d6264a12c498ab4f219a98ab589126559b661a66710ef98d357675) (br 10 (k 7 13 0x3f9638ca8298a44334e148dc459262399c2668bf41d1761996ad19e6188966bcc409122b43f32c5d1c5223f8da5188bab47199aec558b8e24e1488a1c2ce347ccf1ee5794f53d1c50d0d4667670dc438aed7236cab204b18ca334c32fe8e79a642e57e619c53a2bc9b30ccb11270aa2cd569915c46453256c643f95a8cde56275) (br 2 (k 7 12 0xa92f2911796451958942750915c9425e53a268409737946531284bb4d0b1a68b1449520d262bca321868ba829116c619f6a32e8b12a41b750488da3ade56214647a45725492436cb76697e45cb72fd8630d961c2bf17e7095ec332c42cefbc87998b34eaad) (k 8 17 0x1de6db4291cece114699a3e778589b661a647132d236319661b52d08c3b8a8219b79545913325caf319a695138866a8c4673e91233575ef12172c099b79506eb471b62e531334e15f8bf41d17618c338596ad0b16789d2b47da2eb1668bf33d1761bcc5694e32cad1c5223f861ab589368a74ecc35188bab4a79b74d99aec685239da9a0db779c658a3ebf30c50a3e70b3ccbb18b938581334322b919148ac632a093b49d4f3223ca458133712990992bd721a6b9604cd589425d2a27128653ccd606f2a0dd4a8a32c0d368e15661a7489232b1285e6232914cca310b5097958d625d1463fa6630d7240912509c5760bb28d7ee117eaf17eb926c57a2e2fe0ec332c16c79ab941248ef518db99b355a75))))))) (k 8 16 0x6054d123491875115114367a174d6693745d876328e95b32c49332ae99a758da4879d36f26554da092351ea34f14758ca31fd8da48ad58ef21d54da087995abfa56a3a8c668fa7088f345735715b8da8c9c173796349da4a622e479a56a3a74ada167b870a75216d68e61052a08d228932890fb79a8f79a684ac835c93252531385422e4738d04cd3d634ec5c9a2556a5813368e3349979de430d725096e892a4ba29ec594f9dde4b3963a1b322338d277473cef34d232a6e04a38b1a694745d8651dc29dc84a7a8633cbb42d173bc6dbde9b31147384c3b195345cb1dad231c347a79172ae7dd1d53187239394d5ae634908bd8e92bb919a694345d7f9ddc4bc9c20d4591a4851c4e14e91228ecf384c35c8e12ac83b0d5a1ef310e3794cd04eb75))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x200011004000000000000000000000000000, 0x14544101c4509400400000000000000000000000) :=
(br 134
(br 152
(br 149 (k 5 7 0xb5a5f612db5332ada8cbb6b03410f756d3a998f762d343de9b51) (br 121 (k 8 16 0x2449930c48b34c4b423469a5085f9869d26455d9eb9286ca42d19e296524666abca1da8cf30c5c986993472a7509255216a8a9209367b35133deca850114e2489c2cd266ca5086695e6797e5dd953a3a8712a72a9527ea4923a8b524dd0f1b6f7b295d6849fb3ac49324299aaed978a29ea8d976a574552ca2fc7134cf29dcaa942cd372fc52bdd0b38e2e19e672a4931c717458af2c2a5539172fd865848553666c5) (k 8 20 0x132bf38cfb36cc332c694b0b3ac4e544fe5eb5a477517270d36ae18a5497252893571fc8bccc6295252adca3b28b924c4a9745ad36920de68d5cb54cca39d8a50ff752d45aadc9a1c45d1eec515495294b516b4d5099648d95254c5294c6b527f57aec2ea9a294e2519962ea3885f99a65d95325d59d665815769a751548525430ce24c90aa529ab5b1a444cd9a5f986659234cdb6254b517e6dd3450cb56697f1712651ac72f67867d957719e529b73b16e42acb4d14e52a6f2f7b94f2fc51b3cc332c2ee2e97a7652bdd8b0f)))
(br 140
(k 7 14 0xc55f56d0b9244a54298dc4927b084894a85e4ad36524e9f85aa4f8d5b565b0e5410a1aad4c39d887ced239fa5e93dd45a98ac29374ed275b6ca2d56d6149da6693d96c2172deada66cec91cfd2b49eeb512c2ba8c5694b559575a4d7418b2f51cc350d3f4ae9e2a2b2a16a3ae4691f4919d8544e342c2bf4b475aced3f4aeda315c219e629ef474ae4f4d)
(br 160
(br 166 (k 6 9 0x4ec619c2999b336e76f314f5b56ab2dc47b9955956b36e7653e5f630af5a9972b112b2965ccb0355) (br 76 (k 6 10 0x2953aaa8ca6150a165092e4cf276c35aeb43cc91b2aaa3855142852a2579134752aa95d456acd016b34a544841b34a9b2aa23aa543292a3348552b6a5d) (k 8 19 0xf75951246b14752a462a545d92295baaa50c51d4dbb52daaeafada89a19abeabb95ce8ca3a8cae754a336abcbd330cecbd335288ad6e3452cacf351f0a11741e6691aec2754a4a9232571a41ccbb1a4448d3a5485b9ee34b3595244e14a88a2dcc3314892a4913296b48ceaf351eca712d5551ee89822693524af32d7679e545d9e6499978529f55978a5c1d173be46176c53cc294e15d95284d94294d12d71a2a6bb559d8b69c2afe5585554cb95d842fbc5798a7f16565e5494268e1ee8fa4444d6e6d9a66185bb358336d9ef320ea7d1eca5f4c6b3bb55a8a7a272b12f52e9e89bcca7d1f0a186392a47bc4d09606aa109e2b14c0b7a84aa2d6e1555ec94758d2b5a6c285)))
(br 168 (k 7 14 0x1723f9d49534aa516d588251e6cd1554a4a9744ef12c52d44a96bd92faa3866a12a71958334eca852669f8a39ef652ae765964f6116d34e763ee4f7500d56ab5aba69cef1299d5489a1270851d57d994d712ae7628e55cee7e594c5213479b8e1959474ae4f4d) (br 170 (k 7 15 0x18158c30669ded81576762bb3bb1e2450cd342d479da5ebedd44253bb8975c08b6e957d6569211399a770919553d6d51eae9fa5f99153811479ddd6f228ebcada84909c4b22d2cef6a60489b32b55889ba16cb4d) (br 174 (k 7 13 0x4dc594a5c387b3b29f2f27e30e349d4cd10f3a8d45521ec52d6761e6a3d3d0997dd46278a468ea316fa4bd3bca8755b5955f6ea4ed2f1a4a15ad8484ad6a3909a1a7e42451d72caa12754fca39c337b294f4bd3b1c25caec97d8c89ac69dd1d8a09da7f795c6ea20ae458e92b4e556b4d) (br 166 (br 98 (k 6 12 0x10f58d475845a93a58902b6de49397229eb910395b4b62c89c24dd274af02154b9384bb1c347bc9644ece144d2638527526d6408856042aa04bbbc9795868e211475cb0275) (k 8 21 0x424a4af3692f39922651e1270885bcd0f58d47216a3e44c79b6a39c389605092cea7dc6765bd0b51e8628e87cee7e0cfa4aae50e774793a5775127bc893a447d5c44ed795ceeab924eb8e44b8e256a1d4a1a4f751473ae26120eab5cc8b532ed2197696653b6c72bb5176b8b32c49496256109b9ddc441977094e89da13715a76a24f6d5c563a51c615e65c2575b89474cd27bcac2c0e1442575266e2c4a925494749d0928f7525ebac3d71bc981256c0dd53a2f284dd5995a76a2129d6d74a03922612ccb22b4ed443eeab48fa84de56a8509db8419655815b4694e93b32d2219f3b32d32548f343d4721f43429339f9133dcb10d3b5a8f3b3a8a3a7487a1487a8e759b83ad1e4f65)) (br 66 (k 6 12 0x2942dce11a581e2afac52668fa46c4a8634c919da9e9389151d6184ad36507b60c9134e769f90953e5e19e7bd1e4f75) (br 46 (k 7 14 0x16131ad8e241eb13ad0b6dc71a19b711973a49f121b4554ae94c69095b527d2b122a92b7d17b9da7e42666938d89025c94a3a92748b342466693e343cd0f669273690f3cc4a1a840b34ca4ae9569ce8bda4f8d24fa5c4d94142ceb0e7515458a1265a54c59d93b47e7e1234f18b09978629625c99b472464f75) (k 8 16 0x63423f95c68aaa5127caad57d24ebee945c99a5ed27c6b4b650186659d46a2a92a9118b0f186a30351345a3aad67653ca3a1e839973b9f9471b65bafa79afeb8a8f4f29eb5a1f3b978125c653cb76d9ee7dd1e4f750b50d2a5c68c51e9753a866a544aac419a956767634a96ca03e83ba5c6a94629147510962df46293a15ebb19af31a50f52e545c5b93ab2abedd45ee769f8e14266693d944211ac55d4751759da4eb15944d2caba89ae12764ee5e939c2af0f3528bee959524f652cbb15d5626119a5a9a46b61))))))))))
(br 140
(br 114 (k 6 12 0x14f5b54305a9171f5fa0e67cec3156a61a9f2714fa9a473112329565a7986b685698acad4d6548e635d26521) (br 74 (k 0 0 0x0) (br 178 (k 7 15 0x11311fa7a6691a6ead90ba1aae294991eeada9cc5490c53de2644cc5a785c56b99546da17679ac6f72b6b3a9e6dc3c36e1e79cdc2bd768790aef9896da596da4862b854f5b68e44d0f4c6865e43be1eb1dac6790a71b6cab97910b8d48adb479d8314a998a96a4a76f329ea1999bcadb472b64f4d) (br 182 (k 6 13 0xa8cdd1f5d52120691abea9cc471a1655ca8c3cad206f39b937a48c3e9585a390f2cf479f8bcab6a7d1e4e4fcf756e4228ea8e2ca8acd67959632ecb5b6a9d09d87de6634d) (br 166 (br 98 (k 7 12 0x49cf779906b1a1e5ddac61a4e5467630e62654fa3cd0f2ec5970a043ce1e9f8b597a0e4294e931ee8399e7197679adc33c874491a4996e40d571073b525624ed214ad2f1464684f665574b9260515dc8af259085c255ca7ced7347) (br 66 (k 6 10 0x7b93b85b345ba62d130c98a76334db2f2cb7baa24acf31ee83a44e15e5c7751866896349d3bb5e9479ac625e9bb34d17b8f371e545e56b22d9a699a26192753a1785) (k 8 21 0x18a7421edb2776b2569da4c624ed3f49d2bdca92cd31abc93a4ed4966a44cc99a6908b29d5d35885ced274797355d3b1a662a1ae49da4e958679470f0eb8d5449d0cf4c9766113ad12a4810c44e8eacc9a6622a293276a4dac9db6d722457927448932b1709214bd2b4c493927668d233dc298c0cb1a9e81dccc18cd3d8d2708b4a434726ea1b8d6342d2298ceca3ab653d634ad3b668db2dca998b2f6a50d3731a30cc4988b1cef6b832627bde4988cb525b6b596f0b13b6693b708a1ced2f4ad7347e2ad4a1a925c8d298897c4c2e692ab8b181c9cb58e3c3cec2293219e7d588cf4eb84344ea4098d6d96e2dd3aa8cc56ba50f756d51b391e4ed1349ef21a66238d512f2588812a6a258d3256a4cb9a069da936b0d15796365a069d90b2ce92db262b75ae544bc5da4297a871328661d8c51e0651c9da4c9d6b85))) (k 7 14 0x1b9a9a5f31066c7d03a8912909639532b492a29089fb2aa8a9f2f2a36b48dc55f66375292a8932bae1432e9e8995aba89930c65d3d13a8a9226440ab4a8b1b9598ad49f8a3d3ce112f79ac687cc6c248d2f525434feeac5))))))
(br 144
(br 170 (k 8 16 0x2670743d3740c4dd2fad95732e6650ccb40d2f859378f86297485ab54db6b345596a4494e4a95a58887c7ca11b655c0d7236c2ea9a3adac812acb14893640c81ab4a12156152852a8e6dd04b5abe8bcdd4b2bf2f4fd5e4ac87a16ceb2caf2675740d874f0d3a0986267416d8699b661d054b4ded626e5d9ef417991f2b54daf8619fc8f9c4a92beb729ac50b12de0e9bb4e8e3dcc556d074fd474aea7131de699ca534214b5ce94abae84c2206b9a3f0b3bd5f684ea2eaa6a4c5d16ba68e2baa04b994dc0a3eb72c281a94bae858b31) (br 74 (k 0 0 0x0) (br 114 (k 5 10 0x18b3141d131f683a26b68f74ce624ad135b5635726289a844493144d4762b2d3b) (br 182 (k 6 9 0xad913612b4a0a7658a6e5063e4dd417ba944c5415d93787b149da7e95879dbc5fbdc9dc2ca1d6d3a4ad5b588adaec5ba7f0f4ad8b4d) (k 8 14 0x8fcece1286878a156cc43bd1314b1f9d93b9789dabf4353d7d98a83752825886346143f62712176152e54a1a826857d1c3415692fc4ac22ef41bae14659435059d276a0dd440d1730e7697e24a1a0f615d93b4dd2f878c8dd4ba9c49dd868ec52624bcc34c54abea824ec98a5e3be76bb1d47bab70f18b473cec223e30cb238502509d57d224989c29d56ad442d9a6598670a262e4a136d4710b6959a4af2a5c93350d3f50561899139da245c93bca857b2ab970ac26566244c5cb870a9d0cdb08b2489c250ac56a38485173b54ec612269db2a4ef6a75276818c360591382c4ad4854ecc42b4b91d662c8e34b1ba849986bb2167bc3cada667bcac3de564fe1f6b0b24bd41c6931165434fe1eb727e97ab69593bb0d1d8b4d)))))
(br 160
(br 132 (k 8 17 0x47d075f99a6dec436f629913f45e62a4a0e7dd8445ccf3166219e91316937511f33f3a51ec256838a94c51b4b5216a3d85c516ac6a649daa244ab57e216cb34c67bec3899e5cb8a4cccf2e6c24c8a71d55aef19e77a2e81e7d9a57c8f9de8b97d1d59f2b10b41d1f54766b5ceeea1dee32ec719df1f33a38aeac58982548533f3a4cac3650711145b42e3e67a2495d45b7551ca554e5b08aa97b32dcb61594e2176715541c5761ab173a0ef1559b5532c66a5e65b955a25ea3a0ea3262919fcd0aca912cb57bad74b582ed635aed485dd45fa266da76bad5512309ca11270ad4b59d71a50d0b20e8bccc8bcc485c9eca13398a169ba0e7db94551d4679b6b52153a56d375b6a34d) (br 170 (k 7 17 0x2645b97261976a553452ab4453947796e2643ab50b5b0b7ace99f1de69d5eea0ba852dc815f445264951750eadab511fba8e242932b0a971a2d4950859c485c6a979240ccbda98429e1642ed62fd6b77abee285d99e8f9f6efd09d42a6ea3896b2ddc56d56d6557d66581a690bb0b14156679e7c1534990bf36d0b8fab4b7d86f62fc7be857d8b8ad5369217ead5370365) (k 8 15 0x750ad5e56a958e11ee85c68f742d6b3add42b56a3ae54549222a56d5d56a428ea45d5a3bd176058d31eb59d57645de76518d085763a8c6adde62bd1324d6b32e56c525e24d81b2aea3dd0a9d93bb686db8c469225a952cf47e0647d337db944888ba9a91b292f246ea1c449634410eaab8914eac77510245cf75297f6a5a158cca23ea31fd57ba8912a69b652c2a6ad57617e8fa2f6523f755696b6852316e4c92254abe858bf5ada157d233ad95e60cd4bce2baac256a4d3b1a6a1c0c8bbedca04a5ae9a1ab8abaac2f30a34cd7538a9abb3958b5d)))
(br 166
(br 152 (br 109 (k 7 15 0x2ed2b0bba8903719ee32d6340e177531a50cb53af142b43fc3d2b5ae947ba162d689c3c9da06bb4ad6b9521e9591445a122dccb2b4a8d8d2b5a9546453a4bc7fbaa7681b6a65122568f75d8750eabda92531fe1e799090f34994c7f1e69bc0ccb6510f1524ec24733359e5da662ecb97bb94244511f4815a8aa1ee97c2c4c8f2409425abbceb55) (br 190 (k 7 16 0x127102c49c258d995259142dd439302c8870b13756456a9d04ec0d2b2ed0f5a8b565ed465aeac0ae681d444eaa2275515ae544eaa245154dade4818979870345e561425493ab528d335d98d28d337992f2bc578cf65b024cd4f4ae938d878c32ecf343c42c52e6b0a92268a4adf175ad3364561655c50caa050a50e0599628c56776b55) (br 91 (k 8 15 0x592b434c85a66cd344a12a5e62e4ada16276ca97b34c38790b3eccb38cc3424d16555a8515ab1954999ee2fecaa8865b3e1e2049d2a5760ca99344a12049d56ad415ef72fca7b2cc32b6ef879c615e89bbcf730ce35d8ccaae5397f8d79b143dd0a16b8d2699a08872694669322656b8d308d2d976a2a88790685039428d238ae4b562d5499b0230eae5087b99697b347b97eb930e1e17ea5946e32ed33849f6e5) (br 181 (k 6 11 0x10f49c87857b3d517d9658591781b34879de71d9c38e2e79a1e24e161571749e06bf10b9ba4f4b1de71a6713) (k 8 16 0xad30c7baa2751546531aa88d14ead45d95a33cc387d9467986e521e8990f619c2c513212277b8a32d94ea1d48a2a8cf42861aecad6352b43d6a2353338cc3729bc7b9c633dcab298a708e4244652150fb288f3456a4cdca3ed3332c6590a5a98acf3cc8d18ae12645fb0d024b0a9152b5152c699ae53159e468c570867d95325d0cf4bdee21667ab6bf17ec8bde2e554f39b851b3ce142cf33ec59a56cb30e1e1775558c99cad0f778544eaf722ee31764895195ac62ed331351387951ba8a8cad0fcaad48b9de9b85fb3cc3878bf79d9454a8697b9432e1e77b171e19e97bdc2fe16abab699adf174dc45d7ecba570f17687a56ef2a2c698d5456a21ecf54eca50d8d729174cd8b8feb8c6ad475395551c685a66c52e6bcb02a4aa76510f21ebb3ceca72b1a3bcea38d3362e3f8a93))))) (k 6 11 0x28e85cec3be4f434fcfb15543d4733ce55f8e543d5551ece66cdc34ccb3ec77e0d9a6dccc51d277d9df2f))
(br 168
(k 8 15 0x6557d2b585277755949b8db34e76a38cf4ed0bbad54ca8bf30ccd344b95693b40d954c899ced95b0961da8ad306cd2e4c1a946514a5c952a734cc1a1e32a66ca3ccbb2be9792f9dafab2c3eea43c7dafa21f83194a7b2b2aad0cb3a95a66882beb2b610a72957d5961ebfdd56a40c79dd58a40ca79f6665674ae3e5aeae3ed6ba48bf2bcf733cb5a8cb5d5e072f1f68791f32e175f266b59335ad4f538ad2a4724cd4f278f6b69a76513755cab5f99e60cbd9df575b4d36d89bb06bb95697a075dd0957b5ceeab31)
(br 170
(br 152 (br 98 (k 7 13 0x186848fa30a94b52e4a918630ed618687a06fa26ce34ad261e77d0953c942408d3655ba144996eb5afacc8a12a57d1376659f6b1534bd9e932125a92a50972b70fa61a97125d2165296e55d4bc696b55d17ccb4a71186595335f52625ea5b3cc32aed626687ced570f7c699b655296532c428d25ce049fd5d2f5bd84b594f19e5bad65eaf885a3e7ba9485a3e935ae7775) (br 58 (k 6 10 0x13bd0ad66dd7c67956518a329ca56695e38cf75f9a558d76ef276c192fcaaeea995f54db647d03526d65ad33e285face7ba94339265fb6cc6daecb0b) (k 8 16 0x42cef16e3bcdb2dd6a1a9ca47cf752e24334f7528545295a450ef33ea6979498b8859de911a4995adf497a2e1eea59d9cbad25e8ba7642d5bb585bd8589ca94914ab5cef5a29f2f54c40e9f17526fa0f797cdc15d97ad78d43e9f0b4cc40e174b0f7a5a67530bf3dccf43d3385abe344cf2adde69cef424bd174ec5ae77ad654312bacbd955dd5fa7a662572fa591f4cc7ba3f7569677a1e490347d5f11f4cf4269cef6a611727296a42b8ad4a9229f5345c89e85911b74914f85a2ea9d8487aae6794e71a641ef7b9da2eadaa6a7aaf8907b244a70e616b6ab71a0e21c56fb095b8d21239de8c4a94ad3346d19a7ba143c8d254f6654f4222f3f22f375b9096d894292a512844699536245fd256e54f6662553d09874a26420712336c2a51612eb94335673df2e718f7a7ac28508acaab70365))) (k 6 10 0x1534ed650c59ba574b2549da56db18a4cd1757cd9ad6b39b73bb2b1b9d276998cb4489a3a95351d7dc6ab422ec550e8ea9ae2314d35c67775))
(br 174 (br 152 (br 98 (k 7 11 0x2d42056b631de5f99e619970f21e3f9522a6ae51bcc918eae51963dd0b4cd7642d33799235ad2f32d3b878b7235ca21ea51428d06d84528fa294b75c8b71deb0a94f22948d408a554924ab9469990b4cc9ba671744de61b4a34ccc1d96c632ccad5d1f4ed6587913585ca55c6798665c3d63396ea71) (br 114 (k 8 19 0x9d28ca1212b72a67b85d9ee61d091f3dc9de849db63a94e9231ef3bbca941febe46a86750f76351f4ce7691a5fad13b47d914eb1a3ae544e86a28922509522b7796344a45d23d6b2260d9144cf7ce8c31e88a26899a3ea51442d13481244b91159a57c7b99f433ad94bc8a9b289d6657968447d3a3ae556538847ccf9da47651d46b750a56e5c51148dbcb2a0e44d96e711445bae4a9164a10cd1ca0491b28b72acdb30c61e54454eab445cf743d339d96eb5aa634e5f61) (br 90 (k 8 13 0xa52a4a11a4bc90620d3a81244d0848c3ecaa4b221d4a5bc92453d3f0851748eca4fd496449dbedfc5191729d0f60c91b2965e28ea59543bed8cd09764e90f2ec70dd4ea43efa1058dcad848f9de55d6d26c679866587887ace89d94cd11f38eca52afb756556d17ea948a647b8f6489523288593636c6d9edc36521670e344d93338dc3a13aafa244e12a49a16ebf3453a1023293f5270653923657442a4e1b2f1440df6ea42c68a74416372aad) (br 178 (k 8 21 0x48a94b92a433cc32fd3a408db32cc3508913cd721c687d5c61a44a1e0cd3528508fb52c3ca7a7f7f58eea710a52a5222e4c334c5f99e619d5e611f5f986a587a64618631f661af2391f783388392089236cbf12583708975c9424c87a2681c8e30b50c4d488913344d4090f47c5f9867b1c2bda864f07b85f1470a875713626616a73aab461aea30cbf4e9755c90f3cd32156db5688ba12538f34c90b50ce156afcb72e48bb0cd3528d45386999bb1798f33a85f986a5878cd124811c21ee1675569146a475529a91d59a408a51d43d5c952488db30ca520452ae4a9246fe60ec617e9d30cb7204a92961e28d633cc10357389230fba838a94912a4922445c8bf2dd174cda661bcc47d7e5b9870f4c861c2c631fc9b57cb72a55a65) (k 8 17 0x13366c752fba926f8d5fd6323f0f25ea9afb6113f79a1e99286cc8751544911a4c8947b9a24cb36f2c6ab442d1fa5ab647e7e57d5ba1a9256f52c089fcbcbdaae87ceca1a7f5fbc850ceb0f5ef6a43c7b91f3ad2d5b21eb1d3c8ba46b1d0f42684665a13ac3ca4a8fa22968b8eaa7a87a115743e7779e289fa86a4a76fb750709d6c2ce8754c879568bf34cbb1d7420bb2473a7921f6121e34d22994e94b093a5b52750a3798a35d90b5251f87a76eb95))))) (k 5 7 0x21f3b4bc62aea56f2abed84d6b2aba8ca7293aad)) (k 6 15 0x1e49124693a15b158491dd4668ab92269e450f5cd5fa7a669b8e324ca140d8fa18a1a9e8f8cf36ee703425133eea629fa117e619a6a5133549a6db29f6b9d91749d0f3de4731)))))))))
private theorem closedC1 : ClosedState 0 238 (0x200011004000000000000000000000000000, 0x14144101c4509400400000000000000000000000) :=
  (br 150 closedC1_1 closedC1_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x400000000001014000000000000000000000000000, 0x820924921d6509400400000000000000000000000) :=
(br 154 (br 134 (k 7 11 0x46d251329892bb4925a4ab260cc38cb8c7193aa2b1493a328d91bba8a4a625cc9f4aa2d6c4c93a4ac10c9ed243d632d67dcaeb3510b0ae29d4c854a8d1b2fc77a4edbb4852ed29d5157220e65a362ae943d3146da769333) (k 8 23 0x49d434e51b13a628a92e4b746ea21ad646ae65d44a895165cccc50d299b3338d6262d264a496430f28609f38d965da72cf9fa6e638becf5ae13e495b6a9986e387c6433e869fa7235d712c6b4d756b4e63695a4e50caead71b49e42256a9d5d812eea9a674987bdc2c49ea67491deb94e49eada5ca73698d8b94c521565694e49cbdd492933387bec81942a4973aa8bfb02b0ab20d781c66e2aacf4f79f82a62495381aa9aebfae6b6aeea1da5592eea9ce6669b867a32e33dd3387919232d743c65a06a4ce63610355ca9aaacf69564af96f7f43cc2b3b3993aa2958b8d44a8aa6a92e461314a7c640cf5dcb53366671adf81588c235d7f5c67accd264b07)) (br 132 (k 7 17 0x2ab5f9f9b6a95c4529039b9659cc6c5955599c3417f4e6cac6912f75453d2b4e3071d953d5456a569670a274aaa7a892065799761548e34cc60a0e5bbdc2b49d5acf693270c2c4d3352aea272a5b2cb545) (k 8 14 0xb34fc7b9ae9fc846789ed25792664a9c89cb3e5a98bbc929334f6429885babf254e4aecc4afa62b4a73652a62ed6e12b55cc7b5e15b59ccb5ef130a95254aba939b2a8a31ae32aaa2d6ca18db8dbdcaab2b3318528e9238aab3d9082a637795754998c0c9f832e7f33898c55566e9882ec42a50b2c519e62a144cdaea7a0c9129f63085576ca90dc63644d4922653a15459285cd453356d4f95c34165615a93f3bef25e5521aec72a52b5c8af32f124ad3fa492561492d5c634b77bab671867ad75513ae4ad667490b99972518b9d448a52d6938916a62da64211b4ae93259e85a8b7348525ca7432d167196e52b14b19c821692b498b334dc6bae31b266b4cae1b07)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x2001004000010000000000000000000000, 0x104101d651b400400000000000000000000000) :=
(br 138
(br 184
(k 7 16 0x5493ecb19655b14b32fca4a3228d1722d5d506eac48b728532cf3ec2e69697e5d2b49983a3660886aaec11dc932844fc93a4aae508a151c1c556ae5a489265432f7795927696b04ad21a90c1df64ed2d116509a64cc1ca31cab1c6d9e2365b982b365b0c256cb839867d895b2cc5305ee24286b2cf741d7e2ae50b0cbf305df1316625a9a8a177a430708f1fd4f4de2e59c6d2f619173bd0d5d9076297eeb)
(br 154
(k 8 17 0x2ecbf304d4a423aa1a4fb2cfb04c8bab52a5964bda632ca4ad24ca859e5f84ca1d1b4bd073e843b2cd360c9c4cd964c8439569d8969664fd845943532cb31458d96cf93a4455c3beaf172652d4ed6e679a61df5724cd34b65e19e9797e77cad4783a360ab779326924d3b6092b16eb348596c30a11260e8d8ef2fcd333d6e14249bbc83a5ed351828d1b50d85751a83ba5a50b3cef2fc24e49b960e8da76d34cae4264bb34cd29689127d0f2ed26eb)
(br 190 (k 6 12 0x13b5a459664939d6a9126b93522770d24d7224ccb8c851c84e5172899d661d5cab96e935cc89986cbb084996e46561659a71232d8359) (br 196 (k 7 14 0x195605453ad2716690a1a61b2c54cb45fd12aa8931044cadf52d0cec32e428da4655d1b41e4e18a6924dd624cb79dd2449d1396a7649ae44998241cc19d895c9d1920f1330d960d32b32d410f7a1ced232e4eb0fb608fb1dcc383c9e9219e69a265f986758eb49c1c9d986cb196c1141b0a268ccbe5a4b4c119696a461970755e4e49e8a41e7675d2424665b0d273ae9244e1adaaaa7926486aaaa1ae70359) (br 202 (k 7 16 0xc12933b27aa4cb49e86ab0932568ba770a95bb2c9d99696e843ae926592796d1ca4891395325255a60a4c34cbf838969268cc1eea49d1310da484f9cb334ad272653d5089949c1ec213e779cb075855a19e75d5c4c95aa12ea56cec56a2ebacb65e086a46c24c90d4dc9cad1f62cd3256c4c59b0d961caa4cb465b0c65c9d8359) (br 208 (k 7 14 0x4ec31ba96b73ad8aea516c3696649dae45ca5ac08c344c6192b5162e930691dcb28cb233b0fa4850d4d92261b2c45cc33aec28cb232d604868aa3e95ad6a84ba26461b2cb09d65d6b49da4ec12294316e7715a2e9829da4c54a1a90b2d812851b59) (br 214 (k 6 9 0x9d9d693d24c12a49913b56ae483a8665850c1d7523250b2d434c869943071434332d5a30d1349d8359) (br 220 (k 7 11 0x584ad304990ee4b585b0951249322855a6592760d645b93256a5e8d883a87592b4c19d861a26b31b4952a5961192258665ab4c149865ab47d0fa9950a34b0861c1d2f1863aadcbf18669a644ca7661b2eb20c365a5a9dd64b6c9d8245) (br 226 (k 7 15 0xcf069619072b4c1939d749172a4a4cb4a9267b2c5ccb424cabb029929249a34508d43ad9196ae6aba925d27eb9a5696927758385252d24d87072fd5a256a124e8624ca122e56aeb2d978936089b30d8312261b3d9759) (k 8 19 0xd2939d7494b4b49033b32c65a76a8891a4f755859d22e5f9ee939d7812c3a9a48c0e35455d6d226581cc974348ee1a4a14b6c21a52d34b61248c2e95194c861932a15690d658cb608cb2d4bf19e5d9825f93b435967d9de9b0ef33e864b65e3bc6d2050d283990d314ab499838ef60996c3196629a66196e5f9df130b345d0d6198a5fbacba2c2b728c992b4c132c5f8fb3233b5153632c9355d5f4ee26759745b590c332eb21a65f997594c8196c3b08bf265d7592e8c30cbac9d52760914526b240a8e33d6e33cf797a361a660a92c0d667625e5bd644ed86ad30526226b3254a96587d11672a6465932ad50a3432c0d2fe996c60ea1856abad2b233b4b65e20ea1d24b9ba9825d5073051bd1))))))))))
(br 140
(br 184
(br 86 (k 4 5 0x1592064fae44b6cea1b3495) (br 74 (k 4 12 0x2ec2eab0a3d072657e5b92662976eb18b13) (br 90 (k 6 13 0x32c2ed2b0322a8d23ad64aca067d2469a16e65d64691f49112295db53d2e8cb40c2d4cb0c5d861976ef38e7649a062650365b3440e9a46ca32dd6d2073d2e88f47cbf40d32eb) (br 98 (k 6 10 0xb741ccb0f75196e839962e4cd3ae5a3aebb611464b53b1a49327e0e5b8cd146c344d974d0eb30eb2a4866adc8f41ccb9a865b34b9a6a7a5d) (k 8 16 0x4b4cb40eb2c316e5d8faeb2ba9ea5a81996cd29a96a7a0d45da4ae446d9e81996718a79332f2c71b122b6a8ea7c1c779c6b708f8190f29cb759a1a51b2d8640c8391e5196f5926641e2f772b28ddb48ba673b276b9a928fa074f5c879206659743e8cbb091425a75868fa24d2db3a86990fa4b6cea19674d29a4c894434b33b8ef3dcd2b9a06658d4659559a20ec329296adc41ca36196ebb14f9d91b41e3e2e65a81afc4fb4dd7351968d81a8ca8f06aa306ab723e49c1ccbba890a3697997355b49acb55dc488f9de95a1a54cbc3ae6aa8a5b1b0ef3ac1c66a76759724509125d86699355ca26654c865a06a4cd49ad76c395169ac94d6681d517acd34cdba895a8ec35b440ccb9aa5ab684acd4c8752645575a2785)))))
(br 154
(k 8 18 0x304cf40c99b2ce30ef518a3a1e59a3eef2ecf733d6e1a74714d3ba5a10a3ebb83818a0e71c7c34ce318c0c7ba4c83a072d609331ee87c0d2106b53d0d4c8c54354e99a7cb365b34778a2a9f4d16491206991d4ab10755ddf3b1a660a06a1c5e8e33c1824766566cb0b3ac99a33d970387851bbcc134c77a370350d7620696b04cb4be56c318627d4713e5ddd56b0d296d841365a3bd356e2dccd97899cee3629ab0aeca6a92b0d1e0ea509923e5e43c9f5b93b8d869d1c51aee0eb920e2fd0724d825196e11f77b051b25b2f45c4bd3eb7b191b41f520a1d64ace54cd818a727d268fb049dc6c3bcbf9d926b74be1eeb)
(br 190 (k 6 12 0x20ec2b0d3312fba9835d5856d01a9d6eac292a528bb0d18b3d27e5265e1549d335799da562b25c89340d4ac333497bac86902a7ceeea08503c292b4ed8a2575712b5691f0332c95a7f214ee8b4d) (br 196 (k 8 15 0xfa5295a2dccb2b6422d49936865974c12950345145a4a5416e6595b4590852d15024add46294bad6156d03aa656a62a8aba95a5d75aca94b5d065cfd234ed2f50ec641d2f50ccba3a56584cb5dc3450d79436b275a465c99a16e1a499acadac310761a4465c4c3497e81bac40ccb90b356a21aa3a6f57186b6ac61a45b75d24654b59094f30e9216a212761b3b12356a370320659cb52b5290d40c81dfc812cc6096a9f2770f4acac99a5ce348399632e9232d1b40a458a40d175e43bccf619875a92bca92d8ba9f2116396a569191790e14246ad818cd65d74a3ac695c368b4d) (br 202 (k 7 13 0x30d1323e254a5968619737512a9986a7b2f2768f9963156d2c7752ea8e32d824c95b0727e9593b32cad3068ab6d84a2a3690a7a9593f54d1b4ac95c35ad14530c71ad56e8d947219d84aec687a36c314b4f2428da1f3b05ab0cc13152646cd2eba484ed4aa2ab4c181881966c3166cd44d96565790b34ac8a2cd2b90952a52c6a9a069595290d165b4d) (br 208 (k 7 13 0x469d74529452b3ab4c844ad4aa791a758a1a5a95d16437514bad6156d0ba4b6c2254b54cc353d0425696921f7925a81996a91970d33a81adaacc868a22ea9a572d25a95954cb40c45d534ae5a81a970a2f33b4b5032764ad2d90b5a4b732c29634ad52a5ba890ace65a0686d1c6598251a7c97c3c609972b628cd55c8696d90ced0332d6b4d) (br 214 (k 7 13 0x5d1972d5b55d4f46586599ab527689b1585a3865ad4a55d865a7b5923665cee1e27689b2e574d027efe87a66eb4ecc3acada4ec96b150d66b04aca7695a1e564914f56a4aa6432cebaca76d49722069dd354a4aa7aad) (br 220 (k 8 17 0x38a28e87b22959228db0b3a2928fa35821968d56d1415495a2adaaedd460aeac5182b50c32652bba98ac2975b08992b4c150ceb44eba0cd33cb99faa6a4a777596a7a7516e2c2a3d156d4b60e41d432e55aa515d64579ac8fab699a0cb792d5a5675910cb899d6a918d43d475866e32d4395d7495c34aea56c6c868a2f32d5cd0332ccd2c295a428d15465a0656692b5c295910d61a5b452b25bceccd2e6ea086dd5a56190d75a2759175ae88a90b34a4b3286ae430469266b275a265ce14ea40c7ba928ba076319a5ca27472d70f1832b628a4a7628f212a65b0728e87c6c4ed2d1e8eab712daeb324ee9290ab42ccef56cad4b4d) (br 166 (k 8 17 0x14950d5d5e461c3486bac3ba7696ae4a8af24b732cd27630ceb4ee923e95258ccd53eba3ac9340d2d337324ed2d2a6f213b50ec687c84a9d88499a487a42a1a5f492eeac8a9b1a8f2d15a8dc0ca3a2ec39873bd295767490a1b3b40f6aa519a5c92d1ec8f28c5b1dc838cf518850352e142c6bfa8e95a6f6d206658b790d64526b33b618cb899591f56d758779dc5b24cbf40c87a56cf52845d2b484ef5740d3b32d9ab51ee0ea348facd294b94f84b60e7ba2f6348903334b953d134ee8e4dd4f4ee1e30656c510d45d0332e6e4de7e40ccb9590d4ae765e4b1a8e959512ce14a99698d6146352b96a776116bceb4ab6b1a5aa2ea7f2457f1ac2f04c68cb40d3bb0ec64345) (k 8 16 0x1f4652a4954c98256d1460ad4c5061972b5914a908b2128f0d1966095475a568a187634ad474f58a183455b56a5d066996450a922a648f996c12b432d825695495a282ab0ceb2e4955b55d336ea1832b2c29151d8a8d107176b732eea4a96a27d2b51c954c89da4295dd495b0895a8e99c2827d96cd0cbba92a352b461b04eb44eba30458cbb86aba90a5775968a4ad4c5174ad9e9d44ed6e97a0e1478396f455b4bfa572db0883d156d434ba4b5916756d5755aa5))))))))))
(br 134
(br 172
(br 101 (k 7 14 0x264b509194d40a454e13291b5840ae6a3a45f62640349d3de9a108924ca456a29c814dc9c284b55d4922e8a73ecf2174b24d5555149a8ea452d532cd2eea3a6e939a62d4c57b93e8f96f130bf488a699d6a6684eafcb733cfe33e0641c8f33d46c3) (br 131 (k 8 21 0x1492573b1731f149254eec092d47c9a195515555b5a1969175ae3eabe449aaaa72d24d21b4314da5292b9550949234951731f4b49693430e925c9a6ea18aba92a7709a3bc7ca1d886199a7747cb1922c69ca959a4a1ce9249324e1f5727587dae59a2e5863352118695d14c52e295a8b3529e8bb973a4b46d334e531466cd4c6d57b212679156c199e692a439572349539de28d4b34a4bacb918ac3ba97475a76a48d33accd30d4249867987951146199e5d1f66299e8f2dc9d93527e92353493b53d273ad53611799d935a49265cd574ee8a30c354e8d33dcef2eccf72d344d97212295cd5453959a4b475c7c935f89328a32cb58699) (k 8 18 0x26eef4accf3dc678a73bd867197e47c792e46199e4919f4d5854633cbf31461a8cba33c2cb0c66986a3338b92eccd34cbf3dcbc0e5284b566936cf3bd132e477b0c679de71afe5e9925ab898a66b1aa29577293b55c93a4619f4956d4f97b943c952bb51ca2d549d89a3b8bb51eae8f8d71217450a2e2eb95712ed550d6d630cb94b53b24d1f17966973571579da3e35ba8f755d321772d24ca2a8290cec93986a3d243eca73c8eb549473493357b0850927214dd2f44d2347e8614793a5e898b9586433b26e9aa477313b3149b2e5ca5da8f5712f4ee7eb79d6aeaae8b9ee136b0b945fd1d5593d24628ba4ca4e9ab7)))
(br 154 (br 164 (k 7 13 0x174cb07d24586304b77591b28d7252aec1465db04d375a769f49c2e53e4ed777f0cf30e364f88bbacf749cc32ed823dd976314a4b52f619762c74d5f899c9d3b6581e5d69d9a43bdd67d2dac360d1c9d8eb22e97a743d2d69b55) (k 8 16 0x23e1977155541586c6bbb3466bac1d57512bb09159b2708d86b712d59b6d19666a8291082146758b6753159a16eeb334da294452074114aa2d44925c69a30c959f54549ccd60945256274c13ec9ccebac2c2752c283269612265a20d5527d42cd4c85b9748f30441847a0ee23a8cd32d3eaaa569928a4d963555d652d04d228a4d86a7592d668eb610eaa105d3e99a60a246688975dc4f3892068fa5a0fb6153d3626cd249e8a49d223ecb56a54a24d0347dd6544eb244a5cc9a93ae82a925aa29034b55146f1241d1b544b7666ea237895d4922e345a692b332750a33a93e95e24818d5320cd4b4ea5292d2ea8a1ae2496e6496a6682b9)) (br 184 (k 8 15 0xcd4b55153420a2628d1b75907668fa2a672a768fb2b45609034ecb751d13a68619d7451824e9f4919caa2a5acd4c88f16a72b0475534aa8eba2875d151ba6a64d228a891f4eb112cd3ce243965ace88fd14cd28a7d60a9a1ca5ab347d24433491134baca8cb46d14a2ada3ed3532264758fa6199ac128b4d2c896a4232e264b50f45244a29f44b68aaa8eaeb1172c262cb68a1d4cb0d6aaa8b34f3790798da5e4dca2c8c8dcbc6096ea3c5d2d618255452dd7e6297420c9f5a87d4a98ac15854d75d245b8a34c94925a5d6a355535853a9752068db0cd3728a2a925d1465bd358ab9) (br 190 (k 7 16 0x3699a72897a57557158539472b0a66972cf24e241cb3b48d52a4af36116a4a9ca66b040f741d2f245caa3afeaacec51d815aaea5d6aa0f2b741cc172c9c629225daaaeba4893d25993ad526c55dbc875395734d) (br 196 (k 8 15 0xa35ec8ba4693d14eb065d1e4ea1a6e4de2e1cb2751e5e28f2758ceb91d249da6e294b995a37510e5528e534a8e3e875395120f5532128a899d625ae52d429668953e8caa9ab51142ea9ac504189a5440c92a50ba4a98a7525e958cd2663f55448eb065a28ea4ad846799a2ea9a60a24d263caa9caa2a94314bacaa9a52c4ceb548e555462aaaeb1caaacee92514e53343aa8a6d20e478755b9743a99a368ba3528b4d0ea72a657341) (br 202 (k 7 14 0x332b9121619d646e769b8aa9ef334de2e4ed55978e5133aaadcaad1e4f4926439692aa932a2d845d52f45e937901d584d2669615554d13b3ae368fa5a991d648b3aa6966f208da573b24ec2a6a9599197133ad524b4a6b1eb09833b18d5296ea3a3f4f29a60933b0bae921caa2d357341) (k 8 19 0x1d584cd244b0945254b5608229222451a5ad15851d4955fcb6922a2d545859ae54c899304b37915518b133acba4689db32969276152aa472aab49132b9095e0591665415cac232d5251493a468dd4440ccb51e8a3a98abf9caaad86f22d76318675b334718675aec4bd7e4ed969128e7512349ec63ac91a3972c5276938a327ec6a392262a94978eb1256a2d7752d4eb55097b0e9e2dca34bd0751e762da5c936b0add0793982e5a4d340729748d2c2a5d4aa682908334e5609456152db0a9a0ba46a9b456653341486f22a2ccaf250d3573a1)))))))
(br 154
(br 144 (br 196 (k 6 11 0x41d1f614a7961a199683a3ec294347cb09cb0732cd253ccb47c72c1f5359075c6ca31c6b7a1996286b74bccb7d94f092a3b0d27674eb83832ec6bfae272db59d8fa24ceac2a9) (k 8 19 0x9ed84a346c49a3f070fb97a0e8ddd450ab619a93b56a132d2daaada1f65199683b0c778fa9da3fd9ce883b0cebd489da5f4f5554347c3973ac2c1d7230d2720ec2ae472db4658cb83ea6ea14f5556efb16f43286a32aec0aaa27d57348e55fd55968b93acc349c1c839f6cbb0d6449e9ad498127696d357250ccb41ca1a3683ae6c3c933a294cd5082e9cb070c3334baef3ec66946abae6818d6c22dd0746ca340c83896c1d3db09748f8bb751071754249a5b4d5ce6441ca32dcba30a49ba92da6a2441cfbb0897a0f27294eb67752a924e75972396dac2893cf48da5eef1275b99697bec2af559392675c1ec22e681996aad0c2856e334a965cf455557ac9d693c1e9b69)) (k 8 19 0xab946225233b19161d14aab3428d1230bac5d9cab1aaaa19177d907186cb306576126e264c19596b5763e7d8cd224f35128649d9d8f927959434ac83410b8b37612ece58396116f170ea7292a99aa875c5e6e0d3335969928c5fb0430e0e6995a3e22f5522f3717e30d972b148c120866987072c32f32c5299a5d256aad341756e691869950955182509074ad1fc8aaacd244eb2cd648b9f627ce54c97e45aea61cfba6872c1d434aec24acfba892ba093755c97c7d2b0eb4fb365da562c2b6b4ce372c1eb2b911b9d91f55464429aca6585067e26d761196fb45cb0d064ea91074dc27d9b4ace5839465bae6b24ccc332cc1a289592b60d0430d96fb45e4e22e93c1d3722f1f75d242464e24f17505332e85d20e65d656d618a09759a23e5d7595908b5064e2ca4430dcab90754f9ca396dacd3ad3399))
(br 158
(k 8 16 0x569335915a24d24cca920c34c982e52b555ac9d4bc8c24588a619322dd1f33dca3ad2a20e3965f592e379aaaea5d072c1cc532eb256583ad12f41cad30472976b2567725645dbce84d895a2652a25654966a9d65515e6aa254a940c7560aeb950b98189db4ccd30ccf728ac9232744d2a62d042e64e1548d195d627cb72e92730d9627675d2475aa46a2a4b9b8872aaab912a3ab0a7299a4fd1f41c8d5cdc4a28ca728ea6591a791cb49569456548395ab915a891a475a26a9b08ab942b728c498933ad430718acb05ae546916a72db53b618ad32d6d196692464e75d242dd07629432ecc334dcaaaae412327314eba4aa69b21)
(br 160
(br 150 (k 7 14 0x40ca4af34d1525d2b495a92349722eccf54e144ee5623ea1bad3b9092b47e2e50e0605524d2459408aca772120e8fa561d74934ab2812a54b7511f585074ae4e19f272b54a5e6262956dc2a543ddf667a5624eb924ecf3060e8fb94909ca3957254b12ac91739523b08bcac6892a4b9564acaf32154e262e27295252de47294ab95663e62cb347cb956657451722caf2a4952564a952582c5) (k 8 15 0x6352b10747ef295ab3750922e8d241ccb4bd138910732d124bc8fc1d72ad0a98f92730ceba499616f9d2a483d6441cb761a4f491ee5bb2cba0d38f88dd24d2abdd4cb24875c7c8fae42756d5ca4d591d693d24cb56d5412ba48b33b2a4eb18675d66ea524595655b5d18132d030c46556a66a8b9d20665e159944952aa8911245b996691f434a94b1877d8cbb2252b5a98a72db4aa9967da572714a5a98a72cec62bae9230aaaad35703d1549d394d249d245f692a2b6aceced734d))
(br 150
(br 184
(k 8 21 0x5354565422e892e5494852b838bcab2a4aed6e52636659455481530745e272a30cfbba974669d64593a489664849f2ccacb22bcd169a153a2a2559524b95d4baad29ab095a32d335e45e5599096681b0e8a29a54a9345c28818c2ca946a9d15d65e52b5659a450b9c49522045cacca940d21bc8abcad1f5e45488b61aca92651592e6c23ae921795bad6a386d5c913cc875c1d2facc5c44a05490cbaccac285611a4b9acaf321aa8cd2f2a4d570a750fb2860e8fa269d8bb2cd031078b94e599f689b4c51b8d9a608448d2ac932cd47d9e12f46e6f1744ccf61b9454ab216ea91648915244b04ad19699898c175a543acb332cbfa6b12a4aea28c8f2dd722c889d3552079acb124490728cb75c8eba49534d06865c4ccd3ad82c5)
(br 196 (k 8 14 0x95b95450a1addca54abad08e5574a952a476109196f612579d44c848ba0672865bed179390727d2375d244855d396f2958b5a5ee5aa8a522695b955dc8862c8483a5689b96c229c7da2f2719e95a6e45e0e4accb41c5245d0339472c33ae9212ab0aea32d4d116aa72c9c7d99713295520cf2fca14792424d8424ac27b0e58b91e7d9865d14928492284bab0adcb0b04d21d660a557508b4520e95a26e54c82ed4983aaa89a56e51ca629b57359) (br 202 (k 7 17 0x89de41868b9f654a9547939722cd0327dd74926e2b427d5b378b98265937ab8aaaa460b94555995269ae2999527623949556aea6095317838a914a4ae655d54c7bb96262ea60c5cb340e3e0b949ccd6989928d9e24d7e61c1cbab2e57590cf30e0e518a997996186cec1ccb5b52bba82e6aa95d64aae64892a445d032cce561aee75d269b21) (br 208 (k 7 13 0x2eb214ad53396aab686294aa954d0322695b955dc89555b452395b5315451caa9d556d5094514a89a8abdaa48ba543c932e522e9397e7b99e65d4d03b0d64bfaaaae88398660c9d1316ece932609ca3969a41c4cd34c1d6c5d5daca061867da77752b64379) (br 214 (k 7 14 0x93a26e5575512644eec2a905bd85cab91995cc8481a4e5c92327dd74909f33c99a6a6e89a3e2a454b3a5ca9469ac2e525445eaaceb6a33cd3729244852b45cc3249496d579a6dd45d4ea1288a328a95292a72974226d333dca4aa660e4cca730c819d465254bab159623e83a8e95b1475a269524e61b958359) (br 220 (k 7 16 0x19d5e45554a434d16118689de493e642dda6b9302e0b22bcb3493d269a36b943957254af2a4e15750b0d64892b23eae4245cab0de41f57254c84618fb23e4e75d269ac52540b7b0b9572bcaea1d6b9a492b172daaf2b095b2123f032548393260b96b275061c1ec25685c8f2548ee3486924c1c2a4b3418774f8ea5d9cab72925cab4a4c6e9aa5) (br 226 (k 7 16 0x2dcbf3de431349c992a43062e8184fc1dd6728fb45e4f4951495a3e58d2b1569249c455255258591524264a9b08b2c8a925d2da9bac2a4a2661915caba82749190862369023e88a17445cc84554956aa304394a983a92519965b89260d358a5252b20e97c8483937524a4c9f4ae50eba4972daac37516e65a0eb0982c53a89d2a489a6e8fadca30f2ce8d249d52536ea114a9394bb070f25cab54b59) (br 172 (k 8 16 0xeb16351f4a0aaa244d534509423f632b52b51e8a550ad5e499839494865e2cd4912d54978d31a69933e0e60b941e642408eb49e9254981644fabc89f51d2b5542a60e6596e5562875d25cd6d4b95e6ea41d37525474ad753292b083d8cbbb0a5721a29d914361524b0b3bb12269b8cf30cadceaaa995e430d6e608c31295a44cbcc9ccb8d2935d72d34759456199a334c37292b18675d546199ae515272d169a4529aa3a5652582117619d7496d440e92b9243792924ad86ea13f172049553441e2e4ad25532268f86983c852b32eaa0922ec1c61a64174995853b49e0ea4a6eb724e61b05ca7514d55d3744cbac7d6e4bd466945cb9472952395722109a349245492a5268a2a73a7297461a2f75242228ee29b4940b324a9caa78386197e792e55aa5) (k 6 13 0x911275151372a064caba396a3790a5316c249d13bcaa449d81083c9ec289de5cab90e53155589c84316428ba0672859a56fb45e4e50d9141d2327dd749)))))))))
(br 166 (br 164 (k 7 18 0xbf38d2b1cb0728cad27e95a6650d2b41c8799e83c8c95ad462b2eb216b0732f3e3ed1b32d2f4cd2bca8ad1f6a346ccbc58779f73f06983ccc65caf0250c672b4a34cd2b41eee17656cfd2b1dee5b6b0c839f665a5ea39073ee6695d3c17687add1b2b5de2dca332df695cec6999630c7732e0e2facb2b657270c5778bf24e0eeb) (br 92 (k 6 9 0x7dadc72b3b0746c2b666a28ef24c9f1de5e95dcc5196e56945b695bce92baad5c33b4344d6e51a365159d568ad4aedb3b) (k 8 17 0x1262eceb1cc97274d324ecf50add1b0a28ea728e51d73b5950872d66af0716acb2aab6996b0f04b995aaba06658678ea7298aa128b3b32d03b08a799681d876ab6869b5667a84cbaa9e472aea3a8cb24eaa11ac5274752d466a26e508b6297e939574ed1349dca30cebbaf643158675a8bcd11693b4a5098abaa8bb533a32cad50db42dcbb314cf50927284b365d56b22dac518648b9545197553c9644894a728912957527cbb4ace5b69575cc9332eaa4ace516e81996cd16f4f1cb3bce8e55cc1a5455bafb3b32d0316a629ca49d17509072dccb34db44ad43508d2819978501e922b5174ad1d4c5395862dccb3ed0766e7712133b6aab573039d16acb28703cca2475aaae0889b2d03b08a55558567512a9))) (br 170 (k 8 16 0x12f1a9abd85752b4335132ede489aa423e65d3d8b605132eda49fa864bc47e5eb732c65a3e50a92bcc1cba47d4324ca10eb8fcbccb5682e96e56dcccbb0d64b9996226b92a6ae0c3a49735956914838d22b4ee4994215a97a86c2a52da23ea48f25cab5755845ab2eb3ad0eb49cba5285c9d92e6b25dce8925655ba1172548cb5fd072925cb3abf8fb97ab45cdd4b98c365d86b37d0d25099625eb92a73a525454fd2b32c0cf2dcaa1ca84a983946154a93149565d86b395) (k 8 17 0x15361224ad286658cb89a0e41d1f568b728c46979beab456975722fa46ae42e4cb46873611a772ba8899225d0128aac345cba89095a8512c0e5469c485d5d553455a44ae9221f75bcb0ece9075252bb08cd56856cad1319e77c1d4b38d86174fa149674c31754249a3f071428fa76ad2dd164bca5c1e2e47d134ad750d3895a8b732c618f647d6e65dd42368a3aaea3c94952ab6ba5d4adb6d645caf216a679ef434ad130a124d4e8bc1eb2e5))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x400002001004000000000000000000000000000, 0x104101d651b400410400000000000000000000) :=
(br 103
(br 76
(br 101 (k 7 16 0x9f3945492b8a8d12748191554afcb31d41351554966b598a444548acc4539d5227d08ca5d0328cab29d3e2060acc5190fa454083ea8d6d4c61a72931434e55a96643c3c8ba5590e731fcaaa1e72a3295a8da2434d12cc9f50b0c5194e5589143c9f395525b9429b) (k 8 21 0xcd26c96b0c28d8655886b356a1a7655c90d466ae49c2567791ec31fd3a518bf559422ad8e5496a12e9d34d73318190d21a9b9f7592aab1ae472d15279685f96acd206639a6b98fcbc40e62a1a3e968b92d42e4b5989d46197248cb6aa1194551f48ced63b891f284b933498b0e1e30cb572c6c4565a8f89d5441e59b2d3dc5aa84669ee7747d274f89399a618c75ccb428d86559725aa847747e5604ed65991165ac32a44ed2796a3ebf2d6aa2d5cb0715525d721318f831eb2752565b556683365a5ca63552853625a98d548726efe29f55b884b6aacd338cd87896b35cab7))
(br 64 (k 8 15 0x40c8d9dc8dc7c3146a108c5674922eb2c4ea8c28c1a8423e8e29d2a4c5658a91e5421ec718918da3c6898e59942a309d254f2b4a3244adc2249f284b72ada2cb9d85b94665cee8a9b0891e6aa549074f921225ca87a562d49b2a49f43ce53991b224593e862a7a8aaa46296a24ad22e9646898e629e52327097ad4ee269a24bd4213a1e5426783829d2255b14e522421e95a5e321c89244ad4a126243a42b48358c8a7284b33c9121e4429d65865a06b52248d0f244a84508fa0d459284f229e3244a754613acb142a341c2d49d90a249e9074e89d4491a68c64e2c329a8396e16a491c45d9ca87c6cb7448f2cd) (br 46 (k 7 12 0x32d3e8fa4430d765b8c32dd4f49d122ca84c52d44896acd136509a65c52b838a18d8a15bae45c8a9664879ca95c6569d08509a297a3ea31225095262b2c72c1c5cadeb224444a84a911e8d96eb9336e28d) (br 40 (k 7 10 0x9d0a4d11596696a6892447a865c60e5bae41252223291669a209b072dd723516a439124d84aa063b89acd22632275035c9c40f7314883b9e4d1225361e4896684fa3cb75c8a90f244b345bae4923349b2245bae4e28d) (br 34 (k 6 9 0x55233311f4a68e28396eb933466d042dd7266dc46199a1768f41cb75c88396eb938847a365bae4cdb8a828d) (br 28 (k 8 15 0x818bf5caee4da9e47d55989d440d573aa9296c9c5a8492d48dba8a12248db08a13892f4b69aa31762cae2879ca1476126293d345d8b551924ea3383aae47926319388989d5715552747c6c9594d5cee272a9250866dd63e08cd66c2248e2c30ee8f8912265acd2b2bba9eb8a56b92aa72c9ceb072928c98a54891284d12d4a99385d946d129cbf314a12a5361461a9ca9d4648d0f2469241d4e52ce32710ea7298a48964890711e4895854946b44a12d586cb) (br 22 (k 6 11 0x2a4b9196628cb2dd07939362dd9a2dd7359098a45525cd048c9125c85099a790712d59a3e9644916eb9ac8795a45916b192e466972b7108591c4892e68275) (k 8 17 0x4644796eb90b75caa440d1fb18b23390672854a841e4a981cbd1f5182751531522508e259142490e52cd8a4e9e498a7aa6aa5962e45c9755862b2b3960e1a250a6ccd2e56f5912232d074f8491c57632d07959cb410c2509120f268942356191b2dd721dca16683c8c2c3344a1225450c2448f250b34a92e69b710b517598891249e6921a24a8863212797a3d072aa87add72134cb448658d54d2d4cd1965b8cb2dd3a4a99a790f2d10c35d94e5ba8430d3a6892a5a8c35099a59196345363458666a5641c87334b2710b54899a2c8cd3c9245d871aa95543cd15b92b1c48f2de0eb9ac89ea4447a0e5bae441cb75c96466aeab0a4e96a26820a361a44344c528586c489d2845513a68a469a790551f69a590f22cb34892b28fa9e1e4bf06a7b838559373b0359da3e365854d5bae6e275))))))))
(br 97
(br 76
(br 140 (k 7 20 0x2dd0746cb30a706b72a8e87adcb3ab99da690f5195734ceb60a8621e779475750f028da0e9320e8d9664bd4341c879ca51cea32ee57149d94a3a1ea28b3ab957b08ef34ce324d82a1a3627d4783cec55d4d18f2f28f0777a8a45cbf4ad0769891115b8a7dd72d09746d31979436753120468902b72d4a34ac47a7c3c8d6b387887946d112e9f5fa0ecb13d564cda6aae8b98e11e59c3d4765a3703) (br 150 (k 8 17 0x39477a8c6b5d48da86bf24eb1cbc0ea32d94e55c8b19d59a508bf4ac893353a8a8a2a1a9f2cf9b58c939d622d54e54aec213a8a99b6d674a12ce5f99b61c09475c56321b553945fcaea22db0d50ce54ae838926eaaa1a9592b51d71504b98390d4ad076593741e37a913eaa8e52aacab03515064eb6e642a28a93a9f83907296b8cbe1a075546fe86a7e6e21a339069d322389425c93a29cd3284b95ba9a659d6aa09d5951597c36c65451572877c1c83b2e5759) (br 134 (k 6 13 0x8dd1d632cb554ac13c6b3353eaa9065a8ea95a8441d4346f12d492b50eb33b1824b8976694649d454cd514dd3f2771b5f851a8a9f3053f46e0e51c9f5bb2c49d2b978a8c9d2365a3703) (br 152 (k 8 18 0x50d1529a3ae8627cd33ec9d97dcc7746ca38e334cef1458b8c787a2a9397aea1272fb590f24547a1a376527ea59468aa868dcec93b36b1a8e8ba562e6bfafcb7aeecba9ea3cad2329f2726ea7c5e5e04baef2b5fd7e638c1cad4e47a9e2c6bfc8ddf2fb59734ac9b28f3d6e487a56a392752eaa51d6f5cf732f095cbd3a274b5d0895cbea389a6813abf3362f558dc0c81a9e9f92e24ea728c5364f03aaa8e41a5613b274541fd4593a9d3e25e2ba8ea723c972844ad274557e0f25b1fd4e609429f14e508a74fa04b503f8d6479029d06913445ac9e43cb04cd0393ca34735394213a46a9d46d18789d48d151a30f1cc9746cb55b86b21cb72d566cb) (k 6 12 0x1073ecb3107acac67593d4acb33ed0746cef570fb41d276514341eb2595576765e50e965cd6d2e67aa107d24d4e5596e4f8ee6881ae1f5959b2c544c141e7abaa36a1b3b3b)))))
(br 64
(br 140 (k 7 15 0x5b946a48d281897a5c872dd072ccab6587521c3a9134d45d26b52363159651a4465a345187747996a6b445b94665a064898a32c81b5216a623e9d455394e20975f96e83b2d031aa7429e871ac7928e761d50725e2e8f31749887d5cc745ca6dad1b8183a8c69dc3d96c1) (br 60 (k 6 12 0x46cb332c628ea909493169aa1142a6b44cd11718d8a66a3428cb725e13e59c3d968d98a5bcc521a6a7424c5b8aa5ac1) (k 8 19 0x38a066591e1add44ed3a5089a30a1b4d262c10ea3498a2069d315515145b84ec9d5d58d5165cc428d074e98b214b69a4c4d11515a97421acb4e8d6ea12621d4297aae34adc5f93187b2c4ea8c3498aba91b07389034eccb4552d60d643889d146839c6b24c5154b599608e462a2a60866b14614552134862aa23ad67524913e958b5274c1988c19689d90a2b8908aa7ab5314692eb1232d1513a21e2a694f5820c193a068d8609472746e629d4b53da68725443919634b048d244d12852d16a4698250c548d996c524d2495aaa514cd86a2a16a558f4669d555a0862974cb454259ca5190d3352681996c1b8847996c2bec5da8f07908a140c2ea0e50d07a6aeb21456d213b71544a0ae30d45772314b53121858a5d242a8ad271d494d16d90e245d454c1cc85d2e23aa2a4be1ac12fc96a5e9ed369289)))
(br 52
(br 58 (k 8 17 0x13a2ed425f9075c83c882a12e46a18a5093a5c8e44b1f8d31e4bf2acbb24e63c1ca627707a1d84284b52e4530a862a3d262e46b4d1224d8fa244d14796a490ab278d65f8a12fcb55a4b94660e7111f1b0b922c6d4353a34c972ec9d5089d34489276b5314b913a5ca84e218a44cec934b44ea84509cab9a6853ae471334970c73c90e38a846a29ccd25cb524adc3590e3c99a4b90d1dccd3456e274b75f96a05f8d69d2853f31434e214e91314a11a84892ea72dcb524b2c62c8f50eb2a59439e9695d497ae44f8873461e5d9b595d654b12b58eb2b4cf6621ca732748b3594b52443d64a1cbe5a23c8321c8b12c9327a3be2aa125c8d3c99ac1) (k 7 12 0x9d29c68aac698bb629a2509074ea3c4860e729c51b04f8b268906b99d89d34692584715352631cbb27542b713a3f9ca6692ecb2769e842084ca13a5d92665d6541286a5a7b4913d4bc79d7b1644b33718a9710844b19d2b869cac1))
(br 46 (k 8 19 0x2e4c1244b50b55ca42b4912a105d946488faa13343e99accad2c1315125a8cd3ca320a340ec6a7cbd3b46c90a9f07142b730573710595a5424b53d16ac55c8841464dae479344cd284b5978e21465aafd0f8d92d45521524795a51983891284b5658cd608e4659820dac128e62208fa2dd073045b94660a84d1142609f57228497982b95a8a3172668f268c1ccb48d6414660a25726698a11e81ae4cd488b95ad045c8509a262b5266a2521664794642845920cd35b982b9b8860c64792e468d247249d0d464e50f24f9425cb15514f4608b25092315ac8cd2e6828d) (br 34 (k 8 16 0x608e2b50615c8529d093135035c9e45cad290a8416ccb60942890a346d071257238881942b96099a390a323cf2146659e5426296a4bd4d41c50a9ab75c83e964310e4a11032c87220ae44554279608a11f4b9388b924d641962ad644b6b22ad34d1334f28c98a16e83c843b9421ad35725a912564cd5a4b960dc48c9720b34e9a2669e431166629a24112422c55124b2a109255a9a5ba0eb919a689425c9c43ab422862aa893ac1ac815910a74f2308e268942097978d68f46d7361157a110332ca13a879109ca2af42c11c80642d4e9a2669e461284892324369a1aae486b06e28d) (br 28 (k 8 17 0x93284ab1430720e49065839c51b142a315628e0e23e1ecb0f24487910a2e55ae272b043c972464d12244e9a250912244554c4f28f20f43b0a360d346ce50d57240c934e91a508a13c913615185386a72a7519334d12d4a1164896585ccb42254641d9a689dd1b0ee469123c9a25aa3c5c8f26696a8dc0c668f26896acb2484492d38e332f1728cc1d1b0b5235078c912cb38805547c0eb3194b48191550ae4a1893285723be3210f28d43593ccc444b358275) (br 22 (k 7 15 0x18b1916e60ae40d4a15b9965198371041d1b4bd0310a8cc12dd7208632334a12e449304f24482e4cd226c2a6adc1aa9a75cbd1b41c3c912671422c912cb302668f2a4a2accad2c1b89d440c935c8b24490746ce21d4492252d6099741) (br 16 (br 58 (k 8 17 0x4c47197a365260e2756e524a15a582b913a629824c4c145572794845a8cb2dc7962868a44c1dac6495aae6691a62942285a222e38cbd0713a12add7250ccb14d50ccb2ccc52d60883996913443136246972da9c4593063225a535428bcbd071cacb18a4694265adc4554246b04f22e416d727920e65a4493590c52d5223098228438c1d1b082328fa1296a988c2a31a230adc30942c15c89118497a0e8d9825bae4d1249072dcaba5671344a6a1a8aa843be628cb04b21314ed648199649a44cd115aca84acb04ca91e60a0650ae4f3b908cd365e8d86896a50d360e1e4d1284ce43d965b891154c5624cd2062765ab9466c260dc413e4e96f2d0e2b8a4c9ea37033057240ccb124c1524b341) (k 6 15 0x50a7a62d34712cd6441c315b462cc53d54515ac99a19715609e4314f2389a260c642744d3151547a365c48720d6e27582b90a12c8c5062c0a74c13c868adcc15ce8541)) (br 184 (k 7 14 0x119079064251563291344b90cb0c8622dc772099a309a23e832d3a793348cb451a4644e99a5d4c5a49e4912c828cd1ac959a6b2ac09e5895a54205bcb4ea5b0eaa140d72351723c99aa4ab22243e859ac9d5996262a2e61ac1) (k 8 17 0x9d176c524428d2266d346a79065966353453a62883b2d22590914e99a628c5054b27112b24471629242623512455454b2a110720d0f4788720d6eb930440c4128572b4881996798c8a11e461609691125c99a98c64e2172b5334b4a44920cb40cf29d01bcf29f22d3a290f2c53445b99651a8440d3a6898a509642865e83859104a15bae432c53c0cb25c877a06689652d50887a5696a2aa1234f21963ea2a592840918b04278caab9a2669823e8cd4690748a5632c95cc47d334d119649b04c513a6898a8d13aa12c841194590d42846a2c89a7d344b55c9c423d4332cab4896a50d070f23badd724b4cb60926b27508d19649b44c12c91b23cb711b5196e773044dcea12b989d58251aae8dc0c1c4ea43a4d721722da06659a26690332d2d388b9314cd53ec2750cd3ab051341))))))))))
(br 79
(br 91 (k 8 12 0xb52648b304cb119a6aae839973b1c74f182509325ad146097e65c9c4652a23469608469d53d274f22351230434925891e48940898b4c8b26d0725a98bdcc71239886b4c6321fcc786b2d32cd126518992749319f24e0e8b1329728dde24ca7a8c975f88ba824cb1cc52fdc61464cb1df6b91278b8e341e7627551a689d1c48122495126c12d4ea14e45a4c41cdec3aba9986e45ced1a10743e3298a4e8a8b73b2aa83cb532eb) (k 7 16 0x38cbf34c49d7e508eb639a6991de638cd699314652d27a97c7dd6c10c781a763b834cc175919669732f8fa8c2469994727232cd6391f5f9de08f1de663190651dc4b9b26a99468fd1c96a4355758c571c1c8f83053a4a942275225901aa2a912ca347da66689a448a24349127d2a440a0699938c718254c9d3b4d8c11a59962449d3b4eaa24a8ea49cc748d1f9892b47e5a991073ab4241d3a62c659acb))
(br 76 (br 91 (k 8 16 0x69555593950f13f49dcaaa91987a9e22cc134a6c47ce543e4f451065aa3e65a1e2fc50b04cb55537311615c559aa9895068e15558537ac8959918475728e51de8343c275ca5f99663a1f1f0d3a389d729ee63d9c395533459663d0e3246c659ee77a0c8fa2f4709527596639de9da3f0f988f713baa9d4779ee65a0e1acd0ef38d3153e8e1de71d1efe4ed59b88c7346c6594752769d38cc71429dc540fe25699826698e328d33bcfb3a8c21d62b2d7287291a6891659b4c68b8d0629e989428abbe1eb9262969574b68e1d4435593acb52345519b893153d19b18934561eeb) (k 7 18 0x689a6638d46898e752d45a9822458ea29ca9b1ca152cb2ccd134c51b1c4798eb548c9c4f4e54ac65e5e9f8de3fbdc4ac7d070da20cee4350224e7f28da24aafc72a5d967d897a0e7514398a5b2b0cb47e629684a5aa45192329eb958e2328bafd0725dc612272a0e4bb2da6cd0d353a0e479667d8e3245de3bd7eb90cd23e81afca348846d275f98e6096aa59464ac35154c68e0b583a370d4c6aaeb)) (br 70 (k 7 14 0x7bb2ca31965998e344d32cd23271ca988ea419229b04a90f0728cc15d922a3bac34a62608cb28cc18cb3421ce334e0e10ebb20d1e60ae4b48cb38e3232c7520d996a443d823aa9b49464d489d3a9e662196524a9a3a1c54a3ee543e4e5648908f9e6b3312623b8a78f8a6a9cd16598e32def1966824ca169a0cfb3bcc70c7304d177c3d722e4a912637a7653aec45e7645ca749c3dd6b7) (br 73 (k 7 14 0x65946911c428cc15d922eb334698c7518b90b9274e2eb83996609d4609067293a182bb43dd61e44a96a896685a974711167d9a22754d1c4c120d0fac8c723ed3b1a62b91724a9a22ea9a1971931481224b9388f760b342d4ba274e2608c187baceab7) (br 91 (k 8 16 0x22aa1274c122b49142608751445d3ccc5691824ed3a5ac6489143452aaac8b23c8be548592aa792aa893a87516444da4a9a385093a79164a972a1e0a1274f2449d454b950f39c9c1e4d114d2ca043c924b5306b21e4d13144b52a7bb04b58c8fb1465393a77134cb46426c4d274e22494512232b52eb343b91e5593647c832248f26cf23bd0f1b4e51dd3a34cc1434ef31d42b907144855d2f4c58a66a0ebb43d020ef0f554d1ae6a1aee762e555066a053a60aee5aeb18253499ced76aa87a3044ba54a1419ca26cc12a48da5e60a9b471650f3964e18a54982bb1830f7589d2d49722495668b52fcc51e4952249d0f2629824e8714a91327136a68e25098a3c868a6c712852a4e98331156719f6285a622c8963ae42749720ce23c98a609725a912cd09d3c91212f3b4b4e260bacea69) (br 52 (k 6 10 0x274419ca274a948c9c729069b0bb18b4783a3620cbb60bac388baa69828db34629425c8b92485ca4707388bf3151e0e224c9c5098a4b93a5acc4cd658e52e4eb3358275) (br 46 (k 5 8 0x334c5244c12844d9d6891033ecd3478e35fae454859224a9938a9488c530489464a97599a81) (k 8 16 0x1425fae5691825cc64890e2688712c942334b53ad8224850c1cc15cd643acb25847140c7730572304eb44d042c9425c8b93351560dc4419ca0c12ca1c41a24a93964e065a0e354e964b5124a9488b8c1c5f9525a9a6a30b23aae2a38b6c1758839c465d34a33059a811724485916a758fa50b0449182b9ac86896438982b92268219ac1b88eb1d648aa4518c1668fa758cb488c1b4964305365c5d7190ea5d8c175a25022d0b272860aed7129254d1dd64d84646a9d2a4b512522668d132c38b34c52d41c53a59524a107738ae48911228d72491d666b04ea3907520d122c83898259ac9520e2a6ac220582bb11254d1d5575898942c1182b8c659a11e491c54d11247b04a15c914248b2448495c8892e4e211966a74b56086092a59224a90752563244952d4ae22a68eeb26c5496a911ee60b350251))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x2001004000000000000000000000000000, 0x4104101d651b400410410000000000000000000) :=
(br 160
(br 58
(br 70 (k 8 19 0x51982c715a60bbc8d95a60c5c62a2a29cbb28e1b0710a4f55aa69ca5254d39446d76a395b3d84868aecad51e623049d2e62a3461ab715a51917614e545582215154360e659492e54d27a52571a6c24e527aa69cb211825697265c5468c356e9f0d125549348b25c95d1c48516e52551244c5336ba2e4b2b8dd456a54818c1aed961224709a69ca4f42e4959eab462d34e5908779cac125460ae4912762a2749531579524b92261aab2b248a12669126890746d72378729c4d12e56ecf) (k 8 17 0x4553d434d1254624cb2fc9f98882c084fcc472ad22a2ab04306622b4e675936208722aadccf062cb515436b25666213a60d64fa314c12b5d6304d1274ad1174e9824ce9a305968daf2b4cc456c84a69a262c35860eb86a7b5913a609542acb4609a25692a524555a949aacc56e262c08869cacbac9a262b0d9e591155a9a22ab895698222ac127ccf3e827ef262cb496b3d690b730cb5388bb0d66a248192a72a2e6689714e45ab4910de2fa545696acd28cc1639ee10ac177826c8b23d5a5a982c70956691f21582ef13a5ab956e31cef0cd779cab749863cbc72aaacb19691d34668e64dadd3e28cc7103978e6216868d996b50c7c29435ab344c54957493cf6ea5aaca3bcc745e2ac124481a568ba75862ecb703f3890ab5224913359f09))
(br 103
(k 8 16 0x2ec6695268a8c90a3f0732c40d1f2165e394bb8d8892a59683c8c2ee363960e659bc11f84aa5213450d72adc2d5224548d6183450a24a9a9116a868ca8a98a262cb1a307acb0cb24d8a6a3ca332c8a8cb4fa561473b4b4cb5d9caa2a6c13d98d55224d8918aa5a4b47172a57275499a27a8aad48555c91a5a8bd34b71ca42c6c2fccb42a9a2eaa6cf5155aa448d1963952d45e9a8d8e55ba744e96acd8485a98ac326ccd16a4688a3299a4ec246199b0d4b44aa12229a24256a4944a045d9067291583a362a59641ccb3796e2d5151f52d1cb0d2865ba37310b32ee62939522628ab154d47a0e13d5150a46a9b3165a4421449838e221ab5314d16591ec30cb2dd1b549122d522468cb2153b090895bb350269)
(br 97
(br 52 (k 7 17 0xb5344429ca9d304346aaaea8b31434c5113150d1334b55a5093950a2d4e22484e8da1aa2a5aa7c832ece51accd60d9460892389962d084c54e560912668615a90d4c58a5d08d98297cc50d4f45ac86924ace52dac09cb21336d22448f176c184d34a48a2a9e9da932f2374b24695d6465c4e1a9e94d2ca8aa8ac146ccb9899a4f461434e551515908a2b06128d) (br 46 (k 6 12 0xef15214b51155698a590593062a728aa4292244d1b10b155a99b0922a2a8596295a8902b572acc868a728e5b2a7a17232d14c53961a514c598884b043932c89164913162a8d) (br 40 (k 7 15 0x392da8516b311950d4548d314c10b55691a890ad8a8aa4491a669a26092429aa2a1ab5314654b51544e246088d2ab314f46896b0d15a65c54c12cd641272f46cb7214cb5a872add174e9652d54545582112c533438b051b090c549a06b9) (k 8 19 0x4c52d56a14435ad30ad42d4c1b2c542b4168aa668fb4d2070d4f56a16b21a2838d357d628cab2a5a8aa248ab3210a5698b2109a4e89d59491aa85f96e9d5acc515a496432cc15a8aa0e59ea2aa2cbca2b0497daccb27b1bbe9175c49d58c911035255a5da7a4ead48b92222e9d2153d5a8ab555149eb969a146819262cd0a65ad49d13e5db06cb090b5d54b2c55212cb0d2c9494bc38d96135918224442a9ac505252315aca62ad1c4d12c93d3154518a236859e93d2aa8b2112b4298b0d15a5b983155c9450e286b1432d8315448639de89ab477a4ea317240912b728ac146e128d))))
(br 79
(br 91 (k 8 14 0x424cd2e421281758894d88966862a4d734d19a5c8a4c250d484cb4b69a5d24e4d9d6669093449b2e4cd212eb468eb0eeb93348a1650949c9b3accd0eeb92890949c5696a9b3accd2e4bb3b11a4ea124d8c175846a25596683368a8a98a931dd731724e4b60e65ac24845cc3493a27314b69a27489314ab9d68999a5fb04429824517462d35071d67289d8494d9892f3dc958aa4266a362e344c51824ac249b3acb9334a269) (k 7 13 0x131425151825699683d6447d964560e271964c5214351597a0f4718265a0f230eb47c8540ccd6086099b2f225465248956884a1d13244cd26c4893666a6284b1cbf6589ec242d53ab2a7a62d2489a6896c4c969ee5fc9ceb0ee42c550d83a044bc4d9d6177122d4e5bf92d456ea66a058222ec1b08434cd60a069a0d11c99a2e902c721b1f2fd964354748c75a4e2a4d15265a6589d2d64286a060e69))
(br 85
(br 52 (k 7 18 0x304d132ccd0e33ad8268996668eb334d133d1c19e8e5912a838c18aa42bb21a65a0f2b2445262aa2a1a66a12e51826589b629a24a9135a9162fdd6668eb20e8b1d66090a30485978e3a191e65a368399cb290a3d087182eb52509339668e4bcc148d494b5211833146c5ac24cd5d89b3352f50c89a764da1b079588516aa292a3089a4eb2c8f48927334a9425ca81) (br 46 (k 7 12 0xb508f3ad769593613515489caa90d12690d629645a9ca46d578a8e5336ca16ac0952a690b3d336a20b74a88a72ab4cd30c246292a2ed2b2a8bb314fa4da242e5595b68a728a6adb45524e584833b15b559484a567a3149551662304cb2144293633b14953961a182bb394ad2462a8d) (br 40 (k 7 13 0xc11c4ad09126d52435315247d244b24491512285396137d089424e2429823ad2d5699a452127290a19a85248bb20c59388e533582073313353d4b55a44d94245522c8e5848bb20cad44d343e9a2182873ac91548952492726e92448c54f5155c85d9cab746c5db06128d) (k 8 16 0xb521a8a96a72b042a48962a128a92a710ef4f61290a2a72ab43ac9ea1a8aa44e5549154c50d2442d5794eeaa62a7a86d24b2455122b481b0472b2c42b0a5aaba8a9cb1b84df4488b551cbb39431d0a91548aacc50da48c112285396124485b692bc873314f52d224cd56d9420c5aaec1bd0a5aa44e5548852d4c52c84ead5450ef56a14e5848ad26cc544d34524b96290a4a9ca2a438982c515444d1756d1fabadb45534e58482a52b095944ae12c59e856b2aa2a1454a8a9517240b16622149128a55254e58684895a931ca48a142258a639dc54912cb8aa34418b2584c1535764248525656569ca105692a496d6545454c4982569592c921456d220d1554c4c54cc4548e560a9aa49127d0874a93a32d6a608fb09071534c15d90651531594b556bac4296a72b350245))))
(br 52 (k 7 18 0x12b090c5345829b3348489b274a99d85dc48d1486ea249821525d124c104860d9772455094b44559706486e23169a3accd4262ebb19a2761254b945494e60909ba9072ece5c4860aeacd3ad1b41e2e12a4ec253113b13334eb1f8bad9772183093accdb8d1c65936628a924d8266895515090ef60c55215d860aec832122c977712eab0c5e8e335ca8d) (br 46 (k 6 12 0x12156a3626a91834912a5495a8915a46816d8e814a93d2fc555a98a2ed8309063916ad31502688d144a6c2a4b55daaa31cbf56bac9695a84ab2cd14556a1ab9) (br 40 (k 7 16 0x11326ccd04ec24a938b123348a6087112484a1ac1468b53169abb1092a4c1584215ddc409d84952711154d5dd5416509306fa21eca10a873051a10309b888d5659b47115208aa9688752662214c72ecbf7593666ab42061266b9456a1ab9) (br 34 (k 6 12 0x565454552d21a124c1234ad4491554c4c21d4956cc47295a2ecb5274c18b8bf32cb5274c53050f09176aa898aca5aa055aeb056906b8e153140982cd1214255ab9) (br 28 (k 7 11 0x2ec5920ce51caad1d64d8e58499a4c472c24cd1fd9430576728b2a1c9b56e0c30612a299b710a989a124d9d6424ad3959b1713142576aa95a425ca3959b4d1524d946424554557610a875c4cd2e45920e8e3350d728eb26d134255a8d) (k 8 19 0x304ad09db2c25491065d9caa907162475b04ad6a576304adbf915596c6424adaa8c119b6306b552b5062a5cb3b0c15d95a72860aecbad1ce52b50fb90e2556ca608eb424cd26d5a13b38b12569dccb4b576424a972e0c59612448eb54dc47593666860d96120e3653045920cad4490944ceb54c5c6698a2744d194c55d85aa8a63c257921296a62a2aa4891955a1279e8b30972d34629463b90a499961268f90ec12122c9c54d5d8b915545484950c75cc5447d8f095691f214cb1d666c5c7597266dc68e0e22ca9240c2521435ca8d1d610e8bd648d11aeb2c85691a81176c1848a4a2e3051b092f246a2f1311aeb5497221)))))))))))
(br 103 (k 8 18 0x1595e42924ba36874bdca3ea572729234912c30f64ac8f42a365bae48189d2e4a9705a10b94e9236d0acb0c9b4e9a254973853350a524ac9e4890b7acb348dae58a52431692c30818391327335caa2c84b88a92e4cd4298b3d1592dc815e692818855e4a96594921e5996e7921f792e58a1465bad7495e6caa2cc4276b25b88f1ecb75c99a1969f4ad0f628c5cab0ab290f4ae8b190a3b28aa2cd0a5ba8a23693d25cb09) (br 97 (br 132 (k 6 11 0x1791de87cf55118225a4634ab224749b89d46085920ca4c3d0a489234fd33b88c146c60add6b48c575828d9a5713ad94e09825c881aca44d856db8d144ed035255a4e99ae5) (br 152 (k 7 15 0x3453a66e85511d49daa22423ac3d9632cc181d64878693051981b0399276c09977907910268a14694e88156982306f349276c08515e692b9276bc97228e92650cbac85b9e4a10bb4ac913ca0692564d22e645a7681c3d178c972c52a22043a9425928e46e5e69a4949466f25cd9432e323497345) (k 8 19 0xa114349304978a1acb32a49a4a4af28916ed29822452b428aab91591a53a5699a2744d5c8acada1688534922b4a74ad2e65c53ab9ba8b92a85c8f29d5a461d091232ad2e74508e3855b445d23492daa49e48920e8dae58a1343a98a86adab0d64491e48911234d25cb21182bc824b1551ac8b75c82578562a1a590b762ae469724251848990d143c902274a1348695c5726291219a5cb16d33d045ac8aa22c659c59a1a5a26092b435495c89f19d0f20c552b4c1244164c2a8af2cd13ab91435e4cd304d1ac8d23e9224347d5c9d6ea2f2a8ab2564693add72a244b92a29ddb6ca32c114552253f90ab4aea42cd2e68a2dd1b41ca321ecb40d8b19))) (br 79 (k 7 18 0x10a6291e609a5450d27599b9912579242a9224b924e5cd253d15a6099668c642e5233aaca62a8b312b242a8a72c2489a0e7d8a966462b3b5998a929e89b2a4eb18a2a8c5a2ae61a2af75514c522675973651c6459a33b524cb8c919524669a6b888c9a5713ad949d942b290b4539612b7) (k 8 19 0x4644c50d5c6f2426a219b1918250c24c2485134515a908b92a50d4f5194850942dd4568912b50b650d131ccd304cb1826399a931df23ba898a3347232bca1323b29d465ada86912bc972a4a7a2e66231e32c50c731469124895e4a926e4e1a449224a95e6260d268ac35966a12e50428d25497265b02cc8b9a4cc6ea565990b332d36719df4921e71906b916d1e6b244a1e20d720f2509129b2e693216281ee97c3cad4dd24b9b2830913215a68a1722e692b48b95258b215967a31ca71218baba53a4c8bd5c6298e71cec9dd24cb0ad2eeeab2b46322b50f372ac8d2b89d4b8a1e3446093a669a5713ad9456942114a1609236990b458491320cb90ea60bac314c12a5d61d536bb868cd0a92769266c245e4a993c35cab7)))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,true),(154,false)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,false),(154,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,false),(154,false),(76,false)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H3.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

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
private theorem closedC1 : ClosedState 0 238 (0x10001205000000000000000000000000000, 0x20084201c4008000000000000000000000000000) :=
(br 91
(br 119 (k 8 16 0x43c4d61e9c93ea72cc4ca2ead13951d43878b39f9194b529859398d95997afc8f11591a0e38cb327a8ca7e96a6a9ca2c4d539459144490b2ad1653a788da8e9ea7e91a0e8ba082ca732327c5ec3d072ad4e16687a734f4650d8bae4496a6ada86102b516b795754127a4ca821de7ea3d3c4b53f53887a3d0c9fa7319434c09322a95d5295b25918a32cf5366d8f60c86a8637932a08a3a7c8e362c4992147324ca31472ad46428f2a56a5592e65e2423c96297d3d0d4662ed7052ad45296a94c965e54d4324e1e484b18ba16bb) (br 134 (k 6 15 0x1394b5574d492a968ca9a51c752ece335e6a8da731729e909472ed195752d4e62f3309fd4519485252ca92cb5af2350d0b1ae51e1692afc4e632aa9434ce42177655565a27d8d35d552ee4b07) (br 139 (k 8 16 0x4bd3329a94af64a521afb135b133addcc96a7294db453666a08a54565a97d845a852e5aa6914812b6719af35529354e77a4b46bcd59a4d4cd4bd4b5c9354a54dca94b53553216da4d4ed48f03192829ca7e97a961d2b39666bcd52d26b391af2f48e334f11ebc98b74a4227c8fb38e918652c7979a3e9e2a6a6a82c09ac97d9c30e7e94a5ea0a3e0e2824fcfd5b4bd4f25e9fa1e90a9f5319ab3c8dae119669d290a74ed214810d727e6a69a94992b5664bdc725) (k 8 21 0x83aba96a4aa510f92a74b1133266a7839da534f39284f50496d6ca713348cd647ace6ba5e9097f2514eab9a7551e699a1691d3c2fe4ae90f32bb2992aaa2056b3d0455296a334a54294d92c667e9f13329d413a60e87a16919230aee15955b575286a7cb54a2eb7142861a94439369d14ab1aa9334a62b0708d5c95aba8b92c62a274ad2c507aacf487a8699c96428b14329e8ca7e1e97a168dcd44f65e1152d5354be8618c97d0d7f3d878ac97252cbca1a7f2914352aaa8acb435915a18a54f5d2aac860ebd1ae7182f5294288a0d29d334b92f66a8acf42429ab35954e95a27e8150d214d54a4d5732506356c879faca94a36a1a72334a5162b99ac661e9984d4ed8cc3ce351e16b3))))
(br 97
(br 139 (k 7 16 0x95a94655d5654550d2c6a38596c687a52a3becb0acce3928cd4852f12e3f8ee5793e97bece9a78748ce66a7d2f43c79a3658a5eaf29e562669fa3d9346e1b350a5968a58e9b2d3ca7d5cabd9d2b38c2ed2b3ce9f5b5366a9c95729f835fcab976bfd6d079fa664ace397c644ad3e57a7e9792f4950d7da0ed3) (k 8 19 0x4e54708ce0ece53aaea3cac92a570321a8cc2c2d64a1c73d22b7359c8ad848ad3c2cc8b348b329a07250e32b9a8b3cd458d5352d9d40e6b254acc649465ace59e9f3538c54d4f9abec4bcacfe1294567aaacd454e6b2bb688197aa8cf45eb8d2b4685294f211325292e26a8d4fd2b53af48aa4a54d8f8da56b3a1a1608759cd4630a7a6a522b90e31cfc27e6a2c6528112e8b1539ea729ac0c94cae330f13e8197a12995a169f1a68592b43e86bd217035f86b38ccb0fabd23d5f2f0715f8ee57822d2d52a2aaad0c71116d342c6d1de42454b9194a50b98a8ca52b4c551c4a722a8d17f0b5e9652d525868992da8aa34909299fa1b0b4f8a52d50d8c899a5eb2a3499c660707))
(br 121
(br 107 (k 7 13 0x14326d66a51419595a9ea4c992ac8d14ab10752aca59aa8613e36ba46b1e4cd2c51a4f4b145e32b9232a194a4d49b1c59ab50959596281a4253a6a264b148535578992c51940d660e24da656acb049a2d72ab902d3) (k 8 16 0xbb538ee40c84b3242a0a869a88d4d54e2bd2ebd038a8290966bd579a6668b126596166af4bcaca089ed4466ce46999666cce6a5987729d574553317ad395856d052b495294cd352beb1aab3d90a7c9c8b52ec27e7ab93366a33492aeabb908a1c95238192329f35247433a57b0f11f15cab34ece1063596669c7eae43d0ea392927a9a9a6a1c7d2346d2b57cfc13ea0af43ba9ecd2ee6a2e4bb3351a29c8d13e588e2cd9585990e58a3ebb8c91f4acaf2f48769c5cb684ad4f4b62a506aa52af6865aaa28c90b57c99af450d413ea6653a4b2140c47ebe92a33175d84d91b2b24b032bf21465964288b0fe454652644cd54a557af48732da707))
(br 118
(k 8 16 0x8b95647a551528c19d3e41e064655f8ba4251a9495a2e41ca745e06ad0d728ca72bcab4f9192362e2acb1869172ae06b9172b325e539ae8b92f5cad448e3e86a568392315f2f2ad3626cab3892f41e864bea241d0f85af427c4aa4286c8d33286fb46c90cbdae50d1921b234be3e2a6a3a5f2b43497a665aa4b0383b2c8fa42868295778fa7c8742d662cd5e8ba5e0834f90b4bc7c8721b175eb4c86a7ea8a0e6989fa9e8ccad0343d1f21e9b34c95a4a8793f4f5254cda7474f8aaa4a7d17b4f243952a269a8690d64b99791f4650d8591942d5340d56bf)
(br 146
(k 0 0 0x0)
(br 94 (br 139 (k 7 13 0x9508da5f2b434fe2ee0e1fd0738d7c5d90e4b95e3f8b34add24c8af2e4b343ce3350a556c52977475365a8f94b9496721ce952e6a604bba08baa54854d4b59c896a6abb97bbc8aa6a52d2f95ac225ea52151583a1ad3) (br 131 (k 7 13 0x4b45d434b54e49fc7c5aca495a2a4e53f948ef96a669303e96abb2b4b929ebe5f93f4552d4ad334d8a0a8f2b14129c99a3cb5de9f18752dde4693653cfb2d453cfa5abbd76bd897a190354d3350d7e16b43578baa94c89329cd55a72f29e5aa6650d5316b335f85065abf2d54f16a5fcbd1f4a54622c99505336994153c9922c9b27dc70b) (br 119 (k 8 15 0x15e5994f1f4b5032529c8b53ed411d3479588729c778da06930a755cab8ae53ddc536aa749f74795947818b192c4ad46d398d9b1ec3de3c3dddc7195b6b8fa7cb394e29cb50b59e9c75f8fa06ab2561ee86868a093e3d99c3ea1c3d90e1ee8e770f6a75787dd9cb521aa79dca755941265a72325a9192da08b3252bf4c96b0b0fa37932a78a79bc5752da7a867d122990fab55f81dc97a7a3e6f10a4bbecb5558a195545656719f43392e9b1f68aab5762647d3eda72f) (k 8 18 0x13d4ad030915f9462c5665d88d4b94e4d453aae14bbf507675f0b1e4e8ed398c389a63f9ecbfaae3de6c2966312d4612efe29cf78f2b655c7b21cfb11ce329ebf77057388e33f91b6b4f8711dcb91165aa7c37a66bf29c5066a4692e6994f8312a71aae4392e5995a5f94f5f5595d4fc579a655d9d571a67708daea868728715434a1a9e462ac99244ad26a94a7c9785c7c38c9a9a6fb50cce06734d3e55d9e3e1264daae3dabeee47cde1c71f50cfba39352349b42cee0d350d336751cfe07daea6b1f26d0e0d63b9367d926af4b834d0baea6b1f2b343129a793da096b2b5fcbc24c8348d47578fb26c7b246af4f81dc677da9e455354cabdc60feabaa69f42d6651d2f42d7e2d4a9ad69f25693115a1c8d4f0f)))) (br 88 (br 95 (k 7 15 0x4fccb41c8f9de99a7e81a0f5f23f6b23e8da0e699de38ce954c778c6a8c3cd74fd1f41d3325699b4d3f4710f51c999a9414fcad90a5296a66434ef83c2c968872652238d3340f2a5c933d490b16a9f4a499a7903486b32f029e6a551fd198fa5e4bdde2664cd1c8785a06ab) (br 101 (k 6 17 0x10740c43e6a69886a431f53d4b3ed3340d3f43d07afa7c87a3651e0e93103439074f95f532324a90db296a8a93d50e1e435158fc8c69a329a853d2ad741e5690a072f) (k 8 21 0x4fa2e86916af11757a9c1b66a234698a857d1c6715f173aaac7d95e2b43d95a4795c3ea82671f69777825d1e56bec439f61e25a9eacaaaa2b4113e86bee0e41e6657c434f6ef12b194d43a93571a1e8f2b62ebb14749a5e40d0d918ad255562b41d23c4943e2e15dafa9a164ea22b0aef13f352ac1d4ab77c8477c5c1ec5d2b53e6d1de9aaab0d0ea8bc0d72d721e6ba2e3bd0f23ca35cacc3bd173387e298ba27cf65187522e7d6055947ad4991ae479c65594145c990ea3c93a4ccd42766a55114a7594a51323ead53e2d44ccd4da26c8f38c2d51e4daad020a72b5571741d1627c8b90e4995632a3ca359b340faa6a4d2329c4b94f1714eab7789745d3f41c55a9d1647c569331721cab42d66d3))) (k 5 9 0x2644fd33a390ebf4bc9710e14f2fe8e4ba2d7227d6a2d576ef))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x10001005800000000000000000000000000, 0x20084201c4208000000000000000000000000000) :=
(br 167
(br 129 (k 8 14 0xad3148ba949aa345fa644cd3f4f8af93351234afe25193be4615abb0f27b3ed1b8bac42158a5b5355896a24292a94b92d4a226ab12d50e4d5193162e5448d22e52cd532c3135528aa4c8e2469965443911c5550c8d4656250c4ca32cb46d6a14a5a9633726b875cd864648d1c5722e4cb29ca3234518dec362bcc95a2e50d5f1662da9b2b48492a0f1746ca8c8cfe264596869aad4b9388a322491334b5236a58c92b4fd1b48ddecf) (br 121 (k 7 19 0x95a7c958c52dcc345cb322e59abc59a54b73f095967519fe4c4ad939fe1c4aaa21571f3ed174ae7f7b1f6a19154e65613dbd8b32aed665c7d074dcfb18aa8cae7e8b1cc678a9c7d3f3ed4348cad9f63dc5cb35793539d8c4acf92cd5e39d5c19a8b2c495958959a84a9e48b7c8cf331334b53e7da6e13e4accc4dd3f5795966a30e9334b1958b33167e4a8c54dcb73a62f1b) (br 119 (k 7 17 0x28c51aac5593e4bacc28c8355a2ebb2d414658ecc7b166a194e7d9479b146ab1476b8da5e13759a871b5be2e9583726ca361c671fc8d9f655cfe46cf31425e588f6ab5d99e639664fd0f91be459c518f33d21ab12ee91a2f214be36b7) (k 8 18 0xab45cfcbb1432ccc331ec6b7cac908a1a32bb5ae7f23090aac9f2958e4bc9f5792f65899aaca562838a5489244ad295764351711e51aeccb2e56211a97d4446d7c6394657d0c4fa2e7f1765896a9b7687c9173e686afa6a712467f0f657956529769b67849544f916258d472b14663c8d174bd86fb143316425448d3161a4588ad0c86a86b714a4ab162f1b22a91c7c8d88b966b19184dc8dda1625c94e52a472114b17136529321c66653accf931d8626c995c465d748d996afa47214d49bbe5175bc3c43c6d31d3f3e5171f26393e484f94354745ccd6b1f29fd6c5ed5b99d4d860778698e8baec63a8e4643d3354cc74fd9613e67a6c67a467f26697a343e51761b15f707))))
(br 187
(br 141 (k 7 17 0x951f48f28c53a325793651b34910b340d4eb907dbbc51c0d0f67aa697929918ad2548f8bac491a52a6a2e8d19a8b8778e2b328ccd29caf2d59e69a644b62e26cbb12f2c447778b6a367a46a512186858cfd7f33e061d290963434352b4be2e2cd1787b0c435f68bbb48c9663152a34e42466068bbcc2cc9b1bc21d3fa0a2c99146b577937465e6b7) (br 153 (k 8 17 0x1f2cf17ec32a69a9f2b724a61a332f052a2c9b908f92557622cb12ee1a63861b15439592f27d5343d2b31d9630cb12dda7070f94850d97afe4f52587c8c5d9a648e1f1f0c73154a4c92f54c9f48d6213ec72e4b57685d96263176711324294e9b67bec4fad6a3a461163ca7ea8d349aa65864d5511971967c0c33d1f27a5899a9f9592a22cc326c4dab6b734e422872d1d48512b96a945bc9495315f227ccf24a95abb3f81bcc13ec32068cb3ced3cd1634cc33ce562b57717) (br 145 (k 7 19 0x99494d331cb32b4c52ec819de698a19df25154952d515c185aa4b8327cea1dea1c94b529cfb27ea1a5a75af8cb50cef34d3234cef9493f50e2eb11f20f633946b1ae9173be5aa527e94a2e838de3fa5e87b0c95a1a26df68f9a68b95187bb4ab8cb0aeaf9f9a649606f321e24af927e0e869deb7) (br 129 (k 7 16 0x27ea1c653555413e5fb0cf3a885fb0cf9232cf57c62aa6b5bce7e77aae838cf87a2e4fd5754687250b13ce6eab8cf45cf35e686a3c842876f6796f59d3765d0f4fd865bde61df4155d4d4e543c68f3c196f4855d3ccef116bab3c8ccfe8f2b) (k 8 15 0x22eb13b44db3c2c4f91ed9e8bacca322e8fa0e5bb4c1a70795a7e26d35464c587b0c34d1530d0f47e56cb0589f2d38b96e34e0e31c9cc5d8665d0c2d5de8692aa38d38b85a932812a30d31d862d45ab0d3e4bca31464093e4aac54a34c8bb1c97a2f3f2576927e8ba5763575571268b93e61c8497c3c5665f517c94314a56932d322e8d10d97a6dda1964ccd4254af5a9224c9724f9c4619769b176ef67bec34e3ea1953b18c389711d5e69caeae25cb350ce19a7535cd6b01fa198a4f597456be699bb30f8f486df2b9f93f34c90abe57d2934e7f2b9b93f05ca4ccf9fa8eabcadf650c7daaf2b1f2d38394334d154fe2ef3)))))
(br 177
(br 129 (k 7 15 0x3a4991ed2126e9f46c90a3747147afa7e77a1f2319a5a9764f96669c5c9b9375bd2b45d3e45d1e306439333745e1e1d2b3a7b254e5234ad192328ba73353167ec325648d17af94745d3e50d359f92345e1ef90975ec7b32c9baf8adcdd4745d1b478c5996adcdd0745d3e196b5ab6a9c953948e7ef324a95a3655d3f51cb7c6c92a864cc5e6a2649f544e2504995949f2c5decf) (br 119 (k 7 12 0x8528d5652b14ad2cc2ad3f51df6bb246a1a2e2ad1b2cc46cfaa33ec8f5c8ab45c95a2e935d96ab10e95d94661d5747d8326f6b45c519372f8d8bb1cc837d85b19c518ceb12e53f91b3c294b951a7e878c3a9c51ad48b26e97d05178d9175da86b7) (br 121 (k 8 15 0x46c5ac7d371338f9f69b91f48d3308fb2d627490ed32be83a5e7e9f13fa0aa63d91b618cb26c52b4d354f91b2e4cd0baad2c4da16e8b13ed34d4ee26e8db0ccf2ac28d595ba86b533434ef2d4ac50214b354ac843164a4d52d0c59f8de67abea3c966633e863142565a50e4a62cce6e162cb33ccd24ac58f93f34ccb31646f91192de3e47d6754e36b326e7d9432d5192dcc52cd5e398afa329ba2cab56e662ac9f13e8b5acfb30cc569a3717) (br 125 (k 7 14 0x1539ba5683b1e41ed6a390751d2b1ed6b7ca7c27d36a898a58c8c9195e4793348e7ea3aac21d5348d479f9214793f26ed34f8f987b0c22e427c887a8e7b11c58b2c999a861aca7cd0d35388b127ca72ac85294c32ed36cf22a43caf2368628f43af8b19a8c36998b17) (k 8 19 0x51d074a5414e52115f4369ab7172b73711727d5b69cbc6794d868bb9b88b2ee322429ea2d6b1acb122e5b99ebb12e9b25ea3aa6a30be378c74351ed383ccc27cb733e66cb0ed9792f4fd8657d3e30d73678b7966619a6639da4d7073956c67ccc67c562f2b0e93357f59e4a86a6eada562c4c321cb70955894a7696eaf16e3e5214365e5f09b24d5e39aaec7a66639866f5fc638df5f057f2e2deb699e1d46ab95e63a7c90a2e5bb3e0f2326645a56a18b75d9a610d4d57654d673348c91aa6959dad38bc7c0e967d0d87316569b8c586c6c4cd864d8b745cc3a98f9b5ab63e55327a97a4258b0e561364fd6eb3918b345e3648c7b24c5a89958936cf1f259adc909f245b0d970f)))))
(br 192
(k 8 20 0x1554840b27cd1e574d12b45e9ab0a3eaaa428ca528acdc175854a8c32dd8a8aacb3d1de8b852d554d3b64248606b491fa8955aed044850343d4e2947122bb17d90343d86535478b91f45eba576823357555d5d4ccd4a6a1a7692a29aa0c85716d4955754a45d194a6ca2dc8ba434d4358a4854d9a95b485574f62b3313f55c7515195a2e85c292b5872a4a58a1174ad0b850e8b92059db881d1c4c5676427c827d4a5a890a95515ce145348dc29c59123e90de4614e274b2395ae8bcd3561ba929485955c4f9172c8af35d5d5dab294341d1f0c39fcad331de8fd1d791d2615b548687295062a27e8791a8aa66d2aa3234dc2056a8a92a62cac8a96a4a98b1f4a67a41cef2de81cac81acaa6cdd3d2429ec3d69454a0a7ab4a2a87c7eaa29b2341ca8aa683cad1f45e1b59)
(br 197
(br 182 (k 8 17 0x60c9babf53257472a7331434ad536992b56ede1665dcdd6156d2b11f4346667171473a4fb4ad6156d4150e2f1b1a6456571f22e618b769ab6659477daa614652932c32c4cf13ea9ade67072863e52169890b4d464ad0747c95a868fabcd3ab8b348495c5e365355d54d3548666f30bb314c733e562ecc533cc77d859b3cb78dbbc33d5f95a32a995f5ad53a18f333e665acef33e36535358bc0c3e59ea9899295864cd6f0f) (k 8 18 0x50da7374bccb05faec9b28ccb34e0e9ea6f330bf4fd86699158bcac57c9f699174dcd399a7f231a648cd33b50d8bc7c28e5e1c496de48698eb9a88a361d233273faf88ab0cf94cda628d5711a4098652be58afb24645521556862d4a55d565a892b48cfbaf8f945d6f0f14a6293e2ad0f2cc95ab67da86bb2d56250cb348d9e5bbbc95a8ead89f3e521698a898b2b4dd1f4854334eae45d6f47ccf99bcc9f90d2aa5a98b3d0b638dbe5627f239ba86999434ad33909375962f03))
(br 202
(k 8 16 0x31461b4c39946ef13d83c8cc196691ae6b5c7ca69de8fa475b27f172a28ba4661a5f0f14195a7e87a2e94a424fd4151d51978c333e46fb1554a67e5769aa088aa832b4a516968c54a8afaa32b47d662832b48d1f7c92b47e428bbcc5055153561839d23e4c7534b39e90743cd3544c5959518fccc9e93d54656a08c59993390a2f030a0a8e69c1c486aef33be560efa0a6b2b8192140d413be3687894a074712d5a55d45503a3cd5418b93d504a0a8f1b8f92126abc90359d1c81a429aa1b4d256b298f5122eafa3ea3d06676d)
(br 207
(br 182 (k 8 17 0x254b3abcace946499a6b3726626a62ccc9998f2d456564acbb9b9395363286c5ca98a8d5d3334de71f12a4dd6759a422a72b282a6cdcb0aa70d8bc6c146669c45b27b21958a3c35218d8a9a7ca993ec31f2f39b869d1d4154c5695eaf99f438bbec31d86658b76989f45d477d95734c8fc85177994d4352113f1799c1c2a6bb33e568fa2e638b72ae8bb3e3622eb169bbc9b99e77a0e22cd31e6568c8b397ec355d6b54cf33bcabb3e368b88bb0ccf2c667031174ccb346c87768f9678b92644d52990a958630ccb4cd6f0f) (k 8 18 0x5d93f618c369cac95ccc51c90b0c61b3d53958d355d2b4850d978a8d4d5b6254760d5f50e6e54d2f33e66fb132998bdcfcbb28cc74cdf7231a71f26625aa559485455a614a3896a9ca835d4554da185db0d8a22c86aaca1aed6f172a69981ccfc1c9e4af22e8650f2e15f435d74ac49334e491a729bafaa2264b2aa2cf3e4c3388c3468f9485175bc3c629225293e2acb322ebb2d56245d875bd3f2cd236796eef2568ba3e15f432dc7cd455f18aa8abf93322a195f3fdec8ba428faa294a2ca1abe4da5e7e518af25c7328eae3e4a198b2b16f2116f1799895a7c8aa5b17173213e5a6f30d39ea825755b4f5419592b9c92b998ef314d390a2f03))
(br 212
(k 8 14 0x556568ca3f5115faaa1a8ac85292564aeaaa9aa32d25a8688fdad295f565aace4256ea46d1f6287dcb6ca8acf44dd477d9de4dcef8d93781a1e2650f8f87da571b31d038bcd44d52da99352cf2da3965a8ccc4a9f2b28b92544092a5c922c516677a06b5253659e8879da9fcad4747d2f25697cf4c3a1f29aa85b4519088a4a9f2a50ea4a9f3651e7551e65bb165a4b55151d3713f4b5217dcac545217dc8d1f3bd1712ba8a4303869234a52d4bd3318e77cf62b59)
(br 217
(br 182 (k 7 17 0x12b26ead9e64ce562ecafa1c5c698a8d5cd34cde71f2569092b8bc6c8ba56a9a864ad2118ab2d3667070bda2eb5aa6d331e6ea3a8651e0e9595f23ccf998a9c5d478dbec55cc733e562de36ef15f2fc9ab3cef959378c9373be368bc0c7690e3d8f9678a5618cb4cd6f0f) (k 8 18 0x1f690a1a63cbd571214a5f73f18e9fcdd43242a6ab6a19d29ba7b3317361996698a198f61cfd337dcac998559773f28cc74cdf7231db1f2569997543485455a630d8a5b933a1c5c998f95e4b93a49b1f2619c68622e91cfd872bf2ec491a22eb14bc52be6be5d53d596a245d6f0f14a4f93f55d0f2ccbb2d56250d5748cb328d9e5bbbc998aa91fc284cd84e92e6e240cfc2be69cfd735ed5795d753e4ad2a47c8fde471585f22d4ad25479287791045a99a4a9c4b9908af47d3748ca359845cfc95b4d338bbcc314b59ea6e868aecf5519593718b2b999795bd3390a2f03))
(br 222
(br 172 (k 8 19 0x1517dcbc3ee5e8aa4294cfc83d0c97a53370fba19d29ea6f330afa8c7ba3a5e34d3330e7e2c4c3266cf83cac4352b13c5b19e7e3995e5198e9990d31d3383c8c919a71f1414a62a644e9ae93796a1a4565717099cf5214e68633c9930ce24cd5330d234d9294695d5953da896f0f14a6293e2cc8baecb55893f2cd2328d6f6796eef22e10ca8e4ccdb237b12ba196ebdabea8a2c45af6a893cbda86a896c5b9166718aa1ae24ac7250d654b6463167aaf286afaa2979f9460e29bcacf92ba96c85179984f4879fa6e9f18b1714b2118a38be5a6f327aada1a2db514f555436569ca6e4f565999555753390a2f03) (k 7 17 0xb1484b91628d17e638aae4cf95f5515895a2359a950cf9a91a26690cd5625c95a4d6aa5525257d29908e926ea9c866ae292157539da89ccd6ead2aa22f3212c4a3a6f75644e9aaaca5d5217688baa72196a948b93746d0343d17619515552d798a55bb142dc5d3b5659ea1aaaa144a52da1acaae97522cb7a3aab15))
(br 227
(br 182 (k 7 15 0xad1f29acf66efb46467b1e27e8e15f5734d3379cac95a429b93779c6c4fa32959667cc7ca1a3e1c54d9593e5bcd357d5754d1f90a1a4866663c1ca18a1b4cafbd8d34b70e4ad5363859a2c792ec8fb4cc7998a1ab6a0abc5bb3cbf6bd7f8dc5c9593733df68b88fad695aaecf8dbbc3ce6e144c333cafbce5633c7954666216324dcf33bccf8d95d8bc0c2cc7b46c87769653e59e4cd6e26490a95870f) (k 8 17 0x1da30abacfd534ded6a0cac90ccc5ad53504c334e561daa0cad29485e64be86918c5615152556599c1c6993d79c7c2ed5b839155d63e9ba1a4ce571712f45e564553d918a8cad8633cf930cb765c3c43a9a243435455f15ad30f340b16f250cd357d513145221d4d208c526454656b9936b5155769f2ad3888b27cc75cbec5293e2cc8baecb55896f4fcb348d9e5bbbc4f5619fa825454195a729b95d5364216b4d4855d99a2f03))
(br 232 (k 8 14 0xbaa1a7698d5467a4f533a6a82254a5544c5968798ade44a94a25ba50e562408a53c904594b5ae93747d39868b5a6965948952b4c596a2a7127e8a88ad0d1f0a5c2a2b2b16b3dae875214c54548ae14da4e52d40e1a28695c552d43642b9102968da4a90386ba4869327695a5d4ed2435d4352d4a8909199ca52a0d748da429bdd48ccb54d52879cb5294e494a549ca144aa96ca14acd28c952c4bf23681a5ae926e87ade8fdd4529625cc853d9a90746ca3c0d1743c534a595a2e5d53d9aa5af32366591b79adc2250343ca595a2e90be58a4d52156463a429acf62b6d) (br 237 (k 7 13 0x143257474cca9ab695890b4d7ba192d256d399c5c4ae8e56d4154d438baaf1b47c95a2e8fa8eab9477daa634d2d546670723ea3a2e4acf945d216995128ea1abeae55d3751d178d89527d5199bcc8faae286abb3e3648656ef0cf2fcef9592b8c8bf33cef8da2e99c0c3b62e3e59e4cd6e264a5485870f) (br 182 (br 138 (k 6 10 0xabd0d215655d4b42c4b9a1cd4639de38ab2aea5a2c4b99ad1c67935485622e4b161cf4a1a5ab2afb55) (k 8 19 0x7798e45df32d3b46465aacc344c81f2914846ab1368651757219521968b12368d66cd496a72b89027c848cb61a94e943be5a86a6a76e142659a162b932dd4184654697d3e522148e24488d1c57255071578cf3cd665f98e3e93340c74aecb31e699a068db2cbf5886397e992ac692344855e59bcd9a56a54568f958929236ed253655f52a254b1154b99ad544346d4c886d348d175723b55a4a877a1b1b466ca4aeaa8517228eacce5514a74a256c2ce4185a657d05514a6ba28e8dce537ba92121e8fa37392568fcdd29aaaca2548ba66a0c8444af2f99682ae94cd283212f281a69375951f4a5335752d8c843d752d10f48a329cdd4b0c84cd2eaaeba66aa52562672b4fa2e8192145c7da0e8ba7d7f22e8d956bf43d861566194a87cac79c7d177c899aae87b0d1b32c8dbcd6ec5)) (br 129 (k 6 11 0x1519eac33f504b0ab69eaa255561a0cac2e6573928e436473718a5296a2d6faaeacb332aaaea1b21286aeacb17) (br 119 (k 5 9 0x314912949f146558d355d0f599412acfb45d765aac4b7a7e5196691b3cb7) (br 121 (k 7 20 0x64c669237b0cda196ebdabe5d565a89228b16a4f59a4890c4af261595154d43458dc25743458a1a2ef6596a24f2a2629221b96c6296e545166722ea395150ca8dc4599f2392568fc8c5b98aa8cf67eaf1cc2574357c9eaeab2d467e9728ca88732be8627cb32d4c34d98a5bd5c4f5375babea192b4fd2d628f9596a33311f4ad5d4f8c58b8b9909f2d3) (k 8 17 0x243330c39098f4326e2aab0be4aac365e9992f4fd374ce428a99194bec5d9334fd866988aa5a9998327aa7610c39fa5a69e444f98eb97dcac5d98e998619f25d8cf2d8cf3f1f24fabca34ccc77dc8c69c7c4fe864fe4650cb35798e2735d4852d455a63ed1f56ede5bd1595850eb70725b2b25b372731f99c5c9998da18c3bc979cb882749721864da2d75d28af3a4579d29b1c8748afd289faccf91e4af1cd0cfe54cf930ce2468aac548dc49893e5334bd1711758b127cc8ebe3e4ed4f565a895d3e52145d6f0f))))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x201106000000000000000000000000000, 0x101e4009400000000000000000000000000) :=
(br 88 (br 134 (k 7 16 0x1331222453b6196a1f4696087f2349d5c87f32c97274b5304b999891a5a7f5db5c9ba4e89a86af2668ca3634e6e4ce4ebf26693a269292727e470f21ea397669cbc9b8d3a088da989f23ca72351934e46898d350c8d97a4e12d305ae5b16aa0a4b379ac7c17aa79392e49d7f0b) (k 8 14 0x35c9b3acaf49c93d345d54546d279ea673b28a4ce4e4fa3f230c1759870b29b170ea8c9caa292f4ed1748eca39491d975a151acada48d97424dd2746c8ca273b24e8dcbd175272a2334739549584b2d471250ca4b957513636a66955168244d3323299c5d23a6cb416d378f89f42c832ed334e48595e41a8f1747c8da7eae93ba391b57547d4afa4de3e4ee66d78ccd4b1a8a47d632671330e5e9390f49cd721e53a7b2fa68a7c7d2726d2f30d13a08a8abf270b65585ba7c7d4d4666a14a5ca9a5054d4f70254519a2ac6d74bc28cbb6b9724fc3e4653c9f2bd274fd131ae93ccd2f9d84994ed744e2f25)) (br 94 (k 8 18 0x8ba5e86a425aafc8f19ca3b1c97c3c5f8af7984868eaf4de5e15f651345f9862e9188319cad6394754e1e31ca5464ad2fceb1f14a24f474d4c24d4485179aa5e93a334728e8ce34ea4252343519bc8a1a6b174652f4344dd438ba5e9fd1eca49d3f11e3f95e93a7f47ad92350d0d46d19a89194fcc727f234242be3691a6f2f9e9534dd215048494a8cc8c8ca4296c5c9894a84cbc43a43358fa9c53e622e555a1a6e29e86a6e4fd5aa7938672b449e129ba6ae58f93f49d452e4eb2863aa1b5514a8c92661ab57e2a259472268c2594eb314f57114a65c661f0b0ad7589ec2c87848a7424c344d8e4b93d12f2f06f5392ef34ed5e44e1ebb) (br 154 (k 8 18 0x1474bc49d59146699564858e6596a8cd1cea548d332cbf2d4a94492523297a5a86a3747b2aa2235192428c8d29122490ab2a110ea92667aa70c75495669972225820ee5fa9c6592663ad4a32acc125493a84ea0fe53a1c658d721c9f5f9c45acdc5aa253235c2252254afc19a6e92a42af0a75f912b552c7c5aa3e25cb9284b52a4c18b89127c27f63554ea4fad498aa4c10fe1d56a548cebf9a12252247d3ea55fc2c35e3eaf8d7a7a7e0eb44c7d3f53c779b93e4b835d131f57a5e29c2ea257e48c53d318f9af251ae5fc36a228e5394a43d3c3e94a4892a5a9833114a0d261a9512488a75c92a50982d71d72f0a75292244852a7a459c49f24c3f1756a60afc35d424891248c9f1553347d6a4ab1ceabb) (br 82 (k 8 19 0x2468bc7c8f24c51e9e8f95aa710f4865e213654be2e24e7642519ac9392b521436822a2a19532f24b170e52b62f4149e3e2631746d1f03ac5c4e96a54aa32798d354529b19267211275169b0d04e8eb318b8a4952a8cc53793a3ea2a3286d648693e56d0616bf13153e5ea08b2cc5594962e938564f35fc7d72a6848509aa90d466c6bf2b616d3098a125363292c5d5111a69a4aa8c8d4e48486a8a90a62a0a6f270912b47598a8290a3272c5e16c32548994e4bd534ed4146d2146497c2d5b23279cfd7e91891aa697a8285a9c53a1c4c65ea0a16bf0a797a8e2ae82af8f8bf51d1f4ecafcbd2342e1e24b651a4c323254c8c86d6491d05aebb) (k 8 16 0x6191956a9c9d42c25a86a632f54c5cc8d178f84292b2345d4e4b5554f4e52d5094353a2ba4acc5450c35ac650d8589d075496468ba9c28b275f8b53962e2329eafe1f0ba6a64bb1766598e2ed0b609550fac1495122428fa6685afcc12ed3a4a872a163292b314855a43498a133d26286ccc3fa86126c754a4e2fda71f1726596a47d7e8ba1b0b4c8bb31c8925aad254c105f9fe3e2b54e44a16992890b182891524d184952b42e4b52b63e85912992e8ab29cbb31c9530c50e3e939a650d279993653a1699348e5534852cac2cf53910a7292a85c3521172699396398261c951b41)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x1404000000000000000000000000000, 0x1155551c4109400400000000000000000000000) :=
(br 150
(br 137
(br 172 (br 131 (k 7 13 0x4ac959b427c7785ae661a77712ea52acb5d0bf85a8295aceb893daea545f9ae2fde6314b92dcc4afd5d10ac19faa4af986664a9978b8b0e76a0c0cae8aadfcb712d7e2a4b76b85592ebb3acb72fcd72e58b170b7b394249e8ab28a8a4f4529565bc8ba9a4b9b08caa973ad1) (k 8 16 0x1172a4db3465e1a2bbabadc55cd15ba64a30ea629712ed2ba2b04959a28f96ecb06daa668cbd575b8d14c946214651d4c50eabb5558247d272dcd765bec699862fd32428b8953556094613eaa9765fcbd4165c0ca698a5daaa132b340cd165bdc1b67e1765f98b3f4a86b1455f9ae608bf3052e35cfd520a94bcfc9f8fc555cee253d3d1c6a7a7b3fae854d3d7338c5867ea6a9652eaec68a9a2afc25ee2aeb045b97ed78b8a91539f9d654c7757a7abf1529b96e6562ebb1224589b57a4ecb30465412ef33f584fb54d2754d15b63ace32ccf70c6aa5457b9574fd2e75946bf17ecb306565c4b3618155524c9234505530d0ab0dd41fca347d7e5ba5428d6e5756661a95a2f3)) (br 160 (k 7 14 0x228da4092b8540c2dce22dcc142aea2dc2deea58e15a9528799028d92a52ea6ca1c4894f454d0a60ea58a20f61a29b5352608d4a945da4545388c14ad0344e1442a8b61c4aa4b18a52449558cd70bf798bb838735baee51582a99f8345534531565b88f349cd73ed3d6d9632ee060b13455281d14b3790d132961536caba8b320e60cad8a1652b40c6d3a89f4ac6259d5e6ea20aa54ab9) (br 168 (k 7 13 0x29a9dc0d5d3446b879afd2735db63cd1b306564bd534ed2b819996e43968aa420745bcb32590d766589c28ca3a93baa885a2881a1475555c205495ef349db681a56bf344b752a64959b617f2f54cf74ae0629545155a2b9) (br 188 (k 7 16 0x1033443e8534e6a1ace81d14d15d4aa34c69c5cdb3454a3cd1b2dca34a8d71449142aa4146bf34cd152b0229ad1a28b148a643294a3aae45c8b962cc1d169a3debe918919d92a2cb3b10a52b0b4d42da2152c4d9555ae84a94a54cfc549655d2e5662fcaf3ecd72171f6d8f757d1f818a294b4d18a2dca910ac56b97f070a55169ab08b2344c544932f310b2c68a5572a5cb062f71) (br 92 (k 7 13 0x314755d461a37854f40f454dc54a2a8a9155b56c585a292f3ad84aaaca41d1bb8ea4dc91f45c83a37a9b8e4435aa95c4d152846ecacadc4ca164ea62e643aa7ab0b32d4e0459545314da294c13155389) (k 8 19 0x3297ee1656e3655545f9d4950754bd7e5c4953456ea52664885b1b58d4cdb92452a5553f4cd8d2a6a7a67a1715b95290ad290336e8a2ec4fd7e5dbcd1bb298217e5d98af317e62c1c58507a2b051bb8809a22e85ad6e4839a491226c2a520e8d95485304c5c88890e35f8351c44d224a35bd8452b2a246ea55161204791a8e22a9145b97e8505bcbd0b48ec29531732a928a5160e8d9a94f732048d5552328eab2b5b99b0e041438347d65aab0a48d5320e8bd3543c89454df52535430a92550a4c9838512ba2a069fabba91652e93245d5f1d54d60d55121546528a81aaac124420745b8b32b2a855d294951ae32671bcc852dca340d075f852add1b28da61f642d14e160aa4254856145d92269a955260836d7e6990a6096e83aa68a690a1a2abaaa8ea5283e90abf30552295811f4cb4aa66c389))))))
(br 133
(br 147 (k 8 17 0x147237655354528eb18f332eaa1967196ef38f9675cd1f4fcb3d8c30e6a688e330e7f552aaf38397340c83d5465a449a952a9a0668af2f39b862b2c61bccc10bfa6a8e5294d3ce8b911374ff3ba90c3839352a69a30d4579d565612a689f3b11a2c19ed641b69ed1d4d3a94d45d3e41855e8f753153509faba6b6320c3f935346af2b5158257d59514e10c5959f74d658b3967a6abe9195fb1a7cc4b4eafaeaa6d5430d965f9ee30d8f2b83857d675560e9f4f4ac8c12ddf7479785bb0471b143dc89154a51cc9b5bb4468a06c31036092ecb79d2441d3ea39e6aa8b1c1cf3214c1a49551eef39b8c3135516b2a4b2c9aa8ac12b27bbce569ed442451b1625bbce3e13e79a6b49839035fcf9525853ccc59e891c1cfb58c9ad251fb384f4c56197e7bc1c6098671bccaca7aa4b2e5741) (br 117 (k 7 14 0x14e47a964bbcd2f0ab4f902564b9629a225f7f6acb963c1c28cb34f8c50b1cfd3e519a2bf2c671b1e0e2fcdb17260b1d419794720c9128f41a1855b046892eb320ec514924932ac949265593aafde71f23e97a0e8bc6d23) (k 8 18 0x23e1ce6e83a561f717b0a46a8a82a909f15262bcef231256a0a04348c240851afcb7314922468baa4a1226c22fcb731d0b4922ea1a56f90acc7d1717e99978d12e228e5626ca55db1c6393643afca3b8e0e5145dcd471b1436ce32ee6a7560825ec72fcf78ba7caa9d4aba3f475b91747c3dd3d28d8e31c875f9c70723eb723f43c08c10bb2958f072deee1d49122c52aeca31828ba56e320e609565b976fb40cdbb1ae51b1822ecbf83852d7c52afd3f14af909fb1cfb839c660ae6562dd1741e373b0b3a7ac78393b32d4328c4fade5fa7e999a25d917071825c94a6d95f27d46c79596e41d2f8db0c5147531582798cb3ce6e2e57f09daa57e4eda6f37b8c71824cd5c65d0c659666998a5fbcc6da92a0cbe3e47cf79189f5843053747d7e7196662976f326ea4a3f2f8ba36e1)))
(br 131
(br 139 (k 8 16 0x1625d96f7b57c54902c2b1467982628cf48e8a316c626b45ac849bed6e3154528ab77997e0837d9574f48d8eaf0819c73529452d96b2313595268a38ece137032b69c976e30a55da72fb97897b8caf2dd0e5892b5fae42ecab6399e25ecf2b297b1cbf18ebb628e32ad1b3ed6e17365273772c66b3b18e0e2b0a93335d8a2aed3331e4615e5da7e9348df629f23177634ce3612aaf4cc3f91699adcbf79b5c2749513c8b1ed6e5d89b2964fadd2f2c58212ab726d352964d9325b94ab963855aecaf2e45c94a552b2bc9724c94a559c5a218242a2449164690b2b7295665715296e559633915e4bd6e52956182fb58d649794a5588b58ae58aeb) (br 141 (k 7 18 0x19ef9186559763795e7b99e50df33b2ba295f240d3c62a54536727caab271275759e60aa449d5e52972294852dcbb61b442e6724e5f24e54193cd46589eb3d86a3cac5549120c9568a7a95bac9c9424c8cf51cc3958cf2c5472ee349629dcd552d7) (br 143 (k 8 14 0xc750cb12dcc513550672aaa8e4d5415268a48ec651465ac679add97314554f3a7cd6b2af28e97a8251d6b56ca3bed334aeb233cb7bb8f94bd23b184bdf73951e9eb928ea18af2c49cb14cf91a665b8c52dd96116a2cd49faa465cade6d7081ac6cb52ce3af8a7a8aa4c0ccb38c71d059e5b83daca5ad2b28eab595245167e81a8695a9341799432dce33edf3271226b9655147186098e5cc0ca338ebf354f92650cc517f35799032725ccd5430ab81a56c5a38aaafcc71825c8d758cd5432064098ea0b165eeb) (br 147 (br 164 (k 7 19 0x2566b9e74d4bc63c8c5cc6b205521c891d8cd74ac5ba46f324739528a91e69ca94aa1865c97e63e0c61ddcb73ccc113a609e7411ae79cbd233add491865b3cf31e72f48eea950bf4be9a0b12fd4b4d5052fba9894a8b9902a95450a60e1481a460bf61e75af3ee566b8a12a4c1799892cf759ccd44d5e66b95b95d145bc5bd36ee798add36b2256b1d35673debe3ec7b27e639834b1d75b50e5f55) (br 124 (k 6 11 0x1655d455294951726397e750ab638a16199e30cb74bdf6a5a469f2b2345224a9325893b5055952a7ab2ce44f54333e767d8b130e46d709f57d3f2fd867b8b7b0dae142c32e59f2b) (br 156 (k 7 14 0x554c74ac81ab242aaa629b465a46a093b48d412658e4ed419f94195a54505a56449954461a5ebad65795292a282a56a4a0ae6ca564992b255aab44276b695aceab860eb3675bd4f55f225bd75c4a82187b3aef915bcb3adf895d69a2e6bbe4589a8aca182c8bb268d647d19f5ed574e93268ea6ab35) (k 8 21 0x1354acce8a56069a2ae64a68d49f4555166a5ad5f30e578926a6b96b4ed3d95ae4146abcd460aa5425d535689355c8adaca4f98f3526b991429518230542a90a15490430542592564aa7ed0a6bd92b6b7b1abbaca61b46aa1579a952a126ab92ced1e68c1155254d79a952a114daa952d12e76a1895df3b350bba4599b3cbf524ed5153d99534a92aa30dae2debd9874f79cd44bd3baa94db18a6d3d634ede70319e535555158679a772bc88a96667b590f358d55819a240c8198eb3aa4aaaced1acde459eea3cd2b9a8d7634f30f75ccad43c2967614b19e6c2b450350ef24ae7b41)))) (k 8 15 0x2ea42aca9b57c81b144ad8e629621536156cd1313351524da869ad24f95785293295b1c7b90e47932cf38d475c897a6c71315874516219ea93e4d131c9b1e65157663cd463b154357868932cf28e7cb8c67932c75c95150d35315874f133a7a8a5d8bb2c4cf2e4295455d9625cd255217254aaf51504b1ce457b5eafa8b711329c94b5ccd45492a5cd258e2ac53d455e541388ba9caec55b1ccb18ec37c87be7c4f8df6313f8f33e56d70f6a887b5946930c61d44b15c868a0695ae682141c799eaf986c719ebfacf034acd19c9712cb5d2a4a2b46f2544ab9eea7d0ca94d5f33b)))))
(br 139 (br 123 (k 5 9 0x28a97aae3853b49e72b7272b8a651b25e3857748e7218ae12bde71f17249de649e372b) (br 124 (k 5 12 0x4ed271a6679f671a3f2f145149a2a4f2f55caca4f397d92771a668fadc33df671a5693a771b) (br 125 (k 8 18 0x189595532ecb1166595551d4a55c96224e9d9536669ea50a52c69eb08a5346aa8fd645553a6294a4cb841e48736d8e31dd6b95b90a36cb147ce42b69cd2d4913f592f675aaeb10f658b6d6f4d19e0af6998a9f20ca29d6bb2e6d71c25c9ae93a7675ce56e2726badd0a345392e4b14ccbc57858b84870feaba94bdb5d27515a61ae93b4c9b29c5890e3c95234c8524d2a45abcab38c3faaea2add8a598c52458d29262b85455d9a2f305c9a34f384eb97957a58a6aba3692a68d3ca7a8f279c9633aee31b27215242adce12aa9f266b221475ba8b738ece34caf38c51692bcab2bb15ef32baa49a33913e57904579765e166e11e69cabcb96d875b1562c1) (k 6 10 0x13534ce117ef30e134e72c11d6baaaaa58db52cebacaf32f1764f93242870a667213f61534baaaa68ce582384eb2fde64ee373715520c852ee5e2aa69a6ec19ca9a384af3ad3349de749)))) (br 143 (k 8 21 0x12b595354bd5324e629a62e4872bd8b5dc4c962bbd3d6317ea398aeb9a9c291935a089398a49cfe63abc93aa691a82bfa44a3a7291a82e1514a38de3da8291bad96155a48f24cab2e11c4c518a2935f18edb51e6aa0a4739608cf27aa4963b8d1c51d829c9d64e69e93d0553a194553c2eac2dad5da79d7470a29d7a15deaa5dcebb1989305495dceba3d64549a6a1de451d499a9a6b1860cd45797ec57594970ce46158d5e565a7ace75a8aaeab25e67341978cb2ccc5244a318a52d145295228562629a260c9c6089aa9d8a6894331462cd57eeb0af2cd3d2c5961d4af25d33608793dd8ae1798a92952b24e52ce4b958d712727bb8637030a90a4d55475dc9958e5e8dae6061659ca370393be4d7) (k 7 14 0x514fb292b3ab72714530d2765a9a9c9e6cf27a4f68ea794f97b1cf719e7bcac9c8d751d3758d8149d524bd2733da217661b5ccf958cf3ad661c2a0a44a329efb1e69589ea6eaf9c92b26e95e36a32714f49e7a4f6560bba7cbdf6cf818bb33ccb1732b19668a5628e5da72cf2ddc29385dcadaefb7b84ddf6af30c959ee57a6e15ea5b0cd32ddf7274edf31b))))))
(br 158
(k 7 15 0x1390b12b6b22062ed5ec5264ad9189993291b5cbb555479a9274ee5e1af3929233d499cc9e57070e2ac8bac9cd79cc7ca4aa2a18e22b30723ec2545322eb07a696e55caf58d032472797862b5d4f17ea296262c9c629b699a8695a46c39cc3c41c91939075c883c9d2361c2d13)
(br 137
(k 0 0 0x0)
(br 160 (k 7 16 0x12b08753d6d6b986a2a4ea39634ecc31eea5a6b450acd9ecaa6891d9edaa7a87274be724ec40c77216732795aab071ae41e4e4ec91996d71f72705a99e63d94b6dd53593c0e731f0db5d54d1b6c3052a8cf752e0f3b1a6629a2d4c9e731b29eaca8a4ae4f0b) (br 162 (k 8 17 0x4dd435242ae85a767bd849dd245b40e1e545534ecf742e0e9786bd853265cac1eebad855183a161ae61c1e1f230bad6551838959af07a4a5f271433ec3dd4bada6f234ac58a5e959a224697a56895ad24345ee97a976183aaa5253711a489a25a862ced59528c59790a4ccacb39b64de93270c336d03518245765793258b5cc383c8e1e0e340e6e95a644bd8e6897e679ae48d5f0710ac7a4e49aae2aefb57ade2f39) (br 164 (k 8 13 0x16f42d33878a8c3c5d61f3b83a5e65cac4ce1e97a062fc99a967dc3c7d9ee5fcac23d3ad783c9c2c4692e451962c3344c783a8642d97231575a53358d729d9ae1af0793c7c16f51e6b6d0c391a9452ad449d3b528d74d6db655560e49cd78f84ae76a50b4cee6abea9a7d1861865aa8cd12b6568fdb459d5fb68b2cec7557d4a3ea9b2753e1e15a34d62b298b6d4ed4f29a95c9c49d6e838b72d6aa691f62f39) (br 166 (k 7 13 0x35d6325e2aed721f3b839972b04af4abad658183a5e41d03b4c9c1474fccfb0aaa87aa3072a3379da4f1b0baaaa71ac895e45030af40d3a6296abad664e4d4b53145955b43e769589a98a5a9a3072b60727b693b26eaf49e2e0c5b6d3caaa9f3b0b5316da42aca9dc9e3739) (br 168 (k 7 16 0x2b30f49d0b087cecb935e56a7849b5c5ce1f3b4ae4643cd70c381a772b93c1cb720e85b2c938b0b3b379dc6c91937586ca41d4fc899153cfa20e2d7a195ceeaa20e7dc6d0f4dc1ae2a986931f56f2df7583887ceccba18d79bc8c1765998775314b587a06aaae21870f40e468dcaeda2cb27126819972b038c3d4a5a98ab2db6b339) (br 156 (br 147 (k 8 19 0x56c44962c48aba9f0748d1b28f0f9a88952855112b562843e775b55d5f45c8fd1f4b6d0a51a74a5a82fcb74e98a58c1e6a16ba52573587a2f5901c4d1528d35955d47d29575656a4a94fe2b138d23e47d22314b5ac90745d1b15f33eb6a7a56a1c0cada56a79dcad95b53d2383abc7da8683a068dc7edb7523e4496a34cd2894b562df40f4993455a449624aa6a628895a8a9c1c2690b434dd1f15383a869ba3fc12869ba3ed15294351f6a14ac733cc33148fb45cd6d4590c95754d170b11298d1e883a6e895adb569208b6a24629646198a71348b6c1d3747d174889d9f63ed3bb696ddac1c43a7667c3d17ac8ab97eac959b6c1cb68d2489af1f21e8dcdf5365) (k 8 15 0xfb33e1e83a069acad2f087a96c738ccb839f695c8c83c6c7b9f66d86db1d1b1f0234c59dc1e361555be9eb6acab1bee2e41e4640d0f38cdb4bd3545c2366a2da528e47b62cee3e17eaec5d2f9babc95a669795e0b363a34c510352d0e4e96641d179dabe3f5902976d4993532cce4d4fa216870791a9e9b81473b5daaa9aaae678aba8d8a42c3e56133aca86b71469a98a59c8c2bc992dcad65857b14cb91c1e3e34d234cc7da6669ae642cdc2ed5534e766290b2b47e2ed709ac0d57aca9e9d8d25690a2cb474d50f0a1a8ca1ac60f3b8d82eaa35fcaf9dac658c1d1b43e46c3)) (k 7 17 0xba8af6c63f3b4bcd720e8da5f272369181969f99eafd1d5543e370721e91cdcfb4ae76a784ce47074dc09d8b6a3266876f4cd2f87cadaf6109da070f0c32fcabb5cf74ee1f074bccb95897a0ebaae53b21e6db5e3e061bee1e30e5627e57bedaf074be4f59))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x400000000003004000010000000000000000000000, 0x100104101d4519400400000000000000000000000) :=
(br 134
(br 162 (k 8 15 0xa51a5511944be9e8b93b92dc4618fa3d24aae90b545339d917b2897a9d17ab85bd1d6518992d455e2173b55caf90ae4276659f4e50f6c2496a2a918725d7330ef63951244c8945ce532a44c9712858c4af6b6c8d1345c6d6f6c4c94b696497a666264ab9b889fa46a3c9432e4a89cdd3b4cea37916b576462f32343e6e2bb9130d6b165512e6562d4b9164c390a2f590e34ce565babe5ad5d90a2f3921ea9a9e81a2e2e6aba4cc311687aa303186cb9ba86908cb4de462bd0324ccb20665dae5643c9b99e6bad487b0e7719) (br 92 (k 8 18 0x12519544184ea48c95390ea489f4184ea4889a349491a4faca8d46988b1d4a118546488911a5664fb14b8a42a48424ec6a6167200832373250ee518fa30884a4a773918892a51394ed4a34eca594caa72aaa946a0d5514864a9d149466ca4e8ba028692bc6a92aabd5028a74615285a2686a4891242cfa2e8b3244610d4a12958a0d0509e46923261232211244e6764e58110a754a1365fa32a51a46a0841dee28c8d29db2aaa28c9162e94286ca3d0b27d986308d250824a2cb3468ba2bca114e6193a7714e9f26e9ca7695a2cea1164f9d4459664b9a46a626ab7513351d512dd7e16f0b595335453b698b36290f45d86e5) (br 117 (k 7 17 0xac91a4e56b472723a92bacd450b217c54cc8ca7234b03a524295a6795272859234cd395a91b85246aca728c91485aa2464492a5391a48ce54ca947595a9943ad5448adac0d945d98610b34d2210d2539464a9ae895a0657afcbb16ec35a89ba4690a57194ea944ad39322c1d24a9117a4a3260a72692928ce5581566ba29c9bc5d2b48eea22caca32812a56ac5) (br 137 (k 6 9 0x544395124ad21caadb8913f92a6e979137913f52d519588bb14e5918a19090f97d643958a5baa339) (br 107 (k 8 22 0x34e928c952a514a2e91a3ea44a4b7381232c0e15652929cd5465494c094a2474a29469604a9266911644a1e45a244a355d331394654ba511948e546a102a52288c952a51394658a91468a32a4fa27eb79eea8d645792681a953b1192a54ba5654ca56519242ccb128ce5462ed5853a899d2519b284854a4870349276e8b022ca937992d74292c4a3244a73a5528a5cab0aaa98992949464ebd50d34cd173ecc3528eaaa8b0b02a8de46992a743d1473dd513aaaa25e9ca9cc32f71762dd45493e2dcc52a49f9d84b8f64dcec9fab9b60d2a926892b149b19e51aa47bc6606136a936d962949116e4db6c3ea7d5eb5) (k 8 16 0x28e34ab32f48d434fcc0a7f2b494a4a3215eb553d333eeda49469adb496e4792a579c089d3143a8d25095240ad55521efbac834a6c2a4af22c9f36d36b511413e919b69b5ab4a65554c0c94fa1ca92afc92b2c5f966c534d233b0a3cad256794738d7e69899a4a8c921466ae69565494ca23719486da485514e51995b3c48471cbd2b5a921998a926cb792afc45a4a72a667db4e7613e54d74349529c84b3b2775962a94a4a728cafa2e9495e50213397b06486c614d25791ca40d6a892c71952899a5e92d2521257195e72a4cd4f4ad79c092b4cc90a3363b69395b4a4af2149124be32bea949ba1e83dac9585aa96334712f43d07a4af22d45aa94c58ca04b69a6b79d8a4ada9c8b3214dc38e7ea8a7269a972b45ca89035a88a3295dcab0a2754a62c66b2c3))))))
(br 140
(br 129 (br 82 (k 8 16 0x22cc3565633ac479465aa4a2c675ce487f14288c2348f6ba56875ce45d494add6875d74adcca76452b2b19d620e87cec5196ad73ac8b71061ba99e6943d57445cb45dad42a87aae8768e30ceb4eeb64ee174903d514792d4a3d266e918d73de561dc697544d6b54993875a2d514ee5a2937557475cb5b50f3a5315452d44224ef70916868b5b28b51928bf2ed5a8115b67859b0cd32ee8e494d749dee85c8410b8ab8a1e256cf2bceb36cbb34d168b92d5149d928bf2ed6aa9) (br 182 (k 5 8 0x5ae765e516b39474dd3b22d1e5dad4b595154a4345) (br 162 (k 7 14 0xc345d252d48ba4a5aaa5d517e61964450bf2c88a61e152115e75d746b986758c3a8859a1ca3b5c5f996af3ad529c97d59d0f494a9c290b3ae42496bb6b17e32ccf2fd5230c8a0ca6296bc145c93a7767408cf2fe424deba8f1215788a5a9d64dd86bb) (k 8 18 0x5d21e90c95851d6aeb144095244976b518687a763a86a548d28590e4ba9cb0b496c45dd8c479779524d6a16a812a4919274ed63a38340e6ba2d4b33916ac6abb95628a79ae93a761cdacad9ee8163c9348e4a9107f43ed64eceb05d5a8cae355d92dad221232730c61cecebd68a957481268eb5d90431525918ba2d4c5408753168e4988b2d46296a8124aba98a5a9749d98a5a8eb4724f2a6909be953962b0a3de4a4ad21256b5614546765ae56c529eb1a7725ca9f4a19ae576f21ae4d8fe579d6a725a93ae34f24f1708b4088a2cb0c95a2ea1a6e91d758a2d6aea2e61b170a24e42d5b53e569ea766327b6b17593a42aeac6229268f2ed6b59)))) (k 8 16 0x12d594a2abc5968ab915e96c9c22dee19725184b553c6baccc322e5615e5d92665ad52522db651c6596a45bdc6597261aaf279087bd945f893d158262d5c4ad275cd57a3ade49576ad9eeaf0c5ad8bf315c631290aa6bf2dcbb7bcb62f1313b13b6294a594a561aba92ace924ec53a4abf24a3ad66cb1672ce8e2ce7ac3908594ea52a2c57997252d5b61d74924eaf1d6938bc3c5252d24ccb4f53b5156643c5a9969d97275cbcf790896a9265bde561263bc3d215152b55c2ed8675cb62f0b16a9286baa697a4f25286caa4a47a9c65ad496aae579961a6abd1d2f49ceec390857aca35e5aa4aaf471576198b5b25aa4aaf0b38e2f07))
(br 146
(br 164 (k 7 17 0x257274844b51756d5348d332e48bb0ec627ab2cfd33a797b4acb79d97d394b7256a593c1c93ac71b27e56d3d4ce9e4fd43b1869a46f74fd2f41e766547d2df8136ca593c0c27ec68b895c5e4e9d857c9cd733e36fb1ca13a062bc6296ec36255fa7826ec69114348b2abb99450ec67b668c32e4b728e5bb34cf28e2a56ecb36e4f0f) (br 92 (k 6 15 0x43c62c4c6da5690a0f4521e6ba0e8b92b89a8424f0f6d916729ee959f628a93b952b83a3643c915a62e35d4528f2790abc36e268ba0f650b789a0f3b) (br 188 (k 7 14 0x41d1744c44c8da2922ca9273353b44f0244ccda8b9487a26a8d748da1e8989253a04151819cb0745d0fa29831eccfb677b0ff8d28d0f15e65a5b452462644d1b3ed079ddc466a8a22483a06cd20683d146ba9ea259277690a52bd2d3964e8da2e2e66ec8381aa672c1d17a298914f5149e1e17e6b98a5babc96d947724c2467e6db2e260e532b3ab4c1d1b1534bd223dc4e76a9) (br 84 (k 7 16 0x4cd5b16451d5ba295b9d947645ae93aa2908af2065ab5d3bb4c1c596067baa32324e9dc6c81a4eb49ef17322a28cb2dec24ac54e8a5a9cb91a88bf35dc1908a1bdd3b5bd65546d3130a198ab4d155e27e6db2cc589a4f0f096c1d0fa3945226b622595b29cac692746d0f44ea251e4259533154b2a66caac2692c2a5113a8d16d3b9) (k 8 18 0x12699d74e521e81a2e4ad17ae9ca412068b9ca29484879075751b43ce5998e59eacaa1069a4c9d99ab729643610aa3298a519172dcc55a834e042a95a32b354572887a8a552293b24e9f9f687a36cf24ee3286b3a1e59e0f4727693bde420e34593e6da072128ebe9b6e5b0aca19a8161489a4e61b2a1559ae5a891322f4506dc0d1793893cf4f789a77212068b8899558d296424519a5a887b36428ba0424cdb3ed1345d5e36ccd30e06508d39db96d21176259a0c96a295451888ba265522dc4b0995336a260545b4b94b2e17728905a9cac545d022592644d17a19171d4a129d6e45d219390336c61b9517276ce99d4cd9a4cf2a48c851259145b8947909ca79)))))
(br 158 (k 6 12 0x52487a26e514266ac249d3b35c1ab369242c1144dd29cadada46ba279944ad443c9385aa274ac6b42fb4cf035516a40eda24eb548ce461a66b9) (br 156 (k 7 13 0x1638ba469dbec619162aa72de459e895b3dcd31311372a563ae2f072570320661549838b389949aa8b27d10341e9229266b14b2911916292745dcabab6aaad64142b9a8a5ce156d14a5a9cb4916e499424ccf752ab355838f746cfb38e5622e93b8cf751e2721) (br 162 (k 7 12 0x16154483a16899711662f792164dd5b53d2b8ba26a9113bc92b44c89b96c224689d84595e6e3590a3d85855b55b83896c5ccab0d5d898a3b0d875765645c44d175792baba76ceae42bf0a59dc9574ec196c383917898c32d6576125659acc8569) (br 144 (br 137 (k 6 8 0x45d13473dc7bdb44b62e216892e5867dd542fe2e43d867db9450a76286b2c4ac232d3b5496d665852a512b5) (k 8 21 0x45e4f0f0cb4b58666c2d3b08140d868bb6a5b49987d4cc7722ef69193e27c7d29c73490d2b0d27186d7a4b82da88bb09e42b77b58587890d749e92892a445ae54a13e408811a9a45252d18630b3429408b2490cfac89f70561529e4b188a6ba4e890d24088b974454495a4eda46baa43b95eb0942348813c927448a11a559b49d6aa13f4b5555b59a5fc5c5cccca726727728cd35c206c3a4c9c0d49f39692b0e24939ae72a246b926a95ac1c24e75ab254d54b5396662d56ba38aca0ec329d474bca4997274ecbf858d77b8564b225e631369244952b5133a4912526dadaa96068dcac27ea5a8695a5ac332c5ca1e6796ecd0c32de9265c9d3b8585bcb5669870725f1746c618b566c2dc61af2d43c859a66bcbd3bad855ca12256932d9a12ea55a4b56b9730746e66fb)) (k 8 16 0x3dc53d715253f458a4c9ceb53a565854999987072569fbec2ff7116595ac8d3a4952524c2335ca5855b322b0ab6692b259224add25f626eced656152533818bf7bc5c5262e41f22659595e54920ec345c8ba569fbee4eb184de2e2ab915865759225636692b4ce7609f83c5d032cd4375c2c49d61544a4cde06858a4acce57dc6c31555b88c3729b6a88c514675d54e5ac965547120e5556b259248c5142e555561348e505bde4a58bb03714ad51449551c65bc5c51a2d5313))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC6_1 : ClosedState 0 238 (0x10000000000000000003004000010000000000000000000000, 0x4004004100104101d4519400400000000000000000000000) :=
(br 172
(br 138 (k 8 16 0xaea2e5a924ad2640a4928c9332d0ada4e048c8ab8d6c2465326093b1f683a3f270b51947924ac256cae9224e9095f95d25b517357d6795d8702464ad2665b950af3498d24f95a4893d252f10a5a2c2690fa5a8ca4ad243908b24cfaca9e5196085c8692e52d328aa629e4a4a0495249612e51924e8fd552d605321a4812547946449d3b35cc3a4852195724925ac0a675a452e68fa7612a99586321264260861a44b70f461aba7946472ae495a464acee65a3e4905b194928c8849fa564af2b610d73498630cf28cb0461ab6920d7249834958420982b09a5192665a2565c95d24f1730cb5248619244230c796095b4922e5ad549912bcaa5aaad870275) (br 140 (k 7 13 0x34cb430d5aa51954cad42bbc52554960b2ac56d44c94b8513752d43818bccde1e2b49996dd4baa5b6d0c12b692ae96190826ab499228c3254a492b61574ad52d145a8f222d1730c9d3a852d156d6152db087927487aaeb516b45255330d) (br 144 (k 7 19 0x14a1f683a94cb3c9cb492923cc3430c911f4e5a4b6a75016e2ad74ea168cb75186aea956d0fb30c65bac3486b94634c3ca85a574c352d16924910b3ec4d528ea25a52ada869ca2968b4912a52aa42fc655292d3a93493790f2434ae8951e61aa539492a130a254ce8923469f8d4d2a4e543e986bc96aa5a28e5b68e596d84baada4a9ca2968aad16a3a9cb39) (br 156 (k 6 13 0x2092f4dcf741d42315732b43c61545ae8cf2aab9a7ad71f28e8fc5cb69cac8b4aaa830c7a26dd4e5675911ef553ab5a4356d5554a5d4832d) (k 8 22 0x15f2a443eeaaac7c87a6f1709fa1e75bac8d6111372a1a122a554a921c82961a316ba44dcb7914aa11ca86d8447d4f574c5697222876a9b8c6a86da3adb1aa850e55b157482b09a422e1a95a3e93a0e28f0d49d1f7d92785875c352740d076185fa54c69d6c55562f4908bd68651b72a44c69a2d4aa9248ae902a4b1440b95950fa408329523e858416d59d586068983218aaad255d39561349d5821868bd255a0fb7921a42d9e7ba26e516386b3242d2a72d5421b79574eb754ccb4265ca62d445855240a925e51f23f49ca82052a5a8ca3c9240fb2dbc972992568bd8422cf25a92a644b95e52d4c8b750ec2458692347d031f51330c5398695a5a0d22695ea72d4c324c354b45)))))
(br 82
(k 8 20 0x2a669495039d293bceb230d2d4e5486ba34a237a5486f2a492144f6b0dc690db6aea52475a269de947de15753965a4bd2b2f321a2ce555226a290dbcaaa44972a49218c90d525193de5b6127ea18b5abb03434a4a5707a290346ca1c3d1941e9e4ae2658d6f1b690952a2c3d2b46cf721a5c9ae40a929fa5651552a7c1d193ec579425163f13a3883a1b4553d1319a6b89fc1e8a47e2747af895a067b94986a1f452e4c34648cb5c83a334f11f6da571397883b5ccd20e87d3c81a1f4523e50a5696c4c35e3e38db6545495cd2da39ec87a368ca0e7d8a14b626b7a993f3dc4acd3a2a425ac34869ee3d9225493669c6d190912d52d515ef033ed079dc94a2a26b492524b1fa48615c9133ec30e8b075a64249632ad)
(br 70 (br 138 (k 6 13 0x20c948ba5e91d868aa928a99063d5321e57b9a2a2521464173a2c977351153a2945959253ee7661d244ed4530e92b493381) (br 140 (k 4 12 0x6d5a561575723eb52cac950d5b495) (br 144 (k 6 14 0x495455d4302b1c968ab4ac24a945baada8695a89056de68a869452b6ba373459caea729e440d17a2abab692aba892b2c95899d6a9) (k 8 21 0x26a6430d82892e581022246f243c915c90f54881aa4e51b4790a957b06b7a7665a06206869ca6dabe3e89113436e64363e97a2e9d91f32d3ba9ad638ca92b6bb7911320e8ba0667b5d524120636a1ab92de7babea38b92a6bb81a2897a76b92a447d12e09325cd16d24fc21b4757b1ac1ade4359644e774540ec3250825c8cd6047d0e5578fa44d9a895a4869127921a95a06a9a5eb92f2899aea992d445c836904511669108fc8c8124cdb8192b3960e7d8b9868c353e1e7910f488fa1f59a4346d36d723912e3955e61820d159a4fd1b9da248790fa2a76a992adb490415e549a28fa1b4db275755c90f2be679039daa630cb9a3d144368a7d20e87a2ecd246a9a2e1b526a3a464b39)))) (br 202 (br 34 (k 7 13 0xc12b51910369aa262a333b08ca64c127cad9dc2c8aa3ea8bae6791534cc5466be23f2d465154845cb3e162e4cd1831718a8cced276b0cd929259d95a97a048fa5e544d328a9d8cb4ed8189aa64a3ed035450b1aea2aa65a4b5491730b3161a8c97924a10943615a643470bca9345394553341d7174499aad96896a92651f689cec8da1ad329e4a4953b1332d8aa3249642b7) (k 8 15 0x89c94ad304968a992a428c854c948b3ecb51f883b2325574ad304b54fcec6095d2d4fb27e770b22a8faa25591547d5b546be4b5194552185bae67915465214ac44e4a569831724a5698247d514552d46521af91943ced276b18251461a2725232ad306d64ad45af88cc94ad2ba2a4c54664a5698267dae7697a044ae92aea8a97836b15511cad32e69db02a4aa64a15a4cb4d5119b0b2a65a4b5490b9a2a923365b0b3161a8c81a9436113b54a3296c96434723228a652749512a8a9ca992b65a23e89cb53746e7e908b9b034558551524a9cb53712da2a9e89d1e4a22b254b51948496a3290dac92a5a8ca43479dadc132650d42ed52699f4ad1666d92892d24992e61a2665a8c8b4c9642db)) (br 34 (k 8 19 0xda87a262a983194d366b52c0c94952d4e50cd6a51392e1444d3b92a435d18a2659ac0cb486db5552baa8a5a4ca4b15089609374be925c932196958c23e8aa7bd145154746da65b98ab927e3de8ad7145a39c681b0c4cac2b4b349f8cb50ca29731f32a571392844e4a72ae49296acd066c956e69d146696a92e14a7af35d15f8fa3695db67240ca2a4a569329cc4c21b47a2a26c3147a2b2ec6ade7bb5c47d47a2a72c298aeb1424cb365a1615e68ac0c956d5a450d1f35d79a292ac2a4aad12ba2ce49cb3642173256150d4b4955b4b58c82d55f4506596f2530e8ac0a5b1312552752a2b02d73ae2bc5) (k 8 17 0x16d21c6b97e2bc7e5450f3b2270b092ea4916b972669d65551589b02b69554556d242a1604668fac0cb496233254e48ab048cab42b4713758f52b6b025c9157592166862c4cb93348aa42ebb591311989adb47af9193acb933616132bf43c3f16a3ea7c89a5a87a428ca2b5f2d6ae8fa5a9f64664b4722aaa881b4cc550d1992ece76930794664a60a0458d8144d3b92aaa495218a83c93a4cb365ab70d74ed1392a726095b23))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC6_2 : ClosedState 0 238 (0x3004000010000000000000000000000, 0x104004004100104101d4519400400000000000000000000000) :=
(br 202
(br 172
(br 144 (br 206 (k 6 12 0x23285986b55147504aa84592e50d2a6162165b953555d50dcb8955d4652d50db68c32d50d4cd6d8c9742e665c2eaaba85cc2e8a515338cadb61) (k 8 17 0x30749464464b9348722c93a3c8ca55d193ac349ba5686895d4d0b45cc38cd140543d2567515692b6a33150fb29d2a23ea3d25795292d434ea4927ea3a5e3ed0b95a268c861c1d1316b2b4668a4570a4ad1923315ba9ca4ceda2dcd31e45396aa95b519868492e5a52bd7332c93aad84a4a1ab682da296d4662a254792bab6b525ca9496a1a75248a48e687cfd334bc6196b453166b9478add48ab956d1f6a396a539870d19755b08844ac61c668a7dada72895d25198a86b9729bbec72a8ac386889cfd2b20e8c9f7334bc40d868b96b45119455865a9f77539499db469a564ad5e2d5963ed2bb9d5434d6d46586455f70db09740aa869d46523ea5a4895296da12b24c2c1d493155b4b6a330d15eb9d56c24352d51430d17859198a933b6933aa8c386d84bbb1)) (br 134 (k 7 13 0xfb22d521c9872d46442d198b987450a4cbca9293378ba2a5ac5aa2e618c32ecdc30e96aea2b2f8c8a5a8b194fe5645475a5430e327596dd44de2e95a2a1d66ba55151d65a490456da1cadc7599b0b1ca4aa2a50a6c42d2a8a9caa99690b2a4b757e8a25630e5f15614114f247a2b452569791eb5256329911757e8aa4ada4bd4943e32465495b67761) (br 140 (k 7 14 0x49d4742d374ad170f79b9835ee6693a574912b49ec260e149b8ad63583a48ada39754be3ea2a562b6675d292a3a3e99db42b692ae90b44d2a30430cba60d268a22e45aa4c3114ad52cb493a669782cea697bdd0b958939670f44db7150c181903a488b226996d95b3d) (k 8 16 0x2b48fa5791257610ad304d7999337da764fd4b2bec0a7eb5d84ad959538fd241432b2e51f4bd5a2b53247d2f60d443ed071d661c2c3a96f15a49074547550845d0b3a90b52d2495216a9bc82a616819ee7dc5ca294675c4c3cc7f3a1f71740d0b085d259d555513aa8a35ceb4ac7c7288b30e8a164414ac4c83a3e3ed1fa4c558222e8fb34eb35d071af1544c30c3985a2b492167da3e89a2a79568a98a195c2d032aaa2c7c4a9cb13455332d0aa40d131a4898d2994a92744d03a2951584ad13260ac2a4a7c8115a4c9495c553b0acc56932b0b6e2b3d))))
(br 140 (k 6 12 0x528ca61a2f2d48497a4240d0b4be7aae897d261a96dd48a97208a4acb54952ab451d3b5453d8a9474f52a992924cd2f8aabb6120640d176b9474bd17a79079d93d4ed2d45e2725) (br 150 (k 7 13 0xe547cfb8b8f22cab434cb7a2aa32528a2a3450b56d7292ac123e7ba2a1ef5f2667bb4d6d8b8b7544d35d525a38eb97860bae174924aaa8cd2b5ca0fb6d5152a9914544e4a44d325158224aba982d7a4aa44aa2a7283cc5d1f266f254aeb99) (br 144 (k 7 16 0x2770ba2a7ab6855296aa7288a913aaa8a690a4212ab9d54d8486a7b750d25eda55c903226a2aa6c22a6aa4ee7b2508fd153d5564ace95554a249e9454f5722aa5557ba28c64a4f56d509452c8aa8bd8c68b2544952cede45eda52a55515518de68bc9089d550d2e56db0e6475abb69) (k 8 16 0x97aa4b4d14216a5c1cfb9989d9d775584ad42e574966499aea11b5f26cb75ecd3a29134eeaa4bd47a893b20e89a1e8a86dc7ce34cd15a99038bd14898b936ca597d46d243d3326654d698aa2e87a0745196b9a7681d8444e5ea3d45524ac6368a95c5c58e6695a9f4729f2f20e7da3681cee9220763087a67a5b1d253b44c89a1f551a65cd55526f74528a89d46f3252367d94787a264c945546f21b7498acf408ba5a2aeab6942d8b3aae887a3e7d97b40d4592cec4974ac796db196134cc18ba8e85ccc69abe859b6a3cbc51d1f60947bacde924c9550d331459928c544a16b09334511fa2ada1f545c694592d259dbcb330d)))))
(br 208
(br 172 (br 82 (k 7 15 0x145434e52e8a7a2e998210fd733e81b61548328d2a93947924883de485d86ea3ed075450b47d5b2d2e43e91fae80fa691754239544b986ce4859f6839729cb522aad49e56d56c84ba8a9b09212555a628ad0b5baac2a9a2b0a5d4adb6a1b19) (br 58 (k 7 16 0x394b089ba277922791285617297958599baa2b2d2268392b8ad542c2e58a90744e5681cf489a3e81a0f391a647d17ba96a47d2b6c58a1a424672b0b165a1434c9a6aa4b6a254555715b15862b0d1723485cd5585d288aaaa492a8aaaea5ca2b1f4ed2d56b3a434e5556732124206a4c8bb752c3151338586975484c596a7b19) (k 8 20 0x30a99644266592e53256d55812ea585ca12a99aaa2b2d2aa644b98acf4266994b5752b62a9ec6496a32ce92d48d0f50d47b0c345565b392728cc848b986628a9103bc87f3ad33aa90d40f6a22693c5d03d2a544cd522ad142513245d534368a65226818cd4c9523ed2344d0d15ea9bc99d44caf664b22b59d20695a1a89a6722e596aa23958d554c5516724ac41e4e91a26e540e7a5a83ed332d89b2acd32fd1330e163ed672b23e6465aa2c5cb1b5250b22515234b6c30d2ea266c2d4b22e58a881a57455c56d25699c5430e2a2bceb4a98b0d4f6320cd8b8b94658745029d4af25cd54e5232aaadab5286a3a3315155256f28c972ad4e6425d))) (br 82 (k 8 19 0x555755b5692d2bad74a7a2645d53a2a7622f4f44d4520f3b13ba2b92b4aab215c95d44d6120e81d1481a26f325113d29076ee8ac2871d3d13514a2d4c8b9135163e59ae74720683cec89a8ad6b0a4493b5cc864b3911b4acafb5b2539676ce8e5496e62bac6985851f46698a0e9a45d50897e15450876696b254483942523e6696a62994910c5329847dae8d32dcc5a28c5c2ce429bc85e5916374a728e51868ac2ce45d9461f71a2353b255cc349295a2b45d675258b872c1d034368e4349f4ad030ca48b6ca10cd3152586a568ba2495394449424a9ca69286a898a729e6732d1615d65a1aaa42a521968ad676da0f727539d2cb4b50eb9ce161b19) (br 70 (k 7 16 0x61672bad14e521e41d0f668fa48890c3d072769792691c0c8196690f257213b91aa64edb649c0cfb44c90c1f5241d0f10fa1d4ed244ca2c3d07bcc942da5ba1699a2a42cc834ef24486d2cd14919c8628a2aecaf1f45112922144594ec95730d152b49431509d95e90c950d5c8b0c56db19) (k 8 19 0x4f48cc5521232ad30539083ced0f5c93b45d0f669196a626c0c942279d396aac696a16b3dbaadaa295121e7da265b2069dabea9a2f690b64f953b49ca8b93be4e9440ccba29ae9dcdcb4932b3373210db27d72a9a568ba6e5994590ea421f5355561a2a7b7992975674629a640d3b47e8a20669a8d33515213e9454894f5153b66c967213345555210e5a283ad4ada28f25a898ab9664074cd12922635b569575628ca7292a47d033168b39868cd055aa8550a4394945912a99a2945156db79145396f2a9083a2f255d59b399696d1f42568fa5e99d552151561d4aa4264a915491d4b222568ba4a6950da62a27ba91218adb444c6d92ada86ae6325d))))
(br 214
(br 172 (br 138 (k 7 15 0x2551757441f4aa8aba7508fa4ed34cd16539f68b986ad2d44daba579176ba2661842cb2751a5195ab0421669952596045a166a21d65a2549d2450d42c99a5696a1a2d8c91f5c942990912c8f28c82924e6b922fb2568b90793a5ac312b61c66ea164692a519608311666192259464a14c869265172a5215a97427a694b7b230e32508a10c9720957da327bb5c548f24cabc96a331330d8245) (br 140 (k 6 16 0xa4cb4da89de95696758d287b5608bac5264dab4a4cad49198220f3b96dd56d6142ea75254452a28fe15325291730cc5294bb0d16a6295b3d) (k 8 19 0x9ba5775674b503c99a548a4ba5d4b92925c942ad36249584ea0af2499a75586f20b4fa055a4972ad22885de47d10fa497222ab561528b09525d5ad54e50a985a4e91907555534cd2b4de2e818c5a4a260453ca2644d215254b616d4952c2c88d2e51caa916449e2e34d2747d0b7d83ac848152587752e92b41ca9a4f1722e85b0db50cd8b9875521681a9295d851324881a17492044ae0e89b14248322cb6a89a5495ac2e50e53ee2e8fa27556088b9530744c81a0ea8a5689b9495a062a63f754ccb4b691f32eaa26eb0b95755565b39099cae0e0b761c2d2344dca1a444cb2348f2c162cf43aa2e6196a25aa91a6c25d4cd394549872d2e8c56173a216489d4a939532314a5a88fb23f1754cc324296d1c8fa5b519c86296a2e456e468fb14eb75586930d))) (br 157 (k 7 17 0x86a3e899138d8d399c956d5549fa067dd75515a41b4b520f8d10d4896ba59292a7290743eea47d134aedaaece53d0fb44d0392b3a0b99296ab0c36ea4e6da2b4819f7255d4b5aead29ec84292a8e96da9ec6421a8da26a525555316c234dd1928b2608914c852c94952377539672206a5549758ccb460a424ccc30fb30edb9da4891ba9492464a569322b5258cad315) (br 133 (k 4 7 0x96a428abacb49528cc4c90a32b925acd) (br 145 (k 6 14 0x2ba90a5a9c9f49c939465a992a441a64a9caba90a3286a94304ada4b72cce0486db490af29ca331324a89a7ab6a4286ae4a4b329c93944d9996a42cd21a96a2aeb) (k 8 16 0x12d25b3919a89c94ad10d3edae4552d759550cb2545626b71752b5255ba044852d456c6437024b491665574ad1589915b6dac4351962d816bac67da1e8a93f25b1f2730f4de264fd0f455d6db24292a32206d73e9a9578d322a92b5d22125869f62b606d7528d75c86bc94b9c090d4ad2146d032bb0f6059a11947dae66a570d4f42a5af15b693946d0f4f49cc85157593f4dd2b4f515157a1953212e6abc662747272758eb35c96a4b135b892add0221a8cb02d758cfb43d152869bc4c8abadb643d5d45492a1a96a2b632bb8122a8cdb4c0c4e8f5f0a92c2baa925d304999695763575524bba2672cb55d9c9a55d49fa67554b6423ad6d18b138c84b53966862a874756c87add876327f13928eb5b59926569292b4b0e2b17)))))
(br 172
(br 82
(br 134 (k 7 17 0xb98bd15b53954f30cfb054cb56d728175532daab0a45ca72d4c3a2a92349456156d8cd8445cc3a2ada18a8cd14e55b555b08d457c4b16acf28e8a72aaab69232870a49069b68459258aa88321c83baaa729145548a796c4b50b44d254751747d50896d6cf751d6d316c2315b1174751f57339) (br 140 (k 7 17 0x526c2ece94c5243b1645bd71436ef2c8ab417d6a19e5fad4ba6187747d024a8dac856745c8be95914ac4532295b085d30cc8b8b616969215479134b93234956d1422fa51172ed1445e5b7554e74cee1442ec2486ea56db495a5e1870f44d5b5d) (k 8 18 0x41d134ac25781508cf57d543c895a3e39a492bb08b5548790e4b92a483ac3b10c32a60e7da17792d6ab7528a0935752555b0b8b850a1aa94545d0fa49555cab424e1656db426e067da1e50d2b858b956d7489a169398a3954925489a424a883e956da49134ad215247272d84ba5244ee1689d855221690b32526e24a90b40d525dba895c0cf71a525581635b1a4c1c54aba4f9ef0b1494090b4ab1a548a440c61c2e9254db445e9290d54dcb624120ec6a84909ee254e52a61689d849247d13544bcb2250b948ba26c8d74396f250a04bcac32107954d278bd255b2d13bb0b528f91faa9135b6ba0b6e96ba4aaeaa139450e75555865b39)))
(br 58
(br 134 (k 8 19 0x1221e8f25cb72deb0349173795543a2deb7251f537523f85646bac6aaa5ace5b11869c9725d1ae8992234d845b8bcd7c9b1d689c2cba8b4913965a9906696469105612492d23e4b23eb79c8ba48d1f10bd8b8ac0b732d23e5d25b61a4b148f89cb965a123d4dd44ce152d8ad4461b0a25a9d96eaba477523e95a8e97e142e71a4ef52b0b0b1525532091116b94c881575793ea2e61dd430e76b0b23151a845a2e24587750825c95e4c9223c84bb5186abcb4951b461b52c8c54bb19) (br 140 (k 6 13 0x1214ac65982ba9338522e42d156184da266924497dd489a55154c89995e61c0d1542d13608cb2555b5d1031863e8d3492ba592ba56a049515b214eeea3058b2d060902b53143581a922e95b3d) (br 144 (k 7 18 0x1569249177624ad1fd48fb7518da4ab42495a3e96b85272568669d689964a12e469087b35132c8d25ce75398f9174fd2b4bd4b4e5475785d12461942ada4834dd450ce402585391a43b551496a6eac2b945c8b98a92a35375255b95e58d6d485e946a22e85dd515248b59cd742e95a1f6cd2bd135d4b2349756d58d21642eeb792eac6d84920752a675cb2d) (k 8 16 0x27c174b31712f4cf4a0e8629db6c6d2040ea54aaac28a856d55a5c898a5e5811a58d26e89a56990af8ba2a898aa227a52498b6122662e75ca47d0b4ad132f250b147295b91456bb2d0fb8ba063ae1640c690752a42d6162923729a542cc31542a9e416481ba891dd74a492ea48d336374a352ea5ab222cb1a3c974c2b1a96a4695d8495ab62b4919d7282c9735d1b656983858ad4440d2b60881c9d2344dcaaa85a9645a9a4791b67292b611b6ad060b949536f4a998acf4aa92aba8c8ac2cec4dca47e0645e0f39))))
(br 46 (br 134 (k 7 16 0x35eea9cbed17057a42a9244d7baa727d152994642bd33451612f2b0c65395468a450488d65f99e6bde4c3152a9a3317a29944c8991c8bf44d5225a91e75754e6a2e5246979c96c5b996b8aaaa8a3ec915ad1735ceb1b1409223eb0eea2fc9733c96a5ec34cc545495e273b1458729731714af245539a788a545157d986c5) (br 140 (k 6 13 0x8b61a665ac84b354d2b0992d53381a2e9582aa2ac32eab545e426e46923d134a86bc5cc32debb91f3315bbab52d2dae93455b454c15587215268a8acb53d) (br 144 (k 7 19 0x166a13346d1f4a90523ee74ad0fb39256584558b84b9a65795587452c2650aa6b8daa2a5454aaa42c590e4a9cea72b51132bd865aa2eaab941af1730e8a4a95572e3442d03619f68b92a43d1740d6a328b9515cb7520e89af23e9524a87d1288a3282aaf2c3a291372cb445cf744c40af23e92b0b116aa32893c2ca944d395adb435df63e98641d1f8b88b987072d4fb0e56c58654ad67dc4ec21655b15) (k 8 16 0x1b4812a483a2e950f78ba0630c83c9d2b85a462fe26e51034a8cb751916a5615b5759f89987796c1d273ee2e11499352c8964aaada569326d204899322490b2ca56561f57515e590a59125e99ae7611132dec21f53345f232d5485996f611649d9262655f5572c547590b4a84a228ca728fb47c35df6839836d0489e65630e0f8d1875529ec3a2e35df64ad87752b62b491992a6da3965b5120642e5621672c1d378b917919338f917102c38992b47d8d6448bd8495a3f498ad146192748d1372999396aa4cc229614cb9461a6685cac619326bace2b3d11744dcb39)))) (k 8 16 0x455852e7555b53d152148cb2d434b0b6a9e9caaa9421b49e9cba52aa96aa62a256c6a6ebcd152d5b61a4347d5145f91eb52563299302b09456661ac6aba6292b43692b69572bc9d254999e9454556d28a9e92a8aa64c58c8194f24ad150d5556d908d4aa94323eb734c4ab161a9e836a2e28cf23eb155596ce4645495858a5268aaa81a63eb9b035518749322a4ac24e96f2d8a8b52269531489e1461c556d2daaecb63255672c1020e24a1e8bd55d66bd252a1946da29ca1b572292e513345968e55567a07a8126632ad))))
(br 82
(br 134 (br 146 (k 7 13 0x2bb53554bdd14a2aa689d44a2a5aa9861512af2851f4b68e1ee83e34d8d74a9a9e46e7677391856d68ab0aaa4896a9d94751551555b5614f2ceea4b1b024e52fa791b4ce76e29514e5c51a56a58e5a57d51a2aab492a2116d325cbba28c20d3229e4a10e4411f46918a61ae85bb0a1d235515553ab9) (br 176 (k 7 20 0x694e5514c6ada44d171ef214cd6d4b74a5a92d5b5ca4ad33a292f4b70b390a444d2f48f4a139d2e34ba969135b6424cc99a5e8bce68a4b70a6919a4884b491d299a5a93345e8b8d67497a8f859c985dca25a96655515d12f9dce74a72b0aaa9334e68a315399685228b396758528b2d55513791a5579269da9225e4cc8b5ae77a596b0b19) (k 8 22 0xa193b5b91a4cd1fb698b4946472916a7987516d4968b9d3e3ea48c5465c65255799848850db48198779aee9450a07bd2f29d33435cebd2cb45256e53d1362e343adb645b1ab52ba40f7a3c93a6688b5ab1bb512d244cd449425aaf25ca33852dac2a5ae55168e4b55d23e90a5ba52d4a3b1bb525ae526690d16be55c90c0d492c72d1d6b1a26a7e14e5516a60971f54746d219991348586459f647c89a3eb933aa1646bac690744cf796e948c96e4db1ab523e89aae90a5ae524295d167628a2874ad365d4732e4a93ec534ab1a7672a5aa2d7ca7a771997ce555))) (br 140 (k 6 15 0x81a767ba27a503af4ac58eb45aa3039c854e9ebbce563878c524d2d8995b5d20696a777511328f2dd2db425672bae146b9035269e2bd2d89a7725) (br 150 (k 7 20 0x8fa7691a368b9f6ad44c818fb6d9458b943225456158d90c94514f73ae2e8d8e389d848ba0e40c3ed47d2c5c4d3141fd8518c96f20fe45eae519944d2441241c45f4b79c88bc9f4910c88255c7f3ad423ac44cfeab9d645349031f717448899fca3728eb4ace491aa6514eb8f8308ef078ba365b5f74912f51e4a8da2e7d89d955a2c948da2761bcb32a9) (k 8 15 0xeb44cbca77456358528accdd5695b443d1322779b0ad35d0c272aaa45d135d5552f2b0d14f21868ba274544ad2ad28a35cc5898d7498a2c4d0734e762a299d153b818519434f44c999f73b5855513e5197641da74511f4ee8ab0aaa55643c95c8a294690a7648c4c90c1c8f91fa2c5c5ed5325ea9d468a287454eebb03bc9034851b3ed1321e8f9f689cbc4bd637b8549731fa29c7172aa7dceed247d2f4ec514d74ed5281a570746c81a371728697917a2c3cfba4c945df4a51cbdde68a72aeac29a5584b9516da5151314f8fadea491f71c5ca4a07532e69f9136d9665163ea4d1c3dd4f819f683cee4b39))))
(br 70
(br 138 (k 6 15 0x51575494b6d44a28fb29d254cd5f24a99d1d176b93b2bd3627b4712c812dd87492c29909154aea4cda49ea439925eaea4a4cac2495612eac6b0b4948adb19) (br 140 (k 5 9 0x2e6735d4f430c8bb5d3b44d2253d134ed73252556d) (br 144 (k 7 21 0x8a3104d2a9e42a8e465224a3a3e4f71a4f762dcce4a90d330d7244ab403ec35039da275d4f5722cf8d6c5a523e392f6a1de561a28a1abe48d1792091aeae4bdabf456753dd482dc3924ebab9179a2e959d4f4b2514a2de46d9038d4f59d44889a778d6e49d922a2e959d9c881ceed244d6954c949c8b91955a28a69953474be4b85276c0892986b94e68b751529515ab6a7224d1f4e4f2ccad2e5) (k 8 17 0x18a729e48ba6697a656112e57ae5750fa514e53c8b25cd2446d3fbd913879034ee66488914cec22a69f9666dc7c86a7e47e2e435b6af21a59a0f3b276a9a4703a29b921a6da2e5bd3381d1497d4792335132c689d848faa697865a3f5150e1e4bd534fe0e47e2f451455861a8d9f683ceef226687a7f4f62d8110f5ee7ea990d99d8c1ae6b154812b646a98e3314c38bd145159d868b74ce0e7dcee9224581097a46af83a2e87d153b0d73dd966056f135490336ca4a569b8f747e8b1720f3b17243db72fb4c94368b9ae9224ed534bd2ba291f4ad534bc9dc2861ba88fa564493345329455d47d4a861905ca1b5692573343c8f8e54ae0e81a1e89d144cd47a29f481966b5a2ea994544e465250da3a443960e87949675738bb364b392a66d89cc8d534ee067d89c972db4ae26276a9c0e0f3d))))
(br 46
(br 140 (k 6 13 0x27a4f44ef4a96a7b499292a4f56abaa442c69dc969252521869b59eea405b57d3d3b0db1392a1ab9099a5a61e74995851315b514853d8ab8b6d) (br 138 (k 8 16 0x1ae43d21579d689d55752aa899232520e8fa265a8b345d7b34e4b4528a4956d6762675d447ba0e4ed5ea29222a47f2dcb9b155f0915b5526da1b4745cb36b90d4f5074add625b0d395174ad864cd2b2669ea8a8da9e9da56c33ae1749113aaac29287d516a29914f4cd2d30cebb6831304d33e897a67555852d54e64085d565699a5fa925f254853d3492125f9d33b810add4c9492aea9ed24392a4aa42d22a88959668baa7252b68b69) (br 150 (k 8 18 0x44ec2cd1ca4844539455b090b20743d891747d5b450d350e8aa8a7aceba32525451d1742e8a28ae51559b55182cedb48ba4aaa92a5908bd15862dd7545c8bd159a57d432ddae2162ad1495b6861a2f455d48ba55d74933a1ae8995f452068badadeb348a4888688b4532913116aa2373b45d1351491729451f4e54aa6444d1740d0ba288ba4b4548adaa4aa430dca75889b03554aaeb9912545c555d59adeadb39) (br 134 (k 8 23 0x2fe34f7222e943992b62494c3ba92562d1422e999e4b1aa6a8c94a88642907d2464a3925e998792464ae6964a88c45ba17c51a685ec4544f23e922b9216a8a668acede44c9736d24ab6834e8aa8c96f3550d33150b2668a21662d14a2a271ace9a5aad84c089daeacd715812e58a30dca4cd1b5464a4dd1f1b72f15140ae723a2897abea8a17453ad3baa91f51555b6d242f34592b3ab68cd516c321664978d35e5c9715b1113a38f741e76e2b3434e768bed64a3063d9a725d28a39132524acd266ea27679545c55d4ca335757292a3e8b5aa6a3c95225ec90a668fd7d2f54cafd1c478f24ab168a57d473143099e7da56db39) (k 8 20 0xfb9fa57131332abac5c91730cb5bcd14898a9c0d171771343e8a1a7a55d6c244d4f5d53b2269dd54a39214ae0e7ba2e87d145cd475244c7da0f3b31bb50e5839ee8fa2e819836290345da6a1d1440f4a69b1b5115345e8a50d511ee269dd559dbc9134cd2f4ec2dd534ee3e99d1551b494546c57d7b54646b59b7033ec5175e3d9230f05e60d2b22c1e932533a5aac36d28a2cada0d375b48c31957243d072470321e7da0f4920e97da4a2848e3572d4de64b3d1865a834c91d28913690745d4f44dca276d3e693be48d762c7dcec519231374441e7689b95c9bc836b3ec5b5d4f44f8a53d5316e7dcef62243a51b4ceb976a34cc55471a247033ed0fbaae457b3a4990fa4a7645d0fbab3447ce330e2e9daa6a38d33160e3161e89d164a113a2a0725293534be7a516db39)))))
(br 145 (k 6 12 0x4956d515214b549292908d4b6a4296ce496ab4c119a3364a28725485199c8cb2e4d3335324e5824655b771854f7521ae89c94c12b539a29195c99b2f) (br 151 (k 5 8 0x66c94c12b48aa325251992a726095b47145929d66695a81) (br 169 (k 8 15 0x11f45492a2b8d23f3d4cc8ca4a9ea3e8aefc4958a455522bda68c95c4951569ada4958a4b5522b6162e56d2b63255496a32992872517266a8b393048cab49619b254e4c12b49c982692323ad529913246543929459c9824655a232991992c061545092ac525aa95b5190a856ae496b35455b4734724a60889c95154852da29492a53d48519b688fa9325485195c8a92b499c092d66adc1af451f4cd929154b58281) (k 8 19 0x7bb4c92a92c52a5194546ba2635cc55c9d64b5336691561adc47e4a90a5a8ca2b6b19a60a042e4d350cd4aa4aad264a0ebb6b0a3ec7d3346c5274ac6b0a66c94b6d14d39c92b9e9612b4d32a6425b4eb272cd5165a4946153dd4b02619d74966569265618a96d44c92ae6334716744e3e7b9c68a93338d1530d6e1d71f38d33454c3c7933456d6335024956952499a3692ce53d2722e55ab0c852d45489c645252d40cfe69a3219ac0a272562896c35213956e51502c3a3d7c8aa32465324655a4b5830b)))))))))))
private theorem closedC6 : ClosedState 0 238 (0x3004000010000000000000000000000, 0x4004004100104101d4519400400000000000000000000000) :=
  (br 196 closedC6_1 closedC6_2)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,false),(107,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,false),(146,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,false),(178,false),(190,false)]) closedC6 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2.result

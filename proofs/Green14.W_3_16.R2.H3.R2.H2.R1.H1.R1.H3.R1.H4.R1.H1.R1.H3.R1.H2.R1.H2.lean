import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H2.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2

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
private theorem closedC1_1 : ClosedState 0 238 (0x203005000000000000000000000000000, 0x101d4408000000000000000000000000000) :=
(br 142
(br 107 (k 8 17 0x9b2c4a313651ad450936569214c53526d4a4946f45d414992545d62b3037a46994855a5493d334873dd6a4683fa05211b4a92d562cb14f495354854a4ca822b33549d1950d215a89914a4ca3eb354893a86b5668b32849f29ca96591a25692c8d5929562cf1252a56247b4c4d48b4f845a7cd33a89f4689f23c54cfd5745d26233710b37b90e51aa451cd521529711b52158ae4a8a7e514b54d67a2a32b56ebeb393daa85aa6b3d27b55938792c4b7ab2c2a6b3da7a2e1bc9acfc9fd7d671472745e4a294b12d63222f35284a548662c3) (br 123 (k 7 15 0xb55049aaf2a0c94a0c7c5a92234cf5310b52ea464f9262a54a58ae49926a5054f9583348cab25e3e2e67abd04da64a155823d3250aad9a26d6a3e8b529c5a942ab4395a2ac7d4688156562cb4ec2b5563e90e11e90952a524d725894f26d2b5eb4c9ea628c8a8c949ad05339584c54aaca6ab3a7893c653124d1e2c596cf) (br 103 (k 8 14 0x24e9eacc49d514d67aaab2d5b0d337a46aca6a1529ad453914b6992d3ca8a8212c48974934d67b4309a97b4f47885d9c5497b4f4d49ad5d6626a5e9474f30cb3538a965cc4598ee539962aebbaccb3a3ccb29e9e93c644c9623a97a1a28ca7ab5494ac9129ea33452e94528aaad649617687244cd378b529cb31ccbd2e4cd9a85ad9c65d5c45af6a791868c2c98a2c98aed4b1f0c328c93b38d130d3324c77ab91f4b92f47d215385ad6430a9466cd64f2b) (k 8 14 0xb32e458b2c21d2ed38b5ab8a9bbaec52b4c6586fb3858cf47928e9e53cd332e3230e69a7c8d9fd4f958812947fa193d172265968716a52ac4a38f892b2d4328654951659a71f97a9c9309c9734b484b12f566668978a647c7cb329d76232a76188cadea725e58c7da62634f56c56c6b29c5322576334b1599a71f2968fc653f170872f5762ee2e9388f162b34b92725d362ec977588f26c4ca2eb317aeb4f9214f4bd2e44391a4795a5eaed4e2b4b52345393eb165853a2f4b57d274fc4653153d9c21d3d49d1e4d94b2c54f4f0b153d4e4ba628cb2d870f))))
(br 146
(br 154 (k 8 21 0x1a667946b92ec5cad4ab0f743cf6978d7618792a53ea50791949d2254a6691433d7252cf748a621844d8ee2aa5e6188aa1244790f248986b30ea3ca7ca9528e44bd4a136b92d4508971dcf24e8c248a9442186629e4b92445c93a314ab2ed4a46cf75a9d473a10cf5c9962accb4856a27cb554d2f52944176a1244726296a34c910c2598ca3c952488e54a0b54fa5ea52897435ccf5c96b4107491ed743d72449224d92e629a6659265d9567b93966589464619a65dc844c5216b94f4c54e87d2d2f3342acb36296af7529a48b9ee6794f334cb126c56b93f53d2f43cadad3176188fa9ca7c5c65b5dd635c5ab2c27b734de4275a2ec3196289525ab3e4e49d3f3de768110f6195249a861c4eb30ca526d662d2cd25781505392956a99) (br 160 (k 6 13 0xb333ccd2d4c3152485492a6d6335262a646b10aabdd1b2f29d186658c630b336b1625a9337d938b1a88b12ecaba18c341cbb4d875aed5281) (br 166 (k 8 15 0x35cb32a4244790fa3cd15ae66c8c69a4c3c8b330ca2284a90aa549a291119ae97da4a4279292b49a29098461a27125a444c8444b4742292909e490984c6a327d58a94344a2d0893d24592a5625d24249a4626e95a8ac8d74d12a49dab6cc9eec8a67210c3c58a65de05690f72a69e68cc54a690ba919192853b4c45dc843a521c48c4ad45558d24d1529d46b9224da9ea2a762568cb5d6a1f43b45d865d8552d59a1eeb34bccd25ca32acb12d459b4456d51299374bd17c5942c30a1589865ab3c4652183a1e67aed4a81) (k 7 15 0x549745dd812e5ae9d99b2324c545ae74a8659a464e5312628ca73172c6a7a63531d6b4af298cbd3bae82c672d0b22bcad2a8d746258d2745c3160579544a8c8d2fcc8b52c4b343ccf2ed5224e9dacceb136c32ac83986d3688a34bc41e4697e244eca9ba93bae96a66ac692a524e6199a1a2c32d4b32a54a99))))
(br 140 (br 154 (k 7 14 0x17269aeb4513eeb14f3109f3ad762ce62698d330ca6bae4212e5396ac32f4d374853b0ceb34e97171215297a4f57625c9b29d7f53d8616ac365c3ca2a766866261b3c5a9665c9862bf174dd4f1169ddbc45b538351d33a587530e4230ca92d49374a7ad719e69858d4a3a8a546b14cb2cdae14d35d4a4687555b14cb33e62f7) (br 94 (k 7 15 0x13119e8f8b152da64dd1fb1aa214ea52e49b33dee2949b30c9c8b956df742544f758f2b451275f68a90e2498972619652b72b3d067976399a6a8d156353d4a9d88bacca72acd3938a7bdd072aca72ed3653c9f1274793e53c1c58c3c52aca3a96acf24f1761d3433d8633e7771) (k 8 19 0x53a7cbb2ad8a4e952569216155d0bb4093ab51d5634d2545158a186652d495588eb6509c9a5896296245d766789cac589a48b33acab34cc36899d214e9548a2aa3374cca295175ac7391d24e4e934cc6ba53c6f29ca929e93a8ab526e53ceb58d454c52bae9995750251d0b56e9221f4742e42c313153d374ed2745ca75995a7595661b444854b2c586689565495ad3087ba4a316630bdeba4ad276b53b40952a4b143ad434ee0e5994e8b99ebba68b29a3394844dd1b33d434852b53dae486da29f3748d2150d2b75ac651d4f4dd0f41cd19dd36e2a5))) (br 154 (k 8 18 0xaea825862e205aea389f35eb67bcdcab19e5b59d555121d6bb334d317269b5ee62948dc2c7c758a1a68e2748c3468b95ecf426c93142cf5c98a65895186a125ca31949b5d95629c879d6c317655c5c538c22e4421ae673ad87a122e5117661d051a17629d175ca34b316691254558b932cea9d2a4d234c53bac8ba449594ec326d7a30da556425ccf3c95242c9d30cbd29e4daecb33496b21687d3ca78ef172899b1766bc5d433425117261d646193e1a4614a9244245cab35cc33a97330d2b1a124b034f2edd423e879874f29e5dbaec446d23b990f48e9e95d346b8b96997645d86e95282ae2e29e1ec32a452917295862749565acc2cd4a489d64daf53331) (br 144 (k 8 15 0x1869d5142764e85ad475aa45f54d4ecfa6695a103450c383d3493cf56a32a2ea83454f4ca11ed749ceb4f52ab10acb12bedd5952d45ad35627523e25495a3f45a08cd21475a6a34516722eaea2f3756142ed4e6196a68e245d4e47b93e5a9875e56bba8a934c42187752485994e85d8a73555b426ca3b4d0b50c61a622e492755c6ea26c61b06d310b629cd76b234cbb176698d36d56d58893ccd870720e6b9ee97cac6799a549565697731a6a9419f4d04b54c9f23da629d6667d154a3dccf9d8d333e4e29c5068aaea7acf2ac8fa2e67b4d7224e69c1c87cc487a4f3716aa2cf586152a741c53a0e7f11a8593693b0e4590b3ca5dd6bd) (k 8 18 0x25ea594668abaa4d14a89d4952bac515246e83650a93469a45d2b47eba5155d2a4d1256549a34d348549a2344d34d5575a30ccd2460d323b2d75452577214d2e69e569a7174ad1f0cfa6b44a922e93a57421d35d1a25492ba11d234d0f42c9b4aca90f759b469a69ca80e9a24a9531749d1b47c8b99e6ba1687a4e8daaa1ef5d2a4d1a69441d27b99b1747eba4aee6fa136bb2e4c322e87ce448d8aa1a164d90b30e564923e87ba448e9e54936959a34d07753e2e91d94959ae5d52f4e63f55aca94a0996669862aa9eacccd2568bb0eb2990b329d418f8b323ca753429e5f458b84bacceb166a725e4db0e1e24ea392e53a949130d9ebd))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x2003005000000000000000000000000000, 0x103d4408000000000000000000000000000) :=
(br 103
(br 152 (k 8 19 0x4d47da3f21142d109f9a91d1de4229ab2a954105daccd452c75a2b928c10b55475455954a9aa82144695051a53529474a526d76a929aa0a528e95250b2c990a563d7b575a2a4825d4a4cd65439aa5629535476423b9214ad16c30a7a1e93d34a6a4f2d085584e9acd54a6aba96e554529b7d24ea4a37650ca9589574ca54a4fd0f46d1f2373749c535a2f79aa8227e95aa4c34d52129ad15063a24e6746c26ca6a292abda36a5a2c3464e8da8c9a935216b2f74cacc8fa3a14f45a94a14754126a8e9369959822d06a510e4cacc9b2eca31e452a345354a46a14a10aa428f2b9688598d347a95271cc35a868f966b932d52b7121ba819c8f529a449d4ba1a68a4976a509c74a5e53b2a820a24ba4ea5506fa5d545685650a37d2e843ece9399d37132a950e6a13352ba52128c90a6d6ebd) (br 142 (k 7 16 0x464b54cd4126446e9ea084cd3d955066ab30c347d41264b5465339aa7c47e6abd0a7a825ae5c2b114294b74d69e5a986a0acc2e94a9f2f66e504b524e69d3c898fcfc49d294b53b5045667e96a4f3753d0e23737518b34a69613f4ceb33752e8659d0f4cc4b66b4b8cb452116616a54ccc36b0a54d3d41346b234cf79a85497a9ad3d21153333454b2b) (br 140 (k 6 12 0x1332ba3e96a99ea445a665a8854a0872ed4a8b1bc7d48845a66a54dd144d66e4dd292cd2b4d69e90b0c4852b61af212ba6a5252d211766aa52e56a4d52d68a673b) (br 138 (k 5 7 0x3ed074ac53df655e564852b83b0c4d5f697a0e95ae44860e265352f65727) (br 150 (k 6 12 0x4ec9dc1d3746c2f54b2b244266a2a872183a6e4dd3f95a36c32527d8b130e564849583b347d85d2659b1f1a2a98d195a82a49413463e2de0f27) (k 8 17 0x20f450fba193f4beaaa4a0e266a2c1cb39392751452cee574d0b71756230cb72e57b712562e6eace866952fbb08e23ec52b0cb5a28baa96da2965ab0d453359d1c6ba25ea555c93a8aa1c1c554f752cac5a8e281a6d6495a8ab2aba3a499292959d3550b56a58dc490a484b32ddd21eeb32dd334552a9a16a28d3f2b14a5a90faa8a5234b1a2c849baae87a36b314ab289ba94a11c499aa89ba9555aeb458624230da30715568a929fcdd1f9394d514ae96a8fcfd4341c50e0e59a3f2128a4a8955a8a359cad9b29129b5890b0ccd19b7b058a5721669dd0249cb93356eacd0412bd4d154a16b1f3a49b93852d64a34ac5291ae96193747d2b6686199aa2a76ada5efb49c3a5723a59b1f90cd491))))))
(br 123
(br 105 (k 5 8 0x4c458973371ac5ba0c5e9625ccaca79225cc1c48a3acb) (k 8 22 0x131514bd2e4cd17a45808b47a95416897266cc51d41d3c8c9a2116d198a6c478de4b5271371d4c67ea7c4ca4a4219a89b46528cc1c0fea7a1e9f89fddd4745d1e0a27f4650ea50a12154ab708726e6a9688a42a666212952cb5412049989895c7495d3c2965a9592b8c89723e4313243275e91714f5bd3f43d4b29504296533514b1d04893a42b448b52cc49726e52a3a1a24aa9662872dc528a58eac59a4853714b2b4644754aa0a8b315c8879163ea95412f58ab31214660e4dd3f52c2824cca66e90868a9499988974de572712751531474c52e66ea4a328726d669f1728993609f98a26a52643f92e4793ebd13eb723298ae4c559a5ea32425e9364ad31172528ce4892e3f93f171225c87f23c91294a18990e8b19a4398a5cad5664caac949629a87d9084ca6c911f4b7548c51f4b512299598752048d16642a65a2cb))
(br 131
(br 140 (k 5 10 0x25a908bbaa2c397a9e9dd3496abaa8a9b710d1255495294530d134ed2f4b57b651138b9a329) (br 138 (k 6 15 0x5891a4c91630e524acfd531d62be97ac5865cc8425c9b264a328e77619d62e4eb699c63f93e49d2d5baf44b5295d98a698b12248d264bd27c94932a1618c338d225cc5c25ec35891a5ea523f9a72b) (br 144 (k 8 18 0x9f7daf2ae9298b96abb14d5654a4cd295b94d469452d562cd1592bf414a57651c4ca2c9c529455bae45e94150d274cd7225317505333457629668aed46eb1164bd274ad333122aab33f4f84bab33f27d6e664e925f834792f50c294b5a6cfc27d4b4594ae20216954aba8eb4d5157146840ad48d344b9a0945073a68ba811b4a0a568b5884dcfc4dcbc23a2e8f08e7714d525275154a9f5eb0c6693f4bd2761b8c7591e68847bad6e5d90e9395511e5ba945291eced15862944391f455cb4c89986cb) (k 8 18 0x951452562e95ac43accd314e334cb76557f8b95d9f899adda230e56a51615262e13e9f962c332e574d0a5254bb68d9449eca44c9f4aee2a4af45d99632c4ed7666a4e7595d1ac7921d2f4b545619c665a7c13e9695aa533576759c669a567e13e89aecd3176c31465d9525696a8f1864fd2d66a26b7688eb13775aecd114d2b576cd44caeaae9689f55e8ac338c61b4e2e30d3328c7f34e57290992f52ba292ab298a1d29792b3f29ea2a2717226d14ae5341))))
(br 91
(br 143 (k 7 15 0x34459ca3689971d31428eae28ec64867e3464f1324ea2890d756d516628c868d6589969621328716a4ca8ca2a4f2122ee99a8aacc527263354652d5e8bd34cb397a899a6d18ea942266a5a91622e4212e51a2d660caa1a76a0a631d27f294855d14b2d28298cd5a24dc970eebb8bb348ea8aa494f9a8c28ca4253ef228a989468da2c61a0852c75214643c946c48e266cd5a24fe2eb9) (br 135 (k 7 12 0x4848da4e8ba8e52c39976e93369e335214d8b326eb6334b33a4a9485973105497a9ac7468c84909d25999b1798d0c4c69ebfab6a19d24d9623ad312cd5b909971911749e9a2cc66987172a4d15565252c939738346d7529a98b366a166549a33f2f43b966614b594a6317116598d64dd4c5d50e3c99b358e95d1dc6b474b13a63337) (br 147 (k 7 17 0x13e28efe658bfb2e7f310872f45eba4529322c97ab317a9b152cb98a3b4f1675654ba79219fb8c1a3299f97aa9a9209b948a622a7c4fa65412d428ccd98b44a92f66a153355268a0b11a2cd3a6d6a5cfc1376b5ceb2b4cd49f9a7538e8d154d4930e5b370a0cb42f561aac845497b159fa9f13) (k 8 17 0x149344b325cdba668d92f171d65d8968bd2ce9737bfaf66997f34eee8d9fc5fc278ff4b34e6e9f1454cd1746c23ce3a5a8a99c748ea76309472d9bdbc9b82f4b3bfcdcfe13b948cb26e3b374fd5c4a696ab9d669a2a8da625254d0b338e9735505454cd3144d1b0719674b9ac745d49da59a68dc5d539bd3c419962668dc5d1eb7a9f47131a788323e8671812ead38ecb5d17a52cb4656625ac74a1ab298ac296c862644d555651b1772f4bc9a25adc6aaa28b2996a7acc65aa4bfaa65c9a6d129e9fac95922e59b35133a6825dd75596631d1d2668a7dad9354d5b29f4b334a7ba63a52e373528a98959625794c63a2b31730cd189cb44c91a3a9a254874b0ccd3aca99a90a137352a4d15296a2cc9f26ce3628a59631d53cebc2ca66f3f))))
(br 135 (br 79 (k 8 19 0x1bc9c62962870f29091f49d3548531669365e9fc10e9deac8649d3bc999c66a5c4c4e9598a7d9d574d83889b1259a589d223d713c9171d4bc4dca4a8c666e62db326a8ca9298d3d3b8f88b92f317daec1bc972d63e4d84c973311a2568ef1f0b59aa76989731959bac43b1645c67a7936e309b3369e29ea5cc5c621c8d23ab923a5ea93279b94b10e3ca5f2914b4feaaa4c84a7a97157db0c98a3258a3a2ec992b4b14d88faecc52b4b166986cb) (k 7 15 0x10ea514a8ea4ebd08b52926c504f5292658ae48e972bb10e5da4e9b09b5e99a254b32f53b5d44311f8ea629da2d515da5c529a25c932588935d85aaf4b92ed2eeb38c599425d97a8c8bd9785293b1751d279088ba2cd1358fb49c94cdd622cc8b5c434b3ab88e38cc848cac498b344dcbd2e25cde2c57716297cdd271665ea5cfe0994b962b3484d122d0ec3132588b334586cb)) (br 139 (br 141 (k 0 0 0x0) (br 71 (k 6 11 0x2e51d13f8fbad7699a4e9f2744fe628ca6ead8bb7d93f4dd1927e93c4d434bb0c759763acbb4bacc25d866898ae3) (br 67 (k 5 12 0xb323e9ba9ea19f6cd2e4c503f92efb4c5194dd3ec30689123bbecb34faec30d274bb8c27df6d3) (k 8 20 0x227af1a64489f370bd699c62b4894657644cb559c7c619f634cd72f0b11a62252ec32ac68912a7aedf6358a7a3e8cbacbb599c69f10662849956bd2e4c569808552b4d3e55bed136185ca5c5b1cd277191947c8f92db793a4b4b92764e584ad9fa5c5ae7e8b5997c17c890bf5f4bd867195647da65d91f2ec5da4eb30299a24e8d644a9586629525a95649d665dbece34f99c3acb925d6662859a5dc61669f5d89f699bc03f89a6f3f619d66993f49ceb599375d8b33acd3378d32ece32ce3e26ec323289a6ebb9784bc9d2b4dcb18e662e6e30df6bb0e961b4c4fd4f93a965dacce30d1a7ebb2ccd38fbad3e77127599d6262599f6a4ab6a1a6f3f27f6f49ceb6189fa6e7d9dcb35d8bd2eda61f6bb34c53d379fa9669976c362c731f72723234cbb8fbad3e7f)))) (k 7 14 0x372cceb34c69cfc294cd5d9a675a429f99c571875d996598c3956bb22e7e2cdd68710eb19965d9a61ddd623b3b1ccebdb93b27643cff2e9716a32cd38e8cb196bb2cd9a2d4b12f459aecd3758bb3ad73570bb1773f438e69dcdc5a93523a96b44bd2e4c5598bd2c5a64b51d0995598a54cd59727)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 0 238 (0x803005000000000000000000000000000, 0x123d4408000000000000000000000000000) :=
(br 148
(br 104 (k 7 13 0x679f72729c5ab2c43af6c5ab61968762d7b28e4e2b24f946a59dadc43d6f1303aa64ad2764593ea528c8ba356e71b346699ebb1764c94a69bac4689688e2ac9c8d14689c6447906d352913484a30ee89946a52856e484a353976c3) (br 139 (k 7 15 0x56a94b114b214be8a516b2bb176b70af21d765158ad31263a56e4dd762dda6eb1454852d495767196f130952a52312d263d93e9993356cb9bad6e2a48722c75adda6d708f5289634ceed0afaac889d75215255b5b890cfd2f3184e9428b2c88f4bcda4fc53cbc759f6459768f408c5464909d2b74fb0c1235da7cd72bd8a14f75a66579768f08b2147f4f8814e95ec52b56e15e2da464ad1686cd) (br 144 (br 84 (k 5 7 0x43adcb514dc88e26914d579d689a342347da68ba42a94514baaaa9ab1) (br 79 (k 6 11 0x19a759ae6196dd2b2e48d37c4a6c22ac32d5419f94e99a465666eb70a52d4472bd861fd9e4cd9b27) (br 74 (k 5 11 0x2c4a335d2713958b2cad046bed955ad4a589d689aeccd136b5) (br 59 (k 5 10 0xa1274b11234da2c711fc30d4a3aa2b89266a094e61adcd316327) (k 8 18 0xb50bab128a8a96b3f1625acac186a548d36334c3a189d29cad0a7a991a61a94b15b8eb35cc369a2c2c4754d85296a691e4b15b8e235cc3698a70471cd86a52ec5bad41d4b55169aceb522eac50227091d254a284eac896aa2857976a53349d2d5d238915ce8a12c672310af2ec45b0c7b4bd4a428811a59a29274a9515468a7294b52bd3a5688a8a52d69ace8ba56d25623b19e2ecad2bda63891a29cb1939144093630c3a5271cd865b96a81528b5428816691a16a814e95a29ace8bb492b5395893c5b8e2469a62aa3aa74215863356e49ad40feb55169ab140964096c32eccd5283d9d2a53a8ca16e61a94ad2c68a2b50a8a85346239a9430d4a50a82b707361a9ccb14a30c7d33542bb292a0806a467ba94350847516545a68bab14098c5555d2056a2d48d2c62a4295a6d))))) (k 8 18 0x2dceb26cbb0d72be4aa6ac405b3e9dc511545d194955d9ae698cf5a90a2c49f174855ba945690aa6a3462aa235d6e53cb6d24a8adb5d18b3d878b73159754541928c38a8eb30c5b986cb938d714da4925c88b2b15642964aa4cbcf75485799a529aec508165c9c4c94aa94acfc49943102468a14cd4ac52c5ae538899eebdaa48fdb4b9a6e91d442bd334fb15964556d2a55715258a4af74cd9e314cf6984d9a72544d872b))))
(br 146
(k 8 17 0x27d19544a9344a4aa2510f727e424847d0849154828a249168e2422e425451968e8495a2e24ea2a7c8b9089194a7d27552b118b2ec99a7e428b86b59d4f60cf71765cc85522dcb930da245c5871aaac8459588c492752c84d18cad26914a58ceb49e423ad4f8b8c3689d40fb2746545909495a551959528b8a29d65156e3de4f214ad172a4d11528bde42ee428b9a3193142265668d454a8108b908a396f3f2f3215255234c9f2a4b78b8b12242c47e5d96e44aa45a95258c84e09132b1ae61c5c2a56e3ad275ad24d1408b74ad211a717186659465d8fa4488badc7f5a92262a04d13a8659a6a92048922d2b45c5bb4533410a7add1934d498b95d24444d779cac3172768bd254a45d49a09412955d545322761a72f44d862dce3668b733ca73ad6a5685ba3d72a5505a365)
(br 140
(br 94 (k 8 21 0x16e5dab4ceb1abcce4e915dbca42cca934d13929ec2a8b4dae9458b8a2d36a68aa426929accb629096563672514b0a72b4d9515348e42ba8ade54925a89e6581b29614e53d4552d226b6d75213494966468a42691cf1430e2ea996a3a85cc5d53b2ac493ada4b5215a68a9da044e4e94beba4e6a64cce94bd2d8b96d26ea9d1527a6ee49692d9d85e6ba58ce52d89eb413b516a72748e9ab0899d162e534a6d4e7296a2a90e848ba5aceac2a492728a93cb53d4ee9b951534ed27a2a2a45d3b9686d69ea5187952e56d26ea9d145ba97274ee9b892724e53d4bd5e4f5334bd365154d485394f52f5c890a7a58ce490a2f3322b2f618a3a47394bd154f62609b61ded8b5ae4e27ac353cd129b499ddf44f5154b54d5b586315723452d9d8968fb5d53cc33462771) (k 7 16 0x3a92d27c772a4a3a2d4b21085229753a89db3ca73ace32b49dadc1accf51d4690b0d4ad1074dbce35e6729ba5a53e5e35d4f3a8eb30cd740c5c96850d9d5398721a689544cd730aca8a5ba8ea5ad362eb107568844c874bc9faece53325f2d51453d274ee9aa88aea2eb72b4b530e8a146a1a26c32b65ad10af2b68a68a554a1896892ab8a9475a492d12b4558a2b65))
(br 138
(br 160 (k 6 11 0xb11624c88d165024592b3f1024cd7449e7e99d4c979274b52fb193f526f2bd0931bc815665e30cd79694399c5c5c92a56945292a91a442ae57a2eccf2f4952d5020fb492e56321) (br 94 (k 8 16 0x1474f517574c0d54ce89238d153b27b6916e2e88e4f875ccd3d4ad274b43f94eb3a9f2fb087123e8bde4a194f614c85b5e52113da9a5e8b9c469a5a490e3610e245ec2bca676211e3fb4ce329caf27c4fadd5a2ab2f4ac9793f21bad6490aaa30d172a693a7697decbcb0aa4949299491c92f5def6b20a2ae4912be3e97d67221865693237d64932dd3e5ae24ac913958eb8fa669684da56c353c5793eeb44e5e15a42a6cc52de777114993a76a3a2e585475565e45e5b65) (k 7 17 0x12b30d1716e45dd20693245c516b29e8b749dc5a4e3c54d2f5492d8bd8ca29755156d2b6b3212e8a945d2b4847497245d692b0ba56c84ea58d2d4ac874874224e97a5aa925b174aca283e9423ad843a902c2f16b25c762cec872a4b52f25f174ac1d43eea6b256c87122c2aaa8a1524a8fb615d45dacc86fab127697a569e94590a341632d8b84fc5d27a491b65)))
(br 144 (br 160 (k 7 16 0x1552ec6ba2661ad45e4e94296a9d254a296a898692b4a9578652b481215d661842d1572bd00ed555d4b57a750fa4e4ad0ba93b1224a7256d152d4f6f228b756c5892b7821d4952ab591f6925cac413fbc93f684cf4e6b6b79c1b9a3f6d0a92b6f268e245e56da9aaf2730b5fa2945a68b92567a8d) (br 172 (br 88 (k 7 14 0x28f75255b50bb9513f4cd2fb0899a5f61248a756a72a3d545cb6a195b0b6ab6942a4a2c7ba7ca48e69193eb69eedaa04a9528cd6547d0fb611d427cea348a4408eaa1aad342e59551d1f5e54e2dc77655532e62e33aa6a058745) (br 64 (k 6 16 0x4e91651dec9f1ceeae2b62c32140e749105b55556d27d874d2a4a6b349fada5e555286ead89496d5555b69abb28a2e90aa6885536aa5d5555159d2145dbc8e2bd) (k 8 24 0x10a54bac2b4f22deea4a952af12a42a6c42b0c2b5392727119e7596e61a168ab6ae41455d53e5e8bd4a925b116ec29725dab5610fee2b6254d2f2ed5b5516f2d3ca724e89a09f1ee8a50aec24b0cb94e4fa4bcd12eadab0ab0aa56d4b4ca2e4a95b50aa50fa1a952ba8ca30d0a1754b5551a97a569e485194a9529440ab616768a3c955429554a955ba8a3d8468d554ab68a52c2491c65aae9a45d5c5654ad528a1abe9395352bec6993e5baa71730e8ab697430eaa2a49d14455142daac25d1164fb6ac2aaa7919a336c258572695296116f56d47b0a968b4d15a5d9274bd7aa38b087d5c9422dda2a5a6861595a497565585d4b6a126f2a5ae85b9a634a965a75))) (br 166 (k 8 17 0x2d43c8b34513f48c75ac6a2d1c259536b9d626cb766cccf745a4e08f29d86d31fcb52b461adda256c5bccd3e345831a27f54a94459a2116a527dae4cc9f1dcd17582de669f939d44f897a7f335bc44aaaa1d1d8624ec36792711296add9a548eb51576224a151d6a08571715956d56d0456844d24d54355d475a4e669d46199a1fd42b507f5a8ea5951562810814d8e2698551a47d5b485292aa8fea5939275c81d5d23eace26e86a52144f86223b229cd55d62575b0b73fb3ab6dbd47a2af466861d8da52e4c8ac6b6bac7bc9d4a0b952442c6a972a2e4b1b2abbadaa4a96ea08b344bdb0dbd5b51e8a5d4ea8d) (k 8 18 0x9cabba10f2899865485b9e4392a4855cdc448cb95e96d2d49c95b45beb5a4e52dd08b8adaa2d8449caac4604a4a7260772589393a6e22f371d0d1427b53bedb57a5112a27ca92542d517579727589f61af68a45d71656da65575969742db454f59d2ea722dc89987474bc57a27235e9a43ad715ea0451c414beaa5c9d41536112b392b68a2f22573ac8979215756a4a3d86e3455b430d5d3ed95a28ca516464acf57a8d0979eea3d1553b0979569799cada227612b6aa3724087ba3f2f2de8faf35351ee2d0b2b451024bee2d6b42cabac61c4d275b454cc344ee297d552d5ea945e52f30d17b0aea9c9a52d4a3aa7451796468a89ab4514b5bcb3b395d4273535ad5f33b2f2b747a2df49fa72b8abacaaeb6d5ea5b89)))) (k 8 13 0xa1ceca29af49334659ae2c59a9dcac52b4417b4d4ed419f92a525415494d505496894195c9c95a7e6894f2b2eb49d7a2f466b465e2f6831f0972dcaeae32f48c565b39fd057a2f4a56894195c4c3accd44d766b857af4a2aec439d2c335da638832ac4812f4551d4229860f34b4f88158a956e16ea51764b95f1335c955495d4e42293f71254a912a54d6475986898af30cfb44eb2bd1595344952a042dd7a3ad058b17))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 0 238 (0x3005000000000000000000000000000, 0x12bd4408000000000000000000000000000) :=
(br 125
(br 137 (k 6 12 0x129484d12f4909a25eb0ccb0bb25cb9315525997a938bd4a65eaf1764a53118b2d4945297a4cacd5e28f2750c294ee2e89e2c97aaf61c5c4094a5896a628b129529908af314b930e2ed7) (br 135 (k 8 19 0x2f417b5997ae3551394eedeadd345ea4f3d19a938cd49e3e9d8b1b0cb0c9ca6ae2b0b367b350a9ae8cd274c32e430ccdb2a8e5d63ea59a890a969a27b655d418ca92e8e2a6cd57a05e9a4a19268b97a39146ead88c32e492255b13889f4853d336c33522ea48e95ed351a19e599a2658b366d1b50d8666cd5174ccc445d762947b599325896a6593545cd132e622ccad2c4c50874f49b67abccb9d93d314b1162cb939374f443a962667a27935284a590962b3292a7a6317151315c62436d13ca74d88752e9e4e52f9ea7c52976d161ca40e2b0933352c529143cb8cf43aaf3b57826aaf65a2e992ca4daf5299892145cb11325ecc4ac96290ca586136b30d2ce8b1c3b3257b0cc526a90b2e4e30cbaa3490af4b15cc544c962408245866296a54a04b9294992c5659384ccd5656689aaca54a949998874cc65325) (br 141 (k 8 13 0x1414a498cd429541265665492d254ab5ec9c5eace4b47f2a52993cbc19cbb21e8e454b9a792147c3bddc4bd1f9aa9aa0d5c9aa82a6cde622c631a6335544204999a9c44aa359acf25a2ecb9988b12cd9a93927698509224c97b350bb3ba94b361c5c8b890a5f1733c90cdca0a531f988bd3144c62e959155eb0cd393a9c19e5acd52a2344bd5653b14d32e440b0e2e1733534e4226ca72bc8b2d4b934c40b1552d7) (br 168 (k 0 0 0x0) (br 139 (br 107 (k 6 15 0x8d2940d74b25b592552f4f8ce55838a542554a469e55e2bcab93b14b108d1fc7314aa093246a2c592555ecd0b113e773f8cec314e618a5548775796256972d3) (br 87 (k 8 17 0x96a5447d6f4569e93a7c9312a9aa5e2552f98a42bd2c4b90bd90a5a94a4a2944e449534ad5295647ca43c97b15a7972175a78e29c95a952869fa732f1619aa9a56c866222a52a474f588494ad3b916a52c59abb18a2a45488796a4ac52d462a4e9ab354a62541594b785e53c9c5252aa08ba74b157a4cacc96a6a8a962106421a6388913f98b5905ec86b64862a94cd44a5659a965939294698aa53b862d64485155ea533527846cd5414a4b12f4b20fe5d8060acd42d66a94933590fe1e576a54f84a66a9398aa518abd26566c3) (k 8 19 0x58b4c54accbb09e9bb0c58986559772f0b92c5a62e5765999b1f0955d98a5696a718bb38cad989565982266a19d8abb04f1e576d3618468f252962bb22d7230d831acab2ce4e9f08b2e4936998a59839a7d76669bc14f19d4abb4f95669a4e035cd4c55da4e69a7d864bd27669dc52c9fd3c4cd64d3618e60b3acb0d2e186bb34cad2ce620975296658b0cab38e4e2ed9a7f1665d9a634cc308e59aee7e378bb979352a4b38f84897238a62bb2cc23576c352cd316669c9d3e870b9102239352051ac35d87316e4e02c51a388c697ded939fade39ac6c32a44c53f5ad2593acc2e51a30cfebb4ba3c5892d19c9d58c4089f3bb4c5e8ee976195606f23ccf2752c2c64e7f22d661865a97b2722dc625e61a625c99c1dd4a5eab576a7))) (k 8 19 0x95a5c9fac626c69a874f9daee8714f29f23578b15cd9d5f29c53e464b94f9da675714f9aad64d58991945ac95751559a09622ae53cd54121e620d31c48d5b5354ba82bb962af26a5498a879d890a828d2cc71af4b15cc7c17acf5c9874717269823f3559d965896a5c93561a7d4948447d967198aa9047cd54927b3f7189961af49a9632b0251657a30d32b3578a0a53212f5672c2748bd4ccd52b53c9c2066a18a5499e61973354699d24f894945aab65234c6996aa9204ba95a95246b8a53214ad62d7))))))
(br 123
(br 139 (br 105 (k 5 7 0x2e5174f08b53d0c5297a5894f4bd732b0b72f4b152845ade3a2dcab1566b4ad731f) (br 113 (k 7 18 0x56d2b4fd1f14f1ec63529fcb1a4e898c52b493accbd17a54a44feab1662958a6893287125255134cd568da6aa191a2948d62852aac735e9a28f23695956930b921d5668a5c21d5639a7c2c4a55c8348f240c651d2e57aa70b60deb908ca948752525a2a3a89dacd6344b1504bd474b952636b7) (br 87 (k 6 13 0x9aa4ea525689a4ea18be8cab2a6a51127891c4398caf45392a23d5313568e3298a4a7b5290e0d2a54fb140cb194857ab90bd1728ba78a791e8b18ca98988f12c5b8f813ea562a2ca9418beb7) (br 85 (k 6 11 0x23a3aa824688d47d5236ae44651f4857210aa723a56a3d4abd15a35b34158862d9254c51f1dc14d22294b15c98b192b51e2f4cd142b926b3f178529273ba5656962cd122bd3f862b34bd2e53eb3) (k 8 17 0x11e43a2c8d85ca3c8745d3c66883a1d6c9fabe1fc8e962a0a3c834589fa534b2fe37abf6b35863c8f399aeb7131414790e22d41359060fe479066badc7c9396e5955310f3f91e439ed4a4743f91e1fcd2a98459febe4752b9aa4ea504790265104d15295ab70b746ebecbada93925a1a3e95ac59a49c8ea444ae32a1a6a9387b4788f5ba957a2dd2b2364591949cee4388b47a95412c44b94a90af57207f21c7723eca56d2b47d6f1acf6a9a944e53552972bd62acc2e4e645835c942dc651f4c47b0be2185b10e4ea5cac474cd2e46bb1d6d669f07f52a4e4383d93ea55058a8e89ac744ad4b275e88ea949f5048ca3abd2c57214f529721ae3b4b5ec98a3ab1a9f5b2628e8b9475313988787e8fae50e8b10ea4c6d6ea7))))) (br 137 (br 104 (k 7 16 0x1ed7794aca9183fa3f2d576a61ed0ea550493892c3c97548e2991224c92ebd069235169d84b9266927a8d15e5225aa52042d4a534aee2bca6b22e68214b214b57ab714a2f48d4a44b67e37a9f415ba6c4c88d914572356ea30a52048d4a5415b99a5657226d7ae31023a896a4ab7274a12a44950e3eacd32136ad274a12a51acb) (k 8 21 0x51cb70b72ac9b8e91ab93142a3254de3a91ab220492ac499a0a8a2a2acc767a614599c8c596a622c462d047d2d42bd9699a9923564589334151492a9f394c48795f53b3896d04a0cfc65a66e202e632a5205412c5163e96a4cd4ebab3153334c559a544da4e26ee28e894ae299133411d51d204475328d18f5653f51cfe2f9ae57ac451d3f3f89e2f8deb7a4d96234a52c5722948d62cac13958d055916a58aba2c683292342c56aa0c7596163595042a6828d1c66b9663e96b1d5cc84a0aa64b91e29ea096a4792f3f54e3a4ed4154c504b59fc756e2dd674ac8f518b32d5562cd1d59d2b5794148ca096b5f1c45aa834349ca991a8e9554f68226d6ab790923474b2afa3ea468eaccb58c87d5049f95195c742bd36559529396f2108f4596e5ac65c6bd)) (k 8 17 0x1a33124ab93351d09b68aa65ed3c5ca3a66c7c5eab21365bca4b1668344cdb28a7916aacd5213d87d4fa943d93e999885ea6b4f0a55ead4cd19a9ac963ab316e629254c5722cd2159d358ea9c47d7a5493e1471f69e8eaf49959abc5e98a4a99a262a995ea5204c52e51d14f8eaf4b12656626c7b116af4f890c7459952b93454ee32328e925466b622c48eb699a6ece17259cc4cd4ee862f4cd2c4b523ab39bb3c1326296f3598a7e59a42484919d848aa4b709159cd5218e8b36685b95a59b35a2cb)))
(br 135
(br 154
(br 74
(k 7 14 0x4c45a8bd455d6ac919a799a14a3daeccb33c2ee2e689742ed6663750a4abe323ac819099a294cf988b5ac9243453e3a99e38cb30848f33d7a2f51a33502710af4f99eb891938cb2cc54a3ad8427ccf2f48d6b63e53e33391660a798a7a8f9274fa5eaf659315e9a25a8af2944f1ed9a99)
(br 151
(k 6 11 0xbb3ac33a6caf33c26d8635a96578c3b3976a714b6188bb0e364c5595d9d73713652c7b6195e29caf8d88bc7492a2f315db8c2ed3e186a72d5a22bd52cb)
(br 102 (k 7 15 0x26e9f34443a6e4bacc57c5c295665d996122b32d4b92eccb4f9372cc94d3d431671f09f255b917579a44399ea396eab89f0cf52942b3344f21d73f218509373f2a8759373f3391d18662cc43b9c7170a598aceea11eb728440acd3a26cb31dd17579fc2529f16ed145e6e49529598579325b9969cc969e49692a194f2cca79a259a2f6551e621969f3441dd3e67ace3f8723a99a52535619ea9371) (br 144 (k 7 17 0x1966895e32a196ba368ee19455689a4688e49ea3e9ddc5721fd420d2b8d8589535528d0b571a2a98aaa9ec74b78eea385ca7c972d4af24dc62e493274af2846da18b93ae3e750b6925caa748d1719ea4aa15658654892b0c9b93861cf4a98e8c32a4892dcbb75a0451e6e58d3b565834756da1aaa3ac9bc9e4a9889da7d9b54d894963e94a94b687938aea4c45acf69a30cd12ea72bd) (br 158 (k 7 14 0x9d16a50c745d47161ac2ae94e99a346195e5a826d8665ecd71598b33ba642ea9f619124d91a488a6ca5251e4874e88729b711fd4226c914ca048e8695c5322d52526446d35614fa2c4c85d5258ea4eb32e4a116e992e8992e53a2045d5856ad11752e85d4ca9abd) (br 165 (br 53 (k 6 16 0x2ce9384ebacb92cf1d4ee32aaa92bfacc8f0777598693ace30e32cb22a267198e9d6b6ab34306196a5cc762eae8eb49e4a27eeb4ed27949255c6a3372b2aba4ee309bbacc394a2a1873738ea331) (br 46 (k 6 13 0x1a571232d4ab2a4a4a98aa2a3dd43d1424c9b48cc5492a928c96f2ee9e33c679de6e5bcb9a19c687) (br 39 (k 5 11 0x14b2514a495347109f98a4a9905db456e4f986678a733cee41868aba5aa9499599c687) (k 8 20 0x52531233671314664aa693337186e311e619c65d93e50e2e1ec9f204a11a49959dd434663590c2dd46d14b295266e2ea8aaba491c54d8c89f3466213e1f8923da947526493a3a8113e8b28e94c5c3a93ad1929e45291a5095211e5caccc52bcbb30c9333cb792889a6853d4ab39c93214a50924294b92849d599a325534993c8244ea2a2dcbb27d1710234932b3ba9674dce3d6931ac85d5155749238a9b1923b371d68e8eba8a9294c942f51d75ab2a1cc4f21726e928a8a528ae76621c69f2ccd114798a5279348b32a4bd8c8792654db88944c87f4669ea4aaa98ace33c772ce6e30ccf45459dbe867181665edd54a4913e27c7b52c948c9134d1c4988feb8a64f2332ce2bccf4c6860f2a7acf195984f99eb324a1a892a79b89f7199641)))) (k 8 19 0xbb30c629326199e3d0459748f5d94e57986498c32bca92d532691764a58667c642aea8c754f2eac2a69337122a1665aceb43c763ea49539499d534b29653ca3eb7c75619b8a50b345cd12f4f2990ea13e795297250952490bd3c9c4b2a2b6153461a3a4f88a31961368ee8b952688995e894535616559362d6d5d73a2eccf21cfe3317a412eab0a9a5954f57d6791965a191f9d93e620bba7acea19c665cc43b99671adea8a53370874f8b929e875b63a676a71f2e85ad874ce3a94c7c388baa68b52a4b345e3b3714a3a8cf0a6c332d32264d121cd23447a12471174993fcc4d759)))))))
(br 94
(br 142 (k 8 22 0xa8adb5926674adca7a66a526e8ca7274a9689dac4ccee564a55ad2e50ca99b8a7e1d6b2d5332d699ba56f3f12fba96a4f6cacaa2a2264d966b725d57535379fedcaaf049e91338d1f4de7e8ceb45296eb5874adca1cde7fa327a978a7a66b5d657923e97963695467f990c354d193c89bcfd1958877655d289e3c9ca6ea5a7a4fd5f588c389ad28ce1474a7aa596250d3b89a5e1dcb5a5c5aa665ad3374ade7f7b0e952d135b96dacad652d2f187132c4e99fdc44cd4fac90253d4ab5a462268d9bd6b1d2a5a5e89a9481a9d9c8daf69f8f212ea52d626d113f899d293a5e1a355294aa8e258ad66e9d97565555988acdd489962b59ca9a102b530cd19ec840f29796254cdd273a6b2b49439ca9e454a5655652bea1cbce9989394c63317) (k 8 15 0x979d2acdd4953144fa5f5512f27691c4c8bba495aed949f891d9555aecf47492f166e98baaa2ab59a4a7b4d0a19365bd66ea5a89fa72a3d652faab2a2b3752d595c49952d555b88e909b38eeaaacc69a2e2b5554214b561d367b21057aa3394be26a7a622772f2bae927698c84b1a69393a474d94b298b7d18ab2af25ad367b191215a67a2eb31466ba4c579aa92f0ce3c895458b79fa1499a5e8b8af53ab44ecc349e7a51d1798a6453e864c5365bdd6b25556952519c482352726d2a97cc4b126313466ca226850b78fa4297dd589266e315))
(br 104 (br 142 (k 7 15 0x5ba64ad2a4cd097695225d45d5089fa2e992856e252a8adccb568b72b572ca9395970a75142569541575bab4ea408b74cd542de7294aa25ad23206ce34240d45294e57d556a616f658bc94205667194e116873343aa6d6e1d4509759eb512221d1e4594b27ecb8b3ada3f13272aca62cd159556b6b7c856e0e64d96645a1d674852f5389f759c612ecd4bd2112f136181fe969da1d2f4859ea5) (k 8 19 0x30c569133364a2b6da4a430dd693a9e988b766a2630ccf2a4ad97c96caa505aa4a56aa25496ea59489ba3f29c4d5489a5e2daced7444d6e54c9652c0ac24a4912e495989295b5318ca42694f44a871aaa7a44c2956ecd92a044f6528d25e98ac2aa8c32b4b3a88b39c9552545b99b2512b3d94a644f53917653710691d575256ba8b8bdada3a92a992b49ba3f559492917481a49299c84aa64819e8569523491f5ad95aaa964359)) (br 139 (k 8 18 0x17615a5aadcc538cbb6694d5b587370a5ae866a5e54a957528b423a8a91d2a5254d2596b22ec4bca9a6b149594933310a52049f5995e5d8bb38d1a272eb49c529d636cc4bb5b871cbd86102c3588b15cc645bce3a696294c8453d6f51c334a225e66d74a934933652bebda3293933ad24240e859517661a5ed09024cdf54a30cb933527588a58b758a5ec316e6197697bad3116e5da9e314ad599c6cd94c9430e523a5631514acaa4a8a88b25d66579c60a55b952a1cdc1e5759ba8699a73190b79ba5ea1a7325243315d890adc97a42a5204a793771d65316193150c624ee40966a1cdd9b1d) (br 144 (k 7 13 0x61a145a93d8aaaa1732724a3a96acd3ad3ba6ac4495315fc478bb30edf432629dd6e9aa525e61af2b58b529531aeada8aa9b591394ee262775d8f9a52db559b858d542c72ab55767b2916e5d99613d38d72599028519440a7a58c54a553826eea948e32b6ab376549ba7694a7313162b88b1cacf56a30a52a5210eab37167134c45e595b88b13fcf5871d) (br 89 (br 164 (k 6 12 0x27c7b142c327e408a5d4c3ae4a9f1ecc394a722529dd2c958c861ca66218755aca94b2aea4aaaa9ea7230e2a30ccd49e4ab1) (k 8 18 0x474b109d474d2ac8c332d594c894d5525589b4a6a7a8ca2a5e43fab7514663a476b246551e0a0421d53a58998984cd4dd224f2553ca758aa45b5194553f94a5451cb5564a161976678c39f8818e8cd49cb94a492a2a7d24a8b04dadea6c329c95588536a240ad294c9559554b2ab2a6ce458a264095319081929531d2554b85054ca56e4093212b3952afa4e69aac88ccf52730abcce53b8e8b1c953129e51e4a8aca4a794f92a72a1d3430eaecb8c2a3e71c954fbbc767f7b27a1372de7f4f2ca214cdaa96b7911f48d2989a7b958e94d4e52916f3d51e32475298adc40d2adc963abc96233d3227e9e6197d5654720492a3a56a94b1266a76711353d63a9a46a6852a4ab72a45bb1492a3e9dd456d32e52a4a1869d254a562952a8ada9dcfe524a62a24a9ea73655f48127aa7a8f292c74d8c8a8ca6635d)) (k 8 17 0x14d5652f3a48d1278aa4ab113747c62cf5159489ea465caa74f3ae4a2f6b6a2a9eca4995666229e719369bdc43ad6ea8abe598e8992c45564a4c8cf5a90b1d5245663b1511d34ab24ccc497ca5522a2614933ad6e1749954c748d152b109f5d99a7199e61ca4da262898528fa42aa63a58c9423d761bc451856e4188d2c5974f0cb1ac9b4fccc24a3290aa96599a993b93747c30d3f1d16a62cf475a265445baa63b2518a67987154085a90b1d5248ec548ecc52904dd3c5cc7d6e30d319b92e43a7d173f093c55295894a4c4ae9318aca67e95)))))))
(br 107 (br 139 (k 7 18 0xaf15f431c4ab234579672706b1413fb06a3a3e55a2e7e3068b278ce3984dcfe278bed987fcbaf73f1bc9b95637a3c9fb2eadb06a3d7dd611d0d85e8f926ab18c25290d1c93a59d63acab9fa2d5e52d472ae4eb7127529624fe3ab90a92554a3a91a408932ac81aca824a4815056ec51660fe2bdeca3d2d6f4a5161fe4ec3) (k 8 19 0xb7234812822dcaf8e95a9914a8ad7415ab748e3a4087723d6152c9432e4ab11f42b63aaca2ab52628aa821f51ab931415a8cc74b14a4da2b5192d4b95493d4650223b6f57d1f14aaf04bc9492933655890248d4a8aab230d418ecff0a2a6a5205230c3c2a7a56a331d16240932a1d06f6474b12945b9529930d2945519b8848d274570ab08a556cfece4dd5f47caf07f3ad6215b6556531529033faeacc334b55998a950c33fa32939292048d2c4932e4c55491d54d47504578afa5a36c7a6f29458c52c541334b54acac2a4b90599129d5b8952a52627a95c95895894361a06822c6b23a861d652552874d055d30e522d46f1f45aa2ca1b0e3b21)) (br 91 (br 139 (k 8 17 0x14530ca28ea8d2945068a3a96ab114fa5856aecc530cd1a2ca4a2871d14d194ce4a283451a4293345a098a52ab294cc415f459497b19272938af1d6ada873f1b9684695e9524c9a23468345988ae95268d153949e53650992c6ca05f2bc8a34d9436903415e945ca89d33545c28a0af6ea2a85ed94ea6286297a1895225da24e54fded94289424e8aa3c90234d652911694b0c54ac52152cb422b3261862318eb49d66549a2314b3274a91a299a082ee828b588bb3ad4b94c9435e5ed14a7ce5215d84baed8f57d4f2beae38caf64c159fca1b562872eb2ab62871290aecad88f47d5b5d9ac59493bd9768b9f82cd433fcfd5f53c73142bb25aaf29e9f95f5b29e579a329a595f65cb32b4548da40aec56af5d71d) (k 8 17 0x2ec6764c3bd5c4f46c2f4b3a58bd5049975a367f2a74f11b25ceb90a3c469625048e8d246a82d12f576176bd18c5e9dc45a824ca4aa964d5e16b210b55d85dd4d7b4bb444c946b3ab8a094a94c84a92f4d18dc7caea825059790a7a29e619a3654f65a918a59368d9d64befc46a86bb14568a83ab2ea5a8b5344a9b2e5ce32bf3d8e8a52644ca4a4394a49572a91391fc8b1a63a98a5ab8ab25c94ad1282ac9a24694b211314ed164ba365d8bb46d5e22caf46d72bd8fcfc186b1264a54a56625b41262a0a7a9ca5a992d57a14b2d4f4a0c95a20893a50257d04753448aa34a515f2916a68af64327)) (k 8 17 0x15b4ad2703faac712359a234a95e972eb152adb3645cfce31435ec8b9f8ab4ae4ec316252a5e23844d148eaba929253ccfc49565226bf2d3f8b1295654a452c751a2048d38aec438de65972629661dc972629cd1d7a152bd21cb12942e94a8d90846ca559504a915262af4b12d4909628ca4ab911a22d26588b24a9194752d5e91d14a9295aa91c47f263193b85ed1d5924d1ebb15350c5ac64c55ea52438a92f4cd3154a4cacc2ec8ca56b3232772f54a4c5654968e316b2c38b8b32f454d6b57d475e8bd59df4b592a32d52b1294b3c8c59d3f48d7a4a898b2cc5294bd548c3504a590d645e850ea6bd48d4129567651532915695892d2d2b59c5e4e1412c44951d4c91a58cfd9662972a930c53c61264b3d04c33b919a3941264b530d2e93af45e8c65491949cee2f9592946361c5e5eaf))))))
private theorem closedC1 : ClosedState 0 238 (0x3005000000000000000000000000000, 0x101d4408000000000000000000000000000) :=
  (br 129 closedC1_1 (br 133 closedC1_2 (br 131 closedC1_3 closedC1_4)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x2001005000080000000000000000000000, 0x101d6408000000000000000000000000000) :=
(br 142
(br 141
(k 8 20 0x266908a54565254676166822cb2910a6894a5ac85794b4baacaa9cd4b1aa645563a78a53accd2c6af412e351a185aa2e45e8343ad86699d2b6ce90cccab17990d0455cec2d4d190aeb43aabbcd332c908c33accb3352138e7eb3867afd213362e09b5f99a90d6c90aac26d7ec894a5b64269778bf56c7f30ccf32ccd52e1e45c53eab214d5ef3149cb2b6a52aeac297129eef346aa133715559d9a8ad5365a5d54d5a5554b71233a68ad252d3555c094d5a555bc8a7a9abf28c9fd2ccd988a7962a1aaaa3aae4d5477556cbaa6a68a2ecda0cdc9b9ee59cf75ae9aa5a863234d99a4629ab3a97374fd33b48d68ba36a6575296aadc66a4ec61ad765276a5a8699d55754d6a2136b530c7ba8e2c67f55908b50bd4296a328ea990d3a10ea508e6630d)
(br 116 (br 97 (k 5 11 0x23ca52844fd328c99a52942b350c43532bf26e41a262e5215fb4c50962cb) (br 139 (k 6 11 0x121565311a67784593e6d3bd723dcb3669d735266a1a7e9d8cd94a623366b6514f4588b598ab77a4e44dee2cc6b2b4a14dc8347da644c8f75a941e572699d715) (br 153 (k 7 14 0x9fa1f434dc52972668aa26c8ca8ec62949bb34b94585ca2e7eef05697aef4da1e9b8bd4d4a94854a14aef4359abb0ad2a49728d72264ad66afca2aae4d5218694589a3298bdc4654329aa1cfd677793faba8e59cbd54c479773f9ba4eeb32c9b9728994ad3) (k 8 19 0x43ca6b2a94bbd1f3dcd30ee28dde11a48d132cd3b5ccfd0f2ec335751b67ea2a2aa5946cf458137439f966a5a2ca35f89aa76a9a2651a2dee2e513295a665d3c699ee26e93d15554845d5159fa4ea3a8759a7de4408ad224b92c5794598426265295664f9315c4f7196989ef4f9a94f3dd7a13626caba7cfd0f455de4fd592d277d3d7186935454a560452a2b5927ea9a86b5cc45eca7622046d5c452aa4b5cd4759eebd29e7b9468abbcb8c374623f3549d814c529ca8bd1139f9eeef2e30dc382966e89acc9f2f426ccd3accb0d68aaa8eb0d22aefbca642cca99f87b4d68a93a422ccbd3bd321d7355542648e3dd1563226a1c848fd2d164842ce7ea5a4e90cd493d544c8ba5899a5c95a44d14c341)))) (br 161 (k 8 20 0x484d152a0c892845f4dc8f0ab458e6aba1e999375bd3351acc23cb32c4a94b51655ae4cd0a3688a35ea4210cab86a6c20cab5da464592e9994f2257315244942bb2b45691ebd0a6a254687b454a265172f842c85132c4d22244c8e34f5cc52b4445ab4b36689743ca7a262c61e8b4fca7accab1a2a35c8832e4a12258505cd3cb32b5173f0ad459670f43bbc2c44c966a5a1d166695604f43c8696a2c974d94622c45ae45cc3c5c9673328ddebf1195991e132a6b449fa1f33505362653312d55d33c2d044c926165465d8ad55b45dec730c344c7434b366887b1d362cc68932c743986cb04cbbcc34dd1747d8e25c90b1e7e0ff3fa5b8c136b530efe2d4aba98b32f4a2a670d16b9fa5b539baaea38ad2cca08a35aa66bf2665aaf4bb7796b17ab530e1eeb) (br 166 (br 134 (k 7 18 0xa7a66a12645c932bd1715e581e69525e932eab8a2656728cf727f4bb29676b4f74874a850b8a6690ae4d24c854932857551a4674a1297ab2e144c9365c987751164c9875518650932266aa48c2f67f374c6ea128bd1e9d42af451d55550955549547b8bf1c4a17587b9c79724d3632d86b5) (k 8 22 0x56666a3a8255e764ce5355172669647b84ca167ebaaca2297952a8ab32c6a10cd4a559c58b9344a55989fd6542171a2d06ce59c297b35d54fab97a69dc589605295044b49e69d66aa28367e68aadc4aad64aad076a4fca0b34a0ad36733ec0aca2a569a2a1e96ab775175aba2e2feb59c73f29f1769d66f20592a67e45a5b99159ccb0bc515959e7e96d5c51569b399b410bf40952d32ce2e571a5af73a5d565142208e25e8b2852e25e9a2b5b6cdc4de2e619a21c7175acd130d4fb39370eb2dce87ba04b15c6f2344b53acc35e4b24fcb3cec69cdc619a2a2cb51e0ba689863083d40a944a53f3de2ea79868559c64b39a253ea64b62e14ab55d4ced65b90d1aa8e64331)) (k 8 20 0x66a64689025998e8711321e6e8ca1a8fdc4598bf44da26395290ca4b99762ee662aec666d4609933d299fb344fd9b9f18699cb4790c4dc65aa315ab10eb91dd46590e4ccd12d59e94d64264c3344a3ac962d32666998675d2e6e2ab331339ada5795142d57152e6e93d64a2c844dae63be9e68a6751868752ca45cc3344b5ba8a52d4bdc496962481388c4dd459d0dc4b3b6524cd45aa2e61d14b2a8b2928a676ca4eeeb518c97311e378a0af46f34d239f9334a69ef72ec86cdc8b91ec30d1464ad9f93f26dee34d1ec704c8fec74dcc39f8992d4c347a9ecb1179fa8eeb156b8a2e515559689698e68a64bd45e662a3335065225c9f9efaf176ab9dbbe2614a66aecb328c559135da7e87bbc3bd32b5a2ec70994a59a25cbb434c743b2c4fc68d4d35528d15cb4e3f57)))))
(br 135
(br 138 (k 5 9 0x2e4264bda18997494397bacc71729ba4ecf0d161a4ecb) (br 140 (k 8 17 0x34aa533466e5466ae2bcad531172626d258d735a531a6866952212947562466ac6c2173612c2cd0b36696b4db8cd58d29e6198a2c238b346d2766b7d19b852921a29b27c9d1722e53a759a9210308f3a16e44253d6b344a234cd54a29469408c32e4b0b357d588c31125a93b35204a6ac4b0b36e3751851951a33c8fd5d9d58430d66ce9d29895b4d52935948f75edb4286a3cd6627598765068936cf2fcc73bccb33662b6866b2e9e485314d56126f574bd43758599a2cb31d875d) (k 8 16 0x22d9f1774a5eb0d7428691a3e65a5f59aea641dea55d4348a23ab14b52eab29d25aa66ba296934d1175269a17f4d555657798ebd0a92f4979975d0a5a4a9f5598853566aaad6eb55d2f30cc724e61b2e6e31499b2755624a4c6ca4d5c2fdd65759b4d77a3f291577598e77a92335968da3e1df872fcc331c9bb3cf72966198e7b9a47f247430d23fc6c66b2c5f8c365cbe633513ba69629fa5217275d0d9d9a93551d433ad29aa8eb554b9a485c95a136ef33cc35298a5ad34a6d54659431fd2f16a69144ea3bd4b351177598ebd988628f733d4a5ad345e903555c4a496aaaca5d2574c732e3f21)))
(br 93
(br 97 (k 4 8 0xa54541d32983a262856252b4c8b8ee3353eeb) (br 117 (k 7 13 0xad3caa2b1a5aef16f77a6fa325e9bb0e55cfc77a9f5321a5e93e4651577ad483929464b5778a0bbcbd9098414c431cca37791e13394a5a98ac2ef4850d8990d9b9bc23d314dca614c8f26737499330ed8339aa64b5194a5314362717) (k 8 20 0x22e9da949d9169b14d4ed1752a3286a52cd1458ca8290a52968bd24286a328d5642a9a240a8a5498a5e91a34ca4a096ab18985191a3c9429b988a1d3441e9a9fa8345554a28adaaa9abfca44a68b350b1ba68a8fc64979472d2aa5065a17445ba6528cc4c1a479418be0f2832349f3b9212f4611e53650cc54a28c536429a89726c45514658ca3427c5d1a66ab5159909022aaa1c85311d298c669a485354c5199da2ea50379028326d4b2923e1154aad1464b92656936b166bbc87116639a25e8a0d142f5d22ea9b2911f90aab352aa9ba868fcb48f936a2c654a1428d1e43c879116611bd3650a94a9989070da3bc98d3d1f41cab45a1a831c420e83529dc7788d3b8da4098e86a6d9acf13e638c73449f4359a3450e16a9b1a6624a4b189b2c2f55a5892e5088cc4c3a51b8fa0e8317aad2854ad3)))
(br 86
(br 138 (k 6 11 0xc71454c88b3bd1a5e9631318e65a8231d1a5e9629b04cb2ac0d044cb03715e962eb0a21848da0821c8da0b721caf4ea45cd122f12ac88d92eef34d62b9) (br 140 (k 6 13 0x262bd4a42ba58a2c4874b17344a7d1e9a1debd34549b2896b45492f652a518929ba1528cd2946558dd4574a9a68b926ca54cd7a588a594d14b5) (br 148 (k 7 13 0xd145c992d4ae97117a58954356368aaa9554296b131313a875cab0a329554288b1bcb12668a5aa6c38cefa48a2aaad33dcef9086122c995e94d4b493a62309335568846d7431cefa2a772122ebd3475217a4593ed31a2e33dec63dc9dbbc5993ee3bfa941164dbbc46d3f575a2cb2d4eaa29621ded14854acd) (k 8 14 0x2aa55194ae945a0aaa34cef3a69aa528609b2ab4ab9336aa1d669d04838efa19d34d528ac949a0a9555ae96a7514a3a93b3a4ebba9175354f0b6ae63e89d068a282a53ac75aea342969a1723094a5490b41172b685b71aa8c4b43175754d27e9ddc541a2af434541b281e6e333574d1aaa8a0e5892423791622abb590c24854944d04184cad152959534751615057a0ff134eda2a518e0e88a68a8acd4c92145c7751555295632d1175969a5068a3347198e9b3ac136add76ca652d5454c8b327c44da2909164fb4c2cd137bb1c689664fb8d4a46d3f0855162e999164cbac265d6bf31caa9324869a8db4d7b31))))
(br 79
(br 101 (k 6 13 0x9aa7694b0c4c84b0e28d61a6211ac31062991261a664e9709d34486a658648cb309acc52f3a50d4c93ac3939fcc709963a6cd3) (br 117 (k 7 12 0x8cacd6338c4d8ee449171bc8aa5b575c97aef29e449c74716671cfc4a52d9fa8ebf1664d8b326dd25fc5fd7e599374d5866229ea2ae6ada92bfa3aaf2714f45c992d5de1725eb8c411325eafc9b988b14d52926ba966d8d0455cdc6332f14521555294bd908bd8a921868a58c88f334bd146bf948c31ec9b54c7328e4f07) (k 8 17 0x1352349991cc5194345293668932b3146a78891dd9a41a4e3dd7258d231164cb1d362e5270720e8699a8c92998972bf14a8ca1a10aa128ccd949324a6828ab0c0994a6dac6b373e166cdc582c632cdb1822d728d2c4bd4a68a1325ca8c28d374cd728ba78d12d474a2cb39d929264519eeb94be6248c9da8b3341c973dc146428c8ea1e57a94a8c37a2e7bacd4a4b4791323690a5abdc1e5a25a90c214b57b96c5bd577b99c07d23839ee8a883a0d4f1715cc8dd28b4dbbc204990794697ab90fe428f2a50a561a821b9329b639210deb12425fb0d312952e12d52b44b526546e3051cdd324e9061d2995f874912459a25091e97c7d3714247b8cbfaaa74acd4ad3)))
(br 163
(br 51 (k 7 13 0x9392e6598e69b0caaa2a989314c96313058932a6d8d462acb37b98e61996cd13a429355a9424342157e69acc89285321dec5334992851a2cca158bac132b31154c956bf25dd6bd13f59a261ec265469fa0c8b779860fe8facc8911683698ef50d3744dd6a5) (br 44 (k 6 12 0x3a893352043aa8296ac4bd1864c45d1ec3955c493a97b4d05a8d2409d66a5e9c43a902a09625eba4909028ca8285) (br 37 (k 7 13 0x2e4c520e8990ed3334bf30ce319a61b2c45bbc98a3211663a8c9d2866a346b2a087713cd122cc7335131de8b942eb4c8779d6619a68b1dc6998671b44c7528991dc8b3bd6211642a948f2349325d7a75) (br 30 (k 6 10 0x26a96a94cd30c51b8c66986cb0b6ef05ea94b1908eb4866aa08b12662a14a9926a5e9c47798e5ed365a30ccd44e3275) (br 23 (k 7 14 0xf750d0749d1321ccd2271f19abf30c51a3661b8c61b2c458b6335463dd0eef05aa8c972866a40ab24c52da088b3bd621a263b0d1326aaca9aa08e998b353228d312d5273ac975e9551df4d137a69332d243351a6619c696c646398671cc54a75) (k 8 17 0x11a5eae469c4c8ca26a1a3e34d2d4ee0ea533466afcc313152986e319a2cd86cb0a5518a3668b645bbc5c8d2c099a98a3228c792d463a5c38a745c57298a866a4090d4c6b24d55d4552da089723ca31d666a048b3bd6226a9685a98b0d1310d9aab2a6a8234662cd4c8a32d4975e995584b156477d34beac2a6d74ac877224e3a68ba4ccb447e43352ba96c647bcc54a7505521ccd5f87731d961dd8a274935c9352055922675a6446926bd3889726490a32a54491f2ac7f5087f1bc83a9e3fb4ca7a6293a271f0b944da6bf30c52986e30d12cd9a61b2c2954666a7e998b645bbd06131211de65e1d711d2669975b18e40ae268cbc5292f199a896a96b24855d16b152632da08ef22d6228cb511e42a94975e896c1c5299aa78be37bdca7a4e98a271f2fcc31464bb8c61b2c668b645bbd0621))))))
(br 170
(br 51
(k 6 11 0xcd23e8b10a44c875f9421dd36ef1424cb1c3365293a3e90a2ad10491c4e99aa9a335330d0611c66228671a6c97348f24087752af410abd4d8812c499668ef4fd1f49c98bdcd3528bf38cd38998683)
(br 44
(k 5 13 0xb882fd3aef31cb5344a194a827519a4d4cd3aa041d69a109d2b11a2bd)
(br 37
(k 7 15 0x748a20d8599a2692e59e50869a2cc33c90e44a94528d166a642949b2e59e5f9c6295debd19a2a54ab119e7ba628f8991424990a4c9b4450468a8e94d91e38a2c20c4f24d16777786b1dc7132ccd3144ca84b96391f10e669264d8e25a943294d434d4a5a92650c8515688a13a41dc92ba93574a9ab112daca9a5659a9986863a6c8f24ca30c23ca5d7a75)
(br 30 (k 7 14 0x30dd2b0a94bd2c4549a277ca466a4e61cd468aba4c9872d17a4c9630d0b95ec547497ab896218aef19ad114a6698a4cb1c3454abd9489390e75ca6923a461927a689d74c86823bc759c661a4f2147e6a224d12851f102b08dab111f9aab289a6468af61a1de63d64b98a87108131d9a3494a99574638b186b0e5a75) (br 23 (k 7 16 0x55074cee529388fc9e4298a946994b131deab9ee1de4e9b0a346c9777aae8f8d14360e9397e3f868a94b54c50d2c5ee65b347b962b9116c311f4583a5574da64b1116278eb3ba94c528458ae5de34d3555d41187214c5156383dd4a5096b294d430cd352a5250c8515688493a438ac274cd54d0d23a59a99868614c44b91e691e4810850d54d3a6529aa6296a9468a66a0ae57a75) (br 16 (k 7 15 0x4c41c5612661a98a4274cd474a5a0f669d6642a526296a1a90b02b4a6ac4902b8af40390750aa5204493a6429aa2aa8d042e4cd8696190ac4688c52d4bd344d234449264e9ac8cb3a6623bcc73459b290589330d5251f9383bd2732cf74dc6ce9988bd38c7334e26102b504d4590a68a64b1668b15c81a485a0ab3214d4e30d38dcc54a41d8683) (br 9 (k 8 18 0x16a629528119e8f8778fe619a667a3e8b25cd250869a2cc33c91234422d9e61c850aa519a52a642e4da6692d1e54ab123e23ea521cb9678bf47dc6295debd23e2644c9b44516a9fa662d6362d9dc748f68a915b89568b778c33350213661912a514a49ae4a122a996394146c418ee2fd323896a50ca51f14a949564994321455a25342864e96a3f351d63acd24d5135659a99868428f24098489a6275a2c5fad41ccf74d94a49b457a75) (br 65 (k 7 13 0x3450d1a2b3127868cd83a6241e3ecf1ee66a263dd7243afc41d1f528e9436263a51347d72d30763ba7e5fa3ee319a1dd36cb04b90f294351f9d85290f1b3a66228c8b3dcbf89885094a6a96a2cd23ca942828b34a6490ac54566bbc409a245966c3) (br 177 (k 6 15 0x282bd0a525d7aca90207774a9466a068229471ac96321075ab2a0bbce330d3190a9293a3f350d368890cbd1f6397a45ca4459de5ecb44ca52689312e57b15) (br 205 (k 6 11 0x53434eb25c57a58c849906142a9a74d045454993a5e8f8eb49d1f90cd44590d4c9625ecb42e57a50ab258863d65414cc5452a9a9aa421a57b31) (k 8 20 0x14d3a4bd2c493a263bcbd7588b31d863459b2911349d5990d0438e428da9293a3f350e99aa3e90a262e57a4cc3461aba998c734d332d165c0899ac9731512f42932b5aea31cefa69217484c942d165cc46397a68971574d166ab208b758b5aca957124e75af475ab266ca4b19095919a8fa4f219a83366a4c97b27485138695d4ccc396921564b98a8f724f4d17ae932e637f30667afaca86ace9d238a9ab88eb5e96249c4cc4c5ebac63b0ccd9492146d4949d1f9a838e6b2747d2144c93a26bd2661a24f81133592e62a30d5d4cc52a665a4bd6b5d490ba477d34cb988c7344bd1332d62631e4e22dd7212b290cd4264bd93a3e89c34aea6661cb4ac973151eea68ef2f5d265cc6ffd3)))))))))))
(k 7 17 0x4a69f1311e9fb8c22e4cd5da71f12122cbd699154b64e9d93f89869d15654b5155cc1c9b0d32c57289936bf33422f07132bf69b0c9895750e3e34d27839a22531f14b074c4ab49e2ecf2265353568a2e368bf54bdc30d02228b2368ee54b2c8c8a5594a1a328fcd4b150497264936694511f5292e4c926cd9683a4d213a8a8c8a34fcf7559c6a598919524b3a9e2f69a74cc4a14d931464a1cb62644e2aef))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x2001005000000000000000000000000000, 0x101d6408000080000000000000000000000) :=
(br 103
(br 101
(k 8 16 0x15255a648d0d15d952204a9589564f8752645da36629b09f589524ac9f5584c9a3154c42348168a9ea0a67354896a2cc41d06b543c9c2472b40cb3434fa438a91b42774f549bd22308554faa90a6aa4de30a46661f49121d420854555286d644890f3510f234c84c91aa32ad212fd1b535a2344751a4b11324ba1d6b1d23a21a9740d321354353e81a654612b938ee4ba6556264e94856610335214511a4994a44c88a2050a32847a7d033aa8c4ae4eaba429792eab2cd3a07540a8cb35089921e86c851d097869dc95a3a87c0cb35a895a3b0d21a489dc3fa3687acc8cc0d62c3)
(br 116
(br 142
(br 82 (k 7 12 0x282bcad28caccc32e42e62e4cd17265de264b92846193299a4498b12795988d4fcd42a695a146515b4ca456623c91558429747d2349f5c87d24576a9187149332296d5d5694c4fa4c41ea62b4d3d874caf263caae8535a08c8a873f4d5860feb310a2ab4a8b8baf45993645dde6c445988455065721) (k 8 18 0x1579998755505315144c4b94891250a820c33a9525091730cdb71187691755a4eaa2d056213eb928ca12a44fd4bb8ad22a682b1469715a5191468d1c4792a57a53d174cc6f1864399a3962466d044bcc5333513333aa5d3d43514a7a8765169489425a5325cdb4a1a96a2a9f8919530d6d5156266c65219a93550e6294a9a5d0fa669325c87793e7519428cca3aa64cd2e43aa845ca366a554aa9d44891a669544c99485287153688a8faa2974162911cc7d328871f49b2ad0a992355229ec3a2ebc9654d762b1cfd275161b5924eabb2a11f9faa4ef1d50d2e298b1335a7af2284a98b87d224a92c6837d1665ea9a46c3ed5d312ae51d9d37a794326b374c6824de6627e51a9699d9d570ee599473761a4f23))
(br 138 (k 6 11 0x107095cd5554c91a1a48d94907106aac349aa5694c5c48a56b358b0c5994945cb36191a94a6b2709130d333108a2849f3a8ab13e95cd57d5155558acab9) (br 134 (k 6 13 0x12b0a325c852cc9f5e91a46d35143455556245d1b4cb0c2366a42a8a2a57a5d55551562b926a4281b4bd51562c326533aab1a1733595c9c4a97e5c8ab4ca42cd) (br 140 (k 6 11 0x17659ca54a5ecc45291acd098aec9129e98cad0f52b0ab2d3430d7630c4a91acdb8a57351299f94d908a5276b12f49fb0d3314a6199b2995b1b45) (br 144 (k 8 15 0x14a5eac7414ac348349124aafea5a0895378939874140d54a2dc48d0a566a4e13e26d76a50bb2acbd5046f52a4e9514acd04b90ac32ac3388b4aaed4a2ea868b2912b2a4ab1a6514cd4ee82bb43d4a468a2a9ea54c4c35ed740d361a7666a4e50ca998cac3ed431d52b6197b631635b58666a7698aec335f6aea2f0f529290d2949522284752682a5aa80f5760f541958ae8d541c689a508348858d2e9915b50244a9433ae255a2d3420c28cc51fb189f47ee249d31aa94358414244a959a5cd545cb4a9da9f1f0a2aacc57735) (br 68 (k 0 0 0x0) (br 154 (k 6 12 0x2a97ab6a8ac30c34fa5630eaa525a94ae8aa512b1754a4a93246b35272468f8b92a4ab334c313254afec617e5cd8d224a5761d4bd46d5d14a8dca6aa3dd512d2a6c9e5731) (k 8 19 0x15d48eca50549a2941bea945d29216661a9452a56bb590b32ec911f43eaaa2a922a95254b4d1d4b2a8a0faa51d545a694d516fa555452aaa2df4721d5452e92b91af4ae97a8d322ca8bdc68a56369217b2b63549c0ab22a6bd52559b184a932cdb8858e544503c9032b4a8957789d25485a4a945bc95a926750d4abdaa84ad6320e4b8a633946bb27cd3955a1955c491d4b52d1527c29551453ed76ef352b8cfd17be89fa9363292335df55b68c6ae2bb293630bd988a56698755b28ab20e11f5d88b4faf4ab2c4ef2cc23cac5897aa0a9355a2a9421eb32acbb4bd4b3114208b3c85334a94295ad95a05665fb3413f2b0fa26af5172cd4a08352cac2957a66962bb32b0eba1664c97a0f55561a4e66a942c69fb364c656a51557a62559aed169b29))))))))
(br 131
(br 140 (k 4 6 0x48c812949d97266dfc910b16197266a5371) (br 72 (k 5 8 0x30d65102b5d0493aeb590bd5948f5287514247a969a2a4952f45da94ba49ccd51454a95332d) (br 138 (k 5 8 0x2a4bd5f46f2d6be8995f4ba378b1266b2c31864d93e95c9c1bd62b297ab9) (br 134 (k 6 11 0x514bb2a45c89548ec224865254babe8752d69ab1594516b2b289ba6a6428c9927d235f5864ae4e2a572bd) (k 8 18 0x2a4bb145b18339474d9584cd4333d3576a50a52d69ab128a5aaf4334851d4b5a697b7114da2d044beb26a571a2a4f7d256526b24bc83504a0cae8b75256a299a93ab36d1124a9365496230d7a46d4310a3faf727143a6ab34f5d449e9aacd8545529612c47166d545156152852d359b5d0b0d6541146335454ed774d0a3a686ac70a11f53e399164d90649106564954ed76b29745d93ea0a4ea923cb95297519495a955527c952a423d4a6688f61c5d6227ca0a94b914b3b49d7a0eac349c58b34418ea54a95332d176378bd29aa7a7d7f069af4b12d68b2b067a282d6429794619f3b452ea9abb5288b344bf1dc9b047d8d46ab847a94a363a7c5296a5f9622f5a68314d458794f90e5191e38aed864cd1b16a61cac5fbbd1714ac70a52eabaaab625769abb6685e92aa2c84d10a5aa8f64da7e4f29)))))
(br 141 (k 8 17 0x4548a99b4f292296625f62a4c498cd4811352666290a957d3ad54a79dea1a3e1865fcc51f48d8c52a462fca7abe9fa6b7717326cbf54aa690a6af72fa52a6b17988752c498a953549eaa14b1755e86155be9bc5997ea1cd493c8e1a505654b468a2ea0cd42e90a34546a51627bc8e6f1d0a5acc6323a13bbe6e339374bd1f4392923a4d90e61cd48bdf56b186814788e9dc671de52e871726a873daec3de864d56b5f9355266e8ca3f0f) (br 76 (k 7 16 0x334a50f795a6f3130c6894f4ac41b449b2254a604a5505319a94b91c7449d319a85ad0d5fa6e919f6c318e7ba6c3597f274f85f9f6a1b0c4d57f273394a117358eec317c61a468a9a445529619f47ba6c1f489519564d8b53a89b9aa965647c559525ecc4a5093a468fd8d554ae633524f15488618f72b50c98cdcfb0bd31d86918e63da073526e93c561f2f) (br 135 (k 0 0 0x0) (br 81 (br 166 (k 6 8 0x25c8723b3712bb1a674f13b95ae2aabdc61922245194799a2ec8524463a564e9d53616acd7785acd5292f57f2f) (k 8 18 0xbb4ac53d2f336ce5452d4b98e61a6e7bd0c2f4751466a33502b294325f55aca5259c54a5d378e9c44de3a6199a334c34a51d38dfc418c74de3a4889f28a8aa1b2b2465e4550d476fe85042d063a66881ac6875dc97a797725e3e2b34b5be6e4ec917b842a944d97ec316acd49e5f890bf206b8a56b1d3ececb8a7a5a87bb9533bd034b88eb458e31d6352e3e23b4b9b9317b8464fa68a949b12b4d97ec31365fb365f75232174b2ab2a0dd4712159a2c74f4dca09a25acbe622329597f2f2869bd3d8626d5b93dac2c7675dc54a0697a79317ba6e18668cd4b12629daf48ca965e2fe4f612569a8de5152d4654a4889799d2d2759a4b46896b7511568a665a9743c9c4858e83466e27d0c97aff2b61a4f57)) (k 6 14 0xc34ed4f12747d2d4a54a47d279ad54a797ea19de8fd8c2069f6189f5cdc44fa06398f64b2629d9319396427d8655a4e6722e939378aa32911314d846cd5414a4bd2d48717a81ac5860eb352c572bb))))))))
(br 97
(br 99 (k 8 16 0x2528f51d2b147898d603f1bc4f35a8e5621e8f0911747f44d1e4c47942a94a12e5c6505350ce9aa6e869373ca8c8f81cbc0aa3aa2a42a865248a822572f27d3212326e5e47a8c99121b587d49a464da7d7a5344faf5722ba4912b51d34245a2229749923cbd5944be92ae93f958a32148f4f8a4d357729146c689f57e565da2694d045054951499d74baac3556353e2be97a7f4d146751174113ebd4a44fa165614d2f4fd772107d2148f4f9771952c1cb3) (br 135 (k 7 15 0x9998afd371314a5374f8eb027d1d3e68cc54347b8c4c51e27cd19a9279090afb05eab2a6a3c5a9725e90abf4ae6303090ca51d2648f5986888c926752053a13797a4e42cc5294552b4ca7d7e2cd62cb22c1c65fa9697aee43cc4a3c65374785e96668cc5294c9971b) (br 131 (br 95 (k 6 11 0x1d4915e93a949294ca8c489264e932b12e424425a7cb55e93a45532484bd9484e9230d48562eb1321329f486525a962cb) (br 79 (k 7 16 0x2fed7a8ec7cb52161c68a2a86a4295c9cc3a9ea39214ae4f7b24e972a24b51753d47b1aec9782957729748a0ecd591439945e4293cfc3348f5297a389322f4d1525559493f93846af42e94647976a51545269abaaba7514685089528a55097b559085c906bd8a92149d174b4815649986890976a51d251ca632eb0d146a524550d4cb2c0b99fc84cd21d162e4863ac9e338e6ab8b921d2ee3) (k 8 14 0xbd34451c97419225d8d349d3f0b12661a4fc9b5eabe973388b32e564f0a3a385ea1ac6ae229529aaa5d06146bd22d0d3457657ccb9597c51c5f2ec914ad028b8294b53ea5cb926d7a2eda32f2b245d474ad5f27e872783f45d2b57c872f89095594a9e93896af5177599697979dc1d445cac8390820c9143ac61a689bc5e916869a21e48b1b50d1f669af4d121a68e350625c9926ca12e4a3b88294bd46e42d33ee8e2f4b8c5c53545589330d16252c652216250c5c6d16236c344d946bd3448b34d768f))) (br 95 (k 8 16 0x122ab27c9d23ca7a5a94a6443d0c51cc64581dd6658a649d116a38d9194a458c748eaf5d33708dcd46f566aa3a531a384861ae98ec9c264e95ea4224294cc43a66b194fcbc08186a329ba3d3e256bd2245ea52c527499519721294c55d4d53e8ba64b97484891649932e95884dcee27a8c9d1324eac636d30b9c9d179aa6e2e4ab09f26cfabd205d225731a0846522e95888ca9abd42856d371faef35262a09379acac29b354fc5d324c5214643caa24365f2751a3a26a90d5498c76370305ed55479388e906a391d2456699274b9132b18d92ee30fe8183a90a99b35034f875518418af2b43493a1a8ec0c245a221b274fa06a307f93a36819479faad3206a28d27584713a88a34cd4519032153e9913f294e83b90640a6493c75211328ec0d6a095c9d1d3fc353303b13c7786c6c48a428ec0d62cb) (k 6 14 0x23c2d58d7d937479c69f05aa7df6b3a9e89a06bb0fb4fa1471d8d2b13e11e9f51e9e9b8a3cfc27ec6a3a572752df655d934bc9f699311d4912feb8cde06e950d1b)))))
(br 94
(br 116
(k 8 17 0x16a4bbbc4761e45d3e0854391e4ba645d61e8d92f1712f332d5deb305aacc7d77a4ea33ec45e3a4750d89972f741c21d7725d074d87d45d7225c8727c9909f94a4286a3a43521be92c3bd2741899a393e8ecd4a2a6a869749494122e3a87a05d62148793524e3a9b137272428da4e8ba8224d478eae5eebf11f2cd3e30a6613fa2ca5314351d13f94a8e8cd744bc7d0dd2e47ccc51531534fa28a7d8ea6b4123a4f9147593626cfa610a598a6a86ad5de44d0d0fa5aa6686bae0e4582a50e20e97ca53e9a9de2568fbbc8743c512a662a544df6bb)
(br 131 (k 8 17 0x11346d3b15a13e5c5612eacb2d50529486d64bcb8a832d23651a3e96c34a0a661cc868e0a31087ad4afe0d6e283164752caa6a1a9140bac4ad472b491898d122c9b5ca4ef705495aeb2444b68eb9121a08a2a26ad3152b94a32a54b8519d49120d0e2e51315a4cc9d1e2a409747519325489956bac87244a38bab92fb275f8b91f487232913ad26d30488ef4195a8719c569067f0fa4894a93a3d46295362953ee3149322a48ad12c97a7e8b2913e56c84ae95b195282e8e2568b286a32465228a90d45657455c92313e91becb19a7332664e22a2ccac4851952a46ad17145d4196a329189b1c3ed2d5e4ada6aca576821f789534ad94a32779a623c96a3294bbc45a828bb1e262454723294a94879d92d4a50d27e978ad8fa1c94a1a45d0e7f133908628f38953652869174ce5a971263185ae2d464da7dd6bb) (br 141 (k 7 14 0xa09328719d5716a7723c8e9225692a12256a1c7b23d4645c8f58a96b30ee47aac296628eaec93843b8c692463a28cd35c893c76064d828e3a56cdd1777843c748ecdd2758d5510a4ce1aa1a6f472faad75afc45d3323a8c97f4f59891294b926dc604b98a4294afdd65dc3c8e96319d0f21aada6f1d2e5274657ef7) (br 151 (br 76 (k 5 10 0xa324e6226296a967693a26c73ac9a86b12289a8cba40926bf0a556922d3) (k 8 19 0xeb3448b9a28f0f25f9ee638bb3ec1b1f4b53451f4d1a245cd1478912e5273ae9a3f246528a5a38a31b53e9589b2957675852937312e54f4eceba694c4852da0ae24c4eb9a9352948148e9a2953526b4dc485d66ab5a8e91cc5134eceb298b93ac939d735146a548ec2350c752a462529aa42a5206aa3ae8e2ca5631c8f5da1e4917e63a1e44d0331cd35d889bbc4fbac4f92295b8cd349c1e522bf22693a66c73dd465d0fb45d4d0d45d988c73bcbb528fb45ce32fe4e0b58fa7c4a4815fbbdd66717687a6a2d68e409263bc5abacd349c4d922bf3dcc7519c412eef5d881bbdc67d9a69384893eeb38cd349d7e4ed274cd8e7b8244fa8bb1cbf43cbb479ec5f9de6383cafcab5445f90ed331cf751a149491f63885254935f91353d494a521466665f4a0a52a524e2e3bcbb34d0f3dda213ed32acbb3bdf6ad)) (br 86 (br 171 (k 4 7 0x11d485291a663c64639664552977a1e7b9d743) (br 176 (k 5 11 0x11350523071685232a98950499528eb4d0bf45e9b31312b8c841deb91dea54c69b191d715) (k 8 20 0x11d3acb9a392691877ae48b4514742a47651d44868ebed547b8fb90a9629a941d4b9a39264854a8f28e2cdee778932457ea30c743df6598918ba8ba8ec77194550496c4c91226519631d454b9778ef7589998e77d1c935f83db1cbf7bd0ca29651df45498935144b59742465274a6fa12275d14ba52c77a4ea3484f7529273dd0f9182ed1c77a944b12e77a4d233de8793172759194854a484ba1a3194868ebe91948477a1e7ba9477a1e5f9ee932437da1e242acbb779475f843a945d639137b8989192674ac2a943bece7b97f6514a48742a3afb55a6dfcbca92536424dc4854a49a47438e90f3acbf22e5fa824cd36628add40d1b8c766e50656a89f6a492743c5f8ea52c5e62524a2aab31908a2a965234cbb3bcd18c822c9945d8e598b95fb8cbb44c63a1efb3ac8ea52ef18e2e5295fbde876b))) (k 7 12 0x45a3c55529475d69998e81afd4f1d6242eba398f1f17e53d2b29eb3afcab096b34b8979b88e9565f0998e9cc5fc4d8e1e46390d0e5156353c7321c9ba8eabace43a46eb18ea533bbc47a562e448c4d7e77966f7))))))
(br 82 (k 8 18 0x236ef2e4e91194744755b432528ca6b2f07d22e524d63ae90de3351d3ba6f1b7784a5194755aef40e2e4384a51d77ba5174f8aa9552b5172934d94bbca6c652d8395d4b5134d5293a5f6bb0ef2d49749d075191ee30f69390e97874acd2f7b9468da0ed31a6718ad4642425d44c95568a395a3d9dc977489751aec8738cb30bb4a5d297a3647b14759465ab45de93859b4cb5335ee0d6ef14577c7c7da928c93695a7e2f9de13b68aba4cbbd3312977bee86ad0de99a2e2b50a4ad1350d1f3bc48cd5294ccbd8eab) (br 79 (k 8 19 0x98a3291c74992342e466972a39a8d246a524295a1d677afcd331cb54ccbc2e5d6629763acbb22c8740d175f84dafcb57b9f669ba449d469fa0643898cd5294748ee1c455e55d2634123a6f1316692226e1a993ed8e29e93d5c66cbc519f674a1e3ecb0eaa29a62d4bf11e5f9f6bb34e5e24e20d7354dd681afca32ccfb0ce9fa8217eeb5a916819f6bb1222fc8347dd65db4dd208e4b9211194346ab4ccc1be6663243535fbacfb3dc75c9ca328a3a4ad8aae4cd38e0e43c99266454873ea1e4dc9c9aa8a2aa2a87c743a88a9a8ada2b3596b1) (br 76 (k 8 17 0x1273b95247a064abdc8747d070ee4aa3699a1e08b95a3a87a6c50e6aa2a45ee23ea1c76061d2a1a9a56c7513778ef5151d4b48d8ea48a9a8ec3422ca974a5f3540dd6bf1354a57e4b93683b8c45636a691d10eeb40cf77490f65acca30913ad135f9137ba0ed31de4b996cd08bc0c8b28c97c9d1d1a42b64e2ba8e2a48151d22cb44ca3a3e4552293bac32e4e9b5f856a6c409622fc252c66aa290a9115d98a1a4a881ba4cb46c952370d44d7e4bb348ea2656ad4b334dee0388ee7b9d59a0fe7b9d53626aa29c5152143f89e899ee9b2cd22cb08fa267526a94cad9a26b2b4d92b44d1f206bf48cbc53662948cd254be1be3a8a9224dab58e28e48936bf056cbd36c72d5deab) (br 88 (br 101 (k 6 13 0x26f1d49cfb08351d2b2b486a464e1d5355044d8d243ad63a2cca943465122951d4b5898b366bdd1f1ee9b90e25687a6c91939412063e93649cccb58e9612b626bf24e2fe266690f07) (br 105 (k 6 16 0x2ea4a8ea1d6972e42670d9aa8a436aa1338ecd561575458ca44932757ee90eb5fab4a3032c752712b45d1948a52bf2e5d251a5ef70a0bad175fa4e43486c557307) (br 93 (k 7 17 0x15259ba4ad266a096a21c7f54c1d0f049a3c8783a1e56c5c44c1f53333aa23ca265ca8c7b978474ee3f8cea31728f8d88b96b2129a5ad044cdd65cc55190baa6ca60e0fa1f6528ca1a48c4c459153e8974dc74ab8bfa393f9b9294550d8383799d2eeb1352ae2aa0ae5d226c505895c93675c5519242554db1d1372956bbc26f1b2b4e977a2e2b57f031d28399a45e26fb) (k 8 17 0x1264e95a5587b4d85493655926e9122ad8e8ad8991b1062ea8e4cd4148c1c489024551d4a5162ac919a90f47552e90bda9ea2a2a8b4ce424852aad75848a1e95ba4ad8191d49cb91335048b45c7d8e89b93972e922693973071452a8ca3a92aad7bafc1731b5f92e0a2ae5133ae421d4652446d8ea52bf5693683b8c232ef719eea31d2519f67b9c6475273ac489ee89a4e10e8b4cdd6a6ab48e88b4cc6f75a0622f1d7bba57eb315a08a9a8ca5a966ef51956cd)))) (k 8 16 0x11aad17269a067dba43a4ad28c731a51b0ae8b92e915d83a5768d9473523674c757214646ae42edd251a36eb62856ae4c5718b959bbc0772a48f8eba52f5c8668754d8fb48cd48d0cd9595a54ca4466062d5522d61b1d65848972e923a4091ecb599def71d64da266692f46d4d96a2a1d6819df1b0754899a5ca8ce90a36884ab349b224a937b2e6a19634a7497a54a94acbb2b6523a474a9aa1aa4a30695055222b2c2459677946d114646d457ba0671ae43bd033aab63abf1de4b423e62902cd3aa4e4dcd48fa352908a9744552254dd54d688bf99c75963342667549e6a46a52cb9794d26c4be266693729266174ef4669aa1c755ac7))))))))
private theorem closedC2 : ClosedState 0 238 (0x2001005000000000000000000000000000, 0x101d6408000000000000000000000000000) :=
  (br 91 closedC2_1 closedC2_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x2001204400000000000000000000000000, 0x19c4009000000000000000000000000000) :=
(br 119
(br 99 (k 8 15 0x28450d64792d4990a7524d2448f24b5321426922479264ea5247922a992a496344891e4991665a932672cd1c132ab314bd29e5a2d67a9a85ec4d23988a72549726ca12947990855225524b48b8aa4425d372869bd650e544891d43ad643add52a16a81225293447924413455688de1ac872256a53aa4bd9e868cfd454b533898794a4a990c743448b3c9338c9524b51d4553210ec34ccb5265121e4a9264618f64596a4ca249a1dd1f444892b88aa24993088ad64392b24962549224993a83b97a99a554ead) (br 91 (k 8 16 0x2ad3a4292f290ef4926690a7a88a5a5ad64ac9d288e04949047494331085304b5564d23c89d2d5d245d3b448e91e496a24ea142b49a47916ae92a47a4c44590a3c9824dd466725921515734f535225114b4b347050912378a69722e665189b284558ea895a844a32b50de91aa491a8d4e16b375549da5b3144e2e2d5871d2622d4c326f734993529e61ca6ae0c394a2a98d3c7722542485234d4a7ab6a9a46a5a7f298891b225292d4a1aa74f242c39d861cec77285578b8a72d57b0f1d244a3223a52a04610b27125a49a251625a888ee8b3c849a2c5ec5d2e44444c756a2f55914f1d1671948552ad) (br 109 (k 8 16 0x990a151a9c21c974494248d3144444c748ec654eb514e23a8aa32a75aaa48f04bd8c875551d5a844ad54e529529b099a9d6a47ab41553f2a54e22a8ca9c5554e9ba2e9b142975a91eb110f2b52e099285268725c9d142a75aacc569423c97a528a7147a5abe9b8df5b111338863ca5a530de5388d43518a128d1624c8b262871bd6a2625353d3d2244cab53ac30934b54e3c9324e887509164750f5183f94ea35e84ca32c326d5a54898a32a721c8b11947d4e93232a35ab4410eb3222a3878a355e8ec1) (br 89 (k 7 14 0x53d2d14e4b90f3d16f4cc56b5aae518b4ab2693a479264ce15c3799c961825e9865acf54f2cd1c9ba869886097aa72d4c39e862a5c9d242a71fc6330e9e30d11306c20d64e94eb545c43a42c38cc3c9b13251915102548e33d28d135a9871d1264e96a5897aad) (k 8 17 0x12f116871123092623c7950c87458e921d6aad08756a74455314756aa1142c10e9508fe56af423c6f1fc93488934e9431e516a51062d52256a3a5f4a523b358b82d52230e3a56a1f0e4d45a8bd30622aca6a22d2652a1ece11d3f45cb48e95266a8708b61962165828b9fe8e0c12b9bd17ab822f194553141aaa4555a44e3ab52f445952c53baac5a98a9711d244ad5a8972b56260a6c3448b43aae0eab5314ee4b83f63d2f11d43e6e26e67cba3c879bc87ddc1bccf570449fc8e1bccf4712d4d5214468e48d574dd2248d37569378e9dc5551d9ba1e2c653a390368e96458c122e868761a8c2244895ae90eab15a97a62947608691326b0ce508aae921c475234d52933a861bd2351e5aa323246642214a15194743a74a390e51b0586a7)))))
(br 99
(br 143 (k 8 19 0x57d474ec294b3688fa5391d244757693d49d135aaba8ba3c54931bc8adabf1d5c4b9aee33a7127ac868a4f5996aa22e37923b59a2a9223aaed65499e9595266a1a29eaed1d948afc757158d172ee3357117548a998931bca922a599526424f4ed4d481aa31d8c91951eaf932c69d86894e7b1a2d599cae9da8f3b91d48531ca8a8cb54923b351a32935719ab8ed93e2456662a48ed5267a52468d665a5253b9089340cbb8c8a3a2f2d545492b2a4cf48bca48bc66af7f04b21cdb1ec932ed1e1ec7325cbb2f844da24ba7b1d2ec4c942ad598954d53d15d2358cb324cdb53dac3b65a94a32485193084795659b456b574a3a9ced9e9194a51b4322e7694598a6a90a522ee321a25aab4d689cbc908a8a25591a5194a5275a88cad63a9a8a4b12894a461ae92115a60d2479465db11) (br 151 (k 6 14 0xed8651eb62b547358a6d9891d19a69193681cdc8aa5298a325c5559b8ad244d6a3d0c9693f34cbd988bb94a322b55551e2313) (br 159 (k 7 13 0x11156a3a5daccaca522b47f59d2a198abd6db6a70bb5384452d53557b3c74bb59c6426ca72cca9bcab2b4a5298896ab6334311748d7648929246e229caca529e9b7572526dab32d27abd8e91d575174d531aacdc9e97a5e42eda3599692d2f44cd854398a424b4ad8c89eac2b295aa3ccd555762313) (k 8 15 0x2af1356d432cc8ea62c797359511899133b94e26c7727a4f62a8ca522b32d2f63a81dfc4d94f9f0f2cfaceac899dfe278f9b844d5b7f2fe3da45474764e113534a754e66a4a337f094ad2aea9aa3dfe26a5cde2e7f262938525663589f4728e3fb3a2e49d6b1bd17ada320de955656713c34d232fb6c5d90356ace6e4c459cde862b29e8934a89e48db737263274dd7c1458ca2e918a1514918a83111cb598ab48aa6a98929a89293c8ad29c952455f96aeca5a269aa7a544d394d5436d3534eae34e7622f7f1dd3557e5b1d9b8b5262ad26289a4459d299bc764e8f))))
(br 91 (br 135 (k 7 14 0x9eaf23b5175493d30d17948f2b313f53af2b596a8bba43b43a676abc5cc362d671912949d3544515598854ee6214698accee4851548d274c5d20779dacc9ad5d118c935455272eaa6c8c4466a2964261ac719276b1a4650cc51f4f1425e91528476abaa7d5c3a54b8bcecbd598465da53acd3f2f52636ca55191736ca761cdc5e9354c54d1873b2f5669b853c8535359114fc88acd1f43) (k 8 17 0x1372ec554ad4755723a5ddbc3aa538f6d9664766a44d371339b9676f8ba3ca4ab656d1e45d352cc5e8bb555495a55d4562e475677f9b89a97b3711d9bacede7f094d25172f53b44576b188ca625ecdd1156d3c167314ee9e8992d47444e2a9ad3e6e0ad1be2a9aa3b3750edf472324b496c66262b69e117a4a5a4997abb2325ea2e8da529adc49ea6b55152252a92ceae56489968470c5332d5235ec766f3f27aa4a6e3a66245c8aa234f5bc96a233f22e8f27a88a5b8d5689fd6c5ae6288a7b4f0bd90a629fa2313a393f27ea9cde3b2725288a4252662486b248d3726e9b1b65ed0c5ea2f135d8989d54d22b172a4a1c84bd56a8f2f)) (br 137 (k 0 0 0x0) (br 83 (br 135 (k 7 14 0x11f28d3f54c14779a7ea1a1ca38fb449fc8517182bd4445e8a325279a9a5e89c5e93347242aba33172588ba4285182a112179abe949331f444de2a48528c5ac6c4752942a225097ac10a1b98ee5ea228b4388b25cbd26ac11196092e4708f439d2b549acc68a2e5e9199085ed9d46c3) (br 139 (k 7 13 0xa9cc48f0609fd8f4fc8f98d6c0ce8d9e61f89f5f23e636717516669b6d2117ae998d3c749b637a962cd1e1867522ca19f8db285294569f3709aa6690bccada49454750a356bfa3c55cc2a9d7d3f96c642d6bb5985da3ab329ac62cd932ece6698954b5292c521799d31f) (k 8 16 0xad88ed7ece47a7f3d15590a6a94a234f17a53d5b4fe8e30cab2d52257c8f1bc5ea969e9d34f798b556cc4969a625b3f8e9222ce9aaccd37995b371a212aa8a5b352f63b931b3a5abd0f6518f328d4343b44b193d4a5354ea5aa1c841bc87a190691cfd762923493254d1c3065a98a6a5a97a28c8768a42f313a2d47d234a5438872f48d5192abb25a50c952c67e68ced2d66b1d5989498255963354fc54c848eacda6123554649fc75470754a54941866244a9518969475f4a646bb286c1ae691926d10a243922286b99077157c875d932ad34c21d29295768eacc51d6ab12525d9324fd1b54af5b71f))) (k 8 16 0x98a334f26a0be23d7d5b23c6f53e6253e32b32be3fa9e47976979b6619a7370835d8b1485662c4b369c7c4c4379264cd5c769825a9a33749c4de7681a631720649851a64815a9173157a971025191e1474f1f5173b58a5e9a2771a24992e458de7f0339acb3a3e931856a6282a526b5479a2875983caa3370f37353d4320c5ac7c3b88fa8681a76d12cea193ab527697bb50e16b1f53eee16b1f24cbdced039b87d3b4b54b94f4dd318ba3d7627a9727e9d92f1912f43093cf5434c51e12e989b69d3b47f59d3cac8676d851a14a117355db69fa4cb6b5eabc0d1e35cdd870f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x2001014400000000000000000000000000, 0x219c4209000000000000000000000000000) :=
(br 142
(br 148 (k 7 15 0x42a54639dea9484256435ed7a5099696a3e43cf73bcc72d50e3bcc71167530c1e3bcb522c7b9deb11ec7798e698ef2fc2abdc78a11a63daf4758b92c28485aba5a65a3e79a3632d1fb58ef4848ba42779876bd09bc6396626661b2cf31339ba62f79f8f747e564ccfb30dde1def743e4293) (br 140 (k 6 14 0x4ad3b17e6858d2c5794a98d0a745d6b30a543692ab13070a2c57b45044a54bda2d84569825e91733d632d13fbc8eaa5cc49f98eb399e33e0617a8fcfd5728d454cddf3d) (br 180 (k 8 16 0x811542e8da4291548d849ba7a7dde49e8cb4090a4aa841b4658a84a5549a206f29ecc4142b11869a9082d656b11d6aa2d561534a11c4754566e1c56128437b3e7a2c4755153d7d8bd2765eae73d12a75989a4216c238a625086d1549121490a7b79044bc994488a41b5467ba7b310aa488ba42a85523926219e65a853154a22490952a4a1958c3778a9114959e9f68910f5192a7b97e32d03378619625fbbc5fbdd0f2629eabfc5498aba4c61a8487b2d03b593d4c451982951b498e658518e65aa68e99) (br 188 (k 7 13 0x51d235ea42b116658a8450a543dcef246cf9e88bcecbd32e6216aef54d3f45d319b9f627a9dd45318faa45192a4894233d6290833c4d90cf54d4c552593329e952a693118e48d9ea91039da7ad9eb6a219e65aa449937b5eb599b0b0a4f446d619e93d5855525e3c4f577df93dc7a049edaee2991ee4dcf747d8e31cad2fc50b0dde47e065862e89) (k 8 14 0x77a065d97e65ab491196a118e5f98256a54665b98aa9a9e92d51495616c2c0895a7e15685637329512b644fb53d1f2d647a7f31cc9b41b431499894093f262b0e65a9b5eb6a25558f6a591584a88da22e24c498915c874992d3d151c7b529ea04a6aaac8ac254712d4a7b6bb8a641f68faecc732d125862a225b5586a227f5198a422c5a12364cec33d27a1df3db0e05894b47d8ef33e564f54752e3f511755f62aaa99d695555f49a47e7b3117532d712f5819ea6296c875213d6753ba8ea52d51521dc844d54b0d34b0d4419761caafaaaa9abacc732a9)))))
(br 138
(k 8 20 0x1212f4b32c24db2c8ba529097abf13f63a5e8ba1e4bccb5f888a5b3f55d172533354c65d148bced9e49d3f799454b5472af3f22f3b7bcac32e1e34cf33de575b22e5ea423dcbf252bd4ed1195d3cac8c74ca521655221cbf14e43eae63a2e96b3c5399e5fa5af73ce574325ea79ee48d9e30ab8b1ca92ccbd0716453134b72d6ae321b49271eea90bf93acc4bd3f95a8e5db1eb23dd2f31ef33d18e3dcd35ea2e5a51128b892db2995969152bb166e22532b45cea2d33d4b52232cb5926f7878c76250f45cf7a3cdc63a1e2573b5952d32d9e4852b2cde7192c699aae9f9ee4c53d6397e2c449a8ebf2cc45b0c90a5a8cdc506126bf30c4fc8b6188963d1cea2b2b4a8f3d25b4325b374892d13351a7e45b0cbf0aed0eae45ae6968b588b1e5613299a8c8b222ab931a5aeaaca42c32c44c96a58afe1eef)
(br 150
(br 139 (k 7 13 0x15747d274ad2f4c4a4ccc8fcfd3726290a76274c5075a4e3519b889d4bdf24c6ca4652123731d0a044dd2b69849e568c872b1679ee2ecd333cf75f98f6b2567b9de7998a5684d3e48b4ed7634c852457e63a942aad32ed335f93190a967b87c953314843be42cf98e7cae349ba8b1a4ebf3dcc7b58c73bcf7aba3747) (br 125 (k 6 11 0xf959d2b4fc2f57693966588d71f24f2f15213abb20d667c8d38f8f997b3c59888a9694a8d86ef1295d98a5e9def7) (br 97 (k 7 14 0x2cc8b34c7ca56599e72717f2f40c49c997ca4281966cf1433a889304bd9587ca84bd48976c70992fcc52f4b32aca12768e4449948862a8cbf2f4ab2b2a195823d2b50d1250a8c8b14643a755a22d06ef) (br 153 (k 6 13 0x1212fd96a3b1d5709b63cdd033cd2f256978bb9bb3c6399e525594a57ef714a45ac64da7629aaccac9dd1d8e2a4bf67966ef) (br 83 (br 174 (k 5 9 0x51e4688a433d50c536924c8ef548ab306b2b1cac9fcc4aca5737) (br 202 (k 5 9 0xbb28e65b1cf33dc41966cf17e4bd2125e5ea8d8e31c8332cbf2cd9e2fde62ec5fcadef6b) (k 8 17 0x136a31fc974fc93b2cb32ec9597648932c73cc639625e98a5dbdc28d2259906cf0b33e64e5d88b2f57e28d212fc48b4d8e10a4598f2b244836791f52d27798bf34cc702949d7f2b7b8f916260aa4bd2ccc733c52502349125252229068f919f19224c20915fbe4b317e7bb1d336b29659a4e5d92b2ed8e7b92f7999e2fd1f149a3a565db1cf30a4afe56f711f95ac641a5ecfb5f3428d275f97608b2addf635dc7317d8e31cbb7b91f49de6244b320d9e49cbb1a69ba4e5e916bf17e4c5a64cb1c31ca3958bf48906cf3cc2ee93afe56f7b5efc8f8c72cdde939ee4ade620cb36785d99ef91995c6b2949f290b1c4feb290a527ca628ca2cb32f6d7b117e59a3e49c98a56d36388b4fcf92a49ba3f2b20cb3679277992727f2b7b93f52d272ccbb1364bd96c717697bdc93bcc41b3f0fa3))) (k 6 14 0xf30c725ed6c3b3c33d3f051ddcc526ed6bf61e5619e5fabb2ba18a998bdc5995a2b4c15fbbc2fe572713720d6614af92cd7e4ac911d58e2569bafcc77b85f8bf7b9df2b46eba99))))))
(br 136
(k 8 24 0xad2848c92a90a53bd23294a42a4aa2b51818cac2a8a52a4a429d1867d8a3244a1294ab2f4c314e61b1d0314e6197e5eb4cfb42b7a30cfb53c7a29269224794e8a8d253d5e5594a56b55252a8895a3f955e6927d9330f379206a4c65295667b8d2924a5495652142893ca56a31d574848cad490e367b851491e5799088fe348ca74b59edf493a422067d9a439052ca9643cde481a25199edd4948cf47c8ca9294a74a8a368cdd67b6d24e52652274b5524a4a33759ed949d94990a52aa92155d4f4bd032a299a7ecf25290c3cc5942aabbe5613ab2d24bcb32a4ab351a183ccbd3346d2125ea799e2b4b34addf491df291deb9a4699a5e94d667a296ef0a794a5677c3df75d)
(br 140
(br 158 (k 6 11 0x13f0d3539325ac7c484d346e3ef34bd0304593aad6192f55e8e5591f2f451aaf4759bbc2d4c322d3a469122cd62cf176c7) (br 178 (k 6 12 0x11b6658d5d56958d2f55c97d2c9b99f0321e569037989896b50d574ad9d91053c3cbb9bdd7821df334ec52ca5377c9470e462a0493654b55e91f4de9345) (br 182 (k 6 9 0x25258ad4b8a149da6375199b8a743e58d614c2a48c1294ad448c6e257d535625ac19f6b4eecf575365345) (k 8 17 0x2434f4c45a599bc87d2656294ad4b8959b4b3290a14658832b4b32adde6d5595c50f67a745898ab0858e9f4729f596c4932b237e1d6bb895a342b5dc4b3a50cf5d91740cef5694d2d76916262d855995863bbc5394658b2ccf3061e684f95654d20665dac9da56a5ab2d0a9b57a3949292aba0717121bcb02aca071f1463c9165d98265c3de7451499790f55e56949479d8c732c8198e77d8c7922c63b048f946d333e8b8d187b18cf4ded6bc963cab16149c6c84b5e96b2184a6ac479ca48b97e6396445e5645e538da2e1495a9e8ba7632ccfb58cb33e864cd214ed2b2771f79881c3c95a62ef0b2cf31e9b7d0a48b681b3ccb29cbf5d95718e58b2d038795a22d3740cb3798bb2b416262c86769b8cb3be630f6349ba429dbce8b75))))
(br 144
(br 143 (k 7 13 0x5d42d4f954a8a0a553d15896055994e1c9f93f4a56a14e77ab4bf1e68b7913a3cdac98a522a529a2c5c93a8a28abb49d1b67945565498197555d4546da74f19e274d353c939719f93af92fa7cde54912729539956b467a76a94a56b3d) (br 158 (k 7 14 0xcb34c9f9e6bf058e8ecb53a6661a065a8b593b1c48d4ea1a8e11e4dad640d4937d3ca75da567992b699296053b0d294d257ef716b2ed2ba48772cd2b49e0614e61a44bb4ad2765a76cf0c730d3346c5ad5d262fb472b52ba48912b52b51e76167495e4a91e606ef) (k 8 19 0x2b456a8f49276a4d342b3334fd292b69281d544bd3381a774f322cc9914a6aa5544cd2fd0ea5526471213a3ab1a24e44aaca4a90a4a3a5e54ea6d20c3911f2ccad355b8881997556a6b216349d77cad559104eb4b4d6e4d254da4618929498b89266a7e36924a4b9aaed4d649fda42756a61a9f49c28f9625714ec27485aab1a9dd25690b1a6d66fa1c4a9164ceea4a3a8755129315ee3dd3a2cda6b1d242769da4e46ba5c494ab25a9c4c4b63c1342acd5422ed6ae986c698aa7d245558594a9391a2cac1a6f95f6766597a248184755ebe6aab489d68589348aab12695e459a484ed767799e65a75521964690a17749349f29d1f2c5a682a4c36597b792c7490cb2f4817cb168b31)))
(br 124 (k 8 18 0x979e73725e9ba869991f2154a50d333793352d275507ba14c7a8a969fa661296a545332d74a2a2d098b1f45eea31c93246bd0b9c3e5e43a3691b2c43dc52854a3dcef49a52acceeba0a33de3694d7527b2cc448eba5445691234d765248d245f56b8d87bd44c54ce56938bf1ec6f2f47ba962d57e9394d3497a96678cf959de11a5a952bd2f262a8428e1e6397ecb5242fe2e93d9662acd1431cbd93a7631e3e33d2f29265a3e6f1747ba3e9348e533d) (br 158 (k 7 13 0x13f8fa3693a56a92369dacb690b5275524a8b24ed65aed647994229cc3659de53e3e29cc322cb563d7a2ec8317eb31167bcac95b1cef684de22c77bec54ad4ba1ee77d143dc8b9588b5d9e73f49eb22fcb31ee9fb1d1f27e8dbbd26286a2a36bb3bc8f96677ab45ae7ea6cae4729) (br 162 (k 7 18 0xc7bcaa29557447c4ac5ef2a91655f552bcda424f69b29a4ca87258eca58cf3bcd240f555a4af2c52e66597a14e61b2ccf16b48d3f5ea76f71ef573cc646ae5a9865ecbd179592b1bca548e9e22e79a5f2ba48cf09dafca733e56f731e862a491af4b32cad097b177d98753cb53ec2854b178f88b3dca915230d3363cacad186abc3ddf29) (br 166 (k 6 10 0x2a4bd2377906b21cbf65e649d9de2cd643164e8dd2434ccf32d52106a5b3c972fd6627e65cac95c3d8e4ad0f2b5de52c5fa577b0a4c517e4acfb7b92b554ad778efd0a4ca5c8d7b29) (br 164 (k 7 13 0x9d59495a3f510d21a53a4aea2bcab21ee77c6ecb5d1955e6663dd5958e96938a524d59c6899e3ca55aea22944c57695977aaac76b2ab5746c5fbceba5443be664ad632b67e3bd3fab9e68dd76da236bb635633ccd2a4ea8d56cb29) (k 8 18 0x4293abaeb42ad0aaca546588f984754ae64b2a7646d975d11fd0965ac959bc9644c862acb59ae924d089a4e9655757db485eda712690c74290232c854e9a91969daeaeabc9a95a55925eacad355b2aa44dd3b3cd4355cabcce565ad43a98a97791f8b8a92d5a52c8ad21493694b55e855d2f4ed76879e73717b4f276b1a9f553bca8aaab1a9e9792f566769fcac8b8c72fd96306b3dad234bd7a4bd1b9dcc6ba1f68fa96152a5566764ad1754e8755c694b50c9ba7e77a575dc294355d5116abd1514fed69d879a1f374fd4f4ec1832b63d66ae8dd76da4fc879e73756d4f22e5ebec87bbc47d43638a9778a96144e95256966952962e2d4935ed56cb29))))))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,false),(121,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,false),(121,false),(133,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,false),(112,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2.result

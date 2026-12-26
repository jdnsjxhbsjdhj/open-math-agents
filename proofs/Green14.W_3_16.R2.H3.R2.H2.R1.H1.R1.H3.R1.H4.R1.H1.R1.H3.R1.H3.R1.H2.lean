import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2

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
private theorem closedC1 : ClosedState 0 238 (0x18001004400000000000000000000000000, 0x3bc4009080000000000000000000000000) :=
(br 117
(br 94 (k 7 12 0x13d474a7a568f91f4aeaab68c12c66a4ae2a0fea12c5819eca45763ea19a96456d959519aa3a284bb5651d2c4919ece4454611d4b122e9e2eccb26ab77d8932ed868b9e4acb2ac0a4225f5d2d485655819e85dcf6daaa85d461634859ea9cfb1f63ae9) (br 93 (k 7 13 0xa7093b98c621d4661a46a9a7c4ba9e7d94e1dc953eccb29d3f2b12a4fc841dca74fa8624e8e3b4b553c9f9dacc9a9292248d29e61cd656748872d63e4d47f2364a1da9295a5ab5ca88f257a5e325bb6cada4a2aeb7a5f35386564d63317) (br 101 (k 6 9 0x29c9125ca32bc579862dca72c66a9f13e9d96e61acc5895a5996a9298653cac274c329e7a9593b8fa4b21) (br 97 (k 7 15 0x14349448eb28c859a1d4f3d1194acfb2cc8614aef3ed264f46553e8e3ed2b2b8ef4acfb3588cada3da74a53f852ada8ca7aef20c4392f2b3ed123046d27c5749ca553ca45e52f448d24954f2b6d23ed2b12469ac859cacb53ed2594c5421d3ea188ca1d66496424adb6ed) (k 8 16 0xef2c52129c9325c4f9da3b62e12691bbd1726a9f5aabc499da4e88b4f9354e477a7c9726aaf1063bd274d54657b5d6adb0e249d4213a53a2f19409474ec589dadb1da3b6b28ea7d1760acca3aca9aa2a29e5396d154c17696b2911dbca24b6ce43be528aa3a97d667a0cab0321a794e4a5714bd6b3d748a70e95e51d9ea2aef30252a3ab326ad792853d6d9aca45aa4a54d3553cf46da2eed8c8a7a962baa5bbe7b292bb39272a3c6c9ec952f14f5b4c08aab696b3d49652b4a733512f4e4c64ed67177d811256d1d0ea88ea70a9c2772377a7e9aa42b1121495de59a6b153b686b7)))))
(br 125 (br 112 (k 6 11 0x5ad2c9328d5917a958a1d2e2ebb097c5d3e18a9f95859d3a4298329315de4a4795eb0c778b595a2e5da66d7097adcbb9a9354757acb) (k 8 19 0x18ac70a1439b6129315de5ea8cdb3e91b4887798b2946d2bca8a3528b723cc725cc115563652ae9da50e2a7d16e14263ca5de62e5497a44a59d84569e4fe7b2946d25c0851a7b2945d1b4ac304a34f65295a2e97ceeee22b2b1de53db6b394f305399eca46dc5d1bb686d93e529132915163d7544af294a7b1509f2cd1b3e56ea1bb4519224bb14c7aea52a9ec6544ef0db5b9dea8ca5152872facb0c545659a95d4f49e8a7d8e6aaaaba6926ac2b22928951e67a2d4d3810b529eaa7d14658a5ea5135519b69edb65226b2955434a8725112b6d46d245d9522f6d246f24bd177c95d4d53d1b68bdb4b69299aa673b9c877a7e63ca4f91b624dde38cac7ccbeb2d70b76384ed865eaddb62f463c7ca70e99ec55de2a28aa676916479664b6aa3392f66b1d)) (br 119 (k 8 17 0x1274a5394f4b727ad727a14b44ad234ab315242a5b153da1b0cb583d87e5ed0d869314f4653d31cc127a89949294853d62cec53dae2252513bce9ae53d5952d3baa95db6808653d3d77c1a8d4b9a85fd3cd792ca424b4b2fd1213a5398b4f35d6d94943acc5494a72accf5872b1234593dad893c8e960695648f8ca42c309d1aca131cc161ca4c547cb19dacc14aa35ba2e9d92670a3b1b12361849a46af0a32bd6ad7051ad5256bcf562091e557b56495a476d4e926c30aba749361cecd72aa8cc9e524f49eb5d5926aacc9d1d8a82263a245ae54e4eb54963edb) (br 107 (br 89 (k 7 11 0x36c872dc9d8251b495a4b5d949258fa4c8b9b62529ab04ad49c544596a999334952624aad254b56d8a3304b5256468baec294938c9190fe42a94b538942ed12a5a8af46d1724c8730cb75092345d82a707f1e5264d52a255825094657c874ed2eb1) (br 97 (k 7 17 0x27a9282bbb53d1131517f331ac52a4c285464b94ac52ee568b45c12f5645d2c9028d2455a49d1951982146895292624d4222f2b5ad4ec711e234a356926488a35a88a8815d8feb5234914b93d3b49350b6c14a56d45214d533958c54d6323167af9) (k 8 17 0x4ce76c72dd213e44d559654e149adaa788318d2f16aa313d4dd2176916939d96e4ac838b88b8adab4972951616ac7254f9a893545d5e60cee861f2934ec7ca6eb745e66125aeaea95a7ec74842553b9ea56f93051791aec4bd239091695a2f1b15eb18a641962498aea56c74fd210a74cd3b9ea56f991863a6a909f26f11d53a4e5e3e56ecb1234cd1f4555a26e92844cf5254691d8cab57623293922ad5f857ab59611a8cab4cb1da3f926af51825576ad28d6e11692a8cb76095f2d2cc87f94a733532a518fa2775154e3aacc652715e51add623b51513541aec8c8fe93a6b3311d44902a311d44ac4af2b440a456a07f46ca35a982569226595e63c7c4d5272bd6a20caf4cc7928d6eb1162931465abb542db))) (k 8 18 0x4943e8be3fa8d632cc49a461fc94a2b35464fa2dd19ca919176769634fc088b0fa3f9174f27a9ba32ed45eda1628c926b522d173b4598b7236b656d6276d3ec6166c9aa64f64690d3ce94dd2b466b247c92c54ed93abc46a6a4d5594e5553b64e9116a519424952e4f88fd3cb5232ed4955e24b3d2a6a5a4b1f2a293ac68dbb515439231d2762daa8a6b3d495174e85f9664318455676571ad332425b5819acf41f43ed3d6d9acac3eb2ac0c951913ab6a32939fcaeaca92a324666a3fa4e5209d4cd7e59adc7f2352516a46cac4957e50c9c5a91b19768892cc5ba4f295e444a5259b172b4953d8a84551d5ad354ce6eaaa3253e4a8f4ad76c3)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x20021004400000000000000000000000000, 0xbbc4009000000000000000000000000000) :=
(br 123
(br 139 (k 7 15 0x47ad6ab9794a6da9b112a950cc510e2f842aa4b51425a87e87418a123cb123495274d213eb5274c75292d214bd4588ea7256a3c6f27d5f4dadc6287f23d5f47c9b5baac4eaf645ad2a29315abbc4f9295e89f4e58a2b44faa4c1252bd6384d214a12f469052b1e9eafa1d6ed32620ee891646916f3927e4898ea94a65a5051d23b394c5298fa861532d4a57abb) (k 8 19 0xc550d772d4e4aea732518e55cc45e8a35ad5631bbc6096a5d8a32ed8ed70bd4dadc5d851a6d6e6993b23e52adc4cd6e9da46c2a6cc4adaa916ea390ed3276558a7a968726d6f7150c8fa477b63853d1f2956e54a86c7a98a950c418ad528d24dadc9ca3e8da86bb1434e4bb438e6cb6882f4ab43ceca3c8c21d1f9c8bda38ab1ec9322c9d5693e4e5473494ab717a63b4c6396249b5ddf2902ac935490a4593a2854691adcc52d5de2ecae9df2934d7ae1096aecc116ecb68bb454d7b15a4794247c6f53d0eb70b74f8fe9b639a6276a3aa6a6ac6ab17a96a466f21c4d94a5589526ca55190a2b4a324d160bc4558c98c6d2d21ca5548895aadc276a6aac876393e49962d713b5eb4ddf1d))
(br 119
(br 138 (k 6 11 0x17a49ab496a677125ad712550a865ed1c5e863d5e7a8fa522dcd331e662dcc396c74db4fc7493d50eb256702c493fbc8eb58d274fe8251e5323) (br 98 (k 7 14 0x152acb12d722f635549edc4bfa665b92f2d73d50d4da387d09f5ea774f2e78529a8dcf6aa27b2d2e6a1906a14edaf290b78f92650a762149128448b7a8996ce49c8a1a794d4e5124e4ca4e67af9112a791b34cc72467a1f33d614a3d3eab1111124c1fd83a38ea2dd3e9c8c748939c584896541a85114ec93bce5c3393e9c92373448c0c7c70d95574ed2d4467b25) (k 8 22 0x45946b736c9daccbd2be978f9495234b53b1f3119e93d13b9ecc511a3a74534875189da1cab638c7689a64452d6092d304a395a96a72d349d862acad14675adcd128e69a4ec34e8275d6999468dadcdb34cab12d939a6c31068e9aec735826c774e90a6094251adcdb34cd12acad0fac725a9db0cea2ac96a22c12b455b1cb33f97a1462a5d6b72f4c349ca449cb555d3f46d56479466995a2b56648c8f638ab34ca327691b1c6dad4b7448ab28c8f34c56accb74e8ab2ccb749c7c5b869a36bd17a9db04d7146999d6b79489da7f1f48d1b2733d2362de972949622146b72d47f22cd31a69497a99c6e3ab1)))
(br 107 (k 8 20 0x1267991655b2cb530432e5e2ae46bb1e6c99474c51145533314c3214a12a5962a511294ab23cad2d4cb458c539854b2cb575a7c4fa22950a3769569495213e97a8c51c9c8b5b83c94aa324aa9628aba4ea32443fcfd86077536af314cc28f3f49c943bcbd29246979525b946cb18a9c93f99c4576f909d5b9624a58210aeb52d2f24e9f628c5559861da9ca532d5dc5c5a8b727c61cfcfe2d4ab304b745845aacb107f22ebe4fa5eb7304c393b6c938a950d274fe2a23c8b92a5a9fca95d93f12d4fa7e896148a9949fcf58ac7) (br 99 (br 98 (k 7 13 0x9dc7d2723e9da7a4dc945ba7632d8f4f5732f53ba39474ecab2de3e5ad4793ca49ea5299a4a4fe5b1111f54e7245567a3a4e7c9439fc8c2851f445a93f95b47f6e4470613e3f8d6d30abbf96e8bb991f55cbd4470a28a93a73290a52ee529ccb511a78ca445251232dd3e1f8be3fca53717) (k 8 17 0xb79cd4d5b505430e996cdcb7acea7d2cb2a5b452c629545698d32ff97a5952a1d1c53555b39a22732d2862e7cc9c88a524f52923a7ca7a96a52890ab3f93421cab3f9ad52224a30c144a7da660c651466995a55a949694b22e8ea52d32ad4a7f089529543f97c44906695ba4e2dd273ac7c2947da3a4e47565505114ee3f3316b50c92a874749e522b294d1e4654c5b9a71f55d4f15269d1e3b15027ea7295b98688a4623c4f91eb765c889967f252a922b43a39119f894a4692a7f112532d8b8ab2528ba46a92477b1572ad0ea991552e8e91ade3ebb)) (br 139 (br 71 (k 6 13 0xbd4b5c254936bb49c5d93a58a4eb309b5db0c4e59b47d570db8d5a48fd145ea3eb51fd7627494ac55725aed7589c95aeb51e4eb7) (k 8 20 0x1471d4c56084490a50936c554870b0562568c55eb4c4e96262acc1fa5e64d2f4e54b889930d333c452f3b89f8fc7719c40cbe5a4bd7abb13f24a3acb4bd5d916f328e4b4bd5db0c304a9274b1315d627e9653c9f52d1628b471ac35bb5a604f9697aabd3c2a65a9ccbc5ea7d760bb339524293a5aa963eb7076a3eb30e93e54a488fac56996a939e655844a9e68c7c9195679a5e770ce97a724a65aa5c457610ac52232951d8605992a40a963e4e8a1444775882063ea5274b10deca55d45a39da2951d3b4be23aa5274d2d3026cb51155cab83641d2cd3528a534aed271452b531475395084e97729314ed9693988bac9690a4fa4e4e98ac35b9fc274b1314bb3f8d32f8278ceb2aae3faecd349d47a785eaeced55cd349e5e55c7f8f851d8ad31a6b33cc51e3e0fe223b97abb30d3e87)) (k 8 16 0xafbac4bdd64bd6555d5b51c96ab7675da668a98abd1396984997a88aeccb97be427d2317a55ced43cbd475d896aed86d109ec38ceab833aaea526e5edb0d39f8f336cd327e759a26d9a667b39635dc798ff3f36ceb438a327e68aed3334cdb9b8bb19c7f4fc384a99fbacd336e8e068acf5719d0ebb34c1fd576993a5a90edb0f95d9a6e15bc7c5b9294951509f3fdec949e6a3c7db65e84f95a5ea3eb77c8f99f91f27))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x10021004400000000000000000000000000, 0x2bbc4009000000000000000000000000000) :=
(br 112
(k 8 15 0x4fd761e59669a7c12699a7d7669cac274f2538bab316627d82950d32ee3e5e895165991a4794e4164ad5d94e3caf53b97adc5d869a1c6b1e53e2aca52dd2b4a843ad4d3314a52744e9e49559b3c5b851a2e560f33f4aca34fb5c91a3e9793f4593f4bd2e15a8eadc8eacc5ba5260b5e365245e9672929d1f7587925a9c92ba59394ae3659b1461889918b752e5ea71831ecbd29d2b2ce962b6372951bbc08f5da3669d8ceb6053b13a5d98a8fa1c5da5894af29cd2cf21299fa3696ddc8d9d68fd3d3b9785b92253966cf35d2b17)
(br 117
(br 139 (k 8 21 0x292ed47c77a3ec0ada9d9554e56d525614ad1f4389ca44713042e294916056d128ef16e87198814d49ad259914260ca49ace4822dd572788723cef2e830cce3da7c8f3bc52ada24b02b73c8c723ca73bca9add2b4b2729faca94a2a968bb9a93547d234ed415553f4b434e3eb294fa3ce6ea56d29594ed4552de49470d39cc7c4ee92a0a5b1516b29dd92923e95ce51b4b53fd6891d1cbb28e91a76a0a5b1529f2947f3e47d234ad3b504a39da95a3f392b695c6c48d6e539a72dc195729c8f2ec599a6b7a5ac49c92d76ab6292b52f4798aa3f670a4ac256d1d5b5384b54994adcab2b4b54e8b7589494ad2d4ed358a8d38fba4a9986698d376a3f2f) (k 8 17 0x10f5f34c256669da469f15f9190e7f092a87234aca55d879255da53cfc29e7f570bba38fe4f53f52dda8ad3c2368e177516385ea350e0872cd1ac7526be2acbb1dd47176c79a8c708363b074748cfe0b33388e3b98e9f69891b1d574789c98f4760d774ec12694af53ed34b895a7e8d4d4d353c7c52e6691adc4749f5b84b555aca3ab75ea569fcbc65897a52bb22cb59a8b12b4bb95853976951ac7921d8ed7091a48d3748af9565ec8c43aa32b5382f4b734ea32f52d3f25f1b28e53a3a4ed6e5ec8c608c129da72b589590c3304bd97cb497d2d3950d3f25a9fa732308b25daf1b1624b97a63cae522aec32c4b535cc713d4ad6a5e98663c8c5a5494a56f1b8a8bd11b4e56a1dca760aac499569d8a656acc4394e2cd5691b1e3eef))
(br 107 (br 141 (k 6 9 0x1336789bb3d2f9a982954fc97a4648d8214aa322d535b89ccf418cab91c556a246b12dcb567bbc5baf62ac5baecb5305622d6ce53e5f17) (br 153 (k 7 12 0xb54d45dadcc525ba918ea51b68b0f9525359793b9faae5b08faf99e28cb12b645b6e9e4f4792c49ab6e7e2c559a3d8ca88b532c45addb627c4aaacdb639592be917cde44fb06a38f99189b235b65b99f370ad2ed2a5b96a2b4a12d4b76d87caee5e71) (k 8 20 0xc1ab6bb94eef63d6f24a9bd7d4f51d4312d455de4f89fa7cad3b093156a37789130cb59a88aad4c16d8c57cd5c53ddea186099f2f50d23aba2e731fc29e6e95a2c4bc5459e96cad2a4b44d65aa8cbdf21dc58ce4bdadec6cb52f8baecaf8a336e9e4f91529cc3778454c6948a32850ec31469f1da8ab6e6e26e38d457529e77a4b6328e77d7477cb5151df7b0dbafa9f57918a7b26abc5477b14a7bb67636e2ec70db5a98a6086d9272b54d47153ab8ef5acec2d4c36795694b2a9dcbd2e13d95a5497be5175d8252715593e95176871e48a9da4d54edb6394325267abf2345cff3f))) (br 142 (k 8 14 0x13643b6c8aa7b352f4449d2ac89d95fb38ad304b56dcdd2b769374ad76c70db4d52b9ba9c3a66a3889f31ca5699352a66da1d6f1f0ab5b97a14eb89865e956b76da572f0b74a8e95a5395d9a64dd165a83ca7335254a513d9aad58e34cc72d5664d57a1a6a1aa231cb3590919a916af98e4d9a6e92d22d7128995b3c4d96e5994a159b18f3155452d518cf398fe4588f94f3919ea8cb4349d315638b125ab4af4a5698b12ccb528c5194ab719e5eb4e36ef) (br 97 (br 157 (k 5 11 0x67a2e5bb4c9eb023494a244692acb52959e2b4b5304ab1a49133e2a33d3f76b1c63a5ea3) (br 172 (k 6 12 0x2aaa1cfd3725e8ad252317a5594a5a9772b2ccf90a72b4a54dda66096a4bd3748d46ef0ef9686b16a52966cf454a72a2bb958bb2f4cf91b1c94a4677a5eb7) (k 8 18 0x9ba7e39bbcc748cb39b71746c6789ecd58e31ddf4f2469b92377a5e297478be7c2858e679de979154b49d19e77a8e8ba476346d23a911e4f835d2c5eba59e97895a2e91a7f63779f4479de31c94d3cf225cbb46dd23bd4697a94544c59ba46a38c74ad23778bb48d6e1df4b2af6736e2e8d863d452f45cc514b3a4db8ba5eb71295192b63bbe9f950cf8b96e33ced2958e2dd175d895bbcb751a3622e5baec5d8d24894ac72469796ea30f928d6f1ba7e2c9f8f9a788a98a63d8dde58cbb6783cd8c96a52e95d56736e2e31cbb28e462de378117f0b64b976cf9b93736e7eab8c74adde918e921d6736e2e8d850d515d8ce39b3cb73bc1a576768b56794ac716ea309b6796e51c6e9f770ed9b9374ad2359d9eab92b256cfa792948d1b5b8a7d2c69ba4db8b9234a4c734ddf6d))) (k 7 13 0x1dad3252ef16955cbd69869aaeb12ad2ecf0832cd2eb718a768b327cbd67b1c5696e97ccca30abb4c974ccb5678d35b9de1ac7928c349123c9472b03d6299e5aa7c948d34fc8f76ab58ea50972853618aa520cad2f58e518c72c4bd5589b77833d36b1284a331cad2f5a66d99691))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 0 238 (0x21004400000000000000000000000000, 0x3bbc4009000000000000000000000000000) :=
(br 139
(br 124
(k 7 14 0x35c9b5d99f2d47ced19e8faaaa2cc493a3649d3b33cd79683bd6e6b8bb52ca46ba76ed237471771f43d9ca4942aba7618ec533cbb929252568235c9fd1c6b96e4ab3ced9694d514a2b1eb5d9435e4a79a86c78d7b59db49127bda8a4e58f2d19ebd948a9aed3b8fd2c514aeaaaa2d3c8da7f3149cd794849da64dadcd72b4b525abb76927ada3f2f)
(br 143
(br 117 (k 6 13 0xa11d43a93b31474b5aae13bbfad6abacc632ad0f670b36391e2cd3e5389f55c6b29da62cc635dd2c5397f1ed576989f5dac41d58e5897a6294e69ba427cad2f5a72f) (br 112 (k 7 10 0xb3a5eab9622aeb11746b96b4cb1aae55d395be5e4a497ce562bb139b19662aeb71fca39029f29da74b1a67997643a973f0a92d5064c557a9ae6918abaa6732c6630b7a9a0c4796f235d8ad5cdde25c9f28aaba72b72c45b902c12f5a6f7) (k 8 23 0xdb2e379524698d360e5e79ca43147bd7cef449294e72e5748156c9462cbb17a911225d9a4963dd2b166d12f848bdce9b1868982f73a52f166db398e91d2a53e841b1cef2f4b72ecf32cd0f3109cbdca2a732f3a6621b67ba5e79a7f455ae528ad3c44ae65689198a2b3b1766383a4fe42adca92c4cf2ec69976972d4c73de9e3dc5aac54b3a6c6bb94b9d8db3cc5eb4c698f29caed221455b96648b4cc71226dbdcbe2db291454ace4e91d22d67291348bb25cc72d434cefbc8a93bec62d8e2913985aae6f72529c8c64c529a99e6bb2ccdb0634d6c6398fe5d5a55b55fa9966c7439311a677ce479224e94a4fb1d)))
(br 94
(k 8 15 0x1c2a918675ba4619d77914d385415158a1c347589ee67d244f8ea568a713e91ac4bb5154b4bdd612ebb27ca73acef16b50dee58b4cb37094b4bcdb61ca42a6c27494733d5ba48e936c9fafe8db8458976eb13f2794cd44f956479de6d8992a579538b34b4db52c6196e6da9e525e458a5f295d9352dd9e635794a57316f53132c0a8254af25352f4ae52d37bc7450ec656a5658c712cc9593e56a1c6da464e5852d1e4b0a8aa95e4102bb19e9154d043036ba2ca63a525291e4db6185590e5d93e53ac44fd2dd7150a76da5274a5e152e967894cbd7731)
(br 150
(br 66
(k 7 17 0x2dcb30414a53138542348f729d1230cb34e8ed5292260d24629665ba92489826d27295931e086951531a4922950551a4a0db545244a5386924ca62810d7508ed9d8f7294d721d6e598e1608a28d327244d762aa430d6e60966d1)
(br 80
(k 7 15 0x294756048e872476e270aa49bada23af7594edb093389312589322ccf334d5b164a9264a2c96e3790919a952e9162384d76784ab14892c4d1a3945295da2da48d2cca922d6ba4b18a9ef491d6cf98e4be8a53cc73ad45b694f516ce28e6bbacc72d7453ce925ecc73ae6f290e94bd9e33cd355ceb58858a974762925b2957244c77b979644a7db56794ce46da2a34c4daddef31)
(br 59
(k 8 20 0x30c4e561a7a56adc7458a5e7bb848ea4e4bcf7709ae61879a5e9b2947ba5ee135d2730cb625ebb3dc79b4c021c2529ae93ac5674bce93dc2616eb3a4abb3045bb4c4a25ebb3bccf36cd330c6e2dcc3262c124dec3ddc2619ae1d26db0c9b93a979eee1162b392a6db5ef625e7bb84d71ef3118654c9f86182c34c4619665b9172735c7bb876214ad71615369eadc7497a4e699eee1c69fc3de62938f72963a2ca97b3d5b51cf7708d343852aecd330587571762ccc32ecc1a5ace15ab730cc0a7ec574876d4c62b0e5eeb05298a56aed273acc134c87a58bb33cc5524f34a52a3b529979b67bd141234bdc28eac4a729531679d66b95a25f2522c755d9a26d8bb344ad2958691)
(br 45
(k 8 19 0x74a0c4d17c6b314712cc678c13cd1e3892a3ad662ecf735c5f1ac748bec51c46dacec2532f23ac91384c3a4ace30c712ce4a3de6213952ac4611c479304913a462aa47ba66c24c567494315529c9d23053361cb9943dc69266e2749279c93913b9cbb4f72962a68a9aa9b29aa8979d2cf2eced3dd15b08254ead4ca5791ae93bb461c54f7a4897b3cbca72a4bb497acf29252a4c566e98a6c2c49d2a59e779d64eceb33ca93bda6538d7608a51d2a93058e35c6b9d76723a751c275c9576294a73a5868928e35ede2edee31cf7bfb1e2f89d9aeb13dce9679df2b0c32c4bba3858dc5411d3318a8b72edee49d2f4e5455dd4d56c6b9c33794ab44d57b49cef2dc77a1e969792a6d9eed1)
(br 31
(k 7 19 0x709b45920435d766798e225271eee135d6ea934476a52a49129ca946396699314c1036b8444a96ae75ac4136439ae62aa475204a522499133b13f9314e474a7357248bb384c335cda204c53446baecc3489494a68a1d298a052f122ef345d611e67a7f4b36cf73a58e69)
(br 24 (k 7 14 0x4e5293a479a3a6b8619c3290bb54d85314e4e9bd9fccaa628e9c24c51d384fe294e11b8e92653924d5ca48951ae966d9ee74b1cb387f29c8f4fcd758875585394ad1d748c397bac3ce52a4d14638a5385454c692295314c8e1475319c870d54a2d24d1949d24d) (br 17 (k 7 14 0x224b10fe1b71a16e9b30eae639d71d0d12a63a5513254a52a4d145895a53932e10bb56983310f752cb136d52226923acc794a7230c6b4ca945d8c335c779a37b133b13f84dadcc33145b98aa92ec53b06ae524a7b52449a329a285f1bd2f4fcd729cef758ab0e229aecd130d2217c2cca733cf68b09f3b1b6b7639a49f) (br 10 (k 7 14 0xeb05d98e8735d52609623a5031d15268902a4a94948874bcf73f9294e6f6584aad2539ab92975b847b9d33118954982628b229692296524cd148ea4e709ae6191d35c6bac298a737b14a40932a4ec4fe21c79a3a7f23a709866d1e68ea7249ab8c52acdb262bb34452b0d2225440ac461ba52f7584ad2cdb23af7132e96394923a97a9a79ca68a69) (br 3 (k 7 14 0x31ceb2643455a608eb58863a1cd754c746887f31d52a4a9419ea9264da2492f3f9d6e11ee74cc44cb124d55556e52a4d1426c894e9a25492e30c67a5ebb1124c9a27f17669894344fe4a8dc49bd8972a4bb30493a3ab8a627f1863727249ab8973bcd72acdb344978a6bb30d2212aa5bbd3f4bcd1759894c5492ceb6a92adca68a1bccf0be3aa77571d27bdfcbf94d6b0fe67add8e69) (br 52 (br 157 (k 4 8 0x2ae63a8aa92253118e75ce4b0b12c0a62e9) (br 171 (k 6 11 0xa5a7ea2aa4893a4709ee3ace1a39dab7a9b49147a4e245b545a4932cc85bb84d154a3b711b62a4997b9d3311dab89eeb6961226ca4c68f39) (k 8 18 0x1371ee97d24b1dc5390db9ba363be9630cf397a7e9b079d555b948a6d55259ca639708b5d8b23a9ae8e875aed4735e923de6230cb33ae734f0f7a7a72b89314e59e77cac3cceb94b02a4a62d1127a5a369183aa4a5ba6c549944590236a252b3444a9a2250ca44a56688def61362a4cacb9a27f248c52acd130cbb4886bd3cef1368f4fd2f345d669d7f5ac69986b763e3c47529604b1b5371525120f79ca534f329a95b5676053749571525364a5a29595556d372969fa6caaada9bab7974c45d9228e9474a4f79ca634f1e6d14af57c71ae618f3474d71e66b9a37b116609a6058ca3c8c355f0c2ccda2ca92409a3b13f854932689fc9230d2249cc335d8e0fe2fd3c8f22aef4fdd773))) (k 7 15 0x35d3b3ac1b459204d1568871cccf2ecc735d5223c9b124d73ad6260c745497649cd73f8f7638b175a94a4a72948871e52f3dcfe21d2f2c4f7096e61b41d4d481d8949248a9625294e449bda76585895047ba8f494e6ae4a5d6e11da14a5d98ea9265497b9d3311824bcdb548b23c93229692526523dced3167745)))))))))))
(br 66
(k 8 25 0x1693dc91a7e079345b67bd1d7793a760eb1a275ca9a45567493ac675e147d6349d9d6679a26198abab0a910c548db46d9ef45c4927515434dc68a9f3be88608f2548fa02522a2e242447dc48e42113bcab1a48a8a95a078a2569db6cf7dc82468f2735ceb4ed3716bcacaf5a49cd73adda14b6b9e669516cb49127515374edb6a59ef41048d25792a5ee3dced9785496b1527461b3cf774cc4294c17b9d33922a708b1c9c70d2cb5a5e5acd1aaa5679d156d28aed26275c545a98e75a7f4da48989d715514a59ef4dc088aa7c750adcbcdb5ad4393a375514a70986f31c2a2ce6cb29272a694dc092958531548b4ca5395152a40895a634756c98bb45b96af7456ae224755e4ed456771d)
(br 80
(br 152 (k 6 14 0x33c7527467cbd1508ed3d613449b5b8c75294e16ec7558c75689f1ec9b3bca7136b75a982f711d4e4ad2acd114a3aa3a4dadcc17b8a72dcab344c12cddadb) (br 142 (k 7 15 0x1123ddd256d3b4dd25b48adabe92da722c4943c08cf3b515b0cd5792f29da2ace8b0e25155e6af4519e58d344a9165a8d346cc755d9e5cd4e305737bce422459c29365482a6d2a69d6552d515b992b29) (k 8 16 0x16463d24d125e534f336d475ae967b92b1d7498dd747594993bb434cc7618c71fdae256a3d2dd670870cfeae384eb8d92b2949116e539a6e17b862aa4991ee76d256993c942f33bb8b3aabad21aeed5e55ba497150d6d59d5b0db59cf7b192f3de5659d2f6bd246b96b4968f8194d146793a5898a29459244e149deeb2860cf75bcdba7d74a6db5435952549d4594ce4274709aeb1a398a5a6b629491385277b9da52d1b322c2adab496ae1116224c563b5cc0b4a9ca9ab4c9ca598f49286c0a9a9cd1653350c72d6924d46998e76acb492cab48fb29938f752d27a292224e959dab2d24a98e9a7a4a95a6ea5ca4a5d15d616e63a1c399d6b16b97916f494a45d1e44b98e5a922e91d2a4dd58715)))
(br 157
(br 52 (k 6 14 0x312a9575693a4a19c29fdc456cedaaae31d23b4d2d275abaa5d24768a962acb4529e33c679826d96ef73b64b391eead9da47a3b3509cd945a9229d7b9db310a92ccb14791d4c59e51d7135e7f15) (br 38 (k 6 14 0x1696257111d5490252ee3555948e9a34d2c295a97490b7345eea499e62d142ddee62d04476e2a49a33914a5a4d7c09c28ecd4a2b028ec547b8f736e2a4d5db31) (br 31 (k 7 12 0xedaad2d271ef4514b5159e33dda5152f628c72ddef251ee5894562d04344ee33c5bbdced92ce4a3aca33cdb2dcc7595ee76858ce58162cd4b4a3aa08cf1b73f92afe506ae495352574974a8715165678d6308ea8a9db31) (br 24 (k 6 12 0x11d514aa8ed92a8b693a47699e7babaa58eda2d247b98b4103e94af7594ed92ce452b02708f73b63b350c77b9db310db3ded2989755fc6bdad43a48c3475d315) (br 17 (k 6 13 0x14b49d453b431deead8f7a396252d3f679db251624fd4562d041b5493b5b95964b39162629daad8a5386cb353265b8b792ad6d7afe6794956e7ea7c54358c23aa2a4bddb31) (k 8 19 0x688ee69a87495a52b143a4c9ca1d04314a2c553e456fe3b6aa3a8a95e4e922b49a38b530d2226dae45656265415a4a9568a2a7e97ab6c50d34fa7f153b4cf19e559b6f73b87ba7cef1d2cf4bc778a567a7e30e5e7703c94c49d2b4a92674e90ef4960447da62b351da3df72b2ce44ad551dd817bab6a38a2a4fb9605da53d69515815e5418ac741ddee34cc73dcdb8a9395252f76cc42fe74a7f8924eed59543a4a8222a7baa451491bc8b3710ed3dd521cd8458e2476da43dd3e5c6c24fd5d4568e6b91595d2440a6495ba64a624e95a549292c08cfb4c566a1d2cf28ec514af73b4295efb95967251ced455796248aba4a7a87398e8cf1ac612747b9b71525ea4bb66215))))))
(br 164 (br 45 (k 7 14 0xd716262acae125eeb1634fd2f52dd6709473ce4f292b626cd14acf394d144792977a5f351ae709d6a2ce4488409deb11e48736cc76ba8a6183fac458bbce952c8f75c5425479ba5365ccca3be563dda3310f7939ae4bdd64bdc229b27384eb948979b67bc968a1ae70a4f25a08a549d459c8f756d654a5459a82ed623c90e6db5d4530c74bae2a1db2f36ce93de6277) (br 38 (k 7 12 0x52d355524e759af250b51b48da4fa56364ae114b4be526d9ef4524a529255a5c34114ac0870d2cf749e52a2cd4a2ce4949da3b49d6daea16a54a6c5493ae17b8a974cc4759ae52cdb3de8a2a4f73a66315) (br 31 (k 7 14 0x3852f16a6196f270d752d273f8e15a9d7290db3de4b4529a7598d24e6d92d0476aca3ae52a2cd4759c2a2ce42a49f6b8e975c543b65e8a9b6749ee2d52331127a399e385ee76861a4eb51b449d3f58a5ea5bacc79495b0f753ec64396729a28f70efa5a8b299a8e116b275167231cb70bb58a9674922eb0bb588b7a59b663b5c5a966c38a8f70e4750912ddee74c544392a7bbb66269) (br 24 (k 7 16 0x35ce13ac93aaa384c349d6a52d3f49d817598f291e7452ca49cc71df4b94a8b351d6a2ce47b8723a8534ad3a345db31176b89867584491eb131c63b6c796bc542375d5571a9796a2d69a758d73ac7ba5ee1928b33b537a294d3ac759c325a08a56958138475ca5459a8e13ad459c876cbcdb3a4f7988589b6d71d2c326a74bae2a77) (br 17 (k 7 14 0x1273b4f712752ca5c68e15a9d7290db3de4b452baa69d624f8d2466d92d04a39dab2a52a2cd4a2ce4618db6b9d7150f725582408b21c9d2549233128e678e17b9da35d2738497a7ea5bacc7948b1a5679ca68a594ed0efa5a8b299a8c3384eb516722442ed62a59b663b5d4530c2dcbb58a96eb8a8bb29c750c17b9d3153b66269) (br 10 (k 7 16 0x1650ebaeb14ed03f98ed730c95baf12b2ae31522ab2d147698a244eb5146db5cc38acd475a8b392546794e4ad3a3dce98a9db311ae19fa95c4595a92f3a5d649d8e58cb33ce8b29048d04ed5964ea29459fa6e95891294d71d297bac589ee97b846d9ef45928f73b4c5594488f36b9d661c566a384eb516724a8b5294390f73495274a75153b6621ae5298670a4eb51aea6a5e7f3ad453ce5277) (k 8 18 0xdb3a4f73b565a3c9cb2d0c93cac52dd661cdc3cc919392f758a3cadae2c4c5595c32522b4528e769ee244b3aeaa59d2eb514ba88fa598e6db5cc38acd4529ae709d6a2ce49519e5389b4ad3a1a2b52544da74ea4acd10a7488fa4dbdce98a8d1304f776cc4a5a4e1669b152654ac618da893456a3a474d749549d3f1d34b4bdd652d273dce95358e58c30d76872cc833ce8b291b67b94b3ace93de7e3b4f795a5e384c31ae709fc8d9eea58c393ad474852c952fa5bae52296979b67bc968a534eb1ae70a4f25a08ed3dd471c3650eba5ca5459a8c3244a535c589eee13ad459c8b72445890e6db5c5bb1e749b6c3157a589174bae2a0b7949db2f45494ba4b191669b6c2469b5d9de539b66995660bde6277))))))) (k 7 17 0x1475754f534a39db274bc70ad275cfcbcb1345059d2f709d6a2aa5991ee58a65693a52792d04709d6938f72f3478ece47587baa53970a4e257471a639bdc3ded35b8ecd43b65e2463aaecef34dee3ddb63ddd33124e92a7e9589fba4bb3de6315)))))))))
(br 142
(br 141 (k 8 21 0x1395d9a64e52d5b93d2ab693a5992ab514c5532f24e7bd7c96926508294ee5b9564c6a6bd8b65889329d6b5714e4c92e49922cb0d75b96aa1282a8cb552cf13751d9e32d73afa2c1532f6256e53c3ac9b97adea648c3cadc24552748f3350a91e4e99adc59ebd03ba4a30e7aa7d1c5acdd9e93acc51c5eb1298aa3571d32d5cd9e2aeb9cbc5d96a5eb3ca77b8304bb54d5c8b1532d6bcac6194a658951ac9bcf455ea69aa572f67a4ed1166688439362a542b724450a72b5344d30a15b9a668934599774bd6e5b0a15b9395a9a45b9a677b98b734c9cad50a0b35599eb53442250a2d8ee498e13acb2624d2624f2b7ab8a94a449a6a91b3cb30eb94952b72668a99ed35e8a993929ca997adcd316ecf2ce5aef) (br 107 (k 6 13 0xab21c53ccf9d867aa4895c65a29e67aa6af2b1571eecb262b4b1267cecb0adb2d548a9206b2155514c4519ef69565421ee9daa296aa5633507724ccb4f8fe4d51edb1292a5421e5513deae30e5aef) (br 103 (k 7 14 0x16294976793a42a67a7b9624c8c72edd22c4f2911d24c88f344bb1e5225f0e23f9de688c734522690d38f952ab966639a2779ee7317a499d296996ab8671ed573ce564de8634d6352d573de762ed4b31e3e871359da569194b4f4b14a66e4d5234adee4cd3748dde9b0e9638f269976c3) (br 119 (k 6 12 0x28c94a6ca75e89b58b6c5aacc8f95350c34d1cdb5eb4cd10b349d563a52d284bd91b1c9693691a3e43adcab98e4b4852d4a12f64e3a53d36e6e28c7317b271fcb531e46c3) (k 8 18 0x8f36c9b30ceb044936998d7373b4bb4f8969973748cfe4dc9ba4699cd51e4ecbdaf8478ff756ac9bcb4c1546ae1a6874ec95a6b37a7b1c2f4c736e6e95a9c5ba9e48d5f156afcd49aced8e4d4b15e9994a5a216f6f4d49f6d8bd4ecaf93ea795c9c4f912748cb2d4bd13ebb48895afe74a7c7f345d62ecf31a2cb36d0e16a53cd4d147869a7d533452e3a435bac4b6f29115f49f06598c63f9574b6a68763874a62a324c5da975317659d8d6f1f07d26d7a26aab51d235d8ab21c8b6584d4638fa1d235b851aacd32dc9a9a6a9ced4713e9d93651acf372b24896e4dc8d8e16b1f1fc9f09f23d52318e23fa4e910f244a527d26e93a769b6d8bd2acb51294faaec72ec60976639a71f17669d3e56f7)))))
(br 143
(k 8 18 0xbb2cc29c975d95a5e996699ee77a4456a724293a55cb54cc97a66f92f576698bb51cb34ad292534b2052f3e4956789cac6b72cdde0912d552bb7bb845b9294fca4ace7c97a95cb5c27bd3c7b9df270b334e8e77abe2ad8b97bac33cef36cc79a9e67693b50458e8e31d23351b669bce4e0a49d2dba7ebeb1a573518e29c9731c5d5462f596d3893b5a7e6b470b1224996255931ce99acec9aa56479a2778e963c8dd715)
(br 138
(br 117 (k 8 20 0xbb1d4ad095ba68eaca6a76874d1e4657c8f4b6ae1669bba54ba7b1c4d4bd31d3e2f4ed3a92268ace56a572716a0ab24d623c90eaca978f1dc8b16e5896a9f2477b2377127657e6b6712958a9646d4643d755227e5663b5c48a665b93e93853b0cc7959ae09f5ba6f635fc63cac549565696a6389358b5e4624c9135d2b2af274ccc089a2dcd73c9a323a3899564518d64c96323a09332d692a669bd1c6198f2b16263b5e52ef) (br 107 (br 148 (k 8 20 0xf74fcd4a2cfc7b97651cac27d46c7256db08350926ef0c79f8cb4b53b6d8224b210aa4db9a9734b5de2249ba48a2adac6d258f4ee574309f3be9e98a565953b26b2da1eec9d92665a5bb11b663a4e9198f5ce5677863cd4db11263d24ef4ae87a726e9fa56938c79193f4ad4915335a1e745167e958a3639b628c8324dde36c96bbc4dd252ba1e4c9fa564b4cb4f93f1a4cb4b58e77863d24988d2a94d687890db4fcc79b89f31cdb59e4e919de4fcc70895cd96569269db6c96bbe877f2966d98e77a92526572524e266b152c8b21e7e4fe6a4ce562acad2764fad5b6f3131a4a7e958b733ddf1b) (br 121 (k 6 10 0xb10fe47a8d4b21c4ed62a590f3f06f54a472b19e659873524ea0a6a2b24ba76b1246619e4879fa7c1bd5a1fd620dea927c4fa8d8210e559373f10a7f27d6adb) (br 145 (k 8 20 0x1563aabe897793d9fa562d444b049d6d965143376945b63d24b0a560b7c195667bbc7baae5dcac50b1cdba4ea41572a5270399195505de958c16d941639643dd3d16a479865b982db4acbb31e926905bb6d2b16eef2ee927906cc475fcdb349039559535023afe6d9a481caa6ab2db433d3b9b8322da4692162596f58d15667963a9cc89faad5f0b1a48f2cf4ef12276db4f68a15638a4545a09a9664abb325510545a8aa4a08db173a4a45a94ed4f2936d515521b795594a1b02a2d04b21229da9f956a58127a9dd15122a45bb6c50b4296bbcf37915233cb619f612b77555ec659d5f4fd5727f4fbc92b5846b56d4f1e4e359) (k 8 17 0x939ee9f13d57266495eea4a3c61a673f04fa0542588ef4ecc736d991276d98655a769fe24d249d331b669ac8db27c4f9b65a9165dd64b22dc4b686498e699b3c508ef5f126db2fe4fa9e67a7e99ced522d65dd244cd1b4ee92dce05bd14955ee2408a34518623db653e77a915fa4ae3990c39ba7e8da4e4fe77891b6af95f53d3fa2aa5133517f4cd254f89e5251e9f8519069993bb4aa424d2d5a5514c5539908350d53892a2516d227769d4b3254a249d8b54891b23c4d2ecfa46c8f2eeda2669f0895a91a48b6cc7c094f98d266b4711e9f82454554b2c54d94934b46157548b0298d25599ad044acc7a4850aaccf54ad221c510b754dc4a7a7eab0f754b3e6a4ad3f50d374cca4cd6be19ea3cad33ac88f4fc5b8a94fd8f4f33e762254931c33d22a2aa682ed)))) (br 97 (k 8 15 0xed0d3a3cec234d3439669bcac28e8f2312374a969e87f6dcfca48491a49917729438bd2ccf2358b52cc59cad23ac8b334cbb74b3c48d3f63a9c4e97a598ad6d8e9244ad58e7e9593f17a9f634912b52b63c9c18e9f1a2752b4bb9b8c791a3618e68a6a9f1a2752b64eb70ab9572b2449f518b9cae52398fe25256cdd8e9f85aaaf631565e94f2b17a55d1ca195b2993929a080d69fb1892d8d7b5bd45a395a95a8c58cad53d43939cc569fc3fcfc26ee9a394695b1e46ef) (k 8 19 0x4cc4ba6653d8eabb3c31c9767cdc27db6a79465584fdc44fcad8e16255cac7520c9f1576367bdc3dcc74cd4f4f90667adc4dc7526a79a450e4d67a748bb16a568a4997355da45ee4dd330917ba7f2b2b4bb13b4fe6aa0a6676d1d8e2b56e0eaaba5b2b26e63a45df31256569e66597f58d2b3cc76a529a9e687ac89da477f27b4726a9dcacf3a289f3b49b17a591d4ad4acf39885bca53548d3b276919d5631a6b9ac659a874715f9aa772b3cc822477f58c750c71d5a6a1d1c9dcacf32593b48cb4a66abd8c69a874726a9dcacf32a8872529da8b8d0eaa1d1c9aa772b3ccbe4eca18eb4748cf33497f58c9dcacf339818cb34f8ea870d336e6a9dcacf33e8a3d8ced196db0eeab8a96598aa70bd5ad4351d575abbc9193b48e5a9fb1d2327))))
(br 107 (k 7 14 0x49d4f1414a69e48d36277532d2462d4eb4bd2794cf4b9a5aa7cc49ec941124daa52d25296d1c14279aa54998a5b5727b37678a8ddc32ca154a933197cd49493d3b475a4f254d4979e73154cfc4bc53d71a3ad74994a6a92931ab845b3d4f96cac5ba46a9a824bd230a15195245adc2856e97b045bb3e522dccf2d6624d52fab92312f5195245adccf2b428e4697b065a4f4f733cb50a991b150aef) (k 8 19 0x13153c272f92f5354c5c24d4d15298675cbc3e4de3e4fe48e7e0f36195abd2a4f9979351f268ce4ad1d56f27098a9296ce458ab5c25292925292a62a09319c95ab71625b9394ae52a775931163709d6832b5662629369bbc74853d2ca0a6a95a52e92533d0d12a4bd5d94e559965a94a6196f2f16a55a725b966ef0773bd7b97a96749a3379884d93abb2acb32d4b71667cb0c3a662a5a792928e4a67a53d3dc8a1c9e9e44f68e9b9aca38a94c67a77e0c9ea63751229512b4d53796a52b10ef4ae529aa5a98cbdc2cf17767897aed524a97a29255d2d95aec5db44ad30662385de4e47797ae12956e658b72ed3916e5dcc4cba7865b452b3be4ef7))))))
private theorem closedC2 : ClosedState 0 238 (0x21004400000000000000000000000000, 0xbbc4009000000000000000000000000000) :=
  (br 137 closedC2_1 (br 136 closedC2_2 closedC2_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x400003104000000000000000000000000000, 0x101c400b400400000000000000000000000) :=
(br 135
(br 139 (k 6 15 0x2c42a5431530b5295a609320b15cdcb4349943ab91557afceb050a6ceb2bd8252adc5796699ae48597e5b95e24d0d4e52f7ba66cd) (k 8 20 0x2ecaf32c2c5965799e991f43ad6e5f99eafc941ee99294b15f9d6568eb5b95e32d765c8a6aca98c944dccd9e60aa411a42aa596569828b0cb2bcbb33d3154a547d94ea7a4a19e52a645953d67a52589763ad965f95f259facc47c50d1f4ca4d6e23eb75c95e276509269b2e4872cca716e53abd823e8b707b926992556e4894259b343e95ec1658668a718562458fb79189b4a3294a63252628d99733678579225c96254a9c7d233255fb949294e464548a758b2ccd305ee4653b4fca2abf695b4a7ce45394522d23bca9f598f858b2c163458ca86bf9992f4ed615148da72a70bf2a9728dccc47d65a1abe57ed254e732567c342fcbb32d4e668579724553dab9614f676cf15266b2df721))
(br 125
(k 7 15 0x12929f0b2872159caf29e92a7a99cd52b26a93aa6ab9352e4c18aa571f14f8aa561dc4f4ac95d4eae59a42cf1274cd6eb3a3e67aa695cdd2f058aa4813965e4ae6e60a4f1b44c2bca79525288a9fd1f24d5ed35b92223ed35c9565991e14aac982af4b4a114260973150af94ac450c2d8608958d5ea9c7d9b17)
(br 137 (k 7 16 0x9fc2c2844fd56a92b2af11e5495eb16593f4856e5c8cd5d87d2dd82f70b71575ba16a1a730d668b5c358227ea7b2d522edcb1f24b2f0af3dd0b25a9cc7c4d916baaaac15b8cd1830b2c56647cb15cc5c5b85296eaf42e2ec316f4b62e30e4295860aa5255b5197b89fadd5f54d6b50d2545e3e25697b0e2ad7) (br 133 (br 143 (k 7 14 0x53d41435534d52b1594f5695ad3256d53a0832cb1698de30916b761c45d9e9e0fe4fa9ed330469956bf3ae2f3f282504616556eb58d333ca3a794e29ed33ae2f57196678cb33cb92a66a19667d055f72a5727) (k 8 20 0xa139459a1ab3d5ccb54cb3916a9ccc0bb30e6e4193690d5cb34acee2574f594d21ca9aa1a95d3d422e4a92cd0a65b3c509432a59626e95a9e598d2a0d5c598c32cd4234d9459a14ada573b162cb67cfc26f655049bceccb86865cde6a95a42434a94cc5898290952cb262a7ab695cee7ebf176539a6166cf2fd0a10f374ad264cc5999e99cdd2b5085d99e5bd044d91e9597f4f4ce7629e6f152b5962509f45596e5096658a6457c8f5599e5f96e58ccca765bdc9d9969aa7e196a9b9433d969dcd53f9b93f4f43967b57a78a0996cf95c9c284b9598b7669377591e4cd3155c5b2dc9ba8695a858613eb9cdc832af2b6992b50c262853b96654d957f17)) (br 138 (k 6 11 0x1ca599279585ba7a81645614c66b4f0c1959595a63f6b13d9f9ca90de416f4f4fcb152d7e4d53f47d8317) (br 158 (k 0 0 0x0) (br 134 (br 123 (k 8 17 0xa1304d32a4b74645296e408e2468a94c88d5c8b966852932bdaa4d314a5cadc8d27297c649a0af2ed4a5b8e266972392344b7919ba10a3136a91192a54aaf25c4954a3ea44995f88cafd762ec8f9365fadd9a264cd29dae2acb716e69235828904091ac1d099a679724c8994648dbc98426abf33c8b916cd5292a5b996469322ed422dc8d5c9d40e5a56991a5496eb6a322449ca82b1e34a35ed57233450b7a0cfee655d634fd33072d2a334514945554a2d0472a8b5946502282acc7ca12bd2e4e636b115356d7322e6ea78a2ab6a753e5e9da4a8b989264a7d667e29d2545e96464b0a339f233b52c28ca5e664d63765) (k 8 16 0x4aca7ab90a132bf4652b6594232ca7d5d3b97a7e32d4d4dc4bda6609169329dae0e54990b652cea1ab695d5e2f3308dced8155ca0ed490e5d124e51b65d6246d21d09392af1bc692346d2bc18acd6c9fc8c35c9b29d5e3b9271bbc92f246a7a769bcfd572e29aac31bb28d70bbab9969710a49a771b1766597e551429aa7665b0e66cf125505765e453ac4a7ae765699257594f2054529ea2aa7410bb33eca516f229563599f892a9f45b1959504a797b34d5f4d68345ab850ee2c0919bcd14b2ad6d0da56d165b48c1264a1596e33512b38aae516f29bd0666159529425cb1a7506b6797e1a48d6094266a245c98453d452144d14491b899a53f42a094f2fd73791561dc8f2fcd7b9975514b75652e1dcab35ac6731f)) (k 7 12 0xaf3344da962b655c7c5f26cb366adcb91f4a7a6aa6a72214912a53516e9a9d529989394fe4a0e66b24c5b92d4cd524faac7b8f899c653595afc9696e5f9572853349d2d9584fec6bba9e39aac7b4ae3ed3))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x10000003104000000000000000000000000000, 0x4101c400b400400000000000000000000000) :=
(br 139
(br 107 (k 6 13 0x121242accfd630fe90b4c53d3f56d535b8b76696a8cbac96a924997f3314b5b98630cb530632a192d30e4f134c4a7) (br 95 (k 6 12 0xfa93214750b349a74992a63d93e85a1ea513624c9b5b93534c55adc4f8f6b2a9296a6dee2569347e162ac9f83b343b89b2661e8a8a521d152656683abc8595ec3) (br 97 (k 7 14 0xb693e1fc9fbdabc56ef72d2854907f57902a4a5b8d25ac6a926d166b525b2116e53869a9e9e4789a96e52a24612c4a75794f2bd16314a74fc1c14a295626296a69a48b725ca714e95a6e9f0a74f8da40cbc8f5097d2aea5394bed950b0b12d93916a584498aa551d2d2dd5f13) (k 8 18 0x1170723d1315d4d4818393e89b041dd8a3f93a499075293e3149f58a2a87abc970c55593e52ad487aae4f82347187a263da949f5792744c87a26eb126af608932aca55aacc127a79269b8ef491621a5534ecb5d6728478c64dd3d3144c24cb153c8b2991e4d8eeeb55d0f5791349d6a24c26e9250a5b27069154b1a7ab298abc6558183a1eeb15e8fa9a96c4d82b7264478c549d3e25c9aa7d1a44c5aa1ef723d4a09b87a4c21e9b46a82348ef4941c89ab683cb51f5b85aa42b30b77bc4d075589b27c4dc4c459564dc1d0f12643ca152acd5e23c9f25c18b2d24e2627e0ea4add0f11a52ada93a6a43d8a85acd2b75b3429ea720d1f75949938b122452b158d49d317d89fadc758eb62aae90abe0e7b898a6d070ab234b1839075b93eeb6089fc7d2b12d5256e26d5f0715a5bbdd9ad3))))
(br 114
(br 137 (k 6 13 0x4c8faf718a449824e95927532af204314b132c99294cd87a6e7bacc32cc17baac858b12955e9b936304ab294b17baeca38aba964ec3) (k 8 17 0x2c59e5f96e65ced3149c56ccf32cbf1595b9665f89329d8256cc46596667c9d363e89da4c60adc2756ecb10a4e91226d459294ecf2c4658fa992fd5e1452bb3d4dd32534b79268d2664a99adc10a6922481928fa99b145696727668b32c53316a514af5389dc65513eafccd52c3c28cf767a7e32e1e182b332c4299e699974f1969d9cc9acdc33e8a9ac7c7d938a7c7ca723e3b8855994e22ca758b3c67a6653aecb55287f26e42a773f25c2de6e9f4bd270c8a656b5054f5b9762dcc165c7c4f5375b966998fb0f13d26d6e6290a50566cf6693732c4ad37594ee2d90a08f348693e90aa5234591841a54ab1a4996cf0d29b9371673f3b996b761c2d3909da5a2d53b4b536b7295231972193a8e57a5e9f893962a53063e24ca72bc5ba4ea28e65194e57b147d09d5b93253b2ca587a36fb))
(br 89
(k 8 18 0x49cd71452d4cb4ca4eaf06092e69a4942499961825298665c9d4e24e8db349ba82bb28d9e2773f27f3724d7e49ca50695ab35ef0b4e45b94a0af46aa2315512dd4a5096349928eb4dc14a43d24856299657d3d161265891aeb2bc4e976a55384bd652309562936932956a2bccf4c8a528440962c532cbf0a192b34b51475655e50a7753ae8a52ec196b77595e52a2c292a5629625b857a92a5284b1a8c944d95e65a64b59fa430f19e53a165b8af4c44ed8aa549e1e9bbec578c17b8af2c5ae2b49b30e42304c7b5d373165713)
(br 144
(br 64 (k 7 15 0x23e509d69da94d743cbb05dd15335293a53a4e6bb3c41cab4acd7998faa0a362de2687b344e94e55b2c938a114b492152d8391a295f68aa368985291b072dd1346d9ac310747d4a8d9ee87a2abf1865f9552154a44d0f6691aad) (br 79 (k 6 14 0x19a4a8ea2ea8430c87afcd238ad44aaaa5aa2a9d2b45396e939275b493a569bd55355760e51454d4985a6f5d8f9ee49d3b7d8bf49ccd878c389a94295866695a8d) (br 59 (k 5 12 0x2bcad35cbb0af29e8a6bb3c16f074ae66a0a365062687b3422a955348d4eb2c33e0e89b0cbf) (br 95 (k 0 0 0x0) (br 54 (k 4 7 0x34adcd719a56b4ccf30c8d) (br 49 (k 5 11 0x12ab733cc319e899ae2bd9a5a9073ed135b986a516a3897444cfb4550f5b9867515a8d) (k 8 27 0x5595510d2d4ea54a124eb54ac4e90f5a86a32a8b4d10746d9b3516e568a75d99a3e8a18faa495d8f90a4995557535508f3073dcfb46c669871343d16a509d2d4654ad354a8845b99e528b4390cf34cc35285b92f42d9e6ba952a0c346d0b45a1ea56695a51097a16cf1f5332ac45a66b735d4a668932956a5697447cd75b97644d0f669867519e4d4896695a61a345d8ea1ae3a9a41a52acd0ea0754a9a59a168729d2b4a15b8a72ed9e618c3274ad4685251f21493458f238c1cf710b67a7661bed1b08b6698713528ec116a54ed766699610fa2a6653a949d49cd73359e41d1b4550b619144292d4552a3a91a43d1335cab15eb75298617669294c35a90746d0b43d9a5693c4a8ea5b91a09d42d16694cd9a6185b8f6692ec2acd2cd24cc35a8955b5453355a59)))))))
(br 149 (k 8 17 0x9d9d6618af22def152ba2a75d5ae6b1f4651b0cb2fcd31495f99ef74fc2cfb20e9b9ee235af130f78aa4a4d63e8ca3633cc38590751d373dcd7899f6590f78aa3e8c8f74ce168d8d7899f6630cf30e2a92a3e8ca36334cf30e167da266d20e8da6e8ca16899ee42ca0c1c60c4cfb4f9dc8aa4a8fa3222cc329b3f45428cb167a3e7bd5d3385a36899f6810609a6f735d313ae2a4d63e8da3219a52bdd0733e161197b92e4fa6ecb35e26305f695) (br 137 (k 0 0 0x0) (br 154 (br 125 (k 5 12 0xd30c532e4e9ba7e67c2d2548c2eca2b3cb55295f1f24e67c551b) (br 133 (k 8 20 0xa79968f99f5323e5089b49d9667cfc30c991f47b85b5fad45a8fa3f9d8939a43f8f8951748d16c7f186b550893b349b182c35159629d269f16e3054e6784d9d6a7142c31f49924eb54f8ec678509f450996c329c38942b52653e450b530676264b58f89a4cd262d59632d864f0992d42d63e9513e5fb2d9a5907bced1f284cb24d3e6312a538fa17e695a8a7468b54c9422349919ea1619b41369b97ea4b0c619f54a538bf4c98a2dd42266cd17653b3ccb0fa53b152a770b76699e6598a609074dd2714a62a92609961b542c31763692e519ee7d0936094a50a9c0c59a994fa04254a51dd1f24d6e0ee49add9a304a1156cd315a63349b5d99e285868b) (k 8 21 0x24e16b65b38ae468f618a53abd1f33ea616b1f49e7e08fa948d336ba509f43495e4998250ad467a643ac9b93a32c329d3e0994fad44f96e468524c8aaa3d3c2358951d3b54e3e2662b5d1273330c9e14e952644c926618eab52c8c12dd3329c990bf3e9864c94e9f3184f9266917e53a6453a3450a6ec3368335766b99e609f461264a3a6e93a9c9bb0d2334b333b83f92eb72ecc10fa285862fd3253a7d0216e5d9a66b9a43495c34ccd284d25293267d4c6b99e7b2928d13d9f95359c6794f7325e4e9ba469f45c1d1b))) (k 7 12 0x196ada9e16b7d9e8c9aaf454f63e55e6f0b23efb16e4698a334eb2ac508ee42a76a2b0cbf858aba8a5ab0cbf11ad78a8cd314af292cc95ec393c1c6096a26c4b8eecb2eccf5785db14ad19eaf2dcb516abf528b71f45ba646296f252d59a4953d54c60a35d70f))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x3104000010000000000000000000000, 0x104101c400b400400000000000000000000000) :=
(br 138
(br 178 (k 7 13 0x2342a676a29226b85149154b2e265c9873f15da7a369195d33cb92fd320ee4ab5cb9998952354e2e5815464a51cb75648b61c349d9f687a8a3ee46b31a65f95e4897261a26e51494350f99a4697a4a30cd73ae5b17) (br 190 (k 7 14 0x4ee75474f56957451e575527a91c948fa3291ac29edb52f33a910a9436a2b6ac27d10b48d3e4a8d73ad5259d145454529f3f44d559592b4ed3d8c93b32d57938fb91897a7f0d4ae3e13d9d996579272b48d1fc090d2cce516672cf495d554359) (br 196 (k 7 12 0x4ad45495234bc95a4a496aaa8eb4496764ed455ad1395a5f95092cecc3a4a349fa328f9456964697875a2cb79689dd549da3e95d258116e9f9163ed5d9daa32dd6851e92a8a8b27302a8993a4cac5b9169daa32d4bf2a4aca3a7e1fcb48693e4092aa49cb3b25ac0a929d9dd1f21a4a93e7db2ceb59) (br 202 (k 7 15 0x126b5a272b575614651f15342e5745186525ae959caaeccc9da8ea8c94a4abb174bd3d0cb2bc8f93a5a53cb53ecb5b2e89aa4811ee89a168b95829e93271f72b5992b4ec61ccd2f4b5ca4bd2b25e8f92fa3cb497d1549868eb35c6bc9d1f4ad334be2f59) (br 208 (k 6 13 0x2eadb55465511ca95cf4a8ac29ea3495a1a8b96a45f0225b1711fb6a8697b1aaac3496b6aa8a1642c99aacad3d2664cb94ba2548caa30d45c4cb94eb59) (br 172 (k 8 19 0x89972fb29296c5c148d74a95aa70da4a95a32a64a4aa2aaad49fb029993324695a6785a4b4aae971645816968a47e32394c59e9556d50d465614f428cebcce95919689e9cb2745d191867da2f2b27b234cc9ea1aaea32d2aae30ca34cf232dd69146b9d661a2e728c33ec96c5c6b499aab6a2a74a3e90db690da2a7a452442bceb35d2a56952435173e92219c78a94ac89b9461c34619af171527b91372a2fa52d897d5519544d6949c6cb5454f6c624e9b2ae9da1a45dca65b0d133ae163ed133ad1735c48942c311499599742062e4aa1a45f1a728c6a7a6d394253049121a190e59eaeaaac2c8ba77624b53d2296a2d496c5c489865ca26e5d28aaa5b1729250a7696b94aa25ae525b0da889dc363275) (k 7 16 0x4f4a4e047d16e30da685d149786bccd1947d23123254be1a4953348d0b4bd53548c33ec7d96cc0a8a9e9150b9587dcac9dc952359981245ca4cd234ad2f4962e5d13f4ceaa9e885d246bcf4569424e932264bb51c08aec7d174652318675abb334f6da4ad234652557523ad2da3eb0a958af4acb6cee92b0aba97a32292b4aa23ee049192a7a8d)))))))
(br 140
(br 178 (k 6 13 0x16d295ae29495a293347d2375a764ecaf41d87031473ab521d46929c8b30eb228e49cb54d48ada132619968a3ad2a0c3a2ab2912754b0d0c5434c17590d495ae4b5254358625ac535e2717) (br 184 (k 7 14 0xb5255610f79baa28fa8e58d2ba1a5e99d7412fd2b6b5d615754ed4ae8ce415152e961aca92ac2db4acaa262a56ea8b5dab0a4eeea257032bc5474a62aeb3b5293bb6d3481a77251955358515e61a76c55d487c96073d) (br 190 (k 4 8 0x4f5394955da6c0c30c8ba6a4b2b12b0d) (br 196 (k 6 11 0x254a56141b4250f61b455b443e0657aaec7a3e53d4bcea5f5d12a62a8b2d05398692a060695a2e40d174ad254bd2dae8a51d61b4d) (k 8 19 0x2f35d28b0d6156d4f52d2562a287c0caf47c81aaf334beba51eda123bcd156d6161aa512ba2ada14ac386a7a5d0c3ba92a52b0a7512524a53aa49314a61914ad145496f2ba94a296d2b6ab28114ab6e6430cd79ba4a96d76065454756c7bc4d0b9586296a92d1c5f9a6f742d6d8b84f952b528a451238195e9da94ba9d61b4d10fbab0a25643e1b5921aa528e9ddb69a545474cc9cd36ba10344d07acb14956f585968a6b0b039ea4bad091a5775614ea2e94a2a4b543454a1aa52776da686292a86d665a5667a92e8481a5645d472bd1f2068fccd2fae8544f79ba3f5d49eea51eda14b372972b4be1a255135165a30b039e84b5524952dd692dcc92dc2c0c81a2654a5e96d74ad99e7ba172b26e93a0696c5c5166e4de7697c369b95)))))
(br 150
(br 166 (k 5 9 0x24a9ba57033ed430679aef730d51938eb35e2f071ee396a313) (br 178 (k 7 14 0x9b314a92849d0ea7294f3ae8e3949531702316c2694e42dcea7292a2df4a06586aba72adf12434e540da64ed13395522a58a645b5a8d6455d3b14ed72a6eb44c89184694a834a5444936a962db48ba464991322c754eeb22b35d9ca4489a0e2b2910944c91444e82aca561b45) (br 196 (k 6 10 0x5b4e5495452aa62a3f59584c0889914e55d555ac923ad125a39455b91744ccf54450aa31face54494955d4e5c08d73acb7ca90d49cf731513186939f6cf24e8998b1f546b275) (k 8 17 0x45d0d44d4112783a3e12a228b272d061a47d5154d2b396274509586a2755145bcc9444dca0935932aaa3ad13394655143ad132dd8a32942aaa8b592285154722ac662e064bc5322a0b0aa2a4a5651323e48d1f81a2745494bbb924a41d13544c525493986e52a30dc08e512772aab073ec939f67bc5c6bc7d1319757eea72aa30dac9d492b8a18a728937b1fc72a8d333af0245d130b491a1a89b948991f44d8ba5226169ca9522686d548ba3e29275818619d4a986dd6b3ad0629a489a0e99957021ca3ee04ba22e61a1a89aa244d5d16b943950d3af1472e945e561d6a1b7522686d5430d1372976b2b6e8492945395260eaa8c0cfb1ca54adaa8c1d0da390d44c86a0f455b92b0f751cea7287239552b6c35033ec999ef1724ea2c7c8fc4eb395))))
(br 86 (k 0 0 0x0) (br 158 (k 4 7 0xa2a4eb2c3c35d27506071f13b49e06a3c6cfb) (br 156 (k 7 20 0x1450d753e069d9f689a1e43e8b7122681a1f7d27687a27650e544d2b51525529255b9455b4ba494b544cc34cd1ba38819976b51cb7a98a1d1d333de2e28ad357d479786163e8ba376d1748da08ea2274754cbacec72d075a1225a87d19e694ea94b917341d085aa945292a5aa4472ae56d506fa3dc5ac7d174beb22a32b44cb745e9b0d) (br 134 (br 160 (k 8 14 0x2267f28d3a36c94b53944fd4b95a462d5658f965396a359099275595a8af4cd2b6d1aea795e75a26acada494e511b7ba168fe256dc09333ad8dde82285ab5226953944ad954dae9a4c68fe3684b51c9348d6a1ae89e552a7d1516c58d236ca1a46d30c5d265ca0da24deca392ae45b9a6859a96c4bce359d0e4a3abe85aa4c0b1aced4451e3e91db4ba2272b47d250af55d0354d1cb7ca92b44d334bd232de9a22489a56cb45) (br 146 (k 7 15 0x43cb5133c0b2a5ce9435e3e276c8d75495566657cd38da268789dccc5b8ff1f29aafa5ef751e8b7100e9a45999899a1e691448d0821884a65246bae4832a776244f1aba8d70946349152d745cdd693650a55168ea99130a96d4fa3091345a694f44c91e06cb51) (k 8 19 0x13327699840ccd4791a2648d479793351c89c2e57712da5b5ca5a8a7c7d23a2aea12fc6aba728c39da943a94a46ae430dca1e8e5c6db453e3e9198745b2965d690b56d5347d4523ea3a173345cb2a8f2fca9174bc5294e61a2f65c4d2499a5e4ae8b5511b52d5d48e769f94f5965f7d22e9d9755963e0ca5add4e552e46045255324594e5ac7d131165a986b5cacb596b23a285ae5745aad6491a6614aaccad3f4dd332e252c8d8922629d1330d4b65a2d44a29722a28b145a390272ccca71965dad646899332be2e2aea2bdc81aaf0b287474cc4ce8abaaaa5adc461aba99d46574d))) (k 7 15 0x49c5163e9b91f6848124e82b285da94cb97a76a68d749e2e35d3b91c0cfb12b2dc9f2cd965d91761832cb5549673f45c65a772b6bc4c2e2bf2ccbb23ecf32e8a33d72938659673f3962645d4744ecb0f))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_4 : ClosedState 0 238 (0x3104000000000000000000000000000, 0x104101c400b400410000000000000000000000) :=
(br 82
(br 172
(br 134 (k 7 17 0xf729d4733d1f061b34259aa9bb52aa47d6144d2b48e8a47d23a4e340721294ecad163e89a4661a2eaa9450735d8c88fc5cc35166b6510324c854bc67a5f3b8ca928b84fc8b8596e6984b4525f198f8cf91de4a7853d15398fa1e898a91c63233e47512568ba4625ed73ad3b8caaa13238c66a28986916a71246729d) (br 156 (k 4 9 0x1333de2e7da2645e1f5d5548ba26e5) (br 154 (k 7 13 0x3ac7d271ee665275758b172ba3153b9fa5693a970b3ec99ad2a590b41c619a703276328a2388e45a94bba9d6ca0d3755a4a91c475d0822e06999ef5d5a455e07752ba1a4951354e3ea6661d14ababa99a8aa923e54a76b4b7a17d632a68a8162c64574a73de3e93a4751) (k 8 19 0x13747c61ccd2f266a3a864995e8fa5f7921647c85c5d0f1231921e8ca2e54ed44ae168bdd4e544d3a3dc81c7c7b95297c6481a764fe3f0b44d8b3110327ca98fa263961e1c63351097bdd3351e2e8982f75d43d338ba5693953034ee1640c42c4dba96aa94ac455a44c606bcd75518ca7f4d0c55ed333de2e7d85f94f033dd3324d3b8591787a2616e619a7173ec2a52f29d7e5b96666c3d13728bf30cc5296a3a8699c0c48a2c9f18a5b9323899e951ae62aa4b31174dd3329d4798a765499e6997644d86e58c91f44d190998ca26e5a8d9415f3f4cd738ba962be4e17e5bc5d2787a27552aa2baa3c5d1f48eca394ea2ba93a7e99aaf1748d8b4905ac0d524092a267032a6ba247650c31f532268ab5172861b165745))))
(br 154
(br 144 (k 6 13 0x19a72e547d4942ed2f27cc3b8a1640d0240d3b13bb6a8b1f4949dbecd22ab0341cfb269572bd3b2170316ea1daa2441eea49f0aaa85d9865ac0d0b24f073ed124cd0b3ed072690720769dce84b3) (br 134 (k 8 16 0x2ab6a42d87a52e29cb12aaad2b0ef499b6a61d14dc92230c9fb8b32c4a72b0b34b529ea485aa244d2e4792845a99a21557122d4cd27c8d256c3b899129d3247d331877148e8b5129e61861a5f71625615a539494aa4e5895859a2a56a2671f46d25a8e842ec973b9164096954549668cd1f44a27d6a75186312b88c3a8a936366919624c35cd47a7899c8d2558461c65519d93b46551ea949b688f9a95a6324ba8f333128cae6a3d3d6b30e8b65) (br 146 (k 6 16 0x4c5270669725a8e44d16a752263e3349dafcd37b84de3e91a2f312e4c322ecd098d74f733522336d3630adc5d1f53bad3b49d8a99c0c98a76fb) (k 8 17 0x33c58e9e2eea253cbf9f8a794e628eabf334a7b4cd78185fd3def1f11f526172717614ebf859037bc6d2305ee0765526164fd578f84f8f640e16bf134b734dee47c48c0c2887240922cd15d48c2d8b171656796546e3e95a4e91a2efb1a6276e52542d533a2965a79d69d9868913b9c98f6947199e849d93e3b98640a2e391454edca8b934a5aae999861a47b21d3727ca9a2a76c52727ba6675838a7d149320e67cec3148b2646299e5f96398d3c395b1a7ad2892d68b1f85854c9f42d332f85f1e752bea76bf1125fb426ba765595ed328e998bf85b0c27d0b4cd7e5a9332ed867512251899c1d8615f751035d75869204a92ae5ed57349035d9883e91699bdd5751ca18b69ca9b07312b4cde8a9db160719))))
(br 184
(k 8 22 0x9d9d633dae4bcaa7296b2330d1744c99aa32b099c0e1e7d8eb53e1a3de2e89a761664fbaccd1434bdd6a7a668fa3635d2f4ce46a9a77033ec61967131766188d26cb73b94d2673b4593b5993f0d2867b8fb51c5cbde7e3ae1e8dc5ecb2514753d33544cf87a3e8da2e7d88d8b750e66a58912e6d229cc32e525a8d961b4917f7ba1e7da265e53351c89a465cd449db1ea38fe4ce4634e5e899876586d1475a762ce264ad2f8692b3927661a262267592339ae93322ca717e67a655d30e1a43cf744c7bc5e4a13748d3b51caf13975a770f81a5e44e2e95b148195259aec6ba26f721a87b3e9b1912b3ed1941d9e4955d2d4a745dee40d3b3ee661ef73285036071b21)
(br 190
(k 8 19 0x57422c993ed5248e9240d3f54ca7a7ea4c5cd49c4b91348be840c71a45cc33cb42268a24e91a5c9523914e4899e99ae93f54549aacc4dcb42575a18cce422ea39666788a5a9c4a126428a441fc9128e0689a1e8c9e44c8a231ae862c0cfb45d794655245cfba4c94ae93f4953b4bcb6e2692aaac2a8a330d09d63642929034ecb9526628c9314e41f4b91c8773a8cf26913212a50d3974248caec854521e91a2686c9454a93314671211b475443aaa226862f7018a264286a330b0dccc6ba54a925264ac52889dc850d49531524232a2a1b0b5fa8e599ae4c48b6690b2ed860fea5a4e87cc5455e5695252562c0c9099a92a85034d)
(br 196 (k 8 14 0x13b48d2f1d66692f48d3b819f62a6264bc9fd45814ee1abc8a7c3cfba4c944ca3e53887a9e5e61d14919668da167d90322c993dd0b44cfb549454a8919870343d1372cc49daa63966292c6440ca7a4f49879f6898a8a932544ca2aa32b48e1a40ca4aa72530cfb42d1398979085a507bcdd478193e95a5f5d0b3314c32570b51e069da043ac363243c87a0e9faecae986839f6cf16a6544d635a16189da93b3685f6aec2c4ee4a2fd6aaebde434d) (br 202 (k 8 22 0x149515851ca38cc426662893173ecb91c9cacc95292e845a5455e472a4c344c53ac6931244988abb9126819d43ae074244c84d0c644ee4239440e6283a5689c853a1a16453b21da8206abe653b312bb81c684cd2657a069d933c6c844ce42aee447227721b0a92a2833e429d92899b72ccac29d13b815261a8c849eaa4ce567da27214951944885a67171152b44c8188b192174961525629a443692a28f727681a7642484fb0d31d4b77bab6a3a931744e6219d629123ac0e328113b81a2e2d2b08e5d172899c5c1c91a5c92224c0c174f2468d25c8ea0e50a4893ae5d08691c4e54a95240d3240c98b96a221ea8a26e52a499aa831f1746513aeaa203aaba1e99c5d134674254cc69a57470489262c0d760672ac269a290f45c48e0672a2e3a9a6924654555429cc31cd261a20654a2e7dd2497932a4c364b65) (br 208 (k 8 20 0x13b30d131338b899c5ca8c7d0f8190345d0f1531944c8ba1e89ec5cb311338ba3689aa672d5415355ca74cd1f8bd7489a32e598ce4448c34cc3429f2f46d3b819f68987ba3f315a62e53ceb44d515e5814ee1b25256a88879ee40e1699c5d2b44c87a26a90911fd5b51d574ce2e939f640e1e89a768105bbdd478ba4e89b966213381a1f5d1f48bc35279c8690b510aa45d5695e6069da06320f7aec5d69545194364a1548d2e4a90f4651f41e8ca790b52a872ced031e9a41e8aa1a8fa8107d494d21a702892ba13a5d96a599ca9328eaf13a5aa4e66c0cbacecd25d569dc8e485a6667934b9b021f4929348981e34d2a4a5a9d6434d) (br 178 (br 76 (k 7 17 0x12f48c0ee54a5ebf2cccf30e1ac2a2e2cd132d4c37292a47d174bebb1955428e81a47518691634ccf54966c0af28b8cf8cc9435972276bf2bcd32e4c38191633d6615d859ee1c4654eafcd324ccf548cf334691d52b31) (br 52 (k 8 14 0x575612a6aeac3450b39f85330e062cd5763e2e23691c0c87c5cb3a48a28a48fa2663e2f5d188274d3d498b0e5571ed748a16f1722cfb30ccf43d13728819668b922aab14754acc463e2e46d1f45cfba483be9561228c51d52a45c8b33cc33ed137288188d63d478bd74316ba67a5489b96333922e6a5858194359b6222b3240cfb44d0f4cf22c090344c7bb0b178c90346c3ad4f87acc87c5cfba4c946b42488ba52346991747e164d91f116da46894858e47299a75a4b0257430e669ba46b0d16330d) (k 8 19 0x524a8a4a246e5497626948a694b9a492b312077921e89a2ec291743e9240cb5c5c8b91ab9266539865cac2e5123d888a5c86cf1a26ea59d33a8d194b9ae94434c7572a448ba16645ad6761e574e548d242ecc5246ba9598ee43edb98f8e55ecfb918c389d1445d9dae8f744dca0fb44dcbb11154922626d74a2489720a394239ae8878e693b992ce444cc346d25a8945d8925d48619723a9ca92d2732514b9bc9255146690b57e9e24cbb6b4750e6762e439b6a8b49604a2d87730d010d74e24c5ca868548c386b0b514e599095a2b7b79494574e5a2b322467298a4a332e5214e254ee4a319))) (br 64 (k 7 24 0x7ba663ac8531099afcd32ec55d5b51d338ba4e95a46c50e4629ae61934618fa7598a8a9292531545b4a1a574aee45475b4a3da6320d79ba86a3a4e91c66f30313a81b72c685d987031276b52381b166222e95a4687c0c818fac6c87324c64a8685d90b5bd4762adb0322632692eab6887a269d316628c925b4919bccec3ed0f5549a92af224e99c2c8bc958b49066c8512bca1aa1) (k 8 18 0x4859d1348cde490abd492f2494e5448a488ab6ac331629491755a53aa4b1b2109d90ce4c531a2769d90af2b4c944e97290a9272cc444c6473b91031dd2590855caf19b034ef2321494c2a4a6474ace939486dabac6442d03397233117613f214c519ab8999cabf34ccd81e642bd034ee4292a1b812768ca63614e85d9334587d3b8cf3dd3f21103606434507d2d64339243252c28c8b59cc342fcc32d642e544a9243d132275d1f4c089daeb3321243610fa90d2457643392428ba26a4c971a3ec85a56898489770ba4cc445515612273961451e060f781a773922c658a69))))))))))
(br 76
(br 160 (k 8 25 0x55b3454afe3f0350cfb067a4f854e95a61c1c669871310b26c8d428ea728750b732cc32acaf459771cd5d3b87533d3f651725f90a45654350b75761667d548595f5448aaed1426d6e558cf57972e50755b95e95668b90e2cd0cb2ce162bcfe46a1489e54858fe3896f550cf2feca653953a0d49d112a8914bcaa22d0cd2e469c29ca17234e372aaa9d48f96f7d5a94510aaa96a4d09a7d275530d20f3d0da579655148954543668895145c99a39d456a5455226667ac6cd96a7b3526aa28eb0af32e6a54c0e3e9690b9385797259987038da467d8b2d7485a67550eb358b8f71971f89cc43ad3f4ed451566999a5c96b0346d1716e5c9ae548eb8bc4cfb8f8b912fb1a7617595a2c352317e66c6c4352b66c4c334af2e57e59c5cd37b866987039e851a8b0d49d9f25) (br 178 (k 8 20 0x9f91f1f44d5148c40e3e0956695e509d6b71c4a926cc3869f64ccf78b8c389cb4759a699a7630d139692d4bea248d33a2c54898af35c4d44c5a6188ad74288eae5435222cd45454e56150d254d319081d74e58ccf421e89cfc26d7e6bc5caa92b0354a7a2268acfd1740c2c89a42c9332ab4cd256bb310cf34d5e35d17598d75b8f733c2bdee679957e19e6513e129d45d394315c8af3acb919681b0c3de068b912d7173255a9590a733d876d2e4d75087bc0c0ff0b3de2e9f1163b93e23661d448fda5613ac3430cea2be068b93e46ec32d22eb0a6248d2d4f8945b94257a54e52d4499129ea668ba1a7dc959b35) (br 184 (k 6 12 0x1ae9d987035a9cb3d2544aceb6597e6798630dca4ad668bc545468b0d2068b8cd2848d194499ee32ad45a87bad59a8986a7a1873d0b4a98c8679665b9a65fabcb53acc30a733c7d61a862b35) (br 190 (k 7 16 0x2af2f48d1fc2923b68cb4fd3b2272faa92b8cc5430cb98ad143962a81cf44ad1730cb98aa7a2264ac56bb3125e48ea2136330d16db48912e4186a13e9225cd84b5d15996262ac88eb30cb90b34517266c36a29282dcbf8aaa4cd4952345d0398a3335) (br 196 (k 7 14 0x12b45d2f1d48aa3e67cb4655b51d5858ad44978cd16e0a88a9d4549b2a65aa8c34303958ab1aa8a5b450ea8a8d335d27394af4e95b190679d445aa9178a915555524acc4436d296867cb4b5ac8135b9669d6628c919e491f0b5235ee4994f0d46c30e5b073ec98c2ea20ea72b34b549569465120caaf2ccb73ac57b4cbf1a66197eb912f30ceb49cfb65ad62b35) (br 202 (k 7 15 0x1155d55525ab322abaaaa96e648aa33670204b32c8e71555657850b38a96b5d25417f2b8aa5a4ae32a928a1d4a934cc38cc0c4ed232332f4ce2a40d0744e5aaa919a2b944652315261cb62aaa8ea4ec3430cab3e8d230cafacad26b90b48cfb167154950d5c87b92685913a14f515545555a91f48d1b159724eab09130d4953d66833d5e33d665a96e759a65fc555335) (br 154 (k 8 16 0x9996db4e845a942daa24a2a669dac6a79864ee3691d4461b4221647ea76b53cc348ea35916a5497247cb9e94b9aae8fd170aae8ada3fa9173852176dba927186b516a2d5b4b5d146798669ae42d572b6a86d249ccb1722849332ee63ae3f59cc86997e7babc9318675b2c9f8f357b092756430cfaa12d45f99eb914e3ec4519461ad4b9c2ab2616d345a8c5416e61b34ea448619f4698a9522bcbf30c8ad6430e1a7da4e91a36cd19b45a8cb466a4e9d8cd3ad2746cb9a89f68bc94858a724c75818679ee92a469f254fb45d9a12665c2c59c0c579665b97f1554cc434d5e5f9665b96d27b5924447d156b19) (k 8 14 0x1334ec39515aeb4b195b54522b3d4348aa8b2d0a98acc44fd174ad3305b2d8a81352d16c56a24b61a2544cd3b33cd32fc5b15136321ca59c552d9e865c54950cb30e2a4a91663ad28a4a96a26ada2f2a8987452561aaa824d5250b2cbf30c25d475797e61b3e2a13f45d531598999204e59e974c29cabc9153965a22e4092b1540eaa01d5b9864d8e2a8cb61a0dacc8b2409cb159e886a2ab52b632332c69031545c85a4f0312d45733752566275))))))))
(br 70
(br 160
(k 7 15 0xad2a6cacaa5455226c5394629cb4d107525caae90b210ad336433d4e440d9a54865c2c7ba3e5397254c0cfb98cd41a6f78b85b9d657b34b31eecb30cb8902c5898ab12653952b332cc381c946b85b9d65395257a75965989aabc92a6ad76792a0ab35395822a2a399f2510a7565424ca7b3d0a22c493ad94a8acb3557572304cb2bd870d)
(br 66
(k 0 0 0x0)
(br 178 (k 7 14 0xab96b146ba99c5c5762f0b44c3ad3140ca9879f62627db14f78b859b16272505259a81c3e4b3d21e89a7b390c3728ca0cf4e95224ae469654913022592c3433d2298adb19075a77196283c8e30342c7ba1661b04fb0eb288e53af12a99890d2067ba0e40e4ac52a52226251625715748b99e7dc95720c3609425cc5539b684c62e91a36f74cccf3ec28b430b41d9b35) (br 184 (k 7 15 0x912a4b97b9033ed0f9990f3ee7a43cfb67c95195d416681b34b93ae1e899038ba32b6a72c51962458a608910da45d2292b14c16197224495304b96b9174859a45d2142d19242a8c1d0d048c1d8a65c55d65453d53c7d575254cc8abec8a98a7be6c66c2c839aec39d93d14f5798641cc36b9d71532eb591e5cc3519b6cd4ad) (br 190 (k 7 17 0x485494345b9425c98667a7b2561421e3de2f5d10340e6493d26629c86e4afaecc632c5061c2ccf3de429ca4ae51825c99a548a9304b9335311e44d0b9304a927254f6490a72791528fdc8e5ce942284a9268849289a284b723c4d10827421d4e522a91134a898a3062a211726680a549ca39c48c51962bab998a1a92a3290a73b91225c8b3629354928827d22c5254c1334a15250335) (br 196 (k 7 13 0xcd2e64a29244b34ad305caf754486a42989f683a32cf0b93ad5187a268b872a92a7c3c16e57d6d7b51ceb87c5d139895d8cb1490862c5c45d8b25098c5d8ac348606485f683847e068d9eec58c8a92e5518686b9d669abcb3262b71d698b148ba1a7dae451b062b35) (br 202 (k 8 15 0x485194342a902548b934ccf5453a2cd033ed175451366c9467a9285a1a2ccc3102a190b94a4aa2292aec3d2b2671728ea8c4c22c2e624952b41d0b9e95d1038d8cb145c912309694c5825099a276c8a42b4c5552334612848aaa51e484cd3c81cae4c13348aaa2a90495c982545526317262e748aa7a1c90ba8a84dcb3a4a952988a98cf645492a6299a50a3c98b3a79d084996b1e6ae998c5488d7c29573acd72e4c1b0c552511b4550b6292a5ccc466c845792261a66b19d69da7ab0b0aa6c64d214e7b93e911698ca9298a2a72b048aaa4a13350335) (br 208 (k 8 18 0x12130abae55e5614e53d06695b0f72a2685cc5191425ca067d93b86a268cc9440d134ac89b96629ea728cb146190b4bd8a6090b41d9a13bdcc54895492550847cafdcb3ab9304a8aa48aa4aa1166609866912f4999e5118a8127aa6ada90a325d55d3de72a8f64c618a669826918b9d22a92a875a4c4252443eaa43e922a12c240ebab9268b925402b155c912a928481a0ecd478cb10b46d03ba8fb9eb3a40ec2a6cc5254e52130b1933a66d44f335) (br 214 (k 7 14 0x1253946e6628ca7ac530a33b3148539dc8b9a48b95749b35087d2561614594653d6298118a66c950d4e5ca4c50d4e56111f46d1598ac28393b8cb14b9284cd9a9a492a329e895cc53d5e5694658a13e910fac12a4a13366a81) (k 8 21 0xa3a7b8157467e45490cf4ecc51934854adc81a2e55b34c3408b9334a3251134eb1a43d174ecc344e4a9c90f45d135466230e1ae512787a2e3dd3340ed2a8899a8f172c2c0834ac2e5cc88a45eba27d0297c3c93a570b44e624958541e7a43d139c82bb99715754088b318cb146769267549a8b0a057ae47d245b1c2b4ad4b331549519335214e45b732d4b3b31131609422259a454c2cf4755c8b6a7690ad315548e77212290c553d0af30cfeab8da999a94e531759154c53969883abcf71863c926a748b1424e2a4958a3aae4216c54553d5254d5b66286ac29cb04cd34890a62a4b34c14646198315055a3e7bc0e62244c18cb148ca250335))))))))))
(br 154 (br 52 (k 8 17 0x276b5254a12629399a759ae3e8d749d6a4a942609729f0b52e53e4b9364a9428710d3956a608f2334d74a92735d0d508c133572b70c5304b92d521668b92469e4d8c52e4b5305d6284956ba62ab1826688a9769f2065da5cab5a89f2d4cd48877485030d34862a9e94e9f20ebb50b0c5d96e558c246c81b14939ae61c548acb48ac358227cb329c9313522176eb1e5272452a3150d244952428966866c8549564619771517666a254281) (br 46 (k 7 12 0x27cc113e4999a5cad47922442d3e2889f24d6a22d5633cab5ca44952060918aa1b5916a7d2e53e25cee4a85ca7c771ca84558c31d661aacb322e61a7d824a87548885bad2735c458fa8b9f71522a4d262939d6c5548a9186bb3354281) (br 40 (k 7 16 0x1ae5399e4f89f33d2214645494f2b904fd7e5c97665a7ccf48b14890931c53e5bad4334eb5d94e112308f2cd5ba544a96ac10ea598750c52a448bb334790929ee8ba2b312e2cd49d3e67a4489628555147d335822dcc124e1266d0d53675b148954a04af) (br 34 (k 7 15 0x1dc3f16c922a89a2ac5fa4d6ab91845ab0492a2a791464f982308f29509f625723e8c335eb2a10fa8907d515128a8eb5492a17e5bbacc36288a912c335d4212a5065a92b14a1668565864390766a84eb4c67a81) (br 28 (k 6 13 0x5193e2ac935aae4c11e42ad6a6099a890b9304ee18653ad4bb2e53e72a840d46130c3acd730d159899a7515465608599831506d0d4654d9d6c55483cb0c61aecb31769eb354281) (br 64 (k 8 18 0x13e2fd4642d56751765b95624c7b23c29e39c0c7732d8623d3e49a9c32c6d53a6c0d4591253e49aec3dd3e5392626acd22c509f2accb2cf4227ca344875aec7925acd1769162a54b68c33ea8a42c24e1627e06c50318fa4635e368c94f7bcf6621867d514cd5248fd665a4ecd749cc38a83ea25b50d4655151586b0422f59618c32ce4e439ae224d7b692a30c61aecfa4f49566a8424ca124e499ae5b9d6658a82267692afcab32cc13e915268498fa1a90e3689b3112d32d9f273ad8aa9) (k 8 16 0x91122b5254c110348ae44892aa113e618cf2dcd085292a7c6793e7d5c8bb29cb9629820fc20e24971ae4bc7c81996c324cb75a8c12dd2a434e513e7d244182553b9ca4fae54225c9f19e5b9366853e928b0e84fab9172c5304c48d732d864996eb51825ba544e742a1dc8845d89f22d562ac49a7ce51c56a1175f88bb0ccf24d4e27cc35d96a91628b22dcc51652a29c7d2d58245cfb32b151870d1461c4494f9f4869f681ad57245c2e46b1a6c325d3e7292b151154acb745d8628cb55cc35435916aac8c5668c2988448c2cd4a982126a730ccf27c49ad57341))))))) (k 8 16 0x6548fa36caa26c5081c9cc3859f640d3355c62d262e55e2755117aeb9418af78b9f65561689d3447ce562d14ab9174ad3b49cc383893c5dee3ee36254e55149f176c381865bdcbb22f1f89cb448d5581a0e40e173d07d226819975516e5194e5d96696a545f966853953a61832904e51cacd29a42ef244d155a21689b1b4521553210ea4486528a729866114da29ca4d06d6368a668ca4aa258235d130bf3ab34898b371429668ea85069184351172a08acd3aa541d45f8fe5b9159ae54e8a68ba2686ac6d1485395530d1133ed036597635d313ad1b45d7e4359e49c5ba869391440dee9e99f4d6698644d8b25)))))
private theorem closedC3 : ClosedState 0 238 (0x3104000000000000000000000000000, 0x101c400b400400000000000000000000000) :=
  (br 142 closedC3_1 (br 148 closedC3_2 (br 88 closedC3_3 closedC3_4)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x803004000400000000000000000000000, 0x901d4109400000000000000000000000000) :=
(br 134
(br 117 (k 7 14 0x5154951c5f9634105f96e86a3a66a594b2fe1638cd4525591c66b3b15f4d541a48bf4cd152c53218b47ac8c55e4b19ccb43168e2ea9fafcc376876e3c5b1c62a99cacc783aa7e6aa08b3947415653bbc93f0ed2d55e6597e4fceec64ed2d4fe16254d338c7c4b52b5394329d8668a825d9418f9414b6162aa6114a3293475654b12566633aafb13414ae2b21) (br 112 (k 7 16 0x8ca6a8f91690a8248df6af13557a9c43e5e9da3299a42a326a4ce329b90f4ce3e91a42b74ac458fe2a48b538794dd3321f2f46430c852e5bb2ca79f69996226e97a5d2b85b4c25ec538cb187a662c4a32e519173358aa561d51555642c325e8fa6a958a3a9b213153b4dd354ad1fa0ad62c50b3158621ea5a7f2f2929ac651f4dd2b76867154d31e4214fdb10d4492576153666bf) (br 97 (k 7 13 0x1194b52b2c696a7e87a2a95e0c95a5b7525a28d798a8d34fe575928695a6a99a7e87d9c6995e34ca32be5a879332b3358a9395653b95afc8aa1e9696922a71a448aa8c26ef67d9970fac92d17657a0687d8f1642cbb21f59bb828df6659770f132a4cb469a06b3cae8a25a99c65492e485a66762ed3315ed340e9f2f1729c919a294d2c6da57d6d1c51934eb321) (br 92 (k 7 13 0x974cca30ab8fa32f748425cbe4d94b2ac9b4ad81578a9bb8309db452c6da2a56b26d0bb184552e7921433936a32a44bddaa0abe76bf1f66893342d15314b1a289b1e4a32dc612bcb1a7b4c484b1578af87a667b8a72c48d418af4ccf762536484b1459413ed331ee58d3ca7e247ddcda6cf) (br 87 (k 8 19 0x5cc971f6a0ef4bca5a7da945396a53535154977d92f4e51f48dda62535a0d145e45e2468cbb4b524779504b622a43a91da7da825e4a923e95da495a87394668b9f2928c876aa49926a90d2519a2e543888aa6921a2e2c91a4295e048ca92c4ae6a394d594ed0edc4d068b7702fe8b791c63e2c65690db45a9da7da824e47696b2f504fb4b5239d9a76311f7685525df6a089b12ebca9cbcaca8abec267129ad045e5358fbb68b59139acaea58e5e4bdee4bcaca832d287231488acbd394b53f43d231f89aaa6a0ab29552cb9bdc456b6c1941bccbcaca8254ad28ced4aa4b52f0a28a4553893bbcac71fc4891a2d5b246bb206ab4ee8f4f) (k 8 17 0x265592a4411a47ba7e4597660a045f9542a57e5196e5da5cb0971486f24852f61cd39c81cd94c58c952a488b34cbb2a6ee152994d8968f242952bf296879ee45a5aa323291adce32667696abb9d87928a852d4a933ca714ee323254aecd3b18cf2dce32ec466f2b298a76d16b225af759d2f2eea1a1e9fcee9ea52f230923768a313ebb38c22c85678815f9962fcaa2ed2e9b9d9f4134613157e7197618a26536bf38c4bb2e7634e9e91))))))
(br 138
(br 92 (k 8 15 0x4fc21677494f54127a5669227ce1a0ccc52c8f98b5342e664ce771927e56561506a650692159a2d4d3f5847bd253d504de504b4d141ab3a56d25db272a652c9bae96147d6754d9d53d69a2829c9355a178f4ece19e95d2673fa0cbcb0b12ae9da645612673daca932b28eb4a7aa290ad0893515624cd2b4fd472c2b9cbeb24f549674bab3a38bdc9fa08c8a1435085a0aba97e747170c84a492f0a924546352fc51a7a5fc2c75ab321b0893ab361c4869a8cb0a16791593aec321216a5a5f89249911db195045f94761388a32fd3335) (br 117 (k 8 19 0x99d4d674ad352f6a796a2e90a5687f2ed22aa84295a912c8c22b4acaca76924391f562174ac9da3e92543491592b3611a8908a1246b361248ac9c29aa8249ec9354ac618fa99a83212e8909778a21690927624ad5d51561ce90a2dcaf3881554240d65b12839d1c485cc8b1a42acd85756a4ac9c7122c685a553d216b128321a49a41bd7e659765b8bf5392109b5fccc5fa5e8f8c6c644ca728cb74592f4ec9097f354ad5e1dcaf2dda6a92c29aa4223f711db89123652c285cd69214f6b2c33326b4f1c4b0b124529295a6aedac9332b32725f214b43b5812455a42d26f2792829d95e5865e2ab2f2b32d4ceba57471584ed5652d958b39ac7d2b2538b34347cb0a822ce766a99) (br 112 (k 8 17 0xd4dc4b0cd4d4ac3412ba9ac85450a74a9620b6591c4fa20c7d204579c7622ab8f6d5a9644494282dd55a9ba8452569996c71b084b60d5db198f0b622e956354a4359242555414855234e249792fb0a7aae95d4f6421f4911bc933b4b7a0897a87532a6aed15214f53b506b207d6092fbad64acaa541574b3790d24ad35b09214ad35584ba2bc9132cd3388715e50a58575214711c871244b52142088db0942a924989acda427697b049de26b2b0a42183535c5c59e9594f5216259d586ba304a1a67612c260996714866b19) (br 137 (k 7 15 0x27ea5a9eb0d65433945c68a5cd4faccbc54af2ac98b93d053d27aa0cec2dd895668aa5ac297a771917b9fa9ea194f55d3d4fc5bdc6768c8692a5198593fa089972cb49fa7a189ceaa6832115290ab2579872b) (br 97 (k 8 16 0x30545184a12449ad4cb12fc34eb3212669393d2fd459a89fc9d2b57cd331535ac89ad67324bef24d559b496413dc797419115631aeb24bd334fc454ad0b588b0d64856464210359307121ac4ad2785ac4938d3acc8692690d3b8aca9aa4229c9dc9d5f25690b4c9098335316b224e6998a9ad67324d5211465395e4f95b59c484eeb29ec9d2d4bcacc86f2792669e92fb0a8a4bc56cf6ba4ed274f59da48b1565719093b174acd84c19ac649da5e34d272b2a39032fa984d91a85ac4e39f8699375942e5629c5fc2e6a99) (br 87 (k 8 17 0x9aa928c9f4a0a6a38a444d6d24bec2a0941bc8a0de6424d521a485197ea596117643354f6334512f56d2b54ad2bca928c8c54d5199de5427a97da561504e24b6f22a49ac66438b0bf1333b2c2a09c66abca4296e04a0a325251952d574b52b9dddc57676aaa7a97a4296d8ca1a7a8ca966958f4866a52e5e2fe5631462a871f4652d4ac4c8e3359dd64a19a64b63234d4b978a9265474bca3a5f8f2bbd11524c947b0a82719ad3c3a8fe629190f72d4522ae242374a4d716abdccad71a564644acb54ce244a90653a5773678a3485a727) (k 8 18 0x13547a2c8325e504ed2653e504ad13f353b47745b2c408d6a30a13f8be4faac5195665b8c8591938a424857952519352bca928ccecfa4d46f204ed28cab38ca49328caf238ced225053f4ad3d52519292c4a82b49328c8e2526f33bca969465a52bb792ae8cc87160e2909a579277190bf48871574d299c084ae933b54cbcd052f486ee4bd194b454a32b29daa4c9ec612a51c9cb2a5a4f49946676ab9c4b08e28c952a4e9454d3f93a329695d5a65f63153938f697de4abc86b214e5596e69a049ae7cad1629aa325e54196a5f3ba78c5133354649fcbd2b29233ca334d525e5614c9538cc9e8a9b)))))))
(br 144
(br 88 (k 8 23 0x172a4dad793ed950d34107dd64eba4942e0b6b4d4b4284aa184ac974fb05524953791492495341bab6226697a8f590ab7db0810255a49c2491e5992a5690aaa1a682a9c3495a579584423855a564935e5419c8a90a82a9a5615e436902a94e46a585391d4ad22d54650d647b2a0a835a2c15186d6174b5d35393e8af2a44a15a9cdf5956257157d2f535590f23e9224682a5e44b47205862f2ceae68211ea732d14514e1a48b09a6d29ca329524e8994970b12a283e8ca348dab0942399c897a734d4f63233d1338552b50bed2539938f25ca26e5) (br 158 (k 7 13 0xe5d0ae48cdc45c986899d75322675d1cb8a27231751947528572a4e54a4af23c9721c7622e569464955555a9c95d30cb51c539a39ad91b84619f609134d25395a91372aab4d1722e5c23ca3335070dd4b539692bc8428ca9add4e55caab41) (br 188 (k 8 18 0x16d565132469792facdd4b5362ce95a4bc7d94e688e4c3ac97d0e50254d4742f425672a51d2f0651c4a997ac2a395b5925f39c48f710a5c84238a723970842b122e8e41cae47097339b88494e68229ce12e49121671976fb176c33454112862481384f37d28e85a47a11259519d1c91f655c2b91433850b3c8fb1f5737111f24e911f5734130d14acb2aa09a2039a9a5e26d648115a42dc4bab84f21c6e14bd419cad2715615d44d5056954d54899528c8a9aca832d) (k 8 20 0x3891a569522e35d5acfb34541329225854952d14194d130d6b5068b7506952d547da66a0879aab94a2aaa504e144c9250571624e5349b91a5895c4e13c8b8a8345294e55b55d5c8a6d56d2345393227933a9ca82ae945385279ab92ccad224f35d49995a6dab9d089aae58929ab0a6a79da9853f1596045d2b57d5a59553485395725a5894e48fcd72226b9d39752968d164569aaa325d5616a5895a59514b192d4e52c2c8a33354b4ac8f355da85ca33b5085aca72a4d54a4cb7925253964458d59a4a06dadd4565a9504e134959384f24ccd11a3419c959386d3550b993b2289b9452aab5d1d6a0a268ccb71a75))))
(br 154
(k 8 13 0x2b22aabaaf4ec3a9ee52555769395058a0ebaaadb5950539b2c9c5864e76ae2a49530b24e2bd273ad4138a171f1ee51ace9ea5ea59371c54d1a61e52f67d3d721f52d2669ccbd3d21e9998b3165b596194f30eda40c552072d2bce5266ada3f59187396666095e4ceaf670c55295f4b29a60cf67623d1f0f24595353d2f7b95eed0f62b8d24f987a109560d94304e22da6ea6cf4a6a6e36b15c207148a720c87aa53944cad426453344c32da169b894ac8bb2bccb7ba96391ee9b8b3e3c9d97261c2c7ba97372494f30c5397e6188459a694f30d4d2e8f752d4d9cb168b19)
(br 156 (k 8 17 0x5bd352f50559141d5cfd3d132e53449da9aa093f689caa4c9c9ecad472865b8b6a866596f5d3452b89a4f232b2b196525f59758eb5668293a471f03cd753bb8913386fab692f49d534eddad08d129d7929250d63a9bb53d2072d16350dc214a5c9c2f72ee275db2854ddb6563476db4a7a275d1c2a7a4e89cf470b056a2a73d1225297242acac6d352d0a6b0d22528d25c971164692e57d898912bdc24f42e54ae111713b2d758a54d4d16a38cf762d3dae986e15b41ee2d5776518b7d3234dae9a3130d1a6a5b27c29532ba6893d314b1a9df45f569a9b13a11135bd3daea0616b13346a7652a75f16567a3e719763498a58b425271270cec255914f6ba68a92d09c32329e594b1a98b3ab6a39e591147c49c379596ba68d368a266516bb6535a9ede4c518a4ccb9b2a7a96e84576cb890f25cdc5cb19) (br 140 (br 150 (k 6 13 0x2b37b5c45798631565626764eee22b258a774f29cac97ec3a6c0cb29864eee2d11430d153d43528facad355918aa1cbe2611ea1d9457a86a6ac2c561d74a1a8b49) (br 166 (k 7 14 0x2b281986a587b91e5fa1f5d2bb572af53898c38b57b9a75d3468b372473d26f3b27650d4b0c57b96289a97454eea69e9434dd3b07962aca5acf6062d56529693270b7d4e4eb4ac668913566ba54e972f) (br 162 (br 112 (k 5 12 0x9ed25671794f4bcac56747cc599a869d91f2c4c593d4c50e66c698a9ea475d) (br 190 (k 6 12 0x1495741ac8f50c85315863e8679628f50cc55c88f50c7ba92ac8e44d3154b330c52c666a3a169da7a314b13e95f1f0f72555944cb12b2d8b16a65264727) (k 8 21 0x19d7045690a62e05a919d568bb4913347d3ba9b82d4ad2246f742ca747d5a60903b0a64c8b5252ed2b09a45251391a8ea9ac4596668fa8647d626751f62a7a21e60ccd1f9da6e19356982b0ccd1fa38629ec9e98a9f19d306baa4d94b191d6421f7999a3ea395dda8322b0a94b930e669ba4e91a6451e669195348d4993a6f591915a53242ac2389a4226a5de5b5635915a5324cd1fac8d239b2823d33796d591524692ceaea92a9d667a15b4959d0b54d63c50a52c4c399a7a8f8bdd9549254b2cf5132c64633d332c4c54f51fa99334f51f85ee4286b91f481b0c54eca26a96662b2608e353939653464640e6fa12a6176a324e9bbdd1312260cf6ca42cb5a2753589b15855d62e540c52e4c3a3d74d15653b5266e23e58d4e4f89))) (k 7 13 0xb99986b1fc9333d3253d640af42b7a3687ac0d96a6b89852c693a962e6d365a4bb499a8643e5e2f252e8e91cdd1f0cf3def65d996a5cbc0e44d608e55c98733316b35d1225257244f326557dc68e55aed22e4859da911ca71d885cb94950c3b8acab54c8910ca228ea17eb93849136d9429c911e6ca8517248b955a24e89986590b570a4e899866b50c93c7d833d)))) (k 8 17 0x17122697a4ea3a3f893134121640d5da6a467689b16428616629325baba729a2264b3130557594b1fb88e52147da0de440a6ea6a824ad3d28ce56296d314994d8d15b87b9da9ecfcd12765094d4ed8b03282b7cae4e4ad5f18aaf96f3b1a6afd3c5b6ba68a571349e4627ea2a56af28a9108b698bf2858aeb49e3f591a9284716454d586b2c4893845d749989a3f59bc89da5f2347d13b8891c9d13a0829626579f693cfc2b2a5316268fd752b76872c9c91a3eaf0ca629cb1358aa42ab5f297592dc4bcb1769c6859ef4d5064e141859a6a1bacaf49e3e1ee9e9db2724e76d164749)))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,false),(135,true),(103,false),(136,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,false),(135,false),(125,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,true),(94,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,true),(139,false),(124,false),(121,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2.result

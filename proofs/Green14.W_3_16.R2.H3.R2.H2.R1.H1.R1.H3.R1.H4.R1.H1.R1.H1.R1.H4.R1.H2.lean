import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H4.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2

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
private theorem closedC1_1 : ClosedState 0 238 (0x8010001004080010000000000000000000000, 0x1c4009400100000000000000000000000) :=
(br 139
(br 116
(k 6 14 0x4d922d31fcb3123489a6c32aa1b47f34d3372a5617e4a9665d2254f48d222fd4f2cce63e95edb16691c3c3bd864a9b64f84d51d335995ed7)
(br 91
(k 5 10 0x272aa8cd92a32db43ca52ccd309ca329b4b8e6419a62c8cee3)
(br 71 (k 6 12 0x26cb316c6725d1b04cdcb4d4e4acaae90d56862448313a45d1ce5929574ce1a51d338cb8c8ca6a224993964b0313666956d7) (br 82 (k 0 0 0x0) (br 51 (k 6 12 0x5b5590ca53966911227d35caf142458fe6bb342d4d2ac87f274822a855a0c8aacc8ca54894888b34cb53e8e638d1953c1e5c66dcad9a578cd2bdae7b) (br 46 (k 6 13 0x26caf09171a1e819ae77d342859a3e925434efa6de425dc69590d6bd8c4893e6695e6b96c77c84459a6b325226cd72beb2c0ada4ad4349579465222bcfa24a9b1f59a99) (br 41 (k 4 8 0x3da5cef40c9b10d495ca8193ecd2bc20d5ed7) (br 36 (k 5 10 0x564509a43296a3aa443fb34a6872b8d0f36cd7928d72ce5638cd78689b35dde7b) (br 31 (k 5 10 0xef46c27c9b77b4d0338c20c736d9ae77a3612a9722ccd718ef38da638e067b) (k 8 18 0x56457a447d33448919ac99b2f1de6ba5686c6c20d2e6996a4e8aa25455a0cbf2cd223981ba44a73e87346c7f1c6879de971568cb4d3625c8b1fc245c6d31b659c3d036695e206912d4af6b9ec818fe5789b334afab8459b657d0f263bed636e5e12a628d641966911227d334d70fe8da6c22522d3116af3d85c122a4acb254352d7c85225ca1254b24bd496b59725632948cd154913c8848c8c32bcd7b68694970230c19ac9252c22ccad194899a22c9d08b7188927da6879b681a44730e320d2e95a36778b1906e32fcef465a63f9432ce1e9b2bc4895ed70af27d366b94e59b34f62b119489ae5799a1e44d605554a6ae5b519434952d49ca535545525a190d8d87d334690e4452f535978c31f4cd5b54d1223e9366bbbcaf1494e6aa9aa2b2b1366695e6bc3448aeab28459a4f9a4933252cab6a4a4ac64f635))))))))))
(br 119
(br 81 (k 8 16 0x14348d032731b4ac3fa3695a078125681a379522a8cdb495d648d9161b4c0ad5551e5153ec74c6a4a5aa2a46d2b4397ca18b7af67b819734dcab959434aec6286db5ed2b2182d69aaaa2a509f56d11f1d8d8f2d729613d6d276564aeaa314b59c86723c431e5ae4ae3ac316f2b6818ea7d615a52766aaa8e911e81cd58a38d2b40e4a2acbd8aa443aaaa35c9d1d66a92a2a9b0d64d8c347e56599412d63671a461868fcacb338d2323b1b038e923a89465290a8794660635c9b4ac8da56e922495a3b194a49aa5) (k 8 20 0x1424394e4eb0c2591643b4ce30c3ac822d868d956b525e3a2cc4eb0d1d348be1ac650b2bca32831c632a32b309a3aa9d222adae22c7f4d88aa447f2365993e559b69d3ea64285168193e5994e0eb391664a9128b4945f92e6f265220e55990644a444ca2ca129c329429d6189b9668aa446186e48a74fa0fad31fd362ac81a5dae7b0272ab1bc8316dc69d91d456468da2c45a365999c8ea4a9ac0d2203f458b681a44f226d0352d1b3f8a530c9b4e88b116c32ad1b5a849522e326d2e8f186276c336d2346d224756929429d3e44a4691698db26d3a2ae48b4ca19066993645b6d2ee9))
(br 129
(br 146 (k 8 18 0xc6910cf954fc3948b48a3c9d97e0699a5aa9486a427284798b3530a6d20521b490d397723148f43752154c3282b2a6a91297120c626a7e47a445aa969289274b298520521b4b725e752244a89f43ea3d3fa4964baaca087276cb9719a3e9344ea3ccfcfc62a96920f6799963193b4799f9fd27524cc4794b491b452a04ada6721b49a45355155d334ff0a5d5655a502596931925e9f9334fe9a4fca6d6d339aa5a2871db284d4fc8fa4be4369ca8689a9f93f698cba7f3519a488e5d523c7fb48af2447d7c8a8e1448be63299) (br 134 (k 7 14 0x4847f55d331b12252f6b4c630ca72d72e35ccdb5b023c9ec30d3a2256a8f23a18d4a29cc3ba9499a91b2756a859352d48e1b4a12258aa318a46c8b5a93a2f2c0ad4c31e55ecb2b2578958c92d4e4d2267514b5352d51966935254fa2d4cd1f5351c8b54d61699) (k 8 19 0x95294e51ca6294b4d29ea0cb45356a528f94e58a2655150539728b244961736eadab82d487cad27294b4d4e722294c529ae5b68c89467d6c457946a8e14a799c89624792a339272cb2fc5991d509ae999a88914e4c986a1704b6b129cab3912b36196cac0c63ceb4a7a839707951a953f95d249ca92adaf6558790792ae7c2a8f2698bdda9acc8b32ac86bd0d3bbca82a4a045a94ac3a686694aa12929c9f48f0afa6b1e90b5ca7a9a90a72c59a8594a5bcb82da979704291070ab0a457b29ea09fc9a94a62a8e5b07139b297a4a8af4fd6a52822c8f2459a26a7ec513fa488ab52db6516a29cb5a49491e502a5a685ecf24e49953f2f65114553146c522951024aa965b19)))
(br 135 (k 8 16 0x3cd2342c58db69593785907465e6a1a46b51752951590966729ae4ad473ccfe97a322169dcdd074670ec30f342eaa30d0b959556d8c57c8f34acdb26ec37289bcacbd36d214a62a1e6e532cdbb284acad1f41e6a91dac20ee52ccf936c6dc669a5ecc0ab32127cb336d491f6aa47cf936d554863b792524dd0727cbd2b6f936d2ba688fb94db8e8d6a53494762a5251f51e6b332aa525b652499729332d34d5ae5651d4353497de4aab52deb2a6694b49909494bd8735c996266b25) (br 121 (br 144 (k 7 14 0x1666ba8f2b257431614adcae317a51c954e46be1d792cd4e0da729a49be1cd71fcb36184e6566950c95a958106995d656a5e5594e4b3a0d545865683a825ad87506aa11eaaabf072672ba492b47d49554f294c542d5339baaa30c79224f995c74c2a82334a5a480eb4a66d2561d48b799a52d271237a52d2686352692caf22d2c4e0433e543fa444fa9512585f325) (br 149 (k 8 17 0x5a42dd5caaa4a8ea2ab51b53329a6d9664551d4b4db2ccdae0b3226559729154b5020afaab14aa8e69222ce510e4e9671538cb5a9f0b47c8aa3a72ccf66691b616c97cf955b496aab8c32ab4153ca7db525476de15ea8d54a51e71a1e706282a4d556d4752d8584717cafd3e8e2bf4f2d56b2d3258aa667f1ad65cd4dae4a5a92d628f224a815254b19132315152c94d4de924dcda26c9f409f24dccd59b5ca09392656a29ce342d419689f96aaad042aa374f8e8e9265498aa6695) (k 8 15 0x52a2a22ca592a4492b34aaa9e8f88cad555454aac9692db1462545ad349ba3ea7d5515133c2902a4c95b7671363fa322d55545692bd11d2ab6917ab59b91d225558f9495a4b392cfc22c9f36d6a99aaebda7e30cb52928aa3b334945ecda62559265222934d4551d4966647d075af24d21873355c8fa0eb51e892a0eb55ec4199a61ccc4488b25d1e5386559a470e132539b49115e48a3ab54cd2a0b374d0c4d93e59a7f37216278c6a489942d33bdc1cfee52daac93fa4a7226e5310659a863d166a5a0e7f35ce316abaacab6c669a16a4aa73375445a92b191b69dc7e3a50c72ada4acdc22cc3096ca228aa4ac665a4fd852cab4d0cc2d844fec27d2cabacb48c8fe6b9363ed264af9))) (br 131 (k 8 16 0xba8918aa4b2124af9125256ce2bef634d1631c34526427c93386aca968b9ccd3b9ace41a671cd57a149a0a5e9ac2d4b18669d0e4226a96a6f0b4ed434e61b551234b5162468b1fc7326caf558334a5245354b51e4ca2c458e65390e672bdc60ab489359089b99a2c20c7b26e664f1222fc7b2ac919998da6e51464a90d4846365935434b561b5c2648b2bd565193328caf6582aae73349455d05a614628c9b6995e2846d45d6c2846d21d16579a413a48cccd33394657916ab35d872b26626d6328e162aca39189120c2046b26522a32bd969f) (br 133 (k 8 16 0x3953528355196294c326eaa26d3e4cf1a2a33f4cd358e89b4b5cb0d29e61b1a72a3ae30bd255224f85acfcb49d23ccd4a6b32aca6b0d8e848aae9996b59136719a76f1a6719872d72cdc28eaa121448f2a4932acd55225554a66b36294cd8690d0f274cd63a242ab96a6772c7c25ca62447e0914bdad320fe99ab8691fd3f13555266a7a82c9ba4ce1c6970ac9990c4f16c8b1fcf626cb320c3169e5296a29d875b2ad4612a43a44792667f1864cad43f98655a8d972b) (k 7 14 0xa1a9ec1af2b28a38fa32912864369e8ca568fabc4ad4e8f8fa59b3450d0d4d54e958a6cad494352fa788b2448f32c9961961292b4a6a95a5472e1d2fa08af94757eaab29398ea6b4f29290957728e5b2a6b4112b529233314b2ad162ad666dc963e4848ec342824869eabd0d1e435329bb9646e305b1fcaf2ac97318a6398449224b98cb71fd463356646646d7))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x10001004880010000000000000000000000, 0x80001c4009400100000000000000000000000) :=
(br 119
(k 7 15 0x912cc4899c7d9668d9fc4793e599325aaa3034a4489064492a20641a44a12551e4d88f3394a4ad1f1671b7489da0d435baec0f65dbec47aac3314e864c8fb47d0650c1e5f6af9ec9920e06971631e43e96a92aec3eaae5628219a9ec3a6e559f44892e55a643ea722263a4cad4b7b362452ea78d855cac5b61d861f4a5285394843cc5450d21a7a5f1b9184e4ce4e5ca3ccacada572312e91c6e06a3)
(br 129
(br 98 (k 6 14 0x25ca7334af20c9d8f68f19d070af418f6f30489ec894bb0c1d481224731dc7b20c40a3c9f488af4cc8f30cfe29c95224c323d6acb0751ed22418fe13e9120cfa508911f4b54489f4ed1e4954aa3) (br 140 (k 6 12 0x13d25687a3a132cda38a325f0630c999e8b399cd44cd51a79339da3b2514396a465e4b39988a9ca6a92d942667e8d89fd355eb52568d9769d8aaa5) (k 8 18 0x41d6d53d434ad3d0953d8913351e65be465ada83a8695ce446e7a92a564fd0fb78b5295259096583887a7ef9266b2ce487a668dd266a4956535250a1e7cad2a4a7335567122d4a5594e541d0f45c43df2b4a72a4cd6f64cc529cb4359c99a470745eda2669fbe486ce54927a92a0e7dd0ebe46d3f43d3327a92d0ea26326472a4a294b5395250e8e5295252a9334b51b47577496a21ca9287472a4a55256a4a8683a7a7da4b51d991de093d4945a9ca52a4a83d0f4a256452cc87485072564753d91a5a92d472e50d25c494f5250f3ed074f4b296a72d0ef60f283a86a5155750b32bea29539517b68990f244b12396924c8a50c88a439666916a72acb3910d3ed254cc90cad23a7e8457895baaca72db6be24a57d2d20e9ebbadaf923a92da459533b6a3b3922e8dadb4910e8ea666a7f)))
(br 135 (br 142 (k 4 8 0x6dcf4599cb433a46dc7c2bdf2909b6fb49519) (br 172 (k 6 13 0x133115295668b9f219d2a579cb431b67cd443c9ca5799a518e52bf4a1c939c49333ed39af8e53e6a29b09521ca528ce55a8db2cd328b94e544af7dadd19) (k 8 18 0xa1d8c7c98aa32d4bb0fb4cc999a8fbafa3262897a9ab5d0c3ee875f13da493335316c691256999f6132fb20d2328c5bb6c5bacec6cd18651a9445e362ce567d9354553d5bd0799859e922aa7a9faaf351375f544c515e66946b7b1ea4959178d81d5bd07999f61433184b95e37d0d3662a446295e3c9465a9f48d9667d9b6cd1867da96c79f0c345e3630cb3958a8e8d6f41e6645df656d515345b8a36299c335362a98a7d45ec79526e27aa32ce56ad9f6293a35bd07998a4a7eaaaae528ab3557c4dd44c515e3c94a66946b70b365d0ec78b13d8d8a357cb3959f63156f41e662aa9fa7a32cfb4f686630953e4faa18e98ba6c5796a51adc51b16c7810912ec5b2bc97186a34d8bb1e4e52bccd2cc4ca8d6e16c9728d8a57d3f55d4d4f6333b))) (br 131 (k 7 12 0x30e5a3ca44b5394266559a88f4d84f61c3990733266a1dbd6e8caec2666346576671335cd2350d2b21d76659e67f04f4ac63868c3265257c899729634fa8c3ccfb50eae67c519e6c5545471cab750ec63cedeaf) (br 139 (k 7 13 0x36cab30cb51b6358f6959361ecb759891335f67f0a198c9b31522264672dcf23f8db264b75ac6c8c9360ea41a6c8923c4650241912a511e41a556e26cba2548f338631fc8d92ab7464f6bb16e4fd1b18ce5a194339812b5d1ad6e9fbed433a5061064dade46af) (k 8 16 0x26e8fa7e47c5aa8337a198c990a72fd124c8af2cd2a47adc2453b5aa6ab2adb1916550490c8d6ba7a3a4ad4f4cd21bb8a3b79956051d9f9fc31522132911b6958c327c9948cccfe1b69586d93f3f546667f5a87b1863da667f0a8c94a54549599a6d1947d2e26cc5464629363ccad1f0dba888633a4251e5b3326787061cb47995a668fdec6286dcb46761e676f23e62d8d464fd215ed571554747c23a464bcad5e19a4b95e3b92b0d0a32bccd5b96547e32db2cd218dbcc4d98a2a9511424c90e23c9948cfcfe09f9f9fd6a4cc3f8a7435b5510448a743318fe36c634da3c4ac774d98a3f9ec994b9634ac315965bc8c2aa569d98a5bbcc5ba564c87f25db74357831f4f4bcc63bc853f4ac3c8fe2659b4b95f0d8d81f66a953e50d03bc852a2561a7cadc7c92a8f4ad76fb))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 0 238 (0x10001004080010000000000000000000000, 0x80001c4009c00100000000000000000000000) :=
(br 142
(br 135 (k 8 15 0x1552f49527ea8a3ee50971b52a40ecaaa9ca1329aa329128ccd2bf0e46535caa9c9b95558490a6b3da1a3e3e56740d3525f3f296325e4693e49ac67463e46927e9ac672ab510b2ce3250d67748954d5152d4cd9e94325d1b51e6e2dd3725e3f330f92cd034be7a26d0b4d52f9b9652d4a58cb0cb4a72ac8cb458b70fe9b7c93e2650bb39663e50b5e95142db64e44c9f44cdf29c97b439a8992960674becc29b6819ca4bc7f2cd032c2a3c666b25) (br 129 (br 119 (k 6 16 0x25cf6338795191e8710ea7d8c3c9765a91f3b11e3d94619c8f2d4a3438dc478ce53cf6518a319c7b23d0e4b14641092a451e5512a72a4a5a9a45a66a9292a5a9f42d68eb383f164a3ab8d353b0ca5) (k 8 21 0x24671a165530d1b2168c93ec19439da5c7f169859234ae329aa9c32df6a1a7a13d63535b1a5a99a434331aa23ed3d0374869e57d0cfe50cb496b9714a798c83a9ca9969d1c9083c9ecbb28ca54b90bb9a364ad0d32f1958cfb37a3fb468c93ecb28e8f7723653aee4ac90d0d633ee8f6f2869d8529e57d8c97325e176710eb38ceb9a3623d2e4f44ccfba198d511395b69e579fc99c64d3a3d7c9cad253d4357cfe29f87545758c8a8c6491cae164652b69d5c2cc72238833f849522aba665ac646357d51266abd0ca39fc349070b4797710b4891657a9c85aa3672c747659512869ec2de624a9ea56a1a65a73f2c6b7a4258d215447dda5392666a0997d97e8710ebc96d213f8fb38c99295a72f)) (br 119 (k 8 16 0xfb545394548ae1c5648fa5751455395183ea8d394846929487244ce2429ca2a55a8d1628ca521d2f630ce7496e23253a6f2b518fb3f89128c9b4bd5c3eeb2a0ad21463da1c5f1465094ec326ca5a88c3296ae4d5653967290b4c8fa4629e5e22c7e4947d30cba143488fed32d48b25d3222cb336c972ecce1870b4bd234796f3f067b18893a69e9d8a722c953ecb5438f94e4e920843d0cab90e672fc961228f3a4b72a97715c7719d572dcbe23c911e4893a5393487dcd5552551514634ad4fa5e4fb26e4394e7d0fa5387539565bc8ecbf4d8891e4a0ba54b1b) (br 121 (k 8 20 0x56c2fd8730e6691d0d2518649533bbcac4b8aac6ca361d3330b6352eda2de96a6ca72fc56e4299954391f234933c15b5a569861ccd23a183ccfc99cad0d85a333709799933a589ba56972be7f671334bb0e2bece5b9635cd3f4b4aaa7f1b237339bd7ca19339585dabe9b14e99adab72474309fb2aaa52b4c958c39fc2d199bd5c7d89cad495ded572ceab96e53e7caa1472b4ccfb6193f28ee62f69b4fd510bf869f69eadc86a7b0b8dd3cbd96355caf28d6e4fd0d4ada6132a0a9f3f85a3225c5b4de671f) (br 125 (k 8 18 0x11b30e9da369723657a469dadc2b66b69976b1a6634cbb4cd2e434b3618d32dd4366d238dcdc61cbbb9a3614b3346d2e57850d5ec3c6c399c6999a6979bddc46d3b42d2e36cf95b84796ef9434bd939a1c852b9bdbc10d58e4641abd6e65d9c99ae68d834e428aed5332de9a8faa1c6e6f5f1335553b5ed2b4ba9623cb75d92357a3614e4db4cbb4cca1a6669a5cb30f6cdb0691c6c59df295966c39bd5c15e69e8c9f5edf250d375e52a5eace16c2f4dd4b6da1a5465634c4394ab70ee5d1b64fa3ccb90cbc9b88b2ec619fcd32ddf234d3e4d5664d4d35eace1fca1ba4d30fe999583fd0d5f1964ccd4472de1b4716e699330e94e4795d9a6579f66b1f) (k 8 18 0x2bcd326e5066a2bc7725cfe5b9a6595351f26d85bb949590a6b3726aa0d553d4352b57cc790d4d8a32ccdb5ba574f2572f71c6ca58974dcb799c7c99a968d9699f850e7e9734f2e29d0e56d4315986a868cd3d6e4fd4b465731b69fd0c5a67ebf17651b2ce3c388da9cd31a79727e999a6b7bf8b4ccd4b46d2b12e8dcfeee27e61d975de1b4f1b69fd0ce32ef2bb799f30c5b986b9ccc1ac5a90ec39f9fc23d336ed932dd439fa5d4b12ea3b396352d7346c479968dcfebe2f274ab30d2f274ab33d1439fc64264e9186a3a7caeae12a5aa64693a51914fa58a530e66435358d97c970972d4cd8d8c35d85bcfda6a5a5b970a6aeb79584a5d65ca52aaa9a9e43c9d3159b83592f3f28cd327f6314669d5c72d2e3f0b))))))
(br 102
(br 157
(k 8 19 0x3e48127b4908f51aaf0d141ca919d2899d2441902f9485396d69a2829cc36fa27e87d24f9436ea524693e5391f29cd36da949492d651be5212428f605299e8752052196b1431b491e72a8c8978d3494674a2325a53362a73494869a9686916e794a539ae88da3349576eaa52b2cab4a08162be45ba73494869a436fa5248c96e85c36ea9e847adebab51173d9693e5294c91e23286a7b034dd1b47d073ee8e41d474891f26c8f2dd475d9493e4994a6c63e5195252995871c5d1b267070b54cf2223d4286a92fb9c88fa8659c647dc0e1f3521a41ef220ac20e8995087226483698aa47d075b8839076b1422113434e053f4a58a314b75984152491a0e87a2f5b2368ba0e532ad36e52067da2e3e9a6afa869a9365b879b4d9757d0723d43624552dcd226a72af2d326d32949494d63325)
(br 177
(br 91 (k 6 13 0x535750b32d1068b91e598c523c7b8720e8fa4659a2e45cb37da165309b2750236a72525694e4ea5290f1b4f29289b23d335b1ca4c9b645cfb41d1e5398a599a46d9a72f) (br 76 (k 6 12 0x3527d6f0941d0e450b95750d6238ce838ee3e9d4b534aa8850e153d5866aba969928a172b4c584a19aaca9289491f5b044292859d0f4ab1d5ca9b) (k 8 19 0x5094ad315e4fb150b26e9eaeab286334c5a8ca314d3cb924a7a0e40d8a699376b0d32c8e4bba48b5b2e97a56e30b2fb41cbb0ea489267242cc509a969474de6b814f49689b29c9726e5d2f166538af4ddac97a8e8ba0e632edf22d4e5494728ca92b4c5510643922567022449ac510facc2cd242d0f14227c8b3e9644b9252d542439265226d5134d0b0d419d171acd4538c2459d4553c9ed3f083b4c532f9f6859c61f4ee22ca52458a3156609f2be0eab90e4b94c2395e3b92f5b4dbcc18dca3a8f362879b4d3521e79b149ba48629f42cce562964528ca4994895c1d2346cf336e7243d0b3cd074bcaea3e5a82a57e5c79dacbb7ca8c9ca063cd031470720694cd551319294e44d52f488b6790e53645c9fbcd0713fa4c0d8a8f)))
(br 182
(k 8 18 0x1374352d25aaeca5191e48fa0e86a9e45d1f20e8fd1d3e1f68fd1d06237472952220e7b294b72367da3f476a5761f2948aa7b23252a8c244f2999584c9224ec5cfb11956cf2e31224e9333c8da57c1c27ce33e88f2dcf250954a59ccd44368e79e942648f3e88f2dcaa5245556447923394647952e148d8fa9c95d07a815288ca73352add44ca529c8694a5391e54b650f94194a29c7d4f88f28d22245291b494a947d798694647995aea6515e116508fb2b0fa9f20c3ece4913d9494a4f94e546245394796e22cb34b49cc3496c0cf979b14488da90a5a1b4488da65a492d485410f65ba0f49292aea5b9928295ea5895a4d24dd2b4b5353c91f45ca7cad2d7c883a747907b3c9545b8f2a51426d9c850b023c9b532e5)
(br 187
(k 8 18 0x545392a29c93952e14c6e745844ca2ee595a72584fb90a524ad215296a8cd348696b7d272a6dd48c88fc656ad29194e6ea72d7490b4a56d612ccb0cdcc8cadcabacb47296a62961bda86d2aa36534a5258a4ad6b3d22e42cdb47d1b45cfb40d7646d0b45c5dc1d037288cc0d3747cadc1c81bee8e40ce33ed2942d1b236a32be8fa2e8599c4d93e99958acb12349f21d5754ccb54947ca1a172b3124cc9495ca5e646d1723695bcc71a66a5c1e734f)
(br 192 (k 6 12 0x554f51f544aea5a90991435619abe5a9624690c592a836913d5a7224855dbcca4594b5496a24ad474a66a9925abeb6aaea1a9e92d4f5a51ca7cb1551bc9a51f2c5c8b121b50d4f6c359) (br 197 (k 8 15 0xb726d074650b0f35d8e510c551e48b99a069fe14a6a1a92a6ab2951246b74653542c776f11b41d3f40d8aafa6a46d3f85a325b99c3ceae5396e8393346e8f432ea8687dcad3951e6a40c85a07354fd8a3ce4a7d25648df6839c681c5c23e3254519a6afa2067cbcd3962919179a6a8294a048c98a5770b494854a4e4a0a735dba8c52dd0b0f32a93aa1257915e5615246454995af35d729375042c8d3214e5034fe1a26e83b950db290327ea49f2c518a9cd967b59) (br 202 (k 8 16 0xcca924a52d90a32a55f44654b5d11952c343ca3286e153d34ac496e3aaa3651038caa24353d858af5bad4586568ca52909519e9993e6fabaaca4861ac526e56ca16465aae8b31164ca84c51432d9592d4854986b9455e0683a2e2968bc1cfb40d7642d1740c81a1707728a898a8c94f032cd5b45d1b47c9a932fb12962b8e8e2af033ed1b45ca4a3294a8c51a368f9c68b99c3f93699958949f2c511e62966b716799a0e95a369b27a86c2de74f) (br 207 (k 8 16 0x1395052d534beaea3cd39a6a5a3e5499eb1445d395e69a86875536eb851e63393e878ea4b539c4aa23cd3962d9495a324ad19aea42b2a5a273855961aa5272c68774ac5291ed6c6423e33c5696baba88bcac8fa6aca4ae7ab511786a922935d4352d958b2ccd175e60ee50ce5991e41d1b42cfb40d7611e3298a508ee53967032365dbec4a58aafaa29ab8e8e38d1742c92933031365da17077293f45c4d4b52951e5b932fb13d99a97079c87dcd465314b54949ca8c67136999590342c96a73332e6c39f69ec7d2b2b2d4a82c4c8d29495e74f) (br 212 (k 7 13 0x5d4a3afb4958551504a89f385484a8a53651329f9474acfa4fd2133a2f350b23493294a33250a3a836f3a975beaca9a8f94d4b5484cf3d13f1372ca33512fb210b339868959f2c51f3c56d4ccb0a7cd967b59) (br 217 (k 8 16 0x1495e5611494869a55d3f868f95267ac51214e579a6a1a53539bae1496b1229cfb32aa23e53962d943a84ccad19a6afa4e6ea2a2755f61a6d54d9eacab524269589315755950da48673ca724b6528ca946454958579a68a8d34995e70abeaeab29612cc8bcdd2b9684ccaebae521683a2e23cb72367b2ae488f79b5d8e31c71742d031c65d9368596e51933077290320f3348d1756d1b47cbdad299a36fb12962a6ae3a386dc6d1741c2d4833d922fb9c9292922caf2b4a72949f2c526f5f2d299aaf4311b9ba0eb3a6c28cca1caaeb742de627c3d87499486574f) (br 167 (k 8 15 0x2af0314b0745c83906a19f6598fb479365b907594a549736bb16e718e38b9358590d13325818ab2ec9b42cb728c9983b944bd19819079990366d5b91a2e8da3e5456925c62a6b3346df6252c54d5c74711b71a2e0f648a6690cd4b5314a52dc997d8a338d4b4ce0f392663e60e4dd3d8d9334f63e57d5150d8916a99918db3947b94929928c550d0b81bcc466ae33a7e8588cd752d49535b794745cf3de8bb2bd3f5bc53a2fbd0e90326ef345d3e3149b42e432b) (k 7 17 0x1a5634464eb755f4c5294aeb949f8ee81a334d2c28ccb53d18aa8d94b09331431729d7d5d5414355d729a5624651f29c9d551b28f94a539628aeca4194e479528a58c836b95329b03ed065389f4d9253946453964ea29cd250965154a53c93a4c88cad4c53eabc5342e8d2969f58a1a8aa206b7a434d5953d4356a3cc8ca728f28d4a257915857952485a5b371c68bc35cac3))))))))))))
(br 97
(br 177
(br 119 (k 7 10 0x672168f0ab48ba50710645d0722e9fbed0b479474dd0774aec45976244ab22c9d4c85b26cab0da2da2c9174b4c395394de462ae862ee0e4bd238594f4dd5726f2f2ae56a314e394bb4d43ecbd25479591f53303) (k 8 17 0x34a7ac3a5f0f1214ad178aaca3290f52c1cab176fb15e81a66122959065d9d2fb4cc998b8092912ee2efb8d9034bc7ca52552961e71cd48d89711e74aedf610679a5c8b71a5e14a92aee0e5188912e694be1e9b08b07a79c6d2f14e599e63d91f0319679c3d221ca5ea44ab0d22aab2a12955e56443a448323cab5a82a9227b40ce910652922fb43d2e25f2b2450f46cf351b1440f0e25d3340ece39495a8d4e22d0365cbb0dc871321dde647a5ca79f92b12e5dcfd03ab85ea072b1d30d38d3d97834a069928ccb3ee1e21a7caec2d506918dec3ab68b0dea383c2c3d9d212267264a35ac458ef212f4749470d24ac3be60e484bd266460ce4ca2c9b2ec7b15748506959225dbee2e17b3755d4714f331474597a86c1de614a8aa4697c1d4b0ee7994f3f85845977073ec7b3ce06d3))
(br 157
(k 8 18 0x99c1d1b40c48a56fb43c5d9032ed0e4bace4ace32ccfbab92b25cfb52e7e3eca332e1e1dd674acb328c729541d11e6e4ce0f0b21e7290f1f7570a6c3a5eadcdd0785d448da1e43d1b5fce3858af23d0c17a5511e9abaa7a20e8d9c7472b671ce52b0faa19670f9a8471554a4b53f92c643961e43d1741d1956d163ec87bcc8f4b90745d0f5d8a5395469b09fa2f1b1e691a2e83a2d0343d2220c9123cab5a87297a91284a5578fb42d0f4b90b43d2b11e4bc0d46c517b9595b12e4d90e4c9d2fb2fe7e99a5e8ba369187dcfc45cde1681946d308f19d2fa5852aeef6544e5ab8bb9f8b52ee062748b1f6819ec673a5a6ef)
(br 182
(k 7 13 0xaea929093986a9496a425529a96a1ac50d32ee424dd479694745d0ba5d544ad23779e685a06e526696a7a2cd212e8efb2afb151e648d0b3cd875d92e518bd3948ba56bb1e6a31f68ca6e85a5eae3cce33ed0b48d17a58bb0a3629368cbcd170af25d8aa8936e324294a7b0b8d890c2c29edef341e664aca53cc652724896b2965679b1479d9477b96074f)
(br 187
(k 8 17 0x9ec2cc53bd654642d4bf19616629de8c87493a3d91ebb3cce52a89726ca70d29d28c83951367798a25caf29c9d2a8a730ea3274838109d3f89d4595e3bc65a748f5a90740cef519f43ed0341da525b896290345cfe1a5874bc7fa19033a4fb9a895c851b45471cbe1640d072ece928dde68d8941e3291086a0e6714de63cd1741cfb4795724533748ef51a94a6a7a868ef25a25d3f2be424b5f287956aa3e4a8a32b5ba90f4849eaaaa6ad70ab2887d94ca1214e69ab2a7a96a44368d2a116a4a53faaa5a7d629494850d27eaba6ea387aadcad2f38c57656ef1c7171df0343dca43495a1a8c90d464ba40cb329bccaeaaa86ba477a0e7da3c72a06a352897bbd5d2c321256999e687b943be162d9a9584912d6425d10f438b699a42bd5962b59)
(br 192 (k 7 15 0x11b4cd2340c79a0f4323699a468b9c683a6c456de90a0ec4aab0b1d23d93248d469f92b81bbc625694492d49533748e59487d7cb144e8fa3ed22106c3a2449c48cee24f2cc8e551e52554914ccd47284a3290b3bd6a528e5455554f4aaaea529ca4ea6c72a070b0ce3d9d2d327eab9a65da06ef2a8990bd2aba40212e5aa044f5792cac2614e51b5d2912958a4b57d5950d554f93a7124cce916a62de6a359) (br 197 (k 8 16 0x206ef3150b4645a8779a53a0aaa12749b5d95f950692bd4253936196694e9054328c2f4f9aaa4a86885e25075566a51c4957641a8e4952979dbc92e24a3c1ca8ad2aed572a2674716b1729c99c1f7a7d1033ed076289ec0d079a97d59cf938e1640d3f778a3e8d8941e3251d1755c99aaf07a1a44434b340de62448351cf3274e5478912ecaf74946a52ba8697d2a2b7a434d435652073d5a90b3bd3d2a8a33cd494e4749475d292aec849cd9474c354a4850d176a590b9f90b87954b5aa891252f34e43ce969fd55650aa1e96b3d27f0d62943644e92069fd257958479a1687d549c93f54539a6e14aadf443d39aadd49b9d36530a74af2296935d435ca3bcfb41d514f490aeaaaa0e9e9744f6ae34caf53a0f7d0fb41d0ec7a4259af499d962b59) (br 202 (k 8 16 0x11b1de4c9d2659472b2169795e71a668b9de83a0c81a3699d1c23ca385a6626e368b93356d178392b81885a3ca57daec1fea24cd8a41d338ca1694bcc99aa297a6a14f2b38d0d4de16436068b8a345ddee51c645e1e8390d4b53d055275ca1a96b552567d9d286a951541e163a579a893f19451a0626d16a521a85a068bb947dc55a63cd4d25e94cf56543445e969fd5486b958a4acfb2968b256d3256a34fc95a43037793d43432d949e954a4a1aa53163359) (br 207 (br 172 (k 8 17 0x8a94b2b14abb22e999c681a1ae555483bcd0f12b4beaa8ca5a9ea1a395191f43eb1477ad69a154b5315190a8b5256c50da628aa5ab96fa19486a1d8f266b3b28434ce2849b38ca6f32ae99ba44652e8f529a43bcb38a8aa284779550faa8cb5a89116655d174ce9a2ecacf3628a3aae8aacb4359d6156d555250d728e943c29bcca35293ca390345dca4cd297991948d335da1f870b38a88f728e5555152d6ca3957541d55a688f28c7952a747298a394190e4434fa96be482a88c550848a823eb14b339) (k 7 14 0x176ef42d192722bca39594750529535e641c81d1d5745d767d0ef42d07a4872b0e9ad24f916b394490b394efbc841e926961dd25a485e25078c9190f49d454b50a381a0e7da173516a2d1c683b0e4ba8e5d26a8aaf43bd4e4bdf77a2ca9097ac52469f94eef12181a0e99cd51942f529110b45d1b3ed07748e5478a741de63bd46a5)) (br 212 (k 7 14 0xcb0b594ef15ec54642ed037786d13499d95212f58a8588399cbf45e6a4d5258ca44be8ba454b0cd4bd1125d48954554e5478fb41dd2495e640d2b3bcc526d46a508bd2d034fd339a8f341d034ce4a4fd1b4ce1a4d5075562a7d29225e85d2ca0ded6920e9ba5f3925e57aca8bcfd0faaa32069368912a87ac517ab521f559e9214bd334f4599ca90df42ca524caf499d962a4dd3f22f394861b59) (br 172 (k 8 17 0xf927a869dea8ad45aaaa86b1459a431513a43eaaaea1ae503c96b615d54f90aa210790a1659cac90a932f0c590cdc90ce6aa2ccf95567a5557545519968651f61a5d143488693c87a3bc9a409176953aa88912a895a468ba72949ac9c8dd6f4856a6944e9547d22e77ad6aa2d45f5ca4ce9290a45391f27d0b540a858b4d2565a899575754b5ca2d6aa3ed078a8ef1a677a5b551df151e6c5194779d2e5c39155d4488da4cb94652d5191221e8ba328da50b146a3ec96d5477ad465314e5278959c677b94c51deb519506315912d4e59caf4699de1eb12268ef434daa8872a5a8c8da1ea458a3bd514656a3bd07274b58a89143ccb6529218a1a285a52ec4b64286a325d0b3509c653798394f35569214ac2509a5294e519479172cd65256aeaeab29e68bb9555435d21746523c7d31546a5) (k 7 16 0x146b4d1d1729d070e983cccb2b0ab4b4218a77a169ad25a14e579b79354b5395ed69c4897de6aa4cd15839499092d45441d0b45892929f33522a2d1559aa4a729551f56a8a974839c7652468a9034ba666c5694cd4f7ddea44579553951e2cce5435e642d2f21b1b48d173ecef4cd077490740c4dbbd46a5)))))))))))
(br 87
(br 172
(k 7 17 0x55cb1a9a4ec1d375749745c485f641e825a90348e2ec50956d9ca838db41e2eb707b3a4b77d8fb40e2e39532d31325ac6481a2e3ec6d8a72557a47df272bcc629365bb8ca8a7b0333ebdaae908f338eaa3ce2bcb2a8d2aeabcaa32d6157d2debc9caaddb51f5955525a55c489fa76f34bd1f16efb45c8cc0eba3ed1f38d034b8e32a25358a8cc0e8f4f)
(br 177
(k 7 13 0xa347cf341c4b4e51e68b8ff123cd032ace32a8e340d17a38e38d92ec523e8b890c0ca347cc7351f6719e638e36ae92e9b08ba46837d9e6484b528e0e71adc71881c94b55043da5acdadea192efb247176287db62cda4aa1c1c4c8f68dadf1725d3626c7d9ece93cca36987da365dc5c71b94968d38ba8643f02b6b6d6f3b)
(br 182 (k 7 14 0x11b3ccfb55d472567dc5d0310348af6ab9470705bc6d237194b57c2aa8f2347c91c6de62569da3ef31cd3738d4348df61f74348e2e48479954798fd47838b2d0cbdad35112251ad290b14a4a2e90cd451c66074f) (br 187 (k 8 17 0xce96adef360d0338c3cce340cd326d19cd903b7a2e969a54312a5a8ca3e569164ea4e85ba549726c651d49d1e4aa2dd5f38d0350cd3314d3810a32558a28d362d5174963228da67d11b28ce3628aaafa0640e869a8b5495171e53f8c8fb45c9969a4462a3238d6e69a9416ee328cbb8d906c195d57d1f51d1b79846d8aa1bcc79addf6484799543f51e0e8b82acd551242bc8aa8da8e4bb1441abe7f256a3c66074f) (br 192 (k 7 16 0x141554aada5b96a51246ef2948929f5f274a2ec526e4de1e43e0e8ba6c799d24c946d322e1a4e9868bb6d89972adc9b989312471963e8cb3f9568620e819fea23cd0745d362ec6724671a0d7f1f2f351c71906e55b872a1a434e548712536d2891cb290e579a2e83ba48b92a3ebe58a10338d1224e242271279664994a66b4f) (br 197 (k 7 15 0xf334ca340c5aa4a4c99ccd8949faaea3a6f6f2071750c41d03518fb2d9354555d8784ab151950d6a45cb516f7a7d10345c215553f629354953d8c8e326c831dda6911175b9a6a510e51d0751b6228ef6b49475e56a2d850d96339d23d954519e63f2067d9c75d46d474896f0aa1fa8f8520e8199d1724a2d55f4661a28d479aa2a7dd4855cfab7b0af320d0338c8da0651e0e6745f2a3cd1740cfb38d4b4f) (br 202 (k 7 14 0x1073ec52d5f959f64663e83bcc9a87fa89078c87d62c0d1710f5b9a6244a520f4120e87a06671cab7132aeb4c9b467361f703b795f545032944c9e681a3671b4c83add19968e30e45527e5ea9aba9039aa4a8ab14519069b1e67da06d33ea2f3b) (br 82 (k 6 15 0x146c5116b712b191f481b4cc184191691bed1b3cce35b8ba176f345d1b40cce3edd241d033946351d3c728aa69aea8ca4a9a8b7174673a4a3a7ea44acfb29de6819c6699479f) (br 212 (k 7 14 0x4645ba32629236f07ea392f85206839c65b99c81c5c16f5543469c5736494e54550db7886c8d038bcec2de69a2e909a6aabeb0aba86953e7a1a6698aa6a550bd3e6aa8c95126d1986a2a51e6a1559d034250999aa74b55f45ee34275379add5251a7151465ac36767d) (k 8 16 0x20687d1c5ac5d070ba2d8fb45d075aad240ce336d0751d3c4dc9741d174d88ba6c83699894e569085554fd8a4b53d8c8449d343286afa6c4493fa49d2c52ca92c64a49d251cd69e1d3432be9b112a49d2c52cb194d78e43d5d25c8cd1d17137071c6315194d54e4b90338e8e8b9350f38951e0f4fde883aae4ba2e9b24b1908bb5a2eaaa7ec51f68b932d308318e8622f4355d36bd8591a5393a4211d26370d554fd8a40d078c90328e6b4fd9a449a8873faf671ad2518b628d172d45b9d8a340c92c65351c67d936d30fb7986726646286cb11cfb29e0640d07518c571d3d239f))))))))))
(br 72 (k 7 13 0xd312a7d1a76f4b45da968aa36494fb278fb87cdc3bd9c8c91b4bcef43cfb2b897a329923c7b3bd5c998e3455334c8d313d3343cf6479771714b5daae1ca4f155572ee665193387c1ca7a667da1e85a567791e4dde651a5c34cc57985993e8b1bc59bedd221677a2c8338c7325d1e18546a5) (br 67 (k 6 15 0x1ca83a2d0f116d320e87aec43d6e3da5c309323ea3229a5ea30339e4292246993649798329665092a4906539464792256e22c9d43dd2484e522cb327d035191ea5) (br 62 (k 5 11 0x28cd33bc2cd464ab148788f5d865aece91dc5d45c8f458195153ca647b6990711d469b) (br 57 (k 7 13 0x95394ad956e94a4f912e699f64e8bb34c9dca95434dd23c8e5456d24ca522332d21ebf23317ca9a48788a954999a62e43d075f947a90de879074590734ce38b8d34c83da5df75920e8b91757d07278a3ab92f6d0e35b91e518bb25c9d28eda2dc5d28cf3278ca17627c351740c9f2cc95ab83396e62d253922682495173ec3a8aa32a74a3748f33a5a6a5) (br 52 (k 7 17 0x34cc50bb0ecef4193a448971bd2a3bc6b254c5459663badc5da668da4687966699252d5e66716a6998a5d16a4ec1c4eba420d2e8f21e478a63cd2b43c41e1ee5458e34cc3ee7e87bcc8f4b9073bd0f1bd175d9571dd370f34b9ece9265a69b) (k 8 19 0x4ae244cd2545eb655ba4a893a9eca465946f909d8a86d27479728ca22c976283693ae517420994c5ad9568c85b8c279a5c9d4a80b4ab36b94bd1751512e51b14336d06d454955d9a622c99518953144d194a11d4e516e51a321c9b52e3e48b1bd3a1d4e5454f245c6f3ec99028a343d5d0f23bd1741ca64ceb655b9451d549795715146c50cd64458f24cce32b68cbcd2e3cd763cce96995412e6994934d165a9244a9433912e459e487c641e50741a664da1e91a367d9c669a256e2e88fa5c8b53d250b74bbec3ecf29d116b57988ca04753140de493a93a2e8ca8316a52d16890de795184da5c8b08e4da8c9d47845e66878b68b34c26cea3b9063389a2a91e32a7445a4a37a8dd2a5))))))))))
private theorem closedC1 : ClosedState 0 238 (0x10001004080010000000000000000000000, 0x1c4009400100000000000000000000000) :=
  (br 147 closedC1_1 (br 107 closedC1_2 closedC1_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x18001004000010000000000000000000000, 0x1d4809480c00000000000000000000000) :=
(br 101
(br 79 (k 8 13 0x1399aa0690a8c4861636e32464894e4999a88b3cd331e72529c99939279da44484814895a1164ca464e9d9075da6c3ec911463ba790751d374ed633e8314fa37d3cce2a34f2dd19ac9214d63a1ac8b51c9993abc93a564cc911ed25378c54d43c9e694c955d3e8e31c6858374d57d29539650a31d84a3ecd5254cb34a396e49d472dd7945aba2ab4f22abcc1ce33a52b574fa1368c8d7354ad5d2dd321d49924281bcd4e18c979fca72ddf6eb) (br 91 (k 7 15 0xcd3ac792ec5aa747595eaca3a8b02d3cdd69393632ab51fcbb6b93b8e8d749d1d22c2527da336331a86eb1fc45aec75a7441abe6a950aa9da4e8e88ea253635d27474f34a9321f661d64618ec675789b2bc6745833ab2c349c338c3acabd3a2b29d2b48326c9966b6c75a4eac921292bdaba129b76511b855d453cd4c5668eb1cd16b3) (br 107 (k 7 15 0x399067b4fc9325e49c8423a9590c8cc3099244832a29a9fc3388e3f8ae8d23b19518f60cf5b043b1857519876f186919fca6a6f334d83ea8c99b348ca451e56c3ed6356d19aeb3e8da8c46d1ac493693c8d5e232a326acd24526db29aa193293895244996d8a1c8ca7265264ce7624586b315131936a69329398a5bc57947511464dccdb62b291cf533544a8a658703) (k 8 19 0x16a3cc9c4951950e4e49cc3a39279bc0c628a3cde069fa6a8b127489d69508e3cc63339d648cc34664eb301cc8b28c919dab2a7b0d1d3366edb1e691a5e40d3f0f35352251c863a0f34a52a51c853f4ad0322d3613d90bcdd60913193279c0cc102748acd8628e91a5e631d492a6431a52b366a9c3392961a7630cae30e8e75903484b3334eb1253160694966c3539bc6d9214d52b36e4e0fb03484db26e3a40c8cb6ca7669dc18e063b8c34d5161dd1d49d662452a758634bd230de3d9e71d26c81b34eb0aca4e63264f38189130566c35387730db67f1d6668319e64cc0d87070b5494c5908c39a8f328e33d749298b2109961abf35246978de9a9864509961abe79a46598189191d79c0cee2572324e49e42f34a8a7a3a9d9dc4ed4f4766a38d1f8c937371c69194f4976a2d47d53d2548535c491561c9db6af))))
(br 107
(br 89 (k 7 11 0x28c970f28d91b1e4f61e44346d4674aec92a2e24b294f4f61f4a751b3443935544e54a5323b4f6c31262354e5292529ced172995192ab713345536454ca45d5a293154a55122a8bcce564a5355548ea55159e89929e3e252cd11a7d4764a56632c1) (br 114 (k 7 14 0x264749068fc6c932769189b23c932bd824b94612a69604af25ca35651d5a9224952b47d9adb13b29e668b96a62c0c99a36544994cc2966a46ca4c5958c5546922768bc54c54ce86604991a4914764ac3) (br 109 (br 154 (k 7 14 0x23c5d19ca33052716e1f73b0fd27d28a32bcb73a8eb49e528b96c99292266a2b7aca8ba524ee2a8fcdc8ca920d63d0d65188d279481a75266ca6ca6047d2e6a24f62a4a51514fcc972a4cf519b78c12e4cd499a91365b8f52799d8c323199eaa258d2794d349b99a8aac235266ca67a8fa4b21) (k 8 17 0x181244cd2e481a66478bb499394cd463052e7f0ed1f48d5d88d518995a88d6189924cc328d735112ea89154a49945d4d608c1c488a8bd79536be24a991e5296259a9b25297a662f6afd9455554448894d932b524699a55159e84a9a4ca954b9336922d4a32bdd25ec30cad28e2b899b85da54af224ad28c8d26e998f88f20ca32349b2644695a4ca3a672467dc5e4ab72a661a06999154ce562e5172664a16a57adc9774895a8c832be3f2713345c9918660996ca228aa1f48926c910cd246ba995a87d24c5d9db2b27b0324eaea9ea4cce4b19)) (k 8 16 0xb1adc993050639bed2b4cd231631cdf674c6c28d86759152953548883b0ca35a99a2773f5d4a1a6b1b5d98a46c2b5766296a6691560bec58df65da9e91c95191da8abae2e19b4317666a6d2731426cc329d822e95a33c5e5674a047d8c11da7b4843dcd49ac5d7622afb3a445d335d9d73504da0c9348d5e3ec8348cbb5ac856e304671cc9323d2362a544d5199eaa21d6b1d34991333b4987d8b9a8ced0e2bf3d235654cd8924a609735131527919352771913d5254d2664a23a92933834ed4d2053d9a94b510c64ca7733146c5618c54ce2f03))))
(br 98
(k 7 15 0x4962e9da3c819ca1024a9ca91335662cce5518ed4f85ca1727294819ca51b0d4ef30a781c1c4ae0672abc53cc32553b9f84dc9caf30ccd728cd167278badc5b94e578b728d86fb1ca81879d3d5e23c97598a7a8cf35c84b95e459ca8f3cd8612eb311e4bb0c81abe4ee3)
(br 97
(br 131
(k 6 11 0x28638e4e9a929534e34f535c38b730e8f1e8e3cea5f212a290a324ccb55964e24e9d98e6a49c4ecc7352c8b511f35459272d451d0f3529cdb03)
(br 91 (k 7 12 0x13652aaa8aa4ab322d2108f29e6ee524a495668c8a12165d8e6579168f1ac35a16b39bb6c4d4a55989aaaa8aacd219e8d6a194eeb0691fe9e5a91224b4d4bca7ab3292653b6d92915594a4a8aa062e3b43f94a9d216cd30566fb) (br 87 (k 5 9 0x6b4ac7988f81a2c22e559a8c63f92b8ca4edb08f7188f6da06e5) (br 83 (k 6 12 0x15a9122ef31d679a2a7db04a314fa8a4e466ca62ca123cfb1f648a654d45e6a52c0c22a91479194c8f6669554951560acc154cd5651d6092797925818c11fd03495e6e5) (br 67 (k 6 8 0x45b8c26dc6e53acfb0997dc0c4c99a60acc38c4dbeceb8b8b549440a6c4d91afb81925454730ca915993738dca8f) (br 63 (k 6 10 0x22e79a869b20cb91e6b32ba49e2e9093750d8b7284db168bd3c8bace0625d2745dd622f4f6d8b340cdb1b71d3adf68f) (br 55 (k 5 8 0x59a5c36d27478b34add67dca43d86d88e938fd1f3b1460891ce0c4b995152451e63) (br 51 (k 6 11 0x909cae33ac5e5064db6c319e6608ca76a324dacc59c0c8b9354a517195c62368b9164db8d66157a1b8d3772824eeeb345dd61ac9b08e8b936b38189aa3285cdc45ec68eb8db68f) (k 8 18 0x22ced46503216458c622e3297a0699116448b52746541b0441872b8d334d9727b05b4da8c22c3991641e9d2e0e54866fa723b0e1d697b38728fd294eeae12eb31329db6ce555eee40ce5978e53ec7dc0e8e2cd3540ceb4664e25251cbb7dcd4e326b2528e999c71949c1228b719768a9f7438ba3c7d871c6481beca79ca7da77438b8bda96e340d3b42ceb20719939434ac3951ee30f2fb1b45911e3191a369943ec9b6da423691672a0c459da8193251a84b90f246916348dab34b93c2248b4d8db419437d82ed1b8bb8ceb26aa8bec8c9174da6a7dc0c9e9f67188b4daa28cb6ca1a46e54795c176db3ce6eab8ae1ccfb2ccdb1368ca2ceb8b84d9128f3b46da57194bc42cd28ca648ba5659916224691e4bb6d9e62cdf6c128d2e5f)))))))))
(br 102 (br 117 (k 5 10 0x45d3eb294a5aaec42d3ea714f41d3e8badc95a3edb06fa794e7d92951e2e29cfb45eca29d4ab3) (br 113 (br 147 (k 5 11 0x11752cf348d1eb3264a341c8ba5e85a46a7206959b6af) (br 172 (k 5 9 0x274af2335d205754744da16baa3ae54f43968765) (k 8 26 0x1ecd5a5615751947529453a3453a86469550b1033066a535214d53d85d3c439464ba0e27d4e56ca730503a7a6c58d2f9a91a4d5851d4a58ca1629cadd3d37db26a4da32a1abc27a9bafa863066a4d4a58ca17d113dafb125968640d2f3066a30b252673529632859431833542e9fc716153e6a529ca14b1926d4f92aca9eef45253dafb2ec4a86525254f66a31e1ecd575296328598959543099349833542e9fb315f92a7a40d2f9a93d8ca17a912f9a8a32be86305034bd5b4d8becd5c5695855d4a58ca1650c31a0660cd50ba7e7c26d2f9aabe3188fcd465494a58c93d85e546157d5854f5766a45d4a4d539ba93526c57c65439292953eca50e7b8b27aaf8b9a18c4ad3033066a535214d53d85e0456cc140d2f4db12154c140d2f9a8b32963285ddcb48cccd5729c9338c84fcd525395331d))) (k 8 13 0x22e59a3d0722e2864da4e94c94929f6a539566f313e9aabc132e509b3ee4ab317694a671779adca72528c875194e52d616204aa0de6b284b31f53626c49e4a9a9cab33ed2e23a7719c92a57271667da5cfe129929cac4a6c4de528fcd44cd1f9ab0a3291d92c651e22e99a3c92a1699a6c48d33479064dd3c4ce2eb326a92a664cc7c9aa4a8bbecb55b93d46449a7b3723293cacfb256bb2b29da6a5ba3293c7d5edb))) (k 8 19 0x478bf4f47d2b38c3ba6e2d52e5796f1d22e9590659a3eeb0e540d1d2eca71f5e629a4f51927cfb23d1555d2b9da6db640ce536c97718bcaaa59a2edb28d4341c7d23ca726e8ba32a1a0e47adc286a74d9466da0e42d2ee39389591b1ae3e28d1edb41c9ec0c4adb6bb206a1a768ebec0fadb51cf3a78398eb8d5e22ca3092c0d4e72c74972063b63ab34ec8eabc9395e8badc3ce3a8ba76bb4394954581159606ca2a96a2d42aa07956052b3d1f48b9b659d54ac8fac0d343492b29d073e9295a7033516a769f71d75b0411a8f42d191fc46a329aabcee5653b0b4f39ba2eb9))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x10001004002000400000000000000000000, 0x1d641b480410000000000000000000000) :=
(br 113
(br 95 (k 7 15 0x2064e912744092217a5c8dc3c6315e4e8c54949d13a810755d48acc0e683408898e91b1544c9dc4f2bc9d4882bd232759c344dd2bac8ad957434ae129d855a774353d0d4ae4eab93b4ad2e4ec0f244a0445a1a1b170fa59cdc9dcbe3626f174a49bd2d6b46ca6cae1e0fa86c9c3d91f1989b944893287885c3cb74e886a45d61dd271670f44d5eef0ef3989d245297591743d0b3ad2e9f) (br 102 (k 7 18 0x11ee52ec728eea74dd2f0e593abca195e3591e29c8f59862a5d030f0912b5354794e8795f07132849410a4496a4796251d46509071a6aeab6a1a8ee342069a8ca6bb5127a6a5e86a328ea83793084cd948ea178d2681fd32ad474e52ed494e5191e6a22cc5788a268aa2890a30ab48f10a9aa8450a6652c714248891478810955a9f) (br 137 (k 7 13 0x25cb7047ab491ae8bbb8842ab51d2450218b1c26e3b92e711757615a47d75710c42148f94a058e9f12f63856c5d2f4f8a8a32c749d5f2b0bb3f9169393a2b4bb4758e48bbc0d68955497a3c23a6d8e0d623abc7d23c9793835b1c63a668f4bc8ca7e2e106af1e48b11ec7244979fddee518e3951bb4a722dcef16f2718f1744891175330d) (br 151 (k 8 16 0x1d65dbbc4e9229f2bc146e25cd375444d9d93550d278b9272575994b1c274c51844e98a918ca722449d14261314d2052348c2c72eca12be525c93c5d9d68789da3b3752d0f6389f5784e98a308c548c653913a3098a6917657943292e49e171de18d174a53b638ad4f849156714a44790a389a4a12e49e251d637ae6878d6224b941c8f2b42d0fee231d072be764acef3acbb2be52559323315e4e9222449d3d8814289f2055a0a457924639ca579a461284912e49e4111d43ca710218ab45396ee516e42a7d8e142c7204639d63fbbce50e29f5d8e541cef10a9f4e881488a4862c74d55e790312ab49435356389bb1e2e176c721eaf7284db1cbb1ca91778ad4ed173153e5d) (k 8 15 0x87a9e2f93f1726442539ae939b695d5c4e596949aaca49caaa96a751d2e2cc9433bd07aeaca8ed4457a6648d2b778fb9b83fbbcb72be4e214992b48f1fc4795a9f8788dcdc91a6e95bbc77a9e5396e57c9c428af1fd3218e99b8c3cf23bd3716e57c9c4798e4fc3ca3a4e5396e3b935779ca4ed3e7912891bbc57a673715f270af6393f0f2ba9a8ee40a562edde728712dd3e791987f1dc3fa7c94a76394e279081395714ecf2ad24e77adc8249d4f15a47a8e5bbbc638ad3cc3c9e49d4f23c9f25685a463cbbc4ac7972a6aa4c3cbb4b)))))
(br 133
(br 85
(k 7 17 0xeb22c2995c5d8bb214a61125f5191677143484bb14c6b18f51c6b1dd1237a8dde1df13484cd34ceb9f9194342b5df4306b77c4c9b97b1c2b8ee8f242978489fceb23a56b1c9d09174aeddea725c4ad4e4b91e89c9c2b53f4acbb17d8e08d5d90a459467731ca77791f0703bcbd27819031dca377a0ebf)
(br 148
(k 8 19 0x2ceaaa7c2794e95cbc5da8695cfc8f03c97e2253b90a761e4593f27e96a9697ada84a267f0dd690b729f663fa5f2143d762965bb9449912ad4ac628891bc812dcee49aec9ba125bc3d4641d3750c9bd552b24697a57135b490a5f3b2570963bbc4fe0e0a34bd3f2b8790f2562de1ea37789fa772152ca344d8e44ce959bec9b889a56c797a4e31e0e4fd7ed31de59a926390750eaa31ec6155748e25b946ef50cc75d853bbe1eeb)
(br 157 (k 8 15 0xa7a1e77d4477a1e932fc979064895a8797e8912e5b9ca9d26a86b14779a62fc93268efbc9760d397b1d0f16abf17663a1eef3951208f77bac77becd34e8d36291c2af354b51326a81c85de3bd373ee5e3be1e26eb3c0d09206ef5fa4e1de899a67d9d6896355124cbb63d2c5d9134bce92fd12c6aa227cb74e94d4b4694658a29ba509f44976c695ba893b5513244e54c5868bf46d2f3a459d6997a375504498b274cd195f9d34da488398ae91a6bf334999a881a1eef34dcb7f206759ca598b334d433eceb638eb3956e1ca96a1b2f1122dcd23cc847dc4dde4acef8388795b0341cd33bd7e61) (br 76 (k 8 18 0x91d752d4748ed05356844adde63a4e3ee1e83e0c4895a72a1f951413965a86a3a2fce99a872d4579276b226e95946ef31c95a370f49d07c1874cd51d13b5917e51a3683e0f964ac912b463b94aaabb0fcae3c86a3aaaaba41d27a0875a26ef31d0749c77c3cafa72baaa875d45b527472ee66a3bd358e87f29c9dac84ecd72bbf08346eaa1de9d1de5398e89636565555d56889946ef49dca3acfb87ddc81966458772e546758ef1fd8e1334dc9363c4ce9478c75392e938a3334eb3ee1e26e95bbcd35fa0f4708eaaa87a8ca7275de1468963877c74fb20e1a72adc95a0620c9140e5a3bd035552d72919869279a8614ad030ad554c2e50c335434568a772a2477a1e72a772a15a48bbd2b395032828cc374f2f) (br 40 (k 7 14 0x4dc7727e44d779b87f26cbb97b1c3358ea749c2b4bb6393f4ddde95c1c8ca130f2aa8eafca799a5b9d67d88ecdd334ac44a7c9bdbc89a57271f675cfd8e4fd5d5250d292acc852b8390d2568ca6f033ad075f8a5a8ea1a6f23464c50a344c7940871ae9cb2d2b296c843a543a898b2b779494642df4990bbcfb3ae1f4d) (br 49 (br 202 (k 6 11 0xee95a6e53bbc970fbb19ca5db1c7792e2ed8f0715abf2130f069424c231d4f41c56bbcbf448ef49ca743d074e8ef62a374d) (br 211 (k 6 8 0x7da6eef49c2ed8e77a57070a4c0d0795afc90c3c40ceb5f90d4ae0e49d8e3ae1e4fd2d4652b4dddf4d) (br 220 (k 7 14 0x4d44b53aa890f62e647797e8791c1e66a96a3a17e8939509a0984878e59aa3a5e4c5ac95d7703d24546748e27295a2129d544c5cc85fa24396f279424c251c5fa1fcb238bf0f284e648ca126111cae2b4e510f2ff0e1eab68c91c4253aa898b992323ca12a49ca90986ee56c3d4644253a62e653f4d) (k 8 14 0x9bbbd0f2fc62d648da336518e5f9de4ad1983e6c5fa6e4ddde08c5b8390743cefd0dac4adde83a4e4ad7e4ad1b87ddc6397e3bcc78795c4addecf92b46e7e4b94ea7a4e3ee1e5f91983d1c5c8b94eaf23bd1243d8a24ea36ed9350696274255e4c5ac91d4652db285ca129d5e4c5233652334bcd85cd4484a74879de81927a5a24c514b5951241cef4e98bd10e54eaf262919b2937a5e6ed69f26e5392e1473763a7e28e1e9388f2fd2b3be0e8d89fa9e95a6eef49c23d4666a4244c3caaa56bf2568cc1cde43c9b8ee53bbd27146c718f072b89ba56ef49c77a9f07256bf43d1bbb9372c6c725ca7a9c7791363a6a86a570749cbf43e5f83)))) (k 6 13 0x2dc3fa4e9fb1d0f18ea7c1c4867ea0a6a9b8e995a329692d485d64b51989a12ef12b43e0686903599debf)))))))
(br 98
(br 119
(br 148 (k 5 10 0xa4d541c481aaadaa695424a432d2423d0bf448e284a741ac654f92d318ee389d2a3) (br 168 (k 6 17 0x26a650a32fc620c4650f45d9aa1a890b90a6e2878b9c4b3286945590651745544d2453512491135da566ba1e611130913544ba45a4e90866a869c489a8481) (br 178 (k 6 12 0x519232d49452d4750e4a9ba8243c3d9a8a3124919698c53e96b7af6b19492e64e84935aba1f170b94eaea96d345d93a519aeab) (br 183 (k 6 8 0x1493a49594490a1e63206879af3b2922bcd374c5c5d9466baac4d62e4367655963554aa9466735e9b5b) (br 188 (k 5 9 0x25aa4a4a63571a6a2559044c850d96a9aaaae41c4b92045daaa9ae925b09) (br 193 (k 6 11 0xa30893a6423f946bb26a86a5a910bb246429792751b5c278922a8bb3f874c855e23cb74593a17e89424e94894d2c6630f4ab2ecd7245464261f47) (k 8 19 0x4d55915490a742ad179aa13751171a4b91729d9aab2a0db45ca132d434ac9d2b8aaa4e8aaae65b4d2d2879212fca3a48ab4ed6d585412434929b694488b2755712da68c655a8c51c3d721fc34abca3244a6955d25052d84d1c45e6a90a1aa0a9a26a90a1ab94265bc921a9a89bdd444cb69a484ba93a2e65b4d24287cec3a64287c5c3a4a35d85e1e9ae41aae8fbf1752769aa0a1a6664a1729d9aa13b525aa4a1a92a6a18c7e5ed471d32143e2e55c92c850f9d883aeca335d57ab1615055529aa0aab470a449b4b32535615042493b355c891155a574a13a11179aa1a2ecd7a6890d556d0ce308fe489462e53b3543430a1e224e9579461a4894ed368f972762769f12cbb35e9ab69212065a86886c5cb49d34d2428997f3b08b5d93a1787a22d066baae8f8d)))))))
(br 125 (k 7 15 0x90b5ca71213887f25d0f5b8892447151883dd5a57492f51d173a71a244a14ed4d45ef21d2a3c5cd743ede53474a1f17b292144c38a8ce994a7c41c731fcb735c4fa8c519d2914487f244d2849dc908b7899d21a59a810912753e8796eb3) (k 8 16 0x28c972568ca2c811135d93e45c5c4ecb322c9f2ac53d134acc64f9569dcbd5e2269125c46d229ca9c244af25dd2479164da7c53936bb8b8892044ed464ba7ca6a768b89e1c56623d02915f84f9732122c90a5c20522bf1125c87f2fcc64f8612e516a36bc0c45a4228457916894e4b919b1909f44972a31129c9727181c3c5192144d168b848916a34fc38a5d3e408e925e7497e66cd45199a5fc3444ab25c9d3210ce225766ba1e4508f1ecc62f263464e9a68918b93c435212884baec5b4acc64da2e28c9112e5794666cd50d9da7c908b65192148a1e8b0bf8c890b3455749128181c1c4860e8d8a735e2e2445b4846ba045d9ae450b651e424f819130914a51f070ff174593723d1351d2f0e251b5c9dc9d234a41c6266bc5d3ed3)))
(br 93
(br 148
(k 8 19 0x50e5ee54850725f1724212fa193c3f4ed2b17c9da573f142aaa769f8384fc1d3f91a9627c95a872f0fe4654397b5e26c72aa2a35928d2122daf0f08bb5d2f27cb72be2622caf83b4c83a1e2dd3f34d354f835d2f90adcee2429f52d2f1ad132b40af5bc8513b6a6a778b81fe5ab1db4a1a6b2b29d8efb07dadd198b86b3ec839d2a74f86b1dcfb29d8eeb2b284a764253b15d2756e728f6568e3593c89d24aae93a7915d849aeaca766b979555752d2aaae9354b686ad9f74f16ea18ad959136d256d7071508928796eeb4ee422ac9322c394813895a7f157ae96572b0a49157a1a96959855768e9dc8626297572f69dcfc536a29fbac3aeaab688baea6b21748a18e5359f6892b49b274448464d93a4989d289f428a344491a118fa4912d425124d91a4e9844d8fae90e526c6235c7f27c9b3b9c43ba0546ef)
(br 168
(k 8 16 0x2eb5713e4ecad6d518ba890648eaab0928623a92bca3a6baaa3e9e43bd0735cc72754656ae43bce527d123cba45bd3f958a1cae9669863bbcaf14674a7ed78189793f3313ea326681b1e0e0cd071de4ba0d3340c7793e8392f2b7592f5654b87a3628e53cac97ab2669d3031de63c1c20e5e83a56eb296acc3d1bca98c26eb7a7c7f4fcaf81a3641dd65d5591472de273f5bd1b41dae146a5cad3727e9bc0ca1a8296a328ea5713779595d4a152e1f4d0b79fa5e4fd2f8392f4f8acb1e1e8d95e1af4f4fd2f29e97b1d0f27caf8184bae70743d4320dd625ed727cb76984b75e19a6e69cbc6ad435555d95a5ee918f130c797a6b4b43ddf3b08b2060e53844902a39dc57089204ee45c1ca777897c1c434a144916ef3ad8e28ca120c8b08972a1b1348d0746daeab)
(br 153
(k 7 15 0x7291690a2e8cada4bd6f1348cbc8c7b29121f8899f81995691b1e5e4fc1c4fd09639164fc3c9d13a7490745d0f276da564cd3a6323a46b9568bd949d9ac0c27d2f8390695a86eb08b6b9135b94e4fa369185f22e0ed3)
(br 178
(k 7 14 0x72adc8b33475a0e81a36630eb4dcfb40d1b31e546b9df4d10722dde72aac46e5e0f2fb4243ec795bbae9640e2666c5c27e77c4c77d2ce93369a25a92d374e9a875a12a7cbd4b33492ba474d349799aa59d2928e9a6e9cc60f2c8946ba99b2d525255349dca8d72bc1c65e89a9aef41c9d5593926e7dd2c8c95eb7a9e9ba7e929df133362f47)
(br 183 (k 8 20 0x2dcd3490d35925e66c2446ae4e90ef2887e4bcc64be76559696e5494262e2d2a4a72c6d348791b40da76554d90a5ea598c5b5de5b9d687cec6ba0e5395eab22717a3a2434d72849d24ecab45c29735495399d969a688da07214bc95d2cc635ca741caf55a2f4744ed45c922849d224289a5f696e53921e3794b9d93b28957894244ecb73b93ee926e97a0e4262f5b44e8420491848ef4ecb77488d5c8899d2a5d343f29a6323697cec495deab22697c5d12144912845ba064b5177792f45d3e45dca4ed1763a244b7913b4366a8e96d96a822ad175353bbc93514955d4b3244d2f28ed24be92396724bca322651a2539248699ec44adcd24bd1384941123a5a869fa829da5f792f229146dc924aaea5991a428d1344da4c6d25391df09ad9848789f7794e3bc8b838ef40cce0fb90a5e3ca249b5b84dadd469d) (br 188 (k 8 15 0xfe40cb675946795a5391cb194243194e8395e4593e818a4dd455a9b85655de72877c85191d74b207132865d8ba2416e9da255513dde0ef434a344add193b8ef34d3e22e897289486a2e45a06293752438517355778897293477881394ef388f65188926d6e9d142117071024b9dcf214909248a78c83bdd681a0e8d98c3be2674a974d20675a0e91a373b0ee239ae8394e57aac27d3f53caf3be265552d908bb174488d244a10b7465033b93b0ee5bb529d98dde28d2f6393b45d3e45dca89128ab16f3f53c51a967d92589a2eef0eb434fb46d03318c755cbc9a13e7112e539eca32dd3b47) (br 78 (k 6 9 0x2d4eb635830de5790d3ec8c9f53e710ef3792e3ad4e7b1020d69f1e51322d124dadc51dde8396ea3) (br 68 (br 193 (k 7 17 0x1177da06770de538fe28489adca33b828d6e771d8519dc8aef0ee5ba2e838e91854e8122e9db948b96e57a2ca59570eb28cee4599cd731c24a5a929167f0b7909d2a77787f2c6e944e9e40ceb226a5bbe7e16e6b98ca724a5b9fcab9786b9571327e5396ee90a731cd731cbcde31e1e11377a067722d5f47) (br 198 (k 5 10 0x4ec4ee5e632aca4a13172929294b44e9a28d6946e76276ef4bca735d072bd564850f52e2f47) (br 203 (k 7 12 0x45e4284a96ef40c5ba2e838e953a04a68b78ba7c8bb94272a4b034d654a2484e92132f52cc643d3731c83a573553d1b9d8ef2bd0731d5624b138bd1c2dcee4d50d1a657c84848c43b135aeb7ad296a45778510fc635350f16f174f9634258e3bd0317dcba1) (k 8 17 0x20e632433b2ac83d343ee5e4662652643172aa74a4a908b6273213a54b28713a682d91ba694e63ca8a4a329cd34a241d1b21a92aab1343ca352e7614b959f689bbd3f4bcd741caf29d562d3215d47924a8cc4e2f4712f485379d92f5ad3b318ef35d37a6956465098b935494a59214e4a34d1d246e2651a973b12177a7e979ae53a0e57aac53d3f27cef898ba90c5e8fb51079d85a29cc655a9a4bd4b8b843e9a511d6a6a068da1e6321e899d251a973b1de3f88e53a0e57aac4fcaf3be263ca9717a3eac2067726e9f22e7646d0341cc6a695624289da5b91e5194262e5546ba067da363bc9f83a1f4d256819d68da0e8798c779ae819d683a3687cec1dd0729dde579ae728fb44ca363916ab1f62bd4f3be2690c5e8fa1)))) (k 6 11 0x509a47928e72a1b1942416f479794911646ae451c24a3956a687ee977a1e21ad291ab6d24714e4a49e44b5555693650c24c38d)))))))))
(br 148
(br 78
(k 8 18 0x14e5fa7c2153eaacad43053c652b87a668d9253362e93acd2122c409495747594725694a7d5535a3840bac40a8c8b958a5a4241a5e91a4eeb44c90cec388929f55551cac8b4f9552fc6b11ea3484a4a32b6ab2aea433b48c4d525c587b264a3aacae1eef1354853e8b9094592128c90cac23dd65191693a7c5191e90acf0f77c1c5396e4ac90ace2dd470f778ef2dc8f29c51a276d4f89b07ba793695c851359bec22481779169c84494efb23d3ed324e8b89f9a6459fc89a125ba8cc8aaa9ac85de8d94f424aca433b48e1ee5)
(br 83 (k 7 13 0x28e4865656a1eef18cb315a6b840d1d2b2b4d77783fa42ef318d73ed3ed30ad43c9f35cf21de79b383395a6b9e44291e6ba84569ae8990887a4b2b4cd4b97b1c759ae63a5c285d67493269b34121a1c9d2f4adde8da1ee5) (br 63 (k 7 18 0x46d4f49c908d645d2b89ad4a331c28ea1a5b1357a126b92b20543ab93593a7e22ca34fd2326b2b7298eef12b77c3c8b92b18c559362391e6bb1c9f22c51ea297a5a4ae96ef89892a6eef4ad2317f1784a36d316a3bd1b89913639ae1dcc720612fb045c8e93bbc959ac834f8ee408e94589f63bac5f9ae2145522684b94772ccc7388c218e9a9ca7119c7b07714ce53e97ea33c86bb94c722d3293) (br 53 (k 7 16 0x6753511643d4663bbc4f9424790659bac45b4c639a645b5cfb1161164099c8343cd77794d5743aeaaaec84aa8aac1cfb56a1e3ad0f3beda43eca3ed1352e9a1f6ad4e65b831039d0fb5b4d341ceb339af3563844dde7dabc32a5a4d44a484b71ea8cc74f8af09bcbc9f89b5cbf0a331d2189b026b9495964e9aa76ef43dca89) (br 48 (k 7 16 0x1de4b95e3e97e59cac7dce4779d67dc3c639163d2b41dc8f26d356391659b5c69b947786b8f2aa90f35e6aa6b1c759a634c668b1de4211e6bb1c63c3c939ae95a1eef518c75952d2bab2bbe5e1ae18b1c4795e8b1ae95bbe260c6ef5f8879dea3077a1f215196abf408d746d0f0fa47bbdca89) (br 43 (k 7 14 0x28c854843b9663e9e46b9dee90ef35dd23c9a41c5992289b3bc31aea6a72a644d8fa18e793a49738a847d9d631ce534c3babc72a1427d8e6b9ca791de87a368394323dd6172da69aae958ce4234c5b1ca851f6699e4638b67dabe261f69f23caf1f70f5184fb4ceb3bd7e15e5190a9f2047591642bbc77b95d289) (br 38 (k 6 15 0x23c3b98e599c4188e29aa64a10958e6878921ea8c55215de4085ba8ceb458bf5a8459a651b5c48516425a154d46ef43dca08590a5e410fb7791e87a5e43ea65ba8d8e89) (br 33 (k 7 14 0x22d174d49b0f2349d250bbcd316647bacfb1464bcbf8788997eaf1cd0f1e48b28e979ae1ee4695a8c8989ab5e56c7778b72fc4f9ca95bbc1ee26d71af1746da625687bbc8f2fdd63bc212ef518e68116e1ed2b34e4289b1df689) (k 8 18 0x3ec3991651bbc95bac21475946429ddde214388be0d83d114ee2d90aa31d6af4f825aef338b6a3155024847952d134587dc4d2f21ea3638698d3aec4c639161a69a96a6aef43dcb4717e13ed72dd174ac97afea7b1e269188bb5e3628cd325e51b1e0e878bf75ccc20c7723cfb26c7d9364797ed30714b87951a2ed74f8d32780e35150d35959370745c909af0f20ed33ad8e35ceb34d1635d662bc578e642a5eeb24274a268b43c44932214e2a30a1958a36b8a387b1dde22d1711622d46ef46c77c3c77a36d372a4c13669144ad1f4654c885208ef1dcc738874882669a47d1c54231cfb3bce515ed31952b09f5787b2b46badd160f7214296d34d2bb38a4c8696412265a8e72f0ef43eda43c33abe561dc451cc710e26316cf61ca711eda632a8c2dcaf4588528cad35dde1268b2153e408ef72ba4729024fafd122f)))))))))
(br 83 (br 168 (k 6 12 0xe93343be9687a0e334e975a568d94431dde6ba3649d1b40dd6878b783a6495a3687a0e630c7275de8d9d66ba0eab12f3a4ad39466a5e9f819a66b94b3a4bf27dd68d9034bd072fe1f33) (br 173 (k 7 13 0x12e6908324882910ee4fa144f9ca7924e5b90766a5e45d7e4e48b9e6426112750d193bd223bda64b9037293420e9f759de33567819f69d09f3bc774890a3a5ca4e95e97877394f25fa244ae2e938a6c9d3f45e068da5e2dc4f95b03839a646c9734daf33) (br 178 (k 6 12 0x819d634df67790d27d2c7da0669a0ecd11b41e6a92a6ee92e2d38ef35d1b3ed0755cbc24eef1dc9f75afc46535125b5c9e068d893a86a7d2d07334e92fdd627ce5698e940daf33) (br 183 (k 7 11 0x43466c8ca4a723c881848a14c984748a2849425c9434c879264c3790af909073ecab2665e27c817497e89083245de1f66720c91409ca2dc6323d3e9d16ea19ca4e549424c222e4fbad1b35d03bc8d311790a1e97b1d1240d1b3ad3b33) (k 8 21 0xcca129cb522b4e58ca644c89214b129ca12910d6668f2a11f65b9de49cef2dc93cce1a188d331ce53344ca17223bcd331ccd918472dce629a1fa84816245fce41cb4d5d56d55692c49e46697ec4c2450a64c38d08f266068d8912e28ba7dd60c613f492e62e790795b9063e90a4794539465091662145323d3e319a461085a491734a128ca0447a44b9a32979193c97e66a6434922aba389110648bbc819de7dacc419221f6320ce6920a044260677b97069d28e4fc7910f41cc6a6a2e55d1e4252d1b3ec7de9c839f7950b5332ad172665e156eb40d7e0eb4ccf242b4c7324e3b9de7293e910eeaf74a2424a9125ce574a5e20e49144a12e64241d7e2859a4dc63cbc86b34bf484c241c7d19477a06599ca990cb494e50946490ae53a1cae94bc8b957212fd1224e919078bbad1b236d71259391d4b5258cc0e6779))))) (k 7 16 0x26a9f2452b26e27c978ba5e8391741ca123c83a7d2f63c0d1b25683c3c4596f4fe561f9322fd6f4fe7697a460d625a56c727c8b838959169da8cbf4be1e21e8b8b936d713e23cbf83a36d31074f8fe4781ae5f0723d8e59bac11ee52449f5f9164b96e8389aa5e8792b26e6e2452b43e4ebf17f1711f0717e8794b43e76b88bf5253741e2e9f25e0613e47c1c1c53e47a47274bc83a57170b34faddd69d)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x10001004002000000000000400000000000, 0x1d641b480410410000000000000000000) :=
(br 98
(br 92 (k 7 14 0x46b5c9d8c6b1a722ca5628c8d24ca16bc0c3ba06478bb2d4931fdaf17090bee0e859c66b8fe07d819c70725e8f3a57635d469f1173ece34fc3c44909469265a83daec8f21d424288510735e568590f91a2621d839390c5099d0951842a8c8919cbb23c93256a169bbc43c87b8d2e4f9deb3) (br 80 (k 8 13 0x97954cd09f248491b4712a8555953d126b24d752146491c45a0e59b390af35ca34287a36843d5e51a145d9466d1167227c81d2441e9a43517baadab2d659a1de6d2045a59087a1e6a3364a2d4cda68bb2bcb513e86b367219b3543525c48408b34d4553d436b22bc8b334b532e926915e519960eeaf11ebb2a817636a8c85625de87a2f6d2084f51e3daec87abcd2890a4aac874edde2922c98c2d2ae068b892ab29cbbd0345f3309) (br 68 (k 8 16 0x22e2e8493d4bd214260e8788b4794d21dd29f074a7e0e879ae47a5c819f64785d917133edae0aa97184219b48542474a2c47b4e0e21406c7f69a2c45d43348fab6a12bb77aac458e274885698e318d1721d2e22c7f55afc1174792e45728358fe41aa6554e41e90a434ab6d0b6878fe2a90a690e512596748fb524e5429f442a7272a93094f82c92f8b90e9f0ef41d3eab20633a3c1f56d1450924a34ee0ab20ddf210715593e7f16d0f21f0732ce345abc8792126a72afa86aca42a82a6da70e40cd3a983d216324d50d14d779a7391359cee465ea49a9074ee2aaae24868b28a88a9844a1568b1e8da2db684d515395561f88b168a25242511535a69242be422be9272a141a6a898dde19d16613e892a7a3088a36c0c5590e496e2ef0ef43e4a8ab9612a3) (k 7 15 0x4eee210a82a6cd5493943bd0b3ee92334d322d332c8ef72a146d069916ef559264da0e3945957a3417881a166b9de850fe4fb4c7485923d0a9717e83b35563ec34a330f13ebf3bd6613f491657627c27dae87a16839971913e695aa04a3135395d2ac89f348729f4cd56455ba43bd0345cda72c244599a694690271))))
(br 113
(br 92 (k 7 15 0x117484778aaa1c1b6aa9b24c976392725c4846d43c3d1759a14350557795a4527c26c936392e5597e779173bd67652ca3bcad27cb222842cf69265090a6cad639194fa0e2256544e2e5fc943d87119d8e31e0e4bd214f47b5d8250e4894f58335) (br 102 (k 6 13 0x42b1d1752450c344357152551102611350a1add45504797e4faccab489654b55a60b945252d5444d3c8fa3490a4081caf34946523250c120461a4a3335) (br 80 (k 8 19 0x2be4240a1a89242869844090e86d45a14f49c9123ca7a0e44d4f459225224e63a1e4fa5453daca12851394f55990902122bca2449564811647942ed444872d092fa8a7a5e53d5649cc74914250a5453d2144ba5292224a4d46aa9ee54350896344d4f4c6a888e21351135a1635de85914225229c939ac90d2063a3ca13651494f59548a3a4852d4f48122e43a7b49664d229690d249225e99a77212768b923490fb993c877a7a9117177a2e792da4ceb29ed26f2055a76c8f458d65692b8aab212432f4484b6654b4f613150aa0a87a5b44a4bd39d08554bc79a8acacc86a9ea2a52d3d4be9335) (k 8 18 0x10f0f08d1f47987a5d2745cef08d1f48b11ab349abc5361e8b885778fa40a6c4daec26dde579334f52eab2a231c51369824e5591b6421364785526c8f458da5993e792123ca045058d55642a4a125fa5e898a879b288a3048d1c4ca112a4954134f240d6539226a4aaa8ac25ca112ca9551d164579137298f090d684d264aad22ab2a7a57996268bc954e5136c2388d28722694b4862a9ed24b215e658af32cb3151418a8f2329348aaaa2acf4525554b5ca2a8e6b20bf8b98f1513b2adde63c94308f2be872d0a4a14177d654b8ab96121545f91e57a16e511eb38b2ef44a7291))))
(br 138
(br 90 (k 7 13 0x4ed43214bc859df3d1de5dd645c5170fb3f97649d2477de5020d2bb5088b31c692052309069858da9a8c249126322b0cd525525593e8bb50892288c242d2724a7f2c206945e2565a487f586d3351363fa17710bb779967da0e85c8522e9) (br 96 (k 7 13 0x1f4e50b21885523a3e96599409ca24d64bca6b8911a509a4838f29da4e9983f976ef24ccba58691e67a2848d1e5474914b4be6a728ef32c77cf4106daa9a8e921ca7d60477db6f2890c783a368588111421e574925f7177a2f09) (br 80 (k 8 17 0xb32acd328c45c524aa83638554586f1ec8348848c8459204794387490ac746cd30ef4d54921642c1aeaa5a7a8b5592e1a69f24e9a9351d6e95e76acdb1c8b0fa6d47d1e50e23e2eef57821d223ea3aef0fa8131ca98fb790ab21dde57a5e08aef23d030951a2435dde87a0e0f22abbcee4b87dba50963887bbd5e0f4911553e11c5713e75a1307216919d67db1caf20e7da468db5d5618f072bc63a4291a36d734e761d74b2869aa132f26a3d91e56c862ebb20e2a8d326cad1550e3bc8f1ecb312245ab62e93) (k 8 20 0xc6328bf72bbccb3accaa2f0f494fe22d1b2bd76094e54985fd26d29111d1885a1e83bd0b35cfe35d7649a2d3b48ba423c933943d0b5d2291de728e41ca8b1564388b3ae2e813f88149877a2e72a057709022cfe49ba53b43d221c98463a5621dde8b86ba2c87a4a8710735d16ab4ecb6c5e4231cd745c5b6f2c4ad321b88a1baccb336ef27a5fb5e9222c77c2517104495de1fcab1b5169102a908f4b24083a52284bbccb242a4b5dca8904a728af2fc659ca871de5f9af710aa1690f488d33ae1292c5cfe1b477a66bb39472218e5045c25258b9fc9a27cd30fe874ecae3089f3bd170d723ddf492f2c4a932112269b0284b951279))))
(br 133 (br 114 (k 5 11 0x9f23c84ab28ca56c71194247f3a52238946408b2aa3594255a25a7d56582ef) (br 90 (k 8 22 0x1494d45ca12244c11c4a3204ad0942ad225193e2f0ce7590dde4b855bbcfb3ad8e1c434a057e3a60f3d049508e22ea21c250351069556921887136a42525211c47dba9491146db286d485198e8277199eb42915447d9a8e41f491a48629087d2866a4d03f9d6ef28c8f25d270fec72fd074385a4f44d11c2d9d8ef49d075595c20632244a1349d26103b8cf2f44d1d485de2b58e4cd2183aec4085c922ef25c48b1cbf41d0e31cbf41c2d9d8a103a9aa4291184c11f8810e4c12e4a293) (k 8 15 0xe95d94d08431a3d513a5725503ea8d12a48d374851a24439126d155724525ac1a969794b1433d2a9654f46ac13340522256596cd572669945c92222426a89518e2b932831aa223c6b9eae4aa66dd4498b34f8a3304eb1124ed264db1c9749cbf41c90c3d722ca913059a43c41d568950a14205494357631cef3a5725f88e92e2597e87906b942821aa48fd76a118c872fc5093e852286a3a5491d236831957890e5494f4e92aae4359a859869b1d0f2fd728508f3a57626b3d225725548d5440a9208963a0e779b474ab321072a8d26aaad))) (br 93 (br 114 (k 5 11 0x2a2ef35c2351b26dae57aa2425de60606ad2d4cd) (k 8 21 0x4cdd24bce9b2a853d0e29e9398e8fa11a6d285724503ecbd4b22a7ac1165544c122b348691243742524812b4c21426d3bcc11de87ae474a374920f0d206a21fcef0b9a88c7a19a6779b4509de48a067a11bd0a66e952c4b65eb90ab978a11f4897490f5112f46d733d08997a6620677cbd0da8a7ac12a240b366a2053d142a8a7b352444bd3d9aae4cdba9544da2e13550cd39e872a8ae4411a45cc7509509510944d3e93d408551f51d4242513e55936a19a6b94490913635d564d5514fae51a0d41c8ef4244aa110d1c5421c955222864251d778941b51734cef44a121893d52e92555684d15a12d94508fa389025695f5166c949eab624424a048ba184d27ebaa3a615944852240cf5de4cc8d94240d947793e8d91634942a49033d9a849184710ee459f484a06a2b5)) (k 6 12 0x40ccb26ad734ceb19a19b25128ad334aa429ca5a9445ee4a72a6a65a36879356b9d669cec328892a90a1ae81ab5ca3ad6b17))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x10001004002000000400000000000000000, 0x1d641b480410410000000400000000000) :=
(br 138
(br 92 (k 8 17 0x8b2ccc715a599fc8f25d0735c6395d52445778c3b934f14d2f15a4296e7f908c135d668d8489a62453a2455a4dbbcc712e4dacf068704dbbc9f31d0e511414fd274ce922569ba6aa0bbcc734ceba583bd6f53d3fadb0e34d8c4fe35471c6639f675c3e4252d6157436abb412faacaba87c8453da9246c2b2abb359784ba9d59485251ac47a4cc574c5c5d692ae8c79e8c7a58c5748aea16c74fd179788ba1f8714d5b4be433b1de4b93e2149111e6d4d50e15a4790eef41e423bc9f2ccd63bd0735dd2ab) (br 96 (k 7 13 0x2f32942494a124251d978a4942694252fac9ac2ae921ad3b0d68184855195133d2da8e8ae8972bc55228fb49252a1a7693a663ede6b2978814ed359e9e41e6b225759728ef3965e2da8ed2d994a66a9ea1c18cab11245779024f8116128ea2493638449f5814766a0d644bbcd746dcaa3) (br 98 (k 7 15 0x28caf274852cd646c4a0b0b3d2846595b35d474910a3d99651de4acda4b2911de8b8a34bd3d125230908a9286d84ca4a48d6659426904a56e41064209f6429e8694265e2122ca74e534cd61049f064249f4a4c24425de659aee551a24ac8594a4ac9048990a7a2f29ed649197a042bc579a48114657a45de83a3665859956ef2bd072ddf6e9) (br 78 (k 7 14 0x4246b0ce6910a41964a30cb28c8f2c8322ce1232c8f34a84318822c81b467479a4414f827edaef19477c2546154154090972a241ca3fae34966472de490ca6da0c88f32c9b2cce513659906b227cb339612349e41e596518f691) (br 75 (k 0 0 0x0) (br 80 (k 7 15 0x5e653592527d2451d257094945d882b69262b7174ecaba488f1042be2eb732cd229d5924cbb0e4ae9a47d948af44c8490cf419c6d6385518d76196591a522458479de59429ac0854fa3a6bb1c55a44af5386b8e656956c70ee2293eaf4489149ba406134a12af0b234a12917194e0fa30abc491cd128710eb89561cd8e48855bbd2136909564911f46d1290a276492ac8540916a3) (k 8 18 0x10f5952d3d484c2acb41a4b5292843a7a978663594759bcad2910aca1ca34bc4ecb33d48c7348c2448a126110a0cca44a581475094290b031bbd0b35cfe49a2d3b48ba4484ee4f96624359149646b35d22f792bb6d0bbb68b44854943a768ba44276b8cf6f2b0acb1d2928ea7b091a92538d0942866e421ccc6a4bbc9f2a877a3671a1f492b321495ca790f2309ca0a832282aeb4b214f41ad4390a7a395d36d2a87918e61031aea92550e92a854811d2e584971283212063a89)))))))
(br 98
(br 134 (k 7 14 0x2dd171714894922e4ece5755c84662fb14e5692aeb29dcbc224911a672535755caca2e64a2e489094779b682a894154569acc4c389723f8d741d474650b236e348a1c535221756154d48966b2166924ed4924881c1ca387121616ef2dd7216e41064b8ae513210d7388af3bd220491052259286b21369112359a4a3249d190ef2bc5a72db512a3) (br 154 (br 102 (k 5 10 0x41c2dd0248d24a18fa3896e2de9259206839967dba438cd3409432920e7dce4819c719) (br 114 (k 6 11 0xe911743cd749d123a4e22ed027d087105123490274db44a589449028c8d3810a34bc87a4895bbd2742d1b748af8ca2e91) (br 78 (k 5 9 0x5b52713e8710f3d2529c82c89a455057248c845ca4f2f0891c6da2925946522a3) (k 8 18 0x2e27d9269da2e911d29ca325c87222e55ba44f4bca3249f428cfa1d251cec8745d4d48972c086410e93a2fa953522246dac0ec5412423581f53e896a48b605463112b1234946448ba489d488b2ccd22b739242491a47789220902893a465b698446cd344a521c841249d234851ba52208289204692470225c8b34c979d290c948b8c655d05726d1d235831a254643d3b45d224388920474a329104910481449d36d1a4c21f48bdb5812328da2e91d896d1a4912da21c9734d7245292748d248984dbbd1120da89308a313c92409d214689102e9092749c4fa0d32ed12249026dc085196445d71baba49089339465222ea8da448b34c43aed720d14e4b95e0fa38b028946546484108d25cba450a8c9245c5ca72ef4884498c69244c2172c08d2bb30297142912da3094274922a3368912bd6625)))) (br 158 (k 7 13 0x839c6538fb38e1e5b9ae43cd734ce3a98e3a4a7c28cd7b88b1aeb719784ea92911fd5e2e61e334c2d650f35e9a35d2f43caf9d82c89d369030755c0c24469a06b93352983929224b987c84485234bd3a35c9d5596e34ce9538c18629d0f66b8fe47aaca75d8714855957889a5694db455a53095654615e4e9210e5477125e3692fa4a42874ed22ef038bece32e503878af10e53a45deb3) (br 146 (k 7 19 0xe94648ba1e3bd6e892762047197ace464b4a672989871439655246d749a4a102b7755358d9094f51964391a692bcb0228e32595d2911491463139469448e5484e239502524e9489f4a4a5215e95c0cb73edd243d07489494a54238b341b487b9487d24b7448879c7491164f9663690f65488b32dd2954440ecab0e6421e71da652b0b94e227694bbd0350c2440e9645e5e40cb38985bb8cd340e422ddd2b9) (k 8 19 0x44ce933652a8a82812829c9c438d61545493a6124a7023a4d2890875c69245e8291117ccae277a420e27d1170a6c47dce93f4cf22bc9ca564cd121878878b9ae35d170ca4466a0692124850ee7288271014363211149272d64486da7d1f6cd1032c8fb90a46722142d5b4cd1f4a1948488faa08c2cd07dac971396d294c4c39522388fa30a1cd2164a30b26bdc444eb2818c8cd114859dee51a453a049598457a2e83a45d25c4615cb293a4242ef27c814e92120451d26ea1df393a5cb6d302439d2692e252481b69f51209734c6bba922429756c5411153b212e2228912149d676431313a13a6b9223b9650a873a5734d)))))
(br 114
(br 102 (k 6 12 0x11b23295a530f2572744c4a48f879564f847acc9f6387157818c874a61eada4e8b9e54ee334c45d6553a1ea895f03) (k 8 17 0x594f32915d49652893a4594f24e5693a4836d14d3a521448899d290a26da2264ad4954a8a82a4af24fd79948792c28728ce92c3135269a22459184e9204a69c6949e71a53549be8a8b434db685dbbd0338e4b090bcaeca6c2ce35b5653c9d35911e8696615e51996891c449e527908da8f6942d299090e3c877997294dd27899a70229c9b2cc51996892323ca047110b4ce42438f2899a428ccb164b33c8e22db6850d2b9497685bbce3848a726c8322e9ca528984ad4e5991e4542579a698f5d6ba79aca745196532d4e31d4d85826b6a92a12d0af2309647971843c87658e30b19643d1753ccd3a9108ba4dae25e51a368b92e4db5c9f2bcb752d7649da912f448c2bcaca22d3f94aedde146978bbaca26ef25e95b2e1615656a1c12439438d3590772668dadd364b976569e45795b134bdc6c1))
(br 154
(br 50 (k 6 10 0x16e5785ba1eda40e7a979468927234a441c50e2dc7f34c8b244d674ae438d29439299e9179787d27546c1) (br 26 (k 7 14 0x15638e2e438253cae4538fee9176c1176389824894e10ea71350b19abb50866a9c7f74cf445a4e106a7748bb5086b2ec7f4e5832902cc8b66a5e71204c18ca7206455284cd3065221d2f3347216616482d8db44f89f4e566cd14e913c8ef41c4124bc96a47dce431a2e6b1219d87e3184d8b9e45da16872867593349ce38bcbd729d) (br 34 (k 8 16 0x1d3294f45d954251d26d0da4108b2ecaa7d0da74a731d09f4754e4987213ea723cb3104949f4f20e394a8492252792c8b3284c24a517408e2cd0a11b55da585091f6d2728cc747d51a5e4a5394659ac114e499762ec27caadeaba9329e4fa9a43a9e7a2ed171c89a16e4bd829f16ea7448793a48713997a9674c5ecab90824091740cc4a729490512204c18c893a9ca1a24b323cf24a5171c83924289204c12a9170daaba1c77cf4d0b22cc867d4a732110e8bcbd7223294a56ef24294a1b1749f02166479e4c111640a859a9d) (k 8 17 0x4fa24391e491266718874ecab9e8ab24ea222e43a7cb34eae42e2b94653ac117224ad2749123ea8474a324eaa2cd182508fa66ca432d0e1649f645754f521b68824f4c4c8702408187528eb1c8b27a8e91d71abc23cb7b6a7497aed420f69d2ed223c8591f44f4612c8fa791a427551a489294a7265a84e9668414a53d1e444aa29ec749ee04cd1de279027d608632ad170d655871a762f2f1414e8722687b1348244a732105a31a2e7914e85ba57255))))
(br 146 (br 148 (k 7 13 0x5c4c1524574813c8792a95b6a4896082a98212aeca722542071ae871ccae2d4916ef2cd3b090ad9e4aa5e51922e892a3a956d822baccae2d4916ef297174ee04509f429e0e899c641d1338d8e59859a56eb41ce38ba1ecd) (br 113 (k 7 11 0xf6911c4891e477a4e4862f8110e49e270913e1ad433ed8e59844c85138bae455a7a3c9174351d898b997b044f9713ca2e164a49574b438b99788990a26ad13e9084ed25a15047231c8b27d17b29199eaa2cd) (br 93 (k 7 17 0x15d1a43bc8131d7522ebb092e5192125ca336121f492934116e27da621f0335e32a185508fc1a9e9d212c177cf477a1a8b8c72330315aef9ed9483a5e8ca86959f669a0645daf5b13b8c96ea19a73301c48b22a1c6694643dc54d20eab818872ad3e2baa59465099b4d21cab63a1b51) (k 8 18 0x2130f4aca4a125cdbc5ca334756c508b9334adb28b9425194e884a1a59a74ad268d31d683c65432323491d5d4f274bbe7a3ad1740eb62e4e91476693a569e481a8a9c8796e5c8cd2b4b9134939d669a7440ca331ceb8c9a6a19de5349f84cf48bd6c5c9833c90351539ac7796e2125c8f248a741652148890b1b3d18c8745cf240ab481b3475a1e40d454e7f1468e9725083bd2b9ee05510712057149dde81c24b94ea245ca26848cd1725153884a747e9d8cd35e2e9320e878c723a93c0cd335c8396e93bad0f538eb0a3072070f286698fc87e0c69ced2733)))) (br 178 (br 34 (k 6 17 0x1b44094ecd2749ca1e869aec12baad041669023895a31ce950a125c83b8826b9e471284ad30519604509830919a491c64eae69a0a2a71fc43a9ab893e77b8c5ca4e3a3061a85) (br 26 (k 6 11 0x593a54e9138c8e9e45350a47465536165754d71ae44a4ab3590e3cb0426a84d8a8284b02ac972868aeae49121a7132a74bb) (k 8 20 0x60904913343bd1946d4e3f93a71aac4e9c66318e43d66778ef84ca44e8a23689d4249a87038cb3495a5394a59a8c9795c569c08274b228862811343c9c49e89aa1306121352214471244c13489221231075495cd346393e81a4e7793f27d033bc6d20677dc45587481538c727cef7185149c74ac90b4cd5124d727193a60c344e9c61726095a66cf551b882ca748925e8dae2a738c3bce397a3693e0d0e14659b0453966cd2b65211253ccce315b298b8e329c22cb3489129d27aa490e74ae466902c12b69a3341888936ae63a605590b234a44d74761a6510d224914e90f4e49f35d82535175c95d5693d156391842b556172594350ea745d2921ae32750a151723347921ce913e779673da48a4a266c5819ea158dc2a3a3a48922eb890eb92b6ba2e45c8c24898266a3a65284da0d2c15648ca451d2e4bb2861a25))) (k 8 17 0x3345b9de2aefe6b1845097215a5c9ae77cf5561dea0cf4615450b438cd28a2ea7322a8922668c2348c74ac5ca93212acef9eb8c5697238c618ba4c284711e4c1ac8d3292a218431cf21e55a5c942a7172e3172939e871284c11a6536d19a5c887144812848cb02604f2464eb34847bbcb35ca767a5c49e902a7a88334692e53b3d45d26205494841e6923bd0f5ca3284cf5c61e569605591548789648906b90b240b3440b06177503fb1cef9e850e149a4f54dd29856954f30843872309e45589f42d0ea118e7793e22902ad156b953843d4b9eb1c9f4acef4856923284d849ed65c61734d4ed26a8c745453324d7238d421a53b0d)))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,false),(135,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,false),(70,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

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
private theorem closedC1 : ClosedState 0 238 (0x10005006000000000000000000000000000, 0xc0018480000000000000000000000000) :=
(br 139
(br 153 (k 7 16 0x1134ac5f38c9b2be9fa5e8fa9c619dc5d9fc30d764895a4d9194d54e8f157285625996a258b2338ad2f4ea2b58e619192335f5bc38cfc389fd7610b5f5be56970c62a88b2764e8c87f1c431e869ba6ca1c9d35465ca233135dd3b5dafc598932eca72443354e5d9e42ed1a61a255a4c8b32ecc34ed422ecc32656a08f2cce62da4e8d8fecd30c8c93750d1ebb2d562d7) (br 113 (k 7 16 0x25d3a2fdcabac84276e55d576252a0a76bb8ad5c0ef9ba6abb90dbc5dc240b7a791e539412ad3777c857684d8c25c8f58d6f90a128b15a9a89b91aa129cad5d877a3cbf29d622ed660924a4da2c6423faed6e2fcb75c88f29d352fc7f4bd86162bb2e4992457a66c6c27445ab44eeaa912128cb957e9599b2716e4da869a845ab4b925ea129e4e11294a9245ab4b98aa12c7) (br 143 (k 7 16 0x3ae427da4684a9695d05294bc5b9df3b4dc2b321bdb2618e9095f7bae929848a0abcaaae25b8febf3342c57e5b831966af77aec3ca9e7289357b1e962e295aaa72d2d1542492a8246b1eaf430e52f682cd9732cd1356ecad2835972aea2aacaab652aa92dde861af4146cfc566ca95aea9fabb191435bd76639d62834f2e35d5567e13fa1ad675aece54aeaf35) (br 138 (k 8 17 0x29caf14ee5136ad2460fe3897523a1af6938af1fc917794ebd0ef2bcad6194eb5099234b129d5a7297ab717ab90afa192612e5b484b55688da4f5541893a429ba5f554893f4ec9dc9c9fa5e9da6f1bbfae24a5690f359425cabf23609b255123f94eb5234ad5b986d717e57d3f23d7b5b51a0b55f8ad6bd0d6d3888f1c46bded6d3f91b52c274b5a1c942b6932b08b1d69294a4b3724a9bd05de29c53a7446ab4bd129779aeb15baec2865d9c5272dd6a15e53d54bb5c943186bb29d5ac7) (br 148 (k 8 20 0xbb3345d94e5b96666a84b507156891d0d4b535375096a4a937539122ccb54e824c9daad0caad25250cd5093a44cd44969737c48a5a4f3513a4a8bb5099a750e249af499e88b52869aa6ea126a9ba9c5a98e890bdbbcb75d96a9ddf8276ab434954d564509324493b3509d44d24b1cdf5a7b16a5985a99ad75b97e0d2bf4e89fad4af1ae56942c72751250d4926e2cddf4b2875716b092df3f5dd9446d215a93744c7729c9fa428db5cad4ad9a1fcb5256599df4b1de5ba6ea5a6b211ae59cfd7615a9fd0cbb55d2115b4b2871b68c7324c569af732cd135f8deb4a7296b5511f8d615352576d264ad5eac45693750d762fdca9594d159a1d946bcd67e50c536329aaf6a1cfec64acad2ece52869acfeae2922d114bd2c6a5df53f1626697b359093507fbdd0e3650d3f84b0c334c77295a6b94f4dc63d0eaa52e4b2f) (k 6 13 0x55bbd4f26e9adbc48e86a78b79ba6b7b3acc9937494a748c835056e26eef20e864dd7f4b1499aa7692a4695d5c4856e8ca769b9191e4b99acfd09))))))
(br 147
(br 133 (k 7 13 0x3345895a51872ac4b52b59a4d5720eba7a46a339440942b55e8b969a9ca78e36599a69a5c4b96a50509698cda74b56588f9669adfce558d9ab716a5e8bd2b4a72d5331d850ccd092569ba3eb5b7846a5ead2dc5a9969f2969b2aa8fa9ca275b1c599672926b2cd5a8f8b12d494a128127e97a82bd28284d2535aa8b55a63abf) (br 113 (k 7 16 0xa19bc8751d3c545474126cab07d2669e44e82af2dc2eaa3a7916919caa74cc29d09489164e92e1ca9ca7491162a9abe3e2728ea5f4f29d098d884d547d89afc56a365897a4b96e1f447538b791b2c2652b39451ab55e2bc7f4b902cd12a4d9424b97e22d33425258f94ec7) (k 8 18 0x464491e4bd2e456a3a6b82aece6bab4bd2647b53ccc58a2427d2b99a742fcbd538bf3f8cd438d34f8b5225ae2b4b52e47f1a6a763c7ca496154549bf9225056b29eaa8ea5631cb56bc542a6bf34cc7aa89fad47f22c58a429fa6a8fb34bf31dae226732915fa78895a85bb5cb32f4cb2bcbf0bd2c469a4a729fa6aa71ae9c9fca48bf2bcd3aaa6a9d16a4595e659a68994895d44a5aaa9dca4afa9f390bfb596f358f84ad3f4dd2f5af4eafa765ed55614746b94f492869795e6ba7e53856ad579a4ca62b1b16e4dc2f6aa56d04c3a82bbad65ece63e2a690d556312ea898ee50b54496d4ece458d342756ac3a9f372732f9497b4853947c8923ec799c4c454a7275729494109aa96a3244af2acfe3ac7c4e63e91a9c5aa124cc549cca57a0952455a4cac4167558a9fc9d29d390992f6aa9c95b295f9aeef)))
(br 107
(br 119 (k 6 12 0x8b3acaf4a427e895ac54758992d48d5191b57ac4506564ad4d4d5424ae7e4ae765066e494a8a7f4f588b14dcb75a8a891aa116eb529e5aac636bb17316d37518a12d57691916c3) (br 125 (k 6 12 0x16a4592e61853cdd3b63a7f291fc5a8ff3307f5783f947332923cd459a5a8a3618af1fd6eb126658956579869318e3c87f30d6a589431fd512d5964dd3b2b56f15) (k 8 20 0x978fe49b341ee9e9faec5a996c18d6286631544cadc9be0c6b2356212f5aadd6d4d4146b530c995ba6a46ac67a2322d4c646ac666143625195aca5514cca13f8ab146b6aa29acf45ba6a3fca48c8fe9a917335385251953652b293b99890d0c519ed3cbf1294f69eaf0e246a329adfc9ea677716a9989dca53d28733a7dbc568475bcfca8a67375d8b5a67374bc29cbb2c56e388feb58ac6c53e7a9794f4dedac4af64a515a19494a6325653908ca9d6b292ec5d96b3325f1575ab72303da84998f253a4aad5d87b28d62578ad26566232bb5a8a1ab58e5f85195ea12c44696e3d88d56962bb1628c8bdb2b731bca98a3af66c53aad375bad4468b75392958b345693258afe371f)))
(br 119
(br 95 (k 7 14 0x14e33a86d325c3fa5258bac1ac47274b19e92155d354bdc627509264bd4e490ab6524762a5dc6c4be5246d2646dc65dcec2d54f34d438dcdc485252c67a4984eab49f4e47f24e5255c975d91b22caf2ec471f5c71312f5a91d3f89116a832b51d8d861cbd354a5d6244ada59770b) (br 105 (k 7 13 0x14641a744c926ad29d151862468f23b1b59c97d552b5387755c2b4914c92149956a74de3e5556326f2b4762ab912947d3f46d4eb30ee358ceb3a6e4dd6712eb39fe2a4265222b093aaf4505774dca78f892d5d8713a9719e2615a974dca719e56bb) (br 97 (k 7 17 0x5ba74b12f57655d3f5693f290bb9493f35474252a35895e429325a9574dd354e93729c53efa71aa35708e71e9c28eaea7ade57daeaa2ec7b358abaec9bd8d4b1cd3f26e23abceb50a872b26e9f90f3b15e2876f5ee2a2be7216aad4ac83a594353d67758eb162af1fca79fc8c13f5727eb75d95f13053af4991d72951a7f2f) (br 92 (k 5 9 0x6551a9d412723695a9914328657090af4ca129116aab8ce28d4e236a0a168b53cb59baec85) (k 8 18 0x4ad3748d39424a8a12338f22ad5c24d467307d26d4ea09394ca134b14eb4cfc1629953d09519560faa353c6c19d090e28e8b3474a7438e71b51a7e7f14256932588e2398a73c895a728ea8cfeeb141425464552e4253655a44234b14ca9e4e682474569e4995389184abc3d9464787b16f518f72b4fd3b21245c6c9aa569fc2d2e1ec8f0f68991e8da7e972369fe1f2e2f6a5adf7711f3f2b889a37874fcce5245793e2cc7d4b87d3bd3c85d049fa768fc96ae09d46cfa4588baad3c5ed04448f294a33259b8509ec6728cad0af3caf54ebb1622ace216248c65494257a2c5325690ab504da9d464b95e2829e9c721425254652913a276695a97a29d424a5631f13ba0a4b3712e469462c5162f56a8494f1b26a29e529bc2d76b7)))))
(br 143 (br 99 (k 8 18 0x4995e559d48129c1d4817da4ab70eaa30a73aa145590a57974299421865e558812ae8622c61204a15b892a667da25a63ed5d506165390b8cab43590a2a90231290a82894e4794655a8d1465794e4790a42c8d2051956a4444d12ac8f229e5242d298c8bb2aca728c852dd42950269e529465164e5694a4c20e339206823ae124a5097d94ebd13e5195623c6728d4e2355e5b8b74655acd2be11a8cab48f2dc9327ca128d0b458aea7cb7332ae97a5ba84a3848a111e5794650923710f47f1a5f607e5ebad0b53ae48ca861564f902449c4ad15a4f956b7898af9fcb729df62b2b797f533ac6324d4313743a525ec4e16b5) (br 95 (k 7 15 0x874dd76499c42ed0e3b9fc4e97633a6ed313a5a962b707f24ca72dcf6594ae1094e53a5cd94d234cb74653597897a74bdc495729cb7a98539fce52b4b7465631b0875455f3889910e9d3f8b12e4999a8b18c96ee31762749ca3a7f2c6ce2649d59d0e2c4d3ab91934d4eeb0d32d49aa46aa10653a26eb34d3e3ac915693729d764fceb34c9ed2e3b0b) (br 79 (k 7 12 0x1398c9399a95aeb11a9bc4cb70439fd2b2b67e75c2cab90e9ba325b87121c8f4dc8d2de265388d1fc87464a7759374fe16bb0ad334898ee7dade9d5b94e558cd3ad5e2744eadc6729d662848d244a733576d3) (br 91 (k 7 14 0x14253ad41ce36a312a56abc4e8892b51a4a8858c2952aca75a8b55e88aa5418d129d29cd25d55b0f7090634ecd2b529d255093b565194a562bb2e43a9324097a9c8af4ed5a4ecbd8e8a119c83474ad2ec16521576725688b5da76268c8266833f424cfd2e164e4ad01b8de7f9c9ca5dc2484b3e2fa9e36d314e5888f04f706949feae60da74ee7f1346ca79c9514a490a6b1b72976cd) (k 8 16 0x24c8933d9c55d5d371674dd577187d932a0cdd26bd11a8c92ab117a49accb511a558b32b52b3952658b341f47bab9259baec3acaf4c90a859ca56842e9e258bea33ac468c68cabc85ad57a0eb0b18d191468d142bd2ad7611a428aeddd9f2aa24c839fbad32b9204ab08d48572af2ca9ca46b32eda6a70991dd722ae7112a991ed7a395774ad9a5d8e50ce3a9ca41932bd036a65725590259b4c468ee48956bb539fc0fe8ca8d7a19c75394ad1194a91a4c8f248875235195694ebd5785693266abd665a856abc4c9f653af572234ad1ec3ad5aa75da1c227672135721d375e8fb4945690e991148b5c858d746b46cad66892d5c46a6a8ca1c8b4dd76176bd34ccd1a65e9f6ab19a5da454e8f))))) (br 151 (k 8 15 0x15c589ac89d6c932ae44e6f291469093530eaee31d7150eb46e5258a2a2b4e5859c6b7129454e3b38d3ab832d1b4e9c73947471b956e7f13a4a50b455a6668912c4931d7292ceab96ee34555e8f1628a8899d67d97b2913f425322b6525ec2cb123675c556e9712658a4671a2a758b11a70b28c61bace31a6fb5ba7c6a4572568edd4911211fca3d48e5ba8aeb78d89a9a6af4cdf634ccd2367f2d4bd28e16a71352c67a34d194f652555378aa6650c8dac434d3b292af332ee9ba4e261354e957579231b718b14cd29455d62d49f12e488975c6ba8aab45a96775d5616bf05099a811a45a92a29d5a66944569ca630cd2854e849d44ae128caf458eca58eaa4ad575567b29858569425c97ac31bc5ed05c6a79562b450e66932e25ea32425334f652a0c2c5458685a828ca4a99b8e26c7) (br 99 (k 8 16 0x242ad4cd3f1a4ab254b52569984309727c91254b5449ad339bc547f0959b8952ac7f99a9ca1871234ad9f94f596325456e2b533254b52ee5217e61c699fccc9fcf52949c4c2dd42aa85b98646abc48d7d4f11a4892a50a7df61f6b3d455f4d519556565fb8c16e8cc4d7653a52eb0bd46586539f6a0a6a5bcd39583791dc7a3c9f2fe662a299a82a4ab4bd2e62a2667d94e8fa58752f54d58c9ea6e4f54d5c6b2b4c74536a28ea67194d45251950d63569ca5dca42f47e1c4fb554a6a18ce282aeaab87568a765cae7e2c62ee8669cac9faf68ca6737af8b8a663492abda3c99a7d5f2669b94e7d8973ec9b29cad95a6a14253cad4394cfeaf0b) (k 8 16 0x4a4e32c5514555e23eae252af23e9613f15274ada9da6fb4fcab9a6a58972ed5350c53b4e7f0b1c6466a2465519f8bb1733d38e43131950da90a3d192bd3f618a74fc8fc381da858b5569f1b1a65d97b4847d9989bccc5a95a58aee7e50da763c8aa1cb716e8ca9c9eaa299cdc8aa5299aa7671335ae6f5f2529994e5d9339bd5e3624a8ea6b3d56d29236bb29cabace53ccc2de26aab1737a781ad435bc6dc64ccbb4a5d623335177294cc504b617bb5d2d15505222ed1b5a94399cdc46d154766e4766a4fc7f9491d99d9c2ce4dcce6f5f2529991b5558b9bd3e16bf))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x5006020000000000000000000000000, 0x100c0018480000000000000000000000000) :=
(br 133
(br 123 (k 8 16 0x1523690a4badc2649b5b8994bad44d63293a2a25a9ac6515b8a444a5625e84552d519224eac4d131cbd3ad545998e5a93a5884796eb12d5064fc8f338bd31ceb470b72348154929464b36685189754ca51b45453c657a638388ba26d32a6ca56ae509e1634f2f97316c9763d4f3f94d264b131cde58dc36cd7318f4316b3197cac389194c4378bf294c8378be99ac85b4b44da5e2fca50253515468912756225e488fc9397d155eab44a44d17a1b89a31d3cfe568b12b4be2a4b12dcde2f4b72c51e29baf70c3311c5b0bd4bdd45be6d7f20d371069bd5e7f1d) (br 99 (k 7 11 0x409f5012547dc75350c68d2eaa6ac2256a7424fb54827b0f2f49c5f5196ebd12f17cbf30846d04deae8811e4892454e1bc9f7dab44a55acd0a6b94ad9488ca44e54ad7a29a3fcfc4f0a724c5d9f9bc93afe3ab5) (br 91 (k 7 13 0x21d134ca1261a5c9d0972b652b508612f3f2d84bc4ef64651330ec644c2d6c6419862b6ae9739cbca7b3e2f90e475862c5654d420c33b9ca454af44f09d2d6c661ae67314f418b561a5e5f1b13f71ae6a1ade394b551cad47637371061234c91a4aa0c91aa62550659b9454a7d1d3f88363c9bcfc5f13c59a7cbf3385f8be6b3ec1a49b5aa12e313e56a8f132cd2e099225525a936830fe2fa5e974dce727) (k 8 16 0x13e622d4fa59d3c21c632d8bd338b34bcfca689223475429327f17a5a9ca25d5b2f206569669f0a721e7e0e3c58bd476273f23b6756c4fe7ab4d0c96a8294d7c465139fd3c44e7f474b8a725c8751c538b1a0c17ec69330d2f2f8d853c651b17a58a6b2f818a6ccc5e9629aa3b1b233039b9294d426506a990f1b1364094e3a93e5895a4293a2b56b0310643a662d5c65393a3a913a393e5052956a5c29a992f4b14d5222c497274ea2649b274752c547419fc2f55294c764ebf))))
(br 137 (k 8 16 0x17b15f3f951469368c9dc2d55761ea28ca874712915edea391971cdc4688d2d53a971294755e55dc60ac579fc4b9cc7de5ce30372d55f63978578cf6364e8e458a38fe2be7fbd8da5acbe3617b80a7a8a84b8ff7b46756cb87358d1b71963a3cbe7eb7025e53393fa8e19dc60f6a38e35693e2f65b55c7f3aca44853e3392295ac427d2b2b4914cd048d5787f13246962af13da0a52a6a7e472724c8e93a2dd624ca820994e926970af25ea2cba32a1d1c54d7b3f8c68c9dc3f84fcb27f4ba86b79789740c8ac74aba67294ee6e07f38ef638ea62c64329162a3d3494d064ebf02de0256cbd7a3a849845926e54ad02b525680aa454a024dab449a02bd0fb5697a75948e34551a1c68108d4651280922ad122bd12680aa63ac7) (br 125 (k 7 18 0xb12f49c93f2f29f3d1777b9ae224a94e64e2a5354e5272c49f2a2af97a871d1625a95a5392757a5e15f5896ad74be67230d731d1e9f93e5bc5793f3751d3f0a32acb121caf4fe87274cd259492726e99a3c9f2be3a2c3274954309f93ade4715035ce514445a1a5e71215254e44bdae9394e14f274bd6e4e5ee991742dd3a7594849c5d94a7691ad4d12469a1234cd1524ee55c46d4c9029da097b09) (br 129 (k 8 16 0x98a7284c6d2d2c5255645ec84ae96271aa235e4a618af956b12023ca72bd908152bd334b17bd0d311255898666b5cc70b131ca92f4e57b93f378ccd49a93590a4e35cc78cd1c9c9895653917b2f90a4b412868ca722ac811756a17e911ee809c57a49ca6ae2348ad5ea9c2b57a55ccc2fd024f91a5ea66559ac5a86954e4a2f6667f15699a2414d99a3697bdcbf5e95701548534ab54a324495e4fc9c29aa91a559a7ab65e64a8cbdca68ead75892768c7429c9f2267a51d6758a665045a9873d152349124cab2465575053d4851da3ac44b5625053b33135465620c6b15489d61c05ae4d55f27a99c9e5f23) (br 145 (k 6 10 0x2bca725e999164764f150a79489ca63296b97a978d74bd27143aba8e93ca497af51d8ac6c4855e99858abd1d2f4535715899a4e8b12743eaa6528eb5e3701) (br 128 (k 8 16 0xb8a8a46c852d14597a332929f4d09ca9abd3344eca65e96c246891a58c5450d518ad04999338ca53351521f562568a6af4b12b6671d13322d418e8d18aa133b119979864bd1a2fc4669a9ecbd62232b1b289729eaf868a668f5547d97bdd3f039aa49197afd7a097ab8c338cfe90add190b12669e53cfa162b2aa74f4594e4bda24be66f74fc5893a2c49927552d7053aa44b9864eade5e8cafe5218954aa2bf046aa4b12b69ebc8a7a5ea954666f70a99ee6f51ca722d3354b5e3b1b097c6d15475194d5ee4f8ad3358f2b) (br 138 (k 8 17 0x2dca8a332f12f5c57e5baf42de5e3450993892ac5af2912f5b95e5fc7435d55b8932a18b534499425715e96f4fc5463292a565f54555579a1cbc22c7559ed668a4b3713fcda8eb59554665f2712f68af292c6e520ad4ad323a8ad5e91a58cbc9791747ac9274fd574942c55d2f6872fa08b713246962aca822ba58aa7432de5e2dd6dc79bc9396e3f0bd2c4b797927c793c0ad5ea5c772de5e5f1374bd626397a5ba3d3f9d85ac895665e9f95eb5112a712f2bd6a4794f875e5418ebdc97a6e9da3a16a4ccbc264752365f591ca568ea5eca441d0444c75eee3) (k 7 15 0x14f4e94e2bca79386b9a4459f943619314f52b97897a757e49ca44be533316ebd4ec2a63aa732f12f54dae9cccc4bd53a1adaa8cae5235cb8a66995553924475a68914a494cad7a27295ca54d2f67613f4bdaeb8aaa50d2f546569cca4bda0bdc0d22bc9e5207b95a7329505eee3))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x5004002000000000000000000000000, 0x20c001a480000000000000000000000000) :=
(br 139
(br 107
(br 151 (k 6 11 0x77a6b4b26aab1825696ac73ec4653526d3b99a2a3ed2b6c915404d963c3c4a4d9136418e65fd6ca75b91a99a6b1b) (k 8 17 0x10143c6caec5be37290a55da2a87a66b089950535608fb5b879838b2a528a9e6220a15d9e5012228e91a5096b15364ba41cb7444d75917649652237298aa02494b0d0cc146cf240450932529e4ba1356ca52a3a2b252dcd74b13a52a8e4550f568a1ca4a52dd35838a52b51dba8ad476c24a452a1f358d8a3cd64a4a5150f222559524794a53352aec23d0f3bd765390aa111299a52b588c842063699a1e819de26d3310259c6c26cb72262a80c3ca3c0c87bbd82264812244450399a2a80b05ca4550f23687a6683a05032c292b9487bbd3a1dca1a6b1b2644e8eeb741db211a439073042f9fabe29e9fc8d4b11afb16aab4791146c49adcfe77111948d250d5f4a4f244b950f1438aa1e99bbd76b1052a6b1b4950f4cd0740d3a26a4ca75162c529103154056a115a1add1b41db2bf))
(br 119
(br 153 (k 7 20 0x8ad6513334a0ac53525a44ccd2fe128ea1e4253160d3490a8a19b091631528289c851d3f9154c5821268b1ed7f4312620c4e982ad51d1e2d8e612958ace8999b87243af14a61d1e1f15d9b0cc90cdc5b5d85ceb29aa9aa0a52b159c5dab72130eb98b713338c117721176cd44d3e334b148d4e1268b5fc1c9da9626c5fd6d4b3f854f0f07475d72f) (br 135 (k 7 14 0x5d54590a3b3b54d4b14390a97233aca5aa6a71239aaf698a6ea98bf1165f8ff7b0bf305162b0ec4b2f65b1ae862878395b8c15f213368650cad3049f9daa650dc6bb0a1c466ea285ed4b919774390a3aab86090a56d25372d2a4d0d4595a62286a3a6eb0c464b15) (br 117 (k 7 11 0x5553590a574726a97b8c16e47aee972928ea0a7692a5297d5c43a5297c242829aa2321335655d962334b14bd2b54e530713728294c860e2972b48d212474188921928b1a96ad99c892e50912ba5a629ba765f15) (k 8 19 0x8f2dd93286888fe445831952b4953b2942488894d5563a183f8d74395c544d51d0f289a1311449114d53a445252b689c854541d62227214b509d092152d13cb92124292a5b4bc691142513c19254752d4c6f222284cec83a4b2bb7909b28b7242abd0c52d8755e86a9a131114589c94a1c1c84a22a5cae5204eaac9da0c3fcde23214b509718b152c11721478ae48447d2cce112ad304933fd0c2dd2590b8e2abb296a2879425194752d59490a8a84aca9aa3a92a634320ea1cad765385897b454b42b4858394388b0f2128a96dbd2328b2b226a1923294b79285d8cf4348c286aea1cad3788d2e524945fab256cbfab9295845d2c7252533748e974305ad2e862c6ae83cae2aaf))))
(br 129
(k 8 18 0x41cc12428ea5b4723692a3ad923aa2907476830117e97983331b25d91d486024bcc19998c4951a4bd073051b4752148e02999b27123a4dd975fd7362cbf2ae02b7a6613b55292334b1adaec61caf556b2a4c0466a43478385899a90ac2a4d1cd98d9072de338e2bfa3a5d8f68dab6d99285396658a97470c6a5a5f0120eadccc7160cd44fa36568fe2b4993051b41ca0d7c5260e609333580890c1d2f1555260e97cd497d7e669b13784a3a51cd94063626680c85094b480a8f3583db4808c727d0f99913336feba860a9d13226adaec3066e8ea8a9ac04d9a6847b664b19)
(br 117
(k 8 20 0x9992194a2a84c1c99a2a90a53112431b0872be36283214bd2b10a2f533294260e3046091e99cbc90c6cfe2526ca672f46cc141ce35f23697866ca4b12ec8db8d338883fa5e4392e4fb8c97a226097765236abd1e1e09ecd2c45daaa8da57295bd6513f27d2faaa57330a52e642668af58d1e0f3522283aceba8454d9578be9f9dc3ba9d4f0eea7a3c454bb7da9ec72cc4f1b28a976964d4e34545c94b414744d5c615b418ac44236224454a8dca6424dd0713a6098e9aa22e30e323d3e8eca487b665e224b32ec59b6429cbb83ca59a234870e34dcce87a3a56a0483a2d62b725227d2f99a7e4bc92a2297a56e387a1319)
(br 131
(k 8 15 0x50c2c67e4394e5b892a464d96e9a9dc90af51e16d9faf72126d352dc874faec4951a9a89faed375704dd5cb5364bd58935366424b5213659b1b2228a93e2ecb13451527d6e17658a2abda1852aca5e9a2bb27d2b9aabc4ed2b5d94e4d543999b2808bdab655d0ca1a6b2b4ee5e22a6ccbeea0814d91a5bca5254b5354459a2ec9b2dc6362a6ca03434d49f9564bcaba1a6b33908a196f2924c11ebb4a52fa1ccc4a6f65bc04d989b1cbf)
(br 113 (br 91 (k 7 16 0x2fc71284b32da862fcb1b1856899360dabf1fcf62c4b37da5c5ca1217c7f0fe72a22bf17e8f4085ca5c731fc9d304d9279014d511424b20fe9fc845a9b32f319212fcda0b633ad4d92427f304ee274ad305671b1626087f21cee318da26a89242a1364b52953ebb0a1364b92d6422ec9b56e2656e5ec7) (br 140 (k 6 11 0x11e95c3c45976998b11d4932052e9785dc3d095398ec127e0f77b26cbb4ae1f25286a9a6e97a561635929365286a98c1a4d752917e97cd66711) (br 154 (k 7 17 0x13ebb1fc8b31ca1a573311e9797f1b14a9185251e53ac49ba7ea3adf211b298a92cd2fc669c63646ccd136b156532484bf0813949934ac622a285ec6d2b97895a86acb06a3a1ccd0c613a9712f334d90e53ac52f31d830f12e43c99c194e43cb8a92adc6cc74459a4452990887a8a9927eceac9454fc9f97bec21eb131c874bc4cd158301) (br 161 (k 7 13 0x24a80ac45ea2292c84cd11166894c6c99305115885dc452567d0f4fe42974bc7d9769094a4b859a5d9a979fc5997a5d90f57c7f0feb355cbb4ba1c8ea222774f4fe4223a5ec86ea2b4a123d0e1431166a4a58c5b4ed5b4ae5e4bd82c7081174a5568e58a89d14a58b95715554755c97889114942951d2f5114cd213f8ab1b4be1e28f114bc974fcbdc3cc6bf) (k 8 19 0x92b1cc14444faec9743c92a228f21e7b12e53c6c1fd5a4287f25d326087f8d8999fc7331e5e05eafcff1b1333f98f2f4974a304994943fa8f1b07f8dcbf1231d1b25cbb24a608c74ce5e8d9fc3a43c732ec8d9629713397a7c8da2635956bf31c564943fa1e63cbc2fcff1b1c8608609fd334d49487a672f17e66c6c8e2b48e962c1214aa0f67f2668f0fb4ae1e9998f2f14aa3c6cc613f89a1f2521e63cbcc117f1b38d7c888f68d88ac9487a6663cbc438ee3f92f1bafa344a48d84a3a12e87a6c8d8d89b55c535fc948c727d6f18e92aaa3c90a374f26ea3a4699c3c2434999ab6a7a56aa9559ba827f2fe236d))))) (br 108 (k 5 7 0x26b0f4aca18f64c8e243d3f4866b2517659935878b12648d2154f1b) (br 138 (k 7 14 0xafc6caf43c5791b50f5a222b750c9b1289dadc825e5492e8b729caf588f34b18288ada2529dac56f9117aa48b4b129922549588f375057a1cb1a1ac23c9432dd822dd3f5053b48e235911d4a56ebaac22aa4dcdd3b5057b4fc5ed0e2216240d044ed6ea1c464b21) (k 8 15 0x14121e8ea375f2cf352dc1669d334b55b8236ff1b5bd4f4fd2e4dd1d57d3f4ec3953f4b8f24ecd61eb116e9aa86cfabea7a7e4961e4f85794ead3045fcfe344e557adc5b9829fad856d0d1b444c126c5152d44ab24c4b2b7bc88da8f5f112a4ab2a399a4b562b726ede4949ba47415145b91eaccd49ac7531b2aec2dd2d4fca5a7f254443fa42a2a5a9fcbc2c696688d1b197b435793f4b8af26c6892d5169ab74945e93e9fc457612e5396757ac41fcaf58e0c3696b4b296792869aa7ea4c84af96a90a5a9f94d5c6f72f8d91315e9fd0d7f27f1129c29e969fc958f29)))))))))
(br 136
(br 131
(br 99 (k 8 16 0x2d45a93ebd4ec2724faf4b71a5421e51a4285091e250f4855296a2046915a38a34c1a9e18a9240a429aa94b54499b2916a429825c955484c4a42609745a9733d1825ca8d131509b2b9215b91355d633ac90a6b4322a87cac87cceee3bd2158d0f4fcbbac64fa7f2b494a1aa255ccf4e4a4eb44d2510fc19573314715cd935c789f27f294cd25456760f33d27a99957211565a95acdb5aecb08ef106d350af213e449432b3aeaa3ad1e54d0f4fdf6a7) (br 119 (k 8 17 0xbf4bcaa97247983256992ad3b4ecf41572175aae519475961e10e9d9572b0ab75cbea2b11d64ac9593e9dad883c193f13aaf22e8e4ac4b27cad2f48634ceb28c9a29aad264a510656a74c234ceb2b8a32bc4fd3a9913ea52f4d628ca9a5e9dbad3f4992b28d2f48d4e4ad3f27e8b2b4a358ca489a529e93f58946878a393a359469ea77299c8a34f66e4f66a4f64a28669a7a6333ab8ab6699d64f627291d6a1aae42bb1374bc2590fc1ad24cd5497a6ea12a2aee76564793d485370b75da8f294be862869ecad414945568e51e87291474e96249cbdd715) (k 8 18 0x4fd0f21e9fb5caf17d5b535554ad35d2b1a65d9ae8b1765795a66962599493534c6ba2d0e11a8b26cd32bd5625ccd10e5ba744ea2465a9c284ab21cb94e9292ad625da2cc621cab16a6693a53a04da2dd3534c499628b3bc8445533909ae2525ca9a55a34a53328117653e14449737157549a89364bd3b44c4fe53215b84e976498b753bac157334e94e66b2cd79aa7c4cda6c4a86267299a9360c74326d3511e4395ed3142eb5d8c8b4c8d2d49f32c6993660aee2a17643d3f75a6623d1b4307b3526ccb5887591b3526d4ebd)))
(br 119
(br 135
(k 8 17 0x3ac994ec439325e677234ac4ee92ac89d28d724ec9dc85374d51d49519a384c97b234ed2149519bc9250bd9ea77234aedeb113d485394768e1d73d4e6464dad695a9c9293b9085aa3b4d4ecbd9eaec4f5432ee4a9ca6e9a82653aa6cf4b191a33650c38a32d5aeabcad1d29295c956214658a7aa5cad1d4957627b2b53d4452e8eb29679b8a6d2cbf1633d50d379294b4de722c54b4f6562725dd0ca3bad638e8bcab25ce0c5ce5571146421475de973d53d252ce9e88790a962ba8f434ae46e308b91a7a9b9c6a99365ad539592b7592538d3d4dca1a7ab1c74eb2d2accaf0625675a1f2a13a8913da4af2acb04a1b88a1cf5374ac95d6555475322869ecad372868ec8d7b15)
(br 137 (k 8 17 0x12b27c672dc95a775714a1a65752c872dc674e8af458b755c9ea5e431ad4624295a958e2358b23c438cea3a743ba94c72f4ff2905eb1e52930bbd2d8f2d33b60eae2859d50e9e9f9575953dcbb0e1e44797c7b3049311e2994b3d9dc2f88f3b8dc276aea5a7e57a381454fa3aa29ecec51eaf2961cce2b5654a53d19c4da3ca363890a328ecec5114b295baec51cad3952ba58b3d2cb75192128eae55d8719c5ad1cb728e55c857627495abc8b17abb9fac42ad2bab8ab909572d9572aea5d1ca395cabb0e670dab75d8bb4bcfe2cea3d2cbb458418de4391697a845e9825ba5e8f24c2d90697a6caf0de97a958ee3) (br 145 (k 8 17 0x22b434ad3d59e8e97a9f212869e92b2c2af90dbc4f447c55d75d05bbad7b2ae2a94a8c4dcacabb2f4862a94b4c27a9914ebd2ae2b630b729d5a2df772dea7959ca979295c4a758d3db38339d694cf55b464338a697cae8f4b1711b55d4c9562ce599ae5bcf54e28d3d4854b3ae52242af147a1a5e8ca569e916eb71ce441a5635c75a4347595624854e0ee5bdec6d3ad21948959fc8b2bc579325ead494c862b3f) (br 155 (k 7 12 0x1570f6aba765ac7b55d1594c844fcd3566d63db76870f6b12aeaa8cf4b0d75081f559a5e0cc1c86521264faec9d306a5ca6a213b5554d25524a9d462aa313a58858ea509565726bcf49ea96ab849936e36383fc549322a9d4f5a72f) (br 157 (k 5 9 0xa3a53212429d18ee321d3d1d6b12b64fa7a4e96a296b9b8c93639a72f) (br 159 (k 6 11 0x14b50c2dd6294bac97aa255d2f28555a3a7a51d6b28697dcc9ea4258e6c66162a110a7d55443aeeabd0cde2532f4f521699772532f50e972b) (br 161 (k 7 18 0x38c53f0787b7b66870a7b1f07a71bcb795c6766d8f2deacd4c08343d2c41e1cd3b7ddcd755c759494a6423acd355eb29ed1c28f515ed09485635dd672ddd624ce348563638a8abab19af154a5a62dc71b1e972f) (br 149 (k 8 20 0x9ea2b7d172e322c56881265c624957706a245b526a499269c15b484e44992f8ee212ad1ec99418e2471624d716a58a79784394f6b54ede19d6b4bc639ecb91167729697a24a893ea7a39ac33a5e4190e63897a974755cc71ac711152c4bb569dc5e93258a0eaa59116a88e3544a62c8c1207524c88b38c6a51c9321ce25bcb5a5f5712f8addc486ae3dad697d1f1615151a438755d2f51ca387c3366c5d9bca390f7334fa629690ca5834bd51454a5a5e2ab2990d1f8255d834bcb58f69784f47121a3a5e672ae5722a71a5234d4ba3a1f5e7d157a5833d2cb19a8a5a42672436b1d6ab881a59ee8e10eeb34c53926c797a849792f25f294558e56d15bb85dca731d474b1633519d6bb7e748aa7a22ca32949994855a8d3d5d86f2ad62d7) (k 6 10 0x63d2c55519a5a4b29296a0c546bcf455449d855b53d3d8a863a0c90a7d39948ad10e8347562eb1422aca8a2aa5aa6874e850aaa4e4a5d8d2c5091e4994aeb58d8ee3)))))))))
(br 107 (k 7 12 0xd312653a7cbb129448a35d8a35393d9db1c31d3b13259a9e6628ca72dc3ca7644ab48d1694494ea1112b58a89d8bca2549a8a2ae50a725c9960acd6231d3d14aa34d4b1485770f058ccd214f48b2ee1f1b) (br 105 (k 6 13 0x484bd48d1b45427697c853eaba8e899cab71215ba9c90afca39478a8a3a576f05b2ae8eaf2572f25ea189851cdd3f53926c72669797eeb) (br 125 (k 7 15 0x4fc844f84fb8c4fa42bb27a90c54469369aa9e6e0af27e6ee326aa7b3937ab84a56ea8a6b3750e9e27d5753d159d890ababb8989ea8ea8a6abb454a79fb1c4e962539c64ed5128eb2aa29ecd49b2428aadd664aca31365ba6b214ed3e4d5252253b1515c53571ade9ea772b13571a77210a3485125dc54a763871a6c4854313b3a29a349e9767127b355ec3c51ca738d7a909290e2bd5796f2f) (br 137 (k 5 9 0x16b15ea15545c46946a334753c4fadcbf19316eae2a32b26d8e99a365f96f2f) (br 135 (k 8 20 0x634ec8726ab2aa25ba32a72564ee421733d5eac451d8755e8650d1a287215bc545393ebb071a892b31cb3a18e54d8e58c9211214552f464c6c72869aa32e50c695acc4952b4d52f544c6388c78c8249092f50dca25e63638635986c458a12b4a72958e729662d0879589798d19639663f16672a4251c191912f4da6a8ca1c8c93651ca840a74a8a6a4da842e936408fec113eb929431ce5609962d1425c89b6094a3f1825c946e225c95aa6b34d49f15da58babaab23067a66b1ca1adaa8a6ae5a683ca5c4f4895966a8c9369f12b8c8b14f66a4d51a4dacc163699a8a5acb35565254ad334de324dc7f25e86e54c89aa3222d1e0b2a191f514f4e223d62af0e230a429e94258aec9790e4654e1f48b23cad2655ec11214cd2f38a6a5c52f46936545798cb1d7ae3) (k 6 12 0xdf514d4972644baf5210f6a88fe2bd2fa1a6a8cb1d3f28ea70a75f8232af5e9cb2f14f1832f72adcb371c6c16e99cbdc723))))))))
(br 148
(k 8 18 0x12f4dcc735c958b71cad78dbec34ce3978d33ed8e5fc4c13369aae9f88963ab499262859796e146438ad63a8f431264c9473926725099d5d7b5190ea38ab639a72f0a5234b15d90a57916234a563ade262dd2d8cbbc899c6758af1ad3526a7126d5f2dc21d5f1dc28d1f7b54da223c8745a5617649a3c6f53d7a19a99294bd57b4c0e25b8ce9f23d76bfa9eb7890a6a84af49f58d5e8dbee0e9f89fa8f1b29e26ab196ea34fc1dae5996b535252dc3968652e7292aee3b96ea315ab5a9a92b4c5389cb4e4236856b4c932f4b1a284994f3927321514a2cac9f518bfab429eb266a433951e67074649b959a39ae2bea4acb4b44e4b154c5df23)
(br 151
(br 142 (k 8 20 0xeb31cbf35c2b4b13cb1255d334b42854e5668e4c4a19bb4d3228c7f55d334fd72728a8a4246ae50a2e56a085284ea2891ab93458e313515952d48512ef46c14ad127db2588bd28f3f286a89125cb95211369a9434d696c771915364e5485af0f09f31dc675c648798e4dabe5b826f5ec3956c7162a3779961cb591df615c431cbf68a56d969c4c4ad21344bd2ddd66397e3463646e266bc043bd8ea392e5f8ef0b92f5de9acf495aaa4e4892e67a5fd449a8c777ccd4e2a2a3b3b5922428ddf792e56232d35136a88b99a9a6bf11e26c632e53551b1db22a2591e579224d926ac780c0c1735158858aae992a3594e67a26b0f2ddc6fb) (k 8 17 0x26e02589b253a8f034d44d89f65ccd4314e4797ad3212899f669a0e22ae3425133ed0734d7a464ee34d1b41d353eda238d093edca2026b2027f1cab129cd351e06af08f29d2127dc629e568982f6073551d9620c8f32dd62669ecd60e16f24d3383a966592b41d4f0338d361214da6a57c1c6ccaceb44ef6a1c3c4d541909a2454a3424d343dcab70e587a363b9f64fb5c156a5a57475396251e661124cd3f4c91b4108f1e546999d6b10f25caf2bd8a8bca655d594bd49632272a697b332c54783a26ef))
(br 154 (br 145 (k 8 15 0x1332429fa9f3d24a9cbbcaf04ca9caf65a365b9ae24a8da1c572dea72df77121538af977185ca92c11c65b9af1b1af431b2a4c946696eb39ae72d367a4e5492f4779965ed9d77292aca72d799c3c2b290b5e6657a6eadc6429ce36094681859962672bc4ca72a697aa76596e2c4c14e48189d295ca59c3dae9bc042424e94f392c42c6b266acf0f0b1ceacebb13e90b5e6634cb735c2653a266ba57d3b534f35920687a5a872c4ac8b23c8bd9cc8602173615c54148421f8b59c9f3bcbb35d4d99899b06bb59267499ec1c28d1b475219e96e4f60efb) (k 7 19 0xc131d21162e50d74e58243d462cc58a7ad7928a3916b136596578365325c94b2528ccb5f8c163c0d3734c267432b33960a4a65b8c4953d2723d24a5517a6d87a329ba669698eeb11992a725bbbc77cac9f97e578b126eafa8ee30994cca5625cad787c6c2ed4738e1e2c4a52edae63bec6b97e75a6f01)) (br 142 (br 119 (k 7 17 0x545622ee7b430999ca4ae324a1479ca4aad0c74953da9a8ca6a72b75d847ce4b7495c7131134953d162b75d9c73b0ad495c73717689a722fcadc4d5a1fcd792ccc9f9466984f56e56a4ab114ee32733387c8c519c6539629b8e54e66691c652b089a9f39998bd2d67a44c90ab57658889963332ec26479589a33d92c0c055a855ab0d65890932355a42ae48926e51a644cade8715) (br 107 (k 7 16 0x196d92c4a71715d94e6cb1c50c60a77335894ee50cb585399ec841963d9775f3f8ad32d25468c1cccabcecb6cfd36365a703103146a799976295b225b0358c64998b16099692cac599ca43c9f2735f5b4d3818bb36633230cb9098e72c550126653853ace422d24696eb1728a7a8f51176d317e9fa6e06545314b54780a2b1b0999e9034ad2143cc75d851d3244b9472964772052b485623962afb) (k 8 14 0x45c84455f66594e80b445a62aaca32e516e928b4cdca3c4df61b28ac4da6758c1818464b7495c7139fb1c16e90b8e26809d61325cb644cac4ad4ce06bf0c72f67a9085cb44bd485760b772cf5374ec812cd21589310895bd5c90b0aa9d0ccb8a8cb14ea9acc9b8af2d453b06a6bd2a28ca4a25cbfa19318d8a765b9417a9b465824695ac713617244d0c9b56a7265c85c626ea193750e7ebd1533f91ab30a56c94e8ab44af8cb2b4a3a1c842c5662b4a590adc9fc65d62ecfb2fcd932c56996a39394cebeb69fc4c933929966cada8d14b4e533afa7691a6c695bf62e66588bd5c5766cc66070f))) (br 119 (k 7 15 0x4e53310753cf499c942f532a690217aa79ca4b3126721083a8699aca74a4ae2a0a8ec490790ac44e667190b7538a54e84aee2b7aca4cb12b129416252d36929ccce4a90c3c4851958c4c2de4a0f2bd234a529b2587a42494b78cb8c3c932688752857a5954128f7728d3735e862be44932a0d0d6e13fb8d24c4af2a4d064b15) (k 8 19 0x2c54119669b94d11335be062f4fb22d3e2365395e8d13e23c5bd1ebfa9e57d9d1b0327ab2a8efb15e4d88d294bd819f671b685e963031cc5e94a25a8f17d62bb46c40d625e9545297a71af899524404bb68d34812948b04cb455e45cad210519268f57d4f809762653d57af5a613d2c57a45abc126bd699a28fa185194e5db449f5bc1d3f14e41a5611b5f718992c4bd65865a575f81846b8d03bd8af40e0e2128aaf4b12a872d34a52f4e219c27dc687167bd9c6a732c4952181c1d3638c485c63fd1c7195c23dc68741e86242eb344e52cd6f0f058b949f8a8406be69a329915a92a42a51965c48d4664a267194f52d60ac4bdd060627a8ab94a691926d3f58c0e3608d599ca9948472a2a80a5639559908b891b255152181ac4a58784d9a7031b52b27e0ed7))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x10005004000000000000000000000000000, 0x20c001a482000000000000000000000000) :=
(br 91
(br 93
(br 88 (k 6 14 0x4abbd073acfb1a44593e4aa742532350ceb27675c544ab1a5ac6d0f8b8b50691862e112af46df65aa56421471b3adde48d1f4a4ef46dcad71d6cd0fb2d48b9093ecb) (br 96 (k 6 12 0x754f4a30538de757791644e2e8933477a1e839ae759f6950a12ca32348ef1ca744d90f41cd73acfb4a9444252a8c8dabd) (k 8 17 0x2548b3eccd14ab51f639121569462f5174a939144ad6693a590c74d5f62751629b531d56527c8d2949d8ba4a2f4a55aca4719ae69c645693e4e96a1414a52b1f494d352c24639de1843d1d64231cef255154851a44d0745d0f22eeb38ca0aaefb1171f68b3bd1f4a64243946d7242d3528879a645944a545cef4e83aea6c71ae75d04cb1216b9d6639ed1d5aa244548f9f689638254a726e429ea25ae1295762690a2444a541568990ab2d712144b4d4a27c27e42d3395173bd3a2ca956353d0e44d22e72a74b5669a445d074fceb3be523bce39c8eb4f4fb8487dd2c8fa3b591534d5f6719d73d0ef948a5ca55d55d3b4fe2e8ea4b131252d6c69f9cb211f6a363813dde729394ac84779cb592428491b3d28dae395a6a1)))
(br 138 (k 8 18 0x2ac51956a71469f8aaa8c9b39636c12cc51abaa094e8b8bd12f77a2e59d54e547582e343c60bed0712e51893d5532a4a1227e52eb1094944ac5e764da962a647547a194737276a3c7c2bd5a4fc5df627a4a946898788318d4328e0e778aa9d497a12ad20e939f69f475d6c711b8b894a7a9b9ca8ec6dde87a0e23a87bbd492549f23d212cdd6bf13a5697a5998e31d1b23a92c3c997d93b109aaaf2b3d2c5891cfb839c6cb25e93892a134b1473b2ae3e2e4a1212a493256b94c8996bd15a7288339686c783a3614e92c9d2f46c63c1dd623a5693f3746c4ed3d909471f15aa3c1df6d321249caf4bcd321d1222f094a542348810a4c3caf7da4625eeb7792f8ba247f5a87793e39a86eb3eccb1297793e59a8ce5126728ef27d121cabd622129da8c932ccd33ed82d7) (br 113 (k 8 19 0x12f8d921398ad46d4b3f93e9d13eeb084cee2eada2613a56973172663675a5c424615293227d72a312f11348c67759135792e51ce41d63641a26338a1a8ceb97d54919434ed2375d1dde47c4dd3253c6d232f7277291f26a8ec6cfb48c91a8eef59841a8e728da3fc9c1d52f2c6aaa39cb1b212eb8bb042651d8d899475d620c5cd055d24e8d8ce8ea6450a6e93966a73ec9f5188da8dca1c55d3ec61342c6a7a949ca991323ab055ebd09ec25258fa2e2f7130f6b7a8292c7d2724f179d92f50d3b45d27758ef5744fc5d094d94915a4697252c969614b9bca525484a5a6a9e90e4ed4690c7cb1aeb177db1c5049f4965e2f5212cdf62f62613f3744d2f6386f2ac9a93e52d2f5053b72a64a5957251534e53b90a5e31cbd35bec72c263e26a90acce50de89a12c72f64ed312f8d89d90a6a5897a12589ab58ecb) (br 143 (k 8 16 0x15e5ac6ca723659a76162a38988929d56c12ae9f92125e9bbbc9da8eb38d9568bb5cbf15649b1d07099728e522e7e9a97a4950963a4652ca3a76c7296ada773f089a08b992c849daae90a76266ba36d31552b5390a52748251a7e425997a4e5214d5514f52913b89a969e8834a90e0cec1a948d51a24a5a7a5199a4d2be578a39d95c8990e4a99a519848995e439856c56f2348115a5a9446745d126b12a6690e59d35117214f49521cc2a8d127563962fb) (br 148 (k 7 17 0x27e69c1c34e0ec735d1b05a95e458ff1b24cb36b97a5fc5c5e9324851731cb3a393f4252128d272432f18f1727a90c4c8bc8d3e49d3546c29ea6a6b3f58ab29792f22e4e84c5c8b917212cdae2d4a716a89485359cbac237216ba5e25f214f829d3e459ae97c85a612f5ac6caf8b96612a51cdc69c4d0745d8e13e935ebec48d375191623675a7428e369329d7e29d7a2258eef) (br 88 (k 7 14 0x48d274f8a7334b911653afe4243d1349d662cc59b051341e2eeb0b3878a74d4b3266368388b93e90bacb3a3b5c8b93e5988f0af6ba2642fb02ce469ba6a92c3c9f5558212f60bad132bc93a39722469da6a90bad2f1331b2cd476bbbc4bdd66b8fb27cb99a91b44cfb598eb24ca32cc60c4cb92369d966d7779cb51) (k 8 17 0x34c43cd34e5125cc84a4973352cc899668d891bac9b2acb324b1321e9cc6d82ef1d68d9f646469ae4a1d0859a46eb34cbf3bd3a34d12236d734cbf15f879f69197eeb1a7070599af538da5e838c123cb335e46ef9e8fb3acef17a5992346d074bddf3dc6849966eb2fc7db4cef0fb20d7a599254852f77cf70624e91a0eeb12346dd6d7236d33ec55a5eef0b9909665e8eb2465fa434b2ad074bc5fc6ddf3dbc89fa2e8da4e51bac8799a83c8ccb3ecd3b784fdd6699f69f236919f669acc48d3546d825ca5e5fbbc45ccd759f6246eb3edae5f9a62fddf47b29073ac97a0e91bbc49d1b24dd6839076992f7d9df47ad892a4eeb32cd34dd2f41cfb12f8dbbea2a7)))))))
(br 66
(k 0 0 0x0)
(br 85
(br 88 (br 101 (k 4 12 0x9d3057b28caf4f8b54cd2a5ec1d1b3ece3) (br 107 (k 6 13 0x99949286423eef2aca05512a257a7c8db942551a235ca286198c6b99067b23ca377a32bb2cc5d95ebf) (k 8 20 0x66a6648aba53c49d1926d828f2651faba425c93e9704f95aa3c5d9a5a89f2cd721729f5ebac22cb98b97a26aaa917172ccbd2e48ba6a8f966cd75a9c519325c98222e4daf49575abc2bd338f822e429a8fe47919569324e91960c9c2ab212f64f1304cc766a90c7dd608e2a9cb274d5198bafc27caf7197ebb292bdace23cad252bd2e4cd2ee42305552ee6a26d352ecc18bc1c23c8d2555e51a821fc913e94e24ea301bd5ca393a5c1d5164c89920cfaaf0fab3159266aa264a7a39514f95aeb6082247d75b056a46c6f1467d2d48b916348a322cfa0fa4b916590e4694eb057629ca15c9134ed1b051e4e8da0e53a767b45bac7f22e8daec45a4a94a74af13e248d2ac8bb8cb049a92a995fbbc1768d18c9b5e99a599c6fb))) (k 8 18 0x454934a4b93048aa3e998fe53a2e89b1c9494eb304a9d5794553d16a8ba3645e32949c445e2651a845192e4fa7ac177aec4f62a99a3e53afc505339c9728b9164f4a545e120b3490915fae43d95a518fe2bc262a454b52848194877a6a46a3b1f4cd29498952b477a0e8b9c477a84c15d8b953bac424fa27cde29283d04b920e9da4e91a3e8d9d7098a91622b0727d1b44e6622b091c5339484a61237c1cc73bc8b4983898250c1d1b2269ebbd76d31154a4a783a36cb15e4f89b638c72e4c14bd4e5988d4d4949c4c15d996fb146698fe459228c97222e2e28ce534e5e49c7f26689ad64fa2c45c5d7e0fa419c48f23e7da46671dca09227dd5c53d413891747116b93048f97245afd27579392a3191823acbb37d3c609515e4c19ca925cd041dc873e94d17778a123cc12ed4ee3))
(br 82
(k 8 16 0x166728ee43c7d4a9ec3c8ef44a32ad28c2ecb326dde478ef838950f69f23cb32b5d6124779227b0792552e48ab5c6bf2e44763e0d39cc7d09308c724c4e5418f986f203d28dd6578eb5fc7cea09f24e3eeb43c166a1204b98496aefa88d34d40943d394f25a899308ef31cb52cd421144d394e29394877aa29aa4e2393656932eb2ccfb538778d33bef2ac8ef5257934ea2791a7390450f425694e53c8699ecc238ca45455d3c8699e44dba8a23086148c241e49177c65762ba569e4a49421c5721475d474f24ce343ae842aa56c74f25ca337918d4e4a11cb794c8520e3395e4f22fca32b535a498426693de5393c91e1e4e240ad214e569e6921c48b29c818c8a722d735122e4f83c8c24cb94508f49faa84ce349f37a309421e53e3db68250f49fa6ca5c6bd)
(br 79
(br 88 (k 8 20 0x136c12d4b9099c9d5125699cd43e95eaaa6e0e24eeb4ad3348d198784dc1e26cb2a231860c5ca72386728cfe264914d97218c9b5e8a744d96b320e4794641d821370746596bb1760c125cb531c9c4d666a98c68995483a4e87a5e9b465d6bf07f2bd962ba398f65195e7d19b411965692f332641fe468fa9c51a3e56932b308753a764cb04bf132b57587f2443ca6a26b3351d825987b3f87b4896aeb2bcbf8bb5c6b82bd13afcfd0f5b5965996a5d97212183a6e53a5e57b2cd79a84ca768bb5cb32ed36fb17e6585f97b1747c5191e28d765e8bb2a9970f17b518c8a9a5f3517e5e9cb3319721544c61770f177174db8c1f525519164993689860bac75ced235996a5c85aaf5071470f17b1548576538a32bc91718eb14c931d68bacc75a4f1321ee35f923455aeef) (br 113 (k 8 16 0x3e91a4aca47d94e8b9de3bc7f28caf4a897bed3345ca722d1a23ada9c56119779455293e9e43e87d22ca7a8a524ac642347f15e951f4f2148958c9445d8a334c38976af3e87d0f46d1aca62fcc714e664e68213d5eda9acad27134d357da2e590d33bcf2b48bc8e58d4f48b9c88bde58d8ca4429c8b9c818f51454e269a2e779e6b2b486f244d33ed172c8c71fc97ccceb22cd394a8427a1ca2a3a9c43ecf27b638c72cd2222d5e08b3eea29e9c4754d519244ef51ae428c2ea446d39672998d3245331b67a266d34d44a4cd0fc68e51b53394877a8c9b136af22c8f97e21b4e2a99) (k 8 16 0x3ac8b097a46eb1edded341cc71d67d9965f9de5a5a6166eb41d3332cc71417798ed33f8bf34cef18e779a67f2bc5444cb33f98e658cb7d9ac3ae3e5f87dc7cbf699de464efbc869c7cb32fccbad8d33be8e18e51a1e59baccb2fc3aca38f97ed33bea2166eb2fccb3ecd33be7a0c7a8936eb41cbf1669797eef1ded38a8b32fcfb34cef1de7d9a6592d469966a194a4c1df293e91a4aa3222a94aa213877d670e8c9f4229963e9514d5f6953c83e9e4a3115aca541f679a884a1cdd42547723c6f3ccf4b22133d0ef9cc4c3c9a72146522091469369abec7b079388f6eb34c11e79aca26ef509394253d052658f27da329560aec0a13c9ecb918ead26a4da12c1265d618e7941c996588d2e49b264c17d8bb2fddea7)))
(br 76
(br 88 (k 8 17 0x12c8724d292d646a328e1f4a726d7aeb0eb25ca310e43d1546e2e24b0f28e46c177acc57849abdde53ae42e5d7073ec1caef609224e8339d639b054e4b821c9377a1f2f2cc974ed462f47922c43d7aae9ca43e562bc8c6f13677a4c2457a72cbd5e2bca722d72e310f598934ed2f2543395e45af44cd168dc5dc68388727e9a92b2f75afc12eb324ca312aeb3ed82d70af28dc6839f6459d6cd08b9585aafca75e966cb) (k 8 20 0xf64dc8d13252eb12975a6689a2ebf07b8aa66948af22c9b23d079185d1cc77c8d0ed328e75a2a7d8ef1472923c974cd1b0a37791f1f1de43bacfb2528aabda611725e3e94bbcfb5990745d1343d7e9311583a4e87b2c25d664da56185154a4b375a0e5f9967da9c47d5e44d1f4dc777794e122bf127bc8939e88d94abc57a9e8e2ba9a96b958ad396a64553d4a4c65752b4d55349abc34ea63b8c69aafc24e9b9bc7729693a1d464791b498ad1e448926a35fbbc4d61e939f6778ef4d52718c933395a7295ea797846a82c38cea7a8e9baae4f48d50d1997a4eaf26c93acc4752f49c8d579370f32c43d57579d6a791893acc9315a5c946bf9d8a722cbf4a62ee3))
(br 73
(br 94
(br 139
(k 6 11 0x13526cb31d62c57689966ef29c2bcb575a4653c1cbf09b4d5d687b1c5f8a129d8ee30af4692e4d94e599c6fb)
(br 145 (k 5 8 0x12f719d638d3769abc5d996a1c3c4a53322da67dc1c2e539a0851a82af5396aef) (br 157 (k 5 13 0xcb2fceb048c257658a825a98e5fa52ef34c63b8cfb) (br 169 (k 7 15 0x89a365aa6e504b54dd7659bbc75a9cc72fc7797f07212a0941425474f5294cd914e60e8d9294cdd6d328e2d68caf30f44c466d6c8b46bc8bb1f459372fd1fa08eb53b8c538e35fa36cb0711ec6996b073055e3b94efb) (br 175 (k 6 11 0x2cca73bcc732cbf1965397f0734ce33ec6397e77877a0f1f4a4579f5336989cd0477a9dc626eaf32d0729df72f) (br 181 (k 6 11 0x2bccb29cbf31c63bac75a869ba568996aef16a5397e65c1c83a36d321efb0a7505c632df641cfb698b3936af41d3f31dd626cbf31cb529ddf2f) (br 187 (k 6 11 0x18eeb41c8db4c4ae12a094e5abbc11abb38ccb8794efb0c72bd074d5d6539de2530747d1b08f2b6124da82ef6994732c65d04a7718af43ce32d4cb29df72f) (br 193 (k 5 10 0xa7504eb41c5396aef21299a36d33ec43d1f41d35759de2530950533698a7505c62d4cb29df72f) (k 8 21 0x253093ecb52f67d94e998a74ce7265a346596ab11f71d3422d5394ce125ed395cd04212af4ccb526ca332d0f41d35759de22b094a44e63f414cda61dea727341718af43ce332ca77dcbcbd9339c9968e8ef58939272b9a0f2c849093ed3346a3a174fb32cb558899c24bda72b9a08998797d94f592d549282b8ce4999f653ae48aa6653c245aa671997efc29c6999694becb54271242539a087d425333ec77a9cb5be9094ccb529c71beeb23ec848e3a0a667ddec2e6825d212aea5e8ea8299ce45f98ecb232b5a3ecc7da662d4cb2fd193bd624d5334242cce438ae6823acef28294a66d311b3bd4e89949a0b8cfb97e9c29d3347489a424ad06727d9094ccfb464ba2fcc76596a0b56393687a0e51996eb3bc47cef46e12a0a66d3113a094ee30d357a1e7199653bee5f9b)))))))))
(k 7 18 0x12a9091672aeca72cc2669da1e90aec81244af8b88f30419d295d9fc94abd2a22ebb43dca18248c5d0f1ed6645c568f6b328ceb3ed9ad712e23d2f539462552157972e3176465c683a26bf09ac1d0f2fe4212ad7958a72350f2fd1659b2c9d9194a445d3729e36879ed075f8ad5c96aef))
(br 88 (br 139 (k 8 16 0xc118c5e8c666846936bd0c6c17daeca704655a977594eb316612ab325d824d96a2268fa3d07166899ec56e96bcadeb2a3e8da2ac15d8b353972ef1198795a3d88b394772b54e0f643c3d2b2b456bbc26e4e43ec64d5637590f21eaeae9374d6365be66a7609721494654e4a936c1394ef2457a4649b43c632b487a36c107b47c674852e872f43047723e1e90bbd76e308f1ed023b95e7d834a3c7721cad11a3fa327b15a4d9bc2555a254f66308921d5a1bc87478f69ab94a18ceb191eef5d94e21c8d25443a445da1e939ed660e599a6caf09b759f6a71334553641acc8aaca2ca6aaca5582d71298d8bb26cc1898254f69729c3d88e595de8ca449d12e524b9465225d26a97a663964e8db04154873c8725ca525a55d484bb43cc6484bb24b0f0ea4a902539064ed5ddead71a0e13526d2a3baec48acdaebf) (br 145 (k 6 13 0x1275e99a1ca95b055ee328cb32ec8795e59b2cfb08d26d43598bb4f49b909ca93921235f619a4ac85d6d712b659ca395af07087acd82518a72549b0a3539c64da82bd5796a3acb310ea36b972ef) (k 8 17 0x12e9bb8cbb2cc11dd6a796a9fa6e8dafc5a8472374f225c70f44c24eeb44d7e53a6ecb090c4c8365c1cfb0834a96672b5c3ad135f91e256e35384753d666bbbc32e0e2924ce4e8cafca32ecd72cdd6899f6465c626ce312e2457ebb2e4bd0913ea4ad72d5de05aa670f395aebb0bd54cb37593699afc6b97e8db2c65c1d130bb2fcfa929165abbcfb1135fb8cc6176d72fccb41d130bf166d7224f6ef3ec5fb8cdf3b13a4b96a6687dabc8f25ca715e60a6ad70cb5793653b8c94a6abf4a826c9521d5e4bbac25cad75afc19639c3d4e8f846a8c8f5797ee35e85f95e51b8dca127438875ea8cb911d2b5d6275c6bf0a375b5ddf2f))) (br 139 (k 7 14 0x3be2aeb12e5a9424da6a5055312a7b5d46f2531377aec7593526c4abbd76a71291771529ddeb31152ed474cd1f75a2687b1c539662825b652a4a353529260a6d76fb20ebf01c8b2ad4658e5c85ca32c74d9de24e77a6a7912a97ca5192e54e3bca7598395224a87b50516ad29d7ee3) (br 145 (k 6 13 0x11a8b1bc574faa094f2f718a1a7e69c7dd67dabc71860b8d4f270a757845a4eaf2be4da4ea7719970f07b5d94e49cd365c1c2e62a75936948a321e5cabcb526ceb5383e94eaf7182e62a71d05a6ef) (k 8 18 0x25d070de47bbcc7083abdd61a6eb8f89b28d8e41d1f5fa1e212a0b4d2b778d32be361bd1b43cb565c54519421466598e5791e509be9e15abcce54911a4dae6820c65cafe662bdf6e302361f2b52c9b09b2e4575195f1b71a0e46d967da9c699f66587dab4b92824891a47abc2358ea171850966eb32cd33f871a26839a6af2ccb55d8e32fcef32d073ed4e25675a3665a1f153ec53cd332cbf2349526ca13e939524ad26cb9a085cabc9b7db8c1ec9b5ad2b172af71a0e659f6a7978256af2d49b2cca375a364bda641cc746d967dc543bd5a25491578c734d423ee5ee3057a4ea7cbdc68d9d638d967da9c87996699f663aeea6870c77da367597e698c726a4dc1cd32123ea8259bbd7653c28cde998a326df6c715a4652751afdc73b)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x5004000000000000000000000000000, 0x120c001a482000000000000000000000000) :=
(br 139
(br 88
(br 91 (br 95 (k 6 12 0x6a478a9274a99267f22c731ed66f70a1a6def1341cd706b2ae7b5352e4a51d8d88f8751bc732dced6b08f4192659c6c5a9b23998229d527b7b81852e39873939ee26e3) (br 107 (k 7 12 0x72c8e4b154054d1632c72126b4b91c1c4693a4492a48dca77d0c476022d62a8788350d2316a6cc55532530126a80c3d771b06cc563626c9aa031b87a76b312f6c8b34be2a60853652a0a775383bac4692d1bd0f4192620c934847f4b497a6aa1a471b0af4193727236a6bae524ed072471b0891a52a4088324d53438a850e9eb7c6d6352c41c9c8dbae8efb) (k 8 20 0x7594a23cd2ef38c92a3e52e828e844d5c9b9684da36b34ec25537132868fa264daec1524096b65114756554d92925a08a98ebedee08348eaf3526a8d96d452d5194745166a93a3a8dc042557693c4cab96a8e8bb96bedc6838719354be369193638d66f741d1346515779474b51938dd6c1045ab50f27dd6275667b9c6b9125908205371309b4f8815691a8dacc8da2627d363955abb7b8172acc8d01465eeb32ee1e8395317120653130ad83c85194d490c3dd61ca59bdd1f177411772d3ac75c85f6cd))) (k 8 21 0x3dd035597e398f22ad22e32bc5845f9754d0e33aec2a68cea9164792e43eec22e961549732134a3dec2a6d266a8094d555470e5350bf7b9de75aa5991e4b98e8fb3ad1d8a96b51d351c6758af779742928f7b9d62fe034d94c6c8c95ea197e59a6450c9b252a0a328a922ef5d8ef2ad7e819f61de911ee77aedc6759495347794e5f9c67dca5218da5ead12a5150f8c8724d887a3c7d1e55209b43bdc4d952bb2324d9261f552ab292b090f8ca061523991735809198ea82a7718b325c9b27cbb2bcab17713504a0c55de152bb7d85661f3575b04479820ba4cca51530655ae629e6735759358184fccc127335d94e55a829ba5e8dc5446d762365d5349957ca5de5fa0307))
(br 91
(br 113
(br 95 (k 8 15 0x2755b1579da86adad60c23a9ec93b188eced6b35a5c25290d5d154b8a09333b8496c5051d16d2e35896b5cfca0a6a3a97a528be364a9306a6898256828104954972a52a6a093e992f51d9d96527d1d54ca2a6a96aa67b17ab2a3b3bb585b1bca7254832cc4b12a7badbdc8aaae2cdee4051342493a9e80a26adbdcf6359fc06e831ed524e95b29a92ded5750d133faac2d57a4be524a6423663a2525ee249a97a50d35526536524294a5a98a6b1d7b8609731d152bd8a810331b2a94b2ca6131b) (br 108 (k 5 9 0x8d284235ee56a02a9023ae7577ba95131195288dbde3a8aa6ab912947626bb) (br 96 (k 7 13 0xa39caf71317b9d75921d1325431dee8992a4c6aa4968e22a9972977410a9524958a9195254d80875394bb12f195525a8ba4fd3301564fb98af4224b98a9f64bd3f4549da5e98c6dee4aa271d1414bc2249dc488126445b28ab56d23a0a5f570f697a835d1128ea5ea4c6c1fed32720244d15ef35) (br 99 (k 8 19 0xbd474ce952c48a95690a4389dd0c873591dba8abca535476d75913fa196361d577d9294d51d80c8466d7672a024f8b51ca80d0f3a286bb3ed5bc99294755a4285049ba1ca5590fb94a76bd1295095335477122c6adcd5290bb94a329aa7e8fd0efe2628ca5aa52f51dba854e872947d3b4b4a54d51db5bdc94a9e52a7e96927a0a771317a2f51ab2ae2a08f7485019aa3b6111d2328488544a94b52f45e91aa92e5ee23aa0cb4a2ca5274de274d1792a5199fa4e968655045296b94a6aa0d5d5d4b5457b9457d8b514a46967192a7228a8f74b4e54391dba8b92d53590c94b1a868989524caba4e7b44eb647513295274667627c30a3d37112b54d86744dd72f) (k 7 16 0x950b597aa419d0e4091a4f88f2b4a73d8e540556498a92549924c4794253a056af710e8995b4edee732262d5ef3f2927b92a9089abdca4a529acbd2154c6c8993f54bac1527b7b8ce72a7e3589510e7ba42a98d8a9559d67f0d8aa6a19c4308b2ad23b6b2af895351b948b19ef214fc9aa635766450e251b5345a94a508a1c4a36a6ca4d28ca9210e8dc84348da3991a23ca743bdc5153794c4d52bb)))))
(br 117
(k 8 16 0xbd2d4b920eb392ac133450982548bd474613071a4751223a5292aa918489306f248ede44d09b2aec5da7424d3e8e892a848d24c7f254ea52c5a93b2f25e2ec85ae41d4d495760e24ca849520ea6aec7f2cca75e8a993e539ccbb1455353ea39771366ca44d51da59254659a908b1b06d72e48f978cd4b452c845dca60e252bb47626d902a47f2bc9749cbc94c6d571cd232cd7a2f4995c892a3729475ae41c932cd8f15)
(br 125
(br 107 (k 6 12 0x87a552133449d1b41d2aac84e9265dac74346e4246d0e5152746e5f2929619b4f8da4f4709521d592864fc8652252acd0e3b15) (br 99 (k 8 20 0x56cd275524a926ac1a258d25b795bc87d94a2a9652d7644d59a68bbb592d838459774b92ca4475414852d4d5295d5614189aa0c9bc1ae63191d2f582276abd8e4a5054d2f545242cf906a0cecb2ab2a49533514aa0c94aaaa623553a294f61d5fa5ca68655d9f27d211532529a92cb4a5a5ab5a4b2989bdc296828ea6a9488344eae608bb83c7c476ae4a60e9283f9772127694d64516524a53b5ebdca0d2e8620f29474c7150ad185ee94a2ab3) (k 8 17 0x10f0992d89290a1e972526d129418835cd2e89926599fc52abc5652d485068a88d5ac9f4be529a91259926a90a551c9f94ad424d132cd2e0e329524b921e49a655e4856a293294d4a754af49d12f4c492d0532ac81fd4527d33418a8ac953314ed2f49e3a5eb044c69a262e51d555a094196859c3d5509b29c614c93ae59ab341754d2d512548b1a3aa9a83432a71b16a449454d948a946846e529aa548d5854d3a841898d9515ac9a579056a3c6f2be862d6360e28d294b52851ba6ca446d244a50e15b29909ee55e26a95e91d608952359abb)))
(br 99 (k 6 14 0x9b41c58cbb5ee5250529486022edb252d3b22ca5b360bd0611a44aa4a13794a4faec9f95e4fa6c5569ebf9574ee3eab7bc4c1ae9645936c3956b309ba1aa70f) (br 107 (k 6 11 0x49c334954694b9490743d4a8eaec3f91587acc448ea4e845c054e6c87b26a80c3d09598b32fc59c752f8a88ec049d29d154d8a1a46b2aa63351b29295352028ac75771b) (br 131 (k 4 7 0x90aec9b54d3b48c5da5313) (br 95 (k 6 13 0xb38a9b31b0e61ed0680a3a4954324a23a869b8988b2e6831ec41d4c4193677a4c276a93051e8fc4d5622c9b11d98a0249e8ea4a6b1b23a56d2c9f1325295b4359bdc1a51d26ab354def0f) (br 135 (k 6 14 0x26a98a3aada86f704d91b35236bd29553a1afe4769e5389a94a5ea3b4324d53778a529e46bb1352f419b65625954748d9ac6deeb3) (k 8 18 0x23a94ac3214252d28f875d894a762bd632764296aecb326eae14d9494a5eaec9b2cc60a2e971315e10f294752f8dc5477a3e09daca9254cd5412f51d294af95e5fc9fa3e864189b4fc8753856af4ceb12d1494c129c838fc8d765cc8f1acbb48c5da0c23b6354d7645bbc930491b4b5485de2f4692351f4308d1ec98cbd1d7796320d23ad8af23e869b8d84aa6a46972cd152d128e80b04bd19a608ad3f9314d54753d43479df1b5993b52c9b2cc1247149652b0a9a3aaec84a528c850aed9b58d55a285aca53b4069a8e8478d25293e509a24392abb050ca5195d96a9b2ceaebd127a084f889165768d92a32968812b5250b540d345992ad19489f4cb340b3abc757268b6447d278493f8ca4a8eb0626f7)))))))))
(br 131
(k 7 14 0x9ad2d2f054c847952e66bb14b5dcec5d9355e4a980a1303093948a980c4c52c54a3f211355556390acf290afa1926b1c5576fb24247ebe4cd364cd1f54849ada7167497d345d19c999485d89949aa449ac75f4ce2a6856524295ca66aeb0af46e5246e2a9983ca6e94a6b595d49ba66a0a6b4b13394c4d76ef11f29e0646ddebf)
(br 96 (k 8 18 0x4fd1b47d1d23b3b0a95250f284958087952519254ea30cd5410a716cf74ecab26e0629e1e3dd1f89916c726a3ca32b311b12faaad647ab28711997935ac9e4955381a46d1f4ad53a1c5d136955d9562848f1164da1c8c9748c9e48ca558e1347528eaa9760f2a13a969524c335149564991a455cbe6b011524ca931550426c81348f24ca331d7ba26e307f26d3b46d6655959465352548aa32a9966f75d84a96647c551916630cd443a327b92a59a6c4aaec505357b976ab7194189bbc4da4e1eea598f15548954be62fb0871354b4bd1354a4e779332af1f84871a9697c3e6aeb) (br 141 (k 8 16 0x1151298aacd3308f24cad252809328ea6d7e49d3523aef59bdc525217ba8e80c3c4a54d4d69647535286a99662ea9b2911e711435265295a76ad7baeca1a5e9ac0c23a90ab522404795254a252a492b273bd6a404a50e535484809165690f29455520bf98a92a68f74be529aa42a92d54e09ea92d4954d8a4972b4afa8ea6290a45661df6714994a768ea6af714e56c8576e3090aa4b5538b4a43291499aa3a5a4b594a6223b2990a3d76fb2ce97a4294a66599c6eb) (br 76 (k 5 8 0x7bcbc22b2f55dd6af1c681936bf2cc81856afc9b719f743) (br 151 (k 6 18 0x84ab3014cc49d0e0cec721c6f245364989d936c7478c72b53e55b8c18e4da3c5b56d2b71c3c31c3b18e9b56d3b7184653547b8d5695bdc4a55248becaf0ad4ed5b2adc6bf1c6ef15eeb) (br 171 (k 6 14 0x129466264753f48d3b11e43d0deebb1770f2fd03093d354181b1c11aa9204a194a623bc8f2fc9b2ccab18686e3048d698aaed4738cf7a1beceb) (br 176 (k 5 9 0x10129ca6a3af71013de86e32128cbbc11a54aec9338cf7a1bec98aca71a3aeb) (br 181 (k 6 15 0x253434ac9b29deebb2ad130245474688a8eaecaba1bec50acc59a1ebf13f94a3a1eebda1e81a1c549168f18e3791e9b24cb32acbfa1b8c2be5284a3a2ed0f4251da6bbceb) (k 8 16 0xfb38c53e5280a328ebdc75c4c2a5c6bf1de7191d759f624e9fc651d7b8759acb359d313ec562328ebdcbf1fe4c438f228b2940519475ee670bb48d1d7b8b3779294c51d719f68f08988d47a564daec3093650accbf7b83dd16c70bb7ba1c8f26c9305c9ed1d45ab69d952bf0f75a522b32adc62fcaf52d2715e95977152ac505765f96655c251d7784a4e248891a34f254aed4724c4a5235d8af2e642f72ac4fcf763956e37dd0c475ee2edde4c5f62662aa8a9fca51d7180baa3c858e455035fb8c23c975d8e344d036389356cb340d7ef71765f956ef1ee2a5764fc6f24c8f71956fba19d77f0f2a4a821debb3de12808a48f254b8c90bdc8ebbc1e4a95d9c67bbee8775)))))))))))
(br 135
(k 8 18 0x38ca73dc4c94eab9f6a6ab4719ee63b047dc6c4ce72a18eb8d8c1183752679350ccb2671ba391b32c99ce6ee0a32b6a7392329ab0463a8e7dd0c3ee8e98c6ccbb5943272659398dd1ebe931ee59935295761de4b2056232d033acfb49865bdd033acef31cb3378eb40cef3ecc72fd0f3b2ea29c819d63dcada9a76a31c63f94e999c8eb3dcc760844d21a3dad895d53955d3b65a7c28c49c93518fe5aa9c8727dc629c5196a4893ee37d88cb04a32aa8cb2dee15a9927d3516c4ca4efb46d5e09957ac457996e37588db8ceb5f84e6665ab8cf763cbc5794e5e4b5a4ea79275aabcbb1359ea62a727dc6818bb4d51f7b82b6b5a64d15796a51ce5432631b7787749c9ea62a765c8c548b25c9322cca9a6b1b27253e7f1348c46e7a8fa42978999abedee46c89a36309a253aecb3778994549caedd6b7)
(br 125 (k 7 16 0x1292a28db8cd30a95d8909caa92e5298a92159ce329e5e2ed2f89adc7184fabecb3ad4e4556f27196a98cb90827695da57b69976abb0427da6539564855f2f13d97b2e0655ccb4ae2a49d3551d2313d47abe91a4e57a5e90a6ab70b73791e97b2c9ea562be6accb123ca52bb8dbdc3dce360996a1a4e29e55a8f4332cc18a89ea6ef74cd292ee26c7054aecd33dd355b8d33dc99b8ca72de5f1f) (br 129 (br 101 (k 6 12 0x4faa4994e51913e558a997b1c2c65e93956bf166aa899a6a95a727d0de452734111eb529d562b2c5af34f4f5554ae5ef7) (br 141 (k 5 8 0x14f3d0ab5fbdd0151c558ef9da46a3a7ebb16a9fa4e4d5392e65ea3b8c71976d3) (k 8 18 0x4fb8c69a4c29f8d5d5a657bdc4fafca718e5597e1e5c6698188f2bf1d6af14f7ba3ed34c8a73445f95e55da699338af3ac3dd1f4c9a2d33883c972c72ac992bc38d3268b4ceb3dcbc56480e2521248b93893212f4398e9da4ee318e931414bd22a7a7689956f72ec91a9e7253d4b2ad3b48d272724e54bac8992a5263966a91cbec22ac7f54d3b48ca718e759cb2fab9234ed271c67598e91cbe9a2ac7798f2f4ee86a327649956132538e44c646610f212979d29d453a66a0d441b5325382526667659c8a9152719729ca9caaa645c9329ccce5e1842c5014ca723cdd69aad069464b5559365985aaad2f5792f53853a82f75d854abca726d27758081559668f2849925e9ea0bdda6126378a671ccc6109b49e5e4f956a7232b55058ec1))) (br 128 (k 8 19 0xc747c51e2691a7613b24e66a7b4cab29caf2ccb72ed8226b3b4fc55a77334ac95dd495a675765891dd44ed965be369a27aa7a8e9ba66aac8459665892669ea9b292652b8d8556a690a6a95b2caf31e5ef726e9f951a68f727cc7536664cca89559fa6a90bde5e32c7bcbe5693a8627e90add271a57946646252994ae36e31354ca525484c95294ad48b5056e539371518dcbd355f9412a4495e4591a56931329939132ad2f282b72b58e2672f26a63d0e3eeb) (br 140 (k 5 9 0x9fa6eb55ad330999ca5232e569fa66f719697a7e72976d316a3e8a3ce5572c5294ca66ef) (br 123 (k 8 13 0x53d3f24e569bb2c91d841734f2d494a65c69d860932e332e562de460e48f91e6f2c294a65a72f0ef28e9dcf6d2c4b02152dcb325aad33db0aa24ed474ae531b1de9da4653ea62bcb32fcd34c85a8c226d335727690d844a91650933395b84a69e4cce533266cad355a50458a65332d5822c29ca4c5f91e4990f3b27254a665aaac54a724cadd96156a38ef5b8a630d3c94a72499f44e56e992426254d94932b5256719df338dc4d35) (k 8 19 0x5398e68ace95c9c27e99b8cd332ca7978e393c8cacaa24ce5e609d71f13f4adc71b04938da6539274dd3348c63d59719a6bd98e75a4e99a472f518719572f2ed1e1bc994cc4a6664c94f2f56aae3acb32de97a7f232ed575b829d322fd525c94394adc58732c8ae2a895194b122dd895ccbc9ea86ab48e36ef1c629a8da7ee347cd15b8af136e305656b3f71a9e68ade5e16ee35f8c104e5295094a40ad56ee36385ab8cbf25254b1d962dcc72fc8aa7e639cb1f13f5f98e5ba3ee316e99aeda60e324e72990c797a661272f9ca46a309fd3d6b3794731e662c532ad1a226526284694a424d6aa95d8b5265c6b70b7a78993e8bb6885b92e43ce56a99c6ddf13))))))))
private theorem closedC3 : ClosedState 0 238 (0x5004000000000000000000000000000, 0x20c001a480000000000000000000000000) :=
  (br 97 closedC3_1 (br 136 closedC3_2 closedC3_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x10011804000000000000000000000000000, 0x1c4009480000000000000000000000000) :=
(br 98
(br 88
(k 7 20 0x61a47213d96eaf12fab8b75158c47d2d3f18659c9c5bc6c71a16225865999d0f1b42fd56619667f1728794a1f6619267b43cb757a2c15e87b5df649d4e0da2ea2461195591279aa9a7d295862964aa324e51c8327cd70c2d88aa3ece4f615e89beca70ab448fa52b0d2551a7ed3087ab250b0d465f96eb5)
(br 92
(k 8 16 0x15189a96accad172b2b3a2f371aeaca271f0fb29d4f2d6a2a5a7f2f0ba5a94228556618712847d5290a5bc844fc4f9573b9098552c278d2a9d554995833a1e6bb0c8d2ac9da7e4e45d4b9bd3428cb74e8922a84ad1b4dd46479f4a51a6ab6d127a6a476506baacb74593aa794e10a46a76ab2f4b74dc6998e5da7f2f848451741ed3b2b4ec276568513e59cdc8793b2361cf414b2aa08ab2dc50b0cda1b4491294f49d3b4e94f5acd44f92f5353530d764fc7753daf0d)
(br 64
(k 7 16 0x135434428f64785a92650aed475b8bb25cd321d3e176a3a573f55d1b348fa07523c6727cfe1d4bb63d558d5950d2754b1313e31d4a87c9c1c47b4e90a27cb520d169f8a12761e10a47a7c836992145c90c95355db0c4b88f5d92a5094e23d266193e5b8c08d2ab27ca12dd0ad7)
(br 80 (k 7 14 0x11330ca51ae898a7984750647152ada30c6bc7d5b9c91b4aca34be93551394dd4faad945b86d208d20f4c30c22552cd431c7f5c5494d489d94aba925552b2a8fc94274b535eb2b285ad64d73497515461a76db4d) (br 52 (k 6 13 0xaf2549d2fcab8fe3691eab0d7425764295e45a1eb715647b1c44cc34256e42ad49aa4aa514d2ab7ac698d4e47a11663aac22e2697a7d0a3e8492151a154854a889c941b9f50913e7f43d3a529c4a7) (br 48 (k 7 18 0x27447eeab0ad2146871ec7f2548faaaca30e6a868954d50d12b4a51c8f18755434aa4ea94296aa92a9a7d12a3e93a46951495652754a61c246b8452bc8f15586496123e9092e91a1f44bd25848fa8d558bb5044857695c950f0d70f6ea4850f4ecd54a89) (br 44 (k 7 12 0x12735c8d30c61a745e92a4e9542f48553c95a42c3aaa6a2364a7d23e255565b9863e89d234b74dcc34be7a595692748d1f64b090b730e4a117222dc5d1ec4ad1349d2361a8eda53461db45b9142bc93429d4aa28c7b154854d455c94fa5945797e15e43a8c57a15562ed0b5b8ab59d873d84a24a7) (br 40 (k 7 14 0x27abcc7254534aa9d23416e92abc8730e7a125beaca851d4bb31eab090852f6aa4ea9a9a9f430d0a5a8a3ae2a4c941fd2743cbb4f93b4d0c3578e64e8fe5dcf4aa1686188a55b696d4d4fa47d650428ea24a8c9d95a6e28c7f9792b92cf61289) (br 36 (k 6 12 0xaca34b72f4c32144a85596f3d46c2461a4251c555a51f92aca86a6aa511a5b9860b6da1d56d2a9253e825ed75596f3d84875071b3f7515431b0a3eb2c943a8959d84a18cd54a89) (br 32 (k 7 12 0xaa128da9529a4e5654961232284a86ab28cea1f57a8513d84ab28d0fe3e91a23f755a4a0aa29298755434aaa50879d4392355e5f8848fa750ea7b1c42d235561f5351465d0b42d5463d915864256d1148d5b80f52f1fe8e8fae2b291f5c4ab250519d47f1f47a12cd54a89) (k 8 18 0x2ac1ec24650b47d212168fa45097a4b094f8fa5d2342e926228fa2be6a05249c94aa128ee4ea942a8853a8ba1672e8ca3d4345552824a687d0946d4a9121562bcc75e96e554291a12a51974751f485236122129e8fa2acaa128da952354dac93a28eb294725095350b465021baac2b487f43c494fe87aecd312647b1eaa869554a7111e2794a5f8c3156a5518a54256e4249f28cb54289d1274fc21ba8aab0ad222e7dc4d3b53eaaa8925b295186893a77759aa9414b89a76a5216aa92a9a7d0c39e8fa146a5aac24e23113d8489ea73094e8ea3e97a2722732b4be7a92c250a24a86a9ab6954a6a4a7d28e8faca10eab2bcb70ab2be56c39ec251239)))))))))))
(br 143
(k 8 16 0x13b4ad1b13b27d2345d2653bec58aac8c885a46aa9fca71967a58acc2d52653adc89a3609948abc6d9da3a93a2ee311659a12a588497ae39d9562129da24a77d84852f52cec28eaab6aca9ec261621d3b4bc5696a5991b0b2762ce1651d1d52a4c719f6bd12697a16b713944a7a132891fd5aab89a4ec713b8587b28ca12d5562acb5499135b9172d49da94af14f1d27b095eaec9d2125aa8292925ab8af5b8af53b6c519162bd274fd4355a76226af22d2743c426ae87a4ea36d897ad651aad1722e92cec4955a595355cb6cb15da462ed23599132148b4fd0f2bd235b8ab15692c8c89cec9daed8ed7)
(br 133
(k 8 18 0x2373b424a34f52d48d1316a89a9eb738c87a9e4d49d2d44ea0e4ba6c87a96761464bcb52f4ae122ac8b25d192aa9ecaca389afc4d85ac85194be2646cab848a6a7b0925e8cc4d7abb08752ae2a69514f47da832d4d521466765053f4f45567e9ec853b46416a5cd56a28ca1a9ecbe26292a3a94b2aaa5967a9bcb4b584b1c459378da1e849095d8bb4652b48e26db2cac294a0619fd55a5655855d4a55b55d4ec2750b3d9094753c5b69a55c84aba433b5466a56448a2c4294a51d4bb1ab2a314a42a6ab893d546aa244962155ac714ab2a6abb9689aa7a84aee9b94f0f08cae255d8d5944d47571555acfc2f54a41d6a9aaee5653cb89725093d575414b53255d9455a944fd21506bab2ad646c3)
(br 113
(br 99 (k 6 15 0x136ad2ecb32bca71514263a488ea9a92faa95a9926a3aa8484a342e53293176b71134dd2fa3ac6aa9274bd5a1872748d138e9135da94264a74291d4b54a476aabd) (k 8 18 0x4251d4ec92c4d2f0aba97551ad9d95a8616c735eca3aaebb52e769b84c8f6db21cb12942455748676932de362768e9471b2ed4b9785ca12bb22c294999dc6e2e1566d9fc97a8e3f99c7322c8ba5c55abca393afc8509128c9f5293a147551553527ab290a1d6aa9aa648eaaea55c91d28c53aba8bae5622ae48a94a324c9d27c4b9164753233ac57e0e2ab27cb119c8f5db4c558992cc9b8d8a52dd5510a47aba7d07f8eaae3e90a52a64a757846e5e95c4d1d1572751852d049922e4ca3b5522e856991729d76bd0b19288a2a8f29a94a2750a475394d52b3f842a6a5292327458a10ad90a3a284b195d542f499429624edd44ed9441d234ac454e89d4c9632507f8997e58a942964e95cd55e47483a2e58c956525aa54d576c3))
(br 93
(br 158
(k 6 13 0x48cd5654944524a459f67511a2c43c963552a858c948a1a8ab424eab2ab4559b658a54424312cd4f92aca4aa6a9d1ae13e754bcb1aa9662292b41d2f9aacab91134bc589231daa88a424a74aa32bd)
(br 163 (k 7 14 0x43d07226878b59d93b58a4c295092be7614a5ad2e2644d0969921425396bc5c1ed71528a32f2261ae561427123da69f13b8ea2625a48a94b58492b57af44ad0f20e87ced7145cbd52aca4648ecad6a1195562658a5aa5a0f3b18c96a9f179290752d3b9ab0c4be2643df6b7) (br 146 (k 0 0 0x0) (br 178 (k 2 3 0x8bcb535) (br 183 (k 6 9 0x9cc75192369fcb448563aaa3b2b2ea4a96b3b15535e56a1a7e5ba0f35272aaa6a8386dabf554d6568c8fb31d3b46e5b51) (br 188 (k 6 14 0xb5a882c54a6b97351aa91b86cbd174654d087ceea2aca9a4be8643d595367f1d1b6518bdaab0aa888a17e9131ca35291b4acb44feaa9daea5070b21) (br 193 (k 6 13 0x12b2769fa96a4a9a2add45054952e1495ad490a54474e25096a2f4db3a93b4bcb5c692f4ed63552568dcd48da0e27eafd554d95a6a5b8d72e50947535978a331e5b51) (br 198 (k 5 12 0x242588a5c4cd74ed093a92fa8d55a525e96a738514984a2e52909aaa837523a47656b5) (k 8 20 0x535350c345eea4d6ba4d4da30ca52456ab10a5ba96a4aa6a9d06d96d53eea89a975595a3286aba2273b50e3a9c8d2c74504b529d4a6b8718e9735597955968b1a972b46d2f2567da1b1d9ad444754a9a86da9ea727e52a1ed745cea574b558895295354e857da5aa96a4ea9b2b1a6aacbc8ecd52da8ed46d9ae8b9412ea5aed5122dd175897d5b4954b5954d53a4ac5ccbd392869fa731d5b42d65e8dd750d12b2d2be55a7735a8eac96a3a58539ba9415852a485194756a52d4116339aa94346d074ee6a17235d4a84cbd6d4351d20f354e42e6aa1275536a6a4ecac8ec646dcb6a3a12266989323c911b48d254bd2d445ce2228b536e4275d0886a928ea949dcd4952566d97eb544889b0cfb45d622d4954d53a4d507296accad1926aaacbc63cb6a397)))))))))
(br 88 (br 163 (k 8 18 0x2bc2d64e16b275bd632573f4588b52cfb4ed19878a54d450cac495358cced5e1f68998c5aa645aa1cbd51b0c26a4e96b272968b256af43d8643d66bf1631872751a7e57b5c93a46a49267d95f534752f546978b34655b2fd2f1d4bd1589cc9d3744d233ed2f1a8b92fcbd1f89f1726197aa324879524fb4bc6193e5ea8ca645c752be3aa8cbd2e93b4dd1748d2f1865ea8cce9f893cd55525e8ba464f9d48e923254c9135660ed3) (br 173 (k 5 10 0x165272acd55352545b9664d4a56197a5f9161725e9d436abb35295a64e8db2dc48e3a95b0d6b51) (k 8 20 0x13f2470f52c295862557a699236bd44ca9565ee85170b54cb2a558955e8939ae83daca1ab2fb574d625e909591ad544519535255259e8fb2d55d32a5e9fc4e5a62749722e7ea5a1f3d2beac3291d9292a2766513b265865ead495296a2932ae51a42aea1e2bc8b34cbaa8c3a92bbd26a5e92a6d2375da896aa70bd3ed592fcea32851b0cb72fe6a2752a928af11d5aaaa52b0c5998689afc295465b95ed70ea52b4ea39715d4756aaa8c3529259ee34ac923878c390a9643cb52ba20e93cad1d9aaaa52b0c4a8bf5aaf45b9666192ed723a4beaad3a8e0c5754a23ac32fd6a35d2a1a72f46d37aa8d32f4bf0a89543d5d63a97d54452545fa3b259ede4486aa228ca9a8d74a91d929132ac26b1d4e52b5aaaa52b0c264955555e61af45195e5bb5c9aaaa52b4ea36f05ad0e4e9ba6a9c89faea87c75234967b65))) (k 7 17 0x17e226959f647abc8b212a3928beacb255b6ea24a87c245793669428a39ab0c55d0f61acc5b50956586b713561ae45b55e519565992b5cab2d3084a1555495865f96e112d327eb298f2341d0f0b584246a16ea9aaab2b5c92a25687b0c4d48561b4d3a2bc42b0c95ae57a2b697a2ed32cc7b22c939a65aa1e45c8c2bca3618bf69cac5196a459a68798efba3a36a7)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x10011004800000000000000000000000000, 0x1c4809480000000000000000000000000) :=
(br 98
(br 121 (k 7 17 0x2ecf44f8554da1287b592947d60491db5253fac44fafc18926429422343ba94abaf87f1f89e4cd1e30d253ec8b4f9338f844b0d255fa8d4f11a4a869a4eab255025f94a11a8b27cb724ca35c83f8ce51d3427c8f28e673d58b3495a6a8ca4a8b95117e2792a45ded8d24aa35a557a38ba90b2b45d23465354971212b504ff3f34d6340caaa9a9ea473923eb1ec5271636955caaaf) (br 135 (k 6 15 0x48c4393d91a2eb10af23e468b9f61c4adbed03aaaca9aa944bd337d9969197eb711e6583e8e25294263165095185894aa33f90a0c643a8cbf2dca5458a5485768b9212c5cac3) (br 129 (k 7 15 0x24a9dc8d171214492a5083dabc7325c8f588b1518a322d725397e9f0b929d3e13f3d91a2e8d13b45d725397e4ed1758a4c47a7e5f8a32c676168892c4851c47e2ca8921416946a1b882d5b5591f4691c4a12169a0faa329cb9288b18bb0c2fca3959399081ed964a4945f99a9f07a1299a9314612b0e6aa5) (br 125 (k 8 17 0x11328c2be42bb25e4bd5b4f642d30ed90b1c3b525555352da66cf6436324629f5b5bc66cf643570ab5793ea78af91a6a898cd56444d39abd553597d44af89e3f849626acd1d074f923a79a53b4d397cccb282be5e92adc9790e92aacc39e92b44eab091565798624257e664598eab30c9f0c7ba9414e50d2aa94a8acaaf334e227c8d04f27d2e349166395e44aaca1102a72e4c34296218eab2ecaf15eb130d973f) (br 139 (k 7 14 0x9faec8534c95abc36c252713f5d9369598669ade84a4e7f127699ca48d2726cab57976b188d84e3489a4684a4ec704e57755494ed89936619255355519d0769a4721272b0a82a48954bd49584b14653986823d565d96f13156538fe5b976cd2c69b33) (br 143 (k 6 11 0x13315f6b57d3b4bc4953351c8c48d565896ecb2664cd23559434cd6ebb1574fd3d49e8208716d564fcf4e5849514e53d594e59996d2ae57a7f3d554506db2176858cf64b13) (k 8 18 0x27a72a1a9accc2c4a399c9539147495a6658b727cab99c84a3842b2ac33367ab69caa68b6cf5da5053917f596e62de6eadd34afdf455d8655ad6afa773d0168aa52d451232a7215595a6c36664fc535579fd1d3b29b33142468c25890234869236133d2ca3496284afe4a5956b13b9e94a72ccd258cc4ca1909699390638da89214951a4a184a825c53f696673d1335c67ab4a832528292c36272f25e14abf27ca8bb525ab93d4961230d095042ae7aaacbe72156cb19d2f55c8530e7e2ad5f9985593f4128f2502dcf52555c243f8bbaba7eed09e429a64597e3793ec313f3383a9f2b26628d8625699aacc36988b4bcb70b79fa82af96f2e75f2dd8399a5eab16f2fd56a9b1eca8bf1ff06a38a2c389c9c768c39ea1a9294118e93a668c863db672ed48461a7234e673d2830d4960f23)))))))
(br 88
(br 143 (k 6 10 0x2dc5b97edb126596465bb2c43aec2ed333f925468bb5b92593c4c4cd9655977071192dd5e93a664b946294991f59af31769096e272bb2ccf33fa7e8ca6717) (br 153 (k 8 19 0x36c7441146b912746586535965ca44970791bc91a6abe185e68bb34489a626cd35d8a3a457226d431073ed1345f4ad349ca1a5aacd459a751e68b9320362796c66cdcea5985420ab24b99a48841922cd2e4bb3a894172754897635081668825c9124c893b34bb2e4d345cea45185a8a7244d511365dc648ca267da73c514f8ca1a7de5521ae9195444df4ae2d665a565395452d4ec96f163a2cc4ba6caf8eabb56cafbeecaa513644cfe599869391348cfb41cb75d8ab4b4bb2cca1a4ec34b897d8c97cb5464bd3b16f134ad2748c2dd3b4767e9389e4f8fef325e3fc1da7252a6a8a9ea6a92a187f2ec87a8c96a3ca6a644caddf695a4e4fd2d81866a5b4d4860f3526e8991345d765988f44cab4ed2345d0f264a36191748d07699255bb949a8ad4d48f32d7672a4e5b92e95) (br 118 (k 8 18 0x1514e58d4351d4b41561e1f65597a5a156561fcb74be0e4ae2e475174ae265746d43caf1a92d45c8b550b73695a5555d4352d1f54a17657a946b952a286aaad2aba96e1441c4b56e4fbed4b7509f3c9224489a40d94b49bd4888d1174a2449736aea48d179686d4ad235d52d41eae4f5179091345e4f25087d95465952e595274ad2345da625e95a468bb4c9728d2727b2d9299455c6d4697e4d91741d6e44d174852d2bcfe11d2a8da57aecb387a4e2ecb34b89b49d2295) (br 163 (k 8 15 0x32c7b19a5ca644f8ad24e9a4ad0ea714f5766a4a9f428c999a9ca52b0c57555394954c869a4ee5594a5618d32dca196f21256b2c9e4b1309ca9eaccb55d5d54a44d2349eca1a65bc9e4a27ea1caeaa4abcc256972eca36192fb593b4b521928972ee9f070c32deae25f2d55d3969935535394b57634ea6a772d44d2b48e0634d5f4d67efb0fb50c791b47f25a90a4e7b41cf32dda634d651d54d255753960616f2d4e53f5a469c85764ed270f65bb4c5cc0cf34ad5f17) (k 8 18 0x4ad434fd13242a6c1d0f0eaa6956fb27e87a5a95c5c55a2ec321ab2b0aaa8bcb34b772a6a4a90fae90343cf319a7da789a8aaaa94a9739452aec47555394a58791ea36192312d48e6ea18a548c9f95c0d0d3cd4e4754d25a8ea7365096aecaf2ad54a792660d4f9787d8e99541d2f4ee5b3507557cab5d92e957dd441725fa64a7879e6838a89a63b4b5f644c5ee7e83a1f234dd392bb1927e51af68395f9195f53cfb9bcb6ca09119cbfba9d46a50d2343d134648a3ecaa564b90917d972544b734c9161956aa2a70f56d43232aeced37187214ad2f27e90c1c97a564bd3f49921c2a86fb9a93f1b5b155ca695ea7c852d17b9fa5a286420553ac874255e92b92fa41d7715d9fa4313bc8a7cfe929106d2f77555e7f1d9284d55e24cab5d92d2bd6efb16ea72652b3d)))))
(br 118
(br 92 (k 7 15 0x5245354945e32526865bcfc50cb79fd5d2d14189a2f272325ba4e22651916ab4acbb36c91a5651c3cfb3a84f956752add445d0f1b65595686b687f43ea25bd544895a25aa329c6d264972b48ba44ca1a8369948aaad944393347d0f3ed2e2ecfe6391603f8c4e2328fb512470f3ec7dcb546a5) (br 80 (k 6 13 0x294ab36e86b691d245251b51a2953644cfb69aed27096aed2a5290a3ed5e14afb69adc4da4e5b9a626d2741e4abaaaa44cab52b0c2451d4b64a2452db2aaa44c2f4aa5644e462263e2de0ecb) (br 76 (k 5 8 0x495550d475254226a334d6e5698e14693c4d0743d7ea5) (br 74 (k 6 20 0x2942768b9c591526ea9688992e999c4aa3a975154af2483ed13ba9c4552432d3087134902488aaa7a2c954912055a36aec5dacc226bb25caf0954a15abb2aa5a6dafc2d3552ab7acb) (br 72 (k 6 11 0x24a1e994b4a82550c3b2b0a59a1257a141b74326cab5501e4a3a191afb2ccd36392144d2343cfb41c1568646adabca32ad28d763ec51c1d132323f9a7711f6a7aad86a5) (k 8 24 0x1c4b70f28eb032515d0f4ca1c4b742d940db5d98e71144aa1eabac69511e58d574eb550a8c750942a048e90e47d2d908c344d1f45d0f8c84518e51d8c5ba1d37a489309b24d765696e619e47f11343cfb5d97e9734c3f9264391ec727c21d766393e551a65ba14b3388bb31c418fea318e5b986850a77d92624c4d8a6519dc8b5d9a63ecaf44cd35b91744cd35f84f98d86792088329c7d1175d98e4f91343d667124843a92771947d15124d4326c7f5d9a65b8fb18cab61890aecc323cbf63849c4d6671308bb25c850bf2ecc33d90a5b9e4d23ec3ed1797a2690aecd31468f98e87acc5d9668989f45da6bf22644d0f3ee762fd56c340a945baaab2855a8c7db1cd305796f1769a1ebf13b5192748da655b0d4a891594bc57cfb45e5e43a262044918546bb34caf116b72cd4a8d))))))
(br 93
(br 82 (br 168 (k 6 13 0x12f5d4815e460d712ad3b4d65eacccc8b30c48d392ab2f4ac8ba08b75950d9983895a5bcfc7f61c4c4ae82a991653a6649a4661c0cac97f0f) (k 8 18 0x9ac853f43c55e0e6c4c74862e8991730c2eb22a7d1e061c4a19c851cc27128434ce256a449a06138973210fb389428bce70687e845197e90a2655d2125e95bec5197e8cc0c9cc4f42878adce472c84ad98f3f43f6a5ed8758d5715e5fc0c8ba4681cfd0fc1a24a3a7656e72ab92b494fb9688d26e0644c4be8ed32349b2dc9a25ad326cea87e3492a328ea5e9193f51df6485494650d4952f8b9233ee5a50d3f4ed23475134652581de49ca424acc345d2581a5e243474fd2b50e0e45c8bd1df64851989a1f6f20646543495398b8a3c95394662687d94a1a329a8932acc32be55becafc4d0323295a1a96c5ce230d3b5c55f45cba50d195951d4955a1570744c89a5a86c5d6e1f72f51a1f3324699a4a4fd3b4bd2b48486cce2e2669fd0c8d27e99ade264ce1f1f)) (k 8 15 0x1094cd6515b25394950a3509095c88b56c1c308de53c8c458a62352589c7cb2b0a2aaeaaaa4a4951a1c499a7e8f28e6afb24ab2a6646a3269c5c15b4f4cd234fe7a2b491336322668d4bc56973511427f4662628292ab4b92847b1fe3e4d55123495334ad4661edb51c568ad205752a890ab4db72a6a1428bc95514d51a2b5355d56544896956892346d1e472a044cd719e9565390f47d132ac8d41cc28ba852a06138a5443d331150945d2a810f240b9442479409caad66adc9e8a12a8a12045522aca27a1c84a2aa845094691929ca11495a5a8ba4a5511989b955ac3))
(br 143
(br 83 (k 4 9 0x13318d27235725296ef31970f) (br 68 (k 6 15 0xf343cdb15a21f6b575414cc7d4254623455595554d55e11af327ca310a9aaad2eb928422e262864c942b691a93c4d07558b92ac4cab5b6c71b614b1343cf336ca151adc23a9f42499568ad5596ecb) (br 58 (k 6 10 0x3cc79ab51336c2bc79a2687a8d26b91464b95eab13f79a2e899b687a4ebf0db1fc8d4d526c709f21e7e51a668798e6d86694646a32ad31d26cb) (br 53 (k 6 12 0x226ad2fd2b3cd0738d442e4b32fde68bc642cde683cd45195eb716643a2e2ce46958bf7993331ca32ccb743cf3659133cdb67f) (k 8 16 0xad31d7341cbf4d4b74643d9966d9fc3ccf62dd96559b6431354c9555694a226a53c9722aaad0c749a9424d3284ae4529e44a15a3ca4c66a6442ae4812769591655a1ea521d4423686a889f48cdb3f93328d6e4fd5715a5196e5cccde6092ae526f32dccb2ae0e4ed23146b7878bf2ad3514657adc56c6459a462bcb765a566d9fc873d08ba4a931e55a2b522495654d57224d654f5423908ba9566659b632c72b34b910aaaa4b3d2aa529cb51286529544c98e529425c9fc8d464799965998e87cd42e49943d9a50add264d18e5f97259850a1ecb5b8c72fcb96d94a4cce516e8b28caf11ac71965f98f072868cc5c65c3d265703fa4f1327ef32ad7e5b84090e9517e99244a50e29e8fe4696e20b524cde62de1e8ba4d9a24d272dd4261)))))
(br 153 (br 68 (k 5 9 0xa714e61aac52926ad12624e6a27caa28669a4d0a29d4ab915acb1429a95a52adc95) (br 63 (k 6 11 0x264911464ba2eb934c87b2c4d59a7290f51adc8bb0cc70a231a2eb313e619b636d472949f2ddf6879218b9e6a7) (br 58 (k 6 11 0x1325094aa714a5593246a3226d1949942ad34c79a1e8b9564f94a244c711ed313e97a1ea349ae429d562648d24d5acb) (br 53 (k 6 11 0xb7244c72cc43d0a2a8d392a6ab90996197266966a50e21c92fa98aa464b331a72469365bab49ba562dc9f32cc77d9b621259a6571536064352b8b837ae4ad30c9f32de6a7) (k 8 20 0x28cdb27e8793e5b9a68ca4c5c90225c4cb3461a947920442ae52629497a1e71204b921d4479a068785697365114a14985095b8508a93ca8aa3cd031192dcd35c94293928094daa1142933366a15aa74d4a12ccb74a869a142445d2655a5c94293094351a6451549fa5e40d4f251433516e9521cf45192e4994228535468ad4889729c9123535668878b792a4c46526cae35510cb65142a8acb355c8e42ac2349b37ab45f2dede186ad2e4b79f8a53953545e5e2e4a5878cd17266d953525f25394a55393427ca35c8ab2dd653954232ccd2dd5a4a83cd454a59828d6e5598efb24661c3c51a9ef32424ac5d4e570a36188cc4d2345ca7559666596e29c5994ea54c92a2dca511753902c72cd9a61))))) (k 7 15 0x12b0752258d95a33030a55c93e6598e6196efb14f619965bbcca9a7e1869a96e66cddf61f69fc0e8e2aedb51e8640e562de5e5b4b7232b6c0e461f645adc9ab0e1e0b99bc0d2b29f2379cf49f89ecb4a59b8cd2bc4fd4fa3c0cdb958b9978b92b565254a591a4e2e4a579a1f51)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_3 : ClosedState 0 238 (0x10011004008000000000000000000000000, 0x1c4809c80000000000000000000000000) :=
(br 98
(br 64 (k 6 12 0x32d565ba6c4390a1ca41aad3621c855097e5a96610ebb20c9f5bc4cba86225e8fa4b7589a4ed2897a275549cb4a9293c94aaa513e499275588fbee6a3ee7a2ac932fdcacd) (br 92 (k 7 17 0x51d6d28f4d43c97a3f5507f1548b1b4e2479130e320ca67d8de195167106d849f645a8c8f31a129ed121ec3aa3d6a23d1a9f16a4392f1ac874697aed06724a1d66a49ba8325550d4d44a5556d3b50d2a8124ea2ea8c651ea9441883aa89abed3e85a1e9f91328ccd43e0eb7) (br 80 (k 7 14 0xa7aaeaaad245e9a22cfb2d45aa6eb3131376d045cf499adb4d899a49296a52c89bed0fa7a1c4d90f2709e69aaeb696e46956af0ab20e8fa1687cbc97cdc4bcce7aaa887146ab2de4b0924ab6aca86a6aa5) (k 8 19 0x34adc10e615d9064faaced06229e8fa43555943ec63254d6ea0fe1951e46dd49210f5543535128a891390d54b0ad2aac950d2a8fb40d9aa507da9f554354abd0b3a1e262acaa04f21d3e35926478a2555787d916af34850672ab40c9366a1427cab23caaa385792e51a4cab0aa1beda3490e9f9d8b721e4e5b4930659d4395b4bb39556550cb1c556690579765f9d451175bd0bba91fcaa32ada1f6af348fb43a7e264bc4f4d243afca327adaa8e46abc8990e4f65e3d97e2bd2751aac8f92f42e7a92adc97a7aed848fb53c4d676318af22e2e43a7c22775094ce4d47b391da9a8a7a13555947dcd6ea6771ad287d8fcba8a445d1c62524a7aa290a2684d550d2a9d49292589a6a40cfba7a12bb20691a167dc3d4a89))))
(br 83
(k 8 20 0x853db6c9f11942942bd10a8d1a61d6425fa945e9422e56d9e8a1d64d35b535908af5190b4cd0348db6c31726184db0cf25f8af30d3f47db74f1ca3a8209d585114853951a1d54a5b54f25a8fa42a68852367aa7adb7926ab6d249ec65221ca3291a912c8b6a44a52d4c20b29126a478ca4294a8d2d4d240d2347d1743cdb2ea0e9ca42a6a8c9514f5363953546d8c9aa7b6d4c90b2168f9f6db1655d535b1ada995cb349ea5aa693345d23146a1336ca28cdb45eaa544aecbcbf132cd528e37296a41d0328ed392c2497a6e6da421daa3a7aabcdc6dcccab7d9514d63e26a50d359ea4b2f819435acfb87a7f1d2068ba1e8f8bcac25091f0747d0d85a8e41d17698c321b0b7188c8ad285c7034342b4e528e6f0b47db727)
(br 93
(br 82 (k 7 20 0x212929171f4cc4ecb98fcbc38c9b9d8a1acaea2249b519834d6963b57ea7a424ecbf484a35c99a28d87071094ed0d4b666919864bcbf71c5c285259989b1554bd258b97ab7465c7131193b5339d98691a430f0b522e7666a2661c2c2fce322e859269ba1883a272f1c699c5d0f51cd645d0f5984d60e89ccce342d4303099c4d09334e24854b217133355a17a4d1849b3b4895b91f43d46fb) (k 8 20 0x12d44d174d586c2aea55494e511689ada8ba5e9aaca72a4a9b4244d9d48ea322acc31b47118655a84aa4daca30dca3aab48e936495429aa3426d6d42c8d495354f9265592528d861443b51f3ed5661c94355955a911da6d9865987b5593e23d0930d5a24c754d8409da6dab44fa3ccb488b7206c336d42b524a26a550d49a8b63f8d27509b1fceaa10e23591e928aa9aa3450ad53e20e9f49891234ad2d49311aa128db6242b52868cc9487a0f3561ae41f735468754895a15a75b28a6a6a30a0423c611d4cb9f916915a84693f0736dcacd11d488f250897a7290c4c7dc745465a8bb0eaa228e321307728859da8c8f691122611b56abd))
(br 113
(br 94 (k 8 15 0x84250f4513b55a91122712649ea5a8e9f6b9085c4d2748942c0891285728e8792644cae50a2148d184712e4b723a9b284aa264cb75292b6a32a0a1a09b595863a1d65a5752d4351da89514776a245274752dba83ca7c752b5511872aa51793b44d165494888a245514284d3b47926d4a30826a4426c7f42c59569d445146a8a14124eaa55c89e8c2551d5424cd5430d223894d474c249d1dc698d2689395f4d474ea2956d4b48d2154d1462ea66a2e5) (br 92 (k 8 15 0x9f23a93a9a991139e861cf6ea4cd2149c93dd5958e88bade5a850da1e89f475323883d12e459b4995689f12626a652230c6927a994281c932851a88927a852288724c9f3ad9449d4f4746e424c353ca3c9c9eb5aa6c74c61874311a6dd7cd3b5897a4e6b6751f89c9426d5a49922508692650a1a65b88a4ca24ed9288727cd334a993ad5453ec6aa9869391f8ecd44c9461548ba388516e4ca8e618f40747a758e88511a2e8ca3110a712655a22e9dcbd132fc8725c8b28d3ea5) (br 86 (k 8 19 0x13759245132a296c747512d1e4a12263a11250c7559b28c33b48123522850619365d1446d21459244a12a861a24852048a4c8db26d43264eb55226618b2448891c4aa22c939e4892663a4f4bf28e1215ec30e2bca6523251224d95e21caf26d3e42d2745d8626d095b844e135122532e515d3c9223893250c712972723a8d2dc9d9330b448310872a83a168621a8ba7923485194aea5a7126481a89551863d9168917f6512d38d4499268c2acaaaa4b4924a7de44494aac68621e88a2690a892a2a0aca929c497a965fa0457a4497c5c3ca65da1fc71116a5c9c32a829b42ceaa5) (k 7 14 0x11d5b96647586851466d06f4f9d43c8c23494244887284421e4a11784497e635c484a82999873b21245a828717e5bc5dca2bc8723c51afca14f81fce2518f685afceaa516e598a8912e545c9f52a34234c35796623c14c7b23d0e3c946b32763da9642616bf30d4a9123ab696d34c651edb52049730c284c2128c344b94750e28ca454a99))))
(br 118 (k 8 17 0x57448844922caaa2fb40e3a8523a75154578cb45e12618819563b5510393a3e8b9b67d9038ec94598ad2bc84accc39b849c0cab42c51956c3838b317e59c2d1769896a1c752ac23d3f569673b276af0e224a3a348f35915e3cd3c42e761469da2461246e255b0df6a510334c43946fb52a644dd4f5551f879968b843c74c336c42e768ec85597d8b2cde064bc5d53cc3424bf83ad4488f20713aa46ea4c856954851e43892461264915289795e8ba3f3b30eaa2456abd216ba90baaaca9282965a8bd55652d42b32f476aa22aca32cf49ba2ea1a4f258188ea468f91d92a1c4b50f7523e8ea5a99d6492a3e87b6c8fa1ea37d85d30cfb07552a4aa32fe0eb9) (br 133 (br 58 (k 7 16 0x458fe9f21c9323496a94388ee5a9465288b27cb5294792655a2b51f2649f5c97e4dd1f4d50dc08ad294bfbbb34a49caa1aea86a7a264fb504e596a6a4b53d998fb32e3e90cec5770abaaca7289fa8e83aae9ba676525f759e8db282a8cbd3752eaa14134e7eaba86a5a8f55394a3cf6422833f27eabccd4706a278d337a6c4c15a5e9733d36e3e97a464de5b0929aa490f3966e8fa6a58d47869374265b27) (br 68 (k 6 10 0x2adf669a06a51f6b6a0e9bb0c2b49f24676b90552156d2955a15649ad4c1a9465488b6d4521535cb1313f4ed3d8fa46978652965b0909b2fd4941e9a8f9079a93796a1b27) (br 73 (k 6 16 0x4862666a12cb1ec995a9353290a2fcb352a44429645aaa228535214a5b2a7a9f1b684a3e65c3c44d1f659a625f135660ee5) (br 48 (k 6 14 0xb54245ad1c65d8c13f90a7a9da6e97c4d2261a13552aa5908b5091e599362a290a9b1330d0949cfee514b0f) (br 43 (k 6 14 0xe521ab50b5295229a889a1291aa8b25555a44d1947dca879194d7424d29aaca5a8ca468f90d4b64e9ad942c8b52955a4beaa2049972a1f512765c50fb29954bd3b5dd59426aa334a15de6b3d) (k 8 17 0x468caad2f5352e4b5294791ca9a96a9911a5c8b23c884b2cbf4c891294a11e455a5c851195362693ab2849feca250f63c92e4255949cfe234b5294790a57293e99206a2431591c4b95689998684ab48d2f4a1728899f68ca434d2332d4350a28441e4e8ca434d122328da349435d1230d5a92d46521d08569024291a5e942e5119a6a1aaead71a9a83890a2a9caad2f4b92d6a2390fe9d835ab5092e49911f55869c4cfe85b287f4251f10d2f17321aa87f9acf42aa9eaf45aaacc3488b218655d94a555450ad55a49cb730ca58788b1bcb530d09684529576515a5297a5ad45ca1222d55a4854d72c4cb927ec31cb0905ec1dcaa3c9cfe4d)))))) (k 8 20 0x1725bada46a4e890b544d4492cf4391255696a4313246aa2939346695c61306328fe6b2a2939d4555254f432c756e292a0c9551468b99a9394cd3d69589246a9a675f2356d2ab514d4fe10ea52d4cd1953d0674d4ab2454a89308ce8ca8eadd51173351595bc51a98ab89a667f3585c933af9fc8d0ff353abec3f93948d374956f17050d4d734cdb651a4665c3c2e45c99a7f7d8ab49d462127f65c1c2ae464845e942a192f5bc4d232ac8c92fa8a6b0332e662849f30cb955d3743c4ca1299850d0d6d236271f40db641da693)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_4 : ClosedState 0 238 (0x10011004000000000000000000000000000, 0x1c4809c88000000000000000000000000) :=
(br 101
(br 131 (br 132 (k 7 14 0x12d48ca743d1f2ece315348e3e5ee66769c6b71562831f4dd2d5bdb4496aa2dce316a5bbb493508fa9b0a49133d3954d5555a5356b5117ad32eab4acaaaab29c8bb2bcb72ad122acea5e93d5544b9464996e55a252a555255a8fa15e5b9873d5945bd5430e7a272b4caeaaa11f4e2c5) (br 102 (k 7 15 0xab5b55909ec4d593f84aadcb599ac63094669c2c266ab28cb52fcd3859d42daab489865a8e54d56d4ca9c53a767da9e4cd1fb288a2a91f23f4f4ee6a485355d5654356ab112a409362055a5a8af588e5254a74faec21c51e7a9aa3481266bca6a7d588815a8b54a8d22aca330ce2c5) (k 8 18 0x16abb0dea325d0f2fc5da7c5895a3c8a11c495604aa54472b14b53e9193492211f5ad2ca9cfc5898a5dc3e764853b28e9dac4991ca9dab6da16cb124458c849bc3cb50b53e919d8a5b3bb18d32dc2c4eb75048d3d62955945bab4e50b109469234a13969ec5acabc1db4d51d6f9fa962b4b5a8848bb541264a19e83b67eaecf4aa9553e882baa7aacd465e29a9ecdcc58c834aa73f0919fa82ed0fa489a651ac6c6d1ce30d2519233d57497c0e4a4f45b455cf8fac696b51918aaa9b470a6ad67e4fca334e830b574aa98b3d9089096b5d9c8911a47d1ccb799c4c489164baaa4664a2bca359445946b15b66a28443a76559425ea5c4490f58942a36289fa06875dd3b53d0f2dcaf2fd6ac3))) (br 135 (k 8 14 0x972764dd472dd624f53bac9765b52b6294eaf29290a327288cad4e5162348e2c5a6ada2bd632d48fa76b1162798d238b166a42cdb14f9aab29cc7d23b289fccca7264538b14c9f7751329989fd8d6d53cd48f8ca9ca6e9aa67651f69994ec59eb34859f64d48916eb129cc58c89fa770b18a316ab3d9082d4992f52e4fc2d332c499a7aaca9e5691b0c538a74ccc39e8a761d67a194b4f53b4d6322b6aac7c8ccce6e2d446a44cd2bc57adcc37d89ea9cbb50d19818a896eb116f1f6dc745b926b59752d4c55765e9d98626e8dd5427ebe5bab29da6e998bd5d4c597cf54d8590b47db709) (br 143 (k 8 18 0x14e57a9ecd0a8a9cbf2dd6a66c253b14b43859a474f5791d29d2215aaf9d87f16a57adc92b161211d568cab713256a9d9afb0b750e7e8da660fe4698a234c59babc8f51c972964e63699addf7130c547546849223fa665d8db48c58d1b13b26d7a4687091a1e965716343a362bddca5ac68dcdc27e969093b8dd1d5e13e4c956af4b8bd5f9090735dc4c5a47f48535b6872a0abd6ee316ea38af53d3b44ede2dc910b6c696a48abca7b1913564cd9089ba8e4b99a7f2ec9f235353145a9165d93d668652f63ab718962a6aa392e5056eaf9f860c8b2ed415b92e95b3453a453b99bcc5ed931ccbb0bbaaaba9ec267e424bbb78b7b18bf5bd46485352fcaa9daaea6e97c26362ec5da7e760ce58976558bb4fcfc21c73334bb9fadc9bdbd6328e270b) (br 95 (k 8 17 0x2369d976819a70b11327e165da5c4d6168dadc85a9c8193b8d90940ca334d1b85cdc8189fcb5131434f67f2b4d61777216426061b7374ee3642d2125c71a173789dbc799c69d90928cd34ed354861626f0b8dd9c336065195e42e36276b13b4a72269daca84c2e7f5f0a73ce7a7685567f2b4d52146e165d8af1f5c74f13f34d627694e71a364fd4f1214667e51c4e17470d32ee26539137199a286a8a7b1d5644392e9bc4d093360644d092d5554d6172f) (k 8 16 0xb115151d621db3725d474f85abb53255c0c55c6c7692e53a7aadb6c44c9555535589564d4b1245322c4ab6295156b8c0ff514d4d3589514ecd37689cac4ab20c9f6288725ca75dbec99a96227335ed4b46d1e23d633791b34c7f426de25cd34f869c4cc522691b8d5e23a5791b4ce262d4c584becdb0abaca270b38e5e10e21e6e48cb557bec89b6c97a46e33cebe057aed1b97a66fb2969998a5dc4c97b8c8d91b5565f0b3ce9e236859a64fb3444d9a71cbc7da5e71c744b916c314f44d237196a79abe8e226db2b2848e55549f34e6f0b2268ebce7eb7)))))
(br 105
(br 131 (br 132 (k 6 14 0x2de8e30e66a70a3dedb10c645e35510c645a4533528c35c8a52e59a5eaec25f3d49492d55564954a5eb144197215ea52e5764f58ae3) (br 147 (k 6 13 0x28d6921a146539625295ef3396ca396b6c525e435359593f27ec7a3ca757d2d798b772c2c729229cb8c3cd2e5b8f33951e3cc91cfafe4965f33) (br 137 (k 7 16 0xbd274b133425d564d93a509465c8b95e851d554ac513322d255296245d2f116509fd563b8cebb06f1dc999fb0c1ca669e8a52f58a6693a315865c8ab234bd5da3c51d51588ab294c313cbd3958a30d175d8872adc6af0c561abe97a2e85976bf099c2d062948f49576b7) (br 102 (k 8 17 0x16efb2655d45c5d98a21ca7589564ca6c2ed1ebfa7e29cc55fb0c5da8e9e8b11a4b962abc5358a4e6ea529ca5d65a9e92db292d484afcad2345edbb325a6289cb15659ea1a4f4e522ec5b6ea429cb1635854354aba90d62896a2ef32eeca1f5ca2ed0b4f491a2ec5b6e7c6297641922315754b4a543656b88b129469574917292d4f535b6e54528a5468a72ecc5618a7588e52ed6e2ec90c2d3d2468bb16db8b16f4866ab29194b6a2628752c533594c5ace043154a4688b946a7588e55b9475450b4f48bb16db77266c68992debe2e4bb13290a9c90ade7e264b7979575a4a34855f63) (k 7 12 0x6c58d4cc9e94a58a42539392ed6f3f0c5a3acaa88915b67aaf0fb5055d15465ba8b72aeca4f5654358a175a3a565dcb55d2f54a48caa94a4294e5bcfc5d8a596a4690a3c42cbd52aaa62afd8631565214544bd528b16289142b0d5f59))))) (br 139 (k 8 17 0x4fe2666a127f24a9fa735714e6d1133ed3e578a5274b95f925465435b9e624a72aaa9c9193d8bb5bc4c4fbec57c0d620da908af2849faa90b133ecf362959335274254f472421769797e5bce49bc862629cb72fd2f93896a429f4bc55c9152966629724e9262cd7a4f9254cafe762dcb32e44b52b52932bf31612e31c627e95a8ea1c955957493a869ba574d27e9bc86262ecb31f6af4fc898bd38932bf9d9374ad1384bb45754d3953e3fa1209ba7c6f4fc7f629cb4d29a90bb425c672654a72d745d8c5a6ac2ae8c59cc362609ca335d4354b133956e5392b16ecd49de733) (br 95 (k 8 17 0x49c932dd2f0e327e764f4ed6196e256bdabb51424b746e5e256b4d2d0946d394848dcbe8e14a5eb145293a5e95eed13ebb2c476a64b79f94728e97b1495bb497b8e4f130bb3b472cde2693b6c4b53e5652f44eaa5d92d9593b5650944c4253d89cbe8e9092f5ad1b14a8f264b79f891484424c551a432b24295a934793c2c4baee46d43272489ca8f9b94e23d4321266cbece2452124b37af89f57cdb54c5e99a5c93a47cbeae5dca71c653a1658cdca61c676963372e9215a49123c629c65d9725994e58d5cce5a47f55cc33351347532256ed31421e76e34849142e4e17a5c93a47d5d6924485a7a999fc0c6289ba4ac54f418ac39babea0abb0b2ed479d92b4846194e90cdeb22ed3729e3af3) (k 8 17 0x143a39da62a5e47c0c4fa7e479469593f4bca323e1b0b146147372ad5f85a8e5898af3172e31472aa9eabb5118aa0ce476c26261da5d98b13426366d9135dd1d257695ec718b15e97691486062c44294a62af413dc68717a7b1c67690925d8a5da7cdb7d89285b28d21629c651ddb1312371c6c76966db12290c0e4e79abc1da9ebecdb8e86d93b134f84fbedc6918a54d5558d8e372935294e555616173593351d7984754a5797244a12fb48d632130b18f27d1b8ea16b1b8c4e5754754a4e6aa92c4e5e13e97bed2311d52aaa46cbb97c4c7291e4fa5f0b3ce8e169cda66aca865566f1326f0b3ce7e0e58db8c4193e9cc4c27d3f9bc2c4ce6ea1bce4eb7))))
(br 109
(br 97 (k 8 14 0x1da999c71b15e51bec47aaa4fc2c4b91657c4c9f95e81a5671a364b5214ad3585afc44d6e3d93e2e889adc85afcaf1685d2fc8127c363b4e315e5bc4c5fc0d0b3192517f0b4cc72a4a5cb8ca22565fc2c5fa4ae31c68993f334c82866a91b8c76c4d030ad4352b5fc2d0e40d3327e772713b5352b9aa46b29194754d4f4992333b5893f58c28d2e5fcac9fa572146c95c8c2fe9a9aa96a4c9e162325366eaead49b9f69ed948dd55da53d6712e47cdd2b999770f) (br 93 (k 7 12 0x26b5725ca70b5c392bbba5e5393526b2fabafc16aab5c62671a1631adc3cd354fa362e4ab27445a7d0e237775788f5648722691474cd28292abeae24a2d44943c4ca0a4aaf143091411e5574aa6a5ab356e23709564cd2bd1d11b5656d5ca3af353c7ca7ab659909334af958a33cc5aa1d578f8978c8af4256f0f) (br 95 (k 8 12 0x2bc972444895e7b14ef32dc27caf2ace22771f4dc9b43de64948726cf344d6e9d0fa4b9165b53b44c21eaf9aa267d4e89aa746548a129923a1553a1c51942d222644cc9d1957ab449cb7ab85bd5f1a24a4226a9d4261e0b2754d455274fe2b49d4583f93675614552164dd548ea4e85cd522b923a3e89329c89a64ad15ea1a323fa361fe26f3109474e6b78f8b316695c3d1f40dda53c7b2072742456a5693c4e16b5) (k 8 13 0x5aac52f56c89cf47f236a72264f91397c2c48d1b42ca79bcfc40d4e63451cac53c351385c9c4795a1fc8d798a38589ac6d2728c4cde67da327f1329a96ab115b0b5b93f2ba95a1a9ac6cfb53c7c97a4e3cd1b13aaea374f4acad4663e23f1b40d4e11956c7c4aa6b2f9eabc4ac3ed3353e6ab2cf53a4dd194ac24c679a8cab2cf5622ae9b90eb32e4ad24e46a7c47458d3e6a8ca4eaf1f635a129996a4c89958ade3e27ab326a90a7a9f23e9eade170f))))
(br 113
(br 97 (k 8 15 0xfe3991e8725d2111eb124a18c8f43ab2359622a691ce5255042b47948d1c76cde2629a92c4c92bcd3590abc29ebfa747314b44d3a7f23e4ea39571fc8da172727d2e0ef1b48d131138dc9d5e5dadca596b44d1d53cbda43474ec918d84bb148f5e50d1353150e1f96e5a55714a91a39359dc6e4e13a48c6d4b79856a572785afc4389ba5e269094e2ec4cd62556424cd4789a5c84a9d1e1fc8b46cbe0febb2152707f2ec5f438b9244a19095728f278996297162a7a788caec314b74662690ccd3e4ac55a26ada567f27695a5c6290e1f91e84a2cb2a76938e55b98b1b5fc5c29f3327c5ad3b2ae668f4b8972451612f7b64d8755d3309b21c9eb729c4858a92a6a52a7c43a2e10e4f5b94f6f1194858a4664a9aa3d76226a7bcd392b453a441cc8b53de69ca3e4e4d492a6a5b162495a42ed8a93a6b2124eaaa455f07) (br 95 (br 139 (k 7 12 0xe2912dc55a26ada567f1720f631933279d8769332795ad69715a2e8e22c51e5e9328b2765593b2adca2e51618ac18773b5948b4bc0c4b50d938aacdd274ae12316771b0a5484e284896c25133f98a4b632bb) (k 8 18 0x42c46e76a1aa697177772dc42d162dd0b8d848a7c84c2e0626b3b57cdc4254b25e3e858b7476364ed5381d9c44e36a596e146bfced132771b2be6f5f137898b740d1b5de124ad133ce775714b57a365daee2bd2eab96e2dd533cd0b9bd3c4ed4f8d91b57862a3267d3b8596f4b2baa7a1289c6c5ba329ad5e3f472762469e2869ac0e3a53d3b8da162ec62a325bc6c9b8c662c0e272f14622d4b2363c91657ded57132914844ba8650e068dcec40c3b9da2645a97772763fd7c9dd4d0e4ed1b52c7b97895c7c81d7c728393154657ced2f27297c4d5615a9d394975b89719c7922d214ac5050952a8c9125aa6ab61727)) (br 93 (k 7 15 0x1392668cc1d1f2dc978a55b85bd3e3eaf13e479073b55f3b23e3ed335b94f1d2ae27299c4d094ee0e1075ca768494a9f2f68e44c55c251e14a43a7d2e1574f8de4397a41d56712aea3a36f323d5e46c27e3ea9c4c9e9da9291250c256e2264da7c8f1253891eaf226b79787996e9b0fe99a36a52428dae446cfe99c262ec5) (br 98 (k 8 18 0x25ce552c8b13b5c9338998922612a310eab85b4854b23c671dd572a890d2d2b55e8e55c8f4b8f34d636af113518aba073b58d1b51c92c4caba8f4f57cbc9d86728d5746d2357876a7a9aabe5f3711354d2f43a46226919ac97559e72708dabe9e2946f3b44f906a3ccd258985592f1f14657bed0b4cd2326f1b848834e4998a39295ef310947b02e593846d47a7a26af4cd2724ea33965eb713927c89a12e54b88b25c9f4e8558e649d5c3891e33ad25b33ec489f359fcb6ab25ca4f2157851d6d0b55e892949b24a9ba670912f272265794a93ac4a1052a7cafa389fb992eb9518579464ba7d2714699bcc92a6684b956f0702c6724ce56425ca975589d21252a5c8b4f87da5c7f4cd1b3956f17) (k 8 17 0x991728983eab246c7ca52e53e3fa3a12d83a951d47a4e44c8fc75275b84ac9d4ea31365c85c94aa34f96649d4e8ba2c899724f4fb55d690e24c9727f1693f98c9ea1aae9ca8d1469b1325cadc28d5789a5a8dc6476c865e2c44aa7a429ca8c91b4696ea32335715d4f4e24cab25c9398e9fc2e56e72c863e1329b2dd192e60e13276a149699586a3a950e24ca944cb964eaf1572351926d5e4b51947e6e0c2459334f504ed9388191651c9c51c4c771fc932e49b1729f12d4bd368ca4eaf839132e51b49e2e91)))))
(br 125
(br 97 (k 8 19 0x14f29c53d76338e63b8c68f2429f29aaaa7a2770b50e5a9a9635bd5b5664292cfca8a6a62c0c5bd1e24a90b14486c70b4d53ea309ecad2527b216293b9aabc4949f5da46578a7c6d6352c9f13ea323a4fabe6eb715113b9aaab3d5893d5d93d4edda3b451976ac99ab796228cb176866a12c59e9519aa5caca127f135296c6aca12a714683ad6a5a7c588c51fd595b67a5466aaf9594f1db372a7434fc51ec65da3a4daa33526b2b8d94d564a7cd53b13e9dcac2745d1551d244cd29a9dac66a42840db4cd2c48962cf45ab0a2f54a5b53d62bb6430f24a5aa92a189da6eaf29c90a7c4366e9193f4dd4392d958a2eca743ca0aaa92b1487d0e8f17) (br 93 (br 94 (k 6 10 0x2dc53cad234e25292258abc155753167a2de5aa6c245d4452567a99879284b52956e12a58a47514ad2d5783894a50a66b72ea99a363f1d) (k 8 20 0x8d294891a4a11123a94a509549d29635a5e79946b928eb2a7e8f88f90eb7146ab9e8559c4a32dd1b494b9aac2425e3e4952f5b9214e497d3c4395f976149b8bc4c2c4a58783c922871174ce9e25891a06419c4f32b4a343aacb12da103a7b1625e0d814256d245568f838909723faac314832cce256a94b1578ad23ca353862826b153a812b4b51465792e0aa710a43d408811543d52a546d08a5290208a8eaa2714a8da2aa344f50236836b14554695a2354a5a9043909ea052a5296a4911a29eb2a46149234cd2138cf52d4a84a90246ac6719a96a5109aa344ba058a479071052a5395a590c50951746862a75022342145c632f291a922ca052a11a7129d4a6a56a61045cf52d19d1d4a91a5289d294a6b15025a9a425e87a3e6313b5f23e4ebcd174a8ab8c28ba54ad2a94a7908355d4a5aac56ecd)) (k 6 17 0xc529c62abd1704d55ec5a788bb16268eadc1628f8791b1fc8eccd4b09746ca38fb1eb7abf572668fd1ca5d3c53e66a5c1d171358f9358da2e8ea670f5b84ce3e83add562dc931d4c52c55ecd)))
(br 121
(br 95 (br 142 (k 5 11 0x10f4f4bb29d371764e6ae4ad5b2acbb27b356243e9355ad44b79f85aa9f3b2ee1f1f) (br 137 (k 7 15 0x10b27b2b26cab3f82b2ac9b2bc5796c4333cfc57d1f45d214655f57092cf53b4e5219f89cb162e9ba174b23e9e84f6573f6293da59cc2569babb0b1414f6171f9f89dac51faba5c62a168fa8c28e6f18ab58fa0e18b394862e166a3d0c9ea6c5594ac592a32bb16e4da324e53b16b37629760feaed445aadc5ab163f1b) (k 8 17 0x11f465214ad3d08dc7d5751d3fa082ee8690a7e5bc7cc58b91f4e52b4856a25532cd26e839659e98a2c495a3290a0e87c2d3d2568cb16b2c349487917495765a8ab895976c54d67f1f4b49fa5b1b40c46636c3d1c8fa8f1727b0f5789589d8da2e57a1ec51378da1f472ae57a1f3d2869ea3695c2d861568793f859768dc7d3745d2b4b59b4f10b315575463642cc595a4a3150b2ed1928e9ec960e1355563628e9696c2c49546c59b88598a9ecd49bc6d394861e2a2a4a830b50c525515a84e9776d546ba5bd3f59e9f351418da72aea7f0d0c557d355797642cbb518b55cd553d4963f3b))) (br 97 (br 139 (k 6 10 0x45a324ae4ea1ac450e4a969368caec43d3f46e6e59519938b1282a1a4f1392853abd0795ab6c5095d3429e8683d752daca4f33) (k 8 17 0x16f2fea73f87f42d2f270b3d66662969994f3750d1944e4e8f0a3a17275b9774f089c2e4e21647cdc9b99890c9d4e5da7ca390b46c89aa29ed2d5b9bcfc232c589aa2b39475be565994eaf09d136bb2c52e29a96c2cc5938ee2748931421ccd1e53a973792725c4b97689a4f3f5b94e0a5316665dd6492ced1314d49666a8a17271254de2693a773f4792713349ce6276065da3c439bc244c52ed1e7705b5dadc5da9e9e26a9396f33116939464bc2c85a6689127668a52143e94a8951b14a793989a76bb2425da9d3e2c4b7ab6a3b1490aeca757c1c9da1652ca39a91b2baa5a6b4353e6614e8cb1408f29f069da9727a6a92137273366aaa93b5b5358cc2ca8927a6a3b339b89b90b654ec553157518b351771d0cd9a90b219e9334d499ad69daa3274860f0f)) (br 93 (k 7 15 0x13eb9439365b94a4ad3c16b3950cb9d053d8f89e96b23838bdad21ccfcafd0451e82a1c5d1f92c4c21d3e4d94a57a1f3b1773b8999228b1146116252ad60e4ccb5056ccd5dabada5a916254ada0c7d6e0c256d050722d5e47c314b31de3f3946d4d4848fa1b3309b57eb6a79672d8b93341cb545e1ecd0714a93d3c9624649ca42a1a829ec7c506429ea33078984d94b072bc57c3e7625cb729eaf29e3abd) (k 8 19 0x12743c5ca9c1fe3e93abd1721e5390f49d5ec503f956ada36af2e63e294b98594e28c27aab52d1b26e9eaf0e5a596a5794dac9625b48f2952a51c9c45a2e2be4a545395356523755051204b1c0c956a495471362adc5aac613e58d3cb58791f8b9214d4b3ab6a7a869ea1a498fea0aaf3307fbd926b693328eb62b54f8dc7c4c927a08a6c9d1ba7907436665ac2c4b51d408f246896aaf335751747dca22d752a85312799a3f1732841d024f89a30a0c8b2646d26d6ab111b4e533869274cd1ba691f46cb52e66a4ce7ac55b81fc8b46ca313d53eaea0cce3e44e4e5b60eb75591f24c45a2e5ab14b118a9eacd5ecd))))
(br 139 (k 5 7 0x9f92549c58a9339b2b14a4a264b63293d1c4b6325354962a4f33) (br 131 (k 8 16 0x21e8f21cbf27cb287d52aab512ab6d27aa389d1dc97224b19989b538a52d5771928eaa9514ccaeaab3d2fe76bbada62d9b3504390b655d4550fa50a9456a564fc941569ab57685ad35254d6672712e5397e66887a57475dc6f27c5de9cc1e54c616b4d11eb12e47e16da6a246913e712e4a243ca31465aa1e5dabc2be1e9c8f65daaa8f2265199a9f256aaa724fafe7617e2d4a231a9a89294a6a86e248c57b2f2b15ebb085b5a769f558509633d53442d557ac5) (k 8 16 0x2176916c912d44d5559e844a8c8f629da2ab2d4d484c6c5196b2b85cdc5387128d8a76d5c4dd559e94e7692b5551b486162427162d3c1434d49565628b344e8e15b13768bbd6d1b13f7293f0b16772b3a5094a9a98b2b25655d2462947191464398b255389ca3a95bb45594a5e91e51b1495c2d7f2714b9ea4e3151949ece5f8a3cd53349c8caca2858b9a847977214cd2362cf69e476aa464bf49e924d49acf4c514f858f6b1a9c0cd7296b0b31551a68a4c2d535eeca42d519ac9d33554315355567a539db219b828e6b0b181a6b14bb5545f94f6f0c5b6aaaed2deb18b3316daaccf4a7ab29ecce570f)))))))))
private theorem closedC4 : ClosedState 0 238 (0x10011004000000000000000000000000000, 0x1c4009480000000000000000000000000) :=
  (br 119 closedC4_1 (br 107 closedC4_2 (br 99 closedC4_3 closedC4_4)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x50001004000400000000000000000000000, 0x1d4009480000000000000000000000000) :=
(br 132
(br 125 (k 8 14 0x57aeccb2c29e89528d3d9baae4de9ec736c4c9479e9b73f18e599d66d8bb505a96472ec4af6132872e56e1acdb2eda627a912e58b1f28e28cdb52ca4d64a3ab32d12225502609333d9594359d5b4b53f51e5253c61c952ae7b2b8e93d0d4a555b9ec752d4a66e2dcab8d83c93260cf54b27aa8d1d411b73f0b1a5547305879ecde3eef0c59ea829f93d99a6e27f4334cc595869d752b4fe5a59d7d6752d5765307) (br 119 (br 164 (k 6 11 0x8599317e7dc59931d551a19533ad5952d42244bf62cac52cdb2fe568da83171b663c8758e56a3a86a0a7e9bc7c61936599a68d8a7505b727) (k 8 20 0x14714f50933855f44be9e95a8f5d13f4dd424dd1fe0a865c9373064bc959ba3ea1a7eb3aeaa113eb9c2850dd4b912b4fd42288a32547d4c97385d493714b2554262cad43b0858e9e6d9a69fa872f25f3749ef35129e2a3434ff0a6158dc8ac35912ba3a3e546869fa6f1d12fa1a9e50831ccf47c894fbc89ba969fd4cc6aff5f31abfa9f2f08f604bb4dd27a1a56a7c76c20a5c2d079ba5761b88a3bad5336d2baccb410255315512c848ab5726a451184c12641123ab9c291d27cad075a191b30e6e83a44248ea6113746a66c34128e2ed632c6699b767176b1aa34323cc5978a3c2cdb9f8b0aa34311eb3cbc85cfe3a0c74fe3a5da8f0b52e6e52c55a5ea3bacdb8f8912ec59961b3961506a31d8d8a1bac54d5aa3976a5b4d3783993575856055925f512ba6a6a2acc7cc526e573d)) (k 8 18 0x34ac790e35b514f5295f9436758b126c0b2f6757d5753d8eb19672b0c2972a3d465628ebaaa32b9e88d3134334eba28f5da081e53ed350543a4c7c129a9a5e9dc9c1169f28d223eb144ae7ae12dd962445bb2c795d87098acb618b48632f15eb7172ab149d392952722659c29326e4bcab95887a39ca7f314b4a66bb698a3a76a1d752b17952d3b25f4347eba6445dd85819597d52c69ccea73d1856a5715f59d95a5aaeca432ebaa9d0450e569da3f4975c1c5f9425b8a78fc6c5d97e50d3751d5d4b541525a6619474ed4f50549282469c31f75c5c4797e07d31656bf97a4e13f372fd6e46cb528cd3047d9d8328cbf9b9514fe7a143a8caca8a873797b1c4392a3c932b71515258e5b9465fa5f27659d70b2e65f85fc9d2f47ceb15fa4a5b1717e97c2e5617f0b2cd1b17e63a3a5bc7e7adb)))
(br 148
(br 112 (k 8 19 0x555512168b976a3875cbcc342c9f25ea1a168daed354fd0f1d691d1e9eef03bed3434fc45dd687a1677d553513baeb0abea6aaae74e221e85b1c3dc5cef23669b72a8e754214b58f12a3a77556c58560535e083bd4fa5a7645e8f55147c2b03514d75243cef117759b687a1677d559d2c7896158121e77df53516a2d48d2490231ca73bd4223433694ff232b30a50f1a1de8b96395d0c95cecb7aaf47aa85fb12d8af2ceced334fc626ab47ae85a9c47d0fa5aaf2292044f9059d15527cc36b58542903912c6459a6a10a1c38e3b19a649b4a6b070efc29631634aea5510e2254851c75389aaa6ac0834f4adaa84544ce6995f9d4d6d222e77a4355676f337) (br 192 (k 6 12 0x9a8ebc2d449db0ab3d74bea6a3aeba1b6acc9ca1ab26dbaf0a7107d137939d785a8afba9143ac857eb3434df1a9694f59cefaede4758aca9ec34eceb2c8593893b3acf2bc98d96a6b91) (br 212 (k 7 13 0xaf49c49cfa5a8ea468a89f4b56192424e752facc974aaa929a9f452b10efaa91aa8877e357d4d562612b256676938ef276fb4add69aaa27101491a411c5d641e4e1558622ec33bc71c9c3beaab8aa2eb3ea84a79a693a6aa88bca6a7d2b2557581f71accb0b5924f7d4d55158834caaa8bacc3509644a94f555a5276fb4aeb21652d1f7851c559a8a6a99) (k 8 18 0x56c5f88da8d0f778e341c2fe1e51bbc5896a51a42fb61d3ca8af251eaa2fd4745cdb4869245d217d9555e535526864d5494be0e52551d998d46ca1d553557551cf8a390a5dbbd2f45d07c59474bd4341ec6eb18751d378797e83cec41d21bcb6263585a4a6aa8c9c95a5e6397e71a0e31cbf32cfb48c5baa30f9d8a1a56e3314cb54423862d336d231075d90a608e65a92e5194e578d363bed0f28ea1a7e83a565e47a5f9795a6b659bbd862644ce86598995f58d616aa712e2deafac69554ad63545332a299ac743c2b9adaa84285da23481d896b9120e699dea1de450ae2588a1d8d7b3bf0a284b1c68d33bcb1aed25d655472a461a661d54e551dde75d0c27f85695996354f77d249fa9ea18759a7434b53baa98d69476d5693072d64f59))))
(br 92
(br 99 (k 8 17 0x518e2912b49915a5090a53b3e3ed0b2791d4f55935843e7a90b8cd33ed0b43822dc63aab48f24ca71c653a65b63ace342d7e27c1c48f30d0ea112247ab46da647b8726643e46958abc2d4743cef14743cef3a9c6fb8e98616ee326cc345c21642a598a38cc351bed07a786d9c677a0e85709071acbf36dd65553d4ac77a5638df71d14661d3c42b84ebe489bd855155441e425fd3ceb3873a53266a78d32bd2d23d3f8b893618a1234a7a154e28c4d1b685a9c3884747d5542a4d332f18630d4791861bbce169843916e38f8bf8b8699df1d605278592f0c66b2fdd68384ccac7523491475b67f08b23caa1892e15e51d0c9b1d683c9d0b489550e256d4532ed) (br 87 (k 8 16 0x38cfb41cef0e3ad87d768ed55a5e5b01c50a871e5c65b97e8391741ce16992b49d1d6d9fc45c993b5b68387936cbf7185fc7d074f5e636cb17dc3c22d4129dc68b8a75051779856b8cbf4ae0e23ee323adb20eab7d8fb69c841bc771fc714c95a628ea11e358523ec821e6a73ecb2750b47d0fbad84e1ea5e76914f23ed07132a79f63bd07a0d6c1c9fc14872ab4bd0aa315548535144fa1fc933886309e31a34b11f4712a92f24296a5e471df4f48cb0b850a2823fa14a09d4992c47a45c4d53d4993f8725690a869da6a9ed6c4f8f41d66b9d22e539fd2f292ed3cbac2b4551ad49575c68d9667d87dcd5d677855b8d35162bf0ab3ce86469365247f9abac8b9c6efa790f2ccfb3cc87b8cb191775a3aef1c6c51e7279187141c9928c7d932ef3cc62a0e77b8d3e91) (br 105 (k 7 15 0x2acc51fd2f117718e38fa6e7dadc3ed6e871f68f126384475192e589361d77b4cafc498f312158d5aa39e695dec4bd5a79a5791ac84847f589c75918811d623fa5cb775a4e4d5c30725630e3a4b5474ad1dc68ad5552b12f2c532619f71dbd8a3a5e8fb231d4aca3c8d460f37b25c91a8ec61d4a39387dab459d1c5f92e51cadd6ef) (br 75 (k 6 13 0xff0f46d2f17e87a172b21e3cd1746c875f96f1f0879e6b13b493315865649b1624294e3fbad7e5bc1d3716e3ad171db0f61bec14d3d1049b59a5642c8727c9b24d175f96eef) (br 81 (k 8 18 0x26a629c29d9d68589353b8cab23c4749f71adc555474763e95a6e99a364ec932de1e24e8db8e16bf09f43dc65ba561e4a75fc1cc326690a6a56c5baaced8fa7a95bcc8395641d0f29dc67590f3ad86fb127538995bb6c3e942388ea1c4a11d47a49d0a1d695a468f96f5b16eab676c614f274d77a4d51f41d234af5611e6d217322c4a11c4a09f67524e95a143dba92f1fc29cc61baaa4323c62926c08365a13649d6c91a4f9d1364392647cbc368ea62a5a7f1325098a388ea3d0fb3a98a96a44ce10e4291ea709127ea6ea88ad08457590ac333a95becf2244e12aa1e555a7ad67dc74ad4ae36ef) (k 7 16 0x11f43d3d36c559870707d555564f9364cafc48e7a3ee0e93adc3eceb1fc1fc733ac925081eac61eef61855a36ef26c3ca7dc621ec346d0b07f27cb10a675aa8559d49a27c671347108b3dab4f2eb07927dd70708746d868b85145933378eb22c67559264c93ee313685bcd7e24e9f1623cbbd661d639afc4789b2ccab39bbc2ccab77c8db691))))))
(br 76
(br 72 (k 7 13 0x1551deaa8153970a71282cab0361071aac755d0eb49cc2c76c2388b33507fa1835094e57792f25a7f3b64e286eb0fe77b0d1d155d2c9c3e85201b093d1c658d851a3bd272375227a1ab8cb53b49338d64938c715f0710f61bbcdb15eeb3f9431869da3b3d06a394e34115e72857cbd1f1862ba1697a6f2747473557185ac755923aaf4eceb1c5263acaf2d438cb5db79) (br 142 (k 8 15 0x4f471282d4a5a9ee044fe7b5127a968a8a6a14cf75371096a6a97bbe863bcd338e6e216ef9e9e61d6ef31df761302c68fb51f0a9698d0873ac7d2292b855080fa452570aa1149a507d25543855d581aa93d3ec26a7a2ca342cb4b51d483d27a4538c352d4e228693a56ef3acf33eec35902c8966a0b3351ca71a09750359b96a7de9451dc9959f677b4b511c6aa1c43ee77515073a26ac094baacac555df3718efbb0da4719f67590f5ec87cf51f2168fa1f3718e8fbeea618e69cf47dd3d1f49c4f64685cdc9eaf74326f2d1a6719d72f77863c2d1f34cf39f88fa8c79565cb79) (k 8 16 0x4ad3d0aa9e50e468e21c45a0b238d575250c699e70747ef24aec25452d0ef47ef22c94238d55612f92b47ce727143bca5aa0852aa97955429177521fc3524ce25a81fcedaab9a71286a0a6696de44b52faaa8246d845aeb062148b21652f584512c4724689791a1ea54293c8979147b234571ac1eb8c569e4e22f25d1e45a926710cabc29ca19fc4d9a6a8a4ef2116699e48123542c32f2b494f705612844d6d2b09855868296ea55529ea1a0f796192d235511c6b22eb415456112a388978e6aacaac29694347ea379047e56a25844ae066aaada46f4428dbb1716aa3891a50ea35993951575555642360e8fde6764d5430719a90b6912b3cd719ad855d352e08e2b0d052d10b5523ea187983de5d67d)))
(br 60
(br 164 (k 8 16 0xd31a6af3ec9c29e699f6839f55f3b21e8394b2fd7b28d334869e45d079d8ef41e4e0551fe6a85c3d172469abbc87a2e77a0c1566a9993c8bcec9bc9f2ac321652d2136d556148a24ecb174aa635554285daa32b4ed334d45fa669a9a68596e4d4b78b9232dd357791f38cef9395424caa2dcabac4d50b39485d3c2fe179561856d7161cd48d42e7631b430553ecd49ebbd0b0559a9de85e55d655461e25790ad3f87a3ae564e911de45d4f1de7310e7d4cc99a2e919388fa2e83a4e87abc919d89997e9ea0ed313b4ce3e83c9c9eadc6355576ad67da6743256a1a4693bbdd64ad3b4cd2314e3ae5650d5583c9c83b4c34aaaa2f4393a7e9e83fa1d6395bbd8759) (br 196 (k 7 18 0x1147d8b9f6385db55077cae5b91256a3a5a97a7e5552d779214b60e7dd8445d1f12730eb270b3aaec851da191730e7645d5d9fa5a24e8eac2a8abb434fc8e922aecb5de14b574fec1cbd3f4ec9d95da1cb4a1aeaaea7f218391f475f60bad8dc29da4e5c53f8ed549d8ef4fe3acacb49d9c3519bde535) (br 204 (k 7 11 0x93a6f1d0efa797b6157da19f649e6f5107dbbce55d63a24e8ebbcfb4dea2b8cb46187dabc8fa5eeb4cc9ba5ec38e91d53cebc0cf470d7497a3a2eb076151d3ec7d9d68eb4b43656c24fd2dc88c32c2af23e99bae7b59) (br 220 (k 8 14 0x123073ed0f3ad1d2faba97d3eb2b6127e618451f5618ee14a79f63e877a7e50915955767a5927ea7891bbc22e34618ef70d767a3865b910fb9091f9391f5cd4f584fb998fb605a50e32b507c69f638ca74cd4f3ee3b59a1a6e5d472c7559968bda7f4f3ecc193fbed0d2d4dea22bf214cc386a6c3c7c70cdd0721f2f18d3845524559546a7711863cdc28ecfc2bd4e246af244eb7d85521586ef9e92f153a1a7a48f0250eb2c31234867aa8b86bb79) (br 228 (k 7 13 0x1334fc8f9f7510aa398fa48a3a6192d4fd3b49ce3550e277cf49fa5e3bcfb96a3a9ed8453d3f47d1d4ecfb3024fe3b37aa8267592a8fb074748ecdcfb9681d64bcbddf4f4b53b1df373eea21c257986f334cfb0af538eb7d92d4bd86ef9ede535) (br 172 (br 158 (k 6 11 0x55d2f1f71d4cc8ea453b13f4acbf839a69185f66753799dee125e3edde185285914aae2fb4be56eb12f4b60e5f83fd0c8d8792b4bd237790ac3) (k 8 20 0x58dd12667164438b22a3a978d32238cef47cfbdeeb4c6dc47de04999867d8fba7e948fa5e29dde9fa9e7dde450ddea79f76127e7da8eb0af3751751de70a4f4b958dab5a38ac2bc872982b0def4ac9871a0eb0e1f1a22f79104c3d8471c090fb1c9c3ae568fa3b4ba1827dc258c7d1d22f279f88fb855f50cb70b176a2e61c9e761f4c329652e869f9fc538c4256ebba917a5d3e5f552a6918ef49cc38391741d5f3bd612c3b51df91958ef41df72d22ea78e648a3a34d8649cfa388cdb06a9ced4b4bc29dc6b995a8eabb4315da1d9d3f0ada1aeb5b071c9e869fd554f25ea794f998bb30e7f0727683a7e99beef249d171d63e922578d361c1cb5a9f2b3eec32123e7664e49e7e53e5e1d74f3b4e223a75a4e9dc7caeaf68e8bb433eef351)) (k 8 18 0x3be867da9f1d12222e919387f28c97a7693a458629e8fcbd3b1dea9d0dd650cdb4fc36b4f50e5e9fbbc43cdb9da7f1f1de9fa3e8bcddc25d5272772dc089ba7ea726ec31de97d3c9ba76fb8ed54b893fbeb2a49cfb4de3a3ac9fa6ee12fad09f43ed5f9ba7f8125e79a169fc76ab2114305d9f51da794f2f08ecbd23a7cb5de53e3e2bd3b3bd4f30e6e3ad1d7dd443bdd69d94f30c53cfec3a5e4ad4d8f5ed711df670c387c8479cfe3a0af3fb0e4ac754f4ec87aae9da66ebc08fb116af3bc9faa648d2f77b0d224cc4cd4f29ea71f42d23217374bc83cfc53986ef70cf4a7a66a1a3e30f0223e7d9d88d3bc858fe469dec34894f4ec53e5f5554497a473d14f97bbdc35d)))))))
(br 44 (br 172 (br 112 (k 7 14 0x22e57ac6a7ad72b0c134e4eb1d0c95a1e8bcfc95a9f3b0fa5388a5ad3b4f93b3daef1f07698695d2d473f86252e9f2f23e31cbf9993f0c4af1e6c15389fa446d234a161cf450d3f4eef28f881234a130e7b51191958ef3ce7b2d) (br 117 (k 7 13 0x13e3f966579468ea54188da8d0da1b4321e83d8e89514e279fc8725c7d986d32aa848e9468517628cea0fe2a9b542155634b5512bd2a1669729caf46ac433946b192e6443d969a61ec712a90a81133298de186b1cbd2b4f4af4b5de3bef646876abc65d8e862828b9db754b64e91) (k 8 17 0x38d2332cdb34c69c1c53a1e34df6154519c4b1304fb1d0fb7787196263aad233ccdb1c67d5acb1ccd173b64e911da99a2f3b0aa8e87f43c5b28cfa12655568db4688b9f68ea547a4747d42871b147f246a7d0cef4748bc9ced4888f0fb479f45d28c3d2546d9a651a345f9b691588639b67f5446dc9c938faef60abc21e83cf5915251a2e90f4cc7f1b4d328cfa0fb42c747d06434d62550f4b34088d52497b145f98eb195e95a0f27057b8c49a1a1e9f8e343cfb8ea4695a7a49d414fd3d4ae92ef488bb21c9731ca31745d8d351a3446a4e628a1a7e95d551d77a45420ff4349cd33bc77aa27d28582c3))) (k 8 13 0x2c41a6b136cbf4095a428dac314253cce19c869f9ca8d90f41ec632b415e458ab6558db3cce33fb0c47b2a9fc5d3393a441deafa6b4f0db9aa873b27eaa91e36d868bc9d2260abc576569e96b134bb9aabea1a4e858a1204852662bd1b3190b2bd769102a98d22368b72aeb236234932555e28c93698af3ac7f49cd32a8939a655ca8eb53d3b49cda2fc5f9b6c318aa1a173b1172fd079a93577a8685bac23d3f5556262c9d2212aa325cbb176551d693a45021466db0d3b0aaa8a6aaaaf2cac9d827d)) (k 8 16 0x45c40963590b12ccef27e823788b99a2e5aa4434d82508db489f4284fa49eb241cbf1df2746d222663951b9d927bba45a91c693e548794e77d8c9dd3d59279171174cd232753c65c635d45ad564f59a984098277d656e9b0214090a21f6361c7797f5b2acc3ab77710f589469097f4f0e3ad9572712e5593ea7b2ac5aee7f48827b22c1907a9a8c41d22314d340c84db2fcfa24e998bf4fe8669c1c69a46fb14393a829fbbc459a6729825892258ce534cc1a9caeb2c30aa208f60bb58954514a8d319653954ea428504b1254ea22c7b59408c23bd355847ddd44f84dd557e8b21677d8c5fc6cbb489754849dea5950fe42cefb5976912aa5d944489845da04faeb)))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,true),(112,false),(106,false),(103,false),(109,true),(136,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,true),(112,false),(106,false),(103,false),(109,true),(136,false),(101,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,true),(112,false),(106,false),(103,false),(109,false),(133,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2.result

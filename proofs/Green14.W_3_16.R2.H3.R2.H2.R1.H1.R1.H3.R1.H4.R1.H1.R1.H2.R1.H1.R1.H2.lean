import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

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
private theorem closedC1 : ClosedState 0 238 (0x4004011004000000000000000000000000000, 0x104901c4509400400000000000000000000000) :=
(br 143
(br 107 (k 6 12 0x18e4cd77070793dca315270ac60e62b2cb324edb1ee41c656144e9534f998bf9fbcc576f2c0ae2b4a829c9334e70aaa93b505396152f5fc4c8993599a4619e77cb98aef) (k 8 16 0x97bccc73dce352c5bb6d234d45198e4fd39a08bf3bca0b14d131d4a4d5433bd233b26a5492318a639dea59dd8c2c4a34bd337998e4edee3cdb6b92be77933b88efaa93fc4b024fd2f52ed23cd5555cc70f38dda42756e51d8a77cfc5da8f4ba08a0a94ef1f49118b3b9cc4c919962874b31c548fe5bafdc6555694cd398992f678b723438d8e5397f436d836e865498b3b7b93b1663b9c6c525ecf276c777c242c6f2c4858b8c58bbd07266f3a48aaccd1bb88508cf36d625cd2581969795244b537b8af2a4d1c31c91c0baa24cdb2976252f1a24583baceeca17683a8f4b237571953690adeb633f4b6825266ae107d5d53b9c89cb8d224fa26a986796e6d98f494d471ce461cdb2ddc663de4ef56cbc9de9cc4e8f27))
(br 178
(br 147 (k 6 10 0x4cd3b133352d74d0f79d8b5d8e9a9f13e9be34719ee9114b44cdb7785f96ee3314cf8d8692bc62a94b9245ee30cc77dd1c6d8db7ba0e2e458b14c2d1df63dd5331626d7) (k 8 15 0x13352cd74ee8e678b152e7e4ed3135e6efb1634c6669d9332dcc738cc51c662cc646ef032d6249cccc56b8d75395e147336797ef313f32d4736d7e1c261a125cd1cbb3ec58946f36785897e42546bb5549177c6c678b19e6c551c70b8d331e696384d726696cec9d93b96c2546244b917248a7458c9d6056199a6f8d1579d87f9fdd52d5891b176619a68da12c533d7f0714713e2a5266da8f3b5c8b5a6a5cced222664cf1a1dec4dc5419685cdc6ba42ced4a26b3b4dd5e1e65d9231b4fc2469aa3cce622fc9da8e9accc9997669c1dae32cd318aa389da6cce12f716ea38e3659a61893168ee353cdb34d8e2fcc730cc527ea1ac4a09b69daecaba969fd1c2758d5768e31e77337782fe8ebb0ccabf61a3a773328298b15ae2dd6b28652a628dbcc50d2663479d748552ad73b1967798a50686c4d1def13))
(br 163
(br 101 (k 7 11 0x2a4c530d131352a4fad71ae61a8689a4446a9a0b557ac4c335d6e1623cabcc32e2bcd358a5e46be254d50553451863154335e26919f73108d4c4f234902226a322c46cf2af589494b5222bd7922c91195323cd0720e79a272b5253150826de4a688d27ec25152d4d54d32ac552e1) (br 150 (k 7 13 0x65154224615097254862439a2a82c8aa6f22e5795153958974b8aaa2a4ef57d27bc979d087db1cc334512176bf35cb9344c21c261a865bdc493d2493ce562a506898e8910a0c9345d9a261528979ef711854224ea5514c48d7b8b85624516e93a82163c89635d5e531312b8d25855054abaa7431c71a191b3ccc7708c335cc733cbf77857f12d6d25796164e75) (br 157 (k 8 15 0x685792a452a744d56a3694d576666268a2a454a6a93ad46ba4ea30bb6bb0f331de54a4f452787990ab530f331ef451cebc9398e779377b91b5fa264c539a589bbdcaaabb4b28713e2889a96a329689ad493a97454cf5e7b1f671a4689a0e33e367b9075d91b48cfb51893d14a357e0c718ef5d8d731cbb7b9a1645392877158a44bda4e77abeb0b222c38d5d5a5d6a9a56ca59a883b857b3dc7bb14ef50ee298935514a2dc6735713fb0893d868a9aa9a3dd5f50ee32b) (br 171 (k 6 16 0xe314b7797ead9a23bd8e6d8b12ecc56bc4c36e2671c9c778bb2e5ae6d98e4ccb167bec57e269f8e397bdc7dcac31df60f67db1d332edc72324e5d927679f67bc6c67972689ae5f97707) (k 8 18 0x14a3e9223bcb761d1483a5652df691c24a5a6663b8491cc431e7eb18db99a967bc4cad8d73dcf3a591349db6282bddbd4b2c2a0cfd27958db3cccf8d92b44c60d2bc497b4aee2626622f7795857161683451895368b092267798e67cfc89a7e9bce4778f695c9ee61ee6b9dec52e4db2366dafc77a4ec33449bb3c2f6b1e25412f771a29458494f30d1336d379ca7e93dcf8e29e84a271b31d3f49c48d8e33cc79fa4f73dc91315f48e8a8da7e9ca62f341cef0a29465ab14c3799de44db66798f73d5abc7787d6d8529c251a6663d854d062d8712bab0b451094d6eac298571561a2afb390c5b0a6abea8aa6cc4999eebdac69cdc6e6a12623ece33cd072c66ba9eb110753612a7cbc489aef7998fb3dcf341e7e4ccfb4c5434fe7233d0753cf78d8c336ccf3dcd73bc63bee4f49)))))
(br 123 (br 154 (k 5 9 0x4ccc5ab996a4b5c55636998afb087d5d4919c94b3b2764e462d8cd7a4c9c50eae9da7e93a6f31) (br 157 (k 8 25 0x5752b5554118a5a891588274a9258674b4bf2a73aa7a36ab3cc8d0d3ce8d3258ca9f1de54a643e88d2d54da29225cac4de27c991de8dac4812ee3c2a556469622c48d7989b49cb935d9e4f82fd56751a45c9142d38d2f05a5d88a7b3cc9923465942b110a50a7cde25a778b95f952ab172993cc5c9aecf018b9344b5284a9234f30ea9f172990b6659424b572b10a85faad2f10a50a7c4fbcc4da4e5c9aecf1383ea5a5f952ab234f310a50a7c5cac4722a49f1ec54a344da4e6b8fa48972b1264ba5e462d24c6aab4140dac2ef56ca91a5c8bf09d5cac5a62c49d625522c4b52fdde6d49d172b168686930c557d432a4913bd275f8c56b848afca92acb1215a6256d32acbf5c893afce32bda213654a4ebf3bcaf2ad6a27c42b4c9c93ee36390746c5f93ea35da94256b92c4bb69879e5d83a19de4e64edb) (k 8 16 0x11b24c4c596a495ef3256aa93179df4524af798b1aaadc778d732e66a1a3695a4edb14a98a9e4ae1293927578489770916262b5ca5a873165898b4cc53beae5e52753e5a18af350d55a48a1ab6bb5556f2f0b155e8aa4855d4b4558e5e57848976a1a572f848c514f97b4cef6ba27710a5a2ac627d2b8493356cbb36d2b6ba4e44cbcd5ccb52527a6dacb1aaa244d74255565a9246d3757871a7d550d336e9699b5ca4a5af397a735f0b75791b41d3fa49819694a17279cbd374ae8a36d374adae58cf3514afc6d434fc79cde6224cb732caf1965bd7ca1bce2741))) (br 113 (k 8 15 0x12d2c69f9f7772267dd5c4c5135d9334b6e2aa9f6b729c4394e2dcab92e5badf3f53e26959572de36bf13f4ce5e4fe467db1c7d9313ce5ecf1779d94f6d99e54d3b05dd5d7731e769fde49dabea9dbe26998c72ecb1cfd2d4ce5e27e46ef2129da8ab1899a6ae153ca5d156252cf248ca5ced0e2f6a5aaeafa6aadced335183155e99d147798a43922af95f3b0c565a76a4b865f0725a9d933a68996ad339a95357d2d28abacee722955f5a54d5f5394894d54d2d4ee5727) (br 153 (k 8 20 0xb72d449a5aaba7647aec6297658b4c6d8c52edde638ef6784b57709244b925ad75543169265a5b454ee5e1964d5af2f59cc79fa6efb1624ed865993b4bdf635d3b31c6bbbdb72724f2b0d797a7e9b98e27c9131c53e929db5ddf232a69aa469d8d32753f2c622a469a8b5a693b914b562196b13c851ced6b292a9a9eaec8c4ea7f352a679b396b1973b19677c8d53a597124c6b98f4963c849553bee32d1773b0c56baaa34ec69da6a2e6b1315c2cb97c1c1c277e0cfb678cf1354ed769cbbdb71b0b127665d9e0eaf896a92d79f8b14b66e41d5f4de961624b98a5cb5e5e6d93752496947074fd6e35d31162b9276a1a6ac367bcc779b60d7a6aaab0a9f2f5aeae18e84ac32f5092f4fd9635ccbaf863bbd3f27e62b5e7713) (k 7 16 0x1869c8d330e57071095153b30e0e1970751aec5292f1e4a3548a5d849da5ea5c1d8ad70d797a746ba9c9ba5e9590791a4eb146c2c60e518a36b8d729d2d97bcc6ba4e34d8f1336cb1a9e9b92b939a6a9a5e7d92f6d93f79870c1d311c2b13ee362825da5e9acac4fe5697bcd2714679c6c8da0eef342a185db5afa408d75b8b558beedecf)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x11004020000000000000000000000000, 0x10146101c4509400400000000000000000000000) :=
(br 144
(br 135
(br 158 (k 7 15 0x28f615d4ad0db2c69a83aaf4f0ba40a8a18a3690aa32ccaf50842942e2afb451a512488c5668cd2456256b0c18e46334afa3a6ab893153c98d1e9a51d4d679e6a719e799134c54fa6830d4258dd561226a7ad2b0a634dafae23151f2b466ac676162c333616fb) (br 154 (k 6 14 0x2a4b51076193670907a39f650d3b8f8c326e167bb14ae98629d4f5768e859ee8fed430ce16299a5ae842c319a3a0e7b9f6336162aa498fac523) (br 174 (k 6 12 0x89216a9244b1334115ad234921a8e12ae8d388ab843314ee9ac518a314556699446dd4a6af2b091256ad555) (br 166 (k 7 11 0x23e330b16abb16acf3dc978b74beb615b95a7f6b2de164654f44d07a39eec518636ce5a79f689a963ee7618a72c2cf79592b3ee5f8d18aa28c327666b14651473e912b52b6c21eeb52167bb173a42cf74bd472b70a56d474beaab1) (br 182 (k 5 13 0xcf2ed0b3de7622abe42e4614246c2cf748f8a2465db890bbed1559) (k 8 21 0x85a76679ee85e2de4bca62afb6ade94752d4fe2e2491a5f9d27691a8eaf8c198ccf2d67dcef121e84ed425493b3cc737919eb1e2d841e65b99eb530cba7dd6429f4742cba29fc56946a28689de50b710ace96f2988e2217716043eb4a3296b8916a7dd66c21865be25b948d2f0cf5a9f759ce8b4628855854e7d94757e9e8d15a2498a29e9895b4757d2f2c25684ad84ad58d64ba21642eb262d8444ab48b550f72770b47ef242cf725eafd558a1ee85d85639512f2eb2a2775b186a794f472569d9e697c2cf7a2e344bc8aca90b067b14912a4a142ac238a368b8512bacad6a5a8e97a622a4c30812a6f244ad42eac68b7d1474bcbabe87db14912c42bd135a98651e9e7d9744891958943c51423dd8a58e557da2dd485848975612244491ac5334a1a282448d254a1a2de6b2e5))))))
(br 137 (k 8 20 0x16108591248b350a1228556963851564295a619437505d23446912e14c6ea1750ac506321cf3384315524a92230d425add4710e1629639d2e2ac9626692a5ad84c096266ab2c6a7aa089a5aab4ba585756740cd244a240a7b41428fb134aaad15aceac42b561449615b6f258ad6fa055504e144a7a58ab4c0a62acd848a2b2cea1561cad54b0b3a2255a26661df4c515a62eb45d9eb94a38a9cfd4116a61c2ca7a83470c5a79873d838c542c6296a874ec2d61672aad8e2d4b0afab15f8c52c5ae122449624fd6e55ad455d3c62d05ef4515a2c4cda28caba8ad184352c56a13e24a344ecbbc49158b5d28e9e8a0c2d331f73d31a62a7b476394f51cb19ca3fade2c67ea7ac33328f452672b18ac6a67411ca3858a655433d8394127683ccc2c666aed1dae2a45596eb51853d1ae2ecab5bb14b5aba99ac5ef4d) (br 133 (k 7 14 0xf731c31d524cc7d5095a5a8854d4952b41755d30a9ab548cc49885596f3f27c62a7698cbd8e2d57e16e712aa96a15891121167aad8f89b2b4a714d408e262aac998fa53a7e0e26a32a8a6296b0747d62cd0451568a2a50a4a81954f452556247cc71558faed8a112851949f8aa97a54bf56b844b8509221dca1534852256a971fd036796e5185aa5ca0a5a9aa4699a8e0ec3) (br 131 (br 112 (k 7 13 0x2eaaeb12a68b9a8f551c74542a24a0a8eba8faa2abb79069bacf40e2baa8a85234814f8ab2bcb76b94d5b5454f656c51352554e27d8acd2b297a6aaa93526b752e8cea7a894669a51712b1162388676aa892c52a328aaa250aad) (k 8 20 0x26a9126aa69f429cbb5489a3092a2dcab6296a53caaa56b51e6a75894f29cfb48e7b4514db5afa4f4f39a96e2ee479513e7985ab8cc53dd1f5594747d3767e2c628d25b90e919e62474f1a53e55af2268b529d7953d63810891f4792a58a53d622256a56db45a9522d59e7993d4f8a72d5625ac5bd1d232967da469f28ecfa7d8c214e5bc92a2a47962862a6b4f5895b590f747ccf5595e266cf5b8a15d8af2ed2212655aa52a4ccfb2bc91a7ca324c872ba7d9534be6691aacbb266b7628e54f44d3ed5a40d234fd4b19efb29a56ccd62d725e9195a4f4b129d1f29b335b8ad26cb179858a2cae97e7d29c79ccd3e0e2c515ab129d56cd16e4296a8c93d9a8a3a669ecac1745118d12409429f35d8ac3)) (k 8 21 0x589865696af32562a5352d4c598895abe8a2c499b14ad6bbdc29e5aab34729d4128ea0bdcbf0d3a2a9b2f95a7a26a5add485674ad6263e2c43e962a0a3e45a7e6e29c9113e952b4b513e55b14629f45696a8798898bdd364ad4110a3292a9a9624f58b1f2664594e255622bca362b3c5398a5d922c77085794f1f14e5aa6662976c72fd9a14e4cd2362a7c2bd526695adb0bb27d525395e27ca728caf62b3c5854da7b2abc94d2b575316ba308aea57615351f3e8c599ac5ae16acf2c4a72bd234dcbf61c0c162d7679864f94e9195e638b0cf53350e6e979414bd5758c5c557a7d65313363efb)))))
(br 140
(br 104
(k 8 22 0x31c3a92a5a8951d4852d69e1770f31e760999eaa230a545d956752145596eb54d8952d42ecab3aa8a4295a5a92a911b83aa8a5a90a910ba42a54821749931c852b4b512a3a8ab5aa44961225996b75174ad214aa0eaa28aa2cd0a912b42ad22b52f82acea368baa28aa911665ba144890242ad4a290a4ca54d22d45a90a91398ad2d49b98e5fa7e9da1695a468fa5e9143cc44c53b3a8aaa281ef3d488ea87a649f2dd0a40d2f41d2a33c872acb7254855a8a72ed3b56abc839b69e8db81856a142acbf9ea54b527b358584d916539224aad45aab4b315a99234254b5418b58795ab77b8952b4b510b41eeaa6a7d7631cbf12f4cd6ef74ac85a771f48cd30b37bb6d26cd09f5d8c712abf41e164ad330b525662b77b8979ac428ea5acc5c713030a44b73288a2a8a72ac8b2bcea514936690f4295ac3)
(br 90
(k 8 16 0xbf18b0710f1d4ad4ace34c8992ec2e8bbb29845953233c8f2e9342e90a4c83a75488679568f9b691a069143cc49a923b2aa2a68ce5f883a07374fc59cad23a2a5e0aa248ba3aa4458a54ad21469ac86798b0f17f079d8872ac7ba1e5fa6662af2164cc99c0d9e719e6578cf23caf18a47a17570db859ca518959129bafd9e62a5e1e42ce33cd6e91885afca383b0c9a8d2535353a8b6a1aa2a6af70bf41d064d61e4c56d5693143e570b26b1f4c8934cc7547ca721c3dcc23aa643aaacc3488871742be1e95a647b899bdd1e53a44518822a8ee4ad328958b3491a624c96d5955913331ae8c7aba85985a3cdccaa6f3f4ec639e683c8c55ccc5fcae8a3dd0f151a39e656cdd3b4fc51e7eaba1ea7cbc59cae9b13)
(br 86
(k 8 19 0x50c83d1d334ed232475d535223cc874eeb2d726713049b5d0f48b0c45a9a2ed0b96b849f899979c22b3519895728ce14c65a08b66c7d43332cacc67a4bd2d2f39517731a68712647babcbb0042c4c33c8643c894264bb989b4579762d17645a5a57b86ca7508b2ecea549145a5166195453848a9e7a5365a45986266539869153496a26e1b2a14589ee0cd3863e98a873d1958fa5b6da784492222b3498a6caf3854e384cab34a919a229522ecb5323cd072772d9993117653abd1315ee1b2a544497627655b5c98a869b1ae9127655b36664cca92248a24c5bbdcbb13e40a25162ac8d20687b5c9891a85a6c4488acd2bd4e29c96893145c5224794b67acd07f42c9329e7a914c8a742d86e5)
(br 84 (br 83 (k 6 12 0x3949125e6d8fe4592e132249946d394c52160636cf3314b124dee2de1ed7034a64892c52a26a9a628992350aaf) (k 8 19 0x23e87a6e4f51fc1b324f6da69a56d71473b27a71cc46ba629d9cc6ba62911e6919b658a6c719ef130b2a6b1f23cb313ec52c55e1bd434c53620ecf4bcf72ec4fa5e55b14b16b8c58986797658b5c91a5e55b1425eea42b631f4ec5d98b311ae989669112e98a6d132983890ad74c48b4f10f20e79a2dae489314be2657d746b936a2a9a98881b5d13277695144acc67a2dacaa8a98cf74227aa29948dae8e52571a3dd0b27acfa793d13d4292b31092428c732a46f20695e42d6b9224d9948d0884895e46cd46ba9ec0b0aa2a146526867a174507a4acc6a21af4526d35254af26a1968a10a45629913241cc718f314d8a2b14565312e85d1a443610d4b29caa29c47991f224c555a141fcb14885a1ca42cf4d298a65ae20ea1957450ab429333d5762733)) (br 98 (k 8 22 0x7bcac7b194d3165a2ab267545585599a898dd67a4c545a694d4ed351314d6eac4ac24c69b6f27e87aa2515672a09737a244b92a679e4b1d885b956895345b96655a149ea9ab11484f8495d9568919e599e4a391669ac46e10a791668117655a245799ab12b28b2988a2569fa6e91a874515658cf44b9574d30d3c29ab2a8b4f9ba5e1c34f98de453562408559164944d74428ea092e124c24dc25ba14f21c285625751252a2544aa1c9e90e4ab85022344d194811c25359a2158a9c5196611a7918455a24a2acab11c26b886c21569d9e7451030d0f33d2cd0b3319ab2a1a44cc21e70f41cd73c8215c2ca92b1968a66a8c3da56af2ad122acb340865334af0ba8920562c3) (br 88 (br 74 (k 4 8 0x12d4d453d5e70dd4a7d853329c579364d5c299) (br 58 (k 7 13 0x96d6455332b4b34a7ab3611865869e999744b430d369e43c8bae8a33358653dd4134314b458def7566b524f491a3e83cd5c289a64a794e23c8b30eea5a6c23353b1bce125a0296948cd53289e54b09754c97570ab289e149ab1a16a5aa8aea208bab0a9a534e1ca975586b365) (k 8 16 0x99132cd0f430f62999694c97426d432fd326d13253499468993689922d1311ec314d4b53251b344c946d32e914264ba132459862659a5d22e941b45111532a6e541c22468a3f9464b59aa721e43c41518fe66b0e9a30c6a145ceccc35d0f41d2266b0cba13f452d243d031e52d34cf7a2a44b487be75b94b68aa34c99422e8a26a913358622d2b4ed2d57445abb351948795e4599ac3a68cd1746d236c255061a574d29a53587354cca284fd15469932935468ab850ba13532408994695d14666b0d6117443cf748946993284690245cd55d12266b0cab750c4b43455b53236861974bb2289f10453586538795d53229b031fe5a4d5ee25a9999a44a78fe35d3ed32eccb65))) (br 74 (k 7 12 0x4fa1e8fadca32ac4adeeaf0b39e90b4b4c23a9134f2ec43c9f21eaf2dcab4c8791848913e87a66ea1847522535b0851384e54352d1150aa71768b04cc3ce55b8b71d4934f872adc559c222a154e51855aae85585515997733) (k 8 16 0xe508b29cc3ba8ca9107b9754d489c23c93d22d143a89991642d86539d46d1745d935233526670807226de54e99aac9f28c53accc348a145397609f384b724a9d1a42a2446a9a2e83f8ed0d4b4b227d4d614520d66ba3eb728caf30d122eea2aea86df49a10f35d6e6197e51957450bfa29564d2290f4acd71af3d2662dcab859695f48d5367a5365a8547c4a16ef717e519151f1a8c31ee57987753a8619d43529e9dadb2d2167b861539134501aa16fb3d728685ee8fa16ab28c5a54d68556a7216d0a6683b0caf1262bb698f91e5a5ae40cf7a1b42114c8b6ad2b42a69d6633d1865ba266a99))))))))
(br 137
(br 134 (k 8 18 0x71b14a3aa6a1d944bd2b588bf8592f718a9a8f317b862a16b5cc5434ed37b292f50e674506bd950a4cd0b4a8bb5a8611ee549a26696a4ab2b8d25e91ac491d968b6108d656c228f61998284ea54d94baa5e71936c598d74a39c6859479b9ee958b298b3f5754b43e628fd642a4d12d42d6e671b166218b319b8c55165628ac2d854355e668fd4497a6eca99599d542a58a6899a4cd5151d0b12b5596ef747d0a33a950654ad0a46b142639db2b2a2eaa4d13889511a40b14b298aa92d7621856515e5a9d479a4695d4532132611d58d2666895291d96c3410f7a385bbde66a197e1ef3387933514bb2c4c56b899bde8243cc32c2d79f94735cf7554559af319d81c4ca3b93668cce6e16a6b91a54d447ba1e50b1461a66b1959330eae32f25bc2c34e66c521e9996ea9ac65f4d) (br 88 (k 0 0 0x0) (br 158 (br 152 (k 8 21 0x5d2b4cd071ae8a2a09c250902a68796690b4c9222ece33dc7bd35c51c24695b41ba83850b18b72ad1c285a872a7510b2a4e1569023a91450922669325358d548a6bdcfb47cc327f0b23e85d06ea3dc68a4d0bcaa143debe2ee86858a170855bdce347d0b42879a9ba56f6ab650556aeba9fd2f3cca89c2758f8b716eab282f37b93f4ce161417990eb71a2849f69f5da5463a1e6ba662875351dee3cd774503ac7ce32ed3e38d436d95661b94979ee87909504858ea9dccd0a2fa4996f09506ea0a97bd052fa6986c5) (k 7 18 0xc336c839ef6b1ef5f5045596e4fd8f0b0b7385762dcbf858dc9c46916b24cb75f6ea348ba891e4aca84a913e5ba158b2f10b314db979ef3b282af8f785a5f3710f4a98a728db2dd434bd0a594756545f65e9dda4bed442158a4895341ba92f153ab8cab6d459912a2690a256ab412aa4ad655a4bc54d91abadb51505331f0f743eaa2edae599692b3b12a2a0dd58b2b)) (br 160 (k 7 13 0x5daa444952c509fb1cd73dd079983ab1a62d5d435d63f5519d586ab650eaa298b5d0a8b1aa92b45dad6674d095a659a5493347cf751cbb1345554748a565d9856a286f725e63c2d1f42830a86f71773327e99c2d1f4a95f2350b385432174d3a93f4bca6b8c7ba6c7bcad8b31) (k 8 16 0x584d743d070f7a6a17331ef3b0b52a69a4c8e342cd791cdc7ba663dc9f85cac3952b2de165d8278d25b9758b2f16e7087b155534a6d45aebda8628e534ec7726cd16396e93998728d12d68ec70b51d43aab66ebf0ad5f94563cfc2acb75a9a32f718a3b1d3f57c575555158f2f26e5567e17661a2afe1628aa6c25592d53309556a1eb70a1255a23e956f3147b28c2a88ea18479a1e6bde4579565a9345ad468a1267521eb5aea65ee10bb5aae97933718abd947518753555b44c85ad45652a2859d55b5d2ba2dd6a72afc5ab463e4bcf726684986d721e7ba6c55c9ba2ab255d2f2177526eaaaeea451d3f639e6574f38fa5e7bb8c6ba1e7bcad8b31)))))
(br 135
(br 132 (k 8 19 0xc514262d144bb0f312165d4bf3dcdba2a6210b5472ae28bad6d85072054336e7a5455586cec2866dcf54985a1b5f06bd857f41d439ea1aa4d642d485396620fb346a2cf12b4c5524892a4c89b4ac8950c2c6d96e68bdc1a50b49afac5292a1cce8a262838ab75194c5516ba1769f1bd5924ccf36cb192633e662bdf6b7072d356f43054b3d263796ec59e93f575432f24ccf762d15595254d86cbc9daba0adaca975750e7a868a7c2d5798c7c4c507aea1a4ccc52570b36e8b23) (br 134 (k 7 16 0x3853135c67ad458a644f98b870b567a9c2bd9ed116216a57ac4c5a8b0c33586989b6afccc709ae2923158d98a6c9dabc5898e6295e5d94e5bb3453b5dee5643a90a4a98b31554a1d26b616ecd2ee9fac6e11e651a96afa389fb32d727eccb843855f3168a5a9619ad8d3b99cbc4fd49a38a5d854999ab211b45a8861b5cdb98861d44d1151b0a96a4cce6b231ae2d6b22d4d1a8a931f) (br 158 (k 8 14 0xb1a76b6b2a35e92a8ab2c32aaa1ab2d11776bcccaea76a1861d86b2a4aa32309da65755259a4ee9e6bab2a8c7c19b5d5a533346c6a8a9219b333ecaf574d1accbc85853a84ad14240b15864ed59276aca8b43688aa9ca6dd34a1d66665146695e26c5bb34afc3a9c4d555115454cd745b95efb1765b97e2f8d22b522565032fd5ed197a9e26a991b6618a742d329dd84619aeb3a579310b4ca777f14e29d0bb0977750b785a765dd0cf3918d13157f12b9aa8f571750f4535fd5740de6cd35e3f31) (br 162 (k 7 13 0x17352d373ed491f7432d6688a7ac5ee264db998c3336164cce126685d851259cb331462b0c9b29ed76154918ae1a8cac33d4ebb92e42cbb3dc54d44a59eec5a686da17519a858e1657de4bcbdc346f3471a239176859ef8d2165d9f65a9a3510f350d2b5396ac597cc4858db24cc3146979b64a99a57952e12666894ef32169998a0f23) (br 166 (k 6 11 0x266e12a35958ca78c59994f5653b858b0ced59386a32b17e3ed5d2d4e5c68ad2d6a2bc8579ae4da9cb56285d61670e3452e667bb14619325696b5195acb31) (br 164 (k 6 12 0x18ab2d544b92b595869889dac49d9e6896956516b51c485799a709af1f2de85aa32b2b285cbc7ba8e859a2b2aa235ba835cc5386a32b4bec33518a1d5553955b5d) (k 8 15 0x25eb5aae9958442d5148d1f3add43850b16b51bae5442c9fa976b4eec214e45a34b5baa3ec52d6bba7e7b90b9d96b5d6b20b585abe7528e579ef8d14eae9f66896b5114e5ab165e2be611c2859d4709af51315578fd542e8c262947a891faeb945857547d8a4ad5f51d59aadb439752a78e15f9a250cc539647650b1a88c598a16a18555d4b52a22c5865a95168b3cbb0b551aea277515d4e158a9666b142cdb6498b567bdc53d3bb0ab29885a9a2c3a8c2c5854357ec6bba9ea5ab238507a8cce561ae70d55855b4ce875344cdc4aea5d563591aeb1ab29d97570d444af4219ad153eca17e70aa4b535ea262cc63e1f699b5c9ba56acb84709ae95a8763175a38bf858ae9f672aa4b5a88baa9cb562cc65f35)))))))
(br 143
(br 132 (br 150 (k 6 13 0x4f57908a2893226616956b42d1742e835d6e4c8999e8c25d4ab5a16dd4b597563456cf6b2a9d54b892a68895668d75c4bb22959aa842aa499334cb6513e6d9322b4bb85a862ecaaab5c275) (br 134 (k 4 6 0x4ad072fcdb38cba97f49) (k 8 20 0x12f496244eed61ee56b5d3b99adebfa0e4eeea2d6cfcdeae216e295a5ba67579f85bad4c50812256a0f29762e7457d3b42d57bc8eac6aa2ad10b9da8375a4d54728ad3a98a314cd194912b6935d17e2a285daeaa316ba97cc42452a3a8a9335ca5656925f31628af2dc267554eeb2a09ca556fa19e55aff7b4ed0b57d43b2aa45bb44cd0b74bb150a1314292ac5244924c56539457a14ba25caea241a471314e1b285a3a8ba95344a1aa69da8450a44a09ae989ca6289a428b736c934eca8b3ce12e8b2a825d16885394c5beaa6ea152e51947519b910e2beda5a910a72a24978eb3117597a7698a85320f2391745d6de2accea1926ac9d4564aa451942aeccad3b9baa82d686724d994c541caab2384d124479a4aaa9510b50cea42ca9be88a21c635ba142dd0e2debe9d85f6a3b96c5a9685995a4a14cb955b3d))) (br 152 (k 8 18 0x5dcb413d6d6695558ce196b1cc199e1d495315c213ecd245e73f18a2ad5213dbda17b14b4e15550a2a2aecd49aaa285d54b54c8a3d44a93850b5695d2d4e516b35ce82b68e5fa7c9aaaedb1b670c2f2614f6b1848b085d56d69aa65793ecd1c4829c91b5a6455a16ad2672b346fe5e4b358c4c9b667b5c870db9aaa262a16cd12a4c93d5e54222d8a7187f55d5ae1ba8579762debd8748cab0bc72a6b2b2ea4ccf41d485255c246a1654ab456952bf345e632b5158cc52a262a1631dc248d54e51639eb92da98a3eea3350b59aaa262d765f03) (br 134 (k 6 11 0x12f2da2c6b24b5514ce6a1c56d6c499a0a92cd1415fa56999417199e267355060e6d84c9772d5e54185b847b89aaa4b13160e4ccb5a0e97d0656d7) (br 133 (k 6 16 0x5d67f59544a38102ad228cb65176da5b6a2085b2aab3f4dd35544952c6b32d0e1d944cdb45b6bf955dccad465a0a7569a24aaab2daccf4ba8955d6da9ad0455485538bb7da82e10b5a8d3d3b) (k 8 15 0x1072daa8a8683b5c41daf5915959552a1a44a8ada54e865642af474c95658d449198e99ade0ecd2daa88b14aeb2e127e818a770a663147534470a779d1ae9d99a68e245396a68b0b75ac8d7155631756bd653b3126270abab34ceaeae1a8cd4ac9ae35d6e35ea235d63a19512c5c225a29cb581dd422e063e8d7539a3899ad245496e9a9352b4c56b9595b54313335668a94d5c29dd04a89075459a2a34f5dd639a89aec4adac96d545632a5592a254c1ca4aa2accd5ae595515555929ea08b4c0d41546ea545333570a773d147a7ac6ac9475b95256483da66a4d5224d692a08cd2453515b599e975132ceaea266f35554783cd5c24ce76fb)))))
(br 145 (k 8 17 0x8750e8e161a2a6aa4a5aaf2dc9b0a71f5c35918ea3cc65f0d1455958a5152d99899ac69f8ce5d95ed7176c786bec4c5c6a396e1a6b10c27db144cda6a719c53abdaef30b13153351dae848baaceafa8e5db5d359e85154f3d51c62a8eabb5d331ae4faee621513cdaf354f5099b93d16a3aa5b47156c50a12a6624393e7daed8f031a65d95b43486a7ae1424516c656cc5571ca56a6337262315c34763c2ca39474ad4b53d9a2eab12edae61a764cd2d52c99976565e6675ca95d466a35ccd30c99a17355955da489597430aa3955943cea2ad8e28596fac93342e5ea5cd68a30d0b1ae7098735a095152c578fb669ae61cb67a314bb29cb116162581163595468a9a933a4b3457b3e2bd33bfabf3b147a2a66a8a929ab845893362976d715e99b0e1a1ca56b8c5496e49aec86aeaae843a7cc32ace1a2b161307) (br 134 (br 151 (k 6 12 0x1565fa44bca6484a84d10aa92a5dbcb2a9aaa42e8fb576ea514954d532b1061284a92d45ab145396aacac4d1a28c52c67e0c57b97671d04d1a59311ef4536e132b) (k 8 19 0x2853654a6b3b34c5d9634b0d77bcdc668d7334c383bcc5899e5dbeca09a29a89fa86ab36cb713e7b9565ba642e932b1668a0a7ec733dc24fd870b057a7eaba96c55bcb5a83472ee0e15f3f4dd572125bc96afaafb1aae5dc1d9e41cbb698c519f0930c99334b11a6a72edae6d85acfca8a82539a2af1623455eb7a7e13653a64ab5fb3431682d72a23168296c25ee28268a12f733dc627e4b94eaf93e2d57ecd33c69a825d99ee113fb1b0e172b0a2c1cdb38d37b199a5dc9fd156336dae27f4519ed77b94138d5f848d12a5492e2514e1a8945bca1299153b8af2aea92a0a6a38ec42f25da2a6b9d96ccc7193f2fc4cd09a8b1a33d8af7151424c57b99ee395a6e33c2147525461e26caca8c3346eb2d859f731)) (k 8 19 0x1092aa555459896a514b584cfc4cd779895784836eaeb5c249e96a30aa262cc67e25d3b146bf93dabc253f4d66ecf28a1e45534c15a5ab34e15fd442fe7a62cfe62146b52acbb11230a7abf84cbc16a3716a9b0c2a8d3c9fcecc526aa298a4116a5998a4b1549aa8a5f2669f98a6927e979cc5a98a7d16a62a1e620c2a8d54a8d14c512e538be2c4fe5fcd53d27eb797f2d668b55152d2aed9b42bea5e40aac93166a2a5a990891d56adb84bdc5ad4756499cd4c54f59a55d331cd3f619c307))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x2001014000000000000000000000000000, 0x104101d4509400400000000000000000000000) :=
(br 138
(br 101 (br 99 (k 7 15 0x109212b329c852c20921a90a37a7c1be7e96a443791a49aee8227ea89a6baa349f13e9353867154ab9659fd8449eac42e64d34b496e766624cbb27c3584aa40e634a54a35396638c9325a84a449f27f0f5490e990ce464899fa5a2ae12c514e29d092648d66d8d25b714f89f3a9995651909f4a97e51a9c8cccc9fa5e93c265650d2b263334661ec1) (k 8 19 0x53c1d0f33c5892251956bf0aab9986989ad1625fe548d25a766658520f7117e5892e7e665852548cdc6fa27f0749d0fa390f2fcde30d072fd264fd7d41cbf51c8397e6f24eba19f5951c93a9a7c2ed9e4c53d50c6f5f5475f8a727d47838609475fcc5234de1e14f0f1625db3c53c1c3cd2fa794399a12bf958cf43c1be7ebfae90715951e7ebf05d2ee5691b3ea6a913a4a97e589754cc851755321256a3a462c4a927e97a9c3fa4e9f8392b5547725ca90969f282bb678bb1594dd27b2965caafa2c499a38cf256992eaa413f471bd528cb057f0d051a3693b3c8cc3d6214e999fc54c3d1b21e4fa5d7e27c8cc3d82db13e6d9e69184e9527f10ebb28d1b15251a468dc9d9eb3)) (br 121 (k 7 12 0xb3ab6315c628557a7a864ce571713d22f5759495ced866096569c1c5da424ecb12ed2d69bdc30e6290946a9a330f25646c97a9ea3a0f0d163211a72b2ce761bc9fcbc8bd1c4fcec54a2e772cc5a9668da3293b28a098699cfca713f2f13154aaaad9c695c5e5abf) (br 141 (k 6 10 0xdb1b6c31628c8935fa5a4f58662a44d327a3bd17968f730c2e8e2ef34d26146cf19ebf24cf79d8cf3bcc334d42bb0db4353f4ed7e8ba0f47) (br 131 (k 8 19 0x18f3352d4550c5c563556433f4f5274dc559872b14145cde2a502b59a461d1c2aac734e668ca7a34c5458f57958abb0cab2aec4aeac72fcd31c642930b5274b942a325ad479b8c79385cccd1949d94575531c73f45db35f493a2e8ca663bd64934f8bc927c4ad28ce3c63d6493488a9418b4ab26199f5d2ba61e1d1795a8f3b19db480c73a5d124710d3b4971c0a64752d3ad0baa95f6aa4cd2f5a59dbc95530c555474cad4b9b29695e4a92e6c2555612d271ae8c50aab1d4e5599e62964a92e4aaac2491525d172711a6147556397299ac8b4af2549739d2ca97d86a21724fcd34cec5612a67aa1) (br 96 (k 7 20 0x584ef3521ea5f471d499a0d9b2678d5c5632628cc3d430c725db6539566192b71d5c36d235645da8e958ab30cb63490b571677f5d444d3d4dc695dcbc4ad4699d0dde9393328d61147435f86dcac6d9727527d8e49c8ba1b2f69863946b5a872b71cb4515437ba1e8b9a6718b09a671cc5194ceca31d4396891976f745c9f89e8b906e343eae9304798eacb4e5eab9c73b) (br 81 (k 7 14 0x4ad3d4cd37085988ef36e67652eeb395556dee9b8b34f4ab56d19a3cb45493e274b97798a132a93158e1865fbbcdb314c74285f9ee6398b2d3b833ecaef254a918f0d50a4295cbc679c6758c7484c7cac9389963d665f3b090ad4b1679d65d9726d83b90a50bbcdb4858628f2d54509256adbdd8e2665095196bbd373dc96a32cf43e8757) (k 8 15 0x30d1338c5a9865c8b963a641c48ad68ea0945f98e5c9d49ea269ba1b954c9170b1489175daa4bb2d1726398a389763d838915ad1d42e4c73a8a9434c7caa648b8912ed525d96dcc639762e58631c972ec791944caa44c956265869d96d948694722f734b46189365b08b53887194e55b1cb105d639d6c31e49715658972d34ca840967be25752371e16a508a1d98ea814c850a0440a6426503b31c47b2e93f4343dcd395a7e868c7bab8a3112b43533b92269ecb43acf74c93425c5c956c743532a1accec2ad423dd654ed2d5487bb1cdb142cf5a90f5c89888154d94752e42a6ca0a8ea5aa8e40dcc5d1525cced7e3bc558cf2ad09549195a93a20d73652268cd5c5493a5c98b2d0ea378962e89f1d50287ced1e85)))))))
(br 134
(br 101 (br 143 (k 6 12 0x97a2cfcc740d275555146c909458caf2264c1caa92a72322fd0a609336b0c740d1b4c8d225552a498b41) (k 8 22 0xa3aaa51cdb4f8eb61161a3994b1aaa3ae143ab8c3f961c7afe51c819fcac4a8a7575411f49560860a5c48aac93982a346d3226415d327194e85154955485dd1454ab234a324ca54555225d9d562bf25a5654d485752576b50e7e4fd1e312baa869913e3d956a9256c15f96bc78a3cb5314652b18a54c86fe27f234b49fcceee28f33504611525096699b789fcaca3cb52148ece55495921c584643a6650ec69dd1ebe28f2d4652318b2b486ae48d472ec96d552b9b919145b28e44d184c50c262cac4690ebb17e759789f1d44c8eb6b13e9598a3acce4ec70c59fa6618e99a64a298b691624eaa65627e6998f214ce5e484a4a8b338c82a4bf408b12e8eb5528b8d16ba6aa2a4d8c61a672b9392b20d47919638dc1c8187527495315468d8833989d3f90a314834b8a89624ecad52274a928576cf)) (br 121 (k 8 18 0x1834122c990cd4b8c15d97219abb4cd8a25cc5718a7a3ebb6992d214a127d8612ec347c5c12658b05a6718872c586629761624ab04c58fa9c96933bb9134b92bb38934ec4fd323ad4e618a9526672d12d99986a0c6cb5986a6a83132669fcae6e44c718acbad6f2ed1b4ce6f2d2369bd24aea6695ced73a39450779bacea3c6d134ae9e26ea1cb5730ee348a54baee5166f3b10634d265e266a5a151b2b24c8e354cb4a29453166296b1a58462b0667495ce2e4fd1b0ab2cc9f378fb4113f4b5d63fa369914f50dd64bac65da9cb19495067f178fafc45d73242b9a4d2b4ed1f5f852ae4b123ec1335a6285194ad21619c707) (br 141 (k 7 17 0x142751549521418251bbd4f4bd1f49d0720eb3a9e8fbad7e2fcb96d9562fd0761d8ccf05c9377528cbf614ea2a866bbd1f34c69afccf52845a2eef62aec2644c95260ac4b3294a3091529765c982db5f84c94660afdd623ebf304cd30ce383a0747) (br 131 (k 8 18 0xa32c4ab264cd2844cd2f505a67d9de2e59e719862fce32a454b4ca1274cd2c42958e779f671b1458942c34889fa77592cb49505513ad8c90a664993749ed638e7e3c8c733cbf5288ccbc97c8497c7c7dc9ec65054d4bd3725ea0c7d2723f21e285fa9493dad3f1e450a7697a3e93d8f6e13a5894b49504bac8551d492149d3f22ea5a7697a3e93d8f364bd1f49d21c688ca9b334bd5147d21b8a7c485d628d9e152bf2ada6668548f2a524c99112a8a7c2647952942756394549d2161d54146c1718a33ad8628ceb5fd1c0a344aa2a9638c728cab5c828d72c76299a608c747d7e55ca12831f699f628aa14ed872b) (br 96 (k 8 17 0x14653956c749d1730c47d4e43bacfb36c5398651bbc8fa5c9798e779b6bf1b65992f47d4e36ceb5f88561455314952ae9992e518b3457788ba3f655145fb14952ca4ae557dc68bf08b53a14351545fb145fa56fe4b52347c96a5f17b8a0c4ce2e8993f9696b5f4db292a2d1e4e2cc93a3ed33bcdbab86917e63a8e7d91a6da151f40d3b97881c9d135c69a9f25a0baa6e25195a68a1748d5a52a62cac8f94928aa1c7c314ec96a3e5393503328aa23eef40c933ed8abb) (br 81 (k 7 16 0xa391e5fb1d4f05ca92bf2bf6138e5a89a46ef17691a9e9bb3c699c627c4da6ebb4ad9e1c72d0b92a65a62dd438e5a50a776314e7913ed34ad8e13a5d9725290aa298b2d25aa113a96c0d49779450ef4c9725498b2d25a771277199f3b5257f2f19e9b92d4cd37778cf40cfb38c5db6cd32e4a393f271674dd3b44d2bc392d4ac6727b1e5f5719e7788510a9da9281a94c3aeab1b165f4d) (k 8 19 0x6946454a32348d4228a1b294a0d0c55558e3f92220d525d8b93c8351a44f9f8a1698b2d8d7f4b73a49162549655541e4915893a5c9d46a06875514c5244b12a49375152508c22c48a328912e4a13a92a5298a5d28a33cc7629475284e956ab4d18e5c84eb0cbf2aab1284b93a8b12a4bf31cca47c3a8ab48b1cb952852b1ca12acb12a52a9913a4898a4a84dae5422e495314915594a2e5327118e34d3e419222a4b1284c55d854b1c8fafcb94c9ec5f92a509564e9866288351d7231c9f8f255b3499a74a52a46392e54afc4eae53285)))))))
(br 132
(br 141 (k 6 10 0x12fa4a8699bbc43e9214aa39674940e9b370cf43e9b1947c5a98a51cbb6d8bf26ebb12aad7784cad4753159f3d) (br 101 (k 8 16 0x13d4dc40a5b2b256db48c93ac649e0628b031cca0a9327292d30db4fa3eae5d89f2ec559772b36e5ea182b67aa2aea97a7d2f1f152669666292aa284bd6b4fc7d2723e9199ec649eaa315555142868aaa8a762e542a4ab28e8aaa98a5d18aa2df656304a13a8c523ea10bab2aaaa95db1c2ac9f2567eae96111c7d47d2f50e5612aa9256c163863a4e4baa4a76dafc154db2eaeab28fa3285faa50a4c8ea1d4854e89f146b362b3c2569f9b6a497495a468fe557da2aca36d23aea9a5752b36e330f) (br 96 (k 8 19 0x5f481185525a5655413a8babea86b532a55d2fa4b0a2cb14a909f8c5194ae0611e9fc7cb6685ad5667618f574dd334ad614992b4bd61a4a543098a9e89598b575cd0a27b4950c91a2f57498cba7eabcad2f4cd195f67627b3f1349ea3c69b06b193b41a472f13d43d2f468ba5ddd42ed0e3f45095a56ae89a6e99a32b09192fa8cd251fa2db45045da932f8fa668c82a549a38ea28f574f9771f4ccabac3279ed944dd458ba3211981926c527649afb4595863a4d0391d74779b66389f2ed475c45d9d6ca50d191d48a1b6451d5752336542845d125d4f59521565a284eeb5651d48562cb4bcb0a49eca24719504a4cf56a48e8b4d) (br 151 (br 86 (k 4 10 0x23295ad545779038ba1ec319a61b4c759debf) (k 8 20 0x24469284b2a74cd294a90c55468ab29139e965968a927ab528c5da944a94a669d50fba8d4488ea879456157559495cf4518eb2db094cc2aeab2a5bb12ca59487dd46a96e745296a40d4687851d151959495a273d1521acb6c261575465652c32dd88a2a828c8d52dce99c8c9652a2b2d16c3890c515542315226694a2aca32d4cd296ea595191232dc492440c819428f5a92d11e7740ca152a8b4d0a8aa55925749505711024a8c262e268a58d4743d3dba8b55d545a68a59697433d6a5597ea389d5da1e284465477793e6dcb53b25696a4f03519c416a27d8a8f5d93dd492d5145d5349fb891723f03b18fb87945465494f6567b0a33bd7e2d4d3314c3a28bf3165a8512b52a1e255525749525a8faa57e1d4bf66885514656184f8ea48a8e566573d0a99ed049ed156a99)) (k 6 15 0x5fcb53b13d515de3bd675f8bf7ba9f2b4dc6397ea7c650f48c7b94e558a4cad134653321452cb487c7c8ca4f4d5f889a3296a9a75a3ebf5d8ef4dcb345c77a074d6184652b77a4e8bb0eae2fda6ad)))))
(br 140
(br 150
(k 8 20 0x9d2e595292ca9d44493a2e8f31596555ab089260a9cb8902991215f99f5d1376da06c325eaba36ef1595765eb0858d253152de7173add43a8f719657582644aee24c2752ba8b9b4a19c432cc33ae6450cea6598771568f245c779366531d121d430cea65ab5322ecc332d225c46d22e7b99e779d53a22e6d5c88b9debf32c9931cc117156ae50b6519e122519248517e63b054e17e6399f4d183ad1d56522eba306664fd2f618539ee5fbce2ec50cbb2922a698a186ad23e2eb2d953cd17908b13125d656925370b4511b4bcf31c4adae8b2cbd1b3ce66102ad17ef35381de79afcc733ecb5d4c8bb0b338d7e62bce2ea5)
(br 162 (k 8 15 0x2625fa77211ee77aaeb297f5d17e67a9e43e6e176db2cd1f43cbf3acc356d0c18e77cad3d48eae50d3d4dd57576ca2146290ab2d0d57a492b4cd499d8b56154945d4f50e3ec127e6d95d525314ed2b0ad2c54e61c84bca6247b6e1e2c2c510a95256c1265336390f25cbb678beaea46acaa753d958fb2c908c72933323e65a925267b2148ec63bc5f67aa6a4721a3c1c7b91f4ed333de0657464d07b3a86b7a6f4940d5747c34d2aaecc62e32d3d4ee422af1714f69c7e56f3) (br 158 (k 8 20 0x2a697d252114f2655d30e3683a5e65dc41871bb8a9230d8765424a9e437d11f4ed49b8971524ba15a4f9e6b1aaf4f182a7be85998e90b2c8d98ea5a431f18f030f3608cb56d272a9505a55d18a92c15d4714aa9b8508dd2571bab4a26465ab4da5253a2b4b93dcc333c60bbd4911f56972db3a8ad274995c4a49b6751a8574eaad15a9d5348a23ebf32c5694b5768e79b049d4ad9420771695321e699d6883a5e99ca820522993cd472eaca08db6c9f485634bd073ce3e3bcee9dafc77a06c33355a41cf324d032928198e4bdb765292c2a421eead46d2f41ee27509ddc5222fd5a2fde6d0976ea15a4f9e7656b46d9d4303955d692d6975822426798f03595572433b2ce598acad3a564565616d64ed8da7b2a3493b49a6ad4caacabe92130cb51a92140c5c96ac7a68ba0a72d5337bc0c99b1d82c5) (br 178 (k 6 11 0x206a4966f32930732c32eb34346c2b692349972f055d0e06498f3a9cc42df99b6a263154f2f36d8796d3cd13718cb524ef978c321ea3ae37953d499d865d76634d) (br 182 (k 6 14 0xb1485314ab6a44e54cae1498dd479a0ea50c14e9625a6f212336d6b9b99698e6498c844eb125aa7749ba949ca8b3cdd214af0a2565896a4ed254b4d) (br 186 (k 7 14 0xa1c0ccbaccdc43cc73159660a0f3f46cac9972f48448d598199565cc450c40aba34cc521819374852fab97134258c85591a67650d2f4ec691829d2778da495729f3b524a4a42891de14e55b0cad2e6429d332c2de50a0cf41d96a492faba7645c84bcabac72cc9b9374fdee6399f036290324d3b09d2d4eeb58f381927492154b4d) (br 190 (k 6 10 0x495841634999a4295a639529290e143053f46d23a4903206c132e62c4b144eaf24ad3f46d3b04ed76068dae69dcc58a4ad314ed4b4d) (br 194 (k 6 13 0x97b0450d82839969fa4697d65212c62e4cd265125af1a29cc12e4ab4eaf21e70310e2fec675b3e58f2abba9c59b0c9fa2d8a1796c55d97a6f5723690a47031624eb1aaeb2b495a9035254b4d) (k 8 15 0x7729225e7992a60d5d4940eb265e9490dc49da9213a58af35709d242b1dac0cc393a48431147b896562bccec97a763494a3053b495a969113a52750a65d343cd2f32e9260831e0665b06b2b88b985756d969dc84304f34fcac8b19e7bacc6589891695bcdee46d9f0320e6590732eba458989175dbc8a4aba10b05075ab1c31eae304f346e0627ea730cf365832e434f5e677b5a6b1432e42256b527e8dac6b4b1489a484c52b43de68dc0d812c2a695a609262d5073491349027cc7468aa489134d3058acbaea3f952b2988a4a0665967334bd31ca82c692b8d8445e0665b058a4ad314bd574ec32cf3959079d87b98e67c0d734ee62196c797b1497a629d94f61d215acca206abb62b561d6b42e9465a5e4bc85a4e569b8d)))))))))
(br 144
(br 166
(k 8 21 0x4ac8521e63a4c56a5e8dcb4569523e8b94e81e9f4589852692458aa45f99e63a249d528f32b4ca2fcc331d9917246922529843ef0bc90691deb961a750a9e9073cc5f986ad614799a43bd863299e5f94a17f073ccd2b12e49d5a8f72674728e9690b2f21ea3c6c27e96cacfb2cb2d8b49091294816295a5884eb0cbf33cc7335952445d29256b4adaada2ff0aa515da191e2b4a57dd1429522c544856ada3299a62a24525a8852d4d25b5853c898a82a52929893a63a14b554e245c922548b32ec4493aa49492744142aa44886acd2c4b9aa8ca20e5ccf49d524b12a56a292c8cbcf346d4a27aaaae2ce8cba490a8920eb962da4a4972468cb569223298552a8a10a67ae4172c3429e53a2ae2e69296cbc5253163b2c55cb25cc1d8a0f35a88a3298a46a8a591247918ab6aaaa4a7696ae56359)
(br 158
(k 7 15 0x16d31545554628ea4a99a5ade440ef247c1a56a3298abb0bb7123e61d1e362e451e3f691958fde493123506c62fe8ebed260e5245493e38a5555274c5658b9254b5275e77528a4a96a09ac08c09148d5f68abade475724954489220ea0afbb95e46197eb50c3468ba30cb5bed15555c8504a95f9969517e54ad46196b45152a0eb692ad)
(br 174
(k 7 13 0x7151246d073ab2ac52a481a3679a0ea514a3a879a0e65de531ac8c5a49523485265eaca36799d45255997a3665a0ec5294a924dd46254a18a4e94b89448b23496a0e44d27441d8a3cd6a59ac86296b9d566d27114a4ab3a3a881d0d553eccb41ef25575231b7d17665b5aa093a89a4852e249232c3a89aa296a59276b217e55274952d552ad)
(br 150
(k 7 13 0x624792a4b9282b8aab47199aa955a18aca8eaa924aa974316aa85a4cbcac941a48a0afd332245914ab9a18699149d54ab44f91e539ee62459564a5112a92c57e5989d6199af31522b6aaba8ca56549a298acb133525de2db418fa631b)
(br 141
(k 0 0 0x0)
(br 182 (k 7 12 0x10aceaeaf32f227692acaaead0899fb02a099d5f5ad656922831f67549acad3072ea6997da4892348f22c4d327479acad2cb186a991a5192b799898394130ca734d96314a53c8d23cd71505075c8d2b3b792c45296225465214a54498a34e269345) (br 186 (k 8 16 0x314b16d5851534ed47c3947c895bcd94a47c79cc72a58d832af6b4ef8a2c4ad2a4a523f95dc8cb2af1f1974fa0de4215b9bcb0a98e2458b1a628f36356354f2abed245a972528b51741551a32d2a590e44914a790f2b95894356d4962d64619710ad5c8f231159504eb9d1a42b6068514f51f42d6a8357103216b3499794929ea4c0c97d0d4616a2a4b56398a67c7c0eb41bcad3571c5674a9ad76349e82acd260e0ee81b0c4c5418f9414c692bf7986296256974a4b32acdf59755) (br 190 (k 7 12 0x5250355447d3b5f90f2fcb54ed862259aad0a51c5721412d68b1f15a42d253b5f93b40d8628695aaa895a59af308fec48f952ad676f2227125e59dac856962890c74295aa9566aa13a85124d31455f9c661ab589a4c1c2755a388b1a28a4ab254ab52a0f29faa45489230912ad2750acb) (br 194 (k 7 13 0xcaa142d14120656692cea3f2f08a52c1c5f99af313a6299ad6b2d0b551455c879d0595cc821e452965f555c6f3b1050e82d0a26f22e4a5cc8b12e6b260559a484e89a4554881a3452ae2892f2a917254d6549a2ab42255956ae389) (br 198 (k 6 10 0x47e823cde447cadbcdc40852949aa9bcb03890cba1a0e0f222f3a4d3163e95d64838f3459ee69b2b4923ec0a064bcf35c95232ef2125a1342a1ae4a95683cd07ac9d495172c5153d16873b55) (br 202 (k 7 13 0x2628f9f6850cd42bcc2143dd4542c0e5ea325656549aa8bcab254d54aa93b4942854a146947c6b0719a629a6184891a47930ea91529d42b2c524cbaa8cbce9248f99d7994627596839c413a85146ceae4819466587183d66aa6e702172acd56e3b114944907628839e7495e56389) (br 170 (k 7 15 0x791e6b96046964541062c7cacd260e2e2a0c1eae11fbcc0d7355d49157b193a9fa936950495ae68fa0f71978c32fde62745d65a140c485b8943c088510a504ea89294a0eb42e48b52e86f211f3a96483e0485124cbac889175ad303415649d5498b0592a6f3592742c49da0e0591a4ab45685cdc4c519a4a96a154b92d5622e58b6966549163592e85265e568b179a0f5915a83dc4eb9d) (k 8 17 0x85569620f32ef3a5d08a4aab485448894689da62ad528e2a776322c3ccbb9d1a6ad5487991a4a98a52a14f37972441ccb2e94a6296b55c2b48544b374341cf312f3de1e41ec679d2458d473cd12a514a79bc856a24ce98b49c0e241970728f1f02ff4ec4d1e3ef3bcd0447ccb41ce28b1cbe3e43c913ce86852c4286a4f145da35b52c952adbc98a05d2955b41d524d16262d27122e4390925cac495b173b59052f8b4347c8d08d1b57230952114854485a1ee4d2eab6f204d2e84d4490a10a5d3cde71371)))))))))))))
(br 158
(k 8 17 0xc513e6292f50c4ca7faa2d55a40de623e9da06c12d4ad284b29523691d744bc6950ccba395a50a5623e8d996ca2fcc75a91f50e8a4bd752d6aaa912f5d54346c50d1b3cd3260a56caae8a385acbd3e5daab654ad5213365d6827596952a4f3beda418ad2b1b0347ca9938a69e72753cef9992b40cb5c7e7e2a6d2a8840e5eb5594c51035ce5ea1c8ebb591e66291b30552b90a3926b0d04fb32856ac2d4dc46d0c1328baa2aa5721825db2cf311440982c55545868a4bd813a98b710adb2965b0965608aa156aaa918b5dac8abab5612d631c5cb0d5d3ec7b9de63d04eb751415649d6086a2488abab16932d)
(br 160
(k 8 14 0x2caa90ad3ce4e2c6bb2b4f38da6695d24ac952254a5ca84ee6469184a9526ea292dc932b4c6d13b28c162d7497a924bc54d951f25f49939653ce7e998a9526ba149b2aa4c565949a6d544c90332d1f19e4d5a48ba3e26d955262abb4513a256b91824ed24ea5269a2e549ca8f3d699a152a6a7445cef31e9256456d2489206a1ac4b252559189d6ea4c449ec39930abab5a5491358732d4ae4636c2b6b32aed645ca62ac9d6ca18244962752d6918421a9144ae4649d343a8a3a468922a9b8906d095828dae41d445594b35962856a25592b2992e458d472ee5e4c8bb8daa54a2c38956d31165b0d668b2d)
(br 162 (br 152 (k 8 17 0x59479865984a88ba584f36872a4bcad50d9b20659bcecbd54c8ad50c81bccb2951a41e98abe8a18b31a5e765544c54ada4b90a581a3ebe8779742d2957d0ba52d471211acb4b44be0649982658e72a36d0325e7989797e8560c5c8798279c9d2d0fb97c7c3062e96a3eb9b28cb3cc42ac20e55b6515aa8e27925f51f25e0f5e6a189b6532b5119755b4aa4b2860c5d6148d7dbcd7457d53594296cb7517eb3a5a95a976b79891de44aefac50bf65cdb38d8256d96862d7511235aea39516bcade4ba9ee60b72c50a8a7f6b36ca5879e76597d240b595aa78753c91aa77954abb4d) (k 7 15 0x7dad6554a5c292b45c3ce568fa9b8508fa2e4558b1a62aca5cdb45898b55b8891b1ab2dc47da2ea905d95a2e6db0e24b09628faaa62aa247d6554495aaa478b28fac553590a1c692336d626041488a30e34b59f6c4d443062e99ac4ba4bcf32d7516349588ab1ca879e554a3cc244c12b72a1488a5094ab1ac98b49)) (br 150 (br 98 (k 7 14 0x919157109348ec26d1828122e7d840924ea28432d82892284952845214d246d27a691f45c69b8d242294a1c4da792e229a1d48553582badc4b22cab6964da2cf9d5b5374c6ba19e8f8e263b2c8f1e6a30b285cc861a0495a6e98d749207ba44a3799964921408a811b47d214b2ba84527432c1a4d6428e5e2e24f9654960a36b9) (br 82 (k 6 11 0x595614c4b952431cd32acbf2e51e1d483564a9123612e5332f0812cd3298ab22fcbba49175cab44cd171c57656a8f1b133264a71024493154a931722eb35f99af3) (br 170 (k 8 17 0x53b1cbf30c544895f95a2658e3eaa456ae4265538925e569e64e84ccbcf313279aa481b2d642b6a2309124ed242c62693943c0ac298815a8927503711e4f358456cc469c48b8ab49102c8c3952255abab12b12769215a798569632f22e95a06f32ce6458dc419659588fa429225093b49ac8acaa2a4cbd7275065a84ad2fcb0ae2b11e7a94c856a0571ac84092469224352849da482b54e77b0ccf13345d524cafc2247565a86c742914224a95f9de55ceb31cac952ad978a4ab68624eaca9ab0deca4d5d3331d9613b5909f2cd63492a5e655) (k 8 16 0x60732624b9619f751051d2345c8a89c49736d050ed67da2e455371211475ccd848b86197e45b59f63046113acb905ad08351ca8fb6369b4913a525124c5492269a2e8c69724891727d624e8b9574292248112713494c44e88f89b7dd24b958b6a292f398d64a4aba5cd84eb751892a599b88b910ac0e17525b51f56d43c8809fb89e699cc8853bd43c49b427cf32b5326a54314aa6c213ad4aa4b9576620f3216c247f22a9204b6a5eb0e655dac8b909d30532428bb5ca626d199b8b224cf5298964ccd655d128b956489a3eace4428cc74cda954abb312e3611a8c4dc4b8b52a9113b59b76102693b8954cc4585312c2855490264561ccabb59228ad3048f93750f137109949ad66dd85310da44d994c502aed64c2989666e246f5236d6bb0ab298ae4eb65)))) (br 170 (k 8 21 0x29f0f51c87ac663c7d370bad3d37ac8bfb489554c9d13053a5675185512745a93ad4e845feb5654c82fcea992d4ad684295329d59449316b23499911fcc999c6b42b2d64b235aca850e24eab2ab2991e469061594754cab3694a8528fbd6b2b5111731ccb2e50a5a92a56d944ca75522b49d13a69a56c35acfb0c59fc5e922a5490a932f33a1aecbc1d53256ad23484fecac72cabf2eca893ab2b2cb2a8cad548a95a57daed8417e7529495c48a565565b482fcb34ce64c50252ccd34ca54b2b4259ac8c5284b296469a485f93e59d257229ccb2ecb327e99949a8afd52f31275d54b549274acc5ac8958b230c0cc5cc9274be934d) (k 8 16 0xbcab303207993bc04d4c93a34e64a981a76b5266ca8694e8b5234c12b49dba82c90a1cdd6f34915aac8994ecb5bc85ac0c95ced5246cfb655752a57927692a51872a74f54933bc8b19e630d33c6c6c5fb2e6d94b27a4d94ccb823484ae9ebc89a52c9c5fccc2edde79a071b236979ee4bd721249d608d249d1bba88692c52d254a9213b32c491e549ac89dca9d6ea43c54ab48793c5f9825247b2655a75226d322ea1a9aa7b28f346c5699e146935f98e991424918e50d24286c75d67649aa54a1739594e1954cc0f3234af254895a66d22b6932f0d2b2a7649b0495a27430c1a48d254ad2ccadb1b5a88da4665b04a51834d2845d8ea58772798a75b61e3cd0fd4a565373279182b08cb3cc5f62e91a56c1536923c9a58b5d)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x400000003004000000010000000000000000000, 0x104101d4519400410400000000000000000000) :=
(br 138
(br 92 (k 6 14 0x1675d45bd654b4f44f1ad2f28a8c85351519acaeaa5a7a97b3c19f1f26c8f19ee3879f6db3ac49dca8b91f6db4c28d4249d0752ca39db0c21e60c34ee43db64fc9fcec2de1e83c7d3ebf) (br 117 (k 6 14 0x43a741c42b18d0b4f89d42c8fa9d52bf2ac5fa1693a2eb3216b514f41d3348d2765adcdb0839e4bf4bca34eb0cd3) (br 97 (k 7 17 0x56497c6457e6429d071e4874bc3fafd960f243a5e83b2cd2565192265a0fa9f2fcb357a74578b365ad497a7a9383ca7c774346d2d4870d6869a65dacaa210e2ed65a9c086bb68af3e845c3c6d55e625186b28ed2a1) (k 8 22 0x196b534cc1182a11526997e5b89f29d823acc4438b35085b94e5996a87659a62d47367841d0ec13ec9c7b94eb182552f98a4f0f25e4396cac90e939fc4aadb692b24aa5e9fd159e58c876d83d9262d8fe7d054a864fcc53b49eae4c54f3f84c5524f9e49eb0e869f6db87b2d3a518cf0f74e8a949d9f0f1a95c59f4528d664c47d10d22ce56c6b2b4b2cb3508a104a9b659bdd07ae945a390d2cd2ecb5a89dabaa795dac86daa68a0ee4aaa4a198b2d6e57451cc52721aa19415ae629d913892ba22f0f98d64a7a765ba468d9458fa5e1f60f19608989129de25594647b8f73f94ea91575a4a343c5198a769d02da2ad4a0953075f87f514cb2fda6af0db21c27d0d65a755e2742a662a293693b3d6620ecb19647abc9b5a854abc32e1645cdb388fe2bd3f54cc57e91))))
(br 140
(br 158 (k 7 12 0x58d331336bd5d5f51ca78af22eb254d5751d4f98c7c6b94e8fcdc998b926e9e564b919f0361868a74cf24d339d8b9654c10b926cea2292ad117d4e94f4f98c3c34662305aef705f96691988d15ad5753d335c96755d472b3374bd870b14f25d5e53d7240d436184ec0daf07) (br 68 (k 7 11 0xc30c3c089a2d1d63ddae619a4578e511b6b3e96b6d47da28c6c105fb5cc33acd2114af194e53ea7460425a2aea5a88fc0d0708b0d9c96d17481b4a6d895750da651b6b5b88609166d1b6b0ad48584a60dd4ea30dcab9) (br 78 (k 8 16 0x388fe28ccb2ac6a0a84abf19467acc9990f34e3e818a31ac959a6bf9d907c08b5a673bb690d40ec643ca32fd2fa7818d7e5b99e7598ae52d14e51d314ed9633d665a96e5c91740cb32a52f5f9a6af1338790f839070b46996899a8f0f21e99a5e5f90f0b41d96163a7aae55e2e67c2c43eb28bccd47818e357b0c9d8bf4bd43969178192640d43146468f297d3d3b8f8bf41d1f45d2fad81857f0753c7945d2f99bac4f94647c24d7e51a5f3386a2e2fc5fc7c135473351c8f818304af3ec35036053116a4d23deed7) (k 8 17 0xb4269a442ccf38cba368cab94c434c8b2bc81a0f5d3957230d0b5746d216b96089b1ee693447d19e71ae531d09d42ce625b95619696c2ccf38d8647ccb24cb37583aa76499c6af0e24ab3c8196671b0ceb0aca8af74cca288acf81a2ed75a85d6d6319a3452723acf720eaf30cd7a28945ae8a31984751337595e6b987590fe718c3228c21ae68bdce342cca08461468345ee9b4a8af30cd73acc58217e6089a2fc4d488e731026a7692b3cb7304bf87a2e2062693f317ba1aaf13b4960686b5c2fcd13061699bad521ae6997e34cbf23d4f1f4cca7adeafaae36d31a3b3ca590327cd15f94697c2c719465f93997c1cd2aea3ac357365))))
(br 134
(br 78 (br 90 (k 5 7 0xaf0af448e2599a46197e910d733ce22fd172bcc6b9) (br 50 (k 5 9 0x13b35c85ad2a0bac578cf28d875915e0bf99b5cd36d19e5b9866b9d731152072c3859f46197e91) (br 34 (k 7 14 0x599d63ad96af266b91c699b0c619d61dc8f6689dc7ca733d7238cf798adc668da5c9d6998e40447d164816695e618b49a5d60b268b3479a78b73acaf30eb238c57b3c52c9f579aef7989fc2acc12dd9ab18c3a7a769892d4c5171671f7585f96667c7d334c52f4ad175cc2c2bed2cc86deb59152d2f5c8f28d) (k 8 16 0x4c447996af33cd115e35946c31d6334c335caf3f8a329cc6bf276579861c4210c4111659a98adc0d3694e4420c8db2fccd1c852b91514e6ea4ed95c8871b0cebac8148e27db6867abc8dad2c33ad911e6622cc7f2bcc30febf488318b24fabcc330428aac558e45f9c66787225c2c13c5918d5e68916519867111e5f89a288e23cadd9a25e344b741cbf269074ac462dcbf18c7c5fa0f032bd7235035a9ccd61946074d718d7e0a61c9f44f0c69f0448d1c55e1a4710f4cd5b83891a391a4295c9994e49db2b910e36195e75d6430cfb6d0bf0c63e2fe0657ae41d7892e559bab722167ba82b0aa275196618f7322bed23df23310af304b93183a0a629044fe5b8b91c863268a21726330b346a150b91a4631c479334a9b18baae469244793369e134692a2b4ee59d5cc8daa36524d0398866b2ac4d8555595714c67725)))) (br 68 (k 7 15 0x186b534430461124ca468da4a8d73acc35a8336d1d6c2aeab6896f25ad5d712b0834baed20ce5461ad69f91e68d146095e3a9f45b95e343891ee99d8475adb6923f3923e91d456a47ceb4ee4a12634adcb52bd2acd09cb0497368bad68631b56a0c6b51b59516a4595f4f4eceab9) (br 168 (k 8 18 0x8a388f240e44a988a9c9645cb6c304a130cb746d23668cd30ca1ac923988a733d726d19a9d9d6332b4ab2cd228228c2cdd48a93068a4ad23988cf24d725d07299a1e98a463065aea8621427f42c71172334b9578e48a28457b3449ae4c3269f44c46aa29728d14f669d62a4cd0da459897325091a3ea0adc2cafcc32bd9a30d42334af5c9d45645907a26cc47d6a5524c5826516353c91d653b6692b48e8a15ecf24d72b5) (br 178 (k 8 17 0xbf2bcb3304d12e4610f45c822cdab9309142d2bf33c61b4ab4a62d11a9425a5755c9345a732369725853123e7b9c6c2d654115e75ac698b13692e49a66483da4c2cd09a4897219ea9304b9a2baa247451a4912e74a368c28d091bab325c87a26275da4668f48b251222fcd11d61e8d148a624d54982309944c582cca5423e91d6467a8e71a1731504186489c459646b2b0e642be3f69668acdd5722e54266498da7aa262a0b324c6d2cd1e961505315a4b9284da0b72fcaf30eb2cd5065a75) (k 8 17 0x1894e4c8ec6b2be9590af8fd8ed25a57d98b340e22cd6430eb39115938e259ac2a832d0af4b59a10969625391b42d5a8694c52a468ca565691599d9d69896c29cc646d8c5a563668b95aa5a714dcea4e4952345d1949d97275a62ac95963d37c58b9509d75a334b9172b5254c7ac638a6e75aa8b919a5c922b50d285a548d1949889b236c6284e29b9d4a9478cd68850ad45d23465096d653158569c787b94e63236c62e4e29b9d43a9421d56a329528f0b93ad54d11c9692e4a2922b51949893b4c4b6b18b48f4912d52d3892d9b9d49ba1)))))
(br 150 (k 8 16 0xcf579525594e60897b0ca92dc57bde4e2dcc199a8f070c151a6648ac628c9193a8a2acb3305d62acc161541668256b297b5d4515960bacacc9c3453a309593a99e44b0227d2fa8b360e2dcb32bdee2dcaf7dc7c40dab19a615fce53ee3e47e667bc5c47d337d9274dd3b81c6c7591f608fb47d4366897b0ccd508aac9c2cecafb1555b59aa29d71f4ac9ba3fa124e62d552ce56334b32de3e9d1d647c516e72795ab69bd46b249c93a2f372375556c2dcb393ab6fb1665fcac2fd9a75c7f5212a2feb2cd13747d6e59c9c8fa86ebcc8a8c9c91275530b) (br 152 (br 139 (k 7 11 0x5095ecd2e41c68f8d732d49749519440e3e16ecd284c17b91f286167513f46d0f0b93ad9b0319aa18585fcfc3a99a498ff033ee3e55c9347dc63349119ab08ee8f94eaf182b3206348bea79365a45157afdef6505f96eaf7b82e57e7b99b03859c63ec599575ecb95fc0e3e9d) (br 133 (k 8 17 0x12668afc29da251942c32e428a81a8d7e5093f58c9728d4543d6e558d31032d8db3f43d455c93f2a4ab206b3515220d33049729d3e4ecb4d455251afc5f92eab075206a32ad7ecd1a2459a6b917e4aacdd71f0d33dccfa788794666b0e6e12a68b34b919e4aaccc18f8ab0fac12541fcab514956693ab712ab32a5960a3618e62526cb90f44ab34a89f543270b78fa765089bafd2733cf781847174f7598bf2dcc162475937511349d54866d94614f52b1b19e7b865a9c9733cf7938f7aea8b2b) (br 125 (k 6 12 0x36c95344a92e41532f254cd67a7b1b4ac275599e9c7270cf38e1f2548c6799a559a25c9662e4579a25cb361f1f) (br 141 (k 6 10 0xd74bd274ac6bd6c276e6d489d328a91fc9d5fa571f19e3f93f4993b3d0a1718e3b28a8a358918266d963e30cd19ec3c57582668913361ef7) (k 8 18 0x57a4e97b3c59bdc4de4e91a5e14eaf2ccc32feca4bd2349f06172a730c4e8a7b2c9429d96a7c9e8e25f5d14e4e972d1186b2d3e7a1835729c68aca61c9c549a261cbd25718e315e66c9457cbdef0f2a29e86693f4ec65d6a744e8e5a115729f5b5117eaccf53e1fca727e9dabea7b42a295729ea29ea7c6597e9d95c9ea9ea29a4929ef3627eb1b621a44dbaafa5ad3b51eda33a34e66aa1ced29d1854568432c937595e5c96746d47122cc5f982af1cc5797e65bac32d669115e6d92acdb2831afc33c9d5faa4d328453aac57956cd051b5c31afcd34e87d2fd9e4f52b34d26b9087a756357a7a5fb2c29e22a74af24d7eb30a754887aa53a3a91ac1818cd2acd332cb31aebf15e66c3def1f))))) (k 8 17 0x9cb352714e999ee758ae9022fec6d729eaf17269c9c1fca95f996eb1569395e2fcafa8a82cd8f8d730ca885cd467a7bc9d3b8d8cd3acf78bc0c5a9a22a4d1488cb3e92f28cd15c97e33ce36199915152cb5c2ade33da472ce428d332d6a2b8a734f27ea5a663ce059a47d032a47ba5f4f24dae17eb93347d172390fa651039cae2b4a452b2a67617e548ff1f24ca775c1c35ccf4f9ca54a368bbeccab02539225b97224595605031f4a12e58616a5f9ec39244b9171687329e9238115f694e59a4cce34f4a5a7b691b666ce4618d15cd464e2d31f545d70f))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x3004000000010000000000000000000, 0x4104101d4519400410400000000000000000000) :=
(br 178
(br 172
(br 134
(br 138 (k 7 17 0xfe8fa8e4b9ee539435453aaf12257819c6598a4416c9d659563dabc5795196a769b3ad52bf22e8fa46b336c2629d5790e7597e4dadca111798a3297ae45996e21eb4a9e1e4872d8fea2aa4a157972cf10f989429d9728ca5ec3) (br 74 (k 3 5 0x32c2172d66e2519) (br 114 (k 4 9 0x11944d4145c509525794e618eaa8cb523) (br 162 (k 6 10 0xb922ca1a168c8d7245522831f48d2da8872851ae6785233d721a97425eaf2ae86286f733d6e4fc795ae16a8b34758e342c4d8d23995ecf548d130c7265) (k 8 20 0x3dc55d637bec4e35750f89cc40a185a8e719695f4fbbacfd5d43e6216e5997f0b52e6f1719e71c8c9fc7c7b9c6504e3918d12e45ca163f511ee87a962e479e492f52ed226e8fa469dc0c9da474b1d657c3cea21667cdd1f51d234ec2da8c6428dee3de1667885b124d0e49b5459a344c333522348cb30ccf1866599f0b544678391c557859361c6a2cd284ea3449d1a48c8e2a899a750acb4989722e6a209b3ad7e5796e6bcc4b91c853abcc316e8cae53a2acb70bf578b74b519619229d206a5a7e47ea223f51a0ae4ea351c67ba3eb68aecc54b40d1f8590b0c3859eecd1a42be3e7ba1650986759692d48d1fa88d130ca5aa2b958632450cd2164d9d65b5512f23e85cb551465969892f47d2d5449b5f8692dc7310f3c9eeaf1192dd3f5790e9d6790b38ccf619131cceb14e5f946c32dda265)))))
(br 138 (k 8 16 0x16aaba469791699cfc5b459a3f859f861acd166d096a471347cb3186599667f990a8cc5436167f5d0af59aba899d69509126d9e5f9820cf34cbf2b5362fd272acb333d233113b51e6291abd1f10efb09d57855a448726d7e5996a262732fd6f139faa48fac24b6325055d989273ad55266a3cc61e332c2abc9b2e5f62dd0f47c97a768ca5a98afcb989b6c5c80cb3154b32c2aba83a6c98ae58215e10a96aa5534dcc54541cb95f9996155d61c5c25e9dc3cb924e60972f78caaa0872864e69ab493abc912e60e49cc32e53b4cd237d8ad2842755ea92d2ab30cb32e626e5) (br 152 (br 174 (k 8 15 0xbf2321671934e3e47e2f0322e8fc2c6893b61c3c38d7e6b987130d189a5a91a323461e42cb92171915f0f2323f93723819192dd432a3136d8f738d1f17e619830b8b9d426d7e579ae6999e6190b608a1c3d2d47d19187131a2458c181c2c5798660c5cea1519e22f0344d7244d8616e5cb4487b6d1719a6899685987033a89448ca94fd17878f72a31f8986096f1f44d5322ca914317858a89a6a1a7a9d22e91bdca728669b3c608970b818d4466063dce330e2685a1e50d1945c30632a1c0c4fd3e81c2cea4522e1d53d85a2695) (k 7 13 0x43c6dc4d19186609432d24617cb78b9ee7d8b78992747c81c8d13464ead111f48c9fc4d6d34b192268fa468c8a72ccc3274bf8b8a781cb5a285068c9cb340e162670b8b9177d853b063dadad187a27550d11d5198f8fb5389fadcad2cc758599e3ec66c2d139ea548b8679970391a3226c91116167d89d5450b8990343d0b44eaa45d0b44d2aa9)) (br 156 (k 3 4 0x47cfb45c7baa313) (br 158 (k 7 15 0x3ed734dcae92a689b672c4cb6a4e2ce171f48c8fc0c42d7b48d1333dcaae92781c1c4e8ea25a99dedca6daa655d45b38b4972e5d6b0a3444d1cab9516ba574db3292a49d5d2bcd730c39606a2a0eb96085c9a6e512ad136d5b19) (k 8 18 0x499b68b90b3de065acdc40cf743cb99bc7c183035c881ae48a759861830342d0f5accc304ee6d9522e51368cbc1833375a26951435e68e1a4b944d2733e6e33e462bcc344e5e33d1342da340d679d847ae45ca06c399b94152a8c0e3e30c5f942cd207271033459a93c7e1611f9fa46d12169bd74304a72bcd3544cf93b948f85bb35cb1783867a3f031aef7091759870b1a24a8ea18659d74a92153a698c83355785a3f177d8bf24ecb0755f9aef75446897ea7aa297c7e272d1031f6a944ef2b092a45d5b48d137291719f0342d130b9244c33ad1332887a9d1324ce33dd51428f71fc9356b4475a2657a5455c91719267b99e44cb93687a228f7568af42d134a96a1ee5d1446d1e51334472e50ad394952064d206399b94399d76334516183a9e42cdb5755189a3e34495396db41))))))
(br 156 (k 5 12 0x69244cd0c32fc4a5a8b9a0e719658517e679b489b457240d0744d2206d8f9ef1346cfb66c9545) (br 150 (k 8 16 0x98994455148515e48c54955444542dd6a744ea4a3a95aba86d895819132fe2ea92268b8724ab44d6a2a2764a8592a60c366212a8a8eb3112275c9575304322547527454dd5253045a2444292aa9397021d571434e53444955a1d1ca56a4a71668819f686a277b2d70b22f27a290d49d0b41c85a2e83ab6db792c2389a2548650af328ea9d2b4a948872a2e7da1b1f0ab2fce2ab922f733c89c2ceb21a3a90a728e492d459b99) (br 152 (k 8 14 0x554854344297421713a2b1a42eba1b58d9289489aceaea168b90b86c54868c18a8eb6364a9d2067d97b3de268587ba871340cb5c2eba40d135767a27f1345d03929178a854c551b12ac14961b6922ad6917456ba334c151e1a495a3b920649485da5a2514b4c5503ae8b488aa2a4acd24a24cea859761ab928a56a2a1ee5fc544fcb36597f1342d671156097f1740d520e3899f648e074568860c540d0f49d152953356d12ad999ab6d161b79) (br 138 (k 6 14 0x1752d4c1226758ebb0aa41b4e541d6993a868597e5a99e61a444a84dbec5fc4d5286ad3451b61b62eae8c372917574899d70d3975a2f2e5576eab9) (k 8 20 0x53d271268d92724d3f8fa465381d6db174938fa46b9a894f2fa49c6d2367c0c8b9a22dc5cd44b3c9d1b8f8bea46a3cfc68d9c93c5def1322efb0d19face5455f81a2f0713ad69ca4a94b4ccc14948fa5e99871214c392b3492e5466a4499a5f45b4ada236f70d4e51d48942cb6abe388c185a86ae99da8aaa6c55d545431c48aa283ab524eadca32acaf72b346a59b25125a8b63ad1334292f4cd9a4cd2f0d68a305ca3364ad6da572245ad6544693a72885aa20e91a851ee6d494e52eae485a6e1c41d97a461fd51074715848a1ee67adc710f7a5d0c9b929cacd0b766a573216e30616cd05d5b91a305d539616b95b448d6e549335ae1745bcc3450ca7e15ad5c46d819f6899a33d))))))
(br 184
(br 172 (k 8 18 0xa893b99b95950b92bdca6da06b517922aa210361a2665914af72b6aca85ce872fbed75752543e99a46513729453290a44eaa28a7bc2d1f13f859ef135b5199e89eaf3455d49a516a22ea854ecb5392ea32b0a968d1a287289b2d516f2272e510b75194b5516a230b19195513952d555954ec343dd825f9a6679428c93d4fc5e5528c96e69ced5e0ada8abeafa285a97ea2abd2225e7ba3e87b2cad28c65a32af4ad0d21edb2cc4b67e869b6b711f9f9b686a56bf898db45cd37590743d1720e72a5686a2f2f1ca8bccc3f9a65ba3299df58715) (br 138 (k 7 16 0x5fa3e5992f47d8283c4cc33ac9d10d026a247d6e69a1645d610af9faa68b975522a5171292a2f65e50da8abe5d0fa8ddc92504a4aa3595c4917436d3456040ff894cd4560ac22c96a3ad13549a46556123712afa166798691) (k 8 19 0x4fd7e1455bcfd1b8f8b32a52b7bc4c3eceb8fc5c32b8957e8a1cab91f6a3070d32a5eea1ab619af7a887d24469ae491afb453ae3f030c491b955b4d2a2afa48889adb85195952da89d54a8c94e5d6969544d6aa2e5574b535b2551434b3b952a22d32aaa9cb7d6691b19a3ed44e310b5b6f2a8b9a216b90d525dab62c6ad34528b95151496f2d8885ccd542dd0b516f2a8b94ba19a892352b0d0d310a34b124688da888d5f53ab93364a4a9ca39585b68b5a265d5f68aaece48da0e8988396ab9a8cf4334d6b1b251948a4a9cabaa8a12a890953ea7ab694736d9a4885b7924a4a9cb992a72a11f3de8a728f74f64b790e5bcaa2a94e4bb2d)))
(br 190
(br 160 (k 8 17 0x5d468a7e1a71f819338b8e34f627555746271abc9f689d1448d1b2f269a4ea1c7c549a6cba875b15293a86cf24ea1cf6067d86653a68972b1a36a2adc2e63f2750e2624eb90e5bc8c244d160f251035ca8b3917e4ed459291b45e62224bf2e4d38f9674c5539e93f45d1f15e4d9865cb3df634d2730cb90c13e972e523f1783861982234b2ae90245cfc9515e5b97226cb75fb6e27151154cec6439660e5454baac99a392deaeac675a06abe241da184cd9e8ba0f4338871112875e4fe468389124389fc7d3b33d33bcb35592e7315b8b52625792275c55795485a88a47d0a89b68ac8bc8e222ce59a19b791c4eb852da5c8cd5b63e19a5cc7d2b89d5495a663363ee5456a30d) (k 8 18 0x27ea9574e52aec7ae68fe149792347f0bb527691a3f6d0e545e0e2bd0745ceb8fa5647d337d92f4ed1f4ae263ac9b44cb5135811686d395855cd549125697a66ba92a25e91a7699b949527ca924e91acc7ba672b8a933b6c64aeb12619274eef2729535ed2b30d8511393a6695b96a24a86092b190b2389895c93f45c65aaf2f4cd838509fc1ef2134e225f55d4b0a75a32a98ad1453d794cdcaca8e56168a4a84f92b3f1f699cac369024ab32db181169225c942e58acf53913325f0f3ecc693b1727b13aa847d51ba9d6ba1b5672049557421eaf47e7ea91ee89caca995362676978a926b6c8fc5e2b310cb9591f30e762a65e2ea4d27661c55798c89da3291c56a258d8d0eb5119e57942658ae9f6cb2ccb715ecf54c548ae548a99acaa5662554c7ac655585389365b9d498d46730d))
(br 196
(br 172 (br 58 (k 8 15 0x42b42b491fa8e155d6549539555226a9a5686b3226ecca1b1f1965f95a1470d66c2c85b3eaaae8c34acc144dca2167da27796645399e7ba164dc34679eea1bacb489aaaba8ba8e2aacb47ba8f2f16ea88cd3ad13c2c7e1b392064ee1e5d58139430297ad72a48dcb8d5e6ba9389d394ad96c640bf8b93f9592a52da30b0b726da240c3d13aa896c0d2b45cdb10b968d29507ac59421cb46ea0c64daa28c9ee275c64b6177586cc430e562d5b68b87db6d17c2aba4c5194087d33cc313a5f986b922e8ca46b5868c11a52a1a5814b5cb15) (k 8 17 0x2468fc35a52a55d4b5310394fa42abceb659a6152c09ca96a327d15331255823946d5c96b151234668a72b0ab6aaa28b1f48e822162a98943792aa21b556955d8a8e549d158ca7296a743951f255791cb0d6155513b394b443d3a4acc48a4b57557531a8898a74c12a4ae952b51b49516a86aba4091947c5ad558d5748a4d13a549823696a304b917261a3298aaaae9149a150ca368619d6bca32454e86513469275832d09a1b5855c8d2856062bad1034365a988e5434608cb2dcd322aa46d1965c98267ad44ad1fa292b989ca8ca14666628c8e5bca1b2d233818a9312c2a0a623696e69979969724b5823056a56b031516822a6986d048a90faab3b3110d41c715e62aaacb53a30296c548acc6a395)) (br 70 (k 7 15 0xc2b326d2062760e89b44a90da2447d54c54bcac266b0ae5254689ca4add47da264bca33dd1383845ccf54894958ad156d574c2b322e545335a272ce460569819f6899791b4cd1868aca913ba92ab686da7e8baa4958acc4215153975a22ac133d2b0d) (br 58 (k 7 15 0x103bcb6a958d2c0a54e5172968b9ce99dc0836a06b9d68f7206bf44cd2344e5e48fb25103bca5692dd5555741a244e14c2b1ab523e15e5fc7e268ba5f55186a7ac6e566872b34d13e9130cfaab0a72b35730d10327f0b44eaa555674fd2b346ea92a1b310daae9024a898eb47d2561a25f27255cb15) (k 8 22 0x1351522a3296a4a96d72a4c268b54b495173153942e62abc91585f15264b09a8a8b5254c0adae5499bc225515e64ab6aba96a622e50d4c62b6b1173962a86a4ac0adaae92596d1c3468ab681f42d1a62a4eb02a9344e524aa2af38d6155d4e56d4b42a62b311290d24e554a963663154a90d214b52f2396156d574611ca40d0d92a74495bdbca1ab6cc52d668a8b0325254b5044d9a5ca0675d464b85042e26b98685a34d556d0cd2264a329ca4acb4c089daacc55d12749493e155d5cb02555810e675cb66315d69142f30342e3e83a565e6260db8fa4667c0c204d12cd798f9ef1341e4a1a4bc90b184715553a44b342d52d4e8c3ad1551a512334055b6f23ea561a12ac6aea612766224486aba4ed72c08db4fd0d98923ad06954d5272abb758a99d4b486a5a8927492d4427ce54375abac54b6931ba99a4ac8c5b95))))
(br 202
(br 172 (br 134 (k 7 12 0xbb2d48c4505435194a2a32b525691979164712865a256622174b614daa635d4b632751863a90b25ea2a5691c6497a47415a8728caaf2ccb52dc8ca62bf548af2cc8b2dc1fd5e36b3e5a30d43151155b5232dcaaaa68242c5b8e3152a555968c5c2c33e165b8e3152a6629d) (br 138 (k 8 15 0x2cc34e62b085929d666d1999fd9c598c32ccda8b13648b3233cc346566b3a0455d234cd1f9fe14266abcc50747e7f5d025abf48a4e57cc54f41c98a0e97a4e9684d95f2d5fc4e7ea90cca7d192c8cb399235381cc7291a7f0a30c30c7291a7eba408bf136c359898b2cb32d4d3226bf54cac49e26999f6879134ccfb43c40952aeced3e9187ba2687d4cd254cf61274fdee89a1f5323e6796e4383c43ea6451ee93a3e691ef364c46099e5abdc2fd2ea3a4f139785ba3e93c4cfba0b6c91a5ebc9234bd338c8fb28579968bc972b0c1e82e5) (k 8 19 0x3dccf4f4752767ea985fb3472b0e570b05fcae170325e49d51819f612acd2444abad4585c7c9ea3e47d3f979f7230eaa88955167a395ee4ec4c13b4aea64f986d13968ac2aea09340caf4b4911f6f2e5226b521472dd4a8e1472b6aba175a88e52571b5d3a82456a40b5a4ac0cb310a568ba3aa5e4ab467b1904ae165baa2d0d74ea12b22cea689530b3ec4fceb0f2563ab429ec4eaa4b5756847da1642e273d25ab6aea54de52b31))) (k 8 17 0x42d130d48119485a26dcb529512b5d10b21713ccd5430d1449db6499972a57b9187b952719749da4fad4f60e17edb24d238d9f615f8f8af93b6c8fb44b34ad3d27e95bdca989c9447e8e157b0b92a8b0abaaa45bde4b91722e6469f9f83ea8b5d614812a493bec3ae3e47d7b97a4f136d87d24e912e4c372c544fd266da4617266a63790d35557499da4bba4ab49554557298e5d6e6b49d255521ee53ab67199e8aa4c8ab6c4e8e23ad4f4c6f27f23699a4aa2a628aadca2b0a4aaba8d2a6be26e9fafd1f29d0723f4733c4c6368991b8fade1613a72da4b95e6db0d10badabe454e5ae87525515496ea19b25a890b51d0709d45626db1b6d120ee5072389455ba16b6c34c9aea51ebeb190badaa303bc82eaeb790db3950dbcb92c2aa2bac54e4aea92a75532d))
(br 208
(br 172 (br 58 (k 7 13 0x12ba1ce57b16aaa9c49b2dcbad44b089b8690744d0daa90d44dcb2d07bc8d1372cf411ebcb94952d67a4ed2f48eea96c6489a468fa5681a2e1fc9b2dd19545231d65187aa18690d4665a49d0f57d13aacc4458da1ee9fcc93a38871ae9024c44e9b451e267be1436d7460a05b61a6ad3052a50c9b2dcbab5ac2a5b1909dbab0a96ac7511964896a5c9c61a5750d694718b87d1a4b92845b97269a75cb15) (k 8 16 0x5acad5e53310b44e7abc99b2d4344e82ca75ca06272b2cb92fd5a2698286c542fcc12e4ad8aaa22a50d26b3a6512f4cd6d10254d555d45e2a86a72b51cac28bf19e5b9a65fa5aa9302b53062a95038d736724eb323c57de5ca05a3e9539e9b5a8b9495a28e520495baada19ee540cd105695ef733dcaa2cf45e435549a2aa9341f4cd72d465a9c945054a2d444668a0ade4bcd543512da8b94958682170d26aa24f6aa850d49598857bdc8fa0e6999e1c6f733e9e999f61b5872b17e938a925481609d661c5c51d5e488af2ce266195ae515e758f75f9665b99e61c362a5d)) (k 8 18 0x2d64ec0a7675c944acb433cc348b323950d5cc544362aaaa4b3131adab029caf2254893dcbc8cd8991e5e551549730d4e68a332bca16850d495aa9794e6ea9e96a434d110d44ea265d2f30bdc818b26890a32a24a184495dee28657ad91fa3aa234a4c5ccf4838cd86a2ee3929451753089b25554951a24aaab3d988aaa8a96d85510f74bdb68b9ca3061b7926286e64a2b0234da62a5d16116f79aa9ca29ebcb370a274819f689a1a27579428d1434c3ceae483a26a8e043950d4e8b6394e2691ca8697e409f64a4940ea54e55d65a12b5e62650e065762f7525444f33559890d54460b962a7505d2568aaeb0a0ad8fa470341c68c4d0d92810b033ed25ccdd66230cc10c17b8b72e626db4343e92261b962a8d))
(br 172
(br 46 (br 138 (k 8 17 0x2673f1999f9b46791f4b49123f75605999face8106995e9f9fa546782dcbf898cf57de424557baaab312ae3ed0796d84bae644b54b43ea619f5348eef6d9f88faaab6cfece75aa45a8c333cbf368c33ed66304b5285024ccfb4a87bb2cb334ccf2174f2d5333ed532b18215f315157e7588161c5c33d5e5996e698cb4b4af24c8ca5a24eaa7d3022ce5a2d1a58226cc338caf2cc932dcd356b941b55b5993ec4c8726ceb5f8e3579265996e29e7dabd9e33d430d) (k 8 16 0x85a662bd3bb3a064bea6e52a21e485c4cb3aa73d1534af3adad45cb45095d45ca4092b755b442cf733dca1267b99ee55d5a20ab4ecb72bdee2ccb748d9ee55167a0914286a22aa45b99ed14f555268daa069ea27991b49519ae53a8335ee67b96a32d4e44b6aa186850d6ea1530ba2a32079c6b3496979a29528ca1442d4138d0b550543528a689949a0a11c8b98ca73752543358d96a83553a93912b8ca47750a0cad2d48d9a54d16a30d10b8698d33c67c2cc314b4fe170d268815e471926a39ee334b985c34ea42c35196a24352a43c5b8714092b24d033692a334c1689d447e167da1e89cf6ab31)) (br 58 (br 138 (k 8 17 0x2bc9fa464b5751d65c9878548cb248c4b74a5ca3ec2aa33f3698540875922812df5a42c83d7c87d44d32172baea7c569829523e5b9725f8812548fa628cd761e1375d5adee20495615f6db332b0b0a6648125585d28e3171a60e4816196e0fa5b832af0fac31a5822bd13508d330d72e50d8dd6622865ab08bab7331b4aaac68b757d0bbc91f48f0a0bf5acc35ce35615e5ad187754b5858c848f53751428feb569247854b599a88b513a5ab2c4eae4e30d) (br 152 (k 7 13 0x81a2ef733c5ba331f17fcb99e40d46d5c2c45e177923291a2687d447b80eabcbf30cfe4d96e22ee33de3233cf7a890319a48b2d8b85c3489abe4d90d6347594d8b85957635792564e48d13d293b8ccb44f626878938814f67e9f45e160a34e9d62ad9a5cc2c9b8191322e45a570b40cda42d2a49d2b45c668fa5cc7da355) (k 8 16 0x15342d238190344db61ee91c0d1f2be2f5d10336d79c2a149510361a264ad5e26691d0daf16434d726195f6715e8f5e67ae511740e6e5451f9790b95dd4a19365b88f99eb53894f50c97d1c9bc7d231ee38e972b2973b8c885a3ea3a465d4e59dc66a21c5516a57911fb4b1a334b921523a8a72b0e144fd4b4e70bc50c333c91334e2d49735d24697a2ee5256824fc7196ea1a268ba3f39aac34cc88189b146cd3ae1689e66aa45cdb40c8113a2d0e4da2570b33d1f28579466ba2dc0b7d7b077966472cd19e61a1630ceb16ca35b885de59b75186a8a861a0fac1335991c4bcd750d4652a19ab744c4351967abca730c53b05cb2d))) (br 34 (k 8 16 0x4f4bcf156d204a913aa88b99e8b95771a32c61cf6dae51968faf29ee142e5ca852543e866cf49ed45ca4acb425630da254936327284ac667b4535aa2a264ad05392468c871632878ca9ce355d4b4a196185af22d4798cb53455549a5b472aabc51558fa46b72ab0b0c6ad2695a8ca72c652d4e9854652d396a30d10e28f270655e759a63acaf5f89f1b68b9cad35c919284b906481618692bcc3285190e5576a2d2a32b9608871f493abceb1d63e95ebf2e44b5521ca32a2a764657257b04395727595ed313f3964e8ba666965a8cb0f8b1510f23ea3c4d3ae291343cd19e8b93acaf10d7597257afc4e94242b2c435994e942c309a2bc4d4b4ca2a5174b58d42b0454902ae88cd75a5bca1a2e4a9368aaaa51942f162a1665f83f926af60c552b31) (k 7 15 0x17256cf444e7abc99b2d4e50d0af4e8659665ba75ca395721e84a6089a0e2248a2cb2fcb91a6590eb26c911e5965b9a6a9204e556c54968c115286934ba982cc9d72d8a9944eaa22bab6c662a7284daa8a92e55da09554561a9cad472b0a26ceb0b238abd2d0e54ae3238e04699a62a95))))
(br 70 (k 7 13 0x955757911342c61256f3450959678523e7bb447b9a24eaa6264ac5bb960e27f1f8b91f41d3d09d4f5726595adb1bc44a7a5d2732381c946791fa389196f792e499e667e3332751d3f33c93a76a2bdceb16e5cc4db6304c38b84d9f49da44c372c54ceadacc88539515d681a9226f2c13288b4528a85395152e84568aaeb052b0d) (br 58 (k 8 15 0x4a939c6999b08bbb351744d2f13a7dbcd54e5226216eb15f8f936a194b859ee47d2b48ea3132a285a874f66e14688aaaeb1f2bc86cec498bae2a47031a236a1a61e75721730747d1b45c8bc4f0244c899ee9eadc38a4cc0ac2baa7347287233484e9650d394813ec940e4112259a348b0b35ca4a881434ad928bcb355d1641dbacb42e4c17292a868eb8bc5412b5a2079920695cf4216b0c5d03cccb428e169ed749eabab927b69ba92a45c954362a22e4aa566896b24c9b81e66ab31) (br 46 (br 138 (k 7 14 0x16e49ad65af1b61544938bf898d35784d96b24d4557aa4578e64db1a868e662c08549ca86a2e83b04d32fcfa42d0d2fcb548987791133ad52ba88b9539d3058d4f5551527594775988b5c082bec296aeaa930cd39914524d525b9a66185fb6d1730d6b69) (k 8 18 0x8fb32cd0a98fdb46911f5b936b931b0b13348cb0ad24d5b899a5f7963616af8bcb72b4b1acec7d2b48ea254553452a23503ab6a166a6a2c6951549945147d60a540c38d4e6f2b0891de68ab4aa2e521a548fe2a50d3441a552869a2f71ef5b2684347254de4a1d6d265e4b921af7308a29b57947c5c99aa29c43944886a36819f6cd1f4b920e8d94586a26f7226b19d693a88cb2f2869f683c7e8e20eb99e854a5668c4d0728ab0c351771c9468902549792f2a95453d9292a49d4f30ccd72866c34951798fa16a9a2cb418439bc8b689338d524ade68a5e40e523bcbdc86d1c6138e4aaa8b693e5bb44955567b31)) (k 8 20 0xb5454e524a8ae6c545794f64a2561a989518adac96a4a98a2a2d515397064944ac3531456d66f25a9ea6292a2a8111392a1a988b98ad1c3ed134f64a989313ad138a9511fe1adb0668db85575550a2a4acd26c352d2253d06d2d573153884f62a86ae531086de64a9896a72a7aaea5acd17966b62b4d14720d21699a634cd4ac353d4b6da0b29d1f54507d577526368b152f2b6b324aabaaa98d31b798acc52d548a8c4c44ceba891222e83c9cd73033b3af1b252d49521ae517242c712e61a31b0d614d3552aa27551c295172db55d4f41f50a16867c95c5668ca4a9cb2d2f23089d2e56daacc4d4925548c2aba92d44369c5722a58198c575a45)))))))))))
private theorem closedC4 : ClosedState 0 238 (0x3004000000010000000000000000000, 0x104101d4519400410400000000000000000000) :=
  (br 154 closedC4_1 closedC4_2)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,true),(139,false),(134,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,false),(101,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,false),(82,false),(76,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2.result

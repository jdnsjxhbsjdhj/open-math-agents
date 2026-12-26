import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H3.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2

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
private theorem closedC1 : ClosedState 0 238 (0x10001004000440000000000000000000000, 0x40004000401d4049484000000000000000000000000) :=
(br 142
(br 156 (k 7 15 0x464309224ca3231cef3fc7c12b3d075299363e8e542288ef136393889b4f5220dbbcb3a91848a19c46d8caec2a34f0db3d1dd42289828ca9c074ef254651d46d0c20e91f4dcfa368e6f20da4950818ccb792846d4c8758cac45d69e8c94e29ea5dd452e75598f91f465622c54d56667c5) (br 140 (k 8 23 0x9fa4e10e3998681214490cb204521dc3942c6b2ec6a4283224a44498fe58a645d9c67b7906a1765548892388b1c2d338162442c40cf432a676b715a48f976539626d71aa6957103d2ae2c0cfcd2cce7b5958428ca7408f351d13d28a724840e95821f46d588359e70b47cb14cd4469562a3a9ab0f14878af9273f51d8d058cff3293d36f2d8b22c0b1217649842c095441064853322cf028130299b8ad22ec79a0449304328dab1033862ef8596279a66a2546c395) (k 8 19 0xa1194852ae9f8af9233f4cd633874a1b6b3a076310357ba8024eba55d543790d2b2b791050381077cf74a0552474b3d508a15e722e2b3a676eb59323715a41955d4728110b5d4bb488ca70cf6f260942ced341debb48d85410490491d465d292fbade67a01d9ede472ce89e92542b0d445f857946ef2dc7f8f9911c551266a1a9e254389fcd29845fa3e6b2063fdd67b791511c4ba917c56d6f34d424bc9791c6a369175a8b6a4f4e21c4c341858bf17f790443b8a4cb15e65984911b56299)))
(br 134
(k 8 16 0x61134a7122753b448ac5510b167472c49dbc50bb4894aa8e945d47693649489510e2ed2c6b23b4a752ce4ac8a52c559a6b4a1e681d6493d372a5670b1907da880e4fb51657422a27d65559c692a0fa2a94a750af3e94b514652130252d341df515dd64e21f54d32aa16a4c21f424f7524f7d24e99e14fa16d45191190e4fa30d346571a3ad24544ea2487d32d64134fa30a849558ba44ce728c962b0a82232ed2c6b2a88ed2a2a0c2d4a99)
(br 158
(br 112 (k 8 16 0x6ac68ea8119447cea611b4ada5e539daa10d65da4431c5b91e36d616845275508a24a87526fa930ad6b2ac6aa32b51d814085dac27b23da148c24645612849524613591064f9222457699de40a52241d7550897c7c5e74aa4bb4a71c8b73bced29c93392066d95e2fc9b0e4191244d1d4cab6a2497522328da21676a44311052a1e6daccd0322d3f2bb1b4087525583190a1c1d1f4bdd6859864ac38943392edb636cc32edf64648d9c4952876b29) (br 132 (k 8 19 0x4109250c7732c82750413a9b4248829502550f0b1ec1949543cbc4a9cca3cdcc34cc8583fc3cbbc2ca6f210f2eea38d665811513b5998fea48210b8fa6f755457d175859df2b12625906d691e175778d10e2a8be3991e75a4a05613a42a94b1752aac2e902427d36859d6292044d90f31d99646164f904453a8c726c9f41d752e8d2ca45d4e52a136a197d859547d9b663d44c336a841b69b7689b5da3e25e9ca3f7958686186bb24d07778bb4ac9ba5e95dd5ad694bab4b8d53447eea2fccb1ca6e89b4a99de4bad0616910c6aeb516654d604a1646163a5a9584a1499da9c92299) (k 8 17 0x752bc8990261c644b9de9d90e479423898657ba41c4aa60aa2da8b14a4990e24998258943398984a45228872748e255578ef464554e5863bc2aaa20e8b747d42288ca3890ae90aa43d6ea1ca4064393898258ce5d60493a8ca36872b1144811869902d642bcb130c812a83895e5530c0ca06321d675215d24ce04ac8898da61ac4818c87116eda8ba328a23890aeb2bdd220438ba702410b1618ef50d0b899339d9716041ac932c4bbb1b0c656f265581b8cec61702daa9b138c889a3e7695f192488f975611c4779e68f9336d67689c6449ac88ccec2ed1e35b0a59b0e92614c344c8998650d66722468dc2cef1dea1ce5d691)))
(br 118 (k 8 17 0x409624cd34bcc24466bb2948541179aeb22d48acd34e10e12469a812c6322441c5234d4c89fa5e8fa0e89a335d605a994a13a50915e69a29b5954632295916a5599c95d296525e6124252b4a470b7ac0c6539e2a82a4e34c68aab48e1ae881102e129a8fa44b18c94d5453241d4984e5404aacb86ba53438983599481034d70b7b290b4411c9225642069ae1244b18c82c69a914c91384e14c6ab2d48a6b842d155a96065248a725342d4e5514ca137d2ba2f2c8d352b4dd1f9c8bcb234d4ca1375) (br 186 (k 6 9 0x11f4bc384eb512c45da3ea896339038aed852c6735928254656a4a42e921658a642f339424908c2e95d877a4f4758848ac4c094ae92648dc261644d1b2b24ccaea34d) (br 190 (k 7 11 0xcab1a91564e13a270ce444d85708715e6b20eae10eb5963692c0ca4124fa1f72a4a8a23087d104e2c0ba458922990e9386569093920f09266664ad394cc58c9ea207dcaa12e98585bbecd2b8509606534d) (br 194 (k 8 15 0x2c52929c52a9e58b2ac09225452b4e5334a6b2c30c12c4e9266a20c2e9a0a7246d3994c4c3bd0b58aa21f4a55646d32ac0ab2b11847174a822c4a51135bd658194893564b12453256672eb0bb8caa22a2bcd26163ec38a5450a322594b848996e619d6212811c2612649f948749328ca948ca92412327d1d2289824ce04086528cb843a46b27d4240933098584a612708c2a114484a0451b22acb054e2b3391432914248c24899b6ac9c248c6430ce2288c2e95d8e946454533c6a5256d29545193a94240a7359041093906a27d2a2d28aa6574875ba49240e04992724ca45634d) (br 202 (k 7 14 0x2c42667d5880ae91715854974b722c2a4ba712ccab3511d34148444d622c4e9a8c64991322f2b0c2460903191274cce2e93a874a328488abb29c8c9425458774a124cc2c72142e9264c2093d1d0b5446d8e4fa18689d1d514094742d2319147546568b9472575193a6649c8b54542e91194880a1494232a65634d) (br 198 (k 8 17 0x1192653b4a444d6174d043a499528e9465d1208a4a2638ca519708af48e94af9a50e686a88c65b9c21b65fa2709264e964484a56c89d3b546616385192f28ced5099498142484a2e7d38451204612128da45762528ca04c11854e0825093248d647d6056220eb0c24b1265394a519ead34a6a728c8a120461539094e440c6576267596f5811f562385675e55d14b49464b194874a134d4649392284d26164663fc5) (k 8 14 0x4cde4e10a3ac4a74cd1fac9c31916e85913708e129633291d3215045d8c224693de551849328c919538e9264529c31964616362ae9b779466522f2b4b235958d34685533aa163235960562323596054942652a89192522c4c120632755c53907194a3274932a5030d26524e56924b22b0a32e1272daac247c57ac6324ca46bba50e1a894e3a5198f921859392724ca45625641c4612057653a1658d469a4854d0e2a5604a8a9b191229924ea8c276a4e4b1724a68c258a43b51d68994adac7f8b9d))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x10001404004000000000000000000000000, 0x1d4009480410000000000000000000000) :=
(br 144
(br 148 (k 6 16 0x89c08e2551f671b02e12846994222e639c661a1e5ba24a51f452a04aa1a6892847a11250902e331d0b6d1134484a5088bb8cc7428a15ad34a6942b8913386b32d) (k 8 18 0xa505552a042bd1743c817094a8d25452a84236d76049143e7a35d812961a1f68db5d4f4f65a3ed0b38e824f6da2dad751c43e865c61a6373ab6a4b4d186b6a766bd86d22952524b4128f2d5c448d1b6ba165fa0687cf56d125a0da75230d2b35c6ba7a9298da6b844ad0f35caa6a5c26a50a1eb1b6d15e7d1ae0b41d6347d1d451ba861a8cd3189a92a8d73ec7aa5a48a79af495c569614a1a836d0d7b6a4b610fb6ba2670cb7128927a9696d2db4db48950b5a147b4fd5e5ba242a90a812869238964214c318657a848d176e10c32147b579662354e912cd643ed1f49eeaac8312aca94e2492920e4e2850a4951795291a619791c4729108d388af2ec2d48964879ae89b694f64481a370d5269a35c46b867b39))
(br 139
(br 137 (k 7 15 0x18552c9512ab88abcfd536454b53ecb2d5f4b8b0260d8dc4859bcab235d735543440a1a3ccd76650d5c94753d2f50d718cc9452c69d5cb5aaafa92ca56d0a55c5025e50d448452d50d2cd7225a5aa0459948bb9642c97371436b34d) (k 8 23 0xb32dcd335c9490d595559ca76848b29b47d9e6bbdc65a93d646b9a6bb9494696d4b48d27365ace0c448d335c46d64b2869037513b7da06294b72bd27799a74b09bd8d2b47c7f4e55749e925e495a4f49aa939868708f684d2527b293f436c21c6819af0959484de4aaaf339968e3176f38c89c9c46b9c6a135a2ca7270a3291ac9394b559c887b16e528423d957a4d556124f6510384cb5192ca8cac28d12d508e248d67063cd0f41cab3ecb325d031225b91655b8ece24ef3a5a54a7887bedae998d795a36818c2ac2a7a92a1a4b0343cd74ad8e10a38b5cfb69850b843f91e48a95272e4b7304d371cbc27cbb4ecb72ad270814b976a5718e1838e36984f94a57b4dae294d335de6bf))
(br 129 (k 8 19 0x12d28d0d16a51d2449a54b3986979e6699c727081294959b94795a9e2773d212a352e46928579bc52c2c2950d70b2a7b1724ae12164955554f2ab494ad0d70a7c27b3750d2b84a4c579c24354b3b14a48a065e42c51a7c92cbe4ec727679959213ad0b399614819e8bcab33d5552d0da70a77ad43481978b953496a6695a4b7115638e1223d129c9b45c9130d518a52d4ab122af3ec57956e33cc8495ebb4ac1c2772b48d255194f4ee7a49c57cee5e2bcb33ccbb4ac3c659c6618954ed0d978a304fae4a54b90a27d465a91ec328eaf08f27caf20586bb11230e123495ecb83c4c5284fc25134a8b218693a8c751a663a94a68ea79a7cab448ab27d8222452d2502bf) (br 134 (k 8 21 0x1a934b0252da447d1b4dd2f49458cd744905790e434ada59b4d05990b6a268230289abe244cd6992d84c6b1223f134bd4ba08f349eeab8adab924a2377512589a4e8d9275aaeb694484124f7569493a0e63955734d11f9fa769b82e70b3f58e564fc5c96b27a6d6411ad731d725fd444ee962e94649d7e186699c66ba44b93cd27acaa31902968ea5a671f48c9f2edc649ce34ecbb699ae47de62972f7dd2483897b8d5e93972618c3658bb32d336b9a68d895a368fa8c6b2ea9552cbf0e35979851ab2d731d1b1a55d676a7cbdf739) (br 99 (k 8 20 0x4f5555367e2265ae11c2449825a9230949c4be5a4ae124ed292762467a94d8c9dab2a7a9295d2c70a9e84d5c5ba5ea1a7695ce45bcce3e2dc2948d95c2e4e08327cbbb6a5a9552d3d4bd2791b8c9da4693852923092568f9232785b4cd70b7658715353b52c51c8d5614a57972c6a7c4894a40d541bc974ace42dd2a51dc5c627c9ddc55585976123a90709225a94b0914a9eca4694a8da710ab84d84559765398242d0a48964b89719ca52c4a2451ae4819586b9225caeca5a569d8af978bacb0a6c65c2939730b9fc1c5d90928cc126c912ecb314638a9492a4697a12af12f70ae4a3d3c85c9dc6146bb6bc3c96a4627ea4889b8902a5292af9d85590f674f42d4a538d642951248a8dae14a48a8d72fb) (br 89 (k 6 11 0x9ca922d4a38589faa6af28c9f94e95c6de64adc669c7c8f8af28de669afc619725192a5b9092bcc354dc69d8952fcc34ede70f) (br 74 (k 6 15 0xaf176f32fc4892ed71225a94a53976fb19628c4fc1d2355851aaca58f94e8da16878d725c9f46ca743d0b5d830a8cb52ed1f43d7e13eb528cbf798ac9399eaea525594a6da96b5df6176bf43dc72b) (br 149 (k 8 20 0x8d4f96a52a24e11c6b9144611421463f8aa4ba24b5304a14f8b9425191426089450a7a3d06950972608a2328c238912b52128ccb70a28427d3d3aad48dcc84fa9ea329d2f47cbf43c44ad45a91b993191427cd38f8f35f845bcd2748d1f6b8e335e1e1e691a3ed71af0f31d241970735d7635cf338d721165db5d561225d9828752d8d55d0f4bd4e27ca72ed7e5909b2ad3f6ba3e18649b5e1e21c6b4b94e32cfb2ec9e8f6d71af1f49d0f4f8a73ed2f38c6b9e6449970743e4a1133ed3ed7034a7d865dc1e5a6d0a36b92e53a1e5f85dc1c5190e97b5d1f2fce343d3e770aa9b4850e19eae2a8aaab5948bf52d2fa486ba1f4d4b63281) (k 6 11 0x24c5da8f134cc5dc2c89a4ed30cb2ae2697855c4e4e44e3e91b5c43ab2a58d73585dae48fda5598997ef3065c4d2f6b93d4b45d4cd2552d2f838cb2e63efb0fb619c29796e5fa130f)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x10001404000040000000000000000000000, 0x1d4009484410000000000000000000000) :=
(br 144
(br 148 (k 6 12 0x2eed730ccba3c4c70ab3431c2bda872b524a7a268f947c28af9c2fb47e935d0891a47126f0213eb7ca84095a4a8d2d747cbf31dc33d2b2939c315) (br 68 (k 8 18 0x50d4fb095f5ed41bac75a56157d23b9523b71454d290bca9a1157a1a16af88b5be9485e563a30d233d2261af3b52d474f70252d745d6c21955f6bebdd863ad2a2a15ec3a36d75c54742eba24f0d675613ecc0d0cca8e69b69087add2b4cd478ea2a476be33b0d4568223ab742c878329b2467ba91615f55f8eae2b4b2ad2b0a23b618aaea4ad4144ebb8910d16eafbed431f6badf457ee2e0b221e655abe5bde591d2aeb3d8e857e6e49e1b755f4af8b7bccf7521f687a075d4754d52ce46b9863cd155f75249d0b30cbaafa93b8ba92a95d5354b49) (k 7 16 0xea712745534b590e29e80e8e31d4f6f2911137093b50a9ad49a557d8950ca1a46c2a08456876112750f3a8e989aeb528a94d4570a35e1a7104aaddae24d9635d612dcaf6a58686a86b29e886b532742d4307252b12a10b79e90aa6b86922549d21438559aea9a565a52961a9e9c4d4838dd5995355d9ea467269)))
(br 134
(br 164 (k 7 11 0x9d89a9fc9d192168c87227cab24cea1d4d24e942b916e9ba7631b1942e6651cd797889304cbb5a9f9a4c6a964f950939d49d2846d5cd64276ca9a46ba9418ae64e6546ba94b98f9272e4a535e5e24e9fae4951a6b355) (br 140 (k 7 14 0x2a699baea41e6891a4991d6eab929432e963cd1742d7e518c8b0ab9277956dd3436ab917e97a9672c0d75611e71d1434ed1f45dd66d957859e759081ba85a5d50b3ce3a52ab23091d295320d73a93b751b5721b6751b4a524e9fe0479d670b51) (br 168 (k 6 13 0x20e63a9610ed736c6db1c95a4e8dd54ea4e94231cdab95a40f5ae5d4bf41cc73a8da12bbab5cc749cb4d563a35ad731d4a9924e35c6bc9d720d793ae4b7389429ca3b59) (br 160 (k 6 12 0x3049544972ac8e35f2d24a8c741d7220b82b08e34315746f12aeb32bcad2acc2c60475a94c74497960adc55712ccaf26b5555cf1435d72bc891606d247eb385) (k 8 15 0x85ae51b48d3f4dc645715cee5612e2890a3b632746d7224e8ddd5137906ba264e8ba36127ca94a899b8691c9336917e6b82a9aeb92846b9c64e8bd644beb218675ae457e5699a37a917ea50eb5c94b8925697d653626427dd65589f6b986b91b69792a910e26ba3e8bd646198ea593871081afeaab8ae4910e359a19756458d5f4daaeac6aab691123497e4ca9447ce3595bce449c97cfdb1c4ae2c08711b446d3fba8714aa241d495ba92240f25b1606f218e4fd7ed2de53226ec4a6cd29324bd1fbaadc759ae6dc9c3ae4ebaa3f7d50c9ba3e2deeb719c8a3c9c93cdd2f0baa24c89a4995b93693ce6d24fdbd6059915f8d085ed4ea488c347cd73894212a42e2455d4af3750bf4c8e21c57355acac31d)))))
(br 74
(br 101 (k 7 15 0x9731cbf0a15792e638612257e6ba1c47d2f84ab2a4a7294a32449bc6ba5e7b2128c8ba425191249d388c214e4ec25194a50212421ce2488c685936579448144aac8588ccad038e8832b51d42e1224ed734a640d2672ed8e3cc735fa0e899d64da4c4d95e759f60aa8ea1257936891ae8e9e625cc7419a444984a1265b6b7) (br 93 (k 6 15 0x85c25291131ecab27cb7848d70b7aaaa28ac2652711029da264dc640bf4ec5f439165ba168cb6c599f69f389a4611b66ba443f96e4f926a1) (br 95 (k 8 18 0x856da0e15c4115463275d66bc248eaa31902995ef3214b71e6a7708851ecb74993a690db24e121e6a724cd251124799663b91e379464d834acd03439513d96e2046f21cb73f909464491bc691b6b72193a710d209e959a4ab89e95c65c238892610709368cbacf342e569f95e3ad0743d8e8ba0649a4e1b65d2048e9c4fe30a644c90e4996e44d19bc86dc249cc768644d0b41cc7071438de40932eb8f87b0e28ea64871134f5376daddae89) (k 8 17 0x109aac7484914505754be12c0a2a51448879d657a24d2224c20c2539a509709424bc9f19532db1b67991b455f683a3e89c5c9ba3e8ea4e1439f966a3cad0b49c23c997088ea18e223c9f85a4f1f758a1cad371d71f2ad2323c47ace2e24f2b53c265c25ba169395f1f8793320d232cc389369ebac20db70f6b94127c2f0834f9325596e27d26eb48d371230b8384fa6d511fd0b112b70d28ea65f63850b1125691e5527a8e84fcad17476aa47c2447abe06c7))))
(br 164
(br 138 (k 6 12 0x45cdb21681304a10519674390451124ea1b661956518742adb6394494236ae40d795a4e8fae4ea4e90a50d645bb122eab22569be248147db669) (br 178 (k 7 13 0xdb2fc9ce25c23872e56686afcdc32e064dd07638e16d9378bcbc41e1652aa2a18fe84c8c6d9966b9e640cf332cd731e0e8bc9c224a12ac8127cb71c8acb6c5cb1d170e8b33ec5697250b6c6db5c75a16879ae6db1dc31f045a04af072228ee40a146d275c25ac4f94e49a049d294d2ac97231c58caf5cb6d1319) (br 158 (k 8 16 0x694d8db112c75b8891a53b858815c6324ed4f20e5450a335912b4bd360393a94399858aeb32db31cb38cae41b69598e752b573510ea569425c92f284ade0ab2b0b5a61722bc850924b0af32fa8b84639b6818a12ccd795865c2cb71aee18fc2440885a32eb5c88914244ae69e1d461214892067632ac8d754f4ed7d6a4d25dcbbf05ad64579257514edc25451f4cd2b6a613d54e444919408caa6cb7464d223e97c2cb754612464859368c9d41c9a4a15c884a04b91842333f0f50269285c375) (br 166 (k 6 12 0x12945d195544515f408c12849d7087b2b45d1949d2857284b6c95a2e94875214a16da33592324a5191672bca92b4a6aa49d174aeea1c3854648abf0d795a0e2ce32a3) (k 8 19 0x29ebf1368c9194a5c2db0b92091953c3a8d22570cbcb1e447094a3855e5c9860aa872cdae4ad1fb190b9d844954652e55a17ee12bcc6b0c53e5e99b5d632173b2091f4cd634ef23950959d51f5c93a23eb93684ad1f5c9d542624d20751b72ab98cd648b8eb42d033ec63adcf32ecc332e96216295c2a5cac81c9d174a57e1664fcad0351881085cad293ed1fd4ba21892742d43409a41564b946490e5029c89b3495a5093ae113b95a3e93862b912b87a1647d4393a061ecb78bc25b62e4102db31eeee135c85aa252972645c33b49e5e01ce357294942751426d0b1e271a690d309acd54979034fe0e8ba325450b9591942e3e16e89304611a4e19c8b9274082313ab0449cb7384d2a10d75c9c250974611865c94a4bca5188728912f36d123087435d4a3f91784aa24bd1f70a06ab75)))))
(br 64
(br 140 (k 8 15 0x59431ebaa50ea1c95447863cdd2349c46d4bb8abacccadc24ed6926f993493f45cc7529711963add44148d34c28d252913386bb290bf9f99613753d438daa2879e675b5d1f0d27094ebf6d84be0e8fcfd571d74b36cb19869dc2d512770f63cf4ca95719557cabccae33fba9a558d7555ef260487cfd9d25e9fe652b1b65998e95e54cadc49592f6de349fa5697a964fd2b49d2fe090fb8dd6a23cd0bb49535c4a8b6ecb1d) (br 148 (k 6 16 0x32234b795f5b506391c7bbca9a8de167ab494b6c569616aa20f558a8bccf6bae1179a6ae2b49134251baaa2b431556d955a9a7e8ba9b2718e554e16055d1575a2e88997f2b0aa84b6f5351) (br 68 (k 7 11 0x9eacb435c4a6a828eda5a908ea13436da07790b8acb438ee246e686476f245565477127114e1f65e5719ec758e283099593d4de070b08494ac0af3554568247d695954340ca0b232b8e8bab23795a69b27) (k 8 19 0x2ccd723ebf708cb31d038e94b7929a9eaa265a3a712844aea210f0b384919eea48ea2aa6abac8943691b68d8db1b685d55715a62a36eea17e83d46ca1ae3aea2cc8d747ee32b4dd658e9434fd1b227334ec63cde9a167c123cd72855525616323aff6750c8f35ca197a37850db31f837521e6ba5e81a0e9ba262873f8f870b5d038d93f44d3746f0b790e25448ea3e71e0838c7d2bc291f42c822871fbce048f88fa6e97a370bbce667a20ec4d5440cdbaab6a8a955a6f053d6649f9b646c388f75595e15d91378593d47565a88afa77556151d93ea683090e127a57e829f2949d38b3218538d5515597125088ed554d506d269))))
(br 54 (k 8 18 0xfe9fb5d2724e971af1f1865d9f660c3ca716e7da5620e85bad272dd861867dd64eb2ddae9f26e6597620e7e4dcfb4ac3852e4dd6ec32ee1e232b79392757439883439c2b78f834a647b12f1bd3622d564f89f1a53246c7b50adc5192f1a53250893d64eb4fae45092e4d93ec314255aedae0b76ba1243926893ac338f650ae4bb53b6c47cc34f92e539766583b869268ae65a6438a15aeb30e141d0b619b66591d93c0c224a14a4acc642b39d6a6caaace4bb6b9554e5831708f29d8223ca75c8839961ad6e3aa6c8f24cab29d122ace22f294b047123a24cd289428932ba84a6c258ce4f9ae8ba1e4f51d25df627e068712e185655c5c16667aa589b9797435cfb32c7e35c95a3eb9386ba4bb6d32c7) (br 174 (br 24 (k 7 14 0x35c971af132fc27aaaca57923e79c64e22949d1a57260834afc6b892b9305329f1433ed6e5397244cf35f8949c4612e43d8ea58cd230a64c094346572896b8bf27aadb5d4f2ce5d9af2b554fb878d74ed13182eb232b98fb6c253136b98223294b6cbb41cf35fc5c388c2304cb1244d144614c95a172348c24ca3ed7252bf52acc2267aaaa8303) (br 4 (k 7 15 0x3894260932248aa488ca9f0f35f8fb878b92463e18491224996bb6c95976659ae91a3e87a1647c5cbed0b6d92964489464d624d0b5fb1c64672c2a2a226524e52944eab172f2cc933ac9124f559385439ca83032521c49d34982224a152835ca134986568ad30caa529c4c1ac8528ea61927431e68b8896d98f195c8a51a46196e34a849d185c245) (br 34 (k 7 16 0x8f4cc8b4fb844fc64eab90a331872651c25b855194670ca11a2c7f4f91e32d4618e4f8ee81ae52918e8192469529c46384f92eb94a439388b9208a2126b932ab44657265a742e42934b046246b9b6715c82cd864eb855194860ae5293aa84708d2609426128649a168c96e5286198c63c657289) (k 8 25 0x5fae54a459420a8b93847b0547a949c4291294e4320281e9c5725281f942659c4a50887513c52990b45081fd3e26db6752849d08198e7515e7a995c85a0eaa10af40cc73a8ae4ea6463a3dc2390c7294194c81168d9ec574c9566194a710b572108c7148991c982172db2cc8b509344e8459c4a1275721d49327632410c752916490a52757294892608a54c9440e27527438a942d5ca52136711489eae4a260892550b94a429528a22e42d1c89242ca18b331e324dae42d17e5b98ea54c9826518e5da16819f66199626ce142c31ccb8f96719454708b38cce555505b627a9cc64993582cdae83a3f3d5554189a4427555645c24e52261075a466b98687a172f2fd8e1546b94e911398cabe4da82b96d9298b8bda6d4342e0689)))) (br 34 (br 204 (k 6 15 0xb9174a5214612841373898250a0f095e4acb22b9a68a6a0e7138475a89519485cd36321724aeb3515062a1865b9c4512ce8f966509a5294646104bab4e2508d28cae67b85) (k 8 19 0x9f24ceab92945d21451184a10874f4bf63a068ba242e489a094220e714646099461a89094ad1740c1466dc2581389c2608c234a322524e2069f2cd1736e12173518c90438b6294a33910935c895a2eb93885998e8bae54a5090a4dca18487134b518c82dceba52068bf2509604d359a69095644ff4ae4cac284d22894a49d1b38913292f21d762ac84acdb849c579567034112b104e2c094a709821d542b4a5351186aa21cc723c9f24c5c8521c892711c2a1ca45cc647094e5c926690b7619963aa522dce1685a94a4b96c4d2a1081b0c5135e1234a1461172af90b4996e8ca267a1594f926a0ae4854a4a090a949a46113e70a525c91e519c48ba5e51a84606aab4ac2a0a262b85)) (k 6 14 0x1966387a1af1d0b485b85092e8e1605092949a1750a288c29913294b045a5798ea9a8c88494b55948415e67a8929a3d8931ae7f4c8aa4e842db651d34c0cf512b9)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x10001006000000040000000000000000000, 0x1d6409480410000000000000000000000) :=
(br 95
(br 58
(br 117 (k 7 12 0x11b44d2b12e5bcbc94a564ae5f5714e5b8bb55557194914ae5f4f24296a5e9d921495298991542c832b636264875dca795bbc44cee2867134eae34d4e43c7c94a2a47d15aa9221555a27e57270691e4b91f553244e6c18b960d0631a070f) (k 8 20 0x69164fe389de9921c8b91f3bd034b52b45d0e55d3729d172dc9f16e73176459de5b8853fa1e9e2e286a9e9921d5e4d8571de8dd4ca79370b10e9fcf96529e4dcbc2de9e4dc2c38d03a790e9fca90342cb2c5ca9a1626d0e1cd3e43d6f4fc584fd2b4cd37a79370b40d1b236ef45f022eb495c4bac8495d750d15d42cad3bd323bd3e38d6f4fbbae43c9534bd323bd2f4dc672dd8916f5315c38e6a5b9de9f5c90e34c71bbd224cd0345d373b10d204ab0f24ad723e89957916a60b932c7919d0e5b93248b8d294ccd24a65e2e49b2aa719a6914cd2b172ad8590b34d33267034fc9c0fa729c4b23084fa56729c4d29c82c9827d26d0248869244f2256691f440a453247d430b5348ae4fa172116a2d642452ca4ce7a55eaa9096499a165dc357313))
(br 76
(k 8 15 0x43eca16cf45aaeb795b55514d5c9650b4d3250fa5c8711442d1a4615a843c4a1e85a691f5959290a311154961ec692538b15958b5aa892b02650b56d1855a451091f4c38a8715a8b534d2242a042e4eb21caf25a691f45c8fb4d2050a4256d665a515e55573655344a455552289ea5b65454ca5916a3bd3e42e569c9230d16d45e1eaaa569c90f4cd724888fc3c9157848a665aad32b17277a9e92a3f0f12bb49c68fd549ba3f2917248ce64e256c31c69f54d69725b923f3912b6193f299d8998c63cad294cac92a3f0f23e94d55d735)
(br 64
(br 117 (k 6 15 0x149849123488adacf54d434154b5389825b95b255d45ad944f72abeadabaaca96a1a9513e43ce225a412455a5bc54434b347d8d4ad3e4f52b47d254561e4955a85) (k 8 19 0x216494449d34121f651a49f22a86a5696c2d0f270e5454693a4b593a44555254b64e2d445a79332d50f9d94d144ab49c6321e5abbc87956729fc92a5e7293eb73992718c7f50d0b258bb27c43eaa5aa4a692a8833950f2ec9f4383898274df41c6aa72a5bad534fa43d36136cb48c24879064f95a2570f45443d6e4dada69cf52538c95a4b1740c56ab695bbd0dca8164895b92524d2f389970f24aa1a1ae50e2830f2396daacab6f62b65a48b0c56a56729a61a57610a72964391a4792250b1ca92ca4b64a73e0d2bca171a34cbb23e5d9c68596ed22ecad1a64db96661a44fa5644954e51123cc96421547d0fb095643eca40ab7d594e26096e695a8b31650d394b73f92313))
(br 34 (k 7 19 0x7d2ec1ad5a4790a3793e5ba24196644558621cb727caa0c88f14c1932cfb4912a72d6472a4a6591ebc87d0b5132909f8aa4a7292a2dd1309159424e5aaa1a9e8ca4aa2a9a9642ee122a9844fa1e5ba561945956ae421c73848fa5ca52c116a38eaa9d8e3438ef34e521c69ea1c61927291df3b45e1e304673a419c9faaa4a85958a4a530944c42a24e972833a1c60a4d7669) (br 28 (k 7 13 0x3ea2491184c12e41829321cb72b9432b4b71c5862d6162d10e5b8b734d274f9174fd27a0aa60ab552d6174d0c132d3e55927350e972838adabaa4ae530472ad45a83a27d0a32929435ca15ca85927d0f43450c9b84a4e4a58689b9412a1b2513e8b95d424598799472ad6ca1869da24911124893e97926559c42a89f32a3c5cb066a69) (br 22 (k 7 14 0x1122c8f248ab4711123c97260a1c5ca122c8b59c9cab70c12c9723ca4c304b22dd12ab21e298849294cd86e50545da4a5521e9512292aace21c44d52538aac87338aa954b5749822d45a92b0f12a590e9849864db956e69) (br 16 (k 7 13 0x394bcc541f4e54283248d35250a19c4b71849172c241c4fa8a92a9e8e51969a6096432b5a5a8b286a2ab905429a7124cb75ca722ca533502ac84915c6aa4ab4a48589694955a8913a5ca0b92ad24aaa1e5da27211d2e592949554952d5254341c49b8489193a26e5b2843e4aa096ab9244af0f248b0c3898248c9c6090e5bbae6a69) (br 10 (k 7 17 0x2169ed55156194e5a95461af294e043949544c247d1844f91e56a44c1064194b5a48b79aa1ab909f9e8914b52a868e342d3d5c45c9d3210c50d254485712550d338e34fa16aa4a4cacf5754356a23e5dd5438ca50d72861b9461c3c912ec86a1cab27eca38d0b1d660a4f496649597660ca46198248ce421d3e5dae66a69) (br 52 (br 154 (k 6 13 0x24caa3296ab92ac9110e5c926af09bc3d2b3be528b88da5b294cd1738e76397024ed17bb9173bce5b6b0c558ab3889f5b983270c32ace22529f21d1e43d6eeb) (k 8 15 0x2ba3e9215c5492175d424ab556941c589aab4a2eeea255219ead45249524275cad0f2429faab4a850620e887896e2172251444d0758990884d255d2aa87c84aa29290a7d0f42c948f84fb135594976998bbb691f2ed33aeb94879222450f3287116431aa9712ed5543d0d929492923d1259490e55a7c2c92b0f428312556a0878f9d30930c71c4dcb6504ac7ce34a48fab694a1e4fa16aad29294cd6a31355729a59e871244a48c2188590c47a4fa1e86a1487994b5252a0b96cbad11372adabaa7a928a4abb555d495155a4b3290c94aa1214fd557543c0e882670632534a71a66b6b950a3e83143c8f8e9948c21887a89b952509f43ceb0e922952d443a1e48996cb95)) (k 8 18 0x48a54e51554f6da48de59911e60922b6d2559122acce4b6ab32909172864929252d485a4927544b772c24428fa1a92138982488914262a4aa7a592ea8a8791f4b545462154911f4b5a48b2b91411f58142490a7a55aa8ca5a9091f581435219281c4796193ea0c25815649172d345aa7a1e6422c8250c50a5552ad28552d485ba8aad747948495164858a848d55157282ad54652d448b969bad149574e5455253c9821f512488321ca1d0d61225457a4f49424192a9151657216a428f3494850d0ca59122e5a6e543896e2464e578712acb7758bb8de5596e571721f5d648a7e7735))))))))))
(br 135
(br 101 (k 8 19 0xc32cc388aa70ab425e95c2d275a9362d4996199a4693e42c71235667095a97166334732455a4d84dc256a771661275ac24c33349f2cce14b9fc9dab270859936971373749e5212ec31359ba9e994244cc95c619d591467a4de3eaf0c30f67725c35a3f37579821dc6725d668f0695b5864d93d849391a499669c20d2c326ce3a3f092168fb3527384ce19a84cf51547f3653d3b58d2726ce1216999559e929485157db0d23b785a92aaaa2b3d48497a7e90cdc59c7eb2b7) (br 102 (k 7 14 0x10b4f42b48326ceb65212c487dcf51f3849ed9692d68bacf52bb8a42850d294909525394a45b9a5759ea5485aca4ae5225729a4a667d894a734f3ed3317299266b71724cea5498f929264b99ecd44ce9a85a422cc9b42e529a9494d5218fa56e529eb1859a528f9446745d6e53dd62349e9c6948fe43945362e53d2ed650d24cca53347c8fddc8fbae6a4ce4f25) (br 93 (k 7 15 0x7d45c4ee6e4ec8d3b9574794f57a2e43ae4959c6baa9eb289129e8a9a66a5ab0c4a52145dde29eb6aa2579dc9745c87236562d4878fbac45d339bab618737479355548fa79062aaa6a2b37719338f87745c570773ea3e358ae9f21caf95b841de8595f2b21c972dd17aa8aaddc870d677add17b289721d172dd4d5ac241de4696e69105d61de9abacfa1a48d618712357225c872de1325) (br 92 (k 7 16 0x9fa6b6766d338fa6e959f69f11522b551348f51bbc4f91eb310e9b13347915535339f89aaaadc5566ea4a4a246b3bbd6d11e59a6e77ade7a10a9926b1522a8d386a226a874dd272de16495374ae660f6b5a1c9199c8aa6a6f10e9f71b0caf) (br 91 (k 7 16 0x266692da89125255370921d2726a99a3e8ab8448d2f9e8b356d5192a16eb1177d95a4a56625291bbd254dc9b3ecae4f5254dcfb3589ba3c6b252ef044ad652fbb78e52db3d3ad59a8859cf4891ac4d551a7a12fb3f94f15947cdc91bbcfb8589b2b49b9c2aca3c9bacc4f53b34929b6bee2a16647cdd2553e66c3) (k 8 18 0x30d279a9a475070a127d26dde21c4b4f810e3790c9324e7f42cfaef1c4a110a9b0fa709228f61a8c225c24d8225c28511f153952561ab47da4a17bc1bbc7f23e9e11e56bbe7a0a19a9c329959254f4e5a883eaab2b4953d4dcfb23cad8a822a999a9f470ab4a110e4ba3dc6af117758fa25d364a53b1ca929444511e992045793f7708d5791e2348f4fcdc5793f271155791e71a67172762647e4f5378d8c1204ce1c4c11fd1e9761acc1ec514d92651909264694f890a46ef26d3512b48dde4bc2c4c913150d216669384994b9353852757ca44fccd86b5))))))
(br 119
(br 105 (k 6 10 0x136b328cab29cad2bca49329cab249652a889f20cad8ab0c5567a14f1f9593d595554883ad54855695559535a892b2b62ab914e61a26bb) (br 97 (k 8 16 0x91a2697a56b525f550d24ca13254d4519d6939394ae6a4ad3b4253f2b51392ca4536469aa5e8989f2baaaa6b392b6536525e91a269593924f5522f3594d6caaa4a9a897ad485495359ed445ba6e27d55244ad7589127cfe23cad2454628e570b2468992b20c92ab4919392745b8ca193526481166a21464999c665852d1f651e564a2e47a71923117374bd274f875a5e27a7e3fa9cc12d48b418a316a8b4885c8f2949322d1594cd955b15081368697597d4885719ca72b671c5c8ba7b2f42c52d398ba366a11b35ba90bb292f4dd171c6a8cae2a6047922e899a48d4264a15cb745d6abb) (br 92 (k 7 10 0x519647583dd550b5191e7511f5192d42dd693a7c1ed2f42c7da7d464dcac4f936ad1164888b27cea45d2645d3722eca53ca722eea53c3acf651a9cad9c71722e6a29d57287174de2a28c6712245a7d1729d6abb) (k 8 20 0x455552561224b093e850a1d277589570936a325c496ae2d8ce1c6754ba2e90844d1f3b8cf2508d3b93f4f24aa7a5cb1a27177588b45d374888908d7191595ac244c5caaaca9ad3c909228b7099f1c2a6e1c4f5bc8a92a6091f1719c2568b9ec8f75a5e12bb24a424eb4b8978b87e5189f2ec519d67090e830d275976a1176419f49b60aac23e37709222568bb84913a69e1471f0f63393f2b45dd6a71c242dd64d8e15d932ad256449c6a794324d138b8a7a26692364a45c91848319ed6338d4eaf1274f841418fa4d95a1264fb853b3ac9113e498f69526f150d284c9576b313e519661022892b09264692249b9eaa22b616224691f49b3862a0d24484aa5d17849c4ad1228488ae95dad4284953a8eb25ca34f9252d42556a51c242aaea448692266a8a96ae12529088ac252597a7629cb585a2eeb22e84abd76b7))))
(br 139
(br 87 (k 6 11 0xb4a9286a57352c256d0ce103bcdd13909d6b70ad494e52272b6192b4e4e51fd21668eb29e56c952b5dca44acad6196e5a9215c93715b2b5dc542dcb3569ca959971674f4ac70ab5762b49acad9b1f) (k 8 19 0x136359f623681b0cd32acb92d430cf6bb53cbc618835d899b0cb52ed4e7193c539565996a608a75d8235764d9565694e4f71d3c6096a1acb35d8335093d9d6bb539bc1d71b176699ed2e29e5e29c53aee9e771d63ada71f0835981358db8d334a5323db0c48986cd2ccab2d54e7f19a60976156971bd5f1fdc68fa1c38475235611dc895d95a0a2469c2c32b4b908770870d851abb53a3c8fa2a6989accc9b2e669c7d4f266164e14b8eae39c8e13ac9791ec326692a3ecd5692550c23e4296c4d372263b95b2916a9accc4ee6f1527e9994f2b5c24394f2b59a84c7c1d4890f335455c261a12e35d84251e56936c30714794e4db3493b4dcab7))
(br 143 (br 83 (k 6 13 0x14f3847f42428691d3d76cfd2d3f49c70a4ed332c8496e53d722574f2bc4cddd09668b3334b72e64e49da71b050cf656b84525219ea869fa829ac2c8d5d89eaccaf132b969bacbb95e43a12fb) (br 91 (k 7 14 0x49ca322a71b2cd3065a6e7534eaa5bd59ba8fb9a96b390cb9c99a6715e6993332c8b2bc59912d349e262e4cd859c69f15eac8aa439c24957266ab48499a5791e1b5330cd92c8425612439c2b5898af42499a2a84b85c633616bb04790ebb849a60ca56a6b1b6695ee5) (k 8 16 0x932347b17338c6e9f09c5789f22d725a8758a6519a757609965716a5c99a15b134fc9c1f44f8f6cb578cb2b5565996a5c875a4e6b2cccb3ed8211a85a7d766715a72982166af6993720d766f0eb4d54b60a4e3054624eb36984899a1d57270d5c699c3775d8cd125699c2b91d256aecb5579dc5c9565745557899a96949dc89d5d2760835966af698af659fc1134feba2aa367db2ceb5795a3ed6a2b4a35c87b28cad20d7644c41bad82870244ea1f8a270d5c874dd762268d1c4e142ccd5c996575665687d8fab91ca56b343b90e9baec3950e9bb2d5e8f))) (br 147 (k 8 17 0x869d292a9c8d91b9790b5b93c53d7c4dd134ae1617a533f0b73061694892a9d133065e67156759665b840dc242ce3a6a52a761875a4a81a9da6609bc5b9665a982a7a5e7709cc352b49529619665a972668cd3956e609fc4a586455725596a252b1cfc7f1c73921671b956e8715a759665a889a16cb5b8e507f4fd2f4ca9a70a52a72d58669982971964a533898b353dd6257334a4b0912a795a959d30b16a99c0d4e9f0e5254b548626141228d2a8a1c56a648d09789a46c32cc72946b72e4ab8fe3c946cd71861a6b1b4962aaf) (br 159 (k 6 10 0xbb0b59eab6a71f675ca515172669362d49b3366e4842d5579ecbc2d65e90aec23d3e534b59b88f4dd77338984e4e55569e89cde3615a4f9771326dd6b7) (br 91 (k 8 16 0x44d23266fb42c30e367da176f0b97d99a2e61616b3389a7c384b94ecb528ccd7d8b58dab22ee26af05dccc7f2bc99b4e269a9464ec9eaab6316b134263633513424ac95a1697266a2684a6466ca61627cad4e4cd62d13425f61434f666a0c4c9b75cbc4de368493312543666aa96a3fcbe262bca315aaacbdf6176aac4c9b75d7c4ce269a95f5556f2bce58d84aab5397d8cd44e162c6254b55d9654367257d51aac4d3517644eaa72c6c4d97266a130b0bb5557189bac9ca12fb97d5c1773d38d334b636948b54ce2655d4b22ca3146e34cdf646c9b2e513858859f675a7c66ab42d626123478ef13759552d636212754a6169aaec4356a9a9f7393965f4f) (k 7 18 0x44d033ac28cb5538f69b92e25f2634e36958bb91957334d37d957899d73d226bbace91a6e7d94f5b1a655c9b1fcb5898c334df675ca4ab8ee9b84ca82929dd962354e5c853bed2344d865db8c8d9d715)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x10001006000040000000000000000000000, 0x1d6409480410040000000000000000000) :=
(br 93
(br 91
(br 80 (k 7 14 0x27709212892132932abbab235e761551b899634fdd627a81254e5848d75dd3b9aa3a69195348550f469565398e8e41fa2e1d73b45cd24507bac8e5206128e853c24392128ea0c349fc7b23a896b8a727c7b25dd6750391a509419093b94e424a74f91b545093d9093f93d2b52ee1) (k 8 19 0x42512a32b475a12a71de9727c424413352a5195a1ae558e643a765544cc308a5593d4552b094493e511128e99a610a79484a94f094a67a10b439d69507ea3181425ae8e9d6a725d12568a75651d8c86690e834341125547559425296b99a109a09550e9512aab2b49f29cee2528ca54ab2b49f25cb6811020a6d747509448779ae8aa2c5516c4cda9605ae8e9d615612890d79e8ae358aa062169546b448c28aa0489a12e94a8d7424eb0bba3b1b3bc536ba16849d6893a54e22f1311d4f17d37212ef4b8951d53e6908b53887a0ca7518ad4b93ee1))
(br 81
(k 8 18 0x20c95184a12048fa9e97a6a8c92311d6f20c5f0fe9aa331f23270cbe3646d5f4dc5f81b5c4bc1769e7f8da069727c2e4d73b92e5386b92e53aab5143425ca7a8a7b2b18a9629e864bd6f50d4b33844b0c61d4b9799e6e384732e44493e3fb0c7099e161cc55bacd78f86b94ec39432f14f435ed4b23b0b1ae3394ea5c7e122129cc74e12e484a4e36ef081385ae3a8fe3798649870a461fb5d0e204c3778e14f861b5c9f0f89aa3270b5d1d3be3625c57102c49c277986d721e130f)
(br 116
(br 40 (k 6 11 0x9330cab1f4858c377a6a911864d54d489844f555455de4251330e1627eeb4ee6a690631ed222a8912e8d227ca73e95a36ae4449663bc8727c7d4252a71) (k 8 17 0x11b1fd0b12aef2ee4fdd69d8ef61973350eb2e66a728621a8d74ad9486a9eb184fc7d2f3bc9fc3dd627e761a4571125c92239542569ec388fe876b8ef31e26244a10744f8c471396127514e5fa322a96353d3b30cb99aa160924aaac6730dde25c913bc4488b388a633aacad2848ca7cea1521677aca35cc32e66a1c449184a124291123132429aae5093a8843d9225c8c21ecef2b5421de858ff35135448c2949549f9ae48a269d98719348b428441184711a53f75a7615669285ae6187528471ac8932b5721c549848e41ec9f24d42439094a8a122c8727c439d6a73a91489871a88d74bd3747cbfa191f17f1b9a88fc24c344e162548b12e9ba4c4ba6e9f30dde5d))
(br 86
(k 7 11 0x2440aa97254e20f63a8724bb5cc750ca43892a2550248c642aa557590e0f655955ae21677a55211d63a619221ae3bd0b4663e359431d40a247083d90e895387519c3a9c27721c5d49877a334948522b9)
(br 51
(k 7 12 0x27c931064647f4a8c74f91649a041bd2e49984b90518e85f349634750b3ad4e49a242250d1f46b90631afd17408d76188f88e35a66bf1de7d4f84aceb6b9de8ba044092e9b9de9f5989f5588ba5cc71ac7719a7f0d23ea7c2aebf31cd734a2e871ae8baad2a71)
(br 46
(k 7 11 0x25c7f18c848d29107d1ac752452ee107f4fae423645b85356ba164fa844f58d08b27e2b6934af21d6690647d286d70fa39156e19488aa7a972ac9f0ef9e887a891594a544a93ee5848a10c4451b57271)
(br 41 (k 6 16 0x84a05429f3bcbf2cc27d027d20c8b2240ea349548b0e5094fa444f8c6951134ad8eab0811fc8b5091221aab48b5c9baae2384a9dd7e2b8fe2fc956391f538849caa12cc8b245ae7b) (br 36 (k 8 15 0x21631a248321c184bf3e87d0a502970fa912cc2fc5f2cc7d488e11550b40a7c85863488d24650b40a54256268812467ad727ca770a16a11ae8b98e4d4a18776ba050d102bf21245c7b08d03408d27d1ae868ea894b88c8fa36a05661cd032ccb90627d4f834cd50d4887716c3bafc633bc43a2e77aac848fa9f21266909725a94e44f8f7199e8223acd742652475654d40d1f62a6910e35916668c65553512e638ee77cf48ed95153493e450c784af28c8771ec871ae86a5d124f5659491d8aa052a0959489a9e9a43909f35c9587477948c79ea054271) (br 31 (k 7 13 0x91122691846d12e810aa46502950d745d1f178eea107f6b88bac6b935d093ad4e489261fd0b50a2427e8ca4ad7434b34b9de25c1d434754895725c5fb1d3e10f09112553342aca5190e62d90945489489164a4aa690526685518cd24511d44a1216cd2669452a102774f54271) (br 26 (k 7 15 0x9e9564aa2b094644944aa433dbe89527e2a26915b28632ae3a692e434a9a509223908722d024a93e5c91450902439564f922e11091a52a511c22a88125c7d29ce1244a18484b94e50c2c9e94e6397f4307d4b87729d424fb84d2284722048b244b312934a5632245727b) (br 21 (k 7 16 0x9ed731c8b8ee7090208c6343986972cc35c4bbbc7d3855661966910553487f408d70d2ef1455695102a118681a7c448863f8c236851459c24082da245f8be692052a59922498454d23a8ee7d29c9524486a052e35ca75092324cb340d3e7b) (br 16 (k 7 13 0x1023b8815f88e465091a4fa59a5c4b966911023aa843488a155029507d4365e9f0bf172409dc3e91d3e8b98e6b83e9dc3e91d2e22c971846d2054e0ee9eb5ca727d420bf08cc62f896238aa694652a7b) (br 11 (k 7 14 0x116ab2ccc32849f1149503e97c6d1542198c5b1dd2e35d094a5194a93e13d570e542811443a922309721d4950e48b244934494222c932cc971c42d99a952848a0a2449c439c2c31c6453c5d02029408ea3883950ca45994f190fa3a8e250c2449ae5c27b) (k 8 17 0x43a5c9130ca10ef34aac6387d0451b4556b9192fcfa86a046bb0d2e21234872815091715cc70634088a971fd2a1dc9731d3f2f018d02976ba6e40d0e4892a5584b9424ab5c7f97834866ab2863e4362e07d40a5cb324440a54a17783ba04952446f5fc6c204751c422a85c2168aa14275185150a78d8aa1dd165f9cb291168d9ca42ec675d2472d64d20a17092b9a9a67225427ceae111b53652a8a04409266116618c814aa463212240a5c59a7c40a9c219caa11c897b5cc70d24f926539431f1c231e170f45e1222c9f2cc83166931164fa84072554f942915c8eb0be691ae398fe811171d5723e90eb1a3a849d6a7244930fe85a85127b))))))))))))))
(br 133
(br 83 (k 7 15 0x42a046122484a369127e4587527ce53db1c3da4e670918c912ad24e84ba424d2b31cea4189627d634752b0bc4b20cf61d4553ac652149131ce1568751146974ae4a32dc3e8ce7295a24e8724d224d8bf31d2747e3acb0f61c31d4ac9f8f90d9396ecd) (br 119 (k 7 13 0x11b1fc7529b091664fbad1327e87a369091b9789f4766a43e562371d9bafc84a3ab71664f8874dd7eb91365192b50d3721d0f4fceb498ae3aca33089093d91a570f55c43d325093eeb3593f28d4b26a575dd571dcfec3) (br 91 (k 8 21 0x252a12141b4951ac318485a1c59a248a112a6b26a35cf5153490a49ceb44cca990d213e7f4c90a7295a512e2288cd4253224e6b44c9ea9a419cb093accd94a2a8102d0da4d90b0933532288d2390e64398689a3a2548515a4593e8111450d343485a899d68499a991027295a513590c21e56b342d425322649b19ce5349343accd94a9a57113348569366b66a3a61212b1ae2285271f68fc24eb8795a2854d12a509a443dc63a8910e4bd0f4d89b3988749d132b484a6437a6d9644c876097e44d0d226bf305d626451184195062655a811a59a75) (br 99 (br 63 (k 6 11 0xcea1c4c4b9264db2c35afc556126199a89bec6597e385294ce2684cbc55612669c35f0d657d36555137d91397d5c67d8b8499a70a3a4f91d27e271f226a48c395a3f27) (br 73 (k 6 10 0x1d6564252272cbc8990a9f2fc6597e4d8d6508913949fa99d73f0cbb3aaa50c3c708a127e3a3951d899d71f) (br 68 (k 5 9 0x849d661a641150f1a50e4ca5432cad2650ea10e6489d661a5c4bcf61ecea21e696190f395329b) (k 8 20 0x102875345698c9ba3ee112a22d021169f5095b2925284a325cd444b95a409334f9871508b4c82988eb92fd3e0a6818e687264398d6239d69f50895c3d2f0fb2846b11cd281a7cbf3ad367510e569861a50a3d8ad25c44cd275a6c43932a13a84425497429223395a25d9627c7726c4da0639a1c8b3a86c0e275385424a932618439223d95a6b4f89413e879ca8722a31a44e2338876095a6189f2b50226c48a2c284ad29a0639a1cea2f0ad244854f8ad215424c8ad2fd2e1ec1a4eb3d90e754d8e421e729c4672b50e4bd1f3d89b1dc8b618a11dccb408bf1f65f9973f1969b9427dc3c50a1b2f47cea43142348de26c6f3d92e17e972b43da6ca11164892e56a1cea4d0d63ee7eab89f978a127e3e47e4e570a4a4495284d2286522b4978c93261)))) (k 8 20 0x132b31123aa6ca792f4ae124d93793a3acb0fa3ecb34dd261966926512c329699a560b3bfb5f3d5248ed0d134ad97099254ce65d9c464698e929849c289a36979fabe43c4be1c90a6695ddc6591b9fd9c77a78424eb44d324a8f6499dc759c284a26979794f2668aa9687a365cc7424e1e8db85139b89719d0f47430d2f2b244b31359592287a644cab4448c29593afc4b91d1ce6e55c8ecdc97358ee11d9bb0d4f2b86b1dd720c3b399c9725674d5cb91dcfe3a93d2cd4f0a19ea6b2b4dd9a53c7706b33856a7d9d2f0d681cdc9ba5e5724d7e1032ce6e86a5689afc571fe4e9f1274195a49cd624e99214a3668eb49cb328cae146cd44d273f92615ac15c84392256a1e95a644c8871a49144a54899662ba7c87a3689a4d7f1f)))))
(br 83
(k 8 25 0x7b0db090c71d2122a823a1698c4333a248728ceb27c7e1066722ca31190942a0410ea6c251251184849f6b19deab88922c7f16e3693844a2b2345d274cc53759a41d699c5c9547cef3486930ba48d9d651a848b9dee12669395e49e3649d2b0873850629ae699c7dd6475093853d7788127aad81afc4be36758451d4eb45ce18f87f3862a46c8da2ea99f68b1f6a340d0e9988b0e49121c85384e95593e1d48308b40d0e48ab4e919c759ec9f5fae48ca6a708e11434ccf7358f8534f674d453f5d64e2468fa2a999ec932ac3d926e92b62e1fc4fa6d357d84bec657a133d81b1c214d2267951dc21c7228ab449a8c47cea650fe851f43a87f429a5721ae8b9ec9328d4227e384ce8da1522cd0fe9a96e0d2870d721d1266adc930a1b5cd23e92214686c7d4d9393d49e3a818d8d74cd3531c9ecdd2f49e06cb)
(br 138
(br 73 (k 6 11 0x9aa1e8eafc26b3b5651d879f675a6c3ec9f84a3a7f106488b91a4992532587a7a43e3e75a36e121270a3a1d72b0ce9bc3d2f45d86ef) (br 63 (k 7 12 0xb393a1292a3f550ce2ccc35792f2b07b21d363a52b4ab5c4f5354cdae4f535495862672b4951f938bf4acd71731f70a3b0f1434d4b76b9726185f9af2b9393d70834cf4b950e3b1b08343cd71729f608a327ca1a65861872b43c5cc757eef1296191f2dcef8484f9a4b925699c25ae3bd0f4ce3afb) (br 53 (k 7 19 0x15e3989622c7a9b2442525c851f465a542de6abe94418d365595a4b90a368547796e0e93066a9b2549125cd22d0874d8915595a4b8da390b7349863d9144aa049597233a1e56a6426cab5b92e122972b481172488f69926c77a7d7e2a631a6641c3d2713e55a871f3ac99907176385b9de7da5c9f172996087da5c992459675) (br 48 (k 5 12 0x23e18735d4860a6d952bcab2571289081449f43bc7144a44e10514fc455e4815a5131d) (br 43 (k 7 14 0xca713bc578414a956b71168492e57922c315e4895a4594631ccb3bd5628d86655092b56e511367796e2dce926a55b04d22d16e348975795656922518e4519144b95a30d463ea04424ad4493e7089f3490250c8bbed1f638a32449f31d7227ca325d8226caf2b49127d7e26d9675) (br 38 (k 7 14 0x4d4912b4ab1095b98238a423d90e4b92232cc1559a45b92e450ad5c86d84a64979325b90e2368b9f76f16e7dd6d331ae4c9965f9231f3d89b2ac991965ccd54918f21348bf2dccb0c16b996a325c8a75) (br 33 (k 7 20 0x31d2a3ea1cc32dc0ef46d6e4b982d7b19723ad86694a9cd4c39da123be3a6927e948c6248693e843a6cda1516e186b71d69b3bcd22d05a9aa3a25caf0af25dae41aac91348e412eb71ecc334914146d75b98e61a043ad068795a991465690f3bd334752f1ecad4d93e2128ea247d2b58228c912649f26d7227efb267173ac4f95b1f638e12bcd72668dbad1d5f823a9b5b9330f46d9675) (k 8 14 0x651b47d0541d335348b4328da391143ea045ca642fca3748fa7d857996a36b9d4579565f90243d325b8b709fb1a6e22b0441afccb3a88ea2442512c10916bae41895e59afc4b936c332c5e156489a445146569568126419caf5f8bf2b48360996751cd6c5191d4252a488b72048a254913490f2b5321567796e6597e991de911de38aa691a7c5c89f0752f2dd8265a8cea0ea709de990c639abcb72acb31826596ea32a651a469f1cc7c09534b5d1d2b56e618f6228b71c5024c8c3ac64d67e60c3c8f97eeb27efb16e5fc6cea2768ecfd634251b30446cc62ae7e94a247333))))))))
(br 143
(br 73
(k 6 16 0x13319166e11fc9d9c2848b2aa6870fc7726b571ee1e8d88b8ee7f38626bf132cd32c7090687919385d623b4338626c70852b4b9708553866a1dd372fcc78ca7cef)
(br 58 (k 7 13 0xf68eb5c0b68360a7c1dc7d60abcab1ae2f9f63b8e2329833a46541adc418facd0b9c4d42328ee6b95d22cab265061962ec70b74acaf509164c95651b2c1ec5318c834cafc0e277982d75186ba8d0e48ca30aac15781147b4bd2584a3aa30d744d0934a656e19c872dd962651d2845794291638458321696e57a657e89) (br 53 (k 7 13 0x7b2447da7c4faccab45cef12a55942b712a3da3a579225987090e94c4d3ed707b4a972419424f956c711346d0f9ea32cb0834ca3abf084adc638835b9a47b0d2ab0695b956814a88e8725595ac71ecbf488b722c815091339427a34a5ed75b9825fc2418d7e55ae53289) (br 48 (k 5 10 0x5f906992ac4ca54264d2a128c34c743951d349222dd425185797e6928c8a4746928d024d53289) (br 43 (k 6 13 0x1c481464e90af21e1ea124440a8c9f2ac5b95efb15717156ef1961ed8e7797e4256e22c1c4676390a912844a942b7348a31bcb7228cb284b72b48b28d0289) (br 38 (k 6 14 0xd242adcef31c6590e5c98e778ae9c434a0d7e99132912cc1edae77a8cab0cb518de5585b916a1244bf3494f4ed193ad130aea36d72b50f3bd16438d743d4655ae4c2a4ab8c253289) (br 33 (k 7 12 0xa12ac9121ea4872284912acd28c8e527d1394a045c90f6b93d4a55157e275d04cadc872cca36b884a657f1b10255bbc2dc65c6d2a509461a51b47556464b946d094c8ab2dc994655a2868cb1ca314633b2c6b8ce1a47321e1e9da2656a3ab7408b72e5de89) (br 28 (k 6 9 0x1723e9069f2aca31725f84521506991654f52b349024ca84578fa519562ad22114b290e204e522c25350b53289) (k 8 17 0x424e1334312e43538922990b450922691944c9225d0a32ace27098224a5cab2669c4851b5320b9388da9950903510b74c8a343abe319732552131aaa92234a3a812aa9c9735d2be2627caf575f635ccb2ac899c2b712abf8d855b05df3d04cc2419334e1286ca284ab348d75c5551ae63cace520ea644d3e2bd1b28e5f290bf17cc74a863a550e57946244cb4bd1d5584a955095b8b93051d18e7795e35c8331caf5b8cb55a542a95e318cb2155677a445b8f6a134843afcc72bca30aa2561256adc4595e5b8b7509a48a1064399635c7f5b9569508cc752aad2845ba8d021d77326b1b574ef24f1918e5595e5fae21c6aa35c7a9595d46d068795a28ddeb903883b851b636b89430d2b7b983985b5521d0272a4a77c253289)))))))))
(k 8 20 0x44c770e14b9370f09b5fcdc4ece14257f170d297a6e4aca13a61e44cbf8ba064bdd6c713f5ae1e9f1c2578af43857c3d139b861a1266c3ceb44d3e2770f21ee1425135f92f2ce42481266aa509d30f3ad8e13250b0cab2b446582af33489a12bf232418d674942c78b8930ea2292640a7b2f30c8da4643caf2fc7f62c87a72b7618c29d29590fa4a373526e8ba37554f5ae4ad2575875a3755634a4df5254f6762ab394953d899371559ca9ebea6713939555ecaea7b1927675a373549f2a6912644ea6c488a4098644d355a487c9487a32c2d74232d74ee1e959d689cf4d38103daaf555f53393a9e2ca61d0d338ba5e959f615587dc585204e5929130c5252069a5f47528687914310755ba86812cacaa567b0925e908609d3354955d464d2288bf409f51329))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC6_1 : ClosedState 0 238 (0x10001006001000000000000000000000000, 0x1d64094c0450040000000000000000000) :=
(br 93
(br 74 (k 6 11 0x30230916d721c4a4591e5ae5090e7d2b221c8d3e87da0916af0558b8c24a459464793ebac999193e889a0c745793e438a12be86b68aa19c97284b32bc39a7dde22a755b8b78584947424c551b09) (br 58 (k 8 17 0x1fc63235ae23446c3d2e24a84a1681234b9778895ba8c4ba4c4990e43d091f493449161de8982a9ecee8f468349f48f0b687916894babc1bc874490647cef3e97e45c875c92f47502ab11605797e7721cb725c8b2508b0915e6f22d123ac6f22d090dc871cd020de7714c84a3c379ac8b46a7c8b897999161ae6d8e8d3604448728ca52e121e5fae51d92892b84ef34c319a621d2f1722eaa35d3b21caf4762aad21e3acb9474de308eb4b46b93e8f93587ae51d9289da26759a494d6499a5671ae62e394a4cd5291deb93e838d1f52489aaaca455d41d2caba8aa969644950b594b222e64495555648a0ed7612a1) (br 114 (k 5 8 0x1172dc2355a5188ba35425bb5c28c976b96e4fb0c2ea320e48ba251a5095aaf) (br 138 (k 6 13 0xa32ac559445192655a043f8b6878af2dd2e498874f8a4a125b5191755a34235465b92e559342355608a9aa1e8d5793e55146599564f84ecfab6a13494d51a5d02bd0f5c8c51a8e902ad) (k 8 18 0x6d11736a12a115e509f428ab424ca3448fa1726d508ab28c519f50208a878da40b855a5453d0b9426f247f42a8a7b5d2a29ee94384b9426baa0e345048a6d27a350b1a138da4a825274a635a522a1a368951b250faa68e125ca156836a24a10e4ad21aa4a3481928204fa5c8e15694216e97d451f4cd1a34c948b850812e89e881434a12aa3427b495051a2592dd4a486ab8902206ea17245ae8618828e9729f24cab284da234811e55b6507d1b49fa88729e8251544f9566d0da27caa5d4485d35d3b045368ab6d2bc9c9571d2e434b323ca925c8c394aa27d509a51845c48cc753944981476a24667a5511d4491db28892cc6b284c2452a29e8d51b35)))))
(br 113
(br 155 (k 8 19 0x146499864da9e264c324d5ec711b31d0348d5f2f08d2655f1f12342d8e494998fa1c4c92a50926519c224a1ad1b4cb851d53d2730c338c63ca355e2bcee25493264a128c2a895708673187946abd0f0f1365092a56c5c24a99c9c9b10f1d17f599964493650b0c4492a1f487519364955ae1878c326cad63a2e97077225c25995a50a7610e44a8d722caa9a654121e95a355e1c257c3c50972ad4d859a64a126d86ef0935784be1e95a72af4c8e1474af568166e29aa64ad5cafc7da2e2e569565198e96553470972754767226d3345cc372adc2bc4f63a5e8f92e8b8af2b57e4756f13) (br 135 (k 7 13 0x474235854287d4766ac31363e9551f48f3edc221e3a24a8726c7d84a8c22f5953d2e7789555525849350ce51a5e4e21d278eacc4e5368e89770ab4849268e91d56afc4d9661d535455463ec36a6a992844947eb9a8cad6389aa657eb91865454f53656186ef5451d26d192367a4f5650eaa4d549ea544ac767211b254743e91a235334f14246b0e6a58d1d49e5eaf) (br 119 (k 7 13 0x1831ec55973571b41ee4e8da5ea30975b97e55843c9d468306793a36a59172367f20d4bbdb1ab492724e97ab855c9d1b3692747d2f51ce425d2755c91b0d5e30d72558e12bc4719c57a9f5721292a83272129751cacabad2368af2e546ad) (k 8 17 0x16c89a36a59fc3ed1b709369ad5c23afb57ac689899254af8d94685adc9c9434663685a4a0aba7a1a97ce62623a9cda4ad55c4263655a8d5f272068585792e559fc81d5d3393afc48ede5797e0ca95a83132f32342e5e49ebe2fc5cc814c923618c32fab8af1c31317e25c472fe26a5c9d2b10d5264e95c8e9e7db1c21c995991e49956568870aea1c773fd2c5b11a56a8c52ecf7b15b772729595b1b25672899708e546a6b570d6494aa8daae569472757883099394854392645a84950553ed2a5091a46532af15ea308746a16ad63897d5d151ecbaaca9a84516c994d4873ace44d6aa83156519431d15e8eb956f1f09b559c261966568ab254972ccad5f92b20c9b106959caa111a5cab58e5ed6f22b63075aac9d1b4cc293554354d428ca9a8612252a1ed2f3ace461b956f17))))
(br 133
(br 73
(k 5 10 0x675ec4acce8fa5e9f0e187a273721c70a5c4d93539542384c32e546c713e5995abf)
(br 63 (k 6 13 0x31cababa86a6b1f49cab92eef23f8d27a1d63acf6ca4f6ea4a94f4ccc39aa2a93c3c2133d3ee1e6388f26aa128e3e93c744d61e2858e25dde5fcac63a4e8fa26e5) (br 53 (k 7 14 0x454551d4790ca3aa041d455455352553e4253549ceb87a3a5651d2544b66f2720d1f72adc9389f21c9787a3e27d7e77acc87a56267354553e5988799455454854dae443d1d4ad0a2a88ecf52b4aa6a72a845cac689abe758872e4e13ae1e9788b196c744e4e3ee3e575414557ead) (br 48 (k 5 11 0x28c7521c3a942c721f2747c1d5469592e4dbbc879273acea8e9cab72fc5fab4b3) (br 43 (k 5 10 0x87906a30d2a691ab72857f1c2a6c744aa2aad39428d16226b9385f643d1d848fa75) (br 38 (k 5 9 0x2b4550bf25eca75075972750954659dd45b97e5c95a2e4ad3ac54e5) (br 33 (k 6 13 0x8347c4bbbcbf0b787a565f93e5095b2910e4696e7917e6312abac4ce51324a8995f9720995c92b1f32d4622a8b4cd5a44ccb3bd427d8b92fcfa75) (br 28 (k 6 10 0x36a1a85574428ba46dd4552bb151465091a4ccd4e505c9d670d3cdeae85f98eb9385320dab9385f611a4491ea32e61275) (k 8 17 0x12b44d0310e830995353e3ae1e8eadc4fae495a3a1f62a4aa8c42a848a90aad15ae50d22f8aa438439d6ef31d4613251c2495146eb21d6e036a64791f8aa77a7ca1a3e7d90647a06a35c875a26b749cc725c871f54222cb2cccfb574aea5a954555a751465c9425683e91ea313eb91dea12b72a13e56a56ef4dd279689511d5b97375396260715a2e4a12b4ba2845a5b89f4ad0f4c91a7283adde63a8c8e9ca7590eb713540d3e46d46b910e3ea84c28daae92a8aab4ea110b216e9f0db0f4acca2a95a28c9f2dcad8a8b7428b74a9ca1d6a31d64b90eb70553bd3e23d46b916e439de63a564ba84459f68aab4ea1b12e194468fb15519425692a899ca2b47dae4eb16f0921c7d3a894ae8b92dcca2a95a28cb92dcad8a8b74a91d44dca23e8ea4e75a8cb70553bd3e51ae48e90f476ca95a6a72a8457516999f68aab4ea2f)))))))))
(br 138
(br 73 (k 6 11 0x18e99cad371512366e4a5919a93b5669230c999e894972e192c3c579565995a4cc994961e69c7c318fe4d89dabe8d18c9b87a3e8bbec8fa2f1b) (br 63 (k 7 11 0x35d2f47c5fcacb5a9293a664ce569e899b852792c3c2e4ab958e192c5c2e4ea48d3e21ca5e355713e451725b9593f4d53d878a326caf2e4a0a7daeef1855757211a3eada2f1145b6b8ef1ded784a3afb) (br 53 (k 5 12 0x2bd3f47c494fb35cc35b95e2649b5c88d26d5a59c3caba671b05b1ae75ab8c32ce1eef) (br 48 (k 6 14 0x2bc4247d4087946a8c5b8d284a64ab2b51d21e35c5bdaeef47cfb20c70c3d1d5197e1c30f4756e4ace5475564755a89) (br 43 (k 6 11 0x2dcb92bc46972a32ac21eb22aa3a5cab45693345d3d24e5ca9325878a38d84d9a63ea2ea1ced1d425f643dde89) (br 38 (k 6 14 0xfa1e51a5c932a316e5f90a4ca5c8eab4ab10f57c70a3b6f1de87d6d3347d464c842add365f8995c91d5595a89) (br 33 (k 7 16 0x5193e57972771464c93e5c9572b21234a924c9733d1323e9565c95e6ba3abf15e5ca3aad22eab893bbd1b4bd462a3371732b4d5254f47dd261e212fb638519567d3ec8ba4ea19f68dd549293baae048ddac0fc77518b64f9e77e24b0f4bd2345d1b1ae84a3afbd5892c3d1b1aeef21e779ae8ea12fbcb8a3069154855b9c269d54798f877a8c8ba4ab2a929ec3eb626e92a7b0f47d173ee6689) (k 8 15 0x117247570ef8da5691a5e3bdf6a30d755d177da4ec70c35197e5c95b0f091abd27ab81d2dc8d34d46638fb878ab96c7da8cc7132929f70f449570d7779f6a322e4cb1c4ca4a7dc3cb30d8af2b4ab174918c7a19062dd4669a244a55c49c89778d37da8c8bb1c49546919670f1790917284a645c54184a3ac4972891cc7c106754ba3e57893a5e95a3eef519254acfb4f43ec992e54629aa7372569fa6f1f2ce1f5b1ae9fa3e2e4ad27a9aa261e2de364de2e1725b95b0f45c6bbec4a598b92ac9f2b42e61e475f689178b921294a247333))))))))
(br 143
(br 73
(k 7 16 0x3eabcb92aca10b98992b75ab22e63a27a5fde4acacc87af8955d5653950d477120ae43cf45995684afc599dd1dbd8954744559485396da2aac29cb1346e864766a7f292848d25c8e59d86ba6f3b31c5a35c6710cc71dcea31e2e55a343e8ebb697245e76aca3b1911b5f88923c952344aa4a2922e92ab51b5787dabd7216c194dd3e4c8af558af4d51b59b845593e9ba368b97ed3)
(br 58
(k 8 16 0x8b2532512b093ec778bf28eae338a314c993ec8b6388b6ba2e5b0735b845525724a88b569422e51d518fa5585193c4f88ad31952b394321ae9f284ab28cb78f0ef49c8d578e627dc23845a114aa24a6d524455c8fa72de427dc245d259da4e8e840d54955d51d39627371d651a1e7789532c45848eb425778b8de23c6728cfa870575092a5f8b92845b9aea31024f932192af1e05b9cc694f9135795775156571568b2fc509578f2d8ab27c43d2546a5e1553e2f24aaa8622c9021907d1dcbfaa8bf92914e5bc8a114ccb17c651f4952fd0e7f)
(br 53 (k 6 14 0x21d32b713247ae44c916254692e4794f91eaf0f21f52a2555eb312b4c91aa126aab0855b91e658328ba228aab92fd3e729421ca42a648f27d5e2bd2a34c8d5683ec95352155689) (br 48 (k 6 11 0x469022cd6e9511aa110e6597e57a644a8fa8ea8c21d0a2aa4aab08d2dc8f24a429caaea655e21542255462055a2155689) (br 43 (k 6 15 0x166468de3d9025ba5457a52439729f10ea32ac2988aa1087569a6409065f91606689abcd3479725b86991629906e10fc5fca4874f8e5215424a48d20487518854d55689) (br 38 (k 5 9 0x47456a14150d45f97259946569145511256994e5) (br 33 (k 7 11 0x11b3bc579465095d4c90255d4421d3e5793255942391c24c90eb58814755d15535aa8a1266273d09f3952a558fa429321a48550ca451aa69985522f3521525396522367dd4c75a2f4328cd3aa8b72e4e51deaf1caa11f6ad8989f234b7384f289) (br 28 (k 6 14 0x10e8559996418f2469729f2ac5ca8c42a6a72a64a134a114ad929555d5352a886a6a9f264a3494ca1325b1325b8e645429ca89) (br 23 (k 7 15 0x2545d19422d335055d4a8d39a8772fe4a72d441c3094cd4122c4946470a652a9a8559288d1a4b9204cb3d0b34a91647946579564c8fa50ca443abad28452b47d928b72bc47a8d2532846c24413851d4a89f254ad2a92744d1d7295689) (k 8 17 0x1424c94c7095672cacbf4641cb7912a3e90549aa8e51a47d266ba92a6a21543290aa2e90a328b92850e518321426f49446942533ed673d063c4d2334ccb1cc72a8c26481256aa0f355c2acaaea4a72de423676169c220653a5228568bae11bc6920470a343b8a3ab95d2058e9915e56c5c63a2eab2d8518e7350fa5507d425464fa4a650555795a5ba544ca2ee54388dabc4cae47796ea12b499a7cd323aa39ba244651b468ba4c8e12ac5d264e5b285917e32ae4a14674226525194e5c69254e555396f2284992556d5942d174e54d65223ca3254a12667a2642ad1a708ab3487745cc74c96c34d725f9a548d135796e51914286af2b49f2dca65599615b25394ab8990623ae551a1c31d1b48c6744d333d94348d134ccb66991d51cdd1225))))))))))
(br 158 (k 7 15 0xb36b92e4fa5e5f98e851831fe4a551ae5fa1e7509b464d3428e134ceb9517e75a3687d943ad656ba5e63a1e95293350da1b45d2a89f594ca9a85d20484a652a2654d429133ed1b2330f4d52624687a7caaa6b5321270d94379332f23687a4cea43ceb50d1b31d134bc4d4ca16d2a42a24ff29) (br 148 (br 63 (k 5 8 0x4d56504536c94518ba650da9529a8513e51b944961e8b9f68da263ae5e93) (br 58 (k 6 13 0xfb194d4e134caea668ba4a2544092aaed54a1a7e4feba5e69240c942670f49cef4fcd5c24951715d70becaa5946d57481174aaaca958485321c45181b8a9272a6a25348a1174fa89) (br 53 (k 5 9 0x5795a50c3ceb44d1b2fc4288a1685b9948534955395352e85d10685394954c8a6aaab72ad0289) (br 48 (k 5 11 0xda2a8fa32cd4ad21f252149aa5456b944be4a216ca4a91746e6a44dca93) (k 8 21 0x15565194e5254cab0a3290a4a870a3325b2ada55525596baa69173ae6a72d6c618d2156690ca5692a929ca7b0aa3295ac317e0c2b470c3e4a4aa6a72ccc5246d2050a34c8a2acad20456a14aa27d2f594634652d4a8579571743d1b7285092b0f1c31746e6a9306d2a90a3292a496cab6917aea9a9a9ca29240d555d594651f6951176b942a1cd4e5b782a92b551aea18fb35394b2ada3beba72a6b5bdf92345d133bcfb0ef4dd136b942535f76fd5889b5d43284aaabafb21e45ec69aa6ea6d6f2e494954d4e599881136509327b142559a46b9ca56b0f064248ca4a84c3c465ae63bac9bc4c4b9a6fb46d264329ab28ba2285d428ca72885154e54993413f133ed194252a428391055a5084f9142d2aa3bd199a9ca5d12a728aa3ea04329ca42a6e209a51257))))) (k 6 12 0x12b505578994155e067db5c4adae6147589a37374bc4de264be06c726a18783928f6496b6a49251ed495b5f6474386a2a6c966e2c69ba9ab6b8559426570f10a96a1aae8aa4a8b39a8ab30dcb17))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC6_2 : ClosedState 0 238 (0x10001006000000000000000000000000000, 0x1d64094c1450040000000000000000000) :=
(br 92
(br 93
(br 138
(k 8 19 0x2249f2cc47912a72ac0ce518f2a7448da458fe47847946a7439264d47f4f88b29c44a3c6357956750894990e3853b21d3e21d175589f598af0ea8f19ce95389bbbd1f43d467d055369431df494846d22eaecd50b3aa442455e438875593e6388f9de9f2362aabc386c2a723eab4788f2acc71de9f22e55a9cce0ee21922af0eb2be2e439c23b886a73da34448e20c45a21e3a0d48b49439104a4a3a929e471614912b69795638c84b2aa25924218854aea4a45d3b2acb255468eb4ed590944ee67490740e90f5d484439b4eaad)
(br 146 (k 8 21 0xab27cba89164690da7105d3844a2bca7449e43691223cd21b43d176a27d08b388da3cab422e314788929d513c90f1c71729845f1b5d30c9230cba2aca75ccc33388ba9c93284f61c4791655a8d08a3e95a0946d5d51a1509f29cab448559f4a12b45593e5da8853a24a19e86b0e479224bcb4a3c8725921e539562262e8f14e31a2e7b4687128479349540828d1e6a21285393e57a34a1b28d42bc8d1fc8b21d4e4f942368c71dc3c9162cabcab29ca1478a123c6a087538521b916369ec932323fa7ca11f83b8b28d34c464f63fa7c36ac23ba9cab2488f11a99b5c8b22e932fcc722ea711e89a7cab2989f2e853a348724c3fa7c57926ab338458fe9f24c8d22e6b91aab1515e4aaa1388a727d0f7491f2130f51845926104391651a551b55a75) (br 154 (k 8 14 0xa70722849a2867a10e53a8d126d0214e51a3ed7453a2e29ca359424cf424a7b2110e90892252c633a76519e6ba0792872a48a9c1e49153d743ca2c6842553a9eae9f6ea53533594e342d51968d7574eb53d331568b45cda7508b45ca70e2ab3a855a3c3a944fa2ad1a2bc1fa7cab2e88fa7ca72acce0318ee754491646a9c9124ca7937bbadaafa9ab19c21fa7cf60fa48aacaf749545deba42e5a47caeccc284f6e3d093329c8b28422aba8da8891284673a45d09f8cd7436916ca35) (br 178 (k 6 11 0x8f9053d2328f9e448a7a250f49e851a46ba12891248af284a31ed24ba899a16911e65b0d0a33c80228c79232a4b33a51287a45056cb48d5d4f259086c6cd353a662ad1621cab2b62e6d) (br 34 (k 5 14 0x2b4a728470a569f0f611243916369ec673a54e21d5a21cef5194245d2621677d3d3e75) (br 26 (k 5 11 0x5444d1a42aca13e8ab4584591a7b23d4e8487b1749f284672ac509c45fa3eaa21d5a75) (br 58 (br 194 (k 7 14 0x21caaa9da3090cf55baaec43687a96e543891e5195a31cd73bd4f792163ad0b56ce353dac47946568e353d7477a6e6b98e2bcad87a2c0f55d42e42a48a794e552c9f49ca9a53692aa8b30907b4bd89adc5d33) (k 8 17 0x6d216968892fd2b53c34a7c854912121d4f5d24286a921246366eba8b14e5469eb8a9238d51ae8b27d0f697b121a63e71c5caea3b090710fc8f28c8590b908b27d17e28e6e6b98e53a784f8fe554b48f2c2969e49113e4799ce928d4e2448f26e63a7c63922a72ad1629a536bab8874b896613750e2bca9a4b4ef4bd0b47c97a9c8b45d33868baa5b4f29a9eaf29caab5d1c7174ce425554d4f58d4b425704a6a7a9ce65210a386a7a492ced46c57990ae22c69dcf692242a7ae89f29cab4594984836a9c5e54f2106f22d2d9092136d3d49242a4d750945eaba509b98e9f21c7ba789f2ad1621c690a42d2ba9e924192ba868ce7495451a454e5245984890a1aa4a9c90a1b4f45ca8a5a38a429ebb35d426ab95)) (k 5 11 0x1564f9b489534719e944544673e8da391512861a368711b4629e97469))))))))
(br 113
(br 97 (k 6 14 0x538bf4c93f150ef4ca141a48d20d0a50ce22ab0f1fd2f4c92208ea18fe994996e43d2f5690b3ed4e44d233ed4f1330f24d3e21e46932854d542c7) (k 8 19 0x9b95a9329c3488a9aa829907b3a8a20ca8a9653291272a9ab22e23f9d4e15469a29a751a5519693329e7a4c94d5053d29b216b4b9b12358ab850d6c4dc549576ea0ad8ee641d4e196e144f55136dc4568244b4eaa68d40da3f624adc286a1d0c54922e5654f8fd7436aba450af3591d1f88d1155a85b28539a4992b4359a556ae6b890b49e422b692ae9731ad49575c2109c2aba6dc49d4257a5625513870a2e6754f44d174ad90aba450f61d52b224671b4915393e5794227d5a26d6e55aa87da2693a2e87de4aea92a0c7c5aef2448c689a3e391135693eaa9718ed9429cda388871e55a428873854d44c63469732b55d4cd444763e9ba1f3d9290b13e4c9472b149429224c93b49cdb55133aca4f0f0d6c4c744bcea4c91aad8a81d4f29f13eb72bc931c23aa8ca1ace7da9c8d0ea468ba51a8412a2a544daaea666ac7))
(br 133 (k 8 17 0x93778ef9b87f97a4e5396ea309977844a1c5749e1e9123a93a5e1f67556a1e43c9112b539f684932750ea3513e551464c9493a996ea109b89d5630da86865c49871d089a3e9e9b5493aab41963a869149fa4e8f8755692285b2869264912b45393f58d137d93252612750fb265093a8d449d1f4bd213a914534632e8a2126a744cfb424ea0ea1789661a9c9f70956aa23e61c75273ae6a2aa8e9c297cdc8ed0caaa872b1599fada8ea6efb8ab1c87a4e3b94e29cad2644c95a851327f638ad27ca7126998fa24c9f539d432a2a9a93586a6522bf11d4789911ead9f91d4ac53d55358f84254e9ba3e89b1e5e25686a3e97a9c87938424eb550ea2883d0c532ad11a47ee2a6c756e2b429cea28adc2b4912c88a9aa657ed3) (br 138 (br 99 (k 7 13 0x349075995aaa6b9559dcfc959128e95b1f0868fa6635ada53cdc524ea53926579324889929e5650c7348c99a56a76b893a767556c5c2669f264ad8fa468b826aaa7116d2195bac224d7218fb28d2535e3e2933f6658799870a8c34a5e9b2b89f2449b2bcd624485235270f) (k 8 17 0x9953a4413e99385de5b99d4bc7f87a8c0de755591e359263f9175393e2344327ca72764ecfb4af0624317b1a4c224e190a363f9d7431564494e4fc8c7093eb35786d0ef1fcda5653b4f4b2a487b664af908499a9d41d68dadd3549c7d92f49e12ef1c4ea452662147f24c7529c8b77a36e1519351466524ead1b4978849f6a323d235ed6524c733d9354ccfb4f9d42c82c8f23ad255db28da9a8e64fa3522d71de878539d4994888ba3687a4c8b9d68794c43d2629e0c630fe909cc8d9d75357afc1b44ece1426ba2c8a31fe923ee4275aa91f4bd3f4dcfb07f428eb57c5c870fe26dd690946ef132bf95871164651e46d0f6750fb908b745dd699a34188da9956897a4e9bbbd1f26e8fbee3ad3)) (br 143 (br 83 (k 7 12 0x14346c7b28631a3659aa691abc21d324f5d256a449aaaa428cac6ceb244ea92a8c9ca3a4752b0d6ea2a9594750d4287511469266aa242eb4dd1d49e6a2b5274251d92b4c8d8af4ccd375afcaca9e8486ba32bc9149a8d3ca899218ee5b485d6425f6c7) (br 73 (k 7 14 0x236a1a26874dd172329aa444349e8eb551d63f8b76521e75c943e9124ccd55e132754d44c95a652152255d094949aa4b0f4cd46d70ef1ad77338be4966e15a8ca56af8b8fe419353b84cab5191dd1e2769aa4b175fb4c84844c5d090f68b579424353512521c7b5d4c946c7) (k 8 21 0x2fd1911a5090a4ccf44c93e578912acad5d4aa264ab2bca315ad392892a6ab88da990c6a3244ca1a422a650a8924a428aa264fbb2a7a03da7caf2b58e55946132ad69c94558fb56922551a65192265132854489457869a64371f48d2b4349164a2a3351a84f91a8918f512a3352a81b5321454648a24ca2f044a64692350a2284fa3a56d94ca244559a82655a4f9463fb1c519563fa3ad3928e4428bf4f64a2a8ca18e69c944d5326513e569544c95a854490c2648d4288a264ad328264bf245126508b4c914559a9342dda66397e27ca313e3ed5a55194854495c13259956d757885234994887f1128f3bcbf69844a7cad2858e6b0991f54627c87488b745caf6989f22c95a658e21a2ca6a995f8ab0bf89a8691abc4fa443193299a12554faa315a51935574ad4cb1c2b51e0db5d4d53231d46488af55b4d1275))) (k 8 19 0x8da6e50d5f51b5cd326ebf070a7e6ec714f50ce14d58e50d355f93534e372f17f2b1ae51a42638c792c8cc39a63f87f9f8d728cd38d885147754864615ed795bbcb2a4a9598e5f8b71574f4fcc32fe3681bac28dae5f83ac4ceb40d8e23a40e7a869b440d19434fb3ad7448946250913a8d54e29cd328c8a3ed1b43cb2c5c9f92f8ba4e464e93eeca3eea29ea9cae8ab2a87db1cd328c9153a266a28c8f34c4c946c743c21b1717e8bc0cfb17f1b23ab08efd525a9ef143da5e4348a90ed45fa4e8be94ea1d4d234d564f50d4c8fb70a9c474ea34851b5d1d2447fb281d49953cf54d485139542887a267584dee24cc0cfb53b1c6394ea334e4b33))))))
(br 76
(br 86 (k 7 14 0x9da4e75c54451962ba8a8f47929d8e95025ce240d44617194e499558ab9475a4e4d8da1965f8be31d36758580cb1c63b9472abc975380655e4bafccb498790f2e518e5f9868b25dc61cc1b54e268eac725c0b590af1b48b7194e1272d0f4811b4ca15d4b9a657832bf17e2532c6d3a83daa92ae110b49a3e4b58d5746d17d4e718a747c6394d30b8dca2270b47eaa14ec31c6c71d677aba38afe2a91) (k 8 16 0x5e4718f89b384729a5265757525446a0693a2e8fb5c4aa1646a4a42bac38cea2485f42b854ec706b8f92e4bd2725dc60c2753947d2354e08a248be47cea308d21a54e448e346d758e14f5d69abc5788b9131f083ab93e728692370611872e32122aa752162675c2d8e53853912750e6759c29a9b485395a6252a32bdaeb701f50a72b4d4e29d96499c6b30da26832468a334caf3e9c2272e34b50b13d5391271c2471d6422b3296ae2869f50a4d50b1846a0fb2914e3ea4e4ac3))
(br 74
(br 80 (k 8 19 0x13d53a8caf07123c9f7191a22ca33a48553845d333eeae45edae310e75c2d6e28cb755b1cb315dbea5a09236ca6ca4a66a8e8b79e84dcee4792e36906b724cc22443d9461de9138879166f23bec62de17091ae4895ea70fe1a4e29a91335c414dcaf5bc5c208d27d3a835e6b294753d14e3e9d4421ae2f8eb539091d6a75b9272916f3d0299ed2216f090fae91e917369173c9d45a15d4d52d3dca445cf445c835b916611d2518421d66935caf3c91d309d48a31c8f45c4d53d6b98e8baac489d46ba2e7b27cba32b5d1d7a55952d095dd43d0ba479561253cf4398fa754093b45cac8e2691f54913d474922ac242a8d25946aec2ad1b49d2947c63bed4e14f378d63e92e2bb1f29c53c9d0e46abcb68f653adc51aadc62ccb785926cb) (k 8 18 0x2a9c2174451640a4ba128b4e11d652164553851d9c9c45d9ca3a8c22ec853846194a0431e7a2045d8a8c2910aa29cb32ddc218ea72ed23190a215e518a8af1cca31e85112842e25294f41755e438bf75db4820af2e8c73ac5a31ceb4cc8b9514114ca7aadb499b02b6e14e51d75d0bb152da8a9ca8d2a8459f62bc8b3eca2116516148a6151a5522a610538a655185698a8ea2518e6596e6d14657a163a0dacb15ebf708d72bcc72ec5f9465d9ec3db8522891150af8aa5a75ac93e35c9b3ad02165aed64acc551a15e2d2049f22a8db682bd6e8a9d49f0b426e5a8aa048d8e929225152ba30df46f4748ea7c8aa3a8d2a9227902aa3a891e4911d58e598578ba439555924576e9))
(br 72
(br 86 (k 8 17 0x8f9c6b496471a7b493a44f4613a49338d0213d1ca9d1f0a709632ac9d30b38d0a1642928f8e672ac83956632857092d38cbb6506334ca263a244691f709544f4394e4b27491207339225c22923947d3d12742d1f4486d9e9442fd1285949485c69e974ab550bf998cb17e8bc7d4e29d4f24d13858a48e44d185c646442eaa5d44b943ad1d859de3bcd72ccbf408539c723594b32da8eacaa0b2d1a38cbab489329cc774857996e31866b996a73c8ab09fd0d8e6598d5f1c43a64e75c2c22f0f22eb8a2d86ef44c545246d28a7a524e94f4ba05a3acbaef1df1d08b908b27142c81141918ba27749474553ca362a3bd0b1c43c9d68ea36cabb) (k 7 15 0x29d0b1d2368fa614f40ab479966936825cc79a9172ac9f478e2bb09f5d9c6af2e857cf4bb469541ae87ccc61053184f6468e3171f4216c743cef35ca691b170ec25762aca35381de2e3ea1247aed3d29ce35788d2ad0f1c6af659d48f98629cc39980891cb84215791ac32adc61c2a71d6161c6c3234d759a145588d29cd357966e5))
(br 70
(br 80 (k 8 15 0xb22aaecd71093a4aac732c568e329cad579665b9a615b1f2ccb76b95152489a3f1d1ae8495f4d43576e50c732cda151748d2a4a736d474579665dc2443f0655d649cc5dcb6512730f0a38d1f8b92642c74e85651d33db68e9165392242a8e91d4da458e889524e93ecd42bce54485da27124f5d22cc9330c4091f72aee12177093e91f2258913d5d98e8f996569541a6bb47996849b5c3250a763966858a761859425c685) (k 8 21 0x1151d46248712893a41e482104623880b5515dce429cbb38da116a2a793a48115e89728410942a1a87490241228ca42db45462a1776d6a49da4e52461cf551b6c55123a915428b48c3bca25199295423e719e4e94950a17144c94e92a863a144f5412ecaa18902891e62b1d0d74650a055bca3a5853b524a4de71aaec548a840c750b65176539c6b2a2ae53c9d210a594647938d642c90a0d33090a591c64a0715d8ad94ebb2a9a661c9512e1))
(br 80
(br 58 (br 101 (k 5 12 0xe10c74d616425c68f9ca53adc53a06ab2b456956a30f68da56425431f5120fb4f21f097194eaf) (br 99 (k 7 15 0xe14d50b60c72d5c1a472c24aa1e8c2712869aba4858bea31094ecaca871343d178f8998d230c4d0911284c5c4bc9789a2eeb5d90921c7311f8492f8b9f7570309a62e7de0c939c272a3a3971871a3e69c24fb85adc2146f449264d489a3eb728d76ab085184fb8eaaa92ab4479a69ea564246f4f51226e87bed0971abc75a4e23dae70883204ab35d0a5195ea7) (k 8 19 0x27a28d131f1d6a70e675c2c5656e77a2e14f1d3e82dc9725b1722b320f455a48b2729a457471a2e813956e73848451bca721e4994c5d28c8f03fa1e8325c895b84cd3789a1e8badca7298ba43d1e56954253358b8b727e66224b1ca64a6d0832256e2dd3e3d7082a9251f6aeef43c0c30977a5c5d55589ab6a18614250b77a1eb70a38f96ea71de539234cd6f177588f0c21851e129ca1e9ec7f1f45ba24ab1123e8ba3da7d5ebb0a7212acc7d46578690e27d1d247c25170791b5462e8ef7495a154ad38a045191e204e246d179aaac298e623b25424a714f174188ba0cfe1145395c396131d4086947512b70229cb094947d1dc631e823c3a2ca9272c251d1f4c23bc7f384f229d17369ed76d7))) (br 114 (k 4 6 0x1126d2145d9f455976448893e8aa69) (br 66 (k 7 14 0x1dc8916e55b1cad35c2b69794f8524a97ab74925e211b6521dea785843d2f56f0aa4ae286abc8b25dc6c318e5b96630d3d4749f35cab2ccb7538d72ccfe11d5694ec7424b371a040dee347cd734c7b57956859665d) (br 154 (k 8 16 0xfe084ab2905569224116e335d3b49c9b386522da70a4f294e4cbb28a7a764da4e70ca44d126e932caa4a5a91ae4de667a691173bcc734e520aabb32cc76ba7693892ca4c2926d0aa3397089456d338bb2a6ba7a2ece958cd331cb3948bb2dce39da4e8e81ec9f5d98e59ca447edb397091435c4b67643c75a50944ecb31a63a6d1041a6a8ca4da34ccb30c7a9690ee122870a3a4faecaf1514f57671a16c332caa1c28e9654f5865593ebb42c6a5d04fca494a92a891270a3a7b23ae95d84529d4628d560f6bb35d5e22551384a3699662bd967d) (br 178 (k 6 10 0x252e1424a705dca509225c2450b7225695d996691764497431abc912bb708ba2508194a9249a3aad) (k 8 21 0x2ecab1175d9a62eceb53adc5da3ae91c445b2c5d89e9a56e38996450a4c2444c5d7622e8f1c586658bb38d5e5d11230d4f45cbaad0815d95e659f42261225ab0a7abb32cd227a34954458e9511515d8b3794f5092129ec7c24eba9eca5c2045a5a36b85170c26334cf6298a8a04695845338946bb2bc2ec8929c7b22caf28e52c332cfa08fbbdd638509a1a2e3ea5a3bce934c9f102869c4aa2ad0912aec11247a7a551c2255d99631ccb55966932e8575124a4da49b848106d44ad31d56c9470a920dae1696fa1ca9a1c2bb29cb332caf2128e8bb47dc26d228bb32caf3a44799631cd35b88b559251d6aca4a388b4d75d8ab8e831a2e690715dca48a27ea9ca5514f5c26d2a82bc8b1cd1236b855b8524a0c2128712aaec59a4c5db8cbb75))))))
(br 112 (k 8 16 0x1765b8e6bab895da495d148094b730c646211996a7abc92d94a92612c85d947190e45940912112bb34ccb369d44cd3d2cab8a9a595d94e0f438d745d986698c3aeaa26d9485d94f1925239164654085924c51a069214e71a3d672531f11345d766197e6592c5b90234c3d28ccb3d8cb2ba3a22ca31b587831763697e4a686b3a3f4f44c944a5120b2bb42c22c97228b247dd6574595261e27a8f9965fabcd325e42892a86240d54519c60c244a5d7e087b0d2194a242ca32449c51f579ae1d6bf2bda61a71f38d6e85) (br 64 (k 8 15 0x6b15232e50da7290a18e853943d7483254569694b21d5150dae51ca3d448e9394f20eb539c649a1424d5b61a06899d64525265396da410d3499c65752d3a9654b50a18e699ae85aa8b2afaaec642ee32208e44d7284be528b9564b50e4da4e75d94759ae4d9d62a1e42cd263d16d64429461d6a7638439b4615d8638c728cd3aca152d064b22caaaa4a8fa2a719777910438d0a8a964a6ba4f232d594b43a926852b2a6a5a65177258c86190e116bb28cc732cea6d494494ea45185131d) (br 60 (k 8 18 0x14e5dca4c0a26aa309544d0555b559185ca26d342aab22532a352b215461a6a14129464aa26d7561c0a9b254544554e51a4a728b42f2c4a24bbaa843aee2a92c7492b3ac88949b521c4b32748c493f25454bc9d355149a7b6ec1aaa5565a4a49f42e9a13f494b62a2eccb454da44d19aee54aa1214a6e2a4d552d5749685b651965dc56b2115554b2bf34c0c6e292b1cbb266859ae69a2b851554958e699766d10b429615562b218e9d439521aaa9a4557d53555136e522a6dca91522ab2919928ea6d22b991125922b218e844c7414d123097655196da5d) (br 48 (k 5 12 0x1391ca16815463d69d294db62a928554946d11565394ba126559718a9965da4a518ea2475) (br 116 (k 6 13 0x5755518a42a69551d0aa10e55474da2cb2a5d11431e3a855941154d2a8552eb94c0a9e9da4e43a261b442c863a75) (br 58 (k 7 12 0x4510a6bc84117c2a43592aa3a590e4312ab3946434d0a36885948929b521c48c4d55154cc9da4f250a745cfbaa89ebad278a8872bd271d69da4e43d264b952a84bd0bca9545a5a5714941157e63a151508b5d98e659b4458c442d8e5d8fb5859d5a5898ac863a89) (k 8 21 0x5d055148722ca72b6b9422d8e24ca75788b5d885987212e9715a702604b6d74217555b5574ccab953034d1952a975ca484596263a891caac82ba55cab02e5448caa5289525594e419228b38559418157a4e619d6891955e52944a925111253977190e4592a8898ec940c43d14950551149d6a7b6d6155d2a9cb950eb2ae2430c53484aa128b272975654480b4e544e54592da5d9482d164395122c97702062268b22eb0b795a63aacc545590e5551d485512a855476d230cd7bc85e58f1d1296922aca3ad792e31d92855728b6b5c9b34cb394a728c8412c872ca539464a26d0aa8eab28c9941c9ca268ae8ea322a8394ab95075e54aa32a559e91424f8549579c0d34638c335eaa72a2b6d15e9c90b4e58e8cc751285)))))))))))))
private theorem closedC6 : ClosedState 0 238 (0x10001006000000000000000000000000000, 0x1d64094c0450040000000000000000000) :=
  (br 96 closedC6_1 closedC6_2)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,false),(90,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,true),(98,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,true),(98,false),(90,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,false),(90,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,false),(90,false),(102,false)]) closedC6 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H1.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2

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
private theorem closedC1 : ClosedState 0 238 (0x1104000000000000000000000000000, 0x121c600b480000000000000000000000000) :=
(br 97
(br 142
(br 134 (k 7 17 0x16e5f95eb10eb284a32f47f0e58ba5e9399bbc1cb2377a568bb1d1332c50926d3031e2e95a4689ccd2665b5c50845d2f99bbd268d95e8998e6ba249f2468d875a47652f51b99996699aea70a3acb1334c59542c0a762c5135eccd3777a56919132e4c148d2b6ba36439d6bb) (br 137 (k 5 12 0x2dcc752c4ba6e5ba2e638c72ee9669ca4ab9a6a5a2f4722e59a5aa5ac4729624b53177c551b) (br 125 (k 8 16 0x17cef1fcab25e5b95a4d8852bc57a95120e544a9559305654b4fe15f4b14aa1a6e96ce450c8527290eb9697a579265287f17c8f3be8eb11660c150a5b374acad93e4d4d6a3ced8e0b963a4256cdd4e578b95e52927650963351425cc8457cae4e0a76392e8f0c747869adb6f2f89758d3c253474dd4b4d65a264ad428b723d267f0d3244975093b609729f04fa25426087758abe2e24d2d2dcaf2ea69855ae275235462255e5da845c48d50a443a96e2d3355c542990bb499424d65a2891aa2ae4ab9424dd5eb177c54978ef51e4e9197139477936bd4ad2331d764ac5097293ae2ef3962b0912f729662f4930854b4fe47a9d2f25a5e87f3aecb298b9762cd5f1b) (k 7 16 0x2fc9d93751e5615b3d49450a5a5eaaf2b9984ae5aad2bc4af0aa18a93331c7b26cab2ed4eef0a12ae97cccbb29dded332c958eeb2a5a4c8bb29d42d71364b4af2862a9dc9c63c8d1b091394a79995e4cd554add6638ef595a64ace56b9654dd2d26eef3ae2b17))))
(br 148
(br 131 (k 8 17 0x14e49976c71ae047a858ebba78c7b78b59ccd423c5dd3c6f24d8e8b0a7aec9363af57f13daf9aebfcac5da4e4985aaec4296a9311aa7639ae9f2b2a2a76569396990656c674ee8e9593e272a34ecc134cad939454d52b24d8eef14f57ab220d394ac4ae6a8aa346326a710ea318da5e8932c902a3a56c508b204ea24ca74fadd1975856d3d3f14e55a1cb72568dafc14e629624fa79472de7e2c55e7729e2157e8b69829cb160bad1512b75a9e8b16248d435390e5fb4c9ca5a3ae42af779354b4852aa9aa9c56a57152aa5793e9ca569363869acac0a246b4b4932c5af17) (k 8 20 0x12d63a24b124cbb149256a1cfd2751d25638c724ea2a8ceb24ddf15115aca469894a2ca52a24b9a9cb116544963815081dd273bc5b8eb97a7c93e754a8912e0fe0ff5d38a7cef484b352b143b95aa70e54ad4ab114a4fa57815785a94a62a7cb1aba9fd1c3b936834ae920fac12148aa84990ea635ca57ac4ad968972bd2315a4da9c57b157a16aaf34c4ad47a5a5a909734b672eb5b53105bd2d5f1349c5d3d13158d213ac47a5e9fa6229539a7a56978b895a94ad2f493579771b))
(br 139
(br 138
(k 8 16 0x5546b65afb2350d17246c1d310a7bad3ba3afe5fd3e4ee561d48127c6b24dae1a49312b638f28d9a64b95e49d4e49a844697d4ed22c519723cce1fe7e8d95eb57d891265692841d4932bdde839aeb53053f86cd457831d1cacd552b75a7e69864d2548d24934ecc12d5ae304d4a4a509269715a5aadcef16e245caaf7d89dada48dc42de6e1153799a574925e95d84ab822d266697d64316b32d28ebfa566bcd60eb1)
(br 98 (br 132 (k 5 9 0x165a48628c877d766257549a0a952d0f2968b91e5cabd) (br 125 (k 6 11 0x1495c4b8a936556c4283aa5c912bd6255ca39b4eb1e4af5ecb413ea4a96ca95afaa0a5b392765dd3bb287951e5a29eb0a82a4cb6b73509f245559a902528e5a097b21) (br 137 (k 5 12 0x5784e6cb254844b95f315654a4b5212bd7a49563032dcef) (k 8 21 0x12d484489714e64a52d634e53b8ca624dd07bd93159d2553d07ab9315a8b1564b1dec7f13f4fd5cb54842969155cb59a93590dc45654d98a5a9097b5514e29d1a4d50255caf5e962e5ad8bdcd565165bd95b48d4f5ee6a5ecc4bd97bb2891595632509f1fe4b9f20e58ad4aa97b21cb82929152cc571485190d33915b39663594b44c5ca9ca3290af49cac71a0d2b8ce51909f95f5bb195758cada7719486e2486aa29c8d205ca9ccd4395719aaaa9ca5b5913e4b91657a42bd13992a5a72ac7064e549052aaebed8ecaa6a4f25486f215b57dc455d7b2d66a58d4a5e8b557cc52d312b897b21b785ed8d48d223faae5ac654903d9574f9ab029da4e5ec8415e6b14e5bad8b355d569dcc68e555474e49aa6e58b96670313f23d6353aaa294b1578b2a9d4f9c9372be8e40caf15ebd27248cb4999659cc660e95906eb25aef)))) (br 88 (k 7 17 0x26b3312b1825ad1caf759271163f9a66093b729494e5233307f3066765779330a3cd52272ab26d1ccc0b049dad5af0d099bbc972bcd386c4c5268f030834b98248bec4edae57a0e18272ccdde89a067dd6c1af0341d335a84ee8f034366abcaea2770320f3344c99c36ca20f474aeb7191de4b8ef12da0a9b2744d3b7da3325) (br 68 (k 6 11 0x28296a329923445a945aa073503da9655d1e3292935504a0cb60e2bd2d869394b5418494d4b5f6a7) (br 153 (k 8 19 0x42d54b51de8d9164b98e699d63bc8f83a2657d194d6062329ca6b0735c529026691a5e9ae72c248cc0d4e22ca746c9731cd30ca8c95aeb292a0af69aa3296c1d1340c9a34ceb14f0744c53c0cae35cd331ceb16b0744c63c0c779ae83a06a718e5a8e4d7650bdaa9ca16d5297b49505394652db288ca1a90a9486a0696d04bd1cde4214b54c91a3bd7a34cd741d039a98442521a6a26594cd2d60e13252c245297b21aa8bd40e5a0811c54a295724696b41534bd868d749ceb2ee6ba770740e6a750779dc654652b75a4e29a2b4a6916a52048d2f526ef8498e049a95df0969884a4d2d6b8b9b0eef25cb731e2626d5f49cb2ab296c648ccd6067f) (k 6 12 0x98bacd71a61d73146e4e342b2cc52d5266a1fc9f4fca78be579ec4fd23ad9ac9faaf4b135a797fb3a7eab8cc0c2de5a8c94f9ac1c4d48d49cb7758eb50dde6bc34a68bd96a6a294a13064afb))))))
(br 138 (k 6 12 0x9fa4efb32ceb34c3ed650c45b22693285de3acad34d4e3bd1b6bac5090ab13ea113e6ba4d2d77895b1c63a7eef2c6afa76639cb277da3735) (br 98 (k 6 14 0xcd28e9a5ec0d0901b48148a8e2f5768f17a4854a9f8189a94a58c0c8b21d2b69c1c81bad132dc24e53cd48125698a42a52eeb394eb114ebd8189aa265ecb60eef) (br 93 (k 7 16 0xfb2421624e53d9aa3d511624085aa3d7a11ebd2f94b190754f66aa090252a8ea8a7c29536a78196e0eb352c4a569c1c29d2b26c4f5362d63307287133eceb5e9371512e4b2af65b074642667583a5f0d4fceb3ee6ac71356385a95150cd4989caa50da13d3f23e4ab1818a292152a6b0313552b94c78c8a3ab7038d849ac4812942449323d624094a9fc0c81c6e1a89a12d7) (br 88 (k 8 23 0x14d2f4c094a9f8371a6a3aa33f28e3aa94fe21cde1fc73544c128c4db948147b5d2f2c69fa72a2963516a2546ca4ed45998a890e608fe6996b030fe774ec932069989a4ccb6b28d29d9264eeb6e50fe45a0c5c692a2932d0a6a91055e5c8f295463694b2953f3f9824952347868aca8aa3945306a299c0c4898240c6749d6b3b2f632ef146a3a7eb7133778cb91a3fa7e52d1d2b86a5a9796eeb051ee2d3a76d74be071b0b59ea8a9a97a12f1b666d74ac48a668dd1e1a515654d52b2f65b0724e5b9a683c4c5ba0efb) (k 8 18 0x2f5416541d532228aa5657b2d24286a0f4d10da6a8229e81c351946d093ed075ed944c919424fb41d7b45075d94894889f69a947da328dc942447751d377796e244585de9ba9f4753996699ae0eba3bbd374bc9bb5c9fa8e9c95a9ba4e4fdaea7818b74d49aaf5593ae3240e128d8489af0d4e4b8c65214b53523296a6a7514a9aa260f3326e6ba5e28ebd505650bdbac84979ae35e4335514a0cb49aa829cc954e0bdbaa8aa72d429e8244cb53583985204e520f35534304551d53553af4eb8c84d4bd819d6a78d898acaa2a4a9ac0d1b7dcf513))))))))
(br 168
(k 0 0 0x0)
(br 72
(k 0 0 0x0)
(br 139
(br 91
(br 125 (br 99 (k 7 13 0x11d4b44484ca255e495722ad9b1f24a18cd32cc9b8e896a6e62284bd17a4fa6e2650c55c4c8e8a215a8946a0d5e264ab2cc9b668aaa4b1d5048d25abd5cbdc3f88fa7657b4c8350cb38ea9224e5c95244b4c57d0cb348e6a3aca19a6af94c541d72996a3e268891e441a355e1023c9732d4d44dca57ac5) (br 105 (k 8 22 0x96926b79fc509275f25b4f14e52a269f15596ac69084a8ca92a7c7547539485d6292eb93a624b62614f8eac63b906b1274ad11d55535494fe49a7c29eb1a9693ac5214a95ae55783f92ea113e9383fa7d127293aaf52ca412f4dd655654752cfe2db1aabc7672aea924766a296b1c742954b5967292c4c6d949592766226acd15f1d4c513635571b454ae65a4d457ca6431f0c594c658ea261131f15a44a4aa15288929c96ab4b36688f9268b2cd72f727624cfe2529d952225629aa7c67474ad75a3e2867f3ad2157890c748eac4a7cd57315) (k 8 16 0x4a55e5292e87b148fb34bd08992ab28a8af2d515589029a9215284862693a1e971e44a51655a865652689abc9aa42a90ea94ad57a24e94c949495e3acc4418932cd371d17a2d55f130758ea2ab96093b47d4749c53526aea4e8fcc4136a7d5e6341524295653955f49e3b394d4329122bd372525e1de932acb3ab9594d541bdcb59af71661554754da58afb1aba9ca4e1965b296092947562057cb55d52d2149ca57a4b52949d2125a9092d5b4a594ce4166319a4bd2bc934be529ca430f62a2aeb))) (br 117 (br 134 (k 6 12 0x66a4cb32ca34cb50fe7791e5aa4cea26a77a4d133302cb49465aea51ae8d2da69d06669d2bc2553a5a98257972508499fd5f4fda6b10accb4af6bae21725ab5e6a4c98f15) (k 8 22 0x9accc99cb49d464184b996ac45cd475fe66c9af6b7a9ec0ae229299d56c690a7e1bc8f4bd3f484508952653a58cb5ae4cd5f4dd4f54e7224d3f2915a26729235356b98f1525a5e8bf9729c9272d3ab1498a72909394854a4c5395e814a97d24a1a6a329d2bcb513192aca4a89d22495aa84aa4c898eb04246a9d24932bc5353a4496a57e24d224caf46a5ec513755d314e526194a99dc4da4e92cd26e778a52d54e3f89762af6522929ba32aa983294756224c94d253b15594a3ac12e4b10692365258b1449a465998abda39494ec2748b2be52d72e51d2662b0f0a0cb46ba4e524dd334e8c158a8e2f53325a7551d8b131333a91d4a96a528a5448c1234a54e90f5552d6286bc7549235313162b09)) (br 105 (k 8 18 0xab11655a3ea4a5a93ccc0ee9d2c493998db3b26ab4a669dc5422cab22666156a5d043ad663e8ac24a0a6296852a3a2734144c7c99ac61aa3c4d2915923e3dac458c5450d1655ca494a2a52d63816b9154a4e624294b5ec647cb151d29a79234386bab30d4a52116ca1529152c529579294b4af11aa9956a5c7d9a13246ccca514b1f4561225a90ca53389c1c48d3313348f16a7a271f10e84d24c590e934588b24c6b286bf2af13b59091732d2724cd8f6ee3ab1c7c52972a111f66a128eac693a58a5d3c50c4c56acd5650d4f1728489d2a54abf05f20cd250b1e4f91d8fc4e76f7) (k 8 18 0x1def7434426661334da96a1a4ca14b496b14bd7b8c125ccd24c77284bd8789b5f858cccc59dacc4251d59a9ec718d24e8eccc91a4c4d91666899a74a950852e67493b82d8d6459373349c3c1535290d4651aa0a746145666a38455394751999c3d633b4256657b5d072668fa8e869192b4af2662acfe3696a9315a4694ab30da5a95e9b1565289b2cc931fc6d4b9525aaf448e7627c65494b54d8b5558a12f46559b045797a4d966c57ba0e9b83fa4c2bd6349c7cb14a5ae1272913ec50a6418832355e13ebd0c55ecb43aa4a5aa8431506af4d835a7691a3c9f2bca98ca8e9131f4989359bdd8f13))))
(br 95 (k 5 11 0x2cd0d4ac5785792eb324e36f747c29f1b7b966ab41c49e328fc0c2bd27425333dc8747e06c7) (br 119 (k 7 16 0x24c7b41c8350d0908fd5c95aca8e5287f4996b132531b12d4d5ee9496262bec20d5e24cfb0fe56aae3e15f2958896a127d894a629387abca962bac2c627c7b1849389bdc7bac55e3aa6c4c5f6a39094a4972d449906af75a9d331137b84b24e6643c8327d8a236b49f687bdc27e1ec5578eb48cfb4cc84bdc8ca6ab16096ab3) (br 89 (k 5 11 0x1274d47d92b84a1ec52c4538a708d1e55e4292ec549e1e89ca484a7f33) (k 8 17 0x1722b2a0cb539465214cd8a24e5313096a9a90a6a9f262a6a6a90d544dce455d1d8a29d0951cad9994b2ad358fc0c62a670f09a9d467554832b60e2a53509b33a2641a5619c834ae1251e1ec526a4191a5493662ac4468eea9a2729579652c4ab4a53e2073526a3f90a8d26c8390684b148790315a87a4c83a38ad4763e54c8394abd4e26a93ccc48d031c6be5494f4ad079ac7c9aca4a7936243394ae0e4b4792a612c563bac2be523b92e4f94e3a846a4f2958a8e14f95a1eaf62848d3683ca54708350439483acac3652571f51e5a47d6551d439a9131372794b158efb11924ec6b9aa69982bdcc9f13f4b11ebfa3e9361c4791cb5a865791e4f9268b1bc159192a4a6ab89827d3655c4e4626cab8193b2a691cb52909f5b4c52a65aa0a53130a996ae489aa6afc75f6f7)))))
(br 125 (br 141 (k 5 11 0x4be6a4d838a6f2f2addebb43d2709377a1e9ba4e97abc91a6e97a8e93a66eb0734bdee87a46cb) (k 8 20 0x28aabadc8d7b8b72ee3e9793751d4b2c5d753176a393b58dee2ecab2cca2946af17628d5f6f3ae521ee759524badd830e55dcbd3b99962ef14b56435a823acb5377ba8e276f758d3751d4b94a66234a98fb1c0bb27caf9693349952b732dee2dca950d8f2105290e7598e7b94eb72669b2a494ad35f50ea650d3313d5ee52a1a6e2e54399adc94a7a93a7c99a4e94d1c252af2cd263a9633b7793b13d26dee53adc4d8c253b1ccb728c713ebb9884f5d7291d4c727abb13d4bd6e46952f790c3d2b13d25e958a1adc931ce66ef1524d9dec72bc99a5e9ec3d769384bea672aec559414f576ef2ca9689aa0a7aa9235278f88f9dca9ab4a2aca429cb3d27a91a6d4e14f2b6a6b0a7ab72349b49c87854ade6693a7655854e8ab4aeca92165eef18e4695259a4f2b7bc2535)) (br 117 (k 8 17 0x24617ea1d1e4eada9cb12d64d4752c6829994f1f0a78f93695aec27ab70a99df452167b232a6a1a3628c8525ca94fcafbc96515a9526f452977ee6d1c9ba639528e949478fa476b5391f4a44dac5330f0934fcab999625ad338fa1f1316514a4d2569fcf4a191a61146659d63e0a2d1e1f374cd2312f2ac9f77a86147455954154c7c3acac2068a5d4eb3d5da360b79ea1b0f237374b53348c55a7e91c7d4f09) (br 101 (k 6 12 0xa94d449a4e97a6cb721c54d3baf95257ca7abe9fced361cc7f22cbb2a56f1328251e271b10f194f412e9b5b8994f65ea392f3ec3c2a56e4fd4f4f6764bd59adace2a47d4eea62a53d4fe9649e5709) (k 8 18 0xa0cad2f46ca723697a86a3824c7b97a8e9daeca399bbd270ef5dc7d230f75da46b7093296821fd320de9986f27eafa5caf30536498932a51626d32f75b84c8b799916f72c5375991f13658891a6c478b74dd3cde53c1d4a5a0bbca9464fa0dab7464a945bdc5bccd7713058cb4de53da2c7c1adbd1449316f3b97ccca3a669ecac5156977abe519365493d464a995a96f75d895bdd66464a92de46146bb4ce370922648d3b59859a8c1273359a76f7133265ef135b85bd3d0929d2346c1373344d6e1394f6768dc252629d3eef5dc3c59a3e3dd47426369489d90ea3c6c9f4be1ebf2569182ad472de9e0bb24c8f26d025cbbcb75b4a9a08934ca66f78991f0931f65f3326cf713d5d945255ee8fcad272572384824c9b77aec4cd4f7ba3e5dc4e1ec7))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x1000000001004000480000000000000000000000, 0x2109c6109421000000000000000000000000) :=
(br 135 (k 8 17 0x27a47676ef1df231338e91d8fa52919f26287c9a32147d192b32948c565164993299c75ee23af72d57e3148fa3294a464ce3af763c4c44c7b56d2352deeb327626e463ba3e9b94e5f9665cb3c21d2a4c8b320d464d55e0b53452a4c55a4b943130874cd2a5294251c7c5194d25d191462683050c248b89a668f0e67095eef5d90d2844726641c7c546668fcdc4b936bf2cd9e23cbf2a699cdc51a671f2cdda0e63194699a46ef47c99a469b23a4bacdeedb136599de9e8779370953c94a47175d89ba629ec749eca52345d4e213134dd3b4c52f4d51748d3d628a9ca5215ccb324e26e7990c345ccf49ad0ddaeb) (br 124 (k 8 16 0x13691a6e5f98f1722e5facd0d2b6948f64da6613657b3b455d56519457a54b55d8852858a585911c4a10c52fc8b51966246c74da7c5798ead966a588d284bf559645598ead0e24d8794252a5295a70942255a2bb7bc4ccf17e91a2e29494aca99c5c59a1a4794256cab2c93e48576f789a6ed31433bd378e8aca5e5fa96623dd365acc72d47ba6c2868726d4a5a942bb708ab9391f10a4a9422854ad112a6895b4112f5ad47ac97751ca333041936a52b4955d90a2549f2ada7170d24fd42b51a627cad085639a65a92e96ad8af4da66262ab5122ec53b61ae3) (br 134 (k 8 18 0x175109ba959296aaa09731706950973353aa50847c595aa8509ba972614b99ac74a991397a821065da94798b85cb1279194719d699295758e9695644deb2b4c5c67a5f4121267889c265e0a4d18bdd45d4e250ad454d2fba9758bf146262e624b997a83553ae342e471194992948494e5a8b23bcb33ad32688e63a34d1338e5e4768249d1f38d9e1b6759c699684389723293242aaa4ae244292b7d5062e1d68b8a2295175d41d194727914ab9128791c4b911d22ca7424d1c497228dd41a31d426eab522e97a83553ade4214258e83dc93b8ceb4c9a31dba8719771d49d1f5aa82aab0a47e6a47cf767d442ecbf31cb322659a66eb33ce38bb14266a5a7697c5db65d852a12f7698a54c44cabc9b71850cb95f9c64dc9c8ba83374cd31485d6ed) (br 137 (br 123 (k 8 23 0x9b2429fa2c3bd3f52cd64da6477a4333165a2ada514d20d6459376527d32dcb5a119b284b2e5274fd1742165134c5a2c66a61725e54fa2adb1949f12ac8515092e6ca5289a3a98b194ce9aaa85dd5c6d31c63d665a18e5d89b5cc69584c3652ca4d976390ca529341089a5087222c9b4cde45c90a5292b8d185466cab0aea758e8755e4c590c5c968c59088f9d5510755c984591a4bca64624c2c6d163b4114153642aaa5a45c63a4375255c530eb5a67650ef49a2e5fd163b3b09977951a9a422bcab22c9b15f8b1a2368b1a86a9d146d48756bb0c250ecaaa9455954d46aa74b8bca4558ab5793f6988ca346154d76116a5a764da645c8b234932a2d063b231365192e1e4692e53e31c9728d4225b4145d3327b09464b248490a5d5a2b48f285760b234d04baa55330c78b91799d963ae1) (k 6 12 0x62cbd33267170c58bca438666a8a3e9e945948e12e4a162bbc62c8c22cab5762e129a2a67175db4c5a92f51cab4a4871bd233a8964189528a4aa8414d194a906a52d576db)) (k 8 17 0xb95052928690923485c2296e1a7a7648c932ad5e5c8d321cb359ce52ec9358d3b157338e92396c7d491651289a6283d93e3492ca2d4d6970825ce5b293e62d1572594b2b84b9634edb68d338d2d3964ea7847da631dc65db924ad944d2ca269c78d1c6699d63a48d5f1917657bbc598d32ca46a83234ccb38fac21674b58e9ea482fd19394ff1f4cc99aed2905cd9632eda193b50d3353416a69114b9b2a5eed98851acd4f0b32ee4651868c8d6b6d91748d4122eb3c7666176ad3454f9dc7c297175249b99a7655afc575a65d94614cd16d92361445ce1b2aeec4aa7454b633432673d7ba6e23ea4a334531cb52528b93b8fb6c4a52e5a91d4bd290e71726c56b8457505773309331666519cab37791d062d2d595d52f9b8efa792f5d663171334a66ea1c8dd709)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x80000001004000480000000000000000000000, 0x10002109c6109421000000000000000000000000) :=
(br 135
(k 8 16 0xa34dc2c9313643a3a578ee848a18e651cee6ebb262308a32bd9e8588f55467a16548ff314357e33d0b2eca399f6319ea39775328e6e1fc4c88a9fcaf25d1eaa94256d155561aed073384835095a578835292a4b919435094cd1ebb89b6c41a66318b9ae4af49936294e144c54c9f4da261538943c24293093e53654d0943d445288323d173b521439e424e2ea993e20ceeaf5d975544af4f535484cf2e70b6dbec518c5a9a9291a7a3b499a19294c571474db4fc6291e26155316a651ac7372124c92676c4cee28690bb50b3157e2b4a4a429ea6aed2a690c748eb26c1c5df6eb21613d84a770b48e8626e1a5393b475214d45361294a6b492930d13657cf49d95f5b27684d0df6f7)
(br 125
(br 133 (k 7 13 0x1454c5472b4948bb91a4e176939ca4f1dcef43c240dd5734d273bd0f131de25cea1dea30f2a3b4c2674f14eaa97418d338d3e4a48f1dc613dc93a6ae329dca34c84a827c93297568b097c8b8ee870ef1dc9fa2d3c5693e3b90f09266cfaaf135da943dd31424abc4d769390a2052e1d4bb51a6c1476d9ca8327d4649d2e1d547242e526290ab5a6b9) (br 137 (k 7 15 0x34d473ac579d69f132949f2ad2cace9294c4f9a88b9d15a6544d3ae9455053d436ae565891a4759a62b475554eb369472914aa9968869f3832ae6616af984aec545294b50934d335dc7c4b47926caf4257647529425d63ae669312d425762ee6657a4e26d3d5c50951dd6c5) (br 134 (k 8 17 0x2b69994e7bc9c3acb470c84698af26dc6539ee62a7d7112e409521029727c8f708ed3dd0e988909e531164e1344a9579364b612bb1333dca9212bb9685296ae325cf727e4f471454253367926539c65d84ddbcd34cd4749c4dbdc34e8a90a665ab8ca7152bb1ee7194e425776528a2a96bb51c9312b6539454256967a6690a6239c686509435099a2914a50651168a1e865bad942284a1a94a98e349a29a429e44baca6919e53ae4b4885a6c24eb1d) (br 132 (k 7 15 0xba2d69a9ba7abb2b5470ee5155a9ec7c5353d2b51f5d9a6f91652d499c7d76cf36c16ca32d4a6ccd766d89f7b9d72316714fa8dd4a78a559f0b4d252a8ab499aa3610e594cdcb4cf5760d324a6656aee3e20c9752d331525296abb153a7a6e9e9f2d3678285dea9d3ca9ab49b2a7612a73d7b8b4aec993dd4f1d1ee7c98b27) (k 8 17 0x9750ce3172d30eb499c669a7c24ed352eaa8312e93a96294b9699d63b51f3dd5ead14d948d350e429a8a2c852d143a2ca4515573c952caa5b8d26b8b578af4d8ab0a94b71aafac8419c669aff450ada2c84419575bd5b719a72d4d5c214ad355c87153a2a86af26e6254d5b12155d2da994d4b1369375aec28abb3dd4a2ec993dcc557842952e33dd72e51d67ba621774517721126f755d4b3aea6d192152d27b9852ea6bb2ae9749d0610ebb29e8fbdc5794acf6985d94f4b56d27a1896a42d33ac75ad45ae8a90ab6a1aedc71d)))))
(br 123 (k 8 16 0x9993e6297685c645dc34859093852726e322ed4786d0c435b6435a61cc70b4d7623a56b6cbb4dd3c519565da4614aa2aed553968686a9c8ea1a50c938b8479cc6317284d0ca36d9099986dc2476c35171638494c5d909b1921399ada62131d384f991c7cb19461ccad2e6a647d1d45c84d8c939d94f434a52e484a1a49cee8621b1d51cad998b904bd0c9b4f54946576a393f0925286cee1642e46ef0a72d63a70a4e628b51454d5338e9729dc7d6156d491ca3852794a6b431c28ea4f198b85db84c51c22653b8ea473d11d578a1255c31f1729185094e5794643936bb70d0d198a8af4ed27119264afb29454871a1323c94e39bcc761ae3) (br 124 (k 8 17 0xbf4dd091474fe163d83fc2d3e8e850d146525430a9577132272748c26694aed1d89c5c8ea6270a1a1565dd1456976e118d52c7455ae45da1c20cad638a52545b2669fa0d769b8b8ab26e4e2631d5f4c54f50d91847712af99da8d8c5dab655b4c5db56125672acadb5ab686a335721a8ea8ead95a294e15d9564dccc2a5175d8d62ed373f28ea2a1b278989fc4c4f9a69fcc52724e4398f4717243964672b4e585b8c23f632ece585b3c8ba3e86a324c54f23e4ce2f092e616558a307326e8a3296a4a89b2554abb0a15daaaa393ec589889a3a86a8c10c6751ad53f15ac71365453f4c52989a1a8caedc628d4b4fc62b1e46ef) (br 134 (k 8 15 0x13b21ccf38499c74176a77099e4f94b4853f4cd192663b23053d65192663b271068eae618e5ad544fd2d52a9e43936bb24e5ac75c626c932ed9e1431f4dcbf23a4f97655b8da71707b4f9768e9271a693a663b53347546579e4691da5aaa4997184cb8d8e0ea99d1c8aa6684aec71a671d6dc4c3c896a94b993a7650626a29132c86da949b339135153149c9b2e53eb88a531d132e68e44c9b5dc2c29dc25c93f898a319e8e29ce38e8974f854c4d1d14254c2429d424793e2852ee112d8c94284a6d76ef) (br 133 (br 117 (k 7 15 0x17f1549d2108523572172ed45cf2285319496a849d4a39645a92a89850c24372d4997787516c6b5f89523499215369f1524c9722644ba76795244caa6629e89f26c770ab899364fb1cef4fd49131899df1748e125049ba7a42c24992269ba9271b4e5a90ab414262c24a94a62648c974a68615a530ed430a1848e23c9531377828612811c536bb) (br 132 (k 8 17 0x8c84393683b1a8e4f8b91cc9bab98f52e66a34fc1ac7524ec6559364f95a97106998b5898792d481284e6534732a933097a7d156928cbe25c9f2554a16a8aa848f4daec8ca6220da31ac4a8d63b04c56afe72977170e69f8f97311e5345c6b9b8b189e4f97625aa556d745155a4f9771789b4c51a8e568ad2c71727da6bf0ad27d1e11ead27e262ac5094a4daed47136ad77b1c44d4f49c698c25194f632c771418a39a4732c8a334c968d25cd1cea16a5294f344bb8909752dd45295250d854d11a479cd7627b43157a7a329ec7dcadb14e77a3e18a50a8c20c5f28e3e359429bb4dca4d80f269235524090e3a96a8f3448fa8423d0250a6d76cf) (br 92 (k 7 16 0x1321e54a54b4c2c6b89e52d34db63ba8c45da69705153f98c5d1546521698e326d8e31c4cb4db677ab4569655154951e5a21455aa98a4c66a5922e999da23493285a61e4d3519d4908d338cefa7a7693b9428dc69f) (k 8 16 0x94c7c779c7434dd354846389f2eda653442c6696909439fcc429d1798a6a90a4696868b4c96b8e3e4c5de8cd8c1a7298f8ad395de9ba6a1c76334d2152e634f0b53453394a2e9685dcb4e58ca433b1a61b627e8769afe8318e69d1c43ab416a83164672b5c6539cc9f98c9cb8a82c49322b4bb27e520bb27dde4fdc627cbb699ce625eca32e2a0b12988b294933452f93122e999a32927f19208a94c42d68b292a8b0c557116b310d3a2a632926698c6427ce6993485da62a91a47195aa3a643bd0625d5a4f8d32d577290c72d6fe3b9472ed471952c4c4b98e34a921de33cef98a923be32a319e8ca5d0623277b1d5a4f877cc51944d769b)))) (k 8 15 0x1454cd771715a4fa8eb387f4cd769dbb40b1b1e692be86bb988a72ece58f876d1d7147c16a549a4a5178a296b7558c32504248436125aa0a7a5d228a12a48d25caf2969abb89b6c99ac6cf0a7518a7d4c52897a7d0c8b8a19279f2528b93ef64752d4a51963929a5a7f3b5d91f29c27b1d45d19b09174a69a4a4e156aec9999853577334a4c555c25c9f26c8f5d98a56b842d576db89bbc44c43a6cad5d98a2b56309ba993e3baecc7d1c5688ea79363bd9c5fcfdda136bb27d3d176a3bb6520a1898d68a8eebb6d8b095b130ad3162677d3c77d2444d77378b8db91894cdd3d2fe3aeb)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 0 238 (0x20000000001004000480000000000000000000000, 0x10802109c6109421000000000000000000000000) :=
(br 135
(br 117 (k 6 13 0x13508b29f692a5795767b2142414659d1d092f284952a3cf54e0e686a9cfe14e792d4a942576426171d0a75667a8690b315de89c8c8a97662b841e4a942e428985cd4f86d1d3d4553b93a12ed) (k 8 20 0x266a3a7691c4c91a6a8bacc90a664d63284a770b1ee52d3d3dd7623a8ac2ce151834572529c2a795ea34ee460af5dc753152ce14ed238984f616ada8c85a269759bbc4ec51bbe1609b90a667cbde26bf2468fa2627ab995b0b2ed1377b1c4d8971458ca94465373b10653952b90bf47c8614c76164988e94aa32e5662327ca6c8ea1c4dabd3747d76cf2760b9859c267a3b3b90a120b1d54854853b53d0e4dc74ed212af9e876a7b21435499a89ec2c4d59e2428726caf5da171d3866253e663e4ed1535dad69dc76262b24c8d24d9731d17289a66ed8a93126270a54accec56c9598a771d2b2c1cdcad8adabd7626d9f211499ad2c13649cee4286bde2e21aa49f290a7aed3164efb))
(br 133
(br 117 (k 6 12 0x9b22c6b1fce32e671896a271d5567f3709b9f9676f0bb9bd5c11654cfe3a4748ea433f56afc44c8aa268eafe6f4753c4552344e8e42450a5cc72d4a98e8975683da545aa5d76ef) (br 92 (k 7 17 0xf7575bd3377a3ea31fd3f1467da2c719368cb1c21526679f63fa5c19f3d2fcc738d0a26585514ca9a96447cef638fe4585f9f649bdcef31c7f47d2ead10a458e6469c60e64690a8f33d364994210eef1fd4f47c7797e8f8ff4714f77a3f55519d4639463f8a3719f612e4ca8d4b778506428bd3d154edeee514622d9e33df683) (br 132 (k 7 13 0x99a8e72a3b171755daae51c7c7295a4f5335a4b512e41ad25aa9576226bb25ce61573d14cd11a2a5518ad43bbcb1a262b5de4db1c31ca956877ca51345d1948d76f70b1c752944d3b0a69e97c7ba1dde44cdb2ac7b28c8728ef748e9efb) (br 77 (k 6 13 0x45c975bc1d58e4bb6ce32764ee6e28c978ea62cf05db3e628e9c689cfc2327caec732149728d9e6d9c74f21a5694f9d8bb4fc7589bdc519eebf) (br 137 (k 6 14 0x13f55d330ea5690e5dbbc3fa3e77b1c0eb61344ad2ec8777a2e9ba9efb176a38b2294553abdc99887778756389722d4f7d9ee69029ccd173447ba64b577a6e3bd8e73) (k 8 18 0x3bc7d9debb0c4ae7295857690a1b8d1294cd21a7ac24a5075502643a38883293e69eb08832cca78c9c6e50fb94ac2a4a428cab451a3e5fa421de1495729264a94669e31c639c6990c74ce64590b52167a5697ea90e33ecef219563bc7dd965b291465d97e639c719438547128708b25c296be9e28cc743ca4b19c663c64824cc7794aa91539916421dde7d9c6990fb3bc8617ea5d95910c65b29133679765f9c7192592318e5aca4590c743846a92a854de59916438c8751a7e4b98e99146b397e9e8c72386245f22176430a4aba7ca4639c7192f83890ea9484458875d98f291b69e98e71c64d228c9710eef31ca5a7ee339c7424d8e458c7519767bcec3f8954c8b24d5653c94b94a324fcef13fb294b2a6ea9ac75471f677aecad52877aed4723294c74d2294e331cbb2b4e731))))))
(br 123 (k 8 18 0x2531747c76a6b0d0b1b854d9490d8bc4c93a9e9d94a708bf84884becef2fc9d9f649a2e76c4ce33a862c250d465135d4992cd1c89a3e90a3234d3326cb33edda4664613648ced5cc55b61671334ce356cfb0974ccf2cd8b254a128aa327b232450b1d15479494951e2a8d2668fa4628a7b236522e62b658b89b48cc738df2ad2769fa4296a1a8ca6a949f20ad294a1719a6e126caf4ec69a33098b870a8f153e519233099184d49348d5e70c5df645d2d46456a3211ab1d15475562f29282465298bc8c554ad536529fa7a4f6464863e86be453d5f2bd5394a329ea7eb2a7696bb626bb2668fa465d8a2a948cc9caf2e62e14b294d5f61b667ced2722e45d3b91ae62ae5) (br 125 (k 8 18 0x48d1315aa39764998a19926379b2af65ac745ecb54c5418eca45e63b23172a2bb62a2b2a5c74f9848d186cdc7198a6d9db4f08f36e8e28eed48e2a28f593e448cb55791ea7c54a78e8a784857bb4c589c9c4ce3a28a96a671d4a494a4cc589a764764617662c4d3748df26dbbc14b8ea8e5dcde2a10d8e9773790890ae4a59997b22cbb51e46cf19e629de3943b642af5a49892956ce390a276333ac0e1d7638cbb0ed56e436344c89ded8e1c6a3d3c5f1295d926af172cf69876ab721ae91d1c676c86ae23cef09536cb66994f48e425a98eaf1762655e9b15eab8db4858eb98a8a2a9a1254daa9cb294550d0bb29ccf1774f94c742ed5e679df372aa56e3b35a58c70ed44cc5a384d9cac734dc74f18aaf29e4f17) (k 8 18 0x4cc27abb84b6d23052e12bb99a462ec2ccfe1fd4e475192331f4a5335d9db096d83b49784b6d7e4a447e12ed4549b63c5c9197215e5db6e2e59b3c51dda5d91d2ee1ad322e4cd17a38e12bc9b5d9274ccef45c3ce648be241c89a998eb8c28eed47438e3b2386a66eb1da1da99b6ceba38933ae3a3acef1d6a95d85962e86bb5151454ce2e70aeceb2529d85aaecc58bbbc47e8e3bd3f11b1747d76db84c4c2ee2e9182d4c78ec7d472ec16a5da6c7f2e6424392a5fc5cef176938a38ec35c66785dc5d0d698bfb5646aec99a8e569452d4952957653cbf62bbe26f9)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 0 238 (0x100000000000001004000480000000000000000000000, 0x210802109c6109421000000000000000000000000) :=
(br 166 (br 133 (k 8 23 0x44d491455266f1749c569ca5dae21daa561423d7284ab47520d4528b7124e9fa8b6328abb898c5a4ec4af2c0c4eaa26ea2c4d27425f6a4cb53d293352ba2b59b2ed47b28848aabb58d47a298a9a99931254cb49aa66ab3124e556628bbe4b89f276b12b4952a49319e93d89c84a287a5d8ea49d3b4d595486aab8c34594c54fb1a3a83d4258d21c671d68eb8863a949fabb454855a5dc64426f22a8ea2f24fcdd13464c48d284a327596b02232c0cdcf748d3d1325c93d606f3334249ba1a9ec9d51024a1465185323acf749cf2c8cb6ca0a89e53d42d972a4640e4f2072b89e49912de4849de426ce426f6b8d949ba9e53c7f266266154521a2859732b1b02c4ad2a5a15212f23acb6aa1b6a5cdc4ca82b8cf5cb1d) (br 137 (k 8 27 0x3ecac828333b2c5d2338612425f6515552d5414fd3d484d37caec2152d99b0214b33c6aa6b1a96a896a4ce8aa3a469097953e76a0a7a13d4288a3489ab92d4a8a7a991e40a18545154b5098afa9ebbccd5358d5151547505234845fced3d178428e44297238a4c7f27670a47510b55963a84cf53e2671d56509465214f52323a8ca42f93855a2d4a55d84ed2d8eae5094648ec8ceaf70998ea7a93a428ca46708aacc541465214f5f25944d5447586b8c0ad7597f1734e1245df27d8fb4266e2ab2d4ecbb2b53d15321465eeed) (k 7 15 0x13b087a59b72d49d414d4a2cc44f66ea7a76525378b8fb91a4f0912d4ce2e91a6a26693863cb5278ba46fb8ea7af71ee9893352d093de2ef90ea629da7c9eea4c8413254bdceb99a8221275cce2e9fa6a9893352d514fe46595513149f109a39d43dccf38eca9dc741d6cb5593a430d24e4b5474fd3548dee3dcef84a6e3ddf319))) (br 133 (k 8 22 0x4742ce3a8f33d6319f4523a9ba334f29f3b4fc4c9f28c917a7a7e5148b9daa91da6925a8695a34e3a993e48aa8b1939c4c2a299685898e83ed17266f31d3b68aa0a1a9a8d2475414d52d544ed54854c76d2a49492a6427c9171a4a90cf599c6993b4a78ca9413ec706b8e9caa34c863946998ca929b26e918b8c4d3726f895242b49f89a93413b65a9e8ef4f66a1de67a46a7bec679a6a58ef6dcdc518a37b8fb63a6e6d9a71313734d2654cf63a7c8693e53d5264222e291154f09a8aa6aa79658ba64a73b632b912d77899a96a3c752d49d3f9e9238c877ab4699de4da7d4789872b4d3f25a8cbbc49dca91b3e6f0912d4fd3d4ed3548d274f92349d2d569234b57626e9ea26ef5be3aeb) (k 8 18 0xa4a3256cbf1d659d1c99a966daed551a675c761b170bb27dc72322e349172d5524c9da8ea13131335d8c74dd274348ca6693a43177199e2669ec4d1d4dddef922e8e933868d32ec8b9f2e38c93336e7e9e88bc35094853d9d8aacb5212a6bb97799a424ce7a1a48bae4999dc748ba128ca66e125a90bb499a42f98989f95eafc4d4991bdc6d9da176a4aaaa9cb472a8eaacd47288a9dac725caf34db7310e5c491aa9c84f98b8a5a42cf51ca73dc54cb328d6356e6ea7a96a3a4699a4f158e875d1ca39d4539337bc7452e2e99aee1a27aa7a6f1d4c4679ef2326e7bc55278484b5dea7a468ba6ebb13b4856754e3a8ba46f70f78ec548ba8e3abb626fb)))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_5 : ClosedState 0 238 (0x2000000000000001004000480000000000000000000000, 0x1000210802109c6109421000000000000000000000000) :=
(br 166 (br 135 (k 7 14 0x51a524dab34f2b33744c4cd4624d0eaca26ef2169d8ed3150b75afc89b1c4a4b99b8a356e628c88f26e99ddd535950b7690b3f84695eef23d76db13586a32919094a519485232433b89bdc465374d94e15c7b42ca35fb3c53c98b0b4b51e5286a2e5163a908a354d139b9094c6762a685ca5179a856bb4c529e4efb) (br 133 (br 142 (k 8 19 0x17113f4c6f2a09794c4c244d31a8aca9e8b8de49ed4429287929909ed4532d092498863a1c5f3ad32591a45050d4c6f2b2aa29eaa4d0aa2b28a2ab696b3b410e5a127b714c6f24c521e4ae42fd4f3be269392d56d6727eaa97f4b44e6e53d3749c735eceb44e7a53cef7d95153e632929e7d8bf52e6e4fcef5ed719eda452e6e1a2691f78717e7f9ec248bae286a7e53d475c53d48d3f435ee4dd3f5c5b62ed3f779c719) (k 8 15 0x1231358ca427da6e484a586d14485a65dace99ab62b4bb26663653559b8c72edde1a65dc5cc73be8e58c9ba7cc41fc5f966d333cc79889f9b947868a7a7c8f7dc9c93a6609f8bb4cbb31ccf9892333e322fc45dca5fb3cc79b94f51d277d842a8a72ca51977c24569c6a7b3e5dade9f8a34f896c9d214a57e48ddeeb0ef4c54194995bc97f5554545d572fe5fc9d3753ca7bbd3e4c5194853d49d37a394749caa9294654a34cbe31cd347dfc9ba4e5290e75afc7ca128cd3cef568bfc9c4f89f8bb5e51c7f5fa9ed33ece33bd0713)) (br 137 (k 8 21 0x3dd4f4dcd331cef0b37b9aceb1fc48cb57b9d677a6e931eea79de9bb8c5c8b946942c51b627ab2bb53b48ce13e5ee3f8a2bdcfb4dcbf3bd263e5c63e736ad1c6485197ba9e36e4e77d8c56a76999f2bfa469ba9e77dc44a517485ee485f286d544862e45e522769f70893a66f73bcd33edf26dd1c7d92d7b9474deeea99095e481267598ba76a096351d552aa426cb1794a466d9d4719f66d8e377890b4cc51fcdb93a0c2caa296a713625ae44611646916ae10a5389e494a64a92e4253559699157d5599e645967af94ecbd96a9db32c09856571aba995a8923a2929505715465b7915396a965aa8e9ea47197b8aa93634d5a5f8af47bdd37435c71d) (k 7 15 0x99a7ea5ab20a95a63b334d5ee908d318aeb93a470d24e919213159b2428d4a43ad319497286ad2a4d944a54996929a2a969ba1a98d4e2e2ec53d0d56dee297295e5695d94e485c7178ebec9385fb8cb334cfb1f6af8bbe419f374ed277d899cf5ee75875c5cfb77c241a6474b971a47177b9234dcef849f319)))) (br 135 (k 6 14 0x20ca38fa6228e6e77b6c932ec49ac651cec9da4e49ac6b9876b6d464dea6fb29627d463eea63997eeb1d67789b3edef1319f23) (br 133 (k 8 16 0x26e94e2c9fddc4dd2372b1aaa8a33dd734f1de8fd8caaae2b1976730f745e9eb79479fac68fa1c26451ae68a9b15b2cd7353dee2329eacda636e6e639f6146db31e3e67cf736c519ee6dae4691b651a6ddf1d1a6599361671f26db647d37136e558d9f272e6a78b9b6c938f8cf7d93d4a533778d329eef136cf9bc249b9060fed338d3e45cf7a7863b8d2736c978f87ba973347d2977c4ca7ade9b93745e7e4a451c751744ddeeb) (k 8 17 0x1c699c7c2e4af4754f8bc653d18d4cc75d1d554762e4763e9b9474751f938bb474cf91c348ba468e89da7d6351c4eddaad13394a1a9d9556b55396c5d2309b1868214c619985556794d152151d334ee2e26c935a8935cd232fd4b26cb334d331d7bc4c8fa469b88bac6a3bdcdb899137791747523315d709099a965995656c4c89aa69fa66d323e53a27232edee6785d9c31f4dd231631ccbb8ca9e989c3172aab1a8e558af31d5b132270d718e3252999314a53331dc67b95a4ce3b1377be42ed4747d277699e919590af6dab3314545665a8ac7ca2aa6a4a972148ca3c9c90cec55547c4866469695552db2cd62e47c26d46499661a25cc7d4745ea653d5991c563a49d214dd7148cbb4761a23a91c542cd414ee3a91a8ef7314cf849171da499eead51c8322a52d3b51d3d7bc7626fb))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_6 : ClosedState 0 238 (0x40000000000000001004000480000000000000000000000, 0x21000210802109c6109421000000000000000000000000) :=
(br 166 (br 137 (k 8 19 0xb33f20c9f13e41bbc42d523492d84979546b27caec8487d9a2b91dea7c26164267a7514f4fc9fafd2715a3b91ec78593f49db6879fc75891bbe165f85aaedf69317955682b89412a65aac9c21796d6b32d8b8bc952acc74ad919799ea4e4f6128693d4ed2338559624a9909f2f711d91a7a93a4226293a66165e551179a8a64a986927485f2e310b91a2e21b174b531ac9214c5f2c5026e1eaac9e1ab8a829ea765e5556465a2a4b6d6642ed) (br 139 (k 7 12 0x1094d52317e6d8db23a4dafd2185849e16db21653afe1238cd37ccc45555b96a82a49f25554990a6a1c6db0793aa167cc8662fb25aa4a829aa628794b564bf48e133709f966eb424afa3859c9c9f426fe3b4c533cdb2fcf7879374fd3b4c63a28f274deab0d) (k 8 20 0x27d1d18a265c7231559382d5793169258ecb2798a7a1454fe82b8cdd5b554a2d3c4fea2b8c35318e8758d15c868ae6d254cf454cc6421a3274de5b0b0c0a773f5163aa4a96264a786a6a5265aef09fae67a1a671c9e1a9a854c2ce390a4696bdc0e1a3aab2786a7a9693b14a34971545315c893b4c2e3a42e42fb25a49e1af903be7b3b4352d18e699d65c5df378ea6219e53d3d0d3ac75cdcf791898d3d3713b9ea46f71ee53bee4f091714ed799eaaa4ee9e868769c3494354790a8a0db8e9db3d3e50d9f85dbacfb36e6e36d0b034c2ce1a4ab27cc86629a885a3aa9966eb23ac7137769663fb6ccf938b353c86bbe470f))) (br 137 (k 7 14 0x109a0a8ee10e36dc8c90921426829dbb498a1a4c61290c5c5065a50551605279e92d49e2a5e61a90c2c24f45505555764247ca0a8f219e98159c9743cd33ee624c5275551f86be449a1a3f88b952d30b554b6c5a95251bbceb858bf284ad14f2fef29eaa2b8a646928224d327dae5597b82495a791172d51e5095aa95d9235153f34c7f3ddf31d) (br 135 (k 7 15 0x9bb993d4dd3ba989bb184bb3cbb41946fb2cc54cfb0e73728cb3678fe2ccae9f7358f9174d51f7b84bd4d6328cb3769535db6c2d63e47d9e9b87533df645d15779357b9770b27a2ee3a1771d36cc598a2e1b685a8d532ce4eeb0db2b63ea7a167b9d723) (br 133 (k 8 17 0x10d4f5212434f2da2b68a4850d27d723949f3495527ce7271275ccec5c532b48a71c4832b5152d55218e4b946fb18e51a6451a9cd15c8539a2b92f85396aa92a8b92829eda58960571484d24dd1f132539a2b939c7431e3a0ca8a5a4d228c975c851ae481a4a6c47d63a0a762f29baaa2e4eb4123f518e9f233ca7c7e42a512d49cad3463ea7a7634d474ed1d4b4fb454cf31cf79e91f4751753d3b7788ea46d30d18eb3cef9bc2493a9e24671cfe6e2131d45ddeeb) (k 7 15 0x1a71f475234ed3d12748db6758bb7684c4a4c84e534e245649998ad3650eb8aa434115e4d9d68d25a75a2a9dd4e2e51d1f29cf724d732cd53146499664f6a656647158ebec24efb3dca5c7c759c323a3ae22467db848bbac9b5d917aa867bec7daed1f3bcf73ae3b0d052a7ee331cbf52ccf8b8c743521476460ed8bbed3d699ee45ddef923e29cc5246cf7d9237b96352d374ed17778c53b5d709)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_7 : ClosedState 0 238 (0x800000000000000001004000480000000000000000000000, 0x421000210802109c6109421000000000000000000000000) :=
(br 166
(br 135 (k 8 17 0x1df2329626d4b77acc4a470a52c1ccd237bc4d3b084cf48ca469abdd4b77c2d37051952ef49e169d8f74ee26bf11d89a763be169bb1c4d88f9b9de5f8b33f8a32cc99ddd89267535950b76894c4c9aa2e57bbc47cdd7626c86acdeedb10d6d9364994636d0d998a324d339b94e36c8ea8d6627ab34364626d76cf25299893566268b884d2490cc53744c9bf353645c89a6f2e4dd0d5253345d274d70a0ce57bb485a2ebb226c522ea4a429abde9e28a8ec4cdb3dcac9729daaa98c855afb0a5d4c7b36ca5a630b2365291a7693a2e2630b3b67a15b5561676cf64227a7da632945d238491748e1a14f2917e77ab698c2e3aeb) (br 134 (k 8 17 0x4fd1450bb4c0a8b65314a2890d15da3b72a213274670a2689f466a246523196ca9a8f48ca463ace328cc54f9643150aa296a3bd0b33cdb2c98554491d95351ea0c5e5515a49f594a3e150a12471204a15a9d47ba469ba6a8ca43711314d462c8d19484f7a29234874a5aaec2e2d2c4e669da969a8852d5a593a43551133de8aaab32b49694243d1093c91a3dd5268896ca07b94e796848a0a84b4561412a95551549a28aadccd274c6a2109b2a15856d59532a8490aaaad4eb1d) (br 132 (k 8 19 0x6d94e67aa276cc499a4e76d2463c645a632a4e942866e77a265ca32a482a0e87dab5710fe9f27a8cc750a574692687b985512cf3d3b4cf2ec8a2e4855453d524aa27b67292fb284eb850fb3bd064f4679de7da0d0ab88851fca74f93d3ee3a167c6cc5494657659cf7262c2a327bc4c89cf4eb65113226ef3ed061a4a13aae23ed3e2529ea04a50d29ea8434942755d89ec2ceb49d1748d194dcfb8ead48ba462db173e4ed89ace44d23988ed33e6e44e334519ea4a9e6d9f68b9dee5) (br 133 (k 8 19 0x44c4a62655119899a494a6a8cdb489cec2d4c589cc45e6ca266aa22d6a18e428c73ad944850ad2a5a5a4eb5518e7d9de7bad47da6ee543c749b9dead88f8c8aba6e54a2e5fca4358b54798b19486264fcef5a519b193744d41485194d69ea49694d4a898b19525219d8e336cfb243139389085b28e6e93a6ad331cfb26ea7b3c5197663bbe62a507d9271d7b89f19c98ab4409328cc758e3dc4f99ec7459494f44f4e2c8af2509331d4edca24e835c44c92124ad28cc74e551929465314ed769b1955265a4c63290a3a4753d3e519c292d5a4f95053d19f2117942a5b1daa9314f549504f9464476e27ca8234ccf3be623b6332db28a327c5920d8a9a8ef53d5552454b0b3d3e535485cab913eb1963aa852e7e5fcdcef56cb4af23ca533d8e96357527546624a5736455b554ef2aa62cc54996894a935529642eb) (k 8 22 0x13ea9a2e5d95a54d5515a4fa8e5dc5e529193349d237085b55594a7cbba0a7a2ab292a4b99084797ec5a2c949ec62572bcab25496aab2be91a6d4b8ec4d4912dac9272e5ee6d93751c58e8aaca82aba8e9bc5d274cd3b48c9ba8293b84db898db12751dda45d771398a6a1dac691a6285d96a63c4d273ae5255692b48cf38d7317908cf18e5a9d669b8ca72ae96a4eb3ab6f712d52d23505474cdef138ebec49d677d9de7b9665d9a69987db14639268b97e2bdde7dca53d4dc3453345dc6779f62f285555452d5ef1d1a73189be45daa6919a645cada7aaee2dc167470a3aa3a469fd9c4f8b25dde470a46c58987bc4d3745cbb2265aa7eef33cd37ca7719)))))
(br 76
(k 7 17 0x1ee4dc4cc74eccf48c436969d936e334c0c734eb2a5b3c4da9ef729e3a718f744e2e7c9dafb0af8a91f3b61e898ed949ee51d131db0f39612141529728995f4743e1adb1461a4d393886c9d4a5548751cad15aa5898435ee8f9f6b399e63a1c5f1a469a26a5a945a8cf63a6e3a27a2fb94b527a96a8591466121dea315a4fb1caaa6a7295ad35cc2c27dda3b50b498bf36ca3539c6eb)
(br 86
(k 7 15 0x1dadb3ac89a3e99a4629ea4c5e5a9e91336d4f4f52329e3a44ce58c9178aa1ef71559083c9531796a3a2468b92e76ae4759e62a4ee1efb09b7ba1e779d67dc24639665f9de3edc6f90fb24edb38d8e758fe465494241451e4991ab93ada6242b907dc55731d0f75c8aa8ea1d093ad5232a52c4c9b3ad770b)
(br 196
(br 56 (k 7 12 0x6dc5d3747c45cf25c9531347447d198b8bb689294656a76c2c4ed6354db659a168990d4c51d75c3c90a328ea1614551e2f1336d0b9491352d0b96a6af71c669a16f922a6291dac87ba8ceb34c8d31caf5c94f38cd13c85db8d524dce3345f2fb) (br 66 (k 7 14 0x85b8cb3216d322a25ad23f92d4a531aa9d5631b6949f285ae24a531aaa0c9491347d6d43752088fb45cef44d1f3dd720f75c9029b2fef298a331d06f29cf229ceb548f768a7c47db6899f6314ed42dd67bc3c8fa928ca62e5) (br 26 (k 7 12 0x95394651b47525a4c6aa9aa845110f3ecd12d4e5348e5848b58ca04308d24b8ca42542b908f408ca27cee5c942a90fb3ad132ce1e42cb334c689025c91a75a39214dd3b4d57612b0b38470bdcf94f875a8d7321675c4c7b99ed38e9495551f465ca49) (k 8 16 0x4ed0b0fb7ca12b88b585a0c7c8b585d8d37226262a0a6b177d8a9869f226ceb85aec9499e76a6a2eceb54e2e7c8b9426168cc3c948dbb28792e4f6a08b9426167521247dee9a90b948e33adda7ca7c5496a40b9496a6a9493b42c8ca7696a4294a6a75a3ac638d3b42c9b2cc85b4ceb4f87ca172146445e266d9d685ca5374ed355d8db42ceb3ec9dc4c5092e3face1e1a2fb3ac2d5ee3fc4c52d218599e2fdeed38e84769e96aceaabed490ca71c7c69c65ca490f28aa523ece32cd13a38bf25ac63ed29424f91465ac2d064a447aa485be576276a9b6cb31f2fb2130b24eeb2529dc4d19879093dd351523cca434deeed3e53e2a4b5205ca24e4da3a7589b5cc2c859b675c24f9216f71b6859d659c3c53cd15cd46345a6395662edc6fb09b25c8d4f88d0ca75a39293e5195da1e42cf78ec4c9221))))
(br 66 (br 206 (k 6 15 0xf942d6d129859f3551f69ba264ba62778a75cd85328eb3bcee3bd3144cf756529425365f90b34e331d09b7b9de42dc642d0975a7c4c5d67d97e25db64ed31779ef0f23ea8ada90ab298a924a6aae5) (k 8 18 0x4251942d3d2beb2a76b4a53555c42a70b3e5279ea3e28241984165ee57ad4f91be2619e859ef4f195f65654186a62616331d0ef44dd65f90b3b5b6679237b9317dc3c77a762da164d91744d0975a7c29e167b9c68ba3238dde9889b38c657db949492d3dd093ed0b0c5691fc2bdc66997e5999e8e4a41d529528db42d727095f47217714188ba46949f234e1683b192945cf91d70b48e1e3bc5b4ec84c2c9b21a84bad3e4c56d2172d2673d7288bb6d3b27a4a6aa96c2d2316a6d8df132129e8de30b4c53926eb169565094d9593dd0ba7ae6fb8ef144f50b1fd6911a7ca1667a387ca17475c50621683b192948cf942e1e424f72e30b3e53e5f56d2673d729452ab151d685a132914e37a273d8e96d4f4a0a5355145bc91f8a90b3e67a6958d94c74918ed7593d4ee167dc3c9d9364350975a7c9e9de8fa627db9763d9)) (br 56 (br 226 (k 7 11 0x48d133bceb27ea7a9699a6af72f2acad2fb0a945c61346530b0c5acc344cd76515f6bda16f922eaaa9e9e923476262d489b45173b519879792e5692bb1985979263595a5f622e6da3b592328eb848186891a66bb5ed4b25afb42df3b1) (br 236 (k 7 12 0x11953d554f51312989a3e47e330b23e89a628cc3c96a6aa2ad2a0aab0d13baca82aab32bcad254bec51585476262ee46998bb47556505f685be491a267791d75868ca51d4d52123f1985899c4c8aa3b1f26a99a17197b88cad2bb2a31d43e1a5659910b505464698e57ae4692a5f61771348d332ac86a3afb42df39d) (k 8 16 0x8ec7c8ec653d1694a67a8ca3f0b4c48ba46b1aaa2d63a2ab29466171305a966b2b49525ca323a91734d0b33cdb419652d4758eaab0d043c4d31384af5d92334cef4fa3a7292785be425b134550b5d94f3449b8eaaa455cafb0bb42ced6d97e42d237b8bf678ed759317dc3c8fa668c894d053f4ce26475352668b9a32948494a429aabb1985a6225269c4cef4dd314751942df2395354750b0f254c55f65a4f928a8a96a3d19ca0e346292a5a9647514a7095e4fa0c1549a1c8ea5a4a95ac761a294779eea33ac7b9fce51f6a91f6919a2af09b254d28cad61f9d))) (k 6 12 0x9aaaa835c47d87b15d412a4d18690d7c8eb85aec9da5291a2e3b53548cefb29733bd19a99133ecae7ca170f2329aa7694a1291884a84b91263faa6162ed0b7ca7c424fb195525a902e5)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_8 : ClosedState 0 238 (0x1004000480000000000000000000000, 0x8421000210802109c6109421000000000000000000000000) :=
(br 196
(br 166 (br 137 (k 8 17 0x3acef23a9d8b5555c2145554b594ab2fb4362e2d5214fdf2bb121a791e5453b4867e29eeb938831a25a9d44d15c6124d7e49c3aafdb615a8ccfd8e7d88ca8ab9aab2d28b312ab2977c2c4dd27849f22bb293e50d465214fe1e2ec98a42eb85886c9d3f28eb8cdda651d372430f7dbb4a79dea8a7e3b65a27f652d5557c97186b8cd285fdcd6da2aaa2cea2c5d5f5748b9c276d3caad4e5a5552da0885de4ed5567e28aa0aa31d56517435099d99523345909551d64ef715996a6290a3255652c5) (k 8 18 0x1b634d5386c5ce321271bbc5f9def924e4663a84a1a9dbdc4ee4e9087b9b652d0e5155b90c75310c77196669c9c498871e50669abc6da4eb3a9649d0d7bae4a5a42eb8b92949e12fb0a5d8c9360d5324e9da8c67c8494a2e90a6af77d8f733d664dcb33ec9bbb49ba324dd9e3aca47f2769abdcbb6d8bf4847f474bb3153b4d490ab31736c94a1a93a7e49e6e84bb5d70f26e9da5a9393751d4f49c67a9e7790d9fa1c58cfb27ce593a5286a325d19e75a7e778ef519ac7d9de3bd463f98e759e6ce2cc87a8c8ea924263286b4c8e96a3394643b8c2ab3193a528ea1aeb146ef5f91d525414c55351c87aa33728e3ae6ea9cb48ccfc879552b50f98a1a7dc9db64fd274d52d56d4914554e5a9ac650d7b84263a9a91d6050994cdcef56cad93b4d6cebc9295998b1925296a4e8ecc6961f34f52456a3a54cc50d466430b)) (br 137 (k 8 18 0x217294c4859293e531aa9372527ca6355c6a7c1da68c2ce13e53f71276859d6485293ad1c42e8a9fa828a90b2430d57515a391525347c690b34d3e1df294c4f9aa8e13e6e283094a5a90a325cb4c849564db1c2e63edb3bceb8590b7d93b51d29384ed7b9f2ad11748531548923491751d3b384dbac8ed344aaa8f1722e5a9a30b94896bde320a9a2ca51f43456cc5f2bb2524a51f4652153d4b4dd3f3dcfb768f77cc3c3ec5a932c728c96984eb858f94dd0f25b0b31cd33acfb232352528c9f2ad5d88796aef2fc8aa52eb31d2642cf936cfe2644ee2eac82f96d3d8511794ab25ca6c5aafc4862e4c9f6ad465ef1d) (k 8 17 0xe34dc8b9de9bc35091b634e962b717435c69dbdc86a13271274753f86a6eeb09aa8d3b1ee76d8c8fa6f536d876a8c975993153d0d4ddd70f0aacb53b1b7318b89da63178e8ada931790a6e29e47a4257b8ced938a4a832d4c5218f890cd462cec678a35dcc5278793b5054709b418ad614d14996671c5ccf28e8fa1e93bb4519ee2d4f7499671d8a8a3c74f94350f4ed3149e12fb24214f1f2d65229cb58ca6e46676b18779c654a6f293e50d47d21a794129cd114e76cb4f948447e5a8abec87cdd0d938b9bec34b6c7da334b232f74863a2333b58c94a2f4f13294a331d49d3649d0f07e3994f676444758e2a9ca465a74b14f3bd378ea2a86b6cf75c85cd8553cada2a8e9fa4ea0c7ca7a76fb16796a77194de1221f372534f435d70b)))
(br 201
(br 166
(br 135 (k 7 18 0x9d9e4a321d230af5dc4c84a6e86a6a98a7693a4652d218ba3aeb0eb9e8795d90e3bd5b51a430b18a899d6bf1762ee26c709da529b2ee265991956e1691bdc44cb356d6554d0b76857bbd5b21257c4d7623d554355b21a30a6cb37bb6c5d9669ba46cf0eb3b696a2a1a2cca39ba769a87ba6c4b23a70a6a7697662d3d3b9991d36e624d53d2e5314ee425250d4d5314de2e3b4c53acb329e4e3dd3b36e26fb) (br 133 (k 8 21 0x38c7d9c68f1d647cdc7b83fc4cb314e4dbace3226b993653ab6a4a1af7cfa7c58c9f4764eb7886c9ece16671a1a89c9e8e22686b4cdb38e2e2b49f23a4fb8e6ebf08b2ac9b36e2644c8b5997e27aaac4da62e49b719132fc4768a93b4e6f3f075a1267a38a2aaa5a9a228a395453d4a4ce2d467179ac518f4a2aaa4d18e5a87a6127a5fa4ce32325ca12758e85abacf728c9ea5d3e31d5a475174a54922f0972872c24eb226519ee9b136a55dbbc48d3b10a5acf45ad544dc34fb2e69e97ea5cde3a2963c946c1cdc4da7684cf5ca424a526e9b3ed76cf) (k 8 17 0x8b93f545234ed718ea825c5419e8b92a6424756351c50642779db5594c4c485da4dcef94a76918afa469dbdd378e9b629f2948d3b2b32d2d25cb23214d490a3b134dc89a433113f498bbec71a9699877a1df6578c5514b52aa6297656cc4b18c5a395aaaca45a8af719a67d8fe215552d5ef1d89be445c672edc6679de252474bb484a396c4c8995b2748d357bc644663ab887bbed132d2c2c65494c446576a3ac79552927226836357127c8cc74a4a32bb1138ba528e9d6ca3bc93bec5dc4d6a3bcfb4647c8db76c4e8a2ec9333cef72c247ba46234a28aa5a964a296a3d5d91711377d1d06185429775ad1cea48c2fdd6779ef474f9373dd3548519b89695144cd3f4ef4a42967a2d4467aa2ea9342a3334fd3b4c50a49e8b650e3428bced5092156a758e83a9db334dd351f6a4ab327486ab0d)))
(br 86 (k 7 16 0x1175d93276b6c9ba7a93a3aeb13d4a5218993348ce58c93d4ee2a44cb387bdc919da4851f4c62e3dced2ee26384ed45e1efb126455ee539db091328c88ea64b1a4e89a6f2948490a267bc648cd254a34cc73dcfb8487f31c38c938f8be3f9179faded325d7244ca73dd3721efb38d0e27e77b1cbb25d364dd6f43dd70b0bb2acb37b98e5f8a7778e144cfb42dc6f9) (br 76 (k 8 17 0x42d3b3ac69a2e77894ad33d52cf7858f7899d63fc7424ca345df65987f4c5b691a2642dd70f2528b8d31fd138e8fb7ca0c7b8eb718fe53a7c31cf785a467190b699b65c5f6e521675a761d753234571ef0b3e61e48d173e5064252714eeb26d3b4f849ecec88f29e9ef0b3e51723ea79459eb6dca10e359462cd177bbed2334c499a6435ef0b1ef131fceb8ef6448cef13f9e91fa5c2c7bc4c859fceb8e886c76aa47d630d37b8ff1d0b985d553e3dc94a62db2cc6d9ef0b44d233ae1e1096d9ef1f09b2e6168a94549e133d21f55216ada771972ec447d634f886a32f73bc426967bc2c565ef131fceb8e852e3b0b3e6aa36ceb3ec6da5cef4c61e22a84c7d553bc7ca3aa5ab3370f785a767cc65cb9d) (br 66 (br 206 (k 6 14 0x13e3ad8cb9b0a33cef44c7f276f7a78b9425294d97e252f78ca631d1f67ca17550eb4bae64ddde98c3c56531b2ada565318eaaae5) (br 236 (k 7 15 0xeb0f94fd8c9890b3e67b4724247e2a4567a8ca1a98c3c949f3552fab69299eb945662a424fb9e94f45d0994c7475a764f52747c89a2b2948d31878b8d15cd695ad6557d6156d4b6c632aa2cf4ca9d5292e3158e90b43c77c2455bedca4750b52529252a4d06abb1) (k 8 16 0x232691158e91d4558172a1e646aab91098e90972a0441aa44353187aaad11de27ec642d174651f48ca2a2b294c61e42eaa0ef35c2c59ab29097e9317ea79668cbdc54b3e3a2631743c6f29c77c24fb72eecaa9f21df090ea49bec6f2d63a1bcfb728e326d3e36e1e8f0fb4f51342cf94c50d4663a4753e3bd318790b504b3ca6aa3edca712625fa3e59a2651d71419211d67bd1d634f9293e6aa4dd1f45c8fca523465318790b3ecb6c5dca3bd3f1a65fa4c9ea5aaabdc3492acf8e9655dcf927d1d12943cce1e8b23a9ca1fe3a810eb5397ea90611d54ac0a263e6aab90978793ed11a83ae2e3ddf64c56b1d1d49f23e98a7b471f67ca1b55117579525aa628cc3c7db94e21074755434cd641895679263fc74379f6e51369f17e6dc3d1fc5))) (br 56 (br 226 (k 7 17 0x5a55913794a1a4a66a90a3298c3c699ef8d26ab4ab36326693a6ea2b32c0ad290a629a8c294a2b1d1318b931999357d8a95ab94b49f3552da9eace8fa16b9913464b9c2cf916b0d8e90d44d063a8d34b4998eaf7c68f766da9216699d71d4f8f7303134649aad30bb193d3bc9fb371f1f3134347dcc519879694a50daa8f942ca2bedcbb1) (k 8 19 0x2aa8aa53134644a6269ba330b1de89a3285be423e98c762e858af1c6a923b792e4798abecac9f234cf7c68391d63b0d252486ba8c88ccd53f4dee647d354ddde47d2998c3c8aa32858695857bc4c8fc2d194347ba5285c563a2167da1b1d3a91d4551923b0d44d064a49da66f74c43e529465772d14ad31a67b9d469a0f1a34cf71177b97e699d71d66d3e22efb23af94649d9d64a5418e8ea4fc2ec644c94ad30b436aa22efb464f92330b7295921b693e48fca4949f313226759f7314661fb12d2ac8b50e44d1d5294563a216699d71d4f88ed44d33df1a47d3744d1942cf9b19595a49bca5194c61e3e569aa90b4cc7cafafb2d5ca3e50b13dbcb32cab0a42d0db4adb1d10b34ceb8ea7c6996d4f65a7be347ba2685a33630ed5061686d54859f27db9448e9e3ed238fa1a3e6263ee628cc3f63d9)) (k 6 9 0x1093e4758f9b1a7c7d8a9869f23ae16bb0bf4652e47d197793f4dee63e6630f10b94a4298a268ad545c869195525a902e5))))))
(br 206
(br 166
(br 135 (k 8 16 0x9b29cb325cbf17e6d98e2fd9f31262638b32635b5559e7bdcc53e6284a6a0c5a2a9298d3d4b948e14247bab2519b71d998ed314a793bec2133394a960f7a7a9729a2a1a0f729cbba7a1b338e94f4367e1b71d9d8a4ca66a918a724cbb98bbc85966a9a6623b4b51b0623aeb5f85f9f659b3cbb25285bb5b737054aee3a919f2176fb1d6523f8e14853f4ed237b9d6629334fd3b485da4ccb5424ed6dc4c3b4a7a96899fcbb6d98a4d5ee167372ed9f19) (br 137 (k 7 13 0x233652166dd14b3a6e849f3852468ca42988a2ca4f9465314871a3bc9dbdd3fdbaec9f9da938c5516428c842d7da2c5d5f5dd2798d8c9990b38e2ea787955caf5166e5e485d45659f94f1f2acaa3331734129f3f485232a2b2cedef1d13f4dd3b8ea827ca124fd3b8c98a90dc4a091d564a93e642988779f3334847bd2e5355) (k 8 21 0x4c5352aac09caa29d62c69aaab273bcaaca46dc5e630b24e28c15250ca4b96d9466557e31b6960571a5cdc6da96fb1b6a8a973185c74548c526aa4ca4ed1730b0af2e62ecf7da7f2122e8e91749d3f90be499a6a52d23505554cd350af5ce9e93a9699a47297d8fb4d4f9a4bdc91a4e49d2345c76a52eb9b87bccd414ed3745dde4dcef45ceda486dc5e63092529a89da524fd459bc75310a5ae7294ed374c63aa528ab9858ef3de1242df31914b3de2e3de32908db5640d2fc150f43ca34250d412a94556d5951b65fad49db6a59e8b510bcb42650942a6f255a2b4a4d28a1286a0e42542d944296a758e92342ca0bdd19486e30d)))
(br 76 (k 7 12 0x48d0b4d4f90b9859f229ec69f1294d6167cd545554594a1a4a66a8aa321f62bb3c7f24cf998c3caaa627ca128c90b8aab43de16126f7898cf31c4d946f77d8fb25d6642c4fd297b9f3136990b4a5152fc51a9dd71d1f642cfb3bd0f518a33ef223c88f9df0b43cfba58e356d1f4ecfb7bab2425b6e5) (br 86 (k 7 18 0x2775126f5908bd555d8593f879cb29087c7d0b0b6aaa8ebde2e879a31394d1485d24344a994d048ea92a0be494a8a729db210bf7c87daecbf3ae1f3123aa2a620e451505723ecf7b49712e4f2a493194c544a68ab6929ae9da3ee2a72c2444d337b91342d09395a719) (br 46 (k 7 13 0x12147d311467095f154d491a1642d23b890d7ca7c44df685885d15f22a4f95c61abb26e8a876ca5152e626989697d9213ed0b7cd549493e859353eee644d0b33d1f3ed2e4a5177792345ccf565292476515c9f3e6628cc3c45df2858f98ca2a36cef3ec3cc5612e5) (br 36 (k 7 15 0x1593e447d0b4de528ca2b8d22a8c9f36317e8a9d61e4b95662642e329b9172d4d1868b92a5f63edf31d07bc4d272171f4de523c9f65c929486d2475f3550eb3eee647cfb466ba2548f235df0f11f8b9de9b8de309357d96ae50fb484f9aa88f29c77104949945ca1294a6cbf13f7b9a7198e8a31ccb348e1e21365475515b52156549555ca85) (br 26 (k 7 12 0x131131879ca4fc556d29294a42989f3553b44c61f0d15984825485595cc41194bf5ca3229dc31d2b27c915c69155b48acd4f9b18ef44d153ac4aa430b3ecf98e8a95a485ca4f9aa87ca8c7f214349727cabca92d519878612d5211f294e45ca71) (br 16 (k 8 17 0x4250b3e4859f3551f25490d44cf92c9093e4a89e4a9bc95559490d1572434bf988f731cd38cc7442cc5a2a2a86aaa9f2e63ad2e4a53b4ddde3ae630f2a2a4929aab9489a2a8691f1ef192ab1343d3143499a62f90a58c95e428f2549314cdf21b2aa9a952298b9174548bc2d0d3e6824dd3125313454793e50f308879ca85184456d2692f2a89e426aa490be5f6214d32eda22ed5543dda262868b36923b791da8ec656a71) (k 8 17 0x4c5155956d252486167cd54698837d8a720a6216a6159529614ca3eceb3bcee44ceb5f842cf730a1253ae52920536252f734e331d0bf29ceb548ed29cf268a7c46a16b990b3ad2e227294ed37778eb98c3c98951485594c63ac2afa232aca631db69315262a4c6aae5232ac9f22172946515c68fb44d1942c4c537a2be475b18d3119c6bdd0b3ac7ca63634f82fe3e8cbdd231414ccc2984b57b9b713454eb17254b5a4aa430b07270a2a28cd35c8b93491554bec779f6f98e894c4c4cd17346525cad30b1065cad2fb2267da16f9aa8a91de93ae63bd0d9aa6e988bc89aba77a529ba63810edacad27ce6c1db5934ad489c661e24e9d9de98c5d330d2548f27cbec54ad5ca71))))))))
(br 166
(br 135
(br 117 (k 7 15 0x9b24e90a6a919218ba9c51d23538fe6dcf4aaa7e9ea1a98a429aa76919b68baec5997e332a8cc6b64c53545d23778b3555319bc2c34929436ca4a4aec86168bb142a6421f69ed4c6295c509ec6067a9f94a12ed) (br 125 (k 7 16 0xa7a6ea48a99b74fa2ca436dc256d3753e3a7cccd3b2e234ab657a773d28a9d9839b84394caf1a67aa4c249d9b69bab30d15370a8b3515aa794543b06518e54d67a6dcc4566529e9da6da1a9d894a76f72669baee3a2ec7536e63131135267aa29729aa629dc8452ec6a99671713328d13769136294f27) (k 8 17 0x246b3252c1ac651a6a99aa65da774f4343e52147921aa93b4861a629671322e4f54b2aa9a98af78591d9d8974ed662ce464a50d4fd3d465311771d232579ee84ced2331626ef05196a54bbe162529dbde26bf1534ee2691a1644e9e44d3b48c5aa130b77b1c4a4b98ea32939192e662848873f9792cc9aa4e99ddc59aaa3322e8ca424521a50aaa59d4c8cd950b769315e447284ef0a1236268310d4c4e128481a28eaaaa6a8f5d891a3d55434aaa3286a6c3f9cab37bb6c98a7a8c8a526c9328d7e5393d2fc4d94a43a8d664cca72669b28c931469d9b6b32ee6ecf)))
(br 133 (br 95 (k 8 17 0x77a94eb42452a62899d64d9415c96946529b1ae27506dd8d5b34ce344d0d9387f4ccd338e2e44ce39f9de24e9fb4ce33be8e3bee2830a334ce35297214f27758eb4da7c969814b47591984d94a8e950a59551ca84da04ea2a829d0a545315a71a84d95b523286e954a27a3a969bca52854b455aa884a324d54489ca68a294551a494bac3893249a6c8cc256b1d12e47521758eb848e33bd0e27c5ca824ca5d4aad) (br 119 (k 7 13 0x1c6c715aeb1093ae6ea7b22a38b942666a32328ba5291d2c26f1d51d555191d554ad4b976db12d4cd238e94f5ca764a51952612f71094fd518e871506667ca6a9891d4c6465553194cf4a0a7a5153f8e89ea13799da2e8ca4647551425559493b988849327d9a367315551a3770b1aab574ed334b953174fe5b13) (k 8 15 0x49c8cb8c7598e71b07370e31c79f8b869c4d5b26c425f68c9676f29dee29c7bdbe4e0b369e7e6e26ed33ed17136b794ef7d7a7c699c609b2edb73749c525f6ada46b3a32f7b7a3c90a268490d44cb19cae33ec3a8c25985f23dc6d33ae4e4252923a5297284bec556528ec4c5dc3494a6b197b8e33ac939d671c4c699167291edb9bd3c93955394bb9b8466271724e5c55589cdda61769494b4f63a526ab3775856a331315a9ea336736c699165d9268f26d8e21a7ca33134844764e63cf43fb6dc653cb321a8ca4248eae9d88ed9d5596c4def3f172266a5cc53b22e7da7b6341ae23ed3b4b49695436d3d285a654dcc45df68ca6e4da5c539c64b6322d67b9f4c63a2941d84a8ba5a9b0f752a12fb5d8e352ca360cdb2764d92784cf5cacf))) (br 134 (k 8 17 0x71c5d192cb23484153451da62a6a552d4b2bb0f609435196ca7c8155025088b452d5355d8f49f9de44cef133a7b0a71becb29f29a8f68e83038d1d6a212b4c5cdb5dcc2bb50a751318bab231449d372cbb68ea0a769a8bb7c91349dc29198554535247652ec7a215233aa7c919ee9aa428cdc433cf74cce3a28999c7454293b4655b59c5aed489a32b3d16a20e2548ca1288d0948a1c465528eb4c93b4cf8b79755a526820b028cad2c8aa345095d50f21e44d3444aa50d449dee3f94e105c6678539e4a912a16ca2f23dccf38eca850bced4e242ad4eb1d2828e9275e5133e51d5ab4a4dd1349c89a3a7542a4355) (br 132 (k 8 16 0x76cc54928f1958c91a9294e945da825693e4663a4f5190ef3ae7a8cc75714289ba7b1d5c4aa2b47d9792ac7f1a4b94663ab8a14eb8523289ae231b31525195d93e8e9174a51d3a8ef3ec7da0c6da52751de7da7d7127a8cc750b650f62b9f2418fb4f894a7a811d576b88085265de67ccd4b51df693cf537247198ead47d97989ace44cfb5c523b687dccd6d29ccf544ed9b91327c5aaecad989133de33450bb24df645ddee5) (br 140 (k 6 10 0x96bb5232f2a2a5296a9f1d28a9fa5a17345564a556852ca5214b57652cb9af32d4fd278ec5d3511d898ad7b97627b134fd377799e264792267ba15a6f9) (k 8 16 0x2edda56a468b9794cc99a5b595463a2e2acc74eda2809b798ea66822c6a3a3b671674f1768edb4a3de46ad4b49e2e519dea9d56524a56d2ccc523a548bb94d564313155594b58e9da9098b3d52451d3794a764cd4776a4e9ea62919b6145aca7d535943ae5a54d675b565a2ca4aad04539c689ab3318b99b9a8396524a6aab4ab298955a4c5e422b255ef32d49d414ed4524293a775b4dd310ef99855a8b2925a9ed657930a546f2aaae5ee1815b62e6397b51d514cdde9bca4295551d545949e434956b8e65795dc4e3afb24e21cbf4ce6228b4716abb634ad554a2965a38e3628e351cfb2c8d35d877cceaa56cc53d899134cd3f49d3d33c4a62e93a669ebec2b626f790845cbf4ddc71333c51626ef24289bec27a9fa1442b02d2d55452d626f749e3af9))))))
(br 86 (k 8 18 0x89b45768b93276b6c9e9daeb08eca5218fa924753d0b3a9f174768a9e9333b53daaca494952acc862628e9ed952311348e2f453963244e2a36cb387bdc594bcd0489cc5698b91776a7a556423dd170a989ad2bb29e3a0ef49ecabd9eea7c74ada9ec8c8ca0ab317066a0bb62a27a93a76989a290c74db45ced87bec2cc8998eab26d3b7ba1e29dd67787b94f1d7dc24184d194932515158c88ea6449d4b8f91d9b9ee556272948494a43491a67792e5d8ee72c654a34c899eea5848973dcc71098fa1efb38d0e3dc7338c7f0fb47952499214687f4cb4c4c9b67b9c6779f6c711324d21699de975c84fade778ef7db1c8c9f6a4aec974d92349ca093f2d27a89c75d70b22e85a1e4cd0b2acb37b98e5f87d95e932ccbb29dde3bc90c4cfb42dc6f9) (br 76 (br 216 (k 7 19 0x1414a5192333d4d449e7a8c98e869f68ba265f91377826e268697e8f9f66b22e86a7f731f617966ef20469a46677b90b2fdd71d0fb47cb6c4d194363b712528ea628a90b3b626454ed86d545f9da538fe6389b2e4af719a629dd69f1ee3ddf6598ef89a464250d11a8acc5b675c3c8794f7d93d719294551d216879f7098f8fb45ce37788ea130b4ee32e5) (k 8 17 0xd322e452468d15cf942c5152d65535859f21f6be91b171f6f91df0ba391942d0d1844d45485cf73611b1748d293e494c2f1a83232253474d50771077ca61644df286d54598f73e5a62b2f78987bc2d3b44dde216539697be1c539ee95515f675c7420ca33ddf633d663b47f89a464a50d42446cc5b642dd70f0d37b90b3dcf9718eb358fe53a7c1de9ea8cb926c9331cf78590f91893c2cf971851a3e9ec2da624f1f4ddb64f5f6e513d7da76859d63ed0d11f94c2cf92167ce6c8ba52859f38d41886a0ee20a526cb985a0c41be6aa22e91d4c678fe53a34571ef0b3e61e1464398e7bc2d132167bacc3de16d321691a269b0954f59e1351526aa9cf5ee53bec5397eeb8e88ba12939730b26c769c653bad3e03cd9cdb85a12aca1f373ec7ca2e879df550b9858fb84a1f3d0db4f616879ee7dc7c474a5426169dc65cbd9)) (br 66 (br 236 (k 8 15 0x2350b4a4f91c294a164f52d7ca1a8325a869d445513a3dc485aee7cd543ae2eb8a52919da3b571859f29f15327e2e94919484ed5c6167c93191c3cbeada4a67ae528ab4a623f8f92d2a2c25133ee7a4c559615815a5558a8a721675ad50994c742e345655855f56d1b73d27a75b184c5155cd0529aa8a4aab294c485cf4f98790b4c50f424a0afafb3e5ca565454c493a1e75a26859219dcf4614b59e89496ab298aaa75159b4ae3150a7d16f2ccae2b4aab298e894a770f4c5dbb1) (br 226 (k 8 15 0x4a43b94e216e32cccf471477da16b890baaa0c24c571d4a73c89b689529f0f77d9174a5b647d278593149dd691c3c77a3e3bceb34cbf498bf53cb3185ee3ac6068a4aa8c94ad5195384d9a49567c7442cdb38d4e37a124c51f8b9f6e51f248d1d348e10fe53a2b1d22a3d113178cf0f146719a6e51d50213ea70fe53a0d524b53123aa5605132e27cd557216651d1c42cdb51c3c9f688d449966234a526d0642cf7434ea42ceb26d3e4a50d13ef9aa894a2b17184b51eefb8e8fb345173b4b51daa9879173edca7121634cafa38c54f7362bf1a42ee2b18f72fcc748ccf2cc53b6c63bec86a7ed38e885d1d71253553a8a71bcfb7289b4f87bbed232fc2bb6e1e8f) (k 8 15 0x13d1c25262e94d548b9d647dde4f5557d9595061a166938990d98945616331d0ed1d4a73c95268a7c8b93d49e16a5a7636e2649dd64f55545d4947d277da4648e630f14e379f2878ef84877aadf6e51193492d4550d131b2b2a8ac750f0bf38e42c8d557211345531948b6d9595436131d10951c3c52a12e540841c3ce527ced548b2a1aaaa630f27da23521647cb33ec94c2cf916b194363a3143fc753e505994c5c95e486da485ca6aa27aa5a7f73204ef1f7318786f3edca7121650529aa9f23ec59bbc39a466d966f71f6d38e86f424aaa929ebedca3bd3e3ecbf36e1e8f))) (k 8 18 0x1f7595a5154650b1f27b9334b61a85a2a47d3d4c652386338d2f2b6a7a8ca6213b8b96a99a82f736e267585a9a47922aa92e5f6266f733cd13bcfb7c84d4d5651d61b1d0a9869da7c8eb8585aa6651966f72fcd33ae3a9f141898f73bd1d7c8a0c5c752271d7d896a9f2123e9eca5414d569859455a56d4d53d28b0b12342e8af98cd8c487323ca62bc90b4c515436d22171f4f45a9777bc4d154c6535505cc7c8e973198590b7c8b993717455f6e51ee758cf3853542cf92169aaeca97d9733947f2a4bf8b87f15ebb688932eca3768b6ae698d6521153791d667ca56a44e330f))))))))
private theorem closedC2 : ClosedState 0 238 (0x1004000480000000000000000000000, 0x2109c6109421000000000000000000000000) :=
  (br 156 closedC2_1 (br 151 closedC2_2 (br 161 closedC2_3 (br 176 closedC2_4 (br 181 closedC2_5 (br 186 closedC2_6 (br 191 closedC2_7 closedC2_8)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x8000000000001004000404000000000000000000000, 0x10802109c6109421080000000000000000000000) :=
(br 161 (br 123 (k 7 15 0xf92428aa529690f70cec34cb1595da4b4e37cc8c54aaa18e57a27453365feeeb4aca58d54e594929525f24ece32e62a18f455251584894962b3a1f4539499d963317113294ef5d94e14639a1cbb2767b63c2caaa1621c9b2bd3b94a7a81a5a514afcee2adb) (k 8 19 0x938ea5253a7670bbceb12b8a893a468ea9f156394ea3a7e0db2ad4f8ac753b7787692a89cc5551238ad0476c842bd4f8aa8f1d8b9234cc9338612fb4648b9da708b90b15ce65892a458a663a4748b9c2b9665895a4a99093b45e128cc0c8ba124a52745d495052d425de8c853956c72fc932ce0648494c5d2d3bdc6f90eb6d9031fce38ba6e1b6769764b956538be759c73f51d6f2762668e36d039b8db38e7e8f212899d71f1fd8e40c849fc47b1c70956a712a5192e186a32554e9312951929252a345ecea589731e26a514a70df44567a58a27470968f2a753d46339d64bb6ddf0b09113747aec972bdf61871d3b52342dd62b31d1515663a95a3e85cf549455de48d0b39547554939595964685c553d1658ba8e70cc5c70f)) (br 140 (k 6 12 0x1511eeed2c6a897e27b0b40dde699133e4e153ca7cdc4b63ab69c32948d474f5ef650479668bbbe168490b8792b4dd210c78b95f2948cacb131d385ef45) (k 8 18 0x11798c4d213bc23b294b656a4a420e15b6aa72ca411f1794973454f48bb2a2b28515666a7c746162e8eaab2d89bdceb1da709f245e469ea422c5178ebeca88b6cdc2ce563de26bcd14c6d548b9dee5948c38feadc752b4eced9e87dc75f21728bb8cfb9085db6c619b64c9f6244bb8bb8e630f1894dd72cc952aaaf249ce1a49130f789ac6a7a4eb6d5416647a962693b943dce1959915b62745948a2ca6827c9559e8a927b512f2c49524cdc45e5815450a96a8b298e8959cb2966479624a93e5492aa72cf47cb12fb90c2c1da990e171a66a998ae24c53f4df324c68223b792667a4ac99b490f075ba8aaaa90b1d505f290c0c769ee42d1310a29f7996a92f7544ed1598e9f276a273dc2877a9e89adaa4c2c85a1e7ca6270a273d03acde3a89a468bbdcedba88ea5b3744ced4a531a292929dcb09)))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x100000000000001004000404000000000000000000000, 0x80010802109c6109421080000000000000000000000) :=
(br 161 (br 123 (k 6 13 0x1731748d0b524ed2a4ae8b2c5cc4acb0ba29cb192f276a32a4be466616769f33d1134dd23a2a4e8ca7b091218b8ed91a17150bb29c5c94abf109528f6b8b1cdb85909456472d) (k 8 17 0x44c8ea4228f0b6d9a671a0642cbb89a3c759c6819fc81aca9190b48d039bd7c2caa9b4e70cdd21859f281a56bf0e33b58eaf1da759f653a2a71d3c40ce33ac465da4669abeacac7859c231d037c8a4c2cf9425194552b9195f3f28aba9ca564ed908589db217ca92a08bac857b615655154b4ce3a1ca76b6cd33e63236ca7941565b957a7e57d3fb9acafb8aa13171f27d881b6ceb53817eb96dc74909f27dc5d23718a39b64750951e46fb8ac9c6755b514ab8e8ac9531d6da821325ca8a596671d85891c554742e2e4753b4cc8e9c28ba7f99625278991d504264a98ea2a91c2c49b125dc4e5a0bb9d9571d23b0b8184ad674cd2761956132a524e16322acdd533a3c7453e16618eb4122693cec99a4eb9a929dc5c5d9423a94ee184941525f2ef)) (br 140 (k 7 13 0x123545274c444c91385ee5da172d18e9386531cd38b8717790b89a12132ac962791c4917b8f71de2cdee3291ab11ee58d44aa0e484d450b452627508bb4c9728d7e4f94e36d8e29ced14548ecb177b88f77893bdd511d4bb3b62623a93a5af73be12a5) (br 132 (k 6 15 0x24642ceba552476cc5b5474246611d65a4b43aa163aa4e1459d79184ef3dd4f8b9da989c23de460f730c5d233865a1ef371eefb5463b4522ee5) (k 8 18 0x9d8db93a5654a930b3852315393a561a6bf2caaab6e2f31077c2d593865a2172d3c9312655991bec45c3ed17859c3895c87ba94b10b17b85fdaca5859b6b93873254ab21175c952657330b98854acb31266831316598aa27682fe2f31bc931cc848e8aaacc532b4c0c63a4e95a2ef94f4525892a616919da3ec58b95f22b2dcae5895a4a93e5315262e81c8430932ac9521e4992a4564f24693254d1454e545cb1254ab2bce14516f2c4ad2ac91a54894ca1a8a8ab31328a309230b2f2a89e4079a2aa379666162552aaa061b29792c6aa3cae5593a92d515514cd3d10eaaa6e9ebdc28b374c52b858e342df6a8933546269eae5595a44c6ca9eaa2a9428aa94a3ee8b79565692a80f33349d81546cac2a15f31d))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x1004000404000000000000000000000, 0x1080010802109c6109421080000000000000000000000) :=
(br 181
(br 161 (br 135 (k 7 17 0x24685a76a3aaabdde4a944d99186162e347cbb91a2f5928a72871c756d39555ac8e13b6921c72342d1d5c953211866397e818bf30e42a4be4acad25ca16a49f2ae8ac9f31db290b1fc930b98eb8d33429595a549264f94a85cb8d4a1d70b30ce157d4d44d23a29cb310ed91b12a392338e2e85828ea3795155548449d8631c75bbd91918bb8bd663b1511348e8a619d67d93347e3a98c242ecaf44def19) (br 123 (k 8 18 0x464ed113594b176cec11abb84a428c9db2309389a3291be4bca922c572549652f7531142ecbf34ef6254a52eb843ee8ab1a42af49c22d7e63a3f1351e524a5497c8699dab949d298a9158496511326d4f4fda65994e5792b5dd14e58cc5c24f1928a595c2938e1c4963298b858ced5351c939629dca62a4b606db07da5b294851917e77ae68a1f68ba3c4391eb33bcc5846bbac64ae9ebf708479debb136479f677b1c4a4be6fcf9c5ac6a7afe1226e96afc9b1de5fb1e270b) (k 8 23 0x267796263e5f8ab9f8a72c64f1d23e9db84ed242958ba2a42e5634c4ed30dc675b1c9712e4b58ea79fa9e2cac74a5239b859541968b92a67aeb17ee1199a894ba0c75298fc2c8ea5258dc61895a68aba9cb3147d1d81c5c49d1f23f174ec5fa3f0b6d9871911f758c781c4c4751751d13638afcddd71508bb1e0685889b1c971dabf75c24063cfd035fc5dc689986f90769f29da3d4757d6749c5dd3c5153185a133f6388aa133753c59d1340dda53c9d5e23c37b1ca72acdb2f681a7ee334c456525c8bb36ece2e729bea76af8bbec505891c261a2729858a5a17298b895a6f1d2b294c8d1729294c2e2a45df245cc34ecf907f238baa7c2ce11565195e69a4ca59173e52a47d8951aee1228e55c7484a2693cec95a668fc2e06ef))) (br 140 (k 7 14 0x59d3127e93a629da47511ee87bb496de52934a332d0a62bcdee5aae8f71a66dc9cef51931262e1c6896bdc7b9da9ea1522b493749d3b5e53187d9443d7623a91c0d4e22e9faa2d33be161df0b34e522d290ab3172f31d385232f21a699426a290c2def45) (br 132 (k 7 11 0x685331a3292827ca2694cf4ed131bc8d33dceaa893744d319e9173bd7676dd453d1350b826892d654fbbca921a7172177543cfb98a9447523159bcc5d8d3b66e4dd2d48df63b62645d0f98d143bd17858ef2bd76e5) (br 129 (k 6 14 0x93aa276a9533315c541085c9d2345c91a1e9998a8277de53d04ccf44ccc6f25e54554c752112745e621517ba8e93c750b9ea8296a42f92aa90a6693a5687a2f69) (br 135 (k 7 14 0x57cbf71a4e595491d6165db6ce11c7234ec479675e50a4c489a62852c698d76ca53c675f650cad135e46d9f6aea2f31a2898ad2851d44c732b1ad255aa854abe7ba4e58b6d0b72ca4b6a62f9332b4b02a8a62ca9292e4f9565695450a1f2acaa2b494a851293149d231633b4feea3ed595474a4dd13a2c7495a8a024df6899c4a194ab345ceaaaa4a6321) (k 8 16 0x12d127386522e670ca65653ceba494577c2c49cc79495b14f56e8b298bbecc09c33d0b394f58ea695c9c6d8c72448738d7f1785cc45b652a0a7a49e62f927ea79457b93d93975515551db315262f2116d34d273bdf618542aaa4ae8a4dd4596ca49925a4c6f2a92cab902f268e165aaa8ab295c66ea7a6399858ef7cc74769627798e0ab52adb29244acd14b91459497254c842a2854b54594ae2549725d56dacc74596525cab2e115594972ed7b85f8bf59d37638c72ccbf7b8c777ca43865276aa49babea7a4e8b9ee77ae61626690966f749cc730cfb3bdf313))))))
(br 186
(br 161 (br 132 (k 7 15 0x9da571d44d1f38444e3f17256a723aa0a271512eb791d47d2b8787351c8eae39163a970b23a9da1629d173230b3b58f0313743c87dec4f52da3a1f918eab270885c7dda172c743e46eb0c7899d62ec8ac5dded31374ed0b44d1577a9e5791d4ae1e4564efb2464b52748df24552385891d155d49d4d4562ef7) (br 138 (k 7 13 0x131aca3b173b445eb2a4c8c919598ebacac8eb2ee3a5654f4762eef0adb0d3b24ca39dedb2ae3a24e9fa5698a77595962e4ad17769791534148445ef35991bec2a5798e8db62662cca424dd4f246ef45e8248d65a49db0b1b62935944e468595924e57d24acc862ef7) (br 150 (k 6 13 0x11f2c5724c9531d3848fbe41464bae4a95e4f9525de6457e5e599624f92a43ad243fa658e7bc2c47cef2a6165d9ef13) (k 8 19 0xb92da68861645b532299c4d45812a47593f819f628f234ecab85de5990fb45d374fd1f14f4fdc63ad4f77c8e1e89d64ceaba1c685a8eb6c755d145d0bb6f2ccb1256d172c4b93b445dc676d1d1f44cf7acad228aed555532123e47d173de1648d1742cc73dcb987d242077962559a8a96153039390b3ed135a517564a990d040eb8798e93c74d33ee422a31d42e06a6aca42c51e071d44cf723abe9db0f5c8bc9f71d44d522a3795c53240d3f49d0f1b721ccad33d12347e1e899c68181c25ce45793ad74e54756953458a56aed5642186b95b4e10c32fcc748d21879c681c767aa0a92f92063e52313b8e9f291c3d763ecdb24f478b8685f27dc5c5668eaf949919c22662f0f71829c99718a7759f64bc3d3721e5068e9fb1c5268a9fc5e1731)))) (br 132 (k 7 15 0xeb3ecef0bf174a49f66b18e77a0523bc8d33ecef308fb3bcd33ac2c7d889c2dde9322677a4e8ed4491a9e7ca3a226eb42cd38b8fb8791d44ddebb1f6153bc8eb1d9ba26b6a92f71478598f26e93303478ea26989c33d1139ba8293a7aed) (k 8 18 0x2a443e6e95da49fa5689d6489af35117254c845c952a8a43410b3556174905cd259985a46768f254ad270832ae4a9264adc3c4cbde3a7d8dcb9240b22795c5212648e9db69386062e499546273d256556422063fae2899265e4d148513a3c767aa0a92f921e7d9f21330f44ca91c3033e5c62271da890f45d2643c7cc9d139e88ea2eae97379048a04f259116a7a4e8baa45e54aaa91759d2ba29525ca648193254973990e334cdb93ac6ae8b92a6434928ebebe61645c8ba3b372bcaca927cc3d77310aaa932b1175746d9d69934472308b93acc61626359264d326c4fcef5c9330b7d8fb3dcef2630b7c8bb1ee58a65213e498ae2a981848e167bae4a9566272d)))
(br 191
(br 161 (br 145 (k 6 14 0x49d172167c9a6ef061c54ef425f68cabc2ed0b30d4e9392113facc75c6474f977c3c28b0911e4da162fc4c43e8ae129d763f8bb579214f52d454af7189323da624f1542db6f7) (br 139 (k 7 17 0x1494745cab2a48ed848f720658c7d338c85d9b65f98ef74254963e523b529988b1de5598ed143ee62a4a828ca524c5299f9a61b74549d1f2eca2ca5ef652b290a824cd479892744d311ab529868fb1f4594a12e514d9487da92c7ca68aa09418ee142b28ede5a16341d5727c942a4ac46190a823bc70a2699a4ef73e50b94d54475c61b64aa42c725c61976a3a9cef7d95d8592b4a5ee3de1315) (k 8 18 0xe343d1d411c652903769273b2068caac7da268c81d73da9abf1d4ee1ec311d7d95357d4f4fdc68f9ef2920684a325f9ee87b84425de3be1e8ca0671889a4d5f425eef92262bea3a7f156394e283154edde17e63a3f1d3b6062531540d1f7bb6c758eb5490351abea79371c67ca9e1e226eb38e8e1d6a78f92945455926be94a6da9c36d4e3fe1d77146879d654a1c7596744e6681d1dde30c44dde5726f5f5dc84a1caaa2ab2a1e5963e9be842944344cab30ce64f6ca43f238f14a5590e43d15c88e4849094654a5d23e77df48fbb4174479fabe8fb6caa8ba4555d4b4e5b2d1d8e17663c4c26729aab0ae1425ef0b))) (br 114 (k 6 13 0x5e6a2a4c2d170b187a467b91324ea58b91349e1729252f95053d0f7858a7879298bc845dcc44a6168ba4709) (br 170 (k 7 12 0x4c57926285a924c527818614c53d526424853d22f29b4931384f948702850b4ca50a3d1031f28598a829e88992785a9531226e194e34b4a429ea93a50f78ba4e42d318ea421598bbdd3b3430b89a072d) (br 162 (k 7 14 0x4ae530f4b5214dd31047a62db4ee1f190db30d2394a428c890972c4ab3173b5ee98c4c24edb949298ba469da82969292e642253178e8f73b491aee26fb2f2264a998a422ecb11278b9c291bdc3de3b518c9193b6d30317699aa29492345dee4c5db09) (br 178 (k 8 17 0x2933150529262a0a52466a21c3294c4b93e4edc093d52519b4a1454633a52324671e4674245d19a3a464c5292ecb443e625cd7443d27605512352d98ada2466d9e4a92363a70931525194b5292526134436d4e949ee465da7942894ae9315b51d4c91a17e6da9c48e167f232f738ced428d496b4aae91a1a654c748cdb5311b676a32e1184d1232b9429145458122698a2f5d26e8bcb6521ef2d2635d4a6f245d1d5cad22272d49c93a770343c43eba93a5b318c887cc519a4a942c664627290d647c654a9e9233e4fb3acdb989314f5195c8a8b02b4a1489a628ccb63a75) (k 8 17 0x2b2a491743cfb84933315043aa4645d0bbcb22a49c2a8cb44b6f2ae8dc9330ba88b9bdd0f76c6490a122169dd443593b47bb63248693a508f34aed545798ca3aa0ed529063a04a11847103a791493c9c268932252925594a82eab4a2132968485a075196831e525ccb5a58e8879f67c8fb918a985a2e84ca5412133d10994aa32d12d43d81426526967b1d4294925a7792d4a6569ea0767257c16742951d94a12fb284eb85))))))
(br 196
(br 161 (br 123 (k 7 12 0x84be44251970ca4ed069d64ed93a427c9455963222657d14aab865225345456131704397d0f3bc72a3d7653876b8448a2b09294b95f895a3290a957d3b5470fc849ed8f0b0af5268a4ed374a62a24e76c563e454a590a5a2cb178ca0623cef2434f2e616db) (k 8 18 0x47c6397ee327ebb6d92655abe9dc7451e6290c5c8ea268bad298a428cb848ba42ed0eb6d9563aca728c9759c819c3371d7475f8db17e72b8e2e3b51f45c8fa2e3b5179b91c23e44819d65d14a769cd8e11dbcaba549332d50549454396964ba7e63ca5df0b11f2c6a5a4f17778ef709da51515394aea82a6a949fa4d4785876e1545396062a28aab2a3c74e13b5d70914f4fced1311967ea3c2d8e1c68a90376929385099dc9d5e04ce3d1e5567e38d473b69ec711e66d559fa9c4a576539217685d1ce2aaf8b836c938ea2f151c281a2ea718e9f92e539270b1598ea2630caf949c28baecb177bec90a3a30aaa9dac748606216c7243177d90977be4155acc9c95d253f4de2e9da160e32ed3f8babf598e9f210b1d23b15295453966251549295a53948aaa4f99088ea2f453953184a330f)) (br 81 (k 8 18 0x10998a3290c2ce150498a82ed475b54a470a16b690b96a12252855e5a58ee149d90f466621ef1953cfb44e5a6056d385314651363e524dcfb4c54f44c4c5f65a69ebc92961a14c8e963b652125c8c20c9224c4e146451344b9184911e83a4a4ba424612766d8e41eca4ed4287d8de619b6769e44d14461384d132268a628ca144a1721ac92712a44d1445d2c45ca1261284949b68d228465094868e4654a49c2c85ca4879f681b6ced32d143e50aa094b49d1d42e521f70b44e5b55089ca509859b6e5) (br 71 (k 7 12 0x11345d491c2a299189889d162f29252f912d5b54f7d9793466e2e54189c74a2a9e899cb091273b52daa95122f272272db28115b638e2717a28bb5452972cc476a523856d4c4b90a291276949daa5172989d6ca1b677c2d0943c85c0c589ee94e3c94cfd5da2c640489544558c6531a29cb21) (br 61 (br 201 (k 6 14 0x1133e50930a42519a292d526ca72acc207459ba937929e89a6e9da825c9f296a4284bec878c5c9d3743e8a21edb44eca72cc43aa8493a2681a828ea5b55) (br 231 (k 7 17 0x464a7ae6ada6e4a509b6a32bc937359423b47f4a50f38e634512dc8a32a4e9445d13949f28ea138516650a636529298b9445d0b96a828ed5484a3242ca726294a12ed2c435bde8a46549d2887a168bca4f91431d22709c2894acca130643e2731b292b52531729132628ec3eaba7) (k 8 20 0x109464ed0ba389220a4413089a5e484acc84becaa245191044d1743c9225895255129315e51922887cc5791acfb32d148ca93a52527ca128ee14509d43ecca1a9034654a3ad9498a92e525a8ed547da06848aaafe26a7872cc53b878aabed2b525ee5252b3edde12959d15954c4758cec48c87924461134410f22884a1495265114469568a3b4b1ca9375270a3a931466caaa90b425ca670f9425372e5f61e56651565396620f329aaa14849da8c884a6e8cacd791dafb2849ba1f31a29195274a4a4f934b1d4b70a262650d496a3294a96ca1ad3116225154ea4ad31525ca43d1daa94f4ad6d25b79283555241d616539c676cc4a2b2a768eb19d884689f204f254994150d454a52329547513220a320f4651d45d1041d3c972a5262a4b9487d54ce5e4484f27ca125cbec3b68a71aca72cc43cacc52cf73091394d550ba7))) (k 8 16 0x1134acbf1ef37232a494a46549b29cab325a514752966ea4de4a2a7e9ba76a0a1296a42fb21eb29ca5962e9bcc44b88ea9475594e563a84215a58e9699491396d5484a3223b2b4dc90cc519a291965549d29294b4a7c270a277193ed4917f31b292140d0b425ca475292528ec3eaa22e93c2cf73e48bcc436e167b9f31d2627c9318ec0c52d2b42e527c8f7695458ec3c4a4a9a29caa4a63211ee7da63092cebc9669890b252b34c68b19d391969496e14b6a12486628ca6ea7d1481a1285b944ee32a4a636521f552167d9f29890b3dcf98e91d81895a97294c61e395494c6423ed318486b4c42bd6623a63458ce9f9e46448662a7a6e8cd15a526e95a938520685a12e52627dd944761f55129859f67c9179890b3e63a4c60630aa2ca51d878e5525319093184885d9459d15318ce9f7667)))))
(br 201
(br 161 (br 123 (k 6 10 0x729c3172769fc2cac972a693d7291349eab2124693a3e89cb485a5a36d0b48eca45dcb192169692d4f70b0927644e4685a2e84a5248c90c5eb315) (k 8 17 0x45a66a093b4c89354a331d29c77b844cd4739662a0a3a90c5ced04767eafb1c9f97f1718e89c7db618729e7ea3b1cbf61a6e2ba7694ec74dd4727e486071747dc617e89a6ec729c96a3b1f75868a66b92a57952499a2e899c29dca4949725493268a2f1d455df0b08baec9329ce177a46102bb1d45d24d47858c2b1c85bbce581885a471f23aef75c24475218b894c4d17425de30aaab1e06f922a81891aa69da1643cdd6757d4f13185a12456273f63891a772757d4f4fd5e0a963a4e4ba3c2eced63d3ca6a8a90a2b3f0a2a7ebb9498e4a54e8a9314a5daaf8b9294cd2d36c99a1658c752748c5dc4d0309391a171514549d15949f28ec5ddefb03b5f70b1f717638ed31ce15790b454ed6197e91966394b19caaac8476a1715117ac8b990c75c64fc5dd645e5598ec2491a17157789d90252a131d3b484c2c84c8dd70f)) (br 114 (k 6 10 0x1a64a5de7bc5c949314a6267dbe436e529d9298b894b6e627cc3c8b949909f2083132274594c2ca0a7a4c9f2b4c0c3bcaf5d92645d4f09) (br 170 (k 6 15 0x16d94c2ced3e5414f44a6167ccc4859f32113b7b8994a6167cc747c932bcad30316315eb1b856d66652ac9f2a4885988c353cfb908855a5215274ac68f90f75a652854847b0f) (br 162 (k 7 14 0x95ca5214c443e629494743ef27791d9bc2c36d3f5d94e4fc8bbbe1645da7191292bb1985c4c7690f22f2b1db4f4c513948539db293c90f4754b44d322628ec3ef24b521ac94f4ded2fb2464c62e87a3a42c22ac468d4632b4c0c29717385235d94148d4e22f6752cbf8594b2fcc238523a8a521de87aee2643ddb09) (k 8 18 0x21681a128ba1f3150476af2a88edaec6442d23bc9518ca932d1513b6323431984a42c6a5a48693a508f2cd798c92384a3aa0ed5290478b342c3cfb1c293a270b11352adb1726ea7a270994a829e9097c8b19d70b45c91c2458e531396844e532d6d5a519194ae2a0a125c8c8ca4b95c4c226f5b53ef2858ee1494969465412268b889b6c934663a465c32924e99b02a8cc50ad2894c4c8e9c248c6445c7230cc65a4c6ba25b315b45491b1d3843dced8c86f29ced548c268876cc51d3ca144a4c56d3851d2648d1f2a491d4c468c8e523dd298c9da851a870cb5a55748d1192a63a989c2309a24c5195ca148a4750b5052d14194ae296973130bcc2e5a94c645ca32949f687cc54952844d499488f8ca953d1f294a928ccc498a7a8cae41a7293e4b8ae46120479429134653196c74eb65)))))
(br 161
(br 123 (k 8 24 0x2aa70ae2768937927b990b11d62e8990f76d648b9c36928a859cb492a41cb775942eef695d4c234b154cd321497a28b154eaab2b849b176919b690abd2751cbdada255632dab1af745b2a3f138b86468a22745165a2deca2da5274853fceae7177d8e110c731c28758c29db65fd3c9b18e5fc4d3b85ca493a3e8b889d54e590be485aba5353d47d2948d27b2849f1a59ec654cb195c5c4ae2f230bf0db0ea9c2d0fa28b291394abb1724ef942dcb191f28f9b694a462ba999f6e117e7cae53b8585d97e63c2d2389cb43b48585a2e6152d528a695394c5c2357663c8ca9bb43bc52a5d7653852a47295c4ed638a53b57f0ba2c24b4a92ac88fa57598b927127a4a1290c5e4626cb115e84c5e5251d291b7530bb9d9b691a8ea9919b29ecb17694555549277652126dca61715) (br 135 (k 8 18 0x91af6a3de56504c9733d4dd3361abea3842b8c63d1475bbe4638cbb3ee2f590ca5292a0b1aa94a54d64aabce6453569385592c4a55c91742c48ef28ea9aaca9345294f25153d3b5525255972c846197e63a0690a92f92465e69a475235649928aa9525693e6ca38dcb3105ee4ee33beb256452586a98bfb2b8c2aa47b0cb33ecbbacbbe2e9d8bb12124e2e2e52191b8cad9f65dbbc2a646eb8e8a92e54985891bad0b242fb76c549e91d5668a23b45615d66389dd15f672c2519) (br 125 (k 8 17 0x23c4ed0b2274718684a262ed376f47885cdd03af8a738ced939152eceda78a2a2684a630b9fb1c53a7e76a9e2573b1cb2344c6d9db034264eaf17693a7e6987197676a168f091c85597197676d3c90a2acdaab3f6392752cdbb36aacfd5f53827e46ca4a9cea8298a3a8191db2aeca70ba48c548aaaa5daa6b2bb55f1703ca12948b96da2e758aa6631d4b4fd3325c938593312991c550b40ca5c5d4e2167095f292131d40c6392f134548a9f28ec5d762b3155a4f94a562ef) (br 124 (k 5 7 0xc724298c5d1d27689a3a8ba12ef11d4857e2168bd95855558f03) (br 132 (k 7 18 0xed57c5c9731c51e5651e3e52c5257693a9767284a6aba758ba7670bbc4f52a1a90a3a9418a9ca04eef2a89e4a1949c3452e6a8b029dd355d52541528bb28d264568f0b18e0a58ea570b4ed47779cb032762954723b158590b6192b44dda475c252d1331e46eb) (k 8 17 0x1316dabe9d8a0c9cef31d724ed320a0c7d4edb4ec7f24d522aac294ab90aab6d4e3f926a92673227aa29a71f51c69c9c53b1e331d0b4d954598979665692a642514a2c754d8cc5c45cef5c917486f2b4a32e1242ed0a49332d475d61d68712d54a9ca327e971d74711d759b681cdd7e0edb7889e3e66afb6c89afc61aba7689929cbcb0d5d3b45fa27871db536dcfc5f854c75214c5499fbad03132539db1f1320c51e3acfe2cabf1c68f0da3e454ba91d1d8e113469ca0ba3ab1d72db2c681b8e2e0c32d53cd145c246795463a8fa2f7925b41264a915199a6e5c5815e4992a65a9ea83992f21b6b92a6831522a9dd2414663b0d1721e8a21cc78e917899334fdc29dca5df0b))))))
(br 81
(br 114 (k 4 7 0x514a594a130b1eef9206db) (br 170 (k 6 14 0x26252c2d211a185c4c29693ada98c2e527ca5a25b292d2c0a630f564f98e9313ecf990885a83292e5591f6a0be62681a1498a1e81a421f22953185ca50a3d) (br 162 (k 8 15 0x42c68a12424723dbdce30736508268931465131eca4ed18461936708791c88c8e6ca42569308741f6a72ec30bdce32c63a948871ee9321f2323a90a3284d1e1611657c3cf73ed036d8899f7294c5097699442cdb3b4f2589521095654e769e4a9244d1428941ac4914459548848e572589795a4b92c4c22e8ca4c52d4851d2a494c2d031a319388ef25cc7509141f647ca4b94853187895af298ca48ea42b985a064c61224c499a3292ee32a5) (k 8 16 0x103c6a1e7c91396cc47ca32b95b41e48196a1f1d226ac87dc3dc23861643ca0af3818e895c2d1396887a4ebec2d233b6124c53d4a4859f67cc747cad303252b49f29e922a48f998c3cbc9eea79a276c66ca1c2acca50946521da8a8c75093b5194874a474ed2d2a493d8c9f276d972a852b2848c2425723887ca928ccc4b9113949794c572b49f28c8538d719d288c9e44b1db29d43ec47c3e525ca92a0a06524ed84929424b926f798e8779f67bca431ab1c2d0f386531340d1913785a62bca068ccb41e50f94a32b49731db28a0d95214776a525091da9dc6438612a48e18ccb72a4b48597676c65092ca71d274aa5))))
(br 71 (br 211 (k 8 16 0x2330b27c8cd44509d498bb48ca1290a5aa4e952912d409224a5414f50921671879646531d42e1498a822167a3849196a524b47b94e3f9c6858e85c9da68a14992848a2629d8ee93c65795a442ae54910250ca54a10b1d142a5232b93ad9427e9dd9e32bcae649eb62c496a5291a4f197791934e9e48d1749d4121658c7489a2e93cb66e24284d6d3753df62fd3749d0f98d1498a4e4f6420856da8e52b4a2ac2cf98e941485312427b9db291ee77be626242cea15a533b8d1fced252908f61f551de2c62e42517949176d9294f489c252185849c2d033ddf2e5) (br 231 (k 8 16 0x27d5114275262ed13b8ca12464fb4ce4296a93a54a432932409222950921289cb4858ea718a994c750b8515d4b662b692d8e8165523cc743f9c676a449eae43e5c669cc50a1525ca14b1264a12292d215312167cae4ea2928cc2c94c4c8ea630f0a78ca8298a3b0352d9413e5284ada0d194a425ca135b213795b5f60b194a8284c4e9e10bbc9631d4b66e4a43bcd30d9070b0aa32ac63218e9397e41c2c571fd0f1b6a7252e398d1436e1e7ba12a0a062269b94b294853140d098b8e33ddf24a5493e53d27b0948494a5a90e848385b9493a829ea62908fb3dc2ac2e3a26250ca4992e47b9c276d6490be6264a471cc438d0ad2c761e0ea76be4995e60755) (k 8 20 0xaecc56d25a99ad31d2628e9d444e5a1733d645295e63a5a49dc654923a5ccf5411c248cb48eca49ecc6ca8507da63290e5513b4f22e89baed62508e33b4b1488c8ab2bca3279144d1384a9234b11867090e81328989e45d1f659384b1162a11da58a442a4974c9621dcacc9cfb3c9944a21698d4498d952938c98bb50a2e4b1164469445895484a625d1525899454972852848b4510b7b93e778853b45d116278b63f86242a042ea643fa858e1d52e0920c8ba18a6455214753855e1ac7f3b4e348a9494af298969525795048ea4f3d27b2121e90ad32942885484accf549d29214a71a4a4f9505211e931252acc4d0396d5481a1214b294c5214262e227094b521858fb4250b43d033ddf2e5))) (br 61 (br 231 (k 8 16 0x2b331525412927bc251925a90a33a54a44cd815bd4b5752d7d9134f4d659943850ef5988e958d6485293b5f650890a9c7f212ed98d14575451aef224f194a53d5994249d1d4651740cf944d3d98d944ad375e652a4a829e91790a1298b94a59ee938f7908f98e8f93dcef89870ca53d4c440b3a3fc74ed87d542655998a8296a3248519d2b6a948958ed9ebed79256a487942acca1c2889a3295acc9bae6a7bec4ee32359c64b5f779284425da3fa1e5e5c731a289ea630b1dea39ef133e4bca6303b29295e5311f298a52852d2a4e9494e34908aa3e50b428f481a172daa889a1729524f95053d22f2142417f0f485133e50371cc5cbbb) (br 211 (k 8 19 0x3b4b1004bc984a92f253df698954949c2588c232931469524c942250c276942452f2b696d89a928c887d1662a51d44b51d32931524b9528eb6525689adaa4a7a45e4284a62e5113529c298a4242e5a252549563b5526270ada5c92d8e91d2e4ea2b3314856952412a5a2a9332926309464b9528259e44d1c4b4972612325c97442519598efbc90f989f6550f28c93211a79162912a894465669595143e62359f6651720c5325494245a2877c2cf93ed132929ea43a543d8d2424b4aa3daa87babc9f57c859f290a130f2fcef728ac484a9468ba052992048d3284f9e4a12444a0a86a244aa2e4ea1f6309e5190ca40a64b95290342d09728f73e5211f31d07a76c3eaa6706dcdd492533d4648c9aef21e4f9424b97d890d14e3594e598891344795985f93eb7a9e77c2cfb12194c4c9494990a62ce87a3dcff0f3e6aa85) (br 66 (k 6 10 0x424f938c1ae33791727c8b96766e425659e8f7898ed42e9efb121a2aca72cc4688f2b3089ae4f71e4c29e8a934479949f355) (k 8 19 0xed3c96930952233791aca7bed312a8b118465234a9264a11294f44d6d4c519528689328eca4a11346122d14465da58a7b956147511332931524b9528eb650511e4916952d2a87b9558d3ad5442d096397e177313ed2b8b9ee77b9496af28c9da3b519d2a522a4b118437a3458a444652b5cd664a6627d8fbbc9943c9224c942252b6b6af22e50998a6e8ca943b662bc94245a287dc4d37256a49092e626a5c286b284ea234a115e44d7e7799435252bcad2a4a325ca9475b2879694b926294a5a528c2385225517296b1a75aa8f727c7babc94a6284c3cbf3bdca2b0ed4674a07a209726113414859189513c952651328c8ca2511a54942450634894a55a292b5253dc28ea1de7b9f24f5f6650d498a9281a325ca9475b2855aa8f940d0b425ca67)))) (k 7 16 0x70ca6570b0c79492985a82fb3e53d22f311f69ea632307cd54e551617210ef7d952133792a44b54a6dca6167cc748b9454c52725ce12a44dabe524c4ed9e8f77c8536747f0f43fb94a53b5459083dca6850a6529547f5163b0f26e95a7a5e4e598952475f2b4a430310ea59ee5fa9ea48bf98a7b092f27686b2cf4a2fd173bd273dcb3a630fb290f1de53a565f964b48ee93acc859ac94cc68b19))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_4 : ClosedState 0 238 (0x1004000400000000000000000000000, 0x10802109c6109421084000000000000000000000) :=
(br 135
(br 145 (k 6 11 0x8f22695936c729caf2cc26e7652a4e1528d42e628eb3cc30619730b56e7aa7ae6688f995bbc29cf233a12959163b468a131d30d5e42576eb) (br 133 (k 8 18 0xc790e68a9e1c3492a4f92e6569a8f918e61ae67b214ccc4952b4a922cf454f5f22babad353d2d45c9f23e69b454d643311534ee8a98a7b094dc9e859d2bc4b72cca64790f2b9988aecc4edbc876de569664a3a6ab99092b4f537a88b1b0ab493b4c4b91ccf7bacd4856b499d96931504249bd394f2ba8ebf23ca72cc84aedee18e53cc4b92629bb85c69d98654445aa24dcc453b0c68ced9f19276a79d67c8ef84c7c5cb128c93b296122a4b946509488cf25c9a9c249b1d57218a6ccc63d657789968a065d66b31485094668f1d) (k 7 18 0x4742d6e32ecfb0acbacfb7196663976848fe8ca1e3b4707d9d7274d68eed1134ad033ed26f912b4d4e12bcbf7ba3a3e51d7d8e175cec9da3a1633d315150a6b8d1d3b4d4e12a257bb5f6998a6a132b1f6c59d6425771d3848ea933577b0c484909ca9b136a76194b4ec9b14b21922a3b8c4db0cbb8e8a3b0cb338cbb4ce6a28e9d9f32714e4db0ddacf)))
(br 123
(br 114 (k 5 12 0x599de47c2cfb4ed1f40d1514f4ee16b906dced4f8aa06af2465997631e1713) (br 93 (k 6 17 0x44c226b33ece326d0e3b52336cde63d7cafa9c2cca7af8fc81a1289dfc9d8fb29e1638db74f10b8990324d23212dbbfa9e8f0db8aa1a23cf91bd4789bbc4a52384a271f2164ed4acf) (br 149 (k 7 18 0x33d23246769235ca4e3bcbf3b54f70c54fb0a2a82db4ed474f6522ccbf769f229c6f31c6dabe47091b6a397e212db2fe763b66a679472cccf7cc3467c0c14f1f8ae206eea3a5aa4b847c94760d7776ae2a0a53090631f8d64ba8e16ae57e212bf17f453f851dc2bf28e43a948aae5de0ed2949b849c2bf59884ac649afd8e187d3833a0497bb8ed525092e68ebf21e7614b3b48d9f0b) (k 8 18 0x4ec9da6a90a52db0b95f94f779b70b33c8ca468aa1657cef2fe122fc779c65f86c3be166d8de918d56d708ed3e5235c863a3c7f3bc53d3b424a547abe3f92977b6caf13b44e163d9a6bf33ce33a93744d234d45c8eb4d21285264b34723289a468f88cb6cbe9da6da6b0b1df2333c5e232db24d231355fc2ccf258cf48d193390b2171944d2318a436eb2117e679db1521735a392148d194253324690a669ad1f6e4850919f1944d231a64d5de718f949d7e2bd9f47cd91f4849da6689a170d2471924625a9dafcdb31e167699f47c68ed3e52317e778c789a9f0b33efe434f91c27ccdd33424769f286c9c23e171944d1fb190b1da85c5471a0689a5b1f48489a3ef94d6aa91))))
(br 103 (k 8 19 0x11d087a58ceb0367b191d99963cb84752b33d9eee095b3b0f634cd2e4754e2471d23b310aeaa38763cee6e4749d949c7b0c9da3a61d3eae53d5d1b6919233592f1d4ee3f0b054c9e3a919452534f24731123bcb12545234c896d9cdb94c76161224aa8a8ec2d278abbc8fa16f903392e63d3c3a8a71f499344f277965a89351d4ce45a1c2a519a7cec5398e338a794f4726b313bd412d50e5f159a79de730e5a7a824c8c268916918e838c7455c98a1c9731e3a4761676d3c31c878ea3e86a6aef08731c978e91d9d9db4752848b328c9194854a66551ac89151c976dc7496bb451e3af99385e4d13c89de1d9b0cd7357d4b4c858cb5452e72752e331d3b55f03) (br 119 (br 129 (k 6 14 0x1c63f9627d8e34acaf3ecbb2fd271d0bb2c443b8e3aab23b35059d6fc7b4252a8f2d28f332ea9996b314d63a29e3996b752a3912c53d958e33453d52e3f0b) (br 133 (k 8 17 0xfe27b6eb7bac8ed8c8f1d699a962bf1d20c1d63a58dab8aade958c399d1d7e57d4738d1e671611873d344e31fceb33d5c48ec21385e2085d9fda2718eb5bd4b5fcdc8e8c3d1e5a9aa568f859a52e11f4e323a9aa5295b0c619c67353eae11a3991ec355d7612cb917ec31ce66424b9a593109996a629ac749ec7d2948dd6a718fc384557e55d8ce5b39760bf1954fc7d9dd6b787584ebb14f259d6db102b3aba3e9b8b5afa4987d52aecb1afc969cab3256dbaf88487d20d4abb27aa78a595b6c25ade6dacc75afeee9717e5588ea3e919945317270a133d4ac49b8ce6176534f47d2fc4692a7b212ab264be194ab13248cf4bf898530bc8ea269199529246478e2245733d1432b61b1c515518ea8e4b6aa23a8fa57091c6431e44199c97b194515763b78650bf2b4f4e36391f29e719a29120e9687) (k 7 14 0x4ad370c78ea5672c8d334a42e4a95663aa3a8294a46db13338e4e282a4a2a96d1ca2c76470d1338ea471f0932ed332665fc363a949c31324e4a53349e2691a3e95be495a3a3ed134981fe56759767da4f1d5588a855d1d5795c752744d862ac95b0e52256c32574721cab70855d4f958878f9414543f92aa793c748e915939f699a565dca5b709))) (k 8 19 0x555134a4a595294a131d75a670b40c8a87ca52c336e6e51e6610eaf887478ed57d1e0640cd338cdb2bcbf9581d4872ed1e23a989d5b69b5851940ce31c657c974dcfb38d1f4713ba3a064dafe161f6bdd1c51df76f1bcaf34e463ecc297643a8eb0a7b0b2bcbf34e2611e7694f0334c5395e769f6db48d1326694a42e3a7b1c4746d98686a46af28e870e363a3d097d91d4eced10e62956c7147578fe58b6e0640e264b9d6131578a795f1d3b606db2cc6d8dba9b8c8ea2a7dbacc31d723538ab30d7f271569a9da21e162ad354a53b12b57c8c4b509484a88feb322e8e238b353818f1e59a06bf4b90e559035dc2dd624d1540ca3c2c9d91d4ee16c7093d1cab4ee3a8aa52af7190945484c2c95a9e469a21da872ce1208b1d4d60651468bac2152396a8f1d85a9c8e8a3c7429819038caba8a88ec0e12af6d8e336da71f)))))
private theorem closedC3 : ClosedState 0 238 (0x1004000400000000000000000000000, 0x10802109c6109421080000000000000000000000) :=
  (br 86 (br 171 closedC3_1 (br 176 closedC3_2 closedC3_3)) closedC3_4)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,false),(133,false),(103,false)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,false),(156,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2.result

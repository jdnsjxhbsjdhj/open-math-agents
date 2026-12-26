import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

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
private theorem closedC1 : ClosedState 0 238 (0x10000005004400000000000000000000000000, 0xc0018000000000000000000000000000) :=
(br 137
(br 119 (k 8 19 0xd131c22e8a96a42515394b58e23e97a56c75182be7296b1ef631cb72f5d631ca928e662de36930a336862c294b4b6e20f251d553d90817caf21d32590b23c883431a44eeaa711f57e548a328e4f8fabf688c334c61a7d6622ceb29ea35ba745488b1d49d2b49326ca322ea15b89c952a3adda216e9328c45a82928d254aad8e4c86131da62647924a7d16e8bd0c5295a5ed557ef70a32a461b1d5a3dceb418c39ef332869dcb63a95c2c46c1bd424ece49f51d6e13a63ce44b1d47ba371d4ac9f559b66985194247a3ec75684ae9699a8c8b14ac706f36ee25292d22b0a36b4d86891175049957966999523dcaf28c9d52d5711692c6d6e2ae90a757eb1) (br 149 (k 6 11 0x36c44b4c69a332f42c5ed5e31cc33ad3eafa5f070aaaecbd2ccc775a16619b71710b26ccb34cde34ccb278a7aeccbc7afe26c632a4aab4d3e12154aeca31f49b32d5ef7) (br 139 (k 8 16 0xb32f490a5abb5bc5152d4455f6312d5dade8b16e5ec9d330b15e91127c754957647845ac4a927447aed6eeb24e9987f5dafc29576b7a66c30a1294a928a88a1293b6d1214a54b6d765fcb74649b80b1c26edb6397f0b07f42ca54458e51d235d92113756d475d93eeb5b97e61c1c5bad217659d149d36ec64b58e2825eb1ca1a16bb30e96112c793bec26d8e4e9626897a11f5ba16c7274bd2c5562dc9916e3ba6cb1578ab27c9b5f94d52cd0a9a91d154704dab4c73ed6e4854aa3d0ca2c9576f7) (br 144 (k 8 21 0x28a711a44eaa4b118e2ddeea114228450b4ca91632722893404bd1a485274b12846396e5fe8c524dc91c1d27d8955604aada559ca8d3162bf2cceb36c49b1f0e8b14f9eaaac2858e168a116a1b89842adee6da0e69854adcbf31d17791433891a4da4e8e9f4148b230a8ea7a3ee045697b555a4e3410bb2f5ee5f996639d612a50bdceb36e8a2ee5a8eb4463a4e32cc74edee83a5b330bf17ac7699961a6c72fdb6c3) (br 109 (k 8 17 0x4bd193b92f3390e2a71fa3a6eaf09d0ceb157c9c272892729d6986d55636495d61254248f57d5c226724257babb4c68c6e3e4e4a2aaead51c7ddee4e4b469d5ceb9badc08d5734cb68e3411672856e5d8791c52d56e8c7deb52a126a11c57a42533494fb5489ccbc2b51285c9f322b411967ab9a6a0a5410e8942d5a5b9766d0fb508e2bd1f6a9c78791c4568f238a54bd0e20ea9493aa70a4e52d3325e9a6a0cbd5753c9695227e673721727bd81290aa515ea2aae96a84a2ad2aba5aa9b8b1c2648ddeda36b52a34d7a2eda231d3313a3fc9f322673751f1e4e4af514bb31c4ccb79ba4f7bc28af22cd32ed3731ee2bf) (k 8 19 0x4f90e791844511f28f452c6a3db4accb4e2951f4404e28528a1e449155ad56a357111a4a89328caf3c8c2bd12d4aae2a509b3897a693322dd6b51d11c28379b461b89474448a2ac9f28c43ab4bb4a842dc4b4a5a9552a248598697846ada591a4698fe85916e24cd4f30cfb5e8fb41d2aa1044ab4bb51e12a7a4a5adf6a9057d9c7d0934fa1680976c78390b26c549364f93abb2f45dabca5976a3a7685b1c5b95ecb2868fafc919764f9068ddedee2dd2714747d275ed125da16c70a95ed6e6589d5d97af77d8c742dd6d12c42fc51adc57aec5b99642d76bd27c51c7f27caf32da2a97ba0e41dd6618bd27cc33ad2f47df61d4932ec344a15b93b2de8655d4b54bdd0b2d2c3ac6a593958d4ba38b72a437adf437ba168fbec15a54db4bd5068ab1aae42e4f076396753))))))
(br 131
(br 88
(k 7 14 0x116a0a4abb16e4f89f2553a27cb729d5226b234ad5ecb13ebf09b49cb71fc5b8fe9d4a92e2ecb7548cb4fb5c267172672124277266908fe9f2f5769392b0951e49d1f646bb32d5ecf12b85bbc5d99e0d791a16bb32ca717acf998d71524faed534fd1733cfefb0a950d5e26a939368b2a4af658399269f35d6e45c9f2a576eb)
(br 95
(k 8 20 0x8fa547513e4a9e47d2143689f3ca743ca424a93ea52f435d2a3c90a27d4a5e8c45293a5e8c3b6a4a2f4951bc7d45d253c90463ae28b97b0913a638bb32c8531d3e5697a3912a2555a4294e52924125094a8f2428490e4795689f52944578f22adde8b98e274c74f89f3e90a4cc7d50509217174a97a5909330d5a5b8fa4292145cef4e8ef5297a5398434d6e31cef2754a5e94e6917a4e861ab48351dde6ba2e4fa6414b5551d011969f4e95e6391b50d0b1fd76d1)
(br 144
(br 158 (k 6 13 0x1691765e942451435aed2b88a467abec0ae3b12aab8e54678eba7e1c5497a50de43c942610f224c9d50867977455eb0c2eef2a48c350a9d41) (br 154 (k 6 16 0x3ca744eb4ad1284a90aa9c48b2dda916e591a4919a6a1ccd6475a37916058928e6bafe14268a74bd2a6ab6914254943c2ab34511b2a54371) (k 8 20 0x4aca950c91a8379143c08a9bca56ac9912a6e3c529228aa11e4d0aa6f214fbdaeeabd1c95d1549c8813d3a129c4bd2a48529f910da42e66d20f4a9b8d543c8ea2691b32d0a5497a368791a695a8448cfea9a2e945483cde5a916f996453a2f2c8a744ad28a12a50bad6d41e4a95d9ae80a560eb42a8aa13229d2b4a9aae747796e939a62146d5492b4cd43951d6a186bd246bd0e469581ac4f1046938a74579a6428e5a5186639965d9e45b98ea1024a2cc725d421f4cb2ecaf3caf453d3345ce2ad0bb99a864ce56a9aae341273589e209c4278e4694e8bb3c869b0cc72dd421c479569694cd275494145c69a4695a847934445e8650ab4a9a2e14549a251d2f58d4f4dc77953330b731f5634d9f43aa8a1aa7122fe3baa702153233ae8a1dca7a8b231de54cceb246d43b8a832d)))
(br 123
(k 7 13 0x156a922c4fd524f9deb707f27d52d133c264796993e27d52bd0cf55996a1abc346a29689ad4485a8e5b93ea1cfd2dbd89fc2d0946ed20875495e53b449fab9351e44a91a9f13e8914e57b44a4912ada2aec2dd52688b75694a2766796efb16ecb19ed3256ab848bb50c41bec95b4e3e1572b13626c8f7d94ead0fb3468649aee16c7)
(br 151 (k 8 19 0x95b2cd33bcd133c3c952bd0bd4b8bd69b0c959a63f89347dd6af27695a1649d09514d62e2a12f51f424d114e85aa6b2425274b53fd6846a5b712a4bd49d3f9e8a52b4bd14ea9048539a6a12f44996ea912dc8ab2a50b8d1294448e2ad126858fea92f44a34d2b2946b51250ab4538fea92f475a5669a166593c663ad3b42ccb18685846ab48328b2b699d6659ac823acad24ca495aa51263fa16a9216bd3c8d12bca5292ad2f4ba6346d0f4859d669d152d4f52ac7) (br 158 (k 6 14 0x2acaf458bb348c22ecc72ddf6a094e9512a7913f1e4a7a558e2e34546e566f49d9aa8427ed727d6e4ed5751d1b4fd2b4d5763eca74958ea927e779869905bc2d2349e8a2a5271265394246d14aabd) (br 74 (br 193 (k 6 11 0x3bca8db45ba75d50f4639a66886bd9d6e6d214a4ae2a395f51ea2b4884ccd6355d51ace34d4aa21b49d216ce4dd4916e6d276cb8506db3cd484a3e34cef31ecf2d) (br 200 (k 6 9 0xa7c2d474452328e9faa71f0d1a2a6b2b1a26bd2495863b1857a3673a98fb46d2615afb265096993525b495964767) (br 207 (k 7 15 0x13f4b44fd4525d765696e65a5b0b25b231439fa5709444aba66a3ad24cc7f33cb74ebaa286a78eea4a76a3e344a1e84fdf6bb34cef1175db3cc7368b74296b24cb751e8a06169aaebb35cef176cf2f469b1caf16e9d9a84fadccb31e5b67) (br 214 (k 6 12 0x6d5957152499a124fd69b6d64acb62a4e14b6e942136dacb4a25214d2e34b4acaa4b62acb4b3513f5259daca6ac4ae32d) (k 8 17 0x13f3bc3cd248599d8f8d1ada02d4a93450bd99a7e27e713bcd1a8db428a9faed01859de91cd49aa7e77a932d0bb4388baed3e5591e22eafa569faedae578bb6984f8febb23ca12a4a52bda277895a2ebb49c95abd9e2a64f24c336646592665504368fea0c8cd35b8ab0ef2bd563799e4f9cca0a4c56b4d8e59569525470bb69927455ed9c84a3e919235a68a3beca524ef9691f48c973be6a6d49693a42db451edab88c3db692b4e358531ac0ad234f3634d5796899a0d145496e5a68a919479693b3515a5b949c686bdcd41a293b65b3f2499a5a23e91cd4a1d2553b9896cd52b4ff6a5c4992f480cad4956945a39de1234faeca52a4ab2f48f17691adcaf1765796ed724e99b3cef0ab55d2b398ab49b1c5e9763aac64d6024fd355165677b4ecfbb))))) (k 8 16 0x2ecad135529995255ac715a57bbc27cd75d95e42d8ea91a699ac6aba3e88a7e54d2b84af45d97a5799e77996a991b618658ff3f2bd1b4984caf4a93bda61d6a93bccb2e25e95268c251119f1fac83be37694b5274fd7b55c535359faae96d675a4ac96c2d1147c6b9de658b7445861963fcfcaf46d262a4ef69d9f3e4fd0b4451f0af61aa64fcaf46d26212bd176a93bda767c895123f2d1a634e7ebda4eabd9f0687))))))))
(br 125
(br 141 (k 6 11 0x5d9871747c52e2e3465e27ad18fadc9a8bd916a92762e5ea5608354946b7688b49bd7f0de2fd3d1f28d76f7133378fe9aa7e9194b5bd3f8b8a5c5d2f4d56e2dd3521d3f65986d7) (br 133 (k 8 17 0x1273dca5c5c8bd7c8bd3c5da3a95b3d3f24e45ebe49d17a792b9f884cdd2349c5d9073f4785dadd3f49c972c651b0659b1e3e2c4b31645993a52962bb20d9f6b2bea7a7e4dd5f2573f53c9fa4f1f0c35da56cfb5e9c49d17a79174792b9f893b1e3e14a58aec83678c6a8aaaaf535a6e748babe67a7e45d6f22f5f2c631e573f1464b9634fd532cd8f1f0c35db3ed793137af937478f749d17a789bb1e3e2ed4520d9e2f4d152535a6e24bdad29fa4e27f5310da324f7360c8ba4eb330d8e2dd4f49cf75192b5252d15485a6dfcb7abe9f8a7a7e3791ebb36c56a56c77b85897abb20d1d678b7bdc9ba3cb3b3c54d677bd3d6e57c2ed9e63d2c56cfcab8bd0ca894ea5a6667a9e52e3e2ecad4ae7f1122e36d1f30cb745d5a30d3f2c6572f) (br 132 (k 7 16 0x225455952acc8891a70a529434955212a51a26e2c70cf3c932bd0a3274c32cca52a4bdb3a86a6a5e47d3726f431ee75cbee2d117a47cd749d0e2e8c74a8d732ccf7ba9697cfc1aea91c4d1294919469d5b8a929c7d14ea5639865997adb25e9ca8619f451a3394446b98663d0eda51d594ed374e51150d2f5a71aca8d326c892a70a34c9b166a9444a39ef43aa9515a64b2b) (k 8 17 0x4cd3f1b69e92ba5a669fa242f6964a89cdb555aca7a1fd62cf29d2f0aaa7a896399e31d3f6193d5d962d70b152e6e67a726ba5e91adc6d9d69797b50cbddbd9f2863fd7c2dcc331e86b5d3c958b1295764eb3d2fa58aaa6ab5d3d2f33ca7abebb1436396b15b4349577457b8db14db1ae2a3d2c31d455d95a5e9625399e6dbdd2f9f89fd2d6726b4d4be5a0d7a1a4675adcbd2cc50d12c793c5c9fa964fe4a97955112389425892a5ea6b512569a9b7391a73f88a4f1f092add8e5dabea195251d4b26d2f5365a50e4f1d))))
(br 133
(br 149
(k 7 13 0x19619553b6e7e27ed35accb424d1978d33463ec729e9ba5e4f5854754d9f92f47d4fa29454be12254a32c666cf26636d8f172d6a18a14c4b4d0e7ec79234c6fe083a1aecd12acb12f69e48c4eaecc729451ac4ab67858d154d4f65ef715229cd14cd8e5599e18f512748b4fd336184cd46cf2ad62ef)
(br 93 (k 8 14 0x34c9b32c5e8952f5a2344554fd3159b3ca7099cdca76d996679664fda2bf0c39b93317f3f6587729cb3759371dcb367b1c2a4a55397e345096798e27e88a9c977590969c7cb389a96f8967ca5a58a55f9432cd331cdb636d8623edb2fd8e47dd7172ce23ca3a799653e6e27e6d16c9fe7c52b1c2f5624dd14a34b68648d730d145d8e51d0efe63451cb49aa6345a686f09e9543f5497a4e946d111eaa8faa728717ab837a9c2fd0ccb2fe36f7) (br 128 (k 7 14 0x13f5ea5cbf4dc266bf4bcbc28b17424c34b9169badd1f28c11684af4b351b3c478ee5397e9ba3e1a2a4a6aa514e95142bd67b1c5199e63b2c849379fa9e15ac72f64e2f4db31eae5ad3f56ccb4dd1fc9957427125269a47e36d3) (br 142 (br 166 (k 5 10 0x5ea84b1224592a43bd179bace8c953546869ee3432d5268cb4389122c94214e8badcc732d5285) (br 141 (k 5 12 0xbd0a9126a377a7eb749c51afcc317ef732c345de8bbacd3) (k 8 22 0x1a2a5684b7266a9b6caad2ca5a3ea7d6453932619a33d15129e9bda67e54d555465a47e9615fc3b6755466665a5815e5559885ee058d9edac52e6e27f696369e98a7bd92b2caad29e8a5aa84ded33f49d2d5555152c5ceaa8cccd3d4c6d7cf16d4f67e99955a5a5a5b5954f52d22f55abf147b8c3639534cd46264c369899986c729e2ddee65aa49baa2a7a7a98a96a324e9fb4ed7bb171615b67793d4c52d5667e4dd318bec49eaa62da9eebc99a629ee548fdec8fcb46397e39b58ba28cd31de8b18ed12631730d6e2a4956154ba7119b48d3aaaa253cd1ac95924f691df555449fd3c9fa3f4b16f3beaa8cccca8a9731b5e742acbd2cda261955998f73bd1fb5a2f93054d2e5aa8a7698e24254ad2f58e2ccc73bccb3dd523bd463dc59b1ceb18677a8eaf7f22e54899bbd176385ea8cc7679962ddd743))) (br 86 (k 7 15 0x4d8ee53956c718e8b94abf08b25d6e26d5b1dd1f29d8e598c746ca728d860a72f90e38a5cc75fb6c4ba7e5b93a1463fbdcb7548612a484a24a763966cb0c71df0a31cda4dd1631d2a5488fb6d7a598c72a4b32f4a1266e231cb32fea61867918e89a49711552d51496e6d4d9fb4c14e9d294a35f88b5148b916975b8274f244a8d3f22d86112c329d8eef) (br 65 (k 8 20 0xcf17e18cdba1bdc9fcbc36ccf4b95275c5d1f07f514a1a8ceb25d337786196eefab88d92ea6a86b732cbf7b8bf33ceb34e3e51557267499788b25e5fa66679ee971eea93ae2f550f74be9e3dceba19968f8f734c8f9a6679eea117a75152589964b9a6b723e97a933b22e7ba2eabc525e7b8f75f99645e868f8b733ccb2fc9d3acd330c5f98622d9e759967bf5c7b8cb549d6ab266aba8a75946abb705f9a26196e5ebbc55ddeb3aa996ad96b425178fea4678eb8b9ee8f8a78c3abbbd2f47c6197e67c5c659b6f7aae6c4cdde29ebda92efab9433bcbf7b85f96e61bbd49978ef8f8b7274a93ae2f8d2369f9ee4bd1f16eef518a3458b74cd631635bbdccb549d77f19e5f8eb8b8bf50dee8f8bf30ccf32c659a25fbdceb34eab71) (k 6 11 0x2dc5f9eed11e40c43953956688d125d6ea122434d7e45956284ab8b9a265a645397e2dd962de2eb10c331cd3508dabd)))))))
(br 128 (k 8 19 0x11f0a12c5ae8fadcb2a9b190bb2dcc36bd0c5d9162ecb32fd455792b18659a4653d23a1abc5fccc5bc6c9fa668d8c32cd43579fc52912569ae5f9e446c4aabd6e5fa148d94357a2c2dd2a5e87d2556252aec4d8b1b2e56da58d186865b5499aa75b612a07f5b94a5694f3f286af22d42254f2284a196ead29512db63c5ccf14e5b94f2dca78fb4ca1a622f6669b985959555153927f3b52cab26b2b286d38fa4e3453517ab2a9b094f6465c44594e68d1499933a197669d5417b6b4e516539a33d9085dadaafa6c5092b4cb12a6b4cb749e3a063da52f41a3ebfd0d2b02bc4bb4d0c776da6c95aad5318d1b5215d9565b5795053b234ccbf8b8ab26c2f5464dadccb28647d6edb35cb693647d6e45c9ba1aee36f7) (br 123 (k 8 20 0x992d6459964d8a92f6765592f50ee25db1c2a69bced7699a46d1095294a95b95e50d474ed2f2958e5d9475e91f48d334bf0a555472f452d458faec9fbd8549a25798e5e9331fb8b6c5e8ad4e4d765a46515695dcfc67591b48bdacae22af67164569965d99ed747d7f13669ce46da8e91d0eda5c432ccf6ba3e48e876dc68d75fd1fca88fa5ed317b432a70a136ad3449d143639a257976a9aa832d526794b514e54592cac63aa6589de5e96317f49d5a21ac631d0d470a926c9d25c61a196268a0c50d8e68cadb618e95b6ccf998b1936b7344cf91820d1f4323ebf93620c9b6dd7f51e87232a6a1a4659d25a294347e962a6132b5d97f172671d0ef29d6e4d8b76889b5f857aff2b53cbf5dc6d3d) (br 139 (k 7 17 0x43aed2f1215dc442a4971ae3aa756e2549d28a99aa5764c8bb4ad7a2b48335c4e9125395a595795c5496156d4aaecaaaf622db176888bb5c4d7254bd2b4712145dc25b6bf09d224bb294bd1425ec45b6c307126ca7284850da1e90a952f5b60a74a97a54b6cbf84b1ccf2d6a68b76da5e5c45897a50d544494a6356250d94a5a5e50c946ddb622eb256939d659527ab92e2fcbd8d85b9d6678eb61d5642ef) (k 8 22 0x4fc539515e4fa52e4b1f4bd332dd2329e3e8a12c54e99c9c4fc089bf926a96393e53b6ca352e3e4ac6db1ccb6ba6e998db2f462d2692cae5e5b86da56d791c241479fc257e5ac3ac264e16e3e8bd2ecbf84b6e3e05dc7d2f6da5709698539625092a1c4895c45daa461a642a4a35b95e599765fa5612db6bc6c9397a4ab0a97a7e75a3e9aa4b1919e638db46d3748d2b5e5163e8aa96e85595351549d18e892c54e52c2429aa8490a6aa89c53a4994f551b76d4f452c50d444e9c6aa9ecbc9e9d6a5a7e90c8d8652ca599e58cad1f27b2392bbd1d))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x805004080000000000000000000000000, 0x100c0018400000000000000000000000000) :=
(br 133
(br 138 (k 7 13 0x8116e8b9554ad17ac8a17293734d2bb89414ed454dd27b2a6495a5e4ad2f2c333acafa2c2e51ca8ba6682b12d22833349d2b4bc39b597d408bb5baf45ea2e2d6f74bd59958bd45ec625eb2ad4a72fcc32c428d0ac49892edf47bdac63a93594f858b125d2ddb10ba469c4bf5657729) (br 148 (k 8 20 0xa8a8aabbbd491a33534c97af41ef494bda36345c6452f336667bdfd710bd99a4e63933c98b50bf77ccd4619a61d7b51ccd695155155d864cd69516a60bfb3b443eecec729b4945ec62f4b5145d89c452a1499a8a93a64a4a2f63d48c348cb1d24ef45f3617a4b10aceb123892aa548f1a2aab1aa6a0a6ea7b624ed4154d3753ce2a4877d554f52569428cda6ccc53666b19ee63cb42eb12a6d46fe54451d5c5ab125eb1ee29f077d4d41524a9a93351eeac99b4d99829d8e51d8c5196255bdc5eb4e8a14d528e2c329a66a9ccb2d4a6ac45a9966196389a8caca8869ccc52d4458cb49ad14a8a8a96e24bad885fab266ccd511355299a589a32d26b45a6a7a29a9ad1533544e2bb18eb1932698c72ced118f351a74993927ab813e99255465db465b01) (br 150 (k 8 15 0x41922aa9de1a6c32e501959ca4ce2e4ace545ee248c5ccace545e9a991724caa21ca5dc5c6c93b2b47d51ac82ee2e9593a8fd65c1d6895a828faa359d08ac972851ca5d2672a4ac95bbce5c48bb0bb519ee439732b2fd2745e9aa50494489d346b22dd722249d1e549408bf2dcc313b592e533351469993526b59133711dc819585d584994a92ba49410845d58499946228ca4aa65ca1325266aa08ff33091b1a6661aee2eb1) (k 8 19 0x48d1731d2f1a26388b58cd3a494972a57270b52c64e8bd5c91a2f5d515511495d97a2e280e25a91e5592e549a5aba296b2dc5591e5492e68a396660b17d93268a82aebdc4ca9aac9722e682a4ccc3dd1258ad2a4972565692e69a3dcb153559ced465627d714052b979411414f97a72869b946d5160295a641e6c2aaa56a6d246397aaaa93692e64e3950164ccea9abb31c53499b48cd2fcc72ed2bac972a4ccc72d162e264a0955b48f25cc9c22712b497238d463f3514991a5e1595054999abaa8cad2f5866a19cb92fc116bd2d6930193a3f3d))))
(br 139
(br 129 (k 7 16 0x2e3214053b0bab09b1584e215b535255892a5c59a3893a89c48a68e289b48d728efb556923ed1f24ab0dc4a5d1d722bce509d5797a5c97e7f13a3913a4715e4ea35333525e47ca0a5f5523f71292aba8a97c05479a8bd28f414cc5ccd64343) (br 125 (k 7 11 0x41a46b725a928c1d54d74ae6aa3d2c22a96abeda2529ba56afa1857a0d6f631659ad5c485154b6da4a6864852d52e6a50d353382c6c683253430a0a5b6f90a8b2324d6ebb2b250c58d065dadd3590935a599ac7) (k 8 14 0xb726c96bbd3524d432caa0a6a12cf64a494d0c9b1dea3cd4ba4a5414b50916267a693550545455094a54d38ccc9a9de49aa6a194bbdaae52ccd6384c9366bac666276b12549b159c19634ccf649d2daf266ab4dd772b0b12d4b7162af1fe962354750eae998468ff6d129b69c44ecd735aba4a4e335282a2a5343312cdacaa0890a5b294a99a2529ac8490cb450d14d958adca2a1280a42297454841ad5f6f4ce6a48529a199d772309d9a9ae2f496a949a89d4b66627687213343184ea0d3723cab7793626d7ab15d8b1334cf8cf2109b4d6476f1154b562b38851c5614d6425f99b33459431333ca5b3526a5ab34294aba1a6b216380491f56266a5eb3d16573517a63ac62f6ae8ad0d5ec3)))
(br 145
(br 148 (k 8 16 0x2ed7140499ce4a094692959a29a629b452d5ee34d5fb190284aaf2b136af83f9255dd5c92bdc5d8bb9cccd279aa7c4e5354e89ace471215424e56a10ab52e8428e36d4d495528c49c45a97485675024cc96a6a26afb2d4ba109414d46b896c5632126693a024cca190ec33de7213ea33dc41a8eaf202d3a987da83454e469adb099587118653af299a833990a92bd176a2a1296935236ae146b757ec61679ccd66617a5a96ea321cab938bb50d5f2dd274d52d908bd2d451adc4693abb7bb449989b2ad2b69a4eef) (br 154 (br 92 (k 6 16 0x4e8bbb2d654b15e69cbd3d2669e8e32133492ac41c4f227d9a3f256334bd9ca1e49156699f6530fb34cef30cce5d1033ed1f43a7a668c358a6487adc336724f9768f) (br 164 (k 6 11 0x24f5b60d652745892a52c04939013465b4d06b30d625297a779a2404f36126687aaf253720eb653dd01c4ae339) (br 156 (k 8 17 0x1a211a80b0cf224d649798666dc44e92224d044a9655c54230cf2248840f2b6a74a13444234479aca822d0bb29caf2dec34e84ea02c32bd423bd9a3903c9d43a912808e4a2dc542669145796e2eca72bcb7689442ecaf5096e4a99a5d051a1e96916d16196e13a72a8a712dd5e991f66995d13ab9941aedb4b293a80d65275796d143595d8999f6792848b1dc38b4586a513e46986a0877cccc328b41344d4b835db286194f87362abd044ca82b2aa661d7602bd) (k 8 18 0xd1081b697a7125a80abb4d08d27cb125ac3b892b5c501a090f0db01b084e9629ecacd711661d3acc9ef0f27b7116d2c9a2e5256b8b4c36c06b2203415849eac26892b38a0359e4899a5aa2d6501dc9412c53d0d743ecad089a58a029ed67529910135268a1e72a029908b15d33c521e72ec4c29629ea034d27a4ea0271ac887d64bb406c21df611c642790a5244d13349d578a0b94d7275015b850b949f254ef5896f56d016182c656619762c61e72d65213ce2428989588a7a966886d4ce24368c3b125a4ce745bd5bc4b729ed34abc96e22c4d12744e9c495aaf25a096f56d015c4619f6689764289)))) (br 94 (k 8 17 0x2b2991a54d5e45854da0d243455d4cb7229cd22d4c35e74229c4cb46b216e5adb55734cb3b1e95aa74349e83392ca7d93b566f25d44696e58cc3575a608d23cd6995ce4ed2899b6d9428cf7b2e8434ecab6d667234d5f49cad9eeb8de5735b53711eac88d3e927b39f749a68991a65badb790b9285a6526bed2adb652be5b9868a34cb2c9c308b580db683090699e6b25d5592f27d843ad765c56c6925c8348f35938871d08cea875d585454cd6d9c8baadb595e4b9ca9492e47167539a0857ae6e321) (br 88 (k 7 14 0xa7a66a0976e524eb8c0c81936728a4d2c6ca93454cdde5bc9409993c0c81cae82176e540e5b0102ee25b1a2a7a5154f5b469b092d51430ca73ed791a8811a4551949524b5a168c33eefb75077b0cfbbaa8a5dac8591a4b90a52357dba8a51d762ce9268321) (k 8 16 0x525892247190a4a84ad4c32f25c8d12e612334b99ca7a051aaf3924612e5346020b6ce4714f64292a741868714e331064292ae495a0a34688c0cb6e2a2a7a16a61bbc5ccb6821a295d36725053d16e5ace6025052b84868d05250e55768292c26ca16e57ce5411de34cef819ca68cb481c26b299099d355d594fb257418485d987655d45bd35590b72d5caa4855c9da295c267277877adc9f2e4bb1dec30e53bd6e4f9765c9874d968d316a5bbbe4a5d4ba97471585396c4d12f224a725645cde549366ea5b70b412f24ea725b575a09a92725c8f24eaeb5938ac35d34ab6a832d2ea2f375acb0a566daae8ba38ac3951b51a4d92495d9c8d4a2475388c32ac69abc45aeeb3892daa4ac262575586bb7d272ba95d5e44114442ae481acdc642a5)))))
(br 154 (k 8 21 0x15552543b5b1652697031725896e1636560c58d453d579394899afb1625e8a329cb12f6662bcb12dcbd7d937a5b2c56ec238a021e4c4a82288529d2343885266e85012f6724e4b1248b8ce4b12c846ce5122c3395bd7143d475cc845ccb4689512a25ea7aaf3349d6185797240963517dcac18757ef67b62c4c94eab2732b8189caad5b4ada62f5453345bb4c81abd337dc7c28cc751c7dc3ea2a0a4221e99d454b5bca7b735d5c890a8491274a523e4794ab9cc8d12c4b21f75161d4b5be924cc949c89caaaab1736b1329ca92cb81a96264b94e5a727057e72c30fb9caaad3a1a8e1c430eeea9ce5479985d9ae5f68f330c395ab6a9996699f7512d2b8aca5957152ce64a2f657dcca354d434ac9cb0e92b4d578f8d34ee4f29) (br 157 (k 6 13 0x4242acbf2c53326cc37796f25187151412f496a4aa55ae072747c4e58e389a2a896e2edde18e9b5448d18e6bade2a31cd11ee99bbcb79292b3ee3e2d6d15264f29) (br 160 (k 7 20 0x9cc8686c318e999475d93d61cac2657a5289cc853ad31519996ecb10e588be94a24e2533674854e6429ebec40cab26ccb2cf2b1a6fbba8b73bd9d0a5a196e77903755150a2e4e24acc334ca88f7959cb033ee4a9e85ba94bd9c97514a854965a808fb08567539aaa8b2194a124cccb8a881d444b607434ccfb17a639ca95b4cb78f9034cc295554e60699aac9b52c99903b5a96cb2de4f2f) (br 148 (br 125 (k 7 19 0x17616ebb24ca1b1ef74cd53909a68b1624b55956d3d4e457d3d372c52f4ce428f9474e4d7a985d9a72121692951ee5da669f2428aa66292bb1e458abcb5c48bb2bf3a4ca9abd17a5b8a6ad49d1266191a4faf5765795199b44ac8aa94b4328646986bb27c295a72b4ce4284a4a54e3ec7) (k 8 15 0x4db1c424d1a8936a1abca1abeb519327c7b498bba349bb19460aa9b0e29ca9a92a8eef546666c539272a3ccd4da1aeca889bb1852d4563638c714763338c7458932af475d95e26c97a8eef24a4696351998bba9ec2b02a2ab21c712ce90a9cc8686c3014a5d1c6d68b272c34ce421368319c296422424aa84bd274a599aed5b77955404a56392516b26d7a4a9de2849563a0c28d7a2f49563c06a62ecaf29cc333a61a729994f2147c539765789ea72a126caf5e94b091865798f2595b4c35d3993aa255567109aadb55157e56cb)) (k 7 14 0x7dc955521f39273010c34ac51b45331a6fb2735d90a122067dc865a4b4ef1de4f99672c553359052c0cfb92a4296a2a1f699c8472a072d456b240ce5b2ac41a69e9f65bc7e122730993834eb2389e4b90ea80ce45cb129cdc6425ad4b26cc307b26da7331555c52169caccb8aaf4848a899703197331cad33ee4a0d9a8c955952539958a52de4f4d))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x50040a0000000000000000000000000, 0x108c0018400000000000000000000000000) :=
(br 133
(br 88 (k 8 16 0x550aa21c0c45519c4b3eb9902f725a1332721887204409bdeea30ea2391a2926f46489092a6a3244a9c7d4899c409192657a475b623a694648917a99489cc2354e3e9f6233354c97a0d6b3204c4aba40a02db21f032669f519e41aa3236c9f4c87d312408d65d30c995196e7f1328787f28d3e26b1d818914ab643655d504fa29a774de662ea9510e9f7d8debb094a338948d4d5d4995e9b62871d46606b51150c39aa5a94965c1645194c8599354f9b699b092a9d) (br 78 (k 8 18 0x93a57094b48a8bf2d4b3ac8b56d96e26296a2a72d64518f243c8cdb2df2a167ad1b4d1397122aca33dc68afcdb2dcea42519b882dd598ad053d2b331466ca99132264911e5498a8b78ca34177234ac8dac8f244ad28c88728caca4e96a32a1afc36c8daba86b31465f9eea1aacb74c850d7e3dcdb599435596e99c487916e27d031b4db2dcb343ce593a5a2de46990ab2dd32a49442cd33190d991a4e8ca36c33505ab945fd7e9f408bb2891a097ab8b797ad6e520c3fa7d3249cf713e99144bb17669c4872a04391445ba350b29) (br 90 (br 142 (k 6 15 0x2ac232714a9225d12244e2434a148c9b244dd42d14644922391b244914512065995972a64bd2b21dc85224d15b9b74d) (k 8 16 0x4f48948c212c4af244dd64e108e242a57010b34fe033112a558d123cab25502254892aca728a125657ba4e811914084a35c4834a54a7288c4a54b32ac479564a957256f749f12812e84b9665594e694050a1a32b1a4b307ba5c871ac8928ca740b94bba6ca4ca903254ba4f5ca32b3d16695c053112315a09194f515506e213158e4687a330354c951228cb6c49d3b4bd434dd33a0b96ca4653d4c69a1cca32864cce648ca3438a361b94b30a35153372967551872b27e95c0652992d66d894a334d625751248f408da3e8971159f9cc94a6295d8c4797e4bc9d3312f80a5691a330317f0f3dd323dd0f598a6892ce93d4c6ea811846d08723e527110e188867ba654643c2ee528ce259d5d4994a84391e812554ebd)) (k 8 18 0xa354d3e27e06bf25a7baac87a7e7baccb710f2356e4f87badcc36c90f36566558438f75990f538a73dd7e55a654627cb728d7628ca08999a91a8eacc8e8ea46a9c5393d254bf5d64e4d4a797aacbb48b444c84c8da3aa0c955b8f22653e1648d254126524a51a4a9e4465091e7125769a06180a1e91a57090f4491e6ea811633de528c9c40ba36c047d2fe1220c398fa9ac3cf2475ee9951841a6475234a727c26c94cd44bb6d234c91a3a83ea0299234e21069bca50f48ca1c6502a37290f3dc1ac7508e3a9f49390e8324e8aafe121f4f249cf721d328ea32a325423281174872391a972124ca329b1a27d8849332721d3725ed6265493ec51c2519919494666a9f4892943d1910995a664a8794f6525d13d94a3a8ccd44d90f51a7b232dd76bd))))
(br 135 (br 142 (k 7 13 0x1032065989f2cc995843d9aac5212c24ca54e509f95e459fc7146527818692c6421195646e9fa65cab51195a922254f728d353953258af4365394896a1464ace4695e9714d4539673f2eac6a2a145395667a5c5355192aaf16628ab29aa6e92b9532d1) (k 8 17 0x27c77254b8a04b71432de4a80a43231434ac53936469f661cbe4280a7a4849f8c94355d5d4e52b24681cc5454550913f194cd6498a8a8aa3249c90aca81cbd63471467296a4bae21e509464712128ca65714084da64714e571498849eea3394254fe8c8e2b5ac8a725cfb5b89b50ca72dc84a7327919390b74b9232fa3af41e44fa8c4891924d5948d461e5195396f2f5e881cbd6a2dd27465634d17e59927093a7d461dd6f2f5e8bd2d69a25f1525f21465633b08d4e9022caaf15f892dd32102672cca735d864ad3d29b49293334956227cb130d7a13e53a744eb0eb1a7e3e93699091265a229d251ee994e89d46abc17e53a648d09953a053a2648d68b0cb713329cfb4f8538ee2ce2cfb50e064aac41e5633dd46265ca344fb48af65f35)) (br 125 (k 6 14 0x2732f122579865d9664bd625e8b195e45d0d6b1d4953f1251c51d2f6be35d2f29d572f66b2316294a3a26f2927ea3adf234ee8628729bd827475475ee2652f3b48d6e476a31516ea897b09) (br 113 (k 5 9 0xb516a4d94e8b2bc45a4eb12749a81764eb50d24cac63a28e36d4793c75578cc0c2d64709) (br 145 (k 7 16 0x11d4845a9254bd4755d624e8a2ac4d12751a51d2f23892ac4d12754d2a97a51c5891ad7318bd38d7c2747516653a66825784cd056a4b52158814701b2a833948453e83095e8bca6469624d9337398ec9c15e5dcfd2b4cda927e95a4e7522d2558959204b15a89fd5c4751ca749d7a4ec644bca7132b32ac90abcbb4e8a6b5292b5c57a9e28daea70f2b19259fd5d2f2028ec9d6214648a724cd5ca749d7b35) (k 8 20 0x12f1025ead46dc7419da1a4abb35e52106729af2993853d6ba1936236a292ca65615d6d8ee9fd05714c4aaa56908af6897a729af295e47917a909cb59979618ec542d59595a4a939259785acbc59abb2b80c65331334acb326495976bd948b72bcd11365baf65f09146147a1a671958a4e9293a2cc96a9a9293f50ee2495b15fd43265bd5852d0f66a90ac49506c92255d0cd258854e7ea3d0d3251d598c858d1c34962db93ad43dd275193e2cd3528c9f4896251c391bc72963354caf425a8711a971325e9674728f57a19439faa227234b6e4ed18ea12234b12f5351b2a8951a392b554a3d0d51ac8894e5b62c66b1d23a4ca93250292b5408eb413444b9465393ebd93c265f03))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 0 238 (0x5004080080000000000000000000000, 0x108c0018420000000000000000000000000) :=
(br 133
(br 151
(k 7 19 0x34471a87174c46897b15025d8db67d845e9f6356cbf50c9b3ed2e4fc97938fe2559a22484a53635ed4636d3f255a683155a0a7a96915acb122c85a8a528ce2d4b2220a0c389325aa3c7729c20ca751b465223ea2a4eb093daca666a53cef1471f4de12a48d32aca327477254a78cb940e5255c6b5364cd26e4e17edb2ad434b96712edb49d4628c5ab8d8f0101ce2e689f74320d234d9470f)
(br 161
(br 135 (k 7 15 0x5fc5d4aaea9245d7a45d49a6a3b310992d63aaecf41cc8314c459ac4da76b32fe2e2fd61ae9a28ecd411c6ba9b465fc471ae7e10ad15756723117265313451d455373726a9e9798ec7c21a769b9358ea2afb) (br 128 (k 5 11 0x253572ecc75452d099a299a4286e45866915493f8d1639b220c6b0a44ab8d6b3f) (br 114 (k 7 21 0x11d28a96a2a991a413b174ca2b6913f4b5324292a598665152e902368ca990e425d321c984592ad2d28a9fa5ab1bc8b31329b1494d2148225452a0c9b3884590a40a6ca3146a523451aae9f8fe992d5a32904baf4cd2753223c9d2556a26c8f2557540c6494a5a9aa3349) (k 8 19 0x52cd928d154b48ba3e19c9fa768fad4cd13d66d559faa28aa7677a6296a3e9728c1b3174fe52f7b1a0c6d9462cea9a3ea31fea216377a6ea314659b647f9691622cb54dd1f45d8e1b74f4d55731d1f26f17a580e643a64d1294b12251671ad4295164db646896ac718e4bcb67f1d16268942448a114895335560f6a1142668a13bd9d5a97a4694a692529aac459524a8a92a2a6e8fa7a96a3a91946891a2d92e86916a4e91a52a3a4fec6aaca48914a5eb368ec64d923a5e94b893891d344bdba8a2b1aaaca5374ed414f53148d1d464ab142669632da68d91626cc66c2bb))))
(br 176
(k 6 12 0x809cb2743d3d24f09247150b92ecd99aa2a84c5ca08bb528b99aab32d1ca5da1f191a228cd325d3225d728cc749aa7a8490f9885dc5e5a2f49a97b55292e543e4e296b4a1e99564b98e8bb476334d)
(br 181
(k 7 18 0x4552d29691a7e939a6834642c4ba6894228ccd26d3228b294f5152d3351a7193893d52519ba899274a12955942b9426e71d4cb336d469f8e32cc6f638a1334bd69c048a92345d1536519389374b7124b6eabb1f70f15b5266a27ab9a96ada6ea4b94a5d547daec9fa8b0194a62177173dd3f968a4ab69ea6a96b95012ee462ee3226aa2ab68325284b964e48e1f4d)
(br 186 (k 7 17 0x11f38d7380aaa9ba76404673964e8bd042034193a8b492033d24e91c549ba77192832d282a5a769ba32b291f3ed734deb2176d196aa25e4b9405539ec741019ea6f3f52d518ea1ea2a1243d1d989318b8e52d2a8c750f21eb3cc64e4dd318c93146468c75012ee5b4d) (br 191 (k 8 15 0x22f352032d4ed3743c91a9696a6e45cfb9a87dcd5494dd2dc487dcd5492132de2937405094551926f2d22e395a27dcd49bd27625d4f453d3d4dd1e4a53d509294deaa3450945e3e425f62528cad4d142471c5c84bef8a233354a53b21e8ecdf127111f53cef518bd2ccdb698fb7b8fb87a649694a294b93663a202a331cf794a14394bb556522465fcfd51809299b89fa97239aa764055198937968ef0ef6d67a9bcfc3967f4f8e8bb4063216af722cc72ee2e4c5234661f4d) (br 196 (k 8 18 0xb33944a943170da72a2ad111e77a6eb512e6696afb14b0923e344a172a6e2f4b528602284fb5d8a348d3734e3a4de1e490ee4385d449454b542142ac975352f4da2c4bd252a14a93a0d04baf5025299a5a8a26c92d5153550824d243936519589724e884409b26696a1d51958972162691b4755093a350d12851912f1f729094552d1d6aa25cd38ea6e364b58093787a6443d1f5466a20335475094564e5065253d199d90fa290f4766e7112d5f682529019493b4de3a8523a54cc72334b2ee2e91945a7891c051d5466e4b4aa955a7b36c69c68326a96a92e54764e4d4fb4de1f4d) (br 201 (k 7 13 0x345373ed092d43b91e4fd534dab628dde7d8b545d633edc6710f71fc97728b525e3a25cb580a1e990f748dca2aa6dca53d8090152ab22d4fb45e3a87a142d4991f68bdc47de14bd3463a49cb7cdd3b4d52d48d1d45dca38cbf18f3745e0248cfb5d8fb48e1f4d) (br 206 (k 8 17 0x95394599c7170bb28e9e8fb44fb14b0928ab506696b5541a324d5454b519425157286ca8c7bb4cb525e3a364b58095b4de1e991ca3362e28cbb68a127d96a28c6d43ce53649712acd2d49d4c8842862e68a127d96a2aa834644666a4deb2e51a65a92f1d26f0f16b014c8d496a6a34509948d30d15199a5ab956312e5ac04adc3d32492aa4ee3aa28b93666a3951d2ecd15051794a125562a47c5923e32712128aaa29692dac85a8624a94b1d55501a0a8a8512d4a494972ac9b335aaa02504fb4751748d2743e6e49c4fd456353772aab290e59fac6c6a4f1da792717b173bc80af26cd4c80d753598852c045aa5b1d43e334d) (br 166 (k 8 19 0x4c52d1098ba7698a5a14f552c74f1556d97ae3938fb9192d48f362a7274ec98c5d234b71a832ab714645896a2cd3236c3a28cb12e499284b2232451670a0944c942b50f4555e9514fc63cb5a31d059cfd3d56d4b554b7cde529d94f56d3751433cf64e28b2952d3f4ed378b93b2b33d4de3a4a52349e6a5565aa4b947189fca531475239b92328d3b4dd354c51947545a788b31e2f010a12ad1e4d88ba0c7328dde45df6bb14e466b65fa6e45df70f) (br 66 (k 6 11 0xcd72ca47523494adabeab2a543c25d72949126c96a529ca4ac7480a1eaa955b894a3955516b010d4a5948e5255173be3a99) (k 8 18 0x224b9365090f74f5ca5d93d80a3aaaca484c6496a2a2d46da7a66d55068c86693aa325c9ea32b5728d328cb525e3a394b53660228e1e4f423cb32869e8ca6e25e3ee52e29a8eb551466c96a4bc744b8c25a9b30126f0feca645c9b284a32296523bcd11466c92e5ac044ba7e69c74295469399a5ab9459c3d3249095234a5949126c97284a32ac93d1464b99a5ab94b2a6a3ad546992f1d1caa29b25ac050f101ac97a2ab4f654d13ee6a22aa2b949aa2f55406524dd3d5563bd94c9745c9b2848a52f6524263222e8aa4693a5a4b66e8fa7ae522a96a53551466c92e5ac749bc3c3096b014c91d4d4d946452ca5591a61fcb5728e52d52d8093d53ec62ce1e99248694a4815644052d51852a8dca3eda643d9a475555a9b2992ef1549))))))))))))
(br 135 (k 8 17 0x1d97f65d174329d1f35c1164c5ee4e9af4355e2e55d730a14d8e7970951b4bd3468645e637f12a4732e4a88e68ae66b1dd1f35e46bb2fc34532a48d149516848a51b4812e4b1215b2126d93f84d9ae39b2e52a65491433927709518b14e99ab309ba764cd0c9cd4c9ed85576897a50e6a04318f1e9dd0cabd4e42499660bda1c844ee871d0d24cac2a4cc498a8b4d1432cd628ec949d8a1a648952525586ca265592e7063de8f358b898a3a9ac5c4a9032112e5ab44578da4baf65efb) (br 125 (k 8 22 0x48d2513747d235cab24cc74162bb4966e6ba9e91ca44dd3ba1a5eab816a2ad5ec69712e2aa5a5b12e6d2c64b99c4ba147f22d4b142aa96a26d7a2152ac7162484f72c495b1955b8abd062c7434b4a6d144956a4e8fe50d2f5724aabd2e8e14ba18bd2e50649abc2be86929ee8aa5a8b2ae92ae649a8671a5ca98abc854ba1aea50ec23de9a92b1e3a4a42c4d2284b19488ed0d1389312449636b11d3491258d452ab4b9488928669116d671143348b1a49137519a58d3490962a4d8444872bc8b2a4a523698f255d848cee4592aaf093a59fc4854b51686a6aedaf174e44a6769b8a49a25ebdcbb9191f4952312ed1524d72f65f09) (br 123 (k 8 21 0x8aa3a9cbbc8f23277d0d092320b12e65e8348c729476bd97086638fe5f41c5d1928e4851945f5ecb8bf01a1845c8f43c58638961074355d234d8bf17bf8bf8bf17476e639539476ce13b17cc7418c71748c91c551947a1258d0104591e2a876639728317c538bd0e9e20d290971cc8b41c5c50d3f90d551d4653914797c25dedb07290680c548ac75199185193b2384822e8e80c8d1d8bacc58c9359e76ad82aa0caf0a0c853134af244a933ba1aa6117a1abe2f117a191c5f08bd0d314d8bf7f5cc50e2e8ca3b6722a8c93b8ba3d0991aec84880d0d5b9191d56e5ed3) (k 8 17 0x5051d1ca2d49096aaf34e03230e52953931cb32865213b2708d6d90eaf34cb391c2416290a871542576599692cc23b3f1ae47aee4211f3f2ccff434bc50d2e5d95f570a5334c639894a8506c719b4be8659d1452ec62c458d64346caacd242056a5e93a58ca4938be4d95e992e686116579765cd0c4c9732591967151662d55791a5f096d880ad4809fc5097214a3993757287271628e93252dd47293361536029704da84b512aa580b1c9d12d294c74fc7f1495d6c7275841a6536b48db70971c5c9d84a5af4b58c97979669b9c61c6a198e9f92f2f2ee2a38c9b5ac7195672c2484aec50db659d2e2e1328ccbd434fe46ef)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 0 238 (0x5004080000000000000000000000000, 0x108c0018420080000000000000000000000) :=
(br 146
(br 81
(k 8 18 0xbc9b32f139186395e444af22bceb8950935244d15296a58981344a54c9356cc749ca924ad4997c8435c8323cb33f8e24d54562447e6b394688b66c365ae9cd2d2b2addf230991648981966719762bea1a64595e421d368f94ebca2413a579878b2ee6b399184dac4d135e2e92253567a4a428916579262bca665f0f13e7298e8e8538e52bdaeab9457bc8c52c7607194a4b8a7648c991a6d938e8213a4c93f2b14995a5e9d9a6f71457bc8ce394c5421e95a949997a464ac95a76f748d1f38e5309)
(br 66
(k 8 14 0xa5235de819f72f08d34e067da87232067294391c3ca5a4e3893649c9b4c8b9469df1712b3965e8a90316a59a3eef50cfb91895bdcc33ecd71cb031ca6b8db39607273be2f411434ccbf34cb37b85ac5646247094bdc634c275ee6dc55f68f87bcad232acc318655bece351ce53be2f290545266d8da91ae436ee2c29396251a4ca84b8899ccad422551b8a94e5818c28daa8c0df661551123ad937713961f1d)
(br 61
(k 7 14 0xdb24c9b31cbf2d4b32ac0de93ac57d5048fcd62e173354bdb61bc9336e3b0323e9787b98eabcd4711fc8d26e2efb1278b9b62871794c55091665796a5f9569d91f5353b1729a8fe29735468b136cd73964e39633170e59a9a249c76061021fd579a91a4dc5df60efa0ae317163298a84669b1714b535473de2f353444d702269a31d87a1299)
(br 56 (k 7 18 0x48c2d63abe88ab2a9a28a823489d2ad1a31c912d49d5290303081295298ba3afb0a39232f48d4a94c2494c545a97e15e5ac8ca0a6a8c82766a8cafd3e72c5c8fa632f0bf5d55626a699b58d5d572509ca5794a1b56b1d81861a3b351b4b5205f625e5297f3548c7294a68c761e0e597d34a6c8c959a6729df29849651475ad062a99) (br 51 (k 8 17 0x9aa3291aecb32ad4f23e23277ac5411ee8fa7a3de67359186b8812acd47f26a8d0e33dd6252afa5bcc39aacb191c6599ae72c9e2e1b69f20ce597846922b91767b90ea126a72ac41eaeaa58ec0c9793591894cd47f2362efb07d949724e8ea46877c5d272469dbdd63151de8c8559b67b9f6a597a463ee53091725584e917193bcdb5992f3bc9a8c32bda6266b330ddf2329a9ac642fcdaba8b17295e52c743dd6655d458c95e2c4c32bd1a2bcff178183fa3e8ecd54334df64c48d595ad24e6991b411ee8f8c377ac62a05abbcf73ee5f4d48d29848e33ec5c96257a347d8e659d7c718e58ea5f1949e1e99) (br 46 (k 8 19 0x256b31725a966db17d0da728a6930da72cd4be9269ae044d344a58e87b9af6b1ae5355e4626a47286ab9fc8d8b85ae6589365794c65f031358bbec4669a939a25288b26d573ee3a334e59a93526d274665e263431fd3591c3c48ce5a6a53090d145cef51d2b3965315156599434d4ef9188fcd54d119588d79ac8c2cb1958afa1aeb2c669a58cd73966a35ce593c5c4d5221ad3b36d3e72cbc50d352952355926284a52d4b1a598345d235d89cdc41e8ab35346762ecb92fca52c5b71d8192f48cd7890a3f3548935abc5df61332f25ea548c5aca612525710bb589a231d425aca62a8f) (br 41 (k 7 16 0xa0a746d474b525cd39d83fc5d1d295162c4bf31db61b71d287175dc0c97a464a4b918c7f2349b6cda56262efb12f16b23588b9204a146846ac4d1284b594c542fd4a94c24579665f83bd5f7b92b6b94e1fcd3abc8c95a772f0db468723fc5c459264ed2b22caf3966a52c760634d4326a4dc5df60fba396972d0451c8da0d945897f298a82965e91d3477ca61225f4d0fb97cd452c8c7dc761e99) (br 36 (k 8 15 0x22eef1ae2cc64d329aa394d8b96247d1943e6a48d35a091594dac9490f9a936938cd8c9097786d97f033eda646527206ef1f6d31fd5c599174760645df62c51d48e1e4a62b430b236836ad502534b1ae929729a29acbc1cd7655966919355054d29a5889cbbe821f66b2324e9a91a72a325d9af17172bc9126c9cb2f2462c66a2c5b652c760625235cc63f91a35d3717475f64bc5c96b411425aca62a14b234a6128f) (br 31 (k 8 18 0x11950cef15edb2fc1ca6bc647f26a8d8b8589cb3524ca58e8699def759c7b9865793c9acf4cd36e463951d4ae5f030259aa3a8f93669bec49e826b4b194c541f72fa6a4694c245a9622cc9aac51a1ca45cd53630d1d4be3293c3c919665f85d9625fa96d3b361ac8bc78a56dc7436e3a90cbc2957d4d51d596324d4c63f8bb468bb11635a765da45afa188b38e4f170d77ba5e2059a6dc8e0625f3534d5127e252559a8fe46937177d8a1a4eb8c5d230fb589b65fca62a1ee7dcbd234a6128f) (br 71 (k 8 18 0x1064994a63972a1b6cab2cca1a6a2d52d77c8c18f1f9aa82a686da94225de469458cac42d4891fd39515df412ae6b9ef35918d72d2a49724094b352642ed4b9a9fc2747f31d219aa34b297353d3e6b86bcd57672c644593e729af278b8ab0f7559a6cdafea5a7691156cda766da7ca4b965e1ef8b4bc14e8bc5ac4bf21c5f94a5a9634b11950c8d34ee22e4a52c66a68cec4d4e558aec2ed424656268972db8ec0c8fa7e978c4a725c92735918b12e51d2052926aa393e8e9ae631aea19fca39219ab128d252a1a6e2efb12f0b4d968693c5d622e519204a146822d3e48a8e72d0532466e21a69dbdd334bcfb38d1794c541f6991227da965e16aa59191f48ce33ee5309) (k 8 16 0xb110338e467da1f4d51cb2b1277c5c7d8a5c0cf743cd98b9b73510347cfb91d048aca4536468ea5240d1d47cfb1670f9a9354d92329ab2a3a46c0d094548ec3e3245d354764e40dde2466dc0cfb6992910f3fcd49aa6c45d1d2360684a2a87c648ec9c84a06ef2067db4c07570af958ef20cb36d8396323f91b170ab5f9631d8183f93640c5df61bccd204a52c452c754728e8ecd49ca6323879298ad0c31abfa969da449f14134712b0b951d4ae068c8a39cb412c62a34d1d7d852d3529849432344d91a98cd5274661f2f)))))))))))
(br 151
(br 81
(br 133 (br 95 (k 6 16 0x7d4c922cd2329d2953e5ecd5490d89b2879ad5b14a27b3af62baee9b94ed117a631b280a129a8bd4d61e96a3f0329681ac653a6eef) (br 94 (k 7 15 0xb0a629e82793f4148e2a5054d4f5353960250498b6ca5406f299202a6a62a8c6449d065094e31351515615c54d504fa23277d35414f76262495a04995c541cd9455070a544244a5586ea4cd054d464409b73d80c2448962aa8912c5191e45d62561419315053568d243892b27c84b95012e8959c57b101c4933ce974516568093e99b587d29c834076617d271067326db627d2b1323cd554b29) (k 8 16 0x15728434cd72b5dd3721c529428f25c278a1275022290e31881468eaa726c4a54e999320fa4ce255d164976d82eb6d494ad354092b4551f09972a5729465de23e87a4f352033d4b6061c68fa92818833de5611dde3f8c67d4cd3eb124e4ca6661aac5342748f40503598c84ad495291309081a5672dd50225709224e242c0515a08ba25680b449f28a5171220465a6ab2e523e53b6ca48e323d025d948779b7192564fca5155886d9de83284954cad43a89b9ac9721e5610a4da95de2951e668a12547b33475538a56bd6747c50bbd56c7))) (br 135 (k 7 14 0x52c2254d29dca295a2272a75ecad331af3b14a6892b4cd434d92b53b1c2d65699a7c529025f962162e527c5e9632b4c89b31c4f59c46cad4e31e6619ca749d6ae32b6a18bd4da962c54d1865897b352cf439586b4fc8c2d8f6264d12d4c329e5618f432fe7703) (k 8 21 0x12b4ccdb18e1326cac4c718f292f65699895ab249af4d9275a612295af4ab2d5b71512927cab35cb56d94b35e13271b23cc8d2125669a66919b71d1a661a66958a8af529266b18ac6415e3a91a639625eb6e2a93a66264794264609f23c9b8aaf5a690823d7b098ca3af708ccac9b91a869d88f35cc72ac832c5b70114a8e97a589564ce4669c7c0e534d7a4e9565abbd3214ebd2bcf28c84caf65236e4e80b8c4e682469625e8aace66a18e559865aa3c6b2ce41cace32fc46a9c48656ef8e93526a6dc764e29d892628e9126c8ab25cbf9a9c54306d923392657a6698e5593a57a342a32b52d7a5896a55bbe3e2ae7bcd47f14e7bace55bbd279184684994abd2d4ab77c7c5f94e77c9e1303)))
(br 66
(k 8 17 0x61ad43963e93a421b3755662e0ef81c852d49d0b45d89aa9033ed0b426fa24291a2f0340509b8a94529414e5728d080c5d235290146d34669565f96b2915614f03454fb5c97e4a93b3ed6b1d2167791a4d8a12349b49cd3578d30af3b89740b0d4a1df0325c77936d309b3f8924aa8a48abd563bcd31fc9b2744b92269a9433aad7e564a53454d29a52c24acc548191577c757227cdb1154a4baa694b0b1b7431ae71c9c84a2a8ebbd6a99)
(br 61
(br 76 (k 8 18 0x71a0669a7c771eeef394d10e3cb9273bd2d47c53571ccab317aa87b93b174e469c7d19478809dec36884f9de72ac4d30fb4e9a6b920669abc77afc733513e3b9ca2c9a25a8fb38cd340d2b405272031f475199adf4729de6887d9c70f26cef12f0b47c71c652734e6b6b0d32066bb0d0f38cfb1cd1c3bd868593613e728ee95c3cef49d037193550c9b42df62fcaf395a64b09b34d5e274cd5c97e38d195aa4c3ed0b49c85a4ea6a13035a8b526d7a30d4e38cd35fa0427450a5c9b5894e23f0349cd35c9154252747cd33ed035792704b41922399ae972bc935a89734d7edb) (k 7 14 0x81a168c859468d214f034563ab92044e942c312230c2ca5c7f39491508688fa914f8971cd4ebd0975caac668e21accd9486aa686b9ee7dc74ba3ecc324d7ab52fc30cfb4b8fb3fa964cc832acb53edee93880cd4ef172489ca6c96b1d49c1fe8693c5c93c2c2ec7e06b1))
(br 56
(br 76 (k 8 17 0x10268a5c7db4c3ec5b1cd031dc9f718fb40ce3618fb4d9a622f5740c7d9fc916dabc4b9a6244d93449557aac40d8620687b0e1623ea1c0c7b92aef55881a3c9f2acaf11e55a54cd7190b7d8f740c85a328aa06971429f142af6dad4206c320ce34e89330c85a1e9d528859c6a548936425156989b6c99a1024fa0c87a0677b0c47e06db5a88ba3b031fcd92064ab3556bf25693a468f89d5161642e8258d5551c2d4b236d662a244d32d63a43d1d9c887d7443eb26d4d6322ba36d2351cdb410b34d84ae427cce1748649d0f40d6a7b86710c859b6b53dcfe3c823dc6b530cdb24dca38c81b6cc33ec9b5791f36c4fc2c8ebdcfb40da6bd) (k 7 14 0xa54d4794e9a64b922b933448aac42c9152884a95294e9034550b5c956bf13513ea55cb1c3ec7f508c74f8c71fd4a294a17287d3ed22bd1c6c49121867dc25314851952919a68ba38c85b0cd73dcfb948fb8e90318691a070b3ed7ab5))
(br 51
(br 76 (k 8 16 0x81c751f3dd150ff0f1566d9031f70f3dcff4316f4752d4ae0638e027b8959ef0338e4620c7f8793958d338fcd415e5faad3b818ab52d3b7188b97e7bc5503425b72712745d3371a3e6b8937b895b0c7320c5e92a9387c64588959a2831dc8f17a3b8fe68a06bf07d8792e66a9d8610987a96c37d835c0d4b4cc9a8ba9192ab111e52a4695ad493afd5617a5a97f0f52d2740dc61065f92eb1344cd29ca512e53af4b56dc2c1ae939ee3fa0d3348c736d90b40dc638d03498a59fccd40d86ef051cef95c8d3b8185f957038f93b8e891a87036d8bd8c9c63bcdb3662a1b6a7a3c9f2adee2e5032af1d7d88f9f695a94c327ccd29cbf2ae16d3) (k 7 14 0x1ac818d6e324c40e961db0c286c329cd6d31c64998647519455a73b06c9fc8494e9125e0650ce33949527d19455a66b9eeab0911fc972069d588975597a29d8e5fb6c564d9528d25891a425155e86cac4ab2fcc71a2508f2bdb08e3364d32acc31b2bf31cb5a68e32acbf30cd934cc71c6b52e8b534ce5232911565f986729b25a98f0124c2c4851d48d1742572669034cd0b3dd5625c915e96afb))
(br 46
(br 76 (k 8 19 0x96a12b92aca50bd204febf25a8c9de233354f5015d5155e8b2b1023b0d031ac7336cab85a4e42d2b1acfb24c225625297edb2acfe2c4b92adde46a5c719262454a2455640d86e50e507f418ca9f1f4951f69b133418b236a857a1754a57a2292aa55f95636c84a32ef2f572d3139465095ca5221eacac33521f194a56212e9f2ad7ecd1a67d8e649942528ef25562d92128fa46619a613646a87177d9c638d2b24d2330e1e1fc71b4d2781abc4797e2566dc2455d15295233f9b61ccfcf73961607330c873fcfcf7394afa18bad65394a45e90284a734d475158c88f2fcd738e4e23af739498a7a8ac25deb5) (k 7 15 0x913444b868a457aa50638b69c9e44d9867da5c915ea84cd23a468bd2351d364cd245424b86db1c913353e25d4ab9084a44d152936bf0975c92a5099a48a525faac3f8db184c33ed2e728e32067d0fb332325c9844d62e81a7a8fa428ebed226cac450cab1cc9381915719862c48caf529859f6b5))
(br 41
(k 8 19 0x14716a55b945596b011f65aaa31d35c72a8e3ed174663a2ae026b8509b25ca9481ac44fa345ac745a8e6bd1a8a50e64bac44e8f28d0f2bd0685897a5c94297334c72d479274437506d5c8b98c861405b21ccd22c4f212eb1504a5474bd17252b1cb51084bac45c9568d16abd18e5aa941a2331d404e535c93610796999a1e58e4047dc5d1d4652e294b13ec9b3f929475195ad3436d3b818ab334b57dce48192b3edc66d8f723afb56cdb9a8ab938e335cf706b71c3e3214f0f29e958bf2e4bd2d49741c0c819cc6b186fb16a81a4ee317e29d9a5ab6cab858a713ab92f4ab1b655abcd9156974687315639bdc792124f87324cc34e9ca7f1eecd3648195666a5dde1cc939ee87b345e9b6af4d85c8d98abbc959b69dc0c5e89f5f9565cc2c5e956f70af8ea168fbeda699)
(br 36 (br 76 (k 7 15 0x10343cd926cd1156bf12e30cd31a2915fa94a112d33559364ef9a8b245d0f456ba56541245297292ab10959b5a620d2e1652268ae430d2e72839a94e526da6bd0fe45d1f43e6a1fe8630e32938fb43ce34d91969abc3dd0f8c8830e4a548cfb38cab36e16156973dddeb5) (k 8 19 0x216e551cfb35d0149c4d602729af1716a5ca1280c8d192b2a8c742ae62a1a3e1865ac0cfb46515a38a09729a91363488c734c509625ac0d153ddca14e689865ac0c5abed194563a30c8192eab26c63b6c8198e3fb8cf7809af8923e46509a394948909455ca4252d809ae8e88090194a3a8ce34accb44d62e93a4684d169bc5216849224a50920684a2b89729594a54d455198e9655e5492329aa474d809afb1075c485896b89729033ed154663a46463cdd1f3de026be7452921465153ee8e58d222e4b11a5594663a18666ac4b580919729af6110629244a3290a948d2f4b172915a38692e489365198e8a71fc9b1415aac51d2f6026bdd42549736d3b284ab2d6067ba3280881ae4cd2d5f739)) (br 76 (br 90 (k 7 14 0x7bc751543c7d9566dd0c719ae7b92b87c649fa9699a1e14d41cc60645df604ad65239f93aa59fd03718358da812952355841afdb70b11e5f9ae23cab2bdc72726693884a328ab6cab4b884c7d2748d1d8191d10691b6c930669daadeeef) (br 87 (k 6 11 0x1dd3721e6d9f681b8c8d093878c340c938ba3f351ee4ac9387c652711d425237d9233edb63edc69b2068aa32d3) (br 94 (k 7 15 0x4f9f4a53992e81a446d081a94fb24c9b27d23090c448c2736c814d926f70972349f29493489e46193e14a3e9725fb6c9327c498fa9b0f2e3489fc6d93e589260a781b6c9330d2ee51263f9061cc9309a1caf294a0d4a729361847f1b4595086d48d474d53ed3) (k 8 15 0x40d0f0f28193a39b6485a067db4c729a266a5c38cda4252d5351d4d522234311b4fe14edb3ece324c87b0d3a24d2e4749712c84bbc369223fb6da6b91a60a735c9e9d25cd31ad8648a944892e1b491334db6989734c6b61aac859033ec0eb354899a9b206e34f8555564d9c661cd426c979adac278b87ba4e81aba9111a7f2069708f85a3e4d62e94a2a9d6d841a66db2acc338d0377989035184ea9111b5922e87b35290e34899447a529d7292ab1023a7586499c60832ad226c92747d0f4ec2cef81877344811647d2aaa3a7287a74cd364fe206db24c858fec34b91513e20db64ac2da6bf)))) (br 156 (k 6 18 0x9a89dd3d673bd3d8ea5a93a12918db2ae3f0335ce3156f7464236066b9ef0110948d1d5c9566696afb) (k 8 17 0x1b2b5141566128c9b25ca948d1f63ed2ea5a4e3edee81ac42ca42689cb1d292122a529ca126e125caf42749152842cea52a32b92fe6a11ab98e96a284b91224b9e4b55e866ae5595243919b1936562233590755c94a8c96b1d50422e8c9d5728ecd44e942529568d1de476060f2972449d6d93e72ac434a32245721c96abd1a86c9425ca9418e9f4757255a341424d8dcd11f5224b8f25aaf4364b52d8862e4d9234794b8b939ac41b610db26cbf30cab2e52e728bd2acbf294612e5a62e59a2e4612958e234a512e6cac4e648c52c251d4652242cfb12252aad6a13e72c2cfb4044252d28b3185a86778d99a9af170e385a06a38e551cd784c9c5a8cd84a03231f680c746d986699c627d0185c646a14252a5c3cb4ccd17a52b1c5c99a589cc45d1958a3a558d22f54a9114a5ead41b4d)))))))))))
(br 156 (br 148 (k 6 14 0x12738d3b4cc4c90b2b7792791c252112e27aa2af428c975e93a529566695f49d5e5fa6612f715e369665abed1d) (br 142 (br 135 (k 6 9 0x2f5865396b871a3790f2545313dc725beb33314a4a93e1e5972957a22d752eaaf689799fa6a991712553285) (k 8 19 0x458fe4687f365a69a9f61ee1dd6c4b1ad7b4ecfb2989ed6d7b17eab4ecfb52e8625cd934c6994a68e34e52d6ae1acab22c626a29e8e522e674f0af3951a9a8a7364b58c8bb22cab77c7c77abf2308d1fcef7291fa8d5c99a82f7123346b6cd935bd9566dc9c8c9ee46ced4611255922468c6a51de938fe46a8468589564f2585422c922bd1465f8c32fd1657850646499875b3591950d35234d3a59312f2a0d0e764f4d9284a5345562bdf6993393d0945c9865e9426d5d4e52bc52ad4d90ef1ad7a558d15d95e5a98654682a3388c30f22caf4d917a499b6d12d457a6a559723dc95cb8bcaf4c32bcf224da2993d85f986a5254b52b2498d68dab92688b52d3b9f8c32bcf23954a99428791725297a5fa445fa5ce536445ad46197e5987d254d1284591de93dec45a457a364912254a5aa8d1f03)) (k 8 19 0x11928443cbd9191f43ee365027d7b0f40cef91d6435c8c8ea5ebdcef24f0f91d348fa9a96a021df65536323ed012031943c3ed0343ea61cb0943f1238cfb43cae558d25c8e55756a43ca361a9481a3e779f687a5b710d31fd273be0604a53d943dcdb576cb010ef3decaa2e86322349dd0d276861e11ef729d374ad1f43e1243d3db8af447c5e9eea3a5a9fbbd5f8185e9665ac061e7d96d3135f34e135991a6448e124263e909f612b81a868f9c72380d04232a0bde4693a3e1424e94a46c7c5f8bd8ca652d49c4bc846b9de93a7e2aea336e3e4ad1f3891f5251f23819f62ecc318675186bd0c3a18c395a668fa661f35))) (br 135 (k 7 13 0x5e98e566568fa7699c64aea573117d5eab3150992f6628a8595c48990c8c1171956489ae8b12fd322fd86565a29995d3463e55c7ba7690d6468e24c4a428952647351212256a2f55929457a4699225a20b1449328ca6cd7619034d6671d) (br 129 (k 7 17 0x57d3b26b2126b2d504c49331f49c36d5199af6a096a1625ecf359224a5a563d95646a642ad4a31b87194ed5f54c52871aca6ad9a7919544afccd4b4b63e3948b27a44a575125672aa245ccd2d77890a945f5328c9bcdb93c7425e6a9e897999015fe622ad5f25e564d440aba6ca1c96a5cc78f8abaeab798e4590ea8c75314b5de12ecdcad414f5314b5ef0b) (br 119 (k 7 16 0x11d099344c394cac93ccd3747c8ed042d5ae95c8c4cd6f8ea5a8f8b1a6a58e5a99c7499a3b29b3aee1512e88655ca52b2671d25295c5459cb6ae23aa58bbaab4b5665295a943a902a1334bd6392922b1d9b8aad2d0e91c2c05d5898e5eb945e98f2b2ec2f90e4394a5a0bb859aebdca52d34d2b8aa4e1ae45a57154b52791a42f7) (k 8 19 0xceb13294d44ddb6599a6ac929958992d55d344a4a524cd0647152569384c96aaec5646a692b48e6b194cc2538972aba20e566d872a6a2fd2d8711d599b7570ce5dccd6313359a76474aece23c5d551599b7574ad0e36ca8a2a99a0d2e2c65dd9d535f8459194a57a638d15da6c4598e8f08b29edb589a20e281232a521d6a8325296a66bbaded785dca531c389b2fa50d5ccf9574dd9e46396beb32fdee26c48d1d4a536bd1295e9a2c733423a9b5ddb672ac4b397ad192d638c745b0cb513631c7f55d6f619625a9ac5dafe6e12ba8a5b570c64598f6318e31eae9bd2e3f0b16323f5731d378594f80a4ee3)))))))
private theorem closedC2 : ClosedState 0 238 (0x5004080000000000000000000000000, 0x100c0018400000000000000000000000000) :=
  (br 131 closedC2_1 (br 101 closedC2_2 (br 91 closedC2_3 closedC2_4)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x100010040c0000000000000000000000000, 0x1c4009404550000000000000000000000) :=
(br 82
(br 148 (k 8 16 0x17946424ec35dce1c6af34923ebcb2a34d5f544b7386928c9195e6e29cd741ea42a4a720651a6938d233714e6bb6d0e16369247d49aed94bc94f8ca922f220b231f3a474d3c53c81748f2075a5bccdc718c349b28351d3911173c8c240de4174854ade68d9c630d269ae510b9b86194e9f2ed1734b21838e58ccb483a3671a1e29749644e9b29655746629f121468124e8da2ee94649d264799e5863a4e5464a5aa3a9858248aa81145192745d1e53f3521e265177188118469265e725) (br 78 (k 8 20 0x47a44729c4584bf479e60a218acd2140c9cc348cb94e2166415644d1dc714094e691e629d6e26c5b9865b13986a5b33292c4a730f4282ba169aacd034348c92f9cb94e2790d29284d4094d494e30909a1e8ee419362048b07a7f0fe1f96e7717e59a2e8d9f68f29cd208881044aa11e69428ea3286a5350d494459f6929a4a7208cac854149517424fb388b2a164fd355d4351913f513c8b329cab2ed22e911e45cb72bcee1dcb74091699) (br 168 (k 7 17 0x81a1b7912a538ee458e540c30a2c81618518fe955f835a4e9191e6b9e68fb940d4eb0d5b92b5e4538ce3aa3b0b40ce363a645b90b4909946ceb3926e92a5613ee55352513f2b83a362bb2b2e240c96062575d5954d4de170909535cc2148ea6556d5d54d47525388321ae8e984753cc642e84a3a92a1e685b94b3254e21c485175424cc750ea7f16cf2e9) (br 58 (k 8 16 0x2663a5f68b91695095388f240a6c3786f2554645a0c408f20d27123ce98b8813a68220479378e1464791a4c2071519064da54774cafc74932a70a34a9061dce52057eab28218a323b92f1a4278ef0b46cd723af343dca39579a48690ef0b35d0f22e7e23a5dc2d1b35c8e8d2f31163bbee1a1c461204e190869cbd418badc5d8ab41ca35b90b38d414ac654d89b3b83c922851a509136995391ec71190e29952469384794a86f4194eaf) (br 18 (k 7 15 0x15d50549394749c25090b0d14d4752d4c94d4752d848e1a4a3247519da8b4a65890a66a610715b5c15868250a5aa6861214693869226e7da0e71244388ba42a85499c88f45c47acc491745127c38a0ea4a548528437a2e91748e120e7d9c61215661b94308d25fa55031567db1d3365) (br 178 (k 7 12 0x21b2524f4125b59102488912e8ca1e6631fcd32dcd34912234ce4879ca394e2348e550c2431232ade92ac90b45cd7a090d1c5258e88ba1a71284b1a066ae921a818a0c349140d160d31d4e50f2458e99087a04509a43f9a69138692bc8e20b63cc3d476672d53426d6e2e90a79d24f2255415844a9c461a8496a3a92a6ac88e250ea438da532282bb43d1d3961261) (k 8 17 0x1ca48e66c238b2249752991242962479087a9ec329f8929f0b4bce19a8995a4718692d8ea4aa6c65092ba72a1a4752574a72206128c886aba48a2d0331d3215d5b65a8e8e54769a9915d6183fcb5190f6169794d4363a7923a72c24979c284d24122714c8534130de49f27284a421a6924254972b6a081ae8d248d274a18e9942434a12e56963a116699a4699c2993a509928e50d362693254e6ea244268ce81384a489323d424296e11485409a4a0a4a8ec241c4e1a6a3aa0a643869ab6a1a8e9e4c38d)))))))
(br 80
(br 114 (k 6 10 0x34d2742d3a4cc8b426cab331ab2883a56d342d3abb07b4eb1ab2abc06e8503f914350f6a27d1373f57a6429a92a744d4d5655457681) (br 74 (k 6 11 0xa340aac3c9d21f652525299e83398c71349290a4a370acc21d2f474b23c9564f96b4fc790ff294c822e7a71384d2af07d949494a67a1f68bd9496a3ab2c2cd2bb) (br 66 (k 7 14 0x85c350f484c740c5d4ba1c9034353227d020a4e90e44da644fa058eab09f1bd8e09ae111c6d34d321dc6d0794c8dec722a9c1ca9286826cbb495c50d929711255b43970a7b494348a2f2a4a1a39c28359fca331c70936b58c79f8f3850d6708f269937710f30d4ca42af082748f2108e2368929490b4e89a4351d1a694c942cdd4ba494c34750b614722166989f35d036527a26e148ab3) (br 178 (k 6 12 0x34d271c46997457a644cb84212d33845854f41cba4e9c3355d8d3544e110b1c4d32e93a70cd5663849d2cc69538318e2699755e45) (br 186 (k 2 3 0x7d27455) (br 194 (k 5 12 0x14d13d3493238411095a12644d1866a5e4fa57914408d255) (br 42 (k 6 10 0x8f849d24a463ba5393866abb0bb849e6949d220e79ca4e94e4545d29c9766ac3094cd4ba34abca7) (k 8 15 0x4a54923c7114d545493088727cc72ae525d0c72ae529eaa257a643a4590db0916612ca4ba1c861a3aab29c3ea1aaf4c85d5353d474d24ec944a5b12e8949764a0d532348157255f56d9497451a64693693ba5204a7a3a388b350cfe2e695a0e6926509475a643c57c1d1770859e352d938e92645997618cd326663c2cba30c7f2bd3270ca42eede49a5a204993e8e94e4792655d36d44524da4c9c33d05dca47940a766a1170723c698fe409c24a4611353d274e19aaec1d3351a576c724e699c227442e525d3866ab30d2a71292a294cd4baafd29144c9212972b3a4aec7c96c1c85986152dba922e49b3349949496d561a889924e7a2053a0d24c9b48bcd5211766395e61834aec49a2eb329cda4505d33b6217529b7a2e151f434cd21aa764b95))))))))
(br 76
(br 87 (br 148 (k 4 7 0x1fe4a7d10a9b25a31d17576ca7296527e6a95) (k 8 20 0x3f84f164e225ae553525699f4a71e68da6c71887819569525aa0a3aa6896a54a726eca59525c6af220e26de6a31f29ad5c839fd03634c7a88950140d054250f4351148f9af35494859e87d1c53b8112d2a335215253e8e12154e2146b5751b4d8a8a3a30a7a715e47191435916874af649aa828ea9a38cf341d0331ea210ae54971abc89529c9bb28950140d054250f43511535494859e8714e83f859388e553525699f48da6c8da9c718878195695cbf0c9aa4a4a90a26a428ba9293e7d2ca55a544a174c2115351c8229f4854eeb434d074652d7284f9b69d5466a4289f5e64a545434d49ec65270d24fb852a34d27538fb43c4f9ac4ad751b4ddac10aa72549b1f49245d370d6619e6fb26cfe26cc3878c363cfc3e8c743d0a31c638ff3d0fe63a1e614a84f9169b21e2498e3fa54ea79)) (br 97 (k 8 16 0x9f31c8687d2167d9c6835593a27c39b1c8e8e463a1e9b11d7ca063a5174fb4c63a1ae1538a726c7d4a546850b27ca1a2fd0d5764a3524a0dad338436c954e103539c227da6851fc71b293a29c711f54645156164e94654e5193a1f43b8f24f98e36a9c7108b4a49f5f94ea32284fcf44f91e9d27a948fa4ea9c6b3503785a2e8d9a6818a1a1a9588e4e8fb0b45d0f40c4d4fb1911985a568da868bb4c69a6d4e26d46e5) (br 99 (k 7 12 0x3ec6d9f69b12a711dd032066d9f6831c655a0649855b849b12272c2eba156e13ec70c2c7d9d29bb990b3ed2e384fba3a9c5cc2d8d35d51d4e9f0371b43a90a4d4a54ea313687a0e04d1d68e40a0c951164da3df626d1f1dcfb47616b7) (k 8 20 0x1367925c81a466a2c9d47d07d1d5a645a74488942d86e87914164ea12e144e83b651164da1479937252544d5e6859f61a88f10f3aa0c9b6d8f342cfb09b3ab6c1d51e418970a36c8122eea10697a1edb9289b20cdb428bf26e2e0d726d942527e12cf5512744da15f20d63cd16499a66b82db4c1cda68b83a3d0b0859f91e94a0c43cda1b4e645845845612862935d0a9b72867106499fca08da1b8933fa2d2ab72522689527c7ca064f91620675c2aca27d03128374a9034288b92dac0dd3e4a90781875255f38124a1290a22e1a4d09f9aaca42a4b295fa8c38c6b1ec9b4f89b7c89b4a872a2ed31cc41a467dc3c26a8d6ea711b47cf96d9a634e0e8e84a9cb1d858977d85d27c7d0ee26d3e459d4274ea051178520642e6a15207650757c93e2522e81a143b903252557eab))))
(br 72 (br 93 (k 6 11 0x13a4f946f91f481085a6c74a7ca33a9193e4790ea708a2354e88b504fb30e7b3511e74882268e3650fb3a8519d4ab27c7e1689d1448727cee2753d4088b3ec6134a54274d27090325) (k 8 19 0x26c81a3c3e502728e1458459d425594494e13290b3d4f87090aa34a87d495174b89522c9f4d8408eac0a064789a49a8d3abf1467490b1a4e105b651191dcd2289d3254d4e561a9c8d8429fc718188cc0d1f718958587c89b4093e8522c354d48ba3669a06e561aac2164da14a31167da3ce95389fa14e527a3aa544fdf69b0348eb2d19ce5429d2a755b1c30ac25e69ab6a5a4748126869a9e7a185493a51f1867094f3d276ca22e30aba36a921085a7c8ba70d947d1286a2ca4ec9c9b34ce116593b12a19a6389c269136939a6e90ca12a7a4ec664a09a288d427b194e46ae1175652066a29c8526a7d165749f21ece98c9444952d536f2129a13093747c61b2974535254e9491c4e947eca524f9464c269728615e47095d4b4d29d0d270a3a9a91653cf52ab3)) (br 66 (k 8 14 0x4b5395053d0f21650270d343869238af3ad27b7d0691d6661a4752da1e216459a5d21450d389c21865fc3c7522e698be22eb32acee9f40d945e5027c8f93a67a41cf90d326d02748e27ccf6ca4cc81384e94865b9513934869a6a1a1a5d216c5996e1bccca6c3ca6a73755b50d3c8ab30d02e5016cb72c89ab31dc9b40965425895e4393a4e228c9421cb20aaa3cf50d47459915f2748af20622e66511248ec3cc73c89eafa8eadc5518d0b24ee90b2aeb399e90f4853a71348caacb2d17e798dea08b331cab7dcf45bc35022cb494851d4a5c295) (br 64 (k 8 16 0x1f2f330c3facc2c8c32edf2a30f27b2dc389064d838946831f47ca6d764f8bf26d564ad3743586236f328c8b2ac9b5bb942c89a3ea6a04d599fcbb2dc8b2517e2296e0e25bbe66a551d23e47d3a509388ce0fa4196509518a35589b5b9d4ae95da08276db950b57d0b2bcd7585a482dc9b49f2a9d9687d52459024799a874cb4454d5411bc3a5695d9063fac687bec1e485ba66a72949ae88335c691aee95e4e5a08f93a65a61b28998fe51be42cd64c71e6a22ec9b1f237a8c7c9d22caacc72ca2832d524a3a2e839ae79cd5d22c8972169b24cf2b73a9650b57d13f35394599141a56e63935599566f0e39a9ca96c5c9aa5a729f65228cc70b23c8d225f952c66bd96b211ebb2acb37cccc524d3410d24d833aed3a3e4691e5355986ba56f955bee7a95) (br 60 (k 8 17 0x4e44cd0647a721ea322688f2c9142ca32b08e2511718c8e21c672e109b5d94e5796e752c227cd2708ea6508f26d6e2dd4e0d228ccd0929d660f63891eb329d861062dccc4dd5d76e509b03f3e4697da2e9719c4d86924c6e8b1fd6e3ed0b11e2a9d2a70a73d9d2388ee49a6d8e10b4dc933aa6c0a6499d42d1a4453ee668ba75762ed3e13d274f67996e510728dc4b35c9b288618ea4c9f03727c1c46e6ba4c0f104a24521e4d8fef91ca2dc6723cf39e8c223272c3d3a6959824df637916b721ef32a24eba4498de24d17ab8921861e639c55e951394cce5384519a8b0af2f323ce9228ca384694a8ba7d) (br 56 (br 62 (k 7 15 0x36c504f91a4bf30cb3aeb95951556d049944ab7cad2146322c8aa15e55be4ea70cd44d53a0c49b24c7cabc9ca335d1d27c892ab0491887ebf3a87c9d2af5e4bf1f2b3229c22bcbf21a9d34a549ad3525) (k 8 15 0x22e819b75d15651a7af92730d08328cbf2bcea2134d48519504d2504a214334d36da2be1ae521228683ce4d240c5da6e9395657be44197e57b9434c34ea708f9424e9434cb650e51635d956579d5f23e4b217ef9164a25745510345e9e758c9c335084a334d594d32513a14631274613a89d1d6f2b49331843da2c4bcea3dc5e320957913a2ed4663956757484e4e93abec2bceb17184922f6b2a9e9ccf47da2e250a3458fe57a743b92e22d5e2ed3651933434a35597e757c8a308b126fb45df274abc518b2bf08e984250d73d7c9d2b32284f672cc939bca323a8c25970939474999162bdf2595759ca333d15e4597e14c8b559d45750d4653d1b9958790d5b4e590a74d295)) (k 7 19 0x22c7b49d4746c9343d66e507f799f68f5d479a2e7dc945529c29287a4f955f5754ea5a8e85bd765218e87adc8ec2eca951b45d956538b742d274652a7515d72a4a4a9f434865b29199a83aa3a4ecd4b2a334928f292928ca72b2a3a41d7513e97aeab2a6749267199e8a757652694aa4ae1)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x10001004020080000000000000000000000, 0x1d641b482410000000000000000000000) :=
(br 76
(k 8 17 0x4558ead27463936579aee5434baa2a42ce324d8e27495554b535e1a59847a5ea7c2cd3465071169b2bcd772d641646d3aa4a9a9ca869662691a4a8c73950d5a8579d49f2cce54e9a431cda869ca3a92a35c75b1c85a3f0d3956a13f42c9b4a90e27b1cb356c7485a2a4a8749d5151d643ae640a5421ceb26d2a13e4a8aab442d5a49906878e94fceab56383a4ad4bc9521c9b9ba3f0b34c8a94e99c1c2b2592b4a14387f1e52ae37289d255670921e43cfe24dd6578595746d2044ce166ba1e75cd48594f851d77510b41d0f08cfe7595e9513a43d4f254f91620e6b8e68d9f6a72751f0fe4b91b8e93f0b8681dd4f2b49b26a7928696a6b299b90f4be32464ad8f87986c2cd710d3ca7e43c7f8f90d538969e5810fe368d3436673f85c1dca12972a8e8e93e14c730e74113ceb0b3ac47e1641a4d8ecd)
(br 80
(br 70 (k 5 10 0x1cc9d15e6f23a72966610bb378c35d1d618a89b1c9f4355e6bbeca711325) (br 58 (k 7 17 0x1f6c729c9f434e51a64b95e2bc75a4f990af27e0cd310f151d687a26e963a6a26c9f4092a1a4793a61a2bdcb951331d6fb216b5638fb38ca7869cb5913e7292a1bc61494a73edd29c8a72c8c744c744d9ae5791342d494bc578732bf070720f2743c42e5e4395d89b4d3f25e2b50e1d755474bb4ac547da1ee963857515979153c92a43c1d1b29a8e89b9ba3f0b20e8fb8dcb09) (br 34 (k 6 11 0x2546293a3ca1c5a90ed70d6299661ca59c241fbac62b5e763ad1d44c59b5ee210972a74c5a687292a59a9b09494b529cc6434338b241b1cd71c6e52cd0e69) (br 28 (k 5 8 0x25caf1f6729669d47435ceb40a3a868839a5cab524aad) (br 22 (k 6 11 0x11d09d7292a59c244a95a5abac699ca59b5c37a4a9b05a93a954964223a419d2b51c69ea54c5638acc1d1b23a84c2c84a4299b8dca59a1a69) (k 8 20 0x254c539555435255b4599cb091ca2a98a2247b5ad342d6b2394b327c9584d942a937351d24a95a5a8b244c74496a6978b34950db294e9a8e52cd0d1673d485250e331925b2e544ac7535af9133ac7da4a5398ee221257b94551ca86ad4c5a6835134953149d5344ac746bcd67612b2116a4ab1c9f2ce5221ab527424cce41a3a9535c71b94b3438af27556690bb35c9f394d29283693a69ca869b68e52cc9f84869212b53169a15e2cdae699a836a7a6913489112b52b63a090aa3949f2cc95848958e8b30b5315024f9364491e4a98c5a9664a93a8713aab348544092e4790e1a52a2aa5a98a8aa4ac711534b94b3436fa2d453a4a5a9a56d0e54e96b09b28af10e74b5c93db66a0da5a9a63a21))))))
(br 90 (k 8 15 0x3acd740c64408aa1ca811cca423cad40897c2cbf7293d5949d4ac2425d02539ca1ac4315c7b504a73152a4901c9544a9ca1c9c4cd94a7239549849444098426b29455764d50d3958a2b8498ae35941308cd35d1362a543ed763fa5c8b29d022050d15ee54e897274e53a9a41cb29454c53488a31ce53a89395584a26690d25dc34eb3ed3a1a434b94c2e90831ae57ea4d235caf22995208eb43f0235c20bad024663a26c3395aeb43c75bec89a4f0b127859f675e042b61674a268789723df675c244da267d9d71d63841e26254af29cab1ddae691f64da161546d4d54d115af812262548b23cad2adae811ae85c764289) (br 86 (k 8 17 0x728b4cd4745515e6b8aa8aa4a7286bd744f9671522a5539525469654959a790cd72a4b190a5090794751a391144752ab2a4a3acd74f8c708a2532143c43b1cab8118e4f8ab6d28a242122c8c294b342ec7a4ea1c9b4a89b35d1daa8b34864a22c84a4a83a1c83b349b35d1972a044d90f3acf2389120ca968fb22d27b2aaa929e430862aaaca7114192a3ab292a89095448a2948c315638848aa8a99ac72269275) (br 102 (k 8 19 0x1553539430a529512a7526a24caf1dc9b638590d56642d077292d4e53514e848b09453b5998e5266b3d26a8596672e8427ac7434e53a91b7927a43cc65da3e4f53585d945da3e539335ecc760d3b8597946d4472984638eb59a5a9a90b4b5cb294a9e4254758584b936955d8fe3c9c44a4e5498613ee165d87f24ca09f6bb2122cd445d8fe6110b378b339613294aa041af39144693a5093883492b07504998c2a0c2cfb40b147d91622cfba488b506b222d259490f5e5492ccfb8490b43c4349f9294e45bacfb74816666a094c8b1ca59af3093eca2494c52cc4661683b94c23ec114371964a84a7c3ee6a1aa4a32acc3ad4e7da4b0d0a6cce0e4a46142616e53c90f44ceb1d68b121434d21c8f274bec61424e29d) (k 8 20 0x1ae349c431d36109b8a7ec705552ce94f9655e1367527d2e21e7db1e929a8971cc9b35d161548b90a240eb134d90e6ba0429d2572a1a45841e669294ee522d0d38d367d90f21e5da044cd2119d35204d2258aa43d4e0dc33104e9459f69f159a3ae2aa9770d0748f2691055987acdd61f70d1f69f2ce260d2469d23ca7c898ea86bec613955e0c5859a4eb26ea1a3e4ce0e8d90726caf879592fdc6e51d6b384a740a09d58957b1cb33961209230abcaa0c2af395ae1d5360de309f68946887abcbb22c2131563a6a8934857a12fb74897408a703d91e510b475538c23a5334588dc3d2f23d817d9a443ceb348759a56643c6122dcb0944c2fb21067204d335435d6550c27594e45a129b1d244a1c50d1343c75435f684abd3a95))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x10001004000080000000000000000000000, 0x1d641b4a2410000000000000000000000) :=
(br 105
(br 79
(k 8 17 0x25299a2a8b0758fa6e8acec47c1fd4a6b92d12ad84a54a3493260a251603fc5d335294260a250d3d889112869ecea14a4b56c47d338ba1a7b14a8b4e8a1304cd15d4bd0d45d128ca9577131322cd0d504434b3608f29d2048d0e540ab49a90a29c8372a659a15ae544c89b1e124cd1333463a4f4d4244593a5dcec53a132952c2c4598e14753a2b2514f0d4664e9792921b3345494a2ab38b8c5a2ad70ee4624b332432913284c2e26eb17e5188ba94ad22ea189932294998e8a34f4bf44c8997e5dc5e120971f4dd2f56cbb48d5e4bc1ce2697a431775b8c9098e5192111259a8ce95282aa89594b312990c5c758fa1645cb34e9175da962621a90a963a14aa3b1d2f8493525a52d59949c690a5e89c5ca3b1dd64d493242a7455aefb)
(br 134
(k 7 17 0xfb41d1717222ce52054a60942294a14493a8982054a3ba4b1341c22d4a60b5d7733092a24bf03ca2516639665fa94cd304a108b52aec5da7626176acb34bbab29199a60b5d2783c7c7595929ceba083a902a7bcaba41df60eecacdd3347c52983413ee3a14e45a0ea55d829e4e9da94cd285cb0b1f69991d2ec8b94ee523ac72cd4a4e4a52ecaf44ceb4e982e3)
(br 114 (k 8 17 0x4994e3c91aad2948fa4aa10fe99296368e64c88f85f1cd1e5fa745595abb132a76690e274bb29c5d8b2ccd4f0952838942bb2649d24d155788b156931215091a6694abb055ccd43156b855a751f4564f0746c4756f14a43a3c8ea4f3f4be6e4ed274744595aa58f88fb351d8c88715a45a3e4bd1f53b360f0b08fc5d0b48c8b94e53667275295e14a57d2c9926e92a1ca32b449d494dd4abf8492f42ca0c7d194963ae3) (br 99 (k 8 18 0x43a5c44aaca3226455d644ceb7d913ae8a3a72aaa3aba9d4474ea8110b3a9148d1068ec5612215359991d92a8420d1d399130ea793a5d620d0e57a6410a751448d10e9925dc628caf2348f25d1245d073ad2638c83475078a8991424c9d616b90893597259913172e3545471134494247c7c7f23e7d8fb508874797247ce34d5493ed07b1c2cea4d43aa6b1f12c9a8629bb8e7226ae344d0b4fd218ea9424697a77138f82352f8fc4e2e2241fe3e90a95f6226667591d52d671d73d117265d68ea772f12f49d4775a2e9dc4d21719093ac414f52f2aa428810823cd754b134861615e6b484133072cdd67d95e3acaf44ba62aad) (br 89 (k 6 10 0x44c8fbeceb11d4d53b8f89fa6b1d2b66e93c2c8f93719e168b9d626e8ca371747daea7127285218e8994d4a19c94a22ea549d1d3ad2156b8c9a8cd5694a9d) (br 69 (k 8 15 0x7511b1549423aa72248f24cab22a0c913928f2ad3a9154951ab90238e6919d5395c8ad75a74cd0833c96123cd242d1f5c8c24e89fca47daed0b1f64eeba92c7d12a519a2ed3b6b88cca5d6898439aea724c9d44c2951260aec758a5264ab27627331af153f9291af152ecde35d13424485ae66a129d92189a957522644e43551414862644e766bc95158f93313b13132d75fc5c2acea468859d5291d642e4e895299a225394e8b19f6d74eceb49e2f35) (br 139 (br 54 (k 6 12 0x226748d64399a751268ab5c66aec509268308aa08f6ad0d74ed2738d133ad424c93a105095699a81) (br 49 (k 6 12 0x214893a8eb4cc66e6d32274a7a091435d32331124e9a47b0661824cb5d133ad093365e5284ba94c13349d214d2112a54546521497334c1274f681) (k 8 18 0x7b19a4e9a45111553525336429a8de8d0872fccd0cd419aa64225156b853912a519515568a52b5061ae93a2675a1266cbcea182d742412521528eb1333576810a746875215354c88d07f4492e428f25f9d2a52649d304cd408c41d26694c66a9d1a2354117f354c84195a5dc4d270d6209d25fc24d73accd408ec669762ed423355e11d234e4bb4e8bb4cd5a29c9d0cdb2aaa9a8de97aec93a1275b8c27519528eaaaa6b1f455024513a2e4fe5791544d334a55a38e72339ae274cd5d8454bc0f2e329d4a66ab46725e1121a87950a945589a76439f666aec53a6614a9accd768ab5d024f093224999c699112512295519a32d94d2274992b485a08f626f3521466c951a0cd3ad9493cd48506984d550259))) (k 5 10 0xfb2161cd4e5d8759fc7328d121768930a942247952a2aad14a5d95a9d14a4e95acd))))))))
(br 107
(br 93
(br 134 (k 7 16 0x8f26d6a46c646289aa88c58ca043912a22c9b2556ae91644fd334d4451ef0244ceb8e81147b3b8ef4fd5d4092a4b5171320e91ba49fa5a22d6b210b53b9469695f2f5291a0ab810b56d04a968aaa562a243a8951d44a9164bd1d3ba25515291a7912a4491ac1) (br 114 (k 6 16 0x8cccd2527e25e9da2ee196c3f87e47a5e8ba768361c4725eab99c1c97a76afa2f1f3462d525bd95931a99b35218baaf2326b1b22e16b2f2532128e36ef) (br 119 (k 8 14 0x12f22f5321e8ba0c932ae294d63c8834a897d8c629ce4218b092d45aa32948f2a551c6c8fa5e22f2127aa38dd0c28d9358e6e485591470fa193750ea628e8e0f246a52a354e368b98329c4f19cc1aa75797bec256a649a862ad5b1bc5b13f558b637d0e5e24e7650d477d84a98c7324e2eeb0204c28b9f6892348b528fb45c8b24236ab52a585732b48950851a54a16092d5552524240cf58a12147512a52b48f1064091ea1106a313d348895650940a556b13) (br 139 (k 8 25 0x12f438c13c8b54959a4ce26810b566881898740c23fa249b21c790c28152a4a8a98a6688146d6a56c842059b3509b29d1262926568a530481898d6294c1668a5454cd1d4f23108d21d4a2949b5a95a609423b02aa5e3ca254a479262948f5794e1e5424513b3aca6198e6484cd9192f335214de66102a121c8d2ac97a944791a24abe264f1826695a5905a9128120e5e224d6498a54384d90e22a94b52b642294692bc7b1fcab24ca76698c5656d2db2144d4208953a0489a849b5a881285136095a2b4a7669b461cab99a462bd430cc9354d3348e6e2b2bad959b09e53d4c478ff411268d1d649cbdf62d5374cc9999b238f875c8416b55a0a433f183334b6269529eafaa64192620c939d90f4fe86282cd255219989bc84cd8d8a0b27212f7094b58723f3f16da6a5a46cce268b) (k 8 17 0x4cc99bad1b29d41115a48b2525122867294bec3eca74ccb51138d8f281a98a5334c54cc4f5594e4e989a0eb5494a79f883cfd7519d1b1e444df69990f538675aa549e334ad2c82b4f2968cefb0b7d4d2f4dda37dc6d1f3ac4ac1cc61a434a9c34ad4899f69f8ce2b6363ca04da16b3f3ed751f6671f68fa271b1e48eaa6224c54f529455f647469124e9a08369a434a3a893a56a953bc849e99a609d22873b24c5054a56a4a628695ac4c99a264dd13af89387bec2fe8fddcab99c1e428b)))))
(br 98 (k 7 14 0x1211234ce6f171218784bd2984ada4694b1b77a8c9327e424b529e369d916243238ba6683aac1fd5e508458e6b510790abd56504b549446e124596a92bbc92c354713106a192f106af44e360a59094348d2a66a26afb18224931054f26d2a3babc7fab91722c97c84ef8790d27d21998892849ba3691a1e2965eef1de9f0a6a5299a95125c9432111260c3546fb) (br 143 (k 7 14 0x21a90a2f332bd1622cef51851d5d273da7713090abc6d24d572ae90a1aa34cd2789a2a53aac72a762d4a790850d12a9a5e4bd4ea3778af066ad61a77a8e271b15648c8b4cc89c6d173f89dc3cef44d26b3) (br 138 (k 7 17 0x5b51d2e5de4fa8c2553d5a9722ee3d93e8ead4ad2e6420431ad7b51aae879273753d47147237786b48d4324c7f242acc3e2efb1462d64628e5e55855d9d2f2fe2e0a3ad906918ae3594eef51d177dc6c90a5e5f8753c8fe3691a4289f215461d48d1fc43d1d4bdde46a8d4228c854a93328297bbd490b9564ea40a3b215683a6469aa361ae5eef27c74a5e84ab2538e699c5d6aeb22e9da36779d65c95ab3) (br 83 (k 8 17 0x56c4f6a69bc6c4f543495672323717010a246851d532b95195b3d2d44a5469fa2e8b8d843ca36096a52c6d3622d56a3bbc49d238ca36a19de92891c950d50ca1c9d1ba3925435433bd1b43eb614f86c8d1b43ea209b669d290c3474c6543496661167351c55acca31de086b0d4d1d59a430f4cca686b24cea948893a4792548d2b4b928dde90c8e7aeb16a66840ad4cd9092151d1646d530a39ec8d474bdde4f8592256126e1a43e2efb) (k 8 19 0x1434cc77908ef8991309f4bcf61069532a1efb578eb11375a2c833fa942268b27cef2427793e4d4cafb2654a84a8c77a2e10eef45c411552aaaa6ac124287ab4c0b2a22d4ac4a5e1a42ae0553116a54be2e2aa9fa7a267a99a9a44f4d3814aa12b508cb34a175a76a188bbacef28d21899f627c44d162d9362268b3f84fc4d2f4d54946525758eb2ce467da1ecd28459a928b92a2a8fbb28ea434b392a6ac11f64bd2189a1ea339666267214d475a46b33be7a93))))))
(br 117
(br 102
(br 93 (k 7 12 0x2351f2913a538a7529173eca74a95a7912a4e95a274292b48f1f64ea529540ba45688d2052a590b212a3bc5c469264795ac73c84cd0253a5525274b57498441c63becb545d2a27d2145d4e6911a5a897bed0f2d5174a8b52751e20521569c42562e9aa1ac1) (k 8 18 0x8ca7d398ba5f1318e8daccfb1355048b4fa4208f92c3d662265fa0e59a7c59a4a90ab6669d09f59a260b3379164ca7c90a6a2929a8a6b39294f4662e4cc3d3a9cca41cc9351c86e0cea2fd072665fa0e9f0fb59a4651c3cad4e91743c9f2cd21c69251664992a3a925999e4613044cd3e99bc91d2b50f27ede2549f1274ce4a7dacc41e8eb8a3b0db290713f170e950d1b3ec7dc3d665192747ad851e1aa4a6a9fc9c4fc1ea21178ca4a5fa0e9f232525352ce4a83c3d39948274b91728d59c3d079ea9c2e642639661e4c120e8cd349798e9aa653b167294f9274bf1a0b51fca74fc1c90cbee24853531ec62fc89b1c93acc7494b21569132ccc716757167278e8a1cd49aabab34861f0b))
(br 99 (br 93 (k 8 18 0x359f6810fb1ae263ec233c90d3ee421ae5e891f6870fb0df2f4488916cfb4091a439dc4251d43484a3b7507b153a91d0d7152a808a37e0d573aada8ac5d09aa845612209d43ac764a243154951a3ec84a4a8b90945f064f0754b9363b90246e6445e26a5a5f57226909df6d52a844a44b849563a91a228c227d5f41cef2adf644d0d1c649a67078b943434899de83b323dc2483c5cfb52a544752a2a8cc8f7091031d928508e275aa9133bc8b9e5393ec4cd3f506264765f094654a143093a62aad12e0f6554251d44892388c210b4da24731bc872ac7b109448f69727c931264f9d44992e4aa84d20f69521c9323cad097cd50d2a85a20b0284a2434984a225e7da268927c9721d4a2846b13e43bec2a8d643a3d02b5) (br 113 (k 7 18 0x4bd4a4a932594a55d52f0e542254994d5822849512ac12e44d25e85d5c529827b13315506aa4258555c7b45539b889b5044da835524c7bb189724c7ba39d41ac7b2cca7a868e26cb32649525ea19c99c428f61ad5559cfb5c936478692bc9b4a8631ac4cd2f89a9286c5c4cd5789a4709136fb509329f1424964e979df1d053999211e44bd4b492e64a247138b90745df641c89bbd178487925532ad) (k 8 14 0xfe3593f474bc26d3f072cc7da268492644cfb24cb3a39472cc961d4b23f8ef2123ed4ab68b2899c87da948d254992845a916934fca44fd6a4592d84921a08f627f132268ca6c4c96b0749cb32469da5a8ca42ef568978fead15aef2ccce24e919de1ae5f135243be270d06b77d0c56ace8e2662fa823f91ec7c4c52ab224d3250d134f56a84bbd278e88b2d5092645f24649a3c9fa5e83a6d3f0b109509264c92a48cfb2ce8e51d724bd270ea289326314c779cc47abea79f7331de4d91f232cd5a267073ed3e246ef3ee3b15))) (br 93 (k 7 14 0x11310996a32224792849b204bab52a0a364aef12f14e40936a377d9477d5423484a7685cb4fb4bd1977a92950f28990e4a8aa2742aa56aa10e5093b956064b1710e4e8d64aaaac0855b6a3b350aab6a3b0d) (br 96 (br 142 (k 4 6 0x42ce326ab31252d53342e4f0d) (k 8 24 0x71a1a851544ca542548977cf5334d448d3f4ecfb44d254a5de9a8349730d4d53f9388d5062e252ef979592e4991a48d9c90d2ca8bab7254f75224689a16ef14786c9d2f45f3614e85bbc7f2bcbf4bf1a10b29c8ba3bbc939deb325299a5f17bf83134791a2685bbd3511a94a6717071a174777a2f2fb8871a16ef45cb3b19273bcfb1c694c5d2faa99c24ae3544acca54129c949c64fcfb538a1cb53585d1c505c648d4f3977813e26438f24a902e31134beaaa3ca5338b9d445d35b1af20c8634d581535192264accc55c6577a6a59cf53a21b0722650666a3c5d2641d3324e83ca428a524c8ea9520e9fa673d2fd4e10d96a329da6a94bbc96a2694c1c9eabaa4a6b2f13b86a0f2785a7c49d6624e6a24a9aa728c94391cf48977a2e24644bbc4aaaa92acd174d6522cd4314391a324f652ef4d6170f)) (k 8 22 0x121077a1a59a6541425470b4cc978ef4fb8ca709977a1a4a8e90e4891a4899c6518c70d0ceef25434a2c8690d939deb312a5992c5656d8691341dde599668e2cc85a768dbbc4950977a432fb88890e62f8d22a9bc398dca3a2ca74243a4d2b6a12990e64589929c8ba3edc41d130cd0b408e222ca34489a9a56d42533a90d21c73b5364a1ba12539164ce6c939de97e3489a5e4cd542650997a7e9996d22e27714f86928ea1946a713e9924e13e97ca54acac9441e52a4a4a97c261e9d0ea2168a9d47b4ee1e9c83aa149b2242169fa774744cea8b25c8ca2b0f4e5de0cc631cd1338c45932a3132974f89cccca1a26998a34fc2e1ab9042eaa8b254810ea8ec5525296421cc858751149d29c86398c689a2dde125408f2259329d59861294992cd2ead09d5251529d3e3a489c2c8da16a724b15778a3a3a4fc2c4fa9e1ab5)))))
(br 119
(br 95 (k 6 11 0x4fc972330f21f090e528d0b26e131b22a22c5c94aa3859571d093859573b21624d363990e52a3ab30aec1926a3a5285c4c60a3a226b94750923a73518adc4d371328bc6d2ee3) (br 96 (k 8 19 0x5d9c69523671a8c3ec5d9c69ba58e32ec5da6e7a9784493a20a6c4d9552b3b11b7193b132acb8d5e8729e38d0b3ed1b2b27dd54ea3ecb348cce53d1746cfb87862912a326cb342d3e5553531676b92528cad211ad4a25294e4aa22ec5494b52d26396b9534896a54c5554b5ac84a90aa0a2c4dbec99b697522ec55549f5cc4ca49252084a38cbb2171b2ce7a1371b38d0751c4dc2f5a38cb342f3e4f53b4e5151c7254b72242d7151d0f2ec9bc190b4b6ea38cb33ec9bb38752d4c54552dac8c72ee5e0bb8598f2ee36731c6af26d462ec6346c8328c4ee3e96a36e310b38c490544164489b293246a6d2a31d17075aaae29ca1f1b1069492987c2d0e47c9ea4a948758f93b551c68f96b3913f4595f4727a96a9a94c2c9f0811149b51aee2709) (br 93 (k 8 14 0x16a469c7094742d4954d91b1321226cab5a91a7304ad64555b62626e3a23c4aa6c4523612ad2a64be867192a25e90a3eb4a255924a791f692ca51989890a5e89564794663a12a51a6e4b65f8309f9925f411c67b84a943592a74890ad45aa2c4f91e469474130234c9431ca32851224ab222495205d234a96261464ea245a50f2d52a538b543d3a449a42552f44cd2a10e244cd28d24a13aa32865aa58485b55d0f4ecabd653d2da52ab32107b126ae2955990c4c3493a52ba55ec5) (br 98 (k 8 16 0xc725c72a722ac8fa9e8348c937d843d4b235194f8d9c6af11b38c55547a7a8cc73a8a355caf25d3e3eca38788ba8212c853d4bc87a1ce99dae4499069c85198f1fa3a864dd394a61e9793d4a5374549ecbc41a8e4fcb61627b1f45d2f4b5259d88594a712e56643cb92533914a34972a4d551514234b96363953d2bc970ab8f90b9ba0e8da8c3961683b1dc70910b45e5a1a5599ea9a03087a95214b53a9c48128450ae6aa484a318e9094683b8852d0e5c94ac727464d569d8f645a96718ceaf14a509234bd72a3a388d11b09224242af2846d2e2a33aae56d0892e4a16393a4256a699c89096aaf1095794b52972a325c57d5d3f13) (k 8 20 0xb256a3b138fa7aab2123494a4eca8c75358f8b59ebec9b16a5c83ed4b89a469b13673172a0a2c5c9ec425724692a50a8cea14256bec5294256c24992d49a22c7b1cc9b2266b2ccae14b09504518e6992b4b53093b1415291a4a8872264392b2d545328494250d6a28ca0a2c91a6c5f1d1324754650936671649dc3c45ab5130b1238e9461f651c746b4d84d94635bed72849664255923a4ca12b985c541130b84a4a2ae9d917130cca828713634a55218e88cc755526e2684c2d155a84ca1f0b4257293113474a7a0e97a263caaf3b2268e9730b45532172995747b53ca0a9f3b3788fa7a94c2c8fa7aabcec9b277072764dc4e12136ad2664ae3)))))
(br 125
(br 113 (k 8 18 0x27d4f6289f52c8552b1c9d04fb1c8352a8c6393a4ba1c908ee868a12b43493e6b28c62a0d8eaf15e9093647c9b509334b54a29696a94ada3c740e22bc555694252abaa4841abc9b246b2a5aa5c1a5423aa52855f4a9337509ca47675266ea3aea871364091550932235555258b3d0e2509324754aa363c249095d5241fc534f91a42932419374b2be57a3e871499ba6685a0e8fa8c1e463554ea46c858e07523642c78b86714690c749f59ae490a1a848a5142ae95a5054b0963a2ebb0474d641abc26546b926d8e86a2ec1) (br 99 (br 93 (k 7 13 0x23434a3a56a54a331423e2e112b58ea6ca094f45ca0a7c99c7e26a50d238847512951c4815a91a12a408b2a49a54226d5a48d1f3a49b4552510eadae8a4d054b0916320492282aeae2a4a061208218a548f2b4b21030930862a04ad74827a1e95234972948f348ad294f2cd) (br 98 (k 7 17 0x14c63216a344c54e12284e925d721d4b96694f898cd44d09108a52849723e60a8cb3178a52847a2cc96334b92cd1c625336fcd2b2a821c88a45d1a53c559bc7f07e45cd6af47cea0d2751153511250a947a234319d4962e4cd0d6af2cce45790252831cdd4f45d36424852bcf6112a5031448da4bae5469f10244c5c8de873368e2e4af26e2e832428b9725295e294552bd9a4a6130f) (br 133 (k 6 11 0x4dc2b56645956b79fc3d8ad4d9668f0a62a69b898a5255469f2263d93d918b951894ab5671f25211321456864f4cd998b933487519670f19b07) (k 8 17 0x55182690ad1fc6b57a1d13165237063dc24558a59ee7684a26a5212579822bc87a89251c855b34872be7a4265228cab106918a551abc43946b90d2319725295651c4c2d506318ad558f651c24459569aaa71d44889a94b9116558f6419fc9a226cd294b912c5f2bc1470944d4a28d13485722b55e892b8276672b51352a249a95e43c7443c7b5295b0923acd308ab1ec834cc578a350513529724953d848678ea24d64cc5c90e653a45c92357a0c632ac7b0a0ced4a28d72294b98993d4955d848e94d4b7a6b538ea24eb1f14747d1d438e92cc42a8d7228d3360d3621e8e90c22506919471f578a32e49b268519d2b913387a6caf2b88fa8e43c756d14256c24c20a39da6c872bc5c95a4fa8f095b451a668fa8f1d358b923a8710691abcff15)))) (k 7 14 0x12326d2b174d50d1dc9f23e294872529b8b92f45e1b13424545d2b4a724e5595e4c51d2614f5491251a5354e8ce96a36819089ca6e1a48d42e0f2145939204aca0e31559409a42748a468d297a3e798b8579244096429cea1c89a4e9e61acd04aa5e89abe2e14e4dc5d9a8ea12c1)))
(br 95 (k 7 13 0x47d2f2371742c295063395a398ad10d8ba36a522ea7a4a977287f6090d4e4b351c9c46ce525d4a56c74102a325d4a3993e0a52b4c13da5e2f131828b834902a3c6c3f92f271371ecfeab92e50e668fc5dcb0909745d3eb9) (br 113 (br 98 (k 8 15 0x692bd132942cd411a4a59397249c9f8991f44d275791342d8e44d766f12f49d4a25b0d486265cccc604695794a5c91f938b99184f97321436272513e37967276add6463cbd21939211fd2731c4e4c23793e9b8981fe268daec8ca5c9d528c72749746d73170858f64d9761367520cbbbda548597799136859778511236ab23a8d24694a235737113d28e3e91d258e0eaca94ab2a2a46b1c7f55caaa5a38d656718e5da67138b82beca9521c1a50e2352a3aa844a942a3495cb09) (br 93 (k 6 10 0x25e610dc8ba9e4d63a44d4384a2425d4a4dab414144e3f090d6426b297a27174354a9504aa7a899a6128e825e2f13133899bd1d2468f8ae93e270952936a1099c4c4ac262e474af869cac1) (br 99 (k 8 19 0x2941667952a3a6097243d648fa8c99a3a91cf4283514553227a28e2ac1decbdead9f84a4a42525b1a6628c9512a51af64be66a5084d470e9bb3ebdabc3cae60e2bc4c9154761299a4b1f939410932d96652a547b28299933591e53d486464542cd4a954bd218b93748c57a5e4bd1d4dd47a7873bfe1d9f1518f91747cd61ac577b0974754a92cce273b25e146992e60e2652593893a6533496261470710e51c9c9ba4f1384827c6e4cd644cd3e47c4c4c8c32f4862e9b056d04c22d29aa928ca52a530490a6a29ae64a4bc939e42b63a3483b52953575731f1730716d4652725937134cd2c44c9b1a48ea94b94c8a516699379134770e26eba2761cef6b89ca9f5bd4913e2955a8e8a128dcb1f25a91d1c59d598f94689c9e130b) (k 6 11 0xa3a7226727266c6cbe3b0d25e378e64b8b63f89599a37170b9426724d91f48d1b4363ab322e2367f26c4bd5d339388da1e3a41d2f4751f49d5ee5)))) (k 8 14 0xad3945be3e2257362926a31420d2516056a52d2f254a35283a91aa12549ead439ab499a948b92d4a53d9dd0c14a8fd75254b65e3154674c8e1266d8b0ea31a5255cbd1710643537231774bd1799d2c97a2e2d51791d0c99a52a88a198b092d517c1917b68b574ced9abb25e9f97b24c49cee5209e1fd834a53d13eaa752764d9469f6294b4ed230b5c1b3274a832f2769ecfc4d94a6692f999375353350e53172669fc8577131165194a2aa56a6cab28e4e2b34104cd2d234d92651a7c509164a5215aaec5d8b5265414dab6262663da2c3c94c6f2d499668992b5730b))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_3 : ClosedState 0 238 (0x10001004000000000000000000000000000, 0x1d641b482490000000000000000000000) :=
(br 119
(br 98 (k 7 12 0x3ec893a52910e69129a69f4448d294cb41d32b46d298a8c725d4717c879e827c754a8da71286aa1427596c244592e639460f48352612a50871dc9f51a064b94f27689a6aa7d1c5714a971165ac1ca75d966b9) (br 96 (k 6 15 0x55ca3a7a765aae4615711479ecad2f46d298a875b290a5ac2414396a7691a3e75155352d68e21cbf28d3e2d55a29d76eb15d664b24087d1898e5c436902a6e150d4294d4352b5a87d22d4f2d5cb13) (br 71 (k 0 0 0x0) (br 92 (k 5 10 0xeb214551946d3527c53889bad3fa3a0e911168494ebb20ea3) (k 8 17 0x528e92b4871c6a753d094ebac48c6c488ff0321211240bad090aa4a86e8394e91569328b0eba38a583a8c728ea48830a24a722c43bed0a2ea0e23a849ca89244bf518893ec48c24e23ec9592251c24a750896a5e8fa6a254bf28c5fa1b5f8ea9410a459d54b470a34bcbf5293689cac44d79508bc942a5448a11a63a5395584936e51d6592453213b44d121cd0444d1294bec394a544942224a12b923090754a82e8c43d25d4a4d97e48a644bca328612475093ac91449843ee263990e4d899758bf4be127f1224d90384a5e5fa9d5ac710e284e5164ad63acc2451226cb32268915a954c891555092272b2b4e215a3122d0ab52124253b2434f528ae568a55653b2b48b8387b5388fc24fb08d296128e8a77591548ab5071d65392f4f4bf849ec23ea512e5f24612a312f849f68394653a844a895848732451956ad58ebb)))))
(br 131 (br 117 (k 7 17 0x2852112a1134fa1a4ad1d8d14e4ad553a484955285394b212655abf09f5fae4b521a9089529d7b5f85aa66cd29d3ebb2a6868bb9ab04d316a575792a233aaf412d6aa282bca25335651922a4aa6469a9cb5569414cc7f1bcb529d3e1425686f332d4a1a9d76c7) (k 8 18 0x4fccc53c997292a9993f131134bdbc4cd2f3b28c9f853a66e5434fe8f9331464aa64a74fc9c2db3350444a32b505faca644c8de45955266825a9a45a942918985acbd1f1199f86f3f9553952b97c4d4a2ce2caaa8f98b412a691a9c486a697a46899477913e97cce4e0d28c92b94ccc72a6a4283550d0d47cea0eae5bca64264690df1650f3e4da4ea724eb566b1c5185395a95a941d53253b358ebf266c596a1268b4ccb59d8cd2b4a52443722d4111256ad626bb2e4121ac9d2954d50d53d9a18b67eb24c9369db358e31d96fb18a5c98265844d826698ae55564ee3099116a7cfb162db5d438265336391ea5334879388749d7218b2126662b944cd4a39a82294914cb1e26d3)) (br 95 (k 8 19 0x4252716666a1a4f509899332cc81a6659ab651d218999c89f3dbb08b5395563933576cf432ce29d9f426871b23e7e13ea7a7854686b9a269fd1cc18c651d9c4268659b1c31e86c1a9e3e13f6751c4ee8681b1d13978a794e23e670d1555b5339092d4ce1aa9c4e4eeb07f1028da44ea24d2a2a96512733a0651a54439369dcd53a254991d55a28c7f31d355958231e2acb10975a5e47cfe4252f5194e2569091659d3c4ae4259a274111695a9c22cb395c264e0cea70a319ccb95c9e06e3) (br 99 (br 147 (k 6 13 0x14a4aaa672a64299468b2d5094cc26489a0959998a544d5584a7f2b24251d242cd13aaa5629d0969913475d69ac7c305325a92f526670d) (br 151 (k 6 12 0x4cc99bfc4c284c1316264759d1f29d3b1ad2c73f267294ed9a112a0a333f159336ba9eaab511332d89943395492872b2baa4c7e12cb27a848849dd679dc0c1377f11e26b38506bab8d55673ba3eeb) (br 143 (k 7 14 0x94a26b54ec5ac74669229919aa7155958c2d8d492c73f2ab5d9e84ca549ea3ab556c252105f44ca3848ad224a14392148a764ed4a27ea8cf52166a6a4f5414ed358ebec1a529899328e94e4f612d3021512569dcb35a84a9dc5f2cd320a77f50c7b45856b354e5653d44e121ec52a7b412b642eb) (k 8 15 0x66bed1944cd332ceb21232e2632cfb4397f759fc489138499a539d69f0a1d64d24c93d21c4f656cd84921245af0d2a9d06264552b9d83990e4d894aca69b19194acfb9db34484d2bc9122d4954c9338cc4c456f25390d99955436831d01b95a924b51d4a4b0cae7a18b2b3ed9a4ae270965899c4d3b21c8994e59a95a60b51f94133c4ca7122c19663349553d0dd73f0fb528cb3ed9a3ed4329e122567326c87266fb0a1b349b34d8ca52aaa48cb95c2495cecd39f858cbba1cfdd75f0ebaf9133f93e0be4faab132cc9ea9c9595a4c93651e26099669a6c6a48959ad89556124ccb354e76fb09989a5653b4e7f57)))) (k 7 15 0x16126c8913f66a421fd2113284b344faa699a55972b0631cec681a674f04aa9284b2c9995acc66a424a8c186b8ceb212434b39388988659a5c89a467f21262a8d3e23b415750909f51d9ac5ac6334e952e3a848cd4864ea7699090ad66a3a84a9d7613f4f966264a34644ca9e1a29e424bb3411eb296b3f24f354f966c1758bb55cb37d8c532dc71f)))))
private theorem closedC4 : ClosedState 0 238 (0x10001004000000000000000000000000000, 0x1d641b482410000000000000000000000) :=
  (br 91 (br 101 closedC4_1 closedC4_2) closedC4_3)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,true),(112,false),(106,true),(148,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,true),(112,false),(106,false),(103,true),(136,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,false),(98,false),(102,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H2.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3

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
private theorem closedC1_1 : ClosedState 0 238 (0x4080001014000000000000000000000000000, 0x504521d4509400400000000000000000000000) :=
(br 123
(br 178
(br 140 (k 5 9 0xdb34c93a5e879279ca1469d5caba267728eab8bf89a4c879e65daaeaf) (br 156 (k 6 13 0x1274ec8da26d8a967f0bee16c6586ee989c150c8534e27570b12ecc533cda55f0a67e923ccd355e6a46d8b44d3bb88fe9114b26e269d97626d616d8934edc6c72ef0f) (br 164 (k 6 13 0x13b2773f5bc4ee7fd51ab2c4fb2e6c6aad2ca3c9ccc93b6f4919fade36a4e3fe7c51d9f58d6b5d0ada778763e4e4eede36ca39b71b246c6666ba36d434bd3ba5e343cce336ec6bba9f0f276a5a1ec7) (k 8 17 0x49cfd5551d2f4ec49a7761286a3a5e9a93f4d46998ea14c849cfd475552fd48114b354cfcadcd52fb0e64214afa39224f9e6b8ac223459d84590b21488212ea553410ae91a4db190e09567310a99fa5ec2a7633ecaa9ec0cfc9fd0d3b46ee20259fa1e8daa663890add8d8b5dee2409774ec9dcc6bac0aea5c54160427d4b2149112b23b1263bd11a228a2529035d5d4baac55250ccaaef41585270c742a97b1153751314cd747251d3b7249dabbb1152aeaae9da8f3152c1298a588a9bad04b25758b46d2f4c5574ed5551c9fa36abaaaa3e654b585813cde41b67e97a762ab432be51ee62d6ab3f4ed1bb884690a59276429b45284aa90b712b5bb92c4de96379a08a957662b9))))
(br 157
(br 154 (k 4 7 0x48460d47aba4263ce45a98f49) (br 84 (k 6 12 0x55ca091b791145da8e56c84506f222a4298a9246f2446ed4121be88a9f4bc5d922deaeaaad06f23910224cb72eb1e31d4a4688d0c8c72297d1774116f5d90a241a6914acb72ecba5291a23582b1) (k 8 17 0x189179beb13394c45ca724e6f34115756d613373f6c6f25871215aa39de4f89f228ad214cd50d4736d5ca7b1c508b2919c83beaea3ad77962cb1d9c506f361167ab845b0ac739286b0e268a0b95ee8a6c6aed2de4a2e26ab711452d6e2beb029894735a3535746879264b95298f7113ebbdf531bc85dcea5291b57514c716f5e44529571ab98fad0c11a7364faef7d9c95b514c698b7108db89325c98f7928a63ce7135d0b72b4bab4ac6af2d4ac6722b4b5c48d253d8d0adc3ae75d4c434f0f455f4be90b415c85bac4ad15ae4ae4568ad5cd1513210bf2435d2b459556f2989328131a6396a48e8a2d6362e4b5091479a65696e5cac448cf6d792295b1411b831ecd3a2a42639229cde712244c6832b531c5b9266dc86822365db1427cad2de34c493fa518ec4aeea0de456a8e5ac86fb49)))
(br 143 (k 7 14 0xada9e5ccefabd053152455d76ad9e65dd89aa957a4d0ca493290cd4a1ae29ad8c3eec6a7ab6312ccaf371526aa1f7555bd4f5255ba0a629acfcaa87ddc57db1acead8b8a428912712348bcdc5314c971604b1aceadde531504bc9b5895c891aecdb3ed5ba4d142c6f3282aac4c71c8d761574fdc6a1d8d4f44c90bced629eaad0d675acabae698a7eb3c8db62af634c5457dce4a2aaa978c14e6834b) (br 164 (br 88 (k 8 18 0x312549726798a8f19a5c9a662bccad3044e7a297aee2d46d8de568692256f211b4a1c49d443cd2c858d1b71215b8946914a2a7ebba5e1ec914ac5f972ad3063dadf125d3124493e54922515892d54236c5698347313234bcee49f14508fa2e43d95a95e24ba2e2bbb6c33db65d5ad4724d1bb927e3033fb8a725c65648c9fa5656e26ee93eb47d8a2b6c8d9bc97a8ab725747348fb4acf3509473b87dcfd2b49e54698f32bc57b068e55d212d5b655d9f5de461d4b51b44d16d6e0b6909748d6557749d0460d1b56d47ab92228f5752cb1c6d6a46d475be1f35) (k 8 18 0xa3b5a9f28a90cbcab92263a422284fd5cc72149166d0427d123046d224cd3485b99e5f982891a4cd578a92dcc133427c8abe8a925c91334ba89428a9244b93044d328695a8549826911423c853cd524895a8d0af2b51a31cbf334ad2e8bf304b92284fb04cd244d2891292f1145498e4895a66a24738d126539e65b93e24c40a9c9727d8217e609a78d56922296aea369396da52836321d6a509d4610638ef7326cad2fd529c856a347b12231d9a60d049f4bc27e8297e1c5698283127334c1a0a5eb744846b04912b53907da0a5eb9308ad1f69f1ecca8ef2f0c725d0a4899b411cde4a1a56236362bcb929cc12dcbb7d83493e8f2bcb7598488f66397242a6cb52dc42a7dc613eb32e4b52fcb716a5f96ea72144f96eaf285e6c5)) (br 171 (br 80 (k 5 9 0x1610c5ccae5312a4a2aaab093ed6a5e98de4a3985555614d547588b1bc98b39) (k 8 18 0x2a4b8abe9fa8ecaa6ab12729feb49cb2ad6a628d0cf34cc15497251d3244e734122669a569f4bc2fc488b251d53412349f4bef21f5674671a0bf3050648d049f19a52a6426e82b94651226222a6479224b9464ea62a145e5ad589ad4c51a2a539a0a5e262991e4a0a5e46aa5394650a4d0c2264851623910a56966f219b10459b8a8e9aac48d5049f15a5b93e859c897a7f7913e85449136b52f1c669a16325b09923d721225f99a999ca3227c81428b10e4b921552690bf33d522a4bf2dd361ec9b7798e4ad23179bb962a0d0db64f84e6f377634c55049f59abc0b2369525d23450d81b8eb49fa96a2e553558a6252d2b4f9435bd8d4ad454e433e72a19394668a98e849cac37d65535bb860912b387258aa4692649096254ae4b1ce68293)) (k 8 17 0x556e38918a3aae4a95e4aaa568da8e2ba54cfd2b51ec23166227d772c5899c93f51d2b52c8d963a5d0451ec6afa96aace49c947556e254d842c67e95a96a1d744fa833149dcc6da564990629d2b24e46185793156618ab32e4b72fde64e55d52df650451555b8a8290e24225a9a0844d0535e4962a9127a0aaaaeac290b425853562e6431cc3ab721a0b42a2abab0de4aeae2b0a6b19c08db256b317ef33ec9085cdc68a4857953d47aeac29ae07724ad1b1f723256b317ef353c2a6829aabaa289aea599626425155dbc9358ce052fd5853e434152d5d4d54512641a467d96679e3f3a24ec2a434146448683711552cae290ce53113151d536129695d76e6af))))))
(br 135
(br 113 (k 8 14 0x2fcb917e6db045d97e8f46c36c245624091a629526947854e65c52444d29c5f99a629366196de607b2352eb12e458a5e6697240a9cb51b6a960d24ad1614c6f28ca721214beb6a3e343354e48de4c5a4947204ad2944650252afcbab62d08de52cbc9ca32a4b6eca852eeb0a6a9cb3eca9d650d5531557988b92a5394668a555474ad3758458cd545c08caae2bede5972b78d4d44f98675a62a9d1c4d59a90dbe922a579464a1aa6a4a33632c39f654eb4e42fe7e9bab77719e66877654cf5fcc6ca93) (k 8 15 0x285712969fafb61554d298536cbfbc8db90d24a7a9697a8698a32a4d9491a87571d655d765f9f66b98e16e48dc4b8a622cde43acfb5393f50d672ff323cc8548d2493a6339186a19ae63c66cac5057b35e66087da049f22d860b13158649916fb48c61aedde52c2dd8b21050b0c931dd4ecd292abaedd6186f35f83cd5e4999457ae78355c5e542a4acaabaedb663d1ca58b136ecab7866bed2b139b294928712bc9125cb0d23292b2a72a3b6d0a162fb4ad2325e5895ec310651d2691b6d3224258a5efb2a6bb2c6abb0621a8e29906db48d6ecf))
(br 134 (br 143 (k 7 16 0x362dec4cb1334839e65f90e58d2436d55b88174f3710ba588f2a523491304cd18266966f236ceb625a14c98d65436ee38955436d7f795c92f548a52b795247c52bfb92b6759b789a4d145168e36c813be934b) (k 8 15 0x1652e2a11b65fd5c5fa7f491ae61945c4957b8a8255e92b115e549726242e68b714c676a48a7d254b4fd1b1f7571b73bad863d6d4b55d1bb2aec3ecf33acc72ce5fd1c639f66b96297d6e9218e75ae279ade31eb689bc84ed314bec2aea8b795c4f228f4b55d1b51475d25315c572c524e46cfeae91baba7e162668fba4dbc9daaf47a28db4fd8ecf1753ae9224d3128f3b08966a5e58d267e27e932373b31a7598e6dd26c650d4f4fd49ae8a3a6379524a9161548b14bd41bc8bb98858e557d2fd2fa4cfeae2143a92231ec749265811063ae249f89115285a4de52b4c64e1b9b8b2ace84f9e7b96751227cb24990ac0de431c8b3aee2d0b12992a45557956f2a334c5c4d268ae3)) (br 131 (k 8 16 0x34c759de4fb3461aaf212fc4ad8622da65f9526b93e778c355d3b7dac46393e6b9e62853b12712348f35ca324fc5794eeb31c759f757155205d67d9e74b1af1bb28914acd73cc44e7244b128cd96de30c9746cfb3cc53861aa72152d5eeba3b14a5a8a90ac6ab89b24e3626c4fabc8b6198e4bc9091654d1c8dd95a6cf08ba5aae22d2330ab1a4231e9236949302a78f74154d2c22e8ac0beda6314bf116d379890a5ec71e6c53349798266b4dd71f2ae594639a7579fa9ea3957a089cb1e766254946491a6b396690e4fd57589499791f55cd32929da3ecd2772fa28d30c34b98e69d5caba142e4ad336f2c69634919e639d71f909494ec932829aa7242a932115a69b3636e3) (br 125 (br 143 (k 8 15 0x16f61cafa5ea9a76a4b4ceb13144d3baaadeb58db3cd13ad913a9a933f13590d8c9a9654c5a54d5499fd5c34ec675ad658ece30a36afa9ad9571ab8eb0ef89ae3574ee824d6aaaf890d8c4fa426db8e93392f2c485294260de70a4bcdb718c1334992e55a5e5892e742334c13085e6aedb21ccd19e2b59a5cc8460d251262d144beaa113699d7470a3adc8f4495a5caee825d5451b660ab489a77739c9554e6934b) (br 113 (k 7 19 0x2423056ab1594c50316e6f236e721635aaeeb121d2f484dba486f4bd3f23ccf25f56236cf27d2fce8479e65bd271e292b11e487484dbc08489e6b11ac7927c87484db4bee629c5aac466d5c874bcdbb29dc25c8b49db64f93f5165e19a5ad2642851a633d9a4396222db693056c85a633d2119a6da42979f921335d64fd2f23e4f3b) (k 8 15 0x525354fc56ce46996adb2af4528b672ae50957515359cd2c34e72549574fd1b174f316a8fa494955cb5508d744d2630cd734e76b1054d1cb09673ad31a3d24ee525262a4b95254230ab0d255e2938565f3a2e4a4ea5975845e52b50a9347c093f55d1b1814c526227395853150a9347b2aec44ca62e6cd2c4ee44a5608b2cd3739605415e43ad374926aa4d84334b19c879b34b14be927729693a7eaba26ca1dc4f95e89adb14a4a76ab9492e499c293f4ecdb52d2fb0851561c0abd3bcb89fb993b272cd2829ba769ca7eb11574db0acbc852fb798525f615cc65d859089958a5e4e59b6fbc9411125d8ca95b34a0b6c479424c8d39dac68e1fc9fa36a594b32ad436e72b3a969799aa1d5ecacf))) (k 5 12 0x18b3f3ad4bb2a4c52d395da8456c25ee25ad54aaaa7214c67eb1ade5554f9c9d71f))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x80001014000000000000000000000000000, 0x544521d4509400400000000000000000000000) :=
(br 134
(br 141
(br 152 (k 6 13 0x3342865497e61d955b878b92a4554d4a55da56cf1e630e1e5da56e30ea4299a5952acaccc33d5e49a7642885234a5a48c134972c5) (br 154 (k 7 14 0x9328467abd411470af29562d0aca4994399b0b02a9302b912f1a6ae24eca2654233d5f6918a59552314a9095588fa409225d93a54dd46a34ab15952f0692a491589437516266a5ec50b1204a9286eb9d248604dab133451d5b58dd46695bbab14ba332b4d8d274ec4cd275893a62e058349) (k 8 16 0x2bcc08b234972c52b6a39c78528e99a145854f4bf2ac2d5c4dd7e4cdb666a9697d945ca12424d72e579b2cecc4b4a3354bbe8c558475089b089212b334bd838d5b72a26697a14cd276b1a4e75842d8667a50ea42e6464e66a5a4e97ab683e3460da6ca2a42dd8a2543a92a3e9a4395893a548d4255625093b2cd95276978f789629525d11a1e891234a93286a3e8aa2b6a3b2ab12dcea490af26d8a5093a7197e54a16ea2c39513b650bf34ccd71a154b492ca2bd3b595b6979654ee96125a534aa55949d94733e6e97aaf750455f48d6297dd28bbb2b06935d)))
(br 121
(br 143 (k 7 15 0x154972a6bb0b195b4c336569b8bb33646eb15bac8b735ce32bcbb1ad5b3ae825066a2b769a4cfc51ceba493f17675cdca4ab3350e35dcbe8b631355d9d6283354fd2f4ae8b570b8de4a91b769a2941aa9699a858d155355e3217e6698a851245492f4bb069333) (k 8 16 0x2c28cd5d8126b4924ca4a845267e2bd49a292f87871584a2d24b91733112a5fab2a5c645267ea59d610b4987cdcac94b2fb28a0d9455cf2aca933126f1917687cbd23bc897d955d55c50a5e9aa473f43edec526eaaa828ca4695ac40b962cfd5798a82aa85792662aaf31a2a962aeb9cc632183494c5455cd4b9b949314bb5066a14b4555ca15cc8b95d1c918c530d3f4d5238791617f3f4b9574bd0f4653548c5266aa15da56e32c2255554d5825a5611724c8e257ef3414646698b31ab8b4947a08a58cd941363dafccdb2cc4a2d550a0aa6292a58d653166ac1054a5535155829317e5c9866698262a146ecb636ec761a49315254333))
(br 131 (k 8 19 0x4ed572768faae26612ba91f5cdc48fa1389604b38fba597e97d04a2da484a965a475d066638cd7282d38f8eb3ecd39bd94516665165638e5f6125e314cf4cce3a2d74959d64ad23a38d36784ae8ad38f92f48dc7591625fa5eac871a673b12b1ecb8d2da675c7d57a2d544bcd38fa469b85f99a851064f9aec10c130d3ab1d8667490e34cd22a28e3266eb4f8d36b84ba7ec3a3c644add638da613ac113a9913b611c66634cfbab95551cd79f899bad2334e9735) (br 151 (k 8 19 0x5899a6515475292c555489a921d4c523676314d2314cf578e38f85796ec5284a918a46ac49227650b8ca5c7ccf751861dd765098a578a918a1a9a427549424895d95277152a12bd6e16ee333cb1b15332485bb3c5d96ee30972d93abcccccf610bb2c6b6628a929454a842ee8a9faddc65148f52e3e4d55599974212a15d94a8f95e0ee2d95e50aeca2d54d718a99c3d6e711b6899f631dc63155e36ce344e3e52d330b6315423b95ebb1c67da7c69b5c4d9b6999870f5b9ec2fdc65798a8f8fb282a2d548f99e6295ed70cf30df6999b70f5ba1436e9258d2b71935595761f6959dd8a0bba2ccce33167636d4514e5ba56e33150a36d5e2325fccd2b50c5393e9ab4cc744cdb38e3ec113f7da5661887a562c765a2aaa8ca1493ceca1718db38cc3515194d4a1998e344e3e99) (br 161 (k 7 14 0x2c68a636969fa66bb2aaada4e99a0c2ea66b0dc4999f7471454c52756df70f0fb878db4190f9d8ef36e3e36cfb315263ed5ec10d33ecc35393a3ecef5495e267471f691c3d6e48a142a4b152d094fd7641a8e878e344cc70935da8edb3ed828f1334d68e41a1e43cef3ed8299) (br 96 (br 181 (k 5 9 0xa4a6ab12ecc526a51557596926912aaaa6a3ed8a932c255e8aa4aaa852669fa571f) (br 186 (k 5 11 0xb126aaaacabb0b32edd69198e6ba267db144d68eb8aaa4c61e4c5355db8c9f9b71f) (br 191 (k 6 10 0x55493a6b6518d5c68a98aaa9aceca28b12fcdb99a460f5719ad2444e8eb8aaa515555d8bb44cbf31cd34fa1e958bb2fd2b27cc713b4adc6d3276ef43e6b57) (k 8 19 0x594e32ecc50b2b033348d35499453ed27465314d67613b332caa2c9c5a47ab8cd69257adca2a4e8ca6248d5b9aa3c899b63eceb4fd13a3935b894126a83aa965614a0ae29dd146da765792658cd49aa8b555d9314d523878999628fbad3b2bc498c599aed0f2fd1331c89976d34f84e93e62963355153195d5c9a9274d6cac0979515194c5359d8a2ac54b176db2fe922ed5e1f675a7e89d1d7114541d549da4618aef1fd3f24d1f29e66bb0b147dd6578eb5da265f98e69a7c71c3c98caeafa7135316b64adc629298d95454d6664cd1f26aa2a96bb6a58d26b712269f43d2babe745268ac2aca28b334aee29a898d9493a7eb4cd47a26365d4875a7e89d1c274b124e6a3ed8abb1765f98e899a69f2629aa470f26aaea632babe4c2caabd15622ca67eaf45155555d98a28b274c491c3c55e62bb4adc64ae3f89)))) (k 6 12 0x2833349cb0cd5451133ed532c52631d662c899a5cc72bd074709b719d62e33347da69f14b9aa7698871b4ccf9f86da2761232509c666bb126a9a470f)))))))
(br 132
(br 170 (k 8 17 0x93ced035945c4c293ac6aed0c93a3f895fd750db2de66a7a869da4f57062bbe66afa4e30e565c54109da0b0493d948fa18506669daa69ba4f435bd240d356b344fa54bf99a7e52424d038997f33a08bf2665f99f419d86697f335053b8f94995c1c5657552cbf83aae5e4c55646930cacd4dc518ae2e2687452f262aa636e82acaca0ea3088b9916e21582c518b590eab5ed44c98541d9d508c540cc1d4d948f88533479246cb790b5c6af216a4893250a142d13445182839d6cbad704b231aba86928712755e49d1c65991f5e4f7c494ac52664c96183838a0f7f74459185798fd948f91f285652775b594a87b99a9d31483a3e93de477b5247a3e83d96923dd375e6bb39) (br 147 (k 0 0 0x0) (br 178 (k 6 14 0x14928689ce419e5fc1c52adc52a64c19cab3192724ca0e3ac8f50d4f18b07978176c162575c8dc4815b59d1829ca0f4914f2fe5ea98f86098a30692aece49c8bb29507a4cce3345) (br 162 (k 8 16 0xa92dc591b4712045b986852442dda65d986ad0a7428e22ea6dc7c934ec2d5f502c10bb978ad26497af2c1468a906521692b4a0430692b08a9122ad296f3712e8a1d851f4643051b79c489c98283de6fa585c147d85a0854a376a5e4bc860de6e25e51940974bca577dd0934ab8c135ccf31cc32fe0e1d68196e6da831f2564d9b6819def71718fac25e58fa4cce5e2062957699cbc97b8a2ed4a4b30cb3a5f5315a4c9868da1a2429d0a408bf4bcf7568c6b051a488655663dd5e53b052a11ac15f53231cb32dcad2fcbb52984254acd24a0a959523f7d5b8c328e5bbace3838e311ab311a38aed82c5) (k 7 12 0x25f752579518abadf44ad3b719ee2b54a2967ba5f612778929257aae9db058a5bcf751eeb4126eaba863065697c64285493dcea13ea9a82526dee32568cbdd475284ed0371a8e7ba32a49d433cea4a875c4de6ea2069daaea4d1c5256e818b730e0e60b8c97bdd8b39)))))
(br 140
(br 154 (br 129 (k 7 13 0x66c6bddcc359430d9b5da8e87d5c8f9ae9da9e618d747d4f4c8c130ce22aea5a76c153cf635cc32967ba9e9db051f3916a5c94b6387ba966dd946b966451739c9af771ae8795eb1608c710f35cf62b8db58b051f43061dfd3e47d334854b9c92123eb121dae304cd4854ba3c1c4c91f1a6f71766bb15333d85d9b6c135cd3314ae2ecb3314d2314b335cd34f88748586f3) (k 8 13 0x6b9c6678c199a8f491474e582ab8e351d4b47a865b9e6932664cd82a1cec6b8f3a399eaf0a4a2e664ba7e6389c9af33116a5d1d1f6991f30e461dc932f69dce54771849a93335bc8b2bc8fb4d4b79899a9ea5ce4f375c1c2fcdb33ccd31d2f2bd3255c9f4bd6512b599a625c9f5d9b71f14725cb55893e931b64f97691abd824e52f1765156353e724fc7c5893e932bd6e2beada9f1f1b6af292ada62d5869d0d5b526d251d4f526fe56d333bd942268aa4a969f1b669cbde6f7)) (br 178 (k 8 18 0x10310f0715e6d9de6399e719d6214611a4b131477297572bc9caaf1f1b6799a662cc457c9dee38cd330252ccc71cdd3b838b5314f32b606950c15895a6d18930de65681168693aa73947cb5ccdee3dcd330c99986f3818a5ce56b4dd3383d248195983982348eeab84ac1e92093524af7b8f72f36781a0f451ee99a0f632aea9ae6a189f81c4c83a26abdde721dcaf0d3799829cc0c5aeb2a58af5fc1c839e7139b810d7ba1ab2abaa6931e6af0b4d0d539caae315337993356c0c798f756c3d139887babd0744e5f5d) (br 182 (k 5 8 0x655750a54e962b508d58af2448ad524ba61742243074e483de6fb45) (br 162 (k 8 15 0x51ccf266266f3caab3492873b286a399eaf02c44d45a96d3242e33ae3e23e75a96a3ce53fab84de66b1636921c691a54c3564c4afb499dc1c79ab691a561e68d2425d256a516750e56bc9475e55d636729fa437d27e90d66ae49d212569fa4357c082ed2ba1983c11314cd2b11782f31646d1626096e9fe1521243398f8235638916ec504093ef3574b7628c52171b7d062e048f2ede795a4bdc6846bab699d0d5a2f261ab58d316facaab248d214dca3ce5338382bcb55993948d594dd76c535cd32b6c34cde703) (k 7 13 0xf32dea39595dd4f7bd5cab9a47ba43811e65d55a5d4b518297b15ee2eadcb5acaadc7b962cea72babccd3490992dd2f1639ca5690a6297bcc4ab6deeaf12657899a7693071e67b8a52b2b55d6ae3498a2eb5748703130c131ccf9ca42ac8f733d5b5c4a1a737dbab2a4e49cb1b89565955a9795c5596554a262c1182b8ce49cbcd8b03)))))
(br 154
(br 152 (k 8 14 0x275a1ab89d5091b306ca5945da4b8ca499ec52867993f471755b6ae499428f8b73ccc10ee67a4e991825a89a59ac89523e9923628487a65c6d489dc6d7f657244ed1f609a6304cf34d329db486d294b5012dd47aaada5c9237a9132555829d1355246d2751446cf3baa8a1cb1429e95d5d271531b60a7692f71595a549b28c21eea92e53a2e58a18a60b8ccf3dcaa9831f978f751cb2cbe8647cf718466a7426ceb4fb36306e347eaa18ee387cbd434c8486b6bb0cdb992f5969f1f166669a6f7172c5798cf3dce38dc0c1af2fb28c24e85d49597965692e4e21d4ba17365b08b0d94a4a56f756d47a1847eaa594f787a566bcbd434c8e319b1f18747798cd56ce33de36fb) (k 7 13 0xb12d4410f35a98a83922674f27116e79a1e83ae47da1e838928905519512dcaa56909d2c4d2c899d5a46775289275b95498a2b72f0b2b6d0d073ceb375069bce3e28e9328f032bcbd9c655666799d71f838b746cf37ba1e4ec2c69db4cbb5b8cf839e71f0b12956e8dbddf739))
(br 156
(br 144 (br 162 (k 7 15 0x13b0615696e798a51d66183c7c114ad244952d4c2e30c24892a1854af717d98d1c3098d4c54bb5045174ad4288514e451942e9344289a36df4f20f238a82b9469224a85d984795299b79087adcf341d4a5a8e4294f21e4b8a828d20ea55c8bc9747ba34b2a4ac4292fb43d6e2960e2445a28e8fc1d1ac5) (br 182 (k 6 9 0x282acb15756b4b5292a517940cba362818e4b9528b1ac91f675035675a10a9d6f4a50e4cd2d6fb55) (br 186 (k 6 10 0x53c33d3a5898a4c4b152bdc4ed033aa92beb8c89a9e1a57d29693471473a94752b13791626295e1a66798afb17e63858add8af741e3e294c55e4f73ccad81a9355) (br 190 (k 6 13 0x5cd491ee878618f29d21495334a5798bb4ccf72747b9255a0f267a94ad83d54c2a66a48e313ebba831f4cc9daaad5a5) (k 8 20 0x68513135eea3b5b79157a39ee71e15490b89644eae5ad719575268e99ad48d8a55256e40caf55c57e760ec52d649a0620679bdd5e15a79dad5f5de3e2667b9c451166612c4429e47b98a490bf6363eb911f4cf1b31528aba3eb720e209720c87be34b124a96822dca51ee998a54ce060eaf7579135de3fa15248fa839908f9d57369e88f336c999c60932c852751249156824a960e5ac9357d535be845a22687adc52ab50711f5ba061254b41228e0e35bd6a5b11ef992ceb1abe2b507bb9772b4f3b5aa657d6b54f33a12df9d2d6a9da4ba52d331e683ddc8fa0679dac4cef35f352d8b32ceabb41e295f4bd032bcb5907bba2698c7c8fd075a4cc315f62edee3ae0f1f058bee3ec7a1e7babc83c0eb355))))) (br 162 (k 7 13 0x17d1eea98ad7da07651a4c5103529971ee87a06e32b4bfb2899a1f6518b03bed740c4792648d184452d6ca5d426f2e5697eb0d952a23481a558a2b4bfc4f04294cd254290e6f23ed6d5e57534b7d2a6bee36ca5f58a0d21cd9440efac5dc85cd94254a17ba06c55e71349) (k 8 15 0x8f885334c1e943ce3575d0b8a55f5a47efa7512f6b4c3aced4612068983abed038f903678304ea791a5ee40c7d8d31f4ccf7308c4b5ab72cc5b9665a9a53a3dc75c3d8a9516a5c98ac690308a42bdcfb0cd284b2304b534ea4c5b28c6a3e254c5b29a4b9c4d245959e0ef65525c656599998bc98ae31c6cf1833381843d8a5d97f6518662972e3798ab92681b8d335be260954dd94277a127579ba8669d6ca3356aaab8df618e579fd0334263cbc818bf3b8bf1489b38d732fc86899031fd2f528e32b48b65034a6d131dc8d8d2bf17e60ab6ca951e68d96e9189f2dd536d6fa17e71adeca4ed2bacb14334cf2fcc5878c563dd454d6e54de6568a9e5d5fbed55ef5d)))
(br 162 (br 144 (k 8 16 0x3ec46c0cb117ef727681c7c23cb195b038f8ad7194933e1e38cad7bcbc9dad691871c7d3b176b8aaa56d5df615af7a1891987434bd4787adc71adea3a6e30b1f4c498d1c9b8186dab6a0a5f1f4c5ee066a24618fab49b38df6f30c72fcc55285d588712b54718a5b94a294bf30ce33150a2948d314e3388e356de51234867a8e7196e5f95b7919e6995a6397e892f2b1549476c46b93f9d0295a65fde63e71ab5722e491294cd0bf8f99e719342e94a5cb14236ea5cb62c489256ac6b20adbc962c6b8d5b47e9307) (k 7 14 0x26edb2fc24ca15481cde565a4b8c5492b47143a49433333c47d2f23e38e5e4d0dbb2da552ae8538a730c7ccf4a9795f59528765a4bec4c8296cabede44becb69ae87995b656347daa62b4c214857d94a15f6bb791646912fb2da52a10a469422cde4255e697d9692f71ee9990f2ec66986ad9785494a4dac2bb35cb3292b48af4cb34c379c0c625e69787ba34b52fa469a5823dc694be06bc860d2572c5)) (br 152 (br 178 (k 8 18 0x2d4853cc8f99e991e46790a3cd642ef3f9792a04d05426a6762d2a15820bfaba5e227574bec693a1493e344c8d2b5c484c93a95304ad134b5d4897a265fa14274d295b4aa425e85256b25912ad2847e5e99b49a930552214b5aca045bc56cfe5ec4ad74915aba9821e641a1e40a64792a44c8c131cbfac9722b692757b83cceaf753856e349f2376329249a26f31865497e63c3dc640c34dee81bcd1b3066623c8793e6ba36990a52fe1eb76786998e60bdc56982e30f74cb3c8a15b430812e4ad266b254ad2a4cbcb4a931b2664f9aec15a9130c2ba9822bd5a2c93a3ccad306d254869a4bdc55d6e8d932cf4a91b5d4491a479d24b90d227cd73ce925cb058b5d) (br 182 (k 5 7 0x56ac3952f3752d4acaeab0b146844aa75e65658b55) (br 186 (k 7 12 0x141287a12a4275a17b99e4bcc1b7d65490ea6754aa498458cd73cd0fa48f2c511b3ccea528a54c952254c5acde412b894c88fe6521586b20f275294265e6a4df53a14997982b0d64524eb89121525e77dc694f51d5d243596a412a754ce24a9d083aafa595758913abed25693085f6065f61f491e58b55) (k 8 18 0xaba6479ae4a915a54e64798ad97d6433d3aac8f2142b95295a2e4a913a95b0983951a5ccb525498d2b4c14cc2665e60ed460b4a9dac8b7306822b2a49d5a12772ab5182a08bfad6a1b04b73ceb2566f21957b9a6922829dbdd034bd79b0b14548ea62aba0a9c4ac3474ec6db67777145ba669deb4c485fe34c55769254d04cc96ec4a649de86ae081d5d6349f12d6ab2c154ed61522a499c4a83576855a28240f0649f422df034871a89a1ee309db8df643d9e89d6c527124eeb22dc6deb541564a54e8c25676a4ef42f7141526ae2b6431f189a4ab2c59785c8f225573aca9252495c498da09d4a4b12a09842673254933acb13a1152d6845348f2304cd1e52a2a45a4c8992e4ea2656152a7430589a4b15e755132b0961ca982a18a49531b50d6a3051b5858a47cc6d244aa93892936b152aed86ab7d)))) (br 170 (k 8 18 0x23e4995e3895b432148f15b38c49ab257ab686fb0f7a1c4c38e870f332a48d333683030ad8fa8667a6647ce31c6ad7d8e3176ad7b9494de1e2aea58851deb275a4efb43d6f2f26e578a1a5f1f51d338188fafcd37b8e326ea4a7e97c7df619b1f17254ad230e8ea5a8693d5e26f31625496a6285292a4e98aa4a255918e5a97e4eaa4bcab27909d2d692cc98aace750a1d43a8a94ea146a2c4c524833d4a54de4254b220d6762292a1a8e47d499fd6440e6fa1089bc94754849acd057dba86698bb15d45904fb14912cd6569388d335cb72fca0d244908a2eb5aa4da42c4b35917e5aaa55b07) (k 7 15 0x18a83d25791374bd3b2948d626f2791ee4a9625aaa42d6926908d6297552824d6e83b1495295694481d56b592c859a74b56c57534883b14a55c9c41f6a0c6cb73cdad65692ac848d47207123cc6c712e5590ea368c4b2aaf449025cadd076295929254dd54a491ee13b49165790eb592a6ea999494cda5564c2ae54a1d42e5913a965492a56aad)))))))))
private theorem closedC1 : ClosedState 0 238 (0x80001014000000000000000000000000000, 0x504521d4509400400000000000000000000000) :=
  (br 146 closedC1_1 closedC1_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x2000001014000000000000000000000000000, 0x104921d6509400400000000000000000000000) :=
(br 135
(br 138
(k 8 16 0x1574bc9599d62596ba8b6b22ceb0b9962477de68650e5f51179be8efca90d3bc54b0b430992a61aa1de4b9a2d8416e77a8789b0961bc8bcb13432dd2fa8d744feae93a8e95a8a264cb2dabab04c2d1686434db3bcc15c52bb08abaf2a1d165f5921a2deae2b32b30d4f47d9655d7359e5e153992a697986a7abb59a1cd4a7a8e0d6c08b732d8f60712256b92a72aa7cfccad1c65942ceaaf2f33277981c4d0ea222436ee3790a9b6d2f11ab1b8afaa92e68a4cca2abaa8aa6a394551d3fc7abca11a92eeb9e55b95f55228ea890d35e8aa5aa489317121b74556d5152ef2cb312bee0454af286d5ec3251590e224d7686163595159656d4397a6b21)
(br 134
(br 143 (k 6 11 0x2874928b5914a564dba2d445ba868399735189656920676d9d74550d6744ee228adb59d131b789686a21b658d4458dc66b25) (br 153 (k 7 15 0x15d4c45b66a9294a4953154e642c491254996e5a125edcaa595a294d545316284c93154552cb92de450a7681a62b929a32e8a9dc243496254848a8c7b126cb2de4a0d3251a98f58d6d6557d248a31ec54926cb2dcba19cb732c8d9964eac293ce8cecd56d6357d2554513b953158224c7d18b7d42892ac4c54be9b49) (br 113 (k 7 16 0xc312530d6db995124ceb6a5321877324a75a66f25cd5284ab25e5095673aaf058c950746d3557e048d907c0a8460877579b624a83abd9e629775714e5895e242b127499bc8a28ea9aac4c331cbbac8954d44d54d58c955253612cb12569495295455893a4bcc12158a53f564bca7a4b47cb92f50d255171a2c4393149d24f092a6f29a8bab3eb159d4b36ea349) (k 8 19 0x49b5d1340ceb36cb5a4a1ad4e8dabacb2064994eb924a494ea32b0c448a3334d4c95622d6c34253a32c9d2a4b954cae8a992ac45ad46c3a889d945a8daca2a623aa6a9293463d0858a1244d153b24b4324a8498751cb8aca13454eca2ab298d471a32cc70cb46ed6aea4ab11a52fc189294eb3a0f51bcb3c9106195730e9f350db2d8932bd0ea6c94589b6acd14a1a36a5a8853e8b51bcaec5ca1214da2a63791649594e81aaeb91de7599649925a1d24a2c26a2c50cba2a56a18529525ca344ca4ab11468da075310949692a9a872f67857a76d729cc70b11d49d6bb2ca4a7657b6d035d89da5f796646919eb90d792ae645a86a7d250962d6c65ae6ada9e2dca1ae65bb2d13758c150cb9962a5c95de32d133bcbb6d8cbb2e0e187071dc92aba61b2c12fc5b2f3f65af661a9d9f47))))
(br 132 (k 8 17 0xa59cb1c2dccb63a92c507194aacce58e9536ca91ee5254f25ea49972b47d8e9f92b2dc63b8ceb32d954fd594a94b4bd5232c9cc7db745146899ee0cda4a4cc0a92a128e619c6af47ccb6386099eaf264a32ecb52944bd45c288fe1481c494520762ca8fa75a85b60f697975ad1157d5855d31a22a8ac2aba528b0ddc6954efa5152fdc98d4bd435775ac4934a28f7b519ed68cf528db2eccf46957ca92f1ed975118e609961ed53be9435855d5f75a8954c94269124e8a3a67254e54563863c9492d254f44e7e1965d9c67bc95b74d) (br 144 (k 8 17 0x5242a71b311d544a9a29a53d74c39c9892e6621133a91ac4ce6f253d6b57579a4b1468672b8b120ea9ced5893894a2c49da6889a63396b54d5258962ad43169b9518952686978c4c4e72296b2ca96b53c7199e7ba144e962b51433de929cb169b8534a50f0a614714ab2a162b52a658a969b7d029cc3c3ad73141e721e4b1ac88522471b158d3de921ef49627220bcb138163d5eab997434ed2f272ac92f6b6f3311de83a62bcd26bb750a7dbdc62358953d53ad9ee08ac4ae2d6b14b5654aca92a5aedb4958b735ccb256a1a62cf2eeb6058d6d5e5e692abadf0714ea7986cb196ad2573f718cf2dcad41c71a9cb57b93153e8f45262a79ef35) (br 154 (k 7 13 0x1333dd1f2c2b9a9e8fd4438d332a71f6d8a14cd1f63ae423e7bddd532af2fa886dace7bddf6a35c545978b47d62a91b65d866976b14bdee12b7799663d458a2a261e059e31543718b19526dac5992c7513166655d638fd2423eb7bbccb23e58b6c7badec7bbce4658b93154992a361b666b8d6f3dc65a4b1f3d8a9524c534865a07510abd4552e3314abbdd499792b1965ca92e318ecf3158731) (br 156 (k 8 17 0x1ee9994a4bd8b4925ebbb8a1033bce3d0a86a4ab275ba92a25fa520775528ef18697cad8b5d0ef40eba62693451d6898a3334b51eeba8bb38d1fbb8ec2c83b22ec4518b12e4c14794ad89448f9333dce3bb99c3dd4738d1fbbe2caeaf6a4b12d8cc45dc4ceb6d88faa238e2675b6c779f95d54cc317933487a4b1e65ddc65a3f13292527133163853985625715152657dcc3dce3bba665e533a2a634918e53c7ddf25) (br 146 (br 119 (k 7 13 0x1333dcb12a2b08619b663a86f24c9537327ea1a62ceb0238cb13dd32224491a499604a8af2ced7712162c131d52af0b3ac4cd52cdb998db2dca335cc73146398b794cdee36cf71866395389656a216271b6e8f490a8abdc66d9d71f) (br 109 (k 8 17 0x51c33cb15c989448cf2255244ef2ceb1e33eaea11452a542691457ba8e999c6852965e68a38e7e2aee3a3abcabaa208fab8eeb12b5c69984daa4a367b2c2a75713d899f8c495363ef371a2c7c47c59cc90259d522bd5732ebb3118697832aa419164229a4ada66a3a5e890e71a23f8d30897b0b8d3a91f152e3bc91f4cd2f514b1a9aada667b23ea3a5f5758829f7754cc3ca9952a772d6d5c6568a97a627b6644bcf6cce26a20bbc6962f733c7b976b9d44e3959d749) (k 8 16 0x1515e4a895197835e94b558dc57d097b2ea3952f34d2a235d63450f638ccf1976353562439d6519312a299d1467e554d97898aecb733def490a8aed336b8a6aecaf7b99e75d9c5c99e38d834cd5114697aa34965d7447dae7599f5329ea9a7e59d4f1ed532267b94f3f1ef334bea25cd9553d815e69a2ba5c952bcdc68a30a54abcb3e04a2a7ecbb08579435d32d1f989774c54d10767a8ea321c1ed462dc7b5dbdc0f6af3df1a62b3692c72b6143c0ae657e26a25cd575c8c7ac6228bae4b52dcd441ce557d548aee24679ee71962a92e6abae69a0f745dc471ab6a9a297314ecb0d733ceba8ab67b9c6a931ec231c8b18e549c75b08d58cb17ba962d6abac34597d46932b))) (k 7 13 0x1d5792a4d2d657d6546dab2d4875bca92819df751ad67a669528697a9481903bca92c517909acc93b59624811333084dbc93b492a56a10397b12992e4a931a99d254a30d2f0e5791deb962d341b677aa712bc8bede6ba5dd6b50c7bcbca1df69345))))))))
(br 131
(br 134 (k 8 18 0x97927b7b3d3347c6198e32d333bc4694ac76286999ab1294a114ac5718c78fa442bca72a49da0c932ad9e5c98a609f646cfb5b8ababd3346dc62448f13b8199caf5bcbaa431b4cd864953311f338b73ae5d974712557abea79860ee63d053562a5e46d0326a97a822c6aea30a34868293a769aa5eaf6787d9975752c7f46c6198b03a3862d3c58a42cf4be6614b69adc63aad0321e3ed7196618a6a8721189566df45282a2c2484e0d9e2deafd64a0a8767212cd52c3ecd7b98d661ac6a21414259f0324b5752cfb32cc3a38aca97095056b4d63f2b) (br 132 (k 8 16 0xd716ecf2d4a29c6c1146cb0cb92adaaea8a52a24a2adabeabb512748f8a12d56d514c557522495413a860b0a2458a4ec4552d75492d56d534a4d16720f655bdd3347daec71492726b92271d758e950c7528f751d51628a3cbcc5102608ab639a6f718b4ba2863b3c4bd8ef71454ed8ec592cac7b99e31d4a186609564789152ce58a2449931ca91395458ed335cad19ecb30c679ae61ad430d472c9222bd332d5aec5a28a59ef451ef7519e9998ea5179679ae669864ead69b03) (br 146 (k 8 16 0x58ccf2acaf3ecf729265b4c285a6c3147658ad699222d4a7a7747678af34d331fd1f17269bdc936b8aba9651b3cc1142d314ecb95aa42a6cf47cf729ab16b98155d394ee57351795353799aba5268a33c44b14f747c899968fa0c7b99e8f99c5250675b198913b525eeb399aa9a7b5d2ce7bdcc9eb0c71c4e724bc578f697bdc7ba9d3d0a544e725cb165625e57bdc7f24d3347cc36bb1c519c6558a32a56e1433927b2b63857a8d1338d9a0ce5493655abd3b6089dccd6f2669e9c6c7151589c6af619794e444e7244a8e95a4c5591b49a849cced8aef) (br 154 (k 7 13 0x11f4cd624498b192ae5dd718199611e52d6d33b98c50ab99659adac6da55d73a18b6ccd5d18ec38caa33911f316321e45be5ca55cd6d16d9996aae987199c9537f14b9ea668f93330d8e2a467a9e97ccc4995b81bdca6cf642a8b5d2b) (br 144 (br 158 (k 7 14 0x30ccd16a5699a629728b1aec7254a90bc952d72f347ba8c3334892a55a2c4a3abebeb0d536b6724e4c5224a9a6c0c9c8b1adad6ce60631762314e256a9a930b912a4ec64b1a8ea0de6ea56a9b811ae7d92a62b2ccab0a2d65d5f4b3d34ad4e56a3ecd75f4ad4e52a4e68b49) (k 8 18 0x28f494669a2334d5e72aa51635651329672273793888cce56351cd74ad95313c1233b56469ac508ce25995c672a0af2a4ad45ca32c48526ee8f2358b44ca52274128f599c8ab8ee65b14922955a2b648a754713ae33dc4e922569538d152b1162b78b1a3a942e68996672165472e6566bb169b8502ddee67a970a5256aca8a3a66a52d69b7d09d684895e59e33cb716ed331d797b8b5718819d448a958a3dd6f38d472c451d62b52266bb2248b169b750f74e91258ade71a6619738d8699a27395054319b2b62818a9299a94b505ca373a38862c5aedb415e52ce5165b865ab28b959ae2af3956c835c43ecc519763b79a72b35d9e156c734cc519e639a656a2cb77b823d5eab996a4ce4699eead71830ccbbc98a6bd6d4f4ad9115d9cc668f45)) (k 7 12 0xb1ce49ca6e51e774d0a3ba8d75acf44f6ba35c8a368c540a93450b5102c5295225742cb15454f6723dd3347daec709ccf5474cd5d315967b99e4e58e9529216b3951cada696712657a76b52063b9269da549dde67a1ac9cac6a3a3e8aef))))))
(br 129
(br 141
(k 7 14 0x27b4714a5aa6aa89474fc98ad489255359e9194f52d2a2a5254b527b35588af4fc9b92da7a7e40b0c7b62b5c96a6a9ba324d67a2726bb0cab62c9c0a386a334f23286b2c9ea728496afba395156d47ab93993896a4e9aa7f0d4c51914da7a7f3d6bb3c668d76292729e9f91ed767bbc3166e2929cd74c598862c85399e9314e66a5354b525474dcbbaa7354f63219efb18b314f65af7)
(br 101 (br 99 (k 6 12 0x3026f1d48118cab2a2bc8c23a9131f09a9d54f3d26b330d72447515c7b53a663e8a726ca140956c50cd28d1a489664d87d4248d50952314913d90ebb) (k 8 14 0xbb2c44fcbb86a722ee6296d1c514a998a6a9bcf44cc9ace448a66558c76b21b575392d25486dd5352734555d0e4e56b0875d93d9ca9d1f1f2a22c49f956c5a393513955e8e9a99c4e65a86a6a7510d4b68e9aa454e25f471b4a3c8557b18a2cf5332c55b27127a2a424d485255461279aa8ab1265222568ca3e273194b68eaba4e9128e93a8d8a23295a7293cd49ca54579868512241b153a28e67165352129154855d525794650d15355db3ca3a7ab5aae4f55147c8fd5c8ca73334866a2eb0d4f5854d539485094a854b3d1f4cd0a47d332ec4f5324091aa92c29ca5a9ea3e99935256fa436a2b10f64698658a868a4643f853a42631dcfb57946b114e479464eb3c3054e4a93a3e942811464d9424e90253b0d8ad7)) (br 96 (k 7 15 0x3dd1f4b4b0aae848a4cbd61969d4a0a7298aa2999626552f4ae1a46539525819ea543dc8924d1f6392f759b647d3d9588cbdcaf5d9514cd3d23298d5c9daa34d6b89fa3f199ccd41094694e40926830f4596389ca0d2b778c73a884bdceb2bc935d86f1f451a4c518daaba66b1205aec5131aba5e0819e9ef19a68d75c5399aa12b5) (br 151 (br 86 (k 5 10 0xbb28e93d152d1773d2c53312d69c7c6697269bdcef) (br 76 (k 6 12 0x6168e48a731f5853d1516354d5153d47e565168e535459ccc48f94595c241072b679de137539dea5a5747638db8fa670d) (br 66 (k 5 7 0x2574d08fa2cc4a6dd4a6c247d8c58fcb41d68e3153348a570d) (k 8 17 0x7ba3ea8a7abb29e4b53150545b9a7b4712253d375d8a2c34a2cc53da390d95d8453d3d4dd76b190d4dd3d488f75453d95d34aea628fa564c68a5654d6b67a51d454ce429a93d96ce43a96a5294d4f53543509958f733d474cc5acf672212c733d761ee8fa7a910a932a7a832ba86a7a293319a8b5848f790aec5466e8f9369ece51e490af31d8628e9ecacdb67853eeab0b6cfb1f68fce47da0c8fa7a914794c639ee31c7f5d92b678a2a6abb3149ea4eb3b3c55d9f1f26e8fa7ac70db7dbdc61bbd1e5d27a86886cad399a88a172669168a33d4a4a90d4f4368f2409124894d54962668a932d1447d7648a73350fba3a72a52551e6718e999ee5d92b4259e1b67da6e77d1cf726aa79131f26b3d479c47798e998c77b92b5cc6b5d8c334c9120c7baed1e7b)))) (k 8 17 0x29ab551495294cccc48fcd50913152cb455c4a96a62d7c4f6b8de578d72ccbb7b84b4a762abd8e1671928eaf9667bcf4505eeafcad9e1d4951459eb15352a7314b5dea31ee4dd273debe28c5dbdd5e3149913593aee9b932c331dde34e3e7b18aa8a665c9ee6399e4c8c33165a851869891f84a5a9a8b54d4fb4b45798e5397667aa22467a9ab0c315458cac24da7a8d505468f0528cabb2d5ae1765c9634569986514952d5319e875282a5968a8a665290a4cca75ab5caf1766d9095259a4296af725aefa6869a1261d14465ae93d36aead)))))
(br 125
(br 137 (k 5 9 0x10d4857651b5d2747c16ec596a768fbbc2dd66334d777a42f7) (br 132 (k 7 15 0xcf28cc119e5ba4e304bb314cf2ddee51acc495765a8992dd1b6792f3dc9d608a365aa447ca357842a7657bdd1f49d8220d2758d6e3dcb76b81c64aaf2ccb723d9e2752747d9661b6c32ea2a488f94e99b04b5314cba2a544ad9e1335dcbd375b89fb14cf1768dd1c9792a6dccdae5353338e4f0d) (br 143 (k 0 0 0x0) (br 134 (k 8 18 0xcf0952c4a5314c298a7593a7e9b88f24a751495399dde46c8367d1ca3a66449c67795e911960a2cbcee31a244bc9344a05791647914b592a48b5ba7e052a6b4f515122c8f2bcab228552b7142cb67aec32e6a6093f9292a2bd7f53d2f2b2a2cfd7625e60926890e4591a479126616a2a4de4a8a5f592e58a2c5214bc266ae92a5e8dabc4bd6e65aec2c63692cfd9e14f2758d3f14a6299f1b25aa492665aee8e127574eccb146429964954560d24429822c55192aa44996267996990a944a9eb999b5c6b99f2b) (k 7 15 0x1493bc2b572549792a7129c8d24998d5e4e34e533a49964e4892a5812729fb2cbea73499ec8413d6bd24792e4b1a6265ce6434d1a954a723dce34f6633525e6b975162a55487b99e4caa66a4d527598cd4f42dcaf6b92265d3d9cb14c133ddf2d0b76696362c814c5ee4f5316b8d79a867d1d674d516a9858b3ccd3ad779f8c14ccd712db1aeec533ddf25)))))
(br 123
(br 137 (k 7 12 0x2eab92c4cd1de1fcef9ca8c47cef486725dadc4659a5c9766ba125aab455e7eb7abe31d1e4289fb1d2b57e7677a3ec10d7ab8fe4896a182bb2dd6623502458d71bd6f958c1335de2866096f3f3bc9eae63bd3f9d86f4ac7f4feae4e53d4c63e8d11f9f96351dde95d058f25) (br 141 (k 5 10 0xa1aa5190d7244bb5790a4dd3d50ce39d89996b6c59d4c6b922ef) (br 140 (k 7 10 0x12aaf1a49318a4ad24a1a3e61495aba93452ba4edb4578578ee97b1eae3152fa4c944fd264590a57a92525b74d25e50d252432fb99432dd25c095d16e97d649296f454d49aa545bc86ae50c9ecbe3f15) (br 152 (k 0 0 0x0) (br 144 (k 3 5 0x13738d2b4f4b7) (br 143 (k 6 10 0x2dc5ba724a952ad272c128b2f1396d9519f9772b52fa4c944f579504b5425821825c9a72b245321ae4cb6cef92863aed6f15) (k 8 19 0x256af3033d0c11755e388f6478b9ce8d25050a5657950a76968ac9832b24533430b0adaaea8a9ab04912666e26ac195d5c54d354ad436755e1332bab93d96cbc625322bca155d2d4ed52685995f5892ba2ce04b3a7f415c8b331c2ed5edb3bef3250ef2ce8e4f576b7182516725368e4895a0e34fd1ac70a12bd1ab31ae2bd1adb0c129c8d624a12d5b6549a46b8af6d9ec225464295a2a4b3bb88a634c534856ddcf7490d726db6aeae6a1a7e28f5b5cd4363cbe4a2b462a8b390db18c8b2cca9bb8452a713251325694160dbc304cd2ed5f8f18a5ddfc56892abd827f1496095aa0cfca290a28e4acf14992ab29ca8231e8a55e2b2f9583da764e5367192f5db1d3f292b6915494c163cac69a5423ccf4988ad4d5e45542a4ace6f09)))))))
(br 137 (k 7 16 0x9f8bba3a2a9e8284b753e1b474e5377193f53d374f4bb6d9a6c712d719a654547274c584cbc86c9ca8a7231d534b64a1254be8e5dac6c786c7c55ccb2862a27ea1a9715969154e52534e3e629271374fd2fa0a422c4b992c544bc3ed5e2a2a5092e64a52aec92b145fd2fab92f49d5f54e5a9dd6c2af259fd44aba5e5064b1f86a7ad7092a5f1f4ee8e31cb728d276b922ef) (br 138 (k 7 13 0x17f4dcaf6badeaf93797a4e2e51967c346594763a3636e5e939374bd2758d6eeb0af2ccc7868284b55bc7c9fb1d375d85171290a32accbd3728697c7c22d96cf95b8c6199e52ceb24a7511e83a3854cbd1b2bd1f24d256b94346d22ef) (br 134 (br 119 (k 7 17 0x535274cd1b4bccf25e8cc7ca6a5e584e34651e33d4a19a519626da765e69654c94a4d34b7a4f434bccf4725e8f8eb49c519b66798f254be8e8d9d4142c39292f28d8e38c518f325628a3a1a3691092a3662cb66628d9e4cef24b54da892da394733f1e24acfc08cf31462cb6e631e76498c557a3ed7) (k 8 21 0xbb2672f49c5db3c4bd5e6386d8d72f50ccb49457c6c8b057b6cc3979576596e49caba773f679574863699916065b6cb34feaeaf8f92f2dd3b32c60b6c8b6399c2bca12a4a763a6645a3652a0c2652522cdb2cd8632d8e8f94d214994954e91a38c159c2a64b5732c4799654cbcab8c397adc5ba3f3f0cb5ba9c5094a2a56ec75d93f0c7a5a7e5153f48567c794f496af2f282b5a5f1f0af22d96cf95b8c546ea92a6a4d4a3214af67857d1d2d5d8a525f3549666d7256232a765a86b594b176db3364a36ccd1224a94e4d9325d94254b2c959b6c16394f50d1b9385da9ea1d1cb915328ea2a3cdc65c9d6eeb)) (k 7 16 0xa688da1d1d2b065b6e7f2528f4f09cd66ba3cacea6a4a66cdd8e24b4753d371972b678c52865d55a9cd1431cbb4e5b666c963e534ad4de4ee3099b3e4a4eb5c28e9fa1ca3a669528e99b6d8e4b4af16e96b149d4ce5e28b2b36c65b1c6dc963eeb)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x2000000000001014000000000000000000000000000, 0x4820924921d6509400400000000000000000000000) :=
(br 154 (br 131 (k 8 19 0x15ecf1c70f0e3b4ab2a4d542fdae306aa87c7c60527a493347f525457787b362e4c0d26ff1b15147cc5b49722d2996c471586b32b13d1349d2e5d92ea896642a49dced65696b91f8782d44dd4aa6aa1aeb95653d38824e74712a76229f5d514d6dd57d17d5a6062c5965f6e7559cc8435ea21d66ba57516e53d53d522a682908b9a3f772572753ca8e654121eaec85720d3579965d58350c9ca89c699ddc99d3e7211487933bbd446bd94a8e54eb4f54fa4c949997e3151f659863dc3053a38a43331a71f50c868cf81c6dae24ae360cf747d332dd1b159818c5b2b06c31c6b7bae1e4cc8d91b99a8777267451eeadd3e7319296999862cf6147cc10d497383b0e64a9161b9d646c6da61f0ab58ba59d6bb0da656314c1242c328caed2d33172b4ab32b1865fbae1f15) (br 125 (k 6 12 0x2566b921878d335cc343d322e4e29cc6c5ca7247d774c63686c945d9ae9c933585394861e43d1b86adc55e3e2c6bfc7c33c632dd52b4a92b3b5d398d93f4de1acb) (k 8 18 0x5268292c7d5f49c4963e26692b5c92dfc60d8e36a1bbc2dd7550d4f4963ee32565dbac4ce36ac849bacc327cc72cac1b3c9c87765582c1b8c9ccce3293899c6e3e464a79496c6c765172cca72b9aca1dd1b2de925256723777498db2ed1b50d4453e929ca336f0c12de9258d27332925da371f92892a8671c7e430f2361df1bbf9379585bd0cb28c3aba86c187c5436ca1b8e324ad0f0afb08ab36eaec10a1982bb58d0f8fa4eb72ba314c195922504b52dcc15dc6e2af7175266fedbaaa868cf878adaca4feaea5a67195543bd5599c3c99a831f4b48caaa86a1f4360867c648cccd3731c14f9b2ac97b58679b76bbf8b1daeeaa1c7c58ec2aac9c4656938aeb21658f73bcc332c32e3e06e5ca42972e6ae8cd4b67986d7067d75875adae61dfc8fd8e361437b9dea59658795b9fc651b49c8dc867303))) (br 138 (k 7 15 0x11b3dd1311f4ce1232c756758124f731571f838db7bd541c5256548d1d52624f1e496fa24ac730cba6dab223f07496aa9121a679a62aea5c4d3777a6675a4e2269ba669356424b7d2ba451d596b71571f838c141cd37ba7c47d3760946659d684a6616eef424af2fcc333ccb34e360e29fac2b74dcc146deebb) (br 146 (k 7 16 0xef1de9f9af773ad3123629e9396f6f678b1316a249c55e433f52d49718d75553f1f69f1c6c78f98f55d4947d4f9ec1cdb09f36e3e9f9ae0c332eaee32a2c52375b4f60f1335234d078f859d1258abc854b42256e8390b1f162491a4cbc495156d1f38d3238d1f56db91722e91a6a70b515491311fbba26b1c844fcd789889a9683e35bdbbac7512966d9de759f745bc8fb41e930d) (br 134 (k 6 12 0x46c33ab762636c518ac12669ba36312ceb16570725671a276123e998715b94646d32b092183a94305ae5d8b8e2509237a9968a5ad6acc1d4f9591f9be14a18b990d542a28fcad3f4ce0e96aaf45) (k 8 18 0x635078f99e7b98b2720eb0ccc49e0ea1ac2b1cac4fe3eadc4c1aead33c42aeacb8189d294ad0711758aa494a5d5b12b5624ed64b985dd495aacaa444ab238d595685d2b5537983c8415a6b96a629815aeeb572eb518faaa9986de5467ad4c5176bfdd63618a549075c8b5c1e93751b955572d4a92ad90cf495975556435d040d5e65a6727aa85ce0e65852c1cad32e075590ce45641a6d75c63e93de447ef36d2f2ced560e1ee95c1e7223f07ab90784d1489aa223689a1275ba82a5ef1349d1f48490a7303273095291316e8fe144527290a9452a4259c6d8a0a95254a819b71bcaa8b2d15240d2b316ba9691faaa8b31)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x80000000000001014000000000000000000000000000, 0x124820924921d6509400400000000000000000000000) :=
(br 154
(br 131 (k 7 13 0x10f554c533ce3206ada871f46cab867c9d81a8ab68fcac30d3723e9fb893f47d4f9c91b32c7ba7cb730e1e50cb72acc36bc64ab9968f8b2a4ca147d7221d1f32da52361875195e0577a492b31cef9ca32a7c946ba1ea0895a363bd5d1f596d22a2a0ae37359495c7f3243cd78cc545c48f996d722b0fba9550c546eda53d1b8cc7d6f236f79c91b52e4b21) (br 138 (k 5 8 0x55caf61c3c50d1f36e1eb70b72650fa1bdc55d43879eec10586d28caedef1b) (br 129 (k 7 15 0x175334f70f7a0aba61c6c2cd9e558cf31cc309d2ccdb99ab67ba8c8f9c9395dcb113f9caae9f18eab27ac36084f53f4f1ae63cccdb2acc365867e1c67dacc38dc64999c66291f4fd2719a28aa4c9db6c1d8596a5aea0db60ccd413eeaea1a370d2ea21f75a1877a4f333dc8f47e722445063e7bce63721) (k 8 18 0x95c9c2aeb3a7cdb5fd82baa865bc7d2513733e571b13e48a4a8dbbcd714b5a4a9525965baeaaba868f9338d88db0ea7d94a1dbca7c7c36d963ba3f338c861aee4fb8cb196ea5a375129ea4a4f651965ba36a7c7e626a539525672c4cd18633cef38c8a98e3c8da561264ccad1ba891b50d19b7a3e87052ea299ea51f5ca6204f0d4b7a5d456547e92526336308fa677753e72c8b028ca62719291f90c3c36ccf8d93e9989f71bdc8da5617665c3d3d21eb910f4aea2b2ab69ed25399285253987c963e1eea92e48fce49ca3e61c3e4255d3338c6797238ccf56d43a4c9433cc387c6ca1cae1afb))))
(br 109
(k 7 12 0x11f13932e3f0949c47d2b86c6c8da4f150cb4dd3e95865ccdae23e939235750c4cdae5f9c68fb2d1b84c4c95aba35d2549cef26677c7e26a29134ae1afb23e50d4b4fd278a8b8aee367dbdc32d458f8a2c7e5a47d5d8da6e4b51b898ad32ca2ce51b909574852d5854346e1b03)
(br 91
(k 7 13 0x3be3e93c251b3ad21157574abc853e4fd692a5765853749d1b2ae8fa36ef84c4ca5a8689a4e8d91b8fa128ac1c2b7255b53d90aba051bbd765ca73258da621df25a488fc860e5251b49e12fb27e779d67da0e26665a6f1341d1f24b21aa832eae4cd5b4c6c292c4cfb41daf0d)
(br 82
(k 6 12 0x4944cc0c244d74ae4a9cc1d09125959af0d26641eaa9caca48533a2939968958ee719de63c1c95c4e4a988fb38c9135e1aab21a959f65ca921ef21495098392d426729f)
(br 181
(br 46 (k 7 16 0x32caf40c93aea90a72a2a3644e4a98a5a266d786a2aab20657996429392ecd22ec4240d0d4b515588cb2bd03619bc6595e8185896a66a45392b47bb5cbb455567b18a7b9c65da2a2ed86871de4b95e5fa0e63925515314b50d4555693) (br 73 (k 7 14 0x27290d55315d4654b438a3660b14b522686a73251331521a429134353992a8a41d6346c912ee2a8d21a819663698e3157521525515154f8a332d9e151de818da638cb293254e53e3dd033ed094c59e75) (br 28 (k 8 18 0x89c948da4a60b14b523e4895f150e224acb135123e866c7cf72751542925194b5515154c89d2142153e36a24d245507435035889d13a56a245c9f44963e7b93a8aa142b5123eac4de31cb30bf3dd5133582519094c55a83a7292a7c42a64f61aeef2a4b331c6595e42a7d0e256719a70732d1b495396791428acb2bc2499a854f889214d215a891f562514b5455322ec57a2a42a7d0e150c377a1a30d8e215152bd3e75) (br 97 (k 5 10 0x32caf40c7da1a5552d4360640cda4f98e7515e81a3457a06434869df0322a6d20ec727cea15) (br 85 (k 8 15 0x92a2a8689b1f4b4af24acb121aaa7a86a5b032428da725867a988d786a5a44d0d4e64aa28d78a84c6aa96a1495182b0b1483a73252d45da37151558f9255b50d4c6f25752d516664967a2ed1b8af14960f7aaa5a851726086ab0a72c520f252d54520e6b977152aa9c9619ea6286a5a41e4aa29078a9bc064515a65a5a2695e8186bc7c9f2bccb40cde0c742c7d494b47db2caf16aa2c0c4363ea4a5a41d96578b5516066f2289c92a1aaea8a2462a8d) (k 8 16 0x32c24a9995a725d91492a0e28d62659d4194853154565a2a38e0e454af92a7225b1f4c52110b0d2b5151c70722a83c9539d68cb41d3946a7c435968aa0e92a72226cb41d3949515d6945495154688faea9ca6296a4acb454852bcea28ccb1ae5da72451ae5da728d15e4299675679bc3ed07959226b97632d1a32c41e569c9764525a42a06579967525895194c52d52545489a3e98a4232ca38691f4360e9c907929078a9144e63e968fb6595e8191f2267da1acb4e5251c70720f152289c754f9ec95a725d90d3bc9531cea425071af0d4540310a578d26589f5a40ccb4689eb2d152bc851078fa926595e81a346587e5790a8aeb53e87))))))
(br 46 (k 7 15 0x1275d5214e54546d254c52d4346bc5499907719768ab0c999c65da2a19a914acd72b4bb559ec719768a91538cbb348bb45586871037792e5797e6393d38d15838a2c1d03236b1c250d4543dd0390a8a8d91392a6296a1a8ae3c9ca8a98a5a8d913928e3868d78af155693) (br 73 (k 7 13 0x3acfb28689a570740d1b22a6592b8388aa1ab926f795264a426729f18a4a96a8a8c740d0db2895ca91340d31434a2c251546aac40e0e495de63847e4295c1c7da2a86b12bc96554a93254e53e4e52532c8d89ed8d0346e5707678952d51518e81a1b651779528a44e4a8aa35578f) (k 8 14 0x494899c7074e43dd1592a7238e0eabe6c455226ba565d845169032eccb1f68aac4ea19ca332c959ae5da346b976151ae5dd9492a0e658d72ec8a41d03436ca2bc8532c92996453a92f36cf11f454e3838fb4ae4a496724fc8fd5481a0f2b4e4d72ed9f8324a9c90338e0e1c7074972a49d33b2846a4483a072b35cbb679ec5da5641c8a6590d455622729923ca341ccb01886d0d7b1771b4ad950da1c8989ed24cb8392d43606c3121aaaba98a1a969074e64a41d1b8a9554f5454b5254c50d4578a41c83bbd492cc4cd3e6bc34c727296c0eca41d2512b83ac28d8ad929172a2d5154954524a5a925628d78aeb4a496663a1a81d945aab))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x2001004000000400000000000000000000, 0x104101d651b400410000000000000000000000) :=
(br 91
(br 154
(br 80 (k 6 12 0x2e59915558cabac2e5b28e558d1fa898a4dd1f5dd6462d2497a8a8d96aae85aa65492e54da88c23a98b310fe5a8a6b4cc72d6aa2d68e5dc3444972565692e58b21) (br 59 (k 8 17 0xb4a335721a98a32b2a928787293e8797719436ae2a46b9d1194c497e75de30d3b71dfc3eccf96a3e52438c64a3c347dc84689862e59e21232a49a2408d2548d6af890b28ea4eb950f51e3220e1a98a64acb022769243c9f394bb8c8ef3ac44952fb90887d251998dd449d63969371d6a39de67c64a3c347da3321abd849d97eb1972524cf98a4e395c66187558d1943dd71b306328f64650dabaaa11e59c647a2ed553ee5a274c5a49cb4d10d232c53ed1f5d91f4668e13244aa254cb51f526aa4ed1f0b9b2aa32d7295551ce547e4307) (br 52 (k 8 16 0x55532891d44ca74b1a3244972c514d8ca1a96a4e0ead4a2446531a68425da764262cc52eeea13ea3a1e5d9d55525aaad0ec2394bb8d95520d47394bb49d1b1cb1983cec5d6b2a089fb092d2331b24e8d8bf8cc1e776526eac9676748f50c87accc53de32224751867b9a69d9093b535475561b570b9249079d9598b8832ed56254bfce8e32fce20c24498b174ecba1164e9d4833950f4cc7c2e93117561436ca31cbb6293b49) (k 8 19 0x4ceae3ae0ea1c653146d2748423238d94c53caa24e8c21c502688aaa8f6521b51071729849d4c87927ca89d4613149d5c9522b25c95355283472eca8b949a075b298aa893a7918438a04d10e53a8c24ea646293ab92a4418ef3a976545ca4d118a9165aa9de7da1b592e4632d0c58ca621e49d2255196d24a393e5d8ce932d32eca331cfb1caa3b8eaeb59212a230d165e28ed333d0f22e36a1872c9d4533472a8e5da1f1928f0d4c49a1f6793444fae4a913b4c46b5652f334924d0f28c95244ec4a2a9e237199da639d152448f25d1c64c5594bccd269c43a8ef41863c65ca99118753950f2437521a9897e4ae74631f))))
(br 160
(br 144 (k 7 14 0x13e615495685d2b576a3aaa3eccf2163e895646783093ae551cad20d0a17e858fae44f976c693aa909f2b45e50b7521b992ab4d5a512ac8c423e5361a7551456a1cab33d7233d525b30ad4aaaa488b5c85ddb50d5554944872aaa712aa212153a2e5895a4bb224c269) (br 152 (k 6 10 0x1745dd34aaa8e4f95a8511b2b692771175754ba6a1a554bb2b636a1cecc68ea5d95a2b6868dcb42b6371f) (k 8 17 0x19a7bc6d3315d9dab2a2cbc2e5794ee669bc4cabad6a1a5e8dc7c2af2fa7842cbeb2a285cc6d375645cb132f9d897a873b514cd8fa92e5054a153b5266616c775265e5364655d078fa7c42a2e8da6e97a928fd1c15538b522a48d2e9dd12bb1f677952a4a86116892e41c4d1524d2449525cc5c1a4b92a557bfcec5c952a4d353e30aa2aea9914eaee54ab45cacac6939d49fa3985254d12279912b89564449a3492e55a24f074354324f1f1a28566450e7693861a2ae46910a54475144854c842a65a2408d359145869f68fabaa1aa430d25ca07186a868f8d289524a95dcb42a685899134bd1b778ad27e6ea191355489ccca1c6d279d85197f4d23755576921cac6a935d09946d49aeea45693f9d2aea1d5472a8eaa85dd4973458f83b90a9f5cd492b4bb18d569771f23e56ac74351e5b09)))
(br 178
(br 134 (k 8 15 0x7511b41f4ecaa77892a298a8a9929361292526c21159532a754ef124b2f2ae83daae53a1425274eaa2d344b45b58485285ee619de71a9a8325aa4899cee5eab9572af3ba384b53397aaf7f8b869073429423b84a4e9d69a9f12762489da50a50a762153b4e9891323cde4a927c9da7e9ba8e4f8c797d665aa8893ec5891676464e9dd3693551455549d4c9522af274dd232c2b69532dac92d586a2b4896aa33b30ca1ac3458c8a12e499ad6b0a5ec730e922854954569a6b941d679224a93b8a91a9b09028ca2444ec65a29e3e5256922542bb) (br 140 (k 8 15 0x344c334cf73144c53b6265aa2ac23bd85574d15269b471a67b8d341dfc51d02a492a689d48bac2978a9cb6761a42a4d23d1d54926259a1477a694d4ed6147c8526677a3a7c41d6347cef51c42bdd8e08ba04d126cb51f29268a15a64bab445e5a9da3e53692549debb1374bd31a6aba8fc3c6391e59a862a659a872d54499d26764ecef3de9e47d2323f2f50e1223e3ba64ad625755acc7a936112d29d9e4b5c67bd0e8a11ed325eef28d86e5) (k 8 17 0x1172bb1348c3965ea1c7cb08aab52c2e2472b0eccd3455475cc9cb614c8a2d858922799549611b962543b0b94a95c89f1d4ad2ec8ba86bba4ee5bc841a645d21468972ad624ada3e267174feaa344a9bccbc8fa6e59d53aa93fb6dac83dd489a6e394d183d84bcaceb6ac272a6f57ac8a6ac6536aa53577131892cf59abc7c91a8e44d1f5dd0e132d1f68da2e4bdde4fc72a8f2f50e3f4916931e7e878a3a1e9faa549a29635fd0f5d4992b2a4ab6ba15359c639d547555a3095e4baae48baa6bcaa4849535d1632b64eae92f878bf99d269a5149699a54d7954d3495b08a2aba5095d5a6771744d234b686293552cca91ee61c3c77952bb2b63731)))
(br 190
(k 8 18 0x1dd1f18d31692a8c355518b4510ac4ac26c543585555d55d3a9612aabaaba75c693b21292525134655131575a2ac2aac245689d316aab6a1ab0cc4c09139d8a3c4d55ab93b49c613ec1ddde7da7489a48a484a5a90a750eabb199bcd54a8b961aa2877d2612484172655754ec84d1436b2c489d5455234487d74a984af33b67484943810a78797642575779f6718bb6992f28d59268e33ec3ab3cd32ed3a62af34998947484ad5148baf22b64268a1a54cec43cbb4e98a56d26334d)
(br 196
(br 166 (k 8 16 0x1428de54c5614bb24e51a4697b949faaeb4a869ba5e89d541f6892db134347918b599d90dc094f28f13436ae286fb069214f29d224c5a4953212424851b43e762ec93d8c67c3cad6555521f1b242c55e6933127698a4f092c687a8e9095aa2a6e6b45696b213450d9da93190bbd6955cc8efc28c2b32ef4f8c759909654fba99099f8568eac715aef2ceba5e49199e77a5efb15b5da4844f25a118a4e9d47dabb7f51c44aba3aab4a4e36425495550d21525cb2d) (k 8 19 0x292629cb2d4649f9a272aa309614a484ee54cf4ec53a7ce596c3484a43450fb96d545b6329da8aa895d18b459082b53379574c504d514e5bcb92394ea3974262bec9ba764cb0e5a4b6135728a849375b51996aab751792755196a8a2861a84a324b5094659e4b555435194c9636353743f076b1a53965ac2872a43793168ab6aab6111faacc4516425763284a634315d3bca3a8a6293e5dc34a92f23aaa2e596979179969d49da489fa6ea2a8f2d4ed498c8692864307))
(br 202
(br 166 (k 8 17 0x17e9d1d509434893151910d394e20e475689521a27527551316b243532292549a3315142ed3a30913212aa72c3519349315150d17244ad2276b32118cec9daa2a2a13570711d499bcb42396a23093a2ec2fe92729d489274d32d28ab49595a6422a4ad8ca12574a915a30b4521242e5968d12a4e54373a4b5094c50d317024647dc84ac93b2db98c507f2e4ab464d12a6425fee44493a3a98a5f9a44e8694658b592b692525452aa72c3477ace59a267dc86ae772324c519909ca0a944aa2831129f232752b4bc9a2a8a42e596931344289529d262612b22893a689532d424dcab256663790d290a2519a49552b349514b4a92aca2721aba142bacc9a3594265a2f35931692425493466216a75554e586896d248931462d6642a1) (k 7 18 0x1311492b4991c65aaea1a84a638d1324b5094c55a053c1e5a84d8f3a12f28cebce95a53cb56d1330dbfde49890a4ca746765a2bb2d4c50997a8b5133ac525e0d139b57796855d2765b750ba90b2d47ca1bcb1a4b5315253a4b5094c6a262daca4aeab6949a2d848682b4e64354e2b723796849d968bc93b2d31612614e54850d3168a47d7553ea357))
(br 208
(br 166 (k 8 22 0x51d55119639164bab454aece526293a1a2a4d143632466421194255940c5c8b27ca915a4faaad15746895321152e596884a872d4c5194373a5b19e4c959664989a296ab3095a5216171a13e5dcb47a5653b43569aa9194c4bb43d554373a425ca690c6d65552b57998a8a86856c84a93450d8c8ad46545396126656f1777b2df532df2157434952e59692142483a268ccb7564650dce9dc8ca4272a1a09f409531722f7b54cacc84bcb965a852b2b4a1290a1b812625561a57553346122ce3d2b50d8c862aba90d65c922489c249095b1996dcc53d5544e4284887cbd215141e9772d4dc96a42ad8cd5c89a66227791a2ccabb594265a2f35d664d198a1aa1) (k 7 15 0x7293e5d95b2d47c3165a8fc652117b28a72c5ccf9691734c993155133e3e435452d3559dcbc2a2e59686293b2daaa637f09bde4c52765a4868aa8a3225b794661298dd45155196a3e97dac09b1766483a277b28b0d274c554e5a84a3298d848ca6250d0c9ba4e54cc544cfb47d37968ad90856c86bb57))
(br 214 (k 8 16 0x23ea4cc50915741ceea4c6490aa298a930d11f98a8647ccf90a13552c24c9caba8e28487b29c39aba5390b75362baac24f976a3e9450b96f2555472ece52689f2ed3a33a97ad6e5a89612127162947274bb2eae293a9f5445da8ec5232a8b96af2d13a2748942942185a3e342768e51f0a3d04d0948931507551deaea2e750fb2d8d12250a50a7c2e952bb04d2f2754deb2a8b965a2e48ba1f7531abcd241d68e2153e5dcb4a1292cc952acaf24cf15b525a9d89da4b6b553166213a31475576b231587dc862d258155f32795a41c90f6288a688e530ae4a92264230a629d4bb2d2a494256549696775527650b961a10fbab72ce89b3b5245dcb6334d) (br 220 (br 166 (k 8 15 0x2b20ee7fb38d25fd249da47192ba688c564692a2cc45d87ba668dcedcb0d0ef3ed31a488cdd5854eb6a262999e4ab4653b62c845fa1a99a4248559645799891934b314867773213812ea1ef472ece586a8a4ed378c9191ca9d184c590d5c20d8a4e8bf0a92698aa8a0f1a2f244aa2835147a51d2131cea544c51a43454666952770e2549a244a153e07f3cd257942519224712a57648549149466eaa2de4bca24a2d455a5e4756453758543525212875172cb45253184a262e4b49845cb1642a1) (k 7 19 0x55d1f152a490a292ad2eb472ec9a5e4ea27cbb4e95d5aea227475e28491547910a349344ca3275545ca62cb45e4a9254e59684c942e5a898b4528a5d54727c757149d3165b090ba95b79274c596b0a72975214ada2c8425ab6b95855150aa38e5615455ad330d2f23444d394753149d96ada5b58586d85310bf484c5a2aa247ce54ec858ca6286adb43)) (br 166 (br 150 (k 8 18 0x25f49484712a4d13941212fe2e9bcc4eb22f27a4aa2449795255231ad8b3b790a1dd555bce649797f4960489276122ecad51d630ea4d2163272a0484972508ba328e25d55d73472e76f2e48729e4a12e47142472de4ea0ee9f242752ed3a18d554ee509e5192e58a694e5a8d64322d2e354561519a384d18489276aa31c7722d534fcef2ccccab2bcd74d1568a11dcc2d1d3f31d63554ea1791ca6eaad649b9dea1d45ca990832ece529284932751ca61c6a32292750bf38a7cbb4e8b95258a69) (k 8 18 0x2749d98ac29d4508eabb01d49d34933575ced29d9915e692526b3552925656d605a59d942a8b941d4ef3ec2fd0a3ba7461a4e8912e3b8b6c5a4899d24ac99b2fb990d44c86a26b92a493d244ed64c5ab834942b6c4d6117562d24a91ca67ae4512c2b6a1b599dc8424e99ceef290ad34509bc5cfb44d339daae1996c585554e5bc93a852ce979dc3b90a2a4852693b590f230912a131a4e84d184895f9a693093021d5616049d5443a93a62aa22eab698b21557075918b799d838e36849a7a55d48d2a4679f6698d3aa8e45125e51934d2b8a0eb27486ea69d648793e172851dc693a9769d13a102771a4bf779c6c512746eeb79a4cc427f2f316c6bfa8e87a42a290f9b8bca4268a1a7528a908f4ad9d8a3a1e5da749db169319)) (br 131 (k 7 15 0x2a6aa4eccd2e5caba8ad2ece52685cb1aaeb9438f14a4d541e58d1a4b9a492b753a95d27ca92ed3a2e58b2d1274ecad72d4409b2d2851f8b8e52ed9e30c651ee76daaa262d145157521aa2d4472b8aba9d49d3165a31d3b5163ea4c64292bb3962e5599e0f355714aab8b8d2f375614e53450d2eb5d3a91fda8e54e89f2858b21) (k 8 19 0x1f72d18b4918e6994f1f0c5a48e558e5a8fb3c33e5a98a3e9931a4e9b31dc72934729d45da765a1a47762949b994258e3f170dbaf72d554aac355d3d945434ca5fd552aa75275516990d344629bf8a21a65176a893ad3cdcec524a3de4c58ca764ed374648fd44c549e8a23262d1642b689dd8c9f2ed8d6954718d56976a393490b52d2a8ec69d45da75511493a8bb4ef144f976a3b1454a8e4aa4262aa3451f69baa2e596825ac2a144dbc949c693a4b6a2e50e2b0aecb0a774786d5c5556d3950d274c5909213168aa888f97ea898b4523f558495d8c8a12166343))))))))))))
(br 103
(br 131
(br 140 (k 5 9 0x13b4b51f1dc50e9a226c22487747ce25d471d492d47d46bb14e5955928d766694947c4d1a56ae5) (br 144 (k 7 15 0x25ab9059cd2add8d862064f4906950b1e2f2d084a62d15335365a0eac33bd5d1729d5e6925d4858fd645365a8da5ea18bca5662d668aa799a93e2413b57acb1e49cb9516928fdf45c8c32e692514b98f9452e54d96d0535) (k 8 19 0x564b18e5155395322ed525cde42510dbc97275152aea3e86a7451b16b32d08595976869ca1272e656b1976b0af2c29cb2da6a3f512f21cb0d0bb3961b7921a72d448687a48aaac5acd148dab21791349d61d645f9865c8c3c4c9e5a13e5d9cb79a2d24565575269b7d1270bf2ecc59da66a5d64c4ab3512e65a1770d3968a13ebf2ecb9a4d944aa8aaba468da5655d1b8f861aca62a8a9397241d8c9d986629732b132a4b9461946bb96d04968a12a33b47c2e532248a617f512e4ba314c35251f51cb656224a923ea31c57625b8967493a77615040c32fd33653165a8fd64b0b32a0ab2a7aa549aa899225492a5cb35)))
(br 141 (k 7 20 0x52498a868fcb57d425211212a4c598d3433254cc4b9a6af2b4aa226251d36922934d8494d5454986875686424c50d486fa2a5492e50943521a0d546185c96a48a644889671122a31323ca925499eab35141283494352d486aa0f74870299d566b7f2427b92128d862cd9a465354856ae514d98a3e45ce58491f53546131a6d24d13952142c3c2cc892fe065063ebb) (br 81 (k 8 19 0x1373dd315042cf2b49d3184a32b2959584996544ca138928a93cd54196cbc6896a2d4d1ac932a09459a93731c5d264624854b4b541a194f42543abc7c2bb2b2450f4c9523ca8a49e1a27479909415253184a5a4c5094b6ca2569731cf749e6a4653112d959caaaa1f3509b7d21f6512b98d044ee32a0a42968542e92d4c8c68649d2146509abc0c50e6250e5a848834ace51cc8d1074386949b095543509ab886d05454c509be92d48d495152743c1e65f31426ca851379693b4d495cc52d4649dc3e0621f194248ccb490a1296a1451541525695455795a1e939319a87990a5a84c0e5f4d) (br 93 (k 0 0 0x0) (br 66 (k 6 10 0x17e9f12db1a44b495663912549735510961b94968ef4c4d141a122a5094894d4fd454349faa3414265621a68d0509729092a4d13961e99) (br 56 (k 7 18 0xa2a0d2b3942eb2b24595ae8aec0f325492a34c91b2a8a8686197e22b1286952bcc0c54b2aaa972bcced65a6cc44190d50d1f9592272d0487a561d42112c9143c8338e06aba3e72cd487a5672c249da3e72c64688b52753e515214d519488b9435352b69dc9c50a3f21aa9ca8f) (k 8 20 0x73262a1a5a8fa44b18912a4b52490334cf72fe9a2a49db08a8912a927752434b1cb463d845fd37361c6a9186912d49dc6a7c5a94d4d521225225a45aae4893a9065352dbad541dd0361b947b96a4b9a62baa2c5d0d11f98cd44c606aba77272b2a8cb6aa12347e62813bcc718ed12a535425228c94d2bab7ad29faa250ae6a2a3f310f734e069fa3ea8d0413b31818d38faaf35464a0c265613750e5a9da06c32a4b572881ae65090326ca1b28a9a6cc430e07354661e99069aa4b54f96348844a447520eaa1a6818e64bb0cb52a5ca434489cb2d42411e7747d0d4b5ca95c644b55272a1b4d24e1230347e6286a33354c9744f9867d956419692a489aa8c331dca10e4ad56bf1ccb53ec2fd2b3bd0981aae8ca5a31cef39676c30a7639525fb4d3267)))))))
(br 97
(br 141
(k 7 15 0x21b2f4dccd05266296a1a71a9cad979314259a9092138d4b47c5c4de1a8cac64c52d10a4cc35352cdc634517435a6345192624c68296a429a893eac99574a786d56061492e66284a330348471acd5abf09fa6aeb9094626b2147840c352d50535485175fc1c22cd198a430f)
(br 131
(br 140 (k 7 18 0x9da9286abb63146286a8cb45665b2f4ed23b1d342f2a8d66c6ad03ea74c55e4baa9286d665aa8a677f29a45cd1699c7470715d95a4b68fad0d15665a9994d53d6d4ce424ee8a86e844850d96a76a4e54a4a769196338eb2146ef242d3a3949bfe2497a7699df4aba662872d12f5650a389333348ec62669dd9d49292a1d8d5a1a2d338e8e43577651214bca35d8d338e8f35) (br 144 (k 7 14 0x161a6cb4a129a3aa4c42b7a9694dca96ad2a8a0ba429a47914f0e52341c68a690a691e53b490b6cb557526823734d516fa5147243742b91495b50d4b512435737912d55e9a29f2a2fd5629b2d0ea4ed2455d5c5ca4c8e11a790ead093a6931a96a8ab6ae62e3173359172acaab35) (k 8 22 0x2f34d0b92668b595445165e51d24bc9726969210d575323c973791a286f24173a5a48991a61aae9d45ca74aed4493972c6f14526f2ae9a23471b7521a5cb143498aa8a9345ac9790aade5c527551515323cd674221a2653a0e30d574ea25650b46a359ca863a646922481132ccabb59179276b3491792772a62a8b0dc49891e4b90992e5a212f28d37aaa8e9986937aed6486862688448f2c4d55225dd86cb2d0b2d6599584a3de45c8d2acdd4a3e15a22f28926502616924ed374cd2b04fcb58e4b5766992b9f93b99a932f0a325cd396a56bf86d040e32d668d65f8c52e91e0aca461aa8cb4aca83174ad474c8a3cb44b6b2cd28c92276a68ea4ca2f593c893a478950512176a31e4bf5c84eaa32d23e9335)))
(br 86 (br 178 (k 6 12 0xd156551161c48f25cab3130b92fe26bcd0c969a2a4a8a9da4611e5fb4c47bbe5e59a871950456519ae88cd35a210668cbe92b0a8731) (k 8 18 0x1214c49692d8ca6290a8aaade44865a7554448e6e8989f45cbf3bd232b249cbfa8c4cc49721d6b32b9685666f092252ba48811d45fa6495e25790d145e12bc909ae92559081309033a9e4b917e3a89b4998951675895e5b5695ad12b4c6065e65b5d03add551225b56750399345498c8778f3492e51912d5b632ace847da268c972a4a26434d02e579a8a2eaccb50fa6959a4863a1e539de28d134788aae9665768aa4d36320758c972a48fb464b9525134d90d5caca922e5599092b29cbf4de5a29d2d514bf9892d2fe334329aaa9492e559908aba5681a7623966a4d3632232849734d989594c519a1df495a46409caa4aaa44ca4cae5a2265fcb6863455d525439896d5244b4e5a1a8b7956495a26a1ae64341)) (br 151 (br 81 (k 7 18 0x23c934ac4d91f0350c4d63226f5f654328474d0c48ccd5419692d5671e4655550472922544cd244ee118632db28279d6689de9248d094852b818b2974715045c8f244d3417277c38624e89e639d43952b244ee3398e99498aa9ca9593e489dc2731d0aef49c4993721493525de465d621b2b4852781afc4de070f) (br 66 (k 8 21 0xa8c64b4a8ab085cd966296a128caea898d15f8ba51d23909454652d23321ca9a48c9192e61a72a43a121a968e55152d44cbf84a4221f4d4352d545a1486321852134a044348798ebe4670625c98b1d0f2fc5fa1e63a6a762448ca124f485132fca255e248ca625261a4c6aaa290390df429b473958e4f84f57d172ad4e42519879036bce334d7f5911348e1a276a2bbcfb2fe422e66284d043448143e9a4665a84831eaad11239998a8a2d2bcd352d091b293a95cc5198683952b8ba9c98a1ac71a240e1abf43eb21de7dc34869a3314268299) (br 56 (k 6 11 0x499fd033ac338e33f8f227827cad36c743c8198e970ee779a2bf1473958e4f84cd1c7339496a06508ee9114281ad49d77a1e09f98a130324d7e8f) (br 51 (k 7 16 0xc4d128444cef1249e5f8ba691022e89e8997ea0c24489029d8eb3b927190d65f8e534c7f2e84d284928911e26e95b1e063955b939f675823ca11e4894987953936c7109969267f0e591a57033adde1a675a07174b89390995c0d7e344c7424eb4661e99) (k 8 21 0xb940c691223f93a27a82b4a6243e1243d7243d1251d0f8cd341d44f274d21c97234d132112d43487c645cc8468a128c8969a53509a088cd366a2103941ea049e911ccd325cd231d0f34cb525e7618887cdd4f819424919f4dc4d1dd22728fe31c9f6993a4bd84243551c7473958e2748377a1e3312364cd363891b1ddf131a64bafc869f640c9758c8f8ba561dc969267f40ceb779131e481aae9dcac0c2ef2799a3cb94538ca47a458e0d3989de89a1b5514f4de067787768a454704092297426069dcad7e29ab2c0d0931c81942d13944ac4f81926639f668cd51987a640fa44b94916390331d2e878773bd7e075639a64897e879fda21ca7f206264ab3490950a448ca42b518ed30ee62a5d1e5d))))) (k 5 10 0x26aa6a6e13796acb4d1d433a652631d0aef12d55dde4ba1eeb)))))
(br 141 (k 6 16 0x599476299aeb04ea8e830f4752458d28f7f25f632b5d681afc3d94656aec24ea90f46714e9151cad5f8a7afd7666bdc15a5dc7d17538bb3360ed3) (br 131 (br 140 (k 6 15 0x639ee5f9acb2a771f13b4ccf6204ce3887128f6e568a72d71248d3b4cefa3beca9a8491c4add4aec5f9de71d1cb2a6a4fd2f4ed35639ee4ed35779c65a9762ed9ae5) (k 8 20 0x93d6489b12348d134d325c99a939d62fc3944d639276557e991a4699765fae45697e5d972750a95f9a69d0ea5cb16b32d024f996397e995e4a92e44ce562655a5d850a1ac72e4bb2a5cb5996d44bc85cc35510bb51ccd86b16b34515917f2796a8b49149a6df40957292256b1c56afc2ece5ac9a4b90c4a4ec734dca5da265a0c72fd32ac9732da8869224b9a2a936511f55e8a256c73ecef38e76a79d62925465672b1ca3afc31d9944952a497269aec54af23a9125ca8ec596d04549124c972a485dd94c5274e52a44928275a4ecca242458e9918a5fae4a893b4996cd44ea9ea290d25b4d13aa2d25122ea968925690a89bc87f3ac3fc9d8353d7d548d32ecef314bf5c8b92fccd17e5c99b790c7334bf34972752744b49354b16b222475a4ea92e66b21)) (br 86 (k 8 20 0x525314845465a72c64133a8c4c2e4efa8cae5aa48d0aa23ac25790c72fd32c0e65593445fd24b9989036752d1a65da0463a76479ded152632292492e46397ea49728990d340b9729095e6ba68cb531485195269b6129aa48e511e59a8b4d8c8a49728990d5c2fe5a225592e64238d2d516628cd0c5c9122ba909a2a4d363229b192e66224693845d037534549176634d84df46265ebcab2a49720c73beba42a5b1f23cfb53549556122572d526c21f6c73beae31cb9334e5534a49125c9cb2da184092a611d579565492e54398869a25592e64341286c0831df761c4af2ac9721a32d1772f1d7438c9592e6820bf4ccbd611894cd3468a86b0a5f192e66365) (k 7 20 0x31c4251f40d8e6897e42bbc81a4e7183bb14bf7790e4b9a62fc4ac913961268bbd3334d8e3bd2d3ec849dec734dee0b7553aca351d2b24467109434ea8c881d354543498cd51942656212ef72922c71de759f671b4451c91639d67d89b7b92ecd14ed32e4639c65cad53228d474ac9119c4ac9139532c71193953284b34b52e4d3428c51d6a3afd1f2f)))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,true),(138,false),(150,false)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,false),(172,false),(175,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3.result

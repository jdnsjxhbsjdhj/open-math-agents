import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H4.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3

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
private theorem closedC1 : ClosedState 0 238 (0x1000080011004000000000000000000000000000, 0x144101c4509400400000000000000000000000) :=
(br 143
(br 150 (k 6 13 0x2646bbccf731ce312f3cd9a7185293258bccd752c7995ae35f99e63b842ee0e638bb31df60e5ab8e5bdb34bf35de671adc4c5f6919c6ef) (br 134 (k 6 11 0x11a992d23b9a25f98e6b8d79983bc4c89ccdc6b7256af93b33dc70716e29559629a2166c516e775a59a4fd634cdaef3) (br 174 (k 8 15 0x81a0ea7b1cd7206bf0a52c5693957e5a872bcd073dd9a2649fda4e563d0ccf24614a5a99e9d2c6876d1236b9565997e63a0e678d72fcbb798bb2accf71879ac6bb1cac733df6b70b16355a978e55b8e55d58d2259a6399e3aa34162ad1c4b72659a6bbbc7182fcc73bd562ecbf31d27132cc31cbb55e26fb0fb52962e35b9332fccf1af0327649bece3839592f6ab93a99a9446cc42dcab469664f9335296a58b3499b5de6c5) (k 8 19 0x17ea533c996ba762c49933cf366a134319a79b14799f66b8e384adc55d3f5babf31166719f695a6638cf7089244792ccab56b5cf31e6599c6991ae71ac4294ab448ea58954cfa18fb4ad33089185ae7b9327999f4338814aa0aede65aafc7da0ecd10771a0659976cf13283b1dc233c35c9f5d9f671c1c52a6615ea52c4b5308ee2ece37d9caf362824d9a4f9a258ab45899a68a65de2d23bab298a9e7095e6bbcc63acc5d95a5f98e2edae778ef131ca4c54f44c4bb5843b14d15d956e30c73be274b176899133f916a58cd638833cdab57bed6f55))))
(br 123
(br 134 (k 6 12 0xbb5299e558ce3890b1b13aab9263149d334b1a4a5a57adc31ccd4292d1a88a32b4a50c5be954a4aa8a9918a55d494b59aa28bf2ecb757a26f3) (k 8 23 0xe14fcbf53d1b2670949d3b17e5696e2b4b75da362b6761a6a514acd344851a2a11a2911c868a76250894555426c7b2ad1b2ed660cf4dac3453968671d949a0f326c8f2dd7e63a947d2146399e912345f99e9514a99344c218ee1235271cb433a8a3947c6aaf651575292b6d525b51237517e668aa3a99ebad7451eca2a8eb4d3953a14a4693e28556f3038a96aa679caa6c6c7191b50976c7aae2869257add8b3152c25b495855525b4f8da86345c618ab338e663464669bbc699c6599625f8bf2ecc73455a15542d945dd5c1a745b2aaab9a844c51ab4a4eaf5b89b5854f2dca138cbb0eea5afcd179c4cab96dc2b6a3bc34cbb52e36ea728c6a82bf4ccd1162ad29f1baa885554c539533a68612c42fe922fd5ef32ee8b2b))
(br 153
(br 134 (k 5 10 0x11349d312c6bba6289a4c2c74a31b716755d5a68aaad2489a4e98d5c515de4698a939a73b) (k 8 19 0x9d99aa1c1caccdca1c4c15a79ac99a89cc43150966943aca9689858d652f2b284877a54cd988ef89d942ccbb7799e699e78f499594bd5f25e89df41c3074dd433beb234cc589a96564e158d954244ccd296e1297090abb2abf31ab8e120e79a62c550d5f8196554d7d2cb314be9244c5960ea4a62c5236ef34e77550ad41eb239682aa8ee335132b289d0c2b6b2a9cc6ca44d9b1a679a0ebb5aeae18f1318b31819614c489d54b0aab079d93b5dd314be935d2ca7298a34cc5aa862c851315762b3489d966233491103aad660e565134c498d95039b93144caaa63572865613a5896a9398ab2b352fa4d3477a2641ce39b8ef3cd0744ec258537d49133ccd4b366259d4b60c49ede87bcd2fa48a5c1cb14bcf319ee5818ef18a699df555267745))
(br 113
(br 163 (k 6 11 0x14344d374c49ba62898fa49d2284d3427684e1e92b2965b892144e075d14a4a90a53d314def6cf8daab98f2d13b5264e4ee3696c346997693aae81a7745) (br 193 (k 8 17 0x50d134dc4fccfac8ad2d57e89cc458aca629212c4454bca5276abd07662bf031a73b55f424bd21be88d98a79d8cb34dd21b5ab246c9f9768dd947da875725e58d256f5527e5dd098d898aecfb5ac77ab9234c6ca2c52fa48a56cc8ddad5948e7615f97a36a56cc62df56b566075d06122491d94b14c8c71a663bed8b5ac9b143abaec69a4e63d256e5248524de7452364bc5bc9e9249eae49cd3566770d2068d959254bf2c6f613abf4bc952c71a18659a94ad2c492564b12fcd133cd3488da17f3143507ab82b6629ba0f651d52f2fd8f2d) (br 198 (k 6 11 0xa6a8b3b213572ce3865e58d2418f7552aab2d20e3be629b89da4ed6cc5375f93758898cb545584b7a07554deb2ba9234dd6949e2765) (br 203 (k 7 14 0x46d2734cc725e58d2449d9e5d93e6998f3b18f2d13b4c9e65b93155498a0e9bcb545124618b70c33cab58e5aa8ab4b96b2565622bb433bd4910ea6a8aafcc6ea54d0334d4549ece4ed234dd6949e2765) (k 8 16 0x4bd134848d916698c35d99eb12269092a486ea3456a72a746998e534d23b90a2750934eae4bcb1a4a76c528a96927385454dcbe95f23cef5ba4687b39274b55513e479e69f99e77cc4a1ad737ac9275d56216e39553b5ab2becc42649198ab296d54ef524accdd7e1df53395235a45bab2b5cdcaca7e5fa8aa6c9e276529a5754d5167631e5a4dc50cfe36922a2d9caaa6e95263752b2baac493a5a5ae6ebf17b5ac779bad293c4ecbb5116939a649cd32eeae2e3674be9246cad9d8e55d65a5f4aaa9277a6ebf2fa9517eb72869bdacb1263752e65ae629bc4c2ee272317e555375b8a1cfd275bd3779d66cbab2aaae93139484d1555ab95d395459d9592c52f968bb236c5262aaa6ea199e77d64952aab11533954598a362b65aaaa6ebf15998dd417f875beae9185bb1cbf40e6e93c4ecba1)))))
(br 163 (k 8 19 0x1e68b40c2fde63da076b1593358634c8b43d6e5996a63bec7da071b0479e69729d8681a0e4f95e30d132bd075b8c32dc61abdde3bc89a8ab72cea2a863eb344c9deb369886a8657a26f341cef5f85ed493fad290a8a48b4d032269da4679a06af6bac43ecb334d1b66ab29097e1ae5f9a7496a4aea1b611a6a158a74a19491a6a1c1ebaa28e12caab9a2a7a92b72b6620fba7adcf33bcc2877deedb074354955cc79694f40d312074d55d3b90870ac6fb43636bb17355e265998e4ddf62d65faf63d8bf44d773128b2729269a0737799432875d5842ecfb52ec345206b0cdc322acaee06aba8aa6c850d83857a0e81aca9dd754d2770d8db147da963eda68190350d4b1f7374b53b838a19c30743ca79c2fb8d9072ccef35c2fa9ea2a626bbed6ecf) (br 86 (k 0 0 0x0) (br 103 (k 8 17 0x5cd5752452d214be0e15e5996ba12249d4c91e930b32d4934c91f6b1f66b91e54e0e6f17b5cd6352d5383d6418c937d93654d7626cd7598baa8afb69adc3366234e6e297375f60e31e4fefab5b34a1ac3752c4c79deb5d2e3643c33575b193657ab26ba8a98becd35bd941de992430723d262648fb58fb35c8f41cde25b074eeb231efb2ecb315ea7b4d6e4c4ef4dc52e6e81afb070cd4994b5d6d62fd9f37c6c50d377d8fb69adecb972ae26ecd59d4b23d074bd2149896b4d53b590737896a96a9c1eb20c6fb26cb32ec5db4d6e236accc54941c8dcdecb8d0fb35c8f187074991b43ed658d534aeb2126fb2cc4dd5eb1a4ed35b91b23669cdd7d564bec1c2bc9b35df65d96669adecb83) (k 7 12 0x9ba4efb4c5132fcc7296aba1e4b976ef17349e26b0a92aa8790bb529c4aba1ea69c29d21487aaea19890f40cd39bbcc779377996349ce17d9a71b0d389b067da966694bac9434dd7326ea1ac345142294f266912d4d764634e3707))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x10000000000000003004000000400000000000000000000, 0x4000004104101d4519400410000000000000000000000) :=
(br 166 (br 144 (k 6 12 0x4bd3b0fb41d0f60d1243d3a2770fc6a7ecf0a744b1a4e9194950f41d9f4713b45d134e92529d6b45d1240d1345f1af7155aba5a9da0733) (br 140 (k 8 20 0x36a30cb56161a892744961e83a5f5124b7918640d0f53d1c5792681a929da5a92855e1a81a93392076966481d752da39472a50dd090f4b72e40d9d4b549c19394b6f24ed4940d2db7854c0c91a770d4ad2fa8b142b34724a95a874f819a55b4d2ced51564c52aeaef1585868b7ab73b4961ecf186177172bd0f89a76e321a54a8692a5e40c8b29cb549481cb5ae287174952b35c26e96a7579545667196eb9b462622e7724d72f7) (br 150 (k 6 13 0x13ec4a5e256aea7f8915134e0654de4d15264b0707dd65395258a2b29cded9754d6e699524e5492a52534e067bc5d1b16e2cd8aa1aa22dc5bc5dc6574bb4945496f17345ef13) (k 8 17 0x699335baba2275d1559962aa3796245b88d175263170225697d5d0a1a6a8c6d234bd2b9d889d44c550ae4276b95853a629a4ab92b9d9474bca3c8d432aec0cdd2b5471244c99d8ed24ed33546f2394898cf429cb691cb792ea242755111b4fe9e3459a8993f9da2712276f7276e34cd5115189a1e8baa6d240d7344c40e668da7f3b13f9da26f205fa4ca3899d6a7dcd3b5cc9497a2ebc98a53c87a378d22e86b149fde64b4921eac85658b470f35195af2624b91a5594be468ba6621a7da0f79244d131a62951bcc0d8117986a0e89cec50c0f3b586e2512224c22246114922af2066912f59e0e87a2e89aa42069da26de7198a9995221ec7a2689a8da4879f689a0e44e76b992d142f669d3cd730ceb8d91b898f72af3338c44d3bd296ac2d465634c1a549284b94fb165f39)))) (k 8 16 0x16ebda65b158579544c516e548ad30c61a656d2dcd309aa9bc8549331340d0d4e84cc4d1f40c4cc36a20f78ba1b6162cb4bc9795861a62d246474ab0aea72897e15511b5615426c6c25cb14e586a8b392a2c0b8ab09512c3ad275c5314a8e565abe8c54ed49ba9512a24ecb6da60d6f544a1b3a4cd51729334b51fe292f4b6ea25e61e772a2677730d2fda89d2d48faa37526896e94e5bca64adaec6416e391fca94647daaa96a268ca1b612b6f244d0d4652d30b755842e49186ce53b21))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x3004000000400000000000000000000, 0x104000004104101d4519400410000000000000000000000) :=
(br 190
(br 172 (br 144 (k 8 15 0x1368112268ce443555428ba38ae486a1622a5ea90cfa2b6ab6a1aaa9420e51914ec1d54668956d394c29cb0d428a4d14e55b497a775dc4ac256de4aa96128e99ed438926726d59531b4d5d45ad742ad5572149d2b6abad75b139555434f253430ebb434ece52bb0d8c84376ab0ae45cd554912519e48b9464e50fb56b125ad76f275272ca86a216819533144d070a957a0785a696a0f26889a8c9225c953316a561baada72895a268fae48126661b02791078baf268aa6aa9d) (k 8 18 0x2a32b4bc56cccd288ca1e89e95326d78a2a58a47d0b31487d46ea545795d55b3115122e91a2687d74f26891743d522a2d161448e06abd76334d2baba88bd358962a32bcd2498a936d25ee514934454933a493513c68baaa44ccbb8195f9922e8f932d144d3a5251362d5499a4e9181c4b942b44a9396a25d54d12a5d62d141d481a269d23e89d46ba44d8aaa8c551d2b39067a8e4be3f392469dc65494c4ea0519e4a92469a388712548fa44b925e799cd743c95250a72c492a38894244b91e672a4b2b8d0911e672caa92cd629194c6f24ad3946531396a30d)) (br 64 (k 7 13 0x225753342378d1e4aeb164a66d24b4d454516928599448f21f78da4c8457616a3a6642cf243d27092cd4cd8a28b034ed49bc862aa248e6579525533111397a8a938c353d25346764ed0a13b85afc43d5151e6275a4a9daec85aa2a3b0c98a56515eece8f2c5818c52169319) (br 40 (k 7 14 0xc5625792e493aba99af34910355eba9d95268a93190a934662a89cb45119ae862465a2a49cb39262759ae545b158497ce57934b199d999c0aae544c5818b3a5ec5396930d2c20f331bc9125ca324cce33169325071d093a68424e16345ee5de2512274c0a2732999311a2f74ce726253354842cf26895244e369321) (k 8 16 0x103524d12a4e54347bc8491939664d12e54998a4e40d499290d524d18c9333de429f2de17331465ee46546baa265259a0f254a746190a3449d3b8c8d15252798a4a3dd3390d4c6349d90a8a18b499893b8cc2c4ed0d90b02b0ad2ccaf2a292b44c3ac95cec61244a11c8a181c36720e4a1435994845e676ceb0250ae448672e0b32bc9e4a9988b95e599928b90e47922440d3b308e21c93ad143462aa633a115268a260eba8cad2f5a54955531868d10f78d8f789aa298a570d9ca8a575c95cd814c43cb23495a64a10d67a8e858d17ba243ca8e859134928e7bce440d0f42d5dc6aa64234a61c35210e23cd743a97242892d12b491526325a5795454925739514ae9a2a4c64869a3310d18cb1aa48e2574c33c93a54c844389))))
(br 196
(br 166
(br 144 (k 8 19 0x24a7dcbc41d0d9293b7d90756d861f686a25691cb3924b1930a72b2a792a52d4e9391e4a92323c9d43488a619346198456cd1434fb3488a4f98689da95756cfb434abc1d814b7424fd0f3ec96c1f2e285ab605494b70641d2b4c4fb40d1bc6b3c97895a96cf83a4e8ca3614956d86aeb0ecf81875a36c32d4b7b868db3e1e8985260eada8689b0c8397e98a8659a329da3689a1b25575774718649f0e277b37d88ccec932847921a7da768925e95dcc87a8e93c0f6a1a52d50268c6479394d1b0e49df686a255dd08b0d64ae9e483a1a8916a68abac2c64a94e9616d5691f621ec32dce7492a449e9254a7f1b0b131564895f9ae276cf34cd70a92277e5d93ebf9292522489e55592e6abb2b192a56a11b9da26a2afca734cdb13ab32b4b7688d127545636baf7) (br 140 (k 7 16 0x25a81112348e22d52534abab2abc96a92eb45f98a6196a92e65030302d5034756e0685cac40b6c12292a469ca74611d4a2a8e91a5a9c90b48b1606216adc0d13959b75d14546d5dbc845a058a20e97a56af40caea9e5a92b59d5ca2cee7220585315953ac344990a33c2ff42f742e06236cac2ce39d8854ec859ef034e885c0d3b1269da0639bcb4451e0697a1e6561b49) (br 150 (k 6 10 0x2069f92530e56728a730ce393c1c72a56fb2a27dc6c2bae54acdb2a5c62a32b2cd8a53d79495ef132babc9ca44898cad635e4eb49c89a49530b) (k 8 20 0x2a549054c0e4e4ae930b236fb0a4a9c53b4607231ca53e0654a930f0f742da27dc4cbc86153a62c8d1328b2bac98155d455e55998857a76d22a6a24c5235e692564b49a44ad5dac8923cac23029d98a9244af3952b2b0ad2c52bae4aa2b0e14ea564acac2b4a74b55e44ea92b4aa3a5173850291b41d3f50c14ebf344b97ba0f2b13a3091355c579429dd847944a932f112a8c8dca2931b44c42ed2accaeab0d0d181a26879130af286e65460634e76a4c6c33ea23455d7b9c72b86ce4344514eb5561a41da293b986da36959eec0aa55d3ec19e5faa657070f25095244aab0d5788da1b615a676334f731aa9112b48eb49d535115154cc60646d270e329e1e8da078d12f87a1a81b169325))))
(br 144 (k 7 14 0x13a548a161ad6d09f6bce1434b1abce541c70a285494ecadbcb1a1a53acad7421749286f24edd4071ae9ca692a53b6d0fba4ac247d0b28451d8626d0bba9ca129e49dc64a9bc8a3952a5de4e56374263454de48cb949a233754ecb4409491c561348d154a722168c9245110a5b99a391c4d110a3e9a242c9a12aa461a92429e6f345) (br 152 (k 7 12 0x54c7d2730d133ec9fa566292a3ed52a4c2c959b672c644fd398f83ab424ec2cf7939f62a5994fce5345492927587a275513a44d8b6d31a2a99a5a4b4aa2b0e3539728a730c9fb965a6342765b793172b0d) (br 140 (k 7 14 0x24e91830c7126c34953466f455b497d74869ca434732d1793950d5265aaeb6a750baa172b20649b028fcdd2f23e91a5e71aea4e9da5a9d081cdc2bc932b4beba2469dc0e924ac40aeb5d217499683497261d152d86ac2c5) (br 156 (k 5 12 0x952a2e507bb158356d5138e5687a8e514dab0e68a8b4718b2f8f99d5b591554993965b0d) (k 8 21 0x16156d3704d8fde42a49f2dcd3bcc8c57cac4c94e5a98647f0eb5a575107d9c5616a6561a48b29e462e4718fb1444d3231575aeb3228ceb2d67daf2129e416e28937796450a0c8f212d145146a38b1421638a75322ae561a2b4992eac54a84c9d44d728db1d6a28992872a62c34b0b947218d7148fd5532a89456b58a0e4811c4a1cac342f239094c586914bcada86d746796e8598a950bc8e4f2e524875838a772aa28715158b0d21ab0e64ce9911c72ad2aeb5d1554358ac6a8a95394d22dca79f617f0bbc93481a1a4adcaa2d443e9166474abcaaa3ee8a1c5795146aba8a2a9f0db0b141fe1a81a1642eae9d54cb4839798f9f624f798592d47d5525e918f25cde61a47cfb2570b12d2490a43eab0d3a885c7cfb5852313791a5e8fc358b49))))))
(br 202
(br 172 (br 98 (k 7 14 0x10395a7640e5e91d3485a1a31a4eabb0326693a76a5c2d134369a23e85d7549baac33154438892a6ac248ebe4ad23bdd145488aa4b0a2a48130c8fd268a5252f4c44c606a4d36ba2069da934d5861b19) (br 168 (k 6 9 0x10b12b48eeb0330242c43e6e98dd6071922685854c0caf8cd340e5a28588172953450e2249072bb0b5495d42cf22ccdb20e81b52d1352a920e89b9532257071e55b2d) (br 78 (k 8 20 0x11323f0b40c85a3f750d38192245d022048a5c90b5492768d3445d13a6b9485a268fd5428ed6a175772495da5812bc91b02e4cee9a4c5234bf62534af1a931b090b4c94d8192baaa3f0d03c9233122683902712637520699ae881a0e81cc9ad5748a42d135491f30c33e1691a3eb32a5a20ab2ce163890b30d6e54a644c8822aec61b2d22683aaac0a1a42c794365a1865aa667124444d854ad0d389e41c616cd8e499916a93444c6aec7b72c09139dae69a4c4c3344b95b46a1c538a62549a25cd5579614389525cdb4e520687a0e89d350a5b4692e5790d798a5683d36ea2bd8555d755b457d56c321) (k 8 16 0x22e919a4790a12e449aa8f2c29ca8694daec846888fc2c57deeba72cc46c59d2b6ba9d9032bd3b2169b1904995ee53468a3ab4ac0ada34a8cb943cd24618996890b48d0341e922dd523996923464750f2409521a2679670b4bcc34ccb61a1860e6172d216abe950d988b0d54b0b9454c356d4b4969ee9d8c35b9422162a9e5193aada72dd6437928a2a65a9884ccb61a5d642485855d4e52634d20e899332d1366996f0d12d86c64a6a5a8690d8ca7c96a1a8c8bad1cbb4ce42c33ae842c3213a885cc579a690b5e442d33a6af321a4885cc579baada14985cc6baa2949394d11765baa4990d21ca4ac2cf24c881389d65a0b730c732d515616c61b8d)))) (br 52 (k 8 15 0x11753d33346ae81cc498e044ec9485a272d302302c68eb21394d19884ec861a92887a267dcc58143525cc921666c2b920642c81cce4240e4a41ca996933634539768da2e859f72120e8da0725435124bc66c9429f5d97c358b4912785a364cdf642e2640c99a6fa11223a9ca890eb4995e9d13ac586a8a434e323733276f792da481a764289da5a1eb44792050d21a75d08d0c841ea050d525122937515e1ef3148d474ae06a4d745d5698195e9dd158b19) (k 8 15 0x21a92b02ab942bcac2b954492da420614b44b91e4c28698b1911962aa4344c598912b0a1a54c852855142d7215286a8ac88f3314952dbc89ba670d51525b492d33a96b450d8c949545311a2a4c65211eeb7a663dc876d94f43c7b99a90c5c87918b4bdd5156d33d99eca4aa2988d18ca42525514c5192332d484f777133496d2a4aa22e4d152662969493463290a7c5bed2a4aa252632526629698d5be4353292524792a64296896adabcb23499885ab455d43549486330bdc8e487aa28188ba36899f731bc9512a2a996945869129087dc850d0a996a6286de498a428b9c6484a987e345761ac5a482260650c354910d44d122269321b495b544e33159d20e8ba8e34cd72fdee30c8d112451e59e3dd8a5473b031ee67921838bb51cd133cc32ce072d0c23a903a8a7671a1462d263281)))
(br 208
(br 172 (br 144 (k 8 17 0x4c52d6a50d173552aab6897a16a92e430d6e344c33ed034667639ba83450aa92e4790f25dd89555b426a1ab6a5aaaec4e256de44b50d0c31bcf7c2d747d21ab5388715350d689022ba3e9c48124af2554e55350d074a68e45d9a6715c8aecc5856a4a3aaa429759695b793c96f51d69434e52eaa6b8a72cb6327509a3c9227295255d3b5c9a22763d8c8bcb528c9e4346eaa92e46a1334b4e598a0e86a33b1735793450a05a9a7621efb12d4723c9735512f4ad33a6e14e2262aa9c4aa9e4aaae6729d) (br 140 (k 7 14 0xa920456aa2e534bbd714a8e74c50f2269a20714cb46a211e3eb948540827d0bced45524a98b4504ca746968951a28c5275455485155240b14d14a97972dd499a56b098b8513aa88812a4697292b6d16b61c795e4b581a56144391c4b91a4b5515a2c29513149d715534d11f3532d33b513168a5169a396da40d812bd1f4bf0b0d) (br 134 (k 7 14 0x42d7bbcc7d132f33745c85cac2e73ab0b1433d033dce395a1ea3a2e2865b9d445ca797b36c58fce495ad69cd44bc8eaa89614e5b123e9c976eb28eaa42d5f2f7792d751a29396c58b2d14b5155195a1e6062f4d25a66897aa4694e5ca6c5033976b31) (k 8 20 0x43c87a269923e85af2ad16387a9699d54c514b85a268bac68790f45ebb751754eaaa5756162db4aeb9442d52263a5689ca17568a066d8e445f4a812545b89aa91756acfb8ba06549e48b89a85a26e50eb8bb5b55bc844ef6aba66a91a598933b0e6426626e28e35d0994de1645e0683a26d14e883a26956647da0e89d743de2e81a26e53a88bcc55516daea848bde4aeec4ae975555539d20f6162cb489a1e72898c2d1322699e751f3165b512ae9988bbde267d8c34be0657493aa2e52a61e133548bf4ad51cc92bae9a3036753b858d2aeb5d1ad18a81abb0b44e62b0e64e534489871a4f0b4be2ea996d345edca2a685aa4e52694d5858aa8d1447f22d487ba671747ca8a87133166244d31728c52635d41d1343d454ab0b39)))) (br 140 (k 8 19 0x28ea2a4f170c2de4bce462f2d10b2b36c4c4d73ad27514ad58eeab696317cadc8951214149a59d3c843ccf3de626b9d6a2a4f7554569ea8939866b95b75694eb62d6d2d525d6c0c51d0b316066da573b12f2d51333d0b41eae274a2b0b515e65a2eb0b9d8b32ac3ae1634afcad30e06d11574ee1622f312574535d277b897aec46a5ef733c89a8a10c2f0a4c4d73ac85d8d2725b85cc927514b592f4ee16679ef75c89a55d525b4885cc52b4eedb21098884752252129f2b4e6065e67614e308e46957c3453cfa2062e6896a5d4d22ed5110d4ae9e8bb144209a811a78aa9) (k 8 16 0x21657a0689a1e45d1343c96926aec2d8aa8cc48911396d850d10f45d0b98a8a1759186887a4f3b90942cc889e64879f651cf789cc466643c951551abae47295244a4a4ed738687ba8e99c5cfb28b0b1b713127819f689b9422f751c93a6283972aa499a8aab942b998de481a56898b9af2babdd338b8fb44dca4c4eb095e445d184723483944abcaab0aa125687c0c646baaaaf33b868b9c1d2b44cc2c3489d54a3a6731185576ae44d2b43676b9908f741d031d71b20e89aae51b965b391d6b6a367da2625690dccb19d70325ea1a42af868395512a65703a292b2e681c367220487a665d98a899032bd3b7b9c6692e64b69)))
(br 172
(br 144
(br 78 (k 8 17 0xaba2695a6785272263b1095e366268d3539818a9579b125f398fd545acc39893b6898356d6f8c83c953036051f2beab7509da7fb1baa66cc933c28624c41a47d30d73d88315a9c5793448fae4a6aa6ab6d1554e5a9348f28cb944e5315854e4e5615a843d3b47ce21cae451245192a5a24ecaf61879586f30d30a98a32062dcb03751a9851e491345319c899e1447f0b396c4e35d07d30ce2488b74ed521865b9c4f24ee332d) (br 58 (k 8 17 0x15509c973032beaa3ce64348923ce049886d9e4850f4cdaa8586aa692e5a22e43d3ee34465a21a3195ae14557622e5a2344fb0d224a3317dadd450a6268b94124999c46996ea1ce4adc29752178d989a52b5b1a4d74a6b6261581ae8b0d54e5c6c34aab028cb0a0f4aaec4d1c69ca6c4d8e361bc90e23ccb451d0b3c8495ca322e55a3882060e85a06899e4a134471226b9aa9ca2444d96e30cbf85983aa8aa585ad729e4711cb19968855861b79) (k 8 16 0x19e66d156d0af5b94266d55854b44c6064292630d8d9695325a42c2c85976c35b8d15752d9d8679e4b950dd42158d4356d5552dd88daec5858c9c451575ab95e9d8b74ee5a24eaa25a7950d844092221b610e6238ba345ee91d34489a375348a9d0c9b49e726943910a2e8ca9b19f27176715c8a2aea93d4c4519e49976759565fc2c67cbd522445fa7775174ad284248ba3e94250d5538aba86ae4064651245d214ad4895d4b4e2187751c45dab503192aa9997616acf25cb945d073acab2ec48b5ebf8588a1253b2bb6797aa6f24d)))
(br 134
(br 98 (k 8 17 0x33b2d5444bf6ab4b320a1b7b06dacad1f45db1ce83c94214e765a11734942c35dcb9b6ce41e672ce8aa5d09898654cb48ba8f395271a1a4a9b6b3abcd8442d2f3c9915a581249520f234a44214eaa24ad174be721a45d2843b917599e4a91290348c3ac91aee75695b5ad27ee4aa3792ad3445a3234972618cebec6f30ce2249192337923291ec6c248d1345d2f4ad615a5916069a1c5692e7a9585916c6734505793ae4aa31948c81a8ae4cbe9a2a2adcad2f25ecdc7e72465234e6c385) (br 168 (k 6 10 0xb6e7495a474d6a58d4e42a4a12e50a4b5234ca9a9cb9426449186d1a15479ba564ac4fc8e9a9ce1438896d4d774c91f8592b6192d48f0e48ed6256918869b45) (k 8 19 0x1474bd790ea4889dd7722d6b924fd3740ed2206752a732bcd34d4db58d25f3909925b6d5754dbc8322d6bdd5b51e62bcd34548d36d584990d1265615a472b6ce4b0c653a1a6b6e752d206aea5bb109a3a92496d8499246b0d271ae52c2d885af22d4adac0f1438933616c485a8e8fbaca34e871154ea10b57c72b6a64a9bc8636ee61c5ca1af75318dafcbca9a5e4d9c881e65815e69a16d96ec54da4d5451d5b978b9d765691957e4b024ad1f11f3dda72f9caf2674a5a6e8fa46979234be9a60f3b5d7244eac3815e6338512f30e865496e48d9b4bcc3af85fcb52b25b1f858c309b979864bea77b0a9524790965a55c258fc2c27cc39ba46675615edcd96c66f345)))
(br 140
(br 162 (k 6 15 0x9d92657a5ae50c39ba675d186d12a6618e585934a9a16618940994287aba95a5ad4ca9ddc08a7cc36897727d0b5485d0be49dd4ad154baa5a56a05cb5106c6a7174cd525852a5d561a49234aebac5) (br 150 (k 7 16 0x19d1335d534ad0baa9a38d750223d3147ccf2acba8aa32922389320cacda22eace8e242ea43d22f57176b0ccd529d1174e92a7516e819666d9ab26ea7dfd278bde5492baa4af24ad17296a6d7455e2ea9526ea53762153757173a45d2b526c2c5296a7a76a399d2b6a2e5) (k 8 16 0x5e5a254ed46c5432879d8199d64456de44595eb515e698e76b5d102ce9a22bd1f103d8de413533910e2689a954e774a0a1e7607a5132772bc6a2064995f5d15740f4ad12a69a9d0af29b03606bb51050d4748e0695d74a95269ac510210395d1d1f48d2f0f781a3f3324697de457a5f514c9792495112bab8d35d24f032bd49a6e1481a564acdb54552c2903688aba068fcdd2b0268f30329eafac69bc7e162070b47cd3312a32fae90349e937515e1870324caf4c933bc8afa889256a92e50d12a5854e847caf4c5323973a2bd031a9374c6ea9dae8a92eb5d614e5a8a936d)))
(br 156 (k 6 17 0xc688bbdd3347cd12870344d3a47d13a8d744511744d1f546bb6d22e4be3e2ce26c513b552aa5758a9513351e2e7da26a8b948fa8e13b9113b6d2299fa8aea545a228eccaaac54a9cb2d) (br 162 (k 6 10 0x3ed2344c81923492a4d10811a692689531175fc2d5242d32394a9e493440a468f91f819796754d58552c5113689cb51) (br 164 (k 7 14 0x12772555715a53955d29a72de42fd023952242d073490b548cf3949120613e9128503346163ed0b346aa728e485aa6f32d18da6887af34d7281c9a30b696aa21683a062aa0417f174ace58590b818aa7922e838fa69969d430ceb8584ccb793a2f0b176624c6462168baaa2edd63e47df6c5) (br 150 (br 114 (k 5 8 0x17689c2c4de1681a26c32169790b2a425124d24d1036197e30cb74c899349d444d3351) (k 8 19 0x2fd222468be953238b44a98bf85a5ea90d15752344f4a42d521dd7f11748d5dd2a26d140cdb13b5f9765baa4721a3a5186392544a091d2c5d0336ca93cde40a591428e24c8723c8695029902269262bcd34a690271ae885d754d5859922889a065b17e4599e7f4cd520be9dafccd226c368a74c68d6cc5a91c532c8af2113af96e85dd4ad2566da64389a6ba04cc0d13bcb33a54a9d48f92b8395d89d44131d2a64716892f54899aa447d0b5d7535d1666691361b453a3af148b88fa65a20e27f22e8fa2699039cc9e4858fe1bb3e99aa48f96654b453a26427af295aa49a1327da27990d2cca54eb5535298af21c8aa9033ef4a8122683aaa953890b45cbca628bdd5522eaaaa54b6af242e62a92490b44cbcaeb5d091a27316447155503992468988b38e2ea9a690b3ed2341ec2c5)) (k 8 18 0x1337b9c71747cfb2668fc3d13059c2e0687a4689a6487d4442d32a892487aa2bcab440c81c2ce320733ae95d2e7321a5a222685e3552a8d34cc9175455245da222e81bdc4ae064ae770b10fa7a769fc7c40e177924689a1f51aedd442d03ae842d1f4c89938d74a94e887a269d264492b71a2a6a36d2268ba1611f38c0c38c2d2344f622570349ca913349d2b81a770b44e9ac524e959f6266ada8ebcd34a3dd56d8b88ba4ee356d473de26e51527290f20687aa421661a5f0f8195f9914d81a762a4398f8bdc0d3b47d3240b449db95134e881e645d99a950cd24e9d4c8d2d13a854c0c934ec99c5c45eeb1f44d8b55))))))))
(br 64
(br 140 (k 8 17 0x6e6ea9d12735d3b85186895e545187511223f8f24e952c517551525bc975496a2e0856dd525cc8a296b91695755b424a91e468abade7722daaed4454dee6299e61de49bdbd0bce9c117e62e459d17662da44c6177926c0c9ba4295ad2a88bb30cbcad47b8f2c581dcc6b99e38a2e6285a52527722bab160610362a448196e3dcc912690bf34cb71d5ee16ef74e90f3dd214ad57858c371a140f72ed671353d273ad214e8c8c5c75d752b40d8a1ee85dd66231492ac7452a6959b785a887b9c6a3a171728b0336ef32d16f51ed2645b9b6a6230cd15aea22b6a3a17030e3baa8ad136d0dbccec3b95a96b0a1d66ba76bf4bd8b49) (k 8 16 0x1139690a22e06a8cc481903a8c949396d6164228e99c0d1738c2a66290c3c959d62c7a52f6a3d5490a5e4d1d66249ceb96c2f1a1d61a49d2b0eb5f893a46cf0b48c9799b0f3ec87a368b9f725181aeadb0d62d243c8514a981c1d1b44e4a41d3745d1b3ed0ba49251e4895261a45d251147d1349d20696b1489886a3691d3c8bafc2fc720e8eaad8185f967032b50a44cfb42e7644ca2c2e5a44d0b509e4ae90d92893c2eeb4998de43491250a9211303214a92f3494ee4a4ee8a1ee6ba367da2686a4a8918d449847527644a764369))
(br 52
(br 98 (k 7 18 0x3dd4b46d0f42d1354cc545227690d365d758ba6739322ba93142d13549132d12bab96f51cf78195d494b0aea21548792a48b1921e7da0615d92c3c4ce6296c2d7e43d3966d241163240cbf33692cc91340d4925681a93199ce142449d515251d6d210479aeb0ac8881ce732c09912bb9998ac23dcc2ac279226322754534d72085522a5254bc97956930d) (br 198 (k 6 13 0x15740d2d1a290b324c70292ac2b9099bad63395278393338c5fa5f0b9893338d2f45d1b2b7039292145ce346c75a5e93c2e5a33cbb38d9b49292293074ad1390a5b391ee8da263dce345d1392a7369) (k 8 16 0x8d9f6899a56e5816761abada5991b16b59161493e9643495145b54583a26675995558586ce42425523692b4c942af6353d27a4cb4b4a729892155d3b8c890a629ca333b459195d5394c48ce1606103b4b2245ad4c8d548ce161a4959d4650d24b99585312aeb968842ee69d9193eeae5a53981c8440f4aabb72ce957ccb0b0d089da642a296986b4513b52a44c6aec0a1a48676929331f689b9487927839f695a27211214ad3144f221a7571a703ccc352d9cac20879170398a4a4cd5796e65522dea39ef030cf42f0a64539baa4b21103c2b4a665919291469732b6b22b0b0b0d30a92aa6324ad130d3ab8f757c3486ce45a95e90a7654aeb1927699c96d29d)))
(br 40 (k 8 17 0x545211c6a3aa3390790a4493466218b3154a4a90885de5516948567633032629ca3290abc2a6a2729a2d8a42345218ca732d17290e0490a4a4c50d496f225f0d465254b496dd58b490b921b394c58d5e5ee29cb5496a2435254852d9988bafd2d344cd7190d2cc48aa58a18b494e5192e4422dcaf2e4d31196daec818eec527268912cd0619c89254a33214690d18d1256d9892339344c52245865a90aa486aba48a42549a31918b4921a8c919aba922a4eeb94f83c9a33924268d24890715faea899a290c64b9618549a2a4a569dc648b9ee89c345ca933107927e9254c8617b9) (br 133 (k 5 12 0x11305fd86f2a4cb4ab90a81a9296a77190b912545c8b323c952b4a9252569c6c845ca9331) (br 169 (k 6 19 0x242af2152d4ec98a42b0b3230892689423c9125c952a4d6c98a9296a433321ab6a92b4a436f2d298931484a95a5eeb7e3440d0d34549988d18cde486a6292a5b51) (br 79 (k 7 14 0x103112c68b92a53b5b5e4a70a9436b6c513b9292d40e2e2e54e6896af712d4e98adaadebcb8c98a724ecf786a5a90ccc92a5a93a324961e89d4492aa2a4a721cb39344b95266244e5a4cd6f152f79089d3dd79544e3316337723298a42465214c60650931578a9968c521b79a4f44999ee4e5314b4b3aea7ba27191ee99b1b21c790f4c5394650d18b132b721b588ca2e87bdd6743513334999eec6c8647bf) (br 187 (k 7 16 0x22e72b2339664d12e5491ee95a270d2764294281a9256c9468c64a48792a53a63569464c32111754576224792a5ee484f79993b525c6629ec9c9a25ca925e55186879524cd4ae4a2746190a321dd8a4e561545695e479525192a454b14f621149928af9c9392e54998a322746190927242b995b071af133ed0f3d8cc92a9244d2b9c8d12e54998a3218642176db1a254bdc62c4ccd484f645) (k 8 15 0xc89cb39664d12e54912b6da270d31a56c9468c647ba67210bc9e4a97b892bdea2276bf344cd4b5c62fe662a58a7b292694d1396725e4873dd135461a4ce428c90d628f754466b8c4ed7f33314f6212565253b92a724e4b952662346325bd339093317e6bb6c4cce383a4e879af8f16672952688bf35db6270a93471fbf0d17baa2873d8cc92a9244e721a339524b998a32908cd44c8799a5fa275f6fc34dee6697e89c5cb7aa287484f645)))))))))))))
private theorem closedC2 : ClosedState 0 238 (0x3004000000400000000000000000000, 0x4000004104101d4519400410000000000000000000000) :=
  (br 184 closedC2_1 closedC2_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x80001004080000000000000000000000000, 0x104121d651b400400000000000000000000000) :=
(br 76
(br 166 (br 123 (k 7 15 0x4e69eb093efb1279ccac81868e24a921f995e636a390f5b852b454516673312d226ccd256a59d97240e9e2bad3a29995e569938488ea3093ab2d8db95e5472af0f98c9424e36126b913eaf26df6595272bd670d2a69793949646a192d1dda624e5895f3950e07190bf9ca9eada5e77a1b09) (k 8 17 0x595792feb2af32f1ae2fce356e4e595a69ac9469ce42bccd35eca98925566b69aa66a3d0cb89ae2fd4b9cc642c695a8f4553da6778699dea7de454963a3e25991a69d8e5214a59198634e07599692f2fcb1a08a7adb992b6cb923b7d65699a9659c8af31c5897e66c0c9b11663b0ce328a9cb4e3307145a196ebba4e46d592072f2de629aa724ed434ad2f2de330f16ec4881699de286699deb4b352f2c64a596724b54738e6a2f281206d14d55998bec1656d51ccd2fe32aaa669b896a32cd1e4bf83a6234ce35b82a6639f0bf98dd54b8d91b40d5b4ce5f090619567d93c3ec9ea12bc71d5c4aeae71af26b14a579525c98e38d6e4086655cbb651e65e16b915d457d147d2af592e5620b69d1fc4ea2cabad461a5d7f0d)) (br 172 (k 8 21 0x1c6779f7473950f1ee6b90f3bd86998f75553747da649cada570f718aaa6e6bcb5352af317d83ee6aaecc50981cbc2dd233ee62a2a8243d159aa3e4d4b37b8fb2cce538c2753b71a567da6e8fcbe1a2572f2bd1f35cd33de3281d0c2ce5626a755943692ab17da0611f4debaaa9d49d59612103aab4452a065ad74959883bdf76f0b1ab9421ccc79db8c1c5f6c69624e966f747e1b391475292a7294716e69a335d2059934440d5454a149ba543458630f8a466caa5206e59686996f792c56509a58c668aa08aab4c9b3be720a1969ca750e48c934af099d965b8f075968b2cb71fa12c430cd396a75371c66a464e55b472d54aab6a576cb2d505458483c92ac755e1a2bcc74ccd338d0918ec31625fae62b07) (br 154 (k 8 22 0x9713349d1b31e76136b150931515268fb8c8d96661b5c35e369c84eecb39584adc6d2f9683176547d479c92295b357746cd759c9dab74b4be4a12ab2c6c97d1662fb454668a29ae7b236c3131b29aea2a672f499654944acc5424e53116f199d84da76459269198659a728cd955e8ac3c4bd2226e7650a5a24d4f2852d4ed4a0f693126c0a62b4ceca12332d66a4e1f69593b4348c7da4cab2cd5ef70c3d8ed64e9f6aa96f878b517e32a44d78d9652249d055d69c0cecab1ae9cc6c8da5eca1535711769ada3ebf12753cbf6452255d691fd0f5c96966ac447d6f558f67dcbcb4a769cd2c66a4e98bde4a46e5a5c4e535d0f14b9da9e2c45b162b3a2ce5318cc0c4665a8f89b64455e32cd19a9559c9bd2c8da06bf9d9032e29cb35674bd4ba79a519a97a758f6b844acacd454bf0bf59c8ab14bd4b4de8b07) (br 88 (k 8 19 0xb90bbe155d9c94331a3faaec0a9ed31866bbbee20a937d95a124e66aded32511f40cf769a8647e1ab2d1437a469c84ed77516e37966539699451c85cd154f3f939b687bb4cb35b97954a4f2d12a4b4b74bc9d97325b2c64516d22daaf4b54530d99b8c5427e878b9b0891c0d1fa2dc64aaa965684b7b48915149daae57a3f0d24f659c9270916baaa72d843ecf7698fe3ed6e51553719685cada48d9632515615a4b98ae2457a3e818a2adad349e5a2e5275b4a91d53b20686a2aa3a34de0f7699dea1c950d456464ed452bd2735c9b3356f41) (br 160 (k 8 15 0x394e33bd270d72bd2d3ed036692b4b4d740d7e4c5ee25b2ba5c6c8aaaa668f786a07430a5959ca8faca818bf334f784830ddecd1debf28af786ce42ccb52dca7b2e5ba8a93abc93ae4699de93a95ee1defb39477c3491c0d9a256d356cab46c939a654c0d152570d5fc946896a46cc3212a2b4d035f9154ac1c558bf4e98e538ef49d6a548d7172d31ae98d0c5c9565abbca949863b4c6baa486a1292a5a9bbbc86d0c81a5a9ca13275289334cfb38d6f2f) (br 151 (k 5 11 0x16343cd75c47d9ee5caf3311f635e630d10f35e63454243466339171bcb5254a129ccb4699c719) (k 8 17 0x1190633949486a0e68afc8ca5aa2925435195168672a3639672f726286887ce5078c95295212cd12d46525256964e50f395ee394e343d9a4950746cd75f91469936495f671a362067dce47b9f686d0c7d9c7251ef1b41ed611654c0d1b206839eed326c4ab8c92bef3646ce3272b0a8692a0e8ddac86a4a8c943a2df441966719170616671c3c71b94d712a830cd9ca3683dac0608acd13c952fcf75583c7da1e43d035546988eb696f1f4dc98bee7240cfb43555a1895334bf8392d8d877a9e93a32f713c69afccd92884b19ca878f7554fb4de7243cfb436864c5094e6360bf1a68b194355583887afccd92d4c96a1a8c87bc6472b4d279c8a5ce50d556862ba7ba1b314b6361de69afd2723293bdccd9295c66a868389b34e363c90342696c3)))))))
(br 88
(br 91 (k 8 21 0x72bdd0735c9dc3c41a4699a362725e49da5a4252f0eb7c8c1b65a90d8d432c69ba9e9da871b11f6bac620cd79d85546d3666cce0e0839da6657c1e2a276a1a9f0d46ccd35d1577899a36d74654349537878a191e77ceccd2bdeebb0af4d9ae5d845abc9b1150eecda9aecd72983ba868fb341fd435d8bb4da1ed731866aec58d7b5db5e461369708b2349b27359ae8d64b8b225a49097a7964894aabc4b5762543f57b5cb941bec234a12547f22e1e3ecb241899a1e9d6b952b323e50841d151b5799a46d7211659ae420c6b4a952af3345499abb7da4e172fb335eed302d96a8356d1b8684bc34834d9722e5f6e3) (br 71 (k 8 19 0x61bece340c2e4b89766ba8b192a52715224fb15a557a48cd30cbb35e33350d79aa764ecd793d06068aa1a334d72e477a8e2c9aea97dc947d8b348d337b8528d73964e35d4549e325a5199ac96074d1254edf61373b4cd232cdee0c7d8d3548976729af2581892a33038fd0c4edf67ba062ca71a3f03434669aea1bee4b3924e9da9ea18719d4e52ec9c9ca5dbbc0b6a91fd36619762956ad786850a5acd0ee9694259b0ca794296b5df626a549393964e6bc9461a9efb81c6c2a48c92a54cb446cfb61861d5c675be46771724d4aa30cb97787727d36a147d761a45d986339c67723661ccc99c7ce60c54649b2a65a52cee8f942371865d9c6671452665db0e5a30cee50dbd160e641a86bb3ed1b3f86ba8f35514a39ca9c8914e58a3f9532d0c335e6a9da6653e724ed331fd39969754b68b1923254a821cb4f9ac960707) (br 131 (br 46 (k 8 14 0x8d3bd06254febb07717c911bc735785caec6b41b4c50d421b51a968e6176a16992257b0ce308a9a6bb3b8e526922548835085aabc6bc84914aaac19b6353c734ed4a4885652b698c662a848d106ab245868b0e699a06459c69f106719a699a06136c3292cd35d026b457956c319a489ae5c9434648d245874d25a92a33950d35788d245866b97389a39634658f4dd2125a8ca1b4d21a8ca2a2be6e90e26d63bca4a328125a8cd1c96a336bb2854cb5391af1943490c56b2244a9254a19a6cb9c646ede99d346b9425c9254e59b2118671cde6a7b) (br 41 (k 7 14 0x1251af211529d18a8a9210bc71b2eb79af4d13f379a87f13a17a429bcd7423913a27cef2a4736b062a76af1fc73471ae419bc4959a619ae8108b20d564f93a27cbb66a762ac8340c69906bb5788db4c8b4ec9f07f1cda69d906bb528ab6b85daac5da0c234a520ceeaf2758667) (br 36 (k 7 14 0x2b2b4a725c942aba934d1de62acb2531ea68d7284af47e43351163f8ab22cc3699532d09f5d8bb46d1613999a851b2bca7619c70d0a7619226bc5435ccd908a72d44859a2a973355041b98653d64722bcb9334d73785ab0c4fb3481b5d027b) (br 31 (k 6 14 0xbb22c35d77334ad1b08b46c6b5399a1ad5ed338c2ec8b34d065395ec31395d5259093a9b91b2668da073b284cd38d251c9611c6668e471d3525b593b2bcd7a38a722cbf379027b) (k 8 17 0xf72d43486c645cc54978a7c793a46e4202a37ae4792a4f620696c849d15cd43d92d5cd9435e66a2a5e112ac8425cb4ca91fc2058a3f821699527b9692da0903284a4b2e718aad659999a8f2d9a8a1aecc338c5db4c71902379ee32514b51fc10cce1b4d0ef5d903a588fcd545555568d86195f351bc61a95598685da969d95f352670d2de71d36321a662a32911b46b9fe5a234a3a3e1192a942728e4794eb4a40d1f9096f4ce9b3532e3caaa6f3dce4628bb30ce38c85368b23186391bca525763698c3778a5d3c8da973b9a8819bc54a328110338e9e52d4d4de77353dc941a6929da3e578590a46926ab92a64a2768fa4b451769dce45d9a74b13b338c84e92abb1762f9868b27e422bc9130cb94962a24b4d0548d24b6b172149522bc4d94e46934a11ccd457a066f119495866ba04f635))))) (k 6 10 0x26c4db8cd72bc48a8e9c93951e9e6b86b99b3551d4f3abec96942285354e52d66a7657bdc7d8e52ecd792c0c2a535486c6436770f))))
(br 82
(br 91
(br 160 (k 7 14 0xd720c54aecb334ce30d634d494b51f908a94a97f0727635cbb4e5790951f908e39789c9c414cd33491a89668811214b67238a24a94abed271067293939490aee762ee5a4e4b61064597654bed5ef717e669ef09) (br 154 (k 5 8 0x274c5564549723de32929b14961a494b0a4a5124b712048b651c68d8d350ce37d8af7ba1f2f) (br 172 (k 7 15 0x4250d39486a43791349c89a84e34c521a7da1e4352d8388795d7dcc54555519a183ecf72fce398d7599614e5345099cd9472a1e2ba969a290bece343d09435379c8f73ed0fa18e520cd783d4cb1aae1955729df6998bb152fb3dda63edc72f) (br 178 (k 8 16 0x38cfb21246cba42496eb9577112d9c90a928f720e77c250f292b4a125cc349cc6525b8868a32f71c6bf1713cb37723dd39425194352510a254cd3de729294742451f671823cee50d34854948a810b998a5aa4a323dccd9c884a32f752cbfb092d4e519b8a4a495022141dd72394f254e84464f25097254dc484a5a8ca4a81978844a90a669ee3dd692a43cc243c92b0d29b19495023dc4091292b37721130d4e519496e28d0d3b4a9acc8f25ca8a9c89c92b317d9392a65a8c8a79af194960e25e5fcc519879692e5494655d515611a63965f4d495671a6f725492b361a2469da37071568dbbd0f38e1269) (k 7 13 0x4d2848b094611766ba1e891ca9d16671b1441e425f99a2bdefa10ee42a5a50a04494cd484f7b798ac69213de6617f49466b6719a441d339081ca3279124c518489668852bdee11250aec6720cd7394d22428ccec6ba1484a4349285028d13355d7654d437d9a63edc72f)))))
(br 131
(br 66
(k 6 12 0x524bf55ccd5651b171bc972a48d32a56dac8892e559b2cb430cd340d7e97d04395a646a87390e52048b6995246d4177c24554e553686469525552d5168277c8453da725)
(br 71
(k 5 11 0x31c22cb5618d72118f2f09b628fb4cc9b1031b22d86559195ab3495186bf)
(br 46 (k 7 15 0x28e99c845098acd26681adf2f0d6928ef50d19979496692b650c7a42896a599464b92a6e20ea62ce4a91a7195247218a90b0dad597724bc9f28cd443521bc8792e4ea6297963d634e6cb592aa928a95e51943509232b298a69a683a98a392e4a91466a18a3ac8509466b271) (br 41 (k 7 13 0x13311cd30ae618d33ee5e791451fe5e6b15b47e9ea29ae206b23ed1b3c9231a6c335cd622c9f2113e55902458d33fb3454a72564cd9088a951393965e66a9a4bd5953632a091f1f54335e6a212998f32f254cd86a4a2bc8da4ca12b6a3a670316350d7655a6669c7e4271) (br 36 (k 7 13 0xbb08927e5e6b1064484faed1b27935564d735c8427d8622576419e427d4e27c8144b343091262a54419415948d9cb3526b25426061ac224d620ab321334639e48ca555e2b3394854143455cd5258f9095085d98e8d96ca92853671) (br 31 (k 8 13 0xc3505654d469c6466a83090b9a096f51e6ab28d3968d3848b2aecd330e3339068ab339358c54b4f26692b9d13558c5dd64f22ed2f35919a587da73599088334d2b611766191942696286bb34d2b40cfb978fb1f662d6d8d4e53351e425959b4d1194d6424ecd73599b25232aa834495b2c66721e4953361a929474cc81908c0942aba3f2129b0d466b20bb26ce38c944b92a413519d0b725c8e48ca1b592066a4d434e062a55e8fc850d4268271) (br 26 (k 7 13 0xd32325c8d254c84488c2409526b18669906791221e542cd21aa4a3254a5426e97d66424867210234d36325661a9288129a40ab31912b0d496ca28e8fa1b390a5654946198e57c64b92a66a495792a4b94268271) (br 21 (k 7 13 0x549126b09f29c8310a96791230eb5b28b474ce9b212b284b1abcacacd25496acaa0a6a5363233555316137511997949909634a8951dd9b390d79093b35cd651d6566c9430d0935d265053528f5960d7956c84d955e126bb52c4ab1caf46e762f29c935a3a6721159358c36bc6462c260671) (br 16 (k 7 16 0x465855b555434315a73921286a3365243952329092d5b672336cb710f2a49618c97254cd435a424ad0435979275653c8792a52a66e743c8d254a3284dd4848a1123673c935425199787517c8b51d33908a166d34908d666c9426f5990834e1b599c8acd14cd4e61229a75186329288125eaca9b1943525b28bc9525cc852517f09a0847e73210a5256a4b92a4b2c666a71) (k 8 15 0x8cd2c84a6a8ccbc5243a2f91650a8e35e67210698ca12cd21209f8c9ae962db414d54d908c31ccd36689f23489464694a9976cd354665f391766396a2246128481564a9359672b3393c9194359a4ae743be5a9a92f8c91951e422dea4c85651a7092cab7987199cdd44669656d331a64f979494e64234cab1a52b61069a290227c8d30d2f2066a272692069a35d47ac854d055915e348fb3bd5c99a821d66a66c0c34a843ed33ac89cc0d8350d339ac7e421596998b3925e40ab23ec64aca724e6334d17f41849394cc9990479254cd869c465cef4653590877a6b3b30d45484d6465390e3656691b34d7f25))))))))))
(br 141 (k 8 15 0x349729ccc466c949799a4abeca3a722ad2f489caf70e57b92a4e59b0d1de71c24468daa249799a7ba758d349495a57910fa4ad27be350240c3599afb25e66c3509a09694e486b0c7da1a66d0452e9b09d0892becbc972f743d09ca90f4e4e542466c347bc96fa13659bdd0f40d09b88bf335253ecf743d394b46b90f979ee66c345fa5e77a9709b2a1443509314d2425024ed034c50d42547a093140d0f4e49c9f687c94a089e2e99b0dd090924c84a172a4950f4250dbe898c0d393ed0f1ee3c92a66c3486c26ca276a92e66a71) (k 7 18 0x1526968486d95712d2292b49ee9c9a5b9b28a940b425a443e5e5f9ef65be90335d0d43ee3430aaa730335c90bed0da1d04156bf3352181a1a7b8f751e83271f67bbbc2832116566d412d95b35ad6a5956bf11234a32cd818a2a4e20d39395562d94f50ef650e76a5c0e5e17e66c0c9b2ad2f6b92f22c97255de3bc34936779aecd12e66cbc957d8a091a4fc0c9b09f81accfb0b9335397dcbd337ba128f))))
(br 154
(br 64 (k 7 15 0x66987033dc61becd718a17e5ab351254a3325127928ba19a4a93b49dee97d2521248c54548f2c92730ccd3c89db489b49cd7548a9164e31b15953d212424698a4e9e4bf618bb30d6f17e4ac0ca6ccd1b6b8b5524274b3591e59b0707b3ca3224ca147dae11ab49128ca6c739da4e1654111a891e59ab7) (br 91 (k 8 18 0x172418e6a1f5cbb34ce3112ab24e526624c4cd2e471dac1510ae234ce3accbc466626692f5c8e31a6211727bac8cdb8d9449d13410aa2a68a98a4e3992f6b889668cd5c8d121e7da0e86a7365134869ee9d1c6c517315ac82acec7315239d14b9564d72ca3cb346b99b2fb8895434f7336828d055976699c67b17237a4621c48e31c72fac8b91bd231a2388925ca7359b28208bf6d155454c5271ccd7112cd19ab921a9c93a2e62a62d651a2d172a283dd1a5ce245cd967698a4e4bd212fdae11aa69e4469c541669142bccd3c9a2628d14a8cd4496a35c44b34a934466ae51a511125a92a56450cc4cd2e6ca2e4d73343ecb338f1297b145c9ae6698a6577e268c37115e399ae66972b8d946289b59152628c2389363cc551a5d) (br 131 (br 46 (k 6 9 0x2bc2fd72d705cc869e5fb0c4896acd0b5668b55f92b3b0b9488f26898a2e479165424ad644aa4233559346ca0921ca8495344c228463ae479628793162a8d) (br 40 (k 5 10 0x38ab2af35c52d593c8d35fae49caea38b345799a5c839388b94984d9e4d71ad21254cd3d91e8d) (br 34 (k 5 11 0x1c4931bc668e42e459184891e48f62a2b715049d93b61871669496ba8275) (k 8 15 0xb935c419ca6b895484ce284b93889c549726f0bb3964286aca5844923c718ad6490a4a19ab92244d9e45323d8ab28a91662b7117261a9e6b8d64ad043c97e53537273212fc9ca3c715c8b9124712555e23321206bf2545c943596b8a68929c8b25c90d38d659a1410a9ec7114d5c91238b343d9e46ba569e334669e4950f647afc56d3396a1a8ad643da6e56e9a298cd254ce92dc676750421c5ae30c9f9d879344579c6b253e822e4a918a4914c9313a8698a8ad645794e4d853498844a8d741468c729ca90d64aa4d410d64a99a1519aa78af2fca70bf5c99a151726ba4eb22e4af30cd71094fa09d4f62d1721348f19a95936729e58a3376a3083b93ecd1ca794e86b1e62a1391248f1c4bf61d649097eb90b91c6b2cd0b91c59a3c97f3b172388b91c59a2bccd3cd3cea39)))) (br 141 (k 8 17 0x93ce5315a43d8f7172499ecea1e45fae4a910e24243034550d5c8d75b527449534121a8a85fb0ccd112d73adc4549121122252789054ea21ab90ea89344a9a08b492961535255c8b23c85c89244a2b8919a98d052fa4849b48cd9c94338d473ed0f18af71727bc3515468e430ccd87976729ae16a8aa424369a92ae449172249e48919b393a91433512495729c8b0a4a9c9267b46944929c62c698adb5b595477da2a1af2f3361a30caf2ce1e7b99c62572435659c939448b9226822d4cd21e86ae45919a93ce4ea4e4792e4a2549c419a891e481ae45c9c7121eccd49d312d29cddc87a06c31c8952d4a235ccd1033da2ab29873bb88c50b998a1b6545486a428adc51a5d) (k 6 12 0x19a90871a3e4ec845c912b29c68fafceb031435bd33172a299b1f38e072f4544e4d766859586c1a86bb0ea9740ce347e5efb013ab2b347d4c64abb314b32a51af7)))))
(br 172 (k 7 11 0x2a4c51866ba130721a83d0c7ba06719f6424a2adb211ac9528a4e94990a72516324e61b4d83a34274d12a4cdba9794ccd338dcaa28fb4ccb338d8a2c6bb4ccd338e5e49ccd20f09212750e33ee5e4e5097ba424a99a68a3682b7) (br 160 (br 58 (k 6 11 0xb75c922629a2f72368190361a9e93c846898a274d15bcbc951496a6129ca42cd12a49512524b22d45ba0e7ba761281) (br 52 (k 8 18 0x18b252077524a49599b2d0c4a8d42756521ac548e934d12a5a9244a94c4a8855a59a671c4436932f19a62a3c3edaeb712124abf4e92a6898b0716e47921434e28924248515435aea28f74bcfb35e6293922a9112488b74bcf74e99b090b923dee90903668f724a72b3521256364846692a8f9c8f71ac95344a92e45d9cacd35d091ee6bc356e19a4aa3d1b176699c67d9a2b7978a28d72109e408d72f2560e8d) (k 8 14 0x12b1b19a851ee668c333509212449c6363349547a4c908a7a4e57bdd0d92d1c23d39455097b8b9225394259a9092b23152688d691b1ea38de30d4f1ae424ac1c4a9214e4e535d49125314259a12ad75487199c8335d722e5a2b71652dc951359a5a90719a93adc24b5d1213a5b92a62d24b223697bdc8f3ec42975484bf47a0e9b2065bc9c7d8bf4c6062fe1ad7548919a671adcd09125aa964bd4b4e8b566c6c4555216ebf4ec1e1281))) (k 8 21 0x20f1946cb4a332503cade1e2c97281887a4f492dd792248f4c56929307292b4c0e4a9c83aaca32d24c490331848a2c1d0943cb78cb342b6aba87314ee369c8bb5b85dadc98a7f1b29f397d88f4e547818a4ce54383a672119a4c5450b94d92e4e93e2e4915592757d25214357916679242a942a32334d1314ab2a4b947a121cb31486722728ccc54f514d10ea87906b949c164b998a728cb35092bd6ef71524ce0e2a636194a929d1e14e8f11e270d1838c58d8bb2e4c5478e484a8b7113383a3655ca7479a6fa4cc4c525b7881a3dee99df78a1ca42acaa1274c50c58d98e8391ea711e42aa502714adebd574cc49a671b276a7a62b9a8641becd338d6f2f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x80001004000080000000000000000000000, 0x104121d651b480410000000000000000000000) :=
(br 154
(br 123 (k 8 16 0xcaafe5949d7d8bb27d0f46d245257b46d43349f769286919761e6367da4c5dc649909d314d14695713d15408c14c87dda47926539cd88d3ed491436bd1534da539266ca27481234f638cfb4fcec48e62929f6629a653c4fa729ba4a7696c9c31cbb34c7968499316624e5434bc91cc63e46531a7a5a93834a3eac925b4a73650f2b491254a7c92a624e91ab2892125348d1b89ec8fa7ca79a668a36724c84e9a51f54e6e76a524a98a3224a8c9a6921a7895949f176559f669c95319d89daecab2ccfb8f97156463ce5494665acd1ca2249b27ca7a34b3a3f232957656434459509124a97662a0c106891e58a4e95266a343d9525d83fa24c52ed06a52649c9ca5dc8c937d8aacc43d91b3b49e36af) (br 135 (k 7 17 0x3ac66becbf0a7a4f25a4b02b0a629c95750d2f2fcc78c853d9a90a96eb50d1b31cfba39392e519c1b149ca32276c352cfb3ae8ebb061877d9526eb48d8a48d76639af6f056449224b93a9024cbed232cc5d96691bbe86242a5b0d3b2fd23ab9d697c545145f99a97b5e1a2c25fcecb38c98f33) (br 125 (k 8 19 0x145262a2d2498a42a2da46b9a2a917f5a54558ecb5914946d764f82cd64b92ab392065a4ed2752d2f9294525e66a8b49052d865a86d6452ae6b60d23cd64b94e4aca074224252ae448d6396a1b5924b39cb896d259948452ae4a1aaf594e706c52644b69eaf81e44d529a25c95262cb531ac8d32ab272631b3ae5e0c52765aeb2c73b49d2a31461a4e989d65c9d45ca364231d1b4b4934ef2e2b293cbc75c8495adb8c8d8eb25aa54c52a25abb0a725d86a196649b159a27c5dbbd5fa5d1c35cc75493a2b269664a95085097512389215c84ad24584d224da53112a24d64b93a87793f892b2714094b5643cb949f4cc54336ae31d5e2632338d762625ed9b4f12d66a625ce2c13aa51d6429babd3b69857c85595ad314ecb925a9091acd496c71f) (k 8 20 0x1ae9ca8f1b2769991b25f336baec455aeb3115315668fafc5d94529b3b999335652f2fdaec312f99a3ed331c35d8a9c8bb53cd729cb3a38a3a72b5a9b4b0bb51eae9cb3666255578abac08f3ba3ebb23f3951d0e176aaa36aca72eb49ca54a8adab29cc9d31978a527d31132c35fb8c1373b266cd095335214be6656d1f4ce46d70cd99bbd7627609d5fa2c8f4bcc16b99b48d77335bc9dcfc972bc5da2ac76194b0a1304a96b97261c54456f6c9c7c62d15a299a275412352f6b8bb61ccc4ce3f2369896b5cef24c779873b8d8c512fada4656666c346c4d9568dae463a662952a43cedc64ccc529262d1d1513b71a673913a71a2a9f0accce5a27e761832d1dd3b618b52052630d3b52871a2b3b4695ebb12d5253b998b7a7f331cee669b5dd707))))
(br 82
(br 160
(br 123 (k 8 20 0x1394cce52ec5da8e72a722d262a734d58c9d0d192c867655525d59394950d2732dce8e5272729773bc782e64ac9ced7546d43c09094952128e72cb6e64353949492a732db29474e55f1de62af69ca873bab9a490a1a96a7251ce54c871265438496c3a8d32ac8b2ce720ab5faa49722c6895245b4d0634c4dbecb34f9393ed2372a142be92bec496e74b9c8d3314b5418e33ed394bd3b4f94349444ce57638c8322cbb72c7c89844a72d1419563ec832a576af) (br 132 (k 6 11 0xa4a5b335d97e62a3eef1379ca5eab966838569071f51d075d94ed3062aecc718a972a52a25549ac93b15b1b2ad7e27c832ed3927226cb47747e26e325eeb) (k 8 15 0x525595dd6d470954be9eadb8c57972aca5e53eaf1f0c547e962ea5e4e49947d9b2523e4bdc73130aa7a9a5693915569cbd258f98b2125e758ef1d7335383b95ea3a25591ae69aa499ce5761496b98e778d775a25591f7392e58a266a1a46bb2ccbf27292b4cc78f850e76a792d3bcfba2a632f1318d956bf255c70d25a1655655d96aaf394c496cbc6998f258f8b94858a47cc5a3835c9f0fe75275a6639df1f0ab8fa5a3bb8c2bd1f4b6f2ccad2ac92d2be72bb2b25cb161b1311f266f2cca9297ab247d0e4a97e18663b8c54aec12ad33ece3a2a9e6bc7cc59691f1c68998e75cb67247ce3102c528a5a98f5f3be4a29296aec3ae9aae95a5e65b3327240ab25cb14515a699c7e4307)))
(br 172
(br 98 (k 7 12 0x11f12a90879408929c9732d1766b93e40c64508bb35d47388759ae79286c25169a31ce34bd1f9cc344e53e38cb3a992d4657558539b2a5ef70e2b0a9a52471534116e2a4d84b9968b6d75712e50d9c8979ee8f9e5392e642fb05d93f2d556c2466ea2cb6110d719eea19c83ac8b5d0eb9cc355513986939aed14e309) (br 78 (k 6 10 0x5ccb45d95e8fc853904fafcc3719763be3f0d0c371a3e5d99a75c244e50999c3c6988cb950f1a69f5f95ef7) (br 58 (k 8 15 0x1770d425190f74ccbb21ae398aaa84a33430e52065a4b61a8cc1c988e596ce490a9298a3286871ade7bce65a43509554b0acf2d52498a1e84ce48cc1ecabcd4c8f9ee87a1a3dc8fc243ed2ab89ee72cb5214367218ee383834d199695ef71ee5fb8e9a9f10d465335d869a770735cef3ee3e2868cb4d337b89ca32d32628cb44bf71cbc25c8ca1b5b5d8bb35c7f4c51343e660ff1327272a32989f6792fdc6c3) (br 178 (k 8 17 0x21ecd2d48b34ceb020da7073f8a5aae7f7dc7c53a7284a6289a1f331612a65aa2a922c2348e30744e32674a3d861a47e1242672bb1475747db94bb5d56198a12aa8af8c8e52334796853b4c96bed339791f1ca68cc5099cbdca183c90e4ac1ccb9de93cbe5a4dd1f44cf72aa93a868fc2672a489f20e7bb95472c2bb8c8439a33950d2f15dabac2a1863b94d19cbdd1398842932e551c59a7c508ca4094738aee1ae31f621a729373142457c652d1f64dcbdee58d5527c7f09b42942e52b5c610a35cd250b4c34b348b5384420486a84a95d8b547cbb5388ca7297b1c4347b7d96653b44bf7b884a8a96b9472ce4bb2b5c64d) (k 7 13 0x525454e497c3509262869a4409727b0d198a345db0c90919435096193ea9a5e35cef262fb8f8d7212a9aee6625b471de6bc7c41d57759af33539194842eeae9f23286a635312d4eca169a672f7b9455554d1863ee5f2d1cb0d17672c6486a9a97cc5c779)))))
(br 184
(br 178 (k 8 22 0x4cc4cc7c4bd3338cef4dd5aa6945b085fc1d2f8f94d586261f6a747d32315725485c9331347dee38d2f2ec5dc1cc547e132d43c4cdde97a3f492c69dac238d6189a3e2af137b8c52f6b0c4d8550c699c67bb6ac2c7d4984a1f391ee2ece3314f7a68af4cd1fae9073bc4abacd726662c4c89a66c0adaf796a9319132aba86b4862ae49ba36516664cf3379267095a69a18b99a47095e491d16c22d2849724cd36ba4cd2f4ec99a6e97de4395a599c26aa23ea39c6852dea29436125ec8acf4da494d8c8a3a8b5718634a64d2a32cca124ccbd1b226b69091a4d1284999da8b6196c343dca7b1581669ae18e5abdd074367617ba398acd4bce37589c8bb1d49f63bdd0d0d363c1c4e60e86bae2725) (k 7 13 0x1211f72d25aa713b2fd2f1af1386a8a4dd499c8ef34c5398b0796a4333145869f64e509465251430d56e264bd134390956d7ee31c6699f63ecbb38cc523290a3484ada8983c628cd4851a4514e5d9c6629a466aea90a267197e7bd6886a261f68966a42bb23286a4296942a72929ca5a90a32c538d874727e99a5e1728dc35694e4b4973250b69c98b219d856ea71325f252271996855906fb2ed5ef7))
(br 190
(k 8 18 0x1495e51913e44c9f5d8a7112bc93b9b46834e76c0a92abaed87472622974786b142ecc586a8a526729894990ccca989d9caa7c35313ee5e425074ee2613f095fb8c8ca4a908d355c84a72bc89a2d9ec34a345a52534ab62da7c84cbe762ed5ef70ad2edee1439fa668dbde6287ac272aaa8383ad2f62a8f253ed07a48b4972f7a282b4e32fd1f2bdee87d7555345491ee105751e50f3dcbf2d431aea9268c94e59c88997f45494a2a9e42a4a57bdc7bc3e3234499204a913161519526735d293550e39caaae5848bb5854750d49464e55755516947d0a1eea964479aec961b65)
(br 202
(br 178 (k 8 17 0x1255150d4b569465092a41a30998aaa96a4ae4b32b485ab450d8c8c52628cc4d0f1de86a0e87afc68b32b495284a32f705d98a30a3e68d264a84a5acddc8e45e612d4a4acc925436922934d49632c091958453612689728ccc443d7e46d314ad27724b531494b929a92c67425110f5a4a992a8a1f7495a4a998a5a25498b3aa4dd6124ed253dd2d1ee999c68547e328111f49e92186639c669c241d420a75475ace242aea3de37691b97bae549988a4d342a68accd861a21a87da42ed53610bb3be1f4992854a37315d5256a59996896cbd611ee7198b4d4963269) (k 8 14 0x2f24e98a57d240e475bc93b2d1525797230c8d2bd123088d226bb2433338c9695ef714e5d8b94eb6a2ef1a434fb44a7c7b9c7531c98d4658bb91099695e50896a76f725a50ccea6214af25bd1284f63dc8cb8d333165e2e587a126284a3214f472433338e923ecf7968a99dc629ef3b0c556ce33de768d1f8849f6e3232f742889267091e4c550a046847da1a890bf53a768e17e97a27094853143c4ec3666434fb21b130eabf718b942484a1b69465ee4658a69))
(br 208
(br 178 (k 8 16 0x879a3690e5265ee898f75c952e48a9d4a1f312ba689ca34572e4b5254a1f452269da4e0af2852a22bdce335d0f0bf7bb966339092932f744d612a489bc8f7cc8f7226939ef85071694c57da54e59c889a7672ce5916060f2d30a729a238ceb4a97e25a8fb4c93a8a8fb8cbb2bdee133c2cb41d254af344f7898f787c644ea5a266f24b545549431c67bd3525b48b99892f4c5436754d8cc343a9ca344719a70d0bf71b9662536328faba1ca87cbc71a873123e53cce8a0c547efed58ee93a7ca6aec83a9b47968e341d1f50ca1a3f5d08a30889349424ca5471b967309) (k 7 11 0xa94851925e899219d90996aaf3310f44c50b0c96aae509a496aae9f5d88ccb4a153d1c8ca72c51f62f22ec250d899131ed474384fc252d5fb8c2ee5a2132d978854f840a15813d89f0e34fa147e4e5194249ccb4d227cb4931849a49c96b532f242cbe76106fb2ed5ef7))
(br 214
(br 76 (k 6 14 0x3dce31a634d4e13ab325a92bed1b15ad37b883b4cb33ee3e1523ba724a97268a0cad395c63950d4b5251d4a7274e310d9434dee8f9d62b4e571cbc599ca395571f6772854e2fdc6c3) (br 52 (k 8 17 0x1855d525176998bf719ee30ed48390943d6f5d8b9ad9097193950d257be34b4a3210da4ccd69424e33dd0a51d333de729d23286b142e4fb388b4b94a9429095769221e84a9331baac22bab0c24d1176a95269a5555d394b09c7319c9496747bd34839ee87b963211946d3998bdceb35cef47c84b525ca329cc4d372ba8c8ee6897272c1cccac254bee5a28e96c25b96a519524276c2c25495a6aa72d34cce761a38d1f2ecb92242d5f6868c52ee1f494647b9c6a4ce64b65) (k 8 18 0x274c509f30ef24e98b2d18a7babcbc947308bb448bb4e8cd44d2199850a1b132fdc61124f8f6851ca4fcb468abdee62ee47b8a1a3f3984a4a8695d3950d345c16a4879de309a2d4c24a92e6622672d47e32c09073ed0da4889273092a4b90b71916a5f92b491525c9124e98a9f10a2267256a4a4e489274c54fd4c5e4b934662a48b992a1a44e328d10d346263c99ac318a4952d66431344a9436263ca1e21a96a72849e451212b4984893459a1197293e8695ae33bcd741d0f5f82fcab72a8e86b1a68cc5095a4ae9cab094268ce5197b8e772345792e52d435252a51921b496045090f5a44904d729570928463ae4d12566207271124b98c952a48b9525614661a4e4a13450d17e50d24b9464a9928b92a5194248c9a33996ee44365)))
(br 220 (br 178 (br 123 (k 8 15 0x4c52546430c2422b32849e496ae4a91319caf25ca1aa107998ad2849528c868cc5199c9092a65b530d141a7218f2d47ca12bd5a879ca9915a419767284d2151f8cb52cc952b490f84a0492972b495247e32848d1396722e5692a50946484a32b5aeb454e51a4c5094652d4e6a6212ae9290a263394956942519344b6578b950919494c540a7c4c50d494729a3391cb322723924ad24c5754b54d4e61228a9cc7c40a14af8c9527b1258c872ae4996a66228f315d54d17687c96d207ab4a1b4d8488cd759917e66b967269) (k 7 16 0xd3274d72ec86902c547c1a675ce48126612424fb969612661a98a5424f492664aa293b49d0f34672969495a53923e99988ef34e12cd1338ca729294566543535694c4699d7398492d315f618a216a58d20ca6aecd786c4c2328fa8a96b9469d1c4c5cb3944c849a69f7195a2669d47dae25d47315de838b351e1ebf)) (k 8 15 0x13324abaa7272a75b5176719ef8d1c67bde49cb142bd3a2bca1448a162889aec89b153338cf7468a1224c52923b9428d4089d17e89314669136294e999c67ba344694281229321ef8d38ce513a4e76a728d72271a9f272c5349212fca738c9d8b657bdc28672c51ee908f7c68892747a729a4f79b0c544cbf719095a5212744ee72c55e5ee3dd2199d4c1a576899479097e44d21998b91a5194e58a4355b44dc6c3)) (br 226 (k 8 14 0xe331448581c698b2d1eeaf113286f22630921297d25694866631471a267d8c5434fb44cf6465694248b9b08528549cda348ca92c3a388ca152d7ba0484972d4a92ccb0247c5ccc672214af28b1f8c8aaa62a4a151f86a4a4955d464a9605319688797e83d24a4ad254cc48f9c689885495ef191676448549545a48a2a15495754d8cc340ea30cc51b4bd27ba92a66c2421cbf664939c699bdd134363284cb503651c61a6a720e7dc7c29d06346724b51956a1e72bdc5496a7295ae3b28968f25f942a738d8699) (br 76 (k 7 17 0x34e7657bdc3b942e30d35383fb1c4db44bf1063a95ad31666983c459663eda7537b82fcd19c985569caf7434ef35c4e52569c1c92bee3e12e2a4816997268a0ce52b5c61a6308ea4ebdc9c95a7293b1f1a64e99aa71a63a95a72b8c43651ee43469ceca1718d344cfb26ceb23272a1ae3b2cbc72a1a0f29797f651f7571f6772854e2fdc6c3) (br 64 (k 8 16 0x20e86d25794649691398a43330a1106509a450a349f5d8bf53d1c3ed33436928cb147d8bcb63095a519106264257e43b8c8c9214665a3030948484da676f711f2264a6c54d1de46df614ec52ee1e83c9692a2856a9a42bdd1310b0d21e7dd2416c77284495d4f3a91a42fc854947bdd49534da45d93aa99893318aa3a670f44c21f4d4954542bdd0d8c83ecf379266308ee72933495ee89a1b19968c093a7bd3438d0f5fa9643a5e38cef8f94d4b5457bdd44b5eecd0e2cea561365) (br 178 (k 8 21 0xb9262aeaaa968a7a6b53090ad256f292c643ee3e968fb38da21ee999c6d1d88af344612252a425cb3925a92952868eb4cd0f8ce6496a338107997a965f925ba92b490f743ed25c826966f743c9d12a899575fd4351d7546d257b93387da47924ab99892752d31262a3a670f5169283875d7487d24ae9caa4cc6723452f2c2952fc9ca9e4295ef710a3ba77131d67bc3e3212a615615d5a57d88fa5762cc9eeae8f772ce59160439673312a47b9394a9a2549cb19969316a59921e24abb490e33ded298a934d0c538d1fa4b02b4c942969d516928cd861a47c41d7653b4caaa8e3a97683a725ac5acb55a6628cb22e527d7e25ca94ab8d0f21aaeaaa968d16050d57486e65195a69a9795d9cbdc98a32a4a5a4b52fb08bb3369aef12a2ec9d3162697bae1269) (k 7 14 0x1332ece3314274c54f8e3315864e5491ee62ece5f2d28e7babc43d31a4a3252569515392db214c45253b0d43e6634c41d0f3ed1241942bb119424d166a425fa9e8e2b6fb1a254ab686c4c86ab6bf7192f54d8d2728ccb499a8a5a61243672a9cecaf7b9314950d605614647d97e71a6686d258a69)))))))))))))
(br 160
(br 76
(k 8 16 0x24a4aa62fb1d70d1d70709389966296558eb134eda6639de21292b4e0e19a8995e4ee4ad319ac725f317dc7c3bd86558955998e69866c352f7587f1ae66a4eeb344bf30cc710949bbcd389872aca934ec72cb4a71264ea77391d70d1a686c7e0f331de2bcc346da62aa69cbc87435d62b2b3a1c957dc543b89dc252541e269792a5f8872fc9a43509254bf2d886cbc84c4c952fd262e4873ee3ee30d32ce5a3ed0a8f95e17283455091f6a1a2a4c6133b226932bec64954346c495314557266a135723684cb4afa39655d41fc9dac6a7b1d72a28d127d9b250cd9292a334afa2c34a1a1abaa8b099c90d18e6691568bec63aac93b8dcaf7)
(br 58
(k 8 13 0x172f73954d0b97b85cbde2725063bdcc53ad73390f7929caaec84609ef150b98aa9a9c8629a26924289ae64b071c6ba95a13a62aeac12b692b089d335ca173496a4a4aaf618a9613969b0910942832ae9121d683b1cd35c92a44c873dd3a68c345688695455e1a96d647dcc4f72c90d4852d668d331cb51a6853dc569eecd11347dae719ee66a745250e899ee2e99ac119a4d93e95848fb334304b52a99a254b50daad84a4c4d1dd1281)
(br 52
(br 70 (k 8 16 0x54c944d95e38d3eb885ca8a6695f25a3925515592bccd5d8a9335caf70e57bce47bc845cab29092a13a9b2bcb97bc540d1b4c94a913ea3ae5eeac9ae5c5859ca4313172a4ac21d6a29734b0fe75a8b2f44e4a5151f9c8d190c1c224c11833152561628aa2c298b14550e2952a68a2924a9538d6d4c6d843de92dadc62a139b2a169a274a9335cb0925e316265fdee4a8c331c54a0c59a3899d2d594bd13255ae565ca1ee8fb149506d62ae47b9a672a4a9d9c9a30d) (k 8 18 0x174bb27c8311486a437d534d71ae699c67589d344c133495485f609f53d276092a4e9769b335ee2c6d726d3b3ad6d83d242e982594b2bec27d3666bdcb2c1e93a925a30466bdcb51d707a4e641765596672b35ee7d8b58692a276623956d57495336422d498a762b691f6969153460e9098986d6428ad0954ba2256a1850a7292a082c4a9ad738cf7305591ee954e899a3ed730cc73bcf766c2426826954853953a1ee97c25273ac7bcc62aa9))
(br 46 (k 8 17 0x1aea91824296a568d73ad53151ca66982428bf5654b21b2f3dc85254a4a6238ad45d89a498522ece338b062b0916422a96b0445494d12b4cd1949549843aa4cd3b8653349a8905d9af096095a304cd4496a6107da4c7744b1425f1f38d073de8a728a92e45cc7ce3057b35122c8af5c952f728a5cc1e4a172a2bdc61316626356518226f61b8a62c50cd206ca54b94989c67b90a72d361213347dae59aa4d12547bae42edae609a25c934304e5388b2214191b57240b143b95e249522e50912806571605b56758254d1539254aa89869491ee2ab02a2a246b8554251259aa438e124483f92659b5d52950aa849f6ad0c2584e24244144b162a8d) (br 40 (k 8 15 0xaa436da668931dc4d2089d2d4ad33732a4a2415b31a49644b46896b0d2cd648990d3edae435d6a90854e8c24489516a54a142a51f42e745a92a35125750e2a48c293b06ca274c13348a224cd10a9d19ac1be8126d74e904cd3dcbb38e9b0917217272bdccd928578af135725dbdc89566262e67238ca4b143155e66c7c54bde4212a90aa471224b9172f78a83ad5244973154e44555ea4a3f21838b912f54972aca3e6b23e872ca9298a42a73131365cbdc6b9369586885454c7224429ca719ee9d25442912c509544ec2cebb212a43a2761d49ee22a62a5692c118a2a8f78aae472b36128d) (br 34 (k 7 15 0x1090e51b612bcab22c90944b1492a74568932158e1166b44c876b86d62ae410aa6b4d0638cfb34d3e48509569ca5d909455256baa4719392154556531426261a6bb35d0e7b8af4a9cac10e584b3498a1a134855c99ad110d082892a6263dcc72ec56b4cc115a958486126292964a921a89059d253a44933499764be3f096b92f44cc525f59485d613b093159a81) (br 28 (k 8 15 0x1263b95a89164569125a982ba99b091d66baa4185154c6125e531548b531512554c54369209a895253192df410575548ada499a4486b9ee6099a54a14b53961292d94212a491298904cd4866620ce57b9092d5c662d3447e8aa499a5ca624c4592a44289ab92bdee47cc5172a397624c4d44bdd5989868b367247ce308162972549a668bdce5909454c559484a3976b89caf78a93b47d855246b1cb214e447d7247e8b2583859525455ae63853b5dcaa9159164e2a491298b14d106e569a2955129ca62c10ee578f7a39136bae61a18266a3e7bd94304da128c14286d13459186ba1646d5c68ac51543be96ac9614365e7bc545490266b96128d) (br 16 (k 7 16 0x2caac9643953a6099a5a83899a9d12575306cb09109aaa4a72875df62ad4915bc835c8236a76ca353091549aa900c4869646d629cb093892a5699a248514c224c2539608869c44d22a26954419ae4e4652153a0c89a2a964495c909484579d7152744ea1220487124958ab5c8aa125cb048ab1d52135a28d) (br 70 (k 8 20 0xb938b14ad18b4d089316aea6d14e50609a2553141b575bc98a68d142ecd38f95e3b93ecd2b51248c57bdd45548411ee619c675a7cad35d732503dc7bb4d1230c7d47a29caa6889304d115e3b93ecd0aa2c98ab992ce447ce315ef754a925c93a3098b310f754982308e2605453dd12484f75cc542a47128a892e62a9c8a92728fd1490a26b992c1c6889d1765164a1a32520ea420b9481165529c828a25609a24eb5a3de2a0a6c14a9546292a54905122a5652548139459145128824a8b2894e49235d654949d11f1c64ab2a246b4190ee6d2c912c524b155cc3423e896080e984448955a54838b061a1d75d334254349d1b44d10d3893a369641b4e2610b2b90e2350d7334e21a89a134c2c162a9a07bc34e2608c2c529acaa750a5149d2a8ad52d592c286cbc57a5497bde2a3149d1a6cd2a5cb09) (k 7 14 0x226a90bb5696a6091b38ceb3dd3b091642ece5336122c9844f9ae19a6b95465254b52b526274952b5253ba2449512c5125434b28a8cd27cd724a56a4c869dc4d4484fb5cf721aeb5489d28a8923e98c56137d0b20c586b356d45545449135d4f754842a748913a952a44296acd125750955d4cd38b061365072a74cd2b4b5848921556d4c5093dc7b935522752d134654498b4d))))))))))
(br 166 (br 70 (br 123 (k 8 20 0x24e609a29b18ab9335091391e4994d890a4b575b4d3348559f66996d39668699a4cd1f82646932aae928f69b44cb92694584cec1f663966796293a609a24ca32939a60592a662391a4995c559515391a70d485195c854cc49fa4f194952124a90cee2643ce51a3394659a13e9ca1f6513e56a1f7927595516128515a304d322cc75c82050a2a9314953972b04ad275364c45cce45da86a4c659a26687a14451542ad1612930ad48d764849f18a8b13655b1ca989863a8a7295b314941e58b217da36af) (k 8 15 0x1a269d2cc0a93591f683a128cb352129298a1a9093b486b66053192b0a11234c9b3b55d8156c579849db3a92b02abe368a3ed8d425077288ca4a98d1c84a4b13262b4a7284b352fb2aec75a5e3bd5b4852f87848d1b3cd2c874bc9799b0f6b98e3acd7899194fd1b28ea2a7666a1b3949521838a5dc54956539173217db144ed37a2a9214384ad3652137355d3b1ca4498a5d21293a8b2f16542a8a62c4e1a43d9144d59988e590ccc42662a1a8a50e469ba4e8ca0e7d945465374c6b251cbb5c4b28aa5968b0924b07898fb44d0d4665e172fb44e42e3)) (k 8 18 0x1a74b21d7559ccd145604b942696ba9094c59b651d66999a9f2fc41d13969379ca620bf1e53b6d6655729d0731c4e94eeb86861c353117ea2ab253ace1f331123093a3aa1e9c9ca44d0924aa2a629ca12cd18e9d89ab91f68d8e655abc2ba614188499b473aa1e9c9ca69b287d9a655d947d9a73b2bc1e19a85276b8a72879ca6919a4da13571cb2d2bf3620d0f4e4e52629ca1a8ca123965a394ad57d94d31988cb0abaa8a3ace432b0aba8ea5a95ead43ce5a98d32ccaf4f866bed3334e5ef71f6515592e52514727dee86cc45fc243a8c341a5e72e3c84e0498a1373428d33dd5944cbf17f53226c3262aca8b2f4984bc9f7bd5c7bafc5fa5e4f8e47ba37af5b47db4e7643434e26acc2542e3)) (k 8 14 0x750b57b92b3114e4ea3e98d544eb9444dee6b9c613a72bdd1f9cc341c76549884d963e578f75a90f5e52a38d0f3ddcab68e33dceb86c6483aae0b969becef35cbfaaa34df7078f9135546ba8eaa92b07396662736513e754bc91b95ef2d1c6539ee89a1e15272d96129c8719ee9ba3f65868a725ef7968f743c71c348fa667bcb6f3450499c6c72fcc3516ae15a87cc4e52668fd56863ad0f9793b6045c9ca31df72d1725fc7e0f15)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x80001004000000000000000000000000000, 0x104121d651b480490000000000000000000000) :=
(br 76
(br 138 (k 6 10 0x60a36a1d050943c34c8d83a1a41e6b2f1e471a1ebf1f6848d3978ef3ed2f4258224c9d4ec870ea5d1ac99a5a46a6a792fe0f59) (br 113 (k 7 20 0x87a366093a5a95a848a77db3453a1c6b1667908b4ae1e8dafd1324a7da2683e0492941226cfaeab38d64397f4d5661226d1b4ae1e1dd5959c53cbdf75702d60e4e94a6392656a3d4f3bc9f668d6438fb97897464ef8997f3b19a3590789a5e5f84d912cd44c6b1e48da1ebf5290f44d0d51539424a6a4b19b893113b9793b9cc36b28512f3eeca308ea89897cd55929a52d94758694d56612a1) (br 83 (k 8 19 0x10d4d44399a5fd1c41d73a3a079719b4121e81a0e8d903668cd34cd6424f25f9252b4aaa62869319aa82cd2b2792fe8e1277320eaf40f2e7520620f2d1a6af1828da0f032fe8e40f2e9d1394647dcb50d42484a1b4166a5e15e4e97e45394655050e8921aa68ab95e81b3486d2cbfa39391f72d1f731436b38d21a40a6a206435039ab34275679aa1c4659aa59e4bfa3850d9a3c97e752069dace0c262cd40d072628cd357552cbfa390f3ed414c6b286de49290d49492d352324c98a1b5921b3566883cb531495353c9355650e97dbc4350740e5e4c4f243d03668d346d7e2131b23c7d9575920684a1a424ef3ed575550d494d74b01dcc733a1e56c95317d91b8688d83a0684b34bfa3d9492a864247dd64f240d25434eb13383bbc77bed9a3bcd79797f5b) (k 8 15 0x15953481a1e22dae75913779a7650d383a6287a722950f2ce3286de469a0640cd325c8ca5a25898ef34d7e2ccad3c8bf1f4ab2b59a9d10f4250d395264352d4c69a4650dbe869cb519b8869a4ccda090f40e6a611de819a687856a1f0334d7e2073941d2f6b92d4f9ac96aae4d606429193ac459d687bbcd3499d425e56bbcc7499a66b82b5de63a4cd389b025351b968efaba1e49d354652f819fc3bcd3498a55365a9a897cd63289))))
(br 82
(br 98 (k 8 20 0x44a444893645a7e4a9ca670351ce335c97bbc1232548606719df1350c9c99aa39c65fa4297c3c77c244e5212925ca7331819217da1e17e3cb8ceb40e131b13e3ca420f271acb191a4895e43ca26b9a68770ce5f35c334eeaf4342b29e9f95e8b27e72079b2dc5215044fa8e71acb1926aa0a43392e64a212348af194f27722cef2325ca7c0f2771349f8c8d2811a89709999d213352e7735caf22cb0a9a92bbc35aca2799a9f1f97e13646912634343ea7c6b8ce8b14d4b5358c9194352daca049235c9b2fc9724217e8e7743469bbc4b50dac9120ce4f17cbf8ca0481a567da7ce3298b91ae4fc65090f28c9125cc845fc34ba0a69717c1391ca5c895e59a8488a224b9909dd0d35cbf15649bbc2e6425fa7c81388af232449732112e57c4c579de459ae4f9748ca129c93ecd2fd1f07) (br 93 (k 8 23 0x1194e6429799a48513334435438cab284d6c90a5e669374224289a5f4d29b7129b47505124650952490a27470e2408d5951de459037d17359504779163f13e534e8b956484a1a7124297d071a4bd352b6ceac25853a9cd67064e50943549504a4a7335564ba3352f21a586435910dac9757114356e4297d06f218e4f2bc8994eef4bede2b284a72cd24aa38bb134beca34c969e56744d211193b92f4f93734dde714e43b93e242cda6e77779766625e9f3bdc622c7731ca70afb3513484eeef0ee45abcf7071195a539134b9d08a3a3371227b925a9ca33a165c81449095a539c68ef5b4495df47b79092052f52ef22069dc852d2e5494e477c2682424adb6a751194860e7dde6b241ca3bed0fb28c709ba8290a327777c1d0343e66142c729dc6ad) (k 8 21 0x1095052524a4653583823a24512455acd19aa1a3692a0e9a9e441cf359055b4e0e87c84bf1de879d681849bbc97c0d1343d5a25aaeaab5919a5f825cb58c936a19de69cbd132fd27652269097e2fd213354e24f1a4d1de4797e3354e6125e34e4223d9a5f8d326d191174311e38cd526751a6908f28997e1a6cd2fd4e898390f8dccc84a06334bf1ee0e1ad1e21a89bbcd72fd0f40c7793e27d4e40c8b6b8eb3bcd7338cd2fd1e23cf70720e87a131b99a742ac9b3f98e8790f3adf61f68510a2ca9ab3692bca730d27e87afd13928a4a730f1dc84a5ca18869fd0a594e29a8a4a04b387afc7917e87cbe36122391d49d26a8c9227795f48d3725d3ecd09f7594e2d91926c754d54363cbc778b663c4e0e27d070ef969e44fcc4bf272ac9430f44c5f875ac893a0c255ae3)))
(br 154
(br 96 (k 6 13 0x2cb4928466a5f0711966a5f5b2768d9d6839022e8a73ca974720f330bb779ae21d4335e0e2570797a97150e34cd1597915a588966c340a72beb6bb66a9697a6703) (br 131 (br 64 (k 6 13 0x4658a489a26696a490ef4beb6a3a674d19a3cad2a4c942b23cb1542489365a974bf1120aa3caec5da8e9722d42489a21d4c56697e225195aa3c4e99a5fad238eb235c8d4ce3271) (br 52 (k 7 15 0x21c6b1e44493a9ca66cd15b51ce366a5f2513a1ac8433a5e24a4315097a43255d8c27198a8a97466a42710f266866aec932b35b2379713f836293a3154e56ede2b29dd854d4941ed2fc1adf391246394c4ea3c9c9c5c614f9c86a2491e38896cd484bfa38a4d34acce44917e669c46ba763c99e6609dac943a7d845a9262a75) (br 46 (k 6 13 0xbb0ab5c99a2ed425a8bba39d4242b9284cd5da24184491651a235423cab28c96a1d572c50c725d725ab8c6296b15) (br 34 (k 6 12 0xb946456666335c6a3ce45083ab12a15c8d44493356d4712ceb4d0cdada8e71c945a8cd469245092121cbf5c9125308d6287950881cbc2751546c84875c96a67142232cd46ab271) (k 8 16 0x48a566bb14d490649b8d151ae95a724e44d4ad65999c623e2b590552e576628b971a2a2eb5b1c54d1253925a8ccccaab8d15ac9d41c53a449596296a24881a5b215c97f410891e44b23d8a2276a4e4c2b2a2a4e4509729c92ca39c691c949d9aeaca4ceb7104e6427910eb94658ada89d268c5344c24647914249b8d6f2323c8921e4ce38ccc66d1c566b699c8cea242b98a884b298a71a2a315150d749884ea5945cb1435c964ecd7499d4ada8e7194d15b889d345212e4bfa082e58b8913a5c97f41388b4aca325c83a93a6baab212ea3893a92b349fcbcbfad824a4b5b5389099a97d6ede1391c4eacd29e6ba8b212fe8e2ed7151c4ee7e2e5d663a36757192124339124278d63c99c5c8ea719985c9136116a509262a39))))) (k 7 15 0x38cef3ac38cd79885fb8ceb35c8d5a4b986c6c35e36711c6d08e34eb2e38eca3144797253b8d4745636fb17e44a922927db16362c7215268e99c0c81887b8d6f595338dce42729797e66c0cd73bd1e869f62922ece52042e58b2152cbf81a3d0dad8a5e25494e4242a4aea8f52e066bd6d0fb7847bee8e11efb04ed24b547c3dc725)))
(br 160 (br 58 (k 7 13 0x40e4a84a1b1315b314fb929caa68ad8aa072121a8a8569828193c71c4c6b49cbc3062a1a4777183460e8d98256d244e8b962a14af40e8e8733456a068689d344c12b4c52c8b540c66b04ad44889ab48acbd1b226c12449d1c64eb361281) (br 52 (k 6 10 0x2b22ea26c1224cd07b454aa4550a72a7442ad423e92acb1490a2a10afb40e4a9c884b35218d88545492a2a9d2442be5e89b14d1839254e50943533455828d) (k 8 18 0x11333483a135752490a2666abd0300654d27572309a26093e5e4ccc538e264e48920f1340e4266a4c43503a594539515908c538e2666c8c4350983a2a20f154255a60d648a84ec1c8f19ac12b492c0d124850d40c5698262d24b241c4925aad306b208d8a912ad20ea1a5e2fd2f8da7489b0426912699c64eb36128110aa495e81881d2d7544d2133646215492bd0325891334d12e539172ad306b222a84a732f22462a4a71c4c44c84cd4982d4e24795a890ad314c1a49642c9835914b8daea6099b09409447290d514e5b29653966630856c953319512395c60db09564368f659224b9628c13162a45456897ab4c18ac246108ab05765595a890478daab44b15025d))) (k 8 14 0x125569734b284b3ab2873352108a40cc230465448aa2b4c1728a3a25799290d48486d1c1e52725125c6af24b394eabb24a9ca0e30440c94e55da749ba462ce29c4eba8ba305754ea1c98b3513a3d9466ab25ca265d4e5565135161256513869074be322752f44e4a274a4a778d90b8c1af0f44c5cbed0392a724c497c36362e5194e455d034668e71c8497c360ec51494c51352ce525f4584840b672f44e1a18b073964333)))))
private theorem closedC4 : ClosedState 0 238 (0x80001004000000000000000000000000000, 0x104121d651b480410000000000000000000000) :=
  (br 91 closedC4_1 closedC4_2)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,true),(139,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,false),(82,true),(154,false),(178,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,false),(103,true),(139,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,false),(103,false),(139,true),(88,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3.result

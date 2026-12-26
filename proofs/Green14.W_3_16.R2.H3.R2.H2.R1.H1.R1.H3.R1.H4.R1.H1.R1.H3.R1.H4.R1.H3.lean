import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H4.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3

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
private theorem closedC1 : ClosedState 0 238 (0x4001001004400000000000000000000000000, 0x4401c4009000000000000000000000000000) :=
(br 124
(br 141 (k 5 11 0x5f9862fd9f0701fd0e2eab6cfa594689bec91c0c2723454fa3add3b2bcbf8fa4edb) (br 123 (br 163 (k 5 14 0x5b856b84d7234af2dd4349c4d2b33ca18a1ced652be269792d5254395aec5f9525d96ed31aedb) (k 8 16 0x12713ab7206cf26693b6c4ccb73145bd0d962ecc52a4a6d0ccf49e062ec9f698bb27cd76d862d24629af6195cbc6796f6513e439335596e6d84094b0356c65d0d3336cd397a735f11336c9be0526b28891f4a9152992b59644d3757898c4e3f2912734d56318cf47cf62bd3e5a4bdaa4639a267a345fd0c89b84d34987b1a48d4bc6327ca19c269a4cba34d2f24e69aac9f1c269a4f1e1224eab4a9126b52d6c733ccb19e65e3d0209b498f6bf2bc6396aab0f63150e0c85e229432d8e250d1fbc969244b54e8ad2fc9bb5aec4f916439525589f2458e5db4d4a4acbb23d5734cd12bcc732db73b286549432869d2a576152a1b1d5a2ed5e699432bcdb68851889a2aec54b4c54b5d8a152bb2bcc75a851a8abb27d392b56f23)) (k 8 20 0x1771f4cd2715a2757e272aac7d6544576d71116ba4ec311f4a454aedb6c731415b1f6b98acb28e5f96e9997693b4c25a49997331376f52d5734cc597a52b293330c5493ab2aed291523e93ac56b9333153b93844b0abb2dca736e3e47d33226c5226bb29c6297653a8c225855cc7529e3edb63852e8eb2a3e8716e629a72f67bec49df695a7633d5f0e131666cb2ac55c8d2b1495d92e32e7e93bec65a2296a92d397867aec5dadcaf35d232ac4ae6662b2c629965bb4e9632cc334d7e252bb51d331c2931a64494a54b149d89c1c44c93a8c4f956bf62a5e17662cbc62b5d2729707998bf18a93cbca30c55fa975b4cd9e52d1336c5498b232864698a54cbe3f03)))
(br 136
(br 109 (k 6 12 0x1c42922cadc9b49cf21775d164e29d12e4994e4ac87c7cbb4e9368105f9777157e1e93887dc5855244994e815aa245da3e8d14357cd349d0f8f88d525694b66623e87a249d1f652c1) (k 8 18 0x94a668fbac97a962e8f2899d28fbecd71d28f90e5f9aecf2c2609073ad131824e95a45b8869ca55117f4721ecfae95d4b433ee3552c8cb35c53b145596acf368a8aec6597e6b9a729314cf3bcac2eccb7d9ae679471f6cf0d73eceb52ea33395a041d2cf4f96e52c6ba96c1a5f2b83a3e47dd74923e758a8c7d294ac5691a4894a6098a54d374ed5d19f4935c1c959970f97856a1f2f3c946113290d3aeacb1f27e48a565aaecccb16261a689c1cd743d7e224488e2b51e48174b1c28c4698e5aba5f6699ae176d734cc52762643ca3a771f75acc57d43292b2c9e660c727caf9797e74aec9da8808a4eafd1274dc4911ae590c35f98e6bd24b8e658a2752f28d4b13b5134c5f8251646d488e2c525e51b12a5ad59f03))
(br 145
(br 109 (k 7 15 0x6ba1e32caf4ee529d0c70e269e14ee11e41adcc7b98d72a23ac3e9e6889f0695bc3d131f0eb2de3e5788f28dae63a068d92b2523a6bf1f87aec7d96e2ecb53ecb38fa5e8da9c5489b2a4d34ad436086088acc8622ca64a92949d579a2544a934d7614e7f50ca4a6ca95a8b09a4689cc9b2bd6ef7) (br 123 (k 8 21 0xcade58f58c9d13b651765b95f4d087aa5764099e5b8b745cfca89515950224d1f5495e4eca3cb456afab9aca32a0e2acef1f15226d324594a93156afae943cc8812a496aa25163e44c9b4991357d771e5354315e20d770a4ec57d44a3d956125a878d743e3e4994757d76f626c8fbeca3aae7e1392b51260ee4a3a9ae114d5496a56a0692c7067e25915cd99686baaba5abe86393f5d61672614caaa6c2a88d2b1f7d276932b055936ad2bca5256a93158e4aca32acaf608c726cab2bd6a0c140b129b332a4b149faa45298a54d45765446bd7d9e2a4c12ec59d8ead69c0c94b0626ef6262bb26ebea884db1e8625abb24d4e152bb28d5e15ebb26ca35b8a928c8d26d5f2dd9ed1) (k 8 19 0x68a57070629873f4ae1ed734c47c919f8d6959a2eb1aea8a668f8f3030a8c1d65a4a7e3ada247c798197463a5615e63d3cc193e57cdc11a62b5cb33eccfc1aa31f6460669881c7d372ddd631d533aca1cae1e43c35d678fc0cd3a5a8c5d91f575d6208ba51856ee4691aee1a486bb1ceb40855b1c63bad3e31d439f9493ae5631c6395eeb6889f31cd132abecae1e0e15ddeca33ad574fd2b7d8bfa56cf19ebfccc2b6922eea31f81cbc8f89f679374fd4927ea4d1ccf4e58e4dd6669a5651d1f27d2b6ba361d66b9673f31d2b8786297695a72c723ed781ba421f2951c2ad294eebaa9c7c98a725757da2b158e1432decaaea8b1f3167e1ae9cca6563ada313)))
(br 148 (br 109 (k 8 17 0x1eeaf0f71f1a35715db991fc2a9e5f8f7688995c4892bab8a9438ad44eb46a2224c10f76595e99d28cb2bc7ba27576646529f2e34438a62992d71244d0f2ecc194eabd46f67f23eb891f4ecda29e448ca95a64792c8f72fc89295a2274a52a8959646d344e34304b84a891c56a3c8411d68930435e3e9d9b44ec9fc7d85448f2594e95d52adc4ccbfaa32b7ba267da6c5997118e7bd754a1268f9710744512a2582d30d77d82258e5b9ee2094f7309f44e14989947b93ed10b351aa74f8f90f4ac9f29e95b5c9b6585dbdcc74ae761664d9ee53dfd9513653d4d5ea9) (k 8 18 0x35c87175f68dd2c838cb4ed57758cb4edf72f0b765bdcbf1ee5fa2c0b753dd6679970f46e9621e877d9468997eb31472edee53d3b21eaad1e2651ccb7d92f7584f50d334ec8f9f683b4c83a3f5729ece21e9daaf2f28c838cb51caf47f32abc4ea655ca79fb1c598cf54854555d6b223ca4c44ceb49b1c5696a5d2e2ccabaa52a3472aab8aa2aeaa45facee634ceb0f718abdb920e75b1c57eaa3dea2665b9aeaa4b3ab870a8654bdc548a551ebab4c1c51a5efb3ae7619ea92cc4f9665555154e3c545525a974569324ee8454a267b9676b65cac6589da572f2fe0e8989b50cb751c47d6e2ee76a3c4c5dcad330b754844da4773a95a4eb2dee2564da872f21f4b152a1c4dd6d1)) (br 112 (k 7 13 0x5dbdd1b41d3f04faecd3204a97ba267dcac59c91194a4b4caeaec52ad6a3963becadee2671330e0ec72cc51bac96996578cf3dd511657d8fb35e3e839d74954862c1cd718b133dd0f6398f294a4d1ca8a04a8aa6572f) (br 151 (br 129 (k 8 20 0xbf34d131f274f733c9bb14544d38f8a934d27678cf7b8b59264d94b710e4a4a44cf92ea93047162a7c27c9d20f3331440b3ee2591524dd8a1f6cf47cf70e2c54f99c4da866998a304af2d53e751a66798a26cd33153e832e2b48db32cab27deea89732ad6753ccb6793752d455463f631a2344892fc2259118b8a18e313092254a944e89d578c2ccdac3058a699537d2a2549a6dbb8949345512a4ae8b268e847214a6dbdcbf2a6a4a8b1f4cc54b3cd2234711829b29ab2ae2ccaa414a6ddc579525ee5fa3f4335a4e95232d4502bb0c749e6610ebb24c9f2acaf34c55b2dee31eb58d32bea3712e3492937d8fab428771654bed2469d85ee2ecc56b45d93a6798ba16cc5c5ad62e3ea32b) (br 109 (k 7 13 0xeb1525cd270f25aa4b2a53cd716f432bc9e32cc12bcca1365bded335455faba5669bdca18ee6b94789a5675a1ebb28e95889234a515ea913e997ba9c545a966d763dceb16e69a7ee2287133ee8e2fdaf1f) (br 104 (k 6 10 0x11f51c545478395e545438fbad0f26687a4e47a628fb3c1265bdc56343e8616ec1a86bb9d8cf99a56f7) (k 8 18 0x2edeed333ccb35c32cd7408bbdc8d25446b91dcd596e2fb20e5f63e62a9aeb09d144b52bcc1246e232c724c8658d2bb196c529c5b976f70bb7d99693a1ecf549194c48c889274c55955371196968e454a64b298a692c8cf1ee34aecad1265bb5c679ae9998675a2763099658d2b995f0f3189f49c60996fb067aa596abc3cc344ceb369511a46593ec529c56d47545f69db3c65bdcee43c5d89f6599e60becc344ca8a8eeb40cfc15371585492935b546d62a3711a4f7c7854d155118db8ba3495768e0a97bdc46928aaed1f8a2a36b2a27be3f7228f71d6862d854933c58552f72c28cd1efa32f424eccb2bacaa8aa8aa5032b11f51d334ada61968fccd131233b4ae0e20e95b155151c62a27332ca9898aa8a92a1c7dd6122bb0b765d0cd31870d6d6d9a8ed08d3becad337b8bb4ac999ee6293e5bb2e1ec7)))) (k 6 11 0x5d9f681b1c2a58ea197e1f6e95b85fa24752eda71f49ca194720c9f2783be0c7251d3932aae2a4a52acb76986534d835d8d350e56f7)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x40001001004400000000000000000000000000, 0x44401c4009000000000000000000000000000) :=
(br 109
(br 123 (k 6 14 0x2863b9a64d9a25bc8d3342d2732c5b97a45c51aec93ce4d7a789d32cbd208af32cbd328ee4f8a950d2768c7c28d455d91742c756390b5ecac2a4ab639a22949b5b97afb) (br 133 (k 7 12 0x4bc59a5689c5c2a5434bd762a52b5e9971f2320e4ed4887da3ea72f4c13a91f44d761d46f4fe56c72aaa2a9697a9a20c4eaec914ac964fd1944d1f4acc247cee44d2b93a22bf10647cfb50c75a384ec7d76b7) (k 8 17 0x32a30a233353c9cc652b2b6aa8c7a7a921866695a22bb1a65ba4e4ce321bd5f0f6bf95bb52919f30e4e31c1998e6b8cf295d92635c13f2fca8b735e22bb24e662ed2b2bc9127c5fa57270bf5dcbc9390a579224ca3254b5ddb1313954d4550e522e34153d4354cd74e65e4e4d7918b734d190f2689024297a609224ee542fd6e8c891265a6610bb5ba32245a6778b9471f0ed6ba7e16e69937318ba8697a229481dd769fadcc735e261766ba67178c93351e56344529666097ad311e5398f431db198fbac5d926a39277688f21d1720cd70d7a98c251a4f4f24e771766b9a6a1a4ebf22ea195293b463e17699c5c938cc0c97a7e4a54e09b4eadcc799817d46999a6b731ca78f926fb)))
(br 116
(k 8 21 0x2caa0b153318e504b38eb5981aa61a65bd6541a4c7ca399f2718e9fc64254990ad51d024caf458d4735ece5baa4a3a73ad35a5e8d751d53a31aea3a73991ee458fb28ef715b0735cebb3e3c6b8c5899d683ded8e2b44d9aea6aa4850ad27d024292a34922751524d274acb169247ca1bec31def1335ca3a3eeb9f893becd7599594e444d143ad8b491ee506b76195869c1d272666258ac735c5697a5d9aef781c8c41d8e65a06759f667a4e7b94720ea7c0d3f2b6a3cae473b119759a62f4bf40cd73ae3e0957595659ccd1f2fd3a2aa98adb472068397e6185397a59d1d2375d944e5d65f986b71d74162895a4661b5d9e2564195a8f94e5f96ed348c5b95e315a71329291a8f037bc5c9382de8e9512a91274a3af57651eca1534ad7653a549d102bd9989122483a2e266c781996952f58a274bd35d9f11)
(br 140
(k 8 16 0x97cccc305da9653d6c55ca4903754a995a5a5eed2aea5a5f338b8b3a5ea5c5d598fbacada667682eddb174ada616654a56ed4cdaf1305dd6cd34cc69c7ccf8b899a878d276924feb233e9a22ed356d43a38bb274cb3148bb3d479d9472a53b25ea184aaedc51ed579db1c31cc52bdd6558c52fe271776c1c67a96898bf47c9d2c3332d652b146b8d75fb3c9990e4a98f478bc0c5f8bb5b88997f1717656accbd23f5317e8fcada62b5534ac2255a95b2d8e12b2eccb9ba2e8fafc2ee6e56a2ea3b1e0608956b1c5da9c97a861766e59adc2ee2e7520dd6274a52f4c32b25d57e51cad9f0b)
(br 149
(br 133 (k 8 13 0xafa26c729c3857b9b94993a2ebf0a2a54c7baab25fc7c44e7e939494fcbad0e3e4fd1f1a95d6aac4a92b0cdd7ecb26ea393b2b33732d6b50d3f5f8a2b1d438fc0c2cec734e3e112c79fbec638a92ad9628b595251751c51d46caa4f6b2ced5a8eb7d0d7e276acab6a4a8ebf17f6b55f1e50efe18a7ddad4355e7ef70c51d4aba76b25256b4c4accdca2c7d4609b62aa4ab32c4ead6bb2f5ee18b59294a4a7ea2dad7f293755f8abab3374cc245335fcfe22cf) (k 8 19 0x2fd3f18ea1a66a3c1c4fd8a83b3c21e0e51b4ca3a8628e61b14cf81b5c13f525f2a0c0d9e538cb14f62d43c8aaaa4c0c5fb4cd776a8f2720e6b8679970753d3f35e9632d3f35d2a51c8c559825f966659a66b9670eb5928e46a9865aa45f97a59c9df252dc31f1ae698c52a4d329d8e21d9e938f93852734e3e99bec35e4618a70a87238fbac2ed232ccc36b85fc1d9e2965fc7ca5ccda60af628ed4cda69513e57a3f4b75c5c6a4714c58a315124993a41c8bafcd77695f18e6bc5e6713149656822fccb769f20c57095f3b54e2654ced8f9615654951462a866994338498a92c5d2949567a25b1416258a70952698d322e3cd8a8a27d8e578af35cd3629a2710a1a44a35d9329d9189b2fccf18a539566795a5f97ad32feb58f6bda8a63aee2ef7))
(br 152
(k 8 20 0xbaa8b2323e93aaa53e476510bb298b5310b54ecba1143a989cb1e47891a19384e5a263bde474d24ea4a7f472ba7ba934127e272a3bdcfb3ae473b051def2349ceb6396689bb485a72a185bbdd4f919963de3e6b88fa8d4b7dbe423f65654c513e26d5e5387eab91e278ad5b8b7358bb6775986638c515b75d9d3330dae3b4c547c8f98ad31769cabcc730d0b2c256b5e26678769768f8bb2b616d335d7e22669d54aaab423d2254d0ba298ebb177391335fd1def17)
(br 125
(br 147 (k 6 10 0xc32cc29c9fc2d1fb3b1cbd0c78593aa3a3e7bb447b98a8fa17490839ef234bd8a8fc0c4a4d12cd3a85a3ef9) (br 143 (k 7 14 0x14919e14e7b8eaab2f4cf628a55b9c32319e9f8b3b1cc8a97534fed62dda24fe0f292f2083dc752acaa451eb29cd3e92156bb3ac5d996e133c3dccf5d9c2b3996a913e56b4e062dda32f1565e9666798e266bb25c43b1ca35b851adf122a6da176b71765b9664cb3dc2f91494fc4a90e51acf47638c74b9735399e27ea5ab463b457333ed63465f0b) (k 8 17 0x4cceb31481b5ca3cfc5d8b3ded6d9998b0714762ab65666653946c71526294a4c9222f4d155d3f40e5e09ab2aa4912952f2e92f55cd6cf0e150c5f2869b5d8c76b85f26d3b5bbdc296cfa7d6f23e6e4de9e9f8f921ca352dae14b9ba1d9e53cb6b52cecdca1a9a99d55ee4fc2f49db1cd3b3a7e9527e699d6870bb50da25eaba9fbde0e53cf914f56d6750da25355b575f29fde43e4c5bc8b768ea45154d7c9a39d97ca49fa5e5658d5c5a95b66eadac631ef733eaa31d5b1495d96ef733e470b18a708d733df22525398b070f25b90253b3d7a314d733e06598bd21629d0bb394fc1aea95216baa1c59d5da7a8d8f1126631e7f23e1618a3a95b0b27cc35053b2169cc8e7e1470b27d230c7515419f93ea7aa6bb2ac85b2cd37b899cdc8f11f5705eca5417ba674f5b84cd76abb4553978c740daf13)))
(br 131
(br 147 (k 5 8 0x3b51f13f6291e8fa7c61a2630e06d72528fab488a7668a5355) (br 103 (k 7 11 0x10313af931c4bcbf819862caa3d2d3318b2f69c5c62a665b8a5ab699cbd412fda71f0c75d98a9998669ca45da8e6ba9ab1865aa4c326c6badcc53c89b2f2a39aeb1d2cba17b5da6669d246998b0331cd19784898ea2aed4735def23) (br 136 (k 7 11 0x34eb632cfec689b2dcbd7598ebb2f645d03b69033e68669cccae9378b95f50e7e5eca44a94a35cc72febe60844d337597f1731cf95b85fb1d03a1bb414b7181b321ae5fc0d2a35c36b4e2e0ca2292a36a24c107b4a8da912958e27caf51d7ac5) (br 59 (k 6 12 0xf92dcd32062552f2ad8e314ed658b7315862eca7315a6152a2aecc5344c77bc8c206c52ddd629cc521da661c5c61a467b9a626d895b4d375ca42f4d1949294993a7b9032dca945ddb13) (br 48 (k 6 12 0xf735c32e467c9868b8f96b87694f174a5d6b7099aeca717b1f8b9f217f1f1f2f781b4c48cd730d1f7ca7e2eceb30da24bcf951d3b81d0c274af2acb72fcd74a8da5c6069f8ab29d7ac5) (br 37 (k 8 15 0x3b44bd3b59d8e4edf23ae7e68ca469c7c2dcbf31e269da6681986186c735d3629cc5296bb69c5c1871762a87230c189a8e9da96266a3c5c9d9d729bda461d691ca4f751eda8f861c5c3c98248b1cbd6288fc5d233e5a77f1da15a60b1cf92f4d19493b4ccc33ac99adcd38b8d38f897b154391894a76a3ded2347c7ca468fa8f6d0c38ba468197ac51ee8fb4effc123e14e99a8f1722675ca5491af2347ef64a48b9f2b7b692f44c8fa6653c5c8f9ee89a46893e4639167cca5a795) (k 8 14 0x10348d1314e35ddac49ee35e4694a6c94db460902639f25e9a2b712394996a9152638ea899f247e2e556ca2a4f994b4c629da3146badca914ed38b8639af1332cc31873b27e5e9a2eb948cb2dcd330c8bb5c35e068bb16462ac7b45c63adc878f8c53b42fc9d99a8e51d8a35dda53c5c31e5ea09f28bc7c346269d8bd345d72916e6598645daf231a9230ed89a2e918c16ba3eb712a4294a48ca54889134861a949d3c982c5113638d724596a911f3162e29e467cb4c137f)))))))
(br 137 (br 107 (k 6 10 0x2bc7bd84ad2fd3725e56aa4919762469d2eced586a6b315e939222555d266a95d8bb315d659987171c26291f939232ad2f6a51754b1c8ba2303) (br 117 (k 6 11 0x3849b22ed31177685dc5e529b92318b171de3eaf0be2ac992bcad554ea1670b47d33b389ba7f0b4595312d8ac70ae8d69531c812f57622e9fbb5294f84a94a44a5f299c89fa5e5ec2c932ed5ab7) (k 8 18 0x47cbf1da99b0c53d3799926ada3ec709f4e9525189b315431526288f4da8691136294bd5b98b45206a35d84d9572909f70cec5d97340cbb11c832aefe0f8bbcaaa71716150da95d8c7a8d5353673236385596e4d9771722f293b57e344ed65bdc1367f15b3f49c3157656cbc2455a68c7d8e176aab1d3f49d1f478d12f57e17f4fd8ead2f4c52ac56afcb715a5596e7520c2c33f54d22c6a864fd4354d8ea2946bb08f1bd6f4fcbf638c72ee2f557b9870b0817b9274cc91bdd1f19956ac70b2b699a168f9ef7b216ada66629ee8fdc58e2ec8fab42edda5991149d8a8fa7c5595a5e976f713e4a881528bb4cd52b71eeb78c599a1694a3e3dd334a51f3146a47f2a93a22c71da8fabe2e4ed1149c9397eed17ebb56c9d9278bbdc5fe2ea1ab297c7e06d3))) (br 161 (k 6 11 0x52c9da5ef749cb730cc6ae23aaaa4bcb730e230b3ac2dd413b468cbd9628a68aee466987c9db532ca5dee2cdafeb1cbd47818bf12f6396e6897ecb8593f31cd164dd71f) (br 143 (br 117 (k 6 13 0x23d5742d2f0c20eac729e164bda621d2f70ab42b65e216ada5ea44f98e891a685aba48ece35e96acdcc6ad594a52f57d2a2ea963c8c34f17a81a16a305da9e16d1) (br 133 (k 6 11 0x1475154952c1d45f6396ea318f2f22e5998e93afc2c74756537514a2cbd8e5fc0c5656b48d8e4bf522b72e13a5da1d2f5b9494fda25153f4bd7ecb0ab2f4bf48891aa8ea28cbf292a5cbd76cf) (k 8 22 0x17655c8c5d9175052f53d27a5ab62dc204a94898ea2aec5ba8c5db4cd191a6624cd34cd96f7246167a9b2a93b1cd710ecf344bfb5876aa527315235186bc8d9622e769f3496d451e93a90be49df3911f269de77648c5aedad4d04b5c5f6209db68bcdd5c16a549af9c293be42fed6a5997672f275d3854a4670a4ef96a73a28c21d9f670a35d996f734cbfc98a2a9651d3ca5957732b49fa825e55b6b2ff1233d270ad5ceeb231eee12e6ed45efe31ca5ab27b97ea0b4c52e2eac94991b14a3a83272aaa4b867259c69d1d4b53d391c2769526998b496d429341c6afeaeae2b196758c4927cf9ace74a7a9654891ae6bb2ad4b69de65f03))) (k 7 15 0x76a66c7266bf49c32ce1ac8cdb2e9a55cbfb695734eaa2f59e15963d54ea3e469d4d3f2aaa3ab22ed7e97c0ccf8882fd9669ab4cf103aaa464f0b0ad2ed7e9796634c859a6bf8185fc0c42e072f6399f17062977113e60697a4ed721619697cecbb176aa8eb0b94bdc5254732b7942d5b2fe4391e57d9c9fa9f4b0af8198669cbe2eeb)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x10801004400000000000000000000000000, 0x411c4009000000000000000000000000000) :=
(br 154
(br 112 (k 6 11 0x12f33cc52c33312521143438cb30cd32d57e2d5855a58157533908b55753f4ad6d9eca452eca0daaaa26a20e53a94a7b49266a5a06758cb34e8e3accb40d0640ceb879af19) (br 147 (k 6 13 0x99c0d1f09f30cd340d123c91f42d515069274a53551d230ca0c0d8367a168f8f93a54b998f95243d14b5511274ea6a32b19675a0661b5c619d63cb32949f30f) (br 117 (k 8 21 0xaf5d46d0af95a745dac499ad4224b12f5d243e32949a161529aa865ac5514a4459a68930c9796290a748d176952f75213a4491a5aaecb129c45aac81abcd313a46b0c94b04bdcf899ef4949123ca74714850ba78b115ee959d4b9d9f474a32a48aeba494e2549aa853e3c5b21d21b88e94644221ebb22caf31cd330f662a258ba44a96234d2487c6490ca75222ebb29c8b2bcb734cc730c45d764cd3e6ba1f4f42f3e2ac44879a8962e966416b514cdd290ca487ae319c594946458ba42d6a299963299da94b3a3e58aea42c85d842d90e85a7b71485d24f4b15df3242d474eed24cc85d2d3ba4a4458aeab3a1617ae94f666466964cd3d8192987db4908b3ac34742d1f49529449254856542d29b489eaed0f35e3381) (k 8 16 0x63c0d5350d290c750d035d93e958949d2bb2930342c99acea5a0685b1cef3ed4a4f48f9d27ca92a5488a897e63c0c92aec63916cb57cec879334b6763a5674850f18aba9d2b3cecfa16ae9274f9524a49d29eced224a4a8a66e94bc74ced4a60887cecbfae2aaa8e878af3a5679d9f4749f2b4a44245d297a76a53071612942d515fcec8c9233d4870240d3343c9995e74a7ab3ceeee2673d25ae92668795ebfb6b0c9fa6690969142f95252219f0325b2b242c32ac94bed4a21f034ac45aa296ccf524cc99a8f0318efb1f6ad8c345ccf81a674fcf92d2bc589565a95e609f43a54f5da1e3f9166395ea51f2b4a47164cd5332c8ca7b031629ebef022ecab30c9123ea8dd443d9c5da06e910f438cb22a66b1266a8cf6765747496294cb50f4cedad7))))
(br 146
(br 82 (k 7 12 0xb55742ed1f3093a0ab4976962790b1909de69045b88872772f2fd136e6ba1886b1e45d21cbf2c692890fb34d769389d1558a31cfb769274ee668fbe425f994b5855c6cad8875a0571a8a93190c734d2b45cef9797e58a2729) (br 112 (k 6 15 0x21c792fd13044cbc5d52c7944d424896a4a58ac70cfa4b3244e523ccac4ed2394a266299eef18a94c5d21) (br 72 (k 7 12 0x267211b48113d5a95a35d3b588b134c722fca14ed2419e5da753d2c692591ae9dde45c4da93ad219eef57cd316569ae899a3f27a4a2457d8933d3646913939de49da6f90afb129b1d6d3234efbcb923bd71cc9817ca9279) (k 8 17 0x2845095a589644ea7a89963291623895b190d74ad714b569525422750256be4b08b20a1438d62ebad27a4a264ed4f3ad13b892d7ca24284892c4aa15e69982a11e86bac4da276939d74922529176f94ea5a1f2aaa429d6148116943d3a96a248fa3440912c510345cefa4a52c10d7a4b0a408d744e42b1d48a59f3655847ca53552533d57521de9a479162509821e8c1368619d74966447e93213e53a0827cad42d75a4f9f289112c52745d13a792845070a40ac43cc877a3e5ad13b2f174939aeb10ef3e64e9dafc58c87527d13a3e4691f29d409213e4693c93d2fd131de818551f5f29d448813e427626b1a9e2758693a2521628c33acb2c6569227291a44f95e796087922643a4e75a247c93acc8f22ca055a624894a56381))))
(br 150
(br 72 (k 8 19 0x1db134ec859deeb35cb697b272c217a2ad0c5693a9b42cefbc9792c4bca7441586da02d5e92b3d274ed389796d5c11056113a58882b0db44e9da71dc9610bb75986a79435746d26daf79cc9e45e8a7556420af6797685962bd22f21204f217aa105f35d67bc94279cc8e4484a1574bdbc8e23b4196f2b13c979dcb5249162859db890954fcc7cc9de0a4da408c5b88859df3d5b6ba274b1909a433cfb29ced42d474a8ad29cb1368ad2e26b964629626dbca247d9da27632cf54f2da699de43d6479143556c6acc84bf6194a34cef5785fd0d6d57dae42ced93be45393a568ca3ad1314e62b0d0229cad574da31cc54a91335cb230ceb35d1390a4ee9) (br 82 (k 8 13 0x1e4a898a58a55710ed27722b6d75210eb8195f8b98e778b127643792423b4b13c924ae9de9f87906451184690c6e21915e687555c55d90ca411322d54adae913b88c71252a574ef4fc2b58e9f9de959482a8bb34c56b1cef22dc416ebb22cd322863916aa1a6459155b5dbca2469916225293b4f2308d21870329ea3a77174fcef4083c892c733cef4ac64484bf61850d764fb1cfb3be762ed2131c7f24c89285336ba4ef9) (br 52 (k 7 16 0xb72bc5d94e57ba451d3f3bcf95b97e61a7426cbf274af4a9e4850c35d8a795906811767799e5f8d75b94e1f2bb4ad3a8912a36912b8902c515e5389d35d86564896294735d6e0953a9aeb7106959aec713ac3caa84a39ae3acd78ba7e4cceb95a42b12ba574815c6b23c8c73be52c1) (br 42 (k 8 24 0xbcaa28127a89dc55d0bdaf6f2d6a42ccb6aceb12c88a0942cccf6ba15b5da8ba431cef9eae2a8ca42fc879da9e579ae93be43e4eb184b12f6f227aad216e2c4aeb190c4a523a4bf21cd744d894a6ba3a4622f2eb49cd721cb244d4b36ab4f9448593c8590850242879136815e85e6e294a24e962881903992f52b58db47ca4242844ee2ad4498a5e96d5055131474af5021af796457144d2954543a90ce9d3295090a4e8851c8af49df28c8922b4ed3149d1d657a4ea13a4b2284539422caf5024a50b2ec5dab4ed3c85d95ebd2672b1d689b6ab0c85635912730c6190e89a4ead4490a2258a5e92744c1d2bb12536bd40881176ad3c8d74cc6bc856381) (br 172 (k 8 17 0x2ec79464a70797cb321c6ba9d13a53964e918643879165554ea0449102bd31446502c10f26093a275f2249d2a109b2bd7a204999e4a158642b10fb4a94e1e4a75698a4e8c529c92748b23ecc329cad2f54230d270df133ad025c4bd0eb5d2549d6092b15ebd589047685e96227485b6872594a5191f679759413b64e136b2ccc87504ed898b114ced6b8ad2745690a5e9e4c1618144e95e2758a255825e8af274fb304bd3c88315e75cac75d1c5b982d75083c8dabd485622d) (k 7 16 0xbb29caf232c109b4a95e793145db32779f295a74bd12a5ea56b11556d5614a5125c55d1de8b96329b68b12c8ad117b6ca4f20e36d544b1cc856a04851847122444b14b117e9d748bd13f6d5c48baed4735e322f5f2508408a2e90a4491db293e4591844a8c5b8b5a749f2890a7448922ca32c1287523ecd7162e9165b966529645193e457599545d294a327cdb72a41))))))
(br 118
(k 8 20 0x149afcbd1f4dd274643ae7b2910a3688512aa4929aeacaaa9e43c98a6930491ac9414dd23ba893d25515055d556962d4c52544cdd657c7c5a92a6295f3729687c8c9fca67a0a72bcd39515a3495e6298253d6435e928ca82948c342ca7506aaa52465e35caf5fb1c574c19e8b123459284c10e69214b4598f493499d13352eda4eebb492b248cf4a4ae29ee64f224eb6d2541c48a594bb6abb494f51226c4aa1e9d9d76d167a8ab35544d3d94caca5a6624663ab4c527cab176bf2dca16b891b1c43e568ca668fa46d75292357887cad3348d86465574ce26186c733e4ef9075a275f18e5f99f433143e8f2ac9f3519784daa262b0ca4bad139593b15697b0e462574915f4be93552b27cd464f03081cecfb25e95bacd7a4a5317)
(br 158
(br 117 (k 8 17 0x1d23a541488ef24732547522090f4ccf25453fa494113ac33eeb2287033bcd213e3c92a9d70cbc11a6092b336393b54cd7819df1912f42d8e42cd34cd51a4a7f1f061a8299d645d963b96a5752c959349333c8d74488752479cc8b1275d32b0c32f52227491605d2708d20b274832168d3950b2208d2a7ea434892e1a4c847784ed64306b35d332b8abbbd2ba41143779a477a8f813867e5c44a963956044ab864329) (br 112 (k 7 15 0x2bccf16e4089a50a7497a069b9de91a3e8923e17a26e3666ab8b5275374cd2f81957e4a7eba84eaea89a88a79a44990d246c67e99857c0d33ae933c6aa24e8c1575c9276935927eaba0613a5ab1ab1a7cad35e671928e9585ad55956358560425cd36e4e220b621e6f35d5264329) (br 107 (k 6 10 0x91a3e18b3b18aa19d4ab99b1c469364a4895458b2b10f95a268c90f246468f9635e49199be4628c32d64689a3248c27ef33b33e6703136c096e3e529a198b21) (k 8 19 0xbb232cb3bc252c732d6a7d88ca528b19694ad55f3b0b8acab1ccc2dc090fbb93334ada2b54743eb2a195155cb8aa65ea927ccce761d28ca93951d12f4f244a929117a314ca3bca8aac97592674f9790f53c6533c4296abaaba87af4a8aae466549114274d2443d33679565e8c7c18c12f46232d65772a27c912a4db448aae87cee56314b7464ef0c7aca9f3f948a7a84bd2d49d204408ba4291a524815a9a43bd431df4f7c8d2748d342e9291091748d294e0642c3133488aea4512d4b2ab684853b4ad2f5d93a27e669113a409425e95a28495274d22855520e545754153d2b4de96abdb5f210a4e8c732df281a56aeccd23ac8c32d5234bc3493b5ae069fcce32302551a65313))))
(br 178
(k 6 12 0x3865f4b43d5144d5747c5aad6a7a8327286a4a2f290a7a8e6bcbd63a48eb35e3e4ccc391a260c11c6b2b1cbd1348d1fa0842db5a7acececfc63a2f330c745d23999dea8d26535d)
(br 182
(k 7 13 0x4ad1f06bc5cc72f5d2acccc95a664ce0648ef34903cd64955064648e6695d449da8e22695a2f73226acda52399874cec5ed1e1f2910b2967cb52b4d465649e82899418fa2e0e14ed7e74acf512cea4c9d1794d5519)
(br 186
(k 7 16 0x25f3f40c28f493e55997a769182957361ceba4b72c4ced5995d44a8d04aca56a4a83210a7c2d1f9f93f93a56564f94fd2ba38c533e6e2b26b9c32155d4b4fd372569bd8c8f8ef95a6e81ced27a485264281abaabd1c449f31fa087c9a693a95a94dc3cb858147c2baa0ced4a1867dcece9d4a4f2ba8d5519)
(br 190 (k 6 13 0x6151f74b127c9f474d64e12566bb1a4cd1f35cbf9af79ac9c34960461666384d75e693215049398d386ba1f3793a470a4f492168b9628fcfe4233d3b4ad273151fa0879624f9604e13a6a355) (br 194 (k 8 14 0x2c58d1eb4a294951d2c5428b1254c53696b21058abcd3908e95267e47d893a64f4103c92aa54add27cd44a1acea492b286a4a6f6325e9ba8e671e4226c73ae86a4a6f8710a5aabc45c7a36b4e424dd478792ba8ca49792fa7a5634e663a68213fac94a70de6922be8f99ed730ce168448e869fe254925e998eb958a23c8c2e92665abe6a22c7492d25a8e94bdd6a7cfc3ae7ea7c3c1a6a11e4e1a48d3a3c8460ab6a79d6545af3344e535d) (br 198 (k 8 17 0x1593e4e915958e662cf595de5f790c73bef25e5f274d4421e9dd1d575cd5347ef32916344982acd046558190a83611ae25290e55d629643a43777095132b4b386761c29d1c275267951c299aaf29acd24b1b02ace44a5aae47e4e25e8bd1d492ba95a2f4349cada8e89a4f379086ba26ac9635a5595e47d29d17a18a53869244e6f2155c6196ab5c9e522b258a9274c855749e82277295e4e90c31123cd7579528b530cfbd492970d24c09b497be6a355) (br 202 (k 8 21 0x27e60ca54109548976958eb4ecaf2c9c22fc723ad3b749f22e6c3a466930652384f9183293ad2421cbf2545fca69274a8289044f4491e2692cca527cab238971254a1524211847174d443a682a8a527ce84384b1a7660ca475226922c749664b8a92e9a8941d0f044495174ed421cbf254393e5513a692a0933524f990d844851fa4e44163470b1a39a497a562c4599fc2d1f23e85de485ba4f99091f49da5216a39278fa74696766ba4eb113790de69252d2747c93cbc395e49fa769ba4f6925e8fbe44ab02e9a88a393795857aae5d9a74789a1721186699d67092f2fce9639df512772794d5519) (br 206 (k 7 17 0x10349c678e962a9e3a4f9526165263f213525c54ac09c3512424ee1ea8ca54125691a664ed631d6a7a754a4cc9d7091f4ceb22f2a49f2e8cec99a3ecfb5d8b26691d3c528a574bace12478114274d66a2524b4a47332670f14ac09496d56747eb242e9f3f94870ab32f2e26bac7334acacd24a4ca64248d2147c69b8333546835d) (br 210 (k 7 15 0x4cd23bc9c3514a5911c2b1d24c3b1248c87ca47cd4521bc860ca551dab23591474cef22c69d1ae709d4b1a26929113b9fab293937604e114e61d65c96a569226acbe429616e95264212a6296a30cd30f2852d55d5c54b2149c34d6990ac693d6652277715754f5845c65f7914fb4abab0b12bc8f294b84a4a5274ea45aae2a79f6626bab090581a8d5519) (br 170 (k 8 16 0xa3a3f81deb523875ab4ae219e5d9a9858c21c4591c25ae47420da1d58da4d20c21c90b70a6f793c8c31d4d744c5094ac57c89d214a11c4b89044e9bd2169fde5b55756130a444ea94391274894ac574c8497a3e3f9a92f2e1b4a4e2b270de591908e162569646bb492ba959de1b1deb6ad4885274591e5c22d54b7909d165c2de8f25285a852e112469166d3a12f2d8b5aa4d7413ae15e4b5a19bd34e8ea4e44628f371908a1a76a4e458993ca4948d689dcad3f4a54faee2475a9f71528e93e497a7fad4dd89bc852a25293a752295292bb892e274ea561208bcd752935b4970b0351) (k 7 15 0xc4a7458c61d64e1978d358e6613342eceada3f3f1df0f28e99aa72113f4854a8791370f56537930214a70ab32f4cc97ab27cc8ef3515044ad479d9ae7085de6d7f51e9e23f5938495a3eb79138916335ef24494bb12c6acb13ad2b2d6b1329e292345d21b094f486d258c7594a70a7529ccd2470b02a4ab391))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x10000801004400000000000000000000000000, 0x11511c4009000000000000000000000000000) :=
(br 117
(br 137 (k 7 12 0x2bd8b0f16e5595e628b55da175d25e8592f27c75a9b1c559766395ed109f43cf351ca3cbcd3a2a3699cac34d5f6269eabadaa08f39b92b1da5be24b297b5d0d35797aabd1e8a1fc8f4bc9f99c5c609366995e5b8ce4f9332de8e958932de1eef) (br 116 (k 6 11 0xf34ac7da66bb9a96e9514e5aa4e5b9869f27e8d96e2ec83878bb85a4ebd28e9a95d5b4aeadb6516f359f8bd999355945bdb58109f5be565b171625e96e2de1eef09f559634fe76978b78ba4ec7) (br 151 (k 7 16 0x5ed6b2aaa4a57452aa9697aa4ccd3f17152577596a2b79654eec6656d2546ba58ca4cac65a7677d0477b4e8a292a931cef34667250a89d6aa344a945cbd5d9e70b216a185c555b1ab32b1a6a0d7547a28c750479a86d12ba58d47aacaea31f09f2d6b7d4eaa799494fdaf2715254cc35e95f49da30f) (br 158 (k 7 17 0x28eafaa6859574951f49d3e54cc33cd0b3b88342c9f4b51646c9f4acfc61a36a384a87254a4d8320cd330c6bae9472ee9243d0ba9af487855106daac9c24f89f4597a43ce146d274acd48f876ced5330e1e2da3dd1cc38dcac85a4ec70c3aa90f4ad8a47a86ef) (br 193 (k 7 14 0x47d4342c79a1f2712b2f4ef87a3e859e485a4e42cf2330fb8fa56a1aaa3b4f24121693895c3d1f42cf24f1da3c97487a868fa166b29293ab2a8ad23bd5727c77a570f21751aa93f54527b68efb292b3bcbda68bd4d51796ac41e93a2743d9a89347cda2f535968ada3e95a7ea3c3d434cc419770b49eb295) (k 8 18 0x95aa677c3ca39e71f42c4acef87a8e8fa179f26e35e563cd438f93627d0f9385db44ef85a1c35e1e3be168f86bc3d1f42cf23326647df6768d71f71f21f271df0b439046b9438fa4e8590f1f71f42cf24f1a2234a1768fb4cc50bb4f25d13e799ae344ef878d350cf331e3e859acbf9ae799354ae1e4ae3e85814ea3d167e2ee6a95aa51716e5da7c5552b8d8d354e2e87a16bd18a5bbbf2236ab4cd52b3bc1a6a3d156d5967e9697350cd39a96318d434d4d35ea563ce2e77e477638555127aad656d1de8bd945493e77a668bcd52dd68a9554bd4acef45d6d22f650d350d27c8cd52dcfac48b851e2f454b6c64b4995145ec5d0e2ee164e94758d4334cf312b4fcef51d26318e62dcd7a98ed556c64d4e179c3c879e66890fa9a7e77c9c418d15dc2eb295))))))
(br 107
(br 99 (k 7 18 0x28a2dc7d1715367d2b1bc9dc7d5f7bab29e9454b49374a4e99c8c498939da66564b524e96cf646cb1122ac9da7aa0a5a99b144caa47f266e150d262ad06514ab4ad3b45d161fcf709954a4d97130a53d87ba265fa94972a5262871f55a5e8baec2b4b53d8de1534fd3b4adee629164aa84cb4f89555a2efb14a9a9265d92f2253d2d5dac3) (br 124 (k 8 16 0x1eeaf1263f9ee57aa4ab11632d2e49c9722d560a9254a1b1aae93c4d2f11695c3d5ec518a7b88fbcd2b2ad5ecf21e9f91624f1326d5eb712545de649e26bf22644d16c3089b6b0220889a28878fe772548b1254a1048d16422d4a4ba249d3089d2ae99a24d211a62db5952b44115a5521e998fe4aa945552a468979dc955554b453892308753ccf87ac69fa4a99cec89abc5ba2691b2c97a7a7bcb51f11348dda99d5d52bb) (br 139 (k 5 9 0x226b19635dd1422de65d9f73f0c1c696a5794296c6ca68bb22c9f304a91365a3a54333) (br 84 (k 8 18 0x5354528aab9578d9dc6095a579565a96e65a7c8b28a96a9a3dd2f92a7a8dcfc5a91b50eaea28bb3ed4346e7e89e3c8da665bd6da293346e7f851574cd2f5153d9293f8da1e89dc492a1e8da5a4cd5749c7696a92a9a9ec8c5aaaf1ba4d9ca2aae564f74f6468f93d8d93d43d1f46e7e89d7499a7a7da3625f4d555254f545a4a2753113a28cb28549a6989aea7a27d4928487a7f3b47c4b91691b2c8e3dd6322c971164bc3d1b27a92cfd33d9870ab291b2ca15cd491771fcc854e1e8b4ccfb2644ed495da7a56bb52a0d27094b25264a2a934157cac8d895bed331f6d69bcb6bb4991f676933911da4ce0d2a1428f996b52bc2d4fb91a86bb305ee09d7da4a5a9339110499aaea296b49145295555a9f699a256221f5324d4348e7b35) (k 8 19 0x10f46c5aa1eaf15ecb0c387a273b52446ed2a283b9f4ed266ae46cfb878aba766615eb192e5d932459f7455a47b92e76933570e95d996459322edda7dc3d1b4ce5622d1b43d3313a2750f5798335a995746d3328a768ed46eae12695a766735a48cb1fcbb196a996f0f26b1b49e7e9509dac6a9a932779927998af658a2a833f26b277d87b8cb9fbce3e3dc2d55665abe468985aabc8b23e2d6467da26f723f3f4ce569f)))))
(br 137
(br 99 (k 8 17 0x1262fd3f3b54c5dc2c95ac723163498fe7b81bca53ea9aef1272f14a62afc499eeaf9588919763123b1a4c5bbdd3e13657bdc859fc6199689568bd22ccb2168bd8ca1a16a7bdd7745075106931ee3aadd59aa94a085b5ab2ab32c9db5e5fa5e932fe46926c34f8a14ecbd568bf3be56186932f4cb5dccc529064d98648d0b14abb14a37b146a554a512662a7c23e16ad14a68aec9614aad186a09a254aecee2febc98aaad767b2d1ee2a692b14a93bca9996b74dd3d4cd2f2ba4c96a576673b498529de7096e936187d30d770f2ce30cefaaac632d5a87856a676754e1727) (k 8 20 0x2d53342cab26ca393e87be449a1ed1127578fa2367babe562dc8727c4f8fe8da1e1d5eeaf7c8b55eb2c13654a2c4f936859f4b57b85a96d5ed5f42eaea1bdc51d5f53cb72d5ef0f28e5590f2bcc59da871b4cdf20b2871ac69152bcabc7d50da215e4f891aa6f64da16f795aec2668dd55368598a2bccb7c9a227caf5eafc315f25a97ac345c87a4e0951a58a4d932af19657bdc2fcbb629c30f49df205aa82abaee8a87be55349d520ab2fd5e96aecc38b85fabc8b30e56f328e5798a4197651c52aedf2549375354155c568a52fd7655e8f454ce2e18a5dabcbf3dd1b4ce56d315d3e93243d2d46d57629a20fe55e8eaf5f9368588da752d22d4549c45d3b55d1b958ea4f87bd5e8eaf5589d2bcb8c6c99c3d6e21e96a755749c4f90f4b53a3a9574b526af618ad20c48d2fa2a3699cac55e8a99d1da6ef))
(br 112
(br 158 (k 6 12 0x95c8d9679aae3cdee54d493e4f3096b4cada62b2b4cac9f63d14958a4cacf3858fb61e3f3f0ef5693e79c9c20c555fcb55e8ab96b4754ac658cc3959df1b) (br 95 (k 6 13 0x53d15352d4618c7605a6658b527de7250cf4cda69f9871712e608ad47ca545cf92f5a64ec9b12c75638f39fc2c2bcb1659e70f1de34dad3deba4ac5aa0d3b43e6a92c6c3beaaa6a6a4fa1f27) (br 123 (k 6 16 0x15a4da56a3af41264dacea4af48793ea3cd5f6559a69fadcf32bcef2ae50854cac8f27cf942d6a6996e236ab57b3c92855cae465545912c7585a1ec7) (br 151 (k 6 11 0x8b9f25eb4c65a16296564fb1c32c9f9298e7797a2c6bbb4cc33ce2f332929dacaa68cb525654ee4a8bcfc3beaaa6ac63ed3e79c9c27e4eccd3b4ad964acbd619e70f) (br 88 (k 6 10 0x1d52b0754b95ebd0a75493e5eb2c4fd3569936b710f5497a2b52b69bec22e568792b43d524f93346c9f8bb3c6593e8bbccef) (br 74 (k 8 19 0x155575452746d0a2dccef5758e5695e5916e5e95e7930451692b6a6aae93516f5d50aa427cf331e9287899c2d171e72743eaa50543c290f2ae3699e7798e79a1f5db68f343eca34cfb15b0b3ce8a21e45e8b8f21e871b4579825ba766b6718e4595e1f53a3690b34caf2c8d3274af3c9822bb492855213e79d250f21f5561433cef31cf343ebb6d1e7651de63d1463cd6cfbb18505349282cea9367a2f245556d596664ce6a2f4c13e9357d89d214a93054e8beb4aea8a1287d4e8da0fac72bcb22bcf260935574a15495d50477ccc5b99efb1e7171f6cf9f28a7d9458b94f910d34eb4a5243698e87d9eba566ab83) (k 7 15 0x18252b1c60a7c5b98263aa43ecd347d2662af4ef0af34ccfa28cf248b733cda33d6a34cfe3ed1b3ccef87877c9d1f1e70fac893cd4b721f59d6893d151b55c6d1e6b51fc77c3c859df59cf957153451b4b51df0f1a67f15359c88ef42cf32aad332f0687)))))))
(br 97
(br 116 (k 5 10 0x59ec695b1ca4a56bb34c48d3e569e7271df0b46c5296e91a6b17) (br 95 (k 6 11 0xcb4f95b2727679a5665c3d1b049ced4377996af1591f53a8b21627cf92f59662a5c77a4eac9165eb4c38912b5) (br 151 (k 6 13 0x12721c2b4bb4ee162b49f93a1ec7085a7657d15494fd8e3161f2b0ad3cd0f93a4a8592524f0f2090f43b4433e4e8590f4ed5949a8ebd10b6393a6989f93bbca28968f34552b42bba9f17) (br 158 (k 8 16 0x93ab23496d8d24a93b1c18a77e04aa3bc9dac89d34c3c3bc9f176c743c9643d0ba79334509f2d89953e8a2f49f22c9dbbe1e5aa1c4e8c0c3d1b49d2d2a832284d22ba4293a77c3eb22f4f90c499a2945182bd3bc9f4389424d353057a7c9de4f8acb1a3496cc715b0f17a958624cd14f2331275657a778f93bcb62f52b3e4ef8798e411f24f9de608934c83496c56932a7d144e9df0f2165db1cf24f2468589f1f2ad3ce4e4ecf922d2b31c95bbe1e3bd4531e5a6b) (k 8 15 0x2d50f2a28da1e42d0fa2a4f350bd3449f3be6b6b095cd4ef8599ea39bc85a1e8dac660a4c688ee959164fbb477adc3ed3e3ccfb87a161762ed9e62d14a9ccca9a5633cbb63857cd4bb1d57a275df0f13a62c9c638c7305df0b3c90f256568ea5d98a87a4e859e46618277c3d0b21e938c12b58e368ee2bcad305de32cc525ca12b57a792090f42ca3a56568ea5d98a4e8aaa569f1b4c72f4ef87a4e859e49f590bb4f9de2b4bb638ad5e9454ec7696f2743c778fb87a17590ef93a4a85a2f9124e87e0d0e6b)))))
(br 147
(k 7 12 0xa99a6578fac7344ef0ed63996779a634d4a34d5e17acb2fcef43ab46399e2c63ec8d3321d9631cab21ccb7da7c2a4b9abcb59a8af2d5f268853d5e5acd4a91565396ad165935294af4fcf969bcc4d4d1799970f)
(br 87
(br 157 (k 7 19 0x7b8c763c9dc3ad2aba7f2b46c8796a6383dc3d1bb985bc3d1b47cc51064321e5a98a5317e73b18a0c7d1ba995746e46cb057565495354ad437bd5d2d1437b8d1aca7b45918a0d163e8d93522d4f3b491a5ed18794326d7e9f97358d2365aec4e8ea7692526b0f679626298232d3f3e54326d6a1da92cd49aaa5493e57643c9b4957ef3) (br 172 (k 5 9 0x152f34acab98e29d95265792f6699de9ad74d1a2c8ca7aa6799df0f) (br 177 (k 6 13 0xad14e678cf8f9272ba2ab6d31452d50f5ee7ac1ace7bc8c27a7bd1646bb0a2c5da7431522d487a47457c85fd14b58bbcc659768b99f1b) (k 8 21 0xf9cabcc43ea63a53d69c6c2c4d32350c79a86919f42ede6779a663a46a51dec9831ccf92cada60b15ec5d1ce5656b4c8b56e2e22f2b4da1e34cf75d91f4d48fb4d0f6589f19658aa49a93e54c7c9ac3c3e57e97c5de64acad0b729da6459a27baec45bce8631f6f5954d5e43be56a396e51d762ecf979bdc596f677a873d91d143e53527c549f31f1f30f45de643d3d29ab29ee9ed16462ed473ce8632ccf27a7baecad2869e95b5743e37811414f636a193d918f954d17799535ccbb1f28ba1ef350c54d358bb4c28ef75d9de639a66593d58c8e8b7715b2d49ac3d1779a8651d531629eda57b55cb543e3621e5acf4b191854a92f350cc3cac69b26ada8617ed35d87cafde7171970f31ea6af255d4354d477b838b151f2a6a3de5439ec8e8b6d))))
(br 82
(br 167 (k 5 10 0x3baecc71172a5a677ac4639de68bdc15b173e4ef6998ea0cbc9a9dee919e878f733d7648d8f3b) (br 172 (k 6 11 0x2b4f32ec5f83ecf2bb638f39a8bb548ad77d145d827e5656b1c95aee8b2305db1c9f0b77daa4ed1e6d1a2c7c6396222ced29d333ed762c5e70f) (br 177 (k 6 10 0x549eebb1a2cf2dcfb04b60d7645a467db1c3dd76459f62eccf7985fc5c5fbe49f1ee9797e50b1cd1258fb10b5f98af30bf959e6d318887b1c5fad53345) (br 182 (k 7 14 0x31e85b3cef2b4c72dc69a1c4b98e558cf4b57654ccf6989534722bf14d349263b8b5c8ac4958ee42a46878c78fbdce910f5b8cf2ad6a246ab42d8e0fa5493f76945634a9a096a2a792f75d85696e5dbdc6398a5da572231cfb2ef062ba9996a68c2c7998a5b9df0f46d7e2dcef2fd6227c9d3bdd33b) (br 187 (k 6 9 0x31d574ccae8c74cd7679c3d1b07b9f6f945d762c4b73bd52176f7216bf2572f6392b17f1751d2347da745) (br 192 (k 6 11 0x1f5435d96ef7254859de8dafcb11a6aba82282cf29cb734cef5884f90a5abccd342d7e1f277c954313f1f7bd14e9) (br 197 (k 5 9 0x2acb705a8b69350dee79aec2c4cf3dd765b89f214b5156d15f9de2569fa55173e4ef2a5a745) (k 8 19 0xb72928faecc70c7959e65d8c77d95a46b4c3c9a62edee5f8a927d62748fb3cca4a3e968febb1167798ed32d75217687cbcf71a6b113e77ba4bf2f849aecfa1fc5f9772b5fc9f3cd0f0c2bf9f6a9d5468ab43cda624d2d47d765aea45d9f7b6731a61a79f42d7e5945da1e63e7e5e47caaa86abb3ac7a5ab2a3f9f7b8bb0e63fb3cb727cef74f1c5b98e878775d8ad3cd0f0b12a73a6255d9a8febb15f54e5e589ee74f1ce6371a64590a5a89f5d98e2a6abb4c99aecb51ee749535f963c718e7997e5d9f4e64b17e11693256775d8932848569a1c5897e2ecad4ae1616349928f7524e991a6c8798a8d843deefb42d6e55850da24a90af342cab16e4da36b55f92f3a44f9522d5259a9799fbdc3ccb57ca564fafc48d4395b3d76092d047bb9b06bb282c18d66326d5350d3317695c2c3dd7687c8cc1bed8f3b))))))))
(k 7 13 0x31d2b3bc79a57350bf5ab0e29932999f69316a7dadcc1a564ac7ba28ef999352a4efabc944fa9e47895aecc52f59e7d9565b9960b5aba6696aa2bb13eaf99f6319eafcad8e77c8c3bcb7aa99e2fd3f5d95b1b)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x801004400000000000000000000000000, 0x111511c4009000000000000000000000000000) :=
(br 146
(br 164
(br 162 (k 7 13 0x52cf72c47be24b3a969e8e149d3d9dabef3063adc9b10e6bc9d2b57e76ed27a3b53d9dbe463c79a9ca89629eb4cc69628fa7a91153a8a7b2bca8c129caf1e6d34aefa0bb3ccfb538bcdad8f48a577f16b63d229591c2de7a58aa2afb8cbc4bc9e96c77de458e96fa2f260cf4b5ac2afcbcf7ca8adac647e76af8fef72c656ef276d2f132316216757f2b4b4bcbf2c63e163892fd2f59d5f76ab717) (br 112 (k 7 15 0x31aa8abb3d2fcb190e3e4c72d5519e8d35f94b4ee5f1f296a88aecf51743a8e49d4f9797ea705bd2cb531cd6439279797ecf15a95a4ea78b78d8b72fcad6983aaddf634de6f709105e4388a6d294552d48daafa55455251d5527c4fd466a58d3b95a2e46d234cddeb1) (br 117 (k 6 11 0x3cc2a5272dd3576a3ea8a1c4e9a648a3e4d5173ce96790999f777528fa489513bd4f1af2a9d8ed93cbc13b2fca92748b0213ba913b819a9db3d) (br 147 (k 7 12 0x13b5052f3cc3e5ae95935799a46b9e67c8c131dda274b15fcd73ce6a7d1866b9f67985498eed9d9f218254bb4f9a0955186d727af39ae04619a64ccb19595a30de6a51629789ead46d27433d3a54e64e88d358e943dd3352cb1aa9ae9ee04b2a7af39a91f2c54a91) (br 157 (k 8 19 0x2046d1e706a0aa499adc56d3d33c2d45ced3ef063d93fa0a6c5b897278723da560fb3b4b56b9062d54d5de0c654ad36690a0aa4b726f0252d1bc6935b48d71db692aa1c5485a5b82d8927de0c7b5052b4d8b70ef3ef063da569b3494b46d8d5a50f952f64cd6952e6a469de7d0b14f5524cd4b9a8c793b5f4ccb5a477b3bc4e8b6a5cd5369104898ea9236f65b8a7bdd477794b9aabc183335751b9e876cfe5ec31da56cbce056a1e8b5244bc8b1c08f648ccd3a1db4b46d33c693319e7ccbc872febaa5) (k 8 16 0x29a638f26a5f2799db3d2945b91ebf1ee2a27d4bcf7ce8c7478a0a6b811eea39e7951daa5b393534cc78f8a8cbc9aacf3d61d3c58a5a8d9824d4f94bd174e88a2db1e5ecab9335a6eed2cd522a882c4ed9aaa246ea4fa1e6b10c79790e5f92d545637752854a477b2ae9fd7c4ce9eb71232474f548fb51ca8c7c8c2fe6b3326b4745c40cf346d3359d623cd3346dee4d57b546964d5519ed3f0254c529174dd7cafa2e799da9e8f3bdaa46556591a8f5127e99adec6d7))))))
(br 124
(br 180
(k 8 18 0x1a4d15e44989d9a8cb76a843dca72eced4cd3d1af35b2b3a1d45d23481314c6a7a76aa4499359da74b5348b526a76a445ba90714e9025496a1ee5d975914f5333b49d9873548ef43891a5496a4f4389a26927a4ea267ba8522550d228449054a74b51d6c244d42689a44a26a6916893d2c3be76a7a4ef71da99c4cbf488a0a6a91154ba2cb3b24e5967735c8e04245dabe9265b8aa276f729e93bb49fd97239502697461096f204aa928444d525d7684fa848115e3b62643aa58a32d034ee7b450cf5aa667698a7d)
(br 160
(k 8 15 0x68e04899ae9da4e910c2449da62d141c49a3091262b842b5c23870296a8a590aacca34a70910f71a1f4da15270e356a314aa1da554d444b14a934702344555eea3a24391841c489204a9adade7068ec524eeda29715965a411a20e54719eef226d349cc0aab354897d4b4aa2fd2f33c5abdca7315c21c59d224a5a26a9344912668a252be69a6a16ea51a240ad4a97b8e14ed278f85baa4ad768189c481224a90943d1542a9c26d6297437b6563434cefb2b1ab8cb5221238d6f5c33d)
(br 188
(k 8 16 0x11751c8d1e65d0c75497e17e4e9777b57cbd9f667e0d362958a77cec629de3dcbb29c54b14ed0944ccf68aaf054aecbfbd8a50ab8114240952abd147d628912947d6049eddcbfaf96ed718a3ed9e27b3f8f86b23f2f9985fa66f334dee2fcf753636e10c53b57ea2a662ee77a44e15167ac32b6b784fd1bc7b66b5cecb748dee5954d7685acfe8e51c91a764ed232ebdc48bb68a9785bd35651df3b51e66152912ae9d933453867b13)
(br 192 (k 7 10 0x12d514af8ef1c2779dccf65676f7145449a2bf2763b4bb258a92446a3b93bcac4c9bac64e8a2d1ced438a2d1d333c852ced451965db5ce11ae6996f277b84cb5c62d14818d59533d275f9473b5452aaa3a773349e2761) (br 196 (k 5 9 0x14d5555d2772d14789d14b9a765cd3b44e8a5cd3ba593b93889d160649ecb61) (br 200 (k 6 9 0x9da7f5d277651c276d353d2772d0edbd91349eae3f96a4f4a71575098e46b15c227693bdd473b54a27b5731cb7e972b61) (br 204 (k 5 9 0xa527b9527e99a5ee127ba9344295956b9956f499a947d89935a78893156570a4f61) (br 208 (k 6 12 0xa3a667697e57dee9ed14c328a96aae99b5ca2a3699a7b1326f4f133898999e425a79a59392311a4c96acb2475722e5ac0e8b61) (br 212 (k 6 13 0x13d5746ba2693927be8b52098f2677d7094b8d69545152529459eb5adcb620c4bf44f4b951334df1b65055e76f744d2faeb924bf6244cf74cceda284ed52449224cd167a4ec9ed165b71) (br 216 (k 6 12 0x45c4f55370b2aa2a4ca2a7acadf44cd1b70a8ab728aed1334dd3baea5aa2a94d11332664e9db3b528f729ccf12ec5708551b72aa293b49c46afa62b85459e8c5594b55144b61) (k 8 19 0x2271a2273a4df5b5d5544f49eacb8d99a369fbb2e127a8de546354d50b2ba532b2d1424c952708b9a5a8729f8f4df9a7545088b3dcab0a224ed08d50b174b4531ad28c518a76a5ba56168a515a54b72a59344be8c23a93a9eb7ac292711a9e8839513758e96998f793a94a593b9395759666e1c68ad9da234999ee54b9a6ee6abe4f72b716168a0839512f3dcbf62d1462b874b6107bd171a1a56568aa1629455752d9e9da57470b2ba532abe8edd2d15123bda3d113b57d479e9334f4c5aae2c797b3abf8d27b85a28314ed50d1555d28a5969a3c91275972a49dc25287f2654d6168a4dd4d1874de673d13b2667a0f21e8da3e94a54e358a30aa176d16e21c36108d62d15356774a2949ed165bc1185a2b5ad2aca126b0afb5d725a50a1264b57ba6654d3b6167b452bab0a8a96a96e3b9)))))))))))
(br 180
(br 62 (k 4 7 0x13e76a2e408690d33b9a848cd512b1) (br 52 (k 7 13 0x57481266a934499d4c65ae64f4cf4ccf7818a2aa4d357e563dda2245734addf2f2564adde595a22a4d124de73b14e5b942204451b44de14a9818beacb2f4ed4d68bb42d5e65b895cecef4d8819de79cec3b53d9dddc79e055e4f4bf4bd8626693aa679aa421e7679987036b89e9da871de6a60693cbdd73526a1529a96eeb3ccbf35dda3bd9f17) (br 42 (k 8 18 0x13d269c49e8c42e8e24f55127595315428115150b5268dc440e240ab3a4d42244d0218ac464462509622e258ae72f535414eced45e8a1a2f345c93a1f35c097145ced1d650a4f356841755268a6b4126ab148a248193d9d996508a9574d13b458913351db17c09354f77a45ced152c2ac43ad9d3ed137111335d4844aa4ad2c4a1ca86427771685412c45d44a2e768499daa94d4a1488548ea508c2388625d09d5488a50b0ab1ca8a45090231249ae665942a9a285e489ce942a9ca8e49a840cbd4d6254127b3b45c75a266b95eed27675cd552491133acb745cedb8a6a1da8bdc53549f421c8f740962042254f4390ed489124eac55259) (k 8 19 0x16b20493b2cbd895054d1273b45c63962ed1ae579862066891a5a98f65939d735282c48b29b5a52d6e2595a2ae8b2c9cc33ae6a89352409db9d0eaa11121518195eb9cbee2afb122269a226824f55b9d891225da8bd1406371a2b1a4eb3228b912c5339529a8b89e86a4e90236812995633545c36bb42766aaea25223b535248d10c33ad333545cb3810a71edda44e66ad92f2c591a88579db2f9e836bb4c529a0bb3d3166a8b86d315db8105d58912629db9d28522a9))))
(br 188
(br 84 (k 7 14 0x31232cb4a153499aae6265aa5655811aec48ca9d9d6551de8bb842c72a4c9471fc99c4d1429aaea7b3b58d133ad222d435ccfa6cb496b6275d555d5293f31cf345dc21fc79a7699c4d2f4f4899629ea668b7118e3bc65c4d221de91579896b8917593b11b133ad4a3dd3f27b812978d708c740cd338489e24efa2d041e5814f5d64fdc214f2f4f68b51) (br 60 (k 6 15 0x40bad63514e16e5895746d06291aa89de3febc992a277d5c79b4e8a1df2d674a14887bb1cef45dc218b0318e7716ca128aa88c75098957d513be5a4552dc44ed8e819de3162e4bcc73bce145cdb61) (k 8 18 0x3e926528e10c7509133ad3d5154d6965a55176253051371342709329e87788940cef22cbc97d1cf316e5f90e89c5ee21c32f3cea35d145246e23e8ad7082522e77e645da09033bd6228e49a4676a4477a2ee114e3bd627d4c85a95a2eb1c265414daa26998b0327696a06ef0c8315c22513270aa3ad174526d1d6a6a8a654538f74514e5095ae117645962a52d6e2664a53ae8226c8bb84ef0bf639df51505328105522ee1514da04a451b52d4f6ba154e13ad45a88128ba40e6585a08e4d6912ae92444ceb38445dc2778fa994f45dccb0a514a29223ec4c4f513a29223ebac8b98ee11a63bcc745dc2ca91740e8a3ea66e259)))
(br 84 (br 196 (k 8 16 0x28f3f49cb54b46293a15ac6e054d44981d48416889da4f81514e1128c53b4bb4b2769389d0a5ae70bdc6290376c4c6047f2d512c6a5a44d1fa28912d58d5175214ac4b38ba9a90e1d66b9c29dd2c4ee8a87ac68e52d8d51d8316eb1768c0ae681d2eb60cb54d63471035d96eed898d726b3b1db1349ce17bd8440d2b4ee8a969a56352dc185acfd2db38c51766896eed89896d053b27735385ef7114748e9e35ec62474f58d4a16a63cd64e47d9528e16a871e5e7817594170a8b51) (br 220 (k 6 10 0x2ba52a5aa2dc49ea5ac1ac3911333dd35529c39922e4f66a5353dcce0427a4122e9aea702b8ac2303a970a8b411ae939d6b39624bd232e2d4cd4635134170893bdcb1529415c68b51) (br 160 (k 7 13 0x2ae3698e5a9d668e0462a7a91071585ae75a4e899daa511f32d12b0b84a3a3e4d58a616a2604a54e91f2e8991fc9d1b48da4ea5a454558877d14e11de9ab0b4b26a77a075149cb8cb65e35d3b49c77b85ee2a6c52968dd1ced8985c66a77e04c0a44e19eea463e060e1c6d8555546565152db892f44e2e3ad279a8939d7810c5c0b3a9124e89a9447d12a8b8733c9) (k 8 15 0x691333b53d348eb53d27c688770869386bad2df449e5668923778691560640e2e1a499a2b4b9526625aed266ae98b357b92d58c1171e43ac6c59789da9e99cd48fd15624b4ef384ed4d67b710b193d4ca4f8d3855dbe93d515a5ca9776954f575279a84be8e8f9da9ed1462a7b5d27b2db8e44ca8939a444d2796a969a352692966a44ced1daf74d52f26b3db88509968947dc399117be8f7575474cd3d9a93527699a6eb1a5aaebdc3bc4d3db892345ca79d73538489ace9edc733810588cb3531d63c0995a783ce6acae064e155d62e34f25eeb49d4a0d33cdef3548c65a3f2f09ec7ccb2be6a959decaea5c214e76cbccacf68b51)))) (br 160 (k 7 14 0x9a9a22518438aa244b849acf47d294302a2b45351293558945634eb1de65a5a8f89f31d0345ee26d17120962810ef488ba52b44939d73544e244884a9e8fa52935c48e4265a29ab0a491de938f79a88744cf7225c29e8fa59) (br 168 (k 6 12 0x79a6a76e45ad11250b84ae9f53d145a9a8e1f4b10c793a24eb9a935769c21aef72c6478907b8d65fa94e14ca8a3929a3dcb1919da3dcb19a9247094d18723384ed18675cd71279) (k 8 17 0xa7ae7351dabe8eb9a89ecd64fa91ded2f44b8a47950bf9a9a2b89daa51ee32e668fb84449da4e9f412748def35b09da9ee0450b526896556d130fa70a6af726ab13b6c225b5d24ed117e58cd4a2a361d703345e644e2e3adda2bb3b3ae6b714488198e77a6a897049aa844b5ad7048be64dac2aba9ad843224670bdcbb3b5352c4a2a3627c69c0cd17991359e2e7693f5766b711483ea8a6d28ad1575351c8a3eb462d7493b449fa4eaecd450962226b3c5ced27675cd51371147d69279aaba26a639de89b88670245c6d2baccc0c22bbd8524ed127eaea4f350a6c0cd17998359d138b875a255d9adc4d22487bd7499132264ad36abb7108931d1b9d98675a9693cd4d1204f389))))))))
(br 150
(br 137
(br 172 (k 7 15 0x1330eb0b256818c140d52ed0b2d04c36296252d3717e63b456b1bc63b0c998590b505237b85b952d11865fcac9d9530376dfc7b877b0c5d93ad18590b998d17692c58a5e1795d96ed118e69976c3858a930c5d9d6579865bb452b186549d703769dc9192342e564bd8e4ed4148dde1de85b07330c785b0ced3cd4f9f8cb9a677cbd4135e073d14d2a4d176856a56d1858d179a4727) (k 8 16 0x1e6bb30454aca24ea92f69b990b0ea4769de77655275b476cf553411da22e61abb0b2ed650c154bb6c3891656052762ade48d4f7ba66e914aa28bd344a5b28a2c2ca5c48d11aea976a7a1853d27e8bdfce92658d103d0ad691a7a76d8c81b5cf3a0de4a69da6a5816574ab685b926aead64cc2cf7112edc485e95e509a2284d144a449ea9a4486d14858c2d413ceda556542c4a1408c13697a3bda25b7a24bd0b3ccff4518a5885fc8522a2461656667b879245da68a94244b1449a514142ec6aba9b452a90b3cedaca96485926409da52a66f21ee76881bb46b7f1627b8bb2dcc1769dc97ad69da8276cf55371))
(br 147
(br 164 (k 7 12 0x3e5414d52f18da0a9e7d9a2f72b29789d9a9635b0b1919f235d559ad445658f91aee79abe18f233ce8256e5f3d47c50aceaa8cb2ddf6545a30b0fb52d232af634f8cf30d439592330dae162cb344c3305e6ed) (br 176 (k 7 14 0x7ba83352dc22ca8a666a1a2a52669aa0e6448f62a08d74ad6567895b16b625f030a7b5a9ea09a2f326a54b4d237b9239e9353cd8730cb2b4617591033cd237b8cfb29353cea227eb3dacfb30e17890d33edeeadaa25667ae9) (br 160 (k 7 13 0x545457cb328934447cf768d64389a21e71f7cb136d1755154d23f6d7cb13c108fdb5f2c487176449aced44d4d1656b2c6a8ac091f316dba92a27ba3ee918f666b2748b589a47aaf8f59d997c9632b5de2ea913ae573d) (br 124 (k 7 17 0x91a776d13a42d2b76863a84eaa887d891a7f4476f643987e53ec4769f66b9648f9afad17b63d8760d7fcaea45ad875ff2ba1071d8b42d4d947989d6be667a27a4eea4619c4d1b6d649594ab689eb0c859a6bf2c6569aec72deb3910a10f7b3a9e8fe46b23dca733da9276db8918ea290b1aeed47c1da911572220bb23cda3b5ac93bb6b5381) (k 8 20 0x5556d352b6aa4619da3ec99544d34dc811b497a76459f676aa45569b9981833e5e9dada91c0d7a2b72f4ed0b9f93b3322fdda7d9870b958c320691986d71510cfb990261e469e9bbccb59f63ec9dbacac29e61b14fb42d1f798c36ba5635d2b4e9636d29e18e75bb54f3ee061037b3ade633d0b265861f69131cf369d566a25e9ab0d4f7783de562b69f9d09f769ef670cb2ddda3f9eefb47c679033ccc3769033ccc33ad3b5514e7baa36d68d641d69913d79a468b26a9fa9cfb18ac3acba44d555a2830eab352a54a1ee588f335ea335060bccb730e6aed1ef3b33254a6b0b48eb3893324d4efc493b59c9f98f0b48cb39a15cd1f5beab353bca69dfcd079d3d672e69dd54d79aa1691ed41e73b48e063b67e4dd67554d79a9df9d1de9fa173dac9d381)))))
(br 143 (k 8 16 0x14b46d4334c2869d2868758d9e34cc550e7acaa44315356596e4f5a67b9fcc7171624a896335a4a8222e6998f71524d1bc879ac8c74c89f20cf3548a49d3a55043cd525b9a6a1de497a2f631c55e22ebb2dccf1e68babd0e4f5891a250965d4b3a9ed6468ae2b6a8685de4e91129a9629ed24bcd05234524699a86629625f99e5b89a96e67ccc5798f2365860cd52b0ee67aa45497e67be5177985f98263d045f98263a64799f291ccd17819358d83e6826124695a5e99c5d76d727e9592a4f9a22ecc7282cc9d2a4d44819a263a934318e47b4c63b165e768f31e6698bd7d86a3bd24992a2a48d248ba43b9e6afd666a2837f60d731845794ad30ed2c69274cd4c58b8274b18baba379a276d245ede4792655118e68d6616eb) (br 141 (k 7 12 0x9e9032f563233b4554bb679df175ec91d5c9eb0c4d94a6184db3cef32c3bd222dabcc3b88af296a25b53d53e833b2e274aa253499cd48ba49412b699d262e2a323282a8a9335819171353a6837758ced95b5ca4932bc9354ad629e9d2eb) (br 139 (k 8 16 0x3159f0331cef176f30f334ee21c892689716e462d04b1549322c55f0b199dc4afbb535a485d97f474cc2fef30b17eed7c83b552c51a64593655ab65da5691a5ecf57d144bce9638fb5b97e778b8de541624f95d867aecbf3ecef4890e33cbf3bd5f3b0cf29c448d2c55f83454a5b8924cde54997941525d2c31034aca3c8cc35d8c1296bb2c666266bb022aa4955dc8c58d76fb30c54c0d9e2ed2318e5bbecf37692f664b29daa3e2416499aa6e3795058ad70b11b4d1bc885d2c76a54b10793ee9642e5e58de452cf258a5e59b8897a9658de6c22be77d1d613489abb4a5c2c97a97330ed4ad1c699ae5b9f6b1a492f2c5414c895ac33351c99d25d2eb) (br 117 (k 0 0 0x0) (br 145 (k 8 15 0x2c4ab344b72b43ddf64ae8662aec5d95a95b1c2ec95a6d9e778bb3ecab2b467abe77cad8e3bd355b9973b1435d98a1a6cf2ed6223c61344499764db3cab3bc56a56c732e76910d3a3949344f93bf1a2c7622c6ae638549322c9a37927af93129ad268a31c8f315571de95a9345b193d3bcd315a77e346793a68e7d5731c504d1819f295a6aa4d16b21ee40cab6799677a4477a6b4519e79997570c59595ac79dabc3b576a5876aee6a2ecc57b96726abfdee662bcf74f8af2ee562bccf15257b144995ec10cf535f6afaee061ab4f53299bdcc509555bb455aecc79763fa9efb63857d56f72742adda999f6bb2ddf2d705da16bd7c85d8bb33d5eab8cf2b45eaecd7638cf99d64f217685b3cfb4cc48ade5d9a63be665268b3d358c6912bb1a6a7a674728f450d1576b2449336335e5e29cc517a56aedd2c3) (k 5 10 0xfb4ef124c8fb516b2cc9f2a4a94554fb3146bac95928a99aa2f91f7499e85eb4d7ec3))))))))
(k 8 16 0x19657b5c2bcc35d93d4cc4bd33558ab62976f76b93b344b5384cb18ad77993d565896061e13a63b5cbb29e61a7b0fa8c8ca29da9e87bab3452d6a2a58c1bb49dcf5331ee9e97e57997590d0b136170585a29333ed9d346b35187cac4ee570b2067d8af40cbf3dcef3ec57b4e5613d6196a5fcad2240cbf31d232dc55a5e5bbec5596e52942c36b8d32aca72bc57b3cd114e0a653abd9e99a7ac31ee97ad5e60a529eb24ed7e9eb0cfb3ce1f2710e4ea462bd4914a63d45339d8af2945595ec525e81b1c79a0676afcb72edae40d3343d4929244d45c21aeab3ce4f1f17e5b94954656878e1525519d8bf618cf2fcd330e4f1b)))
private theorem closedC4 : ClosedState 0 238 (0x801004400000000000000000000000000, 0x11511c4009000000000000000000000000000) :=
  (br 148 closedC4_1 closedC4_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_1 : ClosedState 0 238 (0x80000001004001400000000000000000000000, 0x2109c6109420000000000000000000000000) :=
(br 142
(br 123 (k 7 15 0x14f1a6718b250c5c29cb5acb124c89cb8d3336cd38bc7cb9882539595cd557195a564992d65703169595394a5a98fc2453eb2cc89cd3c6126533136b5818a74acb190f1f84cf43172b849b73726f0f24ea2927948691e4a9266064dd3d878d328c9f2aca72bc81aec57936b784bec2cae329d4f4acd38b9354a53d8faa22ee1f1916911942d35554d6ca464b52a5630d) (k 8 17 0x4dcdc31c7f6196a68c4c539465d9b648d0e59d5550d5e52d5b285552473126250cdc45c8614a8f43b2891d6c91aec9ba26dbdc8b530d2750c4da963d97691a9c50d4e8713643b2a3bb1f5626c9328cc336cbb1867f296b58f65da46872264d662a1abf1ee30e344d435796eeb17645cd323cdb31e3e43d621424d94656b1ca79275a9a2af71855a4ee31364cb1254d0c63cad1f2ec4d67a95b0d4f030c72be3e15f1f2ecb77594e2eca74ae0687c24a288f976db34c8c8f24ca8a9a92ae3b285526939464a958c34879d65b9a6514e525484ad2869cab70b7a9a0686c3c4b53194c5d7617675add2799870abc972de3e43d1f27c4c95294abd621c23ba4e9babd1f45c5961ab7719594244da64a91364aa46bb2dd4efb))
(br 132 (br 118 (k 6 11 0xeab2b1cbb28e579769c89ec4e1e95b6c8191f4e5b657945594ad1d4a12a5765bbdc21e2e4793d4ad1f7b847ab48326d8e1422f1056ed318626ce12a55e26d8e26d6eeb) (br 109 (k 7 14 0xf724cba86930cafb287d5a9133dcef47e2a751423d2161d4972be2a7b926509640e64dade168b98e8f9268302dc550b63a3e455290f4757b8a1c556347d0b7787d8ee5b57cac2dcef1793fa32af8f92b0f4a11d5ef392524ae16435194adef0f034ca5424088f3e9521a4a92527d2283e946ef3dc9711aaf32834a3c6b20c47ecaa12047d3a8f7252972dc8c8c646abd2a1568d24ca9254af28e2abb) (k 8 17 0x11543c958934ac40e6ea1a56bb126a72adee25cf729d1f27df612e5f5024faec5dd1c26d776b7782ec3c20585be8bbb592d50e8eef40d863bcc3136c743dd651d2311e7dbdd2722695b1da618e7ba7c2849b255de20c95698757daec7d9a663d1ceb43d6f0b0c72acd348e1612ac7186ef2dd4e2ca42a9aa2b4ca72acaf3bcb77b90f2b23a8725b86540d9411e6f115234690f48d5a19503455d811a3eccd766398695bbc77a470b2564f9455dbde2ae110b2ee264d82849727cba8989b27d2abb1454ce2a94a3ed311325576b77798e878a1926bb42d331de8ca8695a3ed37b8c296b295945bc2d330bb4f98e57c7dd647d333de0717))) (br 112 (br 134 (k 7 14 0x8d27c5550a588fa53d2a590aa292ed0e461428e23e91a8a962691da2154d5052db2a8aaa842bb44d2a887b8cd38a881902ed1c6b14566aa92caa6915b09651c653ae2b0d1495454b0d5443e8a42aaabad36f2792ca2a92a9a9314d62b19) (k 8 16 0x1db134ac5188ba7f3150c8aa4f190431dda94392b2b538b536cc33b55ee312b147314e5352e6c1a6b15465c6c73ac3c8b25754da48a71f5525353d8c842a4ea2d24794665a10f3e9da53aa49ea1f198a83bd2e63a1e8125693a3e8798edb27e530b2564ae2e8fa7a21f355353d8ca464a616655354f57150426c82b08e216b3d2cd64a0ab3890a95da1f7926ea198550e572909b5a91f539594d5613ec662af72524fc52eaaaea7f29256aba77455062e0e3a2aaf174ce3e919494ad5553454d3b526aa4c549a29315269b29878a8a66aeca62642e7a17656aab1748caa90b1396bec4a8ed596722474f195390e6b22aabaa7aaea1e69566d25555210b552ab392a65a12343ca998d65694e66b03)) (br 133 (k 8 22 0x21ee310d71a9c348fa13548cb528c5d719f625db65bc3d2b27cad206bb9885da0731a78e3053906e33ee1e9593e5697731a284c5297196e6d9f70f2b49f93a6cbe872499da232949f6c60877791e4b9f69e4364e5952d454a7aca9dc672a1c6819f70f27c5952387a4e26535819f6a70a78793e959194555ac718e818762ee868bbbe62205154b48b9314d57187a64690ad4ae6286d2495a1a9eda4395de699266dca68ac321a988bb1d496a629f51ef25c5454c5471f52b3953235238943450db5dde47798e7d28a9396b319493d4b54d8cc4c43e8a3e88b90e4fbbcc743cb798831e3e5bd1d0f9a9491a4994a4411f65aeb) (br 118 (k 7 19 0xeb2bd2d0516aa9b2be2e4fa565197645da6619f68fc344c9454cd5194955969315061b1326224e9a9a73150c75bee2e95a3e4c6266553186c0c264a9a289b30d3ba4a7234e4fa73451d44e68b550aa524d2dead65249e6b0f0a926430e26a1d6529879a71521a8aa46819299da4ef7) (k 8 19 0x4adc626aa781cc4fb44c27cbba4c344352b879a7154642a65a87a1a9aa325e4c35152721e5890f6190f93c34eb2f258c4c53c0c969d65bbedc628a9cc4d194363e0d361a4e89c35033ae6624f0d7b8993dc49dc70f8ac5c7185b9deeb49cc1a9ea19d6af126be9591e50258b0df68a88fd1527898fb2bdef2918e778a15b94549c959770d1271744cbc893b8d2b44da21ec935aa2f0f047b8cbb98a5b0325a86bed5e098a4e671fc8f718674989744c7f2bd622bdee5147d4d5190af71cc44244d271c68acc47b0f10d466761ea9e98a272b071a2f0f40c87cf515638fe7792e58a0c43d1394a2a8c8e34551998ab5362ed2b48d1338d27226af22ac7256899c62269738cfe11ee35784c8de499425795ae34cc5794656c544a5c699a2a7563c3c87a1a71bec63c0d8624cb143cef2ddd6db))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_2 : ClosedState 0 238 (0x20000000001004001400000000000000000000000, 0x802109c6109420000000000000000000000000) :=
(br 123 (k 8 20 0x27e8fa6689a72a084993663a0669ccd2747cbb4ae1249d1f8ac5c3b63e9ba4e9ea7224f1786cec89869a6c176388be6396f457da4e59abc58cbcad7393968a55eab1322ab2c262f2922a8ca533522693887a76af49d09253138bc8c9ca569395916b270bb5795b458a893a6e91abc4ac8f57ced1f9494549e3227656a8b1524f1940d0d4d84a91a50ce49c9d4a2a7a76ae294a832b0a1a28ef51aee12db21a5b9332832b02bd157656ca61231c21c9394a46bb1769da66b789c2c958aa9c57912ba2a7f49181a2a8f852d4ed2ab658b90b919555163e8993d5355d25295d1493a5365849499a90b10f4ac7156d27a2c5ca2c8c2c62e87cd6321de59d1c26c7a56561464e293cac26ca72d86f4acef518c6a368abb12b26eb28cc3e2ae1) (br 135 (k 8 22 0x11d42c435624ac5ced0a361a9c30e2e76abc76a2eb722e76b1c1fc42d4e8710e93246bb28c858952ce2e9b8e823d0f1748ced1173b55353a6ca393859d4e87043c5d6b54d4d4d5233b6f7590878ea6a76a173d1233b6b29ed1c565398ea32b1175860a9a477b10d47aca96589191e52aa708752d4ebb28dc20f23490f1d09b8bc9c519525ab84284992b4f22aaa143b0d8e0a5a7b7b0a4b161886afc7422cbb8ed1c4a9624749b428a32322aed57b8c15f6b56cc7a39da1c71d4c4af8ba7623ac74ece1858af598ed5d93b7dc0cb5a12272e326ca32b2bb4264628e2aa9d3561a7651c29d0e45946c34edc248d5314ec34edda85853a26599371d42ced5bbac1595254761c5539149565873191a76848579592c58670c55390794eeb24acc5098b94d4c4b13953d4d470c5616ef) (br 119 (k 8 17 0x91c5434d2794a8e58a2b1722a4ca9eb4872ae295d165212e4557695ca5c29d861cad4727a959864aaee622f256cb4a29cb294c6261332d4a5d70b12b5da8e2cb2970a7625a9da8a2b67aa0c7d374cd3128e6257656c545151522b9b5d945b8ca4a39b72b85895c554d42c5092a51626bb29e2f0929e292a0ac6e62c491e36c247d23b88a4ac54f2c93345dc6584e3aa88baa5095d9359cc3413d506131f21258cae1703) (br 99 (k 7 13 0x11547d291d426c8f84bb48ea8e91a2ee312a6d8a784bac24d152b61275c4c0d3a3c75194dd177189aa4d178f917539272131f45ddb0323a8b86dc551d40c61c5dc6998a3c55294fcd630cab4fd17538a3c550345ddafb0db569ca8188738513a38eb474e52c670a3a75d1d4baf94728e7558ce5278eb44ce51d7473f8db21d8352d131fe2e1c71d66d633ed2b39444d0921d5a8f9f871a331d4acad3963f0b) (k 8 18 0xfb0e5475f6e327638e3a76c0c2bd2b20d76769154cced86909898589da0b7671d48b06f4fe52a0a3a495dabc2bd76a3b0df64fca7a7edb858af2ce064cc7f699c717226518bb2c513758a32d4eb2ccbb8182d68e439d71d3b4919c276c35157192e85c7c2c62e51861c5cbb7da128587691d4c62e57b8e068f8ed4a52324655a0610ebb2ae171f75a9c2ee12939c25793608fb6d7709898b344c51a271f4dc9b8591f12b1742dc61331d39472c9d4f51c898a5a26bb57c5df638c3fa8f0b49dd6b7)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_3 : ClosedState 0 238 (0x8000000000001004001400000000000000000000000, 0x200802109c6109420000000000000000000000000) :=
(br 142
(br 123 (k 8 19 0x499c24a94645d0d4dc4d23136fb15687a6ea5abe9196e85b2a42d3b2dd13a789ca7f1342d3b13689cae2e4e4692a486a7361a089baa4797daec4da461cc5ba8f1348c54ad29cd85195dabc43e2ecaa9ea09f629f0b43d174351f44d233ed6eb32064ae160a1298d63ba4d0389853697134cd3728d0357c40c8d361dcad142868fa3595a40a6c56c7c50a9d562dc47a6df6c707d27b09ba92930a45a289ec2539465952c5454a4aa4fd510e44dcf46111f29428951f423e1234dd4ea10aa911f5a5658bca6aa5053342c95a3f179ab4c40d0b43c77a790f4cd661c254adb091671742e562671740d150b22094222c263e43ca09523cc566e11a509a45075250ac3091e45792658aa5f62c61adb) (k 8 18 0x5667b4f4c5130aaa6b3d5390f58a572710e58a27170aaa630f5395e44e2e1e453aa576fb15e4dadc51d175388744ca78f855c7d2b85854936a723f0b7d8fec7256ac92b40e7a4251744e6634455d4455cf44d2124c984919ac849d63e43d1744e5243cc724e87cdc5998f1f435138588faceada263ead6619f70f4dd1708744c9587a1aaf2dd766a45998687965612bd62eb0fb47a9e9f95b27a8593658d3c5491f1343498bee1e2ed1542c4793685a1e6e43e4e28e3e0d12d63e7f12e4a952bb22e932c48abed0d4255e0d70b23e859fc86aed6e24c7f1f69593656ac30b63b6c47d625d9262c4934f817e171748d093f90e9b9171ae4e478439d70b434fb2ec935b8898d647d1e7dc2c85a4d8ed3))
(br 133 (br 132 (k 7 16 0x3bca71ee699867787b9d6b723e8abb523bfa7c8f894bdd4953c96bbd1f4fdc489a3e939a2b08594e1bca92526831f454f74ed279e91f8cd1c0c26d2344099494942551ee85a287ba16ea2829edd4ea1d53d4a52a28eef49d173dced8aab45f57523eed5c561a2a321db454569257d3f3bd1f23eed9e8c7ab69ed146dae31594cac51656a3a6e9da2e91ad2b2a4ea69274ae7a8c88f8c395d148fd96530f) (br 140 (k 7 13 0xef38c1e45d0fa20a8ca2ac5de719a623c7d638b18bb0c9ea2e2dcc338cd331d3717958ce554e8a99a5b1794895a769fd15374b561c48264c338d1a51aa745a6c4c1f440b0cab2cd47175de43dc645d332d5ee639a6e1) (k 8 16 0x11789a4e70d14768729ea14e50ed939d6a2ada1a545215c3491415856dc4a644dd1f4f68a44d2754a925c6db792f2ae834a770f4ace19e8c318670d3d5b21f3d1c32b1d65bc7c30d174f57630d6d58d3d56ae23be571349e8a1d6939c33d1d643dc33747eca27b132277952489c9c77b0c0f7bcd14415c55189a5a7d72ca4a495222e69d3d3b27a8fc9ceb51653352c2688d4c4c6dc9c3eb855244c791f58121ee1266f212e2edee5b98e93c4c939c3371c32b9489ea56e33ec879c68b93e26b4f515de63b0e93150e3538209a2eb44ce126d3e0e1779ee9fb885398e5b93eeb0a975d153b2d2a493ee144e8e534e128a8aa6aa91c28ad25695d9895a6570d))) (br 118 (k 8 17 0x5162e5bc248ba7e9ba3e5bb6cbb31cc323e9395e5b86d9630d8b9092bd372dd2789bac9ca565db8c26d5e26c930ee4dd36af0fe38acc89a3db62cd3b44d6e44d2b25620652eb5d847b6d864a52351cc32569e94658a9c9ea268f24e6da2648c9357c35c70f045d29a28eacab0ab2b4ca92de12257174d45bc3c36cb395a9e8fc55c24ed23578a2ca4b72bd0d45413ea0d56529ea1abb89bdc5da5644cc38a915a091744e629e8bb44e5afb2d24ca829c90d44cac9b689c5e62256c2cf4b0d0531137654e61303) (br 109 (k 8 21 0xa3cd41a28f0756f9189b21e2ee31c6934f491c7c1f51730d7649d1311ec321c5a8572d6caa988f61abdc611ec32d51725d265953d11f7927aa6aaa7296b4912a4992e4158ca4c39a25658613144f12a9a8ad12f6c326a3896eb5596524a4a970a8e26b374c53d56d2b9d92b5251f2de4627731252a4cae2f15262256e324cb147f1215f172c42c68eaaa1e99bc875d1c8bc3cbba4ad25b5319cc34aca9216f1547c63c5d0f7192d5891747d26fb29e4ae2e9e93da2a769194f8f9291559ba569ecec26d5294b862a4ad3b86bdc45d3748e6293a3e38d8e7bc0c45d65948419fd2b16594c3c9e9d63e47d3d23f291535dd5ba2aeac2a1b2b7b84f4ea499ef471ee77cae2b09) (br 112 (k 8 20 0x14e71bbe6a93c644666b1f15598a6b1748c8fa4e38e2e28d8e69a0626ab1254a377a270d04993e9d96b5145d4747cc1ca4b775a26226ef618c38183ca26c31874726a29e1b232ce5a95a5891a4a926255367787961c5dc70f28aa0a7a1631744e5afb2669ea76594d3948ff09091c7ca2aaaa4b532b8ba7a1413891710752bcd554d4f6260fb3512323f2ba2aca5957727e6b1743cc2a7b138c830d15655353d4a612f722e4ac505175d96ea3c8c91a265bcedee86a1e22ebb2768bcac61a468bc3c878d295b128cc35c715) (k 8 16 0x40c4d53971a0684c3c4c92d58959534f2898aca9a7944e6222a9504da9cbb0f29f7595eb118e69a1ca0afb138682571961a62e315998bec71bae1e4d438d1f4392a89cc60629d15849234ed3946499a7e9da4695a070929a869394cc163459cd3633137bc5c2ce58a26e3879a6256aca62eb59cacb8c14f13f79c4962a9a8291d14a7af272d34b50e527cb15068a3ed5626f714e8f8b395aca9896a8ac262f29))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_4 : ClosedState 0 238 (0x1000000001004001400000000000000000000000, 0x80200802109c6109420000000000000000000000000) :=
(br 134 (k 7 13 0xa296a4d127a296a615445068a5aaaa34ac469861214355d71a4a96a255621d69930cd12266198e6dad6a31d10f47e3a5daaa5148cac31d5883e8b23c8721283c8e4aa5a8b5d2c76a3350a2a82bea3a5566ba1308ced1484e15555f541bc85ad149db3a5ad35410b49aa9a696a51d58c5c87a7e7b8b128ca2b6cf7938b14d5475063e5d47595f450589ef891568aba96ba98b91747d27264b584a62ed) (br 132 (k 8 18 0x4a69a70de53d12389a3e13230c5c4c942db3851dc69a1535895c44291ae1bc85b58547c4aa13448fa2779024c293268d6652474e19ed148ea5a9e9d4a2a825e4a126652516da4a65a4a5198e929474ea4767a9508ba4687d1d455d94d635ee5155d8f8a7b5256b3ac6c7e3a154754749a48cf747ef249d039edd41c3796a59d5248be14c29948ba5291a3ad18fac210348dee6da148ea466da547b92653a663212b1798842a8a4ac7494b867b6511f40d2616eeb3bd4eb50eb4291743ceb56932384b722ed311f42b6e8a3acc331c75133035a91f4f6caed) (br 123 (k 7 15 0x4d2c68a3a92a72acb1701c625b289a2f20ca54792355d62563458bb8470a8b3526628f034ee9ea08a7c0e329b872a8a58a65414ce2638c2c6e6b32e6bfc7c71d84a2a334f10aa296272c4e2f1d3b41351f5a98bcadc291a6e9e8595356a62ee18fa768ea4e069aecad27d1fa29ca8ec5d230d213e9ea3a952b46514b862729) (br 137 (k 6 11 0x5bd154d6dca5190952d5452ddb6639d71d3841329998658b6e53551314b62ea097518e95232b53963b03) (k 8 17 0xb296a69a82ed4d442a3e9592a1274dd86a747cbb3b66272a6b2336c16ac338495d16464f44d4aa1692ba2a3e5884d95ee32ecb134b6c42a8a9abb41f48f3bc4fc7ce24dd1fbcb86530f09b545277198ec78a8a6a9396e589c299b6cc78f870a4edb31cb79b84a9c65ab6e620af27cdb8fdacc34f42dd3d9f9b73175899c3c1676ba39564f8af49db6385272adc669c7c71936c758431ca727cd38fd3c5392a2a83eb848d3a8e34f49b5a9cb3181c74177456da0621e8fac42ce1e8fd966a1630f47cb705db6e1ec314e3fb1c10e3dd1cdb2d6c34ce1e939034ccc78f96ee334e3a31e47190c35354538656b2875987555366e4cc93b8e322cd534cce31c71953e3a4ccbcb8e6218e71c74d30db255c24689536ced939a73112d70abe469a73726671a3e2a8fa98c660717)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_5 : ClosedState 0 238 (0x1004001400000000000000000000000, 0x80210802109c6109420000000000000000000000000) :=
(br 181
(br 143 (k 0 0 0x0) (br 166 (br 132 (k 7 13 0x1b7331fceb232a4c3cbc9275052d76a7a42d3d3dced3a9275051d4f5312a8754f4bb32dd49e91a54932768f727d1d43d0a28e4663a87a1499136a9128853448a508fb4f5193bca13ad949da5a3dccea5b0bbc891a5b0b51d33266f7c690b51c6b24c854cc91a32f7b28778d17bd3d134c65221f1343463cc5db450751ae163fa5226c7d2cdee43ddab5) (br 134 (k 6 13 0x4c45c68acaaeab2aaa42d23262aac5c7d4cde45550aa2a6a45ccadcaa493a2e5191d7b9b769179474b5695916656248c65a890a246939ef450f47ba16ca9ac644cd318ba3349) (br 123 (k 7 21 0x4dc9fa6f592a495ac243d33aaa6f692ce21445195a51d4e52d4e21596d50a228ca3a9ca5a9c65643e6e59585735b5a7871515652d6da51d2b4cd2745eaa4dd2748d1744ef268a93290eaac91394a933d12b43c9f5a893c5c87c74e123a70c2d73a293d49ce1b2c6481a7693a1735) (k 8 17 0x3adde9ba9e5bca453d591432b0b76dcc42c5b638616ef29298bae530f26287a5677c9c4c5de5ba4e29e58bbce34ae1f234b4505699ba9ea392b93893cdf325646d9d73187c742b68f26d2b1794c54e47b8e1e26e9fa7a9aa630b2172b4edde919a693c646d98e919d6718db3ac4adb71d2c52726e77a4f4b85c5c5b97949d47639de3be320c73e91e55543291c7311c71987c4c45d2798a56a091d4fe7a9a92b968e326b0f49e324d5135052326275c2ddf03226348edac85d0f6a99c649b6cb10b76dacea59630b48d1710f7692658c4e5221eb3b06aeca51748e92227295a54940e829e85898f1342d4996854d6728e1e8b893899629eca456e2e87aa29ea4f5921e8bda63afb)))) (k 8 16 0x29e95c7495c35093acfb44d15216919d684a1b3f11d8aa128c8af9fc72a3d3f0ea5da7e72adc63a7c75a9e17370e123b0d6d90d7195e12db3a966dc353775a260af465664d8af95b6d132629ba26eb848a738c71c4e064547095edb52c8aac485c4df7170f28c88f18e9f2123c9d45ba9e6145e163acfe1f69f23caf58923465151f70b45cb71f651e1aeb53c9c28b334ed3149e2e9192b0998aa6295a321db0c4de3291a5652e2ee12469aa7aeb85854c362622f15435f644d2342e061771711598ada5c68a455459eacb0b84bbc48d2b4cd375663a4744de3a9dd65795a68a2d2455531da0872903acad31d9ea924f5134545c68ab2ab2596832345c36e7b270b528f15959539bc76122b2cca93152d2a4c2d039a8a2abb1728a49ea31d16570a8a859458ecd63213f272830924f132a2c689a4d6ca58c7484aee1af7)))
(br 186
(br 166 (k 8 20 0x145769c26da16b288559555a490fa8c9c5d96aa4ae3234ac1c70f1770d40e4670881a26e38b9173854e3ac7d102c344ce12260cb27626caa2a566256a991a45e68a1f4aaa966451875154853c9c2548d2aed2617312934116912387d261b351c244c49c2d3254cf4aaada3ae7a86885142b54c9651ca99c48f23955226275263512c6b31d0a3a1f0b45ca7113a395a87bb64e1770d918a393e8795b0b1173aacabb4f66214268a833d5b50d8ec2444d2b768c221676c2498d6485a13493a909b29173b4e1476aa5668a113bca930b1de45ecabb38cb132a6b2d) (k 8 20 0x13d145a7a2f1d4344762a9e8cb2d2ca8e9333124e9faba031c558aaa66f1d38682061135331d9e91d45d039aa1a18d5549f4cd048aa2f1d0e4e198854c75350a97b9f71526aaac34d24f53543470cc4f3991455461a9688ad043913e999884edc3314b4f37912d505458ba6a1f71748c7dc9d378e8ed8986da26c728e2a16d95a4e9bc75454d5ef591314ac9e953274de3a4ad374c62e2631d5f5353b61b691278592313ea8ac7274b61a15963af651c9e2b49226769d642ced4c52d4552b2171353d8e1d579594a725aed4562e4f54f4dca4c8c91c550d44d1729ebdb4a54ada28b4f85cadee08f1858f0b5a4b51fc6d89f5a5a6f729e4e22a7bc5c96a56b2afb0b385df09))
(br 191
(br 166 (br 114 (k 6 13 0xc30d220c4d1722f59113bcd142d36128532c48f2286b236d521f6714f6531d2b3350938991d85a072d17731) (br 154 (k 6 12 0x1a5515313be530f4b436ce387a47191da99a071711987a4e8bbdc525da2d438632b8d1562a8c34a792d9393bb68b5576630b) (br 170 (k 5 12 0x694d2ad270ab30f45c5a5894a559879f68995981c744a56a4290fc6cc44756ad290b0d23b2d) (br 90 (k 7 16 0xe11a567566930f4ac68af31328b1721e21ee185c64898e18ccf54121e8ba328187524e1642cfe45d4e45d0376cc44ca320fba5a4c348b98e4fa1e3acdb31dda3bd7127cfe53891c3c7527def0907ba1e8bb8cdb30c3eb1e324f4d1465315165252d3f49d51516b24a61216645285331d) (br 162 (k 8 20 0xdb22e769268ec4c44d2b948db38e3245e630f11345d1d94894a5693acb178cbdc29eb89a2b09e6f2349522c5518cad30d13194ab2594822b455565da53c24849315645dbc8c2386a21f4611c41088a5d5648cc76522127d1c49976854345799490f474c33863298a5a4a52d4c5f61a4a18688d1a47d3dced8489494ea8c6476c24ad0e451171474faa9152b12b2849645d212588b26125298a32869e46910f948a784a1aa12a894bc952b4923386323dc8b9a32b0e2bcc4c3e8d7199491921f293b662969334a4f73b6126510d4250f7686da270d3edc6212875388eca4b2aa31926f09435ee85) (k 7 20 0x12916784e34506623ecf729e12750d284962452628c9198ea123d0348ca135d2321d54658cb445c44cef598d647ace711c28b90facd24d19491da0a7a4f51d4a61222e70e35514263249d514752b4661a424879698d54470a828c9198ea12db252a8a82a4a1a8ca12f72d33db29094748ca1289ca48cacf3d2127b9499498b59e7b652272dd29414f51d13db2c649ecc72a85)))))) (k 8 18 0x8abed030c381a2a84a1648d0b7d90b75a9c4751326e16868939369fc2dc649dd636ced42d477dadc8989329e0614f1d7d9370e144e8e3aac6569ca8f0eba3a6a9f23a96d7ca3a6a6da27270998aaca72a6b3f8591576b1c4c5f68a8eb5652a1d671d9d0e1f6bb1cb0b38ca2bb6261f6d33ac819f675a9c975890940cfb0ac7d99c7da26a7b1c2d8fe2a4ad63a3c84a1a7daddb71722a28f234ed3545c71a66db5c496a6b5514e9f1b69aaee1a09544d771729e1248e060e15f6662dd475198f151b69ed9496e14e5276a7a633585bbc4f64681a2644d034cd3d76893c5616257158b885c9d453866a2cb1742c70cd632424af869892dd3548c95a269ea6f592469a95e7293d6d96ea90d254da445ece4d61b1910d4dd1ec094526c263af7))
(br 196
(br 166 (br 142 (k 7 12 0x63a2675a7f0f42457d3f6393e31c9b3eceb5b9194c61f0b21a85a269fa6e36e1e59d138b90d5bb8c3ee2e95886bae1628e0628dc6a72ca21a7da26acc5d0fa29cabb2125154144d2b4dec24a5591e4a9389291d5658cb22f7) (br 139 (k 8 14 0xfb96a77451d5650ea98cd4e52b24fd5f1dc7f3bcaf6d8b33bce34392d43503589097b99c2b6bcd16529a8c68ea7d8c94564513868992a5ad20713645599883be8a5ac4c5db6d593de124a5350753ec6489c34768bb6dab3310bb898bb6dab27bc279e226ac9623ed31c6d14751096da967bd948c8e2858feb521a7bcd4e5c99ec4d63296a5244cb152cf76468a4d6b236d134b527226c8d166236cf784a3c8995e4193e4d5763de1ea28a2ca4a2cc475424b5c6929aa9cab7) (k 8 14 0x38c96ac4f71314ee329fa4e4653195893963451d48cd965a72c2c8692784d042c61a96861c2cf71d63335057a8c8f2f27da4c61aecb1879ee4d4e55951312758e2695d14a2a5689db4a2a6ab2cc61618d2b48fa2a630f22698c2e3253d134c53784ca44ad314dd2d21e7bc65094368aca92d4a46d93b7ba16ca0851c61e89ca458c65095a8a3a6ecc8c1c3ec6b4a4f294b50daab8493a2644e628490944e5a16a9ab025e68b0f42652ed))) (br 118 (k 5 9 0x96a12868db44d5998a569ac5c8ba2a84a1a51b1c4254995a6af7) (k 8 18 0x4352d4251945495898d1d5d52d498ca9e5952b9fa764c66e36e5a232b1cc49b9cb2d5b884d1d2b3964e4550d465ef0b216819ee8c861c2caf3de2b3521213eafc2ca745453d3d8e5556753ce344c3ee8eb3a9ebba169dcac95ab26dcdc8acd5ee1f715425372cb0d4664f1d2b22bcef6d8fba58bb1d4b14b4e3899ee1de71b6d671c677c2d0940cfb26af720645509ac8fb40e962bdb624e9fc35035893f4ed1d4d5efa71764352d588ef3acc78590b3ee2a3bdc649d357beecce206b11de6395edb2334b21671c4c8ca3a9da6af7176588c7858fb8a9c6425194753b4d5efbb0c7859357b8ef7189f3be2a1df0b1df1538c93a6af7d3f3c53db640cfb588fba5a264d5ef933d8819f6bb29c9a856b1db677c2c6d9f715113639dee3059b8e4ef7478395276da970b1b70d1d68a95e6dbec85c4c8ea329abdd6f17)))
(br 201
(br 166 (br 114 (k 6 11 0x44c89cf54528b795248bd64164a1ac9374aed254887a568ba26c29c6531d22f35089d16f2a4cb422ee329e1e898ef29e0731) (br 170 (k 6 11 0x1374adc25a6da98ca53b24e154852b2b50e250ca53187c752d058d64a98ea7676af23bd2b94a5b1326a95a3b0d) (br 154 (k 5 11 0x5a5a5516530f4b471887b0e1691c644653187c5c4f63296c0c87a468ba4e85a76f714958aa30d) (br 90 (k 7 13 0x2630d424f7232989d52918e5396e8b917425de3bf1a8321289a2e3de522c61a9f1372cb4944e522b284ada10ca67a4a51345e6244d1742d3b8c949265314661b0f22e42e32a0a7a98a1b2b5c436e163f8db104a37189b31cb3136db136b77b9190e4491a529265631d) (br 162 (k 8 18 0x4a569464958e14fd374ad0b4ee324ad1798c3d1d252bc91d87c4c8792345d1394a3a476b2476d2fb0779e68e87ae222e85d1d634ad0f4763254ad30d37294ad2b88ed24cba09abb29d293b6b30919d94a3233b29464ba2a319c89094ad294651dac8542570f6e51798a5a262db4ace14ec619c30b8ca3a4750b8988ba27294748ed65697d86e562792328d1a569284a98685195a16d5250aeced24ca78489494ad28ca12465094392b3ed694750d46476c25b621e85ca50d474949db0946626233293b551ac9195051d589547790b4250e12b94d2d193c885ca51d43485c65096d909ac887bb62685) (k 7 20 0x129119849d48ea3260d6798e340d2628cd7498a332d0c0a92bcb630f1ee3ec5d192570b949299ea8286a5a2530f5c6122333d18443ce28cca63a43c8cd2c948798e9db3d23a84b6c8ea1a8c94743d1984bdeca4352d424848d270a6365da9294650d425514b44a4ed6d9ee4767b65d29194748ca5a4f54998d972a85)))))) (k 8 17 0x42ce33ac38d371034cdc7133ed1e3f93744d3e425153ed13579033eebe38c7f3b4a7a7895c2d0921671c4c76bee7ec7086a331d4d523718afc75634ac9f859135893548d4f271624752b6d986639a6718d331c95b6ceb858e5436260bb89a56db34e1229ce34dd13819591dadb22ab11db137dc5c91a6e8b9596e656132a7a2e99aa49ea669bd6434da63aa495926f695266a59416275595c272cd49ac76322331d44e1a2549ea3ab523a5ed5d518c75ac545dd9612f71ee435039a8285b64aaec6129d0d3ecf74d62e3dd3125a7bc0c26365385710f68e4fc3646175236b44f68e569cb6512a3a95a72df4a4b32bc93284a1b7126275cd616ef))
(br 206
(br 166 (br 81 (k 6 15 0x87a3289ca436e8a1eabad2895d15025bc2c87ac61ee541b7452de17853b4a287aaecd49890f8c90f27e128ead444e528c8b58e9d443e3a9aa62e5) (br 91 (k 7 16 0xb3794a45250d465318788ca63295463a855c4bc9db95232988f743c3d949948ca8294a623ecf74248ca630f58d7120c9f42d94b2b2a8ca6275232868acd4425184551d63ab8ad48ca1ab8cd43dd131d652a4a8298a6b5523a9aa62e5) (br 71 (k 8 17 0x84e340d57486a328e91d42531b2b6ad2931caa14589592c61e4193e284792055a4c71ab193143c9f58ccb450b1878ea4fae24263ab521e4f9c293ac6b8cd494a6b5511342c7194a929aa62e50e142d3b48e1e4a53121f19c6ac68e9315c498d4487a3b293b50a3a8bb263631b71d5c4989d6ca435315c48c93284c756a43c87a06e149d635c66a4a535aa87d8e329525352073172eec36d138790b3ec9f43f1ab1a3a4356221e8eca4ed4283f8cadb10a8124cedb29653a8b11630f1d49f2324ca131d5c56a1c293c3d719a929525414c535aa8a2ab28eca5494d453cc5cba7) (k 8 17 0x87a6a8ea068ca1a7918e77a1c8793f6390b2eddedb22e43e328ea0686ac44663a9d91d86945594b584bdc8793e3ece353887b6ceb22efb5787da1adb4255944dde36c6b21d4f3bd8e2aa95bb46da26e39394522695c753522eaeaf31923b0d2ca5ac25ee475191acfb4242a4ad638ed2ed5e42cbb77b6c3bd0e3bcd74b127579c677c4c38d4e4655e435deb10e14765224f45525378ca6a44d1d868b584bdf7627c8ba9ea71f6af10f5794f3749c2170f4ae8a3aa6ab29caef09342db6c72a293894c758d4ae8a514cacaaca5a8eaaa9ca9abdc4f843c3d4e3ed5e2bca757e6e36d095651377a4e216db21cef639452b695c753524e95c64b8a570d2cb097be9f9e7b)))) (k 8 17 0x4646d9c6819f717213371096d90358ab2ef49c86a761da9f2b4bb8487f27e3af70c3a7abe3f87f53d8e226d33ecc74f91753876a2b1757885b1c9f29caf938395524ca46acc749ba27094d438d66bc8fb19435ee1bd594d4aaa82acaa69ab6d0b48dde7b1da21676a2a99b6c89b1c53b8c98a46fb8b8859263f9dac729caf9b89bc74a4a3a8bc55194d50d7b898a6edb5648cab3352c656c8dde2b49aab31d39555939231336d913639c67dc5c84cdc9aa6647646f728285a6a91bbc7ba1727d3a3c1e83d1e48d2557645486a2abbd48ea1da70aed59c6870c550d4d6e24650d4248cc9c89a1a9aa32f78e9154d6aa42dcab72124753526a91c648ec348ac25ee1ee8f1ee8a9daaf12676a7c819237bd7d4f638ad21a8cc743aa2b2b5564e48c98c2c4de16acc25dea3))
(br 211
(br 143
(k 0 0 0x0)
(br 176
(br 123 (k 7 14 0x1174ad3d49d6503ee8a51aecad91a2e5654995c553514591a16256e13966b1913e5da570d1c239a26438c72dc9da2e4664e9ba3c49d37479bc4dd1e959ff1e51d352df7e2329ba3c7fd785ab6cc738c718fc8b94ca32ddbf2a39f57854ad29da133d5550d46513109464df2bb795948d3518e6723289adebf1d) (k 8 14 0x42471c2cfb2932b21285c647dc5471a17130c7378ee3f86f1fd4e254b144d3e40d133ed15578eb424fb44caf5b859ace8990352e9edb31c81a9ee324698bed1f171b67d9a63ec7da3d8e45d3e3ed17539175792342d095bcfc57889b5ed34fcaf30d3e36d1e1d70b1a675c256f370b718517858fe2a4ad23c85a8c86a3289add172bdc61c6af58c9c45cdb8a91749d131c699a2a5db6c51515a3c8e1a0955da271729e12246e1818e526e8ba5689a7b4709799a6e98a56db11784a624c62675adca2a2b234d616ef))
(br 114 (k 6 12 0x14f45d135643dd13acde54929e95d146456d616b254a826453745ed21c6531d2f2a4cb53521e8ba3a8194f31) (br 154 (k 5 11 0x9388f709d6a2a630f0e187c652d058b85318cc0ca4a330d262b890f51d2b938b1ca5d70b) (br 170 (k 5 10 0x4a52d2271d2b22b52b5cd6524f499485ac74ed4ee7a4753b45e630f292bc90b0d) (br 90 (k 7 14 0x13145d194a4638b18b81ec650977a0c3de3294884bbd062122e899138490b45cf78c96494917212ef41e3427b4784a6242d093de32752628ca522c62e70a7c4dd131277dd26521093a843299e9134a53b45e6252d0b45d3b8c91986c3c7598e3591336ca3718fe538c3a2f19435917b83e8eb191a529265631d1098edc4546323dd1794a932b) (br 162 (br 42 (k 5 9 0x1294652b4c498a1a84a264796f8f22695a3a9ba1a98e04426333b) (br 66 (k 5 9 0xef2ca30aa294a4c52e167f095c3e52b4ab236e12ed10e77a9c8ca52f7) (k 8 17 0x1f643cad89ab695ca445e1f314745894e3be16699ef19176b891d3863234ad30d077464ad2e919acc24614e268913bc93b42e32a090b968859ac85a2e7f3b66210fbca62a8c64a95a61a4c519104bcb0a949db598492bb89949ba52a7a562356949e321da8eabc93a3b6552d463b6621f48d2845793e650fa468db3b4caa30b8672ed1d1df1943caccac4c61e5da56651589921e8e9f48d1021887d2ecb1249947e2045d2847956841564b11ee77a8ca628e87a27314b43ca63295a5594251e29ca13b44c87910652ac91a655b81494ad28c9314ad192e9195a72246529476b21521294a324b5294657607dbca83094a5194c71a434bbb190b4250d4f898d3c8994f1987a564aee22d3196463a569791b67094e7ba17195052d2f2b6a3309232b8a123c9530d25276cc4ca25))) (k 7 18 0x4a58d11d4661245e6275262849144cd5159e623d0348ca132d2128cd74179c0a9238762a8c3c87a570b45e528ca5a2530f8493d63461233298e90f23284d2c8ea322dd8f949db3d11970ada3b6128eb6c8ea768ba3293bdeca4b50956531da894cfc8ca93272cf2d5448ca5a52652546ce465293b67b65d291948d2d2a2a0ad31d4c72a85))))))))
(br 91
(br 216 (k 7 16 0x84a32516276313d4a56a4c4ea43531b2a8b1d11d6362e7d9ee328ea9aaec7da1b5514994a7e9da4e91a264a5559e95b44e3a526623dced868f78ca6b0f0db8791d85b9434ce34749f58d553ece58b909434eb45d19217130e585cec1d70b5daaadb3853548dde5548ba2686a331d395ee2331d2629ea27553964f61) (br 221 (k 8 16 0x43438e2e9ba4eeb3bc3be128ec4c639de44e2e6d9dafb2664251744e3a86889c75234fe329abdc2463091a3a92b0944ceb247a9213715d843a6f0944c89976eba384d9d69f5bc9dd3e3a72c2c4c5198782ccd194bdd194c626968eb38549515374cd3b49d311b67bc5c5d9ef137d8579c3652350f27cbb5557128ab2c761a3b44fa8eb89198ea14769143bd0b652ca751f66d9deb584838d139fa9f1d0e33bd0e898b344dd7470ca2a8eabb1194c5363bd0e75c3ca3ae3351298eb96174d) (br 176 (k 7 16 0x11d6dc5d3f22eef1768ec4c7194f271b644dd677c248ea1a9da46639de455138b88bb8db676bec44ce58e9da8b9173b51d8aa6a2a31d2ee1a26689a471d4d632f72f24ca32069468c22e9331511534a84469547523a85256120e5939ef4f1cb3f3bd0e1ee77a7c8cc74e52ed3624e89a7a84a6b4758cbb475d70b) (k 8 17 0x119102b509b42d942d633450fb3dd4e44cfb509d485b1a831ee77a7c41a3a96dc44a5da3f9de5389b2cdef0f102509314a51d2a8eabb0b387ae3351294f5354c61e86d5447616e510f8e8428eaaa96a731a62624ce33b4329ca50aed362ecdb3bce35788793eb8a8e8ea145510a2ad14b58480ea148c9e4814d4b570a3c4c51a2e942349da28a1eca5414f52d21f310992a569a2ae21ec34ca4a5312a8af3a8f74366a34a556352daa91d11e539d432a046d9c6a15a90b7294c5d9da23a879cb295e5691371985855653133bd3516668c65ee22e899d670ca45aa8b595a5f6195792a5513b61a71))))
(br 81 (br 143 (k 0 0 0x0) (br 216 (k 7 13 0x81b0ce32bc9727ca692b3e8b323d1343936119b0c74753944269eb7cadb613f2b48d764752971bdc2ab27479275793e3debea7b1cb0a6a43646948db48ce54d45a9cb4d85bbc4a5314651da287a9aaaa4d5553a8c329cb312edb3bc5bd456dbdce35a9cb0f) (k 8 21 0x1093ece3226719f638cfb48ebe1c68f938fb378ed29e9ec71da49a7c2c4ed81a267d9d6af1234747549d652d61249caccac76d262a455039a84dc2ced8691d23abea4695c2c8ecd632f715240e6a4652b26275d1c4c62a4a9cb7d4d616292549331544d3540d1943485cc646ef12d57662b692d2055d84889a3a85885c4ef3294b487cc43de1687c645dad28ea330d0ba309424cc2438db6a0884b6e5224f29465094b53b85929425da651094b6f2309da5645d21f7994854124292c4a93e8a22c8ba30885a3b294650d3c885ca52d4250d50894a3b0f27d32465234a4848e36da470b21286bb4ca25a2887cc4469430925b1d3a863c2cf74650f4366aaa8719261d48376abc9727c85a46a70751c4993449b6dbdc859c284bbd6a475131298ec2dcb4d))) (br 71 (br 216 (k 8 15 0x11314f6d94f63913719314b5f71713b48e3a8ca6a53e66f71318ba164ce6a2b646ef2aa72a769a9358ea1647647272262ee63ab6b3b6c99b8cfb44e1e15e4d51a3b9cadb40c85bee2e3ed1342cb321e8691945caf58a2635b8cd3938a28ea5aa6b0f1c7635c4b2aece577893c24a7a271d435194d5ee44c4353144db6819f70f10d44db6639c626d0b7dc5c89a16598b14f54b1ad13719a7271769991994a2e4d52385899c3cad2edb6ef13d5554994a4e555138ea6a4d5278692349d358cbdf9f4d) (br 221 (k 8 17 0x9fa0699b6cfb216819f61c34767d6757d3f719dac718e69a7c71a9c819f6207473edc6af18652cb17da268590b48caf719a7271134f64693a2e5554f38d3744e3a9a884c749f2ee1a475358cbdc48d1742cdb123579ee93a664b4d4aca6a3da389ad1cea4252db88c334d3e4550956899a6f1742d355d9caef117878e63b6061ac931fd8e31c30ce19e962fb539563b4b118efb5796621658a1e35bed7621642ced87a1d172664661e8bac485a466b7189b137465314ee8a3a875aa8c34c4e19a9cb0f1553961eaf1ca498ea358fe859dac76d93744ce349d4f69887b8d332c4bb4a4589f689a1243c5c44d2da3afa7291391a6b0b094aece32c68a2c4aa3a90a3866adb779274748c91994d148491d4250a424cb651d44ed177196677ad55523ae54d5ef4d) (k 8 16 0xbb40c7d9da1d4e5342ad85b1c9f1c6a71158ba6e7da0671abc8590b45d1348caf719a7271038e85da3b238aa2e86a324ed239a91d998e593bdc8c84b1be2e9a87bc5d3b4d5b610398a67474d6162321ed1d711d49f2b646ef1f63b48ba7f0b6393e539033ece35793d52d1721cb144d0b2cc81a268b98ee334e4e1625b46981b0cc7162a58ed9ea26e310b38c7f1d50a48d294c68a515313866a72b6e1e2c4bb21b354a458a26439c71726296a52be91391a6b0b10a2c68a9ab6dde24e70a3a228943d5749998eb8b1a435194261eda90f49f4acaa1443e1286ae2215298ed1463956599c6b521b551298eb949d9c285cd5ef4d))) (k 8 14 0x15f1fc378fea7a9c3acfb8ba7c819f675abc539da8a9c685b1cbc91349d3d506125a4c0977098ea6a1c6b35e6322ee1af71b695ae25168e9d8db858a2a7aaca3298d1cad4ae465c66a72bbca78fe1bc7f53d4e1d67dc5d3e49d5e186a72ecb342cfb084bb4b12ed5edb21a9eb8e1e21a84bb47f42c5495ae310b43e7a71a9d8e12efb4aca7a56425f6c7126b344c8e8ead314539535beaa23aad287aec384de898fe10f1d44e1ee37b9471766da264edeeac963451d44c68e5dae36521a87ae23acd4e577d351f)))))))))))
private theorem closedC5 : ClosedState 0 238 (0x1004001400000000000000000000000, 0x2109c6109420000000000000000000000000) :=
  (br 151 closedC5_1 (br 161 closedC5_2 (br 171 closedC5_3 (br 156 closedC5_4 closedC5_5))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,true),(138,false),(142,false),(146,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,true),(138,false),(142,false),(146,false),(150,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,true),(138,false),(136,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,true),(138,false),(136,false),(140,false),(144,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3.result

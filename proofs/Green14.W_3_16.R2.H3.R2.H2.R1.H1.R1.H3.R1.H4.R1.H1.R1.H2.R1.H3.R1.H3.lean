import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H3.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3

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
private theorem closedC1 : ClosedState 0 238 (0x10001005040000000000000000000000000, 0x20084201c4208800000000000000000000000000) :=
(br 177
(br 91 (k 7 14 0x91acc295255d9863e492c84c76599f0750425ea1b1e0e74a3e41cc743d9f0b23e48d2d74aaea08b0a9aa0c947524aa52d483a3f959091f27e6a18957ecaa0a5a9acdd431474596d5dc1c9aa4b1f8b892a2e61c3db72369f99c8fa2c58a5ca35993750d1722ea6a4296c1c9ac7df2f3) (br 103 (k 8 14 0x1f2fb46d033cc206d2c34c2afb3d5a92a273855b479a5e8dcb54a3e51722e9bbed0f3cd03b292b45d1f27a95c3cf3928a7274952942e94b252ad0c9ba0695a5e3ed434dd2f8da3e07147ceefb53d2b8b8b31225c96a712661e23cb318d1f79cd461899cfc42cdd0f7da4643e362ec7c962fb12152a4ac38389712590c1de69b0c2a1a96cfd354be562ae9acae9e434c72eeab98f2ba19230ce5dcfcc743df64bc31d2b4370a5aacb4312199a5e94d3d4b8385ccd63f0b) (br 121 (k 7 19 0x27aa7aece32cc13e5b25d6612eb371830d8a5895a9f25d970f242a19f2117354844a8fa568eeabbe4b38f91f50df68da46af0c338c71cd48d4b84d57692becb31671f50cad5789b9c68fb14632353f1713623c9752962048a733f40cf962aa24da169f47c8f93e97081b148d5453e569628f5d9461f2c55452150c9b578a6be52140d96485c707) (k 8 15 0x2ac19d179f8de4794e29c8f8789ac649acdcfb28e979254be7e4fe57070c54654e5289f5ac3e060c54ae2e7757b0c26c53c0caf61acc23246ac60e8d89f48e1e499f685853499819f2a727c9742c27481628aa28c812664a5896b0711983a36af61956cb0a583a16295f647d4323ea091f7dc2d1740d5625f0348c7dc5c5995f0f11928d0a1769b2351952a4b0742d86c726a328ea528a515f352a9174692f4d84f8af6394326d670f21a90c1d1b10f8c91a46cbb628e31761a160c3aba6681c5d0b2bd56e3))))
(br 167
(br 121 (k 8 19 0x659173f4cc4dd9748d3510d0b47c21e7e3caed3e4c91b619c651c929dd970f0c511fd497274cd495a353f1713f4f9f210ed29671f4952d9aa56162fb50d25286c312b4f8651f4792d5436187238ace2eaf2868f896cfe6e47d4b43d334b66a4dd3550c9ea6aa0c7df22eca5ab65da373717c8dacc92a8e5dd0c9fc7e2eb7171628e95baa28581d6ca52cb54d7c92a2bf2d55c3165aa1a734b4fe2e48ccb81c1c27e6a48d1f42d1b5995724a9acdd47959754d51f4ad1b7c93542e06cf) (k 8 15 0x12b194ad374bd1f26e9284ca2e438cb2649b47b0e1e9784f89f97a2e958a72d5172661ec35fc0c535f24a925256421172653e466e24bd224668e4661ec381c1c50d7617743618996584c87948b0e06c710d484f945d7626d1950d8628e5054d4d6567f256618a1cd551496ee21aa1a8f3546d23c4c644668e30cf94be56718193520641ee2d4b369f0f91a52a1f57258922529214d75243736bb16ac28b5a6aeab6a6e5452186a6b2b85b3c28d628589091f0f4bc9f94681a1f07166af61861abcb3558c32ad962ac4c94ac3638e925629565a1ada51c834ae6a48ebe7f2a290a7aa6aca25f65a194345e6a7116f959221c48f5da6c4fd354ce56a592126a7114a6741d770b67bec26a9f45d0d1566d22e8b1294d4a587a2eb314ac7618b926c8d42d62e3))
(br 146
(k 0 0 0x0)
(br 187
(k 8 22 0x90afb854e49f8c527e99e156195a7294985586434d29ab0dd5655048399e315f68b90745de72d0b95e63e868e95ed0d2e6575d2faa68b76295db296b3d08d2df0a8691725a8bbe503436ca2569f4f52d059176814869ab2a1a96b0d0b17e46a1af92dd8a4e5292c321464a0a735d3e56522e8c9f64851767cb54a2ca7c95ebeb3c9910b5950367a948d08d9eaca45d6596bcd2a21e8fc2cc745c1669525c6d0e4512745d294a72bc3c922b9679326590f45d8658bec67a6eaf97e8ba1f0317e4662e58b8e6b6d)
(br 192 (k 8 15 0x596448ba56c53e5214a4a50a595a36a09f37514347cbf2c91fd494b57d538c8792e46d24471254521c49bd8532a0cd499a36949f23ed614cd299ad944a829265419a821f2b4850b855d535a6afa46ecb3d087a2e8fa345c9f2589326d254a59ab0b5d26ab0aba90c34bc83cc8b2b40c9faaf17c285ce16e24adf24fc5a98b61676420e3852e5915e45cb2395ae8a8ab6bcd3561baaca4a499a5681d0c58a344ad44b73167a48d714ac9bc861b59) (br 197 (k 8 16 0x30a5cb22b0cac95ccd391856448a64503234a4adac321121c296aba91f4a5d25cb22bcd75652a24fd3347c95c291f41ce33ccb7628f340d6a4bd29b2cf4644e95e57383ac245e56315652e4e99ba7b2d1752d585576562d4953164218afb38e5a2a2af98afb32ce39cc349ea7211a4c9034dc2a1a1a58bd34655053d1e72d4a6ca30c932acc73e4b75f4818c795a668da5213961c1e434d22e7ca7a94d950d4b58a3ccf92ca9927b7d15663aca8d4a941465394a44860e8ba6e8ccb4c8ac3651021d30790d354a236cf4dd3347c2ecee95c5c4ae3e9ba2ef323699c2c8b97e63b8c3ce2e67c0c274816186d2449512a811759e4654a33d6e4cc3e6b6d) (br 202 (k 7 15 0x12d5d5611333a551c2ac2c88a596aeb2b5943a70ab99724af235d27e91a5a1f2952d53619e952d6a26296f3d322314b79eaeb1f0a3a565b0d0f321d9e5b97e5792b4650d8b88da673d4649ecae1e0c59ea1b2b45d19147296caa8a7b2d4a45350dc3a5a40ea333839331f258cf5354363f6d) (br 207 (k 8 14 0x9091795e14c29915e5027c96190b1445e569bad5752428fa562291a322e95e54a1e681cacfb2171f5a979bad74c8af3652faa68ca3ccc73ece340da56296a314cccbd29b2cf4adac23ec90bcd179b8c52959195862d967b2d0c383a3e42d9e257514bd2d485f68b8b171a070d04e4b290d370a868c32acb73e44a73259cb0caee22ae427cd350d4b58a2353d43445d0d32cb52921a85b288ba1b650c528de65598eb2a352a4e5336957516e7190745ce36399f2d19e8bd943a6428cd354a2328fc3c67a1e9b8cf8fa2efb11967a1e8b98f0316e4fa1e9b92b8bbcc43d574dd176195658b8e6b6d) (br 212 (k 7 14 0xc5615214bd390ea4acfb528b73cd8b2d0f91770d96a529cd94be8fb38d033cd8a5a9852decb3d2a24a8ca266a3a528fa358abaaca52d5311f7da2e871294ad198798e2cce93ee6e465378bb0c45de671abc7da669b9a91731442e6e4860e95a32a517445e6e8ccd65a23f3506596a6b655f61b6d) (br 217 (k 8 20 0x5e4b513f45d394cf0a4518538af2810e2b0af2f913356f0ab0c845852bd2b6b2d1296296b7d25696af2b0dd4a99f36547cbcb22749753a4b95e5918f8c2ba4b916a9ca5b9195d748f92a3ccfb38c97c0d8a3e503b29035acf45452d62939ba8754857d4e70a4dd2fb2c344869a8688d2acb73e420659205864ad3e5596e22ec32ae4245cb72fda5235f34d1724893b0d4b58a3294d4651f5055d23e42cf52dba87ca352a4cda55d4545476160e8ba3262aeb2d1023a642bad354a1f63ccafa3b3c71a6681b1c67a06579e7170c333cb23897259e330f1e671a171f9a8fb38cf321b0719e5ba1f1b4a6cb6d) (br 97 (k 7 13 0x234915d53d09179a1e9c90a86d9417f4326cb75469ab29039ea1ab525e0e3212469abaaca86a5ac533a40a4214921b0af296aeab2894ba579aea949ea7223499c2a1a4f463a2f2d436ca46d19233a54dd7518e4860e8baeb2d2067cd954a13ea09749922e8d16eb108238a74a08c21496255147b08b359e3274a966a17f4850d4b53e47c1c83abcb720ebf0b0d351795a7290a522bc9d9ac3d8b6d) (k 8 15 0xb2a1b37584a6a53431a5aeaea79c7c63a073d0cf7da0e659c62654125b177993581db495a1a07d5db3e0e41d9614a539565cb3cb319e7ca6ec77d8b1819c6242bb38c5897259b3c83adde629a9e8fbb2cfc9d5d61e1765399663c1cb72fc4f9e62957d5960ecf0b74ea36bac3eda9b20e2dd962ecb5274a5264a8a864d899296dacf32cb6ac5f64ada5315755952d21f3d12a5298abac7c4f63e2661e47d2b8b9174860f6d12baea7a5bd1b43edbbd7984d63e83bcdc6af))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x10001005002000000000000000000000000, 0x20084201c4208840000000000000000000000000) :=
(br 177
(br 135
(br 88 (k 6 13 0xa732c4af0e349da979039a98c9ad444b94e67a6c76a345e9374ae062f5e6839971942c45cf979a16b7) (br 67 (k 7 13 0x50d2f1e667a46818b36adc68b2867999e91a6c22dc663a464dd6753e0650d9f4b13e4597a63a076b1c667c6c50e4a8aa3629d4b94b22c1aea144c2c949ac551b50e7a16a5e9733550cc590ab2fb1297d96f0b) (br 60 (k 7 16 0x16d5641b49d194d2228a22eae47c972850b742a4a22ab2812244d5155c95e8d0ca174655ca444d8e21c66a4d48d6454e2355e5ba64aaaea328559aa2abd19e4f96e49492cd6424854d556ea52c99b38aab1c7d27c812f65e55561596b2a5) (k 8 19 0x2a73724ab0a32a1a565799f172dc94b1c5b93f40cf97998e67a473d256918b731e7b9126e7d9c695895a9c8f2bd5741cb73e4c79ee0c929173ed199aa562baa9c95154ae7a91dd463a464ad2954d239ed9c919439ed645551526e862d4b92f47da966a51cc7858b35b8a72bcb70f58a2747d2148923494a16a519e52ae429a06c53584dd0c4da2b6d1033506b79996b71f695c2cc50490b4d44da165ba94a1a164d96eb52065287ac52e43e90a4698a5c929529ac2e13b3510a3eb14b92344ad3e7c966a516e3891ac72f44a09f4da0662a14639c48ba0e6794e6395e6b1e685adc67212169a8e345c67c0c26d4a4f94e5796ec735cbc578a195f174798e0128da1e93f3538aa246a6462af44091e4c8aab52e67aac89aad462a6ab32bca5908e340ccf32e5e5d))))
(br 131 (br 138 (k 6 10 0x13d4bc56d165a98a5c8b54fc849493751d2f90ae29faa6bd2863a52f6296e4bda7172a699a7a8b8cf45a4b2b) (br 146 (k 6 12 0x9f31c3cca358851be46d22d3a23caf28d323e4c752b4c7ca5e43881d348790946c52064faa64198e86d441a4a516abb7c93e8b98eb713f45d378198f19) (br 90 (k 5 10 0x85a87214651712e3994628d3e5451e57bec9795ecb216cf0f362a3303) (k 8 19 0x1bd2f23d212329f29c26e7aa68ba5b946d2ae4869f240a74992ea76e541a53240912468f922d223e50322d3a5c8b92449942d949c87cd45034a539ae9212a281a7e90d772ac693f4dd292567ca8c40ebb2112140ebaa8ba4b1c292b5653f505192568ca834dba8e9484b165575b689fa075d3e6ca5446393e2bc9f959f2a313e9fa2f2f1f2b12dac28b6e178a5e56d53f2b2196848d8ea9a567ca8d0318ea9a7e95aeab2a072f2c5daa513e538f958897af5224493a286a33a4b110b25b06a7c843a66e85a86aeca48197a2dd4390cbd4a0f72b4a452c850b551f29097a5ed195472a2e39110e553a5614669ace92f55d51c691927b034bc3e67b8dd28910a342b1b4dc29234a52fbe91950491a5e8ccf6ea2732145d2bb6881a667ccf4a3b294327f2b10f2f4a6aa40c9cc8551868e92f4a31470d2aa5dc8465cae5ac5)))) (k 8 22 0x52c5f20c8b2ecd33ce7e25c29cbb92c0c4bbed1e978b3cd51546445a46e909ad2cab8191623d76bda3291c94d34352b14b59e6a2ec97628a72f4bb51da6fb1215da668ca5ee34f8b350ca5a9c3888a868b24f9661222c9665eba43dc858a64d7d17d67585374ad0d2b65da7d1a29e86fb0772f49f7db4d2f57c5d0b196a7a8e9b82753e48b4c699cc9fa1abb0bd69a6aa1abdf62af372873f9593753c4d5439ba8efb8da46978bb26a711d258a42d38b897b6251ede49a2f3522e9785392f2f95b4e06287670675dc5332e567721c25d3352ca340ecec3d3c95a875717795cbe16cf11b4be6e4dd432cca7236e38b9a691a16b70cf18c874a452a6abd19e9919eb794ebbecca8a739b2578354e6e4e5534ae7e50e8e2ef37256b3a9f2f26e599f747818bd294fb9184c97a52bee2e45dc62dd2f51e16c7)))
(br 182
(k 8 18 0x4f48ba1abd24499020657a54e5294849da6aba4ad619686760e87a2f2b3a4fbcaa9495a8245ca59c842a1b3750517536424de5b751f286d9414b379094b50e724e61ea3a523ed0b41e5b55095a7d7f23caf83895c0ce35f9393e52114b2d5950d8bb1495a2e90c5414b7d996819e48d9f281a328718a17572315355e94a8593d8190b65c861e13554495b161e43d1b85a1ae316b95935596328dc0d7e46d5712b5793efb0a5cd4c57da8695c3d191d2f326aa3a3690ab2a0a72aec0e2e296a9a2ea3bed431f72b4cc5557a4c94b0f2428ca2f03639514ad4750c59d3799a970b46c55e6b171f2f31194acfb4366aaa90b4f50a52c0d9e2429ba2e8c9da96941caa9496dd48ba5b65139436428b92196b1450d034dd0b90a8e96d5490a5a8bc560f4f)
(br 187
(br 172 (k 8 18 0xbb4e555908d3a993e48d2d7ca1a27d6b554bb639554548d50cc5959970703bb3e56ab8bb9ba8e2cca365a5e7190d8396e63c2c4f9510994f922d31cc5a94abb2bd9e5bd695751554490d5e0e23491264a563bec2174d95a82a892b998c542e4291c0c4851e819514f894a428ab4c95a0e9bc2c22e56599f3435459e33d4e41d3f57883c84b35bbcc4dd0d698fbd292d4e50d5771238d0334ef60bf2d666a5a7f4d5f56543539a1c5c659c68392b5d52f7d89fa672b4de16a896f0f) (k 8 18 0x2734354d6b48c166b391f3513a458ce47b155187a5e0cd8321d672c52f83a3650d1b8bb8ccb095ace90c3cb74bdc683c2c19d474ad3f4b471ab7174be6a2be8645c4f92e65c3ca321f07628a8a6b0f18e5193e87c1d2f4d895c3e16fb1859aa864bd36146bb27ebd9169997651cae168da2e9c89b50d1942e0ecf19e96a4a7c9375eaa643d333a53e5395e3e56e8391950e2e0cecf2bca795946f324a90aaa4d56b95a724ae5e4d5514949ac64fb6789ca4295a1699afe1e54497b151933e0e2df3554519639194e62f03))
(br 192
(br 167 (k 8 17 0x7ca6aa9bcc54d6b42d2318a4dc952b4660648d1b243354cd294dd254adc627a792067ca1d591f2b17984566a9ea6f21352c8ca51b13ea5cadf70f0bb50cc592a3695a6e8c84decab7d2e6a0e9a6aca86b14a3cd5f62eb0f46dc62dea3cd51981c5c495551839b94eb3ad6abcac95a16b5aa70f81a2e0fe62c3cb721e8da1b0b45dc6bf2569b9194552152e164ae464acf94850d8d95752c7325ca1abd1b7da2e22ec3cd45e94b1921b0b81b3c2babd94a329ba46928b2a4b19819198b9f28695b27b716a481d1cc4a865bc3e4213fa1a0685c86ab071194285d2f483a15723ed1743d034690738c9aaaa92c0d2224b4322e81947352dd514c8b75652128d4ac7) (k 7 17 0x4fd414545759d83c84c8ca4e9252a3a824fe46fb151c2b3a5449d674b51e874ad591aeaea4a5918acac21ea3ad4c59590f41e4694cf41575447b4dc2b6abaaca90cdc9593790c344845cf0a3da6afabaaca61579aea1bc5242a8a824567a4f65252d21435659be3462a7a3162a4f52b4de8291085314b5c29d29eaba8aa1b7120e52d0f9586296e2dcc552c866e17321a0a7a4ae2b55))
(br 197
(br 172 (k 8 20 0x26ea3b4d513152315f2f18eaa855caf6798e6914ced4bc5798e3d9588b3e52211a5ba9565454c55d84890a3994665a4699aaec52dd3f071a64559ead8bb21a8ab4df71712b2ee7e99aae5566e1f665a7e0e4365e34ca34cd7e5b855a948d2444fa658f0b24699a165f8a3ccc97aee0e4ce2ee32d651aae4365e90890a9ac51775134e0e42cd3638d325663c2d9e8bc0c33c9f10bb799e4fccd5353d438392b24295c1e8e4ad2d4866e5796e1d243aca8ab149badd438bbcc6393d4844ae7b15554a5596868596e27ab529575596a30f) (br 82 (k 6 12 0x8f83a568798f0346d0b10785a368ba06cf11741d1b7492b40c8bbe56251bcc45ccf51d0f31e6a41d0f62a16fb0c797962e3) (br 92 (k 6 11 0x3cc8ba064de16cf38ca71175dad69fc1c3f94b45d3e3cd0740d4f0f13542d1945e0671afc71a2e83a7e86adc67871cd5254f96e5990753946c7) (k 8 17 0x4f9164d8c55396e851e44da24b510e9790d5fa743693ab11363e50a2fd3a3c89d2156a27562638b09d3351c53226c55a14b523427d559aa16990cb4390b9090342ccb33d7e9d13a4cac7522d438a74792c499135ba985436cab4ea7a20ba850da8a90a992346a5324d956b517e9090e3ca744c8f22d53ab1de9a429cb7428f24489b5a8814852f2fced4e9622bc9b29c86a42ca921de95e9d0b34e95e55936b514eb13490462896af45da891a5557d456168c90765ca745c546aa42a2a25f554b4e962a32bd1556286a8aa4a2d25a8aaba929145d3b48dde83d2bb39537a212f41eaabaa5a92d4492aea8aa9ac520e5fa1f0b18b19ca9f411a35454659a90f41e162167dcd5554556220679cd4d48949ac548ca157a14e2c5412a84b351c68384b25116654e8a741d2f3a4a311781afd8a91))))
(br 202
(k 8 17 0xa55d65aaea2b07282b2d8496a535520e9792d27f55455a625a8ab32aacfd475061641d2f45d754558a6a6a32b22ab2aaa5a96e4bd8a1e6b5a8cf43164296c343e49b4d59e63895cbd8331c1566a19c7d2fe32cf81851e6afb464b78b91b2fd1771821a9acad55b392babb3cbfa572f51cb785917266b5a5243a7e9e9637f0b529576832169123294a7a9f90648dc486a2e81d1d55838a59461072b3ec9bab90ea3b3ca72322cf354662eaf2dc7ca068ba53077990338d2126a6293685cac7998e65c643ccc745e7e2c2c2a2f212c54b9aa8efb41c79a967db36d3a3646e8e91cf61f4f)
(br 207
(br 172 (k 8 16 0x55cc791a7e22abb4e491a18bb245474e66630a76a5aa55d5551a65eb151595c1c2ddc66792b69a97170aaa573f2be8625aaea956519485455a61465793f0725a5daca86c5d8a31467a6eb5a8bec86b1a31e8e27d7f2fce333c5ca2ac7959222dcc75dc2c4bd2345d21699234bd1762a17032cec38b3aba8e27f2140d2b83899c1d3e538a1c1d5e5b894a43079b94322ac52de2ef320e43ace6392b45d234bc7ca43610ab7917ab9a1b122d55559575624e214b43468b55d4a5596a24ad378596f0f) (k 8 18 0x2ac559365aa245b8f3174ab62a149ea3445d2933d0b5f9394b591a588dafe7a97971556429d0f340e6a85a64408da4cac48aa4aa0a5a1ea7221e97d0d51aa82fd2faaa4a968bac56248d25a86d451942f520f4aece54de89f49aa2a5e9354953a1c50b4c92f3a4a32fd8a21e2acd44e933251631521e5fb145e93285de88b92d5eacac523445df679a07352e28697b1942f529108caf48ca36872ad1781a1640c95c2d9e26aa193685b3c8197b0743c4d96651b1df633ca74dcb741d17798c710e8b9e65e9e483dac5bd54bb71ae44d5433150b7d8fb20f0b6793521ec54650b818b722e67a0ee92067cac4a379863cbd672c5c6a5))
(br 212
(br 172 (k 7 14 0xd33165651d3f2172b1a7379086997b3952e53550aab4d0b2dd5152852b4d0b2deea32aca13f5ea43074ad8b2d2f2aa8c5959d227f2145d2327f2951d2d7dc54b2aaa8a96a306a7b4acbc1cbf628c75b8b5a8cf481a8e8b9852c4b53164231555968c52d5654b6a30d) (k 8 18 0x2ac175564d96a8905d62a1486a7a8d047a7294a7da35566a85a6422c9f43a422aa9cc0d2b42ced32ccf5fa744e932b1032768ba5e962314ed08b3526ab2c551a2f45d4286296e6711a58e14449447196ebf45d2d39ae45584dad45d44929429352bd0d2ab214e89b274af5884e9a4ed174bd214b15c904494b5114ed4e876a7512429d22e85d629624698e214b5274b15c95445c96af5656291a40c7da571743c749469ebce6a1e7354b5258c85fcd50785a449492d4945d62896af45da891a25e90d557d4a6168c9f490a72486529787999d8545e6a14b8bb0b353e6ca769853e52192a5aa5))
(br 217
(br 172 (br 116 (k 5 8 0x12b4dd2f18e5ea1b071f71715d4f9665ba1b0b25e63a2f03256819754552d8b96ef3) (br 92 (k 6 14 0x1155541e6455557595a2a8be1462a7a76aea96aab711556991aa1aa241d8abd099a158dc2aea5a98ace8b39c687cad37aa88d8aa5b212569ed74488b762acaaa96b0d) (k 8 23 0x7d234314855d5651953a469622ab213e54a5a9a43e8698a9435ed035a8c40d3213e54a8698a5a97a4910a4693a5e9e44b6e2ccb0a5ea1a9922a628395ea1a912a248c7ccb60e22f2f7d92d5966e4de1a48d374b52f9ede4469215952f52915554a55887d3c9552953230aa55556513315bc8443e8aa4292234d7a5a92d52aa2434a5628a44e94a1f4a5588a53e46d2f4f218a4da86bd6150d489052921a31a9c8aad2d34a7cb54a4f5392972914b2daa929b284daf4852362a42cb75a9174bd8a6353d5552d456c245555bce4410769a86bd17a91aa90d5570a228cab282a8d2851145557a7d0fa34a743e8d28d0a35e8d236a458a33d173cc87a2e57bed035a84356a1961575245551f53271))) (k 8 15 0x24297d5442c352d0bd8598b154945558a1a8c58aa4a2d2aa969554b62aaea4a8c9145d3b48d08b5f50f3e66ab2a4a8a90a3a53d62925454bd11992a74991d25197ec5e8a4420ebd0fe8c9664da1cab45e0643e164644897695c2d17207076788d97681b3c90a963d96247c3c81a1f0724259946c77d88b0e2aaa7c87a36b331cb77189ba5674a7ca71631741ca32dde6b910745e068da162570b46d1740d9e3153550d0b2aabf9359ce4c91d9cf91630f7d8b745c4962e9b96e83ba481a567cac4a37988dcbdc6a5))
(br 222 (br 172 (k 7 14 0x1624c89ca7ebdb4d0f27f435e929bed54aa9f276d9408e57c8529aa9214ace95e591ae8d32dd0b273895955196a94859e648495c3caf7da2e81ad44b4a8a5b0d838f35b97e8bb1424296d857964555839d24fd234a491d0d4743df615583a46a79e68ba2d0f38e5631d2b5767b15) (k 8 19 0x79a345d2f5251354351a44b144d5654f54146913152d44557a2ea1425e58d46aa9698a3162a9290d57462c55254648a2e9da469f44f51a2ea4a0a88d28c5d2258a8a96a2aa928bac52348598a46c54fa2d17a2e962555390f4fa410a726d7a40912555255a9622293a768ba468478e279a7cb72d45ea6cb1274ab5c954264b13a6fa7691a1c663a1c819c71722eab23285b3c74962f35c9a43ed0b5f50f3e66a267354664a42c87cd5718a90b464bd42892ba53d62a445b98ec889ac5c9ab3d2924b9158885ccd1b9795d5d4ed4d52d4964233cfb40d0745cb7495d2a5)) (br 172 (br 116 (k 6 9 0x12b4dd2f13e6392d5ea1b07256ad97d59df71717a5996e455414b62ef32de5f95197a669198e8bc0c4f867cfc972fd6686a070b) (br 92 (k 7 16 0x856370a62a7a5a9dab2aaa8a91496a2aaa91545d55c292d176e26d1556991a55686a8843c1d5562af450d4f30b2b52aea4ae2a5ad7445d2f43df65357d5d5795752d6760e33271e15755752d556565566f2110648881c1cb762acaaa96b0d) (br 56 (k 7 13 0x3e93a296bd428bd48d5455946ba9da86aab85114650caaad944b5552cca33e8bd204551a47d429791f4694e90d2ea129f46946859946bd1a46d48b144fa168b9e643d172bdf681ad41b50d2d4322f74a2d70a22aea43522aa8fa99) (br 200 (k 6 13 0x264ed4345758d155a5a6a724e54f96a949ea724e65225e5ba16a596d5496aaa52d94979365ba1694ad44092b45d624291a5ac547ca1a41d172fd02c5) (k 8 22 0x16a7d2342cababe46d435214e8fb26cc52dd6a16a7d5891a25b213e54a690b18a96a5954a3103ec84f95291a36a1a5a9625e92432aca4e90a469555d52d5954a5e9e45d555296e21f52d2975ac297a86a64c2a2a6297a86a4452aca0a72acaabd234554aa9d2c45faa26296eb522a5a9f46965ab2aaaa5408154855e91a1aca3528aaa95625aa049215651af48d2746793e5f98a5bad4359433ed46a5288554ed90aa2968fa32a948d25aaaacab12aab2a7a9d3c9551f4a54c9334f55550499c544358b2d48de44b4c6af38512dd2d754a2f23ea94bd264bca16aa296ca11a9907d5eac62a234a562844123b55e5a511c391624296a52954243799fa6e862448aa64a56988aa6491294b585899154b51f2a55baa222ebd434a5628a45a962189909a4f95293a5e81cd8a4daf6a1af50d4881f642a53e46d244bd3c90529))))) (k 8 16 0x4d5254548aaf49a91992a74979d2519035fb1438a16990f65b9033ee5e2e8b31038ca05353e56233d072dc4db1d466149caeaaaa5a95e452519f6126e76a5b7990895a5e91a36cf2dc9fa371741c67a2e83beca3a0f0374a945994e51862a4a329748b4482deea36b1445195154696220c22a427d146892354a45c6d4d50d2cd3a45c91a2e48d178196f0f42c8bbec43a2f072ac83a16cf2065ea2e95bcce60f34f9624e936cf38c71a9c496065dc1c2968b9e5214fc3c2ad17819c6bf2dc9ea422e9d2c72a886d0c8d42c5ec64c512581a1e8591779cd522b9))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x10001005000000000000000000000000000, 0x20084201c4208842000000000000000000000000) :=
(br 92
(br 177
(br 172 (k 8 16 0x4f43ce7b151652c45d679da5b8fb40d568b9e7ad0b59ea5699a2a8be1442aea694bcdd4ada56c59692b50e2a8f915194c518b33504ed9e867aa655cad154bd2daaaf431656baa5a1e6c52d4ed9edc48aa5ea185296b394563e534b12a2a9a73855d515958879c679c54b59ed748fac25e4b5a190748d2b4cd47c289ba72fb0b73bcaa62a9c9b96fd898abcd047988a52ad6aa18e59b1b8518ab56557567555a68a565555969756159daec847daba768fbaa88ab291742cab555654296a2f58b0d) (k 8 17 0xef589dabb09f2adde76acc8d93659a864fd1946d234be16b740c81a6697a5691a3e8d8748e295cd52f8ba0e2acb32edde1df074d96e23e978fa9741cb785b3c2f53e3790e97a3e8b91748cb387a0e7788b2ed072ccef26d9e5bb1c978f68b9154d479554b14f8b31de4d90abd529175590747d1b45d6e2de16e311f2dd0f22d715767e13f1f4cd3743e6a236e9174b15e89aa72a08bb4b2c42ad6ee98b8bb33e064d546f3))
(br 182
(k 8 15 0x47cb4fabd2dcf308fce54328290caeba47dda484248ca3caf55d96a944ae4246a169b91786a7a85077af67286ae214ab7cdd4d50c589f7390da42d064242e5b5559427a6d96aaa90c541f63e2ed2b778e38b871afcb72ee1e4d5434ad411f5338588bb8e0e2fd171deab819da1deb32bcab162bb3b5f60c52953e8baf4b76393742c58a172b47c95c6c9ac5c8da8685a56ef09b7da17070244aa38af45d9aaca3294a42c0d9e21e9bcd503237174ade74f)
(br 187
(br 167 (k 8 18 0x9b71a067daf429cb338d7b231c658c5c719666397e38d62871c638d7a8d1de539665f8ef26dc626aaa936e307963a5e51bec6394f033bcb32fd7a9f1c61477d9c681b1ca72cd7aa51de47a068f97a839c65fc2c5990b504b346ce329dde5f98eb70c77d9662a2a1b1e068597e5bbb49a9662e34351cadcd55f546669ba5e455374bcbb244a19672b85a3e42e368b89b2cdde2feb8a8efb42e0e1194f96a1e4874e92e539ec484794f93a712aab2a4a8581b3c81a2e43caf29d175993f4648ca172b40d9e4ad177184fcfc74af56ef3) (k 8 17 0x12d4f5552aa454b748f0a451418a8ea4296a629033ceaa45555c2ae26d0ed25e6f67341456aaa8923454c5554ed9e88bcac4fe5733a683eb14a52c3755565abd1474fd2b6b45b93e8dc2895a9c4f98abdbec3ed032a872ceb0abcd043a88a52ad6aa23ef343ca0d54b5be87d8c5a0d56ea614c52d575267b567555a695596c8414a5aa728acaf0abca3e11f152d67b5d09b7d9daae83abeeaac288ab290b2dd0a62885b3d6b0d))
(br 192
(br 167 (k 8 16 0x2c440d352f4a7878aca36bb2c62e27cb145e0ef311779aac10e4dbcd6683abc41d1779a16528429e6a71e658abd0745d7a55b8c13659cfca5ace5190f352368594674af446516ad9568dc5de686adc236427494645565237552568b8cf35588539c6b15288bb8cb35e93f4dd1928e87c8d1738d1b5bbbc27e5ea6f0b4651727a9bc6c58cadde45e0676afc8ba0e27c8ac8d175e96ec70bda19214da6a2664ba7c90aed552ae4b8f72b8590b8da2e4651746d2321691cadde5c54742e0e4d57b57d4311c9e97f1942cef41c556ca859c6061365b97b3f1632b40c9ecd5e6cf) (k 7 17 0xb0cad3f0a3aa785958a896b85a1d75415955521eababb3d0ef3cd0f41e7aaac55170b5aeaca8a9073cd0f9e90f45ce6575712f537330b59eaeab2aab3727aaeae2aac7c4ae7ea3a820ea4698e59e158da1a3eda91f50d33bc93f4aca1a6efb26eb507797ad32bc42b1d032ad06aa56cc298a5ad0d9d5569a36b434ad1f676bb2127e2d4c595aab0d))
(br 197
(br 167 (k 8 14 0x1032dcb32665da3655c95d9cc729e06a3a3e8b90b83b3c4d50b26d9e51956578a89179a93685b3d0f5983d40c9ab3ced63bec45cab42d2f2fcc75e8a354d2340cbf1393d9d2b358885acc8dc8c42c0d9e42d6eef0a726e5e91a2e26d622bcbb46862aaabd4f85190abd5291f45d5640d5741e1631cb33bd175556ee308f9f6a5a7d0b43d379aaa6598a0a469bd2d0f55d396f51b8b833b3d1728e561175dc3ca728d0714ecf2ae06f3) (k 8 15 0x9ec552d55495a668a9398be149eaea96aab712ea4291a588b0c1d2b4de5a5062a50479c54a094ec53b67a27f2b4552daaaf421eb2a7f232d6868a9f696995644b54563e1414e70aa52d5159591540cb59ed74c6aea1f6b133cf3c290747f52daaf24bce343d0342cf3aa9614e499cad5b21743287b567555a69855c51f5e6ba295553be5b210ab56df67690b40eaa22aca42cb755565428b742d8a10acf3b56b0d))
(br 202
(k 8 18 0x91a5e96cf4fb115c2a7b2b27a76c7c96a1f5529b0d15d47d2ba0aaa4b533a68ef5767a869cc919153b63eaaa1a41d55969039ea1c95a469693d58732556e2256aa9b70a3bcfb5552b5e99d4f6ba5e59d585559094d86a6c4f465315555eb0aae9151892d5551f9092d86abc97976a3a56256cf10ebb4bd472de168fa2e48d2b87885b3e0e2f43fa1a9592b8ca1677a0e42b3e0610b0345c33e0651bbd7e20e8bac48bbb49a9074d89741e164d606cf12b51d9e589565197657bbdf62668fa5e8ba0e46606cf0629369f625417d9894bd4181af4b763841d4763d6b4f95691a2ec487f2aaef3153526e5ea0a16bd12b7793685ac4b895a52aaab771892a0e8fae2ae97b3f19b5be3e8585bcf61f3540c679c72b26a8cc5de74f)
(br 207
(br 167 (k 8 18 0x2569ba5e91bbd1747c2b63647d1771adc46d2b77afc2bdc65d97e5bc3c21eb72f5df0b1c70712f45dc63bd765597e85c0ced0b1579568588bac4a52ad762c4bd77bec519668188bb8d0728e8fbed035e84db8d6ec711b47d6645d1b2ce569191747d2339a6655d6725d2b2de164cd0b838aaa7295d0c9eacb193bd0713f4f9664e956712150b81b3c2ac8da168fa6eb39f90f4dd1f9a8b74fd3741ccf5e8cf4de56157992cce329658aedbd4fd1b8b8a745ca32ac8c8e285b3e06f3) (br 87 (k 6 12 0x14d434ed14190a5a29e7b151f6879de79877954251175ac292fb8a1b552ba86d941c679a448d5e9565bb14b5) (br 67 (k 6 12 0xd2a3f3d4552d554aaa5abadc4968b59ed744dd3d91e1463a0e6792d7d95569a06bd22abaa9a9693f51eaa8f9559bc84b2aaa6296b0d) (br 77 (k 5 9 0x21ea0aba8b1e68a90d95a5aa71a6819c7330a767a1e2469cb3d8efb22a96bb4b5) (k 8 17 0x2868f985456569ed743b4b7c2ae2451624696e6d2ba9e87f0c62a4b6aabd31aba8b595a3e504b5aaa9a47d2bae95596c84aaaca4298a5ac34256a514b85595154f4b5ae8aaa2b8516f5d22853bbd0f3cd0345d7a2cb3d5752d455553697526ea0d554d2f2c2a575d4b642314b559555869cca687e3aa2e2fcd35e8bf558fb45d0740d0f678ab858cf768c542de65b8a32ccbf34c99a0669b3d0b1a646a16b1216ab19eed156b722e95a06f33988c86a2e3bd0334d0b6790327d17799431fd0b768ef0cafb4ad7a33ca72fd564696e25a8ab4ca311569aec8aaab4b1e6679a65dd5c5ba170f18b332ea69c0ce63722e91847a9491274a727d9e55845bbce343d62859512350b7687142cc5798f342d6e2a285b3c67b4cbf19e85bbcb716ee32a68ba5681bcce64b)))))
(br 167 (br 121 (k 7 13 0x1254dc4f8b322cab2c92519e83d95553691f4cd1bb8943aecfc28e3e99a6e4f61f3526e2de7eae8793a51528e6abd13346d9e71cac11657d2d5b2ad6e718792c5595da3717085ace1e539464960e558b2c647142d9f03) (k 8 17 0x14719e91c6d374bcbb17667cac5597a5fd712e75526f2b67a5e08b5693eef51d6f0b47c8da565dc5c8da5622a9aa46b72f6165dc3c21a8b9debb67c1c5897a312b2a16794bc599065da1c4953e5594a5d20e4d4a5a3a7295ac59f032864ac4f92245aecab216068da3e8b82568b29d565ed0c55c0c7328c51a16b777afc48d664f94a2bd47559238582cc8d4795a51ac457966ed5d92316a42d44479d299cd41fd165ed0c908bda8a869a9c425691c0d3e5dbbc4d576b8937aaa570b12e4593e2166e83a6d9efb22e52ca37da0e1d22ea4243bed2347d2f45c7da470716653c0d9e0ef26ca32998954ee21e9dafb1464dc0d7a5bb1cab92d57496a7ac527a8521e9ec544d4d49a90a7906f978ad4f95685d5426c835195a42a957a065295de46a164d9ecaa8ca52a4aad28d62236639bc3be36839664fa9d2545d6ee3)) (br 87 (k 6 11 0x12d5750d3b42838525ea0de6429e93d96c544bdf677a1e7992b4bdad6162b5513daea1b650751c4551e67d2357a5596ec519e5f9deb5) (br 77 (k 7 16 0xd338d0f40cf317ac2a434114a3ad749690b41d0f2c4a52f4f3b5921a0965456ba8b12b4dd2d5292d6292f43e2ab2ccc2ecd33a8ca8a8aa9d51519486a5e856795d5c54a5c5034bd7a5593743de6fb2aa97a668aa5aed17e77ad44ad154b48aacb331df4116f5d458aaaf5714855d4354e12d5959e539c73719f2f26f0f12d908da5ea0686c1c1ed9e85b1df633cf37696bb3) (k 8 15 0x1552353d1173bf0a4522a9e915aa91796af4968f3b2aaa6d266c2aaaba933a695596c846463e614f3959153b4b59ed74ba92daaaca6296b0d1462f4b77194720da6485e6559034850d5d8aaae26d6155d15679c842ea46bd435f64b51f29a96c8476c3616272a0d54ed59490a3e8696b5d14190a5e8faab152aa86cb463a06aecf77a22e81ae26d27a96d744dd4391e14aaa72a6a5a9bc847199e31d5743df68188369af4aaa5b0d39885314aa9238a8b362af5995c5855750d4888aa5aaaae26d08a9ed744555d91e1431d0f52dc65995641d176991f4bd237da06bd22abaaba96aaa8fa6f212caaa98a5ac37b687)))))))))))
(br 121 (k 7 19 0x9eabaa0a4af92ce518a5a8cd49ac555307db3eaf2b14f4b23e7dd0c8aa57472567cc8c7c84dcad9f1b2ce2eca1a6acfab832ca5629879aa865999f1f46d0f3f058be4bd8fa36b708aa4a91cfd3e4f54750d39465235e84fa54879a89ea6b1f48df30f18ad9aa247d2d48d7a2a33d5752d48d257cc1c2553e3d90e254e95e96e5892d41d190fb2cca750d07496d64573f4b564a1a325bac57717) (k 8 21 0x1568719d475e9631f17ab30bd23e3ec546cb74dc5b8ad14f6351e469fa6e2dd7651d2395bbc629438da4659c5c4ad769196615719d3e91af5c70f1565997623e97aadc6bf2469ba5e4da563796e28e95c8dde38e1e8bb1c2c63e6396e9ba3687b2c17a9f4bca5ad6872c44f9627794abb176b771837b8d8e296a9a46f94fc5bb1d97071535e9662f64620f5348dc605357d7f5e8ce9194a83a7d76166adaf420e9f1bc4d52a875e94abb8b81bd7a4faecb59799623e8baf52f0715e9d252aec97b2c5d92ee35585712f47a46bb2d4e31164fb2d622b49f286a8936c72c4b32f4b525ea1b2ddafb1962c6254b559d44868b26397b431063fa861c567350954c8f674a6df6cf)))
private theorem closedC2 : ClosedState 0 238 (0x10001005000000000000000000000000000, 0x20084201c4208840000000000000000000000000) :=
  (br 97 closedC2_1 closedC2_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x40001404000000000000000000000000000, 0x104111c4109400400000000000000000000000) :=
(br 135
(br 151
(br 157 (k 6 11 0x26f9d323a90286ea4cc36aa576a35910daa86566eacaaadb2ab3fa8de42a755575459b8bdb6e27691759ba869590dacad321054e54fa5c899214ad0b12661b75ac9752b6422e559486d2546cb19) (br 171 (k 7 17 0x3724cea49a91308492aaae1d4854ea55d4d555348b9448eb2e5336112bb0aaa5455589a4ba1135d4e4459555b1a8a35c6921656545452055d316b3b46262566bd153586e24a2af6b397b92aa62f6adc4caad16a2a5854d8f6dd4565515555766e52e1b7915d4966ea3937a89279ada49b9455a64a95c8475ac689a4ea8c643acc328475d9cd7958e34acd786a8e13249de6afd151951e2759) (br 178 (k 7 15 0x1133ac75d14a5a86bca7eb0abaaaaa2232bcdd4ad5845f96e63a64c1ac8549a3614368aaf226bba6a2a4d1a2935516d243513ac8bad64d149632692267598238c93bcc6bbac9fc4ca8c8d5e7713f11354d6569a2863a44e192870aa56956519a8a144d6d24cb32bc8d744eb2566a2a1) (br 80 (k 5 8 0x2dceb30cd7169a295faaaf2256cf35cc3aca43732a39d) (k 8 19 0x50d735910d5caf2b4a4345135aca8ad71ae61af68c97f131826ba428b986265b648cc363917688b7186f3175252b4759a29198e992b2c1188b73cc992b2c1348b4d1443d65231376dd450a1830d1894d6c33f484afa329ab6d1718691b1cd10c37994549d433cd2344d325155a56582310c7344c3479e63cd134c94556582691215f68a36d13aca16e6555434955d26ea1d45350ada2ad29ac8519ea8f330c7b9aebb22eeb137709e68bb6c79a468993735d136d9074dd4335d2344d7636cc3a5937addcf8e4d55921a6ba42466b2aea6b3f21a2b33f89a6e26ceb45e874527e9ba6b51dc89bb6ccaaced1286a8ab28ccfcaaa8a92c344de8abaad250eb321159a1a6f3545c3474b66d6b56dc6515595d9ae3cd865155557d35464aad65b69191949e2773d59354949ba7f555473aaf)))))
(br 146 (k 8 19 0x57a3ea4a66a1afca4a4259b0ca2b3c70b32af999a89513735747d724fd450639a37354973515951fc498554702226a79d6a2aa4a284d5d6aaa8acac086798ee13ae3f89b8819e75c7d81a2e259990870d95578c87dd0c7d9e72753ceba4d1c930a2cdc9bb5d274adb653d66a9a86292abd15277d890b84b97185ca92a2afca149de635ce149cd175c5c54f1255ef2173a2a86af15e77132852859d60451543bcd5ea29989fb0251577605795d6beaf56cbcd5cc4b435154d4f1422bca79faaf4752d33b093f53d5150eca53ceb08fab75f65ca9ae3516d9ee2d75fa5d15474cc75d0e9323) (br 131 (k 8 20 0x49d3371a5635df6cf3ac50d337d9d6b7182638af519625fb0c6b98214699972b7639354cd9e58813ad733cb9344c7ba8e260cd5335d8bbaee562fcb90e25faed2b345d6304183599597e127752b5628b1b48c96e5fb44bcb1d8689cec276a798eaf2e66a9fa6e998d1305c69597e2fc9375895a66c1a8cbf2c58689d4c304b52fc5fae54f384eb30e6a1864acd6760c39acee32276ad95e75afc5ca8a99b3e3e11f5259f354eceb30e4ef313b53ce13acfb13e5fb1260b0e6a4291399867bcc5fbae3f47) (br 121 (k 8 16 0x91c4d4946471cd5330a797270cd53f86a7699a4e53c5bcec5b9b727384a2a669ddc63e22f274cdf6565430af3de7ea1c8d2789b0454c6b8fa1616e3899d70953a1c7c90aa3199da2e0f6af24d3b27657d3d4915f432f69d93b579d71f9a93b26e66bf085549320991c4a4e2561accd53348d7220cb350d1917e7da6ca991abbae67647ce326d4393b3c2965197f0d9a8c108986c86761724ecd63227d3593a66c3) (br 96 (k 7 13 0x11726e9593b51ea25c66a4ad13ac92b4dc91c9e92db26ec31c70b2468fa6a44d1faca92f7256a3a769fa6e8fbeca5a1661a6630cdb386561c29acacaf7b8c32bcf786836e7e7bc8e264cd137dd8495a6e8fa468985fc5d237193b38616565864cdf743) (br 91 (k 8 17 0x149595192b28c8a4c8519143549435942ec43dd7e6798e992329f88cd648ce86428fa66ad23e9993b5257190aa21749950e6b9d24e9fa3e9aa6e232b2ab2712b28551c47d199da8e8bab475a66879313793a3290a7e1d7372fcd74351950e6a8fe24a9a86618acad32130d2718735554639d66b99f439da6624efb2cd3336ceb8ba177f2324655b51e42a4a7e5254f4666a3acaeced711199aa93535950b9b9358f8bcb12b4912a4c85191c2a3acb3747d3f1f66196675cd435df659c5d0ba1dd444d0b2eda226e89aaadb6199e6b84ed8e5dbed0b4cd1330ceb35ccfa1dac54d0b14f35cc37d966859d7439aa6761) (k 7 15 0x2b2bca32449737515e49e2418659a84b92c6ea8fb124919e4995f610b9499427111f639722bca16185fb5cc3498bf47ca158ab4619a26388c922acb0c4658e8d56a14588c7618599728d18e68966c32c55a8f0a3639d65f99e99)))))))
(br 131
(br 139
(k 8 14 0x4cc55a165ab1cbb1c2cf1d6d10b96b9492e59e6089695a99adcb9256999c6cf1c6c1ac9e4718b72d496aedae60a1c152d75b95a33d6a14924e6a99a5696b5d76384d74fd2d2bcad2d58e0792a5765695eeb68a5496ae6b29734b57225a5c95ec73045d95ecfac9654b51f2bf123ad0b3cef2266d717699b1ccf17563b8c63c2cf3b4cbc126284af24ec6a196399aecc4ad4b0a4a56ae5ae53ac424cb95d95e70870ccc972e4bb13554a5aaf79a16bf)
(br 99 (k 8 16 0x15e67ced5f16e6789aaa369464c7a6f499dabe9511f23e764f93b6199eafa8c35cbb32d2b9dabef70ab26493596764fafc7babe6796e5c9821c45d214992b4c11a460d94c39dd64a4ab22acc3568953dd22958a4a6e61cae6b530af384d72ec32e4e99a8cbf3df1e5154924e96a8c96d64bf23e65bdef29bd04a5a66619d69f870a8a4f922acb8d332a6eb30eaa26ca3122cb30d55568cb6b8eb2a4bda7e8caa33b1532d32d76586572f2d22b44ae5e4797f3b0bf9dd15362669aa552d4bcbf7585fa5e51cacbb2b57227665cad1909f549975570856ae5194bc5198256ae2aad65870b) (br 104 (k 8 14 0xab4acfb3dcb733cbf25e9a93bab92f3f9462b49f9393551d3b50cab2ecfba2abc4ed1b24cab3ec4665ea0b8d5e569769113b53c7b5d9562ed1b2ad9e2dc97ab497a7cbb718cf5fae44fa9e5b95e0d3691123ee25792f3196597950d7e244a097250ab49da5ebb71c4c4ec995794e28d564bc4ce8e85a5e9f27689a4a99aad7621d0b1065daac42a7d7e24e8ccbd4113238d1d3b24d96eb24e5a4b99a8411f4915a4892e61624a91214ad2e6325b8e33accf19e9f2b467aed470f3554ae5e5e4a150e26085252e57ec3) (br 134 (k 8 20 0x5647921d2f1274cd2f54a54999d68dac44593e5053b4be4a625594649dd44e22dc3e89aa324ae4214715bad44e9524ecab3ed1b578af5a895bdd59092794bd72cf175675894957246d5e11938892b1b3a998ba92cec9fa674919e95a5e932bdaebb05d1b525549324a93a5a867676a4aa4992d50a2ace10b19da8ea093eeb4ae3e384b9498eb0b154bcd5ebf01d439ac8a2708fb75494f248ac2164eb384b71e4e24947129cd214958525579224e9a4baa4a590938937567525a49e4526eaa8ac3195889f13eaf2acbf0eb5149526c8b2bec22ca3248ac5322aa4d6ead8ac35915e559776924f4950848a65195256acb0d21224e9a45922448c656207d58a8b492c359508855a8a125f25624355cb0c979799d9895e497b8cbca82cb709412fcb73ed725552b938b14bd86c1) (br 149 (br 84 (k 5 9 0xa324d2f4ecbb0794bd7235d635152f4ed76cf13b2d90b44d3f4bd0a2ad714fe3ebf25a5d9f6c1) (br 74 (k 5 11 0xb121442922ad05dab4495887d50d25891765399e5a9a438a9242942569e42d469a4a245a99e99) (k 8 19 0x304b1175665914b450aae96d84c19aae43066aae95a7925a9aa2456ada4d5735119e5d972224696b9592fd75619d60c13cad65dcd5470bf619730b4fd249a8d71eea5a2e92cc8852b6b37126ab89d667a644ed2d5c860d753510a26b6765aae8fe14c8ea44ee6b6d0e1ccd56b215a4c98359226e249ca99fc58a345d9730ba49642c4c1ac8d72fcbb33cf224c856e5814b51f1424e96260d253e165355743c90a5098349248b1176c13482b4f24e983491a71215b7117e60d2512285511438f0a350d249aa172d4ec67c7d72164c12e4eb4c98c2d49da489d1c4a1216b20cbb0912b1284a72acb533d3249485cb5574ec286c292d251f5c9b41966198267d64b22c4c12d4d230c65976c133cf21d749c49123049aa7697b5c6bd6496a778b59c609f460a4a5952460c7d7208e2c8facb33d32770c333cc1a493281))) (br 84 (k 8 17 0x1332bceb266ac8fb939d6a7d045d9454dd9e6088b5fcec5fc2c2e53b79a364ed76a38cf3cc5b9726312633ee6999e6771462be967ba2c9f6b8af47c8b27d7e2ec2cafee360cd4ac9d65dcb19db122fceb8594711b4bd6e1a52f5d8b7588a35cb5cbf3066b7b1334b5416b9d64cc93266b72d4bab62b0a82c4b3c57afc993066b710bb304d2b8ab258896ae5a955559a0875ccd1f4b68e4b61627697adcaf2c4b514697ae4799562bdf69d9c6cf25a8f95ebf17e7ba8ec4b066b671ae719d64d8995788728c795c89695e9db5d7647caf5f9824cd194dc60a172da4d7427c57d257e2e479cd5472451b67d4c5396e5d9f67b855a76b72665aa2d1b16293156fb1562bd2d5b9264ce5ebb6b85d95ef33dd7f3f) (k 8 20 0xb09ae350f234912710e2b528e2ddae165195d97eb10bb3484916527a48f2a10cb5a96267a6455d335ca32585414644c90ab0d64da5056d0c2ae6837911fc2adb59464b2226cb1cce32ecb935c8ccccb5cc9021574cd965d97f59265194a8a13ed1f1866597e60bccceaec8fd1c4fd2f798cb30eb64fdf613a45d859d99a96d79a919232a8cbd471ae7d9961af595a5425fd6951e3f35bd91f3ec96c2cf312299d04bab12b09325a98335b8899a9ea292257a4ecb1e697b5c939aebf0af6797647c935f95924e6be25960a3799ee99d658335b38accbd192b2a7cb53747c1e4e24690217eb9b09121c5222492a5096a3acb52e4bf4c9593dd8335ae8b728ca72acb52e4c130cbf1d747186a2a9f7f14f49c9128aaf65972618cb47d7f3fa9861c2c6195f4709d20489254b1286ea2c4b52e9334dec23ccaf30cf760cd6929f)))))))
(br 125
(br 96 (k 7 15 0x48c31d1f5052d4ceb2b916e639428f92550c6d9ef2322ea0cdd5f4518e7b96e798b7234ad3cd5f3b22ea0857b6d592b27916e5d98ef711b7ba3ea35c8a0ae479265593ecc45053b8f84fb6cf73494245d232b48b952f316b6357c9c811b6589435051b4ad234edee13ef7639454c53b9b92b27c8ba56f393a6c36cd132e3e699765b8bb34ccb7bc4c106db27cd12cd6e5e4b956457a8d8ec3) (br 141 (k 6 13 0x264a92e5615a416ea9224b96b9d65464e3de63350d747ceb49d319aae2172d73dccf8694b9fd04989368998675d4c162a96b99e7bc8c2a5812e57926a92da5ae35cb52e4d175a4e4d66317) (br 121 (k 7 19 0x91972af15296a76a4892a632113f67525969aa564ad722dd2b6989f4ad87270b72e5ae6199659d3c5ca56618b72e498c35354ac3f91e5cb6daf47043659a65c9c62c44f95657ae4b534cc36bcfcbb26626a69ced332b32b9f8d72ec9dae4c3a39594ad3352c95a7b3c485494ed4793a6a29f2726aaf4cd6e1524696eaf4cd9e21cdb5c8b72c4cb69c7c126a2abc90a4a98a5ad726d6e2bd725d96717) (br 101 (k 8 20 0x13b35254d11d4aaa8a92ac2ab65443b2a55c8458a8a56a4b7124e90a6a9291f16150d1f9aa162768292a1c50b2a752ea42a4b3b33cd3692ea9295a59112928b39912742d22c093b42cab7916a13b6da4286b5c93a7cbb5885aeea42d3c6bd857122542069579d695275a349050962a1dd42111ac49744e9428514325a491f49c569873b1259dd4d0bbc9e4c48a78ef7558943508912c4a11476d9164f9e490dd46da7f4356ac35915a1a2911225f16e691cc7d9384895af72dd2389831cb5569233b13ea1cd55e49c9ac7dd699) (br 146 (k 7 14 0x13f525865c98f270dbabacb370b963c7ccf06396327549324c4a147d7218f2735ceb4c6934728e75a27530ad292d75b99e5a4cf2cd8613fa28fa48aa499639495ccec15e439aeb72c5a65c856b5d761715a56135e426d9eea9264b963890d0c5c9aeb734d9f17054a3d174acad2e5ae172d74eceb6398636cb92659f23) (k 8 18 0x17269986d72bc5d9a6f712d5495e5cb1c58986276a9224d3344c3428699768d176871a2c35788b9a2b92a48949942ad18e69a64cf2ae06954ab28bb5d4727d0a28468d5d9915790a66a928689126b947d5a172899d747136831a25c9a6ad27d3233cc335ca8a82ad0e256952bb5542e4c3568ad2a4715d8a9485494d5af57ce91722ead55456aeca4b5c30d5a45ccf5d9af57c989326aaf4b4a395a5d9374d5ae67d5d1fc4853ec6833134729ed709238aec57942ad28e31cc3568c75d8a9146db6bd5efe51ca898690ab489aec61a26d70ad9d8b7ced179390b9aa6e96d0eea4b53151c61ab485aecd7149a390b5d8a953dae4ed5b43b589ad94af22ea0ab285a4299d252d17656a8e6bd5ec2b7))))))
(br 123
(br 164
(k 8 15 0x15b4353d4b26b2b4dc4acada19e648d5f92cec4ed96a3a564ecad51d2b276a3aa6cb48c7da186d9a6c132ccf79c9d6122ea982fde71798a9e1e71f9d94336cad27c182db1dc954d5965499ef39393b9b892a6f4549e46af126589234ae4a4ac6397e58d0d5a42d2315a5d8eabda8e2bcbb2cd1b432832529f616091f42d3b5b898a7693a4695b0454afc95b3de6b91523c94217f2b257255855751833c8127cc792c8d37478a2c8c43abf43564b28f658ced5a2d455ca3bab3a4ae4a56ac2b9256bf34de64ad434dc58ae33b5949dd653550596d7)
(br 92
(br 150 (k 5 9 0x932c49da263452b2a5472514691a172f0a36da2e959a31b24a8da5e99159aaa8eb7) (br 80 (k 5 7 0x4c51f48c3aaecb70b326de64796ecf12546e56d7) (br 143 (k 6 10 0x15d2a50d2dc49d3b4adb689966d12769190d9792b8da4a48d5ad708ccbcb723343495b659b1c79a56bf) (br 87 (k 6 10 0xc2952584569333726e91c66badb22691a769792f48ebad10f3929465b89f24532234b560c349da4659b1c46cf3988f392a4717) (br 157 (k 7 12 0x86862228b2db31ca917e89a56d12564dd2b42e5e2a5e64dd138d8869a3415a64a771e628e5e8d9a23059d5d4ad265264d143494aecac596d92b48d2542d8e13258d4460d04bad661a36ccf2dda25b0c6a8b255f575a093134702c8b921a26bc96d22dc99306b269) (br 171 (k 8 20 0x9923d2344c8993c54e8498a4a9d5b4d126e92a476522e85a5e91e7498a4a42e1a68e04599252295d2c8b7305252661a515a22d5529311b494da2b3852c8f328cc14961a44d6d5655244da20a51b24a4cc346396a4896498a8ad113aa9498548ba36a0a169191792a6e35d599783896e451b6639646093292c34a2b44a94988c15a9d2d5e68da4a31d324c5596096e3128285a4648d2b45e4a54d2397a6e36cc70e29291495ab2ae964929330d344a9498fc95a5e4bc9e4bf7644ea6688b331ca94344c95b53344b7499345998e1dcc72cc8a4ac63d74b22652526e97a4a7786925368936896c85a2649a5e6386d98f4118f315658251d3212671264c12d4bb1b4a97996e69) (k 7 16 0x8688a68cc51335d452a24c8a22a5c21c575306824beb24d15a608b5274f32b532311e68da4a13edb29cc72ed823cd32692a6b0a369b835e3258d0d3746e5e918e144e4b652624bd37ae92fa892f4feb26168a4fd5d43683b915954ef61e49722e8a2b4a95a922639464bd3722f2548ecbab11750468d84f398941928d1918d797e748ba569296e79a3697e3c85a2e8da8292a4781)))))))
(br 172 (k 8 17 0x8524d1f548f251d555b8b74cd0c2273b23f1742e86ad09dd0d1f6d8bb958ad2ecb12dda685cbc132589f44853550cb4c7d525ab85312769b166af5f8bf2b48fadd27698548f2bf6b85fcac5bc9d9ef30b2348f20ee4dad4a329cbf2dcaf4c899625196456158942484a0c7d3528e33ca72c5e72b14754e576145834936b5234b7171625615a95e9109b5a94e5b91f57a647913224ac2b11ae4893657ab5b6284ad47c50e16a3a831351467a3ea0a26d72bd6625eb8ab4af1646915e9963b2c4d5c29d854bcd439395532238b52aaac2e149e560a379ac65da5624cd41d1144f9e49aa4e5926a2cac39998855656a0a8698ace26c1) (br 140 (k 7 19 0x11b12fa39e610b4bd656e5964291e40932b52b42e95ab2adad1488aea56ada6ea7aa2ab90db2cbd5f16555cafa1a9ea5cd537310cb4952d95a7e8d95116b3197aca47ebe1e6a1a4489204a90cb38a74b19a869ddd6d91b5c9093150d3f4dc98abcb095f255968e32c96d0cf3858d391c4c5b97e05d4995e8fcd5215a8cf4bcf32dcd31a6992153ae1151a1a5a8d9e6928beacb314b55197a4727) (br 84 (k 7 13 0x18e4ad255a5365b6f2344cf48cec34ada3e97e5792327242b09254aca31a6f346f5256856aecc74892b5752d4853511e8d95b374372a3ccad46edad7182306362ccc72f3174864a485615a54fa18c709fa0a6ac135c9da964595659afe3e1429dd455d4b5252e35562450a5b6148656e125a344d3304d2de9515a5553e835eae3f96b3f25a9dcac5a57e69c85c224e8daf2ccd456958521b692313) (br 180 (k 8 18 0x12289b44b11225993e3e9025a9314dd0d4854258e74688d19aa42a0dd41766216b31a0a8a16e5a84331384d79a885cc54f908cb9b937898b51ad844096268c9426ecb2fd1358942274c72c4a19296a44d5a8906db2d122c4b7225422256a245a25692444889929250d29aa436dba95a5954470a6e9da9e93aa25161a51c58cb329da263a44579a64d922ad27c6797ef3988659a269cc51f49d3b8993b44e4a99) (br 188 (k 8 16 0x4dd1b4952d21a245a2a28ad306ba4ed17b6cc42b4956d89dab5a955571688c186d44102b8ab4a1a286bab6bb211c230495284b57984ddc289a4ec1344bf31d3e31d226b92756a246b8ad27ca133d221f4ad244d74492421c9f5697e60aa240ae23052123491255c25147d5b431d82e14496445d3b2b413b6598ed156a449f09d196ba4a90235ac133c9186bce625864a9693b27c2d61af328a92ab6a2515254b6e299) (k 8 18 0x24a8fb8495a4696a4b130fa70c9c54de68ba8e9a8579c35d97a4a57d954d6c231a51bcd1bb6cc4495c289dc493a8a389c225b13386c22161c891148422447504b44579479ba973528a8115f0d0cb2bd6a68a5456a5a256dbad988a292296c4ce1b890d4dc609a24956e69a5b1315ad71824eb84a292532e8296c9d1247ca2a63131f42066291384a08fa488b52b5ae708d7214e1b0a5a892491326b27384d716b2125a708d1434954b56d4d4689539ae057d13e3452279d954598a64d2514713844293e3a9022452b6893a196d134cbf2055b315c448485a28d1928d7aaa6a96a24f389))))))))
(br 133 (k 8 14 0x6dd1c6dab447a9ebb27c27cd165887265a6758cb6dcbc3a9324ec999790e5c9e73f0ca9c36b659378d931979e62775551cad3cd6e18269b2d2f3ac95bcc6591379add3f2726eb290aa4a9ea39193849b30d963453f51cad1a69312730c93699d73b0d136e262ec9f4d98670b2c89b1a5da8eaaa6f2d9789da572f24d4f38ccb292969973fa18498ef0d2049f2a5354ad2d0e165a5a25e5dc4e7698a922758624d733f79afc6096e4f97638c5da77435f8bb2dc5cafde61824ade68db85a626e59b4cb9345d7170a3a1448a565dcec4ee569ba324ddd7575cc71aab2d9792d2dca310aada186d9465f9a697cad71292aba7c4d972ad6093f4b4304894ce5eaca8aaba6cb5a5f270b2bc8d244b8596c7) (br 134 (br 139 (k 7 13 0x16e20d2b60976db106959765b8e171afc344ce5aa7e45982256c16db1c7088526495344b56db3c49c9f60a3627d6e57b4c48d3347844ac2d34cd6e2d53b21636d70a4d2cdb929622dcb52e4d18dbac9aa368fa66989251c5724cc9726292a969fabd7e2fca15d899a62d750d1f15e9893abf2eda64bca4cc42bec29a97966662e113a5aae582f3) (br 121 (br 107 (k 7 13 0xac9a5790e31917e5396e7910a8909f5f9a659890ccc9dc4ca0c6d6ea905854f3491aa95b85faa56665a544959691119525611a959524a496f612939d2e8a4e256132c925264ab10a9184891a4914293b32ce2526c2b51414fe3ea49594648faca4bd3f49e24e2575315473a4655d55569544b4aa24927f49ba9695448fa5f4f6145496ebf4ae4ab9) (k 8 19 0xa0cc53b495334ac46d5e34c9f8c64eceeaf438ce28c5f90e658eeafb3871a26c10a33b95e42926bf03b97e5092ae121c9dc655ecbab8cb44c932a43b90a2ed5e65926bf4b95724ccb07926cd34659630d452a4b571a26af4fcbc0eeaf9782be5ebfabd3c90a569aa6655cc332c70ace46a32ada9e89a8654abe5ea4d1c6592646c5a97269976db254a957a9c2e666b7119579565894e232af2662ad5e5a5d6a928c9da269d5f84cafc715a89722caf4cd192fd6e1245ba32991c3255c81c71228ae1bc9734129f49608254af1f5624eafc505357089ab86b22be762be8ab73042c57e50bada71f27616b3baca8a2fd2f58d4f15e5da57595c84ccbc95a66b9988791a4af2849526457a3699a565f966a9132b94d8a12e586cf)) (k 8 17 0x4bccf49c1d6aa24ae14fa5632cb54892b4d64f1f15e4b95514757c9db61c260b6e3e20ce35c4bb5b84ee8e958af5db6d9e4ada71b112bc8f28c9621c51f4ecaf49572d725e8d89f2ed6e2cb4748e4e27d274cd1b2463e5d470a4e5496a712142250a2a4ba4ed2f224e2baad6b70931a4af97d842fc51d2fab95e9daed52282a8afc2be83854ad72b4c9424b1f2bd6e5d98630e5e2e4a9194899dc6dae05ada68e91c9d1f0ea4fadcb4b5d962bcd1143695e42be5e55aa4791951d55f97d64505514ad52acced23698aa976b70d32de5ebf0b53a92f4f922b1c7c91c9dc71323e48d131a2384a927d7e69c7c9d92254572d7172639329d947a9c9e4a23e991e4baac3595245796a6b98e93c8c5fa5693cec93d4cc3659254dd4f0bf50d4fa3a6b275b82cda265c7c5c996d714f6bade36eb))) (k 8 17 0x35d2f16ebf2963697b2af33272ec4f89f2ac9dadcb12d5ae52cab5f89693ebf2dd76a91ae810b56b9c65d8659aeb99571f48d3e8b0a95f899659769513e5b97215e4ccfd195f9862a5232e5aeb314193a4a98a5a9d855d5f474fc8b2dc45c7c2553f0c4456655e25d6f276582a55a1646a92abd1f1d6934ed7228e1125c95a59aa5438fabc57c9c9724eb76084e9525a854cb5314b9733f25eb8a3e2a47f2d67eaf25e92a3e96bad7e494972ae4b95725d5f2f25f472dd76db05792f57a0a629da4617eb68b270a87592245daa67e24ab4aba9893fa0a76bf0b7579d6cb8f88faaf41284a28891659d5e559a0a46cb2a6a0902c393c8432dae4fe769193ea9a9e13e609b6619969728c65bad1b97a4f2b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x100000001404000000000000000000000000000, 0x115551c4109400400000000000000000000000) :=
(br 133
(br 141 (k 7 12 0x1f32f3cd3f0b9818ad6d935689f327166569a62d5b66596f1f25e166d34a8bb34cc12ddb7171726287c97296b14d15d8c15b8294b7b49f25c92696aecc16d961304790ab235222450e3ebe456a6596f7) (br 121 (k 8 16 0xbf0ab759235d2a6314c1a4cb42ba51a94cb314b981967450c54392a9e84ebac7f25cd364d7f3f172b7075adcf71422de3e65cd53e2aa52a6ac30a79ab04b92662e5462153560adcf7688aca7a30c56b2e5e4a946a73de072705cafe7e2fd454fe5e5151f5381824b98671ded5153d6460a64b9938276a55f98265a6aa2a64591e4709374918ab97bcac664da0f33f22eba408691e4994a842bdcb72fc3c93295172488d2a5688accfd6757d474bd2795c4c4b5335d9c644d665b9592b335514f74bd1360860d25791e43dd823c97648ae58a21cf714a75adc7daec3cb15a62b499254c52b2b1a7e25d3256666a28d11149520561b494da4a949f982a2977131824b93a4ca6c36a66a2ae57f17) (br 161 (k 7 14 0x3e559525962e4a55fbdd472a2a3a7ea7172a492f54533aca8eafa7ec71636352b605ee63b0e3054717eaeb0ead51606304b79985baec910c74cd63b2b36a2ab67f174b45fa5ea393f0bbb2b45ee3dcdb4ee2f1317651d8f23) (br 151 (k 8 18 0x2b25cb1c292c72d6aaa6a6b512a37b17da8dbc9d8569825aa6606a4d74aaa7b3f1f2a4d14639a66d94524596f70fb38d639f89ad95420c7439c2a695b654d54535ab2a9b470ba5b95aa6d569225599344aa8e3b2a8b3f16951f2ad3a9b3529aa2973aa95b49658d328e33906aa95aa718e9f2caa294dbf94d2b6c6aaafc2b596f781c9c32ec6a395a3e475d1cbb0f965d8c5ca932b638959f6bb256adb1cd37bc8c7c869946a2a4ecb17651a4d7eb9a77131d6608a7e0ce1b18b4d752b2e5352bf49a284c95aae9f2a496f55516971f176264f7aa87cd353bb1955c394d53ef634cbbb7955526d24d4b90bfb19a656c0cc6973651ef49a28bf44cfb0ad2deaae39f8ad1a6639c7032857328aaad264f17) (k 8 18 0x4c98b655148ba4735574514af9c3591a4afda41d4919aacaa290a4a9425696a999384898a5a89b569c32748d8e28f3f1e49d58ca34b440d9354f2ad3abf2717e63b85138f8caad24cc9d1f5b8b721547595451a2f71ee7ccad23b0b2c3ace3206bf085a485ad24993e60650ab413f35ac96736e92524854d5a2cb9385257242a0652afcd32565ca7693a26c1145a797e2654936e4e4acd189b2dee51c2d6922d5961994d6fecba7a68a7d632b583273dc32d7e197274f881c9cb9b3abe514ad32c9f7bcad8e344bf51c0a1aaacadba48a4a95556889f51cad7ca6b275b8b926693ad45c977654d5450f9998bcd96ba524a1939792e68aad0c73ae5aae8bf5be66a2ade2f4d)))))
(br 129
(br 137
(k 7 14 0xbfac6aad9caaac7870b5b1aab2717f5556397a829dcfc5554d1a662d165e186699767598b2f9fd1c0c33f9d6a2d44d350cc597cdc97a8232d2fa3c7c1a2b93e4d35693247caf6091e2ece33153f1724e62aa253543214c128d0619655d8397c9c9b34cc54f92f55d3f1720ea5ad352f7cc9d6d2fe8bb1b4334d5a304ad28ccb5d86998b2f49e56bf0a6b052546d8a6889daa32550d7e5992569996f7)
(br 141
(k 8 17 0x70895628993ce6b690b93fe345298a79a6ab1dec69a6a62a44659867990ea3186b527a3789960cf397a7e18a9128cb53cd5e0a32ad4ec33ccdb38cfe13553b0c9cb2ce334d0e25ec338ccb3cd1e1972f5fd4f4b49a8c54d5225aabd2f270e197a8234cc532c97a9c7c7da56ad9c650c6296b2f53b1e0b597a9efe19671cbf0e1f695cbeee21d2b29ede3cd4b4f44d4c534eaa958cb5d9e72fab8f317679a572f2567994f4b25e9acf67e2aa9eab7351e7535063e554a9a473914e6197268a3ef34ae4ecf060b4ce3176cf97857b050e14ebb2d4c114f50c7f5d9825aabccf6dc5c9c8b24c9724d42e4912bd1a52956c55d8bb2bda21c29aaec5c976d16d95b1674f50c9cbec7ca725ccad9e18a5a966cf36cab25e9aa826d9568726d96f7)
(br 139
(br 121 (k 7 13 0x12255b6c4d66ea185790ea715e4fa729b698494752551a9b68aec9391f4dca726e6a15e6511555b290ac109b244952947ba7c4da9d765595e75b149a88d21491204a52ad8a359a24aacc07358e5edb27c56aeda66285298a4e9826914a4f9e4994d89d5b4c125cabad2a2cd57226b45136559fd5ebf) (br 96 (k 7 16 0x4d55509b50d8e539f65d9c626da72f14e3c9043ad5e5d18e5594e5997625dc669a1c57a5e4b9a76709f17d369d9f65595a385551d5434941b5574951a55902c54d5762724c93e9b49da6f71365589b2acad6391e5d89b4b875494b54d49aa86bb57b6c2acbb9a93e36c9f2ae4e6998a12f2f881929169f2ed362655ebf) (br 86 (k 7 13 0x11e57d0ca1b8449c8d6d92e719561ef4309546a6d76d12ccb529eb795e19b56cc88a2bd2719cb195f43978b6a669b092a28f65269a99d0deec7081248b22bc9b3c8db1329514d27d36f763966d31f29394a5784ca944527da6bf) (k 8 18 0xd13e4489a27ca947525469a4e3a9c23452b550bf529a34517e63ad45097e5a95e1a29aae5593e6c25ec7cb158d5f4628b5295c35d1ef459c8a12969a14ab909d418ea4fafc6397eb54c8db344bf1a269a64ba314c72bca50a55ca64ce31ca52d44dafc4f926639a65fa64e231ce31c6bb176db1725db3cd11723dc9d5aa64f72f1665f92aa296a31cb5314bf97a140917bb15767d9c6638a5678cfb38a53157e177434d5b649d3517e5c9668325e911b6368b33927d322ecb32fcc52e86897669bdc6398a5dcbcdb3385f97662be43166445164814d4e2344cf1ee9917257976db3d857bdc6398b2f2fd0b25))))
(br 146 (k 7 13 0xf9b1a8aa59632ed8f2f0b94e58e2ecdb2bcb36884ca729b2bd8215f5b4dcb3104535858a4dcb35256769a6af729eab9ee689324d4c55ca72cf1f2918a5245a6a0879aab419385599eb9244679ef2717356db6a99ef3f3ccc1969979ef635fe6b1f) (br 161 (k 0 0 0x0) (br 147 (k 7 16 0x5fb6d5314fb5a565668e2af595e549a0b2c65dfc32cdb3acaf6094a569a236caf5c8af32d9e62bcc3152d1a27cb1e5195b6da93655168f390dba78488facb34ca69c2c3978a36357b1e7452d55e32cad2d4b9314f33f816aa7b39f6af4dd9f25b4f5bd0e30cf33accb478f336c954bca34f897d8c97d1c9e9b64fb3e97ce58e7b845956a756c30da29eb2d9f23) (br 143 (k 8 18 0x4fd1d631479a98ac6aba750b92ac99385b61f68ea0d552b0919a98a699d6182e34ad3d7093d2bceb346fecb1c269ab432eaab18cf31e969ea8a16f5cf3355565a559547153aca7ab2d8cb1da45c84e99f555fc75d8d32265835d5166a2b4cb2fcc1384cf698cb28c8513e70b058b2f036cb3aba6e5792e53ae44e9965195ecf0aca75324a982d4afe6a2bcd1294ad14abf305a625656b2c60acc5a66ab915aa294a57b4dc22fca51c260d24609e4b962bcc595c2524a4aab995758a514db52d3d2caa2d1da61646d346b232cbf2b4c112a5969236a7aa2b8432cebae95d0e782369c2a4b165e315f339) (k 8 16 0x55c65ab6cf93e7dce42d56f68c7d5390ea385ab2c9bb3ae63ae9e7d858db6c5976b58b565d9cb78fa9adcc9c972a4cac51dd63ed3d8f2f2722dea8d749ca934d2a3654d4aeaca9a939a6b1e5e5053b10e4ca77653cc68adea88a9ce54763d356db3cdc3ea5a1c262ce54d13ef30f95d98e6fc78fe34c69b14c11fefe31cbb304f35784cb04b93e6de36cf334c4d8d6bb0b95258e5dcac629e6579b7733ee5ef714f4ae5e4aca7cbd46292b32e4bb2bde65245ace4994d596cf))))))))
(br 137
(br 124 (br 101 (k 7 11 0x5aab4d327c236a24d8bb6998a5bcbc2b49f5b8b56dc7c719a269afc499322650e5585faacbbafa8e2b4bb5bbdc10a4a8eb61208bb5b4b72985db4cb724ee6958a896f55215430c65bd94a1c955a10b3d4ad8ad7) (k 8 17 0x7bd449b49c61a14939f68b9eeb5554428b1a868a5a98aaa8fb07e4ca2e9f17e5a986ad093579a6254a54eb5c285ae49a2ebbab84cabc8b97f571ae699c68524d1fb5899d95550bba9a8eac8fb8bd5ec2b717e71a2e8f9ee23ed738cf70f73faaf3f17252d15335b856b5cd14685da76f71171054252b5c52afda638cbb30cf735cbf629174cd3651d5754c2455e36cfb3035fab9916c58db2d345790a35e3f41122ab9af4593c946998a9d8d715ec51765fb4dab63e8a27aacdcca0a7ac4a8aacd5e4e5546368a9e8d7314d3aad5ea32f056b5d428b8d335dee5f96351eae35c2aead5153d6bb0d0a9dd0c34e5e30cc53ecd34ae4e8f9ef1b)) (br 125 (k 7 13 0xb24bd419fe642bdb7530d72dd1f6dd744c9ee8104eb2c65ad5b669976951eeb316e2baa2da5895e4795658228ab76b9761b75d0ca4d9b5731711a369024e8af4c90a1e4994a8b95282dcaf42b5252a6425e254cda415eb75444a3cae68ad1) (br 121 (k 8 18 0x68a146597e5d94248a54c11994e942176714ad54369ad4092a306ba494c16d8b72fcc16892557527514c18b89d1f4b290a6d294244e252ec242a545293fb298aa69835d346b22556d53565344306aa284a53164a346ca344a53168b69c49a4b2a9a60de45793a518b4a8a3696e973ac7f214952bca35f9430fe4dafc51adda21679909112b44812152b0af22d2baa9d45790a959a2956588bd74815148560a645f9a20dba99a28be656e5755e60917145ae8b2db0c5aea7a95091a28ea4ab46f217e5d986116ca62d74aa98a6d04ccfd4baea544ab46b2790aa929222873f26d1b54422c972d946a52a228d4b95154750db4fcb3af8af4d965bca874514b70ad2a8d54c5ae89f2cd172ca5098b597058923e5098a92e64da2dcc48ca2a8ea52d5c46ca35b8e393c7c92ceda2b9) (k 7 11 0x265592e4a3a76918b732cbba995348d3bbdb44a6a469dd7455e8e65850aae659a34792a76a1cfc689662aebed15822f2acd7481a694755cbb172ad3053ba185153bb4b45992064b171895669a65a372b))))
(br 124 (k 7 16 0x95d5d1f679a62b4b765cbc9ba3e938ad4e5352ed6f4b0b75d85696ebb2cc5d96e954bdae5f93363859a8695c6d9e17e4a9ee97a64515ae99add1b69869a369fa4aa2a4f2f1574bcb921d6e10f652d55556d6424e992dcbb2b54a294c53e972bf718255b53454aaa8bb244d118e68d94955555a5ace54d50c92a8a5acbdf7174f4db) (br 139 (br 123 (br 76 (k 7 19 0x9b31cbf2e49109f4d92257863ae4912bccad115e1d0d10a4a14d95e3117e3389a2e4af6896442f04351725795b5d2044ad9e5f98e1a47b4bc428ca4ed943dcb5a240a945694215e2552859b4c56b1eba2958996a545fad44e57d3134d5a5a20bf9cb5268d9451f5b615a4b4e64da40c9418e40a94b5ae8852446524e5794a5e50a92a9ac4895a3451224f859b04d32fde6a391f4ee5735) (br 92 (k 7 15 0x2d4568c72cd8a2868a4e4c5534adb296a314b5166c733cbf22863b15955948f88d2b55e2bd1fbc94345554b5048f32b4234b732aaa629c25aab2c118846994752d3552d4b35d17e36cb32ac9f143a2ad2bb2fd824acfb978db22cc727cbf2ad5a2e6fb53cad2fd6e2565fd15574cde7491825393e559b63049722d6e6397e6d24e1d52d1b56e2349f928911149d1b5554b6ca094349e4516868a2754ad1) (br 60 (k 7 17 0x9d2442b54a2b4a1a298b5d33a42afa595a12055a968ad316ba9510a4ab442fd6e8d91e4e9825686938426cbf5ba36a517e9d2b52a31cc53048a2c846922c5304da12a51245a33908d95aa519485315259ca6b99042ce5a24b46895b394a9029ae24594da52856b2a7988aa5304c5ae857a15556895749e6b590234935d98e6db04b72145da849527463976ad2fd3636c6d8ada2aec5fbcd5f49) (k 8 15 0x16a2888d4ed8230b84515275645ab85825f85168abc3891a1c23aaaa714e98aa48da14a439c48d315491b4952488d274294a2c4925a2125688e52249ce147caf35a8560ce4d089570848b455557535122b5ac891384815754525525bc959206d210a4692a5096ae12be925904e94a68d856e2dc9ab46361766997f61675e6294b51a8a1244b52e88d9b65794ad133cd306d5094ab72fe4a0ba812747d234515767993e9b49c46abd8228aaeb04850bf5da8e95d0d4d1764fa572f142304d14690a4ed8a4ec949a89aa56c14951a4292a4cd4226da2f3a4868adc6294af30b513b5d9a335555274d87dd5d5ec1ac86997e42a4a9d1c29518a911369290a3e8beb3ad6acb496651a15ec5154752aa9daeb046298e25c914a88acca967269)))) (k 8 16 0x15a429e6794bb6ad115a6091b5d5242aeb72b54d654f2a4a9468a9a4388a244993694aa4d54b51e73511f5ceba5156f176929a9499fa4e2eca4abac13b84f94ec1176d33688fa934528b4d5f45521475554a516f35688bb305032f0496d5ad264d12d6720f24c8933950d5a2ecd12cde619e68adc4c9a2ad0d19c95abb2d65e9508335d6e568d12cde66089c9aeb74946997268966f31a240acac12722cde692983ad27234cb9344b379a4a2bc75205839b348c12b6ee1a6ad3ccc12b860d5c7992e5b982d323ec71a72d29e3f93557c9cf635a68ce463aae52d959529240c95352f2a4989346724cd146898e60c9d1a2e6799c75734c60cfc69c9e5edb)) (k 5 9 0x16a991e49d4ac27e95cbca9d3541aa899296b99ab445192b4d5eeb3))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x400000000000000003004000010000000000000000000000, 0x4004100104101d4519400400000000000000000000000) :=
(br 172 (k 8 17 0x57ca915da3af2adc8c16ea1a16b529eea2ec7c4598629cb5ce861c1ec2ba8b97d93f87a2621671becbaa9cb58684ad23a4aa61f7495cd1f9d8cbb07496d687752b6bb212ea43d5a9591341d0361aba2a5756256b4554441d1347eaab693f41d8338caebdd2151c7b9c6a3cbc52aaa4a8a76c58a5ac7e1a5768b394f44ad8561a66255134c8952477530499ae89794395a7775114c5614a586ada3167b1912a29cc33eeaa176a24352b57495a5ec329e322aa7d244b6ea4a7aba99987191c5368b23e8ea34e3e57926b90b96798665a84aae0532605734bd330c0ae66d1d5425792630d333c8eb54c853d2ae61a9e99c66c216491a5e2aa8bb912a6e5524e93d3a87224905612566dc6424662e4533515552c8924cac38160b1315) (br 138 (k 5 9 0x99a5f555753d2daca96d28a758c442d2faaa4b9dd4aa454e4abab3b69175a8a7b19) (br 140 (k 6 14 0x1b49ca443ae72a8ac209b39586c6a5097d3c819ef6344e72ca95a4c939bad7452aba9530b6d18a4ccf48784ce9f5381883c0e762bccb4ee2725) (br 134 (k 8 17 0x394c548d2f25f753041472d54ba55d466b963616f4710fa3d0ca7d25572ea72d7e3e4ee56314d357d8b58d1397ce499a5e0b552b7a72aeb1b44d2b9cd848f847c62269425ca974a4a92b33495ba96a72d74ba844d4ba52d553615753967351554a3aaa3024cd4351d0f60513dcaf35d5c8a988d314b7a3ae41e4b9ae96aa59c834e77335d50f17252ce581a4c943c82af3bd2ac6de9ca5aa94913356d9c85854a66ce6baaa8a193b58e7325675755b4e55557321) (k 8 18 0x14528ab0abaaaae5c9179a2ee439674aadd428a555c9645b59daaaea2b79218689ab68a8966569179aaa8aa912f919495152f8f9474f5692f6b5a56d9abe4ae8e5e5494ae4745246a3a669fd3c95a673b8393f514e54ad212424867652647037ba367d8afa46a3d14a1a8e50e474f87827b45a198a5c9ec991124c8e4bca452b276a9da627250a1de56da28b55d495516ba4ec4ee0f5351d1b3eca3a470f2a69d92295c4e4b39)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC6 : ClosedState 0 238 (0x400000001006000000010000000000000000000, 0x104101d6519400400000000000000000000000) :=
(br 134
(br 138
(k 7 14 0x10f5c457d1c51e4e345412d6626189b30ed628e4fabc85a449babb2c5b531465455c6c25c93b4c4a8c9cb9abb042bccb4b58616995aceaca6eaf47cb9a297355c87a2eaf1a25aa1e85b2e625fd472bd2d93cbc7793ba38b6b0ee254468ad68bcc4b93acc39586596a61da4a0ae5231b1d62aea2ab29dc5d2f47e564aefe5645d4b9b4d8d7f488abcc4eb3128ccee8f43)
(br 78
(br 156 (k 8 13 0x2bc578d35916999a3e7b8f7546b2d713b99ab2c31ae2aa5fb5caf30c6190e57ad4d36d141678895f9a240d2d61a9455d0332c7999933165a958ab68f8cb7ba448183556d624ed516752d56d0367875256a79a24524d2f8f96d24e9de4666b912f30c589fcef2c8c3388f2352595847115629156d106a68ae4ea1e64a17275134512242a4b5515a44d11e5390f134293b972691512cac2149a25c9d45794e1496e792283a9123cabcab30d4acd) (br 180 (k 7 13 0x2e4933346b8b93acd7ab8c4939d698ab256527b91ae304cd26671afeae6912e60a66334d73ad5949d94344bf188f73492550eca11ed72449f43f7211e68d5f5638ee6af0d11a27d98643923ad988915b5316b99aac90b4ccfb2b248d964ecb256999254cd437591b43edaac8d132cb75d4b59a2c3c6c724cdaac964f1f) (br 172 (k 6 12 0x15140d0b4b52347c87d842af2b7ba06938f78797135cf796a3f2f2063dd0b65aa34d1ee939aeaa8cf3dd1f87add43) (br 92 (k 7 15 0x5d44be9e9dadb710b7534a799aaacbcc1494b5296e39915ba895750f3297e44544b18d4b5294458d8616a2deac422b348fb325add64a53e5fa910b47dbd8da1e4acc14bd430d75399ea5968fb12bb59a31b0ebb2b3b25534c1a8e24335ada8a5b411515d59967a1731) (br 212 (k 7 13 0x3dd0b03499a52d8e8f6114ab1d94c8cc44ecfa47d9aab96e1d4cd2d597512629d92fa7aa62d6a375283b12c2979972d155b096e4cc99d864a33449e8f616583ea5b273ad6d52f2253d633ad25a092523eb7296a240ccb33cf742d415466399) (br 220 (k 6 13 0x93e5491294cd35c93a2e96db4eb2daa7dc43374a9694f5b6e389504928756698b35d3b53d7152d44879575b5656f64e8d90f35ea331) (k 8 18 0x1955b41aa0696b348929e758cb99860d5caaa9acb9380fb5565983274952324492a46cd8195596d846b9d655d4d93e44528cd44852689a50eacd2e6d29f446eaeb29269da9493ae691db4b9a06ce943ccef4859ef2db0e24cea16b2868e943d07f6ba568793469054cbad6b5ba91b43d6dde8b29c6a7c3f62286d090fd8d94309a49def59d33b4d584ea0f7ab925818fb17f252d59648dd451d43aba06b9923612aeb99236dcccc4cca5a049634109a18892e45ad0f226b3a0a96a3ae26620c57504dc4914151968d9d59a504668f3250eab752d4455d036687d33512968f71972719a48c0caa9d72db08c32d493bed25c8852ada3ea24cd3443a96524d3b528cca94d2294fa6677ab68f742ceb96d87126c682312ba8592282a46ceacd2d45064a5ba96a3c9)))))))
(br 88 (br 92 (k 6 12 0x2369122c2e8fa46abc309223686d6665a4bd43ac8611b6322671ba897d4b52f3ec67a67639ca9a7519b2508b668cd30dbd233a5035455183ba7229b4a95b355e45) (br 102 (k 8 16 0x304114752d9035cec61d43585d8428e4fa1e5b0c64da5b6325b0bb083ad852544892a7d5543d43892362369596c97a376342ec292ea45549ac8ac232d03cc90332f5253d3b20657a768964453c62aab225915e81997a93aa4a20665b23991adc42282292399587529296a134696646d44d045cd03b188daeaa28d42fd291f85a6e96896d857d5b48a58d7542ca1a37373ac6458d1f978bfa56aacbe161df2f55e6e42d6e5568759119238c63f95732d2db18cb233631aa4a27caaa7665aaf635a8ef1fd190c653dde8cd8c8b39) (k 8 16 0x4b46d144792c2c88da3506d42ec25088a8d254508522892ab522e28c7f2d4971356b23dae4acd4b5d3993865b2eb5305362ddd634b61284a1c65a91e48f4e55f45236968fe2d51623f392d55750cb77593628eb7aca8fafd372dd5e2dc7f2bdae16ad28feaf22d965d4452d46d165911954b6c244e2541171b0913450da4496b39609a426cc35184b4eaaf2d8c32ccbf338c339818d350b3f8d730cda2bcf27585143d5d54134a5b8916db0a82a8e65827d08d1fdae9d93693899c65416a5395650b6184d9b47d136655f8968dac335c4dafcea23e85afc7bb2d6a91))) (br 178 (k 8 15 0x28e5cab2879ae4d0eb566169b9d46692e57a2456491123454b5a235d271ae48d154a4c44a8e3b1a6eaf2ac6ba1e2bcea44adc99b0d9a119c4cb4af5ccbc3dd22a3aaa51d6f432322bc912d6c3dd572294b950887b0cab2dc44ae59b1b136123594c446923454b5a26b84d2c69ba16751333aa559acb002ae3895a68a3487f24c32906e398830a545d668455cb04bab52cc85d5d5725284185a27d8943d6122e64152e43088b695d59b25) (br 168 (k 8 17 0x46cc13446598246cb1a76cb1ae95c949a32ca0c94624ad420d7c4c9c92d3d3bdcb346b5a56696abe84508a36ad49521675c4989254751823d19e85ad773310ea6ba1e30cd1505338da9a55d0347e4aa521e254b56594d60ae34519a1694a988c3345414ce3623e8186acd1f4aba068fa964a344b52be8fb354565ea460ac66bb4a368a1344d2afab5988a3c9c92cc4a1668cd5291fa2da4578b530d414cc85dd636a68669f681b3ca716a66c7e4a60ae4679269986d1154e1ed4130c8fad54a33ce33dc65a773347d9b390cd284952468fad5964ed0343d2d13ebba825991b1f9c8cb4e69b59) (br 68 (k 8 16 0x19e85d8d1b35ceb1725597e135555a88a4a94552c0ca294a66a8487a06689c6ce94e7babc8da5e928aa94a8714a719cc7c3a9722caaad48b95154d19a95df5759c88d30ee33b1c6859828d85c89a42cd3635d46b926669731b3dcc1ab8b914ab6d0519ce847aaa6894ae319a5c8b9aa9a22b72f52b3d9d1aea7a8af7578636b450cc14959b5523c6b9715a51966a94a1d16061415a92a52a1c21d6a36a8a4514a66a828c9c493a8aa0a33372370b8f9396a4b947d3327c8fa664fdc5192344652b71b0e77c905c982cd12b45abb3a335a55142553966a8b576755e5088cb3545818b946677b5) (k 8 20 0x28248ad465172194b5338cf4ecf747e1e46d254bdae48e5c1c4b9074859356a43c91368b92e91a1b46a4a98c2e5434959a509823691a4a8ca8f1ae48b226681a4eca1d291f4ee8a50c914e65aa5018972acb0b9964487a3789465315f5552b2c8b0abe89dd8ee33916e9cb736966969ea8a72dcab2e4a1368b1a73594658596a9a24e999c68b1538fa671b272b8ad2f718e5b97e61cb450ccb4ed164ce367b87b30e5a2f1698d9ee9691440d2d60d9e206cfad819d1b49943736753b29d2d99895ced03719034edef6319e49e3e2bca52d5ef371a25c8c2489ee33ce33dd6a1f4911ed374275)))))))
(br 125
(k 8 14 0x187634ed314b4ab883a2aaa6ba5e3352b0fed74c44c54249a774712e45a4e8198ee312b4e59a9394798bde4a3dd9751d5b5352f96c5c53e7281840eaaa3cc53b92c7c3dc7d294b96b84f533b4972c4903b0d8d9a9c9474f51f4e5519392f4ac51e4a65a7a95a5ecf24a95a5ef715e344c32e65ee30771964b1f98c3ca39ca49d475165ea699695a864bd8150c53e4e91b2d1f98c2c0c387a8e72d5d6e47d434ec9e9a23bcc44fa1e8faae48d5e43c9c938989f4935661ea1b0d9715)
(br 129
(br 150 (k 6 9 0x42d1b1555c559978711ae93a76728dc7c4e5715163e4dd0c304ea4e4c32a49dc6ccb306ca28b4758c954e56319) (br 140 (k 7 18 0x57ae4c711e2c4fa4cdae9891f6bcd3a1b043353160d3407f5a95e53962d73490e4d858b5c9b488a690eafa2839686c5bdd0f1ee53a7a99b5d1f668a6cf4b5d95a198986cb09f4fd3343e9e29c52bdce3b19339d9d72527e539628f90ea6a6eb19869d88fb5e631b3164eceba18cf2c4f74cdae3ad4f5163f39) (br 146 (br 156 (k 5 8 0x75c7ce33dc50dc6ad9273ae3e49e66b91636393a4cd7e69899d4d4167986a5) (br 180 (k 6 11 0x1ddee9eb5d553949ea6671871d456598c3d5b1317194b4deb67bc5ceb0caa6f5535e4e35d0f758a8d557f35e631f) (br 196 (k 6 11 0x2c2a8ab6cf2aa47a8627cbad9662a0aa2adb8c98a368bbdc1d64f1d6cd294a714a7b34ea2396821725794b4f3aee31f) (br 84 (k 6 10 0x1aeaad84d49d7716543ad3a6a4711644a1c90f2689b589f44ea946b8e34f95147e1e2744eef4b55d6cb31) (k 8 19 0x16329f9f62c9bac6eb4edd5694a7a4f516844facad69878110f67a6671d8447d5b4f55130dae72d048f9ae87cc4b08ee5f93612f296bb712ef81545412caa8b02396837325cc3a78b531d5143ec633d1b45d1f1aeaa9ca4fd064e21e26eb9656e31f75951336879aea78a8d550f5f90f504cb1f19b4be1e4190f4faa2546c6adb8cf798e6446ea253d43c08d7b090f35ca0ae64bd3cc323ea0c9c5c63eebccf2427b5d5ccc34ce9e9d9d6b1b924cf4a0a734ebab2986c2d3d633ad2746ea211797acaa9d3cd730c8fddc8fbad27cc94f3ad27c889db8c35e9e75c7d333dd3d11f49c46aaf0f46d7246d9a52d470238ccb27675a3c67933879ee8da2ed72caa8a6755b089f47c4f732d70256663e71ab755332e51ae72d468223e87a745597e61d4663a9))))) (k 8 16 0x13a7b926549a71f42c5f93671a3e7bc5d231c651cbf32a67aa7558f9634dd6f09daab52cdb8cf747e2e58d3747e465453d55c2bc8f31ed6aea2e2feae3db8c51616a8a8f3787cbc5ae4e918859c67bcbe2f4d14daaac6a3863c2d4738ccf87887cf4e325ebf8f83c91ecf47e46cb1175f99632caead6618e38b9d467aa85393abf4dc93cf51f3dd2217e93a2ecf4dc5fa6f1f186a73ddaf1b0f756ce38b91b6ba8f43))))
(br 133 (k 8 18 0x87cbd4346d172a21828dd45a12873dc09434bf3aa12b243e5e21f2f28d262aa9343e3651e876509e2fcf64889d4f43ae04878a7a8b439d1595877267d964e14eb4c9d2f3dcc75744ea7b0f515739585bc3cc79189143e36cb21e488eb97849cfe4aa5f558dc7c566aa4f92746d5172a8e5b4e55555911b75a8a65dc63e47d4730d63778ef2fc61b2e56514a29d789504a9666872d09897f4b4fe5ea6965a19461d7658d91bc096750cc7162d094ab2d656d286cd5144893f4fbae5a46d2f8f89121ca1a3e98b345fb0d9719256186c1262488fa5c965aca8b2f46ca1ab29ba8b573ad2646d2b50d373ad279689f17e5998e9121c9b94625cb787b0ca394787a6e59cb330d474c65659d319ec9d9715) (br 135 (br 138 (k 7 14 0x15957b0d4549d315949b9de8f8b958452d3bc4cc51f4f4a923e9ed65835705ad2d639893d9d9362a2d1939376182dda24d9c7312cf2b31651cb798c651fb592716b98a4e619672b4cc30e7b23b0b2c619374f6ae0e3b991e4d97f3114b3ae633726293cf51926e5f6a2b8a339d5789596330e97312634549d964c6cb2f) (br 140 (k 7 13 0xcf2cc9eb5d312c6acadaa2a6275d94999c64e525b2e7492e043dc8933c488d2acac5ae4cd3661835ac59acb1657b965718cf302e319aa7ac68e1ae98c6d254be7aaf316599532728da636551d9e2c458acc59b3e669ecec54d5f51e362ba712ca872ce731f) (br 152 (k 8 16 0x25eaf0fe35ede35b2c91a9f651833b08d5dea217ecb4f9235ce5e17f1b48eca2ca91d749f2472f166d19eb3c5ce5eb29654bcc39ea4c4bd9e75a774725ea2982187573052517e63cbd260ee9d51d3d3492f36ac1509572af2f514c165c4bd63514c1aba57510b196b572d26597d1d5e1b96255f254bc50dbf3a51c55e4a52d453dc09174954548c55ec72f312b4c6eca13d51eae28e9b92f57c1ada95abc4ac97579425ab0c92ad691a6d96e31824949f2eebdcbd9d578d20faacd453d5092f4989eaa2c1a9a97caca5c94a8c6d9648d1bb288d27e76f712b3058b60d7b5cd6b126ebab85d69e68d5d6e2d2ccddcae9a28d2d2ba982dc96b651a2a8e26362aeaaaa2afc6cabc8e4b1f) (k 7 15 0x9d267691627d624a52e45a67a8f84e962999f51f659a3554b4b12a8d8eca14af733cba972b147f02d72668fb12165719ee9ea67692e589b184f6c67ba8f57267731c934962609af81596c29cb3415ee33df325c947c4a3e1865c9f4bf294a9a88a5335179cd3c1532e6a3577199e5854fa3a7a998a533533b28a39f539335965095351e3f270b95192659a46eb)))) (k 7 12 0x18f2b56d2f2dd1f13959495ced4f6693b93c944e51f4b55e4b59b1916a3a94a4ea4ea392295cc448a8e4f85a8b28bcac5ba7ca0a2e2cda263a46622564fcc53696847d9660969566868dabca1a6e760b351e569ea628fb2c52e5672a8f1b4be4f15))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,false),(107,false),(102,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,false),(117,false),(107,false),(102,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,false),(178,false),(190,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,true),(76,true)]) closedC6 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3.result

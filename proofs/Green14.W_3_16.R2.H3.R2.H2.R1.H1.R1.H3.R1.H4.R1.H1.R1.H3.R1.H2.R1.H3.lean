import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H2.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3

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
private theorem closedC1 : ClosedState 0 238 (0x4011005000000000000000000000000000, 0x101c4008000000000000000000000000000) :=
(br 146
(br 152 (k 7 14 0xb71138ba5e99a4e2fd278da46e32268da6ecb33c5d8bf4f8bb5b85fa72ab23691abc5faccb52dc9f4c92f51cbb67bbc31646699768b83296661996992fc912729d31626d705acec9da4c5ac5c5acbd322fca9274c52d55646cd36784c9425ac749d51d6e4cd174eccab8d3ef71767798e35cbb2d4efa58992449d2a4b5104655cc9b898bb49e5efb) (br 142 (k 7 16 0x3333f51ca3c6c58b03330b17bcdc3dd6e9391754826d965b932408d332e94a9588ef5ad1440a8a4c96238d6b4d0e24286572552d880eaa49958848ebf3f0752167f530ef2a67f4755eeb6527e9984d923330999bc6c5fcadee4bcc72eccb8998616ef7187136986152b54c4c67bdcef6b8c32eac8a64712f238a45c769058afcd130cc732ccf34c5091248962f735eea2d6fa64477a84b5b4ce479) (br 162 (k 8 19 0x7d26489284d10c3448c2348e23c90230d422f29cb121c9f481161c49e5620bf6bde4b0e252744d815a552313615a49383d32aaf794c84cde4588f2409125853250aa789605395278a488b0b027d244b0b3ac6961c4ad2c0a849396ea1a6415512308d24090ac5d09743290a41c3ec4c8395485549a244cf734d6252485509222642ed55bcac2b128742ed1224c848ac48916e992a4ca1f499344892848a2a98b952d43dd9d7555d745cd725b56e595b492b244bb35f02042cab0761c4858b5c9116abb51ef34d) (br 72 (k 7 15 0x589533b059655ae1d49d57d95770fe69b0c58952666cae8c4c89acabed754d25ad8a9b27099275aea78c726ac393a27690428caa917e9db2a9aaa86ba9f4d18735b4e04265a92c48928742e29a953d699ab0a2c499be89d93baf9d4ed5f535aa97daece428d861763a9ec8f28c6bb2d624294349) (br 52 (k 8 18 0x5a95361085b08f21630eb4a9ad85324093558d2b135ba8f2c6acb614e8bab1ad2d855d4d56a3dcbf2ca9ad3cbaabac6cec9ab0ab2a5b272d295c4d524d4b2a6b61cc8618c6d957d549a24eb4a2758a5ad8723a90ea968da3522c8ca3add4794e8fa409121b5a22dc9d1e481628bad84d6ea43e8ca71548b189d1d499bab4b6113a9dd37221d45534489aae540cb33e7763b0a4e2fd8689893a27614d65644eaa5849a84ae4b222ca74792047d0d33ed8a6599e5b90e8997e08aa5af810149132fc3ad2a6a9905bdd55d4490ac51da9aa775339) (k 8 18 0x14d18689a846bac695a7435caf44ed216e41196c2a916a54844a14a116a751e445087284da4d4eab1b08aeb1a369d45d19461a4ea124eab95eb5a48bb4ac3a8ba3cabc95c9cc3161548f2d72c2b4c4caa2dca90ea36a849d0d7659465b8bab10c8ae9d46d314d110228ad4b116e053932220833e4e54d1d4f4fec296939666aa4fd554b43aafb5dbc858b22756b4ed5f692646d213361575691337d27e9caba4ce248121489161c49da3ab429d24e618fed2ad4550d2976c296abab4aa7520d39f8e25489d2d6735d5a4aeb5abed254de8858abed2a4f616252d34abcd34aa883690d71d49f55562448a35554349ca889144792845549fd2ac4b505d9daa495c5c6ba26aec8f027d))))))
(br 91
(br 107 (k 6 11 0x2c666bb2ac91accc3246a9a3ecb1179883290a993349cac68a55eca214bf334b1aa93932d5762c4c45e8a11745274af83aaa45d1327c6d2755558a6ad3) (br 97 (k 5 13 0x1338b88d8d64dab7394764e83b8d0f28c8399a87b1c4d5424f93ad3) (k 8 19 0x13943c659128f9455553514ebca2e4ca14557191b50d3f31d2377a1f1d085316621a73920cbb5568a17a0a84b450d5550ee449c61ba14b58e8bb43d5508a5ac742146d5096a58ce482214b298b315545dd142f4150968a1a8992850aaa96b1d2588d344b528aca98aaa96aa10d332cf78ea62a9274aa28f391c65a9de7bc742d50ebb2f85ace5551ee659c669c74639970f34c4c9690f19cbb20d4f8d822cb58e8b3a7c6dde3dd4315f8ec6d2d7191d43e463dd2da2a16176ef32d0b3de26838832fd2344cc733d0743c9f42e4e9b1a2133452c42668a8d2297a4e91722ced344bd274aaaa98a224a12c4cb2656aaf04d9671d51e368b95620c4c9631d8991d9193e48c58ace1e27e165c57613b1328cab2cd0b5f8bb8389941d0b65842a6ab6a658e21e9b51cb32acbb42d9ecd)))
(br 131
(br 150 (k 7 14 0x9d2a48130c54af42c4a9bc8a2ac42c4bdc8a54a9acaa225762492ead2a8ac2e74548cd224bd228aa5d4ea49d2a25475ce974515275e99a27457b3586a89c419d26ef2c499435a2aaa5782bcb1bcb347d1a4ea4a8336aa75596a299159334b13a893aab0b39) (k 8 15 0x10aae89d224952159a4896145edb65050913614a96b950a79871b45d1f9da7e97dd4565176199a2f50ad28d73352a12a4ed656d234932f58a49ccd5ace48da3e9990a30e99cad1b47e73552aab2849a8f6d0e258d66735103e8c55572a48c6c7d9232b45e761633b23687a7e58cad3745d3361842cac62cbdae30c7d84726c55619c6b517ac55964f4d0fb15b8ba8eaf1a6d717eaca7e2646526cb558b0ccab365651d535354b45e661ae99b4d0b38c0d1acdbd5ea39ae66cae5e162a5a5e4cabc62b5c58932cd16266a66c3918d342c699f6a5cace32b276ce64f45))
(br 101
(k 8 17 0x474af30c67986234a9316262a4c51870f91a3ed70bf5898e3b556d34b42d45796b2f2cd32266698f72f588b0ac4d11665796a99439395d54d174345339aa86388952d5524da642fe7631e5eed499611594753b8fa7e29cb59795f2b15eaf9335743aad65e9b2269591b4ae5e7714e54afd5616254a6c87256af1da5796658b5d9ef70c72568dbdd368f87ba3e63aac9f1eeb1668f74bcc747e2633d2361c2c91a3661a2613396a46d7226c733c97a3661c3ee617654b5ca733cc732896b5ccf43d4dc285798f131aea3a5f2346ec231d0f2d4cf68bec4bd5e4f92e5384756257cbc8724c4be3a95a265790eab7b90b27d8e475355252d8f986e3)
(br 141
(br 66 (k 5 10 0x89af42ccab8e936216b566b3cc518ad3098a9d7a688bd5a98ae31c685a26c3) (br 76 (k 6 14 0xab4bdde8b939556265ad474bd1787afc2d4b129ddecd34458d475557f0b1361d5de8b83aa6e1e85b3c3359efb0ea4aa6a5a9a2e30cd52c8728df689a1649ca745dc6c3) (br 81 (k 6 11 0xaf26d9ef72eca70bb2bd7a475552ed9e55bbc44dde85b4c0de2eaf65e49a1643b8c55a8efb0af7d97e8599ec3) (br 56 (k 4 7 0xe334c315deab3dced15e66b3c7199ec3) (br 51 (k 6 12 0x3dc5d9a6b1234932aced09d24d9a4395ecf1c689b0c4ed2f4d52d4c6ea21f31b087697ab51d58523a3de7735554c59c8754d4c52e9355540d0f5a52aa5524e8ea62b53169a8f) (br 46 (k 3 4 0x7515e9519a61cd4c5) (br 41 (k 7 12 0x474cd44c7ba6cc3292989245da8ea88bba4aab610a7b59da49a2e3ee8f3915e29d363164e8e9874d066a3a89a6235ba83add5c516ba56149dcd4c55567222ed28b659ce5472ed0fb08755953524e8ea62b53169a8f) (k 8 20 0x19f3147513162cd30c11eb12ad9a61a4e2ed2b43e621e4b1226a230eaa49ccd0fa208f235a4d8430caa3493b30d27b6a621d477ad63a1d5354893149d1d0ea9aa44c31a86195e5d91d2dad49d3141b4d1de61a2633cef7d9a6718cf3444aafce3315ee19a58cd585694655547799eb5032284521ea54c5478ef30d1319e77becd338c7198af7018451958517a5088b551c677ad4c5068754d4651c6b5254c50b3315ee89976619de7d9c6699ec2e254b10d22c9629d23ab692aa10ea9a92a32a444238d2745d471c6f709d4dcea4d52aaa8cf5a98a8f15895554c51873519e7bd1ced1a86f4d49351ced07d3356a25a752a8ca4c74ac292a33459c766a44eaa62a3c7f391664d95e5488f474cd5891a5ad7d51d235e9da29d8649))))))))
(br 151 (br 76 (k 5 10 0x2ad9f0b48c6ba17131aefb0954d57e5595e5896a27c915e9a2e3) (br 66 (k 5 9 0x2a4d12ac5188f6999e44c9b4aaaabd334539465eb14b5) (br 61 (k 5 11 0x9397ee347cd748c99bbcaf3ec7795e6bc4c26dc62fcbb2bda685855b4e268f) (br 56 (k 5 11 0x136899aebb1a267aac126551955268942c7334af314668d15e8cf5798aa3) (k 8 16 0x792929aa1e8f18a23e8aaaa6a13e58e3c89de49d42c3b68aaea9696a8eea1da46d15354b51dc48d4938d38ea1e1af27475474d0bb779f62f626244422d6a5b8c67bed331f6d31a64ec4d1e38d3334d130ed5e8912355667a8c6a4ccd344c899f6a31fce45da1635e2627dc62f4d1315a627c89939565238eaf4669a6b133d4649113bc93a8594547466d24a4852c8d65312492644d0fb08652d487275379c8a3c9d1d43e9a525274b442c87a2aba3ee9696dd4315ae5d93e3aaaa9aa93611de34cd7899f7390b593a3b4d5194c5885eaa4af2868a518b12f4a932851af4a92c52a31cd1334bf2c66a62974314c72fdc6679ae47d763eda649c9b554bb858b18992d4d54918a5d2743445da2aba96dd493a67611de7da273909135e4e8ed354667))))) (k 8 19 0x2bcb37b8cd6bcac7798e6bc4c67a2659a4e2c465215ae688cd44d8efb2aa5aa6a639a2e30b55168e1c49b498ba256fb35ce39ab0c57df638cbf7799e49d137b838e4e8ea3e95bdcef15f51d3b93a56fb18655a77139c83473951e5696a3af738cfb42cef0cf9cc7d23ba8afbec7f2fce347c8999aef33cf711d44dee8f97644cbb779131cc9b7186394f274dcef7dce6d628eacaa73909d956fb3dce344e7285c9c54d437b9f685abea3cad23b091347447d1d7ba4e5d9de51d3b8993b7dce6ae0b515f459cc9c67a8ea190e69956f738d1d071ce64eef42e9aa3)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x1005080000000000000000000000000, 0x121d6408000000000000000000000000000) :=
(br 142
(br 129
(br 101 (k 8 16 0x465714c521544b8a434512b43cfe2c47b962d70ca92a45522151a1537d8c835cabafaa47f5ed19eb848af6c4aa48d4678a1ef331ee86a4a9ca56afc6c6bc7d0fd990fd09bc21425906b54c8a1244ea1d5622c51a2c4a1a4e54b8abaad4851a298a1b6527a99d14ba28aa6af6c4aeaa91fd514e4df592868c942469222d5322644f91ad7245521528cad5651d46558d1c47d2b496be264d12a6a2244892a4b58c84296aa2cf55b53d1993c8c4949c94e92c65222acb10c338acd3221c9150890a5f431ee438ab592fc7330d6a234b127c4ca455335) (br 141 (br 61 (k 6 11 0xeeb53441de9ebf9de539ae959bcaf93d9392b7ba5e8bcd47ba2e9329e539aea19213454f5065747) (br 71 (k 7 13 0x58c5f1e49ca82989de2367a262b51d49cc94ba6884cad475214d125df4af95b3bca750f0e30d4145f763bc8943543d08a750517b69255b5439ccd453a5e8b9ee9314f3466216234aa4d192a942ad3da79ae1a6b2cf68747) (k 8 25 0x2947527b39494599625a8ee509125f9865299a3e8bf258b330dae4955533535295222fcea9919a259ae488ea2b147295354c8d4539ae5f966335351de699523f8f44b1d4d74c8fc5f8ef51cd729cbf51924224d17794e5997e1bc933347d51ca512c45b5c5f9d532531ae5997e495751d4c09633516666a945494ab54c974779866b94e4ed665f9561438149449a8e2266ac39a2651d4a54c99c5e91a2a3251665f97a54994752d4aaa8e194bd1d703694e54d1f532710f29f8bf35cc32cc6199a5096a5d12efa17e87256f745d2617aef1474f24eb335e46166d750ca7a832ba383e8ee59aa4a1dc450657212f54a85))) (br 146 (br 81 (k 6 11 0xab2ecb1095a5334b4a62a0b2a55a73756642ea563d8a5504b15da962c4d1ca9575129e77926438936b94e8b116358f693a5e958a99d956f7) (k 8 17 0xa926252b4c668d39db36ada9695d5c4399a52963432572f16a3a95bc78439d5261129910e759a89dd8c5896cb321c5890ea93454a8f18f478999a854a3c97b454a919249a94a2473b56d2b4c94c9a8a1224da2fc7d5488b6880d3692cabcc6552cca1a68df4698ca93272ccb0298a7a4ed4bb4aa33523e2e4a1225195cd439a9a2a5479741a2a5458d64988b24f364d50d2a6764d47524ca5559915d8b30dad33bc7f14aa94c99c498722a4a22a4751f489334b93481a84a3e86d0d4d148acc488fa32aa4a12623aaac48c7555b0c55b343dd814ce6a91a72b54c9c454b32869a20e541144b19a8ab2ed9b37926285312246f0df7d344934c9ec3124caa50db4a720eab92644acab778feb527a959124caa526156992d4a1114489ee4990ea93789ccfc4d18e461871a5ee9785343aa54a85)) (k 8 17 0x9934452a6a556a21a25d51cabba99c244b331d322ec7b9994e689e42d4bf6b90e53a8e55a2c2eab32acc32fcbd27655cfd0a26285b2a8a9a88b10d6a6894a07aa5634264ea52dd545214b513ba395648a2c5893252a82f751ce42fcfe368c33b898a1b4f15269c7cef50d7630ca735a76a58219ee69aac699872b2fb3b4c8a72aaa2a6a32aed9b4ec1fd86499569da64ce0d2ab1866b2654b4ed2b388a5a7634e3e8f0d312d1f433bca724d2b3d8c32fc30cbf55a968f429751c4994e54d0bf5db363d94e26ac3486569d99c3e9864894a793dd472f))))
(br 123 (k 8 16 0x12511e2f5465cc5ba8d162ad264d57d2dc4ca4d7916f4f4dc6ca689f91e991a4b1928adc95454d6722dd3724c9b97f4716b3535e3626b1b4dea649656b30bf4656a4e5474ee4a2a325958a92c4b51f49b99b2c4cdd2978bf5b8a12c52b92b4c8c896a6614b352152759ba52f95a762fc8f4cca389591f4b9a96eb313559a2c92a62234ef95a4e36232988fa5c85ccad1953d4ae9256a5c952f17eb769c5d2324a90892a64e92dc4d6669baf251d356164a8bc6d669d89b137334ec92b0eb1a7699cd5671325a899234b11f4a126e669dc35216585aa4ab316690b5e470f) (br 160 (k 0 0 0x0) (br 150 (k 0 0 0x0) (br 119 (k 7 14 0x47c27f2f99a2ebb177432ac518a9a5ea32ec90946ab24266962b35b87511455176b5494391464d9764bbe8b32ecab2e82e91b794953345d262ab71605394c492d466b1b16ebfa86928a8a6c938d89298c5aa4b811e54631ca355c8c0fae926f1b28e6648d1623ca3284b153a2e0d2a92c64ad3) (br 105 (k 0 0 0x0) (br 135 (br 101 (k 7 11 0x15e992c491a669a858b5d6a24d23133356164a24c99cd6cea9135549225089acf5321947d589d2b303f952bf4c91a1d46509ba8c95622fcb15a9430d05666a8a9748d2d67a246af26cc39784cd229f29ca92dcb55fb449e9a2448d24696321) (k 8 21 0x26c264e9cc8ceb18b79faa3431325296b4d0bf4d963546b6a5c94a8ce4438e2509222d5471bd3529443add3226653a4a6895eb71a2a5267354d8912649996e258de9b3d81aca75aaa49a9c43d9fc2fd3d1dc87296734c8f6689625c97a5394ab707535d6e2dcde9aa6d162f44dd0d4d64a1dcbf8b8cd4f6662d499bcacd271b1155b9396896a99951215794c64a4cd0d4c5257489ea4b5b24abc96a68d0c2ce7a92a629aa1a90b5e37231662bab6a19ae24a45a6d8b247975cc774dc54916d724a99c7d6e12f9fa3733485d2bb12f52d4d4c5374ec599ae86c8c6389acfcd1296734313645c953226442a9c5894ebf14e9b09959a2e86b5c2fcd1a19369acde36c3)) (k 4 7 0x9ca5f332bcbb4ac5596661a6b1b))))))))
(br 148
(br 125 (k 8 18 0x31c5460e9c9969aa4ab684e53654d553d4d67617a4e94ae94d525186cb988a9257076bc3c3dd3d3a68a9d8c7619af23024c7720d765a846d0c97b4c38aa55e176a52a4b53990e23caf4dd1426c8f5290a5ab0ca187154b5e0f21054abd0f15357b4c57a1f3b83c7c2ecc72d60e928958ca42ba5451a72f0bb2f5a663c1d25618e94966226a46ce54313550ca6cae9e98ba5250bb4ada625f45a1945495530757925287076bc5c879ae6184cabcc30e2d78386b986b192811a3ea7d0f4cabc57cc44cb0c1dd5e61ac5d315176958a7c5c95a1ebd2ccd1618a745c5915e59a6661c3cbb988999872b1533f21ebfa8e9fcd4a5a5f172aa9a94b213bdaf1b) (br 123 (k 6 12 0x939366ba361af2395a8c35d3b959a2cb24ed313192a725b859b5c2dd66cd8da7608c9a47b5991a58b5caf65c3cab1311f6562cd639194f8da4e27c832dda650c832dd5f17) (br 119 (k 5 8 0x4ac9f256bb4ec46c7d45c9dc957691b349c93f27) (br 139 (k 6 11 0x9cccd2b30c989871b2ec1f68a669ae35ccd998cd958b2a8a8ad0d19618c38dc1c2ec2c52f9589348d763dabc73a288aa4a4bcbfa2cac7b46cbb61b4cab) (br 138 (k 6 12 0xb36ba76938834952b2cd5ecb19674a4abb13292b0c2bcd730e76a98a1a32c349cd79985ab5caf09946936c39584d986bdcad962ec61cad2769c1d232a71b) (br 141 (k 6 13 0x19a61c84a954cd11d29e97e66cac9292b4d487294c3988cb47d079d85bacc9566c3d271524d5969584c996b526a9fa46a9a63254cd6617eb361a422aa9ea4b2b0a5a692a96aab2183b5ca9a4ed3) (br 140 (k 5 10 0x4acc326293a76cb266a3ae24da1e6b852a4ac75c55d34576659a707) (k 8 19 0x99a4653ba44e666b712b6ba6698c943ea4626e669296ebb26e988e913259a47314955e5ad331f64e26a9524a9eaa49e8e9aeb461f53192a66b3485aecb155525314f4214b595a6e98d352f6585290b2b4f67258c9acc64ac317a68a42a1849ccd1d8973b24e669acd70d14955e669216baec3a68a9d99a8b1766ba4c6b8711f5255da6e4626c5ab34d714134438d753d919333361e92aee562349b10a3891a5accc4d8a5346a2a18d1b28ca50d574cd0a2a85e94345214e25ac8c294654d8a546c3c514a563a920f7339093b68c9c4d9a325618d72bc2358657b44516472115e4850f4cdae235872b65822c29a18a0cad472ee47450a527642549cc871769b09c88b7494647a9642c318f252d6ada732769c1c5da5635d251af3149d963446397a68c8d5350c554a55d88b43dae66cad272c6aba1e93b2c5da5693b4e0f1f))))))))
(br 139
(br 131 (k 8 17 0x4851521b4315e318e649aae8d98ea912320c419728f106999027b11e4599ab7588b924446adaaf15eb7a092d5053912db2a9b191235ba332552854a325babd7abb1435290a5aa8a282b6a362a486f65154d9c858a5e8d868e292a5a55c52b1c58afa5ecce32c312a4191ba3a720834a952bd2844aac4991434ccce41a564ca7242a4a8ca968a09952cb52548828491a2ac44598e54a94bd162a697a0cf214ad4b595c848a72a3bec294639ca8e8b22a92cad1b08aa4ab1508bd528e2bb61b4ca18b95494530c71535a62c571536324c861a8ad34664b03) (br 129 (k 7 12 0x9acc53949c98ae34347c2a4d3529432ca3794ab124f4108147ec64193130d7652d2160ca5dbdae3dd1f9ccd51f250f79a8a50d7d08a2a0cd6621ae9ccd481294712164b1b21e565275367235d398d93151443c8f2709135ccd9a9c4938936b8fa52aa452b4e4a99) (br 123 (k 7 14 0x19c531ec854bd251d24c84d59a495355297a58ba452a6656b313226293acdd224e2c99a87accaf5bc8c262634ce5626b2b12750cef92a6a91273312630f59859d3d314ed160a598accaf4ed271b1314b5255154a2d4b32c5432359a46c5356d98b0a9690ae94957226a668e31b4bc4cc944d66292a5ae957bec14a97cc53212b27d4a3e98e46cc45992e3e97f277484952152ba4712f5722cd472fd6ed3) (k 8 19 0x2ec95a461332ce929fa8f351623ca5f4d08d9aa2e363a5592c586234b15db5cd30adb0ca950d762ed2e4e54b1de18698b4cef9ccb5154c8bd29eb99a28f12d58a9690d8451e6b4d4e43a8c32954735d1e4922a4a8c3186d74e5474794c9c8cd9aa424d62a4d6625d1352948d66a429799c1d66a349025e9c49aa628aa648aa16364ed2f14a122994ae6acd047d6e6b2111e9d932b1929392f48da8e95cd54d1a65e9522bccd2b6a4a45394ad479acb4389a6224654ae763bd9a4e66325282a6827eb7639a935536e29cc845783a93335618558fe8d5c9591a6c34ecaf58c55d2fb1d29a96e928989528aba5257d8e92dd25918af24c929214c66ab38d89ca2a92a649290d485319ac6d864c5214942c5ae41add770f))))
(br 154
(k 8 23 0x506aa959af311872d195514add64cb495f693a56262fb8da3f0d2623ed3349c9899b2b46cd386a42f70ba8e24c997318f866c7d2b928bf32e4e47cb097f3124eb19772532e420752f4a5aa8a73de562f4a55dcc5278dc0c187317d831cb598a1ac395a6693a064c5638d9762bc869eea8a7a99d649ec9c93a444d8a72d5862ed1b316586b95e93b2d6f0f05bcc61e8f9dea7c642c495a6693a64bb2de1e8fa371511b6b93e14a9ca622753b22d3951c95272568f9472f1af1b053946b1132b32edae4acd74fd2f61a4ecb81a2a0546b22aa66a2b5d3b4c4c386b2d4313298c95394851f07f1d5aea2a7661c542a52d19cef57ec65da731b12b2c5728dba5f628c8dcc5434b5213a5192ddee256a1b0cd723e59add3916e5dc944c6871b10d495216b9579d9492464e30c2e93a5a92a9912a7598b2e1f23)
(br 157
(k 8 21 0x256cb2f4d33bc90a4e4864b031214ad2532e1afb47c32d2d4ae1a8f94d294819dea4a574192c1c7793d2fd215fe071b1d2aaaea5e959a6903295552f54d988bd535032dc5ba4f0d9c97d2de7a536430f15149d4b4cccb83a1f1908cc352158a5693846587074ad275ea826ba3e69a37152362f54d57415e992c68b59085594b5a6d4430d4a30d7a49ca94ad632d1755156246d275ed25411df3d1a277ce43bd625157a3bd4b190b7a6a32a09df25839a6162a0947250a330c6f2edae77c6ca68b1264bd86a7a9ca825064b07819254851b09f2c52551a07077b8839970d48483c0d1f7d8bd10ab2d34aecc53d29b391d3218784c97b0f46e2b23)
(br 160 (k 7 15 0x4c492a63230a2a9a92a3c61a4ea332e428da7a0b954945779a7259191b49d2550c8da4a65c8e63031210b1b5d3128e4a9ca432381bdc35d4f12adaaaa96d645b9deafd1642196a5a8b219385b9a677a4f4557450d864a9ae50d513be9e484efa2a4f2d12790cf493a9a96ce64614a589027b9a2256a53444ad4b2197d14a7ae434e46c3246d72066bc9e4b0724715) (br 163 (k 8 17 0x42c353d4e5314649899b650cd819ee7dd14ac8e9a2a629ea729693192a2a9919a57972618b2a5a92c1d153ed03a78b9a6b021de95acb073dc9cc0d15a290d5442e61b4d20e99d15394f52d456b240d1543cf793ac4535451872d59490ce495c960e8da327da06a51072dd1b5c8a29730743d5e41cd3454fb43d863ee6293af486a428c931a28b2975694855969aaaa8a9cc352d495154c8958f6659a661c1d1b236919a6f743cfb186a68b990a729ec0d620c390a3e9c8c334e4a8cc1d1b43c2634d90a73035284ad865cc1d1b12b98c0cf743c1a686a64e998bed7b2f) (br 166 (br 145 (k 8 17 0xa1a662eede9ec1cef3dc2954f2d54383bed1b1d29ec3c879867da3630e063ed0330e921de69c0d1ba7c94a89de7b9f62b658edf0790d1440e4e25785ac9073dd6b3ee8b391866592b4c832e5f5153c9799727819a640d498d92b7790f7b899494cb3a5f73109f42aca1f485594ea5a8baa4a5acc4ba96b591f7454c899409252d5270a89d6eac2d6441c8a5e96a77d1562564a31866b89b53d2b98af24c6a22dce92add4215275ca63650d7242a89160e7d9de2dcab4546c348da4a2865e4e99cd14d727327838d7335034c5ee2e5454c61b190a8b0c5d9224faeb4f35cc89426b9f6a4af2e2aeb5949d650d790951959df451aea2c960f2d) (k 7 17 0x14f5244fa072135c4855183cacef3dc6ba8b2720e7bce53d13334d0390a7afb1ae93ab29ea730f46c264bd2944ca06f72de3693a4a2365d9d2a52de1f310d721499515265e96224f1b34d6e49c93d150250c5564287a4f5b5bd79acc342b2a29af2149e0f2d21e77a0f19)) (br 172 (br 82 (k 6 15 0x9c97695c852748c29d95345399197561539aeada49c3ed3353ca3596c2248fb28cba5b94f4ca732396c1c97a430f) (k 8 17 0x2caaea729ea5b073a487976b70bb2dd27a28bb43e429ca7a47cfb3a4b743e624cd1f3dcfb9690f8acbc40cb2c8e1e48e4eaa9de7b9557da3e16acb2dc49e0e81d14879ae95a8aaacbc81ce61a4ad1f2ad2334cef3ee2a24661acaaac1c91a3efb3dd1596a644852d4560e7d9ee2de1e1472f41e0640c2de1e4bdc549d535959586a3eaacc52d1de919f7154c9d448d498a83ecf786d15329e92747d1596a4281095aea3e12f2dcca4aa65950e210a9f20d3345525398689ec1cd73ee2a095bac1d030a32dd39baadb0d1f681d151590a344a96a075196eacab0b0d2556d2735590aa224258d37b2a4eca92a5ac3555a484e54e61c1d1f3dc41d5d91a3e779ee5ac368a9e89996a9397261c3c95a43073ee2a4556d544d347c908a2c8e1a95a2b073de5ab1)) (br 94 (k 8 19 0x13943c87a3286a2a4568b7d24f8910f93a8a8117d43e628ca5aa5206a290f21e86a568aa66629323669adc6980fb39584e983c64fb4b45dc3515a288ca7a96a43073bd034ae9e43e4e2bb0f34d1924e97aae8dc0cfb989270fbb2cc75a465394855d4b515d08839d29f24483a06bb4ac46e62b1a1a8ac3f2b2314a485194550d40d0f61b02bb886a568fa7a9c8869d32390aa7073dc91aa686bec52c0d15a2adb71) (k 8 17 0x147255153946c98a4e3ed392ee5e8d96e74aa70f24f0720687c64574d183cb4a290d5553d4b51522b45b58a2c348acfc839f6ef11986ae2aee84a2a7303b28e959461d14cd2072740955465654b54a43cef5b896a447d334a52e469b0c5960e24a9ea336581a2a7dd3c287756161a43e2a20f632870d456cb8b107a7a869ea2ab8a438105846bde53d5d539839ef213a6e21a64dc1c5196e4ca3427e0f653be1a8ad1487a2a96c9e464552d205452c633502a2d94a52dc43d865c89966939465214b5ae2c6a1d9515c5921c0877c3515a292d93c8ea6b1)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x1005000000000000000000000000000, 0x121d6408080000000000000000000000000) :=
(br 97
(br 142
(br 150
(k 0 0 0x0)
(br 129
(br 141 (k 6 11 0x27f571a69aa9c97d9cb3aaa4f547ad93da7a8259d4f56e1a2fe572705068f6f3f9474793534c3316cb3a1b239f8d35469e1e4a3938b12e57ed71a69aa6317) (br 101 (k 6 11 0x58aad4d2a2991424d966245252154d2654e2d4a74b84ca9d3f0f2c6a89573563fa1c97132a79f8a787821a7e9926ab127eb593afc5196628d624648c9373f1556ad7) (br 81 (k 6 11 0x95951898abd449b4d57e53cbca8a72a3b5c31e4a5465f2709b4d46349e5e4f84da6a93cbd7e6b9e48b) (br 146 (k 8 17 0xf2b1c9cd31ae638fe58e4e69d5c644735f94d21dae63893e0d4d1a35f878adcd5278ba3c759322fc8fa8951bc93598cbc5894a26cd349c9891259cd5323f14a409274d4d3b5a5e5e56353487479243a8a245d625292714a91d444d6a27934d32531274d4d35fa264d5ae5993554435e6a3ac892450268c645fae6ada9e6bc9cd3479743a8a25c9352050d589135290f1366993cb5b0a49a4652a6b3913669a2e93b443fbad32672ae1335721e1e43d2fb3827cab4c9725aafe4e17f352062e13245ad4bb284b96b9c45389b2cd13878a72cd2b6385f10e8f6b9ec24640a6d2718cd34c8a75084dcfd1922d6a5c8bca828ca054a85) (k 7 11 0x58d3d5b0855ef0abaa8a5a9a33d165a8c4cb28ea5296b312a29397362c9acc498d54a8a63675f8bda6a9eb1cb5a969dafd17a794f5cc93a6a69afe1a08d4392ea3a3c5591ec745cbf899631a69aafe572f)))))
(br 160 (k 0 0 0x0) (br 137 (k 6 15 0x2dc5bcbd17051a361fa64b92c56ed731c264b16ba34494cb24b3957daea798f5126d431a25ea42639852fd1959c2fcb34c91a5c9630d484c76bc3c4bd37344bd6389ba84b15b97e2c5ae2de2ed3) (br 138 (k 4 5 0x25f3d264909aecb27a9b996e3) (br 135 (k 8 17 0x2d53716b3126aa1a4e07d5394a4fa64fe3d90a4d517216332513d539663453d9b8715fc6c29527688b52c4bd4857e9bcbc86a424593e14d3d14b1959847916992c4b3132a727d215fadc27cbd5a90a34571b294a5b54f9a8a749d17137a59d64da645d9744d99c51d2745d1e711ec86a428ba165e45c979173f89f1fc6bb593645a64869a28b9ec8ba1a85928b30fe992428b966850a526c462cd2621c7e8f2fc3390ea3a6eaf8db8c26f4b2ee5e136992e64ac70bf5c532264b1598319164fafd19868af2cca72848d68955908a72fc264b12354e9392f0d16294c8453b45c6cb24a136b7264a1a72a5a6a8b9ed3b14e3f94b1b162cb5981956e38a6a27b063da64a12e4a514f5e531494894c94a50c5d16042a048b4d5425c9633d4c642296ac9394951b5f8a797a648d09936966b12e61a0f243a658ed7) (k 8 16 0x13f5b95f2f494cb1965798e4665f270b55b84c962b75f9352b63fd456993c6c3fa5e4d5272c64a5b858afe3629c2668dadc8d4598e3fa6421d324e4874bd3eb52c5af1734c99a428d85b93b9bc6c5454311cb78dd1d7e24a749973f5bc74a72bed7cd324a6f162599564496a14e589fd3214d46bf1462654e8f0ce69a5c929d25f8e928f0e69a7c4b94628a42cfd1b4c99a25ca327d6a58ade4e2c4b3a6f3913f9aa7695a4e99a72a6ba44e55374c6c2cab734d35b4af298c962eeb)))))))
(br 148
(br 125 (k 8 15 0xaf494d7051a7ca8d3c6fb1ade579392bd2d15f435458e5fd3935e4f0720e6bc6d1310e899622954309f35e8a96a64859783da874b4bd132c48f928959a2a7d2c92932b1484b2cbe36132628a1a57454550a38a735909f634d7a6a722351e4e52d5b4e242c844fd25629a6a1cbcb18388f1fcc7326b891e97afe83a7c5a962590d34fa0e639d41296a42942575254d47518d4a588da294b15998f3909f3ba0e832965754d496728dcadd317) (k 8 16 0x994bdd72524b1b0b34be4a9894d4e52f9badcc709ac96368ca56d70e3928eb8d893a7cd122cb36598e5b89ea6295a26b32571731daf230af274a5688a316e315451a59652c84e94f88ca7ca75ea56484bd29d2b2bda629e2fa1e4fc85ae234cd2f438d3ea7a1e85154b29d44d8cd44d42235193ea8627d136ba949ec958e5148adb44dd259c8af21c7b23d335da56c515e4967230e4ba848f4f89f4cd76b71d25890719139bd88ba3892ce474d1dd64e4bf8d8af29d2f2fe56535394947b1c576d30a72de9e25c5d906b79f91b12f3f1769ca275f4785394a47932cd0bb6296f2121d3e0b6bb97b8c17f3344d163d9a623cbf8da562848f3148b2d4a55d862a568cccd3ed72724f9ae2f4a55d94395b1e2f07))
(br 151
(br 139 (k 8 17 0x27d2b2ec9da7e9589d29c992c6365d98ed744c58a265eb4c4dc3316d335da7e4ec7b2ec5297b1957c90a2b43639ae119a1a26bb699452b6294bd62a672d45525053e5a9cd954a58c64d3758c54951556e570726a1d247c9ceb34c8391f714f868a9559485412645298b2d434b14d67225a7316cd329f1b6b97b50c468a7d6d7f35d3938e6a8f46d7695bec31cb2adefb3065da66b1b8c9bace71bad1e235274e47dac6a59d695ade99cd4939d6bca6325455321af0d4863635c9f344c75bc3c5da1e2950f2ecb15064a9c90f2c65da1f319a9373ed0724b7990a6703) (k 8 22 0x59d2b35e629932d212dca08a7d24c52d575a68bd5bd47a289ca82c727cbd34427d4a5897b75293452ba68d94c596a7a345494ad412c64b07256eb18b53e9a49d7a58c651b24b15092a32c725abd4ae0f13132639270d14c976af31c4f8b15daddc6698bb2759734469af45dad6b132e99838d32f6270d0af1cca32ed3e16b8da7e5dc35ae2bd6f35d4f49e0e89bec9eac69aa429c89909953b2c878794527d4916251d0f21505394f4a0c960e14e99976a3d3c53525a89599ea8f2b4dc92c1d8f03))
(br 154
(br 170 (k 0 0 0x0) (br 139 (br 91 (k 6 11 0x9c976a74dcb3133458fe2c4a78d976d750c29dae4f9a25d942d331c58ab25f93ee3166a3a6e8a93946d6f455336b98f0f) (k 8 15 0x286a3a66e331c95b5c2c68efb4b5030b19fa72a58e32ed4b48d2b87887ab68f1ed21759a62c75b1e44cb356708147ac5217d86b9769ca3dbb1834797f7f2df5709f43cbb66a426714b5bccd4c902711667d9ae7b14b2fec63d8a5a3d7f6b8b15dd6e07251ae6697e579635dc5fcc490a66d787a2a759a619a992bc671c443caf6696349e968f07743d2b58aced70d757eb7217d9254c498afe071b28e2ae9f2b77f4e53329e9dd1cd78c823e9e9f132bf09f5f9d43adbc2feb6bda36d727eb0961a6afeabd1e62a485a549bf97fb7a7cbf8f6dda36b7b5d39928b93354713f53e8e95cc414f49a3cb49cae253c9fa3e0c53a9e5794fa3847d8c44dfd3eb8d6c4fc85f631ca758caf4acbf8c647a7e2a13e9ca3c7b46ca38eb374ac3f8e65c91627d6ad731cd350e1ae9)) (k 7 13 0x53a7292a3627d6e10eb3485ae638a74e52546dc70f0872acbd2653e51a369c9272ae938df5f1269f163545d25199632d21acd3c9ea333f6b93728d274e58e04f8ae9953b2d3987c0c435ae2650d4e4d74f939579154358efb)))
(br 157 (k 8 16 0x8d2de4e639ae409625ec3424a51ab34f6ba7e14a468e251932d74fa4f031715158e68a565344f9d26395ebd29e57ac61a59d5d4ae829e92b3467213e6395ebd14fa6a94b18c8a52c54192c1c5ea9a98a7a9ca428ac3c11e59b5ceb16e92b8d6249d4331d1318ed74c97a2c4409a2a514ac5505150bfa0c947122aa0a728d50c17e815897b19838a1c3490a5a8aba46b93e579a638a8662c95077d8e946d0751453d3f2fe9b1916534d2752962a0c960626e26e98a434d50d156badd1b31cfb40e1f17) (br 160 (k 8 16 0x4551b090af6a524eb11274798c7b50cc534ca190299928cd48490b5e36103255742964aaec852d74c5c4f97a89962ba8d1b2a8a628a297aa6a7aa1a4f4f2bc9f9096f4b6723464a2fd590e96294a5a8a4abf6f56e9a4e4bb1124094ac52dd5f34e8a2925d6c5752162b210992951569915c48a5196da204a562cb4758992fda634ebe294bf62c962f070a89a64cb5d079294d514d349c29499698d793c962e45e6303) (br 139 (br 94 (k 6 13 0x5f8a290a8d15e538714fb1452b4e424cd2b4de2a14e4fb148f1c65a485332fd4f44d6d434899625fd949097f4d8cc1c9ca5a8aa6221f4d90c6c24f0d4853175a264b5f614798d3539139a6c8606e9) (br 88 (k 8 20 0x40d0f3ec50df67196e69a0e81c9490ad2c8af3454e451ceb56e0e87c6440a327dcb4205195a8ea92c3450c83d25614664a9985b87566adb495351986899ac2a6c1d0da2848a1f495162a21b619697749d194b673650b749d1992a5a869075b5194350316e8cada8b1f686ace9a5262bad1275367296853503076650f436328a91990e840e64a8ca66aea8a969254652120f2da6e54c0891bec69c1d0d40e4a485195a90d40e8a2c32520f192d3155152d25b39b2e2453d3f2bcbf8384b50d8ca87074792d4642868b0d12d5160f1525a86c4d0f5b92d4553216f1574dc45954583893d94a188b83d14b5868959ae99ba495c1d0f8a84e54a968d31568a8ac1e4359) (k 8 16 0x9ca46a1ab699c1d0f3ec83a1f194c45b8eba58778dc34908c535e322aa1ae908d5d4b5516728390d989d28a8fb1a67dc1d1510d3ee0f459684387194eb741d7e74c34b4a63254b69a99040d264aaea8a575493454b9ca5a23d393a6425246ba8ea1943ad89f99c85651219cba60e23c813a49cc1e2624f4d4cd4913f8ca4ea4a8b251d289ce4685d24c9a28da933124a8da0e9ca672181823365b4ac325525394c521878b4ac3255254549d3315d34626a494974a9a66ce474a933121e7dab641e6721be84cd5b5be0e879f61d290a7f0343e334d5141a74d83cb6e212b4ccd7aeba50f344b7137214cd4e49fa72a4d356d29a9cd760f2117f2e56d35c40b14d383cb6b2a5))) (br 94 (k 7 16 0x24efb3ad3913931e06899d6e92731b24e2c274dc54da296a5c54dbaafa34d4357eba3142655e63b4d4349e5a28a5a98b219e9454f54d5645298b2d9c8a70dec72bc9f49e1a1769cb1c63abc9e98e71a7e33071218d85298b2183a2b0f) (k 8 22 0x40d0f2b29094610aa12e6ea5d76ad2b2b0d10f90b14519d365121839ae759217da07453025c8b8b358b3d206a2ce431e0687cc431e0e6b9d641cd731e07192ead2b2ab296a286bab2a594d1a68ca5356b0d576621272dceb74a865660f0da2a7a9c8fb43d0d5e531929075365a43e2a990a8a92e928d214c539265ae4e5216392d1335be422df213a4cd35d279c828ec6c735d4549ccd96a4b4d2660e8d9c6758d140ce94c52146df641cd72ce26534cd4c498d253944d218787da7e879d68c9639cd354520e89a7f2db882df4d5160e758aec1e0687c8424e5bb1ca6c84d12660f2daca9429e928ea43932494cb266be4353d46d39494999f87521cdf0313f4961b136b915494872661e121439bc86a42afb5c5f1169ca7a92c3e0e1d46b9770d1d70f22c4561e71acd6e41d2722d5eb1)))))))))
(br 139
(br 91
(br 135
(br 93 (k 6 10 0x2c54b236cd4cc4991da9890a2e8654d374c492a6b438d92f4e51b22e66495434c646d70866ba9e7794e2bc77d4d8349855cf2c3d4ce691bacc7) (br 123 (k 4 5 0x23b8b58c989731b26323) (br 99 (k 0 0 0x0) (br 117 (k 8 16 0xeed73bc528d78eb1a94a2ab794ead939779aca78e96bab28b14d25298a9eb629ca608d3b9633714ee64c4334b93bcdcd60772059a5897254cdd1e4748cae69cca442a4a992c6b9cd4b16b9214d51b494439636b24a9a9627913258a3c3ba332977a4c539de8d9252765ed94a4a775b30e8dca6e64ef0656d8353cef26e8da4e9ca9ea67306bd8d83cb8efd18d7c58b1b06d7ad98a398efa992f54c24c7f56d29a9ac6d79b98c4a50d4eab2549325c97a10e692f452a629497ae95649494a56b36ca2a4a112556516429395648aa52f499a98b92b4bd2653e2728dcdd5b4352546452b363a4750d114552e53545562b32621a47f11d7114eb8a2c9099a530f6771ce9e4a54f4e49ca6b254c5af23) (k 6 11 0x6b8d799d6ca19951de9e5ca4e45845b5e674b0a6b5e66abcec10d5ba7ac2569354a5212c4cd6bc6c2644c8f71b6b99abf)))))
(br 123
(br 87 (k 5 10 0xf62b4833591627286a4a751128cc748355c4c77c6c9f) (br 102 (k 6 12 0x474674c93a56962558ad252a0aad171346c9f06b1ed5b2ad1b338a5162b946e3a0f2a556840c8d3eb3) (br 92 (k 7 17 0x38cd3068d9559418ea2255a464e346a5e4fa94a3a6296a7251d394693f41052ce4ceb18ea34d134b5215693ebd28a74a4a17f4b2d6a6a4a8b4eda60bcce5314b6ca2f46322c35a294a4b59934ed6748a992c4d5652d1f047aac6522e9e8cc4c516333359853926469de598da4baad7b4ed5b2634d495c66152524b0d8dc7414ea294ad32cd162ce36b1) (br 82 (k 7 15 0x102bd3be3a346628fa4aa792751d4f4c686b34ec1ecb1569068e8379acbd3148355c4c59c6c3a94e5693e13b98a5a8ca4a8da0d3911aad2769f68892a52ad4e49d8b71d27d8e27d8ae32868988e8d78b21c419134f44c3facd162b420e2674ce47549d472ce9f2262cce92869f1da596753d4338cafa9e37c4ed62b4409c6a129c3facd564c4688ca449071f50c8fc4e76d3) (k 8 19 0xe32acd314fa59069d90d4653123298d352571a371d21a163391626751c46962ada284a68a9296aad1d45a988a11a6264892c672650d57508d186724e4462f4bf1ba14b2b2aba9d4b284a1a8ad2cca122ba45a50e3097e1ac94b58e850912409525ac748eaf4b120894a8299234253454b55a3aaf4b28859caea25c993a88d1e48917499a287574a4a5ac7496112409525ac745595a54af48ea8a8d2c4aa11a24cf68ea8f6b1063d9274b1a73b2f84e97e4491a5897a62ce547132589525ac74d313)))))
(br 131 (br 113 (k 6 12 0x2729da9f2f176b112db5976ada829da72a7d644bc874844ba6e4395ab15d97a10e4796a4baed8aeb1454e652516422ec5e962ad2b33996862a94992c52992c4c31cf6284c575a36b9) (br 117 (k 8 19 0xcda6a828d2c4bd19a5c835a668b5297a314a12268e750e934d4a28a8aa2d624c8b12659a4557aad13a5091a4c94a16b29504b129499408731d83ba662d9a6a5234992c48a5ccd316d331cc9e4a48d2c4b2264b1319292c4da16b29454a0a532554a1a16c199a62d9fcafa9e6f0b6af0b63da3d16d730e4b8f61ae6b22d33319534cc97399262836545525295725ea7c4f9292f4b1498872052924ca7c18e62b74514a5e9632d2cb194a494c962612e9ba964a461c39e44491e4fcb49bcfe66bb) (k 8 18 0x13f4ccc703f8e645c4d234ed4a112a52b59a23e8324d430815064a97a32152a596a531311e8fa5f330793f89e2349357c8daebb2fc0e666d8c9350cb1b5ecd963afb0e4b525a5c4d6f096ced4a4352d66ccd7691bbc66852ac68350d3311d236bc6ca990650d332591a48d33bf9214a6e2a394b9c883224812a4bd5d83bab4a5a868316c419ac20e8aa3dac1ad52688ee91aed5e08d5489e2c8c636a1a264ee6b16c869ec1dc2f2a52f2bd26389122048d5095a52aec9491a569320de46a0c8952a2dae12353d47a2a67290b12f5414a68b211955ff2ed58a15db06948a552e672d099a0a532589863952a512e49af4b117a58dac568b253c7341925899655048d6ba2d7229690adad72945eae636d3))) (k 8 16 0x48d5712f21ccd8db5c6688d11eb16baec4cc5899b1b6bacc99a962c4cd5d84fd5659a665dc7459ac5af13045962b349c731fc936b858b5e26bf139a590e748d71ae7551cbb4e474a366a4e44fa3c9cacca113e8ca72a2a2ab90cd47aed622964f91a1953513f39aca9a58b5d321d43a56653a7cbb5e89c8ab3ba644c96773225192d459ac4225325396658b34a6a4abb0e944d66bd8ebac0454cceea129e3a0892744546cd4750a91d297cd51ab90815491b1d0654953a1dd3e2e5262354eb16b8549625953350c749caf626d323ac7162a39271431b8e8bb51e2621d132c5d6e3))))
(br 131 (k 8 17 0xc712a43a5ed31a6b3ca539297191392b4c769c842429ca5ec771a36486067787b12cef21d4f31da6152d346d7eb91193bcfb5297f3b1264f8124f61ee961ed235d9294550d0fc4b1265745176418489d57d17cf637d3da645895d157e5154f63923315430935692243656d324648d264faedf6af1294b4f6a5a564589592e4c952936382591656a56d35f83f8ee5495e7b2b4c723d76486062ecbf0f6af25296aaeb1a665fa4dde16a5694abb24c5db4dc71310e234c54b8256533ed8a3592d77952931de54a0c1a4a562a8a3164296c4d5e2a55312681aed3e19cad20c81aed4e152871f69f242a77185690612452962753d92f49a5c7715a7f2be2f92637a2c5295287095296724c92247d67a3a5656abda6eb) (br 116 (k 7 17 0x4fd5e2cd3eeb48c5991f1b29c24c831317798a93acdd695a461671d8dc3c25ca77595e95aacb2a3b130832b52b0c549e5290c3d5e2bd4e3149f1c52728e5693187bbd66fb40c8da8623b13599f6f711329d562b429cad2a65a90ae49ac9d137da1a87a06c716663a06bf) (br 141 (k 7 14 0x4753923abb11d53b8c4aa965f9651d4b54d491294b971c3c254b18696655bac5d97e57b4c4ad0f5791e2bd4e15a48a1e98bbd6614a93a9dc61214555aaf51c8769856abca729576fb0b94752b59916499f62cd1d2e4934ec5cafdc6f717e7ba3b03) (k 8 17 0x8ea2a9394a89b8c719769dc3c44d76ef13b1572771bdc126af44d7677bec244a571a26579a67d9d61d6999c6ef21a89bdc75c3c47da646a6ab3a4e98c0e7212252b8d233dd1334c17e5398f1d9ca6b033ee869929e4e52995869a963e172d34cd238c895b8cd32be5e14a57ca45152769c6686534938bf4852f5d541a19455d6722fe9b310a59ca824e521a18a598c742c565489724a8bb52c66064c5414848ca871d11f59cb36989dc752d77a4e5152d474a58c9452952946686f7141476632f89898a7295a5290b8cbb2330326290bae1e2cb2f56469ab34d0b95668a0af2eeb3459794aa082a84a3c90b451d4a5a6c841265db4ca949eb2908a5a08d31c4aca82efa6cb4b294a9884ad6357a4e98d14a5a186352ba2abca597ca5f611d71898abc58ae4917dd0e2aad)))))
(br 129 (br 141 (k 6 11 0x9391e599412d4d155946538a8abe69cbdc629d76ef26a1476b4d65e29d2629c714d4a334556bf095cbd3b2cdc62ad7ef7) (k 8 17 0xef1fc9727ca731c9aafc9185c92347294a28ea52acabac8c933391f4c4b31bc4f92ca51672324cf614aab1a29348efead05abbd6649da66389f24d7e465132cc6b14b1f4c48c9755967a98d355b6b2764d4b54fa462943a94a42d948fa4e7bd149ea3298d355b5702469b3b2955a498e329cc755cbba388b344a755a3c4d4245de6749e721669197e4da765594f397b8f22cca72fd16a30a7a3831d0f47568bf2ecd331d2618e58d1ca524d5624c5fcecab22d4743176559ee5f93329d8e2acd1698a92fca70a548ee258ccc5c53977a1ed156847ccc7d15a5fa9cb54288723c9727d1f13e56936c729c4d89149afc40bad32264d104de558ea39225595111d732ad877197e7599c6394e4adde29d765f9a2759e43593695a7655bdd472f)) (br 123 (k 8 15 0xb7049a6cb35b8b75fc6c77cecc717e97cac9989b2328f4d453a66b716a9aa665e4cc994bcb723f751d5359c857cbc5797eb724e36e325e139b59272f4d666458b95bb4c4d89b1844514e825a99d6c4b39988b23c7d16e9d94ab2ccc77aa2b682ca156e2dd515b54a2de8b419c8b32fc71085bcaea52a8a5172238ce4914c8c2a8a27ea9a2eeab2ce49cccc38a655a1265493622c8f55afcb32824c96a2ce42a9a1ab70a09325abbd0d5ba8ee38d855b1c4d91651926555452966626c8fa0932b713245acdd31316e5f824cb54dadc49afcc789a4623653adc932d44fd3554d6ea3ccc9f27a52a6a8996b23599352944dab51b2329bcbdc70f) (br 160 (k 0 0 0x0) (br 138 (k 5 10 0x5ad6eeb1d6bb05aaddd6bf31c91a62e310e4793e3d9d65f9765b98f2f) (br 137 (k 7 13 0x4d966b73a51f2722dd434bd1b5a9322629cadd474be66ef09c9d243add362b4e90efb596ab775851e665abbd662666896aef5d89b0a3ad56eeb5fc3c99b1c998ef544b79c8ad8792f43e36e309cad66f5b939459a2d3) (br 117 (k 8 18 0x1375ba8e558f6bf2bc9d9564f84393e469c64da9ca2a6a1a90a992a29fa36b55bc9c9d9562aca716f874ce36ef15e159485333bcdc9b9d29b4c5733bce350d6f234ac55a464ed472ae724cca774c7c5f96e2869ca3674b4a850794282de8674a17637516b5b93e2b68f552868fa953510a32a6b95538fa05facf31436d7656d5a511498a3f9555535295320b750d393a50a242b74e4caa71f498a1a2dc793a52f6959542aaa99bc81cd7eb746c3ecbc4cac56a14a9925e4fa4652ab5a30f) (k 8 14 0xaf97adc06724d3643adcbf9795193c6c26aa39c96e58d4b4ce5f1f246979561272aec699a7f2f2ddc627f2f4ece91871e53f2465e5bccd7624491a6a61535556d6caa9c21ed62b7315c72ab52b698a724eea34f2769189b5bcce36ef2469d85bcbc5bc7d2371956c7286166b78d846e9e9996ab32be462c57621cb10f65d90b2f12647e4615f2324e8626f534fd2197ab416290a9cbb2be464f53797c6dc60999788727d2f56b8d8f0f05565f1b4cc97a3dded3)))))))))
private theorem closedC2 : ClosedState 0 238 (0x1005000000000000000000000000000, 0x121d6408000000000000000000000000000) :=
  (br 103 closedC2_1 closedC2_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x2001004402000000000000000000000000, 0x219c4219000000000000000000000000000) :=
(br 91
(k 8 18 0x344b314721d3d4794b28edec718e28d29215a214729445f30f08753d0fa59d3171a32f1f6514a5b2947182832ee925688b9065da3aa518e4596aad3b8478a55dab45da744eb065a21e93a1c4d94e43d3a56ca6224b53111e27ada539d31d51c14c63a3df60ed5723e6e359670f0616393a8d8e6ad21e39a0d42db14e4197e1f72f53d3f49d3726e8f2fdb636cda284a33b8bf4591713a52afe427c852a3c7763b4c529361665f90e5694e478931bc8f388ad509130f4e856a6c8129493136119878ea4f3895a44a75161125094f0f60875474875cc772249b2cc8e87921c8b44ab4a510f50a4d8e10e4652d4c4eb4708963d4288c3c3a529509a252c7546ef03ab6cf92cd423146d4491a089284834b95a4db6c87be56a252a383fca4792261e56b6c4a5198795ab34e9a2cb)
(br 119
(br 81 (br 142 (k 7 15 0x96afe74ccc266675ea5a4f52b81a2213d1ca38dc53ccf5709956529a1a1e132acd0d3d4c5199192d2f51111357959595a5192649e91e89a3b1cafb1ebf92d44503a3a9e14b2b53d29ab9dc40e8ea7a86872ae284bd2166617b0f51531ba9162ae99a3294a25a75ee5b37132bc957aca329496753d474cc1beb75743ccea7) (br 152 (k 6 11 0x515156044cccf19485494b4a2a668a9164ea5a90a455529263adea3b0e998a751f1e5ed6f51d3396cac629454ad42265294657b0f) (br 162 (k 6 12 0x8d064a524ca112d3e57a43957472537129e293194855b635541853d909638aa44ab9824657a4a5424652381c3c9693343c53a8649d5d0323894a32a1d5d034b4c32b) (k 8 17 0x51d3787c45031d455622b2aae2665aa49554869e5254fcf9214552dc5a44aea52485479aaaa17a4b70e2793b3d4ac99d2490a234f4895d4a535554a7a4717a912b4bd338aa1e90a3294929a6aaa2233d554f91d27cc84a4cb523950ee4288524c77b1a940fe7d2fca11d4c529e1e529292951956922aa88ca473550c8aa333328e2bea3a445a52cb6c7812c6aaa1e088b0281cdd4755e9f0f3e8892647922c9d0774595740d3b4f4896352ddc444b5aaf294661ea3aaa56885529224d515465434ad3315a8ca572db1db4235426282b4752c8da319e53a5a9d24ac3f94e87142969d42d656cf40894a85a24ac7540d2d609322230f1d44d60688cacfa0f2689032b43cad5292d43c96c44a4a7a96c544d4f2315154d4b27cc852359)))) (br 99 (k 7 12 0xab24cb30ea94a1e29cab2ce7a6b0c12f54b5092b52d361270f475662247556856a563f1d42b14d56870c1234a5244750a62d9a23fab6b215a87ca523466960ea3fab4c12f67a7914e9892b58d314ecce14f2b2c915489293a8acac67529d5b2f0b1a5a9fa9d42598614748ede422d4395a1f29528aca3a7f29d5a56579524f94656b21) (br 96 (k 5 10 0xa721ca4a5a88916aba674740d2b0874e97a0ea44a1c8f50895a1d4f0f) (br 90 (k 7 17 0x15551c45a762d91d22c8f438ad5551d22c873ba6f3f23a47488d1c7721d2b45895cfe6e22245a973fc3848ece9bcfede8b99c458ce23abda2ece8b9cc69c8f50ecebb86750e8e3ba2f631594764297a6f5727e4eb0e476ae4766e23a2e5ad4d50d4711d174ed1619d1739ccc2331124d3a2151124d4a24d5a2248f50849afc8f17f5acce4ea1d330f2569190f2b52b8c843d8c8b2764227a90d1d6755e3b03) (k 8 15 0x23d1724235820c848ca566b4e9d2a72cc988a73a888d655a2b4bd0931dc995694a21d565ecfc2acbd9fd5ca7a66a3a62a2d2d227f093184895693224d4a2fc6b21c555385fcc4a524c49d5c90a62a126e11956a1ca7a7843a9ca5b1c444790f3b4ec3c23a895694a5591955c4761d7711e3f9574717f3711956956874ec0c2fe8e2baee9ba2e284ab43821e2281a2e3b8993a5263086324d124eab450a2281926224eea52ad228b)))))
(br 103
(br 139
(k 6 13 0x11d485191a13a6627c93190a3296a049088dafd2114e59a32e940e3c52579264e9988bb94a428ca3aa526ea1a360bd1dd1d4ca93314652b5f91997a424ac50a45d335)
(br 155 (k 7 13 0x9aa7a5e93d639f23e62245511564f9b8a445e9675191628c8b6898e2368b1fca759c3c4bd8e9980beda3ad44ac8eb2d1f29d518bd6985f936a345cac2ce45a56a3236a72d5f225645a8da211695a8cb529d7a59bcc27eb56393548d7a236a329ca5688992d51b59c742f5364496a146c75293abb) (br 147 (k 8 15 0x23a879652f52d53937672cc5ea4294966cb2427ca3a94d6c88a2aa285fc453d448f227ea2a77215452d445f21463c97e4b2d239204a54c85997b3ce5a28e762cd968891c4fef655d11c88d12cd9799accac94a427c95f5ad4d514accd6574f18a79966052a74753169aa2a7b210bfd1b2b2d4549ac46574918e5e8d24c8294d22c932d11428b2f4c73e5222ceb9a9ccb2cde61327caf47cab32d5244c92ecb958b32fccb1972b87cc4908da4752b5e966e9) (br 135 (k 8 15 0x27e9790e28d192329d53d9c29d1914d8e4e97eb31664649d5393d5846d4bb2c29d7e65967550a129d7a3691b7c88ca9da24596663d0c1a229ac2a15cd4e29d7a9d8c7275661465994ebd4ed7e0d659d46a75dcb3a5d9731098b2d46358de32cbd4188b5984cad49d2eca34385706b08cce2fa8cbb0dc872ceae0f24593a5d94a830bd6594c4bd435a8895194abf4b8a32d4872cc976391913af919651b44b314643af4c753cac11248ad4992ecb329c9d438a53c8d135a5efb) (br 151 (k 6 14 0x4c519079a5d1b509324d976518f353af427eaba5c9b29d7a2f5465d85daf4ef2b12b51976d1035a9c9b21c9727e338f2219de564ad76c717e29a3ca76a4c85454f53595a5b03) (br 171 (k 7 14 0x69ab253cacfb2c6aa8998ea8a3ccf4142aa98a59e556b4ce568cc845e966e90559767a3c90e4d94e599460979e90e53cfc3b2ce8612e69977211a6870bd34d4e118bd34cbe4da8e5648df61463f976bd2cdd34f) (br 175 (k 6 11 0x46d454551947474a94a1a5634d4e63e3c79ae2b1daca19d27d8cb98a975948c81a56998bb34d1b3b88eaab673f83e484f9256bead6bd40d2e2568edf5595ac6f438a334d4f4f) (br 179 (k 7 16 0xcea5a8d7b0ef6f1fc9729691a56d30a35ea76bb11e519116594e798466427ca5e8733266919454ce570314a4c97a4d942484bf5a88b1fd034e976698b31172b3ecbb1a6799dcae2564d97e2d8ee9d997213e4445424c97e4856abd40d2e2d45091e4c936bd136bb2cd0e1d29721cd35382cd1d9e9747921d8f3f) (k 8 16 0x9d26cb32eca303e5234f8d9a651a9c4457a7c8958ee9daecd3098af28190894cd49dc457a4a5197ccfc5f94e65a869a9167cc6c8da7653e5703cb8771e68ecfc5fa2c4c4e9a788ba1a332129f03c3a5c2ce96bd8b38d94e998bb5552e818aec0d339589b464b34accb3ec509364c966871566993a371365f966959f6a195c5d9f6671439092b2fd163a4792643c89e439d2a15ea06970bf3a52e8d9a6a79fddc59a3a3ca964acb3438a72cd194ae42c7262819664ac95a1cfbbb8bf3cc458ef210875096a5f946bd29e7dbe47c9f7874b98f6f)))))))))
(br 99
(br 129 (k 6 9 0x21e1fc4cc3e7aa4acc48e228b927968bb0b52f4c147c3e33371595b53baf97f2ce4e9ba1e293215153d4d65f2b) (br 105 (k 7 13 0xa38915153197a7f3d2b77308fa3a2e9fa3b1917a0fe3aa5e358ba8f568498ea8f4bd462b51d5288ea8ebfa3d3f4bc7f062239ad4f370be8ba7e2ceaad65772529aa2b452925697b314ee5f2b0bd2951e3f88f4fc4f53894aae93a3c6f5190efb) (k 8 18 0x4bcc397c475591a4ea7691223471224911a49325d768f0ad304932951e6b098ad4a34893f56a3a2468f17d2f9ba329b0695b5879faae8ba8e0a65da3e6e2b4bb2f8a525e9ba6cd74327e4a54597a4e4b662aa931a492f56d17b99314755751d17a18ad14733a663254587085478df2d15a44862bda473f4be6ea70ee539635dd152529aa2b454c65e2f844a46a79fa1f2b2529891d48d4523a94d2d9358c8ea47574788ea3ca5982baab22246b6d8db37cdc6d97d670f26d9fc9ba469da5757b789bcad1d4a6be1f294a8c972cca4d7c96a5227b47556928ea6a8f23a4b55a7f9388f57c4b51edb21c5f8b82a28728cd6c7889c093d28d2b53a844b9663e52951cec5697653af495a52276895663b118795916a468895697a50932871115697a5d94a599e4245474ad0f34856a9c7fb687fc3b6e7efb)))
(br 95
(br 105 (k 7 12 0x26242cb4930911e5b624e4249e06264a722e2ead31493a2e4b5112154e9d09bcad1624d11315f2a30a3a64fe1ad161e4552451e3a9261d4474f248933374bd46bd25a8892716d1124df21fc8325d3b2162e1ac6f23c93818489a45b2150324db6a5) (br 121 (k 7 14 0x8b97a911174de628e89e2b49b2967e32d3a7f22e5eccc8ba6e45d3b0314e06753b2d034ec3c2f6368793781ad41149d13e068b9314f5f23694e294ee26687a9d7a50d372069d3b5669717a81a564ac96a5e8dc0e6e1359bc0e9e4dd2b13e8e4ec4bc0e1ea3) (br 109 (k 8 18 0x930c249912a50893389e0fa99294fea726c23235912429fc7740c65a36834c9665293749833a3a27c9d034dad45552b3a8ce418aa9d449cac98c3c11d131d22e87a0d6a112b548812c834090aa724c61264911e57a11248ad5364783fcb448d25033b493529669703b8d630af5034b5324dd3f4991e3b4934b86750d368b2ce4a6aa4796644453ca52d4566ea1846d2241921a3a1e56b2c4ba4c58d32a49f32d989274cc65c3e569d) (k 8 19 0x51a929e8f28ca74ad132075749368118495906994b8f25595a25699518991246b1d4559364c9a47948af4245473fac68784723c9b4b89da6ea3c3d46f924e8d9124c84d99c7f2144890b0f2243f8852da654e5e8774ac6323a95c9d2f1324889e2f49195c3d46d116725e3a968ad938cb0b525ed6bf87e1bda75187d65c9e5649c9fa7b2b3e51b486be12e4f64f1d4869e29a9ea8b2b28a2b5795a67b214761e4f65e1112aaa35fccb93a5f2ba4a2e2a29e86321d712f66b115145194a959662954549cb356cb66e4bd2754493a7a8bc8448a42b1cd5d225c518cb4ad2ec390f0f0461c97a28aa332e563a95b3715a4ec5e3303))))
(br 135 (br 83 (k 6 11 0x94b44b33e4a3484438f951a8490946bd093445f228c875e966fb2325ea5623294a74d1246421294ea32d11b44e98cb33e4d63443199c9587c3e537b3c6c12b98a65192252968a7546cb) (br 67 (k 6 12 0x28e6e24e628ca3d2b12e3facc6b16a5d9461b6b545cbb1424caf52e59bec1a4b347bcc0998ea428ba4e8fa789096693cf52fb38d609d47c646b45d2f9ba5703) (br 63 (k 6 12 0x23c22546489326893a56966cb12ebfa9e9885a94659a5d1965b6c5184e91edb344b32b596498f988bec478ad9e8d659835c65274bc97c466f03) (br 55 (k 5 10 0x36c819e6b332c4dc9755cfb2cdb628d212cde66594755d2732cb31458ca2297cde068f) (k 8 19 0x22c20636a8ca6318d7370a39e99659a6e7dc9c4597681c5c126b32eca53c903978cb908cb11d2b2f49d2cca525e658b38d91b1fa0c52a6e8f11e5998c5b22db640c3ccac6314c8f51a5ca7a62a19f61474f12159d1e97c0cf327ab6ae6b0aaab3a9e59e62cb16628d9743059a0c3b659172b23a94a567c966fb4b8b336c6b11ecb3ed2b939431acfb4ae2e4f0a37d9e6818b546d211e4c52649d28d962854f28c51bec13d425d95a528d1cdc9755d4628df6db1469bc0ccb4795c28c8b2867daec37a389d3eca340e6e2cc628ea4caf4419829d2eca50c17d9e613d9681a8d2e4862e5f17a8b87d8be894ddb679a060755ea849d658db5648c8c649c843c85a1f974ed31566232db1462f5b73726f030ad2d67a9094628e6e98d3c5193a5a966cb0d62f4ad6d8db51bed1e67))))) (k 8 18 0x2451d2b4244ad4f5299090e9787751a6ed128e4a63a56af4b312f1fece27a8e9feb623a9728e9e59d634fd2f53c48dfd472b66223a4bcfd4f9bb6c23d2fb389d25d9628cf92ce9e748a39bbcc98a7a53d3159db69b9377cb4cbfa7e555472b51d6d8c15e966fb0a11dd2d444de32d6b9fcac9b8fb2794f1122789ba7abedb04f1ce7e69ba46b539434ad373ec42aae50a5a68897214c15e84292244976db3447ea79789d304a7a0620503978a720c896d94f50e42972f825e9e4f0a74fe628ca6e959297da072f081ba45d1e4db4852e4597cee12d5cd196d8d6a750c2454ee94dc53d3753b4c74898cbce94bbed033f8fb25e832cc0be81698bb1fde6a38bb1fc5f6da9d0e1cc96a6e7daecc124e4dc8d6aca1967332ed576d937818e927edb7da5d1f17)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x402001004400000000000000000000000000, 0x219c4219002000000000000000000000000) :=
(br 77
(br 119 (k 8 17 0x24428552445128cad4ad13363d770fd175e94249a22b114645b4424d625e94a265192256a4c4bd40d1151afcab2229d911284a3589565489946448c8d115eb3c5a92667acc5ea225091137894ccc832cdf6444a12f54629ca14293b4595927a894656ab716f4de665b9164b4bd4edf64dda253844a472d16ebd267034ee9a29abd63c4cec33b25703c98b7cad374ff122bf3b4fefe4dc499673b2f468a5703ba8d12568cad4a74ec9592f3327a95bed37ab82d52363d3254a52bd16757b58fb2d51929e22c7) (br 103 (k 8 17 0x28e96aba665d1a28932d2326a99c6c2ae5bd8d511895ccee889e5763f84457648dbc7f61d634cd164c5462ec484bd88a9b3317a3bd5d2e1239ea632127b538dd3c48e6e958c78c8a94cca714ec72a8bb31e622a4a1a6ebb8d8638891cd173316e5d9bc7d152a74bcfc22cc7998de3e93231f0e486f2267354adf6f71376897399a9e748970bd4bae73318eb9b46572712d16c77214a1528c717abb5b8a9264e9464899a85996f2d284df17) (br 123 (k 8 15 0x4fd1b52e064a67698afd731292388d9fc6f4fd424792146cdb4d53f98b2c5fa7eac8992a6635b0db2dd1e40d3b2f48e3ccab2dd4226acb4ee634f053932bd2a67a8bba44ccf348e7e31d239a837a9f335cc9348db7370de558971dc98a9c4c94e99ad73f0e9a797d7f6598e224792e699664b9a5ad7d65291463de2c22d32448f2aca526b2d21c8923cab294d5453532aca53313a57f2b060b6cb72acbb45d1e2dcde3fabefb) (k 8 16 0x12b1f46b17a56ba4f32369fa9e1a24297a1fd1b4856a4bcfd96459198182f4854b5173f08f32e7eb1a5d4f40db6074cad3751b2c658f30393afcfb17e25a8b19ca31cdb64dcbf1acb332ce99394f4d52754df6b72b6659b67d8bf9596f57c9aa468f17edb30ecb9b831956bf0fe95484870892327f5a86e0fe8cad4a53e889458a953b6e7ec70a793755d439fa5ca76d95636d21638c74b5275fa06242bb2aca72fde717))))
(br 67
(br 119 (k 8 17 0x16a54a8c733448f29c7b14653a0cfb2f411245ad445a9cd1498f623244ad4d14188525d431ec8b107637d88fd8c689e46722d2d3dd1b51adc4b91b51aac53844a8d6a6892e1cc852e69714c8b50c3a94e68912a35bb6c5b8a9265195a88b16b1b4b92d5184cad67e152b581acc8192e40c81a469e344ba25d1216c6722d6346c4c8928c91241967035aafc116f72cc73225322768896b2dea6a1a4ccc91e559ef032cc8b5a8a9294b72fc8fa5a81aac7b12630912a322da21ec3d9cc6322c444a1448eaa32cdf6c7) (br 103 (k 7 14 0x2a4cb284285525546d3125c5e952638a7b2a36aa5191a566b51464b97a5a9f45985ea2281ace9ea184453159d3e562457e8b152489162d94f4ada651a9c4596e5e903284890b55996e8b548a94892a5388352946d112a54903c398e5a9a22a49892f4f29cc73466a1a2b32fcb54d54a990774b51f285524588b2ecd34c5665a4e90a72a56f534457a4c4974d48959d8e22cc72eda24dc298c641bde56fb) (br 99 (k 8 18 0x95a8c935ec730eeb522d171465988b97c8faf92d444fe1673b444bd87844a8c73176b32a296d4c14ea6599477f306a995159d5d118fbeca393d2fd17a18b1a96b5aaeacaa33d4b5278f84c96a15c7c6f2fe570322e3b917959f65f8e6d309318c7360d432ce7e3e85694293954b7b1889466a22d41e97f3f4dcce12a891a49fc65da232d196894c7c6f23d5f7d89315c612247f4c8993ecbf69b2c4fd5360cd328e6e1fd5f4f50f7d93f3ee56f7) (br 123 (k 7 13 0x2ecdb2dca7277313a4a7af2ac8bd1dc89256524c84a9a5292666274b2c4ec699565dc5d53a7917146db87abefb1765ea7e27ebd6587d94ebd2d4c132db7370abad6bb176a32aca73cc4aa065eb2cdba7afe176529b74f176ed5ae7f2b) (k 8 15 0x1733cc6dd5c3cd772d30460d8c6d9834b1632957660cfc46ca3659f62cdb61f6b3305a7270735d98259956818a77994f1bd5f4fca76991f17049cd4d128e3e8b9275bca9a87374fc20c5f29d7629ea3a5a7e93c7c8f6d94f49ca785d3f91f3724e47beda62d46991f375fc4b9771f65adc5e845cfd4b46d4f49e22969514b45dd2c6749e3e53d170b59f92eb1c7de64ac9aa8aa8c7c8fd3cdb45d278184aaec36c959fa5c49a6f1b11923cad2651b5ac0d276592b4f5270ea5ba76529178194f4f17449d6253b2da6bf17ab392a2a553599a28b91614649aec54c8328e3e262a37da6e28ca91ad66b714f49d662ccbd22df6976d94e47d112f57e47e06276256eaa8aec232b559a5ca323e47c8b5da9c599a290a2e4f51981afde70f)))))
(br 82
(br 104 (k 6 11 0x11f3ec67926a30a36794e56a552123e95c0c5594e5a9299095a28d6eef3cc49a1e5995a28d6edb0cf3bd4663922bf) (br 84 (k 7 16 0x691e8961ef175347bca4ab418694a91f448eeb70a3679b6b50268d242926a89db6114719478ee126671269144b1c3b8937d906bb02684a94aa28528c819fc74a648f2559e6d8a3255216391731cb57791f232851dd6eb3) (br 144 (k 5 10 0x794a45671a588f276a532b2f2146ef94d0c95ba531) (br 154 (k 7 13 0x38c64790cf5d96e28cdb5a933638fb55537b48c736cbf2dec229ecf17e511f6ab4ee22896d5591755f56d127618c867c673233d994ee22c089d94281c5c8cb3ed240c74b3eb2b10a7a64b51e76bc48ef33d31b4931ac95947cf351) (k 8 16 0x2c44296abf1626918e539625d92d0c57e890895f9ee993a44b55f8c92d449d2a69191e4e99d88917f193a4a22fc8b2b4b32d53240cb379eb4b703b9e75153496a9bc18ca229893753d31b49d3d5044b1d4231cb33bcdbab8a2ca494de5555b63e56519818e988959284acadaaac7d1140858d64e94a46385119aba06888988f38cab293cb48cc0cacc4503990449d24c9db691d3615e6ea2f2b492b50e3375a88b13b6b298a524ac3d253595844ca5351c697926519565514a5c11322c5513b6323336d6258d94f565a1618cad3a1233512c52911f53ad62c3195a5298b9f7c11195a512c6a5258e168a95)))))
(br 57
(k 8 16 0x599770f11f65874c7d2769a9c98a868caae958db9f92b93894a54790ce3c982a336e3ec7034c723892ab32f4ab4c91229cbb28d625ab3c9d8ab304bba7aaa988c71be56f714e6899e264bd559665abbc0bd2a52e3fa36cb2ee1e0fb9393557d278da5a4b63ecb23e8b94245b4d4e0a93faac8f2ecb108f7da56bd7b8d10999ea2e4d50345d118f9f6b115255946bb13f2e90a81a2e68a42b526a88af59e4f5110449333d9fa7656d3b87a4ecb21eafa7691aae4d5679393534d318bbec32d2d22c799faae8bd0c9e93d2b6b288a631f05d1e4db9f9ee8b8afd663f2b6383dd5649946459323cb1c2ead4db77a44b7)
(br 52
(br 72 (k 8 19 0x63bdcb52f4558eabf0b2b0ac468b1ace8ef1a299cf58d25a393b6c2c486597a8fcf662a9485111114a9425aa245897a8788f639766784bad48b2ac9929d6b23d7e4f4891c45e953612866e0b25099f3da785a94e47055afca731d3d33eaa5919e6b0cf5ea86560b1aaafcdb779374ac0dabad85623a9da44d544ad14b5aaec9ae69992679cf54d7d8b545cef33cc72f54b36ca7a66b59e73d1765397e3927a6112a753b663691e4549162a47b4a92e4c94218e68cf515558cf344a722cab3bc68942c736d6a0e2689daa92547529cab5d8d125c9926a688eab50e57e40ca920495052d89f64c9db61206779b64092a196992ae6b9158d6436cef19f17588cb4c942e9) (k 7 15 0x2f4c70f34b98e4792a42a9cd1224c1095638f26097a9914e5e8794a52a25532b31151e57a5995660a8429cfb3a519458f22ac7dbdccf5d8fb5652960ac4346b2515598a8723089314e67a85622f4d1486522e29ada5114a51229cab25e32b5))
(br 47
(k 8 20 0x344a712a74ab2812147922422546599563cb040935ea06bf1a2cb29d4619e53a8d66558a30bd51a7ecb2ccab638b360a641c8a331cc13dd323c91274a843c9471ad1b3bd462fccf5d8f760ac4558bf4a9422fc6d5696225535888a6aaa8927a77a56a7a87610ab2897a2f472588c733ccb2c4bdb8de46daea4d54d7b92b890c73bef32122a9ecc55245c2e8c2952841497a4090a4a9122e8ca3894298aa6d216988a54d12f21c4a1b4a62a9248c75a51118e1c9625eaa4b213d2e902a905232cb2b13b4589765fa9a679e6390ab5492475ac8ad2f55908b9f6bdbc912b1284f223e888ee42b3c4990abf0a754a4255b2ca17490353ccb3442c57ebd26a58a46539525597acf17e3cb1d3291)
(br 42
(k 8 17 0x6090aa72acd1224126db8ca522e2949d4289eea72acd144ad45d8f2608b522c792ed21478a73dcef1ee77ced26b10db3dd7ab8962909a2248ab2c512ac8f274a8440d96779a6678679e6b15f98e6895a3bcc734556508ef36cd1484558ab31cbd678c75d8ef49816a4cbb5384140cf46899e33d7a3dcdb5dc545dbb422d4e5851eb154824cf655dc4394446d0605633db4943350859ea9a9693db493ddab1228acccf5695352dbc8ad3bcc72eec2a93451214ebb1354ad526d9de8bac436d174857ead285d22241ef795f87b67840de5765e73244ac4e9284f291)
(br 37
(br 91 (k 0 0 0x0) (br 72 (k 8 16 0xf73bcd331c58d34f30ef58b3c5a9a2568511746324c2e8a742a04bd9e82e8da429ec6324c812f62a31cbb768650da771969da068f97b4f4ac410da328bb6158aa45a847ad493659a66395a538d313b24cb24f66ab52f45662aad5f83aafca92f54618c6d1064792e519a667af48b0daa93bd629917a5d9153b55a2b53233cdb2ecbf26562509e48f92b659a66d89f94ea9484db5d97e2fd5a42942e90b5588f64985a9ec631d493c48bb45c589f461748cb2fcd11967797e67dc6f20b1539264bb2ca33bccf2ec3692abfb48951b458cd62289) (k 8 23 0x7ba644acc712e8dc0cef4c9d2206991ec9368881a65020c765926994454ebf22431d32309312151526242de44c54fa8af28ada4491325906999e99268b3194a4e9184752f2a88923aa2a30a0467b4546bd14e639034457e6db043054e44aec688679da53a8c31cbfa8a76d34c8a760acc264e94557a0ef3b4a751a656660912a11ee799de5986b46d9e1064592abf29da633d763dd82b10e214a6228ca72c8925c46d345110cf95a6e7dda5794a5122fcbb36ccf31e32b5)))
(br 32 (k 7 18 0x24c95214508e2689622c873290496d9261ce24791711b5115a98294a246096a589122fd0f31cefb1858a54c12f4b52acef29c8525c89a78ab344c1224b52c67719162448bd21542e910fb0a62c683458e569635aa4ea79773d14f2cac45a9768798eed1d6b29d8edc48a13c94f49c214b5548da3a92b89445123026d9de8bac445d7ead285d291) (br 27 (k 8 17 0x94acc5e9e4d1214a72ac06f639a2819dea35f8a390249a8d7a31cbf558a334c9759a645198e53a241bd8e3f92e4457e31d665d9563dd4ec11163c844b3d4629cf760976b1126429161a27568551184c12c4718c855c6492344b11c6521b488ad28ccd48134512b51561c8ad498b5534f3409214d5622aca713c2b99e49893c68b58a8ea53956bf0c7428fa3294e558eaa31deb14c8d12b45d102168ba568ad19772ea90a5ecf4264ab6590a4997a45a7696c5424d8ea7976ed27a47ccb2f69e1945db0ac55243d7d22d812d6499da52cbfb0e243292a369a25f56b24cedb8de4676e21c8ef58da436af2b4c451247c8895642b3c8fafc1eecf1fc9729d565f9b6cb74849afccf2f42fca333ef236eb244ac4f291) (br 147 (k 7 14 0x214950c795a3eb3a7e12eb340cc7346b24aec2990b34c9625e9e4a8a22892561bc8aa04ed4c840d7e9f99f2b53d12225f76913f9b9f7290611d5295e8a32fd62e9053aa489b4a4232cbfac8c71a6589ee6f196cf1323c912bf95854913694443a963599b8a72acf314f9a9a26db2cd325668d65f617e3a963598f888ac4a12b5d291) (br 157 (k 8 18 0x1467baf2b5176c12c449868a8cb31c93776881a8cb32aef258a641ee9a99ea32c4c14c96449a2a3bef2449e46984bc3d1f799354459e77c6433d465dba43bcfbc7ca42fccf1d4932f4b1284585713452628d0276a66f25c51112a68de51212e8fb2cbb24298b1cef33c3bd269aee55216b3517e77a7e9316a813b43692a891de67a62a9b4890afccb266bb74a442ee1e32cab2edee0c6a32c4b32ac4c8b23c9d2915f831956bf23dde22479264a189922519b0921a69f58e0e932d222471e3a97511678644dd2b3eccb7b90f1a665cdd4729e5aa6676bdd175f851a6479465291263ed52284f223d32b4a458e15691122c72cdde2a5191323a4aaad2b12f49948cd463a33116788c3b4cb34d035fa2e4fd0f121a3a6a76afdee264792a51950d5727f4d4458e16256afcab2cdde5453d1d28cc454d678b4b7) (br 167 (k 8 17 0x2fca728e53c7c4b94f0f12a5a9b65e942b9aae81bdc264b19a8ba918b588b3c5f9663c90a4596aef16a4acef818a733d318f8a72acad2ecdb2d622152b3bdd47132cf4dd1f43c75658b52fd0a32d424f475284a9625692657a912dc164491e4992d4a32ad7e32d4e1f6bd2857355d037b88da8cbb6786d966a3778b10ee8ba3e23cfb1dd9e539dea92c226e8fdc6f25871240ed288a248fa2219cbf36d9642942e9196699169923e5ea2277942794896e230995f8992254e2d59e344b5778518f2952d48b25c8916aa10bd518f24b982990786789987b2c9590f77c0c87c7c55a1f110794aa42689d4448f281a2c4caf45aa85222d) (k 7 15 0x8bafccf1a6a70bf33d3f95a62f716aef0a1319de69b1c7795745d9e2fcee2fc5daa4e923e892654e081195533d1e4990f2ed18449a258e0e9658ee49ae65aced819425ecf45d97f2b1963b943317ba443b8ce36d4e4c5ee7786334d8e33cef0ee7bafc959459e97ec71123ea1e248ea45942a7488b4b7))))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x8002001004400000000000000000000000000, 0x4219c4219002000000000000000000000000) :=
(br 77
(br 121 (k 6 13 0x29c8723c9729e298fa5392b53d375e99648562cf14eab305170458fa37b0e68a8c9d30e3713c7f67a06b3) (br 86 (k 6 9 0x1fc2d54e25cb55b92f63b6d0317a5b956f70fe438b53b58e4b84ccc54e1e56e18e539fe6e0bea73de56cb) (br 149 (k 8 19 0x3dd172cc17aa32d49721d96638cb819666dafc29c9d2c74f518a314da2b9a2e2f4c7998c759b3d3f13f639035f8631a24c94ea7a66a2a8d9e91157162a314d9e7d9b65993f6385e90a88a0663a8cdb122cb5f8846589b9a24ba8d332cd9e37b1ebf8cb40e9e9f8bf31c2554631b3d222f037a8ccb36d7e59853afd6f3153f638a794e2f5a299a8c5ad4f51ae699bdcc7678f46596231d0336d7e4569e9f8de31c532a64ea8d9e7527e7d9ee37a2e28c431bccb5cd331970317a88a5adb5f96667) (k 7 18 0x5a98e51cc4a9cdc639565bbec98cf50318e5eaaf2d0d23eab23a6632144488881d654918e6d97ecc9d23ca93214d4f94547b9b77f9e8a9314b509967956bd1467b8cb99afc5397edb17e4fd9667b1c55a2e6297a5f98f7f988db5246399f5340d339b8c73dca72adf69114628d334ddb665a067d847b2cab3ed172fd2267))))
(br 82
(k 8 17 0x14f47d033dc96bec7b845d9e7daccdb0d151afc7698ac796863a64a93e467d258f5cca11593e6eabf9d31f988a4942aba774d29e5396b451b663bb6422aa96b3cc788cac2c4bfac85fcaf32a48bf7c91f33cab06534477b2a5676b1c69a66518ee42afc5392e638ee5f946c598862a8a76cad1f3a64233e22912b268a92254d19487d9ef2d7c8993e4e94a6623e4e990a22ad07f262a31cd032628b679293a5214ad316d9317dc3c53a5a23e9594ea7accb12d59e55845d293e54ec52b5a6f3)
(br 62
(k 7 18 0x18a525598a9da166aa5269a13274cc4989666a7c8f731e4234c9733e2212e5ab3cc72fc5e0b315484f94447a29e65accd12d45a956bf3dd1733cac31ced95a3e28ced98a2294890b4e2a751b65399e7dc3c4b996305a62d4c52c59ef3099b49d22c48162692ac88a8409569da4964bd17a993a66231cbf2f5f229298964a4b131f1e4f918a5096ae9908a4aaab0949b4b0335484ed4562291)
(br 57
(k 7 15 0x1311ac8f47cfb0c71a24a97aa7659d22c651966c729df66d9eead11f13c6f638cb3ed4e7bcac10cb322d8e5b94e47d9f0f0b56592e8b946878b53154f32d9ef30752648712aab538fb10d3f1e43da2d8e819214c4e94adee29d1f43de614ec51ec8722c8f2b4ab2f44adda2b5f6c745da61464596ac745cf76d834cf42f6634f25a3459b98b2cf343c65ba431cd12f4ab2d66253cd1908893465a88c7d9e91)
(br 52 (k 8 14 0x40cbfad6ab8f66585aafcab45cf733cac9ba3eb1a562232b69a0675033acdb640d9e7dc3c539f64b83f90f45a9d666585a9a2811525a9759ef304caf454a5d9645891a6662b2cf73ccfb53844a56cf45c53bdcfb3ccbd558a72ad3f4b47922ccf40d8e26a8ba56a732d1131c4454e4bac4ab16255af5a62d4b10689f27545c875a8872659647d114b4d358a9c2d4c753a2db631cdb43c989569aa233310c4456a659570326a889314accb47d2a4b5624b895a3e65a9c8f4e9325eb4d7e91) (br 47 (k 8 21 0xacb2a88ada988cf2ff524c53d4d521446aa18e5fd648fd171a0fccb28cb2146cf304ab3ecdb25cbf0d630b1cf732c4232ccf112c72fc5e2fc5d32cf733cc71e91733cac24359aa8c12c6564acaa989d4818632ccd128c8da9d9632cb77bab428d9e7dc3c182a725d66658b167bcc17a8f25d961324496254b2c9aa2e659e6c5538cb55845a9d172c447af43449929d96ab6780c6b1538f63f90e4ba1ecb2f5b609998b2d492d6688f29fcac69cdc68c7c34d2396a628abed8e053d33658f645956993e6629b9d26294c5e9116799663a8c32d4e214cba791199a2ed30bd2655a2654655c0d7e91) (br 42 (k 8 20 0x11ed340c29d9e8fa7e5f8cf2fccb31cb219e2794c170fd5732c4214c3f55ccb178a71e8b333cac81a3e0ced395e6c29da65f9ee33dfc18eabb4c4318c5fc0c538f46795d8c605a6819d4818b159ab42cdb62cd9e7dc3c2d4c125d66559a665bcc7d94e2ac449d22048d54a9d1f27a9790e958f2c714f0f659164bc6f47c90a6288a6a459565698ea745da60eec73dc7f2c431e4618f63319a6a714e7ba2db629d1f1ecab32c74a3e9ba3d9e0d16590a5ea2333116659570316229c8f4e97a56b4d7e91) (br 37 (br 72 (k 7 15 0x222b528c569314794659c332846d902689d487264f353a3e29e1ecb0db4be5a28c75314f29f916c70c7978de29cbd8fb4c29cbd3449951a66197634de46818cb29de63d858912a7698f329d2b45b3c659161accb818265a25b444bd132a7a230331c3a932cb5182f51653dac989f34f45da6bf) (k 8 18 0x4a4539da68c7ce914e5a9a3370fefb21e2ca567983f983495a62a52561968fb2b4f3948a722c8fbb6236d23c22ed6555374f5da4b521689f62656a4ad0f3ccad2d6da4f547445154869e21e8895b375549bd249fa1f2b3a453c7c69bec96a2a94a236d23e81a234f0c89d5d43ccb44cc54b52223b4d195a9240e7a3463e748d37d96a19028bf1a62da1e7b8fe60a9ced2527ca42d11f2b51e6fb20d6474b02c492bb48fbaca922b2a49d32b2933d14f1f9092b525374866a4dd494f5f219f2b554a4ab547968f343e534508f31ccb51ae633cc71dccb3ecad59856b2d474acc73dea619f2b4bda62ccf734ccb25cad305e731)) (br 32 (k 8 15 0xf63a97a5ab1d1709769996f71fccf102448cb588cb16cf73ecf333d6a628cb4fd8ea714e2a489659f6ab1a61d4bd518f647d56bf19e7b97e1b6910fe699d4ad43c59996f317e6d8ad2cd0f5ba23955381d5a679966a7b587b9e6e911b598eea922488a42f95a89d4847552428b128a9e4598b379956a90b75196a63be43a9e72968859d3cbf18e8797f2b8b8b731c3c9125bb2c69afdda07763a8ca72ac878ceb732d73196b325ed33cdf687) (br 72 (k 8 18 0x25a458f2a35cd234cc1fd33538f631d0e5183cb1d1e28c3fd4e3e4b88f29c9787b2c1db2d58c436391655a2f0327a958a34ce6296a2af706725d4e8fa1ef30c751916266b1a4658d3347cc643ad48f91f1fd96b1116c753b6c90a560c6a96585694e8f1f66f47d2f63854b14ad2c4bd7ba2ed316a4ca2e9b8c70ec6316c8b3ccb12d4ab538d126491a22a765898d3c2a4792667acb1a71f3a499cdc8aa238d1a244bcd1ecf15645a2232c8b2aaa3a1e99b6ca610a6f2ac74a36102558ded129d332d9168891b4297acf1323a956cb31d460ab95a3f210ab36da28bcb496c460647c65a3e5ecc4f9332c49f244a2f2d445a6bf) (k 8 19 0x22267555292228ac3c4a551b59daf30598aa22ad21e2c9e667cad53652275519e832cf72ccac3c962753ce5a4f54953e2a47ce92d6223451f2d64226a8acf59d14e69d556113d769a3493a429de656a1f3716a4c94e769a32b25a94a2afb25a8aa5288db48aa42949218fa0688d3c320a446aa4491a279264b50a1538cb285f6285da4a5a24c8755a8640b591154461eaa91140d5a7988fcf479a1f67555611a3493a4b59a33721e699e6fb26aaaa8e90a228ad3eb3810f728c7ca92b49665652521aaa522cd03568fb40e1e2cc53b3ccb79d14196f723c972ad0f2dcc719647b3d462dcbf3dccfc1ae619c2f51f679b660c3cad5987bab43a4a3aaa56a39d6a632c748cf2b698b30a959b3cad32de731)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_3 : ClosedState 0 238 (0x2001004400000000000000000000000000, 0x84219c4219002000000000000000000000000) :=
(br 152
(br 77
(br 121 (k 7 14 0x9fa36cf08b9f9468da1c5fa5c29ebf8dcdc25d7e51890afcab8dcbc97a9c46d2d4554525e9fc8576518a95598a608689163eaec9967896a36d112b213e57ef717a2865fbdd1b485334b4bd5d8bd305565096717) (br 149 (k 8 19 0x5392ecb22c5da66196972ee7ecf0bb28d964fd9f2f048f0f510bf4eea290d8d9621cdb9f9f667b1c5f98e31f0e31c939fa66c79635bd334fe5a31e76ef05f97a96b6ccf99c5c2aefa499b676b2a33caae76b2515514cd55a69459a99194894d0c9364d33ea9355358916a993e4e94a77258d595754d1daa8df4a6a67555a523a4894b2d7f1ecb1956779b72f1966d9de7364c2fccf6590a90a8c9348d33c78c73bccf63d615094f574c53b53d12f5d9566397e28d9f15135b7b1ec396950e9f514fe763b51518f451766d9825f196cf19ec7b4ec9adebfa2e33afee6156cf2b2b7a768bafcef4fe5af7) (br 93 (k 7 15 0x2428da7f2f16a488d11c4819bafc8d91e22d0e06e8b124712452e22c6f3456e266a2a548728d559b868cfc5397859a5b214bc1d4d296afe2ecf2c6aaa7e678cb11cb548e6e8bb1c9b89dd3cbf4dc8b9da574b558cc79dd0d233488ba4669268a348d373b8b55a47ca932106f9096ae9455291024196aa965863a4248b446f2d48aa46a4bb526246f9524a945e5af727e7ba5e31cbd8a8f74be2e96926fb) (br 86 (k 6 10 0xf712eb72acb30769325f1b61da7e3b9bc7f7bb2c1fd235bdee5fd5f47a2e50c6328d23978734cd552ce7e1972f4fec6c7) (br 72 (k 8 15 0x3149d0e953666a9c5c7b89abdd9617e2f12d9f1b1265f94654956678fb2acdb24d7a17acf6283bb3d3f0c63ba5e9f9b68abdd960a191bdd2f4fd2d1f65fc5d8f630a763996678cf3bca336ccb5e93f4dd2f45cbd31d8a4b485236932f4a35fedc979338b867afcbd314ed19ea9b2e362fc6d956b53144bd335151536deecb2d697a5a8bb1ec7a912645d7a5591545d7e22e91b3d8a48d979b3426293a1b73354e2e32c51b3e3636ca128ca92acfb33cbd314455eecb1497b8bf8bb1ec77f) (k 8 16 0x3dd330b72adde67c6d2d18e36e67172922485e9a48174c8414249982b777956146752749310a51bdcdb5f85598a54bdcb7658811c4a32759e1ee439b6bf2accb33c7a4ccf74ed2f4fd2d27e99c5c2d49d53c49bdd7e4fcb765c6eaa2763065e91bdc5fa5e7bd2c7ba2f331de09e45bdd4f45d2f5f8f72dd971bd481bd6ef71464e9525e982ef2ac7b9265e9b6bf2aa389427b8f75193acf09d2a5ee3f946cbcda0c1cd6e46cf71cd6a2d51629cbd6394622ca31163f9467bafcfb1ee5b9825fb6c7b96ecb12f3dd46cf41dfc0931ccd2d15a8d14592e2498e2f49338946509322548b3bcfb27edb2ac4297a6dafc5bb2d0667))))))
(br 96
(k 0 0 0x0)
(br 67
(br 72 (br 98 (k 5 9 0x8b9dea7284bd12a779168bba414e4bc5da67799e63aa4ed) (br 118 (k 5 11 0x55a36cb34dee8f98ef95a413a49bdc975d98e6918e519a699) (br 58 (k 5 13 0x2aca31565a946345262e8b531ca340a8e6dbe5690a4399e6284a7499a45a92ae9) (k 8 22 0x1a7170f35567ea2c7c5e8a55f8f92a55b1b2b32d0a79aa9a2b46399e690c733cd3a115a51265520a329eeabfa5f1f25aa2cad217c8b532dd24d51b0d28dcec5ad5553d5d46cd3815ccb5afbb96b4e926453e3765b490f47cb5ac32daccf42ee2e8f865d76365fc7728d599682e8aaa6a044be3e45a42f95a4514f34be3e8da65599ede45150fb28a99e6a1b5b5d625755b52d4d5450a524c5edf4dbae917a2a9b792f3c9236a2a5a31e2f651573d7c8bd2c838ad4bd28ca74c877ad5d26119e4797a12d24d5251bdccf25c96a5e87a9d76558a12b48f6384cb1ca733d96524e917a4795a7994e995fc5423ca783623afd762ec8f6992d1a51f539462fd5629cf72fcd15684a8f634aeca728d9e50861204511a4e92656a1024a91b593ec693a49936d969d)))) (k 8 18 0x3ed293a4992a4408923e449308e22cd32544d12649d2545d54cb4409d216d4f54d2428db6679e636cc72ecad3cc9a152b33cc2a1fcb528cbb0732d6eac711c7c27426be502948a2748a32753231cb53884d13b9d5489d2d4a9144991c7022a454aec8b31cf7b98bb28cc722c468e2748f6a9276ca1c4992a65a20479aa692772562cc8b28d4d87867a2e5397eb32acd379a142d4339e6612147d4c9d2208993a4853887154a4c798d331cad3cdf24acd12b49229cf32b532a1))
(br 62
(k 8 21 0x274e93449909306b409324ad0f4999ea35f8bf45ccf6995621e459a635a747328d665758e274ed26b194a45fba5763a4715acec4eda27ca14545214e96ac085aaa2e9264d8b72a88f346ce9d4b4ad0b03295e4315e6f9ae8545d2acaf35dbe81a53b59544d11355f98e9913f4eb43195e6ea0ee79a565fd76da3e468ca42157e63a66aa2652f3a529a29db1f0c5135793b43d1f29d2d5023cda34901e8c32b43d8e31ccf5a9e6a10a18a8ea0ee2d90a65a9c51aed8a0bb4092655a75150539768117e5a8fe77a4cab4e89d2162a76d64b25155d1565aadaa6de5b50a72aca33cebaaa9d40ea799569347d7e9d3b5f233cdb1b6cb2544e94ebb2ac4e8eab57480567c9dea34e8a38a8eabf0ef5f98eab2f53291)
(br 57
(k 8 17 0x6d9ee7694e346aab71a6c52cc5992e5391f5b942639f67b91f6d88cb1d270f13f3bca33ecf743d8e5a9b659cac8b98e1dcfb7b96e53926bb3cc14e81184d12849231d3274ab41771b4fd967da962eda625c25cba35ad451916c511651af46297a3bdfcf32ed9e056c6d967d9e621a5c8f0b52b5967d9e645a9c13acb22d4ebb0cb10d2e5db6e1e0fb678fb53aec679d2b536e2e14e9320ca325c1d596118b69694a14e813b91ebb04aa9c7f2a596ab07db2d76cf0a94cced659a667b15ee16a5eb3dde2647bace97a7e969211f6a35ad2f8fa2f6327e7b916bb12d34d3f4ee3e8bd543bd1f348a736c712b53223e9fcf4c5548c5a4cac265463d9b64991e1967d942a72ec937b8f79f88645c3d8e91)
(br 52
(br 72 (br 157 (k 6 12 0x2ac975d98a5abdd1f08f5d92f0f16a345565298acf0c632d26999a6c718eef1174e9a24c97a4b83aa5c9d5a8688e49d132615298abf) (br 167 (k 6 12 0x2a4d155b2cf33bc53b6cd30955393a15679a9d1733c978f89d1d474a4315a4aec2ee1e698956795677af4539de29c7b20cbd659173dd76c50ab6598a3ccd38f83926a9d1d422d4e529dec5a497abf) (br 177 (k 8 14 0x1a65d8cb5fa9c5d97e699dc5a9766297ef715d3ed339e93d1c89930969628b576b1c33d3f43d4765887b2d263cd178f92b2fcd1a48c5174bf96862aa499254ab5e8dc3149da49268fa5a264f333cab658995e849bdc699dc6991687a9c670cf9e872264c2629dac71183c4a8935494252853b2c831ec8b24d6a24ccb6291722f1f5d88b264bb2d4ef5e8a7126b53dc5d5f92c11635a9cab638f7156c733d7647cef32d8a25cbb2ac995e8cb176f71757e5f) (br 187 (k 8 15 0x196f719e6298e5ea545a9965eb6c65ba45594a5a9748b92d524bd95a3e87afc699262549325c9d2957624c833bccf5a85da54f73a58a2557a34d433cc8324c972646990649a94bd2d57e4b06324d8e679a64ad1f43d7e51d0f19eb51d2c514e47aec4aaf432d4e4b93224d4a5e96abf2583c6589d295762eccb4ad6a5e8a72649d2d57e19e63cf477194879e6d11df2b2568ba3e87afc6e23047bdd0f33d76778ab18cd3638953a58a25cbb2ac995e8f34aca497b2143d7e5f) (k 8 16 0x19ebb0c669b1cbd3145652b2665aa493a5d956238ba275965eafc43ccf5d9de19cd363849a9cb293aa52ad7e45ced628a92657a14e479a2bb14227576cb1965d926b517649b14639a65daf4678ea1bcd11854a498a54f4754b9324e8935a97abf258bb126c514e4b9324eafcbd18e69aac878935a8936286124db5314a7274b55f8bf5e87f25c8f24d764b078d32ecb524c2d4ee33e7a2ecc768a9c3a9260e533344613154a4c93a5e96abf2ac46196bf31c53aeca9126ab132bd1965d8bb1bcd114b175f92324d6a5e92c6f8b))))) (k 8 15 0x2667ba5a9fd95b5166ed2747bb145153f9488522cb52cdda4e8a92758a2148b34c7b2b19e498cf2aad4aff2951d6e5592b598852d57e2d48522cd111628adcb37698a8319e5f87dbb4c540952254613149d8f87ba2e67a04a9968bf22cb7106cf31cf79d8c749aec1fc851269722cbb2a442952aa8445d9666d9d24d0d131a9a8b8e6ca2fc67c6ce94bd4d948bb36c59a471f24d3a22ca924c832ed8b0f06293a41a04772557e5499e6888122ce92a576484bb2a566f3))
(br 47
(k 8 17 0xbf3ec40881308e231d3213552265592a4632d10254a5b4913a548c2389a24c8a3638d12647118c7c4b98e3bcab2dc8b3dc972eca331e7612a811447118e992a65a2a692770a35f99e699526396e850e254842afd32930c74590a4b8c74ca84156ad294a11c8a18a846a9cbb284a5628ad2549d12a8114e67956778931ecab5f8594739d254ed2ac7f63d6425503692f4b262559176678772858e5e8e42f4721119622d7a28cab63c545da767799e5588163840bec8b5ecf433cde19e35a0493539168bb155214e156a725e3e67aec659566da2ead3bc2ae2e4594ea48a734ca33b88b2ad2665afc32e422ae468fa2ec715a3fa9e22f3abd7c84983922cef518932154a55afca91175f95668ab428d968f90ac70c756af53245cfb4ec5f98a930799f6a733d771f21431499549b655b2dd291)
(br 42
(k 8 21 0x1025b2ba54a528c852205d2775248524ced5147c89254cb420c852755217ef92a4e9408ba47d2924cc23d0c7315f24a4921ca8423c6122c93214d17c842a047224942a484e89a81145d2210c2689d2ad22a3a98a11565a7649a5aad12646a74a10de47ddabca7a50ad42b4bd1c88d4ed245d9495397a812c8a528431cef33cbf2766b36ebaac896986da284aba68a12ae8b796d42fd5a2ad433d0ab11ea15a9d42adee69a3e63bb4204a524d7e559a6679429d7c8ad1dd4f344538721dca710465535024b4bb2d6b2176fb22df33d0a75d95a5e98f1526617641a049353a2e45b15523129ac7c5b1573b17662a769321414ec55496a6db2dd291)
(br 37
(br 72 (k 8 18 0x479de5fa873b2765fa5b4d16a5d8f6cf0955fbcc24d4e067519b669a9d8e24c85528db45cd117ec75685f95a933eccf214db32d6a21422c935f9b6ad28d7a9911aac80d502ad294a1214728a8d1254a33a846a9c53aeca52858a1174ed5a508e45697a50c544991a9d2cd246597a5171236d32ac86895a95b1ccf14e47aec90af4722f49d99e5ea9acca045e8e4638db5a97a4bd4dcca64beda496a9b599e8a745c5d8cacf36cef26649a76c78a83be9e6f126a745c8b62aa45d94e1eebf519f6779b66985fa8ca76790a17ea7265965095229d172fc4ad965db3cfb3bc50b6d6a176f728c9723cdb2d4265e6659b6bf45d5a45cbb3ecd30c3a5d174ded6cf3bd7a3dd3f34c51ae6499a691a2f750ad518d65fdad4d63be42957e5696a9d8bf2ee3e267214acb536cbf658ef4990ae9) (k 7 15 0x23c67a0cfb102248c2388308e2bf2b4b34c87116c5d5482ebe559124a918cb496d24338fe3084a1e87f4e838afc8f16e7da0ca72d88f29c47934631f10636cb34e9a2458a22d4b34c92a2a51a2a4ba1fcc72a4b5389dc519a67790f638c75a841aa4611c56e851a61953211642a64c22fcbb3b4fb38a4c34cf37c8971c9493cc63cacd12b49225532a1))
(br 157
(br 32 (k 6 15 0xf90e4429254916ae94a4511f65aaa45496a2a53ad11f294984a11a22ad6a7d9da14255946750e4fb1853d3b5f2c4915276921f6689f33d454c5549d291) (k 8 16 0xbf18f4717e7798f2b1666797f0f17e679a6bb17e6995259976f32b468942468c20c25d9521e96a4e96c7c9532d285020f37ca0549145290baa909d5f98e59a64a10a2468bb813b8aac3cf3428142748d20d522d53215a99234c22a454a752d388b5508b411ebb28cab34dee8f846d2e3391ecb8787b19cab286998e214d331c4ab49852b453345cab1c98af717a52926d304ea8ca568bcd7e126bf23c688c2768772b48f4ca66cb22ed323efb6385198e6297a5496a812b25d22e7d932558835acd43b90a50a959e097ad4a549afcab33dde9119e176811c47d9e6831ecb623c7b20e3e2fcab2ccc73ecef1e6cf3b8f3428d33ed2608f65976f747c24d4345c834cd764bc3c1a25aa66f7498d14cd963453379956bf0ae5582cb2c368aebf3147149b1c2fcb5314fb2d90a5e867658eecf3bd2237))
(br 167 (k 8 18 0x79aa45f99e2eca9134a733de6485a71f1a676867aa4813e6caa4a144292e5aa8414a395f99e5a93a3a88b6291b8a8a72acc533cfb0465faced31765fb6e3e14669956bf2d50a1ee13a3d1f0957bafc7b84ecf17e47d1d370f707c2b4fcd32ecde338bf2ecab3f91ea7176978fe419465f91e679dc2ea5d960a75592e56b2cc55084baa4b2a7aa3a46f92657a33cb51d49aa74c5454538d328c5736d7e4b99f1f0a32ac7f7b90f5392e8f97e28c9729d9ecb1567798a2ad7e850ef549f24caf46e91) (br 27 (br 197 (k 7 15 0xf32a6698ad189e63b49a42c7c63a4c3ccab7c89268ab23cd5231d332d0492150254d242ed3f1fd3a3391733da62149332dee3ce368782dc7d2d21e5f99ecb2f4b38ea9311f2f5f2274ed2648f9271225a9946ef2b48a6cf565454c5549d2257931d5673e6920f292b2a3e96d641de3e9690a49a96c691) (br 207 (k 7 10 0x33cf346c9a95aa2934568c430a4ca6a1495a8e315e624d5b2d10254d24628bb46e3e3dcfb29cc7498bf31487b1d1b428bf33d1f48d0f46d96116a93e49946d7a2f48524d2d0ceb4a36cb22ea3975230ace756546d96a494949bdec691) (br 72 (br 217 (k 6 11 0x48c8524c31d5a5497662cb48b99f1f29a3a9e667956cb1f233ca34caf45e90a47d4319e559b6efb28cf5a91f43e461da9745d472e9ee23c4e95253c3ccf145ceacb2f47c8fd1d9763) (br 227 (k 7 19 0x7be242fccf658bf8f9264297af91da9e8351463d1453247c77214cb791565e8a45e87be75357c8e4265968f90a492ca32cbd7cb32592ca1967a4b62a62aa449996e90f75373a314ca9ad248fa5a32cb2b1cf7ce9499a88532d644990aa50679e655d64b28d8616d4969d49d3b56547c8f9fc978ffb723e429953515b1b7c8390cb3d1ee65c54c55486596abf28c65bdd3252449c7c8532dd377) (k 8 19 0x67b2c774b4bd24c290bd7c8e4658ee969247c8bd24cedbc9644998aa95a4c4875275f349126e91965e91f24ccb214bd7c8a3ad66d9da99196f24b4bd148bd26af91c8cb214921565ebe5992cad225b3d1df6525b153155210a65924b2a9a5915548eca3a93a95be69232dd20f12e63b6eb3a8e48cefb2935a493f52e3e59cef51e5b590c734e3e4990aa50bf2958a204250e42d59e79957592c8616d4969d49d3b56547c569fc8fa1e3fedc8f90a654d456c6df215a394ac3f8cab4cf45e99715315521ee919a68db2c851565699e33d972d17e51c7c5199ebd4c8fb16b1f24c8532dd377))) (k 6 11 0xf319e7992b2b4d1268ad188cf3bcdb31cee3cd0b1f0e2688714c856a64d130a4c4092a3ccab7c892275a2ac8bb3cd522c6bf2b4c74ccb4408923455349)))) (k 8 17 0xf317669a2e63c7c548e29310a24862918ba308e2549332d092749534916aa11de5697e49869c7cef17f0f538bf3be8e16abf59d473b8d32ee2e0d12b54e5f91ecb5cd492927d9dc34d7e5da4ca17b8309da9ea6a32be5690659e98aa9326b39169918b4963a441352d21502498e2308c554942275153b4b28c21dd353dc659e9daf90639f6d15ad33574edac8e4291f249624508928a8ea4ed243e67a8a98aa91de678ee8bba52241)))))))))))))
(br 82
(br 167
(k 8 17 0x48d1f1de3ecefa482966928da66dd5ce922e6dcbd438f859cad5543cad508b72fd0a4ac953e4ab8f3c4a368f9435d2aea1cd677290b37792b679a640cc5122655b94ed35794a5d28f9da9a843cadaba06ef20642942b0cac95d242dc31285a6819296253567c7e8b2112e5b97e818cf45e5677a8e879e66895a19e77a5679d245fa2e77891cad9f030f3a4a431f1e65391285242ada29451de28a99cacf367c0c798423091a9d9a414745799b6779de6a23ed343ddb191665559e7d9db11)
(br 172
(k 8 13 0x11f4cc2572fae8aecaeaea1aab29534958ad68a92345339a8c88e6d343ddb1917e2fccf959deaa92b9b9f655e532d0645339f9f34950d51aeaaa96c44a48ef344ed31632526ba4666a4665b2123e76877cac4ca571f5487b9df7333b1f23e77d24c28efa48f38fd745259195aa6522672b47cb19e687ca66a43df2574b52b50f51c5254e4a56a585497690355d49aecac5edda52529538ba4a56b1f9088f94ebb29aabd1c3bed699cac2c5654a56a99ad70f0b387a3ef328e798cf3cca925521588a9526ca94f144a4c5c39473cef24ded65ae67a92b63345)
(br 177
(k 8 14 0x459f6999da9ac44749f6a1a923dd1f4feda50eca555695b5815266b2953415b4d7783a6baefa18d18f894a935d61cd1959da9ac847da5694cb463956518ab5b976769a679c649184d6ae9da932b276a4bec254a997b1274a86799f71f948fb2fd4326a7d917624fb3b692a8c7ca4aa27ccae5a19ee913b949d32b1de8bd2453a2e768622e8e95ac7d35908afa8e87b6c28d0f5b95640ca32257e6395aef0a9b2b1728e3ed317e87bce3345)
(br 182 (k 8 19 0x292959f688a3f355453345c4dece1a29fa1f2b2fcef46d433edee5472274aca3135d4cc46ebba99aca4445179b9f695cb54d26668810c5c79ccc94b466a52535a694d3cddb191f2c4ac262692257a97042cf574ee568fd7450ee68fe1477a7f491f6a1be6523432b0c52c6924ca8e7ccb44aeae749e687ca4219a8c4ea4588b5ca4b1d4cd42c5652266a811295475385129d4be45d75279d24597526a5f26a693c50ee49879a494940ab63345) (br 187 (k 8 16 0x959f676a969ba3ea8a664ce6b1126ea8ad2a1a929595d25622b292b2ed339aca54d25233cf39ba8677a572d094d752d3b656bc95d3b6922f35d5263f2106999ef32b69a3bccf4acf3968ef34d2b9ac64b08b154589312eda48a4a9ab4cac54966f313b95a3f0f25e879ee8b9df5508a24d2aa4ab65225677ca5617c856a8e87bbcaa8ed2c6c2c8b432b22e524a97696b1f9091f4dc5a65296cac7ca4274ad2912430f51e6a0c54a4ef1ecac8b9b677a8e831d2abad68ba670f14e8b9565f91769bcc95a9290ab63345) (br 192 (k 7 16 0x90a530f1f6832452d6343dd7e6999e59bccad1618b91f79a9b471d27d8f3a4a6e51cf32b6325f0afa8e56cdd358c9472b65a466423cd8d2b48f9f70f94a1c8f890c651f3ee1ec68d3799cc9b8a733cf779b1a56a6d55292a6a66a28f35fd0f594a4cd6528b8949a2b0a228bcdcfb96887bbca4a2e569a276a6b1f908d30d1679df0f19e69aec5aa6668bccad1e72d3b6333b) (br 197 (k 8 17 0x48c47ea20ef8ba4695e558931335a4949b0cb47d93f3de564b454c7c935d8a92cde64ad5b47e1e2555d5255b2915a87a8e4a54995895abb492bb798f8a72d5d32121e638894acef51c34d7e47966f343e2e21e67bcd433a66624c44af3751f2a4d4487a8f3f5ac641d2bca92e2949d694947f2a7cd74ed25674d3535908c4aca9aad4679a6b29df1728b3334445e5622ebcb3cd35d95a79d344fd1f69bb63227efb4cc8db44a49a3650f7798ef56d33aba375d2bab493343cefaacd6524a479c65433bc77a2f2b3ee5a1deb534caecd52d3eced4ce233b) (br 202 (k 8 15 0x2b5796354923eaa8abae75d9591fc293f3ce92549cc24d2a54a9319232f923e8c9e69592b3cd47cfcb43bcf3958b0a932bcf8959ce3e5e4c58cc848f94955ce92ce978ee42aaea4cad1f949655253f27f291e72d47e322932b3a51f46642872563bca4cae5227f2b3be422072b2b4f38ca6c45d33a29a23469a2e79d56d4917997b12bf9d28daaf5514947e5ec4aaf451de9fa927c9a2526bb6594879c64fb4ae5a2c2c8a922c56a689db2b3bd2d29a96c64aec7e4218e6992b45d75793ed331f6ed5d499cb6233b) (br 207 (k 8 16 0x8595aae8fa93290f95365656a8f2d19e2e96a7bc848fa0642c645e4f95265a17f2b2ecf343e524ae4231cbb43d473cca4ab6325f08faed0f3ccad948a49f32b3cd47968ef5855b5252b9085d225232d433de779207338c88c22e99c0d1f526322cf1f55d499491f526422a6a6cac59bcd47968dc3e5499692b948ef5251f909471748948e3223e42ca503256a3cb477a928fc848190b194392c948f73bcdb2c4b522e6dace564851947d038787dc7c935d8bb799cc29329485191df2d20d032b65624d76146bf2acb333de69b236574ef0e9526bb2b31268c7cf923eed2d23ca925252b74d3535909795f43be9a7cacb17345330cf43cef40e2e68a673529a79bb6324cc79aaf5d1e76529255ebab4cd652465473cc48519c49f32b96851d175d5e4fb4cced1da99cb6233b) (br 157 (k 8 20 0x11f4cc5cd7b2ab89aea9257533a88a4aaac1ae75dd28aed5549bcb2228695d56d22f3375cd675252b5a455d43c7973d9d571a1d27bbccadc3c7cace4ce9355b2895cbc7bbcd4355e8a344fb4ccaad74b39eec8da66b29534316ba43dde152628923c8b574a935d958b5193aed25173463e7c95d5a65247dda0d9e4657691e5492923bccf95ba69a9ac840bf7cc6c5dca5619b9f6243893e6572d21e95868c3cad4adde23f470b35f96ebb22f2b699174cc4de2e68a670f22f2b6785a9da68a66bf266cf79c6467b0e9490331cd32528da2eba2568fd766a4d5f6146bca527cbed199691f40cfb76a6711) (k 8 14 0x8faaaa19696465650ca1c7f0a2b52b3ce924ad5329256f925679a1f351dea1ac23a55a3bcf395c845ad174ce1e959e719097cad4b50ca8d246259145e56a1d5d6526a9faa31f9492b47c56ca65a2531f585554ac76a53492a4f925262ba64214ebb28e830efb5a2f2b19ef31655aad68bc3c40ed65ae2e4a6f3a922e4c94ead8ca1c9799e33c423bc51b3c7a1dcfb3dc9340d7633c49a06bb419292ec834871a568a9946bf2ac9090acf2cde629296ca4ed6257d486aa9b)))))))))))
(k 8 21 0x28d3312f3f187958bb2b6329fb1c61d8eaba373718e9badc9b8b331c2ce6e97a7ed114ca18a639a7e8b0fa74ccca1c5d762863e9d2bb3a8bb4f5064a511aaac64dd3f14c8b264aba7f4f45e56cf1334b52f46d2253ced2d48f11cc55d95aaa9431dca31f29ea532f4fcab25ec716753546b98c5418ed566862eed5adf431ed268bafc20da24c916ca9294869e8bb3e5616e5d95a95c845e92b29748bf0919aab2a350e6ef7095afe428b92b969564851145d1963c0c8ba569f88bac4ab31ca96796620cad5bbec5b89d2a4b5aa95620ca967894906b73398e22249afc90b1d22598459a25aadc4a5213aa32c75687daa649b1d1733e56ef25646d299ba9e9f92b4d54f27e7da572f237376787321c8f58d331294556a4dd2958afc15d7753e5674a6ea30ed9ea6ebb1a22c53299b3deef3)))
private theorem closedC4 : ClosedState 0 238 (0x2001004400000000000000000000000000, 0x219c4219002000000000000000000000000) :=
  (br 142 closedC4_1 (br 147 closedC4_2 closedC4_3))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,false),(124,true),(134,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,false),(121,false),(133,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,false),(112,false),(97,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,false),(112,false),(97,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3.result

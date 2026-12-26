import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H3.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3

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
private theorem closedC1 : ClosedState 0 238 (0x8001004480000000000000000000000000, 0x3bc4009000000000000000000000000000) :=
(br 147
(k 8 15 0x16ca196e0daa68b4ec7b17e6b9661ec6b17e8b17e6bdae8616743554458f622c9f59cdc4bb5e76c30a71ec872d4af35842a766718c6b1ed7e3e5176b888e553349457c5d662bcbd16a4fafc444f6a1acd172b24a4766650d3b08535a228c9db2b1119594c1daa1134af444bd95a9c536564ae76a99119a8a129e42d761a8c4d662166af9e93b6b8d761c8c2533d9189cc451d4a4b59a261cec3467a98c8e42163b5aa33728f254f430cb33466e8fcec92a3f331a24a67b239a96b57d2545499a2292cd44cd259ab854d0c3b5b2a68cee56cb26a928b32f4d13e6861a261966a724a8ca868b1165b1666bb383154258a2cbd14b50aae5e87d30e76b39b87b28c27b3b5a9a22da4ab31ac35dae3e18657cd457a3a6893759d2961c8596f3)
(br 97
(br 149 (br 140 (k 5 12 0x4ed594bc564a5a6ca5174448bcd52525e92a23831615665e9485ee8d6b9ac5488ccc9da22ed) (br 112 (k 6 11 0x25e20eae3ecbf9b90e53a7d1705aa8c58d46a12ec9d6b90e8ba2ca89574eccb2bcfb9aa420bfb5d346f4d65299be422aaf28c4714c5f4ed424c94ec7) (k 8 21 0xb1c44ed4bd170d77ca4a8a83cd653d94828c21a676b4bd43731aecb272bd14b4bd3db1adb113184ebe53928a894a4990e9111114ed424a5115a97a52954564f4bf4bc5199625c915797a8898c72262cb262bd17f3b4448f350c2d155d554438d65fcd53b0f297e5c9dacf895ed6d94a7a10e5fca5834bc9d4f432eba4097a249f3519882db5d4f6b2b49127cd46225164a06baca97294bd3d10e9e8d297cc525afa420f99eaa28ba67312b29ec4521496867126226b592b299cc4b2c48658d73545d234c8f29c91228d3d1972f25e4594b7b10e97a7baf13db6e56525164a4a6428d131164699c8f22749eabc3ca8df22bc8b116791429728e5213e45a8ca129512c5))) (br 140 (k 7 15 0x99274a522e55d17a18996393ab31434cd676713b46d5e294f3458a56393b37166484c52748b294b327d26132b53149d294d23e6220d2991d47d27ca325d7abf09da58b635a36a70991a4a77c849a75668ba22d70d6628a35e9662bca32349d688af2d5f229a9ea74bd2d642cb) (br 125 (k 6 11 0x13d94a6231c678ea4a8da1ca50c727d6a9e94e5d9ac3454259976529e4889969da2e29c655e9a32f) (br 146 (k 5 13 0x358f645a6e8d9666ba8470a6234d955713d4851b59abc5397e1fc8d6896690b2c32cd7bba3b11) (k 8 17 0x359661795f23afe2b84be768db152ecb13531596a71662d596bf1f2d7097ca511456a23456b1126897e1dab335e7b3b29b532425ea3a97bcd1b9a8712cc244e2bf1047c9948ba258a13b9aa2ea9a669f3e52131dc33711d4bd96999234cc91a5e475e699b2e7a5dd9c26b213e596539353157e6b88eaa33b54d333ce6f6111b4ecaca3b3d9a935b69595156d3fabe27a8bca5114858a4ccc770d54265395663a7c89ca8e76afcd1909114d551165691a62a276508a75e96663a6b1d18e9ac448ead21431d9cc84a2be67b431462cc5ed575997767067aba8e4bb2c65a4699a968da9cd79e8b332859a2e99242f9b08bd3e44597a5988f431967c8cb2f4a594cd44297a51922c50a76598c5a90a62b857e2727cd0c1ad969b97e599fca18a72749765a6e59a35a331)))))
(br 112
(k 8 16 0x53a2d5e62952588a95a911caa4b2b07c93ebf35c7d26e959dd6a22257cad1620c631cc9d95f438b911928af1dcd747e4647c8bafe66bb0d74dcee8f8fa24ca55f88892b2b2a5213e47cafd471b2ba998979472550d3147d5212d9f5dc3717caf56caeced3e0bb6ba2c98a3299095579625fa9c5fc946ba6e88cce562647d0af2fe56a717733575f22323ba5691a9d5d49642cb16e5296248897ad4cb196b12ed3e1ee58cd45891b9a87324f2f291552851fa8ad31d176aecc55250c832d4b1314bb8b92f4a5615145b976b0ce465977317c8872aef74bc49a228faecc52c656fb)
(br 107
(br 125 (k 6 16 0x9127531093948329551ae7a47491448a6cb55c52d7349ac677126a19aa76496a6a91114ed1624d115d8a91aca7629632b1525b8a9275115dbe44597717) (br 101 (k 8 18 0x225392642d4999f899a37354ec8ca4a9eca516494ee125a5cd51b29651ca49fc8d3bc785acfc7722c215559fccf0a4d45326a634bd3bbd8a1a36a5c754d4ed2f2d69991d92cd6e24a52326735b384f5619acc52518a9aca6baa92669492591a768896a4cc98c966a4d4411dece4449ecd6bab31354e52f246625239aca45b66a2ac46ba2a42d6228bb588b2cd45928b5aab35534459672999cac2529acf453247614ad195385b90258aa4694e5294656a4453192c848c837aa4b32de662528b1beba3e845a66a925d2b2bc9153932f9) (br 93 (k 7 19 0x9529577515da45a4a932bd174451f2a6598a92cca310246aca54a731956d5512b3d4ddda22cfa484a92cca35a8b38bcec10e4192e699d87b25d2b578ed5ac7d1114ed4576cad264ed1d3e63e92d0c54895a32af4ed1fa991fa185490e46cec9511a4aabc4ac7d11599471b0ee3b4b559a424aa2f231667ca563e7023e63e2cd2b45cf9888f945e7733) (k 8 18 0x284934451f12650a3f4b1164196a4653151cec27223ca6ba57519889f2274854e4b513aa322d117691f44553999294d511929a7445438bcac215529085b23e929acd38a651a872b4ed660af358b6b35ace627a328eeb34188125669c3b2d95e3facd27231214a91f284854ad521429da1ca716c2d8fa4d4ed45c673d94e9d1e44ea3e731427f4448ea228513d4ad2a4a53b47511749351ed1990abc4767a8fa4a8c9339aaba3b4bf464612955d4c52590a56a31191dd0e4293a28ca94cad5662a488caca991d45d35578a1c0953b290a4f55550d37464e99da22b325d171b))))
(br 142
(br 67 (k 7 11 0x2ccbf1f48b3b455e962c51624d760f65dacc3da9d5e54c92aee3e26b192a676f326a74a624d53f9b8b9acc89a197f1b14746d525d82c512112b550aa49513b47c5aa85525dace6a46d471bc54cd454e15675e8a52a445906b7152b32eda218c5094ab7166a19765eaa58efb) (k 8 18 0xfb3cd1b32c224991c66a3ecfe1c4b345e863ce3223eb33cc47cf79a98e68a86fb46d235292c499e6518713ed8ca1a6e3463e7d85193579c64fb3b1764a97a6898e8b83a5664faa4b128cbf31c9a98e90aed4a5f23247cb71c47f4642c5668f9a2a9529a42266a4c8fb2ccfe388f38c8b322c931668faed1b28653bcc9a9a2fb529cc63a2e2c4b4b32892b2794e4999a8a5284a1af452afce250d3b14f3348d1b23ef3196a19f68faec2c335485969da3eb131cbd5484f8becb20cbf3ec45e367b9cc34535659065fddcfe912aea1a4a4dc68c7d762dd3b518a3a2ea18a94d66eb312a74946a78d85dc7d212cca779891a9d252d44887320d234a8b71bcd651b449facca184dd2a978ba51d0d4b68d9c4f5156896a92cd4a1a6a27a4aaa5394a5a25ac8596af))
(br 87 (br 162 (k 7 13 0x1254d4f92ae4aa871708ca0c932ce569b92ba1a3ebb092d5d4314f7f59c8c929434951f4ae46a3252979199a91f9d93bad93718a8ca8c832cd259588ccd6860ee9fd5da727e98a43472de46cb09d9771fb9a4aa1853a8620cc525b08f94867a3e5214d4b51976b49632f3) (br 172 (k 7 14 0x27690d75111211224ca8e632325651966c192191854cbe8627b5d152a1a32348ea5bb44ae9a27d13161d154666a97a7e91a645bad676cb12b4dc1232b1de627dae93b2772b298de4ecb350c90c8da22cddabb28651e3e26aa72649ed7662f3) (br 177 (k 6 11 0x95a2ea1a8e5ccd122f2b9dacc9daae4c4b751a37231f250d2b459a24d5234c96a14c8da46771232debabc96b3d0c6a18955bb44b5cae62cb23ea189a9f29fdccada864955559d844ccf662f3) (br 182 (k 6 10 0x65cf4e92475b55474a7b1f1664994626a88acd973750c2d67a24d237ba2f2b16b9aa364d6565a686575359193b3a5875ad2394894a475d5aca779a2f31) (br 187 (k 6 10 0x4c5672b28c5cd174c566ada562cc59ced8354cef1b097dce9695868a0d2b2cca39db2c4966217596f3) (k 8 16 0x2ed2346c91b2cf3256bcac2adaaa74871234c59ba864d54d8c9f432c33a1a468d926519e6911173b51f5d9468da4679a948b92b4dcb350d7647c4aa42b39189ba2eb38d859c6c4893323519734ed1b4ac4d6969da56a323695acc9fa564666b4324295c8d9626aa70f71dee632ac29ed7465dacb9ac297a6a90c95e73112b949293e5519ea9a5cd1f4f62a2de224553d8c91b28c4194659b2c5753d4955228d332327e90bce639526e8f9967991b47d4348c909f29fb2cf334929464ed23294c548cac395554fa50d2b48d1b28cf34892328cf352851c8c45d2359c6c4eee6d1ad6ada36a194748646cb1065993545e86bb07bd756b9a93d4664292bce638b26a1dc415853d465e64d6868b8a9625794a64645d5b554e94648d946919e7431e65dc7c5d9473707dae9234c96a4d4f968b2e7781)))))) (br 157 (k 7 17 0x28d352a49aad461c992566a51afcc511f111ae9a221d574ddda8bcac8fccd662ae7491f33ace362ae51a36b311944656ad9f5551668bcc4e911b599473709541a6e49967432324662e12b1976afd330b72a56a99c7d765b468cdce9132999a331263210b568a4319798b731cb69d329445f6a5) (k 8 18 0x1772b0b331d268f943254e5351e650a4721127192667985fbcd221523fa866396e8524ca113d455523f8bba18f362a44a198a2dd1950cc5529a4961467daa442a3e49ba425552991467d90611565aa56a6393528d7e19651aa58a91246799f6252b345d2f3cd4a69b19232ca85242931d290c7ca1146142328ee41a4c9f29d6a1fd435d98e4d47f5f98a912f8a1a368f8f77dcd48d9f72f48d171f64850a498fb3cd3348e3ea53983fd0c8d0b54e9327c8c33531448c4c9f7358f8711852642942a53ecc48ca6a7992b50d6524b1f5d9294d5f62ccbb0d194bed4351d2f0bf484d18f92642942f312f7da365185194b3550ca9214a129cc579a466287))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x8001004402000000000000000000000000, 0x93bc4009080000000000000000000000000) :=
(br 121
(k 8 15 0x79c2ae2b32048b13d14b458ca62d10b32953a6291b53be5210bb9ba4e4b90e15c429ac68947474cd7e4fd214785196abf23c9b3b1f29f9a2908b31669721c76a6662afe766909d315f2275a21f6ed4cd153153e598b34b83990a4bc8475966871f2a353a842ccad2fc56a7d334e89f2ce2a1a32f2fca3a528ac840a6d127a5c4e89e4caccf95398acb11e419961132fe8e49cfe9d3b443b14a7599132cc6316631916c5196a72edf22cc834fabc1fc37a392e27b214d64e233214fd352b8c23eca58f6759f6a31468a95f2111b57afd4e28cb527caf25c51a42a75d8f91665393e40c658abd)
(br 119
(br 138 (k 7 13 0xbd2bca115a509e599625692669fa6e9ea6450a244e98a29cc74c8eb26262cac6396e9bd0d5e12699386ae18e931845197ea73157a1468926479256a7d652150cd44f532448e117a50a6479225894666b470a14c912264e115a95a86b2b297b230a329ca11a485b994f44d374ad315794b5651336d7a53d37b28a3a62bda96a7c4c52d3a90a6f2b2b26da96ebab8709824cabc579a451e26a5a864b29) (br 98 (k 7 13 0x2733526ab4c8531093594890bfc1aae95a7b3b2853a17a790e4490e25109d3c9645f90e5e8bd3c9a45fb84a15788d2745ba14a508522e56a114242a25472914a1e57a508932844f91e439af3b4e8a14ed164ac8b0f2bd29421656e12855ef9) (br 83 (k 7 14 0xaf2f4959f6f92427ca33471252253d759f71d2964867a35c8c709f28cd94449f291ab2a5a3248c6b9e97f5114b4ad6bab8a3a4e91a7aeb16f4b142fb0df2b519273ed2b4393d9097f290852fca1d2d46252a3958a14acd733) (k 8 16 0x1133d872958609167bc0a85574ec569234d6ca2265fdaee65e8239af1d3e5b631e76958284a53c8bd2b4a1a884396f7359516a310a2b8ce7083e95d372568719d32468674dc57528599c49956abc2bdab95a76c794a4c9aaa6a695954d5f4d6ae4c50a4c52748423cd79ac66761ae60cee4614292e0c9ea147f2569ba7e930db1ae961ac937597b2beb5e5c2b35f33eae57572d2aaada55eba9ea733b948a6a4a214c1abca4ae9214a67b3bb79234ed35465251425797e26e7b6656d276a9d5cd615aa12bc85c189aa62a155d3bb79573f89e9c4bf2b519384a149ca6ca48d35246958acdcd424ad5e4286dab32bab8b5a73355b55d9dca6a215f314ed3748519494579269dc8c8ccd45b69a9ca4a233133aeae66d194e67729a38b58f66da569312b94a4a98a844591eaf9195ba8e93cee669d))))
(br 117
(k 8 17 0x6b24c53d435999747038a8e931263591c8b599965dcdc5717a17a9315e5618abd345962f5f62323891a933b49485ec559a5c339960ceb39b8ae4b9f67f05ea0d5e9b894a4c4bbb4c5598b3275f687048652cb25242cacfb4e8b33ec94d1d67498359432b0a165d3ca39263facc9aa52fb8a8fb4adda5da7c4553e2521fc8124e6a76a744ea2c7693ac1598aeacdf6b7050bb52917b31c54bb68894c856757468cd53f458fb1acbb24c4e93250b2d3e1263fa3a7918a5d21d661fcbb26357057e5c852b8ed454d623526122af24d773759c498feb36da3c48d354a5a2958995983fabc85252bd26a4ca52b327d0e1c2919a49a9db392572946642142d11324ac4f94af546a7)
(br 125 (br 94 (k 5 9 0x4bb848d1c6529307d4f88f5195abb1329495a4a4993e54643a9c0a12ccf29794a2ac5) (k 8 26 0x4e94f293154746d2f3b468cc515089a7a92dcf063da562dc93a4adb23692d4d2f4fcc18d7355446dd1d2b204d12cd3a3e51d13e59ca54e0db5ba4e469a259ca459c74f9595da4a51d8a8a329c9727c816288ea4aed0d12ce5292a74a7454c5ce8f94748e91aed23b151f28ab171e46c7b0a7a7b29495b69f902599a27cbb51529cc5c0a841daa1455b65989ea8f3544d1b4c5f3570e19a8a9a7ece931c0ca453c6df24c53d4a4a727e561748744d661c5150a69eaae329fc8d6da4c555374ad130b749db65ae9689a745b9d46d9665ba4d3d4be528e8aaa6e95a269ea5f2926b1d7688d18c9aa5298add2750e2a13ea3204b72cd8b3b09d26491284a79a89a9e4b544d6614f4f4894e9322656a5195a49ca51d2528ec55b62524ba745195b152dda229cb5245f2cb)) (br 109 (br 93 (k 6 14 0xaf1a49308d9b8ad224c18cced674cc92c8c11e63ab4b527ca58c887af8af5bc4c44d5e2d9ac8310635cac4e90e5b946568a5244464e24091a48ab49d498b730425e763ea74d2d7) (br 118 (k 7 13 0x4baaa4893ad72cc59cdd1309f89a7a95a3214b19b2a144ed654ad254e8975a9194954a489a494a3a9ea6a898fe8c91a930b34dd135b895ca6a212e45b5c9f1ae4e46a8446a324983051eb70f28d2429ec9d1989891a3c5f1fe9e235195997eaf) (br 138 (k 7 14 0x579da66a9a8e97c6527182b705535cb3939353191a5ba744c92249c632dc8d4e9ac0fa9d244ad265962769d2d491264d242a24224599469914659af4ad156322f53546a4c266cb98898d2d7354d194957e54d2f48d1d8991d48dae7f) (br 78 (k 8 19 0x1271546327a92adc4ec632b86b4ed6e4a531b6abe2269dca5314964f972342de529ca4a46e345f9664d4890f297ca5976592fc689eca4f9429fc4ad254c4bf0e33d11b9ea4a7f9a91a931737c9219d93d5554f4ac4f92637cc46329a9ea269885e54cd6b757c16f31a5a36899fc9dc9e5216e9aca52792e0c1976d5665290a4a98931494fe46de44ee623e66a90865cd4aba629badc17ecb28626b1aa7271314f66a93cee536f09eadd27948acada49ca66e468abada9eca52f9a897a473513594a727cadc9ca35279885bca5354c52792d944c9f244a4a17e4d56d68cc55515d98d3c98c947c836d5d734ecf9388c72b94d444bd3b4d6623e5794e6429286590a57add514d5272733b2275794d1c46889a3c6b50b1e2dd274dd354ac3ec9494cc5962aa95ca53d4293d3e5274d67733) (k 7 17 0x51a144ed6a529a495a2693a8425c7f2b4bf2656a51b2c4ae5292a7a125a9ca48925292a3a98d449492948656899853d388752b29aadaa2a36928a9dcca332e9b2923a928cb5ce9b7926a92a9a38d9494a4a8ed444a4c20faa651d1c89a5e9da3699cf63224a9eacc5320c8f32cd7233133f91a93))))) (k 8 16 0x26a5ac51dce52930a35ae524a676a1276850ba5aa6acb0d22b63221481285da318da5398a18a3c916931a5765a44095b194e67a32d3b46e53210c1498d65a8659432923691cec9ea425fcd53a5389d90a4ed029d2d4a176acc529665388532c22d12930c61d47d33aea204f222516a112650ab449902a515119d4e995183588c391ec9ecac24dda9e98a9989a252b334cec1c5294ad51204c54f527572563d96645a84908559e9da854e93327a4ea9c484c62a8e23fa6aed48856cfc5692e518f2449226294a930894e92e5b94e695dbe4116a520cb325cc114a609664c9a4295da859d8a329c4691923512348ed2332938a94910e2994985ce532b4f494c544a5164a6568912195a9d42c7))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x2008001004400000000000000000000000000, 0x93bc4009082000000000000000000000000) :=
(br 146
(br 156 (k 7 14 0x6d9963bceb3ccdb32f4b731c2989133ad31aeafa9ea8b1f12957d3f575947793e689ee799963bc7b32d8e31d2b6b95f6d8c73449aafaa2b048b8f0db30a57bbc9a50acb790a235e524c84cb5d96639de29de6b312252a629d) (br 176 (k 8 16 0x196992c498b847092212270895914f533991627089ea673229196266aeb28e4688779ef4d264f3384c0ae6b2aae65ea457999c094245597d923a98935d4f2452b2a8e9c251753b9549a4352af6056555c75a26a2b2c47b84a1549e4314a154a244d55e15e993b98149898aa498b4535b989d28491265964fc9acc6ca134a1142cb5945232d651c8af1ee6ddcd651626db2cd21152b5533f0bb31596b9cad353c8a132d6544e2415e4d15fb91b781302a1595571459f9b6cb548795cca132d8155eba5946db2cdb79) (k 8 18 0x38545475955946ba3a303634769a4747d4c9c39914628ece2e91f32c996d9ee2a56228a70a3aa9344f38923a265d64acc73bdc2891812a94da28fa52ba46059529ea558ceb1dee19f8aebac7bb868e35e665743eb22c295dc0d3ca7a9477b84aba966dbae6a16bc0b5c6ba945498e77b846d9d2eba6860557aed1e2632c639b6778dba8b029faa43870a59302ab9b418f1f32d9d4af124ff023df435d15e75b468a35ceb1d66be0545332c6b034d9e8690efd48db3bc6d90702d714f9a9a2a50efc0b523a54aeb30313b2ca4a69d665c3aebab7ad6efa28fa3bcc770865aaed71d2779b6eb0b154932aeabc7b98e77b86a379165269c253d8a2e735515655745366aa5abb4f2b4d1948695539159d950dba7d757d29f4dcc8db3bc58db6799eea5a87355f454a6b4d1a545c495d3bef21b69adccad13a53d3cd14c9d331)))
(br 152
(br 98 (k 6 13 0x3e4a94a44095d4f5f2c48a1244c19c93d949d2a7252749f47ca529c8fb7914e45a576b06bbe5792a52a51a4274d3c5e9df33) (br 93 (k 6 12 0x459a27751c57a9c44ca52bceea38af2956edb1a2aba8e53b2cc72563e8899dc9323d4347d6a15f4344da21a2af53bdc55da25a89528ce94854ea396eeb2429984eb2caf5389d23d6ad7) (k 8 18 0x15d1f4b519679ccc15ebd2dcc16d8db2b59655d47799d67785e98e65a64b54cd261af5d3bcb70b7aea4c3fd951d3ac7c1aecb2d4b7ae8b53445a92a608f66a16acb1e6b316a498ded713ec10ef5a916b79e82d55e48cf68e1b6758b320ca36bad46bb2cc11deb78f851ace499f2d73cccb99a7463d5f51c5724d5e5b860acc4288551adc936b835cf6c5a9695a8c8b638ae921e198d8123c95ca49a95a95c7d336581a23ba8d5f292546f4f49f1de5ab5c77add473a49ec85d617acb344b3305e6a70529c2a35b85bbbd824ec5b22d2b116116428775b5389649a3e3d9339da56a363829ebaa34cc478f6b56b88f906518a320daeb52b48fa56c723e41a3ab76d9e6f7)))
(br 142 (k 8 16 0x4554716a2f62a31ed66893ba7bbc272b5304932edae48890b5cf316a9a9a2eb6584c8d19c8d1acdcd5e3acdb0f7578a7654d175dcd7a1325ee64bba9ab0de5211e6a1a9b590bd53a66e9c08db32c4e4af5a93276b5f1e14fbcc85353a6773d17635cb19e8a7c8489265755b53d1735a943b5a9f598a8b55adee13d54c85db13157cc8d1264a9c489fdacb535651aa74f3453d4ceb21525fd53acadb3f287474ccbaa873b175a8b273d2a654ea345bc87f57cb7384759b659bbcb6cd6731f) (br 144 (k 8 18 0x53d154e4163815cd4da29c293a767592956cc51666dd1ca2a9a854ee9eef29e139baadf5d5d8638fb5d27eb528ad17b94f6294f2f2afa4e56ad4d1575594e41e6afa2a738594979664e90aedccb52b4d153e8aa3ca57529eabae65cef2d4d642856b5e54fac95274d862a13955f0ac8ac35d2e656ac36b2534fa69791b6f924e62ad729252ccb3b4d29a7cd85db1314536dee3dd8a1766b96a539b6f7a68a7ad69ce155933b5d949293a5615d4b9a77598a85ab5cb329c9f31cdb3addb2b048a4edb31cef3cccb898a32ccd12d45bb6cc72eca2bdccb24ef3578bb129a2dcc93253810a2b1ef95396abe8f96066a9494fa6b2c5aa9f3b6b860545caafb79236a6a8b2917ac0a76e94e5d73d) (br 124 (k 7 18 0x2728fdb513027646dcd59b6b0b398f9c2a79471a28faf2b3ae75753d4b54d6b5fcc29a25b4b7384c5d48c5c8ac339566275d0d732d4f55cf3898f755e562dd2731470cac899b659bbd439cd14265330d13bd5f455649149c68933139ccf42b2d718e659af4f3863eb08d71766dbdcef9587bb5ce1a18d749c6bd65295467b35) (br 154 (k 7 13 0x1dd4f29f918f96b53e5635d3b9ed64a1a7a53ec2d49138123f890a962559958b5aa575624996763e9ed4428ed6598cb2d663d3c79cec32eaec28efb5b5c518f2588b6947576dbace18f857b6ca79b69dbbccb29a65a9e5b57363d77646ae28ccbb5b5c6b98e77996e116dabb0aa6bae562bc5756d6b9d71b0ebc0d367b29) (br 156 (k 7 15 0x15a52912c2af25e5d75d594566bb4538428aacaceabaa7732b4d12a6b3a8f85ae8b55769b13044933a5274b3ae8d72eccbb596a689da16b85a69d2c8cacb68afa2ab23b64e29d792d4ed6b979535d73d) (k 8 17 0x1534fd5b1deaea7ec8d0cb5caca7aba95d842f4932ce8653cd73ac6d9a33b8f88b2766b9a970aa4ac9c299226560755a94ed74ec7d49dd3511d66da36b5a76575152bb5717665966639ae615276d9e65ad4f345df4516bae9df3b89913748b6d1559145b69c262d747b876dcccb55d6d674bd5768aa5d3418f5d2a4c2953455353f6b8a735d3f4eddf6b3a6565749fa565ecc5ae953a8d5c959dee915b9ddaca2a9eacaa2a3a767985aceed76d15d3be8b651826298eed8fca41d53b264bca9e4295d4febe4c97a9dd0c93bcc49ee72fac84c94265aa55db083bcd25e4939df812a842e06da5ceb23ad7b4d3cc9d96d314ef6bc6e533d))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 0 238 (0x80008001004400000000000000000000000000, 0x2093bc4009082000000000000000000000000) :=
(br 157
(k 8 17 0x2eccb09394943386427cb5c5e93eeb17e89a6ea1bccdb27e4648999657adca949db64fc95906db7582bcb728e2a4e8775db6c8731dae14a439aea957d43384b77bad41528ca4c6d9527ca76520a95792293b6ceb8a8d724edb588cb1b651a36d74ac6dad68d57d43385ee9926e4f913244892745baedb6638bb4a5e62dc87295eed107cc65ae7b95334468bae6e11949a86d70bb2d5aeeb95a361af455aeadc65552444e6a28ccacb18a92dea7376d84767e94946a93e44797e455195bb6e264fde6ed22a1b6ae9f2d79eaaa2be4f88f5bb6e27330adaf2b9a275d555451af2b94a7a5752b4fcf798a3afb)
(br 101 (br 91 (k 6 10 0x4e91a549fc8f053cfd529088f20db629c857cb5c6da26a189d25d6a68abc928a92f48525c9d7db84908bd5a9f6eb) (br 109 (k 6 13 0x26a4d49d98abe9149c44849906a9244a349d19589335cc4ea4cc728d5a4cd7328c8331d6ad7262a2a3a93a324d6e627431bdc7b9ccad9ad47b1856cf7aea4b31465e6af15e51e32afa4f13) (br 121 (k 6 12 0x9f9ee50d352a4c59893531479a2a45270bb9a9f229d2590a7ee127e68c4c34499495274f8d14853550d2eeb1322b28cbe5355383b9064b91f4713e7bc85359296aaf) (k 8 19 0x6ba8e7bd0d1b4cceb44c4d52b485ae759137de0c8986b95e89a7e75df475cd547c186c0cc1ba1ac689e6c44dae7d9d76b11d7b853a4a999f7290774a5525194256962991f2639d5ae35cbf89890a5c7f23dd693099b5d133acfbc191358d8fcd863a442c5322a4c7928c79993f7db5d131525e8fe47a26eb2fd263f13344dae50cd74cd1d7b9f60a3589762ed8ed7245133ad264b0bb23dae8e9d6418a651a26998486522b532d744c47a26eb4995c15e3cd0d1b0a7638ee8d91e41d8d130a9214c72ecd29c906936b85d946498e63ecc5770fb6bd646b9f6a5d1451931a1a36af27f1d7b8bb24c9a9252d65690b5dd65f98d2713f7093f89a4e8e9571f6932cf1358cb1a27471469749dd69f)))) (br 94 (k 6 13 0x11b1779ba26bb12757922152af2fd272de262bd132466e95b6c49a665db1c4ad131dd5e6d93e5bbac131a6a8a9ab8468c743051b94a3b135d89718ab7759b6fb0fb4de3a46cfb3cdc2f7) (br 171 (k 8 17 0x1bf7696abb3e414576a4a932bd76538b594ebb51cad4b0df1b05d9824ca4dae5b93759e6a17651b5c4c96aaf958898d6bb23cb74f91323d3768bac9a895959312b5f268828d52475555352735096a987549be449cacd15dbec15e49cad7624ca3345f65bbdc4c96354e4a748999885ee522eceda6ae2b708d3bade4991e6b97617135e5c3baed6f5f1826b87735d6e2dc9e2628cb70ed65cd15bc4e6e5445d9a28d126519073595851addf6db126899065ba364c5352a27f44c89adc2627f27c7389c9db651afc2bd766d8ae9a331465135f849aed133acdb9b945384529c239ab64c51956d5ebb53849aedf6f3) (br 178 (k 7 13 0x4644d5d699a264ccb529d767d9ee29de6a91e67d9d69f2665a89144d7e60874a2a2fd3598c942457e991aeb55783494b194288994a9bad5254c491305424c5137db6c5f9d65d8bb20c8f50cbf29cf757b44564915153149db6a1849b6ca32ee26c7) (k 8 22 0x226ed52d430c75d8d6a5ccc9929c31d5f898a9264ad2c4c16b97edb26a35e563148f2b4b57c91d25d3e5396e6dbecafa865bbdc4797e8994e6dbcc8d94614d5d5398caf64f54793c4cada8f6324ca3226a89473723246952689772b099256323fafc26f1957c329d2b78988a922ed304992d5ae4d6565fdcdb622a76b6d8e256bb50c95b6dee1f2a744c7cafc23331515135cd7e47b6de64fc344d72b25677286831da929325ab5dd628d1b22a2dcd194915245daa8b6c3b5b6c7256a19b6f726249e26a1bcc27dda958c5929325a9a2ebceabc345d6399ee6392b6d9e6538548fe27a90a4a98e64e94dd6e9ab6c3e5ae2ddb6fb3cee6a1))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 0 238 (0x8003004400000000000000000000000000, 0x82093bc4009082000000000000000000000000) :=
(br 95
(br 112 (k 6 9 0x912bc3bad25a66a16c85a9a7c588815a8a74ac841f56256931465465796a1eccb53af462922a78af2454e237374651f5a853cc54546532f9) (k 8 17 0x2f4f92acd4c5232769655353518a9aa87735652614735315191335d9b7458f9314286da631f2169e4c4ed535450712463e2aa36909514a4932ee6299cd424cbb4ce6a344db485daa6c6498d0c51a6676922c59da94a2a7a27abfced615548f8aa8ad3e6a14f9ac7d1b455213f915629d2514bd29f35484a7ce4b5a423e56a2cddb3b8c91948495a183086a71244c113a3a9353fa32a19ee9917aa79894528ab1a32db4c4a589d6da6248cd52192abc2ccfe5ea7a9888fa6e9ed658911fc4a7a8926292da5399a8bd4853527e59dfc5797b53a18af15ea9acedb16a52a7665b44bd1da99a7b358cc74a98bb56ccb9f937598c62765792a4fd4c76ad692c84275651a57665b448aa6ebd176f98c89f4fced4958b13))
(br 109 (k 8 17 0x3ea745990642a7650926b52c42337561d5111a9d3b8aebb1a27696a2fb0456b2c32d223983463298a4ab320dd652a5c2ed27599f6284a313a42ad4ad0a13f8eeb3071465253b4ee2daed3e8713a5dd134ed3751c9715a1fd2277123651da99a4d76465512a5625089144d7a65a3c1fd3d4c49a9f4878e8b113eb520c8f52bdc438ce938508e256ad43892ac12ec19c572368e93c4cbe4643ea4b1f29e76b048faf4ee09949ad49aa2654aa246a3292bb49d2f43e92e1f4772349f2a49d25e4a2a5dabb599354649922c468a92c4ad929132cdda2e74759cf74592ebb4785a9278f9fc9aa4e4b94d4a5359292547cfa1ec9925d6a9d09593aa22563254ac49494f9894f5151d9293d8fbdd96af) (br 101 (k 8 18 0x29c975d98a5689ec85358ea4425d2218a58a453f3b04f92f2148c9c29c7d27c992d53d1769517a799a88cad62c51947f0ea714745935bab0e298c2378fb5d0bba3a6b259091f4a4275514baec891765aa3c2528d2ecad2f6422792aa7688b5a6b371dc9f51e7eeb0ad2a52a3c856976a71f55d4964211d5493f3f484a758b8451d379f87759e427ca4e27a774dd274fc4c5498a27b355463a2b4bd2c47d0bd3e4d1488e67f17a90a3e26f706f265524f9471bc45dac9f08a93a58aa68e14e4ed1d664fc94b59081526f38643471293853b9092eba2d4629e45d0fa538a74c93a9514f548a93ba7a4abde6a4643d92262a2c7d11f7ba64b513d8fa427ba9df2af) (br 89 (k 8 20 0x13f670ef5751c6749c4e9da3b4a14f89f6289323c9d3b56a2ae7724d3b11d76a51a447e6e18b771bcee9388c893b39dc2ec933bd5c5896b274fa8eeb1266898a5893750d1347576304359dca12153e87025a848145a3e7d8952c5210a35090a8f926878e894a2a8ca4b530ee2693222cb54997b3523e27b294951d508a11dc855197ad117a5d9272175843a4274ad4c5274bb52a9c4849523e3f976609a2878e9351423f93a53b443a4b14e8f2bb1325a83c8aabb68af5d69703e50e519d2a73b49d509323888b24c8f2542a4654591a5292a308ad928fa76a1c43d5c2288d1ec9f274de308438f6a923ca5458fa769dc97037a428d4393a3292a748c2a75d8932ec3a532a75e84397a4aa9c53aec933b45d9db3f608609f52714f4393d3ba4e8b1d251982a7046a4f5374a2a53a6b253b58aaf) (br 93 (br 87 (k 6 11 0x12547531549259097a53df3130be27ea91eebd47d0c5e93e53cfa2a64b1f0c11d48d4a88c9228725498a6a94c85525e93551529485194f5f2a7) (br 83 (k 6 14 0x48443a967b8f7549162952a46c8b909dc09f56e3e77758e648b443b87752a8af91c21dd4a7588fbada36524226a7754d21758fa528c44a952459a2295457c8d1b29a4bd) (k 8 16 0x9d4d5213e8a63ad3b44da22429ac7e4a769dc3b9ac61e3e5ebeca7a3e9d935498e15ecdc768b514f5dd574dee6a9a26778f8689f71f2d8899de76870ee1a27cc7c3baf7161213e63e5ee2ece1a31fb988fc84954f4e92993f346b6091689f31f3593fa18f9344bd7da5c8f91f2f716bface21c76b98a6ad91f1bc532f69e12a7c9a31f35a8627c932f4af9253455227ea79f489495c27789bdc2ce3f1c289a3af74dc9707f471c2758fa318f84d5218faa4f922c9a51cf9344eb0a968c743aee7350bbbad1d6891676cecee3e4952663ed194ccd18faa4972c4d2276a922c9f122f91d6d1b282d53b7091d4c62675aa49a9ee9ba7c8ea77211f699be526232548d31d1cc5aa32459f6e116a7dc4d7a8f))) (k 4 8 0x252c512a45cd4b127cb523e89af521))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_5 : ClosedState 0 238 (0x8001004400000000000000000000000000, 0x82093bc6009082000000000000000000000000) :=
(br 109
(br 124
(br 147 (k 6 9 0x1574ec2d4bfa68b79ea744ea7733276a9912998fb4ce7b1f142448af27aa12731f3ed6e6891f6395344d7eed) (k 8 16 0x272429432b485190bf55cef94a36a29754d5458ca42234fb9ccec27d6a6392b5d97e17e9315a5bbdcbb16a549353bd7e5d96e9d52cc456eba688bbb58f74a54d8da562d49ca629e8b524e336d1469119677a6ea9947574ae7627a9d1de95bdcedb191f23f314f5194aeb2256f71fcbb3b68a2fcef0bb23c5f32cbf3bce7731da7b9766323e3457621d5b1dcfeb31db63a7abc5492e518f757890a3ea923e8cabd8e598fb1f6ed4cd1915b76a671f5b92947c5791f52cd47f15e9ea3f192dd7e13526b3b76cac2a4af2956576c65312628b2573347d76d728e8f9331765a98ea9155a3a9a988cb99adc5357e5bbbe520bb5b9df29a2947534249964c69b299e876916bb2d4c717665d7c5d98e8d0a922cb57693a2bcb547d76b73be421295353a5db12b716e5fbbe7246cbb4cd3d2ca9ebb63313))
(br 118
(br 157 (br 140 (k 8 19 0x2269aa4f4d4e51b2fe34672b0a5223a34dd67a1ae59b3aa51f559a695313952dc6ca2b23eb5d1d9a8b09531d4a559484bacf42cd4aacd348ecd41b8308ee0e6a4d6ca9ef145353f409a2536429a8e45647d2be6acab1a8ea7aa69942245d9133f7555240842dc5d54aaea688a9344639762a8b35adc76e5d75a6c5936757f5ad615374635d1f2c29cdc71e29a8f5fd6b0af5ac6ef62a31b5854da984c95eb51566b6d1aeada6e89aeb15272146d72ce9a5ad298aa6b2b) (k 8 18 0xbcac2bea8aa6aa4afa8aa6af75929a9bda5270fb56d37aead25b6aaa2913959132277b226c1ac6a99273757d2bab9552f73d1c6fe0d7549d6bfcad37a8a4e23e6baf2a7d745ba962de26afd54b8838d7553b6af73d546372924ea8a5690ce4b0b229cad25a67a2d636b6d5c6731f4dcfb1576bcae533513d5a52947ef65a561b6a4e3ed29a88fb2ccbf6e461d8bb4cdd4f47e6a47d279cc74167575ae6e55c8d5d6265d6565663f15)) (br 148 (k 8 16 0x35d132b4b32269ead435cb327ca53ad6a4dd6e60860ade2615a5997ed716aeb44d2617f1342dcc46ca6a4a93d1e262ce6e5f8b335c5bcdcbf28e9ba3713b99374653d1525ba329ac95392271be393744d1b49f7223cbf464b1cdca3a6ea2a4f13d5892cdd35ce851d5293a7b1315319c0abc5794a4f5aeaaacead91e5fa4e56d1b58ca35ae9e4d4b749e6e17ecbd1d4f32f374f4092a6ade6f7b169a3d7cb3c9e264d657570a95a85995ea9608e26397e13ad7146af2ae92a8e55e6ea2c4d6e2a65ba36d7514eb9aa3228f1328c9ab06aca969ba276b4e64f1f) (k 8 13 0x28b371529ccf5272569ca7b4d28a759892655f89a4e2a4a11522a6a293a6c944e55957a4e44c5296a4c952af5969a8fc645164a9b9d699a4f1505d98e932371f236af285aea29195552553cb5ac6a9cdc9ed5d2b16260c7dd628d634ce4f3526a8c8a31dc8ca4c44d6e569a26085959a84465665f91e27aa946626af11949e967d93d89c7d0e171c7abc1e56d246e2aca84adb1e92c7c9ba267d97124542555334d53f8fdac4dd3d579428fe545787de25511f735466e64956b8fe0cc62723cdc595306cac9d5123e57c64eb1d)))
(br 142
(br 73 (k 7 15 0xd72fd133bcb58d29c91216677cf4599df5328d523f931a8851a1ceb294af8c91f2a76b9aad447e324c6a29a9f4534b3d851b9eaa6182d729632232adb5d5547d3da88a32ccbf35dde4f66b3317b27a5198c870f7b4e25525cccb8c89cad5de21e6b250a332d6a598a932cb35e982fb) (br 93 (k 7 12 0x68add3516b548b71a2c7af7194d4ee44d332dcec54cb344c91689353e975123395ad6a28cb88c6a94d64a5ad394ee671f0874788f4ce6e2a62628c9559af45f9ae47cbf35ea6c1886318688deb71a2a9496262a4a527c9549566af) (br 123 (k 6 12 0x13b639826595e5e962a9162578af5b5965e9fc6094a579625656a6593d5ecd44a5f6998a91a4895abbc28e76a68a324aa7ae6831471f23d0e21ce66595328d5eb7) (br 88 (k 7 17 0xaf32d5147c2dd158984797e4a9d250abc912969e8b05792252a2e9e6115147e9e4651f546f27d1ae4894a29516304fb3315e458fa5f983251ae2956e25d7a60bec4f6e290a9a5e8febda4e9a9359caa2bc95149d35449211b5275465247caf2f4cb8c952b5) (k 8 20 0xa9344ad2d4c7065b5a7274cec688fa5697e5ad5c4fb2cb8b2a1f4a92d5335e8488d3392a5573a5259e8bd2449f29472146369825e92a50b44609f4529df2514a54ad4fb9487da663eb1cd1276638d751adc2a56e6584399d46b51224aafc28c832d46f438d2758fac1448a923ca5152529463e9a2569966097e8926848de58f16c7121c233714d54689847cee66892b8c12bc9523ca5244519a26591e10ea35b982893084f97f5318d134cc3acfb54e522d692d4ceb3ed0e31a667f3583ea4aaf2fc51ad4911dea88b749eaa893ac7c5b92993aa215ea92d4912f4fe4d551584e93bcabcf51347d1315)))))
(br 148
(br 82 (k 8 19 0x3bb5c8544a8c9327c4d48f8c5215a842a25464b88fd7599615354853a47d254c5eeb710a2256a49aa40d78f9fc9d5a926af1359292a285f6464fb3a4af458832427d03113ca95b91649a256ab12b44e89f0e2309329d5aacc28c8f8f8b54493a3dc9d5795a21492a7d1b0fe4193e9d59b44898875a90a24eb1aa689907576758f594388d14cdde5ba4f3b24e5bc7c68a153a0611cce2778ff5d21430a329726b254ccb54992525d33232b558889c7c1153a3ccec9321512bf1399d935464a9499270a92d5276b4963e2bcad2a5392ddeec71313f824d55a8d753538a322ae450c498913995c4b7464579266ba6335112a992854c610c513449464f93b1f1219d87f2deae7711254a4d6a24c631cc579268c9531320d162e6d744c734ee66bb) (br 117 (k 7 13 0x11f4eca12bc57a4c51e4a4c9169f0a951926578a14fad42764aa78935aacc5196a5789d59b4455d3968857aa47d2764a25d6abb26a3f9522656b53cd177af4508892eeae5797a2bcbd458a19288915ed75aadc5a9ae5892e598975e96f27) (br 107 (k 8 18 0x38cd47f3bcb749d4f24a2a5162b4a322d6a24e9d22c7f2fcc131cf74cabc224e699844bbd2727546479525689d578a35896616299a74998a37da256e63a8489906599274643ba7a54a327f041a5d8128d455a8fa894c8af254ad2a4b337889aa43fa4e8c952a32c689946af2cd6220caf92a589fd1949cea2744e95a4aa2c2253a50906b5116af5bb2c57535514fa112a32ccad2bca88e29396e56a74a95a889ad457a8ccb31c8315263a1cbf2cd3253d6b56d535151392c7c142b53ec8b43a3e8a8459473321d3a2a4ef7b8891f533097b5bed6224e38a8ab528cad24e5490e77a743895a6095277bdc939de54abeb14c95545521312afaae77d74eb3b1423fa6a9ba26778c72ccc126abf4c83daecbf051a7aa94e51956b2d161f477d1581273134c64a465353bc4acba21a275f1966397e571966f998c12b5f693) (br 137 (br 62 (k 6 11 0x1dd69a3aa6af23d314ccb5a36a6a4b1914f3455e4857e63c9c2f55e27562479665093e6891623c9d284b322582ef) (k 8 22 0xbb274455164c96a68abc9ca9a2733d1e553578dc8ca2a276b1d75654f54d456da2755d2d51513a5aa2b6d5796b46d3d24f394977a10eb716d57bbcaaa7b27467524dd3b51ca3a7a51d4d4f6daafca94d4ed3d4cf022d1265d8a122c77a4c892ed0e2ec89118c158c4c942af168326d9b36a9c7c9357916999fc50ac4bb1b9630cd144f6f65554db38af16a4e942b72a4efaea5731050a1c9d9288a9fcbb10e9d689f699904639764e92c449763f9264e8a12748a9168524c8aa4a8f579546397611eb108f15e3e8a9fc9ba4ca3a6ebb5797c2756e499665d98e1424aac447c545b8de21d6a9d24c928de68aed5e690f28d88d89d2ecd19d8a12f666b7c38b5ac6a78b5999768fadc5b95c67d39334ef2e46c928892f49d27d6a68adc4f91ea93beae464efb389d4f5314cd4d2c54545489938892bc932ed8e73)) (k 8 23 0x5ebed3b26e0e76b3a63f531f7632ccca869a987f599462cd533e8b1454f70bf28c6358a2a359767bdcc931268a976b35ac3dd15494b124dde598ef5fd4c31a32779532ba29254f5195ad53236a99674fc091f4ac59aa6959535d9ef4fb69352dcf7183ada8e23def4fb191f5553d1df2b2564ad66a9d3eb22dc3bd662d526a7947570bf9e8b78fa331b06149afe5552bb19476b257399d89aafc4a97aef4ac9dab6658f79597e0fa8f2fd277326a9da36958b7b9a8c4a87b27c954e925498a399c871dd1b3facc4e8a37b92b49d8e6256ccb4ec26b6b3a63f5317f6323e3453aa7ace4eaf)))))
(br 163 (k 7 12 0x2f69f5346cfb0a57dad28ccc4a796954e6e17657dacb38fbaca5ac6a9c9d3326a7b93758477d6d454d54d4c468af274cf64227f455b56516298cd51f4f5338c8fb57441ac689dac98a7b932a29aa4f75227574ce2b3b) (br 166 (k 5 9 0x13d2f25da731b4ac9ec85270a92f499a89594c4999ec644967a1f731495537ba6735) (br 169 (k 6 8 0x11f1a33d49c565918f94f9ecd49ca661631b5d67a2d71f4ce6b191379395d5add62eaa35fc89a7abc9f7579dc54a7ac6939d725) (br 172 (k 7 15 0x7dcac7dc7c5e973548b59586926ea923e99b2616ad78aba557aecc55524f451314dd27abac33d2caa8ce413293dac7d22c6bccd895d62a9ec643dda22c579ae8b522e2b211517ba7ab59573ed6b8fa4e5ad6147d3d61cfb8a82c63f3b52d15908b5c553d8c91999a7335) (br 154 (k 8 21 0x14f3ac4f47da763e31cc17b8b2ea4726af3d54cc4989314f59954b03150d4cf64a6653f8ad8428cb32763e7b9628a94a1624cc9427a711b53331548a50999894aa91488a9d6992947224d44589ee8ac8475a4e2a62a909e45d9ee0fab8a646b9f6938959f699a8a7f618a8a2d94aa87da66ae9d132b2ac2a2c549d8fb8a8935129e9d8b5344c730532f717abb9891590e247583ed1f6be24c4a7f61163a8c9d998aa243ee7aa8976b58aeb0f5758498ac295dac6bbee2a455554f64230298bdc75cf64b6923e92ce49296253d6b46e3e276afa3e95a7f6b5862b19099ccad29c91f53e325e8d71f6764ee2a9392333) (k 8 16 0x59d445a5525156da8cad330b6d4657272e33d102288ef5b555454d2274f76e47ba34ef4c89d134beda4aeaa2bfac2becf51513ae9548cacf55dbc97b5b55111ab6a6455ebae49d2a95e427b5d5453a3463e7bbbc74ad33fb28f72aebdaf2c7aea9fadb150e98ab4677d97133115db2b13392962e36b5d6a2b2868cad65a29755945a56558d4b8db26badc67b192baaf854d763e4e5457b8bc9a3455d5710d154d762a5e56911b54af28cad57d2d274aaf4f3467b21))))))))))
(br 91
(br 117 (br 118 (k 7 12 0x11d51d3b4e52928f25060ca54d499291522cc951550aca2c4954fd7b9d91d455294e44fe76588c319b8acc9fa2a9cd744a84eacc7728c2ce328e8ee959d93e5cd61555253ec4f5524acdd262549f57cd454d5f9ea3292a6e1524bcf543495375089f25451e269b9dc8f578d72735b53c8cd0c3da2a4a6f6a7cde7721) (br 142 (k 7 14 0xa155d3b49428ea74544aca526429294c5255095e3ecb59dbbcc295a2a6a79eae23fa2a5daf45e56b51d4e21cb144d6a4f4e944c65aee4b3f1592d67a45ade2c68e2f62a4f54753915546d692cd48a96251ca32ed292be65cf54f21) (br 157 (k 5 9 0x53ca7b131514f8dafe9cca4498e6a19476b28677b84127355497a77ad454d354f65293a62fb) (k 8 18 0x2ed51454544c76b1514556b4995e872f49ca8ab58518e74f4ddde5983bed74b26eb14f66a14c63126add8cb39f8899deb98cb6b29e432916b8aa7a29e8ca7f6b94d6453d5746dde90a7e286cb16aaf24e6b5f125545154995eaf97a2f52152d3d4fc909de7da268cdac9ea6b1b0bd4594e5a9f6c7ce4caa8a5295f252329e89792a265ad5e535327a3bc29dde5aaa4516a6bd14f778a95ed745497b3f14654d819e9633527b2194d3424ccb2bcbd549215756b226d29c84a9524ebbd354fd212d41137377a429fa849fa1465d4fa6ad68d94f3ecb5b9b56bd1218984aa2ddeaf14b24e6a90a7e48626cb1264dd25c28fb61d252094d69d934e4519d289c9492906e644e3c659315aee68996b5794d1c29cb58a937126ef29f5d1df5329658cfcac94fa5af513486524e4909421954f5e95e44d96abca68ee1)))) (br 125 (br 107 (k 6 8 0xa30c646cee46ef6a9aa4255968b15f5ae3aa98a320c9354e5247676ef2621474d57d6b32e522d6a322e4ef9) (k 8 18 0x23eaaca447ca19acc5250f73bce994cec2848529dde639a24ee6a28c47d52bb22c2a4599aaf4a18bba9b1cb3176d12624a893b990a5e947515398f93d51d292c676ef438c72ec3dd52458bb5e95350d8e598c7236b522dde68a1cd31d063ca63e50aae23eef2ecc73442a5762eca322d8e5984a95235a844ec7c932f5de22da329438ef2ecb331cd10bb8f942aba94d214a98bbc9c93a276d75d54e762528da3e9b91f9ca1df276c4c76a623b66a65c9c99a8a4755f9c88fca64a9894718d734cd4328c2550e939a85a9531d5353516b9aca676146a90a377c76e21dd4732eb0a9f35077dae533bae929515390ef94cd48b2ec89c96a61ee658c128dde8dca446e53354c57a14f314cd3747d3549d4513a4592e5d8a551ca489b2df2e1)) (br 119 (k 7 12 0x8dd76765ae8f293e457c74275c23998f3311b8ea8e579f2b51168dc94a386f3d9c27ca962bc43a4d161276d4c4a52633526a5ab8422dee4988b5894f1d3e6362528e9aea3c4ca59cca599a8c475479993328f2522e262c4a521d1347676b3) (k 8 19 0x29c9daa62864254c9f22df25e91b51d6b0a92049f9d8f68d91692c844f56a76d4cbd1173f49c4c22c22aa976a4d259087b16b4995e8b1bc45ccdf248423aed9a91653aa636d72964588b9984a51651bb49aa7f339d890ca4bbcd51d1524e91699cee36b32868f849c851f23aaf2049527c57a7298a3ef909527d5ed111d458c25a9a2bd89889abd4f24cbd47e365393315e8f93f28ca1946b59da664ee26a92524752557a368f87724d7926eed0d2b59dc844a5da8fa66f96baec3851f5e85a917134989dc4d4699b1c28a8faaeafa66bbc4e52536622529ca2a98a4b1346d43a389ea2c689ccbd29e9ec853f9d892d0d1b9a95f4844596aaf4d63a2675f5ac8dca53b08324c9d588b5d2d3d46d333592b350b12566b5d15f22e6a8ea76b32522d677210bb3151611659d7d6b9994e57be5aecb))))
(br 157
(br 79
(k 7 16 0x94b8527475131f444cc14498ac72cc4989d224b118c3ea4d96256ada4e4390d4747c6b474935988cab69597551c978fb456b2aea3d3c20566b55dbacbf0d15184c5294d51f2f6bab59f48b34576474c57d845aed5e146b522cd115d2d4994cdc3135fbdc315662cd7eef)
(br 67
(k 8 17 0x4ad371dc305da62962b32429fa3c59a8c1464bcd52968ad608f598c635cdd434fd2b7689fa3d6abb0952d4349da89aa43ba2d76095aa49576916bb4985a9824caa48b5184589376aec26952358695dad5661194f5dabb1daad08b76acd4f1f4997cb5c2d48b3e5768d85546c991e485304b522c6759afc4989fbb43b8d29fad48b5d8b526626c718e51d5e6b8b1315669584c96aaf16ab3345d6ef1deafa866b9da15262c4d531cc9310639876916a957e267b16a3e9a2227214addb431137682262641aa5355a9a2a1a3ca1dad7631cc50ed344bd548c662aecaf5191f1f3294f5312f51d4d49ab5caf3be36f70a52f4a91527697a830f6733148b2cd8e64d5723dd60a5628c554b1d464a513117152d43d8772a4a33150635b1daefb)
(br 49
(k 8 17 0x12b4dd1f46ea61ad462bd5fa1aed1323c116bb90a56306261dabb7c8bb2c566d70f2459ee99b1c50d5e89a3a2ecb12cdaecb0a92958e5899659becef0ee7d996939ae35d1e77bac4cc995194a58982a1851ad68b3b5332569fafcc16b845afc831835aca37691699b5c7696a775d899a8c62a864a5194c916999435ac4d8e3b4994cc6759a36244d72fc2b4c72edae5fa2cb56589719d1b5aca32ec7732c8f099ae9dab5b5dd60bfb5a87134ad1b3adde1156295a60b5cef2cdf693)
(br 43
(k 7 21 0x226659dc2a52b1c543898e6af1c2bf0a68d8bb89906d731c63a8c6b8a357bac6b8cb47becef0ed286b522d769982723f4a656bda7e459c23ea66bb176768fac5305ae1523b546d72d63ea6713638bdafe361323ea66d72d596256cb1164cb5caf0a33ba7e8f758af314d731c8b4cc2d55eeb779f693)
(br 37
(k 8 17 0xe6bf23c7728c834cd2b051b84b15fc4cc728699a3a89b2c31d767b8b346cbb32c7e17645d7459ad47c98e5ddaf1e466eed7166fb1465d91e6bbacef01554c71ea32c4a5709dabf8987091a76c4cc7a6b3747d435d9134ad5715d3b6269988ca269fbb5763f0ed4cd7651a563b55d4cd7b59ddc5d98e518ce1f966959338f6b899132d71a76bcccb565833acca32eccb1665d9dc76932d727e90a3dd631cb335c974ad1b2bc5a9aeeb77858a5cf750cef35df693)
(br 31
(k 8 19 0x3b91ebb1c2a191f13176af15d53ced2cd466081c636adacd6a256f911a57acc952d576d70b322cd15da66c728699a3a899356bb2c2a58e5899659bec5791e6bbacef028cad5f9626092131d6a99b84af2355f89870952b53b5760c5aec4c2462651bb53309caaf2b5855b555432333d232a198b1376aedae44c4ca66d76585d95eed264b522dd6116c7314b517f334ac59a663bc6ceb77860b5ceb23cb33bdf693)
(br 25 (k 7 14 0xeb2cc75a66bb075a66ba1d699b58d73ad1615277bdcb33ad6a999f693176658c72fcc5898bb16a45acca31465d894a2ca19d6ba2eca3768cb4ca4dae32ca32ccbb126af758c72cceb778d73acef2ccc77de3c518b328dae7d9de7584af2e973bc8f3ec771965695e5998222d335db5c6b976579def70bb6b95e77b1d275f089a4cbb23a57b2cfb7b82cd27133edde3bdd747) (br 19 (k 7 17 0x2a4e12fe2639946a1aecc70af19d432fe26cb1c25791a6095d232ed2d576177218d99656c6b2ed66d7166fb11e6bbacef0835cd1f4acee1212f53f89a565db84715f95e44d8e113459462ee575d2bb955e42a576ed26489ccc99acdae2a29ac741ac9528d164c93f99b5d961e4bb28cd7146af27e8f7582cd325aa67134ac598ef1b3adde1ee6bb2cef2cdf693) (br 13 (k 8 16 0x3acd732cfb3bcc718eb313f484b36b89fa56d719c7723d967d8bb32caf7b9de63a4c8e868ae31d52a523bed61395da3eb5b5cef3ec65bdd339a889b5cfb3adda31c4588b6b98ebb0d789a8cb346c6bb2c6b8ce5791eeb22675bbc659de59bed27770ee3e5ae95a36759967d9de6396613299b5ceb3bcfb4987b97699cd48ca3a2629e91b5d4ccfb9abae930eb49ac639a66518c789daeefbf1de6396632cfb3bcf731d263dcbb4cc6b98e5794659a3635d9625caf23dd6779f693bbe9c2ecaf31d2651a668d9134753f2bd9624cb37d831caf2ce26933edde22d7b2cd3f3bdd747) (br 7 (k 7 15 0xa9484e13e46ba3677946758c77d8d72bd6628ceb3bcfb17e63acf4e35cef3ecf74ceef351f6779d7471ae63946759de7d9665d0cb144996b9f6779d68108caec46c4c59c6dae7d9d6ed0ee286bb03ba8dc3135f95e6391d235136591305a3a9c22ecb3c78c35d1669918a2ba4b95a2d232755d966ed1f25998f336b8338ee599ae63c4d1b7786716697176771dab5932d73bdd635cef2cdf693) (br 163 (k 6 12 0x89aec2a4b5898c7a1932934cc5d926a1c6c9aa524fe3a57b2cb8aba7c9c247a7e5c55d63966fb18e264b52863da2d5e599f6ef0af485269f9deeb) (br 199 (k 6 12 0x7b46ccb04f0dc673157f1322659823a2ced2657b49b5c6b96663bec25f2e57bad270c73dbbc2eca322caf13c67898b51975d5ac9f98e2868bae93276a4dae12b49b5d27758c72cdf631ddf5f) (br 211 (k 6 12 0x1df1f3dc385ae6399675aed3318e57a3665817d1663aec63b2c4cacdae55cd7759de7da4c3ad16a98d79598e7785db5c8f31d6625c3b6562ccbb63b5c6b98eef1def73ed275f) (k 8 17 0x2bc6789946f749c4d5164a9f2d73ecef1465db1c2ecb16b91e7798eb305dcd44593276cac76acc5ed392cddb216b9f635c777791350ccb35caf3bdee1435995ed73bd8e93242574fb4cdc252a524ad213bed632cb33ec22daebb176b19f665bdd339a8c73ed273adda0a54dc777098abf1aec71da4589bbb53322dae0f647b5c4f63aec4ca66b346c22c991f25997c8f6bb2c55d66658ee3b56b265ae4fd1eeb0c735cb3899d68dbbc1af355ad9677966fb49ddc3dc6b9d6bb4ce6a4651d115aea6635df73549895a9e99bdd1b17e6b98f133acfb3bed615ebb2fd2731cf73edda484a18e67da6651967350d13ed339a9745d946639668125677dac5da945798e44cb36b847b5c97759de7da4ebfbf))))))))))))))
(br 163 (br 67 (k 8 18 0x4fc7759ca33455f1f0a324d5f370532eca30d1b3a0c459ad5e8fd0c59c4f41aa651a5c9f062ca51d57c4c34552b4a7227b25555310cf372731f44d1b94894c95798e857a3f355748dcfd2176acc3147f3b52e6893e1471f23a7caf447a4d76fb054c4e5298a4e9a9da8eb1cbf11670a3a4983d9c2b2a8cbfb584498ac727ca77d8af2e6929823ba7a688a994d3d59ca49495ae114eb59f65a9a31d75bbc28cc550c57ce1949da54e3abb8993527cd123abd31df62e6b2beddef7) (br 61 (k 5 9 0x226a1a4c8994afb093344bd304b3899f6ef09f57a6a26a93659daeb) (br 55 (k 6 13 0x23eb0abca7384a9ad735146158ce9f1133ac7f17ab5a7ca75dbec24dc289a3a4d48b4fc7f15168a3a9f929909c214649dae6a9f75b2c52b1c226bba4d7657894c4d96f71d63ac7d4998eef) (br 43 (k 6 12 0x176359063f9265fc4ca1c6ccb11d44d264d4f9345965398efb13565889b2e3e7d94e2b506092b2d1f4fcd52126a90a9d3f0d6c9a6e89abd26eb16b11675c4cbf50d26999f6ef) (k 8 17 0x5ac518b6458d6419f65393549c93a8c2f4fe9aa4e6759bad33129495c293a3a488a9485270ba1cca49fabae10fb52d46b19673575b2c8e94ac72fc1153f96a4e962a316dd60eeeb4191626aeb294af5997eef05e95ebb899f6f70bb2876b2865dafe2644d438d91b50c7ca53136584c8ce314b3358af2ccc71dc6718f6b45c4dde0be7bb84a51779ac74a71f29fc4cb33bdf6484a9a7e90ca44f4ab91c891de52ef045a4a5aca55e5db8490962b586714cc12654e518fe23ecb494c12d53e778975d9255753d57cd5d6930a1976930e12a526c789a3644d43659131135ad767b94a9f29cb331df616a774fc9ab4ea9a3ab328cbb1fc53a3e55d66af2a6688a354af64a553a8a4e4fd217085d92659c7cfb9a9da9f758314b549966eb50cfb44cbf16b89b1dde4b))))) (br 169 (br 67 (k 7 17 0xb58bd9abacbf31cf73ec2eca7176d79492b5ecb37785796b7f26b575ac59a5c5fca6b5a9c89a8c25e52a8a7a5696259b5cbb7584e65689bacf72ecbf8d91329cd77da4c44e526b9de8d849abdd67db842ccef29dd65f98e7b8bb7d86bbac24b7f75aaeb32ed4346c539aefb49c7477a3635df6f9) (k 8 17 0x1da5894f5759bac25677ab97a8994ebb2fcc70c72fce12eced89a66f7226709d65dbec2aeb5ca455e52a1ad692cd43b57653be5ae22cf92d525708465da8fa4ad7518ed25290a2a8ea3ea1afc2cd21949c225645afcb312950ddabb7ca3ad715d494b55ae528eb1e265fd6b28d2b3de660f618f2995c4d334d5de2bcbb2cc2ecbf7bc4e3625c7f22692a3a60b5c29a269f3bca72cdf60dea714f2b44c5792e3b94e05f294d51d29894a3aa715a978dacc5997a4ad133ed3e57aec3bcb32ee524a64a9089aaa495484ad2bcb12cdda8eb5dd693)) (k 7 13 0xa38f926479dca715749e524fd218e8bd24e6a10e4b94ebd24d761671f56d3f53c59cad1357bac9fa268e92229d3f48458e3e9ecd4e114e93ca5d67cb2c2854a8eb1c21d4649893898eb474f944d3359bbc2ecef7da26f7))))))
private theorem closedC2 : ClosedState 0 238 (0x8001004400000000000000000000000000, 0x93bc4009080000000000000000000000000) :=
  (br 97 closedC2_1 (br 145 closedC2_2 (br 151 closedC2_3 (br 121 closedC2_4 closedC2_5))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x801404000400000000000000000000000, 0x901d6109400000000000000000000000000) :=
(br 140
(br 101 (k 7 17 0x244e130c12f134884fa5e9fc4d0e4267654e4e2bb65455c228d866b15db296a8ae744e5c2ac977355249b171a689fa4a6a535355653ba39764d54b9cc3421261a4e89a7c9ca9a42a8d224089ca9a910d45d58b149da469f89c95a97272c770a4f1f) (br 123 (k 5 10 0x1272a65595ea3c4c899c248c2d2315a85ab2a7b1c4da3649ab2cf09ea5296d75674fe2648e12bb) (k 8 19 0x1064fb3e4095aa32664bc9b9daec569c30b28ea69719a8af46c5790e55a447512f5793fb98aa8dce42c53f57d1c4da7e57aee764cc9ea444d69618f632be7e99b1ab8a7c52d5d57aae51a3699d1c1ee5e4be8f0f1a56358a4beba9eada5a95d54eca0f3774ee6b39708244bb96a374d28eaba368aa5a99933a5a463166e9ed749da173f123579565bd4e264bc87236b718a5a92f54ecb392970f93b8c24562529564f833a7d76438912c4b5294489a23ca155e53838cd49d976858911c48135896a729aa44b91286b2ed0b198852089f2bcad2e985154854d4f32f0910f54adab2a2470a428812466a8aa8c1050a2a8854e56a9acf58ec32fc84a4e9d94f27287a8f3b07151ccc51a8e9ea5f23619230d196cecaf267095d899cb4968ce57a8f3b1535352f4f673277193b2773d53d4b49e36cf)))
(br 132
(br 103 (k 7 16 0x48d5332d0346c28d866595e11e81245768d91bc4a6c595376d18e54d1548842d94b59c9419589db0d2b87c9c14a5a9228b1ec9381a364d88da67152d4a55daa45780f371185b99ca829495250a8e4628c9ccf5298d9271631f5222c8c234973394344be468fd153d818518ee4d9429165b1499a968d996b7) (br 101 (k 8 19 0x44e5e9492655a46a0a1c551235050e5f0a12ee8a7d1235353ea0a44690c357ecec5891bc95f868b55954527d1550a6c1a6465590d5e47d4ddb4254a1304994f88aa7d2228375634954555a10a6096b75293659c88fd06572718e5f94e2528525e9b943613054d4f8a727ee20c22c9037524448a5491923452855a21a8f943451d4954565646c7923e94d15659cb8420c4a95a439e46913e56a84994b899638a15a834936a15dadc348a32ecb73c89730c5b21c9ba46216829f26d2225e95ac34548d2d4a542c5) (br 123 (k 6 13 0x878ea95922b995a4f8c555c8c5154d4b54191a3f0314e5088727d362d4a55492b283234b58abb13f89a06bf25a4b52789a66b7) (k 8 18 0x2571348d1b237895b4a08a55d4b59c95a95c9c9e8ada09659ca8ae124e869138da46c5276a084e677292870f43455cad7609b97aa69d94d55c9d1f818bb1e45492f2ecc6258af47d2f3d8a93792f24c7b4095a4fa8c51aae4623c1d4452964e96a528a98c2d515939542044197ab23589151a6c5ab8586c752c55a6e5049715ca728cbb25a99aac18d0e238aa5498a7b12b8fa1e89a2a9ca6696a7e8e2829bc550d4e50f46d6e46d0f4552d61aa631c316cabba831f4dc2a63ea09c29bc54b74ccb2a828a95359e7b1b4b67659440d765f96eb2d153d16e5fcb495965576929c9499ec3ca9a569d9479695d1f6831518e4993e518c550d5f1f9789ec6c9e93d674a9d261f2f16f2da68a15e51f314314a730e1e5b53d55d3e9cd4caedc49e88130499d48992c9436751fc89432b12fd48852a481306f250cfe52eb))))
(br 134
(br 145 (k 5 14 0xf24f84d93e53902e330ccf87976a3d244d5417199e63aa45058e67ae499) (br 141 (k 7 18 0xb904abacbb9aa4f692d2548f35513b54933610b16199e2ce61963555853f53d4b536762dee216261ceebe32ccf30ea61f491294b930e8e3ac3d9eea999eaf2e4c32a6aac9e6b3926ac0ae29d973150b95192aa59ef41) (br 147 (k 8 18 0x6a6764f80c62b3baa9554cb3b5910f2a6ead898228c53d1f4deea4cb0f0fac8abdd40d6eb9d26656aacd41730f4ad635543aa8557ba96fa2899acaa1d8cabacad2d54509730fb4d34a68abd36b2175456b30f5566b9929a5361e43ceac6899aaac615754e1e95aab3558d4dace248aa6a5c8ceaab351853a98a9a90aa2d36b3810a5a2a9dd5557ac887d64ac93355a6de4248ba9aa9a30ca34f82ea9a60d550610e8327d57b187db0ceb14b97986e355e1f4929a28d865596e55eb219f0330ce35cca699f2b58ebe55da51c4ba9ef4da98975cd9f0ebb992eb12e658ddc51962c39d8a6ab33b32d332b263533aaae6a7c0e5f39) (k 8 17 0x2ec57c0d332e45d8e22e53662933bbb0c71a6630e062bd8b15f772ddf6e12929ccec61af3630aca82e32dcbf32dc226d0b61972172619c2a7a93470c7aaf435ceb2c0975a798963cc1a4c3ca5dc66a6441777530545a49755c499accd6760a7dd4c151589a4899b4ae3359b875987691d661d24b999c5497956116b9679ee5f94513f58d5f3b15e5b956e17185550f9ad7ca494327e7221c719ad1c52539505a55e55e558ab4cca34b87b114875f98f3b7593f4bd414d6164d4c51492c9456254134959184f2e165c7cc49d67089731c33ec6a92c6a5a2c54cfc26e76f7acae2186b19c27bd65915c4b215351d3f7594b593c85c68aa54ed3231345264514a5a6933594545151552eeac3cd44ff12a6d057217655a94439465f962c318e67ae44d586a98bf9dbae732b))))
(br 138
(br 148 (k 7 16 0x28aacd54ad43c9f069d48f728cbfc09354eeb225e5fcee8a9b18e678852650f2b49f719562b5768dabc2dc57d74d1718ac8d257d752b50d7626d7e49d97131535ba4ea0a929a9a94bd133e8a12659144c69c08a9aba95c4d2fa2899acbac3053f9395a429272a9369ab0cd4895204a11e45f9c6b531ce254d2b4fcba104142418b35321d2baab02a0af29a9773a515695059d4290f32cc73dd82e1) (br 164 (k 8 18 0x2b50f27d2b276cb2fccf2ce24e87a87354ed374aca3af31fba935cc94349cb74dd79c390b5654347d374aec62dc6916495925b12156196bac3ee769b854dd471a8b37625613066a93abc5646993a661591c83a2ac9e76a38792c4408ea1d4f2a32fe6a13e7d51447ac4758b2bf85b0cbaac26095a5090a2890214254dd5b1625611eec1214d22a5890d2acdd561152852b4729b1ee5883ca7c591d471c3c519ef2b2490b4cd2b43f6227cbac3f3a51d2bb08791855ab9) (br 160 (k 7 15 0x3854326753575352e25d836aaeb1c9d1f4dd474cea62bce19f8418b2e1245591c481ae84197633d2361164719aaa433ce34f8c741976488b2664e21873f50d5357535ac8bb51d63b49a40422c9f46d1c53e3a96212424d8c7148b1a2dccf1c44ddd67b99f61a38c7594751842a9c55ab9) (k 8 19 0x12b4cc28b555e55d54cec020d533b4deea4c95a6a4ad264e1d6acac4d56a62a6e226589aeda44bf526a6d2bc932c0863d69c492bdc996b2cbd33a2d8460932388759872757ce12c92ba1b2254d3f574c3bc93f5fcb9acb6747d2b6d4b3a3e95ea458cc1aea5791584186899d7272ea60ac2e12978922675d0cf7a9a562ecc34ee7f559787bb84b757d43a3d644ed325b9522773f5c55d4ad9151eb22a54f566c32d312cc90f0c3bacacbb176715c4993041c47560e46b25d5b128e990e12e6eb91b497f1c42edd638dc2a918670aff691d69907dbaccfa38e195ae6c20a7a7fa9b8aa591605892e73b35))))
(br 154 (k 8 14 0x48c19f392a6473b1774f564eb099565a575a8a5257228eeb61545504e25de171f272352aace4a99dc6c91a56624597122ca9b593044aa66aa0950d6cac4d5672a08aad24a92670b272364f5d64e53343e4e2eea3d342a8daaee74389a23cce47595e993d8e31ec38cf73b57c71add233482fd3d8fbad3326caf1469999f2748d3e2468db85271c67da36af2b29ebaea61c72717eebc49a96056d0af284822844a1c4f3672739127228e1f59142a6cf45aafd8729) (br 156 (k 8 16 0xd0acab89a33b535412aaad955685752cf65564bcaeaaccfe7614a2a8fb034ec2caf268a7f55a6965316824ed8995a7aa4c9c4bc97b154375a8293c7c2bccf57c67d0d919d9795264f230e21e6f2c88b71c31f48c50d33b3a7b27a284fdb5914b52a384c1264a527a97b2252d156a3847599e639a299adcaec7cb68fa3dd4b1b08d9ef8d1ef895a47bde6a630ceb68c9eaa0a5958a5aea7ea9923bc822254b2c89e428cfa4a93e28cc7529c58b29) (br 158 (k 8 21 0xd4945b8aa44c98a596c2b95e4372ccdd56519573410a92dcc55062658d3b4ad4193d6449eeac2a8b491431a7020d38166569b6ab21278793ea391395a1449174a1186708852a4613855ead152308d24081495ba9044beb02c2b63495e50a18e41ab47915a852a4e20a8ad12824de4c2d247132942c115e93a668a2d3593a8ad3852a0e2a48690668ac10939c75250d27a2ec4a2982550a9d2b6b4d071d8a9ae15a89949c2aa4e0a88b4528a93a5b592d2aeb86aa2d36d09f4ad0bb1102508a9e05474ad5942d358b29) (br 160 (k 7 12 0x12b5c547c2961d4ae4a7a4e51d7399044c82d6a94c528eb9c2e249fb12b1b1ab8a8e5c50354de42dd5f31527bcd642e481216ea32893dd54f48d4a4ad24ae889c6d334b44feff27c294d6291331b272a695c6eaa29a569043ae266251f7bdb41c4822e95a60d542ede68b29) (br 162 (k 8 20 0x12389a3f7962419532b91725497617254c2da94ee563464761054cbd5f4ee0668a56314b757e3e5552b93d644be4e4ccbbac92757cc15c6474910e4ad3361aa618e5de3cd14acaf9776715dc4b2eafd265e16e6198ee12cf5fac97e2edee28e99a7697adc3b96aa93145597e7b9866595a41d4c1ee9fa9abe43a7697986419777b0cb3dd63a9987712a6619ef6725a5ba86d109f5f996619ef2b8985290e97b8ccb0e1315f655a86af13ec492b97bae3e2b44bcbf32cf756d242b6926726675a269f266ad97eb3a270f09f2b70e579827bd4d3f939534ac5dbde4729) (br 164 (k 7 15 0xa3ae4eb42c58d2b2ce7bd569a4ad55ac95597c9c3076393c8c6c61e8fafa968608ba555752daa8555752d4a89f43c3861e938aade927969243529a96a145558ead52a461eec8d34c1574ccabad8983555aca565) (br 148 (k 8 19 0x2ce9fa14b53143629fb32c0a148da6695b038d11b4cd2b4fdb16054a348fa75c28b1d4cd8adac0cacbc8bb3f5a843d63a9a7e3aa8e11320e0656851558b4d5c44ff4a264d11c54d24e9fa3f85b69856752a62d64579367099d0d6479f650a3f855e54a6b4955a8878c2d1e3789302acd358b5d2ce2947598689e16bab8ab32d1678983debab1aaf3753c3debaabd1c2b499ae8c55c4d1b4aaf3b878aec4e6613260c4e5a44c68a56eb30c898c59dea6360a50f475c684aa267be94aa6a4a55a8db5313b5352db3b464f55) (k 7 15 0x17910b2de9ab2abf1348c5345d5cb0cbc9733b0ba98bb95944fe657244d1bc48b9bc88dcec719225da568190a5fc4d536109f2c451d5561af93f5556e40d5d4cd634dd3f5565e3158618abb5552b9d856d2faad35634dc58e5f3f0bbd569aa7d9da92aa60cec61b2e9dadf2b93a8e28eb918aeb49e3f59))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x801014000400000000000000000000000, 0x901d6509400000000000000000000000000) :=
(br 138
(br 154 (k 7 17 0x17558454d4b71a7658571674c166e665598675a7c21d454dec2197611225d54869d84a9248a9cc8b23c9338c9611a6493bd722e4e29487b9df195c5414a5834713332ce2185a1d657118769ba9595c4a94a5830f26694ab221c5b1c53714638ae4792a499d66c21875960b3b2b) (br 133 (k 7 12 0x33b290a72c47994e24691a6b58d249da4464ba49871305024ed2fb8a0c2a502498f28ca4420483548b23c8b5d54208e250da42d4e2ce9835d94861cf589485732b1135e4592e58e419de6586b6188cd85895d471305269f1d67b99669853b2cef3acd3548b23c890a77454f6324857347) (br 148 (k 8 18 0x1552aab296fa92caaae4519030a5479aab0e4faf257587555793e8eb38d6a55579a08659d44595e5aa7c57c3c4fd434596a99caf62710a920b228c86d0fb891847b9c675ad4d3388d427d2a408b53e87d1d6b5c4f1454cefaaaf284a825d30a4cca3986abc85674ad3baa8692a71a2132b4fd21ac89f2b2c6af32f30e8a4feca484ef3dc670b7464d22c87d23c5954a7c9da7f0f2aac2b532bd8a145496e408c512f54d67208812cd542dd69a9ace90c3cc8b0ad4b02b4cad0a1164dd2164666a0d5499cacbb9d0a931c291047159cefaa8ef33a7e29cab2bcb719cc34fcf73be8e44ccb8784730c8f4f8aaea581565451c656c1) (k 8 16 0x1455e493af2a9a56aeda4b94244cf22bc89fad7334aeab5928a48ad2b298e87ae3192b28c92b60aeb3d2f29ea32908a9aa8c496b95a1eb29895a6e3454641e7121e6e22c9535523eb8cf4de2baa9152aeda509485194f50210a60ac3332324ceaa0c68a465639db0d0923254972aa90a38aeb692e6b29fc52c47eea99a96590de7b94ea9aa86194f555fd3f4fac8cb3bca731224ab254d543acde8496a53a7c9996a7b94675c3d6f2f1962cb6130487e268a5a565566aa5564263d1f9e8eb3de77472665acb797a4e908468e2b9424a911f4ccb254a135908554972b724d3e2c709174a92c75924d2213ea90a4595e41bc29548b234a4569b8897a3f8523e90dd42c8e2c11d699a7a8da6f61a389f9dec11df750671650a2e85d28e3521522a92ea608d4a45520baa3a3e91c49244cec2339222c9a6ab41))))
(br 132
(br 123 (k 6 14 0x10fae90255a9b232468cc0c558a326cab91c4c4a449c7d277d95643cad53646b7129584c15070acaaea1354125729a2aca2723aacb2951d419e8ad2469ad30b789bbc5752b899a6bf) (br 98 (k 7 13 0x31d4132e463be8f3911b9cd949794721e3ea090f2dcc791d1459d590856261f913c8b2af33962542285470c789a366598648d9d6a57950ce469aeca51923e9393e1424a8d3299c92fb0cf447d1948e8a21589586830d) (k 8 21 0x465231455b50dbc897d14b52691928a8ca4eca504fe3accc49d2b53a8f3d12f28cbfa2aca15a95594352fca5ae9652d67a2f221ece177223067a5fd14a296b4d143650791543d2b4c14a8c1b2d74a5498aea7a2956530d2779105911c87d91e50843d9c2ee453d2fd274528a5ad34b1d942b4c14aaca1a88b5d218550d4452d4a5268c10a69e48728cbf498ad304874a88b4528a85294b521e3390624d3ec6aff652b849d743294f4528a852949cd94c20654989eadb39645892b4c14a88b451674be8a85126a6a94a6ad4142939c93f65359230a123e8a4294a5aaca933f895305651395feca5a86a248ba56cf4eb2924616f2f48ef22bcb72fd0e12a5f8bc9da8e91d8c5fa1d2624d41868439273d3a84bec6cb3ecab21caf2dcbf3ad4f1f)))
(br 134
(k 8 16 0x9ac65234ad21097d1d41c6b4225f47506f221f2f26b27506caa728aaa86a3a92a9a9450d5552eaa2cd4baa32909d495a3ac44ec54d059691a36282cb24caf8194714158cedd658d2b69c7c4ce4ea7a3e8d8612c443d1fa4a9a59162692b24aa8a792f258aa4b292a52a6719978296c44aac4b4975156928c9d4619a9494854d5e519294792f254c3c99d1e461a4a9a0b8c536f2b2ac208148d14852e6d224745ac94d515238c9474656953642515592e41a6d2c0ac2acdd66a23e5cb1269a0b142aaf262a323c8612c42c6928c8f254a46c6465213a91b47d192eb495046199721146549823d1466092ca4a82591965057e61a4448d2f4ce928ca4275a39414ed374bc9da82a2c7d274f9795a4a689a58aa6aa29ab9164792a6570b)
(br 140
(br 154 (k 7 12 0x2c2cea9ae318a53a3ecb30c5754fc790332d0e4be6e4bc1916d3727d8230c99d84e21639553d5d3169b470c72dcc332d82d895d4a565388f74a69b0f0a3cfca3c6d33576c251ce3122c54f69b7116a28ec3b0d3358aba2ef5d30d3353d3b62933576cb39) (k 8 19 0xbca535d0cb488c322c8793ea71f579428cb2bcf72fce331caa11691da851d0f97a5291d35611716e646c4ce6ba24685a76dad371ac50c1949295e438cbf3bf4a328d2b1a6ad42d71a25e91a8e87b142d65eb1a6e542689f51e52103719de5f9f4651a562528a731d036358a15962cbca68e260ca5234e6bb851396358a528a5272c5656bb7d2521f56233a56ca6bb6d0a7c6e7693a5252e5e9c83deb2a698a9ccbc99a9329aed942535d3a84588aad1c4da9ca9a4e44594f956152a0bf31d2240d34419623bcc33a93ec11715351391ce56a2449f2473962cf451dc65595a4ccc547d9654da6a18c5a3f4750cc52445b9de61ab4a9b1aafac2576faa6ce64609158b0cb51de9f962b3ccd1f2f29ea8699ad661b8c61a66c59d899a469129c45986ad1334851fb194a9f0cb316669da6e8fd1e1745))
(br 154
(k 8 17 0x87a8e9edd4d48ea9e9c54d082389736910f5ca9a38aab590a3883a9baa9a5caa41e58a6657d0f262a3e47e75723147538ce4294b56161e314b53deaa0e210ad43898b2855b108c29f4a5aae9459e1e48e56a3b82daadb455769a0a92a87aaed346a43d2b10f51d2b2caaa1eabb4d2490f2472b0ae58d1cba2da9ba930f28aaecac1ed54162291847d87aaa5dce96d2dac2f045a94f4395d53cb65b4b590ea41f57db6a6661b0a38d6a7107bb72ccab35d34229ce95d5a78255565d494fc296aa19c87d66493a3699a8b492723aaaa9e9c58329)
(br 156
(br 148 (br 188 (k 7 15 0x27a8784a3a8baa1194388ea156aaad2aa7d294568fa52984c10cb1869e0cec550e66574fa2a65bbac5bb2c65c8d4e2777d51d23619e40b5909c50a29d5a2d4a7529553e8c34cca7294154a5aaaba7d3c8752944d1541e9c45d1f4b5508851e5823928a9e92351ea618b1318b232d6ba2bcf777a7e59) (br 80 (k 6 12 0xa331d3f18a4aaca52aaac3a2c48d464ba9c9eaca1a7856768a24eaac30551a52a52a9a7d18644d8eb52cabea8a4beab33) (k 8 18 0x184c56b4a75670a852d45b9262e962acd542570ab68b1adc93176aaacd1446e9e5a9873d18ab295dc285aadc7d24c5daa8c39e92329ca3a46c32ab333cf0415930f4accb16ba5041f49f25e95b988f3171e1163083234982953a87d5054b5d47f0a47d6a2b35d4ceca48491ab28fe168a22c48526254ad5b94abed04899de69e1c32d8a7bd3c779d6a9a5f33126c32d6aa3148f5546291b4f594c32d67a7112f44c2c98234a570a59c8f3154a5a95d12a4296ab71741f6ba5a986609629314e5aa96aa48caed56fa0c23491f2cd5682294c118755ac83cb14a52d45a986a7abb55b68c5159b98933df1e0c234982953a87d52e1424d7d2b4a5a08fa44cd3c3889b14f7a7987552d4e20c52973b5db28aeafac52fb550e2b55967ba9))) (k 6 11 0x5c4296f2ced1559534aca9258af35514a628b95254e196a7bc838c916294b5d3e857b158638cb15aa6723071136aaa298a5c962676f341))
(br 158
(k 8 17 0x17d51d710e254d06d23c941bc9415c991382c6d057da48a92e57191dd452555548af28c8f2462e8c2388cb455cab485a923c97262d34314b59589520c3fad479aa85bad4791b48d4f9270521cb6ab50652d71a10d144fd945163e0aaef93d558227caab0492554ba1b4af1c44592e612a42a5167d94e6199440814250b12a516309f653986550e2589022ca547515d634a9908559387120495a2d54aeac64a963a2aab655695519565095e95b1594b2aaad58da6ca561)
(br 148 (br 162 (br 86 (k 7 17 0x1fd5e254a5519c4428da1fd1a11643b8cd31fd0b21652a8ce249082978c32347124b048129220852bcac43f91a2a94a4ba8451849205824b864254251b485518619855e5912e29e5e214a5518b734dee3910e5195e5b9de6997ea9) (k 8 20 0x1c45d626f32157460d242a4b19e50a29e8fb0bb107b8938927a68216090b2c71f49f1a9f11f1fc9342ca4af3211de2dcd23ca7d0a165492484596bb120ce220f1220d83552aa30d2f38b22a488b13e9fa5ec73bcfb30ccb1f6d3306162bc7f3be462b6a9a47412d4fb8fcac4ae3e53c1c71291de52b5564347147348f254862e458514f59f2264782566aa590ca228c23bd672c95262de430d2614a49d9d4f47d85719ee15461d543d629c42a4714996e918876218b916147b9c6629641eaaa5a9c4922e9620b23c90c548b277153791793c8b2c526632df65dce838c84b12932f3dca7977121f72b242acd6c7dd9e9a5247dd9d2f3dd830f)) (br 174 (k 7 15 0x59e1f656156d13b5261e85d544ec999eeccd04899a687e26aab294155487acb895670a556da7103f8d30f48713c530a276a4c3eaab2e74294211c5b5d28a5c2887a9563b284be1e8de15b513f2be1e4fde58b4d1854aaaab2b0438825c830f10321aa8438e291bec309823523c519555792e594a825142388c2609d4608e295b2952ad) (br 178 (k 6 15 0x7ba66b3a7e97a92ccad218a590874b0f63487a0ca4a7f630811650aad25e50d3b93ade16abca832724ec1d8e923dcb543d0b0a650b4b499997b21650b6333b38c12bdde59eaf55) (br 182 (k 7 17 0xbcb4ab5302d2e145e54142b1452438a56acb22a4a8287d34ccab2d0b52c8a839d2b642de899b0ea7921c8af285b496321f6955c3de669bc874a2562b617332929dc3c5050a56c871a182a6b130f292bc85231cb73ecc338c856b55) (br 170 (k 8 15 0x5251f2929589bace4b2cf8353ec61f7534ad67b494959eaf0f173b18efcfb169da9e58ca9a92979df3b53e162ce7b982ef4ae27331374ec286d2696f210a972b44dc6ccc7bd0440b0c7bad6a6266618f71c90eaba142dca55671a3d15430d41568875073a60ef4b5266bce96922ad3b15ec377c9c3094934991565ab5e4f2548a9aaf334ac3a8e2258ce95d0c42afa5b85254d07622c6548e37ba146a0755657d42d0c1d52b428534124841525792e82d4e36907f3896b7d10a548f26856932d8f388538d12f0f4b5c7aaf91054ab285c6afa5a8c6d8f2349a685dd0a4a953692ef7d6a5490104ea41a168653e66a6a9391ce838924b120442af22eaa55b21) (k 6 13 0x28722286938d01e5eec8a26ace04a3e650a0f2fb2974a46d6309f56563a4a8289acea1c9f1b8511e508a1a496f4fd27c289fc3ef20e39155c2928579daad4bc80a34b0f2c9a5b193fa3a56c5)))))) (k 8 18 0xa3a6eb9524eabc98a85a83750792953342cb5bc9c41413add5725492aad12f42d7231447d5a41a1e3694a6106d56ac4879224f9e44190f5c65ea3a16392162b49a58aa6f20ad91d0d2b179575715ccbc6909aa9627223dcb142d23a4d14628bea83796268a2934585db45c8e25a5892a7222c6934d02917461115624097538a17462a16b238cbd4d3c98d684a4ac4d213347cf742d0a2e89b791492a96abcac55208714cc23489a1d6659754d1ad606eac687a2292563495e452562bc90aa93168355)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x801004000400000000000000000000000, 0x901d6519400000000000000000000000000) :=
(br 133
(br 148
(br 117 (k 7 13 0x4d42d4e2508f2a533aa69f4539795f845afca721cefaaa0c53cb53456b2e8689325d1c82d48e4b94ec728c90946c3498c729c51b0c3c8ae53afd4a2648b29d6e27b559aa7c4fe421e52d4fe5e4b47989a7a31268a936314e999e53f249211e53f4b4ba22651a429fa956d22745a692f5753fce9454d582bb) (br 147 (k 7 18 0x9aa92bc97990a94674fba929a2d5659ea2a33ccb28c7d26cc32c469afdad28aa4cbd3d44eaa2c749484aab5ac1a2753c68b730cbfbfa0cb598630e465b8a4d354a17f1321cc34d448586a52deaa2ab6b4d5232df5248ca51a2a4a6b55cd8b5a6c65a1d232dc25d4641a94c3c68cb2dcbf22c61b1cf7bfa7c3ed6d208aa31cd32fd13a2863dad23619812922fe43551a2a4a7f652929fcb4a9a929fd154aad) (br 137 (k 8 20 0x2d4c5176569062648b2d50e31cef2fc6997e77a1c974508b4cc41a668a5f116999a2411161848b998875a9a25505fb1ce334d16229455a933810d15d85b9525f9c68b184a1ad49196e41a6536691763a95a958d3b5863cb5873048b498d391b0c5f85fbdd632c8ef1456155557471535ee9691660a04638f7ce9838f1161fce260a4c63c8d763dc459ef6b2c67ba4c96c8d3e3052d535553a9067d03e96a45a7d8e116c71eca324d5a959065585a9169f4bc22e9e4fbdd763dd2d5f88f6187bccc27c833e9874513e30d772d7788b718ad4acbb2565d985a6a5) (br 97 (k 8 17 0x13f46d2f48cd0afa40a46a69f4316425fa9411ce34f869e1da120d5a2c53328d23484a4cbcb4cf5764bd5b55d43aa8cf2fcef0bfbd96a65a4661292b1996ab91e5745165529334fc9734e8b8b2e22ae479589ea436b27b7d3423ea4d23296c7812929ea464cc8325eaba6691aec97aaf5517e77cae8b7713d0e4bf486d6556fa3156549965919212fd4a16abb20c5f9df2b13e5d9b35aca595cfc34e429ec8c2b57e58cce8b6d13d484a3146779c4c15d8ea5693d4844184eb1b59214f6462e2d4aed7f5566a4854a294d35ae5f4f27a5f87167485304ad28a39be867a8cb12fd3d9a95f53ccf27e96cbd1b2fd4b3b) (br 167 (k 5 8 0x58d551a6a4cbc5ed575da7e69c845dbdc2ecad409559a96e4fd4b3b) (k 8 18 0x2ba8b3ec419762d6fa498bb5ba6b452667d916514c15a8b5d49544ccc2459f65a8ad4cdb4998fb9a96e409a43c93250b164d85d1f6ad0f2548e2c59378d6dc91937a95d9062ed3e1de679a65f97c285ee2fda7771de6797e9b9592d34c97ace50def7725a459ee9baa899aae8dd54992369fa0c71afead1165aaec5db26bdaae9fcae7625f3355d3f4b4249023895a19e2dc9369c84a30f2f72fc965346220cad4cd16c6a517e136471ecef2fce34f8e341897a42711759d535765b5551c485304589465f9ef350ef23d76418ea811824ca4c1d4bb519c606230a8c419e44f99e99aeca92d4e228ce305da56aa5a9c46a2d78a4d52d3ecd12e9455773a27d2b428834ca96767d038982814d4933e9324596a7d91b2d53f55c2fe562fd3e58c8b4fc38902f734d7656d154a87))))))
(br 140
(k 8 19 0x395344093238cf71cace5f8b1a64a712d944fd1f5d93e22d22c51352956a2d70e26a52ad4fa458bb2dc568a548b1c7294acf32e6614acf32e9e68cec0a4a3d0d316ca9ad16662b4719a6e5b59a24bc3f90e3e92e7b9623949162b4cef33e9eb92ae55e669f84296ad895b3d57438d8a5ad34a52926869b8929a9edf450d2f60e5aa49499ed96c6307716256527b3bc091b1de63d8c5f9df4714aa1ab6ee0bf9dd95212ca9acf4b1b684f6664d6428da7e6722ab2944b3a5e909f543a7847242b3d344869b890b458cd49e97f6538e8ac3276a18ef59e8a4cd374b6baa9899286ad9e89ebdd3f14a9196ebb246d096eb5e3490a7f4724697d8c51722ccab69a4fc30ecb2d28e72a2b2f48712143c7b425bad72d1434c8b748f6250d5b3d2db4db889eccd3b48d2f346fb13)
(br 144
(br 164 (k 7 14 0x16a99a1a9ec9c6768aa3b0cb92daa2aba556f29ebac08151d23294d2add8cb92ab6d61895dd4e5163550b95bc564e49d6d53d0d654a513e86d55d741155618c3588a0a94b728323102b1939955543a8cab17589130cb93ae7b4d) (br 180 (k 6 11 0x33c5a8ea8a8a3d36aa45572b6a6ac32ba9ea9aaa9715566a455355cbac534b9b193d50481958b713db0cd6ab2717d161aacd4b7938911162294e9f2edd6a9) (br 84 (k 7 12 0x19515b7d4d5890ad45aba0e256ea68253a66eb2baa696aa08fa99c4c49d415358aa51d615a5bd5446a86cec4ceb04a42a968211646d05333aee3791415854d4d53e5e6e24354d1e94129e8e27e5645506514fb4555ab9) (br 196 (k 3 5 0x57451d86569d771) (br 92 (k 8 17 0x22a72d8545434ca9cab098a9ed348ae043969a4795ab121a8a91f9ee845d69a9694d2b5b59e961434654f4852b68a15b4572dc4a794f606e2bfa8a939cb3512b39563baae223e47dd4e5568e5a6971cea1b4128a686e25c6da868a13151f29d9530d4f9ea5a28b71395479a88517142e74ada0ea45850d4b442d14e52b430d4f9eea6e260486dc49eea742395a94556214fba9ca56a9ab8cf50d33aca99db8ea6825c4e5322b0d1e6bd927a4f50d67451e2a52a9b61dc8851d4e50d45d28a72ee4588eaadb89a9395479af2425ca34f89fa394d4b53d684b150493cd52228269d3d13728b1454a556e6456ada589454f51503094f4766d63a28a77287f61e7a8add48a95b9da0ac209139485a2a7abed844f86bb167423e47a2ca730cfba2ab6e379) (k 5 9 0xd0d14553949ea145d14aaeab5611227587d42861923612e88a8eac32455b71))))))
(br 134 (k 8 15 0x9f2c2a95e44cd4f8da5f4918abc92b4ca92a512b639de67841d8c2658e7d9de559a69151c639567d99e698f72ba28cfa7ae48d999626824ed334fd635152d48d2fa49231732dbc896a2aa325d3f31d1b4c8b1c553f53d1bb4b0caaafaa09472ee6a9d8a397735515415566e1837126661a6aa0d245f9064f92299099b8a922e8f258ae65a5053f4d44ca932d8f861454b10fc875dc7514966479264b9b8a82c6941bfa44619a24fd6999a9ea0d1c2fe7699a9e8fd8e36eb0b1a4a2a9aa5a59458a2ab2d26aa524aacd52252454ad355b092d5171ab184ce242af156d4753166a5353fbeda65727) (br 154 (k 7 13 0x162b2ae48faaa5dbac72a92aac9c7592b5564e595991c8eb25562990c593972a915dc49533b0e5244265a747a789ed24b917f45618d4dd53330499d24c3264c49336914f4ce92b99d8a31323c989549723ee932b048aa5992e6c234d33a4b964e264c50d23c9525c949248e219ec24cd1c2dc9951ece9f0f296aedd715) (br 150 (br 164 (k 6 9 0x27a58dd4bcc5455cb991a3f4528a8a9918dbac8a94a1cac2c8cb714ea593893a3e9f75d0448dc52dc812c64e49dd74d) (br 160 (k 7 15 0x50ceb49c3decaba98a58db477a5672cf4b1a5672d845b47116e4ccf7622e88f3ed6d4f55a4f571636c3a931a8a9626156b2dca551d6d3dc5d5ce2489ac2394d14fe4f9927e4fd47344ef394b11f849a46a3a44b1122528fe51128e5a194e294614f45cc54b14c89f9a277dfd6351c38e4e9db949244c7d3ac238364f9eec78ba2b56e91a8eb92cde42b4c58994ac0ac62e67a588b7296762c68aa9) (k 8 16 0x372e5147b282391e853967a588ea628c33ecd1d4dc5950d24893d5b572244a51cab6ae6c293e64344c35dd453acb298a58d84b8e65815cd3461aca295a163df65b955b5aba1cab163515186ca9f6a396eb5ae6e3891ca91a8a14a9db95811ca77d16ca39444dcb6548d72b18899f4394baa6ada56a4444d222c4fa990e54fcef89a3f4518f2662644f665ba8f3b132eb1221d69129cb7454654ca8a9d964a28913147795671b962627f4533d6b8fae6e37918a5884ca6648cfb132e6e2a9))) (k 8 17 0x5a5270b999875ade4f490d2396d2a4d542c6aecbd3d75b025c8994cc4fe667bae626624c35a497ae68a2e4e5a79492e49f9caaecbe762775d2e4e54fd535266e4dca49265ba7f3b8d8b3e248d664a91522c8d2cca0569524b92924c952a297275ade4f4116e0a134532ceaeb69624792d779276a293334d25864ec67555a48bfbcad24cccca396e54af258cd34c8f32f758a3a6459664692a4264591e6f3334ae277112b49f52c49a9b096353d814ed2712734cf42579d2eb1238d1459b482e9f4ebbc8b0de4f22832f51ce54ed274ac95d15737d)))))))
(br 145
(br 97
(br 148
(br 144 (k 6 14 0xaba928d49cd31a6550aa15094a695a9ca9449c9ba2a14752da9ea5acea9a42b144da4eb52dace9919cae335) (br 137 (k 6 11 0x1de4da868cb1ccb15e43d8e5ab8cd31a66389f31e8a9594a5aaec4ae8a3a96a96ac487a4e459a627ca34ad76c5) (br 158 (k 7 19 0x551a5590a724c6b2c4589943c902050944556858e05494ec650545d92625609814ed2d4ca7223cfb1acd328d0b4510facada348a1d4d7b5c4ef14349a28593bc879046942d9443d39b28d22a9d428b654b672514692050aa6b148ca4eb524f35) (br 179 (k 6 11 0x21e875348529438a9a55d1b49c8dc3d0f352d4c5127bd8bb29535ab96a999ac5290a5a852ce5714ad0f9a963424ea294b55d9396748510ab6d3442a12592858aa325a5366ab1) (k 8 26 0x10fa9a562bddf451d52d133350ea87b14286932ecd317649e7e8a176ad4e70a2352733ca5beada21e9329d45a68ea525535b50a96aca53499304714de6a2ed8a19e8f5e4a150c753ec77936a714abb042966729593e5d942c55190934ca6a6ebcb167d1a651a84fb24f430f2c50b8a310f3c9a25093560a4c4d1d43c8d268982bb2f29bb8cc5128a123d370af4989a3a94e71e2c4668b793ed432564f90ac519885315654b495cd4822bab8a8630693451d48529268ae277adaaee14aea5b65314315439ca1f35278b18b6af22c6d19ebb34d3313e568ea3bd4e27ca162976a335869aa6778c1a4a5649e87451439ca4e87cd49ca9a42b150e2a6a1ae2a4a57451d44ae9a4c9829bcd495b156359)))))
(br 132 (k 7 15 0x659422da8cd96b2cf15baca4d6f233470cf51855a3a9c0eeaf23d22508aed6571594cb2572d464f2c518b3306991a8cb3d46272cfbcadea3a662b32d5058b6718e69851a6c5da56d327287c9d19678cf53867b4d2746666a3899d150d4652d5058b2f16d466ca596f228719a389b4994e2bb652374762a1c6392b62a8f13) (br 134 (k 6 10 0xc51c7454d5410a167965718b14bd2199a8f492b2a3a665390f565475892734d8a6911b5dae231533b19333068f1910e53962459a66785d28ca763ae438e5e5184d38eb215f454d4912d56299) (br 140 (k 7 16 0x679c699b2b5d272ac92154d5d6357938e9ac5214a6ad56d0abced27a6a5e5893989933316b3650ca29d0a1acb283249a3d435a881d8d274cd394855d62cf45658ba3858d66b6566662f35970471e2e7aa182ed658a51caccccbc92163d1f3d50cc5d09132f2e0b173d3172a15aa3a725dcf51317667d6489e7433ef25291c5267aaca268f31543b2890b157938d65a6d143153d6a5762cb612654db8a7335) (k 8 15 0xeabc9495be9b752eabce556d2ea850a1586b2588a3d64f21c95d28ed35c959bcb14b515b9c85e58b5bac8d25c8791a55915b63ae5c62b25cb14d353e8e2b69cb1ae3656934524e42a929caf2172a4b2a4b53e8a08992ee28dce58a5acf4779a628c3aa569cb4d431a66393695a76ef12f1fb56a1c9d9e26c99bbc3c972565499cc9dc612fada7a95956ef26d4e5654314abca87391e57650d2759562564959c4850a1b8962d0881a56ae92c65aca9aa0ce448a5620695abb599c9244893e42a569cb324ad764e4853c9a433cef48a564fae58b2d15b5882c3593c962979735b629c62dac29a3395c4bbb2949998bb43c2b293d6d97629c664743390b3d66733390a7b35)))))
(br 132 (k 8 17 0x139464854345d559216f230d1486b5ac5030a9465394b5122509d71a16342a738565451d0fa6a73752d4566f669d16f211f5c52287d150d4649ccb58b2f0ea6285d9a64d996394c38d3165e69087d15755855d4e487d3559bc8ea29b454371a2373962d4c8cb6a2ea9ce7c96ed4b6abe8cd1c61672ba9cb5d24e75bc8a5244b539486aba75c684a5155d1473910b2d62a7c28692284d15e56d28e8d90349a6842d26b2536322bf39273194eeba2c72f46559868d2adc46b4b5f09b9794799b4ad31eeacc649cdb4bdada61a289b2dcd349d6d968b0d149cd750d272b0cb51962d945c8992e56e5499d4358a5acbb39565634479525cb16da524e593d045a98aae8c51a5ad59553acb224adef29) (br 147 (k 6 10 0x32c9e9413465a8ca43391414bcb196a6a4ccd18ca444e51614a6b3bd462a5964da7c28579536b2a4a7252642595214f5598cb945254d90a6a9ea7232e530f) (br 92 (k 6 13 0x51d1b2b35d4f47d9064d9c669abaa3d142c5222c68e4fa572d1413468a8da5b390aed651b90a9e9dcd431d7351df645962549368d9a70d13ea3a7319) (k 8 18 0x2b290aa7795046131565283394d47dab24c952a4a430d069566ca4f98b1912d3dd3e34aa690a83292ae4a4aa27cbb396bab9a36a39794f535485494e4b2a9a9ac645267a2c6427bca541a29192a499ca9194352915243e528689f245473963345c59434d43ea869aa1b452cb19c09032525557573176a9c6d4727a53529cd9295c54d3497351ea6b2929a08672ed6345b68a92dcc534c4b529b689eca74b4fb18e51a6692564d9f65da348ca6a62a7cb298a9ecbcb150481aaea58bb396bab9a8f4facabc3153e5491a588a9a08a0963294344fc65362ec314b14de528ca1a9b348948ea62a7dad114692c5413e85498a5aca5350992a55ea4a370d2371943855d3946d5f19233354888c93994a7c4aaeaa59ee6927294d054b3b)))))
(br 154 (k 7 12 0x2ed033ec51da695a0651d2b43df6b913990a2a4cd654f515ac94927a8ad672a22b59c591945487a1a8ca7a8ad66eec305cd961a51d1f908af2e4f78ad149093e485ca87a2a9ec9c7da565d9a68d92d46c63a865d94671a36af9d93b6254f54c519c69f5282be1e8ad64565465aafc87d9cb8ab2a2c853d61869a0c9999d1b1869f1c665c3e4f29) (br 157 (k 8 17 0x394a4a6e2ee7b0f1599c90956d335253987a830d21a9ecac719f71f2aa51565576e264461a6755ac84cd64aeda5755c67a2de83151a2729761de9f554848f254aed39868c31ec9b28ce32dccb93cb496a4ea592d999ca52d3349dc62ed9719149313535756320e1e7b98e9984ca5e9e962af4cc294f235a7ac76185ac3d2b1329f51851b0cf74249b2a5964546755d634b53349d477189ec3e3612b4d9de5d23652986579c5762a677de5a56a446ea677a575513355587acad2b8af39d28a4aa124ad4a5ae34959df7d5b446ea677ae3650a5594c584a3e71a375d4b67329) (br 160 (k 6 10 0x5654514f5ca8b2128b2b28a5cc7c5cc548aa3f0914a9c96f27236c4869b0f1f26d33a285a98b214558610d2d23665ce49f93862aca596a61329) (br 163 (k 7 14 0x86a729ea428ad1434d4390a568aa1e8cb0c81986959f6b911547da6619f6526560932bda662c7d2b53607091c628d33215154649593e8b46d0f28aaaa2a9caecb5619150bb8dd3d591c65da5745578fb4cc2668b2b46c9cb14b54561329) (br 166 (k 7 14 0xa49525ca8b210b929642a49caa2c9c524b190ce52b4f481a9630cfb52e1f09172a28b793a132d296659c71910f4668a33b45554b53150f4643e94b1b6184cd5b418ce4ce1ee332c5553941b4d4346e4e1df3346e1329) (br 148 (k 8 23 0x8d917391a6bb27c465a6518fb4ad33675395d9c61f71f2f72f28d431072b2ec4cb4d5e25ee34ac7ba5efb32cfa256af46457aaf1f25e959465dc3d0f4511915d95abe8a9b12b42b3a257454b71256462e76721332b27d9d624bb8a89b146c587a324e54f29636c30429864cb1345313530996768b2f16a615a1625c143d3d2a7a914391264d1a2ae2b6ce537159294d15b6729e869a95335d28aa9c565610ac4933454b5374f5f61655dd3d2b55d3719d428a15e4d19c933454b6660b59c9773d8dc245ad5b69a661de9b5184dccd5b7199634d3332d1b186658b3539c93e2f64da8aada7ae332e1f27) (br 172 (k 7 13 0x1452e44f54f4e606a5c9d3705dde45dd94b13168a49e929cc347d8fb2c68a3ed2d53c38a735d5ca4e9995b2ab334b5865e5a3210c3aa8af30cb9b9a5a8fc54879ca5dc648ca1a96a8a9e92b8a869d2d033ed0e2328aaed7143ef223eb0a2a95a1f4554cb0cf539b190f4b53d4666f09) (k 8 19 0x26cb92c66926484936779724252743d0d4647da654bb32c452a32812c640a4c554b94f6c2b4a928cdaca4a7287a56939495561a51591585558a899c263222b4590df434919529092e56e4652642515465212128aa3290921529a6fa2125d21471408a29737d20563c525aa490d4548aa4f45486fa4254f49d022724cc25262667dc24b95bee45f4b72964e1535ae92b0abb3d435154b613ad292aeac2aaa7a8aa5a8c969575615250d55521466fb951692968abca9296a728c8a2c7d2743d15465398485e4b1a2c851524f190cb54cfb8fab695a4e86a2a8cac309bee249e9792dc86dad7d1f69c96a61c8515a28bc96e90a2b45bb861ad7214f5194569e05bde4c58fd1487d94a2ac2ada9f0d16f154654926e9cab6a4cb61371))))))))))
private theorem closedC3 : ClosedState 0 238 (0x801004000400000000000000000000000, 0x901d6109400000000000000000000000000) :=
  (br 118 closedC3_1 (br 112 closedC3_2 closedC3_3))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,false),(135,true),(103,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,false),(135,true),(103,false),(136,false),(139,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,true),(139,false),(124,false),(121,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3.result

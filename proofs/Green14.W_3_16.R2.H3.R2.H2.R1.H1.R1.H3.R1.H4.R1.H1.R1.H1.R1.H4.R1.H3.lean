import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H4.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3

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
private theorem closedC1_1 : ClosedState 0 238 (0x10001004800010000000000000000000000, 0x881d4809480c00000000000000000000000) :=
(br 129
(br 153 (k 8 17 0xc119c99276c336c4bbcc9f94e5343f265262bea6aeccb16cb9485b65bd2112e6316a9961866a6ca730ca32d497799fc24cdb1d4a7adef34ef4e36cc33cc7e30cf3a38eb11926ef20fe6ea6a42db51d3b15c931465a92ef3afa3c18c8f0fc4ba649fade47ced8619a4bcb4671464bd4462cfde61774f5bcaba3cbb8af3f6d93c5d94eaf9325988f3043f8c6bb32db6a38b39d95f23d3b5bc632652611ecf98d866f11e395354c8a57994626d1929b35609664d48ca6ac13956a09b9d8eac11ca9da8ccf902f36289f9fc554b45b13f218aa9124a790b6c118a3aa8d96244791fc9728d729f) (br 163 (br 98 (k 6 10 0x28c9f20d351963d9bc32c8f3053e49848cc6af79a9c6594e51a7612aaf28de64fad44b5134fa4649bec1bc8f4fcc69d87f4fcb534de6c3) (br 90 (k 6 13 0x1a14e46095e8da3a90cd4a6aca4e5598693d4e6ba4ecc39a8992248a2ec9e5649a9f5023693f191967987f619d7270c146c7f439e743) (k 8 21 0x793eca490290b4c4dcfea6a3b512ba9ea1a9ba368ea34908cb86c9c1be9e4c9f614690d3d5f12e5d9667f1468f4fd0e2cccb2c6995744393d4cd04a09326f12260a9c2a9a648bed3e3354d2853b11e9fa1c9919526147512854d2de4869e9faff3b0fe9961cd4699f634d190af659826998793198911fceb59ca3172af0eb5215f3a65ab9476a257d4d3cd9a10d93a329f2beacc8c9ba4ef33a89911a8c932afa1d2330cf30a90d2b3516a443a9aaf9e7673347990e49d3e751290d574aed44609725d9d46a56469104b96a41d544cd2464665a939d48a2ba7dd7d5124cc39ad9415aa73ed9a3e87d3ed7628d191e48d34c4fbeca75c814cfe3791e9f98d3b12e69bccb361a941fd4629da65057610e16a9a4cd456727f3b61b949a87f2452149c9f24ef35793549c8d60874a72349f423d0e49bed7695))) (br 158 (k 8 16 0x12d25aac93f8f2c6a9b3eaf15996a421d6acc65519195d9d951314b58d8b9bce874f16a29a4cc8d1b50caccee9f7f1355767621cf3a186f29e57cec56a7c3793e9db1ead951a6b6c95a4a96a42a8bce6f6f1212d51e3f95e5bd434ee9f672bab1aa24b55d9d9393ce861b5215452d4e66f5f1b61273b30cdbb7b3e16a61ced5363efe12a564df3b36ebe5d443b0cdb3f96b2433ba79e64ed2b44cdb56479a4ceb4fd5c57d3e15e9096b635664661aaea992d5669e4ac9558d514b6764ee26a1c1c5264a2058a4aa6a5d4c557d194d543cf860e6aa698ac357cdb3cc9fab91d564b7ab319186c51d3351e643a0f435a891ad4fb3cdd73f) (br 168 (k 8 20 0x286a9a7683dbc83a7c4dd0749f064c9e64b64626a7293e764fd3c629354e5533f91f5f312a7a36aeabc57cc4b064cd3c27cfe46334bb2e5b60fc6547f9fade47a1c9a9ca99618e5254a5315955b54d4d6765bd5f53de6276749b689dbc53d6493146699f53f571493964a3969a465258e8619b7275dd3b294cd4766b690db13e6e95a86b5aa69d9e65bcf34793ebf87f57ace44d3b226b1a769ccdebe30cf32b296cec92b0a96cdc62c6d43a79354ed4f50e0f7b1b62b3375fd6712e51c9d0747856cdd7f41c51c9d3e1f7375253b4e6be36d3b1cb8946c975755f8d292aea3a525434652d4e51db289391ac11fcbb25d2a2eca73354a277273ed1d4ae6aeb) (k 7 18 0x53d3f57c1fc4dd219dcd57ba7abe83a7e6327634d3f619b63f0de9f9b6750a724de63cceacaabe24a96d7c4d9a651cec9327255e772330c96a4af3ad9354e457e6a90a7296a9b5bd095f3ccb1aaf3bcb8b2a4b374b53950c7d9873bc694d5253f27649abf3513fa49732514992a4eaca729ad97065356958559525212bf2d4948ca4a96a869cd96f230c31cec4f9d496925b2bcedec521c99)))))
(br 131
(br 114 (k 5 8 0x264b516aab2665a98249c4c4bd232ae66276b726d6a1a47992aec5b94d2ae665264a2dd32d3) (br 134 (br 74 (k 4 7 0x91e3c5dd8c3ed235d9d64ba1c9996b21) (br 79 (k 5 9 0x1271352959aeb0864cd963c926a318a9727eb50fb3acd61f923cf92ea3abc66882c1) (br 64 (k 4 10 0x5a88252a24a4964691e4a6a6b19564e9) (br 49 (k 6 11 0xd32eccd6352d49cb79a634e5a93a8c8fa5691a4ea69fc8fc844b58dbc92d336c690a9b3313334d8a54549484ea2e49992925aa875a1e6a6d) (k 8 21 0xc113b43ac624c5e2d6433f1394b50eb1a432b1465ba4e699764fd6f55cf348cd31a72716b33bc8b51569d8bf4a4bc3f1e6c324c6f18637866c62ae42604768f3750ceb7ad69a4fcd3439dc9f83f97a9e2ecd38f8de156bb49c8fb4ca32bcee2716a234b72ecda14a5a83277bc82fd28a30df332d4499766d066c63ccab18a75909752d69a310eb43887b18b91f45e31642314a52d49f9a65d8bc9d8ea79abe0cd8c55c843b6ea5ad34873b8ec1d4872671ade8a325caf34cbb9686f6696a16e61a8c92a4c4998699369144c84d519361bcb7246990fc379d46989758e66f3484ba8f2315231fc6f2dd6b4d1a6873b93c50499a827553445b28871154d9a8268da911d451a358a1b4791a45b91b492664a59))))) (k 8 18 0xfb182304b75abac3ad9a2054921c994896a7f0fb2ca92af25c5a98a44855694b5aaaea556da224691e5499e85ad24a18a879928cd0a365b149b2dcb54f862acf1518b2519ab68fb4fd8a5ba7cb22eab6912a50aabad546198b152923cc9492a667d9369f318b50b5a4943154944b99a5aa7cda1367d1146f3ecb50c5244bb3ee2aba9256696a813bc84b4aeacca522a6419262dcb524ee6eb14660ccc99bed3f3516a3ed41aaa7aa6a4a0ab23c9c3054628d96c5267351233fa6c4cd8a4da4fcd24e758c54becc535634864e7b242a493693a6aaf4fcac4b9825b8bb1322f1140d2ed2d4fb5d98262a1e5629422e3c4ed764b89375a1e6a32caf25c9a936bb0fb5055eb713d606529c89144ad64295)))
(br 125
(br 109 (k 7 14 0x16757d371bccc2674f27d469793c53d464fabf8713e97dbc5bd5f2348f51d5c60a5e4bd35ab96a61a5c0f34f998a7ccd7b91a264b9fc3f82dd5d2fe189b4d4e648d2f4dc3f518f344d23d584beb69b8b690a2b57cf8456465353d95d5c5b9372fc984862695d5d37c3855cbd4353d3748ef62de53a6cb78d6aeadc8d53ec6af26a50c8d4d52e2349b5792b63c2ba6648d5b4cebea8c4d4f4d4ff3f) (br 134 (k 8 17 0xa9d7c698c1a9cbd4f1fc4cd47afa9e97cac4c8a7659833f093564d20e6723145ba9512494a53c8b72353277041b0a56a78699a4990ca529e4ee3b12b97a7ea78993f8de10e4793249add353148d34cee450c5a78be32cfe2ad3b9789932cc19f9591a53918a8911a990ca793b93c2dcd3234ea0da9123489628adce4892e5499a8992e54992964378b0a567fa3a762d5351fe9e1fc6f28eeb34ebe26b1b34c60cce5e2644cb04264cacb9f8b79fc6f2de99a3c518e669d7c799962451f3f26aaf96f2f3b98c2bcfe5a93f629362d4af5b982133659833f1395247e4bcdda69f2f208b221952b2ca92148d2305124ca542cb255355529489bc8d225f7314a890fa9ad3e92546b281) (k 8 16 0x55926cb2363f95eb72363f92e7b26455a6e3d84b95f3712e57e3c4b91563608c15dcac629552d4c54d6362dcf22baaa98a9acbda632c8f2b67e2ec9b3142255e3f96ab74a94f1e455123a7a6b1b34c4d63669cbc6595a47cfc4b97695318790b5494d23cd25a95e43ea3a890ad5d92e5aa54da18b3f16e4da6a3ec6c7934c1e6af5b98a953bc8499933979634b66e0c551a9e53d8d4714733326a9a6a4dbac6658257b4c69cbe560add8c939babc731fc974bc25e5a3cccc5b936eb2761fca32bd6e4a65e1ed8ad39083fd7c5b0fe2d8da9a84748b32b2b4c48c4b20cfe35a6aaf092b4d5126caa0c83a8ba19ac892a2ad326cd2c12d4a52e44887f0e4495a98957897e544ae042092b59608631d436acad3304178feaf65b167e9f)))
(br 121
(br 89 (k 6 11 0x22a911964d91f93aae30ca7609fc60c6c4a8956094aeb0ed8a98261a5c292b49fc974a64a52b344c94e76a1a2e62aaa94a2e64aa3) (br 109 (k 8 17 0x8ed9555455251423294e3593e4c9361fc9b4a8a34186947636b523e939ab56d1f918b68dabc25cb72bc9f26c8ea556a0b4694c83f90646a8c9524c8aa6cfac12442048d1f4bca3e791a5890d36906a994a64a13d4dd855465a86a647d3a94326c8daa2831f56acd05bccc8f39826c8f9fc8d7316a4720c5b09b939077b5bc908c12d48e2dcccfe0feada7691a3f3f23f7b58c8aaa2254454871257cab1fc9d5ecb2ae455d690892c6441add46494756683ad94350e45545522b9) (br 134 (k 8 16 0x15353c1db1e449fcac9d32b59c3c91274cfc25e7ebf8f68f1334b6ca26cb7266a8a3ed392aaa2e4cd528ed494296929ca5a6130d8a7716a3aaaa9298a30460adcc54644bb4c8d3b914448d2524f2ac9d28c9474eca3cac2467e478cda7ccc6990e4b9571f3b93cb288d2058a15d33666a3a5a7753d2b9296411e671f636759a6909193a666224e91867e12290ab73f27f5f12b56e7f3323695a7e99d3c6698a5bc7cee63136545594b58a314ea4754923b334b6ca2d49726cd3aa8a7ae4e92668fa9f49929b424ca7a8ab614a6296a92d46564ddda304b73162630495abc5bcfd218f8cf9a6ae9024bd9c264b99fa3f91486669f16e23ab75a8b54cd8a4758214ec54892e95) (br 144 (k 7 14 0x19a49064390cd2d47da492b4f49b509a423d86659e45aa249295e28d6e1f59a5c8b75aa7c5a4b9928818a964619964a4751f59a1a48946d6a27b25575333b4a72d53e630aa8a96a1a4799285ad25594a7524493d17325554b54f9b4929da6185ca4f253b53e7724e4d85392533284fe5b8690fe5b8f6895a92e95) (br 79 (br 164 (k 6 11 0x1da5a95b1f4f5292ee9dc94495a64d93d47cd362aa33349c65cdc2d5da9e927929252d93349e9a1a6a8cfd4f4389fcf66f2b) (k 8 21 0x76caf3eb98d6c518b6545493a662d66e494b59f8c52d515cc9b46b6a28aa66457323d915494ed1f4b516a768f274e667e8109960862bb4a72d5222d47d2655e4ba545e55199876b4cb549cc52de3e47d2792899a4e69a6c99b2e6e3ad5b2ae26122d34cc5b2d456a8ceb25c244cd304a36294a4c96a8ae6493a9e8ff3434cc59fa3e93a9fb324e4b9d67b16aaf08962a56578509799841b2cab4eceb2761721e3e25c819282db2d3b8992753c5a939768b6a7a4b8f1ab12f6f2567e8fa9e870ed4ce7ea7a4f4d95dec999d225e6e93a262d515254af95d9cadaaaa7a76748d32de3e2de2634cb54644fca769a328727ea7d36575d0d32bd9634d569d93675899c9d5747c938bae65a73721e5753)) (k 5 8 0x25c5bc790e9bb04659362290e9bad45a9221f54129d5ec5))))))
(br 117
(br 89 (k 6 12 0x9dc35432ac52c649d9261e53f304d34ed3e4d555255156d9571f28e9faa64d495455b647d574fd26132a32553f2b0cd6d8cd28d6e55c6c465da34d32378b74aaaa1f54b13) (br 109 (k 7 16 0x23c9326a2391546d1a8cabc9f1b4731e47f0ea1fca78aa8c8a875255153f8954551a8c91f9aaec9a9468cad49183da7657a549f09591a9a9b2656a398f23f9274bc47518a096b135dadca8a3e29e7a4ad2747e6a15a4d9d6ca2268fa1b651f4ca264b75ab3428c8d24c9b254fa2551f4ca8225666224832549f256a6a6d6ac1) (k 8 21 0x5ba945bc55352bea395e1b44e8f8546469da8e89a3e872ac939f8939593b14a5ac8c2064689adc89aac760fe469a68714e4497247adc932288fa8e871a620646b72ac9e595352945bad49a89b5a9b4c60da3188b650db352cc343b50d9685296b0d3b54f05ad467f1916b3d91a529d90d4f42d67f139993d16f13979195855b5554f1473b533536caaa94a5ac364e2e4af304b507e5955565aaf3f8f825255a9d413b4b591cfd3b4cc86c9d554be928a8999daa5455554bd1f1db1390899c352113f30455b1ae669a671f9a853b2ce926419a4623a8c970faa0932af2aa8a8f25195ed326653855ba8ca52b3448d4e99b04b595a7c3f94e90a1a9a89b4d53e21a8e9bc948eaa71f43eab28ea658248c7b27d3b21d2222499136cb5a92e069959044364649a6d3325686936b513995a2634bb57616a3f95e5dc35354856e95)))
(br 137 (br 89 (k 7 16 0x2ec5dd1d271768d8972ee8624aab2952369a32938cd5bcfc4996e18c930febe34d3255e7c51ced2ee7f8f0d39fa869396f7f097619da3e91b2dd95318a3c94ed1f44bb0d0e2b6a3a4f2516f333b49294a4a9f6be949fc438d32ec92aaa72a5c95af9bc5297293812a5b25554e52553225cde34cb92ddda0f725294953ea7c3955529434c974c90e94b22651070a4a49956921132955567b1f) (br 114 (k 7 14 0x2aca313f331546da7e8d94637a667f15699c9c1dc6b2b4834c88a3088337a66d31296da769795623543929a6bb0d350e5e31a4e36c6349c7720d8f3f856b4cb095b4349e7e1475115631d0d2747b0c4f9861228ea2561a184b91ec32ae4eb508f4fd86378c25aa4ac5) (br 109 (k 7 14 0x3196e4cabd2925257b349712e488bb24497999d419aaecfd573f8ab2864e2d2c4a3294b349fb0d2e2b6a0cfd1f5d84991a551ad8925cc6d750d5787990c943fa4e5b8ea92d543f9824892e1fd760feaf5ba548f8972eebe176419864b9fe863049f2ac47d5ecb30e4e1129727c918c8830fe57a544ca3a892b2a1912a126657a7d6eb5) (br 134 (k 7 17 0x15313255cfc2d47d3298a3b16a62cac1ec87224a523c935b87230cfe494752951a12e348f325699dc3b8e93291217234932545d2772a2a0ea493932d4cae4a3b5256296420cb99296a2a2b2a258a30d1b18655a4727126b734c52a34ee6307b3fa76494b56296e3b47d6995513325315965595f3153b2dd269f1253b4cab985aa951d1f493448d2ac92574a04256af4cc9130596449064997695) (k 8 18 0x931828d31527126658ab32cda494b228d02182c52d7322ac93d987f28e65c9cf62d55e4a92b4ecab254489823c95e2d899494fe99b2c939f895a76d349caf25c6b1cc7b20cb68b29ca4e99902a327693bd83f8b699b2c4cd96d320c9356d3b1852d55e4acaece4fc928a0a4acb56eca52b4c2bd969d96a39adeba55d63197271973fa9a7c4fd123c8998fa76b14a096f5517234b12b4c94b54f97912e69a2462aaa9296a9f3192d3b4c3172d4ad3252c8b5315252aa5aa7cda13eb75b4559872734cee15e9fa4e99889565391a56acb20c930b75a9da3eaed2b21))))) (k 8 16 0x4f5494ad2f4dd1f11d97a7e949498f93b2aa72acb4f59c57a3f374fe862ab1f53eda6323e9fa9e4bcc1932a6ddd3b4766b5115676a528f8af67d4f4fc9fc552947d2f31c9c3522bc97304bb3ad94c6245431321c922cd1f56a4be6a4d44892eb52ac6447a7e8f9494d495396761498a92b3b1693353ca73a859cd4e525532334b32e4bb5593529e9fb969a8d1322bceda68bb106a32bede132b51e48d2b4bb1378fa8c2651d5aa54af33856cdd192f71fa18a7284a320c9596adc16ec7cfc3f47d6d0c727c194f2575749e9a0de76a3e2f1147296b4d4c98f15c5ba334f49e527f)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x10001004000010000000000000000000000, 0x881d4809c80c00000000000000000000000) :=
(br 131
(br 114
(k 7 14 0x146af44c9988729c9b818e64b93e55c53c855e26d0b51b34a097992a6651b14938a35794a061264e651ccd2522d9ab7079ccc99984348f3256696abb24a9996e2165b92147ef22672aa712d535354c9176b15a42d0d53ccc49e92b4c959a2d3254ce26d3)
(br 129
(br 105 (k 6 10 0x95a728712748913abcfc49e7ea7186316b25297230d2e93892e159989cbc314a5aca267f0e326b474f642434594d52244cfeaf) (k 8 16 0x1194d4ab16a9ab34b905464a5abcd9abb022d1ebb1bca72bd9afb28eb195a2648cd1c52ab563669132bc4f95ecd5d8a72ac9f2bd72e315f273354649ba795f54519b196511455256b25d455254b50cd5b47d566d251d455b13f3338e4e2429a91b4713d4a967b296af327a5a9474e52b9a95f2f758af51c5aa4b2f119929252549bb2a7e26cb11e0b54651d39559390d22ae32cd2be55c9c57c752ad3e97c4d96335e6c50c1cdcab3067e2653b2565d9e6a385f3f4b85d85e9713c994ee5e18cab1394acad31956a73784ae4b270ca9b464a8a7a8c9544be8e95cd4b54384ede613c9d5697725276489192349b79a948ca4eb512279b144be722434f60496cee8f3547831a8ceb26a9398b2b0f48c9da9393b62a44f32ec5453f465274866a4d51992863244a125c8924d8a590992ac87489e65da2d5ec3))
(br 74
(k 7 16 0x1350bc8757bac9ab8c9a848a9c9d12179a2c4eaacb707d489829f0f34e51922529c4a4635abe4e1225aabcb727d339d85be3c3ee1a2449f4e66a2d55395a1c4d91a5bd8c2dcf3579232105bd24b222eb24ae528ca75d6484586aa448b23e9432b89b2c434af6583f95e4fb2dd6528cb0af65cae26bb04f92257c9c4d55e99cec95a4313658458fa93923214d5c6c5)
(br 79
(k 8 22 0xccadacd0af9fb14047e7ea4a42f34cd2333a464e609212b26d246676689fa4e8b4cd53486262a679a472753c1428fbcd53938f342e9f3f136a7a7f3313fd6b324ff0a4fea690c4cfe24494b35135183ce7e7f52493a929128c93c3437a8232a2a44e4b214d55ecb0b55252166a324cc9ab34af2431365aec2429aa76cb2ed5e52972fb13657d6d49d514ac26d33869d5190aa4519426e7f65121939371513b5352621ae64194151a673565875558af2744e66a86b056e26d6a1362ddf6cb3b4b55d94a5c886ad455484a3cd453a1a90a6ab7284b28aa95a4228e6acb0694366a2856abb66bac1d651abc75a72cd9a866cd64208b66cd5215d850acebfa73355c96e2bc1255e4b9225c92566c8499cd58ae3)
(br 134
(br 54 (k 7 17 0xc31fb2c493a49943cfc659c6334c35552b699772f1565d8d353c7c6299a5c9861a645976cb0c19fa9ef3124e926461a8d0e5f1a62e45da1e3eb7986a78c329e7e34e5e671022ac4be569ca1d863ac8ba39bc30ec630cbb556b2a7a7630c61b4e4e5c9dc5d875195d6a7972939fc719765c87519493c95a634d8a9709b30ceb79a72186699a56d566aa5b576b7) (br 64 (k 6 12 0xcd5b4a50656694a3352279075a49640fe5bad6ea69065922791d65d964cd3a94a0972dcb2cd62d6461a4e2d4757594aa4a246296a3a97679a8f19186e9) (br 49 (k 6 12 0xc529cab11e579f6c315e3988751976908fecb1256693f6193393b4c9da4ee31339c9069587daa9764885c9164a38caf2eccb3a896a9a4eb0c284d23cb354a164692771916eb92258a8b) (br 44 (k 6 11 0x18a92b354f16e4cda7272e4628c54e52299a42c30ba46846a1d3b534992282a1164a2ecb92ca4ae6acd3a848cfc5392f6b6058a8b) (br 39 (k 6 8 0x1764cde693b0c60986e315e28d86cb18651a663fb4c5b9767198a334eb49da616e3f1ad73658b7316f312287265868b) (br 34 (k 6 11 0x23cb708e5b98a30da6a30c55192462c8469d5c66a4e7f2d44794e1bc8f5183d2495b908a7b35273f8a51d5d61d6691d56a8b) (br 29 (k 6 11 0xf361abf631f6378fa4c986aad646996e61ae4799965bcec61d3ca8a6630ccd21d4a4ee4a34ce32eccb3a8cb23295bad6a30ccd4ed8a8b) (k 8 17 0x2e4c549c519764cde6c30ab669765b9276086f4cd2161b8c669369386728d86cb19a4953393986d30873e9322e91a4e853b2cb72e4bb0de3fb4cea1d64a0f2cd1e6a6b0d4a4e44891b190d2b92258a1865d99af332c4d96eeb5aa2c34c52b0cb9b18c334e4ea786296f2d9d9260904c90ec3b1855bec9930d55ac8d32ecc35c93330cbb32cb79d8b730c5b98699b4e4e1749d06f1fda67195e5d87f659d525069668f353586a51d6b508f9c8a58c97244b15161303cb354d2754a34cea5a8f3534ab1d4628eb2d0eb6f08d6294aaa8eb5924cee1d13234cafb18fb1bc7d264c3ac8c35c8c334e4ea785d2349d1a6659767549461a94348ea44ad493b1516270c3272cd5294d2664a08f7594690b34cb3a8755a98a0de97a5c8f2dc629564c8eaa30ea4692453e4a529563a98b2119a6297669d5c7f2d4ee31))))))))
(br 144 (br 59 (k 6 11 0x32cd311e2f8bb5667e9796ac31774f29469c4c50af22956da4ab2cd06917cab2bd8657cf30d2876588f47dc67d893a273f27e4f1bc7f47da68b) (br 54 (k 6 11 0x226cb2eceb2b24f5252d6924d752bc92f4fc6f44b0cc53344552349d1369843c4d9610e9ab2cb97585bc959a4fc6f2dd868b) (br 49 (k 7 15 0x8952a4a9aa2a2746ac308761aec928ea9ab349a8cacb3145ca4e8982b53975a8e61de68f1e6af2dc87618c353c755d8a4a529cd35354959a24e21ca72bc5daa95457a4a451871528f35658cb2bcc32dcfb38d8a8b) (k 8 18 0xd328c6f1fc8f1e6ac9295659aa7a4e1e62675cfc6599a62986224eb9fd4c669767586f4bd863154f2b01ce2a96d657293a265d88aa3caf0af79a52438d5351a7251e6a50be57ad58616e57955350af30de71509b4395e5bad5962534d2d5254d5392e59a30cb732d8a8b052a4a5ab0ccda4879bc92f11f1353ceb449131e6438871eab62d556c314e3fa3ed3186c512d4953534a723cd72cd458ec6596a5d856a1cf36198a1a59a2dcaf07e2b6523a88f79e1c3ad132bd965d98a669fc42c7e48e52af8eb5b45914668a5244920c8721947d176a1348c332ca13c8c52ed1216e43bad27246cb3149c972cd0b734cd2c38b7adb0d164f196899760d249c55254d586629356684d5d65b95e49626cb26ab92ec9aa4a4d525ad88d0ab35494d355b0ca6ad29a8eacd14e57893659865bb151659)))) (k 6 12 0x4994149492c4d2743b4c438fef324a1fc6f4fe269d91f93b2c69bac5a533244b532ceb9fb0c66956939f61fde61ed3f24dd6a72dea698552535659767d8c13edd6af)))))))
(br 143
(br 83
(k 8 16 0x9f43522609665199b2702d67e7f2daa2b19471d18a4d494b14e56694a21a754d4e52963a3a4ad26572d312766872a4ea7b36363e8cd565a649d4f5657249d4f578cb8eb6c22a9294757b2cd32dcc10b32ad96879394a1a657b2e3a15549db695a3a86b4d72f306d95a95b4cc18e865acd2b36d9afb13e8a9561a67555457da7354ad0d0faaaacc9513545abd825296a22a9aa16db0a55694721434b35c8db09923d3e6dcd41d5b686d94652d4a514ab3668469a64ca4c7b04b6995f49a7c9096686866d7b364850d205a6f3095454b59592b254b586c8d96eb)
(br 91 (k 8 16 0xbb46c4c866a2c99ae9da2653b2aa2e64b2114ab3139449253b8cb0d89b4c494c52d59a34cc55298925d5d55cb55797231466ad469996ed2646994725173338690d2952a44caf172d316acd908cd304cb598999164ca1a49e4acd09966c7432abca572bcc0cb2ee429527c4ca4ee5578cb4ce3a166d32ed4a0691dc34631dcaf1965d982951969f54ca589972e31a6276cb34c24a9da25a6a52e4cd908b9336923353b24e6afb13f55de69c9ca5da360ea79a52bb34ccb2ae90a365d9a6af8989c9ca5d9a6af9d8518f3659a6af9383ecd379abe3a09a990651dde650e36496268f23acb13eb31ca92ab5192d59a13246ab53911693a32f34748e8ca2a91d3ee4a9ab3572db) (br 75 (k 6 13 0xe31c6af3ec0e54c95a328ee49542cd02ea453251acd3e5cb4c2b465494b344da65d9f61164ab8cfb2d55ec113e1248f1564595e9f71966859f6c5) (br 71 (k 6 13 0x71966659b679c6475a26719e6631b65c9e6719970b0cb2cce579c9c26a1e68748dd67db2cbb4a8ee1976723a5c977574ddb636cbb3ccb572abc19a529caa322c45a6a72abdc6c5) (br 67 (k 7 15 0x598f3474b348cfe8991626546a5b2cbb08ec9c4ff12aea7d214340772b4670e8b659caaf1352e472b1546ab9761194d5212428d4a93ecb24e8d9354349f6583ba2ce546d46c52e465aec458c54ab055ee319613557a3acb4f966fb1f60fa1e69528516cb504fb9588b9084ad85464a5aea2c4abb541868106cb9aa550d5a9761e63cd1393a321f4fb16c3320e6acb38cab2ccb52ec4c94a5ab353eeb) (br 63 (k 7 15 0x7d16d825c976db31415f2ade68d8d7276da6ecb1b6d31b61a6db3b9169bbec459b6eb1465d84ccee85aee93c4db60773a8c64c95694c4da60ee2b846cd244a51cc3babcabc4c59a2737122669465a982628e6156cb1dc835794a59c9de627e8ecdd4f2e5477d81f5a649a2691b2c83156b32525591c1d5292ae8e239323599c20db65994257d965cc9dd69f) (br 59 (k 6 11 0x85a6adb49cc131424ea3c956539626132cd475e6d30cd2ed13698a334d8ae33ec28cc1718b58997238d76465e6305f63ccfb3343ea4a4cae5a63cd8aaf) (br 55 (k 6 15 0x11d9b9a6aba4edb1965aa4e62a545d9a6e50d34cdc613b44da70b0b369a16eb30e36922b1af6758d342cc5908d32bb8c75a7efba38b3314bb42cdbab90b9b869c2c69bae4e9f) (k 8 18 0x60b6c9504c8facd2cda68c98a9f0cb1965cbad161ac7b72839626d309e44c4f698d32655e2beae5db8c89972fb0af4fd9660857a7ecb304b369a16eb4fd1c3e8e605f69bcd0b6694a242a59d8d34fc631c659b1626334c55c879a16cd244a51a7132e44e36ce332cae1b6909cae306b4fbed5f37020d965cc85e6728f605b2a9163da4248946cb2d4b93351b1adb669895a2659b4c242af79b2c3b5a61f42765c2c458e669a3223a16db1824189fbcca344d965c8996995615a9959bad3f270f348d96499825d9d61ac911768911235b2c5da55b636dca3b53f2eca09da4c89e8ca56c84b343626d31a627f1347616db048c9c66c84af4cd9659976225a6f30cd6d97257976698669f4ed598a0b4d33464ed65bac9a8d34ccedb396352c9126b213ae8e494edab8929ca56b34b94cb8d3e67)))))))))
(br 147
(br 87
(br 121 (k 7 15 0xb928ec492e21d87850c4a398671a9b49097c29154fd295549746e92db050e8f2b659c65b9726688aa52cb2e4cd25db721125544eda49b6244a32ca43032ae0cae31dc8f0f6a76196a5b9b638c48b0d8a609a6e506262a243555b52da3cad036596e122e359529455b61fd82950cb92a32545292a2949546ddbe2622b899592e9f) (k 8 15 0x24286a7c4cb94a89438aa522d49545656394955a472ca44a9cab52d230ccd5ad6d212442d53eaabb626db08ca4286b2c5592e539972b23290a831312a45d0e8e13291d1c4ca7662b0eb64dd1326e51e2692b2dda474c31376359626acb1e59a2acc3629727f26a9298a4ad3947586a3a8939475252e4c3147516d8c53b448da52169c0c489ca4aaae245b6394c54de421ca4ad5c9112b690956596f21899461b70d21a48aae62a55494ac86cd6364d49536c495967298a910db65c846da8e06e3))
(br 79 (k 8 15 0x48d332cc3fac699b04256911e59656982a49d232cc12261ad3048982cba6885b2cb5304a3b152fca83392269982cb558ab26567030992ad0b4a59a40ce9489665c96a69b6c125908e981916cb36d2212299a42cb698b3609725abcc2649b65869886819e6cb2ccdb95a52594a5254b53b5298c8cb36cb52e5d2eb0b344d9a5ca76166cd46489a32c1798a527f133cda6216cd65869cfcb34842659a699969dc34a6a77490cb86967193a5d6b7) (br 75 (k 7 13 0x4bc11e9798c992ad8659c0c61b8c535296196a66b6c8594a2656f23d865a97269bac619b6af8b347bcc186db8991334e164790d3953536c47c2d13718cd484a52e4d32273f1fc7292a8f798d330dd6b7) (br 71 (k 7 13 0x91a5e859561379aa4a5298c4c90e55b958659c0c24606918e645946858a360986e30b3335565c99661a16eb0b5659665c89161892a2acb3acb528cb9909caf312119ae57983063a9cc344e61b35759c6b7) (br 67 (k 7 13 0x3c99a60d64a31f52d24a728559fc85aa2a3cfd2f659670325e3a4e512290cfc6f4be16d310b48cc3a78a33790d63d53386a194b033949597b8c6989fd1d965551561bac458e64aa06728ab2ccc319721395033fbcc434cd2ccd385859b4c72af6c1166a371822ceb0d1969518656acd357593f0fee528e858cd3fc85e6b7) (br 63 (k 7 12 0x5ac34952cc244b5558f60c6912ac489ca9928d8659c0c245967294660859a429128d86f318607e25bccc365bac40d0b48936518e54a5865c90342d2966b6c44db6528a552521236e5254db798538eb0d3a4cb44dd6b7) (br 59 (k 7 15 0x39a4485a8c8b0db2ae16cd2ccb9146c53046d982c30949565f1be16d30632ac6696adb34cb33796928ecb2d67e32e5f032be1830d4665ee31826294a30ccb36e9ef30cb858db28e2642d13699c636d4f52495395214fde6b7) (br 55 (k 6 13 0x27e9798cab61c0cb325448cb3668a36097261b8c25e9fc0d2946d0b669725a8634a586db0d330e1a254b38c9d295bac2aadb8992a30e16305c61664ace459d1c71c75d6b7) (k 8 15 0xf342ceb216cb38c40cb720679a8cc6758db1e65bb2d163ccb72e4c530ce630cdb41a9c91a16759963aebe30c52c0ce5798e33cd6e6719a5c98a65913146e351ebe3ac959caf316edb156a599634c59b2de632cb72e4cd6d8a3718a3c35194add75f0db32e1634ca3314c1798b322d2136d2b255d78f538eb34c7196e698b34add63952179895b4db6a7bf88328c698e5485e675a9ede5f0d389a9e9b99636d367590b3acd315d6f51cbe1968b1e68d9d69b279232ccc133466972db30cd314748cab30e1a254b32b5298ca56eb1866d8c52ccd336d227596a36cc317c0d4f3f21675841b6d3f2562610d6dc6c32e4a36ccba7a9274871aae8617c0c5554786c2d4f2f)))))))))
(br 151 (br 83 (k 6 13 0x15f4a5b71b1a6518d36694a5cc2c4f9465a98266bec29e5a97266a3b1b6d8659271b2d4c54a9a6728d31868e9c669e0ca5aa271a8669a1c3f8e5519353952299818db255f6af) (br 79 (k 7 12 0x13d51d3526ea3956c50999ba429b26e4fd03434e589a46d30d34dc97898ab91b6c51996484a381a46e31134a53b2666e3146b38cb52e4bb4392efb0fb60895a7a7dcd51926d965c8a38df2b44cfb69bac2d4994ec6999b296d99629eaf44c9b2e5f62ed13718994a49a982fb758b91c69996a7d9d44dd13669729919a52ca6162d4fb1d68e99a5ca6646b7) (k 8 18 0x11d48c62bed1314353d1338c8319c8fa38a8a6acb38ccd2e4bb30cb3b4d0e53c9ab0cbb34ce39b8a8a6a62b2c26e7da64ab9a8ab62b0c9a98a55b8cef0314f959364f5475444ad1943bad9611acb7d8909d6cb71843bacfb24cab5d8e33ed8a952067d91d12c9123a6696a8d972619a6670c134cce57b382370a4aa93514d49b34eae34ca7a275f2273b1868da65299bb6c4c913718a19a7136d8a89a662b0cbb36ce381b942725dc35f691a2685869c367e9a9d60bb86bed3511d86a6ae33b886a6acb3152a0b93ad543ecebafa7644ceb46ccd94ce44959aad0694a53b2be2661a4685891c4d3b7599abb1d69dc75b619b0b72adc9a91326d036d8db7d8db395a67581a55916acd89899858ad7d93b3ad1b8eb6c859a6afc346d98a953956e97))) (k 8 19 0xaac84b31768ea72aac3457e9e9da3a5c91d2ed5e4e51d08143666a79d44f976b511d5aa435525626334af2e51d0af5aa431391b6c2ee1a4f9662ec7295a5db35132e4395552d69b1d6d8534998e95a7297689cfd6f09966a7689a7da70b15e30c2e642a4d3ca4a6a51abe368593318b2189b8cab9a626ca52e67e21a29e568ca8f132519169b72929264d39296a62b3426d9aa518ab92cea9a7e90b0e661b76f4b49357c729b74f08f57cd38ecfc7f8d88da668ca5b0d524950c334e3a9d99ae5146b38584f9164aad25acfc24e3696a470d187210be47b6e26f31a615ed309f57b2c569e64796657b0c62b3642554b327e922bc3493244e72a49dc89a3a8926c669825d9874f868b49d31d12abb27e6a44c4ba965195ecd2e444d5e99b2cc334db6fb)))))
private theorem closedC1 : ClosedState 0 238 (0x10001004000010000000000000000000000, 0x881d4809480c00000000000000000000000) :=
  (br 107 closedC1_1 closedC1_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x50001014000000000000000000000000000, 0x1d640b480410000000000000000000000) :=
(br 92
(br 119 (k 8 20 0x16a651f45d9d458d5797a7e9b8995665755116619325acf4aaadab2ac31d2f24f59d16aca8eb855f6a22c68dde49ea569fd463a186a7932bccf54bb6acab08d6b0c7d2c29945e5a0d795a3f3d4b6b26d04caa33d358823c8bb5f8c42f355c2f048e93296a2e591796749bdb585a88ceac24c9b51716197ace8be165b9925648d0746cb19af2b9e895b32c4ab2755965a09f95e252daad7461afa35ef2075a1a7f85ac8bccf6da5acc345cb5275811c6859d7792fb59aa9474f52b2db59aec844ad1f46e7aba8bad855d9787d5f88daeb91d093d2ff02676a21d775909616456d5d43e87da1afcc8adb4b48732043613336d23ac28b351ec9615944af32752371d0fa21e491718e9ea3eeb2969797f2b46f5335) (k 8 17 0x42c91a4a96a669aa7a8fa0e4ed3526a8b8b8da2ab214d51730c5d946bf4f845d2f958dc4ad0e27cd651dac4d6d6c08430f13251a1e4d18c4aea29eb0a9aa431d14251aec9ba869e86290abb556391f2dd172ec6195e51a169f59b8c5562e0a15565671b1cb31851b58f3785863a2f2b12145d1e0ed309f90a568b9662cda65d83e8ca42c8428d3f2b5f883a572f25f3510b97cf44690b2113ebf63bac484936198e31da629caf2cc9f8b8c387a36d7))
(br 90
(k 7 13 0x4844c893d56530b25ec312b4bd4b85a36217792858612645c2c75638aade582102b8b0cbb2cc9ea969ba5f0b46e1212161a168dda4c118660a64d2ef13a9ea1621221d5994932752969ea4ca7638a8b1d762cd354245e4eab0a657eeb23645d2748d0746e52bcab246d3322f0748e12d7)
(br 98 (br 132 (k 7 15 0x9e946978952859648b1cb72fcc304a8bb534ae3e83b8d1b1c717186a198e8ba36d71274bce36397f0b035d565b967ad368c6a247d3049121431c289f951a5a5eaccace30c6e235c9113e5b91455982579745667ab4ac2b8a352aef) (k 8 19 0x1de63de43bee22c903255b49292abc8e335e2f551de8dcf43bd55d6cb46b5c5719966ba169eb13214d44be9ed68ba6193330e6a615712049531c256ef50d1b41d8646e673518699c843e8859145d61d5513691deb38c12057e3bc81909916248beb4c8b125d2777daa93750d4b4eef245d6d9697d64535089276424aa6a3d186908c3d68bb55b48bb93e5fa9697d3ca5a5ec329ea25559992ca44acd74a8fa4083047d2349183a86cb48d1f45c22d2152d3b8fa16978fa999868389f2862ee335c2342d48902664e227c951947d66582ef2c8a117d0b5224098231d0a591c8639668b96477a2e508e2810ef45d423e90a409b40b28d554e248c849359)) (br 78 (k 8 22 0x10747c0991e4fa4d9428724485778fe479555e44f5de9aa3d3e658eb24428c4f3390243ceb41922ef1964c87d4291e9f53851bbc51c1d56c313e908215064795d4d54263069264d61a8ca41a7d86af21675a7a9091f4dd96b31de38d1728cb313583bacef4f8cb878eab725623ca343c51cadde8584796eef45dd623e87a169f2cd96bb2aaa8ab218844bbd1743d0b64502cc8bcaae3f862ef45eba3be0e9a92a4d4b365b042671f49ca1a56599831771a162dccb2bd2b20e0ed3) (br 76 (k 8 17 0x28e7787f5588eb8d662149553b1c91a3631cb3759de87adc31c977184755d556d2bca8d3d44828d8e854f48d53926c305d21d8e2bc4d53f579e52a45966cb077d5471a7f1d4955d68782544a8db585495c1ccb725c44bd2db8d54b8b4abea544ce0e879df6d616b22cc8ba7e598e32cddf552168f96669a2e77a7c7190b77a2f0fbc8aaa7a3127c1df71aaa7a25f555b5334b43a8cb3d61442eb6b20a3b8d552d4f6125456d47559cc9644f4efacb324f6f25e4c295d491d4b49fa2f556e4aaec45c6aa9e92ba918e3be1e43eaa5562f794d512554ef4956545c52c1) (br 74 (k 7 13 0x4393e55cad5e5b9669ab2c2e88a4084a3a8da1d46d154918495114e4996655d65991de9ba7b790de468ea558851d54e59ca4b24a429caf2dcab691569134b1c3be1e4f9ae9eacaae8e3aa97957517477122bab6aaa892da224cbaaea4a1de6520ba46cf571594595c665d54719af1d849550e39e88b966e332eaa59323094a6b2c1) (br 72 (k 5 9 0x2342ce12b4ab26d09ed64ba35d1a348f28496428d865998e65a0f35) (br 80 (k 8 22 0xacbbd1e9e93d6baec10f35d124dd0b52d0f5d8850928d53926ef619c6a30bb1dea361a7eab0b8b0aef4fd1727d5d61abcb3043d764295eef27d869f966b722e5784f8ee43c5d6e28cd742d66d30755b86d428d6acb2f54440b0ab6e46524a79247529dc897ca7524bd6dcc95d5556d3483aa046d1a55d35ac2abb29b48812346d84823c71979642dcea390da4692509ac836a5284ab2b72342c9128520897eb599565712e92516dc2abb2966436abb690da42872574935920e91a16718eb0951838a34b71d42ca150e41cd738c690595c4ea4689236d667ac7043cad3e04597ae22c926469595c48d9e90e552123d17484946559b58e59b2c45c638fe93a364bbbe5e4dd07a585d1f47551861a8c659a74b94a7b35) (k 8 17 0x5393e45069d56124acab27d99ac9645553d57782cc9710ba3acf5515b49ee16b2dc84da4aaa93eef2cd5d2aaaec5c4f96647dad0e5de8b93f4f70aaed6427c652ce7a92c24aa98e2eadaacabb29bc9ad4f55d24e8b9df2d1de3be7a92de59962469c8a040c6ba2b279228225c427c8a409e6f28d216c2a7e20529626564942070b514f5de38c13e754245daaa4a94a05ad8b951595552ab171de63acaaa9558bde4aac26e2114116f2dc955c4a52409d445902559f6ba35b3d595555748eaab71146859564f9255955d27dde1c657d562f792caaaa7a27cefbca2fa92ba8bee4b2891c52ba7552d1335)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x10001004002000010000000000000000000, 0x1d641b480410400000000000000000000) :=
(br 113
(br 138 (k 8 17 0x40abb4339483d0493a1e2dd27282ef4d50f4b2a643e569a96e0d647c8c35cadde83cf42e4fa50af247aaa172914775a31ce5ac8ef9e8c712317395350491d0b4aa942692e45ca442e15ac727c6b2bc913944a31c95a86e53bc672f2862569ac3cc7a58af55d4f41c2bd5aef4d67a565799797439585ac8ef45ce5bc852609172055d1b4948da8ecd542792564f8af13795a4e97a75de24aaca829d8ba6a27d174d572bf) (br 114 (k 7 16 0x12713f0f0d22248d8e8af2ccfa2bd172dd3a8721e1f45ba750f5918243d5e55cbcb2852bc89ca6aa713e4bacd3a791274bd23579565d08f4bd3749d5e08f77a6e9398eaf26d831302ab672ce6f0953d25438ba3c92212295a1c79ac8592bc9f15e48a3c6b89830a442d97ab425e47c5d0b2ce3e98f21437a191f0f539174348f28647ab58e08587a1a8ba9d3e49c65a570f57823d2f22e4f172bd56cd) (br 154 (k 7 16 0x559662fc794fa74c74745fae463b345b95e15e5b9729d438b9474af31e5e9e87d2349d3c8a11f44bae4ba12b93b169db32b6a325ca751d1757e13e5458ea722c5453ebf13eaf66914668cd2fe523356f2fe7ab285f8f243ac27d0794fb353a2fd72352da3e86b1395fa7a9785b1cc9f22d0e691e49c8e2194e8874f52f2fc5d5ca3a65) (br 50 (k 7 15 0xb93044a590f477a2e2e2ef45eca9d212468792285cbbcb331c1acbf5ca1245b2d744f525438b91f65e358f2d2877d963a6d182811594947d4ec34c693a31eba3bc9d9289d5755986e546395e25c43b1d720f36560e145650db2834a1b654e892965737527aacae2d68c745eca3be3a44c5d92b0a86843ae46b3690285) (k 8 17 0x22666abac71672b1669f0c784922226590c4899b5714e92f44c7960bbc5564f1704b20cd63e81a4912e90e66b1c92aab2b13d555722e47d4e942ef24aaac5cb20cd2cb1c9f2cc2dc8d465292ca4b173bf0a0fa3bd175ca1ca11724f94259a4a5d1565996e6b334da274a1474cd2450225e77c756d564bf2744e9a4a8a4a9cb349186a144f561b8aca5c4ef4ae3aca90236a1a2e2c73bd1713e599de8b9b44253a3e97266d74811751f5333353b0d92894ad2aba128d8da92dc50d576aa3519a9e8c74acef8e9518682e6867d91ec72565ba7c5facc2ccc1848fa8ebbd1719b0d928669723351392b1d5d23a92abaef19a2e64aacabb1725e92c36ca2129d2b4b914e3bc7d4254222f092053a0eb77dc5855ca16aa45)))))
(br 133
(br 90 (k 8 17 0x6b4bc93cdd1f0312f49c93c3d1d23a93abaad81afc86bacfb2565f88f2cd3a7d9d620cfe9f087b95967dadcaca1aa693d5349d22a81a1e690b4b927a914de469d951424eb28d039788b28cabc3e5643ceb4ec4f63295a2a9108f8ca2a51e0448ae66a1ac1ae7a8b22426f3f5467a7f13587d5d033ac95a6e665719ed6464e1e75a06bf0c6b58fe30926aaa8c9fc4e3aef11d4ac4f4bd137799a7593f2128e89e43bbd033f9433ed2b1df134f475cbd12c72564193e3bc8b274c74889127c9d5c99b07) (br 114 (k 7 14 0x334e94bd4f4ac4654e598539664b947374f91e109978aea72b4b395c3c4a49b9ba328693a10e97cdd5ab70a74e8448eea3a5935475234a53b50d2b878b71fe7e2122e9230f56bbc1fd5a5b9665394649b1c3c9d295a5e274ad475de4b859a74cd2b61f032564aca76384fa5e47cdd6ed3) (br 138 (k 7 14 0x1077d9a675aba95a7c7da4e5f9d6b301f53a9f4ad1d519223f92b4749f246ae5ed57474919f85cad3355553748d29253594761e26a94d0d5526a94c1dd6ef25615a8906d5693e4d9825b9fd0e224932e88924d46c7) (br 50 (k 8 19 0x5c51d4b46092275bbc770c6c8d294752d77a2c77a3ab89b4812b284d7443ceb77abab314e49b1c475095667a74a6e43e3303122aca3b0d122224e936875a7cb0ad30f2320b3ad6d7527d1663bcd36d2d238a329113e45a0659ae53a252691f48cae5833531a31c8b2ccef7051d40cda0db3d4b6e22d391225c1675193a6ba8684fa1e2c8b34a4793e969165229d4744ea7ab93a66b950da1e844a7c834ad820fb4f90695b04d63092656e141f66a4352b1354b752434e2910b34b50d48c6448e0448db459a327d5653a18f3d0d62c8fa599f674cd573752e2424912e6ca40e3a18eb9c2a1a2e50d3690285) (br 66 (k 8 14 0x11d5a5415648eab2b0a5a59cb39e9d3712c231cfb3bea296c346693a810fb63966424e09d31d2e491778979de63a1f3d4dce946606335592e466ab2a6a7c9b9df1d12d4759a77a461b651de4767e81a5620696d949e9d2b4acab0a5b1db8863a0771228c722cb33bd0336e543e8c741cbf3be5649d4f2fcef8e8b33bd0603740ce94ad0d668fa3a47950a52a72253f85212ac8fa4752f4b52b2ac77a566d23a41e1477c3572172ef34d034ad0d2053b55) (k 8 19 0x134a71b46119a60ca4538fe5fcf413ebf1e48729d222ac3221c793e82fcb23ca7c8b66838922268fabf5ca744e866d3e598298d719134f29d284e9174d2274e93045d0c8a5a5e27d4659881967193ca74c13a4fa8e8b72744eaca9e9d669a7c8b11d5fa1f0331d9a07d4f8b241a7572450c725c8ad2aba1b48d4747d609220d494aca9ea7ca8aca9ea1f0314e1ab1d9a11572051a921c3d24445b353a9e89fb2a5209f3e851a527d0ca74c118e5953e87b344e8b2b9228541b61e5f8839f7696e53d1f650e64e918266ca53e2e4508325ca8d1d245de3049117e9d599293358e25))))))
(br 138
(br 125 (k 7 13 0x2cd3f425350a77796663877a0f099e87f0eb34dde9dc1a1c87a0e2133d48dde52f0631ea0d8d3b8b9ac9a9429491dbc9e445cd6438f37514208a409fd0e164812e9173581e5de40cacb349d6421512308af569225c96a358a8a6a84ad4a8ab4b73f8ef49ba421e8e923371d7237782d4fe4e92653bbe568398ea3) (br 117 (k 7 13 0x1414d52713b2f43c5a8fa4a4a724d42161779178b4e9672b2e228ea5bbc97a76d349e57550a70fe5393b2724e5bcbd232aaaea3a91a6b0f779662b48f25647a24a763d0c24469287097791659891604b94be2e63c944ad27494a3cb4a392249cbd4f505de4f83ca748b9a92f60d598b85d5658f07) (k 8 20 0x84972ad27d2b4bca329c9305fc9ef6559274fe5e49e2e08b5f90755e6e55abcab959a8a9e9aa6f2713a2fc8343a6f3f10e28e6e53b1e561d2979472741c459372ad472bb58359262bd4f2bb189b9465597f2745c93ac69bcbc25ea19b963c793b2bad8ad8bf2cd572741d1709b97e55c9d461d32739ac72ba98aac9d294dd6314e3fc5cc5aeea7ab20fa7f1ad0e5b5279b93fb198b50c5cd553a286aad3c9f53cae964ac63cf4518a3935296387f274a79fd3ca5db44b58e489ca4594657c7429d469f95f632963969ead943b0a6f2791bbc4ad8e9a8a3aeeb1a3b4331e4393a2ef2fb1cac848fa97c9427656b1cfc51ad64265e8ecdc5c9424ad3dac98d67d7bb1c8cad94e1e4ae308d64ec9c31c679586d31d5a41c1dde0da2d8feef8bb4ccb13d52d590b9a5a525f961aca7b2b2869294b11cb350c8f9ec8dde65c3d1b)))
(br 83
(br 114 (k 6 16 0x60a1ed71252266624a8ede58d2569ca1abaa4a9d22632466caad9362266a69899a5f2735d0fa8c0c3c90e48895d1d3a56582ef) (br 154 (k 8 21 0xdacd2448d194b0a3293a9e14659584b9758d33ae661a68182a59c4a9f668ef204b3c1869a0e77e6477ac266da539b787928ccdada74978f25197e7499a5b44ee0436ae44ea451d0ee8397ecd19aaba3d94759a63f95e1f432ae432c74b4a736f595464ceb6114651857e74a244e9d2ba88d124372999b49d518d64397e749157217fad1e4e9de8b90f29dca8a32fd99c086d4b5758e89f28f036681b47d4b7527480a2c9141168e4fb342a29e9ca66b933221cbf2775381474cb510839b441cda452457260887a568e92236c0c69a7d9a2068d9f76353c154e8585229d2e51d3285919a599af61284e913a66d0cbf6a46b3d0ef2cc4f8da599a4518f27d054354e87d508759a69f31d9b29) (br 50 (k 7 16 0xb92050d1274ccb2c29021de6d2065a2e63a27319ae89d4761a51c77a2f2f1e42ceef2068e81a8cbfad851d465fae5594251d436a220e87bbcb31de4d9a7031463cb1e7a1b50922e59a74ad94d9487884b04869a55b466963c90f9784ea82ef435465f8a1a336353d092868c9a51d2e67a2330325e9e97e8c96f0734ceb99884a74bf2b6532521a1650d4e83be7a319657375) (br 170 (k 6 10 0x1d66ba3b79424e912f4adde938a35b81b27c8969a144247d2050b2911dbca12749094750a94d4427da6a191d778b94d96f3d) (br 186 (k 6 13 0x13d2347d0b8c94778ef46d03cccf492eb4b217266cf6a227aa89670a424a15649d2450249d6d122ef2de1a8521ab8869a4ea0a351d928b75b4815c55d9e82450aef26cd349eca35) (br 178 (k 8 16 0x66934938914243177a0659a744f55baea34a186b28ca177a4e6d166839df511274660659ccc49e5a92a9a49539cb8c7c094d656d62ce5fbbcd349e7e1676b6053f9985998e99ae509336a2204f231cb31f683a1eef0f277a33039e90f1b48133652850590b2b94a4a14284f64a594e9254a53d13a94a1c79368a1275022e6ba3a61a568d445d0f3ecc743503668bf3a5722746d3491950cef9ea521e477a84a39ae41a72b913e63a0686b344e67e3c9a4819df3d4a50a45) (br 202 (k 6 16 0x7d6695b5122440a06869de9d1a65b9de8ccf529037819855adde3bf021de8796e8c98f3d1849d22463d446697f339f845204f22ccc761652851de69a4e35) (k 8 17 0x234572fc2cd3b4d30b4104d5693a23aef2dcd33693f4b6e221e8daecf49ed6c334791f44d1245c942669b51a3369a1b4599df478ed445988d1654d4751949e07330b92448196677e14acdc4819eada8686396e77964814369a164b94a466a8427a94b34b2269425cc9440cb99ea5250ada6d2a25093b0d4685084b79184bc8ef30d6c8928e77d4481a1e77cf63a8515a1096067a6d1347dbea9a112509b47d1244d4688130a40a1a96891a6cfc96a1aa6902374a50a1525a4752d2691d1a4c2449335b52da888cc0cef9ea52334939de8cd852d0cd6d6325c912748eb58ef2b7d75692066ba8f5b0c12e75ac0a9a3acd3435033ed9a35d0f1df478ed4434e067d869839df3d11743cc766ca64a4523a26ab634c5ca13471a6a1d6d3a3bcb734e7a3365235))))))))
(br 148 (br 68 (k 8 16 0x13e2290a9d284b53944b5399a9ca0c79a8dab549485396aa6952db8ea4698f69e97e2d5d3bd0a13686d569515c48b2053a5c4a32fd0a2ba9d328c71d7175a8a1a5e4f9571321ca314689b2256bbcd372c240964a1ae6a42857bbd1721ca372935204899d2c73956a4f49ea1ca36086d0949d2d4e556e044695a2969786289b1c9a9b48b257095a8ca2d063a8c779d6bf4f4e99a90b6d06044b256553a1df352058209f9ab2a36a74813289f206aa42857946ef644e932dca7d) (k 8 22 0x27c3e95a558e2ef45d793947da4689a568b9662152b2b5de146ef32dcb5b051914b23886369aca9f4cd424848d64a1f4348f2388333532828c8a3886b355e6aa535552050a5a83e96647bbccb72d1c95a2e599cb33084a849d928fa668cd568af0da59a6a9d3289d3350a15aef35cc1335ca5aa4c5998e7289f45cd33ec7dacce54e90c59884c95654d55b77935275815647d2b4cd194852d5264d07d929ca568ca4296a66887334424cd12c943366a452ca9a9943ea14b50478da8777996e54e95c4e8ca348321c4e5286126698445966729de2560fb3544d967da7c2c8e2424af47906ef24e1951977996b31de65b953a6b15a5a87d0646949ccd11345cfa66a1204193eefc09f4cd4244b251716b4313e90620d3e40a14b50ad28dde8da1e65b953a7f)) (k 8 17 0x2867dbbcb325e43e3269c0c20dde598ef2450fb88879df710d4623bd033685fa1f034acb31c5596128caf242522efae90933503250cd2e64a1df25ae86240dd555034923234652f2faa6a4aaacadde1a571244b37d847a7cad2451981ad495a4a419661fca35b559334d3b8902852067787796f6341d4fccb7297a363170341e33350f645a5621ea1c9485395352dc9b6b996394b510f9290a5a9cb194d60675863c1d1b45ce5699354acb516695927235194d4852d60e465358b919214b529e4e64f355f8794bc0c49c9a9c57e97a2e26a59a2e8699a9f2b56eeb22e72b4d3a05aa6a9d5fa2e4b93e63c0c8b98eeb35cfe1f4ad2146519675ad4e509aa1ab91f509819a620686afd174bdd672a751333))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x10001004002000000010000000000000000, 0x1d641b480410410400000400000000000) :=
(br 98
(br 116 (k 6 15 0x17e9f23c23d569724c9b1a672a9cb30ca3e94d21d1b18c8dc5ccb3bcfb327075388f29cef32cfb59976912dc5d96e22c5f9541d0b55689) (br 68 (k 7 18 0xe23daec3688a2aadc3ead496a6b890da22925434aaa1a9edf4450abb48d3bca334d2a841168ab16b29625193480fe9f2849b2a8d21693a45cdabb1ae658f647aaeda274b53ec4c949555d50d4f47d8987f2d4d32f0fb35cef5b956658b53891e872da2296a2d4d2328fa6b0349947d23d3e4d8714e96e3d956bf) (br 140 (k 6 16 0xa726ccb2ec7b2cc6583fb8d0743d6e3d9a69d10d4b53dc08157652dca74b5ca698a579ac8694f525ca84ed650fa689edf54d2a843a9cb348a1411e9f6b9132fe06b5) (br 148 (k 7 13 0xb74b91644d7655134358675b4aca4eb7208aa349b45d9a638d1e3d99687b340fe879a4397792121eef8381cc845b61eef5b834bbc6b334f63ecb88d297c3c7f658bf69a7421ed8bbd3a29da625ce534c43eca34d85a6a7a69127023bc97256d35e6da38cfbac8e5159aaada92a7a89df4394b224d34aa13e50b8d0b43d072dd9a8520e25c47a7caca85ae52c43cf52f1ad13565f6b5) (br 52 (k 8 17 0x394bb1b4492d46593d5050a32c7b48964728a43590e66b0a86a84142b52769ab2a7a96a1a7109d8b95613631a145319c8f1f4cb438bb0c48b16e3d90a9d34cd619c7b29cab2dca7ab25ba74b55f88f1eccb34cfb2dd9b49099dc5ad9e8d6d965a1569dcbc9dcf44291e3e996870b74e9a6bf1a67d96ecda4ea4045998fa5ae469a396caa0a2a4b46baad4d21e7a22e55d2d591573d1a65aafc5bb36939925a8a8b1d657525697b333520658e1f2543515a4e2444d3a509226684f936bf4bc3969aa0c4c4796ecd9d8539665aa14b732c8f13e711166999aa1438b52fc852cc9123c9b10e5fa9cc60fb2f29a99d654b1de6bc4ccd2fd5769) (k 8 21 0x2ac488fa6b10b2110a5b96a55afc4f97e5bb344e89221c4ec84819ae698f6bf2a88532cb76684fd1b5988753a147b488fa21a711deb720ecb13a5396e5553d29a97a7b9120aca27ce52ccb766a1429b212a88a2489a4299aa10a74293a599963d97691ac834d7e3d9544296ecd04d18d0a5da447d32c334b1a566b9ca8526690b629d166917347da6a7a8a8852449d1347dbe89d22d67720554e99ab717dca8634899a8514155d33be89d22aa255d5148d33b293355da5635519ed675217e4899a8519a6badc7d0c6cb0a4933c8a74e5322850f691a69231af339e8858ad673210e908851ed7e55043a9d0a17e855993a3d9769110a6596ecd1f42a99a242712dccb4e89f53565554e535d0a29c9d2cccb1ecbb48d66f20cb4397e550b329c63428f6911f45bb341af2b4ed3749d33a6a2a43515be88ab2d66d259))))))
(br 90
(br 148 (k 7 14 0x27b093344ba4e5b97e22693c860ecb1072fd2b4f90753d2b63a2e59bac3ea1226b9560483a16a19f49acee4224eb226a83a865ba1e7a4865e13a690b5091f4d646d2f89946fb0394645f8d66915472a4e8b96f094488723c6b2dcad26aa128d76d7) (br 138 (k 6 15 0x4126aaac84a8e54fa48541554505de90de4c8a6b698ea25590a5a4e876e4978b595144a5ab297dc444aadde59883cbd8e4bd598bc2452d3d48692565091ed426545b8f769604a5c251269) (br 133 (k 8 17 0xc13e94218cab38a746944555565accf4a498486b8a2e33d54559b28596e33d5663a2766a2b22aa6b71dc85663aad277062745a17e9ec7451a7b359d89ed65795955118421c639ec769a0ee83bbcc755c648eaca5951d27cbb177832fa8da67b914431d038ea274d2925dcecab9e8ad20da91c4a14ec241ae76558c24923a59682ab8ca12e412b4509a45f9f50918f1dc189a9f509dc853e6abe9f49ea42b4e04eb1de32a56abc7509b88551f51d23c932b4a2104509a477976729f44f54251c749ec26765951d23a3ede51952477c269a1fc8f49c9731d5689) (k 7 13 0x3ad03135818288c6bf7582b4832cdde5bc2484af289091b3af259a87199ea7477a6aa89795940b46321c931cd443e95a9d1aea1cf6323bc90e251918e3ed6e18565778d7b4a331d0a3319f45b91e438f6554484e912711424e93eb71ecd23948bd0c7f18e6ba2e72adc9ea2651bbe12bb))))
(br 96
(br 81 (k 6 9 0x7d274cd1e43ea3a3c99b355544e8ef4a4fb15159336ca3be522527d9aa2a65077a244d2b3293e85a8e99ae5) (br 102 (k 5 12 0x12eb340c9f87a0e5ba14929544e8fa524792c85335095c3d0771994e5) (br 60 (k 6 15 0x1290f6ca650d41d5f48a92e498b4ac9144d1266d2141ae72a146d5383ba9d194d8328daa724d3e135765504513e5513e851341fd3e2599692690719cb19428db1d) (br 137 (k 5 9 0x3e93a450ab13cda27cb74e9544ea177521234a328ea146509f7798e6b95ae5) (br 53 (k 6 11 0x11d4243290a1a51d4247da5eb435cfa3494ba4e443489f328fa4edd442a3272965534cb5913a3485a456128e8fb2f084d94690b4ca8ea6aaaa2a29cab4a4b2c2484c750b3d) (br 25 (k 7 14 0x22471a52426164eeb443a3216475a7749349ad848fa4263b2f10a29c9dd682c927a49a47d42484c765f831195e54971a16292694647d4765f910aa448fa4e8651d67d4750997dd432a2a8e8bb293290ca3eb52bcd449d2571543d64569765b9264e93e0d22d8eeef14e4993eeb34d0332d0f4b0551951584a32ac8d29aa3a1b4164d28513a42954539950f3d) (k 8 15 0x2922443cef41dc659485426162dcad2153bad1128c8494675a13b491648a9ca32a24d222bad8489d2acfa2cb194263b2f232bcaca34a922333539549858449a51913a559f51d97e44b2af2a88aa448fa4e855454652142da1e759f51d4265f750ca729918aa3a194aaa93290ca3eb52bcd4442a7443e0e9588e967221f449a4c550f590aa16865348fa8ea1238c7f6346154456a24931062ddc69d10a2a9195266a72c2c6b4d2848faacca431c4977a1e8ba36859a7152ed0f4b1255d5651951584a3255565ac86534a6a8e91d2929489f849098ea148913b152328ecd41653a448da5516e3087f1b54e449950f3d)))))))
(br 102
(k 7 15 0x1364982a4f88a31c4f9646387f4793e79b289b43c932f22ca3c9f72b8c849d21e4e940eca72c2c31dcabb16e1f6b718c7117e4f82ca7d2956d949b42885acd0d1ac7126eea27cad0a9252a8552d62a977491c43e936598e2396242a9a7291e4a48566a092c24795694669a52bf27cb772a741593c9d36539535858164ce8da5a85494e57193a5da449a83891e4fa1e8baec9d2a859956e32750aa1)
(br 80
(br 66 (k 6 12 0x4ecab4750927a7487921ce92a855d490b28c959ae21c794f91ed32deb228c9784a3aa712f14c552e2d4b12b4a9a9dc758e4bb8c43cb2166b22dc9729cef3c877a5e879cd23596121650f424aa9d) (br 86 (k 5 8 0x25e7489d0646d0a89d8483c8d4ab21e3b1521245) (k 8 16 0xbb22ca303d574979489aa88bb25ca38a915224cb0c91494a1222cd61123eca5177490951825cfa34ca428d6e698ef4d44734e5315047ac8e9b68b75966a3a4e317229b4036892a377877b23293a4e2453ea128ec943a62a21771524ab17629c4d3ca16278823eca56502f319595b47d948798b883a57170fa84ca54e268e92b9571503c883219484f4767a0f2691f51d4248b31e2ae33689aaec5d9f51d4264a3508aaedd2299963885b8ce38aec1d224ca4795d8b46cd4b748f2631135dc5c1e576e30ef23d1774847aee26891d2908f21684844d3493c793a62ea70e38994e27aacda5525245d293bcf24482a2dcd214729224fa41c0d67b53956ef21c5b559425761129edb55987adc29cfa84a8e2a2dcef424229f64a2ac871de0d2ef87976b712187b2c9a9c4aa9d)))
(br 72 (k 8 17 0x594254e42d3e4666ab290716631c3e4a29cbf72b2c2fc9b1f5caa31ec27ab4a3a856355d0c741cbf3be16539771911742d7d429265dba4539c679b290b0e53d38d09aa85367a4b50942a9ce32ee4a21e77a9ca68c30b38dca02c8f2e35f9a6859de8cb953a2ca8ede410e55ae31d23b65acb72595a4054ef26f2a2fc99d6479b2d2455a76728ef26f2a1df9539a4638d3b5ed238ec241fcbb24d169dba62aad) (br 68 (k 8 18 0x18c251d21226a3a0631d594db15232348ef49cb78482d8b36d09a8bc2427d0f5b8f6698aa7421c8a3d9967d2da94ad213eb710f208323ea8c539467b22cd44a47a7482fc87a6887229d23d8495130877a1665ca4819de65c253a3bca72b4cb3a428eaa8aaca74c24da3a44eacb09061275753a6134d4d49a0cbb4a744929a7488a32d033bd3b091b6da2acbb34829c6777a8c7b3ea3ae516e32d152acb71c57e2dcbf8985dadccb4395465) (br 78 (br 132 (k 7 16 0xbf21c16c5f9fc779c68bc3ca339853a56ef4f50738cfb4f8bf1295c5de8bc3c59a7eca8503ed0744f83292ece309f3fcf5de24f7d1de93916563bd278190f44d6613eb2a145997e41914f3250ad77a7e1c177a93559593e3bceb5989ebbd077dc5445d37495135f93e0fe5ba7e519777b1467327d6577892b8e1e1e51325697bbe1621ee344d962fe06e5) (br 60 (k 7 14 0x115654548539429d432cc8a429cb191065386a1154d59477a4e698a6b89653ed5581d251942853906410d59119651a2a590cb59b3a116cf199a921465cb6d0832cc8ab280c9657908a20c65ca40c3934c9b6451942d6422e472ec9f538bb3586712c9f428538d64526e2a269ca69) (br 140 (k 7 13 0x1462c9141a9f422a7a438fa518136d0f66922e1c86a152b23491748d2faea5253d6750e6a145175955d86b94658f6551652c94d16645184d21a5ca2aa1418b50c82450d485c08aa1c47b28d4d5d4fb25) (k 8 15 0xbcb227d22a1a8aa1364142db48aaca429cb591c4429ca45445eca85b6826a9c712a8a30aa92b2c71394fa32cb71c42d9266586a268a33eb957559429d4656c546a53d4359171a0e818a76985f1c4aa85ac964129b2afa5942828cb3152286586a599a81564ba144d5392565906592a810f53906592ad55650519648ab2c56b2196929651503934d2522a8c7b3e833914350b25b955590cd24115292ca92a52599645fb956e29cb32dce5155964a53b114e53d84b9642097c6b26c4a57e898d6b31135994e359361d4282c8d6bf43c9b0bf5b976e5135495555f954e21ecb71554965285454728aa71c482ceaab2a1ba92aa86e444a44d5f9363eb94550b31510a5d9c6b22dc7b16e1acf715156a1a1a7d8d60b2bf1ad6617f0f4da1411d7e43936269569269)))) (k 8 18 0x59a15253951522a72ba48a86433b5194ad2591ca791299e9174a496a2e85b29194a4b2a32bcd448c8f274cb54d135ca2144d4f419aa84a6f2aa8522ca9274d962b592521a6a71fc9338d4d42869ca6aa7283c9cb658adb45da5221653a8c85b4d0a1a925114ca5544ac1cccbd693eacca517aa914aadf56d04990a711e65210b29a8913309d34d2a29494d268f325728a738cbb8ac245b5caaa8949d23c8636d8aa4a2a2e5494395263d12651c56122d14e3f92671849ad271a1442d64429e46db28a71fc9338eaa21d3b2ac779d68d9f6e906155569595d2ac8325910e9d9e62a29ce32ee4b1d)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_1 : ClosedState 0 238 (0x10001004002000000000000000400000000, 0x1d641b480410410410000400000000000) :=
(br 52 (br 78 (br 114 (k 5 9 0x4b97eb31a677adcbb035a3d5e299963bd0f32d033d96a3bd7689) (k 8 17 0x81af699a5335215553149a98a5a84593d2f142629963e91e87334bf25e66b044ccbf5989e3bd0736935819e68e67045c5cce22e9a9492c428a6658439263f96aef45d0d1b45fa2c8b97eb33388396abf1fcaf2cc7a2fc972b18a284c50ce1e9e46b2fd6638cfb2fcc540e2e909334f50b3144b2ccda2fd1649c8b16a3d8f4bf0b72147b23c6d4389e3597eb90875643d13cf65b91e35a844e66a42a4a8a9e442d15438b5536b2c177c3c858973195e2c81e529368b28f08a9ad1e538f68911e5ba4dde3bcb745aec208868fabf2bd1229c2584f34cca79478a62fca72cc8f14d960de288ca6b44c75afc5fa261911e329e56e20e718828c9f43ea3cce5a84717ca7125316062fdd67da3c47912531264491633add7225644a0e6b14e5a97694a2a8716b1314e5991e32b35829f)) (k 8 18 0x13e59c54328f62a86d10e651ad82891c44554e2189a328aa454fa7907f43c22ce247a7c57a4c5787e3dafc86adcb944b14cd09730425576522687b32cc18a8699172118e45ba41357653886499e48a9292264222cc79e84f1e65e27a42e52bb74cd4da4a53d2246f6528a9f44d2e509928c1031ba5771538c43252a718f639173d1d2892a886a9e292e332cd3949295267b350699b66b656684f1046b0bb2be268b13e49916cd10f55d5e8762a845995e4f8b335cd621c791ac59538a73e9120369323c6b2248b90ea75c90b4a46166a140fb5d9c43f4543894c86adcc14b84b20c22c7738892299965b8f641b146125c31cef4193e3a5163daec8598a5b92b454e977a4c1b49746caf5b916609963d89722d133a46d84a25420ce6ba5caf27d0ab5)) (br 60 (k 8 18 0x7d24c4fc54550592256e779a63bcb7848ef2cc633e81e88f40cb3a8a327d22e819a6b9089778da1fd3e81c264a29e39912630a72e48921c635191e429645b9a67d8479967d2e69e188fe9f0424f9b62a4a434d033be92da8ef133a6acb03b0b12134592ca418cd642154e659664191245772cca728cdb4466da2d11e4189a20c82524b244c24449494e6da9295d8c9f5ca9d02aa9cb72bc9f42b0416695a2e81c94658f65bb953acd) (br 96 (k 6 9 0x2e432a522e4cd4363223ccb08cb230a740b29d8a95e729f49487d4765e8999a21c538ee8a9047d334b21de1285) (k 8 22 0x6743cb5455163d9060b6b8a06871cc7b0ca869663591e8b20cda9d0834e95410d261f906590a35358a13e9da8e2a928c5749f43fa1e0822aabcbb23d3e4996e4247292d3e8425ae2543c5a31129848fa490aaadbad3a4fa3d5184e46315d466590a5b8de86964830630c47f104fa2dcd6378ca9f0654f8de3d96e419768b06b518f642949555294e494aabad104fa08777996a32ee12e54ea3a4742ed03396123bd0d3963aa32756a4953d62422cc73d995399952fca727cee24c9d358aae54e532b2d497525516a0509d2d4aa2d10a0c785a8693d5471976e52a85b6d127aa863b2a4a5ac755a1de46e064598ea329c319069d1766391632a7d72890b706b72a4d852149d2a8ca28ccb2bc55628ad2756a21ab53963a27493849840fe209729f1ca1ea8d8a2125ca8d6a154b52e5191464fa245956849912ad428fa71))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_2 : ClosedState 0 238 (0x10001004002000000000000000010000000, 0x1d641b480410410410000400400000000) :=
(br 52
(br 178 (br 148 (k 5 12 0x1ca851346d2ec575123c8da9a87959949465ca9d33444ad4448f2c104a1a96aa1) (br 139 (k 7 15 0x85057a15a65cb14bb172279b44d334448ca6689ac1112b509f40d0d3950e2ece58987123cb95f99a9d03db14e54553a1650d3950a368a4a14713959a0e25f8ce66cd4855aa441b4e54e982790b34ea2a1a96aa1) (br 85 (k 5 10 0x42976c5334448d666b04b51343d8b5389829d0714e9ca42a2a1a8e55aa44a1) (br 184 (k 8 16 0xc12e48928481a744e86a32cd45998e6d0ca62c34e50bb3953a2d4cd488f2508ef4cc6697250b8c57942c518a3286aa718e72aed15eb9254e5154b53346c869cab7115a795c3a58a46dc65da2b7726696a375325a8dc2f366321e5fa0e7790f3bf063be1643cbf3bf4e2171e3bce5978911e4a117e77a77ae2d4a12748397f0b1975310f41cefbbe3cc9a0e65aa69fcd90f44c5cc651b4545998e779ca868cc72a1b234386c508f24e8b51b45aa2a72a74c6328b4285c6538cb3ed8a275768a87db1483b8cbb2370b457362cc853950d0a17194e5d98a8af5c62a2a369ca86c8d0e3f) (k 8 14 0x6d18a5c94236acc36b0aef31c96a4b0316677a0663d243296b5d13a66982e51c6236911b58b0d0b5122ef368ee5998e818cd2849d2d465a4aba3142d1e43d304892d49d72a1b9511e5794e394bb4e86b3352208e9d304f2508fb35c879aeef1dc50b1c6b97703394629ca6bc350e31cb3434e5226748f250ddc338f635d1e839968d89da0e3c35dde869cb2f1de49d66819ca35e1a870d872862b50f26d2922c8da599ca9d1945a29c5da74911e4a118e368ee819668689d72a1c7f83))))) (br 154 (k 8 17 0x479963d872b2c4fa3d7e08f4f994e53c8b68c53972abf4f472c84e29d0bf484e5454871e53a27caa4f5211e4da910e54e8da274e23e8f2949d2cd1153e874cf4aa1553a62a841fc9313e59c54c53e8e232a3d9c53a0e91ecaac73bc9d554779264eb943d1f4749b5121ca5f9ec4ea7a7132d221c49166ad42ce551953a8ab329ca525a942142874559997a7a358f21392c9546d66b043e8108b27d1d26d8aa7a49c608f647a1d2111ebf4e8479837131290d5512b9) (br 190 (k 8 17 0xe5314167495c5614e98262b8c8c855a748931693330da12a925a98250a1329292908a4a8260c247298250ce4565394e94321718e523684d241ca9dac9d321858c5284c10b5566923976228643951ca2cc2653552aa909ca5555b7184264e8dd252185dd4ad89ca74a19092194db4a0a32a4883b1493998e5184396928cb161615ec5304a11f5c70d09f5aa4a7282ab7aacb2a3bdca9d284cd2d6524a54e286b53966611248ad4e585d742746240cb2314d740cb73689f908ee13a609721686a628da2696b0f35d66274af554912e44889157b1436a42b5778cd09185926b563cf42844d2747d2133d1ace92c87d274e91e462332aca7ab92442256a3e972e91e4da1a642ae489244790b51e49a2aa845d9229fa7a4f9663ca76423a5cb15) (k 8 18 0x36a7a1b65a86b142e58a668fb252aa86ad44e8f315194555194553a7496a60b94434e5978e535c8f244ae495154b53d1c68ad06ee2749729c910faa14668e4b5554f452656aa9766b9ca87e3c69a4e8cd1ed639474c54aaa8f3d316b22849d1424e92f4713a57a2a358594358a5d9c69f0e54e8f6578c2358e5719761ace93962a394594358a639d8429ca9d2ece321ac504fa7642244da72c5462942448ca274da90cf50e07b448e29d2e427b75394b5488fa4eb34c1284869cac55582862a4299a5ac84591b47731ce59488a9ca9d3a49106521441449724eb04cd13a6686aa125272aea86ad4189ca92a1ac58b89d1f41b5de81966c2aeab69033be7a2861ac513a6098f1512159a06638dabaaaa86ad46502fd09626aaa0aeaaeada669c53a7496a60b945b95))))
(br 142 (k 6 11 0x45471224351945ca12428e22bd12b51e42728ca14e52d522cd17222a3296ab93a48a9e4da14e74a145c50a89113150d4652cab427a859cb1230872a1d3b436328496a5c8f2c1) (br 178 (k 8 19 0x6d4e892869952521a8506a8c95a464a4a329d2324d1b50972872a4aad424498a8a724c49ce51942a4448a52cd059616122765272a1a10f35d0eb8a2f491662cd0e16677c952db8a2e72c244921aca89b1948b142099a7280761224d24e548ad42487a0d53a8c95a9c96a66984e90e5848a34887287484854914e9252444a4349d1e85a2685c53a63c24ca214128bf429ca910918a8b55a424e55aa241466d5d43d62a2a1a9150d55a244315a8b3048bbc9f51b14150d436ad43bd17368b3154e8419669d3282fe2e86a74e216a4d19432a7c146313296ac71dd0d44ae4598650ca9d36a1aaa8c21aa2a1b4615a9ca4a40ee329b50e21f0ab88621659aaca1b794650ac108ca7420ac35942489115aaa5a26a45ca15a48b94da0d4ad9289d0c50a6698279) (br 190 (k 8 23 0x2aa8cb94396128cc944f732acb0a3e96d1f5ca86b14615993950d031a147b2767a86d258a154565415b53d36a2a4f5152cb1438e4a8aa26e58489224aac81d9eb16329ca4486842cf46d485414e55d39522cd122ae9ca92ab49ca2a4a4cd13a5dc24e2b50c584984e9212728af488aa8685a494fa0554fa4a1290b210fab68c44296451adaca92284b953a5b55a2447d424e55aa2432a3ed54ae8fa25355caa12b6b947195d4a6129ec94728db154e8598d4ad15442d3ae5455221546d669e42b241424869cacd428c25a86d214594653a214f2c10da4cd0b55444cf56a2756138d3d9294138c5996a2a8e244cf56d0a32ecb51c47d36d550d62844a7c48912ef31e2ab9) (k 8 26 0x8cb142aab4e52d42b4552d522164b34e8e2188ca44a1ab918a929ca329f418f15568894550d628ca609cb6d117394b32bd8a1e8aa3c8e2448225de59b14e51553a5a9830916acd1ca1a9090b29d0f4351f45512519489d22523eb94f2059778ee86b151232859a750d1543519572252e50d4b9224711955a6698221ab9184893056a5e529062d55754553b496155d4341ebbc2ab943e9dcc71ca59821d3e31a25090744485a4eb958a8ca4459aea3e91e909caae912b51b40aa3139512328daad3341f5460c68548844a32910b55a3295d669645aba40761266a32369843950a394894e96a569c40e93a328fa0fe4ec544ed543ead4da1b4620fb15314652ca1ab906d3950a5a90d4eb042b95)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_3 : ClosedState 0 238 (0x10001004002000000000000000000000000, 0x1d641b480410410410000400410000000) :=
(br 22
(br 52 (br 78 (k 8 18 0x99c94b53144f5671e4bf09e3c99c912ee6a494b52725dadc71908879d6b70cec124692ef17631060922508fa38c95de02aeab287116e388faef9a81f491779c4b732d8a8a9649296a628b707b43c3cbb24479779b417e669c4b7494b2659124d8d6508b732d8a284c50a8c11ecb75a877a4233ade2a8b0b295922165491b58a43c910e25cb166a0aa2a5aacc3bc972d2a79c68c83dbbccb94abc69adcbb388bf1f4f2e5) (k 8 19 0x24c8b043b04e92a8c132a24c511531419c551fd8e77877a366714ccb304da2dccb30516894d8892cd5e5582dcc1638ee45a252eb5334710cb539764d8779165a5197287186abc74996a72a874abc7a2ca44c2c4d56557936c52ec9aa5e3a643155a843d5e6bb2c9b11299a2ab529c9aa1a71328da134e50f4652d4610cb3d065539765ab159a9108a994551347d5c99a7912949489334aa27b3526b29595251a89ea53355949a0ee5532cb7628638da45927291230b0ef4256e3daec3ba1a369de5bb156a176b509525224faa1)) (br 68 (k 7 14 0x42c579d2ef488621de63db463863814744b151819286222abf4bc31a4849c56420f28b14ec7aa954c0b2a3bd0322cc71882fd2297882849461da486396f0b24b33057a4493c3aa65bc5529908a324c912ae1ab516a32851916651547d2d5155746286ae45a9152d455778ab2dcef49455458b29d0ce6b85f96e33a8caf24dde06321d46499f4552aceec5) (k 8 20 0x20c62a4c8b0a33286a2a89a3e829996e91247790f848923bdd2a32fcbb0ef40d46b90e9125193e87a196e9124aaaf196b326d8a9118a728da9cb3415e84a1a5c936c52ec90c552236ad420e5fb2c3bd4e3ea2a459caa34e4b241e323d8539ecbf041cfaef094b236916a32dd7230a741c64ebbd271cb0b34c1a8748594e5da7a8aba53924a1a83a72c648aa4a4544d0eae522ad0594e95ac10256b38487d40d8a591b49ec8417e7196612e54e455464b94e8ca23214b9465569c422aad488ef244c751982498b94e82c99681a429d02ca75de269162b643151f46a1660f6a7658bf518e221d6e9d1464584ea2a26d251948ab4c17288b2bc930395c653c54bb56a44aa79)))
(br 16
(br 52 (br 154 (k 8 21 0x12e699f44d1543a56936a849130449972b51754b43289b4946539488e25c86d4e4b950b14489825a86d126b50da62d24b950cf4245153156a3c982612ea133478f665ec56148832e542ab3582304153977a2842aa44653974a6453d8a845994671ec2d6425f8e566a5e710e343a5e66b049799aa1b49b125e66da48ac5c43a5e66a848b9c7b25246529aa3a2e335767119533692c1e484d0de459943bc6d22caa1298a3e96aa126685a7671d49492926508b2a96a62a849799ac1276a39768b9c71213e48994253c887aaf7545411e71afe7616b214bcbf8b89f43ea427d0e3ca5e5fe25724b4a1a1aa4d1c435c6839a76f29ab8a775b13b71a0669cce729d0ca19749729214f4bf388550fa6d09336ba53d508574cb2a84a929a6a16698a1f49e99a9d608a1304712756b29) (br 166 (k 8 18 0x121428ca728656529ed55252668592543d0b32e529c9694a53950612e524a90aeb5d434e20aa9f2cc650e2e524b6148a745d49ec94cda4949aa9ca14e57d24f23eb0424ca74284e6421569286d54654953a26ae421a555d53a3ea8407b38923210c4e54e92139576b5047a446732c4d10e298ce3da747d0c659a14b90c445d753ed22e9a4841d7238a74b213b814b5392d4e90af35e9274a45ca2928ca44b92845fad45fa96c0cce1ac5) (k 8 22 0x22a30b04428e262a1ab92d462aaa173554f5152d64216a715257519515aea1a4a5ca36a74454e5194714e96a24ae562a446698a4549d368b286a84074251f5ca23c7d42a2a526c20b218cf5291cac4a53151495a5291064a8aaba9d1342a88215ca71850a6d10a7d292796089ed5499a5284c9440ce35064aaab94e22150d669554f50d629d24955d0851f4e990abb150b7464d76152542aaa485593a4798acf44d1494eb15720f636955153942a9ca711d23a4da564e946515728af86b14269ca4eabacd4889d094a132f5a4e94f4da3ec5415589368fb250b244ccd36b144e44d4958b0d5093d313151841c49190a743ea2a310dac513ae54356b7d))) (k 8 18 0x2147d2d4bb0e54858a5696a9115a7127427555a48e286ae44343a5ca3a4da86a458a12236ba53912509214931856a2ed19164613a55a1252c9c53a394cd22a214fa669651910a5ac2419125820128c2c0b1caf2ad5494b95252aa253555b5ca24f091f64a5e62a9d092b95154ea4472a4a0c8fa8ab04cd3c95d0c43e98a590a3628fa38c35737d1294648ca455a3e8595e4e5434378ce318d63d87b1f54627cb3395d2434cd8ca458a3a4494e50924c615a8065ca711b96299a0ca4a849ca591853a0b266a145aa529d60925122164b33e8e2c54f5721caa7184bb0b284843905ca2ba72c264a0ca7449551429f4cd069b953a2a8fa910fa5db04b93cd3410a5e62a929e4e94655a3e830a7a8aa15825c96b1d))
(br 10
(br 52
(br 78 (br 54 (k 5 11 0x142551844d07f2a8c335594b509126847a24aa8710e2539421caab29cb13) (k 8 17 0x1094a539195150bf8b8c52d45d98b55818b7074bf17e670f6912edde11e6b2146517e35874cd104254f8bf59d242d67a27cb98a8535414f52938982b515515ae8c48b85da1687122bf33460aaa9ca325c93e0610e45d2d3d2fc2799c338e24597e9111675a5ebb779172ac5c982870fa47922224b9ca88f14d0e5588f8bafc4ecab8ccf45c88713d4f2fd278b8c155cbccd4f8cb2dc4a4e2bf33567351554e52b245de1ad16554b94f88b1729fba885c0c85a7a2996eef5a8bb14c8f11267244479965ba2c48acc2dc6752441449729f8a8819de891df952e51542c84b28b32fe6a9584595535aa8c54ce7238d335d55d19485314b54fc344f91e658f64593565489a7284d34719a681c5c2aac0ad2bee554d4d55d77997293888f19c7b1c522e5)) (br 80 (k 7 15 0xc315494c143412321176ca8c253a768bba62a1355d922091aa266d1224ed177488949626553524890b948d8d267a9285267a3ecd6eab2b3432cb7122894a6161ae87922898a894a2e670d4531c445d12b716e7b5dad4534aa1548b21ccd0d6925a929134359a8b51361ac5) (k 8 19 0xaf43c63479540e972abd1e852dcb307f19cd322cbf2a87a0bf7296e57a250a74a7c2ed129b29c4f936a490a7d07114c7b3289a1e8da10ea721e9b4284b9664f87b9ac543a43d8a934c53eae407d1b5d25b9963da24b9063449c5360da86a6d0a5995e1ca39616891131516e3eaed2e0b93a4539ab14854fad421b8925f1506d1f48f438ae53ca4a49a91286ac88820e8aa61065164b92a83b3d44d0a5a89710425055a3c672a9ca394ca1e8fa454af2ad6a8744b044f91e5d92e538da38ca760b34224858587b5d8a6833144bf428caaf0ef4289ab32ec3bd0a65a9c13e855393621515135665d96b490b2a9ae95641d5784a1a8ca5996a26936e525a728a73287a1356b35628da2ac9f06a3290aa72d4bb166269ca9a9765ab159a91)))
(br 96 (k 5 8 0xbb1f4b51841f69223a66a9d152ca128506d4357294a329d) (br 92 (k 7 16 0x3142d5126295425134aa93d554c52aa2a9d122569947d1228b9c63f8bb29ce314e71a462a5949125fc1526aa28c8b1fe4a0f69144ce92a8e2146bb5a8116ef27d4715134fa13e9da2f1512fb28ab554e9b429a55094a3195123e88b1f49d368c410e699b47f1362a1a8ca147153e8e26296426c9f5a8da538a6ad53a1aaca9298b0d) (br 56 (k 6 12 0x729551d5a89a84a24652147d0e5848aa8685518ce543512478593a4b53eb14ae9ca9c90d2a8555de4ae0671b946d848328c8fa9d) (br 78 (k 7 15 0x43b2c6d28c7b077e54aa0ca3f8de9f16a62bbc3a2142a8fa1290a5553d62a9a9f0856272b039087d1885ae5565869394655d605292444fc25ca214b51498a919728ca910ab5f8d65517e359f472c2516892ba19) (k 8 18 0x26c7283a72aacabca790a4429cbb26d226114d1656548994350f44d9344f892a52e51465b9cb498491e2a936087578875196653a9ae524aa69c7990ef5193605e3fa7d660ca871bd4f49292479d2655132148a142daaaa9a894a642be95522a910a348832748634d2c9f422a3f98a3513692909ca0aa48916ab26ca32124d448caba5391368928c190e544c74c22248e984314350a0912be422ee1a893ead46d0a71cac52edd224828e9a92b144d5b55d396329cb348a8554657671a721cac0872d56daa68b546427d7e97a7a43d2431063748d65f8a74393ee5ca95422a1d3951948934b0a825e6aa5ac7512112d081d0f62a910d4a487a8c8828e99b252c8a738cca16e488bf3a4aa2ab218ea2444b8d0a42cd35b41d176e94e4daad))))))
(br 52
(br 178
(br 80 (k 6 13 0x77892a6aef1e883868ee4f84893c414f4cd36b143c957150719669aa4a79369d23504a1de6bea4b933444d3d2716e778e2252766a1a8dab5) (br 78 (br 114 (k 6 12 0x6b43caf1768f32c7b10338cef9ca6aa0b2a5a539a6884bbd1b42d0f32e527111e3d8e2268da91137a4b2289a3279) (k 8 19 0x4dd3eef4656916ab94e4bb16e488a6658cd2fce21c4b927ad4a33392722fc6b44973714289a27d0f0714a4897791359a07255544a27a9ca24a6a4ab90ef47a44ca3bd172822527a855575a8a964555d6699f66288513ec59f6652d40e8321889a55b160610a6296a9f4562e45c5ac0d162dc7b2145d93e8ccbc0c8892d4b91289a48a1c3397248afdde24acd2fc792456749166a185da45de1de2cc3c6988f779668ba069f0ef5388f27d5e5988f2cca638a44ca0762a0c56b5d24e819667783d49c21cbf44ec409044949569386444972410c459d04611358a3bc35a2cb327d6a8a90f4e414c713053e87923173025cadb71272b6ca4cb35103438c5898f221c799a8b35aa2a6d18a0e2654d4448e28503d38b153eaa8525594651e1f8a6389945395e5fb15230d)) (k 8 21 0x311ae419152ca1a852ec40d0b3bdca0d345a1e499365796e85448868af2dcb324dca85389725db144396e10e855c9b44d20685a0e7d8e2cd0290f50e29cab17235cbcd28ab35cf40d46f25d6655972539ae4f90b38d152ca1a72a1d0a21a69a06a7668592e44d9564f94e478b25ca1c89334da26b043a4bf9a9ca26a72a6c7a25c4a24cca21cda1ac74972931de89292c54546d42ad427c931a6a71850a1e8d326a6a2cca7329ca0594d4ca028920c86a1e8da9f0a28b87a40d66368c69b09a1a81d164b34288736a9cbb05989e308921a9ac7b1671b42885435351eabd8a8a88a98a350948918a24996650ef558cb1e81a134c5248711291732cd462b956a910c6699ca13e250f44b454d72157226825454da6692279)))
(br 154
(br 78 (k 8 18 0x4a56b759491e4cd2e5c64edf669a7c879967dacc466670307b55922ef10e6697e2acbb284874590b38e1a2448b0b21e8ce48c853d4bc33922872fdde2dc5323c1f8c655a2ebf4bcccb129ca524e5291ec84398de3f93ccd0cb4494e4788932c7f0c822874f87f1ec1911260a1cda5514f7790f2e49190a7a978874fc542de76b6a4e22d7527d0e21e7a40c43a7c6b5dd27978712848b27d9a23c530ab9f595245de819c4b75fb142fdde09972459662cc8b258cb304b32e52b2c8792bcb314cb917259b049e8f297adc2cd395f9c53e15e9f3bc8b2cc599162b13e77966531c5226503890e33a7c439164fade96524892e5299e8b749c7b40ccb9086d0fa9f9789d93e31a2e949c43890e532dccb5fad43d9033bc3f65471a07172d281d3449ddf29388b72ccbb3c9033bd1542d22e5) (br 72 (k 7 12 0x254853d0d47907487a89726161d2438f6895d9491d23daec930f67a3a43d12450895695262ab522a65141579664d94e1d2658f40518449196328956a52d2f2fd193a49a36b140d5199e8a72fd8a7293d3156acd) (k 8 22 0x2dc9b15e5d9f46d12e6991622d8a194c51045521c438aa6d44ae4358870f44b93653972550aa1e9ca6d04a2a8db2f4f44144b04cd0c503e8c22a87a67748ef5b9963da248ab04b94d96657827e378fe57ea43e883957490e5fa252e3044b95e75a2526252e94f84a4634d95e1952e891365792f3d07f4f912c538ad42da5cc5418d764994e550f61ed7635748308e68f24c7b278550946d0c11edc6129966989b2949494907a4cf59a0d412c548aa24fa22d2722a94a7a298e25b8f6bb08215e77ba4871ac36adccb1ef520f4209b72a892067799a935a855d4b4bd3d3347a21d3d3344d2e44ab50d4669b58aa101f54b5dca40fabb949d395252a732a53cf4611a89a1767192729135154e4aa21c4f99515555395c92952494a933d4e59a79)))
(br 202
(br 166 (k 8 19 0x2d2592445517e1da4a4286a747d0892c82ce1572668208b3494853a48a14350b7425199e8c24489d1733d2464375055074790e2252ac972818f4aa1c4911e4891df490ec842ed29a4c94b4a925cc353a12938e429d304fa1ad544e848cf4328fa89276921549d0d47d266308d7948c73bd125cab23d246420ef196163ea2448a761ab51de3bc7a32c32c7a32da494e6492c2434d0bb4a12a4a24c8865a49e53a21638a74854889d668892d47960b9415419489125085090a089542065514a44cd2c93a2442a88b97e7491e91224520889124d24ca24413e552068548972592846a0a4413e80f6bf336928c85574a44b90d73bd7e892843a0b9cc99a74964891885aa447d0cca4581428fa59c28af2dcb3274b5082b3885194192d57e2fcb527465b490ea4a2466a4559122e9728b9284914ccb5071489945f8d61ac5) (k 8 16 0x792448921cc111e499368686d435425790d1b44948b14628e23cb9462b346286d574e5434aa34a628322a8926d4354221a8938922b510eb8a927296a0c8623c8368652113d4a64ab696aaea2a312a81a9d11550922448bf17e911b4b927a20a2686a858a16f3d48555575750bfa4aaac52423cc553a1963896e9d154c17287425271305cabaada868c244a4a8ca2a173255b555629f42a85f8da91628e2669825c8c5242915a8a12e4cd3c8fa3518da4929908779ae2ccef0c6e2c55544a4ef46762188b7314d7464efcce145c50f35d8ac2d25219e85bd24a4b3274dc519486ea665a548555b692931491305ca1c4484e5448f29d24440e7ac12e64a3a47924492a82b91cac12d62a85))
(br 214 (br 166 (k 7 15 0x94a14795647d2e4cd244a12744e8c37513a94a1226ab2489095089d5c8b93ea4b551a5909499e92149e6619b21575199485da52891849d18a1ab5038b323ca8f6d4a438cefb6b3b095653a48881a759a60b94aca526341d9e80e8f6915f84ea459a748e33ec7dc5c268fa771f687996b33bcb21c4b94f5493345c8e20e8aae9188ac927b4d1d5b2d2a5cce1a3352b46c8997e4289a4e96a66ca5593a5cac5) (k 8 17 0x4e8c2429cae31c7250e92ae4e2c2a4d6e4a292b89c755b7b1448571525c67298b6d0e5225490aa72a74a1121d4ab2849cab5316ab2923294cccaa82c8da91107cc9c436a24b96288985943a14551e4ac9723cd558216e5531542269210da1890950692b8aaac54e89d0c5615a5208c2288aa46c520c9b549286315acf4ba929929ca538a1ad519396675d0e5438c4a14c51555d5c8852e5d22695d3c8e9488593958212e488f69e93caca7a793a4c55087793e439543be42b8a14e54e8a148436892b8a1425694315ac54728aa2696a46ca4ad35b4ccb51358b0d)) (br 166 (br 98 (k 8 19 0xe93343ece335d3e194b92247d3b89f16ee335e2e17e5d94e6693a92a44a1224e9818cd2d2ac88532c9d8ca44e92e5660e29d215de274cd284b699aa0a448919a44c6444ba44e9d2b9e0964899d2668328b327d1942a44429c44d1f4892e426a84b3851de5c88ba447d2e5594382cd0a3da457e2d49d2859a22e7da44ef2e5d34913ac09696696a35d495652210a32a936d4a421cbf13aa584a4194e05122444d74b94274a0a24a1245812e6261de85ad6b22daac9734742d0e2066ba0e3da457f0d) (k 8 18 0x2b2c14a489a52891419eae42ec2fe92b8abb094653a274fa5a509465221669d10b3d5c9420e2246923ca12b4a759a05f8ab81336ba9d28585526532527a434a4a4286db5814e8b331d0d225724886166dd41594f529d8a0692a83212a89097e55a4a1a2929d4344ea7ab92450a1a85c549b68e25ca14353ed542e5123089ea325ca24cd1f461b890f5c53d4e83bd195c6b248cf4bf062e9336922ec2ef025ca24613025c8efaca74c099b299082453b0b1861ab5216778e342c49dde9299729149448f36d0e34a5035f8ef32d0b40e26438f3095653a1c63893669a169d488389229d66889134b51e582e5)) (br 138 (k 7 17 0x2db291d2508f21b50f3d27b41036d6555495419783a188d6244f2555d21b42d4da879ee144ad294beaab6862b4ac2928a1274792267b711124893a3e96b5d2aa2dabb25c8b508fa448aa429694885927c554e9592d2a0ab3895ac844a55d448f274982e5) (br 134 (k 6 10 0xe544b1a26c2ca719a50b8c10ea71deb32b6af488915a9722bc912d46d44848a665ace44d49542c5) (br 174 (k 6 14 0x909214e56a94d55a56157511222666109464d34e895bd0d4c12d653250ef32e5287a0685a665a86a2a89d0d52266982e5) (k 8 17 0x72a7489292c55c4609721f684a24790e5478f6912e484972c8b1692e31c662d8416e83a1e9d224c5a4949b4ccc1cb4b8484eb946d2d4c1c0860ea6932916a2a9ca075890d44e95444922e5718e5307495c4b8a82c292f3a6935b6294961571292acae3218584e96a50ea452f53b104493a5ab975339149d49432118b5904e96ae59cc2653552aa5255972a4252525484aa86a3e99a60b95c610993a37492932185dd427321525c6245ca2e61662a536d14985a325ba42292c11e571292894842c8da90a44a1a32b92864a1295c48760a14164872e50a551c479134cd244a1c28b927ea5a3694aeb7117248943210d6aa042966e22150e9d8da91122711de36a24b928477a061de1da4862524dab8a758a18a49a849d1de891de879aebb9299dc847499a90d24694c5428e24e8c56b3d)))))))))
(br 142
(k 8 23 0x1e438cdab907793eb9424e936ae2308f3150d455515bc882748e29c954519151729c9d26d49455568c2389947d07929c931c4b28510a5e62a8910a074dc50a2aa4aad448c4184a6aaa89428855646a0912bcaa42b12891646d2e2b69799e979aa9e5598ac850d3940ef22cc72165de855390de499c34e51773944ab2224911b6124351515a6d5cad40b286d9486977750d5250c7268c2e5488e25ab3445551504719ca86c658914e71ce42cc250a3c879454fa5a8719b44d1f50d2d572c1)
(br 178
(br 92 (k 7 16 0x43a9d1522ce32ec8b8836283ed5aef2cc28c933f91643a7c83328658aa745d836bbd072fd3ab50da216639de71ab47793e63a8ce932aaa1463d9b43d0d40e8663d9c64d1958a194358a83146a3a4ad3289b495aa441b50d4e9c408731e92aead49a2d53a07f28d3e419ae311f635d24ca1dd8a86a24368b34ea2a79) (br 68 (k 7 16 0x8c86a692a6a74c0a322548b942921d3129d4652325059395228510a24513464e90ee544f8c64599410f493952218ad41463196a854893a1229d0e90d13e31964cac5139625ca8a8e55258a1168ba1a9d328a48592086285272c4a324284a1eb955b6d091164314283a1289a32814728ca0e87a13d4e52fa4bbd1718a42a2a32a7c8b0caa4a068b9168ad744a5dee54e87731c313956b09) (br 60 (k 6 13 0xa4a339526fb1ac915b6a1226e89a329d1346d48b94207094ec9413f4923281904e54e80a18a142c9293a5ca92922cd02dd4e4993685134823699ac1) (br 96 (k 6 12 0x59494b5045eb2c099a84964ca30a525250d1856d8ca7416e35cfe872ca522da36a1d89848594a4e54359a85) (k 8 20 0x53a165dba53919a7288286872ba51911e4dd250d1244f5193a69a66a5a4661a6521a66a5a1d14d39474d250d428d428cb23d21a778f645d0d31976599364d488e5334ac97145cb384a44da0a3369cb0929a9ec64e930b14146c58499a9c80d45718616499761958a314494289b4939522b504286a32a4a5d8bf8aa7b4914e8a976e94e42154e07616135ca5dc65221ca32a9d152ec6d4e4c2ad04184bad38abab89ca2e325454e5704668b340e4a729c4b2394c51ca2516635063074ca0681d394da32c4a268e51aaaa8a871a2aef0d47f50cd39298a5921a5989332aaa8a887705ca62866921c459554e52167257449612ae964e5948395235d10d48de4c502ad7177a068b86a629642caeaded25232521632424c29d)))))
(br 202 (br 166 (k 8 16 0x90a74524b9565294253a60955574315699a55089a4a1a655d4525120d527488e20aa1ea264216e892761ab50b543424972749547d092acc8522121436ead299a1aa44312c8e2484ef5d58d2d50d122c29de650913e965122441947d555de86ae529292869de894eb144e9821f43562818f32acb14ad4252244828cb224b14ad2240823e9653a2a9e42cb06922128933479188aca067922438e9244a44b53364285065a7612154a30aaad194b52756d0590753a428aa32aeb0944824caf29cc52aa1289748aaa1aa483a5a8aac5216e94248921644a129d489590a4ac21dac9490f6da8490a9d13a2a90acd085a74cd0ea44f2214652d55118582e5) (k 8 21 0x154cd3a47122491484208aa292909e489154191b53a274596097202d54355d4274da1d2c286d148320e86a4e8ab3d488ef554552e47d3882acf512c51224484e8fab930461368624a53390ad4958f294a9290891306b22d5d2e5292a0a4229272ae290a76660892aa74c12e4359e89d1ca550d47d21448ba47113d779ca8962871224c52b6532513a5a9821e491304b9614b22e4611e4da24525305ca2b294a764315182a4972909593a5295a86aba844ab4226925447d4cec29d72a2b5d02a8dac548982389130d)) (br 214 (br 166 (k 8 19 0x2d40220cb14fa6695a929ca3143ecd7629cb594e5225912548c6417e598d6318f651d24e5489242aa71728aa5a89d66c248498416a2a8fab6b141f41d6296abc87acd4895ae924a6293d5a93a3e90d576f20918683b954651f692949d2c5394166aa72ab6da143216dab0aaae5074551caa4ad612890854955a0b290d5426b953a791ca328fa5a93a84a32c127a928489124ec355d0c53d5a8598c44ad172cd3a1896438c358ab9) (k 8 24 0xb51845ca7449d72ad3a47924405122253686db8891424b9ae8b51f45aa76422cd54545335a84a66c34308e236a1ba51726086d18493224915a8b9164fab690b1595a9f61a66e144856a0bba8ad61b750554a55a0db3d1f5721c56b2512218a52aca125c8c21c6912d4da60831484594ec540f6b9064da1556951536ae53a7486222e599b448a74b2308b94a451964cb3a4610c4fa0da9d3889f3bc7d07d4e9651246489164611c61ac506ba256a128e2668f260894d552556891454da2b3192123c92244d55154eb94518fa189ca8696a1592c9ca8684fa465943692434e54493d74892c5488249d22c9ca86b14e21552556872a253a2757539431495153c99a15418c24793358285)) (br 166 (br 92 (k 6 10 0x10d2cd3a9ec95750b34e8e23e912651120449d244898684e9f4ad27a8918ad4448fa14674a2e599f44f8ee8ba2462256a4a2e59a74b22261ac5) (k 8 21 0x10b4842c9ca8689219b3f2bce50d44d1f5790a728d0a1a9593e89a13ebf19c6b18c7b28c934909f28c9faeb592ca1b1948b150901f53d5e50dacb1555494e50cb2cd8a4664a72a72912c885b9423c66a0cb2328e340cef11f3749481db5ca71154165ca388ab551cadaaaa8584a742c90b4e5228cab414904a44850c61224ad49c95a5aa326698422e5fa0eb6b142fd8a5a8caae9cacd4895ae91ca32aba104c59288531457525569570a5aa7a3e8628fb0d576f248555194d8a7230b94b885bafca321418d2265a48fa20a5274b14166aa3a5caadb6859574859dee510b72a92b584a24575caacada42a4a2a29ca42acaaac09591c485db5ca4110b3bdcb0915d39613254e8a8aaa92a14fa087c2d3ae51547d4882cc955d2b585154e52459a790c289a5930b494350a465094e97121349436eaaa9497296ac1)) (br 98 (k 7 15 0x5544f56d5551536a742dd3a59434277490e3a4ac2a0c96b624f4985a66b680db09aadc4e58a820ca72cd0a591b67a29292964b94661a91041c6d43e1266964b99e8fa5547d2e70a10baa86b09334552d47d4a5ca869c44f5851880c6928bc24910747d614b23a4251d285155ca13e4d9561a89) (k 8 20 0x9490a15551604fa84a246115539612acaea159ae90a84adae545427aef1c58926d2784c9442a2a1c4410c5ca7d3c9090713e8791b612576b2e5454b50c8aa3096d0c509116454625509f0c4aa252d4605a93eada3bc8584b95129d1a94267a999035b4e311e65a4f0b7281d1f4190d62a22caa2130b495334f41dce990892aca13155aa440825910f0944d0a0fa593c8594eb0422581244604f2389222436d6051255aa959d28551aaba15d3caa3590794653a44a66912a36d7289ea25593a56a1124dcf44489a796049ec64aeca64aad13d36886d455512727e1b0b4cc448e236cf56a2d46a1669d38c819665acf64a16a129b4311662ab90914867aba8913050d7296acd)))))))))))
private theorem closedC5 : ClosedState 0 238 (0x10001004002000000000000000000000000, 0x1d641b480410410410000400000000000) :=
  (br 34 closedC5_1 (br 28 closedC5_2 closedC5_3))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,false),(135,false),(139,false)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,true),(138,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,false),(70,false),(64,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,false),(97,true),(82,false),(76,false),(46,false),(70,false),(64,false)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3.result

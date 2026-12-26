import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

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
private theorem closedC1 : ClosedState 0 238 (0x4080011004000000000000000000000000000, 0x104101c4509400400000000000000000000000) :=
(br 143
(k 8 17 0xc72fc6297268bcccf156e348c5fa5e3145fcfde6638bdd8d5b7b99e778cf14a5cb1606282f7919f731262908a562af6778efa1cec2ae86628a0adc5bdec24d7e2fcb95996e5dd0d5f176d1176819662cd0ac57b8bb2ac2951ec50a55dad655add5f71855cfd3957cb727ec5345e62dc75315f62ece3344b377c4c5d9667d89f96ab7215c68393f79847aecb30f645a7e9d85cab576e32c6505314b5497b8aaa82a4aecad9ae7e1ac779cbcd075f91348c91acc2fe7e9793190a5a2fea52d672e341d8e31d5729697becb32ed9ee1090b84a950d5a2dcc52fc50e967f31c4844ece55abb15a64d7e62cfe261774b2cd830ee9fc4e464c537504295495dd7c1215d98ea55690b43316062bc8b40de6d7)
(br 123
(br 103 (k 7 11 0x9895eb31c257aecab40c4e44e9632b50d6628f3b4b4a124da613eb92be06990914e4af4ad662e49f31cab3bcb369849acc6f81a141434327677a4d765593149d662d649ae52781a3c2fda65d9564d95eb7) (br 105 (k 7 18 0xa713e46912a903fa94eaa3906469264889155ae49d1724893ed11564facc559425494e4d972c50a59369122d2b18f475c93e5595258c45a97474e4a1ace754ac9f5f8a3ae56227d6699112558a520c9927ce15997e5898a5d9ec285c2a7a629397252c7b22cab156a189adc172589769ba783fa6c5ba9683a1945385315f9454b656f3) (br 99 (k 7 13 0x28e1273f57449ad339b285da4cabab89cd944f24455d5d42152a1a4cbb2ae76245574655f130b32ed3bad9655cd5724c62cec55abe26a1c8c4fcb58d7572af3b42a921ec8b4ed262b7315154f4ee5ae31234d906599763d88ca955a50d2644cbf5592f1bc29c611d6c69126244972ad27ca1ce53303) (br 104 (k 6 14 0x1fcc226b1a4ea949327c798f613691134752248ca4e5ca75324fafc49abcef1554ad7213aa524c9f59b8c4f95ebb12d284b344d363da361129b2956a5d95eb7) (br 93 (k 6 12 0x1312bc53e0628f315165aa4bcc12e8ca4dc24c4812cd4a2cd6255ab42be8e152e126c69408e1465264f9568f1131424fb84b921caf479565297b2bc818b9a4d14b5799490b690abd6ec5) (k 8 20 0xaf40d4914a4393e42d14b508f9194a59bbc2ad1e2fa43936ab429c279b8c1dd4a5893e384af499164d8a52bc935596627259936a524e9f0af29722aeaac938181367b939c257ac43d93659a942c5c29309147aae361223c8727792ea511ea3a567293ea914a9d388a2de51912e4e886d95315e4612c49d48d8c2456bb19d424d3a52ce4a59664edc7472ce55d66a1cac4da7d322269113e49cc42cd95498eee10772cd22a51c2af56852926af12652cc4a49522eea2a4d6a18ab313d952a47757b848c9214e55f1379afca4aae508a155e2625ca155dc2528ab46ce5136f35784dcb513136935fadc718a12bd6e1170326cab46c8192655a368f13181a922a55ef32dd7eb9))))))
(br 113
(br 137 (k 7 13 0x1573f51ca3ce42ed86939a65f8b7d5ab6958971cd3f344559de9593e62b4cc742d5ca3861e8e91a3cad5d8e65eca096d8e262bf2e4c717285485a73b12eb7af64aec63991616cb72766b13fb2a6c8b63a4c27d562eda627c87234931a6996388b2ac459565da3cad5f9a303) (br 151 (k 7 16 0xa2ae54f385271724394a70a4ec514a5ca9e93a7452ad65b926b116f49e7629e98b4da550d5f49e065ae5bb50e54ada65d8cf2fe064ed313158e93eac9698e262a7b4da557d4381a4fa113153da65d8a54c54f81a4f972ae34ad32d78957e06938c728a9da62d31a662abf031e727b7e346397631469a8677d154a1225d93f034b55728669ced7258cbb3ce629387770de4968fe466ae4ee7e5f4e56864f5b) (br 104 (k 0 0 0x0) (br 144 (k 7 13 0xe14e5454c5271865c8c32e4e16298e850854e952690c7619364c5722836355d5d4e5312aeaaabb8170855a5cc734e8a930ef619417094d988b116e42ae68b2d13967a9e439de5fa8e1c243a4e61d1ca39578f5ac93478ab2e4498e68db0c5ab1d0a27cc756cec19e852b57d5ca4f03) (br 186 (k 7 13 0x13f4e4a4c9c52d148d97646d8a69cec41d9e5b97669cb4619a69340c50d5b514e615a52cc6c6bba9e294cf1434654a8f20663a64ad9d8a52c4ab0c79da06992b4732de4e46cbb22c478e24f8d331d3256cec5b94e4f9225495b2d11b4b8fe4598e69a4c3a98a3891269708385225ac6c969269f9fc1de369da569722d86bf1866288f11e7996f2d25a3f05b8d9a65d916771a48da8a6998e9340d7e87) (br 193 (k 8 17 0x33c5ba464094a772765b24d032365d91b3cc4eadcada48ad23c812625cdacadade5a2242d8e65da3c4b902992b6760ef2dcc54bc6c4c6367f132a2a2cd349852a3cad49cb981afc5146d2d4ee23cb649a061324f91f3b15a5b93e549915287e349732d1324f8f32dd72529dc46d2b4b8fe459a69324e5cc0d7e5d19e5b9a65d98658cb92c625b847091b3d95a12f1b40d333b0f66796f2730d7e6b08f3bd866282d9223fa952711e5b9325498ae10fe4ad2e45b0d7e79051e364597695cb48da56771a65dcec95a4c47c0d7e87) (k 8 20 0xe12365d98a69cec24e8f41d9e5b97669cb49340c9891b5ac3f9da8a93927969575a49de7cee5152723e062869ba9ebb97b438f35ccc4bd976a48eee123655b0d2709ca95325691f3bb293153d036452728a93927c8de7424ed454b52715a47c0c2ed81cfaee61a9e9d8b923e0693d972e4e56b2ec56ad73b292a6e44be976b5b2379c68419224f9635553927eca9913f4994349e06ad176f307fb5956b7dd8a9294236bda4c77b2a5ae125a81ae4529524392e27e9cd95322e4e55691f3b16522ec69faee98a76c349f5a232911b4c72e28c96cb88fc7991e9688f9d9a48d88f9da56770ad23e7698a4c959165b9e7452769593b8d91663977bb1865c88b5ed2b93a63ada3afd5b)))))))
(br 103 (k 8 16 0x1f6465dee140c81b5c535415ac812dede13e46dbef21a7072ccd73ee8ea1d1477881dac93b28af41c933ecc746e8f3b49c7dace3ed0335d0723ede24450ae6ca206b2a648da0e1c25cd97427b2ce8f11bb5d6cde3bd070de8f1c8698b97d9ae57a6453da65d9f7072367da3e8e152d741d021aefb5bac48393a40c83a375bc795b31483ac49db5afa5b8812243aae45b90a40b149d1025bac74215efb26cc31df1b05d24e068f20696c1cb7cb862c0d1b2729ba5b070ba58a3cb7c68ef2cd0346cb5afa1996b58a3c9ba73070d77d96669adf060ba8f2deb0b0a8528a9ba830709dd0afa3310342a0e4f20eb12def24ecd32970735e8f210d724e7098649cc381a0e6bd953235cf60d7b58c3408de49c0d074790735e8e5bafc7d907698d358d3b49e065bab72f) (br 163 (br 83 (k 5 9 0x7f2bd1b1e6778f33bcfb698d32bdaeb131c2ede67798e69a37210bb29f1b79a4e7798ebf) (br 88 (k 8 18 0x9f2bca117645adca1a562fcb3b19392332da78a1898af34e4e2fcd317e8ccacbc8b32da2bcc2bc2ed5e52d14e115e50c4da644d3b5f85797ed361c1c28a3fd2d5758d535fd864f96e5f9660eea9b0d760fea2b0e4e24e9969bbc1fcef6189f3bc271fda630d135dbec2572d2f76509147a863da0f3b525764841fca14c9e72d1438f16396a4c5eca1b1a26a7d94a2ced49699492853b93889adc49a3c958f6990f695bcd5ed7) (k 8 19 0xd73ccfb04d1868a41cd39dd2c51696792725a98e34cc7ab9575789fd94af1d70234e771314215ad734e7631eaf2111e35cef41c8325d4a4fafc8d89f1e66b8a683ae695a72a12ae6998ea52a42bd3b529615095279a58ab9a7071e71953c79cae264ecb346cc720ed39086990263a948b27c971e6a95fb145d97e4c8bf17ea1a26bb7981dd532fda6c3838a9abc52d21619a25faecd37798e31ca28a189aedf6891f6799de28ad73ce2634c973ce422b4adafe89a86f341cef34d7e638a2ac64ba7eab98f130bb6b9867d9a6638f330cc759d2c4b93e599025b96abf1de69c849dc6d8a9317e24c85b2942a48bfbd97b368fbab898dd56a9094b2ae5ac4c77a0e6b9e72114a4fafd769d))) (br 98 (br 183 (k 6 11 0x63976fb09f6198f034ac4ee42b3a56a5a5e89b5c4fd2b50696b3a2697bcc0b34f3853b1df77644c8a766ba5870ce5194c6261b5572d56365) (br 188 (k 7 13 0xa0c4d2312148d86a597e58c0c2fe06a1a4641e26d716e42870c84b14ed2f83ae6fb28af307a54b02ae93a42a6244d27385313f8a5214b924858ae4e1369635c555ab852eb5915d44f17552974872fd8f65) (k 8 19 0x12755c9da9e93b7a165776472ac094131d577086beb5721ec70d04d315fd6ae4661ec2ca874155c82176b72052324c9e27693e045bae4ab98ea52ed2c24c63aaea518ee1a59e455cd39fa7652d6355d27a0863aaea56f4e12ce72988d34ee33130c334d1b40e0e4787f2a49d1b4b57996ebf0d33faae3696ab11575062691849986c7c856752cb118653afe063328394b3d94f0348c1ed4147a0f134adae20ec31e5752ed672c5134bc83b5df62bcbdc6c98c0c5a8fea0cfc282afa5ac69fa074579d6c5d9132ecb76b903838d741cbb4bdf62c69fd25732970346de62dc8527c8f20f3f16e6059561a625c962709b448cda492ba9fa369ca4e48eee16ebf9893f898bf44cb1e194b2973f46d27d891349ef67f206779f757127c08851d4817097298ad6cb83))) (k 7 14 0xb597d5ad23479433392d388e1235433da0e48d2f484b2c4d6ed746c8996b48ca56b92361c0c2c56ea185b9dc41615ae4b50355d5a8391363bec5950350c24ecaa489f81df44c65a57ecca2a06bba9f6b5f8b714281c854b44d86f3)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x13004000000000000000000000000000, 0x10146101c4509420400000000000000000000000) :=
(br 144
(br 158
(br 86 (k 6 13 0xbf504459864eae45c9221029d47d0b66a1422caf0b4754b59a5d94e5fa5429aaea82cd35ec615ecd899131d49570a6355091204b121e57915794cd416694e4b5865f942e5) (k 8 19 0x95081a0e87cd4e54eae42fcb72324666a915b4e11545b996ea584e14a931728a73ecc328ab6d856249d1335c50e6aaab0d42668d44ccfb448d23c91a122751a4539a68d2ba7dac6ea3ed334a99a491765996ebc98699aaa34cba961aa9cac32dab0bed335883a88a72b0d335c974b0861a076d6649da4e98d866a396fa43d07cab0a46a8aaa895a5acd34c4b59a69becb6d05334a89db0d4126a8d5c9223ed330b741e6ac2b0d42711914c6d62c5f620eb9a09730554e927989c2448ba655226693b5cb0c50a9c49d3b879ae83bed339a9130fb29d3a5897250c3d07728b92c4cd40eab4d0b729d1933d7224481a76b96186152d619b7951ae9db3c40d3b61903465aecaae4e509da8ec3bacc53a2852a1855562685d042252d48d6e559072355efb4cc1cc9f225954eb0d9a85))
(br 154 (k 8 18 0x2c248a9ab92047925418635b0b62c49074c69a2bcbb2ea843dd33b0b12a533a30cfb2d71241cfb4669a14783a6e8cb0d3315e9da1efb5076a890ea4692a54842d867da9495282b52a6ead8919232a5254a9249195b5850eb9d2a4e209ac0a94952a4b5c499d186a0dd5892d513a121650d33818aca4eb9838fb5491f56cfb32343217314641867dcc4a51f4f21c8a24c5274ed950b47d308819849f0e4312bd7230cb7235436113153919619f6217315647d1338189a189525095e46ae6c2a0e748c8819e43c8e4510fa5298461a86c3891a8586b2b6a4f0721efb2162fe07312765786b19a68ab922bf334669ae8b28656e329b9c6c320e8fccc8fa6e83d04334d733ce18391f87bece29d) (br 162 (br 88 (k 7 12 0x4b24cb70c39d95ea518656d2b4de0638d194ad5e11942ec2a523676351168b94344ef2256af40d3bb0845987074aeea49107465433959d618fa40d195a8f738e2e15e818da44b0d17b09744b55b8393b50d278996b6558795927186b5ced2d586334d) (k 8 16 0xb923467986853945d95d45deea515e67b34baac24fcb72fd0f4bd7614a5c96ac320eada628cb4cbf858af25b0742c49e0f034659e2fc712dcbaac242ae4b5255ee33c5aa5ac3718599725b9525fc2d4714aa73dce312de433cbb2fd61bc82e8cfbe88a850c32eb2a91535724a91a2c2bb0bf5d9ae931752bac49c5615f9aef7276277751c57eb0c2d4a43d47206cf12d4fcb55f99e4b56f0b669032bcb913b85a971a6117e2a90a3942edf68b9865d10aa69c3950e230d0a72df4b085d1969a42915720ca2aae51a2fa428e21973aca981a6ae5222ecbf4a8bb16e5fc2cf75285b97f0b51c61b3d9a2facf3344af12b6a32da9b5a0ae34d5856a89)) (br 174 (k 8 15 0xbce156d464410eac6b1252d7d6270a710c4a8f8538f143515e2c4af4ed8dd2d8447d0b2059a5c8fb584b9285195893747d1326ab4c292f4cda556ed44cd1f9d933a5b1395085a47439683eeb28b9c34397897bdccf42ce39887dcbea63ecc39d830e628ca74b9284b1a688fae6837501c54b790af4b5c24daf6a1a163538d6868275569334c6c2bad540b152afcc333e76a092f4cd3bb090744cb14669a102509d45fa755ab5) (br 150 (k 7 18 0x9ba9d33504c312b9f9ee979418fc2c1873f4bd9e5bbec699c66b83aaaed59f775395955553354d6d2aa72d36624fd412aaa3a66a0b34d78f85f9671f34c5b94e699873338e6f1714d2159d2b6aa52ada11f556f2274e3590ba67a3ea1a6f6d6695515b410f7aad656d6bc1c0ea26962a53949d5d6b2b69952169b19) (br 182 (k 7 13 0x276a0ad485b06ad90b33cf7728b527681a630b60d6fca881d070a9d085dcca155d3b72b4a664b50d455196ea610f79d95e81943b51572be7e9dac44dd62a0b1a449414c6ea284e21b4a10cf9025ac5d539fa6e0c4719568289568959f73f50d414c69b55) (br 114 (k 6 11 0x22d335654156ac2cd30c1ef5f42e7ea5a869bc4c30cc48993144d4241d0f1ef135792b44c7ba6731556ae42d134c6774d) (k 8 18 0x13b6055710b51cf798b228ca74ad322c2a845cb628cac4998c2c2c9fb8d954cd86256a1e159e4cd9a8514261a325790b44d199da0665489e1519142939199da07b54488930881a7657b0c42d0f466768195ebf24eaca329db3d3a17e669f6224fb29d9eaf2568cc0c5f99a931763ea8562b50a33a9a658869cfccf43c87cdd734aca1a1e9bd5d03618c35789bd5c95abc5696250d0bb18c696f59cec7d9a282b50c31c4ea52952186c69d5024a8bf30d9d4489325562ad0e32bd868511f9f90347d8da0dd42bd624296b4d7095918140e667ba83074dc41e82b18b953c7cfb0af8fc5dae54c58d650b57cafd5c17ea957e3e859c67bd0442e7f4d2164fcaf3de834752ca0d0c6b9ef2b2af37898e12944534ccaa9a5d4cd677426111f859c2af8add09d66355))))))))
(br 134
(br 150
(br 66 (k 7 16 0x514e12bc36e66d714254b3c52942d113a26ca29c2a7a244508f26eca9d5b85b93234d952a1ee8fadd4a48b34136cd35d6eab14553c45c8b529264fb34db7b94e8f8cd26d6e578b729dae2bd9eb31072bccf66899c1c5bcdcd7518b735caf38e96c3) (br 56 (k 6 16 0x26ab74e8b7529462dd562ddb62dcbb5789aa74a559907488b74cb34528995794655a661b7335bb5c384d75b84eadd9a57b4c669325b9769db4441caf66a96284af519aec3) (br 46 (k 7 16 0xb8d14bcae355505352e2cca821347598f144cd7946531a2b6a50d914c6caa0a6bb11865980e94970a3275186a7d15629a8cd4d5321a8af244d72652a2a8989c26513298a5455548619d4955095568dd430d624c8b1184a14a9594c4a1254993a9715453134297ab345528a1224615466b9d) (k 8 19 0x17e6999a28d86a50af5289a2968a36897328af4aac46999ea90acb02489c275515622c52a9a8aa195350e44d1555268891091164aca3279204ea18691386ca4666a9d344a91add434cc35299a5489d13a29266ac49275baf144a8ac922709d457a556234ccd216c3529a3b126a1222c8f29d204953ae74a1025ca3245ee274a38594f3863ea514a4e92aa912ab15f89712ab726c9f1354cd418fa8cd707f244a35faacdb16e8fabc3aae25bac59a509454c43aabc5b962cd6789b33cb7335a2216a0cfd3352c328ea5bac58699))))
(br 143 (k 8 17 0xd11245d27e3eac6ab9a2710669c69e2eaea335a25396a4ed3299d445396a36359605a299da4669725a9c626a9bc3cbd8629af172d6eb3f29e5ad449216b3fe289dc3d3fd88b52073a998a7b34d728e2a902c5428528ca4292a9a98a40e748bdd4bb492921c3352c73b87aba5255d9989db4ac29ae57e749d9af75a8c64264b296a9ae74314cf388924c96a42ec45550b819f93fb789f9c44926485b4899ae8e14ee66214b54d43a9c2448ba5498a29eac9c36542baa4cf0a5a9819ae76a341) (br 149 (br 153 (k 2 3 0xa7a6357) (br 80 (k 4 5 0x98ad2aabdc85a8e30e633f) (br 157 (k 6 10 0xad95e6baa2d326ea798725f413468a61d4f506def730e41cd753ea23998756ce353d47579a64c54f7bd5cb0891d868a1eeacd1555a89595ad23a0862d5c6d246633f) (k 8 18 0x41d5fa88a3a2f454d54f50483a46afa2ea0e06deaf162a88a745d735795129e5aa2ea0abd69c0862ae6af3494f45d4122f733b8a8abd0af719e5a97e19f5156ce351d5f3f0e32aa62618c3a385997e57bdd511ef472c6e74b16a335a25451335ce133531ce8b6a636b3ec4f45cd1dc94d177022a22916a7da2e5519e7da2f312a271a2e9722f47578bf33cd72e63ed179895138d174ba8eaf188d129c69c5c6356f24751a7a2e7dabc7e5454b4fcd315b634acd456fa796a7da2eaf2688bafd0733cd71515be9ea3a2e7dabcb616f51d5ec50e24ca745c5a9605195668a98aab8d34913244d753ce131a6294da8951acd146bc645458dbaa8a5ad1762cc50a4c4314d32cdee4f94e5f99ec68bacd57148ea285d3c71a8e58966fb0e325d7e69c5cef57)))) (br 137 (k 7 16 0x4bd94a151c2862e13b51d32a0a2ebf2ecb295bab97e214a15b976d135dee30d1721e9b2fd8a0bf9faa29b90b652847bcee160fa61a8ebf176a2c5dc73106bb168a9893f545415d9c72313b5f95e6ba1f2f) (br 139 (k 8 17 0xabae65fc2cf738cb9ab62bcb294257decb294242a926d15e4a94a42932911f7579f875254a570d9f3146d1ef57b18ad9c757ae8689c68524c7ba8eaf0e3c3abf49a2845b14bb0bb669a35b1a25d97ef787cc450d471757bd5c7b92a5f9474995f4598c643ec55c85586cb4150d312870f6294553962b794b50d3115998c3eb671c8cb1a7e8786197f3f142a4d2e16ad850a930fa3cdc314c335ec2a68cd38c5259a6b96598adcb519aa6b0d0a262b719aa4b5cbb49942336af33) (k 8 17 0x4ccd116a4c6924c583509599d8fbabb3ca728eaf36c3468ebf15b9b9c2a39ae29b3726f0b51ce10cf2fe6ed74993758d0f3868652d5351cab24d0b9890b1c298d5e6635ca79c26bd5e5e2d4c52caabc3c7baaf0b16e61c1c34c5cb44c530d51b2cccab96b2f4290b10aa6cdc2c4b5b090b331c26bcbe9218b0f09b87986cf29652e6b0735c36dae4dab67196752e0e87ccc99cbe762969ac3d3b2962fe1f2f57c6415ebb2dd8a668c52c533698999a6b79ba7e15ee34fd339785395ec54cc5a94e66aecd1176db8787d8dec50af62a9c4beae3fa969fd1c629724c5454293f4bd265870258885586929dccdaf23))))))
(br 140
(br 150
(br 104 (k 6 17 0xa5165514554d5225293af714b1f0614893b172eaa6852a9a4fbdd3da290b9dafc93b3cab14aad10b28c71a5d4a28d36b7262bb26a38d0a4e8911555a42ca738d4ac3) (k 8 19 0x9aa8a732966d9fc4ea2c4594ea32bc35c912a4e5384e2a6979544a3a5e989c29da94529634527654a54a2a173525e70a6a2957598d753240c2968af752c9b2bc57b84d78b881ac6abc7d474f54b15752891569ca35d31548a5255354ebde9e47c7d09d2bd4a72a9b31514e153afc49d4a709ae09953ca745d4af713114f454ed4b0b4f57e2749342d33548e135d565784a96e9953562d315952e6603a88aad216cabaa767a45c296a59ba8e56afc34c9f5f95b07858af52c874f4bf718478e1564eb6514f3288a4cd1449cd729cb72fd5aa558b0c539473dd034ec53d455293a294a93895a5169b170e156a9d7e11653c7d2f4ed336d88f4c54361aec2bcbb2691214f4516561a665d28a990ba450ba99954ac8fa75255620589953365614451546189d9f533352545666ab2d353acf))
(br 154
(br 153 (k 6 10 0x25eb9254619e4a916a5c986314b50f2c3b08c3d8974619031b73b526c23534a85ac6491766899e5b89ec0d867113a7b9a66899e5496a4f58699) (br 162 (k 8 15 0x30cb524c5296b574ecd10e34c86754a32a66ba2954e176a5195862e445295a2264791aea934454b12b08da33d32b5268aea9e5d94ebf30cd733c67976b90e2d130852b44b51e47365216b297525532ce8c32e89332a6b23c7d35c715371216a619ae3d394f76d6c2175c9a4a24528a23096a5c8b97287a31e85c1cf735eea30d89524afd88529526196a7097221396c22bc549028b574c31a92b51cb536ab5aea42ce3ceb62c3342da949bab62ced3cba2a4791669ac5) (k 8 18 0xbb2dda2a7aba57cc45a89d6296e5d9a6e114f5f99e6294ed714f98ab26b98648cc31af2b4bd5e22c67a647099eb5262d14987195ea3a7b0748e76187755a5b1a4d2c0bb81534c4ec69e2fcb94f5325a90b4ad4761830cd75f91faca74a3ae4b50c32673a50d59607136517ec536262cf6ba23e7f2d4a342d231729d8d341dc24edae35d8757ba8e135c6bcec2be9e6b9c2276db5db78536bb595b53bb494d174a7a2c7097598a64b528e9bb0e963dcaf27a7bb5c5d4922e8af5f9af1fb1c0c8fa169e8bf2dc264b75fae4db13aa4b469e2a4af23ea389b5ad3255d4d53afcbb36c50eba5acafa5b3c58d5d8fb466261d6b2ec51edeabd3c5d5815c93652b44c59d83ba92f747c4e95ec52e45358abb36dc251d3d1379ea8f3b0abd2e165d99e3167aa3c0c9eabd870f)))
(br 166
(br 151 (k 6 12 0xd7acd5c939a3494ec33cdb9d85dac6b944d260c6cf57ad41bd475659d5798f1748151cd20a3aca8f5743ee649d0fa485d498af53e76c529e5a8b52b5a285) (br 149 (k 7 12 0x45d5b55c56d5e68867ad451d7e69c5ca2d3cd1abbdc7baaea3a6e6bc0c68861b0f576b9039b8a72d4d1655ef5114762857a0751679c619e5a9a30328e68d25eec1c9c81aae2ae9340da22aeafd1d5b5ce2f4b) (k 8 15 0x59c6198a52daba3abc7715f9d28ea7d5c678cf2d5eea89a22d74f36e8f035243de8a87aa2067dce8af72266b9c34b43d2656cad9c67ba147090e18b4b42e266ba4eae18a59b5cac95ba3b0cd149e0629f5749e933710f1c327b28679a662c9e0649e934310a5658ab2856c9f2a31485bc84297962c9d4e2ae59d49b2c9e9e09f93a266196e8568cf4629a65d89395ecf2fcbb5a94b544d31595d67ab2b1e71943a3c9d8624ecf2fda2a7cec93aa2ae85395659572912341896b51c93b2a746baca5c9a2ad3a9652a72a1c29d2e4a9228aa03f9225cdd67a859c6c3152d316ed16550a28c45ca343d5e2fca38191343d37696ae216ca43e778d1d4578ea518f240976216282171ab2ae4a8aa424c5455e69a14f222c93146851f5724085d1a48154b168b31)))
(br 158 (k 8 18 0x488eab906bccc5adaea71af4f23e4ba1e1145d5bb4493a0e6b9c6c35ca14344b742a34950ba3d8ea4391a4993330c8715eb724c4995e5d23572126b92bcd2186b91a4bcd151240b147291a0319156e3d90e498ea46ae47147561814d958a694c50a1aa74b10c35c8d24c44e832a7573696f4de8f498d745ca6285b28d30d4af544b4aa2b90b730d0ad1a292a2e4c333dca992be55d6735e7616d53daf533853b8f858dacd3314b5b0cd1938a8a4f4f574215725db465e34ca2d3d5d09d42a9c5157269a6647750a75f976689862ec4cafcd130c14648ae4b11e4b36b98665b2975344b7122bab0d0a3452a0fe44a8685976c314e61afdcaad) (br 174 (k 8 17 0x93069c2cc58190305fbde0671ac95a566a21575f99e5b9c4294b5a2a64ad4996116a72ab693370d79ba9f1f2bca1aa242db550cdad2d51123a8eb45e6b3c55f6ea087a963e57d458dca86510f55e9ea990343e863067519559a8e74195835aea2a1ab4a1887e46a375b29171578fa96a1a2643e2e919c448eea49186ad585ca2fa689537914a267522e772c08db65a289320687d3d5152cbead685aa76162cc44c95a22f312c3455660615b59ab8d6d1ca7c8d0b1866bab6922b4991b65b962c299e62b5e3f331ae898d75dd4f44eae57a3e35ca7a626bb331fa88e12bcd72674f546932f) (br 162 (br 153 (k 6 13 0x5aa645c976711ae4d92a52cdb5c8b9245a25a98662a14bdd842e59e5584ddeea8ae4c56b8b0d44e561977030c3b2b1a25cc3ce885d895948ec3491aead872d9d4b83a1f3b) (br 152 (k 8 19 0x24d720bb0314eaf24cf215e6b9a71730ce2206499e471a8835cd38b98671bca9405dd0985515c9f4818e2811866ba148d08b98653afd4a91052afdee0a334d5152afe162fdc667a6414ef727d7e69a54095514cb62ce8d2ba9262dcb924cd330c4fb8d0ad12ea4987199e5dd944a33cbb26aa4beaf20a52a454ea579386cb172ca49abf0bba851d4a469730314a5cd94468fa5cabc93113579a62357240a17122caafa46af11b031172ea4ec2c5) (br 147 (k 7 16 0x69899a8ac4187653f86ba1f03c18af2d54f45ede5398329d6f152b35e492175952e6358a761d948d4289db0cb55afb22e661d96c235ca74ad4fa3b62c518a40db62ac9f2dcb169853e06c3ae4c56b8c5344ee45cb52caa8b4692314b757bdc2dc5d2c56a2a295a76a3abd866d8a8d25574eda2e3147167b591e3c9a25b1624d9d895af66dd655f2a26dced47818b5aca21134b2abea398c629e55ecf) (k 8 18 0x3dcd70cf43eb285a4652c62561a5a1e18af752d0b8f33a3b917b0d9eca3dc294952d4d1b298a1747758d655f45c69c8e9229da334434ccf85dac33d4f85b476557d23ab94f1af172d458ab6b1aa252e8ec31ee6d96a5f986d181cdcaf089a96819a668e3c85aa349216b59a289d9e6f3b216b5a8e53c9b67947578b529ca3afcdb34ccf28f4f2a2c6b45ee0bf33d3245daca3a46abd3cc36b84bd5c2c68e18ab37babe2f2b)))) (k 7 12 0x4cd3b6556d17ead5d41a667d0cad93a762e5792459d2b66e674ad99d6457a8649a761535999d8445d6b33d4f30eae30ccf878c393885187612b666214c55d4ad14ea9a8cc45466e918cf34cc353e4e51c3dd73612b66749)))))))
(br 154
(br 135 (br 145 (k 5 10 0x8fadca727a5babca29c29899abb16e1c4b75db4417645d3c7d2d5332649db463edb) (br 151 (k 5 10 0x206a4ae4a32a4b51f629e7a83aec4f5f6af15e5db6cab95e42d4e9e90b4f5325a9a2bf) (br 143 (k 8 17 0x57dcc97abb335152468cc4579462dd9a2e4b7688d12e5b650d9e2e4af38466972d15f854526acbec8b24e66972d12d4bb7519b2fc9318b492ba5ae045b53b5914f691022e9a25ad46ea2118abeadaa485f99b656d6b23467ab4ec49eaca4f475594c5a494f5b7224f56dd0b0218a52ec59b98aa2ac924478f617e9149c48b34a614a7928491144811e8cd49cfe818cf36c6896e6294c2259a68952629fd0324e245757d5557e27b575acaed3cbfd88cd3449991668a74345334e8e5a133a98acad0b0a4d17e1a2bf0d2b9ce9d45797f3dac8bf0d1529523689399e5d972d122d3a50898d955d26b422fceb59c48c4bed5d2fc66a4e5cb4533b48a52aeaf2e45797399a89c428caba74a95f8bf5b9722e4b7668b72e5a24ed6d49ce1b485fcc45f96a579d489c0870afcb9346a299) (k 6 18 0x4b90e51b0ca9186b92d4cd1665ccf440d865ad45474cc1429f27650a3c7f61b146289ec0c4ca84a361a9c688c54cca7a493d34542b72a253a8eaf36c565495b5674f60e59a622ca9ea866ecf)))) (br 133 (k 8 16 0x137266a299ab6a7707131599a6f7276a494f33e06bf0b72ce9e14ac312251ae4b514e5b9465ab1692678d133cb92cc51b0ca48a352c89c0d34696b2a48a928ec2a697467986b99c41e9ca5aa654219f4fafe9fb0cb0a9259a569eb3cf79d84b946c334cf7187a788329cd325d7395b3e0727127679a2669565a9c65f9772f2a2a4927514cd19ec3206bf95cb421d3d9faa22069faa2712645fa0696aa363668a8aec16ecd9fa2c2ecab296ae53a8f03a782fd233f1226d2f75d27e7f28cb1a069fd46621773f9d8a338c2656acf0a368adc67946b90992949722ca35b96a5589f33d66cd14a2dce333eea21ca3ceb164f1f) (br 143 (k 8 16 0x48ad251a2d4124ed11c2a72ba539a22ec5de3da519e6ba1eea344c5d89245b9c66797e5d8d12a34f4cf1e4ccd1d294f5050e22974a78cf2dcbb616662fccf3e927615a249e8255c7d184489468b05bb36b2aaa7693b4449da2aaabab6da7127116d4f67e99a4e19a9ec9d3ba88bfa0a64aba8253969458abdd428d87baa2c459f462b42b4ad466d05332e8a753d5d5045cb3462aca44ad49213a674ea62afd5141c51ad2a8a2c1f6aebd891b0eafd6762309162e4bb2bc8ba8d3c35c4ecc57e5d99a22d734117733388bb334ab89155ce2249174f14facad35d12735cfe518c524a9f122757524c972bca30e2cf2a4b32acb515e5296a55b341b655d757514e53eaf511573f98ad2b1afd33031725b95e668ba94a4696ecd5d99efb) (k 8 22 0x5abdc29ea762a66d727a9b96adb18a7bb4cbb15e514b94ecd133576524a15b8579c25ca76c5718a09f6c54cc5058af76b8b707da9ea096b65c18a140cafcb8fe14a3f90f652dcafb7b145b8af4ed8b5109d619a65bccc30cb92de7a18679254a399a9c5b9416bbdc156a14ecb72bd8a2bd3d2d586e30acb14b72e54234c3f27a5530d5e57d732bf6b6ac6b13d45e2d3b81b3e4e5ccb9c9e5e2ece31eea8a93272fe5a2bc54586b5a8268b3ca70c561932539f6a0cf450a06a4cccf748cbf95aab07))))
(br 150
(br 133 (k 8 17 0x2be5393ec3186d12aa555316994681afc5057e999a269bdc13b59515862c4bf2cd9a98b3c5257e5997617b516062b73f3f89b7bafc0fe48a95455f956d309d5faccbb988a5274396b2b1ac44ada6b193781afc5fd2d860ee2dab6bf514b34cccf8b3a28b734e673717e5145dd5eaa3eab7071454c5765996f5bbec4f9ee569665157f2b668a738cd31529ba56bf1f6bb70c5c7b94e5b84ecdd3128c2cd034ace33ecfe4793ea7256a5c5c9e96307618f713f0720eb7a7eb76684fa2ec32dda61225093ab3334a929a4cac466a0eb767c9c2557e6796609643afccf58c970b13f922bb16e5593e48962678915dcfcaaaf216e5d99f652db75ac8cfb1d5d9a1034897721cfe51afcb72ec9f88b27d762dd565ed6325cbb28d7e59b354a14ab717b1575728d6e83b3466962cf93845d415dafdc31f) (br 139 (k 8 15 0x1f6adb0c69afc56e0e3ee9e5155995a6e2949555692b10ad61597344a9ad828ab766d6cc38396d14aa2b2e70952fb047ded4558df747a78e15169229efb29cb32fc57ce15f9863ed5751491668654fbbaa9b7b1c38dacd6e62bb14a5093a2ed622ed0e262708f62da5cbb4ad7e68895b0e4ee31455985baac6b1ec56e9e9b5f8bf5d8b72eda22fda615270afcd117ed395898a92bf71bdc989414c5525b8ab8dabb2bc9115e30ac4992a5c215724576e11c2b314151d3f126f612eab0f756912bbabadd9a334bdb1ab76b87b976b768c7c3073735c2ad9b1f41d6e4ad31699c61a64dadda219b1f19b0738d76176cd256b152d8733) (k 8 15 0xb166b5c669a32b1336b85bbdd332c59a7187da66cd5d9a230c69986b129c34c7d2659a68bdc508c32656253952285895ccc3578a73454d5056ecf0b1514a5619a2e39397f070e1294a37b94e578bb2bd9a244a327d661465996299d4459c9d436b84c8d7c6d44a7a8253aa5435f86b95ea916727678cd49da2282549332bca35bb5ccf2ecd1133a8a8622ca34cd6ecd19e68a83278382f63bd1d335b99ecd49df71f)))
(br 139 (br 162 (k 8 19 0x3dd4f38c851865d922549a2b0c0c7b99b492bc3dd4f52ac2719a2244cd5c95217e6199a68aec5c99a49a9242c2c20657a957e19495294b9214996a54f6689b2eda2f71ef3312642952e31285f96e5485d5ca4c42d7e61c0caf08d9452616998b32dda94ac5b976d134dee2cad1719344c94a5cac26b9a23dca735cd1428cd30cd70a52e6161337d555eebf818f72ecc312b7bb36ae294b91ee99b3692172bb16ef7579845497248d5b4ac93ab826c932ac9f66953654ace34292b55cbad6dab16e5fbdc4f972bc9ef8105d1c5894a89a2fd4a5c90b655784add448d894de9f8359caaa46f70e3a95846995f2f156619754dd5552afe0659456d0bca879b2dd430d953c91a3528d408cd5ce2692c5) (br 166 (k 6 12 0x1a685e356558c72a441d45ba8ec5555652caa3a57c354def5716e18a93292b75f8b75957618ab2d8d8653d73abc3c314cd44e8e594c5859c634cb77bc9c345974ad9a38def33) (br 170 (k 6 11 0x11f3171ac0b3e6d28e256add1d4953def5731abdaaf5d28e9bc3c87a82333892ae878ee72dd56162860cd3c4ded612c30f2c357b2cfc35d1f4ad5766ab234def33) (br 114 (k 7 15 0x2833f17e619a6912f648c9c61c3c669ef330c534d5f9f96138cc3a197ba3a82a7d5c26ce3428a12e6c38110316c47e077b2450f4cce22486a21ebf30cd3ce8b72acaf286bf30d5b5d15781a1e3dce393a66314d3aee343c9424feba18aa92049228456d75273fb1a2fcc334d2230e1f750f756e7e48a1e362bda4e87b1aab9c47197661ab4aba1e93d86cb6d) (k 8 17 0x55d33bc9614ecfd37207435243dd1f38eae488f747d5b5e5579f87530e1f752c2ce95a2bd614e81aa75491ae75bae546a4514e952488b31dca79f69f2e54a14f19616d2a86a51478a28491134b91264f9ae6194a655681cab4911a438a949220687afcd730ccd4c8a52a452ab4bfa66ea20657afcd72067ba66d31a82da1e99a94210d44914aad2287093f43e1626dee8fafcb92bce335c2861671a66c33ad94a7a86ab9579f94f50d3787a662b7574cec215b5ad03ab8d57b081234a11ac3cab91a54926eac5))))) (br 133 (k 8 14 0xaea92539a2bf334c52b2cf28a97a8e3454f293457b93d9fa672b594b7054ad68551eca144672a4e318b49a2862b0cf7334d133cd3187458196550829aa3a8a514293f339b110aad5ad61acd944ad86186a72e59e5654759c0e7b271467b81a2bf9fab6a3a6f654bd265089f92251bde77132aa0cfaad460633d51879753145f96d8799f559f8a3adce333cc55664e132912ea50932569d51311455051c3c87cfd7e7196e2dd9a5da9427ebf3354a89d549fb16bb1f) (br 129 (k 7 13 0x264d151ca08e127e99b1551aa941b685db8499b167a2caacd44c5aec7cc3166679b62aea398a316b33d8fc9c564d14ceaa72adaa0a5f2b053a66d76295618ad73dd0f0c56babcab66856b35b62cca72ada235caf6994f4bc68c7d7723) (k 8 19 0x3dcfb28a54aaa3ed6729d5e66b3c33cd17d94ebb093539a2bf15e53b1497a8e9f92a43d4735eca72843d86aea8297cf45b9949b186bf628285512bd867d9a30f10f515a32f5d94130c4ed7f370fe5197668cbdc62aaa6d5d4b18b450a1316ba8b038892a6d757e7d0935f481294b3aea8a5b94514b5d66a644996516f5738d0a50a76d17bc4c7bcad331754feca728af136b72858a0ab57b0cd1718b2d04a1345ee30cd1186a74cc5ad4ba6a5ec5166595572caa1a1a6ecf87c9c18b411f499345ee3de6e97856966f72dcc56b83ea9e539335bb1422ca74cd8abb27a5b93a5db442cd76db879f72326e2ba9eaab631a2f755ea23ed411b65dab67dd5c72dec919f8accf64e0b5d5d3faad1c5ad3baadd57d2aa3295a5fdb55948c31676594d2e747504ea956f75acd74a88bfa3a76accf61f1f)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x811004000000000000000000000000000, 0x10156101c6509420400000000000000000000000) :=
(br 134
(br 166
(k 7 21 0x62a76fb0bf30c91a2ab26b9c22a7513dd47578d7384a3abf5615f455df722bcb5ce857b0d0a28c7b52c58d9e7babf02545472455938499b5eae266cf34499b0cd35087ba7eab1a2a0aecc3186a0b5ca3bee772b594a38e397aae9594b99c5c9da1e186bb51cd743e6a28f0b34e6f192b2b5afa42cfb4f9333dccf30dae1f73b19e999a6a119e7babe5627695aa299b0e1f27)
(br 76
(k 7 14 0x26640b3cd11457bafc969262c4b526ab9678bf778cf5b8611729a9c27549c9f63c2c8f9624996e4d90b639df230cf25a87a3293eb48599e5d13b915189333cef58858cec51a7e938896399e58cb4af669271464bcb4af5fb0c5890b2c58625eaf22d0f678cf63bec9398e5b9a249d86e3)
(br 66
(br 150 (k 7 15 0x14a9f2447b99ed71ae4516319a9f35eca5976a754ac2958e5b986688c3345222b2a5668489af65165296e2c8b1ac0a93a56157228e6bd94b2e15494e95554f143089f13f7151cd7b290b47cf72e461a849d3add45c9525b92a257456954a0728cdd4eb9d) (k 8 18 0xcd4bc93a1e4cd4738e468fd94b2df49522e91a3f752fa24e75baad43dccf5c8f75c54a2e4d1334b51ee71a95a1268b92d495053ccce33dee2a544871a9484af24ed4ba1308c3384cd1e4912a43dca35c94a409537917242cd35b98689186612e8cf34461468c2d65615a5a12af7124e878ca959a6ab9758a4cd434fca3a967bcdd0f0d7629ee71a1667a1f27b2d141873b2bd578ba564cd1fa4d549da7e2d555516669b93b4feea30ca51148d95a3f51062a8aa321c6296a9591a6e7b93b5265e1a6af34467ae4b530c9fcee5618a5bb5cc733d0b8fd042779db2943ba8d335c9fb0eb22eab9254cd2cac0b62a52d6921869f51d0f35e8b19))
(br 56
(br 176 (k 7 13 0x6796e63b5d09384c30e32ad8a42cef38ccf54852aaa9aa323113576275873b145546469a875274958ca4f651355058a668d733577570d330c679ee9dd0656719454d55151ce39192f4d4f738e4e4be2e4d632af2562e6c6927aba76c51844ae77a15968a4d475596aaa1) (br 186 (k 7 15 0x61d649559462b1a44af218a5c9533b2d2a155cbae28acad2c52451ab2d155d2ca97a3e1867d9a36d73565ac861cad2347ea230cd743e33355541864099a4a9d49aa7453cea3292a1d545dad96b2257221727564489848669d6f32d) (br 226 (k 7 19 0x1ae32ec53a1952226cb54ac2d640a7a6fb1116cb2d616b26258d686ba75254c503acb4c5ac84fd4b5d9ae87d66caccb4b3555459555656b3452cacab0aaeadaaaa8b0909d99ac4a9465a298aaade43150e519ee9792d2576dac8c6db5955f7925f56dd688fd952b41) (k 8 18 0xa5a6f8d14a4adb432b653ab1a2aed4686ca0b32d3172b351b54af1acad142b395705cdb2965c69b96356326a4a9732d516da635955b6ba596fa53ce15143aacb8d4adadc2d0456595315ad256825657d9ae64529655b57d616825668b0914bb2885d956d9d92a95b1a0959fa97656376a1a365274c59ae44b291f55d659aabaa2da4d0b5a1d4cd19a43d8cd711465b2b0a2feb199ac6a948da2de42965a14b795a68a5b5855f5455a4d743e6b1924e9592b7b8af4ee5e34cb90fb5297250b1c3ed4a5c84a94abb554d75bb34669424e9c6c39683d274c513b5287b5125a6d585a892db29d555187699a879204951724a8f45965ab4aba756363389))))
(br 46
(br 186 (k 7 14 0x254a895445d0ec7a1612a54d85895a66aa8a32c5116c38b92c4cd385f6384cd8b83aac4692e42aa85862918a5c8c32454242c4aac2aaa8a62d8d6218a49bed87255466107dac48d2a4caaa88f8a32458196ac461a3ea8ae4ea45d474fd2f62de4918cf30e56172750d4a9194cd2565a6351f5e4cdaa92ba88619d4cd51465256930915528d2246942d1) (br 176 (k 7 16 0x18d3358121699b02336f24bccd3dc95a477118a527535912b41c68c690e2599a32cef423dcbcd6457e77a1123bcee495a4741ce8f7b6d157d05f99b2b4652748c2bee69dcbcf7a288d12632ac4a125693a524e9fa668b89529632346836510eb4aa22b2c350461a1e8a2a8a51f4b166861abe7088487344b2a8e95ea74a2772b51e1735097ab345506565162f55) (br 226 (k 7 14 0xa0e3599464cd0872c4bf4bcb8cb54a4ae94549620836362e70a570b38cf7529594ad14b2b4b3513fa096543d915b66ad2b141625286a228cb2db29a5a492a0cf58d64cd29e71a8f2f3de8a4ac5295284cb549aa98a28b595266b89) (k 8 19 0x2763dd0fb6dc519544a4df40bf3354a3692ba51335292b8d5a692232a519495a89232546da0d941dd625490b246bb1c33338d2f276afbdd4a2246133ca12c52b4512f1761eea16a6575921e5dd9448ef28cad3b9a29332fb2f48ca2abd5747c40d9682c5159525412c702384b9a8885a83815b68a525915644af02c8d465a52591605513474b3502c4ea50d123c9025086a2848a328a14acb6ca595b5a895109db0d4a4ae96921863c8c230d42589095491f146b166cb6aa45c8ca6e93a57590af58972cd216a79c6a3a132f29e84bde8a159959ee97d15516285dd3c878d738d0e3aa764bd9efb162629722c5025085a1fb723a90e284b967b0cd2b466b89))))
(br 176 (br 36 (k 6 13 0x31cbb0e330d4a46899c8e6a384798c93348e82294a92c49b3b0ef651a41eea55948da2aa2aa90f35cad9ef2b51d556966a4ae82af0b52951215ea5234773c891a2f8f24e8758d0b2c64d588d349) (k 8 16 0x7da66a79a3355043096248e6aaaaa22c63211aa92c46133a824d53348d2f4654151cec3c9a258d94638cf2d469b34c3588d370d243a93a27c7d254a53c8754684e9e4b51c8792087927495235c22a89d2548d54893a563ee6ab1309a2af1454d541628eac6869b16aea4aca6926a266a1d949da866694997aeb455445daa24cdae87cd425552519a230d06461655299a3e9e40fb3330d466695eb1276ab99a57ad41f5ae57aa6325054321671cbc4bd4ba2aaaa0cce2e3dc578d2d76342bd867dc3c5d69363939331423c93b284af588c229445c6b43453429ad549d96ba2d446b9a66194c344a9498ee1e55e3854550a8c9dd065621)) (br 36 (br 206 (k 7 13 0xa90c35c91a4a9232dd7d5ad255d2769fd452b15e3492a3291ab2d146b8fb87923bfa5635d2b43b4a85cd44d4b13a92b2d0a5a2aa29a8b92d4a5a492b42ce38f8a59695e469514d4aeb0adaa6a95cb4ea12b47d2d448f2a5292969d71b89) (k 8 17 0xa926c5d9367da46419c69f234a490b9aa3e2565ab11a6e10b121cee3495e334b196b0c2ece34f90234ce34391a1ae439dd1f2bd6242dc2122cd2fcb16194c57a3e48cc3a3b1a34dae87aaa8f13b91a5e958b133c9596a3e26a752349557a8c5c91a2355e34aca8fa5ab726a2356513495a473546676234952941d4655891a4a96a669de9219ab131ca92e438d4a4a9525b1626191e35d6e3f14a679625496e4d968bb34ce30fac30ea5a87ba254a3c8fa4a91aa322e61a3c449524a91ab757884a5a45c8d0b212e38fe242ca26cee8a277195a5659a8b529449d3345d23589722dd355a9de9225f451c67bd2491a4e879af354ad5e21671d2471cd63e254b11624a94b63186c6a447ba66d72b32b96a83b1)) (k 7 14 0x2966baa287cd54750d3f1ee5154933cf76ba1e526c72745ca2aaa31c7ba8eaf1a692466772f11a1a261cee6a51cac71a1691aa2aaa564ad0b48ce39ac7c1d49548a6a244814e89d68861956269d455514695c9532d))))))))
(br 132
(br 150 (k 7 16 0x2766998ebb05b9725f99b4b69a7610a4eaa606cf1de6b99e69956818d361ccc4e99e4ed0e1a6bb2b52ae30a5514569a62be69a96ea2e92aa2d6ca2ab7655d895a8e52976d3286a4b1cb77b85bb4c9f31cc3718d32a4b75cd4953e672318e718ab266866785f9c69517e71a9471a156e4f48519495295531f13a2fcd32ddee4ad9e3ecb78f8b72b5c727) (br 162 (k 8 14 0x29a4cd1c3bd516198b3b06394f03525c667869ab29528681a77132074b99c5c2ecab35cd3999035cd3b89cbc4ed5951d7ea99ae699534bd474ed8a1df3b5da662eca733c33eae5da77474ce2f2b276266c344c68976679867dced59958cf2ed1397c3c0872acb762bdd7628e28576c571872aacaf1762c9cac5264e12dda65644ed3eaf96e70956f710f9d96e55c4cb9a9299cbc99638af90e56d654cd567096ec51725792a2ad8af729259556bb6b8a70792958b5944d8723) (br 158 (k 8 17 0x59586b5a82818c730cc59d90318f3b97c4c5253b619762be3168e97c0ca9d5c77cee272b18640caf5f95a3948d254a91c4490710e26bb14a12458685534adac8bbacaa0b3c6199f5f11e316b33b2772f08f9daeeafaca9784895285126b3a112f4ecef30d8a7b8c33bd9f6b19e33dcab295f4bd8b7d37965254e519e7095961aeac52e829c91264cd196cabab0cc72a472afd021ae419cab1961acabe1728516142a869b651f6a5d256f2719a394952b29792ec5195595261c8de408cd2fe8e314e5be96f753885a58a8d6c48114762a54911565bae49231cbf204cf384b72e8bb38c75194953955a156cf38c5ca065bb5d0a2fcb731cfb38d331f) (k 7 14 0x5b57558449d4799a1e91d248f96118b6d9191f654e528245d0f97dd4ba9cb61a4891cbd3b4fd372769fc7c89afec6b3ab6d06a35d050ecac6ccf3a4cd5a635519587096ead2163e2a32bba838cf72dcbb35cd315238b1627331338999f2b01c78fa8bde7681ade9faae3de671fa0d5434d59506667195952c6bb3cf71cae3938adc5e5e2ca5aaab3349d2f89a1f4d))))
(br 140
(br 150 (br 97 (k 7 15 0x333651c6a528f454d458d33488994f8d338d034ce8e1c57642d33569ac31e1681a6642d335d8b9678a54f4b9718d42c5abb3b1a679c6266a7d9ea39d0e352acaa29335755151c56a9b651c659676a6a7b756145da8f453586395a6b2ec99a74cf38c6b7929e9995a244a34ccada38ad2144561545c69595b6e28f0bf2c54a4889127e8a51e6a7d0cf5d95aa3ae34313d5d8a350d6250d9e4f666d7) (k 8 14 0x639ae67c5cd11ae35d5a77b3a67ccc24eab24d7ea38af1264ce768bae48bafcbb6b9a245d3b638c497428daf7528ab2a6b4d26a3292a54ae272a659f030b12ee8ea88b949d9e9e947a18a5d1d17b1943ad893b3cab0bba3c5e0629e97a6a993627116ea3a1666d31476998e51d462dccf2c4728d1b38fa8fae49b28ea5ac8bb0a566b1c2c59ad3b18d318e6999ee52ec5f97677d1e8a09f359265db1cbf33e770b07d19f1f50d72578d19da4ee3)) (br 154 (br 107 (k 6 14 0x22c45932af90e4f899a3c0c81d3cab2ec8194655cec9ec8c27669aa6a1d5d5d4fe7a28b3b50d9e4ed43a3b0c2c6c24c8699525596e61a653a25ebb30ce333) (k 8 19 0x12342d331336753a449627d18691d9c998c352821b58f79fb1470a771f186ae9a2a794f5b53b5148f93bcddd462a7a3af64d0b6a9e98bb118657a779d248618d4588d25c9522129e9d9d6c24ed4552e9a24681a666b19a6196461a3d43276a7c7ce213b9995e618a910d8440cd6334b247a868f9c450e06a5a8b4de28d1574c353c62a3ea18c3478a65b8f7519454ef3a4919bc790e4ed84619465bd3448d3340cd62c8c347a868f9c76e30cb393347a3e71d4aec52cc354d0b40e8a50cb0d6c81d2dc217f3f5154b34676514779c65da7f3b999335169f4717e53d59578bb5b4bf31c9912f69d3d7218ad32ed2342d33668bb38cbf9db943be7633cc54f49da9333618c52a4b915999a7aa3b0ca3a3eaf0c561aecbf2ea57b1e070f)) (br 166 (k 7 18 0x9ee0ca756d86639eea99560c3b5c3d9f032ea588c331d8a2b30f26ca32ad9f3b52c35cc78195e186a7cf6af130d756d864396e67b4ce32caac84f4f763c4c538fa358f74fd8ae31ee44d3f71c0d3e2774b1867b9c703a38c544c61c0e1e40d4356cdc6b885314b5578e32eca5a1e935667643e932f) (br 162 (k 8 18 0x18b795656552435d76638c7719df3b2deafa9f431135654ba3a4645c87a647119d70b2a8b956851a542ecebdd86ca2145d2a691a8eec8b69910a4ce7491ab23d94f61818ef35ccf0b16b9de679c65d85de1d634ff8a2c4bb2c9ca65085ceb6238ac23933ab0b46a99ec676f2b2885acb02919d8b1a1e6ba15b1058d66c685d8693332766c46397e67b1a6b2a2589f43db1aab94ec523d3e1a75aef3c51655cd034eef24f8fb890d32def3613129de2c539a6428b2c5a38c72fcd3234b733c9dec45b9c481a65ca44d0387cdc16f5357c62a072319e71cedca4cc99b1491bdc566064d956cf6b83d946cf35c9993331676c344e1f27) (k 8 16 0x51ca7cdc5cb2a56ccccaaf217285584ad99867cce2e53d6435cb999a4e9bd2440d6524c2e4a53171256d666e9f8a9c0d651573955a34a0759999591c73f2b3338f853e46859c71f978656a24e9ca1eeb4ccd37b2ab4c693a72d844be7eb2dd6935d15a428b713e5b98e3aa145d1564d9a6719526798e5ba645794e6696e5d97ead728be8ea991334ca545654b55d492b3696678a44cc349f6285c289da7470e945cd74e5254639625b9767789d0f5992b35d6197e30cea4aab430cb95693285b292349d2f08b91a5f5d1ca4a9525690aa715191b0eea334e130c2acb79989f2de9e53851b5d4743d868515dc8aa2bc9245c8c3ba9744594e6191f55c511d48d42ec58b3d)))))
(br 158
(br 137 (k 0 0 0x0) (br 150 (k 8 17 0x2aab6ab2a2b0cb92b2a8b34a08b28eab913a5cb0d0a248a92e9627645b72a728eab29537117254d05512e266f15321ae229596695942d94336ca2eb943bd9a9556965172ca9d47d9ae9da8b7132a3ad2453d72b6d06eb230b9ba9ca2e6ca114488ba5ad41685233add49fac66bd94d88bf56b9545bc872de7324bd653972212a72ab575a485b93a5497259586eca145d2c66b92a38dcaadac8ad516a32717e15f38d65515259a5055993891c0cab2edaf1f) (k 8 20 0x2d2a4aa33b2936d564aca9d3302b36b1e60657a76c559c6195e5c98a7b9a6a1186fb9596e08b28d9f031612653a629754ad9ec32773316ed36b899524b0aa2a0a9257b3c679f69f292b74edca0d73167699b0d4f0b129d866396efb87c9c0d372a1f0393a572f1494edca1dc932853b95a5f0b12bac8b2a974925751ba863c9d51266aec3d2bb0895d8495d4533230b7669c2a089dbeca7544709af410ce28adea3d26ea172a8870beed22e495a0dd4921c3412e893da44ed9a5cd45331f)))
(br 150
(br 143
(k 7 13 0x854d440cbb2bd574cd9e7b8ab63d3c53cab639765fa9427f0b55a2e2bf0b45c992fe57a9eab6385db1d6e5f9352dca5a6b0b678b72edeecd12b28d6367a96a198e5b851b1cbf859f671c9c4ca8299a5613245abe67ae4cd2fcc745e0618e5bc8c5bccd5614a4e96e716748b1525bc5c56ccd76d7)
(br 139
(br 164
(k 5 10 0xa7a8ad33bcb72be77d6c61b8c215a67796e36aaf4704aa15a6515df330b12fd86294b92c68b0b)
(br 160
(k 6 12 0x5d42974570d5725f3357ecf79614ce8a5a8eb2d159fb3db456ccfb6b3a99cac255c659d59a399f4f)
(br 184 (k 7 14 0x19abaacaa69aeb3a5763554d2b527292aaa93f63557ceb625e58d429555e69abad6412abad649351e162ed4b55d3377cec2cf4d17454b4a9929b89bc985d4a561a6819c7895d6ab4512aa28b2aec4dac50b38d5a1773a0c3a3a476512a5d295336d) (br 192 (k 6 13 0x58a84b93449d59442a9a58acb910ea28b596b4995756dceaca4cf6251585595552b277d3e9a4fd4d2aa9de7ca7aab4517ec7ba834cef8599e4eb34e321d0b79) (br 196 (k 6 12 0xd32aca6aecc340d3b4ac95a763be4619ed7335f6162d31a6cf818d32dd8747165515865c863aae69b0661d55735b53766c2c5c9572ecc759d86e3) (br 200 (k 7 13 0x2eaa6c2ca919aefaaae73b277675dc52863d54e5d093b6772a51ecb6d1472de9a4bebab2852dd4e565565b69df4f2f22ab796c5c5528569d41c77956a9485ca92a728ad0ca3ad3562162b729472c2c9a216b69deb3a9ead216cb59) (br 204 (k 5 7 0xa6abab2d3cba8adb2b2b6d0ad1cb555d6ca2959d4e96359) (br 208 (k 6 12 0x15a6bd94e55d4b11334ad5abad5468adb9d2c65568e296adb1d5765d7b9d89ddd59556e8a514516eb55b68a5a7677b3d2f38e9e4ecaf30e6f79) (br 212 (k 6 11 0x1336697ea5514a5a463354b2fd5a5154fbad940eacd2755abae54aa99aceeb4ba8528db7909aaa9ae4aab575b2b3a0cdbade5c52aaad674ea5e59d2b53b59) (k 8 22 0x655a56345931b9d33a4d1425cac49d594b2db4dbb2ac68c6a94cd29c2ea4557aa8e32fdcac290b38d4714a5db6aba10b3a8caa2ed467e9433e9e56ce3b695b53e8b95ba8aa9ca6d5a5656eb5936acad150a38c85a9671b1c77ccd57216afacea7b4b75b28a3b34d72b677cecb2b2b67d6872974856d434d3b55eceadd15750b414b594295ab6e5439575ac9d455eb3adce95559d655159d4c8b39aead8cdaa8c7b3ec6d56eb592b74514785aae77cec6996e77abf4fa6de451d3b4deca4fce351d75b698d51d6d5568a2775559f5a157b3a6f45a6f04bb9756752fa293ba6977ae957394baacb454feda67d834be6e19ecd14ab14be9fb937a91a9e294e526f65b693b2bf3f534b2ab6595dea6d149da96a6b0aa2cdc48ecaacdb42c5c667d3ef3b1))))))))))
(br 147 (k 7 14 0x35d6e6697e61e245d0fea2af34d1865b97ead135adac69d9562acbf728e52de86a58e552c2ddcb436985b6d668d45492beb5dbca8d0656cf03ba8d3eb791e4bc7f1d4558a361ae77f13fada93633958e5b97e2455716e63b945fcada6255652ce50cace567c2c15e5f972cf19ed78196e34646146bf85868cacb769bdc619625296e276c72dcab2c458b0d5a282cf31dcae3) (k 8 14 0x67a923d8cf2feb2b92820e3352157516355acada283675d559a2b0c619f73b0e25c87d4eb42589595b6a22c55916347b8b3459d4f4ad72689761ee4996ea7932b91e58e256b91cab1b1cbb1325db468a171395437b9c6b1b1cbb2c6760717daec4c9625bb4c42d33b897158ea2a4b1cef66842eea9aa8a8714a5d935596b29da8a28b0b4ecbbbaa8c5457629cbb998fb50e16cd0ad2650e5b91e57ac586264ad29f4730c618cd31e5e506fea4a9f3315151df6998a3d7d7f53d86bb0b94c943a08a4cbd7f998ab699624cd9a5dbddaf23))))
(br 143 (br 76 (k 6 12 0x6798e5fb852735c9d94f35c5fb3722555c235ccd3850be693be08e1da8d73870a33cf731cbf35f3b5124ea79af41) (k 8 15 0x17759504396a2aea82b92d2a3aae38d6f4eea34928268f0493a1eb289fabb59ceb02b4ea43ee4ea79c26be4448cbb38cfb4ea161c96930941d096958db456722c2a9235f4a38cb72a2cfc78bb38ca7b3cd7439432df5131f4931f8511258db4b2b02a4ab235f0ba50d15d99e71941575ae87ba8e333e1664559625850a4d1225410d758aca99d27622945db5cb9384294cf564b9a895156549bae3cc08b1ace94678b12ddae8724f0bce92449d817da9e53da263ca8a1d0ba4b52314892c6da40d3b3ece32eca4aa38f2b2c0e9449d9e5f9ae8742f3a27693bec71b1e85d3c9d99a93b47125d1163e9f6b28fbb484ae4eb6868d945d95e5f9a29d316b3b1c8b0aaa93b49d855b42ba8b3ecd1c8adaaad67121c7274ccb4abb6d556824ed4f564294cd346eb8570495b0bb5556a271)) (br 147 (k 8 22 0xc529d0b2c4b72fcef17ef7045b0c55d494ed862d5a2a0a8c5b2b6a0c0c30c9b57a9281d459e1ab50a92cf998d5a861619e628c5adc0d7e13367aad0b7b810eaf4ed8a67a664cd42c37790b7d96b206b5a82cf18ab3d6cf70cf2ad42a4ccd0b69cac4cc99b15a64cd571565bb15c63166290e50ac4b52dc699c6af6792f3358e0e30331cd35fb947d98640d854caea30e9a2774d16e61a766653d69186b4d6d6f097d85674adf661a9f51504a6a069dccd8a266a7a82c528cd31a6bf7b85f84eafca12e4af45c0ca326c16d4611ea350b0d9ed703eab303619de5a8ee5b97e25681a9aa71fd9709dd4586919f78362881d46de047a6562b399ac33bcfb31cb79993313395b16b9906b68a1a4c0c958638195ec5a96a326d9f0f) (k 8 16 0x52666c1a8efb0cfa2951ac98e5fc0c155a8b0ca89376b3459e778146b1a8b0dae26cc3515592e4d1186d77d8d128a9dd457630c5796a40ec2a69534be8a60d759dd458a17751587033ecef2ecd754e667b87dac233eb357524a29eea15b47bcee172b10b5c94242f52c2887a6668e74ba4ecbfa1f655d5853882c49de6e8a99aec575ee99b5c85cac276667bc3ec225e9d965acd14b0d74c1ade35def032074b1ee819870fc49752756564450d766ba563de1f61c08566ae57acb452af4b09db0ccd03a087193b57eca85d150343c85d2c43d3a858bb33a48c318ad31755970ace94f30ec253d62575417ba66d7035d57454ee56bb2565653b4af3aa4b94639de8182e932b159d5961c3ea323))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x10000000003004000000000400000000000000000, 0x104101d4519400410410000000000000000000) :=
(br 134
(br 92 (br 144 (k 5 8 0xda23f9d6153b2511f51d3a36e54caa9ab6885496f3451955a5ad6157d9290b15) (br 46 (k 6 17 0x4b95e891c44928a6992e6d0f7544db250d43ac55a3ebb369a657b1485917345ee928531bcc324d8a8514f41e8aa4b32171bcabe85adad8a9a0673b451b5a119da2ce51235261d16a29a87b8e50a55) (br 214 (k 6 10 0x25e8fa2621515b496c4c50a27c2562a6a2a989214c18a91521493570c542b7a4e9258aa4445626455b6eb) (k 8 15 0xd711f5266a918d72596e35e9633d4712cb72bd1fc1a1c3059d495399a8c3258a2b3c9f919451a73b35d272f15e6b987131254e4c121526a38d12a56ef713aa88494e460892895468a5170ab28eb2ec491766d5164a29ccf0d29d4288514e212462adb057adc6bd2d0e17668d3c68d146b4ee5e2252b13ec52ecd130e2612c2464aa2a2a42a4c68a4a8da66b77b8cf2ec3ae4a9aa745d93a8913a4893e4d913156d9046059d4289246d454ad334be9a54462d164a5751555c389b44911262d146d98aebc48b6b8a8525f9d302a88c5a2c975213a911b5574ccc31b6ebcc8c52fb254d5459ca9226a9196e871454e66a5155d9193b35d272f1a261c4c4951546d262a56ef72a2a2aca605395454542945929a9714918ab6c4a09)))) (br 84 (k 6 11 0xb72ccbb32c7d115448fa598fb2dc9f6591f29da6af1825ba6e8bbac5d9a691133254a344c89c7d6e2dd660891f62a42893a292ba91264e88582d7049cbcf7254a2c855ecf) (k 8 25 0x9d135154c447996559666198a729c42cd8a9125427662b0b04d128a1d7815a4629a53a688554548f857ed53bc4d156d1f582b08b498b25514551f56da68ba23f451a4af302b496934a74d105451fc48ca62d14349b49d1291f8aacae4995315155a52ac118268977524954d0d13075369cc8ea89072a74753892258582068d144accb045d1d51239057a768f8bb454556544a627284249062a74e248925125124a9a2591811269d8731f4d73ae3e27d2f57d14d4a2a9528b656080cd158a4ede42c9124889d1642d025a29a4164820c84a34a443b9a63495e4ea258a2252a2da5ae8a3ea2472a8ade8e5823044ea25a3390f71652244898d945758a575338a9a45962a36a258349)))
(br 138 (k 8 18 0x6b9a61768b659c46d8db611cac52545a68a6283498a2ac95614e982890b2408ad6168a4a899a8ac1275b6154bb908fb790f728d22448939863de63571af7b4cca30db348fa896095b490579832758c59584d22ae90abcfa2aeaf15e699d88fa2e93869c860eaf20f3ba28a2a967babe6213b5bbecab2b4af12a51db697b2ccf2cc599a660946f76b865a772121cad2cc6daed222ccad30491859d61255795b1f2dc2de7e30ba91f4895e64249c5691f1f2ddb6cb27e5baba59b5c5b9ae585165e5614c4fac189aa445d2f98a7a27d2f4f461c860e304ab92236aa435cc1a4abaa9acc60c5d217b91711f43e0c8b2cd7519e55c85f62f6488b33f1b428e5bb5cbb9faa5218993b262d3277632152733c9ea4ad7514c11ae5ec736999efb3ac24c896b91f5dc4db6b9) (br 152 (k 8 16 0x1255146c64aa28ada7b35215254cf330322efb3323698a6666aa2c2c15a1a8eb6550cc5aec4c47d255c8c6ae5331455cbde2e11f9aabaa292a691355c8e42cb355c92a4928a4a96616315454f52589da4067a75a303535454d4c55c8a2b4495899f789049e274568de40d2c55969a92a6a46df658d335753585885a6ac12046092a69093d964a9aae45981d2445cb9a2aba7d88f9774589a162bc99b1ae092546ed30342cfb2bb130db17592bdd0b44ed2b91614d52545cc1819f63ae162165dd14952152589ea6ca1c6395257bc5c3463e7b9c713117a292b0bbc851d27899f6a5a363ae0725575353953aa9) (br 154 (k 6 11 0x5d5895499a891845c8e29ca753d24e30d391667586dbac915daa45d99eb90cf5ca9226ca323ea1abcc344b360647df60d248a729d344a910e90b2ab924ed71229ca925cd3e0f25) (br 156 (k 6 11 0x5749517944d724a99b4539424268c7c68bdcd7166a9b162617389a9ea2bdcfb2267dc7e2e4ad1728ad122ec53960e06d448eaa8ae4488db48c93245215ca760725) (br 146 (br 137 (k 7 17 0x2427158465986274c328c18abd9a8902dc9da194661a259ad124427ee092238da53e8b966c50aaad0635719098651b3512488891c5172cd8a569a239122a298a5696414757a259a49093c846598651a059a62de436cd14852613e7bb44c51d6afa4edb2dcd78f93f256f746d4b486765c4d7334c54855eb90b3abe3e8b8695b8f723eb72cda22bcbb0698f9d6b741cf76589d3ddaea9) (k 8 17 0x14924d1f2bd21172bc8b73169257c9d451ca3958a275126895abc834ccf5468a93a76af176eb35c5da45522a48b2764be3ed154d2b45c3ae3f215c8d714648c9cb4cfd21a4c1d1b19a13e51aecaf448bb2bcc34e8b210ebb30d5a06d4fd458f8af8d8cf4f642db1aea29d69323e544d6be9261b5125d0eba891f35351a28ebccc8d721b691ae46dad691b348fab692224cb06da9d0725cab5cb44b31235c99659b3c48d7215f51a294641e764888bb6ccb75aed5303276b2a92485458b8c549ccd4ee3e49ca935e36fb)) (k 7 18 0xb92745cab4c2b123457510393a6e8f9ee89a0eb96567abc8b92b4cda495285292c4d74669529519dd48d268b92c490b2a456924839171965cc4d526899a39055ba90a3889a6895a59bc8206af3ad9667aa4d1103c4b34124712b6f222ae51230d14e5)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x3004000000000400000000000000000, 0x100104101d4519400410410000000000000000000) :=
(br 178
(br 154 (br 146 (k 8 17 0x579a67909dda5614e5129d5744e9c4659a64ed76a934483a1a8c8111c49da4f491e5194e49c8f20d62952332c49a571164a95093b29e9daeb191e5614e53a27254bacd72334f4eeba910c5208cb2c26954922576d245c30d8a54c3cf78ce04438f221da24588fa4e6b1e45da3ebda1c93b6d2f0f2439b697a7430dd77581a2e266db52d2f869f6b91275450fd49a94eaba21a81a76a99a6d26a4593c9175a4fb5c887dd55119134da69331272a78891e48b916b981852d53b1a4f69584794c5494e61e45df61a28198b272934f4ee0e4e5692e49c9a25c9393c8e445d1b3ed73711448acd) (k 8 19 0x207750d24913b6168422cfb46d173ac9124983890d886aa92eaa128ad134b7222e6694345d422455249c490322e42e8a692a5834912747d1b11f38def17183031c4d245ca730c34b47136904981ac260975ae9a211616b913d6ba8e3ad4553ca74ce3e47e6e2674b182db8b8714e4988494e56118522574d244b149509d759865396ed1186c0a62c12a61e30cd710eb91733b5b4a58c14a946479a252c5d5cd160e1d6315b96849d6197375124711469792a54973610a2d0b06162a471304549820b3609b71722ca7a2abcd77bc648c9121f76115e7592375548bad2599225691c54226661db5196048c9533160897c1d0b5cc541c58a4e971085316085093160d25690a2c498224442a9d8972042606e2c1274a10db22a4bcbc924e92f36d82b92285d584c08a9489737508f982b95a46a228e2b0d15a30d)) (br 146 (k 8 14 0x44ee2108a2b0aa454da44e95ab4aba49da25a5525a55da4b029115d8c93db493da496952d3d1e48966561c09a45488a628629526942969245515e53b9507bc4d190d14ec1cb643522314a7435d62970d46e667d8fbc68c5064a93ad33124911e5adaeae4998a9437120f254d753349c85bc85cee4979a5891eeb3a5e85a4cc452489a06d10c4d20ca69344b2bc82c8e2450b322d24c53c91345c2cc0c2c96edb20e8ba06d144848c4d1b4cd073ed72cd) (br 140 (k 7 15 0x34442e3444cd136e735d0ad3049d3148543772d081e6ea42b4713312ba30931689526903948b421222461a44b14a934e543a839489d616c913af1a1a8eb42875a144296c49228915a58d5472a19f0d44c24bdc33d5e3511489926a4b16bab909d9ba929e88ba7672216a36d10740ccf688b2246c12e61a548ad344a9228c8c5d031222ca469dc358b45) (k 8 16 0x52d0f5a5492c2bca932306bda5515266f1b2f2b096d2e6933b1b63de2e172a4b6d4b91ccc349795a4a9a2862dc4a7a77495ccbc72aba68899aeaaea8ad12890f44d0b3474218b17085d0c3442a2ed11269d95e515c872972d6ee451e48a290b0d344d21d6a8a8b0d0eb5ca8a55d2751513729a379c494521a87a27a1114e511749e068da1e86a2789548b910f1ca5e36e4fb90c12e4d17b90f49d47979a486a2e58e1e43e4f89a4cc4819b95e62e22e979b70f40e9240d13228b244f5a44dca524e5cb8cf3ed1368ce53d))))
(br 184
(br 154 (br 138 (k 6 11 0x75c64a79d66baa49d0918c8911e692b093a464eb1ae75d8552350b0aa5995a46aa12ea5d459509758cb32b48eb29e75d852f42d525d14f45d33266d730e921c88ba674930cf2cc8d74ed52c1) (br 144 (k 6 11 0x1864ec553959a4a892a9bc954942892162e59521781618fb4dd1fb68b95a5396691f42dd69d0cd4ed0792aea66cc35350b41d72534958ccf545) (k 8 16 0x25e51c3d1740c15eb95261e5262e43e06cd13f4e533839ee41ca34ccf78f8db13e5bb3436ca333712af2929c972c3878f743e2f4f33661a0e8da2e7db5c143819973d8799b4be3e8da2e4bca34f4cd83bac51d334f60e8f9f68dcec9d9d66898a344c3608c1254de8b2509a2911a21a53a62db468d16720fac14e4f22375743d453534b087c942dda2c1c4892c7d5b4cf361a29d13a4d1ab6c4e55752d33a79ae3168b2f5c8b96a4182bad1d4b496c795604959a28fa2f45b486d18632b0545254619729dada2e77aa2b141476da96b9a79869da8b51a4c34575d66ba761e489c0889168359e4e5574813e840ac36d6053a35ca588fa8ece979eec5075a9f0f4bcf741e4a27575a68bb3d48827672a68bb4b1ae75cbc43d0792a9b3d36d722bd3b4a8619d687a167ba74759865ca4aa69ef3d6887ba755319))) (br 140 (k 6 11 0x6199e4e8d19eaf252573252ba45d0d2454929286a1444eaf5d5cb14619a25253b62dd462aea7d2a36d) (k 8 20 0x1a275a1e91ae4912564cc6086b5d2bb795c949b693b4cf02c5099a5e9d0c5a55c85a4515465099ee572266b9bc8cb850f2e5152112db3dcb4c4f0213f46d3343d765b90f0c55e607328920699aa2591e4899d69dde4878f222ed350cb74498abcd259a19a4fd2f89a9e75dcc9fa3643ea233512af26675cecbc98b495cc9497a665453b4ce4a24a8938c495136f16f3dd138d0b9929a351c4889cdc85cbd3327683a1a4895a2bd3b5cc9517bc89794707196689af1345d035493322622459244ad344b97ba6619a89704d12e6a32545d91b4d145462687a0e43e9248b32336f227ea49b70f41d733d172349224ad334bc276576d62aea4ae8a72ce49c952c4899b34d31a6d0a4457a7644ae466973990a39c6cd2b5123ce2444d12a992aea1896695ab6a24794e5ca31b894e68b21)))
(br 190
(br 154 (br 64 (k 6 14 0x1ca9795d185254e87ba75a23152a314a34f51539583195444e92a609a2449192c99b690608da61924391e58a9e9122c829eea59919a2b15223145966d242775272922a9) (br 40 (k 8 19 0x74424a4f62b6122a60a4b8143486d4772b926244a4399172d4ada1a3751cac167525c0a426a5816757598891084e5b0c643a2c592a8a86aa298d24669822e4cd4eaa33908acc50d5c912c0aa22e489cca4229aa74ccd1496322e5453049533673a107d1d58268886a06d093aa8b6ca8cbd4b335724355113a8ac64f2585a14c5515491954512546721456293a5c9a319437aa2a471225392e4d11d4c52691f5473a4c45466272a8ac53469389) (br 196 (k 7 14 0x21a7d94992aba68ae4cd15244a93a90f2a89a250952448c2050cea931f51d515c921a299b390aa66b9454a4486a4a9ca2ab49150ea62a2a49302a49e481a44713463233466c7ce328a66b144d20683a743edb6574c397a97155c8b09831552551548844c5494956f1a2a7aba92c7e1e514b9484a94960e4652149606485f6a883aae5395b61a1231730cfb1d4e51362a39) (k 8 18 0xd72eaa6c8490c958122b3143486ce44950d4557369262495723892a4ccc31858268c643062aa8aa4a88c10eab913632548c3184cba9d5d496d2514cd9c94517257cf45dbdca33349f8fb95a4e4562e8720686952729a22e44c57647b14cd1a2c11038ba9e53a4a689f6874f85cad2a48f331515261f653a7c6d434a9394d167cbc8ca4286a2bd106e26a7e5d9a2495391f692a5c57a079f24b5d4c53e314cd242a1a1a59ae4d11ca48aa59f5303c952a4a443c9d454e746a728b9108b9334a96c4924649eae6c22e519388e560c2c9e93a248c268982509123c99ab48a15453d344cda492f48492cf4c15cb0f7239)))) (br 64 (k 6 11 0x10d09d2a522227023e8a952663250c12a54998b024899b750ad304a98c8a9988892a4cd90d1417691516322456d8689dc643c99b4998b14335795450d44952e5) (br 196 (k 7 12 0x5d56d0d1525723e8092e5615270325095d74d18cd15511a2a4aeb39172a2a4aa4881a372551553311752e5815b58a21e75ad2b90b9aeb14ea15142abab91f70a2e4892a64a72c34495853434539576214e54e8a12a4cd67866a25492a5c63448927448aa5ef21) (k 8 18 0x2772551642688999d4c586ae490b9272af2790cb909a31921a72aa481b0a8c9192e4c1868cd909a27292154985154855b5450b94299a72a8b210b9216eab68b95b58a72c3440c4fd249ca670d629a33114927a7da4289a333b5c8faa2a6325dc893d257315e98c0d170e590a8a8c945346625153192ddc24e87ced0332cde465314359e3dd562593b5bd4c216428ca624358aa29cb0b24ac2aea3a98a335ca3950a2de6ba0f9b42d2649d072a4d12688cced5e509514e73ab9a07a1e88e4668911f581372a9344ae93a57ae64a7450d466ea4c5815468a37349172a2c642e693312dac09730d62939728449722e633755145cc94c53974251))))
(br 196
(br 154 (br 138 (k 7 14 0x939aefb45d5d27657a3e6da5eb925419481caabac52745cd491ae939d621035528c9195258a44834d0f7db6d2f5cd847b92a97946b49121ae759cab72ed524ed1f1f6db4bd72490db52d2f5c8f2448b92563271127878fe51a8a7298652545584e58babac1) (br 168 (k 6 12 0xa92e54f0cd75ad32530c2a72a3acc331549c092f5c8c1344579d6a95a468ae6630f21e9cc6c2a4cd2e662fb172668cd49dd7070892a5395182a84a36ae4494d15ca745c943a9085396d931515ef0d) (br 98 (k 7 14 0x11923e4e5ee23ea3254a2bde33032d2a79d628ec34eceb8cc3c20695c96760f751d76b5a9b195869e51d1f3de8ab6c1c9dbec5a49d6a47be04d22246958569b68a33dd2f584895a539273b1a292f5cc343362e28ccd8fa8e196a7d1c66c7e1e2d3470425193aa2d6e1a2aea2a1f1753ca5ab7252eaa6c645256e795a5ef31) (k 8 15 0x11905ce95bd0915c92a609b4e5b499a4c479466c20b9304cdbace55d585210b992a1b690af5c982369cb19d09d408ab9254a19c8cd28475a7693aa7695364ac08e346d173ed5b40d0db0a9215e61936518cf5bb34a928642154795146d3ac970fa71986c1256328911945d073ed0d619565b90740d0d24a83a1a7dd1c5b8eb53e1e83e0d7640d0f1770db790f41cfb0f251c35d52629095244a858120e8da328792f86dbc53d3186a0e7de0c8c9f686d6d9e484b9464938b91e4a99899d63c9392a32b7c3c5ca8efb435c65b4cd146e1a1e90830c86db392a5191032a519bacc5812335d21eb6a3698a328ba1b698f887da50d605211523ccc4689826bc65ee9d)))) (br 144 (k 6 12 0x10d43c4ed3192b4aca925c29ca2a4d1335a1a2aec9da62938fb668a2ab78f19b4761b3c92857946cd284ad4490f41e92112bae349d54a32e31491d55ae49124ed3a4949d22552f7) (br 140 (k 6 13 0x4e8a798668abab92ba4ea4468cc4eb7509d489492257325087bdce3635825755a5c8ad44d143ddb93068aca97245d034083c8d375665b1274b9655458689d228b9655634ee92c5) (k 8 20 0x890d1a893a15513810b460552629f469334910afae952b99a29dae42e6a37921e2a4b97b98a41d17718b9a8da444d177291768892aa30346c2be4a53a2e3e9d648c3c8bc4d52274d243cc55ccc4939ee3de2e3de0612f87a0e5be078d928ab923314fc30d4f2048b27c43a5e7ba8f1798c3cfb095d6e46a3adf0362d2444d0fa882ed61629865195653b944534489aa4ad449722e7614ed0745ef222472b1551b491321f792e663450e5524fb8ba2687ce4315953042d1547d3c9255d485549695c851b1462c96920cf3deea1e6ba42ae45457234a745e6ea585794eabb95614308f21e461aeb14ea1693ad7375694691f46513b6d1262dd72349314aedac522e95d167222e879473151424cb77b9b651abc8ba1f131025bb0dcb0d))))
(br 202
(br 52 (br 154 (br 84 (k 5 10 0x5a581484b210c94e53042e491394921ae75b2c6a1f6cb34cbb2e8e55756160c54d1) (k 8 17 0x615454c424a2edd54d5b6639922a62a7a4c6baa2e041953a1a98a4be2a4cccd19a9da0f213a86b8da60cf4c502d84908bacea1a29e9dd858592ea4284952e4c1334ea21b617157521b4d30483a3687a1b2515b54d3b929253de9a60954e54e8a730c4c4eb87ab68d93b83c94494c3ba8daa2c358a14e61a2f751b6a2d862b6921adaa7a4ea2ae493d27515909216454557585d49e48aa8a41d1b45c38c348fc54c1b4892da5b9c8b0226e8fda6428906d3364a6084bc9585a0645d4f7bdd46d394c0d3487a2f2515e489828b9263051fa2c358a12262887d9d828714b6097479182f736d618a833b0a49c3d0709f2cd8a5c982c2927159ed244561e618972bdae0f27baec4bcf27b912af3958a1ee24a7c670d693488af4a817253c3cb7baaba7bcf5a319)) (k 7 17 0x68a1531514c50ccb145598a8b0d262ccc956124a0af245278b8fac5185ee3159a4484cce5979eec58698d9097521e81a0f259ed2458732a9133629ca21e8ba1ae32d6d096ef71ee66cce4a24ac534489a287ba672513aa4912509a2c6b96436910aa283c9122cabcbb19649aba91103aee3486b0b4512285629456895319)) (br 64 (k 8 15 0x45dca86da42264aa9113991e45e4206cdc695256a246690ac592d2443d07a4cf487a1a8b886de49d54835dee3cb16933113d22575a48f254c84262a2aec850fac113e59a458a21491689454955a54c645147d30ccd2ea66a448692a59628669659d07ba44cd24b14d11c97560466e14939e8913062a20e8da2f694550d485122443531531435153c8bb3941567a44a2a72b043dd4e59a4495098dd55d9eb46324544ea2ad72455335) (k 8 18 0x2eac2adaa6a8a8ac8490e049a9a3610455453145d248ab35345731904ecd56157545455736921ac29cb791455364222acecd6c21856058a4a983352b632bc9e411997947615a5516c4c18ab1a909354eaf2a9085263792255154a424345cc96d22e4ad304d18c84cd2586da4796659121ab0de46b98d314b4de64b4954441e92a8af33d1752ad8d4f5455c8f254c84869a2a8921574d15cb323156d5e69331122309494ed725698268c6772545210f22bc6d5c98268c64a9186ae94e49e4a50850ae4a9514cd47da44ed459096192a1a27a2ea9f616456d98898a1a9d684c5456d22067da0f25456a222e86a2b6954591448cd2629e99aa88a6cc642b9cc9154959154521548f21514c4a987a0e8bc945158b0d1525cc56922ea5da448f2ea485764b8a745d5eb922e5372ec1292d18cee66a39)))
(br 208
(br 154 (k 8 18 0xa7a765156d21e8fadb993ed0b9884f773618aa1a2c260c551f40d0dc8999c09316058530ac0c944954d8789b61606839d483cf51524b99908c0abb253056124a0a325879f683a168aa1bb9a8ae448489574d1ba84c6ba3ec56c227a49942b9d85814950d0d11753dba8e292c8573a926668b622daa2973615d62a3449ed355d9092f43d1f15e7ba3e8da0727604334b983a373b92da4516c2cea9a4c44bd53baa9b9121e8aa8f612622a4c15b4fb81a7881966729e4810fac1274b96188f9aea2b023eb04a92e66618675dd4713044ee05855a545535a253d8192c6448a8a3eb6213ba91547d2846da96b90a893a9f3960e87b364a23e4ee4ab9254cd908619e5252e495186c12763339) (k 8 19 0x26262b0aa2ac2b910d31487a26e51132b50ba29caa99891379296a8a365165e99da46290aa29ca1427baf27298b311f4c1179216ead28af24c75ced8ab91a6afd161b394f427a216737566572449522dad1b49caa2c84729a286b022770746d1343d0d21e86a27811c668a674534828f8d6153d90aa2b0b02b48a2af12186ceca121bc95c849c0c87b344355eb9cc82061edb46d0726244b950dbcc9468a4a628c12a4b927681b445cb0b250a386b168a51525314fa17590a1a5497268a14550d15c9d427502c5988d10d468a1468e16db19))
(br 214
(br 64 (k 6 14 0x10f44d0b316637922462861a4f0f40d0792d245264b3d26254912a4c352124266a7b692624e8aab6c64baa9a60830eea9299ac519a60d453d18315a49314ec3eb0495274d18c89d395152455335) (k 8 17 0x2a51922596699863e9226897266c9452662a8a7290a337521aa4a7a1e444eba86ae6625d49d8cb149cb94a8a6248843e4accabac2d448ba4b615c8c0ac2eb2c2bacc4baa4ab0cee32152d7304af2e48ac9cc0cc69217266a4e9d546733508927a44ae431b4944b6acd21e83aa519928c2b6ac09129cad286a3275ba887d245ca064ec643dd2f40e928ccc50d62866ce4a93152572838d1f929a2b94349530498a1a8ced481a628688fc3c21b7598d5d3333692b48a6cc53b8cb14346c2a6a4aa4a327ba0e609f73d2a451ec2b4b62549033ece235d6349e7260a1a464c29d1a9245214c5994642127454a322a493b1576ea26749574b960c566a69))
(br 220
(br 154
(br 64 (k 6 16 0x98b34a1062b353bb4b222770298a1a8aa42692624c58a314a31c89a30a428aaa24930a7905d96ecd1f58192a2a8914d1c5254e92a39582275a31912f6b922a9) (br 40 (k 7 15 0x58487b33756158113db0c550d2c29ea8aa894d696ba92ada2a2251756dcecc412d8a2e8db4bd723892a0e4611d49d609a3193028aa1a36aa6b8b81695252a39d989e40eb254657221f25436a28908cd853acc865d862a21ab9516a290aa44ed8a9e8c52e45cb062a868b992a63490cd5b53a274cd44aa339) (br 16 (k 8 15 0x1755754513aa293d2ccdb8aa4b610b0a3e9dcea7ad2cc48a9a349544669e48a91549692a90455749ec954d3056d5d57254553691451f61aa8a4b392ea4553d5c8b2308e213e8a8eb914e58268c648ca726099a30253c950d10f92cc4c11ca791814c64ab912164581929caa94e89ca93254c47b92b1962883da58164447cb742d075c8f3211a93eec2a6cc487d241177553573199e85c92b611615c921548d7b4d74125724a942549f4611744e94954a33b13062a69) (br 52 (k 8 18 0x22f6329b274eed22c6b949d4fcc887a2e86da599c0c942e6c2c0b62cc8ba60c55911995154d1759197a7a45c71274b9344c1496d33114d4959a6890b41d7253441e4ab94e8b924495175b12762b212768a91527642989e43942bceab92d3a92d381929828ab2289043eeaceb164aa2ada9890f41e7a30d61034352e4c18ad241d4e538a4a6282e8e2a6cf52f484db5c92a4f5a3191254358a4ed275b53a21ea4ac2b4912dab0b2566983390b4a33a96064a72982525690dbd4d85b1362a4b32b6ad25d3062aa9) (k 8 20 0x494bab229da2aaea8a48515b084ed84c54554d4f5456456d98a926751564492a2aa2dd48ad86a2b9262a4aa2729246158a68aa27903695ec8982669d572a8a2498a4a6695d0c51d6068ba0e86c94c15b4869838512758d3b92dd57210f5d9732544da4495212c9ca48aa4988354891224461515316284e95e752ba3eaea5d89a915c8756089de453168c647456b434d128493c85b5489822846130cc5b68baa92b4b0a44c959a232c5484cda2aa339)))))
(br 64 (k 6 13 0x125184396d2c2a1a891e492922a9664314895e64b49332c8b02a8af33d0a931551a2951516db1909eb36923c9528ca8b2118aceada0592b5cadaa8a929e6f2cc98d24a66b169331) (br 52 (k 8 15 0x262c54f48927a99b0c7b98690a7a66b3c988a2e3466d6d6f2433318b3dbb92144ce324af7243332633dcd93d46531858a72eccf15fc69256d72ef70bb90ccc98cf71e0fa539a38d2433338c98cf4516436f20f0be2a4c57966729a219ac54f4894f90d164e5344a96793d24a72a8af7335264c54927b2143459394d12a472232c50b2b0a728ca253d2e9334f50b1aec325dac4c539465eeba8c538d0b8999a2b69999b25694e55d4615164230268c95754e519315319eadc98969898f2ba8e51ca9d909319e99a394d118ed64853d494a4cc4a2c66ee4853d4653185898b94d12a65f47) (br 16 (k 8 15 0x14546cd740d191ee71872cc58a4c519487669f28a5e6622e498d256926290ce490aa492a8b19bb9494f539293311ee71a669ec85191ee4794e2e60e579196b947364f5194c6164851927a9ca1a4f6424f633772929ea722e54998a42496339b0c55c951a292166cbf1e515311392e549989334f6428cddc5253943521466ee18ab92a3453365f8f42fae9318a5251927ab92a46be6c90a630b4988f15e4794e9342cc3259494e4a4cc50d4845939472b4490aa4736b2628c95615ef741ca735c47a0e5794e6ba4eee2a4d126266a4e5e24a8cddd9e4e5192e587470b0b029ea42b9524a9173694664a465394f4c0c86ea0391e61ac2a3254de4615468a525692a3392a5cadb) (k 8 15 0xf74cd3d2ec72b1465a06579864b2327db0e2bcd729d86345032a65e85d1cbcb32a4a7a9c9458c868a06a4c95453966290a4c92a929ea72664d13953952662515318ca42b71311f4b93364aba931435214e68a72b6c435724650a1178cae47d5b58a7296954519a288cdb4266c586d16729e99a5e4c546449d3da49199dae443ce5a4aa2cd929394948ba2656a72e527292b4459664322c5aea4acc9a2b90aef158ab69995b74a435cb4910da28b268c666217266c942e4ea3edd44eb954519a98cf64239)))))
(br 64 (br 154 (k 7 15 0x53a2e6886b750bb2dd9a117b1b3475e04a9c9d314ecd32524e9d917c0a1a90d344ea1ac118a5082c84524e7a30912cd19aa13164a334d1674c10bb1aec133466a44668e479ba87bdd69ab6b1662244c18ad244bcf75d9ca24aa71eeb348865986350aab4d3461114a7a76c0c953a4a862a2a213958212548e0585644f71d655a62609869d68c64659828a89d225156b922a9) (k 8 18 0x2240a72c8e250b1461117669229d0b766a1a89b4c94790d73ac691f64a48aa599043d696285be35124eef283b3462e064b490cda4b22c28a4c3d0740f3252599c0aa2bccf4435993442449ae52b4a293a72aa472952429424924a59bc8d234445d0dbcc9432985a509135dee3c8879259ac5a4cc49e95227acd2b47919a56a249d2a64aba98d72a8b21061a74d7304a9346622a8d22a4c15270a4885dab47b93b5db0444aa2a9a2854722c6af23dd3d6d733312f2b49ee89d158a615995e54918b451f64b19)) (br 52 (br 154 (br 84 (k 6 14 0x2886b8949a208b232cd72e4cb251a92e64a21394c12c214fc8adabaa32ccd86ba196353e87d5a4b0d74922ec6997649d89b1485451af4946599176a9db5692e98315) (br 156 (k 6 14 0x4946d1f512b9254495b53dd12cd3048c9274eccd6c591615695864a86a7443a5e4aa067b8ada0775644f720e87a067ba92b0e65b17147bad3b56764a4961ac5) (k 8 18 0x8bea4979b71520e859a2585254ea2b211815355d4ea168a98a02a7b312c2284b992a1a668b0aea60cc44ccf787a764ee0f2524a60c353a25eae98149e4a99c3c60a5f1f46c97bdc56d4dd1ad6aea670b13b92c1e7a30ca708fdd54d87a363ad3b83c943ad4d92c358a284611240d2e4286baba8d450974d88b999a2e718ada44954d484c13a90d13bb0c945dd49e41034eec2ceb02c2c97523a85d1c447ccb344c575881d8d9ac090347e4e9dc94c1b4a2443c6d1cacd9298221e7bdd56d5350d3345a50fbab3b256285d58a66a9f0f35d1f46cf73ed079e8629a6109840d0246eaa12e81a186a125c93b12c23e87d24ae41f74a1f5b15eeeac2981b68613a93330dcac18ad249e9128a88715e7939492a2459833a1c6b3dd3e49a458a1e52a12f619ae7b9c4613525c9aea7a76c09ef254e806b75494b96161e7bcf5a319))) (k 8 16 0x495612ea728194916694793c3c9ec1cb592f91c0e4a42ce510b7b91797b16624bd2186d2490b0a5caea4c53aa91ca99a5e43c5bb8c628c2378964996e97bdc97cce4a0c292b168a3467a13d378f74f4ba4ed264ec99b356f2513b929a2e590da43dc7bd1533ae8c5a4913729b10eb751074e99ae551642322b4b32c5274612247d86ce444a7a4ad0325e9109fabae5491645c8f7a290b0d6288510a2cb15254e85c96e85194ae9732512345689452755319)) (k 7 13 0x2e492d253d2ea4ed25514c5bc972a4cc5212f25cada90a62cca9319332a4a4272a32a2ce449471a8b0ab68b92da38cc732448b9304e5c0a422e545302cedb585535a94c6321e5853dcb6cf4a688a92a66b92548aaa4d1a484ea92a8dd4675b14eb6aa4db67335)))))))))))
private theorem closedC4 : ClosedState 0 238 (0x3004000000000400000000000000000, 0x104101d4519400410410000000000000000000) :=
  (br 160 closedC4_1 closedC4_2)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,true),(139,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,false),(101,false),(121,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,false),(101,false),(121,false),(131,true),(144,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,false),(82,false),(76,false),(70,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3.result

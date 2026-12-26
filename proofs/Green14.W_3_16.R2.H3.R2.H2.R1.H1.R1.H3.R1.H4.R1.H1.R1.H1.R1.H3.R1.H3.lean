import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H3.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3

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
private theorem closedC1 : ClosedState 0 238 (0x410001005000000000000000000000000000, 0x1c4008000040400000000000000000000) :=
(br 94
(br 138
(k 8 15 0x4bd2d49c4cd6b506a695a6b1f46c4ad6728cb127f555a5414d63e47e4ef318650e4650d3d27b214d5c60f33d5a535485e70f061cf61e99a365ed1b4b64e8f8c32bd2f95bac54cc333cb14fd2d29f359b8b5d553595c2c8da469a85c9e4614d4b113fbcae2b4a6a8d11e81302d0b32c48ebbc84dcf53f4aee2b4a154e53d714dc8f155a7da52d3e89e91b79005c10e53525aaab02b486a712c5325d4bab3aaaae4b4aaa591849914fb3aeaac9434de7a5fde682ef)
(br 154
(k 8 20 0x11e6d0459ed2f23cda911c474a643a6828d0b12e6f6188e65c585625c9505215469e9c89eb0ab90b2538c274a047123430d4f1e4e274a645c93341ba84c9864f69f7523e36da486b9b51d29944891a484b13a51938b3d368340c29b409224c8ca3d1224cae2ba8b14e4995057132aa32d0812c4da5c8f2194291e9320504d94e651d2389b43d4086d4b575488a72e5bd034711851a1506f3cd22308ca3a4914c89421c8f2dc8ca6d02148e90a441308e91b49f588579e7193a4f23881168f819df193cc27d0d4e586a7a667148954638ef42cf325a14a4258d5551a78e0dd5696d581242c0d56821d290dc56954666505332bc911c4c275)
(br 170
(br 58 (k 7 15 0x11b40cf33ad0f09b2eca37799e7989126dc633d5e31d1654463a2ca6228ad244c34f0a338d0333cbaa2693bcc79cb69e7d18e679e675a0646cb947dc6578719d2c747d162b4416c459308bc8490a5722cdd4fb41) (br 34 (k 6 12 0x5696e711e46121e166459f497a784916461a08879c69f184972e4c717e638c2a3618439d6ef1d6b72369f8de2893e339fd4e1d6438fb796a42922643ba53285) (br 26 (k 7 13 0xaf38871309f422d36618fa5894e29d1e8117b4349fbc89f2c886b0d4f38a4453d22ad29e38a6e26c8f1e675a5cad27e422963d9c6c30e24b9727d29c8b2f2995f86f22c7d264c38990d1327314e5e4b9a08e247358f343c5ca3653a1ecf44cef31dd285) (br 10 (k 7 11 0x16441144478b23ea04610af3e9c414e63a1cb2458a238ab4bd979a788230d4f3895a9108b18442d9e799f69e1727d22c61a08cf27cc743d861047993e4ad3f7794b4bce99396e5914474b7a2df228698443a054e85) (k 8 17 0x1e41c69e91204610cf3ce9e7d0cf5898e2455e31d561c4793cd3ec30c2248a25e49f53d22163791f5022446113e7d204b274d047989b21d0223cfa09f759e4b11446156a9c8fa3681a1e1c695c344fdde0d96e1361dbce443eaf27310e3ca7c9ea57951d677dad4e2f274bac391849b1364914e29151bc81a148727d4c897a6e5399f0d21e73256759e6879c69f618bab62cacfd27545212f2749722ca877b0619fa0693aa3bd24e9ba3e730b24ca7e821c6bf43d1f2dc87b1c3793e2ac7326d1b4ad4e4c8a72ccfaef24e4de168da3e2cc9b77b3c519d289bce9e8505bad6eb26c29cb2c30caaf2734354eb90ab6193621cab5cd3d0a58881a1c5192e539e687b0d021792ca14b92c68226ca719c644b25ca14fa092748a21c8a5510753205)))))
(br 66 (br 202 (k 6 18 0x1999ede4a7dc56d1d369332c0d349f845d3c21d2b77abe5b9e675936a70b33a5364392299071a89a6c39e9034aeda90ad227a8fde68221e1644181cf55b4ae9b75) (br 210 (k 7 16 0x10f113b1b0e69ce4c89579cdb58113946d0f61d3230f475398619744f0a46d7f39a794fabdd4aba9ebadc49ec845f94fbada447d133ac93a270343f0b5904cee2ccab2b92b2c08c271c29323bca1c3f2222e334d16747d4f436f351) (br 226 (k 6 12 0x26e95aeab6ad29090f09fbcb22accfd1b13fbcdd67a0ebbccfc8f9ca9c59e9ab690f5b67a5e6b2b48cf42d0fbab0c2ad03ac953566724ad0da6ad333) (br 234 (k 7 16 0x99dc5816359914fb8ce42e5996c4615385cdc4c5e469e6199121d3227a309336b1726a5855c4524cd3e73750ada3f4fbada438a1a21e9cec5675d58d684411c5990e2bae0519c2d345c9d23a6ea5b7825d67b4102515435104511c7529e93351) (br 194 (k 8 17 0x4cc53d77cc8c33f1d70f2aeb5a678121f8d1434de1e49ceb38d03cc89bc9f1b590ef1de87ab6a7ec67a2373dc6dc49b8afd3c5e5deafa9cc89d29930e7b7513346c99c8b02b893343d75acdb499a6f6923e2f2c1d4d4755d4f2af6d5a4a9dd50e21eb23ac69a36e311c7b5f8d323d4631cef89ce43ac6b9e91951d394dd8d2ae8d91b53e1f3d10f9ea1a9bdd49bd650e13ec32062bf875ae36a72ae93a734f332c0a7333091bcada995f93358d75172c8c6cd318e8b51d34d6a7a28c9fa0699c4d3dbc92746f8259cb770461209133bd723bdd341) (k 7 16 0x31d0f0290d428cfa49186f227aa6de72274a642f34723d4b46e7a40d1b9f93d56e5e8fa6e958ef3acf331d0f47d37b5a9cbcb2247d0f31c8797e63c0ccf3ce7257d7b3be7a5e44bf527d2f3896f5a1a896dacd3c63a6e9794e42d9e26c4cd450b87b0c18f793a6265e4e98fa6e44e06959214dd2be08f33ac67c0e7b41)))))) (k 7 13 0x4dc97d65694b44891a5bce55113e8fa1e5fa168199e799f4674e97796e3cea254616530cf3ead29698e6121e31e9e8b08f47c289f5721489bf04b23091b675d227690a7f131de699c7233cccf0c79faa71f0f39fac6aba433740ef341)))))
(br 86
(k 8 19 0xb11f2798755b9211f2909b49158d3c53d713a8a26102c4ab210c425242613a8a3410bf1849158a9cb89f2990a0adcea7c94e4509f31d032a96643d1b7c81aed185486829991a2cde61215e45918682756556e2dc79b35f22fcb731c63c85690d338923593e5da850da654647c8b734d033bc819c677be428b1cda1f2b73ccb1968b731d9a08744ddeb71668198eed1b42dcc766be50aaa9033bc5bb1c77a077111644e66f93ad943cd3e5989f3b50e6390331d564c9de10ab331c779d4993356e588d31325dacca740d2b0d3598ea7198e43ddeb72f2a0966aa979096a23281cd95694ad41c2ac4da645555f5695e40d6f4bca9a77bab3d5944ce26a5962696aabcad2665a55e67a6d18e857cc943bd412648d5b830b2a4cbbd41588b34ade676877ac4f33b4b23cc26f415c471564eab72b2b13b64315)
(br 102
(k 8 17 0x119a7ac448ae48d29a610bcd453986902b8a65411752eabf46ca361a66a08f95380ee14819f286881a8b8b7929abaaf3913a53221ec33e4f31ae7c98eb74688698eb729d723e559485715a4ba8e24ca334d544b32ea9e92131e9aa8ae4acae2a6ad2baa474a5045070a2eae5512672a8509120440ac56633d8e2bf3d44e0620485265f21370ea64b12e551868b727c81a34f917e63b2274a648a3e50d20663a64eb650a2464ba1c4e94c96950562545415c85baeab4c654146850562469724ce143a532489730d266a7c64ea35d033ccf90f331dd238a64812cc53881bcd1ab92288129c7946411461464b274a828d1c4ab350da86a6a4089f2aca322de640d1f3cd3567874cd4579e629c9a450c75b9566d0da5b95e38894679e65ba15320ca458ab851c681a568121e8ccd412c35620d29f2acb72c57325)
(br 88
(br 138 (k 6 11 0x47d3d59bcd1b42ceb08b136b3205e65648185cac43ed2a0973352d64f48116535a793217e5926ab9a0bbc554b242d274bd230ea46cad374f57321) (br 146 (k 8 16 0xa88b2d461ab48397c969605439a9b4b4aa25d21a2f365685814d56950432d02959de9aa1a4cd44da651512d2c0cd50d36ef49aaa2b49514d56932e9435a86aa29a9e4ca26a869953243d2221a2fd0265268911942a43585555693edd4c0b22a0a6a8c9353e6d24d6a22dc8fa1f356145460671c349abe6ea5a5414d4b91034d67e87dd486d477ad2985434f95371a751039a8ef2461a40df22688ccd4f92e8fa26b692d2bcd058135b51368c0aa26d1f27d537aa544869f3555374a2508179887a4e35d915f575507828116606206561ae5ba05de1b481d05695370a08b2ed023cf65a9464e99a83ce7eabd55352f2a6cf5f255) (br 170 (k 7 12 0x79264409791dc593ccf21032b25af925689c845dbbcfa552ea36a5a32ccf35ca8a6ad288336a5a8ba787996e6b9974f308484aa86d3cfa12dbcbe45e559ba8da5e6a30d4d532363855d56355d5146c5d46dbc973211d25ccd68275) (k 8 20 0x10f4dc435853e6f2c8a425e4412e4e9acad29ca5aa8d3c4e69eb4a5a6114f8694f40a427d09caa246c36f2e0b2274a64ccb0a95a064dd2b90d04172a0a4479266ea282507029c9336d5448cda4da1336d545691e84cdd46d5a49a23274a44504e9465026d1e4aa10e9db0cb71cd1ac64e92e51a29d3328e2aaa65b9395a55161a9e24682870a0d1d4f4bd0b43e9ca0a9e998c35f2ea1af7561a673b0f2cf09bb0d4fbaad3a51d21ea652d32853e33994e551604994cc99a6e4cda49697de097274d04eb350da4c91a3e50d1aeca8ceaf92e878f96556e7799e3e5e6273793bd326d0bc9e532779223d081cf4efcca6a7ca6e8693d434f94d4cf3ce9e4d5337524e77a5e9ba738d13735d237ca6b2d32a9a2fd2d2a296a6a30d3c7ca1b3310dbcb2274a64eb65))))
(br 72 (k 7 16 0x652143291a3bc8d428eb990fa8a8ca4690a3ae1442aaa2ace33adc440cb3799de3298e282929d4651759e1751561cd4619db0d05d194759a84cd2567accc336a1a3e50d4944d0c719eb3329b47d234928943ed546199e2aca7638c333d7e850795f8f9579d4639df15bc8428cac33b42cccb679e629d864f8ea559b5351481aad29ccd47992d7c9948d1f4116f95f9d51503b4cacf599a67c9866d434e299) (br 70 (k 7 14 0x2dcab15e1a8943e66a36994224719add58d0e9638565514e61aa0a6b755bb1a369d430d2b4f98e77c541ded731d0d3e56e3e5565e58674a141ae8998e69a2d33071c6dde879a6a75b8fa21d3b18cab5944527d354558613d3a54b5d66a8aa7d2140de6455dab9) (br 76 (br 58 (k 6 12 0x818d7869f21fcd726d9e26d56bf0ab28df27699ec70d346ce30fa96b2d0f7c9e667abc9b9c68f889bacccae236a6ad733dde3ac4ccef48dd689b5ccf1d685b2ce3868ef43ccb38cd32bd8eb7) (br 66 (k 8 17 0x33c40dae6392b224392f2449d3275b5431d6d353b0c3bd0b6399eab1e661869be4ed1e4f30f230b3c4389b9ea26c3bc81a94467987521f2436b2ba9a6a5a1c79187131486ba1ecf30cf374acc21d25598b33594e3bce38688a1c69f84d11435408dab300e94f3d1dc9b6b86aef31c778d7759c70d0b7a8751248c321cc2f9bc82f9143511328d390943a0748ab686a611de86927523e438cf95657552d0e53e263cacc52d0e3ca9c4bd131e5f29b1487ca1a6b11b545ae7c93e8698ea344adc3e9ae2cd86644893bd6e30c9f3b4b68cab72ac4fddc77a9c1947a1a83a1af75715a56152514ea45a6aa928d7a897550e72890e33bd6e679564e5db913a61a21a77adce927cab3b502bf) (br 62 (k 4 6 0xa0aea128b336c94228da409df15) (br 54 (k 8 17 0xeb50c259289a9356b9dce3224a72286ba2765434ef0e6c725e388f274cd4ca216c73cc9f3ae2ab726a449d2114c75b8a71a8d321e8698eb7328c729d368a925115154fb0c3bf224f52d44d59bc9133bce25478286913352c8afb4b0ed40ef26475b3d5a5419289ede59127a95a1a969c492a5a35ca8929791c67a3bcc789d94b29170a50569749ad096aa5e4b8adae90e4718a8d4a1c794f4759dee99aacc4bc6b1ae339171392a2aab) (k 8 20 0x272c333eea713a43a66a7c81c67aa8a5af94346198e5f94f5056e60546538a32bc923ccd6ea0c353cc0a724927a611e4e99add74a6515186e34749515c5391f32d328f41415b97e3a5415994f753287a4d0e27493d237a55452d1661e4af388c72bd127487a3a65b35328949ea1a9686157131d353e4efb2cb58d329145995e5589ab32c28923090f679e61e4613cd024fdf37507a545795a61b8d32871224409948a30cf30efbabe4bcacac0ad215e71224e99a994638f27c9345466a450f44b250b48d429224719a8f35e48a0d5022561c5419aaccc73bc4d986769e68132c5555))))) (k 8 18 0xf330c6d09a8d52516e6506d8ab3cd27908aa9ccf34887494c319e449a4da450cf2acd230cca4d1033c8ca26a2aed534434369da869e64a1a8b33b48928cca5d1214fa0622caf27ce335cf34cd414956e42d1b35cf340c8accc4524c6f505252bd9e242b8a1a36a2d5614655c0d0b206f3769d409fa8aaa6d4364a2b32b3bd218a84fb3cea7d077a1aa726c0df414cd25519d56e29c4991eb31d4505169287253a1a9b67828251bbcd35b9e642ce967a2d2506990a1a6f11b779a64d96e719e6a703aa2e42d6803a5920c35459a6e286a4a116693788556618cf3bc77aac79a8cba85))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x10001044000400000000000000000000000, 0x401d4009484000000000000000000000000) :=
(br 88
(br 142 (k 6 13 0x71aa2c31df4110e39a9d330a325c9177a3e578590d46d15e657191f798ef2bda6990b094229ac8ef43ef28f9e426dde8f88d0b275578590c4795fce447ddee9) (k 8 24 0xd311a3a8bf2edd2566723a6520b5329b1de5f8e336c38db155d328b96aef41cbfac8949d26d97e9b2a8d4ca48227c3cafce7130535414e68e49d674ee52a89c6ef1298ba5c38eaac8a930f1517792e4cd5187df4bf5d42a9d213339c8af2a4d752dac881184994d7520a6de5915d555ac8da591a685a9abaaba96b121a74d576529a9e45fba42ea670229c5d9a6ef2feda2b48d12e5fdb52d1688720c8b0ef94a0453a3482c315949d4e3a5360922c9551e5677a9ab523a702052208329c9172caea5865b596a42ce04ea1362d01532af08bb8e9aada5a998af4cc5554da0a664596b2721e579dec3a4827c5283d352d10796de441e9a9a96443d87493c8468b34d29aaaf052d4d5a915b610a53291))
(br 148
(k 8 18 0x859378794d4d52da7b0caececaeafa1e441a6c4c38c41a6a6b271270aa87ac69da4e792923cb0436ef2c8a646da4e71aab0214f77aaaa4a32b1b0c77abc52d5777a3e659b685c4eba21e77a2ec3187631c6af49e6a7d1554ec3beaaa4c9c4d47171abc8ccb4fba91192568bbbc96c8ccb34cdb0e33c902a6aab0f618e327c3c94b55d514093249bbc71afe26082a48811054916479266aa5e4591e65ae3938490e4498d63f94e4690a4b4fa990fa5957d6447d1ba7877b0eb229a9ab8d1f938a79864ca66e39d84b98e8baec99236931321e6aa1c46395e99a6b8e261c6c349d3b879130a6abac789bbe16079718998f8c785c4c4cd6445a673b49da6a529a34ce0bbc779b74d272792c86d9971314f44dde43d966dd36f2d4b2309)
(br 168 (br 113 (k 7 14 0x26a04a12ba9aa3a14b93d549da675d476f25e555d484aed63191e35c74a5b49790b2a16a6b29923a294110fa0cdb4550a3bac744d38982226a525e1f6eb1d565421331d154c123aa156472099bc98250ab31d2cce44b4fa30d333891a5287d07d538e502296aca1cb5a672f2d652a8d1316b51a27954cb0a35a7120443d4689a6428d134c896dabe90f1df13aec6549) (k 8 16 0x31cb71b611d3f8c260abde636cbf31ccb878d324c69cadde425191051d4d4eb1f11f798af3ccdb2fe061425acad1f77a9c898a1a7e43c3d1f3bd131c63a1952958f13096ba44c819e6699665b8d653a9493ad27d0a5196871aece4aeea47e9647e271d4c9130a37792ec374852a8692226519b6c743d433bc3a54f97a829f90f3bce995a465e5035d1df1d84c2c143395a460c654923aa6c24a789b29d0950ba5de21289a3b0b6581c58f136d884a32285d2ef81889c7de6bb)) (br 58 (k 8 21 0xc714a3e90e4d9496d5412934d247793a481848715781f48b1ce2652d6c52abe5a0e23cbbcaf31e3abb21e424a52469abe8e996aba1e68198e87c757d4b55d53ccc0a73ce346d5913ccb499a9e3ee16b21e4a591d635b596b0b598c92d14f19b8853c7642b4a8223b791f54167569566725656922739506eaa4afa1e51927313ae8ac965a114a60ab339a6b8ca0a3207952de4911656952449dd228e2677c269a29a91c257944db550519ae91996c2c749c61095098375094ba9e4bcef4c8aeba50f260e76722f30918541d7984d2519506bb1f14a0e952b12c0aeb1d3c9224d89147459b488cc7672475192455e93a9335) (br 188 (br 38 (k 6 15 0x40d138eccc99a3abb0911df095a4a194a89a0ee9a6a9290a330b0294919ba2683d356952561486177527248c7c99a3e29e3244ca72948f94f099cd7493a3f55) (br 18 (k 7 15 0xaf185094748394f3310960487a44a51231da6a828ca4244d074665a4b519aec2c5351d4c8f2a492d0991554948d343c9331d1cb8c28ce31850745cfa5694a4254260aec2646136e72489d2424a514b39466bb1f) (br 8 (k 8 15 0x13f1d15487109475462147f2eca3539f48d2b41f65acaa9a2ea89ce5615363a1758ea9aaab8eb29910a4692d09b29e72b0a9b1d267594c9245d52d5654d8e9644395a2168f9df1349c77c74fa46a849991fb6a5ab0a4247eaacaa9a099484c37192699977395854d8e9c4acb04748f226c4da0f132bc3c932c3b68993a4ef0796395f1315f1f8e85094e8e9e5493e853a3e8713659c4c96a428e9e45392549528509865290b4d4761261) (k 8 19 0x41c61bcc8ca26a491383879a071d41d0953ccc2ba8b9f4732d6261f68e45cc76195e2dcc78ea122130799aec618d331c96bbe2653453cb64e464db24f611d289d35218e82c9234d576130b2929d9324867244caf0f29cb0d0b96899a1ea3aa657a46a1c654907128c9930c793e8aabace6ba12748a65494e69a4e4aca644cd0c6952dacac2b4a731914f6392d77c4e3ae30cf96b134245790e5f9b71d9c8792bc59286929089915f39aac7c838af22ea3c4c5a98e55295094757616e9329283a9e661378ea9e9da6689a0e44e4f4d127474efa6d85494855557477cb61647489a3a7910a459424916491089a969aaa89ca671350e3a9915593a4349719094cc5de133924289d5444cdb9cc763e61)))) (k 8 15 0x16920689a8e779761e4408f248c65c7591d34121e8396e4cca553909474a51c5761de89c25498594971d34848c321639a369da468f90b41d230929692a08719023990e4d923598cd741c62ca44c1a485dd64f274d5413371976499d9820fac33c8a514747cb548d54799388fc75d21d295a3f1d2daa54ed3219597a8ea0a7636e4648d2444d0f3be16a3d351d848508b2c8c748eea4c2942ecaaa30d1dc8b52a50779f51d5da1699a3ee924474939529229905db3b5d4ce7242c599d2bba6c27422668fba5890bba0c276a61))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x10001004000400400000000000000000000, 0x40004000401d4049484040000000000000000000000) :=
(br 202
(br 118 (k 8 18 0xaccac2be5e43cc795d74c49861d66b1f43af1ad8c7cfb3c854676619e6ba23e3e9e4c27095d5081eaba790c725eba550f224aba2a9947d5c90784d2454656b0a2ea494f525511a68fcbd3fae8a8a935d2170b19256af92753ce1a39275b92349d374acf61047d0d67d8fa792f28c8a35c9c4a12453e4646b1e4bf52d135745c90575646161f67913d072567da8cbf44d874d0b9565492ac344caa2b8838ae49927ebdace1e4b98bd6571546f213359427521467122695a167926509c891731caec2d0722ef38ccb42dd6d436b2085b68c3aea1a790f261102e12869321) (br 48 (k 7 20 0x137a6ae2b6a42b09321d49989a0e8fde44b6f2a0a9b0d57429e5ba914f44d0d96a42b0a3f8929a86da42b69ab08a4246f2490e1c689d986790a6ba24e708f38d1d61b492c2a0a0e8f885cad1f41e92c88ef41d49a6a5b09) (k 8 19 0x267795852b07b190a70f6bb38cbcb6b0b504aa1728487551c6845a128cc2c3c902a738d0a7513331ea217e794641e51971a8e4be675923371226a7d044ca3253d374649977d46f203dacb8d715450b46509d483c879aca3284ae379c8cb426671d45a1429473cef25057126e89892959278c9335196e151f1c6a0b225e577504bc92238c2ce3644a0e869aa8a3f750421eaea2b2791249914e5b906b9969d2a4db4acac2ccaee85ad284a8290a32119108e2288fa43d3331caa53d5b5b6e2790e2310f24d9c2490ef2fc8b2bc873c899328f484892ac8e229d728c9d6a24ad1f505334b484a82cc9d569d09615241e4eba483cb8d1f29d7284b6a75c6d743ca3290ab2a48b9505a196b1b0d)))
(br 186
(br 118 (k 8 21 0x1796445b9a71f13669cac958711e5912e6eec4871384910c74ad033c8fab94f9876d1c24dd5748d2b0251f4f21686a2a8a21e8673ccc250c9eda2da799c897adce116f6d1f57284d244e6561432b2e69289863caebb51041edabc9c6721c5515b573412b21e4a13869253da94ad915267321172142792e6b2b4a129c8c6cad21a4879a72a3c9c4fa4f17bc8b9c8d3442eba535415854f4ad37848796a6b217e95a4ea3256c725d720f2488f39bde52b9c8611c5332d) (br 150 (k 6 14 0x2725c9d42452b4ca125845cd055d1e4eb0b2bab68a16441e4ea89adaad89b49c25a7a6f799cab218efb504a71f48b5c845d5dbcb2339d0b8c42c77a163a9e6f215bbc9e5a9ac8309e672bb) (k 8 18 0x13274d04615918fce54924638d1f51e5e58c7dcecb93a6422b6bb25ee3312afc7e737925e918ceac2a4b8c77aed0b959d21d2bb42e2608479ae441284e913fa3afe9cde49dd263f512160fa4288253a3e718e2b917240c2499a083caec3a8efbcc7c1e4eabcb8eb251d7944d1f9c899695890a44942453a3f39308bb2e65f9c6a7c7d5b141718ea47c619e526506165dc4c84cac29e991e50995a2761a8c742e772bc88f924512644a3ca720223d5043ece6ba2f29bd445e5618ed05210e33cd038ece54930db42dcea26991525a15b4204713a922798fb8ede41e6f2b493284986162570ba897931a476f3395250b2f2a4c241d4e2408f2bcba5515d8685c9664e2c8b83395b5695e559272bcd4462ce21c6f275524c8a923ec41285493aaf25b579a8ae5c74d)))
(br 218
(br 142 (k 7 17 0xac81d1c4eb8d28238de40e9c0a1275acb1a46455b8ac3bd18417911441465093c932308942ce899e6f284956a21673c8ab51b6a422661e4e92854e23274a124ff3a758f9c6426a255038ef218ab429105192e4959d7513c9d24c89a48896b3a5) (br 134 (k 6 10 0x53ae541127a8ba4995a44ad27a89db594643a4bbbca82488c2464915450ad8d342e56946499172508c24cc4c53932e9a8a43a5) (br 166 (k 8 15 0xa655ca491184ed074489342a23acacf2425323092270894265594a43a24eef4aea23d0a8ca4f224951ac9518c8914c83ee167529ce35c90f4a6128508c89a30a53132fd593a732173132568cafce9566a2d89544fe524a5193a6564fd0ba18713a55199a835d1da53976499193a676af8e329c74aed0f5b9298b820b22ed10ea7232bb232e322751484e914274b1b293d884ad28ca42ed094849845d9c75132329618b9665694251938c253a471d4438a32749c250ca53e1d25861275684c8a42ed1d2958b9266261d633511424cca617a5) (k 7 16 0x4849f9433a84a26897a2699a3f79584ace6448ef295ac3092e497a271913ee9a8883a5f7923eb95a4e9908a107920577793a519025154f29f2fe5c57f51ef22f2a189951706568c9d4a3e36535d252b0a823b4752321d2bb232a7256e347eb2d0d445fd2b43e9e44ce12f23d179978f64f9d68e4bc3a9c579464e99f870a2747c6ca43b572b4a1274d06bb85))))
(br 226
(br 142 (k 5 10 0x128aad0a9ba51795b51f9cad28494d52d3296ac261) (br 134 (k 5 11 0x4656d3b58d58559051ece8fa27791da6193ec6db67207f1e71a42986922324c972eda6e952d) (br 150 (k 7 14 0x10931b3931ad4983686c25d95999a32859d43891359d395752f28571c28a6e15391a5286db715778259ca398dd2db539107b6dc4a7d67220b8904524cdb559d49432dab8e14491c4998cca41c3859497284a322450926445d3e95ae6c246509586e2147c4ae561265291c289a9f19aea72ed) (br 182 (k 6 11 0x1e4995e54b485a111ba382aa04611e69247d0b38e763839b5e58930e73290b3a429dd76525c9676447b2cec8a7cc348672b0a92ed09c973a57683c88a32a73a594af34d) (br 118 (k 6 13 0x1797042e63e95ce455dc2a7a27195845f97163569b3a26464b9104a359ec243d171a657afd13c8d34aeb52b0c849fa662baccb632931aaede5816469ab8ac2b488cd769385) (br 194 (k 7 18 0x3a529184ac8e28c8859c4e12327942499948c285055524188f224ba4017051915ae1055408e13c8faa1264710d347ce247d424cce6521494e652e128e99a168f93946e531303eca4e248942eb03ca865309266b93a8525c24bc9975a132930d74899d226729256a1a268fce6ba5e4756b4d8d9d9142e844e50b4a49493f4d708299564e51347ebb291349497275252858f25ca14e38d) (k 8 20 0xc8a33696045d89953a161495b9d279071d3d2b3c882e0a33710b73cae2a12f2991c495a3f399491f29c909e5592e5092f229e95a3e490c4e229f793c94329179248f284973492525cc64ea2132f2fd1f5240cf398f93994a437930ac35d724644c294a3247d21272909d28fca561aee84123492e49a114795265215a509c24c9844a50b3c9d4cea444a4a4489c23c973497045cd850a4cd6f47d0b4a49ca53793a49d90fac86184ac74925e90d86bb8d)))))))
(br 234
(br 194 (k 8 18 0x89d45412f2d08b9c49d24ac8d8e987d1d33179b3a5e74cfe522e5235a4d0e467244d818c895104e9a0d744e541bc87946509d088cc2d3303ccfa792844ae32329caeea253c245c65dce453ae29ca5648a6485ae25066709309472ec5dd45790e14668f5d1278993250a6e83ce489a137194929233512bb795c54176cb4122a14644a2090b3b4a71294ae165da6643ddaa33c870a9e424d63e96646d194ad394a6ce79096a2e79266f248a3225232415f87b42c9cddd29176186164665215a5cd0c569726b1f4fb769e420c7d2b4f24c922251da48a525c906264ad272da89a4f2974d34c6893b63794e5816f5615a45ca723ed45416352d3a824883512f22e47da89e4a117691129395a4993094176c34585815c539172408c248a73415a4eb1d) (k 8 18 0xc1986550ab5144c2aca52132247d2fbc979d0939765895e4e91d36d25e91a6761a88a7b16b6d463211f41cf379079bce85692e4e99090f28e9cde45093371704e92d2b8b8274cac484a144e7274db51994d740f2488a672a8932850f24c92247d234ed792e4992568fa5e89ce4e90f2dcb12b497274c84486da74933bcca6ba2650b8d1674dd13bca32286bba1289897b8d332ee9f7927253cfb44ef2ed143bcf049cca519ae8a7a6e8cde6a25e5390f24c9728cd444f913465910657690ca6da0f385a9f79684a7133bca32bb172e31724cd46c32d1514a6d253ee2154c6c4cb4b1a576a285d9ce9ce90b5dc959728c98d5de2674d445456784a42b4986c217e1538c8954689a42ed18529b6d34634f2389024ca9a4e5515854d2f2c6da499308b6aa3392e56926519484c0d35db0d25ab68464f24c894750f261426a31d))
(br 210
(br 142 (k 8 20 0x41145091264c97671284388827919410d132276d4b4f23888a849540aa4fe3e796442127dc7cbbc290359d3f99881ccd272e5c7591334e4aa71dc569bcb1a908bcd650b968293a50b6759146509a6879464b9426a27521229c413a8a24cca74240a635926551f6832e431126f35953499a9e539790c55a1c6c347ca75c8a720a13513c9d215a18892794c9793ec4148894409221d29ca8eb4a1779544aa1293453539518a7d465e4e49989a4261) (br 134 (k 7 17 0x1790388cb793c8a73b5724c89974d449b97e3b5a95c9d24c86453e61bb672264c36d272979d36958412a72b0c642844d9c9d25cc841e4a1128c29084d176489871b4917930b425c5395a4768e2b92645dba6a28cac3851392e513265da2fca344c253a6a34d1729c93227279264c32d) (br 150 (k 8 16 0x1d679a9c0f2ad44ef2ac9e624a32146792844ae3113bca5615a8990779265728cc2c2ba552545d3caec8c8794e519384b9285a1538bcd653946576353616441e5194fa723ef1214e7d9e51997de4bca33a171884d84b09728cde61629d0b2eea2751c63cd3785a8e2eedaa8848c2ca74c89242ca76142570ba1abaa9a9f61536122bad4adabcb8d519c98444c9dd3eba26ea7de6b21e4816a56164430a8612215a95c4914c843b1c11c8f83a4ea31424ca5d7212f83a6f799c85d8f25c90248af247a8659b8d0b2268da16d322ef38cbb44e6dabc85dac779645a90e329d4259ce69e1713ca12bb1d43896d3ca7ca9ce66e1776d545634e6861d49f20cbb1e5712663329) (br 166 (k 8 15 0x226909d2c8ccc8cb23470a3a9cea1e4e95d8912127497275859595a5390949971e3453913425762c749684d0c249985851a6513719845f85ccaeb2b39d23a6da3a6c228f2b4cd3749d23a184c9d30b2ece38989921f5d8cd445dd6d8bb228c9271194fa77772569ca767b645832125cc2d0e4ad0728647c9d464ac2e65642e326b0e6a788ec8d0c8f2cd7e12756922ac90a9918685a0e71c64b94262690bb457485388c2848fb3c921509d2226aca42ae9c4a13a4ab9de87a879109facd271a4ad2144d370a114f65c12436d6467329) (br 174 (br 148 (k 7 12 0x95ced51316e0af3472771f0ca6752f1fcf349079c28a11f689e7424c7ce2e08388653c94247d3c9da7f1fbc8a11e6928c9d4b6932748e94bf821de790673c98481266f21e4998cdc41a6a12ce5683ada44d6d41c8fa78715b63e1a71347ef339) (k 8 16 0x23f790c6924e91550228972124cb492725ca3669c851917238b2212f8fe26f25e4792b28fa1709312b9a483854fbc9e5c15256114eb990a327529231339bc84bef28fce4f247c5d9b97463f49849325e5b92f3895a43ae3f399098429e5e99a3e4be9225e77a3f79104c69c6b2292792843c986719c8ace1447ddf791de3cd24d6d861247c45b8ca75c8569de419e687b8c57a9cbcc2d320ea24d6485d3c5dc4e32266791c5d3511d29dac251c27f231f7055109f8fde67223f395a43a87553ae56d3a643a10d353e669f91f5b48fa56b97045ce448fde45b5c2a7c667227e978a187cad190bf2be5f13a88bcb72c4a727958642ed)) (k 6 11 0x4ad0f0f24ca9e14279266563ce3289d456116e564a35c5033d8bc9e5192e4914f987390f2509321335944d0a1e461204ab290959e6b29cac321))))))
(br 142 (k 7 18 0x534c692238ce56926509109acad21567214e79465814245c8e3395c569585413a5594289c9e509216b91c51996822d393c902508624890a1d0c271c69d4a6b02466e2b0a82308e92a8bf96e841024887471c6b42128aa4d) (br 150 (k 8 17 0x1475445ba82ed29d29132488b3c2c932eced3c9072dcc717671bbf76253073bf9223224ca476ae48215e613b75a0c294c2ce34cc4251983a4eedcfa8c53c614a45c652ef51e443bcf39392975894e245584b22952f24ca729490b3b64e3b517708b9265334a4eda7933848e348afc53ceb5857150485ae299c24992b69bce519bc9073ed192324cd85417683be9e7da335d5c543948a789294932ef4dd19a8cbc24c75186164e5192e461719330e3794e51954576155c90642b4e2c8a32793843a8715d9044e5c638ec6490715d95a610b71c57656a0499948848c25c933615e44897679a575d20f7125f51505db13) (br 134 (k 6 17 0xe240a8222d44610e21395855954431144f25c9d3793a951104512444ad08c254499505da852d2b69a95a539264e9a888faf276d46b2b08993a6838d) (br 166 (k 8 18 0x5220956424492849922ca438a1250bb420b225fa26610532ec8dbb4f21d2b228c624d24494a325c899a731353d09384f24e549467222b494a669f2677730d390753b47938aa231246b24a5d35d0bcb22a4e342918d94904f225c8726492268ed288546b279104e91354208224a32793a8a10672ecfae15b4c22124cbb4bb38d1948894a89294e63238ced1d281102439d299284948bc9acfb285da3a5769c9e47684cbb64e9118477a56899d351c68f43c882c883ecf289b3329546b25f929749542444a4a5192e4821d533146ed29cf2d69394fd33c8824c613e88e30c9935966792528c972417243b4f2e488367212a8eb5915f8c6c2d292324ca12ed0fa47b8e264a57913238bb5516b47191976b0c8c8fb2ccf248a7eb285) (k 8 20 0x5cd45695851937a0f6b3495045a51b94ac226503a887938559a4a82852b2a0a920eb191c6b9424c1d25392125ca72a4e34466b284e05611724ca3244eb39970495a3e4febf8917284d06a214752647510636b38766cc6d7ea32f28654693332b270c6539bc9334fc8ca1270d242a72f89a564ad1963599ac92b44f1351505da10f99a368fce541d0863ac6a15e4389428c91f3ed19879138dd1c8987554e333328e8f92f509321d4e28ccfc408e197ab2508f34913212371c4cc323eeb0f2d3388eb47d43399485dcad2f4cc7783d75ca5d35d)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x10001004000400004000000000000000000, 0x40004000401d4049484040400000000000000000000) :=
(br 194
(br 142 (k 8 18 0x1c647d09baa83395b4e918e93a664c88999675c7c4594ea0932129431e8aae34ccbaaee73795844257685a66137bcce45971cb4a0ae24cd47132e3b0ed41792ad64994643bcaa8cce561de8fb264e958539ba8bf96ac431c257485d94189a3f752c672b8a324e509466d2b08bb38c5e4e91c63e71dd4baac4426f2d49d22c98258896b214ee342d33465093a5415c4718eb5068e58ce65a75181b6ae28c8778fe4ca128cc7c464f23cd32a70a3a9f799c939b6ab24cf32c0a36e30759e6f28ca130b4293f13f0e6a79230fbcae2c89e51b236ad8a9ad757bcb02a0c24384ef5e54e458a331d3240d1f84ce6eb3d) (br 150 (k 8 15 0xaf2c429c63ca4612c55e5517b55cc7b683896255c0a1c184812aa6c77877c64e9265294e626163193a4994d9f41f5716a4a1c6626125194d9044f4ed2c6322c6729107d608ed5794742ced51995ab98e31caa2096d464793b523272529c88158a7a16299ba4b6ae2d4ca438a64b6b53393e824e591c4a194b12544b174db474ea47dab6899e6b89d3952a9515c5a9208bcce53d4ccb13b522eb1373aa664cef22c275137b0de6160fb5b9362bf7977aec97a82afa9c5da569fa6f0b9e845d76b1db4a7ab6a9ce44be9e9ea7e85d7454e73719482c9235d27b791224cd85415c5db09) (br 158 (br 112 (k 7 16 0x4fd513c983591854914f394a4b1a7256c242b259425811d461769c691464948eb256a8b1d4e29d29465164a5f62568b106c724612550959e6594e4413c982468ad308594888b55c84b1caba44aa0d2fe489e695a36948a79ca928c875a9ced3ccfb2c92f46c839df2b4e6135d27e9baae79a92525b15c5918faa28d88fa9c8b9c89f2451b4e61375) (br 117 (k 8 14 0x1512ae55810710c4c10b73c98225095bb5333f8af38a44b20bf41e66234b7539f6592a879124917258142d645463e10b2aaa35dcab5226eb248d24b5a9e9982accc5098214d7485acb523bd23391a1ae9a513f2cd76b20aaaed667243d3927359d4885c0ca46a49234a490c41d3a90a13e5b8ea9ce9485273753c95123694adc97a3699a530b2c8b74bd0b25e8590a793088fc3cadb52baaecad4ad020aa7f42c2aadc5bdd54226cbcbb52309) (k 8 15 0x7954e9ea0962af2937503ee936d4655e552ba42e542be525b4b1a49046384a26491a5e94a724e6275d5786f22c1e49cac471a7abcaa2bd0b590e2589294e6264ca1c56626a4816627594e68677a329111394a928c9329b0fe5d879264e646d512655e3bd220d64fc2c7f3bc55d8212a1c4bcf24cabc189824ca6c4d9da91ae84ce948596e792448596e5916e4da041a36ca11cc811e4148a22089250d029b13e559de4da44aa3ed033bd0753d131df37292914e485aa25b9de57a7248c7cc1aee85ad71b506ea24ca73bc77c2d0341c49bed0b09))) (k 8 16 0x2122b32b4653312d44998dba8ad3291c2acd254112ba4a837513f4bea25656d9c91b4e53f4bd81948e33b451cc797a569fa67510b1205d22c4614cd0499ca4588c4ca5192c6da17b31d3338ca4251d4b1acce468672a0a46264bced17f58d0f978a9d0e567469223ec70b2acb2b0f9fd444af42a89db412f23bc99a8ce450af21dea15e67e9cca6122664da16b10fa75424ed14e76a666556da48accbd33748832b32b1f532287234ac9984d4487a6623f3f2573316e4dd26b2545330e259d645b8c258a1659208fa2b3470833fc09635e450af33f84ca416529546da0e20f54259983290942c93250ac475ac9a1488a196ea1142c8a649184ce5d628f796253f46d2b257092f34929319083c3d2b2b67e16783a9e8cc3d1ba3aa2184a1464c1a4ca4232e3bcaa20c23c8aa31cb2715e4a194ce5c35d))))
(br 148
(k 0 0 0x0)
(br 210
(br 186 (br 116 (k 3 4 0x27e90d752d) (br 76 (k 4 8 0x1395752d4f5131e49e9db091da7196359) (br 132 (k 7 16 0x23e9196195ae3512f2386a33910343d072848f3bcfb9792f2dcbf43d3785850cbd0b4990f51d3953c8797f3753875d1cc8cac75b32a4af651d8cb1dbc5d91f0f21f510fe911d683a1e6da27398f879384a18dcf44deda2f2b0aa32f41d0f4dd1b10f54cdbbcc7e7aac9796a59118672ed02cd76ef0c15dadc9b9e8bb30859a6cb749dda1036467a95d1e172d) (k 8 18 0x25e95d7444ef32d2ba576a2165139e8c22c49b185da184ed149794f451e4e4dbb493ac52214f3d1db5d708ed2c6b3390ed38672a8da45b4e1a88609422d76d538de7d96b20bacaf2447da36e19e89c92220ac43868eb89769cd461b4911f4dca7cfc48d8d5740c9faae48cbe7a869214feba93875a76a7b02579233d57475922578c36d968ae8eb4725ebba89514f5131791c4a19eb3a3b6bae109f28c71768ea919c939c49795b43aadb2d586b20a722cfb1067aeb49d592469279)))) (br 134 (k 2 2 0x4b4ed) (br 150 (k 7 16 0xef9eaa2b8a265549caf24427ca79e893a7dda27ea21512ccf591d693d16e4da4eed17153ef3516465e3cd276456359057954919eaa227c911d4a74bcb15b591ac9511d75249091bce242c55e5447530499ac62638d5193c6458a643bd5fa38bc9433d646b2b88c8b72d0b333dae947566db09212e9) (br 66 (k 5 10 0x1b7514843bdd657a320f2eb2be921c4811d6791eeb24887930491849333d) (k 8 22 0x2124ed09a49c2acd4519485a10bb29caf2a899954a74f8bb29c624896240c89ccd2113329d3e3875a97d6448551585d627d5eae88248e64f21d6ae95e20922792484cc8b8596e4daa2b0bac4dd644113691122af0aa30922e10b0c2c732a92279a485debb1f10336ebe2455d7796e4daec43d3397aee4fa9c48942645b95dda166561ae850a1f5da897b58d33bcc2e1222d3329e32425333d15e564b24ac4be7e819de90de44895f99123493c8a78c8e9464e1686bb7d3229d93f40c0aae13c8aeb849b488f6544b72496359122409074bd1b47ebb09227192667a90bb4a89622165898230bac41244af1229da26ae9e43ac87244af2c92b51cf258d6489c64e121ea8ac643e8e9ba668dc24999e8b0cf5514ecaeac2b48792c6b22061255485db6d)))))
(br 218
(br 186 (k 7 15 0x508e2b09132ff1fbc92b74d4428cc774a1247ce326e9fde6b227e44cfb3cde5a91f789055ddf3b5053fbca64a0a5709a8c74ceac285abab69d258c842c89193b93a6f79a89d216274d44614cad290c343a8e9424c48e2755d9622c6162b2ae8c2792c5c72d04deb2a39f7794ad6196ad2a0bb4475a9a8b32a085916e79184e1c88b3b08a89c35d59d0350814e76abc732cac250c25333d) (k 8 16 0x2fd1353cf3794252b466a2b0a431d1992da3eba474d86a23a499588eac89da1d6550c4e1244578f670922790f2290b248936490a0d1d7f43e5e6463e2448195c24999e89b24459b863290d744c9d29581f5c699d650b08351574ea0aa8e923193a49958899a3ae926509308af21ceb26c9116e77ada85c2420c64999e84da4e8cb124654797963592324cd75db2d00e2592649196d6561485daa8afa282a8ab2c8ac3091e5192667a85))
(br 226
(k 8 21 0x3cd241e6921374958a32d0d748fa56385392c479a4ac21098fde4385da58d26ba2da48d24793a642acdd44cd19cc8925856d84959097bac97abe93b16e57168561292859e4ace6497ac2dcb32d0ab30926470a2719ae8af15eae9e64223399264b1966ccd64912dab0c25214283048185882eb16eaf2448db843af2a488b6bacaf24491b8470a1e48cbef2792939929e4d89b3bd22899a14bc53ea5c339035aeef2479427d95d524630b248aecbba0e8f4e63e47d374e62654d774ed478d8b347c81584a195c24164a15861299bacf41da3ad62244f3493a4991623b42c8c224ac6da3b4b148ce49cd66eb0d071d3cbb47c2c932b1426725e4fb47eb201e57753848b7d3c8fc267290dd477a1221690bec8b4fc3995ea715340ec6abc26ea4fc40d53bac25332c8a9a9c8b426725d533790489437584a664cd85195667b1d)
(br 186
(br 118 (k 8 20 0x3ad62555647d2bc752a2969c231ca110a598c250b84afa48af246d2590557593635227ce2bcc9c9b4884fdb53d709592932726d633902eca38596e3abacaf60490a4697b848795e919ea4e0fb2f49ea20e65792395605271f65a5e47d2449eb84489c25b9c5919c8912852d1222caa379ac8b7246978830b4ec3aedb2724e3aae3591f6927912b49d2347d1b44d9611ec72fc79384a1818488f250cac9cc7d136d93d5452d11b4ae7a969e44dab296a1691285d709139b684a3c92d4e6122bc714b4fa99) (br 158 (k 8 19 0xb7539f6eb24453b84216553ec41759221f64b5211cd4e45bad3b6047507353a9f1d0fb1e6a78e8fb22ca72aabc4749f3cd4e7d8f345b847d91691bc9e42164d96ea71d5a93ec417595e2169b3ad220aa3ed4f8e8fb579237905be54757591f65475475811ccafbca9cf2490e15b5c65891d1369138516372eb26c50982343793c8ef26c531d1423af52dcb854f391b675a0e2f2b1966eb26e59abc8708f77a4448a6d763ec8f20439a6ea12cc6d89b96679205de83c7d262355115e43902ef2dc7da6ce1538494ad491d51d2f2d8b32a0a9214a046094439a92a0b322a8758e76d1558259182610c18e8ea4193ee11665ed5359d6152475759962fccb709e42ed41779964b4671fceb63a1e5fa461709024dde4f96e79abc5198e9b06124d8e873063a18e659e64dc748ec4e721fcb0a9c2c936b0c2e1299) (br 150 (k 6 11 0x75141a3a724341c4eab696f5b26ef2bb109bc9330b1374347911d3c986f223a23a713ace4b2acb8c9393671a16b1) (br 134 (k 7 18 0x1270ef2ed1731ce246b52476da2a9233958471a165d88113f4e52b7595e709e54e308e3030d1cab2ca9cde7485d94e79524e9459497d84ec4994f398e9d2115649cab27d4cd4423a48d65493c8bc9e6a228559246725e57166569525392c9d27508e9c42d1548e8ea5da45519c932b0e845247dd44b20fa8e922599c9d21510c4618eabcc11f532b1) (k 8 17 0x212489c3390e3ce959624e24add25b5093a7822bceb2730938692b0d4447d919cac21c58914369071cece49cb3b09095c1139309f689ea561a8c749c8aca1f2f4ed3925ebfa731fa88e99091f38c53d5b7197656e2638e3f3958485a7e5d93f54cef8f94f33ebd9d6e32830b2ee264ed417dd463b79292b0870d2489a46a4a3f39486f25844e5415849b5daa21dd4f2fe3e50616061579656114e7dac27971de63a0a788b47c931d389423c8a77055d70847e3a4948b52c8ce423b476a672b0a82a8c24e9d09d442c9126e92154b696559246724ed417487d4c9374ad413ec8fce440ceb3ccfb57916993a63ab1)))))
(br 66 (k 8 20 0xef44cfbbcb12b4a12e0b528cd452108ede519a8cb442ce396a42b4ac2a48bcb52b4a128cc76a36d5f4a893fcc812153954715b52d3bd8175de429ef2af3c8991554f4cc4da9e32242248feeb21c8126e9212479ac94920875c7c6d8e64fa9c60a82a8ac24cc2e1209f3fac3095651938d233d079a490b1ec9fa88759e48ca44994267a0827958569564e11c49190949585590eb3c9233d266fa2f2209e4914243cd64995465aed) (br 30 (k 6 13 0x1794252b585d5089a56b0d477a611d40b299deac5211191249958b52466a2a0b232d04cd665aa4c342644cac65a1328ccb509a8db44249956519a8919265635d) (br 150 (k 8 16 0xa125caf9e9da589543b4a31f527389623124e58a44979de7da6e186da4883bdd65509f4bcaaaf2467a12f7595e48cf448ae2c8bb475ac9e47696214f3d0fa48891acbb4753c924bc9db8912f0feb15787d1e53d10251bb499ac6265b64e8ec642be7a769623e95a8ea643a861bc83ecb37796e4daecafa9c52d57bcabaa0c2e7a5e58960571575db0915a9585dd05894cd5d17699d44c22b379544ea41d62e9) (br 222 (k 6 16 0x898c3514def279464ac8ea8484be9eada563eba509585c1a8a421e475a1270d4442d51248b2b1a4858d25a1c8a335d1db0d) (k 8 25 0x998fb97bad3b2bc9138457c858110f51d5752d33bcb02b09230914f192a2c0889cf6322be42c4a12b4bb4674a1acb128493b4cd6d74909e08adb087d936c1385093a479a49ad29d9b4bd4108da5ec10aa40a85597589b4895e70d2470862488af244e1a4ee41fd595792270a1679159759360b27189e644090b2dcef384b21fce148c244bdc289c6489a7684a667a524713a5615b5410a1384b0a461224509248f24ccf4c2091143513867b095a470c64ea1614bd1b47e7b0915195a2e8f870aa33d6765f59625690c250909204af248f34908f2cdc289c6521768059c8ac248c2e7a4ad61a0c2569484a0a42e9d0951216a893657d244b9168995ea0ba489c649958d743a581485622c3099ec750d)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x10001004000400000000000000000000000, 0x40004000401d4049484040404000000000000000000) :=
(br 186
(br 50
(br 58 (k 7 13 0x1c6c115e69828d170b15e45a4c7d94d0911f1acfb518f3578a363a9cf242c534247ab9045b8d0b234a75c8e3609f421c7d1830953841424719f5464da0412692748a71513bd4ea0ce4793a63a184e934cc13e84391a3f9247934d72b1) (k 8 16 0x9390d41d695852f4854985a9c42499292794fd4e61061859fc309694bd6148549136849c26185a4c38af22172b44e3aa4870a9c7f24e1b511328483cbad3909f96f794ca731d0593ccebb391d3acd659ae4b686b2cd72411b6c08f247c254e26c21d4eb9304713f875a125991e7dbbc9b2dc246a72cc8b5c8b9a49d231d321ce1214e399e53f0b49cf45e63a2661aa4871242b4838c76724e69a1e481164c12e65b7952472226e1272a89e489aa2991c23cd24c223b790791c63b390f240d2429c5330cb2358b759ae42cd72899067ae3139bcb42a08a9a7f79704bc9c23090238ea6a24ed1325eb8a723f9d31d10420cbf34ceb499823f94f0909949a5eb894e718a73fae67a23ad48ab39565a113253d461b1f))
(br 42
(br 58 (br 116 (k 6 9 0xb109b2dd02508eb58a5c539264d89b4ba142aca720e9b408f21df1d50962bb1dec4a4ea891d4363e26d1f54576c7) (br 132 (k 7 19 0x9eb1cb73acdb2f289a56b0a9218e53a0e779f72f1df391df3743c6da071d4ad1b9e8489d6ef43d17ad875a1e77a373d4754da8aec8ea5a5e549a68b39f6ef31c47c3e7b0b2a2a4a8227cb9172ab1b65da84a79e9a90db9ead29cab37927ab8ad3918ec7c4d8a72ad0206b1f53e6d9577910561488639b6792ac9b24572ed) (br 92 (k 7 15 0x1ecf31c4b7127234794b5c6a8a7a5453d4363e22c9b23d3d4b5621f4a722c8f26ddaaf14e4996e4d8e33ed1f57a144da4e858fe7791e47d2742cef6d8e324d1f42c8b5fa44759366d8a11ac8b719f64363e1d69391ea73ee1627c8b23c47a9c4da45dac70fb22ca1ae88b71a7a3ec8b58a16d3) (k 8 18 0x3069e9ba56e356c2065aa0aec8eabb1f14d5dd445451f5751dbc979d4941ceac4ed15d2c5c9544ed14248cf50d0e5d627a3ea9ab10bb43536478fa910e55e27aa72dc9f21aa1708e342ced14248c364f4908b544fa21c6b5d9da08b1f6f2e36a54951cae88b8ec7d3d3b5223522929e5daba8b9da3e90a712ddc2539623048d23aacac424c9f5444f5790a7684f5d9c48ba84b20bb8eab269a842f27d51d49a7a2e5e51d8fa7a38553135da91304733933a58b0a8bac276814869a7d0b4892e269628f1624f9accb08d5788ecb440d831fe3b3d7593d435215655d5842970a9c565d6075c240a0c48a4e7096229e3aa1bc82fce38e9db791044fef2a8e143b6f220cb4bcd75c1647124b4ed179538c214e479077945c745f962269429156672564b129c8d10258942aca1adebac869db2721693a469279)))) (k 8 17 0xb9468f260874a7eb9144814d88327c9742487a56b9204c17796f3d0449ba7697a428eac2968c314c571ac8b0c12c8f253d7284a9c38bece99ec2c1f6932127f212a79ea1b1f04f9642cd2522608f25c826cc19c8f25cb0c8b0f2c091ea73ee7a1e53dda80fa8bde522c88e45e67a7962448da447e7ab9d0b8c868c747c61a133d538a726cb78584d8fa53b22122c343d3d2dca72cce4a49e5c6610618690b8e88ea12a79e9a92268ea133d1df0d8f85593e591249e96e4f9e4b971d4411e4f88753ad2ac9646dc25822486b13e4d8a4536f29c93e59186479b70948870a12a71049b4085926ce211eaf04b23c712b9269f1d684939102599396e105c28da9cf2ed))
(br 26
(br 58 (k 8 24 0xfa29dc2812baa68e19eb1a9130423d22b1023abb21b1f3b492309f48527ae1389426094f22c1de699c29f2bc86a3aabbc94f5050dceb5250a9250549c6b8c5e5c655942d4a934729ee0872868a1526bb1f1165dcf522624506f31d58ab3391418e82bc8734cbb306f2b111e42a0471286b21024693e50b869259282458831ac5947c532843cc7b4890e4593e509f43189ab5bec7dad7a92827d9179d525c61f4fb22d62079a6d169127cb113e7d8583d9e647abc22d0a50b1d4e76ae4439b611dbcd65694e44e4dbadac35d5254d08f4094232d233d10246943515d9796d59115f3d29c9eb231d8f88113d60a84b97685d96e9b24e63aac2150260972a785c24125623885fc2d1f4087a27aa3a9d1f2dc31284b14b89b1c4b942826ceb0c54e81284b15d8a72ed8ee9) (k 8 19 0x4752152551184849d2b4ac290a924754da88e9264b730c2c8585bc2e1220cf44790d536a25448f8f8411f5093842147c70cfcc218e9918f39304c091f091d2849067aa7172a48494c9821331d3050d1286f522b6a9a8e9c253de4c109cb0ca7bc96417e89c747dbca645454d4b6f2b913247d8453421488c65caa3491c8b68e4a7524489649930891304b5a26c0a65491067ae30590a73acb309184411f5824244126d0238859584249f532ed))
(br 18
(br 58 (k 8 18 0xbca9e8b9da0ea449e94ea1564c1122c8c742f2e34f4bb1c2ed25cab0e19ed244148962609246085e6a20ed6549589425916276aa2c2b3a4b4b151d1db08a12342867a286baaca42e10b14797e38542911f60a21d1654e3590610ea75fc76f2474476f32d5c55d70591c48538c28ba5ae13b48b9da910a7bc8c31d9c8eb1f691a49e429c10712709f5823051a1b6a70759054e8d32cf227c5d9da85a3c28d1e579dc35904a6a3e76a167d4892d5254d1c33d0eb5b9b687bb4a72a2a4879244611767a76c7d430914228485848fae913d27c6e8e875a8cd331c9f858e3544b142c5b9c2859632d435f624c8f10e1ad2647abc85a44a1768468b2249063f91e79284164871fc8323cf2a30a22088f3cc921043946abc578199648f518421485198e593c846abc47a8c724f51d20a154e11e6d95e5190d69924489425d164fab9) (br 118 (k 6 12 0xa71747910916616318a369869965827d0f26125a1a6759656184a644c8b3424991488bb4c4c93f2742cb2b0a44564b6ce52d2cb221643d17461a4ac208b8427d820a32beda69d25593c92241) (br 113 (k 7 13 0x1a7390a43e9e4e10b38b9f661964c108fce5615663a992c2a4ae438451a45919c85910479a49326125aa6ed42f713bcac25253986a9b510522a3792c89230cc2151bc96752609220b348a64a73ac77b0e72a488edad8112f48ef28fc4c5e6265d23e59d3c5458b2c9661ca9cc35c853a3eb944c833d) (k 8 21 0x99052288b25c982a70995fa0e6396e1f49ca92e10824b5c36b4fd4e611215248493274986167f14985b6a42c6158485c1ef29325689831d72a71fc9386884ad30b1052ba6d442d8ce2f8e62de12a09f620d32264fb424d610447132312125d1cd4f27cae4745121e5b93f093a4c1172848d674a64fe122bf30807453165514bc8dbc96e790f3393a42dcf214c242bcf24914474a721490e84984848a23cb043ad1d3ca125b9044752b43c670c4958e5de1de594ad0f3cea225cc78591a5b8ef234b7208ef0fc5721c8d2dcf2b953cf4a7a82ac85fa9f791044c8bf4ac310f57220983a9706a2212a0a4c57a64611327f1091bc993f92614a444106e24c7f12532b91d61e57284a9e7a184acaa34f45e1b1f))))
(br 10
(br 58 (br 116 (k 5 10 0x10a0cae4a107d4091a5c90a4bc2c9ec7c1e8c2184309c4fa50aec8e8fa28d72b1) (k 8 21 0x8f4890ae32ec50b85591794ac38ef34f67425f79aec7d2217671144627d0a6de52270ab317179675223eab2c8bb414f47b8c6b0e39d6a4d4d1c35cf49ec7c4d3b522ac95d45d1f27aed185c2492c4062b1304e13e90a5087d284b18e86a6a27d2048d15e10473249d66083ab111a2490a769c4a1ac8a6d66d2595844f52224447c7da448d0467a869dae12484091a4f942e11f4b3490c13e90a0bb8fa9c6b14e7d0fa9b408859acbb3ed1f1463d8ba85a3e535da7d4891d585495454d1222e8c33d3b4a750c243f9466983edc6af1cc7f34cc76c509469da1427db8d0b47ca4a174d06b45a833d4249689b42e7aed4887d8de8496176a3e9128296ac47a2acfb4249f91e0726b23e7a0e842148b2164fb20a9c538a786c7c7d85953b8d0ab9)) (k 8 15 0x436a20e4e98ea5b0b1867d9328485ba1f090635ad1384c7c47d724da64ff3d05fa1e5bc24e926616610924351da8a3e1d2811e695ae446936164bf4fc415c9831d0b91bc267a264c2a70bcc747d5c9824c86194f792a229e5ab95a45e4bcb0ce2248b28b98339524991c8491221cae40d7134c91e7d94e591c429d731d226419e845d22609c23e8b339264c2e307d0974795659ad259584411b70948853c258226c289f43acb2b0c253227a91146e1164e2ed))
(br 58
(br 116
(k 7 13 0x2e5591729ba9d174842e50925e1628c975898e56537425215dd34a39374ac5fd05715a5618593f0c79fa9684d063f1d0ef18e9b8e8d8916b5a83234852b0399e485539f6a0c75d62360e92b31d791ca048d28612214190f345a12790db53b1d733d0e24d96e29c5d98f092dcb949e8e58a7b2d)
(br 132 (k 8 16 0xeb31a25b79616b2b491d9ca82a489ca5b7921eba23b795269abb12b064875da6ea6d448d96e6591b759b611e913045e4d647a04708c234c8d3852260a85773d0a3cb53746d2b7785cadd2d9793751d4944d234ac23e7aaecbd8e9389dbbcfb4ae1f0b2168da1e49e5649ca3adca6c5e2631d0f9b8939c2cb2bcb72ec47b1e0eed14fbc979a8979a4a822bcb90fe8727295a1ec78bc97957631f62e5de89cdcc9aee1d68110ac89e4e1c2c2e7a1a66dcf5715a53956541768a7d8cb3d5d4b0811e4b92867b515c5694e5591225cd063b1f) (br 92 (br 66 (k 6 12 0xfb06b459f6e3126559f70b08f5188ddad814fc8f248b9e554725aca9251b024f21c74d47c2ccf49cc344216c11d5e5914838cf38ea5e46abca31c8591acfb47c82a7) (br 30 (k 6 10 0x1e4917d8fb45b8d511f645a4caea827da1b1f0e2a4aa2244b17da9e29a91a0c2c4793e21e9b49d0b48942ed) (k 8 19 0x1fca30214590e479513bc71579f47195e58b4cc70ce398fe639a6208728d0418fe7b23c759063f8e34391ea35381051f4192635a8c8f08fa7b3a3fa7ca1768e331ceb235f611e2494738c4224c523cd3d47ca220a9cfb1065389f174631fd26439271fd1eed578530ed673ed1f1ac8f20c358a64191e468841d0a6478a43ccd6410295854e479624d458fb699e453a1610e47a8c719daaf216d33e8a334d62010719b65f94e871cc8f3e91a0831fc8723d46a711eed1c675becf2124469c42c4b7384922908f3c94441458af2c49b1e5a6190518f20c85220a84136ba7d1ac04249134293ed0435a2c63bedc63ed263ed715743ece5a95250d8f88f13669a2c539e8a7a2c5f8fb411a655bee1618e9b21b271b655c2dda91))) (br 60 (k 8 17 0x25ea98e51d3855123aa89c2aee159d23b6122638c531ac832fc8b29e3a1632d07349d2d53c75d65445f896bbc631fd4f1d0b0a9e3a8d5784bc5d508a732d1b3d56493c345fa7ab0c7414abb217084f92e579628f134939c28ea8426afd23790a797e71de44127f858e9da28f1d10642162579228ede44196ae21c379aeb82c8e2429ca122e7a2865a768052af21d2d1cef2c8a9c4b429539426109a14a2e3a0f68e92e4f9628f1ac4d32c8fa7a8ba8522acce4434b1758eb2350b49d2349) (br 164 (k 6 12 0x29a9ea444d8ed14e4daba8102940cf5c2ac90b47c85d7447dc22089b3d4895d3853d60875a4e8691a915892457824a048d285c21465395ee149ca13090a59) (br 44 (k 7 17 0x83d74ed1dba9384e27d1c2a8a3e76a9ac12c4852841f4857196263885284c15391f234852c4c1a0c7424ca329d024691d17c732f2a88771bc531ed1aaf0a41d1047d58827dc6a32ec518b68d204ed3892d475421c238c7f2ecfa769c47791a8e8821768d3eac46242d648ea9a76828562a8c74ed536b369) (k 8 19 0xe347e2e2684f9c44d76a44aea2e768bcd3d1723b4714f49ef2c6a3b1f3b52223e76a45c27d11349c8d4883a8e9c261304488c212271d3cfa8b94ea10c23895d474a73ea2e76e4410d535767d6a426c775dc74e14f416d464d956e3214ed388576f2e695de0b8caee750d15d2adc686d1da921ae0abad4c7c458c25dcf42ace2ed1da4b9364d4896211f34d173e9c7224908eb5286b8d4747ced2488b15b25b074dc3dbcb1a86b8c71a1b4724c5063a34ebb1f11fbca1aed1c223d1fa79db3d047bb67a86ea5220fa4da4444d27488e44894f1d384c24f5a93b55929d0a2f28fa7b4f45ca70f54229)))))))
(br 118 (k 7 14 0x164610b27925687a04990d32c8442aca727c1a1eb845b4923081c8a21ea3c9927cb32cac2910a8917a6a5b7909f69d25913c89cde5a91a791565612c3514b5322dac48a4210c58212d4847234c9228de4016a4a0a43612c221489f4304a7204b2488c120491848af1f469a3f091a7593c904068d33e8916a6b27087d244b32c89cb848f1f4f271) (br 158 (k 8 21 0xfb1221486228a645997f0921269974619f64c97b8485ca9274b0cfb07b1cd729917e5bc252611cbd8c484922209747327d4f2bc2c5f909859848f9d642e3a4749f43cb71a6839d71f8484c875267f0c39c897de4496a561136294c847e2624a64c322d72484619173903a5ac723c85224a6418d3245986b98e861ae482e30b7148421e61216e59c08848be1481edde97de4e942429579e430caf8e8b2990f24ca124da0431132491823a55e4da12610e82bcf2e93042bcb73cb0260c248220c6702d92d1997e9325dde1ec1b0cc4b15c8e5590e31c97468fe5b964990c728d0b5b4b72c8840747f2dcb22905195e1d5443c9b635a347f2c8c4338fe398d6b591e390ab234b2378967992572a7) (k 8 22 0x3c8747d23a708823eb5a476d69f9844fd3b1225ca132d137434fb44e9b1d4bd21bc9091c6d211dbccb6c23a68224e97927a6de6930b070e15919c932b0811d26d2d1cb0c149f517489822271d70ce4246724923a1864594f1d9c91d4b581b091dac9c279054d5b53e271d21a919cac221e81a7693c747da6a645b65a2271db092da6ae41868b965225cd26f225b79da92d384b692270ce4318f34903ab0a671ae303fa44a72e40fe30a650929e8e9fa9f1dbc830a64a745f1aaca421225cde692a0c7ca0a769c90b4fcb99675fa9e71c7c8597b71c4c9da82fbbc851ad287b8c7f2f2b4c2ce2049892e31dcbfbca131f273134af8242499d49692e50929ec21f6618fe30c2c4c9867da4c304fa0e9c2164395ca9cbcad24ad32a483e8e2a331d599cb8e1a2e6c2a570b089ae53230b8e9b51)))))))))
(br 118 (k 8 24 0x87b3270a1216519b4ca5612323e93657a261656170a13511c2204e1425b6212c1a9e79252e15f87966509386b3490db84d041374a6f2959e44972471585910a33c90319525c230670d26da5e499c0838b847b014c1266b21f78138591182b0d6459103193634920999082acc649948a823ad0f36e134d232c0a52848e11c309266c2bc870b034db88979f4e1a8a832d21ed8a7e968c36047126eb220632a48af34c89c64994884d96e3c90248bac9593248b6cd384cf483a6e9f97960559a6981564e1a8a830d) (br 113 (br 142 (k 7 16 0x14972a73edb10392e4a9ab636c7b22e9e792a6a3eb43acf25c8ce48a5a698967228689ab72f286ef4dd19b09ad132708969a2a73340d7b34b27606b37914d9cac21e4a38db3cce54dbce841df234dd4f3cd0329eaccbd1f9c9592e5392c74f3ee1e4bd0f47e665c5818dcf40c689b84499e6720f2148b3396a6e2968596469a6a6dab0850e7379c496b56d1f53ed21439ca6693822a6de4595a5a95853261) (k 8 15 0x1a92e4cab0253d135c9c351172a8dc470972488c3610a8af2712047dac81f6523a9c481267020e260ca4250b2bca92249843ecb224ac3517093931b49465591d5220f646aa6859d489d45734d2f230aa294df44b6a21871a182a69f5593854994db45596d6a58129e715793653d22079a8a7248b0eb227359292ace54917597923d1f898c314e4c9865914f3ad4e4593247186779ac5bacc4cef3135ccf49cb42c68d48aab6b43395854d384c224e619f5a960559386a30d)) (br 143 (k 7 11 0x9fba5a14241b63c98479a9ef22866151f1a3ace42dd4e634eb591294e559655d64a499898a7ae33f4e5338e8d31a66db04e91e499849390ab27cff09265191d5233d09112379684759cab213299c4d27386a30d) (br 133 (k 8 18 0x26e38ab49f1d553212610fb70a4f510eb5c8c284d0487a32a48ec8e2bcca549465c24c838af289ca475267023bd2758d0f84893a56b1a3284d442acbf519a6639d5734d2368ca4e95a537d17e899b64a4d62b8bf36d4e094fe46438b06b3ca494eb7424a71a4a54926494a0e4ca8f2d309d36d0d6309794a5817592915494db69e89891a5e99bac99c4c978ae3f92f4f5c92b58c779b675c3e133d077c4d4f49cbcad2e1a88a8a329694fa0ae4e13a8c30d05b92d4fd27b3a1e1e49944cc34dbcad2a080ad5c9d6899e6f34d6057162519424e95a474a13413a830cebbcadab8c3c84a1e8da7eef1793ca324cb1ca7afe7b1d) (br 148 (k 8 17 0x42455384539c3510a7208699f6c33ac8ca9c8130579266b23f9593e8593ac87bec8b0bf565d67d9b6a714e7f7086d964306737984d34579d61e4c1539c21c4c13e9328495151ca3d4c6094e9f9695327c778a4a3279264c153d34860faa730481424992b899ab54719d3935a20b223ace2a4d34c214e3ad0949d3361d35536248d3587d385092646da9ce93fdb4879f65348da1e3fdb5d63acdba7a2610f1fd86758fb53f333f4e6b20db8795995a045b9a679266133d) (k 8 19 0x59cb743ca0a929684fafe9a7516bb392d9791b5f9d29f98423279265591055e4d88d93695956ef1dedb3cd7226c6dc64b3afa87bbd860d659ae45cb03795249cd645cab2413a4bc96ec8c7441d1a5b9648e984aba568da5a81305d627e9ba0f535dd2f57cb736e133d2ce5ba1e2fcc22fcea1de95a7e81a1f1d36cfb1d34f1b7092cebeb0c96a56eb9ed6c979de8d9e6879f6154a7db47dd64ac9e6b91b67dc267b51149ccafa8ba1a9689193f071f6b731c5ba32a743cb390fa196674a0f7f3167d9d2599ec30cd31ed7f83a1e43286b391e7d9d25726e63891839ae7a27accd654f1f71349d0921289a4e6ba88c72dcbf24e8ea123ea9cc24747dc4d093ac31d7249cb775a1260a9cea31d0734cf316eeb1e67598e60a9cff33)))))))
private theorem closedC4 : ClosedState 0 238 (0x10001004000400000000000000000000000, 0x40004000401d4049484040400000000000000000000) :=
  (br 74 closedC4_1 closedC4_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_1 : ClosedState 0 238 (0x10001404001000000000000000000000000, 0x1d4009484450000000000000000000000) :=
(br 138
(k 8 20 0x10f2fc9994691a3e23e65d64bf52c61cade6698af475f69f08d225499585bc7d2371985205715261e2ba408bb2f0454491a40932a30ad65a16bf838a4c2d1f6985c95a40932a37db1c7990f4390f3eeb247c5cc3d463ccc734d7eb309ba1c7096e1164ebf1032f718e15250949da625ae126d492e527799f7172da84a3aaca82109bcab256d55254b4acd45410ca4294144889469141650a44932568270a495411915e5094a50a449324695b855575a234ad0e8624ac5784293a09234519171227f3e2bc9b5692f27175468b92eea6a0cec4ee1e7da16c34269242456489709868ea125915961a1349b88551a47d2a296a52e114987b0d1d425024bc84c7ebadb)
(br 170
(br 146 (k 7 15 0x11240e94ab95604e1264d48719122a937795046a5b689acf71369715d4625e489aeab3dc5412c8d49b4551f61ab91956051d1f5124ca8634d3b26d43546e3691274e8ea408b4a75516372a544fa4ed275d58d24f515c83ae357570d245472a3e9c329) (br 34 (k 7 20 0x5f8b4b22beabb494e509564b243d7210ea72fc87a6eb7448da30a74498da5d0da7915e7d0bf1e54e810c336c4fd757124d12ad1261fd3e5b849ae47d2125ca843d18944a52bccb70a0d34f92653a24aca12b8972a1274da2b27097284a74938faaca12708f44f87f5a5b6819545c9b6921a65bc245baa295ae44eb22e1172509e6ba524794250275) (br 26 (k 6 15 0xa736cab409b47d06d1c8fa289029d0f2ad00ed65952e509509c23e95a4e84eb8509604384b2b9ae843d64b9424849735d368a4b847d4750214eab95ca896e9f0fe708a75bc76e275) (br 18 (k 6 15 0xb91c8590eeb934a747d2b427d392122bca727dc23487f5ca647d070a4ec6d65694270aad185ac97284a849d2c8b8972a10d29927487368a12b4af1f493ae46dc244eb869275) (br 10 (k 7 14 0xdb2ac5c8bf3490e21cdb2fd12208c29d1564b8da5d1f42ba5917512ad09e8fd32449424b9695668e968b9624449732d1543db893a29c34a64a1274da1a456d647d16eb91b70913e43b8692524a18c729d6e69c242249d2b612a8b12b4e044c8b218b86ba75) (br 58 (k 8 16 0xd36a569685914253d53541282b4d442e47dbccb44482e65aa6c25d910731e5b595e5690f2ac8fa5c95496aa29d2cdc427db6538a1398991a76316e5b7586d98e8badc5549c9b9fd7216e2aa250e4e9b42ea1dacb2a3ea126547d03ab4b85122a375385725689f172ca80edd5c2891f4ad2a875a7669352ceb62c6a53591f4e113e544b2b91b7094e8691d759156b9424db490c784b2ac09534bd8150686a88c0a131722e0f6b997b6c438f24cb1d6e22f09698b4a25915e484965490c5c35d09f15a878492f28cbb2b49d15a571122c95a9f70857504fa1c26264eb4a263a81) (k 7 16 0x2dc8724ca72ac2a236e12ac9726d0daa8ad29cc34611c82cb6c2fc87a4a7d0310e6d29230e7227cc35cc34d2184a29d055a1e53a2461a26849653a8113e44926409e41fc975584f1dc9f5c55e13e5592f0d5c5724349f074d218855a24da092ab2ed025d0b9288ba10ea7409f40b2891ca923c8a21e52f0c4baad)))))))
(br 178
(br 146 (k 7 17 0x31abaae29ea34892b4939722ecada894f4695112f429137570d244682fe8e852b5c23c8baa34a127470a4f472ecad5ce640da42965c2c085250836d3e6d0b2655ca645ba86af9479399110286906b89e46d5dcb910f4c91a4090b997544f4da86e04a595aa4ef442dd5c379072a8da4169c8b52269648d28532448f25c95b1d) (br 34 (k 7 14 0x30d39a49a4619650935a2ea246d0a3438ee3d92e17512b9292a8a72879e68d06d574975c9e45994684a0410e4bae45c9653a40ab49c896a9f896956d34b02106b218da4af2a689f36e7259272c8882acaa2792929c9a44bd8da4a252d70850b5359545394363a2929ca831f41e1285) (br 26 (k 7 17 0x5053d4b4690d35d524ad1e42e41108449469914f5323c9b4574491b51a4e8c456a044e932a0c341799ca839908f82a28e6479bcab296b855116d9cb222b69be6543bc8f3c12c93d5e4da5a5791a50940828b8429d0e6d9a42942479a485b4d24bdc3495061a85) (br 18 (k 7 22 0x49d2e30aa2a6a7a96939505515c53a568f221227281a1399b6ea5910d6db672c8f049ea9a536e211f26451ccce5c2acde50a59066509acaf270a9ab4a82a8a152d134b25c8f2508855691b85041425a9165914e859b85090ee46ae5323c89eea49ee4579429426d13a2c8da568f225e2fca2e117427d5e4e94e599a42cd6d348a427dc246c247942d2416d34a144293a5d85224b8692a8a828e9730d) (br 10 (k 6 13 0x43c67224539c216814a7d726d1330d2ba36972592b4185848828eae239272e1544b2072c4c24449a4e136830c138923429cb244b855911b09a482cd2551505814761a85) (k 8 20 0x9d172ad644794f45c892273ad4f551173590b5094c9ad6453a3c9126d132798a8a64da878c4a826d4491a56e14272a892d9e9b5c2c0adaa794d23613711894e572ac8b9564f3619914f61215a3cae4449724ec24b35d028db5514e88d0b4891e4db490f3ae8da2e42fc3da49a43acd21c986594e9092342d4495a312125750f1b54e30c99a5b09599095195a8106da4abaa8a830d2b2bcad2a8883c251d54407b391e6f2c8b8732615915652d8b89ca7a27b398eaa399e08a1b6c70b1cb345f5a4dd4f41c848f2c5ac6b6c7d3db895111d9cab25091284cf4425995c67b9127ac0a5aaca83793688b995c4bac47b132753c8d24e75db43c8b35912fc5ae2368a223c9790ea734912e111f145c246c269216661d245911f41d3e5361f0909ae12b51d40820999634b2148e1175123cd24a4db581545414761a85))))))
(br 146
(br 164 (k 7 15 0xd357c5fc9c4d8a72bcaa49ea2469f40a50a3289d2053b30caf0e85456e939a6eb1024e95a949129b4ec56abc5b903a8a4e69b0caa57d513ee545ba7ea18b70b73a8c6b193655d4455d0dd6af8cab3accb0b5157e9e50e7628e87dd58553495aeb7d93ae465585674b2948924ccb7a66a5ddc5475b951b7634ef1a5f54d1b697965292e7320d28d13f3aa248b9667d0b244a16eae1) (k 8 23 0x3b2ca94351645815d53d19d6b41f6c72cc95a269bb6d03cce34c6c344fea6a3b2aa6e16a2be84dc870dac72bcb7435b65fa2751b8aea2a37165581614315d65a16f7111341cdb519e89d234cc9b50da0ae413a3e9b50d0a6a20256b53d5f4da0cae53207d36a1b51249515d493b5a89a5e9eaeab95f4b234b222a26d1f49d96846e157d4f683a929aa0a240f2088521cae4a13684e9b43a35a6d248796b4b2385022ff3f4de1a10ac69e69a206ea27e9bd46e221f51089a4f3f30a40cbd37a8b029f4c91203ab1d735196889604759c68fa0e818b389a76b90550975a5d70ab8b867a04f977ad36b0a86ae4449f683791a92268225f1da8da41033f43ef2ccb0a606e206d20e047d38481286a207d44ca1b890425b4a9b29))
(br 186 (br 42 (k 7 14 0xfb26f49644a49032b14744d6397a829c9395063e95d744fa56819474e44fa07491c3234ad710c5122ecab4091b3d4743ac7f9c8f2b4a82ac89da3f954248fa562cdb495d3517a493d27b4918811209166936dd693db88b1c9d174ac51e4e97d251d0fe2fcdb75ce49cad3518683ca9c9b2744d2ad0285) (br 26 (k 7 17 0xd4a4eb6e64e19caf2b4ab296a82a8964b4a828111f0a5090c72b49c79b6d244ca562daa8964415e47d9c8979b6691e6930d159545413333d5e4b225e69a17791c3395659d2575150450cf44c93a31ae9093853da49791f51d5a5095250275) (br 18 (k 7 18 0x9e8c8c74b6b2295d341a661adb395e509428f2509733d50732d69790858eaf3592a3690b4791093aa8440cdb9ea5693a5aa8ae4a6a5aa88f5411348b9665c9f70a5900ea34a19e8384b2048522ccdb84db446aa33d1e50b490e11e692a8a3a30c759871d1f6730d) (br 10 (k 7 14 0x14f09655591c92d70aa24f6e2591c29eab28491b490d4ad269c491a1caa2a6949545c2323398eb030d05c8e44c9121cd1c22472535437325ce15444f732a8f04a6a7aa3dc4b2075091c33da497918134a1270a248d0d24ca742ca86ba75) (br 58 (k 8 19 0xa1c2985d4a72c89796152ba6a829690b1b69fadcd39e82dd7284cf51d2f2b4a82ace144ad0385a4e6996f471424c93a6b0e979475414e431d6e699ac63a0695d1c97ea8bca128ecf52d565c2a893d109a691d9ee6551e0896a8f5923aa3ce55132284d3438672cccf6e259081c1d239f9039787daceabcbd236d90b48c91d3cfb63889ab683cb4a7ce62e2e6561b7095e539565418f909564aca849d224b9049095649ea5ae118d743ed8e5b97e8790383a6e42cd3384db8f8eb958e18ba4e49d2ba6d243990e1473d4b5c23e9415a59d6452d5463a81) (k 7 15 0xd4c754daca82bc8a0c7551b494d5a559474b6b22bccf541cc84ae9a8e9395e67b99547825e52dd692d645513333db89641b63cc7c47c9c34cac31b696d425519e91b491636064e8ba5609f70cfd274be9249cf34aea223f6d1f6721e649dd7398ec341a5095993a424e15594e424795249a81)))))) (k 8 19 0x1a944d274ccb250d6569204104a12248a40ca48f869226524a50e3c929d6909c1999636b3490d2c492b84a9244d041f54244959224b22b32745d29bc9378492bb88b718902386934d4bca8a832d097aa259acb023c912a484ad336f4b359204294a489524d2565792076d0b2312da8152443cb218e96133d0791a4996a44fcdecded2c6927cc823b3257cfc9fc3d093236325f6926f27d299944c2dd439fa0693e94024cd8d5a6da591912c88231ac884872592268296c74a8a3a16d2c913695e6830d))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_2 : ClosedState 0 238 (0x10001404000000000000000000000000000, 0x1d4009485450000000000000000000000) :=
(br 92
(br 99
(br 82 (k 8 18 0x8ea4a79151464f2250895b71a3d25691a328fa724e5419783d23e819f679518bb40d7e1c48d2246911a7096eb6a3231ba5a8951c29e4348f2449855b9c23d154a8d548b5d07091a5baab5d16e3d3c8539e44a494ab711033ecd73c875224819e72a32a790cb8a4bf0aaa87924a1d06b7a16e518d70d43a791346903a249c275236ea03a791a43ca344a42c1d063978ae21cee81846499e428d1249134575250e9c27516e61d6310c675195a6511e691e9754bd4d2eaa6c944bd6e5f95a47824ab4929a5444a1e89d9878d18db2aab5929ab3dd4664e154509c68aabaaab2f0cebf0931eaa22484a268ca70a8e920943525a51a96651c2519263d1264513451224990455d6b28d15444932bfb88c4114f2349324487d9e43117fa51289198707087033ecebae955495a50cebf4bcab0d) (br 138 (k 7 15 0x1228d132359d42449729e5e4c85bd9d4b45ca5becd7438a707e996d895aa72d19d09545466d1324688d264da3108728cdb368622a28ea82c8ab26d0743146951495410f55b990a728cda14e6d10e6de151a4511a5692b136911649996961a0a3e265092b6ab5d08727cad17e5512431448b221cd236822ead5d47b18892db21d1b49) (br 50 (k 8 19 0xbf4f5651465b8672dc3d169e4ad2349ea824f6e202dd28ba792443d05a2e932349232db29644c91a1d09295a46dc5a5c6914af899a884ef5b8db0ae227e6ba2e81a1c61b6c6b10e81912afa8c4f9465385a7910e3c8996d87951dc6ca385a1465512a2a3dc5610d77090bb8d943aecae6e64d689a3cf167a10b40eca518d7676447911f53d91466cab0b6c64561ccd644eef2d0a32cc90740ecb3dd29b48f9d647e2e30ceb2fe0e819f75d0f20d279ae8aa57439144da1b58d0daaed951a1e45556d249e8b73c8aa56879244b20a32b94e9927ab0a247936919546ba2baa3d94ada4e541e4b222a924f519525415449eaa2a49e4da0f20a9223ecdb4c8a26d122599685fc1c91cf5193eeba36d2f08ab8a66a8a927925e6d971545493c9b46da7aa6e9428c6bcbcdb36899244b32d92e140f69222a5a75) (br 58 (k 8 16 0x2922647a249238d15463692b8a82b08dbbea7a6d27b2d0ad2cb0222a1a27c87146b7264da0024c9b47a0e2a8c34451646dc685465f0343cfb45d1fae8519326d212c4d765b55139426bbb504cb6ca33686ddc4b2a697e9e8ac9e49913e4c946ac9b44522e8fd76aba512d3c92d4f55136abaa4a1a1e44927a4f6e26d0db49292b8a9b0d92e540fc93524f2869222647a4f4db40c151dcda2c2a09b65a1e4910f6439465b9326d6343d21e7da2f5d0f228cb7264db2daae1448d1e6b9f695a3e52d3f24e5bce495a468e88ea5679129234acab5114b51ea3255361a3849ca3a92c37321d68f35cfb4ac4ad4d4fea30dc29514751f49539b889b27d4f16e551244d8a385a4e55c4f5b9e4478f65b8928da484391a5b83f9ecb6269e43d91a5b8e29313e4991aa715e458e6aea64b375) (k 8 17 0x1062518dc4490a710d4725c4a6d4345393e21c8f25caf13e57894ba7924e8ca44890da2248b23c5ba5c932bca73c914a4ae21ada8899cccf43896e539664c9374b09926cce3ca7e0acbcdb369616c5514f4591b7715241a0daa4a1b4b14136a9286cbc4d93257b6c6a292b88c43889486a76c2ae2a4a7a79246ea2e2db5d45470accaea2ccf74a8d17127ba52c83d22a92deab44d92e0fd3e348e222e70a7c5ba5c27cf2a736836975221155d1645d1c491569496257160541584afd444f4e14ed176de951a5543113f492e286a36ea55)))))
(br 107 (br 134 (k 7 18 0x2ea368e11c5274cd7150551129f4992445d2828d1418987d246aa9784f9f57eca82ed56ea551272de4a4683691b515370a450539b4f2ba92225e6d53d0746d94ae8da5197648857bac7f27697a8c45aec27c8d4be4eaaa46ea2bc99a8cbb2464a751c25b8458eabb25c19644519164f9e6ba1fd3f08da8cf2772ecb3128892fcbb4bcaaa5) (br 109 (k 7 16 0x4ed5515b255944f8ea6523f1528407b5d0e8b21892a8d656d241567e87a5b719282caba752b47d1170a28259114ca1124c9940f4ca45b2856d249ba93855762a17ec2aba49916aaaf07e6195a1b54915b255d4ea1b42e9e4ad265251d4ca4ed410fb498aa8c36859ba85195b0f25f1345e4a494a724cab1c4ad554aa46d378aaec368fe3a9895e4aaaa9418a8b291) (k 8 19 0x1e665504a723e4c88b2ad277987f505157da5c49565556263cd239ea5eaf0fe93a329118643956455e64c8f6385270939c2794248a2e8521263fa945d188751c9339951922186559e64fecc296b2ba90e9ea263ad7e7b2265197e9eaea564bf28e2a132a321d4b9945cac8984994a55afd134bd7644d0f2fd2f579223685793f2333389bac89a44874bcbf4fc5c57946165228b8d693f5444a1e65ba8248cfec2116322333f8b95f95c4d491424688aa4cf499a1ea392859526eaaa8a38a84590e28932b88faa4a8d4ab3))) (br 97 (k 8 18 0xda971123e95aa311983aec1f546569763d23252571208f29d17e9396e868b8a769d2edb6274a349c439e70f2fe065989412a1e4b8fe10d755186d45a5a488541b659a1ac4adca4a1b2750d194e92f2fd2e5d8d42565917f715253e4f57d49e0637a9d2edb65454d868459b70f2ba86afc36d3a4ba1ab7aa8aac0c5553a5d922dbe2840e4b7137b0d5776a5c4aac0c9397edb5745fa0f0dd288b13e6dc3c81a1b0713a4ba1ab7ca85d92f4916e594342ca1a2ed56ea550f338cfb1e63e9f73f4f8495f649cfb070d62c8fabf43e0614993a1e9d28c916d966650939364eafca743e06458a32dc759c74d27e95a1af34f966a509f9589f29cbf6d96715) (k 8 19 0x4547b24c8a8e14654f1727c439254566e59937465252cc9bc551e4655f0f1254cd764e8bb2bca3868a39593343c9d2be2e4ad254760607741865504a74597659d5547d2723f1926e569f13a5d9463491f0ea4ad3a4bc9cee12747d2bba9d49d115651075b956d293eb8c95170d15f6557126d0b4f9e655c0dd62ac85a7c87a4f032065d8b74f87f45c5dc647c56a732743c4f8a4d555d1d699c34ea2e3550576a1d74a5550dca955574311a88a328f34cca7a774913f719284c9941955a7991555b288ba1e95d2495d762a9d075c34090aa593a95a1d42a21c9d2644ac28751a88a329491150d9283f99445b28eb8aabc4391619c439f45d4f9565382a9d4499c55a4eaedb6bf))))
(br 80
(br 101 (k 8 17 0x244308972b4f22acad2aa7f4ea6651922db1b4811772b0d24c8692b25d9e6930d156569274dd0757c0c708611d50e484eb385094e9ae4bcd724e6b81aaedb44f092a716e6da744f9c29157a5611a85c1c932dcd75d890abc47612912755613aa725c5d922d709d8fabcb759a5441e9296aa2b08ea312bca52a4a7cdb2cca4c35c2624750ea7d0eae1ca8998e92325097244bb2bd3e234ad16e55a546d9088fc85163ed3742d6715) (br 97 (br 138 (k 5 6 0x25ca590e97a7c6b8fb21f374f96d1f51d40c8456529879aeb3) (br 82 (k 6 12 0x2929f24f0316f4b1662be4e10549225290944f902459e44f87859c3cfb6bc845b92127cb36ba0f132068687e4fa532f) (br 170 (k 3 6 0x2929495ae147491) (br 34 (k 7 18 0x1495650948446d219ba8e99a865ba4e485af6d4b4226133d43453dc96f6b2c4ad284912b0a5a70c7423a96b84a4a1c84d35b64761a59d9425adbc2902b892959a0690a1bb5185aca7644a525356d5950d70827f0b594b4b2e25515a4898e84f91270e1613a52d2b086dde529524a7caca4c34b3708895a63b25) (k 8 21 0xf2e135295a0eb6af225ee11f692242b8d65493c8d32dce144a121b6979646d4342071daca7a949594a64259a92868e4435c28ea040c670d64b294a370a29a9ed25211b50d1294b5c284a3a812378a4a4814850dda8a8a5f856644bc7922509c2cf5295342b2591c91d5b54d3ca524f51b2118984ad294a046d4374a292395c45d1364756e85c846d21270a3a81ca82c949249123ca5686b851d2464a026965b68d2b23856da48f23920484acc20cf370ab244c36ca851023ca121b43ca527d29294966e14764a1c28e9491b6b284a14b3576ca35))))) (br 93 (k 8 15 0xa52b626456129d8f35794f172422961ab71432347f499560a540cbc968db13175a49435b51394a5a958b849a553d45845a941fd26952ac8aa4a29efb44d3d4a8e6b7908a54543da54a359b5c5a509aea92868a4ad26925679426ea252e11f4914278a5a5094f4aed550dda94d4f440d574a21ee11c46b8e35122699a1e8badc8ba56d342f2a1650d2446d0d79ba5686dd70a26ed727d432bc544f64f9027f0751fd5e6badc5d6122c84a36a3431c2d2a5752d4741ea9286aba434814e8da5749d4ad5479d948a0b71c4d269e5430b515f5795553d94a92e14764adb) (k 8 13 0x45c26d3f210908b28d9d48dbaaca526aa92b6c2ad069523a214f32371f12afb495b64951359a8c438a5c5d3d0a5b88da1e46daec4d3e08a5691a368eb8aa4a9f90892b84eb085acc75550794bd0a46a7c429b61a1dd3d2248fa7a9bd5449d173ba7a38509448e14755abaa1493929524852b5c28ec95b60574f92f1f1252963ea71b6af2929489192aaa21d134854a1d6874862b172429e94624325554a589b5d66d3))))
(br 78
(br 97 (k 8 16 0x11570a52db1c29f07d6d9e63cd3e42c92b6c4add62ab2b79a7c90a565264b03232449470d53c9c4dc79a1675cfd3e44d278691342d2724f3f6d87159856a72db22685a7e5eb710d699662ab136d92124f0b7194332c929496655995a3286c9d0b1b72f7593914a32cac75947552b444af256c96062273f4850d24b032cd4779afc1472b3ece33cd3e1031526f952eaa5494ae9b48b909371f76509dae349385514a66f1522a1123cd24815c51b9bd552b0fa34c95b612e53a04915999514aa6a5e95abb750a593d9495a5f5525e90beca8c96070f12e2122fd2f44e7e8122a929b495d744a5d6999f638657494f9492052d29a799c2650ca1ae54552da9388fa8a940aa3cd246d53e4e5246d4d95944dc355093a24591e48da4aa325818e121d5910344afc295252157544a8e1b07) (br 101 (br 89 (k 4 6 0x2aa8ab850914e56a325bc7caf) (k 8 24 0x40c3ac822a8eb84899595c29f2bab88f324e9f054250d4a6ed5a511455655554961aa4848cbc2665e8dd55254dc51923278189f40ce190886a93274fd371c69ba4e56a9f1f6d8385193c8b2464d244a7c449221fd3edb4aabc849c24c848c9db621c7b3cd2111b93a3edb1c29557a9c439c28488ca44892655e465292249922ae126d095384ba662567ea4a7caaaca4aa4b031c24cc360eab119525094fa568695ebb028d3234a52751943c91294c94953e85593f2763486da492a2b2143a764d8aaa54655944f9166dc56122655e27e1a43a8d24c98c711564e5251f19515595254850d69a329f75afc579e659495555494652575a162367db850913e6d0d238a723393e799fc47c551d51570a263993692ccdb61e4952ca65154aa9e63c8e28cb8432a65258692d1e6859d67dc541e4594add42b49f44c9642b7)) (br 95 (br 117 (k 8 20 0x2dc114aa114fa11485a327d56419024f2848412527d424429f13e4ab2a169d4113274661a1195190a9f95821cf344a7d29908f327e0684966a514aab0ab6d92a45966510451f5091e4214f8ea0b509212895b84fa15565914a3a9566111e4289f3cc9b43d6e27d4a10a0e91e5bd2521255193c9a427de6129b68d22aa129f25284aaca5428f32ac2b9a69f5196d465954255a8103add515555254f8db40d215588ccfcdb495215b879cacb31e43cc854a71065454a5ae95342c3eaba9f22a59b88a521502594a55552b4653347c34c961a99) (k 7 15 0x2ac81a1e838b342de6a514a46481b4d322aca544abc4ce2e9091714a39a7c8726443adda6242d3858d381a0e12b3fcfd4b27e86a42bb2bca3798486b23e9e4611a4815a44964299a252915e99a65b713087295c6256db89a1e09971916419568726ca585895a94ab13244d5adb81a0e29286d5c524a5ab8953315b2113e5ba8da7270aaa54a54565627e2e04ace5418fa27650e24cd55156d8db81a0f09)) (k 7 15 0x899138ba7c8f091574a34cabc51a9c2953e4bd616d92712d7095e9388f75a7c594e51212779b84a513eeb5386dbac2653eaf071266aae14855a29566b712f2bc878b85995e79c5d3e5391e44d6e22ae12b52b34c75a9c699c2af27c4bd4329dd64395e84a7e9b91570adc5992e454959ba4b0f6da0ebb))))
(br 76
(br 82 (k 8 18 0x2ba97c3497c5c0d6f2ae8a726c718690214e810c50d978d72066bacc9b518b31c489079ae90a6bc350e1847b1a50b4bd85594a39479cae64092ba8a3375216819ae139aaa52715848946451308935d2e6a39023c8b724a332d4ab1c1e6310629309e2514461388b6859661f46b2ce064741e6ea1ea5a810ce3c874b68eb35d1f466ea35e5a953224a8a30e8f35d6395d4fe1a06786b1c81428b345cc70fe93c0d5e40c1e4674fd0263c352ebf0bf28c26cf2489475d21d8e28c6b02487598b325cc74584ae161ee2e798f381afc8b17ead2ac5f91e53acd02d3) (k 7 13 0x17e639643c98f5d1552bc872a2aca530925e30c74aaa44b22122556431246ba40c54694c71287aaea2a8e881b2cae90ec74552227b5d455023a9944897e31ae1604c708cb1d2232dc25912a2b2517e2ccb75791d8a8aac244d95e556128e909664c294c5410b1286a4698612acd758e95))
(br 74
(br 82 (br 95 (k 8 19 0x27ce2449cc3a91235c893f9ec44ab4349c240d126703f9ec7171a168193640d26791e663a0642c5b718711246922683a167935cf33d8bca3279205061f50d35d3697006dd512309c238ab29ca528c8e331d0342c9598e81dd4f21e7320e24946479a88eb40e124a509185192243cd0b4665681a42799690915124a1296ca5190eb3cd0b95a06869e43ca12bab844aa32da1c4551f451186128c919212552ba466ea2aa061f9c4389849226c4da168c8d72a9c4d242c7986b431e6470ab0d1f41fcf68bb5cf2bb0f33c8d21e5c2af) (br 93 (k 7 16 0x21b072cc9787e2fb8ca7adeaf8d29f87b2dd3e5557950e5eeb15d5952d246b22172b4b57948cb3baa5f090ab1d151aaa5a06344e2ead28c7da2686a0e4bc8d8badc0aecc8aa94c3c7f3895d624ce9303f18d17388fe45d1a5b9ecf21171790d20a0f39117aaa3a15692e0af2791079c984922dc4b9c47b34831a2e795a4aeca469409431a522d7) (k 8 23 0x11341d0d0eb18e2662de61f6891a5413850622556af061ae8928e929564799695d2261aa308184a3219d12348848ad4ae76e342c5695f030af9dbec51926d73c8294242b5c681a167d9ae791a41a00844adc6baacaf2487f42ce1465220a339425594a45585b95f3b24d0935cf35d4340f64fa17a53c87946db4b6e143cd942bcb724cf26107b28c712dcf2e107d8fc779ca428ca445b922389a44a8e8216793aa2e349027b2448f2324daacaf1177d93983ade5a544910794646ba255ab89235d2bb0d2928ea5238c93b395d6c494d465eacd545595e5bcb49692d8ca521af2d4365e2f234ad294d75595850d4b643a52a8fb2e2225c27b2448f0fb38a16488914488f9230784a32ab14647abc1c5f6758574f6aba82969d51d71adeeac701c5ae3292442529464e2611a4e115e34a458eb3))) (br 66 (k 5 8 0x1e4710a3388972bd123c902bf2cc5596e43891409591548ac7) (k 8 19 0x18a3217f2b84a8c9712eb32bc4b9123f9ae57adc2dc8d84890a72bcb2ad742473234b228846c24c2bb08d84b1c4a41c51a16d656d6ba26226b2d65556556d2da9f578b72048d849e435d5670976911a584a320eb2bc5b6d27689965d284bd5e6badc5aaad6509474f2234411e565474c22bca3708db212ab48894186120c72cd3f45c6212c24e29490947435eda8ea123105a4083512082d74750927c57afc6d93e84b2cf22ad09156891e523150184ba16eeb18479aaa5d9602d2dd1230a5c7f1e57e5544f91a792fd5e425190aed55a51ec8b558ab2e88a8904544842592342bd12511563791a610db3d8de4f91a7963913424759ae10965191175b842469e57636c47596ab2ed224a46393e8bc24212ab2dc9f6389357875a528b2bca225d1a890af2ed175b8de32d1a4f9e455a462a55)))
(br 72
(br 82 (k 8 19 0x40a1b191a509119519553c919555615065e34ab2c64105ad51a5e891a415512538e279868aca5f0dc293956479b89615b5251d651a06878d37da176929bc921670ea48194628cd37da17791125d6f2d48fb86ce559055104896151d5352556925539e435912388f2699084128d2f0641dc5156882791a50940b1c1f640a8d592772f5c58e2053e2060659844a8c9db2b2f0d744c4e1a10b6258e24ed731caf458ee4fb5244ca327ef28922638d6444a4a7926ea1a1b3990b0c84a82aa92f9c81e8aa14882791256923269425022b3193cca3868bc8e279584389a642bb) (k 7 18 0xf29cd548d5949e8f2494791034acb3619b632d26c2894928f431d036191b5d32aaa34ab48c745ebad6d54aa4bcdb19422f79ac912510f28d5c4aa8f35d8a82b2b4e15155c5b659b0c1450e3d83936d5611d394651ac742964468bcd0d4f18eaeadb1f4ae2a31d69169ae8c792954854485529b25194f29cc8427b5d2163281))
(br 70
(br 82 (k 8 20 0xd726c448d238a7c770811a5a6b30718b96e16e929e46920489a2cae8ab0d2cdaebb0599c48129c92206122ba409799088fa9e6bd25911c55dc295d6943121d71206ca8e80d928aaad0b719c71155761dcd65ec7110cc249a6c1dd0a14485094310d45556a9cf25c418b0ab6d248123b2129690a1a22884ab46735cc219c9f35c935d0ae9246b204ce18819c719c8746110431474f26b8712053f752428eaea92955120e3210b74d94e429e4d2c712144c38a8c921c6121ac4bd211051331a5279a04d224e8eae25d51d496766152594b1c4965279a7c79a3abaa4b211f69d9e7032ea7d3c8639ac730ad27cd7639e51313eaf03c8ce249af5d2e255dd58e409294fa8d12c3) (k 7 14 0x4740d6c3b6b021a661d6521205712436d6263a792121b6bb1b6c30826d84a36ceac08db604aacb3c8310619af49585292adb509475121e509475031510270949474bcb228cb0a20b02106b2a4902853c913650b89551238a528c88c984851c529225c221455465692263b25))
(br 68
(br 82 (br 99 (br 144 (k 7 14 0x2574f5dd615b4a4ac253e8242d0f282fb31294caebb8531a215615770b0d27294b0b4d10ac6b4b1d2f294a6f2d31ac2a3a4e6562155d5353986a6fb52067d9396a561526565763f752168fa6e7d9494a6563aca330cfb6be5427e06a3a568fa2e7da1f25) (br 95 (k 7 18 0x85d95554943792655d5c870d34247a2ac921fc670ce0d1e6ea4254d13e6b8cf75494aa5254d4642da3294af2a6a163d2169d9c2a79ae7915649ae874848ce4795a466bb855c51d1ae4dc8542d751571653cd763d37ab975848d3b88c45755aa3a56878878e9ae3ad03b891434d4634cce811a68e9ae3395e23e7f0d) (k 8 18 0xad1494371a42a5a081c68f41e8af24d744f95e69a152d2092d13e6b9141d1559ca3222d74ae90ac1d250d3c8a4aaaa0a335d23a92a152dd6840c7b8d6949ca3e8ca535d15e69a14229032dcf86148a40a72076938d69499a32696735d0632d1033ec8aa4a1722a309f10349d571ead2a781a5252b53cf21d4b5855c44d96e85ae2311568151dd427d3943d6e4290b56975574c6aeaaee2ca1c8c3a29e61a4f494b54643955b88aaa7d394ad1d2aaae94643ab5252280f36d5ccc3c690aba8ab49188a321d0215485525194e55d86d2c9ca52a083d29e84d75bda490a26f4946541ba871a1e6343b4955541b288b9c687e3dd15e487928a0d770a96a3a5d4551892935d1d5552d05556a1e6bd748a30ca721d0224e9f4e52b1d51d35e1b2f))) (k 8 14 0x226ada86a4a1e7dc84c308b27d0d6b84fb5c22c9f6bc356ea312d89a927da6e19e1a979654be2e3acf34f90327d86af09f25651a4e8b6b95e03d14d16ab86f1d69f13c623ad5e25a3131c8427e261d67da7d5390a5e35c5c909462145529d5d1a53f0d21d6ed31e6518af0e157a7f0d45cee1141e8c50d1f50324c18909a4ae23acd7126d34b64281a1aa30c62da12968518c50d69a153e1ae30ceb79903569fc3acc342cf390842ebaa6c85a696a121f6061a75d86a8d02bf)) (k 8 19 0x59b68b42cc24288c40b731c5a28d54621564392e49d5445cdbaa8e4e12c8d325694d75690bb096a5952bae14bc25c722bca22bcba3cace30e9625d0e1445d1e487644ceaba25b6f7a0badbd482d52c5d84c56920c32ed246391651584a79d66bd74b0ad31d9091522ad8d258138431c971ca3a591895c54d70c864a550518f5a570a3a2d2bcc84b8ac2e11651d52469a5681a2e63863c24e1606ba574aeb8443c2693552a91428284c7462928574af5f9a64acdb659095758f5510b21715ca9c34948463a2a21ce1a4a43252a9d49093d4246ba5c84a8caf5f82aa7c4f9163adb63fadda614d70a3aa4ae2db30ab8a4b030b26b9f69f11d709893864a8ac85864f45108b6d08a0a38590c7436cbfa4a421d4516051d929558e85))
(br 82
(br 112
(k 8 18 0x598fa496442a8c218e599141d2ba96a9b2109f7058990b3b3924a1a7121a30c641668184957599639141d38c2418e3d208c2352414842ea42b4c550fa674fd7e5596622c8728d77492aa7104292e51afcab2cc51aee93692485192ebf07ac71755d98e269246395434c554b57e38956858c8bb1755fa5e51b1e128111719ca32048b5d87b13e38adda613eb734d5e08aae9469f15d4fcac47d915e5254fc8428c228aa32a7ef220a330d27e4661a1ec858ba42815f81d6165d8718b871878717590b83afc5d8bf8ba0ed7033977791051935cf642a9d8e79)
(br 64 (br 99 (br 132 (k 5 9 0x71276b8957ad09f5fdd46b11e8714930a8c4bd5a3394679) (k 8 27 0x10a411255b55d20a42bc84289f2141cbf21c6b19ca317e53a3c47ace920671545f5f8bf5396749b49244fc7a969751051d4952d4285fa3cb29c4b329c924bc6b322bf15b4b104a30cc6429c6b26cf65250a518a319c3a0298ee3d194a58d71adeabb496051d4840d50b51724ae83f0c4771e875a55684fa16bf28d8310e51dd4a4a5b21dc8429556d0741dc7ab6b4aadc8875a3a6b10f41e92d73eca4e47321364b8494298d711d456a1f12214146ba1dc7a42ab427d5a338765227c4da8c0ee3dc6abaad292850d66b9f79915a428f7891461855b291492d574519a60e877ae8311dc7aba89b1ad251d50a2ad24ae9d6a88eb30e93892089b1947706735d0aa70610f50ad2abaad8c9e4539763b9661767b0d69f42d7e2165e13e4590b49908b31dcce2fca71ad21478aaca4e269)) (k 8 14 0x45c51b5c8f29c5392f48486a8daebb0e21553e4d833d249fa2f194a48bc243d8ca339e52e42886a064f9e48ca523c99d2d4254612f758a393995556774924249caacee922eb4954772ccb127914e5d9515761a47d664b62f19276939c689aaa5991335e2f2909f818852b4798bc25a6bf0b3286117759390a698bf2ad24156936924897c34b38c8208e32141c9dcbc6bc4ca69199d9212ce52bf34851a7c5b455074ada4af3211f7033c89f2ce12c3)) (br 52 (k 8 18 0x2cc42b1cbb05fb1cab5d0bf8b8c3818931cc85598bf638c444cfba6adad4895e95cd6d54f50cfb5744ad8dd2cb44f9671d13e3b9662165ba90316992e6390a2adb6b213e638c73bdb4214551dedba99cc845998e8cc34cea4ab6aaa9ca1a34caf2ecb745c34caf4fc346195e2dd763da2c5f96e7702a9ecc319cbb2dd362149b19cb72981d35cbe26c85358ca25c6f214675f8eec7a48d32bcc314c852dc34caf4fc34619763da2c5f96e7713626ca626c822f89b358539ecb70e8ca1364b8de7b2157e3bb1f2217661a564581d63d2463d7463c363279) (br 48 (k 7 15 0x63ce5994242fc85ab44d8a5b7b6d5697e316386b3ec31818318bd2424b89186caaeb6da484d97e3edd67321114579a6458bf26d8f0d0aea4aad0446563a2e2fc7d8690d22c6522c6416663c253946415d9490a8cafd8e819e48a0c740cf339908c32ce1a71) (br 60 (br 99 (k 8 15 0xfebb3acfb0ea1c4a35d86b13e931fd869b2bc24c9f0ea8717c9b3d89334c9b5189b1ac774284ed2642b32450c49ba4b2138afc38c1f92f5ccc318a6c90a968b25c4da16933d8451044da172108e311374f42a9cd2aa24e48206a3125c8707742eda578c6a728b26c628c8f42505753525188ea35a14ccaaa55a48af596ba1ac710c44f8313da6ca30aab2aa6acb591d71a292bca3359ae9468b0e93957441644aee14a4d351d49642ad) (k 8 14 0x2bc1ed6e292b9adc9b16eaf11fb9ce64295a2c04a2a9dd763e94e16e7729c7d57c34579469f042506b74f827d1729cca8c892c855ab745b4c23234e532b3cd710d795d749594697d253e25caf1ae79a7e4215e6b1715b6f29ca92908e27d3ee06c310a5ba2e1ac908e27d1e70d0d628e1a3b0937990a518e2450c31f52e4d9264f818871f49b0b742cae3a8d63ba5c1c5a693214a4a12b89259095d2161a81a8c3ea1a35aed3ebf)) (k 7 12 0x850635d176638c7ae94d5756d16d616b3a9908b331c8734a5d573476f21a76dd4c867231e1a4918e474920a43a926ba18e855745586c64698c32dca32ec81b4cc71a6639545753f45d7e5b98630d66639248a574550c43b09))))))
(br 64 (k 6 13 0x18d5742ecf218e309463c996128ec555511431ad2c642ec7a32ca5c28ec9470a2a929d4b6a3a70a1259870afc70d94b369879604a89518cad2a0c758e85) (br 112 (k 5 9 0x1292a9c48c8e325594534b2b48e284a3a164719289c8b2db22d032b2c29c6ca85) (br 48 (k 5 10 0x1394242ca723a8598aa32b2d74229092ca3b854846d85bc5555b6a3a848654558679) (k 8 19 0x12936c5115d154b294c5405a8e8ab592cc844793e27c8482595566925255d30cb20590c5b67b0596da1c36eb215693210699542d90adc5bc5c0e87a188552ea7e2a5245905ba3ca36d85f9753f15129e407b592c8318488eb6c9f3ce1424c9f45e1294914292acb6d1d083173cd9413e048b2c0954f20d2894b2795a4458ec94566ba8a85d0c38a8b4411864f95509a487192879496422289f22b1d4252516e618b4b2289949485b98f094a6aa92a424249bc28aca124a559b896549212c0e3484b035d1175b85943828e566db2cbf4fc5422b495c5812a8bc9663b253c9d430e1217ed317e6ba5cc7154b249539908592431d1544f816589c2a431d1557e6991d60571625515254d1812aa3b25639d4439868aa72848c364509188e4f285)))))))))))))
private theorem closedC5 : ClosedState 0 238 (0x10001404000000000000000000000000000, 0x1d4009484450000000000000000000000) :=
  (br 96 closedC5_1 closedC5_2)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,true),(142,true),(90,false),(82,false)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,false),(90,false),(82,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,false),(90,false),(82,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,true),(98,false),(90,false)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3.result

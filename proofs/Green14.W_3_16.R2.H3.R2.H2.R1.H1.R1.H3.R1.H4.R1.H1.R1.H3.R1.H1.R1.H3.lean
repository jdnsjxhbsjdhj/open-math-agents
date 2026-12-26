import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H1.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3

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
private theorem closedC1_1 : ClosedState 0 238 (0x10201004400000000000000000000000000, 0x4039c4009000000000000000000000000000) :=
(br 103
(br 107 (k 7 17 0xa3aa28b1f428d8ac3504b54cc225c2544e35d17e589514ce72316927ccd4b692d484b6ac69996b393e559a1aa2121a4af29cad48908b57a55c22bd8a9acf428d6a4a98a0fa5aa7aa358966ef09723ccb5898626ab15d877ac4875abecba98a58844ad4c59e8a596c6499aca15e912859529439a4858943492caf22c4c516296a94718c9f325) (br 112 (k 7 14 0x13abcacd5d31c2254659b0c34ad45769222479566a25467299949b69594e65a4e45acbe6b2b06b978b52cd795450e294f22cd2afb05c6b25d155423a92a2d492244b52549d9c850a44c527457a54d25e4a12bcbc94339244953c8bcaacbb44cf477a1e43e96ba89d2d4959e849d4643a748ba965b19) (br 147 (k 7 12 0x13929e50693554b42957e51c76d2476913414e4a4d46aa50476a833912a893e65a17a5aafc552dea8a1caf2945fa466b2b10f25f35205ad44b32224c8a432b2ce90d8e920915f9672b7cc9461a2e4ae4b19) (k 8 16 0x13534c31512ac8f29ccad49292ac8f234a5aaabbc56d1276a66bc8c5a4c9451d5b4ce6a5252d92c645dd479592bb3ab64bcee4fd1759919494b3a8ec1aa2ad8bf2b2a29aa56a18f992a32cb14a494e250ace9eaf2323bd2526aa8c6477a3276a4ba93e8c534c8f3ecef2722fc7d7798b4f488a48efa7cac34c94fb292a7c654a34d895ed513bc3ed2b629475552b77d3d19ca84891934e5643a1f6714a48b2a1dcbb24595a790f5711e7d966c723317c58fb4f4a7a8f192ed0fc084b53962cac62d247f34d5114f95bbc3166ab2a5b193eeee12b9ad3d0f45c43bec95a46ef1f251d659a90f9e97b19b684b67ac513a5553d4b58b2b27b512a29ea7291a4227d3996bbc96c66b24f52529295a5e90a7b355b465966959f6c525e7d91ed309d2ccce2cd8e43bbec6c3))))
(br 118
(k 8 17 0x18a69adaacb0c92abc2875792a5a999339bc4c2b6265298626c8d544c534cc34944dbaca3c4ca3d0d5e18b1326e89abd3f2f137494ab4e59632cab44d86485a62b455a775525aaace49dcad7f27256488b52b49136e5e23e8e1832d48c51d43a7cbd2557895db55134ca8cbd864852b25692a872f7586dd7d834eca4939aaa5b2b2932593b1c939d62daeb7d896cee6e27d6109faec84448d32d89c5c579f648c7cd449db15864ad2550dd64ad214964f0f)
(br 98
(br 146 (k 6 15 0x11349c2bcb32fcbb61c5c48692bc9f296b5d0f06d4b5632ad862fcb14be4e0f98b9deabad293cfd432d32f899af6518e4ecc348dae87ccc3493b35d4f44d224ecd7c0cf42fd0f2ad86939af51) (br 158 (k 7 16 0x27ed725c2ad137797e6b81edc23995ec743cbf3bc91b5cdf4f1225184897a40ba5491a539225de4b9392457e3e5194e61e122a3285aec317955c91cdd216ba5e35d8e87ccc89861a8c9dac4bb6ba5e63a1efb) (br 154 (k 8 19 0x53d3b24c938bd5f9aec33ec619ae90c5ca7a2e7d91743ca34852f6191970a4e45cb1485af472324e84a96ed493a2e18e6bd3c95a32c321efb23317a3eac4bcc3a3a2e162d77de8455890cec90b84bd2ad8635e2e5a4f918f4b2c4e94bdf7970ef35d8630d267da2e24c879aec321efb1d317a3e0c4ecaba79493e45e956e9618e98bdbc2fc5fc5cab618a34bdc22fcb16ba4f652d27c8baa95d2a48a4d3d879b9f670b035108bb0ccb38632a1a567d9af33) (k 8 16 0x3ecacae35b2f2acce4242ef276cac9d868b9f6564e90a574c8435d73225867da2f49a3d547c9d251e929ce14979f23edb15e6929c8fb45d212aa9cd1c9cde65a4b4f952519b7dd57d0fb30d1728ee92e28922ea3de444dbe5aa4db452cbf526565265e93a7217f2b4bdf274844ab274a32c353cfb31e5b5118e1a5196ba2f330a4a9f373a62e44d4f9791753e4e0ef89ab293869565ae952b274903ad13a4a903992728cdc65b65))))
(br 93
(br 139
(k 5 10 0xb150d214651306d91343928d7384c35e4799b9f636d132fe335b12d89a6f33)
(br 95 (k 6 8 0x13d31cdb276adabc55d3731e7aadc4c26c952467a494999f48b498de0753fa32b10e28cab446d2e56ad5b6d7) (br 99 (k 6 12 0x4852d465554d4559364ed1330c43a6d195692a0916066a35e324d9c3635acf44f47919e5e91a4a2565b6513d494b5c38529e4aa4be5b330c0adad70aa8710f3b3ac9b5692a4bd59529c351) (br 151 (k 5 12 0xeb28695b853b0cb9591ea1a26a78cb4ad2e4950f5466e50eee44ce134cc3a3abd33) (br 87 (k 5 7 0x3ad2536c47b0ca893749941a38de4647d496462b4c1255b6d7) (br 79 (k 4 5 0x1f6a3bac4dd1e7db0ce1) (br 107 (br 163 (k 6 12 0x5f0fc8f0fe1f9f62792d9f88d9464f0fe9e47a1c5892eaf91e6f0debf87e3fa7e47a4c96c8c23551569224b8a35a94ac3) (k 8 23 0x12b48d1914a4aba45b55adb56440966518813855a3853526ca34891a28cb36092b3d0db9e8ea4f6464f67643ac4ac95f43d3f9ef24d6aeaacefc74aeaac89da474f57d5743d3f9eed474b5abaab203f9dd3d7f57c90c3caacfe7bab1955b47d6d8afa269ba1edb21ec348ce19ee848c8c3749b6ac8c39867da474f57c90c3d3f9ee5c2da709233dafa1f8d13748d3f57e568da323a64a29e87a7f2321c5196adb12156982c321eabcee7b8324a154e15644d9c2912868cab270ad4c12567b79021e7b4f43c934fe760e156a6a5acf5862d5b76f0a32d5b62b4912d4aca958657e47650a8d3d5743e462430f9d8ad28cb56d94f5bc70cdd3b23d3f61d6c908510a3a7a1eb5a7e633864624e7611e4aac4234aa20922ad2d5b61c29dab4c12d58733)) (k 4 6 0xa9a8e91bace124a7da56c3))))))))
(br 88 (k 8 13 0x2bca525e91bac91b5c52b03350bfa79167dcb457b02528791b795604a56bc94759a616a5eabcd32cdde2daacce4ad4ad3b5f8a9a466d996eb4ee1e242db27c5a89f255832324a2d27e465b649ad7952be465b62d519306467513e87179565195a9f73b6bcf424ec12d5de8b8233355953d5a9194f4b55ebbd5e182a320d1724cb36b8d74652743d9644d2725caf69d1c4e4ad5fa4e878db4ec5327c49a4445cb65e48a4b5179b966c11364193560ad5ae182d77d84f96ad76586096a4bb5d274bdd733) (k 7 19 0x32cd313e2cb0c59869579a61c259c8bd3b2ac185a139199d9574727655d5c3cb025569eb1ab29dcdc27d664d912571f69aaaa3591e4da1d86ef15961ada13f3755d4f1472f9d877a5f572aa59cde26bf095a476d655596188cb0e761e4e925f59465d70f0a326d825293f5684fb056651cafa4b3763a5e35cc71ae61cdd2f5f93b3861e12b619667d9b70f13755c9749c93cecab45d8665afd3b33))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x100201004400000000000000000000000000, 0x4139c4009000000000000000000000000000) :=
(br 154
(br 153 (k 7 14 0x28e7798e90d3d1725a9fd145f9d2618d645eb64196625ddf3b095a753f242a1d1c9767a1e2ccc3779594853d6391f8bb84639de9b1deeb2b22c262ab29ecfcaba8eacb0458cb4b628ce915960a5ab14f5662fc5feb46b1774ed615b706b130222ee22c50fb6d2cb0a87591574ff02deb333d4e830a4cbb33c20ab2b0a7489388b0ab29d4b642d7) (br 143 (k 7 14 0x16316b9e9621394fedabbac65f43daeb521e96851a75a14f50f124f95ad644f4a31dd6aeb5146798a4496227a90d1cc725d5e4ac63aeca3b4ccb3cdc23145493a4c8db3edf44c8faf92d457c3dae55cc725dd74f1c26d9d6184cf3149097e9dbe8b52656533c3ae42749aec5224923ac8735ce936cbf17) (br 158 (k 8 17 0x409621a53a44b5c6b92e4f9de63bacaf19e24962e1051cf29faccd74e835f0e9d38512469825e8e15658ac313f20cbb43f0e1af6da3a2c7098630e9dc0987aca644a96a2429fb5c6ba870f3bd3a1d36d18ee13092152d573f82cae2d73a44ee04e1449575b4e15656235cc73032155d3f678e15658b4f07596ad79f89fb5eae29ea1e0521a393f5f89dd1c8313a58b5ce977dac35d5f55d3f43cef3496929f812a8a5a87815a77b25) (br 163 (k 7 11 0x8d304953a565077ab765a5a42cf24c36d76a18d727dd28914f43cc0a9ecf586424a93ba5a74a18cf528b3b6a8a22eb350dc209f1ecbb36d6a50e2ea7cedaeb1242748cf2bcd7458679c32135d4b3a62e35c3ca6e57a1ea3103213a586c5) (k 8 16 0x14b878a36bb0c2fdae8b5ac2ea4ea5aa5514e13094b2c4e92fc74dfc53170f230982604a34e8db2506bcec9dcada754d233ce9e35d770d7a7b0aa4d5ed6276a56054f484af9294f242d78b96d514aba36a1a4a3bd5f49672b89e650d2587d2c1e7574b69e53d61c091753d5734e8b75077a956d9da8a55d455b5aebf29ea19de61e1f59b292545cb89e74f3bc9286bced234acf3a7a2e45e8a53d2b43d6b45dc36fc1b3c09f61a4b37629622bc971b65faec9f22461a965fa745d93eb18b8bb0bf5d8c54f91317639de0abce57f2ee7679a9618ec595d3c514c3abcfc5d98657c5d9f5b)))))
(br 139
(br 146 (k 6 11 0x692944f97e619e62956b48c89b32c1b6cbf5dd6c4e54ac08f3ada74b12642c6ca52d2724258b5edecf) (br 166 (k 7 16 0x36cd713748c89a866bd1d6256cea2956dda93950f424b42c57aab9a745c68c694596d1ef224289d1ede48d392929ca945adb6cabb1475da7429723a3a6e9f8619af47a2971293395e56f5285e91b452e2a4a72a5b2b142cc5db5caf58a8630cd750d5b9097ecf) (k 8 17 0x147c4b2b6b4e5791c26dd845eb8226f7963591908a79666299e6bd1cb195e9fd6c3acd7c98bf1fc4899aa648d33b5de4316d7815a427f476299e99d872a18b474cc6b97ecf7cd14a3ab68f9615af2a224c533d1f23f39c48bb4cdf3852729193f8fa662fd9e4ccbf44d8b7d01e65fb17065ad232275eab96267d16b61b7490c4b2b5f5dd5334f263acdb2face316fb458fdd433d7ba3ab63863e639d61c289dad7f3a5619986799317e3f893e44cccf30df68b6d2764cd6133e96326a55aea62cea59fd7b5fce94ccc7a38a39ae295479baaea1a7663cb393a46c52d66da8e5866ea1aae9da46bb28e93a76a1a46cf19317d67968b13acd736efe91aaea1c7c35d13b5ad2a1ac333a289da4f4754c578e1628795da662fcaf679621e53347ccf234b5264b15e862af4b258cda68d167247c52cb191afac54cc59b3e9365)))
(br 121 (br 143 (k 6 12 0x29e6b9c34748caca9e70d4ca3a4661127349c2991d693cccd102bd7a549af47a79271f521a995351caf5a9a299d1414a709af4f28a6bde68e1474fa98f9384eb999a32d) (k 8 16 0x2ec9998ac320c758c52ed4a61acd430c3a6a8ecb0a2d3d4354e7253e769287f163470b3458fa928793a4a361b164eaf09db0cc10cb26c9d2256a4cac67a1e48f2bd4f0af5a8fab1a395951ccb2a4b12d4c19992629e9ea2c7d25a9eccc589532514f27d46c362b5c1266dcf4c59d851b1533618b124ca7986c52af336b8af30e1ebf28655d471de9e21c77197476193b87819e8e2b8ee0f695b373b43acc50e9e8332d0f5796750c8d8f74f28e99cac61b2e4e30d6b4cca5ae637a464ed7f4f28699a4b872469988b60c7ba7dfc4b545a3ddc99a564ad33a3dbc95a664ae9f6714396a9aa28b128cbfa7d7c1534d4cd254b54649533588b52be7a90c9ca79599e8b5a2d5daecf)) (br 124 (k 8 13 0xad484a36ba1ec32daacafcd304f926d734d162753d0d252abc95afc5194ad7618c728e51d23beab6c33e854a469f27ad74ae4ac51ae18656966d749a7e9393d878ad2cd0f4eccc9e895a474f15a4e94ac32af332661a53f5167b256b93330c5ad1d8e4f5334ae1ebb242b2a669e899a74ab4fe5a03ca74c759d1cbb2570f61868e8f2b46d0f4fc95b2d5e56c87acc9f0c395afc8f29ea1a574793895aca96a6692a744ea244595799a4aa91465495e5fa65aecf13268a6650d57265333467b1f) (br 112 (k 8 15 0xa7986bcb3cc51ae33d864c8b15ab0e2265ece52116289e3591a7af34712753e9a3bd5735d27b591b382c8a92bcd35c5a38c38a5b11857953c99beab33d132618ef4dd279ed94679d6779ae5e8ad6196a4cd1467b6227ecf35ed64869e15ecf304c353d332d13fa2a5b3314fa3ab68fa663bccf081525af6b31c51563bece67a47c57d5b59d535ae42c292a525212572a52521becf6ea2d69cafb3d566da27e9ca5693b3d3712b67bbc62b1c9e89b2ccad618fa4f56a4cb5e9b23) (br 145 (k 8 19 0x14f4cc1a53a42db4b58aabae042048b2d4619a499baa360aa168d24cb5d27b5e5435ceb49d47ca8a7b037d34995b69755b45ba10a8b5c6bac727b5d646293318d3b2f4cf408cf4c8a4d3d335889eb0c47ef29ead56b34533ac8565af6b4e7a25e54f47d331844cab33d266b12278a585391af6b2af4f4cf723456b4cc35d77b5aaebadf7421ae9fa4e7799e8fdd467d844cdaf6bca94733c61916c529e68c7f1345236b58525ae5d9a6ea1ae75db672ac8c52bc99c7d2723eef14fa3a4e57b3c2a6a2b195e4ce92d7a2d940bb618a32c56a4cd1c6196a4cab33d13f61d45ae0ad295866896abb63869564a3aa252ac5de51d3f53ca3a7e63d1453e8e9f98eaf273271875e54fa39599eaa2d767d342cb5129e4eeae9fccccab02a2cf5ae27aa8b5d5e4ccb1778d74fc2bd4658d3d9f25) (k 6 13 0x12e41d3c8f6b88f9b93e578d72955b4cd7e9f937485330a39ba673d87aec93a8e106b52642bd6a4793347544bc8b690ccdae51d334f61eb1)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 0 238 (0x1000201004400000000000000000000000000, 0x5139c4009000000000000000000000000000) :=
(br 172
(br 137 (k 6 12 0x4ccaaa7696a9ae109d634e24cd9d0975262942bc855bdd332871f186c5aa8f727438942c5a687ba8e61b168af912b2a6824ed41bc90fceac22870f5869a47e5aed) (br 119 (k 6 13 0x15d4b461a96629621634f33d43999277b8eb8fcbc999496d5a95e5c33b12ba6a6618b2ba28959a3475cd795bd3359eba2df4d4cc678a562cb69e575339bc8c2775b5549ccccf7a795b585629ba3f35) (br 143 (k 7 14 0x256a9ae6a5cbc7c98ad73ac13ae14e6823cd7fa38b9dd54b16ae13ae5e2f2e150c757c93351d8b5512fa797e999a32d18a6b8b1a09795a9a3450d12fd430af97a83855268a18f4330a8d2a4c575a4eed21e53c5a9dcbf092b16d5a131453cbf93a8a75bb4629453adda41d493343c7d2d4a7b14ed388afa1f4f514d75086d1f43b9428797e9d686ab35) (k 8 22 0x4b5350aeb84d3bc82baaa9f4f22caeca92bcd132cbf4e9554b4eaf70f75066a67579aea5ab114f7bb145898aaa985346ba96d1cce8d39d9d64ed8a2bf6731469de68a4bcf35865a25eaf30ceb9a8cecd64eed25b3316230d8a1ae62d1c3dd8a69e7533ae8c52a49b53ceb49d9d76876d1d3321e939eead94fa3a66710cf76a66a13469a3dcd74de5a28ac33456b53d331d6ed5d491cb6c23cc7bcbc3dde697a749795bb5a66c5aacacada8e275ee3dd5b51d621ae63aae7bc8d2f62a6628acf49cf776870bdd553152d1a34518e5f9ee93bb5339bd243e52f4ec68e85ee2c34f2eb413b4c2b6b5da38cf53cbf3b55d998f72c4c556d333b4bc9f262ab74518a76cd66f43))))
(br 84
(br 158 (k 8 17 0x1351f291b5c344b5496f2c6ced13142c693557916eb0856f4a14b5da91925285f2284bd9a8beced4727667aa6ed48cba96a4ecd4ef34891d3d333b49684a9116834bb49accd252e2b52fa92b7a96b1b41208b5494ed0cb24dee8f962679272c4cf44dda62a44aba922649ca0abceb2825ab5c6b95e41918af3ad1349d497688324e45a9ea0b5d0f24e917c8939d66bc8c89a4eed276b0a4ef934e5493a1e2cd1f26c4dc9c7bc4ceb768e926ca7abceb16ad79182d5232726d3b266a7ae2baad2a0b5cbaad2eb9ae0421e67a4ebed1d53525dad0876cedf22d4d13a56b91d145d56b3e54d918f99a82ce9e93b3c67bdc9d93ed73bd1618e59104511742f3435371a6077a96a44a48b255f528d2768219f87274f74b66613e8faecef2acc733c5d8f733c7391a6a811ae35e469a9a56ae1) (br 118 (k 7 13 0x23c831dc47d0f599072b25641a1e799b6d108f33e9e3b96628297d14a7cd49ad8e3e11e50b6cf79babc4bcbb36cf3579ee95a6c5986298e35abcb39b8c72bd2f36cf329e9ba86f74d92f33d0f95cec9ba3e276c7959625a9ee799b64ad9f2729e93a1e59935504912ce6ea19414d63e29a92b1d0f95bac13e62b4cdb8ba3e878a6aea96aedef13) (br 98 (k 6 12 0x47e5e96a76535614dd494b646122a2aab1f22c22cde6b4f2ab7912d4d66e4b545898d728555525458fc5c295ee45cb5cec93ada3e274a59ac94a692f9289d9aa5b33) (k 8 14 0x1555d52d28224d4733d33a68d744e5aaae0431d9e7b9414cc8b45c9b5da94aa9414ce9ae121e34543524ef6792b3bd37624e9a39413854f45cd18fd1414a4da0ae2b08e122675879708e1c0936aa44ceb08a5aa943dd3333c81529364a53d3743c9bd1c8baa697a8249c7c2d4d18fa4acfa28a50e5250391e5475d4d35d9473fd144b7913b79a2e49e5e24595a08cf524b552850656cf16a8ba571f2c244ef347a294716b1fba889de46b9c2a2d256196891605451e46364a77d243c9669a125c0a86a2d847b99d604694cca592ea4497531f9aac45854d4d4529c3410d252c9487a2d335d8d72bc22cee3891ea51358fa56e16788b302349172565855295a29d))))
(br 164
(br 160 (k 7 15 0x10249ddaa50aa2ab2734d432346157d4e8e4ef6357948964488021aebf2a8d73acb334c49d2275874b20aa911f452154911b4699de591cac45754d58837916b12367aaa895ac417522329665692a46cf458a7b4d06d58cb5552cb844f5224a94ad114ae9) (br 118 (k 7 14 0x1e4d10d327b5f9da862bcd133cc72fcb5938a1618c750d27759a42bd255369e26d43759474dca7c96764ad1f4de4ea51626291a5094a4ad43a69f49d8f749cd234cc59e9278fe0415a509e459408d247d6211a5a98a9eaecb1a469f1275890a4696af34af2a49d9b4dcbecbd6b57cbec5c3de5723dc857a4f174dd2b0f39bc8f1345) (br 196 (k 7 12 0x14dada8679a4a8bb3c48d17496b6c50db16b3b54d6b5e5e6708b5346464ed2d515273862ef71c2759ae639ee186c534ce13ce56748458c56196abc9a323778e93cd1796d1c9296b3ace18b9173468f1f) (br 166 (k 7 12 0xcf3dc1eeef4ae463de5e3a62e9d09dc084ebdccf4cf2a751a6938939aef733ca1cce4a77ac4529478b92b3a646c51911b948942689023bcd395161939275ae9f819187bc9c939d75f34de73d15b4ccef5898a256694e89dad54f09d2448d34b0d333ce7ae1) (br 112 (k 6 12 0x5acf30bbd1e5651e6e99d757513a52cb5450a3dd5533cd5f5ac4991cf495a3e61b1a27679ad46f0694eb0d339e95f257473cebaaaa2f7d2469e93d3cd535d55545efbad) (k 8 16 0xb2911e4244e93464679cf499a7aa3a765d54591b1414a4896a39bc89ae8893cbd7548d2d5553a5153b3dd4748d8a2babeabeb5c8d5317546e47473ce7a2aa9ee549eea58118aa55178a8113b5ad477993b3ad275152d978d326d278b91f28a9d93693ad53316a99cf449d5347de649e5f25beac42a693c7d474cc8fa677d2fb254b562284bea46b15d4699df2d554ea49c93a871722ebacec3debb234e893a565d927bec8d5f5ad53127234ef91d1c93bce7a692663df1abca3e3cd2f45c3dd339d9d75dbeaea12354d1758bdccf25ec6c7cc5a29333be5a28a1a262bbcd32eb27cac8d5324ef39eee45564e3ad278b8eb2fb275d52d91a5e0efa3a675d11b4bdde74a4b7d32abcdd45756b57c36cf35fd25b1abf27cacf677ad))))))
(br 116
(k 8 15 0x1ae9ba1e5fbcd410ef5a9672322628cef276a7afcab2cccb4eccca0aa64b430d165e0c24ed748d34d2d8b891295459ac7c51d33978c328a61a8f2f48cfe4d8a2a271f69a6abb14323676699455289b32dae51caf294ad2f4a334e4e0a6aed4b3b51469c9e5e24e8fafc5fb4e2e49e460a7a4e915a97b3d514a59abdc5377240b421f5254ccc316461a06e21e48115d57a443c89a40922a52862ac498fd166a21ea513e87a9a92a5a9aaaa81164611c451d35578c33ad4a918b92d4d5374f646c5)
(br 124
(br 158 (k 8 15 0x1a693a844e91a50a0449d4226c26d3aa11e75213ab32ed0242867a751a3b5334a8c326d435e9a44954d34c9b9068da7a6a4da862bf4f50d356b89b9eed350d359d855d0c8d26c2adee5798ed38989d0bf5053b7d21438b0b8d1db6993a44388a1b3cf715e55b154240857936c52acbb4692253c9b49cc35e891d3d2b4526a21e8e5d64617a951669d2b6824b66651c9716b5d9e669bdc5d99662b5c5ec9d1619e9d09d6bab4bd31d86e1) (br 143 (k 7 15 0x1392349ca1ea0aab350e2c5282554e2628c59ab5c5566a2a6c54d5af6328ea08aed0ce2469dabaa725053315b43aa93962c4c176bd8af65a96558834f25a9b9dd2b2b6aa6857d506725d4b54cd419ab8476afa3b6eb27) (br 137 (k 7 21 0x43c5292ad722ed08a2d3d73535554ae8ec50c52be8e9ba4c6b98a92a749d8b8ced47bca82302d0d04c54ad39aaac2d293b2473a5056bca961c6917c2afa16b3b504a0b0295d56ea6357922ec5a294528669ced5f09d38d064a1565695e5aa7440b169af70c73deaa17662b5cc73de9a3de4b331433145597ed332dee5164e2ecb32d44f95abf8ba1eed) (k 8 15 0x2859118a99a8e2cb22e114f99b1b950c2b094f62d14a2bb416acf4cda17095b4cebe4d94f30d3362d5470936afcb43153b8ba4e274b5102c55e59e4d4d33149da56a52f2d08c22953b62d145f98b2726a62a4e95b5dee284ad244a514a489429da574549c63b0dda29ed73dd2f1ee63c9e67252b613b7badeada9e99c954a5146299e99c95ae535615d5459392d515c3432764e6469a84da86699c3791358d04dcece135ebaaaa5a7513e91b15ee315354b53a2bcad2d4516c2516aa9ab149da3985285791423cabcbcad2b0cec87b0d277684998aa1b5ce149e6737))))
(br 60
(br 196 (k 6 12 0x28e91e14c2ae2bebdc18a6d963453862f1f3b4574ed8fcd489d343b62e9aa77250f751ccf47de64dd1f123251372d28a96e562e45c51ebb3b709254e5da18a7b9db374b64779) (br 204 (k 5 9 0x50e2ea9a5f55494ed1955f6473d1791a19ad553dde9795283496335d48c2cd571535c339) (br 212 (k 7 16 0x1474f5552c292aaa9edf447eeabeaba47eaab088fa74b13164b352faed14f606baaaa7a92a263dd393b52d2b7455554f44d3d4d8553dc769ef255553d1172968b1f27713698d0a7b7d389474bd232e33d628c33ad23778a3a67375f5130bd97d54aece4254bd5f6465f5759dcf5c379) (br 220 (k 7 18 0x614d0c9447dc14974258562add14a2bb447e6a914f54d2babeaeaa68d2226c5a2a7bd10c533ced47f222c542a53849193b47d333cd2f676e2c2b5aca94544d717691f44efa23f95ba8ada76a9d164a53d9548e5a65492df6c21c2afbcca2bb4a7a8a5d56b3cdc2d69dabec8e7b79) (k 8 17 0x62dc4ed11f4dd13a3a7a27a42dc5db45161a28b2b106297a4e9f42d13a16a7a3915a55c8b8234853a11552f45c58a7695a5ed14391a72268a7bd11625e93d5143950a4462aaae08ed28492b1722d0a94c2aea9aaaa68485244954d441e0b849c92557d2d48caece53dd08a7aaf3744d1f2469d96279cf49ec94d29df2d58469a5e6d9e755ca8a530c75a774322e76c4c54d2fa1a6c4beab5f4f4efbe94f44caea5a4f4aa4bd3ba294b431da79abe4cea697a7a9b0ad244bda298645e2652b4cef19e4b5258ba5ec5b8887cbc8fd148fafaaace4d0937c0a868997ad6afb5d1812f6469dcf5c379)))))
(br 52 (br 196 (k 5 10 0x9288bd858558b435d16f60e4ac8d34b0a6eed16276cd4489da589456a54213a76a472339) (br 204 (k 6 12 0x164494ed4f523bd08fcd5254eb1a9e9dba9294a6ac4d4b8495a26b09624bd179294d76a6a3b493cd67b69) (br 212 (k 7 14 0x51cc2cf5551c29da8e9e899cf55d91df4ed0509c29d8f96276ac2274b13b64b3512524ab1ae8489ae598fa4696b25b092549ddaba9a50eae113571aa892ac4ed5566a17d4d8e2939de17a4a8a5c33b3b4b59764ecebaea4a61a6676cd67b69) (k 8 17 0x14d4d43bee2a2a6a76a9ae08a79ae75e444f72276d1429d0a447d1913b5712cf4450a9492a8aa6a7a4f545b08b2d0ac4e105297b553844ad2545d9eada66709871a6d57d5c54d16b2524ba13a84d54d4cd9550c9492afabaa9a4de6b615885094b2510f4dd75b0b0a92c4dda0cfa1ad6ed6857157d4d29aa1ad6afa76b8bcc4ed6a3033baeaeb35058cecc33ad275d66ad08a12c6e3bd1224091a4a962e19eda42d49d4f4edc88522f545b094a509611656270892d345364b61614589db3529a97a6b551e62155f769716877a077ced2735d5548ad48d2566a16a712349570cf6d3c917d3b6c2baa9a9ab0a10f49f02deabf3b3bc9d9ae75a4f353867a0eda2a447d27a2ca9ab1163d1092ac54d4d542a538673b9)))) (k 8 23 0xa6af2aaa954515a1849b529245370a9eaaa4d53d53491a6ab4a9a929da4ee24211369e8c24e9dba15c722314ed4f555d48bd3b447d7a76a4b895057128aaa94a85bc8bd2149eee5a2b083950579072dce25712f4329126a9ea8a1f4a5194a2a7a4d2f6f227abd134137aaa524ac44d4915553d26b451ca9a5e52515452a4abaa6aa68629631748d35a28e712b8a84aaa7a5f45aa8252afb452c44897b5d4f6f22b53d24b842141f5c2c4af49d4884f57a3150a20a4492b0839689455c5422914f4ec77c9d1392a9a4d4955d68a0fa4dbca7a26ae0a54aaab4b52c42d4ad5f493aaa6ba92aaaede4234659192b3d708c8d758d505855f479a473d49535535132e2be97d48f0a2babec7e6aa6a7bb95544f4ed46d6a2fd8a85488916893d4955522f4548ca2cd54d2f292a7ab16a54259))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 0 238 (0x201004400000000000000000000000000, 0x15139c4009000000000000000000000000000) :=
(br 146
(br 162
(br 139 (k 8 16 0x2aea1b6cbf17eb3a26c52c4a197e97b3c3ed76688528d6c495abb31235b1459a5da6314ab2cd277585792ebb6d96f56c5dab6db4bd8e17656b4c2b5a679e0d5756d7e67bb436f1258cb35f4af21c21d4abea44d73ae920449337152a26d32a6f21fcc5226d39c844962a9153794e6831f286114992e2c28d24cda54108b39344ada8647be54a13e5898abb2d4ab1762fd8ad318ac7898525234331541578bf344db33e4ef7) (k 8 13 0x4ed5f7ba4ea9be54124e99cbc5fa4e4edeeed2a2a48e92672f63a7e29f51342a9a735f2a33f55dae4f5337789e9329cb5cc7678fb3bcae9f268a949ba5677abc9caba57d95a48bb7cb5def2327235d6749c93aa269d04a0d7de634457d247495ed0d454115e7d292d0a82911793153d656921ed573a4a9686a2a0b5ceb91836ee2e9057b4cefb8de45495e3bdd3512fa7b88757d265f1f13749ca8ae2c2af2eda6899a4eb78a9a8da42bea2a1de499aa2e99782a6a2d755ce94e6470f))
(br 82
(br 137 (k 7 15 0xae9d255c91287993ae7e574c76367647e5b171d28fb3299cbc50ef2c6b324cbb450d3b4bd33ae89fa5e99d76e20b362af35d2d58daabe427f3b7ce2418a99cedf2a69332d65e0bba1a4e9fbdcb14be2e32258e345576da43e4b1264e94bd2d8f82a98d1843d15482f92c4993a5ee76d04266f99daa60bb6997ea19a293bdc4698a5c4a79154169c7e2f39) (br 117 (k 6 11 0x15e4bba47dcbe2e91b14083c5aee5e4bce9156bb91d442acc76da4679a8231cd12d4c59782bdd2c58bc7c48e1e8fa2eed0ef4e64733) (br 157 (k 7 13 0x297a95e5524c9d2689f34127f3918e77d24a18ada449cd5cc7628b4a72b14bcbf5e55b678adafc36d0626d7656d0c6395afb7b8ab98e48e35bd4b49d76c5c2fdae7789b35c26cd17992655afcef7b9833dd9e26cb333ddb1b) (br 147 (k 6 12 0xf736d413e4ed1ee58855768ed2d4cfa49d27c8f79ca83174cc16a2ace5815466a769497c86bb2a4cb6cab33e831f26a749439788be36d21b735344ed45e730f) (br 107 (k 8 22 0xa8a72a4cd4525859a95b1f5348fd04f91572d4c75dcee2989958d365695195c8c2a5694e66b0f0ad8f88fafd8a67c5c2d49d5766a5253991a827c8cf3162fd113267a9a2c4c516958ad44ca766aa0935799f2314cf8bf1c3e5359cad215a95c8da11d335a88e94e4993e683bd11f524ee5fa564d895d7c9933d4d91a827991f7c91f8becc2931f9a9f23e6822935f3cc9933e462733587854c7c58b14cf8bea49a9b68f91fa09f2185646babcce54d5254191a1e50ca911f5fb14cf8be7c6157d5e5654b54d91a827ca2f9526a7c8c348cdb54d4d504f33e462c5ca0f34a9aae9feec9aa2e91a92a0a5ba93b92345d3656a578b1f21f335117549327cd052d3b85dc8d174d9353e57e56e0419f1f9aa36a6a821771f272c533e2e7c82cd62519b749264e93e467d06474f) (k 6 16 0xf354ca09f2a4cbcb8a829ca862499750f1a4e6f633ed26396b171b667c6c31d35a4aa3231e6a8a6a9198f0f3bc678995a53987a362f27ca72c533e2ec3))))))
(br 72
(br 137 (k 6 12 0x276f747c4e96218f3d5d9712a58a5c5418fcbc2bcd37b912204c34e9622722eb037d2a5762a53962c5c12d8ba76f722e9faa6af4bd76758af54d273dd9661a1eed) (br 117 (k 6 8 0x1772f17668986ed0a9628a0cf576999db231e6316462a5495e54197c7c8f98aad82a55ec5a5861b15d317) (br 147 (k 6 13 0xd333c2c4c5604da2833d156b14e56a4e53b353e432d9eed27213e69956bf7b8bf50ca1ce4d7679db174ccc48ed56da51b6d245e730f067cd672505e6505f215567cd4f3a48b1d26a71f) (br 157 (k 6 14 0xd74dc7b99e9ea929ccd4f928667bb415ac7314b128cab3ccbb34dee678a9574795e467afeaf91ba7a7f492922ca6aaece4f9505af23058b16ca2fce9ad827d8f31d029b48cfb7b8f73ecc733ddb17) (k 8 21 0x26af756c4bd7663bb4cf25e4fcf99a9da3b4f99ca8238c7c33e2e7cad633ddb1b3bd0f2927cc8cb19da978c755d375de468d85f9f6cf8bb0c3cd1f43e6aa09f25753d04f6cbb16b535b1d254d3e541918cf3162e48d173e4c8cd48b9f36922f611ee8fa7b41de96127b2313e4d54953647d150491a3ef33e517d996157c47e6bd123f410b29a8a6ab763a4a8323246f919e8fc5f3e1494f66b1f23f413e45e55d9cac2a088faaf63a4c8c99a7a91c3c315623c90e5f9d317d481d363a4c8d4145c54be72a4d4f35049a9674fe927cac2a091f506ef2318691c6c91c3c5d99e8f90e74c5f162928fcd5410f226b63a493d5de83233e42fd9e52e3e62c5f0233cf346d0f3e467a3f170bb33c3c9d29d69499d36927c879b0c8e9ed7)))))
(br 62
(br 202 (k 6 14 0x5c4811645c4f24eceb49d120829d1e4895058246869205422bd63492a2b0879cca8299123234a1a48b12248d266824bd4d50523a8ba4b8b0aa4a2f691461554246949585414e932f9) (br 212 (k 7 13 0x9915451ac487a749a8e2b53bc91a368bb0c7c9869b1395a5493a66a4d6821d335506463162e7cb5c9ca92a09355eced8b89abdced8dcec2d335a8ab6768b335d5b8b8aaafac0a93353b474d04f98f855672b4cd5174be1f271278f98a998a336ddaeb) (k 8 20 0x17d664a9a469d9db395a551058d7e7be65916148fdf54b133559c8c8b72e4962991325096279226a25449dac45db4861976629635174cd4589124c8a8e148174d04b0aaa2775d18b55bc9914cced264c5b4a82f9123a8ae2a082c89d3b4c534cd4554d218a812c8f37d0d34d06d274d22c8f2211123c944a6b8abea6a2aec2b5cb244ac48fdc4589822491b41a4b72535a1506f2292769124cac476e46d2292a6a76f30eb8f9ef17282a8c8dd218aaf30caaac6a0c4ca09e72718ad77ce04beb1a4d6d23e4ed4e6f23a45d264c1a0935a889d1d2b49f34f1f261a6c91951664655066a7cb5c9a96a3dced8d949506473b2469da2e9a98aeb1daa0c4f03d1)))
(br 52 (br 192 (k 7 13 0x43c3a5699fa963dd6b49d7da48d749d49a1a6f170939d7698b917a4bb415f133ccd730d274b5378bbe43cd176b9865850f939d7350689da49b48d72d8da5a46da48831d6bb35e2e3dcd73be273b1896b9892be76759864486099e5d93d55d525ab5caf30ceba49f323) (br 222 (k 6 12 0x24f655f53554ea48915b9a9daa9a1e4d5378b9174ef2b6922eb4be4e91232473b4d6c3890af4c9d26298253d6349cc6ced62449d739) (br 232 (k 6 13 0x14f5bd554b5529eea476a2e5566a5554d1572b6932ac6a7ee935291e24b4be461a4e1b5a5576d245d235aa663bdd74922e769f23a48d9aa4739) (k 8 18 0x1333e5654f52d2a4758eb4cc7f4e8bbea8c349ceb368651d4810fe75a746d1e8aa48d1f4cf4a5c65b4925e8b891b5d2746d17a49f3996844b692d2a1f9113b6dad624e6d24e7f3ae9389157d2a66758eb45d132671a49cefcc83fa4f8d4fd993af126261f611715256222f1335cc336949534aa1da62aa4a11d4991eda41d66bc5c75a9e77ae7232e677c4d524487bc5c931d7234ec99ab653d273ae3e7bcd45566aed9c88d104892d43b5378ba6a91d85f226a5ad54451ef5d614b1a4ea5a5aaea6b61c4879a57272767c8b52ce462d62ed730c5aabc91bae922d50f27a99b0c58cc33ce6a7ca2ed722eeb0a7bdd3d8daae969d699cec97a2f13b886b9873536ced3e55325f1326b0f0eb44dda44dee67c5ed3a9)))) (br 42 (br 212 (k 7 12 0xf93a48bb0ca7a1e8ba1c61a6c919f227aa9165693e66a3162ed71ae7799e39986578c335e2e5a5571b4ed8dcec5063e9d9418ba1f2717da0a7b1314152562c89d21ae6195f23506a23a5494e8312674924751d2949cc89d34499aa65b95) (k 8 17 0x1615f5895e5710eb4ed0460942448c23a9626299e76a6687da4286f2c4862b48f24cd3748df23dd1f4ce9226749a6e9443d86123bcb12b49d30f1e6a0c7dd693818cf333d5274c8d4d505af51179a4a7a18e75de682b88d73ad27a8cb4b497f6396a879d20fb7b9debf99f2313ebf977179d90f4ed0e43d863cc79c5d1f22f0f9391b43c4f4b154858d25893c9412c98932a46d05d32319f170a4ac552b489ed25692ccd4f96b8491e4a18d7a0be46d9da77cec47ec6bf8c32bd766bc5e27810ccaa4893e6c274941b4a5a585916167a067c8dae93aa5693a489a88752b4b0a7a3ccaf35e8249ea2a915259312bc9e49aad2274eda0be418ea920682e9c0a73bd)) (k 8 17 0x2b475a74b529a9a9a63292d15e75cd53dd49133ac46abc4091a9689d38b5e824d49b2bceb3b54d065505576b9d723a8913226698cb8908435d2744cda44ac6c2a924e8984e96b355842d5e74144c4e99e62ac31748d53991da4d71206d468eb448cf389a2a9a092475a2622682589643ad2335ca6b329adc552b09e49a875bb4f78b93526a3cb5ceb45e3e11a5055211b63534923cb5c6bb0c2d4c16b95e63a2e77bae474918e5f8bf4da4e2d4a92355e619656b95d5945fd35614d58af917e5aa9a61a7647d493de2e16ad7544eb30e46e9)))))))
(br 150
(br 137
(k 7 15 0x3debe2eccb31ea6618d73bcc79db84938bf2a4e19b8bf3bc3acab3bd4324d32c78f89eabcbf588b3986af2fcc75d8c347d713ed8a2867089ed64e962b1e672f332bf97197ad635d6326662ad65ed45a6dc6f25c4db5af127485f976f736d33b08e116537af252b1452ad6f79cc5c3dcb35484493236d531717f3bb88549a65fcbc6197e95c9d1f3dd5317e7bceeb20f75d98259aa682ed)
(br 139 (k 8 15 0x7ba9a97b3b41122b6a9abc8eb49ddb39312bc93224ef73b6727cd54385277b9db61075ac4dba3927769452acc77bd2458552a09353869230ef27cd6cbc8a59c8db2c4a7b168e3e6b617e63aa6af2be2cd8a9abac7ccedda584f999cdc4e4b6d258a999eee92a6bd8d3ca99e6382c4c5528a5244b19a9dacad24a4933892e3795068a2ec5daa535176c56b874dfc612da52989a4b02b8b14710afc9cd5d60eb58a967bd24f95fcf30ad53e927ccbcbaa5f410ca568a1a78c7a4ce5c31f) (br 141 (br 81 (k 6 14 0x53d5f6d0cb2f4c523ecf3bcbf93a449b0b32fe4e6d976a517e67b0c48882528993ecc39a9b63ee46d70bf3e66e5c4e9544419ecec27a9b9fc5f2bdae4ba5e2ecaf7b8a7cad9e4bddee1) (k 8 19 0x5f93654c9ca5384609f6d730c1f676936411a455939ae6192f3dcef709b42a72735d4f3853b9cb024eee21f36d4f68249cc3a48aaa769ece5815e4bcdc47dbe4e9312a694335e82bc8d77d98668aab49c6923272a0a86779af4f1aec305b53692e126f3b29a4dd4da4c9faa07dbdd769b996e14bccf3bcbf30c9ab5d3b0bf17e9b9cb0230e9327e1949504aab02a4c9c74a6f3b19662b8462b5c67b0ef60efa7abc9b196e117f2730c5f986d7cfa446553d54e3e67a8674a6e778579524b904551a49b294b2a92c08fba0a44a6a92c0939a0ec47797f9f938cf6194d27a749df231f661cd5ae49d2f4dd1f3ec9725e9eb3cf73bdc27f)) (br 147 (k 7 15 0x1663b4b3638cb1e6b3678cf31462b0dae7bcf44f4d153d9e5246bd3d8a7bbbc4d986628ed6384f9aec5779eefb14950d392825d6b34754dda1594e549a7d1c610c1224de4f53341147aca72a0bb4d17984edb555565811e7495445aea29ca644caeab2aa2610c274a92d4932a8d046a4bec9942ed151a39b6fb9a86db1cb319ea993950cd76dafc2cd9e7baf5f31f) (br 143 (br 107 (k 7 13 0xc14e43854a59be4e90e95ae46a9a6a2ecb32fccf1b5f250c7f19e5fab279a72913ad45a09532a33548c48d04ebae9bc2fcb333cc12a5e63bce12a2a9919513a5556a4a19a8911a4e17ca64505234d4acaeef9b59d2bfa8733) (br 117 (k 7 16 0x3440ef4f4acde4c9da68d1c689db674dc3a56b32e462ae5e6db1c1fd43979e670a6a871da43a6a18b2f56ce1177234d58e9b9e68f0ed1da68abe5e79a5c31c96bf9463b92f385f69983869e95a7b4716677378c7305da9f0ad6398a4e9824b9464f8d157966ef) (k 8 16 0x5043bef2346b2a4cbc97a6b9d64ca0e243b4d197a469adfc769a2f350ca1a46266824d5492fd4176854aa32f3bd436894759c31543378bd33d32769a250f869128662869d1c7bab4ff8d181a092f5aeb22ea74a5eb5d6541a98876787bada699ff2b7b2a2a4a87450fe9a99e51d2f5553950dda68b1c32cbd2ccf32fd433f84c9d35d51cb39a98aa3a7abc9ea8a2873d19e4f9ef4f378679bc3ccef2f4cb27471a08a691c3853cdecf27cf33ded6639592a399624f95c5390e29ed05323dc63cbd433ce6651ca3a6e24533bba8a3590639cbc43aacb309d295761b5335898a59b3c67b4cef12f514935d95691bddf6e1))) (k 8 16 0xd74fd2f3dc8b14f59cd76194759d1635cc751e6658d4553cd7679eeef28e2cc571dcc54cdde53d3b186b1a9ea2a7747166a2abd9e51d6129f2f3bd8e4cd411e661aea30ed74f2ea798c35e673470c2619333f6b8e113230a665697662b5def3d05593e59d1d8a9989e94715d6253c7397b854513ac3678cf525895342eccfba95928ed6a6d3d7f5dc5ad4d33e9ebfd9c9ecfc6095aef6b8cf3bd8e3853d1ae63a8b497bbecbaa9a31c9d98670d1d9e1d2a6d1dae35e7e28e6b98ec51aecf77862a94a0abca09f6e127e4cb5def2b))))))
(br 158 (k 7 12 0x4895f355149b98e87857976d73dd3f28b0f9cc8c87a772f15e63939769ee30cbf33ced272c587c9cac9519a9510eda79a24cce55e4d4612b341265ae2664c9f73970c7c5ad866d8c531cf71a31f4de8e49c999f64e9a6e197aa713) (br 160 (k 6 13 0x45d2316d44ab268c7c8fbb4b6d344ce274516da2a3e47ddba90664c2a8b84992263e6893b8d8f733e2f5524e76a4761021d4a54932d717e63c9c2ecc77ba5e44aa2e18f91f4dcf71672730e3735) (br 162 (k 6 10 0x99cacaf4bc315333b66e7dc8c2fdda5d937a3a66679ef1728eb29ee99c4c5454f3b533958ed1db373ee461db2b48d373de4f35) (br 164 (k 5 9 0x53d3b1519a85acd5c2267356bc7c7d85a9da999f7358fc9c4dd333ed1f9a93baec8c7da3f17) (k 8 19 0x7b99f1b4cd0f1ef1748c62917565ae1aec5d48c589c7c3de2e91d8497a2e44d177b91bad91350cbba5eacb863ea8d5458d135663e18aa18753155970c7c8dd6d51aadd48bafaacaa248c45dae51cdb566271faedb4316266a5aeac9c21c2acc7d1baaadab0d9447d3b5798622e8fa569bdb64eed02765da94e1566a2545da35e670f51e5648e6ea1887b865e4dcf733c76a672b9392b50cfb8d851afcc531cb31855d555a78b29da5ad3eb2af15993a94ac9593e93217659d6666d70c5ac9ee978b53ef2244b849394a4c9f6265af890b53ecedc8943810bf2acfa57533528d7ac863d3c99579c3518fcd42b3514ce568d8566a276a664ce272b133556272f0ed4ce56a7a6e8992b31462c4f23271ee679c31b26e99c5e734d)))))))
private theorem closedC1 : ClosedState 0 238 (0x201004400000000000000000000000000, 0x4039c4009000000000000000000000000000) :=
  (br 136 closedC1_1 (br 140 closedC1_2 (br 144 closedC1_3 closedC1_4)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x9004020400000000000000000000000, 0x2109c6109400000000000000000000000000) :=
(br 137
(br 118 (k 7 12 0x2321dea63e479265635561647d219da44233274cd3b2ad2347087949f23e6428c90b4ee122cb1948936ad0f62330b1275310e3e957473fade24cab4ee7e29b3b54cde1467d164ad2ad7f2b27e1dd9f63c8f4fe76afaa654c97498a1be5192332d4ae164b56ebb) (br 124 (k 8 14 0x47d3316f1f50e47d33ac9bc22d2b4b91f6b12229f1d4a57553472a428ece54343d1c26cde2b93f4391f2867d1528ca44b7a7e8fa1ea62a519c78bf23d8f21c8f97f53c191d4fd1f2873bbb88f28648a12464e753b588ca72a1a443f91aa19f68e9309b2b4fe6397e4788fa3a869f458ad509acafa2834f5bd1f4cd532829fa677727a5ae669fa835f1ca8ea5656cecde544a946526ab2428c8e52b6661464d9fcc72563a95abf23ed631f3f5bc9592256afc8f499214cd0d1ca3a9f68f0b0ad265450d45555485314e6a38bb23290ab51d438bb2b536b7) (br 148 (k 7 16 0x5ac87256a9a4c17f6b5650a4676247d8256aaca9a424dadc54d2b43d1ca393b51c8f5596f931ca5156d90a578907f23d1fb585fabe93a9887a38b51cd6726d6f7f25690893a9a8e4856f4d1cb392d62ae0ea97b597cb729ac79de9e29eafdac969528113711cabbfa4cb723a72aaa9587da796f4d15a72d0cfe2ed1d0fa49b951e4ad432b57f0b) (k 8 15 0x2b351235392a459c6454a728c8993e8d35453929f1943d1c21ea2469a623f5927a95dad532ce7294248d1d520752c6b35f6255351c58b1230a04d211e8fa7ed326d5154e7223cb313695ad632ab12615658dacbce3d4715f4da4d521369321f52153792c8d227f5134e733b056cfd0d22a429cc6396a5f4c8992867211e6f2648b5493f2d5338c84544d0bd33592a4bf349194dadc489ca2fcfb282a8ad4a0a9a1c8ba409f4b75482fd5fb5b1e4ad3f5468e595514096f1d2568e8bfb596f2d0a2ccd3f4de3a626570d4c84fe3a4d8d248a5699136b5166a6a86d18c85ba7f2d4f53b4cd272336325abb29eb7a7e5fcae130b))))
(br 132
(br 142 (br 91 (k 5 10 0x1325f9533354cd32cc228ea2a49942a2a731f618c932ce3e86a328721aa7a329b) (br 109 (k 6 12 0x2155721a8cd357507f5594628e164da4485a32a6a72592f22c89b489842ac9b489a428e4e8c936c11614e64e4d96185a841150a6093d1f69aa9) (br 172 (k 6 13 0x996c4ad305935d5614e47c8a7ac286c0d2b4ccfb3790f3d9334acfb49cbc1d579ba93f4bc45b28753e5515a8a154519a2a2aab24ea8a324d8d22154d54942cf) (k 8 17 0x13f4dc9fc64fb17e59cac48952ab18f531ec2f932a8a1c43cec29aa95451997aa6af90e29aa94649b6791f4bcd34dc55cacfb1f6871a7531a73bb589daa76bd09bc859a64da32569652d45195675455221f48aa44b226c3aa2a913090b4649b6089c8fb2915a993e49b50856a14554549126d5214256956d342c4890e60a571912942a2a5aaa486a5656a6fae26f3f47d1923ef94349ecaf8a17ed35ed6d57d511fc95c650b1a6859f497a6695a1656a6f66216a1122a9d0a4c97894a8a96cbc4fe7a8c9f69593fa9c2c4987f16d4d3a8c2ab16395a7ab3ceed62a29490fa6a8b2f57c569429396a54cec4f68ab2aeb0bc793b2570b11fb5d4ca9dfcb5a177527a8cd374281)))) (br 124 (k 7 12 0x244a12668aa0943284b33167a1d4ed9692f28b3b18a54d65515052d86cac5ad3d8585d2666f27a95a1a9ca4cb797c3c1329cdb442e768a2724cd15659e8852d66f291432d65e2727f2d6be9d9562d5524bcab2a58a2d56f1f) (br 118 (k 7 19 0x13d4351526f1947c8ca3f7109fdacbf85aa6ac96b10a595d54930485d868250e524550d2443d14e4896a5997cac28d0a2c2992468a2458ab2ce422b2f4fc6f33e5696a7aa6a7294897a7f2b33cb75361a29a9120632bb08a9fd1949e5e5b956a68b79d897cad27464bf859455d515168a11b8b72093b42c962a91f16f2949c7523f75455192f91f49c954651548885d0ca146536ad) (k 8 17 0x4ad0f25a4acbb4e50facaca4554528a5dbe927465024996e26c9c939516c6912872b21aa2a7b0f6dcbc3ed431536d9a6a1c652d9792f93d344ad396dd047d8a92ce5643c4d9afa19532b6dca4ad16d5f632a6a8a2e27dca47da53155684f54d48a93272f262cbd432868aca519b1897a764fe869bca44f62b2d1494fd433165e9bc6576286a2851d253f50d5d5367b2f4dc5367a9bca61e2a2546e2a09712a297d04c22aeb32842a78550e259150c34cbe53453142325d586fa49aba4bd436d96b4bd4364652a4c5462a8650e533d27e5fcb6570b))))
(br 142
(br 77
(k 7 14 0x25e679b737296999799eace4deaa4ed37a79c70f13b33d339ba9ef91331cd89348b529c49cde52142815ccad4cc2c62d335ce5e4bd56afa17030ada7850a9e7f4fc49afccf859f21032f566072b14d7c982a89522824ca4d592dcdbb987515712304a94b8a9265030d0b75a8814c91603a8dc855a93245dcd89204978690d204972395b19)
(br 62
(k 8 16 0x6daa52922a589693484959ca14ed5294c2cf926b0f0956d47cd1535096a22d4954d4815889a4e4f9308f93ac3410b0d5f8a93e6c2565293e50f454ee71d544d62a42d39879f34f069c54d2c484594f15548b12d6a7ab3154ca52545f20d2549f2ab33caccbe0633cbf189a8a2a5890299155a89558a962a91732fed6abca6172b1c65493b2a52f9597e5e4a94e45893254aaaa8a7238ef32f152db8192f4ec937c8accace32fe2a87c7c14c69625292a499a785891ea9266c222a58a6497aa5293b858852994a4cafb)
(br 57
(k 7 13 0x47d3f4ad4247c0d152b224d035648fa572db58cf4ed0ba7a648b10d42c936090b5197645a9c2661a8aa17410634c89934a52fb1b65589515297624812b5153786fa08f9308cf2cca94581bd42558a6ac8ee589a442aa5f60d4e52153291)
(br 52 (k 7 17 0xcf16a4590334df79b0b319e7a71a564be3fb12c22c89445c6445a83393e4992327d8a12c5b62c65e45438ad4fb55d64b08ab8c9445aa2a42aa467956bf206599c615527f8b47e06a9cf4a0cacf92068fbed371630d29f19ac88b50469a0694bec2acdb59ad4ce87) (br 47 (k 6 11 0x478c63fcbc154758693b47e1e7da2a931522d48b8ca72db21e8aa567db3c7d8854c8991d6330b0b510aaca65418684c92f53d64254b467818994a62a126a7a66162d6c091e994a5f687) (br 42 (k 6 14 0x40d1922c4a55924d8245976a7126aca067cad4fb13d2c6063aa1e1bc81a1e85cf4aaa6a4d0deb11d6662c41c67a58aa4593e56a4350f2d50b3083ac64f92a5168a89eb6a26a2a58aa5f691) (br 37 (k 7 15 0x11511e95a3e4ad264ed0323d1f4ae5aac88fa7a644353294a73412568692b8ca067cad485a9c33c8f4ca52fb14f254972c4a931cad454dea08f9504c20d4e52153206a38a641267a588eb192a454be56a26487aa5f691) (br 32 (k 5 7 0x5a90aa92d645a4ea7c64ca8c24596af92524363229df287) (br 27 (k 7 14 0x992c453a820e2934cc3471a9e4fe3233e568fc0c4acad4c8b749e53152324cc2cfb132458755a837a66a3b3d2f4ad1f818a39bc6122d412661a36d2f33d3b53e1e132299165aaa62a4646110f49a661610a56aa5f691) (br 22 (k 6 13 0x585391c44aa2b4f1329cc9c549f29ccec8aa1a42caca0686a5f3f1022108a329353221a85dacd3625614be3242ce34f4fb47d2f466522ddf212f36e3f034367287) (k 8 17 0x67a8e97a568fc0cfb43d1542c5895a26b1543552c49f29ccec4c916309f72729695860a9c2c6329dad54107f24526998693d16aa7c64993e42ae3e86a3295d648fa572d282678189ba3e95a65298a847dad4f4ac5aa9f1907f23d264dd2b96a6616194ad23e85a0686a65297da1c8c95269a163e56a308e34c8e3a09f628e6d99e97c0cfb43d1542e9e34d0b465614bd39cf885ad46119e9912f81a1e8aa174f3ef162d461265413ec7da1e8aa174fbb886a2aa93e5399d8991848b3ee4e29c56ac29591f8192b858e35649186a649591f4ae062d5374ad4f29e16b0a5f192564dd2b85a3e4ae33290a7acb4249a8e5bbe426b2f36e3e5061a7cce50e23)))))))))))
(k 8 17 0x3ab6d3f97a56a4a6a859db1526e679c615b2f4ce17291ca4bd3f23db69e9da286c4a66695e5292a617212429ba52f94e421642d4262ae6a3959294d549b19263e54d9e90b4e4f9a1a670f095a66694e4996da6a26616265da10e4b8b52acad330aa99cb5f30d04dcd56f8684ad0e265370d7681a4992a5394dc353d9790d4852f7d9353ed418f94754cdb5049b0db86a7b2f4b51f818ed4d5614bc7693697c3486c0d9e19e9121c48989264ada3a9a9c936ed8c86d99e97c56524850d2fa24682a6aea97d24595a45aaa48a91548a1a992d2c4952a48fb4aca9396422ccd34be2a6912d5352fa48b234833a452b616d24b50d14532549cc7295a97ca4132209a30d48a6e13291166563a92b4ddca949f454a5a4ca6e2652b8692f94a6e1727))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x8001004020400000000000000000000000, 0x2109ce109400000000000000000000000000) :=
(br 117
(k 7 15 0x62a872b59c62c0d46a7109979266191317671a2ad116299162fb30d094f8b5a7c8fa7aa1c8c90b0d4e162c34bc58ced7e26f3f2fd131f65dc850d5bc7461871a9e56d1c5899c9749d3e1ec4fcbcee27cc34bcfe9185888a34a3b230ee7b094a2b2b2b5464bb0c71a0661a7d4e574a730c7b2132f4ed7e246a725c4a61253aecc54556ee1)
(br 132
(br 109 (k 7 14 0x4192a61936508772851e5b895a329ea5cbf16639adcfe55d2b07397aae95dcd934ccc328cae2dcbf30c2c42d1f63aae42c8f2ccee3f8e14642f8e70b4b97e931465b9664c92629a7d54942264a928539258a924cb3284aa2f841a663b8fa9722c45a8445942a92ccd228c670fa971dd2215251c9c4194654a5cb71dd36cf) (br 133 (k 8 15 0x2ae63dac5d48c2e2c4a76becae8a4dd31aea9a8edd41f69bdae8a8ea8624d4348e9a5254d50c9e256a49f69ba3ea1d154d2e94550d4d3cd9c0935aece9f95b3150c1a52e3b98e4092691caca896f37a29752b49323299136b748eba52519286293732b6628c906932324dadd23a6cbc4c6564ad5b53e528ca3e15a9329cb7a18f95c53f525434669a12640d1575254b7ae93f3463abf252a695f535752bf4318639b76c3cbd264bd1f07d9428197a3f652aec9aff294748ed0f1e17493169d89272f2b5935fc2e946c109397dd4a4af29996694a3298d36fa2849926620e86599a43c93f2e9cd6f3d) (k 7 15 0x152629c32f2dc93a3f3b30c24f2f30cb753a3e2dd771d2569ba7a9c82dac72b5965e13986a7b2f9985bcbdf613da5cc549435193ee9a5753d4e44b936c3aae9b8e58c98a9389b5bcbe762da8690a9e932a6aa49589397a6c9e95297b144daddf22767d96f2f276a38e818aa92ee5e51c352b47e46cf)))
(br 112
(br 125 (k 6 10 0x2dc5392a4f962609355499414ec197aea2c4a72de9a29b294d70a7710b5d9356287758d3c5d8c3538b12a53e2ed6ead) (br 109 (k 6 11 0x3eac49b116a9026cfa571de9e0578ca9ea32858651c7745a3c998fa6194285a2a97097a8c9b71a3e8592654b1cb7) (k 8 21 0x23e4e66b4714f1d14753a672f25e7b13153c9ccad1f1ed4e47c8c908972458a29d134be6628ea8a3d62c314e051a2d33a3ca4a3ce49cdd4baa733555d3e3d81cc5f26cdea72fca394e9f17e4fa8eb5cce5e5754f4cc7f11a49e5e8e9622589b37926a79187f20c8b2349b174ad44c478fe4fa4586e34ec38a9aba94d4bc9f9823157b24ebe62d274de8e4fa5f6b175a6a2bcd15598a528ca3a51e2bbf23ea19024ad1f49a47b112351d27b5931ba92ba1a5fa305f9476b2592b47d2691e5454a2a909153c9315954548df228cbb306338715aba8bab169b5d53829c9755d274dc976b2627ca328adf4484952fd7598a769ba874722a5d28e47c8e9e2876713c5d1e57f232a1afcb15352f9983ca5ea726ca12c6baaa24652b3ca8c8aa3a91162c161c2cb7)))
(br 97
(br 83 (k 7 12 0x10b031408434cafc42d294750268c8424c9985875948de1bdf27910a3aa6a629392b4d106a81339393e499ba829a326707cfbb1885cacfb24648df30318cf213693cac2713d19102633ec86a30a28ff4d624492b6528c84294624ca4ad3e4f2232a31f2794cb943ca5658a0650c49cbc9483a28a8c8cac61632ae33ec3aac481a8e3ac1) (br 75 (k 7 13 0x16a59b6d432de14c6526cfa2ce865f8c11e49f284ea28c9b27ca12b9293e479264a12ccc30b1328c91a5194213e279f472a7a4fa0ca1a42b3242978a6a18590b235f6930732049922c9f418992163f9e48d3e8394fe7d5193615451a6c9ec2d42cf0f28ca72948a32529ca85f2c5) (br 103 (k 7 20 0xa128c2f2fc3fa7c518464e2688f262a8d1a428712fc8b1ec7f489064996a24d661154198a5f8fa91588a31e48b05e22ecebf892915099c3c97e588bf4ae4e3709f1bd2224ca15a947372465250d50ce34ae4e20c91acea1a8c7fa38a39b89ba8c9b2cdca51c51c9d375a91c46410eae93a6e62ca44c8ce45be51d51845a856a57) (k 8 17 0x71c8c589f70b18a9f0db459462dd1c0dc8b47cdc22d6a428b142c933154610a27a4cc538c8b3053e5708b10c3740c5ba397c09f0b519424646526d622d4651b71926d261622ead49b71842c2d8a0911f45751a430b454c503cc2d228e916e34f99c719f213ee355e462c49338db66f23a24eb128cb30711947d5189128e4249e5e9f859c62ae2ba8c9126c992cdb67f2a29f8338473f8b6398f641ac522429293e51615d2642c7f15d5126f3327f2945493214455b68b4d95a454e324d3e728338f21e4ea49c2d46bf))))
(br 137
(k 7 15 0x38cfb26e9384991f2f6392f24d2e2668eb8cb1a6b6c12f1d49e5f5f25e9f2dc2a4994e472c646d9a63a5bd1c2664d8fa936da3e36ca327d62629773b28e0ff1509b3ea4c4bd364997e3f91ee311eb16d8db2ddf72918e6d96f2325e3168e0bb47d225898a9f31df69196ef9)
(br 77 (br 142 (k 7 11 0x4795ab123254a4c99aea1334d5d67a4d5215366212299a18bf28cb136e330b2464f9764cc86c8d4e50e170303054e6f27e5e2649f498994a51985869266462728cb1c7f6db8c1ca45aa4a35392e4dc3da7e49a17434bd399989ace471265a2cf) (br 147 (k 6 14 0x5a8c23e9169ca66a7b8cb72fc7f2c49d88cdad574e6522c64625254d8ca4a335197b3ca485aaa4219829998853aa6422fd2f4d468a5f3d4de530b) (br 162 (k 6 10 0x19f2f1c64bcdb38d3367ca52326ac49332d552595328c919a692f17f4d94c2c1c4996257550c5197f4d85a06f91194ce1642d339493742df2918bf21acf2c5b73b) (br 167 (k 4 9 0x4842dec660d345bd0e62abc2c71aae9ca76db) (k 8 19 0x99c2d293e5232669492658b6c4ae2a9e9c6b2a7618ee32a238e7ecf97851926cf64c67b8d339485396ecf91a0616b71afe99a073f135ce95a4bf135127a9ab0462a6b432a260d344ca93758593b0ce2fc95a8a7f0b247037ccc426a40a8cbac86162864c9a299c2e7612185cc6461633b48d0b2177509998a1b4d6d92948d037ce046da527ca165193d99a461273b19e81cbc51a7a97ca52313367be42a93f555872fcce60aea4ce9b0b98ddc4c521466169190b28d4348d037c92942c94cedb76d1624a59e919f22651934533858a91654d58e338ee4b96e4bd335aeee536cf0b2969bace9e96997aaf2914985a0723216678b54cd2671b6c4a94e3a8e55959e2a58a81be663631154a4bf498fe919622673b14e51ae699cbc39662aba9a9cca453c8d9e48c7f246cf71a0626286a3290b3df359))))) (br 147 (k 6 14 0xcf38cdb17e68a7271c7d4f273370ca3b9a2fb1594e59e91d0c98a428c8b1454e32429ab3e3a11ee30b59e9c6cf918b5a2d2f1ec8328cbf17e919667f1dc3fa5cc76d9492d254933311a3214761691) (br 142 (k 8 18 0xbf23d3725cc71f2549f45f9167291942c58aa6c60e246a3e7dd444ca733517ea942cfa371034ce8e7d9476848ccd6164c53d42ce39189731db65bd3c459f66789a308ea8a9625d8e585854b3cdb42cfa2c5a93e5194a4833b0c7219193e4fb2a4ce2fcfb485ca26471a8c4cdd467d647cc843b9c640ac46793e81a762a52985afcdb3e92c2b44d1d4b18c8fb7c8cf2fcbb2c5520564992d4f4ed359c85397658aa49ba9e71a628fca458a5339162f93e9545f868b3c9f23cceab8bf33cee1fcbb4b8bb1d58e1dcd153c38d469090b4d57e6dcc49097e6d96271c345f9c67dd0c689c6589b71f3e97c42e52254db308db4a4ea254db8a8a95883aa548ac84db13e4c952bf0b226632b1489a42c46f27335679269d9212c6164a4a96d81fd2e43097679266712e5fb948b4896e73) (k 6 15 0x5959ea6cd4152774dce56798b2f15767c8c2d7634fd0a3895a3c932597126259d2666a266ea2b58910d751e4990f365978a94643ca669b0b0a913319678a97d861135651d55d4f54d4be16f9)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 0 238 (0x1004020400000000000000000000000, 0x2189ce109400000000000000000000000000) :=
(br 103
(br 125 (k 7 17 0xdb254b14bc4ba96458b15da1c50e3a4dd332471d8589eaae97c75212631f346069113342d4b8e90e45a1b3b11d4b9762451d25ebb5498a10ebb5bc2405091e3bc84a727d559fa6e97c2c471094354253b148d40d2ec3) (br 113 (k 6 10 0x11d48c9b2a427cb73f850b0d6a24e915483389948a5727475470b3e42167919c8b5186721d2712d93c2d194889929c7308a15a5e344be21ce6a32d428e4e438de28e8e4fa463b03) (br 109 (k 7 13 0x1330a326d06133314dd225249926ca99592b72c9c2627d245524dd2794a331d24e94a3a25c93a8daf11ca12ce5624f634cc95ac33f5fe628cc249085194f27919271cd0b8ca1a25c6746429cd22ca1a8ca1e3a49d1d3e829cd6bc91d50c9d2d0e593cc51924f0d84c0c8ea4e9f88523a8710e93a4497a730981c7d3b) (br 143 (k 8 18 0x4bd231762652e9bc2ca0854cc52185c9d294ec9aa4609568a7a5f9633910b4b96a45a645fa5e58aa41c89637a46549a410d2daca6a73312bf9272354748d359ca5e9181c741234d672c4a86878e91d85a7693c6442d2f4e4232871f6b2259391f68f1d81a76f904293243a7239a5f038ea770d0244814b94f2f5051d48d5243a4e8c8a7a5668d9cb5a9e959a37509715248dd6d64c96f3d2fc518e64f52d206065d8a74dcbb9196f2f85c2515) (br 133 (br 142 (k 5 8 0xb528ca9465090972ed0e4dadccc8969ca994871249d3fb4a3335) (br 132 (k 8 18 0x1a5299ec9d4927ab6897e25755b553a2cad1928a5f93d2fe7e9993d5248ab0f314665e55d3f5bc9e97f339b9531615e4a19ea5ee527aa0cae4e4dcbf11c971ca95c9c0629ea4a63675d44893250cf4a2cbcbf0a818d464d97659a44b525e9ea8425e7a8ca6e5197ea913895d9d915d4a2a5b2f2c27c932a6a533d2fc736b05d50656142e53452b9396b153506572798a3224f675d45dcf4bf9be843e5299e89ecdd3f49ed626f6b5fe3cb3893a625da334d9e92bba97e28a9ecad2797a04939764be6e28e568cc8c4b87f4cc97465ca1a49b21d76b7) (k 8 18 0x5ba6ebb2a4852669725ea30a94b93e345214cd7610d2d518bb4ccb3cfc7716a4c9029aa5c4fe2aafa5a8cddc4d52e2a8f2bba463bcbd224fd339bcc41469b4f50626d3e52656132830d24ccad6a4ad5227a871f5377293d08f2fd6aa91e458e62968f2993953725a4f66b2b48c9c90a2a869f2246324acab8a14b94f3f4bc4ae8a98cdc72a560975089269b4a53270ae49c8e538992852e031f28ca521527eaba5e515319ba4e271454c67e55e5e9b93f4ddf2938bf948e6d62576b0e5b5a56b4a532724f37d084bcfc29e57034cc8cd5d372d727c785189728c995acac8ca4429ab55d49926d2e8325a8cb950227e3c9ca96b32990f243493491ca95c64b39629ea43299a853a6ea329f3f14f032068693d72c9e46c3))) (k 8 15 0x1354bd234fc91aae9fa6b1912b7692f4d61a8c869264a9262e512d9ece49c9cb19436472726248e1a7c9f411b634bd2e58d973384ccf445c664e4f53116445a5a72a641c8b52592b37be44d523cb8e5d889922c650e4f52b11c67099a19474f6564ad1993a5e872f8a399c45a472725c4fd2b51cde4664629c72873482d5351ca1c53eb29992c439bce614cd12fd2f1a25fa6b315549ad3c98a6b432821634f65541a3857ada672b3ec747ca6a978ac964a39514d5333d3e49acc63a04687f279c8d249d514d53253cf43c892349334f2aea393253cae4625ea3132b5868489634712c6f146459397296b23247350a79fbe632c314d4b472a05594e49ebb50d93a564c4d153d2b919f227b2f53d2b1bd238e893c8e3309))))))
(br 99
(br 133
(br 151
(k 8 18 0xb526456bb4932dc1d49fa8a0690951486c650ce39f98258c551e53f4851548cc42a9a63c89f5c52b1635453f98a5abb2b5374525a9489128253ab6621da910ea9b86c9c176a94a4a8a5272be4fa3e529998a09caa8be472ca56a8c818cfe5d6cd8f10f4736c812dc48a62391344096e571841f5ca5ba4d331307ca4475b88873141a92a62a4475b189eb0b752e6a1a628fe251914289a468cd8428626a4a629ea528cd3576314a898b4528b2918aa2bb494c5440932a0a533d95853a644c9a4464d6628ee50a44a2a9294a2a7d7296b5f4ed2dc3c932508c62656e8714254954a18a9989429b22a72a455b0907d18462c24ed4898713c39a9c9b0ba1a8e2a13a89b2848d29c7f15c7b21d760eaa89095146e4da4eed4ed3ee1)
(br 143
(br 161 (k 6 11 0x11d43b66c5c249ea42731099e97e90d8c4f4db2fe134516f84a433b1561cd4e50b842667a5f95b13) (br 157 (k 0 0 0x0) (br 186 (k 6 15 0x12143486c4c9e84d5693d95c2456a5684c743b67a71b84908692a63a25a91a829ba62d9a1c7318a5f2636384843a8c7313184c0c9bd4e4e25a993e498c262627a5fa9d092a5c36b) (k 8 16 0x29cb544cfb0878ea627153155e1227e2648a644a4a94663a9893d4ac9f848db70884cf4e389b0489875396123eced26522ad1695968224f41afab6ae95d49d8759d5b9fa6aa492115b0927a6dc745067a71c4ce1abec48992755ce144d0a2630923aa3d5d2744d324252744d82424769329156e9c58e3a938ad849c289935242ad2432b1c29ab8d19abe749f8a943529939292a4918e899304ad848a9285c24de261f64c8fb1d1194ad824c95b091c69ec4c53b86af9323a9a91d4255a958e171a3213fb39b65fc744392290c9ce12565697f0928ea0c4ed78909ea936349ebe19b36899279b843922ad7d8870fb438fb1d0d34c8fa5a9f71313256c2476a82a3b86af7f))))
(br 163
(k 8 18 0x7926423d0e5f89f518872f8993497910c4d15c7f2ed528cc747c85daa49889a8aa6472be4fa8cc4c7d9154fc8c9331dc5ada12198e2c5fdb7660978b1b890a7f314396f23cbfbb923476c64852b4754d2b5895d44c8f28cd8557a28bf9d86916aa91e4999385534c99be5b71e5191ca698f29989a441493ed855750d4d3066611538d527c9f68238ca327a90a92c4af27c8f38b08cc5ecc370bf770bf2586f632f22ca923cc9d4e1e4f928cab3089f254911194fa5cbb0f2a32addae1)
(br 147
(br 171 (k 6 10 0x99ae653dfc475299ea426d89f5f0af92c59aa90e5b8a772967484a32dc878ea3cb58365ba463e909524691c4c1165da1fca34c94e9f) (br 176 (k 6 13 0x1ccad23a48a827d3ecb71f6999a42c6917dd247d9c2539e41cb134fd3d2fed6395b65ba47092265fa6a6d96e918569ca9b4254e48cbf2189a2dcae47491309c699) (br 186 (k 6 11 0x76a62a09f7492a472de569474b6ab67da7aa4a63090a73ec95ad5525453129ced4c92b556d25454d54e136b) (br 191 (k 6 9 0x4849ead3550fbb3b3e9ea275127b5b4fc38d7e9995531535518bf4fdb64c52b436264a4e5908a4afc5aaa67b4d) (k 8 19 0x5f9fced0bf4f496b8d224f9214f5ca27e5fcf50d3ee3a95d347287da1a95dacdb8eb04144a99fade2556f44d213f876a1cb74f97ead14e4ad8254cb756f3ca2a56b193fa99215a52daa8b4a1291262aaa7d8d2b496b9484a427da1b1d4ae9bc51ca29d1d4c89b21c914255a1b71d27f2b6089fd549ea42e51f71d4ae9bbb2c62d35f65caae3d9f4fe7a4fcad7da268690995884a449f212ad27ae52431d4ae9bb10a94b471afe7a2d627d7d3f2fdb615294d34ad909294249989e9c4ad0d21a95d36ce21b5f4fcbf6d9294262690e740eb51aaa7e3ed0d65d13b190926537434fb8e9134f5ca4fe5657c9f2b469a7f5527a28a6a90b942fece9ea1a7dc752ba6e4cb783ca130310d7358cd338d7e4a855afc8f0d69f5189595a72d7c4f1fcbf6d9295264236cb717eb7dae2789)))))
(br 171 (k 7 14 0x931ecdb2264d6769f2dc870fb4396e4ecb721d353b53f7f09f36e269db1e5bdbc8e91dbaa766dd7c11f095167a59e3a2dd8f13e5bdfc8f0bca1a536fd6b9190249b1f6f899fc58d2344ce32586b4990e4256e21c4ca331d23b4527b0931e6d956439095bc4cfe21c5ba57134ec3e21ce1424558d66d90e47c4d3b1783cb850921d3b16e4cc4d3e3851d424264fb91943be9095bc4cbf3f) (br 175 (k 6 10 0x5ed0354533515312471d4ec95aaa48d6b536125ad7554ec64268a4ad7558555988908bf27c879e854e1d276b243238ea773f) (br 179 (k 7 14 0xa1ccd9f40c61d0ec7903bb83fa873340c7e16faf5dc9f7f28621cfec796f6f14e7696e9aa46df913d7b1e426fe9998fb5a7c9495a4ee568eafc95a5a5baca9d8e191a6a385134745fa7b094d69a4d54d47569394fbc4896d953b4d48ea129ad36fe44ce126b31476ea3ec7d8fd8726a769f777212b7a1899a470912b4f69a48ea2adc744f90ebbb86d73f) (br 183 (k 6 10 0x4fafc70a8c48d0e23ed64ad26c78935f92324d3f1336c5ad43989414cced7087db6e1223290d3491d86273f) (k 8 16 0xbdc4c44ef6c3a062671362ed62d6a9c4cfea1e3c438ed4d53eb5a86c7afc6d96e4651d556a636c5fcf48cd4cb7b197b554ad2ed9b3952b2829da6a44ea65bd8c90d6ec244ce14c51dba91317d531565fd8c8991d2eea6ad8fbb18fcc38e62e2b526509a99f6b1a1c84ade86242914acbb61d3713d4de521f55210e3ea54bf4cc748e91db1a565d8ed4f90ee108ae3d2b56e7a5fc26d73f0c9d362644c89afea69d93340e8636c27cbf99c4c4cc8f2fe277bb586dd057d5c496d945bced35212425b64256e76a6b4d1564990e3b5095bd0c439362fcfbb189f21dc284dae7f7f0a1c4e66cfa0647486cacad5f88e97f3367cc7ded1e554db2fcaac4c8ca562b6469da6b612769aa5694a3b892769aa564ccfba1dfc70a3b75226be9196d9da9ad34708a1c767a4adb62b52b5fdae7f77)))))))))
(br 125 (k 6 9 0x1134350912984a0686b14a7212948b729a9f15b1f5d91f27cab53c748f95a53b6c938eb8a88ac9d3b2be9dbae3e49e1aed) (br 124 (k 8 19 0x4351d2de52d9b5cd234f8cfa7c91a776f9b8a95f8bf17f47ab92316e99a4747a789f51d23136b79f9890f254d44e1465339788b266a093245a7c22d3e9b25e43a6ea32a4b713397a6e1a4972a4a1a3b145498b2969c4d0909da469996f6b1c25bce45aa672f89a331f11f17662c4d1d1ee8ea99132450926c71a1c7b0d3544a9264b58ea666294e84a5a909bc84a425d3b65e14643b849b42453c764647ca73b55703) (br 129 (k 8 15 0x6f2322429fa0d1c284ad27c7b2d68e1325ad1c7b8f9531334fd1d7653c7414f1d8fa6a62aac968a7185338fa4e8686f206125e6424d43ea124da9c54a7299aa29689ea1a6f20612bb0d2c4af216b474d67215ad330532e38ecbc4ac4aa4251c754e30879424ea2a4a28f64393d9ab857628c31a9c9b1ecab62c8c5096a22690cbd194d42d67234a331d718475c27519cad26d0953b6ca39560e32b5233126255b8498bae3e4c49b21ae14e451e1b2795897a7cdb28cab968991a42d54598a6b399184c65f234b49c9224c4c54f92f36cabbf95a95c9c314e150e5ea0c7e120ce489a7390952153e19d4e569e642ed) (k 7 13 0x10e5bc7422d3e54b848ec8c565a18e897a4c9f8f91f476461354ee3e9f49cb71218ec8e1a47c27e5f230b74ee4e908a3a829f2d53b8f96752d2191c35da48c9792f91a3f098abac3863edb23e16e9cd1d2f719a647d156d8549b7337088aa82b727c9347d2303f9372b49d1f3962a4cd414a51f49b6c8ab4e1313)))))
(br 95
(br 117 (k 6 12 0x9f4de56ed13f1f474a709f1ed539382d4a3a3bb63e0a74fc9d3747e6a1324b946ed9d876c9d6e146ed61899c9c93d44e344c4fa771f8ec3476a3e978ed29d8703) (br 129 (k 8 15 0x25ca74245588727cab53853b6cab27e6612748b6c8727cab58897a1ca749dc71d13d8e91d8fa6271cd451845c75374bd5158b0c344b5488913e853a65194d8995e4790914ccb52126f19618b394f6b36d3513520533270992a6d64396b48c7e3a24e12c6321cfe2b8c36b63c5adf48eb6ca784c2c0de4fc7c8eb8cb11765e38cb129d5661812d2243c7d3785be44f95a4d9274251330d6a4251347d462264da129f54d0b2b5a6ed) (br 133 (br 105 (k 6 11 0x2c53e3a8a31a4b12a63a20c9f2a6127d1621fa5e1d4e34f926912d63b49f5864e1632727e9e49e8e27c49ac4a99fa3e2c42c5da9f97b84425da3a8ed264931fc915884fc778ea656e87) (br 81 (k 6 11 0x9f42449a6a61e8e418931d4531ac834bd8cb19a2a707d29d5226c914c8c3384913ca52525134ae132728e544911d69a4dad6a18a993f6b23a4fcd64f3711324e91b5ade29e5f1f) (k 8 18 0x5d0d51347484a66ad2649b1473e50921e7e8faac30c9b22b1d44c8ec267eb51c21dd224daa44faaa5687544cb72a4245269f29c48ab49889f89d5498ada86a7ab3ab64f553a18bccf5134669b1d132569364f95253cae7e0d25490e5696e3a8c27694f3fa79131c2d188ea9d2b27d8662d314ae66a9899cbe273fa396b30d8354d1350c26ea224ace5b91330c9bc9913b5a87339b8386ef6310d4344e3e9714e4f9328492f1242c49b61a666893e692a47926509489514245392a48986b99c6670cf330ac9f8aa38cc333a125b136539324f0aa84cbd6a0db4a4a8aceb9cc5534cd0d47cd63a9333fa0c488fe3aa66430eb1330c26d86a9a9d2f27))) (k 6 15 0xe110f0d1c634c997688b0de55a8c269474bd62308ea3f96e9489f1d5dad37cc4c2a49989a8e61c54769f30908f92676c2626db))))
(br 91
(br 117 (k 6 15 0x1294c497c752149d1523a9392776c34948628b3a5cb515363c9f59d423caed3f76cbc5dae29cca62691a3b09) (br 125 (k 7 13 0x24e45c7d2f43421e3a94a7691a162ec43b4e5e25f0b29cc5939b709176939b625c8b176a59171f49d0f130d384a2621ca744e4ea38872ecd38f97c8fa5e429526991693891a268faecd322d27849274de1ae1) (k 8 23 0xed2ed2347cd113e5da469cc351d176f9097214a95697645453dca58e7e4f95b2724e69976a1c7c4ba761fc790d38ca529b9764f47ce6394ad9388ca3ee527cbb2b46e1cc820a6d325d271377297656a3e732acbc5d8ad39c4c5a83bcbc354fd1f5da54394e69992f5d88ca632f9f8549a73d47e4e1a642ab4bb8997e120d34cc8ccfe26939cd218e858e124254f58e3a970baa431f4bd2ee515a4b94ebb13f53e3a89a5ed30993b52e19d135a9134356f4b46769c9d0e1424793e12a4f1dd3f27e5ebb19c853952711e14d02974dc2c16a731e47f11d8487f439369711f8494ea985b6c34cb510ebb89a3e2825494ee149d2321c9b8688726e16e3)))
(br 143 (br 75 (k 8 16 0x56b84ab51c499214bdc30b093328a31e521959f48495afb3ac475157d8ed1c3350c14f4ad709532f07f314ed97a8ef9132245771d8184251d4392270cf493aba9fd9c9395a70c844352193c4c84a76899c32f2c68187f28c49a4493c8493c4ed775858549c30944cc5a3a5dc0d0d758628791a56926509769477c87d2a4bb8ec0c39485b598a3a9262452744dda26b4f4acfa122e55548551d353b5330b21aebab87c98a25a3eb865e9a8e1425da4d45dd7d472ae3b0328e8e8a0a52ed544e184a263452b86bae729f) (br 83 (k 8 22 0x2ed094c4057ab8967691c5f0ccbb849092ee460b348e13579ba62a3022d2f27d0bc3b3619a965652d919571d1ca48d0b84be4ed43843c74ed2130b0b543942ab39c0c54d0e9b86096a51a1e1727054c0d093b5153e48242e629391d2162c52b8ec0d27329f4485769384267a48e9f7508491ce4ad15aa92148b09299b0606e1084a8d3149c5aa1303438fa70b6c708e1266abc24ca3855afb29670a6e474e1315354b64627c95c8c4f92691b461a8a9157da12eb) (br 156 (k 6 13 0x1571d698a123b65e9aa46194a3ac4ad2ee3b0346470a628eb8d13119a3a76979c689c3410ea3899764887d22dc284a1af9) (br 151 (k 6 11 0xeb0a31fc8e899d7470bb34e2640ce32eec69d90b15d47370ed2c46b819c628c91304fea597661df642484bedd687) (br 186 (k 7 15 0x212a354c8366d3793a7e5dc2c49e17131469f976fb08744e8ebd88751a43031475dd2781a2a86a768490d425da91bac0ae9b90f0910f133843b712a38d656c9d3f2ee1621c7d1dae1818e1718ed44d15425d757) (br 191 (k 6 12 0x11334690a26b1a7e5dc2c245465dbec4851393c0c9da5276a46eb11334d631a70938476a6b272ee1644c76a66e11f60621ce1719d757) (k 8 16 0x3e47da173110b3ecebb5d1c7da061b886459d649c769630334ce33aeae99127859037090b899a67d90d425d6c12d628d0322ce538cfb4390975ab48590bb393b59d5dcb96744eee1239895aaec0c3595aaec2ce33aeae4a53b26a57cfbb5c2c9ac764fb111d3e606227471ad5d2b616385c6475094a5d614749e3a9a9da7cc0d1314633a6e5dc2c5dbec9da6a94947565354a50976baed7a71c2858e344d0bb3889a1eee4750b9390b9b89aa3aa9a470326e3595aaec2c85a8a70b8c84baeaf9d076d1d7749d2381893a8c7f40d3f2edc36bc54e4e5dcdd2385893a8d032edf6434fb4ed094a4ed48dd6043a133d44e3a91c0c35a8e56abb0b226a79c2e3212ebabe4c19ca349cbb8593554d0b81885c4ca7b85c67590d1da9a94715df30324e898bb9b9070b12751a7e81976fb25276baed789))))))) (k 8 19 0x4be7256a8c2a646e10ab30d2f408a9a7ec34bc9f1c91991c745192e5abb43f8e62d96a4dd230e647a5c95ad52a26e4ba467f0b691a6f4f13c8f5191d4a495aa4b52930d5894f51ced4d447509a794748ebe9fd34c7a7f931467296a54a5b7f076d3c9f57eae9fdd44b652266d254dac96a13619e92b12b4fd5294c74ad13670a7ce59084bab54727ce54365f0b04bab4e52bea7a7f2b4de164e6460d254c0d378e8a7c76328a89785e33a833d3b50b8489748c4dcbd6f25f0b86b6c86a122b4e59f886c7486a1747212ad206e597887206909169ec755510ee547881aa4c122d3efb02c69ac12a4b511ea30fea791f574be1623c5b07c33217734dcab81b8c4f89f86937436469490d4fc22e1a94a7a9f8e90d7da2aeb))))))
private theorem closedC2 : ClosedState 0 238 (0x1004020400000000000000000000000, 0x2109c6109400000000000000000000000000) :=
  (br 123 closedC2_1 (br 135 closedC2_2 closedC2_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x80000001004000400200000000000000000000, 0x2109c6109421080000000000000000000000) :=
(br 135
(br 117 (k 6 14 0x3ec769134f63a4c616e330c2be9f71a524996218afb425c2919866d9133eddaaf0f2226e14750b8484d9072b4ddb661a5c4a430ecf314f47740c9f8589f286997187930d8a4ad3d2131376a3abf) (br 125 (k 7 15 0x30e689e4431674af122891e2a4d14fc241329499c1f10d093949e2ce42f1e396064250d95a9c3b5265da7f0e212bb185a2c31214d5c284a3a68bdc5392668abc2790e09e3370857b87062562bd87b3b86d64d42970e4189ee14f881a56a727cf64989aa1ae1294b921a94b063dc9dda1c29f85b8c4b8e55895176897499c64249ab4470a6a859374353d4d51f877b8994247b9da719278724e76b455edb) (br 109 (k 8 21 0x58d774ec7f25caf0ce568849432b4650d4c4ee4c4c3caf2e086a5eb6ed454b11fcf7256cf19e27e5c5e30e68aa650cad31bf83bb172b4f43bc357f28531b980df0958eb6ed454b11fcaf212b195e95b3ece9b276bb8fe5783f8c63387f37bdccf0ce3188ec74d94c2c69dbdcee5799e5f1092a52e0a95293684a76979588aa6cbb63a0c279a2464e186a628f2ea389314cad626caf33d6a6898661c85b0cd147cdc4366676932265369393157d454d527126470fa9b3848d579571dd273f82ba6c86a7a98c9d1d67857b44ed4cd1e2e499a72e1475eee3) (k 8 17 0x9590689b1c8ea4e4ad86a70c395a26419e4e52bc8e83c9a241cc54548616bf0899e586bb12342cbba1ab6276a514548d3d85c24af143464c542d8630d2357a9e569b94309ccad4361a664d6164f6460fd442eeb642d3d436569bc24af4d92b2129b0c6958974fa4e9dc2c98a7686a8695c0d7ecf0e1066a9b3eb64752634463dac31ed6e12328992744eb6ed33cf60ed1331d4387e2b90c4c51da8b3c6f0f63799c81ad667abd3644cb594e5a8a715c9f21f0e57b845ad5324c5b5794acf958999a2539e4310e13c8864da26ed5d8218ce3c923312e43b547338ed218f2e10b598a932785b8c3b4b542656ad94e4792b56d364ad53a1a3a4257712b58c7f4d8be53a8787346169984d9095dcac9ed0e465790b48d2b679634e5772d49a93937a9d331764dc75c6f7))))
(br 132
(br 117 (k 7 16 0x2ec898874de3e36d2662856c4d1f26ddaaf1769715a4392e4893e1dc671269727d7661855c7c55c54c30ce624371ad2e4f92b4f5373baee3a314ad1371dcde5dc773d9864faec1dd7662aadc2256bb58d9756d0b4548fddc4719d672175714b4ac833b8859fc8f476dbbc2458a47d293147f859034e4b1cac830d69f76a3abf) (br 125 (k 7 16 0x85a3abb2b4990d195861da654a3f2b4363a2ecc3cad4970bdd2705289fc3bdd1f8e84ce3a7c9bc8f9a29f0e689a4d76ef1ee8fa162b90ea712342d1f7ba66ab0b0a7a33c7452a44aecac42cea9592387256d10858ea571f7b87d17cb926d2b3954edb10a6295a23a94a9c538cea5aecc536c9590e94a970b345de4b93ec311d47c93244e56d9a6af) (br 137 (k 6 12 0x315293b4bf31d1f1765f895b151f2edf261bbc13ed9a5d6751dde6198720cd34cd7e9389321c48a564716cab2fc1f4d63a97ed32658f0b18a31d27709db03) (br 119 (br 109 (k 8 15 0xf734d5723e98cac8fccd4331656d5752eee4cd4b4ac832ece62eccfa798645050d4d437bb266994f1ccc350666aba965b122a3aa6b589119dee1ef535d9392ed47998bbd1e96a1de45d85dd3cbccf5438ea62958f716aa716abb8c891214d32e452da241e74998ad8c98a8620cbb8ca3e948c3aaf633de570b28e4f5438ea162d45da96325e5694661b4d05950e3a51d435fd633a8a752d63418cf9c83abdc50b3d2327) (k 8 19 0x31e869bca551c3798c9327cb593614f435d9438aa6ec32fcab09f244a55d90e2ec874d9566197f032b65662a54dee2ee3e9ecac24e2a26d534adee1576317e3ed32b64da964551d47e561867b52c52a3a9b9984ba8f3352d761267b23ebb52c8fcae06cf2864d976545579584db4cbb678c399ca428b294551d4f6560dc731ec9f30c61b1cbf9991d49d2b81b848fa522536b0c593a52bbd6c9b52da6559454751f95be452aba72a7a51ca5969314653d1a241dac569a38f1333471e96aaf4724e2a28aad31e529264faec9eb965231543157524d1529275d15768907152ae3dcc755f0f459594724c3b92e5d2b46cce61b90ec727aaead64acd152b3e3f0b)) (br 123 (k 8 17 0x5391e4dc8c9ba3e314a913654bb5372331d2a6c3ae6e195a8647d3781850cad4307b21dc33747e46bb0a753f0e13e48d7787959a30b0549dd761de3e47aac4da7695956af12942d274669e868914753658c86aeca7a198754cd10eea14354326e562ea2eae2429199c9237914f8f8fb6c2868fb6c0eadb384c5a793eab42d1e9592b50c2fa6f1f6cd2735848a8695b6ccba86959bc874db4c8c976859363592342d539b8b19f53b314af26e56cf) (k 8 19 0x5c51f29453b944c51fb3a0c2963e9ba7c20d5f344a548ec663cac959065388f4d94f18a14b454c52d5fcd14f6171f09194b454f6172b67c0c9599e4dabcab1374accf27e0608385a728cb3e3e53aec4f8c69590b25685b3c9b81956bf14e95885cf53114585cac85a7a5fa5b3781b0c9da6e47c831072b6792b5ec3398c9f15c95cdd475fa4e27693afc8f13ca3a7a9dc7d8ed314e9e92798851d4f27a1936153790bd8f8f94b17c4b94ecf18733d4995a3ec749e16db))))))
(br 133
(br 123 (k 6 14 0x25634e9ee11a667cec28729264f92e68a1636dca4f94b5212acc734dc226cc73ecd333e77870654f5472b5f615afb56c7f29db667c9c36ccf29e4ed1) (br 103 (k 7 15 0x4f9ca5da57294d50d4842ed5225242c7cf28196aa09a24c8819f4993452331095d454998a5a9b131c38a54b5a227ac6a2b0c4d92915d94a4286a337d2323c9631e4d33952d94f154b3b09b418f9525222fd3f27) (br 99 (k 7 15 0x98a7631276431224f95a1ae56d30d3989869d99ce526e14e4da6f314ee0689823c4da61ca3395a4721d37718a2b0c8ca56b9232e1099a88f2a5a073125a4ca6713778a51f4b93844895b3b2664cc4c81a6d7e10e39a764cb8c5ca76bf4fe1c4c6869ba4e4d8bb1649126267226a2b95de0ce729f4ed29dc681876b8da64f2624c50e21d721c589124993b4b929ec638e76266271f) (br 119 (k 8 14 0x29c974dc53a8aa6ca5414f45cc653526aa38b2aaf192a6c6b39632acbf4cd2e187719876325d0e43097456c69989336cc3ab913227576889744d2955dd6a48db2eca78f853523a8a8aaecc606790918ca568aa52187294f5353e515a283cc55493e5191b729709472cf6311fa5e1d039882634727e2a4894a9948d4914a98a8b297599c29d32504c3a29455c8a092eb91e52923e9975830eee7f14a9198783709b321c9963d2389cb44552d4a5864a535a28b5252c34ce262529ad148cc4d76e5) (k 8 22 0xce4d95adb40c3c8ce36d5afb30c25a43ace3b8ce75ade81aaf8710e3baae75a07af28eabd2c5f4ed438eeb3d7c9aaad37719f64ed13292b495294932eb69889bed035d94f1f26e256c315ece25c769868fab4673189da267515c934f89f9381572d4a63e1e6629ba26770ea5698c2e4ea4a4c3987314f4d689a7dd653833893489dc9d9633ad4f44c57a38ce9ba7c19ca7b1cadc621a1aa5a68b0c4c64e90bae06bf)))))
(br 138
(k 7 18 0xdb4642c28c936db38ccf48c67a0c54d4d1fb18919865cb84db33e5a3c9a6ef09933ced9d84d6569db84cfa793b38e4e2d4994f63a4ed272445aa5634cab2ec9acad3ba7c745a83eb8cd3a78e32f25db6d4ee133c34e56eda984890e699c72719eaf12b2b5b6b9688a09cab91733b09bdadc6579a6538e334e9e5ac74ed8fbdc6193276c4ceb)
(br 140
(k 7 12 0x70ccd4b29723246f94ac4ce3a98a768691d12d8e97298be5de52e4ee30b2d8c7934cbccb5dedb172718db27e4e679334e63a11f26e665396b1d2bc5396ae1247277cbdc9d97e38e4e5da666394d2d5df13)
(br 137
(k 7 18 0x18f2d0f269c3426e72579a6096b8cc343aae5d92eef0792a5768f9c696b1cbf0a798751a398eaf81c7451d5e40cbb30e1aed48d291563b458ea2468ab699413b58a4d8ab93b8d5e4b8ed0ababac669a4ee35f97626d4149d330ab26e6632b4c4da658e2ec71956639768fd444c976999a27918e62962d3778afabd272fc629332645b3cb1cbb81be430d33126619f2bb34dde938c33ad5efb)
(br 125 (k 7 18 0x3c9871d484474ed315377192e5d94f1f09f1bc934d4db3b5c61c247ace538db93b8cb18e8c58fa464ddd661abc13670e1e3a55438cad0fd73584af29d3dc3c75b6918db484ed8f9a20712b5524d86b1d5dbdc0798ea5aa711d4b54e93315861ee539531d5dbbca3a3a6187c8938e92b6db8cc3246ed5797656d331e4d3778aae1d4719d2b1595a429db6a3ae4a92670f1d13e57976ed345ef0d) (br 124 (k 7 13 0x52cacaf2e51d47d2748c49c96de4b1315c65588e92696ccda691bbca28f22fcb18ea82968cf4866217e6f24d479e8e32fe6e2be62abcbf33e5693871af654a865f99e21d8f1d0c7a898b318f89bb1e4703) (br 148 (k 0 0 0x0) (br 123 (k 7 12 0x26eb92a539272a6a8b2b3b4cf176256af24295a8ab917695cec3be72a3c9db62949b2bd9f0d25696a4f230b94d45cc345ce1aaf4edb691c7c5588e2c8e31ac9b30e9ca3c47bbe7a0b59ee1d53aa87b1573329cb52663e14fa8a438729f1f959391e437ae4a91b663976959c6a717254cccb51c69598e67a661b1d) (br 129 (br 144 (k 7 13 0x12b4dd1f0c56397e67a3ea923e5fae45e495a62ed31533638e34ad9e4cd7e33e3e791725e54d4d4ed2c4f3990ed488e2689621c667de4679c6c52c51f13e56bb4f238cb147cc55cabc54a1a33e3e3866f2d) (br 134 (k 7 11 0x152709723d095a51598ea629c939deb4aa29e43158e7193e1e4c548dde5f91d30d9e21e3f7518a6789b4c84fa664e4ed2b49cf247cc508793bb672314bf5cabc50c9b4ed276d8af30d9e2cb592a5c32d) (k 8 18 0xef1b653d374ad8e4aca7678a7256cf77cc4514bf3ae5a4c49ba62af29db62bc244af1ecbb43af33167c7cbf8cf77a9f271365599e1e4a95d875255454d4a290a4aa6b51075bbd7338cd63ad3bb391e791dee50a73591ee0abca19e96b2aca8849a8f792e559664eb3c8cf57cf6aa2eccf0eb344f22b27924b125849151d3231cef2fd72e328a93aa33da1857a86c73bcbf04cd3ca75e4d1a88a52d4e59cb8c51e966da76cf1755946dbc8a52d4e59c952bb9887197e6d9d78f1553aea2c3aea2a4ce3bca99695f7917675a1c3bc57a38ef11ce5ab88f3bcbb33d0e718f8a8b8ca8c7ccf4f4b12a272d640e66727ea272e24a7986759a20cf20c9f4cd4712790cf2c69e5aaa4639c6588b638ae6571d))) (k 6 12 0x14533d3b36c69c741b7332acd31225590ee33164e1e461a672d7084cb8c4c97254ccc4e666791c6d38e9474743cac4d324c295b64db3cc59189c90f1d2e63eef))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x80000001004000404000000000000000000000, 0x2109c6109421080200000000000000000000) :=
(br 123
(br 113 (k 6 13 0x25a2bd32538579c25dda5f699c746d94e57c9c1e68b2112d4a69e34ca9176e18f91d4a5f6474a9958a94a4f9a1c5d231374f6528ec3c53a4e688a1a56a7ae5278bae294a4612bacd3c9929e3b15) (br 105 (k 7 17 0x11d0b93857717d3b8fac23be9ea19361c3294e6571717293a4225a9089b94a5cbb24c9f8bbec3ed7315649c7cbcaa25667aef1f7534ae3a1564fc75535264e3ec5cea71f4dd3d4ace19491d4ad439191f49dda50c9b2528ecae2f0911d5286b26d43b2c6447c95aa68fbb61211f092663a938db257175cc5453d1e25c9327df70b) (k 8 19 0x47c548525481a5c194854551ea911713648952fb8e89122e43a6c48d039ba86959237dc2d192a61226c974650b52881a468f0a943bec9b246770fb81866194a69770aec5c9c24b9ca21ce1294344de54a169b36d76a710953cfb23ca75daac9f2c6a191d4251f818879192315303198a723c7e4ec3340e2e29c972348f3d8ae23d264ed27475452c647d19a1c5ca1bec49a5654d2124df691c3c8ea43036dabc25d365395214e9d9f6858a7b99b67312252a4c8fa2e8ad0c1226f51ca52ac938ea17035d93eef22e1429b47c7723ca76d89982b8d58784aeeb1987a2a6e1621287294a726d762049b22e871de911c556c7)))
(br 124
(k 7 16 0xed4cd1f42cab2ec76d5455a944c52d28670cdd2b8b8c724cbf18e529271749e3a2bcbb2ae3e918af936af49cab2ed332a293b1e2631e16e30a088a8ba17552543c922a55d83793313157094658e5fbbc3b48e95570a12228ca4a94b0f3951f1223c8793a88a4a94a72abc84bbca75d8af42dc6fb)
(br 125 (k 8 17 0x4a53169c2c933b4ab56c4853f948f2bb3ac12f291e4a942576759c62a4976dc3c4c51d5dc2353d134eda6759571f1b66989488754c74e10469267134652488d33c849ca553175d86f5f4a548c8ea52919b6938f92748d1f21e8fca454c85da5053d4a52d12781c751f48dc6af1217689b498991e562938ed57a1e23a7094b1742caf7195661a7c40d528e95e20421d1a36aa4579e5764851715f1f42db6252848f2bb11a2a9c2af61a9c30ca72ee3a919b68ba160d329e8a708d3a5a4f171278bc751f13f5d8a799c2e520de49aecc3176a7145245335dc2e12ef) (br 135 (k 8 20 0x54a6cc31da85976c712626c8cc4dda44c8f5dabc4ad394f519485da2449742d2658afc2a5c250a262b355a49139b88529aaeaab510f2750a8df54da28eaaede48ba9aae94b290a924479214755351a93ad36509f8b94ee598830c9134617319e92724ec7246725652701e532afac97e47b6c27ac3acc8d0b1434aeb250ef250ed2ed227298a8acac6939c23857254d0ca1943374c64226ca1abe93b1c346b64d9b6af242c4aa29ca52bb8eb8c44d435d932455474f493242ed03ca663a769c2e35788a94a9126490a7a9cbb476a3b095f8af1c6c34fbaca1aaa89870b8c4c97254c2c54aee6213155537bc9e4b92a64303) (br 132 (br 119 (k 7 13 0x12d2f2968c23accca709a968c22eceb1f12bacad71512b3ac9b2ac5fa4e2a3ad3b4acab31e3e538a888b4528e0e789204f31523ea8a942454a49a55771d0934549b69895c5c9b4cd3b5d8bb2fe262ece561ca44893e4b8ea539522ac47a6ca76391f4b44554d2e97d23c9339a9f8907347a3e528dc4994b3b5d94359c935fc2c548eb0ca22d1448a9576e1) (k 8 14 0x93a26af2fd1711d57815c9757a56ed48e26939035f85fc7cbb145769335dc4d158bb4c0bb9ec751713d93a4695a3eed81b1c0f6a53b4ab24c8fa7d2723c29495454fe36849a953d25522a2a66bf6983561d1f03aa5e266193e4ed1313f1f4797ed363c2c4b88d09f8f93695a27176989b42ce15d98623f1d12d8fb8424e3f174f450d31899318ba3eed11f8ea8276a2f155788f9369ba7a8ac748ac5c4c536238d64dcee4b53d8fc2c9ea5620c778fbb58e09f8fbb4c3030d152d4f4aebb63f0b098ac2accaddb154757eeb)) (br 133 (br 140 (k 5 11 0x7347c17290a94954557e7285292abf25cb93962ed326222e6b2ee269db1c3851e2ca3eef) (br 148 (k 6 17 0x24c265ca3b9451a7335049927cd189ac6a7a9463cec870c725cbb89a769b052bbd765f9a6294db63b0c699b65fa7aa4c9c31db6295a7310ef9994e4f95636d7e619c625d332ecab30c8f27da6e1) (k 8 16 0x8f89a868fae4bca82591b627da61133fa82a5047cbaa53fae58e282a52c5229911f505d647d17a2a4f4922ea0932a91025092227ebc8851968a4aee46394e81127a2917aae24f20ed29d17c48b3d154ddca82c71d653a5c45d2e4798ed35c8ccd344ad17c6d555d18e34cb952d141858e368a51b52e652553207245154855544d18ea72aa9954cc41a2b9264a9b8899b08b29cab926682708dc9c2a0ae44aa644caa662a4cf4a293753ef2143a8aaab9313455e6ca2ff6509734d33891dab912e4c94ea99884ca2e7694ea9069a6663892639924629db676ae6820a7a2a66e31512d554769c3453969212da0ae31f4ad154c57214f45455333b55321))) (k 8 21 0x3b434c8d2a4a76dc7cc34ac29e3ee11c327069afcc77194e2a5764e4996345c9337d0e14bacf651334d1c355655db1711f7692631d4e5d8db54c8c36ceb719765892351e7a10e75d463e5d662075bbcbf2c8b1478d650cf4b8af258aa31f32258c4c70cc6725c4b12ea4f56144eca4a94b391755967259cc871985270afde5518fa265966339c491f5840e4db2fe9e53a673d4c6d24cc48c529e58e2fce324c8757a9cb15c8639264f97e24d5e48b8c308d649c7c26d8e4ba9cb10c73286aaa9b532057cf51f6d9de5fa9c99a2ebb54c74758c78994e2671f70986938bb38d39172c2932549519cc7c58c4e3a1c254c7d338b84e63a70c7e472d02eb5376abe93de4b13cad247d331c2e30e18fd14b15c9454cca2bb55321)))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,true),(142,false)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,true),(81,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,true),(81,false),(86,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3.result

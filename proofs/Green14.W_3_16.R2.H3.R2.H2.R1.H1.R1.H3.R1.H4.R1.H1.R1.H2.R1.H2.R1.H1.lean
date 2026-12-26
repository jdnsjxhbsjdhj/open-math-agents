import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x400200011004000000000000000000000000000, 0x10144101c4509400400000000000000000000000) :=
(br 147
(k 7 14 0x36cef40cfb26e86a3e779f69111f6d91f3dd9e619a6718344a151936cf34c18aaf2859ec38385a6a2a49755854954682cf169a8b0e0614e71b0df72b18a4b49db0d875ae1a216db12b67c0ce38f8b747df7470b530d6b504ab99c619c49981941838c541d1f2adf6e50cd3de561665259d5ab3c5ab163e9b8539ef3726f4919b1f8585255ecbb14a714e96d4547095124a71c58a66c7df6f3)
(br 112
(br 76 (k 7 16 0x30c50d1f679a634e0e7b8cd30e0647df621a819f6cf47c6799661a77073dc8c9ee83afcea505512c8bf4bcf741d1c388c0abaa6d1e32a0a447d96b818cb978cf32e3e334cb2b6a8a66c3839075f9de266cf2fdef2b18655d5d54d4b50eca286cf2cedb3ee8e25ecf51c9da88c32dcdb3be6632cfb8f8bf7bc3c5b9312ba44c650d38d7e619a6f3) (br 166 (k 8 19 0x224b52844489a628c23296a3e942b1030e62b0ad271144c8933b0b02791a53a20f4756d3312fb0a92c0aeac5508695a4a15a9522569d5a43ed334ed24c2322baadabeb6ac0d1cbb2d2c0a5a65cac8cc3d62103b0a629d2d45aaa461a88841f4b549956519422b72b3cd0f2eb474e89d5a59930865334a9285121129d2ba99aa4cd2d6a23d0452e89a628ca348b13e8e240972545b1524b11a56a50964322ccac68ead8b57b90d999696c5991647130b6a4651291) (br 56 (k 8 15 0x2d2595415a46a2dcc3328b4aecaf3aa744ea54369694853a44b143ea66a51b56a53bb4afac293141eba1f6c5596daa10da6695b4cd3a3ccbb1289a574fb4cdbdd092b4dcfb448a0d5d7b4ceca294313345517261a74ea284cd2e4951f62bd9a43d869d1f699907ae897d777ac52667da83651087bb15651869d1f4bf3345593a3159a89266951ed845b682619f69981eb147568499a069d1334eb4244e96c3d91862e4a5aeafa1ef534ec4ce1e95d0ec28c84e92244d749521ec56157d9085b9ee9d2e4a5a0e74a38c5ae8bb2448fc3cb0d1df643d07618fb2db4758e8375) (br 186 (k 7 15 0x6923283ad4208ea288aa3290f34bec3a93a2a879328d2c30d254d04186ae9d43d195624085d9d4816297211e752456a2d552314d35292479a8e3cc90d1ca39195aa6363b589fc7d5b2c2a4ac6c0d1cc0d45f628ecf2dd0f28f0761883ac6c5546825d20e16e65946bb2443163ef32a30f51ca3c1df651cf32468235) (br 176 (br 36 (k 6 11 0x2c4d2aba8906d1555d5899a3e9e4a513322c9723d623e8b15a972529d4176891e4cd518fa5a9522825aabd4a3d) (br 26 (k 6 13 0x1473cd0f09d2c52f6299e1f4a51a59afb06059e62c1d42b9aca14381144b9a48d29dccc3ecdb4ce1e38d0f83883a1ea33359e5fb0d41) (k 8 20 0x6a49987dd1c77a5683967333dd5bd4ac49da83b50e44d362a08892959ade9b15ab15510cd6187d6c5317d87bd8c2f99a8220e47ac45118aa15a9d4ccb0214b42a8a820db516c5412a2b5ce8b168489b68f45c85b91e51b3c83b4c23c9b2e5466db0c99946cd4e8195865aa66ae9f6695b558d813ad1c5f9eebb1867da66a3c3c33caf518f665cad6210679d6cf74cc87a8f5d0a12e4b1aeef45768eb7907999ef81628f72670f276f31a74710f999037de06ca13a2e80a128aa329e434d625997e7d162cd01e8cb951f55d58b144e8f725cbf3e8ea390fa41294b525458887ac4bf3e98a4a96a511f65aaa6a2210d4c3cbb5887a1624a9726d334b562aa23dcbf2bccb03d255265799634c3c3dd8c56d333d9462e58a40ea265cac9994665aeca8bcc420d))) (k 5 9 0x1191f78107dc0b225ad253116b4105cb0cfb1f541c0d44a0a92a8b4b7d))))))
(br 157
(br 153 (k 5 8 0x96b359f0720f0f2c2aaa92b3a0eef292b39b6719def71331f) (k 8 19 0x23f3751cf741caaaa2162f75bd51ca82e59e9d1eeb1314e326266c2c85e8cb6d1d51a685cb3c66ac45ade6db2949220f1f1a4bab52d2556c298aa2122af2949b26e28d2e83ae467a3e7bb34d3b5a647ba0e33cf741c67a628f9ee839747ba8f4d5a8b932ccd6045556b3134d338714a47cf73bc33c6d99af79b9de5445296b9d8fa870f298d323ef336c7ba3e9934838932a6cc70e5583957f3781843dee85a8f61176a3d460f5d2ba5859a5d58157555264aab0e3ada4ced84ab464baabaaa99d2aec28c8e438d47b0ad24dd087b9c68fa8e41ed2a4b92530f747e62a4e1c1c775674e238d47b6a92a6c64952ad3a274ce92a55d85120a5878f7ce94c5da54aba8b441e6c528f0b38c79a4271b3e6e5796738ca3977199f867cdcdb18a6d962cb16532ca167d0e1e10687d450b1a381abb4738e0ec3))
(br 152
(br 98 (k 6 15 0x65d8487d345b8798d4491c465a074daea2c529421425c902cf234a52ac6a33cab294922e458d43546eaca8d4529563090254927122bccda6a9c55ad49b96e87b0c42c7f55ce2e4abac0aeb41) (br 168 (k 6 15 0x555633ccaa9e77b1e79f0cedcd6547d2fae8cfd1ad616a5cc7d4926c5fabda25759632d870f13768a92b5c34bd9ee33eae61c0c7781deae819964dcbd4b2ae5ab359e7182d65ecf32c95b363efb) (br 78 (k 7 14 0xcf344a534ccd14ab92fca0adcc310fb293f40d373beb64dd433bd3f719ee3ccbb43e1628c9fbcc79d8d2b43ce506d844bd9eb7a169ba1e2d4d17bd3426caf2457e599726690347d1619e5c99a6c6cabeac2bac0d0da085fd9e77d6c334ee32a571f38df6619c477a3e6190b47d224dd2f057d74915057e669a2f742cba8e67bc7de63bc81bdd1f95868bdd6542c5767eafc7e1e99) (k 8 15 0x28250702af26e9fc0c688bb66a1ecb0c0e26aaa0c7c6e59d1f6a12bd03679554dcef71868a33572845fc0dee4dc9bc0e161c4aaa65895d63e10f40ede77b3c2ee5e33cc35757e77b8c5d5a2c0a82ae989aabdcc0b1260682bac7cea0a75f9a65d986a514a67922b933438986a1186668e33dd1fba87bdd68230f12aa95b3dec2751c832e1e69a06ad9decf0af29e5e5b9dee32aac4aeb1f2070b26e8410f5f9b73f1b67dcdcef67879cfd674dca1aaaa4c3e161e6779b62a59e771046532c128e23fa1687afd198f9374fcef718baad49919e85a1ac0d042870f4cd75ef65))))
(br 102
(br 187
(k 6 12 0x5d5b12c599534878cb55d7340c6256d4734d8496a1e5daab892b68fc8462d0443d47b0d94679f6103b0947a8b3ca1b6cc34c8f751cfb4dd1f43d96585195056f63)
(br 192 (k 7 14 0x2654d2c242d1f5beae42d1f518995352290a744ca42b0ed44ee847d9473dd6fb0a42a0b14619f651ec290ac461d6bb0d94a4a42aeaaab2aa25450f2db194c8629630f2a2efb095750c7ba8f4958541ba92b5469b63) (br 197 (k 7 17 0xa19893159524989c2aaab2868dd555594ba3be9b49665a1206a48baa6d4521132bad0486a327da8642d262bd51b990f3ce92435433ed9681d84575b15353ada962ccb4233e4215dab99747b0856e3e679dfb15d561a0868bdd8347d4713b2da4acb6d) (br 202 (k 6 12 0x15d4dd4b57c995d43bcf3ad9ee85a1f6162458c648fc8460eeab0a5a8fd2453632aa90b56d372b75763d03b095526f615d682534c1dd55b4cc24c7e9240d0b536a363) (br 207 (k 7 13 0x534434fbaba6eb9a07612aa17340f5b996f57db0aeb4148519055a8c7bbaaa2aaa9a536c21254dc287bb2d2433cabba947a68bae1cfb292d15aec247d491f775a08d0b93575cd4940d1f8c83bd32bad05895265a535a1165c39f6b59cb61cc8c4c7e436d) (br 212 (k 6 13 0x25b49484d8a42ae8d8b335732d7340d49b189bd8d7340d491ad84b6aaa4dd2b58ec25b561a0a327127e47d5ba4acad0b32c885dc49638cdd4b68aad8ec2c8b1214747d3a58db63299) (br 217 (k 6 13 0x47d32a6a75b52c599684574d1ab92b5aaf7610d17ba3e66e8eb2a5b490712663ea3a7e9b9df411898fc84156bf1bcaf7ba5e2930d40d21678998f9477d8ba996a6d2521878cf16caf265df63) (br 222 (k 6 12 0x6c4b9acb61664b9e458915e6894761c64baac296d24b0c84c4acaaaa92a0aa252541545552eb8a545894653223ea3d25a1506ea40ec363) (k 8 17 0x4b4cb40c87a8ed0b32576c23ed2d3469228cb55568247d5b55642af11942d9e5b9494ad554860e4661ec30da96662ee52dc4b425b54d90aaa30e689f699d5db9156a6b2c9bdcc7dc0ec2b2836aae5ae2499e145d20761536a25b5552fa18bad57733615d6820cf8fa8ea6dd55529b8534a9696bba9b1b0aaa47d47b6ac4a6851d465bdd56123ea3db46a9d0fb506ea99aaa29bb1c298555792c521ebad9551a4d8c5b712a68c493b8523ea3a5b6da4a425d682a8f44264715353ada962ccb4261db13456b1cb5db0868bdd6547d4730b2da49b15846d2d68256d1f908c329a96e25a1133ab95e6597bc7a07612c321594aaac2bad04aab6ac296ab0a66a6d448797e29a99becdb43d6e2cb750bac50d5515854d79d26c7c7)))))))))
(k 5 11 0x23279a06242fb67cdc57adc296a29092b3ed0b29885b2d575954924f0e42cd28cc3cab))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x40080001014000000000000000000000000000, 0x104521d4509400400000000000000000000000) :=
(br 132
(k 7 14 0xc4aca61d544e9d69f2928cd1c3bcdb8f8834ac7571a66628428eae34ccc5b0b0430cd33acf7abab468565508ba669711fc6d5253a2268fa32455c549528a55547799eaad942cae236c7d474c947314b2a747d265822ea7baaaa39d4a556ce4306ca5694a34d4b5ad5b3bc5d98263c0c9c9aedb3ae3e30cd32dd9e2b499113b0983652c2a4d166626ceb30d036286dc7d5b3bdef2f)
(br 129
(k 8 19 0x11f58b3c8f99ec730c3ad764c5554d6662c58a28e7193eeb18a719b462b1e72c109894b8fa27652144f88aa4d545d1765ca944fb8cf79cab42b4997bade5141d45d295356246da7ae3390e35ccb9af74f47983592b256c85418f840c7cc14ccada491f31533898639b71f38e6f2f1ee64c75284cdad95b51c6999af7a78b32c4c56b85dd6c5391e6bd1c539ae6dcce6e116508d653b6cb335c58b047b96297b146d9326992157b363ef32969aa8e3de722a46d4866210a62e352130531a4890d1d5b38e6f1b)
(br 123
(br 121 (k 7 16 0x26a58a95224eacc8d936242b1264a72b4a54890a578b122552bf06b46d5223244a758ab71625292554852902910e25096f575ed4562aec95a6226cbf4c9121dd5349c919ca9238e66cd09aa931f23c9b57891515495991f38c2da974f5d898b35275bb6c4d9065fa322dc6b1ecbf2a6bb8f854afe56d3) (br 141 (k 6 12 0xfb17e429726698b2b1664adc67dd1cad092d5cada48f25c952d89491c4b92b64226b492a4ad1c522bb077966cf38cb736cbf3f89ad252339) (br 151 (k 6 12 0x1935b99e668e6fb5cc478c75b95ae3272569c6db15526525525f68c82ee9f4b8f94f46527a99257194f9db4d33) (br 146 (k 8 21 0xbb4e5a1624295063a97765504908b659a7c4f8da224811124faa4a122843ac4b9284ea4e54a38c9118eb316c87b2a3c524368fb395899a59572408b9528b1595522b0b9504ea52b2a09a32aa6ca46742352763edc689854d0577919650ea5dac5410d3908b659a7d6e3f0fba3aaa9c9242248a21ceab287933489204a113eb2aa56e531123a8a9485623368211659952b15056e5d19a6398a152b15949cd049f5b99c5c9128c9c46294e5894252952284a52a51931a5298f395b9ec52b12a49395254222443d955221da51c5215c98a8506d2aeafdc55d9c8fba3971514b3d06562cd3e99054a77652928cac446562b2aeda65c89cc4d4b4ed2b5f84cac4890919cd959aad) (k 7 14 0x52accaf2e458922cd166bf0dbb2b1c4292338c328da7193efb15f4b36cfe14fa9c4d494651f6386dd845d1c44c485b298a4ee6a31d4b3915f5c7124e6ca58d54a4a32add1c4ed4b699535d9669fabadc4f9de3690a4e95e549766d97234ca95f8b8aba42a92aad5cb890aa4e342636566976aa9146d2445d0bb22b1a48a9672ad)))))
(br 125 (br 143 (k 8 14 0x2e4cd1854d59d5c6f65c549c68da2aa89b4c51da67f52c6d952af0b13b90254aeeaeb70b130aceae3396982cce59aad292102cd152b144cdbab939624abd24a9ba8e336ed6c10c0952b962682aaa8a2a64298844f0accd95415c5559c8c6e146db8e932515338d76a59b6226b725c89a7ca76984fb4c48b6d5e75cbc4bc48562359b6b7698a49d4851b545608b31b659abc57b4c5d91256966b76684faeca72bd8af3) (br 113 (k 7 15 0xbb0ad29d9a35a426d9fc4e47f568b136d8230de73f0c52154560a374f1a72f21c25d765492f6089722db68f12f699212c45d90b2f6285d9069c8bb2f0eab160847b0c5f1bc674bc7f6dadc6292121da69f047ac48548636052b6c81aba5c7f2a56e979a64967ecf) (br 163 (k 7 16 0x29619b495bc94929742de923c953751c49298a98a142c64a98a6559125c497254a62acab45c9b62b2cd52cb136eaec12936b30a75b2ebfaceb9a7693ab2b69851b5350a5c2d7559a796d0ea2ee254f4d69298ce49fa9e25d7636d1e6b8a5add8a1b67f23d4ef314f2b6eac889cded4955ceb668f223d0eb3a971b) (k 8 15 0xb924ab0983491e6515835926a1e7714d6923ceb22e45cd8460d042ca6a92a6e26e27390b2409625c95d9c86d2050a60d66ca1e75907f57672305724bcc1ac959bd8f3aba8b65b7b149791b4beae368992148f488aace51b4bef630b254be4231559a292546caaa728d9255dd5c9ca5e8dded45b28bdaca48ce4aaae6a7cbc9baca9cc6c9cc97424948f2dcb2c6cbd8da48ce72e1624ee426dc94b2a4b391a6a59764ea432f296c8a4297c6f1a296aba645da3c59563495761b47f9cadcbba9f2f25e90aaeb2c6f06155aba7ea5977255649f9772f292cc932429ae5dc6eb6cf)))) (br 134 (br 121 (k 8 16 0x29e61a6e525192a6b6bb15215932aea99175552ea75293252968eb1075d96321611c4853c8b365aca9256549b78bb2bc97d2489466b6c51451123ad07122ecd72fc5096259266b2515354dd478c9524bcb13146de36931f14f09127d7ead92e91d5c48eae50e1d762928c952bbb78a4ab22fd52bbb1916564a95267e2a636e314555d3751cb2abeb0abaaba8ebf2c34b36d2f8c89ab0485586922fd2f2c55333) (k 8 17 0xd33ac1e549164a91a81a2c4ba464e2bb1b6779d65dd1cc4a93550a3d0712314995575254a62514c52eea2aab35a49655255d8c8b2a6aaaccce3316c206a6290b494c51918b61ba862d2471c6493d86d6c113a548e335cc352d1336c8c9522a4691aadec218e3fb8cdb35c6badc9256cd347c5094a54922e34ccba0e3314f3592e499c64e238c4f9aeb7428899b73347cc529254aaae36093347d134ccbc5099a5893133cb147d32162db1b6cf34c6da96eb4c572595892cb612c5315494715260e34751272ddc6a58aba968f6d9a660ac4295c66ba9675b169325282a38cf4cd3236cd3176ef3ad315c941274b14c55233cd70fe48aaf4716277a5eabd6ceb26aca98a4d58242cce931b)) (k 6 12 0x24d16b72fc93a7c5c5ad484a9465775b05697f594e5762dcd74592e75c7c23e97ce54f4dd7627290aeec6b78ac95231565aba42bb1ac909535b36e7e45a4ee3))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x2000000001014000000000000000000000000000, 0x924921d6509400400000000000000000000000) :=
(br 131
(br 138 (br 154 (k 6 12 0x995d4ce861b06caba975b8c645fa7a3049dbae0487a8e63ae42e45dba9835108cb4b714ad3215d4f93a38956cb30ce360863b0d5dbad6434912256a3cf447a8f6d4c8ba30eeb69) (k 8 18 0x14199a3292a4ecb46cac95e93b0c30d3ee33dc6b84de82bc93aa91465fc25192d684a82aed65960b946547835d5592fd862e44cd62bf315d62dccf30c5b98a61a7c619d461a45c70d05ed2ab28ca3e9b96b22661cfd0d054de589425a5928eb8fa320c91f2d92544e6f714f8e33acc30c14fc5e4fd093048ad295938ccc63d7916dc6559d71f171596124cb125e552a0c9492cdeaa44cc36b91354d5d226aeb0e1ec7172c48c318769aa84aa1a54e24ceeb4c4d45a1186a8a7eb1dc45c6ab693138d848ced45715a451ed271ae9895542a571aac255dac865c256b2d4acbac58a6ec3a282ad8e5c99e618a965a64acae2c19e8aeb22d08b5b8c247bb03454f4aea7aa92e64b2b)) (br 134 (k 8 16 0x3bc61aaab18ef99ac461957aaac6cf122b1a12c52aa48b8c52c659de7dccc7ddc541588791654128f09624b9628af1469395e63b0cfb678c1ac5751064f922cd2aab1a8f4b71c9460d3356d624cd090f632b06c36798b0f24e9a8b2c9d9e4d68e718c0961d88bf6ba8eb8cd446b0252aca5866b4599c642a33561a9e92a822fcb743c5fb5cef9997954535504b942519629572ae9999cba92a5f99b0f1623caea4a97ed767861a45c71b0a6d666a52aaa56d592e58a4e95907dad6a0d1535ac97e66d445466a92e0d9e564b127419b454d606cfa3cac2d684a4b6360c66963333124b95f5365a36314cd18a66b1c4f98abf0cdaaa8e4faadd63063da83551d63158e9f1d7471565898a66a45c71f) (br 140 (k 8 16 0x17120549515595b4a4d3475a8e1833353cc5659c619e4953362b3a6ba3ecb266e321eeb4fcd47596153d3f515490e262cd6669e93532cc58f89fa929f15e61a44a292aa4ce535719714e50f2ad9ec714733ce34dd1bb8b5a38e920dbad525712e2a4ad495292b892b7529ab8aeac59e84fad4b12e431666ada7aa3b0c4793367aacaf27aa393d2c666d70ab4f58a99bac99b1c999069cb8e6a2549bd2499cd68b031868991308aa2a6ab19984d58666982bcac48f9e93d26b334e8ab1279e92758a26c32e45794acd122c77197126739266abd1d9eef) (br 154 (k 6 12 0x13d1355327e9388a9bac42fcb14f867a7cd754a56b91ee58981555715948a2d9875ecaf3de9a2a63651eeaa5d2452cf73a89a27cc73bc5cf4419114ba9c58a6ecef116ca1156339) (br 156 (k 7 13 0x14924ea4a665263e89d548fa07452b68dd7447e7ebd85b1147b9867199ec7b887198a67b1ea62fcf719e7187bd5d263ac455296e48b1eba1eec7a48f74cc55c71d06f22d91b3aec6164415843a22dc4ab8f648d7471d25de314b11de63893295567dbde5725) (br 146 (k 8 16 0x47c66b8c5b9c6f70bf84b12a0972c529a5ca92b11ee5f8cb2d4bf2dd6232cd733d331c667972609af3d28c71bdc46d9e7bafc9fa8a51cb7296c65048a32d8da6ac692a92929f9493d8812a55dab949a0833cf74fd5c7b506e25757152456d79ae95357506aa16b6a6e2c0a82591566d099bca128109a1f5129eaa47b9465f9526694b494891330daec711bb888908a4089f1889344d1b2ac7d3acb21ef5d7258d4cdc6f231cc1548eb18a7b99e4524c33cf7b88c4678f73aee25913e9e92256aba6d0aad954d4f75ad0b1255545b8a045f99ea98497917e67aa682127588c767b0c18256cf4b13dccdbc8cdaab8ceba4bbc93aae4f4b92058a31c84ae3576793f3ae8e49d4555d3f27e426af133edef2b) (k 7 14 0x4aca8c7d71056ed75a54854df4a0acea9ccc95aa71faa8952376162cf42b4c6e748fb053743c67caeaa8dd245257d9ea26879418fdd41deb1c9e7aa4a8e87ae22933d8fa3765067987034fcc7196a993a6e879038dd343163687d7417f3f282559d6c719e54d967dcae3f45)))))))
(br 129
(br 141 (k 8 15 0x38ca0a729aa5a172619136f60c6b2aeb296a9aaee7a2c4bb11e5d8be9fb0c5d9be8e137205868f4fcaf62b5caea820ea5aa3ca52da69d1c62a4539a7919166c5afe50686465214b69f3d14ba7dbca4a9ea19214b67aa5d1c5252d8ca6a86c9d3f6b8b2aee469629cd1c96a45c6cf18213755d767b628c125d666b8de558bb5dd3949c59b5d9eef0a55d99e4f58a2ba5269abb099408de529b6d729ead98852aeccf304c5596722bb315ae6a2eccf4d4cd3165af7) (br 96 (k 7 16 0x624b92665589ba8f3559576718b528649cf43e916baaec49b149cccdae578c538d8f191df2b14986aaa9ea829ca5a9ac9c2ac6db8c66a764f090c598a668ca5a2ccbb2c4e318c5aaacc377a6e314e363c4c5593e6d9a60e32ef1eb78c72edde9fcc62644e569abdc93a563149acce330f) (k 8 22 0x71b6d7552e6a4ac64f71ef132330f26aaa879225695e519424e238cf733d0a44d0f4c851d8a4a96aa28fb43d479ac852714f9ac652d4246ba1f139c890a5a84d74aed94b5213452567ba27552ba515192d64339c4889a1f4f2d4fb4244d6327da6296a1295a268792b93ce6fe4351349c4e64289bdc6bcdd0f24287a1a8cdb484a338327296a2698d06ea2568cb3d270fb90a26f735d0f2561439aa8b4743d278c9c739b5893a6f1944d0f21e93c36c233d3749cd743c9aaab391ae9ca755142413557ebb395153d90a12f7ab8c73dcd72567ba4e86b3c7d9d667c3c29e5acc4e34ae4293a5a167475e56538e32848f735e2739a6a8c5cb529c93913d51daf432bd371455d96af790a4e50d2198927848619ae57aed338c85dc4d1909d5dc861ead)))
(br 125
(k 8 21 0xb72d4cd34deedb2cd5319f3f15e2bd82488b72cd9e6187b4f49162bbc36dee7198a599de9fc9d3727e334b32b4c1315de57cef93ccc30cc1315de9fa6e36ca94fdee93cb424ac1334d37b87ba8ec130cc57787b4f59f2b1259f93d163252672d7793f98a6e1254b5312e492a62c15b956ef34def131dea7a7e9b89298ad734def2104fd53b2ae236d4ba28db9e93da4c25419284aae29fa9295c2672988a9c96431f4d435d635564e89a5624292b5cef1276badc27e4e89d452b62927146aba8a45b5cefa38d71253164ea6a7d4f4fc668c52c582ef998b7718d74844ccb738d2b909b651d2b66c9490b2d9f0d14d4d4c54ce1a33d3595a622129cccd378994332c10ab735d8af72869c8f74da56cf909453063f0f)
(br 123
(br 135 (k 6 18 0x121ba98b4336d3346d514ac574c52d5595a6434d2eb491498da7e8fd942db75ae91b62acb392bb555142d2acd752b36d4f98a673505dce55750e5689a66a6c245b9b715) (br 138 (k 7 12 0x1f612a7cad374d490aa634e569a91f6d99e1832b51d33432424853558e3e93adc425024dee24fc9f9156349d375481c57989a62c7ae95d08954af3712aab89af1f49db61895d682aea62a90d74c53d5498b79176a3ae6421325adc5892fa9eaa4b91732195c94b58b8aec912de67a3ed751db71b) (br 154 (k 0 0 0x0) (br 141 (k 5 10 0x1254e4ad35d7115a5a94a6295751daf2120490d4c3164295176a39265b982a9) (br 143 (k 5 12 0x1714e42fe929ea56568ef22ca931d1334cdb92836e932555673094c427298d6d6753e4b21) (k 8 16 0x36c6dbbc6b5772dac60f75550c55976c5b885a95256e3461317125157d4b465ebad6903a563f432b0bb3dace13f89959a64f5524addf3727a2dd3f2aea39326bbbc54a66ae95b4d98a8604c9825bb1cefae8ef99cc6729b8aace44e557aea83314f54d9582a6ae3689f2ed8eb728d2b0ef31eba36ce477d0e5a27d6f53c0ab52eae5b4f92653d6f5d16e2c444a34b718e5aae53f3f29eae8c793c6924cb79faa438af22d85b1c5262e23118e55914591b481308a0aac60a7c6b9827b6acee2ecc735d1a4267aef28227e5b13e77e3ee213e22cf65b1a1314a59cb02849c6ba4f4714093d50552a6cae4b1319e23ca92bcb7718609c72b5192b698af38d4328cd333cb76dc9c18eb962449a62a91ec35e82a6a164a2549314a498f7252156d536722ea92afce334cb12ecb5568b512527672a395ab6a5a8524d6f21))))))
(br 135 (br 138 (k 7 16 0x2aa98a1adb3accf23218662dad0a5ad2b11958b6ceb4c85b94657a74c5388bbaca58dac86b0efe21a9f919b8a436b24286b0c4cd771216e519426398a589763edac86a42c326b5d53eeacb1b65d98630c256a349ed6db65b044857b575534d4c74358647932608a90c36ba4e5fcac8cc34c765921898cb2dcc34add743) (br 103 (k 7 12 0x262db0c3a1a4e5450956e56999b6a30c395a66316628fa728489513299986b1256c58c8a3dacb797e58b0e42cb119424a9485964d946197194dd3148465a66a9c7db6b70b125445aa6a323ecd868a4a62d732d3747db617e58c34a4a6335425524dcb547e431b) (k 8 15 0x212cd5b91e5691f27d82bb4ac99a8e8f898add8a608c515abb5fc4c9098aa8a3e534a6c4d39998bb3151f958bb3151f4cc8695290a8e36d70bb2c4c586a4215a89a43470b72b68ebb21a4e63293ccc90b15dec3049b5e268f89cadd76c7093c356e3da8a9aa724ae3290986cb2564ad215d92146d094c68e0b96192684c34ef49c869869fc65214ad8a24c9f8fbac62d7931b0d51632898ef938b590aae232b715b90a568cab489aaa95b056546d76262a4a56bb177454d539426a2434b54d53916a49cc427355534bb98955869631305897ecb86c9c2ed391f66a4e68b19999354346149c8d242524b1aa9219ace44ce92545539ac6e3edb))) (br 137 (br 132 (k 7 16 0x2ec4b9768db8ccb24a8aa329592522a62b04cb9fb1c71813e975cdc73f63adc31d3d92a364fe7231c63e1d6f273330c74e64b3f46db71f25a95a368fcdc5367e51d9759edea583da82b72d65bd9e6613f5bacf334b955494c5235650bf718c2a8a7a3a9126093a2ad8a97ab9252ac2aeaeb7186c1638c52fcb8add6755e36ef0e363892c363ed3) (k 8 18 0x47d1523e6d88d982bb27dde48561535ae8908da4a60ccc478deb7aedae2eccb5f92132e3e6391b3058977895a647d71aa45751f555151836192aa24fd4728f656266224abad76422c4c5a691b45537171505df2547caec85120f6a994c529844854d5890a4e9bd4f1f4baac2a68ef31e4a60aa6891c8ab28c49512c5334a6ac4b21334947dab921a3b5d3747cc718e5f9828dbbc5b9de63b8d520ef2bad792a82a8ac4554a599a7498a36e347d154cde4639768d85fa7ea3a3f1b2f34d0bb2c57f254adae23ed72ed2b698c150d1b77ae453c7dabac2a6a8759)) (br 138 (k 6 14 0xbb6da7a2fd218698a5cc94b193d434c52e64ab707592b0458e1b431b69ba4e2ed6e122db679a71b172bca32d74ac9ba8693886a7a6da432550e3e23e9151cb749e36eb) (br 141 (k 8 16 0x495375754d5a42fccd92abb3f254928a3aaf2528f3d6789eb8ccf938a3cf63edb23e9bbac9c85db34791392eecac4afc9c976abb6e4a33cbb4ce9a2fc5aababb2446697e4aab67aef0c37198a579de99a3e2e31f4fd2717e8f98a55bbd222a22fe664cd822667754d6eef0b7aba662964251b3cc332caba6ed307755d677795e5b9869fb8d762dc30dc630d7e6598b2717f37122909971f17531525c4b36bb9575b6ca38c75468db2c9865db3c5f9275bbae8e47d21314cf4cc2fcafa394f2fcef998a32cd9e29e77aae772bd764d5518fb6daf0d) (k 8 24 0x24a9e98ac74dc51cc55fabe304cb9f91e267475b85fac53e95c9c66b06a39b69e8304c72bd86494c16d956e33142a54923e4acf93862c94c12b6665b854b8d33314b10ab35ec2990af5898a20dc6c186a62ef14d77c844e4cf494ad4acb777c649ca4a50d392eea599a6396552dd725a4856687494e525b8925a989516e31ccb33d7eb399b255167e18e66d0d3d95943149aace42a5715255332b07250c72ee4a9cbadb6264ad15b3d05d9e8f22edb65259b257794f50459862bad4b4fcaf22cab1c6b324d7e07b7192655afcb39987b5d9411ecab2ccbb638e3698b14859e2fcaf23c23d129f1d4bb38db619e559b68f2f2711ecb2a6ab8a82c1265de6bc94282bb36e4a292b8a8290c95c66badc2437f234cf176a3ae2a0a432524a90a834371a566bb2e1a19e6b9b6a1c34ef4e6331f)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x400000000000001014000000000000000000000000000, 0x924820924921d6509400400000000000000000000000) :=
(br 154
(br 109
(k 7 17 0xef32ca48a8852a958499d253992a630f0adc94cb50e1a98c7cb4a920d6a94e5499294152460aeb692eab986c6c545732d13347d4f87c64aba3e938b0b2d5787c5499a368fa625a5198abdc87a328faae26f1947e8626296d055d27eb99c76b30e3647d199cc0c12654a62a4c953987a864952d50e1afb)
(br 103
(br 181 (k 7 17 0x4c8e2b0a8703454f73ed072a24651b49ec25a549ba969464e30f1f652cfb879469f23687a8665aec32cb741d1b4cb6246d2d46549b0dfc8da86455496588a893692e4e36321a96d5421eb0a647da0e89cc8b0c3c3ed673694b0d549728cc941df4b50d458ca4e929f739) (br 187 (k 6 12 0x1752c2ceaea69c6c52e1e7b86d2961b2511558d0f4ce6481ae4236b0b5e068693e5161f19099c3d1992d2450d1b4c8fb50587bada44cd5d4960e52d0346e1f39) (br 211 (k 6 13 0x6590f8dafe83887c66862367b49a6421f1b6657f41d434cec44663683dd47dd846654987a0e8cc95390fb40c81b2d7f41d1b4c88a953696676212287c6ccb41eea43d273eec241c98c3d1992a7383) (br 217 (k 6 14 0x5852512db897192b02ba8e2556c3992e441d1b4caeab0a4b190ef3dd193ed0792ac34911b41d32bada53910d3ec9143e3643d033ed61659715fd0f5560e41c54a4e98c3d1992a7383) (br 223 (k 7 13 0x1491322491b49ec292a72b1146658a5c3d394c90f3dd6e571559290fb0a724510727eea3eec243d072e51992a72631278d8fb83a7256d1b928bf65893c6d072332532d393790f35cbb4e56e196991c48cc95027b272a4865a6561495393d9074fa4c31e1e50d1b839de4e6067db0c3ed03ab90f21f6362d61605278d955a196d49d7f43d558390d3dd0712754ac298c3d1992a7383) (k 8 17 0x585250c8aeb0d4b5154ce6483ae450d1b4c94fbaac292c648390f4650792927b0d2441d3246d07bada5390fbab8fb26e8fa7eb6dfd7158c9143e365568615f0d454b6ac3715fd0f5560e1730d3dd0715293ac298c3d1992a738310727eea52519b090f41cb94664a9c887c6d072332532d391f632cfb87adc32d323891992a04f62e424a4a9cac4556c25564a9c91465a7c585251c73241d7235d0f49632b4a929c9ec9624b074546bc348fbed5641cef13e6395f0f25b033ed861f7570fb6bae2b192287c6c7b9f74321a8a915586e2bfa1eaac1c83a1e8cc9539c1f5cb090d9288397586a5a8aa6732495075c86ba1e9929f75585258c887c9561a4975b4a720fb6bae2b192287c6c7db2c87aab43057c34956bafe87aab070a987a33254e707cb))))))
(br 97 (k 8 15 0x1494e499a87194c487c9c86c6c86a5a8dbec86a32aba7235e37030e34f63243d5535e4e6ec874de4b0716987a362fe0f152728ca6243d399390d8d91b8191b7d89bc651b10e9bc960e43d1b41e2bb31438ca66988a4ad65cc95574e64e4363646df64653946e062669ec652723699c960e2d30f46d078ae6c8685de9325267395a53146e1e43e324e46bc6e062732546c9ec660e43d1b41e2b8f0ada6f073ed0f92a62286a7aaf0f26f038ca5a2ed0f20f0322e360cb8c8b1b4c3e2b83) (br 91 (k 8 19 0x496726bafeaac1c8abdc8dbec8d9f675c3c27d37839f64cd63878cc4e57f35d5583a1a3ae1e4952d46df69320eab0fb6b976b1896c34f7aa8cb3dceb1ee75c6c92a62fb87a736b139839ae869f658d338786598f0f3dc87bec86a1ebfaab07b5f2c2873935d7f5560e41dee41df63eceb8789c9aebfaab073dcfb1f68d9d70f0d86bc1cf73ec659d70f1989cafe6baab0743465c3c8dbed2635cbb58d551d652d3f55e36495317dc3d39b5efc35d55839278691b7d96323733878d72ed5558c4fe36455d67dc3d39b5e9c6b9554e60e41e2a177157b893a2aeb2e71b50d338791b47d391ef0f41df79b0d7839ee1af1b4cd2747d077d94b3ed338788da868fbed072c298a92b48cb5fe330f4e6d78f0d74e555839ee46d1f41d397d91b50ccb15298ad29cbec8abae1f83) (k 6 15 0x11b49d153ec464fb4559692a7c91081afe77b063e8da2a639ee7daec7db5c3edaf0721a92a5b5520739)))))
(br 109
(k 8 17 0x4e96b3d544cf3dce33bd39042aaf5565a72a2c7c14b391854f753098fcb48190a1558fa5ab723e49a148f12671a3ecb84c4c53e062ead72ed5d4fe131b1962de26a48a7a5aaea93038dcc44f627251638d8a94fd6724eaae155d5c91f46f322149d1b48faa6f22453249ed21971324f1b4b46b93e5db9a46f52aac7e131523e32e2655c6b977378d85dc6d1398842982a1ae50996931b0835e36899f6b91578da97795264b0d)
(br 103 (k 6 10 0x46d3f077cf55d8d9ef0913f5ae5a4e64afb12577abaa4c1c4cd25839f6306d7336370d1554e4a593852c6ccb4265a16b295af1b98a1b03) (br 97 (k 6 10 0x3eca4c9d0346c92a5a8da4c83a0686a9241d0346d27771078aa629ca4a8d91593df47d89fc4e124951383a4e8dadc5760e63a0641ccb40d2d86a936b) (br 91 (br 193 (k 6 12 0x9ba3e98a2a84a0eef5753f20e8f9133bd07495ae2a56942576aac3549262495334253177aba9fa9247c7db5cbb5561b6b) (br 199 (k 6 15 0x8fa2a98c4d274cd1b59d5d12d77abb092128fa66fb41c4cd3147e2649e1283b1c84a634920e41daeaa8c1585770d) (br 205 (k 5 9 0x44d334fc8fa4f0923e84a66fb41c89a6684a0ec72634922644dae52cd7b89135daab0d) (br 211 (k 6 14 0x27298a2a84a3e9ba0eef57447e128dcfd4920ea59136b8fb5daab0d13177a7eaea925561b7d1d67da0e22a98bbe2647c7db5cbb5561b6b) (k 8 17 0x2971346c8fa3709212a4bed071076baab0d22677a3e9b9f683a7c4250777aba237099fa9235cbb5561a631de9fabaa48bb5561b7d10777a9226f13869ec4953189a3e8da2a3bdf6838bb2fccd5561aab1157b9d6495152670977a0eae9094e67ea49073ec83dfc6be34bb24b5586dac44d1f46e127da0e35d5552e1a3ed074f883a6e8fbbd5d2133f5246baab0d31907425154348aa5a86ac47da0e9f12746e127da0e5561a630d9134c51f4951b18f151defb41c839aeaa976a5c34664fd5d5246baab0dbe88fa6eef52435e270d3d91f4c52546d153ed071aea5c35563bd075753f52444cfb6b976aac36d7bf2268d91347d1b49d5d849094cdf644c93c258e3bd3f83a9244c83dfc6be348f9af71267552268faee1bb3))))) (k 8 15 0x1132370d41d0327e4c533aa8cb3edae569769ce3c849f68da26868852d60683a1c40d965691f4550d8390d5264a9ca7c35cfb41e1a3dd8e47dde496924e5454352d819bc46e7e599154c5de0b98fc953120ecb4b61a49531a48b1a15458189c4291e4186b334bf348b340d6222683bbd032ccc7c790316aa92ccc74388ab2cad41d3921aa4c953e20f3f574ef5248999b0d16b03378e47da86998f789a0683a4c8d95a5264a83a72a5))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x1014000000000000000000000000000, 0x4924820924921d6509400400000000000000000000000) :=
(br 181
(br 160
(br 97
(k 6 16 0x11b12d84c4d1522677c34958a4c94b8dd56d57545556429aa2a8495724292a4e95a12af15b4f52b4fd3390a6a84d25de5261a1732144d8f0724e9ca9699a5a84a6241e1a49d078da2703)
(br 109
(k 7 17 0x25a3acaba5aa5aaa6bc94cb86a631f1759e8d74ad3723e9bcd453e3e71e161b1b49c3ae3e23665c7e1246e4f151573ad1b8f91f77a9e9b8ab9d68dc7d2b53cef22a96c9e131315e93a8a8685ec733be3ea8c9d6334e26fb12d8f91f52d278a96324636f712d8fa6a988cb2b6424c63626296c7c96b5e2618ec128d4346e1b03)
(br 103
(k 7 12 0x9ea1a96c6c77c55270bb4e52b35e366592b84bec495394d52d4563684a66f723e256998e6ab35e3624b49214af55da64d5374cd1b2668dc7dc627d09435f622b331639596e9ac9d9707090cf4a4a733514a9acb50d8d890a4e98a8e862ea9aaab211ef09838952c4909bd9703)
(br 79
(k 8 18 0x10d3ee4b1f2bd2d4e47db2c5ac0c44d21839f69ca6241e2a2bd1f5261247e1a4855d51531436077d1398f8fb6595e818cb23c85264a32b48ab047d9965790aa4c9492ce6fa2712d8fa2a49d033ed9632d5a554c5615215b55d5148fa430d2aa6bc560e38c90a5677c4c9fc545cc364a495099c9134550d266899c70716aa2c0c4e4523ea49465795a44ce383a7265a068d24a8a9155a98a2430728cad22acb4e465a7325526fa4b51f4548ab2cad24e8a92b86a43074e4a499642c948a3920e47d2586a2b351d67da428685497f3356c4967e8fa66e33ec93bae0e4855d2cd0d3bc56d5790aba59a1a77eb48f9977d29626b7)
(br 73
(k 7 12 0x18f1f2fcef35c92a36f70cb31e5632d2244d256b9033bd5b07236699ae7590d8991f35df6424bb7b877ab4d7838839f6d71213be0e84ab496a13390a884a0e8abbd494fcaaa725db1d0d3a9074e66ab7)
(br 67
(k 8 18 0x47d314851346d2515a6bc1ca8c35152065791f454e36590a4b0c18f8b68195e31d036590a16d032bc63a06cb21496270d72fdde305525998e391964550a4e4a92e44240cc72cc60aa47240d0d4556215b1f21b492bc71a3f0332c81a1a8aac4df7d112435076292d7b907718c75d8c12ee2a5d24aaea1a4a90a4268a2ee2a21a8ac7d4912a63abccb28b0313a34ba982434fb40d2d549035c90da4a73350c78f97641dee41dc6a5096bdccb89877c6d137d8d72ee1a554ad35e0eb7)
(br 61
(k 8 14 0x41d1511fc199b0d1f68191b8491f868c735cc58385d98f1f52557215032bf1e47c852bd03bba9457a063bcf79090d40c355b539bcac65991341ca2c2515436ee1de7bc8455cc78fada9cde5632cca4955516068aa1b77df88396d5719b030fe8532c7b9768aabc7da12a48c781a1b77c797447e0646cc7848ef40e268aa1a18e911972b2b4d7839bc554ad35e0e7d9154b5278491f32d5d4b62647cd72ee1ab7)
(br 55
(k 7 15 0x454953143363e216925790d819977d176629744e98aa5107304ad2163e2b485a48f731e5a31d5e3360635d9645196b19074951b32c9d9592246d43494cb6ba72495766922a255153be0e4b4cb86a06b111f32e262ccef425f632d1f08b90a7e849dead35e0e47c7db5cbb86adc8d)
(br 49
(br 91 (k 5 12 0x12513920cad899ae86a0e7dc7c4e5ee7da1b2d2268690d7db2c35e0e939eeaf) (br 187 (k 6 10 0x2ed554e44e5078fa5a578fb658af25cef31e065d15286a42556926c5496648a109692e549555399a8e4569099ca4a3ee0e4351aa5) (br 199 (k 7 14 0x35d392b4bb2926595e81ac44191f524cb2bd035892c86a06108e469146568c538cbb1078f8b66595e81ac4ba2724a86aba4a90aa2a2a22b1f32c84abd0313a34838a4ac61a8a9074351534cd44295e35cbb22a94958ce56a723ed436b976272569771f32caf40d1a41c99a3f0d4566a16883a131f4b5032bd4a0f) (br 7 (k 6 13 0x4550713ab123e6595e81856c7c63b2caf26286c0c4a96a4295e81a6441e3e6595e81ac47e18f1f32caf40d1a435074566a2292c46cad41e3e41cb647e922750a334c78195e47d032bd1aa5) (k 8 15 0x109176a9124b9206b110628cad588b45a90a99256419ae9c976691392b4bb8f99657a068d0fe8a98a41dc65d866c7caf32d03468cb2bd0358974484b32763ea48b69695e81863c7caf32d034685fd9c53d3d3f49c4227063c7ccb2bd03be8c132cd240cba3923644caf928c5838af46a9446e3e6595e819034b4af169154c8d74e4bb3484795b1f32caf40d1a1ae63c7ccb4b4af40cba15a42c7ccb2bd032064e6f24e642b19662bd0358974435158f99657a068d15e81903468b44e0c78f99657a077d196819a48aa422d8e2b19664b4af40d622ec425d1147241d1521a83a2a5d2d2a4a723920e81a72279a91343457c6c89c946398b0710a57a354ba7)))))
(br 91 (k 6 11 0x3bcd732e3e4f53f5763693c242731f4b5ef132269a8832151f44dde20d6684bec4855d4d5493beaa3bd5a2a5af071078f8fb6b91f3ed770d) (br 187 (k 6 11 0xb9525694e435cbb54972b4a929c8fc8a93f5261231e1a5252b35cad838c7819744af32a4a720fe36bbd031ae5da42a922a5db1c81accba391078fa92428fb57a06a5) (br 199 (k 8 16 0x314b510d8fa9241cc75799681a346ba725697635d392ecd2435454551a41d3944d2d4550d40d625d2563391f29dae1af1f38ca7568ad9c9614e4ad5d8e3314bb1c65d98a2662a452e841cbb1f16ccb2bd035888395b1f16ccb2bd030fb65a5a41d5e819145a21a8ac7d5720eaf32d034689c3148198e599524515e81ac42d48554966638fcba2a4b31a45a39206554d74ae0e47d0332e1a8a90d454d3350bb8d95a4267244d0d928c73160e22725425454351aa51079292a305256296a8a8bcbdcaac7c92cf5154cf8a4950d57484d145dc551a1af0d41d15107a4a72435154c89e6a2b50d46d2541c42a354a0f) (br 211 (k 8 19 0x24a8ac7d2d2bd030c78f885a499657a0632caf40d637d28a92a6286a668a9a486aba4268a8aa343be1a8a90d4560e4ad3f84a065d083c94c5454958f915429076595e8191f10b4932caf40cb18e25993a8aa648399657a06b1be91f1f6cb2bd032077d1688ac7d492bccb40d1a4b45ca73210fb8f86ab6a737915f632cd032e89c2c8da40cb35886d2ccc73490320665accc720633421638d72ed525989cba39242928d73be1a4860e41e2b350bb8d95a4b6729291f2bd0383a9486a0e8a883c7d4932caf21b0320686a2ab119657a062cc9d4553240d6227212868aa4290792909a2a2a8d05b2163ea4a5a41d9657a06450c781a2a839074547f35258a91b4c72cc5998f350b486a0e8a88a271c9134351b49463c1d4a0f) (k 8 18 0xc540cb51072b63e216924255e65a06555214e55d515314950d454d242449176a92e44967a44eb699a2a690b2bc88554a725c93d4cd153494486a2a990790d40d637d1158fa9241cc757996516068d20635e1a15b214360e376b1d54b55d545848832ee2a5d0ad41e3e216926595e8184e98b1f16caf40d6222b1f52484abccb40d1a4b4ef2bd0329265a068d1690d4554540c419ae569764520e81ac4ba27086de5525ca129c8c5a49032cd6213aa91b4c72ccd20b558aa465accc72e8e44360e9ca4aa5))))))))))))))
(br 97 (k 7 14 0x2364e51b52453b2caf285c64e4eb55d3f2732b49c86c6ea2163a4a732549d1b12665c66670f057d0cc11196da42cb87865a865cc3d3375a371510d55d7218199a372553d45a492b604892fc935251bb489f43cd78c895a2c8caae65cf62a32d6955643070cb869574f55b8ca422b7194ad2183a7224ed72bd2b41e370320e46d2b12ba4c95394b6a22731bada7afb) (br 79 (k 8 19 0x54cc52d81a64718f96193a421af034de328a92726ecf22a8ca644cdd4712de1e7591f35d0f435f6cb1038fa5a8ca2a23e58a3299a2adb879eec1071d4493ac638ccc679d76f878eb1d70f8f94956d1f4f5f636ccf7ba424ce33252664195e486064d9335557f56d1f53d377190d7d92b32d4b3ac659d73323290c0caab8d561525fccc93266aaa3ee321e93bacfb5bc1ca8893a9f25878ef35c58c3c6796e9d31481bde3339) (br 88 (k 8 17 0x4ccfb6c4bb1b08dc3692b49248dd842ecd78da3c43e369915590a6e435194cac2bac1c49d4b38d073ecd643ce33eee6aeb2c35cef83871946a98791f32e1a2bd325ca332508f9971946d27486069289549e1f3911f7d8d7838a1ae699b2c8fbeceb87a72b70fb879763ecb36ba72931712e54986a42b4a327b841c6d4332e068a9212d355172b4a932b1524393a4ab5e0e30699aa28da4e90c0e72ab16e6944ce925cd8d374e46595e8fc649d23f214561e49460a8665e658158453e3eadd2465c661a26687c651f49cabc6d218184e64b0f435f6db) (k 8 16 0x1334f5153dc9e97f2b554839ee7db5cbb4e46b9eeaa97687a72b71f686a0687a726f1f686a2a43cbb35d395b98c2748dade3e43e2a9ea1c5560e8d98265a7258c7d9d70f4e56e9312d434fb4eb6a32e2a9eb6c38d8347d33878a4c7d338da329e8cb43e2a2932546460c55ee3053932d1b819f62667ba2b0f1f6d7133879eebb15187ce56e3048fa428dc0c8f9af0d23686becaaa566bc1c81a3286a2a35e0fad55854c957514fccd85c921e4553d54b9331484a8ac24952158752b91322eac2bada492a5b4920e87c648fa5693a4287a36a8ce59e7b)))))
(br 109
(br 160
(br 187 (k 7 18 0x9c9971f0d72ed2b5767b1b12532e3e4cce317648a56b6ad22ec83a8c7e361228fc6d3777c34848eb46d678fa6e47e669fa4f151252dcd34cccb50d1b8facea798e29f254c52d77a6e24e99d5d432668fb2c8fa5693abb1b4e6131323e50c98a5a55e3f1b4fd278abdc8f91f4ce263be1afb1318f95d4b6268688faae71a4e99ab6422af1f3de3703) (br 193 (k 7 15 0x99a8665a4b1f1435d53932e3f09095a96d74dd1f86a7f1b1955d67b271ae9b95b50e3e47d2d849d693c5435c85aba5a6598e0ef4f9ae48d5d4356e3ea795750e6e266a7a7e59e4e96d5d434e4aba3f1b27e8fa9ecb84c4c50c5ba871f2c71b49e2af705ba6e939df1f4ce264ae1afb15765946489765691f49d134de7249d134dd1f4fe3703) (br 217 (k 7 16 0x47ceb12b2ee7b1b15b75a6671a866591f24d3338c9ab0a92aee3695c3446e3e99a6e9fa4f1529e9b99647d2d32e131311f49e2a8dbdc34d3389a1afb15e262c9d5d678f90d4847bc6d61b7a7f031434e64eaea8a96a6e95896c24a2ce63e47e62273033de420bb84cf4f74c52d8d9139293346d1f2ae24636f78a91b3ed4f40d2b31c99a573724a8dc7e1b8f) (br 223 (k 7 14 0x47ceb27a42c6c719962971f8da8646e6e26b1b99a570d1de99a6e9fa4f1511b8fa5a6593f49e131321a47e26fb0c0a4f1b8a91f49e12f713384a6a96a4286a269c91f4dd3f8dc0c4ad5d8d8c2a4b1b4ae1a11f8dc362a47c8da7295a66ada3f09898b1c55ee4b5374ad314851f49499c35f650ccb1314867a96a1b1b2ba8da5b39516078f) (br 229 (k 7 13 0x4b6369c93946e430344c50d398f9434e52d938c2aeb3d8dc2449ca32c71b7ba2715098d5cc2d3e3640d134aec244cfb4ae4aa18a4cdd970d0a1a7296c9e12989395152d4c63e0cba1a73033de420bb5d61290cf4f74b6369291b47c58e36f78a8a1cdc35d378da26ef2a2add3c92c7e1b8f) (k 8 16 0x9c9971f3ac35d2b2ee7a42c6c33c5d9aea5c7e362ab1f56e8623e48c6e6e11f9ac6e6695c342d381265458f88dc7e1293c5450d1b8fa5a6588dc7d2d32e13130cb8f869c7d33899134ae1afb11f1222bd6fb1c6d278a89cc7d2784bdc4ce129aa5a90865c7d314b61a8990944e72b087bdbd9f2af1f24ecf4fe3703071a267ba5b27849434e52d44d378192d28b398f91f9881aead32e869cc0cf790835d2b2ee127bcf44f607314b63644e4a2873346d1f2ae49d3747e36f78a8a8c6c8da5692cdc50d334de3689bbc496a2add3c26f854563635d1b92c7e1b8f))))))
(br 187 (k 7 15 0x759de92c7d2b32c99c6c2568cc95392af1b7196355c30d69aba1b1b49ea2125a8adab4acf1b8f860d674fec638c951f4e4a8c6e670f2665455787c544aeae99933a4a3e2d55d8abdc47ca3486ae28e8647d519c95d30e370307ba66a4c3e4a8fa42a1a06fb) (br 97 (k 5 11 0x46ce33bc9285099783719764c521b798399c3c8d9de55e1f1509eb5e370321eada0690a7afb) (br 79 (k 6 11 0x43c8a957266995d48b86b0495a4e8f9f6cb172a491f4cc679ee99a3fa923ea88f74cd1f54e648fd261e8cc9424f2587858c3e3339) (k 8 17 0x1715852192a72ccad28aa330f11b99a9e5264b0d2428c91f9ca370321a9ca428fa06fb236236e347d4b1428fcce1e8a9694e5194b5ee2d4aba1f5d4ce067d88aa3e37a670f11b50e66a79492664b0d10faea670321afb18265a369293387a2a7b89fa1f5d29d33819f7a721a9c933879f6b75887ba2a8fa670f266a7c34aea6703196fb29e4ce1e8a9ee4ce0632df66f266a79512ed1f4ce1e8a9ee21f5d4ce067de9c46e1a32e1e7dadc661428fc3ca7a4b0d3ed0321e4961a7da07a72664ce1e8a9ee819f61970f3ed6e7b103ab99640d0d8d90f4351992e548a4ad1b256b7a3e30471276670f4548abdc53a670321e81becae22a99c3c65a3692ac28cc3499c0cfb095a9f1f455338788fab7258688d982b521f5d4ce067d9ecd39b)))))
(br 103
(br 154
(br 187
(k 8 16 0x1994c41ee9e9a71b22b07d4d84d4ae2b18f6a09224fdd486a1e8a8d72450f8d90f5b915a18a7a825fe6495b32c0a82a8c560e990a98690f40e428910d43e36b0915a18a0c552183ae44548396ea1a370d4c88dc344acd7839de7ba1e41d7315b088dbed0d47d0332d0750eeb6920e8da3e8a9de23f033bd156b91b7ba1a17199a6f074f881b2e5626661d2c61d5e1f1921e4794649d2b839434ad2db0d2487a1a3dc2fea226c3d0d23e4ae0e879ee5454f555415d61ab123e7bcf5522570743d0d285724cc99a570f47d0da490f3bcf78cc9438d3f8ca3e90899997732fb4f30cef46d5d256639df2515b5754f4ce062af0346d4f8fc860e10746e3293a43037b9333dd1f61d254861f39)
(br 211 (k 7 13 0x1074e4a1b629c887d25394664a584baac292d8d3922b6d24b272c69c915b6a4e4b20e86a328aaaf5ab114f49e0eab90f4664a41da1315519c899584a4c95192928aa428ce2d395b527236a188dc653241cfbb092d9c90d43d394664bbf58e0c1af318da4e2a53990a4a2069ca4f1b7b881ce575224cb2a4a7c960e236995852586a2b41) (br 217 (br 97 (k 6 12 0x31d2199a6e95915a1a370720eef27250e0e8daaea49212fcb16595f0f20e55d274fe36485519cc0c83a42ada7afb) (br 214 (k 8 18 0x175585391a986a1e5ca728cc949cad28ca64b09279c9072e50f4e519929614e56946533831872ea72929395a5194ce84b0a7243d0d4664a5a5194cdf441cbab09194c883a1f494664b9509983ac24ad0f41d19928c3c9d639ca7c8394665a7224b49584794e4b94649cada9292528f3ec5969c0a4e6f19683a4ac5b029386c49527658b54794663588b0932658b92651992ac72aeb88449e36a1a4a40d46839816593941d3e332c24b67221f494e5199296120e8cc95394f91927d254e742265613528cc972a450ba4cac29290758495c953e9c9814e7425244861e95e06fa41d6146c8cc972a4cc87c964e9895c4cac29c99683a4a52716525995a702939614953946742585254e52762c92e056dbe97523299584a4a3325ca887a3325584a32b693c1cb1ce53e7b) (k 8 14 0x46cb4dd496ce42ae925ca728cc945759641d1e40d462729924a8aa3c81a8caeb2c9649481a8c819df07236aeb2c4b54640d1e5759663c19390a32ee1e7d9de7ba33252067d8fb38d0353d27c1c1d3fbf17583ac25190d4664a47d1943e725d5392332523241ccbb0892664b95a5194ca724350f4e519929394852558c5b4dcb337865c85372ccba28699125614e52527292944909669b9741ef6362d278da72929964de0e6fc7efd627b))) (br 79 (k 6 13 0x2c30345495a9699c3cfb23e4dd4b8ca2a5d6430720e4ccf751a1e20677d3e3240cf796ce495a662a2c3ccd4b838a5a670f7190756e3e779ee4c5f621e71cacfb86a3325) (br 97 (k 7 13 0x2e6566b91650d2b638cb90c1c50d2b83bbc41ee6a49965794922e1a2330d40a42495072bd4963c3c9092b8388cb5d2b49d078d899c652d546730321e83a42436b69ebec1dcaf22d2131e0e25693c1dde2926595f0d484c78790743df62570727f1b4e607bf) (br 61 (k 8 16 0x5855d5a44cac292d8ccca42a4a338b4e486a2b6d49cb4b325a53292a728ce844e6c693adb7d0bab09614653219b494664b951ee4b64e5a702456dbd710db190f61d1fc0a4fcb14332d072e969248cb41ec2465324664a40c959c87d96ad8974491f7611278d99629f0d45519a1a6481a3296ce45ca728cc971fbf169ba92d9c9492e5394664bd115747c9cc8606236a1c0dee2daaace4892a52583a2a3361b41) (k 8 15 0x4e5252068ca2a86aac9ca4a3ed075592c52f028ab3290a92b4a329c90d456da4b64f832365a6ea4652d9c887d24b94e51992883974494e486a332555f448d9694caea4f6c24b6722e5394664a5d48cd0c7dd85390a94861e449729ca33253191920e8d96a5a5f6d897441e92b49248aa5a8cd8486a2a5cad243e329920e5c851aa61e8cc944652d8192b39133575278da8632ec24350f2e519929032567263c1efc4c6ae8fa7e1ae95c6d2d2732181849e36a1c0dee2eabeae3395a4892a495a96ada9f258391f152a3254b12fc8da92cd86896bde2b41)))))))
(br 193 (k 8 17 0x22a9912486c95391259c9144fd7f488b340dae516569c9768d20e46d0a51a869ca4a6590331d32750bb4fe3657515839074351592e544960e41dee9891f46e1a46d27848f78a95d5150d4c6077d2eab0a4a9c892c1d1f454f740cfb425313a9074350320763425310a91b20e8ac972a4548fdd561495394691f46d154c465a36bac853922a83c96fa931094352d8da862430d8384ad524f9df0792a94242a8c1cf742515aa886c1cb324afb6b88da66fb455093dd762ba92c1e72b7) (k 8 18 0x20f1f52483b2c90a6286c0c6b939494cbaab2e1b8cb479035d9ec8da4a41d2532c8f4190348a724ccb36b8a35daac65a06c311e5190742692819966313d4e442cb63646dee32c2d67b1b84820665ce5492a6424ce3f55514207434dd3390d760e1de63c1d1f1a6f792865a3647e4b2110795a669ba3f673361a237073de2b8f1755860e2ee36659154c91b4fd154364a9c9312ec2a6aa9ea8a1ee69cace355e4a4956d575398da3f074548aa5b0911b496425197e66c3447e0e2ee364851b5852d9cc0f1e930519332d4249099a5dc36364267246c959f62a6ab2114990d742c6568da6e214249c6430d8389093e639de95c1c83bdc7dc364aa5099bbcf78489cc6df611f32dae41a732113990a549cb1cef838d72ee1ab7)))
(br 97 (br 154 (br 199 (k 7 15 0x4de4a93a87074851b20e77a57190d73332b83c54a8a2a99c3c8dab69ebec41d3f49e6703090aaa9cccce34dd4349c93cae0e8d91b15e50b8ca1c5533879074b52146d5b4f5f646d39485192ecb4dbc83aaf334f60783) (br 205 (k 6 15 0x55d5ca15266671a6ea1a570746c9c9737197332ede41d5732e2a99c3c8dab69ebeca8939999394f90f0313738d4f50c50a933383a3646d5145533879495455b4f5f62ed514ce0777) (br 217 (k 7 13 0x10f3bc49a9265c1c8696677bec9c87f3be67031554ad3983a1e3bdf64cd214f6066f20e7d8af55e1e4f4bb4e606871195260e43d96929073ed039c93d38d154ca7c243335554f4dd4322a92a72a4cae0e8d8a4cce1e1675156d3d7d896a4e90cce0777) (br 223 (k 7 14 0x1154866671a4e9ba56a1c1c86c6c4ad4b38cebb995e2d30d485194e596abc3c38e1a9ea4287a36fb1194852b83933546722be37030d293a90ccd554dc9ca932b50e0e8d91b455514ce1e25a8dd455b4f5f646d512ec90cce0777) (k 8 18 0x5b1c49d34b154866671a4e9ba86284af32d3952657070b735e1a90c6cb9aae13e994e55e13ee36597320eaf55c45b2e2a32e670f21a90a0e8dab69ebec8699621f194852b83933546720ded741e3641d3925a9ea653e46cbb4e50f03035d39d293a90ccd3750c6662a92a72a4cae0e8d8cb41d1b2968dd45151c64f98f33878ccad3515255b4f5f646d512ec66a9693a5a2df0790cce07772368a8bf838ef7d9038786bafe95aaa9cc1cfb15e9caaf0f20e8da7303378fb22a57aaf0f27a5da7303438fb43d6e155869de63a4307292b9aa28a8c799c3c2cea2ada7afb2a25d92199c0eefcb))))) (k 8 16 0x12760431e0e7dd5c435218397e93b2c9ea5699a128da1b4914599aa2555319ec0c93a3653d2765886c1d0946e923ed0946eae29cbb81884a374920e93b2c7da128dd5c58977031ce6c9098e8a8c7849f686a0650d334ad2742432e0f1546c65a5b1304fabd498398e6ba2677c344ad3d83a4e599defb0c75d95799a7b0337e3c31e0e84a1a42909a49968188dabc7732d0318e819d465a068d22a89a36868cb46a0645503d68b9168842251a2272a7b11b436925799681df4de4b1036b95e5f89fa269f26703242c7103b7b3e8991ebf9134f97f7783890a2695c1c41e4296ab52525a81aa3397791b4cc8dcf48dc578a4245553d90a8a516570720f0d20e89c944fe0f1515e59c6f1e9310d89a4e26e8aa8693a36af13d90a1a92a374932e0e1c70d2cc52e2684bbdf6b7)) (k 8 16 0x24eae9ca624e65a4e5674fe3f1349d33044bbd76549669cc6d4923e8d9374e54511f89cb5de4deba49d8ea4c2452e4a9ba3e50c9ec6e429889bc86ba84a92fb057a92d327c8fafc9ca3ec59092144d274cd094558e50d1b44ddf0726e779f683925116b0a4b133bcfb6b8494eeb4a1313116b4a131b26efb5d89fa3eada431350d3741cfbaac349384a9d66598e77ce447ca18d996d723e9f83883b5ceb2ed638a9077b8aaac7274851f1af1b7d841e66cb58cef3dca31ee8fa671b1ee46e66fb3ae1f35)))))
private theorem closedC4 : ClosedState 0 238 (0x1014000000000000000000000000000, 0x924820924921d6509400400000000000000000000000) :=
  (br 178 closedC4_1 closedC4_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x2001004000000010000000000000000000, 0x4104101d651b400410400000000000000000000) :=
(br 166
(br 103 (k 8 18 0x256619caba973592b22e56f3b20e54657270cb4be56274b9878ca20665e649199a48af35d2a56a1525b9a3890a987de6ca46ccb2a4b52dc5a8fa5b914752e46592745e5b6b152688b713acb344ea5ad66ab31256ac9525c85baa55d98d1493881a5b992eacaa8aaa96f895e663410b5546b225e8dc0cb71592deaa5ab2f333d12f65a7645e8a968c727c8bace65c3d55989de1594fd963953f43d6f27019ec250add6b7292287c6e7a7dc2413b591a5451f64e98840d3abcaa22ed648ddac978cbac947236192b27d730d19a5b886a87592de76819961969f25e819972b2070fbab2ac28b5a7d0fb2a8b19) (br 97 (br 134 (k 7 16 0x3ac28e7290648ae56d42a8a2f28cd1d63988e50ba85348429cab93bd9495acaa10ef499794678a3bd022e5454c4a3a8b195b9271355d54545accec4394649d454cc3fcfca3c6d7e545334fd1b8389f3956ecb12f46d7e639df03) (br 152 (k 8 15 0x3bd2b45c918b5d08cbda9173eecaa2e2477a7665c2414e59936c12b51b302b5a36b512797a37558192b2b4659695521e43eab032d4b365e6440cb325a93cac96bbc4be5677d5477914652336540eb45feb2a8a32bc87798ed0d8c48c3ccccac9da5a65ba8aca32b5ca9235e509b28b2c6579a2d742b60665a5a4b4ca0ad1d6a3192a38925aaede6ca49d3d4b48185bc9d1b65a5b992e56d0979d4b72864ea5a36b2e26aad1) (k 8 16 0x4bc9ba272746c3966e89a8723081c8d179b891b8ccb899f7451715e56166961488755c9435861217371584b197284e15954286d58d3ac24b934579646ea6045c4ea4ed64224eb092b2caa1256914acb46aa1718ba0695914bc885c2a068a44ca1a56aaa82b0e249baaaa19de89de489e644aea2aad65cb2d097961225969db953f40e4e778ef899038dcf4a19a23e8b72765916ed16692250e125c92d5ad23424849a56d2e6ca3450f5949e8d72a4ad092e45cadb65c2832c256d2b4b9228d1304b928650d9a3ea12489723bc9f5acb768dd59512f4dd2da38b34f8cb95e14c2a050a27d2b27665a061768e1ad432cd3f23d26b5a4650c8f5bdc49593f5ac6323ee25c7824eccbd6964abaca819975d2566592f46d23849475ad234889d5e5514f55d616b2815a92361495d768b19))) (br 91 (br 134 (k 5 8 0x5c4b932c93a622fdd618e689d57265d1c5cd5493927a28d15447527572e5) (k 8 18 0x93a3651d549d996b51064fa149b9f6a1ac246ca3aab949194789a2f451d62f25951d632e3556259aac89f51e125c937102424b9b8955a9abac718220ca76998e5f9ee564b9839f71719aca8cdccab21831384972ef3a8609a242ae559328584fb4dd3e41dc56351ca9a285659aa2c1d4319aa29599bc5d1b0d383aaa9bc9dcb2d0e52cd531decd30477afce334e364fd3754e261672cd96719a6e50a72cd973f93cf4213172cd26b39de9d9963bd53d6856aab2d32f321068795aaaa8a5ac5d5310f42aaa1ad6a63bbd5218e77aca752d545ae85e6ca7509b4fb2aa3a155568cc498936b697219a5c982ef15766972609a717204b2b44ea13e779a27551f0a50d310d332d9a759368496698a7c286cd2e70b4743d0a31c9db349d926bf10f63b2d6a45d3f54c9fa635d6168b19)) (k 8 19 0x1414353d2470909191b4219683c8d3e0c742a44eb2e498b368e4f5191285f972751a8334b9a39d4398ea5ca7c8a56d9417259958a73bd065e53d1969d2253e18ea92e52231d3f3bc9da6293979968b986a1359256cca1a96a7a84d1c639ee77c8cea1df236848699a98a7a84d1eca4244a1732321b591bc811a2bca1a4b53d4268e274d134d0931d02919d46b75226d0840ae275ac8d1b088a2a43468e752e424e63b2c93a66a5b44eb59989a1a08c09df999e88dd1d5984848a14b986d5475a125c8a3b04b918e5faa50a5e5314659a151b8cb50d426b23ed1915a37a8e50d2bb8cb44a27c40ab46b4504f3dc5d6397231ceb6689fa8ec749c3999a9723d0765ad4659235653632cc7489720a724c7566a8a3492217481224691d536c712b66bdcb32e45396663a56d318eef9690da0a7a31d173be12e5))))
(br 178
(br 103 (k 8 19 0x1094550d25e83a7ce555446ec64550daa897ac3095150d335cb6b196204e58da0f8f1558d99683872c6ccb41ed66f262868434d14fec72f41d3e3350972c8c4c6aa27a97aeab0c25cab7109335ca5cac631ca33dcd340c98a3e9ed8c8aac69125a99a4e5a9275a5339ea82869314ce2b550b1cfc538f70398a8a84a330f0b56199a84b965e2c69ba3e8a96198a44122e5939f609daaa5a91b4459574b598a328a8a386b0c5494251a6c93a5a8fa327dc25964553d4645761f31a18b1895aa9cb2d5153d173154660f59) (br 97 (br 172 (br 131 (k 6 13 0x1a2aea1a4368e5747556ac6071669430daa83ab34692e50b2d5153d2ba3bd5d4365e9d95d99a4f152ba3455d96aa242a2a86a8b19) (k 8 20 0x96b4547665454558539434cfb3691540b0a2852dae9152b4aecb4a1555de21e8ccf55515ab1aab2d6888f1f6aacb515425ca0b963942ef3ee1a49caea6f0f2c2aaa6f2d426063ed0d454e563563554689ca63a1a851de4b5a286a8496a1303e58e33ec7da0481afc53bbc53b1d561f689a6f2d53d4527e5aa1aaea1f314550946498a9ea2a13038b87dc5cef40c8aac6aac349695aaab455d1a68ab950f9dcbc3447dcfc71b950d126ef27aa79df0397b076b09da5a692ce59b0ab930632465279e919a2a823bd2f3ed13849198ad5c919194c53748dc6759deab93721286bbcfb49a774310d344fe4b87f25a84b94b3262d113e5096651c348495598c0c98a1a9189766aad3b93851c34d12aab1a33035f8b340cb397baaa7eae96b31515094561ecb)) (k 7 17 0x21561bcb330750c4f95b1308516960d1435146e513b44d72752e93b44d6dd6891a5a72e656966c34614d139465bc913cccf4b50568e5952d6f2d491a14b8b9de72a1ab72276b2c6869ca9348d755cb022e68a34c548692d454d12370dbcb522c6c6a8f2f3054346ed2aacc448e869392f50ccb89aaa207279ea36555155766309)) (br 91 (br 172 (k 8 21 0x4bc899d693973550267174568f6728f6d1cb618388bb34eb2e6aa172439d666ac30755557778b9334eb2a72751e6e2bacc92ab6aaa42b3468ae63e2e48358c659735589cb49d9d63bce55c85c8330721d273acb195b1347e5a66d044ddcaaea1f450d1574e566a8a49d36664e5345729d89f172a2ab55589cf451d458982cda67b9de63b941fc771b4691d4857292d9eb44215ca4193f855c90f75c6477a2e54d173bc8ca2b5d0ef9ed8d3e5857550d2f2fc97b4ceb3368e23e97ac293cf5515161e50eaa464e33bcd3335cb0918e9fb06b1aaa878a945cef3448ab1a87d765e4cd0f5552d1949545465aa6c227f150eb56a1f5da1cc46899a335133acea334cb26d3e0ef66a265cd1d0649c7793ab9072a893aa2b35ca20f2d32d43506ab0d) (k 8 18 0x23ea1a26cd0d683b71bcb6ab08853370a6894347dca23ee5d4ae4a924e1536189e641ef1353ceb51c9566ada2a68a0ea9f5c8b9aa89dae54f515cb0d0e56659a394d15ccf44d9d620c9f13e6d15ad1276a7b9475c35755c9795a4b9a2c54b1a8e868ad27c49bad52345c14357224ea2b1b2f51d4346ed33113177a7e8b83adde75237174fd5da385559a54982ef2cc7197269aab174189f9f72f27b5732d3e23ecb38cc734c7d9c663ae57524e8bd85cb09)) (br 172 (k 8 17 0x13d465314548ca2b633944fc9eac68cd5d476394758dee49cf7123475fa3ecb13666ab447d1927ea8cc53db182e67a84a322e61a9f0c74fa54b521a84a325aa4496ab6fe16a912125f26284b34b9262eba38954b4b527e81a5a77a3f3d27f411df152825cc36aa32cf73bc8499ac772cbc2072f48d574fd8e4f5198fa2e4c5df430659a3550b93ad1cad28e9524e8997231da677b965a4368a3be7a12a429229b3bce33acd32fcc12e62a44cb93ae3307) (k 8 15 0x66472c247292b0d454b195aaacc42a65a46d432b55598a2a27c98ae291554e58491b25b07e2a04aa95a7293e2132d23f0d45531c7ecc8aa62cca1247cbccb4a2c544bed256aab311614faaa72c271e391d6848e586a2a2b55598856bac68a4484b34a1a0fc51133b4084265a47e1a8aa638fd99742138f09545454b548931426aa4c55a51515425ca2d563554ad3978a3350944c77c6d312aa56c7f6693086adaa2cb5d6b1a9e89a4e9e8eb46d2d49e2a24e81a3f2f32d439892f19ac146e13470a39cb2f584ad305436394346dde7ba0f23)))))
(br 184
(br 160 (k 8 17 0xbaabaaa9d43acb922b5a395855d5553aa4c8d28a4a9ca254753957596974a29d666a04a7a3e5c9d6334eb96d1c4b48f41cef3de26a79d666c8c75a8a3952646e7665a3e089a1a8de559a955d49f99a34b9447cba4372b4596adca590746d968188dade765d5453965ac316d66a9e19a5cadc819d8919d586cf30abacf49e861a459512f4cd2d559a626c0a9e30e8a55d2d7587b9d68d8639a69361e3e76227893aca9277455b8c367c543a8f725e8de548deb4aa9d526545152e98f40a8e25e66b1cf7918b551555115b0e548a9125d23446d1faa9d447eaaa2a2bc13945498e729de59a9e46eaa7da3fa915750d1746eaaa2a5a5913347d1baaa5ab95b8c6a5a8a9748a91baa9d4ceada8d61891b2d1b4bd9f09) (br 103 (k 6 10 0x15120640d1faec6555186669733d05d66986555721cac32fcb93a8752e56e30d972d142ba89ea3286cbc8d41d871525aaab226468b09) (br 97 (k 7 14 0x39472b2c8d6557540c5e4b31f633151158cc2481c3432e5f552f2ca91aa885cec32b43465d562a84d1432d8597a8683859b2d3b8aa073d10d274b73a99634aa8a32751824e92284eb62a27ac15acad0eb2f32dca585192e6eaa284662aa2cbd7555c4650d8aa8b07ca83bcc745dcaa2a2b2f5d49797f6b1de7da569bd5c5fb2c1a4918a972a2c1cbb2d) (k 8 17 0x952d4eb083997796352f1ee77a5f5172aeb2d2f24ed5497a0e41ccd2e4c14bc956565b3d2f29eaa3451791349d9692da8951a2c345f897b1c8f3dcef2fe26226bf488c7434b32d5d715232a28b2c8c2450d9a75a3e5d448d370d134ea3195c88c9f7795459ae59685cde49daa8396335d5561205cde5cb2d13b72aeb51868334e5bc9750d5444b6f39523509a28e5614b519a5ca8a72cb67a2aaa389b464a156c4d453acb6a9e7daab098aadc65a068f8cd2e45c99ab70ea952742e4eb759689daa92f5ac3352aaacb67a1533d5468a4b50732c65a7483d45458689b1a67d2449daae65adc69bae2a22b1951459646129f))))
(br 196
(br 103 (k 7 17 0xc0b9498a2b6b20e25abf2d4b9b58cb2d4b93790d4c646554953455d4352d3956e75131849726691472aaa91e545aa624aa2a2a50d0d496a86e534519285312d442a8a1a96a4d0949896b5113142553152e9315444b5525ab02429cb152772a5546196e40aea50955645613959a5ccb5092ba96c6416a4e9a32f256aab0a8696cc461a625b96a849365cc54eb59) (br 97 (k 8 14 0x25e93a47155443062a72cb432e2a5acc472d149890d574e54253aa88e5665854355d8ae544296a72a8aa8a2a5d2ba4fd4752c8127e81b2d9918297996e5332aedd65aa892f41d8155d431caaececcb8a8a1dd59d65515332b999613acb68d552d989d4212818a90d7296a13b5cb0244da2409cb150da409cb0909fcbd1baa96a456ea46e5b31103ac8d651a62898b55559b0d3a8b0b32c2aba72c552d4c44b65e17e39cfd034dd9683a370d26281aae96868cbcef0e597b1d07498ef41e462dca897a37314b5450c140b3277c548ac345461a84a2ae522a72a1ab6b44bb41) (br 91 (k 8 14 0x4d555314252d25b152741ee4ecb51f464bacc6764b5314562fad2624c6a24b442ced576062a4ee54394a996a329896a508b526aa244c5aa6c8cc24eb8a9742bb7519a7db965a32eaa0cbaa8b972cb61a84aa2464b0cb58155ccb8a92d43662751314552da3aaa2253e5692d7286059a5cc7d131124ec342e561acaeb152aa8dac3094c72a32a11612c0ab3152125ccb43348a5cc34aaaeb31d686889f2b6762b54720d97151478aaeaa2cb46568e4a915aac34a1a1a84a2ae52e8614d18aae447d7234b9472b348a8d25c9a272dd55d554c291f2e6ab092aaba9756565b3128e4ab6a5a8b926cebc291b3aeaa276cd2e54f72c34eb41) (k 8 17 0x1154c4214cb8a9554b6624c61a7515a48909728913952be292b425154c44c6aa959cb8f3a9314af2a9315a72a56555752d4bccc509122569cb15c7974839078b8eb4b4a2cc448c54aba3709c7a044a93142472c5426912812e898a1b552b52b212e5498cd1ca9310a268e44aada5aaaa8a8d25d22e84958eb49e5a849093ad2d49e2a0cd65a068fcbd2d50e63471453965a98875b1cef41e1a50e2b2325aa2a121c7578aa620cd2567ea3b1c95a3293a62f712a8aa8abf232a7dd4a2c7d963dcbf47d5a43509544ba9cb2d55431a750ea2296a9d34eaaa8cc43de7642596aba5b1509a9584aa8a128ad165e2baa2c6465c548acc6860ad898ea609a6669732d2741d65b556143365a9510d1c89b4509d7292b192f23053638cbf489d65cc560f59))))
(br 202
(br 172 (br 103 (k 8 15 0x3950f0b3396124d89b9890d394b3345864550d4c519b0951ce90926d3b232c3c98c34eefe51561ba872cb515436aecb21a2d4955d51912b0d455459597551515879514549d7293d4b50daa85cdac8ccfc8f3442862ac2a8a2856a42aaa689ca390b59e9cabaaaaa2a1a1dea928599434e58a9742167a3953aa88154b62a1195aa5a32a8a6892b3d454ba4b4fcbc19b795449d30cb996a8a9e83723ce58a8e547e3307) (br 97 (k 7 17 0x26284a2a9190d40cd15f83fdad6325d335b9032cce53461ecb10d3a886ce96e7193d348ef4e8c74ece53450d28b9d498e5428d1435423945e62aba875aabbcfb3ae5a43ce54ac98a5ad10975bac65f9470d659753955d16b3d545452aaa29ca9bcb50981cbc4ae5a332b55752d9ea8a4ace55762b5718531d2b5750d8aa8a12d3ac36ab07) (k 8 18 0x8aa4ec727af704a96b099e961216822d662ba9ca15a953965a4b57917f2a4d15e65b3d4ad41aaa8a17298af2752761a1d6bf2e4d38acbca296a3a8b567506baafe72b043dd1f4ac9d968952d67a4b68a18e4fa4e53b2cc138cef3acb98a8c7245273acb9334d186d5c96834dcb2d575551c82e5cb2d50585554ea9e93a1d49d868304f7899de719a648972e551c7dcae2b070c72a4b3bf896a55a2b1a1aaa9194550972a1e4f5453944f4754aa8a72cb4c2abb191deaecc44da4ebc93b0d1ca43563396762a50d3965b15979632ba72a1aa28e58acbeea22aef4fcd143ce560945274a2cf465c56c21cb2d10f4a96b3d25b4518e72c547293a8aa8b0dab866c653b49c72d14956156d575555042329da4f2d729a2c2a82aa9d49695277cf49d0e5554ea4ec343950d96a7665c560eb7))) (k 8 22 0x2e47d0713465a84b343356a335ca2252a21abaa7a8aa5a84cbc5cab486a2b6146cc141c8da0fc518283eccea6f2aa8691b98a2a2a2aacbcad58466b2d1b41e8e5d22a47cf7ab9de8d886cacad554e51d747978eb83a4c47e5e49cf7ab84265e9faaec747d968da0f2308558d9a5c9ca47d13a2824695aedfd4758c9ea4f611275754763a7e779af4fe3f5546caab96123ace527672ae4c2a7a8d93db0c25458a9472e466a8ae519a34d561a25ead5551b98adc2aa93c0d0d454a29cb2d1ca779635556f3b978bf12e93add9615d4fce597c55272bb234b6ae21ab7206bf8d8aec549dc360ec313d1a29fcbd1b41e461cacd4c4b95556ecf))
(br 208
(br 70 (k 6 10 0x4c484d15194346199484a8a2a230d161a8528ba515d4f4952b6b385141869455b49d8cb94609962691e31cc12ea462850d32d3b61872cec779d661973571864db2d6e18e549661bd73592dd9f15) (br 46 (k 8 16 0x515552b435454b51dee52c2a8b02226c0a8b1543456cc6f2e48954b50d45732435721cb15b49452d48bc54e584aac1fe5eb5915ab996839ee4c509719129f2ea4c4698a91754e8a11f3d4b51572979aa9553961ab71635554720ea6779a24b509455ca8693121eaa96a4d4562e39495515094c56d2a2a292b0d5541a49196a1298cf496a62a8a329e8419221ac368a5a9347b96e152912b4e5638ad5f9a660c55561154c676b716e5f8a316c972dd96759ac41d1f659ee699de758eb2e56e7f27a2de2ae34f8a8cb5752d5555144b5caaaa8b3d1de72a1b1522acca1a6893460a1a2fd96436868395c77a064546586885688ef729452d4e54562e931ca68a1ae36185e55130e5a66a12e55b5752124ad1441d2f9e89a6692a2d493adea5cbc9598d540549738da2a149b0d12b93a622de122ccb7425425ac559f59) (k 8 14 0x10d21ae5554b50cd4a96aab22a98a1241cdecf12a45585328a17296a39515254b5678ad1b4454da3e93ae522a952d5575916a8a9554acad39526263093accd409154c5090e64622b4719683a7cad212e5554c2a2a86a5a9899bad5b897a3709334b9197231097299a5caaab76792d173154c498c5c43cbf659825160fc52628a915395559d8bfa3ec9a1ecb28aaea2a96d5ca2aaa86d0c334b972aaa56c1f8ab713b97915abac256982839158b82865ebf98265aaeb0ced6e28a8ab26bfb0c4b5155bd5cc117261c1f8a9f12d2e50d425cac292a5a8c32e62a4545864e7ba3ecb64c5adfca29cabfb048692a1f49d2562b0722aa2aaa9595b43e2aaeb245)))
(br 214
(br 103 (k 8 20 0x41c4ad1f4bd1b4b6122e62a58e1a10965d551598dac56d03395558d996839bc21275aa88fc25cab70cd72972879855d43acc48cc35551553a92a72cb44ac4d9d90a50a5b152ea1d4b5426ba96a7a72b0a25aa08e2869d4e5aa8a14b62a1519a10a41a74d12858649ccd5aa0472a1eb72ea988755e495cf495394b5aa955254e5868b54b4a18a97498a324aa1a9e93b2de2a8d978728eb274550d4643948596a828aa1a468fac32aaaea5a8a90a394eb0921a5493d1d6aa8a92b316593d5551522b31a18434ea4acb5410cd96b9585136509865cc5472c660f59) (br 85 (br 172 (k 8 17 0x30da5849733d1074bc97b033d8ca4ee5095586336d0c130c5f26e125ce14aed048cdd4a1d544be3295aaaa8a4f0d12f0da0e96e65dfc669725b997796659d584ea1d48a46460b625ff3a41cb7abde58d1733d33a97d45ca19a754f52a5e48fa32a3a56b09d41d65f55256eb2d12b51d5d5465e1d493a972faa8a5cbc8a4f5514a982a1cc42d4b72e475afc5cb4e5e26c4291ab9608274ad97a445f12b4265e7330c39987936589da5aabcbcc113684986cbba89b3acc315a659869117eb91c6609d661973578397355d3b2fc6397eaba8e61b2e8715) (k 7 16 0x47c8fa0e6f15a9596d425ca5723683c5c2b47d2a4cd4a90d729155a95d55484973151730d2ab313a872c355d1733d4b5314548a212754b45cc54554eb3125a98a2a451c91a21283af3553950d4b448987152e9554345d4ea4a9cb2d4c47592265c5486a5a8a974df8f2aa44d6d63563869272eaeb4265a8aa6347098b34b9aa8954f4b517315568cd728cd0e596aae8fae68eb7)) (br 91 (k 8 14 0x1519d99ae5081254ea5cdd44bd27728e5c291f49d172eaceceeaa0eb5525e3aac2e5ae88fa7a9f51e5b091472e70aaa9ca3359d9dadb0d0ee4990a0ea7165a5a21b3b13472a8e41a1497a6e934b48d5cc54a3aba27cbab02ad51e2a46d2faacc416b3d4ce322125ccf63e93a822a31947d27868a12e58149e2a58c0d67b9d5726199a4ab94575639fa82a3dd65a9892d5b50d12f96abae520ea1d54b513f574e54365e21ceb30cb983a87159d8ba9ca93c35095541d495aa9074bd57635cb2d4c4a1b02abc562f59) (k 8 20 0x4550d4b65e65a868d92d1f60e5550d4c52d1552b472a8c54e549e3c97a0e22b3165a06ab9853965b47196aba065d5153965b6b0d13bd0d13d57dca4362aaacb4a121a84a63039788ccf48cc5472a2b2dab8a156895a628cb2242a1b7355e863448cc0c96a6286a2a40cd15f93140c9c98a2b0f6584357248c5555838554afb965a4253181cbc4f64e9b89f40d0d206bf97a1ecb2328aa5a65d5c50997430c74352b8aaab0718283a4f96454bab4a1d4b5436aa72a2a17f033acef4e9c62fd0f49cbcaa9ca60d8477a1b430e587b2c8ac1e761ca868c6cc6aa3965a55d2d8acbc72b0a5aa2ac125a8cc1e2e12d1150daa9ca8a96b2f142ad304554ad454b55fb2d072aa2b5ca5aa2b172e909434ae8da65a1b1522b852328aa1ae51751b59))))
(br 220
(br 70 (k 7 14 0x1314348c8c2c55513968aa0a7a396124ee6286d645d51f1969da3f455b632615276967aa08851caa11864db2e2a564e58689db031569662b703457254cbd0732eb23956ecf1151855762b455053daca1209d97a0e7bd661a2c3595166219a83164755fcad3956eab) (br 58 (k 8 16 0x72cb531435152ea8a9ca454e5e2a4c75a1286a625462b4721a98a13230cb394852d632a8aeaa08e5255995762a3958d49d515d5158683bcf7aecbd0d4556198975585072eb0d2c2979825c9dee596d642f2aeb34b9425ca1097290a65a3f19c294347eea11b7797272cf6822e58132c692ba729df598a975119456b35d1d634a129518149efea3e141798cb36b29da4e4db965a454d1988eb2e45cd1c232cd456b25ca4ee586adc728e55747d5462a1cb3d1032d5761298a1a1ca39503aec648ce1575504959438c8cb4edcaaeb331528293a330d15d5ce5eb599686a2b311614ad078692f30466b2dcb2dacb0cc2a2a425ca394de435319196e3353b2e439586939731550472aea8ac24244cdae8cb8a9a24acc4669728ab0aba9cb0d21a4a8b74bcc372cb6b2cf) (k 7 19 0x334954b5094c484a633d13e72c545c99a5bb3c43cbf65961275828395d34485255853956d43541425314b449dcac28e596a633d232a0a1a96a7441a1e72c556e27a4ea2a45531c98e5255152d6feb713aad13ac122ac2d8472c1d3e21261b2c4b6aead25672b0486a57930c17292a5adfc8693ac292a8ac1ca2a828aa1a98d0d5759)))
(br 226
(br 172 (k 8 17 0x4552dab93b51b3a43f264f515614b5bfaeab5b04ad0ea46aae87a7625c7728c5d40cd15fb2c4650d8aaaaa2c1c4b52b30a8ad85ee49c4aaae9dabec1cfd8e244ad5f84aa9e3e23e98a32ad091a633f6390d8fb2e862c2c9c54b5514b0dd57f0cb96b95821caa2cb4953029d9579398155e5b1509550e8ebf9cb1983aac5152d456ae3d946ceb26bf915276ea43cbf13f29d8e5fa3eab658c356887a2acb2b6d6555454f4a2cb45f9825c8396948d175871583a7c17d133acb9a38ef3455a41d43aa92d7291f1cb3d09b45554a2aab0d2ae65c55311559e8f78a93a394b1dd5553acb7064652d4c5158b90d11596a1e9395d9bd5c8ca2b0750c5ed3fabafebaac2a1e6e76b709b335ca5ca1e5e45496b1509126d5250cf430d094e9425b96a7513661d5c98a35964f49d9731522b31a1945173154f52d4660ecf) (k 8 21 0x869314352d4ec72974738f1de83c8c455314252d1cd1c8692d4c569424689ca8697483a04735f0cb55d034b4736b196839c45adb49da34bc8e5d38ea41e2e1ca9314341ce28d9d425699d0d1b5859d849455566286a5a435094b45a39c793f4ac9fa0fa720f1728a72a2a86a5b8f2e8b53945a9cb8f23e839078b8c146d0719683f071e753790927b15212b6cb5311153950d4b55dccad2b6b02c2af22d0fa669815c92d424d245a39154c51a2aec747d433bd1b3dd0724e47a36779ee83e9e46ab262aba3e96884cb7361d45d4f48fa3691d75452ab3128a72aab0d21298a8a5d58d5e4b9516aece88dc0c54baada228caa29ca3334758da9394eb2dd396128a96d8c84972bcab45e61a96b94bcd5498a5a84ad3539dadc2136b1d596395558da0e32d07379079190d4251a212e55556ecf))
(br 70
(k 8 16 0x236bcb445b99e950b0aa275849535d514e561430ce565856adce59dc54a2b62ceaba8ab32c2c347285b986ab33d9681a3e1a5134a94341d3b1732b4bc65a77198a89db955d07740dca4a953511345cccb304adc292a33d5315a28cb4ee822075d28a57e8f85122678ef619729dc567a1428fadc8f96661ab466d0ca2b061246579575515b57525450a771516b5d543a889a8ad161a4bc63b2cb7194952761572f818756084ab2c6940e8632d742dccf658bad746d254baadb0d9dc566359)
(br 34
(k 8 16 0xaaa2a72a4c3e99a3921a96a2a51515394d25d1155c85d348e516d1c8a9ca5b4bb231caa0a622e4eb8a8e5454b0e161a19ae52565a2e509aa8eb335024c498cf52d456464b58d5b555434b94c44368a5696a4d21ab6d445ccf4848e675c54bb592a2bcb6a9e8b0ad33d54545728e586a5a424eb8a860c24eb30a72a1ab930a86a5a98b34ea25ae54549f98e779a2869ca395c67be0c778b97292a6891586cec2d49a8ac5c568e525456b1cd33061231cbf305d655572465090831de5aa0a12e51ca96c349515d8ca8286e159a75acadc179968e4a199656a5b3d55509455ca395515556d4561a4b50d555a20a1d74818cad42875d8cb94574ef5467a8cc54696ba68cc472ac28a951c2c34196c172cb445d2d97a864b47186865c5503c29a3553ab0c5a8fa5c99acf)
(br 22 (br 172 (k 8 18 0x2d5511353d4548696abaaaa4362a750e59e9578a88cb94b55d53145472cb50d1a3553ae0c55e2a5550d42531454eb1705ccb67aa0a1286aaaa2aea12d556f284e95995d4721296a268bcb929ea8aaab7ad8ad2a9434849d696e662a0cd17c691f49126cebaec650915dbacc44e97972cb43963244d996055d96a633d161d4ad2c0b329e8e52574a136cbc2c5425b3d4558597915a1a0e869a3553aaaca292a5a89aaa88ca12e52e67a09b5a676a2a4e84aa62a1a263a44b5232a896ea0aae96aaa86b0a16e55b7a86a5f2d40dca5ab34869a283ae45ac24eacf) (k 8 17 0x18e254f62a555854552d576ea729154b50d344e52ee3c65aae818e596dac262de9d4b53955d435154b7322f3552d56d517524370a40e2f471de53a0f2317998a1a96a2a7288a9cb99614b95a4deaaad8c24722559d5b52d435452d4e525a72c54ba212754352d614b5514aa9063bd5b15212e54983a96a72a1a8aa5a436bb991ca8af045a62ba96168e39486a2a849d425f474ad63639de53e9c3aa1a5a9caa2a2b8391aac5a8bc96b31435154250232cde5d4b54351539646cf)) (br 103 (k 8 19 0x2d5092e425ec36a579989363e9314b59a84a04554e58d996839bc8aa12bc9732308f99709436aa72adc7292a2a4812568a84a62b68e52561aaa886a12850831943586d14b526848a8b27142c32e472c2430d0972a8a4ac6424e9fcbd61aacc67a16665a62a28cb2dd075d5d16c5996f64e2de12a9212ccad62a19a84b94b943c8c92abaa82206b9a3e5092b5d989194c52786859c3166cd1256068fa7731aa9574ee2a24e86d54e596cbcaaa2a40e634316a39496abac2a2a28e1a72a74a1345864d8e584b2c3965ac29722e62a334c32e633073a88685d676a9285994b62a0b5aecc5194253d4b495455852628aa5b55394eb2f0a92d62a1ca4aad4d19e884aa50d204d1268519ee9d3444553abf186399228aad4eacb0549865d2e62a8cc1c2b59) (br 91 (br 172 (k 8 17 0x434d13ad5493a267588ca26849d5452f9734708a9d58e599a2ad10d5c8869d59a49e12e51093ad52639de68a1a34cef32dca395c651486a2ae57b865a6e42c65415d5554550d49d312c61cd2726cc332dcaaacb4baaaa86a5a98a4e50e265cc7ceb8327e77909455ca5d56d4c555688bab955513515868ef4fcd109a8ac3736394d1434f7c18aac34c09193ca7ee5344eb3b25a8ca622d49a8a8335ca43507256ab2d424a391fae8e596c6531302abc54eb17) (k 8 15 0xef4fc49e7aa8b9472d14a294572cb4aaa8b310abdd58d6752d84b0298a8b152aa72c3449e7a4fd1f46d27aa975574953965a27e72c24729a2b98a955454aecb662172a3c4d4f4c61a7510d4c48696467aa87556915425ca2b6461cacd3ac72ae68eab21a435134c489a8f0996872cb486a5b572af53499318fc5c574a92e579aa9095e52d435ca0eb092e5795682b6637922a86ae472da477a7e574953a93f72c27662ba54972bcd5484a1a96b94176125c931bcab449eaebf99683a7f4e515154b5315a4aaac2b4961bac24aaa8a72e0ea62aa9e8b93ae2a98de5c92a455eaaa8ac2aeb52c0b3b095a71f3b)) (br 85 (br 172 (k 8 18 0xa9969353d5454513ea3a0e0ce419371a20e63936aa41ea30d1868b85cc1c41ef2cc8e5614be5aa0aeaaa92f1ef2d9ea121730750d2f86b9426d5a6090226ceb19c24d8e59a45521a6ad305ca31ca186c54549cab50c734e2a1ce7a35a548aa629684c67e4feaea3b1c99ac2f721ac292a609a2bf47d96254d1568c73bc86a331f45e864b5554555d394d10c72fc86bdc84dcd9d658aec550dab90948e0628f0d3955596896d563fcb1a64c50d4ad8e4b91e40d2d5f847b2cd37b9de8f895b1d1f25c8f3bcf79defc96a6295931aa92d8ac5c31dca3455a95931aa919505754c50d5552d2af15cd919505754352d554b9cc515e5d7c31cf77295a95aaa22a84a3286ae6cb675572ab2d40d1fe592d8bdde5e0cd304b996b0a9ea82e51ca4ac3486a562e5ca56c5468d560e75) (k 8 16 0xf741c63a3e779154b60e5d1ca5723683c5c5aa2a728eba71854b55d3955584a2a868aedd5554566242448972711364897296a1a1d3784552d576eaaacc4b9725692eac2a2a72abaaaa5b091c8aacc498952b50d23ea556d6d545394a29cb2d1ca4ac345a58113676428d296997152e896dd54526284d545aab497a8683cac96adaa2a2a84b95278f1133ae86455094b48aa13a797a0e4ad2d4f5154c48dc2766334eb4248a97444a2a6f34865a07a719681d7c96a066597587470ea12ad4a8b8f98a2a29cf784909454849d77e112c723cf741c86a628490d2b9d74e45509212349d70723)) (k 8 15 0x226936053b32e2a5d55d4555598985574e596a1a18eaadd545103154b4d1394aac34bb8f2ae41d963be06286bf31cef41f4e4b497a4eaba370320ecbc1dacab95a65a368392f40d814b5572af4346c5fb2d07d39038bd1c4bd6b55d4363896cbd4377a0f2327aa8883dcccb8aa5a4bcef5d5171972d425157284d395510d4654561a0cb96aea86b95556888ab95853444ce82454e5969422ab3142606284b59d72d28303af8aaa2b0d394d19dcbc72a82baa2a96d5c4c51943583b98eb9daaf4321a519194b57ec1a765551587b2c465854362a434d1aac1ceb59))))))))))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,true),(154,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,true),(138,false),(150,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,false),(172,false),(175,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,true),(88,false),(82,false),(154,false),(76,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1.result

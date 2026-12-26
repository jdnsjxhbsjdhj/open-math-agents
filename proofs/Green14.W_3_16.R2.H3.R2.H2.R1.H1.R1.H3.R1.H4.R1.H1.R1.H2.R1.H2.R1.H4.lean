import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H2.R1.H4`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4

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
private theorem closedC1_1 : ClosedState 0 238 (0x1008001404000000000000000000000000000, 0x105511c4109400400000000000000000000000) :=
(br 91
(br 143 (k 6 10 0x4e51b1ae59a86146d7346373516635cc533cf78d913a1cec2bd13384bf6d98e53d1c9db2e9e94521d354ed135f94528d274d53b21da2f318f0b) (br 157 (k 8 18 0x34d8462d34b0a9b350d33d0d25926e5861a9ea6aa2937435454d5e697834afb615353d4d6d2a926a791612b6babeae2a2a7a9a834873610d33db48f3b91a2306cbadeabdb66ead858bee9e5b4ab9e7756554d6d54589885db5574bf520e2a6e5479a5eabdd4b9ab6d4d161a26b3729b131835b55fcaa8b0db0d64143b6a1a9793fabdd5a510a97e56b22b68a314a1aaf459eac2b486290a58a8ba10e4a2b3b71385126548538454d0b4bd0ab095a59d1553792fa5b52f5372a6286356f5a6869eb2aa6db6eb490e2688b3344b99624495a68beeb60c6a957558ab2e2a8a6898b0db08d2a945c54ac553486dd56d4d69e66c7daae6bb0ca2a6a70d4c3161abcac6865d5452c69339) (br 164 (k 6 15 0x2b65f9af2524aa3a5eeb1d6bb2cd4b1aec327e9ca4ef30f325eeb55e4b4325e5b4b5316a650e8f370c6d165e4beb24dc3de8b2fa99e632b2f49d4f29f39a6bec5b69a4dd4fa3cf4535539ea870b) (br 171 (k 7 15 0x15b1af533eca9a6c9e89ea6ad7345f6a31ae7ba4c7daecb32a7431b64d52f6ba9f1b0db344b37da3626a68966fb46e9ea18db2cdaec327a4de1af327a4dd5d4f5f24f69a14259a1adb50cf7a3c4c4f53fa7926a194a56e4f0b) (br 87 (br 192 (k 6 14 0x9ac950d6a5614f57926a9eda5593e49aa7ab4af27cdb49aa7b991479292551e6a9e9ec4496268b52cc8f2bcab265) (k 8 19 0x4f49ebed371d63cd366bd0c4f69aa39e713139589915e4f26896d515995e5127c87c8f656d156d56431d12a5272b4ab2e12a4d142889a7ad7106c3186c7344d21a93e68a34ab3832b29adb46b9ed43731894e4f9a2868ce5692a4f9529377095b53ca2d0d2729b133d93dcc94d45c7ba7b35b692f3e5395a55d4f49ed347229aaeb1a68ce59916268da470adb7932f54113452e29ea1468976311a93e68aaca84a1a269ba7a39c194f1874343537b68b0ada709a339273a927399112589a3695e497a8679a275932f1c4d53d7d8d7a1a6e3e547898a19066ba269be0c4e69a79a2e9adb445d2f6b89f6298e689944f5436b9a2639867bb9eac51d594d52f3e4978e70628d432ed1b3acc344cf7b91378b893c354397913a6a4a53ca7d0d253de6b9d)) (k 7 18 0xc309d7d9d689b5cbf3ccf711b7c8f96a4d21e53f3de8a528792349d3deb22ec5894a3496a89664790696bae2a95e49ad649abe7021aea9124f9135256d2ccb523c9f2691534526b591f2a5dc86bbe4b69a5a926a7bd643ca7e7bd147c946428f95a88db5ceb54e04a5d589adb47bd649ae073a26e53b0c52b44c5226d724a9aa7b81c7a84c7))))))
(br 121
(k 8 18 0x2b5c33712554c4ce30a94ed7b28b4347d0b4954a2a53b26d355783d94e9badaa92a697d0c2c5699ec2d357594956479224a2abacea9a5364a9aaa495112548faba8895292ab123e92ab44e63eb570953564a19c33b28670d1e26bf49c2d456a16925cc5d1164fa243911249164795e4a1a1b5913e59d5c5aa4b495088b2cc3d9668f2fe760e321d223da2c50acd5e27a86d9cbf0b570a4e9acde06c30509a5395249d5992a187395a5591ee4b9a48936d4a1595090b81a92c3538a55495a1d6a9254a32753b2771328685a6ac35f850a924fbac9db0d135db4411aa5598b3baa6a0a952acca7a2852a6b455f96a2a4b54d41ec71a24a726d525ad155e143448f2bcab2a116b492bd0326f3b618e32948fa86719369eabc2bdc69bb0e4ecf)
(br 86
(k 8 19 0xbcb84a942c3a94a127a6bed374bd258187938d0a498235f671c9d431b645b855e40c931f2af3f88511442e147525f251f26dad50e27255e56a4a7b4d4bc4be4e4d9c3254f849606633e49f53b0c4f5164f5f210285284284c6388fea548a4a4953a1424995f43093a19c47ca6ce108a1a92aa95d8c35ab5c15f273e54a5368aac92722459184b12a82d6869ea8b3b45ce22760e293a9d0d17b694745cfe47e1627d520ee8fa04b15647129a9c96445d4d92a24a28aa5a8819292aa970afc9e891abc9b1f2a50fb57b0e86224f9b094d625b96845296af92768fa8b599c92b4de5e1c74754d4d0db579af1792b1ca482d174753c852549452a5b9294a22a4595a742108a2d0ca2ce4a9296b2d1)
(br 141
(k 8 19 0xd7344cf1a4f92d27c8f910d344495235cd130d1e10c9435cd1b9a3e3151f9dce42ccbb3dd8a6b9254e586688ac6d98a619a21a2a91e5793e5399d9428f850a3ea92768fce4f9518d44ed1f9cad230cd1449527c87bb14d71127ca4a9cb0cd147d1e3f0d11a27ca8d5e34834913612eb793e54d4e676254a550a3e490f76296a6b8a1166bc8f29c9f33b619a215e539a26196a8916aa923f393e546531667d9ee44d3b5d9ae2bc9108f9aa4a62a84b5618c33859e68974718c32bcb3759ee294a36d9ae4ecb3678c333da2671863492650a3e710a73acaf4ed860799da72c36b93b494952d4e12a59e30ccf689ec4bc8d75a267d8b5709ee6b94d48d2f23f3b272e1678891e5793e53d4e5862253d4e5a285)
(br 81
(br 146 (k 7 17 0x14550c2c4a1a2a87472072f25f612be51d9e7089da6d24a6ee4a3ae24bec29eea43169ab8ac29ee64b8a9b351125893b792929e8eb9ada42fe9a9794d9a895d7d5324ea1b025096262d369218a50d153dbc9e4a38e15c53d535353c8bf2c5167baa4b0ae2708db3ae8f39) (br 151 (k 6 11 0x112b4ab254a767cd0c30cd17dd246d97e50cc52a5ae56563619d64e559525c22177518a63bdd63a2cac1a2509635918b493cad2316720b138712a6d151258cd73dd530d) (br 166 (k 6 11 0x30cb14590263a24c49eea9153590cf5090a498d73dee681be45a96d62d2413a5adb45296b91958896747de469e2e257ca289124b1869755b4e1a4a7b39) (k 8 18 0xf9a28ea5aa6a48d3524e249aa7aac935ce9c462b4a2254956485ac6a93e68a9ea141c49b49cacdb44ed123cc35495292a5887da573b51d4948c9dc3448ee27ccf4a48c39ddb58a4e89393b51cafa2ada4ea24f95a8a7acefb322b6c7e6b3928ad6842962911625ad14a57cb12294b52c4d1ac959296d25753d28ad6de5694493b1c6e1a4881b1ea4c351f4f4c8af2a4a3e8685ad66db3b27af927b231f65b63f359cdd45e585a2a1a4ee92a3ad25d471ae853cbf4ad86bb9633b56553031b6a8af948e7247e6b6b0912c471af8a52554546852b2eb69f37162a6a2c4b8947ac8e258853392721ef234d71258a243dd5f51e765890a35ca72d4f72ecb333d4281be4b19eea9a1d843dcfb9da8e91a1654c4f2bcd16188fa1a2ecc32bebaa5254b11f253ebacea1ab6a7ac54d4b52767357))))
(br 146 (br 61 (k 6 12 0x2a4a11273dd522a5433ed5e6b9c2c7344136a52869ac3152bdacc50e8e97a2e68afc31cd12fe2ea694d6195b58d571770397a8e8f) (br 56 (k 4 8 0x1032851fc4aa59928a9ede4a3a6b39) (br 51 (k 6 10 0x40d4d36c6dd7ca1a9256eaf2f45d4719e6d9491424ede4a95a56197850a24591a5b90b3a4aa49fa7b69a68db344e31c6c72ce2e85) (br 46 (k 5 14 0xa11eec535c48942c331cd111340ceb36c65579ae2bd8e61869599224e4a9688b33154285) (k 8 17 0xbf16757070d5e92c4d34899b6abd1c30e9a38e2f430c7344c52869228491276f231cc554949a689fd36d21a6c32f070cfd5749d394dd438b8c535ebe5a4591e5496194d1d66bda46b964791ae70aa4a7a86ab9c3399a9270af195f74955c939d62f2af2bf63a2c0e5e24ee32ccbb30d4344cf7a3a3c639a24e9422a49f2858a55c6525e9ccad7e598a4d35861d71736cc320675a873514381aae50e932f22747478fc13ebf2cc70b1cc5548b330d4a50c4fa5ea9689423ed0350d7d292b4ac32f57c636934d18a68943351665d986a1a267bd1d1e490692349f8babea694d57d863ed635cc75c0e5e38cdba38b336cd734453b1c6dafc719b6899d7472f2ab857c9ceba4ad235cebb0cbc2ccc31869d314a1a48c34493db4d350a53))))) (k 6 13 0x2bc9352456d8e6897e5d9869d9ee6b9b70d13b2ecbf8193b56db65153575cdc16a5894b494dd43619a2fb)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x1000001404000000000000000000000000000, 0x105591c4109400400000000000000000000000) :=
(br 133
(br 141 (k 4 7 0x75a7670c7c18af95a66270bdc3e66317) (br 121 (k 8 18 0x29cf715252a7698936b72764fe564fe3e2ceada7a974ccf752c7ba1aa3708a4926525464ea96625dca69642a676f725a8f9fd4b28e2640d332f2aca923c952f745d3614a2253a5193f4d5531f07b665418fa872f75afc14a4e95aa2a6b3127696952a3a2f134f57e5baec27e70c34294a91c4ada2856a96771f12a3cad33d149528a48d2a5a2cc42c4a58f91f97bad355f81c4ad0c63e50a94eb5b84357e54a953d3ed76d30b116256a7c23d2ab71f64e28a5abdc9f12e48a8a5ac7c2d4bb9f9eebf8984d676aca8a55bdd312dd274d8ad274bf70b2c22c2b67a95a9e4e4c55b38c29e06c3cad430b52c4a54b9d669cfc5a9a651d1d7ec3) (br 101 (k 8 19 0x6916a5692af91e49f2d71f0d331d795a4b2514c54d4f251d2b2b5454485595aa6d65895a45596228a252213ab125cc72d4b7348a2ab453a44a4cace62c4bf3ec9c0ad98a7af9565695245b9a4897b94e4f9315f8d12b5576392b2b48993a6c2d4a32ecbf17ead0ada296a62ac45d96256a34244ad7caf2b4912b0aadee4f8bb27d6e2d34d55e4e15a1f2ab4fd5d438fc4c1e48916658c7d8a5f8891242cd655a47d3ae128a62a6a274b124ea1a5eb54d57e25d6ec3) (br 91 (k 7 17 0x12f1a6a52aea1c4c93a5e63b0ca1a5eeb0d361a26759649da3e149a6cc51f3ed4a39ac2899364bd8621c9b3ecc3a1ae2831d628b3b47ca13c87747ca124b125169230ceb29512285f244ceb54ab4539367d8eb3de26bb22649d17529861f71731c98a92f70fba4aaf27a68c326d173ae5e9f) (br 86 (k 6 10 0x47dc2529d6bf0acc7d3f75a62c714ad130c344ac9d6ea31cbf30d6a166a194298d2489528a156531a2d3430ce1959f68f8f92d6624ec891f65da56a923e95ac35927e7bd268b2f) (k 8 19 0x52926bf36c3853130e8e3dd7ec747ca48b5549127c82868e5dc347c9429da93313ed1e43450a93313ed2b1f8bf23ea1a6363186639d4bb23f472f227d2b535527ca8c6a276b9ab6a4c3458e0650a76a4cc4fb4ac4f8ea4c51fa38fb5da5635299313acc3b0854b1c4f946bf30c988e18fd1c5f9f6bb4ac9247d4950ca1d1cbb3ed2b2c621ce1a397640d574ed1f4d52d28546492624c6c65da57b10a1d8eea4897695e742870324ca15253b86a627d8bf95d34619d698d84ce1c275aec27cbb4ad5268b1cb12d4c32e84db1cfb344eb38cdb09b7b98ebb26295afcb530ce22c4b531c5898f8d16a9124e75d1c75aec5fcacf62a4bf2d4c53445f98e95b0d0b2f))))))
(br 129
(br 86
(br 124 (k 5 9 0xb694a2456d2964e98b1c93ada98851c9d4a57952bf15e98b2c535314f56d4e64e31d36c3) (br 84 (k 6 16 0x12f5368ac293b53413e551e5d66988727d5e4dd14919292ac73022292abb12763ad43ad134fafce1) (br 60 (k 7 15 0x42d156d57461834e77254dd4f47d2716343a2ada2c67a0c369a4ea1d14955b53d1e643a2f2598de46191a588a21896d5c4b1263b9528a527ab8a350a5e4ea214a797e95a868fa9475ba92a18e6897e58c5e4b39045cd7254dca147d4a256da2fabca15d5715bd6b66223e50a94b16070a127c1cbd6b11f97d7c3dde691d4c2ec5c58cee8b49) (k 8 17 0x1c2a6adb75262850bf79a5ea6a945b6ea428a4b514334c42a341d529271fc8d34e622a8b3250d330d1a428bf2ed6334cf7409a217485205422bcb214d14ae9c258ada2c4d10f7249c4344aa028f731c4a0c94a91a28488c33ddc268d150a3a92a5045d99661b842cb444a94a4eac6ea5a9a1625710e22c8c25892341928e134492a4453392825064e9793e51543286eb1d67f24457d6d46abc1ccebba87b27d5e5154d289032763857a956d18e4595f4509f57c9c9144da634d621222355e9ca9345113a092295215965a84786d917411f7ad117895793f271a63ae4eb6b1c59d9d5e64e97afd8628acb295c289))))
(br 121 (k 8 16 0x1171dc295ef3712547c8f89593ab275a855e59976122a723eaf3dc282a6abc9d93c956225e8723c9726caf5ab2c5085791f4f92b273856212598962a29527084fa6d4af70ee9bc5d76d30a73dd662626dbdd76d112b29d5797a9a7b9258b8baabea1a5a3bcbe6e11eb11bc7524ca19951de6ea514a874d419c8f5894af79d89b1f469a9489214a92d4295ee9eced5e0811e5a634eda2be86a54d49d988a1a6b2f23f5f13b52962505529acddd6bf14b4ad2351d4a2ccaf9d94311f5f9225095ed34d66214b2b4f4b3abc959a2cb93b3c98a56197276793e33e5e9b84f53165c9d5e4c4afcdc5293ad32633533d7ec3) (br 101 (br 90 (k 6 13 0x44abd3114d5657f34af2214514494d215f22631f094a71369a9454331e724e5593e4c3b8a449392726d8689cac244891a64e4b98e5f844b3c871f244aad5e4da0cbb) (k 8 18 0x3eabcb32ec1f55e5d9149797695a9b25079224f95794e2349b6194359a1449c57922759c2afcbd1a2bd1315e53c7d274f853c9c57a271f3dd562cc509129c93eaf1cc4bc7b27e7227ca12c91259a459e27295c9c519165787922522cf61b144399e559390af679e489226f962a54bf1254889f4bda65196751ca72ea4e52a9aa4b2728eb19455d4955da7292a4f375785d4a4ce68ea9a6eaba7cdb15f2f2724e5434be8a12aaf28eea8724e89c942beea4be7292a9e3e106af2ed7e28e4aa4e87122ab122db26d137bac41c251cd285c2a724e4898ab1ec9f3e8b3348af2adc28512a2c8d41a86323d0a89956ea3ac5dd25794e64a1232513e41976b8d643863eb0a8692ce66a9d10a2142ecb36791a650c334a563ca73254893a1315797ecf2ad2ad1)) (br 141 (k 7 15 0x7b2ac9bb6dee15e7b28d4e1c6db8baec5197628d2b23cb313d9ca56b516a95aa4bb708a323d4a09ea458a4e94a92ce4bb4ae62294a3a7ab328e4395ee39db3c152af4c59e8993144d76d119e14f2ee2e9ba5e8f913a39ed5e53b4c7d829e734f14e95d1d9e4e66ec3) (br 81 (k 8 22 0x67d1cf72c4eb2ccdb2d4156c5a394ac7344bf0a52459e5f9f32b08f7b8fe5397e67aec7d8e336d9b5ed4b3acc3a38989f6792a4f95d8a93e431d4a619d7756649d3de572f19e47ee229a9dc9cf714a619d72f958f713661b1ccf5dc9420c77286709362bc8ba287abaaf23850a51525a4a94f22883112518dd4ba89a18d14ba88f21f561370e492ea792148b388cf0cf52bdc8b0bb629e45b5a52ba429e58aa2aea9eb851a1f646936c30afa28a3a96764d986939d6c544870acc27c9333d5e24d4e2349f599c675b14c3332bb488bf2ed0d1593c9f244b152a1ee4595ea51e495688a51d4953853513b5292298c953a22d6a2ed6339) (br 71 (k 8 19 0x45d1322f4f47c6795658867d8d86910c557c96dc5378b92730ceb5c66a294a92c6829f13557e2e63a6e9999ebb16a5897e758c19eeb794e4fcdcbf38d4f0b1488b23c952b7945bcc953147c5164aa7a3e83b19313acaf33ca4acea69c686a62e10c5579d661a6270e349da627598670ea45666eb9ace7197f9b2d24ece14355226b3738d31acd8d760db86d3ce30e15d9b7371b71fa3cbc9aa8250469489625e46d9a26796a58a451f1536f97857c5d3709357936315c275cbccf5d867a44bbb893149e8f430f7ae8589135d624f90e2b0d658a5a870d3d3b5650dba8b5be8a52bcbf2ecd12c4b5a286893a5acc549a6a6a24e3162ea7cec45d4b712775f175186895e4d1529274e96341161674915c53a62cd64b39) (k 7 15 0x469a2c733c30cc79391a4d92723ebf2bccf5494230c7d4c58a9f186639a25089f1058a75057a7658dd693aa58e599422cda26198a910eb4eca5639c63149f599b62959e5f98771186afa5e1ef499d9f32b093b1cb333cd113b93a6ec352852a62bf2ccd124e9bb0d3a224911e58b39)))))))
(br 134
(br 156
(br 90 (k 6 9 0x1274dd6e8d8d7315462953156457d165efb0a0ab297abdc71f28a1876d295595156ea192f4dd36f3) (br 78 (k 5 9 0x1795256111248dc4564d25883c9a48d5656d42879244ea5c64b75) (k 8 19 0x7d2c2b8a4495a4e719d623e3e18930cfad32ec91128a49e48d1aa4b45033a6ea1a8afb49d6e2763b90a2495ef749d468f9d60b3becec9da3e57e354d30c9d95eabcc4eb14d5f5719ddb47da6e34e5f4579859a873b5cd1f8d88da4eaf186979624bceb3ccb3a2cec9ba6695a4e2c49f2cde7570b73c9622dce31fda8beae33b18db8d1c53f1b4123ea4f14b898d58e82ab9719ded4b8ac2a9a83ad754a4ef434d123c922551719da8e3ed2ba0d164aa51221a91b7512252561349121a434e858928e58dc49dee54a95069cee5e9984ed2f3c945448af58adc53cb0d665ea1a66a32b2a2986b0b2df61eea332e56163a10797d962a2d664e4be3e0a533cab6ba62f78d92746c2456d5655f1f7193714d9da93274ac9bc6c50676ac8cba3c7dd6c52367990aa2b4a929896e40e712a0ab3452c2a2c954ad1)))
(br 164 (k 8 16 0x2b7471aea3d3543125196eba38cb24a65ceec66bc7d2f1d7230b76998e67927929961865894a5a8a3628b5a2cbc3172abad34a2ac2cb12f536c3256b82a4b13865e9ba82b7494b0a6ecb13a63a8d7632ec6fb13e2ec9f5784fd8d3636c854944dac2cb6bbdc3ac922c23cd754a15d52d846a17e44d84aa328eace8baa684ee3e97afcd32eccf12f5350a1a71f4bcaaa523475a84c0b1ab1928eb19e5d92f5f8aa4be4aa9276174611d6494aac6ea092e25632f5ac979ef534ed59123c492f92923b0a968a102548d4855156af3) (br 172 (br 81 (k 6 10 0x1dc7b9168524ca1a5f1f284a185da56fb3de5e4c54b798a2a145d286979e775a38689427dcbc9f2c69a79085529622c542116852855249) (br 101 (k 7 12 0x7161462dd46291a5f9a21f531284a72fd3a8518a50a54ca9956173a2e89d154b53442451a708728513a509765a9c4629a25dba862a849d2d4b1a6964256594a8911e58a12aa2dd589585624914d508912858913643922710d56a2d6ea2eac28e25aa448d1e438a750a1c45d21412542244e3755852a69) (k 8 20 0x8fa4ed727c47e87475844c6266053b35e4f4d1a6958286e6abaed2b7d8abaed2b71a3f2f091529612856a2170aba8d4922a52d4b1a2871195636c2a6d145d615750f75f95e85179ba92fb08e2952d4a1548a90cf1c52a5a94a2c3455d4d33b47c54abca10c8688b554dd425e58aa52a32a9a5ae5585514522d5855d545214428ba294b5b09a250aa4720691c54a2fc57b3c7142aa49116e3d94a952c2bcac4a1248bf3845b98670a14551d442a9a38ad4256ea38a9a328715ae54ba92ba6e145a963452c85f9777529442aeb8517668923452c4f2f3))) (br 180 (k 8 15 0x2956d674b53144f92279c945d2ceb6a4a49971579434d5855d24a5a8ba29f2fb0aba17575a396d6945ae542952268943251a250dd69a27492a9aa525444ad68269262489c25a942674429434d57442d852517512390753485b9e65052544abd1f5292a6254d29b255d495215422058a490c5929955b4c5a6aba98964614c5428ba176ceb1b1323f4f3ae4a29e70d5d2f49c9298aaf2869aae8a3cfd334bec2a9) (br 84 (k 8 17 0xcf7996f1f55e8e3cce363d2747e5e3ce463cd25c0e2497a77a115351eeac689312f5b945699a45b9766998ab1ca92f4fd4758cebbe92328aa7cbf13612364fccaccde6c4a8b6d02163453d1fc6ea64a5a96b18dc4bce8a16af350eda157d4c96fa1a2448625e697d7d4f55f528515f1f757d4c94a2aae71c2857e8b256346168b89677734108d2254a3692a5098a51d3712f4ae24d4ad6ea55d232772f53d4551c5792650b0389b091325f1f284e35d038bcd1b344a28f6ae1e7610a4d1579434d06798e857085a214fa1a8709239d2a835d0b856354a4a925614a56296a26e91b42a0a76f317b65e3e9b9f69388fb1f47c4c9434d8979a46939574edf72fa2879d06da4bd452777d28ab12aea7a8b89b0831676a7dd5234bd4528a49a3f895f6bb79) (k 8 16 0x14348d1b282a9cdc61cbc5a9733cd8da284d17479d16e23ceda4bec2ae8a531571a6abca0a9aaee745ce8ab68af0f69aaeb3aa1091ab73f3dd2757943811ee898d751d6e2de3eb5d2b8d8af44ce179d5c929e6a18e397941c0afaba8a28bb41b88a2d06da2dd2faec7c62451d5392e55750f3a3842c94f31c67691a5ea51629112f54e4a48f12b8b14d1a29894ed71ae892a74d11d44294792a949530ac530ab505abcf12352a5244a3b164b4524b751e68d851d53a2a94c52764a2edc4a2db451547cab5a51712b8d8497d751379))))))
(br 137
(br 124 (k 8 17 0xa124d1f11e09351a9438cd351a74b15f85794249a8d8a142284d2989228f5d8478f6d749caf61c94929f67b96624ad74dd865aa141b66bc95421aea14289ba18f745cd711234942548c3428a0a63255d53a5ad346194d30ce341dac8b9ee9b98761578535b6bb933536beac8ab28ea636e8ed71a6294c5255ae7baec5d850952d734ce33de9a8ba7eae51c92b5c6b9ef438fadc2a44f50a505319294ab76b91f24c319533b2bc5496edb38d7e2fc154b7abae69db5d86ad15a15aab0ad2d52b9da1c932dc4396f477b89290aa114362a249125492a865156ec28a32bd8a4aac41fcb792ab5ae26325194952c4a3b14b58f8b52b57ecb049b2cb77ba7e8f9f62edb6619a71b) (br 121 (br 84 (k 7 13 0xe33ea864fcabc5d379693f1dcbb51ca309a42bde7625c4967655bdc9da8ceb8f9414ec3d869a0c94e357afd271ee1fd1f14247ca1929cc44a956e47cb74953b5f92525576d10924b4af4ae4a9d8968cd3717e6928a5713fa2a4a96a6e9f12dc28ad928bf0ba89a2d056e49495588ad08e709eebf59850add6ad7) (br 68 (k 7 17 0x9da09c285174711625f94252987255845794622c2a90aad254a16583895acb5a8af254b12d57e27cbf2bd8668e2411a4096a32cb55894a26d7e619a389a28bcb2cc32fe4a3129dd157d5d56db09413865a2d575214a19eea492a4e70ada495374b5615b713991752d6822d5619e87ba2e5f902b5286a5a68d145cbf30e4b69) (k 8 21 0x54c5690a5b4e25b6faca8716569ab502d1d542709a375085b68b1a6e15454c4a593bb0abaa3891294b1584a13469a5774221575d6a8257442b6a6352db0a94b090a6554d584e2aead45b542b0dd585516b25053d15f6d5853468298a7b2557432a4a9c485b6b3abab0aaea8a4d94593d67525654b4ad2327e95d35315053d4b525cc9a4aea8e32e9aa08a690abab0aa52c4509955757d534e2c2ac2b5516b23915a50a622943454a92a84b0ac4d249143a6aba494a551e62a08a52bc30da2912d4536eaa1142b1ace2496b0aa2de41a34dc285d986daa966213bba8a530ce35d4c53d49428e9dc945d5892268d16f279))) (k 8 18 0x9f30c1c4e165b6c51a4a54cec4fc696595a54c8c65a373706db5eae4dc839d93ea7a9ab7044952ad5b8cb15965d353e50cacd35ae5e4a991c9c564cb3455a4fac71f09dadd69a68932b5574ee864786badcbb3164b170d12fd6e6b88f8d9754959613e9595abf16ed115a5bb4c8db5c498ad245565bb2c5055351c835b95a6b9416259635e37a94492d25a8bc95615b4a6a4b69cc8694c4b2344d332c911968db5c2fe4a6ba7ef22b51b32ca699696c94c4b3a42ad665a36277454f64b793c89351caf8bf35d2b9da8e8bc941568b93f255f96a68a145d8a392a696997eb724a4a96aad1536bc6d5213f54d414fa8eb714d2c952ad29a348ee3c8b768b2eb2f7)))
(br 125 (br 141 (k 8 16 0x1631f2599a339095294c538d6e47aec6896a43996ad1174bd395b9662cca5214b52ed2b4e59e08b2cd5e8fce4896292f33d96e11354bed22ecad2952b7c91f9ccc415e5194f394ad8a689968f8cb4bd6eeb1692ccf94e59e5bb0c799125d48514a894a8c63692526a50a7a892150216a5b996894584490a811b47229aa0a5a6266a4d752b0a7a89248429a4b22e32d1033dbc8919168ba5f793c879d052345c45d6e56d4d2f1a462a5e851414f56e5d98ac492fbccb497a85522a69ea6a9525e9ab2c65a2e72d7) (br 121 (k 5 9 0x14357a4e1269f126af15f1f69adc569352b6622b68abb2cc5da4ed1) (k 8 22 0x1616b9c6c52cc6b94a27c8335d52c712f679b635ca5639a28f1c24d5255896a4e9a249d314d54d50c2355e5896a3873a348ee1b50a499896b54da48c734ce38fce463dfd061c22352f3e54a5a93a68ce4ce045a4ad35298e5a98a68ce4ea089528a52d68aac9d6708595848958ce6e22d4a91c298a4e4e5d647c9357b4c71b14d14f84add5353154516b3115e870ee4b92da28c798a94e118eeb5d814acf1ad0620ec6b9a86254a949abca59fcc0963a4a5abb2869dae7270a6b9ac631bac1ff0660d2d359261952d539494b57627297a9b4f5cf5614a54abd3b4b7424b53bcb8a5c6b4daeb7057ce4a902123e359e55e515d66b8a14ed4ab76996a29e9fcec615255159b534f2308a55151254abca284fb4cb79c931abc7d8e1e4a9688549a263d5d76ad))) (k 7 16 0x16392d0d6d31676bb48c4eca193b8c24a98a66a1b5d6ed31a646cf3ad87ca7331515660b4a7257a949d2b662f34ed335f95b496924ed7358cb354c96a4b1b34e9e575692b5791e4f9534b53142b6927cb0345059b4cd4cd97e2edb6598d1314cf8d9a6284af5152779c968636c2b68697a4a3e922d3025ad635b857e68bce3ef7))))))
private theorem closedC1 : ClosedState 0 238 (0x1000001404000000000000000000000000000, 0x105511c4109400400000000000000000000000) :=
  (br 135 closedC1_1 closedC1_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0xc0001014000000000000000000000000000, 0x104121d4509400400000000000000000000000) :=
(br 132
(k 8 17 0x18520e97e449798a53d4360aae27c9135e0f7906db048f97ad66260e4cdc45b91e5dad6a1da45f5b5609324e952ecb8250c83b5c5b9269f2ef3a4bd1b4df5223691b5c9f2ef0b4125e91aae55d4255f3a4fd5b53d43b2891a4eaf14397a4f6555e83612aece8b89328d5f59d9daca48c97cde835d12f41c9954883aa557958abc7c994aee2284a96249986b0a596c21778521a83d8682b6d649591f166d6aee4fcacc3aba6e0eb8930d53745ad2dc9bd049d9538fd948f18299a19d61a73312a67ceceb30d2b4de0f5513336c959867793f576082c2adaecd399a766dc346d9d71f4de5f2d)
(br 135
(k 8 17 0x619d6719739b861a66db3dc50b8ceb4c86bb0d313ad6f2f07798ec34cd235b93217f6571d0c50e764c5ee4ed8648dde4ecaf30d33186b9b3ac094bb2d84959de61a47576d8acd153f0b2d0eb29896a5ca142fcc3aba4dc6c10eb57926584b0d94a160732152cc963952577d5c8992bab92a59d2c373597122473f52cab942ceb034550ef229eabb8cbb30ceb50e6250caedcd5790c94b29424984d926bf136498eeaf3acdb274b92dc2feaeb2aecc3284c598825686a3a9f3157461a4759135566aec0acb451b699d561a0db57afcbb30d652864af3)
(br 123 (br 146 (k 8 17 0x141574b2b0a62b52845c58b47ec6d28d34392759844d07324ef225945792696ea6c24b5952369dea5d90b5b2965b0f26623ce42a917158521628b1b5259d04afaeaaacc4b2d849db52aea63215483ce62a92c53389049aed524291a2c84796eb0982bb4485daa93e79922244f34c91b3cd422ccf31658b792faaaac25852d11f2ce82d4d955554b92d096325b6155732ae9614b5851155559545577120b12cd0702176aa93e79d06f21e6a92ab991e6b18f3bcb335d988853cd312f35557642b9) (k 8 15 0x554f3142bb05daab57719666d9a634ce3182bba1943176e315edb34e5e2545f85b2fd766dd5c6297eaf17e57ae6932852d798db0a12e6d25aaeca7aae9aaa6f38dcc450636a38bb51e86aa896ae31ba7bbc48d6b54d4f2fd76ada966d8699c73b4fca7982bb2769ad8c992468608f30576e309f9d89fa58c15db4c48b6e5e1665ab8c2ddb638c5b51576c114f5dae66db4c3589f24cb15dafc166b25cb15e71f0aeafb3151535604a2dc455553abb02b9d858238c22582b49225a952bf2e44db6c5cb14d3798b4cd4a397298cb6372b)) (br 131 (k 8 16 0x499433355cc725caf0b763cec6b899d554735ef62d2acd95732bed64d82c4a9679655ced2d5d545095e284b12a4818fb5cb294257a3f47a58579864da84bf2c4c128292a0d47a9b4c5798e2aa92dcc63a4aa2b1eaf2d2556b29ac7da72b0a2cac7b26d6b69af65052fb195b5ec8b26e7e2146996a629ae4ad7f1f186a19996508bb9abca1a5895a969f8a957afeaef3060cbd21998fe458c33067e12261d3f4fcbc8fc858e20da6e325e4c9622e4b148586284b93cd3b27d6e5a85cd8752eb2af2e4b525c9b29ce32dd8a4ac4fa572f152aca6a954858eeb29650d4b1874735cb4dc66a2fd7552e831b) (br 172 (k 7 13 0x2ed471b6619de71877aa4b95b863b6ce34ccbc719de698e32ed475bd0c2158a50896d84a15885bafcd70b75f9ae356248554896a3ea924485284c5249862a4b11c4b20fa509c475a8a855c8af15e4bafd32f3) (br 180 (k 6 13 0x2bc508e35497238d3247cbc2ed6f4308f90a5796ebf548b3349864c85fcc51f4cd2f265355c942f31655f69ea1a6e50d6151e6aae8db16f2f52e831b) (br 92 (k 7 14 0x3bc2feca9aafaaea8adb2ca17f656da6aa2f256716ea2a6b2f66479a363ad55928c7608db4bf122dc9fa148217ea5df5855975a495622c69daaf7d514b1ec8aac94990db1297ec1d4849a6aa3d9589577734102526db61f57e58e04979b604a4db6c12afc5bcbe8379) (br 84 (k 7 17 0xbfacf7d2cb9517ea5a5f8d57497d54779d62fcc733cd33acef5793549942595232373596d8497a66b2a5a9ae84215c1b2aaaae9253532d2ca96e3555b0e644d753912fa4bd9d1d7575952db0e249fa9e99a8a52c3ccde5bafc5b9e72fa0de43cd2a15fa95f8d74acf39789f3ac4ec852bd7e4aa5f8d0af5fa5ebaea7124b73331) (k 8 18 0xdb2512426f715568a2c42d1757da0b042bcb127d828d1552fa4693f4160a5459d2fa0aeab6ac24bc8da2a5ac50c12168296a7452d8615e4993adb2ccc331c59a56e313eef609893bc759e6c30f3c49debf33d6231d429912f46941575454486d9167798eaf29c9f02690ab2dc68a15e851f6aa2347d21662796084f94ec118244a04322bca75744f903550f334cef36cb291b4560aaa794a844b042aaa2b04f23aa545248827d0ac11f44f8c15755557936892447235a4392b4157436e62794e8ab95e5d8ef4fb04b21454bd2347d33799de4fb053379)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x3014000000000000000000000000000, 0x104921d4509400400000000000000000000000) :=
(br 135
(br 144
(k 8 16 0xaac7c719175d1534d4f78fa6e89c948f9c6b5162548b92ba9a9d4aaa5f792c45550b155a94d4d52f538bb3dc5287b6dabc2c68e932921b753a2a629cc7c54cd64abf49c2bd1a4a89f2545492a8db589ca9aa7588aaa9ca2aab4d56845d14954d515ae849d526d916b12baa48a912245abca75892e8d0db27d5e5d94936d632f25ead1494656251d6f56d534d4d64a7db2c47c58a3f4915544de53992840aec4bd595895ae37d8bb2c5391a56acd08b40d5758842a750d2c4b953858a1a4fd244e8da5691658b2caf718579968b1729f2062ac3)
(br 134 (br 97 (k 6 14 0x16e47cec850b14b9155ba84cb149284992e64a8ca364c6769aa668b1335bc50b8d514566a4645cc5551ac8cd44d6e9f2922ee762fd968114797a6299aa303) (br 95 (k 7 15 0x13b4d5314dc4bd472d89b17ac65e4cb162c1214fa9ba9a22ccc5294628ca5124855366661262a6a675d11f4ccfe0afbcad69fa6b1f23f334484f95252cbd1f4d533718691ed2628b1f44ca2a672f46ca2c6562991475366698963197871037929333979534d5338fa9cbca925c85caa46914a6d953652f244952a4972b1a3965286af584a2a8749a986dabc548ea409b6cb26349978a8acaa92a298ae66b25) (br 101 (k 7 17 0x8fabca715153b04c4ac46284a9b660a349f5796e25f2514e45d15622dcb12bd3229caf2dcc52aa92aa2b11c851d2f92a2b71535312cde44bd13719364953328f2f28a9893b234ec928ab4d4d6c2c088aac491c4ea2a924699a9a9da6a9ba622be5e8fd24524db97a3e3ee6aa6da44bd2357a3e5892f2849bac54e378fa45ad253531ae93127cb1b59f75912f2c54e2c532aea6719) (k 8 15 0x5192aa5b14b12e44e95e54c9f518a32bd628988ad4c9f306a993ea34cc4c9f653ac448e0e9b94e7dd2c8fc4d82b723e8991f52caf539457d91f24c4fa8d4b0a750e629dcbc92a631362aec4955e524b124ca79f6af25e99a8d825db8d5908b4f946438fb57898a6f4f2335d143254cd7645533266bb3ed6e24caf1474dd1e4395ebb5cb6c47d335b9c653d5d0ca3dc944d53146c9571bed5e16e4f8aa6095e1cd25795a42bd9d306929896492a629a9e47dd6576cd)))) (br 129 (k 6 12 0x5166ea1d1d5b4ed1f4cc62a675d1965c9864bd235d8bb13ecb30d8a48e668fcc491a5e2966dd1d338ca3f3928e53e3e4cd471971f36e3335) (br 84 (k 8 15 0x264b517e65a8f1f23eb0a873348c97a4e5acb54ce3edb22aa6a8a2d6a3a9f155147b9f72f9f94dae832c4a5fd94aed444da4cc4565825b532b4ac22a7592e569a184f976cb2dcb9165a7ad6c125eb2afe633523e0f6a147e6e2bd377191f24d2f8987b87d29cf73b897ac5654d4d34922a3d962539322c4994c5b69aabc51549a9aca9ac7d7e6643497e23cb713245abd63470daa29475fa97490ee5b8b1a4c8c51c9f205239fcbc46a927dd7428a650e42348b5891293c5493a3947afa9a51cb791b6c2fea29789ab2cd59725) (br 109 (k 8 17 0x54d496145a9169da4f4d2675d28e9787bcbc99ced6555495ae88ca92a55569a57549a2cc41974754eba2d69a4bd2351d4d51663391ee5969e2a31f2b2a4d96d67d8b72ecb528e99ae4cb8ccd42b447ef244d1f9ca92a15d83f93ebb1769326c8b176a325d620ce28926651ec71aed5e4e4bb4656a2268faed6e5241c8f6a12bd7215a971fc9aa4c49ad48526b1f11f4c535328f6af5f84fac4ad044a3c8526c992b4ca3dabc8b25d972526693a766593f16b35514a8ad2b2a4ea2de5338f96b4ceaa5ad5d4ce6248d194bd274c62625ebf32e4b15) (k 8 15 0x41d6b99ced13155ac9032f089bc8af5c8f7a4881a9a5f254e48a9151bcf7564a597cc432eb2b48a32bc9d1264ead449b1462982b732e3229c993ed2f1a47b9896514ea79f71f3dca30cd8fc9c15e7bd9551a491f25ca32bd7249e73251724491f628936095e60d8665c6450acea7893b2cbf29e622e56949d538fc553e3dcc517e4e95e5b98265c646094262c54b2aa28fa9e32e66939f63149918acd32e4a0de4cd3c8cd75338aa7cee2335323ea491f6291f4ce32938a8d251992861b04998aa7d0206091632988aeb729c539a4232af6094e5a8d2e31eccb10e5198a6187965a7d1735))))))
(br 131
(br 134 (br 95 (k 7 13 0x4ce9249979184951d59657a9c53d945354755d3b2949399acab114e58d4421d794868250563486d634caf9294e103535a4b999c7cc4a322e379465024f972488a7214af1ac894ed52232cb4ecaf24d6315266758935195ec5) (br 168 (k 6 13 0x2b2a599a5e4b992b1428b412754d95a6e9dac4e314932e4ac7a7ea7ccc11b452956232d8a71a67232d6a7a4a629725b92527562ba8d332cc5ac92566c7c9d96b9584cd64b18fa4b15) (k 8 16 0x58c551f0994e8a738c4c9f69d5787d9329d5b871de429d5e55c549d54899494a09f692d1ca0a4b1512529d5ee327eb19164e93f4be8f3358b2c4ee669a9334d6464665e15e5ba0699d9caaa82b12072f8f9454d6562f3334bd2b4d427e6aaea5f198ab040af4e8ea21d271524297c7c454a54b91527d5e4eac5ae75ae4a5a42978b9242b73063e4ad3f5052512f3592f335889aae4af2c490a4aafab29aadc97b062ad324229f45485258f912132b1999212c53a24aaf4cca32acc171b3451e8a9993391858d05598f92f283334ae2a3055907ea3ae66a4cca3a672ba689ba5ea726aaea2d338c88a848b2d3b27c39b0a83791d6b992b14539214652525f3358933465256289a9032f5d432e5e9da57592b28cac5218a858c95190cb5893b214cdc6c3))) (br 140 (k 8 15 0x2fcd330ccb16a699962bd3361a2c6597e6d186659dc5f96a658bf32c75a6ec52d48f8c53b9964516e5a9565f9965718a4e56a4c9a45a9ed2f9aa5447ea697892a9f4b3ac9d92665ccc758b54b96b61ceb3596bdaa9eb9c7c65cbd379a92f53535a4a7c07b4bae4af2b4b118a40ad42d67a9ab05ae5395615b1f4cc4d5458fa9c4095e4f956c528aa6ac5962c457a3eb9305a62729aab29bd1c58ced274cd8703) (br 146 (k 8 22 0x224790cb439ae32cfe538c324ceb57abe2c48d2e4d75dcc30cd3eceb35d5e524b91f63f5328f5f1a661997410891af3da4b134d909215966a8b172bc84492b455729ccfe761512e67f8f2965e2de821454ccbf3ad6f3f27e81a9848a5627b816655da6a5ea0cfe9215a5c97e75adca518665d042cf3da4b134d10252cbe4217eb90c529cf793a76a7ce4539c67bd266a9f02dd5eb144d2f13fa9abe9782def31527ee347dc16e457916b1b3ba9a08a0974a0a5fad302afa8f7d6559daaabaa6c844cd4790a5e51d62a8d248aa672b36b356596a4557229caf0b790c7c5bc54f71235793f2bd6eb114e4863e7ba2ab9698b13dc2bd622771f44a2a2bd3553d4c57a777f01fc7caf44a2a53ae48aa8d7ea9) (br 144 (k 8 17 0xf745455c7d3323eb70ab2de82af2c4fb13a27ca945572b50b12a4a5a48add05474d63e5794d2b44d63ea4a2c9ac0d72d338c4cca7b4af229e72ac8f24588d07f3e8de7daad5226a8914f150e2ba86a3290a8aa7444b124e53a955b8152448b25d4e52a4ed5465117450ba99c5562162592aaa690a5268a892aa555454493aa956b2c5895a4494a3c84bad4a34f8b12b4b9318b93684d06faa94aa2a6a890b74295f152c5522248aaa4a52d502bf042a2acb22c99c0caf4e92238c9d568e34556a514af32c99c0d62c3112b6a7a9a8a3112ad2d5c611252a2c9f588c2a6b695e5395653acd) (k 8 20 0x29eb5973a0c7c2d63f3b4f49dac2a0ccc4eeb240cbc388ba146951f58213eb0b05c16a4a1274714c8521c8922dc811ed2f2657127cf23491216a22d965f9c4351245d1a661a644add6d228c792fd733523e47eb2afa8e1225ac7cbf9d9555e54158666978b52644c94f2de943053e348f62be5f8f0af6096e5a97e8713260a766aa92b22d699d1d3b27c8a1c487116ba54cc3172448f29f9a96b13ec34cc9dd74c61635922460b8ad88e242ae4b232c379269f36865d744fb0d333b8c12fcb5409615742d533891625a9a64c913692bb594a8699736b575331355fad5532b)))))
(br 125
(k 7 14 0x4b52136cb7092c863eb3aa29fa8e62c9d2f12d495219ea8e62b5c1fc9d599524a95357d358fa5e2548f9872112b275b9af1b29c30cb932d5158945256b916253b2e6613ea32667f4fc8b10aa4a5b1b62891b14a71593b93e628c12ae8d9dc9f36ca971cbd5e48ca7ccc8dd1ca7176a398a5dd97998a62675f23cee2672d44d1ba78974dcdd6f0d)
(br 129
(br 123 (k 8 18 0x8f4cd412ceaf17669cbc4d69ebc93d5168299c7c0daa2aecb3314d714f5db4e3f2d182669233365a69cac9b9351a72d8fc9c295766689a9f58a2bac5264cd96c6c8d89cd753da3a4629a9f26c29a8b4d69e28eba4f96ab31165189f59a9c29d1a5896a4fabcab6285f1bc59c7c9f2564da9cab2bd822bca19068f936918ab27e6aa6b05b6595452453514e3ea94b123eb514ea98a75793ec50fa28d4ec15d8ad2c41254ec111e8fae5a7191314aeaaa2a7a29c772ba9da825acdca096b1f5d95d5ad412a453ae4ad2c5a721) (br 107 (k 8 16 0x13d0a7a398a99cc46d9419e8b321cad2a4b1266c1282d33165a16b5067a6dcc66b1f133316629b93d15edb0b14d596629832d8fc9c628c596c6c1aca34789a3c8a6cdd2748ca991a61d1c93d954e29d26187652d49dd14a558852926a3a8c5d15ebcade790c63693eb1182248ba18c79a689327d4d48e733d6294748c91cf452cb5454d666153b59a665a363c8bb3d17260a1cdb2b291afaa2ac63f1924625b6517261a5a8cd14952956246d3f246a71bc51c5d5194e58b0d8a59cb10c1518f2b39b658c645cc8ca59b72d99862d6499a82b115e48996db8fc342267a2e52630cb5588b1294b513eb99980eb554d5455c96658d04555454f683791355c9633313ab517245b4e3f21) (br 87 (k 8 18 0x25aa1a5629cc32d6428dd1c264c398d4491cf43145daa549a29393129ce15c16b4a0dc4b5959a7a8aa0d2460aa65a2634725c60a72a79a88759c6f29e44a56d8b3a42982a726432d0e4e967415e61a2b291a6b4f2469adac60a1b798c94132ccd2e4d30cda09bc6996259996a7909215ac7c3ad458f828b8946e82a7c7e1a12275a8aa7c7e5b3f14518a7f19669a44b58fa463151f27a8fd25ad664609a6958c8a7256b1196669725ac7e4327) (k 8 19 0x99cc5370b1254a336e8e234c316b4d29f239ea67190ad9e9725a9a699c845a57f2e66aa98cb2cc7534cb13164e4ccb59b89d122ad27a24a724655abb152b10deb32d41a95ab91523c9574857258890925392b576d30799e933979622ccd34a96ac10409e4b16593d2c566116795db154e4dc429f533166990b1305a6759664a8bb6282495abb2c5b6a73b84c9dd8b1cceb1665a98b274dc24655a94a95d921569625996a4e4492158a15abb2c5a6a73f89922cb51163c8cb5d9625996a5c92607b5d95659d5ca0a469abacb560a9d0e4dd27090ab576589662b5720bebb32c956996a2548562a9d1e4ccb50fa4590237889464ad53b2c5e54e176a7a0b4d2f1f))))
(br 134
(br 107
(br 143 (k 7 13 0xcb29c608c24ca4aa7cfc89a428b28e5c58b55d3fa09634587f1249125d326252167d4725d63539635be4aaf0c12e4b731682123414b551465794c92d4fd3b525754be9e152bf2e4c592c6c53cde3e94f32cc1458954854e53cbf92b4c4ed2b2ad7e2acb132c4fa3645b04916d91b25e5e16e65a159d4964333) (k 8 17 0x4ad3748c95a5a92a6e89965494a58d85bc8c26522549831b2369da6e55e2649a5c928b752926a30a9255322dcb99294eafa3ac48c9214b5195b895608a348586215655c95525f2551492d942dd4a2fcb72e64aa2aab3b182a0a324c952cccb430d362f90655a5e4fb2d6255c5b956589872d26ea3a5ecb5388ca5691d5c3797f470a558a4225d7f3f49ccc1fc9d998c18d85cc942250a969633b93ec329c935193325b1b44d161724fc94a712a8b57b149192e9593b8d8bf9991b4cd2d4ed651525ca3699d05234d495a47599f8a3ad33346d13b78bf2bcbcb12accfece161a3ccd2327f13af89746c9da47412425c99758523bca3250547b4ccc5792e27e66a7ab92351d654eca3a4652e831b27696cce9e1465494e559626297f575ccc79b68cab33b2b254cb46992ecb14737a4a53abe5f15))
(br 143
(br 83 (k 7 16 0x2fcada56466469a8959d6bf34e9e52521e292d4872a487623acbbb58b9a0a664925e34c972049f244a92557e34d6e658af62a14919169595e2dc3ecd5475057e2a5551e52a51d235894514fb38bec9cce5ec107913eb9244b1314a95f8a934e9e242a92f2a52870b2504ab04b9758e64b8b32e4c125d5e99) (br 87 (k 8 15 0x4aa24b924349236a3ad2469892b7572dc53eaf1b1c697286468b260d1e822dd4746c2489560d072a0ee550aa673128711b9f2834725f0e09f6093a548b22fd7341bc9bcb3a3658d1ba396e1c487484b3a093551d1b0b93889260b0b41ca9891077351c97c38c1334cbbca2c5653ba2a4612f4597a321948525454afc712cc9d17eb92dc5f92acd28e5b92ecba08c12e4b73342cdd666d1c336828ca5b1ba7a645898a52932548bf5ca923032d58ca09a7514fc58d3fa392e5ba93452d93f54412f89a4b434524836ea6870522a9b6b746d473f833a8b4948852afc5d94269b6dd614a5c96654afcb716ed332c52b364325) (br 91 (k 7 15 0x11b4fc8d92e224bf698a95d889182669764eda677458608e33f13b50d16d355ca7412363b972b488f5a4772d69dcfd1b2ed164fcd355ca74f276a0a461accb459212f24ea6ec11822118235124909c4a73302291689589024294a509213cb32296f20ab29afccb548a297ea7b4cc55cc94558359fc490dd9310c5b19e7e398b932d162fc972066623296a6ac12f29ab363699) (k 8 15 0xb11255890259956911226da14378a62264ac487f20d0aa518242a54224b992ad699a4c559264dd573fa66152529fc752c5d69911a5c8299a725177ba90a7d1bc993b837d04408fb3326699ab8bb49492902d3264a0cce6e9f17675866d5d3719c37932929fc7309f294933e8c237aec27e824d64aeb5fa1c59d3721d766991621d4731242d0431455ae49aaa576294908dea92e6364d5d669c94548fe995fa3c5d9525993260972152e3465960b12a49f2ce8246ed699132529f45e48958932528a527d7214ab1224b954c94b1b3ec58e64951b5ae7697a82265259accd7e97))))
(br 91 (k 6 10 0x1151bcc530c4574a5a543c7915496f2a6a433318b130c35d84db0d8a53d7730c8ca4292d4c90d054d9995151caba833391a2737) (br 155 (k 5 10 0xa291b3ae8eb10938da5e53aec6194e92b142654aaa98ab2a4a4b49332d49a392b486824969b33) (br 83 (k 6 11 0x52d45133b3a9e95d5c690ce699834913e21e9e71a872d13258b2c5da463d936ada56bd82356250b2cb911e3daecd36d832ac55234cc510ec14852aaf) (br 79 (k 6 13 0xeeb79f5766989f9dc4cd5c38cbb6193252a1d5e2fcb14bcbc2ef3f5bd87bfb16afa5610a65cbc93b39212ef2f4aeae59e9f330a7a4abb3ae7f13) (br 75 (k 6 12 0x1969930c504c371a8e8a97646d972d66b2ec9b32c90d9d43998e326ccb2ee261625cc545899733065d1e4a99887a0aee5ebf) (k 8 19 0x4d4b9176db176719bc32d2d524b93b81768d3b8decb54c947185b4d8255c6a9284750ee25aaa9dca1a390eb102d9223fc552d3ba759612ae3669729911b71906a7996c30ae998fe44d334ae7eafa9e4ac2adc68a99638cc557976264af2f13397d3ece2be37c6d2d48498a5a90c4d2b0ea28c36d32af295c638ca5589535d98a204a56ccdb4d45799cbeae2369aacf154ac58976152af2edc72f439254853b162b58b138e82619d72b03bac4c39dc6c5d927331525c84a8ce3190e5590661abd624ad4b36dc66294f4fd138d87f2a666256e34ccc55185795643a44a35dcbe8ebf2829da8e1219da27478d88a9976721c8d9464b57665d1c4568e32cee19c3d94a7721c9530836cc592d1c872985ecee43b2ccd2e53251cbb46d3561abe5e8f))))))))
(br 164 (k 0 0 0x0) (br 137 (br 149 (k 7 16 0x28e96a827f3ac17e5a9867f1ce7eab95713cbf51a36d753c96a333727e8d9d72f13f28dae75a7c2c68e62a2b2705aa7ca35c98224aa0a7c8aa4a98aa4a0a557e4b5574ec96b1662a62bf334c1718b553c5f99b2d28566f7) (br 109 (k 8 16 0xb504fa654f4948b6597266c9c2d49f22d1b8aa729687721d3711250add7616f254852d66845af6b755d9621ccb4dc9f8e63fa36b747c7c2d449a5d1b8a8a9a5dc69e97625c4b96abb38c5e6829daaa96a7a9ca6357978cb24a5064298cfe8ea792d4c66e1b75658724b479f9fd6f12254ad6a796b5724aac9252d6366724a7317b928a3c969ebb282a796a51e4a97bae3ebf2424a96a495194b55b54562449261fc3ec6d275ac6f1828b1612fd525cc94b58a84f5154e5314b64f415acb5494a0aa69fade8b1478aa7290a5a92c6e3ed7) (br 144 (k 7 13 0x38d4d16b154f42d67ab7cdc619559bd1c0c2b722cbb3ae82929394ec54d056b1768dad57e5a4a0a773966c7c454e365865a4ab72d4b98fc9c494b59e93b4b6b61865ad5c58a46cb27f3b8a94149d1b4f52d2aa93ac68dc963ed72ae2d4ad4f5258f853676a3c9454d042a6768fad57e2d56e276a3c945aa8e54d0576f7) (k 8 19 0x8d96f1f18aa3a3f2723ed71428fa82294a14c96af723e3dc8f2de469382b385a0c7d2f4f8ab96b1f5c53b4bd5daa861996912d4eb27cae89f3ac8a2cde424cda489d6891d65a90ab992979565699e89dafcb73dc9daa69f9c891a9aa7ce49ca47410da4ce24c492652a2461ae2aed665a4548a8eb929b44bd41abad275d766213351224abaab5905fc5586aecc48acf54d0eb244b5bc8eb44c94ac9132d40cfc7b9ae4b4851534ed3f1f25a8ab5c5d9aef79f89fbdeba8b2621a489a084c8d2b35a67a9ca3295165636822b29da462fcde3dc589eebf4c89145a9e5acfe2a4fc2967f31aea9a13b1571f5f9725d94748c91a445bded9623ebf2ddd73f928994944954f4c421d6e91d05593f891b2c8fb046e4c559248992f658c948513b5b92765564da2fcbb4887d2654fabcfe5aa9)))) (k 8 19 0xbf9ec7d455054b51d434b45163e96943271414ee3e978b54944ee3e4dd3d4325e938ff31548a948d162a52a5042fe835948d2759cfc6997e4c9234be3214f61d6b8faca91c654124f691196658299598ac9331f2bb311878fa97194f860c7c60cc553351165993e26a9f25427d5e96a4ab36294f495c635c6b89251aa49f14e5a8afaea9eb3609951675d2a6bb9634f26aa74957e23eb969cac2e5258f8be3b8a311657aa4911169d719665a89d2d54e2bf1f4654312657d74aee1c4ee5693a3f6b13b11254ab27f1258d2b2616ef572b25cd163e4d8b95667a47d3149d2fa1d04ac8994f49bbcb12248932163234972b5608a91268fae4b109d8f94ebb1458fb05a627649d743116451aa46d2825ab05aedb0e22490a47e4a2825396a92c7c8fcfd4723e7192f3b48d765b8929631f48c8fae48fadda616a92c7d7f21))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x80008001014000000000000000000000000000, 0x124921d6509400400000000000000000000000) :=
(br 129
(br 144 (k 6 10 0xc332ca30814d54e7d96f2a56a314cf36f2e29f1a15a65d547d28aa74343895ad6a735dbcb8c15e93b2cbb5393159cad41d8630cbb36d6b47) (k 8 17 0x62462da4a92d25497299d14a2a6f7918a5e463986992a42458b69a2d845d9c699899a14a5a6d542c4bb2ba7db8e8b590cb28cc35bd9e575771b727a38a536c6f5ad5d7186294b774ed4599d246198e544a95750d5346551456952a2d94a52d5760b54ca923cb34ae96ac72e45554553ad629eba3eb2c0f6a73eeaa5a87d9b76586b05c6106bf94eb3a8699145b794da8cac7d9865db2d9e52579186792e58b311435568eb29c61554fd3b6150e6630cc12ecc514e579a6d25aca1cccfb549723ed77516924ad653ece3ac8cb196a1d1c31c63a9cb5b585796a995a4b9ae9f6e31525447716ae350ca8cad3230ca92ed96cf1723cb1663352eac4ab2a6af216a629d656d7495526caa29451b68f39))
(br 157
(k 8 17 0x19e7b98a99d142ee934d18e9f95556d4d958aed253f4ad557b98b3120e899459594936d2b1b74d98ce42125497345564a2de4b2987310f6d7d25552eaaaa935b67965535494c58a0b5cfe8aaeb536156d551655155542965b098214a62aaba55769b4999c343ed4d2d6b62d460ebb75515ef212b61870d10d67b6eca99c64ce8e2b890d31c2a7519b8bf98a32db4ac63c4ceb4c895a6e89b6cbb256a1a0e62bad195a857a6e93b6c9f31c63a1a31dae75e0c4ad316d9d76f0faa19d6bb18e4f902cf61883a1b554666715)
(br 101
(br 99 (k 6 15 0x163258e66f538f7334ad1331457942478cd2544a8f2993054e5d90215262c946f15333264bf136a72bd3e29c9b27c4faecf6e3152579323db5cb715208d929325253599aa4cd285c6db) (br 144 (k 7 17 0x13e2bdb61c667d8c31345575558a96237abc58a2b3f54881629632bd9a56c942c4ad205c66b88d2059e33ce31dcf650d6e2c6e34fa9c18aa392ea72fca32b50213a5f95ae3314cf4f8e34adb627cdb2c62ac32b6fb) (br 109 (k 7 15 0x292a296344caba934714733929255a5599aa72495338cac41cd2b27ea3c4ca34c8de4ac2c6b6a3d8c58c4e4a2dea3d2d634ad8627ed9ad293ab2b1d554515258c951999c5424a84abc9125ca92dcbf398a641925435199986ba8e938aeb12a49751b3cab8ca08d98a4aaf33cbf9b8bbae6a3a8a95a27254ccae1464fac492abc92a664fafcee24a61abe4ee3) (br 134 (k 8 17 0x71a26519064aac46d2a48a8771fc8f1b5c699176286a72858a54a0499946958af13292a667741c4dac6a771883307337da7c5793244d624cd0738d3e5714b71a267d8e33ecd73798c9997629d0723c9f719ec14e5fb8cfb4f871a8ea728cbf40b0ca2aaa1773356cfb50d1ba3858aa4bbb58b0e657115262da5494666a5753f1ed6b30ca3a7f4356d2b424fbacb3c9998a5d95e51c531dd5b152b7a87337d82c5525fadf3320cc38385fa7f3318c8350d9eb7) (k 8 25 0x19e991c6a74ccfb1f6998b8aeaaab0aaeacaa6b12a8c95455a5194e531a39792653151519425023acfbb59454e4fb4248aa9b19ac93356d4b2bceb4c56e09971cc4b1c652541c8ca4aeb4ccfb9aa7c4cc7da67354e5194fa1349057982995662a8ca121d66f213590c18aa3292cd53e24a8ca129f40caca28aaa6aba4a8c7a35652bc71b041f6678e4895453e5891a2e902378cf2c56ec7cfe4a15bb5c965649d4d19e53977512ba93ac5655241546da892a3ed3b319a8cf1bcaccac49ed6256a1d86ba99cd62a14ec7c94955155d4ae12a9)))))
(br 87
(br 99 (k 6 11 0xb1946a9bdc4c946cf02dc54a5e0c914c8de11f9913691233159289a94acf5ac9b53b8c1accfb99c72b099304509826b0ec5b71a5638d534adb6c3) (k 8 19 0x2b695976e335d1b0e32eeb233bec2d46f49485264ad7192b26d9a5b98215a6b1c683cac67bed865d82b5c65db0cb175a7c33ccd2fc959826793637a9cb571a12106cf2dca319e5a96262982e37d909485152fc9f75a54176cf305f61574ccaca746c26d32cf2e4bb3044ca7dc613284962bf75aa47bab6a8a8e5fa2a5d88d9367db3c4249954deecd2fcbb398cd2fcbb1cc86264c61254d5536096ef71af1551ccd24a4db3d460c128e2b5b27466bdc5196acf51ec64344e9529fcc5394645f97266d758713751e628cdac4c8536eec5a4f5b5ad6354eae1a563e2a2a95c9492aba5c9766f0992b4b11cd7e4a922b53324c47513254c95394d521294b1aba565a9722659e48bedc61672451555cad338892866e93b8c71a2abf4ac59d2771bed86db))
(br 80
(br 164 (k 6 11 0x618fadb2a4719b695b1c6187bb5d2b6d9d725254baa9a545754ad274c64b351b66392b390c592aea1b72541ecaa2ab231ca72769b090c328d9e23c7b5d98e28dc66da370d) (br 171 (k 5 11 0x9aa7ca90b55d98606e5caecf72c64a19e6697661cc66a255459ca12db0fb678b92edb68a9c70d) (br 199 (k 5 12 0x1c6a39ee62cc5454d53942525177151522ed8e2dcbb31e1a4e50949599245b765) (br 206 (k 6 10 0x28b0d4e5554941c67b6da562761b312629ccd49ac542ecc338e1a548e316f1363854d75354350949484a7399245b765) (br 213 (k 7 11 0x2d345564a2cc4286fb36e8e99cd4c49614d732548c598af3254e486ad2aca9a9cc2430dc67b9ae95a265dc549aa7284a4a5491338d8e1f6c331c8d932e321307869454d539495090a93ae4a84a7399245b765) (k 8 15 0x899d69f2a48da26618c3838c52a5c70d131718d789b1c0e356eba9aa1a7b98a12424a93ae4a49492c2539cc922db2d2b8ab227f8329c6daf67b286a6cae6217558ed2acc368a2ea4cda571564a3aca62cc66a666722e3892e4a91eeb298b311b7799295d5155914e4ed3495ce61218aadb8cf735d2b44cbb8adcc2ed354f95230d0738e1a2ed4b6383dcc5254243ae4aaca6a9ce64916d959306538f695cc486d14b7acaa3a6735333393125c8db54a6236ef32528a9cc2486952aca6aa3c56e7c7075b6e4a9aa8a9c8c7254a94d4eb8a9254e6122c26da6f45237314961a4fd312eb3510a517624caeb1528e9aacaa18b954a8ac4af236e63252b3094e6e7b9))))))
(br 164 (br 52 (k 6 13 0x36cbb4ac7daa71b3ac7598f4308f41cc1929f65154ee309f718e35d8db233655898a67b0c1b67bd15354e51949d09c791bd290d4e46dc253a49e9b33) (br 45 (k 5 10 0xdb4ac95aba99a0e47b8c5b97667bed1b3ac4cdb661a36495333ecc3719d685) (br 38 (k 6 11 0x2ca12814ac75aa42d4b96793adb1c651986c71534ccbf4ddb62ecf733d2119edb7d8a9bdd5b5465628cc141c8f7193162d358d9d677) (k 8 18 0x6296ecf2d64c50d3d8a72d5364ccd67db8c495c72b21a4cd3e9594733d2b63b0c92a8ab2a728ca1a84aa29990d485376793adb212a6c6c629b6eb1f65185dbeea616f566e6a9bdd5b5465628d538d8bb759792ee93c955d1766299efb3ac539f75314660cad1b7193f29ac127438df72731eb2d14bba8b35565390b735df66da37090db2293b19999dc24b4b56dc699a5620460a7c957d933172cf275b64363627cdb7589997e9bb6caca66e354c5b96238d821b94a9f976fb2b6a89c72b2562d4fb98c6ceb3b88c33ca7072e3bc8cf186ca434ea515654dd39426a2204c12e58a4e892a12a997e35cbf99a6edb1766789d33db6fb1eeadaa32b0a5519828391ee32131b3acee3126e959f633e3675892d6d791bd734ad1b57467bedc635cbf1f66bb051b41cad998c30fb30eaee2a56e318671ccc9d1c663bdc61b150a3f)))) (br 185 (k 7 13 0xf70fb5894a5a95a5c976db22a2ed5b46dc651afc3da6a8ab5cb712b46cfb4c9765bb3c2dca58685f96f0d54886b8d136390d4e537464679ef25232a2c55b64fc485a94264adb19e5bbed2b28e5198a6b96e7dc4d1b1c689a566db0eae85) (br 66 (k 8 18 0x295c6679ee9f13faaa2aa6a4a84aa456547719868dc8461aeaaaa56aca42a2a9a9c8679ef792a64a84b6c6d9c70d1d646d1319efb38ca58685f96f0d54937434bcb12a8c95095153922a7bc65b62b6a390da5ad6e31794564ab4ab28ca8a9ca1adb1c64498b1363d9498b1a4c68aba895b4351153614c64a86871a26c728aa91715464ab4a12aca329ca8adb28a84ad2aca628cc36cbb9153435376d9d67d90d27f6b29493b6dc6314d73ece38992b36d861f6565c652c342fcb7869d6a921a5e55192a12a2a7238cf78cb6cacaa2a28a95e64a8c91398b1ecbab1524a9254e50928b156d8e3869711b49514e5f9c68a98b0d1456daa429cc33c967339eec7b2e742fc9f30dc66b92b51cc5758d71864d946e36d8db2ddee3ac315c66bc3427ee35f9d6a91254c51971a26c7232232b528ca98aa728493a4dcfb7bb6ecb8f) (k 7 12 0x95a6edb18a5dbeceb6cd1b1376d9f675a37531537d9d7830cf51db675d8c4391e4d8875d87b538bb176bf6d8532d4991768f4f84e96a5ca659ee31514e519434fb5d892a72db2ed3f3aca3a3892b6d3f35e2a36c5d9469f21dc713)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x80000001014000000000000000000000000000, 0x1249a1d6509400400000000000000000000000) :=
(br 129
(br 134
(br 143 (k 7 14 0x41cdb1822ecc4d1d2b5551325a65d14c2294b12a4a74125a9a8e28da826590a609f414e9e42912839074ad9631d82a719610a8953d07a4a823148532e8b0915560cccb1a66a7ab2297474acab95f55a08cb19ab12e68a0c114e8e48aaadb32e5a99) (k 8 18 0x44cef071304ac8f36196a36bb2136326b710fb32eaa28aaa9748129535958fb4f8fb5d9632e35518684c9cbb46eca55452a6b6fc18bb46ef2cf1837da9ea189ab0cc54860e1f690a9655a9c55b15de5055d314479424ad8a4493e4eb0c4ac952a596a720d5e14eaf14ecb2e4c16d884aaccb0ab448ee2acc1a7ac21e4a595a9d8e29ea195edb3ecc32aca332c5793a9f94584cac6d997270db2accb538ab32d2b61c847d996426571b67896a56c722628e5aef29c54abd1b19ecb3057747112bc8b2a4860996af23c9f49cef41cde548549425292496a57615346595255a14c15385368298a42b4aa5590a5549123cde4fa19ec5304bb7d867cac9f2449a8ca3a92ab10c3abe5689a4e83b2c95a26c726aaaa56c14cb8c585767198e28e99678296ab4d155a4ad3355164e1e52d32e424b62733))
(br 132 (k 8 18 0xf733c31cc35a86da9c9d4a8aca7c914e54762cf49e93da3b1aa8a8218ac29533d546c64f673650c59ecb4a0b225d4c5a4ab25042d62e902ad6598e60a546799a5dad4aca8ec59e939167b8ab3910a9b18b198ac15da8e526733d546ca1d655b1c6dad4c532cc295252aec6596aada2c7c5a98a33cc7314bb2b4cba2cad5d186659b60ab9e982c730ccb4b58a59c97304294a1256c551996c75d85a98b3d594ef8fc4c678c518acf9e87d996cfa693d535df1b) (br 144 (br 153 (k 6 10 0x1865c95a41c5db2cad4e94347d073c8ad7bd54aab2a2b5ef5d2866595b2d33aa695547e724e59735) (br 143 (k 7 14 0xdb51c7d99a5894e5ad642b54ed314e7914e5ad8cf71523894f1dce36b54116b079c8cd2d4c52e50a174714e5961f6bb2d427d12cd0ba4eb2c9896aa0eb465dc55b553262d5c6b390a6595a2d571505ad0ee44a94629a7072b4cbaadd42eccb7d8fa1248532d4ea0a362a4b956cb458d4711e5dba8895a4e20711651f85556722a4b138ccd65a3735) (br 123 (k 7 14 0x2ac9f2e5464889f23d5e5ab8c5595e53a8222579549725a89b20d3b47b1c5296a2945aa7c8f11eab14e5a9ed8a8daec5896a4dd722a4b92d6627db6c2ac58a3d1b4edf626b931d53b5ab3c1d5455d92d515075c962d3075294fb5d96aad) (k 8 16 0x1692a6aab1c1d3105d32eaaaecaca4aaa17b6aee6bb2ae9e56867962a2d9c3bd5675d0cacd5549838a186591283a44a762d7462acf454d4ba95b559b8c51c4ad3234d15953d0a56d5545958c55d4a19de65a574d2b5454d663472aa989074dc56cc45f3341df4f49d59ba95b55a38ba95a9cd1ebb79089524de408b1ac8c76d9079a8aa8baa2a5b6b2049ccd706332aaad3434dc54cc4a2cac5152db59025a5399ae0f42273352aa52559a2a5a9adbf2e29a2eb2b554b5455ad5d1b7410a741ed640e0f1a5552d0de6d9d695a374f2aaa4a5b6b14eaad749aad65a6ba9c9f44d4ea628694e9628dad4a2a6aaad068e1e4d31f65d0f22d10b950b542b622e55a9cd543a95ab88db55672c4875ac939d6d76f2e3)))) (br 131 (k 0 0 0x0) (br 137 (k 6 13 0x12d59465294b532caea823796a96b8c894cc4ce5ac527a7da8225c874dc4cb1e5b1f49c2ac9b719766399a6198a18b592965a5759951c954b672ef) (k 8 21 0x3f96ae32ecc51825c98a4dd396dbdc2a2a4cd54d4f6569cb3c2a5765353d95a72ef0544a9cc8a59ce342652a54e2549139c68a93af123adf7ad0a7e349d316966349d6b672a4d64275674df32a4b4a564b95fd49a5ade316d22e549a8e546349d2a732a4d06aa254a5204a95247deb4a5ac7592934115240b2b3dba96351d39169b5a72b9ac6a9d5549b2826479ea98a9514e4c8a57d96aa0aa549a2855e8ea2afeb1dd4b4a8a7119e4ad55638af6689d5aa649594171b2c95c6c4ad4e2acdb38d6a5ed755cd63a7a82c19ac7d43061cdce33ed5e1472ee9efb678cf7794b57c526d6525f62cea1e1549a0a6777151c4aea0c7546d747a4985625412bea8cd6723129ace6ab4f14fc4a66a0a93450cd38f3e5055e75a9e5cc1d5652a7334f266e34f7425ed335ceef5918563959b593530b39a7d8e3e9fcb44d662679df27))))))
(br 125
(br 137 (k 7 11 0x27c950c133458b2e660d2d732d8a4b49716ca132c9f5dc342c52e3991299896cccd310d6992eb15bb6c24b5714a99aa32d5d9252caaaa4b2d9e896a14691129ca858a4953d4e56218a9fa5e76ef0c15597b19d3346d6e0fe3d93e2dd1ed33bdb71f) (br 131 (k 7 13 0x5ac8151ca50d751e92ae835e92a3d153ba9aa452eee93cd4c7a772b13e315ee679522eb554e54d49545a484d53a9fccccf658f7102d33ad955dc69d146599e515a775273354963f210d74fd2b92a4f0913351e8abb8cf848cf4cccb90860b8c9f0cb4ee66d793a570d) (br 141 (k 7 12 0xa6a3e33d2b47e629c94947e7aef262212b59eaa413ad754afe9592b3514a2a2a0a734f3ad277786a553774e4eb9acb416e3794b4f19731ae9332069a2d3774c5399ac841522a69296996b733696942ef14aaf5d896a6aa31b42ed6ec9acf5b26a5296ecf29e84ccdae4cce325b4f424c19c72729ea99c6cfa3a570d) (br 143 (k 5 11 0x9f53d3d2ed4716e17c735dd7675bbc27a53982d34ce7234d0648a8edb1a72b) (br 144 (k 5 8 0x2bd3f50cc30a36bae22dca332d7667d6c578d331454aed6e67b8c96a764299733) (br 134 (k 8 16 0x13f1c667cc53b28e67c244f8912edc632e8f4529ab8a923bc9135e765268a196bb35e133329284937ac8b2aec4bb5caf55d3f1ae564a557dbd8a27e9f2a661b5c1aa4a2e996bb16f32d77832f69f8feaba6eacd6d9e4249128d4f51559292a7ab38755cacd2c61ab33fa38b2a8aa78b736ec30909d4d6c2a92e4696c2aeaab49998c128a2a4a3acaec9151c2a5595b90e9f29ccf71cb4aaa9a9a9de584cb14265ccc999dd4e33f495e5592929aa9b335882d6b727d352954639986d7245331ae65d1d8a30c628b661d1c9171c9c276e3b7a8f2b) (k 7 13 0x2924095751d499e8a1cf70a96b6c272db2b67b6712d6095661bbc4f586a19ef3f314a3a665289e9ef6b19f4763ca51973f548629ae4badceb0b762b0c61b3c4787bacb711535bd865a626e66957953692bb77857bdccb30ccf4f4609a66199f4719ed76dc942df71ab95e9da932b)))))))
(br 123
(br 131 (k 6 13 0x4ed8792a8c4d58e8354d2147c27eaeced3518f492be4a8fa4e08f4fd3e566aac72e4c18a8ab47d4990b8c495354e5194558e9594947d5217295c7e42d3) (br 141 (k 5 11 0x1765c98a679c65b932ef54c9b9c68fb6c98b0eaea9f2b) (br 140 (k 6 11 0x14328d53578c13350a8fa5adb18263b4d2b23e24ac5176c717663b05c64b51f38cbba184cd5c2ed5f731a48547e562131f4b5a715) (br 144 (k 6 10 0x11f26e8fa9f3b147530d766d639da3f4315e5a96e4a93a5c8b71728562b8c4ed25214af51a3f2b1524a9465c96247d6ed3) (k 8 16 0xc735c9da8e334c1958a34f96333daedb1af3315d77a929f89695f4352d634edb652656bb25651c9f4acbb6d8a1adcc163b4cb5ab25baa69f8449522a58e5ca8c4fd8e5ca64c115751a7657aee564dc5daaaa9d0c51b5c51cac35d379d884a8e564eea67726e51a76a993ba193b95a149ba6a958a62624ecad5b2dd4659535a194329ea6af2b677a96a9a869bcb5b64b4af23c494b7548549a56a5c9322be56c71dea9a7e95a6ac510629ca32bd3b9593b2bd76c1719534fca9a6a6dd945ad8f56656a989b4adb69fcec2a6a9564992e58e6da6b2d69c5450ca72bcb71df154c5b6999c7272e6a993b09d305766bd0c9ed4db655a661455d9229cb6da62b65613b54d765dc5396abbb8aaa489aedb28671cd4bba866b89931dc6ef10960cae2b1f)))))
(br 131
(br 144 (k 8 20 0x18aeb34c4a98e3ad3e54b8c5568e152a6ad29cd5462b2bad65c99cfd6e152b4d555d516d649d459a915274a7314ad8a92dec658e8e58ceb28d3e56b8c42a4aa6a725554d56ccca3caf1e1795a666b5d3d4b297275152bea84f98eb74d54765ca3a6a4d4fcb1a8e63a7e4f95b6b16351c832b5c64e4ad99a578fe3828d3ea395a9cb8c7193a5898aeb273332b32bdc8b1aaa3ad3e9c95ae3139aa8c55669a86a6a92cccb18fe93a969589d99b3c2ea6b15ceb2c699252d4c329dc60a0d1563a3d2c56535a5acf150aaaa64aac8fa27d4e61b8c4e9a6b1a7f334ad97731a62d6acd54ad4e5c6162eb4fe8e12a52b4c4e559aaa753f998aaa72e3a2d242a635d6c99aa6ab24b4b4ada61a74b2b2496c7334ad96296af34c65b1dc6283552ab3328e9ccd5451a6b1c95d71f) (br 134 (k 8 16 0x33c9a96eae9026ad3fa3a3e1625bb5d8d5c45e569524c193d55632c7479984b95e51a74b1314cf9d8ada3f6352cc74fe56cb1622c715ad8816783397e7313ea3aaaa30bf65a5c5399e9a96ec7999555c547a18b1abd3f31e56c312753eaab19ae2055519cd71972b8a8a5d54d758d2b8f95519c84ab68fcad9ed3087579865893b18f4b24ea7a7733102b594b632764ee4e58e97a91966998e57e6c4ccdeb58a95b94b8d0af29676b5a9655dfd061029aad655a9683338b1ad2aea96aca322aa9ab05598aa0ee232cc331c6298e3d96b205876324aaca32a5a2b714888ad8c494a55796e3e94e6398b4b2c73328ab1cfd3e52d3f4ce8ee3) (br 140 (k 6 15 0x5cd494ec71ab24fd3e27d3975cd452a6a10a2dced492bccb47d3e418a4a7f1a595595753d4cca720d1fb188f99eb7295359c9aec729a9ca92534b3cf676ef) (br 132 (k 7 13 0x47ceb275270898fe57a7c8165986057a7e2acb49d2a75cfc6798a4ed732062a898d38f8d3196759a71544d2b2b1965092b92a4e14257a7cd72d6accae2a1af1599a92538d3678a4b2d2b2ac55bae3ec7226455d6958cf9da92ef) (br 156 (k 0 0 0x0) (br 154 (k 6 10 0x17347c999c68fe64b926675aa635e4e958d7a5d2469aea7194735c9f2a55e2a4af2e73a35eca13e489ae95aa44aec24caeb691aeb2d65963acd338e3f15) (br 146 (k 8 15 0xa733e8a93b4c69d2d3b09f5b94ae30c171bad47196719d6162cb34ceb182e329d522c4e3314da2dcd73adb317475a9347294ef3f2e69d8eb35d52296cb3ad3fa4a04b98eb14758a7a5399ea9658a59d8cf51e9240cac6697e5c8f2a493315e95a7715292e317255b14de2c69f9ae54656a4dacba62579173712e25dd091f2c6a89af796245098a7927aa8aa471b66678b6a6d2502292911c689a7cd74ad4a52428952a4a0c7198a8fa7d6ec709928469626ca52caa91eeb4ae9215663b8cc533e76ef) (k 7 18 0x274c51fcaf4fb2c2a5969505aabc7f4fb8cd316e448a8a6569225423496a085a8dc4c12bcb9a773f2e25b93f37ea49fe6c18d5f8d312576f2b4ab211553554f8aea7c4d9573f3385096a54989506bb552f2ac98f56579b38b7566a771418c519caf2aa40899ac8e33f48840a24c56bb1c47d8e5ceba1eca926ca32accf1dc9f31c815396a31d872b0c71d6aa264c1274b91555158663a86caef))))))))
(br 137 (br 134 (br 119 (k 7 14 0x36d534fd4756ca0a4ae3282a6a4b33060972891d49d8a94d4c5c615661d054d4c58a852aaa690992a2aac94d5050b730c5a6858d857192a62a109f9b761505718a93a1b6b8d8541999412e58a7189d38cc5accb4718a0de4b9426673b1574ce8296aaa28f41b4ab31f) (k 8 15 0x12d4fa8f3346c304918a87f1d49199afc4f982528a15baec27d2d5c976c70c78aa5ab4af6b79414b5555a666177418dc7c9d8851a4cb6288d94636d7663d05370c7ac96f3f8a862a9a8528355494cb18ac6acab0cb455572d0b22a6925bcac33b0bb27d6f3f998bb28c8a98a85152b4ab24cb2e8e0c19995b8dd04a0aa6aaa672d4963ed70a9274549723a93b3b32ca18a899aa4b95e55958865adcbf5d8b2aab41564accb4a0c963ed3052899acad66dd5c8723f4719696c9d7e19651afc9b28452aec43932a9304c36393f115507125494d506f2acad35516999a5a8ddc4505474724a61aed6ee3)) (k 8 16 0xcb214779fc9da5a3fb04658d75b8fea12d460863d5ca14ed6a7527a8a8eb34c9f36d992a6ca244cd2b5255bd6529431ca35492250c565a2fcc127aadbbcd39d85b99ac765aecb3ae24b4a1778ef9f8ef2fcd335cdb0a15bb1ccb5dccc46cb8cccbb49db619a6096adb4a8cb2ed5275850d4f96aa3154f5de1df3d3ae569d05bb0e63aed5735d3924a9693b7125a92d9db632e6badeabb6d1ba9815a81164a99ea4abb236db3addf1f09692a8547ca177a561429da8c9b6399632c50bbd6714242997534fc954add6c5)) (br 134 (br 119 (k 8 15 0x11533d5b51c624b996a92bb0abd6cc15d945485418fcec2e4a12c53b4c896a9cb16096e4951513f2d13f1f09b285024184ea84774492eb75d8852852d1612c30923363212a4d143f0a93392e5b9683daa677ab86b554b950aed47332ae9d9422ed276794914e9f16e619626092ed724496aae9d942bb998a333c5cd4b51ccc93a96999fc2949196942bba38bb4cd5b13a851594e97248cb62a18247aee3edb1425893a49c286c6a31867f276b1b1d0628cc718e51d56e22fcab36ccd2c463b0cc5488adad656eaea5a8d334fc1428730e96adb1e8e28d3e13a4898a52952294461887f2d1365b96317c9b5193b479dc9998e5bc7ca15db8c152b7266b9146c147cc56b8c54886f1f533424304b7a7aef2d2ca62aeb3b2131f26684a85771b) (k 7 18 0x4d4308c760d04b72c66f242b2a822aca5c4b3234a924855325145466c631ede5056bab8fe24b4728ec7a5a646597624aaa94c995b99e2ed8f3315e5da662443fa94bb2a4a30de2453261abdc62bc4ecaf5f9825ca56db2ecab32e3e2bd2e4246d850b8d3761a12bb32d6e47cbf38c71a1261cac47946bb6782fdb6bb4ada71b1865bd9e2bd762948525535999414d5318a9534ce3ed722a67947245c727)) (k 8 19 0x17ecf32d331ae419965f8b52fd773d13b32e7b1527a5462b2b2a2a9ace95a8e8c88ab4d33177539ec7c24aa5c7c5158214212a8654ade4a56ccc8fa67191655b943151832b5d8a126637a4f8b7254565a4ad8950aed4693857d4b339499697f2556d3d10a96c64525764b4a18ad0c5d98e92a4f3b0a1aba929da332b618a325c518a34fc975b97ecf0a52465a9d8a3174711ec8f50aed2b2742fd4e2d59f27054d95715149d54541428a92649127ab8a765b150b723d763faaf1f6d852b141ae479de9262a762ecdb8fcf4678a15dd34a79425da568fa3247e7b158dbbc8aa324e98a638b296a52aec854cc294a155e8e3d922958586669ecb4bca9b4926695ced77250bf31eae595423165b15778c58d8d30bb4f8f655b1c31cc169976a1b6c5d98e6dbbc31ec6298e6a1945698c72ed3d8acae3eeb)))))))
private theorem closedC4 : ClosedState 0 238 (0x80000001014000000000000000000000000000, 0x124921d6509400400000000000000000000000) :=
  (br 135 closedC4_1 closedC4_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x80000000001014000000000000000000000000000, 0x20924921d6509400400000000000000000000000) :=
(br 160
(br 131 (br 138 (k 6 13 0x14359d4b86ccc6994b86c953d4dc52f0aaa955bab122a4c5664b52e64b212d25c8950cbb08b2a94c86a248992a4ba2d4992e4e25a6ea32d83351572fdd69993359626ef) (br 132 (k 5 9 0x1030bf9fc7d3d4dd394cc9eaca86c6c40e669ca7a40e5713) (br 134 (k 7 14 0x1352c6a797e9f93f58a8b254cc3136d5df072b17ea2c7c2c4a5314692c6a92e64a9aa662fccb95d2c5dd4595a6a99ac62f34592d9ce29c56256195a6f5928a6285faa4a52e4c5928a2ac4752545ba949d3171321) (k 8 17 0x9da4892ac953550e35caaa54ad4a50d33ad8b46cea658e0b2f494a98a3034931adab3359aadd42e4a95a94a31b49aa98552559bad742c471314b90e456a24a9bc8a91a6ab4507bc0d4bbc8ad38a56aa4690619529d63702cad2559316aa85044ab3791a68b8909ee054f666362fcf72c457ae43ac91368b2892ae489d65aa8aa91d7499f84f90ac5294898cb45ac4b98e38faaeb90af55d72cc96a6911f35c8d8d8a575d2432e9632cd38d8a7b2cb92d4cf718cb898bf75aa642624b92a4c2a422fd5373152cb27f49958cf0ebb1aa659626a5de457e2467aa495aa74977c94163cb94b79a29132e6baafb630e334ee68f996abc84559d6a5bbe4b3914f9c892d4ad254a7aaa832cbf36b7a5a9516d732b0aa44fa563733d54ae475a9e77ce4abd264b35)))) (br 129 (k 8 17 0x13123f0d575354cc9ac9c2ba96a7b75626429892b4861a899374ad6d5752d4d5314351360d0cae836cb12ccb56b9a62259b2144c93c2531a1ab41f7274fd712873d575454dc4feaab6abacaa8b2b84a6a4ae1b61075564a9bab2ab2a8a0bac4a54aaa6e85516424866a555359889ec86ae4ad2147d4355e1a4c463a870d899134f5354dd27b0b2c23e9bd1535908a5963854265b391a64b5216593521448686ada561f6b1a16929ecb4c19b690c350967a7e9b89ecb5394d64e16a4acf535242959659ecb44c90a4a986586ca9ac34aea1b096b8214995d53d96a72cf2eccd305ef1b) (br 132 (k 7 16 0x5256507b9f7554f64e8aa6e4acbb2b4d33ae3e89d0c6356518271ac35528d732b5438983eeaac1524a9a933d1499ea8aad50e3e27b1f3de5a27b4954e4f570b7719866999e6b9d65d5496daa63165663442a936d5961a2932b55d65ae8595436ba4e49d84af33d1f34ceb4dd3d8ac6d39) (br 125 (k 7 14 0x595521ae67c967b495753919e96cd53f1af2b2540bb66b3c9735d4b8da570d2924f4cd9aa7e9592b1f0699967b9af3f0da24ae22c8d24c952ef23e49b6e4a494db5c67aae9332ae77a4b3f46d314de1b13) (k 8 17 0x1432873755c4f66aa9c6c4ad2192a72357254e533176a9cc56b2735b52d1bab859d2b92a429346d43c09254e4495394c5334555649515b59a6a5a375742824c859f8931dddf254c6cb132aea5a56a18a5c7c5896e2daaf62d4f0e3a7afe3edb2ee19a54c949590825eeec5a4232ec66717259172bb6db3e364ac95d8496acb6d62d492dab0a6f6325a8fa434f6b865b1d3750c55d824950a264c1a18bf4ad971f4ccb70ab30d3f5f92e5bc6dd604cb5e4aa1d9416f334844cc9499c6dae36d8f5723660ad62664a31db71f0499565baa499565ae5fb2c50ccb3058e9b8991c4c127ccb8fbac4c53346eae31d964c53346eca46cc6c95218fb8e260851a499abc94a1c843ac60933135164a2af135b9133ae871f4dcaba873377c34ad)))))
(br 131 (br 144 (k 6 11 0x9f206c3c8ae48910324d575ce142eb2b995a432ab8abb7753e3254955465674f6d34d23eab97334ccb53e3254cb154c94665712e725616ee63d035751947ccba7a8b39) (br 138 (k 7 18 0x256cb2e454b4d3353c9eb0c4c84ca32c334d5e60cbf59ee630eca30d33ab89eaa49ea65994659630cd35cc61a6757594cb06d84578a9508d434cc3509968ca3e490a9d3d33b08ef4650d619748c932b8952584f752f325acb39eec8e048f16bb0d16d24650d0c357943611a94560499da4b4b02c32ef1426449226d25ca32710ef8cae2a89525cb04aea9eb5b02ccae25aed375) (k 8 19 0x5c569133c8b06a8a9654972b4ddcabaa25c9538b27246ccbbb95723cb3db5862cb9123699a96586db992cfa5b5860f32beacf77ae9335b55d2bb39d48a4aae436dad2dacbbd7481ccf3e2db032ef732eecb26749ca957186a19a6af2d6cbc58cab8d0352cb0dad332bab5b2e8a30d954cc69a06229de618c34fb04348bf6190338d3fc50d340ed655a3665d8702157035ad5b32e9f190a4ddd6d466d6a7a727dc7ccca8aa696b306d25a557516c216bb4aa658d16a32b17254866a7e723dd4b266baabaccaa45f99660cbf52cf7ccd442a6a2cc965286c2b90fba8a66a6d25191968dce6ee06520479a8ae244a7c4cd4b4fae4a8899d453d4fd2435222d4549bb89a9e8d2cd8874dc8d9c695a9a99d2562a91eea4a96ef26669a3719c0865ccd6b56e9f25))) (br 125 (k 7 13 0x32ccd4c409f5b91e658cd294b56dd2424eb1658b167aa454ae493ce64b0f19e7b87b9a4659a6b154d5295830d322edc54d52467ce65a4ac6c96a5643d2711e9fb5c5899acf8d8a9262b923647d264a5d5990ca2c553615c53126369127b0d25970d) (br 129 (k 8 18 0x5353733d4329a35cc7267571337bdac2c49d18a934d14e579569b98f43608abcfcb7ccd434dcc765c6450c60d36332d1491ead2aa9692a5495d59618333ab9495a69b272eaa79c6778db0b1144714f99e6da964cb2c628cf36d974d55e32a1c3c8c96a15b5899a994f583183b5a7a4f4ab60a9cb5dd498a334f6588f264b553e871f16d1ae4c9973318b0f29f438c94560d9f162c3dd63e93ce429ea965828d5da1c64a9a694347e73210995891f56ecaa98b6ac719486ba0c1bbac71949d6a5fd5b52456e333d19f2b11e3fcdcaf21a9ec9d871b) (br 123 (k 5 7 0x2634b54d434cc92a32b2aa6bbc6c2dd0fa188b2d4998d88dabd572a58315) (br 138 (k 5 9 0x5d596a986dacea7b2e6630ccba1c3c162992eaa96596eeb266679af1b) (k 8 22 0x12516952596eb0a92e44799662d2430d4e4990d555c64e4b962bae4a18a498a4932ef59d4f33db62ab4971c96a61729cc96962a4b117559ec6a996230d9bc0d2539a192518ab2a4eeb332b4d2cbad0e630f19e54d652c5521d77363ca15ccdc5ac658cb6d8a5b2dc72587861b2dd7334b423e4a171b9a972550e72ab892aa53965c8432cb5d454975a9e2c6e32a2eb4fd7192a8655c60a7265bacdb50c2a2db1c4994864aa1d4e1f1f1969698e9ba3f2b00d63eb8f1650a6e5fa3eb3b6d219299b2d6b12cac7a5ac3267511c66b9d6a919e6ba1eb90b0a9ad4b7aa8dc433cd761a4b7554d65b18a9dd6da38ceb93d241465fd24cb5958699da61b1b0c36b85193224c7760b8c485c71b1334f9864859ecb0af71b0238e92524b75fa9e296b133d3329b0d4c596db879a618292b8d3377887a5a9929cb54e54f8fa5719)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC6 : ClosedState 0 238 (0x10000000000001014000000000000000000000000000, 0x24820924921d6509400400000000000000000000000) :=
(br 160 (k 8 19 0x1574e54315d4fcf740eae65a869cc4c23f39aa99696858ce557162bc99a4eb2e072127e96a6e4b4cb958f72c254ccd4928654ac2a4cf4254a9166aaa4d95752932d938a2e144128655e7aa2a54132569646da559d6257f5d543aaaaf992a4aaa87498fc240cb6da7e77c9e2675913969438f89399f437bc5417e95c7d4327f616589f9d7574dd43584fb5bc3454a929f9de2ad7d33cc35b65627b6589a8aae8c52c467de42445d11f32e72b12b4b218652996b12495f33d53551eeb7a675d9085894a4e972afce57530a712977f13a54d566a14567a3e61545a8cac52e56b0aab354dcd89c6ceb132186854973214f477a433324286a7f1f4d62b07) (br 156 (k 5 12 0x1656756d30477a3e29ebbabacf183588e21c53a40d72c357e0e7b9076b4b130df72123eb79ef0f) (k 8 18 0xcf2ae071943c56d752c60687c8430e1e7ba67150619d74387a1a7dadc36e62bfaea38cc3a9ebfc7d650e34cd442fe3f7587ac2a18c32a4b1909432ecd74dcc71c699c3c9998a6d9c6adcaceb0714e98a5d5631f8c82558798a3e8cafe9929693a9e8fdd498a9f6116567b3661d0e2a0a1d959e62aa3031b71f23ee33ac878a8c3ceb95a6ea1b0e1a48561435f6cb099d5d610b2ab8ca5a4b5b661a4e09f5969e3e9165a91fcaa32db30cb70f78ca4f6150e1e49ca5a6630e870f8ab04959f6a197533d2ba892b629c61322e838ea299ceaea53dac699d74f8f92b183715946badc4cd5d959a671b3c75d7c27cf250d3224848a64c52e943608d7bab0e2a52c618995853f7114b4cccb6796e40d870f206a5861c0cc799b5e326751930c8792461b527d8b730cc5ceaaa5d0d73ecc3baadaaa9c64307)))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,true),(138,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,true),(133,false),(139,false),(121,false),(145,false),(151,false),(157,false),(163,false),(166,false),(169,false),(172,true)]) closedC6 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4.result

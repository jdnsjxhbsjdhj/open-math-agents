import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H4.R1.H4`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4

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
private theorem closedC1 : ClosedState 0 238 (0x1106000000000000000000000000000, 0x133e4009400000000000000000000000000) :=
(br 135
(br 142
(br 139 (k 6 15 0x1de3bd1999a8e931de4dd1999a8eb106b97e9bd6c63b9926c99662b6b38ee5fcc52743537b1859c65554dd57a59314dd1949e668db3c55e76a3867aa4b12de6e939df15) (br 167 (k 7 13 0x304953bcad294b2a7a948bf2e6f24388b4946f28a7d448b72f4b92b4c228c9131d273ac7d611caaa8a30a25f94a8b948bd32d3b9988b4ce3e47e4aa38cb2e4bd3092755d2947cfab113b8fa8e256f623f451d4a55957549632b691b4cd47236af55cb5cecbd778af35c54a2c6151c47d4b330ef35ca154c956ebb) (br 146 (k 7 14 0xb92942bd625c94a5f94275835ca55dbaef6b719e47c439e6bb1163e9e6b1bda62a9152237555354b5153167a8e515478fa538917657962594855494b1911f4f6d28cc9c23ea5266a3912cba84a95d97eef) (br 171 (k 0 0 0x0) (br 153 (br 62 (k 5 9 0x5a5714bc97d656d5848cada9bca4b0cc4a2a634d) (br 48 (k 5 9 0x1266399e9b1665d96e588b756942d714291262b9) (k 8 20 0x49cac96ebba4e7112667a728dcdc33ec29fa36b31375370e5367e72a37792e28ca62949832f529b59273bf4e4c559ce9e661d999c8a99cb3758ec28d85d9465698e50a449b142d72e6f28b30e729615349b2e5828d9454a5314f4f31636128b4d46d17950a526d1267863aa49b3bd262e4a522a52ac46b2ec5894a891de93458344999e5d8ac96ebba4e712cd37d888dcf5154a72a1e4e51673f46ef2514e5214b5ac3150fe4999e5d9e69c937b0a37b10ea395628aa53950a1489ae5cde5161b0ef498b94fcc146d7667852add6d1ae33d4b1949c5b97eef19e58a6d16290bf31d26136a931d9e5d9534ec26d623f97649dacf317649d34cc9833946d16370a9234b72cc95284ad6b8d233c892fd29528bb5c91412a72a8485155bda3277a1aa9cec8c96e58b2d1f6b8d251865ac48924ccf4d8c72b5224ed1547d726f))) (k 6 13 0xa1294659de9305fa4c83ada7ea5aa679aec464ef5551394ac458d739b9dea993b5155954cef89c549f973a5929a9c7d1b))))))
(br 148
(br 147
(k 8 20 0xcf13a57afcbd0d297eb1a4b6a90912b53222969298b941664ca6ca558b52569494c57ea7858a6d4f2fcfe4dd9e44d542d4a522ebcd54cfa48bd89a338516a728a7c4d31526aa9ddf454d17626ab6d47c1665b9ae6597e2fcfb4f149394a1bc88aa6ad4a49429d9973326562638a6d4d8f29a52e15213bd124cd9f450614d258d246d48490dad6a17eb5c3af2409329982b71279aae33cbf2bd63494be2f150da92ebca8eb127d315a875ac51fa7a5f3d)
(br 119
(k 7 20 0x99a745295eb128c348f68b1ae0cab0b5334b895294258d7475121529024a96345454fa60595515132bc228fa49a945295e89a7452ac53192898a729dc4d162a6d71ae931196ba8f3b4c458aca9dc4e66bb21426c8722e9e3e875e047d26cb151450c4d3192850b5d3144e668b92545d5ec1085525d64d844a2ea5264b157926574993048b9d9833066299afc294853ea6610a931a4b14ca2ebd)
(br 140 (k 7 15 0x4d8af5f9969304ef02690d345b288aa6a24659d4bb13b47ceb2bd761323eabd7e4ed9e12a44abc8b28d96b10eb4a93b214cb47d0235d133ab042f8aa438932c63e4293657ab45f99e2ecb12fcb52b48a72845a66bb4a90a4094f3ad6d1164c96b458f8b55b54f9da945d926b18bb5790e624af98a9e4f6763a849d153b1fc7553d364ccb515351ebab6a8a2d69a931fc758989b45d62bd) (br 91 (br 67 (k 5 10 0x4dd1f44c89d7d6d136578a189e2489efc92a2fad11f2f646899ec22a5dad44ea2c99494d353) (k 8 18 0x32cb32fc4ead53d1579ed3c459328f85aafcbd2ee8aa512f4e97a67976099afcd23da5e9d31ccb2f42af653497a5293297b3d37310ea168722e94a0e699a742272eb5304bb5b4b99664c5155b647892da48f13ad34865d6c4e9129b99f6322f4b2c7ad3d84197e28e7a8fa6eb54cc5ac94a2995349843493a51a6414ac4a74c1a4a6f17589252b2b6c7c92d5d3b312acada692deaca86a654ca4cce5ed70d723d4a0feb514cbd2948b0fe99ac8a33cc6f1af253386ba3eb522c4ec94a52f70a35c526c698a6cb1d3cf38babc2bd766598e6086096252abc22c75589024eb2cbdc29554557132ea8ada53eff5d2a2b6d4eb222d852bc5ab2cc73052133c4c5353a5882869a9d16a4c8af8bac5156b85894a5aa2b491173b5f85093a52c94b55d97aeb)) (br 77 (br 182 (k 5 10 0x8ba4ccf0d23daa652a754f2241264fad4af2b58e5297b1313a678ab3d) (br 189 (k 5 9 0x304b52bcbd33c6597a67a5c5e99e8709967526a791267b1c98a9f17) (k 8 21 0x4cc92a9f6515a6097a67d4cb18a6b9aa699cbc679969f276155ae67857946d755d96b12ae65c4c264bd53eae678cf3b90e2f52e55ccf25c87d38bd33f0e5f515535250e4515554f5943ed25311d4a56b88933d8f51292b9aceada569e89f4be625ad339d9d6898d755c89ac6aea666bd9cc3aaf5b28aaea2b49166a294a899d7254c6a3c12ae55ea624d534ce5e61cf635ccf32d6289889d4d2f1592953aa6966b11ae4b98e98a267ba8ecc5eabe6790e33cee4b8b12bc495624390249b0457916cf2fdae16a4ca4cafa24cf638b12f4c78be9499925b283bb5c6b95ecb33d624fa5e8985adaeb394f596aea694553e4a89ac4a78b353d236b98e7b27c89a666b99f2fa8e5cb2aceadaaa75a8a988cb31d319292356e9e32d67898a28fab1264a52baa7af6a389))) (br 63 (k 8 17 0x53ea2aca2eaf14745d5e1dc9739cc41eea24fa1c55ea26088725d7a28ea8abc971cd971328e3b92e8bbac898bb33cc1b283d99ea514499a88759551315944d3a4971e59925a6d4562d70b33cd17578e62fd0e57c57594a8cc5ae4951775899b0e6baae771828909fa2a732b89f04a79d6514eb44d6214a4cb5d8725d5729e25e8a899d6b1a88c3a62e3b5da725cf63ad1797eccafa9e546265949f4392e29292a26b113344ca558d7c53ebf656ba2fa514f45d5e2fcc1989d62bc97304bd898c12cc5192e8b9665aac4cf19ebf6be5caba2e57c97a28bf438a4acb4528b5f6b94f4951798852962bb2f4c117b5f7594725d5128ebb35ca3af4c15352b4bd3189e243ba9e4b8bf43877225554cd4f4e487898871dc9775a2f7b14a4c8f64c48bd953d27a8b9eebe22cb5304cb33d3f6d) (k 6 11 0x16a42964e52544e97e6396a9913224cfa5a966352aaa662856abb2283ed759e2fdca4aa942648b4cd263a99ebd)))))))
(br 94 (k 7 14 0x67ced2b1459dd1d3324e9ba574d266f34bc67a5699c5c93945998a8a66b2d145899f4d9d8a6c4d2797a2f19276b28f34669aac861a3a5e8ba47390bb57a4e97cf4b2b360f34ccbd23091a6d372ccafb2c5ca2aaab2ccd9e4ed471ed234bd760872bb37b2b133b515238fcc445a7a678b51fd4753e3f21) (br 88 (br 146 (k 7 15 0x44d272661e699a935157ca8a93895f68a4cc25da1abd46264f64f2f0b8bcd19a283edc4c18997293a7347052899a2dc5a1624b8df5ae9c88d26d7247d5b51d4d4e6272322b17052c8d2f6b9812962765) (k 8 19 0x1234cd2f09113a5d916a51d49db9666294e567975a3d3448933296936512f4dd9e959768fd64c0922a3ae2ac9275cc9ba4d5491aca9ba4e4dd2b257233ce9b510b2c8e6617f3b8fa6e9585aad699ced499393b4cde64cd5f49e5f450b2ced1751d2fac875cbd17ae8af16aa3ceca3b2c52d969a2cb3b51c2d499206774da2c648ba9aa28a8d355916b472672f2671786a47390b53837551676a6a8e0d24889a5da7eb597cf465972a98bf26e8f91a8c9f497d66ba4584cabe3ad6465555c4ae6b5ae2ae927beced6a32c5b93d5a6be8caee93cee6617e4dd6b2f276a9cceca5746125e8fa4eb54ce8e4ed3d0cb5a8c23ecbd6b49d337991f32c6bab2b2cce4626f494ed5d3ac4ed234fd33a4d649da5e57a6e75d962f15)) (br 82 (k 8 17 0x54459a26f348ca893a9f919b2ad477a324c6a27d2468b16512fae8d3314c9162636548e4a10244a35470af988b695331a4a728ca4b658b88cd35494e52149545b8b3c35d269db022ba8124c4bd3b5b976a7d9692a892f48e4a5968a5967245cbb2cb230b32d49317ecf2eeca46cee6213b5fa4cbb8c88b58c9dd354f495132cb454e519b8ccc2a277ab69fcc549516769ca1a9292533e8e2d4ad91c7c95a464595d22c4ed2398a6e95c5d9e4ee662363e22e45b3d1f4cc98d9692a288bd750d9c93b51c755352f45e3359) (k 7 16 0x4a96b3b4bca3a4693a5e48e562bb3b3cd3351d1798c54e512b8ad545aaaa51c4ae5e4faa73b48e2b3d0fe67d1433e76a385797e56a4c5ce2a7f33e5e8bc649592ba8a8a8cc3492925a4a8a2e4f36067a9c84951b3398a428c93146498a32ba9f4485ca5c8b91533192a3472945554e54c9745c9465f9d4929524898e4c9428167d34bb))))))
(br 158
(k 0 0 0x0)
(br 134
(br 142
(br 103 (k 7 19 0x12f50d3b0aa2c52e639cb33137998b0cce8739172528bb4ccbf255124cd6255f6a50517cb93949f1a4dd27c1858b4d27bc8a0a4b5724b8f4ee8e0ff712e32558535b2c6cb2a4e9ac8d1f27c2949b5e9665596e2ae50a76b2a3eb90feb12ca58afda6162bd2fcab2dd2e4941554a5c9425ec6d1f5dbbc4cd1b9b92b6257346e9e236a7173334965e28ad355ccf9ae5ccce3ef3) (k 8 22 0xabc5cef4dd2f48d1b594cb0ababc6d244973ae2e97a4677a265857950636b12264952f5bd654dd21779e68daec7784b87714d22a5304bd5f9ae28d8e081594694293649922bf35cc32dcb2ae4950f28d946639165baf4cb0eea7a854e294b7254c1448b1a5c7f28cc692e51c6c28d429db4c3be6ad2a6eb2b1aa2a4a4a94a8b24ac1276136bf35d2650a26e558814f2fb18a1c39a645bbd2b0bd4edde6bc6d230677797eeb3cd773312529d19ad96f28cd331d47a78b163575ac9532b6acaa74128669a274f4968a1a74f51d592cb45b492553c43d0477de5591123b869c5ee62dd7e286699569f39ab941495354ed43594b497f4bd43b2d149caf240ad289ae663d3c77d4e663bd4f938bd1a71717a8b9c48ba66caa8a92cde971f))
(br 139
(br 138 (k 7 14 0x4ecee3297e4dd2525075d266697a87614b52724e2e43ae76b151e5a4ec679a72347e921ae75ac50246d64cb932b582bd3b31b5a2bd1ec32fccf34d623c86b9e7592ca3aa93695c8d71633b49d6524eaba87612e58335) (br 103 (k 6 10 0x266b908b275735913346c8b9da9ea525c8dabcac9399a95ba68e54e6f22be8e4d667271414e9168da6a9395ed7) (br 143 (k 6 11 0xa4b4c5eb1c4e543a0a325064aa4d2c505a67598e50525526975d1415f4bd4d5599cd5c6997231dd66ba272d0b6d06729aa9275b02282a4ce5359d92d2f62733) (k 8 17 0x96acb4f0af25d867724ebf25b19282409325e8b92cca1304bd1e6729aea7b28992f71a1725ad045ad35353088cd94675574b549b1a4e9daca38cd472d34ea282bbbad6d25b1349cff3306991655ccd4a5b899294a75a9828904ed2d6badc52932a093695ae4b514a4ca4ebf282c199a744ee967594b574bd285493faae4d519969134b896b0cb92fcc12f535939432fc9a9fd278d8aeced572849dce46b94d5a8ca3a94daa92b492f5194b44acf335d6a4a9725293b55dcb4117a35ceb4ed276f56a4eca13689da44d7d28b996cd6661fd573049711b1b1ca3974a604b9ae93b2f68258d7709d52db543a4889d04b996a6a8ccceca2c74b25c9ac9c49e92aba76969425ecceb6b1))))
(br 121 (br 107 (k 7 16 0x2ccbf2e4528ba54453264a7496ca4552513292d975a49519597422dc9b235614672a5971249565beac41fd4b32d625c8b1275155a94e408de4584ecb52f4cd64899250d2a2972995b936a890216665982852c458c949546d04524cb24e66538a32bd9f4d17e488af454a733d724ed155a98335) (k 8 21 0x8cccc53e665cadd132ca5a97e5ea8e4ce6a282b1234a52f565176abd1c438b54974a8dcd55e4889ca569aabeb22bd474dc69a66b727c872467609aa9c8723cb727cee17b46ada874f5cc6996ebf4ad722329aafc504994968e7f4dc6091a8723c3f9a646a32a71a646a7dd611aa1abcb789c7c2af1f51d33a793550c8fa2a60b4c69ae49ba287727d574de7628eaf89cbc22ca7496cabe93ba697a9a93bb691bb19572ae6990a51d169e29d4f4e6b214aa091a58b4c469a69ac6c8b08b52a8258aed720d38f9dd3b32cb34ac29e9eb1a6b1b578d34bcb92bd36cf)) (br 117 (k 8 21 0x55d2b2dc9b933959159388d5a453d623d91a2c499234de4f96c5d9827121d378fcd449cef5894e8f976bd0b8cd63f6514f34d431ae5da733b8f94f574c395d648aa564564f53162939152c5371632746c3890e9bc7e6a47eca47eb34726614735d3358cee4f4d0d32ed431323892b50d0e9bcd63e35d37087b98ef35615de12b8fcd6374144c3b9972969e448a12f5624e8274a71fd2d5b98263b5c53986639574799896b5cc727d762d4952648127496ac62a162a320cab29c53aec27d62c134ca0b1c53af63f23) (br 137 (k 7 15 0x49d1b05165e90bbcb75b68ebb5449797628a96a732f588b716f3b5292f5e8a3bbc2de5ed74dcc7b2ccc28aa9a36a8a6e4be72a3dc5625154f4e456e8aa7ceeb25ec7c9b98e1435ddecd32731b53e3e2731f31e661764fa731f18e6bccc77a868dd1e5f4102ecd35968aaadc52d979454b53b51c8dacc542f52d9397631d6f17757282d34b63e24a77ac62b23) (k 8 19 0x12da9b5d33125575394857654e9669a673b14d5aea29999e8f97a276b1224ab8c1ac6929dccc9697acf077a495e96ad71547e6b270619225cac5411428127650a3ea52f5763f8b953d3b30da64b85ea77334564f2f0a3a2a4fb0c96b5d4619d3b146534fed722c91998a699f492153b4b4a3af64e47c9f69c8c4cd47978d34bcaba668f90eef045a4251aece552b3c17e5e99e8e48976af9d8cb5dd574dd2d24a3bd1958cec58d4c58a5a9dd1c3bc8d58cbc4ce7615f3b48dde3fa8e32d2d4ed55a8d041463f9f562468b14c982146774acbf5c88d2652228e67aca772bc3890e9bc7d4a4cc892931547f2a51ca733c53c551fc597d2676722eda146459833326458ad5259dcd5ae14fa3a669dcbc13531aa3192347f589764be2ad76191f19e2a7611e56b5a62a8f96b16252c96a3352764f1b))))))
(k 7 15 0x15e45a4f2911693c7c8ec542dc8ba4eaf94917499294e91a4a458abd312368e16f294c48d4763e24e8f8ba3aad48d4762ac122a58ae44564e25a97ac51d9f9274b55716246c551d28ea796e93ca55e1133f53c448afa7927572bec3a6f278fb2c23a56a6290962af32e3ebd0fe51d3f246239569b90e528b5296af1f5b92e28e379fc8750ca9173bd8deabadd5e173a3aaeaf25e5ebb))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x10000000001006000010000000000000000000000, 0x4104101d6519400400000000000000000000000) :=
(br 133 (k 7 14 0x28d1b23695a4c2665e8d8eb60c7c8dc0ccb18675d248fa5647d52ac9722a8cd30dcaba92f2dd1b2b54a44d2b2d1cabacf45d65e2e8a299b2fa68eb8d872a8a96c5ccf5356e5543369a2ead5965244694ab929a5e549aa88a5368a65a255b2118219f5746cee2e72f46cc15252630d8150ceb49d139692744d9715) (br 134 (br 139 (k 7 13 0x9b234f72ed433bca19df25139778fe22539469a71b236a6a86b68a6ad4954552577943535654bd3646a6434ccf2e48d1643d9c834ce45919a9914ab972979524891a6c326cb944d062771b3ac89abdae23c9515e8fa245919b4956576b703499b89448a2b2a34a5b89b08b20d720d6f453bc1699a891f459bc9892369214f225a95851b4533672c1) (k 8 18 0x15757dae4b87d244a52e5ee2648f32d9e8d05c95f1f0bf8fb5d5f55d378d8d7899f6758b97badc9ba66132ac972f7959c681a269b05cbdceb5b8b78d982d3060ad5651945ca96364e5438f989265395264a49642ef0c3a7a8a898c3272cb3051a0996ba724f94a58cb920ef6f738d034ad134d8519c65ee66f70a52565a92bec5794a5c99a30ce3a7c6ca3a9a51e364b93999977135b889ae549566861868995eb728c61b05a638d331767b88669a36932f2acd948d96e609a73b1ee8d98269c7ca7ab34977cbc67a9a1de69c954346c7b0d73bc9f9d8c655b043b95eb7664aea9a92a2b494496d244b6d25992c83acc65591f9d99f49664d21df612da66a243ae8ab69237919b9928675c4d32624990d3819f635e37252ba529cb4d5c84cadccb4bc77d86b323)) (k 8 20 0x272958af2c9ca60893a8a22b0b39172e51cb2b6684796ecd294b95dc948d9a72124e47e5e9b86bcbec6a2ab249e2e56d67112b9972acd5492d2492d0c44ae71f9dc54495554eea2a3a66106729aeb7264ad30433ca52e50661a8e9599a51dca56a266bc962e55d132272549e3e1ae72883394d79295b17908d72ac6ba277133c2e5211b56992927ab9734f4ada1cec5b95a1fd83178abeceb12f46e3ea18b915545296262ecad19a89c7c264c32e4a97288f34c61b057647dae17ee31af1f56c5c11f1b7bab689cecc494a4d8b95e4892a6a269c8e4a172acd95955d445154e524e89a3e91c967a47d1350c1b5ad11456b957234d276168a52c967218556d754d1ae9395a136afa3c7192ead8b91f97c94cb24a27269cbe3e89d142a54665ad64303)))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x10000000001006000000400000000000000000000, 0x4104101d6519400410000000000000000000000) :=
(br 133 (k 8 17 0x394b1aaa72d3425c895faaa549a26397272c5c27d7272b3c77a6e63a3e678f749c4db1d1f18c5db3e5ea319e4ac91a3e95a270d15581a8e8fa573115ba39cb2d97a6430d22133032a4b9524b2d566230caacc4ce53d4304899a9d19e6299d561247e422e65a1d633c35214268e33493b0dca20696c5c8728d771b21290a629692d1357921a8912d436ae8dac34723e96aec54a12e58b8c1b2b1f1dc85439311dc98d5454b948fa5abb678aaa1b4758d3114e56d174c68f2d09d8691f2156184b9532b728aae8972fcc719a3092ea796872cb5722652b4c543ac8812e45d65aca9caae972610d147c9365a491224e6134430ae446d83aaa8aa6a2642ad) (br 139 (br 86 (k 5 8 0x1325ca9d33172e3172bb09981c4c90ab62fcb989846c7d4735d7671a6689) (br 91 (k 8 16 0x2bdca38d065dcc44e6f6afb2e97949556871f11b41bbc67a3e23697ccc8d916cf2bd1f6b91f274cf35e720ee5fc7c4cb3ca77289db4d1b41863b95c612b092746991f525571fceb3b95e8924aa6a05770d1ae4e48b4253f2d5062bd592052d23ea3c257671c4ca3ab66b869b3ca9419ca2bf3939469a0e3e25cc7275c6fb2769385b47c4b5a73941842af244a0ec64b68e5793147c9516ca74b4af5d91f214af4e52d485caf7) (k 8 14 0x44c69a865cc7cc2aaa7285fc7caf55cfe55d370d28eb2a3f2d2c64685faa5caaa9ae4da7247ce335ebe778a2d8c84cad55394d724f391ca95a864d9df0d2c66b95272cb53235c728ef4cc34af9a693ce4b1a72959cb094850b2f1f6868ab2cdee3d8ef71a3e478b931cf744d0da391f38cf723e6799ca1af64da3e721def721acf38d5b958cf20677c7dae5dc9427743525c65d8ef2ed39262e599a8e524af9582edc699d0c1fc71235c75f17671bbc679065db4e1a0914e4e55f9a266972e32ed4781893accaf33498aedef1b))) (br 145 (k 7 14 0x24b1f12f8fa6667bbc2dd1234ab24cb8c4dd0d4865e132549a71f1a6cf9291f496730328e1769994f595252e6a2d74bcef86c6c92a4298a3ef7146496068fbec7da4e47cf73eceb9791f33ca1b8cf73ad6e2a2699731f1cb4328696a8b2b9ca37090b7275434be1a4e49d8495a7191f11f44ab30d2b57713) (br 151 (k 8 19 0xb18bb969a6ef13669896b34ad15286abf453ae3e0d386c7e729b8d39885554ba299a2ec9f75a631f9285197156c7c56d1d3390c0d2b49c38c71c9e629ca42176b7234d33bca398699b5d634c61b1b0bb92a6257c5c98e4eee34317266b4c7293eb70995a96e48bbcbb86a4e16f0d8dbdc34cd138ccf33469abcc386a4e8fbec5d91f2ee4a9c94d4ee624e48327cd724c5b932a1a7477d1ce316e5caee1a4cdf71313a585a9b28d350cb7149b8a778f0652fd31aea1a968c2e3486a8f655d512712ba86a5a9d8f95d4365614eabc7d7529e2dd8755ca78f9df6551c77ccc77a674d8d91f4ad4716ebb8992d9384ac959ca9ce163e8dd74ceac745536a309) (k 7 16 0x2fccf3dd514e52d24a99c841aecf1aef78da667185dc6d25779d634c69a8c9917e17e991768b34636bfadcaa9cab2d0c908b91a499a2a962dcadd0e73258f85dc952146cbf35d37818eb1ef2595c3486a620d77ba6e77c34ad92a563ddc699a4e8fbec12222672a1a4a49c7ce32ee1a7dc4c93850ce26991a4cc7d2d44d279c8224b7ea54f2fe731f49d6e2eca7b3c5dbbc2ed6e43b0f1f1558fc9e3709)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 0 238 (0x10000000001006000000000000000000000000000, 0x4104101d6519400410400000000000000000000) :=
(br 70
(br 133 (k 7 12 0x293650bbb2d3495a92e523e95d142e52b4285cb068a7292b0d23e959472eeca2dcc14acf4ad0a9334b96567a86830adccb5368a72c841a5b99ea1a15aa3c0c9347c668adaea1a9513ea395a45b288fa072f534cba2cc4549722e8832749b27ce5608c331cc12e45cab484a4f494285c93b2f3b8ef2366095b174991330c4c8c72733d9715) (br 139 (br 138 (k 7 12 0x52449d45a38b9569ca31daf2518e93b029fd5c6b9ca4895b431121ae896092a4c9225cd85564412249b5cc344c68e4dae2579ca5d922f726251c5939491ab8b9161c6b06863bc98a1b4347e5e3bc72cc45cc363709) (k 8 18 0x49c954338ccf0af3364b1f1ca2a92a4be8a1652249d5c8c727536832bc16e891a59a5488f5caec93a76a2cac54b964af744cae9ca2a92a4be8a304d70a960aec42ab454b12a4934a49845d9ae72a7423d5f50cd346d762e54556a264b0323e25672b34a7a4eb91ca68d15ee8988f93ab951607390cf1c68d9ee5baed3951cad92adaae925535572df2f1849cbecf7a29cb21033d534d4e51e4c9824292a535393068a15331585ca15d6097242d944ca7257583453949a2ba2a90aa2b04c22ca95d75751548fa5745448c1262a6b94552153b090bb394995241f532a4de45782de8adeabaa1abd760afa2a12bb20d6555a258229b45665251255a68e5d94da2abb65159a2acaae934304b72a9451b64ab2a25722dc8b14d4bd1b6b97648d959509934d6e61976e528e2e4af4edee51e369cc953b0d)) (br 145 (k 8 17 0x536ca728a9184b9a291f23ed313f8fe247ba6cc48922c8eb35cd154823ee260a7cbb35cad5cd464a276b95167290c0c19f375251fab89de24c349d516585cd153b9286bceccfa18b91836328697d64a1a373b514a1a5f277b9d71524a31caf156b89fe2a4ec4ca1a26ae898a93654a95d5845484aa8a56ea2a90a46c5494d5b5895753b316a54972897912a8aa5392c298b068a16f1350ca1d251b8ac241c4854561222a2a90a38d1fa2c2582bc9811a431a76ae9095b445b28af4ed1fa287d5264ac1165121c4e5ac9222252a11272c5477b8c396b29d4c85659e53b5c8347c914ac60d1467875a3d1b5da3f250ee2170a44937155c95150cb733da30d) (br 157 (k 8 18 0x2bc50d731f48954b5c9b2449518e990896b93693b0450d1b30576495aeb904951234a929cb0491022a249d9290ab2a2ab917648b45ee2653922ab93463629e68c7d2b758b977c342e49d92a56b2aa271a662dd895452732cb18a9b89ca569af2519e6ba4f438a8b92463efb0898a92627cd71255caed594ad3986c4c1af658d9ca35d13928679c61aeb9b2c95138685da7256c954590c0c58d1b244bb10ab0ce6ca11b5dac695cf5b51318fa369ed950d4a897a36bb25e75a37635c62a2731f4ad61a288fc6dcb09) (k 8 14 0x145334eb28a47e4aaec853d4e4954c435deea2a062e642958b935e3e77c34728d74c4b986a7290c6c1772581a721731f2ece334492a761b131499e867c7ca4c9d134347799e8da2635e3e3061a85b293d674aa304609c56319a60b52a4a7b6518d4e59a60ae2b1dd50d4a85dc4cc79831fa285b9871b49dcb092362c6b926cb899e8da86d7515277b9d6132c12e6262748533c46d57546beb899e9321aa1a636509d899ee8dabc4498f59e7b1f8495b15)))))
(br 52
(br 76 (br 133 (k 7 16 0x2128aa1a66b2c8aa5672b0472aab1b10965a36cf12f305619e8b51949d388955166296a1a3095d515554352b448934b4d14c45a9ca711274b531aca36bae262b95054ad4950e254983099eada72a8a1365a868c21caa92d62a2e5125d182173471829f24460952e59695509fc2897cf49d3345d72aba27cca4a9c44f4e55a93a4a9644fa261216a4aa0c5aa449f12a68d566213e32cc73452272aa62b65) (br 139 (k 7 13 0x21286974a2a1a92df451d554e4d7928d7245133de62395611653184a1b650b986a5a4352dc6a12989843961aaea5a9884299c7596ad7244e5b28b52a45a206899ef2557531bea745b438ad495aaa8a44c216fa6b48a2e89b4ad54425135b465d6e144dd6e4dd1565868b9624712d45aa0d2b1664a890835485d2c250eae8dd1c9db02aba3e55d1ba3df7122e45d1c4a97292315) (k 8 16 0x1ca2253d8fa62968548daaea453923ea1b9637091094c4631ae4eaa4d38dc0c8f9c71325632a4aa285aaab1b28b254ad12b2848bbcc21ca7dadc714ec34b18cb4f8a9729271966898ea926d23152069c9ee95a4e8d85ab6ac2985ba8a9428cd4acf55d11b9eabae5516129291f61465495451951757dc4845194cd0e865254e289594778fe4d984c4aca38a869d86858e7e2a4d1488afa3ae272bdcb1c4c44d1b394f75b8f744e864d8c377c362b2f24e5c986759433ad4f0e2e0912b6c7d2b4c6122753d38e268d8c729ccf226a191f6b9064f9cab75b49b1128aa26ef8689e93aa9262d327a9bc9e0723))) (br 146 (k 6 19 0x434103939d79526e92e08e23e97d98917d4903cc97d657129d13acd3442d56e6591e891152a93db4b041964d27438cf6068aa2632df6a9) (br 101 (k 6 16 0x9e8c2b5514e518538aea0a972906394954f9c41c4895a92a66dd46bb067aae89d067b070b50d1b38aea60cf44d226aaa2c24a4913210853053a3089b0d) (br 141 (k 7 11 0x395154352116a6693a455834909a9ea4296ea45a99a60e648a886983151349da4e2409729d6e42cf56a2dc95a153a2749360c2425d6a2dd3a4f4cd608952ea2419471214c19e89a3947d4e8e344cf710a411c62aa9) (k 8 21 0x2167a45cd333cab8aaa489254cd0719a3154f4615a99a4484d4f515548e5485155952d1368510d6b93f9d2fa22e2497a16c488b6b5d53a042a549729e12909097ba1ab5334454e298a92a91ca6b97622a7686b722e89a164f5555161227b59615316e4d1225992a485d262a4bca95265a4bd496a44eda61a21b3b15269a4f1742c429caa2aaa5261a96855937092a62b2fc991527d5535cbbce82a4ba14ab2a49a31522a391848a96a9d22712424fb08584c4c429cb0b159394bb8ba764ee5f15292b4c36fe42c9eabaaac2484a2685c54b2a072dba9273dc84a5a5261a8acbc18d6597c2ed635c9b30d1342c2eeca2289b2a4bb092ca4ee2a72cc4a3aaa959cb0d10a68a9272cb686c1)))))
(br 46
(br 76 (br 133 (k 7 15 0x2e4f70914ad72668fa850d44509354d149eb943ea545c4812a50a1a8a2aa4ca4a9511233d5949eb3a2452baa9c48dea436ae56a5445bcf46172c2423e26926a95aaaa16aa9a28f724c614acc44893e2e4a3ade8aca85ca16aa1a8893292a0e46158dcb0d07d23691428b52cca32b54346d8155d262449f394ad9692713c7f113a2a12c71cab73dc7be0d9715) (k 8 18 0x3eceb40d394c489c252b46c2e569184e5848e52ce1b170d792a72988929ca7f16e32a4aa2935510e2779861a45d39495f633a1ca622189a1c4d7652cba1544618490d425034fc7c0e597c25038fa473d0848faa28ca4ac363e434fb92a7a891233f92f48c931346b1064fb04618485561298aa27f16e4fb461a1f5092b513151433062a49d4f08a4fc7c4abbc93c8c3b92650e3f1784a5e514514b9569cb2513197a7d391318b93f0981872abcab272959cac13461ae32128d8ef2de1a244c13962a0b90ce72b347d92c5d312631b0d74c64aca8b7a28ca50cb75448f72c3442a8a5ac2431d2231dcb1519896a730324a66ada98c5c5ca8a989513bcb7669af0d16aa2c251522860c55031123fc353ef7)) (k 8 19 0x2d41dd825a95a4890b155944d4f455103a2aaa42a423ee4a42cfb3952d4967a5b47296ab4a9331496caa8945122f71825996e69bee2aa909a60ada591033dc9b3ae4a8a83dcee49a3eb4d15651944d8fa47d6b2a68b15609a26695a26ca32b4d14aa2454841aa9ca2dc931465493e4d9264353d5543d388932cb062a4f5a9a889b0ca959caa91249a2fcb289a2cb050a1af15214c20e247c931155315286aaa365b9542a68a24e2a1e995122ecc7455220faa326c1cc9b1465e9f4a83b9c449cc460d24a68e324cbb9d95f536173d33a9eb53515a8612d59b09))
(br 40
(br 76 (br 166 (k 6 14 0x66a2448ad5955d545554e52aa15f2735dcb3d1992a55d5a861a2cc454626a79ef3928aba9cb2d1395456a1ef092450a72c342f2f78baa28da2686a7b25) (br 190 (k 7 13 0x5554530aba86d214a95c517aa8fb2773d72abaa2c244f51f5c676a2a620e2449731f3bd611973184a2655d6150c99b05177dc545c84ec551f7da7a8d93d8985ca75754f607251092449a428fa54595113553959a225154a915546b30d) (br 202 (k 8 16 0x8aa5a86891c4d0d24696a2a86c2d6e42d03434d155547572b48aa1a27a95a3f0922672cb50d4c61622693d5e762628fd5515436fe4252dbab2c86a124548f9df092ab318587295a4530e771b2ea1f6849a31f53d1396884a546ba26b59eaaa4f49ea55555166247d31394938ad89a6e98c2c8fa62f78a955564cd2561b2f11f27b238193d38e265d53d8aa1b2511347cfb8aa8ab6831604d19eaaa275159891b27a95514e5968894561a44d1b137034364a2d) (k 8 15 0x13dc7ecd5927aacd1ca29ca92a7a2a4e58aee48aa1286b3c84a1a27ce58acec4b5253353a28acd56531bc92a2f2b6a7ecd254c2448833962b171a2a395a2698222531435154a8a3ae3153282567ab0aab094e52d435ca274a8c34e55d55d1224f95aaec556a2d51539465605311f64a4c51b17298c34aec251524a8aee484b3c1df553961a96a62184894f64a27d553962b3b2aa98a5aae8ca18489929555756a728e58ac5c2e6aa728b99eaba96a2a9895b0b2291524a9f16a7b9ca8d9318a8b584a1b2f12a5a9ca2b62a4e91561c5c15acb4b62a4a9094b50d7296b0b0b9c28ca4aaaa72a7aaea5a2a2cd9292598892a7ce58a9142bad)))) (k 8 17 0x1252b4d130456c553d0b53954513675a62a2c952d81917899137d8eb4c54528a98cb6163dd0b245458aaa4217154b55232aa91cd6429a9d4353d5aa2a2d64a2450a4a84f9ae5bad4850e44d4f52d49515569821c48534496a2aad306b2590714956a6899a19b254e90b33545494fb5692a8a8b5344cd08740c493349dc4a929586a242eaa6cf4394550a214da2365f6eaa6cf438a93155a8a68a928ce2b5448a6a2a852d5221142d4a8cb4bc7284d9af554bc35ce22cb951542df42152f2d515be8d42d11424d6a2dca7729553950b4d4e8951244a96a856685aaaa115958ad242d67aaab1a214350b4651c89a6357d115558a9c5452fa5aaaaa289a30ea58309))
(br 34
(br 76 (br 133 (k 7 14 0xa329cb7206a2ae42d65e8da86335968b8eb44d0917c7d16e6096acd339434bccb0fa672cd1c46c759723ea8b314550d41d545c885435154b65e4b69a1131f21503608cd65a7c4f55597ac260a86a6a1a96cac2dcc718eb52e6121726096ecd868608e2cd96b94b2aaa4a8cba283094e4eb365aad) (br 139 (k 7 16 0x1250729af254be06a1c7c81881c9cb73bd7266b8d331c699c4c92a564189d72bdc5949d5c89d44d9b391264e99e999ee4ce272d0b923e89aaa5a554894a8ca19e7191f448814ed556aa292b72c245f9ae47d5e53925555653968650eda38866acacf3dca738c2fe125ca6266a74952125ca256e19c8919ed720ddf0d2125c9d624e41d5c68907431652546e8e425cb15) (k 8 17 0x28644e5b03394f74e5274ac81c6c35d6351e7aac86bac6a3a573d4b50a3dc894a8275676b93ea3a573d5aa8a72c24152516aa72c7e067bc944f95e7289ed1c98b1ab1a7ce584c54a2a62899094c489b5cb93356e19ebed1d552b2e54ae8616acd77c343dc50eab1f4c52d1cb1b849094c5258191f38e261ee5f99f4311f679d64bdc67badcdaacaaaa4aef868eb2fe7db1a9f2367da1b5521a84b962b3b07f4e492b4d2724e69cc60630b1f53d432872b1f695d844acc61213184c7c93b8e2651caf3ad1327ca3ac7093962a5343368e418cf44d1f225ae72adc67a5672d0cacbbe1b23))) (k 8 15 0x90a4a42e2e8a9ee7daa46095aac9648915a10f0342d5216e5512b455b51313113548b244d12689824a9f423e8b8b551642a981a2a40dee1f71545d03aca1a1c4c1535252b4b24351544b5c3064aa296a4b52185a2a86bac19428cee81996b53884bceb35e7aa8ad47da68bf32c65ad50a2d42a49728d6a329c4494488a90bb16252a2dc8917e41b94550759dd6e4f9524a9465992f21d9e65a153a2d4aa872268c2851af1510bafb2a50e2e9da544bd651369238d65830904c58238a548501c9c4859eaa286ad4e58495acd))
(br 28
(br 166 (k 8 17 0x124b53ed0b434555ae136b72fcbb728aa32c9321435d136590a715256a394bb154b56687289aa2b2c8523ca3488852ec654c5830913d5261290a4a3952598872cc525bcaa44256a32835d6a32b05655148f2de1a3364a56a242070a2e6ca66a8a728b0ada2461671c4c489af433ec4f9ae35f0a54cf449cef85a2f5527a6ba7265227451f649cd74be7ae5849174f51b44e4a0d784af3651f689c9555988bc913452442e4915a85a2449a424914e8fa0b5ca32a4a98eb61a99) (br 178 (br 76 (k 8 18 0x35d632cae4cd10b44eb215b0b44d72652db451721eeb9368b90a59a45cfb56b9410254d1d6335c354ee7aae8ef47d3d1970baaa8a13e489b4a9204619ae3995e59199614b2b94284e99a5c90b1f3ec38d5485a5f3d585cb090b989a6e182b9173957d93b7b937276f7488b1de5695668a2e39d09f448e55cd54aaa8672d8613150890d4713946584922a2897a3685395725e4b9346b21b4579c57911b3ba9e4d9128566c34a39473689a568c728cb716e97d1c29e5e42d829f2b486b5cca0b9344d797982653368aaacc444cda40a067b8e2869a21c66355536c0d1513e6bbdc81a2a89b450d5c8f73450d3372a4357913e569ae86da66325) (k 6 12 0x32aa44c5531513154cb45690a494348aa1b49182249ca1ae4f9228533449a484da744f9ae8509b5b9465db946510a72b34e309182275451b62a2495a890c110aaaa7a27dca7152612b51522c99b25)) (k 8 17 0x72b04712b466a63250e2276911529f3680a2690b569590fb094e43ea7e66cb50d7285ca1a98c54ca5450d3956d5d4acc555d5a86d2b4611355109b3295ab91f4baaab3192a6410a5ac2432a2a89112a9608c13ed035183886a9d304892a56e4555a425314851343596485692244e95260c24f7092a4c36360aaa2b04819eea99291509f51ce58aa5a86a621cb09435154c56e3455551d5cad22a86ac226f15434569cb2d4c6164252d4c71242d0d4c6fe26e8fc55454b531ba8f75850d9db2c44d09a293d4fd6a7291347c8f0b7899de9bc2c8fa8e72bde2aaa89d3341695933626b555416aaae58689f20c91634ad5155598cbc89aba9f89120cad8a816c352d4553f72aaa4552d42c6c7b84d9532381a36224934f49d40e2686c953395)))
(br 22
(br 76 (k 8 20 0x5aa8a4a9cb092129ba6292c0c4ec4cb19ca33df67bc545c92b40d134d92577c344962a89a0686a7c7da064ea2ac325a9c9ee5a9ca95a4e8d92d04d5499545274b527ee58488fc0cf7929475c4e528e44ec6b89cb098a89b50c0d43aef1c61b2f0cf254e547c4d9a7254c60650c8fa76a2bde2a2a23093a8a8dc4d25693cfe124553d274e38984d1de8a9c7133461b2315d554cd1b545254c12b4e54e52d0e20ec950db28779954539486ad4c22d47116a38c3465495121c41d3941361292ad4a94e8979ca569c47daa62b170fa13a591b4895a8ca5452a2a2b53949586832b95552567a23660a3f65152b50adb2b2abca56622cb4704a9f4ac5c952e51f4cd0cd9e84a952765a0e32f071544a997a3660b022272f4ceae9311317c9b1f552a88e244f2acb152a8ae272cb62b0b) (k 7 15 0xa91244e9521215aa8d134d146449a2668a33452a7122a4552dacad2194b293b24e2a95514b58483e8e298c55453955224c4d40d3d0faa2c5512c1072a7545194c12d61224af22753da4865484b55489544b2c12672cc4b55489d554954f69244854c2e2aad15a248aa3044ea8ccb2b51325))
(br 16
(br 166 (k 6 10 0x4ea14ad0aa4913a1973d4c56a60c243eada49692bcaa466aeaa29ca153610a95a92345dca712da389caaeae612514cd2e53d46d13928d14255d2d6621094296a3e93aa8eb61a99) (br 76 (k 8 20 0x5cbed1330ab688aaba4d1f449186c23131557545d48e50354ead4e25cc242748539551aaabb3912a1c62b3122a22aa9624fa3457298c945ab0a928ef1c62a48ea25b471544c30d15d0d572c0ab27292aa299a27ab91cb61848baad555514d10c29598865585450d4e586a4a1a23087a91048c550d6890265554689b4ad3340d75b96657c25794e5154e95ae506d0c4811851973d67b961235cb998ad466c9498a728aa1a953885cc250d4945c99a9c89d0b24e86ab51961286a4a710082d46538972b0c25312b24ac343961339b6885255452743ee8b1509a728b239426ad4e309495523351551438a72bac26a365) (k 7 16 0x10a4a95ab291543496a1b65ac964496068ba168a8e528b15496caa9035c82268e2855d6ca27a8aa1692085556ca714c4594e22490a1c75b3d5a99a5b48aa141a89b335ca09b388b2a4a86b71ca51b2d1b4296b6522a17e3b936852d6cb9d6253a28a8aada594c5495958309)))
(br 10
(br 76 (br 190 (k 7 16 0x3089acd1ae4f9cab91f435aaced59586acaba93b9eaba276aa2168a2d4cd2149d72c2454acaae92a86aaaa2cc456872984892b4355ca8a224fa9ec94849f67b854c24fb4887d214250fa5a964494f842ae4a9275cb15) (br 166 (k 6 12 0x1f4cd5d54539435f0a4fa72aaa8a2726bc4d434f56a3ec97cf5cb0902c9c732ae9522e4ad5e6caa2aab3122e9ea3689c942d41d13418572b6a15251f4654c75b0d) (br 214 (k 8 14 0x46d6149486a4a8ab0c989ee8d89d215754b4e584931424ad8a8651f41e8523e8c232a761b2f25ab684ac267aaaa1a2e5098aa6224f574550d4c6feba8914c4ad8dac30b20684a1a305394953e38d1561872c2531494a3a12aa9ca56c543883b0d978489c45687484aa416ae52b491388912b43a42552b68cc2d4ad494e22543a54ada7b1314954e71a2ac38b85ab342a49d8a90a5aa444552d5d65e4b6c21959660a7c47e128aa1ae522a66ab61765) (br 178 (k 8 15 0x8da72a8a4b03454cb8e5c0a7f0913a9e9c7131ae72c345456d659822e53192a729f14e9e9c68ab0ca8a4e9ca268d871274b5514852d69fb96122630335e4a4257124555394ad8aa1b2f12581a3e4b6263de2a554913961225ee5868e320686b3c92a2484a1a9d4f8e3455873b1370e8b9389095491f44c6b92272c244acc47d95b154950d198d72b53930466c94f640d3338d1561c5c49d13488ad5c99aa292a47d4372865ac29f5544e96a9109d389755cac2e5848569971325b431d6a2cde2a0ca8da448a92aad27d559884fb34b93961b0b) (k 7 16 0x9daaa6b9ca48d1522b0d1154353eaa9cb0b5b8d16055551d5cad226a2891d861222aa2aab0b98913425313de5a3dd1f9d91586b2c86a124b50d555312b4e58590d9dc6ca8aba2273d676ea3290a9f9caa293d5449d514e59685a95a329a33d2754598832d3e9ba630b13ef72628fa44ad3962aaa8b5554e52751586cbc1f4adba88966a7b25))))) (k 8 17 0x335252153d2b456c544d15416a8db072ab2889ad465a6855388551f5458aa7a16a32aaa711264227e4a2555a891155a82aad5124a922524fb569a259115134b21672b59125a6aca394854b53aa88759367bc95122445bbeceb44d0b8aaa427d494284f9c4852274d9e915548651251232c8aaa52210f3d4a896adca31ca5ab2c3886a16acb196539363badca3728ab4d1ae9593e7287a27caa308199046114a153a5349d0554e9865aa159a1773b45c6bb12bfaea2caaa27614a74874f89d5d9962ee379513a6b9774d043a7c4e89a618cabb38d958309))
(br 166
(k 8 20 0x988aabca1ab513abcc9492d9492b1ab2b0485ab442924328aa4d4f442886a267bb2aaaa7ad716e42d2365946e51553a48a8a1c44fd1365946416b449e161c4bb97a273d27a86d456b091caaa90392a921a8fa4292f44d494c5214967ad0898a8a729495ac252d496ca1cb312173d496f227b09a8881ada84a144c61292b953aa921295a429295a083094e85aa4aa2b048f2dcaa49521434ca8917266b2a1a979baa8a72825042e27852c90254a14b2cf45c8d49e99a4e86b952cb75286918e32a50b8992727cd79ead449d1b85885c4cef8bd5489d147d885c9cd711f2f9eb96125d420659654e3990d726aa440ce25cd7427a6b93e4eaa5ad84af365179328c34510355988cf2ca4ace57bc5d3d22e61c6c38cd781c4e4a13b0913a42a44c109d2e47d2452b42aaa07b09244190c44d1956a928b92446572eb61a99)
(br 202 (k 8 18 0xa9254cd23e8ba5a8aa1a45531436fac107591e5dcbe127da0686a8c2cb092ca4aa24493b81c6cb092a4492d89ec25214544561254c4cf742b12149b2c26eab722aad12f48d2b84a2696a4286b2c27a85574328b5ba90b6513ae5849855253d8aa429689dc262635ccd225ee1095e4e3656261b1b13d45565548b244c9498a1a8a891c4d0d40c77a2699a468aa5a86c2eae45503569515b582614ef555614cd234c4f7216a7a632d4543692aaac35131ca969ee8aa1b3b8d88fc2d1b44ce52c251d6335e7a72c25551aea3a8aaacc489a3e98c547292a0ec365e06a86ae4193364a182fb16a7290a4ec244ea2ac0cc440eea9ec948ac36fa99) (br 214 (br 76 (k 8 17 0x3ad090e586a2a98a4acf11faaaea72aba06197ed4cd1f4953961a92a6224e913962a455864c525455034353f3b13a8d9ca172ac92266b0a4d1847d254e586aba215811f64a9886d394918ac5c89a364e491396124960626cef86872c25034344e43472c26be40d0d678cb4e42d57266c953e2750d38d1561835d6a429cb09212aacc52524e989434c613150e2215250ec365e2d52524a5a92a7139498f042546512ce201212a910aaa96a2e53192a1286865212952d45a95ae5388b52545a92a1d00875c5531e088a9ef31245095490d196da330b5194b93889d194952b4b50e931425522b6da7b1ca5a81d929c68ab0e2e2e49ea2691334e52544f533aa9554f9222aa60a8f3d5a9170cd389731f72c2489a36969f693a6f152da32a2a7292b0d13e56aaa8acc61765) (k 7 15 0x7161515254e522b7502aa762a4552a72b0432d2f304cd244b58490943692188cd34492244e5212bc9231554a1498ab43ea63251754e89201ec24594e9c4d14a8da0e59eaaab6b3b095d56a3280753a249225ac240c59d1ca71526125d65aa9428368591256b0909272b343293a7296a1960898ab30b40c89569313364b65)) (br 76 (br 178 (br 133 (k 7 12 0x24e89a44a3ae2b1ae4cd5143367a8fa86e507166a544f561a394346d33aa897ea5612e52218265555451822c8e2952d53e4f51b35224cbd43085d8ae575585cb091712de2644d5b659828d92da18b93ad459bc54194e5ac8611242489a85668cd4ac34498ee969962a4b95e55a6e517a393e2a4b9426ab31) (br 139 (k 7 16 0x2f58c6996e9d4dc9c9ae729c498a728af04928e518ce2408711f8319c44e01212a924a47d132aab0c253712b3116a3457298c950d0e8849c67bad4653952d2127dc550d19b25388f727515262a1a2672c2498a272d49552155849a339b68cc328b32fcb938898a4a8699ab92fc9ca4ab52ccad0e93145509275524e4adb69ec434e54954e71a2ac3) (k 8 17 0x32cc11135ca1a66c9489a4a68ce45695b3bd379c8cd9292c92a049c9bc5861286889a1ab992a2a2630944c4a9cb0d4577247cf735cef22a8da06869134550d3791340d0d15b5913bae29cd733e9fbdcefa39394fee796455094359e332068a98123e1289a1a40d134351522709b89ec4954e9e9c68ab0c46e068985a9ca7127aae91b4e561728ca9d2c29e952a88e38f22763848b1a8eaac0cfb4266211f4f55a4f99b033dd31928a3cc5452c6b8aa272c262a565c1334389829586cbc8d8e58a8e5848d7244e5868f73ad1346c8da26928d398c0c4fd71b1aaa9c9cb09136389df0d19891a4f093ec71c4d031df0d4f8e3455873b))) (k 7 12 0x4ed4523efb30a45eaa4be8aae9551529127e2a2149e9738172c244ed51aaabb3916ab6aaaa287b93a5aa454727e2b310b94c62e1f4b94c493c7df68da261b4b91f44d18606344e52a4136067b9f7929ec94396122a24d554e52a315ac838aa221513553959a3347d4c52b0d)) (k 8 20 0x4c50d1314e892bca7aae8fb92a1b4928a5aa625e4fb4f64a3dd0b8aaa430525869815162a1c4a2c54ad4aa244f5454550a1c4854f56a0da269c5122149ead5226685a9cab72aa72a2a8528d2f2aa5aabacb4e9454548aa15830921a4bcc11244d1950d4f515a48baa4545394304caaaa8a7293b310c1acaea2090a48a8b1554820a9218a2a32aa46696a711ae72a2a369524556a25fa95246d428ca1c41d194b2214913349bb11ca4892a5a86ba146513d45762b5254e2351522a4950da1aa74cd134e39d042ec5153889aceaa24892438a621ca71165495a99b75032c541e86a36a744d38a92b6b061216a1883d8a8da268ca2d5821c6ea5555d515153046d13493090cb0d4484296a44aa445552bc8ad304b3313364b65))))))))))))))
private theorem closedC2 : ClosedState 0 238 (0x10000000001006000000000000000000000000000, 0x4104101d6519400400000000000000000000000) :=
  (br 88 closedC2_1 (br 82 closedC2_2 closedC2_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x2000000001004080000000000000000000000000, 0x4104921d651b400400000000000000000000000) :=
(br 145
(br 88
(k 8 19 0x13265abc5ba4ae527d2b24aa09715044cdecbd97b8da667726693d9c3b13693a7c4cd252d49ea0a2e1a0a196d6551515495053d4e455ee2a0c95ca55d2595c1c8da4e1568b49e0e69bbc11f4f56d2b08f5498ad711e6bbbe4a2af25518a317651d2751932d73be362ca99d34b2d44e51752d61b492d65aa6745504bacf53914d52e7a9999b316caa0c9428d5228d8b2d83c0c18b034acaf98a5b9df25839038da42f705babd331ce1a8f8ef484c581bec28cb7264b0a0f5933521161a6a43832baa1d5c83cae1a9ea730f1962d96e47a6639847c94b77b95787a3715)
(br 160
(br 82 (k 6 11 0x3be4a9ca4f0347ce33dcfb16154712acaf25c854932a32b29526767868e59c8bc9124eaa4c53be4b07086b155149e0e9ca3709) (k 8 21 0xb3274cd32caf22ab924e77ad47da6284a1a8a95c489097290d6ba579520e9ca627da1286d3492a7265a7c779a6c3077c95218192128e1a59c77c960e24f074e51b848fb4262a8d27a8aa4a41d1f43509456ca3ed094369a3dc92a730324b0712783a369cc251a2105c96a84c1d254e53241d03519093ed962d21242531436fa454b51a395169314250da6903455090ef92c1c90c351a3910745509485524a8c29c98a3888abdd4b4f46b485726899a2128a894954f4cd4c9144960683a3e84a2a28759286cd86892a429cc0cb3a4b0711b86c247da131546944436369ca124356e4360e3ed9627293c0d0747d09435154c9a481a0e3945cc36128a898a128abdd3d33481a8c954c9d41df2549e0630c77c945192aacc360e3dcfb8a8f73361281))
(br 82
(br 172 (k 7 13 0x10f4644ae1ea1a3e7191e819f7392be5361a62aa25e565186b2d44c5a28a4d3493c353310db2aa262a93458c85849d54a4e7798a9f18b6521a68b0e5a1cb2d9cc1c849ee2761e7d8fb3dd0746434c3c779ee7da1e57c48f728a8c86893e1307233434e6cab7) (br 184 (k 7 12 0x1093dd2152c81a129ca3287887a8e1a90a34849097ba42a59094e51943c51c352146e6c425194360e34cef4664a9f1093ed0f66aea90a96c323e1470347c778cf0750c83bee4a3dcfba291b50e5a14359dca929a3073bc92c0e3243c6b5123c93284b3499d9e1b65) (k 8 19 0x852329cadc92889316923ed0dbca32810f783840c1cf743d4641e7234a7c2059a9090f51b0c0729cd43b3abb0746d0f51887a8eea4e5615d52a425ee4e561668fb43d5121a92d244b60e8da4b0924a3961286c65023bd0343c9527284bdc43525a4b0296a72cd34d9466a961f73943c4668e6ba72434cd3ddca87914879ee4a99a690ef43e96c3b2919494c323269caa644660e7d8a34861a8790f38c8cb349cbdd2134890e34e50fb39242a59097b9c6692b90d344e546d0f29272b354b4858623228e1b0721484a1a8cc953e41ca49a23c92a5ec92adf0347d1b51c6483a7ef71ca54aba8da7e18b07819ef093ed0f21e4948924b4966b7633722127839a68fa8ecf0db2e24ab8d19c9ca4892139491465023352134886c1d254f92152d86524fb20e7dc954528692cc450e92a8a4b0d2ce9290738e1286c66cb7d)))
(br 166 (br 64 (k 6 12 0x41d0f435094648c936779a6c316a599969f095c3cfb40e62a2a7a4264a13a54a8cc58690f3dca93ed039089d316328d) (br 58 (k 6 10 0x1252ca3132a5a914b8964e53450d2629ca7a3bcd18c8871aca386a424c43cc35217290d4658a435094664a8d) (br 52 (k 5 12 0x46d3923286c1c7da424861a87adc879f6cb20e8dab29ca7a989f6878e584a325661a99) (br 46 (k 6 15 0xef4fcd13950d1de32d52729a286a7c7da125aa1e72a1ac323286854cc53d146308cb0d4652110a250d6ea2a8cd4e521a29034650952483b450d92884aa49924a90b35ca1730d4e53d4c5254658a8d) (k 8 18 0x86b5d0f4e4e52324d9de69b0c2e4ca668fabaa8a3450a7296a9f2125c95290a32485199c90341d3943c549cb0946443d470d21e7dc871220e818d384c953d4e50d48492c66e215268c950d5d466d1486a1486a72e54c89d42481a1a9ca1290b9486a628cde472a7284a335121a9ced5a5098a42e54ee548ca7290d153d20e8cb16b28d2728c87298b3114725292449730d21b19487124253d4e50d48519b88f73346ba5725272e52069f9de549a2728a32e61b6519a3c84a44a7a9f16a518f266a969e9a6c34c9145a8b992a7228d9632d2511933521a2931435217298a4251992e6c5090a435217298a3dccd206a392e244c50d485ca62a324251992eb51a39))))) (k 7 12 0x2e30f46435d27879f6cb09a26c393bca996a12516322a4b9234c39ec1ca2a2a435151df194f53146886a2a8ca7a98a349ea5a75108d743cae1de7bb956335cbdc3d3f2047b9f68795ecab71f684a6339)))))
(br 88
(k 7 16 0x24abb34c5da6626cb72bd27659a6f738cb3a9ea1a569ea5a2a4b19768f929330303bd6f3935c9f2669c96a9932e1a95bec71c7cc18b4d254121b655c64a95a3e49e7a9c8aca72b8b06a0a670d494e596c1c1de9fa076b2e466a04a52de1a9ec6cb8a9a264b530cfbac9595aca52de924acc33ee4229aacc36729ec3c5961e8f8c334dde9ea5a92899c34ef83c643955383a56619a68f8994ccc387a3715)
(br 160
(br 82 (k 6 13 0x1a65dbbd2b0e52ed398da5a5e64a9393390c0c4ccd32dcbb86a4e40e36f70b72653386a3efb27295a3e3be3693c2496a668f9499394552d275264b07) (br 70 (k 6 11 0x42489334b92a4d11318fa4e908f741e2b5927a8a9074251b455277d27a8a9074251b1ee8dc55276b18a5d8d749d0931d528120e719f6b7) (br 58 (k 6 13 0x6292a5922449d6a4ec243ed074d903a18b530cbf27cab779a69395124aef34d27be8bf2d502456b23bccb28d1f35d0738cd33ed6e99) (br 52 (k 6 12 0x1530d4251f46c69c5484a3e8d8ef2749b2a61a8a89d4545a50d27b2dac8ad64839f66badc2a61a81a365662a27a26a2aa92249d3361281) (k 8 16 0x4350947d1b1ef1521a8a90e435151692545486a2b7d258d33bc9b2a42116a43515be92c4e4951521a8adf42a47d254550db2dac93a2b591ee71a069390d8da3e28b254351f839078a92747d1b19aef3de127da049c8cd729ae334d73ed0235cf62726bd948aa127da0442b724a8a8991c52540899ac8479a28155493a428ad64b7ca8434fa5a9f6a92250921a72a8a4364a8aa66fa21a84a04849f6b7a68e4779a6548a950c92bbcd349c729ae9cd96d635cfb5b8d71324e8fb09212cd409148da2a435094545cb92556f284a7365b58d32a48aca892a2a45595498b4724351524a8aa4efa23f0d49d15ac90735cfb5b8e340cfb49d1f21a8fc1c86c6d1524e69a36819ee7dc250251)))))
(br 82 (br 172 (k 6 12 0x206719ae2ddde7d8d756ce33ee570d1eeada6651c8498a92a2a7284a425bc3c719766b9f698a431f21e71a3f190ef619c64352d464ca47d19488adc365707) (br 184 (k 7 13 0x4952d48483a1f192128ca1e7d92b83f5c95a4a96a428cf1442576719f669adc8d9a646c5187dc26064ce0f251073ee128dcb53920e86a1f19e287d9770947d514e52d46d0f46432851a24a1698d24c9728cc374365) (br 190 (k 6 14 0x41c5566272a726b9c67ba1f1b49c2ecf73ee1213e0e6bc94a49a6aa95d92aaf0d21e86c644c561525798687dc9612426362dd1b87a324e4b3abaa4c95194ae0f4d) (br 196 (k 7 14 0x84c944265aaeaaa92a9298c351f21a84c6ca2a129cc3c83a1a87c644acd738cef86a36849f68c95d424fb87925464652452b8391b40d791f6e35bd5124e92a5a90a128ca0e879f633146689f68d90a47a376620e878caabaec20c6583a36e31a2fb34d6f4d) (k 8 15 0x7da1e83d25512a30924b6946486a328da1e4660e691335d90f41946559c67d9a6b723e83a8a9390792892d250986a5a43e320fb47c24848e298c351946d0f21eb71254de928c92d9cc1cd2424b92c286a4b494648cce4177798490d496928c8a2c25194b6a28128d9469877c0d2b38cd33ec81936719a67dd9451a06959c67d8fb69eb76640ca8a728cd5c87ebc6b9948ca44d3b5a6443d7f62ec2c6aeaa8827ebb0d396722ecd755539bcad241d2b43e324e50346d274b468c946ba1f1910934d79b0a628cc36cba1262b48b1c94e55761220f250d30da4aa243d27a2a5a4350f8c8b4a4b0946579212c8aa2435314969290925b492d8ca044969290ad28c9a484ad28ca669b95))))) (k 8 19 0x11f49cd7a56ab88fde565a2c345d55d152b5207654f55587a3f310aac0e0e55e1a69cb4959ae878d73949583c6427f0f65927395868f8cb7b9a641d3f4adc71509f5c99a5099663946628e5578454ccd15488f32cd243d2146c62a4b192a74213eb9334a132cc7314a32bca924a84a33a1e290746ccb1a68f172a2dc434d57b79c6adaf2a8e2457972428cb2e64a72a8a4658a39be90d4251b43c83a4b1921292875312895e61a8cdf53243d3d4ad3121f2118b191574ae1a43d5598a5a8ca66b21095d9c6ef49cf71770713f4c9365198e5dc3c68bed6e5649eb6aa2b3b091032d55587a573117184c952d16a92c64242bb668e532c855098e344cd56556334a13456e1f491548b762a35034d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x10000000001004080000000000000000000000000, 0x24104921d651b400400000000000000000000000) :=
(br 145
(br 131 (br 146 (k 6 12 0x15152cf75d5794e49912f5d712516f251672a4b0c6282c48dc4aa47ba64bade539a2abca29eeb91624e8b5516a25b98ad71525c8a8d9c72d2c69a072f31c819aea4952a3c49df4f) (br 132 (k 7 14 0x224434e244b14a918ab91ca5b8a92e712628a6aca869c4b922444e76a293a943dd8a548c549cf7529a4295ca0e2b097385526ba96844b4cb929aacd461a75352ce912a496d49d6a5484bdca7bd34854ea0440cb52a47b946c725e51b52e512871586b299) (k 8 20 0x3026598b6d675992e4bad2411234e26dace8a5234b1bcab25cd14a4b945b5aea2d74a4927254c5469633d2caa29ca4aa9a091bcaa24e98aa91842491e5b90a8914d90ae4396b22dd2a9952831495548a923cc72dd6529285448b730d325ca94a25e46134549332bca7a992289d314639865ca64d2127a4927595124ca94b9314ea14a4aceb756d5453956524ea29734d257612ca72a65621df4922499314bcb52125124cab34514d72a932740cb481aae658d756477c9e5b3918aa4aca614c7484c5ac872aa48dadcc534cef50d51a78ca96aa926c90a5fc12dcc5237972b3516b8b7a3f895e49906290a69a948d549624caa277d64634e351f126259dbc885acc868a485594bc992c5730d))) (br 132 (k 6 10 0x34c95a9f5149c86c6c54a4ecb0d38fac3390a9314b75465e25e9ca96b25d4a53159afb1379795d4b6565bbdc9c9968d99ae3) (k 8 17 0x12f262b74ac97aae99a62cb13f4ce5e4fd2d4c54592890b1e86ef262779771b12d8db5c779a298a72928639615dadd4d50c66a5e58c9466a5f1b12f6ba6261b2e1a17699adccb1ae295769cc6e42fb1c65c9af1f14628dde69aa293872977318d91b1334d9e8d33bc35e7a77c9ca7a8ab1a4f2f5854d968b6c6e422da86a7a96a423e8b12655ea921a9ea5b975442a468a666290c9d969c95127e6baaf452b6264b11646b95ea928a58ae6a34f4c4334992c69e55cc7a2a62d3122cf96a63949668cda794f47dae2a4694e68a58d1f39662ef92c0c98895976b9cc4fb0d72ee631b4853928a699de549456b8d398c9606f72868d89ea42494b758b025cb5c35cc365a8759515f67188d94697ab2d71372be365ba5f27515ef15)))
(br 138 (k 5 10 0x57b4d2747d4b32c186ef99997090992061258c6c9fa866986595ea324e36f71272e48183a36e3) (br 132 (k 7 19 0x60cc340ccb34d6356cb1ccc147b9ace9ebbd512a469977bb0f65da1c9d81ab65dcd734d07276661530365903525f71f1f68199615277c0c83b1ca2d2cddb4e3f2b12b51ef6535a6afaa24e52b3948d1ca95976a51ca66a562c6974dd76811769caddde28cbb26dae17277953655d466a94c57dc6c2cabec0d4752e626b9ee838b5898a05caac931a3c0c729aea496ea3c6e7a40e5b27) (br 131 (k 7 12 0x2730350d4b2aa57454a7355818495352753e9209242a9aa529ab196c84a4cac5c8a5abf214ce8a6bc7c5f60690ab671a8e1022ed4b032434b3ec819972ba2852afa40c0e9e2932b6b83950258d4b0352e4f252ca629034cd8618657c0cfb18a65a8e8fcad33a28d5ac630ed6c58c3afc0d5b3ed43a792b57d634cdaf0d) (k 8 17 0x257314e52d0a3977793be8a5752d5347daaa95d156332e4252cef34e6228a5c94f66a631f92925938a39cb4f58c2d4cd14ab92eddec48e52eda6172a4d54e593cc53948637030172ef5ee07314e52d8da4e49e4af70cb2b2654c55969e2668b2d2632550df61f72d34d4358e6632e5653c4adef3115262abf638d91b50d2b71a3e5654558c58d2da7a63430a557e8a98972a911e3d9028d962d3819033ed430992ed49669ca9ca624cd496bc6c9990a81a9321085495992a469524b95654a58d594ccb46bc7ddf0d)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x1004080000000000000000000000000, 0x124104921d651b400400000000000000000000000) :=
(br 166
(br 145
(br 88
(br 150 (k 6 15 0x93ac6b3a9e9c96b4cd4f728a730d474ce4240ca94cce5a4a5707206a2a9e5cc94a2a4ee320ea1a565ca4213307576b293bdc39521839ef1b23631606fb) (k 8 21 0xe52d5a529f751cae351e923b9475793349eae65c1cf72667d8f795c0c95c3c224992a56ab29ca524a9209492a4992938134857c9c9b1073ee8ea8b5c349325a98a72b0eb20b2a48d3592246b95e61ad4fa12b33c1d1b0fb2bdae93adca3528b7614a5315730d12f2af592aea3c85533952b839de133adc34aeab25caf3434ae1e7b95930690ab24ae5f0d81d142a4fb43e925ccf42b35b5bc449736d4f54929333839ee7da3687ce4435ae5290f40c99669723dc4cc1c4cc34819a465a1a81aa4b9a29073bcad933a493303a7c9424f0d292ab8d765c860e7792b24a83a734562c519976d0cb35cefa3a73271ae9ea4e83d6606092a0e4520521a2adaacc0def19))
(br 82
(br 129 (k 7 15 0xfb52ca8a62bc95f2ee124ce928cc9443919669ee15d344a998a1b2b3ee5e9928a3466284a5ea31711869935ca78c9194be927d8994bcfb95ce4a38b33ee72729de28ea33ecc36b9771b0d1aca9230cc52a4d72936349e5aa29334ad6d5252d9c92f4ad3386868ce468e157f273795cca95150d24f4f25eb2a6749849892a54f5e549145a8c264a0fac5921a29af395b54f5641eed1525219cc9e3307) (k 8 17 0x7293e95cbd59236436862dca3a49c69592b9c8a352ccd60452f1345928b594f5b5bd2b90c3c49d635157397ab29094934c9351bbd2d464a2a629ca42f710d5994e24b4b564cd7186b4cd34e4a5bacc59c65377bc244cd6e928f721a9f9a277cbe361065dade12fb14ba2a92669ae5169e524689de72cbc5da4e9f1de315ab63547959a2c32c36596927344d74ad599c9792249d23c3ed3e30a1d0c537675499c8a1524a35d8a4d9e1ec711a29339939525bb4459ecab9a6ebc96723ca1a4a8ae5848ab8aec08d261a935959cc4a4e2cb896657184af2aca932f869392a4516b695893ce6cea7d5c312895655e509592a591c6e047bb325cab2c2cb435c8f3ec93a9eea96a72d6d3a29e346b35bc6899d654fa3d26421396893e54a4263abc4868acaada6bab29328eb2d263307))
(br 64
(k 7 16 0xd710b09107435194246f29dae1465dacce632cfaa9206bcaca9ea444f5223cb4428e629e8799093684909485ca2a8a33dd3d92a74395863e9ae21ea721522c50c5a4a4220687a0f49928b71957521483b9612cd08cd952598a8a848fa66865ad4a72dc32dae95accae2acd733466adc4667eb597850ad4b34f881cc5715153d5651b3ed070d38195983cb492c249594f0d1de71a1286c658699)
(br 58 (k 8 17 0x10339663390cd728b91861a68c2519098c3d07434f292868cc6724357244a320a3508f25cc3450b9404b44cd84e2452519284d1988fa4e507495194893149d4f5c9034659a848e44350947a4a495194e4669a3098390d46466c24d15b90d605966929e66b022e49d28ccd3948ca1a48dd6137120687861a84d120e62ae61a9ca7a197032dce33dcfb16e669730f989073bcf740cd18c8a1465392929cb961359098ae30f3ed1995855d74451648b334b58189ba9eb0c250f4f4a7c9481cc58e4c5193edde12f28c5d92c25ca2bd073dcfb688b527e6893c5d15e792d63ca8e1a99) (br 52 (k 8 17 0x2e4fb4350924a84a428ca1aa1a3d3918a34487aa4b94e50942c6c629ca4945db94c5478a2c9457952e5338869ca9d594c54f5454e5254250b07043b94833ecd73de12909490d455495394f52183a32394d786884accbb87adc314d12a6629ea726ba6e8d9c67da0e2a61a27b492a64a494d738d0d8cb2c35d6d49d45838cd35c92d152781a1e9eab29c854c0d5d3451b3ee62394979ee66c954f4dcfb18eaecc612206b55d4669c67bd152520663a7f098c8b0a24c8aea9d1e43cd661a99) (br 46 (k 8 19 0x43491184e5334b91e4a9485194e492a32424552e4611c47986a4209b255e5512255268844aa4cd7290d484e562e246864a434cd4868a3ed3362884912a4aa4c5729a23928aa780964aa92e4cd154855d45499ae5516129ea722e61a22491164792e4a990a337104a344b969435268a9335ca20ce51cb0d4e5314658a9ed645158153e4a9ea728ca1217184ad45a91465206aca72989f687a12852c89693192c0d0f11941c39546069fc25522a2b291309729073951b495193eda2215451721add4e510a1a9ca26d661a99) (br 34 (k 8 17 0x4ad3d98ce416542248c23c973092a5190d12a5494648992a8a4298a51519172849528cd946517325232c5109453167219b09524d11e4a9225cb892128ca1a6571e4e60646596152d71caaf334b910b09c4866c0caf28457b2d49e88e4a299a152309a24bd726999b253954584a7a9c94518b2f86a4233585316337119a3dccd2e64a7da36514b93361e9ea724ac5492568c0c87c6cfb9890327e81952638947918ecd24aa7a6ee58490716a66c0c84b2e3228a72e445a9acc8a12a328a729e61a99) (br 28 (k 8 14 0x27b3f43486e5cd124aba93f65d0a5a89ecfc79729a32f0caba9314250d428a95a92d728655d484a1a85152b525ae5cd886a5b3f1347923cd1c495c3299a4e9313ed0f4243cc350a2accd728855aa7c668b92a94543d090f30d0b93ef62a28c299c84a2a139542885194428c244c853d4e519c28d1149838e398c2443a5f0d485ca173214f5392068d9727ba1b314658a425914c484de5192c698aae9321aa11ae6691257cd384a3262c0c84b1349099465ae4db2e4a8d) (br 22 (k 6 13 0x109526504325394329ca710792a5ca1a98a92a8c44952cb1cab7084b96f24ea7a1730d4658b590a8a628c9644a68a1a594b932aea152653368a184cd4f49d728425192c9ca86912269fcb72a56a99) (br 76 (k 7 16 0x10943c849730d2a4152aec0cfb464baabac4b728cc3662232a9286124353d5c99b6520e40d0996a7a2b2bac24b986a338521a3290d688a993487d94255499b452125c922167094c43113e46931b293aa9284d112881cc48cd3f229e82c9de7d1092c8928566c948c93142503cc9de2630343eba42465b896e2a6a893f095484389e9fcbca35661ab509125e518b766c257992a7aac83cc1e724255986a5ae5) (k 8 20 0x8f214a3508c2488f3092e4a948472a8a3ee6239613394645ca92a78a990927336722067b8f3494e4a92e4fb9885c8f2d1122a90d1819c64e52583b961218a7b93b21345098c8232a4c1d1b0f28f979962110972a8d2186e2444922549722e68aa78105522c8c2489a25c99b2539575516122a4b95e67a9c8b9868592e4a990892c247d2e440d1248b35855d4553156d8cdc4819c67b9f61a254972719ee30e1e9d908e35e5513461a8483c9c6cb2dd0d292bcaa3092133910f4ec85ca5448cde68a9e830cd72ca8a3c9730d3dc3ca1b034f5392067b97271cc441ce33dd225cc658b59)))))))))))
(br 88
(k 7 20 0x69ccd4354e93074acef3dc83bed5746c66a4eba94b032c235cc3a48c32f64da86adc9cd7ac849d6aaad25593e8b728c8f49cc3528c5295730d1722e290e2495a87595e61b451f64860640e4e8d92787ce53d256525577294955e427b949779f61f579295452e61a49d7924f7d14b5191ea581c941733330c81c960e7b8e593a6e7da372d1ee4360e7795927ccd49e1f19)
(br 82 (k 8 16 0x4ad4992a730721a618a4c1da695aaf210b2a5b07698a4c1e66a5c9c83c643bd4992a7209b77c9e1a8ca56e31de6bc6c2ee3269a6624d272bd658dbdca5a660a8cce4a8cc1ca35da367bc2428b0d27d07928c19c70d95931345094e52d8d881565492bd2d2930790bec1ad4b71a562dd761873158d098d8314ee9faa631c352b27df70f02fd32839470d4b498c264e1de83d1cf74ccfb90898d55633ee4a8790f2aaa3a6721426963dd4754656267214944cd5192c250f24a90a1e9597e41a8d7653c93a6296b8c72976a8bbcfb4ae3703) (br 64 (k 7 13 0xe33bc66a4ef73ed211492a64b034f51b1495e4a98791b2a607311795244922586398fa2b29d6b9530d0a5bbd273dc53d76a5c0cfb928fb8788539637094647da0640ca92dcc7989311f72543e12103aa9aebca1287cc6361254e96a54cc4c4a62b8c24b7ab6bcd661a96925594cb4b63299) (br 58 (k 7 14 0x65abcc71a266aecb910a5095e81931345961a3211f63e9a30d43d19426b2391726b99a4852543d192730398828d42689732543d19848839a32142519aca4c539724247777925425ca639a2b721a728e56891935c9125ab93348da063ea5b0923268cc68e1033be3692a1e8ccc4cd1ca86a5a87a330935d2628640d57939df0d4f440cef49d9586cc52d466b21c6ef21266b94c73456e99) (br 52 (k 7 15 0x85514e53147da4281a3287a362bd035260e21e9ca333151597470c27da126894918a8f46c8532e8e3924a90a1e8c8cd4263635c87c25214660e65a4c29d094ea7a62a3359196699c67dadc8d9c6699f66591b38cd33eccb0d9452333d18472a2484a3686a5a43633472e93d224611432e4ef869a641e4a84a5a2d63347259034e5314244dc3c98c6d2d24b194991b34ce31970f1a2fb5b8429ca9d4f6b299) (br 46 (k 8 14 0x17254923255147db14e534454a12435213467251565488c3424d1728cd244a12e4d12a74249545314e5be8d15be2487a3610a2aae4d186a322e4913448caa61371142688d1549093ecd11ca909a24855389a393d394c5e28b298a30c34e5344a9d091b5d5214650db8884868c54ccd190a33590b93464a9ea7232d033ee1240ce542636342a396f254e5318785e461988fa84a15450d465395598690f41cd14363299) (br 34 (k 8 15 0xcb2a59b0f28c9529314642a06579962a4f640caf32d56334d72370949866c0ccbd08e47da06848b9334d751481c252642484aae33606658e74235ccd5148da070918a5c8b966c9332ca910d1c4f89212a2854c24cd5168f7124a62a8a335ca21281c953931486b971242545b8df48da12878849fcef86a324c539172a2c351b4b5192367dc268e425394c50d466fa990cd35d262a50a5095e424cda499631ca9344e5c4909336e23bd0f1a2cb34ce33ed32b7) (br 28 (k 8 15 0xb92bccd35c8da0709146838b931d0a41d425792b466e643509818af65d1c669aea28fb40e124350f710c5515264290d5095e31525818af65e84b9aae394c5818a934490a32abdc8a118b0332db9138c53954549886a152521ac521ae5c4872c2490d16e37d0cd35d264294257931335095c69265adc40cf73ecd190a1e9e9793447d86a128cd6432aeaaa865aa50a729093356a4c465c952d4668e21555514b5396fa2f30d4c52d466b21ca96c6ce334c68bed6e99) (k 8 16 0x16540d4918aa346c50a068f236699f68532c54a1a9c8a9908a998a323ed0384a4c8d90f5091b57aae426066585ca3254cc490a4b451f68da070949e845c97e5a8b5168fb34c8d1f8fb32f06194779a6852d4e5618653347d5155509b6898e878cb54a14335de54ad466a8ae521e8da334749a6434ca943890d1481c251a3342a90aba9cb09213450a9396126b99a4368a9949dc481a92ab996315262bd0332c3f1ca5ab0c43461428a95a9ca934c872a4c8d213632334f24345b8df48c927485094651a43cfb0d91921290a328dcd890a328d1f88f32d193189916862c852d465275910935cca668faaaa8a1ded12a50a2a56a515ca40d0743d1b16b19a383c9a28551486ad4e5be85e53b0d466b24b1caa4996424cdb8909466b21ef1b34ce313f2bd964d98f0f1a2fb4c86693a184655aa645ab7))))))))))
(br 88
(br 163
(br 172 (k 7 16 0x2ec352d3dd194550f3ec7dadc174c386a5a8aa32cb2428cd0c40d863ea46a79f7072564b51983919a192d5450f4f44abb31921f1597a642468aa4eada570da2a929e91539461cb597d15559090351633611965b93f32aa7c9d371ae619732186aaaa88ef3dd0341c86e1e8a43cfb41e2a3ec4cc0c48ef2cac1e5b752420bb81d3d5b3ee1b39) (br 151 (k 8 17 0x10d4544858b83a328aa3e8d9de7db5c8fa368a9f681d3c879758693243e4a96a2b450cd2e692aa9758aa7a96a3249d6392a73651f640e9ec5915b190d495154b68a46525b2e842fe928aad28caaa9ea5a58e4a3ec4ca4b4f2a296d8cb4d16e39525a8a9073edae25b073bcf743d034568a2928dc355549519a788d9ae7bc3477a930724ea2c3c9cc0cfbb2e24ab903a794a5c99a6b915a28b9244a521e81c9ccd58d39516cb7d) (k 7 15 0x24296a723ecef34d876320e81a1a8aada43716d724b8122a3bd194564b4f2c2bca73452924ca8a9ea3296881c64fb43e725e53953d8192d942e234b5e4ab0a72b69724e56d6682a4b992dc56d5870293eb4bca3290ac29ca4ba113921e779a6c32e6c63dd0341c8aa32ae92d9cdb58b605ae21ecb4e50712b839ee32e1e8ac968a41d2d485193bd033ee9e53e4f8917183a1e8c85b6cb494961a8aa437d)))
(br 172 (k 8 21 0x9ec3cf7464719de7b90d4853d87a32b715786a7a2bea8cfd434ac95abb214f61e43e3e1af1547c9bc34c37d90f71b2c21c9bde68a2c70d4ad492a2a7a964c8bca4a8a4ca1c9d969431ca62a972d0e3618832957d53d16424ce321caa4cb67b0720e90a1f3917587a3e394d79389db08ba2ce58d67b2a3ebca6eb0a9c4a9ca992ca2da6ebc9c6c325652ad68a0bb49aa96f1870f47cb53dcbaac232df6a78cb6196b0d2de999ee83b94ce9f65b8a4dd60e86a3eb0d5481986999ee32df65bcf787d7642a890341d550cbb7ab68fc35659ca7a12386a43073dc9097b2a44bb14d386bec9c9331f0a54e58aa88996995293c0e5a1ee77a3f0d41d2d4f632186cb24757595074b51f3bc5abde2b2f) (br 169 (k 8 17 0x5b5e53758d450691f49126e9e5c99a3ed0f6b890a5b6b4568b7111b57a8a66972b191b43e4eb71966b865b0e8a4845bc959a4b51993a0477a367b9f681a0ea513981a2a51527879ee139a2a4f0f464e329e8abecf75b8a4c348cd153d4e451546d0a9f254860e172a8af28c8b95e68b2523293a1f3921a7ba732d2329ca4a969254b49a3cb03a14c8a7c953948453e4b0747cb6a8b1920f1b49ca2a4f0d38d152da5952da7986fb6587da1eb74e4a7c947d9ee81a1f1b125605329ca3290c1c4bd274e60641d213951b3dd0357899495394b52150a8c92a3e939254860e86a2a7d9c6cbc488ccbd895848cd0c86aba9ea2a90c6c494e4a2c9492a1a90c1c53e4a86a645c6068d9038ca4286a2a53df671b2efb23) (br 145 (br 190 (k 6 13 0x45492a2a86d8c8cb342930392ac2a8adaae8baaa349869f68ad3c40e725bd3347cd338cef3dc72a5677c1e4a8ad144e606152a1adb492661a8a88cc0ce34550758e4b65) (br 196 (k 8 19 0x11513f92a5a16efb3dc998aa1b6327e96abab6e04b1ae496adacd0cb28cb0adc5d2961e77855e1a4a952729df6f2ea97d451f839ee0b92a51a1530735cba23ca352c96069c9073dd0d40e421865392b929330720e8faa252c0c4cbde5a2924cc3cf78ad142a235e8b25819c68da428c85458d38d6f92d155746d4b21b375b54346521839f74f10729e549f72f50e9232345b0949ae8a199745a88b89cb073dcfb9690f3dcfb8aa7240d398c93927f492e416b3f4b60671a3283d3e4b65) (br 208 (k 5 8 0x115434496bab0d3c54e056d1323c90d48572549219cd144368a96a7a4f6329c9193be4b65) (br 214 (k 6 11 0x1a6e32523739125456925857514a3bcd325b8a72b6b5c1255d69363666e2bce0423ec65bae45264a96a4241d1f48672b6b3496a2b27) (k 8 16 0x549325750d3eea45253d4e64aaea5a8aa44839eeaea0687a4286a9452599466c29c9336d062a3ec65b5325bae4a4a96a8aba9e9032665acca421df07575219c939266dacd292ba8114a5e895e34d87492e64a45533810998b9264a997c0e4ab68a9206b90c381c667a9080cdd2c95615b6669bd2521869512653d7d8fb4662b4f2567292b839c68f89cc1d3d38e42778af485ee0b92ec9492ce4264a992a728d0692e48f92a72a581883c94b947d75264e3132f7968891a5752e45ca661a16f0f3dc998ad142c30d2e4b0de68a43c83a5ea1854a8745334b9bac3425ea1d15275b61b61a485b57671c34f740e3240e7a2f25cd8551968a2abb193ed0f9c887a662de7f4914aa49737915781ce434d511aea9264b9466062e61a8ad3ca7972bce064b65))))) (k 8 15 0x1033ec525de72b0c4953d5569eb925aa7b34879f6d71c677a7a0bb2581a7211472a1a5d4e61e40d579090d0bb034865a8ad148c9dea1949a793d4b5194e64eb19034890d40d275c92d4e59a2f2a4c35394568b652928c92527a92dad631a149587451075264a87a3696a42cdb8a0428e364cd1b58cf753d27658b946da671886b5ccd2e5f6b717635899aee0661a5640cf73ed1e3dcfb8d861c1d1b3bcf743c4868a6199a93c0d4641cef46cf743ca7bed6ea521a5b91521b63205865288cd3d7229f0d43cfb6b886d3d554f59a0b7879de8f9334ae0f254e515a2853e930d58d3d45551465454e6cb7d)))))
(br 163
(br 172 (br 151 (br 70 (k 6 9 0xc543486ce55121b4910d516067ba1f214c4aec645152b86a7a394954f63212bbaafa5d50a4ac366243e2a99) (br 64 (k 6 11 0x212ada1a7da3c8c9c471adc81a9296a8c86a124366290a1498a1e84dd49892d25b19165655bd86cc509c49073dd0f8a84ae1a8fcc52d54515426ea99) (br 58 (k 6 14 0x1191865c925614e481a1a559f68f20eb0acabaaaa71214719a6b7122a320684a5693a1e4b5274ad5550e1a16e7792abe94a3bf2a5a6cb0d47d559890943d618c8f732d1f41c91c3e2a99) (br 52 (k 6 10 0x38d94c5274268726293a7da3cb28724e98ab7107b2a1458632989314b5555148ca5a989949a4650342452cc5554b53a2cf0f47d094b5199e8c348ccb1a6f743e2a99) (k 8 19 0xb54351527a8caa241d0f8ae5498a2a8c931465150fb96a628ca2a4b22a4c51965ab67d89c87adf1228a7292b0d4b50954515baa736510f8aa7255515989154e57986865c5565256337d0413c9193885ba4f45555314e5214b429c655261a84a5a9cd95192685dc0cfbbc887a134b4ac4c922ab16ebb4e90943d194c6a21c455a8c55a3cb762a949f91e68aaa21ae50d5152d45a43531466fa514e52928fa132d4e52743c819ee87c8531464388ca2ed3abc98b0d528e48aaa24351522a4ecb44d169394250d466fa455191ae728cb56cfb139154fe248aa13754e6ca4b53949d214c5193dc7bc34e31ca4891f4c696426565dc0cadc3cb2931bc98afb529449996a8492d2ea68a93094c4abac30d466f2435554b53146539b298aa895b47d2725a9ec248faab3125a9ec6452aaa269cab2c3487c55325d))))) (k 7 14 0x9cd756155d49396428684930ca313e61974854e65a8cc1c43642a8a3298a734320e428e2baac2436869c88cd5d75585434e6ca425074e51ab7058607194550f3ed960cb586671926e87c3461cb53d8393d10f86a3331a19094c67299)) (k 7 16 0x31242aea5c9a29cc1d0326641ce33dcfb9ca92aba36b0c245dab6a19c68d9ee779f6839aea7c945ee1e7b9de7da073114b839de167094c5277b8a5ce51b81c64a79128494358692d6943b3c3447d0f41e06699c638cd3ad8ef41d0f2ab03a58e34cd0935cf71de86c1c9ca6293a1b035590d206a31a6b75d9254b492d5ca7a739929cd37d90d4b539466372f))
(br 172
(br 151
(br 70
(k 7 17 0x13925687a424269298871a67073dd0f8cd7424eaed2519b28fb62c343463e72a568785d9ae72d94c586a725e4f790d14869a23de329ea723dcfb4650d9882751f5e46586a128cdd4e54f545142549073dd5e65a3f151c8c319a4eabc8aae4a913857a84cd18ea92e4ba43ccb34ce33ed6e99)
(br 64 (k 7 17 0x12121a3a98a49084d8ce535c928f2eab723e5d606a3165546128c9c4a288fd5575516424dd1f434d13dcfb96a12850b7aa281d761e77a3e7b9f69390f35d2b2d44ac9b455561a555273bcf73ed1f9e839647073dd373ed1f4365a10f389433d4352d8496512b4fe1e869c691a0ecb4f51f4b63216a5ba847bd5d2d47e2a99) (br 58 (k 8 16 0x47ce51729ca3e93cb5092730d464909f68fa628690d5452d84a328f2428c91943521839212e531aa9c4559367b9f68490d5452d25b2183a1441da6718ef3451f425f687adcb2a3284aaa3c90925522a312b43ce59eaea4e6ba12a939cb07554f73ed372066bc7cbac265a20695ce54386871d9555286b2aab0321f273bcf73ecb79c6bcab64a94aca90f27cd7b2c351f98865aaeb2c3d1f0cb729df071579fc353d4b6322565cc1c394c726d865cc3d09156a199669bde2a99) (br 52 (k 7 14 0x1214dc4c6c6d2a6f6526ec511e9d10d555394c6ca1c93a11f0d255554c58a710fb4350fb28724e98ab725a41eca8521287a628c90d4c5194b4594b58690da2a5a652695d40d75435554c52d4e893c24574952d555879de7b9f68fcc483aca4ac667a30ccb4352321ae324e2dcc79897261c3c65a4669bde2a99) (br 46 (k 7 17 0x1232d1870d28a869cb0906992268c1e5a7b9077d8a93454949e1298a320b75d9ae398690daade430cd186aaa4265a9c90f47e628cd943ecc386aaac511996a12a2d444e49eb960e779ae7b9f68f869ab6a5c1e4e152a8aca72d152d16ad28a932a8a72cf6124f52d4ae32254b547d5546662514150d45286aaade4269a21354a65254e51aeccaab65868879ee50abc4fd2b87cc4839df0930c84ad62a99) (br 40 (k 8 17 0x454b527a9b9ee7da3e8495547e6286a3224c72abccb47c854b62b9513d40d27aaaba38cef41d5747e2a0719ead5152159d27b618488fc54958ca1b7d272879ae7284a90b6b23cd14fd3e43440e1eaa9ae72aa472a7457936d12e4b525a8aa128ca1a9f2594b1ac5ab2c9b3ec4e42465255151a2e52d52643d333bce33ecd35bd9416e5dc7d0d49ef204b0db298a10386a75659c9713955da895d124851730da48b0c1d4913268c7d373ecf710383c9caa89a7284ab293a62c342ecb7a49a309968aec3ca4cad27554fb47cb298b0d9882a4d1a4a3f07107bc98afb3dc24a730343e423952b35ce33dcaec3d0d4b632a5) (br 28 (k 7 16 0x1153ecb507d0d4491c4791b4658aaaa72919244491c4655a9554c50b9517355d1f8a93d5167286a628cdf4849424c8ca4890d4c5213890747d2723e9b9ae77c84f723efb1a25c8e24cc34aea4e86a93094c486c66f2615955248ca429ca935d3957d21f75242a4a635524e909ee8ca1286cb53a1e47d20e7112238a8cb76294509923e07314644e60e9ba3e8ccb6a2a5) (br 82 (k 7 15 0x92cc94e489e4412628c9c44b52154a12509394252d4c8ca489394c521388a9344b928435d39aba659929c91119879766b996ca4d2c6869f6aa8a32dd766bde4484e21ca79518a94291e5b887cc5091cb194b5329d0b8c7d37a2aba09923e068fd76628c97956cef49cf74dd1996d44498fa61956244b94790d255214c4e22a4915196ec5) (k 8 17 0x96a1ae52d45c9735796eaba3e96c54659f61dc729fc851f8334fc4d3445a41d373ed1f23f0943c5761e93aaa7da3f314649ba868c8d7a2aaa4a9cb0d21e72c54961ad5b32c9b3ec3dd96435c6698cb34d4b819f64b139154250d46463a070f4e4d70f2e54984b26d333bcab34ce33ed6f6525a9e8f78a8714e9152745a27b094648caab3143484a1a5a9ca9d1de7b8ef3de7e478af30cf31525898a333d25a9d2c628cf74fd9723c2a34c7916c544e4c519434869cb15499312750d4556f9519566585514e59eaba256e33bd0941d1f8a8e55d54557672594b524f55575159889d0fae52563229e5ba47154e61b7d)))))))))
(k 8 15 0x26261a430f3bd1915f3168ab2a4e4dd2b8687121575a88d75c57f396325755740ca2d2533908495845d28c855944868aa786993b5b4ce92c396c1c4c5454861e1872b81971394d12bab89cb9158472cb52183ce44cd515150d4852d83a1e484879c67dcc519a1872c253143d219cadc6ba1e434a8ace4f6be8f93d4c5639390d4c6af0315f5452ba2a4e99a629ec3c84a2afb65951595373ec879ca7b9de7dc553d1654f61e7dcc519a18715856524ea197fa2c6414b51594b1a564da2c3439563b28bcacb454f9872d2e272872b32b0d94c396cf60e41cfb47c29565aea8a5a9cb0916524f0338cef689ee7dcc67299))
(br 169 (k 7 15 0x43c87add4321e7ba971b13921e9966909ba90f51a97252baa1a6e424cd574d729666a874558e7219b3935d4f4de4a86c1c81a126ba1e7d87dc7d0d46492a129ca330f4c87dc950909f35cbb92aab0d51539464e24e52d4650d2ecd73dcfb43e3625aef40d1b464f72328da730f2367b93687c254638cf724a8fa129c9aefb1f70f5b8b1a9e6bc95454e4b0945a4c34939aea7c660f2f) (br 151 (k 8 20 0x5269e93c1c40cd1524e3a7c7cd72d281952939ae5dc3cfb052d575460699a7f632b7711465b942bb3ed0f928ef24693c1d0f72c243ee92b09ee2acbb3bcfb8fa1f4514959d6191a4e40c7727cc73463e7dce41571f3ecbb1f65dc9527272729771b819ee24a5dc0c72a731b3dcfb8495b26cfb2ec4da8cb746e1f311634e45ca73272c268972bcae32583a3e7d9454fd3984a372d10f49e7ea7887a64b9a184293371584266e3794247d9770f49c5dc7e8a133315c6ba171625ca7d9ae87a144257130c9ecc8d2c48692a4ca5d0d246ee361a484c96f5d21e6ba4f4955c4cd766bd3c5dd0d379292713f93a9eb1c96aa152d4af34f4fd2717672d14394a75e4b92668b7127e5dc265b0d0f77297623691c26e29c9ae272ada970949c96d3d43839c649e1f19) (k 8 15 0x396a2a1a6ea28e551672a4c1c4960ef7096d3e4b0343caea92728cd81866c0e36395037b9f73123e819f67b946544c557c26d470f34ce33ec545667dbde4a2aea495b52d5772ce4a49a32513957696c89ef454b60e3357552e370914549e729294f49c394d74e69745838a2a4f07495ee47ca705ad2e7293a8b072dca5a9f2546c49e96e3262a2bde1319099a6ea2c1ca4a6f2550d1b287915191b4a8811864fa2450e9296a8a6916e389e4a8a4a98a642ee7ea4a6296c259b0d)))))))
private theorem closedC4 : ClosedState 0 238 (0x1004080000000000000000000000000, 0x24104921d651b400400000000000000000000000) :=
  (br 160 closedC4_1 closedC4_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x80001004000010000000000000000000000, 0x104121d651b480400000000000000000000000) :=
(br 91
(br 123 (k 8 19 0x529ec5b2e49346c9da4e89a6cb30b913e2792aaf26c12a4dc857b27d5e87a2c57972e511293a26b57d85aa47274ee3626ca52e49f2d4e50f6529e5c659b144b4f6458892049522ca99d8874b4a19389ccb4459f71f0f67da862606720cd24e63e49a2cb35cb4c458de515c6254a1899f643aec7da468d86564b3b0d30d1254d53348d159dd15594da32141b48afbca9b2529b39565198989b3ed132be4ec104dd96924cab246d3330499a08a2d7585394699f7491134994f3491357dc434d3e7283696a895dd064a6153b394448eb0d0d21f646c94e54991b57dc48697355ee38927693d9559536722ecd32cd4f9a85650244d594ed3e72d5c2cdf6499a6899fc89d1533968bb23e5db4c57c4e32cd) (br 135 (k 7 15 0x5d94a5c93659a468d98a8abbc484abc652558c9baab4b54d23a3893c953921b352ed59485f650c57a429da6e60a4afb8ab0c61afc53692bca3249d21ad829cca2cca7a79130da3a2aeb24a61a728c92151525ad87da6f434bcb2973258ab5c5ca6e9793b49e1a4ee3333) (br 125 (br 138 (k 8 19 0x4b424d1254d04abcd4629635543b902bb3958630cc54d8a495f634b5ae9d891926d755cbb27dd6504a09cb954d64e24aa1d252d484a1cd7a2286b548496c9d3b236ebde9a49d93b9389ba4a93d25214b72a2d09daae75d256150535664d20d29ad24920c6d6ad6aa97669b48d73acbb305524102e86a60d05351ae29a484fd246bd05652483ac9fa4cd5653cb3258449b493381286b086927c419aad255ee24d571549336d25a9396a4b53b47d218393549d234ee8612d61aeceb2b6af590af08449b088327d329295ab9) (k 8 17 0x5a493aaf490ff8946d711835b6b254a9235ceb628eb29f4914b3f9d65eca7bae9aabd668e12e54982699765cd5c4fbac6d719595c63f2d23eb1a76938d72bc938d9491d6bda4a56eaf473146297660952e324a83aaf1f96d046b9d61fc9f23c5eceba6ab34f52557a397b1b4eb55d7634cbb305c61a6af21cb93363e0ef669492d54a5c9496297765113b29729dc7ce32caa496b892277192ce44ee8e14f9ca9275aaf47968abcb5762b32dad8979a662cb5c60cd58da65dcb63f352f254a92ac87596a93a36d71ae9f62a724b475c9c585d645d2c3052596aec53d8d1aeeba492696c6d57a38c330475b4cbb71c34126af335ae759814b5575244495acd5d8bcbacb963425cbb478be97b0c20c9327d2ec5718272afa799a9d93949626d338c5b5594d59abb3163f21)) (br 137 (k 7 12 0x38e7e69c954b24b394cc929594e54d51525508aaae74757c84618a9465591dcb99998a1dcb971cb44b51f5d84aaecb557a669393f186bb49dc62e3254bd572af592e2abce44ed572854d9cccc35976e3698c3982bb1268b2ae9cabdde4cd3749d2d0a199ce5d70d) (br 138 (k 7 15 0x5da36c3236b90b534a8a449493c91b505525cab252cb512f495355952da5b4c25e96d84c12b5769dccc9b1a64dc6c69b0e0ed704cd76a9c1d4b2bd576196691a36ef1ae11ebb2b449a66d71ae56b4cc583aaeeb) (br 131 (k 8 17 0x15e6b92ec3041d8d434ec52e9e2bf3eafaff232de9fa5f336b88f4bc24ca199a76ef61aec6b99a0d6813bd86435210c24f9732d286664cca2c85351732da389daca96ce55535d8aeb2f6b58669732d6aca15cc8ba5a8653d358d85ccb545505374e535758b930c56bacd71dc758eb6ba4c75a1aa199899a3675cb46b9cb0d496ca15e66d2c57c8d4301f9273f5bc4f4bdae66987335db4c2555a9c9ca5d94529691aed5e4d59a29e39a2d4b5c94354c928f6b1a434b09d486962b37b58cb5919392b6669daedae07f1ee96d75fc7c2ec50a5a49a0423d76770775953b5dbbd862e49c92656bada60ea9727ce53058ae3) (k 8 14 0x6bccc6691f24c9fa3f2325eb6a9a2833b47e73330b53b95f1b6baec2373347daeb311b4edae4cd368fafc26a92d2d43a3a724e57629a97ceca19993313a49aecc128eb56bb0c46d3919a3a9775711e5c91235d673b4b4a199893a24b9284b0a9e61a9c5c92d6b93eb3a38b3164a6a36d716655d3b286673962bac9b94516d254e44ed2797a365251f506724ed49a6ccdaea1b4c3d87b9983b4cc4e6765b1ada68d895224a15d98a0f6bf304d346c699ca62a964e272c128a16aeca54d89fa5c56e4e730e64bccc608e55ac6c979de47aed8613a54983471833906a9f2edd6e3)))))))
(br 131 (br 119 (k 7 11 0x2b695ccc2ac8729da6a1091a2d2b69a4c60ced5711e43939b2aae9d9214e50d29d42eb2724cd43a4b02ab925498a4aaf332669b956afd6c90c4d2b3b9334dcab9daec4e56992a6a8c892a5747ab8eb4d642485574aeb628aaccad214962aaf) (k 8 19 0x18b2d17f3b51c5d48c3d97e4ca4c2652ea11354b9366282733551c2f24d2e6726414a7519c914b89b2471924a90a357639a3c19c834b8e64397d2f7183ed239aabe238c64bc8f4da32bb2668c9cdae3155e48d3f2665f14958e8e8aabda6770465064da5d3f304ad182a71429db5c9e29c338ea95a5c6996a8db5cbe136a18e38c87946aec4d82c8ce52922771366921aa171a5c5d8c54895aeb4797e8115aa7a7e578629a4af2851e53c49afda623d2d09b3151e2f9dc4795a3da849321dc68b28aaba7e9988cd1d331226bb165aa085ad1c62cb5454ce721766bd6d6f4cc578c535e33479a84795ebb35cad2fc9ca82314b996a6a4b55f470bf47a5f339088f4fcaf1ae9cb164b03)) (br 129 (k 6 13 0x46e5b47236c54cc2b65aad93260a8f13135a380ead743ecab0a8aabd1d33569475e5654cd831923214f4babe8f3066a52a463055e1955c66a729ae2c69ca450f35eca8f6293325) (br 134 (k 8 18 0x9d38cfb1763fbbc24847a5cbf13a5db5d0f0b543d1efb0fe93bacd3a4826b65ba8a54d4698a489b0866d97134913526cd3a4dc44d6c2c4d075217435cd2578d732282a6a24a4a8259bc875d35723ac9aa8e49a76e34ce731b05fb5cfb34d0fa4869092448d23fa1e4edde2d49d6ba8b4947887a8a44a3ef25c8a54d6732505794243e76efa3a5ab2ab68da5e27650ce66651cb56b84fe8f39758564934b9df3b16a3aa85c699087b662ea4629c97a39af492649aa82a6ce4d22729b26469a5ca73b822a2a72b5c9729d261af495e4994e51996826543a3a2aef3ed5ec1) (k 8 17 0x25e92c5472b14305452b6322869ba56abb05258a98a4654d99bbceb12b498c1236a2a569392a422b542e309723747939a662896896d064e9dd1cc50c1a49273165a49a76e3928628ef2cb274ee4b4712792abea198a87b8e7256d4708fa388f24dc69dc942774792a5e999a9495a4b90811b4b3a4b32284af24ed25cc6c8dd0ca0aaa92a64ad292a0932c112b50d414fd3b48d2d60d662a38c929de25d2f43dc68f2b51590bec1a64bd1e4a9698b13)))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,true),(125,false),(129,false),(132,false),(133,false)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,false),(160,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,false),(103,true),(139,false),(154,false),(157,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,false),(103,true),(139,false),(154,false),(157,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,false),(103,false),(139,true),(88,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4.result

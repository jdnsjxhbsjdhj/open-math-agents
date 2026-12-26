import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H3.R1.H4`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4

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
private theorem closedC1 : ClosedState 0 238 (0x30001005000000000000000000000000000, 0x84001c4008000000000000000000000000000) :=
(br 146
(br 121 (k 7 16 0x51d2b4ec57a2f4326c6ba0e554418bb3bc5c2c37b6ce2eafa2c3494af92f64babeb35b83accaaaa7a7cb5caf4842e55a44a9f17a184e8fa52be52b2cd8a3e48b4ad373f14359a9e4fc2967ea9add4f30cc54662f2d2322e4bb5b8af628b7464c52bc2956eaf922f91555bc852b83d2c35caf26e7e51ac64fd7f28caf53e565da9751) (br 118 (k 7 15 0x156d745c274d24854ab721ab90d31c5196b8d38b96ebb132429124e95a5cafc244b96ba9e57a5ec30a32ac9925a912b5ae5fb2c9b0d786a5690a9e8fa5e21ab95a4d38bbac1a661be4b96b8ad9096650e2e8f936fb13355df2758d78bc1c83a2f03) (br 124 (k 8 21 0x56d05434f49ed1d2b276a1d54be8b52c44ea45951a4a5b2852d957db08ab30cbc9a6b7aa8919e9654f52bd8cfc51d2bafaee8faa6a792ba595b0a5a3ab73fb0821d7724d4b3faa86b9224ecfd4f2bf47b285d274992467b750bacfec20b53494a48b1e3893b3fb28695e4919edbca1a5617fb2ac2d73061c92269d552b9fda48ba3e638e355ab63bcd732c65bec589064e96ed39fd8c2c4ccb42d2a6522348488d33f4ed89c08bc8522095a5e512b0cfd4b5d147a0a7a95a86156ef2dc6294ad39fd5c9fa8e296861565b93a5a95b8113b951766998a2495544882e0a968228f3f1373bb0834cd7a1a96ba9ec8434e0e18abb2b62e3158e50cc334cc56bc0c315ae83a3e4bd5f51d6f33) (br 97 (k 6 11 0x31da665a0e7dd1d0328e9115e7da0e8198ebb0c74860e8bcac52899295a64f4bfa18a51f4450b35292258a04598c8a51a69928d6e40d174358ad7) (k 8 16 0x3bd071de3be1b2f116839df23048a5caf699c623dae4849777c5c4d9ae4e95a5a96226c86a74aa26cb5314a3a74d20c7a3aaa56b4ceb38cd75c8c720cd766adc26caa429022b53a5a89d348d75c883a2c6bc5c659f6b31af0316eef58a1c21d2945d4320659c65ae35caf7d9c64d88baecb5778c0966ad15a9d2d42aac4758b16b9a4869667198eb90ad6ba5e5f99663b356e93091ae8da50cef544b5868e36684fdaf173bd951af0d03b97ed78698ecd5ba64459de3bc8f598d33be423bce340852e32eb25aa0b4ce309d9157662bbc759deb30ad1d4bbae862c7045ec622aedde28d336b9c6266d73156622ea1aec6763a041a5766b9664d9177588b6995363c856ea50a0cfc40c850d2cdae4ce3e9792f35d7e0da2cc5d214bd0d69996718a0e04991324e9a42ecd740a42a5778993358e2fc9b2bc5d97e5abbd62ab)))))
(br 134
(k 8 20 0x51ca39ae2cb47306dcb5e473f23e5a9755756da3ced631ae8fcdc2d6771b05cd1d8eb18b125461b14b56ba3f330b16b95e63cac3356e53d175e846adcf9122acada3eaf50a30c6a2f48a2f45ba14cd274aa214bd328b730f6a2e4992774a2349d1ae5fb0c71adc4897246a0677af58a1ae77adcf92f56a234992d40fb4f45c99ba855d296abd2755d4a8b558ce414b3dada5e9a71f9d91f9b8d74dc34d565bc7e7215f5131e562f2adbbcd397d5426e9caf465ba98642b0a186d742cfb13958bbd6a42cc716abd26e5aabab730eaa16a99adcbd11ac362c847797e1715846577adaaf9a685dd58513f4dcc77dad64cd540e3594897240b157a6b975154cd274c5204bd2eca7933555b84cd6e69aa2d717e9b96ea89af5517e6ba2e95588c5555872d)
(br 118
(k 8 16 0x4fd472b4d3484bd3e45c91a6982b54b212f4b932cf95bc7c9f9a6859867d9f28f9024acbd2b40c5da3296972234b9465d6819752cd65215a6485295952d172f35bc5c9094699a068b87519485595a6484819772f4ad1f75afc4bd334a55345c2ee5e8bc0d2b7592d45d23545294ade616abacbd3314baa91ab3cad0365c1c2b67e52aeaaa96a428a52d4a8a3269ace56162529fc710ff2b2352a14a2a9595ad0c7114a5a962b70439565d9869fa2c8152b4e424fd2f27b2347d3315d5292a42c85f20bb5292a5ac85754653f5949fa764acb62ed7)
(br 150
(br 119 (k 8 19 0x62a574118a5c966fb18e991763a83cdb5592655a958912723ec9b48882952e4b6b227d0911d52bcf9d2251225c92a3515e5519499ba83c8e24c9393e92295c2850517c2b8a22f3b50f4aad29e8b9f656aed2b5292f1022c9727491f41273173ed8a42d2f54c399614f48ebdbec31c873ee5e55d3c48a66aabd15a4fd4a55456aed39a7890a94b92f4ad0a1aed4a81a09651aea514a4093ac58b8695b5552f46ba9532b7) (br 139 (k 7 16 0x4c8cd7988c964311b5620d7aeadc5c99a591b4c73ccea30d02102b730c6b6509dd4881274adac8b12649d66914551ae30cc73cd672cc9088922966d75b87d2cd2b2b457db4359f66b955a56985d95a41adc9759c7d35ca7accc716e479e6812a6c2b2abd8ca94106a52e5c66b93a204af2cd86116b735cab2ecb32bde61733db4cfb0a55796ef35eb14315195e9564c9073ece335cbf18d6295) (k 8 14 0x34d212f41d565315a675a9e71afc056aadf70b9f847a94656193f5b8ab659c632e9ec72824ed4150d4a29ea5aa850d4b79a9461d54c590875aecb12fccb4a8f357c2bcb7799d6bd2567e30cbf9584cc2c42d16a0a664cadc4ad4a2946daab0d8f071564ed534dc4ed4a62b0cab3ce422c52a4fc115335967eaea42a55549559847a42a51558ed71335b8a535d322ed556187dab456a44bb54c3a9762c8cb756d452e541f675116bab88aa9faa7550fb9faa6c55e8fb5049941ce32fcc735d2b2f)))
(br 174
(br 74
(k 7 16 0xcec715e296792bdde8b93f47d33485294f4914669e42c9345c7d9d65f95f2fbd8979f6af2cce32ec4cb1d079185070a912da6f56dbc89b71a327d554a59c96abd0ab45dde3ece3578a89ec9923d0b40ce35f8bb6b96a1f55910457a457a47cd765ac45d96a669969595f0bb2d67319247438ba7e1766597a8d4fd0b8f943235aef3)
(br 90 (k 6 15 0x42cab2ecb75ea2e59bacc317a7c92b8ba7e2dd178fbcd033ec5598638a3230cb1a88af3ad574cd512333f5bb5c51852adc36ac452aad765f8310e25290c9c94a4c8e2af5ebbc799deb9) (br 50 (k 7 17 0x5c932b708d26d72bd3e448e7ea19233a56d9d93b8fa6658579978f335d3b54d4f58c2b54f9dd1d4b4ac6bcce422eac28f32f5853092258de430cf3309624111fd2b3a4ff0ab918e5b8b77ca2672121c293ab93a56d586824bc31d6e589e65ece63246652a50c741ca0a72ef918a1ae644af208aa52e633395062e41d3f5ad0b51c35d6e81a175f233179985fbbd03979173be5365) (br 158 (k 0 0 0x0) (br 34 (k 8 20 0x4844e9f4691e6b92c2a7961a3a5699961264b095a95a26a222551706724bc89113398ca52256a0a7f5155d1740d1f2a3332be56ac6a3a9e99a5679c845662e227722890e4c9e65ece4a8c6529c2891a678530b39266859f24cd05290a1c8d3b52d3390d8519e292b4cc97ac3514e4a8c65292428c9595056b9ca5385da93f45d1f4cc4bc7d4cea361485290792c481226a3196472a544a8cbc97ce41f489206a29ccac9cc8529aaa94a8aae998b33bd339ca5216677ce5298c83ccb15299b39bcb2365) (br 170 (k 7 16 0x14a7483e98644a9444ae65f5155c979870352c8398e5b9721365bcbd4ab6ce431d3f4bea2ab8b916ea59ca971f10b30ce9a38f9224e0a968254e73210fa52ca45c9414e52b2829cc852952afa2502054a3ecbd7b32ea2294f39c9514e63e5053990a5235) (br 178 (k 6 11 0x2e459224e94bc3e4ea2cef277a5e998f91d4ef4cf0b39282296664ce727494f97d449785998ea59cc649ca9729) (br 194 (k 7 15 0x4fcf945d0319a5cce45e932799af2b46521133a0a3e0f366c9930e862e6835155e463bc8f9af41046b1289a0d1ccdd3d2b0d3a0a9f33908589868b54d3f4acb340c5bb1c45d4f47d12f9322bd9c88b97b398ca52a5) (k 8 18 0x15b59e4648ef3391395e9f24c96f2f4ad21173412828ba5690d84172bd264cd3e67391464bcac24bd2b3aae222e8fde45ea5669e445ce3f6d9c8e9586824ec95ac2755c469936b6ce54190879ce63223e79ced4f14f9dac3471df2b1a7331594ada641ca795eada1936e09034acbd3e73a22579b6ce44bd334e6f22091a449d24bd33b0adb5111740cb331cbd18673194a74a51d2b4cd752f2cece54146529e28748eab8d44b68b35b9e67cce495a83212731923eaca9e95a664cd1f5b5799c9434cd3923489a8897ce63294e976aa52c290b228c8b93a4a8d8499db5912761df2ba3a6647e83214a4a8c654b95)))))))))
(br 178
(k 6 12 0x3e56e4acdd5335d033bc54502a992ab8a072f1df291de9f8ef2fd6617e6bc0caf172c7618c72d497a529cbbd6e7987dcfc66d2c31956b5abf337ccf517)
(br 182
(k 7 15 0x256bd1a4cd2642bcab5e90735d335b857c1cb735d861af1f4a52b79b142acaa3ccb72f461a8234a358a4893a1f28d669337508720e935e8ab9ae95be5566556235de6950ab3bcb74e9225895a4c9394ad294a9514a46196279c849ca763be3695be44ae43710d77ca165896663a554a1a6819d6bf23ec7132b751c8f9f694bbc53d9190a7294c1d7a4ad1f505214a72a1de7caa71f4849ca4329bed5517)
(br 186 (br 139 (k 0 0 0x0) (br 170 (k 8 15 0x2cde5470b25e9731f4dca3b6b2b1aea3a5e9ba571b58d5717a61c0c2c32f2c32b1131f52895d483ecad1f5f70210a2c8fad4af2bd61573510ef41ca09516196a4ccbc5bc6c9fc7d7a23695a248f984d29a452a3e4ca45597c8acaf4a52acf34ace435cfb30e7ea790b0b730cbd528b21f4bdc08f3294bd5cde40fc252be8924c417054a5ebe43487235ac6b8adab5681bcd66825ecd33be723ccc39bc843bd5f5e93a4a98ac08d2de861af5412d5733d) (k 7 17 0x1868d3cc2acb71a54146be5950cd2e51a488744d972bd174559664e9322646196e8d668cd20922242b8a345d5c8b9236915ea145c97aa08c21a5f64c8942dcc3604814851a488669228d4297a2e8d43bcc718ebd5599a5c94130d6e1446057a34a455e3ccb72353a5502d5b8ba4c8618e23cae4555e994468d741de64c87da8291604995ea54615863bd855b97ab5))) (br 190 (k 8 14 0x4eac4b1ae23bd76bd3cc66856b345f9de911a4b94286697234a148a2f4b73ccc326c6557a669e6952ae144bc6bccd232668314fac99b397c8f92cd866342aab295234852e5395e92330cd7488d779b1477986568c0ab2ef5b85b973217985baed393cd7ab50f342e7e9db1a5c4f9a889ecfdbd27eb88b15cd465e3cc2f4f977b12a8cbe7223f3d4bcc0d446b96e59d7735cb7d4ce6362beab156a1a965ec2c6bbcca9a96a1a721d3815643bd572a872b9a0adc8398e2c4d36bb0e420d23eab2ef27b2194d5569) (br 170 (br 94 (k 7 16 0x9fb1d07216ef2c6b78a79f661954a51f4472d6a22d4c36467e62461b4a4cb4cef546732f0fb7c93b77939a58a796b514f5399faa71f26e5a9474dd7e3ad4334e3e2ce871ddde1e6699d66f22c992d56f1b0c338cd3838629a7072d55e2fe3e10a408c3412d56e2dcd342d8f212a2322a8904990a4e952881d487796339486b329) (br 82 (k 8 16 0x1af2b31cef23e056d056e61a2dae30d4f838b726d0b3b885b0cc51a6b76381a461a0a52b72c5df2140c818ef31d034ac89a887df05913a65230cc7185a0a521a679de6b230f1ac887430caa4eb1642810a7a7f2fa8a424ad29089a1a9ed2af7216192179dc4978ef9587b8f8c1cfd5734c7b4ae42488b1c851b31b572f33f16aceb0ad0bb2129326b6f3515868216e62ea4a88b5c4b0a8925e90a57919cbe4859e64ad21095625994f2c4fb2cc99d298e95) (k 8 15 0x274f92c42ddf258ab4990d42adf27989d5bb1458932950b916eb505435908ad265f22b6e21de81a74ad0d2ac9513bcfa5cad75a24259b0cb73cc448faf96283bf5a32e42b119558932f91aef34a8b42b41855a7493242d96951aeb5589214a48318ad72bc206875c64294c1d2f31d864852b18ad7242af47de6045c853b41184c31ae4bdde25f957cad4995b914314c72fc655595690231ce334d0a4a9224c96af95589ce145f9ae65a540ab95606a2f90b5558b585c85621af2179894a728da5eef02b4aa5643a62a2e43411842829cbbcf390ad413a58c8682aca04991724cb1d6e75))) (k 7 16 0x66a349111aad15679ae4619364acef5c8ef2091b48af44c8779368ce556235de60c741f2ad4922d6b8ada8fb4cf4a550343ac9b2a922855ea54116a0b5d2b20f2a4688332b4f505333ed7a1464ec1caf4bcd7618e33bcd75b883a6ef94ade6c512bca8b33ed0361956485e65e56130234ab2ef5b881a42c33ccba104255029c9557ab5)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x1000004001404000000000000000000000000000, 0x115511c4109400400000000000000000000000) :=
(br 143
(br 107 (k 7 15 0x1b4252249125eb5172b1172489545994646d72639fc1b697ae4a0a5eb531e6a71135115252957224aa563a348b8a0a8ea34fcb534ab1abde628d412c5d62aceb8db144edd66da37271358793f7988b20c9328cab2ce665cd0719d4f8dadc1c6daaa84a93eb1314b583b2c4f9564bd1b3ccb745d4a12a59cec9dd65354bd17588f346d174dd3ad3) (br 117 (k 8 16 0xbf31c58865a5c83947734fd7c3049946cb62aac13450e29d6638b6c1a260a1c6f468d22fca2b056214abf312a3156b12c6a2d654b3d82353260b1c4c982bf6d8851d495294b5494b99c681ac73549d3f472ee3891a2bca332cb343ca72fd8a0c5257127b04bae57e579a6658996092a5aa7c519723056d34db64aa366af32ae2c5592fd4bafaee2fac6b15255153527e8e16a629a6a3564acac4bf7981633534d3ec12fcc76dd0438a4e69a962554b14a5ceb51a1a69543cbf36eee18aaf2ccdb32c93972bf34d6217ec550cd3a0cec36d8252d8eb69675654b0f3579c659982b1629a717) (br 147 (k 7 15 0x58d1b0db33e0651ae671ac68da1c679f46da36b91a646db69110fcd8bf3dcd336d0f588e346ccb3dcd343cdbbbcec3e9225267616ee343cf736eb2f908da876d2c759514589f4a5245c6344e3314c7304b132e0636cbf38e1f47) (br 92 (k 7 17 0x4f95e4b93a4ed82f30914acd1305e6b309dcd4ab2dde681afcb1ad6ad95ba7a869da664bc9995a3659956cf0a2cbd4781a76c70bf5bd17155a0a2e58d0c26a92aaaeb35a78d12fd5e175a7cd5174bf6629f3523499a36b7d48ad9175569f350b1a7d0f3e4d4a1d171651d351c4b7bb93545d41b68c72aad14ac7996ebfac9775052f2c676db) (br 157 (k 8 19 0x58c9d2cc2d26aa09674528a3c9a25513a4c9a259d646398a5dd2f505a11a7ad2aa2aa551222439309f217f774bcf93c8d35895568932a5145d28d3b190f4e9662ccc72fcc5266a298ed3529a45885a31d0f348b52a89918c79554d1a28b1264b3346b21a258adc712347995659b143ce8a63b4d4a731a6529f4319415652f1ecb15b865b049d33cc7468690b455515596287118e8d0f2128aac552a1c579667b8c5639a2659173dda691) (k 8 23 0x1712c5775645f9625a98a5bcbc2247120ab258d05470aacbd1751c66c7d2ff12d096aaaa2ea09624cde4d15254a1a662a8e9ac0c9ad6d4b08d2c66b43a2869b16db2ac8b29e62a6a3168f030fb1bd491b50d5b1f44d606ada8745bb8a2a24c128a3e97e22687472835f3e481a86ada8a8dcd4a5c5eda50ca2cd4f94bd17b1858a1d632cdd9132b1ea4d1acabc6296a688b12d4c51a679ab69aa874513581a37a967c688d134da54dd79a2e2c65ddc65db49a9f2a3a2f630b3c88f3d4a9e68d655e91))))))
(br 147
(br 101
(k 8 18 0x2eaa2ad2add1d591ee99959a88f7564d138cbfa3d7c3dcbfa38fbb59511c7472febe18aa2d1eb2ab18a5aa8ecf0a2cd59eafd4cad98d525315e55b4cebe55495514c52d59f2f0ce289d6ce848ad4451546253a5a9945a93285316da274609622add5553e85aa4479264b1214c5554ecdd4aab46b22d4d198891122b5314bcac68b4d25e2bab6998516e6a38f6b12fcab2ddee2d59e698f76b9b633d3f718619dc652c661a6707345f61ae83a44656f46d9eec69476d34e362d4b128dd73b)
(br 129 (k 8 17 0x58d3f1474d61e0d7d5dcada9e2651b3069adb1562fd8667861cacadd3cd1a6dac30e9eabb22a2a92b4aaaadaa22c4619624ca944f98628b42551a42c54a7d1b67ba4499d169b5f15667a9a2ab354c8ada9ac326acf83d64a4aaa33eb6a7862a947d514a2cc69b5319e638c734cf736ccf2fd2e1ee7b148b1da88f304aa17f532c4d659c5c912a327e57a1eb136c9990a51afd868dcec609725554d515355f57528a9e266c33dccf36c58b8cce30c63ae4c12c4fa26cb3aab3b1314cd32db5f8aaa638daccbc30cab20cf731c55d64db3ae9eb98c729cf77d8c1314b1718b52e4c7344c13168747) (br 87 (k 7 16 0xc72e6b750c0d1a6a6a97a76a37da865fa1e1a3431ce2edb0a34bd592c5f65cd3b8797ea1aa6679b6c32a6589862b33b26e5e30c9dae72f7d95b3ed4387b8c5292a4e98a5886899eb72462e71b4c839b657d175454354ee651d7b1627ca8c51ec46dad6771b) (br 157 (br 52 (k 6 10 0x16abf31cc311a5a9324eb04c516e5f88b619b669ac47da366d9d6b929292b3aa6afa525255154ddc8959a614922bed554dd08c5516b2a5) (br 66 (k 6 16 0x2d5452445a8b5246eaa4a4ac88c34be9aa8b1a5dcc34befbb90845e54d52adaa291a48a64448914ce84f9091629324a93a5a94a244d1264b55d68b59) (br 38 (k 6 12 0x4d5a15368a4897366c775cdd4adaa2d095b546eb5536a5ab5ab1a9abaaab590b52954dace7455455314b15c8fa2d45552955acdf45f532555255d545588b1a695556f4379) (br 31 (k 6 16 0x175685ad534b6ab2a6e746787b28d075fa7e978c54917e9fa5fb9236839d7af25e9fbecceb73a5095d298aa4917ba8a52464b7d13f18a93551b70f1b67198e698d72dd863dd7e77) (k 8 16 0x29a992a3a13e49a96d56eeb5927ea3aae32287db69a5b575496fa4d6a22c499346b3b9122d0872294914c9f22fb75ac8266de6797e97e45a512facacf7343cba98a92df7725b172a296d6b4652db3553562dc8b11c9915d5f349087547427cafa545559aa9a0fa8f18d3f344a5497722a335173754973a2c4c12e6925d4bae84f95f53514a5ad345f5124c9a3b916a3292a5298a2e66a92e7458973492d8544d572b6a8aa695b57d4d544a6aead0d643e4c39a983d2aeaa296b62db4acaa38d16a62a4b7ddc87c9336d26a92935d098ab926ab692abeb1a629d9bad673a2aa3c98a589836d514b9a488c7b9ae3debe3dcc797a7e3ae1e5f89b38cd110f4bdf671a8c9fc945b92a629730719f1b264b631))))) (k 7 17 0x15b4ac8ba0f332a260d4cd31c669986bd88bd4dd64d5337dab61b675af6879ee7da86adadc3e53b2525e26ceb8ba9a43b0421dc6a19f675c1cd218a535623ed72b72a63ee5f07172a32dd248ba8e978bad1d5f54cada672f2b6998d2f92daaacd6937316dba94a294639e4c53064aa28bf2acc71f2c5304952d45b583451f325ab9252d5755b54525eacd5ee685)))))
(br 139
(br 157 (k 8 17 0x1451766da367193146eda9b24a4ad33838ab2ccbb33cf738e36234b1608695c4f9e0848a3c55a1458b076646ca992695baccf38ef646d59b6b146854d9784cd76d724cab31ceb36cbf38ef62c42fc9f531f671cbc3ece397f14499565da36318e6999c6599ec92a9ad6ae2ac9972e5d59b2c6dab71573dd0f46f061c75336c6dddcb1c699b2c4f9a3d0ca4b4ac8ac2ac84c96ed71c6c52fcc158859a56eb2fcf73ece3cd88dae78325d335beef3512542a5e1ad4697e97aa658a949d3456e26d82d3) (br 164 (k 6 10 0x4bdc4a2869a6b45b1adaaf1f636d2f4cd35a2ae44d5f62dab741e66798b7495a6d72ce6da9652cb1d1e6a52cdb99a4aeb0eb3c8b93149d929825a83ad822fd725ae268b31) (br 171 (k 6 13 0x4cd475e69ac4925d6cc49ad654f25626b4558d5949a66b91592c58a688d2638db2c58269ac69fbac928f9314b5515259894b565d68531abcade3ae4a3ccdb34e5e2c6aca8b839aa8eaf) (k 8 19 0x9f98e69b5c5893fbb9554ff12a9ab2eb29a6296a92ab3310d358df617bc6af2b1d3d3f167478d83e76a551ad4746e962c54760e8657cdb4d450dee67b06b7a8f4f27ea1a8e42a6f6d32ea3d8c4a953a59b658bac97a6e7ba8f592faa68f331ccf35cd33ad8a5aa4aaccc6e612268979104d14954a2e7894d7534f0b5a798a92a6ab91b6699e6a5a876d1476d92a589f6a5aa6eb1a65a98a92cc545ea85ee9eafa7ea3b071b0aa35a8e8daef4b28f63262c1a8f430eb53d31c19633074f4c6f230667d3cd74c71a36ccfa3dcf8e4fc9fbec2f6b9e356fa7a7ea3c6caca8b43dc8a7c6c97d8cb1ab2a7d2d430db34e9e34eeeb1937ac93f56537495d61d6c52d52598dcf5614dd288929e791558a92a956334a5aaea9adb492a6ab926eaea7e5e69aa9bac9ad6436d6a92cc73aaf))))
(br 141
(br 129 (k 5 11 0x2bd865dceccf4fd374bcf720e679ee26c8d544d33e85cb3e874f0a6b165e5aa4b31) (k 8 18 0x16e68c1d5343c92cc42d44daa2469a67d5bd4319e9e1725d9a67d2c6599b63b2dbb11b6676b8d74d54151d3f12b074ddd634b2f534b56d525989354bd47286b7d3c2ccd1a3abea08a3254db9abad31dc87d19c3ea86b78cf4f30c9aa82a3a7e3460e9bbaca696adaa4b31d5833a86b7d3cb6a9ed70b136e9a41e6aa0bac5aa4b31ceabc6d9d616fb9a9e75adc3eaeaaad445b61ea39ef3527eb78c31d9d6c534dae29e9f9eed74bece176f71ef4f25f674d8eb176a7b5d474fc6db3d661b667bde8614a4d986cf718c538c38eda4d94ab72e4d12ec588b171946c313f2bf62758fad71766bbdc7b8a551b3e0f3b1b60b52dd5e67c1d2f34cdb1221569157bde763536f1474eedf6d13f9da9a671f67d6b86196f0735dd60ab7b9d6c549662cb))
(br 151 (k 7 12 0x3ccacbecf71e6af9a6bdcec850cf34cbf799764d5b67189abdd6f7dd5c6b986989b61633b4c5ee71b2c41ca2aeab0b153557f06182c513b4e9835f34f1b031862be9adcc62abe9ad5ccbabf4940e8a2af5f2aeb71c6799ee57cd6b23ecc315556d2295aae5bd7ca4decb0af2a495bd0b725269a7cb16770f) (br 152 (k 6 11 0x27e9bbec9db129fa6ef727703031559abbccfb6b82fd8b4d29bb518a65d4d597ba7e4fd6a1eea7d368b2b) (br 153 (k 6 11 0xf73ac5dcf954dae5350aa7d5cb1a8a719d67bb2ca29d70314fa486998af706797f715158b079d93b7c94314a5257265dc56154457ee345a394f162388aa62b5ceb33a910931b703526e2aaae66b25) (br 149 (br 101 (k 5 11 0x2c5e6d727ea5b0cdb15330c5fcee0e9b9ae63bace31870307f33daef7) (br 129 (k 6 12 0x31cf733c18abf838bf2c61e9f86998acf4fdef3b14f4fd0f2467661dac758839a6b12fe775f16a62a8aaa8b5516835913b87907afaaea7ab6679ef350c54d49bc199e7baa34d) (br 171 (k 6 13 0x1519a8b0cd4f3a9951a6977495072d90734b5d4f151a695b9aae49aa9aeb15b5469a7ca142e59e9fa1e1827ba6c7bab2c534f1a3dcc1b793f43eb61f3a51627cd56a33b) (k 8 19 0x87244b9518f660bdce30bf7bbcceb1e675b5ccb9ae63aee60c3c67a1f071a73f10f41d3f9d9074dcc7758f741d37a295958d45182c33ac13aa3264c18790f7ba7f3b1889fcecc4a6f451ae4fbac3cdae619d63dd3f9d8c7561a67bcec2ee0eeb2eb450a33cc996b97241d8643cf34fd0729dd631c7887abe83a7f3b1e6929464cb5ceb14660b0c4fe76265ae618d775e3f7224ad720e79932bba4ab1ab2a520e5398eeb14660b0f3a930f7ac96f56e8ab19d643c314b12e546f74953f1766397e67c1c2fdeef31d6c19d9344d5e6618f64c982234c1494f317e67c1e76690cf57e1e7ba7e13660e4c7b5fc1bcbf7b9c675abe26cc587a8c7bbcc63a7eaf99f079d9dc619d618e5f96a629830f3cc879d7070f25fcfc5f98a60bde7685)))) (k 8 22 0x14733cbb8cb54549b18a3a82a4bacc761d5558e76af93bad85facf3bab85fd5c9aaa24dbaea6141519633ba794518aa7947afa6b3ba5c1c4d4ab2ee760b12debe629a69acedf6a7bdc5885b98a9aceca9d3c62d8e0e4ed7753def3f19751d737bd0c7b9e6a3cdc4ee8633c628551ae8669ced357b830ebe9b2ae48b145ccd60e17eb390ea0a76eb9f836e9e57d7ba29d7419bc0ca78db1c7495168e545492a2a7a8aab8b93069347759ae52cdb18381971a4aaf4f1d77735e6b0f)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x4000001404000000000000000000000000000, 0x1115559c4109400400000000000000000000000) :=
(br 129
(br 137
(k 8 18 0x10e238af671dc5d9269765c5496650d3f2f675e1d0e2f262967774b9433172e57d534ec2a6ab2f062cbd8251996bb25f2b166ad50eaebf2d2555632aa56afe5e2fd63bc955a994d54df22fca6d552ba0c9c34ca29f25297236cb354d5ead20c9124e49d436099669d568227aa2afeaada54197c7ca282055abf166d12eccab7ac1b493b50d695c93f29b6952f3229eafad6a9d15554b54d50c5f9722fda25dda7123149928696b070234c5c6aabf1c675a7c910bf54a864d98a4b582bbbc85990ad33edf23049f2fc48d7c6097ed3b0c5c549726098a698a917e629825da7c65d0465a1ebe499571572ada73f52d271a7434b62e2fcc52acaf25656b4e76f70bb6d9696186895369182991a254ae4aaa9b9929aa2a87890a90b72aa29722a6d22fd33790bf549a3619785a69b5761d672bca697e770c2d365ea1c9ea70f)
(br 117
(k 8 18 0xdb26e4ad8f2f27ca74fc1466093a755c487618bf4ddb62aaa5cdd2750c4d4c550d7f53798bf30460692c30a95257e60986db2669a102488bf314c334913691995fa6428ad24cae4548a9a893749cf35c9338904fafcaf3ea8a489725d98662de4bd84cafcbb2e4c3a8a6a62d847d9c6959e6a6d265e0a353d3c61cae470f13e5595593a862c69cafd3d13e54899559465395e5261e9c93963b6e6a26abf344c5798c1292a093931db651cd4cb316463cca0cd5433165f1f14e0db4bc9354aecab172af689662969daa42455754a932f638a94bd8231c56d76db18279d2e6a9392f2ad8b17)
(br 157
(k 7 11 0x2e6deafbdcaf4fd4f29ecf132608c119e7b0f7af0aad34186b15e63a3c5293a62a1457b06721a6f752cb4ac32f2c52225cb912e4da3caf1eca55d8e315e48d0c5c95e48aa44e57f2714a48b4d5b171868b8e3678afa6abb15f4333def1b)
(br 147
(br 143 (k 6 12 0x139aba7f691ef55625811896d99f490a5515b619e6db45994d6721b63dd3f5f23665b3eab41057b2cb914665b3e82f30c733e82f914979af21b7552c4f3a09f353) (k 8 22 0x5469aa0b0d5f54ca9b2ce315a41b6c61afe579b6f327a6db3cf713750d3d13d51553693838926e95a7b996146dace9eb0349a68799869b5ac71b6c5256b54586629b6fb9787d306af9e667ae455572991c69b9f76929aaf99e479e7499a83e923359cc3c8798e3ccb1e48c7e8a8a11e6893256afcc732a4cb04b1b48af0692c692a551491d887d13ea528652c3c52ab5453cf724d57d069b28424ca6a58da5722a7655153511e569e749d48d14d7424d54d0db97d253f4b7322caded0c52b42cad35454d43cd0eb19431552d6569b49c88a2afccf31c5f96943d9e63ae46396291c489f287555353551460d24f3c085cd9545534878cf4795a609e749bc896a936324463ab5f218e60b6cf72c4bd9566dafe7317))
(br 162
(br 97 (k 4 7 0x12f4fcab33c2935157e5e4acc533d5f91a9b0f) (br 92 (k 7 11 0x29c974fcaf99e4c8a9525798fcbc3dcbb2bda22a55157cb89a299638f73ecc7628913cc9967c8cf91a27c8bf2b47123cf3af8791fd3f22cb89a2af30250a468612f2f2fd673ccc48a2b897ead548f362c5c6399e1897989156aa454a363f41) (br 77 (k 5 11 0x97966c7176688d157bdc2b58e599626297631cdb3ccb12ccbb2fcd157c5c5897e5d98a3455f0f) (br 72 (k 5 10 0x58aa53932220b44f918e6286399e62d2d3d2c55234c56b52a968847c5df2af) (br 67 (k 6 13 0x1944f50433cf62971fa0b2e506bea90a93464648ebea6a83510b18b95197d0cd328231cb133cbf2eebe38854b1ccf3451a15a95b1cb12ecbfbd8b14bcf9536861a323a892b45da6a5) (br 62 (k 6 12 0x7ca243c8b2b48d29ca927cac467d7325de627d0aa9152991965da84153a910a79266e22a6821a4992eed218f2345d2fa49419c9f2a5) (br 57 (k 6 10 0x28c5693e95a1ec725e8ba1ebf314549a6629e447cb350cc52a48f5fac45265e9ca82272c734ccf3ce4625ec72fcb133e2e344bf3161eaf) (k 8 17 0x71176a93140f242b4c8d1c4a93162e1631748d2f8f89787d8c4e682292ad25e2e33e465461f4f0c797a7e678c5345ee14ed7d0c5694a50962d31323c94aa919e59a344797679b162e2c462c8c59a6f5f2f353099549a2a4cbc599a3418f83db2e53aa453d0d5f3161eaf18a4688d27983e285fc5d23698f6234ca344b1a089922469994c51692f4e54118a5d9a667c8ca6c3c698e22cd1a54af6a198b175292c4b8a18d6bf12cb3428b32fcb147863916893455a16262a24791b65f94a588b14685fdc4f2a902f2c62e32e4632c8a979674915258996f914a67956d15795427c93569491e4f9509a223ca754932a094d1667d98b230db91a5ea0c7c1e4f93cda64b9522febe62c5d4a5f17e5892e4e57619e5f9a6a9344f950539246beabe7caa697d255e69))))))))
(br 97 (k 7 18 0x1670bcd8d8f2f4fcab98ea7946cf0b8ad3370c1ae549a7abe67d5cc79a8afd3d9f33e461b73759d2b979695e4a5a68a7d25a16459914953ea3891234bd5f5c95f344d3610afd3e6a52599626477126aa7da579ca8a59e655e9f3508757e9f2326e95cbf1629ebcd457b157a798f353cd4dc094f26abf2ccfbbbc3d1b) (k 8 17 0x169344a91e4f918a589a2656d258c9f5fd5563969163818795451a465da1e1fccb2ac7e31d0f2a87f28e3643d2e7d1f2a4a7245d1f273a532b8957cc550ed246ef6344c5879a450ccfa09e6af98a4cd5f2bea4b133958c6db3f553ce6a58cf35265e15262971a1e34c0ae37b0f62a47fa187fafda49aaf656a87571b63d9c659976c78b8b197656a56c70b1afedb4bc8747a56cf3ce462a61487e2ab6c53aa6f357c6dc5c63932589b723878f31e6cf286af98abdaaf1754d238dae4799563dd9e7198e1e659d05534bca5ab65d957170cf8bc6c9aae27c935a0c8d0f57a442fcdb13e9c95ac743c27369526e61f88f3ccaa4b95ab98b86dc3d17919178da6cb891750672a88a1abf17b48bf2ccc52eef6488db2ad8e234c551923878a4c5cf95452f23e58d04a899ea0c8d72a5)))))))
(br 135
(br 143
(k 8 19 0xc4d153350d3706de268b476e5992862a6adac72750e8f49143b8cf4a4dac51f12cc870a7f47a4d94a3a935f0afa874535ce13ae924c9495d5721c3495973215fa2a8ea1d2565c4c8c2eed2ae595245d6265ae53d992abb11b6bbace58ae4baa65c238589555651d66b9c3751d7b1a4cd4679b61f675d8d5b50e8e1d6a4ac73f4f5450db3cdc236dd66bcd6e22aea1a9335b5949516be1c335666ca53d5f50c75d25752beb8a7f452873d22675d96478113f0e16db1675d14c75ed434f43ce4ea19d749a3ad652581b2abe525455964779177315d62af35939ae28699cd69eafa8a516473928a4895e93a260c5799f7271665fa9279bae6b69)
(br 164
(br 107 (k 7 15 0x3db6cc333d6b1c24d99e234cf314692c5522b47b30d8e5ed4359c8c67869a69c3652466d9f62155b4f49ed36575f1b65998e3d95a664c6b32adcad4359d3da6d4c48d336d8b90e4a90f49d5184f572a33d850b6c53aaea95bcd491aa6a1a66939d633c635355f33a25b858b3ad456d84e9c2db3ac819aa5621d5f5352763cbc385274d5433d8adcc94e31cc52b5975be5717) (br 162 (k 7 14 0x297895454349c3dc6333cf3a8957628f733f2e2aedb2a4c770953a1c8c27a7ba9e46abd7c33e962d6e333d7e2dd2757db62ecc136d622968d1a47b2bf8954c6dac7564ad2350dee3acf7cb893ddd6b57d531ee6de26b62c6df1719ecbabe22f8f1c258de55f18e93abe7ba7aa8a5687ca8fb2a32b5f55fdc8af97757ea2877445450e7bdbd971e632e3ce294ed795132de7132f) (br 117 (k 7 15 0x8528cb72cd2b10e5b8e121d714f89f409169592f8b966c102cec12754e7d95e71cd52b4f85ccf54b59b0c2a72a20917c097252b4423e9e26d17545355992725e56db1394f52750e8e4f5434ae9a14d4f9a26dae4810aa36aa4c5274af9a871ddc872874d3ce5ebf) (br 147 (k 6 11 0x9799e618cf68a562c62ee3117ad83eaaf5b53cabd9d7e30379555c61434d45e56db0b7608a3acea5b6d2b618af63bec679b668986f3) (br 167 (k 6 15 0x3145994252ca154ae423d7e2ae51a3d2b26cb72cebf28572db059afca72dcc579a96136db91abc579664ccb320c9b4acbf6db0cb3b1c9e8a52bcb9598b92bd8ae328e9aa9699a56f7) (k 8 18 0x5f99e5b98f772bcc32aba9072328f69594f9f26aa389abed2b18ae318abfbb91e5b1474698617e71e3c651b7574aeee1926aa389abec8f38c91a6b2bbb914bba5e5dd5f4bea250e8e51d77b793fb2a1caf9575bd654e53fbbde43df024cd57c68c88d38142d3445d354feee95854a2efb23c9b29cbf27f5b4acb6545475950e55d3f606f26058da6e544288bbed2b56c8f15b91a8f812d891aef51287475bd65438fb606f38b0c51f50a50879cd4b750cc5348b728c5f8db48d8ea923434b140da6954ac460ab454a85c25352318e2fccf54b853617e85314a129a91b0d4a4d53f314b750c9ab855e635751b4a11e6569825198e49b0d7363))))))
(br 87
(br 156 (k 5 9 0x91b89a22e66aeb2ee4593e63a6ae11a32727e63a2e68975685555466aabd3cb88d159ee745) (br 180 (k 7 15 0xa79d6afa869397963e8b174f48b8abe15b614f3f117aba8adb5498e286eb49d13515a32f1b65998e4c87197e679e73f45c3d9624caaedb31d522e5952e28bd15c12c9910953dccd34c7acac084fa5eb96a5955dc9113ecbd5d3d594d2e05d62ae695942ae05862cadb3ce4f35) (br 168 (k 8 14 0x4d5532cca6aa6604a3d5e6adb0cac733ac0e1497aa6d109fae4a14f6e21543d274a19a899166a11f43e8f49d154b22e23db6c9931cf268e640c3712c66a68827573354ce24c4962b2a9a1f4e19aaa66896554cb15388d54ca75c8791f49aa7a8d132a7cc891a5ea9b6c48db67db1cd1172939c3353d92f38448e7e93a6e9ea5e688b72643d2766ba9135b893270e66aea9075d5ca7548a96249959858aa451dc24cb722eea9a6d5c48ee617f4753537abdc470ae24ce6454b0a4f6e27b6d8a7195996058f79) (k 8 17 0x1f4385824e92335164d149c9aa7a4fd4f4dcb8cd4b8d553dd2b7a5c68ac694534b3549f2213a6953c990fa4894b71132b8b5c0ba468ab61d2b7ab2b1ae112fbd98b1349f32a926a688aaacb354f5275144f74ab8acb9954e04d68ab94f7563e6a68ae2ce93f53cb8d153d2e34d35a97cd77218a70aa4759c2a7cd4d12a691a9a9ea6b7149f3266453527ccddc4f66ba96b4b8a6ab1c0ae431cb3b88c1d15552f68d9176168a665979fd855228ea9a2f45145549365bd85a260d7549cf79a98dce8ccb1abadc527b28c70c7488c7538f6a96b5992c291b44ba9a5b0a4f35c0e24385723ea8a2483867f811c2c0d8c6d97e9ebad1318ac4d1552155666ee89cfd4d50c2fd679f98e63c7b195b68b9b32cd1765d43abd1491aa6a2a6ed5a86ced8d3d596e379))))
(br 80 (br 180 (k 6 8 0x1331b65494568cbccc867cfd525c4452045caa5b74d1d69399e605af171b667981265ae35d7236e4f35) (k 8 21 0xd75d95a67b84913146914d45d354f48bd16e2ca80eadbb8b0b4d4bf1abab6226b71d089a9234ad174d53d3687a4d53b7163470e1575cc851d6b555453688adb2a4b357d4d29aafcad1706da7b995d6e335c0ae434922b88c6a9a1aaeccf7097151cb345c58d13ccdccb8971dc98aa92c66ba9f3529a36ca34f66a10963815cd848918207d6d8599b45975b04cf5ca642a68a2a69a35e6a44d71514a68a7a3a8b814d4d1b086d9029ab0c5298693b3c5b952d1448d14c889cfd8d4bd35091385529adc499b2859cfc36b6d2b29e6bcd47b99e6b98aa90228ea52b6d355d9866b9e4d11c365266a3891865d99e2dcf333d5229ac0ae4995994d51458932dcb5b57604d689244b0a176e16255361246a694722d8fa2a7ab2dc5b61c2c4aa5456157149e2f79)) (br 73 (k 8 17 0x36cc733c535524d5555357211e7daa458eaed4952b9b0b1248d1750ef25cd359c95129b79cab845b887598b36188f30c8725db636f1eeb26a228ad548da3b870aa50248ceb59b5c123dcaa7715c88ba4771bc91757d71b0a721b6a9a565a4b240979c2d3495aa72315240cbee745246314fb3cce335d52599332af2f25f5f28a9ed4cf36d9536252f95c4c1724cd454552d43ab98e1699fd5cabb837131c54902c2aaf2ba6848cfd23798cf0db52d72b4bac162555c952e135e6a36c9ab8543514d78be04244a50d3816b891294305699ae05d627eaaa96a1a731754cbacd5c218a7196ea936e2765) (br 52 (k 6 13 0x95aa6a9115852bed14d4c694a4ea8a27572992242478175aee6ba26a7e6430335315d654e4ea7a276927e68aa695836cd197d94b2c5cabd36d20db97a2ea6da712853329194f9a90b39) (br 171 (k 8 20 0x1656c58d4f545165a8e4489a4e1e4b2c88e268e6491a2e1c4d15c7338126ab293aa28e113381cc83693aa95177244d4f1c9a56354524d842fca72dccf54a249b9715566aa3a8a9e94748c9ba8e9adc7725549bdc73219f3557d47534a6a8e9adc46b96eb1c091326b772e34553ca2ea4dc93e4d53258e06c2b91856d95359ea24dee25487bc4d5b46d2338cfb2ce7e8bde454d4d45d817595393a9e89da445d23759ae93971a2a9f3928e4ad3f9782a4995f92e4e9ae569465b99e61b6c54acd17bc93f4f4549a32f45ed25c4d19ca143026d30262e95455490a2465ba8a42aa6a22e242b6cb345ef24bd3545ed22e29ab852753d459c9346094a4b9622b48f5d9365194e5996e629132cca35f88bafca326cb318268966a725dc67d8bf44dee2dcb36b99e4bc2e2551f5b659a2f7925e8bda468ce50a5b) (k 6 14 0x48d4749f12a95a4448bf35d136346b98e93d4561166638e47b5488919e5998e3daa6d29ca944c98929aa1de6e218ea9a8a72e118a31d524ca7291))))))))
(br 137
(br 124
(br 176
(k 7 14 0xa92dcd30854eda624cb75f8ad65bdc2cb5f4ee96b7ac628f5f16e61571afd157bab8afd1d7b998bf34cc32b4cb2dc5b99632da6c48cc2ed6e549a79f2be5b99e7e2eccb196d37bb5c9f95a4ff1e2dd632fee64fe7634cbf2deae99cbc157a2a5eb7698b72b48f5f9f671857d152f4fd3b19f9fd95af17)
(br 160 (k 7 13 0x35d1f3dcbf172688bb35cbf5295ab7056a7ab76b87bd7d7ea926c659f66bb145b8c53dc8532c3f8dab79f92f35ccba287dc7cf7a5a377b0cb7b96e579ae2dcbf4eccb97b4c47e968dd0c5f86d9ef4735c6897ead578db18ad73dd0a3dc62b5e3f27) (br 184 (k 7 14 0x5344e8da2087f55d4a2a5222af812afa52af75244cfa76a9deeaa34d3b57cb289ab1d4ed2284d11529118ab9a68915a67b3f16e6593b57c9f2dcc297f4748dee1525b9dc9fcac9dcf49dafdae35c5d97e6b9f6af12ea39c67dd5c47a873b8bd145968e7babe35e768fccc32def1b) (br 192 (k 6 10 0x147185a3976615af4d5d563276afa8ea6d54369123292262d942b4bf6b9ee2aaf747cd79d8bb27e93b8cfb17ec2b5e2f69) (br 196 (k 5 6 0x5349fda51b49c8d891a967ea3d9454d4dbc979658f749c7bda6e745) (br 200 (k 4 7 0x32b6523693a6697da4b4cf4276aada72b4d) (br 204 (k 5 8 0x8bd1d4d5552f0db5c9233d055e2f655367e9994d5967b69) (br 208 (k 5 8 0xbf4f5ae5dd148da97655548da4e99a5e4eccba28d72b4bb68e7b69) (k 8 17 0x12745d1f3dcd713d615ae7193b1269db5cdb38d7e35d8a49d86b927a5692215aa2a7ac2b5cc331572590abe959da6b2ab2b1ad10d2b7a9909a42a46872ad17a292f1174f9766b8d7baa4f45ca8a2e945c93f3dd27a2e567a25f8d38a5a573daafac28d72ef2b45a697b28c916958d4f75a35c9f287635554719691b2de4123656553dbab1a1335c9174ed4b651655cd36d25e4cb6553ba2f045e58db4869a4ea6b2eb5acf4735cabae7632e69dda68a31eb5a469dd14a6a77699e8a52ea42b7acada58db2a57b925e8b8e33ecbcb4cdb2fccb22ebb246c62955a23e9dae4a10b96f5459e9455fde5ae2af1754d3b4ccb4a7634cf595516fe5171a95ec49fa3693a8e1733f49e7a2bf3f46d274cc9dacb3db498d26697da5a5aa8b48b16d71eaf14748f7242d5cb49564cabe68b2caacee8ba9)))))))))
(br 125 (k 7 13 0x186b49726291b2b455aecd331552d71525a5412a55f271a665bdc659a71f0f358f0a54ae24bd4754d715b8ad11649c7f57adc9732cc36b9332bc57b4e3edb1ee5baa6b31735954d9fa862cb3fb194d4ee5a27d5330389a294513e56b04b32e4bb276d7b48a91a6c1276a5adcb913b69b5cb2aaeb4aeec317) (br 123 (k 8 16 0xd70a955926bf12d24d52bb2462868e5e54b9d9b45d9a624d3b6093b24d7e771ae5fa2c5f926608ad5da04cb1696253fa18a2dc479d05238f9235089f136b71635babcd332eced1172248b2349234c8f3b4947156ab96ea6a8e99aa45c8b9ccaa2bc9642ed52690cb52e8e79a469915732e83699facc4b4cb2e5e6173511c269aa35732e8e5cd571ae3fa7f51918549732d32e8217150752a99dcac4995ea3a56b1a5a4b6c219bb8d14b0a8ba928ad4e057211fa2a5b71c48bba9b3f2aaabcb4a5a56a3d87321a73f535474ed450919f8915beaacc8abcfecaa6a8ec6a86b1a5a2aea3a76a191bbf66d89a2dc6f22ca69982a15cc5de7f1f2bcb2d5d2723f451a6a1ceed317) (k 8 18 0xb91e449cc32dcbb316d2a89642eed26d1ae5b98a6197e5ddc4c295e48891b08b7569626291f4b4af4ec9da5d7e15aa3afc9f59cb75daa43ad3e5d89daa57e8105c99491505ae8fa46314bb54a2c2649dae4a915257932bf9f8579969dcfcadb3a9e27ebf25acb314b959e3eb30f2548c2ae2af2a57228f1f4b4930a94be3e3baa296bad630892a67e970875491fb8abd7e055546d29d30ab8abd9627e4b93ba3afcb75db6ca194224eb92cc9da82b78fa5e0a2aa5439f94696c7d7ed1166628a92e5aea7a5e93cac3467e2ecd1968a94b46d3468a2c2c2902688972bd7e5dcfd2f49c2ed5f45b492357c3f9d7552f635eaaafda4b9d844fd6757c7bc0d14a2d346255f54e8b470919f977434acad86b98b3f4aeaa2eceb666a662579a6cb6e317))))
(br 124 (k 7 16 0x2dcaf619a72709ca56d74ed572868f46d765b831676bb5f98e4ad1b67850d668510b3b49cb717e638c52cd0a0da128ff4b50d6ed76984b54955e8abba4e9dd2c639767912d55e8a9da4f2f1a69dac5f64b53b49cb12e456a8a5d92b2b64e5cafdc717) (br 139 (br 123 (br 147 (k 4 5 0xc13142ded2d3256cf1a6bf) (br 112 (k 8 15 0x11b6649fa8e8da969dd852d2765873365276cca5ab1a975514b4eec296b02666aab927e95a5a4fd47b0e245dcb127ee2979711b71240d1413f57a2a36237b1b28c0aef3f4ed45b0de44ac6d4ed63c682fd5a4bddc5692eb10ad5d92e959a7892872fa28ad6b495ae64295b772569f4beae4ad232ccbb314b963d241e56110463ae455ee6cba56a7964a7ac627e8a48876e217263dc48a55c2fef220ac25cdc4a7e64da11a42d155731e922c66b39) (k 8 14 0xaba864cdc4264698fda48f9a3392361b7694e686314bf7985888b712e2591e7493468aaf1571a51f4e6869591f2bc91798f3114591b496b44af96ecb98967cc12b68749a28af4ac48a851f0625e65b92e609a6928fd16c6b911bb4aae36d8ea2939524548a946ed23ca9395293810daa4a72691a234e93454d8bb34d222ae639324895240de45f9a2264692a5a76918a229a339528bf256919f63eeae8dd0cc50da63add733b))) (k 8 15 0x2dcb92ecd70dab1a8a9d8d333cc72eed21aeb74acf3a49459c82658eaf17c63a8f3f172639769f2931f43851712b2aa42a7895dd6554a6b694e45cd6e79d24bb4b2921b5354ed452e6959e6608a240d269679152408b0de58952539708d72ccc1bb9722e4c53064e4fc8f2bcd79dac418e4b99f776268a0fe57b04a728ab72e457b3dc22bd3f2929da5ac76b8af4fe4edb1d6ab887a286092327516d24b5452b7725a4db5c8a4c9d454b752d094524e43b1ea6d272249f322934549f1251471976799aec2ae749bc854b42a6aae368875be93451525cad2a4ceec32f)) (k 5 11 0xa0b5d1f3ad2719e5c879abdae939d73554c7bcac0a94e67acf2dcb128c9a982f7709d6b3))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x10000000003004000010000000000000000000000, 0x104101d4519400400000000000000000000000) :=
(br 134
(br 92 (k 8 14 0x6245bd445456f39535592aea4d1c5d1510748d4c89f1dc5da6d949ca96126f747ccf6988f926d3a886d274919d53609c9a64251a74899b56e4849da26c2af66d2451b252a2186251b49146b2aa686d29ed305d0f5a6a8a9a7d0ee418e61749936a728d22d1448ca7a77253aa721a4c35169a2e9254888fadcaf2acc34cb945f9860748d2dca2d44468daa2e24908da72ee4368c2488fa46d264a2647d068dca932511aaf1a46a6249916c6924c54368ea46a8a1d49d9b49124c8d9c81a15ea391b391a86d234ba2ba728ea912269ac5) (br 156 (k 8 17 0x23475334910d32298a18ab751cea2e9a4192bace895554e5b68b731495554e5ac8fa534952d525488a3db4c5a2964615554959a2d4fa488c519495556da163b6946a9aaa5da284eeda58ef6afb92d8b3ad0985c4ae3451f51a2b699d1555a6a243dda662a865b543b19433155f2296e2350e3157d235661d48d4ed8416a89194aa9ca629d49d668c5254b54889b5b4d3234fa22f6d2d649b3b892da455368b79) (br 172 (k 7 13 0x36af2a4aa43925a9da5650ca2dcca1d1e476128ab0ec4590654899a5a8da4a8ea4929281a76959612046b986328d74a96abe8cd72aab49249151954a8da268ca495f5538916596a868a8d78b92d50e7652d2d50e562dd7b5b5439192b455172dd6d4ed2305d8591533ce55491f5b8a7522a41d544a8f650b35ccf30c96adcb22cb2d31345546f299) (br 164 (k 8 18 0x2dd2351c2a536486da2dccf36d2353d3741d2f2bc9195e87348f74bd3733d072bcfb3b28e3dd4f36d2f4dd0748c91abe769116a268ba3a85d4a9219da9e494c1de85a98292e24a929ac52370262429164392a48d34cfa0e46316aa9234c534d226352d05a96b14908bb55596dad720e6b96353d6da394f5b6fa1ae695bb0caaada2e92db0834b15655547d60a9aeb03156144d94752eb125a9caaa82dcca1a8fa62e545d115659280f4656289a12a247d554e5608ca88ab2c957d1c8ca96e651b4810d445554b539439555c49d492cd) (br 84 (k 8 18 0x1955f48d534a2892a4cb7cad84b08a45f71a890ba409269194511a3ea1d634849d10eb193b4f5795159585275bd5745953347d5132d155511a4e8c16545d5f4fa48c545f4fa4ca548ba4a5390ec532ab56b89298a36a2a5d157a39022eadb9511f659765f98b650912bd965d9828d898932c24cc54608bac52fab575ea4de9ca468ba18292ac3475ac578d72eb2ab2d8c2ea4a4ca4c91a8f2f0b56b93675a5e19a296125a728ca4696aa2c94eb16a72a64a29cabed352224a97a9b456d59528b855542e8b2952d57d3ede4165bd6b8d73e922c08a8b5ec605d2cb02696f4ca9f491898c5455d799) (br 188 (k 8 17 0xb0d147511495315550268b68a08b452d4fa594c55559ac1062975955959a48c942d492a443da2d3448e3661ada666be1f44d98745a891f19a9351e161134fd6b609ca4899e61d15992751a03a3a8a244b34a296b6d1956e991822ea4a3e8c52d59a4881f68a450af0f68a3e93a652d4e54c8e4114e50d4266266ba54b512a468b4654cab289a30cba05a2892a9b45c08891d4816696d42cd32352249145608fa488925169a92885aa246d147d2453259) (k 8 22 0x693342df2a42d952be8da287557d4325ab742d9a515172bb1b4b6db8911519ab757d0bc4ada12ac4cdc9d5b48719ad09262ec2cc499ab692ab714ea4669155b5451863d1f4a2b3435c5a8cb951dcfb34995194b53e9451855b68f951696dd687d1b51abe99ac106d0b5821151dcfb34b048abe83449a4657a069da5635bc51d65b610fa3496a316266195e6559b250952d48d5b48222a4aa347595e452d465a28aaa06c2a42969d57d66924caada0f68b4dc49228911a554e53492259)))))))
(br 138 (br 137 (k 7 14 0x16e4ce2447d6555e8e40846e26461a56eccaa4617521492355d2db0d64b91854f4b2b08bf548bf4cad25cacc5467e469d6bda869382c952c15a5252b4992e53a35d2f49ec62a559264b959b6c92b3a35293c957254ab20c392a25590d4ad6771321) (k 8 16 0x2be3055e47c9caf95ec34ec8ba774f24ea78c35b973470c353e2f3f0a355c9d4855e488bb5cc7c53e765c986cf2b2564b7a48b1b04b733db68b91743989494ad90860aa53a5cb5c9390e2bd272fa46a1c2f15e4513347dae9d9d693d255223e99aa6a62b32d4bd1f4ce2e2bc9149cb9729172049524e75aa46997ee54e8ceaeac4a4a891ae175437599593d2424a4a5264ea931256d1434d43a4949c495b5912792b3a1a95ab990c1c5cb3a35f0a49cb92ceaacec4fd2154972d792925a79272e49da9e32d47236db93c96924944ce04a7ae559a193f24a97d8d7159d5324ee52b2a29732183bdc4b4cb939729d99e1d633cc193d25334bd3b1d72d24c90986cb8392754cbf1865c926e54867b0b)) (br 146 (br 137 (k 8 19 0x1851549b49cc511f5a62e959636d92d19aa2adc8d26c7bd0d270a9e248d49e3e49f167daaba990a241756524475d4f0444d84659866b98a590cd2fc9f90921a984fabd2d59466c7e2e17f3f58d1b49db77915e348fa59847c9da3abd072dcf76588f9eecb6b92b36c1755e8facaa1d1c65add7e28b475ad2362aa4bc8cd2fdad228cb30cb236cb370444ea45936822cb5a3a3e7bb2c6d96ebf54a642659a3e92b36cb3584da1f4b2a296151459b8866adc8fc9d4390ce48b857adc9b50d2790890b5cc3314b21b6ce8b2af1b765c292f17662c7cdab9) (k 8 17 0xaf19a5cd3c8f9a696d145b9b69695f2713f49ed617481be8bf6d9261b6a492bb5ace49cd7afa9aa2bdc17e40cecd77bd6c5264f3d9085ddae59d4354d3f93a9edb0cd2e45d93dac66a0457d512a68a938f835e3edb1ae938b8d728ad327a8fdec34dae9c94528d72146b966d4647030818ba0645d0354490a068bd8dae2068b9cad33126b936a911f72b142655e2f2d4aa4b254d2b4497261d4424d1f5c9875fa28d33942e9ae4daa472b155f15272d469e4b54b1522fdcb3f54d494acb5953039d9213942bd49659727189faa4e562986d09745f552a4a0496952b793c1c838af32cdb4864e9d9278f86b95f6315f2747e2efb)) (br 156 (k 7 15 0x2d4b6d54e55342db13227b545d0722f9da2850e3eadb1ab6c4d073ec66e66aa8912b41d1728e8f97f13a2849c1d1b09bb688fa264f13aa9cba929a5b59d45d13a29ca44eaab91272fe269b9138fa2e81850e3f1355d0732eab79045d1262af3655d4b2976da7291366889d86b32d) (br 150 (k 8 16 0x254a28a3e54b8a42366a7a5785ca961a6d14755d5138911f50d07818953ed278b8caadb75516422e3456b5991d430d22a299ae528a3ea060ea55337929e83a5612189a9e6763f79a285553444d2b41f2a95c2881a8ad6b2b79536eab28a2de5ca39732a91216b52a72847e8a41eeab2aa481a169eb9521bc8825942eacb45396c359081604aa3e94748d2242d03ac99a304d2154b240d0710765ac2569a660aaf27049a7f9323f2a3a96ed70c1939af854a8248ba569832730ccd72d24525124cd49548b6a257907296439ecac35952582c5) (k 8 17 0x692a559153552f25cab2651d45668a9528ab50aa17475349125c845e4e6b9d7490bb790892a4bb6d20e7da161c952bcd64b9aa8690e5b90eb592a4b9ae854972aaa6f7917359a2dd4234ea5c875c1d0b40c696e5692e67a7289521675564b9aa88faaa9bde559a2924055248fa3499a7519435e0e8593b33472b53969205524d2483a26ccad46696b554491b45d13555721ae9dad5135492ba2d343ec8ba16c2a56925a86044d4493741c4dbcab2349268a72826ad4a19f79d1d45a9f672d269b89072c1d1b45d03a48a688a46d148b9f6e50c2a4927555c85e557524ab552544aa261559d5cd1512ad))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x400000000000003004000010000000000000000000000, 0x4100104101d4519400400000000000000000000000) :=
(br 134
(br 146 (k 7 13 0xcd06d3159a4b54a892868d97b50e66b904b54a48cec96c4d52244cd4cd842953f604994b575336764b626554a3d75c92ab2db8de41534745d53b189b30caf2f657ae4cd2948da2aa32f6bc8d350d0e59a45339d89fa1f976255fa7d245c9325494fa4aa751) (br 150 (k 8 18 0x18aa55142454599a2f192e6bdb128cd6436aa42dd513a9ca4a854b2c54afc15272d649557b3cc31685e4335b9b1b683254a33595c72a2fccf2b2c3312d0b32b8e54d2136548c35199419254e5a291950ca91d4c3454e5488c49d4e566a64122651d5158c852922a2c64ccaa4a79454ff1e4648a465675927630e9e898d34668a515222a7025ecd3466b234d592659b79b09951a64aa3261d6581334264d345cc3acd14250d3acb02669d4b0b82c0c56ea0d3266c3792f62cada69d67625d25e8b86292aa110422d84b0961629616cf22795d459ac8149422cd6532227615483af2ebd987750ea3294a4a98ab69a654e2452a8a66989ac8cd2455f4c94544d5361bc8c0ab389a8924caada66844b14e51845d2e26516495275956056dbc9615e4cd4caa25482245a65254549323698a4a8c35dd1632c1) (br 140 (k 7 15 0x1d73745ca8a8b3b4bcc32762dba51ef4528acca957914b512766697d849baf248cb1b1e45a6f495447594aa8af3619994551d5950d374bd8617261ccc8fcdd2f5662e54d155852f5678a2bcc34bc97c5eea5d15797861cdd2fae8eb2e5c9228c38a92a0f72bc8f6798665146452568a0cb30cca47d15151d5590af3aa8a22ae6a29926e4a94721c9b48cbb4ecaf30c9da476ba2a5ec1) (br 138 (k 6 9 0xa493fa2c8c60932a79f661cec266768bac291c6c50cc111561a49325cccc61a26a7b3231355acae32f) (br 168 (k 5 11 0xa2c8d532da4c9867daaf3b28a87cdc574c351e92cc9724c949276c333246c9a7e5b676a9c6d13) (k 8 21 0x2da4bf1211a455ca65750595db0413752edaa1cce2e8f89f9231b3ee765154f978fb1f68b92f4ef1b1b918a1a8b2347c34e7f1b1867dcec9dcbeea45d1f4bd2326e97972a2dd78a4cd3b47d2f1239ba7ea9a5e9dc6c97a2e975cc97b0f6228b2328b1f27f1b1f73b4bc9254ca2abab394f5b4fb9fa872327f1b186919f73b11730e8a9dcbf12276619944d18a5d1126d32a32aa4e525e9da669f9335dad661d1435e468fdb46286d195121968a0a84a7289f22b358349604539868b84ccbef29d9231166630d2345ca7a772f16d8d91b51e468bcce93611375162e89a7645c24d754f0839ad5d51ce3a2ac2a718938d6e26ecf32d52a1a64fb9185d5234de8b1753ca2a9c5162ea7974c492a5d435ceb328db8954a86998fd6555))))))
(br 140 (k 8 16 0x12724f254b52f28a60aba928c33ac28e5299f49619333b59c3c4965a9d9971341c5155e5c92d2bcc1938f738cc52ecd711659b0e2652d7f51d4f56460861ccd37a48db454960e53ceb49d2530e1f1716b4964ea28bb3062e23eaf0952a68a93a76a51768bbae1e45c92a2ebf2dcb916a8bb5ca396ea7a1e93b2e26db14754e729d8b91d55a609232e6eaac8d32bc912665ae2e2b5735f551919339dd245a8ad4a9332d4ba2d495188ad2c933c11595ae926d22ea393791a7699aa68a26e992b4c12b2a2c5d1b19e264c19bc8c4e9eea88eb5155a60ccc22d7d59d0fa2ac645d5375ce6ba091a3ab2a299495314a50eb4a98a2a54a8b048c9ceb4a98a1d05d6552252ab2752b252a8b5129e999873b9694f49c49d4a6dac75329eb1c8c83a4e9bcee4b03) (br 138 (k 7 14 0x93a8aaf244eb17296a4e6bbdc24552136692e5b659a2e49cc387c949690f9d8136db57b04cb9382d692526daacaa4a4a544ecd2b69612b6b2db24a2de5b176b9274953b395864fc9f33cd745d72fb1f65a893b0d664592a0fb53d5d32aa8c95973f2fd522469da5e9686992b2cb924abf16abb6d8c327cf72fdcb130b726c879da5e31e4eccd2f4b5258b8af24469c9cb944dcb07) (br 156 (k 7 15 0xdb395f6b5aba45987133dc55626b09c65da6ea3a3e44def17097ab29db95f6539863ece58bc1c7598650e4eb0951b6a7647d431054aacc0c46e2ea385a9ef1722f0722e2d64703b1848916a3cfc2f67f2d56e3d922628bfa1c5c8ba8ed98f6a1aa2db898a4c5d8511736e1e45e2747938fb207079dc9545) (br 158 (k 6 9 0xbcc0d2747cbcc4c9fc1c8fac230cc5899f683d6431606b0a0e10336eba5cdc6f249c97a7693c0cfb41e9210f29cd36dcbed325) (br 162 (k 5 11 0x30d132644cd8426e8f9ef1744ee24ade4a95448ba069ba3f59) (br 164 (k 6 11 0x4fd1b0d3a3c9ca79236357b54ec69389134c7bc8e770322e9dbeca9a0636c6196aa51174bc9fba8da919392724e7b24e9166933a7c3c49d6381a2f07) (br 146 (k 8 19 0x15350d1b1a666aea51d233f4ccc88da5086d9b51246c48cfd73891033ddae1b48d2259115d1b4919fea6261ed033ee76a909fa86a5c4cfb46d07a9854c919fc4d1bae91605a994a5604919fc4c7dc6d5249c93ac7538191346cfb598591b4228b2368a52deba54d3cc335c1c6db714919fa5f1349e2e40cfb41e776921e819278b93bae90343d133345c99a59224b507f4cd774ecc53c91740cb25c9474891744d4b5d0792c99a5af2451d1766912ca90336d1752cb6e24ec5f98a1233f28d4a28e5acac4c14b3f50e269dda58154de45e58925b712291b40ca1624da29e57a4f033ed0f30648c4cba94b7954d842259a52aba40d0744d7230b53296d240d3f20669a955351) (k 7 15 0x51d1f5ed61635571866d5c62ea8bed430cb30d61544923dd512e8e517e66c7d514c8aed655b132c28ba4e17f598fa87030e540d32266a20a58ba064cdc4b0b9459bc9033331716d2859a52ac293a4689b96b307)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC6 : ClosedState 0 238 (0x400000001006000000000000000000000000000, 0x104101d6519400400010000000000000000000) :=
(br 82
(br 91 (br 133 (k 7 12 0x72ae479464a929a3a8c4546928c92fb291222521ab9dc43d9e55d43c184d09a5d1c51b50d0e8b8751892f3bc7cb0a9a38a92b48d31857244a844b49238957b0a8625a7158448562b09272a39450a3e71236aba5b7529296d862e0b9588c2d0924969c4a269) (k 8 18 0x11f27725068a376549461586d24e8f22bd53314b48fa6257c643ad4da4aa2b08a4c9ed2ac87bd0d2f584711434d4968e5847521cb31c52553453692b494dac9735528aa8dfc92dc5062d25cc95612e32f1ef4d4f84a95e79284715a4496e23a925d48ebccad2890e3195d827559589a4389572be9a891250ef4d4e946b96b8a38a151666a58b130e771714549d6b38d338f917968d19dbdc47c6534e762c49db6868b8cd747e4f1b22e5dbae730d24a166c32fe8e28d5153c8335d7635c86a3298ceca12bd9e4655553c4e54db6d24ef494a199877abcb37b95d344b348c335315a9a31b2723dccc4ce9e66a62938f72529e4e56ab5a37578fc3c35ca3a9b2d8ba6e51e5e99857bde621630d4c486b8cf714333938b94e441a726bc5e4a43646909395ad2f4963e33c57966f74cca9a4a99c7e1efb)) (br 81 (k 8 20 0x1374bd3906ba24792e60612725779d70d25e9c8d7334eb49e4a15fa0963391a3890fea18c6698fc172b534673473bca2cbc759ae93a7666c961a496631f063ce569564792a46b91e63ae63e51e6e98c8467844b5d766698619e7785d49752334b5cca256915f391e447d2b6bae61b1b11f8da46779d62674356c9cc7c30e73474dc6ba6f4d1318fa6e61c6d2581c64515274ed12ac8b58c8f22ec614ccab2bcb122c54ad4225ae47b3c9b81bdc5a972669164eccd998b9689861ef192325cad45a9628b232d130c2d4d18fc86722665124ea7ac78566c3ca321c5727d262932a481a3eeb9286b91e959c6932566babd0397c3c908d134d2f8fa8616261a24792e61afb24e7b8cfa1875ab29323f0325a81d3481b3e5f0b) (br 141 (br 56 (k 6 13 0x11716a3e9523ca333158c9ca32cd3445d9a2b930c6b9d685afc989ae6799a38d0b40d862069d395728f) (k 8 17 0xbb3ace351c75a731f4cc7192599a3e8f12f58d279c8cd35d4b9294738d33a691922467ac66ba5f392334d16266c951f0d13923e1a12c66c3dc65d99e2730d99c5c8c99a6ba4e334cf47bdc225ae5ca4e669a6618d729cab2bd3134cb9334c347c0c2e4bf1a90e168c68b91e14281cc4eb33527a6c2c6ba3e3ae1e43ce34ce2e35d277b9312e52734ccd30e062ecd325e16162599730d23f0f3dd0b4792471a6667927266eb4c4246766b9d698a3e1a2ed3333e2e47ce31c68fa628f8188797731335278594ca88d7434ea35caf318e34390f38d338b9ee29250a3f3149ccd858bb2e4d330e0628e86aa2b121f1f38c4356271c5ccf1c68fc0c599a2f717243d8672c2d1e5d28e35d2f8fa1e99a2e7b93149ccd858cd2e4c38192f4dd4747c30c9399a3f0f26667c5ca3a3f032630b3dd1e67)) (k 8 16 0x2a48946442c926790f46521b895789117486067ba162bf318790f8cdd47b8cf8593187a1a47e3242d1f224a94676247ccf2af1271063a6e7ba7c58a767599a8326e7ba2ed7819174853347df61a2619492bd9ae34ccf747ceb878b91129d3361b2502bdc699c9521879257b875c3d2d4ee325152d4961a2931733e17611232ab21818892e61a3de1e30ccf8582e4a94f8b13350648daf033dc524d2449525cc3c274754489d31d730d92d5ca4a624b5725492d5263245d492e47bc650d92d3490a5aa4a3e918b986a326b9033eca3c364b4310386a3e9187bc7d5b90a1e8c82be9e619339d9d7031914e99b0d0cd35e2e86a3efb29e75c3e4b39))))
(br 88
(br 96
(br 134 (k 8 17 0x8d3341b6aa3197107aaad24fa16a7d594321968a66a2411235ee6a324cab3e92a1f4d730d3a30c579ee4edae7d1ad3e816da1867d2268a08a7d17489669644d9262be3ae2e2de76d70ca3daae4ee2a66c3c66a7d3a126b898c8f5551269034a6c4990f4d9f48da4889669e43ad273e92a1746d14d2ae927d7459544855d2571b6832668721ae4fd7c510b2aa9ae41c5cab0c655a24d21d749334f39918625f750b342c7b61534b0a9b6d3e94d08459a281885235164791b48966c6461879064b595e41a28c32bd451e4d22746d2259b39) (k 8 17 0x14f15f270a7b0c9ba4949594cb2bcc31f64e127a6abe8bd259a0fa5922e3a9a5af0f0af87aa487ce457936b28936749b30ceb1599eabc66a8acb18399a7a95ced1f28b6587c64232d75a8b54da765264e56545a091f8b92b47d193024ad3f2bd53ac8cb939374668b611868bd5c8ccbe1f154b49da4e6181a47d2a8c64d8633a91a154611a4cd24d25ae292d749caf54a7216d631635ddae9d9364cd8675e546ba3f6d1866bd644cdee5793ecd8c86d28d3396c0c54896b349b22e5bbae3216e8bb0e2b0b))
(br 101
(br 133 (k 5 7 0x29a31a44cf232b8a9a31b3411d7e3ba4e5396ec3) (br 125 (k 6 11 0x87a72d721ec313dafa9b274ec4ed277b8a96667a99c852d0ab93a771f13e14649084a4a7a5d2da348922a443616b961938b749d3f2bd87150b2584655ce723c94d6254730c97dce930d) (br 138 (k 6 11 0x464792a2ab88b256abb0d5dc4a5e266d749c91b0ec21194aed6abac224b0d5dbac3c09341092b529dae2d48b5064e2d676f7) (k 8 22 0x4e49ea8e51e4e0b7b187e93abea6d25a913a51da586274a91f4696b94d62451668cd33e730f4ec2d34757d3b49ccf48e6e99a4a43ca938d236667b210af35ccd8184e607273353b929274edc71f1398fa472d1254b5ae6199a0a9525396b99b2587c6c51d1f4cd256b97e35d9e1c635e2d9d27a99b5cb347e1f191898f9393364aaea8e19a6bc961e35d6d49d3b8d8cd43d1f26cb316a99a4a87b5e32f713a46922b99c65f8a4ac291335459c9450649cac2a0a4458d373a8da50b349209b6ba7666c944a92235175452c63364e49edaa2ce4d2186b99c666c9448a8a0ce752859a49122a299b391274ee4a2e8923dd1f9c9a75253449d2266ce449e722e9a73228a0c8a49d59a491f4458da5a90f55d3a69c489294e998eacd26c92a8aaf3c8b5505b55ccc3ac8a729ab5137331c646b0e330d))))
(br 91 (k 8 17 0x1472d254cf51f0d2536764f54757a3f19069605ae4d851b5d72284af6191f668a8a8e6799b492a267a8eaf286c651d3347e4f252921a4b23ca325ca4a0d250e8a66d251928b391253348ab9d281a52e79284955981dc9b3cb346b99a9286a412ea66b0230c9b35c3ab3672ac9a4928458a6c2ce48a1aae53a55c45e3eada8ea0aa24914761aa2a0974a8a83259b871aa3814e51919e71aa359272aca33450459153a3aae69b0d0695d56144a32ac8495c88bd5d1f87c54a39c652c4ed2da89c7272a2d325b3386a422bd3b8f9514cc2bdae66a4f2547d21878449ae5c99f578abec2e4bb8b919584ea30ccd3b85dc5c7533c565866699e4926ea1a928c9524ed365a2d2aca1a96b0cb95082ea2ecd49e3f0b11e779c66784ed3c414648fa24af668a11a536f7) (br 81 (br 146 (k 6 10 0xc335cd32a4619f630cd71e61a7d0b249e0652503449f6112aba5749878894eed243e728cb346b89b819c68c9f653c7558d2726e1eb9) (k 8 19 0x2a485a1eb92167d9ee434354647d96b7133cab97e245156d8c95243d7240d0b2065099e58ee2435572fc4dac7da06858b196b0d4852d454619f65a8794646a2ecb5d39d49b93a90d7cab14eaea825ab3c3346a7296a8a919af8cd1f8b9525191e4ea34cb52ef4e678865e43c57e5ea8c343aab32d45493751ae7b9de4850d46496c550b97d848196386ac2454ba43d0d456e2456be43d0367915558fb1ef0b0b990c0e87571ee6b9de2920d5730d4b51997d34465ae61a76938e30ba8919a489249d95e619d7191e4699de57ae61a0fb19244b98a8ef33e1616ad749dee2d48b30e1f1b0c32d6321de87a373319e8b19a67a9c759dec30cb410a166ad61a33cbb7b853b5cb5172bb10f4be1ac3818669a661c352148d1f40df739)) (br 146 (k 8 22 0xcf2fc4e92e45c5750b5c86a072709d22e1e7da1a2fc2fe9254a33956b90d40c2fcd254b5f0235cfa30ccf4d90f434d7578bb13a4ce1e869f6d75c83de2e8da3290917485f699a1a18d4d45e1f63668139819438355ea2b2ac699a8f0f38d2f312879c72314ea3c7c43e06a3c5c67ab69195e8ba8eb2c646189f668c351d175c81d46387d47129cc344e5196699ef7a793d4cc66bdcfb0cd2e66632c345a4a94e6067ba3686d5e768f) (br 141 (k 8 16 0x752547906433d3b8c8e56908f81a2a87ae4a922a0ee209c7498688b27681b0c9dcce321ef191338cc3762152d75dd3b3af3a0d25cc352111661c67123509dc6606878b508479464b98690b27693c0d0f01a3ca325cc347e4645cc346b4d0912e496b34669223f9d68f86886b35ee4ee1f390b56b9862725cc35159390b75834b5cb91c6c30aa46b34eb4792435d273ac9d9d68f86a424eceb8c823e6671c35218b8498a8b53346ba6667ced277b8eb23e1653117505ae5c903618c32d64e42dd643c61b5c61abcb907586a0687b34266ef172632361a8aa067bcec8aa16eb47974938eb0c63fad53386879464b98aa1e858d749dee47c99c6425b33544af6b9d62251966c34349225cc54619179dc0cf742d1e67) (k 7 19 0x8bd3ca73ec8790343d7642cfb29ec5c0d9e43ec6454e52bd0fa2ae426e751161a9090d8c94587b347d855eb30b3ed038b8b95841dd1718c0db0d64879f739b8886d64b9a68a73bf3e40c1a89359ca90f3ed03c590d40d9a2af0b3eeee50e8aa7b0c48e1e45df6d72328a9ae66a1eeb)))))))
(br 52
(br 58 (br 96 (k 8 14 0xaf33471a6634e3e55cb53ad33a491fb49339c94738cf70f738d1a5ad945557f8fa8e719ee9d2d33d98c0c71a672d26671a3e23e9f2870232b3d1ae939d64f51f38d335ca7565a48b2a3ed749cebb48e33ae7229e5fa7418ea12d5865c95ee30a4acadcc95694ec7cf729e68ad33d98c3c3464e6b877a575949c95a6e9fb5d310d74c69227d722d47d45eb35732cac9375ccbe1f151275653a508b2a0665a92c31f44e96a4993eb93ae6227d274c44793e49ae62b0b) (br 101 (k 8 23 0x21a9b12ea3a668fb5cc312e3f90eaf4e4ab16a7d93e5597e14d5e28f0f3ed034cd0b61a729d0e255a722168aac2716748aa06aca17895d442ce2baa7b191ee8f94e8a82232ac24650bc491f42ca7b4925494e56a9109d22c9b21d6a55855ad62a7d4941f6af2ace2a4a7292a3430d0f92a727913b8ca4a9ca24388f29ca5416abacf43512725878714963e8da725a447d6a7da66711e54949461ce61a16a619c43585a842447d234a11a90b435191e47d254924551930ce292b4487a162449ca761acd) (br 91 (k 7 14 0xeb23677c7c4e53a38ccc6197e68b8c24a9d2267a276661ae57c9539237578fc3c6886ba3f5787c541864d97263c5dc699a3e9ea1e2762afb063a8489234b52755e275194b59a159525195a8f2d124e9ca248d2549d4dbdc989a25c99a4b45ca84e22e44b531b0a7aa11a8b91c49b254972d4930b) (k 8 17 0xc334cc7344cd2fcb926f5f0611b5723ed2347d0f42d42351a26697e5a9728c855ae461972a11ac6c5c9191af17b0915af9562d5192e4508d637431722e6365a8b91a99c668a72ac27d172bc9b2ad1f2f5c890a168da86b94692a2e4915a9241547f5c87d3ecc32fc3eae53a3ecb950861aecb5344ab2fc5a94255ae489466367118666aeeb19d61c68fc350f3de37390a18fa6671a1e8ca2e819ee2fc792661af3d207338784394f038fa368c90f8b8459a73347e1a7dae413b3d47c87aecd35ca3443d763985557a24d118657a3e7b956699a247c49a2e98c3cf75da851f25)))) (br 96 (k 7 15 0x19a4da744d93b3109d6b90647d3e5a44ed244272a724f461274e598c0c147ba9176308945d734f3aee22d2b92cb81109ca2e6724949d18471a8e8f8c2e54f6630f0bb4f4612750ecaa2f0b0611729cc953a11e309a255448b9b289ca74ca1ac3445d33a48af549722e44ec5d5d988f7a0887b32549eed75653b2569e88dd261a85b3243eb2c3b891725f0f42dcb15) (k 8 19 0x13d4650d4549e8c22e62a28461335ca1873a4922a595158babe55d159d9154650f42f6222461ce9565d0a1344cdab8b2729c442d0dabd848a8ca22b174f46a0d4c60d6be5588792272a2b172ac9205ccc4e5466cadaa2b172e82ec91394cd4ea325c9128ac5c632ace32f20686a32b2ce42259a4d95e1525ca1c54e3e999eeb745c638787ba3f177da3219a75a769895654942bb26cd734c8fa7a9986ab930e061a632a74a13461a16e44b34651f686a069d394e3251723dd15435ae699866882bc3cab40d9a23f0f454f72c228c2d6e274cd4645919b39394d1244e31b152619562246198d3b878d18c898a4a31c3df618ca98589d142d12561a27655aa62acb)))
(br 46
(br 58 (k 8 20 0x24a989f64c61ab90fb5c922792540fa59454e230892609728692b190b9247422e76a34cfba884d946b925ca1244952a2b53da2a4c4cd24451a3660ae6ca464f7434fb456a6136b92d45c88244a8495245159790f43486b8d15618b925c6134491172b50b55c912a12561612495305390715a8a4a10cf47e1e7da1a85ae445c614957248a2a7910e2465a329ca36164794e5426686599b19494a34e56a244d32acaf15ea11432516a45d5e55c6c8fa868da327da16a35c85c99b1945531608e42ac9f1f6a346cb742d7242da2244a316451ae5395a9822252a511966690b1ae43dd6a7cbc30d4668ce45d99e7190335d3b8fa328b9f647ccf1b61b251571b1c685add720aa488fa895a4594e497a729296e8dae45196e65aca4fcecd75081ae8fb2c7d8ca443ed0b51ae56a4a83cc558371) (k 8 17 0x1694e45c99a508cd2e4a119a68972d0c3cf73ec758b7669a25cc5e4a494c345cf71830b8c85d93e4d91f57a3cb71a12a8cac1254d12861a16ecd267033ec7bc3c4796e27255609a24e5424ac347ba1686c676a890f2689225c8c49a22ca83490fb34712a0aa46096e8dae66211661e25a12a571244b9346320d78da328b9f65bae41e4395c61e7d8711647981b364b6519e9c8b89cb2532d398f9822a4b9342289733187a36495ee173317da1624a8f2dc186e29cb04d10b29c972498faa12561b5112543c87c6cb730572d48bb33ed210f5c9a250c95122e6925d46d8c949465ee33c515c541859f73d2828ba1e2c29e8af44b2cb77da16084b89e430d99b8a2445d3187a16a918699c658315))
(br 40
(br 70 (k 8 15 0x23c715655e4d9d6790825d8aa890bb2ccb76b8cb19698c951b2dd5e75aa4579663d976455529110e951d6d10b792859c3d0b197038c8274e2590e4492444eaa279ac917544fb9cb34688d18d8af0ab3a9231b24849a19194548ba168ca2b1bb090d3ed0ba68689f68f3888dc34fb9c91f43c87c6d1945c34d1f0d3ee4a21e5b42c6698e7721e71abd6eb907da499a13a71c3c87c6d722e6728b88f9c67ba17a1302aca933d8c917127504a9a48e28cbdd0b8a95145424d035ca761ac1) (k 8 17 0x2369c9e461232ac8f29cb448c9a28912533512308e22cab23346134672b516a47a4415e5fb2c8f15eb738a9232cb7584519975917e5bd345fc94f216ecd9ca747da1a8591510d818b64563e578d49690b8f95e2d92424caf40d3a448ab519c65e21e86cbe9a13351c35199c887b5c9b464d309f6249ea672f81a328b91f879f68f92853946998d758d27819ec3d94781c5d150af3d9470f11f2fe0638a2a87d4c24ac2a69265a8e251c2e364351b4643ed3b1f0b73b2244d1dc87abd6eb905c555575395263e8dae44ee047d45e4a2547d8c8499a28bac297ae4794662a7b849ae49d2d616c1))
(br 34
(br 58 (br 172 (k 7 15 0x28cb93445ca8415ea4cbd7268881a1b2f50d345c8b2711723c92a5a9247ba1e172a38689d96ce42bc8d254d12e4cd3ca321e4cd464b93469a19a4a9648d2e4e22d49223f0d48d213dd0f9cadc15622cb29cad47d254e21331aa729d254f230c43d867921b3935d42cb21e9190f45d2f8fab6a88591e5ee2934d50d6158d2b858e356d1f2cb0b3de32131b0a5f0f42e2a9c9194565ac1) (k 8 18 0x10f45591605215350d3045a9824ac6440d0d4664ba9125534c15cda416b0d5944d5cce4608a11845a9564f924479c42a28fc0dad4788f879f72512f8aa4aa313a50adc42c491090f8ab0572395152544c53a4a8c350884552a246982cd29a24887a3e4a34d464350f61d6e45582b9484f26d428cb727cf2b911ac11f4608cb2ac9f38ad466a56321e4c12068c9f613a5aa861ab99c83c939584b73696a38982b90e25ba925aa72659825544e2460879304b5668fa24a24d25199891b0d45593e4910b8dd84711654ed1f34cc71a74913e879a6639dd1e1a68f31d4238c9424a86ad8e2a690f92a8c49d3bb4a6243e328a85b28616c15c8dc92750b124eed28b9f68aa42495695361ab908da4a9ea42b4c0d1543573191e5392329c8f2cd1034550d5ca32659f4534714948ca8d723ccc74239)) (br 160 (k 6 14 0x131548c238925305722c96344a7251d3990c0c9ca428bbec274b91c5f62cc54494714e5726592a4e5822e5a30d0cdb09830b) (k 8 17 0x4f64a38a9a60ae48caa279182a919b39169594a35764a1aac2225822c23896592982b91e46e59a60a2f190b992969a6d2442183197283ed0f4351f2528ccb0d4712c90d0f2b29a345336723906a1c481a1e8ca1b2555c86adc35d52cbd48a2b049d29226acab93367214331154cd728336929d1f4951178aaa24ea72c1284713456928a3e9ae75aa48a9a266c641e4a12dcc11953a2a49a125611c4fb8aae44219b6522465a4a938e246ccb186ae9a2c14967627551a6838a2b1b28ccb6791b185151c4c18b884668e260b94609a230cd74e9214659aa8ce473892a22dc9546449334d1284b9b08cd284b9388658cb3c96e689525ca7551a68e51ee85c55512758243d61061a84792e53b0d5967359)))
(br 28
(br 58 (br 96 (k 7 17 0x24ce3674a18790f5a63e8dae42d668d661e8f90fc4ad28d8f3314e52d0af2ad1a335125ac6451ce34cd2f266c381c5c55d61565728c8f244c541176191b59466622852d5c89328c794652d7599b0b0d79899af7) (br 101 (k 6 11 0x1647908aabca748956d11f4890913463292a722c91549512b50fb57986b0a4a1230d496721861496b0d388619c466a5b39495492ca741c6b206aaf30d253c830e1b599c912a1) (k 8 18 0x9e309274550b8dae4aca328d9e42bd722c89d3c8795089390fbaae4509e5198d8d45c8f26896a04d2bd1eb91e46a670eb334f28c91242d0f43572274a12acbf0428593387ae4b58d84793e7dae479224cf4d0268ee4d95645d0f3ed5e8f5c88fa3da25a9245083fa744999caf5ca3244824cc32fd3a5a88d57956b916b198d9c43ed0f669d63dd038dce4508e268868d266213329ccf47c7f0cec734e062fcd38da3256d1f51e2e8f28e99a3e63a370f3ed725ac941e642969751c63e938b5274799291f4967209b5c96b254e61e21eb9224794e6362e48d172acad6322d5ee2d4c37d8bb49c5350f27d72cd33cc701adc65e8db0cb5858b92d62aa3))) (k 8 18 0x2e4d726c1769d1a8ca419ae8ac5c8aaac328b92a4489e5191a88babcb9194e5a6891394922a4af2acc3339151945939479224e31b0cd8dce498a4e549d640d7261830c7135cab819f687b34334d75d956a12a4284d1a4953311f433cab81a368c8bb35d478b9f687ae51f2523e55a36a1a724c64a46cd17b9f6858cd3de328aa8c42d0e9d95652461a4a792253a13a594e489508c32ada240d0f42d1535d2554b2c5c4e5929a22e5314648cb2a989730d19650ae272c2d15439191723ca329cc3487a3e8daba7bc5676284a92e545272929cb6519a6110d5c99a54a72aca629d1125cc562e344613951540d56c1))
(br 22
(br 160 (k 6 14 0x6d5161a8ab04cb666e2d4a72890354e525344891553a4a9646598290aa41258290a1a8ba2a859f6b9) (br 172 (k 8 15 0x1214351513a55c65275722630f435425489d2e4494642e4d1aba34e21d55121e9dceadc09d454f243cd15c953575bd84284a94f4b525a8ba756f4d0eb5d99a578108822c89d38a9ab9124792d4ea2e4a928450a3254d848a8ea4913a1295634429125193a8ca8a9c47da1ea8a7a8ca1b4d5bcbc2de422a2689d61b3913a5090b43d214369a1940db08e221a754867216a2c8e2754f5152493d595152d63242d6153552cb13d8782d6af0f3dd2f8f9958584e9d62e1ee859d446cf6322668bc3d0b8a90b4565ac1) (k 8 19 0x10d13145d1542d0d6077240c8d45d0b90c6c90adcc1040d825bc94fb0eb0d5c90d32d22a2ce443486a4a5b9827545573691823e92a5ac648ca9a90aa46b9d61ee8fc3cfb42c5c92b0d4556e1e495344a10ca4aa2a89464a6aa5964e4792a54620687a242923c9a2551949544c349d9af156653922e86ae4a9608bf23244b5c85bac21b4d21f61206639c67d93669a3687c9572276b93c9124ed7758ceb33672a3172309422e6c221ea4ae56943519a69122e51992a72b72c292b3244a72cb0d7878eb35d3b8fa368b9ee45d39968d78ab04eb71)))
(br 16
(br 58 (br 172 (k 8 16 0x27481abab9172b528420a9a5a91e2fc47ae495334f2688c32e5428c84e99a579461aae479344b224451ae4952d49222a3ea7495284a3146b9146190a51938cbc8785c9870d4854739172508b0a84952341a8aacd1422d8a55d3c8a12e4d10f64bc9535eae7121b432c89216a688925cc35234850f9cadc10e619224d95e715356a4692a6889d3348d25496a84d1187392c8a110b4cd1561a74f22445924b2c2d68b964b91e61e8c8591e51934e062e4794661612a59124b91e50b8a90b4565ac1) (br 184 (k 7 16 0x4ea7aa13ac8d254291f5a9334a68a6c350b40e36104ce25a269428fb08eb0a72a9a65789d2bcc24688798e551cd3d0d5428f9294d5854643d0d42c85d856e2670f47ce346d174b582b90fb43c8b9f686d3ceb5c99b3919d5852d4354d16f2530572182b92a8b94888690da7ae4eb9c8309225cc359a791221ae3ea8d2523cb75c8b22e58124495454f319) (k 8 17 0x2dd4ddc8eb4ec8d96f2192ac225e92c0e628ba2a455f60a7a3e4b0358515d4892a9b6986ae42bc9f26d6a688923c87d1e4cd6088d94660c0d152cab4a9a5bc35724ac643c98222f2546450c34fb135655c85a9247d8b586ae5233902a8fa66922b52349512a46b4632254551f4cd12a3e99a30c656960942335615444c429a6b0266882b0a75153043353a4a9822a9844e8aa46c946692292c64f2274d1304b51f687a32919c91518ecf53467976b2a3e71a2a878931c4b5286171b236a39c6879f7252069d95d30d3b8da729790f3ece342e9aa322a86a1e34616b723e8a8932861681b057389))) (k 8 17 0x1353d1846b274e30b2f72a49e9c71921e7bc54fb24a8d8e30323e308d67b9c68c9f63047181a2a4b0d65d8792a6a22e49a164a92e67a344b9304a924423c7728ccb2c9ca794e86092479308a3304cb1c62a87182334d124aa12c8c12849230465a74f232cc11d63e9f7255488f4e4479f72530572632322492216542688d72446596eaf549152ca8ac6d3921e9ec948ca1e85add72cf092329820aa2b32f495492e4b28f03b8d51e729e492aa414ebb4e4e53c952b73053a2dc5ca3c9a12519308b91c454adc54b062b17))
(br 160
(k 7 16 0x1314841528f2a8c2389823e81aa3cc15c829caf28d764fa3e893959a1ca4eaa4612447116492982b9988a92e53990c0c5c9258bbecb0892389825cc54105390b72a882b95847109d21cab18caa8a8cad6b04954492205b9869dac9c515254b2304930d17216eb9248e2125830b)
(br 172
(br 10 (k 7 21 0x172509d403e95e55344253889a51882149d40d5c8712a39d2c9522e4235724a9d4b524cbc4f4ea12d38852519d4a94eaa34d09d9091a1d49d86ce41d4cd34491454b21614553d5356a2c91a4a9d4d18c96153552cb07bc556572972b8a722d47d25468a1642d155a8fa9687d4a96539093464aa1a88296a2a858b250ae42bd1e3b92a2ad725a924eac1) (br 58 (br 96 (k 7 13 0x4eacae34f42c972659270b15787a5f1f2bb2d217172668f91f32e171905792a591244fc650956a3e8e224ae47987c5423e45e165904a08892b91868b9e6622fcd747d4334e3303117454b21f459336329c8f2f7) (br 101 (k 7 13 0x30d334e9e442c95246ead10f798a3e85a851910f47cb2a2ad74ad6a6892a4691f4ccf73ed0317e43c2d2d465152c9c419a46922d13ecb530e1b3902b98685c65395a8fa25c8b2c8714692a244c32bcf249) (k 8 17 0xa34e88f4692a793446190f42d76a1464244a19792fa6ae428cf26894d1057267142188619e546142a6ae452346322eaa1254b27b0a33c8b950856d513dcf220cbe9a8ce245f99a0a4415c9a22ec23e5eb950a33611865c85fb5e8aa74ab254a118630c4d3ea8c1a8b2268cd0947d2d546b9978bf2ac952851517661a8c3212aa31485a9224a972a38c9c4465222c8f21224d9065590347c51956772bd1f2f5c8794a8595a924779f69191f86a1e16a61c352148cfb3dc8fa1b0f51ce44a9a215eb08db9534496a3e291057211f98c3cf725a989365cc2d421aeb5344cd2349523e8b9ee85a751913a66aba68ae4e223e5cc35234844699af711f86c3e72136b523c79254578eeae85b14ae492b7))) (k 7 18 0x9d4f48a8ab27551456ea146cf57c5ca2a4ec5cf72f142688cf394f22a51951d84254cd3c89d344cd255152c972712320b235194e521e72a8d3aa8d34a8a2aa185c934651644b95250a7551456ea334a12e4d1b087ba1a9d4f69a4641dd3a5938adc0c31a9ca794cc8b4e9a250a325355253712b084f5aea927a91334792485946465454e2cb4e44555172879b8a72c1)))
(br 208 (k 8 21 0x2d49d0491856a4eb3481b02b0a328a9f60a4351261a50ae49108b9c56a46c92a8cb75ccc4334494e48796eb992875034d12a6628c931465ee7d81253992ae61a8aa345a53d1aa32b0a1a9c8cd344a11f41e4fb43d1e3ed6eb99290d0741a8cab91e4a9608c18a881a1e86a9ab0ae519087b368f97ea19c65ba2f4f08f81bad3b175a7a770d3ed722e632061479461846a7dae5193ec94276a12247910f2c8251b45c355ca5a8ab0447c9d9430f1465b89b0d2c6fb5c8b566ce4eb71) (br 184 (br 58 (k 8 17 0x66a74d128485a1e42d0fb0a9a3ad3b8d90b43d0d5bae486da4a699a3e94d5cc6416e9d54496a1b4d5c964604c31873b35c9d9e5423023c8c268d253a224fa51cb74ac8fa8e9996e51c3ce32eeb29871b465174ec23e891866bac69d964979851e53ceb4653b26d4703276fb5cc9443d1f46d17a48fa05922576a3a6671c3c5269e9dc7d1b21f175c88fa36b9655173c9ee1e65a21ed70fb3b1e62ac118616e929034651f5bd43519834f5c85ba3651982b96f6761465bae495344c143dd616b0d46486aca75c3d213ed9b39) (k 8 19 0x1723513d5846b194345c89d2e61a8cacaa8ce430c32cab3b3ad129c8c240c5b882d74eceb549a21965505557986894e46ba76a95091721e8b8fb43c190746d107128905ba25658bda5393442a8524b29d1a9e443d6744c659a21e7da25191aea943444a84fa04fa24fb43caa40d0d43d4243cfa3c8a11a8a79a23ba1e7da753d2ca3c879f6b75cc942a5392e61e3ae3e8da7655a2e2a5ee1490120c882c366461e24d12a92a32a25390d1544aa3e8d1208f21aae61ac1117574c32af3b35d992a58315)) (k 8 17 0x134351561c4495b8cd1c531124a946444ae4b728e4a1aea965ea4675491349d59572a299b3911b32c6d1c4bb28d123c892155825093a54b948a8c291302659224a99a9298213a6693115582a6d25253c82d5823c91528d2d48d24922d42744986a42cd9c823731b29c4550828a9655a8aac11e424b815a91a892546d51a5ab36322165a85220912a743c91274a11862ae5e3ee9aa190d9ca8c87a0651c94818c38d9de33e3247d4746e2e7d89d47e1e1344985a3c47d1586a1e34616b70aa2ae3296a2a85b057275))))))))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,true),(156,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,false),(146,true),(131,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,true),(160,false),(166,false),(178,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,true),(76,false)]) closedC6 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4.result

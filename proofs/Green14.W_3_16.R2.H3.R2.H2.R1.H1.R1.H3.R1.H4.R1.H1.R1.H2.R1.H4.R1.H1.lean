import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H4.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x400000003004000000400000000000000000000, 0x104101d4519400410000000000000000000000) :=
(br 133
(br 144 (k 7 13 0x534b4e24b0c64792e4b6ad2aa883e25555a519a68ba62519b0a2496a32818ba248e2615d4263756c45d2ae96a774d1c63245d335f4f22ea215a56d6a5551c5726654d233b120e8ca3e24e2513a10cd969269d85bacea39ef3b988bf56d5550e060f226972188d63e9d) (br 134 (k 8 17 0x2b2c0a62a4aa23091248d152d2cac0aa3a5232595513a83ac647966489d8922aa9c44917e0a9b29124eafcd130ccd349196654928b420eb30ca996cfcb9986b2b52d0d16b3610fb29cc396a5644821274898c86194f2d1a253c7c5396a61c0c2a58a689865a99a6925a6696aa1248fb344c530c7d92da1b227538e242d4b96788da3eb7668b745ca140d8647d3b4b4a29d698ae620f199da3e81e457e26261a75451869153a64a8b4a4ed034e9495456a232b4b1489545334c52f45e8b4d) (br 140 (br 73 (k 5 11 0x2629d89b4f9a24aafca2972b33ac38aec5f95255976d313e5c952b29332fcbac5) (br 59 (k 7 14 0x21eca449d614e35c0e629dafcab13a53a2eb32668b9cab90fa45a2e53a66bb0bf38e762fca7758ea558755c8611d56ed117e2448b2eca30e6ca2fc9ada898d94ea22d12c31318b916618ae93b5728b2d4eec25848b2a49dec84895235ce92d4c7622e441d8635c491730ca70f24594654949d8aba9688428d229681451891ae9d69a22cbac5) (k 8 14 0xc517f4558d3b3ac4a82fc5c9729d7e046bf2ccbb17e53b161ea38a725d9e51d171341e565be917457bc0c679a65f8352647116a629746b17662d642655240a2e68afd2f26c7c6895734e9e41d472fd0f99850e6e1e49d34e2ebf1764596af733e06594c5a488f1d6c52c743968a793e8bafcd117ecf2e4b52ec1ab3a2eb163e5b21e838a3a2e83b0cc53c85bc3d0709d8797669a371f28aa9a7675cb54910f1d62e3391f4b94f035f8e31d4890c244aecb304927cb7ba89fd893bb08bac53452a1d72d47d6353d31978599161c5765ac0dee69))) (br 152 (k 8 17 0x10f2eb270e2d2887a8668d94c5bacfd4b1651a6eace86ae07174ad3ba6d74baa9b5123e1895131542314d249136959429d89b9a31f46d2b3129545d7e5591f45ca15b8cf1849d206a359a64535511d52b0c41c53a6998a698184e916489466699e6995659c0d3250e643149dba9173ece21a240951818a34aafcab13ab71224eacd325cd3bb08b315d629a493692ba958624695f96e5d8945d8e44d21e38a74aea2ec58f8cf2acbb34cbf1f49945e0649aa433cb72fcb623e49a7551314051a275879035189fa2ae45d43d939b1b1ad25d471ec68ace869564ba10f4ae9eb592743e2f7517558e9e71943b11748dd358a206509259d176a349) (k 6 13 0x83a8695e24a90c8ac2912ec8b32279266aeaa58a17f2b1524c9ef3747d3a18a8badb0756c316c28bb52aaabb372bab6aeb1fb2d644aca9c4b3249d1f56d37acd4449ceb62aa349)))))
(br 129
(br 144 (k 7 14 0x24a2e96a5b4b55a4e3191452d4c338ce48fa66678e233e4ab9119388c49c6b230d02508bf30cf249d3b9c82a96b251c493a76acce572464812e7927515b35e32b9942a1aaa28b395d5898fa6e49d3b929434dcde99b25daa2447e4a388a39ef4d0c334b421cb123de9a7149632266a69a575ac859c95174cd5247d3351c715c8d7565274ee729d) (br 146 (k 8 18 0xc33349bcc56320e358ba2ec930a948aa39729d7e41d0f49d465a5499786ba9b495a59a1ac6ba6275afd2f26293a8cb4b37062a4b922f49464aeda6dec504ee32a8cdd7eafa7e5792e838cd52e2e6d90735d4f5b2d2a4a3229cd741d27b28a4a734f49c5ccc70620f0fa894f29d07adb3c6b9565996a6797633cd307f539a6bb6d834bad954c4a48d23ed3c98a9e75a7ca7d4d7e545310b9aeaa34f5265e0d258d2744da46291b5a6cb495459b1f1315493b448992a6a21124cb35274c53bb492753e722cb4f8cbdc12b5fa966db5d073dccda78cd53d6f57d3f3dc7b9d8db3364f33) (br 134 (k 7 18 0x494b5392fe519726788fa2d5b4f8f736d4b4695b51d3147ea611230972554e3891759db2a5e67d474bd5328ad2a5a62762491ee97a8f4d5394d3ed3c62945a6b3a2ee54679665c99a992a64693e177396c45d6754d458fa2a7392fdb16754d538cf335336b1ae4bd7e6797625ea2ce4995c99b3321e51d6f4ce5e2ed0f4beb229e9629b335f99ac319e7ba6661a5e8d9534bcc344899ab68fab3392653ab5) (br 140 (k 8 20 0x1ee57c7c8fa2e9ca9aa709f8b98931f0f29f532ca451764e94e44a7e3e2bab2a2e4fcc4b2aa6be9124fd15ee11e8f93b47ceb53e729f23f5399afc28cdb8fa6614f4ad3e349329ca869d13ef706da7ceb1f5fb5ca29315d9569d95ea39475cb4c2d4e29c93929e6ba6235d3b5d655330bb2e539b2914b2886a668445a741d4a95aa6653d949994e894f88b1f4a74cd1acf0f745a2e08923ca922caf33ca7baa542beeaa599e790a9baad2968af35ebaf728c3c91214c6122c89c4ec49229ef745c45f2628d49bea775b31347a68ae9498bd14eb19eada8e4faa74f4ee721163dd31a9a8eb2d3c59539a2c5cba99b143c97e5d5452ea7241caf45eb641d834ad0f678cf2fd4e33d7613a5398abf22e87d2c6b98b599985395e9ba2e87d2e8ec3) (k 8 17 0xc35244bc12499c4a5ebad654913e97ce69e27d652a353b59750e250ce4a79e459a66ba1c499526671f28aad897b3b59a7a9227c7b95c8c5949947eb24495247d473de72a49592a5499bc5c95c6c53d9e5da5e9b9ee2925d6b23e9174f0b9a7a645669e5c8ee5f932a717517e99acad35d8f92f3dc2af755ae9ea2abb1f958334c58fd3c334c58fdae4e17f1f51e1e534b4a9b5d17e95dae362cb1b2ed5b51d865d4bf2ea7b9658fab7590c334aeb69087b1559b2a3ea3d24b923e7be7459972a3986995362f31)))))
(br 134
(br 78 (br 143 (k 7 14 0x2a697aca9902bea6978f6992a6b2c0a32b8ec43a8c28c9a2224d11ae9da9e57d4c694bc7b4ce2435cf61e428a24b94b4694f8b9184d1468cd5c4d72ab4f97ce44c9524ed559c84e49966d8d91606d325) (k 8 16 0x147544e3232548e29c9324e4a79f78927297dc48122f59232978f6993b89f2a45f99a5c98a7734d5c1a4e21a8aaadd072e5321a27117299262669d72549d94d4932548994ad254c5722a32bac9b160632465254ae722e5395646256438c652b49492a57391f88cd4c5ca347b30c9a2329f21e7b1ee8d49899ab6719ef391ef8134cec3c9324947113b92a2f395a559464993b853a4a79264c6277395a434d646797e996d8891a4911e53e21e2155525265173ed52af0ac9e471346c2d8b1234912548793441f4d1b0aa299aa4421a2f754497986cf1916b632ccccd3254d2f25ea99664f9a3571124c8f2a3312a3aa2b6ab27f1eea3a46732d)) (br 98 (k 8 16 0x56495204712e45cdb151cba525331a89a14aa48c8f244952aca92d89615273a38a44ac8512a559b0b6225e8f92713a929ac4dc454d2f3c892189895c4489a4c25251fd8ce460565545719284922712389254ad61526d2586b245d1b47cbeada290e23492f3c915259cb345251f6253130f620c44d24c691483c9dc69254c20d222ce59a2507b4bcf21c8d250912549492a44bd43a7986539592254951df63ae24c4ec49256414aa4e25c551565b129ea8e14618894f97b34db6732d) (br 178 (k 8 15 0xa4aa23454fb8e74490fb344c324e246655245e32a4d8452559ce91947f122b32345ec233c578d2d334454afc3c8c238aecc48e24cae4422cc493447117e9930d22133892e6e34508968892624e22e989d88312a45d1e4914cf552507946f1244a922e8af2dcc34c8cca6549566c20f244b32488d3490999c669526c6c0a63692d2cca664acd0918c8539f6791871258552448ba30ca9344e25acfb30c8b92f30d9ea894e758c31c667614c833cc3aca65712b389227632d) (br 168 (k 7 14 0xd72d42a4b57b94e71b44334bb51afe5cd3c2d69e9899b254cc49a923b94257a1e988718df4f29cd14ce5a17244ce4712045152d248e3898f8d74c4cd92a7c8fa6250a5a5a561535399991fb5899cad0fc393192d4c759a2c0a76184b935c53d9e5ba665c894d1d2b7a2c3492a4b95c68a8d0cd2fd9e5d94ec3) (br 68 (k 8 19 0x25af738d1f053976c4bacaf514d7c199a4ecd72bccd2d5eea5866a5b892075a7b19a5f97225aa4ce54d496e2d695524a96dc712349029f296969695259a6b97255d1f4b549a2cbc34cd11c8d2312bb2acb72e525b8b528d0a3968d29d95ec325a99a8a54b7248b524b5613ad3b6248fdf54d51672c08e32549f2a5815ccc4a4b1f286d213bb0b1224e9abead3398c973122669029f23466a5aa2cbc244ba4e44a66b0ee3a10d74ee722bca130c49b5ceb1ef3b266e2aab02b494f4ec1a6736d60569ea82be7292e75814eca1de897ae69dce5891859cc65815a68a25e618d3392af9960495a4ac0da59bb5) (k 7 18 0xaace5994c5815a4104d19cb62be91f2bd63b4a62c0b34acafac0981b4ef4b491f3033b5a9614e77a2649da3f39668aace5814665a14f4eec2c4afaa6a8b3925b990a19cb53714c4a28af349455c65b190d2b99436923e9dae4c25646d9a2b513234b349c869acb028ccb45f5a95c6322652f234699c91f515721898fd16d26126953a1))))))
(br 125 (k 7 19 0x5959e71cc44e42ed45ac932316935b968bb46d3f71a8f174ac29dc6a3c9c98a4e9dc9446d8a5dab667c8d3312f645815259a98a4a24acd19b318dc7c5651b8f91f67a67212ae2b2ab932a4d6ce351e2e31297b3581515715263e47e4e25b45564acc7d3390871c9e4b0724e5c98619a61972e329cbb2ca4ed1c5b99e5d99b1f9889f1128d1ed5390a670f) (br 131 (br 144 (k 6 11 0x4cd1f17d30e325c8a725b5b3dcc4c7d134511f4ccf7448f747f6b6d1ef275648f93347cf7ac91f3de4e7507b565ae6199a24b1f7591f2be4e9d) (br 146 (k 6 15 0x1274ec678f733cc54ae766184ae7739545815259a3ddae758691e4b923f4993a7ca4a324ca045092627ebf38cb730e7629dd6d115e5c9ae5463e9392752d199d951a4aa453e7317) (k 8 18 0x8bb293a4fadc2773a66a86bb069ac88b4cd529cb141c4992a4d1acaa22db5d14667d3ce534672a4c7c4f97f2b30c2ff2f30d651259539499ac94f564e59c952536931716527d6e27ca94e58a38d87271ae75a7630cd74eceb0bf34cf64eea646a5e6b98661276a292d68a2e3dd334f8e41d66168a2e549374213e97b3c4faa6bf28ab919f3b3acd713e45b0c57a77b54482293e2544518c22c5c9f5f843b945b95e956989c932bf2e4b568d1427cb9679a34f2d6a7a664b5a33b176eb13e45a8668b0c3dd3ed7b288f926b90f74f952d730c5b57d59472d8539999c6a398755d43ada3f3b3ad3a2bc8b13a30c290e48914457925221ee91349729f13e8104fd153996a3e4989121d5e9da5447cf74fa66e8b5a4cea697aa58b19))) (br 135 (br 144 (k 6 12 0xa149427566b3a6f471729c85f972d129cb5495125a4aee2539494ea1c4a9c9466ce53a27f6b1f0a3d5d812851f989374c676f7) (br 146 (k 7 16 0x29cb2aeccf4cc34b56cb8bb539c6b7a6666b142aaeb51059952bf48aa22cc59d45762cd9e53dee1866549dc62cd4eaf2a62a569526625c4695c8baabb31b183d93ebf28cdb2bcb514e59946b92ecc5758db1ee4e4c5491a29166c7c618c5668992e66293a84a493229269264a99894747d7229dd693) (k 8 18 0x35175691c4a9584689422a55e49a92e325e17e9798699524a9b2b3c7193a575265397662d44594c38ba5f4717e6898a53cf21a52f4c94f3449354a76f729268ad25c94f29d5d172d1248d1d8b3a172d12e94f3885f972691ed331f18aa3a3e136bf49a924ce7622d1f46d3b2764ecf697afd5e1538fcecaf5a93b2bd6e2fca72ccaf2d5c623ca32fc62abcb52ddd613e3ba2e54afd7216a714e4b2884b28ac350fc8ba5e4f94ca328e7193e27d7e2cd2a9796e4cd46c55d871afcaf17e3ead4b32dcb96d8932673b14eaf2e44693f311334facb594bd9e1d49d23e75d948fa66539c6695242349f67ceda218b65166459464fabd3b2773360d8719))) (k 6 14 0xbb2fcb49528c9a2699651369f5f88c8af54d5d1b62cc45791a15e96c658a4c6d212257c65592253e0b31149f5f8b72d5a26998b194b6ca4e65f4511f2bed2a7a7227e6296b3527)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x400000000000003004000000400000000000000000000, 0x4104101d4519400410000000000000000000000) :=
(br 134
(br 146
(br 150 (k 6 10 0x5451319e4bd1344e24a586296f47556e2626622dc9b4cde49da26a787ba26919a4991ee51e257998aa2a9) (k 8 15 0x1b6978d24cf7349236a8e2489a622a65e8bda443d518f8bf344b7999815e599545ee2629dafdc638ca36186baef8353d9934ca74ed9e85113b4b025a66214f4754d4da8f544fdd661a7616e3f8e2794c9b154589605315483c947514cd315c89fa66cca9679606f2b493b332c4aa298aa431552688c2b89136913346ee20e47ba8ae491208227994cb4351605315c5895e43ad313492f4cda7229d131b4b724ef12bc9314ed520a95fa5e6d9a589a48a4e24511ee98a926909d2bcd2329237120843f13492e5815e5311a651133a49a45cdc450c9b4c5515fa64f35d2369faa207f43d2f3ce25d131289266a8dc49131eb1966eab92cc9a692147aeb3371332aed26f2286979a489a5e890e33491317b485bda55116e67e647b24532cd))
(br 166
(k 8 14 0x75adaa79895468b1929ea2a0687cbd1329e75a260a9b4aaf4f0b8d3ed2b9d8d1397c6c679ee287695265f3f0aec6d79b8aa2a494f345458ccec55d815141caa268c67721c7421a23ac64a1c495757545348ae9cb5728d5151572465525751758e93310b90db98ae37928a6b9d7695262e0a9cfafc9dcbc5c8d254ad2f729e71b6e373329252d33394bdb2345574aeb32b9277191b6b3a5f49b889f28d711ae8799edb44f724bd131b689a2ca2a7efb1b62e65ea73471218a5c9a32f44cd323)
(br 164
(k 8 20 0x30c2fcc32e4cd314c231452ca9a497b72a29cac694460ec6bda96b489730ea37118698b335917e6d99a2dba91725fa5fa52664bca9a7e3497e6419eb924461a24c22bcc32cd0b33c539d3488d96f3322ca725cc345d7918d5be66bdac6a591fa2f16e214ebf34c5fb3cb31174bd1234946c328945666b285232978b8b52dce35511d7698d95998aba21122c69ca34c7f2bcb338c5cb3cc3428d46190a6e485288858a285108912e4e523e85b8931244c311f5492285284b9acec44fd4b23f45ac861104d2490c538c8525ea73ee4628aa8c8e6260d2f8d94f4bc97a9e3e4ed2f8c847f06acd3d793075d4bc4c424cbe8a75a9cfb10822d5e429e433cd7314f2692a46b890fb45ca7918a745d1b53e5e2337119a6942e6761)
(br 150 (br 216 (k 6 11 0x18a858ba42ee58916e97a16b690bc4a644ce6485b123885092471628cf30c1cc2c7123e67db49b4cd642dd434cb137119e2644293262dc6f2c0b1289) (br 196 (k 7 14 0x18a4a89a49179a78d77d94e3eca705794759629b68b248cd2bcbf429e441cd77d8c2619c4a7aba5390a38c6466a268cae2b0951464e2890a355d454bd43a7aba35df6a904abdd2f232a8a865b9531f15251c2d7e152af2fca31fc3f9150b1532f6787ba164d92a44adcab0612252a268eebf66907146cf29d8699) (k 8 16 0x3473351498d5d0750d4b4ef23191ae75a77712164d90b54af6646321942a4ca34a76db59664344a23484d4c885a2e91a673218a392a5a113b53f42890f3710f75b93f0e61654a66f20e4c51458b8cf4bda27da9ea91ae1f6d99ad735ed316285d549e45499e99ac95753c99a96a7c5d0746d431ef0b20ea7cec4ccc39da86a7cbe336119a61b32988892a469186991ee629523c9335918719b09c41436d6a519ac96d2765796661c672229e689869d9a48c95359c08322692657e51c6469ac69f946465a9abd666216e619d69dc66e285))) (br 170 (k 0 0 0x0) (br 140 (k 8 17 0x29eb1a873343d1b55c22e69abaf6bcb22216d2e4e745c8f230ce38934ac4b8a990d2c4e0464569348a9d08794c4a21a6619a44d1a257986910e44c57e5b95e214285f9a26797261ccc61cdd2335210873315a5324ed37c4d1445c99ab8932ec9d396661a6932bd3b48e8b611312dcaf3c9316e451664c8a673ab8b135d1ca97885a59374c48fa8691a5ea5e744905ad3a992ae499ba8691e26ba52d8947f9210b4ef3a62b1337276a1c8e8a6253bc0ac35908524e6e8da3e515313ac7bc2e6691861a9f59644a7d2cdb9d8932bd3b48ec351) (br 168 (k 5 8 0x3454f3126253254ab3234cc21ed15ad5d898a903fb3f125ca6647310a998b3361) (br 172 (k 7 12 0x34450d0b655874c8d36894f1f1365bc3c50e5ebda6f170b0a6e72cfd5dc493f244e5a191f50d5b029c498b61bdc8c4ed430cfa1d8d7b87a062f70f40ed20cec2d473dd0a7299b171c65d9ca62c4e7e48c9fa4681a1fb11a685e76bb31) (k 8 17 0x1a4a92e73a30cb94ccbc8ba5e4b986a3ccc97a6f89028922729c762072a2ee73a0b32fd0a1a892511c5524fd450bf0e50a38aa7121a389349b15142157b4ff72a28e41cbb10eb7938892511a455ca38de257221634c913890a690e2a921e8d9538931254ec6d22c69f91b48d3a46f1a44d23a2e249fa8bb90b7abac655d7b9f8c348e6613322986b72a53aa2de4284af266a3a162e42e268db13692e5333126691a5e44c69a5f796e57223e97de532b483c9332f25f3713323c4dc49da664ed4528ea2a4caf0af5b99aa2a65a10629a49dd489d7149163532a998897c8d131a2bc93f5153331c4b33610912e772d0845e16afaf7794c952348a9d486692a99686d219e3c9c44c4d254b4239435973314cda454973a90489e4a92469998de599ceae24bd371365bdc7135d)))))))))
(br 146
(br 104 (k 7 12 0x26293da4a92e53931262449a893b49e7249d3ba488f24f1f5cc1c49d3b3ad6783c643ad31335278f8b32d4cd4ecd32fdee4bd3148d3b67c0c979468194258d9a4e569524692a6620db3292253d4d2f45e4e75c3c45d7e938bf4b87f28d6e50d232dc98a5b4d166509264bd1ca34ec9da3e98afdee6193b4bd0f21f3147dc713) (br 84 (k 7 15 0x49c47cf75f89da62bf5d82fcca4d2748966491678f617642da491698391d67b34c3497196a458b03062a92690e5692ce9fa9242e24999884eb14b7758c52d4b793c3cfb025dc67b976bf2d2176e234b323ec721ae531bd22c59f89fa96bf35e2e23e4d2748916ebb35db713) (br 164 (k 6 15 0x67a5f230afa8693d34878191614bc48a2b89e42459a5f9a4a1598cf285b70f0cf24ca72ed1f81c6c87c6462848916c538cbb87c5c49e2e8da76fb24e276cf29cbb47e064662f07) (br 174 (br 24 (k 7 16 0x44c81acd170a9c5e6213112e51c4d3b1c9e459a64691b69fa0e8bb34e244d3b4c471124822ccdb50ce45aa664cceb31672cc8fb3170241ea244d1798ae45c8e240c988a2b89fc49226a34ccf213669c0c59c4d074cde48b892508712848369) (k 8 17 0x18a5c9dd1f0329fc37af8e24698a5ca3221e79144b9265164514b4b6264660e8793c4c83a2dcc5464b93b98cb4a7291a3e7da1e2a7395a4b94662e9f0f234d7234cc34c871244619e4cd3b869ae4991223c99a771d85c946791c4619729911a3899a772285ca32a8d3ca8cc4eb4ec6293bafaa24de3277278793dc67a8c873351646422b5a1e96ab91a68c9e53f030994e519136469a6b9266519e6062fcb52e4b717e50972bb0f25cb8e262dcb52ed1933e1e44df6db05b98a5cc7c5faec5a946f7898cd45d4d4ee0633d311d650ce51922e4ca3369878b71a5692e49b226c55edf6b3)) (k 7 17 0x5cc4cfb43c89a1e8cacc8f9722dd764661e7d9eedb23253ea62e5695e65ea6c0c21e71284899cb22c0ac2bc8698c972e88b91088c9fd8d1ef693ad3228c5c7ba468f9f68787bc4c9cc3d19598759231343cf710f5b8b962abe7746496a729f232b38b8629a6b92c69dde5390775f8f24ed4666a244d9a659a645198d4b5b363d7e4edee13e91bad3b97841669160613669c0cfb44c9cc3db771)))))
(br 140
(br 129 (br 166 (k 6 12 0xc33ac711a44e52dc4879288c21e4d22fd4b36d235d28627675d2ca32fcf722dc4245465f9b74934234ae22fe2e5aaa45c4696789bafccf858bf34cdb33d6353ca949cad2d5eed1) (k 8 18 0xc48a2792eac4a72692d46116bc4975624a234a24b19a657a4429c994e53b4cd7e598714cc99678cf2eda62fd120d228ab27924453a9f8962a545f9122fda60845d2c7392b551a49148faa249a6629cb525cd32fdee5459ed119e49a6626e49a76d385976449754cd8aa90f756cc51d698a8a7bc2e6e2a73753d4550d498f8bdaaf315254b57e3613331262ad17662a54455262e2978956d1b5fd432b68e1a262cde463dc952939d2b666514eb17e4a98a7bc5c75ac7532c661d1e735d24e7589dafc5db4ccf2cc44a72c54a8a34cceb1d695ae8eb4eee20be9daea9cafcab2b4c36885157b8b9a375265532d23e53a764ecb329ca91b653abc44aed9e5c885bdca716685b3cab688bb52cd12e5a622f454b4a2ccc9989c9a4458bcc4bab13592673b5f87928c53a7667afd86e5)) (br 131 (k 7 15 0x35cef5d26696e6421ebacca2caeaae99a5b7115d17539628af5fa54429269d94747d3b14ea1a3eaba729dd4d7b45e8a1d71f4dc5aa4eba29cab50d1f33cad2de5ad10c32fe8a5aa9a2a269d154d68d244ed6e23eb949da657976514b52865bcec4594eaf16abb6781a62eacaa74544c99ced7ee5) (br 133 (k 7 14 0x12d4ec8523e53469228bf1458fb4d52ccb0a23ebf2cc5847796a3e498bae2b152b172baa694b4cd434bd1f8b8a5b32a8cdd1b59d24a8a7698a922674944c934c51fae8f733cab2b498a76b730c59a267596e71c5e5ad127696a260859b9e53b4b4a344caca772f266a2a5b17619764dd3b4bd1f698a1af73b2ec96acc97a5a51b0d9ee5) (k 8 18 0xa1a72a394719d3926e5aa6cc408b8b55cbb5f856a72852fc61394b3244b5688d3ae8d33452a2558b4515bab9535ad575165a97d3c6895272a5a57c9c2fca912654b14c38baa61ef176892747d3318b17a49174bca9a5f39057afcc530e2e68cc6ba36cd19d8b34ec45e6297a76bf26293a76b736c93a669791f50d6b4ce7698b3c97b12a391b4cce34295e15ecf9db0dca292b329e98a4e61c5cdba6c3c43d17618b768849d373fade10a9d4b53ea7a1eb32d428c9f96adc5988bace7247a362a6b323e6e45e62bf35dee1374bd2d38d7f1722cb530d7645c8b91409eaf714931762e950249c72d24d9d8baa58b13))))
(br 156 (k 8 16 0x345ee5da3e62c4c9b8b892aaeb151f898a5aaf137bc5c48eba5b5136ac6bbee2e45d3b44d2772c1c4dcf78ba36ada463ad278fa87031366884a88aa4b144fccc69b2ea18bf50d2a228bf728bf68bde2e1a303938e53445749945ce5b997e2fda3034ee3e18aa89a62652a2293f33d1fa49cb038d834e3f177d827cb962a87170c58ba544a88ab31767db6c669725f986e516e5f8bf7bb462618b1718aa1c0c5b97ea8b6c5f99a4fd8a950c530ce3ae914c492f36cd2625434908ba2b461f31) (br 152 (br 135 (k 8 17 0x12bb1114e5389a2186e5ba8bf44d0a2fc68a54dba49a41c8856e43948945a106194e125169125ed1a4e241a250b94bb1c4ba871ced74d3591b61b66197e72dd54d214d21caa733adca44a228650d51bab3a56d7495053afcc333e865ba4ee5ac8db59d2f0bf72aa359c49e46796152569685896284ea92b48e5576b3176257e2b22893a268d2851756119eb768aa438d9a4eb5223e508a234b44a1c0cdb0d717ae8d1a28a32cc8b2bd2a22e81a8a51551d4afcb72baa296ed1548288d2a2b471299) (br 137 (k 7 13 0x1dd595a4b927eac972b4a7c24a9a56ad24c972b305adc65bafcd78b825caf8b93abf4c9f6a91175f9724599a5d9f6db0935f8a93ed762166da659a137176258a950bf2e62e599f6668af2fd86e50976196638c51c2d6e5f9692645f93ea9334a2946b92b45c95754946b738deed1) (br 133 (k 8 17 0x574aed441329152569aecfc3ee7e8194f3ee92aed14307699f8d895a4ca44a96357b1a6ceda549aea9a20649932955a4b90bb5f98aa90d349a2854ca953555526febf2baa4d9cb09a34399c5c17e995762e1338bd76b2266a8d65a218a5d91671c5d52c4cb4ac946554cd68869968b34a8cf2acaaadcd3315532717b819165ed662cd9db485cc0c8b2ce92625691a4994b52a0a6459a499e84396245f96e69a65531b) (k 8 15 0x59ca735ca3d5c539a2f7177374bc5b4a934d765b4a917e5dd0e660a9bc9572a6b2a4dd54d62856b435d39468a5e9912fd08ce9a5a1d4932a917baeaaa1532d688bf344cd72d645487224b8aba95a2bd5d4cda4396ae34e663468ab97bc5c7292a344cd30d33292a6b1453d16bd9b6cf81c9cbc9454c972b493f4ceb22db3f53d45dc8ce33cbb5f56722c569a229c538cedb56d7ed31a2728d1a4953510a76257eb995b6d15a59c9c2a5692e6ea29f12c581a771f1692e69ea685358a69d758939457523491a41c4855d4d3692ba72ae45d9168baa493aa254a66071b0e32f63468a9fc7e2efb)))) (k 8 18 0x22e91a3761217131f6a1aeaa690b50c6b97713b0aa489a163960e41d032a6e3891b691a360bb4493313132fb8b84cb948b97ed1838556f6af9a6b698a7bc5c719ee62c4c91c0c89c6cc4c7c8fa26992268ba06a9b8de42d661a9e89b950336c729b681e65712f675d7712574db3c91347d1b40d535116162a8aab8e3544c4aeac5899139196d09754aba68c4e3e0d15f9766b98b134ddee0eb9f8e5514a98babb3756c5757e619a272c4c2a4d1bcaaab6c7e165d4996641a4998b92b5d17ee51139f83f9c653ade2eaeb460e0c5546ba68c7c8ba4eb6cde0759))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x10000000000001006000000400000000000000000000, 0x104104101d6519400410000000000000000000000) :=
(br 151
(br 86
(k 6 13 0x7bc5d234b48bc7c91a3efb0a8cb617131c65c926859770f51422f2d1d56585d2487ce41cb655354985a2687c645c9f69c8f28ca1f21)
(br 91 (k 8 15 0x43eba72a1b311cb454e43961a89cb44092d38c24898ab5c4c6d34cf0968e486aa234a91e4a725ca1255762aa8cd344669a42dc53b4f9af7910b98885cc69a43e929c91358477a3f498488fd7549396320f6af232a48a15269b9529a8ce142671ad0b961a21b4944c47e1b3921e89cc6aa2329bc5caaa42aeb2b0d44c86c247b99586a2684e3489a325c612264c49339586de65a7510b44d0f4ee324250f5751986aaa27d0f39429d9e8b9564cc368a2a5191ca6be547da2684aac1c61a85a27239687bc3d3f989099cd943dcef869492645dcb51f4853185a2635d134ce1e5249b4e6129d10b98a7247d3b5363242e5b51) (br 81 (k 7 13 0x10b49d2b3ed390c733e161a3037b9f72116b344c33ee629ca8b0f1455252d8f9de95c24534cf859097b9495961f191225d9724b4b553585243550b5a6a4251e728fa33b53a86524430d324897275d085a986992165dae4791720ca12488f225c68b92ecc3b284c8fa42ae45dc24792353b0d) (br 66 (k 7 13 0x11744c20d4735ce543d72514d30d10daf9a6b2aa3390a7344eabc8694e957275532117e61c24969ca869172ad3bb2aa319157ccad2bc8af137795968a47d1324e859370d9682764e4dc367243d0d8c89cd95512761299) (br 61 (k 7 14 0x8fa175f2f2a893b4d1a2509727515e4e94e6899a619726b95f9cc5c8ba2685a3eb291faa90b3de5a3de8a9c91f38c7b9ca9ca3e42cf73965a989d48f9c67b93485a3e7b91f42e8a98d949d86871584a18487ba1b654b4af47e3299) (br 56 (k 7 16 0x38cd7091859c6bf33c228fac7152698a96888a7dae44850d17f2d13a3598c87c5d4d42519859c6c309d3a922bc891c2aaa21f5d10baee64ca914a9595552548593a27491caacb0d9890b596a22bf5d2ab0d9c8aea1b398491f4ec3aacb0d8c8aaa726bc7c5f9730b3de5a99) (br 51 (k 7 13 0xb92bccd30c5f99a5590b4cd86579525c9241dc5b489525797361232409a233cbf5489d092755c95f4d26669936a8ce48ba2685a3eb290b44d1faa91f44e5a44e8a9c92718e6797e5ac2c6396a9b3be1a42d1327657c3c96acb0d8c896d8447d434eecaa8c661299) (br 41 (k 7 14 0x1225c9d4ab4eccf04fd54d7bc9194b6ca31c732bceaa8dd49d15e436f21a465b28732bcea4353b6109d2be128c8c724caf548a95cd346991a4daa33921e85a3ea39aeb29034ed6547eaa55547394d796a8a43e722861243e3250c2fcc77199f2726cef09a4ec2cb2c661a99) (k 8 16 0x23284afc7193ac322687a32b90c32acc72bd228c9521d54246573611194891916c7f408af5090b2bcc7548551d5734d14213ad3488d35caa3391524ada243cd7aeaca40d2b52d0f44d1faa90b44e5a44e8a1a75d554954b6720d69d5e42d4bf31dc6679ef2750c98947244e596c2c9b1ee5aa9aef86886a8a96d85511392d50d3a89aa8a86124353b47d2d28ebf9ca6ba1e86d944b61a89a1779276a6a5b518ca642d8819c6c32fcab1865fabd22508cf3ed5229ca95c90f244408ca391523f86b408fa4d191695612e65a9c95d2550d989614ae1247c81256327515535e5aa294735e628cde48ca8a96d453249)))))))))
(br 156 (k 7 13 0xe33dcfb40c434e21c44d1945168c24394ea4e92db290f4cd3144ea661a64989430d34cc7d2b84898d752b5161e89a432309dd7521595555161e9686452d91c7d4d51e123954586adc276b2d754d51d2187a5aad1c650e3e99b1a2748a1a687d74d124f2d426ca38d654cd8647cd10f7254d198a1e89846c7e136510d7197699b0d6e594b298689cb4754855b17) (br 86 (k 6 14 0x42d5143c1d5510b996927318590b89a1f4d04b6f21287a269313bd0fadd3616b2d24a8d140eb4d5c88ba274d684f2bcc8485a46a4a771921642d134ee321ee91c2d133ee4343) (br 91 (br 161 (k 6 13 0x1c7233bcf74cd1f4c52124699a3e7bc6467a6690bed132ca436620af72a8eb19af658ca424c4fb48587172328fa630b) (k 8 17 0x8fc3d0b5450d4252126e4354f4dd1396aa2a49458494590a1445dca6ba1e848b1c5e6299113abb025e692425194f8bb4cd8696889cb5454850d25aa4cc519858435c65d93ac3179a49552ece5969430b8b8bb234434fb719095db0e774d137a687dc8e62a2a5a534f73ee428fa264b54547e121d63219eae8e24c9872d425212428c92d98d36178911342e62a8a3e21b4da4a8a2628ba8a9fa774d90849e774d4fd4547e12526337f137526ba89a161ef0f45d0ba6a8a1769b93758cbba6c2d139692d49cb8a4f1f849498cdd489921858f730c2ee5b0ba6887d5cbc93a8d5962f6b262a489f2ecd73965a43509b2845e1a9ba272d26f214268a0e585a128ccb496a6e4ed241cae32ec9d61a17170bb4f8e361cee9b61)) (k 4 7 0x47d314847bc64fb40c8f9df0b)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x1006000000400000000000000000000, 0x100104104101d6519400410000000000000000000000) :=
(br 184
(br 139 (k 8 20 0x38d1b4e4465eead1097ba6638c90ccc84bdf367b0bcae5092261aa290d9ca428ca4a5690d495392b6ee8d0b1a875b40d9e2733b2bd574b5037b943694ef4b539465c6276a4c354540d394b52199cbc24e1a56a8a4367281a5a9090d3ed4e1df094e5254b51971887add5b2b576c3077d361aaaa9296a329c8f744cd74350f18e759ae87a3c7b9766723e7b9767b9287bc6489a3f09206899ee86a1f251c6ada66c30d743e4a57e8a33d1f3de5a3bd2d8487b9c74d496329ccbd3215d8ca9ea4a8a77939465498faab094b44e676a7c953723f132130f1395352f30e5a87bec2e4994269a5e497d16c21425c9334dae92f4eeaa536928c884cbc695865a92c356e172b4a4b0d24af71af0319d584b0ec5255356986a07494e44ed2f869deaeaaa9cc24869ef2d8d8f70f75258e234b72d9d72514d494c381c655b65) (br 145 (k 8 24 0x1516b98f332ecef332a4b8c6797671a5f0f0a12bd3b0a3d3ceb4ed63d2b0692b02bcd24e386c6cf715192c0c38d3340e1afb21a7b9f681953214e52d12559887c956771887c9539ad8d3a78d3a492fa18b750df7091ee81a76a4c6484a1a8ca5a2b577130eb46c678a934e3f0327627e9da7d4750cbb84a36f72f684a868fbec2ee13132922648f4cd52979d70f92913585495345dd0e8a40d1343c6163e5ed5f26dc6898b7d7d7b7d8f7a1c267228650dc6495612a55b50df689c2492a3f0346e5a38cc74bceb47c67a3f031394ce12b6bdd138c8bca12a48eb9da6f4d29aa4a3296d84719225dd0c77adec2a86ae8b92665a8c943a4cbc21ecf2ece3a699b3ad2f50e922e65b1b266a89813358dc2b361a73343d1f2edd64ed51968bba1c961b65) (br 163 (k 8 18 0x12d1df25464ad11392a5690a328d23646dee5d95a4ad214651b8907dc250d4664a3dd6e56a7c81976719f6c305469b0d8da3e9c90d8c90d3bcfb96834df675a3e55637090ef32aaf0d44d1992d94226759ee7db0f0947d554dd0f92989266bda87258697959d6143c5bc368a1f6ada862fcd1bcc2477a870d46e5a425499c88dc250f44e321d6879f72544d394ad0346ca495e50af644d4977a8695c3481c843de12719de87a2643d13b9a93190eb3ee1290a068dcb69b2f) (br 166 (k 8 18 0x12550d1b28cad1ae958cf24ce33de3638cf743d1e9c90d4650f5190f33c7db8cbb21ef75b8848f31b465391f68790f7badc87a8f5a43cfb23687a12f754492b8c2856ebbc489ca2690a5a8cadd2521ea3a995a570449cb0d8da8a3ee72568d72b64a958f74ce4238e328d206869d677a567da268c9463dd6e56a7c878b72b57671b0c87a12569254843be1b1b3ac24cbb868d72ed0992a7296c4c6b94efb40c5b9530f9992d464a7a8892a670f23709236ada5690a32ef2870321efb678bc8f24ca7295c34a8c3c86a069bc6d2d09f31caf2ee4a87c2456d2d2be126ba9f197b8899dea1a930d4e52d465c72f) (k 8 18 0x7b97e9fc0ceb46e4a46d51515de96c247ba7efb25a9c93331e4b1304f977255444696f39516127dc7c3ecef92afeb0949a192550d37899258f8bb35d2d545498dc350f1ca4c95ab0a5a9ca4b19047e06b19c65dc4c3dccf4f8b75dc24424eb58e7e9ba930f92842ac30935d7753cb1aae5ed5550e6687c961a10a4caeb1f43cada2838cbb89c0cf713b52d45625994c8d2625730d24a48ac65dc2452e1a81c6e5a05bde4d1545b5525858fa1eb095189c26721ee46d132d9435752553ef23dcbbb1c250f0b69ba5aaec36332f24aab9199c91f3de363acf743d464b5454e471a3f2530d3256884a269ba1f250bf50e4b0d23e86a1eb1d1454b322ee129bac72d4e484a1a89c665f53)))))
(br 190
(br 166 (br 133 (k 6 13 0x1573125cc84491e573079224b990d25032a545189344a11e45ba74295e6922857254cc426297d256e525035185569250a07318dc2415a8dcc53f81a9319) (br 139 (k 7 17 0x13910a819428114257a64244a92128ca6481f442452b9daae81ba251205ee5d8719eeb723cb4a7286a128ca644ca76ceaae81e859e2930d4e545486672f2369c95a2b4479465e5705e49a66c24a91e51922498a129d40b728d119568f792a5e23d1b232ad40884e356f56c98ccc84a4a8cb3d33772423ed0d5393a4348d9df09465c62b487add76c3) (br 145 (k 8 14 0x604bca1b4913aa8c0cbc8bbc69124eaa221a8cadd1b494ad718ef40cfb1f681a4a51d4c9f6791b4648c9f70355def89272a8b02a48ad2ec9d54456b8c84a32f7c48842bca15ba4a43503518e3568a349471ab4420e33df12b72b53e494ad10328d4cae21ebb2249d544e33dcf62ec869de87b8c81a433361ee44369254a3224b7963551274fb819422b52530e768113a53b02ab9ee99942818f738c87108b9b3aaf55d0397886a9cf738cf64350f40c9d4cd8699) (k 8 17 0x5cbdce32ec5ba4a56a328121a92a428c969425194095c9c95a928cc8691340d5792a32958bb049148ca369295a2115a43d097baa2495197192516e92a059f892326264a38cf75b95a9f2644ad1b50d4692889aec7db3ce33dd6e3dce35693149477b8c9d4ccf71ee214cd4c46d2628d7646d2b3edc6c32123ed4e4e851866752249d2138d1f77956d9e5e50f3ed03718af2373b21a84d5d037baa214e5d9c6610c22d14e719ef8d1de5da662e5197b9c67524254a755121290a7254a321e4a981942a4f44423351b1f6af6747192269a573b2a3571530321b4924a86a428c8ee4850a2a6062129d5e693d128844eeb0913aa89e490a9250a247ba06a94650221e89cc484c9417591d09612d5a55749a2bf395a461576f24e5a539472975130d1c667b3a9dc65332f)))) (br 133 (k 6 10 0x5d56129250d791e4a4a87752b6bb3125e22f2f2b663450852bb89586930d262a2a9299ac233e5f19) (br 139 (k 8 17 0x2ab31515394642a49d292525999ca3254a14719c4719ee7b2ecd3250879ef2560561424d29c86998c6c86a4a464ef2ec9ca32f71319ca36b0aaf0944ca4a7272a8afb434d2b72b4548569226ba1f5d98ac272aaa2867ba1f5d5b4d151c43eba68c94e59c887d75c15b4a93468a28a729a22cc8a61ce49895eb744d0f5852f496321858f95d616333946e124c5554661a991691e4a9989caaa887c9449e4afba4a8a5261a3dd0d4bd258c91b55e1281) (br 151 (k 8 17 0x4650d0f72ece3bcac63893b892628ca1a8111e691095750f5566221f099290f8c91986a64408ba38a4a569312132521f19435322d2f2b193a1c49d4087158c9d34887aab3115a6ba1f2521f192aa8cc353263212b0a1a72aaaa8a728c9394c487aece32628caaaa8a73636949ca33792629daf9d45245dc9545396124c60655525869f6ab20687a1a8c863c7cbb275033dda647c5d93a99b4c4ea36429a78a4351948aaf3b05dc9551524e5516129c9c6425ee425f6879313dd0f8d9795855d4c55534a40af3498691b38cf743e32cf) (k 8 17 0x1773f84a9ea4c9458ceb92a27395445264ab0a72a8cc519071a071f44d199ca36e515d5ed499cd1543296aba870d149849ee81a267295d524e59ca8aa181a6931b50e32085585898dd261aab858d392ec9f0946d1944c42abb0d3ec3dcbbc48eb348c34cb4c576128da265761b5792cec7b93143525af931435252868123e7ba650e44d4346c8dc0d0d559394954367909465452333955c899f686c96775323298a1a4093e50d1b34919435315153249498a1a34d1992a645a4951b50ca1a04274d329e4abaac2a1a369931892ce5494c4ea50d1b20492a32a2a62868e327442994391b40c92c35561a68cc949cc6d436788cce5434c50d55c34e127da1a4251b5ed0dabc967747)))))
(br 196
(br 133 (k 8 20 0x11f0a4d566226355395475748b2ecc396a3284c6c988e5c19194c53258d9e4653142636b7262ad2624c50daf89749d0f3dcc70969d57e63a3c852131b25aadd38b0a12bccb44a95268cc50d46532149aaa1b3142484cb51967cbc1f661d865ab48aaa8f2d4bd5146e13572062caa48c6ef25d273dcc733c40d654ac932a66240d794c61a96a32991a22444850da3afe75554e53ad0f27ca73bd864850f5fa3e5e3bcf706798a5a84d542a66284a428ca4446521604934252d5f9ef471de5f99ebb26f0f396362a2a2c35190791d6628cd244de1a84d5ca38a3a055d484ea1d6aa215551dd3e5d9cb2d1493965a524d1989515253186a42a15b8815e4b952489a8abca9e4b6ba68a93191f6a7af24b493de69268cc4256b6d5d8140d12c68d1574e5a4c855b4d) (br 145 (k 8 18 0x9bc0cfb3bc5bc3446d13a3a1e8192d40d4656aec435394257696d444961e77a5a8c8a7a5f1b84a067db3c92a72262b750d0f46d2584a3227699225195261a16e9fa4b097db8c9685dc954384a428d925878449af038cbdc139939333147c27ec751cbb5bd0d2546dc67592d2ec8cb3c4c9a25d8bb929255692597aaf1f81892cc5394b42869cb447738e4aa28a9988778fc248f939496071946dee4947b8a96789f719cb0916d9c95aa4a4b1f7d9092ece322626152c59aeb1a9ec0ac2a49d69cc945498f346df318792515f2f31c7790626503494fb6b93e72a1ecf232a1c7c2654d30d2f46dca4193e87b8c225195b8c351aee1b65) (br 163 (k 8 17 0x40c8d95af7274bb1214656e9295a8d16e56a7c7d976c323e4652d9c92d4656e4b636568ef46cfb465133dc89b4e4b652128ca5a0e2c793b0940cfb21e8dbdc49e06a724a9ca32e34c9193bcd31093464a96a1a3911e691ae31dee3ed4e465c6991f9855bcbf24ceb4b47da1a3ed4e6649134dee4e54571a64c6469133dc96a1b033ed5623e8cbbd1b3dc8dc0c9bc3cfb6793156d0d4851921a9bc6c8dae6ada86e34ac86ae6aba5af73ac86a3690c0c495c65166f0f20695a1efb21a81850adcad5dc4e9b2f) (br 166 (k 8 17 0x8da87034dcef4acfb16e8dc3c8da728c8ef4de263bd1386a567db8c93a5696d44878a8c3d6e56aec4e48f264b786a5a40e364c61e1772543e12f703ea1292c3d2b2368c9aeaabbcfb1255f94e436867dc0c84a438d1f77915d495098790f7dd6d9e4252d29ea21792ee1aa8a6f1b3bc4e61b134ac86a57254b48dc648c8a9988bb92c3c86a5afb7182de891e56990a570d4b44c57986a7290a5a95c6c20ec648a729697709139b2a5b190b75ab0e929f684c3def2f) (br 169 (k 7 12 0x2131f54496b8cf70d78fa365390f5d8a32b51b7bd7c8d9ee3dd1f38d464650f56e9c3ed6e8d94656aacaa9ae4350f7b90d59ce54e51971a647b91b28e064261e7db3c46d033ed0f6792da89032dd0949cef3edc63ed0f8f90f46def3b) (k 8 15 0x49549435094b519139849f640cfb71aa2538a32b48cadd1b7b90343d775f1198f9c64b5ee4dcc735c7db8ca715a8dbdc51aeebfa722686a3296a123ecd70ef5ba36f729c56a1ee321ebbaf86bc7ce33dc539ee5dd7f4e630a74263e93a368ca265261a7daac9c9ca4351b43dee2fcd728af756d264491f49d1b4350f4e90d46d1953884c7d2746caba131343ea24954543539465c69912549e06779ee4363623f0356cf74950d46e127d886d5c9187a32cf1f66ba1e21b1b233033ec9cc3d9e23f25448eb21b1b40d0f4e92d47ea21678f9de81a4f09236778c781c4c7293f0d23efb7190f1d687adcad5d834e4a96a4f0924b0d46c9cc3def3b))))))
(br 202
(br 166 (br 76 (k 7 15 0x1034b50d24a8dc251919e44d0d4251922e6c7b95aa9a66719ec4354e71b0c584a12e61e1ca48aaa77da4b9077d56d2a2de61a22686a0650e66626347543c91396129699d21b652152d8ccbc303995e662a2ac284ad220696d744895a95b44a98c95740ca186c2c869a16055184ad22a50d8c8c0c25515e569466ee4665e38d873b) (br 64 (k 8 15 0x30c752ec21f3184a2686a32b7206a320696c6c2260687a268cab486a5aa889d90ad21762dd2451c9143e9289a1492976b1a272d2861246d0d21a81c851211e4ec0c8496a85549494b6332f1ee4650f51890a327ba16362ccc33dd1e28477c2484c65133ec2a59e5dc3cf75b8893ecf756cec2a5c6679ee30d1e2123c9dd2d40c7ba1636214a113a30912450ee50e6c35d0a509ec634ee7290a50a34424fb7193a44b0d6e1c696d25691ef192255b17) (br 208 (k 7 16 0xa95e51921ab4a322d28cadca3a99531990d5a5214651a92886a1e8cadd3e568e4237095e662928389425bda509145615e59186a5a2a4519090f2a521434ad8ccbc47a4a4b4af5b95a11997a3d2515e508a24ed2d16caf2848ab7232ad15a5725a8c95a92881bdc8ca5ae34ce5e7b1cc5caba5a8190355d2d2851e42884d5d035188ccb4a15b95b0b) (k 8 19 0x4b485705b14652120751232bca2eaf67449585436f2e0a3290dcd81232928352dc90a1499c953a3ed0915b314950dbcd2489a328688f1725dd94b295d5330e46388c354c4688fb2aa661cee3621f1b3d8f72eccf0c38dced462bd2d10da488f57942968e4849f63961a878e33dc84a1e86d5c6534d6dd690f2ece33deca38d0f2ecf74f9314850d395194688938cf731a72a34122ed873b5b8b95a4895252d2069dc655a30c4eaf244adcad1092127ba066b9ee3643c9147919568f731a5a5cb652f24271ab295a72a356e398b92d40c93124969c49ba147d94942519224ee4652142942b710a49a06a31274b692449498cab617b9)))) (br 146 (k 8 16 0x1de87d252d3450d2a4a49314b61254a051929284b0296a6e98a32691136b95a87a645250f17687c24849e4a94650223e3361b695850921e43f1f4929f193490335cb4b330f46509296a7a5b0d4ccbcb1931549d69683ad2d3aa045d90aaa95a6b9f6ab33c4659e558d1434ea388f66921a8ca1287a665f530a92f669266127da264b61a8c81d50267b424cc250f4647799a96c365f4718184b828cad2177091766b9ef1b44d192255246513688c196e51c2481c6c34c643bf068ca0424e12fba48811a4992e416e9d408d34986cec23f493dcd156b1a292792a519409192e74221e6b977691a954b0a869136128e7597687d247bc64d317) (k 8 23 0x1eee52ed0f8ba8e5e4a9919022f323ba9333109998c352d2d2bc82e8aedd495389525cb421c45dd49a4a30e2518f254a045a57512abac261e6baaa995e662212a29ca691ec5d28c85a4840d44266a35d5263228b69425794654986a5a038aea6928caaa66d25ccc509664213753490a86d252dd8cbc21355396620d3455561aa4842ea2a4b963361119555455265e2f32f96ab4baac2424a49af75264a4972ad04ca74b554b824aa935505c9a4e2d0aea40ac256b96620d27114ba4af361684812655586834d24992a2a4d750d8c88c972ad6c65b1b)))
(br 208
(br 133 (k 7 14 0x72a8e99ccb0250ef32d179978a1de56196aa28dc24a9aaa2f29933ca2ab69bc5d559797942687311479694f46dcaa2c64424d12e4a96641a299cc95252e1303988aaabb31604aaa6379263512a45ba8709968b492f516f299544b91319794693332a160498c0e1a25689926dcb0369665034b64243c4365e56a4295a4cb1965515854868e95cb44b5213455a8dc0e334d) (br 139 (br 178 (k 8 16 0x5e443d37ae881cc9a3692ba4a9a2729b93457254b928791b55c8daa7533112fbcb92d4d141868a3dd5f43eba49dca57c93e164b390b74951b98b5289a06349521c6fb26d2757cf79ccb49294d4bcc2ce5257ba260997292accce468c9607190a5a65434cd25cca5aa28d2d48e33dd47303334dcb91766ba1e9bc94a1d16d2133796a6625354550e330d2ba47dca39489ce50f2ee5e10d5dd14e543d4755d5d0bb3948a3d9874d1772d286c29ca1a52b395b92f2ae5da669da87314e63709) (k 7 16 0x21aa717ee32ae96a0656aec31e5a5d8ee578bb81bdc212a2a4c9caf33b33e5aabc84c0c8ccb5ee4e5694952d465c6272848eb8d1f69ba336f1ef792f2e32335b1f6819c63eedeab17998ad286a4a96a428ca045bce356c6bde5328d91e216789dc35034e52d486672f11e8d8e34cd135683de3692919568ad40e6cf65727284942aba4296a063ed0d53ab64349cc25254652d718b72b576c3)) (br 163 (k 7 16 0x4951921254a42b4a728ca345d9f671b0c87a5a7b91b4e606496ce15b84a272543eba465432451b4961b6524a96a3286872abb0913192c3496a1b033ed564950f46d1924b0d6790f46d1921a92a8a9c9d67da1e85212909ee899d65d58787abc84a3687a847da2687dcc4953144e1290a568dd5c2129cc9e1a90c0c81a428dcb69b2f) (br 166 (k 8 16 0x96a12f7232e321f3321a8ca127da1ecf232396369295a4352146525d688f21a90a32b740a348ca729295a21ea32671b494ada988414656b8cbb10f8da4acfa98cc90a32929194088ca1287a8d2511243d9e719eeb72b6a6572329291e38cf75b95a9f12584af2b490d3456338e329cd94938a35d9c6c3049a065ca770d21a8da077924a4ed73b0af30912740e1b394b5219985197f094cca7a890d4852546487c252d23284bbc99a4aa8a870321efb67919322b9a7698af29ca330d4b49ca5a98aa2a1953031794e4e586a5afb7185ca769cc352d4249ca4296a571b24a84c3c8792696c65ef2f) (k 8 19 0x1433ecd73bc779af1f21a891f6a72745795243d8e5abdc8cb8c92a5a9ca628c92d4c519869454e5192328dbdca7232e321a8ca131f4c939175251c4ad17e6391b43c6b7b8fe4493a539c62327121a8ccde3e9916d7c699ae489265393a3950f7b9c643cc727487a36f71f6a72726bc7c515ca9c95a87b8c87aeebe631ae4263e5393a2d4c77b9c6424aac3484cb487c6539af9d44263e93a3638e268c8b0d15554b5314661a2e4d17daac1464c8e3033ed378fa4e8d9258795550e1a8cb3c2ec47d573deba93ce563394a2d9e1244df65a5395150949c4da4e699a3258195d40d395161e1956d43e326c444a336150d2586cec8d90d205467d95a18ef723284c7c86b8c7b94e465c68fd7d322131f18ef738c9ba628ca724e65b5f3a90946d192330d44cfb5591b43d1967919515554b484a33252ba92ce67753)))))
(br 166
(br 76
(br 133 (k 7 15 0x95c9d13cc9523951355547bca132d2ba13aa8c0c0e71aa8cb73240c9354972153472cb7fbccc41d4832459b39732a28a7a6f27516d2a8926509695e6ae48d3181c344bd85a3a1e1232f46d3f4dd0f2b52b498ad43e062b5b1585794ae5b19) (br 157 (k 7 14 0x1dee33dc43e3692b3c2a3796961a9690d9cad21cb616e5514e56921e72e061221a68b3e32273094b5254675a452f69390f39539678ad345ee46ce52b5c62268cb8c43d1967d6c879c75123733212f7a9ddc9289c9ae86de5ee4953944d0d465c61f71754d0943d0d4645c9694e6ae58cca395a648d945a96e81951ab9af329196992295ddd9f2f212929121230d3edc6c3) (br 139 (k 7 15 0x81a128d9ae4661e7290f9cb3c4655a879ca9cbdc98a5a56a733321e7295ae32062fdc6ad9034b4ad998e52de42b1ca92d4b3344d37b9ec46ecacbb1ab78d1144b934deead90d4252d9993967ddc84a32425314e519b2af258d393950f4adee50c96bdeb6435455e5314e51971850a12abaf30d4e52d99cbc284b786a5a465093ed254354e4652513677a4c7760557285c6c3) (k 8 16 0x1cb0943d134351910343d9e5391b43dee43d19435c7531097b94e71939679791c7091a7394648a2110f7b9c640d0f678fb21e9c9cac2c2513435192289ca3692b3d33274a738c72869a3365678d633c6b9993a465c653914439b0fb4254e4251b43dee71887bdce3a99ec4354e43dc6c30aee65c92a5612e61e24e89a9f650b5574ea30955395122bc2287230a14934eda47b942b928ecdafea292209d2d64e4d9df69aade61a147aba0650c9e7244cfb4343de1e8da2686e6486a3689de66246c8d9f677b3c594a1b0aa29cccc419229ca1ef7849099690d15ef729ccf4b6332f))))
(br 64 (br 133 (k 7 15 0x43e12c321ea4c64892a450d276198e548ef5d966a305fc0d991e5792a4a198a1a908792a65a51d0f8cc6caa97672884aa32d4352112f84a5a90a1b495a489464ee1523ca332d2d90948545435190f4464ea4ea7d0f3950a0f3795a43caa2a2c248950adc184772844d1d52d14296de59998a8aa8a42199b2af32d17e5dc0d498c912ad) (br 139 (k 7 13 0x54b8ccf3dc619668f20621f4921a77c24a9429ee33889388bf224a93dd1f1b292a2a6296a128c87721444a84f61ae84976669dc852844c50d848f2e54693338cf71ef5f17998a3296d965e2ec20ce5849f6e361adc7d93338d2da4a42b494944a32ad) (k 8 19 0x7da07490e321e532ad450f4e55b90f92a370924aa2a1a90a24a91c67b9f689ab42eccf8190da4c6481a1e868634cd4968e87976bad24f709dcca92b295b59543310bf29ccd2768e336667b9225dde4ab94281d46122930d4b4c6c85510775b90a2dd0398aa250c24f20a1346d284c9443d7584d24bcc3486c8512495454c5212132d548679c7494b6332f02fcf30d206bb38e9221b4944949548b723d9d5d42ad455b947307552ee4a49cef8da5f7912567983245c65dd2472a1e998ea7b9765d5124ee0498a1b51849494947bc86d22b481a5687b3c4968e5dac695b8e333b))) (br 220 (br 133 (k 6 11 0x31ccf23249cf7a387b5d9194861e72c6c52632117b2af3493454598a42ad14986a8a5963290a62486ae2f2a8a0c7510a9f2b4bb3965a48542b7) (br 139 (k 7 11 0x57adc8f494ad0e356ddcc69254e856d1ef2ad97699b0c7b9c6679094b52123440dc6999ee7b8d90f35d254797759672022c6606bb2728c912f725ae35684e90f5d9dcc6a14af285d110f5d85d9130d4b6662b5c64b4af7bd945da66718af7b8fb434f7b29ed6e39) (k 8 16 0xa323ca495e96adcad11b43dee998ad71d4c3ed0d5390943d0d71976c30bb5195a4350f5b887bdcbb15ae343871add252ec879125da8cad2b8a32b443d465695c4228cad21286a2687adc5d94f5f1d4661f684a9c9baec77b8c84a3687bdc4250d539375d8a17191b43defd110343d097b8a7998d1719635deb4f6226878f73d91343c66b728cada987da8c2e4cd2ce4a8f23289a1e5d9eeb72b53e3924a4256e49512424fb434ef71886a12b72b576425792129f2f3537b88d11a8f11a47c6d392128c9f687a8c72a8e448e57b9c65d85324289bec613451a33d4718cf738cbb39444d0fc6a8a9c9ca8d22adc92a7243d4643cbb38c87bdc43f1a72a728ca356f6510a8c94638d0f2ecf75ba7c1f6cf2ece33dd6e38d2b2ee4a4dcf743d47532b4733b))) (k 7 11 0x6042d5ee5dc0c84cb427e8e5b55d99919435c6bcd2422521424a981919484bccc6e666487a3284e15555d486de6932f2365696e435332ec2b69296b8d863dce34cd4997c5c465513952196b02464ad818479465ba74ad2125fe6286de6930b))))
(br 52
(br 133 (k 7 15 0x58496a1b172c286a5a161619526897e5cc5c5cb3e5e8f05c99f2f479745854343662969c42370d4669296a8a851728485ca132f50e628ca8a9921aaaa3222f2f5d543586629694355f062c3314b4ea2c287c64a1cc532b7) (br 151 (k 8 19 0x4193e6bda50f21f0921287d25192328f9ee718e3464ef8b9194e45c98f1f29c63b8ebe2fd562e4ab3344953981afd9e8f232b099d48d6186aaa98a5b1b15535e1a7da1e2c641a7272c250d14e6bbed5621a651eed32735710dab9a6ab9d91b38cf73ed0f679454b5194e49c9cb0944d373ec55ce3515cab09af0d2670f29286a1296a3246673d123296a724e6129ba267da1a30e1fcb21e4e549cc9a6ab94e25a9ce647b976d329fa36b1ee44e3e999c78f8badc4350f5b91f29ce3478f78d8e33dcbb1ef1b0491b23c7e16e5ca1331585555250d4b519233391194b47dce56f5f177251ee92a144e5c699a5a84c6e2e3dc7bc6c719ee999768dc5f4e7b0a92e46ba1e54da64a8487b89a4eaa495152d1434b9426623dd09969092bb319c90f4363299) (br 157 (k 8 15 0x8ce75b184ada969eee528696d74ab8b92ce667596a1d4920ea9d2cd37298d72e92734ccf47cf733931585394650d389092a4d143533251de6b9194250d43d9e263094951944d0d8f88339513435c67bc6cbb2268f827dc65d99e4e63f83176d31454e4e57192d4e59f57848b1c25a924ea2da492ce51f46dee292b0cc5454e519878a3a1f616e5810eb92d24c0a2492a8ba921e98b72992927bb02b94661ab7) (k 8 17 0x5599e8f2967b14552e72992129893992d5c89a1b4327221f251ee75d0e12395f689a3250e1ab72127197687a067bc6c5a4b998a1a968f72ba72a93310b72ecd389a925ed5f5263f090e5a298b59d9daea93199c872abac2b3249eaab0ce4ae9c61ca6ba725ca856f3152447d6e7ba263960719436865249f99e7ba3e831c67bce44659e7bc3c67b5cbb9290f1c661a1f391c677c24a4a969bc352d2ec52662b0a7286a5b333de371710f4e56e21ab755a36236f738d1f4c92550d1b1c49ca159f53089c65314b67244d0da1867c250f44d199290d4b6364b484a5a265695d5caccb0a46513426baa4ce498a92b0aaa86d0c49e1e4c4d77d9d689a1b2521a96c6e2f47))))
(br 64
(br 146 (k 8 12 0x86a867dd242dc7b5dac63ae1f094648f9494251943ebe40d0d4645dc2556424d743d1967cbc4b6be35d564251967a1e38d1f29c71a3e992ac87a32cf97d4c84b32a493153cd76791b4351355a32157093ed0d43c3ee1287a32cf97d1c548612747b114c323e892a6d240cfb436928cc5c5e569848f2a495221b49424ca5a5494247233e325a493aba819f7492c6aa97709467062a47da27692aaa395551ef2b4c26af3b) (k 8 16 0x1474ee124cad254cc428f7966612a8cb48ca26465318592d4c6a62aa995d68e5250d4c52d9194923e42a931909950cc62f4310aa89321ca338e5388f650d470916e549e4426baa39ae8788fa1f69aaa666245d0b43c85a4828cf3494247126284aaa998691f524858c9195465b2f33a4259d86aead88a1aa30921f495a4a90cd024951cb75849c42a61e6b969aaa66625753b3963296c6c8ba3e576168d91b7287529ed245d2346d0f20743a4881d0d3b4be322377908fd0d2f85a2e9dc665aad))
(br 76 (br 133 (k 6 11 0x2ba5755598a1a4265a1cb514c50f51e332f2aa72a1eb72f24bd618ca8a98ab45752d2e4a998a1a8495d4b4e58cc6c1ca62d77aad85794265a86ad357) (br 151 (k 7 15 0x23ea9344b920687952bc8a92e57998c9458cd798a261c7316661f5d0ad665478199987d4451ca943e4b093941eed743ed228e87e6579b090f51e627284eda6ab0d091b48328c3692e456de6623950f84d1443513b08f7bca132d04ab0b1f848a8d75550afd74ea2eb46633913939612898999ec9187a1b19) (br 157 (k 6 12 0x2b47da27391a7252624c5555461a21289ade5a8c95a1ae56aab314b636394d10e398d76724243dd06a934484c364a451ca3edc6c3) (k 8 18 0x8f9c6819f689ce50d1ee7da26d739498a8a9cc3c96a32ad14346dee495124e868bdd4e21f3946e662e4d12cca7719ec47c50ebaaa92b311c6879eea592a68c652d9c886c7c9cbde4a8d843d0d35e6284aaa96a32b72625152716b0344d0943d4b8c8cf3de5b390e33dd0d98a5b1b15a43d9e4363e1a2ad43def2522c5c1a72550e3e40d0f465097b90d5390f2b5c628b3950d1b272a1a375f3d8d73950f678cc878ad43dc650d0d46c9c9de98a4a8ca1ae38bb0c7d9de5390d43dc64250343d1b7b9258f8fb4350f67d4c43e72b0a4a8d8ef21ef72249ca871f38c7da9c40d1b7b91250e3e7194f5f23281a1ecf22871acca728cad50d1b3d868a06a738d864c52d10344d0f8ca1218475345c16b663392ab431317ba262a5f686c951b13144e724ea8686a369291971b0e2f47)))) (br 133 (k 4 6 0x25a98c6c98a5aad15abaac23aadd57) (br 139 (k 7 15 0x10d3dce347cbb2866343d43e4a2335d0c487d2450b94d19c872bdd1f29ce3152bb1093146487c948c9a339468bb21ae361adc57445244286bb253467244af221572a290fa489cc7d2543cf7346324e5192e65aad2ba56a06584ad98a7240e4a969ef1b) (k 8 17 0x24aa1a36869ec5d0a94b64a3ad2d9ca7c9696343e4a56aeab0913436864fe361772546c8ca1ac98d7a1ac28dadc8a43c8ca0675a5b395d56121b4346ebe6307ba8cad3d8a32b4211f8fb43cf71a2215b9495d5612b5191a272a5b394f9d42333950e3e43dc642519344e52a5ee2b51b2b8852b53e8713950d2584a268d91b81a1aab127848a2ce4e58f8ae95272c24f78d8a9344e5899395161e43cd18c884c6d431af2586cec27c211d6a19d44e9362d1ca875b94643d5a8d87badd1b2b4a35588f9eeb71ef1b21ea321ead9dd4c4b64a4b6723ed13a19038d89cc251946d0d40d564c5454b5190ab56e1289a33252c292c367747))))))))))))
private theorem closedC3 : ClosedState 0 238 (0x1006000000400000000000000000000, 0x104104101d6519400410000000000000000000000) :=
  (br 172 closedC3_1 closedC3_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x1006000000000000000000000000000, 0x104104101d6519400410400000000000000000000) :=
(br 166
(br 64
(br 70 (k 8 17 0x19a54983090d12a491ba891aec6460c34548b22070b07b913035696f174ee3224c7740ca18483cae244b04a1868277191e55a6190d1414268d153d2293a35089212c89977160922509546088dbbcfb26689a3685cf5192448cd16120619a309606cabaa743cb049186830cb29d2a4ad244cd51642850f73ed0da49124c5453dd52898d721477286128c82a662a2c3d213ec274a733d3e3dccf6ba1e2854940d77092665d9c7131430d2123e9a256c665e52d2338d271d70f4851b4648cc4cf7226fb2f2a4c368e3070918384a428dbdcfb44c1e4894e9a250c345495a650ef49e12b4d5d2b4667621abb15a8c952e333c2259af78bc94b495222681aa24ed6481a2648aa662858bb224cd244559769d2a6120bb848f244a74c12461a1e642e5) (br 133 (k 8 18 0x66922a2952337320ad3ad5545396b2286132d2a20a972aca819c4892b2a1938bf3bd5b306260e250da55997cf45cd5d4ad96c08ad29e062b65a04289b2cb5c0ca15a8a3a5a751a389424a9b2959275652968da5a0c59d134a14b581cc903287b24b5035ccd1ac8b7849d6aa424a72d450aca2b2c317c7d424eb55228bc95284d94569dc932d4ca2a5092d68b31072de68a276b23e8d1565225fd794ad5998c3498a2684ada15296ab68a1a8ad3a8c718689b2d035a8914250b19) (br 139 (k 6 12 0x5146b9d73166569424cd1825a5594655a3364a7b0849edee24a669edc61ed9f891ee53a6667ddc849f686a06bcade2dcb57b94e46525335c699cbc26309495197190d4b666c3) (k 8 17 0x5e444c25190f784881a1a89cc6f28cd4c43dee719034b50d11271c25195648b9b10f7b8854b43e99acf2748938ca722e24819127da264c51384a1a9ea3296a7c4b5ee285c6539ec3ecef53a7a285c6c306096e61dd4b55554587898a8a75c3e4a1c6cd51443dc731899032d55544e3614fc113a5a5b1665599e9c418d6a5bcd367732b8a2453a85450c3305253a94f2fd3d228caa296b31849452d2910489d6eaaeb4a92a8a5acc4b4b12b8c24719ef5986909969652d5252b2854b6332f1c643dee2cb314b498a1eaa9caa8c2492da55919f19262398fa8499a425ee71e24989512a38984ad28c9d7772288943443e12f721e86b3ce34665e0a12264a91c24719130d0f798c3c5496e699c644c4d194f887a1a44ccc7798e7db8d873b))))
(br 58
(br 76
(br 133 (k 7 17 0x11b44c33c9c93a5e8de14554aab1ab2af371545092c8bcdc5994270a22aba24f3758d2b50c6392f1372cb4d117234466ab4b9ba866a1248b2d035a891b2c64aaa262f8e6848bf2d6060e2b550a5a605034b565196c0aca81942b5ae848982cb1ee6797e60c0ca168cc4619d62fcc72d4a3488bab2d0328565988fa1275451942d948d92757285730d) (br 139 (k 8 15 0x11953d1d5b4cc50b8c5794e56bdc4e612c09194250d989316692365212c099a436622fc6097ee30cd9ca8692ab2cf0b56094e56bdcf7890c12fcf6334609a67b7b925ad8b2ce5434959e4c667770a1274adaf2b2d74d198a32344b986868acb31d2842942b2c370a728b992a3486a128190dbc8569cb433bd2b109a19a7975bdee29c9350d13ad8aacc519495c62123ec35594b6672f21a4250d43ca171850a770d4b666c3) (br 157 (k 7 18 0x11b02cdc612ca97272c94d14e42dd513bd3387a4a84a26688b3311729c922848f2499120bfabae49b26395424baa4a7d564a993eb2f145647d4693f831952b6789ca13273bdc6545316547d2450912b979cb594e5ef0d23689cb4679a233d652161b19) (br 151 (k 8 16 0x9b5754398c0d1319e7baaa3dd6538ebb0f0b9ae61e989ee81c942a2096c3850b371574e52ba72b32c4ae3ad1ca5d1e64a44e7224d435648d86ba74d389b948995740ccb396a2ccab3859e94f49492acaa894f5d98c24575ee9e99e93a468d9d60c4451661e899a319236819de134795557951d652123ec6cef3ec39c0d9e0c65a96e65e5c2d76a92aca4d23c792ae26d2725d9e6596ed17b99516b09322499422eae47d9985e432af26cc316a68a868ca441a231134a1bab2ab2a4b3115e44cbf30cef4e975509f5c70d) (k 8 17 0x2ba8ca267da1286dd43e95a5cc94e527a98a728c9d60e5128f309232c8a269eae4cd22846c2539172c092379123191086095734c7922c24bce5581334688b286cc49119d94344cb31d3d538b57b8a1719ec4e53184a3289a1a2630943d1944d0db2a7c8490d71aa25c4d1395ee3348490d33662aca3498a4a65a7d9f8919e9e9194c543849ee4c4d17da1e1e4d186a27530cb40d093ed4e4967a4250f3edc6c3)))))
(br 133 (k 6 11 0xe4491e50352519434b495ab8ab232d7140c48ab3498c8b98693d8489340c60a32cb60663750b75c971a4a7a246325250d98d9489a1266982e5) (br 139 (k 7 13 0x2127bdd5254cce520656909434e561481c9484a1b655d9192e460c25c6262b933509245ee14e559771b23c449425c9a2b767e24a49ca4247d244ae96ec2ae61a908ad8c8719eeb91f64b71109284912429dba9854ce7213a9cdd5824655a305cb59) (br 145 (k 8 19 0x4341e4d14790a51983094843966284ce486c64345ad6666221365524214b784a92a119e4296eb986a420245dae49d3476a1a2d6b33314874a3353129290dd4853af2a4370a13a42ae4ad0125ca9244a84d192824923091e48972e24435723c975214e584a4244d0d8c931465099c90344d39485191730d1a272c2712390b9334c10b953a74f74f6ea304a495d524eeb9928c1729449eb329089290ac2aeb0d3dcfb44d3d4e521465726681ec774e8aa4345942ae4912245b922d128669b04cd5d4e584dc48c9033dcfb44d394644e9730d1c6608f24899b09ba8a133479305cb59) (br 151 (k 8 17 0x435134f519071987495761e899315c5491a2a4cf6122929dc24cb1c665c4e32275091ee5dae467ade71912a1868689869d43c67bec4e95b0390dd40e4a4a9f1b8490987a264244eaeb313445bae61a304b92463232a2e6630dc490d4e53d17319b8d9484909508f24492266982e513a30489344a184921464879f6908d189a32868e5724245749d1cae481d26623e909224d12b5311f424c77dcb3ab9288024a7395423c9a3095247d12489464ad23286a26b9c4835e1290a32899d671a1e62df6b91f6e325) (k 7 13 0x9e9c71322681c84449a22dcbb4ad730d24f090bb9e9c7190b986a2681a3226cb9344a19f6c128612304b93e9095e549626632524244c6093a50c264ba5242988bcad284a764a525214650a4355d48525217124352157485d0921426b3952129ca926889299639869254c50f5245cc3712435394f45cc96e2244858cd94508f24492266982e5))))))
(br 46
(br 76 (br 133 (k 6 11 0x4250d152a2a7a2a6122e45ca461a8521244a1b550d45e65a624b95e50998a1a212a92250da299432d752136540e3254b3240c1ccb765926a998ad44dd2b44e5a49d139e8b92461ae5) (br 139 (k 7 18 0x10334eca1cb3c729ee7f65c9ba263fdbd5b19e3fde45a9ca612253323286b8c44af2426b619a5cb3c611fc67a4c89b2887a727299f650b9679347f18489bb90d3dc899985c99b657191467912334e57b9c61a7655e448aae699f677a56f7112a1a2649d6c86a32e321a969c733978cc39472d959e4949a308e540cfe44a6621525395c68d0e53ed0d5e5c6394c238d12c3) (k 8 16 0x69b0c899d67da0687a365161b2f1de9ba4e9589f819f606587a57254f5393bcfb46c48c351997b8c98a7225f1b4c4e384a5a2a4d18c8b9394d1868bf2d49f23496a4a87a8686cbe065c50d7790d345f6cf1274cd314961a1cb0d8da1e4c5391520c2a891325b8c24d140d1b109549a3191ca595450d48f494e55c9a30d97bdc98a724954349d3184a321cac123cd18690d345f61af03151549ca98c24fb4359e24f094c5193ed0d23296a067da1acf3f886d143959f094e53d465122e325514651314653eb511484aa4d1395ef23))) (br 133 (k 5 8 0x8ca4286e8490d1442521a2dc498a8a5150d4f519b8d94e5) (br 139 (k 8 15 0x92a8a72de490982509a2612f230ed472a243961a9ca628ca4b65042aeb0d4e519b296d1430d484ada286a1125095a54a43452a8ada2444a8a6128b790796695a5cd964a2a5cb71054b04ada281cde64a728a91de59a669319a3bd72e31ca92aeccfb2891344ad30884a29ca9ca1a90a1216f09464b9232928e5b523292de461225c62e4ad694851557551454b95ee51444c94e567e24608e34284d18489929ca51) (k 8 15 0x3dcbb38c7b8ad5de247ba7a5d90d465c77128a49545395ee9e885395c6395765121242503485194364a496caba854bdce342909729455d45115490a14e51ee44aa271e272aab21a908b9344a92078992925336ca1730d4868a7285cc957524345396e2cf1194344a21298aa4ad2e64a4972a2127ba07256689eae4a12a4cb1f68cab4aa44d3d4e5190d74ad732542919434849ee67a14352a230956ea12b465824893950c3484a1e9ba4e95a32a91ef21a290f424912a50d2929ca62c172cec4850d32aa22a91343503929ca31c2e64a84a430f14248a4a68c34fb71a7a43d372cce3998a2a07254e519484d110aa2c24fb7b8c4c959510a2add454a1b4528a39109344b92064294287b364aba9394268b713959f23))))
(br 40
(br 70 (k 8 19 0x3c95241244cd0d14859a2a923194e50d14391a2e2e59d2a244aa4d1978af40d3b8c91346672093bcaa220b048924449ae503868688c2a8c0c932bc55988d10495699a612264345103605761dd03155eea89038586a4653d29240d498cc2d0d4849d42dd48997240cad3bd0f998abc3cb73bd377190366dee10940f1a55f4215f87afe6bd2d2350ef2f723284a275b1037bd4481a1eb19496b95b33212424d1669733d97949226af32c3352655d0a29d5e65887c2531a4cbe8e24e4998e6b95b331133ee8e40d3e56a56e30d786a0627e1295bde76206e315e5c92b66bde2f2513187a269c8e32ee1290848a75512261a23c892427da1ae3206bb242f7918389069d18454a7284a1a898b84e913493350913a89c3616e5) (k 8 16 0x8da32f74cc7da1aa738c7da1a214b5395ee2bdc7891de53a9643dee9e909464cb435c75321a3ed0d53a7a425193ed0d71b0c2d525584dc90ae52a612988aba0709515392372d0f30d9990321298c6d190e584bed0d539092630f40d0d21248a14652137521b4521298a3686a0640e7eb5395ee15d98a730f24a9cc0c5ac6cacc351971cbc21325394b5152699de9321a899984957799a7589a38919de8da4f093ec77c35c612f86a7a84ad5453952521a87a7def3b157605034b597276969094b5192271ab7cbc4e92546489c6dddee4955510f92bdef255d034ec6898238d4397bdeb64352f998b334c86a9d3338e8e4b50d21286a9c24cee86a76e361c5c1a285514e59685859681c9e7a46d57226cb2b2a2c0e1a0a94359681ad481a8a654b555988cd24496d16330b))
(br 34
(br 76 (br 133 (k 6 12 0x2f331424b9236a3a3287a564ae5a86a144dd3f4ae32424a99892b9692b86d144f70a24ccb40e32195992a6624ac9f32d0386ad42a64e899595861a96a63550b98699a19681c9d1b44e7a3365ae5) (br 139 (k 7 14 0x10d465032d29ca32819f613ab91cc7d35e1a4648c9de3da374756e12cf113425264243ec36ae4c5795090d44d099d8cd565194e50981b8c4e62621e729ae9c8f3092e47d5161a424b55155598a5b3305acc42d6056d5655e3e931495195c838ab50f4ac852d4e5565394b5196690f4e612f7) (k 8 19 0x43cef10d465ae72a7235c8f819de435037d90d4ae1ecf4f4549ca167254c54384a32145a3a1e959cb915661a435f6e325a1af2538d393ed4384a362a4e52161e8cbdc516628ca7a42a4a51559869ee435f6a72629eab233433e4a2a56aaacc5452633d87a724cc66a8a5cb8c2a2aec0cd171cc5398982a61e81ad5558d8bc913451eed687bd5c9328477dce72b907da296ad6cc41cae33dd3b5986a5a13d4b6c22ca629d13a7f05470a72cf53a8934c778d7165392691e394f29fb3c1aecb40caf4b5571ecd392b2a23485b28c13296aa2bde1219eb55952d8ccbc6890943c4253b0d226663950921298a330f1524797f0321aef1433be1afb679315643963689a4632c249391932aaf0312786a12fb7182d64eb2a4b0d21b1b2630f24e86a1e9cc25ef3b))) (br 172 (k 5 12 0x11919b210794253abcaa24859a569824c552e519491a2e5e65e8ca7290a1a436a345) (br 196 (k 8 14 0x1253955b12187a1a8c93f49e12e31f6a72428ca12f7176719eeab0cd2e64acab0a2aa8a435214250a9c9092a4cd72b3c2e5ee40d762e519719094851917254885393959e21a8195b2521266a636521a84d14e555cbc4648cc268a4850d1572a46521428892a45d93a3c9530972872ac6e31f7472067db3c84a428da1af728e2b5eed34ae4b3b0892e64a8d8cd3896e608c1a2921428792a489305ca59460d14e59c8bb3dce3568e54947197667d94b2e34389724d15a6124a329ca60a744317) (k 8 16 0x84a072519a98d9490d1484b94214a140ccb92909a29cacf27298a3221b7f233632128cd1cd72b52b92939425194868a435254850972cec868e319af72634792909728af214932848ca433b40e8a17268a93310b272c3519496cb171214268a4650db29cb0b0c18497254a429ca322329cd9426a14e56b457a066590a50a1c3ecd17194e7b97609139466ca214cba986c32e4a72b5acf1c88cc942a99a851723ee14268c2a8d14e523226a8a2e545b29091350a425ca40ccb678e65e435694e5190c38ca434521ab4a065fc98b034784a33252d284952e59d886a4284d1484a14e585e84729314e6ca509094855e5a50981925215392b69265451e4a56a72d3154853954528b6d4ae76142609a3092e4a9485194e45093981939466ca39272b6a3242521a28c0c25215a52b4664a424a972cef43d1))))
(br 76
(br 133 (k 8 15 0x13d04d27552aecb4183031353d27493548b2cccc498ad28cb442752298a8b0d2f2c4ab25c8d1489852cad18c8914655222675aa68a2a67a32ca155d031834524695ae49186889a5f3d5657113d4652db1ae2aae1449d2f194599ea5a8caa612850a924e97a37859eae20b2930cd426e2cb574a940e3218666b2d0319b5d09b1cd9649aa6622ae9328448b2d0386ad4515592444293ab9868c08ca65a072746d139e83916471184930c248a14309965ae5) (br 139 (k 8 17 0x152678fe29d124ed1d5b21a96ccc50ce5578e596a06f7142e326e8c884ced2d0a95a909449cb8d5bdee49555bc97358d4325aa1bdeb62f2adc953943519718a2c35394b6672f15b4e90d30912bc90324acfa391943509719252bb8551486ad496b95ef89098de5c64351940d0914397b3eb64b509514569732507b448c24ead496b95ee2770d4b53199ddca28cd5155a48a1e9c9ca244b9335c61726539484a148cad4cd10a7296a936785ca8a32c35394b66631c86ae51b3049d334ad18998973250cf54ad4e53dd94849194367633d5e2b4c18185c891b28c24ec3471c650a1272a61e86a06cf0592b55e8190af727656a06e3928284c232ad2b0b032572a342761a98a5a44919424e5494fb15e49b3a50c354e1ca4352542d947760484d5c20ce52452b869f73b285c6c3) (br 157 (k 7 14 0x21f331f687b3c7db8c84a1ef7084d5c9134e661a7334490d21a98a330f3bd033ed9e4352b43d1b7b895c351b465c72f25621a689529d574ca213252a4d14644a466ea494893de8a212e318492b3c84a750a13a60c3454c95ca8d04e9129e9cb254b527848cf38c67d95512261a4f53187819555494b53966671a74999c66b2262619e68cf551214898ca7c9890d40c69a4c86a266646d271df0d3edc6c3) (br 151 (br 114 (k 5 12 0x3392654c3d030879ae5bcf53aa294e67c249eb3a91a2739109244b94e909244b9b29130d2272d) (br 90 (k 6 12 0x1092c973255153922684a07312131912544e128ce1498a335d155679c6262a2b8cd6bdccf3090917ea1a44b94e93944c631ee99ae54544c344999ea9) (k 8 19 0x1712ca7423462249a22c87a206593453acd077a7cb2549f433d89879f611aa951c5984a2668cc431681d96d2aca1e0b9166e30940d0f15166613859286157543e7a89b3aa7966720b30946d1396a3246491564b0a3309549a21122ca7431d9e9993335eca92ae47d1335c9c69113b5986a1486a129ea32232ae9a2cd2e2869692ca1f091ee71cc450ae64a424b90a18490d34572852b6ca3515266972266ac9228586a729ea5a98d542570f9292584892b8e262ca344b7bc90944a147d86d14166128c9a28690d4f5391a26251986cc52d15e67996878cb2fd5260c2426259849f6b9b2854983092b4d121a7da2633e1281cc4b99290f4e52d424489830d0b771c4e8a65))) (k 8 16 0x25687a1443e6671a7b2528675b0aae95286ad47bb944252555d2d7b9c649468a154e7b1f68790f719ee1caf738cf78924a4e4e5849f687a1a898669a2f722450996e318e599966899aa73dd946695d328bcb32c4c948c996a93444ac290d40ccbba979152688944355e65a0665a28b966559334914f489c653912546513b8a1a46553094290d56467c253972a34669f6236128988699eaf32c63a726095b034b4ca173254e52d3ed1346492c346a436ea1f479224ad1c6449968a44d0d4f5394652d0a9a3b1309429094352d728a12333f09d84e05135aa7c77898a865ba4f09464939df0d3edc69e8fb11e68c354ec3)))))
(br 172 (k 6 13 0x25689a7426aa2cac653d4e425eb9bcc3460a7309030e4697c3cfb44c54a06306f24ec5e629c879545792461a0f29d24642e510b89a2e21713979174ee329c8e59085bae61a426a345) (br 196 (k 8 14 0x43484a428c8a13449d869f6e321e438aa72aec344a94850a3464a72bdc5d9c67baac658aa42881aa549434d1928b78ce54a1b0972b3c4268e2aa4a72aa23ed0321b274dcef7188d9730d464ef4ad0f3ed03679214c48dc942a64a98c25ef3b095c94e57b91971aa22a4b93bc81aa2a710a929caf714656aecc619a2521a549549095285212e55590f46c2a4d1929f6989cb091423e9a22ca855cc351967cbc7d95a81979224e520689a1abcc949ca3284a1aa29cb655d881c9454c8519434a29cb097186b9ca8f4e4929cb1b21a84a72435cab7678cd1724899a84a14334b99295aba8d442d145e64abaa8a5511254b95ef17) (br 184 (k 8 18 0x13d1844f5738530a309222a2b9bcc343c95256973194244ce267da86216c240eda2d28590a849793cb0444aa2a12762bd6e60912a8ae435089105822c9961a90d1497a467d84bd3357575609a30916960e0491212c094248897b5c83245728586848d8309a290f3ed139ca7a5b4ad0f2aeae633650fb40d19b1a9e899032a4eb44f0240c33ceb42a073f50e12a28b9525094acfb2127d9af131a64de87034667643d190cf335123d96e429a22bd8f548d751c931de6baed83090c1669f4112f73ae127da428788586ae487952818a9266c184951b4d165e0b289113191e443ccabc8f244ae47baf2a3954609f4a3b1ab4acb8128eb4d162f25042d12c1869224952f42e92cc90db494554a7230cbb22489aa491112cd84a42e5) (k 8 15 0x494928d57559486a1285212e521a2aa42284b9164ad929092a5ca2d21281a36908a13461a8cb3c8c9214668a4f5394c519516ca18d7169298ad3094650d4ae4a2730d485252a50972cec86a124e4a9425217285e5722e662f72f2e3262bcd1e4a33ca73dd2f2435723290ced03a29392122ca1aa4cc45c90b1915345272cc91254ad284b945cac28ca6325b2c5c5491932d0db2a4243509429cb0b0a94850d579964650930caa43519428ae8a1869a3094664a424a9728af29cc72a4b932c1cb094851bab8bb81996391725147732cca495752a8a9728b492b0abaaca4250a32cca7298c2484a485252a9092a50a72aae5e4652130c4e61a54a428ca1442e5454a62a2a72123092261a8cd944bcd6987475fe128cc94929129cad284952e59d8ab9548ca1a23221516128539617a1))))))))))
(br 151
(br 138 (k 8 20 0xab91e7192723d96b3cf57356c57d279ed84b2d549fad65e57b63cb5549024a9795aececc95157eba8bcc42443511c8fbc8fa5c7164fd5d98965b3c6431ed661951466ba57e2f2b2322d4639caaaa1e8bd95260b787a6651b0cc726d4518e5bc4d272562de277133d9623272ae5273acb89caaaaa3139685c54763c4cef2c261caeaf0b47c9ea3e23cb2a77435e51f5c8cb19757d43ae8b28babcb1a1e568da2cb32b9067de517549029198943a29434c4ef93bdc1a52d13ba1ace8ff64c19e84ab1b2b58d475c4654e5ecaeaa913b95a8e4fb063227b6727baf27a8f1f543b0c24969460f4912155e465ca3dc6595e8fa77190716255e4eec7555156a50c30f2b472cac48e3554b53b0d) (br 134 (br 78 (k 8 15 0x8f96ed758c93d1d0b2c7b508fafd4f3ae54b191f40e8e85b6a17ea79d72a35093d1d713a9ae15312b09143fa1442cea22d54196af2e4c3ba88aaa9ca51cf793af65d465554b53956e5d5557797557445194e546ce4a3a162c93b6a41d188f742f3a49d0fb28f742d471a487d9589d6833cd12e6ea38d0bae9d51a226b750cef42f6a49cef14f939df6542f2a43c8a5ad1317e31ad689e5418f2ace89b891156b31) (k 8 16 0xb546555262aaa5a4519545032d157546448aaab5ca885d149546afa98de4b186ba9cb3a6f572468a1aaaa728ca2e4e58ca624ad94b183beeaaeb1ab2bdca342e9632d3b938b2bdce387848de4b194f4668ecd2eaa1119a3ac7b514f194bf4668eb1d9467a16e59691f42eaa28e95a1ee321e81b3cc78322d9a2b2ac69bbdd0b21e51e9681a17b52eb9525471a8eb1a16655eeb5988a3a3ec7ac69bdd49523f8555493b967275)) (br 152 (k 8 15 0x5bd3f55c9fda5392de9f90f47eae4fed29c9026520691a268c8f738d195461e4fd0f85d74594e387aa291a328fa068990347e177521e35e7a465133ed0fb290fbaa547da9e38d0b47cf716385a869cc0eba21681ad75dc69134fc71a167ba075dca90347d5dbe90b2071f0b5a11ee8fa164d5e5515f6ea32b3d4a9524fc50e067bb5eabd7495b2ad489a1e43cef2e70b44d1f0b985937033a8a5c2c9b2dcef624baaa56b55) (k 8 19 0x10b545420f6a3e557d38838e573242cc8943271434e94285c4c9cc7ecad2830ccd5a8ca714085ac2c5aacb1f29d2a2fab51611659154e1e89a3f655484ab04a11c438f670a49c7d8b2479430f2171372cf57512aba8ca72d7429c9333cc12d7225093db0d1428a66b4d512a63e1caa2cf45d68eb8977aaa8a75c7e162ceaaaf27dc2d4f3be4e0b933d713966f0b4ccef23efb1caf78b89eac3655d5458493924cbaa8a2b4952a6aa51575b8856b1dcb0b0859d6aabaa76272d10fb29656595e42e3e21365213516372a5970a228d72bd1f5a8b9acb0b43d2a1723dca76590b6521e84abb732bd3b7291f3948fc2d130e55952224f5e9dc3e7a12a72c2c4aae3090e585c4e5b19))))
(br 133
(br 171 (k 6 12 0x32e1ea38c195a269996193cf432d4395a2e93a671518624d472571f26e4bbbd176095a0872e54549e8eb8c7d372c7135bcb4599375ba870d) (br 161 (k 6 13 0x11f19e26c91594c33ad13ae91f9ec644ae329eaa2b2d1491a570d0eab293f52eea81cc45952633ca33dd9715) (br 101 (br 186 (k 5 12 0x30ceacaacb2d54545434a7aaa5acc5091139fc5547) (br 191 (k 5 8 0x584576ca5aaab3124e91a8f154349eaa295a9e8c93d8fa4709) (br 196 (k 5 7 0x8ccfc9fcc498d4498aba84d3d472f28aaa249d2347ecb45) (br 201 (k 6 12 0x25d6b54d03232c718e5b8c74f90d4c52b3fade4f545425154357f270bf93a3263a475f10d93b3c4ad0d93a6698bdc9ea128ca8b0f26347) (k 8 19 0x394f743c3de7ab2a4e91893c4e2a39495455655165a8c8954566286d84359668f8639ef6b1d65a8a915554b525662ad27a9ba62b08b0aaa4296b3d274879eea3c572a4545ae7a4ea2b952293155472cb515434ea4353146f649ea8a5165a8aa1a45662b2859a3f194548acc55a4ad372cb2d4648acc50db0f3c47e7a26e9fa675524e61a26e551d4596896b5e6b23cb347e3249d090c72fec3138a9551524aad7152d66286f143964e465319ba9e4ae3e515158790f6087314ec7568adc9d534fd4753d1322b2b48d454dc5fa4e67cb51922b31436c3bb1271672b47e7a5548999a9518689b9545969af2cd1f8c833ceb552d66249cbf33d0f3de2a86ec42a3455b5658caaa554e55165a869655852d695552d6639d))))) (k 4 5 0x1194c4a140c45dcaa2acb2d))))
(br 139 (k 7 15 0x4b5452630f39445662aea12a291547e5a8cb045163298849d1faac5461c65315bd0ca2a3296a2687ab41caaea5a9d2290dbe813b1f5bd33aac257539460d9e719ee5563e47eef0d0cf86aee7291faacb4ea3958d5151a5d4e5514e321272a8b336188796b5d16495344679ef2d071718e324e268fc26cb39) (k 8 15 0x3dc33e1e9990f8aa4e43e3e24df671869235537bb2c1972b44d3349e2a81933456129694538d1586d5c8991f1ef2b8aa628c987430a2bde1a81886aaaa2cae1e8981d57d236eb0d21a4a9a355515658fa662ba4a9a2679ef0f40c89c36621558698675544455951396ce498a5a8ca2a51537434899ef2d21b31ab95a4f51510d4268a33e5a98d5c5162a96a628ce248ca629edfc98a1296a328add596256a2c55131ee75a27194344ee2b3d4c686286575458fa5689c24899f657503254fb44eca5acc6732312d4aeae5690f23361659192328d30e862ea72c3545595334c52d9c91525a98d5cad115a2a7a98a5a8cb2c56a3298a7b4321296ce64747)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x400000001004080000000000000000000000000, 0x104921d651b400400000000000000000000000) :=
(br 151
(br 129 (br 152 (k 8 15 0x5454d314409220fa4694e47a74b513d6199a57a8491ac959b4964124c5c496fa687b21c8f33487a42c31f4fbac8ba0cb2fd869d314cd408ac9f54a79122578fb52aa4aa97624431ec64baed475551e2fd559294752ae4a298b5a573b1877dacfb32eaa1defe172fb16ae32fccb8784edbc57d44cbcf443ac6244a32d53b1f958cb58d7f2a232edeb2c3e4a17ecb38e4e28ba129e2a6c2a096fa6ab29d21e92d961a585730a563aaecb9ef2b0c324857ac751134fa65ea57f43e466949d53443b4aa693b2b19c95dfc958cf633422e67a4eaca54a463699) (k 8 15 0x53d3958c275635789d515632657266c7c5ad5583c9d1b0a1a92a5292c32e68a2e4b4933635259a2827db345a9327dacab920e5fa56b2b0eb216ba4acb475553958c5c9325199a2ed5e2e4f71f2c72323e7ba8f2ba794d312b4953612c271ce4b29c67bd643bd1b61a67490e34ce72c5af6a4ab34f93c3451547171999eea3d3e0e16f3deb307aa8f74cdf63dd6f5168628c52d1483b22aaa36b93363f211492945914a992a69e316a58b15da574f5dd075c890a92a5a2472964b91caa5a652b10d1ed0f47d32265736366841da353d73aadac83e2ce543c5490f485222ab2e4f25)) (br 125 (k 7 15 0x4fca2a9e2f6aba674f2e2b0a9345155b2a6eadd661b2d4c52b0d74ce1a91c9461a8a267595165b2114599c7c594b2a8f575268a658439969bd96b22bcc32e461b2cb9a86b79893192a430f266618344952a533551c661c3c1cd23548ce61b5c7ba3eceae6a4cae631b) (br 131 (k 8 15 0xe334cbb43d2b2322be2a90933659234ce5aa4b0c23eb9aa296ccd435d824576b593f334ad96177334ad4121a95a66b243d86d708fcb50d486b2cd1490ab5cc7cd799aa623ed3a18a494d96cccaf15f43618d324371394d79195b62d6b2434b7184857ba59eea9abcc365d3c34e46a18d33dd1f958cb14b4cabcd713258a3eb98a835ec2a7c8ce352d435353747e5a4b51f90d144e50f71a4659539698d348e921356b27c63394999c6a5c3c1f666a5922aca43554e59627232dcb2338e5b27) (br 135 (k 8 19 0x95af731052b0c92d2656719768d8bb2a45d9868119a4518e4a9526296a5d1127521a72ac5420d62db8cd750c9b1eca4ae72b14ec346d5ea30ac98354eae49a8650acb4b1ec2c69b57dadc69985797e5897266b8c9b958b9b1c59204e50f61e656a11275725653abd861c651986b2cc5638da642d4d14cd765fa6e58e36b713212a90a448a9f5ae146a72c4b513d5465699a5c86a42d709761abeb21332b133371870d4868a284d12a4092c33147d2d6ea30cb55269a388a91664a8109f205865d561688a9928e4618fa57914539a238a4a5a9444a98a54a4a5a974509a210248ad4d18ca9234473244ba97ec33c9d448839a46a927c95578d11c691a7d865b96a99989494553d24b330c6e3292bdd2e4ecb) (k 7 16 0x95b352349c4fc50c9dc656e6628b335d95b5acbb495a691bbc4e527779a698c6c2ee664b636d70436b2a29af154b59669a66939334ae4a49e469084ca9291cc486acb63335278d8d73345784cc54b565cc632f7)))))
(br 131 (br 147 (k 6 10 0x2a34130cd4b32ac973212e6adadaa4a8290b943dd41819961de539a3875065b392de9ec3ca7986b2a66e28b3e249dd65992e56d5261f0d) (br 167 (k 7 14 0x62d2ca32d70359490ccd3d29662642a093392881d4545484a2a43572caa8ccd4b4f95155c914cd4b313213a8992bca332c92a450771266b29454ce1a4cdf69e889164b9565191032bd86c4997215042a6a2aea6725b8aec30ca332c2d5873b819572bc496af515152d485762c496d944fb0d53999194b521a5b5c58ae2a0a92624a2d9499a8b538c949544acd9541969191e642e5) (br 157 (k 7 14 0x2e58952c63a66958c3aba973930ec0aea8d965a5d2461e6646d33b88bdaae57aeb6747d435d88dccd1f6b8d6a7d89595ca2da68d6cc3b8ea1d951f2b6a2a97339cc6433666a893346d515d84653aa8ccd1b6b8d15451f4ce1e1f75147e570d1729cae24e4ea40932e8939b288a594e35471256ce34cd51618c33ed334e5632d) (br 162 (k 7 13 0xc5186ae9a33923e47a86bb26654b5ca9aca62a6ee514950d1f438872d8f75d71e56589a6cb49996152519668a8a1d4d4deb22344ded6b1bac345058a504c2da88a288ba13eb8a1e179cac54688dd088cdad41589c6162a535def21) (k 8 19 0x43ca09632d4653d282a99632120626a4a24287b67594395d2d4fb4955e1632d4d88d59457a66b112b1c53945932999f759cf829d3f59264acaa38954f2a2cb59c58b12a29eaca3ed332656359c0b3457a668196761d6f38c95b52b8ab75110f654cc40d2dadb2eb7a1f2110fa8a5b0d466b2c32822bb7f5c5398c8a0d6d1f4ce5a3dd3d296422af414ccc313299987192ae87c3461c86b209996a43394ad0fed95d4850d4b4a5a1e90a6759e893356d833dd3d14a9ec845d9ee90a1e99d678e4cd2d43c52c850d21a8793390d677a30c3ba0665ab333266a8bed25d993d4347ba7a52c844ccb4868e230e4359d48b295e8fc6541282a4cb45794a96c84999f6618c38ca1a90d673e267194852d13ad098662aa29ed672a54d2143486a4359c59333dd654f4b1264a58c38ca1a90d6702d7))))) (br 129 (k 8 21 0xb921e996693f9d8fb4ec7ba7a55ec68f6b843cf44114e5594a4088f394ef4aca14351f35d32cd3122b6619569da975729c418c639986d747ac69e132a4882cd3de63251de879198f83953354557a495d55cc19f457dbe3235c269f4a54c8d722d534f1333192a4ea30618e68f6bade77abe4ee7e35ce54e64e276d75bd5f3bc9cc9d471b14faba1e1634f21c9552d5915babe0c4c6aea2d45332aec1a9699dfd3d0ce496af5f145ba8b31bc9f21c95c198546539aca7b1f1255890d4aa969ecfc92a630f485ae1312c499c6521a7d5ca8acb0f2ca99aa29e92155ebe4cd3d9f8a31be1ed71576ba7e19e9e51a9d8643c2d545a7abe9f93187a42d71ae51a1e90e1c28d21c3a1d5e2425667b314b4525596bac70d4e64ecb) (k 8 25 0x27a54912a48b1204d14c498a76938fa2ed36618ba40921589e42c4618d45dbaa864ad3350d49a6964578d74ed275886a2d4d12ea9a40aa48965865a9b591e4a9389724c5150af30e1aa1a3e9e857e24c32d662cb4c9494f457d0cabc7c57a4e588aa264b14db2d6e585315254338d3d486369c9895242c2b114aa3548b2388a95b932d72e447e92cd0c359532549733192c3c6b93eef26250e4a9588d91e6bd0cb78aa32f71154c5762bd5b455534cdae7b85ac55451ae86977574cd9690a9a456864c64a958b98fa723342f6a9d8ccd486ae7b9de9fb5c2e4ef6bcc636fb))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,false),(82,true),(154,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,false),(82,true),(154,false),(178,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,false),(160,false),(88,false),(82,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,true),(154,false),(160,false),(88,false),(82,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,false),(109,false),(133,false),(103,true),(139,false),(154,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1.result

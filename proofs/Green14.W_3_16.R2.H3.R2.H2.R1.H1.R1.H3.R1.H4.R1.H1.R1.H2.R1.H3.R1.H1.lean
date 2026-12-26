import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x8010001005000000000000000000000000000, 0x4001c4008000000000000000000000000000) :=
(br 154
(br 134 (k 8 17 0xd30a36b9a66397f83256618cf30ccb58b345b4b9154cd2d5865eba4a7cbc2644ca9d8651d0e2d42657ec34f9475589929d7a2b6a7d1d395b85396a9f16ab72adaeeb1866999e30ccf6b92b2dcd775c6c5990e55c7c67aa22aa95a8ebf2dcc7618a9cad4758e66256cf2fcb751c52eaaeba7895b3c5bbad6b0b2bc95a6635dd66399e69c5c33e06a5a7645cbd69848af4b945cd34e4d775bbc95969aaa5a257129c955c08a79878325b6752eda16e22a74952a99ae3) (br 143 (k 7 14 0xf35fcb3abe2270a5cb6a92e04a989094f632bc9da78b3b0f814c93b56e661af5353d47a0db41d74f4eca7d1ca7abe77d06db39074dad871d3414cf0ae6b6a56e4a2b73367ca9abf41b6da40ab853ad25b3925529721e52524a71165a929cb9668b92f4953bcc774d44256cf2fc48b2cc734d0f17e69996eb38cefb394156ca74946595e77ad64355) (br 149 (br 116 (k 6 14 0x1dea512d45ed626867ae4bd3c937d695f4dd4b6152c9ba5a2e6a3890afe16a2d8d0485b52cb85aa945aae6a296b635525a4dd2db0aab4d0cf3cc9531522154b55299b69) (k 8 17 0x35ccf31ccb264a522a33cb985a36719d6a31c6758c74a9e44ea3646cf63c8ab338ba2f455a74b52e5463acd71aeaaa45321970b38cd746d173aece15b51d3a8aa44550456c479619f2691aeb9e48cf0f28d946c32ac6296a3c9743c9ec6b9d61e55548a64cbdd85a972cf3e44e96a629720fb0f5abf166859554c8cb45c48b52b6a66ceb10cf35ce331c2959f0b3acef5185c986a33c8cf3e41e4720fb0cab2657e2cc59946d759c599ae08a6563830b25cb5228ea8e16d21c7519c8c1da5adcc969ca985a6a823acf30eb4f9f263d9c879c65fa5a759e6b316f4b5e675a1ed7316c25a5415ac59941b398c4b6c2a51e6dacd1472d7021152e566b3db71292963a696760d7356d63a895b5b4b3316d22a2b4d1d5b43eab4b)) (k 8 18 0x4e6a6a3aad1756cadc0d4b2aa8b966749aeeb06593b45eb76317e639979b13e33a2e34d5150586528a37c9212fd9ed7276679575581a8e718a33a46ac596694674b62b31d3033e432ede718e354d6799c84cdd2ca59c7177986599f0354d4b29690bcc8b9e6e38785bacc5a94a27d6e90a07550b355567545870f35c40e9e6b99660d4759bcdd652d3b38ceb77c9435f06af8d731e764396752c908cb6689dd85d2a7dbcb2e5cb5b3653636a5e0c8d9969da97512d6c3a9f29798a5bcc545e69db2cc735cc1aa3038786f2d42d4cbb3a975513e5919667141aa98e911979b2de9694f1fd872ccbd5bbcc52d865b97e6798e65c3e1629e66bccaf2170f7193b46c5a9a6cf38ddf37))))
(br 134
(br 156 (k 7 16 0x2747d244488c23896ebd05cd9d831a6a32a3135657a245594c8f9264b96684ca42acaf491274b9aaa144c8edaa9d45e922669944bca72657a678eb76a5469585554d245cef3ac20933a9ac8c35c9175645b962c6bad9ab5117558a69a4452268d15e4f9665c8da3891a5d6198523427c4a4aa4477ae46194f595e85eb8d6ec5) (br 170 (k 8 18 0x6041965b91ebf3a53a5c9544af2a3a54b15702b52dac0a145c9325896bb10b1a3acba50791f4da2d245214589da756f49dabf811693a72adeb02551860e562679f53a0eab14880ead3a96542d694914c97d534afe056a3ad732525429cb55b90b678679565656da6a75862acb74954f1d5722d4b91d56d588b11d52a29c7d34c40962c32d57b2115e5596e5e9225c89f4ecab33d0b0cf2f4713e8d2994a8b733c993a86199e3ea749132a48ac4b93be4b2d2ce51d3b1d69633eb3e25ad07574a26a5de4afe157d59572113a3eb57d4ece9de8bcced65c08d6af451d37d6a76ed5f567596db51) (br 149 (k 7 12 0x4c99a6156d628eb46d1342d6a4ad44c292ab6c846c57a4c8b4aa22bd51c09723d10a5c8856a16b851d685e54ea296c322ebd62d34c4a1662cb433cb1c0a8e16381c88a5b0cab3e4cfb094b96851d32a6b0cab33ea2151a696ac333ed325) (br 107 (k 7 16 0x57e2675aa73f4cc899d7472bf3b4dc9fa669bda45fdd689866e156d59525a3867e1495315255967e44cef33e6e2d6775116a4698ab2c64264cd1d458525589f291224b9b292a62cb4c2aca9b8eba3a76264cd244b9254c596d6426f59c2b1a2c4853164ab6c842e50ad2acaca8ef6296215f811547d207592e56b4d) (br 163 (k 7 15 0x912e70ab4a145fb14b569433cef4293e2a8ea3352a1daeb3bccf5a98a21495154c52d4b927f4b512068fa2e77c648599e2455f2649533cef42eca3a8b12e4451b70a62cb462b4aca96a18ab96569a4ac847591716e61baeca16eeb96876baea23ae9a7799f25) (k 8 22 0x5355329a8ccfd4b10347cef679868bd0c2d485a6aa2d296192cec50eca5e92a62cb4ac9d29794d54481b46c5ae691cfd4b4ed2d7598e315962f4c545d03699de14ecb27697c0cd347c5ab4ab2aa296c2d1715e69bbec649442ec23eaf2b39729bd356d465655652de28d347d0745ca6a3290ab29da5aeb3bc31e168f9a64be0677a2f63db9652969fa775156485cb519487523a4aca7696bacaf31ccb34cef1968f9a64be068b9df63cda7c30d17a192d5b5519d92f2a33b4fe340ea8cd8c953165a0c33e4b1606c76516258d5754f1b619291a0ea9d17255172851034fb169a91))))))
(br 138
(br 144 (k 8 16 0x4ad5753d3351c15ae3a1a7ea78ad839df791dec2ea445cb51f4ea21661ae4bcd64691f51a3bd074df1a0975890a5a91262cac9fc1f2a266a1c1ce93befb610ef588e22c4fa429125f5a55a95a62c945657d3b6864ad179da6f6d4a462afa27d7a2c586186bd3e8ea256f341d0b3bd6a6064a38cbda7d542c91216a89c088970482e88d231abeaaa756b4c6b6ace9a4bd2fa8d5c925ca95516a569de57de6b341) (k 8 17 0x6442c6c6b4abd59573612568b9de3bf2b6d076b5a62a54812beb5a9eb39590752c5aa9f674bd7a34d8e256f347ca7af234cc33e923079f85ecbc69a7c4caaccf77d544fe567792bd693f1db2b3bc77af65ad4f95ace9faf43bea63be7e959872173fa78efa3e16ab5923483a3e9b90b5ed8e1865f9ae698cb35d2a63c1d379f963554d754caad1c91a7c53d43184b55eaac8db3dde38ceb8bd042bd8e5e8acaf4cf778ef3a62e2b3071deb2a5b434dd9d9fca4a0941156f2c09d2aa96928cc70b33bd624c914759174acef588ad5a722645793c9b4e9c282ccc75cd941d573615a4ef282b2a64c5cc8b53bcb1595555a50325))
(br 146
(br 144 (br 170 (k 6 15 0x3acf31621e79b19d433ad4ad497757f025c8c33ede4ca8d3a3b8c409de2aceb3be7e57b0ea7ac653581cedbcaf9d67999f1f29b5b) (k 8 21 0x63ae4bfaf6bb85362eb6b7a9eab94387abf812be69b1ba533456f0266e74c0e5456da14af0e2b781dcabe2beb1e1cd399b629fe145c94a38a9d35a8543da5c0b2a2e4a5c2e642d4ed52b2a2676313a5298a2c95ad59dac1dad5fc08cd2b4a554d5f59f1b9126e0eb52accc29d78b14a4f9f4afafed73168e0f3479d657dae62d1d3755ca3a6f4f536de1e463b4d631473cf2a9d999376b46b98a1cb178d2bf4dadd849da969f8b12e427d432cd73334fc7d6569b7d30a13e7517572ca818852c2b1a3cac4fa66937654afb5e99aae9be154b790e96294a5885527451cd72aa94cd316f25e4cd2c71208bd2d43bc9dac1d8d6f3162fef35f14a3157266d4f1a1e6a99af79ce869a5681d7d4f55f0a224a5aaeb96f4ab9af95be8c2b1a1c98b6f3b69b41)) (br 124 (k 8 17 0x181cab3aa382fd8b81c6b0a8970455d5fcab7a6b4c51f71b7914a4df0250499a96a7e05bdcaafa54d4b35218b915cf5ac494b4ef8a3bf5653d1c4bd1352d071a4dd53d2d8456d539d9679ba9ea599556e7e0ba12de6836914bb18b19f95e3c94b1e48118a892fc8997ea3a748997e1cad5bd34889a965f9ae999a72a1b4094656199e5fa74850850e8e2c6a64ad488a594ba0e345b95a639868516e62a74b552d944cb7a5289d2b4b16f479a96ca3ecb417e9d2b4b50ea408f2b12a8bf314b5348b12d4710e4c53e8251e4992b4156f220ac5234d) (br 64 (k 8 20 0x51da90c720e2481de41c71245f021de8bd8c67d8d944894e95b7a2945fa0f816f6cb3f1df2d0a5c68a3e3702ceaaa4cd2b51f2ab2d442a677e35c519acaef5b5bcbb2d88a9e3712ceaaabeaca315bd2c97d4add3412c696859bcc79bad139f84fd4591535559587d2aaa099c551e4a6acac0cfc5296262d460614a6290c5298a5516e794fd2d2fd8e77eb41e52d15179cfd66545415a6565353f5a5411e72d33e2e38d8e77e140f628d87814e85fb15224c8856354a27ea3de59a19a9d01d196f227632a514a668ca38a6461b16ca1e676cfd2b58d3318ea993a778a59fd96d251d2b3bcbcbce5a33427e069596e3356677a743bef23aa32a519a52a66a2595896157d0f327d9a2ede46196e44d8a2e9668399) (br 54 (k 8 18 0x79d0415a4cd9e06598f343d174f9de3bc77a2f67cfac44b6ce2c4892b499a89e458a5ab2e445ba2e95a067798f1332a2d6d2beba458c791633f546ca545b1cab346356ba5aa6606ae52c6994156d474dccf8d26ea5845c69e49baa7a54fec217262d865a50450533898efa58f258e0455d4b5fef2a0b221cec45c98a31566639df2db2883a273f13f2b25e74a270331cefaa8d31565898a56c0ca9a8f2b162169323eacc62b1cefa8eb489a3e878ed28e4fbcd1f44d079f89f4b541556564fd574bd3350c95a6ea1a5f5127e66a2697d84c2aa2d8d05558184f96e428ea76ae499314ad63867ac4ad2d4c7315dfc12743a5e68fa0e34ce335c669e66b99e69a7e2e27e5645d0f35c47de69f21c6b9a69922666aac27e289e4855c99ab733d6633ced639df99) (k 8 21 0x3a656f347c95bad0f0c3759c7171336199e19e61b358b644e94fc0c1064289a32b351328c871854a1f4a54c87d2656256accc73bc30f86b5a26558695b96251cd71ae3074f2b56627ceef347c799d661a770744e7e30ccf2c4618ed4cde675a1e9f95828cfa3c8eab1214892fab2ae458956ad059a758627c756297256913768ed5589d2e59f99819810b29c681b0cd333d3a0e21cd95722dd8a2dced56e64536f23b73267cb41669d2b7336911315b2f13e6295e5697733418b9655a45b9dab9224ad3158e604cae14296f33acc2ace7e4bd434de064fd438b8c563d9431ef2c892b31ea32d20e71a562dd5a2c4e9c2d0782244ad2c43cd3b15aeb4fcfcc8b02a0cac227474fc9fd34628fb2dcc83e95b99a0c5c76b1f5a7796555)))))
(br 150
(br 98 (k 6 12 0x4fd1713e978f38b94344cc734d073ce823cd4ebd42c6394e35e2eb70275e689a1681598453690738d7ac3) (br 170 (k 6 11 0x2fccf1a6718af33ca7958cf41ecebd09cbb4c329ca9d3d7b3f14f30cf39592b8592b30cbd83a7c408cf29d2ab318630e0e6b9c689b1c4ad675394733e9eef) (br 178 (k 7 15 0x14f1c6c71e6859d68393f3f0f342ced9bab6a79c634d2346ce3a1be44a86d31c95206271719e5cbbc4092a56972351324092a5888145cc72559a3bcad254813e6b24527e8b9de27d47408439e7070f335ef220cdcef7c972a50f346d0b38df2778f9a0a3238cc734ccf3ccef3e62e75) (k 8 17 0x19144d9d0efa3a776d5e444eda44ef34112b779f3511916256d8c91232b6d5078233cc74a84f9de9fa2f792e4b6b5aa8a9b1925e45cf3bcaa285d857a20ed2de4caa245b5a5838c333656a1a73917c9192c276af44acef4e543c8a82f9e2a945ea862a2a0ac2bd204b13e8a0af561488d27699a545413224118e891f466a54c8a7214912a0af2f909151932309024e4fa2ce791847d4a8612047d89af54a54539105611a43b595a8a2ea7af29fa8e9c961a08639dea32c4cda6a948a0c22bc793eb5248af444e829fe5434d5a3e4d630e863e4ef479aea52a8b6af461b2ab5a9e4accd464efa3a2e9fa72a09173e47ca3289d46f231d173bc79af6c2a50a5a8bb4ca19a489172654b6122e77ce46694f1f4993b54b510795e96266d34eb85))))
(br 166
(br 124 (k 7 12 0x5691acd19ac0a64bd3bcb0af2c28bc88281ac885154aca74fa11eb5b4a9db694f50d2b2759ac50cd629d45e9327796d2c24497a9fcad5b53cef62e54c2af241cc5668cd4889fa8307caadb652061132b53de64ad03a1866b0ca329caf2fc4097acf839deb5) (br 144 (k 7 15 0x1032f5552d4c51994fd9e638b53159657852c2da66b876a9457ad555798ed42e1e75cac30d9553d41aab8c5c840dec7731cb958444adb956954a32a30a95411f4ea2969fa17875ad4f1d341aa840b2ce334d0331cbd62838912a0a043e94abd5ac1ca08b55898aef) (br 94 (k 8 17 0x1612e5593a42b2792043a439d2d28aa43d392364ada63cb5a34f3ea3172302b346d4f209191f49112907d68b91f491c1afc9b94395d650b852b25654b3a54a308fa7512b4650ad2b1b951672c54b3a4ac962b39d3a52a81a1d2d2a971a4a5b1505812d2b0a82bceb46b63669a8c949e4619334b2069fa575942d542fce92a8699c677afc4f9743fab287236a34285f90ec345d413a71ac5075954ea4090a4c9550e99592b4fc4920633953e8b0cad373beb23a54ab5) (br 44 (k 6 11 0x334811073bdb5ccb228c8408c32dd1a56b34b9c2a141e65bb351a48972550b34fc6bc5c748a7669470361879a16c2cad193bd562ccc745d6ec50b96570b55) (br 204 (k 7 17 0x41179565193a5a5528e91c59a3e8a52a92b0812343a1495acd0fabc959645195291a1463d5c95a856945522852a04eb852f22170b950859ba0e8c8ea0cda3a1f791c503651791059146495a338d1d430d9a748828ca4502c51a51547481543a26e1565bca054a1d4e919a3aa058a31) (k 8 19 0x191554588c32d4a533cb1839d271c0c5f9c6b31127497ec73bc2d6aa2d56d554e231555449d32b1692947d6958d5ac64ada9e30cb12fced33e062aac598b2b4dd193a5672575319b3f14795ab6a7c5d3e21c612647d1195293256a1565554288c23895a4cad4c55990b45c66b0ccf3b58e14a5cb3dde5ed6316ab30b13a702e4b633f31c1c4895065674a331717e5a98e62bbd0211274a948d69455214c518a2ab3430d46d29627489928c8d2059a30cb72e45293e5c93256b34a32fd0a294bf604b1336ca2b4b12a874a9485aa8b93a840946cd629143a2d43a98a566aba52c25cb72d0a3294ab3c9159645672c4cd3a54a0f4ad2e6aa45d033bce95a98b8d18a66ce46385))))))
(br 170 (br 144 (k 8 18 0x12a58b436d1a40eb79de90ac698a1558de4b6220a9467a169ba5e9f867a6cab3ac75c7d475bc679e70ba082a98a6158d5290bb6ab341b59bcb68aa3aa5234d7a529e67d1625b99e2dc254aad2b1ab13172a3cd4a33c952e4b1be87198f6325e4fa9e792bd3f5ea9c256cf2e5e65f9136b8bcac4872ac438fa812cd96819deb50695f50327c815a8b5448b35897213e555e840a74b12f42a2d4b11284f92ebd0546a27c9d2e42fcb12dd3a5c98e5797a4f9548a38c2a8553ca7ebd224b92d50a4a4ab1c6bd628536950f252b759d4ac3) (br 148 (k 4 6 0x1ad059719a6bd18676b1c678bd33e9eef) (br 156 (k 7 16 0x44cb33bcc711b6792b40d597982ccac67bbd62950c7619565b99e141b7aa32b40de78501c4b94287abf1a6a311416ad4a5d68b6a8367244a54a82b4b9b3954755e4b5589412d4c33ccb789871adeadc4cbcadead94b07978990c44914461d6a56d8676a9e71044b113f8fadeadae6b2bd) (k 8 16 0xcaafa5f76a58f422e7122a74f266df671de31d2b85b6ad0c4c899df2f06d204bdcaf2452d94958875bd7a22d6495a06295591df955b6dee9082bc9629797b31d2b3bf5a2c9631a68d9d35316b031d32b5ed7a2c4e92f6ced670b8d226596ce7484ac4dc9104b91865396a4c95ee9055315b5bcd642d61676d9d7a1056f5e49528cb13265bba474d9c157795ed2b47d0b2ab1acab3b59179acb62c6b421dc2e049ba9661453a862cacc8125450d6a4fa9ebd2269da16c79f82e581b3b1274c2cf30d731e265bd695cdd2a5d1cb390b899d35f189a0a876b1d33b958506569bd9d2f44e064bc7b27c2965e4caac3996b3b206b3b3c44ccfa3e15df51)))) (k 7 14 0x545415648d1a49120499484a8a8295172c8a32b3a5290ab21290a1f339254b164513565214a74aa552c59cf9a8a4294e54b38f9a7843ecf033e47cdb49f9f34fa885cd468640e26254c720ef950e728ba3365))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x2000010001005000000000000000000000000000, 0x84201c4008000000000000000000000000000) :=
(br 82
(br 146 (k 8 16 0xbc9d244dd58d297811819faae1f696a1d55291173bef244aab2d4645b9de62a334d5a422c67accc76988faccc711c63af91722d5f2ccc75b867c0e862ac0eac5034b5de31d2b162ef50d0318ea19de8191441d365ba07135d1de759c67994f8fa562d36f5548bd6e0658667350d3315f62ddde759e61a4bdabe5b936778744d9de5be26ba3eceb3bcf30aa62dd479d765a624d4a9e4dae775267619a8bc98a20972e0e345cedebce54b9a9e95b1b75a08315d23cd7381266aeaa7911de62a6acad858da6c843ed8e31d17698c72c4bb2d5de4b569506863bd2b47e6a2eaaa9755566a8931a90a82b49f49d242811a58af9) (br 154 (k 8 16 0x14f26eead2dc4ade552923f894ac8fa6f512564dda42e9229c8778534f12914cdc628531f10f4e6eab39632bd4822266a325495a3eb494f9cdd4a19869bc8445e6f4b448aea5ab128d4b484a5dc5395c91f3ed4330e57aeb4f26dd36d0ef51cc743cada8e87c5df63cd0b43d519b8b88d3d2c852da195b42c779e675d44a8c3e565ad954ce376123e31cd733d1f518cf18b674a9a9584b95890346cfb4fdd219efb4dcf343d0346e9755162799565e8bace53f4b485a0696d2e9e30ecada5d94a53960571535612f56a21e5b98f0b4a55b38d8640c74d1ce356d1f8b88faa6ada976914bb6e0479a1e71d84da99ad0953d2ce4b39d2a5dc66719) (br 170 (k 8 23 0x2f33f07c9f4eb83903a1d44067c2d5f2debabd83aa67c8bb30c62becd3638c76b9072dcc77196631547544b7a7831cd32e55ab9ac2fb1f6a8a5f4f778cf54c639f2a9cbcb1a1cb43e5513160e314b73ee5ea1ce4819f2b8acea98799aef959c7da9eef96cdc33d4f5190b50cc54a962575de41ccf2e25e9f240cbc44a54256c2d4972b117a35eba4aba6a217274d455d3033fa08e90bd96a8cb11d2addc69a1f25ea6c7c97ac534e732b18a4a9f21f4a31a72f25eb10fa75d2ea29baa621669cfd5d546831f0679c685d3dde54cf92263ea1c6c779892a677a57911de95ea57a3eca79db5319596d9d2b4aae2352952f4791484a96351748bde25b14e45e8bda8a9640ba6bb29) (br 174 (k 8 21 0x4e561505514a42c567485725449cc851212f5693671a9ec5ae6b6acefb0b8d3e42aca9aef10b45cef96a1e97971172ad3ce429ccac42cb73bd71968892e673071f22dcd39cab31fc88b8c85594a44ccad90e45d212d55e9e81aa2ef3a53929e8ba4697a0699a72fb12f3bd719692f9cc1c97842f0ead2737353e429988b2d5334bccd3a6a31fbc8a7a572d3a50f12d34dde3cd0f7d98d51e572124751b0e9412a90ce491449395c89cd3ca8c7ef2282b89231f4add20d3c4cad4d17a6995f5ee57392731f2b6a6a5b71c89a55e4bd1a685a9ee28e995c854125697d46c3750fa34a829092b47d5148512949217492153495d46c25451f4a5212a361e0890aa294db76a4ad5b16f4f0d33be5653e3f210ef42e56a7d6422d372395) (br 166 (k 7 15 0x40d467499ba53157511bbca56637225e5510f47d2d5918c88ca8d5921c79334e95b579b89793a4410411f4b5d6c67aa810b4c65512dcefb8851ab2669d246d33b0dc74a0e928d864ade77162b2a4525a91a369c862c64fb4de9652cf2ba8ba9867921eb215ea1c1cb7206cf518550343d5d4b574af43bd613a69e42cd33bc8d314addb6566958d15342ce9d2e456d6d68721) (k 8 20 0xd2d843e63e83a57394642424092a410a74a8cca5515042f5ad486c2d4a522d76fc4890d86f24a5832f27dad68b9da99d855f54d47b88b94652f2536d22f799c8ef167bc8825c96f42ec3371df2b16f4fac8b0cad2f3e4efa88859df0715983d05510bd3e52f485de5ba82a8d3c8595977a82b8aa32b0639de950c3b3946bdb6c672a11795d64778cd95a436d4dcb6d0c656db1926690d878a1f690d85174cd411073bd7a858ef5b9e7a562cb44ad1753d37b092ba08d32de72a8a325b4ef42c51ddf4f14f2f6f25b571c889faf495b0c1cdc8529cb42ac9722f521b09596853958521d490b3bf232b0bd487125c8ed6e5212554fb0883d86b259d21566f3370f34ac665a74dd4b5))))))
(br 92
(br 94 (k 8 21 0x29ebcd856b4e541107bcac35d137bcd347dc34ed07b488e22c4ad1de9f2dcf224c9f3e88da5a8b50463a6e87a5e8fbeced10e14946589f4ea1e42a9f44db0c0a0e2911f43d916768711bced488a33e9d42a4bc7d0fabf0fa3692eb13a46b551264391b459464b91446936650fb47c3d9c72baa855b0e7a30cfb86a15174cc518c39e8c3aa8ef8692f26c26a8d221df2d554fa266a0cf50d46b149591b17e63cad3faa98923e9789b95d5559236ba50c8f95da1a9f796a537908ad58cf35568238ccf34c3ccc534d17b356d2f2ae7b1502dd3e792a98aae86a12255954c52e93d1e4e9368af28cca65413e55ca9e515574e20c7a7a2c28cf2fb1233345c557129cd74ea0f69c9173c9546d4546511e753a4a358895ac29ed74554551b35) (br 154 (k 8 18 0x2fc5f9ae7da4a35c5762e534cd250a459a2a329bc6997e8b3d8baac2751946d2355174946b131c47a7e4f9174ad1b3edae35c8ba7e1e25aa3146912358e1743a4a32e96a9f5fb0c3c91515522328b11f6779369f42cc73a85a216639d4911c85fa7c9d2289e97e7b24a7d96a29a7d0b288b522430f2a928de912e9034ad1b47d0f3ecd33bcce13a7b27d0b065caa4a5a9743912e5a9144853e859d4e2244559d448ac5d2cf21671a3e43e66ae84527475234879aeb11d671a7e2e42d0f35d8692adc25cb71252d63e7db5d574dc8f9f70f4fa5643d3f2bd1f33cb5174d72456651d3f4dc99c3e06f3) (br 134 (k 7 20 0xbf3a4911e47d0b128d162c8c646926638cf3353e5584598f4f5b88b31dda2074f5747d3b42be5efbaa95d5342dd0b96d54ed4672a7505d6791a2354b6196e2dcc3aaa153315117eef464516789b465861b4b376ad445d866396ec509b2deba9698a4869b25) (k 8 18 0x12d0510cce90a84abe96276d54451948519e77aaa76ad49f96d95a2f151a645d6e62896d86332511f77a5663a066e6c25e459cf5418a8451f42acb77793e63a0675aa8b331c8196663b4c5bd7c81a5b4316663a6e4a4acb32074326cef5ad742fa6d164569145bbb4114673a59e5b9da75aa8ca14f3ad550a2acf30b361a673d55461cb58a2cc4fa573d063959674d5743169b173bd6b7128253d2b37361aea9a234695e5b556431d3746b2abedb4aea9e99986bccf4bc967418a93d27aa0c550a5054d16663b4c79d7c9b1d679ade4a25e77b3cc342d6a1aec31d52d2dd8b21))))
(br 102
(br 146 (k 6 11 0xf310286a43955341c49b488f34c96a1649b585633526a1754da0ad2aba5b4318655b1413b0338ceb2d66b1910d8393541de6b7) (br 98 (k 6 14 0x6ba3e5998e8ba3685a0632d3ef924483a3641dc641d1725648a1ebf819f6c313d4d52d4f986f30b565a2e5f9ae4d5e6b7) (k 8 17 0x23e95d7459205713a59116e9c951585594e56248c3446e165baa34d1172461aa6c649681e481266a2a0dd49cc64cab4b6d216a8a868ccb44d8d2a1a333d67846a873d5b49cc35f22169ee55e695038a9a81234b79eb5a5350b7c8454a9198695a8524294a725b9214e54d656f21485bd35694e4824ad1b5e4bcc8539544e25e50747efa575d210b95d351f5e6ea0e34d6554157d512dd75b0a32256baaf274ac25f74b51137394661a16e4dc852b16ea8a334d9ead4beb12273c13a459baae22442568d204bfec9644e91a4e5322a9c4e91e63ec9967a56da08d257b27c96495a3e236427c9c4e94a4ec9d3719e94753d371f66badf0f1625793b214fd3327f2d18686a86caa671bb096d1357d585291145922e7515e5b9628d117588b11d59e2acbb27c9b2c48d61a448ba06598cf20c8a9d0611c4eab52563335)))
(br 117
(br 94 (k 8 15 0x15721c4f83e95a9f338bb2ceee1f4b3378ad0fa5995aaf43c7c34d352350b8fa5c57976598af4390b2352f0f0b321c979a93569c5c2ee163792ea184bc2d436184a91a5ad0d5f0708d27c9116a952655e7184a9ecb52145a9c556698aaa7c9712aaa8caaf2d4d33e8859329509445194b53a48559869966fb2651756bbc9f9de206ef0ab779a72f43eae0f64fd3e54521858e323c7c9ec3cefa39473bd3f2bab3a7e9ac7c8fa5a8d9a677a070d4381ee3ed323f0b3bd2e30cb525a97a3e94c2cba96aef83afc43c82b68aa5684156566b7) (k 8 22 0x13f4ce8e43afcd303be1a9690bae9f4552322ac5d41ba87d506aa8a823e1b179a8ef2671950c46d0d7793f506162ad54aea664ccd5155f88b9ae9519515598a323c77a323a5811066abf5a84ace38f91ea7a7e5797e87cd50716b1926a8d659354549aa2abf15e5fa5ecb69ac42c4aba1821eb15da5485494b52fcab8c88cafd078591a69bb44b847d3e59b2cb5578bb838ad484b12d5ae2bda6f30ea36935555254e8bf429554491a146bf23ccb5a883a86869a4ac8b56d4c9255757124b2156adc43555428ca20e79add434664a43d179a865454a1c948ba1f354c91a43d0726a9d489210af8ba1f35555622169f2cd03434b745c16647c659587a2e2acd56ac3))
(br 107
(br 98 (k 6 11 0x12a46abc8516a45cb54f8236068da2cf951b0c4952f45df291a3e2348523dde8daac559214d93e4397e51adc5a92616a49a548d5796ef3) (br 86 (k 6 12 0x9b3bc265f226c3d63463954d3769e65bd54589564f9e62cd6f150b190aba7c8324c8f9ca85a57523250b7c093216ab2b5) (br 90 (k 8 19 0xab26c58956799da9515e9f1172c4f39a96e2ddde4d5294f6324850d0992c48125d864f95679cd42ad164093eb719e5bbbd19d493d46492a2a9ea53a9e890d4d4b73bd190ade266a8ca2a4d519b8a52233715d58d9e915aa935496d3a9de9a427ca34090a4d89f4a881288c3448812556225c4ba333f61d7526a8c93627cab5b9de8b0b19aa865ba327799c77966af349192868b90d51162a099caf02899a06879328b0719a90f5ba338721eabdd4b7b365f8862dd1923e2f3f112af0c8ab15658a6c55562799da55a548195e9f2ae04909033ed36a896e2ecb72bddf590553bd2a5193e3bd196781caa258a6d43465867d) (k 8 22 0x15e6397e5b9d426cef34d665197e5b8fa8505e5f2748dad350cef6a56135ab0d05223bcb7ca95d3e481c08b32bcef3ec9430cab2dc87206bf28f521d4368ea91ca8bf28f0217e51996db3507dc36a2a09913e521a6a329686d1213a8ba369022c9a42d176579542ecea2c9f47d90d3e45969a8677a32912424cd213bcb7b0ad294ea64a0204ca1a89a468eb750f46dd486d1d53ddea443286d1d4b4a5abaabb8948e5411a32a46c208853810912bcca228ea19691368d24109f25c99368912bcca46db48b9f27793e3695e559a92d09b34df28696e779d474cd41f4da4f956aa2cc2cc862ab10b346d369a9de0d2acabd964f9465598e5f8bf3e85f8b68192e3b5769b177351174d48f5d932ef1153e8da4ba356295))))
(br 97
(br 99 (k 6 13 0xfb48d1742ce340cb727d2511e59abcab28c28d0a228ca26e6a28c998a915214651152353e579551ebd) (br 90 (k 8 17 0xfb4f95681184b115e8920e578a1a2e9727caf7d9760e2599369f2ee0625caf50cb77991950d9e4a5354653d27a94ea541e89354f51917d9aa2ab8a529e915aaad3a95077a69041a7c5fa5cab28d0222e810e2511953a578451451258883bcd1721e57bec8cb3c6797f033485793a8340c1c48f2dd024ca7c28a86f32ec321f66799c5bbccbb168228c6891414f956812c4ab810f948490e258a4a5215061641cbf43d714bea22ecf3a19258c9f45450b8797e2969bc2c86d459e8b96f59) (br 98 (k 6 11 0x86bec4fd5e46dc669a07170e94f90e4b89f21c8f3e5464e90d45c46af49fbe55f0727a4b90e90a5f0f14613f374e44bcfe068ba1e27e0e71afc71a0e879e6b7) (k 8 16 0x10d40c90ae27ca7a86859a050daaa14651a65ba32a1c94154b716f1743d021c8d492138a32810b74095425196da45c5fc3cd3350659aa2a0b34e914351a685974869f28519459c54d20da7ca1525167153e90d2046535315aca644d46a368fa0bf59cd49a9a6af328d3429358a8991035fa0f25069144815f95e550a39a9da289953a91055954919aa2a8d2865ba32206cf2fcaf1c669adc586330f9a91919e5f95e5ba1f35ba887cd41f5f255aa92116eb38aac45461a64579a69079e8ab27d2917eaccbd0f41c5889b34c94da53e34d5e559545593e428d6aa1f46350cd35642fc7934d3e589548a0f346ce3bda6ca1a34c0af225755d4b230b22ed38a8ca065409041917e91083150bf489020528f3a562558bf4d9566abd))))
(br 72
(k 8 17 0x1f6879762acbb09eaecf20623afc34d7a678ad5dbbc2fdde6721e6597e9719e4b9de5f89f25d96255154957656c1c5f84a90aa3146bb1daab4657a3e5252648d56b1c43cbf5eb1441d1fae9f24e55d868bd576c2a0a9a8c92d62487a376d0fb96a73a54654307d5057a2f53e58bbd2a3288da6c631f68db4c5e93258bbc3189f77a56aa3bcc732cd33ec9fa1ef39a83bd62f94353509b7ca6a86a64ad928bd1555ed0ca0a345ecd62a09f4bc8d388f63ed1b5191e79af58aaf)
(br 67
(br 87 (k 7 17 0x27e34d9e19e9fa7d392b65efb2fc3e87da82bd274992ac8cac4b77199f1f29eb5a831b45c6296e6597e679f70707d1c47911e8d2b4991f6954657a3ecd34f8bd2d49d558d3588e35bbbc7d9da5899e8396e5fa365dc3c4d4f94851b8f8c534e7e5b8bb87a0ef3) (k 8 17 0x2d4b127cbb2b4f319e7dc3c4091246881588f2156751944a98a4ea045116a71224792083aac48d1447d9da811e4990286d2aced1464e98a32a045a9c48d224990c85996b0f2ecad16ef316e044c96a4d64a2c5f64690d7689925485224ab1967dad4c52772a58cbb3cd0f6a7a23bd0f2dd0731c2d4b17dad64553d4d52da791a76ea77a1d48525489234ab2d49d31702691766589f2ccbb6797e464fb878b5779f43ed9e5b97e3ee1e27d0f2b5de465034560f6d2c24e894cf50d5d49d4a90a20f2d4fd034e53750d0f0ed969d4854a6aa2f4c74fd218a8fb5a8fb3cd8b59))
(br 62 (k 8 18 0xf33b57665c1c589327693f69afc5e9c6698b119d76839f2ef10a4acf91f70d495159b84eb388e28c87af45e912bb83b3c0f6815e91a97033d3646c1d966297a3157659a368b97e698aa96b5157d431124c9155e966d331467b2df612a4d94647af48922a7ca345fa4c9d264aaa4ab17188cc7d3f11a67d1c8cd5c9743c50d19679c65dc1de609b24d5b464e226dd2478f6bd2342557a9912aaaa4a5aac5deaf) (br 57 (br 87 (k 8 15 0x7145525076d5cc745d7a95314b52c438a748913a448bd2c88b91abd3c84f9e562254c5274b51568912a3293ab12089d2c44491afb45ced2d499028751c48d224990c8ad274b52c42549b5e96a5893a469545b8113a4491a4a8bf5a8b7628751748ca549f589755a4a598a8aa364661f81e889ec85394552d16a878c58aa3781de89d224952d45b93e69ac4c5ca9a48ca2e2f5de20e9b235193beea274b111274a666a12d46d36a19de9513b35aa8b18a88d2249d62db4bc882b0879a1e9b3bc3cd36469df754a89d264a19de95aa8b34acb1256aba5e4ae1e8baf5218a8ef2fd6a3cd8b59) (k 8 16 0xef43ccf24a86adc86a5681c1cc70b731d264b8ef338c5288d35fa5a33c719e6b741c97132c7ca8bb3cc8dc3cb4ea7a243d0725d3731f7a691de67a0e6388cadcf92accf3b4811de9baf467ac48213a62a048d13a4091ab1224990c90743c6f25ccf19eef21ebf169071766797e8dc3cef34e0442cd33ed1b6797e232cf3cd033ee1e17e955d465215153160e2b49977db4b09d25e53d20e87db57d3b55d1770d1f6bc9d3754a975429291e6859f62acb6aa41e2a3ed6a2fd8b59)) (br 52 (k 7 20 0x155354542dc6725d07459211b4c27d9d46519e698755f96655a7455a148917e719965d9564fa548d17e659a699049bbc9f5b89f5f9967dad45996e5597ec507caccab2dd32c70791f2bf3a8ba0b7154ab448e23a8f2cb2ccf93bc928ea4db3cbf4e9152ed1a33d073ccb338cef31cbf2ed2a23c9f0cb2fcea2aa2c7d9de5f99e95588cf2dcbf3bd6a3cc8d1c6ab2dd8aaf) (br 42 (k 8 20 0x2aeaebba6eef1970f1de7d9c665c1c4dd075897a254895d956cf12548dde27479224b1679e671adc1c4795691a4492a62b1c7c96e3e55a5a93a3292a5e91a2493d2fca227495388952fc8a91aad3c89b1949d23495588b73cc5d0e24fad4449da9d2b44548f568cabd09f2ac49418ba3891e449da951155688baf52a79116498ca4e92ab1ca89d2347517e5127a7497e4a9c44d57a791364e91a4aac4879c67d9514fd1522b0f8398e34e2f95de82c8c2ad3146515a5aa243891e44a54288f9254e29d08f3a92ab12375209f38af49d2c41debd4a9125893b550a995d412357a769626511a4493b354544493ac5b6814a42209d49516a4a93a712345a98a4e9444a91a589e6b2af) (br 172 (k 8 17 0x5f9d4952347b15aaa92a6293a5a9c44680c9c4293a8e44692a490ad3149d264b5389440b7419d43aa3432b12aa2362a7914f4def214b52b09d25b49d0ca4e8f375714aeaeba54a9392d6a79f6768ad1fcb529aa9712ba751e48123495484469023a92abd17a90ac62a274951b4511c56a4298a1d46d234512144ca0419d327902a6c8a8ca17a55bbd2a6296a4e8a217e329d495588851da45a5476ad49d10d575151ecea1b52a4e89a32ac44e96a510bd8aaea3290a4a8fb5058a4ea04794d9042fcc74a93daa8c72de2a5a98a2149d2d4b11244e96a51116811e4823b45aa640a163150993ad54b531432234752c44a9e43a92a458c522cb5274e2248a22549d3c9043151a418479327523449588655e5f) (br 47 (k 7 12 0x7a3c8da234b157a54250815996e5895a65132469631516e79b14253554a8ca9aa2a6287b2245e9124a93a810ea1ed2a559dab11e7022f4f92044a956b13b42c5f6999db6dd487b204891e44a95676ac4254853151583885778bd1e4ad2761f6dca85ea548aab47692a9d2c42d5124e97a4a8ca174bd22c451ece23c84192e752548b58e055e41) (k 8 18 0x17633de6952b45895a65454c50bb468f22649d9a895aaa2a2f4b762abc1c46d4a8b72b4b1328ad8a98a1e48d2c43d91a4493b3512b551631512a4eb155e4b2aa4495a141aaaf4ed5f52a3289d9aa2a628aaa15254d49516e4f956b5274574ed5057a4a93a8106728c972ac7b3a93a4a87545495408ed32ac45a93a891e70215658bed3322aed09a8a244ec429a7a662549d225b13e4812c5f62b64a2256a76e07522147b254ad2744a93a812248a96a3290d3a4eab11e425485315158385ea54792b49d87895215df6dca82f506388bd3ca54c518a89274b10f2768ef26c7d916714a9122acb72f58a3bd173eced4e84aa256a09741936459d49558e055e41)))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x100000004001404000000000000000000000000000, 0x10115511c4109400400000000000000000000000) :=
(br 146
(br 78
(k 8 18 0x51d0f1b681a0e1ee8f1ecb767ae4838b3a9f354fd4327f7787a5ec326a4cf5243d1752861c1ca32fd7220e5b9865fd2d474fcccccd63cab1648d1f45f021034b30d3f54d3334e9ed70f25c90254d2f45d06555895955f58cb1be47dd355345d3e50c65bed173de8e45cfb6b88757ccf45d4d87c9ccab0252835e6b0f47d176d8f22dc9f30d655c4ab156b8d4cd8b0230d734d5057e2ad17506960a2b9107a5d0546eb27e3ae969394b49d462e27d294b91ee60cd36b976aae06661ae5da83815e547de8afd2c69cccca88130d816ba8e34eab27c694b4fca3bacec3c94f49d234fd17b18f745d760fb6464eabe3551a392f48d173edaf31)
(br 166
(k 6 13 0x2d2c48b2708f760f02a90aa9f489312792eae43ca9462591585790bf5e4f2c8e6571528fa708c8afc87982db182f7c0854ae2a5b4a14b1)
(br 89
(k 7 14 0xdb3dcd2c13847d0d28d29452ac4879ee386c24294a36ca32c4f7a7936a11425894a638e471936a7ae64090343d7e518a5589eea93e48785d94252b6c5094aa33dcb1a78b10fa4694adb3dcee31ccf3dd36b9)
(br 67 (br 88 (k 7 13 0x6514a70b149d9a99ab2ab893baa92735d812e4e1c69a9141a5a1e93e377a49cb9d8947a89b4385812e4c33e8ca1f469384b93689440d4b50e5eb5abeb89f231b895c6461766b9e6aae55719dd147097217ea9312a39e4c33e8bf49cb730c9a1358b75) (br 82 (k 6 10 0xa89e447a0489194ca92f36d91c4923b8d14aab2a1123c90275de840d55cd6f5b9a2ae25518d644af549020eebf2bca73c9f25b94285) (k 8 18 0x5792e0bb4551a24349127920475a8693a763cdc6818e128d8e2fda667871cbd655047b1ae855b8e1578391c3411e4815d83ade6696047b302851e6c4d14a362aa41a4f21e51214642b1cb72ed528d2823de8eb8aaa30cc734d0336cf74f84087d5491b3550d3f247454be1e1d6709868123576c10c16283906912b847f29e838d4fa1fc57a24ea276a2dc4511a4c53c809472708a2349b4792241c8d27d3155253c61c1c9b092369d460b144512e639822a4f3014c15c6ea2514f41c9b1a93b36c4bd52e2c486be0d7947f2b4546ae4988e197a76068c33044d2345b972619d46197270b16ea2e4e14c4a7b144d237aa31abe9144d5d41e9a64b8c275de84bcb254b853b1f5314293b4bd5543e8aa1))) (br 177 (k 8 17 0x41ca7282c735c619a66597660889628815295230c9f5ca8238df2a32e2289f2408d332cd7204f9a59e41e6e151512348f2408ab0d22d98a42a069f5055223c7b28c5195ef30694f99ea91e5723e5895049da8eabae2c4a828532aa0ae2aa954618c39d9f2c4d154a65847dd65d9a681abe8ba7c9322eab60afc2bd824c58a54a4e4ecf9505722825daa4b96bbdc34d7e1e58e619762fc832ac9f2ed822bc5f936c72ecc1136a35c8609869b1828950b6c11e45528ba1a6a5104e1328a34cd0f6454b5546b8d72edc25ce343e973b12ab513699d594e1312a0b0226c6528482708791b47d5ce344a504c5147caa6aa09b77a28669ad6b8c5c2e2f341cc18bd7cf9173e2b9ade9f3231aec1b9ae8b7aaacee8a2e661ae2c49f42d1724ed894d5713e8d43e8d2a29345190f5175e1c945c1917ab97470b025c8d226b16eab1) (br 199 (k 8 18 0x16e46aa46b9e69dae4a53045f8bf41d7260c7ccb0eb368722e9422a94a2e4a53a8b24d52f505234f89fb8853eea57b327bc9cc39ef3324e75a773f17e839ef51a383ca948112eb120ea797eb91f6a96b8f71a67bccc75cfc91d44a9a762c4b991ae34579858a468b9b636eeee13ac8b99f2735e304ca57f72abae345878bc0d47d0545c954a5172529d6aa15f27183331633f3de8e3dcfb1d69b1ef612fc9199675c1dae1b651b8467c9c67a2eb8d14eb878af3ac7f214a925d9913c2fcc533d523919448e8a7ba66a8b4de65b146126a3a88aa9f9ee35ccb3c8a5284fe314a130e286a2a3758628ca3144a2847b8d15432ae27cd155e1aeb10d2c51f2a5698c334ccb1a66797e10ae2a52350a31b475c555514bba4ea2c3d8245) (br 34 (k 7 19 0x51a0e5ba945d11260902650975c8d23e9a69da4e989d654535709b5ad18a588b93e51a2510750912408f41b6faa0b5a173ad5047a9aef4beaaa551e655a468b9174ed233dee27cd145298285127385695c89dae581384da2344a2e4813147a2a82e64e81a1eb4aa38dde82e4f2449024694b89247713068a2e2793050b79) (br 23 (k 7 14 0x11706a3e82a2a855528a53ad543ecaf3de4e304f79994fa8a7f4717261a6253dc275aec2c4f79f8c353e963dea24ed23a2bcc36e9e45d2fa29174be4e75c3ca88aa9ae65cbc7dd1e4e28f2748d41758a9b132f5acadad71748c91ee491be571a29235ad5f507026058d0f7755bd5f40ca384baac9c2ecd73cf2ab8d167614a793e43aa345938440d7e4dae470b066379) (k 8 16 0x1f5565baa4790ea548ca891ae16e772bd728d204469462356e26a06c51556f4aaa2a945c61eaa976c132c4794e35d366591f294ca1831f4490f3ac98a4e9d9d6fb20ccbb99033dd0f3accb35c75a065b9a6939971f5f87094ab8d14c3283814eca3a1f273ad317187922485204358f27b9468d31293aa2a52f6a8b060e45c3c89a1a8fa0a8aa28d4a294eb551712ae8a5c9869891753dc275aec3acfb93a7e41ea27bd1c1b74754d234bdc21d735b88db3ae2e25f2767c3c26d1f41e9e386ee282bf36dd64bd1798a7641cb8c5d2f4ec83c8e8af3dd82bc7d979451f57e51aa43e91a36ae4c8a94408fa528ca0684a36ac44496e4685b90a5dafc57cbc40a8d521123d1846d1962551485508a33dd8a555bd214c8d154a13bcaaab4521ea3ef451a1f7558eefa25b)))))))))
(br 143
(br 96 (k 7 14 0x28a87246a3a5eb8a83792cd37287630db4faaa5153f7993fa394b36e1ee104bd14a37989fbcdc2a3a1f3b0a2aca9a96adb31d123ccc74be9e43d0b31cf740cb55f8c783ae4a1a8e2af354cccb4f9234dd3b50e1e1dd4f28cdb13e51afde6eb2165550faba8727) (br 66 (k 6 13 0xe14bc206bf31e0e41cbf65891ab250cfd374ede697dd4b68eb2bcd2b52943acd22a4c5286b225ec52a465a75c218f07266f34bd6952d944092fc4897e25521e479a0ea9ac989206e24bd8a5096b45) (k 8 17 0x1474ee9ef329f2f50ccb127678b56598f070b12a55e2c4812a49d709d6e3085ab73f4d54179ad6a18bf246d733e0e2c4c56586d99685d165e35c33d12a794554c69ced7e71bcc204e34ede6a317e518eb71d0c5568aaea06a5cbc2e59e638eb6bc1c5a8b5838b11e47d3857ecbba8c6a8a1a7972fd4f38eeaf31e6329c74310ba29ee52eeb2f142409625a97ecbe28d7189448ca5053b4cd7e71bcc79d0c6ba772f18e679236bc1c578fa246b1759aecbd88a1d8c65b5c5bc3f3a491456360eb598d5168665a5e1c7430ea4a94258c1d2f11687a062dccf1d52e314a333d02f31425195640a0e2f29babca35897ecbba92f12e71bcc589aecbd8879973352542a4952a98a3a903751722679949db19a9b462aca5c8ea32e373a5d)))
(br 147 (br 96 (k 7 12 0x2d45a90b4d50c7090e274853142fd1ecbdd4349727084369a68bfab85add687471125f82e8da4e955450d24e902b541d542fe9a8391710e8bcbc36e9e449173dd035fd3507bf94d55e8e1024e954604d22c972453025c9b545102b5aaa7c30ca37189da9ac37d88763863becb15b8c320e51b8dd6276eb4ccc740d7e57d17102228ca5096ab290b4d1c65fcbdb70f) (br 101 (k 6 13 0x5ac1d431751754d5894262a7c33cd6ceeea2c4ba0f29d2c4b5a6d541f675d5ce3ba8bab8e865f8422ea36a84ba5d4a12d565428e31e45aafe9b472e62d60e3ad36d7) (br 131 (k 7 17 0x40caf30cbf13b12f566e6a1a76fb31d865b93b759c638cc36793b52cc73ad7f0f0cf31e9a2e858b0cb92fcc727eea2fcc72e6cb632065785ad3458dd45d61830d3a5ad34a69759e2d4752958f550b731df610aa3564bf2c5864edd6d7) (k 8 15 0xe32e6329c65f9259d28eaaa1e6b847a7c51d1cbac3cd7248679ae5f9a775338d755433e8e879af753d8879af75cecbc1b70f51cd797d5cbaaaab1b3a0eb5517551c3cb2a6a3ecbfbad1c6d986d71af9d97974aaa1ea389d2d42fe8e6ba1eaadd42e4bf4eaeb9916a2a93e6bec65f4d067c8e1ea38ea52c7b3ecf736c4e91f0f13ad714a6b9526397e5a98b4797a1442e5e35d0f5544da9e5f9c72fba8bab5f3a51d0f35c51aa6999c7571af9d2e82765e75b5c23ca54ceaf4742826f3375aa61a75551e167b8a34ce1ebf1176b933a393387d3c5a68e3ab8e9a3ace305d536aa7520c6397e67c3e86b7)))) (br 139 (k 8 18 0x43d474cd3f4c4719a60ee50b846d9a6af1a6d7ba84cd1ebb43c4e8d343b5ec21aefb36d3342ce32ecbca7a624d5334c56f4d2665153b4c56f4321e7ba66143a2aaeaee2435d5d43e5eabdd4a1a7699d8450d534be1e98a674d5b9ec99a86aba622666d98ed743e5e8521e5d89190e97b8c4e9364990adb0bb97a46fb708e19889aa8ab286a5ab6c97bed722ec87a8edb262f7578abac4db26a91d2c9aa7ea5a676175b045c9d6304bf3861e2d4b935c70c3e5ea38e153eae2fd675658342d4b2972f56e8a7b8a2cbe86384b935ceb4be7e51d652de85ab7453dc35d022d4bf306e74b9a89ad1435eeb3f52e461824298a5bb84b93ac42a6ea6b5e662ae75a66c52942fce399d95350e113681608c14294f2fd7252d1662f319e97a769183ccbf31d834b9a8a5a8f35ab84ea8a2fec7612154d2aec1998bf4bd3b4ce7f07) (k 8 23 0xeb75295554d45f98e2b6a5b8c60ccd0317e6098af3bbb842eb99b78fa5f86d16e4da84e113a9fae6b2c31265da9651986a988f21666d726a2cacab1a99e3dd11829f9142bd82ba90b794ddc25e561678fb38d6b40d4b4d45671b4343abf45286594b56554d5754532aea2eae150cb296abadecf73b21e176599c6c502ea829da66d6ac4a3267676454b628a6abcb55c966d74dc506766b972a2b3de6514a31d66d9f6d716ac76593f143759666194b7198e595334edb70f4dd82147652d454547351ae790b1ced4351dd46b94a70a5455e6a4a94a5aaeab110a16b7558d145d561215ae819c66590b63d2e0e4ccbf99eaf8af2e5e657d6565d335e61e3ccaf4fcd36bd1462a6a43cafbccd726735a2b8434cc735e8a1b6af31cd7ab8d7a590b99d3e5f230f3c4a9a429460af2e5e660d155d52e5e6385cbcd2f535af31)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x100004001404000000000000000000000000000, 0x1010115511c4109400400000000000000000000000) :=
(br 124
(k 7 16 0x11342c94a346ccb06199e7d9c6859291e5182cd349945d6e65a7c36c63b4cc346c7b98e71b2ec69126697a863dccf29caf8d861a84931a2af5b897bdce33ecc733d463dcb72fcc74fccf65aeca69251a6ae55d0a50d25b292f3dd2345d5e9d91348d974712751867d5d738d85a98a4d97ef727ccf65cac2148d2449998691a26c52e64a4c9274ad233ed46159abad65fac2a6c4d2f49d175b996d7)
(br 172
(k 8 14 0x27e93b127117561264a6b62b48f32ecd74ad17ae87996f5d2a9895871aa5050adccb3890a2172b45c4edae49e57954c899488a193685a4ecb14da39176badcd209b42d32a6a4e1c5472f5cad465712634ba1e50a2d4ae9a4cca169ab0b146c50a388bf35d32266ba55ccb50dee818f3a893f40c79d443d25f8dc495718da3a7ee48d7d8cbc48a8f43938aba864c8f32ecd751da95b842da5374ecfc9fd74a1c9e2e40ec3651639796ea6aae5a5226b94b55d432ae93a64f30f3ceb7aa6d465625eafcfc55e7f6949e2f35)
(br 92
(br 157 (k 6 12 0x14d264b5282a6b141c4492640514f2671aa6ee54b654d455d3f51ecabe8629c38d5f565bcbb29aa9ad2c94594b5d8a7ec0a9aa8af3c9) (br 129 (k 6 13 0x5158d1ec5d4ae5e8d9e78919e639c43cd1bc88ead6a649798a5ab042644e9d6c6c69223dcab33d76266cf18aa8bdde725) (br 80 (k 6 12 0xc1314c31e697b3c3dcf32ed823dd8a619173dd9e77047aec1d6d94b4f87b8944f21c5d52ca3598f718a3aa6a52bcca6a5f473bd3c28d7648b1a29ac51d535295e69b22e9fa5e7b99f2b) (br 87 (k 7 17 0x8d07f3e932488a8e949b468792653b250fa079a2781c4b422cd151a4893a5508d244aa3e93b9509d264912364b6525e68a9e5f86793e7d145c4a349927442133456678a48cd431adc896d2beaa2a68ded45815042675a128ba92da66a2d2c0cd72aae9d419e7731cf248b141af1b26cbf28f2212982b5) (k 8 17 0x1d6bf2dcc7092b6e365b9d6d711b2d4c76db3c5463692a5ef709d0f4912a9693a8995289162bcc3a94a5a93a4c9456357d575c91e66bda4d2122c51147529460ad5352694d3049913369188f32443dee689aec91a2ed728a52b44799ee85afcab951e4caf8e2aea2a6675946f3244a6871c48a2bb1eea8a7f2b0a34ace25b8ba4ca4ad7dc91322e63dcc8d9e69b24aa294ad119e7bcac3cc9995b5c9296abfd58624516855112a75bd635a5654b6cd4b5ce8bb35c9b24aa294a5db4489a2e7ba16bf2a32bc78f32dca694a3a96a92bdca2c5c928e25b82160a3695cff0293179634912ed4792a8a11ec69c4994954a3cceb628136691453a48932244594682b2511b26ce24ca4aa53152765)))))
(br 60 (k 8 20 0x51d433cc5964a31a3ae254abf312d10afc4a6a29ac6d457d574ea4ab2cc49252454ac7068a7c8314ad731aa2afaf3c4852d455d3aadcc68da81865284691f4611744d4287a107451ab2acc8328fa6d234368f66a92b0424725254304a1428da052650f53a46d231b46a9292a5295748f1a4ff63650354e87ad8cd42dca1428c132a4a52d17126c6faaeea43b91628ab2c9428aaebcd2546c434d16e7109f1dd7e63a154a214c73e87728c8532d022bc7d28ade8a736aba428eac5469223141b6cb892152a25ea6a4abf2dc9116ec74c83cd4d5fc9f165475b8856590349d7e294955dd94196cacea9a3a92b950bf6d69a29b8920581b2c953a0e11154e49a4a9f0854f8cb3849353946811f4084555d9e64fa34ae84d20e8a6944fa9b454289f92a65821224e994550b75341ad95324693a851d5a379) (br 188 (k 7 14 0x33c92b2c81a4abf17e41965514a2aca854f9e6c129a2274740d3bab8939798d5fe36b518e388cac68ea2fd3a5a922a505fec4c19fa76a38899ef5740d27182a3cbd611831bd28f31ed2f215b50f346d0b65529a5544a55964bad0b2a15821a8ea929744bc6bc6d6a95) (br 196 (k 8 20 0x33cb2b5783081b065eab96e65a4a9f1414fe34b19d40f58d608e133d8d5b897a8727418ea55d435162f4719b24ceb1a3178d91b818a50f68af30b540b5c328ca9b47a5092b19e6b9953a4ac579066727c5bc9b3ad96d75a865d8250d944d44cb4ed450e945b68ad2ad56b42849ea2b4a764a2ae79d1460d957de286099485494b55f7521635a90b4d4957d13a5abaadeafb513a842afcb331c0d2dc97ad45ba754a304978d14fa4a850d4830cb2b26a7535cba26abeada4d58da8ad4a54a8a8e3595095d453ab0adad2cd4954975a99) (br 76 (k 8 20 0x4ed845d6946d0d495214b6a5eb52952532a256db8d6446b66ad0b4ac6adb515f4675a55f56dc8d345aafa42d2b5d1452376dc891b4945dd2891117799aea39239124b8d2a2a3885244baa285d9ae9448a8ea5b28b55952a24b916d5a56c4a5257a2236928ea5292af36342d5827992ab0d1f2a2d4a5be8d10bf32a743d10ac113e799ae48e744e98ec6922a510aa3ed42953b951d449c655953ad2cd495d6da42d6daa7a4ac8b1a35b356356d696a2be89ab8adae469a646ba31a48a8f654d4d707ac69aea394a3a83aa75a59aeb495b4ee435b619ab2ac6ababe94555d47544517b292cd428e850d6ca3aa6aa29825d1355a94a955f4544c1296ca4a8b0996b2a74959aeb6d3a9) (k 7 11 0x16aa29433ccb54d5458b9ad2d46be95958dd84346ca5a98aa2a1458d4258d4a4e92f3dd174892f6e5172cb35505e6244a56bc94438af8b9c2216872c26338475c5d3e45f1a55ca2c4c89b855f45e8e10a50c5ca2c4de6c1))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x4004001404000000000000000000000000000, 0x1011115511c4109400400000000000000000000000) :=
(br 124
(br 184 (k 6 14 0x13b4dd435cd4722e1625fdd4afd9e0e16e69b5e2615f9da9ea3c4d074dcdb0cb629a72b22f437bd149b93b7ba5691a3e71a0e41d8647e27330cf3ed7261943b1a271b) (k 8 18 0x14a3113581196aa96345d23062c0ac575ca86bd5d5bdc97332f1345157604cb66dae2af45666fe2af45a3aab4d152429b131462dd572ca842a47024dc6b50bb16054b650832ed2b51e7651cbb27cb1aaaa397745579073ec83c6d862bea3bdc2ed6e36d7f2f1a717898579f4492949d049a1cab33eae25e76b2aa45153b51d52511848396e6915f4d4b7aba76b2996990c5ca93b52a8a29545c78a5b29c5af611864fd1f297174cd2f89955625a16e58f17665983b1d355f1775345e8a29a8ba7c75172916364e2264bda66dabc4fd3352e267ba0f5747ccb6bda4a1a764ad1f1ee8fa8f1353cc32cad8ac2a6cee9607f1b56e65c4c71a0f4f10732f02decee7e53d138d8a9294b931ae6b02b4a9ac51ee6da4632df671dec97a8e9fa6e839619d9975fa2d0479))
(br 180
(br 76
(k 7 13 0x143245451723a872488ca5d28791189655724894a44cd7244b9322a5b294fb09030fa2e8ca52943956e46bac6aae268b2f0a5244b9b2ac216e54c7ca1a2c5ca29221d66ba959569440e1e4f9226bd1722214bb4d21eaa89d759365d49d5785f8fa328321aa75ae488eb0ebbd6943aa757335)
(br 92 (br 186 (k 5 10 0x1234511a309226286a4e8690e5b923f89a2989aacbc759636b90f58c9135e4f35) (br 46 (k 7 13 0x9aa8a8d1d43d91e7d31ca90aa3aa4557117a2a6612345a68eb9adc44bca931e3e4bd35818972a542488e4245e644a9a9a824952891f491c6858d8da7a270347cda23e81ed68b4111a3e8cf2fcd75485faa4a13989b234da758fe6654155c5f9ed2e69) (k 8 18 0x25e5f9ef070a147caf0da549ecd253535b88723aca931eae11a3ab5e82b704f3486db88bb1c8690e489dc4f60da1eaa457aca8f8da9da0bccb884213a45314d2c11413a8b1d04daa3075125e64bcf651a448997e4b922518549f4c50f33495747cea2a4fa9d05b5e537468b23092255ccf4eafa550a59b74f81a268f9b436d168258c4e9523092246d9449d3fc4acb555165e49d895c44e9523092246d943ae3f458b8939ae75e1407224a346d2847d6d86d184a95f947a50d235cda2291b659a894515b96865ebe83048b25cda5293a6968497e241a4614e886cab88aac9cd71436da9651bae6a0d2b88725c6ae48a75a55169bc9))) (br 68 (k 7 15 0x1894f85f9a57161d35651956f4a55149134b7253d45c4cbc274d1304d2169222a68b4124f350af234a11e642a744ea8a3090a62a94d2294248da750f48be371228b4d57ca2c5d35b88bf315022a4c5295711d46193af3a08c30e4c7489041a56eca8a0a6b81030dc69aa0d1443d5e759a58a688391d6a28fb4120552142c32a5225d10f244f35c68aaa885056ca28a55244758b9951f49121e48c9e6b75) (br 44 (k 6 16 0xfa2e8734108412f52c9325c9f44d86d14899e33d422858a0c5caa856e35ccf19ec55483ad3e6d987636349aa9b0f26aa6d558269) (br 36 (k 6 13 0x62446d04209428133c20482a515220e4b93e89b0cb32a5a260862aa4c12348214da2894c55085f986629054a69) (br 28 (k 6 13 0x32a5984aa294aa13142cd424e94a9132ac132ac4a6aa28c6e455524448dcc42922cad955720852654a5516f240ec224542a9) (k 8 19 0xa2a14a1322509f420a3435d812447d208622146d2447d36b452ed040aa3ed048204a94105791f545a09a952ee4176f20c8fa4894ac884d52f5063e818d7abafccf126bb209428122e75b7a3e8d1275612844298a33d524e8f6c627c531ecb7528873ac619bd5165ea0a6a8bd8c45d3ea53391721c9b3ac67b0ca5cd8b1a829f13e67a835328a9bc5d35d496358467d04a0d4d17c68a1274ea344a992659b2c83a26c3488a91f445d53a2b2aa12c2148829d29429542751865295259a2e91aa88997ec32dccf14d93a2615f03a2cbc49d135165f531d7170db9394b2fcdb75cd61e1435be5e5fb0c45d0e5f9b6eb29a4fcaf8ba8297c4c4895222ea6e444152d15e61610a58a6196652a442fc2952f3ba9e5fadc8260557b0aa5ae69)))))))
(br 176
(br 76 (k 7 13 0x1a5512349d0d2d6852850696e6eac69756b5b9429f491514c6a8aa515f26d510bae142832ac4852a57b5468a3a92252de435ceb44f523af2a214c8b5abab04a1708e148897e44b2eb54b99058d155146c53cfd3557942635511634565aca44ceb4d60789) (br 188 (k 8 15 0x10a34a50fa6294a4eac4428aa0d4857094a510a26296208a4471624529225493a2447d302c6a94c1d6816b85a1ba86798eaa954a2b0270b147d244ba2a4910fa489b57558a246b9d6a5a8250571a28d2aea4d0a238913b99d822677ad5370227575b28a5304b12455e274a29d667aa606658645154a2eaea5893a0a53eb84b2e242ea48934313e9124eac5522928a2a4448c6761c24898aa92949a2a471244a5274b8b050a29642b32bab84a5b287d24545819963916246abe0f541206b2e2452ac55249) (k 8 17 0xdc90a508c52e963450af344a1a2a378d29a9ae042c4d1a28ab03594488bab7a36e05c22bd812942bd7ec8aeae1be9a527545e28c0b858dd6b2a2444ec9336aea48912e12949db290a20670913a2e368218fa2b7aaf14557a144298aa129a9ae0475a2703597120f41124eac70252975a28d7294893e8a8abd6540f1263c2de9497a1c3eacdc2a0ea772a918a688555293a5883ac9db2adf3f46d0329ea3a838d31bbd2ea7b86b9d6c51047dca8f76549de28d19ae949da5699a46d68bf9ae042965e89962a0d142fe8ac6b02315423ad138193f636cb89183145abd1ca2ccc4e957bad97525d5895147bb9549a42e903d68d4b1ae16049126a6b99e4d52f7090a085708f772384cf29683570a3758bb3062644dc2930b733cd2a081a975c2529a946abc7098aa11d689c0d5399)))
(br 160
(br 92 (br 204 (k 6 11 0x14d674910c23a8fa48e3446d4b8f8d26d06931552488b727ea5cd58920657d453a60462a6aa8b12b8e757d2a8f727ea5c7d63368942a91358f1bad) (br 196 (k 6 12 0x9fa3657dcca293f5155fb928a8d9a4a8ac69fe740fef731ccf48d074fd4557e04a897b67db131ec69f9512a68a75a27033025c55f54e8ab797b5be371f) (k 8 17 0x13b2cac385dd5f02b7c6c9ac0c8d8b2ae35f2353581d8cabac6a9a07b16f4206bf6b436a07133df02c2903be87a10389e04aa6c77b3f12624f3a24f02b289d1f4a92355e17bc1d3ceb44e075116b5555127643d7c48acf026058534d144fa8e35c53d076ba8f578d86b9ee4fd5f621775781b7a44c9318359d2ba7a270313a46acaafa88b3a578153457982469623e94b710fa52e168a615bd6c5ad4d5515359d0891b43dc0b63659fee4c0aa24fd51d4981588a293bc512857d716f69fa9ceb5a1b42346d2468a256b70abef648f8f758c2bf3ac0a3f4b15275c0f1a1ae79ac79d13feab43552a92f0b1c0adca91864fdaeb1d7d3a0abadde86b9ef130ba58952148b29340c4693aafa88546aba9685b56f4d0b6b812f6629c2a888b544f657ee68b79))) (br 188 (k 8 16 0x634c6d1491302deb1aa530436922b127438a311b4894682340a2ad14e1244a24094a5153b189a2b5c128aa429f45db845da44ba1c28562c46c4fd5d0b812c675d44c28abbd0fa31cbb4898a52e375a18a1a8a3456f46d27562a91ad46d4a70833cc18f90a9da06a9a29adde8a93049d6f481a97325dd6351503a88e45895518267d146391a679f49131a58a9552491222471a05da5aa4c52c45498b3f7098dde86b98ea902554b0444b6aa6b168a44d03516a259) (k 8 20 0xc54d435ceb38913816f4a5112e104a386cac2aaa2c5132ae85c08c0d95556147a22636e05552a85f9ee899d7814e9651ee81e07aa58d99de8bfd95996157d113c0afb5554f624ec75c0ce1c6895afcb13dc2a9c313a885ae265884152e14678b268d5489e068ba90d4b027094b99b2b82d6999ceb7ad88ceea452d96a2a681a4891546d44f5381aa95510a384db996c6fa40d4bc6889e05635468bc9053d8b2091365c0b7acc9136670a6a452b03513871a2bf855468bb91131622e93a1f51aaf15fa29ee8dc7c5891b03d484293aa56891f40ce247c31cc5208ba58d148fdbc57bdc5790aa2d8c7b9631b075d8d3f5154a4e9630344875cfc589a233cd11c5534516254c6cd389)))
(br 168 (br 92 (k 8 17 0x1792eeb1cd55f19f2354c13d3a3db1b6529cd6aca1c24cb6cbf2c427f02d6acbb90776d97f999a844ee22893258a74bb954b8d1579a68bcee491d968e26aa3ea6a65dcb10ebcd9810c6ef3559458acabcd345e772b2d1cbcd4cb7571833c93a1051acc94e26b4f51d132caa6aa7431892e91aa9d16e2153635473a8ba791b6a5a35c213ad72fcc55887d1743087a754cabc28773735575d5656b68ea694f49e6a3dd65314b9acac31eecfc489aa9b8128ec6d5fb235ab2973597134734b4de48b9b7a636aac29736f772ab88d314a5276cad6d1c274936da973553732a10c32ae6399e99a3693b6ca318693ac5ad0b1a7b02bb92b1657f93dd54b9a84ad4b9aa7e99a8b0f4dd0733e4703) (k 8 14 0x16289e243063d94eafc4d1c2968f650af28503c4889a4ea5b2d4c1f4d7d49265095e2a8b12fcaf70cd4b28e2689434d0a270e641d73752e4619723a2ae22e279625b91246093ad6b2cb8d5e8e153c16649b9c39da6de4a29ee48c5890b47234c527491a8fad536f211370aa7325935ac492340ef21d6295e7522469ae45a95e41650aa92c4a17086d5d45a183713226894389103c4aa68a51ccf515230cf2ff1233ef3531475357e48d8e4e9ed4a99)) (br 188 (k 8 25 0x215990852a85a1888d3c8dc90a79528792885f98a7940879488310658da5191669935c23e94a2258a79112910452686a52912190f21898a290623905440d23ab8c5a6ee56251d530fa831c262aa70f27c4fa14418794fa25820f21cac4196609e46d58b84a9b4c8d2443cb14b22a64fb857b026995c2196609956eb10f6a54c84c94ae12e6c5177abee5734527614ab76240f25d244895897260b842e6b130e76abaa6d3a2d542e4e19db32a6a8f65) (k 8 15 0x13b5544dd4f8ddd42ca99d3e6a1c33b23735aa93b30d23a2e04ba88ddd499abfa59ae74a392399891a76a3d5ca3d9cabb366194f5fa282a8fba550cc5a689dacb5715fb2b0aa689db6cbfd2cce6bb928e8b8852744eae69a2dce134eaa186b913358d0346c4faee61e9572db644a7dd40f2550f29d23e6d28ecddd572bf3de6b9926a51ca79eeada8f352074db18c3306baa267bb14d10c720947654aa0c841314c2a5186b11620cb9152a642c51239162469426298e68991284d14c9e41ef7347d428195f53702b9a294d54d474acc0d546bcd63789)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_3 : ClosedState 0 238 (0x4001404000000000000000000000000000, 0x1011155511c4109400400000000000000000000000) :=
(br 160
(br 145 (k 8 16 0xd73ace144cc12c24aa365894f3865e89897d156560ea4b392a58857d14d73865e47cd7898d49c6215e660a0f451833f46d1210a81d84d1107304e3a2a24725142aaa4851d4b525447ccb6b9d661cd4920a9a2cbc9530a9ad9cdb44cd38902db2b0a31585c68629225d3068a46c83a376112f2c68aa8a0e8de2483a5e33de651599bfd34c1548c56f4c6b7b8559444cdbc983a71a77455447220e67d158559551248c116560aa441e8aa8d359d2cde45a9451d4b557945819458f8d71b6cf31ca350d1b41c3cdae6798ea1a364bd4b83904e22ca6d514ba236d73130733cb112fa29769a25e83d143d1b4ceafa256b5651d6c52d582b9063d2e0ea18ab9974597a36f9) (br 149 (k 8 16 0x6299e21cf72560e711727cd3479974979ec3ce0ea1abe97a8d1b18e515ee54b040f35567ea2d64f9388f341d1b07179a373fc4989514a2a6a6296ad6ae5831f113548a914989348b246d898f91fcc9f2070bce7f1faca1433dc251586625d689875a7f8957545348b23ad13cc8f328c59ac85aa6b0750c5159e6897ef346c5d15d2a96ac15cc0c555821074be8aaab049fd357251555ac8a2a7f0750df33b12227ce2688b5274b1344b22d491345f2cb) (br 143 (br 96 (k 7 16 0xaf344e116951431571a2ac5e641858a6ae13ad135153e4d6aa8928a3e95e590aba5eb1a2aca516aa5ade43e883a298a5159d574aa3866a155654d475b168e1c23defea9956aaa930275732ae81dcd14697e5497f05512f34bd07a2aca5b54f302c4d166a31ceb6296a4d75ab9) (k 8 15 0x368ca12d94b8cd4605595c66a550cb4be2675a8a4bcf73ac4d572bcc6d0732dae18ab2a6aa2ae4595859fa06a2d657979aaaa39c432cbcc6c70f547ced5ae604e1594b2e65b55e49fad281d65e6b88c2ada891641d6a9abea5993e4b298a38d67621a4f9227b220eaba5ea95668a0a9bce7e83a3781515470fa70e6427ea9c2aca2968b79276f9e2a141ae899d671548528eb9aaa75268945bcad25753f4d4a50b12a5e651a0e97d14c55c8a2b1aa51d452a6a32ac5ad254aa841c2a6a28d2fa29c5121b59d3156d63497997452e91b40c2249579a3665cfc345e651a5e65d150b89)) (k 8 17 0x172bf07da4cf7a6849b5cbb51cf71527cae2a3a16ae9dadd431f2cb15e6b8e32bc9d9965db5cb79f85d9af455ec5dda55d69857d65a2abc8532cd7b18d72dcbf14d5d9e6a394d4f96e34daf45ab85b97f5724d3b32e6658d4781cbcaa98ac2a6a225a9304d112f42983850692949142a9a60d943dc89b0b6260cd6d26153514a6096a4a8c13866ab2da49231585595352ca7655d0355585595812aa5aacadeceef225e7bc4c5965ed70851549597b8455dae499c3331af353ac714c153702aa96adeb62ae95d2d5b5dcced523dcdb2c4aaaca38513819272f0ba38983351555969a55d6538983332caaa982d88c16d7533b5c92f20e67cecc344df31b))))
(br 154
(br 172
(br 139 (k 6 11 0xa11b65d9a6af55d1f2e252cf749eaa14d63becb336ceb879aeb728a674995c957594af47dd62eb6523f2f708d32bd7352daef330e578d79faae55ca14ee9707) (br 143 (k 8 17 0x2a4b128ab92842d7522170728cb75c8951f54232c2dcea548d2468cb5898ba91e6479465b90397ae44e91a54b446a0510e53a348aa352541a2dc85926b9bccc78b93453a85c1c6bcbc6a56d5c9a250e2443751ae708a2ae4d73af123cccb50d2fce9072dd2f32eea711634fd724af52244e2508b9257a9e4bb2b48bfd89374bc839e665a5e970ea4a9ac41e4f7325687e26ea2eaa92c4911e8a92349516e79a5eb92a84af522e47135879ea5b9606e62add46795789a29740573ab487d16451d88a1adc5c99e509a2f332d2fba88396f0f49f7a0693f313696c4da25e3f2ae93dcc7a644591c4b93468a17e3b9c66b0e37996e97a5c3cd2fbadcd6a514b5191ce964a29c4d13287128457ad52a99) (k 8 18 0xe32aab0c0d570bf31dc2619af653dc1d64dd5f9d98930e0650d4440d3b286ea7bd145ad3b54ea2daade85d5d4b838fb42d0355e5e0b533e6e30e0e6bd449b97583a5f4552cf779830ea2a2a970731ccf4bc839d6d72aaa5bdd972b21e55daeaa87112eb9a645572a67e242d4b22a2b5625323acf235e8a2ad346bdd46bd5d9656d0b52c40c7755ccb286ea675453686594375152d89c77a534712653a55ca1cc9ef2b058947034ecaf6197e6399e71c3c30e766595ed713b55838d758d0f40d4f29ad8d565f27)))
(br 184 (br 180 (k 6 11 0x17458d81a6aeab9117759c2c11645cb2a489c2990a1b2b03451755c84493a469021cbac3e902e1608b935cb258c4ab8468d15331f) (k 8 16 0xb51ae7d0b2274ca4a8eae1196912daa286d5b4629424796e32d147d154ba48d0346c5d68a818558dbac8db0d821ae8d9d67d0612d55e344b575d153258d1b1825098b455343a92a993ce243694b31cc36442a3572aa365ab6c8fa2e83afd8251d4b4ad1b646ea2c68d9b4af2744fad4754c97758d4f284afa683ee9ebbada6bd5c136ae5096d51d5e134a18f83531517b2d1447de7631775b6aea2ac62c6470310f6094f5160e95d4430cb17599e6056547daf1bc49575451b1ae30e1e998c35950b8d8b731cd78fa8c2169dd5c57a2ef36096e8d85d274af4ee9a47d034ec6a2656a4eceadb20651d51ab83ccb74ce9ea3a7d6542e3e27d6542e2ebfdc85bd456346cb38f30d65655d638f96e57d518ddd4d2aeaa8e7446cda46d3a42d0746d6a46d073aa6752b9)) (br 168 (k 7 13 0x28e87d5caf4ecabad6c117e52d6753e1e6baab070baea4e151532cb0204b13873a4cea55235c0d68a9930f1220f8920e1aa654d2aac15c89da4ccb7ccacb08e1604c3157321ae95c1c51bcc1968a99c494b2c435d0f6d946a5bccc15c82e5456b93b95c1df3230d74ca763c9f23ac4cceeb1b5d3b5c961625b96643aaaab9276792c2b3a5693be7020cfd4aa44af52b9182595525cda5c31b) (br 124 (k 6 9 0x1478da5e839814de9b2723e65b5c50e5e65d1483a8627665b5c65b0e56196a2b5d4f978879ee4dcee3761) (br 60 (k 0 0 0x0) (br 180 (br 147 (k 7 14 0x10728c2349554adccb0b78d8f7478813854656d5540e5e35d5583870a84d16592443cd75560e555039786ba8f756946d8d9965d2ea46ca341cb744ec42444e95f576585ad5465d6e5e16ecb2e4a3b3c2253ab1a6ed78d95524463c3cd783a64515634f8ab2651738470a2e9faa85c9c35746d2fa3871d5caacbe1ec107da0e57d557fabb722deafc094241e062da5965a6e32ecf4d) (k 8 16 0x165206ab94759533b1b843066dabee62a4992e537818c12a499b2d1461aa6b1a66d712f1866dc3c28e1e3a976cf21e48c1dc21895dd531b669abdb44ddb6a5aef730d2b9d8c5498a5ce056516e4cb2dae43cd7126699969521e6b92665a8c6bb6dd71b14b57aee7091b15ee1b189536d4b75907a28a19eeafc08c162470a8b75b29775b434cc1a592a6dbad63ab84cb854317152d89824c84915268974aa8ab5f87d235b651b044e96ad4ada41e8a9975899488f32454743c6397e51bac2fdd7635c85dd8b58e3654e1e9fa8b756c444b22c0a7e1549daa8a926442c17096d51441cbf3de7e87a8b750894cec4c88bf5ce25af1f)) (k 8 16 0x19649b3b636f4d492a3aa9aaab849116a48a9b6d2069fa9aaa922eb53c1a66395eaa8d4a318e9533cbf7088b24dae206b128cbf7585f9627bc5d230b133c996b9d633dc31b2364991b24dc250858c6d4543cf757adc53ca170947a2963514936bcbf52384eb2ce5f9ee95a4642e3697ea772a91458b85965e44d16468d99d605651a4a2a4ccb6b8589466dc6c63c8c589b7177592f46d3f2474561834834e95d6a7e5453e8eb2ea56d1233cd47578af8ba566bd153389)))))))
(br 74
(k 0 0 0x0)
(br 168
(br 162 (k 8 14 0x7cd347b97ecb50c2af5b4cd6ba69650f22dcb21ed3483be61e5342c4c5a6b2dae85835f12dcd5c6169a65db54fa38aba07474eeab270aba0e818d72d597475c4a39e7530bae16ae646b6b184ce96c2b8d371220f712c49928f8907db8d34266e2a39a9c487ba6ee5725d483e24c2b234d26e6a5815c589b98e6d35895bf22f331253589c8a6eb5b2eb22165d5599d90a2feaf0716a68b2df32b058e4712163755c6f21c4b51f4b15c8bca8c59146a92e7061630732df216a52a64591e6a1ae4f96d82bcdb30ce3609e70f4dc264b565b5e2723) (k 8 16 0x412a4552e4322b94c95238902104b9c0871ac8ccaf2e11c25dc9f42d336d25649d13a1a7e4ae6f5942959604e1304c0ad4cb850a124d724284c9f238972b5ac8fa750a15c87d264795e4421e72b4fd37ac9434dc995a74a0f21aae56956499b8a9491a662a56a3850a17270964645611c5f2708874ac5286276b95b66e2973756c3e5599dc3c9da26b3a6ed72dabcd1e4e162413456d12662942b924ec0e245c8c32c581dcada6174359958c342cb116d60772c2b23791275cb038991dd47094ac4ad27c9722e67618ae1604b92964e2e64765))
(br 170
(br 162 (k 8 16 0x303695c4ba895e4711f47912f8f95e81b2a0af349c23ecbd2b0691f65f89b089dcbd334adf25d561acaa42b32fba892388b4ae2891e46d1c56e1b47d5c582b91a25ca4412745eea60e84f924e9bb028be26d238857a644cadca3132c48e2cb132368e2f3ac9432b2d29f35f2872b4cec21832b4cc2bd3260c7ee2b524e268d240897a0e5d449a21a4b90692e973593e571508812256a1426896b59388a12048968499a57716082bd03c4ad27ccbd5945d3b4cec2450af35250e1c34869284b51e533896c6b24bcb726ef33221f491aca66d2564792bee211f28581c4981d8d64e22bca14ec89d5c9db023e53b5c6ae50cac2b33b979795c6aec0c5c654f95c67650ad2c0ccec2a5) (k 8 16 0x5953b2d2b8aca818c0b2ad2be5619dc6c5c8faca854aca69a16a1c4c69b5c81d3c58d1332caae1b49875bd4b6c44e9421a96a2854b69386c244c818a1e3d85b9a770faccbca58f9b0897d2d0f19632d0763f32c0b633faccac2ca8194228597132aeb29971b0c1899af17b48c099681da6c22d42ae95f3331425bf0224455986a12e45c956ea32d8f4ec9da0665ec434973815a9470bf31cc15a85ab05072a947bac0c2a932cb16ba392f5aede9b90b4be67572de32e669fe0412d96d216acb4ec3ab92c28c58120631f2f4deaec0aca65da6f327))
(br 172
(br 162 (br 143 (k 8 14 0xb2a1142a52d491344839656365ea91e621773a18f761d65655a197865c2d27bc9c45c9422a4912850a5d3522489a25ec72bd22348f76c4fa41c9bd5d430bf32cd13590b386e64bec50a362a9116d8a946a49cb9d0d6a16238b845b9c238d0d2732a644ac97a577320e638b797d1d522dcb35085b895ea5e77325e245e74712b8388d519965ba5d8a0bf838cf7996ea920e5b88b245e6b90e25c8792e4914af52c52a8cb21f43256f35add48ba5665a6e1a7374ade6a196351c699c6f335c1af73d494271cae5f89) (k 8 14 0xa1d953b0bb51eae6997b6255f50cd3578a6aed475b8b7624c4b4d5f6b93f10aa6aeab0b84b0953b9e2458575b2b1b4357e1e50d791dd6159c899a6af163b2a1ea10d7488d7d79a73b10fb3d5e2f2f1032c63c9ee9fa665e55d734dd4b0ab6399e195766bbdc40ec240f13bd15212c7f6290b754fe0e26ea5dd4a1a16f71626899e61b4d3f7985f99e2d1ef7f1ecb18d77b9a79118a85a86709a79b4fcc493244cc3859c3371c2bda874b65cac87a8e15b95a8e6bd359626e95dd4a334eae2967ba7f2b43c5d676a6b5e0e1ae87d9e5e117578b5156eac3c3e8727)) (br 147 (k 7 13 0x2c695963b4b02b51225b9527cad285256b4b9264732c0b145c8e22dccb084d248865caca3b4743206abb034f1964ae76c0d6c6596e83db42dd89a3de50a2a4712dc9132c65ad4b92a86bc1cb71865889a9112b58cd783a5e2162865cad4f28ed1d0c9db0281d6d793add49798a5b83e9228565897d5c83a5f0313a6392250891284eacb20612271104a15e596b5206284751e596c5bab0385) (k 8 17 0x1074fcbaa064dd6156c5babea1ad485614abadea3a6ea1ab7758786bc3d3f55e2f2f035d6e85a86b5214c509187dd65f3b0a3d5d3b28503aeb9228f021e681d75c9664aa19e19e7128459aeb2cab9479fbcc52ce232a8dc914626d0b65e6465e056a4298128c40d0732ce25c9435d0e138a158a52d7b58c3ae7ec9af687ac7032163373f3dc9da3d5c85a0e42e06b98b565d744fd7b43d632d60651eafc92b781c28b9b02819434b30251d0b81d747ba0685d5c6053bc1a164ee8f3f43eeb2b)))
(br 176 (br 162 (k 8 17 0x3494a589332f24689a07334aca120e87abe9195e81e849792f8b9733064765061a972b2bd23838899aea5cac83c8d960f5a9694509966e4a158aeb9515f9d997a15365e1832655f536272f45d6ef92e6ab963818fb40d5d4c9f22ae819964c9f32f5c54d1ef47958c2a9a348875355f7c86babcc14ccbd438994d1a63ecbb87a572f9f860d8dab8d7266cb2f8b8579c26bcbcb11af13085297222e962990c732cd330e5e6d917899a42bcd335c688f65e34d1735e268908732d9557c9997a8683be423d0b97913609964c9f2264cb58cfe47890c4963a9264699764cb8c10aa9708fb5b9330f246f997860952e1264f920f239d8536e6918b78788532f0e32df242d332f898b2cbc97cee2f7920644d4b29a43f2ac4dcc2a49987c0c6bb2e5e4be2f69) (k 6 11 0xb7caad4752944e94a97d943160657acaa92864ae7e6965f8932a6055d9d99952d5d97de446c6ba772bc0995274aa3e895ad585596daf911746d81528a14fc54a7eb5ca9a53e58b69)) (br 180 (br 174 (k 7 13 0x9ba9f2f25e51d718fb042bcc197a64514e110f40e2670a9e2d4a5a2b8241979675e54f21e6bae33729ebcd1cb3af29ba9f3f50e360c132c831328ac0d0c2850320d3e661c2bc945b3887a8f67cacbf234d) (br 166 (k 8 18 0x52d0f089a1465296cb450a29ee55cf72c8d3b88eab728ac11aecb89ccca18db3de9e33c65a06b2d1cbb35cb9aae53d95b2c3c0954aba96b719b8899af379fc6c35d475fc314b72a61e79933bf8a942e8f73898ab9575de1e81c4ecea1830626108a1dab4a48b3ec5a1595294c57096f2873f4cd0334c59d3fb9aca2bd3f81c3d17a288ba2665d0c43f06a3d9ec62dc6ba8ecd8fb1b45e9f2f10360e5e99a8636b2f4fcbda7f43b2865a0e9793341d2fa7957b3dfcbcaceb6e6d3e17b54e86bca9f6525e60c0ca1e05578790711397a6f57604a7d94cb6b9571a25fb2d0312f8199963ecb4f50e8f27) (k 8 18 0x8579a0f6514742cf7798109ef895fd439f8f3658f759e0f1f0fa47d52688b70bb0f29665c7d8a1f481244d11088facaa92e4d1184811f46a654355a8a5152e12046296e5496a696e465be50a143b2e44dc942153a1654395add5321af1f6c4cbec91f32c87abfb959582226b19a7732caaf87996ea7431635cf0abdb1f371a74fc4cbc43cd7979438ba160afa7cbe8f27097aa685b427cb72b8a176222f6521fb951c97ad683e5469dc58333))) (br 184 (br 174 (k 6 14 0x22913dca34591846e51a6d284b52249911f95a6e26ea54c847e569bb05138920eab91741e6f793e41d4488eac5236b72668da4695e6572514cecdf125149dc8d1bbc98146df34d) (k 8 24 0x11b52c14a5c9f3a5297855d6368bcdcabaeac0a0687ac6a5cac8d834d4fbac6d2b7caf33b02aa7650e947509f7bb22ccad5720aa5cb15f33328650e560db95a6f5764d755ad0709a2298a891846d2d491aa64f93b8598a791f4a126655d4f95a47b960891ced57284afa6842c9bc889bbaa86b54c883a6f2307bac6f355e6ea9c7c5cd1f6094d22ce379a0e1c28535cb529532304f341c993c817f1721ce1abb04285834d265031eeb1a9a4cc1c81bcd732bc4842cc395a6657a47070d795a46cb2ddf20a5c1ccfb691341e6f2317f9daaf1fbcd145d69614bbc9f2c0a74855d63650e462e54b3e479a0ea19f291cdc51997130b68c6629a723bc9f33b12342de665a86314a526460de6771fa285c8b97cd366765)) (k 6 10 0x20f2748c2bab5ee595b99b933d1721699656ae4de772f09d9331397a6ecb04ff37135fd470dba2a770f978af4bd574ec5ba5e9dc3d479393b5750f1479daee374d))))))))))
private theorem closedC4 : ClosedState 0 238 (0x4001404000000000000000000000000000, 0x1010115511c4109400400000000000000000000000) :=
  (br 152 closedC4_1 (br 146 closedC4_2 closedC4_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x4000801404000000000000000000000000000, 0x1115551c4109400400000000000000000000000) :=
(br 99
(br 95 (k 5 12 0x13b24c4bd174ed635295e5ca4f0315624daebb0e12665e9d9535dd3b55bac27c936095acb) (br 123 (k 6 11 0x2be3e58a5b95f2dd7b9daa2a516e4d676af1465d89957d4d7d96e57d7b2b4b79dae424cbb2ad3591abe97852a046b2b676d713b2e6065ba662dd974f0ab26e46e1) (br 151 (k 7 13 0x24665d153b49c1b4d14d5721726dbc851385521525d345354c93b7cd849ab3256d1fc493fbc93f4ad355c9274d5237cd04759862bea919eb914a99818b934481aa49996856ae6ca65d44276eb2ed52345f21f5321365d9865d277752c6228b69b9045da8d736923e19727384eb2a270a2f450f73bbc8aab853b45f1e27ea51f4b93869b49) (br 81 (k 8 20 0x2e64098656ddc8d43c489c227c992dd722514f9192b9d96e791f61947cad3574ad412293b4acb63e4e248d414eec64112b4ed534b90211eb9619452a55b3d17b58d579da4e95a668f91fd58a546923104b760a1fd70d738545919234ad63af8c325a60a5d739df2491a9a2d29155d2b9d92b2443d9a93b2469d98c4d1c25c9e491e04bb9eeeca089ca7ae191893af76723cb3b3c56abd1f9d9272cee14ec3d9aeb4958d76054f27ae151646272aa95a5d88d48aaf674ae779f09cd9e46b2abea99395252b9d8a5605f29ae447ca9a9aaa615154956a523491264d13050254cb19773bb9857cecd627cab56d2c7d9572de7648c95d04678f68f96f3bb188fcef4a2933b57ef2504408ea61956679c323282aba573b2d881062f93893b43c5c96c4891a68953a5276709c66b75) (k 8 16 0x11e6ba3e9f11e9b2bc7c9c22dccf3873e245024ec912ac9b384d74baa45ca645d43d5c889184712a4aa264ab204a94893b54e8aad0e25492e70902c50cb93917579336b8e34cccb45dc233e9fa3f17758f9504bcce49ada5499d89d9c2a91392a522c0a8aad2829aa72c19e89da6aa6d24a4a2e594e45498a4ed27a5be7224ec9d96ca88b29c9f2712be5da77634dc4ae76386829acf6ea2dccf16f3b57ca2b0270cf49cb0ece6b29eaf8ea4990261932709499aa9a7c92b524f99d84edf268a6b3916e9ad44b1af29dd269657ce14ecf90f9345359c93ba4aa34bba979665494e4f92764ed335bd2ece79)))))
(br 104
(br 143 (k 5 11 0x9da8d2f15651b3cc11c6b725ef33dc4d6769395ebf24e48b2c5f9822fd2f9a93b3ce4eeb) (br 80 (k 5 8 0x3e4492a43a8da469a430d1a568f942d1493ae246a6ab09529116ea5) (br 71 (k 6 12 0x9da4eeb2dccf09daede62bdd667cbc6195e758b92465e5d1d63acf333e5e6b25e79042b0cbb2a52252831a6a49b0caf5ca8c30d9e30de649d3b4d5d6bf16e2e576f7) (br 170 (k 7 14 0xaf22aa4f918675954690eb53e6a939529151424caf14d7ea50692a24ca72a52464e2732714ab74d6761e7274d551758548fe4ca946da29ac525414e64e27327afaa2549812766a111527c8eb2a8d24d5272a5222b68a2dcc35288c348a9265d6a298624ebf2dcc3528d4273274d4a9489695472a3e68a59) (k 8 17 0x33c55bcca5a2e97bac45bdc759e66796e61a0c7b99e33cb73b97e0b1d62dd8630cb73ca5e7be2c619825d9d72b1ee799d713145a4a727c9323485797655cd522cb061a94969529193854abc91296765268a4d461c9dd65a475aa493be6260d3274ec910822a8cb578d22ed2313176eb13b5b95a75a949ab0f16624f93036928b39034c4caf244a53ad521a4a54c8f24d5277c9273ad459ce2f822445ba942964eb1a8ac32f69da6a93bac546d249df31312249d5e2dc912ecf32d25ba4ea8b2e262bcbb75879adceb529878bd78488b7307172718b9396e54a6b3b14a304c3c5bac548f24c9f265c4f3a6b0f9a28cf30d222a489264f9349395c467903618992acc375ae45c9a46bd41244f7b49f3451514d6d2cc9f2b8e56ce59)))))
(br 124
(br 97 (k 8 17 0x5dd3c8f2fc9f191237695e70658d4927f699dafa4aeee9c8b4a934db2835ef34db588b28c5fa269d1c157ab451a9682146d738ccfa9c9c96a362373b35d13518a7a28a12947922cad2145095a42a74ad94e67a8e4e0a3a0a7aa6c9d45645894e56138d7c5897e13e52d8d1b518f215469428bbb22a34f4b12fd1651d3927d5e146a129576c50bb36a8a51a66b71334fd3d2fc62ce5499d8d74ad39938b14f69f35) (k 8 16 0x10e4d95e89a9e9daec9f851b147b20c9326e464d52757c5192328d5ec57d862aacad2bcb10a36cd4b4cd8962a4e264b4439563ddec4bd4f9d947ab851a66a5b2b1497a5a50a2e55d7c57e76a7cd5762a64be66fb2ca57b1f135bb5c2c6af53d3e28cea2bd769ca4ee3276b1abe28aaf6296e2bf2f21cf726b3b5c91b4d55fa78e328cc52dd394ae4e27699aec43a5e99bedaecf051b5d762bc938993b24e0640d9ebf113588bb2adae57850abc972656e1625bb5caf2654f9a8a72dc6ba8c3e89f448f250abc50aed8a26c246be8d2dd5acb))
(br 129
(br 97 (k 8 18 0x6d664594e4810ccad32f505235c963a4a72312a08b2b8ae454d2f5c8d3694e4b1d24b1a9e89ecc4bdfebe8d0b9a0a722a6a0ae5a9224a0a9b693a2a294b39b8b322d2bc9b479c293b5154fa489dd25995049114a4ea244ed45a49e5022e4a12748129f49c48284dab90db692a7494e6a29b02e70b691e64f996759f749978896145895a52d240fa6d525e6526c695ae6820d22a8fa4b485155572854b49a6879aaa95ac7495a6761831ed2ba48b33b664554db419cc9c4dcb4a725cceca7c8cc4d36e216523cc96922502c50b1317524ad3917f3b5c9391729eced225a5492aaa4aa327ca9754f71652555172a4cef022e4b115ebf4beee28258a7a97ae4879e7494e69e25e5fae49eaaa97b045ca75d735) (k 8 16 0x13554489aac9da5e46956c529c4e50f3eb023489f45c4faad8ae31566294e2acc571ae4f73cc579f6545d65462645d2f4d44fa5ea907bae6e21c902592d269165b891a794e58abb1529d972578548a952bcc4ed4a45a1c4cd522a65eb2936a09779aa4e1367d6bd3515293a6b55a9a7c49e6aa6aa69daadd62265cd7c933cc2b55649ced357bafc9a827e82a6d7ca0a6af354c315e6aacbe4e25f2748ec6524b888aa4abe8a2a32f49c8d5053513a4ca6af3315d62d244ac32f54d412ae26cb2a29a946314a898aafa28873dcafaa262d157218ab92bc5ccd67613254abc9cb1415f417baa697ae44e54a5cafe4ecf))
(br 139 (k 7 16 0x152eb46e96b716e559d62dd5f1316f2f16eb1096e25522a48b5b9654b5494aebe4fd1b48e6abb0b154871aa4d244b329a82a4b99fa8e95a7627d2ba2aaf132c6e227c9ad2cb19cb140abb9ac74b54c5bcbc5b98a70c4dd658896c4d2f71b045b9565d96338e5ecf13f2bc9f7995644d769da5667aaebf) (br 84 (br 149 (k 6 14 0x14748e5aaba7627e87a5f992934b5c95a58b5c4ecab6b93ebb29c6ba769389b2ac7b4f52f5c9454ed76cf06ba1692226f351e5a26aa0ea5499dafc5d97ec1) (br 159 (k 7 15 0xab27689a36758c55595a156c557962d714a4f956e329c4b54179a6aa3abe44ceb97a7624c89a66ab6baec5251f4ec722ec9e3ae82b70a0a76b725e9daeca72add6176ab719eec10ab2dd534ed2f759767b855977ab23e96a767343de6bf) (br 169 (k 6 12 0x17eeb38450aaea8c9d4f0f3b4cec9e8b92b5464d9567da46679622ad233ed8215eeb4ecd720c8b2769b0d71f50a8fa8cab33d7f49) (br 179 (k 6 12 0x504234f39dda457ae649a3f8927657e9699a4619e6baff3349d2dc18bb2c4b752cc1b3c5452dc1afc721d6a7cbd6b17660c8d4dcc9274b6823aeaf49) (k 8 18 0x8793756d2f35ed2ceabc70ad2a10e153cebb097227c8ddc94755561a0ad3572d31f133d487722ed33b09d1ca82ab89e2acee1dc9f5b94145962157a322d7651c8125e43a7a7b9dc7ba7a51a2c91a7a999c65597651a7d9e25eeb0ee45b8cf760847d3e27bac4fa8af34ec75a2d7f4914f4eceb629625b8a3679553dd825f8b127699a4675b047b946cf2669d916bfa4e3c2e4ab79946999c67595a25ea0b5d6e588d1916d75d94b22d335f941608e12e43e8f45f88a1a4911e89ad289412a3493a9e75a766b852664eed21c2af286a21e6b72bcb110e55aed5713b4bdd67ba665153b79afca3abe97a4638e76c1a4dec679825fabe4b69aa08c1ccd419d93317ee12674f1269e97eeb2ea2c57babcee6b71))))) (br 149 (k 8 16 0x5cd574b53b5c9235053b9c870a8b39276b922dc44ed5f4daa25dd453f85f95f6599f4d305411d73b93845972a31f6c170d24a49c2938c338567314d765927385429dcd4b897196a761d72d4ee8225b4148d3b4d6724492723475a8a7f38692304cf4c9642843acb32d4ed7232d2d4ed359c85cdc535c4832e6aa0a9b273aca0a476325f454ee926313a5095535c60976b1a846548b75a769da49453845396291276c11229d9c8c14c8afa8f2d19f3b156539767599ea15c9b42eebe49d5f4ee7e3fa1e678a33ccab09128d625392e56b2cc530460bac4b9492e546c32eccf4f9dc4b93a30cd73acbb33c5295abf1ee759f6c1a493281) (k 8 19 0x38cc34e4615c22e4991a5516f2c4972e1b8a82264b9a8889ae46962838dc262d8e734719623a96505c75f0bf44a721b572f3172545692c865976b7312e112242b16e22249940d341b5722caa0a8a2c765afe142be4f99b4965a88b9aca6db0cbc302e115e50a3f4f1465fbad275c9412c5712c84cec2b93485fae4f255c2fcfa5cd446b9d6c487b714c85cbac79a6727162a5d3e720c37d98579c9ce30bf5c932264b960582ebb4cd44cacac49571b57216b97a265f902bae64244b9b2aa385b491f224b9a086d58d4fb08616e63aeaeb2c4d752fd3db8a721965f982eb1e675c9d4f9ad4c70a4e55e823ccb5a6653d165e38c708fea8a5eeba387d9e7270af25d42589834f14260b84a699521d4d2ad3a21c9d60bae6b49))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,true),(142,false),(147,false),(137,false),(157,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,true),(156,false),(164,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,true),(156,false),(164,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,false),(138,false),(140,false),(144,false),(134,false),(152,false),(146,true),(131,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1.result

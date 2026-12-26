import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1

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
private theorem closedC1_1 : ClosedState 0 238 (0x8011005000000000000000000000000000, 0x141c4008000000000000000000000000000) :=
(br 142
(br 119 (k 5 9 0x14316eabc4d230bd2dcbf5991668c6c2de269a8b7344bf8d91ba6a6c52858c6c9ca53135b93ebb) (br 121 (k 8 17 0x2f28bacc3aa6acb046eaecd21cb12ab2126698d2d6e484aad2cf7b696361e4e594f79acdc52d6eb6a4e9a89ad649ab34f798d3c344adaa971c2ada333595c6ca4fe9a9ca6a214a8a66a56d4ac99b6519ab3cd6634319e30ecf59cbb4ed0e3449aad5332659a2d562162cb7bc7ca7845adcb111e4bad59626d4f5e4b55e898add5e53ccd2d5662d5762dc991d48d12956d1f5ba95a208952962479764d942b725caf61c4cb19ee3346697a56a142cd325d97a568949c8d46695a50a4e45b285e9774f30eea2a95e688ad17a449426695a85116aa2a2b4a666b3d) (k 8 15 0x1331322699a468b845d7d71175215169945d6f43099a26b723d4a5d5320a54cb0d0a9ace43ad344ce264dcbc266464993397955132854d56e2849b29cb161b2c6688529d9534457ad54b4cd962665ab2d7628652e6e9da66cb618bf2ca5a66b371654d663438db3c3a94a5aa6a117a1a9ac72fcb55686896a3eb3d23136c344d9627b432fd1327e5893ecb33e5f032729a93d53c4999e99cdd1f65a462fcb732d4f8d899ce51b099ca463264b55b8ea9db2e26f7)))
(br 154
(br 121 (k 8 15 0xb7264abbec689762856e26453b3cb32ecc52dd5e15e5bb3cbb3450f310cf2ccbb346629126216e2a4922ecc57650cb76896aa50933dc97598b54f849becb557899a7d962bcb32d533678af2953247d3d29e4395e7f19698e1d6ecd16632d5e2d5036798755d773b1325b96a2dd8a539522dca72655e344b54cd9f270cd4ee7a2b3373354952d210fe4cac281cf64e565674f54b0ea6694b2198a663354b4841fd7f4c98a50a9b3d9493b4c636c3) (k 8 16 0x24efb48cc340c819ee6b9f65dcbc988b32d59e2fcb52cd324c473a79622962ce76cf51cb127d2f53d23578b52bc85a76b11325395e9f6684cc8c931632f26653933575664c89958b3dae284cd2d4b1206858b16bcac4c89238a732948d86cb23e67897d0dae5784cb5cef9193d50d1f296660b598a6ecd47ca585a4e24699b5d3931d86b716226cfb4caee479965ba5e32cef19e97a467791a5b94ad15ac1667b32d436794afb9889899acf262fb6189bb3cf73be771b))
(br 144
(br 158 (k 6 9 0x53ced091a159acaadb8529a3bc95ca8ca254d2b6dd45354fca99a98d544291e5e8a71316bb0d6ec5) (k 8 22 0x4e4ad2f4d697a64561529ee15aa51d55fa56541c60e5b88d65b14ac9294ae266b9819887996b53d4a1699e16af33ad6424eb595b08cad84e21315ea14564eb61ce898af4a56b5295686babb29715ad4bd610f72dcefc6d6673551294e54a628accdd292b339656ab85129c2b2a25e94a14b09247125298ab42d4c39fa539d2b339aadf4a38b59894e6b94761b46b5947a790b51d2f0fb97a9ea3cc4c22b33fbc8be8d730e474354d5515389a9e98ab339273471e66598b3b20ea3cbebb75056a94afd2b0aca93b1e75353cacce6ea32d8a0555e94aad27e98dd4314b75297abeab339aadb52712b669ae6184297a56cc498ed5855b6ea14256cc4d730ccd114569d6aa33cf72164da4efb19656cac6195256caf4a64f073bd6a216a3b0cbd1ee77add8b4d0c752b0a5a96e8da5e42a9aed))
(br 148
(br 158 (k 6 12 0xf34bd495c46c4cd5b60e262b749d6d79a72a68f34e52b6516556a721879542a9b8525e79969a6a735514d4e4bda7842a9aa3a7250bccd7619394beba4e5952725edb5f6c5) (k 8 18 0x3ca64ad4e4b516b4914b850e233672c509989a9e9d9ae126b5902a3ceca7a76c3273130ead73e85be249d9aead1320b1b5ced2f52712ce9f41bcb74bd32ce9a72a4dc5d98f1358c4bd8e5dcec3ee2658b0c5b93256b5d4a31ab4a14529622897e49ab4c89a29918989a9e9d8ea52ce59a25e296367996ee2a64d2949545a5ceb8a851ae7dab663552725ab2a2970a6285a9424a94aad0955eafa7105a5eafa254cd52a642dd7a1ee9b544c52dd4a63efb39aadb416a52bcd5a4c5324c4e20fb344491954aad2647183931ab889a94cd4ee722269dce46b937a78939d952a514952e54c4a769ca936d0d19ba66a4a72cd292a8cc6ab650852d56531487988bf52c3fac586645492936d58c56aaa2a96a6291b31668f341cef16297bee4e6bd349c96a4ec5bb5d1330eaa2b4712170a4e52faea9aed))
(br 64
(k 0 0 0x0)
(br 158 (k 7 14 0x2f50b591957129e93d1d53534a7dd44aeb297a9b551599187de1caf93d9489a4ea7b143155193a9a95db41a27dd452797aae5b527799232dc918fb9792f53d232adf45bd3465ba8f32ea81d1d3b16e79997235346c523a1a9a274af9cacf2724693a56ca57ca925eb716f513bca89de95aa9231e6a753d3330d8b31) (br 164 (k 7 15 0xbab356d1de2dd0b3bd0a2f4b72a87d274a15a86197a4e9e4a162cc46b5c553676b684997ebe86aacdd59d0b75ae3695d34a6ce45bda25aab6635502b491669ee2457ec8af34d98a4eaca476511748e76a7ada32d654e42dc8d4e54a490791d49135d4a5a91aad0b732d8ab296b4d98d74aa8faed) (br 166 (k 7 17 0x4ae9e9d8b55964ecd1915aaeaaad649592b8ba4eb2aab6d10b545c53bd26b58cb2b6b2a396716e3b95b1716f2f1665e95b2b428bd2b45b97a56a144a2976b17b5951cb71a94f10a5e93a66becaa2b4b596f1b4beaa22e22b348dbdcbf19a5fc9d55b285ba6c65abc2b532cd16ec35a8f70cd5b97a61c6d274bcbf4ad8b31) (br 118 (k 4 6 0x46cec7daca91b5cc32cb27) (br 147 (k 0 0 0x0) (br 178 (k 6 9 0x2b654e87234ec2959579a76af8a7dfcabe5647311434e4b3b2a7bbce63172362d73b57cb5d1c9dc6e6355) (br 182 (k 5 8 0x7d9ae9da94c50992dd4a8598b31056ac2a5654c598c5cb5b3abaa56aba3619f2b57d1b5f67355) (k 8 18 0x1434ec4e95e2ddef39246c8b52b0a2e978349423c91ab70d230a641dc8d3c88d48932ad14bafa86778cb3ceb214b433bf8a26d0b3bf5a752b23bd0b37a4616f59528d662585174bc0f2b72b49952cc4cb7505d97a61a95e642cb74fe5e65e5448d1752e1489a9e3be762942b6869ba73a52a662b51712f626a7a7614e59986f314353e46afa1697adcafa169db2e62c5058c4cc353d3b528d1ac983344cf274bf30cbb2f44c952b50f32dc7dca91a54a94baa72c598d448da667151b4cc2cddea8eb6760faa1ceebe2865b9df1f28677caeb2314b714b519791b4ac2d50b4990b3794a2a29317a6f2955214b51d286fcb98a5bcbc5ae5e5bd7c2a5a137862ce4f32b51b4991b6547d2a54b3b19e499867996e42cb797a7277d64abab2898fb97d1e6355)))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x2011005000000000000000000000000000, 0x1c1c4008000000000000000000000000000) :=
(br 154
(k 8 17 0x1e65dc6d234ac9f8cb3cc419225d9e71b26e9f9df2948d2b9885acc52b4b523ac9212672b48e9e4c4914acf3a2a6ca38f734c5ab3de619ef339a561e6b34bcbf31d23270752ad4f49e5e4c96e2dd2f3dde63dd278da9477a3e5f8cf63a067d8b1264cf40cfb31e5e7b855afcc73dd962accf32cbb51e360a55da8f31176aaa8f4319f1f4dd6e09f7baccbb091599322cd6acf24e96a36a1a422d4d15063eb779b344dd3f4859e51ccf58e36918f35fd473ee4e066946a5c9d2d1471b79aaaa3cdcbb5b98ec3)
(br 150
(br 82 (k 8 17 0xbd2c4b731ccd09f13ec72428f8396ec30c31fcf7839df2b16e2492b9d9795059a12e47c1c47c5d1b2dd8646e63751074beb250529a293b5148fde59948495d65915243dde6a1cc6ea20e71a365bb0c334c323e0e77a5efbc4974599567799a0834c49b66bccf73bd6e23d8663a6427f074dd43639f6799ee1e56e558fb5985b9ee63de529486ee166911e6b225290b1cb32ee7609983a5ec73de4e176f346e62ad) (k 8 16 0x5d4274ad14779a36a1a5487196eb31093204ed4c5594dd5448e6365615452625e531ac89f3cccf2ecab03cab4812256e67996ca11268ab4262bf2ad32589d6aaa289f33c56a652acd0bd8395a799079796756c3a9db373eeca12b4ca2e7da92f34bd47a2c9c5d9325899a5e8a18176b12e86b49a2e258513266f645eacb7505d58e74ca196a12f4aa56d434dd31292aca6375614ea2b29899e639d4b70b7a68e2ba956aac3))
(br 148 (br 166 (k 6 9 0x16b2dc55cfc628efbead661cc42fcb75f5874f13161d145b5a226707099dad6b2bc888519eb5554c598931a2b34525315ade6292f30c579cdc66a8b8d5b95b2cb31524fb5aec63355b27) (k 8 18 0x195694c5063ab5898985a97a4cc4cd218e5ec4cfa151399eead0fbc493219c9350d5b3b08dcef123dcb756933630a12155a4c9a34f529714ec5896e498793454aad10b9d0a52b5a2d4b23890ea52a659a33ac4c1cbf286c733d863cc14aad1c4851ef9da8cbcceb8a56c6e63551896741e4956687952ab47115a4cf3b3130eab7d07d1a6aa1215060f1352a868de142972ad2b0a628988e261c6d5d0511e4992955a38b3b51486ab6d1133dccf7994983aae53d6328299a971320e5f98e67b0d3b23679cc6ab6549c295e63cd3ec6a566a5a15c56918693d2497a87311ee4f8a979a579d4283ce26939879d3894913ea124e66a925d1f68ba92490f389986939c71219ef332d2f5549f13ea11e6c692a95aaa4f9c479a5ea1cc53345)) (br 160 (k 7 12 0x1e644e5e8fcfc5ba6e295ef1b237332663ce2e91a3f5d3b491851d848532c52a56aaa8e46a665e4bd6e2dc5bbdc97b3de7451deaf9ee3ce6e315459389149cc32de2e5aced95d3429575516aa769751f6da56830d4b551d4938934d0cd53eaaa6b3a852266694aad14a5d4485348396e5d5a8c542b0c5358642a74a6c9cad2c820f636352f3cf3a59d6d19697a8f4fbad1414b75898496199b552b6f321) (br 162 (k 7 17 0x16357cbb5554783907a682c35f83a46bb5568630d9608f5d9c6659a70727caaadcf733de73f0cf8399633cf779cad3b1433ed2b52b3a2c6d7c1d2b3ec5aa2f3f66cbc20efb79a572724e2444ca9b4755451aec4ccae5e30d1319f2b48d9645c9148d2ba18c32ecb31c68f24e90a2ea7adc599264c9965bbdc2ce4e95b3de731) (br 164 (k 5 7 0x47c95d54ed07bc6d2baaa145d0c38daba99a565964f4d) (br 166 (k 7 13 0x9fa8ea1c1cfb20ea79daa3cacb0a9e9f963a19f6554fb9796b51e56cd20ea5a8ea1a56554b566d64555955d495b167f6d2db3b20e95c9c3a97e5a8b72d58a4ac309323ead48d96b655544e96a4fb159a31c768c590bdc2ee36ef4dc5ac9c32c9f2fdee679df2b4d88bd955516eb51555bb15865952b5552331) (k 8 14 0x9b30d2717661a9e294b5998ad32cf39d84e96acd97d745a93f45d2349d1bb2852eead296a62cbc27ed2a94c597d84658e2b085a8f73ed4b7f569224bd1715b21b1d0c7b91747cf75284fc5cf74cccfb291f62bcebb3102dcbf24a24b1b084a98aa7a173a3897d1d4b12955a214ad53cfb20e65ccd2b8989fa86a5d656b51ca397f2b618a58b731e2695a432f2429793f4ce576122633e3ef317625ea5334c35b8b75f8cb3bcbf2ddee2dd9f1b98d5448cc7a1a369789dcbcf316e76ad71b19a31d4b1f15a7b8ef3df2a79caeaa25e659e71348ebb51))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 0 238 (0x811005000000000000000000000000000, 0x1e1c4008000000000000000000000000000) :=
(br 146
(br 147
(k 8 16 0x7d9c689a3695b0ca5b3c2de967da56f31322b56e4383f95e9b4ad4b79876acea59f59524469d1443b459f532c22dc5b986f3242cfa0a7b6b0d15e7024894a4e49ca45bd296a7652569ba8a30d6b3b4a52b4b71f6a5a7c5bbce835f1a2c0a8a0d1959aec312b4cd867da7cf3b586396acf27c720c3c08f3a2dacba121b5a8ac354c87236cf162539a25496a62bcd02186d721c26e0651a967da7ca2bccadbe899b0d1b18e56bedda3ccd727c71ab46b93e695156f4d25ab293d3dcb1c78f33ec33d7ec3b585895e68942c346c6395256bedda30cd131d4b3b0a5b4d3b26cfb33dae5693e294b533cad345e72f)
(br 137
(k 8 19 0x699deaf2841757ea92468bb1cad2d44ada65195e779c64d8548ee7b21ca35d95a639a25aa94569a20bb62abcd72d4d152bcced15e2a5765a97e2fd367788713965c8d1769ac46396a658c72fdde28cf32fd8a9317e918cda066b9bd732069748cbf629574fc95a8f1baf8bb306d3abf474a495c5c57abea7c8da6c31ab5ce7e506428da6651d650aa629a661c99675df414a533c08b52a44e936c525290e647b13a68952d328294a67812664fd21799065de54d228eaaa0c25251a72d3195414c90a5894262b5c5098a5aaec51d5f32a82f3a28f3176619c6639de69c5c6b91f854cc4491e63aa54ab7)
(br 157
(k 7 15 0x5f98e5da04619bc61bb523176a5162768cb2fcbb6b90e2c522604af1cd4515e7d21c5e68aaaabaa6a471229a8124d233b5362ecb12d54152aa432cbb6ba3619e6f2d2a493a8148c5d9d56519eed2d6b29da52d043890e7b17667cad375f03cccb28d52d74f8a29ee2eeae95a829f57851b5caf2ec3da9ea0b1d4a236c1a8d3d206bf61b1458856a9576918bb33e36ef)
(br 107
(br 167 (k 5 8 0x40cf317663986d314a48f12b7206919a6c5246a59e6819ef5f196638d36194799976a5a077b) (br 187 (k 6 11 0x14548d29555531765fd1c81d34659765f9877b19e33d766397e61d7c549464397e5d854a8c6723d4a2fd86c529697a46619765ed9760e66b7) (br 192 (k 6 10 0x29b3f5251f51d234a491ccc3155fbc882a4d04ba91748da651d23bd93651d23af9234cd6e2958b45) (br 197 (k 7 11 0x57cd331cc331494a424bd97626c2a094b504fb9517b5493a4c9a496aaab2850b14b726e7294a82a51a629672a0a44af8e22c4a531c8f2bcbb69897a2ec72c4cf21c52aed522466510a3c9425894ad31ed415b8a11f455d3ea91023caba94a958b45) (br 202 (k 6 10 0x14d1537b2824da4638d7c589864ca4652b4c4f9865052952b144e97e4c98a34d234ccaa525414a54ab71221dab1485524c8991c4911229487aa93290a0fd29528a910294a958b45) (br 207 (k 6 11 0xa92be30da6629f419ca3629524ccd35b936a50c3295a654a442febe2c49117e58a642c4ba65214a569852a82f32bf234cd6e5e5214a54157c872955216ea11f4a92ba94a958b45) (k 8 19 0x5255569ac4a0aa4c5043e0cf345d296296e4fcaf4bda62f33f51d294e541526be57549bda940835f529a40ee2cac49d285a6526f65494a91050a65a60392ea9ad35896e2455251ced1a65b97494a82b0aa46a2dca91e9490992dd52588949a0c34c976d32dc1427d265a64096eb12f294ac2a0aa48a04db4d627d2443b6d218aa4aa1392e9dab70995b85d69936b116291005e2922a9328a9429895ecb0a935f1875d4a54a16ea113ea907e584815e6ba94a958b45152bd86597eb130c48a65a63498a5b8c52a49b2aabca92b2e44a4b1b2952ecc578a4aaad35898a5483ca724e902c52a54a264bb242a52c2b4aa4d21624e94ad31c5692a5221f42c5a64d96e992448516ea504cb3ad324557bcabe626c21a77db4aa4484792054a94b168ba9)))))))
(br 97 (k 8 16 0xd35f123afd14a2e2429a0648eb6554909f752348a12449ea64d1a28a323d4ad3145245426893a711212fd673e93d484bf2434da28a352b1418a8ba6ef338d234ce8a28d4ab70a2a4c6f2952369837a46d33891748f1248d45af9214cca34f4bf62845de6a9cfca9ccd2346d6f9504853da2abca2b3d3f23da6516be176d357cd1274e228b2128aa34f58a1699eacf45104692956f8b2829190348d3317e90d15a6484a2a8cbf629454dd3348d1b5be045f89eabc9e90e9f23cbf62945af93346cbf5bddc32b7b57e4228a81ab6bdb4d5f2beb7588d32dcc557e7b4f) (k 8 16 0xcb33cc714a6391b52d9ed326cc4adc4fb143dd2f79a968ddec91bbc2e8996989fbd8a11ed415b8b77796a1123ea7cb528450add8a18e5b9de71c5c699c65896a5d8b768bcc7b9632918e5aa654a0fb448ee53906bb2d4d114b4fde67194b4dd4f55e4620cf3a9891aecb532ccf34df6af438ed655410a9164c72eb2ad33bc5d9a258a952233c933b4c52d410ea750576959a663a9537450f6389365392259d55698b7628a3b8d1bbd9de1421e4595886ad31c450954509624ca82b73bcb507d2d4a14f96ec51765395e7b9625a9a26392b2ec8b2c4c7345a6224a720d67314a15b9dea505d535a6778b152a44769266296a34cc752a6e8b63))))))
(br 144
(br 147 (k 6 11 0x19ac30de408c3b596eb516a7510e4697a9796ec514d33dae4fc578f29fb8c5ad6aa0bdd297995b34cf79c95b95d146692ab08b748d8a53e8b3d) (br 137 (k 8 16 0x1334a5375e54a66ab3a51392b54b856542f67238b149c8e2428b9cfd37506f230cbd273175ac4fe86c4bcf3a2b3394dd2bb0d14778a3b0aa556672a096b564a3d8541287796168b7532aba98a50529624619c4a0dd494a83395868b6d17a5889c95b4115ab54cd6e54d474982f4c5a0a5775674afaf6a9d84a0ab2a9ce5864a4a9ab2a0db55f2a74379d545e96215ab748cb1a78baa725eb1485618ada0a673d) (br 107 (k 8 19 0x24943b08a7d85919c95aa525e5859d99a52a0818542aca9672c525ea087999f33267875e4ceb0d41ac99d52d41ca94157cca9f6bca8359c086290a56af3413eca3b0eee50ccf57d7b6569f55052dd4adaadb44a8b6a82ac9245d16ead5299daacb4284892a4ad336aa2dcc34289351d59334b76285bb16db4d14d2154fca8c566adb3d1965792a6683391e51a4695a06c52bc8ba56918f651aeccd2154a5f9e6194cd2bcbf67869c5c62a47415b82e8facab145521425b6ea7a52a561869c5c5b94a2ab0d6345) (br 102 (k 8 18 0x14d4f52d147a694b5505bd35b56292a234b7aea5a528ef13ec55a95f6b5292c34d3beab632aa9ea5a3157d1e6b7a6e54205232953646963a18fb31c8d2958a77e2ca6a7a9692b55eaa3ecefa7ddc3169a626bb812528b955695956153d3169b6d155bc8b15b6c35918e4ad23136388ff0309b5ddbc67a8cb7a574b25653ade4bd8cc7458c711a628e277d8cce2fc33d476325cc755c6798e67c384a94ac52dcef5785b97661a2ef32fcef31cfb9fa5b45) (br 97 (k 8 18 0x18569672a52d453d0ab09539cabe4e682a3d54aadf429ea59ca8250547aadd4818628ab85655752675553c1918a2a8b70231589695953e8b534d345554b2d0d33d05d204a7a729d2f58a2de94d355d5a975175395854b6d18aba8ba94f9ca843caf45cec2baa72a5272b1676aab68bd296ba14258d54b72965b592722564fa069f976c52dd43db9394ad552a6a0a4779286e324695e345358a5bd1c95adaaaca458cf4962c2a6aec5ba7d554e4af9a747a78a6a52cab14bd2c4bcad73b45) (k 8 17 0x23d794e4c52c42eac29c844d0ca97988729da6bb3bc62539698891dca1a9c8f799deb71f65d8bb819a6c728e5a98a5b896b4d4a9194dc49de256c2e254d7454f6744f94ac51963da82b714153e8eaa95555d3f948711f6f2cea7ad322eefa292b54d4b1a6a9c5d372a74fb68548e21898a5b9dfb70b16998a5b9de4b18a5ae742ddc68d86793f6b295f634d3d919df4fb18e354d232c2aa8a51f6f2ced16b2af1614e4d328d767790a6396e13f2f33cb748c2357a2f52a5b9625086a628895ad155e9b))))))
(br 150
(br 170 (k 5 11 0x1e6a5a56659f6cd25699976d729aa39295369e1877b50db71c4633bd679dc6d45) (br 162 (k 7 17 0xb765ca7b4cefbcdd5a971450595bce7465cefbcb3b4d26e7198666a77892f2c2a9abadc456d67bcd645b6eac4d24296f2313494f49253cc4d253d2eb8a17b79545c53893d505c54c85d5d4a0a65c56573b2333aa6ca4a093e35ca5a5eacbcf1295b8a1f6d73cd2bce8a7bcc3527d2b6769b27) (br 82 (k 8 17 0x24e94d255150cbcae2252afa5e53c9e92aee244eeb3b116d93927565869dce4acada8ba369da4ead276b6a365b64e9911268850f4ab6ab48de26f245c1755b79d48bcae2ccc8c569a329276626469918994ec517c8d9450f3a5655d526725255a5753224e8ddb6cbc5246526523354f283279c85bb5ccd30d32334d716ea0c9d5b8523e97aa28da9649e7e9da562dcc730d320aa891765e9d4652455b951ae6998630df671a7630ccd50ca4acaa0d3c3ee93594ee4616c9d958c33353b8d82b6c1add437998e7db3479b5e3f75) (k 8 15 0x29e7d2456d49ccd1da918913355a5b5414c85e927596155138e542474f579ae66861abf23123a79aed33bd433a8d33bd43091d3d5e6b99a952a8d7334c3328c33353b5b63650ca92bcb78fdd47999eafa763359156579918cd94927336362dc48d1b30d6e7db34ef4ee2e2455935c38cd35e99e5fc9c4c902cd4a84499ecd1045e99a692448bd6449eda48ab266a544a2749115e939ae951a8cd12a9cd648a29f79505392468dae29ca5245ef2cd14f336f2c8a7294ea450523951796686f205237072a177794a539d48b49c922a090415e5d97a66ca543c89a415b7993a6e8bd64eb65))))
(br 158 (k 7 16 0x44c668aaa69953ccad3350a35d8b27574595693164f3f03886a42ea4a14cb72b4a93451872f73353ced56c79beeb21ae7d9da61e5c4d2c6acaec4aeb6462f691d15759795f48e562bab8d14cd1f676c9e52aa8beca54748c2868abaaaa62a5f5d18a97aaaaca4f4f0bd97986b2cce261dad718abaaaacd49e3f39) (br 160 (k 7 17 0x31e3d63487ce9da5d2b46755542b62a695a590c2a659da2a9aaab44aad2452922c291fb6ab2246d31230e5a79d26c5d7824488be5d2bb0b1416e43c4f3aef57d275f448da64d8595858a77a4f8525693db68a2db7524765515617682dca5e0912a8ac2acc4c9dab31faa8629a2b2aeb6d515855569b39) (br 162 (k 8 21 0x8999aa59133355966c2dde74b3ee6f1717b89a92aa85c5a713998a58cf17c69daa39ef2f55c9984994aacdbe2e76cac7b8f7b2b425896589a5e4ad5bbaafa286b22eaa59ee50e27a10fbbaa267bb1e44ce29bd94d0d64b1a6fbd0bb296ea97a27b91da7daba9bb1f8d2be3decaace7497a26ace96c222eb1b1eaed845673a7dcdd2bd48b79fc2dd4a22abc9f3bc699de5b8b262a86bd5f70a186a11da61b5cfb50e93232767da563ed4f594ed579594ad4f3ed134bda64ad3b256d153ced7bc9c35c9599d21df6afb38f330d9a2bccd9785b859104d1b6ce4c497455712d49c417a952dc653894268a64b4aa29ca1453d3317665ab7475c5539c84c9527134713851a245cf330cb634d512bd5355cf743e76261869d9f6d7276830e2358f69d9f6f31f69f1af4993868e2485287390ef53e2644f1e0c96243e74f75264729) (br 166 (k 6 14 0x2fd6a54d5b4ecb766922316b32719aacccd2f1dabacad5506f24eb74ed4766851cfa5693a4cad45eb16db1b136316da3cd2b4cc5a98b1b669ae154c8b0ac09a47d236cd19a5256ab2db64f29) (k 8 18 0x2d58529461b1a4e96a46eea2367dc9c30d4a48c8d17b2ce45f99a7d88ba771399913117c8ac2c52d65e2f7611ee584efa3aaea1c4c615375868f6326ea1d6477cee460f36ba94629ae3ee9eb6abd3b0c550d4ac29d4b58f9393153f32a4e58b6d0d753d6d9ce165218559646cd0c333565615135dd3b91a9559226c8cbd6d30ab6c7d29a8975614146d74bd4a6696a9dc8d7d5942b54a5aca6935d0a8ccd4f97a5653d134ee3610e6194b3b2ce7bd3cd294f43b342c69bab58926471a8877ced2b50d638d850a64491c4ad1879d9985b94b5d2fe5fb0c52afa5bd3c9dcce7313948669af5146c678d79792f57862a94ed9dce63e077cee37295669355))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 0 238 (0x11005000000000000000000000000000, 0x1e9c4008000000000000000000000000000) :=
(br 129
(br 142
(br 161 (k 7 13 0x334bd2cc5d99a51da7171a666c9c2954d264bd979279d8998b899081979dacb08d49d4aad28d564bc8f55d4725eaba8d26c70e28d95a518936389310e3ec5da618e97aad96bf14f2fe7651d268b8cb34de6d70ea2a94f195a54296a9a86698e5ea14a2aea65154accd67a214a3d54b52b2c0cd63e28a7d334d7958a9acf3922e97a4d814c43ea7298bb4c4b0297a7aaacd64acf) (br 143 (k 7 14 0x5499f5533a58933352d4556a2af8a73b4b59a95375151439aeb688d52a4ec296a284b5294999ace49e8d129ea2546aa548e35296a264a31da87272912966b2f1512a48d2c49f659a25e8a75d9552d535679aef31759caaec0af297aaa2d2a7a96cccf4aab33334fd8960531549694f55566589604bab03319a9796064f25) (br 137 (k 6 12 0x1325ecbc71aac9330c1323ea6668d457b34e5ec71339ca4a19a4cebea9aad96f702f299a2b4d319296d23e73170a992996d7) (br 146 (br 152 (k 5 11 0x1174bc3deaabcacaa6b4c55d7338d6b58c9fd6eea2b775beb0228ecb35) (br 156 (k 6 12 0x13f48c156714c90a509a252b4d7b0bf9faf69b2b6999ee56d859e957b285fbde8b272969faca53eeb35) (k 8 18 0x18545c2d90ed7674ada669ed9c7d55463a2e35d173993549eee34ca916b3553a8431e4e2466a5a95a59146558c323d55598cf3cc9f24cab2ed5242942569c497a2e8d95348d1b4fd3d1c6a6cbda64fd5754d330bf9fcf555536be1a67bd144fd7e519ee99ace9ed954d93de4aaa7a4d43e91f272d8a9aaa5bd288bb5c7d0d28f4388a5d4b1598ad2c899156751f4852b4e24fc132b1295a63de4f45162baa676515f6b99671cf6f3a905096369595a65164e6a4719ae842147d294ad2a4611053dd48b32aca9214ad3895516b4dbce645a54d556be2f35514abca7b65535a654c5e6d74d93e4456d55a2acaa6967146a68e6bb93553a842fcab2cd3242942569c497a9b91b4e242a6be2a7121973f46d234ed2b69879a46f74d95b55d330d3b4aaf452f34d939855566b81))) (k 8 18 0x25e5693598afc5467e91a5e2151e9a8cf4d542599512a56534c7ba8f352d662b6b2c2b50a3a94a9a85999a5495a855d455273454d67ab6b5c3445ed96a25494a5aada5d455e4f6538abaa73459ed9c10a22ce5915c559b2a8a3cd215666a266f726b3f51d1798d6c9fa7679a362a29aa8e4d67acb5cd6797d547995a65a5e54521ca8f355d75536ca2b499536aa4bd573cc5fce68a9a88daa4548a9aab6a2a72ab294b510a9baa3417b756550a3cd1b52acad325e4bd3279cd6634f0c765d352d65e99a7e8d97e8b85fa4e9acbc9fa4f3912742d367ae313f1632f51d965e9c6699351f4692d43fa6a699e6c33359e26a5acbcf71ef1b28cad5f87b8b54d59ef32fd1b9386199ecb051a42c3529526696256bcdaf2b)))))
(br 144 (k 8 18 0x49ccd294939526296a45cc76199e2829ace55509f24d528b94e61840a7d7e5899ed726234aed1f2510e498f71cd1f49d9e5592723e8b5d45e9ae529425899ef714a9d9c89333cab2ba7b96a4ece6ae3ed3d50e9a2acb32c4b52fcbb24ec3186cf928a53365ea317e7b99f1b09f669626785894e59a7d532ae43c8c5196653962cf6ba2635ccf61b2c2e7274dd17618c332cbb4d858b3d17668a72c458b2ca5334d314e429124c54a33d62c36bbcc31e264d8b69665fa7cb16b89f24cb16686b9e653aecbd0f2b6b1c5526d270f258a354aad) (br 154 (k 7 15 0xafac49930d969c89f519e6d74bc51a4e97a72c71a663bdc4e932928cb0a74cd96b119f430cb58c949919e4391a4cbcdae3cc4958a43962599764cb5d4a0abba8ba4c4894c8ab38b2c65933430f733cd7bab124cbcd9a272bf9af2519ef393c7d4d19a988c53352f938cd295278fa763353726c9ba72c34ec95a5f275f8cb314872946797ecd4edef1b) (br 146 (k 8 18 0xaf8c59f8c521d332c53da7b5d2f1a263a7631cb14fc52b15aef70f3698bf3b4f74be86063962914cd8c8f1625fce463ab4f393854a4ec71665495679b4cc52d4b12ed4a52c67ac42cc934c88f5895abf6b893ac449afd871755451849a6c9595b275f855a6249afccb7b89c9e695c9c93b0d9f1b28662855b166218f4193c7c6b8c725cf7558c761862bdcc79d8d31866998b3917ed72ec549c65a98a619ae850a5a1abe54ab62e09943a2e55926bf195aa95a5db1e5f13) (k 8 18 0x5859511348e6365564b2d4549505855d4565ae9d8c729ed798a820a52d6866986b99af362cc4e325e6998afb0a7cc5e62355f56d25418b8a52fc6296b315063e09b2d533390b5a77312d6864dabead32c63cbc32e628fa5f51131bab2ab296b4189d742d7315f8cd6788da5e294bd62947294d7a8cc63e18e6296b2f276a98d397ce4544595b561566734189d5499a76978cf165a19a6b696a62c5e624c6562d676a8e5a98b315064f4d14f2fe72659474e527978a349d5f4bc6bbcc98b2e461234dcb2a674362469dec8d57c7dc9d3339167334f74be62f38bd142ed7f57d3f9c8a8b5d3165898b1cf79786598a9cb5cc298b273363e2accb11fa3aa73918a63cbe273d)))))
(br 137
(br 146
(br 73 (k 8 19 0xa3b1d174bc5f8b356a7a318bb22c512bc850a0afd1657a6415b3f23d2f5d94657ac445a743f8f6a15b83f94645adcaf2c4b331d524f4bf62b5c156b7315ae5fb2c2bd6e628d13162e97bcc6597e5998e9189b23c7f2fc732bda551ca5a8e60e7f895b8b52dd5222e4d96ebf5bd3fa1bdc2ecb16b986628c357936fb0ad28ca55d9365996a6884d916851d489344a52848f6397e284a54cca907d5fabcad2ccd72d4d14c8ad274339767310691b5c3dd5635b36bda36871769b5b88b956bb1f44c96e56afd62ef) (br 97 (k 7 12 0x5292ba3a82f33b44fd2ba3b4cfb12b9398a1c4c551d23579c615e9969c5c51c52aeda69385d95f4b0d64dc9de6aa996b728e9385bc5d2714b47555a671b1c4ae4e6296e2648f0674c93ab76994665afc3151749cfe162651dd3d478314fe938de47b4c55c3f23e9775af8d349c516f290ad33d1a6938675bd852b9f8aba4ea32ccab244c511e5bac57ed7) (br 91 (br 121 (k 6 13 0x94a95312371d12746c8b8fabea78bb1ccd73f91e57e0cbd8bb3469628ec532dee939276b93c8d9764d99628d276b994629a218a6895a54e54549145d2a8a9348993149d988c557e8b41) (br 107 (k 7 16 0xab1ecc0a668b10e45aeccb04390430de54a429791c53223c9958869654a54ee14548a9cf83367e2e32cce28cb12748f0cb0f53231aa4ca146429624e91e549970a1569928c47a94b11569d0e8ef1fcaf4bccb23c5e2a56b2d71719d85298cb10ea12c483611624a5422d29ca5299284c5a28992bc9d314d2055cfd33bca64a1665914e5298ecf493899658a15d88b2ed56ad0d345946558f6bf) (k 8 15 0x9b0992d4a598b8cb311726d06aaa8ec525e9f8972953f8b84854a3155eab15a578d24854b174a5debb0ab71936bf12f3592f8fa66a39762ec9926dc6c71538fa5e9f936cb0992c4694c4a59c93918f2315645c5d5551d064c53945d4748d3d568ab22c9b0ce4cb0a54b2cbf8ebdc142add146068b2927f6910e9495f3d4c4286f29e8f63a4bd3faa873214af294890af33a84b1276720850950e2a95e36a849d2c845d1ca58f645c5d0605d8b956a129576d3))) (br 88 (k 6 12 0x152b1b5caf3cce322e55bbc9b1de6b9272b4ef71afc10e174ed8ba5ebf285321df234ed465db4c13250b4c8f50ca96ba3e4d93b2a4f32adee3dd7ecb) (br 85 (k 8 20 0x49d8e38d7e65a447d9e67310647b5c19c9b6172a2678128331244ea274c2e548a35c9fc5d7754cf3b2857b1cbf3bc6297ed71ee939667797e9b18e689a665a46d649c4eb4c274d298b178a3cc459a6d72449b0bf6b9224ddaf662745066248a3a750ea5aa6445d09bc5493a0bf6bdae6215b31d08a93449d2d4d21d498d95222a5c5a28e448877a4faf664c0a8a8ed5d4134c9113a6910a5aa64de2b485344a1244b516a99139311a44e90a9110a489a25ad14737d1525a8aab0ad4afb695e5ad4857511e42d053d2a8852249d344b53486598e852d445a28b56863a0ea42a64a927522810f335d8a569a250d1d4e49135c4d98a6728cad6396a3ccd35da942edae658bf2765095acb7b9f6ed0b3315ae1aed36389cb1c51d1456cfdde3bd5734c79946c52d5ef23) (k 8 20 0xef35c6b9de95d1c5aa046b8af7ba946b84dafc77a4ec72d53249ca52ed333d9032f0ef2ecd75195a152a1936c735cd10d350c9b63a3e152af2cd436bb2cb54c82652f6997662b5c699a25696a57bdc629a2ef3d85aa65032318e7798a7d8c52d5c607b35d7e37acca11eea507b274a559abc5f95e3ab1cc5698bf409771708a4d89b5993a26d5a579a204b275a6598f645a37471bc8126d7e2fcad26d961a64da4e779ae8f834dd55d5144bbdc5738b4a35acc5f9964dab4ca2ccd132d0a5a89b28ea9a2e9da5ec716656b5c59b44519aec52d456a3669aed4a8713f51552a19362bd1726cb335d4a08ba527f21c977bacccb6889750c9b5dbcc2bc9b21d7e568bf284af2b5ae7d869abcbf2b49b658d32ed4aed))))))
(br 142
(br 107 (k 8 15 0x1292253d2fc5170a9e8d35f8a9aeea3bb4c34ceae3b517ba93318669a6757b5adc998ed4cc9fa66a5a5317a1ab42c4ad769455446fb58a93e9162dd1f4fd474ec93999861d54510a3aa648b30eea614ba947b2aaaa2cf44fdda99ab686cb2de2f351ab8d35bdda3e99334c5dbb47d9fa2e2a269d554599cbc58966264b3378fa15ea5a646f5ba2e2dd572ccb12aca125ca361bcc4c9126696222585234cd22ead4288530eea2a89faae99adcbaa7f43544d352877963852fc99cf68b39) (br 121 (k 6 12 0x1174b0e365d3d65a973f46c2dd5b9f93fa5c5c27357179336eacaaab3f5bc7d2f14a3a96a2dca98ba5eaf099658cba789b264a95984db2ca95a96b27294d3c9fad56e8b859d448d1165aadd9af7) (br 123 (k 8 17 0x4ccd31129e97eab27ea2b0a44a7a6b27a999ec515652d5a7262911d5320eb651db552d45b95643e9d5a55c5e67a94a63652d7622d6ab262b7ce95f60c95a6f6b4ed47c98ab2df1224d5f2d6b72a64ad33b5aaefe3b4b553c498939da576bbab2cc49a6a883296e5e9677529722296da3e852add8351d534edb55169e0efc2b6ab2a8ab751d3b998558f645a96b714a2adb498b4e2f39093659c64cd4b14b394c56e272b73bd9a24cb72ad7f1b) (k 8 16 0x6b0ed1b22c53cd15bcbc518f621d6ebf050a9e59a95455b89fa9eb72fe8616f451d65e42c5c91a664fc9ea7f57176a3ccc9b14655916579376b5b89fa67435684c9467515455aae5ead45195669a142c59d4f56f459c84a56e52aec51a7eab1469f976bf17e5db4e5e345332ae4999c2fe5e772869f8a8d7d6b99a72b717e69a1e36ef0b75f9438bb0c988ab56c6b22d6e2dcbfa191e2dd432fd4626c6b2fc8f2de5e266abadcad1323e9a299a8b2f29e42a8b3977b1c21caf5b857adcab638a91ecb75fb2c4ce3e17e9ba3e9fadc9fd449b0ea2a90a5aa8aef9c8a29a28bb4c5a8d32ecc7a2d8c5aa2f6f1175290aa296b391a25aa2f3f09b63cce5e24c63e5e9fadc5bafc5b8f64990e9dbbe36e3))))
(br 144
(br 141 (k 4 11 0x2bf1f79986659f6698cb7b8d35f8b757ddf55) (br 121 (k 6 11 0xa39ae9b9eea515e7bad49fabe5858538e2e939851865bc9d5e22ea0adcb113f52b0dae136b512b5996ebd35def450aea831f5b8b728658b0dae2dcb5504d77bd545056e579ef3d) (k 8 18 0x55966768cd5895f4f5865fb5c8358cc2aaa76a7b4708fdd5636b9debb17a2628fe954ada99d4c68a5a85598745c28c2a6345be8e33dd1f3beea23e5acecc3b68bd4ccc351d539e8c354eab390779ae7bd0d4a5a95f51eaa9e8bf76ab4a28e2b8a8eaa9474295a33ac8d757114ad6e14614bf4c68b7d117a2db53d2a7559c871554852aaad052963854c68a5a945b69339eaab39bf86b9855b673453b71214a5aaedab356ab56c52a6254e8ab6aaa9ece6ea47d4745ca395a3349b9cbbc2fc599c95af7272aab4ed61af455b53d55452a8a9eaab39b08cd2fcc514630d55452673d0c2ac256d754a42a7a2c29eaed2728d5d22e8a4ceaad727e5fb0c99b1c29516bd92643936f708f57eba35ced30e8aaab4e86b70bf49a460b17bce45aab4bb35cd35b9333ecb52b52b1f699b5d5625575575452d5da0fe58b5caf2fd86cb)))
(br 148
(br 118 (k 5 10 0x56a563a9aecb196d33ec5aa7aaa8d732cbb2168b4316e5d9a6659f72f0bd7b976619a71b) (br 158 (k 6 12 0x6bd95552ae79a8698d2d5d0c7af6f3b2b0a62c9d2f2aeb2aaaae8aeb1565b6ba2de861b148d66ce4798a12dcbd30cb19c83dcfb35ca19c9967997197ea45f4e250da53345) (br 174 (k 6 12 0x1c435d96992aac296a52ab42c4a1a2aaa3a85b95a41234d12854a3358a5ace4b7aae25e2ea5a6e15aaf55d4b6b85ab2cd716ad17bbcca88a5336aaca8ca6293935cf35568a5a8c5516632f) (k 8 18 0x345e7890e22cd0c6296a588995e94b391466595b50dae4192f63497986a0da5735bc45d4d5756e724be562bd2f24ed73dde79d1c51e79dbe8ced5cf350f0331075286834acf34286bb2ca8a8b2f1de5bc6c4dd0ca1bcca2e7532186a78c3d49048da843ecc3a285ed151bd49c7122c4b7132cd2a25497a5babf311a9645313c9424ca955a50cc516ba917b452fa3ab34618b731752c88b731542a59cd543dcef8d8bd2947926471676a21265a96e61af461df4208fac8942a59c93b30c4edee7d98e6ba645d9ae314b51aea59cadc3dcef3ee72aa9766bd0c30d27579275b9ee4adaef3099344b5505ee505aecba2db42dc668d298b2cbd34dee5f8a0bdd8e2fd855cdae46d4319b3977845d5b4eedb395ac9c9766bd0ca79ee6bbcc3ccd77bb2c2bde731a2d949d))))
(br 64
(k 0 0 0x0)
(br 158 (k 8 16 0x4fd1f5ac93cbcf32d65ba4628679d2d5da08f34fd51bedd499a4e54d479f868bdcaf799336593f3bd3349cf34ad945acd3545967995197d546565eb5afa586beb292f3cd2ba392f50cf3546a7452ae0b76ba8e85a19417994130eea97b142b4cb11668add5658ae25e8b73ed26439712f58647d314ade635d1f4dd2718aa2d74a2b447798efb27ec3918d130cfb05ea2cfb62c7c689f6b5cc527a3868bdd3f062cfcef3defac6b23314dc77cad4fa9931154652ba77a66a79f7452a3552667db165f39) (br 160 (k 8 17 0x3aa8a254b852d4c51645ed435296b6130adab3ac6943d085299a9bac689a8ab24cec22f4b72cd54baa665a98a266aed7cc523eada677b0b38da5eefaacc48fa626296b5742f782acce6ab6d0b215f315e665cfd3398931aaa9e93d94a39765ad9645cd73dcc549c93abd5f79879ac77924f479785b8f79387d2343ea24bd155a677e85711ae7de3443a6e584d15e8b72148f53c0e85268a654abee145b94a294723dc59468597825962e7493ab63dd5b95afb6d25f559cd141aeadb28adaaa8aed) (br 162 (k 8 17 0xbb17ed75542ecd74aec22f6ea428d335d475b895b5cfb4ccbc5b9865584aa56d724532cb1deb19ee2dc97d85af431ee28eb5a6f613452b8b8d724ea3a2eaf9186bcfd5f1ee8babea635e5ef30c73bcd73ee46618c3439273dd3355a761ae7f1ae4693648abd4f22e9d927a396abf4c8699ee519fd4f3bd0a22e994ed1e49d4b1c7374cc45d6798a6693d1c53e6771267590f798d4c699766bb3e77c8d6e4ad236587b8fb51e4eaf2628f24e95d3de634d2718a3ee4e2a9173ed3169aeab1aab6f0ef49ec3472baa7877d8ec2aacce5f39) (br 118 (k 5 10 0x8da945b9ee35d5a7d85ba15968dd947b97661ad43de86978ea6596b5d0d397a3635d1f7d9ef55) (br 178 (k 7 13 0x2f64d9a6b7a7e77985346872333b331e66b85bd0c7b96e62bcccb9f8a1c5c5e9e73718af72873f276ef9ca6731038c8f3ada9125289fa76acce56b3ce635113f2367bd4c9c9ef5951e625653999d5527) (br 182 (k 6 12 0xa3a94ab14b3b2d42733b3ccb752ad6af8b5a993962cc40d6b79a6a59ca764e66e16e5ece58b1711b32e7632d7da3ab246dad24ca57148fa57595f67355) (br 170 (k 7 13 0xbb2aecb3cc5ae771b15b51e7f2f0999f65aaaed6618b750de6156d362469adc9990eef978294cdc4ab2bdb14999eed310e55926acbbd439d8779ef314dcb7cbc77caea7392d61d712be96e1e72f2c54a574b53ec4af42b5cec4bd75c896a7b8c32dd96bed1e6351) (k 8 16 0x1a54bc9f95b47e97750bd779a650c4bd43d29a5234f3bd89b2ec3ab71a55b8f74dd334c546117aba8ea1e94014cb4c47f22d4b8b895291f1439197b5be2e9991769936a5c2ce4568565c665b12b72fd433ec5ebbe72b51c65f94bba81465ba24a1c8a94274e2148825284de954359322cd07d26ca14697a52f14c883a91aa1aced4bab4a69aae23420b1250a973a5eea491aa62de2e99871ace145d5ae639967b9a64d8617197f319cb145e93a20912614751ee6993b5c76ac2a24b1529836159a2ea71346b250cad4e4a90f246952286d74e57f3ccbd3add47bad454b166351)))))))))))))
(br 139
(br 86
(k 8 16 0xa52a4af3345991d166cd8d96a6894e276a52bc4a52152b357655bbcb290a5aa369195eb715e6697695afca6a8296a969092d5349966b1c46d235b95e494953353b2bd7e48d3b63bdc5293e14aba91b214b59b8ab2d4858fb356e2ba792ac915e94e2dd25578b7262a514ab296a92c745796ecd5dbcc5e84890b65254b51232593850d2743d948da7e4e64e39c9431d0e852d63a49d394a446cc49396e77cb458c945ea775d52b8c9197e958aea3a96a5ea55949192d95c94955d849d4b2152c5591a3bc8d52aec96ac4cd7d8732ad4324c4954b458e699a4e57adcb12cde6d7)
(br 121
(br 162 (k 8 17 0x127484c3abf1d0bb16e55966d1528a71dda6314fa2ecd3488c534e4e4854b618b357890962b730cc56bc94a19ae59ccd4bcf70769e1ef4f4bca635cc353cca53cee2cda218af74852f71cc42f4a725d7614e4b9a25ea95a62ed222ce62565216199a25f610c54b6b68912f94a629694b59ccdb5a474f578a52ac92b14cd6bbec22da69f9f6ad8d730d4316ed34ce973709f24d5e5bd4793952a18c5474a725297abcb16985793e5494e55b14b12cdae315c652ccd2c5872b) (br 146 (k 7 14 0x2dcd3043d3e9653d6250e42bbb0c21d6629d8a5787b8e6ab52d212bd6e699621433f956b12832161c9c7b8b32ee4297cc47ba36bcaea187373dd2fb4a6252cb13de731d09f29cb73f8e62dd2f699162c55e5994b4bd8ad7) (k 8 18 0x34c3dc9ba869891acd9ca925864230b3994a9499aea11a348fa3a94acd286b5bde7231266ce692a0a9694b1457ad49ba5631652ca8cd2bd6a4a682baa421ee8510e979ee1e46166b16634d14d9b939335674cc69bdc2459a7bd349598d949fa4e30b395e55911b34f0a8527eada968dd947194e59ad66e2eb594a6564fd3309faaeb7235435290a5ace4c2ca63e0d350eeb390d3baa14752b2669ef65656631d14f5252b2653713152eea4c692a7a724ca6eb729e95a6ed31314aeea4caa52724e4ce1498a56a5a939552834d7659cc4d733495a9298c9c5daa52a5b4a91ee2ccd74aa9a3acc47dd6c2dd97a58b766cdecb2d)))
(br 91 (k 8 17 0xb319ab8a3aa3c6ca7a628e97ed317e162411065994c599945144d47696559767707f4c93a54afe4a0bf45b4cab2ec22cbb2ccaba78d31ecab5fc968613f53e96126bb6054f58c9646999332bc2fd2145a662428928abfa5b4d239b892c8cb38fb5c6b8c52d5762ed4a29eaf3363691bbc1a650c6cab42a8a92897c95434dc4be868fa6e4be4b1d28e5d93f315288750c6751d1d938295258ea8f1b1374963aa3d6c6b27c9096243aed86e3) (br 141 (k 7 14 0xa7ae2af30cbb15ea198666b3c92a3aa68a512a52b4cfb122b34c85fb4c48acc66aecba2ccbb33892a4492c74cd388bb23a5dac2b34790aef1a65d98616253c74c31c4495315054d1d52216a539fd86995fb8c2628eacccd2bd9e2c49911eab24d7e3148eafdc6f7) (br 146 (br 71 (k 5 6 0x13e8e976e30bfa19c667b0c6b99e5d8bb58a5efb) (br 93 (k 0 0 0x0) (br 61 (k 5 10 0x1f66bb1c6bb3c59b44c52d4c308e94aef06d5fb5da6958639a29121ca5718b57d98699) (k 8 20 0xf71e52118e5a9623c8e35fa64c5242719ee38cafbdc8e94aef4cd5ca5a4210e619aebf142b14c8a51c7277b83bcb55f8f258a64f71585f8f2589ee991ad0c265a6499634752b719f72f04c4875f9665298e5781dafcc76ba65a6919f64745a98aa52c5c648d863f14a8e9ae679a26196a6294b0d769956619c6bf0b55290e57bdcb14c8d33ece3979244bce33dd8e6899e35d8a3154b6184f8ded331d2f33cb10a392c6f3b4cf3de7635947a592721dc655afcc34c94c29566509a26798a5a8e3618579622bcb131dae21ca57bb4c6998f230cf5998e5abec34cef49d66979525296a58b8cbfabea1aae71b0d325d19e6896a62871a8f2134d8619ef74c99c6399e4e9a235c7d2cd8a38d8610e68accc711d116218fe498d695b5cf76995624e9121dc6bf30d3271)))) (k 6 12 0xfba1aed333dc2fe3a5db8c6992925527294b5719317da5a35cf71c6679f67bd0c3ee86711162fe62958a5719ee15e6ba552f2c5f6d31aeb5a767da9e5152d3b65727234334ea4a90a5abbe7299))))))
(k 7 14 0xa52a7555344deaa32e6b313342c4cd4fc58a964188953de65be56af29653a3d8630cc5345c63cd2b51d2f69c9c3cc76a5b2f57859bcd2d668f351e4f1f2ae9b94b0b59acbc65a6f2110e559665da6e62a393753d47121a7ac58618558489478f64ccd54f26aa19c453a6c8d66b3c34ccf2ee62176cf4bd2366a4eef))))
private theorem closedC1 : ClosedState 0 238 (0x11005000000000000000000000000000, 0x141c4008000000000000000000000000000) :=
  (br 135 closedC1_1 (br 133 closedC1_2 (br 131 closedC1_3 closedC1_4)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x1405000000000000000000000000000, 0x101d4008000000000000000000000000000) :=
(br 133
(br 131 (k 8 22 0x13f31c17a5dbacb9a4986a984f932bf30da29f9f66598f3315ad88e24caeb3b22693aeb3715d6898ebd8f232cc79fcbc75a769b9f65f98f172b244ee22e6932b46c44d1727d495d9a29385eaec27d765ec5cd175827de6bd0ca8ab452b6185854da4ababd2ec1f5464e9725db457e27e6889f95b0df6344b951c34626bf7b85b9363289952d144fe568bcec27c91518e6b9a4727122689634ad3b16f2752ab2c3638619224d9769f344c765cb45b8cb2f4fb31cb72ed364882b34d1c6ab272ec979625fcad2322d1b17a4496e46b1d865442ec8d639ee30cbf3dcb72a4ab45594b5455722aa4fe3e9ba9a93afcb71451e54d4fe66a8aedd70d27696a2627d8615286aeca33444cd3e5bafc4f96286b0dd67b848c351f6585357656ced8f19) (br 141 (k 6 11 0x61c651d2ec9ba328f893a951d6997661a86484a34bdd62cd1f65adc4c5a25a97a22eb2a1ab92f5195b95615a5b8fb3151c68a829aa5a9bc9c98a9e9bc7596f7) (br 101 (k 8 18 0x2cca1234bb2c468a1a4c52140dee4f858a7e3e5a57f1dd7e28c9f2fc50cf72c9a290932ad638b13dc81906b99a6bfa5ebf0ad68adcc793a1c16a56cc45f95b1d7ba5e2ac3469a97afcad9392e40cbb4f9531dc9f5b886a2aa2a3a42a64ab28cb72ec3f8be4fab58e9b2624acb1254d17b92e0ca4abdd3b5991d46495569760a3689eeab254bb2ba4a932ad63a4443936b58245554ad665fcb42c4b59faa71d2873105abccad51d2a40c849da66b0a8690a630d1325697ed17ba5e344f34bd5793a3e51cbb26c8ea2a4c9564d91550b444ba3e39acd6f131a21470d1dc8ec0cd1206b15f810a97c9c93a430328d7e9d4f922c3) (br 121 (k 8 17 0x172eb0b95990e2cd336885890f372631331eb7bec1ce6e7da7d77171314eceb23d7a5db4c2f489a86bb8bcbc2f5a72730c4751928b3153e260879fa671d4b51910e1fd4f27d674b2c45567e5c65aa8a8aa093f52d4598a3247a9f139b8a590e58cdd211a2a7c4e4e2bac8a5a98a3a8ca948724e98a6a8cae63eb72762dcbba1ab650d4f5451d5986196eeb4ec30eb25a571aa959554c33c93f1ac79a59631d9b9212edf6474b1255218fc3c9893f53e265dc4b5948726d35554485195291942c4d4f59913047cb5414ae2611f139b92d4852b8ca9e9aacd7a8e898acd195c859ae535559a6f7) (k 8 18 0x59976a4a94873ac4858e0aca9642aaa5648b1cb92d5ee24eeb5fcc47bc642333721d7e2e63e63890b1df651823d3f98a32ad1324995a2b57258afdef430aad754558d5198a829a93b90a4e26295b1d1749d132c4bb2628994656afda62c493a570325669b1d0f61830ca358d2147c58d15b392f194f93144c99a3913485154655a5dafd170c38cc3dd645d0f30df62f44655a54972c72d5ef2f136599312e6865e93f25b438989b27d0f15a4fa1eb97593725f1350c9b5d91944d1d137a395a4fd4728e3ab093e4cd37939438789f97bad7e43487a3ab310d5f9669f619432cd8e8f858cdc86acc8ea1a90a8e53e2e93c4c4751952a6b1f0d145d0d898ad3584fbacc35f84fa963f2f26e89a5f6b26e21b131acbf97d84830aacc50d465d62c5864dcbb52d35a6b7)))))
(br 129
(br 142
(br 141 (k 6 10 0xadb0c5894643a5ecb0f232e7a909434ae8e21c799f92b9785ccf52f93b3c69c5c2ad534bd96152afa6ab332d9ef7) (br 101 (k 7 13 0x162f32ac992d430a9f568655896b1f0992b53e1a72f43956146b534586bf142468ad2c4b5438ad489362b4b31f4b12d5e6244bf1a47da98691f68e4acb52b65ef70ab2ed425f8a71fc8d2ad320aa875ab3c2fc872cd3221c4ca455ac7) (br 121 (k 6 15 0x1524d91768acc9a82ea34599c5275c8246f71ad3b48656b350d1f5492b5ab3c47a7e97a8653a628baecd325659895c9d4e53e1ec3) (k 8 17 0xc72ccbb2fceb2a2459ee514598da851d444cd4a52c4b54cce434e3e688bfa7a42988c70ab54d8f1f43cbf45cd324e86ad15121a9ada521ba875146b52e9314f51f9c8bb2fcb93dcc334ce22d290dd48fa5689974714e4f630cb52fd0a29ca3284a52a4b12d5322a475b452156cbc1d4351f572409411a42e95433cdb511f552204d1528a550853b0cb92eca558867d45751525c97e50962f72a27922d460a3549a23c90250d4539388b9284654bd133dcb10f2459eea33d81f4915394a4396654b1c63b4454956cf3acc2902549362ac65758a71f46543afc9a8ca1aac5321524c91e52b3c408d35445190f41548b2aa2a91e48152b1ceb142c32a22ce1accb0a408411c489132a8de4419134154afd0a13e4caa4590a51e499639d6d12c55b25))))
(br 134
(k 8 16 0x31cd332c83bacb90cb5f9ee8f98eab17e9a8f66394626a58afd965253f4dc51963334960e41e36c31968d89ca8b27544d34d55961a625cb3c28d0f41d1b6192743d217597289d4c50d4647d3744c55bdccf31d9630d138d92b46cc383d1c33d4631d373dccf928cf18356d867b99e63c9d3315231e4f2583867c1cf78dcec31d1f6593b33ccb14658b0d2783a3723176988aca8aa4d557f1625ace54743e4e31ca72c4cb2ed2217e4f94e4ee1e63a6c8d13a4eec69f89f659472719651cd51b23658b4d8624e8fa3c47924a4a632517661974929c45d9864e9ec3c93a7ba8d1b5ca272f)
(br 144 (k 8 21 0x2ad8e5d9673b2fd0f039aa6ab11e8f8d2b127d9613e95b2cad28d7e2d4bd67856b4d8e162cb344c72f4fb2712f639e631cb12d4ab7ba1e6782b48f28d4727ebe54a86c70f35491acf2ec31cbb284b15696614244ab4f633d1ed3a285190b4553539ac892a8654a76c728a46b3c5155a8db4e9e15ad318e79a6c8d988ad33d252c4568f242946c793a9446a6a698f34ac9c94679a56a793931a39351f72797a6e16acb28c4e52b4ec957e29a9ac942b33549e6e92bce1e494a34d58ec313a15acb3463e9797649d3747d7e498bf2ee1e26a54aee2eeb24a6194651d2b2ecc365a3713) (br 154 (k 7 11 0x49d3725e93a6f1b2369393669bdcc72fc3ce5e8d9ee5fa8f171e61c5968d9331f14658879aef0f46d862fccf3cc5f98e5cc7c659ef1b45e4e9d855946b917665a445faa499758618823ca74911665597e992866325) (br 156 (k 7 15 0xb59e98ea2c9cf718e67b4d5119e7b97e264f3698bf93ada594bf1d69a2fe8a5ac5d2b5548b9ef1b0a3d155569a4f1f09b545724ed621ed89145b92cebaa967b97f41689414f5b92c943544beacab10eb8be269325) (br 158 (k 6 11 0x14d2a2b0b02618c34ed132a56255162a68c0d8cf34ae82b0a44a6a82b09a414336a4495aa4ada08d258ae42a4d1a8af2c2b02b0afb4515db2a8a5a9274fcf78d97e49e3e2fe2731) (br 160 (k 6 13 0xb2a8b2747d6d44c8f9ef1b50c7b94f30ceb1fc53d7275987510b128d866792b2b5555f98f2783a8633c65bde362bea999e97d5475bce3e126bf47c9dbde2725) (br 146 (br 152 (k 5 13 0x992842ccbb30cbf69a4e51569a1aa2d11a11a5a245164288d25556949d5168e64a1aa349) (k 8 17 0x1024c963171a2cacbcb19e73b6e5a1226939d69b89fa3d4b3ed4397aa607456aa4819dd94978a9686761b4adb2d5468a8a3454a759865eca5ccd342872717e4cbacb2d3c68d1487c4e5e1734f514eb918eb372b4b0b45a6d4450cfb5546888a54d165e44ceb8b9955169a14a53d992a5132c572a2cbc2e69e294c3a29d723536a38928a2cad19db0a284d1a68a7a8a75c8ea3812ca31ccf2947599e5997e812c552ccb0a10f3ad52898eb49d13d6b332f57c75c8ca2d36a37914f3ad4544ea24ec87b453610e55a8a9dae45d9465f956eb44cb15491369d8493a86a88a2ac6b913652c9c41d172a5435d9666597eeb10f97a46a6b0f1218630caa598fa9d0bf2cdd6a915641d0f52d8619ea35d966a5408b91f693a948391e5397e3fa4669b0d6349)) (k 6 12 0xcb25e6793ea2c9c4dca2cae5e5452765b1c79bdc5f8bb978d32cde7175542ee5e8ba8e7bc4c1965fcbcf369a4f1f1864bd4b67a2e8f8cf32def1b)))))))))
(br 131
(br 134
(br 97 (k 7 15 0xa1a772746d2524a2d525a6ac44970633d7f53caf9d9154aee24ed45b29432373bafa8c49e5692a321464d95f8324a659dafc5793e35d4d5892b59d7509bc18cb3b5fd4c4e52b49546465624952b5fd1c2fcb195aa6a3a2b591254aece235632304e6f6c4d8c672753629d834ed6b2769cd6d6354ca2a933348e4e51549a19435b9234cd65456332f) (k 8 18 0x4ac5c9625ab5ccf09b49cb9678b96bc6cbf1595c95e1368cac44da544396246aa4b52ddae19eb935d8ebb1594bd724bd5e127928aa3aa2ab924e4dad4b16b93b33d1748d8e28d2f2c55935c9126c47abd76fb0b7272959769b24676ac82d4a39da1c9f2dc4fa7231d232f48e4e2544da4e8c8fea6ac4c72ec4cadc4fa464aa765891b4cc935ba74679325bad5aecb28623293952b115ebd234998a3439bc6b99693146549765eade762ecb724ed64ed77ac8bf2debe4cc93464a357d3e23295afc8cd2d7559cb124c5f93943d514dd6f3ba9854aa29f57d432729ba4a8724aa1a36acade8e2bf4b16e8717ab12562eeb))
(br 140
(k 8 16 0x25eb99864e52fa98a594906eb25ea3ccc172b729dd65d897bad7e7b85bbacb8ae475a765c99e6baec5dc8e92a9087a4f2f44d865d827e5e94a764a51abb09ca8cbb2be5e43b0c4a53961a76bf758bb46ca32bc9797ec31e68dc9d9e7b89d2548ade51f65b4489a766895d4cd154e4a4cb5864f5135b8c32e51b11ba9a933b2a699a468dc9d9e5f92344cbf7ba7ebd0528c65bd9d494fe766b8d70cf47d473b27b279185d9226bced291ae526772f1495751597ccc9285950cd7aeaeb234f5862b4b724d96c709350d336b99ea784a96e56952bb12d53576b108f5dad497962b9093235335db45d653e462ec4b5335d96eeb0b15bb5de61af2d4a4bd2fc96bce2717)
(br 138
(k 8 22 0x2dcb52e4bf2ecc33ed331463acd75d96a10e4aabd9e28d7227657baccf5f857bcc898c6a1a66498b979aed1b0d75dbecbf9faa4aaacab088fa67556a561ac91f4ce8a187553ee522dc2e96ab293ebf4cccf3ec99aec2153b93b0e924a47da6e8fa6753c29591867dca56125a564ad94d26f65ed5f1fcb7b887990eb72a6bf44d1b3ec79b3c94aeece2eca7152af172bf33cfb30eba30cbf9faf457d1330d43a385fb5d1330e521aebb32c6b9264da2665986bf24ecf9d8b0d1462553254a65f2b054a4e9f2649329caf758af46ca349d9e29cfb49c556196e30c50986b765b442965fccdae578d733df68d8bb1335bae45bb5de604fd8d52bb25ca72bc711334faa63b9165c97ab7176949728d75c5c28d726b893a54a37d8b76589b2dc8d2e586c7)
(br 146 (br 139 (k 6 12 0xfb48cf346d4f44ceb14b799769da364bd13695d65f99e63adc5b8a95a5294e5762268dadcbb4e5ae5f98e31df77b052e2695b5d762ed6e5f98e7da375f) (k 8 17 0x2ed4f1d65794a5c9aea7a8ab729e7f57c418b97998630df72715e519d6568a35b9620ee4f9167d2846d5d8eb5f89f21ca529c799eeb72c44ecba5b94a5893ea7aec75afe7e1d6899f66baec2dc21a4ae475a66899eebfbd89f21c9b294a305d9f8a0a8eeb4f94abb1e67dac42ede651a6689a36759eeb72769395e5bb3cbfb3844dd679946b72c4cf226bfa9aa43ad130b23690271a889f1d6a2a774917e814d856a8a4894a58973411022c4b9296934d938a32944993ebb264b129c5ca7693b3c2a69492f4cbad3e589ee67afd532b1524d9234fd2b35d3b2dd76938a9204991eccf4ed277d89965897a4e5ba94914f586c705fbad133f867aec27c8775a766795e89afcc7548a51e6b930c65943135b85790ecb1465fa5ec344c4bd86eb113619525693b5b8b765bce4ed1)) (br 156 (k 6 10 0x9b50cb713b9196e4ae368ba4ea5276b19a293a368bd947da7e95a9aa4a368fd5497ab220b2230d53186c71872b23e3a94b5daa895db53f45ca55a8bd48d2745e8b29) (br 158 (k 6 13 0x91a828dd844aa6451495b8af2a4a837505ed150a1c5495a8ba50863914bd0d48519495554b556885644899c4a14c8c0adaacb4b855569b29) (br 160 (k 6 12 0xa2b136d28b5d5359d2d4a2a9b5514d556daa296452aab490b95649f2dc9d256ea328959254d23629f4391dd54a61561a29135451b49ecb2d) (br 162 (k 7 14 0x25e54a571347c50d5195c8caaad69180d552a1c8eeaacac34926649a267993344cf35b891d8549afc5c4f9e69592fdab524be9210ed10a4a117471068943911c5a9556a64ff15321a2f32ec5fc5d231a25ec4d5a2ecc327e31e3e8bcbd231e6958b591bdc5497a50c7d285a313c48bd17f1748e9b29) (br 150 (k 8 18 0x565715454910ebc8a4b22bcc9d2346cceca551a68c74c891a368bd854d6445b98e3da674aa516126529d2f15b514d44d5114dc192aa5d257152869245321872344c52c5ec238e1418f61535594da9231cbd5b863ae68625e91835b8d854d6257916e245524dd654952891274b39621a95924a9aa52a854d858933a8fd654926d434add45653f5e529095d669b49939295652b89a375524e56551ae97149d8e9f8ac9725d95952adc712562f65) (k 8 14 0x27f951d68997a1a2adac8d24fc89ab49952e14acd24b517e2b5766382276942aba38f14ad6270a1764fab4c36259d715b56954a1c589214ad5adb4758a16182764e8da8c524a145cf2525b551d652f3dc68943a5528b6955b51a4c0e14a55ad345e98e958b515a4a90e899572a17a7167499534fa3dd130bd569329518d54656aea92b5b692f3dd131ee8dd3463a6463ab54a2f6b6abf0f15a63a9a1d4951546da4c9eb355))))))))))
(br 125
(br 135 (k 8 15 0x4ec8b917aebcd4d2b2a6b2b2f1e68ba6e97c6c30d4d555e6267555363697ca4215612534d798f3baaab4929a8d893bcd2f30a5aaab1b94cf45b55149eaa5b4569e7432d52790ce5651866b84f9665eb0cd112946d5961922cf2ede64ca5e5ccd449d3b61976899354e5218d89cc6d0a63867cbd330d0a7a773545d2947d3349de7150a52c53d4d442c34479d69f6191359894c4c56bad764c92730d8e35d9f25) (br 137 (k 7 12 0x12f1a6252bd434d197a4e2ed251764ccbc235765a97a93bce2eaf1765a9a61fc712ed272a4d390892d1d5954d3b46d2f2261a2525a972ad1623d9a725214f32662ed70ab2c4af48457b44b3659a68ba46f7) (br 134 (k 8 16 0x166c3244a931c639629093b1af2118669c9d1797a3c98a4e4395e929a25996a5897a97a6450d256393b48d5e4ed3351d21162ab9525d973256b9ee2bcf72e45cb5cbb97a8c0a32c54ec334e4e8b8b934c23d625c8913bb0c996b92f2472167857b3cb37bc6c7b99e2c47d6b98e2046d1c48526435d6a939d6952349115e539569896675a746b9225395eac986b13b8c33ad270b12bdae3a9225ddccca49c495625a93277092469225a90a4c9970a1624c92f5a88a34c9e25eb1264c64f916d7242cf0ab6b95ef731ec21565093267abcc73dda2cb) (br 138 (k 8 16 0x45c7b24e539d68712ad70b96baac6ba4cb129e438fe4794e57a4ea318e75a64cf15a4c8f2478c3588b34ad462a4ad2c54190c94b08bab124cabceb30cc4aea908ee45b5cc718f619a8952bcd1132c7a191f698639a290dad574964ecb1ae3f90e4792e4f94e4ec9db5d5e35c90a6acb93828cb132ca769abd272e63e29ebb2d4b94c5270931264caf4872c55ed3172d78bbcc4c62e8f869c5d2b30dae0d74b21d9f1b) (k 8 22 0x2f4d12a54f29e5c921256909a32f24243d3d3798b3c549a295c9c4c4b19aa5a1425892b352da3e94a33d2a318db4334e422ed2b2b4b12d4d32e55228e439e73f1e73745b5c489365a921578af6597a9397232cb96bbdca296a35e9a293455765e2ecb53452735de653469a4f2f24e2e52735e8af39887bcc5758d95d09556a36f724f2f2d54516aa2ca5759c8af46cf3099979ef312c66a0f214ac72f4b3a284ed6155d8e59d14aa28697d14ca3a90a2c52a5b4a2a766bd0d574bd4dba86b96343c296aad0d36b9d698a6b1b056a95762f5a66885295abb344b398a4e6bbce42068962d34d6729926a98a4f1b02848f2a5774f56d5e98a4e689666bbce5a15658b5c4850e7b962b32862a4b1568569225ccc5e6bb1eebaa42c7121a1a6a69b3e4b170eb2e64a4a525568d32e4eb97869af4d12e5e632cd3172cf3de371f)))))
(br 123
(br 135 (k 7 14 0x4d64b1d35c5ccac26ecf8ea76135475433daa642acc264a559abcb96bc6c33d668ea765cc8c14b214a5254756ea388e92594add666ba471312a89a76293255c8529255956e5ec4cb929c9f6884d56656e7e4de431d4ed9ef3) (br 139 (k 7 12 0x5b95a4951d2e656b315b2311d2bd671b14a93a3a9785997a58a953b49d1d568a1d2d3b23ea7a868ca4e22cab98a76a55bb4c5c8bf6993b4c51d1d54724298a1a948eaa3d0d6e2ac5b966b93442c4995991d2b5475b97ed392c4c2dd194ae26938a908b2ae4a4ce3222cab98a36b75c846c7d21e62b32f48cae5272565bc4da223eb72f5a6f3) (br 137 (k 8 16 0x17e95a1a2fe42434b35caac931a73b09dc3456a3b213450e46aa655d614ed262569fa54b5a76a3c34488e647daeb355b2c948d335e764386ba1e8f43121276a9a8f0d29ea3cad966897b1b0bd0be5c97e67172579668e1a26997ea1d1d535551b418a3c8531494ae955296a6344592a51b295690d27e909535746c2e552529454ed3186c963ab71252cd319fa565794151c90adcab2bc96c657a0f6b287fa9a94990a5599424da82b714a5b9264b9365192aa907321d6e4d946ad16e8caf492a32b968826d6a2b68a92c842cc772052750c8d4392a3ecfc53d625a9672b09b2455f5656551d53568b759b4596157212873f2349fcac0fe56b96bbcc545195e9a26b84ae4ab32f5a723) (k 8 17 0x28c5f96a9909895f254751f4c91e4ae96a989f57d5347c8751a86474b95bacd2f106b8a8e8e895a6d9e0a12d4b967c74832456628c4e92a54932b32bcb92c5af1b296a19274889ca5648ced594bc97d15314d89caaa7510e3d9569123e835784e92aab132af2cc55a8e4965e4384991a959dac4a9b12318de40932349623d90e97ad5ae5d5554944d4ca5e531928bf2dcb3428ea9923222d364395eb512295936a18eb2c9d89b21d1f51a8649543478bd2c65e136ab21c3d9569fa3e4b91e5f98f3b06d255632f6596ed3))))
(br 121
(br 135 (br 97 (k 7 14 0x2154913b51e324d4a3c649bb3ac246692bfacd5510a4f93557d5346d3f5fd1d59c94a391e2e8a5a43254f5a22dd4721d1614f1d465152c68ec9566277195ed0ca589f438da52d029f84da36875997a58d3c4d85b1519aaed4b4fd3e4582154e7925e90a3c5d6884393f4b1733d27a9dd645097467aa69ec84b15985d5ecdc4e9424d92e5792926f5d16292cf642276b39f902294a125da24557b13) (k 8 17 0x9ea2652962b309b50d194d51559af49a96652d135488ea2b4b645598b89d9d721243135eadc10f1d1045517a6949caca9e9392949626a5226adade2ba669b2269ea4ab95b825e3a90accbd49d3e2dca92b4b92f5275389fa9e8fa6a9f44c89a64bd75b449e93516e59936548c4aeb595c5699acdc53966478f2c3a7ea895f438e83ca3a9dcde528a8af0b157935534f2a8bac688a99ac7447cee322dc93053cdcb3a5a5e9e9631d11d5996e9bddc2bca54396e9e9634f9292523a92a529e975aec844754725e7e57aa652acc4f642a8a32bd34626bb08fcd48f936a90a12954b5b9525db449e93d296359768dcfc5a93250cd50eb316a9ec863a2ccaba8f43167370b3579728ec7e760bd4dd0c9dc7c4dcde4ecf)) (k 8 17 0x1525ca32b311a8caecab8eb58d1baf8bd2f91ea78cbcb4df97650f562cb594c541cba7b1d9f865d5c8b1a31b0a55ed436897a25d733f8f853d1fa9a4225e7ed109726ea6a3af64e49d4b15a4b8da5496a5294268aec5867ea3a86a5a4e98a328eae496a329889691f31466cabd8badc282b72cd7a2cd96938bb28e93ace9f986bd32e5e464a90ad54a868c9315148f46aec549425eadcb549c98a3293ae62eaf14a9296607f3f4be5649e2e4dd272c256c952d11f55926518694754a4e82bd4c6928a96c74b113a34d05532107751dd64fe969395e4b53f0cb4b18375af6a593d17172be8b856a149d22c458ba7f5ee7e8facd6e4092a15147469204872dcff3f22c97464af07f2bd6255a329391622d272bd6f2112e4585896a4c9fcab2367e93a5f2b659192be47a7e8b0b1244feab8de8d92eb34bd86d7))
(br 160 (k 0 0 0x0) (br 135 (br 103 (k 7 14 0x9595e5cc941ae694747b5fadca1a6e8f826e7a9b93743a1a29642b38e91d4bd7223a2167a4d50d4392a1a47b47642b36bc6c4764a5c8d78da7693c8c35e7620c50b5d6ebb0a5b1a4e8e8a710a86b5c97cdc97cae36c3) (br 99 (k 4 7 0x2b42529ca348756aec23d4ac3) (br 97 (k 7 15 0x4dc9f14a50a4e26b6b50d1d4bd2947c943d94353d1e57c6c214a121d662ccbf318b32fd16172bf2cd3eb7045a329ac844a487214fe2194e99acc90a2642c34718d91b978a524c2253a2c536538c70d1254e94a42942b35b89da3640c3490a2d1ed7) (br 117 (k 8 15 0x11e9f46c5795abd2d49291e59ae456b5c9d95a92aa6256992f65e2a6992b44c8e72f23d3ebf0b1475214555a24cad92aec54ca1ac6631ec4595a909cd135489b1cd8318c4c87354d0d13868970d242a649b2b43493222a74b1598b34f892a9489a743191549526a19214a62628735484e6a90ee92c5c39b26c18c62c52689c344c94a2289d21499226a5348a726c42a64a12963a58acdae4951544ca587551d3b50d7e58a270d2cc9792659a7c1ccb3a5b22aca5f175c829c8d2a86257aa49f5d90d2fd2f22aca94a9ac85134f459ca57ab7) (k 7 13 0x27a5893b1ed4321b254a52f8999b1ec2c69a44e5244cb14cd4c358868fa673b21b178dadcb5272a188eadc639284ee429fd0d2589a5e2ce56bf10d2ee2fcb199acd6e91a6c5291a2428b2544392a50922b32a55a1529092a46ab4e245c9da4d1e29492a262bca590a92a92363ba4b17152468f258c356ebb))))) (br 117 (k 8 17 0x28d1d494d348ccb0c351a4a4c94d264b5658ab48e3ea714e89a5c9197a4ca3e49cdc438995593e91abc10e91913498954553eb124626d3eaf658875a8519631b5c858b2d252ac8f5db5c55843a769cc9d374c91e0952c4994fa762c587274dd9613e5585361c9d4613ea310e4fb2ca3a3a9dc963e28f2521e26bf0d74e51d58937909462b28ca431d4e547033afd5b29e8e27f536ba3a771425896446e3a6ba72a39473b98c9ca4a11e42afd1926e9a32cc618c7328d329f11b6ba8e534632653ea90995f94e4daf64e4744c63b37554bb53cabac24c63613a5cd1e4ad727f2789adc44c439634d5845c963395b8a5adcb32e4b0a6269a4f1392a3717) (k 8 17 0x34cf71b05fa74874bc792248d1254e91ab169976b724697a36992368f25e9397e25ebb20c4295258c756e918b8ade2e4c5474ec14772276b72bcd240b4214469204935492223d21589314ad7214699add274cc942eca3548a9254b169a4f2f186585714868ea99612267697c6dae24693a6697afeb685b9a72f46d6b22a90996e6515214951dc285316f47276a2d65532be69c8d2fb086f4fd6f4be56d72fd9713))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x22001004400000000000000000000000000, 0x19c4209000000000000000000000000000) :=
(br 119
(br 99 (k 8 16 0x55cbd29aa2a428ca225cd578a87cc8515444eb472aa62875184c5908aa98b312268a47cbd4ed219e899224d0902acdc462d565a4f52d888bd25e90dc62a911129493f5e85dd53b097f432873f9686f2dcc32cc3316c9b1a25a986ab2669ebeeae2aeab4cc96a66fb2fe765acfb4b62211259cfd455ae3f1d27651d4527f4d4cc88a5fd32e7af5085e952932fc88a8c1f94697aaf1625f29485114b6aa29b2d4a53b9898b2b116558b38be458ef2d252a123294c4455af51f3f9193083b8b62ad42c31cc959f648a2ca34482848f555362f90e16d86284828fd644c91294c741c8923c9127c954eaad) (k 8 17 0x8e9524990660adcb313615a87475866d9663382d586589825999ece2fcc9ace8e2cc5ed1c4297a96afe6615a5e93f5ab0cc123ab32aeae2fc558aba397f3fa59fc2a55aa38bf26cab48890ab421d672de4296d54438ae3b96f1d2224c5114eecb474ae7e2cc9116e47cfd2bbd8bfa968711c5736cb319c4ed654467f4728e439566dd9d17b7888a5a49adcdbb1859a3c9d8ff4724c9b28edb2fc96926b799a2c52cce2964ae5b573b90e0b667999310d14cce626cbe5286743a0c4394b4725a4a6ae55d2d2f6671d5b839a9652add5651d1d2b5661dd3319cb75fa8c569161273b594bd5a9366089b2b4a51267d92d52aa4ac9d2a395a9d3056e53c7321d472944ce5abf23d46244a33048ea8e2c8ea56add56f7))
(br 123
(br 95 (k 8 21 0xb723d55242aaa8a9ea3a50e2a94cec11ddca637564d619de3c344c738526a2a3a45532948a2a533b7ce74479315151d484a2be5299d8c47c92128af94a677810a2a2a8ea533b3e8aa24cbe4cc99a4d223f13b90a7a94890cee3a475157094a4d0ae79ad65b91e5342453a589db214cc99ab33d514b4ae23c9331d4a676691e6478bcc854b555454f49fa9690c75154a6767716e485299da1494a2e27f3145d277ca2b6519998ae2a1933264ed346b229499bc8ed264d15e512346532d05a9f58e4c52d68824d6642949f2564c73e4d12a8d13e4c72f89d3489509998a86d13e45a946318ae55b1d36cb1465b9431f5322ddf25ac5d2b5432de52bd) (br 99 (k 8 23 0x1cc2328cb70ea3494aa3a2e5b8cc3f16a4ca669322e632968aa3aaba2e909574c6525366654d579e8ad2468621e6e297314dd33a388759d1714a3ec977714745df669adcb9a6e9356d1e22cab2dca3a2e4388745c662956e8f178c12acb7156698ee39ab42596e49a3c7e16a99a428bc75471225d9434df968f4ac9f7f15a5b9263189b94aad245474745b9268fbfebca3a6e2d78f31e932dc6347e7c698ad4596e26e4b2dd1e5f0f99ba8e8ba666f1524c9532dd33346b2556f25e6427c89ea77475552b50e62224ae9f7595e62a27ac2de5572b33345e3b3f05d45d0e23ab52652628ea1d5c94b2c8ad949bab68ba56a9a8aa1cb4de1766f2f895cb55550d45534f918b21256a1c548bc767f6f) (br 91 (k 7 14 0x8b1cca522e26c854589b5e8ad7cb3e8f1bc0e68313ccbbf88332c6f23ace45c73478d14cc9348cbe22d332665acf465224d1348c14d8852854b3f0a395b219da7e5353f9992193856ca5274ce8a0d2a2c853b49d339e92122d532f4a3a8a94c5e3a4849b22cbd3462b4f) (k 8 16 0x2452b51af4ad2c4c113a6987caacc52f4a92785ea8cc52c4a92f8b515a99a7a94be45ab44a93785897a7ca44691f4b38ee9fa6c49a9e871f25eaac1dd5aa3a3aa33f890aa49524294af494be51ecb1f616455cc4fb3a4ee14c3f32cab9377987e65a1c9e2ae7720cfb50c3b9f6558fcae4dc5587e773387ca56ed1f44d8afcc50e3eb449fbecbe276b99965ec853703bd5c9e2fae66597b1d0ee6597b29a7845cb55f1f2cb2aeb28d145d2b969314b5374f71e1553a6429ea6e8ed5d2d14ccb9f9dc4f4eeb2d3cde4b43493154c844b531769f69512d90a2c549d294af4485459daca5ea5a98a531715d5167632e629ea4694be51ebb))))
(br 99 (br 125 (k 7 15 0x51917370a9cb5692535d4cc94a96a1c56fe47511a39fc5665a1b737b7d5c4b4feaba97170b39f27f56c9ca2a8e112ad2ed5551eba576ae7c89dcb57f55e2e93a3c54d314f65a948349233d476224f52351d113e6ae51e4e4f5314a68b1f2e21d53d316b2264a950e6258d7f50df215b7f51c96a8b718a93d51d555a6233f) (br 105 (k 7 13 0x27ea392759c56966478de5fd1ed68b11956a568e86f1fc3faacbf22d221d5c23e5193eccc2b4fe2acad3aa642b4a51228916e4c95a7528ebfd5d27478ad2448a9d52b978759f84853f47ab4872acb73fb0c28eabdfcfe464ad2ce7e21e5e5fc5c4a4894c92f8ba231f) (k 8 19 0x12755d1728e939fcb9a46075569228e9265db3f2d3066e4dd2d8ba3c2b4c31f4a5478a5498a55b856dcd234dd372f1434b55766c1f61d374396e1bd164988e1766f11c5dcdcb1a3b23478449273748d373f1365297656afc3056a2262e4cc7c988f2a6a429489f9bc3312b474ad9faad732fc2455619ae65f8fb471112de7e26cb796cdd279989eaca8a8ea44cfc4567e311565691550952551333f9155855d5367e5fa3e671e44a55a548e62a48948cb5a20633f1121d4e11881b2d0ea7ca32794c8bf23d574851f25290a66939543109322522348894d8fa1125ba6c691127d1cc8624c89068889d4892433d2a856a6c633f11e1bc5b2ad2323e7e5f8a6cfe6e5163e675ab2d4b))) (br 139 (k 7 17 0x22d2711d9fa9e9788d1fc90a3298ab475474e647c94d554723f1d2b54ad30774c51f0eda62ac8e47c77528d347cbd29aec9b142c317a4864e5da3e23294cb44b6fe13cf65ba5f3b1225696ebd47da6bf1375d9163f9632ed7e8f54cb1aaea5a4efb25a4b576f3) (k 8 17 0xbb3e4cb34cdb1b63f9f28f08f4585d90a4ea1cc3658c3295a73f0f92dc9d9f8689f3771a34709d68cdd7651896a2a99cacf92429b97a294874dd1e2b48f6596f3f698d350c6723ccb10e22511699773726f4f22a770feb71659fd1db625a4852d5d8bd4ed154ae8e9bcfca5a56a379afc968f31194b5a22baed4736e7e338f936d4719ec63e5a651a662ec730e64db6c52cccbf0bb6db0c4cd76fb0a56d9f25eb4ca35bcbc6da7e9084bd3a19d5245b6ccb24297a7ed356890a22872968e4b5112f43b4894a65ad315a34498cacce485466991ecb5f9e72725a2ed9350d112229bb6e7e36c96a8abb4def6b1937518db444a393a96485114bda60b5345761cc7f51e4edb2fc39a4ecb1da7db4d6f1f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x208001004000400000000000000000000000, 0x109c6109400000000000000000000000000) :=
(br 103
(br 132 (k 7 15 0x13146499263290beacb314ad37ba96529672294e54cd7421692a8a324bd179cc345967294bb42177556ecaa9a8e9c8c52865e4edda15342943c56c46296b3994cf428e5bace7a9bc742ca94aa2bf29c5f94ecb9895d45d0dad8add96922ccbf8c8ab94eadaccbf32d319e8a8afd4b28f2f3b53d9bd3497a9aa3a528e862abb294767afb) (br 142 (k 8 15 0x52d4d5fb2f312a25355752d5198dcc3449b29ee62a52965d54a8a7213659c5d333466245d215fd6c3bb0e8b90ea3b8c4c62e2c666635516888771d0c5c95729c9751d864e5a25456930cb94e6662e4a9cacf4556d23c9525c9699a8a95a67a2ddf263569132549f3659898d2c53d9094b50e733710a4a85c9228519c7132c4a96a990ce65933c5498428873899693d084da4c4d98d332cd6e4a54aa386955e369225aa64a92e66afb) (br 157 (k 7 14 0x15745c528bf4895e9ea33730bf5295e7722e1338b90eabcc50d4657e9b18651827a4d6328cc322c90c5d3617358e6276dd5214f5661f28c96a76acc5360d6324cef3716222f0d4c53668a329e9173e57f431461dd5e5c8b7214a35288e2647b28ca65fc7c9b891b449897ebfccd3625d474dd86cb) (k 8 21 0x1e4993e49eca45390a7da2e5a9326895210a469a250ca450be5192ba72976a90a751952994d91748c2fe1638d294ce2e91a6c964e5192a44f50a5babcaa38c908bb4a9332cd7e9b349294bd2345c3890a408712ed522a5329b3987b28c21493aa98a9a9ca26535baa6cfa4bcaeca4f948c4c94e7da6d0e2469ae848ba461c6b545e5f6521697a473d3152236cb317e97922992464bd23b2a528509985a5297a46a35293d5344fecaa6cbc4bd328ca93352169993f97a969eca44656b5f46fa6a52f948c9a8991ed7e90c5d873110b2aa62c5d231514f4f612aba4f5333517e97be662b9))))
(br 117
(br 148 (k 7 15 0x56c5747d47166518b3619b665a5c4bd3157936719666dc5c3155e719967728ec3a2e7f0db51d17578e361936870af58a7a899b636d1759bbc6051d588c348c60c2e7a47d2b90a9c5398610ea7858b16dafc4bcdb98a9e14e5aa12aec2d2336e7a4751729df6474db8993d4bc97c4ddab7) (k 8 18 0x535891e4a929a62d256d5545a57d15216b8da4d34b49535d85859616a8d352353885a2e7092f30d7254d34b2a7697d558a15db2abe9dc2ce18fcc4ed10bb486654930e9a2a6e30b36e4276cf452ada62a9a9eaaa45cdb98ce46593d535523c94d1c4b75ca721525c9511fc954bd32388a73d9825bc2ce12ca62c5cdb98cd4618939d8b730d214edda3b5b630cdb3b6463b457987672c4db8bc34246e145d8a8fa1607559e6e214b598c2e9a2625f49336c7b2deea2a7752eb6260931569434c69b0b9e8536a33d322254b25c94a62acb3976c242de129ca6a61a4656d432cb373ee8e1559ba64142a79eaa416542e05519e8bf4f66f0985860aa539589172d298a645458d185338931a589e48bce5c71d))
(br 119
(br 139 (k 6 11 0x349833b5a45797339272e11659dcd49ba769aa731d2724d5c28eca4536662674d5761662a53091365792a294a72dcb5132e31c662acc949669b5f85496a60b8db731) (br 133 (k 8 16 0x1322cb191466092299524a94dcc42fc9198be42fe63290b3a7eaea929b98d3c3e53b48d292ced6871676babad94a4a5254d36624c4e58c825d322a94e689495acc66aa52624c66a7cae49893126f4950d3f4cd3ba6a52149ba983652e53b166b2a86b3a634d2ca62ca67a27ab772c24535518490994929425b64a5c6e10b799a469d8a726cbb0b7848b79994e5aaccaba3c4ced294d567a16e91cf6b617e5996e9917e5ba154d988a95a5099b848ae5812a58954448c26871d) (k 8 16 0x62adc4267a9ca8699889aec26d265ca73332fc4257699cf49eabea727229f339495363e7af75bc744e63a98a53352528ea7e9b870a3aa7ce51f23f3f4ad33a985f9766294e7baded612abb29cc5afbe44389321d5e2c5665d8af2c48992a589ee9baec5dace3a1ee9b962a5aecaf16262afdc33b0b73dc9cb8e3a70c8c4f576999627b82dd729cccc989f42c672b53445dc263a5356d4744c913998bb84d9484a269ea3b8526638cb14c9a3559485ab84b916a68cc51d9a8af28cf72de46db)))
(br 123
(k 8 15 0xa994b6cb73e451e7294a431723e9ea6ea197e1f276c35292533d4d8bb36d4b3b02cd6f4f36cd1859da8c9f2b948c5a57d24695db57590aca254c546692a892f48d174ee721764d97e5bc666a176579365fcaca125e5bbed1f9495d2ddf2e10a7dd5859ca425b66a32e769785b8dea9a76a38cb2cdb74f1724caa3952d2a89729cccc2be52b59e8db3953d4d4f9485399b91725e26caf9ea6ab725e8bb8ccb7dc744cd268ead6af8a9c75214653d5b9214e45a9a26595e5fbe67610f4717665cec4cdf2b79493b2a6b728e5ba3a4dafce370890a1b4757c4f652b71762de525cceddb13)
(br 125 (k 8 18 0x12e43ca53d12e5a982ed3148b88ea8e931dac368c61c5c8b478a93889560aec24d1e09c2998d2b23d86a322e11e4c962971f276a56a311ebb30586a70ed3865e6091e252ad3062e11a52a6b2929cb13153d3b586af28e4c62e314a761acc345218e8a95266a4bd494853527a909a2b8c765229b3151d210ee31aa72f50c51e2697ccdf213d94a1b132a74f768938badc4762ea390e45d3f18d865989b22cb35185ccbcc33b54e1c28ecbd5ee325e619475396ecb) (br 113 (br 83 (k 6 11 0x2528c95e72976c3232b90a32e4c32961626ca526a54cbcb91e4bf4862f310b16095e2c4bf28ce54c85197e99c48f226d359c8a32bd723953d51e531d) (br 87 (k 7 18 0x1511d454cf66ab2cc55f2734d5b4b91499ad1c9ba1b1310d4d5864d56ae153c61a5e1f467186871dd476dca49489ac6428e33394a5c25c89ecbd294850d89a9eed29e2d7671b6afd3d43438db4be6e3ba8f1d12936e62435c28e9314a6aea395d3b4ef23) (k 8 19 0x9328c30e9e89a3a8f28e4bd0b10ba7a268ed1d1e570e1315227295253d1d4a45fa426d976599373147c5c45947371b6a789bb86162b58648c3856b85a6a76a3a499776da476713670a3b2f29e8ed1c59c5d1e6705895a45b0cb5a5e9b36cb328cce8b9bc51a2e6d8b547d0d3b5177094a4e4794a4994f63a24c4b0e18b8dc735fa267725e8596724cc336d2f3389b475133b83c9666dcc5438b8b69728e9cc569164c9175a9c2c316b4de164c5494ad0d4e5294862e45db74f44d7e7f01ee8639b0d22609362b4955d889aed52262a1b853953c89a9e859b659bb54614a4ca447097289aa57e87))) (br 109 (br 95 (k 7 12 0x4a5372669bc64aba1299a6f512269bd1d3d1065992644c93386a63a9319aa771f16a4592a5b972568a9a0d332cc4192c4b9328716a5994ac33f8834cc87548b3a6ec367c27ae665d8d270b045a2e8fa6a7242ca92490d2e8b94753b3388ca44a9658a94c95ab1) (br 91 (k 7 13 0x28d5310b8497270a0c76976c99852a6a6474cc398fe91a662b9234cd764cdda26a9ddcc634ce3e8f1da23d0d47f0a4751fcd8bb23e7f54c4c89ac65191799a3e85cdc305da2628f9fe16b304b9530b849c2cb) (k 8 20 0xc32cc932ee9caec499375d8ea470b114641aed1e23c63234a989a5642c691f4735989365a5c24cbb4782ee630b59a5717052a8c25ca32c476418a329b0c9347a560a15da3c472a45389a3e12e49c2d1f2c59657166658b13b49347c4996268b2cb34799c5985d9962d9465726e4716667146659665da5d17479bc588568ba46c4d2b2ccc1142919264b95a59a3d760e6bb2c485cdc832cc58c7d2b51842d2e932c5967710b0fac7b045d1cca35989ea330b65913037a7a3e899674714249966658b14bd46770fa549751cc3b1f50d599969716625986670a7c2c934ce6317479fc5989bace1623e9b926a32cc555464a89556952bb47a1c4256647861a4649a3c3ea1268a2eb32a246a3254c4d2b5d989485554f498cd44dd273b8f824e6e8f47c1f63254c4c3fa6ab37684d6328f29f1f4ac54c4d62af))) (k 7 17 0x1470ea5d92114c7349a5c63c3849330d2f7d4d6cea38c31cef63195c49893478a33a9626709998a3a48e127092e7709a9269726ec398894cf49e9e52f25523848b18e8712b54d475c27f0574bd8f4d6ce49b0e59d7b4fe6e15ceea3afc49a468ea6a26c9318251926c3475352b861cc509476be1269f8974dd8731093bea470997a8ea71379792a5f890a5ebb214e525d36b7))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x200001004000400000000000000000000000, 0x189c6109400000000000000000000000000) :=
(br 123
(br 137
(br 118 (k 6 13 0x2acbb23caf2cc7b21c0fa7f23d0e0fa90a6e8f57caf5d973475ac47abe5754d55551505f24c95594a3e579733b1215688f2bd76b7) (k 8 16 0xab2dc294a8a4ea6a6a8e5bce4a3abe5596f2146445966778a92e4f94e6a64cd37af855e569cd44999f35fa39531f647953414854b51cf904bbbd215c9527cccc5c8b990a8f3d2eab2ce56f1d1152a2a09165aa43a954899504a0e2572395654cd419c8b5d344ce3b5157448a6739273411ca2a63b217ccec57c5f96671dad7d51cb714a99ab6aa556ca60539595ca5b69a2bc7da66932768715f4ef663bd895b4a5d0847966bf286d6ab152afaa34729e5797e264fb4cdde7c8b590ade3b2905abbc6f23c3787da3d5f49d1c23d16a09295aced7650d1f23b3b16647d1c499368f9bcce98a48952ab5f8bf51c9b2ec7f21dc61332a4b577a427cc740dea3486829991660ce44798a50aec5d9f654ab56ee1))
(br 112 (k 8 19 0x17656d752d14356c2a44190a33374ad1f232ef5d8ef598b31472f16a479367b24c5195f3b718e31219ed3c90cdd1947db7032a6a49214d4eda182ccf642afce336c56aee571712da4a6a0912c5532dccb124d4b5624858e8f212a54c7423cb72a63b35526d2214bb23eb51a92870ad2a94a1a3ea4a7abfac654d7b59c9345e3b6529aa3cd6522b52b0b73ac75215cbec1168bab563233474757e2fd564dd4315ab36d847cf5434dd5f4bc5a98aef5dc2c287619a91fa09615d67a5b84f6c214853ec2bb2accea3a3a8f16123cc15d95e7709ea86c8a3cc15d95e55a6cbf1755d96ea15493d23ea1a7b412c8853c91d27b2b5c860577b08bbd84e2d8983354f6321df4351c60a8f19214306ba14671176d32b4765315) (br 142 (br 125 (k 8 21 0x1370fa6d16e52a8cb8ad46088ad048138818dc6679965bd844891eb589a52b02a09c5322c4214af2447d296c238a644ce041946d20533711496130432ccf15eb7296c24d7229909ad8533711c89924416aaf4c923712ce6426f57b0b02b896a305711628ab02a0a6732690b7b0b02a8952790b59ec84b2ae2a884b53564471b0d95155045bd45322a4d2244f290e242ad76679962bd6e6082855119d9e5594e5d9466596f6122ab2e244d62a6c67a712b4c15494d3043895a60aa4b22cd4732c5aa6aa3b3c25ab63495eb7295336904d95b5543499d3d6e53c99a6eef2bd66132af2459e28c912bdc6b931edab3a96933b2ae2a0b52a88b5adf2f5454b5053351eaa2ab410ef57d275ee9f2f52caaccee651eda4cd4b51ece5053352d479592f49cef16e67a5e9b1a4732425aabe7b29) (br 158 (k 7 15 0x60dbc672fc08a53a869e5a955a0aa45496a5914f5055154e6433d47b48b359f32991e4a7a824cae453e4e4d94f77aa3391224d97e608ef32ccf2fc914c88716aa1548f2316aaaa290a8259a14599942cddee55c8cf3bc6797e77a6e530b0a8b02a0a6479cc8b51df4f166b0d06d25aca9d3cc2aa6aad057315) (k 8 17 0x5db8d6314c29d4cb325e9cc0c9cbe5330db998b79dc2c5ac4dade5f15296a396b61e6a3048acd4991e48aaa4b9504b6af677ca62e5552d297297c94733c6eea32f81cac284c132c509d4246ead294a5066b391644850a4e6ea52ae4f92a74226693a769ce9495a66a0d544c96aa0cd49aa7375a8849d0a45eeb390b5d28b5bad44d894a4dc693516aa92c2a3b02a892aaabe4bab4b392e5620b942ad2c6ccca3c9d2f4d6cb0d32e228e633cbf5c8f24d5322c5522d2b91e4992a53560454d052116339869f2554b553c2a4b9ce966aad062b37))) (br 147 (k 8 18 0x23cb92fca51967d9495053d4d4a51652d1e452a1729146b9aa9d43ed4a3ed0e5053d4d4a51e5292e452973473ad8c2c90d21b1712cb4ec48c96d5e608592e5462e46d14a5ca8ccf3914a4b5158ba324e54114b2d7c8cf32ddb2b10b3e65a76a7a286a4c5d0b948f98c8b98aab494a925c9f28c8bf458f24a48cbe50b257173f9931547d15534ada3edeca0a7aa4a728c9f2b93686d5b47d25c8b8fab69fc8b9f28cae4a5c696ae52164dd472175547e825a67a45ca0c8d0ba49da48c8ba17413b47da17499685055351ed236d0b2d4fb45e93159a9179c82cd7e6d8bf26dc7174ec6dcbc9aa5aa4c2ced869233b632465495050d2ca76ce5f291) (br 92 (k 8 23 0x3bcbf9ca8f0d1ca56a8e76c5421682a8947a49173b65a3b5179ca7a36c56c2cfb45e4216f0d7c9653143e616e58c90b3b62b4f121455658b9b645521858b751df215ab736dda1db153e521435399df1c6da2e859da506ca8aef472a8e9c82c4ed8bcb4f9217190ea48a570d4569fb326e86a7a8f8db45d0b62486a7a7da33710ad5b9b6ed21af9a7ea476897c35b64e5154862e40ce37c86db94ad85877a168bcb52114654885594c548c34a09db159de7c9b9de8fa1a3b50b4f519122959330d4569f9514d5962e38df22ce163e49ca8f0d1db159de2c156bf1a299ade167199e6d9da8b8ed45d153e52143677811de71a3e2167cadc59b3c86b6ce3a7ddc53d218ba46859da485497c8c52961a396336d10d6da2e464ef43515859f217e67a8f0d4f5394851f3e67763) (br 87 (k 8 17 0x33ced45c7c867acca32adda3bd196d8b350d038bd3c679f2778ed86a2e2072b4e4bb1da6da2e91a7ea46088b9db4f9cafe1d68e45cdb95881c5cdb3b4f91f28aa8f3b488464f6911c448a43bd305767d21a8b8f94bd191765bbb4cf4a4fb0ef59a0717a7a94435416d871cbccf2ddf254cb340e2e435551c65fd1ca4ad27caecad9de54949037c92f51d296d8b350d038b8f93bc5a99e76c3450db6919da94c55179de2c6d9da1cd7350d29485038b8b49f35551c7ca52bb2b6778105ac350377a3e9e8a9a0659be47db3cdb2863eca7a992d4a52159a0717a7ddc2ddf26da525cd3950d2140e2e3e4ad1f2ed33d2345d299ddb433cab2ddf233cab2ddda4bd296d9294352f4e52140e2e22a868ee77b6d230bb86a42f933c50c7386a43174a67763) (k 6 14 0xf94a477855a48723490b45f1222f15b49f294aec85a46819f28bb9477ab486ce450e5a9ca428f9392ee1a94a94455033e5219b9de5267a45cbb5c4994e4f93b61a47c7cc354a91)))))))
(br 125
(br 103 (k 8 17 0x4a4265623e52990c5c479964296a599324acb72ed5e29254c85414f515488911f2752ed374f10da7a9412295cbd4152c95c8515a7ae490a665a8aabb412a26b4d6d3beab8d4553d29697dfd222a29ecbd413b42665f352672925f17958b326d2930c9996ab732d77311477c87ca6a95cdc95ac2a0a523cc5c3e5175bd3e963e4214af5cb1254947b48b55a6636516e52a46a3a5b8d16e43887694719aa8e91d442ed4aa3ca65e21caf2d42d533245339926eb7aeea7881a568730e8e5c65e4a8d36929e97981a3ca67a26e9aa2fa13e5895a45d5727ce34a91533d18f5aabe97ca6421d49507d54d1ccb264b48650d495244b54c997351325cc8d631d0bb147a698a914acada8eb29472dd65a8a531d978becaca396f1d4a67b09) (br 119 (k 8 15 0x57c4f6d64f56744c49ac6a64f50f1d0da999d63ad5729172389573517656915253131273d2bf331134d94a57aec21e7aa78eadc9897284a1a96a4e2dd332ac3bace338934b9354782565284a6ca55ba6ebb0876991e5dac45ba9e3b2f14e29d332c55228248c55335c9314a5f262c8c559665b98a1464b8334d91eb712c5b95e25dad5f0794bd4c5baac5baa6935db84988a0ac49552e2a454f96291d49d310dca59b497dec59bae5317) (br 91 (k 8 22 0x3e4ed0ed5d9d62ed1e23eae33d7c3e4ed379d76f11d3e523719da62976af0a8be5764c50908726caf2eea6b39f290c76522ca99a6aa595ba8a7b1d3adc6474a5424b95398a4743baa62795e47aec2957729315c23ace1262bb76843c74b9425cb2f0e38e976629da7ca461563b98f318631dc7093cafb384d93c6f2bea6bb176759cac50f615d6b48c9b1bccd93ece63cc6e397d3c758ceb79133e69e44d1e0f9545298ea1ca52e463dc67698a529734f177091769498a2ed27131da9a95a84a3aeb97d1c434b791e3aebea390d97c7523718eb5398a12f57d4f23dc747474ad709356350d3e49a9f3472b5db2724e4a85da569e2ed5e4785291d38652bb3aca729e47b8cc515aed908a7aee961314da3a57aed530a5719dad324c8ebae5f172422ed7151e6a226849c2bb32df22bcd332ddb1f) (k 8 18 0x28cc18e96b2f48c86a4628cc13965e4bce5af89ec0d1e9fb0cab2cc4be3a9f9dacb3ac4a53555452c75233b586475a655824da69498624ec4a64b94a5c626ca953c74c50ad15cc371a5262b84336aa94ab59bd2324dc6f912753cebaa881e6d832b4575ad2324dc661bb49aa462b956499212455a60aee5eaf062a3b2f4fd4f698eb314935992f618c15d93f1c676956629772f5388d26d294852f18641aecb314a61976a7478eb45494ab660986b110648a56c515aed22a2b5dad30ed2b492152ad3b4c5909155bcad314ed48982bb57c5d3317626a76cbcf92ad5f1f))))
(br 129
(br 139 (k 7 17 0x9cc745fced2738490a5e2cd6f42da614f214bd9e08f264ad85a9c53b3db60471bd2252a3d2122cb312f53d0e3c9b690a9dc6085529665a8ad54973651a630e345a63aaa95a13548a64b2ab4c30b2167515a264b92a5c75b29c72842a1291394c21c8eacf272c55fcc453a163154716262966af61825c874d8d6ed51d0b6982b6629aa130b5f85958d1d4c55fcc53b385c737) (br 119 (k 8 16 0x29b094e448a4d3b103272e4536625da950d4b5351764f4d31264d6a2bb29aaf8a5a7aa2e3978b395ea09a29396ae32ee7655c8749d770a34b88ebb90e53a4c425464aa5ea516b3567851ac4bb55c7429cb39e9a624eb31fca324ca767c8d3712d1a2b99d859a0c2652ed3aeeb39359ba457f2ee621665389729d7e67a6425429ecabf54533891e42957e67aa4b5a82539a2b98e85dcf45dcc424d6b9ec76130b03a98a5a94b0b4ec9313d47e5e499bd76314bb558b542d3b2edc64255ee1) (br 103 (br 147 (k 8 17 0x971fcaf2d44252d85a769aa322aaa19674742d3b173358e88cd3d731aca7152cb91cf43e535958959e63a09730caf2468e9da6b1d48d0b9ea8c28f3d4ad0d4d63a2e539919f28cac438e7ab98e32c57386a3227aed3950b8f91d30c5194ee395e0caaa1286895a73358e8e5475f2bf10d50d19659432464cc3519a786f53d8757dc623a9ab2c995f93542e3edb0c598b094b49c9cb316589c9cb31a789fa6a9c9cb31719614253128e5fce61b2f) (br 163 (k 6 13 0x4b8f94bd235794a465874f13dad89095297c34a732e9e719352be69b8c4ca425ca733da185cd0458a5f4f95c74a79668f862cf6568cc2486a322968646566358b136d214353d465c73b) (k 8 16 0x15eb521691d3c48e9e50c294db8590d63ca58e9f232ca7918d32a52376d3d0f8725627290b8d0d4652b32e9e0a98ea574f53ddca795b50d2b32d3b053cc4cb858db8e91d4e4bf9dd3f2e474ed4ed35bf9314ec7c9967694e3e4db47d3f0e1974f4aeee970869974f4b9c6958e3bbd7c4f5434acf98ea129d93b394536628cbe50b196598972fca76d9212fca752c74544c598a326594f234ae9f570a89a331ab90ec394e2c773102529b74f5f82a523310a94b94e43c251d65931474a7062a44a7396635771871c75392ee1a26aa718684ac6a7d5c32ddab7dde572f050846a3276a6b8743b4ebb9414d6af3148829e5e2ee1676cc54a29d5e10f2f3e4a0a32a8a625dc2e131f))) (br 95 (k 8 19 0x2a54f3d15198a1a90b8c53a6f1f11f989873512771cec8f852ad72f25eb594e9371be484a6a0cb97aa69fa6e870b998a82a1a7e9b8b94de7a86d3c9b26eaf89997b0d6d26e9fcec1d5699885acbe6a96c9eaa1969729c98aceb0ab64c6aa29ab2cc4f9a78b586c9c65c7ec62e2b92a461be42966e9fc65094855b0b05cc9cc3b5aa6558ad26562498c3ad98759ca705aa1da79eabf2785885c9dc64f493b8e5f1d) (k 8 16 0x1234743f91e28e9e11ea3394975890e9f94f23a60c365ec3186b310b09986a334715e9e9b8871f4c3379199f832d865ccf4329a30d97b6c6d9f24fe161465aa166dcc52d3e454c365ee30a39395554735cdd1376962122ed3164e10ea72c49b8a7a7cbd2b44d865984dcdd134ac8494e95a26c35d8a3a7b370fe53d3d1307f2d54e29d63276d8f94ec4ca32afa6edb098a6f394f5354b52176951535414852d7c85ff3669abe6f8e8a8a6b3144d1d498b1abe35c9d474ddb72f71abc25e9aae486a329ac9c85c25b67c9665d84dca797a6adb2cc97b8c0f7374865e5589aa1d372b5216d9664bd5f49d3525a90d1dc6ed08cd1d0e49be55f1f)))))
(br 124
(br 119 (br 145 (k 3 3 0x464b1c3458a5f1d) (br 91 (k 7 14 0xa51546d13268ad496857b8e3a594979c95a5d894475392b4af2ec4b8d2aa5a8a72eeca2d71a3914a4e45094abb5a9341769b21caf98972708bb89871c4e72849091c7138e9848ea725d8aa26251a271d4a94a44eab292129485fc25132be72426c644eaac5) (k 8 17 0x1225cb3d532ac2ad7ea5a67171767097284c2d13176b293954499ba8c519e85dae9a25d771dd3717f1721d3b434af262a0ae513aa9752d0bb252bf29e5e438a755858a5f3329c58aee2e23a94a32b1146bf6782d775b2b3c8ba7697b8d1f10a4aaab29e291f33cb116289ccc55d94aaca7662fc8cac513d095d22755be9bc5a894cbc952c4bf4d91757895cc5724ccb5255c226f3326694c5e3a244bb2529bc749797f4d18b5d8482b8de972cec3a1c5d9c7771772f12f6b89a4c4b6c62455a44d2d28d76958ada67315a429cab2ccbb4ce630b11798d2451a5f4110b98a772913394929a0c4eaa5548fa16aaa44c525e89946bb8688bb8d3329c56a2651aee3aa5))) (br 137 (k 7 16 0x629da5d96f2f49c6296ebf03d927574dcab9a74716751d5764d0e49abe5e9f837ad6af57c4355f2f2ee3e17f2f9382732f51d27b3947c7af69fa0c5fc744855ead16797a7ebb5bb8c4ddc694857b8e4ec30c321c5d952b771956cb) (k 8 18 0x49d172aaa3afc27e97a4d475f96ecb09131565989ca8ca1a025cc50d4d98755394bbb596ecf098b96ca1db891c5b19689399e5396eb52c65dd94c5a6872cc4e1ae8c329e1bc5724c8755d475794f2f1313851d97adc28f9b60c63978f69da46618c35f9474756f2713b579c2939273856f1f0a32568ea8f2f2c55e4d986cf868a7a7e2ab319ba4ebf17293c7c4364e4bd554fcad98adcb596ecf858852d4a92ec9092a58ab49908b21d624a89ca44b55294e54885ad448b4ca94c8a5254b922c992a4e20e5256ca58a44a956afc1629122ce52a57e5da3c4da3a6197247842ca95aa657e4aa5e51d6b58b3c5697621c954bd0d93897a42d32ecb58e8bb2a5c22ec853953634ca95cade2ee3)))
(br 133
(br 119
(br 142 (br 148 (k 6 14 0x99a776736d910b3e14e5a6ae2b2aa2b6965454e5c8d0ca1d6c39967a7d545f854a1499536ce6dcc4426ca72aab3d) (k 8 22 0x2cdc5414c458d154d90e5055152a8c52b946796e9713171a4459ec2b8a8214e56baca55b899a8941544b116a4ccf75258471164a7ea50d28772a92a28a8a1a829aa5aa364433d478312d5858113571b2a82a8a2abf16e6797e4dd2d51a5533892a28a898ad4a79e9622cea32cae4a2aa8afc5f946952c2438e648cf4b14c93d2c2c894299248b70919a8b349891b596e992c93d0999ea54a522a9eb6c0944db2a7abf26a4cac4d369096568e3454654d429dc64b8a75b97e4b14f48d0eab94e3b9665b97e13141ad935b88a62126a24d6e599b65f8bcab0798a89942879528f42fd4e2de663e9d4999565fab54621a39a4cdb48c50cd43b88e43a2e754884baccab0971e67a51addca1b667abe4b97ea717f171f552b92829fab62fe6e6a4b9644aba7faf2afc12ae9fd0cb4aa2add9e7b09)) (br 114 (k 6 13 0x94cec4b96a2d50e1733d1dd1921ca5518a328536102a30fe79285764f5434a5562d64094a5b942a326d9e146b724d6709) (br 93 (k 7 16 0x4647128c8c8b1cbc54a8c34a56621465bcc69e9b0a946497a973b3d87d504b55195aa514b4fd4198a86b8a6e8c93f505434dea2a494f4c6522767324469595299e83d081b2ad37515451a9451ad69a0e6a3244b0a9a60da6bb090830fa509ecc12b52e2b62e2b471304ae25cce14241936a32b4ee26f09505174788aa32a31c56ae1) (k 8 16 0x27a96ac242932eb25b3b16ae1424539260857594aa76d8851c4a35f95629cc51460e66b558c262927091464ba6d6e0994b946bf2ac7195751b3d222fc52936b719e91338a3294e13ac28d6e6dc241dc875191e38a44eb6316a4b9520d2548f22cae34d53b4ccc50d488c4b323cad3314a50da785a922596d2a48c5548f3314352912919e6286d3d4a214a92d4a30a3548f24ece34ca444c8f228e9254a523d0855397e4b1b6505224f50d4a6d65266a590914c892264b23c885a4a52672ddd64c595605634ec51aeea7a77293a9414352d5c53514f4cd46755cd54245723c93254a768c88bb865224581264b94a62a286bf14ab32de12ad))))
(br 103 (br 142 (k 7 13 0x4a4b9276484b19fa2f0d2a6a5a422fd4b4d52136e7e26abf4844a69ea1a7edb8babf312a65ed53b9b72286e554eca29c84ade7e212b0adf1e6153f54eae5a4b99a8b991cf4394d14fc4c9525ccd67b2707226d6e5299960458a7b414c55245452a67124d49adc4c6ea58927b414c5724f424ac2a6972db13252e2b352ca3a976a5b493d48e1337) (k 8 27 0x1a4792e49b86dd559511554b72cca923cdf56d57462d34ae969aa943651523c93231643b6e2ba948e625753f54d499e845cb5548f25c933319a8b2a83314ee5a2a4b9909375f5632fab6abaa6aca1c94291cc4aea7ea4a9b3d4b45497321cd85255d534d21ccc479262992e53d2932d0f25cc871a56d4947e1227645942becc48baae8fd8ca0a7aa4a434f23f09bfa3291061b4297a7f3b47c2cac38ca434f48842a45724dd1f84dc428ca99b90e4ba2e1a498ca498c6443a2ea94d88fadd4a2a7314f53f2cd1718351a5e9ecdcaec7e124fd1709ea3162908f2439dd86bb04666e9fa6d1f29676465212928ca4248e52c32969e5256d4fd291964ccb3314a1a7a7e5d4998fcf4a0adaa5a9a1674d9ecdd1984830cd32ce129aa5a6050994cf484c7e4ee5)) (br 95 (br 117 (k 8 23 0x8aa1a84cdca4a435f53d2f4fc3c972133355f44c8ea58b6ca548851c7c712653f2dc961b6912c858d24591e4994a4cf550db5ae6e9f93753d3f4beab7f27e25d27276a1a1d3f14a6dcbeaa832aa58896a14b7348e23c9154c9374fd1f266124b5214553d23e389477d186389476722d3b314b125ae34885196f491e4992a4b926e9fa3f09108ab1ec7128c990d23c9328499c5e4b535485154247a30cd338c518e24cc7d274fc9621a96a82852dc7125aa8a12992134d2c88fb4ce31274fdc659c35434cd061463d96f4916f9134471164999e452922b93ad1c294db54d7298949249313c93254861c959ba7aa9b6c8151d2f25e4cdc62a0eab9294a9908b3a631584ab45ba8e08e4b84e1fd1cab0ee8709941946a715651d9e3f6326286853ade7a2647927a58aa5099babe21a84cde8e2a5515053d4a64f1d) (br 113 (k 7 17 0x12745c8b47ca317228c4c8eab55289961d54672625cb32b4a92a69492e6824fd5d9ea1a96a424bca4c9c45a8717b1a444dca76191f4fd3770dc44edc25c84f22d86a78a4a6a96aa30d4f64f470a5255228aa429489969946ad07f2946916a52a2a914c899d491669946262c6aa286a67123c89128d72262b54f52728e531d) (br 105 (k 7 13 0x424954d429f3148931528a32c58626286a44b19d8a30aa5298a912c64e53d3b30cce4a4eb551379dada4bd55505174869e4de124252f4fe7a53e3e93d1c4ed7245dc28484b172b71d4b1a783f92651cdd17618a393ab49f93f4d66e2a61a10eb74ec6b546631d) (k 8 14 0x1626912479465091269b2644c90249ab46192684887569365ba5c49eaa49e3ab1927a39472185946529475092121fd22994b85ba8f3f47d270ec7733ad4419561f8ae5896e53aa4538619de6e4de9ea3a4e4dc9ea9a3ea30939fc5721c67b38adbe830a94992e4ad2c49224e7f21c932e4ea53c8e95b3121298a333f1094192629cb123ccb61cbc8ecdc98a1a488fe29cb161aa659a6f274b8ad26509132b92dca74590914e5ba2e93d8c849c293d1c26662b18c32ce4f5521a94a131d5a8835ccb9d3d2725ea1a336354c5710ea72c420d0ea788729ea6534cd52db)))) (br 91 (k 8 20 0x72c650d29e66e3e9bc9d630a5aa97256cc402e4fe97a0c4752e7b1f50d1972ae229d43b1c2498a4e23e6f1d12f47c7f54ada6094628c7f53cad5284a6aa51952a52b66214a5aa3d3f8e88f13d2f30427a3aa34d853c3f47d0672a3aa314e76aa572e3051c7e128eaec26e8f2ee9e24e8fb787321cfe2ec8f49e7e2629bd3c9bcfc4f8b81cca521cb9a7ab693a3c93a62e3978e5254ed1cc3fa125da946893d84ae63ed31da538e55a80fe7321e5e284b33169e9f93d9ba864f63e4f632e50f24a90ebb0fe1792aad8489fcf54313f36e6e878e84f2552110656cbd36cb26ea39474dd7158cada79b712c8e99c7f66d712b5479f9311acad26e5eeb) (k 8 19 0xa7ae6a1a6edb0b39f8d641a5ed329e8483fd3d5f4fd379392721a8ba8e9bd3c0f36752ca336cff5f4fc52a3dc61c73115a52851d546751cad719cb274265e5581fdb7275984c8ce9723cad12760b8ca36186190e84a3cad5d8e536c5dd473fb3e479239fa5f3d435316584368e56d3d171173fcdc4dcff5f23a33ae2a393256cfdd6a715a1d74712441a6484a4ee51d693ab5b639566424ad5d85d8d3091f5971f)))))
(br 137
(k 7 15 0xb197ce4b91d63bd623bd764e5c71d24ec32665f9725bb8447d525cbb42ecb753463d772f4edde25648b15154ec935f9965752b6992f2831522b294ec5fa3e1ec8f77a4c4b9335ba8e9f8878f84aadd6a4889157aedb6176db6181b651aed472b4935bcbd2730c6dc7ccb0ad5bbaddb09)
(br 132
(br 119 (br 142 (k 7 13 0x50cb31b76712a55add2f1b6598bf4f52f2c675b6d3b498eb2b4d33a86da4cff3314356d0a4a9ca528e52969e95ca447a662553db49225a8a8cbc671b649d9ca74dd4650ca1cf50d4dd6e2955abb286b0a82546569b8b71b7671416d96f432a6b39ec54978518f6db644b2a2b754be9e2732f63cbfada6e50561286562dcdb4ec48ace7acf) (k 8 16 0x5da578f13d5da676312b8aa665b1395b9512ddb6073229772dd67b1a6ebb3165e436be4550d1772fa9b844f57699852aedc34d16a488db998db8f98b3b27a59a9a4f56553672b888a94adb5b53d9595a72ca45057127ab296a28d8b391518aa7b2b1465296e28ca12dd3b49b9428c7b4b96e9baee5e0992a4819eab68fa62e52bab6a7b2b16ebb94b3c4c5434e549b2949ad89ca835d4c5435b6529994f50d370bb5b9b6bed0456a57295262a29cc533c30692a0aed3986897cccb6ab6394db98ca69b17)) (br 109 (k 8 17 0x52a9ccb147474bb53835c54bb29e56af13330e5e4c5191a72f4983f95e5496f2f53afc5797e4f547187254ab4be7a86c74a3a3a9ca632353872a8e9ccf65227a86a86a7ce49151d2b2bddb27052c353d1cb1927a32a8e8ce2c4650e2b96eb33161d966472ae530b34c50d466de3eb0a77a78989ca8ed3d4e25f4f13197a1b731ca9cca51d5f848e2cb312772a7331098cbdcb194359627b1d28f2915eb1cbe56cf14d52d47b3899a2b314a57e51d393b449eca949db31a79334569229cbb454ed0bf3462a94a7276cc68647529262a4c54ed22a99106c195c5c5d96e595751dc348f622cf49ca574154dda1465a90ebb3b4b316ea3a4ecf069acd225dabc49afe76505531cb5d5b44c5ca9cd965227a8a9dab733cbf07f3b4bb51d6f8f29e5f1f) (k 6 11 0x68a928ecdc834ac4ed2f48d1d9badca723a535494c55f4ad4fb38b797c5c76a8297a529b96653c7c2dd8a8aa3abf)))
(br 119 (k 7 17 0x20d391c7274c499ced4d1399dd04245c64994e58ab69998a244ea5d9339cc5c314b947e763155b1224daed399893993cbc2e6725db3c4cd4f45c75b19175048a94aa914d30692591e5195db8424d5b29d33316c667c8c4cd5b3089917254cceca53c6dace9cccea2172cf3a8a92d45ca725a95333538a8a67392e4a95882c6b699aa3392a5762caa8962991e4d2b8a5066ac2ce5c71d) (br 117 (k 7 12 0x4e51d069164794e4994a876abd4f6d8a0a6453b05631716730ca3475230feafa9edb539474e51d5bc9ca3ac69589cac53338e3a6dafca0a9e5f94e26b6925ca392f39485411419c93254cedda196bf4adc31f) (br 105 (k 6 11 0x76a828724c2eddab72fd231273856f17256cf0b1546722c4f31d1154ce2e9396e176b31dc76a3d9e33caf2c5155f8999a276ced4f49e3edb) (br 103 (k 6 11 0xbf162c32944ae5e90962af09cd1c5fc9e3a97a8ca91764e4bb2565d9674f579399883e8aa3494b4714a98ce52b938c6aa258ce63a11aaf8de42a9cb726572db) (br 101 (k 5 8 0x4754f271865bb8c264aa89a68ad45b94e976dafd1f) (br 97 (k 6 13 0x53d2b0992468ea8d4f2704b53b97c6497ce54930457e5e91a6497a433f57b8c10aaf24dc222b194d4e1162999c3371325894f276dafc524b98a870afe660ff474cd4e4e5761224cafdc717) (k 8 18 0xa3a763dbb4afa62b19199d854bb4a09dab77089ca3298bb64f2f24f232725896993c74a38774fd1d4ae5e91a9c2dcbbb38a92ec91979631704bcb79cabd199d8b7708ed93c7c5983851d53d5ee31263596f374ae5e4bd4e12f5c90ea31a258a9e272e353d434dddaaf07f50d4a2cd5e9714fa38e34dcb329e728eade4e2673926476a2a70adc52a3aa72e44ae2a5897629cb376abe2e23c4e4bb9dabc53d2b57ae422ced57b845266a9dc9ca78fb6c2c5222a54a2dc4296f17708991e5398e8384d23c9728ca14c6aa258ce48c972351c23f23a9da327092442a327094c71a2a589164b974719628f99c47cfe4592e8f0394d63249d313fa644baddb6bf))))))))))))))
private theorem closedC4 : ClosedState 0 238 (0x200001004000400000000000000000000000, 0x109c6109400000000000000000000000000) :=
  (br 135 closedC4_1 closedC4_2)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,false),(124,true),(134,false)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,true),(136,false),(124,false),(118,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,true),(117,false),(137,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1.result

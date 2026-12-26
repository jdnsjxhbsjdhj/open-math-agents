import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H4.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x41001004400000000000000000000000000, 0x1c4009000000000000000000000000000) :=
(br 139
(br 131 (k 6 15 0x34cd72869f8beaf5652571f153759365599e61cee8ab09334ec69d0d85a0a5b2f12d5254175a362ed1b6792d5254169d2c5d98e2b4bb69afc69952b0aca3acc334e92e9) (br 123 (k 6 12 0xa4c2d5b4ed5736c678c75872654d2336cf60fb49516fe15f8b164c559ed64ee5eabcacb2a764295e55d3b52657431435d8bb9191d6d896a832f64d895fd4369c7c4c54969a462dd5785a3ae9) (k 8 14 0x12b292a9cc48eba45f92d2b5112d5d24cc43acc9b959432cc97ccd7625ae952d2b61852ed65b6e2a0d2459abd118d830cc744692e94a54191b5c5fa9697a5674b4c9ba36aba7695876acc631cca72ee3e1a73735c69d3c999a71f28a63ced98a532b9788fcbcf25ccb0cb53b28246a231f53ca9d244a622b0aaed3a5f2ba59474dd5d4ed4f0b7b885baa4a2488b5348c32449d40aca4ad3b88d2429da64d9664e9492256e62cb51d74bac2d4a90d75ac4499dc6928e89797ea18774eefe832864d9d4a18bfb1afe91166346862bd7ebb0ee2cd5e96b5e62112578ee50da25faec599a6a1d1c54b5d1d8f91f5753b2ae8fa774515e5ea23292c2b6c749dcb429ced2f8af47cea57d1f3b4929dd2656db)))
(br 104
(br 142 (k 5 8 0xcf5146399efb18e53bac54543758eb304916d99e5fa5b1f) (k 8 16 0x4ac3b8a950dee27d6f1f2fd270a363895a1d1b678bf83893a36fb899434c45b9435d97f1313b2bcbd5dcac5b99e63bec9d99e2f4ad5bb2dee0a950e56f746d1349db675ca4948bb50d3330cb1a4e99a9695b2e0e1275796edb31ca3898544fe4d952545654b632a1abca8abe8c986a1c1c448634092256b1dd62c6a9a7eb8ced4351c54a872b2868fa56db7bcbc28624552bb0eebfa6c4d95ea323edb49c8991ea4a862b63eb77b99667a3609b2a5435d99e5bbdca2a531336df623f474dca74a4c775c8c36d6e49df675896a771328c2b65e35a2651b2ceb6394728c9dab43793150d1ea7a5ebb29c4fd2649d2f4aed64c6facb17695b6c98a26b77b9272dc4da5693b6cc70912f4a7baa869496ef75f87bcacc712d32c774eaec25e91cacbb5194ebd09d5daa42d73f54ca9cae6291965a4a459f0b))
(br 109
(br 123 (k 7 15 0xa19972f42d3b16b54d29474de4fc9e1773f2f923bf865a635134cd717a9dd0e5e14f43234a926d27578b52ed3f2b13f4b64693a3a9da5235e86988b563d7f28c9f95bec4be56a392b9d93b7d895a8aaf2573b0a9cad252d91a4f2524a8e87f2352734cee2832f2e33b47512276bb25ed725e69c76e62d6a1ceced2864ecbca8a5aa2c76571f) (k 8 18 0x50d1949485cac85c4c0bf98a668cd1cbb476169d89f9470b2be5607f27e8e8ebee464ed2350450e76a0a5285d1c42cbfa3d5e264ad1342dd6c72666997627f2b50d19639435b842e5655e8e112a95db1c9f0b4c6543a3aaeaf0bd2bd76a3ade2618e51d6f13918ab2bc8f25647a5c9f2ddd61532b17f1944cb78dcbc44c9fbee8e42c85afcaf4453b958b0d058d54d2b51cfb4f8fb8ec9c2232ba8a52a4a8250549989234bd318ca4a2bea3a8aa1cbcaeae25485bdc65f4128a96a832324ea1ca6262ad8357c65a5b294744fd6a46923117d8599772b4cc94c4c3fc6caba2296cbdd6d724e99a5e35d71a0a8e76a4a28e5fade762a4a711a3188f29d52bb2cc389238c94e29c9f54ad42a58ed32f5d62dcd728aa0a242ea89a0ab23ba4b8515e6bdcca1a4ebf898cb16a21d52268ae308d63fb1c939a6a72ddf71f))
(br 99
(br 123 (br 164 (k 5 10 0xcb165ddb1e1ae95a8f952bd419b98d3b565bcc8c51ced48e6e9d8bf95a630b) (k 8 17 0x11d2a698a4a8111db0af2b6a62a38bb5fcd751d1d42ecea92fea3a3a5451d25e8ed86a6bd282969595475a5053151c7d8d75199669d9d524757f51c9b907b0d4d7b8f0ad35e8663c87a0e645063a48d3794a4a97e1450576bf9aea3a3a44e161525e90298aec42d0ead29e9dc7547a9decad956659f62cf29898a8cdd3b51d2f85dc44a5455fd5a4a51f3b52f42ee20aa3289346aa465936ad1523a8fa16502bd5d8ad25f4f2fd61a385d93655c8ccb3edaf5d282d992f4a52547f32b291342ee244dae44efe16d91a63132fe8e4dd4f8ecfc225526286ba3ee150c5395ad326cc5171565bb9d95e6597a96f44b62ba40952acced1f4b44a552d691fc2903a51574b561919959793b32e53bb3886595669cbc579f65e997290939493176cec69c750e5ccaf55c94a4b3b32d2d9b894ad72f5fc5f28649cfcbf33e172b)) (br 131 (k 7 15 0x15a5d9ae4de5729504acaeaa2aba665b3595762b73334d51576fe6b8c334c34ebb1328aa0ccee22ce8f9455671aad226568b69bdc491a9865986a9a6620dc4a1b5c61dfe7e2769fa865b2e68fa767118ac5cde572f5249597628aa1cbd414a626698d3afafc8faa2968ad2d6222e351595594652d44676e9) (br 117 (k 7 17 0x4a65698d1d3709fb3a871f0d39bc2c6992650d0e5594f50caecdd1991919a989da228fa6ebb1524cca65628f3750e172f04993e55aeca0ab2ad35d472f6b3a337113ea3d4d2b9796754ca9aed3751cd74ae4651cd74ae5254d4785c4c95a6e2ae8cc4d3356d375454348c5dcae5e22695cbea6293232ce8e2572f9d89590230ab49123622257454b63ae9) (k 8 17 0x25f7109f97a777f49c5ea774728f2b113a38964ee5e939134acea56a3a28cbf17648ae22774556d5150e572f25e95d5c5c52b8983d1c50e5fcfc95c9d1d65c2c28d594fd2f959768eb3c28cbb24e5e61a8e25e93a7eab919475757115e65a6f2b94b5c4fa8e55a464bd3f6baa71f106598b769895a4f0b47529ac9274c529113114772247493ca50bc191d446ea2f5494ed1105f919565b9a69dd3cbda6693a7c918b78ec7c54a4e526b28f5189fa67372ed3151d2728e6bc8c51eba92ca6262d4ad0a9a395a5454552657234ec1336d4ad6196c75d2fb))))
(br 89 (k 6 13 0x16e5f855c9c93adf37147574fc4696a5ea7ebb20c55e569f9d31d67c2c2ecd38f96e44469976c1a1d75177592228eba59efb0ab91a8294b5c5256b2ad138f9aeeb) (br 94 (br 117 (k 6 11 0x1434c4438c52b66e4dcac5698a4dadc8996e9f29c5055397a6688899968bb51e522b3294b656a4c1c4393e13143abe5683923a494f1f) (k 8 17 0x222bf1768e8c89f46b164c59596b445234ae924ac2a65e51aee62246bb8cb3c8e996b71335da3628b2f4b470d0549133290c3939766296e70c45970712b4196e264b75f92d46d2954c574bf94ab2b0a2296cad4983b4c5d8b747cbf28e70c1d2b698bf85c4c4dca756e469799d5e652a792fa192f1a729838cb48e3e4dc11e5ba86bb2ae471347e7e5e48fab5671975b53d1350d07226a1a0f61a98cea52a1d452d2d2ac9646157194a5aa88b2b4ea494a5aba923ae8519e4a9a8ad39125e4bea291ab296865d9e3b61959474acb749d432565395657937a092b5659e5bc8d6541e92f719e9396e2369fca4a74dcb747d2747493c2d0e24f59ba84c8f2cf29d2713693add07a592b49c60ad25a8939b5524cca54108f50d765694e5596f230bb2aca795c75ee23ef72accb49ca730cb7518f727d2747d3f30e26fb)) (br 149 (br 79 (k 6 12 0x99a3e3e98acb30c9795ed70cf5595a35c9b629825f8a2c7c3b647494b576315a6f70a349caf32d2d6b9ee69c4c2ecc333cd788a7635cc391a52fb0b532cbb5794e2ecb58f889ad5aeeb) (br 64 (k 5 10 0x1eebf30ceb35c53932cf098a44b57ba0e2d5ae29c97759a62ed9ea9) (k 8 19 0xcb444af304a29d614f33232b53aee23116a5d92d5595eae9142247983a36758c333e161e4c1768af3ae474916734cc12d5577ba3689a16122f72bca7659f6196af25ca7758c128cfb146ab1f687235ae1ae48b14af2d4cb29d9ea922270a763229dd6652475ee91a3648e267d85ab3e16758a71d693982699eeaf0e1498895590ed718a2bd4ecf54964678bf34ccb7ba268d9f66b8af4453b839d635cd332c4a58a5d96acf09dc1e8aaf1235792e6bbad526316a628cf34cc3558c35694e23a85a4c851a73b524cb5f8cf1d691a7629e1624d3b94b1467ad4ad549b41e62270a769491d2a7297ba468d8d78993b48df64fcb52ecc33eccf859d602f59ca35d95ef733c4bd297ba4e4bd1d6ba46cb34d1b1ae69c4c46e52fb1ae53bac31596679a693c2d5277))) (k 7 13 0x99bac6b94e8f99e7495f4ed377582adae637bc8c4c5ee9389baed9f0b0fa62897c4dae44cbb8fa46678bb44dee2263cc8d3b19e6b8f3117d812665cbced48e26d70d7475962764f32d9f19c4be76a1a4665a4576f7096996bb7b88eb2d6f0b163476168d9ae8fb3c658f73a51391a763dccf85bed533f))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x40000001001004400000000000000000000000000, 0x444401c4409000000000000000000000000000) :=
(br 148
(br 152
(k 8 16 0xa79556556995abb0f1b6b3cfd472ceb290b170db87857d26d734c6bb162634ccb2caaea64b512ac10cb5ba9ea88fe46b45ee16edb52d13315d75705fce268e7752d284aea5a5314c1dcb4214af918a52d74a793656aa4bd1846a52a5e952c12f6d2b46f229e4d95a38aa4bd1872212a42dcc4ab2c60af4d1b48674ad5497b91a88eb352c8d8c3896a5494abb17eb3a2f0f2a2d7b2cbc7ba2e63d6745ec65696d14ab5da6561ee89b2cea952af305af430595495a608710f4214d154932591a2ad12856aa7934d)
(br 131
(br 137 (k 7 15 0x52be4d104b69af45296b654ec91b2c579765595a54c8d54936555675babea1a4ca38c7499fc6a5a503157e14b4d552a0f95796e8d3c89f428c734d4a5e8c4b2271349176086bd4c3554b144990a54d2b345962d5b95e591b2a76890951f48523489264b57caa6304995e9a22469b34e56f7) (k 8 14 0xd355c4999e62d4d5d2868f8fe62aaf3f1765295b2b27e314bb95aba71286645859589daa571346aa1769fbecd71f6cb256a3b4ece8730a6465654d3fa192b3233f346b64ed71346aa3455dce8d72765bb2c2ed6ea3b4c47da717b3a54a8a8226479564b25cd1f2d2d3504e229da250d7f4fd171a7672b2528b3b4d26a391f32d3ba8cac759f74fc89174ad51133b98d35457b95a3f85d494334cbdade879d64ada68727695a3ea196d4dce8bd32f6747d4315d5da8ed329ef32f17358e5633cb757d96618224a72583e1a99f2b698bb30ccf9d8bb30cb49761ab4e86bf060b85332349b95a9e14a60b449d97ac733cd77d93b1b9676a24dcac959f7430ace756395c8d762d55912a5a9f25eadc7f26d9622c56b1cf92f5a6f7))
(br 125
(k 8 19 0x6d92bb5c3d5f33cf74fd4d0d795cbd432461a39d958cecae5e4be26ad90f53d5ba686dbdcb716f2fa1af45b9aeb698e7b86bbe4c75745d4fc85a5e2edcc85b6d23a792f35e86ad8f754d0b4cd43aa8a7cbd936254d3233956c9c95b43dc897be47bb6d5d5ed3fceb2c9785e9b66bcbd23294b3a7e34dac85a793fad8f74bcd74e6876521e5b99e2735554d674adee9f8679ef2b97a873b28e33e564ada26d97161491cacdb07b5ba56d19ca7f1f)
(br 143
(br 161 (k 6 9 0xdb24d0b1b689ab27b97c45d3f7ba162edb66badc48dee698f76d9ae75d444ad537ba16758f76d953bcb3b3b) (br 151 (k 7 17 0x283932dd67544a0ae2a890419f0b35cf795aa63ad0b6d99f25e2f910eb3de56a9a2eae9c475b4442d6e6d967ac967a89a1aef6436d1234ab1b4c87314e12570bc89a3cd153c290b36ece42d67a8abbc117a4cb1aa88e2688c745c4caf4d136f0ba92fe5754f55d595465634cf7569af9d1ae759133ada6708bb2b61779) (k 8 21 0x3451733c48dee8799e6b94b6dadc67b2c1b689347b2a3171cab72eaab2e2aca2dd6743c56c2ef234cc52570be69677155b10b5ba1eb3de7825957121779d48db2e2bdacaa9c4c6dbdca9d9eda2bfaf56d77aad5c22f79698fe879c2628b743d6742ca8acb91ab9655e7522ef57aa8e1c2eec255a569abe629c21a670a1779556afb115f7b9ae7583b86a51b4db6679670d342c923e996b3de4bbd548595bb9a7e5e68f91abe9c5deaa9f8db33d3f59e1e6ba579d11757d0ba585bc2ece42db62250b898d145c449a31359c69b6e739319120b526a4521b679bc8a230841349c24c867adc8d689133dc4ac825fe442916d5eb224cea45298270952d4ae65697f7906badd514a952711d667b46af8915944d4b758bb7b8c2aaeb7544a96d99f7f)))
(br 161 (k 6 12 0x2c6cb4fd5753c29cbf5e90a36d5e42d2f36d96556ae31c6dabcbf55676f725eab9aeeb2ae6bc5c1969daec68a2ead7b8ad979af13) (br 167 (k 6 11 0x63c3457b6b1d7391a685a1e75a46cb2169790b6dad691d5c9797e639a6658cb448af2dcbf28ec732d0f629178590b0b52b4b21a91eaaadca551def13) (br 170 (k 6 15 0xabb593665bdcd336c2bed6d71ee699ae6de247bd5d4715757dae2aed7a39a62ae5abe5534adef1325663a7699bac63ccf55e570b0db44eaf17) (br 173 (k 5 11 0x679b636daeabc3d3f51d173ac3859187ce48ba1e3156555daf13) (br 149 (k 8 19 0x55c9d959217714feaec9d9c97dcc36cf7b3ad2591a5a89f4a8acca8ad2b8b5ca58db565a1ae967a8854aee68d655dabe758921e91a2e899ee6ddfc55d73ae8c1dcd2342ea25ccbd346b2bf959b3dac5ad2f5057faeb125457f62723a91a668ce48ba7e58d17c793f659935dd3f51ee66257731e2ce2c7b9b675a26d7226b30d72fe26c518f4ff224ff0f67ab8c5acef736cebbf8f73ad0f0dbabc5e736d1d67bad64fc859ee6bcbee67043c933a96457a2c70f07d08c472b2c5859a66d9ae899d72f1aeb39a6f764d96c48eb3defe1d68bb157b22ed33867385) (k 7 14 0x22ebb43cd72cebd973b8973b2ad2c4a73912cf7f1537ba1e6b8d752d0f6592f57cd72be62c3ee78532e62af685b0a3dd3668869a172f28ef718b0f35ee77915d42eaeb7abe7bb0abd8bd2bc56d5e2eb390f2ce6bbdd17a99179994d5fcb59d66d8faa6d5ca9dce8f6d))))))))))
(br 139
(br 98 (k 8 16 0x13325f1f2269792e4dda94ec99a6f134bd8e4cd1f5fc0d0b0bd4f89f9da3e23e4b0d57e579654cc5fc7e0e296a4a731f4ed3748d478182454a3bafca785b4d0f2568f86b2574725d3126229d07a396f674a91f48d3f4c507c894f56d2b47f0647d0f15e5396e839dc549894a8d45391252984ae97a8d54e9647c8343d2b978bb51cb741d2b89bac4296531f475791314eeb8f8a981b5c3c8662089e5b8a92e8915f883a637d2169be856b2de5ecf266a7850d23b09895f73b3b2f455d5c4cefa27cbf2bed691d26561577d48c18a945fade3e47d4929236a4662f7) (br 68 (k 8 17 0x4cccf3dd0b1a68590f678699c285cad4950def3b2b68590ba492b7b9dc85a8e41d9e7bb42852322330756e76a1a162173b89d944acdb4bdee6792b85d5c2fcdb99869c4d6736e8e4de164bd9e7bc0c4cd76156c79199e2572f59d4b2fc42902bf93e6395750ea64697f55cbf3bbdda613e1dd7e63b4e2614e4a9525baedae27633e5e95b4d5750e1615a5a9245f59e0613ebb25cd729cd334434a2630a5ec72d5d61a6bf304992d4a9286a72dca0a32a4ae2caaca19282ca914a1a1c5b90e5391e559a25f90a639226088d54de495c2db71f) (br 178 (k 8 19 0xa1a32db35d0740d3b2724f9ae40ca7a32839a28d232839a37f54c5e92252984b5143a7a0e8c9a23911e4b935771f1199c91330cc734cd72fe624c5412326897f3955d078fd1c8397e35c6ba768fc4c6bd2d2f07268b6ca3afc23cd726cd1549664b96a52ad2a99345c4f95297a615dccc35cbf989192f66656cd753e8e2868cb2a3ba9edb4bcc72fcd335e3e34ceb83a9c17a5f8ee8faee6299a7697b1a47d8d48875a3f314ed33a391f51d3b4cee287c2c214af98a761a71329d4950e469794f344bf8fbdc42e9248cb3cce0e9896153d4942d31979eecf) (br 188 (k 8 16 0x34ceb35e5e346266dc7c18675c4d7a6d90b47276a48b4c4cdb54e068fccc4ba1e36d8f0b16e69a6698855ab54f3463ef714a5e9522a4664dc9e2e90753d3135d37979eecf2869990b4ce5e7b94d6da9c988bf2dc48b6cd78f8b7385192168e40cbd1b71f99889bacdb858db3acd7538a1a0670c7c85cc5ee6798498a925f430e25718f83092abd40c18712beae31f2168e1f24ac0d714ed4947e662dcc71d66d986164bcdb1b66b9854e34d3315a5f9a31f525317b8944c4bd40e8ea48af176a523c978f91f9989731cbf40c4649b468eedb184879ae160a5699b71f14b137b854cbca514abf3dd9e10aa93047cdd4b8e454e4d) (k 8 15 0x1371b66b8b8b12a0a348f25d771f08d23ca525c95b6cbf5dd1c44cdb2fd76a9ccc4bd2b3b90f358b0a93713e4b0d351aa9c2c4ad414e5336da5e4cd7ea718b59d5550e562869194abb44d0336e3ef713335d1f979eecf26e0b329576db41c559224cb5c5dbae3e1c28c89a5eaee8e5c5614ecb0af6663acd723f335388cc0e16678e150cb73dccf1d6a39ee679434cd37859c2bd12f50db689a0e75a162adee67c7c759ee67a175709ba867f385198fa8e50d19386667b99e85c0f4261)))))
(br 140
(k 8 18 0x12b3ad0315e87c7c47ca795aa632ca88e95668e4ad398fa66c72be069f96e23f595d54b678c5524292b2dd606a3206e952dae14f1f40db612ac2aa6596935952c81ba60e51d5b4dd0789c8ca399e8f923839ae47d0341d23535d687b842569ddd54355e3e16b32e56a3afe6e47d375b85db52a4cdc535773f0acdd5578f97e3167f2b2ce95a7ea6aaf47638accac98a662f48995b6ceb879032a2629132b2d6308a95de348fa7e8316b56656a99599fc3d9f0b)
(br 145
(br 98
(br 164 (k 7 15 0xe91d2baa5f950f747eea25691979d21ee97cad39122d7be86bdf5526098d5f513b90b73dd7629caf56c53bde569c9a495a3e3dd915d54b47c6bbeb847b9ae4bcf7dc8f7244979673934d943dd1f5d8f7584c14f9ae47d5b95d6435cf23ecc74dd12f9) (k 8 17 0x579e471304911568929433caf489594e5613caf433cfb35d0f4891260a7c89ab221e6d16489954ac9a4795eaa4295567099e1e57a1f6bd33c5b1c4893053e2f50b54d4c85a1eb31ee758491535122d562b35d1f6a9678952cdc24e445aa3611529b916a8967412c2a8d657a2baac95dc4e748393e87d86772b09f35d6d8392f3a589a78e10e2e095274e2445a76c4d847bce474ac359958b29c244ce5511d2c8aa3598f874b0789327590d72beb2c49247097b511ee8b13f3b9bc0cb0af2b9ada51ca730c97b5d0f0635cd3b2f57669bde5641d0fa7a868586bbdd0742e6e256a331df64ed414e454d657922626294ab1a6a998be4254853e4bd3c8d21565b8de4f96695389c13a56132b915492f43d133a4f74893747c774ad6153c424bd7964495d64b33f))
(br 68
(k 8 22 0xd1654f91236518d2b55236965ae8174b521522c6aa459574d118e95288cf409955f5c22ace14edf379103204d161440d4d5d5f4f9bcea43e996216f964c8b81aca2ac568adbad34cf204e13e6f3a12ca654a1e84e1bce44bcaa6b6a56688d1b29337ca9b3913b9ba5689a3e3e56e2579d1d3610b78f9ee9999f856990344ccb5949bb065499e5bc7eda615c3412b6beabeae97d3dc9ca86db2be16cbc95dc93b33d024ad39348a352cf7124b722d7d7090b7c8574a2349031f4cccf42ecb4930a7c8b2cbd9109a2edd4db3a5526889daecd10eeb732d2a10247ad652b1cc34c86d3a4455a9411142ea0474aa470a82951ee70d255a2ca812cbb92cba1264c2d075351)
(br 168 (br 86 (k 6 10 0x11f32caf28698af4b317653a162edef2b1eed10e95d8e98f8bb345ee47d4f85c0cc89ee74a5f3f0f2528f7409c349) (br 212 (k 6 12 0x13153d6141c57d3b549a38950420f0354d2b4a8da505a12670a5057a6898454eca21e4a9b6a9c49a22532b49) (k 8 16 0x52468871205075496abb29e29cbb59531b1a7c539a16793e27c8130c8e344a53091f50cc357a632b0e995a3e83a630f132a09c2548bd104714095968854e85f3470bb2bd525ab5c0d1bea8eace456117bacb1ea0ae7855b65621667aa48115240af46db44b9987858186b9672b53ca7bec7ba17377c9a16445ae8274db4a1de6a65959530cf93844bda5beacacaa04d1a4e34214bca928d54902585313a5325a9a23085cd475e986791493ca34b292a81095468c2d10a4934411451a228ba4a94959502a90bd30ec274a64b5c6814205768589bac2988c3951f2709325ae854d505659784ae14d126ea1a0f7928791ac9474ad0354dd22ed033eca742db635c205654a9a25a97abb34dee3727c9c2989a240e5440d96923d))) (br 178 (k 8 18 0x41c2dee6a78d6839a31f2623463ea3a9c57d3b2ad2a2ad3b5349b549076085912a79244a95e82c8f25ea547a2e8f9524a952aec579a22be55a554d1361eaf45d12a7ca957626cd76085ed74aebe5534fd6ef71ee6394d5b94fa3a1f0b0da68931aea7e58ca963cb342e92cf2621dd4f41cd18f90720f1f538a930449107488f22623d40af45d2d44d85238a957609bbca72b0af4bca635d11a3cd245a94ad17b88f9eebb1ee9129f4743e163914953d319995340d5d41ca99f74f3463e50cd72dcd37b8a7d1d0f858bd524a93459e111314e55909b5ede46797b91a98afa9b536894f58507819432869b2274f344a7a86879af9d5867e44d073edf242c5e85d5496a52881164d12a51a3caed3935e924d20e6894d58c71af89cd4cf920ea7b135d4fd6e2fe6da726bbdc68a0e9cc7e8621e771f34f5861661) (br 188 (br 48 (k 6 10 0xf90b353ea6aea7e7cadc488529dd768793f40d5b0b15d9d90ba69f3430ad9ba9ea18bec0d3f8fa0ee1) (br 18 (k 6 15 0x5d12445154a50ee6d23435292ae87f29cf73694a46892ad2e6a7a0e3685ea929156964528bd1ee9dd255a5246a790f2d115a689c4428e2c11c2344f99d8a9a68569e4549b57a4d) (k 8 19 0x4fd0f4c45f5955ea76708bd2cd0336cd135c7c4fcd14ec7d1263f4726e2a4b72fabd6553b3863e5b4e134e6615a839a23eaf68ebb10f979466d9d2a7056b4d435b57a5296a5b9d2294ad708ad294f2575033e4e250c52adda21c4b521582f70f73e4b7c693fb19612b54fa3a1f0b03a2054a429c24684dada85af5222056a41d0342d0f17687a8e35548e226ca968b3c8fa7626685d346bb3c59b86a619ea934c9b42e06216a1d6451385b915b895f67e17fbda8685d64e12b3b93729d9c2ad35d39a493b2f5f24d0b22495a528ba3e8f9388f2136852940faaf27d7a1546d5494a56a44214ad549222b57a529596569279206ae9f271122528fad13047211))) (k 8 16 0x14d625590bd3e5a1506563de0761189b0ea495ba41c441346b2d48c3534adb08d32dce1a0e1465ce10e268d6539c2d4c4ad5b50eb230a81d66c39127255d5f408cf95b1f3dd3342eb2103597088115e569e4c10c699a1657aa4e1dc9f3490db3a73a9c82ad5f899b6689d389b6b0a51d0b33d332074db08cf2dce1a0b2212b892ba95a06265f3612169c9c229164b096e14d04569612b6be32cbac7e16a196f312068f96ea1b4742104d113747d1a70a170328298be447e872be49853f))))))
(br 143
(br 133 (k 8 21 0x15ac740d495c4db14f474acac836ee385565792cea5d265e59caccad492aaa8dde76655595266e36d9525f2b526637515aa792f4ed3fb286dcbd2b4fd375b5554c4c22932f44f1451d5995a6e5252b98869a26a5aec81ab5473072b97a7fbb2569ba62206bb58d2b97ec495a6e9d8db2bea8a76c7296a7256cf97e9c9895968656103cdaec81d8ca7ae6aeaceaccae5f9d0ada48a9dc595684c8d1e565266e59d2b526622e2bb2076326347206ad292a8ac72b97e4c9886d97abf2dceb33e5e33cb7d398d4ad0fce9714c5795446da079529281a7f65c9ba46156d646569b92b989534fcdb4ad0374e2440d5ab1a8e51cad5567e12f52a7eaab1cdb43cac8f6cf958ad43d559bd5c276b2984a4a06a354d96759b743) (br 151 (br 109 (k 6 11 0x44a565fb4d5150c448c2b2aa25455650cb79d8a950d325b149646fa30a62a8b424c682526b2452b218c3f0c6a896ee22f6a1aa371288d3ca8bb20cbf245395ea7779) (k 8 16 0x34c5dbac48bec5ba8650cc2234a90e6ca1d6871d7634dd31628cf3acfba488713e5dbdd0744ea6bd027e0ebb9da665189daed56679a66b824ecf632cf3350dd6156d335d5389b1c658b99c2a1aa6a7aeca1b2dee6785dd44890e2c518ef7699ae286bb176af35c5db1c5da7dd62accf3adf72b2b2b2afa564d0a824d29e5fd9455a25a631a9cd05712e29c903a12937d566be59459ec7712c759064712b3375258a33d6719e62e4dc264e862ed2b2f44f9715065625576970a94b954526fad0ab444937bcb52a4a042f722bcd1ea303049b0b71d0acaac8e21f6a3d94bc971d0872895488199195d64ab94e95dc6a23eccf41d135b895b435120e75d9686d1)) (k 6 12 0xe094a48982c55955120ebaa24712a618a67b2cfb12655912a5bae0ea19499c869a25734ac5baf6af8bb2cda7751d2bfe245b85fa25a7391a69c97e931d7432eead8b79c8b8dccd14ad5ba1bddb73b)))
(br 137 (k 7 14 0x1331797b98a57cdb12747998a3cce7234d5f9da6e276a3aa6f74ce56f90a7e95435ed672f771639719f9398197b2074357cb9b3e61b16662f4490db5b97e31543639af335d82f5b3bc8bdc8a62c509ab29072fd8a44a66d3a3cbc1b6bb51cb0976a3b1c2258e9fab65e18ea39f32f9b8a3de4c5596624bd3f36d335f8bd2caaeaa69fcc5ee4fc4ee5e2fa7ec70b3c691262afe570b) (br 160 (k 0 0 0x0) (br 152 (k 6 10 0x85965a1cfc17f0b33eca42ccfbc8c33ad8b5d17365cbf2b6163ae876718e67a9263f42a790b10bcab42526fb511ee75b165ea9a8f2b) (br 149 (br 133 (br 68 (k 7 15 0x3eccfb5a762fe8f711c22ae97ea5495b595616e2dcd4451ee22dabab0b71a8ac2f91969db62d4b224fd2f1ee92b4df4c107bbe8a3a8ca3926ab2a6e251ca518f7db4854daca551ec2c52d62e2591f4c565aa6a386399f2f51e07a1) (br 98 (k 6 16 0xbb176a528ca732c07452cee5e5652f9fb1c0bd216d6aca8e37a8ca72ac9da95ee6194753cf72f5a6bf2b2564de122a32a6d62a54acf126379572a6d624d4b0f) (k 8 16 0x146bf33c4cb1c7129c67aa45295aac9614c8a2708e233d521128e4dd3b51f1254ce94ef72be961166e25c72217a996e471385c1614812aa1c712dcbe57d3525693371a8984b0b220ad26d7a5abdcc4afacf28ea712fbeb12c7152409f359a88e47b94e639695f96b6786b176698bb65bdc13c69498d65dafc2f52643cd65db1ca9a8ea717a5d96a52b3c8e6153b08e70d24f91492ec8f71176529f254d879a32c32e1e9baaea3b1ca713b32cbd5adeea39b6bf28f4f33cf631c5296af729c5a102a329c4bab48523453986dc8d270a64c1294f9309345ad474bd6930aa233d470b330b2d0355c5eaaea3d46c225e2fe8e6130a33d525ed472215740cc371564b3a1))) (k 6 9 0xfb30c7b8a1996f77ccecdb4cca89b6d0d64366a9aeca7a8971a18389d2d49a1386c261d458a286b9aeccb36def2f)) (k 6 10 0x176a5ace2cf3352d9675c1ca88f9346864ec775949f34557b0becbc98aa393b639a2286a5b2cfb7ccdcdb))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x40801004400000000000000000000000000, 0x11c4009000000000000000000000000000) :=
(br 107
(br 99 (k 7 13 0x26b3d4a494ba4f744c4b5d6998934cd9624e265dcbc2855617eab99a862ac81898ab27caf114a1304a9498b9a928318cc524cf73b09327e7650d21959f75f133758bf485767dc5c4d9c20b68924521568e95652f13d134854249982c3) (br 139 (k 7 16 0x20c5b4bcbf1071b1635dd2c9fa9e7350c47c8faa48b5d93f331335dcad7326646e86ab045adcbb3166639ae6152b541bac1cd7350e9664c7f1cd7350d62fb0ab47caf5a8af6097ef313345a3660976c3) (br 84 (k 8 20 0x1f699a4aafa5ab0ab2f33b4a8b4276ab32f125b492f2c6a24ceb3291e6564e1a08b53b65e4bc76d66533f12b47d274cd19495e64bd33a094532caf2b33f94e149792b9ddec515593ed4b4cde6769459492552e5e2b2f32367d96a79bb4a2d044b557ac9ef2913b92a825acbe7f71286a3abe97a5a9d8bf95ea5ceca8dcd2d55e7f670b5799da3b65ea09594bcf79488fa76f328eacca52f12d5dbb6575d0bb4acfb2d4cf9d89319667982c4d1ced57c60d65e6a0a3646c3ec4522d76679e63050f591273493a44adaa2ab2b116af794d245599e978768fb5a982871f6b74bd0633d2b21e7ba7efb5046f22d2629e5aa82bb46ceb0b64ed22aca8afba180fa4e7dad4cf274af29e97a827db14c179896a366096c710e13588258a76673513365a8657d2f75a562bf29898ad2c47b96267ad5e721) (k 8 17 0x30d4b4ac5696af33ad130a116eb5949c24a682888578895268ef3276ed15e658acd75713ae76a4ca430d5a5a9366795657c465633d0f2fcaf1e675c866a8b25a22cb52467e4ff3244cfb1d32b3ad02222a0d65895a49993395ca4e94670a3cc75c4475ceef625ecc9e5894a448a245ac64e9059acb129491274caee216af33ec57b2cd9a5a4b73257a972bb38af52d332be3cb32a8b122fcf79491274cfcebae861bed4b282f316321d3693cae921f68324c2856a559964498a6097ef31625fccc9d942499964b8e67da56aba66c39a84a56a5fbcc3cd2b5792ecb256c3253133ae429f))))
(br 112
(br 149 (k 7 14 0x9aa3ecc9614f64aa2b122d525a8a42a92c254732a2951c4a6431ac2646ba9e8b530ea232f91675614f551268a198a509133557551d693557458b0b4531662a873db5a4289da49da7e88b32d0a8e5b599645859a98557589a29452bb9d6d489286b3e456db486d575352a6a3290c732c65a235d655161c4a1585325ad433151f53843932898f2d4a7ab0a847d322b0abb43315862229acf66759) (br 121 (k 6 14 0x6f2fc93204659865a9825fcd43acbf9a90353484909415742bce335486b2ccb12b48acc85675c56924e9dd1565585358c921465996247934af4116bd29caf659626096aa91a66197f17) (br 135 (k 6 10 0x2fd474cd2f4ec9793f2a48b2f4c7998bd31e76cb1865b8b1909522dcc35e9354a4c377bac197474bd33949295c67713) (br 79 (k 7 16 0x3bc564d690b1caba4e5798e2744657a5497e9712e6712959ec72729e4da4e7f31e6626aa3d4c8324ca3cce96cb266ab3dc30e5e24e3e1e66611eb729caf32d1fb196b22e7925eaca4329bf85596e49d9d1fa3bac24cb756563a08f73aca1a3860b1e5e27ec73de7713) (br 163 (k 8 17 0xa91295e953354fd17226ef17a77a2e1a8ef1debd45d423e90b4792145e3e2f4579eeef45e8683142645519493220cbf23c7d1de8ba844c95343b4921aca322113f45cef5091362913b3a3e196a916e5f98665af46199f170f7a1bbd062f0af779195ea2e3d1294657a9f8b5304af778c38b92c6599e9096d575419493248533aca3259059d3fc2ca5195e90b779298b9d48991e45d21264892a462dac8f44ed2c493d4ed1f486b291) (k 8 20 0x42da665af4a916e5fa168d98667c5c75a3689bbc4f51f4d521ac95922c811b56145d354c8d2448891bc67a16932049ad65525054528285c8511c489eb0acea8489266d215eef204ac8d2b4af4a945ec61866f204934449ea3e9aa435924288e24509124cda42d4a929dd68da264859763db93b45c85a2e6f27693153354448fa6a90d64779525ea2f63d48934d48b885a4c5d20552448f288de49ad649da238927aceb82c89124cda4898af29dd62f59763cd8acb1234ad2a0af4a91532123e99a1690b1d17c6867b2cc30f2eb1699eb12acc2d132b2b494577a7e54a428bd8efe91))))))
(br 117
(br 72
(k 8 17 0x76ab46f23c972649d0ef74a5eb51de69d910ef6553c755e9621874f6296aaf18a9b15e7496a5496244a7c13e8f5acd1619625aa9c29d3e9093526cc55e92f18d13549352a5a2cb2d6478c65a96254858dac6344d7a2b49968aac53912768e92437524297abc90a2d2d44ee2485134f96b34513bfa56c711e4f94e1633550c589d32b4dd2f1629ba5f4144d3d22e68d8c58a2674e1caa52579564e9968bd27cd13c8bd034da66ad11257694ea927ce957917112d127d3abb)
(br 62
(k 7 13 0x9f4eaecc72ac27d3a63abc1e57661956d115e639764d90253a34579562ad8ea126ac2b3aa28a11757948513948a116481a489f4a535524a13caf41769697a2631c9f1c4a174ad474a6458549578af29d6a4ad8a699212f5962329f2f576b1)
(br 162
(k 8 20 0x5cd5a41a2695b1c74a2658aeca499632cb75890b74a269e8bca928cc8479a16e921679c4d3dd59134ecb13a53d0f389a4274a7babdea2c629624389344cad1de4bc3d475b9864acd15d9e4798cb27c451766593e4d9744ad8a5da2e7116e85549a21e57a11e53aa4c51c51a1e5193a461344715696a314ef50d422ec831da8b9e4612d4a1588a72c532af16a1e6a7b14ed57876abd4e4ed414bced658ed1da4994e9f0f45792c9dd1d0f5b91713e491e44793e3ce4c8bd5c909a20d09f3452e1f10e4793e27aae4313e5ea566899c46962af5dd8c948b4a936713e45ba5594be6a29cc32ee5642d3d4bdde2ed2b6384c8823ccbda3511962f4cb17a6599e8e2534747d2f45e564bc58c5d5a32cc30b157af5e6d3)
(br 52 (br 192 (k 5 11 0x576529d87f85a6a4caf43153558aea909d31706720e8e4d51187bbc89b44c7) (k 8 20 0x99a4e95a6ea9a8f6962463976e92668f8f395a7693d24a4c64992ae9da8e486ba3a521a4ca455d11b0aca22f21a4c9442e9294ae24caca8ccb4978c788cf4a4a6a908d330c794a49944d7a6895234ccb0cbb39f68f9d347418ef16a65abd1f4ed2f9589aa1697a2ea92f496b1c549124b97ad15d89ad1c5a66b3b3b5112cb298783bc5d210a75d9a6559626296aa906f4b94ebd79ea451e5296a42ae8e913a5897a752cebaa962d5d371a49494667a0ef94d957d5d49ada492a52082a92852990d748ca233d0a11acfb47e8e47d764ee562f5e749d4f44276a7ac335d4a221539aea632585115764a6a51926ae915353f5231dd35d90890a4b5d596523a5199eef414e7daecab34c79a56c52dd522ecc3908c32ad474ec30d2e53bcc4ccbd7a51d2b43dde2ed8f59)) (br 42 (br 182 (k 6 11 0x31cef45c8b9e43c984710a745d766990f2bcad5b996a9226d10a94388294ab29ea2674a742bd7669996b122ec5) (br 212 (k 7 17 0x79a825064aa8a7a76aa4283214ed254f5513b55379171a8a4ab0962a0a23691412c4ed549245917a4e90a3ed52484b1509a3491424ea2658ca462a5258c644458e8ba425757994a5ae915a176f342d2f3b55231cbd2669d85da4ca446924a93a54253cbb24295a6ac34ccfb3b4f20595e9d4a92847d9da792756359) (br 222 (k 6 14 0x13d54de589242b0aa296ba4aea82bcca468a42b0c64b995e65a3e8894742d29509352a5291e7224d5d23a4a95c76a23eb9a832121eef31ef22a4ef4d67a31cef4b4858c9410f3114b6c359) (k 8 20 0x13d153891de8b9a25d490d053d54553791710e4814465e439622c439a091392aba5c64369124506d2590689759121ed2588ceb236990af2968b8b0a58cbd91a8921aeca46296e63976e9242779a242a5b19142688bb2bca134cb732c93d9d0e2ecd332c40af562444f39e8b38d68fd1cf34ae42142c32edd349256778cb2dcc7378a39be8224295a6acb314c7459291243ce429e90ea93a48125247ac54e121509649090f29464e909342d425d91a5698a79618a4ca55331cb8a772b5045491a58cd5f61355da928f90aa931ddb59050aa6925253dbc8b194832aeabcd25515a5d28c96952490ca519292e9b8869c44af32c31dd2a13448d274bd3a8639de892a4a4952e94655a4acef484c7242c52763b63e4f6922ea794665b710793a5424693a4856275186539f676ab6b3d1)))) (br 32 (k 7 15 0x8fdc511a58a93bd629ed2496a92a8ba43c95ab8a6a96e2479c652905eac4591e53d486924865218a5ac5c56c84c7748b531633811d2c48f38ca52243294f48ba42e946703bd0c32b4b54f917548a97798e6893d44d2116479243292529ea228ba4263ba519c0ea41a6b731caf574dea092921ce925279a16a12c54e525414ed534acc74d5f616529464e917a4f95a796192b31ddb59) (k 8 14 0xc53445a5819aaf2968e92c652a4a22590f2196689653a628ba05112688c24c889344351645d184995a98a46dc43a6928c8f32a67aad10f3ccbb3166a2a4cb2ecc33164230cd329caf958a72dcaf2a4b1315de132979daad133714acbb638591c4a124294de53d143495e8328daa92f41c516769d253ab475274b10ad7d8de769e45e95663a645a0f2a92b4a1162509d4205526517a63a642dcb1315de9d0de4e8ea4c98a2d2140b59)))))))
(br 137
(br 118 (k 5 11 0x4650b659825b97ed130cf31965d97f2b216a0a7e79aa695936a9) (k 8 22 0x2bdde1ac87a2d2b26cad6399608ba9cacad558ad27c65c3d6e5d8b724cc52ed862eebf454b4182c73dea6abcdc5dac74313627caf21c936592b558ab5b8acb2d764acbb32d7e24e95b1d86176bd31d2b6984d95649ab56327d2b77cbc4ada6778b6a32cb0d15797ac0adcbf30c22d5e999865b8f755d56ef186d394d1c699a2638ab26dde2ae96b02551ee56ac65da8f451ee5dac6a39f653411195d8e65792b9497b25a9ec654350416daea4ccb878895692d5d96b566572963887b1c87d4d4716ea18fad11365fcadef3b14f23d762a4b7658f75f98632cbd2a5a62f49b2dcc3778acaaca911e61b364d922bfab45a95a54aec499734ecc3ac89dd66fab5cad8f0b127ac9262bcb12d4bb2fe42408f724e4dabc812fe562f2791a4994657a15e24c9b4fb2d52f3))
(br 97
(br 116 (k 6 12 0x2b4798af26c992fcbb67a2c2bcaba3afa22d6e9a9029dc5c2bcbb799f69f088a2ead29cc52ada6578b1a2e16ef26a7da42224755691749c5b9273b2d4ad6353e49d594865624576c7) (br 95 (k 6 10 0x18a9f2ac992f4b516357a4e4a61e1ec9b22cb599a16ef17a8795ef30635e49b42cfa27cbd358d1c5b2c779169097ad3) (br 144 (k 8 22 0x5042b4f2689294d57150e043c89aca51150ea40fb29509028ce544696a29e9ea6b691e4959e74950894e0686692c633b4950d35624d2525894d4f2911e685a7a9a95f42e923c87d444d1525414d6528cc9c256a1a8443d4269346524d4d18c9174a6934517a1caf212f53da693a6aa12bcb7214bb234ad3149d3ca3212e3da849218e4eaf231d79d494742cf3a4a84b217a4ad4f63987a4a8485274d24654917a4726a7b293994094328279a17791a45e8bd23d4334d8485d252359) (k 8 16 0x2bc9a982578454b932568a9a8687cd54726b3b50496a4e60c450ebd12b3cd33508bb7d933bc98a9f087aaf2995a6685bbcc7316a198a4ed470bb67a7e95b42bec2d411324887921eb3354457a1f662cd5114f90b7782da24454dd191599595a5dc2d410d244c449963cf4638c734cd693a322bbad6452753e521df635dc94a7a4ca333b49cd21428c98b95208c7253630babae542e8f3772333b49cfa1e69ddc551504509a25456334ccb44da412a7a3ca6467656a1ca68a3bcd11de792c64e9635d462abc9d34da449a8e9aa652221e2667ebd0cb5ed744393f352fe2395e4fcac69a16a1a56c71a64898e93bbeb32f))))
(br 147 (k 7 15 0x22c4bb2cf746caf2fcfb3bc25f534cd96859f669ab4564895255633e6aaf95915643cd6a67687334e162a6cb3ee772b12ba9a662672b559f69f09dccd9643c3c5391e3e98a23d7a2f4b14d89707d3ec995e9629f29ced0b64ba6c9aa1d9627ca95598914f730cf3151f4f8ee54b2d5e4d47d4844baf490abda6f3) (br 157 (br 72 (k 6 14 0x68a9e76cd52f33cc517a4fa56f346cab2fc549a2cb196c712e1768daf52b678cf46d5e5589f658bd5f89aa2276b3e2e2b4a1aed2b11e97a7e7b97f0b4dd8e9b) (br 67 (k 5 10 0x45aec9f2ac22c9f5dabc26d7685b3cbf05ab449f57b2c57a7e959965fbccfb) (k 8 17 0x2ec5db1c459da63abc658cb8796a6389f2b45a5164c9da7d8993058f594d8b4638c72b53679899b1c4598e76abeb24b176659f617a46aed9e7b943638bf4b85d95b0b13e5d9e77919e65d8d3702856d4c5fbccab1526096246aed5f4506365a36499e6152b5494ed45c679e6fb4d9045d97eaba3679945658d14accb878cb6385e9529598e8b0cf5498f250bb5499663bb5173ed36551765f9572d553659e6638459dabb13ef746cab25641b1cfb0c72ac975098acb0995ebcd365f0c745d7633e5633de61eebb46c6797a5abcc4596a4bda2cb21ec7a6ec7579a443cbf5da365a8bb2d4bf4ade6344b565895aad8e19ea91f69f09f67c5c5d9566594354e5685b1d367305b5d96a8d97e2f49f798b56584d656ab6385d9f6559965faf48127d1710b4de565db1d367d))) (k 8 21 0x2b74529f4750c7b97e678bfa3a5e8b9254d51729c9969cac97a8e8b853aa48ba56bd69aec28e97cae8a31da6cb17a8b9a62f4fa50d220ed26ca75d982678c52c596a924252d3f95a2e8b18954ad2bca928caf49aaa21bd8a8c95a9fa295124462874a42a9132bd69aa28cd172a2f51712132d5245921465791157b45c588ba7cbdc0895a928b9db45bb821cf72766a94a5a95aa49fa5a94a569f45edaf328e5daae489db1b12145de628a90bcd76a19de22ea4d1454b023ec8445d411f499a28b6bd3bda654ccb2ed1795a37630a74455a26a90b3ca5afde614e5e91626d3e90bcd76296a9149485e69f31d96292c8ca53551d2f26479a9e5759))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x100801004400000000000000000000000000, 0x511c4009000000000000000000000000000) :=
(br 107
(br 154 (br 184 (k 6 14 0xa53858156440ceb50e7e87a5a8de3d4b1522daa9385123e91a595295298ad296c588a5a873f5d5033cc92c6d2d54a2e4fa1c62ab25667a7693d51edb4d0eb5656262a7b21) (br 212 (k 7 19 0x1694857546c2a48d2667a4f4ba204712651b5f89d46d4563d636d05a9969d2a4c52c6667695353d599ea528fa8e28e5da36bf28f4b4f44e90eb1b68b4a429d5d51bc196d21ebaa5a8dd94a3b1769cc93c4f54b4870e4f45897e9d487324f56530cedba95e30c3b50ea92ef218da5b572969e97e4f6420994e90e92c0d17485627b162e9) (k 8 14 0x3a53d4bc548fa3a56a6296ca2a5a45152ba84a5aa8a96a1d212522d4999e8992a59e384a9629da13d9dafa92c0d3348ca9a7aeb46ccb58884162b54f956578c14c91a10346d7e9e8b7439636d10e45d775fa7a90e044ee06459f290d653a27a9498a2ecb532eda691d22d10458aeaa5a4274d144cee64ccd759549649da9eba8629630330c8fbacb2aeb4f4ed4a2cabaa934b152629824e9333d04f95e63d5c8de0c7b9dafc9ec870218665a74c72bcc1264a5314b1708991694ea4296ccc79bb4c3ac85495eb13168a3d))) (br 144 (k 6 10 0x13357d1751c4beb2b0cb5751f34548c1e72d50d234bd3f46e8f4d13aa3899aa4e1274ad7ca9a196c34ce473d) (br 124 (k 7 15 0x2b22aada3e861d65811a47d3c9c29d0a6ab2bb2dd3a8113a5149d5d96e891764f9565b9c22dcaf62a34b293330cf39694926697cb64a2ed33102c52268aa502a9e6dac08ed30c05ac8ed24d4a3b52d18637a2e25ddb6d604a544902275c2ad1035f9966199e990ed265599ea9a22c9945cedb6833e7657a3ebb132cb3cc9e1599e94b332651753525329254cc993b6aea9) (k 8 15 0x79c948b1765bccca6ad4919e6ed13dca869be894cf54bc094aacaeaa6e0c16b239ea5aa693376db4799db5715f4ed2f759473853b8998627ab54cc2dd56419472ad7649bb476ab274cbd52196b9cbd3b385454092913c76cece13a5173f1132ecc3948932ed1f3165e3ac75cbd434cc2bccb49cec75aac97aec5295ac3768ab30d1324e99d9cacb4a97a9b4991b1c9fa3e4ed474fe4a9489fa531330e5a524a4cb66625349266526528faa58529239292c29ee8b17266a28589d29ec9d4b18aa8cec54e7aa4a8a96ab33313330e5b4728e75c7de60bb9996a619333d2c6a5aaea8a8a93d34655459ec96460e9a394b2d48d4d4962f03))))
(br 163
(br 112 (k 6 11 0x99b0c4d52a515258b9f20eab147d7ad30c54cd870315e2fca761a3627d562bc9d1647569b3c2bd86558bd30d3333e0685bbc2c495274bd4d503358a72bc9d62a925aca2d3e3ecb) (br 137 (k 6 11 0xab15794abc3bc955790ab29454f57ad327a77c0ced1174397e1dabb5795643d86f31215798621c9f2f52154cd68198acb) (br 97 (k 8 17 0x163314e962cb1a7a76a4a968bd2d4c53492d2d45a314b530483952425f9d2a5081d8e9a76a6a7d12942d239e9dab29634865a9ae0499a1e65a36819034cd0fa7ddc9e92d5f93f4cd2d4d5d36d2068d8cb33d7e55d1b4b67a214b574cecbca9eca9033152155d3396957c2afa4b533b6acaa993f5a50f53e7a3448b1dd494fc9f76d644b9a65798a40c57afece3bd0317ed13e6b221eef40d3f3e67a19e4994e85a9f796353d1a6c590862c0c9f3bdd345) (k 8 16 0x972c62254f96aa2bb2fe4853f3e50322c96a995ad310369aa2cf3bc5a9964d52590aa22d6bd9970356d1b50e5a878832b4498f655916f33bc4944753de6bb32c4b59e659de22f2d798e99ac0c9ec8e8a4b5515a50f0ad699762a5294d5e665a4745b69450bba2b4cb72fd1b0c5a2b2cefb18d125b4f3b6b2af0ed494bf5789d2d432ada8b43d1b0935d9e68d90f81abc3a55e7d15eaba1e81a368767857c0d0b778f348d973b))))
(br 135
(k 8 15 0x15f3b53c4bdda538bd5da422f47c98e4bda25eced9e4f5671ad2f2fe66c31c31b1294954d4f54b4998a5dc4c2ed336199e2b243a4223d593167ac39a899b3cc370c0c9d96a4e95e485c24862624257d149a9f25e9a33b44d76266f9344852bc9998b0348462af5864ed533452113540e76af07b57c9c4bd5e5db0d9ef327a9994e4f6268da06ef126798d14949fbb49fca57697856ad4d12768f95e9f92689a4281aed3e3ccaf53876d6477cf49acbd216184acd49daa44ee529abbd215bbaca6a4a186f94850318735358e12bceb25e90b0d8a3ad273863ecb)
(br 121
(br 103 (k 7 12 0x2f5572662d606a9a9268935484d129cbf314b5a2a945398a659365ec9c909353e521c48a5a8b3516b034873e1774348d4b4bc2d9a6a59972724f3bb9abc34d4a5d8bb5e94e27c995a8e94852f50d5ec3) (br 97 (k 6 14 0x485251f2a9a6a90cf49a89d34cc199a9c53d4453a2490a263e5214d67a978a5b288ba5e8f29d7f53c9f998f9a8aec2fda244df28bca458ceb34d1e4386f4bd2e5fc2c8197a4fb142b5a2ed) (k 8 17 0x1524f95eb529c57aa6254a91ac8153892abe06c5484d11252d53e3b90e4ba5e4cc8f96a47d0e2ff0316c8d24c774f9492254f455289aa934b40d5155d69116539354a62e92d14a7aae76ced5e52d332672d24aa694b4ce6aa9135acace27e965665ed114b4a6ae96a671726aafa9a21e2eacc0ca1a6e8fa669ec85d628aabc5cbd3442962f2d48626bb26a5595293a061f29aab2af2072729e99a4a4591f2be2ea9bad8a5684591ee12bd7a29c53ab2af5db4c496064f9f25e90326b331624fa6681853a549f5d90a20495698675456b4517f2ee8b595288b94e952f4f917b3b5783c90b331fcc152c7c97ad312aaf7092d4ec9097aaf89afc3b55e7089d52d0326697a76eb1db2710f1335854a6a90a06eb13b7c952af2664ca6ae18f8af3e4bd40d8acb)))
(br 93
(br 117 (k 8 14 0x34986a7a6721254a909d96b449694992aca5267b2f09f9d32f6392a5492f52525515a281cec156b9a7e7e4a95268ca4818bea77455352540965535294b455ca7ada5325528732b685a531325b335bc5c495674bd33549674b44aa5f3f6394b1ad134bc95234a92b5a24b53f1cd572ae94c4d338bbb48ba3e9792699a066193312549a6681dcc6b2427498a5ab0cb22967728ac0da4614f47a29699a9452cec5a94b811da58a7b5929699db4b6ab32db892f29655ee367186afa5e5f28aa59d2aca7b3b2daa2add25e2827e773340cc326f6b60c61c5d2f13b528ed2c53dac93dc0ada294b196dc76e5152f4854b4cc34a8a2a98a52cb75335) (k 8 18 0x13306b486b69ea673509f74a4257c8c99a2643c5ccaafe2531729d595785ea068da868ba464f26a94a465f2428f2bd2f618b722e90cb4af40e26d31132be2e97926bf21699a46bf854bb48b27cb511fa59174a93350d0324d7e3b4612d54d4965ea517a1e48b529f6761045b92691d15592465517c5a9566908b628d6a1a9494a4a7d898b527a5aa044991e4ba24790e28d3442fa7e1551e97ab497a42a561b1cb2abeaca9a4ce6a50e52486162aea8c8d4324c40ccd1b18e25b3353cb54966a50e2e81a94879d88d9fd574842dcec48d03248fe2ddb476d64458a968a4a31b438bd155e26b593a5034842d90e97a429d0fa9693657af4b561b3c33d2f18a8fced5e15257de49b25e85a6676b1626cb))
(br 86
(br 198 (k 6 13 0xed3a4388da4e8723cb44759daa92c42be46a6a768b85abacc385d14b8a52b48a2bbd2134eb2a49215c56956549be897cf549566ea17977a067ccf559b68bdb287ca9cb14a69a4ce4ae1) (br 191 (k 8 18 0x2b297b0c872bc5aa5257b843452140d9640dd66998e25ec326ca534d5922eeb0bd5667aa6b8545bc8a512152bad592b2a6b8490d1434d4a486b242d2970a8b8be98bcd353338545527821f290a92cb31cd322e58aa303d7896c2d294cd65514edce9ac919594eaa24ecbd4b61631e5228a89b4ceb588c77692f4fc5acf5514cd29514b13b46a5149d2c50b18e70ca475ab2ed2cd9c9eaca4a69aac94aa2ba4709035797a5b94a40caf639a71f) (br 205 (k 7 13 0x4cd956067a92a5aa69549ed6469a945a95ee11492f5819ea52968b1a692d5d57d3b49693b3d5942dac8ba96b3d4a493a534d4b6da12653b0d1321c47d2185bacaf2c68a14ed347c65a7494abdc223e539dac72bd4b63) (k 8 17 0x89a24b12f67a96951293b11b5a50df2d0b56966f4db683caeaed5f77a227025529a9e93d96d6447e5aa68eb2fddaa516a2bc81ad67a92b843852744c9b2bcc340ca9162bd69876b0cd322e76adcb17585e8c30b47c899d68fa068924685a3eed6390b29d512c442d2f47cf451666a8a1658d9c588d485a2ee9778e127aa8a5aa4a9aac9793aedaa28f95250370945534edce9aca29c275c7d976304be7a96a4aa6bad136f5812a92d4f6b223f2d534ed5288b37aba96b3d495c2236919970b4a42a975274b570ab33d0774f527ac90bc0917b688929c932c54b2d0bd85a9a9da2e94963451624ec94759865f91f65bb6c7b70acc2cf91c32f4a67a76a4a32a552ea4e96ae15644cd2918616539634507749eb2c0ada45e8a24d4b2d196ed28a525c2294e147c96c7a9))))
(br 177 (br 58 (k 5 9 0xc32bc6195e70b4d031624d9a6eb32c7598a5e94e5b97e4cdde2bd1f315969f) (br 51 (k 5 9 0x1dec32fd03186d312653a3e76b1ccb13b40d868989d224b129dd67797e4ecc547d969f) (k 8 17 0x9329c45b0caf252a9a5e8b87d3a6168fb4c4da4644a3e76a26c740c57936539a630caf29d8eeb23ecb0936383a526c7274a73b4c561897a4d2d0fa851dc76abd1f7591f8188730caf6745397a5795258b14709d71f65a7c468ee9e8cb85a3e24cc214a57b4ceb32d6230d1b3ad4e76865ca47d196ed3a51f1d691a065f996b129c61b153e2118624c7b898893b51f2c4a7758819d71f6582f5c261a2657b4cc71a629d8eeb40c579d661b2d062f1266195e29c6115eb127493698c37587d29d1f3b58e819961da62b0c1f5268f93a53962eb1630323e62b2d3e3d186578c32bd1350ce91f51f69857b0cc129cb134dd6818ed6399640d1311eceace3e9d28fbacef15e8f98acb4f92c61a2621cc365837ca51f0faed759032bdde226d33bc8b4ed2346d0b18e89c0ccb1a665876abccb9da16eb14e8593a76b0d0659))) (br 198 (k 6 11 0x1494f43b62661a0691d6444d3394a468b9db6d26659ce947e528b8cf30e47452a261caf5468aba929626daa69da7d1499da9a97a2e94b843e5293b6b24a5173b6da3e9c371) (br 205 (k 6 12 0x3153318a3e9d28fc0c13649b158e779db1348c818d662a3ecb22e27f293b6f23eace749038fbac12199b1caf2c4b730dd6658e13ae064cced4a62771) (br 212 (k 6 11 0xab99a9696a42eb26675b0c47cc59aaa68b9f3031db1318e9398a4bc9731d3d9989ba3f353e51781881abca549cc32de4631ced898439866b3151f658779a2a4a3f293b476c5c3ea3e74cbdd77f) (br 219 (k 7 11 0x33cc54cc2959e5f98677c0c40d5e52a4e6196f23129639db13076abc8730cd6224af2c4a9628a749ced8fb2ca58ed45ef23eace18e8bca5d28fbac4d9de5f8e121d9640d5e18e5f96b334fd03618a727a96ca499bb51f7593d3b49eca62771) (k 8 16 0x31ced40ccf48c274d61dac7274b53e9d262b0c6394e5b986eb1528f98acb19e539da6291f2c60630cb7918b13b6263151f65876a4c65ac474a9dd6211da628b1818c32de462c4ed898a93151f659173b4a77590333d230fa7498ac314e5b986eb32c7a052065f99e23eb9abd9643933304b514e76b1d861dea4ca48fcbd170faed759644a67a76a4a968c349d133af023e5233b6b25d4fa2533d709d431dc277863b848765903579574fcc540c63ccd211dab5619293b57757d4b47d5325a90a4b1753499aa28fcecc19d32f75892a5a5495e61b14b14a45b9966297e61bb6277109363a0667890a664db3cb7919332bc99a8b033b4cf2d440d9e539dac7618619ac70b151f6592954ced23f1727a8fcedd60ab2d666a9bac2d66696a42c3162949db13266bca7a8fc0ee3c5))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_1 : ClosedState 0 238 (0x3004000c00000000000000000000000, 0x109c4109480000000000000000000000000) :=
(br 135
(br 152 (k 8 18 0x791646914e8aa3e71ae42949b2b493b283fc2cc29e8618f8771cc4c9367f8a90b26c951fc1ec9385b428fa94ea0c2a514a7f2b42e4b38b8ad2b8cf43719694e5191863e9e58a913ac4e54d26f4f51d6b4ccfa2269338d3210a48b15156189309c206aa4f136631c2319dc49c0d4e10b0b12a42a9da2a32ae3ba8e1463fb8c934c8e30af156184c8ec631dd035388d936a3b1462c562eaf2d6aea664cd19264b98aa9a0fec30f23e4c22bc5c56a9b3318675a64b98582be2a991336b2c69d8e68dccc42ec6bba2a3995f1749826f1e4cd372ba8e4f0c3858964d98ca3a668d9dc8fa670328e26e2b1753a5c99810638a94692449b4c9fe16136998a885d44624ff153e81e4ff150fe4dac70b8b82666b5115e4dd9456c554e215330854d9c71729d8aa9) (br 138 (k 7 15 0xb989a933b0a1d561a2a2a2a5c7751c4c9877189cbc29cb597cf42775933a56d465e4be7b1921aa7a93170a196e9930e26a78b530e7b1d1b653c8ca86ed2d67653a7b1f149292b4dd4bac494f50d3d18719122b94c91f5a4991322bd3b5a8b976c645ccf4e3351194f51f6c4a3d0c8ccbd0a17471ce93f1e53230d5b33) (br 134 (k 8 18 0x48ab33555521545792e4f90691e69246d525c92fb48b2d26aa4beb2a88b2b13455455945c62cecaccbe321d5518e8f738d451842a68aed90a1490aaaac91945d1b4747698b2f4ec2c68b21c486896262cbd3b4cf6247d1345d1d484485da62cecbd93662cbeea4928ab2ad2acaaaa89454d51730ced3473a1db1f26a62cbcd145eea5d0f27b8c529ce38da7e89a2e8e9193155145e6a113bd9b650e969dbb4659b6e33165e2a31d4bd17998ed1ef3b4fe434d1c6589595a45cd0cb75b68a4cc99c76a22774516ab2d463212e30923756943099430a94952d66a990a54c92a588b1254e6464b73c829532af3f8792e4b7428ed75868cd4b928b191d6b726d46232b13456a2c52222e912c58b39) (br 140 (k 8 19 0x26b5d31462d144a8ea250ea628f43a95a629b46294745cc52186296271b0c7d34499339171f4d1265ee1c658b0c7d344998da448b8c5618fa689321d4c51263aa8aa5519e4858763d9368d858932569e4689354cbdd1b489fc24d1bb2a7a294ea6287910c85936f746cd14850351a14136a7132408f29312ab1b18796156515aa6d16a223a5ca275b5ac9b42ccb7b9138da5c1d47d1ce9a2e8e21629745cb729c861884b166a329b3d338f91634d4e45293699a893b44e362fe51aa65954d9aa3ee12a71347470a3a4cccd3d7bad45c8e324ce2249514ed654f50a4d51f4ef1256b942c676132b18e8b1315435151d484629cb3b898ed5caa451d431b71353c89d34a7c5d1d9c8ced3e368f93d5664229e8b986539da62d94a7a874747d3d9a8b1a26ed24c8db8ca73165e3b54747c9331676af) (k 8 16 0x5a9a299a865a6771f0b9a6ad2b6875aa9432deb33712626e997b9c7130f79f854a86f72aaa2d1c5abb66e3dc9314d54bb4e3898384b72bca32a5da5a9a33b8fc8442cb73c94d34ad2535722dc995a4b924cdb14fa196ea89a3598ecf48996d5563e9e8a9a7b43384b716ab2d463b39152b48ac9a25ca667a50d3d389592e4793a9754f6a20b5389671f9c89cc7d554dd3d90a93353147ba5e5398aa1a2e29d0b90939524e58fa7a16a4ca2ef729d430b5395969dc7c49cf63af9)))))
(br 129
(br 139 (k 8 15 0x2a6f742c62cd52114b53def3905898af74b68aacccc4889b2ad52698ab579534bcadcfd4f3144ba7e294fe4993e62b4cb294e62aa61642ca90a772d9e663149b2e4af76cc49aa662ac4d8c5489530b17d5667f333b66229d0b2c4f98ed0cad84b54b654d49f2d452a829ad3e169095964e662954f2a4b92d5db372628e943b1839c75634c6d614a8e9fca724db614b77474a2a7eb912647d8d4f858969ee91558931cc4992a1bc8f48aad5b2cd5f1f) (br 123 (k 7 15 0x23d5659c7d1b1338ca7e958a898b194ae169092b4f52157a3f4521a9e855d4d0b8ca3642e42b909ccad3586a7a7ca6626caf2e485b0eb7aaf2b21b4356d35173374f6424f6373b16726d4f99a7e4d63614652aa54f9d899a8261d335126a7516ab195899136b529c732bcb99e852cab32ce618b1ceceab9ad4b32cbe32e9e4dccc3a945a89632b8c8539cc2d4e2179672b166a088a9994eab32e3f1d) (br 155 (k 7 18 0x1957698a85a5a9992d97a630d3e419f5a6765aa9ea294ea5205358596253c4293e51b0ca762945566671929e25aa0aba9ac2d3d186c59d8a72baa0a9f0b98c6c4e4852d4a976a672107398aeeacac646cbbc2d7226b931d567545d71f) (k 8 16 0x42cb1544ed4ad3d12b32d0b8ea62579d60fe76952eb54c5768aa196b0b32eee0e66b46ccb0fe76a16eb2bf2f1f15d85885a87795bc932c53390a368e85aac45c9a657952ed16385a4cc51728e9d64723a579d6578fd9c21a9ac2e5690a368e91d42e7a32d631727312e5aa9462a6aeb1b675a36b1abe3ea723a8d9339084ba9439ae4bc85e389671d19655d8c52a3a4b26a598e262bae3f5718a8ca3a589da14a5c9d662c7cedab90b15a4c8abbcac685c7d4f4f16295a1a8d9da8f84be173146c589271d1333b51f4b83f0db3829cc52d4342a30b2c52f1dbb8529d71f4bd1b0b358e3e3389719c416a4b958c76af3f))))
(br 133
(br 75 (br 143 (k 7 17 0x1354c51d2e49115d151988c5d965a9aa65635284b505c20b1a2c5d415c9175063ad35bc529728e9c222eb59da5aaba6b56d4332ec73f2c71b0812dd43a0931ae8b976cec3a8bbdedab58c6350d932cccb9fc4c276a1d154186a36aea7a2655d5166a1da53a82491724fa14ad90a3a16376d2551575412665aeb) (br 123 (k 7 14 0x26e99a6a909518ce2d7758c9b1527c92b4853346d4b3b0a395a669b9339d936b922e4cd4129d172f93f4f6ee5cec6505339d9371d0a79e84dc651d9bb847ca822a49bc64b97691d244b929532465215aa2f13) (k 8 17 0x32c8ddcd134ccb9a3289e1d4329d2b27aa18485dabe95d2f14a9f898a6ded6b56e562e49b5bcfc69a662452d475212d49eb0699cad9716ac398699d0e7e75ddc89a5625a8ec4d692d25ccae7e5bdbc30da646469b19d64ed63384eb8da560ed36cc4a4cf44dac670a3a618e14c51d1cc367f670a74cd7d3ad4a5f50227c77769269585cbb4930a6a52578f5ae7f5f2c6a2a6275a269591b1870d1865497252cac5550d506569ea6290c4e7f472328e8c3968a096b1d4ac76cb67e4b546262a2c642f93661c752b998bca929ecb5134bdd611d75a7661d9c4cebe7716249a7ab34fe373718611d95a6e4b2a6bb9674ae66bd97cc36993634cc326c21d0d7356ec68987c8eb3113661cdc98a6e96a3a90c4c9bd6e7e186b194d50533c5cc57313398a3a61cde3717))) (br 105 (k 8 19 0x1fc7595d2f0fe758932a4af3f12a4293258952a78a51464cb0d1e1d4c52c53e4c53d4ac1ed4a42c7c992a4b1a399c5c9524d6ce504ed8f93fa785c9c31fa39dc9f849ab4a33f852a6a7f2443f1dc8e9c29da4c519269787e8f1269f1b85f1dc8f1ec9351d2f0fc0e23c9f13ea32a42e11e4993e37138959fc7b12247a8c992a4b10ea58a7cce126ad0d695a1a70a8ca92769f2bcdc98a76265722954f47e3a264a327dd6b7232a79212c6a7a66a2c651570919485155c8a7a827d256998ebdc1d454cc52228a7f24c830f24297ca29da628c242db4215263dddd630fe628f64fa8b4f10a4c8f254c754a10a21526a52b49f2a5c210a3ca4d720991d4fe2f90aa527d8717) (br 81 (k 8 17 0xa8c6498c35355d43cc748ecb498a3b3325a8ebac4ecc33aece098ee3ad671b26e8d8709732b06b57cad99a571d2f92b4753346d3609b709732b476ee23aa2ccd5bb19675dc3eaaa628f9b3cac8da570d2ba8dcde764ec9ddbd194745753bb7a832b2a33789bdc999d65255d8d9455253346d3b5053d475154d5ef4f1194c6967598f59cb38da269585ac652d484b91733b276a7a7a9bb8490a2a8ca6f137bd1c38cce3f94f5ff0e8991b3ae6e5383459ba7a771b64d633aca791b4cd518ca6f875bece2ce3fb0e899dca75bef619c6b26d5b52ceb4dd13319633ad374fa572f09aac67d575214b5d68e92d04f67ec7472ee4f9d6672dd375284ca9e68a436348821d8c7948572b783b966eb0eeb9262a7a96371f) (k 8 19 0x10635956a53853326c51d2fc98cebe8a524c61a8aada3e89d1c2db2699cdc70c8ee4c90ead33d28a7179f91753c4993147e2ea3cfef6911339b96f6f09ba8e9ecfd234b08ba6cb6bda4219d0d57d2f51d1f0f62d93649cdc67e626443f86c5d2238453a6c61a3a455414769e574594d66ea3a44ff1b11e2047d1ec674d8a544d324d490a369b8c595a3a9ad049d97230ccca51c24ae3a5ca271709323d4a99345220d1598d149996913c89b3844c921456261f5c214c758ea44fe1a31926449a8e56932b9232a51365caa50af70b729d324f9374d87523a8aa9e868ab8fd9c4f5139f8998fd1c3d9373748bac2931719d472de7e26e8bb849b9668bb0d1d1fe364ad3346c1fd325895224d22349193ec748c9524c8d24dc4c4668a466261d63aa51338ca7a8ea2ae17b91f23f1d44d2f455d6b5))))
(br 137
(br 123 (br 156 (k 6 14 0x27d4f2e461504d12329918a185531dcb98b8c53e8c5a09a24ca448ca867098a2831b51d4685061a089b465a28b9329714145d8a1724dc5c998c91f51d57a8a86af143314b11e4978ba9ee5) (k 8 13 0x4d95262a832b46c237372ce831f07276962bc8b545d417c89b2dce15c8ed2c224ac553214f4ac92b4fcde2548a298a9a0824d62f92a56a4dd3d4acb14c890cfd4b4ae2f1d0258993dceccb2ae3e282a3a86564b19daa45d485a0ae6428d8a92e55995c548e94f16f17504ed346b22ba769a2a0d67322b34f3b517c4886a6c48b14b7348a89fc48a6d432dd3218a58aa34f2eaa69634125625ea69fbb48a8ca529da58a64559c6a096e4dc5d2154cb45695d48459a8662d4ca9a9e2a69717969175c5534f63a1535a95272d2c8ea6ca1936cb46e6e2baddd1d8f484c7d353728a8a915546979d1a1a6b3baf162b31364ab165719)) (br 139 (k 6 12 0x49ab6a3b14ed0773d9571f0fe598e32d98a3b4960fe2b16d564dcfc76962719cc3bd8c4ad3762d2c485474dc6dcfdda55e3e97) (k 8 19 0x9fa967f28c6d84c95cf62a4c5519d68d82b26d95d227f07f61b941266dd054f264c33b4aec7abc62bacb59fd5c518265527f3acc59fadc204be9fcb724c758aa7a32d3b435214adda07fab95e9d9ed6b16f1b27e4fb2c50d57a0bae3e9712eb19461cb39485154f6364f531758c50f93faa4b73942ccb73fad44c6a23b55246d8aaf2568d92658a3e973ae7e8cd1c75876a3ea3394a94fc8cabceb29e4c9da688ac9da499b6af3aca9a8ef2504ed3469a57ab8628db57d5c9f9dd6316a2d8af1b236ad8c646e56138aea30998aa72eba3861e943fde5631475a93251d86b124c4c8b97089fa569dc550d5493655d2b8cbb4579969d95d75a371f4bcbc26c5a9531b52cfe394b5398bc9f5311863ea825bb151f518ed314b17593f16a4c986b113b8fa4c264a996a1a8ca42b7ac69fbb52f37)))
(br 124 (k 8 18 0x14e71cac4b4a72c4c597c640c5a2a94af2e656314a7ae4e10b1a2a9a5154d5c9c32b50d3d15ea6a8670cb632f709953cb114e4ccdd2d4e53d52ca2ad53b7ba7e97c747ba7b21132a4a8296a7213256973512bd2123af78cc7c48462cc6ba187474bd3b2c65a1eeb53169a2c42de7ee323a5ca76f747cc586c6c8d869b0c5f53caf2e562474b90a596a3a9ccad4328a535453865aa1c65217b91d2e47b4ac9ca56af12b709728ebdc3f9573f8f81f54798a3e8cabce51b446cf74d93ea96286b0e27296e628b954c6c709525cbddc717) (br 134 (br 143 (k 8 17 0x1d490a5a6912257aa43a922b91d69d92d4eec64654922a82909664eceb2bca4aa36312262cdcb328ad2ab25ac873a2bc30b84eb28a8aae51de283fa42e1244eb474b9baa142bd525c8391446120430ad2a4b84d10c26915f1928a1854675ae50b89342bcab28e8b32c4af12ea912b3accb46d2ea71721f55240a8c52a3a5c95e51a3c5c91e9f1d68e8c258a5712384eb14f97a5a9fd653b257174742c97341d892122ea794ee111e48ae45a94e549225193eeb2a31dba924759724bd452a335185591674115f17172ed3473a565450eb2e45e3848a59a1541d882cd5e4fdd6154755cbb517346ea5d2b2a787b28c9f75a3a50d194d4c5488a524451c75a2184774756234cb74643a923355cce457857a8cb5162eb3185a97257923194d48e3ac71a94af54822a6eeb2bcfe2e56e99) (br 123 (k 7 13 0x4653f28ebb845a993f2b1224b96b1748495a6690a365e49912c4c984a34dcec25ca33c8b54c9511356554962294752d4b1348791a4a92c4e634d6d273192a535489615a4ab654a34dc748d96e214b14d8634dd2b26d4628c8f25cb110a58a6da65d54515515488852951554ae496879264b1565412a6564ad729094b8e8b52a5419d89ca8eb2a3aa0a5b4f4ee36af) (br 139 (k 7 13 0xab52c9b1523f8999689b9fccc4c6923ca724c9724756326d52454e71b23ab516361d2d999338da7e51cb9588c32e62a3856326d754fdda9716a30d415957962947588429e442aa4b92662a4e49b2ac9ac554b4fddaaf14a4d96e14a912a5336293358899a569ab854f4c49b2bdda2e62ad3) (k 8 16 0xab96ee31c747454c50a91a4b2a83495a4b9429495e569486c246e9a46d2d4ccccd292e5dcc56b4c32c541a3870d1d33476af2b0af2e5da49962385c662a662b240ac47f26661b149595e55d334fcafb3bb45783e8daae264c251b8cce4ccd312b579a699d5eee1cca916c7192676a8c7f1c676abc1dae365c5760d5f773b8bd9894da56a589b989868dabd330d6a5a36959c6a32d54e475450eb1513b99a4c24e66b1132619724d8e126ca99093355ccb8ca56ed4b8a330c5ddc2a2a627f0e114d5724db636cb69f919a58b55065655abd4f0a93169f1ba3cbc958eb30e367159d4e54d1551b58d2d23aa6a8e9399895a628da5aa7a88eb272a6ccca29525ad4562146c3504451bca72a58a384346b24c8b59ca325ccad31267210fe5496aa5cbddb37)))) (k 8 17 0x9ab84ab32c53eb2232952a49f24dc23849f9a89ad3d232b1563ca573f26c54c9f95ae45599626b4f95c744c9595269e768a9132a79dab9244a796ae116b1d8fceca7ac65ca768ec6cbc8b589b6527cc58ca420bf2b0a5d3e5a8fa86314752c6569ac6495c552157862c649ca5a8aa42af4d93927254cacada964d89b52e728f9455b4ed95965154a52cd453165a2feb4d966b191358c864eb67b5ae3e8dc8495c55c20edac83591e55d94b1a294553e722ae3e908ed95c6495a37155c8a5ccca98b0d966658d143592e71ce467c97b2cd49cab6c58f64d4a92bd571f0e1505353a9624d62b2b8ec5d37)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_2 : ClosedState 0 238 (0x3004000480000000000000000000000, 0x109c4109480800000000000000000000000) :=
(br 135
(br 117 (k 7 13 0x131051a9cdb98d3ca7a42264a3484db4dc344f50d459761329548537432b251a966da7a27aa79090b4f63b3708da9e629fa7628c9b36e9e53ced9e95928d4b36d274f5212169ec766e77115484a353915499da28d8ab324693a6e8ea7a2ee42cb1325a9265d98a455db13) (br 87 (k 8 18 0x715da549ebdc7b9169eb6c7ba64b527aed10d185ee7698a0e2955d9269b0f21a52a4c9da3b4996d8bb4d9dc4a98a7695b4da0c2729da4f194f5311237ba6eca2549918a9b46aa626c338e879174ed24cc541d0c90a628a92624d8a4753d465233151549e9e30845bdc9309345b16d62b4f724d325a92176c4c0f2608ea7cde5312b47145ab66d976628790694a8f2712e43f976a9264932eeb2a769abb4b54781c5790eca948516bb07654a427f314458ce610a32549fbca42ed0db458c651ab68d9dab1a64ee0a92e6f2309da62a2c9e9464b1165a9c43aa7649c855b46d071f0f25c91f45d264d5274f5da22f3150d355d98afb) (br 112 (k 7 16 0x36c9528ca732cfb44c86a6a8ea2b8522698a6e314b92d4ed8f8bb315f64194e6585da9c8332c8226a9cbb493896a745cef731025490a4e626419b629dee4a96a608fb29d474f2723dcd23ddf225d729b1ee3f92629d465d84a9c4815a8a70dd1326d83191b67ba428c92aad) (k 8 18 0x2849327c459324851976aa47ba2a769269717649ad4a305a92662a84c19c82b576499c45d90a5192e811ee89b06323b4614c47ba2672a4c519ca7ba9d323dc4a90a7292671284997ca6c769ee5d98a2ea38a329c9323390a5aa545d8ea53d6422d1b5d9da53c848e966a1a32f71ee98b6c46565455764e5197b9277698b134d9a45196a4b8968d8a3255218589b184b37b88b44c45bec9b5d80774593e733caecb55383cc856926539465da44ca36288ca42ed3dcbb54a94539261162996641a9c93314f22e94356ca72cd1f7b9b620c71284990a7a9a3a859424f9e4c28831bedeaca147691653a264f9f6935191729a51a42a73dc29d1641926ed5488f47cb32328a8c2ed10639a4d2eb9))))
(br 123
(br 137 (k 8 18 0x102bb2a4af0ab5797611e732949b2bcbb3044b452728fa3a4fe5a1cc4d22e2e768c222c5f38c62a6cab5789b2b4a5204d15d98212aaf214c12a6ae3e50d4b557bd924264812850b3991b2ad4a1a46529552459822461d8de8b1cce32ac5f579fc508f2408d2708b9284e11724dacc9cd8d0b4b8ed45d413e442ce62a8d32d46552609b4629427091f5c95e0ec9f7184725cb95986f2bd36a3132349527c92746d1d4f63286ad48a92d9e919655873a842ae4812a682176579537928a256d58d232758b8a976875254a52eda21a4a93e56b21) (k 8 17 0x55916a7a96b338c47a9e4d9973317f1fd4f26d4b93d0cada865995f231c22e63a9692d5754a57c7d1b1c2384b94b67a54c4c8f25053b5ccf64e4f4b92be922e5498d870c8c93997474b53546e32464a927691a82b9276a0a6b270e35cc742f91eaf8fc547094a5c83fd955327c4d31459a87270c593a729a9674f1334d9671d286a78bb7193662966e10a738d4f268723a9da62ae42d25ad3d1e23553a1abe324652127c24d76a794f2cd16505b6e12a634caba796656cabb18be2b48f39c7462cab4b9a662d4f45ae453d1eaf8fc5c50d4aa794f27d7212e8f29e239564ba6c5f4fc9f1fe7b0b2364d53926b1f4844fa173b52871a3ca72cc9994f8da7651a6e3a3454f22ca72cc9b1214663e59936972a435b4d7227296a3e8f4ec4ecb5a7c6ca1a6c62b8d5f0d))
(br 143 (br 112 (k 6 11 0x954853d46c9fa8aab8a16d9334a8ed5053329e430d056bb52ea7a2e4586d6093955d175e52150576475155ac4c484f98da3a46d2789a76fb) (br 87 (k 7 16 0x5597693939ab941bcac651856aed571767196a51d8e3a5142ae7e93aae7f28e624e4a92e4b590c4c4852d89c6c58d27a28713f9469096a127bcac638d149ec844c972a32d5f7154644c51d484b58992d4862e4f5218cbe46096a1468b265172d4e20e2609329520cb9bc8b52e6430d) (k 8 17 0x9323c0d73f5480fcfc555a84de7f9b12582176cbab9fc9f86e8b055cfe7a1e4f92655a285a222d0bbd8768eaad2848fb1a5c1256725eae31497b1a8cbca620de4ba6537a0a429ca167cc9c4c5527ca729dc6c18aa32563290a3628c9f0bb3149f5192a1a5b7452a210a7f254a369a7f1d4861a4851b4edf61fc93a6296b3e4c52dc8b06a328a93a6a7cc86161fced26290ab29c9f2a3095204978b9167daec8e9f29ca42b50a349d1b3f9da71976a989a9446d5236c90aa516236a89ca7171435625750a9248e28b4e442e3672885bb516991f68aa1a89a1654a1433ade998731deae4fa4d464f49e8b1a7286d151b4862651a4d15131456269ebb52e4552136d3d14690c2da6b9))) (br 147 (k 8 16 0x13d4cc4c62eed315211c699c746092e5194f22c9f23d3238d4f5c87515c3c91ee33155f150ad464fe1fcae35b56465215048ca2bab06d516628a8a990a33837684f8aed595f534fc57a7e7fa89534fd455052114fa9a7f15a39219e81cd32a9242b526247abc53ea690a8dc62bd3f45d8b130a5c652145ca2c4dc69e84d95626dc7193ee66465170f2e562be4a49f24aa42518d325d2108b4fa8d720735dd4653cc451cb44ac75215294f29f37758a523c22ced399d6a92a24fe8aa0a7a8aa649091eb90a928e8a90a7af953e270b) (br 159 (k 7 17 0x71aa6314e398a465a8ed48d3d90c4c89c6c86c75333e452e3a2d2bc8f25cc767a968a2cc454cb4b589c2c9b8ed1daa39c759868e12bcb98a8eb8593720cb3a58989d70b4de426d85358f5f6177904bcc54d506168ea6e91a736510b98a7290d1c136bb214c1bc84d94a4aaec852d6cae32b2264b956662535452d66e86850aa642ed1d62ecfe4293126d5ec589c5d3b) (br 163 (k 6 13 0x4852346c91bed0b11e9888f5bec6a78bf172aea591b1c247d2e6f132268ba9e22c9734d1e52cbeb915f24cc553e2659e469690d8d8539da5dd3cb344e2e53d6f85a2aeb1213b626af) (br 167 (k 7 12 0x36c7f52e665654b629db0d2368ebec16651c651da5a7a75c2c62a7a769c685c4c38d158e9c2699153e55e2cd0b4ddd611669becf94e6b22eca73b5153e475a830ba5871cb4f94651d50d374e62638cfb21a89bb5b717) (k 8 15 0xa98ff3307f99b8cc512352d2d484e13ae670d1c6296909b65dcce1b1d0bb3147f86c6c6296f8dbec4fabe242eb60cbb24c8692146557a9a827f0a0aeeae1fc9522e969f23dda2329caee7a1467dd5c47d2d1b3ad8a14b61d767f2ae3fd7d1b71c4ca5aea899d6474b926c4b6af134fa362e49b44d1e4ec9b3aedf0b06e4dedeaf91e26e7f2fe8f258d32f830c854b4350b39850ce68b46c9734d7212abb214c122c972668f46cdb4d83bae64dacf0d21690cddd62ae4baec8b17f4dd76459fc145bf9fdda62bad4b63ca5a869b94bad98a71d7c385434dd4b26d764ba3e261dc8da3c9b1194b626c51f76f1214d5f648626ed1314b5f63ec9ba1c555f17))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_3 : ClosedState 0 238 (0xb004000400000000000000000000000, 0x109c4109480880000000000000000000000) :=
(br 87
(br 113 (k 8 23 0x139504a8caca7abaa0af254cb44da4e5496b2124e96953646769a893acc3ca3cc59e88eac6a2a6b1f4ed4b27b2746ece4bec2ad8792a6aa47d3b52d2746e9e16b1fa4837a2c70a8a9dc8c9daa6a7c9c575b72fa18ad19fc395aa72651b1c29dd74476b29aa9259d3cb59585cd448d26d27282c52a62715042ad46f29dc230f2b4f54b2cb23a2979938c523c51e7296a7b5d14723d16531bca9a4e95a6425656b589c649ca3e8da4697ac64be2a50d1f5266a4bd1b48d354551f709158991f555130dbbca373d8e91d51e9f0f14f5058a4da4e27691a6d272a64214b4f2d63a0fa59cad5f52d1f4f55d27a8daba992568da9ca3a5697ad632f917f54ca32349aa2c469164511aa99354594c610f94752a4d9bca3a369aa669e312549543f1b69ac6cb8976d0afaacdcd47a094326d192a3355a94367d0f46d4f0d) (br 109 (k 8 16 0x40d1b45c878a78cd6c87a4ead9275cced8bacc28a72a6a1ca8f29cb396a4f174bd1b8c93526b3d46d3b87d3c8a93990917454d6ac6c0ad69b22e97a468aa3c3b62eb38cd0c15ae1514ab90a6a0ef732e64cabb3d28a93ab62a4f4ad45e3a49c9ca42a2c5e328d921242a2a9e9ea7254cb58ecec59cd61e1f4b92b438a3c2f115211731988e91a6a8ca42a781c7ca2b42a0a729aa5a3096229c5993653ad459d748ea8a47eb2a4c5e2b2b2325054347c47a872f2a32b166a6a8f3522e87a569ba792f4d521b18adcd52d2a32b40ca1cbd0f1669092fb9c7e8a4e5414852f2cb358e88d4d5434ac2e4aa4ba6e770d) (br 89 (br 134 (k 6 10 0x52d3e3690a328ece4a0947a583e50517b9b0e239514bcaca7a2eada0616d4b25e568fa368ecd4a394f9a926aca272d) (k 8 19 0x2ce8da9e93a1e22c5393ebb46e3f153e456d6791a96a3a4e12e91a2c7b46d5b2b63e23a9ab0f1fa7c0ca9976ad8f71724e455778fa068ba5b430aca46a3d14e114f2753e2aa0a7290a3e312b4daca8d054f8e8aea9f158d853c8cb553d4b25df21f28e98426497b4972a4c5496b162f2b0a7b29162d54f264a79e94528c7fa88489728b53ca76285acad2d14f3d7c8a2ce51d4848e98b358793949c850b59a8a793a7296d9405da28f68f2949555cf28787f246529ec655273494a8f2152222d0f24572c58b93543ce12e5da16b56547a29c2a7cac53e6b0f46c25a8e6294f272ca4fc8e2b19039544c5938c5959da2449903c972c5459513e933199c9192d4ed9ea822f25ca3e611358d4f4ed909274f4a9a472b5062a505232963a4e46922e76c6454d1d45a9e8b9e449a665b13)) (k 7 14 0x464b491a5a51b4d88f40d2d46d2f8c90f2f91726d3b46c9dc3cef4f18a1da97d3d1f3d29e8b88bd1497d3e329ed0c8a83ece6329ea5a4e4f9a089cc64aba8a52cb69e12d8a94aa93151976847a864d98b390ef234b62f1318a4a89ca6b1712b4f504ee27689d75411224ad3cbe4bc91c5d1f1f037a468d1f49523c46ab4f2234ad23c9b54982a7))))
(br 137
(br 101 (k 8 18 0x11f43c4ad2e429625495625cb32acfa7f08f9f52e692325482e869769028b1666312c5095a930939faf61396695a5c35942568fa76aacfe91049afb3f0ab0eeef2b22cfe9b2322b4b325c3712c4b95a552acfe2acd21167f4d8e64f21e18c559f4fe34825e567f4d95c569322be4743d263988b4ac5b4d825acc330fc5aa56058a65d9f43ea84ad1cc2ba6d2e5f0b54d89b154694584f4ac9595aa923454a6d194b9bc769213e63216a4b8c66f26440b1e37a2ced4d86f22ced398e322a96a4e9b3ea3c558e5548ad10aa9488a79f4ed344aa25cbb2b4be2a4ab348a91029925cad2ace621e7d0debf8fe8791d0d24e8f4653677) (br 113 (k 8 16 0x43c959fc1f415c5cb53faac284fe4ac70a1e77519bc21ea51f4fe05d1a4910bcfa5095a7f55870a8c7f2347337a2c4acfe0fa569fd561fc8d37a4c46522485524f56a24e8b519328f10f3b91e15b53cb6c99fc6f1dd569b046ced5b22c45cacdeb985a9326b06c3b4ed2b9ba1e0ba3791e8b52d631165aa8d569f08d8f87e87845c5daca8e9191c3e8d248ecc8bdec8ba6d1e2b240a8e8ba3cae23cbe15a55cfd1922c8c91a773782428ce7583194df592337d16138aeaa6a7245c6a0d6712487e22c913dc8c4e5365498a5d2953ebb) (br 85 (k 6 14 0x4653d0a98f8de4f9dc970fa2a8d248a3c4896a24e4b53da791f191a49ebe460ce4fe394c12b87f23d1f4b8972148b294e53b8ed0d27cad53eb3) (br 81 (k 6 11 0x53cde3461e8f9dc379da5aa3c195413e96a245a276a7c12f5f3ba3e878a50dc9b91a91a1e4b9f42ba6cfe22d4f5044a98c573b4b5478d12d41acfa5cc8ca5172a0bb53eb3) (br 79 (k 7 14 0xf61c47b2671216c433589ca4c3b9af3e911a25a95a7f1e424f122a98a56a145a90ae50994db040b6469aed649af695a169710b3848d3c88ea6cd216a52c8491a969dc5448a432d5491d4f4d17c83791652926485da535a33748cc14f6322a71947d2d3e44dc5c62aa74134672bb) (br 93 (k 8 18 0x1230fa30a9e769a30f11a54c7ca79267696a22c5b116531f2b51529eab2ed16a931eeee4e49ca33230ad9190276e6d878b85aa2e911525992a7d24e8e24541246ed2d47e8f14a4a919569524d87d14ced1ec93254b32d4ad29696a73171195496656927470fd1e4f05b278a908e9ba2d413b496a4317479213451d8795c505c2858958c90d4d8ed504b51f51e5f14a17536204629caa928a62a7a9124cb51ca3b91a9ea8448ab51e6f1f234a72283214b51d4e57914a8dbe53646a1611f374752d4e63297) (k 8 20 0x22c7f08d2739b61c1f8b246a8f3707d1268b8ca82396b2505f35f0f2344d21f4d17cdfc1a45924c63aca733f3f8ed264d187a3e24c689da7f2784f3942b4d13b69e0b88e3b8f9bfa7e7f47cae22e1f204570d13c8d21f4d17c8768fa45d7d0f8c91f9c9fcbe911364ca32349c2c108ec3e3226ca1349f2b51323145718b17504ed1367d1ca52a652224d6a8f1163593642c9b56d2b0fe7e1da40a6c359375f4fcfe1168d936572c47f4789b8788b46e3e97)))))))
(br 92
(k 8 19 0x23254a4f1f4343b8de8ea1b374ac1ca8aa3d2223c91429194552b4354654a6c53d1e23d3695aac548a32a48b8a88b8b89b86a9c43d16478da3c83893315594e521458a7a76a2abaaca1a9ca42a3c4356246b152224f1f1370f1162ba7a769a28f518851e4a3538768aab286a629ca914f83172b469168591f708395663a5f2568fa3aac9c37709f56cd655a376308cac8ba76a6c10b591c8bb274bacc2148b2346f4d92b45d4f57c8ccdcee22c8d22a9314f8aa32a31175b4e14771623aeeb1a4e9da5c455464ed2e5f8f87c94391a9a97c652126f1d47c99a8268a9f0d21a8fa9f1542d1ed3062a45664f8775590a1a22ad3f192824fa9f155184fc6552136851e4a3232a7aa54ee3)
(br 112
(br 113 (k 7 13 0x29c58ad4912ec5397628c8529d75306b228cf248447926508ee4fc7d43548b51f49aa9c5de5e91d76331522b1b07f22c775998254848e868f4657625f4353d2b5386f4ad3f1708ea6a7d29697a6a8f316328aaaa18b19a4a9e8f8bb14e9b24e870f) (br 105 (k 6 12 0x7d1794654f8fa7aa19362c4a92849326c9f95c549e95a4de329194f8e89f959214751953e3f0326e4bc9f95c2c24c6b0ee4faecdb8fa8614f4bcfe9b13685a7e5717) (br 109 (k 6 17 0xfe47acc9194e48d671f1278cd0c2d56653cac4ac6f47c8b2d4a78cb32c4897c66f222ca7b493d4ac4d94e42c64d23c9531511926e9e466862428ca3c90a9e6e16aa78fc0c23e6e4dcbba7a3f0f) (k 8 17 0x48d3d087a2e9b8cd6c0818ba1e5196a5895a8f8c90b43d4f4f24612f479829b2c4ad2944095a60a9e334312e47877464ad27c975de2ea096a22ccdae687a3c4797e9e2c687a437521e90ce4ad3054f1f15a29e3297a468da3e9697362c7326d3b2a74f4761e0fa5ac651d85cdc45aba5396a4dd434ac9ac7c4fd1f3f91f2316aa0a9e95c743fa3e4fa9e28d4e0ba60cf56b198188c91947a3f0325c778d84f5453e69f374ad414fd1b49c49e7a95c848cc76165bc9f49c93a5b7324e9ad3d5b0962fa9f1f23f4307f47c9f489165acae2e4ad59665891e49e8f2b4de44f91a49d23b0945ceb122d48d1f583198aacc42e9e23315097038f81fd6a4f94e4592e60c0d0b2b21fc8b25cc18cc5566ab))))
(br 142
(br 82 (k 7 11 0x53d374ad1f0f250a9c4593253951184995a88fa7f0342d0dbc8b296a45c662eb32a22644cad48ca461a0eea32461e2d49393e918bb8c5aa2e1c62a63f171f48b3b92e4650b2b49b53aec45c994cc9f95a9e9b94f8f83aa2c6f2651ed3) (br 77 (k 8 18 0x1a6539575b36c9927e25d8b2066656d7397b2cb32665389f28cd329d329c9f33d133655419e9f254d5440a364ca727c8f92a5732051b86d3caca1e8d91b4ca727c86926497be61ae311e979a64f946538814d5665d9b60ae5193e5d9666ddb454cd61e264b385cdcbc8ea4dd2fb99024b85dbe4db4d50b40c7193e5dc5d1e38cd653cbb2ace3b38134b1a2a9aaba73374d50b40d172732f4cd518688b43c3fd3c9ac5d671914f3f8d39fade978a13796f4bd2e5550d4f9464bc9f559674354e4fc9f598a9465b72b) (br 57 (k 6 14 0x479c7170d32a51e6f13e55a2c7c95a6126419596216cb538771c4539034f8f89f29dc61625d9b6699dcf953ce35850b9b86b3124c9f2cb38cdb958db34c7286a2aa6a4d1d44b9a7512c6327d) (br 52 (k 6 12 0x23c478fe5aacc2d541599b69734c598d65091747d3d22a8b1bd1e14d2eab27a3b8be378c2a092e167198b96abb176959567183959a7c3a89546c81588c232359264accae2a7d) (br 47 (k 7 14 0xb14551e378ee4fa2c38d464fccc254854556669c5d4126a254b18c9f2b5115394b5215662d4ad2c596990bb36e3e6584cc7cca24e3fc7dc6b3ac223e793e6aa1557336c81a789ac350b9b8588b13c933593e6562ed0b2d47290a1296b5126a9ca9aa89d44d0556552a3a96a40ac6327d) (br 42 (k 7 15 0x72c5cb50ab2cc7727d162ac9f9996aa0cf48ba6a4d14275266a091f8b96ab10d37c98454c54329398789ace4a98b9f23e5394ec599b751134611d61a4e4f97187543cb142e6e1e58942ca9958a72d48107212d444d1829ca9aa89d4304d3a28ea5a902b18c895a9eb0d6495aa62a7d) (br 37 (k 7 13 0x11f43cb310b2a576559666591971a3c22d66699dc23d966d9a67f14e5984511ab31c63e1fd352352771887994269623a9dd4f46ce35850b9b8db25c71a3ea7aac4b8d6bb2a2b32c4d38c8a79fc59a8232ce31f4fe567d) (k 8 18 0x2cc23b8c9ba3e65919719f40fa8f1dca76d91b3789c8fa1c8fe6a2acdb34ca31b6b316669956770729467d478cebb176659c6a71181fcd48101e671bc6d902a716d3c599961fc9f4fe562cc8f38e9eaa8959966dc0d1542e7a4e454af2c4a829c9f5193e63e9bc9c3b83ea6e9eaed1e4f91f69a5623d963e5c73b166699765183aa2cb545c99478ae23cce2ece332cab34cde2cc9315aab34cfe38d3e146719665dc7d0f0e22da3c8d8d64713c5723e978992ad1e8799c5d9965a942559bc868ee7188f4bd0f8c8db32e3e95a9c9b8b9b6d3546c6fa78b9b6c9348c3f46eee7f07e24ee69f3e8dc25c71ccc2cd3f6b45d4129ec61f31f4fd2f27e4e464f914691a78a93e67641))))))))
(br 147 (br 82 (k 6 13 0x47c53aa71914e9aa5b2336c4b4d38ca3e9ca42f91f31b1771dca712edb34c9f18ab38ca6aaa89f4d657170b32ae5a90a9f0b) (br 62 (k 6 10 0x4851f09b958a0b8e3f1546c4d9a62cca734e2a71c64969194e5212aca7a2862c6539485a6f91195994ea19195554f4adc669c5c9b9a70b) (br 57 (k 5 10 0x23d1f23e8ca16cb1224ba3e9f2ac8aa9ca30fe8fa2a8bb6c53a2ee3) (br 52 (k 7 15 0x95aaaa1a7b2109b958a4a434129d6b53ca4cd67b151498ac7c45566539b71b28e91936a684d8de4fad54f29ced8ac64091a796a1c98b194851f46d66539a6f917329eb793f2b5994ea1859c64a74adc669c5c9593e5594e9b9a70b) (k 8 21 0x42d192424652b8a92b8bd648c92b8b9198aa17450d12d4392c566698479564d8ce3b92ecb28ca1a3edb0ee3f91eb38a822e2ab32acdb8d8b325c9b2aca31bcd336e064ad4325c2d4952c4c58ca569faccd38b8d307caccff2b8591f16a8b9a2b34fa444bd2e4bd361dcab38cde1bd4e2cca74f9043792e9f8db3f8b32accb4781fa5c6f0c55995665a3c1d50b38d966d9fd224b07990a4622d41184ed26e2a1da53c563627cb54cc6f3449b1167694f158c85ad1b488ee4ba826896ab327c8ca42d37c86289f95acca750c26cb329e3295b8cd38b89b1e4a93e4a734d378595490a462cc6f23c9728c9f13295a6e2a28ca727c244b529e2ab334ce38c8264b559c65391672147ce329df207f4896a4badeb34ac8f27ca714e95b8cd38b84bacd2b27ca329cd34de165f))))) (k 8 18 0x11f45d0b18ab4b52c48ed5e4f21a67158579346722cca74cc3434ca74b6569b9175997681a1691a1ef9117345a19c8f23090bbc9f3210974c8f2378516894e29d7627d0b3e42d566539564b8696d9a65dd945396a349a24c903a11c88fb4cbb14e23da65dd949a2b420e75615347ca9a7134481a88998de912058b190a3719b669843e9eb9ace4ba6e485154b5970d21686d0c5daf2aca5a7c9333d4ac9ba7c9ba8c9ca56a4a2a11f0d2a6429190d4dd4f8793d48e06db1374e52b4bd334861a9ea468ab4c27e1aa1a4623e369bb8d373b)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_4 : ClosedState 0 238 (0x3004000400000000000000000000000, 0x109cc109480880000000000000000000000) :=
(br 87
(br 139
(br 138 (k 7 13 0x214992e43c8b24ca542652b672574b17661cbc5f45f5989ba1a3e2e459d6656db25a8fa56b1167a29572d92226c45a4c7529db65a4348f2914a96226a69952531dc2c5729b2b6421329b5abec9f831527b9ab6b33ed432925c9324a87f6da6ca1a3aad12b4f9886dcc5234be1b0f) (br 118 (k 7 15 0x136a9d64a9315271365ca869398b311536565a93c6454c8434e5e8fa6a9194347cb39c8b144d2f9f8b344e9629cb38dc345165e8d848e4da9555575156128b49969619a85b244be9163cd1513988a49a47910aa990bec8da46938a712ab350e6a909f70f12f23edb486622a6c2c7e5b03) (br 143 (k 7 18 0x232933148cabaa395a0cee6cdb0e9192e55a3cbcac690a9c485d6830c54a8ad46642b312f36ce2bc8db598b148c69ab72fb182c673632ceae2b2772339528353968a7d64b19fc345265a29e625a8b190becaf921a196724cb1549414c58b132428998a0773faae48d3c9ca5b8548490ab4a4c6576f9) (br 163 (k 7 13 0x3ad4b262a4a872113c458ea951c36bd2352e1adb16653a863ba568c9a627e61c3503ac95b555674ae961278ca9e95acd573ae26c51438ca1a96919525414b656b120686881b6cb1a790f40d0d53d4e4d523484b3436860b38c9dc5304d90a3c4e63286a7f8553e26bb) (k 8 18 0x4c555394a50e525662a09315064697a5b7903c8e2654d4e5478ee23df644d664d8531152a23c773ecb326c9b65087d3d132b51e7d9133b84abe4e11a5367529e7c8ee12a97be536899849aa5a9c9433ec96d6eb2434fb56ece53d5b21b433ed2ba589b10fadbed2b9789b1d7731865dc654f2624ad2f8ca5b5b8994f59cacacf5b52d2f12a9b50c96a5e7cbed2b1574ae62938a996a7313c1889cc4f924e97c648cce47dcb444e629192f8c87796d6ef225b5b20c9b4bd2b2b6fb25a9c9658cc4edec50794691e4d92a21e979e414a7959936499769562a9c4b626a4a868c9f65052d4e58ab1)))))
(br 147
(br 129 (k 5 8 0x8dacc3d93d2431f6d986a728e95a3e4191eb108b1f566538b361b1450c9b6d986ed) (br 124 (k 6 14 0x898eec54acfb29c539f68da2644d1f3ec5953d3c9731946d8ab325630d419889e962c30b12ce8aa6ad4a78c8b530d194ad314f6428f83f154c38ea367db8cd3) (br 137 (k 7 16 0x76a7ac195c2f9376f12176d1c23232bb4fa3b53d4d9fc3b9f69097225d36b12629095a7dc7c98a8e36d5751d5948d3d4e454c852da08264b9566628ca5b532a68cd9d3f2a6a0963217683e91f194e48cc856a4acb0af32d4f539a7b8c8c932569f647838892428ee912948d264ad23dc60ba830736b51d624c5154658a5e449262a0a7a59465dac30b55e5235062a4e52d4658ab3) (k 8 15 0x4bcc171a3e76cc4314e3ac949768e54feca1c44851a61b8ced314a2a425aa9e6a28b8b34e5c93f21243571824ccf53fa08584ad90b8cdb91c5436cc31219a8ad4f5b648646e316aa72c62b1d11eb394e27df630ced53ca78b126a8ecf44aa6a8ee952345dec6192345e6c54d3545e2ca198123e3298a6c234c39aa5e8ebedc614fa5b164d935475f6e30fe9dc7c2d5f6a73156608c3b1472b63e98b8c475c69ea3e76962fb0978ef6318d2354dc63fa6c3ed4f71acdb70f))))
(br 135
(br 83 (k 7 15 0x1154751b47d23062a2b4b51d6617a9b35091a3aa69e6629a9199cc8422b190de1c9268aa347f15d98a2ac54d4993ccf4126fb1ec47aecf32f0eea99162648d5991f4f5d646cfb61a8c7c8b32ec76a9eeb9c8c5ce95a428b33ad3215c4554d2f608fb0d2eb70a548d9f64751b4bd23719394f5d6b1) (br 75 (k 6 9 0xc31666da4c4d9d644cfb61ac41e493384349367dae8e14d5f63ec7da3d86bb08ca375b4d8a946d157d921899352cd3d4663eed) (br 59 (k 8 16 0xbb3140f2bb2c6725d49244d49a686d92abb454c51b6b1a79f48fa2a53d76759064d9660574569ebb314b1b39c636ceb20c9b2cc5d96262d9ce365ef24c49b2cc58d9ce3c394f2c5150455369ebb2f2eb20c58a2a75c4c3facce3a3a2c36e3e51ca2a2b312264d6635d26387475c638d4f58a648fa3647e6a26e7228ae32e53b97897a72e34d49b2ce42152a6cbd1b47d3b26d2189a7a53c8347cb31c29ca7ae327b138cbb44d4a92628fa6ae1475c625452ddd76485354f51576870c851d47d154ed3d5898a38c474db97a7e5453d4566377e38992924c9f25126b851f4a9db852aaebb36c97a2a9aa3ae3cb92f4d531c394544d1d4f48aa3f3f0f254a924ccd6cefb) (br 163 (k 8 16 0x176c1a5f430eda1acc177394c52f8c8993b4b59ea9f131062995a1a4b16d87d44c8f5dc7c4e48d8c8db52e5e9194f9a88b3b4c32d6422863edad4f1a52f296c398b8c47a7e6d93f14cdb8f8ed314935994f2cf4b62d6b10d70972a7c6ca29c298b6dc6671b64653d53c5da3e261871329ab630d2f3ae8630d06176693e4c3598692c4f98f869242b14bc47932c371862926b30f66dc7c53e366db8cce27049acd1f38e7a38e42a58c389a5e16a932089322db623c835884998ab308fa5b16b5a366db8d4f338dc2bf3d2b54f899214bee64651b26313b3ab64c5354bceba182b5b65f23e3e464769325aa8b2f47d3513da2a27212ca4c986a7cc5c657) (k 8 16 0x48626ed264b530d4f50c5d9865f1362c5b661bec46d19a691359c5f978c328c9fa9b8c719d71f18662ce359876c78b317d1f38d3e1f7af47db611d48cde2d4ed3ee5e2d48dbb56bc78932469b52d3ee309f71a3e7698ab323eeb09927c8f71b0ece26d2f12671acd8f1c69da7cdb0a7cd5592367da872f25f237185546d3130f5638c832cc8fc18fb46e3f67d38499c6b30ed8f13671a7c768fe49962599c68fb6c76a2a588a7cd5394c498c748db1698cbdc6474f98fd9f2e0e359a8d2f23edb0a33edc6619196d9d767c389ec74f948c6da46c5ab68d9f675cbc4ccc4c318631566c78fb2cd1f6dd5eee67)))))
(br 159 (k 7 16 0x11f53c958fb1c65dc852b48ece16ae32ed8356ced4aeae4b89aa36e3a38ed1327692e5aa5451c972d6f2b1ac45cdda5ac863f0d0952c63f1d162908b396a3b4b5abb8d434ae5e2b26da7b4512e9126b212d5f7150ab239f6264fb4d8fbb38ed2f8b38f8a95453d2c4aea8261c54ed11b1f3b9210b54e4f94c63f515b4c557e8e1266da349b2a4ed4bc4c514978f89595a9e9626dc7e8f03) (br 163 (k 8 15 0x2371947cb384aaecab36cb1c6dc638d1ba794b46d5795a26a18e34ac389c659a431b246276471ddc763139c289cbb4b5b992d273792cb631c4b3a7941484b195bac918dea08c153aee3f0d12b265865d876a9e5aa82eb2ee3e55d7363c59ac690c7e27152365d9a62ed394855746c8dc4e3ef9256a186725c7097256bb4c50cebb23626286a3379484459c5b65d96a8f242b19212557648d73485b6a71791c456c85d683121c38909bc27d7ae6266be264ae2352e91ace3f03) (br 167 (k 8 17 0x11b47519454f93ec7586f3ed671f1570522aa371f8687197661cbe2a08dd9e2b1f7d85dc7e06672c6759675548ac34834acc53ecf9ab84bd632a84bef238d5cb358c9784ee68dc342c47fa8952afc4cf98f8b19d7133b4c5454095ab954978af7304e1a7d9f31fc382af791c51b2ce3f0d21b1d4643ae3f153e6ee770a5b8cc53b61a436368c8eb2cc254a35986fcfc351b06f48db6759669885586a36452bf638fa2a4bdf2a7) (br 171 (k 8 16 0x11a1e45d2666a5494562c5498a5a8ecbd434ec34eb6b9906236ed315f610a9b254aca768da62fb1da7d32e5daab412328da64b5262aca8ab1a36a771a564aced264c29c7412d426682485632cdda5adcc59a569746e3f0d07098ae32ee1a90a3a8ca7a3ee3ef92824c9f659dda6d9411bc16d23719d6990de52b0cfb1528c88aed3b8e33ec56acc264fe3ad1a549dc234a91c4ee8da42b191e3e26ca947d2f13) (k 8 19 0x58d1b0afaaae32ee96ad93695b0ebdac634ceb2651b58e3f0d21a8ca3ef90719a65dc8461a571b16a4c9da8dc7e1a28ae350cbb34d1b47d2b8a8a093276c7cc3818d32ecc546c8dc7d4b7d8fb48448a42bb1135dded8721a5049989d8ceb23634ceb2656346e1a899f31f3b92b38cfb1f671c7c3ee36c39d64351b2cd133acf98f9dcaf670899f75b5d9039e9264353d4652d21b1340dda4acb1c4e2a0ab76963034651514576c3441a368a8ee89bacaea8246d137daec7d91590a7a4aa2676ace3e9712148cb1a6290883772a657b9921569239ea564ae1a8d92146d632ee328a91b2edf246df64352b0e386c8481c74143bca42db17748db67b81a571f46c8da5a5aa431913695a96619768dc545dbe438cbb90a5a8da3efb978a6a428dac64ad6325ceb46e3f0d10d8fbe6bea7))))))))
(br 83
(br 135
(br 97 (k 8 19 0x25cb332d6b3eceb1f6bb11b32cfb4b8da2367da5cf2398e31e51b3f83d93697428cb0ec9b3ec66475157284fb04468c27d9e51b5dcbc27cf28d899285824283ca648572d2c3c8fb01a2053242d0a9c9e44d8cd2e7588aa04752b4850814b932509e58215a769e5773d10b4541e50a1acf52e7588ea32796086095a795d90442d6f233153b450d1b4286b3d237394b8d14f51b759752b51b5dc842b2409db3d4349b4652eb1031c6ceb1ec760fa4090b6765d364854953d0dc598b05fb3a6efe49c9b53c5d9363dc652fb983b0de2709bb998c42d4b8ca4e90c0e6e27a4d95ae5b6e6359df6a3) (br 101 (k 7 11 0x2a98293a429b0c122d361825a9169b93a5448c9367c811ccad8eac47924e7d8a93047997879a58614548aaa4bb908851e48b4e4ad0964db052a30562e124e263354dd0d4752a4dd1da58794551d9e88aa6aa6e251d9092143562eb) (k 8 15 0x1214e423c64909169e9ca59c379dc8b51cc41e6b24c8792c5278ca72163192653630479348b52ce3ba8ce71d12a4da5e588594e458c642f8e67951858c65214556a26cb19172128c1ce1a90a6a792c552e10f2588a7c2d3926ee10f63ba6c3ea6319518a31e552b9294608c146c60a548da8d214d8a90694da964fb045522c204be11b16399e521709212840e7533ec92a79e424a5453cf270ab54abb15a28d152722349251dd446ab4f228f0e52d374f6a225582eb123455464aa425884a89e589826926a524de4f9267912a519633924e27cff59265d6394498f297132478fa3c8f6b12328598aa35c8bb2d43ad764ca554ab3)))
(br 143 (br 117 (k 7 15 0x346734728f792645968e27b47ac93f31505351c246ada93952aca6b21146588b129858ab2531de9e2cd219588d28d2168c3468a5628d3d0ad939c24c953791a22095a95e3d630d128e726090a4cace071d11a629529ac6c384c54352a25567234bb35856a2c852d4a96d92d588d190c5c214c13488527cf25c8a3255324f5211a5692a576254592c4b955c2c3ba424865715) (k 8 16 0x28c7f22c4a963031829ca32bb256cb36c819164f43c91f192b52e1524b91a4f96335cbc56a73211829c9e5762ae9724233ad47f22c1fcf290aed662d4a910a5ad3d0d454fb6db84958ee7c9f68aa324e5354b51d3ecf91f319455c2455b72709ea3256a5c8b15a95953337091915ae15d8e13ed194564e8d9cc2cebaa424917381a9e3ba3286ce44a92e1e4c270ab57623256aece53edb6a504863293a8ca7aa6068aa1a13993a369722c2158a31a16a359956b9)) (br 151 (k 7 16 0x9ba9ee11cc4ba943395a8da5a60a6c204a528576609624d45da9616315f681b0c4cd2e8d976819f6db1f630cb9476361870d99b8c11b7db8e2e6d99612e3f946509c652cc53d3e47dcb4cb85a2a30d7323a90b2d4381a3327) (br 155 (k 7 16 0xe30db8ca430346d1d25ab593e23c5727e6a7694b0b11e4fa3690bec52c9b29e8c94a4d93e47a5576588973b4b51bcbb53c8f6d9863144d9d6a7aeca791edb0f290962c381881dd53359c5c98675d2e1612152d3e47aec9746df630df317) (br 163 (k 6 11 0x12b38ca1a5630cdb32e3253e470346c659c6958f9a7c2ca799695c548a8de91a36fb0be98870a3c5f5bec6a78db38e4e2a4b338d720fe90a5c2df2147aecc153d860b1a7c35031bc37cadd717) (k 8 18 0x50d4b2168ea868da3250df281852b8cc340c7e8f15c0cee15d8bb6185dd0d334b852b8d3352cc3938e3434aca426d8b381dfcfe5cf3f1711e23e4e6f1f640d334aefe30c91a32cb454f9116fb93a7c7189ed0ca0a6b2b81a2a247157d861a5671c34fb40e2f6f1766191b4b9034541f8ae8bb3f0b93903454fb2065d91f17b7860aec8b3ac2948b85a327cc9d3f6709b0bedb30e2a2a4a4a567d91e812628aa42ed296168c8719871942df22b6a1cc4e34ac6d9c66186d9872b59dd70d12a90962f90b330e4e39a365dbee2f5f1d63ed193e4c33ae4e0df15236f942c6da427d8973acbf17af85f1cc9b30d6f091b2e068a93d85c9cfe3ad0325685a2a7cc9d3f572628ca561873d4cd2b8ea361469e92b314acb18592b8a8e37c8bb21695bac81d6446cc386a0695d2c71a3261ac471b6e2f4f))))))
(br 79
(br 135
(br 97 (k 6 12 0x2e95c899fc9b82ecd4eab594b0b22b332428aa3285a66219131e4feed043338e63f96a4587f22cb59b89ac84fb1e48b8bb8c484479e66e8b92ebb0bb9792789b14479f6a3) (br 101 (k 7 14 0x53ece34499ab96353e6e2c4c59d87f4ba440fe8c932918a891858ae5898b270a92456716cee464c55466e1f52e93c4c72959176629bd3524e6e3448b23899aecd1304e52647f3b860a55212c4ce3464e9b090aec7f38cc53788b498954866ae10fa45932079544ee4baeda2eb) (k 8 18 0x22c3da16b188599ce6a787b89cdc2945f7d8f6899dd571174988624e167687f2d4a310dc61da910fe9b1f56228d8ab322a8b9267691758bac3b626718908f94a8a526cba175633f0ba1f56251d441bc3f3b67223c923b4d11bce2294ba791a25190c4d9c2c11753052a2e8bb9da75a76793054697963870f2175a226cde4d5394f519485da26ebb573b9164653347c544c18ca3f1312a4d8d19795d3453f89cc458b121dee64d6631d2ea9fc866e14a4a9634f1221dcfb7094a730ba58a422558245a6c98bae2e1c25f2327091b130ba89982fb2268e982b33ad2ebb)))
(br 147 (k 6 11 0x1132c5334541dab1315f6d30b12961662accbea6a34d8a998fb8ab0c2b6068a852c2d151327dac4c559848c2d1d12efb46515099305da54d17132268abad961d652bb4fb474b131519455a71f) (br 151 (k 8 19 0x759f60dc671fcee2267ca42859deae42d033ee6e504b5344fb4baec9909720e169b91e4de068a9f6d307db852e25e26759634ed139bb2c2eeaeb190d454fb99b8c3ed4a4d90b27eb170a3a2169b4dcfb47c4da949b9453e5414c5217da3e23c6b3789b528fb9ab8499aca9a9628ac74a29f2a0a3a2a54196a329cc4d762731340d154add644ceb34d560abc4d15afb5ec39134753555a6e7daed33718565775b0b1d6576e34cd0b4545c86b1feca999c62ecd31fd8a38d2b8acd41a616999c662a958717) (br 155 (k 7 12 0x5d966659c30d1775d96665c0cfb13132f170b2173b0791a4b98eea94e57655c91cfdc61529c8d24b9c2bb65c4c71ae40f2918196a42d034b83ca42e153c90cc458a6685c74465da8fa17135d858a42fb13570a3a772429b6989896f1da91cfe2699aedc62ed0b31490cd58717) (br 159 (k 7 15 0x34c9e962234b9869f28a9f68599c43468c4cfb42d765990b7592142d153eda6771f642d66558ab54c5d3057644d96970485f61cc978fb84246425292b31474a59634f2429b1595f523bc97d48eca24d23589316290d4c5db135d8a7aec9b7589b2d42c69e4da26bb1c246a6a85a5c8591376962eb162a5c0d6652c9a94b212ca52a1662c4d86176952c5211c298986fb24299a6da717) (br 167 (k 7 15 0xe332c14e0686a2a858eb38d1532cb33ecf9b3957bb99c19c89a17571f7775d96642da67721a7da062c6ab95659cc51d3850321a85bad2a256ce1dafb4acc5a585d172ed48d6214b515414665a9caed2b09996a569cbae2717) (k 8 15 0x85a2aeb44cb1a6643515698ab32cb3455d61671d384a52e47321a85a2aebab8469730d454a0c0cfbbb99c90aa28e921ab8d1264ed12135cce1a4ce324ceee2e62a4cdf2123157d8bb1ccabbac7f899dc3b8fe257574ec588991e6168aa26eb07975ac70359a66385332ee8ec0c89bad9652875a2652924819f289ce45d305760ed85a667db84519631d2949092a5889985a2aeb69a5c1cd770dceb246a5a829cc4c89a3c4e6269b2469aa2a96923b7a96fb5da5642c58923119364e626bb079306264d9fd4b1628a93185bac4b5418fa63035991542c58a428aa071f26c4d5c247e3a98beda623a98855d5d235053989aedc652d210a55d90b4bc4d8717)))))))
(br 135
(br 63 (k 8 16 0xfb1336ca32cc11d5a4c946c30ad5d98665b84a51b6672267094a0e689a8c48936708ed89aec4c9a2cb2ceee770814d63a49897aee262ecb5709134bd365194a2ee4851db99968b25e90c0c90cfd8642d1d4d49ae9c899874759cdc1cd221374fd634f708ad2b2b129586499373b4b14bd362ec61c8479255c62d21a8ee912d5662a4b126cb36dc5c27a17ac46d2b4a5459133da1622a90ac4a1659214bd134d8a532dc661c3cb0ec31f51734442c9b32d863eb94b5598b351c9c898be93a163b53612c8f11d3863e4797d432cc2aaa22551d60a36528a5a28c170a6c51c816896a76c4d76166ed345170ad20c7b689da7928d1b759321ed1b16251a6cd11f4832169b9daac8f226d62b322a3d89b3448f5dc4d863ac858c117ceb5d9272f27e72c84279663b977131c2619e4608f295658b31da689331332db697) (br 59 (k 8 14 0x49d1326693a6c529cc2b90a38cb151b6c14adb51a4c28dc61178aaca72a44a35887d14c6f3b51762926b306e2ccb12585496658a44d23991d9d8979b658a84930baa6aa4ad1f6a370845952911a4731f454a32ed152c3a6efb89898a764c51d4ee360fcbc45a37211f676a6f130ae0d87e49ac4a34daec24cc5549324a88b4cc453ec9958966cb1f6232ed4d8a50fb4cdc29a8c11828b4dd64455c2859465286f4d9f440a4c0ba6f4dc5d7622ebb758b944d1909b8992275aec7da2eb12265c9d6935987595a22d36bb1d59697) (br 55 (k 7 16 0x1525a95abb0e344cad5d96a52b0cb31c659a8c95176370e3619262a59631493598cb2cdb6670899864750c9b0dd7627a4ac651f4bd8a0f2c32cddb37056aedb63c98a5992b170ed314e361967270fb2b48f32c2da6e454ba3e51922d1b8993d5bd5b46e4251a6c2053675acd7627a75a26bb28cb38f89b23d13226bb3ac899f6c30b94da32b3768cb3aca3196db2cd2697) (br 51 (k 7 16 0x7326c3e8be4da2c529ca26ce52964246d3b0ece526d62136179cab14590a132913c93b46c62a2d3326d0b454ed3ed46c324c30c9b718a36288c936912ba76936a358926b31da589c628d2659b6c71893a32b522c792a562244852a58a49b2c4649b5889b3b4539b8ed7d832936b124d660a94dbb4b308f4d966b124db624d9697) (br 47 (k 8 15 0x49accdb30c50b2c70a2661aec59926518486ee471c3474bd762ed3361cdc284b12b576499362ed4624c372edb6719965719610c51ac4c559c9c22c4340d664996a61c5c26d62498811a452d44c11194d94a8b05d204b12b5166d1c2791c223a168c9a27d5d83e9824daed461e4bb28dd642c9e8814d89b42d178cac489a2a8ca66ed1426891e204754daed861dab308bdbd6276a669b166bb6d83c9163eaed0b24d9697) (br 43 (k 8 15 0x13b8e8fb7093636e26bb28c899c2cb0c542d1631a0656546c302a4fb3ec4d7616a5495abb709192b4b5176459625aa849961913226ac9f6c3518a32a4935cd1c0dc589a47d1c24b236909629b5d8b52845697272932793141c902b161c5c15a910e46d264a1214b561858a268b116e316d36136899f6c351c9c2769ba371922a9b58937999133edda858c311e3ec4c61a26fb02ea2c5546cc1349359c88b544c18c9f29b5d9d61f68b88b305da9b4cc4dc54930fabb6d822d3675aed1f42ca924d9697) (br 75 (k 7 13 0xb91724dac45c9133ea4cbba760fb1989865464ad70829c4d4a0ca2d91e7502ed64d28ca0425516154b67d4daec589262cc9b5dbac22e68d6d3305ea898245a66ed4d84dac566498b35db6c27a45cb92ce33475881e51959ac486142b123d379989b28c9ba32b185921455191664342d337685894251a3c97a429b86096c8b89a6c3e9f23c91efb5db0c858205a27d8fa5b07e531e48b1ed76384eb1f526cb) (k 8 17 0x49acc1d4c52c5225aa063ed46c3146db1162db2c1a626464a32b5c228d86bb0a3ac4c524d962c493599464750b1c3475d8258c68b1cca3618932ed0b5645dc7424d666597661d1f4e28e5198659ac430e8ebb18659bb461b142e24c49acca336cc31f8cb28cc31b6bb9788b384b336ca3146c32164654723aec4f370915898a11948ac48cbb4c5618b50c6428b145b0dc638d360ca3c8e6b13147504b09d16e3518b5254a30993ed2251ac4c559c9c1c68c95ae1398962569e2b4b12063a4549095a5aaecc52b220e8eb16192623630d6246e5ebb4d8a92448b0e625846cc519a794f8eaedb616262a444daed6717))))))))
(br 97 (k 6 10 0x4d52d465212ae9fc4c2e95b908f2bb1774725e95ccc97a431522a9988f13c479067f16722ca15bd1e274fe8e565795247946502b1) (k 8 17 0x7726c47d373eec6232c5ac4a123290922ad708359f6375286b485371dcfb0ee7da94e1259151da86a3a4bcb185cdc8a9f2fb21a8ad6d361c361344485c35926c1d4ed4d9a498a3e90a3af925a97c6539898ac8d29cc4c968ce9b75aed2b04b3ad7610aaade58d16abb4549ca32ed9088a9fc4d9d6bb1197093675bb52a4654711e9fc2c68c7c98a3e95a5a90a32ed8988e91dd3a72550d41f91a40926650453f91a40a551558acc9f92f1214b51d5692f8c921b9c2d151162330b6acab15abb35c0e3e2628ec2c6b0ea7b3ad061771fa188ee3d3753497c2cf99584de1aed4553612a58a433f2422ed2a58c7c85926589768fcbdf6d31d626c8f44c548f3214d53946426e8a47a370d09b9bc0dda1c2b6a863491a8ca73131c28ec0d7626d2b99847bee2adb))))))
private theorem closedC5 : ClosedState 0 238 (0x3004000400000000000000000000000, 0x109c4109480000000000000000000000000) :=
  (br 95 closedC5_1 (br 91 closedC5_2 (br 123 closedC5_3 closedC5_4)))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,true),(138,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,true),(138,false),(142,false),(146,false),(150,false),(118,false),(162,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,true),(138,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,true),(138,false),(136,false),(140,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,true),(103,false)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H3.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x88001004400000000000000000000000000, 0x13bc4009080000000000000000000000000) :=
(br 94
(k 7 14 0x59aed330a998a6a26aaf27ca98cb14b14549090e978bb2ccf330e6e12e54a6e41b14b17482c66a91ca51595bac2c566314a761bbcc70b731cc3949f2163299aa2a45662fb0af3acb35888ebcd2948cc313921e32b326659cdd2b5db6c7791e5d9294d51550df6999e6f7)
(br 87
(br 123 (k 5 8 0x263432872b2872354c3bec69592b91b6c29f5b5d877164955f8bba1bcce9) (br 121 (k 7 13 0x4c421d314bc952c54f6706098b3159d6c28e7716495709319aafc2ed0e589b65f8952fcdb98d3c262b320d8a5fba4d190668c831ecdb5f8a3d2ca3d4d661daa3d3f162cee61b692d152123b314beb71912a2a48b4794756c95484e9599862cd7f43) (k 8 19 0x304ed286a9a4648e4a8ca56bb2b63b8cb91556d293b96b373598f3445322c7b46e5629cd73a5192532b418d7b98b722c7b2763fab72f23274a4ad729d2ba9862a95353b5152ec992628ca6e95a1c4ad1b74a426f2ae9f5992b48646eb236bf16653921a7a56b3a5ec331c26a98ae6b1a0d532632311eabacdd6a1a76958b356cb18d87cb149197e95ca43c93294aa691a565fc5586ef27e12794e0c9ba2a6b16e299a25f96691d6d3a25f313a474c9515464fe1671548e8e56c6b4ac1535b4d53b46e6295a6e4ae32b311ec35d89586b10d2794d8cbb51c4e65693c8d621af632fc9aa32b348c2197e59cdddadb)))
(br 157 (k 7 20 0xdb2fc2624c6b690a8eeb1f4875993e5f986639ae7db145a68a53d439a8e92a4c5988c350cbf31d2315258b6e4315232a1a567d875acca99673746cfb50d6e0ad8cadcc56b8fb1cd5320d434acb348d8e256db5fbb49b9312a659c652b232959ddae56d155f9864fd8e4ac8caccc348db6bb166ad88ab6e6236d1974861cc5df330e121ca9ae71d5ba2a1f6b74adb65f891cad4f54c4acbf98d0d76f7) (br 80 (br 171 (k 4 5 0xf73ac7d9deb3166db0ef9492f8a98ac3) (br 178 (k 6 15 0x3494a70986b3d749bd3c9bd542a491ae84a2c4f75a8914ec9492ce49b8b55749d92cd4a79874512f759e62534b61c5497861966b6ca547245396d8c71ccdb244f37bcc49492a989eef9) (br 199 (k 5 10 0xef35cdb1ae939c21cdd6b731c8a98a99b0c46d3348cdb3ccc344859adcee3dda381) (br 206 (k 6 10 0xa98e691bacb311659b5c59b6c59b1c629a28ab0c3ed6e4dd317598e7b8b32c5333dcc76d8b37992929cc54558773) (k 8 20 0x16e2ddb6599826298e61d3c6d9666398a6194c3d8e641a864598e8da66918b731db67992929d1561a247bb448a9da588c7449a25b166629ee6d931315ae770b32c4c56b8d7294fb3856e639ee0e6b71da58a2ab37584cdae75adc58accc76d82c63a7594ab37994b29d213152f25e91c55330ef94b6d87731d66b9162c56663841a4699adcb331db6798c54cd15618b731cf70735b9062dd1b59bac3ad6e6b98edb166f328e3592f5398a4bd238aa66c3b9f1c2b6a72c4c53dceda79753ece936cf7298db46d3348ceb3ccc3448db3b9a23acd725276a66b73dcc70f74cd6e5998edb2428a98a99b0ee7b91ae162b336cc3a786d9d679987293e5123dda222cc73dc63a62db11559a46eb166f312b4c65262a668ab0ee7ab))))) (k 8 19 0x5f91e4bb6c7d97e75aa66daec5d9b72307b9895b53d76759d26d9f6f31b621de62eb4b22aa3ba4db75acc315333de623ad4f49d3117ee126345948a2bacdb8c9da5a45f9d3315c491ca62a1473b5d6a1acd2330c61becf314b1ede68da56bf3dcdbab8b330d233cc61a56bf3dcdb0bf345333de624c537948eb36e32465da17f315c62b65d586dca4c53b4f728a49ce129e5fa334594a624c62b65ce85b9deb336c6dafcc30bf34533988c54ccdb8c945949ee7685fcc5298ad971e1ef314a51914d3de62769693a5298a84a5d66dd163365c08999ef31262a6ca5193b498c54759867d9de3bd6e5f9ee6dd5ee685)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x9004400000000000000000000000000, 0xbbe4009000000000000000000000000000) :=
(br 137
(br 101
(br 121 (k 7 14 0x14d25a98d65472822b4b123446a6c5a93a5895b2745874d7d273b85a9a5791e4e94088b276a0c9447ad553211625a95249cc50dea95797f2b05d13292d7c9b3155e4282eabd162b5764955d55d29485522429b2a56af909b2ad223e56a2d47d2451e2ecad2ac4caa4ee15a55a449b5faf453d525e89126cb52a4bd3f89d242b5136bb4389d2657ed1) (br 118 (k 7 22 0x4ad3f09e3b91622c771face9f862a1cbf958af68cec27ed14ad0f9b0bf21e769f9472fda295e0c4fd1f4392c9d91f1fcbf68a56570d143ddc689f2b3a576b1ae8ea569f9a26305f47e769f94758cbb68d7c45a7e958966f18b53153a18bf4dabe930f24a8c6368bb7c846aeda2b706ba5731515414f46296f257c8f92c642ab) (k 8 14 0x50c8d2a44fd5f54c74af90e256d71214592a6898e50d27a9a568794d1c31d1a5e947549a693abe28ea90fe47a7e8fb4c9097aa9d7e3aab16a2b5392ed47638458dec7a995202d474e43311c56a72a39bc3fa9f732fda21164395e4dab4566bebb11e54cab57d1e420a6a922c50b1d2154c45a4a5aa428726c22d2a4294263952af8eadc9fa42af96b2bd472ad522ada60c3214f5535b8a3abe698c75bd7463aa553093458d75a8fa57d2d99c842dd76cda8e9cb445797e49cae533b1394f6b235ed62fd2b0bd12d1aa198a69a1ca193faf9a66fa38bf2b4bb2d4a926c5bcbfa194354d1d262fc6b8634aed6a99bc54cde3e96b592da93558952bc98a7a92a424d95ead15a459365d95e4c6a7391264792a2b4bb57d1d6ef9)))
(br 91
(br 77 (k 7 14 0x255c2aca632925244ad3173b434ab268a6217c8b3bc6f2fcce214932f4f925ce4949f2768a12bd2d4e62e147399d93f91a0c14d425e8bd254792c55e3b48f4291615e50a62d1494e145ced608f95aa7c4fc8f1bcd20e260a34952057a23ce9498d12f4f945d5ebb09d5087493a7913aa12627c9c55e2d4af498815eab45aac622ced2d64248490ad57a22c6f2d5de1bcb59f9293a450da45e92e2f1d) (br 93 (k 8 16 0xc73446387e6894f1950e0fe3623c232588d2749f2a91d48cbe23cd118c7c57d8711d232f88f418a69311714c8b478be5a9a26292abd08b549025893a4985f1ac45d7731e9e448ca8f439a46394616aa931c9f8f822d1ea93492531c41ad48b498a92acad3157ae109520e3e34a944a9f21bd7a4f9a22548b27cf93468a14a4aaa45492a692746114a4e95292ba441a46379e4b113e5e9855152ad19085590e950b27c92a2545968a0c255a247152688571ad2a4f94c20c714a97c92af) (br 105 (k 7 13 0x7ca427b2ac6b1da2fcf64587f23c8b5acd6559cc0fe3e254a92357a4292c2690a23cbf5e86b509545ed213e4f6484f9b58963597c22c8f20ca625482329125f9a4254ab22e2e214a35485f638a1908a17ca942ac7f508be17c6f3586b4487b1acc74790687) (k 8 18 0x1252d4d13b411c691ce965f92c57857d7c4f91e57d2c6612c67238af1ce466b2be3588ea597f1b1424a91e305120a68f0c23690a63a541cce12942f5498e4aa263a2848f18e748da95224733a8284954391a4994cce5f89510e37895299dec72d55aab23a254ea3395a0c277b84af499ec778d68d8bd886a5cec689f2779eca3c6d5e2768d8f6b514dc219c7f21461304b50ce308da6096a870378a6c7508552848d549cc225527792aa5041254a9a788d2d4a929a7aaf55a0c254832248f2fcd2224bf4297a23a712a55e07557a54779d20e253578e635ab4892fd268b06b224bf4284aafd26252459f2955e942224bf112754742ad4235a469da0c9f398134a124cf6e118e68cec7792a7c9a31b2f88e93e419e4b11dea112a50b455e1071f27c4193e851063c8c258abd4a284d12248da8e9da0d0ea3))))
(br 105
(br 139 (k 8 15 0x8f9529f0bc8e5290ba379d4c54f89f54af44f89f62ac450d36ad0fe4f97d136568ee7b04b4f8de3b94c548ad7aab0fe10e4da84b147cbd4f8871a49b4e47d0b254cc44dc7556c116b52cfeb78a9438c65592d378bf99c3f1425e90a2594c834f8ab4ec838fb1c55d3e31a86294852669da7cf624e7b50e96b59570ac635ae561ecfe1324e8c6b12b49f4589f2f4854dafc278ce1561f4f61f8a6773783e9ecab8f8448fa770ec3b8a65ea6d3e2549d26c8b27c4e95a774b44fc7d7ebb) (k 8 15 0x13e4796260ca45e96260c74ed12b5ebe44fe3a13e6f21c5d3bca5949da252bd2fcbb7cd7c3e8f6504ed4892b31d0e3b5293e50a348c12b47b2c4c55089f1f262962a1b9850642c2a7e95c7443be4438d3295e898be4edb2d1c55d76628ce6388f4fcef0be7791f291765ebe4484c5478bb14e7e58982ed438c65f93f28eb594b25162629425d97a8b1127c8bd8e9f41f68e4a6b23e502994f823f1eafa3e4f97e47d43285625e98b2109f5f952558bf27d765ebe451ca594852afc618ebbcf73b08f94cab8ce519dc29a6d56294a92ae37cad8a1cc9b1329f2446f5692b589151f295aba4faf28b0b27ca5254d044d89123c7d4fa657a2aca326d1d4ac26d32229da9f60823d7a6f056a3e427b47c2f51f3e9160fa7776a7d7723))
(br 107
(br 93 (k 6 11 0x70952458fa929daafa4c9fabe8f8532a47d3b48b49876be4954acf73b11f1bd4754847a3f3b0de47d1dc251ced628f92a53fafaac3798e95a7e3e8f931d2b928a94fd2b7696b23) (k 8 20 0x15af92562b8ef15ca96093b2658f231de63a562bc77358962d4ed2da7c50e76afa1c48d3b22447f3290c75de23c895483b9129922a7d4cc24b572868e94ad67c83b88ea31bd6b91a76ef0de778d626912a91575ac6b15dde5aefe27ade184899f8de4fb858e242ef49c34aa5621f5330fb733b5851da70cf43e6728aa258a0774b5462550a48b847cc9d7eab15e50851d2b4edde9f93e37aad436392b4fc57be455b858a02eb855631abea1cec9f5fa2c4ca8625725256991bd520a6abbbc55c53778fc47eae33cfc1f8a6339bcaf55863ced4708b519324893e28c852454a56b847f2435f5f962096c727c7093e5b1ac7b0a35f93e579532b60a4c27c54abd8a27cb5608939f828c91494b570cac8157c7f50d7e22c8f2ac1d28b93a86af0b570a86bf90851b84af275432829892b92b15f2f3))
(br 99
(br 139 (k 7 14 0x2a4ad2945e9529f2d621ed221efe4685fdac9621c632d64bd0887c783490a5eaae4b3062991f7f50d692350213e13896398ae3196c472fd4a2bc4f11c7f11e9f18c4b91a6c20c95225521597e5b5362a4a62d6bf94c4dd5c4d99d8aab) (br 145 (k 7 14 0x4691e338a614c963167a9b152a30478ce8d4f4774d8bd28e95a65521365da3c7f47dc219c3f23ca377947a1a4c2bce13144b2a5464b557958ad2953f27d763f9bc0ce5b12d464883be72a32d51641841abca527f1d4d84dce53e11eb58ce9b13ea3b198c576aeb58992d5521fd1f7088f94d8a19c2b14d36147ae94747d67a0a4aa311f8e92256ac695daddeab) (br 157 (k 7 17 0x50cc50beb59de47a869b22c4795262936a30bf47c561f8ef3391fa182bafd464784d95e8f47cef2194b5cc830a32eca570936bf106efbb85fa3d579fa4c20c91136a19df3947526631c249af620c4c83e9b906e15194b2da70a3c42926674d952224f962a7c94849b2652ab2a38bb33ad6bf0675fcfc9f47dc255c5f99d3654844afc9f47cf9628ad2d7570fddeab) (k 8 13 0x70a8d1d15223ee150ca93be5252c8b2edf22a4549fcef8ea4c495154b52ba0a9a4b428e628fbe6a61c229ce47795270a825ad5c7095a27d4f5bcbf2bd36548a5a3f394acad77dae52157a096aa7bbc77a9e7f342a7b84708fe5f9365698147ddf6b8eaac60498a6e99d95264297a0af54ecc53d522b1fc27ca1b9b024aeaee10af2f451a978f2835755916272ab22c6720c45b565ecad26ef50e522e6931434990e8b1c2b6d2d5b0a54993e5eaedf22ac2acbbab97a55cbdd5b858f156358ab41916c79fc24aa0aaeae458ab20c5722d5e5e90ec7bbe3b47))))
(br 119 (k 8 18 0x14755cb6488febd0ad7c9d24c91eb528e15a4f96c1f1e4850ac739d8ad27d162b49f54df29496f11698b3695d1ccda8f3b57d5e2d73b276b5cad1b4eafc14d7d9d8bd3d8bd304b591a2e498571ec6f27c9322f315fa6c22c7ba38b557d262d6629ad2b22c5e88327d824598a7b116cd8f6958fc4f8f6459368ea566324e462521325ac752912bb7aeef949d4c0bf554c5260b75712cde14a57dad653d8b9aca9345ab7475fa8c454faa7a2e2453b1a517264e909b23d22f95a8f965d851f34f4f58a4a5154958224a8acad63474488e6708949f2af4ecbd3e8bd4b46a1471d23de44852dae91d4eed64752d8be2c24cf94a97a4294a4952d475220e3294e8914754660d5457922529174e983313157eab) (br 87 (k 8 17 0x4a51d3e49b0934d98b3b0f993a564d98aab0914ae4e6281a8727691f6949d371712a47d5a22cc125506478bd34686234951954f17a4c52d8b9f291156498833d86b1ef4e0bafe5fca615a41a4cab65e3622d2345d1e4ed2324717a1c842ac874195a3b4d145d234a9255249422d25388f2f91f2ed17a4f9f254c5d8a63d5f1bc4691e29a8717117abb269f4daec2469b8b89b4947957cc52a5f20fa459da92a368ba6c47aa44d91654d0e423e463132bd25495a2e4e53d23d7a9b1f2c52a65ed0d7ef3) (br 85 (k 7 11 0x4fca448cc5150ee8f883112773793e1f2774f4892451ea90779f8de4fd7c3b8897c91f225525e8bd22c24553210c24596af947894a3e7d2253ee10894793ec523e3b848a544ab149b49e560a34ab849b315279089b49cc58b85d92270c7c4d1a4939dc2edc2937c8f915a48a8d7abf) (br 81 (k 7 14 0x549367708717ca53840d90e9b3b9bc79d3c21d52a191b1f08970952384ee9f0a95b4f926cee1c2f94853e8f0f97092b3e4bd4d8f9628909162b27b12c5718df215d7ae11f24c65645a6c5eb16761024e52155df22d53346c8b5e84a9827d11d5351c4a9833195b84459fd2607d49e562ec8924d277c97ae13153ebf) (br 93 (br 79 (k 7 14 0xbdca51516d3cd171a33b3b84ecb53391e77188a59688f3a5264a4f93a57a9b07d14a67594ee1de764997a298f324d3b4b4532f5375f2724492945c793e73a2bf3b1129cc7d2d2b2bdad92545ee245d82e111e2469b9dc23ab89348d374f5154a6ca23c8b9de76224d1968893463e06f572d4621ace916a8ba3d7aa906f1124e65b173b4b645d7ac5) (br 95 (k 6 12 0xb5126a51214fc34ad46f459f216af979881304b522e2e24d4ae11f213d3f3e52b49893af8de2733b8ba6c4ecf35291e45936c5) (k 8 15 0x116f320c3f0eea39570fc8319e765ea1c11c3f384ee4d8faa1a4c2a523af9e64d85e9a29fceca198af34397c09e692f43f4ac8d87e1f4e93d9dd3f9d93ba983e49e2f9dde614b27b36772f55f8bd3c45dc22d5175488bb84a94183ba7e8ececf314a2a5031743c7c47cbd26c678b85f0b69b24de6a38b297a911a4a517a8b89fbcd0e52aa47d07b14e2e4991f4fe46294a7ab47d79b842ae91cfd3753de629ef3c9a369b3b9bc066f327f3b51d521524698aed1f52a2461dd7320e77214594f0da488f68b1154a5364a9f454a5274ad57a47cbd077769173b1221a5c3230d248d1df24e5251c32352c56936b09619f94ba7cec2b4a915aa6c8e4251e522063abd15238936628e1409db2d2fa91c7e2e8f))) (k 7 15 0x768c69da8f4313e5693252830be529264695a8e63c87b3f90a2b4bd3e4991624cad49f45982e10b52141f6ae29a36a191e9316a609ee7627c4d4b4bd2162e9b1264d98a14a24d3ee12875f3145e9263493a9b4894b24c68c6c7b26cb11367caf4fe26c9f2f50a2f4930934f97ae10933da375f13e4297a9b5a91734582f3)))))))))))
(br 124
(k 8 15 0xbf0ab5f82576357a6d9e26d6f1b0b515ab75598f232c65f9c226d4f9da96276aba5a830a9b19ce561c262cad3ba995b5fc57cae4609126d7e47a5e67cecbda18e15749c95d90ced2b8faec4c54e4c57e14a54ceca1214bda18e1294aba62a1a52bf33ca9284ab276ab94ac5252bd958a514abf2f5ded312b578a097b2d485392bc8fa922fd5e5a94262c944963f431225acadc226ca791e5f8a7cb536a1aec56d4f2a5365fabc55d76c517656b466225a3bafcab314bd69a4ef3)
(br 141
(br 139 (k 8 19 0x20d230bd2bed2d5afe106af4b4de93857a0c96bf21c4d6c639aa6b594a918a515e48983632d6a389552d4d335faac5295e5f8a72fd5b5551d49c62d3d43127aa95a9ca3b314dadc1dc53578915f815e589de91b1ae23be726314c5e95e489cd330b1ae6af2c52d318a699cac39a671d287234db3c4bd0691897aff31538a7136af55cbd54e9e15e9dd8d535f857cbf17f9b4e66270abc65d5ea793133d7f3b2f686262a7d24989631cf1eababc8eaf52d95aec1525692d5d96f31247274754e2dc39a46af247274c45a97a98a671d7784b57660cc49ac7453a87274ce56db12795a621363149b57cc492c7498a4ae15f8136afadaff313841bc334dd3c57afd76f3) (k 8 17 0x14715e93c8d29252a392f5a46595f2912694cc5525ac93d1e924bd1d2fd032b25aa48b130497a3ebb18a768feaf13695a86cf136ae94e4c682cb2dd53350cb29d2b578ad47cf351d2b2c4c12de4e2523fa76979498fad4ad1223c952af122548aa3fac49795ebb1525d95ec16b93d4ad378eb6c47d434dd2b93a52524bf2933d47e76709875ad4f4dd418eaf45a8f660855ad4a74a4c1918b1146b52f59e246ab21d5e33d7e2bcad5b8b74bd23418b748d164ac59ce99ea6f1d16b314992321c7b2b4ab16aaf2f4cf2fcb74d8d71236ba8297ad531474bd2ddb6ef0bb51cad1f4659b66797e919d82a576912b52b1764895a95a6e6232cbf2b5474ae4ed1))
(br 139
(br 121 (k 8 15 0xaaa6d4e5594b31145a7a56a1c9c2ae9e28656a1a3ec12b495af414b2b1ad5b2ae62214bd4d89b214bd47d258e8ad8ea7b1ad6b0ee55d398fae65ea9296cac4da5660cc43b93e6996b2570afc2c49a9ce564d4c53d84e9824acd4c5559364ad1f5eabcada5641a862bcd38f9274744dabd1f5a9312d4ad6891d2431f5eb6ca48af2969eb2a5a8e813e9ba4d6cb1aa62ac37d6eaf4f29e8f292bf16c0d254a6eb64786f26c3323caba797eaf2b65fa732d98898a9e4d97eaf55cbda1856a445694b452923c92154921bc8772a6522fd4f48d439cb84489c291aa62bd5252a529ccc44b5529a96b9cc763ebb) (br 109 (k 8 17 0xad92a5aef1a74f25e8acad431392a52d4a63e4d91f5a53ba18b72d5de3be564a5694eeda143254a52bb19214b4b4af296cee9ea5054a0d395b95a264a95a9764e40d55a958ea9c88b46a852d2565a95a774d89b164a9264ab0d3a4af29c88f5e552bb14934a5a594611d542c748cc498a5652d3b2d697caec647d2b15795d16464ad314eca2a9e304bb98a3492a564ac53989656068a11e970cd879dda686af2568f9de4ecc116e589827323f4b4aee656ca72765ebbc9a9df2b29e958b57798ec625f2b3bd1f6989cc7d2b99c74244a4a772b4753348d6a2bd1d2568ea6d821565395e99cad4f50d7a50d6f27) (br 93 (k 8 20 0x9b262a4afc53d5ba2a2a9d92f64d5e5fe5b2b16f4beb62dd2f5ae3e14eab2fc9b2ae55da74be764ecaf3b69255d2f5fe3e8315647d06530a99da928f98e57630a4a3f6395d2c525898f8b6aa452ad6a3b848ab16575315ea797a8f94a988b0abc8f15f2f0b4af29caa667abd0629d3c41a6ca7945978578bd67c3cac470cf4d9c25289557afc419361845793a1f0d43f2923c95c4b54d7e479499796cbd11a30aa652c7e774308a9399687d5eb865652894cae3a09ba4cac95cb49597f3b9886788b5fa5f3b2f6864e44ed2b3b8ce5f94e4f8de5bb851d112949024f952a58fb4c58eb62bc29ca95793ec559e56496861254d515b1915cfaeee112ba2abe3e2932b50c57a6a9c94b1f9d895a6c9d3b565256a1a3f3916447e73792f24aec6ae86d4e94390aa44aeae3863ea1ca66323) (br 105 (k 8 16 0x4e4ad92d3c92a5aef16f4b6d697b2e8acac5fd0c157298f91f9da564ae5a4b44598e54cec31ca99dd8e4a0a931e4b3b4b440a771f2169ea515629d6e568855f8a929ca52accf12f95a86c72b4bf4d8a5284ab14ac5304fa50ca5136c72dd0e09b62af2a90c5958c74da9cab2b40f69f2b6764da56bf48cc498a9ea196b50d33959813a95a3148b27ca129cab2b4968ee42afc95a42bd4884fac4a72ac85284c12f4fa24545484a1a42bd12b50e8a36b04b7438a14b48552c9c4c57e4c69e1a4a1214bda18a7304b12b44faf426d62cf0591f531ab84e65a2bb5a86bf9594348d33356a991a3bcec6b1634e56e4f9632754f4b17f2b8fb8417e3b9435718e5fced2d142aa8f254a8251ca194af6562573b2864a2ac94cacaacec38d2e3e2949d942b129ca92acad47c2a5414a6568faf5df1d) (k 6 12 0x7b22c67418a6cf14aab85367d4c7309b29c4a66a379da83b1aa6c714a94aa6bfb26b58c6b9afc5298e5b8a2ab6ef47c63cad5e33cc72de621495795aef2dca793c8c33d272fe5733)))))
(br 145
(br 112 (k 6 11 0x4959150495a3e92b02a0e6463902779522a683890996391f77879aa57b791374f52b54c84277632767a2f4c73be3e9085493ab1a436b57657590abb1ea72d65617b5750cd39b92b3be4b29) (br 107 (k 7 19 0x95bbcc7314cf047bbc9f5a9524e95a578a9588892a58a123254f59eab18a5896a2bc9f609ec47d254f556831de5499e24e9ead4a1274ad2bcb133cc555a6c6093a5696267a4c2a64aa19d29e93d9a8c11dca4a065690bcc4955218c9b1847114948902690c69fa24318d226aa5295a869225292a5621f46113eb51532560b6c7488fad44d95a4be56ed494a754853aa4ad2d58e1c4a90de3ea35b6bb) (k 8 19 0xbb2b44dd6755d9e26ecfd98c54f8f72b0f34ad9e5b91f431654fabf5b056d14213129a9dab10f3a29a41928a29142588e541a48b2177372872b1439594377d16521f4b51a54531cef4c9215494351463c7c459325396b2b286efacabc28525a48b2a0af24c8afa7ebb28cc72acdb1252d692526f24cab2a0abe769114eb98a09a349779d251e862b66f270ef5795b3a4a14da7628521564e9959792d4ed5045aa82918f98909b2bc7d2268379153213a66f1d)))
(br 121 (br 143 (k 7 13 0x2ecd3073708a4ad4c56b95e2bd7624ae169a7c156a35fd6a6089aa7ee14ec53c74af5d91d2bd9669aa45495a25ed75153b474af5a86bad4af4756235caf609a6152af2251d5db6c1c5792827d8e88f2ecbf578acaf2a0964691e5c2bd) (k 8 22 0xcb34cbb6d8bb282a92066a4f8cf90cc4bd069265b69a97b3d0e15493e2bcb534cbb6dc942bd5734e625ea4b4f0b5a4874a436b243419e8cb304c5988b0c84a3d248127c65b6e4a27f3150d252f69f2713e408a3495525393f53d2f0dea910a9f2bd6a2d5620912651690952af09b49d1d45a4254ac43895241ad59e6091d304ad08793a76c5698494b648a42af274c52d4b129c5a922475319093aa91625a952450d3948f29f8795493c5894e5a891549644c9264e98a5894e2bd526305e1f99e62962539526d15e538a7495527765896a929da7caf5f892abd2f4fc37afe9793e0b2712655eb52864dac4d32ba76b05b6244af159584e24be429b3857b2b)) (br 105 (k 7 16 0x9f2772b29e77a6232c839d876a85313a6562ac65ac485196a12568faf4c13ec7497a5650d4f1354f9773726e33b0eb3a5e6597e1f4e93145a33cbf2388b3b6632b9d93b1167692d19f3ba794f2b8e9695153b36cad4749dcae4e9b1319789929e6e4864a4ed258f845aee8624b3b2848ecb4bd47e56e1) (br 109 (k 8 14 0x13550427e6a948a1cd53151e56af095cc5719ac7c8f9964a495cc57715f98d8c95d655f2f28e0a347cdcb8a8ecb15a4f9771f0ad35897658ef2b57cec958b19473725f430fab3a872b9d8569065b9836327c97a76182d19a9db2b98a6c2da98d0e5215fb0d0e6aa0ab624a77a6e98ab35b25b439794316a92cf424d2fb99462e75f4be87379d854a4aa19df292873b1464ee8677cbc5a94e76cd6561da5aa4a5252ba1cec549dea8b26a1cbc9da87358fb5c56529989de58ca354c51aa7353be6e16a539daa9665891a4a9a97591e63e252acb12bfac2b511f5491f77dac9495354bb6571d23a496ce9892b305ae3bcd73992f23e97cec9a9daa3a7692cad4647d49585314bea625247e76ad35d474ae8727) (br 101 (k 8 16 0x16acf0fc4f2fe765cd5127f4b2dd3597a3e930cf18c939ba3e97a8c9d8a7a3f8327a68dce5e832924bd1f49da2494af15a41b46424dd275854f5251f5ed8c97a4e5e9633d8de58d6f5b2624dc97cc6764de3a51e4f5310e9d95a2b536b1a8a6b8acabac2af6c709963cd5534fc48a8a9da8ed1978d78f94735ca99397b431a27692f0ed6788b5fa7e24d593b65f3b4d898cd4772a49aae621a8651d1ca39521dca931e6a67cec638c690aac679296393568cbd5e24c9294ea926a9da2dae19ea3957359393549c9b06fa79264596a53aa494952b3a3ebd0a34db1e3b2b) (br 161 (k 6 10 0x16b54d473b48fcbc479ae33cc75f82bd064bb3c458c667afc5fd3e565f42d31cbd344be9daaccad53978af3863f3b) (k 8 20 0xd754c5756b5a8e1929a31f2d67685f9a2533278b2d697dcd263b52f55ea73718e678e12bc6f33d761766b90e67a76530fc9d99c15268c7d3b23ebd60c76dcd767799f2f3191f4ec19f35559da4965235e76633d8559de5fd4c6b8af60d735dcbc5fcec2aea69d9ece62af3b1bc9d95f2f33c488c727ca962561495c24955eab4186797f5315ebfa0d1623a495c2c72bcd72fc35e6a112d75491f20caf4685a8df575ad2570aed272b29e08e6b9da93127359b827c875dcec76a528e8c6cf067d8c939d963126bbab9595ac9317a7098abbb9cbe569b26a94892ca59729e578d76b638a12a4b52c492b15ae314836789298d295f94f27541494d119ebf9265f91d4fcac68ae25fd9995cbc8ec7c2a4b78e8a7a627d504a770d4d76a3)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x11004400000000000000000000000000, 0xbbec009000000000000000000000000000) :=
(br 137
(br 121
(k 7 14 0x2eca30bb62abe8c95f196a93163eaf4dc0e254acd8a2d6526da3f2704ac9b1c566af629121664d9454e6cace89d257022b495316ae48abc48d2fada8ebd5d8af8fc5cafa869c9478d9473167e15e51b14495415d96a8db844fd0e2bd0e3e15ec509b57943505214e63ebb8b8a346e6ebf11957a7e4a586659270712a68ab49193faaeaf10a4994257a8d8a2bca349e3ed7)
(br 119 (br 98 (k 8 23 0x98a2f1f4cc92a229e96d595114c5254f7524953de29254f511c693b22c9e9ac0a2bcbf2dcc328c2622c5b1ac4226669b367b22c63cec5e2fd4f194619c224cf47a28ca12a496254bd2bca3284b34708141a9e20b0a1e4a92067a294815fd54225464a956509d42f485225a6509522254624ea7a7a712855e9f13b94a222acc39e8ca1164eca512d713a2148d23c950b29d3c8ab274b710a8fa22a3448b6a8a92a2543391264fd4553525a3b1ac192928f25b78a3d55875054f45eb630c88c95419e8932f6672b) (k 8 18 0x1c54ac32a454ab4b72fc31d213c9521a43c94a4692a54d1521578c75ed162de3628c572f4b328e9db1c56966d7106b799a4c2be72a5a36938bf55ca349caf9e93d6992b2b498a873d6893d35d6628d6e4e4d74ac619435f96ea793168cf6b649430d3135d5e35d5a54cf49eb445f93d3f91669946b32de8e5a8b3344a513b61ab4a929a93a2eb5126b799a74688b8c95595554144531b291b948b79e8c72dcdb2cd3d268c72ccdb2dcae2f455946b52dcdb2ccc21dd3d344d628c5595a51b1c55946bd3a8ad1465b9dd3d3453a344db2d5131f)) (br 105 (k 8 15 0x9f11b3894254b14bd27433922a386b23d0ebb054a7d2b62a5214b47315db270af2942555f475d888aeca19991217a50a229b2947d11aa3acaaf142579fd8a274bb2a44f976af0a12a55ec5768a395ec52249d4a45d95e214af50d66ed43c5c10e888ee9dcf53a27b11134692bcbd628771665191262c44cb2bdda51c29a7ca38cf2f1dc1dd112be8e255da94c5d76bf14a3488327d42659272fd2f15244a7c591169797e83769330ee57a7d3a2f44a913175dadc5597e5494a13e9c9072f13e9bcec379028894a998a594c5d2308b438d23e8874ed4b4762922c7) (br 101 (k 7 16 0xa963a362449f3f8eb1f0ab6397e9313f5155e8da6645922ed08b3f91e2dd3e9fa5e16656b1ca31fc5198eafa2e525787928420463458dea92acb7125255419ea568cabd8a06562cf4494fe4c8dead2263e55d1f4bc2bebdadb3d14c46dcd42234955696d46532af0af30d333f8ad2ae869176824e7e438f2449164aab48f28c37abc27a8d3855a51a4451902c50a63789fa4d3b45aa576d7) (br 99 (k 8 15 0x22d3b2868c9194c9252652154a6e978ab2ce66930e12344c912a9498ff1f01acf2a52bcfa3787d1533d464bf27e89558ab4584990e792bc8b51b148c91f24cfe0de99a4c8122c897086f0dc8b469432aca3385220de5592645a948f28d8a14d171bd52bb1474be868c85090a4bd276319c999262b8c3871268b1d47f2be5259529272948f2baa2492cf4aaa4e9e9343e95c9396e611ac751335495e46a4e3e24c52aac9127cb523e9daa576db) (br 107 (br 93 (k 8 20 0x99d944cc7e5f91e339331b5235b9692446d515394cd23b2cfd2f093309393793f5154b768a51dd864be662f6b2836ed0dd330eec303848bb52530c7092555a4c2a3472517e55a96ed0dcc34cc4630c3a95693189251bca5a8a9f86f3c922ed0913bb0d331f925184c314aed25f3326897bb4371846f287414ccc32d8a516652bb46114a9c9bd3330cd3572662fd6f5d6ae2acbf8b957afa5e4956d5d55d56555534b4a67415151929abaa8b214e67f3b1163b51722c6f4693a4a8ed1845361c92d746f22c3fa43173c84a93aae984531bc9dc5c8b388a948abc9e9194f4919f8a5254b731642246731113a13a62c941798a24d74c22a6bdd2d3909192abb3f299393783f923394fc246aaaec862e2cd3f45e671f) (k 8 13 0x8ca4e70a8d3f1fc8b2441fd336d84ec9c4f558b18f655bb5254cd4624d1145adc4e84eb6cfe49a320ad255dadb2ac3f9469d11656a4d6eaf13322ea59fd3a769464991622c57bb4935facc4584ea149fa2293a2d5618c8b254959c46923295916a90e250aad5e19c49a2c9d1da49d1692a667938444a56a10ce3ca4a57d2745aa546c50da4ae6693899a4cfe27650d2c1ff0eba87f214a14ed5c50a23274dd4624c939463fbb522c3)) (k 7 16 0x1a35f2a63eaf4dcc31474e53d618995aa4a284ad15ab5768b2a4ab58fc9c47d5a4f84cd4288a754747ced9389d8d81653b395549f20cfe20c851a4a1549160b55693eed0925ac7c4f9fd5e4444bd114c5398da42bd8879f8ab99c7d76b71398fa2249cfe15aaac7e364ed2946d1613d8fc9ced24d1926d5e27a45d0d2726d224bc97a8f4346576bf)))))))
(br 136 (k 7 15 0x4b656bb4cd232ccc3166699394852f0a395a4297cd493a5651a5e59c956548d8a4acc553cd729d2f9e92753cb31229ca86156d32d48b12d93ab2a3959278bb0c59b5d9e8fbbc9d9352b64f1b0ed9392748976176af9d8bb61a6647ddedb) (br 141 (k 7 13 0x535354dc579864be62cf19e92c9c98a6a70a4f1f0cf4cd1f9591f56bbc59d4ba78c570a4e2fd2117ec512b29988c595a669b95b4ad211c298a4f291c2cf4cddf1732c3b4bb5791f3be7647ced939272fd86db) (br 139 (br 119 (k 7 18 0x35c51ca59d9219994757b0c9b12957cac2bd274a5334b6424a93723058e97474c52714d4dd31255459da46a1c8444ce4a5dbd8a112c52fd2d21495abc43a4291b0d274c6522f66629ca92ccc530d9ed30b748e5212b62abeb667aad1f) (k 8 21 0xa4a5a8f9254851912b76ab68fb1eb5a8f6323f539d829a4f90a8b3b4fe86bb2dc47d7733035c94469231f50d2b1748fa55215dc8c242af47c7f4cd765facc4aa3e28a95628465414e5251fd8aafa592516653abc4ce4243a5e59cc4263754aa5e2bc77a5d3d431c22b5854655ea7c7d762928fa5abb25a5ea6c47c27c9b4c54a48cb576e11774b0a5244955d8bb2454e4e93610ea529c9b0f238a549d62abc495435d8bb4fcaf5ac6b4ae3e975f84bd5e45b14b36bbcc14ea1aed2990862976afa58c55f8358f29d28695a42bb21cbf6bb0c20cb34cd76618b325b2191b1c95859ced4312b335d8bb61b3c2757e549565784a55f67077a3d3c9b50d765e892a56af252c317e97cc52762a66d3)) (k 8 17 0x27a18668cf547494b5919a69d24c15a4fcf54749646a72765e8709af3d4d52591ccc69cbc1f53135cbd949454b4b52a4ad2f6672b13335e4e1465a97ac335e56cf09d28d86699b6494b5052e9ec559936b394e95c9d5e0d353d2f5e996599769b146998bd16e4ec314b2d69e97852e9eb359ca3caca793abd9e2644592529d461e4a34bd5ec524eb32b42b4c5999163155ecb11695a7614e851dd464bb0dae1c298cbcd712b5193a5a92e3fcdd7ef30b399a566d9272f32153cd14cc14aa7ab8a55197693af225f571b4bba78cf999a32d176a79a24f64235e6735799db1f)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 0 238 (0x1004400000000000000000000000000, 0xbbfc009000000000000000000000000000) :=
(br 136
(br 119
(br 158
(br 137 (k 7 12 0x9d2d51f124c116ab1116929254ea3e7929e6196a69185575712a95d2552270a3a2d672890b74e98a638aea974757ca398f4f4585b98e5ed2c4e98b2155d862f270d752b5964b2909fa575d4e56b4589d31586a096b5912523cb54ea5228e5ba74b1599af19) (br 143 (k 7 16 0x46caf28c932cd2b48c545414972a2d5222d491c0bac5592659a86958538d2ae85b951494e56a6997a91605d60d2eb29d5e29274bae4b63047a52eb1a4872454e57db4545392fad4aa2a775a820e2b55055f591d66d9395aa56135758d6b51395ab6d2bb5a8292c7446d4b4856a574814864b3b0b51bdd69da568da4ae1) (br 141 (k 7 16 0x15b33c6b9d68e88aadcbf3147f56c48b3e9e8b19e6b89caaa6badcbf162cf45d741ae95d25194e4d219ed7272eb29267ced2270a3ab51d6117632ccc128cebca8485aeaaa726921e9e2b455c08c0ad694baeda1162add6b534cc52fd2216e429166095a18d6ad74d8d75789117e5aa24e98ea9c224cf2d4c574b3235ceb4ec9de54b7db69341) (br 149 (k 7 14 0x16b5055135cc55549dadb291e489067986915b5ae709d630cb56a6b2d7875a44e1566aa30d8b39163565869d856962ab16a60a42eb1954ed595ab6cc36bd24146b16b99516a619a5d61a67630d41aca3ae9) (k 8 17 0x13f56c2a2895a97a16a92adcc1156c34ea5213e55ad4bd2dd4158baca18979f841926a9946a1ad541494c34a5d6db32a13a17b6719522c3aca3ad30a75e841d8c51a7d392c663db59e94857d8d47a7929119b1afe831d458d3fa4912aca446396a61936598b5dd57d616c62f4c11e495276daacce45a96e59ab5c22be94d2d154843c9128c91e74ab4538ce5b98e29cc7b38b731d1e29c371dcb735d8c163792c979358b52f5d34718eac959a3d0c386f29096bb1ab339758589c238c64691e4a8a24e90b35396a61ce474c84cf11230dd3158e82d4c353eb630d3630d566da8c55cfc90b1c2bd515a8b18bc19115835392657d622c55629cb12da5290badaf231d66198e698c73ac61a9ea0c84b52ee6395da3d2d5191cec475a62a29c917631164da76c71869da4ad3136699b73f91a9737)))))
(br 163
(br 137 (k 7 16 0x1d2c590a3e30aaf3aca7c9c69a4f6955c95ae65693e70d2e523a683552828f8f37511992d95392976d179a59295654117e5ac84de8d2ac923b6ce492cfd620eb9cca5264e4e949492ada9cca53a2b494a829ca249ca7f858fd74929395894f2d6431d) (br 117 (k 8 15 0xc7254a5b045e96e5a8c32dc45ad5122ccb0a92bd3fc541c3436196e4954359851942c32acaf24697adcb394a7494ab6aa8ad2f5412d65693242a594f52d535967297a769f8d3938a7ac35d5951d9185ac9c5a9ae5bcbe86304b535e56b12ae53eb6b594f4b68692a964a490acaaed3ca0d84b1a82aed252591a7e2434f58430e9f5b55490c962e2434927ea5a43292968995a9ca0a2e5388727c0c45927d123baac95abd8228c1b51256aac4f8ee9595aaf5a856c94b51263da4235a9d8e2ac9cab2a4b2e652b5671f) (br 105 (k 7 14 0xbd2728ccbd170e995a3e47c95acaa9a2f49506aa2a290cad1f8aa5a524e94664b2725696937282a8cad6548c97a964fe57151513a6575d61d6491862abc7515e9d2251f33e2e459354b5259385f97acf274932b655b15873b16b4ad4e256cf45586a0a4b1d) (k 8 20 0x2ac7f56ca0a4abd8bf45951b59875aeb7274dc3a64eabc5c938a329ec74fd271295182f2b642c34588c9668b233273598b12fd5946b1b1c5b1633058e2de4c30d8e8b1fcaf24a8cdbc94a72b2ac2a4a3296c9c8ca433f1ae655174664e57ded565752f4e52d0cad25298aaca96c9eb72324a8fa4f4b1253158e0c76798ac393a6e22caf2c62e8fceca585ed5f6f1235796c8ea5a90e4c2fd2163ae641a468b02755f6f33e9e6b8c7b6a3aa30afa79ae8ee1c57947570564a6af419173f52c4654622559a1c9d5613a285511d32593a8c252a151aa292d2d3f14b565855d56d4d52d6285950c9f2a2c58a92652d4eaf05597ecf224c5938c5554675fe969fa2c43a6e38926336a120d9e53b1d872b))))
(br 148
(br 146 (k 6 14 0xb799e53a8e568b9666da474f0af31e568b95659b0291b849a9ae47eaa28ca7294c131e56eb2d29a95d4d523a5ced13) (br 154 (k 6 14 0xeb34cd71d61c252a8d53a7957b6cac52e57430a5aae60ea2c39596669cdd3f2af3b16bb6abac09c29dc6c75a7670a2f1f2764edaebfa7327) (br 138 (k 6 10 0x12345d2f13a5a474d769e53d37b68c2d455d5b5c228ca72f4b131dd72b0c354e9e8ba3625e5ecadd77114646c598faeb5091a628b7304a4a7f5d45d62d70d7b6b0229eb2ad) (br 150 (k 6 12 0x45b5cb6b3339554bd484284ad5e82b48b13464bd4dee290b0cb8a7229ea9c4d1bb693b4bccfaad7456af2121a1a5ed727d39a7aaa8ca9c2275546571a59ae5b4e19ca6f17) (k 8 21 0x1af1b55cc7544a78a53855944e574b2ceada3e95cec31e568fcfd3923e564e124674d3d3b958e15695715e45c851b6bd247593793a269da9e30cd744d3b14c411dc5ea429b29e9ba7797276bf49c6371238971a8ea4fa2274b49d511d693d2445983a7cec959a737ca93b52ca15a43cd4453cbf4acada1a6f212775d24e9dd24aea554a08b31eef2b4ecb324e97a3e49bac4e9831370943525374ec3ae972f47c6194353a9f271212f71ac8ce6b3551494de4e53d37b79432f337b487d5642850ae19c9395263653ce1a894f60559159386932125e8f96995cfc47d67acce49cc4ebb85151d68ad2157ab89275469211fab979aa99f27767a793b48d1facce5535444ae36abd26bb6d11335ceb3862e5b4a5564d73854e2a34961a9e35d5b5c49f47d134e6bb65)))))
(br 138
(br 164 (k 8 16 0xaf314c730c9aa56eb125b1afe958f3270adacf75d8b4aaeacab4af34f24695a362ad1b2ce9e1b6914ae4e2e2c1ad72b48d860c3318f32b75e54b192b50cc77592b4964ea791b53c95a46c33ac35e7e8baee95c9f2a6932a46c919418de55ae057946c3cacacd746e9e257957596335d2b939f493a8236cc33ac92863619d7ad0846d98675dac6da3d222a647ad775655916357130423e4e30d1ba78c36b8b175a24fa304b1a56bba9e505776b9d62d525d68ebb5a449249d4f10ed71af370eb30cdb3189a908b1a4661b5d4fb5cacd3a90519b72b6b8ab94f54e966d97f2b48d861872b7598745cb2a474f93db455cc33ac919d74f95a821579596ec3246b7b5c6b987219f9434ad4f27f41938eb49e3f59) (k 8 22 0xa1d855d287354744d64e245815b5ae2872b47dd65455d495c22e2b0b22b58e9715b54314b4dd22b8cd51d57541496d226e18b2ba9a2f3504d95ac34b4b51f494b0a4b4153f528904489ab5cad379aa3aa09649aa3b9913f4dea253e5aa08eb5c4e192de4ae9274766a545254b56d24292a3f5dbc91d48470c951fcc9e449d3f24eda8929f8b2bcc8686a8a961654f5465e9689fa9ed4c854b4b450d86aea9e79166568fa835902bcc795a869fa5e91a445919c8324697a9e9f2b5815b5596195927c4d6d2caa5a92995a8ab32b2b64e2c4cf146c32cc4fd8149d595a96edb1472316a96c6dae545214b495d0c1f4712c2b891e915acd5d6302c6d0d4f30a50d652d237352c63ae9))
(br 143
(k 8 20 0x36ceb3852702d5128caad2f75966a9a869d89da4e8cb02b56d92736e576b093adae96ba56a4a734113b9cc5c167775b6362d4c19585ace53f9198e24c971823ba56a71ae95ac44e49f5a93f3baacad34c69af456acc97b1dd61ae639a659bad4a2738511775cacad5784e5d63a5398da466d966b51aeb39f450672a5c5e761665aa2f391129cd06275d01dcd3a922eb5abaa12b2d4959c2e4672684e164559060ce683a91d6506b270cacb213b35da9386e739616f22d54145cc393bb58eb1b73baea828bcacc3ad68ba83a9163d494aca9c2ac94193e169245c70ce55a27290a9295c5cf35512f1199fa5f59556f2ca93f55d514e45ba268229cc7b59192a29aa24beaea9ace56b1d2a2ae95d4d51d505512bb4b49d1234b320c7a5a5e90baca32cd2727693b4c3b91256b6e923ad271d6d7475d325)
(br 103
(br 178 (k 6 14 0x9cc9cb1aaf172aa59a3225a45a24693a51926cb36ba7270c6c9c9ae93c8c91891048afc9b29693554e51993ab2d3) (br 183 (k 7 15 0x14393aae6385faee41a2cc761cac2ae573f0c795cdc19cc761d2c2ad8e4b8c326e4f3b2c6135b5a83272babfd651d9585897eaccae76a5b4c49da71709ca8cd38e92b53eba30accd855d92c8c90a96a78b51fe861f5812454f0c56b922a52723cc74e151a4649870a8d2324c55b5d36475a71b) (br 188 (k 5 10 0x23ad318e90a7ea5a5a5264b231554b5ae25b4f55543544b58e95d70c6d17) (br 193 (k 5 11 0x24e8ec6d4b50d3b0a395a76c348cb334c237355752595935495ae1e51b8eaab51) (br 198 (k 5 11 0xc3b0d4145c9d8c329cb5506568b9512953b8dd549daa35d30ecaa831d11d95a4725) (br 203 (k 5 10 0x4ec147514fcc7618c349d2d4752569cac49d4f38546599a71b2571725aa4a4b23) (br 208 (k 6 14 0x31ca7aa29b8e91e53946546399271b2374b50c4eacc1374bd475113c8b31e568bb0c9caba8ca4b23135939275b4a5a8a3ad3) (k 8 18 0xd74ed4348c9b2ccd304dd552d9394348c339172b618c32dcb370a7495a7ea1a36599a65ad9561d4145d1baa8e996b14a18a4c9e7628cc71374bd46a5a7e4598ec32b293a3ad39589c9af5d1af254764625e5ab5d1d8dd4446d469da866993659a4609baaa5b2738422e56c34e869cd4cab0ea0a2e8dd558bd313f6ba4e34d3f9d94161ea20794eb0c59a4f1b0f351aa8a8b0ec345d419698730d418e88ecad2392f249691746d231865acad3a50d232cca0abad3588d32568dd556d4b58a50d3b23a6bc8c63a6e6b93b93cac25ea32d5ae70a3b1ba8efc25b4f24d5550d198da969d8a5b26a330e564ed1b25b27475a65764652c638c76191d69cac47672b49d28cc6c8ec8ea3b530e8ba824ad1b9a8b1ae8c3615730a361cad1baa85aa245aac63a4ed371af2314b4fc8b49d864b9a72b1ae8ec6ea3ab))))))))
(k 8 16 0x564692eab8975bcce4e911744d1b5f93920893aae6bb0c28586a75051795861a828bcacd346cef5504dd464e95e45d16c3959179d9668d93b69cd493a5a13e9cc9da6156acb4e5e2b32d2ab394bd25899273851335e362b274a732d91d941872b34d1b14f95a36a0af32d495129cab24d555185d22947d4e479232465594e7324ed39d685ac64491e5415e92b1d5942569da9e97ba5494e75253d274ed4ac0a3b35075a765f9a6a55665e9c94f91a6a4ec2256ad795d7429656698559f5812964e8ec956351)))))))
(br 117
(br 143 (br 83 (k 8 19 0x106bd2542ecfeb30bc93a90ccd6307f198deb3af84b69a7c122590e469225c22bcb32f51a69a32932c63da36a185ccad39b4641ac69f2ccc7b5869a6a590e45892a693a4894674e2cc95cd8892cd192863dd1f1e48427b1c95c19212542b642c723a4f9aeb3afaac509264a8ad27576579665891d49c5667a8ea6b195a97a244b32c5a6db0468fe95638ad2bca1274b12d5b634d19959c24756d50c8d3857b232664ad634ccb30e4479aada5b5334d4b32f51a48495708e92c4c16989fcd63317) (br 99 (k 7 15 0x224e92cc48d2f36c975694a1424a97c4bb5cae95a83559664fccc489292254a224596a5995255a4a4e922c94608ad465763a8b6d75254d492a329a914fe8ac5c4f922294ad23ca125d128a8e93849ac6526b50792f2d4a2448522d4ab28ece42a8f24a9034911a3892a40c655a2ad4a031484f2ad2555e5991949caf5a982ed) (k 8 15 0x24299aec59b4c5995a2245d9974f135a794b5d0ab4ba4f3314a50a4259997253784b8953b926bb0d34ce563b8cabd0ce4ba4e1635d505339583c9a6b12349132912cb3e8479123ba568caec4647f59912d31c2c18b8810c0a2e411551d6991a2ac8f93b04af90e3aa7e94966cb76841ac48ca6adb0c67089a9f632bb0c638acd6a9f2825a8d39f8a324cd39a8bb2c4c148d1334e2e0976994689b2c779089296a76a7c934eca5a4289c5d662b4912c4a78ee9a91a8cb04d3232b56d8469832b12e608635dd3c5dc5ced4a894962a49d32b1dc25d762b87d3f86325d634f29274d04699629aa2b1726a708ee598e2b55eabc2c5660a26f45d3e1667d49546049923334955a60b6c6dacd1715d2354f1dcfa8ba557628caf28476a7c9ac5cb35a8a125cad2bc579464b95a9f126b32d596d7))) (br 139 (k 8 16 0x2aa3eadb294cc94cd4af89d2c6da3e9231514e639ae2aaa0b6c6bac4e9378c331cafb5e9e1a6b11af57d4fab9474a54fc98f74b59ce94f84d6972926a34e9296c555e1a7293b5354565f2b22a2c8f22eef25e53a1375b4ad121b690c554e1e452d25da0e1a4c848952e8e234a51669d748e94bc5569e5555d5a6574b16e699c31594c94aaa4227e891e5214b5395d8aaa5b4b16e6096a5b5625dce449d5d55d4baaa72b6a4b479486b98ee9664a09d32d484aeca539998894856924296a5e99ca5db132da5b6e21766ba57339a94b35d3553eca25f33a492f52e7253d3f176959ae9fcd6521355258d4ae9729928a529c23d7653a74ab2bcad25ab12cc2bd66d315ac72d5db19) (br 147 (k 7 12 0x1431da99c4c8ac9519135a4859aa69f1ecdb17ac3958ab3846da24e992933256ed4a632a71154586d0e35320492d25351b64fcad6a5989f484b12dcb52cd964a5332cd82d7125228b659a42114871c49dcac4898325769254acb52f62a4653994a26c7) (br 99 (k 8 15 0x14f2a290a56aba5aa0a7323095d3e47430cb35e7a4a441ba68692824d23af9bca9986919a69f09553abc8aa4259d3e5747147af93e478a4b5c6b9672ba7cec6d833a8783618d3a3858ce94854f3d5944ad2553d1c9eaca96abb290d753d439ea4a95bb64651ced9dcfc4947146521a7874b2cd727a92c767e24c61cfe561264fcae8f3313d495da4962a35d7649435d4a5e95a4a93e4daec618c327d5a5a982ed2531595cbca3a5e4ccd7287475d899a4b4755d4f35e5313) (k 8 18 0x2ba949f4ed074aecb1456564ac9ba1a26bd07795a26a1b6c5e9b64e51d0b55da52bd89adc1769c95a8eade269aa428f0c31de56479964a96e971965597a02aa8f3f59d5d3aaa628ae270a52b716ebd8989d1431524661aec4da325aac6569f04bc875b982db29e8ea7e57acd219e84d47d5a982db8c92f2c4af15e5394653cf6438a34f8ee40a8e45ad44f94e49962b315e0f69757c6fa7a7ea38a194646b6c9597aec26cb327c955894f4957627e6653b06561c4464715a9965ba7c4692a465621c519019a4862368e29b5a89fa5e2dcf49ec65255b9414ccbb49582db05dcf52bafa865bc86462dcc12d458976b31da4656d99adeb393d46460cb523afa522dc8dabb6c8ccac76a5228d6257d76bd8b74a4bba1c8626d7)))))
(br 137
(br 109 (br 143 (k 7 15 0x1334f4ed19f9fa42b786093abb236ae479174de6635d378d8e94a48bce46b90e9bc6d5e24b3f30449abd8f43176c9a724e58e312893a5392425a9db599f939504b58d8b988e5f956734de66b724a9e9411e43cd64e999a375f1da4fa4a63a2e45ced488c7348ed45d25578893a4fad31414a539aaa4b27) (k 8 17 0x31d5f4dcd712f5b55f6b92d4662e35d5d5b456491569664fcb5259995d13f2d556de2d6cabb16e8b92d4853927d2599a4e9d22e6b87316ebf4dc5a922d725b1799a4eb11394cd4fac89cc5cc353cb54ec9ba77950c393d6450e4e8da767daa8bd5c4a7a4e8bcb6da614955c453f324cd2ab8cb6ca2b23ea732f16ed7ae94f92ca48c96e282d346e6e578d34654309b30eb234a3ab797919272b6a32bb4a58e2dc9ca527f1128d1625ac65af3d26e56469276acc745aa664dcdd6e12157a7c914ae4e4ccab9a6af8ce9b8871a56e8ccfcafaf65b8ee9bcbd275f8691556d1f456abc918b84aac485234ad28425562bb13eb512730cb5ac8f244a45aeed)) (br 101 (k 7 12 0xad0ad5753e123215750e97a56136b15eafc21d664593e5eadc768de3ead6a092fae96695abc4958a4ce3ec71d22b4a32bd274fd165053327b1f49d2b15f3f4a89fa56af4cc8b0c590a8d3e254a32bcb55989dccd251768b2d58ed7) (br 99 (k 6 12 0x12d08f4fdc28ca4c751fc385195291a4896a4aaec5d8fe46c7d2728299a2e92b144f942569715754a2cb1751d414cd3d243256283fc5cc527d232668baac8bcee3ed3) (br 107 (k 7 15 0x13b2ac8da4e27691aee7e2c4bbbd8edb8ace2be5b9c33faeacc11697aedc2266951b457a7c81629394b4818c8ed93cac116bda4d2327cc33f8aa48c9f1d294d0ce216250a8c8b2d43b52abb5b85d93f292551f709392052562a4f2118a2675d48422d4a5895e450915698258964589b494a663164276a5a95232815d8bb2c52759899ade9791e55aed8717) (k 8 16 0x27d3b30cbd04b11ec1a1d1ba3a762f5873f266496425997a9fc9c9397a95cbc4ed334f8e12535f4ecab90939505334a57b1f18a4097a2c481244c34e8b32f536204635281f441154915898b4715d9ca42929d31f1195065b3323290bb49caaa5566e4968f294f8a524446539a39da4dd392fd2f94a7d0f171864ed5b1ecbb4f890afd27575161c31f4dd275981ae9655ca44fe8e4faeca0aaa94a429c9c31f044a94a11a4abae987330bb22cb34654aed8b97ab70598b896a7317b885d987172feba30c8fa4e9f2fe4227d219588f98a76c5c43afd2759894a3296c5cc30c59cd057aaf)))))
(br 105 (k 5 10 0x15e454bb5bd339dc5c9c922122ed257154a62f270ed2dd2745d5f1f25e93c7559) (br 103 (k 6 12 0x16a5093653b0c2fd165aaacb305aaae564ae863990691966af1191dd365787752956479664596a16699a4737286bda5a99cad2abb) (br 139 (br 107 (k 8 21 0xc74b5274cc5a9825fa664ce6e116b574c6c8324e8d9832308753a3e46caf76962b323e112419024290ea723e912528f9daa10ab9f87599a6d6a29ca14a847ca72a882c72455a3b45247348d295a8f31547d5e236a72849b12348942af58893a374316b3320d7e5991b11a4aa86af2141a56a4aa2c26caf5a92a46e056d5b8b147c1fd371560b6c5693e6084797f835bc7f2575b51c95ccd12454d631c731fd1b3054e62b0c2ce369d986a99154a5214e6463856d4b6665ec5797f1b1db394b533958c096eb6b6c9ac853b4bc9ca6697cae86246b2ce4b1cd5214cca4b32bc8f3158f92b4bcbf36c1a4799d9b7214b64a4e5334b632bb) (k 7 12 0x31d331295e5653b69e4ad39918e613b4a93abb4e4ad59874c54ed0b129cbb949db4fb1abc4ad768ca6623c9d29d33053abd3f9ba56bbb19495e5194ac9c89d29d7656ca69ec31294d62a96a9eaa9154b55525aed958ed8ca4b27)) (k 8 18 0x1194ed372569bc74579229da3b2f09fb069d97ec39b919979371ad434fd5eb723a5252b8a9394652b76a532716654ca32cd4e166a75dd572aa8a9db2724d5e273275b8aa9779c976af2de771f1979ea3e938b12566a8c8a1cd5373b494c5494d5447e6ba9464fa2d4972549ea5b193040818c96f3d5a95e429626091949d165511f3b575938fe8c9f72a28cb72bc690d23ea54550fe9aa4e5b8aab10af2aa32adc09691e5995e5392724e6a2cc8d29acf4e98e8bb28caf0b7234f234a3a3e97e9507f5195e4bac4578aa429164b986a1146579624a942c1b693347d674dd3f23e5267a8a93b5893b1ccd47129e7f1da15ebb56a345252d5062a76c9d22d7)))))))
(br 107 (k 8 22 0x4c912569429f2567eaeaa66d9667f0fe731225891e4dd66eb24e5cd1923371114a191b5d6d89f49c712352a274951c456d0d1990a563b566af0538aa3e9492947d3237aa49fa9693a8e948eb8a87f1bd225488cbb52957a2c4ad66478b14f83f8be37a2c872ac8f6591b9d88cbb53d27e51a367f2250a27d1913e6d9fc612324fa74485424ca32ed2c48a96276a535d578599466513274a52ad24e70cf4898fad42d4fe45d3e459262647b4542a4834aac4935791f4aca951b0422a96a4b3f5bdb615e8dc848da6edb45e3228dc21b6a9a7e4fcc68b87152d3b2ad2aaf1ce86bf07f276429482da8c8b1db3f4f84b4fe45a744eca4ed59a2ec30de49d3f4f9020ed94a5b2b4a89fa2c8cbb495c95522324a952af15e3598655c9c929573f0a92555e40bae2ec5) (br 95 (k 8 17 0x4acdb54c4e521be96d3855f31726314ed9dcfc1b64c9124fc54a198b3d18aed9fa1c4fc4fd76e14a6ae4acdb8c9dc11561d767698a9da1c3153b439cc671c2779f8bd51ddc629250b35db856d3167ea1d1c8da8e2ae2d8e68718cababcabd1e8616ab3255212f5c22f58b1f23e54c8cc848cb6d761c262aed43a5890aed4b2f4fe232aacf51f3163664d1b9fcdc58dab54e863b6324d98a56c4b5ec8fafeafb6c9b9f8a198aafa5876abd1f398e1095a18958c98a4dabc948e11de731f0db3a93992cb57717) (br 139 (k 7 16 0x5896a5ebacbfaa64a476a532d3b8770fe3e5eaecc313176a3e36d6a12d60a32ed275660fe3ac7d7a23295d148ca5b8d09b24afa2fd5c988b322ca994a3296bad8a1b62f25b4f29e56c7c57d23a7ac24e52d4c63207b54a34a52749521c7956acc568912b4c22a4714685b52ed28f16722d523ca529c9314bd3951e32772527685ea347791a6d7651cc50a562ca49d17586af) (k 8 17 0x36d191369597a4fcbd54a32771b667232a1d1c4fa1c8a84e95a2c862db131275b6951314f54576a4aa0c8490a524eaa48acad9618946cfedb0ad285b7474ac9f5a98a5e876a524ec852b2f5862bf535052336d3f16a9d13b2929e4da56b3a7ec559c9c2a596bdab66d8709dc5a9a3371a2875d83b98a43aece60bb3baa4e157dd61675f2a4c55185a982db26eb3252549d6cb939394a4505b6b8aa690a8eb3d7c1fc925093232e4a76aa427e30e1d0e2f55358e8f431665497ac5056b2cb56da425e8c516d67275789ba4e57cfc57a4e759972114757b6d1f1f)))))
private theorem closedC2 : ClosedState 0 238 (0x1004400000000000000000000000000, 0xbbe4009000000000000000000000000000) :=
  (br 123 closedC2_1 (br 124 closedC2_2 closedC2_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x3104000400000000000000000000000, 0x101c400b400000000000000000000000000) :=
(br 134
(br 88 (k 6 14 0xc13e8309827d097d05333eaa42bd5230a64ca11e499364f9f44b45554a10cf4cd36476168c91a950c3518c33ad7656469185134752e750afa38af44c963acaf49a46b5) (br 58 (k 7 14 0x4590a5a8d22acb728450aec5da2c8528e3a9b05daf31d2a9464296aa50cf45d423fab25196a564a35389727ca75db0c2d5415d8b565987131072fd0f5454e4f8bf4850785865a9c5196abf8f890c1d0f5dbac618c35199eb9) (br 168 (k 7 14 0xbf2dc5d8cf312c6ab2b8c7d234668aa514f4ee3e8c8cf95a1e53d358dabc42d3b5fae6a78a2d05874cd5953e56879414d63691ae42fc5f91aa78f8bf9b96e47d1b87bac4ad374ed2d47cb77b91f499415da171311b4b51967a26c3) (br 48 (k 7 14 0xbf0cf47e9e5dabc53976c30aa534fa34bacaac4c6756d5d66ad28a1aa95542c74aab2a9aae44a8f25091a516926a5952d745b48852548da0d94a2ad28e91d90ed47598629cf733c408e2194fa5aaed362832147d134761646de4bab4a172b6a26850d32d476ca172504d285aa94129365a28ca5056b8d) (k 8 18 0x1596257152d157555475a268c95e61ad4312d2954b70f2388cb0b1871908cc75024cb12acae2a50f28c98245a2845d4a61a045d1e499116aa21745ba8712656a4689994e618a94c8af48d71625594288b451595f50a18681174792ad547b96e678f25c93226552578c35da94428e24c982b51c82fa3968559505527d2e4272a553499d15751c9e48d4b49512de426d194b50a9a85a468ca2646a2e4a529d52608a7578a55d8bb14a0d2a58e88a7597333504ac8a9a2a3a4d84da15355c895284972bd4aa7172429665f95e60c5c2354e67972529425db0c4a15246dd42bceb5491a65554a10a930ca72e4711268a3484aa50af094a52ecc1a29149b65)))))
(br 142
(k 8 16 0x272bf2c42956e57c7d554acb322e5f8a12647ba3e9e9849e9d47584b618f71cd966a1d71747cbf17e5592b464fa39bdd023dcbf47d2608d329ca9728c2349a1caa48ba4e9b13e5fbad6e28b374ad614652126f554c53513554e6e8ba869fa3e4fe63651864597642b1a5191f466f24c5353e9d54b0b137b8b0a8c937aca9a2669b53caf9e91f33e625e481127bcd645fa6e8f8fb3316eacd3cb288fccc8bd0a9e3aa9493a3e9bdaea62c5232b258a474f29f8715b53cbf50d314d8bf5c8bf2ed4b331598fa6e98dae7e1239ede56b908bf4c5434fd2149c2a57f332bcf78bc3c5b88b25d21679268f9715aca1d645796265b949ec861e14a91b3d4f4dd0f49e3643c731f4c32ad1f8bbec2648d464186828b932b71f45492e60b2c9ca7e5b8a9a0aedee2a54325c5067e49a2eb73accb8f83e932f72629ba571747e1713)
(br 144
(br 158 (k 7 14 0x175172759545caab412bc45079286ea368390946d5cdf57119442d5543cfb98ada5c8b91d4ad1d755a08eb4ed6db8a1498a4e2fd1b41dd625ca35c95f3524e5c95e61a62e517e9395e61ad47d8c33ad025a8b5af285574fb216ae9867d9e47d98681b88858f240dc72b45) (k 8 17 0x289f46962571a2a94e51716257d50519a2d74a6a8355081a2aba10a32d14a392b55396825745268b7dc48e519e53d169a504b56945c86795e16c9d133acb9a0d558912a72cb439662468e2b68d25c8ca3e96b4d2067b86549cb983cd742611312950238b425c8eb1a4b9a0855051c2cbb33e62c09737504acaa9489a4e5f90b61ad69a30d314ed137289da6289a334d9692727693a828fc2c47e168bbecf719e8f9d65cc1e6a7534a5c92a1e461189839893b9368c8e4269523c90a309ca4aa068a3a8135471868a89ada81aa85688b452d444e8a2aa91a147d5c984e51524a894a2cb45c9d6822d4951523294a50cb742c9b1c8395c84d40d156d28ab69d64ad56e379))
(br 150
(k 7 15 0x12b4f44bc9acec4ed4d81a6ac349e0f1912e249464d5417594198a4e1f4a2d053549e0e8cc7c758e72346c759524c4afa39263ad6230cbf2dd31998eb2de3e93c5c61a2efb14653a068ca366591f46d5eab85baaeaf8ba662dd1947d23a289397f0746c739dbdc0938babc40add2762aa24ad3f54d5d27e95aa741265171415d9a45b976af17657a2e7d7b8aca635348d172f256d063f13)
(br 80 (k 0 0 0x0) (br 154 (k 7 15 0x819ca54b153d0cf5b6164cd6d4e60ec323e2aea58390746d365790751caf81cec29c6f2645d2a4349764d0e40f3073490254b145393e4b97e3dd6703529434ed1f4ad5e41ccf61d1413e2ed3753bac2fe06a52be3e18665a3e0da8b2653d5b83faa4a34f59f0b2be4e13728e169fafc42d7f1f2eccf2be369194b46c9b0af32e3f038c8eb1b55751cb298a549830b47e2e46d2747d2345df731) (br 156 (k 7 15 0x515b9095628da468ea9eada1869397e67d148d1d69ab10c8b14b1a2ada6929ba106989a7630e8a51462c4d3b16a7152d94b69512babeb0ab2b154b7110f9e93da2aaa46d23464c3b2899a9eaec3d2b4669aac82bce5b2b154747e2e45d1f89cc541) (br 158 (k 5 8 0x7595f1f2171b48cfb20699a7e7dabb0f25e43d0b40e762bb0f42e62938af2ec81abb0742d8719) (br 160 (k 6 14 0x11f45c21445254a32eeaaa6a8a47cbbb2c2c5da3f130af33cca1aaaa2a9ca4d10b40c85c5d13aaa9a750eb549465d89b4ae26c5) (br 152 (br 166 (k 6 11 0x26697c3c9999f274ac5761f19075c3d5e4590fa3a4e99c5cb2aa229c7d548a92669393eeb459274ad466083e987195dc2c93aa695a2e91becada8e85a2f13) (k 8 20 0x342af2ec722895240b8ac508162dd46848162a5453d5b4ef425d8fb43d9ea89275468e2ec28e1687b3d4740933552a36d0bb24c722897220b723489a2a4e21d65f9870b2ec85b3cca0cf4c994511a48a0a3190cf468e2614a82bd4a690644a9e4612e48d2a58a1370f45cfb44dca3ec5ada15f4938dc2c55d8a999f62a43d85c5d13aad9487ab6b5a46a389a2570b4652325f0f44d8a4c8294b98fc2c61c9b30616a9c648fc4d23b28819f68995385a66a2067226eb2fcd365544a8857c0d53b2a6481cad14146c5185a1636165d90f679274fe8e43cfb26513a88fb25e9faa6819f71b18a7d91b4fe171744eca45cc324cfb166a72eccf72872d96da134ded4461ad68ca26c50a99730b40e3e8c8fb30e2765a2e243488fd955121ecf226c5ae92744eab59)) (k 8 16 0x11326cc32bc162a8d4d3b93a56919230c52d6b193a67534aeb224654eb3792fab1e292b18a58a6695d4c95256afdc8546a69dc9d2b48ca8b1a44d8a5898759ca847ea72731430d8b2b4df1210f40d4a61ccc81a7689cdd23067976a530e6689a8753b2d14a9a26196f733d47939279da46978cf959278bd3444e5ea1a8a8f840d4b58e8eacd954d31425c7ba7d762d60e65a2e3156f132168ba2683b0e6e03493439b298a5972a61d16675d)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0xa0801004000400000000000000000000000, 0x101c4109400000000000000000000000000) :=
(br 148 (br 105 (k 6 12 0x1d56351cad16e77aed0b63d2b2fcae9854269a588a538509b284c90b6d6f42849b5d9c6a5386aa6129e3f8ca3a87f4a8bb1d4e1566aa4295f71a1677179285431968a3a90a5152a51543c298a8d) (k 8 17 0x9f18aaf12bbfa5e4784defe8b4f9d627d5620d2b4e49f2343053ed7b1e4b23d260ea4fd4c350e2c7a9e4b0e28d23d8ac71265590656a72267550b1d4c8d12d8b3927dd6b70bf9c58f0e34f258b73091a5691e2c6c395e4925a3518a51cab5bce4548a15b97453d5f27e5ac395e71305d6bb04b49a164c91e56afc23d7685b0c0baaea9a9c91e56c2442e8a3a947566aac1126ac94b2d5d92d3058799849aca772949f61852aec932ac5d90a54982eb5b97e256a3dbc555533e8d624eba62bac2724fa4e8ab298aaad5c4697662c252d57bbc36e27c8f1dc61abcb53311f872344793f630a7a3ca1a28ea21cb7aab05764cd8758d162ec8b27c990fe3c90a54982b7758b9a6f6311f871334e545bfa9ec791e8b15ac129e284b7304adbfcb58ee3)) (br 132 (k 7 16 0xa0aca30cb5234ac2ca9dce4f92cb61a2872af2b2d156dac86159539a6965a09658c9651852b9692d46539394eb3329aae89d8c2b2aecbfa2a83471894e4a191e5d266a393eb72168a515398c985a08b2ce4b7246b2d15414ad5b5d6ba272ba8c2429736556e5ac507551cad5ba9a57956ed) (br 144 (k 7 16 0x554529ca5d5952d4e55552d3a8c2282f33ad4758937505394b6f2b7aec96a827597e819863acbf282a6aaad3a3b1427c8f6bd8f4fd8e5f8e1759a6272aca8254d556d18e619a75d4b58a23cb558ccc3e69a5356d58451cd37c8d254d567e0e2f9665895e4d12e6825365b0b1f2969ca8c97226e91a5a9cd155d556f225aaa9d742554e5c689f0a938b1c8f2dd8a2828f4fc9a2dc87308c334d62e3) (br 124 (k 6 18 0x7989f33ee55ad4799a7e3be7745615230bb2b6669fac37d5b462a475d4bced0f39baaf4d2da54dc60b7bdb8e6e97a562aebba76a6dfc69eac77234e5998b0d153353537a3ce499acaa38999c58b41) (br 156 (k 7 16 0x1c6a6de41291ebc967123791648f71a87650e3ae8b9a69d42bca53c98948b1417d3ba298a71ac4e12cac698ab69625e4c52c68a1ca2ca865cd974270ccca08ef4fc488f22c9428c96d1a8c272972c524614a579e459285193958abb2c6ca504d09416297658d96f2394b90c7ac92691b8edf2d) (k 8 20 0x10bb2962991a458ae4a90b92c4bbb2e2454972ed097dfdad12d95624b9394c37186996e77b8eca2a4e3498691e427cb2488f25cb8c933a8e5654932e4594e5348f25c92675998e358854de43531242aeb655bd5b29a42b9472a56b962862936eb041dfd76e3152ab0b757cd254e54af2e4bf76d6430ca290aa6b14b129a70c2ca6b8e6e52d0355d4d9da7e3156d2c4ac87f24cbb16543b29655898b459993f978d0b1ae31574ed3771d9462d7959eca3ac2c26561165675e6cb3312a5cac42dcf36c6fe5c9ca565652e4e542b165a16f2d13f5d96ee32fddb1918a6152b2b5725490b2c53341))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x80801004000400000000000000000000000, 0x301c4109400000000000000000000000000) :=
(br 132
(br 95
(k 6 11 0x20d430be4da2a2d293948a595e938f8a52a4b7678a562b4c46cc56994e67b0cab19e628ad2addb03)
(br 74 (k 8 15 0x914ac2b56e5589b5da4c22d276314b4dd6e55ccc55a0c4b52b8a8bb0bbb3a86af2872f94a6663c49d8e3e21caf1245d2158ad318a709da2bc9b96857b15a70323c0cd3752c99ac68350d7615a52936bb4995e13729314bb698a7315568dbbc959769cafe4e71e2a6c53b529b193310699bac8ab4cab25b03979394b50d4654911a9cafe4dd6d466a759dd97f23792574c54a5855b49cc34aca532d4575a58d3b2574334d0348f3e15a5da725b1d6a9a76a1a5691a0669d8c9ca478fc884e52641bad232db0315a8ab4f06504a9a9296bb5150eb40cd3b1c7eeac7) (br 67 (k 6 11 0xab2ed263850647d374b60623586eb0968bb9cd945d2158a4c9494b51b4dce58a87f2ecc52565dcbe52d30d32bcb730d1b8a94e52ca7a38d33ad6746e52ef) (br 151 (br 39 (k 7 13 0x934cc999335d894976934cd6e57bac24d76a1866d4b99a86bb9d94eef266cf0832dec6a9af6a5936569ca52d634cd76d30a1bb4c547d8e5389bb15435d9a667c0c33ca72bebbb19634893e4a5155697d63c94a9481d484faed2933cc529efe1d6c54a672c3) (br 60 (k 6 11 0x13352d434accf53caf12e4995ea59494a6565db4c4f9262347724d76579065154d69bac5152d99a525399e515194b58a8ab0cb29455763e998bb33ddaa68c52a65b03) (br 32 (k 6 12 0xd54d12469adc959ca8513e70ab46796e4f862a84d12d4a91524da04915d95a1db454a549959ca5d) (br 25 (k 6 15 0x3ad032ec3156b4b936558fe579764096ed31a655bbc5bb3c4ad2629d02c3099926ef31d2b5d94d26f4b54d434ada6594c50b69b9daa6e75a90b7b19672de4549758c534ccf818cf315865d) (k 8 17 0x1df3b2bd0629a66bb33c4b97633cbe4d85b5355ed313347d8e67c0c4b8fe2b58e4f9394ad5e5b976eb1325289f2b58d4ad262b5a94ad02c3077952629573352c72d0d2b14b99b3d765054d28a5c9cb4323f532c74b22aa0a532b6993345469a32cf3158618a768a7a6f458aa84b93447698a60d8494a5ba9062d8e8a8aa5a0c95b59cb79123f497588f9da67d14e5535411532d8197420d332ddd6819767799e22a62abcbb1769b3ada624c816187799e69987391825489340922bb23e949da8aab49bb1f2b22ae52e85c1de55ccc99b3d764a51f33c5baecc569820d7676a858b59d1f315d6535414b4d333e0633ca0c54c56189999ebb0be33c6f4d8bb57b4c47d8e67c0c4f95e5d96eeb091266b2c78c5529634e52b49b0cd625))))) (k 7 13 0xfae55fc99a56cf2fe67b0c4cd3b5dbbc2bef61873350d7622ae55fed6434ad454994a54995b4c6395e5d88d619a70313f618c334cb7bf9294dea629d4d344ad46bac306a9abcb7758b723c5d91a36062ce6f2a68c5b191941b3e0655813eeb4ee66b1a86bb46c9b2adde032c4a1a70ce52d22b3716926d9e77d8c4dd9e99d35a74b)))))
(br 117
(br 144 (k 8 17 0x644708ca4aa8ab1454514a526a6a3cc9127cad2ee2a1ec5d5898aa92aa51ca7cdd6d4cc58cb515ac896a2a99d6742515375b52dc49595269a2f254d54acd15c29a9e458599283891e4bdb129ad65498a99d704a6b3aa1644796a4c88f2d4e25493a935535491e4c24b55553469a16a11533eeb3614d562692b2d6b42bea82b6aba96a9a4cd1f528913858a0c5b0a3f479aae438a2a42a9a214492ddb11c43aab23eadb4d1b13894f5b559a699eaa51515050a2c79664afceb623896da6d545368a4292a52a2b634f8c5293892aaa4d368e2f29badaaa9c438e8a8aa6a5d4ccb6a934d6757729252ac8b1b1f292c4bb16e69ccc2c5a71faa8aad65892baacca56d5058a282bed56ea16d99d5575a68c51598fd2d532dc51ec6a9b8cb6aa729a28a39c68da9699b14b0aaab14a66b39) (br 148 (k 8 19 0x1474acbb27ca2adb4d28e9a8d3390a13096a5d16a9a8d2992a66188fd8d2b5ac46ccf3e30cab12a8d2c6419877f27efbdd8fb54c8d194771c4428e2c520c348ae3d91a4cd3e4aea6951983ca143cb059d11b4d208a4986aaa6f6356cb4ccc2e75553e724fd4c9e1f7776b4b1a7365272b1a6f532e9391c499272a6932a120c1eeca4692b1d49fa9a54d62ab631272b5aca2a2a9fd4d0e11a7dd35532d246aa7391865793e991f6c158d644e6ca4ceee4e6a625d863059d208fb30d7754c9e1f7655dd532e8abd949ca7f5330cd647d2b439392165d1c699305638329eb1acaa9963a0ab21a67dc7c5da17492c6a9cae8a38cc307c41984859dcfb9696f57c34d5d8f95996acb631a6566cb539c8d9b3e3eb3a9696f54e8a5a55b54eb3552b2cfaef4999a7f2f) (br 134 (br 88 (k 7 17 0x2aaa6a82525355054d34af254972351525c884768c534efe5fc6a5147946aa65cce421da657986490c32ed9d24a82565792a6c26969a564ed4d672530bb30d2e3f89b22c5c99d5e4f9744b95e4fbcc27cca2296a4ab045798699) (br 74 (k 7 15 0x91304526ea428e256712691354b693610b734e92c88f338cd359f12ce8e242982566c2792ea2490a2a6711da85676b226b59c085d2b2491e5916075260964a293f4de9369034e25354cd8a309351c49176ce43098e99) (k 8 19 0x13b54d2b47c348ae3ecb94f869ae44b3ecf646aa60f2249332d4e4ed4d5371c71f438e354cd31a634ece34c9221702a69e42e284a9214b70ed9ca9a79128e347c3b9f64557246aa6791993f5052d4ad351db37534820fb2e4f32d5053b23f394d469cdd53278d320d530d3bf92d7d972a99e4ba594fb235531865b9c669aa68735d64aca82b089ada5416a55934961a49339c932305395848fd64f226aa95253914dac9c279128bb34d733bc812a6999a67996e5d9ac661a44f96ea9524536b2b09e48220cc72ecd32a6999a66b278af2dcd32ec3155267561a4a724c9acba558af24cb716f7358d532569cb4d0f4b))) (br 154 (k 6 12 0x1654d2652b7d9e63b4b15b72b5923e9793b5b78259d2fd59633914d9ca8e97ae45c9024ad553ed634926661849174999c49967561526560ba4cac4a4a554ba38aca554b4bde715) (br 156 (k 6 11 0x3b51f2eab2a545951fb1af63ba772f23e76d2cdeadab12ceb9af6779a6b691f51cb1d96ff590edacaca97b0a2e962b9) (k 8 17 0x4ad332f6c4aca2669be84a3e256570da4568b0d957d97b7627769a582eefb69596cf45604585676468a438f37931eaba962d6b2d15b997895d163e5d68ea787098a5bd5676584b4ac2a9d5667590fbaca668fa369d94f2d66f4904cb0248d94b13b6f20e2c53bcb734c5ba3e1c487629a45ba6497915314b73c8ef34cc522b61348ed4c9dc4befe4faee4541d5153b6ff5522b61348ed4c8d4348f64f9862ee692649f0f35b9e487bf92c7184753d8a34d6e4dbec254d21a3656341c4ebb51c892312b757dda8a876a2b2f21c60d96f234c9b58adb95ac85bd6462ac4244af4f91f56cbd7209f53ef22c2ef2dcd353e2a58d6428a97a7e164dabea7bb6932d0acd545b8ce57aecd197869cbcaa976b199a364be6e162992b26952458ae65b41))))))
(br 112
(k 8 17 0x256f34ecfb57894a8efb9fa662c5168d92121d2f26ab14ce06c352c2469fa661ba428b20c6b26de67da76b708b15260c0d4e5bb8c12e4dcfc5ed4b4acf647ced41936af798af4fd3361a3645afc4a89c9fd42588a3ac458a37331f71f15d90a3294c2c5097254c552e4d5151c6b196241a2a95a1d3642cad4fc85d3d2f6185052185a528fa95151261bcf6b10b4d14b194894963458cab4a95f899a8e8fa4c5095256b8c20c8b46d2ea39e654c556e46cfb29695a6a7dc7d47252a3ac43f8b690c555ed31335ec8b71a0661959504c3133c6b42bc89a62c84484d2242e334d53154d469a1729aa830e5ea5d155d555495046858d5e44d316aa42d3348ebb2113f30e5e6c58990ca6c64a5195d429cc547f172152e7252e5622c1c48549a7c8acac4a51f52a2a4555e54b4d7ec7)
(br 97
(br 172
(br 144 (k 7 13 0xc71b50325c63a06799c68b22a539c65b1a64298e579ac31f3948d4f459ec5a6867989f4e666819359190322acfe5aec1a7334552938f16ab04bccd29454ad698aac55e67193381deca2ada96a2a9a8e340eaaa38af38cbb79d6c94a2a2ecc740cd3aa95a50d5f34ec634de6fb) (k 8 23 0x9b316bd894a34cfa1a06bb2e6afd6c77cec9aa06fb14a55d8a4ac95e75575268a18b45b2933516aa12e5395ec596871a66c5594a69326095538a6f299a8cf38ca728b8515a55214752953514e42b1632315654652d7c8ef4cc8b25c57b4cc54d62a792721decf2ece3968629a4998aa3214ac51d54d455354b462c64f25d2c69692d639639faf631e66369355a467265224285db3cab698c54555e819455f5855b56563485134753154d19d5268a4aeae99ca5552fe94cd45d99d95ce48cbe4315193bd9e7dcb457c54f26b08d2b695a868aa66ef3ccfb5d845aae8f19c996794e22af34b8c5235194d6061e4978be971064d932cf6983e91a4cd1462a2a9114e4957ac45daae429225792b252bb2571504957d1da645529779575ed6f71a06870cf818b12b4a514a9b22b2b699154a55ebf))
(br 157
(k 6 13 0x10313fa4af29c972968815949998a5ac8c9fa7299cd5838c92d48df28aac4819debf31c9ca3296a2b2f)
(br 167 (k 7 15 0x12909f5d916e342c40cd338d0b50d41a3a2a50c568d356cc53c89ea59482b742a3ca5490ad949e51940834e8a6296b2991838a8f292e555103a3a52b7ce66b212064a5021c896d1cba4647da07475fd554e66a1a74720c6795ebb2b646b1139bd871a16a5b1a072f) (br 182 (k 7 15 0x10338c2d69a96acaaa856ca535534e313551e722e9e64c95b672d2316523ccadb3e7e8ab160d7511b868c596a528ca0619e5898ad319e8b2bd030c56996a4baae57a07675d68abf14d366d0afa40ca4b1aa885ba89f2458a5a856aaa9ca4ca6e3c4e652a529b23139bc86992d496059d94df440e7279cd68b21) (br 187 (k 7 18 0x12d7ca52a697227295a66f9435194b51559529d094d625a145565e2a4c95a5e9ce3c4a65e456425f872267212590d465037d206534aaca64240d7ea548c24d4354d372049c9c7231c685a2a5d21d359098f714e32537d252a54d65e40caf2573511e77c8d6209e0fb4d572d5032bd7f45) (br 192 (k 6 10 0x4b5194a56720614ad32bd03207675fd15751f28694794a46256a3e45675d66ab129acea6a46535a39e6aa85c9d4aede4b1314a09723cc5529466c721) (br 197 (k 7 14 0x10b699de67a06bf1295057962aea968f94e5694a6aa8ac841225ce85265368e91ac459503be9194e4bfc7cbc9c9399aa5295aaa216d318a8b33d035f8cf42c96a5240a6ab1256a9a0687b3aea2f262b1a8aa524b2f28cac2312832d40c4990291e749caeb3590896aed3f22a96b1caf40e5f45) (br 202 (k 6 12 0x1154d496a2a9ad245f521a2aca3966496a8a9a927895e49a964458b14b98eb914d58a5e90afa9ac649094abea46f9) (br 207 (k 7 14 0x8148c4a5264a5024568e91a9a7d2ca7ca9a5954da392191a448aae4959032bd7eba91bb398d5f5754b55590a94819c614f3f5bd673bcaf28ecf2bf2358aea4d5494e52d2924ad4b299790b524a3c0cafa6b43293239085c96256b4cb522caf40d7f45) (k 8 15 0x455194b4f917f2912fb29f218a8ca4e9a5968e91a4462aca8aae442da65aa368195e4652997aea6357d252a4a37554b44b5f29ca9aa4dd642a51c68192d4ad394552928e9ca573525a95a524ad339ad9c3ccb940d1e2edde57eed6214a5895ad32d46992e9f90e8b2bd035f8f92932dba9034fcafb1262a9aa0a2a50cabd55499492ca1a6e8cac231139499194096f91e7494a73359090b4ad8f1418aa7262a537d1554ad41526529ca1a90a9495cd65f45085abe69d54c590a32baaca4a5655065a4be1a24d478a89aa5b6710b6995e9fa06bf5d4be955526525f58957d6fa0a6b211025054a9acbe8ba9))))))))))
(br 157
(k 8 20 0xef40c8ca727c932950ea41ab29595623c7727ccf3bd7611ec73bcfb2acce4ba072f176459f667ac4bf1767799e31cab46d033ecefa588c99e71aec4fd3371a565d956c740e5e16c564f24ca928cb1c8b1f6974a8cf5fa945596e5f9de1e52f2c5c65f0cf5da06559f66389546dc65f90309e3392e81cbc4092e952c4bf4d9a419e9b5da067d84daedc65584ccbb4ad0b2ad3681cbc4da544b91679638ef5f9f404bc9fb1a064f5da6c671034d8be4fd5d1b719f65fa1c4d93e4784a94abb46c6767a067d82b54abb19dc638d561154653f4b5372f2728c8b295126796388590681b1cef5fa4440d1b679de7190b3ec8b43471a5681cbcbf63ae452c07d06bb46c52e3297a8296c0d9e254794bc67a82ada6a8cc0d8e5f8a1aed2346d5b26ddeaf)
(br 92
(br 167
(k 6 12 0x115b78b12acafa388b8fa161fd4747d6ed31a64da16ef0a781a3613920d368769890b4d1b5bb8c4bec63ed1ba391b9cb3c719a638ccf4553638d16a5a5ec7)
(br 141 (k 0 0 0x0) (br 177 (k 7 14 0x1191de71ac471a1c135152c5a652de681afca0a668fa7295d9ca0a567ca1a9ccbcaeadad08f968539a69a163515be96d4de832117e2c4cf0936285e58a2c8a84b99dac21d6267dec67a6da634cf333d414e426e8abeabb21818c75ed5b18e8b7191f0c53c90e699632d435157d88ab4e5759) (br 182 (k 6 10 0x6994e8f9c676a1c5ad3f699e6679c6b12161863e5399e34ccf2ad033cd6276afc729e63952eaea722c55b210bfb2887174f92732162862cb521535351f2e5589db59) (br 187 (k 6 11 0x2168a9625790ed30d342d5d95a72cf38c2b53990a5e5fb1c71a16ef1c634caf25ec72fcef728aea979d5ed2d4367255efe22a8fb4c63bee5634c8b38de759) (br 192 (k 6 14 0x24696a6a86a2b5960d67156799a6bf14162a2a28ec5456b23cc6f210f369ac4455a67d9e645656af17eb38b153471aca9622ae590a6c3152b4550b6994b48d0b7795727dc687) (br 197 (k 7 15 0x455a6559e68195f5af76bf156798f25888ab4d033ed0f4b1f24b632b4858c6673670ad96a732f2ba7c98d45519beaf2a0c8416b3455e7b4ac8b698d322cb7798d33ce063edc648481a6645afd561156999e7193e792424f1a65d2ac699e681afc961c6b12fd155e4712667199e8ac853622ad33bc69b8d0f59) (br 202 (k 6 11 0xf33943e88e8692b4dafc5265aa0a6a869747294538de6a3c84698d323d2eb10ba26d7e4b1e6958d33cca740ced5f8f35891590abc2c50b699de14aa3b4dc687) (k 8 15 0x8aa16d338c69bbc69a0625c5d908cf5890b5f8d32dcbf3bd0e2fd211c687e88ae92f212c45ba1cbfe39372c456a2b212970b20671a1f7a17e6299ed31399097ec71a69740f529b1a69f8ad25e4234ca733d623cc973bd7e22a4ae16d32fcef43ecc51c90c7c516ca86a4315698d34ad035f8fb3b5036392b26cfb678d348c9b77845d1ccf1571f3b515d98515238f90d4862ad30d32a49b79a5681afcc72564d9f6cf1a64da56efd4abc2fda634cef2fd2e38cbf4588b2fd8e18e7b52cab5aca3bed2bac848da6959ec3b2470318e67bec8b1a65f9f677aad5e25ce312eb7116bf33c5fb1c459567da56af1b89f1e6af18e6795f212167995681afc963144f4ac4cd0b909747199eb112b4e447a1a1abf4d8a3a568aa16d33bc69b8d0f9f)))))))))
(br 87
(br 172
(k 8 14 0x29655ad6a9a46a3b4c45696b5a46bb28e2ed9e63c0c244b7c859e34cab40d4348d766393e246bb3b55a72bec8fa8e12260a5491a8eb11e5761fd695bbcc5f9235d8c52736517da5a46a9a571f155a5aa695d1c67aa6919532c657291814354995c55a63174b1bd2323ea3b4cbf25aaaa72c7818a721a9184b2971abb2449f1a6ad252a09f296a2a86d549aa5a8f89f21e2b2b395f651d1f0f93ba86454f97dad272aeca9ad272afc8a8f290adde745)
(br 177
(k 7 15 0x17b4fd06a1bed2340c4863ea3a2ad30fb48d765bbcc4854b7d91f69b1cef24612b49a46a1ca45da571f10d595271525ea5a42cf0ce4294f194e248b141dcce3dac5a61ec5b26c4bb0ea5a46bb28e90a2a8fb4c8aa4276adde628e8fc8462cb46997e63c660622a8f91f50dab94a932114a5baa6769e7670cf96a1a8aa869ba3e95d2df745)
(br 182 (k 7 11 0x9b1435d95a72bec2edf6b723eb29392b652a3b4c5dbbc29e42c7296f312b3ed3748e1a4e5479a8f9585499694b254bf1e6b18c895a86a9b4ccf3bcb1049cad6b54da6bf9485898b5b47c50d5b5da461a7439cca64345) (br 187 (k 7 15 0x21c9f1815be528aa3ed31365d89aa0cbb27df652e36cf11590a5ec71a691bbc45576f315594a322ecbda96c69ca4551f95b4d033cd23cf9394acbb2fc72a528fa2ad31daf3c48d34acf354d23ae8d35685d962d348ddf45) (br 192 (k 6 10 0x2528ab4d033bc909da8ad548ab942467720da677d1ca5ace91962f31655d84d678cf588f91e71962935769218a967177212fe5345) (br 197 (k 7 17 0x1218da86a5b4d5319f0348c6996ef308f9628a9a2aad2c58aa77b5ac72d0c2c65296a1a8fa2b2b69821c9b24e96d35ac5b9174356d7619ed37d833e9658a5290b4cfb918d333e062ad2b11e7b26c4d696ada06b5a86bb18a8fa2ad309325696baadde745) (br 202 (k 6 10 0x23ea3a2ad311551e424a962cf11590a5ec73bc314ed4a962f32425f69245521bc9374d503b48ed485f25ad5b3cd5348e3345) (br 207 (k 7 13 0xb9bed1b40cf348cef12351da648d8e779e67d19e51da629abb79923639de911ca418bb3b5f634d9e22ca7639e677a941774331df622a56a8eaad2c94a8f6b17d2dd675daaa72d0cbda5a86cada62ab4b1578fd0d6b4ade64dd474fc5f6f74f63d6764c97a6b6b50e062f6aeafab5d2d754864745) (br 212 (k 7 14 0x4d63e3ee528ab4c2ed1569adc34d5da5ae6adaa628ed38d8532ee064d646cf29697962f320691a5ec72a691bbc9185898b472429ac7c2c65691ca4a5aa695c55a62528ab4d6e137a58b15ae56d31f695d4c909f7230e24cc0d9e22a9bd2c81c8495cbd8e1154de964dad681b4cab4ad7e5956714e8ad2d7522a76cbcb123e9aa2b217994b56d5348ddf45) (k 8 17 0x3cc94ded692d4c71a663c84a190346d9e47d476982d8e2a6aede64bd8e77a4491a062ecc56992f6788b6392f799dea508724e8681a461763f98a589554e6432912b6292658a534710d2297d4a4e290c7c5d95a43656a3c55a648c4bd21948bb51e2ad35b85da96b5947396a652cb195b4ca5a432313990ace97923a5c0c4a4e233929506aa52e56fb6786995695a069192b4b1a681c84a19ca95cbd8e13695ad272b4d035f8c52c44d696b391f4564226d623e65ebb0e554eae0f8f929afc1e69690adde652d2b50cbb48ddf45))))))))))
(k 8 16 0x4bd4d629613beca594a6b14ed86d642a65a9792f4dd232eeb29332dacde4bc9dab2afb492f22fd2d54d0495ace3b5ab5265e5f8c74c8851745d577bca82712665af91c6698a5ccd473b5f3391a9436b29c85da4cd42b4f2249394a882176792890a1e4952ecd238ccf2ed226884dac643d2c8589b42d9ebf26824da65d99f4b1c677a1c721e559244b3ab34d1743cce58b19067d8d7f4e6ca58c9ba98d313eee3bd0e58c5d95a9caa6d34fe5e1de58dc6bb2d48b25ca99f667b4ece10656b4cab5fca47d976418c751e4609abb184c551e0648c835b862c0d0b6797e33d1f176c527256ca5a61f379272a4985e721))))))))
private theorem closedC4 : ClosedState 0 238 (0x80801004000400000000000000000000000, 0x101c4109400000000000000000000000000) :=
  (br 137 closedC4_1 closedC4_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x811004000400000000000000000000000, 0x901c4109400000000000000000000000000) :=
(br 134
(br 150 (k 8 19 0x1750795d6ca4a97452af21a8caba9c4424b9ba8f752d594241e43ad2dd45c8f2390a733ec64f9e7b1b2a568526539034479296caaaa15d96c589265a1b8842ec4428cb75bc995626920714a933b1a09a16155550672611c1b2b22c2af20e25c8f36576555428ba28f71142d4d655528e85d2442d1f2e523790c3acb2271ba8c31f4b92aa388fea11e71228e426b375555419c9d44892a122246aa3e9d465255332e8952e4914ca72b1) (br 140 (k 6 10 0x6156d654b4d94aca96254b128ef79995991a4f4508558589b282471ae4d94ea7696a2d49158d24d29455666e9796343e4f4d) (br 162 (k 7 16 0xed0bb5296a216a3a97a130870d04a71425cab6b7a8f093ec5fb0d8a2d53961d6232c5897ec376caca18952c54b95ccd6516a5d442ec4711df6118e99a58c54a961265621dea3d8509161266e771362ce9db415265e256c529d471a6e32c6b32309db8d434ccd39c8d33ee563ee1f27) (k 8 17 0x13b4be3e55e46212b5ced3f8da4f75061c6adaa5085c6895194b38727ba174ab49231e76249ec26971248c87c9eeb650ef42d1f4bd2725f3fbaac395084e34b12fab4b174a69547b6824e3695a3e3b64e910d1a9a8f095b6ea342629635351f0b3931a9ba464bd232c687c9eea52891dd561ca8c30e334e4e1ee48c24d13b65621d631c63f752949388fc2657859cd648d8ed3bcd153d3330e73551614e4992f276a14b5c292a6746c50a38e1539628b55e59d264c5ca8acb0ce1aa9234cd374fc4cbab1fb2d043b676849c21da62aca85a8f3b213398d8e11c25a9627bc6e6656d33594859f69f149b1ab2914e44ed3361c3e4e133b1b0caf2e476c9c7b8c3ada8f59386574d))))
(br 150
(br 132 (k 6 14 0x17958d39adb6256aecb28b72ecc2524eaf7133332be61a8654bb4999394294a2ed39b294d6257151cbba2ca47b9db2b12b7ba527692b67c9c6598e5ba8654a4f1f) (br 147 (k 8 19 0x29b414657916e76d242e6f294cf53927a76a92d4972c0a72ac876a4581566f2246e0ae595605492fe79b523b72ac0de53923e246f3593a89e9593a9da917543b5239f12e7f1db57075b195ac72a93d184349d4cb752c694b12baa9a5646948de62e55a9c93915a5e4edc0a728ca443b459345228cd648c9047bac6b942885228c326c7517220ab4f34e4cb65162344712c6b2208aa0af71a3e67a17412d6613ecd13b52227276a44d21da5fa444bd5c7f438b594e6b50cfb4d8994e4fa950fe7b962286cf2dc7dabcc379a574525e17f794f519b58a094f792856714efbac8a28fe8718e9b2bd6e10a56b8cf72c53991b9459e7647ce558cad4ae82c4941c0872de68a3dced142a7ac94594a722b37942d5b29d1f1c695a72ed28b29a48691e471a3e7b94ea4a72392929c9849c9eed2a8b29b69293b632a5) (br 97 (k 8 18 0x9195f42e369d869c595f4ef5248d2146f2a32dd4d4b2a5c88a32d949494d90d540ea30c2d293b4bb51a42a513bb2b2ac2aaa1daa367cc7ba91929ced4a57e5556290e0446d21ba92946445216caaa876976a34854b772aaba929484bb29ce352db4ba962aa975654854664252d3c0e6329596225685174999eaea19494a933d2c6466c4388f25894252dd494e254d90d1477859f1256d963295aaa4656d2c64359) (k 8 16 0x1654f4b147d211cb191de48cfb638f76999e2eaa6b4cb76256d2831b4a442ada529ca3ed1b3cd6f1f1e68dc641f68fa54e5b6c8cef57d3c1c48539463a66464f4b1536428c8b29da94c8d2b072aaa53212531952852adb75624850ef5b76223eea4c8b77dc8d4d28e9fa9a94c655f450a1abeed4cd363895277b02a08991c6af3b4b91c65d9daa58c955294a29971994a561778f5fc63abd4f0c74d9735f29f4318e99bbe463ec31ce32ee528ca56a5236ed51cb933e173b))))
(br 132
(br 162 (k 8 16 0x1333ec9eb2c9e9da1269e939629db2f30c779da62ced4799c4c97aa64cc99a8ec54f462952ed89cac27279534992c989535a225f396254d5098d2d25976442b444a94a4ca8495e94a1a56875373a5c76a227390b29929ead9f695e77520fb30d3270965a9346da10a2eea4991a4e12a459672a11067a0a1308b25d11354a14494f6f3292969989caee8e538b72ecd1287652f24d176617b9796c5415c44fa146a4f2348acd0d37705a950ce44f8439e4a95dd858a0997ba5ec732cc376868db4639ef9d5e65323) (k 8 17 0x2e565091b2932c8ac3392db494a45288fdd4ed9c83e88de154214385d4ada23e46f0ad2a84a5c88b39daa33dcbf4bec26a56d5851b70ce58a12350b5289a3739b28509a2bca9430aa19cb16525d51f46d65a4d74b28ba8cf42ac365a482858b1f44d1b0a53c94934d956d2ca999cb9430d3b0bcdd5592b339629db2f8995954c62c4e562beab2dc62b0caca96cf0cf81a26ada927dcbc619f73b938a3a9219675196f22e683752b2b2a8f390a3679968510a4aa663e21427d32509769cd9442952c594cf44f5965d9414dd39898f72068997e5b9eeed2764e60669b3ce5938a5b3cbb4cc9cbb636283c14e4d15e4689c254942bcad55713365236534d))
(br 140
(br 166 (k 8 17 0x1db374f52f4a49ba4297a4e7681bd62428ea76926911a437af2499f72a485273b465344a91a4991da4c8ca34ed5794a6da2f29116b51c933e8619c65195fa52e8cab170ad44ed69172b69c28f9bb3abcacea193b50e4e9e8e194d943ddc6b29790f3652d6acb46b17987bde4ace2e8e878f3a18b2bcd0f938a3abf1358d6954d0b50e522c643451625486a34857a4ea92346191ab92c53e2c89f2c4ea30ccb8794552c69cdd3d4ed2f79976c5) (br 158 (k 8 16 0x1591e4a923448a9e76a54651d445a663cb942bcd22a887a289b30c61abce226d522163a8ff4f1df3329c47b0d7217237cccc33b52236ad2ae585654912868fb9214ee530cc5d8d654913baca92c2d17b2850a930c9998691428d456522229ca328ea4a9da29cb90cb53cde913b50a4909199986459da5d1131733b49dca394cacaaca51c91a4e9db8a48de44193e87ca5d9a292a990aa42875574488f285b28ac8f2f32fcbb32dcaad) (br 118 (k 5 8 0x149614b50852b589586b365071a94c5acd7453ebaa498b29) (br 174 (k 6 11 0x395852d4d29524c9ca5a96148559a2de4728b5a2e340f756cdeb2a2a3e0e5acab6664cc2548d33650a5517125a945615652d49f6b53256ca43c891d16c2c5) (k 8 16 0x48a14792b22e9223cab58910a3cd84712649994e59c8a6256a10b5962461a667134449c51c4b3a14a91194712e8211745291a71144e1b0899ace9fd1d5349d234ed324dbc99527693a66a7d0c09a5d21522214e21ad337911c3c97950d0a3885fe75434c964488f2175591e49a136928f19eafac2214712656199a7767b285faf24ccf744d63b391e9f167e2b13470931fe2665c3cc4b3abb9488f13b094fa228ca36de461a526b50c42d3b79967b194f5b68e5e506246f3a197761247b11232a46d2e8a9234cb9d0c326cb9328c32e48a4aa65622b285a76f358c084fb472ece50b72bcc37993ea3ac28534a99b02dc87d53cc3ce8a9164e1bc9744dcf25ca7694e258b45)))))
(br 144
(br 158 (k 8 18 0x4a98ae124450a6cc308998670dc4a39a4ab14770a4e53e2695194ca88f5ca16ea22661db455ab6b90954fa569cb858a6a4a7e544a9695c5915e6ea5c69a9cb86aa15634c9ca7a67137285556125e7c6525c28579bab629cd3cb0d749c942a714f5d539509626d5394884a1e58a3150ae8b0e8b8f266514ce2897e30d4f4a5414ccba1c34d4a461df4de38442b0c94d15262c6a2b0d41a3d5c162e12e489a545ca16ea1c32354c70d1d8a384b58bb4f51eaa273715f448a73532475f29e5398747a2c0c2a653e8f752c63a8ca4aab539708e55c9414a64f1f) (br 166 (k 8 15 0x1425c8af2e6c2e5215750e1244715850b556445af2ac08c0e359d39561ac8d35799d5ca4e7509f5c8a2548f21e54228e95ae4c3257272b2b5a8e351363c95e5dadd53b08619c4caa842bc7938b86aa0de49ab2129f4a2aa6da187336556d3852f4e722c50faa2a4e32a72c4c72c9d595b4a787d61a8f45b0865234911d43a8ca4897ee55d44698a72db572b103dce285314e0df591aaada5a942c08712868b29) (br 170 (k 8 15 0x4fca3a52d32736d0e2566c2e290a5867294895a1ea7a7e97dd4d4e7438ce56157d14a9ae2af9392b59d948ba95a71a0961a38a515b47a782eaa15cef34357d6d1c42ece225d4258b14a3a66d3acb0cbc98a253a90446296aa16473a248e256485a66248a24ccc254de4ace3485a66b1b082ece3bc83ac2c4d314e254d0442e825aa7f2bba894d3d33565419c8754a4b156c4c184a91a8c3389292095951cacb5b2f0e211f634c2850a47b9c4a9bc83a9c58b41ba8a925c9112ab15689498a54d04ad5a44a51f3168295a6fa96473a2547d1e469144685297ba3e30d8a712c672e1) (br 114 (k 5 10 0x1e4b1b0924312cede4b9489623c9743fa9e5e5f66c68251ec27134339) (br 182 (k 6 13 0x1a54e5416549cdd4b51522446525389bc8c5505a920972d88c4de541ba92b5f462abe574fb30d572d77394e24beb4281d0454d8ac6af2634b9b1579a0dd4e2282949c4b19c885dc6c345) (br 162 (k 8 19 0xba86d1e8c248de4b91a156541094a5488ca152579c25290f3e947295234f1422894a36892709224b1fc65c481e98a32de430d8a3e9222c56aa12e73a5d034d625d33ae2aa497a8ecea44a56c4136b548dd6f22088427d0f51ccf3dc4914491a16b89ee67a8e879845c8fa91bc828f0f5cde58a21e35a8ea994882850aa2294a3686253d521c3891767ba971a329631ef0f3cd0a214a914b8dba8a96378a28c5c8aaa12a47a1c68595439282e2a1522712b209a52a443e94a48a87121423c972c5246a0ad73a172c5152314c3794a50a11b2956497a4e49e269be24850aa5290a94f1497dd4e3a9061a52c52d54339312528084fa46947428e4a389a5d9245107a269c44f976a1bc9896545da8f793085a986f34acbb51c91ab253e8e834e56251cbb257872dc91a8eacce58b61) (k 6 10 0xc49c59d4e5915844e53318b4389ab3a50e2b0a969ba839529eac98a2f262d3d4797889ab2c538672a0dd49ca52b5)))))))
(br 158 (k 8 18 0xd8b1a851656355542aba995b4e109b1de61abc61b4ca342857a4e27e26853c87146871105527087138492508ba588c349caf26c348b28528e954cd1430ccf819a630d5b2acb7a19e60bb258ca4cb0c619ad70d7493bb64638455d5bac959386ca24565a6c9e6629255ab7279785db0ced0c3acb0e76abf2795859586939c32394819723a2a6ec34cd294bd4f286c5ab695c9e1e143c7acb2340c51e5293a46e88ca60f62aeb0cae9229925eaba4f4f1775158640e5f3389825cc7a7a66e10f34aeb3278fce4b9) (br 160 (k 8 17 0xa5534b51c249d2346d1f12d942cabaa6a3eb2b3a46d2f4ad1faabb23955dd487d21452596c2610d350d1f46eaa72a9a750c2269550c2b2aab453894513338cd389a3f5548e8461a46a296d2d54593bb46156d5155d6a5552cac25d55901a2a9ca216b27d145baab2a6a348da8a76a54574c22aa94e2c5179a2aba4ad552369ad89556a6725698d61450d6d89a3f553b55d2aab6d3452ab444d27a2a3eb2abbb138889a4f452aa7d30ca51a5a20a530e1691a4f450d11c579a2b034d11a38d75320e34d6c4ad28aa68e2569055329) (br 162 (k 8 17 0x778ce9346150c53b1471bb54a2b35d2d4d13b55e4cdc22c2a1d6587231ee76a672b0e3594cf6196a16c454dd4d4bca6f6471705495866654d5f4be9e594a74cccf68923525db270adc8d3b4bdc67ba8e4ee661c6a3a867bc8d33b292b03e94a7991d7497d3c38ccc99a858a53d3358c4cb392b12b529c25ad87672c6160d3b3ce50f93a46132a548d0f384af49dee17652656a543c52a1ee12bc87c9e5e4acbb0832ed8e65a2c58a9e5d9a228e5dd5d277189f43d8eaf10e48d0b638933b4875b9765f95e4ccafd1d392edc7630c72fd3e32e1e958b55dbdc187392c92f42cc32c5065db4e2729) (br 164 (k 6 9 0xe15b5630e18da46c349d4f11b4bd27a697daaac44ed47b6a9ab2aaaed042b856d5969a7688dd8d77266aeceeab29) (br 166 (k 7 13 0x99b14b1ac93370c4d6d1db2b0d1b69855b5c31b0508e2c52c4edac965346db27127d298564579429795aaca322bca1442b6aceaf2104a1675b55e6bac5142286f2b50f722cd35bd636953989a1755708a9155550f5651792a469344fa4cad6db29) (br 170 (k 7 15 0x18a77cec4cd6f56e272f1da99cac316764cdc31f226685433be765b6ca4ecb7afc6c3eada85887b1cbf5290f0ef9da56a3c6d5e28cbf2c45894b4f6195709dc3ce2ce95a4cd756350c5757b9da56a1ac71b07d5be9e618a55b6bb3916a284a91c579528822b4aa1dcd3338987dc3c3895b5d50c665696750a56ccc0f35d4ce268fce5c329) (k 8 16 0x5d4b0a1e99a3f659dab24a69e123a93441c4c55287a56523baaca5adb64f390b0b1462db476ad59118a76dd4a394fc6e14a3b3b658d8719ef7507d898a322caf709a19db14c88b8b16da384a518b6dc296b8d276ed277659186296abac4d233b65e4ee3e6757913b53d791c54a70b036511338497d3c4152e1430abce24e2ce8b3a5e8982c8ce7d2dca5389e452b0aa19cb144ca72b59486153362899b174aba9434eecb23226baa1e76cbc29676b2b0b1facd740fac58994a57a3e57452ccecae5))))))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,false),(135,true),(103,false),(136,false),(139,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,false),(135,false),(125,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,true),(109,false),(121,true),(94,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,true),(139,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,true),(139,false),(124,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1.result

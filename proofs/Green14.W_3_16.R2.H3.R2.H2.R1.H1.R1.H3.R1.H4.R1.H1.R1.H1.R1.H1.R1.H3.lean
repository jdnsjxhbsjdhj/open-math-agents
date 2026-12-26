import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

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
private theorem closedC1_1 : ClosedState 0 238 (0x80005004400000000000000000000000000, 0x100000c0018000000000000000000000000000) :=
(br 128
(br 107 (k 7 13 0x11b2829d156485b62855eb7079909499aa324ce62a0b0c55a5ecf11d8da464d60661b041e54a4494260b1c2949927d5e589568d91a9199e91058aab212354d474d250545448f2262a2a54c1848c743ca2a67499a844a948d242baa7632bb) (br 123 (k 7 14 0x16e2569b63c4d231275fc6c4d92726c8323f355f91a2ac772fd9f0311a3889fc851b4752b4c53626d1f48d1346d6e29749664799aaec2c9026885dcc4a74cd2b4754513352d459aa634934846a92bb2dcc7515694751223e91adc2dd2ac72f6122c4f22f532db) (br 103 (k 7 24 0x9097ec31625b97e619562629514ab12fd76428b12f4bf4894b4bd8f0b2ea97824516b127ca52acc331cbb478832ecc3239434bca62f8bb2bcd65d5434befeb9ace3bab62ee3e2bcc759848a2cc32acb32ed7f032aea2899525459a93590a125ba1707) (k 8 20 0x10e8f1ad5b2cc9b44c44e4e8fa6e9aa96515334dd359094997b1c90a2663962bb0c199a5ea0a6e9a89aa749aabd86bf0895d90a09643aed220f2a5284bd2b4ab2c43f8a12657ab315659566d129e9f93b1868b478febb4b93f4c5332668f93f4ce628ec2cc4a9335206599771913a22c969b5f817669464894bcfd0911f5d96c67176731fc424894bc6c8527e225768b262a0a6a27eaaa6a6990a756e2c4d112a52aaaa68bf489a309212790955a563192849aa864da322627f1c535464c246a655e1a535464a52141843d2154a811e45289aa94c2892165393552a448c9493c88f1ad1f44ab4348b230a128c8e2bd099cc55547545b49129aa858edb2da9a94314b41525212dd0b4d58f07))))
(br 123
(br 93 (br 132 (k 5 11 0xa1d14a752485a469dab64d99f1349ba19435fcc4b5cac98ad71f1525b87563a8b2d) (br 68 (k 7 15 0xa18549b50327733352969f96311eafa7f4340e6b692d22c7694e90350cdb55025156d22e35d9ad3450e6ac0a47452bab4a8b792bea188dad29d514b19ad2481a46a1a9204a209229d13f5e4abbd26ac29b54592d046385bc4f1248e9244d23bca832d15547e7695a4a6265a207696052d9aa831d) (k 8 18 0x9aac4236a2cd52d485625909d9aa62c112ad10556c2c8ac4ae8db652869d9aa8a4d6428e85395646d94a5304a1982a9a76622dc5147d5893b351622693a68cb44e9a260cc4a196e58c86922d281a4735484526ca4eaa691b43314752dd485893b354851d1954ecc458acb49cc9355152113a60cc51d0634e935494a7c85624697a595a260d27126929a95a5a8e91a1366d09290a3427c9b368b2528ca468e6f24b7425c57d58436ad33555455e6b49083aba7f31113abcb48993653c8441a46a9c3d3a06a9143d2120c9d15d4794a4f9949b1499aa5a8ea55620899f625644b192da4a3de49ad8468d5452c9d9ad2446d343ed1b4ed2354d432cfa1ab8699f94348e1f31b2aa44eb4258aca50ca1aaaa291b21bc8a91532512d125455896355d4b4b53b3517ecac869279))) (br 109 (k 7 17 0x225494240fe538e446934894195a2263aa928e9d084a2444a3d524587dab695aa5362a542136a95288358c4a9365295b435b91f4ac9b5592b15250a0d4ec72865babca4af24e95e09a4aa0d1d54912b12642b53653a3e2c6aa8c2914ae6a848a95e5211e5418eaf453826912538fe428c2831d4af5b93ad1) (br 125 (k 7 21 0x41cd54944883269555253b47d31b2aa45094a4e8a124a89a76d22769250c5c51226ac24ecd5555241c9552693b311064fcb4bc9131d13e87a2d52b703fa0d1d5492e22498aa54963932ab12d4755223b715a53163ab41075727d0f549364eac498a820d331515412ac9b5b8a92663ac125a1349d4b49b548a9275822a49d9ab44bd10b2c2a4cd49ad049ac951d5892512e4ea25495b97acf) (k 8 17 0x16d50c84afcef0deaf212b715a5288b2756e5484596f352272d589a22dd45525095e9820aa8ce8b43e6a8eac4b72f59e50c96c4d8f0b08eac4c785cad23044a6d6e26641a3a9b5fc6c12d4252151d2754c4c4dc6d235ba662a6891d45053b5badb132270b6388592eb131caf67898a44c12651326a96c2c26637895e4244698d98349227095faac1bd52a1a6a56c52d0d3644c9b5255623a6f18c9f26a85a0c41a3a4253e9b11f4caf2a4a12ab5f885ac4c72fd6756c5f8af92d0d9f03))))
(br 133
(br 152 (k 7 16 0x166eb18e7789967899308cf4e8ea950bb554d2109322dcc71fc912ec7211b4188d5daa4a5204ad08d549a3792649a20d2b2456966448de4594649930891284ad264ea256c32a4ad2ec56add3adb15a48a1eaa94595cbc1d4612cd2e8790a458a52b57614f655ed4f122bda66db4e867a75866098e1fc8ea5d4543ddebf) (br 132 (k 6 14 0x5f8ea97b1c5251399a5e93a56ae9435c52b516aa4bd27a69334ad2f53632134611d439a765adb26e99989968c4cb6aa26f2da694d5a5655150f8c95b4fd3b53d374be92eb0bb5fa564ae5ecf) (br 142 (k 7 12 0x297990a996a7ea1a569bd344dd3f50d3b4ae9b710db2dd7a5e552b8da49b8b8963196a4a6e257909a58aa65b6102c95236da5125a4a958969bc979b0d542a4b4a324cef4aae952d588b1605bd554a5963694b51335) (br 140 (k 7 13 0xc72c4998972dca75d84badcb32ed5229296ab45f94ebb63a56db1375ba3e589666194f44d1f5d85698297d34ea419674dd2f87bac4e88b4cec63aafe25cbfb8a8e1665f987354ce1e95bbc6385897f351bcb7294c35d90f4ccc74be56cf) (br 154 (k 8 15 0x1a92259128436c41a06779d66d96e60ac5121628934e242dcbb25db683a067592f63aa44a8991ac3ed12951844a99e9da589bbad03166ef087a56554493acf58877d556750d37244bb4adb613271345911657f6913a2c61ea39822c4a52acd12f522176db40c93bacc754858d3f34982b1182391345892a6d97e0d862bda74a9b4d84a2858d9948907a50f4aba6675cb4b1a57455885d9d654ac47214abb1769594541a5ca92693340c48976959cc3116e892974f4e85f9b769664b4a9e93ac7a5516cb49) (k 7 15 0x1b499254c11d6b14493ac6e242aab72056b6854744de477a06274b16d98ea90a52b456dc49a214912b4ea19e819f66d9cd621d6d6879caae2b1162b893475152b8e37220eb5da5656ac4589824aae27518875ac43ad621c8eb890913ac29588eb712e8b15c4b5aa6af8db2dca9b89cc5acb739953894e89514b4b1232f20675ac513490db294314c8d21764d274b10c55231b89163711d4b8a769361))))))
(br 103
(k 8 17 0x2cc48e4299a56bb30d0913b50c5266a90a5a84ccd76484b704ad05123494328b6551e9284aed33918af26b212fd870705f9af432cc46563335d8954cd2f9589949531225099189d29d2f4844eafd870f0a4afd2f4851da1a5a2c49d30c5fa5e4a962b891a995a5211e44e97e9791b499a8a1a3e6b95e4eb06b11af670f258acea191e8f9af2111f5798f4b14b22d3a558a525576bf8c8ab31cbf35c51d0f4e98eb393c0c48cc38892eef131474a5aeaa2a3a96a252abc896a622752d51e6a95a493226b49265794b51d3c84b512a4933352de9b21eb7589432acbd2de5efb)
(br 143 (k 7 14 0x28a469df215b44fee21aeb73be5a8ea6a504a1cfd335553588a249aa3a92a22694c44d57e96a3a50cef236f298a64634c735cef36e5a224bcb53252c565a2a6a16355495358e9794b57129cb12757d5553590a62a9176b696ea195f50cb7b88b757f225e565c492f34244b6d0316f073ae825e58d62541aa8db41ceb8886da0eb72a65a48c4397ebb2ccba8fe97bae630928ab2a624d5214b606889df19) (br 153 (k 8 14 0x2452b84b6c2f5236da9690bacef41d0f12f104792232125656a2277b6c6dc4d8616652af65593ed7136ef26296a6a88b6d7e3bca92fcab30d1360a741b689a75862558e89096a0f134854b63a1e20e88c8452956bf21f4b6b88cc848cc4cafd2dd659d7f56cb34ad432fc9aa33110a92947f6b97f0344db6bb10326dae0fe27a1e478de55b5d7629d7a2cc6327cab5f84ca32a491988afc4d95659b5ca76d8bf305deb1) (br 88 (k 8 18 0x166d70896bc3d1316350ca96bc1c48d6b277356bc0c3cafc4b9195f8b7466222fe26db06f3f95622d6e9fa1e2932d4fd0f4f92efb0b7b1a26292b71491e49959a4689c9ca94d5d63ad4383896a4221efb9aa86bb2bd19818fb28621c6f2ac92bed5240e32bb09527469225192a57675966b76b84656e559665ec4c50c54a32d725d77036d860accdb2dd0743dde15eef43c8cb6d7f472925264e5245491288a8250ed224fa5a4d1e6a206aba1f478ca5e35cdb149c6b7aaed1e4b65) (br 78 (k 8 22 0xfb1b64fa42c31f66daccaf344c12fc4952d4c55236cbfa49214c4dbb492d43e128c91325c6f212af27d0f2fc44dd65fc66b6484c352d132fc3797edb3efa624a98a5aa924a96a247952487c2519e48579134fa1e47bacbf35c2feb6db2ce89bef7e26a90a6296aa488a5a8925b094676a21287b5c9090e89bac84a2289b6ca5a26fbd5895485132fcdb226fbd0884a1ed744c90ace43a968991eeb17ea3b6ca5a26fbcb8b4c9555153214b5094671a16e8989544eb6eb2fc84a1ed722684b6ca5a26fbc18b4ac325425551365b953214b5414c498c66f212a43a26eb12ad716edb3eede24b695e55558549504759b7114c498c246bc66cabb) (br 93 (br 178 (k 6 12 0x50519445351d66198e4d52543df74b13f4ee12db1ae6dafd130fb40ece445094669616398a829fa369dc25256d925899194d50f41d7f47) (br 183 (k 6 11 0x246891d483a36919866bc8459a1e91d2c59a06db15e8393e9dc4c5a509524849c6be21d2136d6e234792949f68491af65babe4d23a89548a6ad6db242d755d1143e322266b47) (k 8 18 0xfe5bc24591e44a9831914d5552d8485691b092c8f253632a49d4969199f889cfeb61b69f9ff563794b4fd1e4fa1e1b636eb7354251947525535752135d4b76a1ae639f695186a9a46add2c84a22db2867dc4f2e25a9520696c4c84b6f42095adcd5094651d495752d2a0a135d4b496889d6e7e3793f29c974793e87f244aa266de870689036a1c9b54890a12a9468712343ef12d08a2889e55a60846aa54a52479425193a8a4a330929689cb51d4451247488c244a98319308a3aa43cab442571a2a34a528aaaa3a5c65a8923a96a128c9d484a3261c1e34ba90f4fd2d48e9611a792a519908eb48cfb8994322681a227f1bc68952af6d919344c15f891a5a98d7c3cad28491343095344a54491360adc2346dc4912212db44c6bc847210931d0921b8aa4d0b12b8952609036ba1e88c668f79))) (k 6 12 0xc31d6599ae8d9f6304d73ed8663d2c35cef59a54a49528cc849196661895af420d52b731cc384b6cbf))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x2005004400000000000000000000000000, 0x100800c0018000000000000000000000000000) :=
(br 140
(br 103 (k 7 17 0xbd3bc52902ba9124ca5a2f48984a8c2646125489519b447546879cc61895a3aa35e9667920226f1d51a1e7f2668790316e539130f51a2c81a56448b75e94ad30e240453c3d1d1c54a4491a4cd2ac72062ccb195a741669d3c912a59465f898913334a97a1474f4cd62bb) (br 99 (k 8 17 0x2cc8d0a35f0fa989674d182bd262224c19690f97de4b2ada96ab2a285a43cef50d2f318ad28ca922c7d29d7a55d2f9d957330a922ca72cecea4a7e8181b58d26a04acae35109a12aa471184a714d526e21ca255a19644cdd3f47d7647c6f4dd3f4be564bd334de0287c245d52d2153b40956a48ab5366a28c4910e0c8391ea04a528a40a34b88b2a637551502612921ac7f21d02791c55a20489405820f469304251763e9264b9e57ac3) (k 8 17 0xd344d1f4f1d70930c2f42966f032cda665880a5c5b94a5392e42a3b3757c9bd3c2966e53aedb6262a1b6cbd1454cda73f32e8ebf052b4cb76d8d35e8eb54a572f0a75d9462cc752acad2ec53a12bf69a064d5d631a51a8adb4d56f1f1525997a29e562fcb3966959962757ec381aa62dcc305392f4f30e6ab354c61c0dd70f02649d98a6a9da670f598bc94e99c3cb3966ad2664dd471d13b475f826546a711b53932a9304ab132a3afd7a48c48d6698d3c4bd52429824e946a75b8a39354cd511029acc61e2cd5a95a74bd1454c5338788729d31958612245956a8c22d03a394626479266a3878a795b0586ef)))
(br 136
(br 132 (k 6 12 0x895e425656599b65ed444acdb2f6a36d5842edb76517a51e926d8cf0e30f958b336cbd8fa268da475d0639b671a8d644ad1363a3e8d949599b755) (br 68 (k 7 12 0x1d4badc459cb136e5693cd55d5544ae6aaac7449cd330ccb9592f28e95c9d8e49db64ad1b77d2449e92b4acab6aba31cdbaa8c72c49536d4b46d279a82acd5558ee24679868e86194f2f4747dc7d8e47c61bbdb779) (k 8 14 0x5e4952c4ae8b19faae4ae673d554a3a56469065284acf565295222b44ea44b22569717e9128cbb12ba7aba3e8eb998b77d9642fd225192b4b8bf2dd762958893d1c77cacbb608592b42eaaeb0a7da7a667d892b11cd2436cbf5c49d13443a7655ac493d966a28e99cbc3bcc74f67f2b1df1b256aac9e92214609435d1b1646ba42a54aedc495d24c6a7ab8c76b26928ea192f9da3699ada23e91af55325ec73be7a14f97a3751aa89eaf4591b4956163a1867dd554718e77a9e99cad231df1b1163eaab27a496d06b3bc37879773d474979073be5693d27322568da4f49c495d0e246a5495d255515a1149550af351199408da4ab5a67c76b279)))
(br 132
(br 164 (k 7 15 0x28a51564d35dbdc699224e97681966cf0a9274bf2f5222fc911d68e34ccb10239161d2b9a40944b2aabd16b497ee4348cb97b73958082a491c6d355b275c49b8c79fabea78a1b1e5e538a2ae32f3dd5967a4f2b0d19b8cb40cdb93893a06cb2cc59b4c93b6d7f1b) (br 150 (k 7 16 0x639a33757d2f2fc2258d1345692275639a2f70d11d69d1d58db885698254dc6f251772d6a6216e26dc7425e47527712274819d6b31f0bb7b99f23302b6ac2d088193aad244639b675c4c9c7b99e1d593ac83ad655dbfa6233f1218489baa872b) (k 8 17 0x10f2b52b404389a35168443cbb51c3d28e48a76ce05b932bd87cbd1f49e7e46ea615150e1f2f21f1b48ebb652a654d7b890d14e97a48c4fd5152e1ea795153e5691cbc2fd4b87c6d61ae90b7d11f31cf749db610f2a4bbb3d45a2404404a9a8d9595ae82b589685035195dd4675022a7121b71b584a9e252b4ea025ad1bb2d545e9432061d68f639b72f4fe3e312acc7d034fe6e2cadb27e6dcbd5398a660ad4058e9f9b72f4ecbf12f63a02c4ab25fa7f373dd33898bd202254bd2a6a218301c6dc443ca8bdccfb8e843dccf23f2fb8e4480aa2a1da480cc43060254991a8d6443cf729ccfa8e265619f7916e8799f652f2b09848991d147b889b1cbd36d0397aa626eb733d0f918f751493a8ac734443d2f3dcdb918bf34cdb8dd74aad4e634d)))
(br 142
(br 84 (br 68 (k 6 14 0xd115746d5552d2d9aa7b711023ec9eb46e3990457da6668b2b8113ba8a5a19db5a37516a5816157d5566aa6e2499a4696a9a5d495094859ede4c4b4229cfbb88951556369) (k 8 18 0x4cd564cd64acb72d4e04cc93352eb34d333715a45b97a2dcd12cdde1bcf729cfb639314ee1e27e96d653b4c63e2b2b4a9b3347caacec9fcc44b7923e9f9de87834d4f1f2dd0f1a2ef49ce63448b3ec1c9cf7a3bc779a66da9c5d94f3322f4e344bb188b7304d33ecbba79962f2a717a60ccc98a4e9da9e9aa56fb22def511333ef1a2ab7a4caeab8877cccfb34468dc49920732c09555f49fdd662266b8ea4ba88a81346a266468a6761dc9516846596e5ea04990b732cc742951c6dc6f23eca70e48b024636662869e53df66929e7ddc47b9de99b486916e4c9944d18e6596e559328514e55accf42ec97878aab2c65964ab304bb7b9de14a874ed6eb1)) (br 68 (k 6 11 0x5c412a6d1566a3be5a7269a20677ced271df2d1a27dad68dcd6a25456d0ab3553603891022290acc8da6893b4f6e379382b884c9146daa9711142c9f6959e8609544caaa6d9a9711169b69) (br 60 (k 7 12 0x13d4ed2d2c427abd408a233d6268d45010a12c8ad2c4c14099e2b4da1d52a5ad2d2546d9a89568d643ab42a8a6a4b6f3890ef1c97a389599e8c22b4ea58875c485fa8e7b9a6391024a9a359bc8cf30e0299) (k 8 18 0x27a304d13aa02a116b9e8ea952b460ac4c893d4d6c2c09910e4711de6890a75182b110b3dac8cf51d3749d1f8085d5bd564714d7333d40662585315c53534a42aea96d67520c14aae224d7a9acf4750655e92a9aac6d22b296e353524f01c493f17e8f9ef032cc25cb8a457e5e986ef12d518bd48b46f29931aba8bfdad4f3ed3db88a12ec95295a29a8751665baf45ed34958bd9ea629a850aeab0a62f732f46a72aa98e545eb0a4f66b331470e4db2dd7a3693b4f6e2c2d3c284859e89a3a8bb30562fbb485e8eb690b1306d2a7654ac9623aa5afb26ac290333347524f4c12943a94a4aac49ee344a94a2ec3d3056359cc9011d4d13ef124f461182509d501122b12953269))))
(br 128
(k 8 18 0x23e49ec3351b79520e6999e6da6b71067dec5d31659e44cb95a264cd07918638bf31e0687aa31f4cc87985a8a672b0bb6796f239ad64892a21a66593a9993951254b136e5636e463490f52d51ace244fd0f95a6689a4e17b2ccaeb3690b36796e4d4599a65fb2b33206658fb4f938b31f54341e561ad27165072ce37492ca18699cad132aea1a5f1fac8b349d5da4d157918233cc3166cb11b5fa8adb4c819e87cad3747ebb593481973f43e36939a6d20a6b6e6e97c6d273069331)
(br 152
(br 164 (k 6 11 0x1cc6c1c9f699c9c2ecad4892b609a23bd529d2faaaa6a15aaaa6727b29344e9d45d91bb1a8f7909540893944815498351) (br 84 (k 8 18 0x5d54524ebaa8b8972487da5592eaaeac29aa9aaa8aea9c93dac8fa5e87bed33d4896e557d4d4aaa6aa6e64120f72a88b7d72565535023dcc14c95d4b6b221f274ad59b4cf4acad21223dcef95a1eaae64beab3699e8e4be8a74cf52d69329a8a2df499b49694b591ac93334493a1ea2e248dda559b2969267a9564acb5365da9754bd592ea4cf5296ab33dd09347797d52d5d4b4c1d152f8f9632ee3631c7bcfc63bbe1f791a299881655599e87120c4a43c5d98240bdcef1e8229c45128438a548d0e4be88aaea055a195114d136e24a1144289c42297aaea06ab5123e2ce1e7793b2ad6e9d) (br 52 (k 7 12 0x2ea9d1d42ed616665a256a397695257354e8ef36cc71b431ebad28da96a54d13a91f48d33b2d641223aa66ca4d5755653b89165275223aa1e4d49aabb656d46d9a275306bba76b5b72ccaeabecf636274b5ab29acf65769) (k 8 21 0x18aaaa1dd49529b3d4d49a895b526a4d27a4ae6a1c6ea9d2aaa69d44b5326952d25a35235351c4c19a63be56594e89aa779215a4ad7d4cd2d2c8da68a6a9d269334b74227e994cd5d4b67a574c72ea97c7d234cecaa8d64510d14d52b2ccdb4e90a469a54b542569954f5356d5592b29aa56599b69d2b2b084ed64276b33d68a9a752ba9695a9ab22a690f6952d4acadacee487a67654ca8a3911f48d33b2a7aa8924d2b7abaa8a2047d0a3351c46d244ad4e868a75653ae24688bd2b45f9ef470b35667e30ddf0f4cde417a9143c7508b2cceb30ccb3de1e1de6da7565aac6c5d53a9ecad3369))))
(br 158 (k 8 21 0xb1489b625e8db92dca9c9925efb1b65bb456b5491b23e8daa4689f65928e3a8652a4ab1d52299bcdc4548a9bcd8448d761a48757e8e58a4e3ecb33be562cd2bb8d24418c12c4a95d9575fd0748e8e2ae63c7d474dc67abe8fc1c83dfd933dcef95d64ccaaabe88daa4a8a0687943ccc7c54caee22a4879772349ec23bc35a86aa966508a16084a2847a2cd3a690e41e92468a6661964a90d1234bd488c387a64a6899679df2b21ea38ab8b30f2453a1eb7b27b4883a5e77cac26606a8c7c87a5723ac8b39671b49c59cae9335) (br 162 (k 7 13 0x2a551151c484cc7ef37153428e5dde5524a962a8d64b18cf4fcef95a4f493120bb58cad1f1356523ec4962b2aa6e26a4d49a95f48aa9a88d4e15916744ce56b115bb1d96b22a259cad27a484c9863bd6250f42a8caed335) (br 164 (k 7 13 0x2fcef2062669d5895541ea32b15195cbc53c59a389d346aa95c9c32d2246d3358d7695c8c5f8a950e0e3453329cf767e5e305de599074fc60966ef3dc59b3e4613a3a912a89635516461a67430b130d9e36cc331e7efb2ce5612295bee4f2d) (br 150 (k 8 15 0x24f896a4a6de491977351d62267e97a96a6a6a2aa40cef4ea241229540d12b1637124bd071225dc4c399131f1a27d9472b4914c966f244d1f10332cef6895312c9167cde4adf645a258d1de7b8dac68fe9d1965b976b154dc44a902c889a152a765495a3f5d14b36e3e93becc3c49b50ef9595a5daa7321a2a93c94d152225438fdc6f3510b331ca9aa861a744c9d4b1568f741d763dc589967ba6ecf19f5f16263cfc61aaaef9590744c7b9df2b918639b67521d832accf48c5897654a9c5fa645db463f59) (k 8 17 0xd4c8ca3c9c265471530f93e2421f998f97f28c4cad661e663621ebdac799099ccd5e5643c47d0f3bd126acd229c995acd154c6cabac61ef0fae8b181caf13711b641955958b5cae1ea68c35ae36939071626dc7cb5c6d2712b46eba3ec8a0a55d2acde45a666257168ea45392b4fd2f7d9a299f2446ee225445d4ee552163551f645a6668aa4f247d5515547e1e32e565daa45355279ccd4429ea1a771f87aaa1a2cf4ed76998cf66d4d58c4c99ea6c3e463dcaeac70f4cc40d0f4cebab11634cd3a4d196638c8b32cf19fa519f854ed4d3c853722ccb4a33d4dc29e47241d896a5a5675851b4935195d645d94b839ee51d5b1a7071225dcdd7e17e5596244a45de089265ee9bb3c6198263aa2ef958b72fcb33bcc33ac62eba99987432a23deae3dd67564b1a1a9b2b5861e5542feab470cb40e6e7dc3c67cae4f69)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 0 238 (0x5004400000000000000000000000000, 0x100820c0018000000000000000000000000000) :=
(br 136
(br 103 (k 8 17 0x48457935266a0d0d772b045c857695c8c90a565eb2c4858e5eb0c49463ccd2b59912575231673324725425761625395f2b14e92c844f94e499165d95eb326653a549ca3253a12bd65890a74690af2ed3e4598e71214890e2bd143318e2a161c3c2dd355da4615d425672b48e1f1f081244a590848a958e26c812dc4f4f29aad2a15eb4c579766192130c4d54657ace1ed71695248122e6a254a527c4593e27483a2c9f4dac4a70b15daacc39589b2dc9e93ad35980fa9f2cda638a6a795a46996e594257a166b734d3f286599a72b4d44accc5ba569ac752563bec1e53952d46488fe505392f64e9f8b32fca0af5a625451a469fac46994ea7af6560854854a559172b256a5a8c27c6722e569d18e398fe51af452d472341d86ef) (br 143 (br 140 (k 5 9 0xeb2eb3913f75a1f331df652569ba67592669c9f4998fb3516526b39565d74f) (br 132 (k 7 12 0x17518d615b695ce53f044b53396da7ea9d946ba8e9594317a6db4c36d3f4497ab79cd743893a60a72bcd64c28db9cd542048923487a958e0e2a5a544ab1e56112951e4812fdb6205a959887de5a95ed4416f5d112c163aa2599b725) (k 8 20 0x12143c469a7330e2589827d16e5d962fb1432347199b22544fa545f61d66f1f52527a555b475a0f513ec41e667d96592b4c92a428d24aefbc921495755b492d75650fb1f52150b2359cc9e45093d59439246571345d9ac752f277ac4f2d49243ed23496f29ae24a71339ea42690ef5e830b1abd5953d2549d2c8699b6bd2bc3fb1c4d5f649adc5b97aa716e9d508bd6a4a516ea124829d8e5ba84d22f4554d45d2149d21e6b9f6779644e92a0905bb1d3f2f4ef3a93a3e8642913a779a582226759ae87ccc5f98e878fa6bd3c5dbecf33912a3bd6e255355d8db12a9abeca76389ab4cd72545394a55b1caaab4468fe69a6abb1b69f85290efb639deb79c9255053530a9ace75224aa7a8214643adcab7d94ec70d763a5446cfb5b8912551363962db1ae5b95a588a763bbef289))) (br 93 (k 7 13 0xfb12a489629e8954ccb37589591e957db5c9fa9e4f8a5a7b2b495337d9b636e26c713746cc7232d76dafc95a4229d7a2c56613b48d2b2b4849da46b312a99a7ac76b92547499cadf70f041962aca97511af5b4cc4ea933d9588997e9f31e4a4ae46116639a579524bc9e5334f64307) (br 88 (k 8 19 0x2bca708b504a775adc5baccbf0b783b2c27c952ccb7759ded716efb4645e82089a751545d194952945f9ae659d6839f67914a4a8bf3c8a42bcf239a4855b4ab235cfb2acdb32d122925ed3c7d5e475a9d258cd4413b076598259859b05ae35db65fccc3ecefae891bab1a2dd352c8592a3751222c9558d148723ac4f9ded73ec599ae5f9df993c8b72fcd212387a5699d758d546b241d0f2dca4b5255b05133d) (k 8 15 0x910bf928b3619f6791a47799627ca35b84abbccb87a2422cc357dde879f73913948d86a090f5453945d6432cc38391341d8e35d7e0ead73ee1e17f0743d3a34cc336cc744ccc779192269646523ac8ef31e5e2cd2a292694e6425f91b43c8398c7daac569825f9d4bd9994b2557556463cbcbf20e3ed56464ea43ebf33b290f17a954bd212fc5fa1e5ecceb628eec852ccb12d4af2ac8eb5d6328110e4a89536ca3304c399a2417b3999ad2aca86a20ea95234852442f54260ce55912210b491d55d20535609422dcefac9a427502188c131cfb4aa6a18e95a4a267aa7)))))
(br 142
(br 128 (k 8 17 0x894bc1c686304a169a6a5842bd0a48d0535136388bf69a6b591ae5fa3e93e244d9a7794c82a9434feea4cd0a2648136d644d9a7793c8459a299d64d223e93e251219e8926669b49712569f94399d656113353cdadeb4b3518f4d8cc0c4fd7e63a568f8691e489465b6658c74bd1f81c4c4585bda49592bb4a9d950d349ed3330ab29da65ba4e9ad3c53ed253cfa53e24d2a0af25a4b4a9d9529a9ad3c2dd2a58d0533449335e4893c93f0bf2b5a70326c67cac1b682c0c9c36cd532f7) (br 137 (k 8 16 0x40aa479225414645867a90aaaa0ef477a067d9b65fd6c250fa929f78d6952d1033bd8e588c73be1e51d372c57f3305496e8cd1c9ecfd8e5793f4dd7e59d33187033ae1ebb0bca76fb1f499aaa4a4fd4b2667a64496a7f790fb3f89234932752669fcf40e6f23aa7abb16e77ac6b2265890b7bc93289a08db2dc5e98e5b912ef0b751c5ba7f4f52d593fb4e731f0bf9da462f4af304bbaf895a4aab4ec929f6bb3044f5897daf699a4ac754852a1c6f0993aabe3f9762fcbbbca7c3ab42bca7a95aac95c8da627ca32ac28469564a955b1c5eabcb103910c4d1fcb1bcb16aaafdde4e49ea728b4fc611129cd04549399fc945dd472735363bed6ef7) (br 125 (k 8 19 0x5b8e214ec735d523f967530c35d85dadd9ed12d2448a9a88f2c4a7212f2567a26962a912454964792d289624994e77a1eeb11545c53b54a725ed474a171585529cd445a55289264db350cb09b60b5d6235cc321c972ac9f5d82a57659a7cd336e3e4d46d9567f1d4a395661aed8e28cab156a384faa6762e2c1abea9304ab8fa56c71a64f9465589b63af4b1093a3d56438a92b4b197b2c1529caae3ea9a8e91aedee4bc9cab24ccd42c57663986599fc710695e8791a49959976d367c0c979866893526b0f4bc9aac56e938b130cbb4ad036b85492e45adcccac4d72be9caec659770316ebd4adef1b) (br 140 (k 7 13 0xbb67ccc2659ec332cef23eeb0ef45a8e308fa4ca4a2870f2b2ef4fc305ae7797e96ac48999861a8e36d5999b5d5b27caf12a34952c721ebf5d8599b5714d4494999aac45898e890a226962348e24caf4a51232f5594d69e4b66695678db2b29a8699cccc610bd256a2baae29ca6a7d1629ca5a9aa663f03) (br 129 (br 88 (k 7 14 0x4f5515869f696a4645610a69f5908921e6b9dea9a7de4610f244af27d242a8860e36b24b4d237ad29a6d244860e35a54b48b54cccb88b892b759e8a928695dd6b29ab4a2a65a991755e52d4497515a394d533411355c4a9b4af25a551d28a92071b25) (br 123 (k 8 16 0xbf32c6597a5f91f4ad3f24e63b6c6995e609972f33cde2f4bf12b55a7e31db631cc132e5e679bc8a18edb57d3b4bccf29d3c4e4896669ebc9841134f9c94fbc9f41d69e8f8c25ac5a539b5dd5bd2167a448cb35ccf236bf56d1fbca641369daa4a52b58e558a96b8db1ec4ca56ab658c72959e4eccf2ad7e13651b5cab2fd833303290b3d4c8bb32c99305122466dc7d619cd043e832aa47a128a95e5392a8ad2a244af2a9368b8b42c6ce57908b54d474b25) (k 8 15 0x13963a8e4bbbcdb4bd3f43c6094a5998656b5c4fafc2647917a392a6f25e4b8adb39604688ab595067a0d149526439e44997aa9a88b3304791a460a64c22b26096449266929a2791a4993ac7c2a53929469504ab07d55982494d154c7d8e619968915212a891c44d8e2ad30492916a96b9592a4d7578a926a54c7c544fe3453354d1c9b63891b5c9f2764faeac732cc3878795a5591a57ebb2b21b53210abace47917142a6a995667a2553d294509224a94b3962434da7421a45f9469909938adb3d132528e71a0a3c68799ea64852949a31a30d335074292ce4d0da4c21de9134c85254a5312b8a84244a51c8a2c49e5691424a8956894b592f657897245de2bcbf69a66f2272565429ab32429594d4933452a56579529e6a229452b0ccb0951c53552aed12cf))) (k 7 16 0x1232469da6661aceb323e29ea9564999e92b35186c714e61c841169da8c91919274fd7111335485961a48927f33495760e2a12f49aa6586cf05baa49aaf4c759d216593b5d8d791bdc9d85bb073d4cd234ee361ae458ff334ed86ef0c310e4aa9c89a3892aeea230c2a6c1a8e4fa1c2d2f552aca7244a9e7a0895667a9ba9c995885d9a259d1c779af234ee3eeb))))))
(br 145
(br 135
(br 132 (k 6 14 0xb6aea8d0f71fd7659986659af432dd2717a9fa57452f2b0b129cd3432cc33accf6896695c94575a295a4f31) (br 144 (k 6 16 0x11a77df433ceb35d5b3de8650cf74688b30cd15b9de2c68a2066bc04f79ad647ba6b892066b9de1a2bb7b9d6690efae95dacb0aa2a6a9ece429cd17b8d14d67aa9) (k 8 16 0x1951339909954de58907bd7d8333d13b2ce49e9ee2876519e779d71f20e8fccc274a52f4b15dbdcc8b9241d2faecf6b250d852c53d2b3616a7022b2d71af331766bbdd5209dacb3c534cfac932f7c49122ce7bc7c276a6aecc12f5ef2b496733524eaeaf633c9ec7e6a286cf9594327a8fcd5ae2f4d10ff1f24c5bbad4716649ccc4f54ea3b0dde2eccf1768f9ae67933354acef7bcc499a9e2753f58cf7ae961e486b99f593dd911867b9e7321432c6bacf2f4aea65a9c08589ee99c491224ecb1272dd4648976cf0bd57ca75d99ef727e4ccc381b5e7205dd6561aeb72e4b629ccd69a58499a7ec08aa42943aed64892ba99acaa6ce67a332c49ef354ae6301)))
(br 131 (br 144 (k 7 15 0x13d58545099a570a56942689022ed6219622d7658b3c7557cbd3c8b129c5894ebb24d641a222916bb679ee58e245b8c329cd15d85e99f010bb2f6ba75699a42ecbd65522409a23445d9868f1f54335cd22c4912c85d962cf57c58af47b963893cd2434556ca8d1af8cb34d7aa9) (k 8 18 0x6658928e4cd57b38fa2a4b76b8a92ddf7490cab1349548ad77de4a2aaf410b155abe3df12a693d4cc459f630aeccf304c3818a6d25411455bd65a24ccf733dde152af9a677d64a19dea2ab34195cb46996e658b39a6515eebb33ccb30e065e5a15f5915655307930491206f2574ea244c1206cb490c2268eb415e8bb3ed032ac93b3cc332da22b34b4ed43515251aea1d254195c243ca92449825485fd334e9629ed65990b3dfd3dacb53811624ee247baca47a7aa1d245fcb341292895d8cb13d23d43a499b2f682bb48858982aca82591a46192a991228916e811824c9129f1765baa5ae06d4ed653d145c4a92acd06573515d4889193aae998b1297890e458924591a47906ba3f03aba9654e675914bb394130daea1d266a40d5319e6b865a44c15ed24a0caca1b44a49a34d848bd4ac30ece6bd2499d667b01)) (br 128 (k 8 14 0x6b4bccb20d432cca1af64bcaf5b8998cb5c2bc4d55edb8f851a42cb938cb47d3f4bc5d90a6993551d5c69a33472ae264b32f4b165909ad91e0facba7c9d9e13a67d8d4855e51b2c4eacc3ea829988a30a12bb24e9e8a19ab044d49b5196660976c36bc0c27a9aa42af2869aa8d7a29a47e72a4cd55f26e98a569b10647d0d7613e50af4ab1495ea4298ab4a7266bca628486d81b05a626a848e293c0d1b20690aedae08f51af4a52ecab26a698b16b91f0350c9caf268c859e4251b14655a3767136a0d6c9ca6a98c7d6ef70d15baa69ea7e95a4227e9ebdd211832b2ccaf49c52e7f1f699866592f0d350e725bc7db713) (br 137 (k 6 11 0x16e9ba4f3d15e6897a272b72f53f699f60febd2c5d6495df1f05bce46dc952d3eceb8faecb6abe495215492123e8625ad14f4a94fc54c94a0c856e28abd16ea0c852b698b734cb12f5def7) (br 140 (k 7 13 0x13f8f96eeb33c51c51a422b2c158926d749e66133938eeaba7f3915f4728f2b162528a348586a395ed76792b24347157998b14868ed7266b7cfc59a7caf4dd76595335aca28db52da361d6b4cecb394d63f03) (br 129 (k 8 16 0x505355e9626896628eaf5d8b37d884af4d16dc7d271471d582448b6a6a9d3054761860cd52548490d1d6253c9fcf4abde49aa136507557a9eaba775b2be54d1d76159afaee3ed7137345274f4af0c36baee939a6b351d3a4497a2f63e266a3b052158bbc4e55f1c4a4aa450cd5096b9561094d8e29ea5a90d7d6d21290aa46b91e56525cea3f355d8a123e238d64d91ebb2b47f698db273354f5215e84d95257aecdb68bdc4e91215f094f5212b659947a79f67f156be0b1afb5cc638859d1c571dc90a4b573dda6146b3a8eb31ae244a390ac4bd77959485494e5634ac2eeb2c4a4259672a4912d72c62b2d75d97a57bde6a1de5895f4928f4f16657b5e4ecf) (k 7 19 0x1a25ebdca7a7ed716e256d75d99e26ebd50d5329d2b2861ec47a7f43488912495f34d43a288f26d4351aec4e6867d94e95976db1523d94695976d7127295a21769b23d2b3ed7acf14636ec18ff49495f62b686b77b853d1d338d85da66d74bdd7090bb3ecab68a569f95e5985149150ca95d9412a57af76d8bb4acbd6999e6b8a1952bb4fcd334498a8253af5d71f3bd21)))))))
(br 151
(br 140 (k 6 11 0x11f4cc526ca90a72a6c0433d960bd2649d61b3e568dc3c31e3e87bac4fd1b80a667593a879a71312d99a9aef) (br 137 (k 7 14 0x4ce64692a454ac52d0892344b52b2f562a99e854d15571f72d1a4998f84ccf4b1ccdc4cc9714ccad58e5b4123e49ac6aa95a30ebc9a6afd5563999635923e93ce4272db17a63bacfb2065157a36ca93050344b4e3f09061d04bf81927639434cc63a87456d94356489aa8a0c2559a68db16ec6a8b592267a49e7301) (br 135 (k 8 16 0x418ee83b3d37051d2d9e9dafc4194615a5ebdcb1a193f998c74849097a24aa929d8ef724a908d79ac1d2681893ccc4ce4a9ca424cd794f52b80c0d3b4f86327c50d3292a12af29c4254653af4b167909213434ed6ecb2429caf25b9ae5fc6c28c50d5251a733554d6e4d53d4c57a0a91cd2765ab335589822c59e1595ba73354adaefb13d4944ad9e6bacf310c798a4b7b4851a40cfb46cfe31d2b2f521a196128699a56a892b9e9f7592246ba367d90195ce66a5bb0cac947564bd1f49948562eb) (br 128 (k 7 15 0x1434cd3b0d6a59969b9334d91a565494ce865666b034ac272c7344b12ddb626a4ca8aa0d648914bafa6a46ce4a8a877981c7c18653a6695d654990c1c2dcd12f5b6998639fc8d50e0640d3383c2429ea1c0d33849ae197494260f2717e93a3e139544febf29284a72b76d95f545272c4c1112b77b85bb6daf1b) (br 132 (k 8 17 0xfb0ad81a7e6d90332cad2aca56395e688a3b4cd72bd8232cad27cfb5bbdc4cdeea38db7da9c2fccb546067db3c638b7344bd6d82a49297f4355b1ccf34d4b156549395e9a227d435fb6e0618e679a6a5c0d3b838db28e48a62bd2b4c17d84f9b6558ea2a526c715a5967298a82bd75c7c7b99e3dccfa28cfa886397a60d0469aa3390a95e91263982a1d163f2b1494e49fadcaf27256b2cc135dee41cd767c9c6b9398fa671b) (k 8 17 0x998a9a8cd41de993ec692a6e2ac9510c750963a8d666a256aca8f352268234cef1825457a5fcd67303056b1cb154854dc6f2a086392371504791714f95aa3a566b9a349292bc853d2579288b7408d7b08d218e488fef71f6a7b884eb2cef2dd62a90d75c7322a475bbef2a0a660f2526a35d5512d546aa6bcd69204f4bebe94335aab1a92ac66b95b994cc9d3113e6390233d2a509a2588eb0d331caf67b0d353c8619d495a74b1348593449d0c332d9e7b9e4679238d266a192e75ac6923dd1f29c9d2c552554aaaeb9528e6184eaf2d1678bf33d620bf4e94a5ed566624d643a93a589a4aeaea346b2b888f9429d9ace44e4ad99a8e2b5ee33cbf58d249993a929a2a981c845b8b76ba4ea48d7526624caf22dcc134c54a9261cd4d1968d14acc39c91f3bcf74d539486071b))))))
(br 154
(br 128
(k 8 20 0x2dd3b266959a749164691e44e93bc4a6481a660cb2cd870331c2ecb12f6ba0f2a12958653b121424ad76725753268b62d1b3c27c9333d76f795c3c95cc49d86394ebd2dcaf2c5b6162db4ee5657d394ed7649d3327739265565042f4996d97f3919e6d8aeaaa7d4ccaea6542575335075229e999e6a3591121826d0be9d4ce260631c67aa6a198ebb35d3315d67c0e1e40d59153235c9ac9a4792660f1f21e43c3541c77236e2b0b0a36cc357c68b3d3b3c83eac4811c4d10f2c2a842aac236af4520f26891b9d6147261581248812d669aae9d3448d2ba22a8487a54b243d27515b92076121f8530ba19c89d1b4acce73240d1f43d072bb395c713210a7599969990f51d5710f6b8cfc595628b2152e874f27643e9e55d4d9ba8ec314b485ae4fd7e6395733818c76d90f51ca7b3cd359cdb95843e9e99c0e3f19)
(br 140 (k 7 15 0x9d98e4cc972bd962be561af334957659489264bd61b3c61bbceb0b5d2e1e4965643e869f8b0a86d74ad3913b30daf0f0db6b9133f1aeef0cf4ec9f6b9829fd5c60a5ac7998ef4fd3750eb62745d9964cdaeb118199d2cdb24343a38b14b4c9957bea1f4f2ae9ccce3f03) (br 135 (br 172 (k 7 15 0xb10ccac6cf4eccc2a69d5d9f6f714240c952d6abe75450bd3dcb1aea674d19ea6b3616391666be9ded5853c9534ed53511575fd43aecf440d83838bb3eea63acfb9d933267034ec1e4599996268aec294b15d98efb6789caa2fb50d6f1f1d64f55195cc48f8a79a33b54def21) (br 156 (k 7 13 0x4ad2747c95a368f8a8cad9e18667a763917a999991f23667a3f51c8a8cb89322a32b47d1b51ece9523646e3ea8afc13a36d956992a374b23e9284959e9daee569991b2dd9619ebb2ddf6f70cf554f747d3b21) (br 180 (k 7 18 0x10e579666597f4757c6b90f3b1ee4dc41d1d532cd4d57cbd7d93753ad629da2b730c5fa962beb711a4cb0e7a22449a8865addee29cb7206b11a259a659f252a21873d5463731356cc827532c3162aececcf9e8c333e662742eda24c9f73b1765199663932cf7b85d983712c439276a9a8cac1d6b74ee7aa39479984f532cb2cd9f2709d9e94e588b5a4abb276cb7b99f21) (k 8 15 0xcf939ef614c47b850dc5315856ea98819667b99663d1c6b98f3b0b15d96728d216598e9f2a63467647d2549d311ef617d93d28cb12ed2175adf523ed6b23659a0699d1c68a673be48b754d3b58521dcaa450dee8f8d1166819ee63a1cbd5368e1627bd45212f54da98f73ec2cd3ad19d8b1285610f7b2cc5338930a40c4f56e9dc6d2b28f25b89655c74224ab12baa2dc7222be93a3eb754f3228eafea54d13d47d6e40e8f71c094730db914595a4e8fb3ca5ced4d2a267a8e51ece4ec32e374733dee51cef30d2ba5dc71230d3289)))) (br 131 (br 172 (k 5 10 0x56cf709d6797b331f6759a63ae562ce4cea2ab2a22496268b3cb72667ba7f3b5d8bb3adaf1f) (k 8 21 0x2c6d2a88d23c93354552a4aecabb12a5a921a499544c72a666186a0a667ed713babaa24ee7f71151c4899aa675d4693470f72c4aaa867dafe83163712a62fe76912ee578f65596e9d986bb2e6a9a6681986d7b484ed763ddaf69dc8d7186bb6073251d712769135c44aef121766ba76a96e5992e2aaa8e9dda479a89b11b5990bb4e8fb58a66556a29ee044f5515f9df3ba4c6c52cf7266b1b4951c49572c6e2a0a929d98b28f7754cef57cc38dcac4cea2274b757cc3546932d044962cf17e7ba7c4ecf6aa2a2ab57d3b33c67e243eed2c4d05499585f9ee9f2acb733daf2713d548a2ac4abd9db5594bfc484ed8e157035d96e69bdc69aaf6711b3d15f7ba7a67e644ed76579a6679e4bfa8834ece2ddee5fe26831f13a2dd629385ed749994e5515e5ba74d48b2b154b32162a91271251cf321)) (k 8 19 0x59d7693a675f16e3fbdc18951a62bb5b9329c8a9aec994e5ef1f35d3f1391df6b4589bab6f713b3d4c8ab17edb4ee4a1775f2f4d77d9861b62fa74d750d254ac5551b4f563d4b2244dc4a14b42fa4a49683891626099f511e4678bb2f5b63eca8aeeab17adb7b8c8c95515fce41ee6d9625997afb1b69ec9533a8aa49e82ecaf679569d4f4be2c539275422c6bf9e4d48bd5098339a8d663f0323e9d8d2b0942294bb2bca19c87d494c33c93332d520d2d4ac3591e492aa5621a1615554e89d31d225e94a50ce4c24953330c92a66a7aa4796667b21)))))
(k 8 17 0x63869aeca9306b72f5ef1f4b42a4ab2f4b38fcad272fd1b0bf8f833a7e8dc7d6e2823a9099ca7b1f484934b58e9b8d34b5df132369384fd76c72dd373bcb189c649ea660a35d9524c97e58c65251765fc6dae2fe4e23296a4292aed276381851e4fc85270b1a797b1b7bc0c2dcb18fa5650cbd8488ca6ebf16e9f8be5fb5d1f16e8fbde364fd0917f1b24299a12f78188fafc9ba3eb789c0418e9597af71524e9a25997b1f24e12899aefb))))))
private theorem closedC1 : ClosedState 0 238 (0x5004400000000000000000000000000, 0x100000c0018000000000000000000000000000) :=
  (br 139 closedC1_1 (br 133 closedC1_2 closedC1_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x10001004080400000000000000000000000, 0x1c4009400110000000000000000000000) :=
(br 132
(br 76 (k 8 16 0x5d476a52b52955d39423a39695518a83ca16ea32846d2b9ea2aef545272dd6a544ed529155353741dcb611223e89a0e8ca5a94ab69cba90614743da884517c3526f4a534ed4b51d529514754d11fa8c55ca1b56aa116b5be7a4f51d4b752d6b224f702252a32bc9134f0a2ba47a3ec2d444bd85a8a3a47e35294dd4d41dca2687dd45a50e4a8a5e858ff3d13747ea2aea0ea0e762a590a32be7aa89ca2694ae9) (br 60 (k 8 15 0x398c2a30fe639964ba841fced50a44af1334f96e36d0343c4b5595991e8711e53b0c5463a2177996a52769f54606f5194e7d21cb74b8d32dd5e850c321c8b5093e428a12dd2e538778e69ea46832dd1f41cdb5195e1f6ef2923ac2ca4c9c5548c54c48e92dd4da894d3a85be14aede59194883d35da284614e5518e87d8fba7ab7796456196a943289a3a4b71caf2b69373bd07a69799cb6a21f374e52b47e3a12b859b683d262a64652e5) (br 64 (k 7 15 0xfa39922a326c63a9ca109b95a8e2cd2285047a6ca12cca35d8ce9daa3488a347e56a3c5430e92ac87317e39c2c7b21677b0c919e88596f3d94949a083a923496a579286ea27a48c2c7b30d41a69dab511fa8a822869a9494d769d226e7da16ada9f794ada996a9442d1b45e6e95a3eaca0eae8596a68274ada2173741e9ae5) (br 116 (k 4 8 0xa6a3ae511d1d5ca7d1b45d30ca5) (br 48 (k 6 10 0x26c8719c36d0a2e8f6af32c505493b62a1bc6315d0a18a7d3aa8cbb18aa516e1eccb2dcbba58a54551d16183a6ea7cb45d978255352d47485a3b1511496b15465acbb395b6a1) (br 44 (k 6 14 0x7514657985129da1f6ef49ca4a5aa0a7b0b14657a162a4546a143152a851d242176d1bb0ad68a331a7f2d3b451cf58a4754d72a4465) (k 8 21 0x13d13d22b12291056a1ea1c9b1518a8ea5287f5a9f432c8f43829528cb36cfa5516a6998e51936528fa5d12e2e89b4750f20d463a96a729b62d4fa6d0fa478ee0fb3910536578411f5420de490ba378e4255243d1d41c8ea290ea412c207375bc9f50a4f4751042089b3a94375ca85095e751a8baa7ca12a8599866dbbcfb07d4f966509470b8a88ac9c504bf9ec2c4294247a3aef5a91522b495b51d535ca524959de9fa2e2fcb317f2b81a167dcb4e53b436946428725ac1498d3f214820d65f8de85248a126cab3d6288f2fca32143a9754a9125ab88519b72d394ed5b48ad743aa2b1d1464f95e5996b3db091520e2ea9e519b72d5b4978fe76a073d27a8a8aa52d741b6754f6ea5a94b39bc98918b2d5d5710c52ce5ab6a3a31429454b59ed84822143fb14b515e51c54e55b4a5072b6d769251)))))))
(br 142
(br 76 (br 138 (k 6 13 0xafe049ed44d4dc446c9b779e67dd8450aa26975255585388fbb0d649bac295b024d54f1149a4acefaada4171256173d34c4abcd1f9f9c67d84bc2c85a6cfb779cb79) (k 8 18 0xa5272790a37290a4aa1a50cfb4ad6d2b30d38b8216a1aa6a52b0271705c9aa85ad54a5097524cc5292a2c8da3eda41cd6542554e521a7dda4554a530ea486e66c225e51a9e99b95950e236ad4958cd44434ef3eeea47b4a528a0a7f7521ebf4bc6daa887294af5a9ca10a792ea2bd0a9696a950b5aa87152a8c43503aa8f252a7f2f27eaaba4c207d3c9514b54d715a523f959f91f43cf338cfb1f703436aa8510b4389e488915f94657ad429b3b42cf223e873a67ee51cde481857de5912f3753a67ec08e91241d0a4af3c8328922890a3688739cfc4397e8f11b3884a28a44af5a9791b42fce9564112c82cde5c9585591c86214829288f2850b44fcafbc9f245aa831ca326c91cca326d5d4694af32a32aaad66a06538ad40c4e25a90aaf26d2b3d0651847d146489c519529994666a4d)) (br 60 (k 8 17 0x42d79438822f8e6a322c9731c42af2af21e63a946391e5d92e4f885a32a322d4e38cb31dc8329d5e29c459d4250a7bc9854a4f44d2947545522394652144294a5e6aa9ad4425032de4e9519844d2b3153ed3c29caf2ce7a128c24aea20b329c7379185ca0d33e5599eaa230a16aa9a89bde62a39455488479d29a95477ab31550861094e952b0c4550a5e44d544954d4aca6b153e935254459d515489351427523e959854b3322a9eaa22145ba864ba548a872268ea91242429e638a96f221457a549129535cc95125a9dada4beaaa8de71229a9a9844d1d58d4f5d22c22bc7dc88e285244a1255f2fb) (br 80 (k 7 12 0x436eaa68b5bc98472a6a1b74f5a8e58d23e6961aa1d4430d6a3692b3d091379f6539865914f4ad1f728a7aa8489847d1b4779d56a21c751f52a2567af92c22a843985ca186aa4a8e55e49a5293329c878fe519f4a53a8a5c686966a229b57521c756367ae9) (k 8 18 0x1752d45d4553ea662bca55a9d43ae345d5a54d5a98fada86a875114a4d12a2556b3d16a2eb792d4ea1289a5d67a910a7d4535728751863ecd5220af566a27d0a6d6539bc89f25caf9ea456a1247513491528092aca45355acf4754ac640d475394b51f495bc84a0da3a92b799e89a2d4954f44d8c84d1d4e51f645a9e99b42c68a3396a23aa147d0fb4ce7a3aa54e2f945429e999f4c35196e186a34f8a35791511c670de7dabd2a2aa269ca9aa2ac35044acccfb22a6f48964254925b447eeb794887da6651a54aa8a396a7220a45f228c951359ca44b28a9849a8af184753950a5d4e5154852bd4a555b54d4459d52ae9))))
(br 97
(br 172
(br 80 (k 6 12 0x71a1f294f41ea524c8fa368ef49c4a2448b0746a0f2f332cab150f29ca5231c8b134974c88b74a944e4594886d13471175464bb147da4679a2e81a4e455deb5) (k 8 16 0xe53d18ad4a0428cc52cd02146714296a1c56d4b54a21f7925ab6904aed25a918a5aaba7124ca44f50d4094a4b57d5b5ca3958b190af28d0af92563160e91a2e7d8c777ba4214fa2a88521c42a8cbb2cd025918aaea2a18a8aa7cbb25c8aa7aaf22aa32c84be5a9eb149ead4e58c872de4b5214253b53d7c8ae9c58527aae96a393e41c7554f58a7696672910c49f692daa7ac883beaa9f29caa4087d0744d09451c5529205ca328631c4d3428ed1dc72919769f4fb29cb310a3e8ee539662523296d454a790969f5794a5ca5e5512a27d8a8a8b4d0a49cef5a84d394850943bd6b3d1df1548895a7241a1e5a9ca96aab292a2254344d9de38aeaaea32869354a99))
(br 177
(k 8 16 0xa1151185795d542e95a450be4b51d24f51594ad27c8a728cb34096b8126424dd228cbb2cd02214f24d4e54c86d0f421ca34bb154227c9b0e969652c2aea9e98aa11425d936812adb4b8a06768f343cef0c5839de879e676d9d915183167276a8eea30e271463cd6ced40e962844789a994a4baa6a7913286e565e14251830954e5096a226a5335214c5749f44bd32a492f94894a729acbcf2133073bc4ca6c8f315461c44d652d0af2769e64228c83a468da2e7dca4859df51315d2a526a2d4859e95522b2d4f6f24d54db49212aad48b2c5103aaabb792eaaa8b2ed2eaaa8591558a5acf67222a57a6a55394a53c89e9da42d54e52d5f24f4628f91e4b59ed6c2d67abc98a8adc69291)
(br 147
(k 8 16 0x129464949f28c9da869c4555293975abaa644b9a657946792849aa1ae91295e5194c9d2308b550929554ed464e3a92321e48aa64f94644298ae93e87118aa12d4991684d4f25a90250d44ed3151520e5428cb34096a42915555353c84d4553215e792d4812ae0428c9b394b32bcfa2a85a2b61ea065d5da8519535394f228cb340821c8f51b15421f5294d5336d1e6948e21c632185294c8319f4471947120ca72ccf2508794a6422ae8cbcd1b2852345d073bdd2a526aada5e29a97b14b54d4aaa6a392eaaabb672554ed4d45558a72a6a8ad24b209535394a53c8419ca9a9355aa7e529842526a4d455325b52d7ca3291)
(br 182
(k 7 15 0xed0822aaf24aea2949db550aa4519448652489199ecd45196628d424094948b14466f2c684aa898ae50a1a48f28c838942610453294a4274a94749f225aa0a9290a9ae529481a1755bc8a55d4e525696d56a212250ce4593a4f96285d93ee928c9a98b212fe5228d212fdda24448b14bb4d67b4f)
(br 187 (k 8 17 0x204b5464389323c8b5ba94241d374654652519a59d22928cd4474984ed31515ca85796a50cbc8cd2c5aafc43e0e4ae6ea33a7a27d0a13a44da64949da8c9c4fba90b34096a42872a2a7d214f2455321e4bb3a49b2d4812ae040ab794f44d3b6aa8c9193bd6a465ca9a8aace51962a2a91099244795f83cd55755750d27e5e3149b23d464a6424a4c574a94285d2b49f25aa323e4995d44b6a28a9dabca327918ae90e2ba915645754c94228d333c896ca57954485315d3bd3e8e946457aae266ab9e46128471c38021a8b5419f4821464c9753b4e25090d749f75216651a04454fa429e48aa670209b7916a9a89fa36b58ccf4ed0a321e728cb14a49db15488c526a4e65e792064bafc94a3240932488f2a30ed3cc845355594aa262ba54b4f) (br 192 (k 7 14 0x52cc59aa5a9ec6451164528da1e90a408922cba4f922a4290227c812a929529e44f632c4ad27ca449489a8a9154892952a64bc851a04a58c929248a22c85790aa518a9ea0449165d27c8949da8a9f485252129daa51153ea6a8c85a52e84833c82d4c59ec65693e5224a43e8944d4553d27a8aa45334f) (br 197 (k 8 14 0x3a5693e5191555754da88a1309da62a2a464bf26ea3143546aa76a2b2f18a8690ae9de82bd467920451a848aa645d95e4d4c5455465aef69e7d2321c47cd54991a65196aa126b753b44cc3434d33153eea4c3ab6979354553d4c8f24f5f2575359ca322429cd554d4d485a869a8a1ad6333d3b49c8928cb1515a7a444a5234bcf223d46206b51e49126ea35fa422ab29544c5748bc9da7925ebca72993a462a6b190519e4c8a64e9aa8909bc339aca676a5) (br 202 (k 7 17 0x2e9655b27a9aa2a993e5191e410b555d5352d519a88793a4c27688162a2a7d18a5a9515e4ed315153e8b4488917c8ef244f23163274904244b515bc1a85f2b49358c85da6645a84852bdd2552321e4c27698aa51f2545154c8ef4d5193c979214c5748629649aa645a9ca62c64f91e5223e422aa6d24ed3e9e5193a48210e5f8e53cbe5690e23cc644acf35095ee92a9193a4b4b12a4984ed3154b4f) (br 82 (k 8 17 0x264790f2912a21e6aa76aea4e65a86cbc314c223a8c94c84e92a29484d4a71a7698a3b6ea5e539265614665a264e9868a4abb293166bdb1552a3352732f3c8991e49125d7e032812bc9120e79519391da799085561691a368b9de7dca45089497a468d9df51315d34f0975f89924479518769e6422ab29544c5748949249c921949da7925299464e99def44d49ccbcf2244975f88124479518769e6421cb29544c574ecc1426113532a48509325fd5535486528c8aaaf329095513158d61575435d3a92721252d28652252bf2532f52d324e4f25350d4d63274899184a12441e52240dca799778717ea4a424a425315d23520683ce69f9f) (br 212 (k 6 13 0x29e12a5226a32993a46122a5aa842d6aa3a499ba9da7127a629dac294f316aa5a9ca3153d9a8998aa4424ad28c9d2288c27c8b238872be42912519489043e5422c9753b4e24d49ebe4494652255) (br 207 (k 7 15 0x7dd1c975bd0f4bc5f9d3073bc74c5c28d4b2fc62ba70e3a46a4d4c5286734f16a729554b51962a6a8aa7a174255d5674f52122aa4afca32d27ce845aa6b391ca79a7a448c8a11c70e3e5223b5150f291279044b9d23096a4d94e409425e4ed4f49ebe49c95e791ca9ac652255) (k 8 21 0x4e4a1a6f794f4adaba9aa7a8ad2472c642fca31e44dbca6a554b5465359e9da52519629498ad3c2d57e28cb5ba8e5314b54565e3ece346696315d217b859de81a0e3170e41e72a3085748f26d132308f27f14683ec4a59d33318b692d69e2f32d0a7de65a854d4d6a4224a5a8cb14ed29297932c4c55220e99489a30b9445133150e2c519194a327cad496a6a1252d4658a769496262a9116838ca519144f93a45918472871429e4a11da62a448226c79284815d4bf1ca5395ee90c53b6725e52d3b5857ca32912aef44bcda5ed874e54641f624b55d99ad25a92d4d4c53b5152969095dc1b1ec4afa8b9555a56b6265e9a91991f4523b3))))))))))))
(br 147
(br 72 (k 8 14 0x694c50fe4ac556d0b545c8f8acd52f14a6290727d41a6a5e5e4a196a6a27d594bc73390a4a8c8aa7caf0574fd8a26ce4fa115a4a66a327eb5a2eaf284c225c7b284de27ca176964254751351613e85a5f15134fa3794d1435512d50e24af4e4a527c615754560f2f769e44d5a95a452a5f391ca593096d565415341cb94b5294a6a0e4d936f25e4274bc6b57538d056125f590732d4d62a2d4a576a649c8bcdd4bcad4a4af2e5a68ed396daf90e5294b313e97b16b225ec5b0862a7cf92969abeadb19) (k 8 21 0x1e4629024a8a1254823149f284336d1325a8a74bd4140899314952d4811687116a37a04835914253954819668fa368b883395c677a1e2f27909abca652914ee9858e322ed3978959ca994e4e9a09190d376966539e48b3a4a14fa94408e3465321c681a1f2f3cc329c70b5049f529cc264853a4611e481519165f8428f240a8d1e7292e4a89734c8b3a44b9a6459da794f8a35083ca32a322d4e4a5193e4815a83aa1e85a821da794fa8c8b232d339494a32b5529f44a94a21e72ca472a5f194084592951a04c774874a05193e4d32883e832948aa8129238a94c242c9f1ecf909f45a2e3d4bced5084ad6485216a0a5ea50f3518e63f9068793e729f5329b11794872254e58c9f222a3aa2c6f13e4b89f4abb4979f23da9d173c838a54a327c972c859654f90fa79294c243d07748a51c652d1c36cf33e94b1b25d32af))
(br 87 (br 172 (k 7 18 0xa7aa271232bc84da9e3ea1495244e2f95243888c96a917c8e45453d38ce44f8aebb8f72912f8c93d7ca7212a750e5293147cd353d3892413669a45f227aaea46329c944124fa155471aca342891a729fa9ec539462a8715489643dba48b9f61f63b9665392e57a78459db51464d34f8851d5f23d9e48c96e1eebaa392e26c9f1ed4125c4f92a5bd1e7699) (br 177 (k 6 11 0x1f4a52443912a574fa26d392d522f91f3490f7290f697a7ae92869a96e79136a192269a6a5296e992922c9f227c391647b5044a8fa48be4e274897cd5431ecf92dcf2244a52dd334f) (br 182 (k 7 14 0x4649ca3291232949ed4113d4a8e548be48ca7ae91174f8f67c9e44a90a0c86172a6a4894a9911fae8993a5194a6364b90338cfb3cce9232910fa994f87dc6c8bd74971e68b9f69fcd8bb3a4e53cc9f0f28ca471229291465293a479264f64e49eba49ea66820e2951f4993944ab15f34f) (br 187 (k 7 13 0x2544a94e795a5193a4b52ba9c935576329491953cf2535291e5d27d1553e8749f6ea9ea2ba92521f2951f4f21c4951f5d3810928c89f252451f68b94f2f3c8790a519289d2a083b966539e541124c2a5292524ba2388b4f943465359c96a13d38af2a4ce49c964a1a929a9e497c648cbe69e911361fc9b1a64da333b3e92f29d4a99) (br 192 (k 6 11 0x2329f1644653e790f34fba44f94a99232910e94f93248eb4748a248e244d53d4c923411224c98af9) (k 8 17 0x4d92af9464b529e949f28c9293e51546752544652553529f15094854c9290e43d93e59464f914797a827c86b4fa671653d0d575194544d5551c9da8aa6549ca929315d24bce915c4d9ecf91f395309f427d2a5388ca7cabd3ca7914573e4fa790994d8e56998a9a93d8c897d74f95048ca938946c97a787cd749ae251b25f8e5e58d1d4aab0b2d3b519314d098b354577a16a26519a7cbc40ca39795c464c597eb49c8f28ce249a84a62a2a9e91926e9e9f15d4da3269be76626c3a9cad34649ecd49ca32c513961d3e5271238cc51dc9b97899a09f34fcf92d5a4628e269a6a592649ea5b191a68cbe7521329b0ea72b4d351ca9ac64a7a32c5ca88cd3cb52ba1f8d634f369f6b4248f28ce249acbc4cd048c9a6f9c5a448c89f08b3ed3f4f252453c9d2309224c8e914669cbcae3a682a5)))))) (br 72 (k 6 12 0x4bc9f09e4a84eada5eb69359c9240d5393a90a3b4715247525b3d4a9caf926a5b5cb1907146e2a8ca6a72a644d6920df2d3b5355b6320e2613b5323b4f2a5) (k 8 16 0x3a4955d9a6519f4949da9c895395f23ea142667dc2c7b4be5242c721f54142c7b4bdd242d2f8ca0428cfa1f4390fa97ba47495502611f21f2e51d5153e8e927c72be47bac827e529ecd4a8b9440b14edb6a844a897a8c8bac90a10e83a8cfa9910f248e20e2499c90f395791a739524f23950f4c9393950f8c9d25e4aea5a4c96d14ca412aada6a8124d24bc93230335949e45ac6445a664c9f6e9859391167d9e5193a445b221e4972148ba79293a5f65ac2c508c2459f65a8cc24a32748c6ada96ca425544f245c483ea2e7d995769e4ca9ca491ca9ca64292ed3c93375179564ef3c8924ca732d2724cc35193a65e1c4e90c21289a99a08949c45146442a2e7d916e9252129de699f645a2e3a9e53ea5)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x10001004080000040000000000000000000, 0x1c4009444550000000000000000000000) :=
(br 97
(br 95
(br 132 (k 6 10 0x394452068b9f272927778efbc91c32d712e285aa9558a9ca59057aba361f8a640d0b3bcce3bd32b320e8f) (br 172 (k 7 15 0xb28123c514e4289c4ed01e46940d56fa292bca528102479a69da4ca14a4a1a4cd941e499b2994214ae9c4d21a4814e52250cb31f4f2204b34ca942bb19879a671a4e4ad0d81a2e77b941460caf23ca0491beaca4c9db15) (br 147 (k 7 13 0x9923c8b256a188b1f8a63388b1fd322aaa1cad3951bbd1b24a8690d72a720b3675550d2ce5703169524f995935296730721a1661f26a42a2a3921e570b0536590a4c883d544ad0b1c90eabd9d794fa863e4915187d11d6750d4a265670f) (br 182 (k 6 12 0x8cc3cd34cd1b45ce340c2ce6eb3c2c99a1e81c1cef11b8591b28de62ccb2a6b192430d4f6068b90345ddf4f) (br 187 (k 5 9 0x10d4655142c42d46f338c45bbd17136499de47887c64d33bd3e3bd0b26c8b5990b40d473b) (k 8 19 0xa3146999db4f06719532108a2309da38869914354097d3b5653487d3951516889184691c483a924a1c4fa550e51546534a2a40932494554577a5948cd3535d992522ee51951509f5390eaba8e8bd3f3e4548ad3c4553335d4a4490a1a81919728a19c50b26d66778ab92e53c0d1b45ce303e29c2cefa791b45cef42ce3d987990a3891e896657911248d2539112b2ca438c6459a675240cef42c4fa2e86a067296677cef3ea50e341d17389364dd078590345da640dde40c7138d1b087459f259c2c9b45c81946efa7e549fa6623a362328da866738cefaba8e9b90e8b85184a32cd4851027cb9515132288ca8aa44aaa2a5510a228ca729a43beae3be2e43e6e43cef83a96778b085264675a4b61c49932d2240e4241cf351e66518aaa570b0e651a66f30e58c92b9aa170345c958a34ae068bbbe9f81))))))
(br 81 (k 8 18 0x394bb26e9f22c9b4accb12b72a1a7ca9c26ca72ae57271ca04719cfa38a7c814842b8cee56588ca12e53e54f0f0c6bd91632ca787c6c53b4c868f94ad212850d538452951ef321a929256596762d55434a1214a59582888a7094b4f32d1f0310d1164e8c9a64d8f920447a7d0a2da4794218cd34bcfa27dc2459a9655d5353289f4350322c9b23d4a27e2b070870c686428390ce8938461244338b699076b39e4f93e83ea12450ce44b9515214b21f42169e41294529e559424e12f822d3e729227d434ca50c8510a7d3881d8572b1ed4e39433a2c3b2ed1e2ed360893e4599a9151521542ef) (br 67 (k 6 15 0x242534f9ca3da244f9c28302db4d0346caf1c30f4c90f16c9b428488a690c0d1b2bd9632c433ed1b23642b4d1e3bcf6a707b23c857ca1a77902a122c27ce5478f6bb) (br 60 (k 8 20 0xa4a3249d962692735554409331528649b9481a6626c7149e1e850939aaaa428f38a8ae4d66f3d13d9aa2aaa9ca42dd49a93522aaa24dca43d0b670f91446a145ca42c844544cd95ca5950342891264e13288513734b94e1a6d642cc811650a2284d9c321aa869a7c70accef8a88ca64f90e12459618a066a2129918c7b2047c902b2a9b5910284cbd2172a9c1c245599de768811f4ed3850a1c2819aa845945932838acd0a2666a484858187d215f2af09f7090211eef27e2a23dcabb1123e926419de4082f9f67f14de60fa9f0629aaccef0894fc844d9262265e90b94e227c38936b3256a18fae513659a04ef4283bcfa38b94389deb320532a5) (k 8 19 0x20c9b07d25c8320532298814288126c9765a9c55a843890684936a51caaf06e20cf61ed2e33aec9a9ca5085da6c564e270acca70cb8aa4aa13492b3ed074f65214ecb1c4850d25341d3d2c84512325214e57c885704a11c4e504f65285454e5598a52acbb4d823a054e509a410a1299671284d3590d22152532d02528c270d241c4d250ce4910579557508aa4c9479a94857d8a52be1a1c47b238551eced1a48550a2422539565e62922a8ff254d59642ca715676a24a14296482224449c439164294e24f0fe530693894e449222c9422799c5289ef311249916cb23c6721)))))
(br 112
(br 91 (k 7 16 0x484ef0efbc9e5092645253f45d550f3213a8aa5756d4f451d54094a43d4652a52897a32389e4999a8e32cd1734c9aaca97bed0725ce43a8954f487484ef348fb3beee3ecef97d1c484697d8aaa25b6bb0ed22e4224297bed198b91f3edb70f) (k 8 16 0x26a5528d1509f244d251a547d9a69187924438ab2a491234c842943a9aa424f28e0611234c84a386847eaa752ba8da6b2b0937da3f0f26a8a91232a362aa45b6424215a651a2481ac6318e6699dd1710e3c94638a0d3e15c44a5255a2f2f1f68ba7d1910f65a2e4850f42848bec6f389a52aaf21a6d92d4a485cf477a8d2151e2a28d5d486aa265494a4116728c9e53d0db3bc9f22a8d219a87113e85a8c85c854a6556510648de49a88b3909123e9224f655d6726910b95a8e1a53e41ca4a3a57194aacc38b5294a928c9554b4aaa5a9e9a5190c2379e4aaa7a968f3954241b6531bcf36513e8c8f3353a847a4269464479e43ca7a6da42438ce6587d4cd4735228192ba189021c48243a1b5508744a728ccd4aa3b428657292523ca7a69102aec262a4bd5920441435211de87a8d4abb))
(br 147
(br 87 (k 7 13 0x90a6a86b6cf910f245b674b943a96e558d295103659069f08aa4b210eb35435b636df20e2910de5b9fd0f4a8711a4914f9542ce3e242e5254a7be5e62432b43519818e387a2f4725e26a912132b31b396da2e4d5e65d4db2452f81c6c799b68194a8b8db38e1e0c652b8cb697) (br 91 (k 7 13 0x1ca9b0823e539395376d1365f0a114445e1e79a82814d933590754d9544853f3e5e6255659c8d322d3fa39ca878e54e42dbcd1b24a8b9670f4d9a40da879a4f9728e91e4ea0aaa72248f439cc1cb1f48dc623ee585925878e583a2f091ca8ba1a26c8f4594746d66a5) (k 8 17 0x36c1a4894a907519b6911b651c24518734f8e53e5564c88faac9f3483a8fe41916cb0b240916991f2713a48f1020de471c4754a9dea308b818aa8fb03559b61d4815cd473bd4623da639a7d222146f21669a369c9de87a8cab4d8813a49132c991966d9a69f438338ea48a8e8143c7193655b9448a8e95bbd0b13b81a169f52afc369f27289921e92a057e749b6212459ec9f1465f9d24d4e577a643d94e395331b12a8148939394559327ca442551949522810954d46563539489cb1b3989920496a2aa6a4b093e8749a4819e69f15d410f2435d30b12d496123c9d3890bf40857519d37317e74c6c34aca4fbbd4a0f98787d495e648a0472bbd36b3)))
(br 132
(k 8 18 0xa741c838399ca7c9c4a521ea238c48c0ce9236a3778db4d90f147551b695c54a585afc3e4e51f4e22387312c5f3194a4ac958815767f6714f95a7a7dd5c95a7b0f01cd3baa94f0f28d0a7294b1f14a72cde162731b22c4b6164de36a340dde1ca51a1f574dd174dacc3e94a5750336dca7c840eaa72a2a528a333ddc87a5c529cb37858e545d360e6b19f3692cd0324a7491e52a4461e6ecf8ce3e60ea377aec575967d9c69ba8e294529e4e91ca6d8ee9928428cdb3a5ca394b2713e43c9d2294f93898ea236cb33e43ab9536af1250af659364957e7dc3d392edb628c518ab3951cbb7784d94a92c3d395990f495f248c5194171a2e1474f38c775b55d85a1f1f2468da5e8ba1f3723e9d9c6ef14d9988f918a371c1c11f2f919b67c9c677c95cab7)
(br 87
(br 172 (k 6 16 0x8c96f170ab24c3315c7b144a53e49f8b94c1d7127c9bc25539389f2529d34125e7ca82ed1965b8e259a64918a35049f2aeb393253a8f2b28f1f799213e60e8b943465512337b1328c8e2a3486074f) (br 177 (k 7 15 0x3949540d0d3e436cd2978f7431173883c9c4a33dcd425d5d7da8e97a3e71a46819e651b4c1d4694a9b63b9669b2823da5e52adc7c863156863ecdb45c633ce6a1c683c849116ca34d871c845b28ca55b8a198c71546074f) (br 182 (k 7 14 0xe55f4a510d7d8698b9197694a36d3226c67770b73491459a06729ec9aa2e4d5328ca7c46e3e9ba0f4108fbec999a9caf9242246fb1f30745ede41d170f64f9f35d13e7c95497ab9234ed074dd17099ca94a76a6a7cd744494a2c8d28c9f2749569648ce33ccbaacadb3e63627a6de7ca09f37b0e28c9daa3486074f) (br 187 (k 7 14 0x4a4e90e51cc935b8add5da68ca866928c7da0e4661e2d87134c9b5184a66a711469b34f2a7d0fb46eae0ea711e535908389367d51e0432d368c8e569a444d4e22cda62a96ea51432ddf61b659a571b47dc628ee350e0e16c7f2563f1f71b51de611b51cff7b28721819473cd0747c81a4252c6d474f) (br 192 (k 7 14 0x244599ec484a369af6239033ec47af8692a8fba89178ca7c2aa8694b89448a5bc8b21a5d24cd041ec8528da68c936f90753a496aaa69c48394fe69294729b65b1d36928c72a6a3da46ca2f6ab8c62ad4445c15115122c8ea4ccd481c653e0abcd52143712891659914b793a43896e9aa66821f4791a491265f34f) (br 197 (k 7 15 0x10f2aec6ad234d3590a1f9528c8da8e43caa2330f1a68c936a3de8f926d35146d3ca9f449555395a6a1a322644cbe66a911191553ea0a5e5ba943e93550d225287f16d2112a2ca6a8c9f291654a53a4aa3ccb74dd2f41d174fc90c0c9aa1a7c8694aa42749571219534e249ab368caa29f3e4abd944facaa5ae95f5451950cdeb2a8a9f27d244a58d90745e8f4f) (k 8 15 0xf2439b6749fd692068da8c41d4626d1987cec284fe3e4e9389368c851b4d0f1d27c9c49b9d85b43c710b69b4645ba334f3482da1e4d8e28c919a79a4510711fd19348b27520ea43cd6e4d926818a169a320a2893a4a13e954554e5699368c8f92666a12a6d96672d0cafa6ca49497c933352368ba0719a789b1cad34644f933352be5944cd052f1ee86166f92666a46d1740e334fcf872b4d194d440e321d4f951c999ad3f52911063b9173ec7d9f53e598799dc41a7c51a4274ace9ea50f93e88252871d5c71da4911e63dc846da8da621e2d9a4ed144754d89f2643e96b574aaf99a82d9a5411eca55b841d17bda6c528711e521245f24ca9294cd428e8da827f1d23d9c49b3e4fa22529284e92ad447187f7994a51ade9f95)))))))
(br 72 (k 5 10 0x45cf649acc4f8389a47dc2d4127d66a514aab071528a57491e3daeccb) (k 8 18 0x12a3c8d2713a48f071348328c9893ed0b1de7b4bcf22ed0f44877aec3783792a693091240a2dd2b72361e4f323ce95da8479a3685a0e87b2c5656e65a8c7491e20e77ddd414bd0b5b8811d46f51afc2ed0f409da7c8f32ec4556e23a6e3b9cb0f34acc8d92e959a6ab1de112e928d1622ce33b91e0d285a5aa3a0441926773bc3a4a69f5f885afd561e48921a779024f9c499a4a45ba444906671de4b916b72064fa8d7610f5f9a567564e907113c793492574c841e4d2748841e642878cc74914a32428791643e667dc2c389f63ca7c4c9d34159a9412a3c9c4348eee923d76518f61de87a4ae93cc67136a321627c348be813893677afd4a26c9536c6d5583c9c4ef28c3ca2e2b8ee9b598bb2ad967d10f42d414bc7b5b8b7529960ee12a4287a06729de4fa957e87)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x10001004080000010000000000000000000, 0x1c4009444550040000000000000000000) :=
(br 82 (br 95 (k 7 12 0xe345c38903033bc8587e5752d2161a0c2359c60643d354350359885cac7521a5052a59c7471d1ddea310949d3b1d51d77a1679a06216349e48559b4c77877818bc9343b812388f2464c3355986b1945f63475103bc9850291) (br 97 (k 8 15 0x102189794647d72ca440d4477922214af598af3b81c58e69914311a634e5229c7130b9430a7246652a8cd4f234c911ca489e5020475993677c65550c2c684a26a532b4949e39579184245162444d598ee6b2ed2c464d31dc791ae4f72a0686877245de23c9b13c25d424d9e58e17c6b10a3f8d72954461224358fe30896919e5032f0fb1fe2e1fdde09e91a368b9de40b4c225513f8b68b728a8a36e522cfb45d2e578ef1024d48ba4819de838675b5023bce54d89b4358e095291ae465de44936e5204faa3) (br 89 (k 8 17 0xd6385168da8c9511993a1270d2ce90fb5650e4e4e54ac4f1227297696358af4a9d224f03518d73ec49e96ac92a519d377d68953a4a3cd95c4a4613c8af4a9d269236999f6848c74ccb0ae309496a23ef1a0e2e549575bc8434caa31469526684a4a7db1b4b30818dc5354349a1c50d34ddb1d2523084a0c2312061e93495a06855192921293b950f2131d6389acace5475a62bb6520579185230b1d2388e94d4712687128c5195e38a54c341) (k 8 15 0x399e4fb24c1d51d394f29b1ca25a56819f6498ce95079254d723d1b45885a2d1b4d9c622c7187e0fe1a950e24ab944763671a16ef5181e50245a0ca14b8951de87a8c728eae311d4a9c6fb638938e38ea76e531da6b712e22ce55187287ea34a90b40d1741c4ad071792b40d1d859c2938ae99ce29507177a06a363aac7194b699e67487151839b8c49becf3093b8d2341cf395a06a32ad2a34d1b45cab40c9e2445b3cc7492aab3b80f24521d2a359fc3f8b6489dc958d674a85190a32bb85164344717c87c7ca11dca73ec718ee53d1d8eaf)))) (br 97 (k 7 11 0xf26d27ae10f24f5c202894191349eaa296aeb1d08b21d8e3c92e10995a3aef31d4657c542a26d849797084f1243520d758ec9421a7c9151551915579f4778ef1b4f9699362068bb4cef26e121e509b68c2ae24da1b1dac86d2cd0d3e4fa2bc6b21c63a1aa3146409e5c285) (br 87 (k 8 16 0x388321c912450d469146544894953545529ae8a313e8e8d8f44951d4fdca86a6a949248ea2a869f2790d22d7514dd4d84837aca7e16c5f5ad3f46c4f28c7a36ca33084f28c51936a3b1cf2750ea21c671dc891d47a38475454f22497422c7d1851d1a4e25b87906f658d66b9f5591f6819e651c74fe114ed0d5150b22e8ea3d0040d13d388ee3c8b234895c29514d4e5552c8a31e449c2a1a4a887d547c9e53f8e86709733c752dca87b27d1db691d1ac97396b294851c6c97a3a6b25c3f94799146184493592ee50fe51a1ef98487f26c3fc34953e4fa85) (k 7 16 0xd2e117c4a87d26c8ec543eb9442dc28e91d3ea554635cef26c779367d4288aa4ae128c72a6c8726a929f443a15a61a4929b49b394204791b5c2952158eb304fa3a858d2e111d394da42a6d8eab0d721ca7519363f92ecb0db3bcea72a4a4b8790ee63a1a8527e9ca1e6d25433906331de8795c87c744a9a45f7087741d271b6e118e954383bcdb3aa8c51b943e481519c263a15361de6d9f294a8daeb7))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x10001004080000000000000000000000000, 0x1c4009444550050000000000000000000) :=
(br 74
(br 82 (br 116 (k 6 10 0x9707945a8c1a541459293e975394ba9ca892667dde4ba84a72d963a4cd1b48d0f6baec7d94629f1d27de63cecabc95d39652a8abca8af228d5d11653b9652b3) (br 68 (k 7 14 0x931cc63922ab38abca722c9d8228d2716b85e5f7753963abb0229c51d5dafc38c7111ced20e70a2d5e42d413b57e4754f06249b5d76a303fa3238c74389a49f578fb5dbcc04a3fa1e8348c38aadf68d88b799c63ecf325ebab5d0b24679cec4d4ef435f71d5d84edf68b1acab2ece36390b15e71d0463917333b546b7) (br 52 (k 7 16 0x1852455558682cca735d39519434baa331d04796f39508e5244e23ca33a10a4aaa9ca2ea0b95bd283754b64e2dcf32445d23c716b8e58ed94478bb31ce32cd6e4d91931c9138bb41e463956aab28a131c712bd19ae857c853331e5a293574b5554adcb29) (k 8 15 0x1790531764d9565f9f4ea096a2595da7109d8fce549d1d23a229caaf389842dd2f1771d30acaa10c23e95d435653b50248d2428c971cc7292676938ee34b555953512f6b89f4bd799daab5d2baaab94e22dcf30714d6ba76aaa96cec9793ed712f27508388fa288c35d0f45570ca43955d154493889aa2e76cec7738502474e11565d9d496ab2aede4ed48c645397e488878fe3963abb31c4757672acc594c2bc93ea88b338e528eabc91388464551c63a4fabcbf1578e8ed9d922bb7986f0c2859f4ed24c459daaf31c6b8c23e926bb252308fa458ca57acd46094578ee3beae278ca571da3289f1d1f65794227cbc7da3a508ef0b29d6e79)))) (br 112 (k 7 14 0xb2cf50d3b5550ba40c547508a9e9da3ad243aa2a9ae641b4559ea2a3ade429d8e4b8c75b89f57967290af29c559e85b9b44595485948eb3905387d0b4de31902a324566658e30ef3794e76a8cc75b822a3a6f25e8e9d48ba7d5e790f21293c8dab74b9164553d1e55e0b38ad5431cb39e8eb390b39eaaa3ad252269) (k 8 20 0x49ca308e8c2693e4254f42d3b522b30eac703c9d4ab7d9160eae91a4793e9dabb2dc349da2d6948fe8b1f64e1f69731d6e53a1c9e96e0de791f48e8fa45769350fa4a4f941dda8bc9c3e9da472529c9f22c9c4ba27f2714e3ecd42087a4543d8e922790f238a3a593a894954ed45c49d0f6594f798ed8e9d26327a948fa3aa3a939c4196794a4bb7d8fbae92155d0f768a7bed1b43cdb8badcd2af01f4f6519d21160e41ce24742d10441a443a1268b3b4fb158ed0f649c5c8f431540fa5d3d8ea40cd42447d3a4593a8f6409fc2069e3a8ee3e5168b877105f6ef5d94e0f9319d49f15417ac250e0e3b9c55109f2e8f93acd44f9fd5e146ef091318fe779043fa2a949daa8caca8a6b3d598832ac474f94d4ef7d8695656d8b91b45d0776aec5d94ee52143e5da83a8d6ed7)))
(br 72
(br 82 (br 118 (k 5 8 0x4bcf323c479ae4196681a8c30d12ac8712148f3487128cf3212323ca1281) (br 58 (k 5 9 0x84a3c4f8ee45946af0a3448e2539d247aac1d335484e251902bb14e308e91e50b505023b93ebf) (br 68 (k 8 17 0x1e6718d651a7c8b1dc5395d28ce9107859a7210fb29cce478af388ff354f831b4c699fc4794e49c0c7332692a8c399463b7799343ce314e479c69f13e9d9c63b7286b8d70752c1c74b35a3c6b86727cafb1b6249ba435dd27906335a8d161c4f305ce91ac3f9163f08b74a3c853bb0c1ace928cc99c6e522d86ab0931bc731dc7f0d6af25eab388729ac2acd639927214288b8371243fa59ac1a53935cbca74790e4248b11e77b0c38aad46c71164f89aa12979e4873a43b98e4fc84e227c4fba4ba40de6a4946bb21240c6192671abee53b86728ce91ddde2063954649e1e69b0cbb0d6619cb0929d3ebf) (k 8 17 0xe52b2729c4811c234d63d29caba9634ed273864a17e8faad24478ba43883518e240c24526aa90959426ba4252392a3ae924339142748bf1e4e9505091d34d05f874a1338bf2cd1e51d76920e31751e23cef3b8e2c35051720ec4c2447a9dca0e21e8922eb0c3391ea79a857586ef1dd032fc51b1cb31194243ba32e928d865395630d0929d7e1a50963b9430d463850a10b49848b3748e913cd28129e70a325f8529c963475d33526d943a49a9c88dba5399aa43a1216149ca8488cb949229aaeaaae574a72124e90bae5a485fa9e32a8c4914679c64599de72ba5020d73eeaabaa3a92ba5594e643792daaea3a4ac419a89dd74e15b57525ea0c94979465faeeb6ac670d94839c65f8cad2de692194a117e97b940a412a4a06125842eb4a978478ba4d5fd24d225e5197e17e43a3ca3148d365087479e651a063261)))) (br 58 (k 8 16 0xe30949c51c741361de9e6f494479e638beced2727d8e83498c749462a8e23f9de4f0f66d1ddae1e48f174a31c5c2147a50f65188f28eba1d1363791e51a16f984aec838d725d0723df24f8f927cdb55b2c15d0953d2714642b858ea71496d8aeb6e2e18c89908319e4899a89c8d245ced29c7d938fe1f66a4247d3b46138ca76998df20613498dca425171bca73ed8e1563d8d6fb49c0e8e27c9ca208bb091f2ed0d66d9f53e3846d90e710fb699e67b19ceeaf) (br 52 (k 6 13 0x384709b470877896923bc71096423852f4845384ae91e4da1db2104a6d26c54185654f4ba4382e82ee56b217753211655d0bb2bcba26d25098a8d427b2590a2a24abb31cab1345d9571536954e5) (br 118 (k 5 12 0x2e8f21c8fb150ac9650913d1cbe55e5194e369c21084f5257c8e4494256685) (k 8 18 0x28e4a2aa2a6d1794548915f491c8da8509687a36a42e9524c29e89e89ae90e50918944a9270a12259296d0c23ed841e957495c41a8e3210d7599b4388941ec639bc8709692165d8b2a12d2412da66a490e4b8a4222c871bc35a494912a4a38d7341d3d6b430c3a59ada1ad2405bc8cad244141d79496d25915e3e84a7910b136ab2be93098a8d312d34c67638a38193ec313e13ec33ecb218c9f26e42af0859dec33ecb2185d2164923eacd0a03930a7b55455251560fb695d836f4369308671f4725c62a5867a585254f7321843e8e7123ca73351d2bca7210512559b4aa5d09ea4a96a3ac31a68dacc93abd0a2244d72857986853cccb23cbb2a8899a9654f4578af2cc4b250b22793d595255998e0fad326d5e8524a57955ba90a6853d9a954baf9)))))
(br 68
(br 82 (br 99 (k 8 18 0x850feb719c618e35b85531a72eb4e20ce4fb0d1e0cfad42870a12712dc33a3c85128409ca71474b706761a3c85c88e149d1d42470a4e8ed2f066b23e42c168c22a9c471adc61a3c8535dd419d6d3852714d1d1ca3fa14b73590419d1d2148f2acb735d9c3952f428e54bd1e1fc61389743952f4289f25ebb2bce24752f5b872a147d9c4b7ba897a14619ca179c4b7b39e4708931f64969619ce530a2ec32bc3bd0b3a90745dcaab4284db0c7f53ce149c7dabcab3890b23a99a76fb34d6e13e72b0ca747c8438cd35b91e8726e9585d9ca4713e729766b276a79c293c348f8390b23e3e17695b0d4f38527425de23e063948b2ddc609f2b0c32ecd69b212e347e1ea3) (br 87 (k 7 14 0xab48cc3186519ae47ce930c7d3b5e6282748ff35385f626e439c23fa12fb69845147351475d525c69f083a7e5ec18f330c9f908799dcd3749470d12152ce2429e6484ee2787d35d470312f38a42439e6748c35187d424e934d3e21ee928c623cd1740c76484a33cc9e1c50f4847f3bb94748a62068bc850f428838aea31e651986e93f84769a9ba8e3211d79c85175b96527dc28b) (br 91 (k 6 11 0x48451a04851467d91d2143f1c2bb90a2c3a52f1e49218c839091d2048b4950938d0b51bbc90a5e3cc5c85a7650a1a8b8c670a12d3) (br 93 (k 8 18 0x359af212121245b18492e24b6ca430a4a70a3a4f9082da046327cd65450f1ca9cb12bc85b213c8e527d0e3bc81396961ac40b5d7e710d390a766b8fe8489f3bc3b93f213943c8ab0d38974908fe2ac278b6398c3213886327c8b1984f8c671358228aa7122cf2184792e94c4ee0eb6a468f92b48d1fa7a3a41e12434e522dae8d839aae4914b4dc7361a8245a4b2110b4ae9e8da12839ae7f7784fc7477c25f687ba416dae5f8d61af4147d2b5b441e12709ae4f778389150b30d0235d1d2170930dca42cef40d3ea309b3ed8630e9e435213950322e3af3) (k 8 19 0x12b46c9326cf30634cd1b1dc9f3f89f87a06434e92d8e939b0c2126381a1a1f4ed4253e51d25185de4752f425ca4ac3b1074acc70312b31bbc24eef40d0f3ccd62145b8590b43e760990324eefa58671e4850c50942e569f073237871889a2d83096eda8161a8c1ad0a478ba3c8f33bdd252d410cee907799c7e498b76d26e3be9687e1c95a833951a2c729de4f91781a162ae99a144fa72a31ce4e1a6da27cef2067618c3391e3ca2c732152f2434b20e79a16a310a408e611f214cc5b458f351c9c2153e4085b4cd1651cec77a723bd2342d3e8ba0640dcb09619c2d3109749e62991e2fc4726cd33bc4f1dd0a45a9c278e52054628d1622da6ab))))) (br 114 (k 5 11 0x6bada35cfa1a5253e49b8e84d9d481124a31fe12bb31ca70fa3485da7ed327f2726ceaaf) (br 66 (k 7 15 0x70a123e98c778e427cd32e8fe7688d87e7b055c23b4f9175551c98622cde28ceaaf29c34cba709f23aaac1362a9c2ab2e8c6378631bc8a7c842d4ee13ab1c4744157936b68af3bc9b84812b6c3dc5cef31dc2b7) (k 8 16 0x1de638da4fb84f903d5d84a30896b0cd7385a5094419a80f52d70883355782045d475861871d06577352dc69196519255bb850936914186a3174459eccb0db5529c9aabc8a7d0ab35cbb30cd235cc3408db708fa57845cda38509928db4bdc11250230cd77c8db86aec117939a75590a1a7cabcba1964357655974b7ba83a52f4f5866b84f9b645bcccb3a55e1765798ee932d565d2dc3ea044796ee19a9544d90e35c37a4b1d13397a7a6d8f2e11f42a8f274c25763b47d32d46212bb28da616ee106d25c375ba6c87212a3638a331ccb538a35590f31ca309b849c2791c2848fa5184fa6ae13c89414c67798db45d6e659555e75))))
(br 66
(br 80 (br 99 (k 7 15 0x3e4ea2e87d94e751f65dacabc0aa5d1a62a855c3a06b2c30ef1e4d315439619365782ab0caf22db45b94e29d5e4d84dabc1de81b0d253ed0e37accab2e9393e48a2bc873ac74a8a5aa687522e920eb49bc92f277872ac439b74f1fe52b4845c8b2ce15715246d9c94d5b5596256943549474c2aeaa4ce49222f855c437a9c53a050d2dcf2e108748492a5b29248255e47298475171486aab6aca96ca4f2a5) (br 89 (k 6 11 0x21c9b23aa51868e88a3ea12187495c41d435215292726cd37cabc22a3a1f4397c87b1f46f2e89b424d740a8c48490a731d1e4909849f528ab1ca2ae5) (k 8 22 0x29484a6c26e3a84877b8dc220d4a970ed8e9363be123bce343d07435c2a32129da4e7091752b4c3ca121c22e88bc24519e4ea1fca349732455c474c342e8eb210de34cf63f90931874276d88e8a36b8eadb2786b1ec870979e85d12487958a371b6cb2136698fe5706ba92db40d0d708ed43472908ba493b8d3484a4ae286a438909b7d8fa9295418c9287a429751d3e09f2e98c9b1c4a4ad251b8470a95161848b0a4e90a38494a757287994671a7f270ea4fa6c41d46d323a2aa12b77cabc7094a4d8f92423f9463ee3a1caa3849d45191d9097486b84a557aac0da99a04876990d2532113e7da2ee92d227eae99b4d4a4bd3d3a5560793e63a4b6123e974ed0dab88efa49073b60686b847787d7c8e47ca1a819de435c21f35984a05464345913f0f13f5720653a8c938e3213e55ec3))) (br 112 (k 4 8 0x82b09e469afcab27294adc3c8e2af15f09) (br 116 (k 7 17 0x1d430eaa9dadb290aaaf2bad456d4a475475ca4a56d496421dc4d869c4aca92baa4ab28aab0d3b5b525948ea81022eaac34ed6d496523a9a44590238aac72a3a252e5389024a4d2b32a294892ca4d2af) (br 64 (k 7 14 0xa34ed6d53c97c9c979463952117e929da86d264e27c753cce5a7876a1a92d267649195395554b53b94aa23ad64d7136358c325c8b34d4e3b96e26c6b1dd8e4a5667911e3946727d7e539560e2e545d6e59c24a4a12389211ac599e4bf0823891ee53b49097f6d0e520cb52594863c3c47b950935eca19ca48a4c269) (k 8 17 0x3955912747d4f4ad3b7288eb9476a3b2124297c3672ac92451a5e20f6526e83d355512fd68a5cb091de728e54189f4d8ee10f948eae53bca7a7c775f86188e779363ab947727cd322d4e3948328c6322c775b842616425218e93ea310fa597e90884d954d26f2d94b956616e8b0e2319a6b329c775792730c5f53c539869b14e6b1dc710ef61a1640e3ab3639e41db29908486aa53ecb2972a1a14f4eeaa1054fa692753eca15f21b6ca4728fa869db59425d90a42ccbf1f4c22fcea11793d55594ed6d53c93a9eb6ace5fd36522dcc776d24424ea30d84f269)))))
(br 64
(br 82 (br 116 (k 7 15 0x22e90ae22aa32ba9cb5d1cadaabb4d1161e94755494b8aaa928d35b55911669cecd7ae9554ec49d28310f55d564aeae33514f58d596197e5ba1e93d35ca1ae9718693b4c77aecab292b29395d43525554aadd4e5116698f49b8d12346d1772adaac91b48c796b9334bd2584d948593e53535728849aebb1e8a13c87daec5322caa5392f59484c2d5649c51ced7e75) (br 60 (k 6 15 0xc306b1fd51184e5619165dbccc72cc5d8ca195164392e0e5bb8de79b7e919a40f21e6ba122bd943967684c2c85a772f948971425f9364b86253cbc29d430b3aadc4f8b64d8bb4189f5989b31c7ea3) (br 52 (k 6 12 0x1ca96ca4ed094a5d6531c4d2ace2798615b93c2dcfe3991623eca768b723cc26b12939565134a70ce5b984554b8fe1ca268aa713cd76bf) (br 132 (k 6 12 0x2ba753b529494e226ca720c975b91f2f0728924d0a4a15b8bb2cce247a1c1c48f4b8fe0aa715dafc1341929359ae875194635256a492bc936ea40d2b968751f5ca0fb495e4c2a3) (k 8 17 0xf41f46b194b35192f694e55b8e2411845952526aa27682683aa313e6ba3c92a16f32dc1f87d3a89b35ba8ed1851b4fc8b26ad331c7a09b791d43ad45653b6ba322a31768703d4b4e520b22bf03d1564a96abb2f0a11c6ba2aa5a6a4719a9cb21949248683d595554b44871a2c69fd25791c6bab2a5a4902dd2b96522a8b2d754d3ad6479aca0b2dd6925a69ad2aba96925da27e3d1dea21e72d1765b98e3d948698d75d924a72acb73a90d4b5751875d4d424ae2b4a6aaeca4c28eeaed44757289722ca72ac6baec31c7a4d55d728ef2913f45eead2aba968eeed0c8979ac870b74b8fe5dafc478c32ccfa32a8c2682423e5e858a3618a4c211ebf21cab19))))) (br 58 (k 6 11 0x21c9b212a334d0b037d65ae4bcf916e4fa6e122f2790e5491095e4f2a4965c219c553a4a33eaec2dd490e43ca92597090ec718e65a9c0aa36aeccb27daeab) (k 8 22 0x7092e5d09b5d966708b3639463852e35c74a5e9089e692e2e13680c35d98e5597527176d734a12709b46a1a4321863bcba6b9c284aecb32dcf20d2748541a4d7424e15d9662ecf25b47121ce1639465d3b47a38479212769b49b150349ae70c55655d8424718a9ae70aec7a2eca3105661c2bb3c81a6c334c55090b3948d28496e1e56728d3d8ab84da1b5a9269141a83e67a0aaca6d0e5156190e2ca6d6b811435949b4795a5c3352d24a527424d75e6aa26aa216e793a62a1e4e949cd73866a126c72b26b9c284a4a2129f31c92bbd178a93d3866a213554953594909a8aecba5506949cab31e2aa8a12e50e928c28e2a229ca2ab5c4cca30f62a76c241a8da9a8aae15d94e07197ab22e8aa4d52574aec748ba43a5c9a8498aa8d8628d667d)))
(br 80
(br 82 (k 8 20 0x3ba0c9331c8b21c4e4920a8916ba92a3a72cbe124bd3594825230ce6ba22f294e6aa8ecbc57a5335434e53c90d1a4ba2bd0dac876a6b29093bc95d655554d652769e4948ea769a64231c94a4a25ee584abd0e71086d64b339430eb2bb3c845a3aaf0778ea0ebb116c39084fa3aaf43bcc394772ccaf418e33bc834b884894ed4a44d15431d66611d50eb71865596e3f91643a3c434f22e8bb2bc975545d1c53515e4bd444a03411074292dc2d1243c89412e345d96e22d5e3d1de551665d0aa712bac69f65225c8b0f4551747d2681f54f72a1a4faeca72aceae9) (br 58 (br 87 (k 7 14 0x658f6db1e43e4539a4aa0f64f1747a3f84f1755d308c73c8e551a0d1b09f13ce531c771e8694e49a9a693be4aa42463d54c22dccb9f85bdcb090aa590b62a8b29f146c7b58298b2db13c9f10651b1cf2870f2418794f98e1fcee9b0b68790e9084d8b67119ccb2dcaa565491847d3844a43c5bc84f297) (k 8 20 0x42486b847d9de8488da1edb146ef7083a4da84b6c6dc5cef394270ed369707736e1270b4c15461748d21a5591f49f125779ca4f90f7cc753609620d0348cbea79fd690f26d9d33343c7293e9b28c28dcaaea927d848e908f3c88f6d9091f54674d3c749063e8714b936470798e8822aa123e9748ba07236b81c52e358ba3391e5528c9c8d26d1759caf2849e5c2bb1b64d9ca16f0926c979ca74b5ce15d946cb0c27d8b7184530dd4f12f5ba6c20cd25f848c2adcf9216878fb3bce9425155ba6e3a939461c41162e928deb728dc24252510647936fb43b1c21ce1518518cee163996a7176658da638fa4d88e9f22dc5d1c4a3418f63e91ebb32daeab)) (br 46 (br 42 (k 7 13 0x37a6c6926a7cb5ce127d091164f8fa7da2eba9219288b07990a6a9f8aabc81a1a4f8fb49490a6b1557b2c1bce919d5ec721a7c8af42457be5214d67a3a5391d29ccd50d426a24846dbc90d4f5515e6ea0e4694264a13e318ee3c916a1c85352d23bcc774a6abb4262ac308b4955e08f1f5868ea16e90e4494e66a368e91a61aab) (k 8 18 0x614a4559b57527a1334865a614f49e9b5d2546731d104e12667ca52ba9f41c43d9ae1a63a709b47d1c23890f1f5351648ec84f2008525a9565866935c74ab26b8d31d384da355d8bb31ca359870a123eaec49184c728d560d23e9351f5495e46a849842c91d909e55e0bb69b0c1c576d72bc5195e3c9f43689294a6ab4b842eca32be9236c244b150823ea2a4f49c8dd150925f1a66ba3a691041251d8a84a7d22ae1425764559630ce121d8e30c30e6aaab847d59830cb45453d8e8f4849213c84a5247b15579143ea42424385765792e691f438576599b4579666122871212559848e9c2849b46a1b436c244b25)) (k 8 18 0xbb29c23b3d134616866ac3155091791cb1a7d01e52f5d95e59c548a7c989595294f49ea3ba50945596e3bcb327d3b1f49b475761d2bb0d747576539e5161868e9aebb29d2e3a58f15369156344d59463957272b29ca4b1d2ca8a957091096556d6351d308712ccab4762a7d72827b0d2735d1d4248e9345d98f151768ec9455b94aa690a38a851c264a147391466dca66a26a1e9169286836e52135293c9141165e28e122cab208b514f51716f29425593c8d3151568a9544a4694265e9e8bb32cb36d85b915472536b84114fa1466d70a3a1b44a28d211765b966691668b9f62aed))))
(br 112 (k 7 12 0xca3ea724913e14f5b6b35d665214d6527108a869351152f42cc31925e0488a2ba23c4a2a914479361d38c2424c2cd364998418f39ae87798f5daaa429aca45d98eed3889f3bcc722cb32bd4612e574bd6e79) (br 116 (br 52 (k 7 17 0x69a4c9723c43f4aa4893875a51c42ae5571908e523fa51897287b496d4695866bc64b1a7755ae823c3a38c850f1af5dc2899d76da2869ba92e51ca57b6a3d1a590a92acd569a2ae3951799b0cd743eca43c5592ca484a3a16e77b5d6d26657a1f5912e57adb2794e340b31f5ca8b2ec9724829a928766687a92c6a428b1e8e54854d494aa4d03bb95164b8458e229a6c14d16831f57629d7e75) (br 58 (k 5 10 0xb7176631dc9f15422d6e9782da2d062793e7929c29d173c8a24f8eebf0eeab) (k 8 22 0x8a16b9575084790d0b226c713551af71605853c8388c435191aa882a49169a10f22aa218831729c4074353c946ba0e2cea6ac8ab2e56a4932915e2fc772be523d0e2124729de7194954728aa1090d3c80e86a38d74550e21e871c28922aab2e50f224db442d174cce21e8aa24abb4d49653790d70f56d07ab695f273ce343c89229ae5496521eb1a5d15d4d50d3c8b8b1a388935d0f4554d525948a265099abb355b54d634f215e8cd742feba79729f410aaa3c8619aee5634619ae79948ba1e43cca45132d942a2b30fb57946834f8598ee714a42ecaf2cce21f73b9491428905264783343cb713f511252e5448f2a857a4c38a0c8f21ea8a5c492e838d74126baacb943c95657d44fa2508f09451adc7f2ec8a23c9321d663b86311e61acc921dcaa4d))) (br 52 (k 7 11 0x9b14b728a5b948a869293b4aaac9ac728aa5d0e529e7dd556d5765213dda3ac84398ce3f8ef4852e5945dca475728ed2aafc25c93077579865997e532525d7985990620cc72ccca20da653a2c329065fa5d6e79) (br 48 (k 7 14 0x3942fd0e4b8e5478fa4923aba8aa2fc8772aba4bca38688b191462fd4b4bdca124b323c8b09176519096396e1ca712eca32dcef14653b1c774b95e07d59a5e53abc639dd0e0c65995e639c4f328d260a7a591d90adcc31742bd663ea8d1679) (br 60 (k 8 19 0xb71c42ccc78c8712ba8bc667284d5c59b4ca711649a1a4ccc3434aa9e75da49711c50d0c6b20c5712ba1e96f4984861a7c9729c84a0653abd0d12eef2dc424e2519a6b31dcc712d4434cc75959113545cc7396cb1912a13a115d31d0d38ac2436924254934ca7b2e344fd3331eba18f55a495986de42568f88b9a69f2ccc79ca975d0ef31ebb552baca92753d595e6ab21090d56ba2acd463976cca5638da6e538861a129f3948b2ec3ea42af31c27c6257acd4627cb32ecbf1462d95e3b96645b0c6194e5d97e2da4f0b7989727684c2caf22e53cbd6f290bb29d3e0d35fa7d4627d865785d9c46730caf3b91622d175b8712dca763bb43289e4194e4585387e8b13d6e29d5e29d8e75) (k 8 14 0x5f9555765ea5b94552ca30b4d4953b5b55dc6843d3565575ca10e57b945f83a9f4d757a7c6995e61accc79c924188675919c8eb5d4749286d649aa1adeaba23c1290e490869f55d12865791348b9d4aeca5ca394772ac3590ebb2bcc72ac6423c9215e2518e552283bcb72cd475d14155539aeafc5d188819374e5414aeea23c7d24b2226f06a311fa8af2b2a52bf0c32dd465797681d2c53d1fa889a9ca5241eca8ecbdcb09))))))))))))
private theorem closedC3 : ClosedState 0 238 (0x10001004080000000000000000000000000, 0x1c4009444550000000000000000000000) :=
  (br 78 closedC3_1 (br 76 closedC3_2 closedC3_3))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,true),(112,false),(106,true),(148,false)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,false),(98,false),(102,false)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3.result

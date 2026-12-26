import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1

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
private theorem closedC1_1 : ClosedState 0 238 (0x805014000000000000000000000000000, 0xc0008000000000000000000000000000) :=
(br 138
(br 139 (k 4 7 0x48a56c718ecf2662e5216395e4bb0d1b) (k 8 17 0x9daca5216f2f42d29548a94ab2cf734c153795a541153594a5965b9296195e2d24fe525c9d4618aacbd1baeae28369af4cf1126089b28ccb30c949124a5535521689986aee353e13f2f47ee20d244952aed5571418a9488b56b91332c65c461ec7286639ae274b12a5962e49512a9d252a95c454d545497e61b5da60a942aa6ceaeb55635635c49143d4789c84aaa8e8792f48527282a3ca626a584f92594a8e87b0e6604da0c9127d4799afcab146c331d374a6168dbbcc4b4254a425c8c329d5dac897a7a63b0c2e586cf35c2e58e9097ad317a6bb2e22564c35ed4b4fcf71a665c468e111b4d549edc4a1aab59147b4ab3452d25496a5cd46161526bad49917a63a7ec3496762f4af2c4579638729c4bd8e8995e5e9ae8dad42f4b58885165e89b3a3ea84b542b0c5896ad6952bec96532b))
(br 136
(k 8 21 0x1a665ab49aa8463a94639a616b21b18ad2d4fb9c92b4ecfb32e7e27e87b0c1f4975e9aa4d93256b2cab1825297e55b5cfb27e5fb4d1748e66930c323d8e5f84e6669ea5291e2c4cde555658c32ddf631da6a721e27c44a72348f3210fb2b659721873d18689a4f297792169a7409f579732b558779ae4fa8c99a2c95a430f25691a2eaf14e23ca3215426a9215ab1d862969aa2caf27d3345df61065c94b21244af097a8656418859c9224e52b5cb1da615e4596e9d26596cf0b5639ae4393327f7918f25264bd69a76918af4d51734df71f067b4ccb958cb2fd2aa582b692c4972b4a52d329c94b2d7a27e97a6e93a3eaaae29f13f6191f5396a4f54999a4f2b292448f28fa7a91638aab1d574fd2f2573752c6392e5fa7e4193f2948ddf0b)
(br 144
(br 139 (k 6 14 0x4a42c5aec344cc718f03057a94a731cb52e49330e064d4c391936cf236499865e8a52e4912d44fca59efb05ac0d336794b58d8e5b97f1f) (br 148 (br 158 (k 5 12 0x2758d51495ad42dd3a5ad542c6aaa4ad2bc8c2a094e61b545d13a4a96b39) (k 8 22 0x15262c8755cef56b622a425215aa9cde42d4bd0e23aab4a913a89d0b336929e2b68ea49aad8e445494a2e8a91b45296e852d49d56895d251f23f5b282b7d4d5753cb1d0d37126a796e9bda71211a4a90a5296a4e9c4611e4411642cde6736d16a54962b6b13a5322274a92f6db9d18652537c4b3a0696aa74a92c461b622ead6ab952b2a7846ab485a4a720ada9ccc459526397b4314a5ece4619f7491ee69d1eab8d14a234a556b129c858b0cd332c5a986a3c4c5055a9cbeeab8513f51d134fa8227d5551d860a4a9214a0ad499a8e3be8755569434cc7fd88a0d55695673a527137d14e2c4d52f5862f4c391853cad960815b97e6194ead186bd2a5a634cc319e61ad4a914ebd7dd14aaa8a5649f555aace827cab29d865796e9d254a51667335)) (br 145 (k 7 15 0xf25ca74aea8a5ca9289172b12b29ce847d9865c96b972929ce342c44514cefa094e7d96b832c63aa1e6ba73791865a87d23d4ea2941515634717a355523486b986a0b5692448922eab12d4ba5c8e2274bd9ccf451d9e4bdae28ec377ccc13aaf1f6b12e4b56794e2b57a3e92f57ca733cb76985ab3daef7) (k 8 19 0x2e5792249d1a63dcb189996b70a35893a9c96a5c89290ab9254b53552640d331aad33eeee274b52e6d62ba58a24ae893391deb9528d335ccb5bb3cbbaba2e67a2d4b167b0c40cd3529452e9025b9430b96999e6bbec248be3ac0dee24ad340cfb8f9392bb492bb41496672f1eead9458f8b70d77da26f71ee92a8b5b2933d2567dc7e835f0b15e572288b22e449164e20d77dbdd5b1f71f09d5e6ab3397d64625ee8fa6647d332d5621a55952456a24b94e95d32aacdbc69a06f70bcd66aaa4955caa4b332aaa2a4b1f97a7b5312569a66818aab16a733c92ccd96256a72c5336194b15a5f92a3b97ad34cc5d5725696a589aa5e8d5778cf6bc0c69c4c2b5626794e99b0c448b234ab29c97acba0d1c5490f2a44964559706d2448e25c8b12e599928bd0d23c8d35ca767335))))
(br 146 (k 8 18 0xcb19e5c9862bcb530cb99fbed130af116498dab530c30d1636a8d9e6a98230cc12c5ae2e4c1698d76585ab3cd532cc140cac948cb225299d8589261f54ecb1965a96e49b5cbf126d3a493b4f6ba0b75892627d4ecb2fcd3a98a747c5b97265a24154656596e5fb7ab117ebfca66a544d34a4588fa4494ecb2d656a91ae1ee5265eab9592f47e964be669d86a972cf29c4f52f50ca586273290aece52b9da52f78992929d96c7142162cf3550f91a665f90f25f332ad2b18e94ced864b8a0a5ec72b4b52c4c130cbc8e2bf89894afe36ef2266394e52d2f2fcc767a3f17) (br 156 (k 7 16 0xa72d43dd7b89a3ec7274978c332cbd918cf3ee3e8dcad3f17e93a4644ccf61a365693aef26665a967d8286ba4a97252d4461cce56a39ee505334ed2b17acb3ee4e30d831825ebdc30d3a30d493acce4617e5b9f6f752e364cd3b48c639ae7bc0d1b19e5b9eefb8f86388a3ea849516e579869d2965335) (br 158 (k 7 14 0x1f669b5cb4a83552e46b8b13ecc35268e5cc6c2ad3b33cefb49725a4b93be36a4cad2f5642e4bf4c8d346d826ac7c26693a96d7a4ab25c94b526572309f5557a4fd6a1fd8d15454ef4bca9e7d987456a945505bd2e947554c0ad2b50ef8de369b29) (br 160 (k 7 12 0x12b554b0d24b92062e5a67dc7c5554781a567dc5c51656999496bc8ca888bd5565614c718e9fa2e56ad4b22d551185b39ee97d15654a95151565368550941a52a2355a58d146d2d57a24f555f589615656069329) (br 162 (k 7 17 0x1333ee4e8b8fb8fda41ef0f27d2b45d1f5891fa8d6458acaa8ac3491f615b6320c54d7a7798f550a730ca34bd59639f630da62c59e65cae16a38d33ee3e2569a9df591def7918c713e56c2d2b48c9fbee2f29) (br 164 (k 7 18 0x13aa92e413ad750d5599b05651835b2368bd1c53cfb93a568dd444e8d331dee46ea23533c5888bac68e7b8da679244cc3d56d62a89ee67974257333ed4f93a2e4ce46d5534b298531a369594edb44fd948bd55aa354ba3bd17266a79865393391a2e30d6b6d1a6b1aae93a2f555689f4ac58e163ecb593d5465ab4548d2d54285491a56a14b5246b7ac6b396e27cc73be4e8de345fab25891381a6ca55d) (k 8 15 0x47c60a9a65962a922e8d9173dd3a48d1746d620cb2f4f72fe66ada8eb154d84878b143d2fa391fb8ae493a568da3e5854d5c8d512754a3761d4d4499aa27b8699976b0b967aa73326669bee4ea385f9874717f3317e5bbde3640cfb33e2e2663f6909d99861cce56274c74acaf29b51679ee256d33ee3e5bd4b574679af339192b3ee2f5906bb3b99999a59f885ccc95a2e9d9df1b095c6d0b6acfed21966acaca93bcc718e54e76a225617ac377877ab6a6204bd2a5138bccc34cb5226c7a99df270812a65649ddf51aa8ad5549f2bcb513eb19aec70c35685eccd5149eaaef45c2d55a6bcfeca634b52c6b39aec7059204a9a887ddfd8f33e6691a372b0cf30e664ad47a8a4693a36ef0b5859ae8da8f3fa68551b42fcc730dae546565a5855b68eaab5430d3a5e9422754a715366b29))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x8005014000000000000000000000000000, 0x8c0008000000000000000000000000000) :=
(br 101
(br 133 (k 7 16 0x4ccbd31c99c0d2b256638c12a4539aa46b1cbd2b65e2b4a9039a9e5ec7358ba15a4c93b035252b1526a982aeb1d463049d2a4ad2d28caf52a152bd18254b1d7f310bf5492a9197a2ab6b33d439589faa5753058f1512f4ad3e17e2b4b3495a5195e8bd3558f11146a19622a4bd40c959f82a51999a76c2ae2a32fd8f1d) (k 8 16 0x49c54acb259aa3ab113f97a773313e5ba26bb48448d3ba4a56266b12ee6a454c39098ed7017b553ee6b2f09bcbd215653e2f5874728f23538a3cd5654751956ca4a8b515893528e99c8d770312b475259aa220eea72fcc724a9994e0af3594ea963a7c578f65718e4953e6315a0be25a9d825789f2bd8e6f978c726a978ad88a7e8e163494779a8962fa274749879484af1b48b2b4b1304bd6192b4c45ea6a8f15261abe46e304be0630c449f5274f916a313ea725461abc1af21459f6b74e8a313aaf2fcb74c93b26a6aa4a4ec851d26a8ca3b031494966a90a328aa768ea7c109324ea5562cf))
(br 103
(k 8 20 0x979f6b94753948c263594d5474f8da408af4a92b4c51d8188b164b530c6d2fc5c96a5fa7c959c8228b3174d46d2049aa66959869f92a6430d2b5251997a4648e2a16a52cbe428e85fa666a27d49b0881a549fab93527e9a1865dc0d2116a5fa545fa7e722428b2ec9f4764a2043aad2b2cd51d45489494a52558ea30d7619761763dad74b2fd2f8b845ae4bf30cbb244a32d4a5908265c649abca730c43ad4bf17f0b242bb28d3e28c8ba42b52fd024ad23099565517da3251ad4bf4a85c92a4894e52b8c215725796ac32ec5395e5d9224a9ec14ec32ed42a363c4445a468594622c81a429d089458533ba94a323e999f69f5d89f538bb639032ed5e29cbb2bc5395e99618c342c955fb545296a5098e1164d89bd8c9b319764d5252b3314bd0649aa7170b1458b12952a40c85f65188b284a347e46b7)
(br 107
(k 7 18 0x135525454942d6761aa8dc85252425fc462e1125a9524ec84b128d6e23aa94e5039182c5868dcd5112573b116b7a8aec7d88116b5dd465897f356181324ea8e6a58b0ebe24cc72fc95889194e54d49d1146e76378c1206bb30e4650d6b2ecd54451b8b8c33ee5f3305aced763be3643a5e0ef15ca921d4649b04538de49aee46f71252dc48553235d879162891a569465871516e43a4681a371f)
(br 125 (k 8 18 0x3daa47f274a322c51a7c4191644a8a8ea4b1715154a7353131514934be2e9da3aa9a72c14849aaf45b95a88809d44ea6a2b091728eb2a6669b4cd4256f71aca354cc511565396a9174753944582bb17a9c8b730576af0a93dc93519171eea6cc51d4e51151d0b24c81926a3608bd5a8bd5c8a6a8ca94f861c8354d7a5acbc9f578c128c9f5db8c8b93a5e92e40d475d853a74c12d4908b551e5e9f1825aaf5c69d9212dd255892b1ab1747616c3) (br 113 (br 97 (k 7 14 0x28e8b10e9088f21d6236a5e2b57e53c5c458db2b11d4d67222cb92b4bf14256aee229284d94e4795e4455a87132579e495a8699a2e91a4ab144d82ef14e136a724cb12b5824597e29c8d2b55e2bd6abd17a5391a4d9764b821471888851e5829b5c92f5a9711b48125e8f1c51350b1c13657cbd3223d7515f2f484bf88a4a2bd5a9f) (br 99 (k 7 15 0x7b44c9b232a4a8a8ac2c43d2c529264f89327d6a5c92fa9a9a4be8e8e89f9ac953908b5293627c9b5d95e2948d5391e205224a89b2bca723d7a45c8f1c5431126a88898aa4bf0a54d552578de5cc944da973329e5e11d4d5169294f53498a722e16a309b8b823d36292988b281ada572f3d8519528185840c748ed1d3542c4dc5d2612b97c954742d4f45d0ec1) (br 95 (k 7 14 0xbd3bd3517a9094b2ed1b9a8ef484bd88d1c539ec56a229f0b121c9aded5b126438976b2ed820f65db06ae28658c8735dad532ec49e62a1d6e4a22d8730575888a4a669aa23656245266a90ac51d8dc5c242a924517305533d94657841c5c9f2beb645d3f8da972f22e149a6cc5478d94945d4597a3e939278e8c149c31a2e2e97b2f8aa230b) (k 8 18 0x13e0f62b8f743a9c53a3d330f699a7e5e2a48b184a785a8c256ef23e169aa5e42c33aae979461ad9c459253ee2c92a937912f54e6aa286f4462a9ca3a49a8f5508726a21d524f136bd9788757d2324cef7b90b24d47311264c49328e162d8f645a3d4ec114f9a9038e9475e8bd37843d4c751bc932c51d14ebd918a911ebd4965e4fabc4bc9342d4628e361a4b14e49521697a8caf60ad424d1d4bc6f5794e0a153a8c4594eaf5eae411e4ba1cf709b53e6a92a3ab1608bd0bd262a960a1e8e0f698a2aa923688af64628d3ebb)))) (br 129 (k 7 16 0x137358a3cd5194856214e4f92ec14e4d54be661374ed338ca4695b05575142054927cbd53a572f13ad51ab1d85b0c42d824e498a729a96259cb11ac9b8ea26c1618a3aa28f44daabb25e4ecc1535432249ab552f9988ca4e95b05451472f354a19de3bdab1d8594742e3e276a1a6a85a8d76c7) (br 119 (k 8 17 0x4cc5b89354e2e11b5f9ec2957ead23cb731cc19d8c131e5613ec12b666bb26a5f97688a662ee56a30d590899a2a5dafcd516e6a97651b1e3b130c14cd4628dab2318298a3a3062a8885195a35667190a398c6c8d9ab1d1314dd831526f115f88aa3e8cb0415244a9e3aa2a3e8cb542ed6aae94f1163c2c9da3a899624e92118292ac5531825698e58d2c8ec4d23a39475954e1175398e2ed2c92a86b123b132fc13995a3a92cd54e2ecc163a6e29e46a39992b4cca1a4b232565fa4292a471124699c762a29ab0b044eb55334ac2caa8d35616097e102a7284bd2fdab3115a6ac7515159475155466e2cea3d0e4695c4616c3) (k 8 21 0x3d89649c5d6b22c9da8d4722e8e8a928e628ac2c1272145676a393b3dc4c475198d8a35e54f9c9175685e4695a4a99d9379aa8a9ca635d2174f494a1ace4fab63ba57176a86ac5c5294656aa49f5f823e86ad97e3bc5c92cac8baf49f60aec8589b918a69ab0b5fa9c45c53a3f230c191cac9f5d946af08f20c9b29d762fca7518a329d1f919214752330448d165aaf626b704dadca39da4a29aa1946c1146a2a2b2f3561615d6aa9e5ac853326692c7626c7))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 0 238 (0x20005014000000000000000000000000000, 0x88c0008000000000000000000000000000) :=
(br 99
(br 101 (k 6 15 0x2bb0b5048b40c1bc6340e5e859260793e916e324d0b4f90b40d764d96e55af5250ab24c9fa9e97a8e69a066f998e342cbb2435d3e85bb8d29474932ee4aa907d85849a8d4771a06c1) (br 91 (k 8 16 0x285063a88e55a6f1f1123ac544a5425491252aec6194b12c8b8de9528e7645d875ec9fced4b3585aa2ea1254bd142b916a8baa4a56d8a12d4a52a57628417cbc6196a41a7c8f4db8cb3045a4e3e1d4938a837a973b13fa59ac41a6dc62ba92a84b522ca516aa95dbbc0a13a8ce8ed0d258a92f4ec6124a8b8f86f1adc6d323a96a3245aba4e45ca3ab0a733b9291d48525565195a89f242248e213f2144aba96a94d5304bd254b5a088b2d4b1a73259489fa9f4b66d7313b50d1f870a5285764a9be2ef7) (br 106 (k 6 12 0x27296a669347c448a1294a92ee8e5055d53c61a984a489559f44a4fa931867626e2ef7119998c161aba45d5d4b5ee93c2c157474edee6195d85a3ed311d54c30cedee474a95da3e8ba5e96a3303) (br 96 (k 6 14 0x1534725b5509526ca3204bd2adee719a71d146548d25ea2e6195649cac0955a946e34cd262adef390b545dee81a7c225694e5465e97275) (br 136 (k 7 16 0x2f451956bb47c2849325c9f5c91e4892a5f8795448b23d4a26645a2ea12e445aa29f26d7a51b8c2f53f61aba5aa4e99c2c5d8bb24d6a23485174b524c9b5c89b2ad7a254ab3388ba8485936b947b6c38ca399aba92986d3) (k 8 22 0x5f96a54b8c5496b1522e5ac7c969154b63294c2c8a9de51d177b9c624cd3454f7a193b45c4755252a723dcd35cdc45c94b191867f478958eb1508f6d9571f3bc2452b549865a972e30a52e5c6219788eaa4c32fcb52e4752952b2453906f24d525a94a8f158f738c7515329454585c72f50c2a4a57187f7b8a95da3c6a2ecb32ac9110aa11392e50ab51f8476a2baa5a90ac2a907f5494a8f2492916b152ec23d525cb8cd325e55986ef156f7298b92fcab2cc91102b5294ba1c64f9a65d88f49aa49b2ccab2447b91249a662153994976a5282719b677ad47b8a5575a6a1338ab244b5284e32509327c7ba868ba982fd6f53e72f79d85097aef34d860b396bbd37859410bf53e76f749e4a2e429ebd2e4de43b8c4893e959c70b2265ea3))))))
(br 95
(br 123 (k 8 17 0x11b3e96a264c128cb7599535316e22a92a7cbd9da173f15958d5757cb55b88b1f5332d6764ecb5a99150faa1cee8e166aaa2c7d4ccb58e8b725339356824e5412ce4b2116a2dd5351c4e4c12eef296ced2927694e748ea538b2c8912ec6a98355238aaced531774724aaaa4c6aa7cfa27cab2dd4714729598b751c51d273ba18d530616ef05555b2950499a18aedc5214b44eef36150529928a0c9555475824a5ab17) (br 105 (k 5 9 0x4846d96654a43154a46d9530b052a7e7e9b8a56daec15a4ca7ca99f93b5ae42e3) (br 119 (br 89 (k 5 11 0x9945cb75498248ac50b2366a8f65ba4ca315a60946bb) (br 161 (k 4 7 0x9342c4a6f22091db0972b109156a3660946bb) (br 62 (k 7 15 0x4e4712a2ace444a69e9cb0b191274f922a3a725dde4a0a724a539506f22ed334b5154a5414e64bc122a24f5bc8915148b2eca32c29875dd1721d27b992f1465d92f5761d7751d1721d27bcebc5dd4721d2745fb2ad91749c94a2a71176b8a73c1ce9292a499c890b2168aa52715470a10471bf939575214a515bc94d4b55d0c171977398ce2c88a72609ab55) (k 8 19 0x4445cb8d29183151aa60ac4bb17254911aca722b4d52f4a99484e53d505825e952e34a494c2d1525290ac4bbbc939153290972d4bd304a971a524856285a2a5dde7822e4a9223594e5290b52448ca82c12f4a9719628591b8aa525dde75e5c56324424dc694ce4bb2caa8976859622c6528ad573a2a488d64c6aa2b2a673917a54ca444541485c658a5285a2a5dde716590a98eac65052249e8e30ea5a82e34a6725d8851d499a4e9f97677176710c22b8ea3fa2a859265d97eaa47)))) (k 8 19 0x2ed533f54c2656218657532b14ba1625d2611b478f6b11f4954e491264a52e4fe42847ac50b24c914591f27e9342c4cac56a475174a44de3693925658592556e4cac50b548a90c258952529221231f38ab48f8f694c6c569223e96b115db6c9ba8e4585da5e9f216a99f8a32eea624cb75545ba371f2223ea368fcdd27909554855311c5baab3f1f48dcbc5d8fb372364592f549771f1414750b9f98d97a3db6276971fcc104796f3f49ef2cea3f2544493cbe2ee3))))
(br 123 (k 8 15 0x24685a2ec11f648d3b4e51977a7e16b254662e305194749f14260ce454ab57ab74dc2a69da8e722a56e8d8ef4acbd2a48ba3a5e952b728d82e30de778a523aa15b8b722e724657547561535395685bd3d95574fb8d91717228d529cc9492a2f190ef3ec5582bb1472dd3b24aaec8d0b9f8b31f69cadc4a67291ab40f74f57d1f4fd6e51d0ca0c9642304a3a469dc944fe464fa7739958ad0ab8eb0606d30a97d93626d4612345c84448b23691d27f2d4a5531722f2b33ab8a7c27e764b62f035d892c84b74ad5627aaca829c8fb45e52bb5e88badd59608a9a469ca8c9d305177792127d2b23b03152aca52bd08b505259092517e7eb7305a6d5) (br 119 (br 106 (k 5 11 0x50956818871dd4660b0cb12f4a925258a8e8fadc91) (k 8 20 0x8749c85b048d8f65a94642cb12fa9d60acc7190b24eb1aae2d87751a064bb8d82ab09c93e9712f71a8d1b60adc4f9255588cad2892c4a9124a35b94f504b54cd8759c306764fa16971834716aa0add175eaec559525a96e4a48baa48ba8433929225194ba8e4952d8b847ce5253bab4478f694c6c45a4a5a93d4e4ee33a2f1108ba78a12c5212964a112ad27ca52f6824862e25d6ab75db6c4bccebb92f438ee2ceb9b0e6714769cce37b0ebb8ee8f50cb70ad4e52b4384790eb55a5215ae8e8b8b55bd2c8b8ef7b121918b621c8f51d17a5dbd16ab94d22d250fe3ba2ec1998a589d2b8ee52d8733a2f1115745e227b2ae232c3a3d67338fe8b833a848f3bab44f93ac108927c9d304da24844a74b19096ab75d8af8cea1d5d672dc8711515b0b438bb48d6f4b09b0bcde3f8ef33518c14be06c3)) (k 8 19 0x1525697ad314755da73f42d531a70316a5cb8c55d7b4849bc457697b6c6aa5e1114faedf685892a22c32b49f718475294955a4fd3388aec56a22bd6dc5ccb0b528dc62825a99f1fc9296b5716b3f2231b8f957495112233f4b62edb5d97224f17609aa0ab9b5212d57611e4faeef68da5edb22c9691638e7f1752cb3618bd03fb6cb34ca74a922cbb6588fab7212cd2f1212532d5dc5d272ae8fb6df62ec948a39b53a8a8a1295764549223ea122ab9275471773f3fb6c4e9769f892a913e9c8feb30de459f6bd28c94a4a8a9c636c6d92a5995b186ae9c9ab414eca0ab2a3a76caaf28b4449dbec5054a88953258f9860fe5da3a9ebecc39bc845ea7e454e328cbd97d75a6b7)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 0 238 (0x5014000000000000000000000000000, 0x288c0008000000000000000000000000000) :=
(br 129
(br 144
(br 101 (k 6 14 0x51d62d756c9727c5acafa3a72a715750daf3310e3daec246bb4d5ae578d730ecf3738c38caf5396299cbc48d2b50d2751c93cd52f4e85d084448d22cab2a49248ea8297b5562cf1334f5525d9aac7) (br 106 (k 7 20 0x23c9756cfa45ad616539a0a662767d505339b93e2d69cd05375789ba769ac6d433dd338b9418f8a0bdcaf69aecef1223788f1655b50d2b458591ad4628245a7445a82d3599561063b9ae8b45cb35788b9169d0714ea448d07224a9576cf12645d5e558791258d5291754b1c5d88f47caf2adee5891f505a659af451c9f2bc97a2f334f4478e2cf4e97ac3) (k 8 17 0x24edb33c4b98e6ba6e93ced53475351354ed1dd08b51647bae6f22f4b9c68bb2ccb52e4c34ea7b390bb5c6820897ba7b416ba728e8cf4f6477519e4b93e53923579864d51d638c34d523778c793dac3de76a9a6a8e85e972f71765596a5c9869d4f6735711f3de863dc9f2bd1f699de11d448b28ca7254aaebb2d5ae4cd86ad0a3589525e85297acdaf655d1c9f476ea16a5e9864e99e7b9c68f9c848aaa8ede4752245eac4ba184752745c98689388c72e4d32c45898e57972cf29e34ec657c7d3330cf60a35492ac72d4c3428bd2c4ef30cb556cbc30cb356ce38ba7a8f8a99862b471a3aec9ccf51f6b9394f44752fa78713e871aee2e5a93747d72db27691b5c857b9df1b)))
(br 140
(br 101 (k 6 11 0x27ea3adeb2a9c2768ebcadeb2ac4bb04ca448b2eca35892b50d3f51c9fc2d3acf4dcbac9c859aac7) (br 141 (k 5 10 0x1765c97af71c66d9a66b9162e53261cd46d9c68f9a661c2c6b9473b) (br 106 (k 6 10 0x4d4bd2162ccaf2ad9e2ed2c85a2e9aab28709d2bd9e26a612258e9509aa3ab32bcc36797633cbb4dcc785a8c28e95a74a36795e5e94522d335d8cf5957945cc147c9accdaeb1) (k 8 19 0x2ae4ba4ecf2e4bd31d373dc5da7663a3a99b5c5d97a698f74ec2d4bd7bc2e9aad0b34e9ae6d869b6d725a9861ee99c8c4eacb351af3b5188eaecb334cef35cc34ed5b391ae6351d478d74752751895a6f5d595311ae958c3b1a8ea5cd51dab9332f36931c3696a63a4e8f2967b23a93a8cb2a6238d3b53d179aa3b57d393557438e6a4d66256535aed5f3a267654b535474aeaca9888faed474ae6a8ed5f262cb1d5752dc48b6ab3350d79ad75494c51d0e34dd8b59d1ebc8d331cbb988c73e9593ddaf61bf91d4b6ea4d52335d173dd2725671a664ed0b779ae8fa2e93d5ed64b53548cf716abccfc779c7372bd2726aa3acad735a7b9c6c7a6845deebb28cab2bc95b1c9db5cd3a194d0c24ccc3b28eb1d07d2754f7ba97354ee72c1))))
(br 142
(br 156 (k 8 16 0x9ad7d5751c71c9c5a869af4b32ecd72d55a27cab48d2f6089552cfb285336a8c12d5331f24f611ee8f9761e46095a4d12fbc984b4af2752d6a0a5b5125ba1378591146d254ba614c2cbc308ea95a38308253a8ad2e4a3855445692250cb5b625ac2d8541185515b66b4f15abc9655e4755452a304b5cc91f3bd7b311766d95749d463bd1f33cbbbaa974323631daa2d5821b4b54c8d23c855cdb791824aaf38d1266ada460c9136db54dd689350cd8b372f46cc132c9991661b557a3bcc73dc919b66727e8da4d43356e33d) (br 92 (k 5 10 0x31cc31ee9ed8451d0c9e93d51eaa9ab124f6f215a99986db1745ed1d35a8cbc8b9df1b) (br 180 (k 8 17 0x13d05d6095a679aa65a5599615711141b5826a963350fa4690a10425368ca3dca352c9a354368624cb067a1966d196ca28c99354c158aa436ae29a845d82659aa5a9b465a64651327d214a1548e4c2afa9a84eeea12d44264cb3691a329b73d594b154924639f66b9172c586296a0dad350aa4acf5556a95a1625db5caf31ccf658a932eea32cc34d63626695a7aa9a6a2458844bdd4b4f45d2c6ae18e67cf5556a8bda68a0a66c74fc5db5ccf658db56c5d9ae6dbdd173be3669) (k 8 20 0x155b5a4615503716143535159517b89b4c28da469234115e56adab2a542d5615c585b2912535614cd1f2cb355544b4b56a56244d0531cca6425e608dade8aaba96b3db0b4a9aa5a555656a49aaab61cc96126a1968dcf555b0ea7020853ee75b55b4aaa8761182568b328ecb2ed1f7d91655c7b28c85584ef2ecad36ccb4be67a9a897d5d55513312d4460cf43054d2b6a2bae66626644cf5351dc92d535815f57147c55d1b98ae365060cbccb53b2a2edf645d443bcdb2bccb31ea2a6a2712a91866595a5896a2f4ef35cb525e4cd176ab1c2b4d5368ca3eaec42d3d254a353976cb0cb3e8cb4cac55232cb13542d68298a64b205d4fc254f6e25892a32cc754d4458d051228ca8d34351748526431c508fabd2c495666a2d517661c6cf379))))
(br 154 (k 8 16 0x564a7a926ab3d3f4dcef4bc575765e8a95258297bdcac972a4cf4524c16bccc4ad6d585497ba673927238834e5e9eae4b12ccd74c855aa6a3a4757246a3ce429cab638abbda672f608a913d2f942a8d64a8943396ac7c182d72e53991c9c3bc719b66bda4a31ee5cd7516272c12e4cb4c85d966f7246578f6d77d82c499b4a924ea72d761c6c57aaa63a92549725e98635cc331c47d762ed665798ef70f72bd76639af4352c61cbd8229e8fa86cf2bc9d942a1b5c50d4f47d765794931caf67bdca1a8eabd2d2f6a87baec50d9d1c5764c972db30c1834758b5e3717) (br 156 (k 6 14 0x1646d615470c14a8da5ecc43dd5b25e6b9ef3dae85ed76f2a4aeaa28569ee3498349176bd4f69ac485cbdc98d1c3f9231f09d246e2a4cf65b230f73be5e4c6771b) (br 158 (k 6 11 0x63aa56925ea6cac659455752b97a9adc897d76b323159124692a49997c7c2a54d47dae5dad295c6c9986d1655d2a5725d5614bd2746e925852f25ebfc7eb32d) (br 160 (k 5 10 0x608ad97c5d2b04ea6549aea8aa6c8c9795b1f0b0b54cb1ef4d4be469386ae24b95663e4be2f2d) (k 8 18 0x4dd2b50c8d996a1db4c4848db5ae9d45d5cd844accb4be464be3e8bd640e6f247eb2b48c24bc0f35915240bdc9560a5f1725f1f057aa4795d9af1bb286bac72345d7d25e91de44be468bd6569ae95996cc48b917ac917b092b15997c5c52e5f1f98d544bd5295a86968a957485b1b2d8d92f25e3f98e99cb63f512baa8b121aea395a996247ba9e7799e97a8f79186464c4b0a63230c158aa297d665a0a8c2d655484cab54735ef33193ad21aeb295331544891af795a6374d163a68d72bd2f8d8a7aaaa6a370b938abb046bc6d2f8b91b5ad2f5e44edd40d38d5749a2b4f730d364614da3a7e19f4d779ef2319e999ef2f217271ee77a5e85c6c655615ad3331daa978d7246371796d24635b52c712d0aa245e92aca9a15b4d4ac4bd52a4c8d1f15597c5e6345))))))))
(br 125
(br 133 (k 7 15 0xdb4b46da7e1966ad2497cfe6295c9c6a996cf13130daa33ce330e5ea1c5c34d316aa5f1f2aea6a8667997411319399e4be3f3d1ee30ccf97a861ee53a3ebb2acb333cc36a8f751997290d57ba3e6795749e2e6da8665c746d9c613e4acfd1d116999772b16665b6d9f11) (br 141 (k 8 14 0x23c5771af4c132cc30bb4be6a2ec934a57a45861b8d3d4a64259adc588b7305c65ea7e95c9c4856f1f27ea58bd12d588f2a5aee8e30cd59492f24258a5ec32f5c63055f1724222e9aadcb530e529982665ebfcd53f4acc3484618b730e53175889aac521147439354852b37848b552123cc18b935484a12748f21ca35b94f2bc8f55aa45b9568b5db5c958b72ed1d8b89aa8c23ca394a3a9aaec5d95ab75e847c8122e6ab73048eaf52b25e5dc5daa246bb305aef7) (br 139 (k 8 20 0x91474ad51d1f1866d891679af3f19e6b871cfd6b50d2e6719e60ab6b2a8e8f8db9fd8c12ee335e7e1af3fb2a3e948dbb19cc3559e6d9ae8b1ae0b5929aacf2f4d7305174b29661a5e88a4a9f97a25ea1a64b7a7e4bcc3a5c44445164a9236dadd9e22236c9f97b3e3e60abc5b9294755a16a529665c95f2515f43172852ae57aaaa3a3ab767841aaa3a93ea5adc98a5e71c75824b417d063dae6919fd695140fe58aa48141a462d9364ed5cab96ecf6abdc5488f19c55d4b4851ecf16a5cb0c719285293aa2adca930cbda1808da2a961c5792a64258ca5314757a61d0d614b5255688fa9e9f91e6b8ba67d2c792965252996ac49a89154d239fa5a48d5350c591b4bdaba8af76a8515ee55d632515758cb5316085ed2c5b8776195a6b8795257b2188aec51d554747b8f24aa5ee32bd826a9b612f94adcc11cdaf27) (k 8 16 0x15aa5aff294e44e6529ed449c8d3718d32f65238d7b908afa5cbc18259abcd325dc64ad2353d5c38e5e4be534f2425eaed472533f4cc43aeaa5a422a6a3a5e9f698294b92f5a72121c955b8d32ec8f05ec85a6b725cc1718a71424c95a5bd3ab72cc48af4b56dc7c9f94ea3857cad2a2bcbb27a9792b3f4cc99a4b5d267494d53e27aac9e4458fe57a5491a1d660ea428f64e932af13ab313ab707224894ccd3f34895cfc4d5549120d32b502aabb572d47f5782ab12aed5c6d1fda645a66b96d88b27cb332a4be6a4fefa2e479204ea9d244952f2aca525cad44aa5e4fa9642cf27e27c8b48d4ea392951d26264c12d66613eaf22c3f95ea1a464d926619973f0712656b3367976d7))))
(br 133
(br 101
(k 8 16 0x2a48eacc5492e51af45993e9fd4c28d625eb6cb59b640aaea4a232b24e18c6f2ecb11824895233a4e589769f9f893a8c30a443eb4c4094ea95e8549fc264a7569364f952976dafc13ec12acb3234912ec97879524fa30af4286b09be7e29aae1e4dba3a4e97aa6664a5192248ea52958b18bf1d4ae8e1ec9f9389f2465ea9088cfe3a4f97695aae1e519a389f93a5ebd2228c8ce2ce56254894663ac15391d252bda0b1c15d5193ab16d927598732167e4b84e922b35d8b325daacf)
(br 161 (br 103 (k 7 14 0x4acbb474910c32d6ae23ab1a84a56392e439415557158d2b7b8b1903672468ee155d5c4b1848a0def2b54e9e31c954766ea302ccb17bcad635551d51a64948a8d5d3358e564a5234ae7e4ed4b17695ca523778c78f8c34ce6f110c745d2258d17418f74fe572f) (k 8 18 0x2362ee6edb1c74f51c1231b5f89497f2e55abf2144ba3c996dc5c4bcbc45d472ed1b25d7f1f28e47ce388854cac756088f4bce3519aac705daaec3304bd69ccec3848a2cbb5faee1b660aece311d47b0c51926bf9b860aecc3176bf8b945146978a356a22bf2e4ab1295191e97a224a4a92e51156af4244ad5f956d53052e2ee8e2b483244598e66d9873f17e559465c9aa60c6d0e22a2ee52126b923491254bd2a63aa30b361aba5ac448e9223ab54958eac163bbc4ed41455298ba7e3057623cbf5ea5622c41d4d2b518569525da57294b5de23cad30496a52bf5991b2b47790e599195151e16b2948d374c52d56aec5dae5b612f4ce56a33543ab058ef7)) (br 141 (k 8 16 0x61b6c4dd4771aa6998ad61cfc8aa3a948bf9894953c2ccad2ee9e99a6ea4cc5b71713f28cb1a6661b6d7f2f1494fd7e1c652567b1966a9afdb651957270fa998db2cd3228d86d31476d9a71f05a95258c75630a3b3ab57e5585eab421d175fc75664ccad45c2cd3756afdb611d2c8d63aafd7223a56922bf6a8ad609334f4b545c25cf625d375193747d5a5751747b6c1ed2e8ba6ebf30576ef0a7a8ec5a4e4dae2aeacc2e4b12d63a4cd3bb192d4dd5aef23abd262a7c5d7e182ef116bd45d762cc475474f69e9baedb6f7) (br 106 (k 8 14 0x2ccad0ee1232f17c7f4fd4e47966c7060a552f53c7c52966122ad2cd7abf06996251cacbb4756608b28e56b358c914a8970a5475625faec918b8b329cab2248d1d51d14e96a44bb17648a958ecf23a56a8e25f331338ea8c8ea9288a457e609562c4ab2cd9e2ae4ae662b696a322d3f3058647c9ea5f2b2aaa39d44a912509531d2229163bbcbcac22a6a229f334bd3f27f2b17e56976a7cde525954da495553e8a2ec44da5792646399e5da9e5fca67a23a8bb1ccf22ebf2b4bb98895a528bb1ccf2c48baee5af7) (br 136 (k 8 20 0x34c30d5d5e9662aa8ec9d372edb6bf0bb5fa4e29da71f1339b89ba3e7e93899d452f58c4d94f3f49e564bd7e29e3e16733112559424692252972a75742848d2e54ec369b1c4acc314e6f51d5d22d8e23c9731e4e8fb8c5f84eb0cc10675ae3a97a52bf17ebb25e7e2eede5185ea7e60b0c8cad4a763897b1cbb28ec646523ae84ad1d61a8cc725ca3dad792574f0855cad461aa73fab863cbd3d27b1f1764e98f2928f23a5863d552b25659cf49ecdd1d48c5e92a4eca62aef04946502204e234869428bb2cc615764094e599e42ba5ad46b3996246914d4f656b1aaa41999615772930ab8abb6950851aed122d5222528ea32b54a84f88ca05228ea56b54c851a4eb32ac41a5659b0c750f25190ebb4e93d2a2a6e641b6b24bd2bb797f712b25fa5f8510b495c895a045191f492475d2554acf) (br 96 (k 8 18 0x12b47c27d1f53accbb069d867eaea9297afd1730c2fd3eb8ac693a3e4be563a92b8e897cac75475c6c713153d3f8ea4624f318ba56a4a8a2c31d9eaea474bd48d3731d4d5d63245cc78a94d26e95c65414f515b58a6acf2b4cd372a2b0c75455053d26e91c56ae14748e62bcb4e5ef7256575494b495d3495a478914d96a6691a3f7f5d499dac2ce6696a6f610a3619c663a572f8ca829e9472eca2c5d2d48c96a474d28e4fcbe6228f314653f2b2a39733d4dd2d48c9bd5ca8ae32b0ab4cc833de8e95cbe2aef) (br 151 (k 8 19 0x2d552348b3314f52d13f1917a910d32753e27d464652db885eaa5592e469aaa8e25c7f31caaa8cea25aa91e51948d8428d274fae24a531aaa8e16b195053d4891995d342f71230cd341a8e4652261c4f20e56491465251741a8e4b522536565d02db1d27718e6919064d95631c9d25d86284ab2f4c3699611b68325a910a9b0a9a9f28a2e919a6cad466713eaa8b5a39222f47798e5eabb5520c9128a8acad46711462f4d3418c72752734c9996aa34f9191632d488cf2e4c7959ec558a32ad4a4a8c72ac2fd4e99b4d5236cc75a93a256a32d48d275860b2b8a935520d194ad7285232a6a8aa0a7a98a5a5294e559274fce328d7e4ad7213f4e9fc95a8c8ba5d86172db27cab30d2b69a645f956719ee0a71d5b69fafd2b2f5a6129465dea334d86ad) (k 6 13 0x27f2938c26566256db2a4b35d8b313f16652a95f9294757af723a969294745d4b4526528ea32a321d865a9724a52d2ce59c657e28b29504b9525195ebbc1524cb6d3f1b6a092296d257e5c97b27))))))))
(br 123
(br 166 (k 0 0 0x0) (br 156 (k 0 0 0x0) (br 140 (k 7 13 0x24a5bd15211de5196f5911b6b9225e93e565254c6572f24a8d85eb6d2334d1b97d1c2dd4fa1a3697a4b290c15d8b71535d9dec116ecf9194331ccf9985da8e8ea56c123d4311d60a644ad1d6094756d4950d7f25719251625baecbd16511ab29634358576ad6d88e95adb4ae5f17) (br 141 (k 8 16 0xb53044951f2d5b677982d723aa3a76bf1699e8f25ca52bd0b351c755b891474a99353d94a2b51d4996eb35f91d2cc51d0651d494c5212c52d569254cd2d455224ee3abf71847ac4a92e4ad1c4a50b7ab824cd51db4b048d5d96948515474284712b565a1a6b291294d6d32b2eab09829ad257a256a797ebb6a91d4ac378cdabe3bd3d3b52dde57830a0d6e244a7dc4b4aae48ecca1e7492e1cbfa9e5347aedb717) (br 139 (br 109 (k 7 18 0x11d20cb933c1d45891254972830ea2eaef1214a5ca0c44aecb2d1ce21072147d270a55da83314b6ea286bb312b2d1ed68e93549c54ab3314b51db088331cbd4765eb712916a63a0ca1d1d1d5ba149792295a6420cb35a95e08fb1a0d8e3aa3a2165629ca11235792e539295086d31d2154a3d772512f94a3a474a2a5a54aca1d565a4a6294c95610b5a487b2c48d909652c6522a48d98d0d76ad) (k 8 15 0x2b63bd1fb18c131926a98cdcc46a97e51f5e2d35d4d545cda83214568624ac11575752d41b5ea5b5656bb0bd08fa1a568fb5492a6a98b05772317e31d1d6099f334bc5d8a9177295fa6210ebb47498ab6a9a76a1b1c548a9a1afd6e28eaed5d8951555177750bb54a8aaed8458d5551d2bab8aba8abb51d2bbf8bb51d2bb58a2aed5551ec33525715475822cd474752b2d62a5492e6762cc5bad916bf1625a95a5c94a1b54560aec8d1ab2352b548a95a97260b1e4a09f4756e95b1c50d8e53a3cad2648e95a95b065ee3)) (k 7 14 0x246a79331f0db4ee4e95a4651d1f48d6e4cd0c95a468e9234c51db0b04bca625c64648e8e2424690ab9244b12d46da6682505234ae53250bd2e5466093216e57a7ec133cbd9185ba7f234da869d8b12e4af1723bad5374aca1aa64892a5ab1c5baf463b5db60f6478a75baa49933c9d18e31c9954b0495a4249552b92f5a60b75496a5cb1c14f535196ebd2aa5ea7e4c6568eb05c72f))))))
(br 139
(br 136 (br 113 (k 7 16 0x25f555bd2958c4d53a4895a5e97e13725ec6c3ae4912558f212521234eaeabb33cbf244952b4bd31e43571434ad16a3856c849559cdb4bec6525214570e1b6b9284a52ccad2ed3a4bd83331434d53b166aa339222f52956a8e95c9c9585c97adb2542c97234b1261afc95cbe928a8b92f5359085094a5faee531b) (k 8 16 0x4cd3b4ad1b30c112ad2d6422957ebb26aa5a7e29c508fa5a97abb1764aa2429d375da569d9493714397a4e9da569bd544ea6e9fca5258a85be42bb1655dd2d572ca46cfe3e176bf176d799b6c9598614e5dad457ae499a85b6c72464dd334a4a491f4ccf62848a50d734ccb32bddc24d6a4892a484811d5954e943890d7244579f9494d64e554bba5a676509131a566b8a6418e631c9d25ee699cbdb64bcd561b3c22a5399ec326e965992bab850cad306569dd2c4ed3513a5697b29a5b6cbf13513b296d9254d5759dc85764ed2e33d1548d2b938b2a6a6ba572945636ef)) (k 8 19 0x11b60acc10ea7608c15b93ee315250a3638d82bb04b8fe999168346c60a5f1d2449f719365dafcab9435da669785eafd214bdc6c317519d2d5b9162a5292e52b92853cbcbf2551d60b1c71a4a24ee397b3ca18a1b05660b154a83234acc34a64a475315e4895a4b4adb298da5ed70fe579434b450d2a35d3aac9125c9c48e9066b8eab5a14589125d2f244ab375093da686bcab25cd842e4a98e9066bcbd6e20c4192295cbd320a2a34935d95e5997e5c96e2ecf642aa490ae22fd525ca52b11523893642972b52652b929255e51d4ad435a4a1a66a3838a4b43b2a5b290b52a4b7266862ed5d35e769fcc636db))
(br 119 (br 140 (k 6 13 0x18ee336c9715e51a52b1c8d3f19e4ea8e495c72727251d29c59af2b0bd7196b1b3166ba36bb2b24e6ca9aa525396b1f1715164a90ab224449d3f919568d9b6d727c63a628dcae5e18f2fa3a5315) (br 141 (k 6 14 0x2fcd72452b1335f97a6bc745f97b291825c97a94c8c8a836d464892ee32249d08d6d94a5b9565faec5d9124ea528a9f69e24d7717edb2dd234592b23a8aafcd74c85c8d2bb2651f4556b11) (br 136 (br 145 (k 7 13 0x27abcab739139539c68fa52af0accf53751c8bb1af7150da57a425a922484b5244ce59c9157d2f3997765d67157474bcfe07553ce4914ad154a4cf2dd474b15e4d9264589d29c509ae4e94ecf4a5873f1c694a2b27) (k 8 17 0xa716b255d99e5eb6ca5a4a4cb8c339ae53855b0d5e48494a8f0e58ef630c8aa52539c667a8eae14ec351c67186cfa5871d5d4b47ce636d47186a3d2ccf3f8b194e6babc61a8f4b4583d9af5129c51ac6aba2b596449ccf4539865aac6274bd2d4ada8a2adb13a4896a528c32351d5689d244ad2948b3dc84142c35399e33a6e33e8f4b5d8b1aa2428f660aac9b1263a99e53a8c459869294ee327a2ad463daed8e26eaca96c3176db9fcac1578aa7ac3186cf959292f56333db652cb72e4db0b721d4e37af4cf17a5b97267d8dc629c26d8692b8d434ecb50c195a76ab6392e36d3b1872b9fcbc16acf252bf2f5b6518a5a76cf2f4bf5995b4ac2fdb615b5b3d89755a56a7182679f467aee6da2c5c97e4bd3b60a64639b667c95c727)) (k 7 16 0x25c9985e96a5c99e63b8cacccc1fd862e4795e99edb97861ca553564589525a97a5c98f2f958c32f4cf1ae95d0e46a32465c85ab6d2b38c9b29cab12d27c9d51b0c4bae65e12e4d946559872f5fa642c5324495291a8e28e58a66824ad232c65325044972a1a66c30ab1bd6b4194b4fe56e397822586d7157474ae46c1033c996d93ea34fcc710663a3a4fa7ee39788ea8e46b7)))) (k 8 18 0x2432b2ec93c4493a633722ab723a4bd1d30e22cf286264d331d33978b8a633b50523929631fc9749cb7aa6b1a969196328f4bb5923ca92159c91a972bc38db54ef28b12e6999e609f44593a6d9721ad765f9822cd8e4b8a567ccc4cdb69aa646da6a90c96231f25e9ba66938b749e2a26a94c463f1922293a3e4b97623f4f4cc116aec456ebb25db647cbb0dba7a664c916e3147244bb475b7155f88ab6c6d96f2f041b6cb38aafd862dc57a4b270ad305c65d8db8aafd9622abf49d1f0bb8aadda622430d4245a663e91a48894a84915aaec4948b4ccb328cbf2dc85549224a8915a9294ec55af1b)))))))
private theorem closedC1 : ClosedState 0 238 (0x5014000000000000000000000000000, 0xc0008000000000000000000000000000) :=
  (br 131 closedC1_1 (br 135 closedC1_2 (br 137 closedC1_3 closedC1_4)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x200005006000000000000000000000000000, 0x100c00184a0000000000000000000000000) :=
(br 154
(br 129 (k 7 14 0x45932928a31ed254e49953c7c9717a7192f2713f5d85492ebd2ed4e2eccd57c5c26539aead68b88fc956b45ca714ea35d8af66bdc5791721c45efe8f9eca35db5c35d1d92916979550ba9113a58b5d394c8245330b8bafc51e2e6b97ec3) (br 156 (k 0 0 0x0) (br 133 (br 76 (k 7 17 0x50cbf16e5898666d7ebfac62d251e1d711de8fa4e7f4bd064bc7f3bcbf21c262538717f714bc421fd712e32f178b8a53850ea98a5299934698a651a5f3725877ca5814c4274493a8db692c9713aca31fc5fcbc5f9d4cf5505d5f8a92cda65c4f75e99a2fec69108b25c91b49525556d59d3dc8a9a47c48cdd43c488f9fc93a3e53c0871a7b91596c22c661a66bf334b78c9ef4725e3363e939438b9eee5) (k 8 15 0x13f0f6972cabdafd27119b2a46ef0ef5d99af705d91d7b5fa4e2edde7b94c548733ded23dcef8c99c47d3f53a5e938b12f4cd25cb3778b7922bb335ee4927e25ccd77a4e5fd343d88b986b1344a52e57e93a3e266bb2e4cd2fcd17781be2e68aedee5d14a2757e7b92e619c42485b38987466c2a69273dd2f47cfe0e3693682cc87a19c71757466b4497b0eae27e8fd554725e8fb951dbd8aa9d51d75adc3448b29d3377a5e50cbb2ccb7345ee4dce393a3ea3)) (k 6 11 0xe594a56a4af451c448f2a4a52ef2bd6f4785891294a92ef1de8f2bd6ebb2622de5249692bda66cd))))
(br 142
(br 156 (k 4 10 0x12735c16f2938d3377a8e979339bc4cf7) (br 137 (k 6 14 0x224a92e42dda2619a72f1a62b5692e4b79fa6ebf092a9ebb45489abaee43a5e11271d3d33494b556869ccc5dc951e42834a2a48652bb38d6eef) (br 129 (k 6 14 0x38c1a3015492d85a8671c5c539c72715242af2568f25c8a942e2e34ce397a4ebf14e3582ad7317c8365d52a8a174f2bd7671bdc2a4a3d0c548f3515d986d7) (br 128 (k 8 16 0xdabb34c043a1b4b522fc95a62a7c487db8af445a94569665f9a6811754b69ab1344b0a7ab2ae2988bdaa50b3621488a30952458355854eb734ed20a750adca50bb34cbf11ab7249171f4e2a9347121524aafcd3429a4a6946428a69558d4b4856956e6254d214adb68b738cb330ef645e862629fa96a1c5e1669ca42631735d2f3def2205b92c73242cd3949e42a5765795a588494a4a524294ac4ad619a289) (k 8 22 0x13b4cd2b1524edde38d6ebb05acd19ea66a3a6ea1a5b616e5510ad0e7333105a94e21237425853d5d48534ae258da55207158481aaae250e625aea268aa712206f20e242aa4b13c95130ca8b453d4485e40d2d6aaad1a25a9c445ca730d79344892d6aa2aad11e46a2d4bb89287b116a2d4e22e8d356cc42d4e234d5b2b17e95986859493d2c4aa8d258da434ba258e65b9644bdad3894b579163515cc5444972548bb30c4497254a5298a5ab78b8a7a7f175385297a54946bb146a72149bab45d94eb117ab30d2b514e5aa2e5eadc4dd76b91523894a5197a5a8a32d56ed1778bd345179393d52d474dc8ba7aa3a5a29e6ebb7b84c53d9f9438ba4f2914a5852958da45694a58ae45b8ae56a9e53976585624cc56ad46245d3311e7f2eca7b2aa57f0b)))))
(br 148
(br 137 (k 7 17 0xa934c4f5554e4fecba8e71adc689a7272c69ea8e9c8b751d1e54eaa3e8b5abe97dec2dcad4e9635393a42bf189495391c437264ada3957338ee54e4eb382755293afc3d8d2bb43890d1d5759d1e286afaaea39a47b4849ea77532ab2f0b55f99ab15bc7c55d7e5b9a65ea662fcbd9c8bf13271adcbd34d5a2a757162a9d9c36aae90add7621e56ef) (br 133 (br 93 (k 6 12 0x1474f47bdc772cc56a9c45e9ea1add3f07b2b5338bafc1754d1c4ad146b7a787f1dcb73985bd3d9f2fbbc13fbeaa62f9c5892b56e5f94f1f) (k 8 22 0xa1c5ca7ade5257f273dc5f97a5899a6187f2871755cf70d352e9f2747d2f418775a5273dcb9acf2fb18b3a3f2f45c8fa5ebf17a66bbc5997af70985e9a4b117b45f0ea4a0c939ee5314693a7b2f109890c3419fc5315258e74b39dea4cbc5e0ea4914c8f1de7ba8c6997e5d17e7117e5496a61a147a2f4d311f4bd524eafcb1334939eeaba5eb52be5fb0c962dcb12f4c325e8f953779ee832c8abad299d9c93d251720ccf5516622e93827c5ec6835f99a61dfc284b52149ea5e99aadc45994626571114b1538a35e84b8715aa1ca55f8bf4cda64bca728d86ad29e30dc634e4e212b72869eaf49eb363e4bd6f52d3327f4f50e2e166a1af5eee529eb99c6274b2a9b3f5f8c350cb3186b7334d11334b93abf8b8d110e75afe3f01)) (br 128 (k 8 24 0xba4cc5c4b8e357cbd1f3dc2757e851315254d59499899485337194f2f4fd7e23c938f9ee559461024cafca35695e2f54d264a35891f59899a65ae1c54d28cad5d84cafd1f3dcaf2eda2a929e2eccd7b8b159459c5d5e9fa3e266b125a8ba8e31b0ccd6bd0c4cdee9fa3e5f9ae1fca34cd76668d761c6454e3e3d92e57986d31ae7b9694e47babe4c63e75d544594f2d08b388ba1aee56f4eb635329c99b65348b322ea3b8cbf189a795e5fb5c98a8f1f23fad3d81c4994e69e5faae9fb5d5f3dc674cdb296faaa5a56c7ea62c6732e64794e66a3e6ba0c39d4c6ba8ce397837e254d2b45fa2c4597e56a9c5fa65625253110659d0c71cbc4e97651b5d86b7) (br 123 (k 7 13 0x2dc7505f28cb17795ebb12b50f12625a23895a4caf4d70b32d56e1b53377a56162ad51ce54ad7a2865babe4c549779242845d494d25eaca6d29321286b55d85b926bb2862ccef1fd43a79ec5710677a572f68c5c5e9af19) (br 139 (k 7 16 0x1891895c55fa18d2899b49d789a3a67554c498a9ea5d34bf976a7abe2d343aaaae2ecbd3369a2d557a5a669fd945554d5968698a56c329e95cbc5a97a5d9ae2c6c0a4f495a52d4c5332d2af86935ec6988c49a4ad266daa4d0c5ae92b8aab4b3d8729766bd0d3f526ca624a1adc6bad3252b49915abd58a5e05adecff4328671add8715) (k 8 22 0x5dbbcbf35c9c91f25ca73bcd74aeaa13355b8b0a51d6d5a6fa9285fb5d631d4e52ed391ca5d9245317a5d9742dd126717e35c972ad6a69976712aea7a7e4e4bb5f9ae8fb29a451cd749c85aaa4a47c3ab5c9cc9c2ddae699767119a5d9aea3b295c5396eab9572de9e5c58f4ae8e2dcef6b85f97b7b6164e1aeabbbca1a3e77ded71b29ec5d94e2edde1ca5dc7d635b8a747d432bcef938534a94494e4953ab1adcbb6bd4c6bac69c96335d47a68a6b96624fdb1714854e54d5e67a95cbc50d516b92b97b0c72ae25d8830e6588be57aec3d962ad07b54d7a58caddea38e33bd432f3491caa3b4caaafea3b464e4fc2d4d23d962b72fc56b0dae544b3ae25cea677d54aa9de6bcae5f150a9595ae2fcbd34e4e2ed2b35dde5465f19))))))
(br 166
(br 139 (k 7 14 0x489766bee45d5c4750d1529ae812665daf418666b8cd784976524bb132c4952a4d8c594754cb4355858bb7bcc499a7614a5ec24591e42f4d74091aa92f25491a9998ad3012c42c972548f74c9492a6072d05a4925aaedef25) (k 8 17 0x4044066e4de0684afd2705d9874f2fd3f80b5c99962ef26e6b898d0cb7a79def728e4b67299a7a17aa90a75b94a57d894c8f2266bf345532d5445f95f2856ea8ce4c6a72a8cf4264a75f8eb28cad618a33ac916697b1980871cc4afc04f78191962d4f35c2dc4caa57e6bc044c56180d445b9865c97a4e5322fcefc3cf53384cbc6b97635dee55c2f8a6b98d63b9069b9c72f0cdaeaf268a66f715d29d6e9995d4e53366986d7808a7a9d7319a5996a61b5d272ed3338e1277c8c8ca62968a32628cd3c51cdc6197296b8e5e424b39c630ceb6cd9f5b54f9ba871916ab1a02aa955404bb9bcc4cf97b58e5ec888f2d5f9374be7e29e97cf4e32fc42549aa96e28cb7b1cc4b59a29bcb64e107315c4aacb498a4696c641fe629fa7ab8a6e8ca5a58aec96ab5de29ea3cdd634bd2d2ab314f5ef0b))
(br 94
(br 184 (k 7 15 0x2fc5bc7cf73bc2b4c4aa3558aa92545492e67a9ca432f151266329ca7b6522a8ca42212b6c7cf738e735f1ee525394f5013de5f5323e7b919525394f52197d1c5d515a495acc8f73bd32aea065ca3225f192e6429ca132308acdd2f50e92ae93faaa024bd4347e126640d4992d553155a5492e67b0b) (br 196 (k 7 14 0x13213261cbe033129e9dabb0912f49e13394648aa734925f210b78f9de7b91554453c04f797d4c5465e8ca72a4a434725ea3a6eb48a1aaa9dc56622ea4ccc4556636958602ae97d099b2d3e12a493190c5c97965555491e448976a92666222ea9524998083a97680cc61247e330b) (br 202 (k 7 14 0xb95a45d4c5a169d93b207622ad5b15b2d2555054eca9ec0551665c95485d6caa9a76b09a499b48809ca56d9693312a2b68b2d2495a77512a6a3a773d2569da7a49ba87796e989a6c2585314cc2453eca16365584b2903474eea212f42d5a59d95c56c6931924689a2f21) (br 208 (k 6 11 0x49cef0b2a32b78fa4e4e5ee77cec8fa4e7ba474713d84a0242599989318cc2c53d154cd4384b324cd3b5f5814c501aaa4317) (br 214 (k 7 12 0xaaa2a98dd4525094c519174d258d84b48f28c9c440aaa98ab48baaa8ca649b9198fa4e779ee455195265e3dc8a9ee8fcbea625f394f5155568e29cb530d33426462029895ab0d253d55498aaa8aa32998593b0d34957581424b4b9284b72a4cc62f65) (br 220 (k 6 10 0x3dcef27a9093d9c8b3a6301a4cbc778b749cf797d4c213394553d48484d265f4722a1df496761215b5126632584ad98c2c4254998a4317) (br 226 (k 6 15 0x4c5215b445692202b2d2612c0aaa425655245d5a4210e45198a437527a908f729cef2c6aaa02b71de979ecd3612aa302814c6caad33280b0284884d96628ca6489aa6a3a5f39) (k 8 17 0x405311516050309293991e41255145502a95a490aa2b49c5192daaaad39d2d22a280d7632ad584a4a128a89dda50924349466c24252127a9dda519d893148569664b0abb090b5b0d25195b969485191754061290a33492496155521465492e96d5573a4555548599464e2692423ca922ba8ad85b18c8aec655556ac484b0242662ccad245591604b1666aa8ca645a6628a972cc9014f5312629ea0355b0893a3f0945417647aa48d2446a2e8e331ba9694045ad4f1c45d54d3bb4a13314673a4bd53213474ee724e44ed239cabb09645815a5552129cad331202b4a629da471513b5a67319169406624053384c5d320a72d51798a2aa93529d9322eb02ccaa3090f745e0245509a39153dd0156d2426291d755a4cc650224e9fa669dd25815a55d465514f56365))))))))
(br 88 (br 190 (k 6 14 0x3dcef16ea7aae77afccd30ca4aa28ca432f27a92d9490a4b5f2422dd2735cf73be77530b72b5ae2dca95fa4e7b93d4865f4720290a4a8ac8d0b) (br 196 (k 6 16 0x465692eac3155755112fb08ba44ad3210ba54cb42a65a46a32991538a91f81a26a8c944ed5351e4a05ca44eb9ba4e9daa71540e92a891540e469789dd26024be3365) (k 8 18 0x16ea8a8654afc8ab5c80a331f3dcef11980a06464a98acbc4ee5aa4a428aa4b5f0d73dcef9dd4c6ba3e2a4b55f9ee5465f4727a30e2a24b192a55f4be07230bb7badaa4aaa80859224992a42ecc3a4a362a96c5c30cbf4be2a526320b9a48b234932751378b9765b0b0c32928caa33b8aa06809019e95140d015e5494f65e153696056118b49ec22dd5b49574524995a4b98a8bb49def254062f6509dc55214b501ba915b08ef465324550358501575554b55a9292d48525af91540d4925f3d5544662a89c96ca485151ae7b9df3ba9880b5d1f49c22cb55b95293afcf716e2495a4ccbe8e03bd5b374ed3349e9295893d24b95a6c3154055d5547bc852d8b9494bd01575554f41655a4ccb61795))) (k 7 14 0x1274bd612769785f96e5dc262e7b85fa0cd314954d555fa4454a92bb2b6173144c1ca5797526552bf0fe4895a51aecb4a924cb0e63012668590b4bd3b9893b51d0ba8c642ad275f9a66b8bf34d332ed1f35d273de76a992f35cf74068e91ce4819ee89a2f25)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x5006000080000000000000000000000, 0x2100c00184a0000000000000000000000000) :=
(br 156
(br 125 (k 6 13 0x48c28cb58fa4697a944ed418fd654d23ea1a76938a1639864e9ae23e7ba95a32925e9dab251c69c9d2f1a65a98f1f94869ca53b130d38fc7535) (k 8 19 0x127099294a10c7a38af27cd6ad8571ec9f53e4e19ceb51e5e77a2411e50cbc50c9d127f94852b1cbf2f5c614f284d19b8eb77ca5235dc4c97a7614a4ed04b92fc997185aa94bd24e594d249cf634469a64bda085f31d3f291a62fe7f3b02f6f6c99655553d949fd45275a6113092d58f2f89c7c18ea296751ced2f8f94b515855753f0bb514be5048b4358452cc5499183d93f29928a325e7f93bdc6897b59c8b2d53f31c63a263e25c8d294952d4bd16a4797a692b275a5a61a4aa10ea228724496a5e91ad15d85296a892e4ac98696a85c71d23e9d8f74ed7a49cbb89c65350264c33449f53d4794cdcbf4fd3b30a4a884a84995e9a32f8993b4bd23718a338d2f485197b868d0d6b28a90cec50677294bc1848d396aec695d51c8c485a64a52f2eeae4a58e9fc4e3f01))
(br 146
(br 132 (k 6 11 0x1ee5d9c72309f7bcbc8f9763de4618e4fbdc9d47e5ea51ae5d93e71a5e47dee759f651d632ee265954d5164729) (br 138 (k 7 16 0xb0ae31749d1f3bcf744d53119525766b973234bcb8df45c42120cad3953215a99469621ca992c7522ec81102ad2d4569ca99bc89f2b4992c6d22d4d11a272a6411289aec9f2653a6b96a58da4d2274ad23692274ad13e56a34b15cd0422c970fe9faecaf31e2e9d9d648dde52d453ad4338cef9794727c58aecd331dee31cd77d8a388156cbcbb3be2729) (k 8 17 0x2464d94ee508958ab42848359562a68b12d6823a844da4a9528e38e9634fd4594aec275ca5691ab9141296863989bb18ad2d4a52a5c6c7044a52a92d5063a976d102e55ab89063f927a3d063e14a54b1cbf71810e7f472b48b58caf49d6251c234a523d8e5fb8e9a5445694a349a3415348b917c4a46b114144890a25625914a3491758aa57655cd3052dc67e6884fd1b716255234aecb12a25cb8e3a10275a86549c658cbcbf3bca1a8f1f0812c6fa2ed1653130ef29d765997238d8e11d9facaa8a4eb118e93b8c77a8b2989c648eaaea398eb1a4e23e94b1c172f729d1f7295acd35e2efb)))
(br 151
(br 137 (k 8 18 0x14547d152c5194a40d646d5d2e5794555da6639d7711154b6825284bacf7194a3258ea48f9c658a328ae6c9494a58e343582f4cd85a5c6706d224a1516168ab4cc741868a9e9fad88cb1caf71d8c504a52f4758593a2649f1d4b10eabd8a9454f54d49e524fd278cd1ca291754ec63bea2265292c4752f62a1328b9867dca463a9f591c74d96d5427532548af14549dc63a912c725a7da4ea293ad39486997e9930cb58a9152c632ad02591a9e89ea98dc68b0ac7ace4299a54aa6490921b99c73ab8bf5167e48c6f13a66cfca2861a3ca11aeae973f85499a52c245295a5ed049fa8b1730d8e2f4a0b1ccd75c044051f2c5152d6ae30d152d517638b52ab173467e759a71d) (br 125 (k 6 13 0x4a49d2e2f7084aa2a2b0d4f6995713ea338e4f0b1ee518f749e1657c8c53da6a589497ae551e131f4851d0f742e8629696a8aaf619c717) (br 133 (k 8 17 0x564d11a335234b112d14e69c64abc7eb24052747ca5c666a27c59394ad4b5015552747e829908d62496a329ea02aae54b120293a3e8ccd5325111f115ac91f50ebb194caca34cd11331947e6a23cd134d1f312bca1315a0dc46691e68937698eb2d4a316ac78caaa53cbf38e4f4d2f65186198e68d9ca6d26aa2ae992144c90b55b897349c49ece214b153693551675cd49aae344d9c638e7f630e31442d49d1cd05321425d1d712be8a325d1942dc53e12e9ba8ceb31d3f808479068fb4ccd31dca163bda9e9393747eaea2b4c973dc26d865ab1d5b2909761ac6a18c72fdc631c9730dca49cf71437b8fed14193f80c5c25c29c7550d469f9271d4a34b9a763418d33dceb25cc72325914e75a384194e99234265a68ba96539ee63a3c97285ca2a4c729d5a31ca354602bd) (k 8 19 0x71a3f5b52ca7d8c7295b432c61524bab686bd08f29dca56b3458cb541b448fa4e9485ea3b1f17a6396a51da3430a75551d2d4755eb8dee5895b38d4b17a71d8cf725dde0a3619ae5ebbc7f49dd623a7295a6bd0c5798e530ad9fd973dcc7a194e5f9de6ba3e831cc6395ec317e6198e3fb8e2f1516327d469f84a53ba1ae2832528ca468f26ca728e93d3d1f27dee394d78b91775c240bf5fe7f5b50ca1ade7f1c628ae3a1b1cadabe2e8f9462bc8aa5c4c8a75489b47ca75192ebd09b47cbfd0e2ea9a12a0b1c9d22e91a32cd7b8cd30dd701))))
(br 161
(br 137 (k 8 20 0x1214ecaf0bb63d0b574eb264fbab8aeaeef6b18b1b3ebfa025dca5232538330eb1d1d5f372c75f1a6bf15194a774f053d415da8f292b523475d62a24e95ecca13294ed214b6aeb1bbc2be529da465ec7f22cad975abac6bb176c79081fd4f6395eabca5194ee131733ecd8fe57a6e27b2933e33ced1d6992d4dd9b34cab638ab2ec55a6ec72528eb4cb1abc7cbeacaa6844ae2871d45c95a8caf4a7d363a47c8ea3f218bcfc29f6554d412c55551d63948b12762f27) (br 133 (k 8 22 0x3fa5a6c6199b84a3c0c72d44f4592e13dd637a6e7e1d637a6cd62f9f65d929475195852d0cd2347cdc639d74705f419362ecd1252c7478fe1765c9a28326cb39fbdc65d7f17d1d0bebfcc463a973738cb39f894cfd1d4c56151c94e3d3747c5c459760d14191e59ca494d04a6cf5097b93f3de62a392951d352ce328ea474f1459aa129ba2a568831552e95538a9abb2a6ad94a5a51ca3919574fd2d8ebbc4e8ea0b523e7f1d51cfe5a52e474ad23b3751d4f75afc2d896d5c84e7d930be7791e3fcfd760831ec8fa790ebba588712d4f29f4b45891a6f5729f4b5190922cb562d8f1f) (br 125 (k 7 15 0x3dc2bc6f57e533716205d6b9a3293f94157c9c5698eaba6eaf9aea391f3b1ee0cd93896439866bdfcfea584195af718e61b8d47a794baf89d0d794ac47295af757c5c52e52718d72467f18ea59a68f12993a6e8babe2b1d25296929938d738e4709) (br 128 (k 8 20 0xff7f47a9e0668dcfead9c65d8d6aad945dac51d9f81ec8ba7a7e359060dc9fa0cc347aeec60e347a7e10ebea7a5c6711ebbab93f1768f17c72ad26b26d5e2bc4fdc77f27e57ab69b1425495a358d483252b2a9a52b3661a836919a56942e563c5c265ae35936eb14a4c8b2adaa0a9b6955d3f516528c9459a989234b19084395e3349d4dd5c439c6419fd2128e4657e76f70fe594b14767e23b3f5798e1768f20cb3ab8624d23d8993446f34d5fa988b2656329253410a0aed06b9890925a6afcec57557a0a5296c8c283575752dc48ba4ccd5ef1f) (br 132 (k 7 14 0x31c85264bf71ca42ee52a0bdc7ba7e1ca7ba8ea56248aaf54d98875534e50c71d6aa58d4d5d9ae3084e94a712a54d265cb65296abd045da8ec394c5c5062a4e84a5cabf7193b51def271d67183591af7142e323d762ed061c7172531f7291547daf23) (k 8 18 0x1271ae7196658c7f2fe8b1cac752d1e2b2bd2c458ca498c767e1625eaec9731ebe2646fdaf93a7e8b25254932975f85c91291a3c9b57c5c2b2bb2bcc755d3f8bc7c26ec3a52bb18657d5d4b8b8a391bbc5d9366ba4eeb0a0b94bb91a7e9d8b15063e099b291aa55154d0bb20d47348c2264a9275ca19957514f62249d46cd4ae8e59aa4f4126a27683211595057a4cc54284ea408831155b4e2bb3483d2d2aa9c4421a4ad2f4661c579265ca9394b58d15515271763a9ca58ce24c9a44195a33b284ab94832ee832922a5d561348e35295e23cad26cb366972b18bbdc48d1f17649cf64d51a49eca58c5def19))))))
(br 176
(k 8 16 0xe329c4c8a9275499aa5a9092d58bdc98a5a5253791c54919de7b8a3d8cb330e2f1d09f93a2a13a5dcd62e9e9715065a25a8bae4b8a2e58aa5598ec2c2b7354ec57c8d1d8ba170122a909f6475724b4b9c4b32476f2b488b8ff1d2c552101a0ab32d4cc4c2aa529af412f64e2f66296c24a29f6a88ada930b3ed3b96a46a0a7a14585a655998885c9d3b24e9f9eea49af234b612808eb3bc96a461a661a468f1ae6e2a6630b262f749e3246551424528ea4ccb53d49e2612d858c72be2e89ae438aa63b4d)
(br 181
(k 8 17 0x3dc187295955954d419ba8e1d72977c4c89c041a25eabc55b1e271f0892c6269385053b44c54b129df67b8f780c745cd06b1883405661df312fd1f4b4a7a929fab658ca5c689c5c1c659bde2e9ba4e49c972bdf7350ef9498e4a4c7525094067e8aa26a38a99c73f08f94c55135166e4fd4b51e6a27eb7cdd473de5a455474753f2272d8b89ad3d6f9384257a68a8c39946938fb89b1d3f0efa9b2651aee3f0b09fcdc47c65094d5314b42b5de5f98e2c6bfafce331cef9fab615a5da0272cfd5756cb7cb66f2985a7613729b0ea294f16abfadc2d1993893c2c51d3e47a9f1d4edf642c80a1763216a59f6ada0c2351d6397e5db8cb38b9294ed2d4dc94a8e9e92d85c9e274d)
(br 186
(k 8 18 0x16598a4e4c646bd26284a5aa51328bac438e12939d67da424de2a147699771f49e26425214b57347ceb24f2352c90a5b134062ea8d047b91553df64b62649d15564bd84cec49d1752555a0a2aa2a7a0992f63e63a2f414f6022029ea64b12955996c2c4fd2d4c537ac901cc8d1c4868c050b2c6f229cfb2d4d1103955c4ab25a93c5c7bcecb1549414ec9d90b712ac93acb17448b114a5ec2c3fa17135cc7459d4993abaa2aa2ac85646146a824cbdd0b575458b8266f2a08c258c2c58bee5a9e861e17274f53b2824ccb471a2e7b9af23849094f52d80927101529332d8993f4dd0144c2ec5da3e6e576630b4ee322f2a88a9b493744ab24b5518c95198c2c859c6a89ee8bc045c5199faa31317289bee3b4d)
(br 191
(br 166 (k 7 17 0x93d6c91850aaa47ca541297719b93fa4894cfd474dc40a8f2748e7a52d275a5515766a1ef2734d63575519898d575515e457697318cc2c475695767ea889dc5e8b0113794859c9d378ba769190b9894b5463afb13f8b9f64c54f35e4648e3229298c2cf738e4e24e98c2e7a9dc2428aa3c5d533be529da6e4fd3d4ed23809374a5278c838d0a5acfe3b13) (k 8 19 0x29e91a7f291234fd4589cdd272828ac7d3d1374fe2677a3f213dd313ec919f64f53f89a4f0924648e3e05794f418fa63237bc044fd23899d66b9de7da4f3b0aaa9e89d064284a7648e3e59545938549c4ad20252a658914e5daf4aed66624fca7a628fc8ceb1634fe2b5b2aa0cf634268a2768f1394c5c27f1f48c8fa4f09a08a5a9e52e6f5526e47e7f659489ba272948d278a8c5aef1f23f134dd0128f274567b0b17228f2948d2752d374c53b14e21040924b528652ac97235c490b22f01252610fb689ae8922ef738971187292ad174ed0a3dd0129c4b9ae892c43dd8e57ae4a956c7491893a5261a2f891868b9c48fa2e93a66162b685a3f1751cd77d9178e861ca5591eea8a178917485a660335))
(br 196
(br 171 (k 8 20 0xbf2beb7172b6e335d3748d1f0af4b54b8ba6eef0adcd5154751f4c48edcd294b441a3a9a9674b1c6b1cee2ea991522b1f34d1d91bdc23e8313254b9498a5a90ab62e2de8f95f158ebec17735505458ba8e2a3358f9551cab793f3558d4793a464a54548d279b8a5cd5274a5474de3a51c9f49c505296998e5dc7c77d24619f6aecde5a23c9f3be2b0b098a77218ba6e6b9d653d474edee246b9a53414b55151d534de3e23e9bcb51785c042c73747e2a26e77ca501476a2a6a8e0af8baa72925291c8537a2a762525cb0d5d47d411de99152589325cc5c8fa2a58bee5a2ab41515474b52193c4c555414062e8a9f645e2628b298f86bc7d13918aad04d751e4e9d8a2c8d3b2469d97a75c5e6309) (k 7 14 0x96a9717253374ec515412c7314b6172714f93a6e38d5b7bc8c93a6e98a5aa8c7491aba98a6e2a70b96a7693c6425298c9e9e4b54949d3b4dc96cc5358b90b919274b5518ebec8b8f79194735e4e9d9175053baaa330910b96aa3012469d929a39459b8a3ca52d4664f13))
(br 201 (br 166 (k 7 12 0xeb3bca5a7656c3fcc5ef1718e49e129dc651d1312af234ed5b8b9d7010a4ca5314d62e8ebec1f62cc9bad9c76f93a2e45d1d1674748dde16671c9d175f893b8cb32fcef9fc2c94a3a96a7648d3b7792d9f97e4fd3b6393d51d094664f13) (k 8 17 0x405136893144e2ea7ca4b90cd9497b0926a8e981545c95c834cc535b487ba2aa3c5d0144d0b4f6b21de8bc2d131870135d1594855abe9d9ae46d04aa8e5ce9af295661252c84cc5855b49dd554f27713135b491542d3d35eb2849696355556653b1ec9352267ba028ba2b291136065399252890b594b524d6d2a92629ed64acae494afa4693d55682acc278a7110b45ec64d493c2eaa48cf74551756c93c4e8e24f0b3ecf74551772844c4b2bda668c7c5793b1730cbf809ae990b50720eafa99236820391c55196a42bed054a31c699a263c2c0e5325a93a52d04719deced4c91b0e5242c75224f74063a852629d8ad9d6bda97174ed5547d238a84794b177d8b12a49928f595a59922ea8a4e77a8e9dca6264ecf73ad23099899ee91aa71f80889ca5014744fe528e8d396c7c8fc8c4b63ea49494fc9e16ad)) (br 206 (br 166 (k 7 16 0x15539498a6a42e52a5c5d3f0e556d5594cdd3b129505634d4b1cc6172712d85c8c16ab88c338e2ea0cdd5b2464fe6ec6d3d3185c749fa9e9894b8b9714766e29e9bc2e469da4e6bc644a66eaba4626f3f8b9ef010d79489ba8b294c54f859292bc5c9130b8ebec98a4e96a52809278c92d28329aac2445cef96a464749fc666e1d72d5a551514d331d3794a4f13) (br 66 (k 6 13 0x277554f95a728bb29282bea64aa9d48d2aaa0afaa510996a0290a82a2d64545411872945e161762a455294dd3b89a031d) (k 8 16 0x2428aa63691123794242d13a791345555405a329135505454b61689ae49497b092c68e872b1b294b61642df61a2beca5592a6024852d2829dca6264a62a12a2a8da2eca55920272a948d849c4509621c866ca4d284972202899f685d64392d2a91554762ea09a261ca4b92fa8aa5aaca53093888445d4134652bc92d485135ca123364bd642758668ca48ea268aae45ea6a94aa494ab2a091b09388d417aa09bcd194972848a89ae80d64892e429682486b36911d8b9a2a098729424e2492629a92d455131526697a5a8eb5541885c7c8fc24456e2b1c4d3e02b65e16beca509455ca4dc948d185c7c57c5cada7698bde026ba6494a6245d3747d238a8a5153157d81c6829da8ac6ca51d898f729c4ba64892a60228a53e6e4b68253e7f290da4a4b92a65a5474a5ac744a66e8fa2f0145616ad))) (br 166 (k 8 16 0x3acef1237197694891a967b14598a6a8d1235d972b17bc5c2628dcdaca589274ee13194753711d4c53b56c9fc8e2e7595b1664d9c6adc8c475c6a7cedef011667198e8b9ee232a2cdd233dc9bc9d3e5bca73f8b7a47372cce34785061298c5d1d48c51662394ad4756671c9c989c6a2cde9e4754b30ead8fea2c9c58e4f175f92731c8ea4e8bd3c59893b4cb3b3afc28abf4b98752d8ee30d338d53358b225a80ca4bb508972ed2334d1e45eab379f93f505094c53d4b498c7452d5353d3756eab2927e96a967b9472377c2ca0a469d9594a46195f2d29e57cd62e1ef2d5b54b49caf8e8a297ca29bc7f18e8f26ea78c793a7e16fb085c5cef96a7a4052d3be46147a292396c5ca3bbe524f52d545295149fc666e58c9e956ad9296065b5551e4f13) (br 86 (k 7 18 0x93d55672ceb675a969da63174dd2347c2c51d8bbdc57d278bbec5045d96345949298a9295065a2ecb18ec4c2cf1338ca162d319ba8e63a3e7b929224a95b5a55255f8bc042b68aa47452aa8ad2c77d2449eaadaa92b6a2b372ca8aada5daa6b1cfe5247d3748d518088b8ef61ca4528bb419684b98e5aca4a956454ae63b0b) (k 8 16 0x4c451605990698e91f4766aa0da4595694758d58cb1d561645cc380a265562b2910b4563acd93eb19af592e427496a94d72368214a80d05692969dd54d794ab30916a46889cb5214054152845513b392e9f20c85a2e8ab946691250974bcaa230d0baaafab6a94848c2184594253a349126899a509d6520723a8b22e92a50ca46914e8baa443ae29d9568ba26b90d2898ea14779ee35df625a98a9ea2ab71f8092d1558fa8e939df29898fb405139d8456533751cf748c9ea5a27f971fe531f25a94c9e1647c989d44c4fb4b52e939ee8323ee52469da63018b8cb95922ac6a3c2c51e3efb2168bc066a45d130d394a62968b13a90b47e6b5524e8f92d89a2a9f24e9da4624f0b8f9f65053b5153d84a2ae526e1a30b8f89aa7698a5caf8b9ef0135f6299))))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 0 238 (0x4000005006000000000000000000000000000, 0x2100c00184a0080000000000000000000000) :=
(br 138
(k 8 16 0x22c7154aecd12148930cb5012d8f29568bf214a30c7b290ac1ab4b52cd52214a34e9a2810ad214b330c89345025d0bf17ea4ab4853c8d21469d31d0231d12689d417630ab4c7448e2348ad5ca345a5456196a44d7e2fcb52045c96a9f16b7117e5a89f5cd1c2bd865c97e40ab4e5a0a64578af4fcad8b9f68991f07f50e2e8f894ae3174fd1f77a6689a3c28717479ec7ba8d765a9724bc4c95b1749d1f3bd7eb1)
(br 132
(k 7 16 0x1274bc4ed3e9c91f2e25f9572fa3a3c7b976518b1946729af334f4a39aef797d342e4c3a38ea9c87bcbe9a9905d8eb4d204a6a65ee8f9af231853446d3a8ba408bf2cc695499a1d53a1a25f8f49d1754a2fcc35a4d31154d1742fc7ab892bb4a72a51d50a152f73bcd32bcc32fc751524e89d1754a8f3d842aa47905c5ee7da8aa92958e669de61a045d18e529d546334b530c89afd3329)
(br 137
(br 76 (k 5 11 0x5043344f9ded12fe831f2d33d03f95e54afee293a82b10bf71a7b4d4cc7791f34e8a3be6729) (br 66 (k 6 13 0x31c272a5126752058e7797e8bca4449022fca93bcd38e840952c722cd318e753ac93516531f1339491a2e63ae31335f6529d) (br 61 (k 5 10 0x1661dd7725c8747bbc47afc0ee8f51d338ea5e2fcad94c7c25256abceba2a5a81c5d27) (br 56 (k 5 12 0x23cd14854a3923f891446920440d0417e8f8fa2f1d075204a514a8fa88a9344bf31e6729) (br 51 (k 6 13 0x25299b1cb530c9733425d125c952bb17666a4c8fb8c9d12e5fac44088154832aecd330d1a226826691f505724e85997f1f27529528bb30cbf0b94693654aa22ecc377d5c2ed125f97294d05628f) (k 8 19 0x2749338cb11292c4812a42e4a443570ea409634302c652bb335de15e43aeccd8f8a3c754d0ee4bcbd414a57e4fc6197ee323a5f99b1f4a62e1a6a0c7c52ca4e32ed8e8f10e4ba4e47cbb38d8e5f871a525cc5c66c7c0ae45ac5415d94a699022059aef1625c93a568b12b50252afc34d1a33481a0a523a94ac7478ac5d93a47c8ca525499494953570e541588d48e8bf47c505764595e61bbd62115215290238c3cca422a42a550477ac481568fc94a664b88d5d9c625cbf2e56219a5f8eb1f152e30d2a0a523aaec97a3e579deb1479248ba4e4090e4a53338cbb639622d543778871531f5f82fcbb8f8bb335df5713f8f894aeddf4721c2fccd8fa8e94c5c2a4ad40a8252b1d1e531422671d505723349f2e477aecbf5894a47c2328bb1d125fca4295217791abb11e8fb8c5dac55a5d))))))
(br 125 (k 6 11 0xf735d5b4ce468fb342bd729eb4c52d438eabea991da0a9a9db1c9e98ec30a72ac4cabc8572a56568a0a6a8ebdc8eb8d1f4a58e25d4318ea2ca44fd2ee3619af17) (br 129 (br 154 (k 8 18 0x1aea52bcb12e4c333411255b34d48ab5daa4d4ae4a1172571175cd051a0a7ded952ae3ea8a66b92725c98ea13a89f1437ba3ebb35cb08f2a4a32bf2e4c35883d2754a8f08f5c8691e5392e542224d730c792fcb9525195894a5d19a5c8bb2fc3ca32cd2729d23ea8a66b911a58aa4a54799c4e869508b98e9522e4c35048f529c421d8357d4d0fd175da5e6399a619ae13e4b94e6baecc730ccd519ec29c9f2bc8cb5d9a6989cc7d175f98699) (br 142 (k 8 23 0x2fd4134ce310258d5c15d0c54cbc0f2579a63bb1cd12fe3e10f1f35d175d8a7936c759caf35c54aedee718b930d628f1723e90220562528d4589a25c94a1b45516a812c4a5568fc4095247cbb18e6988ba828d1d576f738cb14792447d2fa88b9a6697d474ac4936699178c8d7a18c31d4a518e45986812d4b15694c1a4b1226e2cc902729a25d23e5f86b624c35c9a230d195893352861b0a891b4792c4a92055a671025487ba2eb930d1e7108929cf74cd8e2bd335d9865a82eea269c7cf745c8bd0ce335d1e7b053ae4b5294a11e49eaa481638a52b4b52a57e47cf76998685079284b912653aa58e5896a47d7668986a3) (k 7 11 0x1190b13963f2f1766194f4fd374bd1f58c8c8f9ae5d8e3176f71531f265631724e6ba5e3963e1ef4310a40954b4912711767f26d278b8d391d0415f5d9a269bdd3d4cd2f918cd15a3a9a2f72b66197ee535c58a822e8ea52aee2f4d))) (k 7 13 0x4795e5094e5590a2c4695cb944a5354ccac535323bd4349d1958ab4a38ea52a568e8f61cd292951d56b1c4d94e4b99a5a8ea579294d656d114a9489758a3a548711574851b3527e96935aba42a2ac468972389df41246b1a7ea2ca471c751ebb))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 0 238 (0x5006000000000000000000000000000, 0x42100c00184a0080000000000000000000000) :=
(br 151
(br 81
(br 129 (k 7 17 0x33a9e5f1c6a19362a479425394790b26d4ef714f27109564f24cabc9393284a169714aa0854a9e3a4cca78fa4e85a12c70a754932b102b54e99c7499c85095eae4b50ad57a4e235274f98ecd23a29d7a549566696a2f4a52655e4bb44c3) (br 125 (k 5 13 0x12302a4a7c3a12bd3452d2e5ef0b17a66a171f4851d) (br 133 (k 7 14 0xbd34cd12d4b924498ab434d4f1f23c9730c99895b0ca92d4d12f6ae1d7b761c7f25295a3f573b825cac5aa0c9699aad2457b52d3353871d5c56d2e6e1d699af4b12d52eef091394ad0ee778fe53e1cd15e9a6f70754d91e2f48d539c629c9b23d4338d37279294d494a4ebd2343615a4a95266ca471a948dd0852cac1fa6c8ca9ce3c3a3ec7) (k 8 19 0xd1294bd334a92ac1632926586689721d493132a72ae69af6999fd7b1518e4c97a2a64c89168af450d7ab18abdc2f4b14a62a2870935def270d750e8284a63231625ec845ea6650529669a66b84c95abd2c41232b1d477a67395e96a6bc25ef1f05e96225d6749886cb8feef8aa4291a4e2bc774de3e6bbad3504cbbca731cf75e96a132bd5cb8c2f4b12e4b5779c65e4b57bc742f5ee999d61437baf4c335cc78ac645792e6b8464ee25d1e539394daf447aac47e6653ab40fcad5e942af2ae8aac4d7274a8a6ad17b9192c5c701))))
(br 86
(br 94 (k 7 12 0x1274647334c4caa41270b44d034c854a6cab8ba5c2c50b24d2e549a6ef091479a64549b4b87da44ee1f69755bdc2fa4e5c9360be790f2a90be994ba9c23cc3858c323cbf20dc640d4e23c6f2aca77b861c2c47936e33df6e14e7bc0d1944e9e4e448c64a980b1c18693c5ceb8a8f78c89338e2644ce37d91f49d2347521818a1a32992a602af) (br 88 (k 6 12 0x2822294e4ca5c733944c8e69109b4b91e8f93e25d4e45d2747d1346541485decd35c489ca465414859ab91aec3) (br 70 (k 5 15 0x45428af747e2ea0a4214f038ea3289a168ab1cd726422701454e3579de6b915639a6c3) (br 82 (k 7 19 0x8ba82509122d8f7224ce3c9191378babaa0a6cbf3090b40c8953b1c939ee858e277a443a88a499ee1e54e972644c94eaf094afe1689b4cd73ec06ac3c2d030b713639d642ca724cef6989329ce357b0c699d642d8eb9) (br 142 (k 6 13 0x115224c3172934046997e6b8952848949d8e4b9d41ee718c253a6d8e465226b9a67d96a232d32d58681) (br 160 (k 6 13 0x63a925922aa4a028921691a3e15ebf32a36aba169cab915ec38a91522a5d1154d96a7280a6442d4349c9b639a630cd73353329) (k 8 19 0x9fa5b174d9aec734c6393a69b0c639eeb521690a2680b3430e8fc2d4f44d0159438c558e698ef34c619c57e185715958d5f485a275510baaaf289669d4137654b58e3eda6216cd7b85ad945ac5545169133ed1f465011ef15d68d32bcf711796a2ac7089368b23091340a5acd3a8e442d8e5f842d8e69b0d0280889a0281669144099a1865fc2d2115f133eeaa4cc57b0cb58a88fa427da2680df68a51101454bf9992d454638ee77a04d72fe2e5a9f65d0b92d48cb0e2a454fb98a8a5e5194546b986579f65c919669d44596a72808699aebf2168f94589a32cd1a657b0e529910b639a65f99a80a324069248d131f689ca4aea47314e4859ee94c65014c9315c52344d1940463863b0ccd3bcbf859f625ac73de02136c73bd2734e2631cb58cca5034d)))))))
(br 66
(k 8 21 0x1531940445c5cc4d1f4257196a029c88494e5c9874d8c90190a945c9a245d13425014854a40d04698296024193ec734cfb549124a88ba1230a953a5094e5585f9a6a52ad5e688af15e759de8ca2e7da4284a94a16199b290a72542591a9eaa499a8eb9639ae2a46f254b95f9871d25a9ea12a2a329ca0210272cb509455193a91a2132d4f53910254c6501a6915466fa23f2d4e496a73194f501456e21534d17e689732d23339528b1a8e4f9af790bb3d2749e93a44c253917e5a9862e87246c544dc06822bcef06727d529c93abf17e55b4c529ee539425f55257b4445d195155ecd17e4f8af61ad65299)
(br 61
(k 8 19 0x715365252a3a9e91aa91d4234712a49152abc22e8d4a55e34902cd1ae63853a949d2855ec3085a3335454ea29d158e8a752ae477850952f747da661848972a52a58e4041e4ea1289a2bbdc47d17819ee91a267f07a54a4d5e1ee779f69707d47e02419ca2faa43cabd4ebd1223f99a1e4753345ebec7d1855e7787f2bccd5393e29ceb27d720feaf29cef619aeb10309864b9fe264985498f33266d5a5e2e31c3ea5e1671afc4ba264f91744d195781fd3325e0295a727289741a9c1fc93478e23b8674d94eaf5e866abc8325c9f47d6a1628a926af29c5395ecd5c881ae44d55ebd2a5a215ebd0af3388e93ae5a64cc89a067dabce324681a9c759a6ef619ae11d3921677a2e89e4c53a037d11529c9f4b8fe6995e7515e5f38d7e99)
(br 56
(k 8 19 0x29aa091ad327c4047f38d4a8e8de294ea34d265589540afc404e3528ea4997246abcd70452447d282949854a37830a949f1bc8d5c8a5205351bc7d54b1c124611cc9734c9d1c6af3bcd7529a24f942216a52057e5cb0c1f46f5489ca4479395ee216f7698469f48bb44c33ed5e234e5216c31f46f638d330ddebd090a355e61902cd0d326a910fa4895e45d15ae880a947d40891594da45e6a9d0e3819d64986d3f9a657ae427c83405354e9c6244fea95f89d12985a2e5062abf22a5cabda26b8ab4d44ac72a72453fabd9a23e831fd554e49f0b254a2a9135ccd5a844e029e9c6af26ca111241936b52329f2e440626719d681a2e8cafc669a6ef35d860fe808ee4d926bf34cc31a68f3dc1fcbe24ece1fc46a44b571abd7a99)
(br 51
(br 76 (k 8 22 0x34ca71271265f26d4e69aa417d4e9726a8ca268a9171314d5012463e93a2f033ec3bbad7aaf2ac9f2742bc9d09da0c55355c952d111f4f58d84a329a8abc4d032268bd155ecd12e40d5e4651340d9a26b0344d1945572b115e419de4b9564f972b509b9f695c2d434648d4b8fb44d0326a69d5ceb2d55e16a7f3accd22a89b4ddec30d38a95e2165a93f15759c659ce34fc2449fb3a7f0b93a3e3ad2747e329c90b49ceb47e1280834ca950d5e75c7e061de939a75712e549a693ccc4ebad452868fad626bf1628097ed7) (br 156 (k 6 12 0x1134ecab5654d21291a4341206a49ee7da333517e4a9a31d1ee779f68ea03290578e7038f9369b97e779c68ca02bd) (br 166 (k 6 14 0x1334687d52aa4af057a34810ae7d548c72bd223caf4d122671afc2024ba046395e68a254ac32168c885ccd415f9ae3ad331fd86b11195898e5590248b3484a3a8ba26b9) (br 176 (k 7 16 0xb930cbf1525c9a21353548af4cd0f21c97254ac42e54a19b3546a82465491a4d72a4b93dccd588a52c63a0ca28922a90a71cd5269152b134458ae57a350b9528a9152692e4911e57a2f4d730cb95899a0d035aa495344792e4a72bd7a6191aa08f7528bf35c579cac32e4cd58924308d2688bd3ca122c5725d) (k 8 16 0x4a48914a66c251923e589197bae4579124693e6194a668d72fcc3588a52c572152408f2bd344bf30c55b34539127ba2ab9113669726b97e61ac49229ce31ac891726b97e61ac45c8c3589749d068a5344bf30ccd22ab9186b115e4693e6694a589725d27442094792c4858fe71962471725290b1fc8e58e44548f26897266962f71cd231024a5623c9725d2746b8913b45cab528bf2aca93350230cb98e8c32e4cd5884862e7daa549123092e48aa0240642565218e9257a2951d19a5cac448891ce92118a02bd068a54745c97eb118e19501a39563b922bd108a52e4cd2045caf4b1474bb75)))))
(br 46
(k 8 15 0x69a44970fb48abc619562f4bf184fb48a9431c793bc910ea975e91257956a10bd57986d10ea348da469123c83a912a51e48d2acfe2ac9f488bd2355eb933425d7e4f9413ed5e5c9ae224af3bcd76191f4852940477c4d1966ac41fd2b51557578ababd565a80c67d26d2246494a329a9f5caaf5e884a32af25a8ca6a4d519579decd5c82bd3596ae4a508aa6a914a53957af5a21fc972ac8aabc9f698b11d6a52d5154ccaf27cef61852a5c5a9fc7934c2be2e42cb193a8e102b52bcb14ba44488da8a9d471ce49f4057e2fd0130dae99)
(br 41
(br 76 (k 7 17 0xb5899c6af2fcef096c4d194555e27d7e77cdc44c6340d3757a669a875abd338ca1626a8c9565abacaf217035f9de7707f40d392bd7e7299a699564d93e45519425df270931268ab0cd12e4cd5790124e9120218abd7f1722e959de91a3e26ca947d2381881afe4e22e93c0d5e1375f98647c2cef69a9c4655e5588088d488ee4a936af29d7a5a87294ebd5c8bd2a5a22e49f69bdc5f986d7) (br 156 (k 5 13 0x17b1f0bd5048d3be3f094a52123f1d3ec8fa4294c044d91a699df1314a5c99b19) (k 8 17 0x10342d1345431ceb472445794e699ee2858ee517a6885894268abd865f8a963c04a58bd2aeb2aaaa31d35c34cab2bcc72e54a8e91a35cc3588a934c732bc58a457a668d70a730ce35296246c5d3b2ac809795553d404914863abd2485ca948d18666ac4235522d922578f269af41a2fa52acab118e5cc7541152578f2489a6bd10dd42e54aa08798e91a35cc33dc89b35622e4a10c4699a4488e57a172a5234419222a602bd33541122668c3336322fcd754ac442152489424a8f2bd18e6995ea52345c9ae61ac49ab341a1521a5221e4a172a02bd235412166b94ea515e6b9865499ab124d847b8d734489d5d45579d6152bf30cfe1c6af2ac758e6bf27cb9344a735d223dda6204891e438d4a3ea44a12e4408e63c8fa1bd2241af42254a5c97e756388cac484a268ca35292059b4d)))
(br 36
(br 76 (k 7 14 0x11a7f1ca6d5395ed309138c72aeb01578914d8e50bd4ebd06d539de2ae751655ecd0a1729222b2b0cd52966972b12d4284a54b9ca5a8a72c4e3578b577b0c5784b9d6308f269d8cb5418972a4b52be8e14a3ad955523284d3cb5488e39c89125d0b4649fa5a57aa602bf186d7) (br 156 (k 5 11 0x17a9ac7d294848f97f1d38cfb4643be3e71c4c2857a9491b01) (br 186 (k 6 13 0x15e549a25597e5ca946f0a9528aa4a942559a26199a8114a57952669565ca34379865c99ab122a90840964914863a5449b5250b2a602bd) (br 176 (k 6 12 0x12272834aa602bd057a45591e57a668915c98675172a0a34396162e5ee71a946b97ea492206f488d2bd2948d30d7266952b1) (k 8 18 0x51602969ca4b6aa6bc5c80a166b9df2325280a7a84a831317a5c99b1931ac8af244d01466a31d14e589292ac4b97e638f2578da75a391744d15aa8bd4d4a52c555488af30cbf34c89a2ac718ef77282e46f7b9c703186fb4648f9c7134563a12e5395ebd0deb1344c316254afc54b1e0230cbf6be248a901aca329096598a5a5666aa085ca2f2d5f565a49154b6aa3954755458a44d7a2894a1298a928ce348c97255692636b2a0cb45ed169bc52c66ba0281a1291959899018ea32424b9a08b92c481a2a89d5458a2a91252858c77ba2ae51215ea6aa08bf30d6246c045e94a509a25f9865cc745fb5f13b110228901ac8a1336524d529545622e6820eb55162aaa4438e068ca268ac745496246c042e55e6197e6998e2e4cd7bb945fb5f139d)))))
(br 31 (k 8 17 0x52ac452d954147481212a48b2106a73ed525caf45c952508a9288c2474f22e454af541226a52269ea2ab1476ae19ab1595414743e8cabdba88e9d47290680922bd5045ca9433572a4861dfcb98c952b110866972b10da489424a8f2bd0e6418b144cfaa506d8433519589a2425222c4cd5094a548a55c861972a50fa32af45e9566897e811728ea32b11a88cb34b91865ca9448af41b4d25255a828e8bf2e54a2e4915ece424ed324e2faf54e29d2e2f4d34d93e0ca378e63caf55e5583f9222592641a9c41a7c9b22ea0a4eab91345e8aaf2ad9a49d1744c72ca51909157936bd15e89a328aae56213e48b34b95a8394fb859339aa868ca5c8c9a6af27c69bbd8623ea9274b524e3bbac0c4834e4b53190127c8e54a5c4e49f199153aa76d30faaf5f9ae99) (br 26 (br 76 (k 8 18 0x4d9fc6d2454e57b4c07f06c7d358de911855e418972bc8353857a4536bd2f2505394253a5ed8d55d4557a52cd12b47d179aa3226d7a42d1945572b10834d99a5cad45793a5896a509721c675abd1e50d1911d064d89fa969984ec05338195f175393e4fceb34ddec32ae89a2a53d652d455d2e75d8cd34190b38c75a38309192ac9a2c9550dd9485a2e96a2684a32699574f12e57936b54889734d034f91f425199c89d24451e265fe2e8faa44e9034b9d70b22f3522b1980afcd7) (br 156 (k 5 10 0x47c5063f094a45e9c7211c71d3ec4e9c7132529ac0519) (k 8 19 0x172a55051d19ab11061e9ca38d012c522bd0b95291a30cb93dccd58a821eeb94663a4051d39480a457a2b1595c57a58a82172a4c5d219a9598ed5c284ef29d7a558bd579a66b9a22a4e35f8a5618a75c98d3955d514d7232c32e5622c52966d348497217e5c9626954869162a9289092a5422e4c211b35474f2212949651914e579626b9a64247d5f9a2a91625f9e48cae69bb110b45572bc8b98c880af4d127ca52c5521728cabf353c88d35e1246466c245f9e4539a2a9162b9a6e74848a52c5525085899af728b094b4d24d51d3c81cc7f3a91a36ae47b9a6694248e9e6ae34523227095252947458c642c4ea2a91ab911a79a6e246b890a335930cb952a8215661972a534a3a2fca9284d12acc340857b0cb93356242d090fa46c549120672c84a8a161f435906a754c045cc757b75))) (br 76 (k 8 19 0x4d4af24e2741fd273a9426d2454e4252744d194555ed310107d234fe3b97230b940a2333f9263c8e31ac933e88f5291a91578698de3e91a34c6f2355e9120d3612ee507d2852e831caaf53af4a084d96a3214e9cc7cef45d199a85927c5749772ac6a393f7b2078d2268bd5c95a2f4557b340e33e91a91578834d92b47ca0c5d131cb294659a26a8cb3572b10af27c9166972b5081a32e520d2b454aba2b014cd2e22e539fd4334d35464eb2d55e274b54fceb22a89a6ed377b0c85a2eaba268a85aa8aaba5cd33ac85a2e4b6268aaca2056b554185f42ce32ae75a3947052128724649a1b4b21d5550dd9446531b2e448f8972be2e96a268ca12699574f1191dc9a408ca2053ab54883bbac3a9629714ed34f84ec4ce34651f3ac8fc0e7222e489fc3fa6a54a7489a162a51381a5c1de2eaf0ee4bbae02bf186d7) (k 8 16 0x594235731d0c32e62eafcd46697254ac4aa95234d062e5ca809091f4d148af54115e6692e394cd34e664049f35e8a2858e758a738d22142809e5294645e97ea0964a923a9eae7621525cb1c4bccc5b3ac58a445ca94489a6bf25341c98a7aaa98c5d134745095329ab8912a4bf2e45c99a2aa8a728aea0a345487d5f962619a25ca94808a54887a2aaba14a9172af41b4d13b2ad4a33562a084ba0c91395015e8bf344c32e48989f35e328d1731d142689865599a8119a5cac4808b98ea26bda6dd44263e94a422f5358ca3a4ccbf38c5f9565ec7d2d2be69c244da6b1d48e0626c8d1124eb4c99c64ef8991330cab335f739)))))))))))))
(br 156
(br 86 (k 7 18 0x518e25d485469a64d8b5122a72264f1d1764ec8c0ce4bbbd372fcc75d92625cbf4dcc726dc626cef11d1d58e3bd865aa2425ddebb1de8fa4e520bd5d92671bbcc70b563c7e762ee461ca368c33aca53b13069a4ea8d3d314ce3af70539eec735cb58ea4661893b1c55545544b594a3b1f2749389bec5e85e8e44a912511ef718ea261debb47e771904dc4e527ba064a6428c84ca66a094ebd2eccd30e4701) (br 76 (k 8 17 0x4653d2122765a93e5f9ae66c263e48e32051bdd373ace329d7a61c8e0289d941c6809df238ca274d1ee4063e7da062fd3789d643dd2d4cc4794a6ba7e93c8e1247d2b49d2d51d338989dc7c48d7b0944cd730cbf80d045f85e986174bd2ae56ef1872317e6bbac1657a5595e4f93a6b99af7849f619a5997a51d7f2715e4fc7c2d2cd6952d274bf3ad5e559665ebbe272901a4159263327d7e5e9af0317a57956f73363e1016857af733632779f735) (k 7 18 0x234c384c8d37464ef07127c8d15e53c8cd73be12808a74dcd73bd3b8ca4e406a7651f684d643dd3749cef91a5648e334d046c7d2d48e12909095457a18ebd80d041eebd1d48d8f9c62f49f25ca72bcb923ec74b4d749c5e9732330e0647d27234a135cc37d91f3dcef8ccd4528ea3341df1f30d42255a27596abd1ee75a961230e427dca411f26d7aa727caf17ab92d4d131c9730c6196ad71a24bc9e071d)))
(br 86
(br 171
(k 8 21 0x12349cfb14f56e167dc74999622c65b132ca5885073b370a6f72aaafa7ea7e1d4556d1718666bbe165fa4e9185497aadc2e3a09b4795f17152ef18f370e2bf899af2912b51e1689854ca51d8b8479671d7b97f0105aaa4798ea8b031522465d93e5faa60669aa29389696aa9165298ecc42943d9c4572c6529881ef595e9631748c31caf8ba47410ef2be2e95a46265ef298a857c5d2747d233ae3a17a58a83154b42be2b1d7d858c5d2314a265123a93a13aef26d63290b194d1456576949631d0b530e5291a77151764e9632d8982a57666987174dc9b9c695a3e75b1c14ac73362e4ca66f7808a0c85310b95d96280c76061294b51e5a9172d4dec747c4ba5296bbc31e5296bde1743)
(br 176
(k 8 18 0x22e45e26809232c5532349944d474ce2a98a16485014c67759292a8a8a9fa4e526469d84fe2e93a7691af4a598a03652424ca92a28d796dc48ba4e5892d485712c57221789404b124915ac91735d278c9531d22a96a0216a91c552d5cad24cd4bac85ec5503406934109f8eaa8b5e8f28ed7ae29f9ad43859ae42e4693a762e559465492a485a767ba665a27f173dd234ec859ee91cb602a091748c8b91aa956445e167bc66622a4bd2d63b4d)
(br 181
(br 166 (k 8 19 0xf70bb588f78ea8aa48b4c748d80a6257e5b170a95a63a93c0c4ee0645d033ae03190b54a66e267378e85b553287875167eadca44de52a0cb5310a5a5b292e5595c66eada071d63a8ea78bb2ccb5334b92fe5267ec70c2bf972bf8b89bab7295444c8bd9492954cc64e1465a85399b0f290bda7a5745524a2a6e8ea57192deafa7f2d7b899a8b29475df0b014d7ea2cce6e25ac72fcaf8b93377866963292525ca830b4664f13) (k 8 20 0x405152a281aca96ae298ab28ca267d8c780c74a8a4296a62aca33532e2485314663b471598ea567d91d89a03411274dcbf12744b1e266ba56718b57ba3e2bcd72c4b530d137d91347e3223e9593299bdd1380ca444d7a5297b3dd4f469193dd4f589494044cb424ecc6ca127b2af4b1c488090198af499beae220d1f5b447d8e5996a669ae5d97e7b18e379264b91e7795e559ae599765a97e5708703cf64854b49caf891766b97eb1948579625996a6b97e5dca5015c5192fe7dd65318ec5c4a52d47843ac661ca559234a50babd9fabe09b21e7ec72ccbb11363a3e2ea3a9e227294b63e4a461206a2d4cb94b57e1365d96631d1f294acc5a8b3725295c552d7b89fc74a9ca5df0b))
(br 186 (k 8 18 0x544909f64cd648ca028aa5abeacab122e9191390a022628fd950b48e2abd02348149d12ac9331748e2a89a068590b40e6280a5b4120285881a16b95668231caf2fcd76188d185278b88bb8c9342cb135df65ac7493a829d8992c62e898b8ac6ada9693aa30b29e8bbec3cc0ca8956ada0696c4e3a132c484d59552a4aa291a570b4ec134bf85926719767b979564a9d0899526ca524c317476620bb3362ef74ed511765c96a669865393e234a5639315f92b77c2c85aa3138c90b40d1323a95c64bcbdc9fa631748e034d) (br 191 (br 166 (k 8 16 0x176b11274cf0e4cd2752ca64cd6349f6630f3358d4bc6943a8ab70b0c3b1cb530d5b85bec5162e579dea89339b8b193c4c9f92356d4349d3b546064a62654445d1e2ca87374ad2385c6485894a7691a3c7bd0e33010a5e1d516755b858bd898a2c5d2380d0493ab60a7859ef2781a761ef0b8c8b5286afccd272027bd14a2d762f3115218e549665fca44cf3254ae3512167b9f680e05694282a58e5fa056b1d) (k 8 18 0x13145498ada80a2a8d8b986a9959515493bd3191a16bd20298a948ba168aa02b1232a891740e9285915919175655348e8a8084fd7a52c5d3b48e6365085d7633712467d893c54fb8ba1642e6280d044cd6349cc789a566ba4671a3e22698ccd4558cc729f274fe2e18f138c8639762b963177b840b1ca0c5cd72c4b530d137d93f133455960227ec757d1f53d173bc63bde1729057d1d4f4fd2763a3e27e8fa9ec72acb12e4b330e2e30cd3779ae38cb124d7e2256b1d)) (br 196 (k 8 16 0x8ea268cc9c5fc5c6393ef735cef2be6b880c5d3735d275791348d3749d3e44d7e554d77799c6b8d72f8a731cd7378f73ad033ec80c4d5e3348cb1cd74f845e62aa9670b44d7e44d19475de2266f20289abc89a7c89afcefc99ec44e3226f195151353e163ae464b602a09174666244d692268cd1551948549732d5463a8f14f31d274c6168e90b4ed278c8f780a8c9191f49cb11ef0140c8fc2e9e2028587258ca466a25592e682216bf3bcd74c854a32bd504992c41150b5ea8258932e51322f541266d24b08eafcaf35cc78aa267bc9c5351d50576589666b8f74558e8d1628aa828eae62e0438dea385a26ef1deaf2fc4555e5f8af63c5cd761889a17294756a35d2322e91a3a89a174f1af5f11753d8e6b9ee8f129449264e9c67babdf743) (br 201 (k 8 18 0x1314b4a4ab6a29179589f23cbf98c2c4fe16fb404989318ba76808fb40646b4c0c18e5abde2e9daa29493f4c5234ae1645cc72fe03191de9391724e69bbe522fcc749e3280c4c54b0ab8831cd394a0385080b1cef30e528ca05712a50a2fcc32ed852e5712a65a0612258e6b9de5fa04bb5ac7494847aecb32d4cd22a899f681abe2e2be4e089ccd314ed1ecfc5caf22f4f21699a564a521454cd7da273f22eaea825aa671f2668f9c72763898a9290a2b174ec595278b9f68aaa7290a547ac43791f0b7b8f722e819eebb334c36b88ec5ceb0b9464a98ea770344c99a5a98aa70b5f849e52565298ea5b1324630e5245e3b1525a94c2ddf43) (br 161 (br 133 (k 7 16 0x22ce54b51eaf93357430e5296a62ac99afb9f96a252b6b0f3f226d7999575639fa3e2e23ccda3b1c5ac7c2f98e378bd2ed1ea7bdcac8b92f63a96861a8d5394bbc2e92947eca5a93352545505154b572a794731ea6bf) (k 8 18 0xa0c7c8fced2b28e9ba4e6bc8c49cbb4addf291715c8b5ac88751d5349d3747c47d2738afc53d1f49d125db1e5231d5f53c2d58f1f3be764a52791c4c4ee2691a3e6bc649496af7057b1cf749c54e533f8abec53c994cdee4b98638cf763c0493a262a4bc96a892e5198ec0c2a57a58ae25555d3ee8258cc712e5f98e72ccd27186fb18e5996a5d87b66962f7949292c4599765896a5c98e66bdca6c0e3238caf2754713b0317666bde62097b4af4872bccd30c244615e9025954aa0b1c5ea825d99a58986e528a90a8261a36022921eeb261af45157a8d13f3de92d0b32808bf35c97acac463976618bb58ca4b2932408af48d7a4a499525692e857e151b418a9191625e59d5b5655062a81ae4565418a90a8d22b273ee3b17)) (k 8 16 0x55652b8af2a4c2c85bec4ccfb94c4d034042fd27358b52caf24ad27599af190bf85a2f3122e61a6631cd734cb32e4bf4284a7d8c74cc912a65a2056b1d1ae22ea7a06c70a7a7bdcd72f8f729cc735cde404eb24ea0a3b033ec93c4d5e23289b3449d1d85a068cb1cd74f90b4cca2a8296a3b273ac93967135f88ca3b0b11d50aab13778c729cafb5c5f63c49d1d819f689abc639ae9f1d693a266bafc2ce162528ea8626efe79ec45e621418bc2d019682fe6652d3f6384e53cefa2c2c8bbec67545859ee91c065242c5754f85cdc85a8ea5cc485a03230c785a472924677cee324b4a8a8e9da47191338b9339b9df29899855c4a92524cf32b1b02b4a06a5aa2851292e70ab89532d8ea3c25296a3aef1de9ba9ca2d3c297294766e99a56c70dea793f278585ac76063de02a3)))))))))
(k 8 17 0x7524c89478df0b40c48d5f272ba9390310943b170b63c7c9d8af15e5dabf234cd3b49e122133b4f52d48495a025d963298f88f91e91af4b117657e774117a6998e5dca62a2f4bb4a632818aec7d2311f26d7b03090ac699c057a599a65dc64fb9a88a8bb94a3c3ed7a5c8de47d3d5f17a7f85bdc8196a8488f9338ec0d15425767d8a0c0c8b42527454fb63986d71a25da666ba5661a4623f5507b9744394a5a8faec2d4cd4b8ce6190f2b25696d8e1625c870ea2ed562a57a174852c653158e8bb4ccc32528fc2d4d49e12ef))))
private theorem closedC2 : ClosedState 0 238 (0x5006000000000000000000000000000, 0x100c00184a0000000000000000000000000) :=
  (br 141 closedC2_1 (br 91 closedC2_2 (br 146 closedC2_3 closedC2_4)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x2005004002000000000000000000000000, 0xc001a480000000000000000000000000) :=
(br 131
(br 150 (k 8 21 0x753658913e3adde3acb93ee2e4ac4d275a35922ecca9a68d850122e95a9221d135255a1c9a2ac8d24e9b222a89a02d11f6699172b45c51bbd33411b2a48a49026897f172ba68c4d23ac8a4caf1209f95a8c56c5d132fe82a51551137151cbb8b89f3bccd95a37350a35bd57778a54d4d93358e26ac722ca68713c9164b94942a94d910a38b44cd07542b3ac4a749fa653e34549c6877d550645c40b0a66b1cd129b49b183ad3e99b884d69a249a266b1e0253451a26a55d8cd146669a74d1de63a2e750a340a92a52655b290fb2fe2eb1) (br 128 (k 5 10 0x1174ad4922e66a574d17f5d25295a5e8bcd53d056a9b294f53563a2f4526aa4d4468a2f1b) (br 136 (k 7 15 0x53466d8d3e3357656cfc19b3f6397a31ca37789fb1ca34fcac4f67e5bc6f2b33f34e5631cef2f6ae89cdc3be56aecd42fc4f95ab1abaef4d4bd759635bd466992b5556f2a3635744ad4144aba53ab58f2f051bbc9f95828dd69fbbc94972c797c549f99669a6a5fd632ed8e0bd9fb1ca718e9f95ccd23) (br 138 (k 7 14 0x25e8d8995257b711325cad2a4d944cdde8ba5e63d642c4bf27f134f6662f469a0c9f98e9f1a663ab49fabb7f0d34c9b37151e5f410c745d2b102448f2752928d17651ac4bd56851ab2a122450912391023c912ad144b50a1e29146907956a350a226935ac51a2658adc77d653329) (k 8 21 0x13f2fca4cac99a572f48c0ce418ab8717a8b13238a74d3aa85365eef45d49568ad34d7650d4995999595494d54d0cda68e2bb16d56581a6ab6a4cae7e50d4d34d4f176b8a573fb49494bc287b12ecadb28a1cbe9b3fb18a7e1c53f0e7958cd329a5690e669633fabca4588a14ecb160a9a2c559ce852d545a9674d4bf52e244299a1551a5dac62871a2ed355296b4d2e24ac99bbd02a48815291aad14d77ac65231ccb0c740b0ab8bbc5dae2d189d4428da29f8a391ebd20cbb9aa2f1b19a5fab22b2ef27e5697a462e2a89169f9a6ad0ad6397a8ba9241d8c2b58e2c5de15a812c6925ed5415a5eb1d179791755d334f8cd564b19f897e1d514fddf2b17a58aee53451629793395a465f8959df55535492aaa6ac72f25668ae27796351162a8d5c5fa5f3f2e2128ef58d16534125697a4627e8526495afeb1a5f4d46e533d)))))
(br 139
(br 141 (k 6 15 0x1636756d4f3352f21e47894a6e9dad4d92757e525094552dba8bf3c96121e4797f35525014a52d58841a6eb743cbf978bf66b8d4b0a79b966ada9e17b314752d4d57f03) (br 96 (k 8 21 0x5649bd2c45a82b144c2c526a3afba70fb58a82b3a9666a26b712e879134acbb27684a2b0f7798e29ea4ab7354b50975a3a0b92ce9ea4ab7354ce0627f2d7dd5c44d7a2c55b53a824d51d19a89ccd3babe4c2c5019aa12a0a3a96a62958394a12cc4b2e69e80acea4ab73544c7da932d1de7dcaeaf89080d3535506b225aeb3ed0314f9aa66a0a2aef58919207352c59a4ce277f08f1f4fb9b94196a6295858cb48ecaeaf750614049d9aa9aa08729f7598eaea5e887a588b3bce55e4b31f4fb58896bed333be276121e3996e638a4a96a0cdc98d3e0675856badde4b54b7dcbc58a5e4396e21e99cd545505154c5de639f743) (br 91 (k 7 13 0x50d752622766b0f58458ac289aec87d5d2f13ea7a8613ab0cd549515154c61e26aa4c3d454544b9772dab90f4a65efb1131624fa275750d2e2fc6d27ec626e97c4d8ee327e5253753e963bc8b5899a4a5374c58359ccdbf8aacdd31baac215b3752d6327c9743e5eeb) (k 8 18 0xa5847aee2643bbc9f29c56e9623cfb89b1c1df2940962cd2fc40ad420287c0ceb4b9037283668281224b9284b12f5295a852b8ceb44d8e0bf9a8bf528e558d853a081564a5719d6c711294ad4949629d56875b1cbf3bccd27425c5d5297e559295a97a8f38cbc4a502a391a44cbf528276128aa5b412628c95996a82a515b2997a1451c93668bf5a89aa5298cfd4b262a2c3c25a9712ea79b93613a9fcc54526f3513f094b57e2baa5a6e5fcd5452c6a2cc69f030a72f4a6a8a9aa7e1e5fb8c10facb669ab8d3e4ba6eeb12919eaa8989d335d6ef97a6422a55e5244cb58eab487778ad5f847cbccd6392e4a52f25df608eab66643a1eef3ec3bd5abf25d3343))))
(br 119
(br 136
(br 93 (k 6 10 0x4743ba6ec196eb15d42de528c8bb4b0a5cdd4f50e520ce539f4a150e56a3286aaaf33d1574fe564f63b13) (k 8 16 0x1154244a6d25a92f089438ee5b94ee558c9ba7a9ad55474b25291a8297a8e419fc213a15b49d2dd439b89497b51c389593f2937895d45095592fa5d5c48d1d4ad6a2b51d4dd2b25656a74a189d47a2c3896a42b949aa6e56a56c13fcfca38abd9c7d2d6dfb628f9b9359fa760992c4899ea76b513da185bd5d439ba8e3a28ce58a9834fd754f4565469ecdd9727a60d6351ddc2bd5ca795843a9a5ed251d5844796611e5999d59608b121d3a51cf4526e252e9a5e95d5274e5ba8f434ae470f0bda4947a188f50d5d4fe7aa08832aaad0b7a8aae9f97a762124e9472f8a89f4ed0f8c89dc3c9f4be6a4f4a38e89f28e52eb28e5683f9154494ead112e597a7a14e559ac471649ed0ca6a86564bd3d4ae6a21d2b28d3b44c5ecf63a50cbd2deaba128aa7ead12f28d4a349353c869448715eb9652c7))
(br 96 (k 8 17 0x1194558523296a2aadcbd755ac95a128aa7b5750c257314f5090e851a0495d7632b6d344dd4396a5687a12989438ae2496a2b7123284a2a9ed94a18998aa269592d4ed2f4dd2b849474acbb98d044653a3e942448b952559166e2a08e527d4718f91c3d2b4c86d4b4cd27495a1e575998c9d47222444972509d48a224a12463363295a5a992e9335152b27aa4a8695c3cd23954331698a872b2570f46503350f221e95cc532b490f4ae125a66a584b4d34338a2c2d95358caf443e4662d2f50e564dc55a773529e43cad51e6e9da4695d344d51e35967612572f8ca824ae7a21ea1c8c53a6f334aca194399cbe2ab1) (br 151 (k 8 24 0xad0a71668eb1894a26a52d5ca17a8f284a52ac50a6ca756b1c38a5256a74cd131528c73ae528519a5a8ada74b567c3389d3354e3bccc2dae655a6f5752cfe21c772d5d64c5094b606990bd8ca8291a2a55e522932996987287524a53a59d432849d4b6e2177a598e8aa66abacf295354951494aeb414f5134c494cb6aa556c69a963292429f446529a4a7a89a3cc59292acd6ada2691d9c4cd5794a264a65a9ad55437293348da356d1358c3f86f16ccf572e2aaa2a81cdc874f8afa6eadd45155141deee63d8c84955284ce4a53526519524faacd5c55e6a9ea630350e56a30ad4e919294b15a94758c4694aad3958e4a51358c53b9494aae9f51906b7) (br 91 (br 171 (k 5 10 0x1294551d5892d8994366aec4ee269e99ac70689133794a324a5192ee9652e26a313d8ea2b0f) (br 176 (k 4 6 0x12d132acc742c63228e4689a3b4d) (br 181 (k 5 9 0x84dc5831d65d9472944c27d5594a62878a343e4618e5dcfd0f8ea274d) (k 8 18 0x28ca643cd2ada64bb252ad1479ba622b49f5565228e468996914d192272d5463a2771d5754951535425312869aa92526632387d344fd4594a1e8aa3a4ecba96a264748eaee8cc3d4f25289e0c96a3b411458ca265a5198ea136d176a7a6ec48e96243d32568b53948e8ba96a26bb28cc72470fa6e9c94a6287a3a8a8ba4765a8989da6b19425315052d14f72aab291762c4bf9fa1ea8c7513a6e7494a5a2771d4252d4a6da2972943f0625a992155d329298a90f26a84a536d27a9aa6294a5a68a924b48f43cb34c72aae9945da9e9b9325a9d8c73ae528ea264751348c91e1c8cddc91a3aa8cdcb694f4753c8ec3e9b890ad94a7687a469a8c728e3a475232e929295354765a898eb2ee8e4a53b4c52d44c4f513639471d1472313b4c63aa4a6a84a330fa6dfc8ea629688ecdd1348d45504a8cf5094c44ccb69b75)))) (k 8 19 0x5ecdca7266a2a929fca49fa332b28aa5d045d8aa5ac7444da156547336ae53a56a09332d26ea3a761032996a9287a330926e2b97e44ccd6388d4382348b5097a5295a5c98f5dd5f0dc2ea6a948ea3f44b1c239fc4b55a8ea564d5312750987a1cbf519290de43a845358e43a24bf23a84a5a11291c4d2d94ab4ce17f2948d2d4741b81eaf93737aaebb88d22c93252896387524c8943a8ce229e5aa1cbf3342258e43d1d43a8d0a1e4b121c878de48d294b66e1b929abaee4a45e94d715158e2b51d43d0e55a8d1e274b5334870ce1b81eafaaebb845c3d4b43a8d3343)))))
(br 135 (br 129 (k 8 16 0x12b4cd2310a5ac744fd33b38a3a3da7277892ce9e9b853c74c7bf93b4deea4c498c753527e465fe562474f4aed6c107d2ce9e11f4f9ba56a495aa2a7a9184d53b4f4b3a7acec18ed5ca3a664fd478ea7a23e6e28e5ec6662132a727d7751d579189a97a58af6a725e56cb14d556b2a497a14e95a76a6a654913baca9aa52f2bd988c725c30e72cdca54ca9c4dd4ec103dcaa8aaea3c4dd3247afc0fa9922440ea43d53897524d95f9625eb2e6b2f) (br 117 (k 6 11 0xc1444669474f20cbf38c9ab0671cbc2dc99304aba76a1c6e6a4d54998a2a8eacc28d7e162c128d4e4bc538a64fa8d2ebd1828a8bd8d843afc1dcde5ed1) (br 125 (k 7 17 0xa523c7128ccb2dca2a7c6d2a26ca9281344bd25f2b17b5ae7e9d8b53057a146ac99a9eb1c63afeb31fc5ee5e51a7c59a9e57112229ea8a566864ac5a982308eabd3465f091824d54d4acaea929aaf65f31058a7b1150e571513751ca3b2dca68a869da62133112af4332e6b1d) (br 99 (k 5 9 0x710bd224d9294b597a3c44542409665a97a53b0488a0284a628e99aad) (k 8 16 0x13148ca5a8eaba9ea1cd55d52451d5750d4f9aa47112b42b4ce2b8b1214ad438ad099b3b1e9fcbd151631d5394327b1d27b3740509465154452ee508b0b388aaf434bcac15a790ce45ac48713d3c8825890ea76097e2fd6abd05f9726c96aa697a99214ad97a3a19b2b19b3525e8aa3a9194ae52f6229f0b725c455323349788a3a9f9f89919a44946a892f48c1a933951337118d3b4453a224991324ba8cb360a7e6a264b10471f531519660fe992b4c153a7e56405095153d0c148ee227e764c99b111d42b3194ca3488d344b91e12f4671e2ba654d538aab353d5b966132a727cb360cd45a89f51c75ca16297a3c18d2b0c7af53a8c51a7cbf0a751a7ae517e4f88f27d4627cf23a83ca8cfa46a5c23c7133a8e304691f52eb55e9314ac5184bd2315eb280a654e11b4ca9d7e5bcd51d04f9fca751af5a2cb))))) (br 99 (br 151 (k 7 17 0x112a32b4498fe471821ad5a51a9c3f8ad304a353cdc508fa26ea32ac87358a32dcc123c4c28dca2dc5d1e4a3568934f82deceb8aaabfab53f51c2254a3c9722255ae527e261ac4f28d4e8f113528aba8aa5ae2a4a7f2925221e632b17b155689494aad4291513f94a84b52e494a26a54d56e60859ea2b7ac6aeaaf870cc5b187a8aaf375cd4b88b8c5c97a2f5824295b0310127d1e455c6eb) (k 8 15 0x28cb71339bc443355a44cb74794623c6f608c1b093d2571333622222b0ab48550cc12dc69a3ecf7f2269592b8896e23b4d08f7d9c74311d3ed1e71c4430511b2912bd97e6e2233750c4a52d89a868f30466adcff6f0ad23c3387e47d9c94dbe9a17a56d35462274d5b9350bfcad19a8cdd33456229f28ea19825b8e350d3d44ca1935609135fd6e88cdd294785ee3c4796a3f0872dd1ebd97c6f11f47b789b2b266a26ad2228523ca320675b0423e26719d6b74fd5c564aca86a33354b56852d3da3c749e946a5af5835f10e66a2684a5a8c9d627b4d21c96ac3133356e19ae33ed13a1838d728ca871d4d58223ca713d336569abecb73ae233f)) (k 8 16 0x658b5534d9304d73f06b25d315567e2d9a6cd524a30ee4b8764f93f27c8f6989727c7f21c6b7187f07f9fb353d46d96e522c4f8cfadea7a7f4d2aa7dd5c8f698cd8da8665b443ad3325cd31d7119f93f6593f1464fd5a15a8ecfc9f88b4ce327e3392e51b2d7a11d9bc6c8991d23b3f8db4c083164a72767e7f4c97a51b2da227cad09d8da86eb5991d15a80cdc29e3a568a54b452963012b66f1b81afc4b8eb38c5295a4fb4c75932a35e89716a719d651af69225cbd13f1146e6a1d69923ca3146cb68880a952d2c5352b60606d6992ebf0ff1326c3fb8c4bb2c4dcd65c94f4790623c50e7e7f1cd1b6585ac6d4b71869ca5f6e51a67d9960d99fc65114fcd4304671b44fd5cd928da61fd96d15bcbd2b))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x2005004000080000000000000000000000, 0xc001a482000000000000000000000000) :=
(br 101
(br 88 (k 5 8 0x2eab08b5a688323a733dc418e70f4caa4264a73ecfe20e1e5da7c1bcfb265526693ab3) (br 76 (br 89 (k 4 5 0x11325472a3a56bdc359357b92b0f) (br 104 (k 6 12 0x872347b8e643b4ce510f3fb3472a1e669b496a2a6941d5b48d9491b3df12455234b51b3dee21ee9fca5314b69a4c5231ccf7aca1e850951b5a62fc6d254fe20dee878f744ce6a9) (k 8 18 0x43c834a444cbf43d3a5553110691cfd0f668e30cd25b4ece25c899fd0fae93f34ea62f9369f17e4a9ee2025912a8327c899ee5f1a671a868987f16cbe4b9f85fa27010be9f2b6ce1ee4acd54dae85fa273f2551b34cf7a98b1a0256a3a4fe1e6b54c20d0f9f89ef72028ec4ce6a910e404e606e6b12c3fafd133dc22627cfcfe7b97d520875686b50cbf24c8741975575578087f3dc9387cfc9e97e439ef3515d8088d21d5b6713c9f4b8731fd534054705944c43936bf49e7f1d3dc4fce70f5aaf425e4a96e7e21b2664f0ebd92f39ade19b3fb192311e9fa5255cb54feab2f8d86b23c7308747aaa7dcbda646e0e34caa84fa7ab63eec32f0ba4392f67d3f27cd6bc9f73d2547db364e27f4348c9fb1e3b88f1dc9e669cc9b87858d1ec19294b6873f127675ec9fd4deee5))) (k 8 17 0x234852128118e4a5097284f91a7db1cd31418489f13e30d3e52cd40ab4424fb6394118e53ca59a9aa2439612469f642519053b94fe7dca549409669a9129d08d56a6a5993ad926226cc6d35b12165243c2daec611b47f25222a152ad11028792949e221264dcfc8f43e3a09523c9b388a7a693a56ca423d024ac4440c75ca0c4b94bb4a90b291131d68ad41949d17641a5439095554d216a69389444093b9d16a44d347d96a2127db949f404d2852b6521a33b06c214d3292ae3a3dc952cc899ee4ab44fb1ee4aa9d1aa90c72129b2b4e530897299f65392912e4992b0916519104691cd6a3eda60d449204591947d8359767bd3589085613ed1e5393e692268d54849aa44a85554936b516b413881c576952044a52a38ad5a2bd)))
(br 105
(br 151 (k 8 16 0xd128f355243454153d3b8f9427db94549caa4ab453d5b38d073ec5c952a717b3694f3f8718bb4f2ad3bab935a28edca15d569cb09264fb5e9a36703fc24995e8755343dd1e992f4fb9a85496ca33647f688529424ca54cd1524ca8dca9f0755e875689521f7351b2d14f8fb5247f16ca31463fd9c91d15ca4f041aa41cc7f41af47522671a7d325055b728bd394c22ce83ab77b2ce83d15575397f20d5b41d1368cfc23afe44d1e9b823ab4e5839555e4a698a3e44d07688a393b8fa3c11f67568a34fc4e12c7) (br 131 (k 7 16 0x5fc9d5d5453d5353744d2346d4505f53e7e17240b06a228b013964e34468b94bb8d8a2b950191cd4539a2a08e52b2d14c89d404bb9acb48f9492a6aa29283c6955b893552541146d1236bd8093f5d95a2b58f290e593ab25065a2b4bb94c5493927728ad3958f11) (br 141 (k 7 10 0x72d3c72a6a8f29e689b33f0d129d4fa9a929a8a92f459d3d5d152a723ad19fafc3449eb9468cfe524c53f574d15ea222645db466b1f15272872a7e99ae93fb58bd39549a786c947354b5154c45fc75a217f4d4461337) (br 136 (k 6 11 0x5e93e4f529639ca9ac7cb195d66a7a27cbd8989f574a75f845a7b1f63cfc4f97e18f3f55c3963f51a084fa8e56a2ac7395498488fa3a47b1d494d49f7dcdc28cbf33513a08a3539533961327) (br 166 (k 7 13 0x27a96c75454653515a8eca452d510d650cfe5257529988fb9694b10e5f8d73f8e8bd8c8d189cdc54d3f41883338a3224d94f93d525854fe8e2fccd44d5a29e6ccfe3a21c6b3349754c9f515cb270ad9394628d3e28d27b793d44ce39fb1c9889aa8cd92b5459392d899272ed134fe5244e46102b8acc9faa4bd31e3af7) (k 8 17 0x9facab895259a029aa644064e91a268caf49aaf6b8c743ee9e63d7f47ace254cd28d1d44d3ea98735dc466babd0336025dcb6822e2b3c4c739b95d9eb4459ccd94a969684caa7294b51d9e85f9bb946093251b063059a9ecd63e334ab1ad9f52d13a3843a26a112a2ed0e89a3c3f8be479ad5517a1d4a0a7b292f4994a8b18e6d15754135850533354a59a2b31d282bd545454f4475323acb6271f9f839b171f226a396362c94c4c738fb444666e4a53d8fc246f1358fbed8e129a0a969d84cab7299e894b94bda294147e5b674741cb6743a7a27d2966a973511e2cca3a793f4914b2c6a33363eb0a92c7adf53938a99f71d525094d519047ab33f59e9e59ae689ca4adc8def57))))))
(br 113
(br 99 (k 7 13 0x94a92ad2f4c1364b914a44887564478d688c4d5a4a9826f11a10f414ed6512d89a628cd3543529892b4a926ea1a4e9fd36524dc9da529ec7d1549e2309159aba86a6826cb79b2ff875cc96a8b3797847a4e4de7f4d47c94a332f12e51ee75789c5c0e62aca54d409013949f5e901424e552d4a0bd89d363ab51174797f5bcfe4f89e90e3d946aea6b115ae3efb) (br 108 (k 5 9 0x152409664fa646113eb504f8dac69392f171665484fa8f35465154762eb9) (br 94 (k 8 17 0x117136abad51103596c6d24d3253899525711174fe9b294644dc05472531d5a89f1b14e8d880a3b1b44d6a7314e4051d27d6aeb0bf53e7ea8a3653846d4a2ac042fc958dc749f5a9d67f23646c8da332f13d6a27f2f17453a1cfee511d3985d21c9544d1d52cfe0ba3f92a991849792ab545e361d51d75b04a78419dc3eceee5405679793e13f2f5f824dca8ea6472a3aa727c4fa6e72a3ab5778993ecb546e3e2cd1d54e4ea3) (k 8 17 0x952d8daa2a5c4bbac4ea147f09f528394d4654549f4c8418db1b1fcad27e2e53aa4528f6a991b58c476362a69b2713c4092aa1a5e2e4f91b3addeb50837785abbd1f49e3a808eb4f95259a8c59a4e9f92e2363f92746d03171b4b78e651a7e2552ea3bbc264a73ed62a9418ef1b493a374728e43a54ea0accf52f21d325490249d6251cd515075684619ac6493c45ca56459d3493a2f351d602236938db1729651a4ee51193f9d651ace3ac1))))
(br 125
(k 8 16 0x1294d48d294a125e878a54fa8c528b3d0d2f94aa439652b516a4b952518be4fa1e28e5ebd11a5eae49d24e9da2e9785ecf5274ed178e826e2e9947662c10fe9790f565699aa6284b3434a9a45d07536525052941d4d468ea254544f794a12a110747d11949c4a1a0ea95e8b1445822b3352c51166aec5d95741e3e37ade4f936878bb3347ba2ea3adec78668f0861190e9da6e8aa225663a58c670f0a67fa1898a4f0f17c156a2d8d83aba0f1f1124a9729f519272ac24e7ba2cbb28e9a88a7c4a62ecfa3c59d5d88ad71f8984f535ab8ad5be9a889fd66c7)
(br 117
(br 99 (k 7 13 0x3bd0711e8892f7788b83a4c7795b3bc6f1fc9fa9b0627ee67309552e6e4065e4a51d778a5cfd2f4da0f4312d4bd291be82ae937474ab2f5295a859cef4b90151e6e379572f04952cb5298488ecb52949d2f8bc4c56a02b3) (br 102 (k 6 10 0x10f2ec51a4649a269f1798ca7aa0899234815066227d474d5412065a14b4c963552ee52ef0939bd3e8095a4c52787acc2056259a822ce6a4d5374be325351b98853626499669f2ee5317) (k 8 17 0x21e2ca528e89f25d32a32521fd0f4c93e8b09b4c8b253ad45396a690a58493227d0f4042c8f634984a75a8fe51a844a5165a9c44fa1e80a9e848fe475315694b28d4ea91de53966898b358ca311c5b5cd131365392d445df234f93129e8bcd49aa5ebd14f4dc6b50e6a9eac450e468ca6a93a5f118784c9162e8d2549673526a752629aaf6024dcb5504479672726e89c5e3ac10994fa1e2ce224253529c9722c8793ea35eae48b9de5484f652a11c4a95eaecbc8efaaa62474255164b8f655bbc4a5165aaf4878b58eaa6860ee408e25caf49f13e53aa48e93eef5184b50997a3294a3aef23c4b52745cfe26404a0c749f282a496744e7ea1d1c4fd3c5693eef2baa7a130f59afc1164293a4b9563dbbe86898ef518a39a90f534a7c6d664f9351b48baa49f5d93522f1945572d9)))
(br 119
(br 145 (k 7 13 0x8aa2d4127e8d845deca97289a86b94a2ae513d8dc7496a7d464756a50e1ed126a94a5a9f929465635149f518e52b6364d61ecd1ee26d4646535444b172851394ce0a172a8ceaa392d22d3e1125c9333545453e7aa4a871187b045590f27d4614687a644d1847572839a329952582146a753cb52ad52bd) (br 152 (k 7 13 0x147aca65414d414a9bd753554e3254cbb8b85dd2c9f516528ed3417b6958e1ea28beaf5418a8b1c3d6f5453f8ea5a1ee711754d476534310f1d57a53d171b266c3e9a465495a4d99a86cd3535334bdaa854af4a55d84ba0cbb948b514ea9152bd2ec549765ab442d57e5db663b1b0468a95651f46547632c69fdfd064fa8f2f) (br 142 (k 7 15 0x7ba8d4153c89c5ca71328cad48b94ea92d253d1729e1e43d3753d413dc9329d4644c4329c1a67a934dc9b28d6abf23254aec890b5a185fced35879467b851d3d378daae2c49faeb135db64a1aa6a79768a84d91b134f496a6a8fa6ea3ab8b51b57b1cd579f851977438789aa6ea3132349525ca533d1b25496abf8db441d48d1eea5254ad2f6822b34344d3b625755854d68887aaea1ceca1cdd6ac7) (br 150 (k 7 13 0x9f51ce52b4d914e8b895a09a33529a142d12fcd9334ba31ca7568224716394e5f9b2ad274a13aca429a419671bbd8bf1414d56f47ec6832527b865538ea60b949f5184fa8ca909f519caa5a7e8da8ec115513a9f395464ba7e7bb36ae2b55527d4713eaab45b29907293ea36897617672a3ea3d04a0a53091cad16397ea5) (br 148 (k 8 19 0x28e96a8afcd12f45099a5eb1c4b9ee5294555d3f46c976697a4244593659d058ead09728c4cb3454932d12f6aa8311e4b93a2c6864555122d0927e296a23dd514feae5d13a712aeadbf84fe9e2fd0ed65153f8386896252974712b63633545a6853d5d1bd4895194a51d4b11524e97a529c44699a3a9425894aa4d346694eadc686f5a5455a28ba846692a5498e5eab6e288aec519365d92f7ba7c408d25a53f287574c88b1b55709b35926a368812a2a91a6954b45115d849a8cbb5e895334ad1bc8b14a4ab458ee5) (k 8 19 0x286acafaa09435668a0d187d5d415145597b519a94b97c7c9785daf5552667a17244a9cb4a1e2ced6991b2d28aa2e551669cad11ca87ad25a5135d9ac6c8da5ea282c5766cc6c50c835d93659d5c5a55758d4ba1849ac743ac8b2d0ec22ee9e1774326c939b94da4c3c5f9824097b459a8a5a8a83cd52f4de83170a298ea397c4c2ed822cd675f9264f451d0f27e7aa8b0460ae4504b19da7abb102509325caf63e2ae9fd051b53e6e5754153e6a264a7292b52968da7ec12fc5ab1e5f1127e0835aa12a796649a933b8da8a5356b19a5c97e5ea645991ecab0ea72e659927170a6c3ce551d674f9a89331c728f74fa8e5e21ea39acacaa2a2c7c8f9bc6403993763419ca4f8a1bda8d4b4fc50532ac962f715ac7978accbcb38c89350caaaa258cbe3715))))))
(br 123 (br 151 (k 6 19 0x18e9b48c8328c31cd18aa529aa470717f8b813552b1c6d254bd8b9a30f2b5360532d886c9b5649c3c8790fbfd8d553945f10f4d9ac31d36739fa0e344cd41947431474f) (br 161 (k 8 18 0x17a8b17a9928e4b926419162f8d613c2f1bc5f59ccbb5ec1aaeb3a3c204555761e2f91f7f4d8529165ec3d47598b1da57121f7f555475fc5c8ca6a23ede3967e1a2aecd51587c8d3d06ca92d118b66eaea5b06b197f179aa2b1b0a3aa645eaf0f5bd4f9aa8289a133b0a6aba68c3cad51d322baa6a7f0f2b5472ed4a0ccd8d838babaa7c3cbb51e6a48e833122e31c8999a83aa8d9524a92f49fb1d5a18e9aa3d1722ea9d3c41a0eb8cfd76145458f64997610d8e8f2cc23cb31fd3f68a0dcb290c7478a3976d131c63a3ede2c472ca5359f97f2d) (k 8 18 0x12343e6293a327294543e6a9926a63a2e49e831d13254af491a268ea32b113e87a46a3859dfc9b1673f5bece27b3f58d310b3bbac74b27eb1c9c599074714759a76a98bdb1b076728c8ea7a94dcd7e07f59dfc4f26c6f5bc4d96651afd0fad854d835ceaa98a9ca313f3457e8316341ae68f15594a8e9ea628ca3a87a6a49f06b9ace9e49d474ec5198e56aaa5dcb53d27691a5b1d25aa7c64669a263ca6274d252aaa7a878a313e9facece2469b28c9fa1eb3ad92312d4ee2eaea468f1bc41ae62f547516469f25a9d8bb91cfe2616689a7e51ca53b106518aac3ce559cd69f571173454747963474a395a59947675f95328c8353a1e10659afc7f43eb654d515e4a9ca515525270bb28cb394a3b3151d3ba7c6c295a29fa92588bba098e24e96b44c72a73f9492748e6a1a263a7f292531b4b62b07))) (k 6 12 0xab12d4eec6bb88f4bd36558cd5dd0c4459a26d73979cc27d013965e22ab522e7a4ece512c9b4aa4c4f93f1fd7f26e9f4598752d265d856cbcbb55c4c129809caa5235a2a3))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 0 238 (0x2005004000000000000000000000000000, 0xc001a482080000000000000000000000) :=
(br 88
(br 101
(br 131 (k 7 11 0x12689a673f3f89accd1348d762ed33266b89ad469f14e5f8a34f89f2fece2fc9fa989f0b4959faa42b53f94941808b528cbb8892928d1b3dea646c7d9543d5166abd17aaa96b5550e24e999f46f2656b4f83eaa49527d4f2b) (br 123 (k 8 18 0x4cd1f194a43e92b1d12657532558de3db322653a4688f29c531f4fb2652a2644ca54b21ec47ab6b3a867da54c62643ed854d132953b849255033516f3e9674a895a1849aacac3ec7d3fa1e43c319fcbe1f4ce234559f494bec99438832ad0f5acfb57533184994790f53acca4a821332b133271331b9a8b0aa57926a998e92f2d4a926a56aee5215251a6487aa2b516656a9e32bd2568d85396a99a3d792ce322825866b4f4ae3b03) (br 95 (k 7 10 0x1227d1bca726487841c3e5e2673593aa62d5330fe9929c6f9faa49aa7e8983190671a661e4cc5343d769f2369ba1e9784f4594c94e3ecd64f030b5879194a4ce8187d46469264a8ad4fe09a991f4f2133470fa5387f4ccd43e93653a0552bd) (k 8 18 0x246bb13e2f96c54a064ed4f09cfb4f8a940cdf370630d9b388a9f51d37a794d4ecbd998c25a99c88a0253ca6beca2a666a4d60695c9c9aa3a8ca224751925503ba9156c93540e4e1f46c8df3313a54946993ed3e7708e338ee466063197726d263d94f4cc993ed2726d3e7f2068e89ec8c8cd3d8f9a888d54a7ace56252812924b607232aa9491e9e99a3053e3353da794d87cd49589128ccd9ac464e2668cd25034d454a6aa9a561fe062d4b666c9e8e2244a9664ca446140c5b0be1f50320536791cc7f2fe8d95fb0a9aa92d48c966cd13248c9f549824456a66c9e7e475154648e92256a0695a1e4f9113ef3e4a52d9e99b279b85494553692acb5263d333507f4f97b11455191524fa7e2933581c9e5ea7))))
(br 113 (br 95 (k 7 16 0x10327b0f3ac8c894d3c94ad69a5ed4fb092d6252924894d3cb53389125cbb1b09d1e5453666a8ca520b25e92b1d465290622ecd63699021d278b9325395947e9f0f9aa829e893a5f3580901969195a4b58eb0427c8dc5ca7968910b2d93063a94ab44e9224b92fae8eba5897a6e53bbd352f6364d4a72f64f11) (k 8 20 0xa727c2828723dde46c879272f4dd275387721d372b4ef4fa8c779268b9365593e91021e9ea4e8f9aa528cc6ca3539de4f956a1aa428d112b48b2cd4e8f853c6e2e2b4b347c97a8c29ca387c453e252a30b394c6cad465decd028d7aa79784654ebd8dad44d65e4d53d8da5a56a223ed1722c51a9d7ab915a59825d1da7b0e4d52b8b9f6b31664da2e45a1e1e1674f17c53e6a3ae228e97980a3cfb11193a368ea8a8c94f9aa570f2561bc5146e4f3f2ce7dcdc5196a4d61e7dcbc9592f1f444a928f2ce6a49d45809354dd2b4be3268c518ec5d4e08f9aa7aa326c2468f9aa563ea9c8ba369195ab312b53936559671977b04a1a5e4c91e1dc8f8d96ad9)) (br 95 (br 123 (k 8 21 0x4ccb304cacd0327ca7a6ab32d17a40c745d94a4eca5150a79aa5a8aa3a50cb30de8f08b479663f25a5a91d0694e9a4b515466ea0d29ba862c8f26ca3335475154a48cdd46a475494b5292489aa5a8aa324b666911227917126cef48a2c45a06499669726a87a52bb2d4ba08b599ecce2329bcd52d4551d4a5324751945452ca55b1b0b5c3ca6ccc5fe2f4321e5dc6d279aa8226b6146e3a8ab0458cbb2b6523bcbd4d63689a2a2a65b07) (k 8 18 0x11141c8cab2c10c23f9b2990a394f3f99ae6274d92d48b25d06a9a269f2520c497a7c97a874f9a88ac1cc1a4aa42a69fca453a833583a5e16a9aaba7b8893f574a2cd5321164bc45014755abd12e459335688725d1e23b2743d1f51c876094fa188725e36b31d64b8991664cd3c4cd294554b5d62e9b9325d5ec63e3a8cad63625ca705ac75479fa964de364d53787a66224cd1b4dc0ce3ca7cba5169a4cca48ba5e8dcd511839290818e8bb29653551276725e470978da22b313788a524a69f4356899a3297a37355053d26a9ba2697c44566668da2297c5582ef25a9ba1e4fe3a8fa8643cad9789ac6d3d50c9a95b1d4bddf03)) (br 93 (k 8 21 0x4f9530743c27c8f3060e56c5c2d54f8d93529ac4ca60e2baa09f4b58888c9371756845eaf5946d4d12b99a9e2cc832547d26e2e0489f1189d2549b1f517355053d23e8dc44287595066695c55824744755aa796b4322ea796b1b256145ce9754d2b653076c8ad5c451c6c25b3307117839518dac260cd460a371966bbc13360a37194ad1f515414f51d77a2f03048d1e56af4cd25625e5a88b060e304ad879073350f27c96b062efb08b96a8f3bd0f28e3611b4fcbaa6ca4baac3158392945c613ed5a4b494ab5076688dcd4286a7a923d63e6a4d637171239ad043bc6f3e887a8ac7cd53f8bc643ea831d2468ebed82f7) (k 8 21 0x5922251ca4b49a4a91368391f41c9f2f54e4d4ad465dec1146b93644f92e53a06cd182202a791146e3ec153860d3c4651d609468da9d5d878475194f9354761ec18b846d329995a973ac7f1323ea6653a8c8fa4616150e2e88a368fc3d473966a26a8fa670f0a7c3d4b9aa4699d1e322925eccd174651b8ab05de14f53a3e29b354f51d87b0543091c653d5051f60a868da3aef81888bbd7243d1725cad2325a48793b194f541609295055aef6683bd5a8db35b2b33ec4d5334a63656845d23a4932a790f20c9f56e333550515609b246d414a4ad66972f7)))))
(br 82
(br 94 (br 131 (k 6 17 0xc49e4b9264a4cd4a90a156a220a1a6b02be94dbc8790f581b2911a4adb330d3a9a93271d67bc6f1a13268af254ccd2746c68d244cdb44a13225d28bf5aca446e52a093301) (br 136 (k 7 17 0x38b4a9aa64125022e8ca3ed24b9464146a6c253322ca72aa5d19cad3c94238903510fb3c92250ad238a320f5721435d849d426429bc89234ca7b48a30a4ad24692256bad454d50612611dea7a7e9394e5a97e5e54f3ec3d2d6aa395a52fe6a0f6db29) (br 141 (k 7 15 0x28d572ba3be9e4596ae345ca72ac9712e548615a95a26a9b92c772ac9351899574795251923a94ad43fa1e4890ea928dc60c2568eb3154501425194d606bf07725d46bb15a8e95d9a8bf4be52eb2528c929aa935a3a3ad3135465295f92913d76f7) (k 8 17 0x1493c8c23a94238ca43ccc4b9131848f25c8e3754648cd741e47194a9280972e5113638ab4b8975f9f6425ee166ef11377afce30299cc5f44d7721dde71916c73ec3f97ef751d0c599567184a492811d451284b956a3c3dc75ab57e539a6991464645acc5355044225ca30d2688c751d34a63bc12b8c409a2488c25ca8c6a244812e46928d41406ea58519504a4aa3354a492464489a529284b928294a8cba1a6c73bcab29cbf3acce4c55140472ca45ac64b9388b9425192054129295ca438c93639566997e8f3d90918950612a4cc469c642545d184a11e84a72ca55a26277a128ca529aafcf718d4a57ed329d332f)))) (k 8 16 0xbb3dc54a06598912a4489264ea0e56aed0328dde28dc60675493a489771b41deebf0a314e2868da64a94253a51bad7e5a9667db444acad4460e5d9ee3dd66d30d122d09779f61fcef122bf1de23aef40e3e8b9f7435843dcfec7abe2f9de8fd5d5a1d4bf24448b950101fe8294a24a1246128b8de53ab4859792f49c50a3e5994ed30bacac56cbd2984a96ef3ee224d5492932d15152513112923488963469969241ca8988a03790d288aa280d642d6a2969335d896a04955255a2b64e4b48b2d52780ca49aa0248aa60ec7))
(br 79
(br 94 (br 136 (k 8 18 0xad0291b67a3aa2a23f3d456824f69a9154427a95849f6328da0952fe2ac6d253d489644247548da43ae7aa6a849792f8fa0e0e6c71663990ebb539132fd162928ec5451d448f3e9270a797a2a93a3b79c4846d44a8db56123e91d748fa4675454284f6338ba479973d24e91a7b4d849e4711d655966779c653889b1ca72acb37dae4659d63bd7e6990f58ceb22cd37194e9912f164c12e6a232ceb1917e97a7a2fd134bd3d3c8fb1f5092c8ef44d2f4f5421fc8b34ce329d3329) (br 131 (k 7 14 0x12747d2324e9fa3e91cf43c972750f24d96a3ecef3accb1d4a72eed66259d534999a9333ad6913338a9b630bf38cfcad49a47290f729cef3acbbb58a91e4b94992ba3c544f5296597649ca724d7e5053524d8f01) (k 8 20 0x1e40d6792e4991c5ee809c653dac752628ed1d2314293075455ee4aa7a3dc6b1e47ba1d832559d44cf614ef72acb31268fb4cef47899518751049318e8f9de599ac79254a323a8abdc8ec4f2621ca324e95bdd13c487db1cb32eceb1d6ef22e264757bd36fe2a4792d4951a699ba87da0675b1cef1424aaec1d4937ba4ed3b5b042cdee518bb176eb1d651b1c63b4d835705aa82e36394e559f648c93699ee7785a9f789504808fe232911c4b91e4b52edf4212911e4b92ee3c758792e4bb6b1f668a833548d4645cfb2667dd1c9348d5a3dcef3ecd3608d326abf29d332f15212f3eccd41091304ba2a4c149c24a3a6a2b976fb0f2a76385d4dc4c9a33551c688f27515ca3b8c389a293132a75f83eae24ca8c3a92653afc84cf58927a80a2a8edd451a7b570a724ec6c587f29e4e2a5369dcbe1ecb))) (br 136 (k 6 13 0x196759f6ab8cb3ae4ec718e71afc53a6622cb529c89639725f97616a53b1dd631df707084a335d55d8e59a6a93c7c75a2a5d97eef) (k 8 17 0x817b8de9386cbdeb2a3b1ce32ccd32e44cafcef19a206a49274666a94bacef5f9a663cbc448d22ccfb84a2a989092269a224b92849791e5654968a044499a5c94254d366ab088999a51bacf73ec29dd644deebf34d3240cbf4b54f45d2748c6998f57051afdee7d9a663d863ac1123255328ea525a549225299a89540847454d352f9ac9d475f92947494a2b8f4d4a6d1c8e91b75584469274666b2f63b2c479a234a02448c129a59524525824a942892e4349125491e819a8c73bcbf8a84a9c4a12244cd1328d8e6897e778b2a752d65a04c49ee779d65f976a6cd4202c6c9d454cd967b9df23045cd13ab1ccd22d425a9744b48b639767797e659a65231ccd48c4eb2cad19666973354546595b014684553a5395a5c982eb2d4ef3ec2445f5193528e4e4bb2d3307)))
(br 76
(br 85 (k 8 16 0x47cfb1111bcfb34dca68a3ecd2549aaf6246a3b2c335965ccd6064a8958f9f671cbc4a84ad96e52a52e479f675c1c53a0e479b2689667dc5c25e51e4e2760e53b4483aa5d63ad6647d2f50d1b8192f8b90728e88c9c93a0ea325416397aef3593b1eacc0d96bf18212918cfe3ee5e47b9423c7d26dca41922a9aa493a3a46e9e51e33031673fa9e97894cbe632b6597211ecb57d6640cb323aa3c6c48972ad206cb41d7ef708b94f5508babb1b4666a88a45472231d25e94972ad5f96a1d6819ef4739428d134ba2e53cad82122a3a068eafda2ef) (br 105 (k 6 13 0x4f358813fa5ccb08b43a4c8f0b31119f9a28192448a0256d9c8b3589ac6ccb4bd1171825a223da44b928cfe05d568da3ea448708391c5d48ae526bf12f958cb8e8732455af7) (br 101 (k 8 12 0x9795a6b11172a567921c9528c46d521fd6a10f3f4d52e5ad8f4651d4d6060c7274dd46bf0732ccba2a4f24a881ad47928c2baa57e16a569463d9fc2f8fa39a4d2e0e525c9f2f126a32123c88e3e946bf2554f0f23224cad94a3a4bd1b24f1e1748ea565697c5391e5fe4c8e95a72a576743ed62831d22b19a390f2d28c8e4475274aed2cccf48e95d9e935299abdc518a92352e1241d17e5f3f9ee3952b2b54f07) (k 8 15 0xa325c8d9822af114d52e30497538971e4b52551349bbc278da46cfe2456a3c849a448343d4628ca94d89328d664d494a3a93907a391d405299a94d4d51d4a6226b10746d1d2e68e88a6a7f20e88a9dd60a78e9071b2b52f25eeb81afc8da8e6095a036cf55d9aa2a8ca531b22a8ea52ad41d7ef73ec24cce398eb77a2e5a9163b8ad28a8ea2a889115ca440f71b24d1148acc5ad474d6364a535a1a5ea911b1ec93488d2b55f93612c931dc15e6e3ba4ebf25e4754f8d9ca60a1d462361fd4b60a1c3ca233d18261c7f1a4f32f2029525ebf2369b97e46d119391120c3597a8d4ee3))))
(br 73
(br 94 (br 136 (k 7 17 0x4cc451667d3ec65966439d6256cb3ad8e32ca13ed4e285de2b54734d7f091c41dea3a894e50b22b0a2aa6877a5ea32cc99a5ea7bc8a74cd2fcc897d45374ad1d4d7121d697a8cbb2ce92790a163a0e7797e3ecb23bca72ccbf3c8ef38ca469a66458b331cbf48ccb3054e5ac6431cb334cbf849071cd23458419e4ad23523539f6b9) (br 96 (k 6 16 0x10f4bdc68fa9ca32acfb2ec17c9b53b2c7f25cd310f8487225e811c4958c8a11fcf21cccb2047154b1c6595331d4632d2b53956475663eda61468f2e2a0cfd0f25d76f70a9a48f307) (br 86 (k 6 16 0xd3044d3f65a06bf45cf73be128e81c85280a2b0945c8b8ca4434ce394a847797e8c9c43dd764b94e29d9669aa441da67d9de759c6b9) (k 8 17 0x46c6394e5f891394654065ea30f22448d549a2cb203070c7279566997e688e33acd38d81f5dee32ecbf34cf70734dd8e918bf2edef4318e6997e9a9a2919d72f5192f13527a7ec71a28f1fc9711d4ad2f505eea7102488f29e91d7bc3c408ea4881a3cafd965244cd3f5d93f95aab294060f4d1460ca3fcbd014769a23c5f9a68e9092a66280d36368387bc250147597750d1245694648cae4488fb3ca325ce2494922467125cdfc7197e31cbf34cd13ae5f6b1223c9737522a91a33610bba29ca5ad354628c519ee81aece33acd38d85347b23c5950902c4ca4792e60e1025192a4d957090ab2916a4ac64849665a98494a0ed116679659742873322cd13ec5cd047de246397f6b5d454d849497254a334d518bb38cbf34e3618e5f85555937292e4a9839294647daa59671)))) (k 7 13 0x3bd0720e1832f2b47dd0c91b2c8095aa4a2a44c1d0341142668c72fce2a68e56088f32c50902a491f44a325cb04ea1df4d22f611c51b350f7518d38d8d12a49d08d535a25d214b52fe0e3dd1b29cbf12b07658e53bc8d56ca42fd828b87bb04ce479de51a3e077b458e7197e999f6a3a18eb34e360def725ca717c8f2fd971d01acc11665ecb34c75c7d8e47860b1e0e5f9df11))
(br 70
(k 8 18 0x34c203075db44519c6cd1de7d87f3bd1f56853ab65e2ec756c4ad15a8123f354560e22ca788b1c639a2478c738d5ab31a2344895395f41c4a5a25694f2f638fb152538fa7f7b91ecb11e465dea1847bdc47b1d0f658f73acd38d850aeceb29ccb34d0183834e5e8dc24a0cc51d051b1ceb34e5ed08d38d99683d3422cab1167f639de3b91e53ab471408f71458cd341858e53cbc759c669c6c548f28cb2c8aa9b07a388fa9c56a3697bdcef21e43a32cb0cb949df0791883cbccb254a30f2549733d27a518d4d88fa0c3297294b4be8b4d0e5948f28c972719a8478c2759c65c4952adf63ec9b504ab65b1c948ad3c973070b34a54d849091c4b9a0bbc19c94bacf22883e90e849e4495a529309425ca9e22bd)
(br 94
(br 136
(br 92 (k 6 12 0xeb2cce313d45522838e691d054f20e75ccc34d22328d32ccf2508eb090a344d8e5596671bec31c9723c873c942a7) (br 140 (k 5 7 0xa714e5abbc5a94ec722c4598e5e48f2cd4ee325e8f8fad3) (br 148 (k 5 9 0x2663fb4c8f12f9993f7d8a18496ac71c6758eb50956a71762ee126bcab538e2ef14e5a95abf) (k 8 15 0x49c3554d470ea718ff0f25f2b0a32acb345915634fa7d8bf2ed6a911de5d96a5994e5110f58d2b2ed46204a35a96619d4e610a352d2f3e87d3a8a71d52b2ec87acd2a4ace55ab045096638d1623ac77d8a13e8a7c7d1548d274cc63cbd4e22c3ea3c9724453a54bb17e77acc31d165546b23d4eada486b23ca12cc4a92e5d96650a2c83bec1d8f65f8ce758631ace62fd0ea7cc94f1f4fb6343ee5e8aa4e8ede712791f63e9823bcc75d85f9f4fb5593356850b1c8f2fc8398efb1464a9f4f2592a2c68ea26695c54750b593de5236913d61d533ae7e2929eb2ceb9789594ecb938c72cceb34c639a7418f85d94ecb31ceb878a727ea6a7a9da6e2ad418fb1c9593d9b9418faecb37794743c505224aab4569845754d569467929d7f09))))
(br 145
(k 6 20 0x255196095a26c876596a45a06a710ea32ac21ecb53accfb2eceb47cd313515b296994e4a4a965c1c839660f65df5ecf95643887b7a3d0f4fd76f70a7232c12b56629cab71a0eef)
(br 154
(k 8 16 0x7d9a3292e5410bf948f25c8e38c9c43eecad08d13ee5280e254d584a68c49253d22f611c55228d455c8a71f5018ccbc16651bdd035f93729c4aa7a51bbd762ba99afca72cc71758bf3bca6a9d17719a71b0a134652a083c972c0ae3656845d90693a8a95ca42a64f01c48e55155da684a97f291e4b92a4e23949eacb1b4bd17b0c1c359664a4548bf94d3cc484a80ad23cd74faa083de4e8f4fd0f4752f7d8b0a9b494a5a24bc408a2b4a928c8eb4d1a487254d11027907d548f36153b2c6241f7122522d33a8898942a745c720fa99916a352c8b9d72f8088fa9c8b9e887a8e8107d22cd1c4ae2345022cd441457122d33206a2a906d4092a72cf44acfa8b8ea4ac0692594754f5492ca1c832a9c8b9eaa495b49a122c7d15265c0632c1)
(br 163
(k 8 15 0x26f194c51d1de638eb38d7e899157bd0d57087699c6418848c2779c6ad2d57e31d5638cfb53cbc4797621cb5284a938cab778ef22cfb3ace38788b116bc8f2a12a4ab6389e9e47197687254465c72f5385596697becf72267d91e7ba3ed34bb045f94e599822b5a65da06475197189995659afdef1b22a2cca734880d254d2ccad2caf21ac71afc9743c40922a4a7af729d522a4f21524a982b529e32cb0b8a8349624792a453ae62b07)
(br 64
(br 181 (k 7 18 0x1462b47d458a343cef4d8a33888b3d83aab51e476ae21c99a8c7b23e5e2549b2d4a94758222e0ec71523e9463d8a928c9b478ad26d0e83b2c5095a4191618e8f51b4cb315a2d48b2cc24e91258c62ba8c9b358b52b48b45dc6252a32cc489164a8f294ab4c226ceabf119659a65f85fa8cea97196a6a36839823ed5a5d48f21ebab2d2f41c45a32ad232c1bd898a8a9ea2aa91a54915b1919656ca75ea7) (br 199 (k 8 16 0x1174ad19474948d2bca3245501464526caaaa8a5d1154c546809ef1225687c2501147310eb34e12348f25dba85fca5193886997f091366129cfb568a9525093acd3465832f08f7ba6e4b94e93a1e21e95cc5414f5013123895b294665e44d2b21e95cc51dbab2c22c77a8cb56385ab1cab4792e59842712ba8e2a30c2ad5f89fb1c97a3a8cc3d97430ad4748ecdc9745d7e2cce387856afc8eacce3779197bc6cb89523c8aa9d4714ac658bead948c48e256ca4a94f60307) (br 217 (k 8 16 0x253453955d1ee3bcf756919388e347d0c56dd4ba86129d5a69d5c475192529ddbdee5f894a134d9391d1ef196fd7787b2c5153d506128e8f28cb045958998a3a4267a949ee8cc6c0a92f90ead9492980c1c7b82a65230a874569431cd34069ae55d55a2123094eadab931455192334360877acc93a2ebf40c4f6628aa528cb8cf734e362528cbdd6f15393afcabb1c5350193a569da330f658a714647b1c639014661e7bb2ceb15a51afcd308f6394e28d7e4253d4c4694a4a9465966989c6394e28d7e40495ca453c6596698cc21ca7659ee7d9de719d628d7e698fc4d94e419467d9de719d65ecd13bd7e699ee5e52579069ab483a2b4a5aca45552b949ca3cc560f7d) (br 226 (k 7 16 0x4d28aa6de4611d429a5a9df0732e56535891c545728699ca0c8c254d155b295c4bc87134652b8a933d08bdd54d2b552348e594a7b01094b2ca3a693dbab122521cb1b451d55a1d58221ecb34e3709179988839c6523051b84c54a2a9b192528ea321467f1842fe528cbdc8f38e864749ed0eae23a8cbdca6c9c8cc3d964c5555d4f74f6364651d608958874555b294060fa1) (br 190 (k 8 17 0x12f1a51923298851c5531465012027b97e24c48e334e5f570759a709212591a47911e24aa65f751294051997d344052951a32710b323dde45494a334d175c64c53d45529759a634ce31b0e593a268d8f731cbf9492b2923cc3e6280a32624552cc348b2b50d22c8f3b12e9292a519ce91920287a33892489ea768da2695c254512b84d0431d0f4ae123c95331ba91938b2cba830cbd4da28a1de45f9f6699968dc243ed8e5397ea998a0218e659a75d39632202a88eb095e68234ca9156659a6e594ab4465414f51542656b8859c24a946515879790e4754c5414655a72b042eb4157692bc834e56b1ae22a4d356d15a52d6522aa3bd7195ca4e51e62b07) (k 7 18 0x19123294d14e55745769a1a8ef1196397ef7568a3464e238d1f431093de87750ef639d67191743c28d8ef7a19a75701869a56ca52b475197b895bdd4e5f854a134d1c64e4661e28295c2531476ea3dd0fa1b2c5354184a3a3c94d8cb0453602dca2a1ca80d34ad94951575154a7120d31a8ba56cc5714a4a898294cf6123de331b0658e2a6cac2a4be43ab6524a60307))))))
(br 181 (br 28 (k 7 17 0x1de6397e2ba8cb9122b52cc3c8ea599064d8531d4452e51ead083a1e529ea0298972a11225a8f25484397ea341cfa599423987d2fc914d8bb4790621c6523c7d538a23050732cae29ca126c913a8549728f2cca728507304d24b) (br 19 (k 7 13 0x41cf708f5d9c651bbc5193628d3d4a52e43d1647b1c4b9365697259afc3f11643d2e32d075f87538d1e631168797e284ad2e4d67b8a32e4c22549b284ea28c9b5da1c1e4755f91e778e321ebb23e86538ef29eae1de87a3ec73acb311f77a06439d67baecd36084c52949d4647afc77aecd38d8bf0755fc9c5fbdc5494f0f658595e5291e4b94060e4b) (br 10 (k 6 14 0x1c4910a35f97669c6c5f9665dd0c42519488e21ed52cb0752861221d528cb04346525cc1c2b47d2d45195a95122b88a243a6cbf184d12861225e8395a47a84d1948c18c83ac25725d) (k 8 16 0x1d70f41c659664a52b5dbdc41cad5d9c651bbc519725a94217d362ed294b90f4591ec71ee1ec7d359c63aafc308bf978bb2ce2e3dcef21e77b1c5196abf2b86c838cb2ccbb7b8bb38ca37787922c7b638b32b4b95f8cc839ee7797e2443ca8c87a2d8e3f0f64583caecd32cd2e2e57e2e57738d1e6308f25c915a96651859465291c55a17659e2456ca4693c883ca4949e5095085fc24b338d728711e4a57e465de0a35d906ef3ec0a0a8ddebb4bbac7bafc51b8e86538efab85193645b1ceb11f779d67baec53b8cd36085191e7bafc29dde81aecd38d829e9728ca926cbe539035fcaecfd1ef713749d1e25c879fb1c94a0229cd18ea268cafc5197e53c3d96142539a3290ad94a7ab09e4b92522cc060e4b)))) (k 7 18 0x11b4c50112a568639a70746c8f28a77d345ae2424ab5420c72d60e1151ea1348d3284a32d5a32914d624ad50de41a6629ea534918951989535179481d69b29508729163962f29569e4345965d825c9b2ed22cb1a56a176b52ae3612f358c25da36912d546146913a8519f58214980a455a252ad3c8c734cbb46d43090792446999916312b8a44751f469306128bc641e4a184a0eb9)))))))
(br 136 (k 7 14 0x9526a4cd3d4d4fec787f9391949ebec70cb334d3728a722694aaacb3ad8f2f075c245692a66d04a72d58e27694a6ac72cdf671c7c4a8afa3e97cad5517953512a48a794ab4bb63897b1ccd2ec8f1425d99ad372c1c14e48ab4c1639273acc759afc22481246123f851c2542538a314ec746ca395aeb6096623ac75a97229cb53057618f2f4d51d4a57eef) (br 142 (k 7 14 0xde6948c5d0d123f13638f725d7675d5c4a4d340881608609eeb797ec73beb291d3447d8e2e5df4318e5d9d63be9ab084d4756392e5c96aef53ce32fe86a30b351d355f8b52cc811673548dde759a71b03fa055951d352069a9bc54a6a8f2b2a3d7dee2a4d15f94728f5f49c93afd8ecb) (br 148 (k 8 19 0x22cef254e291ab4cd34448d5a9aa242b535639a6919a2a119a44883b2ccd38cc75a9420eac713a4aafce2284a91c73a41ccb404e510750a366699675428b5344cd2869a10e3fa3e4d8bec718e1bad44bd1f63b34b334c8f38c17c8763966bf10917c9b29d8e71966ef56a04389a244847ad4a91525a9c59d0d43aa14639664e96a719a66697ead16a6c9a2669534d40a6a5118e5f8cb204713a85907f0f58e659a68156821d8e2aa4665ab5120d338d164da059a4281a27583a025d95ac7334b3508e35a9744a96a41ca1224b52e8b5a68639a24e97e5ac1ce2428809066996a95c1e5e2ec549c6bf4bd1e12aa93348920e419cab52759669) (br 154 (k 8 18 0x1c43448b28c254493ac112450897964a1608925cd6444972b08b4b12891469ead2492e583411422c851a7a8966569564a12e583711425999a344a131ccd388711aa9a13a3e96444a3275153711534f512148b254a334727a54b95828104bcb359609425c8459a2c1448593645a42332d82892e682112a4972c1b886897e669c435534166564acc62a6e2524a94668e72959395a2c1408b45097228d0746c4e952cbc4834522509d69a274a1b08593948f344274c65d881479a275608e404e1ca82c1364d144859364b95099a4a8a9344cd2541651268b0502450e24789d65b3aa6ac20814e91e5913a80c64a92e582510d91650222c20d12cc8b2aca32816092d4a99a205423bcbf5c9741730738892478951f48927596224a108f448e49d60868b2c50a3c9e9124eb050269) (k 7 14 0xe53d2d45692a5ac05151492549122e59a74d1968c72ccb51a7498aa02394ad4c491254b5404d1bc9648aa628091e659a45f8a6ab58e6991e292a1a5f472b52b608c73dcbf48d97090be9cceb21d5a10ead20d1560883345015a8d140596891966693a5aa2ad9))))))))))))
private theorem closedC3 : ClosedState 0 238 (0x2005004000000000000000000000000000, 0xc001a480000000000000000000000000) :=
  (br 97 closedC3_1 (br 91 closedC3_2 closedC3_3))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,true),(112,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,true),(112,false),(106,false),(103,false),(109,true),(136,false),(101,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,true),(112,false),(106,false),(103,false),(109,false),(133,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1.result

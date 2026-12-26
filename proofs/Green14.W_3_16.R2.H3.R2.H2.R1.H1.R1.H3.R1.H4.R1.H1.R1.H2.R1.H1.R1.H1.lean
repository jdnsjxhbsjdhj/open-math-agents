import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x4020011004000000000000000000000000000, 0x104941c4509400400000000000000000000000) :=
(br 143
(br 151 (k 6 12 0x51d570bb9ea8ed732cabb6cfb4c462952aa8dba1a62a0c0c50ebab3abeadaaea7a7653d8f8495756d3bbcaab33) (br 145 (k 7 12 0x6bd055d4c4659ae31c915ed5718aa18c563aaf5db88629c35754d4fa08c75ee7b3f0cb3dc568eed7a0aba0e16b9de71997799e95b576634b2babd98a7085baf765314e19f8d7a1a6309212dea625ed4ac48659e68935cb2b8d3d628cb36cf3a18911f5317793d2c6addc5c339) (br 157 (k 7 18 0xbb3447b996598cb5d9727d9b66b84cb1a3e9127da458e3dd6721cdb1b6c717e2e67ad7bd95d5a49d4c53dd294159c9ed3d4b0c7b2a6389cb86be3c6bdad4736ebea914722d1b52ccb36d7e2c53313f56aedae152bf2d4bb7b8d72acdb11e65d058ee10cb2ecc77b8f7799b68dd0c1436b9a2ad23d7624cd72ad8eef055dac811c6a57b90ea39ae4fd1b4e4f338435d46a5a08e32fcb33bcfb35f06c5) (br 163 (k 8 13 0x1b318b7161c2ecb55ba4ed10932bcafae2a35b98a50d5f28c7b1c2b8abeb75db5c38dc24c90e5bb1c7096eaf83a962ad183505c215ae157d233d6bb2c49d3f45b36344f6a589f1ed5f5dbbc5b96655c9f4fd965c8b763bec384b75d8c3d0c90a72e12dd8e0bf0cd8e5a976e117eb7176ef9f86b9574c88b5bafcd12b6c79384cb063aabe4e5c250ee2bf141afabe36db0a335e422fcd1314629a3398d814abb244b525d1b5fb845aadcc59f8d73464ef3) (br 175 (k 6 13 0x55cb7a0684ae33d52d27175276aec9b0e2dccb2d665d5dee2aedb818cb2dc55d76bfaaadb057addb6f38d8c518ad71aebf93862aa65bb5c62dfc5baee9741127177b12a7572eb4ba0cc533) (k 8 19 0x65d5d6950d671974f1f75b49c569ae4e54f50d7f5c55b554d75586b957571574b56d261deab59d5553d5b4fdac2755a386725d9715fcc735d392ec6ba736bab8c1a7357a19716556b59d4f27eaba72e13bd43aa8e150eb6db15262848cfd7b2f7694e69e1395b9af7bad897a18af36e4ef32128d82af7d655915cecb7915a659f6b9acb7128677b122dcef5cd5b50ecb699f8f3908db9aeb731c40d1b5f9134359eaa36ce30b79f95ef3a78a1b5d8d58e4e1e6aa9764bb6ebaaef1b31c8d9af571de35d8a1aeb73153b3f287031af27a08aeadc6bd04a0c9e965f4e16855d1c25ca9681de45b9c3090cbdf5916e59f9fade5f4efb1ae6aea07712ae81a97419e85babb4b5e42d4c724762ababb6527eabb2aaad066353))))))
(br 98
(br 101 (k 7 14 0x971e74714669976152a321243aed3e28cb52ec9f3f8ab284b52eca94b8a91bd6f48d6513e54d1d5f0715e24c5183adc384b713d4183a5ea39f6818a969b1c2a68e4be6651cfa2c4a964454de4cca1248e7290a86c88a91c253bca84426f250a3e7a152693854516254de5438c96959c59465a968d9d55656d710e7996b50431cde40ced562bd6ef7) (br 73 (k 8 20 0xe32ec97425330a3bccb79f92ebf30d033ec27691a7d53276a9c0eaea08812c57e5bcbf3ce562ae81cf5195052b9f8a3a672bb38a34ed3397b5c12e8e9788f504bf6ba06c712ea98b2d4c27d534e4e160eaec7acb4730e9fa9699ced234bcb29c3416b89f26c54d4148e72ab13ec32ddc6277572769ec8d4d2dc4f4bc2a75bcbaca9ed058e2ecb4a8a3fcfcb48ff4b79c1cb32aa4fa5648ede20c9fbc844963392a6bbcfd435049f96a63ced23b28fb4ad3b117832567f2c64b2ce8e2d37329b571c36518f3b9e883d1cc34f53b4bca3cae66ef) (br 129 (k 6 12 0xbf31c34a8b5f2c44089637ad6c313e5797627cab2bcbb7b89593ef753d7e63883a7cabb0dae3dcd7266a59fcec5190a35cf7530ba4f4de3d91a4096252a672f) (br 87 (k 8 15 0x19c8528c7d9ee7b31eb5bcc8723438e4e83b0cb125e166a341ca94f9e60df071e65f9c7273bd874711e1172b1ede61c48915234a1497c1c49d414bd31bead6f34f84c5417994642a7d1a4381fa3c9f284972de3ec1cbf619742ec9f28e678385f98e7519cd74791b1fc310ea27cc3189c49d184979e44fac54635c3fa56b2d1d2f23695cede6a513a469863c9621c65dbdd4f272ef4fd2f13ec7b78ab28cb7a14f330ca2ac44a0b1bcd146bc24addc426ce3aeae3394c4b8973413e8ab294b154c8c3ed3e799ae3bcc735d2f51cceb7) (br 80 (k 7 13 0x799866998e891ee97a773d1e69b4ac3bd8635cc75596e798a33ccc32dcc7a38f730cef35cc79d8c74c53b55e5e6727a7b93695b022dcf32ae98cbccfb113e93a5e799f67787128d076389727cf33ed861e652a8e97c1d2b6bdbc106ef3dcf3a787bd953b9e937431ae8397620523559e6a9) (br 157 (k 7 13 0x7ba5e5f9ae8f1762edc6266ab6b987071ee6bbccaba56a089f38469aacb1478d71c661c1cf68d84fbdc7bafcc338cfb35d075191b4fd2b7996c3bd1e384a50e23c9c25b839e64d0c71755253cfb4bcc7204639f72355966798c7709073bd8685) (k 8 15 0x16b48d47186f315284a629f102a3b849f8232e259288ce53d1926e8628633e6446e7e98d05831fadc4f91a70897aa6599bc3591e59a8681263235584f99d435b835d02b2a46ab54d5c5052355a5ea39e63bc9735d8635cf3144671af575beac97aa6618a0a66a9daeca2e9453850255d6e516479d16e5a95251e122dcc75c8c726c71adea1936a3708e335e62102ab30cb52dcb31665ba745aade2acb32d45d3ea7c48c8155aa6af8f1ae70afa53d415955fb59e62d640c1cef618a0aae9f3ccd75b8a32cc9d27ca9a3e0431d23559e6698ef27c97618a331c849446755d6f73)))))))
(br 123
(br 145 (k 7 12 0x15eb72cce31951deca13c91509415789f2b691506764ecababb1c11970a3c9f63aecb114655857a4c9faad8e588c75993f57c6f2bd76d72622acb913eb72ec772c6ca142b3344b92c4bb1a4b716e85ab8a3a56b9344b12ee76d3) (br 157 (k 8 19 0x312a9385430af4fd26a394a83946bb09a578b11362da7c93bd95535d3126ebe16a2ee3c4896a90a956b51c28d3d4f8774f4733d8c40eea322cb5c7a563f27a4d08fd58b53b97261d3951a7a9316a69708549ec994c4ad778b7a8e933ce86bf11227c9926ef617e47a7e9329e9faadc22d4af2959b2fc4293256aac8777893a1b1c77a86d11524da864393f2fc8d50d262beb5aa48d24d56cb052afca1344b12ed3e28eb927ccb19652ac4bb4386f31ca52ed56d3) (k 8 18 0x16515aa0b1c559a3572ec692fc9cb2ca10b92b49d9e869ac4b51a68a998c734ccba09415b9032bca124e57942b74fdac2fd2b2869ca3765499ae2fc932eca52dd5e2569fa4cb1262b72874165942f30659726b97669aac876ccde31e1e97ed9b2cd1408cb2bcb49a34550ed62ada120468daccba0858a82cb282af294a1798d115acb17654abca15bd7c34cc71bc96c1869a7cf638c5b845add72d316e43b1cd7428b327ea59193bcb750eaebf0a3abb12a1877adea59669fd5d7655d8950d7ed71765b9324594d116992a4b762696c712b3bd7e6b8386aed996ec4d2d8f8f176464a1d5d7e6894b2ec8b63e043128f13c5ba7cef63898a56e13bd7f73498bb1725d96ed3176d729645976c7508932ec5da6250966d112693afcb5ab6c757858c64d350c26632a1bcc8c97e2fe869327a57add9747)))
(br 113
(br 119 (k 8 18 0x51d0730cc72b434cd126cd63e8c734d1e145a3ac69cd5e620c44d14b3b6aeaa54d414ed23ce8bf31cd33471e51cdb15268d046dced23c086395269a3c7d031606f220b522cd56e61cc9130ca9ceeca770b54ca0e2951e5b9a4338bf224b534c9b344c74ca36156c336cd32ed1e518bb31cd15b95aaf0b54ecaf294ad618c75b9276d84dcc5a269a145b87b3e8a346c7b2de624ec8b2958e2f6af22c45b1d862dc4dcc5a293) (br 131 (k 7 17 0x16e93b0c7297644b1c5b94559562cb0e12dcb12d44f912589e6a965976619a64bd6f14493688578af2dd625ab2c8326c93b0cc7bc8c734ca91868912f2c70acdade49952cb186638a92c59779d789316a58952cb0afa125bad4a9658ee4dde73a6b15224c93abd862c4b5658cb25cc7699f46196a3f95e548a928d6e5d8e12a4b7638c72dda7551264f8851a53b2bc936196e5d9a68f) (k 8 17 0x97588f35293eab956a91537b13b24ccbbc8cb4ed57596aa24ccb98b8451d1e6588fcec64d319649adca093da9891504d39d9659184791a8c96e930fa43b2c245c28c9a73b132a0abe8e48c9154c4999648d1c9fa32bdceca3d0503bb9234ecd30cb709654ee3269d1ede34c2ec9f7096e69a33790bbbce5d3356d3d084ac69fd6c549737127f87709a61ac7d8cd1eaec70c72dcb2a66b7d567f4f157af95769a8e1a7571a7479f8d311234ef29ecfd8e55c692149316a56b2d6e55d7731e06196b740e672f1e69895a4799d28e72de48f2a657dcc57d957e5c8ab699a236d8e27279abd6e2bc7d23c4c5325b91ebf348afadc54d5ec3262d125ec74289791ebf34c6db1e0727)))
(br 153 (k 8 16 0x3448532c930b72079b9fade23269cfe762fa58d5c6dad73baf8c314645adca11a65bac4464e161cec51b2c9f9625c84fb2d7f59986a196e9316e2dc8f4985ba4d969daee8e2ecb134c5d926b7162cb97b5c618c32e447abeb7284a3ad6b7957afacab113b034bdaf272764ed2f6b8c35d96e688975eca3adcbb658bb2ad6b4bda7070b750850b0cb7588db294d12a4ad08b6badd0a2aedb29a1d573c19c3471aea28b1d5d655ce8e152b751cd35f5d85cd46c3344b98e13468e51cea6daed2616755d075db0cd7176d334676126bb4ecd734e5eef0e1a3a5e8199636e7636d2f3bd6527e97af677cec8ca864eddea59966dd1d26c7) (br 93 (br 173 (k 6 11 0x2a4ad6d94681b1caf2dc4eeaeb395e51d7eb7abe51cabade7ed715e499475deae8195f9dc1c57a763eeaf2f) (br 178 (k 6 12 0x9c94d9fb5cc753ca0a76ef24707332baac23ce829d8b797e9db5caf41cef9c90731e125343bcda248ff571ae79a0e77a445ba0eb516ec79f9073ee3747) (k 8 20 0x41d4f0d72bcbf28ccb3ecefa98d73bebe83a822dd4597d5c5fa863bccb3cd07498f36da473b16e6397e3eddf732fa498c735db7032627d849a86750ef2dcce6ba8654d7c2d2e6e13cd423bc6ba454529f735789f41cc75fd2f20e6399c699debf10ea90b76b94d778b74bdf683a4c3bd264ba5e23cef34d7e638f68d8935ba0e4d17ea19a623dde3d9468396c24d6e5fa36839a4838e149a8654a8451531a689346cea43abeae1a6a1afcb71524996f073ec548a323ca924c5758b5cc76586da3ccb3cd31043a3ccb28d5249a86d741caf8a966cbf41e7ea59a6ef1de51996c79dd1c54d2fab97d30d5381ae69da463843a8c743a9a70a37570d395ac23ce8a98e048393e5f9f67798f7307b30dae23c932947b27dde79cee8f6f))) (br 88 (br 173 (k 5 11 0xa14ec50a762db4c5babdaf4753c5fa062bca140da7070a115adb3ee8e81c9c9ea4f2f) (br 178 (k 6 12 0xef41c45a9a9db85952e441d72caa729d49c9face074a1a4e912a53ab889e9579fb5cefae8cfa4f795877a61ccb4656a143275c71a34c69b842c912b8a467347) (k 8 16 0x196d73ed430b797a9a91a77830d32dccb33a86a10af618af5c8a15b8af2dd966b0afa98b69794d65a0650a467f13b48dae7d9e6978d726ca9839de5b90761996930d36d95f53696576367d877a4ec32e455532839e647afc6997e5bb5d5e17f2b36d1b3ec938f323d7e2dcbf6babc49d5e5bc0877a0ec32e4f33ecdb15e47afee612e57b5d2616ecda86d30a33e92e49a8657b5d4234c5195e284a369b5c69bbd079d8d30d3385191aaa65b8b79cc1c16e9ca7d3f6989f23d462a4751a62b9f55ed728a51cbd974712f54d3b37877d4d2fbe8ef4ed2f32d262fccb40a4617157a7eef3cc9741caba7657b5c79afc0c55e0c75626b02b98b327d429db4c8c9ae4793e464d75797e97b2e8f6f))) (k 7 16 0xa1424a6a335715ecd9546b927cab7a24ca12bc77dcd034ee123bcaf48b0c6b9de5bacc52d274fc5babc499864656f574edae818aba7e45a7681b5db6b90238722ab7a5cc6457c9ca92ddae16eb91af09246f22bd2740d664ee86bf16e0dec348cdb2dd721344b48ca148b4c5f9ded1))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x4000211004000000000000000000000000000, 0x104b41c4509400400000000000000000000000) :=
(br 145
(br 143 (k 6 11 0x1632a465ac7353144cc96ac749af98a6266aa0d3c53d739a94f62cc4d11b65c9ae5d91a35ccb628a5d955309) (k 8 20 0xb2d7dae14583a8cb14fb14a70db6b93e62d3d6f2be25ab117665b6e9e2c56752e0f332be9dac61a65d9529a8a951632d731541a7ade09131533a7b5c87c38a0ae34f29f63b3835d6f8c9a69aa834f53cf457d3531666438675252d58d33232afd167b3f0a7b0cf332e7a26a549a659963515973d14f9eb15af370a2c1d8a232c698a9ad3c5bd4f83d167aaf82f3454e5636b9873d59cdb9b848a8b3d9fabc5d9266285598a53cf53352e0e27aa7314879bb1c6385798f459ea632f176689391f58a1a73718b074ae76344bb578c517695a76d336c56b1d7231d3b36eee2acb12ecb3314afabc95a0f3bb1862abe54b1cd1156549a2599725db4cdb8489a98a69d6cb31a662cde6227a5dd458c8b3af88f57cb369ae44f53e4655e36ebec727ebb14a52d3d20552144552a48158b15aef7))
(br 154
(br 152 (k 7 22 0x56ce336d271c73719e6d95679bdc9fab6a7a8218f5dd6f2aeaad49e75d645896057d505751b64dd0b925d4deaeaa917263a94b1ad6ca0a379afcb9146cf1e651b5d3a24ef333cd72e58b1f1376ba4eaa92f6792f315760db6bac679a745feaea7afaaae844f95667b15ee7195d6c599645816257d5d63f21) (br 147 (k 7 16 0x33d1ed71ee679c699ce56326ef30b9abcab2e59e718e33dda6162a69f4ccae45a5eeba94781485392958a2569c972cf2956a56d651633313ebf9ae7d98b3d61852b148f0a367b5d7e63c1c395635249c9cab1d6d9ea986798f3958d5628db6315e71f19e33cbfad872b3cf38f9c66d8bf36def1b) (k 8 23 0x2fd6a2731f52d37908554e58e31c99abab1c7d07485725252131caea324de42af48831d73074d88f264f35293731c9ec1d874f0c8d756f5ada1594ab98f756254d58632a4a72a09574e5498f8db54ccb908c333d4d2644ad332ecb967aa661c1c2c4a130d22cbbb91f48447d37519322c4c565ddf2a2c54b3cc873dcdb47c6daa665c846193747d4647d3265ddf1633cbb9b6f729eaf9e66dcccbba6f2119eb59266d9e71fc08c53cc5fa7b1f13d79c86c6d7099a7ad7ab93d9ba7e1759ca9252bdc4fd5d52d4f5253a3890e9bd9433cc55f9622c6ea525ef5b1655a58f5356231e967bccc488bada5721eec1d5f2a535758ca933d83829f3d4cdae8f0a523dae58672b1bdc2d33d6bac7371377ba66f3909071b667bde373b)))
(br 151
(k 8 17 0x2bc8149c2bea54c68650e76958aaa3cada793165a4ef70af629722e54f4c68669a4ee327693ccc7ba7a31462b8c62cf462926f70c534cd17ba9533a28afad6a7b16c79742eddc99a947ba7a99a4ca2a7a296bebdd8d725ec5794a95b14314d12fd4b5f9d8bf33c811a76b2964f0717e499026d89e902bcb426dd7cb5896bc9b6d349d9e33d3a11a549b64993632da6a1cf57617f6b5f45d234932c6b792b5c56349af2cf6294a19e65a4451a8665aec579725d94a499a2ad0a6a92c783a7c678cb69952a1cadee13ec73ecdb32c93b3e67090915f55262855dacafb6d721c4a91e7433154a2fcbb36c53ee2bf9cb432867119e8d292c52a61242450e133d21369554afabec626ea4b16631f)
(br 157
(br 109 (k 6 10 0x53e86f72fc679472724f3f27a998e333cf39388f50ce37b8d750cada785abdc5690ae39bc84d7a7e9b8cfc19a71912723d7e53d9e15ebb33def1b) (br 82 (k 7 14 0x2bb0735d275196235d27908bf35cabaf70731ecac50ab264ad50c935f89ca3c8569976126bf2bc6ba724fa3c5a95e5dbccad2164226c5f8fac52a52783862926a1a4ebf8dbdc2fdee1765abdd4f4f95e9f8f746c7b938ad15b3749d8e49d3f8c8af0a924deea5b1cbb3460ee320e9f9219398e345ef33) (br 73 (k 6 12 0x1c662afc233579e97627d392eeb699b5c8cac672b3c54909698cf426868dbdc7bcfc7bab6122ca98ea29733d27f3356ce38c89732aa2b662fe125cd5c518f2a59627b30e9bb2e9ecad8b07) (br 181 (br 64 (k 5 8 0x33cbf31c54a4ea1c2531062afcfb938bf8398ec30fa548a2cf5654ce32d7) (br 37 (k 5 10 0x34cc727e27dee638bf83ae5310f738d7e699323d95f2572734d9f091ee8397eaf0bb4ce32d7) (br 28 (k 6 12 0xd62d9f65da7c6920e7b9ae7b0c52ed3ef3166568f62ccad2ede68d0bb28cd35c9aeb119e999625db0c638852b4a31ec8d1a69f84a6241cc7619ae6f) (k 8 18 0x2e4d12a441d8a5da7c1c48f2153e6913e4b9425195a7513d28d9e999ee9915e6bac4719766320e988d3939aef324e4f479838af7b9ae2a51a34cd7589ec112c55f8f2a5a429ea660d7478d53958976c31a69998e33cb32ecd131cbf27faf1767b24f4134d5e9885d9a6f71e455afc7ba8e1249d3f27cbf41cc7618cf4ccbb3ddae6f05de1c354e53e3488f25cb92a49f4688da62cf4c8d75886983554a7c69172689528d2c4ae4fd0735de620e939ae9f319273dd0735c8d1ae69ac4f64853d4cc1aa72b12ed861f68397eaf4c45f9470918a999625db0c8cb5cde151072153e5684fa3c85348a12d48528cad3a8f631883a429f7989e946cf4ccf718cf34c8c54f5332ed8631c7b97eaf4c47b8f22ad7e51c24d71a662a665db0cde27)))) (k 8 14 0x4fc58a435b06951509478f268cf458a425fb8c4d98a11ecf38cd1939a62fcd124ecf34e128dbdc629864dccc3dd7e5989f21cab6385496693c259e6b8d726d622753324ecf6184eb0c9b629273148d5045898a5a95b211871b1451a67ab2c6493a8709d0855b1ccf35cc518ab127a99b0d410bf344c74d909a18f35964e6293d59633a1eb87b9c6bf2ccd7156c71ae84b3cbb27a67976c31864da623eb178a19e5f98e62c9c5f98e9b0b15f95a5998a63976d71a25d8a967c276681)))))
(br 160 (k 7 14 0x1c73752c53dae52a6f431ae5c89d2b4b99e94a34cbf7b9c72713150dee9f99e6185f9b6cf0bf345b67bb8e4f1b19e33d866ba9e34cb92fab2a7ab5b3c9ea9ca50b9679a2699aef738e4f07152cbafa08d6dd7d7d5c94a53c2369f5f6b85d394f315a3ce9ed7156a5a1857b2a52b6cc71b663aaf392729f10e6db3c5cb94af96663aa667b5c2e4b3678db68bce4e2acf31ca6b9e6a9c9e631f) (br 175 (k 8 16 0x53c99e049e8c2bc9870951431ccf3ce4ebb927b193d4cd8641dae2c2a4cf5ad3dd6784933a29792666bac79524e6be0458d435267a7bacf0926745d99bc5f4a49a47d2438193a9e29269605ae33c8d264ab30e125a533a2a040fb5a522bccf52d4ce4e50e9e49d4f605ae4cc8da66cf234b4a6499a7c9ea7ea59768da66c3849694ce8b6b186155ae3e89f394bb35e12a2b6c5154f49d9e515271ed624f5332ed8642499976c324ef323e93a7ecf212a2a4e6b93361ecc93a8a84e84de35d635152714b55c25024cc99976f321c99b0d4a4253f58d271ae9bac6a2a4e7b27e9ba368fe0c93a8b5734db753) (br 178 (k 7 10 0xd35de12cf11949e0c49a62f318a8da3250e1298dac50d7b49cd384a32db11f50e9e4650723e8cd8dae19ef319ed758d39938c55ecd31af431ae43ac727848a319eab98a51a4eb3c6c6d9463cd6393af662c7e6353) (br 181 (k 7 16 0x1ae52e0e84cfd4346cb48a52acf362909a1c7c1af5b67a668fc9c95aa6a5a7e244d14cc4f65672b3cc754c2cd9e6995ef336e4e24eb7ab6b3aa6aba969fa9f3d4cd8627a7bc9d7b34cca98ac6af2a2a7b196b861d699e9eeada6696c9cd346c6d9574384899c9e634d) (k 8 20 0x5e72a1761249cf53331e4acc73021b91e9fdf64e237272bd8a69a32a1847b1f2753d454c469c2472236adc9cc534d1950c93af2a1a7a99ecc939ae98a139b2591b4cc8dc9d1950cde30d3142526cf3024868a4fd3728ad72ceb1c9d029897956d3324ea7cf4de49bcc26e8de0dee42519bcab6998a1c25219eb6c63f06bea9a4c5e650ca5cfc9f9bc9336d9e5d9274fd4b4ddc64dd271b74f33d3f998cfa8aa785d84cfd3727e84d0e7a5e4895a53d14998a12c550c3cccf36e93278fd4c27ef76ba6299a4e35d274c50912b56e4e62a868c9bc465ae93a128126284a4d9e56ca5ccd8650ca1c251b1c7196d92720ee328693d6caba0e9399e9fccc4dd8aa1a4f1fa9ddc605aebea9e6d92136e8a1a6cf8491f33cdb0de4cd1b47db647d3352d3c8fd8c50d464cccf34db709516a771)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x4000011004000000000000000000000000000, 0x104b43c4509400400000000000000000000000) :=
(br 131
(br 162
(br 158 (br 190 (k 6 9 0x48d5b12351da62878a3ed4e2a7714e56995b2c6bacebc90e48c49d4d4254d2330d73491631cb5352d27bc95349e72afa9357) (k 8 17 0x17250de5395849d95ea4a6e96dc569684d495448d5f54d4715fb96592b12295dc67612ed759d7933ea1143b90b74b8aaaea46b9a493bab8aec8d5f54db94ecdcb4b49e88a9de53958465a76a4a6f711deb8da78a54ccb0ced89273b17946676af939a9d5f428d1856e571659392ae65de5695c56f629325bd422d0b0e3d2d55ef2276bdb1f612a6afd5cabe352dd096755da18c96190a72a495730f8f58c96aae195539dde454ef309465214e549746ea31ebdced4957ed214730d965856754d5f9d8ef57e5a2e6938d25aa4a777517b4ce7696e84a4a765493234d5f5c98ba90d759cfb2859658d675a55f3be77b5b897465a9ebca5a53e925ac93163bca06761033baf85d91eb5a9f71585190bb24d4349918a4aaf6b292634fea795)) (br 153 (k 7 13 0xb99715e65b472a76b1956849158cec2aae16597363d42d08709aecbb892732ec25aca568509585719d8d2b66d33537b3bda1968d2e345c8b72e84b79196b1a4cbc6052d14658e54a4a8eb9df6f24ed2d3893b6052da69479bd2c778689634932d2d978cba3a9a49cc53be76f7) (br 123 (k 7 13 0x17649cec2ee776314a4c9722d652a8f3b28f5762996555a2e31765199632ec72b0a4cbd271aeb1d1e96ad835d96a4cbc439af4795b4c70979634479a63ea2572276afafcd3528b96892d32d5f52465cbc93ced624bca7504a3ad295a833b32d8af30b15c96e62c591f5a10bb5096b8d177796381554758ae4bb6b8b78faaf2843eced8a23da323) (br 113 (k 7 16 0x52de452d1d2712309575176f25bd4609b85314c08835d2af53a394749eb6314f34b08d2941924f95bc93bb193b49d0e48c8f1977b2775352696b133a31cb73bcbb49c5db4c54b2ef232ccf23d622bd3b6293b4b7422ecaa93e5dde72e52427d8e5da4e659a634d8b79c68cb63e8f2f1533ce7ea5a4ea6857dcccb4b65e0fa47ac4b72ecb514d57b14a999e62b0c62ae68f21) (k 8 19 0x1270f334d8aa9afc55d8abcac7752a679c854b2a691aeaa727691aa6b11973bd270c5519625fa42a5d4cb3d36569b8bedcd2d16349978a32c5759d879cbd274eef2cf14a6184b1fd4fc68b9128cb4ec72d08f34eef2308d322c52d2369916b70d722da72b2d4bb4ec5da5a9dbccef0af69afc2bd3b0975655d3b5d4b2bbb0c2a5a64f89f51976152d34ad575788d57d1948a7634caf22ca323465708a361b2d622cf3b54d2b30ca59765bac6afbccfb0a9579864c97211aaf256a9a852d58b4d9e234a50e165cbc2ede628657212aabf538d32e2bccfd814ec7d9869f8bf4592e5dedcb18cb698a32fd21ab9574ee964b13f504a734db93859634cfb48eae7f1e691d3d8b47)))))
(br 167
(br 88 (k 8 17 0x24e911047d29423c919e6d7a48c39d8bb34d23ab9dc6998616e5a9c29ab3c41b0eaa0dea3a6acf30cfa3cd234793927cf313b338a25491ae50fa44ad58a52cbb4ed236babc918275726d0aa4d57333384a51767f2372119e5dad4ce3ccb548cc3c28551769fae45796ae1128cf30cb53e83fa46aba67494e65aa11c63cd9e5d8bb6bc7c6047d24437ae68da8e5bded354655e15e4f952550b4418ca4d95a9112dc4b3ea39027d6b88cabc8b619214e412e344fd574393f55ec690dd4549b5c2cb) (k 8 16 0x9bcec2a59e7198a38d1e54d359f94d5d8c5264a914291385093ccf49d91ba399e32ccf8f92311eaab8d1fa5891aec91a3d3f9ea1c2c6579a6a3c8d3b8495b1c2bdc7e964253b294e121269a5a5d0b75d96152aaa68904849c279998e32ae4f2f1634cd964ed7618ab751d3b264e113962aadc616ea3ccc97d2da64cd37272a5a32a4cd4a5a5b2f12db5ac6a58e157ee640d054714a70cede6f727a6585cccb47e6a52e0d71187774bc65d1c65d4e664bd4728f3323ec4dac62aaa8fd4c30270b148f62d5e3159696d6dc64bd775ad4157e961865c94a70d1d5f1df412e68fd4e3721))
(br 132
(br 95 (k 5 11 0xab24c55bbc49b3c176a9386764996ecb30c55e8e97b4c62a7a34e8e97cac9da8f1b) (br 151 (k 6 12 0x11f3144b5de628b72a4e131597330e13166753093295773b14b51ec23be932b133314bb658c56b93367beca5a5a57ce1a4c8ca9a8e5365a9e8c7384b7294d1a48a3b3cbb578d12ed9651d3d32d8ad3) (br 123 (k 6 11 0x314d1718ef5ecc55d8c565cecb727669d7c15e5bb15c66b8b769d1c122abced334dd49638bb6b9a2525a723) (br 158 (k 6 12 0x56d6b18667cccafcfd372caabd2c4fd374ad39658794fd6babaca19f33a4865de4cf28cab2c6fb8fd4c4fd577da966cd4b56dc695d1c1e48fc79a131f6940893144792a52db5a8f3b) (br 81 (k 8 20 0x23f5357c34cfead9af471c269c8c679573b1552ecd1a3947d0947c7947be955344bb5b8bb9193347cb8abeb2a9a51e775529450a3ed0b4477aecba47d3359447ea6a38c39dd5462aca91e0477aecd12089f0cb71abc71bbd1f3ce0c4cd635353927295d2e8e52e761a74b91f244cd1fa995b35e8e918d130ccf9d899a3f5348d474ee97bb19e8fa960ef47ee3831fcd7a386b9a74b918b89af4763cb296a46ade9bad2669b9334ac719ae95d2e8e52e461c6ada3e67e0e779f2669c98f1be76afa461de8fa5a54dc54b1a67f35e8f911394ed8a3be8e34d2b6786bd1cc791e70c8d3b99867b14a949cb71fe3f672929694b296931443fe6c67cb4a5a5aa4cae8e1c293294b8a3f8f23f231867dd1e7775) (k 6 11 0x1aec5126d118ad316e2b93eafa6ea6a76cb2a655cd7a3a76cf18a5356e7919e8f8e32ecd747c4dcd7a9a76cf1ae77957699c747a58bdd1d1f2f64eeae3bd6ab4d2eea87))))))
(br 147
(br 82 (k 6 15 0x26671acb3b0671c7619ddd44ccbfa9ce5494b44cd1fa9a7e2ead8b0ab0ce6b6ccb12c0a96908e32fe933518fb0a5aa4cbc71a566b8d37ba3f41) (br 91 (k 7 15 0xc2952af47d2d5249691f2fd2db592d47d49d6890a66f34788fbcce346e7e68ae457a928fa5a17e7293e9d264a12a4d268854bcce52b4321c68dcfdad25b6b3445a47d49594d120e54224f3a49492852da691f5268381282a9879264b12d5852a4ad578b12fe9215b6f2a5423ee3ee1) (br 154 (k 7 15 0x4cd1f3ddbd23f411ef493eba247d333ed222d45fac450b15c3390cf2fcef34e7a276a4b3eb6999ef2b17e6393234ce36793ee50b52e463d1f2aae6af678cf2ada24f4ab4ccf7315a62929dcf4a348586f318a4be663f93b2bd6234cbf7b8c33ccaf67a3ed7) (k 8 19 0x4fc5a692ab93fc0d3565187412932f2b6ab855ccd3752caf14365236559f7570fa5497f3b4b69a4ed2d47ebe3dc5da0aa69795717f3b29ac4a832d47c736b26eb389ed8d619da7eab93d5e56f47ebe58557bb967b28fb4ad1ba083cd9d75486a654d339789ea6e9993d59d429da5b4d2367da775757c909ee8fd05534bed625699b3c95a66f30b2cf4f757aae96a3f6b0c538e7a518e37b97f3b17e90d4cc7a5b2fe28b1ac2b3ced3f55c8dddc46e9b5f2cf652369dd0490d4c69cbcb294296ab6af91baba3e9daa697daf662af414bc9cd4d5bd097727cf3133aba3f6b5955f0d25c9213ed4d2fbe9bc149799c6b52ac50ac59e315ae56848cf49ea8ca9a82b9c843b87d50aa6b1619a230d8e2ad1f28c96b0d7e81))))
(br 157
(br 82 (k 7 17 0xaba6624d2d2a48b5db5c7997654926e33bc28dae71ae4b518a0853e96a9f4e4912b5c6458e34d94b31533558228b6671c4a94b57652df6c712d2ad8ed11264e93e439af1ec57a96a3245e631c8755a563de36bf2665d8d72bcef5897ec3) (br 92 (k 6 12 0xe31f638519498c791919a38a4cf5479ad2c638f730cb12fed647f1e35cc32fe8e9acfcb19ca2ec935888f51a5e7bccc2ed5367c6c4f552a09655d53d606332d) (br 112 (k 7 13 0xaf056a8cab4f8b128d9e4b8b12b48daa55ecb049ac54657b142bc817191b3ed2b67ad41474b15f3f798f73151f51e3633ca365afc9986599e55c6c7d86aa9cfc22d9e77ccd6227e8da66b13c97e9eb0c558c56596a1ee9cad4a327aa971986c7) (k 8 19 0xb52a4ad344a12147915658a6c2fd81126ae6396a0da2da665a8c27de0c655052b4d9546796233cb14d86796a30e0d414acbd98e5aabcaa25a55169cc314a9464ef26f028713d5f933678cf19e5fb2b57152689245fad55e690aba5eaf718ab84493a58b148d26d462c4692856a8cabd9e25c9f2ae2aea0b148d26d4626d6aaf65828dee67a6d7e2aea0abd8e7d2461754d57569c48b4954632a5815266a4d57b4686797e65d2cc758d5746d3f8c8c7778c72d4bb0fa5097b4d519a6a6ecb09328dee67a7abf4da445495e25ea32bd622c44da8d8a3dd5722c55a5647a8d33678ad314fb638a595e51bcd7e136b10b12ae54610b46912654a448b14699b3d76d707795e49a449faae8de048ccb47d5891926cc52667d5191b33d7e1de911a477cb67ac3))))
(br 112
(br 187
(k 7 16 0x51b2c9b2ad2b12b535354bd1f51d5f212427f2475709e952cb18a54b8cef35c95b3cbf57d2c33a3fa6aaf90a3e91aba3cce348e968b0e391b1c48d2f25f63338b7314c331cf24f4a4d2d2145ccc978c5918bf799c6f70af15eb12a59e23d6a5b972242cf38d33618579d4672c2a6cad8b1b)
(br 197 (k 8 15 0x1f695cfd1b25ea3a462b73f4bd232333346f1ecb27a48d5f9c98fa0ee44dd1b65a72a0e749196150539a3dcc51ec24f682aaa9b5728ea6a83651236bb0eb895f9ca5eb2c7c237615368e28ec79e74d9994d9b8bca9aaed1e7e14d99abb5529aaecfee2242bcd3561b58a3cad1faf8c1acea5ccd5fb28af9e75528e6b98a79d3575236b2d84a39ae79c666a9186798b2117457e968faae9fa1ca5acb7559c62a8e8381) (br 202 (k 6 12 0x3cd5f2944fd8f4996e5293dbe93d6657552d21b5d4c4287a2dd6bc6d34b594adcb3a206e68fcbc99a3e9ec8c486aa2c692315791494288b8d0932bca12aac69ab28f330ccf0d252b16824ce4781) (br 207 (k 7 16 0x1f68d9615c54d5265630e674724299aeaae9334869a4fd67576e2f326651d3357549a5b3c1eea5a4333a6a576b2aeada968d94b5ed5b5c4c7cce8e9bd948da961e623946a5d1e575f11b57a3e106c3c6ec28c8a5ac693350f346d8a67a3e7bd04a0c8c3be6695a969f9e62667da3791694bdb137d56d1952d37a38c7a92abd1ebe1e6c54f48da56cf3de824f4f747d5f3be46296cb6757347e5f63) (br 212 (k 8 16 0x11f242b0aea585755ed4b4666a2b6afae8b163693472c2bca936b16f575573ed332fcf75d6aa72575a4dc45d68f6515732d49a3a3f5f27e2f2c6d6d5f55c8db1642314875e565a5d049ba96a0c8c9bb1ece93d5d5395c6aea48b8cf5558f8485c3b8cf5395748fd268e46d332ae99b1aa5d1eca5251f18d65aaea4a3f474aebe1c667a8f212fc95bdcb9a92b2d2d3da089e9eeaf57cef47e4618abcaaacb6757347e5f63) (br 217 (k 8 17 0x5cd615e5b961575524b7ae64fd1bb091bbcd349fdf455e7e90a669ba3628f212fcf7a6dc417e63b14659425aac58d5e69a536936b0b8d36669fd94a5a575f0c52d5c1646aaba91b4cec28c8b121ca3c6d4ba4cd4ad8f3b59f6958c58daaea5d0499a972327e8da668f8a4ccd372eac2ce4aba973d31b65a389cd1ebe3ec2d562909ef3352d1b1eeadcac52f1b3da68ab98ec53dc9f9eee32af3da089eabd5f3bd1f91899a96cb5cca147e5f63) (br 222 (k 6 16 0x14b524b0a9234ce33ccfb4ccc335eba35eab472bb6b28eaad948fa6e95d7c35e968dd04a0c8cc794a8f98f5aeca47efa266d727b19a393347e4661cfb674d7a08aaa82cb6757347e5f63) (br 227 (k 7 16 0xd77255ba687dd75735d7725d7434727f7d0bad567ea4aaeaedc4a48692dd87a6daca3a676526e8fd7c57eaaaeaeab094735cf38c93352e9335147534ef4d56b57e42ab8ad8d91fa5d04a5c8c486d64fefaa588fb8d5b3cd33146fb46d4ba38e333d1f236a5d1ebe3bc7bcfd2b157c6cf69a4ac7b97f1b52d3f3bca5a7b5fa08a5abd5f3bd1f918a5b2d9d2977347e5f63) (k 8 20 0xcf57d4148c4d59e5b8f733d2b3bcbf146cb1265bb4e8e28f4b5753f47de691abc628c5959ee67a3e2dccf1ee67d1e6691b5c316362c453642e39f96726b2148e66c331ece93dab933a493d5563e2c3334dc2e68c9aeb1605673dd5d99d249bafa6ba97392928faae7da973da391f5f4cf2936b63c9ea9747b28e333d1f236a5d1ebe3dc094552d5627ba43332a67bab72b14bc6cf69a54c6bb1eb7d1ca3a7b37197c794ab5aa72b1c67bcfc79aa66794ba3a7bcf236ef196a4d7e8232c7ba7aaf57cef47e46196dcc859d5ccf728455597332e74b47e5f63)))))))))
(br 107 (br 192 (k 6 13 0xaba6b2b3cd4b28f2347cb5aceadabaaba96a4aca8c851a748b3de6a91ccc4fd57a393f5fccf99a3e959339194757d2b48e8363) (br 197 (k 6 13 0x16e8cabea0cb4a3a676563ca3aa661af68cabf572ae5dc7c4fe8e5ba46ceb8edc9473dccfc78b12ed33969474ceca4aeae297234ccf32ee3f63) (br 202 (k 6 11 0x55d530c559696abc8d1f25ab2a3e2dd7946692abaa7331e6ada564ae964fccfa989f33e666746f5acb76e52d63e5e8f94b11fa4cb5575064763) (br 207 (k 6 13 0x2be61cacf352caba97234bca4aaeb2a5e5266aa6ccd1f2968f94933c5fa3e6799434eca8cac29ca645f95e8fe0e8e4fd2baf93d5554b978cbb14959ef5fa094752479ae69b63) (k 8 16 0xcf675334b45893b4947c7da663dd336585322d765f8bb638c761891a3ea3d7c32cbf5895e14cc35d942d315348d33e8c646797658a7aa6aa6c69155c2acbf265222449d5498a691655d9656285dc8cd33cdee5957b4d66617655c8cf38f89fd94a0cb54947f7a51d3356cf747c5d98a3cdee9992324d533ce3f7723eaba3766a513328e4648d764b5f6799864ac8b2ec91b0cf3242fbb189fd244cda654a332d246a5c7fa2147232ec96becf330ca58f65d9499594b7dd8f8e4cd3f6752163cafb124f6bab2a832d47f7a1f63eeef4716e48e32ad27f892669fb0f66b9176b4aba90923ab9494b56548e964ac62977237b85dc8cc33ed8e32d1f524b2e0c9aa449ad5d2b9993347c9ca56aba5a99c8c9eb1e8fa5b2f31a998bece561c18b8cf53958533471ee678cb6292bafd06c7a9))))) (k 7 16 0x3bcc59099158a7b3346cadcac7d8bf4fc67a7efb4cda63895b1a53d628af2fd3f8c93377d1c99ade2e4793ee8eba8b91f7479e97f6b1754f4bfa3d944fccb46ce33ee8e95d7c52477abf57596e24f5213493338f3a46e3353065b16425197e9e9364852d4fda651ce34f6be38d2b77d0459e8eada661df2d4e67b23))))))))
(br 132
(br 123 (br 145 (k 7 15 0x28cb71725493e2349b50ca94c8b2ce4e2152992d4f62ec9f4e51e2a5435691f23ce326cb35bb1c2ed36a185121cb35bb445592b5c9a227d665b976d31525694320ca9234932ad72599a62b576d70af2853e70859a3d5615e50a8ce12ace238ca33d8b316aab234e1428bb27d6ec5) (br 151 (k 7 12 0x33c2aca55c9a22e59e2aca56296ed30a323e766996ebb28669952256699bc81558d350d266794b2ed6ecb09f51d8e152b96b9a2678cf31d6a5cd5e2a49d2869da56b1a8d7628f4358d3327d6e15ed74ad96db) (k 8 20 0x8b52c779aedb132e31c66992d4f56119f33515462ecba21d4f338e22ecf617269d852d4f532344bb56cad3f0dbb0a721b7615ed4358d5ba48db57a5b27296ada865ce567194b57cdc2b57e13ead0ab549dea1a4ebf13e55ad4b905fabd1f5191ec5345c60ba2294ac514a63aac6791e51ae427c679ba56bf698479decf34449ca367ad4c76d88f99ea323d765ed4334c43b15973b1c635d4353ce399a7e5d943384ef344c536ccb1df331a6b3c9e77650d799a869fa6e5d8d35cccf59d4f3bccb0a35d9966dc7c6297e2e5a665cdd279dd7c33cd76d96969893b3c4f8c76bb6ce312624d725996e68b4c5b9269d9b667b2e662765cabe68b8c13ec75494e59972d332e6f4d))) (br 119 (br 151 (k 6 12 0x4cc936badcbf31cd329249a7a2933396a76bb176698b79eb142eca334cdb99a56cf1b65f98e14ac531da634c999a72d1a7495dd1c293334ed762d5b71f) (k 8 18 0x15a9cc9ca5ace6d9af1f28ab4957b088fb6ecea5ccc2de976f26e5da7ea18fb36d798f937344bb95cf4a599e6d8b0b6cab9b6fb2c34b9392d4f66e2969f97399d854553c62d54c78e24ed5e561fcbb50cdb35e3f4724e5bca1871276af47958db8fa37770abcad1b5186195e5dcad1b6d97f71266b789bcacbcc7e7a306b3a96a18d76dc7d2b4ccb0c9e8e5fdac4e4d70a738d32708db4cd9f479394b146fb2ed434cca39aedb8f8a5b163765133296baae2aba5aa4a7b4795a6e54d4336d338f9338dd7c177b32ad45a585deccad2ad459e822d1b67ad4af34cc32edb64f44198b1b2ecad5fcec999769e815ea1a76c33453b3d09d619f6599a663ccc5194b4ee8e30daecf187a395ae3938cf4ce374d)) (br 125 (k 8 19 0x8dd1d272be67aa69dc7c9fa865852d9b86399f798f856b0ce32ccd3314c747d2b4de8eb48508c32bcb34ec9cb496965aaf37a691f33e773d0cf9babe9fa4e1578da6e99b3cb2b5d2747e8e4cd1b57caf4dd3f47ea610e35b3d279dd2c11e2d93f47638a3d7c8f27caf535ae23cab27caf4ee4e18f474eccb8fa8ca3a7a9d8afd8d771667096b3b4fd2b678a3ccd236b853a7f474cca3b8d3b9384cd3d5496e93a76c732e3edb2923b926659b66986993ab732c4b9a6c529265aedae34cb53164e1973d0b79eaed5e176a5b2cb936e3e1265babcaba5c5bd6ebb256a398a479765bb4c70abe6dccd9f2f) (k 8 20 0x28ec71871fd5b6792733c3b92630c9357d1c2ce8e5ed7160d4b9ba7e5ed3f93ced7e0b733d7f4748eea19f4749c5f99f3b518bb133a7870b8d4f2ab2ba3b3c4ad43a38c3d1dc7276dc6c6795e344a1926bfa38bb23caf9d88b2ec5da1c45b0e5da8cdb0aa9a5875c57e51c6c2ef0f4b24e5754357ce1315271273d927c1eb462a4eb892734e7d7e51d1b2452728c2fe36b7a4f83ba8a1d75495a67a51d3749caba589398e65197836dcecc19563f8bb6d8c538467de67a1fccfa5d4c1394c91ec7344cb6dc8dc71f4bcd7))))
(br 143 (k 4 8 0x48490a96cf0972bd1256b2d3128d27) (br 140 (br 123 (br 147 (k 7 19 0xa3485730f356d33b0ae6bdade36d6f5cd5ba7ac7495e53d2c2add14688b72c347a4d342f34dadaeab3cb46d8d335cc533ec7cb57b1c66dabc8d9b749a3d945eecaa2ac20b334f1a0f3c696d46bdb732d515215e5615a69ab992b29d5f6b2367194f314cf35cbfa3d7c52d5f56d6f50e92b9a5b2f) (br 162 (k 6 13 0x2bccb1672ccd7196c5c0b122bd5732ec32b4fd331472d74b575a132b616755ec08beb4379586ae3453f55e93230916845a962628fa6ba87496055791a675f0c7cad5e65a7e256af4b712b4af34d) (k 8 18 0xa39a72d5253f25b334ac96cbd5727a9aa6e3165eaf09eb2d492bf2d25ab2ef52255d654b5725952d528f30d32eefed19df234dca4a8e9ba5b2bd485dd5caf4b4cbcf94b4b5650c591a6b495372a58d574ad334dc9f95f23c59334fc9acac525726397723c08aba5b2b25eb5abeb2d2d431e7374fc5265e9acce9ed725e9f92d4bd494d65691a362569bb3aaf26a9ed5ce4abaafa9a9aaeb491999ab1a9994757e6ea6d96c65249ea42af2669bd952dde897a6b2b48d1b13dab893b9935a494763533536cb63d9895935b1d25734b49bd9752123aba7e770ada4aca852365fabc5f98f2dcf8af2c7494b565ca8a6a7a9aa46932ae8513fb1d2495a3691a6eaf5952dc59374f54b50d3f25b2b4cc4ccf396aae57cbd35a7833e97655ccaf5854955d354fc62a6b1b26a96ae32b2ae57a6aa4c8f02e1))) (br 121 (k 8 14 0x385234b54524ccb13b53e3665afc2ea6da974f8d94f99826e373b30d339b94b4ce8acf28aa599e33d8a4ec6f33d631626dd3c96a775f1964b4cba9cde661654f6974729f334de46d7296b1a9e52e764ecd790896a92d799cbca3a7a30c9d14ed314e97b149f3023f93ad7428c528f4f1bc7f23c974bc9f12fa4b024eb5cee5bcc0ae652e8a5be9a36d2fa4d1c6dd94b5ae697cf55e0af58b0cd1274b2b3c5959e61b8ca3cf65a2ccc52ca34d2bb58a9cb869479a22c49a96b3c315ae51e5671abe7727) (k 8 17 0x2969993b9faae9bb1d2f0a1c9ca7a4ecfa38b75da6626e1b737394bb9db2a4eec6bf3024882fd213b9666dd1ca3cfce59db3c1b6a5d94835f57918f2ceae2bd07615368e17ea5962a4d1d224b54d9593b4b5cb2771c6cd71651847f127619d4618a969a2461952569a25a96e9d99891aca95b0c519668db4c1f64e95afd624ec51daf2b46d655d896947271472b46d9e236a3a4695cec91a56e1257450fa599791f4b0adeb2a3c51522b3a3a57277194b13a56ced4d13b488d27094f9fa8b231aea7a4e70cbe7aef))) (k 6 12 0x23d3905bac46ba3a42cf058d1d9f630e167abc65a9690cfd31272958b1679a6ef0a779a72778af25cc329cd371ab660cc552e8f27)))))
private theorem closedC2 : ClosedState 0 238 (0x4000011004000000000000000000000000000, 0x104b41c4509400400000000000000000000000) :=
  (br 129 closedC2_1 closedC2_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x1000811004000000000000000000000000000, 0x10146101c6509420400000000000000000000000) :=
(br 143
(k 7 16 0x2ae9ee32065caec40caa5dabaa389edd59d4d4b521572cf0cf50d3340cbba7956c7172912fc5d885a6ac75c97ea51568b8a36245d674aca5a856785dbed434cd6e2c70319e8bbeccfac70b638ad4ad7ecd02dcaf429563890fbad550b67955314b97187195685d558e5f9551f70f51e6ae12be43e6b2715a15d6794a4993e8b282bd9bc7d4cd178199d1255618a33d774161e56d7)
(br 150
(br 107 (k 7 14 0x12b14d7d9168b9862471727ec35068e555456757507550eea56d1ef230cfb52d2bb7aec8522e619f695b3c42b626c4e25654156947332aab03355669b3312b50e8240caba78cf99bdc99a9ea099eaf9752b68f3d) (k 8 22 0xe2bb2167bb1ca39ee53b12bf2c45da8e9e85497475274bda159e4f4ad2958e5fabc729194ad4d506ea3966a2e28918452ae2cade4b14f68a1c6b714a5b956d328a9a90acfa7ae4055c0d8e9ab8a820a13ec535195c4ea355cb52507025372a1427dae5a965581208352845d34d8c284ad2c6c655ba8a7b2b794652bacada53d472b56d051b2aa11c4ea13522d0af3591715669ace95ab1aa94150d372b347363335b4a3b2a99d3d4a2674f51d6d5566a0ba16b2aa6a845c85aa6a45350ba3ea9a2aac445d2b2ad3585a8ea5a2b0ca68912e59e33d3a53449624ad588cfbc95952d5d50d4d4d4bc9634514a9ab12ce95b6d859455c55d13b4d1c4852b68e1cab8d34537228caaad4b433515a38a9b59998852b67acd))
(br 129
(br 166 (k 7 16 0x5568643d6393a2e97a56276825071ac1b3ca2a2ea1a2693b8c97a56c68cfadbdc575752f7813869e5868a5ae5697a2f4709aa4ec33ecd738cbb458c338cbb2d53a1592d54faa95a93a56c33ec56b5ce331f0e31d2733cd77bcccb5a2699a9ecca82284d221535488c515b552057d29f35669c254d6b1ae54ccf87aff35b6870d3e8f3d) (br 154 (k 8 20 0x13f8357c8724c5a9463692a548f2cf0aa5a8da208fa348f2c30a7cf4bb5bcf733d4b50c91ccdae19f61bfa1e28b61a3aaa28699b5d7f43d55ce8d443d475895235d7f43d471ae2450d336b85d99e6bd86fe6453d28b61a3a1e2a6aa18667a96a1a66d70d7b0dfd0fd88a1a66d75fd0f5573a43c5d69ea2d1f12491aebfa1ea38c3042aab3c2d70253eea7521d3db08e130c87b3c87ce8a3b3c5ab3a7521f125d176489432ecf74cdae878b0d3ce12c345a3aaa71) (k 8 20 0x4cc61d1d89654978719b8bb99b3a35ec2c50e156ad4978a1a86b2a08e157c3858e57956c517928ec52a5c2cf266cd35c95a8ea0abe4db0d0a33cd7334c36758d1a8c3248c5388cd30ec227c932acc3384e356d5451e5e61682ad8385ee679c74114770cbeab75056d0537aadb4708accad4125ea0de59e1765fa9ca9ad4b0d754f2ea42922ce92a225275ad05ee58d553149f2edc638ccf385374acafd068f4517669861e5583384aba9953516fa5f44295b23b884ad867b94f5d9a723b599e2ad7d0853156f61c8ebe30cd716b576eae12bb130c3116e1ba95b4fa3849a46938bab9204ad25461a1595556833d)))
(br 171
(br 66
(k 8 19 0x38ccfb1afe33d3e879aea3de4294f7bc9c5c0b2a2fe6bde581cee8471843f3a48ec3950aa8e2eb144fd6b8baee2bccf35c48b0ca52b682af8d73dccfa3d54a0a8e50547628a52f3952de46b168b8533a2b6f251c5ca8e67b8c6bbde8a515412b569d0df430c63ad4b985955719ee4ad9e6b9414ada9171504bacad158b753949d10b2a6aaa2a3238c85a4c8cd656b25747322a3a323528295e1c8cd4d8a394a3a838528f914653b4d0fb5aebe2bcc7284a91a453d86b9244b5b34a793f69a688598795244b9a08c35068f3d)
(br 73
(k 8 18 0x62d1555163354f495935514e1ad93fb3b224d4e33dd3f5beda1c23eb16aa3967a27470b156d5553d18b91464424ad676449aa7eb7db41f58b553228c88470adb3d1f8a3cad3f2ab414cc70cf4a62675342caed1d461f73f5053d2b33347d348b91733f3a33ec250561aaafa28b3f4ac5e5a1aad06ea2e267d151758559b68cf2c4e19a8a29cac8a32aaadac522eaaada8cac69a5d4fb5b5455867a5d1754f5551f54da08e329b4148e2e5651338666564e17d891284af2748ba958671075114555de71ad4a56197ead)
(br 80
(k 7 15 0x645455e55d5553d45c39666a2a6a3145493e3545f224cd475170a0d6aa2e67b4d191a6e24af98a274cf21d5f9aafa3149daeaaa9ed847159da296f56cf751eeabeb226757d4d575aa8a7d548be469a5579222f45bc861a66b92454d5167a5d0cfa2aaa1f7752669bd74e5097619f68bd154d5558a515695579218a9ab0cfb29b4f5167a059204ea2a98ac34e9c4a6a7aad)
(br 52 (k 5 7 0x2e895334a938e8466cf457845194e52d69a18655abf354f6c29d) (br 45 (k 6 11 0x91a2ea9aac63a9437ade77b0c619ee6ba7c53952439225c9ae61b3c9aa82a694e8b99e4ae8e4accf7b8c32adc630cab27e7aaf) (br 38 (k 7 15 0x2746a1089245d1e33cba274e2591867193ca3a2eef31c3799ea914aad059224b9514e1233590d69a274a90d6c225cab29ccd314a9248618d49aa8f4d11a493384bac4b521c8d384cf2a4a52e86ba56aaaace1294c33885ab0d5a77) (br 31 (k 7 17 0xafaa661cd57d1bc99d654713e63986350623092a208a2548f22c4a91ad84558c35887b5c9524912a5486a51e9a53061cd46f56547a68c3294abb089f24a3c619a6419745493e3ecc75298627ca5189c461ab426aac964c7618debb90e4faa64ad9e3de468ba8eaf) (br 24 (k 7 14 0xb52948d2e451d4647d343c91a669723e94a491624694a3c8fa5c9747291a3e9125c99a529c467a2f610cf719ef9d2b41f5624e972274b52943aa2e208a230d846a2c48d2e4cd24870a8b755b4b0d545ccf4ba18e61a948d22eb93349d388b08d4491773a16a679bc4693a58a045161661cd4aed1c5c8e28cadb59a68d730d5a77) (br 17 (k 8 15 0x38491aac5db3d17175624b15868aa69459e8a3d166bb92c25d4925d57d5b5352e96d5771251e9a56e048b8ab7199e7be745a93a4d575388922e8ab51c5133d17b088bd1535c493da685ab0cc7569415d451d8ae485dd09634510ba79a1a2cd4a0aa6bea6aa38922eac33d2b49aa8ea2d37721e458ac2350eaba92451547506eabeada9a974caafabaadaaee24a7ab6c88c52c6aab6d342c6aaaeab70230c9f0d75da264d6aa7b19e69a16385568f1525d2a6a32b73a77) (br 10 (k 7 13 0x30cab0ad66aedad18e61c4c9ea9a9acfca516a618b930ce217375248b92d4ba54d47144cf45ec222f454d7125553d5689da6f54b08955d4922e95d4d7123955a1125c952c51d49da6e04576eaaa8b9b0945395552e83866aacb149da695b9d1861474f5124e922c32369a7093f4acf74f55667d472ec4493ac367a2eaf) (k 8 16 0x1415d462b921c4491774253d1758d1442e9e6868b352a6bea6aa38bab0cf4ad27a8c9722eafaa3a6aa2d343c9350eb611a95512b75248a2a8ea0dd57d5b5351d4ba18b456557d5d56d5771251d35644588ade3d4762d556da68d73dcc756e042f375624b15868a51e7a4f547a692351d532b6b7aa6a3d166a4d445cf2209525c913612baaa924aaafab6a6a5d32abeaeab6abb892b6a3d34adc0abc4d52b4fd41576eaaa887cd545556c233d353949ad54ba5bca9cd57d5669a5555a2468b99f5b15667b8c67bdd5f9d0c518a2ee8495ac68a53c3858b459a9535f53551c5d5867a5697d51d355169a1e49aac2351623a895ba92445ccfbaafab6a6a3a974b6abb8928e9ab222c4c5aaadb4d18eadc089aa569fa82aedd5550c39ad84a2a6a5d2de54e6abeab34d2b73a07)))))))))))
(br 87
(br 185 (k 7 14 0x936bbed1330d2b186d326a91a5ebb16138aea56a9a9aa745da9c3866aaaa9ab112f2dd4172ac648d3e58d863957158d725d8c3638b769b8ca0a565c4855d495b868aa6a6b471565d8bf2ee561766bd153751e46f7) (br 206 (k 6 16 0x1351869fa26959a62df02c5274a728aa6a6ab11f695b3c27ce52ed8a4d5234bd624d555e4927df97b44d23da9234d7565ed27d093f49d2fcb945c69374bd35b7945bcb8c49dc65da264d4bb35e46f7) (br 213 (k 7 14 0xa3c4cad926c194e58ade5d9ee2ed7ba3c8ca08ef33d476196b2b246b194148e7a67bec58d4597a6e93a2653d5391b8cbaac228295dd442ec445edb895868a2ab414fd2b51e9a5054dae8aab8cf751e6b81) (k 8 17 0x515355549ad3491a56bb26a9d29cb10a7ab74d61a265b92b44ea649e6a1c4589245d28b6118e6ba14ad91cf434e2635e4695d1c5056f51e565d94f45df6cf16a2dd3751e265d8bb35e46f724e4e95a27d23395476283395ac32ad6a30cab5b972246c35d8b7698c31f6b7246e16392767b8c9fa2ea3a56a0895a82beb2b756c58919e8bb2b61a2845f13452b561b684aeb6c69c6b7d15472da29e89aad04a3cfe9a195b095b37536ba2aae33dd479ae04a393f51d2727f63719761875351d17899275056d15b3d312b7cd64619e5dbdc91955a0cf547958e329e9b8a6dad3593a473d7d9752db895849fd34a39ef5526ea6d747dcd703c726e93a5ea9a5653d5329f479ead25e4ca98a72cf68218a72cf56f56d4712b9ea5ea3b34b0a3345a69454dd3d506ba28f4f5166a5d5b12c589584a3a7ea0b234d5747dcd703b9))))
(br 66 (k 7 14 0x31c7d9c6c32aabaa8e7bb5ce51723eab248a266b86793f6b30b5951cc69744e9146158acea070217d51d4fc0ab25ad470e5223eb0ca512b629eed7aaa8444b1a0bbaf4aca76558a0ab49b1c859c6c3334d7b9d153d) (br 185 (br 59 (k 7 13 0x1352e34522f9d6c457e8b8926aa2aaa7108757e6aa29744ccc74bcfb4fe9ea29226b9335152b89d34ad28a9a84f9eed744c4fb0c4eb869a2ea70b14b51866b9c35522652b95352827dd14ba22670ccc8b45cfb1724894ac3388c33dd5a93) (br 52 (k 5 9 0x63545112469225a9534d13a469224a97530d17529527114a5d0a51c4ea175124d53aa1) (br 45 (k 7 12 0x1555146293b3562455935554ea8b9c42c371a2a6a5d3025c8faac8c52268a48a262edaf4d29aad15227cd713ae130c46ade9a3147baeaa5254e51c2a6d553515745388c52d461d54e51c3451c3352e8d730d5a93) (br 38 (k 6 13 0xe256ae28ba94751ae539ec811c6872342ec6a23cb52e95ab10873895aab070a3c532266b9c27ba691358d4530ce1388a53845a94ac32e8bf30d5a93) (br 31 (k 7 13 0x2e4a91c261a266b8c335cce35ca635cc33851e2349d2e56f4d1ae5c92a418c32e56e2a4bb34d1e5d226a294d51535dc87ba94e12048d2e49d53462711ae61ab4a2aaa57e6ac487d21c910eac335e9a18652b14a29caaade475274e253cd75145aa8b4d2eaa690eafcd4ba5355aa1) (k 8 19 0xb1082b92a42d561555622a4791f58ac69915853a314ea0215c9c2650947d234629d73a3148d2a4b9245b56349d1844eb1a548b92a58a708842a2758d1d7aa28248c4cd7517734d28aa68b50e15ad54e54d45669a70d173a4fd7f0ea8bafe9f43f02163454d7725d1ae38d86ad14d89a8a50d4d51535dc9c409761a29619a975aa945d8971ce935554ea8b8b8abf4545f12655a5615752baaca9ebacd462af345113516c3553897521d5f091ce8816b8e2bad54586e2afd14ba135a7ae48726a7d244ba9caaa923592b6a3b0a48d14554b539666a3a8a95c4c45e6645e8ed7a68b53954d56a849aa8aaaa2e4d4e555545389615554545cba17545ce95918b450faa2a571328ed7a6955568b91ae085722e51970d345c94a618a2295c23a9749a9ca386aaa28b930ce1a69c461ab52631)))))) (k 7 14 0x5d40faa565469b0b3abed14176b13149db08c527527c8cd45d562bc8c331d753a98dced5435d456357d576c389186589592e44096e550aaa29e44d6293a3e9611d4b0b158d102488d23ab1b91163551ad34315450faa2e758dac8b5b8b5a636fa3159dc49534acceaf345ba8c6972c518ab55d4c6d169a5347d07a3ad85c12c2baea43a923b56446bd566a5d02a922c32d6aa4debaad))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x11004000000000000000000000000000, 0x10946109c6509420400000000000000000000000) :=
(br 91
(br 161
(br 150 (k 6 11 0xa39ee4fcab3be470b4cd371ef271b62ed557b9ae33cab18f0985c7c395712b4bb7b9632c745859af191711ee85a6463a4e7be2498ae3751c6859668e266859747ba8eaa9c5770d) (br 143 (k 7 17 0xd7524564db1c74199a7f5514991a7f5d0aab5cc7176f73be267182e67f5585a1e72c842b466a162687856d545052b75133650a5b5e26879a2859b67b9c68510a11b41546eac5132afa1e6bb96133d071ae47bb34e135e7a58cd738ebb19119505335d927a3a1f0d10b4ccf743d9a709af35) (br 80 (k 7 15 0x99c5c394d743e8b2349c629ee43cfb918594c572a9b590e551dc6599a6f71a2958b8ad51d4d858d126cb2a9aad89cc498a9a31ccf3de1e48ee213a2ccc487c8d76aac34879ee0f724cbbb298aa2cc4536cb3389a1691cf455d476185d534855e4892757328aaad5e2e27aa6b0ca54c6163024ea1ea794caaa9a42a249b13aad4f6272113d879f655cb93dd4733c61a9a679570b90a1b35) (br 73 (k 8 14 0x99b5cf734ce31ee9bc2c879f684a1a3dce335e332314586856d94c52667bb9499d350d1ae879cac3aaf45988d730cd338e324c545555412aaaea8b094366e43cef91c5c28eef3dd0f86a8a51d0f3ecd71643eecaad98843d47b294d62a8b319ea323ecef91899a8284a8ed742cc79bc4c48d473de1e8c8aca8a5cbbce33de162fb45554a0cf5ad0cf38cfb35e8a729339e9748d4d6ae174852aebed555d217355370321) (k 8 15 0xaf9566799b214c433e1e6bd14e521f0d242878a7c85458ba1a9bd54879f643cf73ee2e858a89ae878f735ce3569cb31a6aaa4653749d2335d71a28a395a7b98b1348ce342ca39ae87c667a3dd2342e8251d3f43c266a3cf53ad745c315ae18afb72a1f2748e124dd2748d1919e93a468cc3d715561b6526286a324fd0d43e469a895294ba515274d50db0879a685d4494d4e83bcf784a1687a334d119879af4529aba92387c3486d550b49)))))
(br 176
(br 171 (k 8 19 0x8ba1f314dc2bf131f71722e87c8e634511744d0f98d742a313988afa2f3199d546ba4687887cc54b8ba9243d239fa16077a16afd95952d6831326270a131715d89d5551526663ed0b27c7db5d0f93c346b8a9c5d3f44d0f9895d99a6e33cd743e4f1926e2b693c645655f9fc4cfb117a3abf314de8a52d4553cfb4c537aac84a98924b95999a6e314b2a8ea2963139384f99f278591342d3754e1e51e433d24e918728cf8793ea3c9d23858d713f2743d558685599f0b43e3335) (k 7 15 0x62cc509435352aa98a2ea0a7e9e9311a7135153f26689cf6429b8b5316329adcc938fb49e1e26293d1493a424e962b52629bd562634e2e43d17425214fd374d702af05ad162693899aab1342c89c3c3de6687adeb397f1798872c9d319e844d5268a14b10a08d2d734e26c0a7489ae265314a3a1e0c333c89d1d3a85315af274c61a31a9bd156f52d278cd9427ae5594b593a1a9aa3349))
(br 181
(br 171 (k 8 18 0x99aa66da9655c25c651cad395f71f18a86c9c8f9a6f721a699ae7bc8d210b1ccd4f7b8bb38cbf33e3e6b9334dcc377a4f191a69f97691891d1458d7f3153c99a630915ae156cab262bb71867ab6a3cb452e5b1f28b21176b8a8f0d2932349df61773377c5c45c8bd67162ed5539959bb8cd1cec64dd2345e9e4dd2148d17a28a6b6c7334d1733e4e4dc4c99f1f4cd1748e1249cef61955232e52b44265a99a4f1752c2c47d09485316d8fb519265d98647d0919f2145d2785a470f27aa0a66a288fcc5274ce8eb88a3c8545435170d341ccc8f8bf62cc6aa9b899d3447e6293a674722f8d14d90a628bd545355199a129ba8a91a33714f8aa963212433d18e6dcc5195682fd8b31435194dd232c430a52a74c5af92677ccc18a492c5339ea1b1f6ba1f13) (k 7 14 0x4854199a7a8ca629bc4c9fc5c26256c3e669b87bc250f1a30d9388997f315a493c262e49d3d8cd944cd3f49e1a45e629e93127f739093349d0d9a84dd4789a2f312d298c353db2a8498a7a3de4e9ba7e38cd38c87bc9e128ba6aaf2628cd244dd3185866a9658bece38ba427b87bc2d1749e332d))
(br 186
(br 171 (br 137 (k 7 15 0x5546bde5471c6559f6ad98b58d7356cfb36e8e109a6a8a86d1d5ba5cc485b2ea3ab6a693a56d455566286cfca7aba618cca43474fe620927d9b74784cf41af4b2b69fc5e6319062aa3559882957b5f6ab415b53f908a921455554a8b152128f3125e7a86c7c90a329fa1b2308ca767a1f661b5cc762a161b7472b5c727) (k 8 19 0x35cf729691947504569cafb1f7312636318e6d9ee6bc8e131f4fc51d3d314a3c35f62a6a599e6dc24d78fc9d2124f1917655ab61766395f2d47d0d484485c65898b277d90d242fba98bb31527176e31f690b1d3f9192da589899afb67891a4293a12e329691a1290d1da62c6e356c98a332352dee3ed1f52d3177c5c93a7a47e1298ac6ada42296a8a92aaa12909539ec7d451b662ae72745df623e8bbed7613d51e4e8baa2fb618d726aa3a7f1f3de470f1a248e9e19f1f4b5211a33d1cd0d939354348ccb45165aa0c5c7b9a67dc8cd6a1b276685d9c655c7c5063ea4aaaa2cb4ef48496a2f195292d48c96a7f1725b276189ea831f0ad27e5a3467b2748e130b)) (k 7 17 0x15b59ecac09430d15e5087dd1f1eb28c7d155d2170f8b85fd8bbdacf65284a59f78f93cc442d8743d0d9392784aa74910b44e4f414fc2cb1342cb2a922ac264f3d07ba1e6dc4cd338d4993c642bd5b5162698a8e4c62e28f1345e7e54e4e859313ed2745d422173f504fb217312c703212421a34985a33351991554598a92644638aaa2cc5555262e77a429f91753d3f49d358ca132d))
(br 191
(br 166 (k 8 20 0x18a5cb0aab95255c512a4d25cd5b4990f2a49350c345d93a21545554af7b973858652fd8b3115713eaaabef799a9f4117349cfc509415556598cf46b8c598a7a8495f371a67b9493161610f3dd6b490cccf70b572bc71a7b651f698b961255ca12bd492167ba7cd71b65fc3e1b2724e1af133de6644d0f3ed0b13a729a689859ab49b7bcce62217314fc516267bccd3784c5ca5a6e44d37ab889cdd5ea490b9f9659e8b1d95575264f191572c7498595e7b8af878aba930b43e33352aa989454c5f68c8e10c542ae4c210b13464fb449622df4f4cd419e91945cb62753d3487b9c7134f4fb4650f226aca630b4984eb1a5889362c4c49bed31c090f1334c58a5aa8b134f54228e9ec4d0f57c84669599ba929890b35cef0c75159aac98d58beca2a4ee313766963338b931908b2c5d458490b4d6332d) (br 86 (k 6 12 0x15549c44d0945eba45d0faacc489895554e584cf435d4f3ed37aa955565627293a9ec847d9de7b8f791a6614ae32ecef3de16524952945d556132d18e619af19) (br 76 (k 7 13 0xa0cf4b55142e6173526a44df6ad90d425b64b5414f53585896a8bc54d4b34728b71216899318bd5444d3548e962d8cd16b092e61642c93cd5b69f1b67ba3e7d94584a2ee51332aa9ec7cb1899137db5c9aa168ca268ba470f) (br 66 (k 6 15 0x5f58960571565194c5a5147a0aa3852428c8cf3155198a4e9bd1428f415461a3454f98a336521661545a3893c2d3e6bcb442c85c665abeb9490a6e5161a9691398b135528e6babe35ce55599f3d) (br 196 (k 8 15 0x155b98cad4a9e5fcc43ee2e85cb468c6453e8aaec847d95633e1a8c9a261cd418b314dd27a297dd2868cc519b29ca1ca4ac5d4b4650b4265a4c537aa8fb464d130c68b3e6a5d1214dd27a2b4a4c519b29ca233453965aaa95133c519a8b9a9e5fcc484a172d485190cf7d9a261cd4e221292465214dd27a29caaa8a1204955465a344c39a9314dd2719f3548484c7c859f72d0ee44dc6a1388d468a2e8485da3e6798b314d5373b91316a61c65214255e2174755485a32e52169f35e5a49) (k 8 17 0x44c47e1e729aefb22e90a1e5155548626bb12d8b99e9ad6c90a6adb10f439214b62e67c2ca2a6a23e99a63172629ec4d1914a61c2d7630cfb1eee11867dd7ccf45e1e28b1343d196b84f54589a1b414d52342ca0a9ea2c5d3e4251957ccf1f7177289d2a4d12842257645ce14f90b879ae545274dd2d69545c6935aaa94859132bcd15d93e424bf6ba54a2aaa5155590a6ac52424666a274812561a3ee8a1c2bb27cd79688cd9443cd47a65232af99e3ee2ee5ce90d13a44b0ac6a949ea1ac56947ba7b451f6868c385cd48c99e8bb9496abac28a5d28f733e8a515216290f42d199a9352feaa33d1772e77b210da08f798a5aa5514a2a555523285cd490aaa9ab1467a2ee51763ee1e6b94148dc24351967891a327ba16bb35d56465211764f9cb2d19f458bec78a71))))))
(br 196
(k 8 19 0x87a8a21e9ba978d55627314354914534e6e43d5ea4c653f142a4a1243d13465096155a06bd9e62a3d95494271a2f38da287bcc5cb272162b47db966293c8453d312be4286a32aacd4554e5634a59eec75162e90885d95454d63284cb485ab635d0d4dd0f91a2e1c66b99e87c664e4652739565545558fa1245d0f46435e269ba4e7da12878f72fca3c4e2f4511345c38e27653168b6d2465d93e48e1e33cc56bc34b2b2a43cd722685226b5c698a45d4b43dcb4d07dd1e2644cd33ee2f5598885ab6939de7dd14ada3f4711751ef262a9b314dd5d908b2b0aaac7d272ca145619c25c99efb71949a394b48e3e7b9df174dc91c3448df62a2cd49d098f927869559bc2c514b92955d85c665a49d3f3dd230acb34a52e6166bc7ca7a3ea3c8467a421fcd78f91f42cc33de470f0d12e4c3859a638cd791c666b57)
(br 201
(br 166 (k 8 17 0x17e516133710f9b87da8ed743e1b2705fb8cd734cfb8ba1e595495ce1643e1aaacc4394af21f6584cf472a8e8795e86cd4514998fb72a8b3153ca7a62c2cdd498baaa5147dd955584cb424f3d33df64c4abcf6163ec62cc62f211c6879b64c4a4a62b2c3cad1debb85c642125cccd454fe1aa0a7a8c96351e625145521eb5554485199ea8a7ba829f8d79994b2acfb98a6e85262a0a7a9f8b5554c599a6e4dab89d1214f9654f4893150687844a329d6ba14d24253126286ad4854f49ea6e98d5499a4e9ea6e98b144fe1a9e8d398d954251d0917626d8b315053f18a8ccf471cdd5f13) (br 86 (k 6 14 0x465caca96a4ecc54161498c2521242465ca4272b3d0fb43d1944e62a8a7aa0d94619de52df61eecd30d2785a322945d84cb4989133ed0b90a5b55) (br 76 (k 6 11 0x14526a4fd8c41a27551ee778b6263136daf64f55585ab7472468f9b67b9f6516128bb941b651a971f48cb1899ded71278593556d4f435454c5b689a470f) (br 66 (k 7 13 0x12d13d41d8c4f6966da1747246908a3cf545899ded7232989454c523b28db86c3c425214667a42cb8af31796b944cd0ba3931a0d546b93e87a8e53d3d4c5094668a4f6fa485192adca13f0b424729af19969471f70f8693342d41aaf646ba1e988adb5d31a2919b2a5a22f2d72aab9d) (k 8 16 0x695312336513790a128ca6345119a2b9435d4a35d714a9cb2d21e85a333526b5508fc351942d135d896a32bb3171a6353e24e90bed13465ae4c498cd5198795f2671733dca4d6aa465351198b91f86a1689aec4cd195de3442d35b1b1a9f1868ba169188bbed0b44d2e8cc3c89a1e8cb5c91a1e85a3243d9e3ee2ee5d888ca1689aeca292b8d0bb8ba7c9aa628cc3c8ca5aa2b5c96a6a67b95551314650d42d135d899aef1a177174f8e148d174661e4652d515ae4251923317232cf72ec78a710bb35e8ab29457290d4666a4d4e535e5a57eaa2949f2a49712a46972549dc328c42a63e4d1565b0a5b2a7a629a484a1a436268c91f8babc216e551d5535d4a6897254cb4e249)))))
(br 206
(br 166 (k 8 18 0x26713394336667197e7d869cce2644c72ccdeea891384955859333ed1387cc435d0f9ba2615a4fd8d0f35c87a16a4995451eee598c9c2933333e4e0a189ccd4945d3f8790f9ba62315760c589ccee30d085286163158d1eebba9f3349c35d8aaacfc6bd162687845eb685a4f41227337d872a2685b6a9d98c848795e4c4af90a1b3522ea7a1e85a6e9f93f90a4e4de6b1928a2631772aaa9a87da63174fe42556124d6332d) (br 86 (k 5 13 0x117465caca93a5acc541425211f65253785a128c8bb2d109486835511346662aaa8365) (br 66 (k 5 9 0x8ca624c61e4c53e6bd149894190d542eaaa729ae35e332d21644dae4fe1f0d) (br 76 (k 5 10 0x9ad8ca0a2ea2a5a9ad547da3e89b5c9ac3c84b9430ccd44e1719) (br 36 (k 6 11 0x394a91527714a4b9524d1567096c25465b298a6914a5c91a45d093452a62abc528ca4a9caaa9af2d0952349f3b9354363e12b45594c5555352d4e557935394d75565a5d) (br 26 (k 7 17 0x1a3355055516f5549f529024e91a549dc52902468c45c902549353953a4693420c952e5c2679565b2ca629a4b2aaa90a8a629ca9a882719a28cabc6b9caaaa6b2d22e899c6a134a98919b2898c3c8ba7cd72ee8a2334572931486aa0d1439870b4666a1cb795465a5d) (k 8 16 0x1af654c5a513e6b9a3450d7cacb423f0d465764f9196ba1ea5282a2a5a90d548590f5554b350d786ac649e8aaa889a6f455564243e6ac522e85a1a4d6c63853e6b83d4661e6510b8499e2fd1f3ee2ee506bd055162a32988ca595d552931d2898c3c9f24298aec67b5e8a233457294535c953965a16589a1ea8cc42d683214b6aa11f49df661a470f24e6199f0b4666a5d050a1c4a0952a0a87a38c9a369a55953a435199a90d58d4555487cd521628952e48335c4ec3cca45d09465ca10972aaa879ae44d7643cd72ef724b6e2870bb43a335f2128cb3caa9f634576465ca87c5c48cc344e1eb8aaa315ae5db84ba21)))))))
(br 166 (br 150 (k 6 15 0x72a6337159514acac7557d850b9466ace5fd947bab24d184214e57bab25fe3499a766219a5fcc54f2f25893b599b865a4c5c42d337da632121658cbb35e8a9ac644dd4f4c62eb2a8b09) (br 144 (k 8 15 0x3bd4745d3322e87cfc7794e27b0f3bdf6998ef85a2ea10ef4fd2751cf7898c30b6d2d4f9ea4efb878f724efb34e2eaf13d33df6a98b1cf54738cf719a30963552d442b725095eaf95ba3aa6c5516261dec8d3d5528293c4ca7a4e89955ca969316db3d858aab22b6c4cfb13362cc62e3153d615454d633571f6aaa1e56ca7a8a57a4f850a12bd8a1e4a12bd62c68c52e58da0d542250ba0db62642d3344c99a4e7ba1e85b166381) (k 8 18 0x22f3328e6ba1e1475544eb5d0f4282a50b65314d25cd5756d554997150c4e670d109999f74911304fdc6265d8b5aac354999d045558dab942b2cf4334d338c4d926f7999f628a56d8b4722e3dcc5a3a0c2d71abb31ad722ea294559e8e5d9ae5910a5aab455d7399a97558993309d5a8bba2aab13848ef133b2ae717526165650b2ecc32b2fb1ae5d93a7b89b62c4e1e10aa296a5986cc43dcbf719ae699f6594c55261615aca9ae72cc61217f318790b0ad859c7099b8af97e87d94af55cc58990f42e8a3dd0b4dd13a08e55950b21e50879524a14fdca578d743c878f29fb96cb099e957284af5246198e5f99f0f14f26d0a57a92d786c9c52d2644cd343e6e44cd352d0f15a6bcdeae214c5578b2cdcc59ea7ea48db34d57524a3b8e4f190a4aa2fb54d33879c67b9571ca87d26162aea4c2c85c3e3335))) (br 86 (k 7 14 0x26f5549c1c6e55b50f3ee2e89a1244cf743d17aacc42bb65556261f69ba169543d274c555396133d266504fb4deaab695d5893a2db0b9ec8452d475d93171a928f94722527242e363a6653dee3ed337781fcab8fab63be7a9b9eecd30c45dc66dc9e1630a85112a51755584cb44292a5a9ca44d23395af19) (br 76 (k 8 17 0x11f48d0d35cef44d1743c899a6918ec5b27a45eaa48dae72a1e9abec9ea5a9adec4f5314d63e9fa6e91a4e879454f471cc626db2268bae2aa9caab25a4651347d17a3ae24d52daa8cd424b94f8a549d2d425ca87c2c91a1a6b9de51571556268ba1e162639c71334d231d8b622f55226d73950f4d5f628e86a6b1f4fd3748c72c9d0f10d7193a58c4db65e5412829ea8a9ad1d7125a9ad5442aaa3352a5a9559aa7c4de5a9ea6a51632e522e91c3e164d5555c4899ded727ae555f644c5412833d4d6c6233354c51748e1e47d0f1319ea8b13465ae5053d43c1866aa2a7b19425cbb1) (k 8 16 0x263171870b4648c941177bccc537a2898cf6ca232bb968529870b9ad8c2965a4c5454b53d5da338d22e3871a9f26218745909319e853e3e93becd130d0b48e6a8cc3c77a425950d5162633e1e8cb5c85986af862cc5334f54584a3243d9e53d0b47cfb8bb94b292da28b8b2b456157d594639b66793f3db18fb47d2128a54e7b13465ae51531594a9a1667cf61e10f4c61290a333d2332d729314b467cf4c2a5ab2a8a33e7b47145a3dc4a3a6296a4228f214b5318bd5486a2e8ca6291c3c7da7a8fa42555214f54589a3247d2387b5c25a93c2d4b8b8db70a7a9f282464ab9e91796b978a61498a4395113a7b529ba7a43d5198a128cd14515199edf490a3255b947289f51e165c63284cb4a39ae48e1f0d1314f68e4848fa433d43531a0d57b285))))))))))))
(br 86
(br 171
(br 166 (k 8 15 0xbb31d3329c34626f71eee32269b98efb0e5154a9234e189c0c7da06999c630cbf53c9c54c5c2d541aa85fad44cd475070a98a14e54e9414c443c8d5c92298a143848aa0d5485b967a24e46942e508a50d550358c845a9ca2ea40cfb31ce372cf5490ab6393f0b938aabdc9d16a539c7279890b879318bc2428eacbbca98b87dc2e4e90885c9e132d1867093d3dd0b1866b8ab033a90b0bf3bcd195a429fa6ef75a9032ed0f45cc73bcf742ecb19) (k 8 17 0x3c93a1f65aced1fbac84e5525414247ba66718755a871a66754e89d72cc422681ae6428c90f57d19989214c682127d6aba22cedca2068fb94a1d2863a8e469b6bedd50a6e5ad694854a9270e5a0a8e70c870b3d24298a7b6d09da466dbdd332be6dd1ce398aa22671326687a167bc667aa0d94a0a7a30c7ba671721689a7a40ec672d0489aef4790d544851fb18ef4dd1f70a760c3ba9d495112bca955584a332d))
(br 176
(k 8 20 0x2673d2ca24e81a1f6572845e76bea8375285032d4e5aecc4306e2ae33bba94281b0a5a8b1dcd03aa9cab6895214a140d559ec85491269da062eb03526bb1909d1eee50bb3ddcb8d715951d55526765898e33dd0f938e5555658b88190aa3c9d172caa5d5616334b913a24ca158b9433531c698d44963551122754254ad64239472a1650a7681c859510b93d967aa4917a093d524d28ab72aab310990e4bf29d0b38dcac2c9e121d4850b32fca931dee384a95dad6334d)
(br 181
(k 8 20 0x175103c2942c8a324eeea2256a4ec84e554549504a4a268bc243953aa8cc44663e9d9214c44c96255b9606424cd2768fb974a508c730d0a4ed031a3b92152a40d09c2cf47bab2ae93f394e39891739519a482fe06859ef199ea836527695aa244e821331f30d139e88ba1f1f21436dc28bc0ca130e43550b89c2db2ae3e36e4e848c747d372129bbde163dca397edb57cab4ed0b30e332d0e389a4e20650c9e164ccbb38e2e2d56d39555085c2aaa72e346197e3299a429ca9d1ca3a94281ac642a4a821cb2720685c867a2853145c9e97e5a9de859ef2784826281b1cbf939ef0b1ee7d95285a4f174265a30cd12ec277274b59a4ed211692b4b72a1ef2d5ca6235cb9b29d45d9724512b45a2e6195466966689868514940e165d8bf344bb7bad6334d)
(br 186 (br 166 (k 8 18 0x3dc5d94945caf40dee40e16adcac53d478586da0642acb0b2bca1938e342c4ed5fae9a2f751e263dcb2a770b8c887d8c71a06c794257861d1ecb272cb5d8bcc4858a3beda3346264ed4f06891289962db8195ea4a76bec9e321b70f3dd2744cd195cf449e2e6babaa5d04565413a8295047549b0230275465175794230cc72bca12a85c9d4c7328d8cc606606aa18731604e10a4b95050a2768cae4a140c409c25c9429d102895ac84878f727642e93472937d5664e2f3318bc243bcf731e16564fb9385e4eac6aaa2f347b2cc5494acaca42ef8b81d68eacc9e123dd0b242550d17ba16332d) (k 8 18 0x16d5e4b10f6ceb06c89d43aad6772154549206ceadb41293091ee7195957ef21d4a140d7d4eaa3311317294229cc323e81b845f95d5c8aa6898719334a118e61a4f0927691a06a0cc4ea425192131f23ea0dcc66a5436cea72c0c3aa845a212bb31c638db81926b921495469311a261a14a1396fb3d10f4fc3ee2e6da770328471b96622e4e143c87a4e9fcc67aa0d94a8a2ebcab24ae829e887a2f1f214a10e1a0a7b0390d54a09f65398e5f9712accd17666b863e938c3bbd4731cf75951f858619d444af2a58494f49d2b30d0b4ee332d)) (br 191 (k 8 17 0x141263a5262e510328642a4aa38521240ca0ab2b6ae33b72cf43dc8592330e1e9987bc5cab42cdb81d76628f8e5464854ed3349d1fa895da4899c4d2324e99c667aa0d945063e2b3498b84f62671a1687c7c63a14558b1b6c932ae7b0328643550f74fd3731e16b28d78fa46938b8a62aeb8ad0a82a55561218ef7206d730e332d14242cbb3de2649e1e9589d135658b9174ad2743dca4cd4baa85095ee51d45095e81a63555745c94281881b6d124ead64249d5d45e9215f21a092742d651ca53a66a0c867a1ef2714993a637d43cbec5c93d1d59848498a93be8e3dd2bacc5cb2921aa9ca4ad55acc2caaa4f099691743d0b3bcf72ecd131cdb1c28527a7b97668972ca9d442ca749db61a2db2acc72edee77ad6334d) (br 196 (k 7 14 0x12743d1322751216c7a2649e2f651136dab28be5450e2e91a1eb6a3ee522f550aca563ddec35cff8d1ee9131e2e819030dba3a171fa1cb4ae85d98f4742ca7bde5a25698bdca4a7698c2cbb24e49c5dcb662b6d942d5ee59616ace569b1904eb1a58b94750aa2896d33581448bf4ead69a6149d536bb210e565555a695d5b555131aad365b09) (br 201 (k 8 18 0x50c851f54541087a755198a3e61c793dcb19093184e942755198a82e50a147e438511f4293b212992acb130dcb3d16343c4ccc38ba4e89a4687b96628f91949d1fa889dc66921eeaec4c9348c4cd7298ab270c667aa0d945063e87a262851f44c57d633ddb685926335c255c0e43551ae5f8a7d4d5f29ebbac671d1e3e9da4e51cf74dd1f858a555612594ab344b32ed5f4ecbf42cc32ca72bde332d1174eaf226aa243c2a762a3c5eca2ecf745c7bc3dcaaa863a844cd2b5aa62aac0c6353172cee422172757517a48c7afb174868244d2742c429429d9cb219e9312631716a3ed0b38dcb27848aaaca72c2c4c5cab2c5d09968bb1b70b5442fe0657a92f70f73a912a8e54a88f72c64e1947596d96334d) (br 161 (br 150 (k 7 16 0xaa94a5fb6c2e4915b4a5335b670c7c385638fa8ea6a4d2b2ad3b0db4c9c255c9c4c53b63a562ab633853b595de4c5ee9b8e18fc2c24f796854152aaaa6c2463a7e939038f933098aee8f6557d4d4edae1b653d7649a6685d95ee4a8ab3dd3b42dcb19) (k 8 21 0x48ce509fc7d0f4cef3555b49d2dac8840d1f284eabeed56a28e81ccd23c2831cef51cdb89a1687c7c8fa14858892c626a12be99a5703aa91f214a172c84aad449390f5cd0336a72cee434d15123e1ae5fa2e06b1c86aa7289dc869b4119a5ca121430f44d1f23f09729093a8854a91f11358d0f8f963384ab81943214eeab3d59420650a769a574ea42d1722e6ba4687d76ca24690de481a1687a476522681d454a4a89f9eeaec4d0b48e7a38c42976499c6c32348b83dec6aec5d231ef13b2889a1ec0d96da2aea2a536dcb31087cc523b2a925963e47d6a3dca8a9303729491315251f48ecb5dbe8bb31cc32764c95661b9455262709d43453130eca8519a68a567a40c98d969b19)) (k 8 18 0x12729d0342d170d75095e3967681c848bd2490d0493a42aaacb3d22e44e62216e593c243952785a132d18e5d90a3a8a4bdd6b1912ba3a669d9a5275791355113abc903a8b9449d3389a1e51e2f65216549c2b2d56622ab17a4872c86822cb2742c48941aaa7672c867a293171caaacc438cbf728ea5ac9e1224f0b1494c68e4092669cb1396b31724f09968e12e4851d46194949deeb58c9ec9da824dcf7988b28e32adcb312123955e9dacb3d5064e4dc4e89a72aaa51d5db2cc499a97418b93d2669ea62a0d54651124ea62b539642165396627d9df1726293c2477c865a4c56d38470a14751eeb58ca3c234e157d53176c32ae268590b43e4e27a4f44522541aaa14650fb4493ab5396424ed471573116b2784895c2d274265a2e4851d47bad632a3)))))))))
(br 129 (k 8 16 0xfb4ecb32edae6891f639c68704cc7c8f43dae7b90f47d8e718992ed7e2ecc72fce33de769318e53a6e9595187a3e4dd0f47d7e5891f71c2c95a821ae9ec85314cd2d1a2a0cae8e62d771f47321d2b4ec95b5dee4f4915b5655152d232d7938d126a9e9769d9a251e6653657190798ca564668a9ec9c959165ac861e4c4339cacd85896db49aaaa9e90b5925a87a43278fb3c4c5ae639334c5ee2aac72be66962d79b85d9a2f718ecf4de5a85a122ec33ce36d2e35919a2958e5ac263e33e4edb172898fb21c97939caab) (br 80 (k 7 13 0x4ac534c5779472452b86c9c23dee86a7b2310996a7a9ac7d21096cac449c698c8523778c57b921679233966e8fc2c638b92ccd12d5325892127ab7cac449a24cd5749e56ef12148d279e92b99b5d862ec35d67b59ee9e9a235cf799cac61a7695a7a90c9d1f67c3c87899a4690a773d13b9e94c90a25ae8f92342531345df13) (br 73 (k 7 12 0x35dee17e63c25c71f48d210e319f2b48d3347def1918e5f82aeaf2b2662aeaf2119b1f48dde2ec3853b526568ca42bf7bc2c1568f6b9574dd7e4850d8fa164f52148d1f77c4c12daba6643c2d0d44d2377beca9a46213234ac62a429eb0c61aed336b91f8589da1695afcd72edee2569ba42c335df61ae53b0d9f0f) (k 8 18 0x2172b49d215fbdc2fcf789b5c5f96230dae7dc3c43af25894e68956848d71aeb8a76db2c46baaeea35c85b6cb12e8db1aeab3892744d3d465354c9354850923289a464f5214d50d42db6468d75596267dd421a9ec25196da1646962679742acbf9e93b8695d8ca6a991f92342c84a3285b6c6baaccf156712129ea329aa64631f0db48c992ae128c8cf36d09859270bf86bdcfb48c8499a6bc7d210c331dde3bd7e28a4c9c2bf2c5ee9ba3f0b1ee8fc64b72d1234651349d8e8f84353d4851f425133ad1c8fa275521269a4485a4291a3f2b7790d0991157252906d123ebfa8eaa8b2419cac72d4c57b8c53dd231239ea667ba7713484156b9316131f1ee8fc65ae242c310d55d2161bbcf713329586d72ce1e42d3749c7ba772147c30cf74ce569ea168f91f90c3d9e85))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,true),(139,false),(134,false),(137,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,true),(139,false),(134,false),(137,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,false),(101,false),(121,false),(131,true),(144,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,false),(101,false),(121,false),(131,false),(151,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H4.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x10001804000010000000000000000000000, 0x1d4009480400000000000000000000000) :=
(br 98
(br 92 (k 8 16 0x7b7dabc9307b7da16b738d0f19c6d1f6559fcb330c0aa7b43c1ea1e8f2dd5e8b1c630cb346c972bcf624c9729d655553527caf748b347a441546d09a448fa368aa911d4f64ad551d49174b4c48a5640d1b6b8911c74f35d130fa2daf84ad2fcab5a0ef55369122266a7d294a107a448ca91438509b44921a22e7a3d3a835c8936a2a1e9f4a11f63e9d556116479d49703489049d1647dd4fa448c43aa73a52869aa3) (br 107 (k 8 19 0x24a9f24c494925387a3e89f24ca72aabc579846d15e418af45c7f4990e61a442ae922467229e529704894d44cfa52bec8ad045590ec3135454af3ead5120da7d11229a8a87a630dcfa26890d7c8748d24b21ca618fa59ac84922455abeaaa9a7d1043ed64afa46721b43d4547da4a53abd1b39652a31265398625297922c321c97a4d5f5199d3f049a48523289344a5234a3c27df627c8d25da621c9f51b0487843d64a5519269f986b7) (br 97 (k 8 16 0x1212349343cb4889a0eae20e42aa9215648d1f6721ec3dc84e9959596042aa24697288f276b787abc6d1550ee8f11a529ed5e7f13912c83394f6748da1ecfed310f3951229b39273635549c94d44a532b396da4953524aab5341ea4f29554a6ce494a9ab1c3cfa07224a3436a72a69f6b24ad0f4a54aa308f5647d3a526559395654656542b52769ca2e22444a73171139515e6998ccea5f3b06f9dc0cf6225391129cc5c874791524a9ecec92a2b1727e69a4e87748e92250f21d4691) (br 137 (k 7 15 0x4354d4f4e92ca9eca4949127498d3955f6d0b260a521496a7487296a752346557d64449029c942ac83ed5f293a539606aa2beda2be7a3a529929545a82ca7c8f16a8928495579a44f56944a725991e4e54674a44485391a5c10d329aa939564612d455a69f420521aaaca92a1aa5) (k 8 20 0x34ce32fcb725c919c68190d4d6765455510f4ed21de96b352468dc554d3e92340c931173db4c6738ca323d2234ce3123819c74f529472dd1712581921699c73bca85bb8d1b45c8ba7e91aacfb40c7da8669a36819c73bc58e54850d2429dda42921ab492459237796645365671a369d9a7292069dba70224c919270338c40cfb4fa869196ea322ed3bb96955c9ebed170a3cad1741d56919397d923819c74fb68ab56ca751d232deadbed0316e8db8c3a48f558b77d917699c73bb193f41d3748d0338ca89c68fa52aaa7b3bacabc5789112e579ed07305a60c1a3ab6d346ca694a48a1b234bd46116914a4c12949723caf25ea37188b8964fa452906743c7f3048f34a1d663047f2d4184f6af12340ce320d5e8f2b2a308d608894a546479f55727)))))
(br 96
(br 172 (k 8 17 0x61a4f15675552aae5030e2a4becaaa9667a394b59c8a3a869fa72c6939ada16e52d69b910b2cf445d2a72d54b213dc89b4e5348952349294904394d20c9155d55522a95aaa89b94b3a901d74ac6aeab1e16aa5747d2baaaa652a5a9231e51345cd8b1aaaacaaeca5cb791ca1a85a2a82a90e759044d3a8753ac05328753690251d6f56d1f4f4b6d949fa5e1d4b5d8b1b551ae43d7b2d55793a3f15394d20d730c9d1f4d3154f54d2968ad541042d468d256b96521ae6199593c54695752a8fa8ad5438e4e6b85ae53c92712f47dd63e87d57987551af5d5b4654f41f5ae32a45175871521eaaa4eb6a2b650dae52cd243acd7ae81c9335d5256a9eadab28eb4ed132648149d2b19) (br 182 (k 8 20 0x228da108b27d2342529c914fa46d742c8729d0aed1cd7277393e93a650559f53b30cd7368943e8539564d86a7d368141f6ba2e93a12864132c335c9b36aba3293a69094ce5864e49f35d4e50e9e0b21ed2539a0954469123484e4da2d18694a7469634cb65147464bb42d1f3e87d0c8a0da475ad3392add4368821293a46eba1a4a6a6a790baa6a6b39272b4ca4ab5513b8c93b1d75f9c8a73ee522bca7504fb169394a4fa49caf15e3f8da7d4ca541946d4c94d574f22369230c57a9d412a8321b4611948d254821b45534b9449e9253ca4c9f06292a3af927558af2aed728f27949274a53315) (br 192 (k 8 18 0x12735ea3252d4955541b55d9296a4a86bd35517294d07f92b0b5d5d4e53c8791f4951489ec954d574b5554952495d554e5254b25524a23eb3a8683e45b523f259aacb69071a17910a4899a95d55495bca2a99047f22c2cd5154ce640a66a8a89a86ad3890fb5e69e9da26938652545257525455793eb53290cecd57d63682d4a2ab2844d0f92a2ab2a7a89948f24d4e559525675a9556d2cc847c7a72cd525c88c8a7b353951524ace8da4e8fb696a43ae6ab2a4acea24b2690b3a8683e4447cd79aacb256a49a9cad4d5492aab4db4a7acc8a3a87134d54f4ec939d689e1489a4bb526a224294acf49eea65241) (br 202 (br 52 (k 7 15 0x10392a3697a3e40dae2d50f9d869c564e47d174bd2724ea5cd5d74911f28e8f9ae72d25b50db859aaca27c5d06a14954b5396aa5950ba691f5964b6913553525b4a6426aeb35c8dc9c92cee92b49274eceb22b895a5124f43e853554575329) (br 32 (k 6 12 0x891b49b2547d6a44ed279aabab2a9aaada43ee642266aaae242d512308ca3a93a49d3b35c9b3e89b1ae4d9f6321367d174612b46514d2430c7d4484a9f45329) (k 8 20 0xc58d574454549d99435c369666a1669aa8aba1b64b1924a8aca44d5151895543d1514a64525191155d9a843d47266eac2a9aa8abb35329491662a7922a9296a228312d4ea1d51526d768924a2bce330c9a96aae95aeb1866b95e47d5d5352746d55759669214f35d3b9296a728af30eaa8ad2752454e5cc827dd657987554f4578fb253941b45b1fe4aa6a26f207a569ca39752bca249514892da5151c89da9e61cd4a89c6a3c94958c93d5357539430e1e27cda3f9d749292a8abbb91273ae93990eb9ac64f20da2d9d689112bc9e49d94954156f2cc979948a7a76c4cd4baa7a9a95b25596324c864579d64b8894d93a4a8226a2ba93b255750d2a2c4c54b5254fa2d))) (k 8 20 0x125bed2529293414e45262b8934ac4a2a08f759af493a875396724cd54cc93223e8ba5e93d249eca539d28a7d252916a72ce7136524ab2da42c8d71324e8791649d2abac1a9326d17d22d5175a4ea79fc4e94e26c85a9c9d2ac3ca39a95586881274264da2bec8a8c991e847a9c8d2a8eb4ecd50d228d726429375574b20f455575124ca533515d9a932948d3553a9c51549d2d28ca53350b48ca537d0d24ca5275929411395a66a592a29a8a44ee6b194a89aa4a86a241955492aaa695a9271ae5769e5564f494a4998a97d292b48d24ca3249c75a8a5325254545795a4b2349514cd5406289a4b32349322ea2eb1b492c92b15d49f54d)))))
(br 105
(br 95
(k 7 14 0x12f30c1c7271c6a3c4ca3cee2e2a3132d244a33274764a3789b2458625c934589b24a913e9ec758894e4b94a68650c6a272a49e42eae529aa848d5453972751d71518689b94b23ad66ad097276ae2ec8b2d93b30ef605d2264e9fd1c8dcf5224a51d3f94122cc329dd6e92aa92875173154948a24b5d18b325549eabb152c85796c9b30cb9474c0ada5c8fa4ebac9ca3a7f2466a99)
(br 93
(k 8 19 0xb66f1fc7294a3ad5c5298625dae2f8ff4346c4d4a5454fa379132bcd74764a4ed1345852c4d374bd864a4e327d3952d1b4562e7b0de3b852a2a7d25c6f49490a368ac5c8b15e8bb0cf62b0694a5613b8a5496322e5c69e88ac5c8b186fb568d48ca7a7189d3b87714a6b9224723a48d95395693e3f07738e2e35d1d928a5309174586d619242cdae4b848b0c75227173f852cec5f1179dabcc30e53ba2e4bc4c61c74559064892ed73d94c47d1546d2f44e826196138e2e226891a5694a4d74764a455216648111325c9bac94ae5569741ca771d48938d424b93e1179daae3fa26894654a237172c6acb0d3b44d1d1669b2e4474fe22642a55699c3ecc31f649ab89b2e4d730cda1ae57a4c9d26c9f2d91330d1d35cfe1d5654953d47c3bd2d1b48ba429717899131dd8707)
(br 97 (br 138 (k 7 14 0x97a3a6b9caa341c91a0e671ec93a7e97a0f8312b41d2f1ca5d4ff4e3ed25b28832b4e54489b8ef2b495074bef61e646990d793a7e28e93a8e562765e83aac22cc650553c08993c84559490976ab172aa13b2b394b2d54adac83d9fca36b8e9274ad92f9599c83555d729) (br 158 (k 5 9 0x4a5351145514b4fd2148b02899518ec944e4ab55) (br 148 (k 6 11 0xae99c832b4d71aed4e9565149acaca4e52189a4e9dabae50a523b22b2a73550e54ad12b2a7335143a5a766ba7f25) (br 173 (k 5 8 0x3955515e1fd166308b3186ca68fc57cec29b479aaaa29c9b225ca990a7728aaab) (br 178 (k 5 8 0x394a54d46326e8e9ca92d3493c5c48a3a72a6aab23aaaa6a928630fd4b51) (k 8 20 0x15e872ac9a91d72a4a52a4c3969aca969318e543956a72a293a96aba4210e4c9568ba9a8927e276ae51e45399a84ca24b6a4aad256a77288122ce545c5a5213ae9a634ed4a2aeaea429fe9c52eaeaea7f915eeab4724a9a94bca9569d94a5454b48443a2e55a729dcd456b944856d49d258ba3aa5242a5b22bdd568fab13b4766a929ca529214741651944a9ac8a73352ce9bb952534ec8d568fa115d526a28ea6e8692123b51928909750d4e6aa26f474ec3f45d4b9711d545caca86a228e554445c284764a5cd44a8e14caba853b9551436aa22f470fd3b52a738d24aaa93b528a3728a549481a7f911cb7b08cef66a7297449d219aa9a7295392a268f831a96042ea451d23b519288929d1d23a44d45ca1d6634ec7d9d68ba774752de44ad3b3ad2393ac6ae935a597b41e7e9c8c0a3b3523ae50fa8ec949da96a36f)))))) (br 92 (k 8 18 0x17b6453919d4d174e90a3266ba2667a484e92663a11c22c87264b29ece49cc845daa95565507869d4368fa5245195b210875ec8e6d434eb851141568b1ec8726c24912a3368a12647a524554323d9b50d4887da8c9b4ed9457532225072654e4d8a6e6585524535194e5335d23afb2bb17b29949e9170dabaaba4ea644bba507ab8fe51d2b0624893a9941c328b6a693a7b7583ab5d1d49c6b915461c71f4f50790cd451b1a438eb554a3d8cea22f7b28c89958a3484519264bbad5a1462cd1c4ca2ead4ae4e1eca7505173edae29c35b6b368629aa64fb13f91d063b1510e4d92e4e83aa827d3ed461f6a32b48a3ad21112a345966a5) (k 7 13 0x1a49147445e4e4e5d62449728dae35c91129271d2fb273418ecd43acd79a914114d2b69223e93a8ed5444ca3a3f274891f38cfa2d2749b435233354363b250ad758fa4d87925c7d28dae48d1f3ee3b151232adae194e38ea262ad365646743b9435e929489b38ca13ca320ce8cd1c9d22d517488b9fc6f27d5a48d46a5)))))
(br 107
(br 91 (k 8 18 0x9933b6d433ec8e94aa1a271b1b6a196c29cd648d154dbac5c94a3ed532cc8fb6d23286a3a5eeb44c87ade759261fa88db3ac87a429cc8d13c38a8cbd1fba86d8d63d9634dc8ca1a5eeb44cce4744cae4a511952ad636a30c38a875aaa4a529e446d46e512a4491e2d91a4f9463d9062b72345d1b20d36498a3a2b170f2992d5d61ad9715c935bc278b68bd94519275b23628e1f290ea50e2e94c55f6af17b4fd0f9d89da532f6d8b5505d60df2f27b214e529898b1cdd5350d4744d2f7d851ad5254a63e29a9da86b52a694a5efb8d89ab275b3ad6f47d294e41e4af7d9b675c54a1a770f46e2ebb) (br 97 (k 8 17 0x27e4caae7f24ab294b0327645e2b0f0de4d8fe26cf214a8aa4a7914255d44f6294931dc49a2e7f20c9b3389eaa29488b3559494c9455c551e27f2b44d03455d2bb22a0eea53a49320cab22e9b23d76e509b2ad7693a0611248aed2728e5dc0c7f47847aed2743cce27ea89fd6343d034cad45590e2249b2849294a2496a40d349ba9b292ac992a6a3a5e91a26870ab449364989e4c92344d0e0d29a949564c87ea24f4c198c32a4ad396a9928689a47294bc48cf60d8b64da1cce45525252a503398c7752e1d393c82aeae54515b1cac456570f48d132a25dc0dcaa3) (br 90 (k 5 10 0x15f5352edb51c1f5224aaac1024892b1320d568ba068f0fa41823ea2313943ec6d56a3) (br 93 (k 8 22 0x3a94b49276a88eae94e49d8dba68c65592f3a9474ed37286a9cad0f40e9e6f1359daa6a3a5e036579eca323d2623ca35592f226ab1b87b378536ba756144529447a5494c579a2767b282db24c4aa2a51aaf7e2ac55c7d29236a0c57621b6634a47551d3b0f65191eabd193b51cab36d150ea4eef6454a5448a323a1b5dca87551ca6aaf0e554450f6a5256f214c89174670f233a8c8f4649bb582a95e7b28c4ecf667a79f494a6e8fa1e81a764ee5e4753f4851543db611f3f4552155c94418c64a54d23d261dc97a3d56236ab51bec72a36272af2727939420e2a9dc6cf64551b3393943c56d0c8344d1f17) (k 7 13 0x1264f966eb15659c6d0f40c528a5283151b6fb29c864c852c8c5391edb132ab8d8db2448f24c8733a8c454751f6a5519e45988dbed4129c99519fc16532539f61954714e8bc7d3d9a8164ca9109945cea3db2875114931d255aa893065908b69b9267b19c55ba43a9f655a8e2aaf0da4889d994250d4fb0da50d466aaa8aa52a2a97)))))
(br 97
(br 90
(k 8 18 0x47a446d22e438729768987d1963b87091268632a88a32b13a13ad1e28ea699ca6956bb43ce5156a6c74a5518a512c45a0d0f2ae32a2b1d5ba2447947590892863a23d3d48ab33914aa6a2e29a7d5644f66ab2a44a510f40a6b1d4788ea725d9228f2984888aa4a3c4788a392e81df066321cab5185294681274895bc648c9192969a9c93d9da2e15ea12fc5d9d657a248b26c5797645a7485a956e535172e9566925697915938b742f7a4ad3742f462ec910e8911b6aa2330b51d3d9d89b2aa92cec5a4ec9daece51f87d2255509e45a443b8da93a0ce5439470c683a772b5541dc7f95a2692aec52b969a2443b9f5562bc75c9caa923158bba41424d99d554e441d42328d64d8da3f9130f0fe3b91618a1a83394d20525d284490eee5194890ee459130d07f448ee509b63a2d28a9d29c9398c8533507722e8f0d3952299)
(br 114
(k 8 18 0xd2c3a5eb2ab68aa4423c79348b1b26915ef0f0f15d4753549522b2ab651cf2a8c0c264d22b4825292354d5744d2b16ba193695c3d03092b3a075b27eaba1f0b489fc8ba561ece92452b898ab9d8265569101f8d34344d2bc69fc44d2b3f9c648e7c2b4892ccf60172d9fc571be8647dec455494a5392255a1a5154a4a52751f2193943143478de43c9ec6274892951d16e479a4a1a1691a578728691a567f878b4a574742e068b0438968f17477115129490d0f68f4687b5293a44d2b11a52ca503455517488d03bc75952e8ca89274a74c96eaf0a524d1213b5550d5a22c932ac9b7493b4751713b2f5b83c93b595b4694751ebb13643d4e1bcee5b91342ca88fc538b69a4ad1340d0f52d395944ed4515438869943687a2e8ca891d29b4c8873a4891ac8f1024c9dd561123ca1ea514d5748b46b4a52d6652a3)
(br 82
(br 139 (k 5 9 0xfb0fe5d9d6ab8eb1d6e92b64e23c939d67f61d1987d1c20d5e87a565692155d0f5d88f4eca4e3) (br 148 (k 6 10 0x12b0c61f88322d6e3f8eebb1074dc90a4b23a38fb5d9219584587abc485351e84a2434755c772deba2ef4aa30ce1e83d8ca565d90628cf29d) (k 8 21 0x24292aec4991245abc2debad2a8c9d087aec75a1a90abcc7ae6818ee57a8c5ca768ea990da889d718a327577858a1cdcb741c485492e8914492743e9e2755d86d1cb49496a569448eb5cdbd6513a15f435192b08ca12bdd64661f510ee8394f0b21ee3c181e502cca6aa4a1b512569ba3a4365f0b21ee3e58aecad2714da7c851d434449d28c9c725dc893a5e7da6e9592143e4b4725f6512b3fa1e75d448ea6e97c2c5bb8f4e21f2b4dc4e9c7274945c913211277592538d220c5272bd4653d0d2264287e0f2a630a348e16b2ab67181fc4e51a1e758eb2b96ebbd4475b8cbb907c7c2cc622695d44e32570bca86c2bcbb2754d436a215f0f718fc116b71dd760de3b85b472ece3488abd4440d5b31a334738d5e1c61f9766916e7921e5dae53b3b)))
(br 138
(br 148 (k 7 13 0x556b30f2a246aca2b4ab2349da7aec4c93f59487d3d768b322b2a465a5574850fa7abc13aa9a432b51d0f3eaaa0828d1f551aca8c29f2b5555e53d776d045a1c5fa76562748b4197d596aa45d072dc8f5d859d3cbf41d2b28f5587bac50d5352d23a39554dca38789d1555b27) (br 139 (k 7 15 0x4acd48793f816c69a1a572753d6311eeb45a4a0ca6987a441a499459232ab4f5661e4d5d69d1064888f2655987aaa1327920e6355656af0a1a3cad0d2b7b1b323c85bd8e925c921b69354bd2b75ab2bb) (k 8 17 0x2dc3ceb13a7f0759fd5a5ba2ccea4e49c933fa5ea31d6af0694e9222ed273b8229dd461472b43d5e1d63f946458b75791c508ee3a55f4f15e8943855275651151d04857c9c5719d07146772dc4594628d423b95e870d877127a49d25fabc3b9652255e871685188f270af9395c978e99399c5dc1c519dcb71465791628c34c3e9eb286d1dd12871fe0c122b9564e9a78a343f2244aca1273d946569d32b0ad95d2c4e95e9fbeca5a4e3a65e44acaeb43e54495169f8f24e8a307aaf27732094622288ea8d3f244312bf0a2a2bdaab2b48d25ae84fd734f59489122e95a66a990224bfa1a472752d3f42d2b24f074592b4fd2f15d075d83d9332b41ceb3ed235793a41c1fc8e438ee83a2caf27546ab)))
(br 50 (k 8 19 0x15d07db6b02349124cb4a8ecd43d8d25c92b20c5cc3e6a9d16e6d1728e9e4479262b53a7f11da689d4cb069490f4e51d2db299aa8c87947576764ee2eada7a60c49dc6a5a1d17b2a44a790f58d2b132834e8939f56d2e56329e5ccad1d518e94887d47441a3aaf245122ea1a4653d1232f21b1d06987ca6cb9510f4e4da8e95e43d1d2beca38d238511e3e83bc747d4c82a8fb354484cd3d0d4e5654e91d2649d3c89d3f90b43d3d09971d952260d4d264a79128692b21b47c18794ca9b3551dd4248696061e368553c90f2b4fe8e91d21e8e9f529519172653b2764ca333d59487b8d2325) (br 146 (k 8 18 0x2bd0f2425d44ec858d5e555507534709d5754da39a45d88d57a1e3a68f8112234d94a3c7413ac0cd54d174fa4663b51277290e94650f488af0d28b43d193a68e2ac87d1d761a5694e83495e8b2ed0f465c6534ab21c9da8857c4d3b949545da4e58e06156bbba8fea889ea8e912dd1623a488fa90954691755e4a5461515e879162bd2143c579fc6d2328ba38994653a52569464e95d85d5744c9b4265229db284c9d28ca44411a5814767a2753f948d493a062349d23d762ecf211e56a74fe1f52b3a51613a6911e939fd0357825951465638797644c8b949f54645) (br 42 (br 186 (k 6 10 0xc094743ce33eabc4e51e3d96e74aec1d34742cfa9ca442ec91478fb3d9745ca729d17223d1d3e921204bb55) (br 194 (k 5 9 0x2ec508c2ad1175dcd490a4eb1a7e474e9a7a7251d394f66a910489f66aaf) (br 202 (k 7 12 0x2baad2dc4888f1a4b94e8915255d5d95e4705b9029d1b48e051762925c91d3a57902aee44244da1b48a408af909741ecb7909034f075a259153d762428953c48542499755e11e3d9d28953d222e43dd3d3b35) (k 8 16 0xad1b438e72484811b4ba53d39be8909e53b3a63a911294775a4ad2f4a692bb02d1a48e5c84796652525292e69a4a7225f445534a8d2672a7a744887b3e87b4eabc95a728ba5e94a9f5d0b723c87a84478f6ab5d92b2ed1d285810e34651e545293d951749f431a9a55a2e5d20695a1e34b035d5783d91e4498c9ea163f2ac874e4a3a73174890f49c3da8e55923390f65bd3d3b352529e89d24e8ba44bb2bc8e13a48c840a0dbad52722a78ab535294f6723034f6442451e9c9d2ab2daaeb034d139a3adf172dac0a4f299af1424455a9b3f2bc5ca729d90b824a6ba0cebfaaa95a1ec09838eabca78ab75a3abb1172ea9e9ca449ca329d9aed423a8ba526dd692f4a6920ba1e63a912be424a52fae88eaecaf3029d1d2448baa3a2e9ca466ba5)))) (k 8 15 0x26483921a39751b4baad93f49e1a9caca525199ea441b54226a3a5c8fa4691e55922bb12210dbad1d5d38cfa28e71a7b75694baaf13253d0d4e5222643223c995c87b2096e9d09ca52a3264313e84c89643e52a320c51aecda2db39052cfa5ca8e9e9ccac1652ba7862b2a730f0eb479465baec83932834e84392794a9aa31bd57a642c94237b913eac21574f59194d3d0dcab0221a9c9f6da9d146509b45d1e9145b4590b24cae53a8e83bd1d0b4887d2755e9481fcd24ca74b4a53811465792b2ec836bd3b6d0a32dd3a411465dae48a25))))))))
(br 95 (br 91 (k 5 9 0xd29544cb3136899725289922dd69713652a26265d69d3942371d859b626e265286344dd6b5) (br 116 (k 7 17 0x11b40c18d0395a2e97a6ab6ae4aba0e8b95e43cfa4393d42d4748881a1e9d244af528a55ccec979354bd2b25fb326a95a5fa3419431992bc984fe864bcbca1cad0f3189dcbd1b2992915b1b4aee612e6317653a992b8193559bac6d9d65992f46c57aa6db2cea24d4af396523ae8f2708b2eceb85a5eb2892a6b3f9ea8eab8e587a4e53e2b1d) (br 86 (k 7 15 0x2747925c7f40cb31554949971a2a91099b496d4a642a196605958439176aa55194e5495231303cad355494aa8ac740ea4892a3cd543cc55162751d245320aab292a8aa2c9753bac22eca8ba912744e97675aa8ca0c74305b0c6865324e2ab908924686aa966a5) (br 61 (k 8 15 0x9529c4f956e32728e94c4f9324a98d131d63f9261bc99338f21b659a772744c89a76599b74b08671a26eb4593d45453e6f0b8da442cd1345b942e97210e48936752e4a511695aa8932389920c93358b9474eb4bd1312295a1f0b24cdba18eb2946dd450b86a5c1fc6143c7d5292222c9c872349f63a1f48b5c81a52a4f9227d1e46f75aec22d562ec9b36ceb299472acbb36cc63acab4183e8b2869d43d1545d59465394a58986529526af) (k 7 17 0x9b22d032ec9f1d689c2c488de3b8ea8a8912cc5c922254548a8f44d11b488f2579948a9f449891939725552b75a7435aaaa1ad66a1f4b0adaeb464b922871a06af0ea228ca8aae56d22b590ea10e9d244fa8a89d244af32bac2464b13122acad6ba4d44d1ac579724528622994b30ce489f70a4d56511465494b50438fe55c9d0775d1c5463b0b8683b8fa33abc24d1d579fc610ca448c234ad52a99))))) (k 6 10 0x11319d374ed172769b92e5aa2e9111692ac6aca2e54ce3a784bd5d872dd1789abc5a8b5504ce5b91352c8f2b4b78bbac518ce0fb37a7915a085691f3719d1638d354562eb9)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x10001004000810000000000000000000000, 0x1d4809480400000000000000000000000) :=
(br 142
(br 114 (k 6 12 0xf343c9aaca2cb2222d412d6b26910f3cc5243d03266a3c351327e93a1ea39c72547ef2792a24dada43d039a91349d0f40ce323ef3bca2426cd338e262d4c34fde638cf381ce48f9ae87a8ee9) (br 134 (k 7 20 0x4c987554d42336b30dd648aae11f4fc257694eeb6c479d5c914852a56469aa813552d4ed3859c679a45571164ad4eeb484ea122a7264c3328e992dd4a52a2546ca272b0b4c792bd655454a3cce992e34246ea40a4ac68ca177513a56526653986768954ba50a8b22650db3292a22c7a3e9513aa26f26952734b5150c81cd6720e551ac93347cf32670b40e32b5) (br 144 (k 6 10 0x9ca5a951953511b9fa8e2eb3b1e61e2f2b59c8ad5ccf416b3343de7370fa969032cd555292a286d4a1689565395ac4c859e6555965681cd85a9ac9732b) (br 154 (k 7 16 0x12f2671f49492d844f8ee2d5165989b8c52a2d4529926eaa96d8fa4a25cb54c93d53d25c883d20ea43aeeadea2a968af27c8b1e9224ad5b5b42a987554ded20f44ba6752592aaa39ae13e99bace335cdb8f8e39ba4a890ebb09e40ebbaace59ed33f586166ba3e38cd72a69db6e1e55cb4cfcd781c6499aae87922b90a0bace38fa87391d68f89f32c3ab6e16e9) (br 74 (k 7 12 0x5d922eb25c8596ef335c8c8d24cacc2db395a487a7f19c788cdd4254b4b5bc8b71d53b9b96654e16db2162bcb54c95f42c85d45122d493a16a89645796a99ac959544899e6b58ccac5b4b296b432cd0b9ea568993b4fd5f55c9fd3c59c9e3303) (k 8 17 0x21e9f14edb40c819b614edb3ad94598eb959b7150b575a1e2d5e61128cab2b51948c9d3254541d6ca4656a8ae65b63ccd335ceb2ea32a4a8a9561d48cad515ccb6ea60f315554a5495660d2591e4891595a94a92c6452aaa92ba6562d575075b294a27b195ae648cc96061516456a52c64594a58ce644545529732e914a92acccca7a92c0faa2d4a5227031515a895a06b5a6a5a5d57d6454d928b3529252cca540ecb1916a52a5ab2afad49a43a8aa36d658a94a92897b392559a56e9e0a04aaa2a928d35b51942c75c9c759ae79a1687cfc489836724e3ae7e87d4d3e4548a9656610b53a6675102ad594651e63a95715495b65960785))))))
(br 137
(br 114 (k 7 13 0x23c30cfe30c9f2ccab938c32ad8ad71770727e56686b687fa889727cab2764e489294d83d922b69fd5126e9b478632455adb11f50d1b3fada2d525a893612aaf2454b1cd1b62bccaaa1abc852de512564a59ca521c957485331e6916292752d035a53357cc649ca5a8b8c3a88918c9f2cd4a27cca30ca5112915689112d8ba4a4e61a7b2e825d167b33899c5e0ed3) (br 74 (k 8 22 0x15d4356d1db2d21b211166056a52d442d45daa91676afa22d0396aba3b46fb68ea32cf34894b7908b917555f4ed2a8d252923c925aa8a7bb92aaa0aca5556d296a22d67ba92bab296116a89aaaa36913d4b6c220aba2dd2761486a5b5125ba52deb4875c864ea587a969214ff4b5559479b141bd5f643554f4aad2ea4b35915b546aa9e8556fa628ea2e964a5ec84d98a912dad48ba5518a7d22e99a96f22ba48a2ca51221895e6f2d5133913329699c5d219695545d214e8895a89b42eba95883a2cb59eca449db6aea8e838f38b92d576062467e316571911926d5e5b5825a8250028cad4d22bd5504a1e9fcfa99) (br 134 (k 7 15 0x6564a42c911667b2dd4b792c2d49a4546b2aa98a59122aa96a2459592a645a8d216b7a3eada40c9f5283298a916556d0c648a064fa96f21f4692064fa9445a4792244b53154d14ab68fb514977250521555516f4b08a5a8ad43dd4932890ea0d3a95447d5656a312755456daa85a8fa1e47dbc9129f1dcb352ce4aeaa2a6a5a0f3511a789aa8d32440fea2a3b12751f412a5a5d9290334d4ab9) (br 144 (k 8 18 0x1591a411584b90e34e6fa7d06d96522448f2ad15a23cb72bb7d2baad4588f2dc5f2b4de3089cdf4013e9d4568a3ade550aab915a5052b3aea561ac91227427682699d6f2226d2949145752d554f29c85da049f1dc912bd1206f30caf44d57522aa9f0f2b3b0972a52ba96a7a2e48fa8f5d28e71d56f2a082ade5552cec20fa48ae472172750ea91204a524896de7921947d29512348752b49d2446523e89d48bcd84694b496d07120af22caac6aba89b4c9449555b085bb6c33a368140c8b10baa9da9eea58944ab24f54d94852a2672b50911d4b29c9124796ec5) (br 44 (k 6 12 0x1a63fe4c36d174eadc69b8d51041ac917094496157236c25614d27509fa826195496d4c5a5592ab1a96cad17c28b4cfc71c5eba59d544fd1659a06c5) (br 64 (k 7 17 0x5a98ac4905c121699aa276a7a5764a24a9ead70a5453d32b253a896c5d2b40d4a23cdbb284ea95666352d62c644914a7596ab28a540ea292965535552ab51496d2555254f75212d575252a8fa52c5c1feaac6aca1556ab6b6d03bc8a55b632891256d862a5b3349c69d2e2e554c595ca40eb554942de2ea514b03bc84ea94554963279) (k 8 17 0x6b8799543d4b5652d67e4fea69f25627d7645c5c27daea198b0305515a3ee352d9284c9d4adaa834a656adb18a52acc4d8d747c7d6984f8992dc8ad326c4fbcc6996ee38b8d31c7173195535e564fc4947d6996b17459694a41ae913ade4bca52b4914c093a4c8d21a49dac9223ead4a69914e95a35d9b6348a5ad941949d5c8b9348d355cfb256d9195449b50c7d1a63193e8bb5e0613a48a955515a48c95675d09f22d032ccc6916ba56434a521a532455a92b08b0313a48acd4a62e640ea0dcfc993cd2954d3e2ec8b8b84ca7c9330d178196634c228c65a98634c9f6b9c71722c5056a32869104b9b28694a5192e64adb129aab166ba172b2864ed5f45daf03129464ad9294ab3ae95d1d481966a5119aea7ab53173231)))))))
(br 117
(br 89 (k 7 13 0x132695b4412441289132ada2093a2ac4ea645da3cfb350993485a1f42ed2b4eea4b0e056d1066a4507934ada488fb5509f2acf32d862948922749122cb7349329508f3a53a69922a524e878993ce569e86334c792663f15) (br 129 (k 7 17 0x29d3521d2b25a9d82293b1926d4d50e669a85abcd3b30e5690c1c4d9334d52b8cd5c5d9e695d3c9aa4295c3c83a9e9ea564f52b4d90f4ae864ad3953e6a59c9753e172f039869d24d54312a5296b0d3b4e39c8a5569358789f30e572713227aa8cb527485b649c359069f9d92d4ed3f4ad217990ed7) (br 109 (k 7 13 0x46d2f42c56a5aaaa6b2743c9a9274be2adf92763c4ea6cd3ab9ab24f83455295bca7c587f5dcac8da7629e568595f4ed292ae5e54ced18c4e95a48b0cf387cf462d0b4ae5e4ae7e25c5cadcd787a4f19236254b526a4accd653b64e85c349a8fe62da55e5a6859434cd2b242f35389aa43392875543e4e1224c93ad3ab8af0fe910fe9927daf1f) (br 79 (br 134 (k 7 14 0x1335bd6524f0b0c641d1ce321669c7c90a56464d342e3ea7a8e1cc9ca573334e4e2d5ae3f1165d92e2dd1f3990b26d0642c9b2dde6718d76981c55a7626d1f3990b2dc9b799c6275a61505a92b273cc5ac1d1fd29274ad4f13354c9193d1ca3c7f162672751ce33cd0747eae5d88c42c9b418864acc6399a649ea67996c47c872ecea274c1244ca3052acb) (k 8 16 0x12f69a338526c76a7a8a96a812544ad3d399365b9394ad0b51e665056b69899a731f43dc7351a6719e77b0d349f0a4d9024a89cccc9eb4c8fa1ee39ad9c4e5154ce3e8789dc7d471a72f43e575d133838d326c5b14a5aaab4d15a9d2828795d4c6994d57d3b93a3225f4f29d6b5049595694a9b3320c5ba1641dccb5b4ce39ad245b9061af0747d2b9992741ea647da642cd32dde61cc3354cd323e95bcc2a2d499aa669e2c5b9a7570d25ccf4bb1888fb4d534ccf365cfc79a1e9da666b8e342c56b4cf38f8bb22c6f116a78389dc9e5721)) (br 69 (k 7 13 0xfb4720c9116f0f10f3914387a6628e9ea5355169aaa1e9ccd4a3a67152669583830eab2771856a76a38a3d0d33318feab0f650d1e56c2e3f2124e8db16b29c60f27524eb5a394762d060ead296a4ac2d474885594c87151a1ae6718f3478f841eea9a9d45d1339d9565ba54b59cc3411fa18d66334c16a63a1ae611dc669d1d0e1329d1744b954698fe93c544cad5872b) (k 8 15 0xa79125a94e99c7c5aa67074f429e1e21e731915e34a644a43e976898a94a9a84bd3f85a86938a7aaa2a9ac7c2a922245122dcd29ca533d0cb9995f074ac848a94a38c53e86a99c72f04c9da874f4c62d49993a321ec8f3b07fa189d4da32f34acac4b60e2064e8f875295352d47996e959f84abcd4730e56176c69ae95a95654d447d358596eb507b11cbb858fe4d96e951d95d24e95ad45a89a3ee14651d474cd5652165ba548a29c8f0729126cab09b1fd197996e3a8af4c8bb26556952787504e9f4911a6163ccfe5ba54b225aaeb1aa51d46513ab51323e94a2d4434b49d34879c7cd72ad0757a54c70d))))))
(br 107
(br 129 (k 8 16 0x4795b1736c495368d91753d435252b496b6c52641567e314932b65a0ea929cc6760925294f222e7311e56a446715a60a867972892cb4a7cfce53f8f3132db30c9f4b92b45c41b0447b956a232db1373b183175dccc30c994b88326c6f2cc8730cce6056d564b91f4e6294f2264fe72872d5c5b1267f6981f50f43cec4ab6d7643d5f512429d96b57d2121c9f30ca898a698f24caf243e333b1368c92a629a62dca8c321d2127c9a98a8cced2226b3b5c8e966479264692e7023144ce929ca56da4b6b33d) (br 131 (k 5 10 0x3f92e559765ac8499a7f172662571725e5bccd2569956e5133799569509779a4e9f) (br 121 (k 7 15 0x254c522ac1132998afa8662cfd227f0c19999c909b76f1229b8911fe675709f225024a82db6c953fad42bea8cad4750d3b466ae12a4fcce6e4653b8f92b56cdb2566dd0cbba669b4ee7e9707d4a95a4c8c5465229d92e12b0d45d212a24bb6d6b1b1574643fa331f6d87f3149b4a8db8da2eaf04d95a529228118e2e15d5298a818687d2641f6668ba564ca44c12567325d3ed3) (k 8 18 0x24e550de53cae7f2dc8ca3e316361ec5d2b49912699932b2a3e5698a3da444da568d92273699332cc6dcfc4d9b63bc6c2991b3d96e4cb4cfe2663fb4c2664e9db6d1b609273046da773f1366dc6d6a276938e6db54d1b0eed35783da448321cab24c9526c4d52ac12324da3d771712e5cc9312e9d92272acd2b126579292b4e63f96f5337e24497d2834ad4919eccdb63b517484772cc59ccc9a8b58cb6d7636cb31666da44e512272902b56196b45c59a2e61cee370f))))
(br 147
(br 113 (k 8 22 0x2552e819ca3384ca74e5458f26996c1ed2e698812553b5708b4e9a642d2f2112e50c6745c3c55890966729164d0f423d16750554dd16998de953d845a1e6992e7b2e8458de3c9ecce53844b94654942aa555a156a74cd2522d964ca443b45691e60c5d5f438911ee5e1dcb35b9b6730cb2653a458629651924286a247926522609f4409b63152221e917291b42c8f102489ec994b9253143ea1d16c326621e7b30d0b21cb72b52e42c1a5023b92a7b174ad488394d28f4ea944853526516818916dae46d916154d38da06879033948b30d1e40c8b254d34c982af) (k 8 14 0x2b49dcac9f21a20d334a93f0b2a661c6d0f15e4385a9232b2b50f858c513a57cacb511691059a1d174793265c3c1029d9294aad08f45e6645d8ae561c0c4fab63058a90922266909972b13e9595a99cdc4d4edaac3476c7e16435394ad033960e8bb4c56a32959254ae2a768ad46652172579235318c95b0cb326a1325cc9519d28b3dfcce1e8f92b08334cb34895f1f173514a63626b0f5a47295a3e8ad619733321e56bb6060b330eab372ab8d0619661f0e58b9bc3cad0b330eab0d47c57d4d1c8d3c5cae16db))
(br 157
(br 92 (k 6 11 0x17590a6a2cc0c79a2e81c342728f2666a24c99699354963243d362756edb1e6718e3488994ba7c16f0f46db6859352b52581a0e8b) (br 82 (k 7 14 0x838ed4ccc3274912d61641d0f4d895d34954b48fc35258c8af6287921c97394b55bbcc7289bc349f2ce168d9372b53f81a2ed312e578abc5c4ba9b334bd2b1a68c98b1b42cf67983ca52d342d5a266970b699a756ee3) (br 97 (k 6 14 0x7295b0351c4ae2a6998aa3c5c2dd192463645d6f4cd2e9595ee31968195b0b2aab9ab692a5652d1b9baae4ccafa788dcfe8ef313740d2b1ee6a5b98a8ca16a19e665c3c4d60686a2f07) (k 8 19 0x2162da6c8ba1e8395ee91652911245926308ca3c93a4a85a91676a243a8ca408754eba4484e5bc8b7a49e44ac653626c95204650cb34d36891649a95ee910319d4a72551a68c98a26f0f4ad0316a76932f320ecb34d37592168ba0e1cae34acf340d5745d0757db4878db38e6a2d5258c8f322d8a265a64ad172569ba0e2d4ed2661ef320ecb34d3669092a6e76a6de695a3e97a2e12b4db6e1e55d0f2be0e16a9b95ea7a7e87bce0643d1f41d1b6589b699c6731356da06719e68c98a6992b4bd1b42d0f21e8da173745c40917074d9f42751b1dabb0ed4a9ca409669734c47a868c9a6af7995642d9629672c7d1b40dc687081b6e6a628db6991709f2550b83a9e87a6e4cbcc22e0ecb34d3691))))
(br 97 (br 182 (k 6 13 0x266a595e45929455a71732c45adea595ee322f0342c719332bde625e174f1a665a9e85d1c90a2eaba1a57a0707) (br 187 (k 6 13 0x18b0f32c2661e97b6c5690e494b54cc0d1726687891729035a95ef312127f2b326b3c5de697996718599b645cfd4b34d474be1632e1e242aba2e87bcccb266064846743d03434af22e0f59) (br 192 (k 6 11 0x859b68bcace343c96a43374f44de568bc3434d168ba0686c1c6d8e5819c626e91394b52bde6a39873b45bb6ccb40cf38788795ef321ee340e2f4f) (br 197 (k 6 11 0x1ca56c0c3ea068ac5c6d94e99c3d0b21ecb51c99a1e5a91757bcc8b96e85b8c9592b8190350e1ea388c9230f719170d36be2f332a28bc0caf2330f7990334e161a681a1e8122e0f59) (br 202 (k 7 10 0x59cac8c98a4ada71738c4852b9fa8e97c2c4de56aba4297a2f032a24f56e0fab58cc3c81a1a45c1c8b9c64ad3338e1e36e1638d0b6592b15ae52d70f45e063951743486add0b16f6258a8ca16912d462a1e8cabde74f) (k 8 15 0x8b2d45bd8979a16659b6315c69122e4e565819c679ae42d4912bde687a1625caf71a943950d2cd7d9593325caf1b6d322e2e4ce5e22d6f52caf718e54848cb6ccb38e1e1a645c344ba6645accdb858b3a6eabcad194850f4bd178192143ccb40d0d18a81a2e0f590992b6068b95307d2b6524ca2edb87a16a3903658c542cb771915274e52d472a32af798959d283d54ed46495a3297a0e8bc3483c545a96662aaa8acf6b3a9206859e68b86da74b522cfa232f342ccb36ce3488b2c0ce33cd7245d0f42ce3528e5434b326e959156dc5ce32328bc0c53de656a8f0b2569ea061dab54f6330f206868c545c1eb39f)))))) (k 8 18 0x13f52d2155c230ce3e76a3639a1e4e51743ce581b6c5da2aab9394548c98b4b8ba8e45cdb8da061fd0345cc526c8bd751b9f91750c92c0ce587bcc8791f43e6a62b8c8193e0f340ecb5d6150d2ba86b0a2496453b4b213a84652baea1a909d46a4dc32ccc8a2a9170f342cab2108b85436aa3cd0f42d0710b45b4e2a176f334d4a42cb711787a068d95543d2b244fe45d410ea914590338d5e55d3745d76db4544d8db4353a4895ef3a78bb4cc8c96ee346d0b34c8ba42868974fbcd0322a45c1edab9))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x90001004000010000000000000000000000, 0x81d4809480c00000000000000000000000) :=
(br 98
(br 113 (k 6 11 0x3da9e2f87b8f9076196626cb360a5c4b87292297619668f1164889ba3292b34a544da67991e9f06720c529d49f4b9cab7) (br 107 (k 8 14 0x99a6cc31ecfb12b79847a458655c9c11e5b1fd434a536959f6619571b1364192647847a447f4f9ca4cd821374d4d5255a83d91e91395870308346d4781a26958b706b1fd034f9edf626c869ede61f77b40c81c84914984a912b52372155abc558498c3211da8fa444099c48a3e6d2de818e59ca2a8d9fcf6266cf96dc199ac086194e5319c7bac9fc4f8ce8fa444f90d19d2281abde61fc9b2348729c204da44a7d82d3) (k 8 15 0x20660a7c53a8e5787a2bcb225ca77293744d339c88b4ad031dc57a9de615e2cd1d3915ef38392b1ecaf29d071745794ef37db0c1949b22519106359368c942978989da4e9f8184493631a33133ed5e21d7758ca71caaf30c3f95f130ea579ca5d838c329caf27c96a969992d8392951d0e40d5f1328e8aa67274edd2564af27c5791f4fb352779896d653b09b3353e83c4d2760b4c57845b348d98666ad493b045ed8d2d5164d8fb8dabde6b7)))
(br 97
(br 87 (k 7 12 0x1f6799dceb22695b6c35a0652a0e8b39441d2b20de62aa92bcd0734cb53b92b2edb614e95bccdb72ca422695a9e7714ee579895b4e0e4652d5948b1d3352d4e5819d7471e616efb41cd33b88b4ac95aedb64ad3734dcb15) (br 71 (k 8 18 0x22c8346c668d24ea9ebb1fc35876459365dbcd133eceb1767594ae317648a368a9352ed1599889b95192ec831065d9244d686a4a4b210ba328aa3194a8ca4452ccdc64cd135bc44ef64591355adf271669ba2693cfc93c6de628e71a44833cc3096a26ceebb7d9193edd62d4e50a122e6a5a9cb475952f4ce069722a235191656fab89b50cfb9f8f3998ce39897318bb244ad3cdd64556f38d4f4fceb458b5494a3a733581c1c90a661dc19d4a50a056a7289b1fd2729481ced2526767488939fd332d582d70fb20d4a728e5668b3ccccd49493a32e3455223ad82a7) (br 63 (k 8 16 0x9b20cb367caaa7f8f5bc4890664d2526e41dbde672ba4799f669b044e9125ca647b1662b4bb7d894c4da6394bb6d8b915aaaa6a8aacdd6b70b32e52e7d9d681a1ca79b636da6819597d9552951575a9c24a0699ace92895d1c95ca44da57336991b6089b46d035a849494b75d9554d469a868ce4c8da87672deb74979e5bc456ded340d1b30e91c9f7e49d0320690aec8d93626d2b44edf332b293c573e40c4daec4894f15c799317d252324dd651324b279f9152d5291233f16ebb40e9ed7) (br 151 (k 6 12 0x6092f3526d191137d9d6b7069a4f95aa9195556a3acd7528db72a4b2914e4ad1b4fd276b9a6839d7151422f89b44d6e232d744d0740cee4e52e4650740d4f330bb3ad6e1b72746d4ee3) (k 8 17 0x818b9305c69710d164652b4b9719e6758ad36df63b88725d233ae0eb71c6a59e6838c175a06a724296a728d94793a06d71ae41c7da5cd71d6a7948a72dd2715a2eb4e2a4dd0734c6995c69a6e79a067729c97998d31a693a32a188b334a14ee0ea7a5c66a4a50a9c25e0e53adc39843add765a92260b5c9e2b62197699a8e9726e59a26839a6a39d6b7132529422656e4ccb74d9665594740d0ed70784de6a9296a72ca493c5469a329accc4651b3cdae5b92ea78971d6d3839f64f0f849cd38a8d394a5d470d324e2a34e52a3b5c75919a3a2aa717cfc538eb5ba4e435071a6fb1073ed2e3ed6e41ceb40d4e16ebb49d036bd3c9f6f0e31f69bbccdb29e36458b7465d6a5875adc99a8e971caa7073698ce5ab5e7e5f)))))
(br 105
(br 91 (k 8 15 0x13e2f8ca5691259b8caea1a3ee2aaa94a9dae49da0eaf286242999e43b2be76358caab2b6a843b91256a4c44a95764b5391db217d90d4ecaf50d3f8db5c2be3e5da8e62c372ce6646dae13ea72e4b3c0847eba86d954d15aa521ae5ac8b92cd339db3446dae4bd5f71c9c6b89f4e4d70ad4f96755585f64ccb33ece3869291399facce38c86b95a8155499a7e37a2e0eeb1599ca82948e3968cd6047191481a69da35e1a079aea24a120c574ed4b513210a5a77333aeba5e6424665a81434238d647d7218d3b41a2cb095a8cacd4a10644b026921b592e44a6bae091f51ce390b0a4095427e42868969fd2140966a5aa8336aec69b56928ea5a5a7f0b9a39da71c864b13) (br 87 (k 6 10 0x7727c72a323bb5c89c1d3b3cc35d434d9425392b27d191944f9f4a7a38990faf38fb34aaa4a90819522908fe773ae8e3ae2ab9) (br 107 (k 8 17 0x4d95a4994e33a94e54945aceb4ad3e5594f471ca3a94a395354ca0e295e7332765594f1f24a27d4a469221fc6f27d1f3d87b1bd1f338539424694a9495f5fc6f999fc4fa669174848cd48fc9532b309f8ff479a8ca4a64a1129f2b499234ea566ca8f9495348dd9475998958f64dd65335ee2ac113347c9959873245561dd26b926627a3e095a84cdb68a133475ac85789b1e7f122448de4d92655dbc4f091224fe4d92655cfc4995659c7d2f56844c93a3a2ab79fc37a2b5f08941c7754d3b90a2b1f1032f3d89d99a92a4c9b1d582bb) (br 83 (k 7 13 0x7592299294869334862aaa8b35284663e9f8fe8b264db2cdd657d2f4fe4eb909bab9353ea662aa7519565147cab033575b0494a8e2da93cd4355d495a3ee523f254c92d394a52423fc955a5950d12b75a4f3549582cd) (br 131 (k 5 9 0x4554d2950d142c093651d2943b3577056972971f49b66d8c5c9824bd7713037a2d7249982eb) (k 8 17 0x2cca3a6631c4c89cdc8aa672f113334eb45902728c118d671f15a79886a4aa13d8ca0f6e33e937132e34a5360f241a6403a662449b71a3e7b3a5663ac5522a9b3358219a3ea3e599127b3cd769f15a3d89a8aaeb1f58214a92ab47d07d8f9367dbcc4d9667b6688b2cd725f09b979214cd158f8298be329353e87d434bb4db344db049aaaa49e4a52a2ab34f99c1266d9f6cd569d24485da2d722b4bb5989b6087d4351f26c2991f3daccbb075155d666a06c14f9bc2e4de27831c4e7e3353b44e3e0509367b71a06cd3ec5750d4864aaa9cb13454899e7274f9dc8f9f62573347d034fa8e2ac8b1f44ca6c1ece94facc4b95a33aec928fac1899722cc66a2a305669f759fc598b3334e54c9e63d8b31fd8214a3f9c6b314259a8e2849971b342ccf679aed3e87))))))
(br 107
(br 93 (br 91 (k 8 13 0x46912ad20c3aa1a5a9394a5ca0eed793d155b4a1a462f36a6c76aaa3da2a898fb3ad3344f2a2d5150e48dac9373ed13b6a8436a1a48d3b72a4c5787f4bcaf11844889564d281a08f6278b6a249b21d411ec99a7e8da04c623681868278f6795a4291a52972a94a08d49a499a956da4af20da69ac84d9a4410d2a5564099c8c1ada612d6524a4611d5591151ed6a69148908dc451352aad5120f70710422a2496ab4b295) (k 8 18 0x4650235a0c9aabe8c8cc498aa3591d232ac75892acb0320d339a88139495a18db24cfe49448ad63224c6f27eb78fe812b7033947293d368f25e81a36579133ad6f40c57a074346cfe23e5798c932428dd0d032cc7f9a894b94953b448af6759671540c95a1b1b46896d1d2947c5ace6327b126438899d6a7cfd8714ae54b45c873591125ce24668ea92ded1b3f88a87f1e4aa47a85a912652b353bb68b924a9da4446e76295436d4683790e792db294d9258cab43ba3250d3546526569254553626b810b5591f52ac1)) (br 92 (k 6 12 0xeb1fc7340c1747b1f4fe8facc9323c49c7e49a069f075154b326aac2ad031de8e1fc7724555495da4849f0fe778aabc998da21b333a88a2bd339a9358fa4acd) (br 102 (k 7 16 0x1fc9a96aeb49d1b0a52d53575a062cd3f8d89f40c9357d1c51e4e75a3681e34598eb46d2794e0c24d19529ca92a53791ca9aa36928eb3ccaf24caba3dbc41dd681a36578eb49d1b94d9441dd68d8935793f49d1b94d6caea5a869434ad079a91b1fc9f24d0344cab7290323cf324cb32454a2dc9b0ff3f132311551b5accc6d966558ce2d5357595f1f) (k 8 18 0x11b095264fe998e68d88f234990d69557b6c50cf327ebdc8d5e2248f49e662bc731b4818d8f29b24c58cb1c857b4b43496a1c9131546d5e24cf23691b3fbec3d8b61ecc64d9b61ed3e2548ab6d5e26c7b46cda46ce6294f224c49a54db3fbac23eaf4cd1b1e5b649b94b31155b88f93936102948f244a7c8726c8f24c8da8e99a3e8a9544d966569264a8b42d4ad448ea4a9072a2547da06a711ab327692a6c92a2ba93e8892f23696a9995591165a9665690aa92b532926a991296a50d44b32c89696a4b26924a2aa96a250dc4b52cc9a94965241c0826e7e7f2bf3311a4dbad0313395c9c4caca96aeb19acb0491))))
(br 96 (k 8 14 0x7d3342aab266a4eaf2ac669665ed6955ccd7d8b724a4abed194ce26bb4ec2ecab48e9e89a770740c1a6264784ba8686a6cab2ce4e1cb3347d9a3e9132263bc7c5bbec2dcb6c6aae44cfe8ca3c79a5672a2a9b57b6ca7a5e4789b2dcacd5cabdec29cd22a9b533938fa4b53322c23c5f47eae2da6697236c6a66a766897266b789b8c38e324696e93a5a15e652355927283a1ab749d19b294d2a816499ac882c08fb5d15dacd950d4a92711e4e92a59adc4f9c64aa6eaa32ac0ab2b749caea9b195a91f4351912b2cd4e36d03579f426d3e3aa0e2cc7d5da8e95b34aaa3ec4b3294e066aeb) (br 102 (br 113 (k 7 16 0x14e59872a9cabb7976439bc2651919d4e5f0eb22c9153976a790e27d7d2f47c538a72ce4ead3cc8fa32469194da4e11675155251225db95564d56624b270c672cd4a3c648d53a3c15697ab9d6232a78192f1d64d91a8ca3d77070a1434b33d8929551e4c848d1e79aecb32ad363ac9740c91103758da2766735194a5496329f) (k 8 19 0x136b72bc4d85291f72ab54f2528f91f4345f49e66770b6cde66ada6cb95b84991647972b74ac99a6d274f847adc9b4ad5e1f75f50cad5585ba4f255d422d6ea559bcca70b6a3c6321c8d172b717699a6c57d369f136af2ade653c1c3cc9f4cd195dc0c408da1ec8f4f88688ca94b589cccfb51c52a9ea4a325aa6b295b8a3c34fb5395f49d192725da8f3526a5511941d1e9394e4dad5560fba3a52b729c3293656a1aa49f68fd957511f4f8ce48976a3a573559bac4ba56599e65688f1dd6e575492569ccd44b55d89a56e52d49594e23cb329e7eaba27259495d50d49434b54d49bb94a71cb2b9988b394ad2ec3969e3ba3295abc2b5d657a9e3edb)) (k 6 11 0x7f2349abac898ee5b53511b430a7d7d43899d67f12a92c651e253134651f1dde6af24a5a88fd3c90c4d5e12a5ac4d49435d6b7)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x10001014000000040000000000000000000, 0x401d640b480410000000000000000000000) :=
(br 105
(k 8 18 0x25b2145d0d04fbeca78f85253e95a1a5cbed1b97a4e13ea3b8e2e0f7172dd2f49dd68192b2453983cd459a06224110d53e45d07419225c54940cb0c5c21d3e48cd4334794f9230d329274d49ca523366a96c5c57c0c5d9730d3ad945c8518f29ea7c83206bb2289ea7cbb2442a0f29f206bb2444a4a445d766088b5b9a4990834f84fadd0279116b93a84f8ee458b7168b720cbb40a2444865594e4458ee408870753e692e4ab551558ba060f29f5561a43481baa1429c99599121129f2656e2bca72dd764acbb2cd72a5)
(br 101
(br 135 (k 6 12 0x14920481d54aad748c96349c7da0e66ca51947d3f3512f9a879aacac51a2c1c93923e83ca66a3285ba9a46a25354e58b210f2348ea919553d9265baca126a19d6b728caf3066a95) (k 8 17 0x4ad19a3aa271a670342c4ad29464ad4f8f62058691bac4fa4229e6a1662cd4e56a7dd68da262cd2149d0d46e16212bb2adc71f0914849093e0640d2b3ace34f8fb424ab4a89f434e38fa4eaf0bb8691f4f89aa5f2122cb3435472424cc939ac7df625535554ad4bdd6b70519190d499d48429f20c609d45594657a452b13f5453e90a07399a9395253d4a481a1a7509e908ee8685b245024588b89845a25394a4d684956aa40c5267a651b12653e45cd448a6aaa8eb0db2895922816644a5394653e81cd427d1295922aca732129a99a6a34c358a0e64baacaf2dc19547245f6539168918a86c644bd238182d5747595c24435215b9e52b07))
(br 97
(br 90 (k 7 13 0x21d218795e5ba7c62a53172cc4dcfb4cd2b87a7a13e4bcf41f53f338395f0308a16aeabea9a9aaca426a240d130ce9aa872f17321123232872b9e889a7b2b27aaacbc8ca7b230d321858368ca38ae4694258aef252998ef2de7a6542d595754d5559785ccf50b4a546eb) (br 98 (k 7 14 0x27cb317717166af1272cd5e484cd465138bc0c4bccd81a2e908da409170f21f0b090c3d3e4085ca73354849a92e6d206070710f41c852dc8f4f8b749d0f41cab408ab45966e326a36902508438b6a32acb72848514643abd121c4a19c8a3485571469f554389433907f484cf2b08a868f4499163d91e53aecaac3d7213c9f0b635aec43a2638a44536970f3492d1b49ed2612ef) (br 66 (k 7 13 0x27c8113e66d24979464f8692e47925285a7e424862e17244c8516818a4b8c8b2430bb883599c4b2849f1c487a6c43dde8b95984a42ad40d5485aa2718448e247a7c83b2c344088b2050d7189f20ca6c3e1775) (br 50 (k 6 13 0x8b2d4f4b0b82b89719e9b49ed2485a6641866a9caf48c341164fa1dc6ad8e3a88a8d2cf21f74b94a6638d3397881a5e9faa2ef41cb79ecd49ea5a21d511c681cbd3d9a8e354453c2e1b75) (br 42 (k 7 13 0x34913210d244874348fa449150d2420ea1a0d3215741d4342a0d6891f48a27b21bea7c89a422de7a43a2c89a4243a04349728c848bbc48a7c6d22cd64a67a5bcbb113511de4f9172916f3d438b95a4b4a25294cd3d9090327c8166cd4a6afa5245448143a42894e4b94645ccf66b75) (k 8 15 0xe29099b3907240813190e2508818c859a85190b672791c699a7a990711f44d1086d21c724cae44bce34862e93a6e8d8e350d2122e1e2bcaabae0e11e339462d95e9f434b37d857aec869423f92e59ccd3d818e31e424f4b71aa294a1c1e93e40d76a317671cbc9ca5321252a4a333d779148ca524c8875c92f28cbb48529265492e42247d28c8f4f8a32846f958a128c3118481169449428cadd761a4cfa91423d084349425c932368c339228541e45c8b66d1c919d886d0493227b0313d338421e86313d76ef069448993e88f26529224f29f27a66acc8a25))))))
(br 102 (k 7 14 0x794250f2bc0e4511c4918c81c61ebb29cc122e9394eb314eaf348a5316121c44fabc38aecf22b532e321ab705bacc2ce6a114a1b2aec90a5b8917650ca4d22944fcd44d50318cb35d90a690bb2ae6a598ca428e63227d0f14a3aaec5baccf22b532eb) (br 117 (k 6 11 0x2dc5b976559674b25aaad64538aaaacbb4396e83cf427d175b9572f10daa90a598ca2dd6b132522dcea2dd292cd2b5aa8c4496695) (k 8 20 0x146b54d49507b255f64994642440ca4695984ba7caf55b140d651a7d66b91e428eaab28a39a86b13e1ae1e579c4a311719c8f1ecd62050d8983da242089e878e48f908448eefb1bcb5424a751bbd8a0ea87a6a5944991ab91f689a24694258a3cbbcaf45c8781aec21a45a2eab93e894e48b9a58a848f21d49f43ca3a5e3ecb325e59a8d3e28e1e91b141f645a2e894e4694258a3caedde83adc43cef44a728482130322ca34fc1c4fa5d27112848d2ef558ef23c40c8b439464a932a710e4a9463391a9b24c9714eab6095a13e868d24abed1925b095783092251a128c8d2c5598978f63ed0945d3ec52b56e1dea325cb72cc27d2e20e9f49cef5196e3ed5ec55c897a1e51d55654d4879464392f44d0f4862e25c8743c90a6b173e90f458b7304a37d844a7234add0f99a12c55d8f2e3))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_1 : ClosedState 0 238 (0x10001014000000000100000000000000000, 0x401d640b480410040000000000000000000) :=
(br 98
(br 72 (k 7 13 0x850f48b1b42d09f1ecc39089330e7a30e5e13e7530c8f518551d50e1f684a2e9f4aabc4bd754f436c84859f68f9df134f90946d461eca36189f2bd0ebb077619ae116e312eef35d3e1c4d75d875255464dafc07a3aa8c6724a45a3e929687dd55255352d909754b66a1ec714d52aa5) (br 50 (k 6 12 0x6725c32ce330cbf3bd2eb73049b0c34f9264dae413d264691e4d8e327e6b182874f98eaf10963916a5) (br 149 (k 8 18 0x214d7266a78951b4714b61292aaca10e2a512642936b904ab5d3e87a16839f6212d72e5de3bd27212c7719960fe4a4eea5bbc52dde8707777d4d2f43d0707a11cda4690a9f61897aad0b1d445a1242a7c45a129314b77a3687a1683b0d7ea31033da5e8591731d0f42c90a5e87c0cfb1b53e469262fc8731cd7559424d830d0b3bbbd0d4bc7f21c9f43c77a3699a1e859aebf31c9ea4a96c254642d1f43cd765aec11377a067da7d765c92a1253ec82259729f17e9321d4642d332ed0332ce33ed56c11464f9264351a5292a27a71bec7d97f4d4354f1df2512632d3ec345caa4d8c35f5174950dde93d061da5174666a45e9230d17b690930e7a92ef49fc347a2944fa342e8c24694a2508a468eac12922cadaaa8f50dc689092a5d1214f9d57d5b42fe934d4350a17ea5a43894f5094665aaf) (br 61 (k 7 17 0x2067d99631d0755042916e32ad0342d8e2fcc758d463eccb57a7c03fc6d6f7792ab1a064fbec8b0ef21516c3425461168ba3f211f645a133d4bcbf5798ed713e4587745d3777855bbd863bd3345d236391348d176b9961099bbbc61b5cc745e0632e16bb) (br 171 (k 7 14 0x4cd0921a4a93e3e8bb2fc853062e84b8d0742c8bb0c35d072bc5dadce3868b741c5b94b17305024d52afb09f6b95628d870312e24c9f42d463ed17578bf21ea36185b98247c4ca696e47c84609747d9494a64a58d2d61a8cbf5dbbc24c6f9d8d74d90355933495175da16c7) (br 182 (k 8 15 0x426268da1e8bb5d0b1465094a8b95e5591743d761bcab63c0c81894cf642a6a5a9ab2c1fc8b40d4b28caf4f89627c69234c35d9355361ee30959ea1a5a66aaa90d4d45912a2c9844a4853d59555c68849147d968a51148594a22b1c1c48a3ea7c4f946951e890aa284a373d252d8a92b4cd422a6b2d3694f234c6a5b331f496c25825345d4b5654283425c855d4c12bd2d378972157546caf4b5864d57546d2d3e92d8b9854b555848e481a468588599d1b4b66640cef3e830ccd2d215161de81cf52d84890a965fa0677aec96a96c72be2e4f) (br 39 (k 8 16 0x63921929163e9239991b8ba12e315e5591743caf5dc0c96a6a4d5494864a99b2c81a2ed72c29e849aed0f48e4a8bbbc35ccb38d4643d1f15649bbd175d846c856928d5efb18e2bcbf31caba3857bbcbf22e91a9699b1d0342c8b9de57beccb5d8af2fcc742cfb32d06206a3254a12961e12f90a1e81bec7d1f68b24733425176be0c35d3e35e5e5b8e34ce2e1f63ee8ebba5e9f13e978ae46c5c89a8671adf361c665a7c872dc99a27173189f2dc5745c8d498ef266d72dc4fd7d561ae8ccf5294b54d918ef41cbf4cccb31e1645c43d175b94a43927652ac3ed0331ce33b8878fe4badc8f156a350996124c75790b2f14257a1e6927aa68bb2acaf92a3463a0e87c2f07c5) (k 7 17 0x2429a88a43cb22146936bbc518d237936578ea55c0d0d22e84b1c20d564d9428107f25c6f2bd1747df68988b30cbf28c9587a168389545d0d719961bc75204a52ae0638d0f40d0742d8e2311636842b5d2a85a0e2edc66590f41d0b638d754e0608aef1b484b1c50a04720d))))))))
(br 82
(br 99 (k 8 17 0x8797e558852647b53ccc5093789a4e91a2e44d2b27cab839de44dae87ca41ad43435d687a06778ef595034ccf635d4613f1350c7b25e3dbbd0f5baec978872b8f622c7b8783a95c454bc7b9591a0fc9328c8b2bc35de56715f0d2848f11986875b8a92854f90d1d44ce5e4fadc5d06b97aea7b212a322d7625e43d25855c43da5b0d25522e310f27c75635024ec2dcbcbf21d21a4a5238d132ec452924a9029f624879c67b2a2a7a7689cbeaa546da43cd710f4924ad2a0495b295108a9793e8569499a2e252a255869531d72127d675952f0944794999917a52a69ddd66b1f1764a90d47ca10ea7b0f28523d4e5d5655352d8494725b2b2ed0f999330b) (k 8 19 0x3ca9d16434899469f4856ed31f691a3e3ed47699d671abc9116e2bc931ec89a42b74fa064581ed032bc939094689bbc257172465e45cb93d91a772264395d9094619c51d283228eea4bc451ec7a2aa04484f61ed6522a2daebb1762aa1a1ec49174ad8b884a8d3e4a90a21ae31497187e954895e838bb42d6729290a6a2292a40d0c5dc3407729c933daecc22e8924c8ce398a33c8fe429f5de2ec8127dae14f210fe5dc5c28cb65a50d42a7da6bf))
(br 80
(k 8 17 0x1768143461976ad1f4b711328c3ca2651ca4a74f533619173bd0d5b8452345b9558e15e95a7c36a2687b1d972521a32c251764a3edd447ccb19669aecab368ef56d944b40babb28ed2949b48a1e42ec9321ed294974aa4a4186a3228aabb3ecd4434a36988ba1ab711377a2ed75d8bb28d5a5789f42c9325ca3077a66bb278efab8eb69adcaf29d8e132c70790f58e3191422dc46388b4907963ae2a496428c8a318b32b4d45b946569b4154d363a565194e56a045795b03659d430d4644ca35584bc8b6193e3c946e34a51f5795a2bcad699ae2269f3bc4ca5255a3ec735d6e85)
(br 86 (br 74 (k 6 13 0x25ca327cef2569094347d215b5652431d71a0e4758550ddebf06d94a668f97ed713d95a0690995486da2d2a4a532b40c45c86aa32b514846d8e853a1703b2b2cb7) (k 8 16 0x85a3a2ea4c7b242ab2dc24c878f9c71727a71a17030c12c8c334c971c6af3048a2bca29f02e88a61c851634ca7129aa9f72b069c7ca722a9a468db214f8bb102e347ca4ca62e01ea8d8655ca497a2644d82e347c23d86bb2dcbf77834d5e519865c97e1b54945c8d60a7c4a5828f84a5f6a191ec3235765b97eef12c9427b5daa85792e9ea7d1740c4f9df25071a2caf3bd7e6b8d35cc84aa1831740d213bc4a369d4ab9a6538c12fe2e1c6c344cbb2dcbf778414f4a48948b9de6d3ad9427c94a3259959252e32d8b8bf165de81895a2e77afc6b20677a8c95a0635d36922dcd730c6b0d74b28cda5342bd86452dcd72e422c6f45cd7aaa5a754964285)) (br 72 (k 0 0 0x0) (br 76 (k 8 15 0x956b6cabac347522e5396b1b5175b63e99cd438ea29ad541d5c6b6a675d13342d342a3711c78514eef45d0d92aba38d1f0fb25aa9656140c84a3091a2edd465555259e885071c350b755769b790652149553a7a169d2aeb355355d71895858bacd58d2163f192168fa7a1d525115ad408d6d956d36875ae8d28db3d5752a0ef92d954d57555256e2b4c249e8ca31c9f45e4a15181a2e856958daa92536863c2d3347d2d49555063c2eea758686d24a9e91555ae88f85a2e8fa490c727eea2514f2d0ea1289b5d0a3719b66ab9) (br 74 (k 6 10 0x27c8a0b293168253a90aa7234206163d8bf4993ea321253a2e59475475264688326c9328d034fabc2c8ca4745a4091b252eb1790e38c8ab7) (br 70 (k 6 13 0x30429c9325c9b638da14e7da3d3e2baeb32cd331c8123e5dbbcae937171755c692a6abb0d60c9415f255c94e652baa48da23b0d13e7520582494a325c92abc4fae4a7228af29ccb65) (br 96 (k 8 17 0x6910e04aaa98d0b1ae5f9ed4626aa34092e4513e499461691318e9a976999c685a8c4fae447adc8a4d9b410ea74097215122afa8ea6a9f24cda57954229365d10e18e8718e95c2d463d9720f6a331c8f5b9352fc87206a3498b70a340a9d2e25c28dde8b98e8702c96d7945a4d5e35c779af57216999eca70aa29d0bae8aede5192c8da28d024953db88a755d254ae934f1792c8db9d17157529206aa5563abada424c8728dd647d0f659de6b8eb6993381cd53e75045da6bf2cb0b4f8fb34d0b38d722e4e34d871a3c8b4f49f26d295784fafc11475778d734d3e40a1c4d4ea4352d1d535229e54e651561564f978ba434bc8ba593c91929a928ea2ed244fa4a495171c8bb0d13e579157e2529f434931b4b923286a3a2e8daab26694a6e2685) (k 7 12 0x1a6319162ec944d092aed3342cb711e5b9ae9f229b45d9a64b8ce2e96e2ac95a7cda5514e4d84797ec734c1ea8c45abc9b498eb38ca321622cf61beae47e5623d4ec735d3e75081b1dc638d2e85897499a638d3d42d361f6e35787b21cb75399447d6e11f4cf0632b1c630d23287a26a2d2635d5685))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_2 : ClosedState 0 238 (0x10010001014000000000000000000000000000, 0x401d640b480410040100000000000000000) :=
(br 90
(k 8 16 0x9dcac2769f49c4cb1abab293f9e93f575653a88b1435149eab0b126c309f639565195e879135b8b743d9a2cd8609560946b343caf2dc27d2ac713e5bafd4e31ca7334bf3a88fb1d3517e539472b14b55d33b1a7e84c5cb35d8aa976c72ce16eb04f93644d42c328c4a9028daad8a2272108f898f6c72cc52943175d8bb254b32ad4ed709aa549f4fd1729a9ec858a45cb728c909214f51345b5d76599d628c931a41dd2b5d927172163f89fd754d48535427321c4ad214a3958ca9f2cd8622ed72acb72ccc35e582fb)
(br 86 (k 7 13 0x69c2c2a8fb2ece3929554294b2b2ca36b0a07a66a9455ae95d2ba59182aea0549aa90f44d4b92c5c44e4aaa8aa5285d9b45514685195865b842a043510a329657e10b796a519524328aaaa8a582ef04a368256099a1b4cd3286aaa850b354ab30b70c33895485aa94b210611546d3345257482334a2408ae8a5196083084a1eb2d3d2babf334b23046d214cdb28cb2ccb72fc59216aa95) (br 96 (k 8 14 0x368a32bc9f2286a28c6d3a82549c945519466b149e9ad6157d4f64aaa9a55758d07aaab1aae9a46282432864928ca628a69214d3c93f9ec9428ceb353163206d236caa4a7a66c942699a3281d194ef1473d5264a7504d3a8fb550191d4399eaaaa6b16f2810410cdbca04722a32536a921b4beb4ac2a9a52c7d696ab493485554e3aa564fa04af104f2850d742c9b29c6ba1ea9aca85a4c519ec43cda32adc9a9353688a32a7c87acaa98ba97a166109f35c3dae99a811485751b6567b795b49ed94215a5576f3554d4d2aba27c839ec64f295) (br 98 (k 8 19 0x45c5532b216653510e519bd4f66a4b451a7a66cd45b8b43d9464527a5d1565bc24da155091b4eaa11f40e4754b64250a14a486d66521214e28ca343684f9543d1b4e2668559161cc7f22d423ece3579543d216aa2ccab3366a8ca543e8aa1e92d428da9a86d0f4854a9446391618f21aaa129681cacb995564a09e550aa2ee65351de6393e31d6e558ba6d1de638ba851963690a75508fa598509b442d5422954cd19b354a8a131c92aecb321492a2ecd468ca590554f70aa483d0953d9a8da614c711663d246d4286d2fa14e8babc8baa8da5511729d8e854a8852546d468fa30c5095659b8d0b668a48bb2f44ccd2347d5d9a43ed4a5d92d25b1321c5d0922790ea52aa3fa54aa1a44b7523aa84da3bc3bd564da1e8585fa7ca126dc6c742825a4924a29d48ab2ccb23ab8c5b97e8798671c1d9a81) (br 82 (br 102 (k 5 7 0x102508952ccf2eb42c5994247881234955190ae30bb40a42d3) (br 95 (k 7 14 0x34d3f1ea5a4d409204aea54c257425288a485045da6a7aa35527f251c68da335d4b5024942415e699d525556ba4cd5d4265a30ab6d754d4d44ac244a0ca324b46b9c685d74aea5b212490a710b75387b2162e9285b9475d615212427d19495bc8c292b794d45231ad290a96a04aa90a96c8535257221a75510e4b86b4f90a45075994e4aac84aacd495388b72144092a428f44a9d63279) (k 8 14 0x13e718e342d665595ed309b4f95e5389f4848b5b88cd754928c8bc4c9993f77cbc5bb12228f697c85aebb03a12142a9cb3208ae87a30a045d0c295148b71144d24a8117443d251150a4950826d2d5d93571927174ccaec94e20a45d234710c8229029a916a11769b254519763387b2dc2f3f92a6bacc12dc8905793d8534bd2142a9cf2215a91364292a3d8c8a1154610e0adc7b28cf28103a4093967579acd742a87a272a8b83555e6bab2a5612c7))) (br 74 (k 6 13 0x719463ac8328d3b5ba160de99a4d561565528c8553a6ac70859b58eb316e5784fabc57d55352dcab2a87acb0a74fa56848e342c3d902455f475ae84fcf53943eca45d0f14e71c1e6acd) (k 8 19 0x12b4f8a726cab3ac579e4816396623ce334d078bc94ae9d42acaf92a14575916a549a583db8d07669469e84bc65c4ccd28e5628ccd3b913334cb35e9e335369eaec2c946c6845154fa3c84f8fb0747d1743d3566a9c5754d8995d9e94666a4e4a1462c6bb29d795765e4267b25c285190f29e9eaec4f57645929b42e689a7abb928d41b48a12a36ca102554d4155355d95651966659f6aa2ec5552d4962e9aa56d328ca72bc26ca64ee123787914f37d5c394ad7638d5e23ca353b1c226928e35d63a929a9359593528c9aadc4a2dc7a14ec76352d28c3d2dd02cb3a81bc9f539565bb1c11a55b1c9f53840a93554b5c6c325a8b8a792b350aa1)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_3 : ClosedState 0 238 (0x12001014000000000000000000000000000, 0x100401d640b480410040100000000000000000) :=
(br 135 (k 7 16 0x18506290921c2934611273ed2bc2d444671aa8e94544615270a90e5430aa2a50bf48692bc94b5ca32c505ca932ba89499792b938accae9a25e65d8cbccfca4af2b4b16435525e93a42233374852349d51a6dd45d4cd6292b486ab6d25e9387946d3349e9b650cd2ec4ab2cc32d65616a5d9872b46d23779f68cd7424ee3639f62ab375452317f3b778e381a431d) (br 95 (k 8 16 0x31c4b51d639dec121a4ad1d0ea9f60a143a9669113e3e8eb4748738d3da793209a3aaa31d4ac8342ae48eab44f8a3524bb3bcea09f4c9d59a488639de86a92755c8968caef2cd5a5248eb1cef2b29123a41ae4ad42d943a926538c15756d2433da39226853d5b50d959330b284d44ef4863a4651d4249956a548488e906852b4a79d5724883bd793aa1ab95a5094c92b552321793ca32852e4759ecad53886aba96a327512a59a0c40a44ad1df2b4c852e5e9fa428da56ef256e3a788693e3e966d312d484b95268e56976eb9989f9de95d554d1032d84a944f656aa84f4958ea5697cfc2e63b5157497a274b4848e9771b7793f28d862eca728693a6689b1c9523e93acc60c911965ea6a3aef75ad446dde9994f30c8dbbcb249d334b4d23bd3f4b53d84a32267594f51930e0ec5) (br 119 (k 8 16 0x46aca4aa9c1d4914ad4ea50955188541a565593ec12b44254a2ca3a12346e7aa8a5582b30ad598ea09948cf4755452125e90d545267b2b534103bca64699ea3290c758eb5256264b514e5ac743d25a8eaaa592aa5296b2b63ae429d4a5c96a60aec5e4b92b595544613050aba91947451cdeca2cc911222eab4ca2aa8c93b5467b2f0c29ecac95a7a48c8c2a2b8b233d46502cc93d36c75215ab0c5dc5f30ed64ae9e2429facb0d2474d29ab2e644fd6586a6e91a9b7946cb22435513f9593f4d0a746cf5724f4d23ed891a4c39685996a4a92f46cb5a4b0b3d10a1888a52cb612c5) (br 131 (k 7 13 0x12655baccb1725299a5a98a65c84950c1659d669aab0d15531596295a72b16a2d4a128d8a52493d35215444a9495acf49ea9a90b14aea7b8d4f8a4a4e90aba9f3a8952945ab141c886499c62d58a9f27aba93d546caae9d6c62956d2d54916b4d4f49eb165614aa7264c3132b5316aac7) (br 99 (br 143 (k 6 11 0x242e30c19ea4e4f519658c12e4a569a9c4752ba8ab28c8959ea64a49634ad67525754fd519e975594655563b091499ea3ab5) (k 8 17 0x26f2d14a5accd2114a4a96b2b0d39b9976721a8ca4638ccb4665a5fd23a19234766e8f25a9592d9b92d4cc69cac30e5aa8a965a8d399cdefe4b5332268ca3a86aa2a4cdf1e465134ad3317f28dc665a67372669be3ece9f0d3359c63b8fe478bb659090cac32d66f6f2564248b2d5339d92b32d0ec58e3b18e37584f9a7339bd7ca192b48d559b88f26e90a9cb3698c351dc675d5c5a8d338ceb32e8e14aa72acc32d522425673ac53956cb27a62a1b1308cd8d8b5398662b8d3e4dccb3ad76149a8a425ad54c5292aeaa33d436572f29ab3aaa4fa9227e6e8e9094ccb51967f25a8edbc9f95c9c4dd21539665453d958a713e55a542933d49d0d4ad4ea10955395646b044ad2a3a9835d12d62961526cb3312a19aa73aa659626d55584849733d5251923aa4a1a8c976b3176aad0dd73f)) (k 6 12 0xb347418562b2cee699d6316c218ac3a792d71c3462890d559630dc64fda72b0c115a559827f0a759a4286a5cbb46d9621a95a42a73ed09698599a64a92f3d5550d485d62e5c71f))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5_4 : ClosedState 0 238 (0x10001014000000000000000000000000000, 0x100421d640b480410040100000000000000000) :=
(br 98
(br 172
(br 134 (k 7 14 0x2eab2a4448e544528438d0349eeadeb1a21436a345d59d1b56d46b2a91908d6acaa1204b2a465a1144ad42295e6a22345d214551b142c852ba696430d42468a32bcb731d0ab91865b9765f98e6ba3e8b8c37197319) (br 150 (k 6 13 0x1d54242922246ca33291304712848559445d6964286ca228ea1d445b89b4214eaa6aca3bf5a5c632810a69f57240922b694b21) (k 8 15 0x8fa769bd2c95c2495a6e8f8c371c9c81cfc428550948508566cc3caa44b20f425154b50fa710e22aa9463a1573210d2ad4a51f48a2d4a507252a46421652b3911a176911d4c12e4b518e81a84da0b93699a8d16431c639ae91c0f0aa1228cd4cd1940d0224438cfb2a8b33690355d3fc29642fcb22442a8da1549659d68a48496b394652a2669fa7227ea127e952472a4e53fc2aaa591423291ab927f19b89632ae97c2481ccc8f9f73fa4cf44f6067d9debaa4240cef5243bd8635cef539f6a7cac3ee5681a93330e33ecd73bd1a3bd87230e2b6a922042d489853ed6d524ef46c84b22444890a244fa4fcc1999644ecb72ca47ad0909668e4996f771c851d23c29644909dcac77983232cdc424882148915dc73219c975154c12d463a157240d0738c81d26334d)))
(br 140
(k 7 13 0x11343c8b8c74ad1789a3646e1ed702467f3d5a5615954d18210fa5dd503354360ecb0a38395e8b9654ce1e29c9ead53345d8e22ec7598a345caf43d7609553a7cab20e87902c3658812d45d2ea4fa7aa325b136bc0c2073d585394d52d9990dbc8fa43c96cac93d25352ce4a20f0d2cd356184a97252cd50d272a3cb62ee3)
(br 132
(k 8 15 0x29493850e263e95a54adaca591de879ae8199645d479b9f638cd759d4b2fe3e22e879aebf52e574912b40d0a3e92a1d4956b58550d446ba566096a48881cbc1c5914e551779395467f1f139245de81c6cb0aaac0a732b4a863c7cfb256d725f0325e958d228d224ad825abbe92304712a6afa5e81a3654656952066ba567d9c68fa36a12928da5e4bd86d0861cbef291c2cf4286f2c08e3b08ef24448b1cb3b2863a86a2164451676511a42d4561b886d1664fd7177d973213d7da864f656ef0bf489823a8ef4294ae3a4c94228fb3bd85b28ea3684e571616cad6964186ef40d17b29b50a3e9221c4615c54b2d)
(br 180
(k 8 17 0x40d1f3bce3242fb1462bcc166a5f3526b6508d24642baace3bcd75f99b4d1ae779f62344a5952f4d6dea197f0d1c5304a1a48a524642b292a2aaa4a4441284c10ea528cd524a54885d509266a5d4bf674cd266a3c85355c69b3930a4ad032772f49e921f6cd19a32a44255d46d1d44894e811f45d42d48862128da953044bd1b2ddde639ae3d9823ee0e30606b59a91a40d1b35cef3ec6690329d8e4098229caf2fc6148cd4244a14af2b61869354ad6f595331ae83afc839f6cd2e286c4e9a69)
(br 92
(br 113 (k 6 14 0xa48ba551d4519b44d8694bd5e5596e61a1411661bbd56598459c47b25677a0ea34f9f4a492fb08639823da0e8b2426f20f3330e7a0d68b4ccc3b693db299969549304492169a8d0310966aa5) (br 119 (k 8 22 0x5350d65459d46978839f4a590cd44852f95d5451a5658696085554e236b0c8d908aacb65e436274729ab0a5a86a6bb53129ca9eb08531952b41c7516aa12946d9a8652ab4f4ad6196a1bab09da37751b66ac4955235895f672b09392429cd1e9a86e8427cc35189f30c8d9090d4b65e43a279709dc852746e9ab68c396a1b8d149908b51d5554ac97d1c6d9aa1a4d43eb13555865a1779943c6191b47a6e0c3bac2a791ba69475350786de427c8d30e4230c5d9ec95a7d464390d89dbc2365a8db355b54d4b4fa4bd6d44d2d1d54229d4a21a5d42d4430e5e46d4646d0e1950789d9495a271f12608abca2ca730d1b3d) (k 7 17 0x95c4c1f43ea8c852d60e5da2e4d61e23483c5cb563c0c4358691892a72bea9a9eaab2b2aa36a7b2124a9996ac72570d89a3630e2e878a527caaa6696a1b2125683c4c9192646cf606d71218b90e8794e518a313f214bc32c4dae579665b853c0c5aa4287a0e5196e9f2cd86fb)))
(br 188
(k 7 14 0x5c42467638ec693dd448e344be06235df3d17e35cc72fc46982ef9edb438e4e97aea9ed947d0fb3b9de4ed27718e35fd5443cc732ee6244c1718a19ec946697e9e92349eeb4d0bac9e923ed4f2fd2a244a5716420a9c84ea2a8da911c4a13049994e7d92223638bbd0713ed74691b509667a13d81966235de592763bd038da664f647495c69b39)
(br 196
(k 6 15 0x13b5dc25e8ba34812489514dd59d2eb955f45451f77a1e6592b26df648455d8d5152dc64fcd3255b497adb6525e4beead2aa3551711f48a15195aea8fa5f491225aab6b2a56ab39)
(br 204
(k 8 17 0xb7ab699b1b4d5448fa4f7529b6d2364fe4e8fd9433522508e33ecb735cbf4acd4958c121e99a8dc6659ae38d2b7dc942869ab8aea0e316a39a6e158d5f4e2537825d76ad48cd534a12667198250895334a19a88a59a49a53357515e1c92a5094b3511a19b68ba9654db2836a847d0ea852965b395841f4b22848a1c6cd52d759a845214611f65a49d1f4945f56577ada818ba86d2c284ab719f6cd1de879c6bf08f9aa569269)
(br 52
(br 212 (k 7 13 0x8d1f4b693dbeaca95095174522dd6a42824be8742673d1f52a468c4b69152d15353efa6d0cd21cbf2547db688fdd70abe848c7ecaaacd47199663a064f5ae43c86bed0e40d664cd3b4bc45236aba7e40e673d19a9ec948facb55d291b45d0f25eaba1e8dbbc97c0f1a47d5b2fabacd49ad948188d77cf67349) (k 8 15 0x29a551947530412a148d1f44bccd508fa450b5336cace93d596fa23f3d596eab6a54c2a5ab286c52db2e17826d155b2a9ab68a1be95559575d0cd4998c12d4919eb3a9aa5a19abab3adacd56544d2d5b481cf54371236b1a4e63a6645d3352d1b718e38793d11f9fa3687dd5f65d486b348dcf54b4be064f49fa36bf4bdde5958517f4d2c69dcf471a1e55d0f7d93d81dd7925b555594b1adb3d29663a4e879654f60671adb75de88d9868bb8c71c3c9397663af6b794bb1aae87a36ef19a9ea5e8bc0f1a2fccd0c77170a5ab4ac6cf419a91284451f77a3bce3cecd45d73bd15544a96a228fac6f067349))
(br 212 (br 156 (k 7 14 0x165296aa1d1143111a598e26d0da2e8ea246a753d334a838e1419cc349469221f493a2e95246aa5905dd4f54cc330a34b5bab1a12252dd59d0ea2294b8daa830c71469233db6c845d4cd528b2a3f752d4cd488712445d5084add4175426d19475156610e27d0da66a44b3350ea488fa4294b2d) (k 8 15 0x1831de8fcf4cd2fc669659ee949e97e66f448d9f6879ae52d277794b59d2f1df3d1aebfa8e3c2056a635422d582e893d55525d29144f4d61865bbbc9f434c751855b8cfb66d8c5197eb3091296aac2ada5d61a1de8d9ec842e822b04409852a328953a8da3e8a73ec7d0c3779f6719472524b655b430c350a1b51711438cc325097a8c6730cf51a095b1927d290e49d3f32d67750fbbd2ca46e3492b1ac2aaacac852266d8524d170aa1287a45509644094a5d5a519b632cc3ac852213d40974915085f89f66a5e81608174da3aa84811947d2ca9a9211682a40a445552a328da3eb04b229)) (br 44 (br 220 (k 6 10 0x17d545b51876d06d469cd5b57d388c7508d8a343948cf422cb424527ca84a92250dd66a25690a3eef32c95bec46b8e4a31cd725f030ce369223a902ef2de7b49) (br 164 (k 8 18 0x3ef1b5529b755f56d5949798e9f9ae4dd3f4be067788b3d0812447dbacd4305c6958ef9ec94d6b0a43d03ce90d5556dd289edd77a22f3355d0f52f1a2fb3531ae0cf6737118daaa4a9ea6a4f5554d6da31b3d555354947d6f6fa67492b0aa6ada2367b8db8f64b2975be87b1682a468552dc854092b4f4baa7bbd50f4449ecaaab0a07a952144290d45d1a4a98471c9492a3e7dba9954947d2cda5ea8bf24e999eca7de8c29c65fa143d174454f4651d46d1f40ce619ea3492a871a0cb30dd5853346d125bab0a868bfaaa149590e444bdf68da1e2549f31d0d6b90d4f60621a851c6a7a85de5c5554353513db8c97b351) (k 7 16 0x27b4d14d08d458fa2cd868b9c70a36e85d114dc2a7a44d554f6eab6c844aaaaecadb3509525f034fc53b1d177670a30b3d3686d2dacd5d66aa107dd370a9eaca2547d4d6ea0fba6e15214d763c11759a9336155b4d6dab294dce8856765a1463da454f0f65ba867b7106d5090a3e9826856d5952a33aa15547d9aba351))) (br 20 (k 7 15 0x3e8da229c41d44d1546d488ca3ed24114ea38a84c106d508a516a8127a908d75f99a5187d1d47b205969105a33502204ba2a922a109ea5e4fe355540b069238811431c2b3a9e9c46d4874210d2054a174815098349a8b0249) (k 8 23 0x9ea6a6d244852492aa13046108d0e45dba9855b66abe97d5955513d55409c29141c88d0e67adab3a9a98d4f6ab211b7424a9c42a89a368ba329553e90a2294229c419aeab2dc17791a6adab2a1aa5855a8e7a9788f1169b2cc4d2e99a8d10a5b9b413d1a750da9a9f4639661ad16a8b72a510a3aad425f755445fd35655b50d4f71a214cb3a991706aa811c632bc190a7a4865e30c4693eca87a528744d1f5460cee33ed3f46d9a3bd1746d0f35d7e4948da7f754e45b78321e898d0ca3a94b952d47db0891cf50ddca44718450af2297435cde5e9e88d2acb7518452d5253ed9aa109bcbc71afc5d0ea4fb3502328813e8bab1a268faa32ea7508a3e974cd46b049349)))))))))))))
(br 113
(br 82 (k 8 22 0x21a753d9e44ca54878794b4ea0750d204954887b20c6b46d3b18d4721c934b863cbc93519514fafc499de27691d4c45342c6af32f2356525751638954fabc41922ab1178493ead1460f646984409352228d5a4facc4f95a095284f2249327563adc545790f56527c1e48b1566a969d58eb912243a1a5993e434b32e89f2ad46568309e50917e438a7979eca30f284936b763aec8d8aa5792b1c54d2564fc952d848849c4919c8ab22c3aabcad4c85d8eba15e6324b43d90a75544f2cd1194b62ea8a6a95a060998bafca72dd66458a30872b88f21e5e1c49b3d9d41d43a8690291638425024894228cf21c792756843a8f38d2337904440d453ed3) (br 86 (k 8 17 0xef2c872910b72c93e4084596692304cb2dc9f84849b049f5c9327530a1219caa3554b51d2cb2a5e429d175f91760839618c3a8d556da4817e51bbc8b27d03aade44d2aa5b9d481d461230aef08baad246d1872145d035ca144c9723047577899599394b62eaa89cb132d1492c96e16582ef40c2fcc347dde81ae50b652425ba2e599de4f89f186599765b9432cd7eef849170b35f96eef4c89f5cc9449a2e4092e5192b45d7e5991d6696e485965953da484fcf49ee149eaf2a8db51d556122bc3d2cc6d2dc476568bb353295) (br 102 (k 8 16 0x2ba40a2e86a648ea34c12a2a4a4218ea8ce5618eada31c9f4ad514869a9692dcaa1481a92204991ec933a91f524a14f83a943494752d8692d2862e21a3aa068ba64c12848a59853a34539361c5669132d9441ea210695a348fdf4498af2ccab4f8f64ad494665f959e8a726ca327a9ca9290aeaaf304ea524979668fa373d546ca4f41d4254653d5ed716158f394863a2927554493a66a8a3b6586a54a48fa84a3215d639668bc6469257091674918e95a433d594184b23cd451a0d322eca9ed245d9a68c917791e5222875d47d2b14326779a89514cecaaec3453c5d332513d1d4c11859954569182d0aa33927b191e52a0e2368944d17e579827518486937b0d44304eab2aa3690ea47e7b190eaa8ce532134391245925457d44792a33909a408921caa2cad2483cf54335) (br 80 (k 8 15 0x2ec5d978f2d09466d0b736a933d27a2e8fabc9548d04f8ef174349a93d474abd55d6266964db1d6e0794c94ec757853932c75c9170e2519332470955d6e46b1d7627c9328c9794e878f69191abb10e2653eaf0aea6ad34cc396394e86add967511726421c7f4ca2ec75b8435324594ec7579562aaba88b29d17c283aa48dac75c877a928ba1b656858d0532d32f29d8e4bd440f45329d8e48935868513e3f8aa4890a0ea874ec9ec8c4c8a8cad1d216127da7c8d5782af3d4caba84a668b9573ab1d6e55895a7a7927a3d2456695) (br 72 (k 0 0 0x0) (br 74 (k 8 13 0x1355555d23433a563d9399791a46571207398ecf440d2b8ea6a468945557d1756d5d4554babecf6722bd0687de44e66aac899216aa15f35879355563a25f39554834767b6527a1ed0d2348343ef233286ea4aaaba86de42cd0e4993d5bd25592c9592eaaa88acaa8e46a1f79104f351165a495d4f6f2ac8ac959ae964aea068bde5322068ba575d12baee963223a59848991167dabca73c8bc947395251923b092ca5d5034ae7a8ca3a9a8fa991285791d5ba65091e847a8cda75) (br 76 (k 8 16 0x21d032cc8b10a92a3eaa826995750b2c28da26a15554d50e554751b5352e82ca14754d44291cb351b1c5953d1d44555585779164f84e6aa851952595a2eaea6abf04f51621a1d2f2ab1363b0ca6a3a2f25cd441a9075d0daaecf64a2e240a3a92a2e86a16ea43c1a57e438f285236ca0b2a897120497c36f25943954440ea218af2acdc57285aa8b345d2b2ea2feca22d349ca573d2a2b4a32a6a570d3286d1745773214a72b4d445a5194e6ea1e91d43cdb654f66a0ef31d4657cbc165355758e3690245a4d2314663adc5f8f22ec5ceac1) (k 8 17 0x1664d99417eab0874797eaf11d2570f55c7f43a9cb221eef4ad17848ef31c1069261684b28e4d2850851553555976599466d15e05945a1d4e0ef22c65438b75fa9c930b724cb20ea8d0275045a1d4e4b92631d6e86936214acb1214af2a724cb30ca42a6c1641d3aa8d02791195e4eaa897926d51429f40b5951a5353286a13d4b906459466d2286d2a89b2eaaa27c9b04234a6a3688aa8994368d6ca114555549a14eef45ca691db28e48b1864d94e77a9224e5681917512ca2e88a4d428770594850a3da4cb718e77849d1c571ed16359f6a316e5da6c0b28f9267b1ad8e5d95e5b9469f3a82a88a518b3928ca40d0b5124a2cc9fa88958d0a342a6a4d08b34d464993e753eae43881ed8e97a0f3d5464a2a8713a863a07511d54d1350a1a14f632ccaf2848d23c97325156851465c9d5828d))))))))
(br 93
(br 82 (k 8 19 0x232849c43895a910be50a1e5196e79119ae94992a5a5a5b59a81e5debf34cd7ad8d32fcef35c24dae759a67dcceca24440c9f34e325ca12710e25d19c50adcada39091a67b2dcad8f9d41163f24d728494211081594753d8ba3396e5085199a2aa045d1f419234409245108a712461218e45942499c87125abc8aa818c88726c8b28455174459f4ae8aa8d5c9342ca7b2de921a7651535952f9a849434124688ba15e6320bf11a9bbcb922735d4b535dcb32c49c41375538acaa6e44050e27d07b4e6f229104388d39aa1a40c64f2273792ba2fe9aaa835b2d25910c7ae9c61261206698a21033ad465bd2561248cd50ab29c87528469a34ad5c87b0f6612dcf351) (br 90 (k 8 16 0x2268b050c4ce28f8f6c72cc4d9431708f28d563aa2e28ca726c8b5b884a3230a6e87de489d943e90230d453d6184793650add2b63838a7c935fbbc4f9025989f13e559c49594e8b9ec89a2e77add8e0d651a1eef45d86212479469f23e89a1e7b166875fbac1474743a768b8f65e58d5949f4bd1743d331ae4fa5e9bcf586668bca7b63594489ec4bd1d9ec253363c0c24447addde4590e918a38d28781a2e12240de43498456d94568ee30903512133d618a72dd9afb) (br 154 (k 6 14 0xa49732f17436d44978eabad94a32933d077cf5651d5728c9e41245fae479a88c27d20487b346985d4cd11435074eb491e44f4353ac65023eb0428479465493a8750d519b29493be7a91) (k 8 17 0x425171ec930f542750ea509f43aa7a810bca92813a8fac108b9ed1d2dc873a96650902ad13d568fa434ea910d731cef5088b9e46d408b94690d4882c91724c9a81235820e28ba350d0e2916684e65aa4aab172265fbbd5b6509e863cf471ae89f24e928687aa13a845cf21e9d5021d4613e8931c49b27ca146875434594880e69f21c8b24c9728d02750ea7d235822350d1d6879f69166dd4245f67588dbca1210fb2aa2cd2cb2f28d3d0391d4eec2ac21d6c79e8754dde41231343d8e599515951f77c25422350f8c8751a4cd0879df49248d28d2927d13d22f190e5037917946877a56813a8fb0913d5446a2a92b3a99a1dc9b13441468fa7960917146ef34c2273d28cbf77c644bc489d7132a2a32fdde48d67095682cdae63c4d2347c8facb1743c45966fb1136ba5e5797e8bb4c6397e2fe2691a3e69cf57325))))
(br 83
(br 143 (k 8 18 0x14ba98e6498b799b2d2315691a5e4098ed3196599494d50d4ad214989337890a4cd327a5aacc52a43331216990612ac1265674726620e8e3a8f78f0b322c83a3a66498f7772665984cace8f6b4f935166952fc87313211664a90e5fa43475590d91bac2cc9ab1d212e49291a5996a6095acd7596e5f890d2c9aa42eb4ada71728ea996e9198f0f0c159a465797245d2f27da62cd212b596fb22e9e956d707b2acc775855b0523598ab4bdf65b9aeef) (br 158 (k 8 17 0x32c9134cb524661ad62ac4f922cb97a96958a3a46cb52d2b9bb1c1572f24d538194628c9b2ae46495434d5556197e5b891956c719b2169909092a86138b304ad2437920695a6a90d5597071535ad3e3d947498b591986d715e6098613ec14d4ab284af30d216b96a5996efb0cb9192330c57958f6424b931d3528e61cad214660e5b8a1aab075fbac27e06979561d7234bc9f2ad82598d74bd6e2e52f2acb5638810c12664aad2e535555864ad7eef) (br 168 (k 7 15 0x51c8c5654b95a46c32cc25f2b52c4ad3e91b2cab6390dc6895a6559426d2abc0c4354f93a868194b56466b1e5649d2b31dde292a1a572731d3f5fbac28d2f6b8d72dcb330ddefb09f7598663a0665a6e7dc3c7d9a627cacb0e569c8d33be5e34e470721a30e569f86998f254ad2f83a466b93f35d2f7d8cb4acc33ee1e25f6519a97cd46395a6ba960733) (br 173 (k 7 15 0x1252d4a52351d32abaaaa5296a16ab4a6a92c674217f19da984929826694a5a95524292a1ab0c755d23b4d1c9552d49b791273bcbf50d0f41dd6146c37d9ae41d0f659a6296c345e076505aa8dae5b9d66689348caf2dd9613e95bad1724d7e40da67510743d0345eca4b51d5345a8e72a30cbf3ecd72ccb5a7eeb43e4a46490ac6751f66b966b1d966b33) (br 178 (k 8 16 0x52d8e5591666886d2d3566cab619af032069291783b4c4660640e0ecb05f935a5c9e4a4955d58d09a79274fd4b58e1a29f0d3bd59a1a064fd3550ca5ab24a89f30d7eef878aed2ccd5550d4d55950d3983bacacae64dec23bd2f3b8b92655a4952f83bec435966986061abf52d35464474953351986a929ac9d3f7589ab4c83aceeb8b822a9a9bb1cb3156cb21a9ab0e06254a34bdae35d1740e1e435032cdf733) (br 188 (k 7 16 0x1091e4b331d1aa4c9423339c2ad31d2b292abb4d5545f99aa52d44a8450b54d54d82668b7334bf5296a6119a3290a5a891a9725554b5ca85a3eccb495618e91948c7da1b1da68e44bd212fe924952f4e519486ba49c7d99725486aa869554850d5a5255863a7515d6556d52a9a8e94d5a8869866992f52d8e90c1d2335c59bec639ae7dc3e4b33) (br 198 (k 8 14 0xad6557555484a723c932a52328ead449d4b928cd90a329c884d55714653996a3a75087264932dc659a4699f69f1f665cbcea8e91da68e45acfba6a2e86a5a575714b54d19b49929395352d4954a48484a954daa939555255356a4d21a3a89393eeb43e4a4954dca94d4951d5acccaa8bf5296a297254652d4e51d484ea5d4b5554a51f631da6659d44a16ba98d33ed3e3ee5e754754d1c961524a6a932529a92a94a6d54b52694d29296ac2a6a43256545fad6676f) (k 8 19 0x266d2dca1391212dcb529c9649ca4a968b6cd52d99c6450a5a575615c97558752c495d2551d84a3221a52a32c0cd521b4975575699c8c4ae49aa4369aa8d30ef959170308748e0687b2c348d34f91a8ebac565ae65bef6a5c5214b5395a4486d2baa7296ab3b5e485c9194e5815f5695271e2fcb6b1a43352142fe6a86a5aa526ab5119aea9325999d413369427224e4b25a56d26a96cce3225f3554d7d4352d475252c2d4b1284a3230335486d29c8b95a6aa4e4779f77726f9b1a72f2351dda83ee6abaddd2d4943ee6aa4a4a96cbc8d47793473ae0c2c859c8875b0abecd5255b52d5d54d8c9356057d5a55d4e4a7ab3b521290a3a968eb32e6a8ca72b4890da479aa85bbaca33eccb26a8ca3ba52d29caebd116e8bb0691e3c565d665a1c7dcdd21da8586eecdaea97cd559525254752de4d1ceb6f))))))))
(br 143 (br 58 (k 6 12 0x22c5b1ec5792e5fbad1b43c12f171ecb769a470713e3da46ada568db5cef16e5f9824ad5acb16e65bec5b9de2b6958d246c1d1b69822c9557b042658eb9334d375857b4c953bdf62b59693) (br 53 (k 6 13 0x99b2d2315e45890adcc789b4c4fa5e8ba46eb1a691a5683a3665b5d0f13565a2e69bec6b98eef15e25cc72bd1743dae20e4fabc49676c1a2ea3b1ccd32dd641d1b3ada67d895b1dde93) (br 48 (k 6 13 0x46aacb72bc439025ba54992449ca324cab4156bf335d683a1e779f62cdaea52d434d7e1d6af2acad1d67da6ab3608eb66859d4c8d23c7b34ccd2fd4a1d690a2e89b1cb743d073eccd2fd6a93) (br 43 (k 8 16 0x5551d194b526ea4c943ecab42aaa9a8b93296a3ad1741c8bbed0f35cef12d9427cab1ed2f48dd65e44521e0e44d1b6ba1e2cd354adf631cd7779354ad0d31cef1cd44a883d16e85155b52d5a1546aa45cefb28eb3bcd7868ef8e8cd5466a4d12334e0e8d92f2ad23758d37d8c12e4d777cf4136aab6a3a243796254992a6a0d39fa6632e6f255655515faace45f99b3510a9a8ca5a8e6ca196eb35cfb34c63bbea23acd746d13182fb17eb53be7a93) (br 38 (k 6 12 0x1170ab69a470732c2ad2f5fbac59a3665b5d0f3ecef0b5546aa424591e549928652d67a4f66a226879f677d4eca2d465154d243cef8e91a93) (br 158 (k 8 19 0x484d324669c1c1236b4f8f69795691bac6096e5a92f4d5a6fb1234bcab31d825c9aeef057bacfb3bd2a284fb264b99a9092e4ef928bf2bcad265352e4ca1825cbacb73bcfb334bf5aa4c65a4617325424b5759a66ba36484d38984fa6a90b2cb5334b734df62e4c17789465a4631cbf758eb698ab6ba36484d3898c12dcd37d85a9d6c7305de2f0304a1266f2a8ae25cc95552d67ea4a6a958d335ca9c4d8e9084cb05de392461475a972c72cccb196af2fdd6699ae8d92134e2632cd37d8932e5de43) (k 8 16 0xa4a435547486a4215a592e69325069d1cab4bdd61664792e57bae2e83a1e45df66b8b335d1331dde52463a9259869cfd438bc94699f71d17e66cd499a4b0d2267da36ef4983ed723bd5b25465594e442d553515a5c994b50ef4285a36a6a334ca2fd6a931c8ad555352d465069d1cab4bdd68ba0e879ae7d9de250bf5a866996eb35d1b34cfb3bc4a9321d9425449508a21df790f6934c9396e4254654cde509565492c9132fd7224b3f555494d52b17e6ba54759ae83b1d0d3bc4d53e958cb34cd744d0f63966869de93128cb3ac75b4d1b21a65a7ea9c4cd743cfb1aeef26a34cfb3be3a3bcf6294814f91a9317897a46eb17e83b4d1b1a71335d0f3ecef1131e4b932ccd7591343d596b9a67d9de93218aacfd494d52b1725ab1c759a66bc34ef29227d72508bf5aa4c7351))))))) (k 7 15 0x5b8c33eccb4fc1c16e919fe0e1669b9fd2332cd3a385a94b07207474f895c1c1574775c4d239fabec71135252b50d3763a0e5b935619a71727a518ca3052a21b1328d2148c90bee4a9a80fea32b91a4fae4b352b5c12a52a8d596bc3c24a52acad78996661a2e8799624a5298f0769a36bf))))))
private theorem closedC5 : ClosedState 0 238 (0x10001014000000000000000000000000000, 0x401d640b480410040000000000000000000) :=
  (br 68 closedC5_1 (br 148 closedC5_2 (br 133 closedC5_3 closedC5_4)))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,true),(119,false),(95,false),(135,false),(139,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,true),(138,false),(78,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,false),(112,true),(138,false),(78,false)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1.result

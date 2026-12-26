import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H3.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1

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
private theorem closedC1_1 : ClosedState 0 238 (0x10003004080100000000000000000000000, 0x1c4009400000000000000000000000000) :=
(br 90
(br 109 (k 6 11 0x6155d4345d2065dd0d7b1ae53d7c4ae9e8a937624473e6762463a53c93474c73509929cbba7a6e87c649583598c5511c4f215035392b47d5e46d6727) (k 8 19 0x1192252b2065790720743a5926314631c436a145320822a7cf94342334b33976b31288ccec8cc7481b5ca49f29ac9c9da568e8f94d64f4bd68b340c3198a8b274af2064666aae9354650b7cd2f3e43d0349d2b24e83a574bc885dacd034341b50d3898a8bc188b40d5d0c6a5be50dbaa1c81a56176b340c3395e9f1b50e5d2565251924e4b95f2b5750323ab2aaaaebe4a1a1662a330d43847565555f236a1cbb592163150b95a6a42c6b818852444292236a6a8759818a6a9f2364f9b448a6ab32ecf42069325e56869f2264753684990647b1462a849123e4b98c3a94248c9c9942d3e2148b2448f18a9a8fa50a4d66cd07545829732168f68b52cbb2bd0d40cc6599615248393e59d3555475159391d3424ebe4a527a5d9a92b47d2741e172104fe76668c66ba9f3526a86a571942d3e2753f81a36bf))
(br 144
(k 8 19 0x4f4a6a7a669a47514d4351d3497a2e88eb4ca0a3ab742d273add46b95eaca4e30d0a4f4892c516565a602dac88a939a53a5d8cf8d6a3d64d749ceb5521608594c6758af2448ea32a3a8b2f5a6428458ee4f8ba32ac52e4355549d3aa50ba2284da44ea17a2e8eb3d5094a0daba9d539174a544822ceccd1d4a549d3b3516e6b8bda469d2445a4f5412c63a1b49135efa24e8e9a4d727c8a9a95d505331dc6f2ba8b51cea2bcc390a97244838a79d0f57b1504d5163b9b68926ea3c344de6a9f40e7608522b5aa69cd0d1749f4d59a2dd35295036b92b36ca4aaaa6e6caaec499a8f8540c4ac9b4fb4f6f29aaad0e4f25)
(br 135
(k 6 13 0x11b0b742cc54d63e4cced8c91f4d62a91cec8aa468cd649a90a92a2a1f7354649a9f68caf4f940d2e1f29746d5e4d50336cf95dc746da067ca6b2704fa75035c53d9a98a1b681ad76349e4acd)
(br 153 (k 8 17 0x5f99aa092f3530c3366b5d52424aaea6ab89aecd24aaea32b12f6939aea7ba5172b14a6295d23a92a82496f2507729ce7d9a17651cd745b345d1e7061a64bb345d1e6ce23aa515485137254d49a9b5d22ec69976775fc344f4f213a79a5832a4a6311c5549d0b315622769d2150b2ec975f95d51d9b031a65d89d1364f9d435154651368513ec56696b1d4a1a4e8c927a49a5c0c94c558be4315225290a2c516748a54d4b14552ebd1514f64a49cf95066a8a84ed3d57335032764dac6d32eeba4653545636db) (br 171 (br 72 (k 6 11 0x2f481a928c91b49d194e8d79e85d19513350991bced389a64d86f3ad9493a3a26475b2a144fa065eb146b9db15) (br 54 (k 6 11 0xc349d3f40c1af3d49ce99aa2a9721447d3f8e8c5aca7693b4c3e8723c89a9e8ea3290a62b343aa2abb) (k 8 19 0x6da4610a71315664dabc598b23b89933a964f89ecd49c6d93e5e9cc7c9275e93e9740c475f293a0649db65eb4c3b49f86a067c9666daec4ca823e9da24e3b4fd2b186771265d93df212e77818854fd032bcbb5988720c852246695e9924db62bc79214975e8af264cd4f96c24c8757a4e8189d19da6274e61f4996688726d762f52e136af1cd2740c97428b599aaea654f5045e93e59b0c6bbec43bb4b6010db8d9412647d48cfb5789b42899669413ecc326da64649b14d7626cb74b891abc5789e3993e9d09f859365ba5c6d97ad312ebb1b84c93ab22f49f2dd2e48c62acd5e14b592831d49da63ec4293e99668db2cced30cfb5d885224c52948717e59a9e991194cd75411194b9a65db0c6d966fb12e5dbb4b62515d9aaca62965295154b8939f2974289966853be44daf4539424cb6da6294a126d7649))) (br 72 (k 8 18 0x1492335d14993903699274da1765154baa4e81aca851a64da325254d5964f2505abeacaa68ea7697ac529236f0e6b9db1513e315252156649462a4a6d24b71819b624b275bd0358c49e4b4b46df23157a23e8ecfc8ea334b46d279a92526b3f2cb4b4e6ba36cbd4ad5d4d62b9f13b5dd1d9f88ecff0ec098735cedbaade42ec62149758d6f2ee723150b4d69653d1f8d87cc953526b39694799392b575358a99936d2b40c9cac6a6e1462a4b7122a2cd748aaf4b28aa49e4a4950af9d8f0c4f69256d1926eba40db528e83a4e9d13a8927f3d9a849d3f4c8e22e994aea82379d6ca2253d5950a2f5033b58a2365d92f8735ced8adec9593e49d47819156daba454c55e94d4f55d24e4dc95f38d) (br 189 (br 36 (k 5 10 0x26c6322a971e44c92e8b24e8524ea5a06cd20e8fb4cbb08513e9a97b154b88fa5c9b699766d) (k 8 16 0x13a61abaa5a2c4ec6c50a144f18642c0c41d1e50936d3089428cab2a6a27d352f62a970978fa3a8ca46bb12e3eeee5b8bc9db3b30d5958e8e48d036b82dd2f3f46cd32ee3e0aaaea36a3abd032ee9e2069d58cbb34c91dbcb2a6aaf838991b67ca6a9d2148eb348ca5e4e5b29627a4e8188726da642d1f49d034b89b25d763ec3b67661ab2b1d1cd70d7a09167d9db1f27e5d95f4f1764299a6991648ede57c1c4c9475792f272d84c398f24288da573f49d034b92b47d07698975d84e90a669774f2b26b8bb8fa9f5d133410d795a3a91bec4b9a65db0c4c93a5f92e5dbb4b62509d4589d8d90a278959373f49d2e8188fd6563475a6475235d93f21cb70c346e7eadddd6f52c38d0e57aeeb19ae61d1cbbb2e6ba065da8f4f257071364c8db4d53a4bc9cb637)) (k 6 11 0x4dc6d0349c4588aa3d325b8995892b4354e49d36d324a62a7449d1d655654290392a2a9710392a2abb))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 0 238 (0x10001104080100000000000000000000000, 0x1c6009400000000000000000000000000) :=
(br 135 (k 7 13 0x4f917426562c51d9991d8dacc99a5e29b2b4cd1f4beb26445d27e7666a3afb16648c9f95a425e9432f52127d2e66c2c18a464fa42295155998ebb12735d1d8a90a26e95d8c932ceaa1365bc251d49e4adb) (br 125 (br 167 (k 7 13 0xc31075d92e57a362bab896549d89fc4b99a454754d5766d13f52d719a9351754da4aba57762910c3b7a161d62a8fc84618bb5997a6dd5c4d62a3a942628b2c75474283ac54c547d22c726e4dcb759a42315654758e5e9b733) (k 8 17 0x4bd1cbb27d3b1577793e5e9b71d1224b52f84915ac99a9d89ac563a277470ea33a5ea3c74a3a0c63aec5798e9f299474749f2ec911151d63a31c7d5d8c74f94c162449f14a5d97c5994ea123a22cc75d93e530e8a49a59d5c52f2ad5b1064ee8e8e93e5d94c5f611222f53ba38c72bd3e0ea792963a4756723b2523b61d484f94cb3246b2a6ea1d872e424cd5651dc29944f8aac25814b5773353b565439f89127e2e2ed1d48c9f77a6c5893a063593342c4371d2e255c252fbd8529d4c52c5512e89a966bb2bcc74f84f98ac722c63aee472b0bb63a6a8ba42a3862b1c9d2ed214d4af4f97b07)) (br 119 (k 8 15 0xb32741564d9d44d9740ea6a3aa64b148c6c59936175872712142d2b48cea3393e5989193e499d436aba9aac43aa65228b1571575eeaa6d125211fcea26491aca3d9d45d26ab148853a8284c6d3b28686c9c53a83230cb1f8e87f474912f6588994d4b28e8ce3118a9a9748bc8e56d30a1d3cfa1674f575161f46da096516248c5490a95860ea7f24612bb126a1936117435d91b47c912ec93a3a848bb2b698731165dd0e16970aa8ea99458994891e265265b94e4b92b257234d92359976c7) (k 8 16 0x47d4f11c8fa1d370d322c918ea9ea7257272425e96349d1f41853b6d2117a86a5c5061a4d642cd8e8ab13659a745998655b4c26c7b5e83f50c7b45a5e56132589424d94f53b6c8aa6ab30a73ac852219a7f1228b07e9d0bf61956974f85cceeafa5e8fddc3e90e61d5c4353a5994a4f987370a54593e975dc2c488732cd5ed751c1fd574846731eaa579555c5225bd3347d1595845896cd666b6a4e912bdae5292f17173625095748497693b0ef64890991957135165764e9a7332c69998d271b61a0ea8b90848886d650995a8ed30776988acad21244d745b0e2e2ec7f55d272bd3e2454b4ed231872b27cbb6397b07))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 0 238 (0x10001004080180000000000000000000000, 0x1c6109400000000000000000000000000) :=
(br 107 (k 4 9 0x6da644ca2c47aac508fb4cabc91a4cb3294ef) (br 135 (k 6 8 0x4cc931f24cd8e5ebed232426698e20df70b242358b149d094e8851e4b166acc132b34cd234e8a16395edb) (br 142 (k 7 18 0x2c4d32bc4b866a5e6625caf8d8a5d0cd348c2858e6995e3fe2457c6c699269da5e6e0b29ab1cbd3e50da396715ebd36e5efb49ca79131f464589564c8bd17f0d086d5d3353b6d216989b296aca42a52658e434908b2bd0b2c74bc2c29489036cddf693a469b24c99638db3e5215792ee32167190b29e3cc8ca18d645642fb4bd8eef) (br 65 (k 7 16 0x194854cb1c97818e669752c509664cb1cafa78410e9174ed334bd47298af31c79295120c69729c99294ca12f1748cb1ccd574bd36fb0a1224932658e5792ee31a6578793358ea3c1c90ac60ed3f4348b4b99b0b) (k 8 18 0x22ee32acd314f4ecd3425b71b08b5797a26caf2658efb27e9aa423b9165e89963c2c4263663bbc34cce5787b6392e31c46d0e998f266a5e677d8fb38cbd4360e13b1e6461edf697b1ddf470719a46d4e8f25e897a64692f50a17a85ba87da0e99b282a8e2459a89d2c58a4dd1924299b6eb1c6c4bd3644a9efb0bd31da64d9570709b2658e578aa8f2db2953ae318eef3a8553148697a8515e27a52a6b213bd3a4859a3ecefab8cd9983d97aa0a6ca510a57a858e751086d1325ea153513a58b144cd274586dd8d3b49da636d8e579d45e27a2f521ba9d41b4eb650752c62e4846d8d8757d9de12d541d6ca46cef3eeaa4507f486aa2f521ba954579626693ac52425ea947a1d43f95ee307f485334d5b71b29e718d32bc2b8f6c73abec69936559c7073bc96233172666995e2658e4bb8c449895069e97bec63bbccf39)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 0 238 (0x10001004080100000002000000000000000, 0x1c6109400080000000000000000000000) :=
(br 135
(br 170 (k 7 13 0x2fcf92f5850a69e8824497f4313d6bada2c6768ecd4819b6598c336d0338c9c7da6e49d0995a7a449c62ec975f9fca4a86c3a7aa5a6e8e8fb9da4e4f6130b236848860f2a8e054d4258e3f8bd1dd2e50cb3578b34ea6c9089b42cbb4f8a5a2e0642d033b94d4ddb64ed355352f25d8ee1) (br 60 (k 6 11 0x6393653424a722c45d37525f61149da189f36c8b2f542144bd115668fcd4188db2389b398ed4f9c3151b65997a4dd1f8eb2a9ea2a85) (br 93 (k 6 14 0x1f4a8a364e94376a1235d099e9218ead44ad2145d3347c61a671942e7647dc20a270a753db6a3b35135474db4cce23f94347dc285c5425ca17099a40e3a8493b25) (br 181 (k 7 15 0x47d1924e8cd3427c8b58912a893b350316393e45ad438c9b3ecc37099a6ba4e49e13250b24597a8513e639164cdb7150ea4e9da534edba90a3850949e4ab684b916b12d44f9169d9a959495498a88495a9a19a9d224b135d519a9391874d4d56a186e135ccd49d099288b5b4bd4295949cd78a8dc5349d6d56a2334dba9da1b645ac4892766a36e2a4d) (k 8 15 0x9323ae340c47df64caba2758693a2f3509927566218e68183f93a93acd036d91d58d2661ad4669b68e8c329c9b9ea1438db681987250fb42d47599864bdc6a1c542433d27b5d5a84dcf50a5453d929174dd478a861b84cd9a876a2a911da7d21485936b110e042434d3b53d4d56a4d5852293547575614ca6157d5d53d4293d4d44d9c35d8a89b1c2671124b936311365512e4296b1b0e149e6aba90a8aa772e5355d13baea2e99cd47513d1d70a85457b22434d3b490dd53d187b7919a3a164ed1d9ea67351367530aba9858ea144e91715e18a6a329ead44d92e9e963352149ec57024d)))))
(br 133
(k 8 18 0x594b510325d75a7cd46392e69a0655d2131cb51c66996681a476e2769795681a445e34cc726c9ba76a7a1291258c729e398bab2a44b35511f1225aced6d3850949eab8d276a7ab28488b25ed340cc71425594e63966ab7f1166998e31c8b2ad0348d8c2650a3366a3285aa3ea723cb12aca126cea20690a6697135a7a6ecd2d45e1d481a4244aca85454b54889718e86cdc8198eef47c971d09929c9b2cd8e2ce4e2cc5a922ab8197324e83e7ca7a4e9799cac22c2d9f6c73bc97398795ac3f8e65518eb296a2924f9f25e664acef818971cc7f22d03718731fd669f14358d2e2067da5e5e25cb6a584ae9e9dac64da5e668f859c0ce347e4e8390769a0c0db519aa2a2459f6347f484c7458588ea34a2a7d0fa45a0855454de46c971548398e4ba3735999158491f13ab323c4b90e83107072fd6abb)
(br 119
(k 8 16 0x1b6a72449f2cc23c9b2ad231b0db3ecea4f8ab30cdb3ed22731c626e5624c672cc3390e6ba46367f09b0c54551948ace374b2423f8ea0fa7515450a1458b15230307590af61d4fe4f871a06499d493a0627c519a95515315228b2860dc734dd1f0fe33a56ab9231b719264d9435bc937d8958ce4863a48b8c9b938bc93b2f21d27564b11f72181a5c4dd3b27747424a3a43273a957484c58c5acada619fc4b19e7227a4e509aaa76939d43a8d56524e8531493cd5221b4790915eeaa318f2851429091422cd4652867da43158eb4c4e9091f4ea0fa75c285522909b291b0faa0a2e11587570da3a9fc8397e228eb219a8d336c5993b1b13a4892e4993f2b8aaec4ad364b896c853d4bc792254e0ce48a1c754c976c7)
(br 125
(br 153 (k 7 14 0xb9abb074dcaca974714f2f36c162b6ac68ee65b95266a4bd37b28d38a9e48fa6e25d37488ce29d074dd3e183a7a5d063355952e8f8113a20f43144449f4939a89ac1c8912b0a34c8a4e56d58ccd2a84fcbd2136e4a8a96a8f) (br 99 (k 6 18 0x319e4ea8e912215063b5229b2d4b322c48a3d1f51c439124d4f2909b69f112428ed4d98aa70f266a5c1349b669b699) (br 90 (k 6 10 0xdb1546da75090c55459a40d0e6da2c24dc2388fe40c8324d3e3351657566af206b799aaba5c3360650d357c83191ecd459671b) (br 171 (k 7 14 0x7cc5c13a44b14711267f7ca9657cacb2897ab290a5c8f2aca7368a724c97228972ac9327c0c488fe709361949b6995d57acc4b8f242a066984dd3c5d48af4a1ac6399664d93745d1f698d323cfe29e06db) (k 8 17 0x51d2e6ba2f0361c41d5f4b46cd310a34c9b50e4a524bd62a2a18a9ac0c8b9af1b20659abc81a5c4ba6c39912d3cf859906af25c97c6c62a6b030e69c912d3ea842a4a8ad0c9cb4c5e92581b1453d39a3a2b35e1a44428c5459c24d83865e8b963034b947475a661c70a3b4b2722ccdb8eb4d1b3f8d325e7f2d844a15751a64da87251034253e9c912c5455238d11281a96af88babf0346d4ba7a5e40d6330e0e67c4893aa1adaaf9c30328650f3e4dcd6aeabc22e6e97a2f1b14f8d8fe4d9c297b789da5f0326e6ba2e97c6caaa4aaed2ef269853a3648c0c731fccd22c60e9eb7a6e9720e97b4dc652d1b8f85e93e59abc9734e2b21)))))
(br 131 (k 8 16 0x57d0c93ccc17367d5d51e9f3599895a2cf931e861064992d99cd5432e699a8663c6676bb26c3989d459354657610648a6cb52658ec30a71dc8fa583ec383ca3ebe27c8f2d8508cd9b61ca1abe470cd21d2fb996d764bd4b2962648e3316d265cd862d4244c65a9c238dcc850b54f94e4eae65523270a424650e595353cd7435d4b4ee6aa895952e334741838b354b5e46696c2dcbc939c321242b155c0c1e46323c81a46c6594c524f359c840d8657d8cbaa2b5922e55a0709a38755b51522b5942576d315d1551548863cd565214c59c9031fc8b18ac74f848c0d5734e8ee3) (br 129 (br 149 (k 7 19 0x242589c6358a787ec5545193b8fe33d1c20c5b1fd7352e8e87121a3a9c20c975cd4ba3b1c4cd43a5b362c52121d2eb9ddc4ee8ecb9832ab47a58a3a0f5ecdae655dbc25cbf9de8e63aef5f23a9da12645215554ba7d5caa8559a8a731dc21acfe868a8d1e862ae63d8c9d4858b2f16a628598e2ab57c831e59a25cab57e4218c7f15426b15632728eb9a4eafa9e4f52ed7) (k 8 16 0x8cc9d171254651e57d4b29662c653dad93d4644b98e9291b51e7a45d2746e328fb984716c9729ca646449d19b9a9c532f89a9c262a2e8f5243151f2517356d1f193b90d18e4b8aa6296a5452792a3c43a8e53a673d11e8698b1941d3ca7ae653e4e163352d4c58c890c5d5f4cd27928a731d5f5cd339eacc5a8ab768fa4c843c64894787525c592ec9d98e938965790e83298ab1568f2f893284991128f3585a98b19494a398eabcf566157474e4abb36a3a5f1d24ebbac6118c75790e8312f9ea1a5953d0ca89751e563546ae4f55155d6fa189dd3ebe475192430da3850c6b9e962975cc4bd5e362434f104892772550c668f26dc664e4962ed70db939279da664ccc715d909626dce5252aa9aa4a10c74639d442a4a6292e9112e8651d570d34868eb794eabc6d3314f2f9e94749e32e3)) (k 8 19 0x70a3a2be9f3711d53e6f870b31ccaf70a86698ff5709d264b313e6e471324ea3e871092463e671664597f270a198c532cd5793a32a70bd69869c84bd1b65ea6a3f897391a65e9d43f9da8fa329114790a6a6dc76362658e4dc1f29731ed624363c0c7e669789710e1bcce5f94e4bc6cc7958ed17eab4645ea5e6d9f29ac6e4ee30ce668e14649b50d274b8fe2fd1626f212c4bf26a42acacd4be662447f25c6719a5f8fe97cae360cf47266aaa423fce455a3e8ca4a9120da61369dc84cd1366192653cbc9963885154b13b4ac94338d5b46eaa66a9e93a1231d2746c8b2bcd3b19d446672670d39ba3e8ca441fcc7a5b5eb991b4ce6e5fcac23c912658e47da6830d320d3a16637424734991f4ad4f5095ebb6dc5c61a86232bb9d8db5788b1dcb306753853cdd5e218af2989111c6f21ca726566264af39b6e36d7)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 0 238 (0x10001004080100000000000000000000000, 0x1c6109400080000002000000000000000) :=
(br 71
(br 131 (k 7 14 0x334bf1e4871165888b1f65b42d0625925154b1454b23ecce42c85a0ceb631166399a30c9326c8b336c69f0b50f28b24cab31e064d87322cc76188b31df63ec3bcea9b2ada73907f819211e4bf4589dc0d564988b618c321cab69d1c768fa45a96464d3929090fb22eb2a7a1275b285d21cbf5a8c78a850d6d506728587921ee34f0ce63aae8ba968acee6abb11661956498ab30c694647f24c872c576d7) (br 125 (k 8 17 0x31c6690b97dfc3352fa192fa4ab692e6431da6c1ada8ad9463c5c5aa2a27461ac51522a30e2e719a89998f35318a3cd6be25e167094725f514544b98c2d5328a94a7f1b643c2c439166db84a620645976638e33522a294fe3194ce142c3b4f0cd18c719aa167084f93a3ccbc870d33aaf28a93b2112eb11064f9aedb1a6cd29d8427d4b3589325c9d3c8934385d21c7927e5e2749f2adb60ea92a449729562890696393a3b476aae4ba2e55d8c9aa4b71488ab90e639d67231231d8699a37375dc53cc32658e5ed5cef4bc8d9869791c5725c878e8ef10e18b1c669628b2cd7622ebb4cc6d8f2c721d3e9b) (br 119 (k 8 21 0x1651e48736c4e92eb113e2d4454c8a7265b62749f3c8753156209f2ead459454559d52121cdb1a44ba1443a74b11167929cf42ecd76d8f227559588c72d455d1c34cea6392e36ccf1d35cbb27ca76109f52cd614a5d27e5e17642438f2244c32eca55887527455215b6890b5296ba9a9358a89dab72f36c9fc2c9d9171b28e63c8cc5246d79e89eabf1b51d3b4bd0b45eaa2168ba36bb24cdb236d39b88b264c32d461a47178692334e3e770751551521522246754d67250509276c38e93e1d5155da6c55d5d31e6a8b853a2e75b28875285d986499ad2f21d6b19) (br 129 (br 134 (k 7 17 0xd71c262a1655d214ccc72d732314262cc8eb28e13150b1166d977990c6ab97aa0f344b84c6d97647097aba8365298cd1e45e94eb118edb0585d2c4792f43b4f09f4759a1d4c5295626dc64aba82a1ab6539ae890c32ac85acb410b555d5e9e1e4c721d667714f4fece1fcd3ab89f939aebf) (k 8 16 0x4cd3914b2d09f42cab966bb4e547a78bb42cb34e54756e7653cafa8e8bcedae70cd43a94a5ac745fe7656cbb36d5f23aa8a1296ced41266a5c2c5a98b2318a58acaa0a171ba7885a3262a6a910724894eb51552d5358ea375709755e9e84a3a5d9af339f89dd6c9da6b4f11649976d7a38859c29a98b4f2a243a1669a6abf97cf42174f4ee6a594a52d63a2429c88525cb55463a5065a8dd3c4d4b58ea5a2d6428cd1c554b54d63a96a373f14e4c9da5acbe7b43276544c557c559b6546d6afd0c96a83230c7bfa8631543426aea0cee9e109c393a41a449aa3262a8656e3ab1a129dd5c9e97e4399a1a93ab51435f962669b7339f8a898b4f29e8ea7743276bf9785f9ae9dcd543276a5c662e2771d2cea797e90d5461b5e4f25)) (k 8 17 0x9dc7d4f23ea7a1ca7a3f5714f3853a5993258cdc8eac644a12a7a32a72cecba7e4391b34d4e2f4f94b828b0a4bab34fab98e2f49f31e5e4246296a9a8bd36cb3aaa442674b4f58e31e6a6dc7445a660f2c322cdb48d3363a7c2a8db8d9864baee6e29c7caca9721cc71772f0db8e97737a185ac742673763a7c2a89d3a96abb0db21e9e21d7f5fa0e1a25c2893faca873d0a253eb23e9dca1ac6259768e93e892fe3e53d5911663a7c5aaec3a94a5ac76330b11948976d708b61a36499760555da363391663cd4458e66398c7f13a63b844ce6e92a6cb2a4b196d92f17)))))
(br 76
(br 82
(k 6 12 0x894d571574bd1164dc357556424c4baac9b34c9e43c671d58e5ecbc062c71de6a25ea5bbc8a59a1a5e97426aaed2d0d5aab29797a22c7f699ac4e9de5a9a620c67092250f4853b57abf)
(br 159
(br 119 (k 7 14 0x9735c3e44d9b4ea25a8ed94b2a9f353283e6cb2d5553d2aa391d50a1d48b8aa448eab29d87cd95551d51548885454754e8ab42c9db4c734bdec8185f9631d5653b698b14e8931ccd34bd5c24c8b2cc8f93e7a0a68b2746192e5999d1b4382e8d73baae5e2cdb624cdb5fad4123432467da56674389b42e5ec7) (k 8 17 0x35e4a8ca6e4e4914ac34a8258a5ed78db6c50d35464e126cc761849b5c8722d3731c9f47cbf20c9b6d8bd4653536cb126d670f08b24e419fc70ac693b4cd62325ac3c7749c5a9fc59a748b232d30ee9794ec76182f57e3b94ec32868b13eab4b90f43486c76370b2ce56da69aa4e708c342493c957e1a670cf4872c566545274f5ae385351663fa4f25a78539671d35d2d46c544e269a4f25a181c5ae59cd44fa4e6ba3a87c944493ab58c84993a59d5d33166b5869512a2a1a825463269a4f25075494fe87dd492a9657d5493941859c2b595c0c454da7ca1a5eabe1169729697b0e16112a79c66a14d0b11595d65350757311529d3c92a6a893f89cceccd0cb5969859aea86a1d591745395669cbc4e6ca4fa5e858d6db7086390f7317a4f9acc346d36fb))
(br 170
(br 90 (k 6 10 0x67103958ee44d2d59206b8b0aaea6b3d156618c7565272f23620d033b9274dc93e6db523692a4f4d298b320c931788340d4349d0b24d12db21e818a68d886b0e162168ba19034188340db638526bf) (br 138 (k 6 14 0x8ba14911b64acdb9e962ac9b4638c422d2daca12d0aa2bc8592caac8a4369b6390c4694286d3849a4ad3bad22e959572bcc7c2a122c9149da3aa78450f485a8b4a215a5acaf2bd236506135d) (br 154 (k 6 12 0x2fab2b0ba117dd0acac2d44274456d4756f6fac2f244e9123ae44244ba1626da5f17145851f4da2fc511b658a1f250ce36a1e450fe36922754e89d13a7596ea434c35368faaea5a928ea60522f9) (k 8 20 0xe2a88f42ac9b488fe458db1758e6d0da458d65897f0d1623685a9d0848e4b14e9645991663a2e1fcc71516952dbc88ed454f9e9655910e6dc26e2097779168198f3d09a25c72871174ac732f25e3491663b6ca592b31e5e6df048fa7b71368db2829ccbcbf8688e8ba448ea1ed444767a43e944d7c853477a1b1dbc8e41b4622e82a564733d5ea14b2a3a53d6b1b709566e24749131c43ab2975c4da29eb29121fc623e8d33687b511b7a57c857a150f07ac7574aea74911224f8fe2447f559b4ea251223693a2ca1a212bcab25911663c34869b43a89af94297a3513a45a1e638da059d5da64590d4e96c25f1d1d5a66d10b978671b4771a50e6db1c2761670c3d0a452f2b8a1aae95d84881a2ed326df325))))
(br 38
(br 181 (k 7 13 0x589b66d3e4d703f964914e9aeb290f35c2750e45a44cb3508b1c4931f4892766a4518e31c7a31d222c46b369d46d8ba5959a708724e53dd2985434f9baa14558bf4f50b21a872accd36d1630cda63885a1c5d36d66b512f36e56a3a1f15) (br 192 (k 7 13 0x38a44f935c2c9ae87971206b8a329143cd732cd43343699a2cb4c9d9a9141b445b34c79a89aae291d2b0aba9d47090f49cceba94120ec31a50b24eef26ae11f67f458db2453a84ad4228da2d52b5d5859e9f2a0a141b7355653d95a8e4d61f15) (br 225 (k 7 13 0x474d702ea449b0e91d1157d1c8915c5854374a850c8965853e50d42dd44284d9b522638c7246ea7513a244434b49d31cca274c7228c73acd44b9266d95621d66b525687c54939c26b94d4f5415855901d489ae70d950a21a85ba92b16681ce493b5c9ec3c915a8c722c9d1224f63a6527693ad66a5062bad) (k 8 26 0xe20ea451d35c10bcca733d6a5792c8cd505617ca1a31c4f23a489af87685395f70a4e7820da86c757de28f94b50d5f76a30a44b331d30b3d1b50dd29c21a63387a8fc75390490ea44d7386ca85054708723505b0bc6d31d0a6ba1e450d343d0a1b522638c7246ea7508da5a91274ca2748a2447f3a92d63cd43698e859f624db65586ba1d66b527a968dba083ad866b151226b9395054d564aca133d5f40ae1d9c81d489ae70d947ca3e86dd50a0da63a150f2289d1f66716681ce481966d729a76a729ec3c915a89d22d0f31c585414893d8e994b19c29da4eb59a93d4b575575654d4a3a3b418aeb48eae2b09274ceb26b6824f65a1f299d34d2b0b3d5056a21e6bb0ba91651d5c4759a86da573d6652d5855d23b414d62bd9))))
(br 181 (br 27 (k 8 17 0x163574f951cd70c77c8932c86bbe5c12368ba0ecea3e8cd76ca869d4129223e50d0c46b8ea6d336cb850933a91421c7d58aca1c47d1b53a2447d15f8721b3947c9d24cea1b4939a6cd0da3a9129d2288fd3c8fc9c4eb84d732cd442e7a96a1a2173d17e752270a5d5713856d565615452dca92d4f4f9436ca8512735e06a38d78ba3e22cc78390336e1f2517e1ad866d9564988736d66b508fcbe564fa8e21e1e4ad0f6d89f41d4743d6315) (k 8 16 0x6bbe41ae8b31df218ef9b88492c88b4ccc7869d427c8b31c913a8fb850c73a9142ccfa58aca228711cc454e8c722c45a44a5a7a5f9629d3a8c722c58a449d32cd44b89f36c8b3f89f2cc8b48a6636c873358e3850987c949288b2ccef0c70a0b222cbd0bb892d59585495f210ec786a142bd3e206bf4f4ab36c873351636d8e21cdb59ad42cd4347e7a86aa21953d9a9dabd2962f5359e88fb1e5e27d0f6d9592f56315)) (br 214 (k 7 13 0x14735c86885cf5512270a246ca8510a4991481a16435562456649ad44e95e638892456a38cdb2bc9b32cd443cd781a8e8ba0e8fc948d9438592f566571518e5a87d2166b0bcb347c8a9665642c7f3849b8793d274b15d487a8f27564cd488b31f51f4f8c328f0346daf81) (br 225 (k 8 20 0x17151d1d25c8935c4e8a79dc9f31df22ca1a3689d2164ebe45913b0dda8f9274591b74a2ea63be4591b50dca9d4488d712263a1675b2e143a9144b95e6391d4e4d7246ca282b0ab2b6e14e1e289135c9cd976a3353d2fcdbd28a8e172a18eef11c87c2c86a6ce1baa144e89d3a89b2bc97328972bc8a36d8f35206a18e655885a1d6649ad42ae068ba1a4f98e49db725091b1a8e42e1e23eef31e3a36e57152b2566c626a42b8d033bc559d68e42cc33e61e53d091668fd0459a3ef9166c3959251f4b347d3e186711fce13bdaf81) (br 192 (k 7 15 0x2167cd3cc35642d535a5a7a6dab3631263a93648867358acd0c6a4f48aa4b432c9433e8ed4553d599418fcac3bd75564d652d1b245752065ed650e2b2d33bc7f5899b471154d6162cd431acbf619627cc3c928fa275662cc8b36d0b8fa7c3589f6dab22ad7e66962d7) (k 8 19 0xee4d82a2da44c7274af25c8918e13a7727cc77c8492c89d868da2748593af91644ec376a26ef91646dd284f98ef91644d9b50dca9d45798e4886d164f915e4898e859d6cb850ea452a2d0b1a1289131cea3be7a4483fcf463a4ebad34a0c37aa5f53a50cef21f0b26dc13878a27b755b51f4b4a0a726bc376a0f9bacf50d20671926cd2fcdbd28bd23ef910b9eb22ace172a1df1d4e4d7246ca8513a5784d99475488fe24e911fc9d25cafab917878db63cd416c6b618e641d5621485a1d6649ad435d4f81a2e8fa0e12703878cd6390f6dc944755d27d4777a1e6390b9aa2e6d8db30a5ed665715)))))))))
(br 56
(br 82 (k 8 14 0x1fc30b2f9c842792fc5a9554951d18e698875ad74156ba92a3b999785aa7cef5f8b5a59149297e2568fd643ba7e8b9df2f1debfae8ba3116a31c41912b557493a7431a3a939ae5e225675949712faaa74f21e50e13a5d96a9f1ae8f9dcef5fcd44285db1c3ca7cef448c327c26d556d09b1d496f22d4bb34cea0ef31caad2b1a4d44a24a5cd36288f9f69f1dc85a4ab30eaef4ec84caaca85a3a214b54395965519475254d555594aca728ca4b5d978fb1aea3c1d4f0b37d96a92dfccaa3ac68b5c0af2b6a4b990b6430d10e3f8550c58e10e7dbb4d33c90abd) (br 78 (k 8 16 0x6317671a7c419224288338cee3f9d4a687227c962b8de4995516a27e2aaea4b7d1595a8b505485506aa92d34d2168fb22d2510657ad44f95e4890a3f93cea1bc9f1a4757cc8426cbb22c83289da1550b7089b2bcea1d4c61fc7326c8b2ecd21df570dc472b2b7ace774dd274f839ac64599c371da929dca0c5ce142526db23e27693acaaa9d4852c816d7462164458a63796a75908751bc38d3e37a173b5b420c9b3a8df2730e6a29e93cd56523f257cafc24c5718ca249425594c5194d24341de9e9ca1b352142d84aab8fe48d94eacd065215c213e618d4a279) (br 80 (k 8 18 0x1354349e9b609a9ea2ab53147d4393d3791412e454d56a1650d428e42d27a369221b64a353351b46a66b3d5e4aa4f4770aa1c89a8b8faa8cd41d1146d5a838d3e8330cd32ac9321d8a5d0aecf5654356a929215762a19a2d4ef43926454950d628fa692ca9a82a914391758a3e85d2acda29e23a1ab2a1c6f2ad0af9040d0ea5a5e6d91497c345d1b56a1b45d2464a8abb416d06498ce13e4195e6985363b6cfe2bd0e2bc7f20c9b2ac4db4d0a2424f9f3174cd2518a8aa6a92bec4f5f3091f2ed26a839c67d488af2147d2447f21c1550918d063e8ce3faed6a7513512643b1515488da3f8f245443b1445458c508f151d5a6bd) (br 77 (k 6 10 0x43af4ab3849eaca869a45e8c6848ee459d425f152157a2e82ac55654946576939272fb2122f48b378d4ea9126a22c911a4ea368459d50a17443becca8913d3b4aab2a2a3290a79) (br 79 (k 8 16 0x4aeaa1b9741553fb78978b9b4670d25558e7f0da28a2c328550dcbaaf0551b4babb05d53d192fc874b91626a92d44c54555e7d22e849da22849bed1742437578c74ac654587f22cfa750311442e8e4c5385159a8da8689f96d5131caf424298ce3289e6d8d65fa2c771763bdb6278ba7f26a5f9f44597641a1ceab5024cce1f8bf83a2c438d70908b07606918c6b50939aab27d3a843b14b51d5da24c4f66a369543eabc495f22cc24ba3b47d0aac30b63322c628721aa2a3a8f461afd7a911da175129e82e8a2890bb3d9a86d06d22cd4911f44a174ed1146ab285d2f4ca384512f62a79) (k 8 16 0x23a8b909f240e6a7526a2c97437a2e7d8f945af441d0b47642aea7a6d8cd2fcfa0c6378fa36cd72fd16751b62c8da5d0baed4885aa16750593ab34db3e4bf3846d0ea91428ed2d47516a1dc333a85a708d71dd176da7a5fa2d12ab046cd32ea4556b30cd114bd428fa18abd094f91945d4897617a28d05191b64258e5ecbc45862494fa116752f52218f511fcd342be4458379ac5546d0a08a2cb15153e9a49b93759c6735d5735a8e3ee371d578839fc2d8fe8522418c8b3a9da2ea4556931223181bd0a3cc845b458ee0fa691bd6a35c9106b349c2851f448b355697))))))
(br 66
(br 82
(k 7 17 0x7798f2f2fc1289a4e8ef9791da58ef5f9145f834c8a4e8ea4108a7918e891a431aa82fc895a8d33f98ea0d56cab68bfa6d2422cea4e89d1163b9d46735d0e3bc77216c7978775fc342094244889bc9c2598895e44ad163f9f6819267563849684554b87d90e8b3bc772163489ab319595a8eaacb423c35254ec8409b63904493a92e545b55d56d4b4baa5c4abd)
(br 94
(k 6 12 0x10738cfb20c5058a698fe9322c43d868b8877d8831d5a64591722cfb5790930cfb48a6c69848974874da5c3147f3bd2645936b30754d9164b8ae3790ea7)
(br 112
(k 8 19 0x1a643a9c8b075458e641ad4bf03fb4ce320d4244916af07722d0b3aa6c3b90e4d9169d13697025a9ea721d8e0ea8b1cc835a97e1ac7322d5e3bd361d53a4b95c509124d97e4b98c4d9125f92e5d087638a75792105421124875a8754e92e6910f4d863a36819de86a1c795094e22d3ac30a721c7f6396a578db4593a4b97e6f0d74baac1d45daaa9ab08c5a4a7217e5929aaac850d8eb120b2a4a1a69b285ab1c9d22d8693)
(br 46
(k 7 16 0xc324c314d318cdb31d26448634b8eeaf0ee77a3a17877339ae18c5936c2c9066d4888e98d26ab07d9b6669ae7f0cd7c90dc4aca61b1463bbd2685885a44d355acc4192e2189a10793aca9eaa26342c4bbbc48b4cc54386ba1c832bc97378d320cea19cd32bd56a115e53d334950945c969c8c3878348c63bb0cab418ab24d224e4770a4ea9b)
(br 124
(br 34 (k 5 9 0x8b216778c321da6a714245accaf1c641986971de579a62aa4c92a1e9d) (br 52 (k 6 11 0x1ae8ea7acd36c69843b14d3458d344a9c334c7628aa3f9de69a4c95a3a879069b04f908aa3590b3be7ab2a5c21e9abeaca3aa1e9d) (k 8 15 0x6152b4cd1f48484a9f7527a8b94f9795990d5484a4e6ba9f25175555254be5641c3424e42a589312db66689326cc62b93d276a786b2b55477b5c83558a7cac9ea450f35d0f4d0c6b5a7e4bd21aa94fbaa4a0b36b2c66bcfd552aa6b98c5714f959066baac879ae87a6e5435853de53d5449b438ef34c9b498a72ccaf284df1d16a9e9a66683358a69abcb54990e1b636aad221170b1213351643b144598eef10e48912d3538d31fc34d5e832ac87508244cd1a9b41d18c7722c66a0d364ad4743d654e9d42585e1e9074f489489ae0e644a9c5a95e8b0631048b1aa6c9d3a810556599172114e599164eb6ccd378ab6185435d5637877a4c4b18c5719b870f4d708362af29eaacc387a6ba1e9a0c6619264dde53d8e835922a73348718e5a95e9314e49a749b15e4e93624a2cea21)))
(br 34
(k 6 11 0x10ea72ccaf0779a6aba1cb233a7287a74579664e8974ec9d35dde69a4c29e939b671bbc2d4c7a197f0b15731d338ea4ed353853eaa92c853343d3a12753b4c631a6832bd4275)
(br 28 (k 7 14 0xdb0f164d7086cacc6b5a7e4f50d495492c949496e2434efaa8b331e1e6bdf4598d777d343bcd34995e53936c49131d14229cd32849d26dde474318cc909a50b10d97aee85d25b614f211258ea8f0d0744f6389b13a4dc34298de85d24ee24c53a74ab1063f90e55aee85a84b21a66d8db3355635906a706a53906348c61ba6cda75) (br 16 (k 7 13 0x4845935c1bd069c9ae5ad9443893669599eaca2cd174850d3bd3b4d09b9ea2a86c7418e87a2c875386d97e24a2d565090f4e83bd5c49936c74ccb5868668695aa2c9118a9309193abc538ee335169b147419363ba764214f639b63ba9d33494d2c2431bec69936268c63caaa8b282859be9275) (br 10 (k 6 13 0x1f443a9c890ab2beda2aa5c87a6c9d0aba66d35398e06953a2c635a9125792223aaf055359c655a9c87508224694958e318ef0d074669b536116412853a75) (br 58 (br 54 (k 6 12 0x1a9ada69b21c53a2d210834db345390e91031a2d9a0a46f48aac3346b18d1643ad41ac77698fe4196a63936a1) (br 44 (k 6 11 0x55669de699871a58e87a2c22d5e931265f94e0ae8303a5b43d169d0cd3bcd345aac34d5e1ad4e41956a1) (br 164 (k 6 11 0x10b126699424ebbc489260dd36c7112488926310635885cfc37448c72d4af2ac92268c626caf24cf21a6411e44d0d6aa8b13f2089a26c9277) (k 8 16 0x1261a536c713a509366314e4d9564ea2c4d94e4489b18c92772f2a0a9a9c845a8257272691255d4fb3189e3bcbc48956669424ec2caa3bc5ac74539366916b0bd283bcbc209234142d8b210411a5b65f8c755d333c822516638ef3f1344897e630c76b08bba9e6421d09b09e1d6384f435b61364e9a479244c60c5455259098e5a9045393629041c84821989e1d1e51627ec089a41244ef9908eabd26438314d22aa2c7753834b1c631dd3613c6305279508553bc9298aaaab29ccbc26eee692b29398b4111b334c75393650c2c57829272aade74b1d908411b67722c508c6488d24f2fc9088b24d8e699e43b8510b26d8e318c72d516104893b84e96b0b1a4aaa4b2f19518d6ad2c764371)))) (k 7 15 0x5595e3bd2e4dcf4908dac4a9289090db58915431aa98a9d2422cae2aaa1e6bc9425cda1556d9093d53cd749541ccc548588726d8b0d18e779271852cd667242cb34189325daf6510b26e7a4493a929994856d585255062a13685a0d8d106595c5550977798ad7b2e546690b2ccc73be7ab29212cc67242ef43d3a2fd0d18cc744d345396a3bd0b1dea726d6d9e86d4841d6262a4fd5518d131d)))))))))))
(k 8 15 0x13a6395e244ef31c96931cc5889f4390f2457e66a2c9589643cb6274932849f2951617e43a2c4fc3d6a63b0c3194e6392631cc329cb62c44f13e873351627c939db8c5794a3345b9588724c361d8932585392648cac4992ed624c871cc830ee9603320d62a724c2c4bd368fa48a845889e43a9516d313e618d7174459a79f574c3908d32bcb50f29d978c334caf4399afb07f44a2a3990e418a54596a0fe9f5895e0c65894a833bc8b50843a949f0c4af154b5499350b63696b193bd3abb0752fd163e9061b43aa2c9f4894a17526ab)))))
private theorem closedC1 : ClosedState 0 238 (0x10001004080100000000000000000000000, 0x1c4009400000000000000000000000000) :=
  (br 121 closedC1_1 (br 116 closedC1_2 (br 91 closedC1_3 (br 61 closedC1_4 closedC1_5))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2 : ClosedState 0 238 (0x10001004004400000000000000000000000, 0x401d4009480000000000000000000000000) :=
(br 132
(br 114 (k 0 0 0x0) (br 118 (k 6 12 0x52427a4db2caf30e0e257594e57d20e51d334ad3763cf60685a1e9120eb6a0669a1ea110347d1743d0b638fa5996eb9) (br 182 (k 7 14 0x1b477a6f2d0bf42d473bd0f95a3661c951fe3e1474f7524928e8597c7798e8389218cce6591f670c22a8da8b96a446398669a060aa8ba444516e6114689a7a6d96a84e91461dea33e9422847d439d212261bbcb713995a0646a1699a368fb4cc72867ab9) (k 8 20 0xa1c8dd5292f347172bab237120e5fa468b9a67d860d22309425dcdc5fcae1628d4b2fce91754897371add843a8da5e4fb6d4a7d1d5b48d642e461b09d2baa8f41139ba8ef41d1a103518fec70258ea6b23d0f47d3ecb30c4f85a1aafc41c411451f43d96398c7519de5fa544a8b212d4f124754791a4b4251642d23546bb1f683a1e5fa6c237615266e30cfb21f2fbc8851fc951d50e2dabc1646d47d1b7797e87996b3488b711f85a1e4fc4bd4e0ecb06b13e49a5d7342d4763c0c23d8e21e0ed3097a7e87e0e0ec3509d206743c9f1d55e2cd2f48986ef10ab72068fa1e859dec723e5ec6795906a3b2205457d51aaeef47caf2ca14429d42aa44a19cb4d733d))))
(br 92
(br 105 (k 7 17 0x13325e9f89121eb23bb1657f02bb95f47eda4ae4e898ff070ea48a3c4390b4ccfb519264b91a3ed4207a7519d4ac70ce2c8a24889aa44fa148972ac6e228ab4eca619c51cac519429161a2e4adf6ef20e71889cb54d4d4fa4bd137d8aaa6b478babc8b8d6f3) (br 121 (k 5 9 0x234b116d0f10f5393e578af71885a14a15b90f27d86a3186598b345d5e91) (k 8 16 0xa740c91a3efb45c4f62654c7b13e49a9d170a348bb60628d038591748d2113f3347c9593683cec8f9239983da8ce9a3d3ca78ca4dc4df624ddec704bd4547a78ea8b9f6ab09f46d0f19d461f55e53c531f53d48acc0d68b25c871c4a1234857da16214a525caf31ddeb727e13ea31c48587a2e4dcb34652b3ec25e6712d2b43d2e4891312d3e94aa325d3f072aa999559ac5c83a2e958a38793ea78184fc0d2743c4790f4e53544d272189f284b383a50a465a3ed2b4f4cea377b0c4f89d99c432dd2743c968cf0712f9686233a3625a489f682ef51827c771fe0e87a4ea34581a8da0ab2d1e9c47b15544cda22c7a26a8c51a6c998b726e2e7d8a345a849a9368d1164692249a143f90e28d16a56384390a46aac4b46c9b0a34887b41045234e242a2c2451f46c852deaa9abec48a925bbb55ee3)))
(br 116
(k 8 17 0x5057556424f81a0959cad542bce56197e63db4799873d09322d5e55083a8c83a5ebb618cb938fb3cc2acb55e092af29e9d8eb35558c6abc18cb455a69f43aa7a9a9ca3690a8d15e438228ae97abd272a8fa9aa5415eaaa6aef2ecfbba879abc731fcaaa51362dcb30ab4d898ef20e9722c4b90e479debb6184b936ab0bb61a9cfa5d45552a040aa852355e3bcf349ccb2fd353e8e5154519ca7d2358611e554d54a2ecc740944438624690a2bd271b52d3954d3e8952a8c31f5025905fa8cfa26a45996c69ca7d4692a2da9b03fa5c8b2ab0ca6c4c539f50261077b0d46206c33bc752552e564c68aa94a5a3ee6a7d2555eb1)
(br 140
(br 88 (k 6 15 0x2071b591131233b10743d2232b0caa36cf42469c8729117465204aa4686219685b1a46a444b4d0bc954155222c9d46520465a546daccb46552258585968dabe9f535) (k 8 26 0x34a9ca4449c870aac3ac8fa34b5952ae24ed2753c0942d06439206f2c08da28f0738f4a1445509fa520f6a2cea7d1d33e2861d1c39cef1b590f341c99f16b371095d2ce5232d67440eb2a888196e14c6e545653948df40edb4905ad2ee3b53e2048989e4928ead8d44d065875948842a451a18d155b14b6b2913e86653f5650a2b2bf1acaa91ca83b4872aa162b2295e65a0ca454b4d226438ed26676c4d2218eed22d5e13f5f94f83855878824083291235873d1225295e122e50f587351863e842b1a51d653931a3cd5e1c68563566635474d0d29cb795358dacae29ccb476a664bd0743c8d61cf535489642a8ed4b4b33690a41d2e2069fd642bcaa36b1b3d0a52a89ac695942d3481996638e3615034e62f2d4d522e1))
(br 148
(br 88 (k 6 12 0x4f41b432106aac2afa25a49a6a7b590b46985392aaf779861c661abc9747996551864d95e14db471a5a08fde9555e7d) (br 80 (k 6 11 0xed0413684a1eb0c20986871593687a9b0fb22c8b9f6d34ec39438459c5861b4810e5365518e2a3554f52d2a84a2db2d4d47a2daaccb463cf53536b84254810e229674ace156d534aa1e84aa5) (k 8 18 0x24e3d987590c4369f4a521427c8f24c6b4bd5e0ef579552a0c90225a552146d394fa254186af1feaa2f2aad649596889e969a55529c5490c3b6ab22150e3e94a14693a1c22caa1e8fa27d0aaf0ab2a946369ca27ce542902c30aaa538904176959cb1349d363e897394ef43cbf29cb36194d08f2dceb2d528fb020a7c574291aaf117579762bdf6659f42082797e8f22cfa46902c329a0fe9f1f6699d469ce65aa5389241da8539482168719de852ec719b4e53e82ba5f1349c8d2aac2afa9eb0c2a90a63db4369ca7d408e44a8da1e86d4090f14a752ecb6a5a2a90a4095e5291a7124857a14811cb84579c2518af25a9a8daa3394fa097bed172aabc5d9f4e14a87d4684a88753954853950259)))
(br 156
(br 44
(k 8 17 0x27ab1baa6a72a349515e43ada5f8a39d832d0761a8c8d938deb235553626394ba1de71abd134a85558696a8c7344c58d3f12a18987553b54d1a679db6ea96abd627d0ab3e96d4a83f9967d25d62550b1234e50f4855787d163174ce262aa769f48d2c587590bb799de639172064bc6c38e0e77a2f632aa9a9dbbd2c76d618ef20e779c679a6691a2ec3ac8b328c5553561a828b87b3cddaaf9d85fa7cb30a32cdc625ec3ada3f5522e7693479dac79cfe4e17ec35051711771ab7551c6add3427e2f2d1873d4ce2691063c5ca7439174cd221557792e910b4488e64b95487a7b6d61a8428c0d3084a1e8aa3b44b92a614286126a5d471aaa5aa31177792a973e8874f4bf31c719de819e6af254970d64395e4baec79996b31554f58699a8d221544f9764bb0d1727a9accca7509754cc256c329dde79cf51ae1)
(br 20 (k 8 18 0x7198e659a67983590e428fa4f4da9f1a696a8c4291e45c8f3a8faaf2cef2910fa45cc32b68fd5441e8eaaab72d0d65992a90bb48fcd44be9e76cf456ced1fa1e27ca69f4b30aaa5128ef4a955909339ede46194747e2e7687d216da9e886c9d3b22ead98699c4d3dbcf04aa90f4869a9aa7b49489242ac7b5189f2ccaf2acbf458550d47d0fc1fa866b13cbaa5a9eafc76a6653d2f3b53330c7a0a85a18676dd4faa32cd221864f966910967d4284f1ac5d522bf065baa66a31f4246ea2aa3d4a0c6910aaa52bd2a1566d13f34d3e638755f86d1d51e439760fac3499660f55e911554f5bd488aaa46b2246da851c9c444d271bd221742ee2e999c54a2667127a8ba6a6d175c25386d24447a1e519de71618871c4451345d1844cd221e94e309d472a1) (br 80 (k 7 11 0x1dec321e46a6c871174ce260de499389e954612346d61a44244e2268da26c8722e99a44c3d888b590912a88a268ba3887127a9a9b48d17492e10b73092a30ce22ea94ac891248aa26c9121eda0e2497094a19) (br 88 (k 6 12 0x96de546699f4699e6135461de5547996910aaa5a9e88bd54ed4b77a1543d236da91bc9255921a9eea43bc779e7270aa36b0d2234cfb49) (br 72 (br 164 (k 5 8 0x14d4f45f93e1e6c357b8c35b1ccb34c9a8a3aaa7aef) (br 212 (k 5 10 0x11756444d868fa2ea7d543ccefada3f354f42560e8fa7aed20ea3a1a76a7b79) (br 224 (k 7 15 0xaac9ce14ec535c6a3a67132aaef092468ea26c353d06a30c571bc5fa94923a8da0907d3b4698e4619daa0a8c09ba935556423b67a4992a44d6613d61de51702d155868b9f541578ed529c41e8ea9986191a99de5b12489a1862485b75134fa3684a30e7a19) (k 8 20 0x12d614435868b9da26dd438eab210352a91a3a8db3d14ab1a7e2ab4a4b70a48d2d4bd5b146edba8ef4a871b1b55909339e9245552d3ea82768e33bcd303d215863e9da30ced1ca8eea43535556424cced30e7a0352d0d46d154a35d9262ed2a10e49afcef43d660ef48d1b41d0f38eeaaca7ac3071b0c720a8421c7752545a2a9f48b45d415791706a1681ac34cced529c42489f22e1c67b15d86458af15e853786b2554a490a51a85a4592a25483a94aa711168ba66751b6f237a491547514a1085a368aa71254c21d46d02a1085a2a92a529667176a82092f21977589a7a1964f9084a0933e94a468c21683a1e89b750948d9b5460fa9f29461a4d7e43864aaa7a565992cdda4b5214f6f3d9)))) (k 7 15 0x851b4751c64925456449169c228c6734caf25ae1184839ca6d09f899663597e5783fa7c751147b518bf2ccaf2ad1648490cd51a493e84b15ca6ada391755b55996aaae115e359550a2bc579f52a1ac5518e57a3c479f4969e62aa554a71))))))
(br 44 (br 180 (k 5 9 0x5054d435350a32152f7785192e4fa44b15f8ed505334bd55acb0ca795593838962c8d36b2af) (br 188 (k 7 13 0x488fa4f5c3234cc1f676a7cbc5552353dde86955435c7272825543ceab4954483825779e74d2930d9393f544a5aa2d8a7f4d50646554aad255197897a9e799df5155c97a6f3f9e93d999374345d9ca38d3d50472cccfb3b52253d333eced398812c4fb130fa42876a2ed6a7d4129f774bd2258abe5b59) (br 204 (k 6 13 0x3cce322ec313786933a6a6ae11467988ba447d26a7f271275461a728ba84ac690a72a93270aa42b1a72cce9aa092744da928e999636d10d70e465a24503147d2cb53330e7b59) (br 212 (k 7 14 0xc3146b11f491a368bac65553593a444d4fa236a0a2ec6cec9e9ca9ad3d2748abc49eeacaae2c6aa227685cbd27aa9dab69511b58d9e848dd46d9ab8449c76d461aa09ca1de8f9da659e7270e351e4f4140eaa4bc3bcf331dc28990a61cfc9f9138fd5c91e3470987519e8810ed3690242b847d29e76a443ea2e2da97d3d22245c2af0a753eaab6c9c38d065b59) (br 220 (k 6 11 0x46d3358d22534fac311b4ce7a8688ddd46d9ab845b72f270a4c9d571cb33a694da8a825461a58d1334caf5467a4f591322e149e5b59) (k 8 22 0x30c51ac410f095869da8d627d22e7796d5c69e43ec6435556958d2eaaaafa4d4fe4e9105503425634fa0e3d8ba2ce9cadeb4b4f49d22af027a2d0751a328ea408fae8984a1ba975488719dec72ecaf196912a8a13b47a2ab917050a36876b22b8dd77a27b635d51b2bcba95f71c688fbed1b43c50a7aef3ccc690a63a06a2e103b4e6a1234850fb39a04b18982ee26519c4b13e8c72fd473bc51c9cb327e728ed968ed9393d9df645b65a9ea85494887191749ce35f93f839df4d29aa0aa30d0e39392fb1a069fd549faa25fcf5864fd8d5d445ce25c7b222eef3ccfbc89758694756edb2d2c658e6631e7ec0b1a0fb2a9da9196cf47db4a9faeb491953b54351709411db2d5248b8920ae97bed1730d223a891428c6aa34d4b4fa28c874353d2151a7109eb0d1738b84488aa1eb22a4ac55f59)))))) (k 7 19 0xcb4b9167d1b4798ea8529a8d05356d472ecf3554e5045c9eea72cd54d51a7a5550d4f6423ccef2673d3591f45d0f3ccef3943bd868bd5445cf57e294af49d2a910e390a7a22cd3214913582aa7e33a44ab26c9722cd30a54f522f35f89b2e8bb1f4912152a810da309224d65e4bcba244a5908915183691a2eb84919e92aa11de799964d8e51022a91a91618550fb4880a751948d2555eb1))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x400010001004000400000000000000000000000, 0x401d4049484000000000000000000000000) :=
(br 148
(br 112 (k 8 17 0xf24a96adb2c693133499773b1065daac53906bfa728797631c77bac7797caf2dd2629c7f2ec9343abe16a99a4c752ee7611f212fe2e41cef38cbb127aaa7287976b70811e6425fc5cf62ed0f242b397f17133499773b19ddc29cb54ccfb498c64ac832ed5629c7da4cab14fbf6d90f4e56e0fa96d3d5d2d53316e65becae12a5096a9316b3b05749a3e5d94edb16ab7108711b47d2544aa969ea848797641a04c1464999f6791a657964f7530a33e87107a3fe45193ca7a232c89e52a5a85192e952c94b644b52553d509829f0a719455408bb31c932bc65388f238ca70f2bb4f542518bb1fd6ac3) (br 82 (k 7 14 0x10738c99074aeca738e9ec31076397e779a65d94b4cd1b34c4cabcbb71cec2d45538a960e342ce2a4d2d21249d218539041e456d908e24a9b1749544a8f42085238cb4f21c4293a532eb1d6779a671a7327) (br 182 (k 8 15 0x24e265d60e24693235105866d0e2208ca589332d090a04e9304b1265d6284992c43d162656195f5d12e30ceb5d98236cb1484a38b14fa732d328e9104b13acc11c12ca3290996ba7d0fa264b11324f962609f4af03ea647f2c4b28cd74ca2521e4cc87b0e761de2848d63b0e9e1c474a428114e4d996b17583ed9c3896250a6f2126edb3a64e1b6909d27d3042c812748923cac55e5515d3ec4f98258d3c995784f97e5890e90c1d0b46cef1f7171214acbf36d3d38982589324f4b227dd35d75a4e95) (k 7 16 0x3bcbf06d9577a5aabc38d5f631166084861e77a2fbd2aa5a53ce9466ba128fb36d6a328e343ec6c3132518ca2c4e95aa5a3043c90238982552fd2d0b274d743896260aba751622487238982b5debac5f5395577a23edb5a8d4d554d96ad327092589824c88cd74ae9f4b52c4c12655eb188d33ad496ac2b227d13e469c6a79620a84a1a904c2853c3d379ed8d861f67d41d85645434f5d64dd6941e4f81))))
(br 158
(br 92 (k 8 16 0xd674967956189f25e9e5ad4f30d1627e66ae9e40c519064e91253baea3438ca72c4dabaa643c9225086e37838baeba708b13cd0b38e9e1430b1fc77ac463b8d861e64f9e4592c45b9946d2854e284b118647e9e9114848aaaeb53c71a09544689d9b53223471162912a85453a3e34caf718fe49862574f238d4115e50a9caa2506d51e9e53caa5cdb50a46b46dcd0966647d99466ba20ea7a3a8ba08779a6b1266a0b8ca08f299a4cde1e438d5d3c942c708ba79c2a32baa0abd4e75) (k 8 18 0xea2c8d298d6b164bb4885a20bac1652a5a94153cb548abc154c1184a11b72a32b0c29691105d616a915788da4587a9266a59751b4b528495a8b84276619c31b52eeaccdb45885da44ae8cab12356d618999877d0da7356b7106d257636d9d8c092faea04ae84a5aa54917096d08d09732246e3d57258103220902b56963b192e2d09b165702cc97d6474a122c3322e1ae8e136823e359f655cabac99cec13e50e54aac313b30eeb6da49e407932dd51917161d2f0d5c569585cc865715a5129b43f865588da8cad63a9d8c31625ac753b48a6453d63618711e5d65788fdd5cd715b558585554909b5a58e91b4cd2115e75d74484ab75096dae9))
(br 88
(br 142 (k 7 17 0x61493751b4c0a82b0aa22446d5b5515ce642a2655c8aa79216999338fba436b4a61561286ea5d5856944a1f6af22d2a5a8ef74da4616eab685b5855a587a3ab699a9f9115fa9284b98f856ed6c3a9f755056d86a873914e7795b52faa30f7a5a96755f4ab6ac319) (br 117 (br 92 (k 6 11 0x4c9a66d0da24a44458da489341eeea369742e8da7d08b3d8ba3bca7519d2751323689334c8d188290a7519f4f26529a51d2158d6f544e347d0b3d9d255) (k 8 19 0x751943a52a329246d20439057d24a4e652a368ea5917e7909f2a84a3685f8fe579774713e53d8c5f91641d1f579075d89b2b74812965554c8519822a84b493c82c9323ce442aaea3cd26727d163184811b475266290e4658ba790aa3c84a3696a7da482ecfb6323e9989b2b555d222e83964799cf4414881748a393e18e565dba42a95e518db390a4fa4cea45a8daba8b21482bc875d9f72a4c8f2192ea368bb155d223ead9916668e596a4bad240909b32c6dc8a92499c8c155532154608cb2ad24993c83e9023c954336d6040927b1e443b2ca3a481ad851f1653247ca0ad2a4d1d339ca442a8da32caa96522556da244521c9472fcaf22d6d0fa9f08b31cad5574b0241)) (br 147 (k 7 16 0x2c8f28bd2457ba4524b250ac2524253c9323bccb36dd228c6d2564fa8ee90a499d49f44e436d24ca9692a27d391e4e92a8336d6040b2630844d5548f0aa79a48b54ca729106598c21489751b6da3e9a51b7b20489a1b5a50f4b5aa865a456d1487213e51916579f56d74b02410af6da0e2bd176990f51d5b47dde28cbf2bdc6b9) (k 8 20 0x15141d4747cfb2daa493290b8c369193a4aa5a895a1e652d2a4aaab50fa2edd22ee323c9572a3a519163748528c9327dd48749f458c596a4fa46c648210fb1d1d6f12e5fa0f0b4cd221e70241ca72bcbf2728bbbc65b6b0c4bd1736cbf0afa8a8eef146e3a79a6b90b496a96a73193a4993e8791f6aba1e51a429696a7d5781de6d9767d1248d57ba4524fa594e519267523bc55e8ebda3e51a42afb68591965184f9f55ee9209191e44b632a4a1e3c89915519094b2aa8ef41e727d2323a429265193eea43ea1e1f48d8c9045797e77db58617e77a1f475bc839df0b21e83ccc4863e3bcd3a3abc41e6619719266169b48b023ec7536c71abc8b0bf619de971ded328d733b))))
(br 168 (br 93 (k 7 12 0x8f9c486a944355b24c74e1304285c252d2f36c950aa5292aa10fa619c2c124d24709cd8e875a76619547507aa5a49e45d6923c89d9d670d24aa1a9494ed814a96470942608b238473691d60727d0fa79578389f5861dec3508eb2bd033ccc32854ae9) (k 8 18 0x43c3cd0393a1e7da5e749273a53f29674c0d2f46c9794d95bbcf343d3723a95bee8ea70389f5d6578eb3ccd35284cce259bad723acc732cf321e9e2d5c24e5555a4b98e859baca50559dae497d8c6a6725cc745ab85263ed1b54d631de799466dacd3753c7c4ce4e183952d5867587d284b2d49332d4a15283c94a53ceb34cea1ce541e4a56f4751b546459a67d0da96aeb415c829c0e23126a96ea2eb322952d6144a328dab94c8593acc10e28e86d3ea66d249cc30793ebac1e52e4596a38942a514f4b895dd46d51ae5d30b13734c2963eada6f712b71d7247dd8572c2a1aaa8b58da2aa8218f4f47cfb30d4112ae7522847904aa5157120e25057250c7cc2f055b0309c54a709415ccaca7a82b5ea42a92a52d54d494b0d9c975255a51b425296d20aa1a8791252b950a74ccc33c90250a943c8ca46ae692e3)) (br 164 (k 0 0 0x0) (br 58 (k 8 18 0x1612c3a54b54d1c35d14e8b8b8a0eb0ea48fa16b0a4ea6a83991bdb0aaaa0e0490e94aa2576151d4d1c6b7ab63ee1755968ccab699a3e8c9234f181c8a82cc922aabad3baeae46967769075a5cc7171505618ea76bb2a84cd418ea76bb1e85dd55415853396ba443e76b19d68e88d0fb36d8e5195eb91845ca84c10af5c9d2b49828ce0c74a323accba3dbc779f665a675b5391d053c84db2a84a36ae438a3a7094e575555c9248e972d4b32591551c3856451d9c95ddcb327932369172e94663e077ef4a5154e1474e241d1f51d3348982508f2384b3393224a8f22c9831907d7593647e3ae95d826ce128c8b2baaf0e4e27d1c22a872a0b04a12eaa0c74574e2a514a4688b2a8dab9142c8a3a0a3a78844d044e1332b08a4cce5572791c369465c7a1) (k 7 14 0x5f63e99e748fa66bea828ee142ee3f5538861a94cead31d508550d4baad31d13338a3e75a3aa5c88a7b1246a3aa0c7c52942e314f45eeaa0d1f5339061a848d2a8bb0ca79284fa46d2742d3347e3ae90ca3c8a11c48f94f396654a42c931652299)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x4000000010001004000440000000000000000000000, 0x4000401d4049484000000000000000000000000) :=
(br 116 (k 7 15 0x4f5590ca8a5422ed591c9592084dd6551249d451061a269ba4f51509842ed620ab29ac8a2952147594244cf34aab2949c44f56238a6444ceb3a8fe5d8a895475a269ba2e751b5624ce04105769484231b0b24e75d45293887f24c854a532a5) (br 76 (k 7 13 0x14a7f2f23fc749ed641685998e712054a18e57b6ccb48bb45e4323688fde429488cb2fe3ab1079de6a2c8883a0844c73796a444ef2611759fac6a8cf4b18e8b4c752bc082c63a6da5e9392733ac6219177948c2c7d876926eb3ed4b29) (k 8 16 0x1c4769265da929130438a842d065de522508da60954b123e53962a89f458d644f51f50d22529517086da8691385da5396247cbb3b45294e769c2a1144528611d47dbb5c23b5868112f709dac123e47cea911863ad2748ac6921631f51c4abb49e9621c4b176ce6b24905550b122bcc250d2760902388a129cc12483f9c4af2c4c10c90b09250982db0fa4595e2490a1548b2bce260bac124c12069690aa2fb0e240982197090f49d1f44c609c25090a23e87d8c8b2bce2eb32c38a425798258beeb215e71063aeced38924812854a1b6579c4612041c5d67d8622aaa257982e10e257983591cca51d)))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x4000000010001004000400000040000000000000000, 0x4000401d4049484040000000000000000000000) :=
(br 113 (br 148 (k 7 19 0x61abcd32a3491245393e5296620c4b27c673e89f2947d08818dc23ede52a18779084610e55a2947d1483e896e15b49556c28c9f7096e6994a50c673ee4453dc24bd176958d52ec43edc47dd445bd648249d3b24f59a49e42bc7d12d539f6a334dc22dd2728cd3ac964568522b4b2116e12954669a04898793e87dac9797081e45d70de5591cb041e43bd272cabd51304fa99) (br 158 (k 6 13 0xa8c751330d8111625e879664598f4f3ad4e22d86b9081d463a29e61d4497a3f795ca6434e5a8fa1f590a72648b30d726089930d2339) (br 58 (k 7 18 0xa73ec910a745c7223a31b022a874a50c6c092d52ab453ae4f20a7238a6358eeb9144911848124de443d278e9c20fb45ef2c6cb5738911d2943a49cd30888f34c5220b22e481dca72497b174521c923795c896ae54dc6d64708a75ca2e29d8d45eb2595a42b6f2ac88b049a186aa75c88b94f7970872288a7155592c8c2385821731718523391028d8f26087934d1b3062e4eed6459374edf64ef9349) (br 48 (k 7 14 0x21e916194eb698230c7d14e3eb8455186ad0a3568fa79a94f3796a4bcb1a7092429d1730dc2254aa2f2c31671725522474e11f428dc3393c964186b68e6f260b2229e4aa44b369122799c238445dc248de4b2049619f691272e11c8a5645793c8a5e4870986595b4491e4a5a8d24d4ac224e9ba27798e94a99) (k 8 18 0xc314f4f3cde48e94a3ed8461a9e41144618f3494e4a789218af2e10a32bd4e7d98670a929c964a4a72c11274bca5476f29918629e7d9a661ae712b48f2609329c84c9726713f6309f9c95a5ccb44e586ac9f63c87970893a3ac33ecb229d7224f1d535394cabc3e8592054e1deaf10c794c92d7da8c93a721c33949d2d8b92d7db4c386724cb06f23908ba432f25f5142cc35c85cde5c2409820fa0e95a1f5c3793cad254533b530ac4ac21465c9a779276e114459245c9304995a430c5548479306f209190a3f7970b23391ce84248f2bc8a22c8e1a4a7260897de5338d))))) (br 133 (k 8 16 0x49905791fc498fe711444917e56a9e5911d5fac24da9e990ff4917ee91a65fd861e4faa784b50f48a3b793a53210f25d722cad274b0c36cd32def274a64fe2643ca3696a8d4e390fb4885970927a8831d4e49de4f22277906a9129532475d26114e4752dc088fd04bf8e6c353ca7a9d7227eb1aa31d604d38ba1fef6a7ae53225c5fa0ea374cf461a9e7d8eb539211e4a753cfb22dc21e4713e8bc9f5332912741d364b94a4f85ba9431d83bca371d0eb49d8e51ae461204949293cb854e12147d274a5d679a2c6da5e9e0f274a949b07926c71bcad31d18e69a9eb91a6e17d831d167dae481184e9a092275) (br 83 (k 8 18 0x1f71f24e558b7a39951dc7dd1dc274902565494e582751b6115214dcea3851d49cc3a3d6c1f67796f793c8e19c9d24c927474c3ad98429655b1e0687a36799f63ccfb8fd446196643c95a868ba3eaf22d634b4e9264c175860bacc38d82dd493c9d24c982eb4ae0e156e17d85b9e45e4f2e11f4996dca41e74f061ddd4f779365bbad722e7023225bae4794a4821de799e41049912579a8872b93a63a4fc47e7e9cd0c75adeb33d) (k 8 14 0x22eeb5653b1d68b27239ab2c30e2309022c917a91b675936609f46193e30cfb1f4b23ed1725cb727cf2e10f2309c274a94418c22fc9b3ea644c87d384b9264fea49793ec75d3c9c96e9dc5c723ac3db8470964c1204990818b9824c9fe52264eb252fb5047f9e85c9fc99524a7a2e390d37d9164c87d304993fca44a5f65ca82244b94c8993fcf4ae44c79d3c489e62ca3b41276899f645a828ea4c7592252a64c21d6992a68ebec97aa71727b4116e23a614f6824a62e7f3596725c3c972fb22c2fd7341083378e13aca5244b98b9fceb1f))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_3 : ClosedState 0 238 (0x4000000010001004000400000000000000000000000, 0x4000401d4049484040000040000000000000000) :=
(br 82
(br 116 (k 6 9 0x204711464588b13777b0d761e4991354f510f33ec8b5d97e2ed4e7521653875a9c8b5d97e6343d284992058629c932545d1d471265f729) (br 92 (k 7 12 0x3bc1fc3d4c8314b4fa3cc2c268a2134fa1e8aa3ca4c18679a88a3146399348b3eb8c0bd8ea70a31f48b718459e52618e4b56e3c8aa87a2c7d8583d91ec7539d40935f98624ebf229e45f8323c9d4990627d5184910e499e486a3e7d9c49963861954311c22a96eae914249f4a12652eed) (br 76 (k 8 17 0x832b4f314207f5692279a3b798598423b7923b1f30a4c50b2203d694ad20dde86d455dbcb8c5e591284c24ba9ca8b1aae85d49ca8b1ac8af235dd55d2a23d859c631d4e4d0799064887b2d47ef2ed050dd471a88a8dd6f25474a2f351c68a7969dba920e798d2985c63cce3a894e29e9395ca89a6939ec93cbddb391754b43d76d64188c2545c68594e768c692b30e736d17924c83284f22692a1d5447a564a71072f3b74a3bd0b20c4994ead969792f27918e34c7d3c9c6bb29) (br 60 (br 148 (k 8 13 0x28c710a73d94624cbb3ed173b4e24513e4587438df64597449f7a8d8deb4e723acd3908713b549a89211764fa547720ca11744a90671d2954386422b4c39c84113bbca92ad1d68b986bf186a1c6aa215bbd4e5215445d9744f8d64192a7b2a8f4106c32168da9ca795a63bedde44d1b3bd0b26e97beea641d3726ee346cfb8b90746cfb14383c2e432d236a89896d59da5b622dee21de9541c9d986ad1f6f238c9db4d4242c42e9e9dbbc63bec9d8aad338887cee935d) (br 172 (k 6 11 0x1f6a7a2f470c4de65a8ea72dab8c4851d2425f9423dbc8a1c6c7cd2b1a5de2e0e2b749c413845d9865ba8591968bab1a969c672724938f4c4dd56d15692ed) (br 156 (k 7 16 0x4f97f792f36f6344959e2e28693de56f6469e3e986e31c6a716e26f5f5ad3b3db5ac493e1a65bb5b171f4a797c7c5385b8321ea847130d445391f4a91f5688fbad1b40c8330cf334cbf388713e87d0a3718ee2dd4e3e95b791487134cc3c883e83a28dd44195a148f45557692ed) (k 8 15 0x1557561ad6aed447527e9392730d0d3fb066c58db692fa889f1cd7b6c5912aabaed0e342c7da7aba618819d6ad3ccb7538459f70b24c7d8d63e96622e952cc7d3b88b5687d83aec5b855568ce228faa70a1569e64b63a3eb8cc212a56aed5b544bf24c1f72f27e5a8eb8d0b0a1064aac6aba9694b4bc52188b72889524a9cea151526ea2ab4b272932f06b11cfb4a9423e8c72fce2a8cb51f76de43ee765d5d6938ea2bf2724e86cbc93954c3575da0fb4f30cd6d747996e24a9c3ace340ea2569e689a4e42c9329c79b8e5a5d5a58e9842b5162b5f6385273ad4e752921f7035c489d765a8fbb6f389)))) (k 8 18 0x718d35edda86cec8f94e69ddabda1b272769389a25f5da89750f455575dae12ba26ce3bc92a256a276a84bc94e3e92a09b22c6b1dc7a4106196a5502116aea5a7d15d4b7126359d614ed1f75212a39ced27242e1a48550f52dc88b7254521d4bbbca04920ad30cb41f4c2e08af1fcc74ad74578955d9543b4aa2a28d95e95486ba1f669bb4af96924e215b2d1244a8811f46392e45a549290d744a8ba3a8f4388ba2545d1495543290754087525a0a52d1e8aa811c27d949da288149da5538d6422cfb8588f285797197623cbb254ea9112a698a49f4921e669c7d5b30c3e8a32dd1b2acb33cc59aed2a47bb43ad21ae849969862a95d69ca4e2544a738c5d92e6198e698d338ca4388654238c752ec698e238d2a59bb52339)))))
(br 74
(br 116 (k 6 13 0x96ca45dac410e4d9d75125f795d853a1f5151d623ae163ad1349ca9962af94954545623ae042f2c8cb54b948eb590afa396226c873acb1156171d) (br 76 (k 7 13 0x31c75a8c0e6592488a288e2af0a32bcb238d740d096db4e394857db5623d129759294bd5e79182ae871ef67296849cb40d1e4c1948af1e5da2ba968c5627d0af1f48b5884bea2e329c30c2c6bd3f606a33d0611f55eb1bcab22c65b1d) (br 148 (k 8 15 0x182299389f18229898491822eedab118414916a11167175847ac46112671579272b2eb162af2c890bac90d65271b6acabcf225e85a92611c4a11796448f1c55e53942a89e4b1a969caa259709547d24e578b220e8ba73131f73b20e8bbac4dc529c9d69da6c8bacf27b689cea5d91f5b51de4de2e90de43cdc48ba0e9d93791accb475ace8991b5450f9d87598e6d9c4c1286723acafa49130e277abcb22bd493c9791c4a120422d8925f0e7914643d4f6392f630e2af30551272a48ebb192e1c55ea8965c35d) (br 60 (k 8 20 0x9e8e26852f3088fa7b7576aa2e10ea915b5910ebca8a79392f27d5ec08a78e90b27d754755d3e90b14e49a5e85b8470aa76d0fb29eea96c74499f4c2153d0c7c9fcbc4853fd88551c78a487431d116916043eca74bdc2c0f543864297922c0e9470b035d1228594ec0cb67a4bc50dc2b6ce46565f3d23f5d15e2bd223eb032d768fb22ceb29ca7b0638d3d1889e8c4a21443a2bc523ed0b1e93d48490e84510874a0db2f95f2faeb8442cbb32c7a24a44eb7909da2e8fa7aebca95e15e4fdd7750f4a8cb63a4b4ed1851d3e92224673c91da3aaa21f4911dae123e3e87a3b5c35103d70b2a752ea1e975308510a4491147d8f4eb1dbce24476f24994e07b7970b12d291d24e91968716449391319d375bcb5da0709f753244eb27e3e97cfc53942c8ce4778fb44ca75bcb51d9ed64308ea76875bb64e3b55d3e8edac92349) (br 164 (k 6 15 0x2da7f26d0b58bac26d62af0eb2bcc11845790260d64411f56235aacb7ab1a0a2f27216e1085a4e911f492751394ac414bdd63e95e575c24be4f5118e758fe5d8b15795d0faa120492ed) (k 8 17 0xa73ed414b5a5058af238943272de5a70bb4d29c27512f4dd2b9fa1e29cef15e60ade5b3d2a247d5135293389da6f47f2ed6218542093bac7f1263eb138c3086d96563510b238abaedb680f33bd5e59589436d168bb1a571a3e751a55e4bccb64e52e864dbb4d0b0676816955275b4309255b3b6f20552cb8cedd4ac445a273d488714b59111f60d5b5d52d694b225cbb1f43d50ac53dac82c8c2b11c49b11777a869d88fac47556ced939363b4e29109126dda60d641229c93af28fab6612bb510ab53cf438922ed7088b122309c260b8c930e130a9c488aa979c2124eae4c7c0cb31dc651a5b2750c9b488915b4c22ea910c461575c2ed0539db2f4adc2accf45339))))))
(br 34
(br 76 (k 0 0 0x0) (br 58 (k 8 17 0x55636b28e88230964510a42a862713a445d27758522da1e096af4993e4788f639a628cd30e4da10b4190e2c91ea31168b9da85a4c4798e22caf23caa53ebaa714f6394657a7cf2b90da1e84bbac719765ba4f1757475a9caa22f593b6260f236a9e3a21c53cb4969044190e4b8279fc6725c87539294e4949e62e551da3d7091707aa334d72a1093d650e14e2b5164b955d618279014a3c772fc1d2ab1a1ed655e27b596a5895a4e9c08593a4822bca334d72b11625392e508b11c4b2182590c8720e4b1144c11895915e712481c55e69955727d) (k 8 22 0x16ea734d0b09f174b76389357bb445b8c5c8a712e69b0c2ecd3bcab2e112f70a3a1872d43eb230f925c8b99c9d33d3c8c3304e90cb3a5869d874996c3898c3304e9759e45398621c7f478bae194a845c820e779fc5b5d927878b24fa3c9393ea732c7317e47a1ceb10ea111eb93cac42ed272bc974788f25ceda8a52538d32ed296589332c6721c8b15e3fa26939164fa3c57a9d6228894aa29f708eabb421d4e47927290964992747ac58225cb10972ed972954425c9394b05422bc9734d727d16d5748b53c45ced131d24b9e665982c3475427098434c69c7c458c23fa9f0b06f3bc9f6187f20c8b70aed42096ca5514faecd33e824c8f949f55e7111607258ae529144c11d2a1368bb18689a4c1fd265096476ae4e2ad)))
(br 26
(br 76 (k 0 0 0x0) (br 58 (k 7 19 0x718e347e9e8ba44c11b40af71ab775486f29e88f32c9b5d91f545594f4e2769c2538c4a45515882bcbb4d99693a44489027d1da1e922e1a4924509a5004e10e2490c41c9b6b29c9644788f15e7f589a663850892c734c393687a47c4f9f63e916e30e41a68f458fb0b08b859c522b90da1e8a72b49f285c20e44925cc13eca41b56238853a04a134ab18e8bbac972e9) (br 72 (k 8 21 0xd35c875996699163e8421cce5492e63eb109f32d6223ccb0baad1b1725a5243bdbc8021863967541048d3d487d10ac67232d390af34e72a793e65ac4b25cb8c47ccb2b604b52b19c8c332cb12caec27d721c8b30b23a61a3e3ed175056217e8fa1e579de4f91eb11c572b4ed427cef588e347cbc88fde47dd4972b19ce84292b12cb422c6720298b2bf3d91eb15c934164bb0cb2cac6726113fd2a5a5d5791851f2c55d22e733d) (k 8 15 0xb10fe41ba53908b23c932908474a5229162b91514a4924e425cbb6598329508bcb22699423910562288768fe9734d727d11e3f96259061aecc774a722c8c78e8974850f142708e4fa610a726d62a89da7087f34cc10e15d8b1878b133926523b5512c4285c32914e58ad3592c861aec9394243a9c8b27a94b1dd2810fe8e9d64598627c97134391762e5390852945ac42ca5214b041fdd22ca84daad1294f9a65797211336c5d948b274aed0b50826ca19eaec3eca4593b50271))))
(br 10
(br 76 (k 0 0 0x0) (br 42 (br 116 (k 5 10 0x750cb3a91e5d95eb1176588eaa11845894e26ca129d0f5d8bb4592963a042529b1d6a15d95e71) (br 92 (k 7 13 0x18e8f1fc6d34c3691e9f1a627aa89da412c46d56a2c29c3958a5ca111e3f9a65087b4b9f46987b0e4b18f8c39e94f3ecc3858db30c6db1dda2ac5f9de9f7191f38c4b91eed1873d2e88f9c6b1186a0cf4393b55a911de698e609a911d4fb1f616245da71) (br 148 (k 6 14 0x4845249104594b4eab102936a841646150db456542712b28993681097285022e982308e2578c156b84bc8c12088b25cc2709422bce223caf1c88f25cb27d) (br 156 (k 8 22 0x5e54934cfab1144750e3bc9621628f5d9da38d1f4f4ed568ed26a44c10e3bc89f1852f8faa29e962a11a608f32d62e347c4d3b53d48833dd53d709820e35f99691308911fcb7304da11f5889a30e7a575da9127cc15688f384ea2b4913886117658b0d42590ed0d4b8d628fa7a768bf3096522244e2090595895a5453d509c2284e21923e1346b184752c808f8b9863ede4cb2b5223913461305c6122ac9651f22e7a35a23c771f4ad2ca4471305da2913d3b447a7a2f93d3b93d4d8a47693423dda26a7a5922e61d25223b4e2368915453d2c54249) (k 7 14 0x3fac461a4e26dd6ae877208721ec6726a4461a4e0e52226a0448a4e6090275384408eb513b4758eb4888ba83756f5519384b942eb3a9c21f4ad7686052da3ac43ad6296b8c3ee3aa0c7c2e32d488da3a8913895aed0ed29e5a87cf6b20a175ced410e1655d69dcbd372ead89a648c9c8f9276b5b15054d1c71dba8da4f7023b4b12047196d66f22c4ed054579b6a05863e8a17592748d26d259))))) (k 8 15 0x1d61ca444d829489dae10a72b49f285c2248da304b1284191c4491b6b2590e345ced4895aac8153bade52d719da910c4fa2a21c8e27d3842c4fa509846d2c80ed47dd4e126c520a6923b4e29124ce431dda62439175c6588c48fe51164698a3510e4da0eee31164891e79ac49228cef1fcd30ed1da8fc487242ced38a46ea23c3b7121c8ed38a44a11eae42dc5ba6c3d709425696238471284b1164384c23915e93b52ac864c13e8db2907a38ab229d2d2c63a1b43d31d72e9)))
(br 42
(br 116
(k 7 11 0x27a499e471284b14a45097211d85cf50226cab30cbf58887d665297077a5f1d4d89b21d07898a129dd608f5095655c6741d36ef25ca761aec9e8619d68ecf57649c4791695875e5542bba88bccb50f49cad0f656db652c715a4592e9492638962af)
(br 92
(br 56 (k 6 9 0x508fa7d9167515e63d44a0cf422cea3ec7da88c353d419ec2c3f9260ae798fe9f3c8fa31c9f2ad22ed) (k 8 16 0x13d1064592ea7116e31fc390c725e1622dc6ae89f22cf323c14d163f91ead11e16e2eb8d26af1e661a5dda1c63b4a78f90b44e5a29caf34e5f7925e8fa1f599e8ed42ce3116a724c9a7905392e8b759a60a68b24c8f0f345d7e779f661a5c45b4cf2b10825b8523cc53adc933c9471b6759e6ed0bf498fe4193e45c7c3ed264194e1fd3645b8d5e27c6f3ec8b23c4192647a9c4190b479361069b208b2ad6387d91655a4c8f26d0b69857a2c7f1f68f34d62750d32c51e3396e2e847c5ca73cceaa10f62995e3f90b1e67d91e5595eed4b90b699f430d0b9e872116879fc97588c725dda1a627dc68fa16b11162bcfa750af27d1643c9731d873d18e49d5e4fbb4f61eca79173d0fa7dc7cafa4e4b93eed3381ca7a3ac2c42db67dac421e9b42db661bb51e91))
(br 148
(br 112 (k 7 17 0x45982a70db1054e5ba5c5ed6f58cc755d0fd2afa6177a6b45d14e75b49895665a25677a0ea89e4414f6ba19c7f30e33a5cd30ba40a2ef2a11763f8f2576a2968eb2ec539e52d45879609f4af0b215e5b9de9327ce21c9821d542ad) (k 8 16 0x22c7f89a42293ac0a4bb509c46d9422096444c3916542613046da4e49e422849724c9f2dc738989727d5e36d51759e414ec8d5d213acf236ac493a762852b899368113e538b6ac6c320e53bac77a0f135d879196a14b82c8ef49cf28f1ec479363bc9b499c55e049bca9250ef4b10fe58d741277a1912e5389329d627960871216a89dec32436d1768d9164b90f57cec3f996459423c8e25e4a160bafa27d061508920eb148b2a1368a160962408c11b4611253930ab6d44a392e57c84389032d164fba91da45ce341c60969a5a5a4b58eef0c177c3d8607960916e334e4e4b56352d2748414b62c789823ca71f549de8a44125a3396449d1e4e4bccb55a3e9e43ead29cb0449af2969c447937a55783d8329b32c8b8a65389f458cb5897953e5e1c586a13b5d759))
(br 60
(br 164 (k 6 12 0x63cec45d2b4bd794872a76bac6191f42cfa8b9db2712b7590b45e4e30d27a88af4ecc3575db6d12b4bdd647e4e38cbb135865d5db5910b619d60c358b8d0b47e4e2b47b4e50d268ea91) (br 156 (k 7 12 0x8ba3e2b49f47e4f7927693f04769c4538915893b44d278f89a29cb1484c23a90f3aca11c6a3bd0bc942e35888ba76b18f91f3093b49cc3769ad6757da8db42fd3e3892e27c713e96e5e44d25f1f5453d50b841d71fc8b2e1f4c350b06ad836a5b911c5da1db916167b59) (br 196 (k 6 11 0x1db2d56ca196e53a4e3096249d432ddda5b6162847d24ec2a5abda0795a8853cfc89a17034363b79) (br 188 (k 8 18 0x10b2c65a97a3e90c4c2de5a8b8ed4f65e8fbac90a2ee11868f9f647d4f1d14e578ed47d2327048a1aaf25c41a7cb728626b6896c1cef43caccf51747d2f759514851f45dc217e56bb4539870b47ce3939270f67991e7093e86a9c7d1624992e53b22029c24fb0e3a7f19515ee1a887797e4b95e5896f3b564779f686bac5796313968e32c4ed2de2e4f4b12270b9093b8f85093d5cce353a1a8f1ec9f93f4bf4e3eef639a3ead1c63b8326e96a4e54477aa2719632d1c7211c72761885ab4b17d861a8f2d3851fae85f9c7272bcb72b51f7682de5abb47e2e4b1b64dd474b455e0640cfb3bd5da8a8f2f45c8ec7d7628f43544a8c9c50bbd620c350b1cef2fc9e8ea912dc47982b10b147abc7796e9f718ad27cfb17e6da2cb726e97aee1649d172865bcb51f7688791770aecc115a39b1c6d9e6af0b196bad4f4f) (k 6 11 0x71b628fd3c8b3ec96a5e8fe54968972ecd35092dc8890d1ec2b119158595d2b023bd5f2de5a3ed6b29ec6284a781a1f3d25a87b2232d0f1f4ad2dce2ed)))))
(br 156 (br 36 (k 7 19 0x5444d3b413e5dc7c24269a7caf176f202a920489ae33a82ecfb791c8d48b2e39e847c1d1743c97174db0521fcb23eabdda9129c71a3e5389aa8a7aa10b211e1d11e590e35758749488da0fef332d42b1) (br 20 (k 7 14 0xc312fbc93f1f0fa1f4ad284c2268eaac964a7030d1e19c6b3e8a66595a91bc8479de4fa44bc9fcd350830a447d13475564b218582e3035cbc5d8ee759a641d968712e559964db6d221f4e225ea59f582ed182508eb25e8db0c611b475284a72c8594b6b33d) (k 8 19 0xc48713e698856203e37abcd31c9f451093162593e9842c472166b2288c2ad1591f4b228b844bd591c8422ec973e8da0e53d30a842b5c68f8af24c9f11e659564f8f42d7689a32c8f11e3d2b6769962d588769062d1367a1c68fa7a2c49f76a3c831dacb1da162e33b53d47ef2ad0631bd1e589960505352147b8ccbbc9378f979769f48b9340fa298ba6595ae347ef225e6dde5da9ef04721863eb8c4d1847547d3d508588b12c89a45b8c8b9171f1d692910ad284c23aaa29e891769c41c68fac40e93eed05b3d08f20ccb23e76a9aad016f2390e347c7349488e2090ed5450e898de9a779126478c24b965625687d4f54212ead1f4a122cda13d509d5c25453d3b4e219))) (k 8 20 0x20496aec4093e4b51d30d423e9220889ae31f6a0c7c30cfb8e975a094749ce396ac49396295b4a15658a446d2dc711d65a5d503a0bb40a73ee5e9ba568ee967e27f1d4bdb70c6c68185bc3f023ecb13b4a796cf41c2caa16eb21671cec71d665e182eb3863e0c2e347c53916a0c2e4e38ca71b475206420b26c4822eada12542309223ebac29c820e922308faaf25e3bd4742e6e90b0c6092e578af19630d1d0b1f5862dfb1486821647327e2f271964d8917582c91c611b5910b245b2d860913675893a3c1b488eb5689b29cad4f9962e8c25088f32c9f574fa290ad7591727ca793892578e5621163fac4758821c89a9124e61a047d1d648982408fa75e4861cecaf25697bac3e96395b843a8c23e917271d6709273f95e39a880856224872708a2309f55d0208fb274eeea25dc24da04409b5db49))))))
(br 174 (k 8 17 0x2848197ea8a428bb848fa764ec639a72fa8858d1cef5465a13d44dda7d9623e94f2f45c97ac69d9519ec7c1c4e10e67a96c86f2b9029c48724f4933b4e250845b8d3d116a0c7c7192658c5c3cbb43ca9d721c4e3284382dede5c690a44b12e4fa362e34b453cad513b497cf42e5c638a7b2170ce45dc76cec4fa83635c9212c58d1e428dc6a3ae52252cbaaa2bcb232f4e52170d2416291386722cda42166dc84e2509825887108281164c12b4d0cf4bc9e458d2d34d513ca85c329) (br 54 (k 7 12 0x7945d6910e0f274ab4c1082a1758b1285361cd6451c27f796074b3d284b17485690653916873cc745b8a73bc9f2ac14ce33cadd460fe9f11e77a9ca327a9b2858e42cb169ae4284b13c8ef27c7b23d7291) (br 30 (k 7 14 0x1c2291044983976ce47da16768ef718ed47ae45251e5788222d175f84fbb4e31470b5c9e4e94a4052209d25cd25394b529c482fd228e9e4413a43a0d3a0ae51d186a2b10b11465b926e194841a8c8f3c84d9631d74a043c972ada8e5d962948e11c2792445b9224fae5da309d2a1) (br 198 (k 8 18 0x9129ca112258891a4816276c9f1349ac86092349708e18992475a26126b2209c259093a3c4d584bf28522564824e5c279116589a663842f12389f438a2cfb3b52227389544f2b93a450ac211e359d66594291bc8a38fb1f5c69e9da58d64b229cac8b2609c23cbb6721f620b62768fb596a418502608f21fcc156942e1948b134cc703aca3acb82c0af259148a223c9242c490842945828c6776e2482790e21922e76a45722e5d32d) (br 210 (k 8 17 0x13f4dd4e7dc758117e65a4438cf25396249d71104598fb6276d644fe3aacf245e4fb8ee25a95a449d2212359bcaa25e5c34917922d3d11e4d8e2ed48aa258847936edacce42c4611e4fb85aa2acba423d165888fde4b100471865b1538b17d91b4adda31c5d104533b4d350871a2cfb3b522b914e459f61de8f2fca1488796c48e863790a220a44492c4589163849b3ad4f3d0790649150bb6b21da58aa2164211444928c1ac921083214a2ef224c14822ed2c477cf45d14441ac9e476a7a588fb85a4572322accf45cb22ed1725db437954672748486f2b12857121650b86532d) (br 222 (k 7 17 0x12270aa34904fd4e459f71dbc861e4981a8a92790e2718722499726d5f2c55b489175e55b29d5170ab3391c6579a654562042248827138c392c522544f2b923a58ab2a8972e9182249793c9d25ca720829c87562605710459f6798e9223e89379083c96a4b94e5c63a5392c6a25e5710720c892609f4b8904c8b42e1948794a6172d) (br 186 (k 8 18 0x81284b10fb102ed30579285c22c439ac893e24e148d24478d62489a6594229c8b3ee3ac0913134911f71d122c29421d1045796561ac82c83a489437970aa21f71d384245c9bc9798e96359c4885a4e9110551a49e447c4d2ed5b3b49eab627dda7122e768e549489825885fde4f25086130456ced4f4520ca921ca447922e48a85c207581291d48b2608f2ed286b3390c2588f250ab2e9071e2c534589f4391e1fcef1c55e21c8b1fd51589a6638bca8e3f926ada3e3ee167690b2c4ed47e24768e485a7a769c52224228de4d0b3a0c8433923e859620a74247c37afc24b8ef221c9123c41524479744d76e240c81117e29ed5c1bcd44f2b9) (k 7 16 0x8b3ec3bd0b4797e45d1d50a441ec9fcaaf2768fa1f462588e1248ef36a589db272dcdab84f21e453cf4b1e2d64459a65898e0a41ac8f24871de445c2ca23b483890a7089da20d44f20c8c73121cb8c6397f0b312b148ae4bcb523b4b14f5515c951625c2acce48e8a75cba493976124e250982031105026095ba95443083260e2479285a10a13c89391709625e5c55c6b329))))))))))))))
private theorem closedC4 : ClosedState 0 238 (0x4000000010001004000400000000000000000000000, 0x4000401d4049484000000000000000000000000) :=
  (br 90 closedC4_1 (br 66 closedC4_2 closedC4_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC5 : ClosedState 0 238 (0x10001006040000000000000000000000000, 0x1d6409480450040000000000000000000) :=
(br 133
(br 99 (k 7 15 0x3c8c22572f4fd2724f1f21a8fa7d320c32386a359f76147d1a594754d4953948b1e5222149939542a723e594a71d6b239712204a1948a71844b71e938e2459d447d4e30b95328cab44f90a518ee235363883a9e5294655a2b55713d323fadc3b95a53aec8e95a8782a9650dba8850949e9b5ad25f71074312a2a0c34a8a9ad6a1a45196ca2dca32666ab9) (k 8 14 0x14f27ea7ab499a96459a651a7ca7946a72ec3aa1a538a750ec6728a75690d5d853a1a9f0eaad395325955d50ce594cbc5c96e14ee50b7a7a7f1d0c32dc8b2e4ad53a7e6e27ec36d58d1d4b92b6562c74d2552d89c9c5995a5c976214a3132ad15ab92ed4e22d272429a93549e52e51ca90ab4bb32b1d5bc7c624a112b24d429f6084d24c6b094cf4fe359293ad269f5982533d1e51f4f89f4cd941863ca7cb38512ee5569765c884c7c9b3ecad9339b9098f9f66b13d598d64fd358f9f67f2ed6f0f))
(br 113
(br 139 (k 7 13 0xb34b9bc538be1768da5cdf4f1772f1566196630c912654e7f29e378fe8747c30d763395a4592d4858715b7b5bc56ccd2e2b63681a3c2348f59976569730f132264b924448b952b539425d925154728aa3a90a92a1e8192a97a6c92c9d5ac7) (br 83 (k 6 13 0x48c11aee1b9365795655d334dd2191a532f0af97cac97bed1b23a489ca5689155ca38da5212b1d2b64727) (k 8 18 0x27c2ed3e4cd1e772729e8af2e4b39a8b3d2d234799c6195a5d88d38494cd519578a5a429cddd8755c8ca9f1b48d1e8725292a328d91995a5c264c30ca43e56a0d9c87a3689a462bd5d5e43d2344d3f2f1765995a30c5da355e3b9351465db851926d0e26d19385354f8908ca2792595aaea0abe5f3715a15142521b7953878552b521a5a364850f23777d3890e1d1bcba1ca8a124ad538795d2b6968dd9c1fce14a97250872d751b4693256d5c9a8ea4c92570a3246cdd5e06b4dd32af2cc508ce9baec44d32b92b53f1f1465689595a879858d21f651d55121e7925656a43131654b5ca9aca55f2714138926348f24f8851754223c50d751a12f115ca9c93e878eb5d4c84ca141949f1f8d6aed945195d4ccd44c8f3255c8a1618a3244b9146a15d8a1a3e979c50f21e97a6c4285094d2f7292a92c9d5ac7)))
(br 93 (br 146 (k 7 11 0x114551f42ace1898d7818873861e5e5658ba34b290f45e92c4af20eeb0de4f235d1f43e121c23fd3d3d1ecc128e52a10f28cab43b95a11735825aea34711e4adb28d744d1fa8857a3e89a1e8d2b67ab9) (k 8 15 0x1d5a15448d8c253916a087584cf41149ca328d9edb4465173acb49e88b8cc749e87927a59a88b74f6524351d1853d1c4918c8910f2b71c4d39508ec25494667a1e481a889bd3d615250d2a3194ac4e549466ba8ec7c256124594e5c92240cf4eb752828b8c63883cadc71348408e2ab21d171e51a22f3715f9baa34f27ad725e919d68bd0c3c9c240972569231332ea78912e67a4dc824f55a8ec7c5cc34eb652324344ae2e81d6cb4919aea931f3a8a12349ca5475b291b40ea211ac13849123e70a8487942b99e859a6e958a27922ea194cd415b3322d096b93e638ad8f8579c4c12ac81232ad0adb2b42a18b8aba7ed74bd1f45ca725d298d8d74bc9f2be06e5)) (br 83 (k 8 20 0x9ca434d4bd0d25490cd4e526a8ec7c97a4e8b8ae9d5418fe848c935394eb9723e1ec8d475532ba46aa68ea931f3ae0c4a8759a9ca2baaca92757263e12250cd5753949b6f282a4875a6ada28503135cacaaea3ad1f92e344b50d2ba95c2886c5d271330372a4a1ca90d747d9cb1d4963f7922e11f1749d1b9ba4a4bd3f7d8b71225c994771ca4fa3b4f1254c92270ab63f650652b5356b87f22e2e45e3e22d174ac56956909671f75a075b24e97a7e4fdae4fd2f7d84c8795b95b274fdd68d93514656bacfb8fd442c7655d5255c4954d5324748335d422553548855ac2b2922506869a94f8cb5ca1a3269a6b1f10abaa6a4cade3615a26d3597b1d3f2468d95a57a6e9fb5e060ad91a3695942d7246b70b3489425c94656c7dd73d1ca8d861a5eb2a4b174c88fb9525569c21af1750893a3e99285d729) (br 148 (k 6 8 0x494e54d49aa8487a729a9ca95a544f92a254f2156c14084dabcab4c85113669a044d9a6995684515a552554293) (br 143 (br 58 (k 6 14 0x35cd32ac2ad829f31c30471266ba428aa109388d2951e4c1214991f526af1495453d9a90a4f46553ecab911e1cca3ab9a62548d2e4cab71724aa32ad) (br 53 (k 6 11 0x1ca8cadc3b9964591e95284c710e4cabc899c21cb134c90e75a7cab0b31cc992ac8b6b95743d215798e3853e93) (k 8 21 0xe59cab31d5b55d2bab995b2507262492a729ad7472a04c4ea51b3b9892055da78c72dcb9104728e41124aa0d3c4f996e656d944e4fe156b7b9a9e569f64949575a37511192652a464b9266ea386ca43e4a9a82650a1a8aa9288a4aa6a90dccc69235d0a3234995b98e55a04fe254304af4a9fc5513290a3656a1487a3a56c94a4cd44a2322bcfe950d40ff0f3ad1b4a86b751545c93256c94a4cd45e234454751b2b45095a4688a4c9c36521e8e95b254d4722e492a6b5d18e5ba04ad46c873d048b5d665193256972558ab8b98e2656e4d21e4f4ad5798e3853e1d68738492aad173f95c0673ad26b322dae4c8c1519561825098d4cd7487a425546d5e24c6b9223fa3aab28d8e23aa0a54a32ac87a656e35d194755a61))) (k 6 10 0x65903519724ad561fceb59b5c59a6a758ad87a5c2b626818974de1e9f087acdae4bc5c4c9424bd173ad035593e51986c7)))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,true),(138,false),(98,false),(114,false),(154,false),(170,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,false),(109,true),(78,false),(90,false),(102,true)]) closedC5 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.H1.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x400201004400000000000000000000000000, 0x39c4009000000000000000000000000000) :=
(br 123
(br 156
(k 8 22 0xb5a8f7928451d576735c3bcbfb586dc9d4752cabcfd2f2d6aca8e99a784daa2779c2bd2ac4dafcc199921165db3d2940a148b2cd328ca52b4c7304c8aee9e182569774fb99352558526acc887c2d3f5233ccb2eef22ed27304ccae2c2a6b4fb68679774fb38c15c4bb042e14da61462ccd3c32d625198e5dcd6c22b4bb9ebec5695e588cb36d7a5f94f2b7855fc76db66a1566db2cd727cc12fe4e142bc8b691295a62edc277c7ca89deb197d5e4a8dc4da5c48a2c93f48ca7ab6b1c9c9b3bf0a167321122c52250982551565d963588b1489b43d9ac946395a2c4bd2b57623ea5a7f1729e9fd1c5fceda65786f2949332d594d85ad3b5595ac735caf2c49dafddf13)
(br 84
(br 143 (k 7 17 0x133516947127a92b52494991c6a399352a8e049fa9696b1a265254fea38927a4f523495334fea296de44f523abade9faa2c4a5a4b53fba9e60ef574fe4a27a76a44d7294af3889fa5aa89e64fe4b792f389229a95457d22e5f13f5d95e6398325439a959ccb5f465c971f4114f2a33dbc88211e87d488f3887148c8f3ccee6b9964ccb53b54359) (br 146 (k 8 19 0xf312f63962578e25d86d60a6cad15ecb2841033d11759f1ad8b2b4d556d25873229b6966702c494f3134d0da5aa9b55b893b4f6f249dc12d2ccd9c65de55510238b5e826a5890e63895e3294b8d31a99e94439ae6da8e1c505f63b6aa0db79584716b8892c9425357158589287aa0125e10e8b9548b9b58e31d565286d5695e5886bcf4b12856a2acdb6586d1359960a0c31ad8da57d65581535995c67a76843d854d1056269) (br 137 (k 6 11 0x4ed2b2685aced2b4493b1df479eb1c1ae7a2695a609da58b4c6395e13e8b894c13593d7d91ebb13b6395a579624588b5a976d71229f91e4d95ecb) (k 8 20 0xd32bcd71a65d8d32ec6557153676a38cf2ee5eb5a3e9e08b4f9366d90eb52bccf2ecc16b8679b697942910f64c956afa6cd76584db1cab33cd32b456af4af77cf4998ba912a8d054f4ccb519eedaa8aab1ccf2bccb2c8cf19659b38b53b54224cf318e9f176cf4ed236bcac2869ebba4e9d8c72ed36709ae2ed4a25b3b46c57eaabfccd2313652cbcaba3646dae399c24dcf49da675b26646c9b9eab603bc93348caaaa32f2a296ced354af4a2ec6397a589de6999e659765e712bfaae8da44779a65da369b2b2a5b18bb2b4569266997a5dcf4891de3f96a5da6c6599e4c96ad7294e2106bb34cbcb12bfaae8db5c5a98ea522857cef53c4d9da56c734c4ad8ecf1b667af49aa5a27e5618d7d544492565e8baeca7ae6c2af2b68cfb0ac50efb))))
(br 172
(br 44 (k 6 13 0x13d3ec2fe5636cf35fe3e7dc9c5a8fa3c92258942368bf408bf23ca15e8b190bbc2ad7a60893285625fb4c47d622da6bad67b35) (k 8 17 0x1b111579162bc9f45e8cf58983331626d946639ae4d9766094afb14a4896250bb4a8a7a768408eab52bcbd388bdd48451c5352f481508716242d4bd134799ecd6c21b5710f248af481bca645e4a158979a88ea76a7a3b4754f49ad842f4e3a90e23a83a40a846997e32a7a40de5321912120579589421f4af5e89b13d38935b08d3bc8fc3697a2522695a3f771cd32290d72bc9b3792b44cfa0fabd305f6768c109bb3b26a8942bd162639825a97a6d20453ea29ecd532391625087d5e90a2c4da6083e942bd2f26d0ea8127b354c9243ecb3cad1347c43a9b6d58aaa44c5ea43750e22d52260943553a833caf2fe4e4cc993ed3677af445204264815a9822d5425e8ab359e8579622bcb150cd45a95e58a3f99485da69))
(br 180 (br 52 (k 7 16 0x9b384a7a67a11347529a9aa66b6ac58d0aab2c9b2fd67136d75a93249ce116a9b28e99a78db35c9333cc7304bf2ae66132cb33cc7304bb2fddb3d26635d6da7ab6aa8d79ebbc508bb305614489a3a8c72f4c1136bb9e8a52edda58becb0adaaaa8a51d3b95a7e4ed479ec4c5f9767795f554ef34ee2112269db555f4decf66a2d73325) (br 44 (k 5 8 0x2567dc9c710bd2fe7aef34c2d4d79e9db352da32cc12fcb5938b1304bf9a8c72fdde89) (br 36 (k 6 11 0x21c4aa6aa6e44d695b5ede45e8b540892d45793b4faa11134f49eeb5026b53d5d70a3ec52a8e2e9032b44c76902a2cf5554a8ef5b45acf5255566a89) (br 28 (k 6 11 0xc117e608bb154c12d5124f555d6a04aaa4a58945304bcd0555c295544f5a6d2562d65dcaec2b6a4aaa84cad4c12be7b350919e87d95af521) (br 20 (k 7 14 0x1d4ed2c43692217b4733c7e1b44a4ad13bb8e6608ed204a500eec488ca368e24f16a488bd36e1d53142304228fa528c5d524449ce195985929df9d102a1278551762455a6d5d41f46250b3ab5c385acad134f6da44ea689) (k 8 16 0x2a2589da6d011a8962769f4750b1b08da3e8ea910afb09ae6102d9b4751896135cc20bdb09850ea6f043e8c21847d43ea48130acc92a4093d5ede43088a268453a902a10910f42866a40ad67a16b3dc68ea0fe92abea271196708bb2d5ae2457e4cc535ae358fb41071c3a4e70dae562be229c3716146d1aebcaaa95a78b52b49789f95a2ebb2ac4d56acf36c9aa4ecb26a4db1df66140c53648abf7134ac2aab359285db86262d4ab27c5ab3c0c59e40ac4bf77a24a8a2692b0a2fcaf9e8956149ecd6c20af9e9c7521b4812f6f24953d1cd422b43e94abf2442fd022284a6dad477a6ac726abb17663b851219)))))) (br 188 (k 8 18 0x70d14a2d352d0c226cd39e96270d04a7a264cd57514455c4e19e86d92d84a78bf8f85ea143d9e88192d44589764a88a3691f3ed3d5e869ab4b12ec589325f9b4cf1142b4bf409266daf6e261489a7abd17645256c25553d909e44953d698bd778e22ecb170889a3ec49067f2a37b22692a7ad316a56a7a5fbbce14c8642046db8936389c21b6a29093d1c476a7a39a6ce110236d45322913d136995e8da17a790fb5e9144c87d26d555e9b6a2a093d908e44a88a4097a47d251b49eeb4578fa4daf6a29092428581075de1cb4a389a6708d3384f2909645292547c5fd449ea276d3f895205362d48b25c9b27c4a8da2cae2ab33cb10b235afdde102bb1425db1dc289) (k 8 17 0x2aea5cd52d089d29c269d3489a7a9688b9aa4b615f4496c3811252ab452b74d4b51226a4da25dac6892a8a96a9a89634d228e75185353b4b8b32c28b5284ef494c19a876cacef4aa244966a5e8e42266a3692a5e9a6c2142568da4aa24f3891f645a4a0a1b5caced2b6fb2471f16b53e567dd852512bb0a4ac88e3990fa5292b3ed1f4953d438af38ea53217a2b4c1408da991c8266d7ad5552515f352f49206db0852508e228471d4a64f3512a292a7a1139eb1a92e66c2304b12d46b9b66784daad9614a92cd55f26ce15d91f3ed13609135ae251216d4aaaa9aa4ac2a2492304b51c2c4ba26250e38a642542544927524ad4f2eaaba36a6cf5a917d438e2a6e15252cd0521))))))
(br 118
(br 149 (k 7 13 0x1615c42d46926479678b3a872f47d3f49cc35f8d326d8f5918668982508c7122cf5c5614c867a8f5934e242832726f12890afaff47161565212468f4f27cafa8627eb2b8a471f4bd8e1dc08f6766d0eb32acb50951e50ebb045accc72d4a1acac26918e5da459ea9) (br 137 (k 6 10 0x50c9b34d470db2bcb354a8669c7c5ed6d75899305a66dc5c69ada4da868f83cb4e2ebf17651d5e6d986a197f0f) (br 125 (k 7 13 0x1a6cb2a4b530427d76599a66dc5c27c21d71a8a5d766d9275453561c3c53c8f27d523f9a62be9d9564527a6daceacd8c5b0ab30e9e55525af93e87938a0933acaa4559b6c0a83274d4d38f8608ab2750c43922a98788fce49aa5a9cb6c9ca874b8bb1c224d34394a2a4971f454a95765099646c45a36874bca55a89da368fa1ca55984aa447d55986cf) (br 143 (k 8 15 0x27a969a24f5334b752a927e96a6b8927a5ad7f12a5f9a2a2dd4b1d5e4e1c5916a46d9969ea866a28eaf2fcc7a18af244b8a95a62d45995ecf0b3d4b1c639d6609e66d966d154d64a1abeb6a7a9694357d2f1a72dacde4609a6495a96399e57851b04bf2ccafc48ba9a657a7e2c65aa9bc8c12d5353442bccf2f892d4acea9acd048b9571792cd5e3ca5b5f0f29fdb4fe22430732e09646d04cd672292b464e56c5adb5a94966a164954d5a739) (k 8 18 0x117081b4892448f2c48d14d672116f249ca5a5e9da1c5a9a2c31862d49597a6e7abf17e28cbf6798e2fd5b59e2e51c871ccc31e661c3cbf13587aae5fb1e7ab31115053993979978c72fccf167439224da645449bb391ebc967390994e64e9a93650a267acb1894c971b486d9463c9628f284b3549272fa2ce6459cd67215e2f99ec5a3c5d9076716a88d54a132cb326a6911e65942599ccaca7265966c312726ac743d1e9116348471b395ebc945aa94259a6e7b4f167b88a95e6a29aa825f579146589b7714d67255c4cb1d47224a8d6487843a8eb367aa44fcd367aae8798ea39363452193ce67b43)))))
(br 103
(br 143
(br 172 (k 7 14 0xef58caf4b5914644297a5094a1f6794bcbf1cde4250e22aca3939a6778998c9d46888253cd12fef21e4a9b68fbc88d14ce321464d55e9935c5ea145e95e9a9aea1294a91c899504fb15e5e94ad1128eb51157264531f69e5e45b58c312bd6a5e682544ef34df627e9696cb399ac4635a299a824c9397d93f5a85a9f7635453f438a8a8a9fd0ca8cbd39579573cd395fdaf3d) (k 8 18 0xe35112552d3d5d56da893d4952d4d421da292d47326a4bad4702a92aa9ab6a3a851a64d12a4fb496a38928697a4a4fe7a9685fa9e95664b11b457af4d10da29162579ae7094a39124ba9239eaa425576659565c4955897e89a8de479871344a1a4a290e4588ea79a8692967322ae92a86baac4a8a8657a8ca8a673d2fef228d4b2ff12545252a29f9432fe5b7926496ea45d97f8944d0456c961bca5a7857d5b16cb3c8ac4c2b5292ada892b6af91d519a8ab32d5b9394f4bd4b162a59dd3d2fda6705a912fa7de49996b3d708b52ccbd77ce49ca5a9e8491b4a328e99a795b53ca62654b308a3d3ca7d15353e8af2f4a9039134754c92a7d25a9ca95a259d3d52e664b5358b9355149aabd6b19))
(br 158
(br 107
(k 6 13 0x5992e990af25d32851a44955ea122451b0cbf12e51ac451941265255994f5052557aa423c875484990ea925ca3448ea4aaec8cafa4cab2664b22e31b4fd5221c312369fa24a11766a1d642b5)
(br 87 (k 7 15 0x25c9da968731c2a49513465a18be4188dd0ef212a2fa64a920eaa1a339264a950b2c2aa5d89522c6e438cf4710f2f2cf27659acb3aaa7721ea1a769f8d12774f65541a3891a8e4ad6d7b4ec5ac6e4e1ac7b63acc5a94548552506d2506b32b) (br 97 (k 5 9 0x55a64bb1a2488e25daf42fc8f4c927386728c88ccd512b52cc1468f1de9e265599599659a1ea1) (br 112 (k 6 11 0x2424a92269ac4a312109b790777d8e76958aa44c81b1a56d5489951acca0a66c701fa246950d522f2a94e522bb0a9b4af29ca32b5) (br 57 (k 5 9 0x3d514b513f5aa5c7759ca290a5ac9cc71f61545ead4159a8a9254ba46cde224958892687) (br 52 (k 6 15 0x2ac99285a22157a4ad64890459aeb2567025892aa92b2548ee63dc511484549de4cd2593da45a9425e92a90ce49d8b52d2a12e85dac84c96654e649511c77d4cf3378549a2b549a2287) (br 47 (k 6 11 0x12719c8b1e493c6cd317a5f9662f48c94335484a9256863bc8cd1cc749f220f24292a4caccbd2fcb23ecb32fe1e87) (br 42 (k 6 11 0xbd2c4688ba24d12a91528508ea5a844d56a428b68ba43a3cd121ea154849a46a90fbb49433534512164a12ecbd1272ad42d19c87dac4a1344f291) (k 8 20 0x4e4a91e499132a290a5ac9c549123ccec68a4a1e4d34fd1b23254913992542ccba889ed4ba184889a2490a994647d9a2792272212a4caccbd2c4bf2c8fb1dcb32fe1e87047a392eb398e34d1b514852d64e46e7615954a728c9125d1960988e6f16b35233114388c4385d17a91a284a2a4b150499ba8b43b8ce2b8549df634fd9f34c794b879638698f29711c6731f1632d4f4acef2fe4e34d1b1e6764944ca320f4bb54d0c4ca322c4f244e44215665e9625f9645fc3d0e37085514b5ac848aa7323c9122d4b39ca324118e939278d9279f8ce49d16698f22cc85166479deaba4e499273188dd1d3f49f96df877aae939ec634ff4e11669a374749d3fcd9e69d8b597d0c134854ca32214f244e44ba84a429647d9665fc3d0e4b)))))))))
(br 125 (k 8 15 0x2d4d331ca92f5511512ccbb2a4a50944d17675ac9e414a3edd5595d98e5e97959a542ed0fab94f29ea1d6d3359d0f4b96353ca7ced434ac692947d2763e91e8e2d33525a9dd1d6f8b846eb69596c2f0b34d6bac48ba8634ca68e28dd3c8dcad43a38794b6662f4b12eca9a8cbc2d512ac8ea1619c952acd0d2b588b1255691629922497a5692aa6a22b3916156d584ac9522ccad25c69515645465eacd3c8daa32b497064bd5929e68ab36d2776758555496f287) (br 146 (k 7 15 0x14ab4942890ead4a82b4a644494b1914697aa49a8ab9676958545536324d5234c96954b52b10a55c532688a2a9512509355894b2c52f54d4450ece5fa5e1b5992a6a3791171665e5af83588b1b38a6c9cabd9d4624ca544445112a8cd448b457f5b0a12a52f52c51976bf2c6a235cbf52cb14584bac5674be7f33) (br 149 (k 8 14 0x95244991e51918668a82624a94676a2554b4bf2e8911930912ca919618ad9de8956683a11191de8ddbe9e2a499a0ac4564acd6e9e5a92768b2a2c36fa0a5f8d29a4b5630d72fcaa1f9876fa796f35d5577a7e97e0caa9ae1847928a90ac4752244c95244d569e53d3f5a9191d461225a2232896348c9d4b1ca858a64a92ceb0aaaa1a26834718e459765494a49d5e10668b32995a4ab9335928eb3947599af190394c9a2a9a784c9538f2cd6321c4c92a50912c495243b448c9121848968e472a32aa787168a645c4bd4c8e28522468a94b496daca85861aea95649950c5fb3355a0d4463461296892c5161523cd9cb12fca6d654b2b2a5d0ea251cef969592c67f33) (k 8 18 0x20c732ccc30bf3394629a768b14697a8eab24e599ae7b24296a722f4bfa8a5f1b0b16b88bb5e96ac94fb38b15993b2b2c78e2a6e2c5fa2f6711758aceb64ec17ab159e8f3956445e8eaca7f2dbc8a3cec346774548d591a28bcb53f0b16869e14f5cd66b1224d78bcd6de4e52d2ce1453c9f4b11c4af5e92dccae24ec9954d3c2bd322bd7a4a952d11a21f4579c4755eb0ea23bc5b35ccb2a2b35654b14a5e96abf2542ecfa708bb32d4b6b88f294bb2a566b199c643daf625f519da375512f4ee9ec39165668268868aac6b22d3ba389aa64a92765fa429fde6de2d4d1ada662cf47564a2a9a566a259d59a3d3ca3ad449ab254559a3b45170abb3ab2a5cce3343))))))
(br 93
(br 143 (k 8 16 0x4b44f98e7094a6bd44af0cecb47da4b5144e24bea4a635555b6a25456dc4b222a29eaa70399095346a270892a24b14f45793d92a667d9a351548d12a26d946a92f4721a35113e52922579aea934c93792a22a2b1a5b79a19c29a897b1d17117448ee9e9969f1b68bb5caf54dc4588fb45d254488945f02389a23ed5118475c485ed156d4f52d2663e8a96664a62481688e17dd46f2790fa4d4d37d9a235d333ecb527a26b45523ec6395257af454bcc751c87d3ec579aea924d642873d0e4b11d4d3ac912690d15e6ea57a5a254bd346a244dab28f3d28e862daa8a4a890a66a27c8f2fcaf6985ede5c3391ae4e5353e8a631cc2196973acc735e66196af10e3eb1cbf688d58ef394d62e5653917e4fd8c4fcfd6b19) (br 139 (k 6 15 0x16707f34e72aba82afa7f1350c698b15a5559aa5afb15f384695a46daa626a194516d5869ea9a8f2d50ca2cfca2ac3254d6324d5f75b2b64b52f899f692dbc4fed2258c256ea6aaa8733) (br 107 (k 8 25 0x53c8cb0d4127254c94fb10228c9b448d23c87948672ac84fdb6b5abe91a7681548756092b3d2764f5216dac44f67691abecf97e879419ff24a7986a09f692efc8c9b661a7628690d3d1343d3f48cc34ee7bb50db48e9eb3aee50d2baf8aacf67fab29e61a82929f610edb30d3b9ee5c4f51944db69198650d2387e844ee9e5f95eaf861d3e7a4ed234f61f8d15291a8a53d5f48d5346e4a7d93b958acd3c28aab3f9ee0c61a4aa192a7d85aa0585484499234ed02a92567b7914f57d579e9413ed2616aa0cf5136d93d565876f1253ed2637892d3d0f9194344db653c8f4fd875b14f43d3f918939d93d50d1329e9fc65b6232ad2d4c161ccc50c531d5263d98652858b847110e4aaa51e2876f3f8a1a1c572665a8fc43a3c22d266f1ed3b48c52982c3af919186fb1464a9532ba78999871956d554ad3d9f95f47) (k 8 15 0x4f52b545255a4a94e44f54f3ee8e598c31b6244b52b587474791313efb4f4ee07d1de9e659d661d1d775793b494e150c4fb2cb30c19793e61bed2e3ac51ca94d51eb3cf54328eb3054a3c9f514f245bec59a8645dbc79a865989f7dd450f0f1a22e73f54d4346e4a9594f50d3b1a225c894e51926d6b3f9e879aceabcfeb61973f19e6616b3d4e489cce5ebf2560f254a72a8e649c984959e9435452d99811e4fbecb5438d2529433ed2d48aa49ea267f16a2d4953e94a61c645595258d6ae1a389eef5214e49c90e6d5157514a3ed8670d461ec7))))
(br 88
(br 143 (k 7 12 0x9723cef2f4cb34cbf0fb698af6d83ea7caf15e51b5d96244975f9391973f0975e932af5ade451956698d335cc125d7e27cbf35d9617e659ae55282ac9529ae641d632313056a5b1d67d9e66997e24a6765d8c2d55e609f6799ae28e2aabcb535d962ad7e871174b9e635c8f25cfb3cd826597e14a9f45c972fda6b3) (br 153 (k 6 13 0x32cf325cb313e6d9e64fd0f2cc2a8ea96d358236ccb26ce1534a6b05215ab5d2f21e43cb56ba4e35ef225f1e1669a90966bf0935f9aeef0d72ce3249e8717) (br 163 (k 6 14 0x13ecb36ca0a9e7d8c146d3f23ca32bd6a598b51ecdb21d96d722695cbc1828ca7da64795e6b9d7171b65988ca7d970f1665483c932548d252acda62655e6b8a191e3b942af35d6aef) (br 139 (k 0 0 0x0) (br 173 (k 6 11 0x32c43e7abf2bc34d5e242db5fc9c92a867d8549329cab38f282b35345aa83219eb5c2333d1ee7635e46ef) (br 183 (k 5 9 0xdb93afc2647d3ed7a4f57e2fd6aef1b70f1354855e27c6da3c9328caf609662bc7f2d57ed7) (br 188 (k 6 12 0x494b524b2f9eafc6597f0f0d328c9d9563f94691accaf5e89722caf097b3b0eabcf57e2fca32bd6aef1461373f46caf5a9665f926d7) (k 8 16 0x59cbf2cf0f282929815a9f727121939ded71ae878814450e16a4bb5c6122287c790fb196690925264fb5048894a871ae699de5797f8f1f687acd63a888b494fb5041df6b6556aa79196e4a96a53992a827dcf45e2bcbf3bd5f4bc5f9ae59c3c6b8812950e59a425721e5c4b632a1a829288f34df617f271dc79ace8725d571e62d4a9a68b643a425997ed79e8fb4951916b6b58123e4e4b91b2fcb56baaf3dc68236b56b9de6989f5797f8f17e4b93e779ae52a1cb34872e7f0bf28cd32cdde21d7725d5e494b527caf5067e2ce1e09faba7ec16ba4c3bd4f95a8253df62a4d2ae2c6ce64a3bca7b5c9fa72a2c963232cb3966bf1666997eef077d8459b3942af139224a95a8de9d8c24eccb3cd0e43d3f2d8bf2d69a5056690b5e7b83))))))))
(br 141 (k 0 0 0x0) (br 73 (br 158 (k 7 19 0x4bafd0f1dea898287b1c87aae909666195a9f97e43d4d60b5c2b29ca966b16c5aa6692a82eb1ed2b63835906c75585068ec743c9f48d6617a5196ac727c68a829296aaf2cdde7d8ab798c72bc9f6d9a636cd35f879accaf2b495afdaf1f) (k 8 18 0x2fca18794b5dec708b166c187b5c30cd12f4b32fcf22cd83571de3be867dcbc54d7e6bcfc1de7295a5e96a664ce8a7da4aa08ad1dcb32fca18a3758f66d8e4fbbc8569a37928ab6a5a9ac644ca574130869d65790714cd0450d63bcce5193a8c1294ab18e6db44ad18e6d946b52fd131f1aeb788b3061eab8bf43cd79f9394646895a5996a5fde436cf39ca32610d3acaf2a0a728c9d45a95a5fa263f5b11956d556ba867da562fe7e1aea32cd592fdde17ea1c94fb978c727ca336cd329463b442658eab1a24babcad2568c8af68af479acca98ee1af194d4af1fd46bf8fd4416170a33134ad43638c327c6196aa32cdde29ac1294b32b477aaa95b0dae2d42bd0eb1a26c7282ca8eeb32f2b58c25aa823bb2a51bacfb15e6393edb34c59b5e3f47)) (br 58 (k 6 11 0x2658e69ab4a3244264c7346f2264e2232cb3bd0eaf0922c8d13c8d228e32bd1566dafc2be7234a324c8db9fad4609a26589928d7e31d5a2e31931b395556a89) (br 53 (k 7 14 0x2bd2d34c4e541ba939579414e543968b32fda628aaf4b44b790b52ac5b2cc879c8d24c8d34cd2d4d63226682611254e50f49d4b1c4b3578f269cf43ecc7344bd548fbac97e9c87d8c8af31e2d90ecb2fd335107b294c128d8e45cc16d88b9f63eb1cf355840b1cdb6884bab4a307d638ae4392e47aad9625c55a8d7e2ad633056a89) (k 8 17 0x4b4a39deaf34c2b58e28d7a1e5665f8d11dd0f5f5672fc519b65fce4519b65fd05191c899214a51a25e8e44b791b61f74f2b519638ab3cc9731da22a456a6468c65964e5190e56636d7f511524887b21d8e6d9a668946558c721c4c8aa71578d12657a36d7e12aac9e469464a95985f9b73f2f243966af5acf45190a27a7b13e4ca0c54a8c51b049a9329194aab6387d8fa4caadde798152fb4388a609568b8fac76d8a325ca52b5ae156c736da210e4892ead28c638de2b90e4792eab65843a7eef44ccb35cdb28d6a36c5ab2c48aac55a8d7e8917a12ebd3c850abc9215643ce4b210477348898f2ad1dd32294992d63215155b1cd11966b9b69f946b53051261))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x80000001004000400000040000000000000000, 0x2109c6109421084200000000000000000000) :=
(br 76 (br 83 (k 6 11 0x79127779f681b0c46a16cf2067bb6c529264d84dcc4b949e1649db611a7961b1c499f6394a56d8db43d033ed86971314d8959cadb84a3aa91867b872c0cf76d9c6235f61f66743d36af) (br 92 (k 7 13 0x2fd0f36ceb34cfb17e63a467c9b643c7c6da1a87c54759b62450f638ef3ecdb728bf31da60fe69a450f3945fa0cc23ac5f98ed32b8bf0eb5f94a9735c2c22e9351ca58e9b62be1e34ce5456167d9193bdf2e318e3b9363ec9b31d5e0d67da16d34bbdc43c3e4f515848ce7b832a4c85afc8aa6da61ecdb26c836390330c46bed0b4b92726d5ecf) (br 79 (k 7 16 0x34cbf2bd0f21eeb3ec455b38b8eb2c73176875a62ed30eb23acaf30e8e0aa3a918bf4dcde1cceb1bc4348c5e10c2b9de7326cc315e7720cbf1cb8c1f5a62bdc663bdc26da67b9de3bdd614c5925483718ee1ee9b3ac7b5787d164831dd867f0ef3dd362d8f6252436d676a469b3445aa0c957d8c349c93a13230e616cf) (br 87 (k 7 14 0x1191fc339f65550d456561c667a2a3f9ee598e8773ee1e4dd2d5f57525355455ca33c87a728cbb515489f46d9863d86d98703359268b875ce46da0675c3ddabf0db3ae7234c7f4665624c6f8ea1e256759f71d5647bc25311ea54245318787199e91b1aaa1ee67a46729581947a9309d238e8e3454ce9b) (k 8 20 0xfe87b0c6f186973ac35a0624e7f40c9721e3d92e676184311985a2b0907f358390fc574199d22439d6bf31c1fc83618e6439dc950833452e7b87da0cdb24cd16790e3b833ced0be3187e1d8b6db4b9d6831d63d19c1c68fc0ceb44c93c2d0603e7d33b4c2e8922888e3b8671dc7230a457e19c7186767a0c5f1f4771263099e97618728ce7d63a94878ce418819d6bf1dc870cec73dd6a9b081a3a6b3ac6d8d63d9d67f1dd7e17e4259e76a44679ef0f47536033c2d1f6d9da1ecdb19dc6bf34cc7418148ca9b49aa48d))))) (br 109 (k 8 19 0xeac719d0f0757b99e33d152b8c6910c71a5723dcc73a8cf216c733a1e418679ef7910f31e16719ee67d947de34ed4887da12750e284ca5caa510b3dced489c20a4c316d029725418c73137ce8624b8f2329adee2274743dda26c731f66b7190344ce30c64694c719da9b34cae40c226ed3dd227097294d3468914713f8618fa71144469f6329e4d149abc6f081b1cfe1acd326dee768af3edc61ac69abc8ea6cae0fb57c3ce520cd305c8f61e9b4980da3e1ec74913959ea9086a074f38cfb7ba3e232f78b9035f8d37787ba44814baac419862a30347d17465153dd0b639ca29eb93847d5486b15268a4d5ea7) (br 113 (k 7 16 0x2d4d320e1a7c9eea52bc8b9ca99aa4999874b1ee2793e2991944d0d3e56a9987293e62c0c673de2e6194eab18e49a965a92a53917384ef2fca75596c8e8c730cab8ba2a2be2645e061f4af152b5345ee9b0c72bd370f156106a3c9d0f3b5525389faa27f18653c3d035a8932549f26c7d136c327eb529d8e29ec344dca13eed344ab69c2c29e3a2be4e3b6422bcf7868f78ba1614ec32be1efb) (k 8 23 0xa51e49527c0cb0347c9f549ca931ee2d8f748a4e3f92e9b10333ced5289b5a93e3ecc524e1e3bd0327d0f3ecb9728cf4bb0c498fb25d867ba9c77aac4ee0640d3661a1e26c3bd368fc0c77a4e1642d9e27c9340d237bb1c4d9567d9eeaf18a2ac9320e168f88376a3a14347c93529aca9186409370b67afc11349e8eaaa52bf85a068f9f6779ee2fc536790b3ecef05b1cdf6f707094a48a1275859f6ed0c716cf248b3cc54f8c3344a52052624ccf3ec5b4a876a44d12052e1ee8997e24ce2708fb68a7d36474910fb26d9e17e8339616a55c8679de7b927092124508ac2c9b6790b26d8a7d0b66f106a3bb414b1d51d9efb5483169e8fbdcc323261bbd5644d1f3ed5ed3))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x80000001004000400000002000000000000000, 0x2109c6109421084200040000000000000000) :=
(br 76
(br 114 (k 6 13 0x4b8fe4391e7193ed329c2c4a747db68e9f2819f67babc719276d9a6c71b640b3c33e1e15eb129ce37d87d55606c3) (br 90 (k 7 15 0x31ce312edb30ccf06392e67cc52730db642dd67d99c67986758db3eceb33dd42952b858a525db62fcc327e267c9f667d443f97e0fe49afc8f8fec76d9867d99f0913e4b99ef7058a2aeb1c536678713ad7eaf) (br 74 (k 4 9 0xc70d33ac5f2c91a288e27f18e79) (br 138 (k 7 12 0x6395f2b5543d25a1dab98495e2bd3b38dee911b6638fe549223ad5e7bc3c284da38871144fa9f09731ea29691d849ee3accf3dd5e698d4759de679b6246db38c50a86eb879ee29ce333c4fb1cd3858942bca949a461ef2b0f48343db645) (br 34 (k 6 12 0x29cf714e34d5e54a4c1529329cf738e3a0ad6457c8c9ca562e50687b6c34ca94990d6dd5430cbf1fc5fb4caf2a4ce194691847a0f2972a506a5) (br 82 (k 6 13 0x30ca73dca903f9a4651858e878f2579523d0876397e618f23f8bf6995e5499c31c38abcc3478c238c931857e9112e5492283) (br 26 (k 6 14 0x4fa5cc723a4fabca91ee5791f3ed1743c38df687c75192332d25b0db591743d1d46447d5e76c352d478619d6af1432d5472e0f49168cd4aea3a86a5b55) (k 8 20 0xb911e5c94e4fa5c989624c6529eaa4879372c93e438e2af1314f6d647b1c43d0b40e62b0d3434ca949893b58933dd394250d33eb243db6919039d0ed2a53d84af294a635d0a72e49f4b8c33ac872e58e26ceb1cd520c73ad26918df1d0cf30ceb2fc7b0f21e7d99c9f57d9498843d39c8bb4b0a1ab1dea9a4ad2927d39ce9474a53943d0d4642be8e87a73312724fc24b9b2f544f92b43c8327c614b8f220c9f6987bc74689d70f1366727d5fb509f4b8c23c89f6383ca530944ceb548611a27599c9f57e9420cb927d2e2e49f638ed1652b0f26727d5e2c457cf553950b927d8e3c9133ad520df1d27d513e52e09233cf72fc749f57e141858e2c4f229cb927d2e1c46334c33d1a591366727d5e23b512273d2c553751724f8b96389b0ce8d1c55e42da62c5514f55335))))))))
(br 135 (k 6 13 0x4f49b226c32124f5314357e30d0b40d639b8849da972ae4991d871dd372334789b6c9c8d22d4912a6c640cc72a6a231ca93c8c336d0b72b8c919236d91d71bdc2c4936195e7b94e4f9c6fb) (br 125 (k 6 12 0x912d6067b9474752ecf12e206972a5367294edb1ee53aacc307d2a52e4d8a926d9e24dde7283c8da7524d3ed3157484b53a8b223a91bdd1f44ced30d223ddca419a6af) (br 123 (k 8 18 0x48a469c93e8ea6c689260fa9724d4a245362445924d521d44746d1e4eb3710d1f3bc934fb4c26c91475a685b3ca70a54889733cc72c4a73a85f1ccb272b6c206c5d3d5b27a46d0ce56da7625d234dabc53cef47da6ab0489ac91d6d43b1b160b65ac258b2f90b3bd17424913990e4dd0d50c7321255b4d8b56e9e23f031424394e58d0c6b62e8a50cd340c9321e7624c7726e55c0d23578a79df0348e3abb04d9bc4761c4d8fe43922ab48cd38e91d9d85da3a4893f1523e90c0c16a48da477234de31cb717708548feab29e4ee3) (br 129 (k 8 18 0x16276aa29e9a2af26c4cc9147e9e39a7a3291f1346b29d064f52627a85cdc999da49d0d1d4db1cab0fa29c97578af8b8230d2374747d152914ec8763aec0e31f44c76cdc8f98a9721d5e9386b1fc932e6a7a7aa5c7c8fc2d8ed315e63a7a2f66d98f234866e8b876abe26c3070aa4932552747454a949b2d58e3851749c872954ee326284a16939098ba3a30cca68891a191d42e7a0d2488be3990f09474179a2b98f8db42d27475c6cf23e194d126ce38e91f4759e91a16ef) (k 8 15 0x17658cec849366995617709a1a2b1d48c5dbe43189e3151f2ed3e4cd2730ddf1313b44cf95dc5c174934cd15698d32ee96a19f2cf26629e1230c86d8c4a4ed84d0c869df338b8a1a67178fa464e4b917e55d5f0989b6c4358e1a70d778999a70d8f849d3986a5a3cb1c3c9f296ccc7f0f261aece58b8c74ccd349e2a2ec7f2fcd349e26e307326d8e5f9370c66d93ebf13e4b97254b1ca12ada6147899c2bb31dde212bb1224fa6c84a4e4da045c936db67857cbf1e5234fa8e58d2d1e52272b1c7f1276399e68b4dc70b))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 0 238 (0x80000001004000400000000100000000000000, 0x2109c6109421084200042000000000000000) :=
(br 71 (br 135 (k 7 15 0x42c5b2bcbb18e4395e1bc9f21c79254a92bd7646543a58bb2d83c9525acc470d0c2958670c6616e314a718da508ea1d5223c8fe728e324cc7548619a2e315c751863ea2e9357857aa576db1376d91d385c6f711d26ce12bc86a53135d8ed1e4932bcbb618719eeaf2a5b6fb) (br 123 (k 7 16 0x1a6a52849302a942db38cd348a6c26cc569862b4ce6358f2499c69f07d4653345cfb48aac27da6499562068ca2b1d51db671aa4e528e67ad44da8a71a9e27d399d8a51a69f284b570b1c86a5277a6e9e87d20694bec81c5cb58e8338ca6f42c871033e91a9f09f71a4681ad47d9431ce2e859b6a10fa7daadc2bb126919c21d431a451d395b61b67d3ec81c5d7645d8eaf) (br 125 (k 6 12 0xbb52cd34cc44d76226bb85bbd270619da89a069f5da4e2b6bb719b7170b58191d51da626c9496a4db0d76cf10345d768f9b6435c6af) (br 129 (k 7 16 0x5dc7c5d98a384a51b71323527718a9328935453342cbb4d91f44cf99eb1c558629c6c734d3e3a96a0eb0b314e348898a6f1744d1f17321b189134cb59c9ca1566db8c938eafc13e7d23a91a6491bb66236d1d8f91d3467a2a4d18693b42d6a5d85dd3d0d61b3c8595633d0b718ca4752342d364750b68bbc36d265587d45c9b5d8992d4e17198aaf) (k 8 17 0x4743855f1f23e9f33c8e98f2709b56c5b36cbb30d8e5799f1716a5d4d31e48fa3379268912eca9b28bb31cb53a8e18a98aef1ca11fb1a441cc2b18dc649a7c48d8649d1c27d3761b958e5153b53e6623ec7152bf186cf6982e8f2c3384d336d7617ed32ac9b31ca39cae31c70d93c2c8ba468e9566195e768ed699334e5b62d41ac756d97643926c7176c32ac9f49ce318ed30db69afe171324e90a3286a465da3a57885b1c2ece563c5cab21655afc4ca3268abdc642d9e21ad32ac68aeddef9))))) (br 87 (k 7 14 0x3946da468e9f6869f31f03ea6239652db1d67d9371d8784d1861a244e506b4d50e3ae8e93c76060f48e91435244e5295f2e312b819f21de1e0951f52661c3c912d5f60f4914db3c17edb1b65fa6c934752387a3e8b824e1e72b6e2624dd669c547d8ee6384f8fa3b9724dc75c616a52a44e543db6f7) (k 8 15 0x9b549cacf2d449a2a4651567a1626c59245eed3216959d63bceb698338b63fae4728cea5244eb2a526076549d6872d5064fcf71423e99c328875aa0c19cf75aa4536c70cf1dce31fc9b5a90b698e344c771fc9b0db24e1e8363b0c6790b51cfe338c26395d5152d2629698481a178d488418ce48a9487c5445195522457230c19d4a349230b3ac2fc5475a1c3f8d69b44c43937035aafc399a62d906244d3254654d838e1675b1c2286aaaa2a72922d30451949169bdc25536cf2b8e33ac4d92275b4c72b0cfe2a4eb2fcd69f)))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 0 238 (0x80000001004000400000000008000000000000, 0x2109c6109421084200042100000000000000) :=
(br 76
(br 117 (k 6 15 0x50c549529469bb44cdde8f92e26d5e930bf5a8e63b8fe4b9264d8bf21ca138d316998e47d3f0b0e3638e3579230325638c9398897a19430f1dafb) (br 125 (k 7 17 0x10b36c73474b94b91a294b94895249b3ce327ca704f11acf24d2e38d22c30e35487330ca746936af095679ee3dc7bb8e2e14241d152d94a4e4dc911b63e9984a94af723acf47e1225c9323cf727e16d3) (br 133 (k 8 17 0x17c736d813ec643b1d2617f3169a9431cb5246629b0a5699c64dd3c52a2a488914a4a55a9a643c34b0e27b1c5a94a81a4443d9e49a069734e62244a516a53a5331bb871cc5675553726343262aaa6f7922b3d16a48c342461a72a7b2d1c69ea8729a2881a5cd3a7b0c63849936c77792e26ced5f8c326c7792eb518e4ba9db61229b24c9729c9f7b8c336d9e1ee8f4ac52a2abf19e83254a127da70909b30d4a38c9734d2676cec14acf5f936262bf29db67b9a616ac326ca7718a92461b27) (k 8 15 0x31c29c579da5398e5629d0614e632d8bf206af35b8c7194e16d5e35a4c0ba4ab8d8e22a359f281b8d174ad5e5fa6c295de287177ba468f8958d28fc752728eb98a895a86279ac8f47c498d621d4b3f895a6715679f2ef84871926679ef1d3b44dc8d17256cdc7e06d322a9492b6794e26cc72461a52c8496286cad3b26d178181fd9f2b26e1e2fcc72bc910912d5370f71b0c8c82be4ea1d1c9b244959231747cf704d99f273dd6a4bbbe1a1daada2a94cac49a524b8b56794eef48c29c9b95a72f747e124c499ae661aaa86a62bf26a49c4d8ca41aa491136b5988b949e3211a8cabc9b31c9186b8c3f9ee639064b98630d7e4dcac26d26619c73787887cc5231230d17f090e657a6284c7e06db))))
(br 156
(k 7 13 0x2ec71a4e698db2ace333cbb7b826d76b1315df0d09dc5dc6559a6f948c48d1f2eca753d377b986142bb26d4b142d336ddf0910919f0d45e9e4357e19e6dc35c6434e148d55779213e5094354b4b5179b82fcd6559366dc752d48e7a15ebb1a74b17eab1374855e39b6e3f031b661a46538db719ef0f)
(br 166
(br 135 (k 5 8 0xaf4dab63852751616e310b5f8a971a6edb1b69194e71bdc2d4916195e7b9b6fb) (br 129 (k 7 19 0x4351d0a7a62a8b95755563aa2a6a96a2e4c64251e1b5931aa8917504ed54e24515551d4c53c91d54de414a692a63a85a829aa2e3ee43692cac288a2a90d4c54a53c9b2fc693468a2fdca3967b09127988cf49d177d95542cc59ea6ef9) (k 8 18 0x1c62acbb38dee45e4e30cd336dde16a9aacaa2b8e470d232126e32ae2ef9276276ef679299989b385865584d94e4b976ef395b693a461cadb3de2f0914739652868bb396465c4f916a3aacb0d8e8ed908972bc4daee2efb156425315d9223b5354f93b38531aa909728bcaa276a527d3941f552294b526cab849f2912343953536d22329642fce334e8e4a6aab19ca21d76810ea4891aa124e70ac46a2ecdb244e313626db652d2371b1c971b655bdc38cc363b4d2727833ec6b8a44698a763a7c71d1c91a6abb394d22ec9125d3349c719b699afc36d7ed3418f71e45f92655942d321298aeda30b)))
(br 176
(br 36 (k 7 14 0xd34ed2748c69a6cab30c435ee61a12db1b64d95661c5c48d273de1a90a3a9e8792a6321ee93a2e91b84c34762a24f0d4853d465f2e324e9da1242493aa4a12c46a2a402212db2ace334c9e49c8c8f25492e69d8d551c669d1c9ea1243a7661936bb349a30b25a1a3091e4a98692377868c75354b50b48e7a9bc0c93a6e90857a1d354850d8e91d48d278492785886b0e96e345dde45d96b653b62efb) (br 26 (k 7 15 0x4d5414353d1ef151f68694b1d121819f686a2b5923a8aa167da1b892422f3318b8ed2c43128e69244652361a435275654f0a785cc4af8aaa44b4bb86a428bd243e8da2ac9b2d4af489633ed472ece5548af2ecb5145a25f4e54747dd658950c24276708e15293655c2c71bdd22455513149dbb55207a5ac351542d63191554f552475426887d2bd62f90ab7ba2e7c92748d1d3be0633ced29df6b9) (br 6 (k 7 15 0x390f4a12d44d1b49109a2b9f49508d548a1848f25ca0c45d1571935394958188d1f4797de1c136a9144da3c94a4a93cd10ed2a92a529a46395e5a8a931c972d4afa3883aa8b1294b52552238c4f344694f855114c52d4955d8911b5ca5d) (k 8 19 0x98a4f0b3e467a5a4b6470919e51d635564e2c65b0d24e7b8ed7d9f285c842bd062e5091e52231d3e1c6775a434beccf5d8b172c5c1db0b548d23bed2ac8691e4d17b8db45d233de13151de8b81f1dccf396167c8e12e4697bc64424e15d9361df096d9a693a467c877a4f0d1f299a4f17455c63850953d3b4c5270a52ad2233cef4f8efa38c326d76690e336d8e5d92e69a4e4f19e5fa4e719a6833461631490ae46d9e462c24f921a77a7a12aeab28912e58a9a92a32a0c5c9f201212b49727c93c3e47d2e4ea6292a692127c972d18194f5153b49c50c24b9152369225a93c425227c8a21f4a5549720126a2e9b64ecb97685b26d4a6924e5cb45ee2132326a3bd0e9bc7476c843aaca76c3493c2cc68bbbcaca76c5df621))))
(br 186
(br 36 (k 8 16 0x283092f22cbe44d97eb921636cf745d0b8690d45d09a49159e86336d0b45e6e2bca77d90b4dc6315c87778db8793c4dd3d81a4e7ca128aa2e0bd174dd217d8fb2073721dde36e1f870d621691b84872bd76318654f4776d8d3558ab5f8bb2c4b52aca1474af71c7c86a1e7d8f254935c8b123b4fb2a642849212aaa3c35171c70fa489e937034550f3ed7269071a7ca5284ab488f24b8a757909474f95d96ad1) (br 16 (k 7 17 0x1b61c902529da4850f43692344a121a87d2712692d42d502708a2315222c943090919395e4d4b57094a314e5244b584aa4879f6a79366897eb92463154a768caf921617e679b6779ee372e2709f50f848a4c268253c7738e2e0dc1316c9ea452143df62bc9b2446d9f6b97687914b0921eb96190f3dcaf34cbb6887dc25214d56a5d) (br 6 (k 7 13 0x3798a589544d14445612122552943d54a042a98a8d091424b27ca54549a2489625c9f413439b28e59e8e342d0f8a8812e4a12a5da2eca9589a416aa92e4d11a4fa529420a2b51c65fb94a548891062694a8ab2c448aa469408f25d) (k 8 17 0x23f3123f2d26296c2c85c9c859ee7c9f72107dd65415265a9a9791d4c52ab0b989317cc5c29e5fc7d17a29da1d47dd94ed96855c7cef3dcdb3eca4cb67b090cf7187527cee328694d97e195a30d1de858ef84927424d17bc54127376d9ee7d8b571c3c3ed22509a2408ca4689ecc5551a67bc54879f71d0d398a3a90aab0d0812ca62508ed68d64d209198a7aaa8d1ac9a4b51c836e1e7dcc44547d989a39143712194b5bc92149d1f3bcf73ec4c6ab170c598a430fa489ea6a96c2cf72aa76a7a96c0c9a98a5aaab0d0cf3b4a718dc649e167bc55520e554a3a4b84a57d5c6995e7b9fc295025793654942c71ee7da447dad50f8491f26296b8cfb1f7170fe63c0c4f52258c2c7da3e98c850f7c8f72acfb1da7da6c7dd3c57b44619a648afd7235))))
(br 196 (br 26 (k 7 14 0x2c639b6c39aecab1b6c18c6fb2169390d77a1e2bcb9245f6c32168fa4e3e5de7db4c244af385527c8d2689424d50d43e92344818cb8c5563aaea6a4fe5a909217cc0c98aa2a4a52254a91145519485a928ca94e596afa2a498da5492e498a9e5cab27bc666a4a48ba825ca6af73e51f26aa0a4e859f30343eaa86884a44512048cac47197e3baa62a5d) (br 16 (k 7 14 0x2ec6330d0b17627054ab2323ee2e3ed9e8582b3510d2d586488ab8ea12810c56995661a9426e128c91d555651d4a539495ce8b934519b491d9a8cadb0b67d963425b642576ed18633cab2ecc331c77a7855b85272bcc3718a1144b1244b913c694d863c2d0343cb55f8ca435714b535277498c8554543d1b4bb2d5a25d) (br 6 (k 7 15 0x30c3ed9e559766198e3bd3c5792261b8c619566da1f190e581a1ebf0d2528fa1f6b51a5229b16a48b4471886b8e2e4ed2785a1e142e353c9b7d8ef4dcfb53c1d15e3eb8c9b1dc40973192784ab8c7726c86a1f4929258e45150fa4ac647dae4d23bc9b9df031c63ba6ea7936fb1b70fc387dd3c29b4cab36c69c64bf1dc8aa3a57b8e3e2ecaf2d476a45a249) (k 8 14 0x939a3154648b9de619b70d1a636def091a6f91ee4c519284d1b48db38cee30ca54259e728f793c2c9b9c67bc3c619561bcc349d0f5f8a9328b94d9411bdc668c0c1cb3129e9bcb62e28b172d6528f9359092d49d218192d84921868c387bec18e5495f632c6736d867c2cdb5d9560efa1aecab36d8318df642d2718e93a1aef1769395e679da53bed0f6190b0d185c7d2721a7cbbc5da1684beda6137271f686a2a87c7443e928e8fb43d0d475428aa32e118e5db0c7dabdc60bbc3c3490a1aaabecef2433700484af238d425cc7c8ea124b51d5c9a48e9da86a8290b460649)))) (k 7 18 0x7dd25514c5290489459518a692055938612a090f7c91f1cb0b43e5258d591637d90d14ed216878fb43d456450b5f6423de333504dd0ba4a8298d95d56d71a9ab4a1629f20c4a936bb1ef0fa2c341cb29859214dd1f4d5ee7c93187826c84f9515414d607551194a4e5858cf3b4db49d2347c72c5e123850933d27395ee152db3de1f15)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_5 : ClosedState 0 238 (0x80000001004000400000000000400000000000, 0x2109c6109421084200042108000000000000) :=
(br 76
(br 114 (k 7 12 0x71a7c4fac436d2e25d86a50af34b2aac83227aaca6b19455221b6cf24e1210bb2c648cca43f8a54a8f097619526387f15d5e771095868aaaa6a212af27e2a64459466527d0c736e167b8b2a7a9ac2d0f8c90b53485cf61238df2b9) (br 72 (k 8 13 0xbf0b43ccf2c4f74f433cc74d8cf3ace35f8479370f434f7578bf1c677b0c5fbad3e15e353dd63152167da1e7b96215e7d34471a3c85ac6849ee57a6c838a8942bdb6718b27bd1418e43418bf24cc327cd617f31ba871c2d0316cfb479362173d1d71523c9b3b61223d5e7bad4438de36c3999e3190e394786f688bf2f8679c63512e1390b938cf23875064c52d0a635a5624ccf1e57e39c686190e6b344631a416c5135843348c618ef283268c2a5) (br 65 (k 7 19 0x5721c8f3bceb067a84b1a2aaa9aa2a24ebf30cef52a66759e4610a52e49f8ba8e7f21a358678c65a30c2948136e1693b3c3f9d6d3a2818cc5414e52d47eea2c4a50286792d8ba3e87d1481a169493187d9447e6296dd5191286a2a226a966a2c4a5328c333cdb8a91530a5c5c9424b8c24d4f2c707db0cdb0e643b3cc79f87d9c6a521c9b3ac8624c570691dcb627b3c6d9d6619ac732062da9a859fe12b5) (k 8 15 0x184679eeb517e479e47f3ac678eb21c9b5faa40fa328f2bf1dca123db67d9d67ba5c1dd5e23c6d986af424f73f8f2758b92848f6386518e579d66d8d5523d17e899c67d9d62d4c7618c72c47f09218abc0ff454d51524a5c1a46f2057e50ad41fc771f57e49aa4689425c9b65636ceb3ece30dac30315796a548db2ba38c7045579727f25c6d1b675ad672590652559e1fcf71e4b50a6a6c5318c6b3f8f2af2e5c638c973bdf61ac9b136af31dd60f2e33dc3ec9b3e8da3cb3cb11367f6983bce62d8863f936cf0fe3c95ee30fe579ad869f))))
(br 135
(k 7 11 0x435134f489b0c9ea6227719435315f9631265db0cd19b9152c494bb454aee26db0912a5b645c9b4cd4b344b6292c3385274c6165fc579dd3d5db8c57a66919376d9c6f711742c718eeb990e85b85763b537177314353d1270961879394af1369eaa5b6fb)
(br 114 (k 6 13 0x1768fb6cef0e38bc0cfb2328aa4ef70fb2c5b6779c67bca5230c348d2781a2a7bb3c0f319619720873ed766d9a6a9294ab848bb36ce334cc747e2693c2c719a633e167d976f9) (br 93 (k 8 15 0x1034dbec32b6c15643b84a926df644d2347cfb6985725d171ddb623f0d3ed1540dc6af061c5df662917719a69f049a6aa3a6f0b36cf93b91544cae2acdb4b868c2499b26c3ac64bdfc7c8f28492e770d14a613693ee2eef13e3798613e4d98649dfd694f6068590b30dde385352a49525db6c7047c45a2a2aa9152b525ca1849094383fc2cd340cef6183998691a6b0b34c84bed36cf0ee9e92350c48d2240a6c2453655b4cc52a6124552347d213e4fb40cbfb330b1f71770909384c526d5ef7) (br 79 (k 7 16 0x489c65f9cc79156a913c5b09b67bdc124fa379423285330cab18c871bc694889e2d906368ed49c911a4a105c84bdc87398fb1268996cf2d3062a7b3753d1f81a2627661a4f0b26d13698d347dee1866b26dc6c7) (br 65 (k 6 13 0x4bb0c18629a5d9ea1042e122dc0cfb679c661ad4ab0cf1cd42465725fb4c71a064ba2e25d177dabc1ac5b5092e40d6ac7) (br 72 (br 163 (k 5 12 0x123455ee8fb6d131b62da970342cfb17e5799e7db0c5797eab1566da9e7da16e3) (br 156 (k 5 10 0x90c0d191dea2a669ea3e76c247196276c3469be47196313) (k 8 21 0x8abdd1f3bcbf55d3731c8730d2333cf924247e1a89a2b551358ca7a86a2a91a3e4f60630dc6899f64b4fb3e5211f298c5c3aa3e26aca769630d44cb48f315aa8bc47c5e71a267da7a0b190a3e2f0edbac3513152acad315aaea4819f69ea2644d6271a2a618d331cf74d6164559e7c90347d135053d3e535095baac30d1f2bc963212b23cc56aa3ec9e9f6e3212d31db13d4edc33d62514b5bca7a15eb91e4a7a1aa0a43792629a9346399eed21a89ac53daae6c0eb2d5353dbab4a1d6caa29135296a5a53d8a8989f2750eb495053d0f940ceb212c276a830d5147ca94b50f315aae34516f242ccfb29629e8f78a83aaf258c851f29290a829a9f298c5c969f3132d21d545154edbaa9b0d2f261ad2acc56ab7f0d185a3e36cab34caf7b8af34cc3768f7588d130c85a6d9e36d191e5590db54d3dc763))) (k 7 15 0xd12b25915e899f729162f90a52858e1f55e36ae45892e579e42e4e125459205a63692e25cf224c6b2ad5f471564b9f6358db1ac97c98923e4578dab9142859e6ab7f0da3c8a12958e3455e5a87931c84ad435abe8f7112e368f20dab915e794a6ab630c715542529562d81f572558b2753f9622c45b3c8588b93c9d55e186a11e4559652e4256b39))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_6 : ClosedState 0 238 (0x80000001004000400000000000000000000000, 0x2109c6109421084200042108400000000000) :=
(br 41
(br 76
(br 114 (k 6 12 0x1c6cf0f940d0f33dc6af216c714f4ee16898d6848c752dde81b0c8fa127c83f9c6c727e16d31267195e7bbec16d4d4dd5e43d370509fce347c2d8e679ee2a54edb) (br 72 (k 6 11 0x10b2c4f71b6639de4fcaf1e5c6276db7bc547bd1436e7e3b61223c6326d5e7bad4144793fa660de2fafc34a3c379863ca0c3cde5c6498c218e8f20ddaa5) (br 79 (k 6 11 0x3dcef2fcaf44cfb10b6789b4edee2bd6206f899647d20c9b1b4fed31525a8358767f57972e305aa1c4f678fe3594ec3) (k 8 17 0xe35798e75a55551a7454d475ad481a9634d0371a762bca97d89b424fb7590330ce30ed4b0af2544569bed3b0c381a2a84bacb256d4b4ecc312efb1029b3ac261d7350f79a94f6b14f2324c8115e699523d108f73eceb17c7463952698952e49b5794e31c9734caf0af2a51a368d43992e549146998e54994639de7d99e499d669a544aad4b32b0e3679b65f8c3092548c2465354dca91eb6cfb26d5e1264dabcc3758c32bc8f26cf75a90b18cc32265f91edb0f740d0243a6d8e4b82047a731b46d9f6859e4eb0932caa447936b525c4226ce32fcc329ceb1c67b9b6c725c5f0f17e47936398a71e58e087b3c7f5286545562539e4329852e2c4759fce326cdb1dac724ca7548719b66399f3f1b66790c2b99e3fc256a83))))
(br 156
(k 7 16 0xab16c8789b8d2334ccf117719a61e4b17785cbbcd3316270d11f6da466786f51c9336ddf09266435b671a4618b09396328bbdc6795e699864991760d132bc8bb0ccf24d7624ccf1d849aecb61c66b0ee9614a5cb85512345099e7bb4d356d8ed2c5332ecf73bd3638d133be77032265f8af244bb6d9ee186bb36dc70f)
(br 166
(br 36 (k 8 21 0xb91cc3ead465122a524294d5535172e50912049f2ed6351cea0aaaa1ee12c653d4a50d5152d628ca3eccf5a8db1bc817290d2e4e19a8b29ca9a98a912c4b92a4315225ca942c502a118e5d95e399d45aa6a7d1948d1aeec3a90250804228af29cb53a94a1946643875318c334d3e1dc871d5564f0e33e4f74dc849f2fb8ea6a94a420f738ef2b29631d315218690d525378b9093e6322fce387e1c34cfb3dd22879ca156a931c914f8cf1ca9ad6c575d5415d9a42ec9f8495d2d676294b548e3a4de8ad1) (br 26 (k 7 13 0x1dc7316c97549626910f395522c4bf4b8e5164fe8107f33d0658a3a204511a576176551ccd12e4511a53e7d0be378d2a10fe399d46d8ae40c9f43cc745dc60fc573f8579d4b5395357b8394f434a3275594b54d57622eaf27cbf17671bdd623858a9126a628ea8d) (k 8 18 0xaf2a4b513e4690e730b63c9350947a9125c408b2398b12d4af3a85c9f2751dc732052225c6b1d4733e4e1328699d48115e9321cf24f176579a66385718d2e48a0c2c451578832047d548a5398db43cbb4ecfb3c83cb6c9f34cab38c395b6439566193e5fac4bb315222952f870c5134751f4652068e466464f66a1545c9d47d195da3b44895e753154a690751a522d1106318629bc7720caa2ec832c855134511e8af0c4a92e42aa45554d4c5144fa68891528555085d96a4be1c5a8b23192e2da0c358fa2c93cd140876a52589297295472963350912c4a172a6a251522d862488ed2aa94509147d3489495450b95353151a14253d14255d565162a8cd448b14f20d)))
(br 176
(br 36 (k 7 14 0x15747578f2368fe6396a7510d96a829ea6a8aa4238cfb15eaba38e32aec638d158ea447b88d3bc911bc5b1b473698c344ce363a7c3ee2e709f22b956678c333caba390342e6a0b69bbbcf72067da2717242f93787b9148996d374850b6d8a12c44f345dabb04e48489c2db61423561cde2a4912854ae5) (br 6 (k 6 11 0x12e3ed5e5a98e8327a7b9da5898a9107d235522d86d1f49563869345225aa7c85a6a6d9da49aec3689ee502aa44a1234451c86d254522a46d47463976188b636a7c52a44d22447d234a235) (br 16 (k 8 15 0x14918e67c8c6199eed1ee930e5859f27da945d9b620c9f5c8bb678bb7d91a5f44f295cb9d13e5d8db51ca513dca312aa8695258a3a476428c8ef8ada4475153ed722e6d2a4a33350a26515e5a952be8e516c4548422a43b75a4656d8692a4348ea913154a12abb1d49128363555da2969ec7489d8d4f19646217195a5499aec4368972bcc7418792bc6d2d4ea14adb2c4572ac52a1d220da3e91aa934c699de7ba44b54f8769b6a95e49326a79525193e57615e54a4d7d2173536ca572d5c489422bc97235720f748da5b96a5492e431348510c64b9a4438ae318d27d548b912632c25491266dacb793c90b16d217c8f92a56b75) (k 8 17 0xa92e4753443a91aa109f549a25c8ca508ea3918e1b5768e8c72ec6d4f8ea6916a5487a39944456d221d52a491742d138c9724759d1fe129108ca9284a445ca928c9f25a9526d1546514875114b51548d194722a462244f909f4894a3e91ab912246aa4d1288ab0a5b1a447cd544b95f4747430d8e69a7c6395e75226ad8aebb34d5c0b9489d46d2a4651485528445234849d4651c85ca44f90f4b512246aa4a225c424d33de16438b6912aa8e8d32453e5d954485b68997e6d34ec41547d488625087d194a123552122755c8757c8971a68e95e4b976550c5cd92e58a4439a3a4f8c4d375))))
(br 186 (br 16 (k 8 18 0xdb504f948ca51564da1c4d956bc8bc29d0fa52a2a0cdc7dc842e4ea2c8a916502328f24f25a9aa1a5463a90f544b952011210c64f6d9499a8468e64626c7d409da1b0fa286123c90d426927cc7c27aaaa86d27c862c34f94f5354b69290a8269075254a54889b5792e5ab441445928612454c53364ba4448c2448b9431348812343ea443d0fa58aec8994a9da7c59395522442c4c5489d572055232a2628caa53b5f235) (br 6 (k 7 19 0x1bc5b17c7720c2a9653b54a69122510b54887a591222a8a22c8d2810b218902244b10c4d29512258972288d27d15e399a64b9528d12a454b122ecf29e6e1e45e3ec3b2ac9b438fb908bb17c1543d4894a6f1dc871447303d4886e5790e3996439a548d2922c9f48e9e63e18c9e32290b06b4a854121e5d9cb492e4d22047d1e5a249) (br 26 (k 8 17 0xaf1a63fa447321c2c522638589552e25c8d2bc871f4b6399ca1cc62242a13454124898aab69437126914f86a76988f73ee4225cc72bcf718e9f8b90d4ed3187d24294ab2d502454f7674c51fd2225c912d5a23eccf36d430918e57ac6b8881aa8db1f5221e85aa4465234b222684b6cab33d76106c71dad31da91bdd3e22f0944d354c5caa9152508b2468d30492798e1eabc7f3a8c736d2240d0f15e87bed13d48ef1b6af43f2e0de911544f1a48d4d90f5f89168ae42444d144751948d11a5bbc8e33ecab26d0e4b61647cfb43e42f9) (k 7 18 0x5796a4a9d4a50cc4da1c9f2ac3f90e6313548448c3692212a4a42bb12a52a7ce55083c9d49f5c9a42c4793a90221cc64254134f5433c2facb369d99ba3b06d6b12526ca51ca57ca821a6f748d093ed0f40d1345e6e19efb0ecab26d0e43467bee438715e42da634caf7d8913949bc75b625d562ac9f3e53720684a2e55d8d2126b0b33d771f24243e76b183ad9551624f98493d3e53510f514863ad1)))) (k 8 18 0x790b1578f2368fe204796396a7516385a2e84a26819f27d8f94d6aa232f738d158ea441bc3790e9116c6d1ee736991338d8e9f09b6395e4b9ee424f9565194351d12a8ea532121b494d46a21aa1212d11a248c66d21cc9b2bcc344c1e6f250c24f940d1a0e66d8f2ef31ce33dcee23a9abbd173dcaf7d89b67aec2ed0b719f62ece37b8a5284c72a457952bb6dc3c3c8f92a4b11e722425425c8912e4798ca92e5))))))
(br 36
(br 76
(k 8 16 0x27c538e72b13e5f94f0b0b92a58e5a92253887c74f915c6f33d5e5f96c23b034355e5f9ac2448f27c3b4b189a2e84abcb627c9785877a7c4725caf23ce61bc810bf529723ea44e535b4c122973945892a9f6988d11e71b4d5e53bec6989f20684abcd625d0f39bac849d65c81cd1ea52d522244731e83f87aaf1dcc71cc97958579527f0fa50a5c719628f1ce1e11e3eabc2167f478c2c7728b93945792e6b53b6c678f23f90e4f82cd155519e58aa335294478fe3b8fae527d5e31c8f2bc3fa7da60879a9b64096467a7d2e17258c54e507347a95222fc588d68f5ab0c548fe7596a12a759fc6d43ca92d4af16a57d8d5515e6996b391525a95f2b1e85798e65254b50a92d4720acd45a9bd3e1ee2e613155547bd14184ee39ad5229b)
(br 156
(k 7 15 0x276e34cc6396a579b64d9335d8f73bda63bcdb3b5870d136559a6f948c5da6e1bcdb77a4e36e3e918ab30e2f0916262917176db848bb10ea6b8cd37cc4c26ce32fe3a96a4638c7cb1463a2ebb8991d33d234b513555de156a5b8c7334c37a8e6795691a6a7caec4b48abcb6e3e424f99b870a8a7cc7e4230ccf3146d976ed86c0c2c4bb6d91349d3d719ef0f)
(br 176
(br 114 (k 5 7 0x50962db3e4c389e271ee2846a45cf9c39bc488fa5c942a5) (br 93 (k 8 16 0x2a4b13e4899f6819131627caaa35378c33e50b33e8e3ed0342e6a3dcaf33e462bcc3425b6285dbbb152011f6899651d4ed4f4c584a6a213374f4e344e2a42e423bd1338c71bde321e4957c9a48ba328a9f28ea8e8591551d0bbe83e914351d4656d8fb40d0b9a86dbdc9f31e46284b17686d1de731393c6790361b361ae8e559039a8e33dd13918c729a9bbbcd328691bdcde40cfb22f1376839915376de1c4f612b4a82a49f2d1) (k 8 15 0x3dd1738d1340c42503619da314a5379a4619c6a59b655e1c6d90e619564f1723ca12d10a91e61a4b551515414f6268a9151630b909f3552167ba26819c67d844d5e750eac36d915485560d46913cb61865f9ac5b2ac5e34ce3216c33ecab16c7b4714a268e32c469344aa254f23e8af2ac790f2e333ca7454b12d4ea1a255254a51f42bd727c9623c87d349a275108c72d47199e2d4c358a2a911786d98e69956f70f2e316a54ac5151ec74398f2278b67b8a91bc5b1b454942731e5a630d6a34cc344c898a548d3685b8d8e9f)))
(br 166 (br 104 (k 5 11 0x7d11d486ea1e47aae9d44513e52d14a8cd46519e5797eb5) (br 195 (k 7 14 0x4ec7ba96e30e345c575799e778af69bec879f61fccf398bf1d9a661852a44652044096275394d6db27a1d43a96a918e91d436aa31cb52a53e31cc32fe1e9b13b48cdb87a2ea09f29ea6a43e5228a32952b2aaa5ade45a9caa18e8ef43e32bb1592a4f98ea6a3be1290a2eab) (k 8 20 0x24494a137913d4852254a6b1913e8e9cab9284244b9554ea9a848d7443e329ee35454b58a1f4812856a1e4ca12250a92e32fc657285aaca72a6a2bd8a91122b12e4a90731bd225ca9417d0239a841f284a44d61fcaf2b8c65c8b2589d45c979488ea7d1948d1a8a52a4b12e4a100eec50c572adee8188cabc9b29d0f6d9de0c6db40cef26d8e136fb16aef40d863bcaf698314ea3e8b2911ee189a672a0440ac4a17193c8e9f29ea6a90876c253d38d354a52129e9da131743ca3a1f0da488ea52e31567726d3d5084f97687b1442d1733cf74893e8ea1ea54d63234d7269))) (br 206 (k 8 20 0x1194d47d9f281a6b5516a8a86d454b53a88fc0d134251548c7440c793ddc67d8b56195618a76a44a11f6a91b47969a7c86a4250a928caaa18e8745c7795c819a70b0bec3206cf408fb40d1330ca19de849f689a0717122f9119c39214663e34d657d378868cb451d486a5515555b630d0944dda465154766abb09b52c5b42dc63449b1dc57b8df67b87f38d1340cc318c5b2edb70f242485095cc652ff225c9598c942a4b946a4a12e6b2849a2c896b5959531453d3f8ed6569bc90f1c67b9f687a271da891f14b515a5457c9daaaaba164916350f394eda4a8243c3e57d3a9624a98b55394aca167ca835d3b51d9088e9ca87d4521213415562a176878952d4a91563b59644bc9272a4c53851f50eb32111f5d97e87d251586881a3e869032c97287d65415266b75) (br 216 (k 8 16 0x13d8ea6a869f3692f276a1a1033d8ea2a4765b092aa9ac848aa4258caaa43a92e43b936a10b9ea49b284b94390f90e1e1a2267f226652ab4f0cb1fbcd646391f4f535485761b70d4853d4d61e72aab49176b192d48517a4aab410accb5154a6aa24eb1b4c89b1c71bdd030f23691363953a90de31529529da9ae6c3794a76e34b4a9e9ad553e4a4f9113a2c24b4a1268c55414854921b19187355d847e8b794b44fd4bba96a7514baca5b655a4b494fbcd5489aaab4a33294d5158e8456b2aea6b91284b95549ac6549728e34ed0342cdb15e619b6fb2929dc6484a528cc4e1f89) (br 226 (k 8 20 0x13d8ea8aaaa43693e49ea2f090a2da63a8aa1ad690d52df2908295f31d3b6aaae8a2c250d456cb791727354229f1d57515516f244d37d48b131515aa88ac7535c28772f27ca42e3156bf1963e32a3e9430d554d3590bb86a7a5565a434fb90923848e387896b8e2e425178f92d4d5a34926a2167da2f295254545535436aac6869c2cf744d0352ce33ec819c63bd86db1b661a527097eab17e5b0db30cd62fd562d8bc8590b619f62d9563da38699ee4d606911b4699e469aa4b511371876698b64d536c74f80e4ed84a2a90ad27cd14424f9436b3192bab291f50e8b2921a7ca528cd247ca1b5510361cd5761f271ab3454855522686a128cad3652f24d0ca5a89a8cacab4a5b8d13784a3289ca5158e91329286a26e30f28494e578792bdc66dbec71bdc8ec0e1e26a50e44292e5a90af29522349723cc6487d25cb89) (br 196 (k 8 18 0x8cd3d694d4345694b8da3c98e545355a5414a55e5a9153e53548d54859ee89a06719f640ce31dec36d890b6cc34a4e12fd562fcb61b6619acab16c5e44d033ec57b0c5b2ac7b471ee53a2a14a5594e57ae497344811e4b53a8a51e4a129cab25cb52a45e5d55516a3a89aaade484a27651c68cad2b2e351548c741f689b4cf71c703488da34cf22fc769f6d3548f75a844cd6e30ecd316c52a6a9b63a7c858a78e7437d9b63ed1f42c4dbbcaf6986999f0b212fb619192bc2d9a70d232a39daf922e57a3efb718aac750d50535486064548e9f2aeaa2a0a528a92984de47ca2a8ea521a9297d8a4a146626bb10326d5b52c630de3196d0b718af3449b1dc5492257b8df61c28eb8dee0fe899cce340cc31226318e5b2edb70f2b2aa829652aca6a8aaa4792c7225097214a912e4798ca92e5) (k 8 24 0xa0c24f917eb9081292709022c9d4709e47d718558bce39e86b15cee2347d4d8f9254a91e4a53293c7da265456914f50d49dcb926354743d5d555154777a53f535921aa4eb4a7a7a43d3da4d94179f6ed0554897254be541bc88494f50eb2a49f379d28ab30c559dc5d8c635956e32fc589949b438b490facaab0d5053d4d484c552d2b2b4c766e5246d9370d19e76bee438713db48227ca122858513786ab7a955411ac87dc24f94b5352aa38e1f0d4f69222f49a09a4638c63f9ee5786b698d32bca77d8af34c8e8de736d8b52bc9734cbf5581bcdb84a6a8acf439a06698461586621994899dc5a9f68995ee35dc7c0d38eb52815f612b4a424b535486925c8a2a7b6942549348d4afb09484a2a083c9bca53b5f2d1)))))))))
(br 76
(br 114 (k 7 16 0xef13d8ea76aea2e8aa1e53d2785b8c2bc8f45c9f71a1687c4c1952b38d9e38d5f032162530b71844d3b85b1dde81b0c25cb5619ee38c932a55e77bec578ca0b1a29de48a5c359de5c9fc6f33c9f31d0642cfb478c714acf27d4233ce3454fad319e7b871a848363812a52a52c51e09347906c75c83ea5c5c96ac761816d4d3f9268f1133ed512d88a9b9f55e2127da06c317c4ba94b91f6af2a54edb) (br 72 (br 82 (k 7 13 0x17c12a3c1ac4a578d4830af358ae2f8c6498d34187b9ac6317d024d08134c9a419a2ed0832b8eb2889e30c27a3c1fd1e632167199e832681e89a8f20dda6907a0e8be419da7919e719794d49a2f82261) (k 8 20 0x13e91abc790bf2e4b127e7e2833fba93b968f30b09b2fdd631c9f8599e17ddf0943477909515272573b43db628a93b6d1d71bdc85a1e679627b91d4667a1b68b9c677a2686cfc85cb48b8c387abc639866795f091b671bde2a7c8d42b8c2408a24fc9f0f48f14410d0635843478e4b205915c51588d41a09c610e41bcb23d0883523c9b0a85b0f4691445210c3d07a8108610c7a610e82ccfc2c8f41a9a48e9844a184811441e88f1c964110b6288d24d87a290541e83d4084330874859f225ba8218d41446a9b168691ac9b23c7f21c9a0d20fe1c926bf15cc7419364790e4d08326874269da2d11585a3e3ec3bb6d9e3584837a6c8723d5e0776d98e37a6deeb5)) (br 79 (k 8 15 0x7587f285a66d25caf021164693eaa40723495c473e9e4508a91f42a8d08f1446f20d8e348f2578f43f8a26395e1a5520e4514682cb1c9711e5fb4cda1fc6392e6d144fa1514f4b19a9b4510ed2c66a3daa8d45886794e6d638470cf1c9093adda91b4cf25787906d1cda6ed1bd2e2c4a738ccf0d64194f231621515f4714e6f548a73dccf0f25495f47054579a7231beea2c4369eec71d647519699e461a5c0d67d3cabc7195e75aa66a651a6468fb3e8da618e334ceb454b2a9b0ba39590a8a730c6786b29d8625ca985d1c1532875b1caf34c6395e6999646451c67587f1e5a620c9b63a546398667851166a2188859da7db3e127b95eb5) (br 65 (k 8 18 0x43afc8f14f5f9d64d88e6798647a8e7f11e730d62f8a53487229c9a408b20575290e398d2450ae348be7d14a348222b8944d4d4618693bc7353861ccceb43d4a65454f20a71cd096d915351de6530a5c38d72768fe5392e29cf2c72163ae1e469313ac6d872408a21a4b246c546a14edb48c93228e31b6779f67193639a9c93328d343c3f8d653dc61bc6286afd4aa91864d9025284bb0c81a1e4b9d6bf0d6528d23990ecf1b675b1c3487a548e6279020d9f8bf1363790e75b1c1fd4acf21863942ed1865fb3c499da0e6ef2470b679949503fb6c571bccf31cd2398cf1ad865920612b5) (br 135 (k 8 20 0x5c8ca539b4610936d97ea910b719f66d9e46d90e399ee539267f1b67d99e7bad4eb08f6d9f6759ee9707f26d7e1724792a349cc7721c451345110e611ee6d9867f2566d9f679578af3eca1758499860ee9b2fdb6430c429d9f091c66dbdc3b91e348de43abc6d88f618a7319e58e2168bb8cf733cfb19e5395e933ac408f25fb6d523d0811e8c33c8735e4b9308da126a5455527587b90e61a6c3bafc8f5a8c33acf74b85c90e3b91e4a88a73144691e55e2115b24ca945d2b42dc67b99e5f9f60fe378ee4b8c21f4862a52639abc5ac243fae5b62d4db24c737587d2046d15e758af229fcc711e50ad58659) (k 8 15 0x1846d24e469a745554578c2954d4988d2a290330e1275ad43dd1369a066186b718c334d173de9638cd330c819d8a9114952d5f640d15425d61a67bd6c7797e678af63c815ada661cec8190d7ba6c26d5e9996a54bec5fa127dbac7a0e6468ee4a9846d2a4b5204399867d9d61264391e736986988a619cc511a55e3c9523d10826da634d86ef2764db8c4d8d6f71525abec5f9f689bac5f1d0cf26cf73ed5e758b926c4d99e61a85a64a5156395244ceb246db1a63b46963c2c5ca3a57bdc4b9530d15e549d634ca92be2a45481aa8d43f8ee3997147545308bf548612a6aa45135308c73695265069a6a6123519232398f55e1843d63a54578734aad4b32b))))))
(br 156
(k 8 19 0x176558bb2bdc669c4c314628ff1771a4e698d336e261737916a9392eb1315df0d1130e189c7d236d99e1223c8e419576539bc69a269317648b6ddf0904f97250b4c9b24cab2ec539b668b8e1a13ed312e4893e9b2bc9307f6992657aac9bc8c48aee12176e38bbdc38c9e9c68694e474cf48d55435de38c938f84bb1cd330e276b17e6892615f6b71e2c77a3e89a977b35931554ef44d4f9d91f4f5375442958e6195e48b845c95e50b4d356d8a7bdd172d4c3122729a657b8c53b44bf5593744c36c938ea1296a2691cf490a1a579313bd0db49ca9eb8c3e5623c9942bda677b45761ee999da93a7a849f291234a51225a91a52b4436cf93a8da3491aa10d2328ea469427cac418c734893eb94dc0c9ba265f8a88f257ac493226bb6d88ca7a628febb10e9b18ea88d1578f2db719ef0f)
(br 166
(br 26 (k 8 17 0xf43ea7c579d4910ea4258d48e948eb22bcaa27687f1cc33e122c5721bd477ca442ed02588d27c8c4eb75026872910c4a934942245021cc688cf848d22c57291262528d2578e6313a88a23a70ac43487a8119e4fa2ea932d9420d524f8549a47a488ed29c7d294a118e2c9528125aa0a3a588c32a50b9ea44aa22851df291172948d20e8f4eb55172435192e5622a43d16465204a11d5da9eaa3351023de1e2a5764f8ea2943489e2a972c322e5c9bd22c50731c862378a26885721c1565931dee6f4894a0c46f144a53445932837a164399ebb3ec6b18cc312261aad0220542b507321c691bc37954c548942244b9284554a5515287ca44b12e4ea1a65d96b5914b292a4a7b3a5fc2502204cae5) (br 6 (k 8 19 0xa4a6238ccf52a6a43dca5caa4b106d9766f176619f677172832a96a17241962552d47a0d83b98c5f2ac2d8e6511527da120c8e68326935514b10291beca3dddaa5394d268a4416291954e53b448a94d2a11355483486b16c63378631bd065510620cde39ad4769621cc5fa0d6a17e6a3d3452259122152390c45897e279645124637906915a9a23e5414b58d4a6aa5466a27cbb0c4e12c4911458a528d27d1524f529aa89b2fc91a2854c3c83069268aa91528912943d7284b98e832ece505f18c9a2aa458a1443d17e279062c542555aa0412e57a5258d14aa285ca62a349e8d313e579dcbf3468a2c5514f6ea2fcd1128d12feca2c53d5466a2ed0f2458a79) (br 104 (k 5 8 0x2bc5aa5c13c572d4253a8ba96a7520c811e8fa91) (k 8 17 0x26a629f4a11d4652042bcee5f8eaaaa6a7298a329e45d9ca970ea3c9b64084d16c720c6750947a9118a9a8c54d4b50e62d8a22b8c74f178db43e3234ccf5f8464faa9294a12048ca927ca4475718b1144ca830af2e4ea1d48720c8114522464773c8793284d1f22896294972751648d0b2811943ba7a8c8ca79d885c9d4591528d0b28108d9e8ee1e9e43c9f265ba8bb29c9f2ad273dc7babc8989b81b1c8795e63a06c34641ccee32a324dbbc5792254b8eae4f0e334c71bdc3cbbe1a2869bbdca1bbe127c90d0af84973230a184972949f31d48471c5df617e91384a10faa91649ea12c4952909e449a8ef9818c338c9bb6c5d9ca4895e719b6fb87e1c3e9862e5da91894a62ed1f481aa923b28b0bb523a285ca32ed4f66a1e454a458a329234d517205ca0cf3b586912bca93154a69))))
(br 176 (br 6 (k 8 19 0xa53491a3e862a92e4b12845106d549425cd540aa55aa4d2468a9344da5092abb08d549a25c94231cbb3483494a18aa4d1284f92e6aa31cb5a38bc5094a5ac744a8fa0aa6954814aa4a12e4da5aa7c348f41864d5296a4aa6a254b50f48496a4d1b6ca4267a255621bd8a9104d1f522508dae509717e77b4c24d525cb1c7dabcb54184198cab0aa36a1c39a94d114a4a9a5220ed6997ea90d24a8fa368f2c712a528d268a4436ad53e314368f2468faa952446c64509225ac24f922a6925576244a12346d13dca21) (br 16 (br 171 (k 7 14 0x3dca7454b11a66392e5796a830f25598e2e4731e4c7578b11e52e2849b2acda5a9d47d82b9d4956d90b3154a31cf7918b958dda3bc5fda5834d68e910b67b913136e33dd8e344a91e5a626cab5aa7c91afa499b61267738c3690e3ea6d3d548cf23a70aa4723490b436d2a4a32385f2bb0b92a5264666a2a5b61f54ae5) (br 186 (k 7 12 0xa92bc970f2bb1529f39429552154f21e8794f9ca5b14223553691727287a1cc97509092e54942cf93c8539a47d1e552c72d25c98d34a9276ae27cc843e88aa3a691f6d2bca922267dd3d9d1db698491544d722e5091f4f291152b5) (k 8 16 0x14f36c89a953513db8afa4f545768a9a09199a8ed1ed8c8493d4d6c6750e6278b67b927699033dd13639193e56a42c89c8c89a9535b8a7c6399e7b9193e4a92c5da2c4a934526255b6465499aaecb4a128c972549ee1c6899ef454f4755951591895455b65954a9ac7454a9e3ca6a1e6f2b4d5450962548b1505b69a94ae51de89afa28afb2d6463e5195268e1a47d5289f525193e4b97698d454a09da86a8b635c448cdb2968a98aa31d262909f3551b6c3afa2794ae5ce879464b92a463c8c8cd1ca51726884731e46255b652e746209a9115258922689f49523445552689426d22a4a94a69b48a53849ea2a7dae45cda470a2f491ee8ea93199a87914469344ca2b))) (br 171 (k 7 15 0x18e875c436d55525c96250a0c6d87f1f46d5585f1cd651a4553154a4755551cae1a45f1dc731b50e37a443987328f0952461c642b89e39ae5222846231c2b8be27a84a7369d4488ab548f9284d12a5a62acc35aa7c89a2a8590d44d3b4853154a928c8e12bdf2bb2125c8627c95258942e5) (k 8 18 0x2ad5225d625c942830691f465235524a962688692349550aec398e14eca51f48d5496a9f1621e84a1f2a10e4b9369d450b9447515b487d54917a497245d0b2d5138c91547417a6e7f23b6984a440da318e498a76899c29f29465234e5549a25c8395087d3dd0b44cac9c2a0c24358be418da3eaa46d8deb94887ba268585b42c954f612a4a44d13e4528fa46ae41cd2246aa4a20952aaed554747527caf1623d1355d87a52aaa40cd33dd3ea913d84a263160630cd1858b17da44d3b107d23b715f55950409488625089ba267f2448a90d8eda41e9133dcfb48c2484a2f49348b50523eb1abb2437111a3285f4714b550fb29cd23d0fa46a7c3ecd23ea44e5549130ea9b344bf5c8310d27291aa92d5f375)))) (k 8 16 0x1cc751153952257962e30c34891a3a9dc3aafc650ea76b44384eda1a3a1cb31505558b8d15f8fa12240ea5312aaa12ca76b46b21ca2acc44566268e450dc49a491a3e909ee4d53d87834a443d2d61b490bf2bcb50c33b97ea548848a945faaca70cf5d97e61956b5408fb1dc8ea6c7099e8eafa76cf54225caf186912d5a309031509a25a8a50de689d44d2473d489553b55d545494f50d58be436d8e2448d0c34898e578d23f9d5361d4915f89168ae4319561a48d19e652d4398d23296a7d2c5761dce3069718ca5fa0c718ee5f884559f62fa383ea0cb5294a114469aa8691947a11b15177350d2652d4b21da7d94e690b1148ca188d27d2353e44d090e6b512e58bec7d48931263415553d4d5153e5caa9)))))))
private theorem closedC2 : ClosedState 0 238 (0x80000001004000400000000000000000000000, 0x2109c6109421084200000000000000000000) :=
  (br 66 closedC2_1 (br 61 closedC2_2 (br 56 closedC2_3 (br 51 closedC2_4 (br 46 closedC2_5 closedC2_6)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x1000000001004000400000000000000000000000, 0x802109c6109421080000000000000000000000) :=
(br 81
(br 137
(br 145 (k 6 14 0x3851d0c5aea7a282f78e8b53455670bbca088d5044c89b585433be8a72a7af915a8cc75eec7095a8f0f49d2d62b0c7c95d4f4a0c74ad385ee27caf395628fb4ceb) (br 124 (k 8 15 0x31c8b1c63faec21dde4adee3bcf747dc6930245765fa3e95bbca5b8d2669ddc7ba3e25cc7778f747cef71dac34cc53d8c7358af2fce347d03458d340e965da7c5fd8f5bcef7b8bb3bea6578f75f98e31ce39383dce268afce38faac15a4db1cab2bdee2867083ea564a9c47962936f75f96618af72825ab849b13362c7dc609f5fadef769cec12e50b14b18797e2c44396250b15de3bce55d8ef4dd27638ef4dcbf31da6c3) (k 8 19 0x185a9cb50951c719a6639ee5d887aec18f6b2d61e77a3e9bb8c3585cdc76b2fd1f4dd414cd165dbdc87a6e7792eeb498c72fc52e9e2eda299c3ca89a70d15b6ae8ea0976f703fc3cef47dc65997e47d5725cb32fdd6639a76b4f8a3ab252aa634d162149529545a08d399bdc54deebf091285ee5db1c545433bd772e6071f1ee3bd7269aa70d55c740ef81a1e9baec3b95e4ba6eb18e9a662b0c819a629f2d4cd211c25d9a71d7b95e2428ebdc385ee81a4c7bb157e34d438f88ebdcaf1eebf2ce1e21f032bcbf61cec22dc29d850aad3b54c3e88b504bb49885294a15582ba7b5057e8793ea9acf5559676a3b85ee51d3b8491d34d8729)))
(br 129
(br 124 (k 7 15 0x156afa8f0993cf55514790cdc5164e9ba77314b43dcc333d5757e429bcac61a6e33d771876b57d3b95c3c28eb5c9cf743e7a43e631d0a74ad3761857a9d3763c8c9395e84a3a14b1dafa8238cbf31d561a229b3cbb38e8e31e471f) (br 118 (k 7 14 0x8727d8b55e4f0d4f45050d939ef2b14590cc52d13d4c64e95c2433e6259a572321a96a121b65598e759c727a38b296347a18cf3ad8a1f545245912bcb99aa471f07949d3586a669e93b4d65613ed69630d8fa470f) (br 112 (k 7 13 0x13548c8f119a7a56c727c2c4b338c58b6e4eaf247372429693d919238c859a9f3348d3b8ebdc26d2b9896224675255332d54f50d318e9234b5358c893c75374ae12ef0af8c919175a396b310eb4868f432463a9da470f) (br 109 (k 7 17 0x8ca9d3711a58c7c28eada9ea5c64ba9cb518fa4e47d5725cc749e8633c9731d0649c49c7f5c84557856aa279184d12850f1f0d143b3c43bdd4e4648f96a99a9e87a4e7b9c4989fdc643d371d0bcadaa89631f8ea1a9bd0450d2d868329c6874863e30e333519e5891e4d931465c73b) (br 103 (k 7 15 0x59a3e95c24b2aa73130c4c5194ad86ef1219e8a694f5b8c9194b5df271238c8c63fa8651d2343d4b2d852c9c91123939cc68abc91ae6af97ec323f4b358a72fc7f122712358b45879344689bd4b1a271a4cf60a24f8d67d244c316630922a55dc742fcd12963e214a52d4e5a1a1a91d0450e8e6190f988b3a9658d1d0f8ca4e464d124d1a4ae473b11f435190751f4f2b11a5868e32fe3f515963b35) (k 8 15 0x26efe57a9c9f0a7316629aa5aef14e5db1c98a569ac3c539c615e932ec71976ab92e63aac31ca76193ea3ccc2c4c729e7a98c8dde5f855bbcb33ac595454d5863ae46a70af3bd569db8e4e14b56ceb22e8ea716661ac422c5b16a68bac99d2e8ee3052dd46d3caecc391657a461e49c9e9deab24d474ec31d8b26cab77977237b9590e248a95350b3345d63ad4e5d893a32af27c5dbbc4f9edc663d1c3ac4590e75a96e32ec9731e8e5fa4c42871dad2aa285adacde164b5424b9498bf31d4a9a857856e32ec8490eef25cc7a3aac5acab778ab55cbb29dd663c8e3f1d))))))
(br 134 (k 8 16 0x16ab123e75a34c316a9991a61945244b9588a52e6a3351d69ad0433c9f388fe698db34ce31c669c7d372d6a3a3f337784268eb597e559b71f0bf8fced377584cd265457658b6c499095449b5d962eb1b661b3c6d92667a621b64985773a3b8e1e1164d9419b94e5ae4e5ccef63e3eb1b6c6150a1e8b1a292a9accc99a8e93a3ee3099baa8a9acedef1d1532c4c36d8a0a8edb2fcb32129db4cbb7b9274ed317184d4d34fa829dc7c4f94e5fcad312eacc9a72775bb415ecf2ae5671a8655c6255f699c7279da8e9ba664265a4de3a57c3fb8ccf8f869a6671c9d1f77899976cf2fcc717ec33be1ef9) (br 124 (k 7 13 0x4cd294b5432acbb1332addea1c9d3b24f2b1772311d4acbf9da667799f1f094cad8614ea3a6e93b0e665989b4acb3918ed4cc4d842cac9b53b0cbb67852ddec348d3b6389ea56475df234cc9595e6797f3b7bc3ce3) (br 123 (k 7 17 0xa0b6ccf3b4a594cac94cdc6d95e4f8aed9d9e33d459bc8c11abb93f234f6560591f4a17091aa89df2b4dc84cf6520b127dc29dcae6b0f0cf36d29556562e67a9bc8434cb308d9188d9da82db84c7c36ce34ee3e4ce7a1b64fccccf54e6e1b71f4dc9bd4c6d850d14752556599bbe131d013779114a599916db8e9da5754513662b3c5c5b669937a99535164648d724cc7491b845b646a6bb61319) (br 135 (k 8 16 0xc32ec5450995a67291764ed871d292909a214e8b52cbb26d499e8d14f63e4eca2c24d6986accc6572324e3b53b8c92711d59a7719ad93548e92aa919a78c75d5092cccf2be5624e621fd274649aa525726a99a467b1334ee3293a6b1d1225791e8d2c63e08b2bd538c93670a4f1d9bb6c95a8e93a469a8918a7619b72b9492924d3b162db48e3e2ccbf1b63456d9ac7c91a3f438e8688a7346431d9891d47c9330cdb9bbac4ac8f97658b6e528ca621765889399b6c2ee66c32529e861535a3dae3e5ae62eb0bb61d0e3a23aa747c5aac4c523f354a646ef1452949b8db95b86526656d8c893ca59e98852da231e665ab6d5f2a69f26248b3c4dd3d46551a99995d551b3a429aa3f478e89eca4a6aa693c65dae3) (k 6 13 0x91266baa4891d9e3a10e7f2349311aa76dc7c67810f472add667a671d8f9290a3b1e59d6c24d0e3aa0c7d336d8c5708679576dca656ef)))))))
(br 71
(br 76 (k 8 19 0x24d170f78189322c9b3f89b77b1c9f29c4bacc24dee59afc2fd0f4d5232071758a521ec6b25d4ec3020e326897f3b16a7292e6b16c30c96768de7b1ca930fe4ba2e0623e459a253c0e463948b599362450d24cc725deecf0e5186ad11926c861ca7ca71ca45a958e07b87a1ac340c58a6ca55a86b276934a4ed087879f276a332321ec35782be0638c750d3e47cb42bc8c36847276a9522e301e8f6a5285265384f212672b4589270f0ee468e2190c55e3694555535254f22bd1921e41a944c55e52a55353f87198658c3c67b1d162bcc3295134b8f7728f733c38c9a679da1ca9522db02fe3a9aa46cf3b60624f1d7193d50d3747ca2aea1a92a52c246d9da9ac65ee3dce33bdf22764fbde26d3) (k 8 23 0x246998fe46c7d2725343077abe5c94aab24c9f8e9869d85f8d38fc753b6d870c7cef919da23f1d8ba6e45cbf49d1f2ea4a94b1d9882448d28562550f37519485254b92955590c0c91a86998b14f445162709948ea62709d47b94e49a1470a56061ee76a44b9529175c5cb1911f38e2e7091d2774f1162bcf2529c25097214b652c52263c5c9da53337bc4ca28ca4287f234db3c92a52aaa179384a12e4ea36da248dd448a1458a54a1aca40d219e9796a4592848d1949558d14a58e8e10e155576db23a70b8e6231cf70ca428eadb254e14eca51b6ed8c8368ea52a8493aca3f91a791763cac6530f0e17b97e40ca52458e4ed211ca8fc5c70c4dc626f17554489431377be45393645a1e11d1168a4abdd765f8ed6191d4a4ed44da6475170688e571bca529e9c34512249a548b9f3a522f85779cb09))
(br 66
(br 98 (k 0 0 0x0) (br 76 (br 118 (k 6 12 0xdb0bf31e86630bf759ee1ec696d9fc4ad3349e1a8497934712148d698a6c45d2b819d67ba3e645a9295655853184b4c1a7094c6ca4356b19) (br 148 (k 6 12 0x22ea3a7691c4c8ea8ad4b2268be42bc793ac8b93aa2312471ee67acc7d30d364695577c3cc29ca1ee6999f454f52d294b5397222caef3af5309) (br 139 (k 7 12 0x464a54b5310f79d877bdccf4d9d71d0f78ea6287eb498e849893b26ceb8ee242961a989cb7d1138ca1e33ceb849317c87cb8ca733c8c9de8fbde3a29ccf10f8c9def7a688fbdd3b3e65a1b6a73bd0944d1f1b689b8c7191377a3ea1bdc73652c253541554a586a5a7c94d554f9256622e47b8e389c74a54b4bacc6f226ecf1f31f0c72fe268fbdeca4c52d2830d11657c3ca5be71a61) (k 8 16 0x42447d266983fc7dd61e421d5e4f98e9514abf043abcc7a38bf9d93f0310e3da1f131131c959296a30d7190f47d232cc86b8c2be1e86a12eb53845a961ac5b22cc63f9a6930b3719a66394f2314e2ccf62d9169f26c59e268f86186cedef1d11f4ad0914b22e7a14ec2a79c65f94b1d81848d339ea6f1d7b92b11a4da671d4261e14b5186b3c84a3e878f747e2644d1f43c6798653c267a2121d4c495262650cf38d664a94e5930be449d3344d1f86a5a38d1f8c90944d0f9191343682db)))) (k 8 20 0x1e4615e56514a939c32948452d3b8fac31d036d45309853aaca5d6a31f14f431225c8792ca61a46e33d8e80c271244792e63eb083ac7e9f1d4de2e7685f92b1748c48c74b912ae19891d13da2a44e128ad2a7ab917229052c9c7128ae2469e55590c0c30ca78e91d6d9c29d809479b28eb1d2cb4d8b9da144e107929d7d7b8e53da29cb1903f9c3178f9c64cd4f0591e4d12e54307319b288e9c4590b2d194c5c4cda648b85ef1328aac9c25ca9a3aa7a079a18b222d66e322ef709345a671f0f270a3ea78eaaa48d171d71d9891d29d3d3b49ed1632049a2cef30d1738859688e329ced3cabcc794c3c48cc31e4918e8792e41cde62e5e5511d5c21e4d194875a1e7b9e4528c64a9d661a45da72c247b8489c3171c31371891425def9)))
(br 61
(br 76 (br 134 (k 6 12 0xa5184759df172c5511c6a292a5296a8bcd43bd62c333c7b9def928a7784d5f71abc92a588a55d45cac5519ab6c1f6ea2cc9b245310d22cc244d8b4355a8af25cb5328b53dd4552898ad52aed) (k 8 16 0x47ccf1a64dbb5296dc5cef0d32cd4a4d9229692357a7611f71c663a0cb455d44763250a949584bdc498b338ca292a45d4ad315f237bc4c13727da6bf3dcb17184f97e57b4cc30bf6996a61b8e267784abdcef84be417d5e4d96623e95936af759867188f922578fed33ad3e0fe75abcb330ce353871a3e8ca829aa46db1364f1c676a7a9509f71a1d8e1ac5f29caf2cc459ca48b8c8ca12db7b8db23acbb9435554ed4d4b52559e18f1d39423e59ac5518ecd49533d5577c0c9889a488c2388e33b6ea1f4a1d2876d0d2726d191b6719d64512225a28949f2a5aa86db1c6da5c8b8f78e9daaf11657e9461d4f8ea128b9b67cdd43c8c2a532849e528ca2e98a46db40ceb226e35a85999eb53dc7931d2a4ad551b667c7ca7ada2c6871d1b676c666b0f)) (br 124 (k 5 8 0x11af7156bf31c3a84b956aa4a92284bbc244c78b8c78ea26e3) (k 8 19 0xa71238fabc96cdc47e3a919dac71652563aef0a9d65890ea0aa79a292ab114ab98e879254a55564270a767689731ce394c3c2ce6e38e8698a4276a522e52d0b12e63eb0a9f1d0753caca7690e4a9c22ccc6071708fac53323b3d1149e9621ad947525606206792454a72c6425e2e8e9866d95e778e32c5293853b48e1f13048c5d2370889c5ca78e9da47d2b44cd1284176e131caf8b964164a189c74688d12c96250c3e522c458aca76a44a53963215e4894b174ec49caf8bca42cc6b2a8ea4a91952c74ed3cbdc5085227a8d0c461384b927a76a446d2a8565da2ea52790c4611dae1344b92854a1da8ba3a3b68a79344b9164ca122611b53d4a4c69425c8623ca94451970a3b53d0eb175223ca94350b9308f265ba8b91a25c943750f252e14ea27a949da792452a285cb09)))
(br 56
(br 98 (k 0 0 0x0) (br 76 (k 8 19 0x15e93ca426a9e9a9db1923e8cc744ae629a9471477197e93a7d2315e5fa4c51d57a58b62fe7621c375fc6745b3c57922a7a3ef78e88ca6a5fa56cf619236d86db8cf714a98a6a8e93430d1d5286aaa8ca728a51949b7911f98a6a969862e16aa2cc51f48d3576c0c8b84a82a1a8ca529cb2909b1915e515a648c75ef13013575a1d5e4d98630d7e4fc745fc5c94a62db7185793e4d9669528aaa9b6452944392a6dad45a94a916792314aa2ca5354649d8b64dc741c71d30d5e8b13147d5eeb2452626a8bc74917b8eb2771976c3c252bf33c9552cf78b84c59f0348cf78ea3e7784d9a659bdc77a4c1f5ca2454a3292ae389895194a52461ef9312534c245e82244b936e6a28a5ad3541bc94b0a5579225ade46794a9a9363a0cf3ad35115a55794a5ac76a2134917c84da1e81b1ccf3dca9b6ddb0d) (k 8 18 0x52e844fc7c615e56513e50cbb7095e93ca52114b4ed338fac31d26e8fa7aaa8719267babc911b6439eebb8e8e309b57b6c8b14ac794857922e331ceb5155598c3c45dee04d8bbdd3da29cb191237198e7583084988a19d955327c1168a70a34e5948249d461153aa9cb29909651d633170452328d0ea9f8bc8c1d4a2ca62ea7a671d7bc4c7b8d357d434642d1ca7bd14911c6465217be2408a39b293146743b90ea518b8579de610bc9ef75249192a9d4528309a7753a8e4498da518e8f791891bdd1f0fe57c5d0f27cef4ccc3708aac841d4612eeea5d4b952aa2a2c76822832176c0c22e8e8d189bdd765596616655bdced5f9861571f12272c5c57c7431ea24da4f13718952bcc7245def9)))
(br 51
(br 76 (br 129 (k 8 17 0xe44d3b49883d5752d8c8832347918e4b8f2d30f246abc8b32d9475a4661a828b9b67c896c650d21b1d3e54b8511630909248f23dccf3b54a14ac725c4b75054459232685fb4c8db5b8634d193c9a21dad326c1c89a45f431952d147cd545888fc76a276847e32aad954b352128e9f22d67bc749ba631728698be4db0c327da675f0c69b468a19e4998e7bb4c6352aaa451de3f8bf27c931fcf21c64da6e7f1df0f0db9e9634557917235d633c26e3a614f4ed639169523a84a325951d3e4b14f6d233cef1b697aba66e5) (k 8 14 0x8a7f26c8d18e29d2961c5c76b4c53a3ecf126538b567bbc594575054a48a5a464a5395729d94b4ee3a36c2fda66da944748d27da66d99459a5612f719e23b2333d1722cb5245c638cef6182d5de9ba629ac75173b5d61a4b130ca51da9ac648fc249dcc5b70f22e3be3a3bd1d919868f89571a1ef90ef589c6529ee1c7452d4a55f458d662e11adb38cc367945a08b130ccf5466a29c4fafcc7162c316a2292ae333cf78e832b8c3294ac37c87593ebf31ccf3dc2c56a1354a32b6ddb0d)) (k 8 21 0x72d654d3bd651c293ca5210a11e4912e4a58fac31d11f8b91724e70c8e621423c9721d52d114a5b292a17958942eb31eea28779266d4d94b1a2c7d6116b51e3f4f286ef08b0d4da6888a068a13acc7ba8aa186911848d344a15d46514245a28b10a491344794acf4ba8aa4a94b318e89117461194588a25d9226d092309143a9737528479254a0a3aa555643031225ca3a2460622896c753b385313a87934491528b151db9163a16242ee2ee1534134a2708729e9631d4ee8a72c648b9da3c92a30d4aaa8638f26516250ad668954a18b12e46d1a8db8f942750f2952963a38d455566294876a77651ee8ba77458cc3c11b032458e475ee2ecaf245de87be41e4b975a1e34d0f10e5fbad4a0f268923754a8626f3170c250b8430c743bd765597e63a1e619a7294f4eda28d31ef1743c8fab6a8bacc34f4efc29cb09))
(br 46
(br 76 (br 161 (k 7 17 0xd338c464f97b9628f9c638cb172aaa86c5c719d6c30819eeac9f3455550d8bb3c1658baa7454f63296a2684a1a44ee2a0b6c45e3296a13230f748e324b4b186cd4a2a6aaaa26758ef3acf728613290794d4ca4a86d9d687c256aed) (br 171 (k 6 14 0x939d67792e98c3c45ced7bc6494a322546995e48d14e57bc4c28e8f9ef45395358b93d1db4598c0c2529eb4d1926e8a3292a5a945769cb090c733d0f3dcfe45c7bc4da677be452a6a969d64b9230d) (br 181 (br 41 (k 5 10 0x47c87d7c75a6c5a9caef0f730cdb898a184b4c25aa5254e58b91730e4676c6487cd50d) (k 8 17 0x4355111f23ef7b284dbc9353087bd9472de4611c91940d0f43563175048f90f67987230a2b6d2333e1e84ca4578793292a40d6aed1136993677be448d3536d190bf5ce3271aaa8fc5e069484b4c77ba3f1730e2644c8f9db194c61e33c8b9b6f747d3d4a48fbb6121a67ba77134b51f4250343df225c91868ac0f7b28c2571148f9a49f20687a1ab18ba820b16dc3ccf4265233d4130e462bc4b994b5255da1062d916d326cef7c838d1f8bc0d29063bde2e61c4c89a3261a630f13b7baa28fa829ea52919da67987090d33de268fa1281a1ef912e48c3456030f713426de49a9843921e86ac62ea091f21ecf30e461b69199f0f4265212e65254b576889b4c9b3bdf21b647e2f034a43de2e61c4c89a3261a630f1864c51f76c250d19e7193644da677be45617)) (k 8 20 0x48d1945c8b9db0d3e44649b5783eabc97188863cc3c76c24465c658c4c4a9ca9abdc38cc33aebe48ced8c88f9fe6a31cc333ceb4d89526ab5395de3b4b138d133dc84a26f96982cac69a54130cb16d93623e71984b1959d7171ee71c8c9a92a5abb43be1e89a13290cf4d90944da64addef91f8ed18675d7c8ba4676c6461966470c33fcd45a9caef19e7ba6c589c6899ee165f2d303498658b6c4b1ac8b3ac9b8b8f738e462470f33d09948652d4957689b226d33bdf23f018ed1d75f1db194d4679ee9b1b68bbbc7ca26849eed31734cd5326c58caceb8b8f738e4642652254b5768679fc9b226d33bdf23f0b840db64d8b1959d7171ee71c8c8799e84ca4396fa52a8e91be43c9314a9195abb4719d633cf74d90d47ea2395de9a872c5d234d4ed8c89b98f03424f76994c577f)))) (k 7 17 0x2b355194952956509570a4e52acb294841da551968a9e92a52aaa54c9f2c565948e198c3c0452c62ef7a2c64949c20b196a3317155514e1508b268ca45152d5d62e68c8def1314d4b62e70a467688fc5ced2eb233866222e61a9b454ec61b8633030bb7b98e44c63c5dc621e752444519495595def91f21844fde52930d3d12222bb68a2f3173dcf95353d3b6eb090c327cf23e562e5))
(br 41
(br 76 (br 123 (k 7 17 0x3d1e46d2323f91a4d8791fda64bd141e8da328543c8ca36e941949b31ce63c8fe4b8944b91a3523a7c9b6172d326d432fb19a289b464d30f49f0a8791fc9712e146992f7504913c195787a1dcc233ce336cfe24cdb3c9091a449c75161367f31c3d1848b1e5a69524448ce340c355788c94286a3eb15963b3523a8c8c738e26e5) (k 8 18 0x36cc72fcc334ccf1ca5abbc13d50ddeb108777b8ca731c719a66393e31e471f8e845d6c5fcec53c8d9e6d84dcfe49c7cb14cc8fb3c4893b69b8e2e0a29b6d350e63174ad3512369a869ac7ddb0328e38e2e45d339d9866d92948cd330e131313b27cc338c5ab0aef8e91f4cd2b9a8ef4ad9e3bd3333ce38b917465db0d089c5da663a3e67867a2e7f0c78b99ed371889a6695212b577be43bc6397e6dc7d334988c8fe9a8b6778af2fcc375c74db45dc63ace34643fb6dda4ac7f26c5fbac9753836cc346a324dabcb525d9f0f)) (k 8 20 0x11f2cb2d0a170ca45163eb0c7417f313de2e77a56385318f8b28793452aa2c7cef23e77d3c21db6228aa4aa8b431a64da94ba8da5f88a2a92a2e54b318e8508553c88b4522e98ae4952955590c0c9e879328792474a1a88a40d2a3a8b92454a72c6438e2e9d9866d8ef70824e431753547464509c3290c72be2e68c8c8f9431d7bc4c9d8344a11e6ea750346d114551753f9512a9b64da94bab7a95143818e1a9a2f458e9da1fc8d26ce12e555908aa9666111a529e4a1948769c36522e9da7b458cc3c08a4d23a91b1a61142639a7294f4eda281c2f7bca7a769422292b45d28615e53d3b476a7a95ba845cc34ed233b4f2689c250dd4ea2965fbacc344d0f1da99a26949765cb4d4a72c24156bb7b98e1c31744dc6594b30f23ad55def9))
(br 161
(br 76 (k 8 18 0xbf9655d64eed23eeb3bc49e8a76a8e514e53b6329aa76164ad24612f70e57ba3b130a731cef8ba3e7b8c730c7b94ad389be48e91d31ceba3a6a23ae33de760bf9da9645c752b67829dc615e46acd6367d94679eeaae34a2aba44e3a98de49aa3a7cac62e165624613491a589caaca12a0aab17233356d82d55d98c5d2d4acacc7d3576c0c3bce38b986678ef7c9a5514b52563a22e58d6571504759df1dc68f9476a216475a0c9176c3440d2b22c9326d9e7b9de91829e464cd9e22e8f1d45ced71a2648ccf3e4ef619233b5d70f) (k 8 21 0xa11648d15e5f954879f355117650b23ca5425c833c8c24aa94e51de728a3a762fdb71d38471963173b6064a4b1898b288a58c5ced48cdb7b863b8cef7c93b3b4e111d719d677c8c718af171dec3879247c82e49724872709d4551845923aac9727cac4a123491ba848963754a84ce3aa0a2e76c0c22f751b63a8c9db0f18ef9b28f94b50343eaa295ca350b13b458a8f298b8a29c2529da72c5e32968baa8aef11af7396120af2ed4e63c7431e3a2291aa09631715e539dee1162ed818c740c63b8df20ae49aecbf17659bbd0323a49a8e4764676a62e3059d1ca2b0e3a76a46eb878ac38cbb36ced1cb191caa3ca62e3bc919daeb11af73961215649c7447cc78e9eedb2ea476ca2eb1d3854a47445234b1a29caaac5ced81863bbc63b8df21c7172b74748cc33ae1e3f))
(br 171
(br 31 (k 8 16 0xaf39652908db8ec5c177658b9cb191c21e48d1d495068c7cb3d2a947bd163a1a7459094598aaa45d412c5cb030f75d97e9398e7195577be42346d9e4b9579d6254a54892f0f05f95e63956f729ceda28ea1e52a72c24489ca1fd6a578d344ce348c89a46c3ad8919c676c65352348bbbc899f2aaa6a45d13a2b1a72b4e961352cdee86a1e71c5d0312652be4a88e54d653231c6ed959033bce333d0d43d362bcef234d37593113db2a8a72c2484c4cf72629ac0c76c35b699) (br 76 (br 1 (k 7 12 0xef3ac69922728e55ac0c84a47130612c62e9aa3a3addb0d1a63f9de46be4758a5555351c675d143c8de438f49f5792210eaf20d095ac3c5292b48d3b38d134749f579ca1cda6f718e679ee6d8c31ac93aa29ab6cfe7583e9fceb1cc6d1c6b5245361866d9fc7d245de30ceb4684d9df033ace344c89be459bdda617) (k 8 19 0x49d190d62d95e4bb4c544fe25345698f7135513b6324da9431c6d25e3226d191ee86de55152e141a5a693a3222e67a76918d2269db1926d4b6507f34c9b52d54488c23eaaa351454b4190f55e368f227caf698a736ced4b8c71e47ba1aaf25f0a106d34649b5299487a3a8c858c660686cd47192338d5e235d60f3033e4af425a6950db1e5ee25e06e510f40cfe9aa327590338d36424e577ad48f9de3b5d613e7798ed30bf31d4a910ed849cab581909898999c71733d51163351de67c7475bb61a226d31fcaa8deef235f208d26db626d31465c677abceb2441fc6f21d5e84ad61e38cdb135295b621e2671abce510e4d97e4f98e30b4dee2b)) (k 7 13 0x4ec57ca54f52521474294955163e1d4955167a476620f2b1d155590c0c2448b9da91d95ee0b18ba3af7a29de72c6463a2e6d82b7086991d63d1a245de2ce331722f23385ef131c623f5577be43854e234779b6792e55e758f755585254a5488eb4bc3c919eea8a669e8684618ba468ebdc8ba468ec7c69ca53d0f2eda29cb09)))
(br 31 (br 201 (k 8 16 0x53d318ea2e76879254a590c0c81a8a72c65551eea0c4c7ba2e77be44b98e48d5e7bc3c3ad4a4a923c28eda29cb0908bc7c9fa3e96cf52323eef4ae06246619a7653bc77d14e58c88b95691bde2645cd130d234a4ed5561e38cef7c863a66879d6a52544a94b8527a949db45396136b1de3b51748cef81a263bdf23b6122cc3593e72a2cdb7b8cf1e4af424f7878b28c248a941947d2454b750fa2c8c21287a950eb36d62769c6678e31decfd2ad48c91981a1b3521f55123819f284b946a23a4c62e76a4695c0cf91ef092563b60696c347bc4ec231cd31f276919b2a95850ed52dd440d8e69a5484d1555212e5568e321e89d2c4f90f67986a0a6a949db5b0b38baa691cac84a0689a6c8ba6a94a62899624a5864a6a6a0b6c52aaa5abaefe99) (br 211 (k 8 15 0x53d318ea46768a590c0c48e0672c648b917345ef13058b6ced94a3a3bcf78ba470f504899234753d4a4eda28ea4a91d48cedba923c29cb0918e7189131d232bddef9098c74db263233b51781834cef8bd94ed48c8ba474539632116999a2f78996547c8fc74afc848fc65318787ba943b6ea9512b851ee76a63453961230ce318eef7cdac3ae1224d0989877c4d2748d1d4b51f425f23dce344c679b71f4b61a44ceb26a8cb8c8ca6a98ee4899c7ab2623e627651d71f8788d45d1923e8ca57350c35f9072725689b4c3ae3a9599eef818bf31d1310f3f9034db8c4dd2b47d2381a1289b4c1acbf699c623ed32bd66f72469aa527ca2e40d3695bbc52aaa5abac9492944ea61198ba26a9a52694d6ca5952954d23229295892361b6efe99) (br 221 (br 76 (k 8 16 0xcf4d52948c48ced8ca6a469de69d2c9aaab8b1ee71a2e6b1061870344da62391a8b1ee879de8f9c681cac7199e9b1652c4c38b9172c4efa3aa6a0a469a81961e9b3be52db07f34d4a5abac4763277a4ea7a3e3dcc33bceb84a261de7bc4d2748c8b98691c752d47c77c25f238d2b1b71319e6dc7d2d868ef3dceb23277b8c9aa63b9162999da7b99e71ead1f878959d727246631f28ba34679866da47191c695a333522e899c663b4c1aceb8ea5667bbe076b) (k 7 16 0x12147448e429691753d318ec0c59426e2f4522f23819cb1911f8b9ef131868b9da47e5291c3d411ee639c677be47b8f74b51d5292a135414753d4a4eda28a147f0a72c244763e0ef2ce7a8fa631d24e77a3e98c8ced1312bdc269a4f17819173bc166f78ba47453963245c8faaaf789850a63451458ea4676dd48fe15558791d22e76dd443eea9513d4ae147ba7a949db453961238c48bbdf36b)) (br 86 (k 8 18 0xe149d2d4851d13330cd13bd4f4c63a4c62e76c0c17f65819de2fc2ed2b7bc5e8a72c6431cbf8b9177bc4c475b670986768e34fcf78b9214c6470f50496a3a2b2bcc5ce14753d4a4eda28ea4a8bcc5c8f9ef1d48ca0986edba91748f0a72c247b97e6389b385c6244c72bddef904cc6b2ce7a51cdb2ac952963e98c7477a5690a6323242ed048b848d8fc5e0614a4ac7434dee6dc5cef095bde2e91d14e58c8db3843bd198b8a1a395694a4670bde265156547c3ace39ba2631e3f1d23f211b68b92aa2aab3128a76c661e3dc4ccc77ba1e75a9443eea9514b8522e91a3a9ea5276d14e58484db8c63bbdf36b) (k 8 17 0x53d1f0db4d6329ea462ce3e9582bcd675c74cf245df030e5195ef13123498db7b90350523678eb76c2436d1751dc636d62679da7bc3c4fa2ea0986679b69a8c7245db0d1ee44d0d47dc687a06f916518491528308ca3e922a5ba87d164610943d4a8619b6b11d6ed38ccf1c63bd9fa55a896c5d414a452be6aa4b5293e509728879db194366a350e38ca562631d4accf3b4db23317819171038ea6347504c348cdb898f74f4cf3b61226b1d3b61a33cc338cef167037cd846199ea0a6a91a521df034ccd33dd1338cd6246729db194d48d23e89b4cef26a779f29196e961ca58c5d3527b234a4599c6ed958639fc9a9ca4ab4c61a351629ced1dad315e87a3245e06e333d364242ca3e30e1317504ed29f3513677ca429cc38b9db3128254ddb0d6d869d15755544d9a6a52d5d77f))))) (br 36 (k 7 14 0x464ef47c2cca78c9de9eaaa95c0c21d237bc4c3de2695a3e9a8ed8cc3c36dee2d59e47ddb0922ea0a6a8e91976c34234b2148a5245a240cefb0be490a52075154958fc0e3a9b965514e58c88b956919c2f78989da3f292262563f1d23f19878f74a4ed12b1f3961218ef730ce33bdf2ad) (k 8 20 0x4652d4ed1f23e91863b4cdb7b9d70907298e8fc5d474ec8748def131c6618f734e26f91d695a267b8912d63e96c34aaa6244d318c8c726e5398e8ba46e33dc89b6ee648cf94d77238d1348f5644ceb9d8aab8c6dcde3f0f2564351f2cd134ae4e5955522ce5a891f38d2b9a853b8cc333cdb4d5238c89146857d1452a44c744da61231d33ddf0312148d27131b2931244e14a895d2b0a72c7d550baacb1d8fa473d23eef4ae061d4ef1b4911ee48a948ba469dd14e58ca6e3846392643956919c2f78992b47c3acb2c5942899656156d2dab2a563f1d525210758e88a2a94a4aa8aaacc43bcf7b2931a2c661e136e312aaaa1eef7c93d1769e9ee76dd4879d6c2a945da7a949db4539612ad)))))))))))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,true),(132,false),(131,false),(133,false),(129,true),(142,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,true),(81,false),(86,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,true),(131,false),(121,false),(141,false),(101,false),(96,false),(91,false),(151,false),(156,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1.result

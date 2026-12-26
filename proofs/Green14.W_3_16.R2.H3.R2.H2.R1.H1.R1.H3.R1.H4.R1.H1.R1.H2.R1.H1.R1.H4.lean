import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.R1.H4`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4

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
private theorem closedC1 : ClosedState 0 238 (0x1001404020000000000000000000000000, 0x104101c4109400400000000000000000000000) :=
(br 96
(k 8 21 0x48ca9a4627f1f85897aa691c1caf47e2647d23699d69f3dc719d629651d04bf8389c9770746e5e4ac95cbd392edef0d25e558ab24e76918a32ac8a8ea4ca7c4dab6161024ca7cab2b5a616b0b41d232b5c647d5348dd64bd0d2570b535eec713e569575a4eb15647d273de16919d44c896ea09f3aae24f55b752ef2a2646a228a6cf5392a8ca27a42b1ab8a7d392eeca21691aad6a1429f628292a6c9d43559d45513e2a9c24cd4cc5aa891c1caf61c0c1470b4fa7675856c2ceb28d8e5790b7bacc519365591f5c485a7697cad397b842d1f5acad554e57e1133919c9b579132fcc747c5f96650c2d3edb)
(br 98
(k 8 19 0x5b9846ba069593e851f44e4831d477518774ba0645886a8d3e5996e12e42d8e42aac9f2ec399d6a305dc2d036396e7bacd2a3e4b30a3214c755a54bb3e9c481a561f2b74a9e47c89712e679066bbe438e8291a169f40c6b9f2d30a383975586167bb1d561f3392336113e5d2155e3e471a16c73ad6e891ae1c6c725691a5ef940e723e4512489720659a8c5ba54e2b513e458bb5550b8195557561214baac33d23f4917589a47457c8c4a632b27cbb565515261aa113d28ec2ba8c72ce7210e3c9ee97abb3914485124b216642a4cc3206699ae71a269f3de1a40d0b1eeb328463a06759ee8589f42a9cda1c65090a1a4923aa7c514ed2a91)
(br 90
(br 133 (k 6 13 0xac9b7270872553249d2f47db625556c712f2629995a328aa4e4ad1549d2f6d94d55bdcc32067c843a6424f314c9129b30e5624d4d30cb223edb3389930d5a5dafc2ed8e47c835c5b6b7) (br 145 (k 6 11 0x97c654f50d3118e67b8c49cbb6bc4c132d72452b2ee1a7c98f0718e49986eb10d5156faf939939d703) (br 124 (k 5 9 0x26cdb38c57a0eb6aa2a196f130b783a5ea8936a1c6c225494e6864bd6f1f) (k 8 19 0xc333c75a262fce33dd13bb8e344ceba990738d1361c342fe0e7ba4ec7048c7eca33e3689986db2cc1c5b6559862ac871029330ccf3f857cad40aa6205862cb0b031431053d224ba97ea1f05021c5752170adb1b7490891c52b11ce355a769520ec79388736c6924c894d87f18f2718e6d9072fd8649d154dce341d9e71a8889a628fae2d74e435e266d9c667a0e7ba3f0d52475b1d6f4127a4e4465ef2b49cd747d1b44e1a4ad1f35d2716f07638a4a8298a8a86a2ad74ac2bede4352b289271b1ae5ba731f0976ba569dc4db62ec8da6c5267256c9c4cd0e072f25e838a34bcbf31c20d021888a5270a868b2488ab56a730321ac7acea9a7ea490d526c62460656bde4e28d2f2aa9fa72b8b6c93936a1c0cb38da8a1338515a8158c912ec4bcb76b9770d12f6650d6b96e5fb6c7bace274d))))
(br 86 (br 138 (k 6 11 0x132950d328d3f97ae291a82a4a7c28295164e2309530e70b0b24acbd234c85925522c72167ba92b3) (br 162 (k 6 9 0xf70b7a089e947575d6171f2865084cc0cc78fcbc40d3f31e5e2ce972312b47d3e3dd2b5992f54d1f3de0713) (br 170 (k 7 15 0x132311327c9c2892442ace23ad3e10f4144932491e42ac9f21c924893a3c848d05532ca04610e27089230922386929e974504f918b0250a922831f44ca490b30c9995a772746eea16e1468785c7c98c4d1bae8394e9d431cf9ba8c7ae93a13a70a04b7264794a8d44990e2171f44d3146eba4e9410e240881624935d216610e2251029d4a91438692a8a7298a9a3e55d0917ccc6262558993a3655) (k 8 17 0x10b2fcf713e8da86818ab59d0561091a0d64204e1a0d44939f259a06a4d344f9668181ce171f7ccf42768112f4ed0baea64f998ab21f2811755da48f95655d49c3a902224814e82c91240d74622baab2dc9214663976712744a488b340d0b41c28993e58110b95a3e8d899244e123270cbd3bca8afe555954d3bd2d748509d9d683a5e3cd745a489f2709567a9509f2dc31464e2488f212263aac934080c473a0a32712442a7092b524f9464ba2bb394c90b112129223c8c3a1384389c218cbb408c248d04409323ca9248be67a27c972ec91a2c4bcab30d5342e7a7bc0c58682216a0c7d279eb1ca4885c7e7af92927ca334d3a9494f4e11f2639d4aa2cc27d466992281122153847c8f9959d50b75)))) (br 76 (k 6 10 0xcf13e599f269adcab0ea8aaaa254b36babc42d665f88ca5b8565481428ea27c9122d2b2cd0d8a84356e579d6aa9d) (br 74 (k 6 11 0x35c9f55883a5e75b5d6e5d89f2ed7e710ab2cdae2acb395906851c2ac91f4ad0d46e821c698b6c91c0cb3b2ce47ba7635d0727d562154e9784b8fe42a0c9f35d6e0927c90a9f4ed5557883a7d76a1) (br 72 (k 5 10 0x1747caea4c61a369d4b3454a6a16a0886a325d8b29c9a451b2859976711662a9d) (k 8 19 0x12b1ae959741ad568105b966854f8112f957626839ee8fd15ae146ab9587d5d85795659a7c6d63459b5cbbb2914b0d545651b4b50db0b125250da68bb3e50d1568115edb27c5d9565b9c6ea0c21e9c70a15e9f35d2b429d41d72f42d3e4596715139349194e4f2448b32ecbf3882ca621e61a4c6922acb34084543459206e29f0b73ad3e409164354347d2d524f76d8ab33d66d714346e82c4ac2aca32a89415865a0e270d052f86cac819b659ce50a21b4d4b442d2f5969240aa2a6a1531ca840ae29f10245a926da5ad72a296afb2b3a8aa4ed0d50493a362b23cc9c508f31b86d346da1a5992746e9aa0ce41b4eab8a1b610409d69a068895067245aa8a11843499d3c9125096685624350bb284a32ac759eeb38686baacb72fcda2c9c62a9d))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x201001404000000000000000000000000000, 0x104101c4109420400000000000000000000000) :=
(br 107 (k 8 16 0x4aa5e2e34d50d396d92754adc505136d99e59a62b534c59922c321a9ea72c52631715667854adccf314b98694748d6624eb91314e946b730c535615054f50d3d5b986856d95395859936b734cc3314d3571134bccf2a61a435162ac994a8a90eaaaa2ab913a4bd32224995bad45353231a46518aaa730d4e952cf152bb6d842b6ceb44d6616a62ce56555543455810b76dcc5078babc254a1b6e2ea5a2697a9a4dc265b695cbc2a2ccb0385555b63a9674d9e91748e2aa11478699e51ceb2cd0f959194e40e29caea2ea253d2356e2dd525cd05b613d42b1256aea5c8ab33d8b414653134ea616e5493970b6cd33ae5f1f) (br 103 (k 8 18 0x8524499284b53690254c1c54b8c41ca79ca4e9da3e98c0c819c687cac958f9838ada9aaaa9f392732b4c6064ae1e4e54d8bd2c2baa9a3286b15554ad4b9ca2a98a2f91272a0a324e49cc348faae50cacb310d264b52ce725da56a0c0c9c9f295c3d47750aac9d5347caa966a7ced7f2c22a4ce3ad1cbb4e606504a9ae94743d539f9615055343e573d14d9baa28ca7a9589ecac69c7e072f08f8f6892cca75a8b5429414e49caab3d4c519489192628ca7ae323ca3c7cea1ac5316a54a325cb8c771f48ca3ea723c27b478fa2eb333871c649c9f31f8794f1ad762828bacca1142b92ee56db) (k 8 16 0x1134bc27b6793ab6a74acb30cfafe9f95f675d672a089da3d7f4fcaf9e857d0627071854552b439464ae7a8988724d2342c9c94142d9557df259adc5bc5d8a21a7ca070743d175d90729cb71e53752d0f2273f2cd3d4ad86e313d10eb31e49544d2f9f8a344c4ee7289a46a0a62c58682e6b2a5672c54be2e95895a1c791074ae1aa34bd86eb03ad557125f634e56e9583ace55e0972bd0a2a8ea5acf5554e61e2bca74ac899c695c3c16b4f38e6295c5d7616e2be862be27274acb313d4662648dc695c3d86db18a314db2ed5e598b30db59abcad3063e106db434f94bd714dc750db38d4a599f33926e71aecad5b8c1a5ea5cdc9cc352b25e305b7310a14eeaa57c562ed3)))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x1801404000000000000000000000000000, 0x106101c4109420400000000000000000000000) :=
(br 97 (br 99 (k 7 17 0xeab9454af0caa317251a348122a91075baa2aaaab4a1a1a4783b95e49af2470d5551130d1268f51a94449364344552481978979dcaf40d5a22b2f609aca292f0a39c8421f8925b8e3670d4969f2448e23b94e6b5554a51555569e4538f24647156a2a70983590a1ab48d244b95955593a333d2565249340c70abc4115e489765eb5) (k 8 17 0xe325e99a5aeb13b4be1e8aadeaba66939762949d408ee505234bdae75cac2ed3b97ab248d0e28d6f43d274be56142a31766628d2b5f89d97f2b465d6292314b95fccd2b6b923455c70d24e86a5a918a2a57134e50d142b298b2748d2d6b84f54987af6b7aae939772b51d3738c49d4649cf3331722acb59ef911e5f97f5054797897a7c5a94aad2a755052e744baad0413f6555692294c57cce64e2722446daac9cc551e5a4bc9f2fcb3d052d1559d852d5683279584893ea32fd2f17e9789b2352f386832b8685a94a62856976a38968f5fc489025db3cafb3a8c6152d5bef6d5b16b594995cbe4703)) (br 103 (k 8 15 0x47ca14ec314c72d4a151907bb1ee31d465fe942d4a151e3c3e57e9d1ee4ac5493ec52bc2bd4a469224c90254b1d472322a4fa1eae92f26719869f24cc9dafe2e16d99ac71727cf9a5852946c7146baa8a97c351791850dcc549374913654abf3b1529c9372d95aec2d682a38a5d145a95d62ce4b2cec35a962a5ef41918315ef23998959512a5772397a7a2bc62682a4aa45598ee1139a3aa699a465fa5e9eb163e14aaa90aa912f91b165a4cd3b54cceb12bad044be1a369f22d4b9a4ce44e4d614b1248d2fb9e346391763151526762e6832b9392d1772f2fe2f0318a5b89dc7d191229cc9d0f4cd463e50343896a4e9bbe6962bd4931c7ca93274e537103334b50f4667ae3) (br 107 (k 8 16 0xa392751b1442a92b52fc96b1d170a92ea2a52d4adee43a96ab628c75a895926a58f6439564ca8d73232dc50a5a40896c5d2645d5624ca94351725a872ae460955155545527492ac55a852d95aeca3a5e12f49a2b7355d2d959412bcbb4fcbf2dd3349d2f5554d266b2cf5f21772d8bc4c47d52a992f958af9332f54cab5358e4552b54d195361a2aca5a268ca5e96a72b716eb515654b1496a5ec711a153890e4512665e89ae62eeb) (br 99 (br 145 (k 8 17 0x38c8322c56a6c4faec568e2ab282a68c5136a513295ae8afb990256850c9b23ebaa6a956515b4516d56952952e64e55153d0d46541aeb16ea29f2d2eb39525452b722a30e25495a09b5295270939524a95151a4f9335d30773204ad1751c6ba7093256e45467906f24c9f5286a228ca57481b28753846f2349f6284ca4c9f4a94d5d495615650a39ca5ac53cd9c4984193f5d12773204ad23e4fcad461069595a4fc0d362930f23c9f5d9392b44ee3eb7cacbb55bdc4e50f58d4649856c0d36b591f5265615251a4caf8ea8d27d772f) (k 8 18 0x47d2d19b54e3e3797e55cb69fced171659d88696f3b9792f8a84fcbfb1a66465273b8b899973171531596843d6397a2a4bcbf53e2e55a733b4b68621eafa7f3b2768ba924fcbd4195aec136c5ad72f0c1b362b8feada6d6b4fd7c3dcec256d69daa6ab9392f95863d56afd0495cbe3e0bb2b66e8fa5abf2ca3e57d4ee8aa693b96a932f0aea3f755956d9c8a996a562f0311ab2aeeb392b9e8999ed7e4b56515f5d28749286a49634cd3e49c7d2b257159792f4aea64bd3758d3da082c6a1cbcbf52a7a4bcbf5ac669a23456672aa895dd6928a97f6549996a5423d15ce8afc58a51f4331aef2515498f9395158a95cbe2eeb13d478dea79274dd334652d45427f3b93a1a8fd04f95356e2aa48a731f4dd0f4b51549875c7d2d535194f8a52a4ad234a4a7240d3b9ba660961aa94a996a562ee3)) (k 8 17 0x1174cd1311945e72c51474ed2f8fa6e8992f44e2e96854e728ca8b17272a0a2e8cc34a943d8aaf15624c8caad2b62ad45598a53ae4a195244ca2a83234649fa8b2d62945594651d42562e86897a8b1744e0622e8ca4d5255b15d6bb0cc94f172a50f4342a699a5f3912abb8ba1ec575add4d0c5276a0aac9f51e560bba4e764f9572b465764b51f12f8faa42ae3e4f96ea6a6e1773b2dc9f8cc344eeee34ab2afb12a093e5265f2b758afd0455bac93d3496a4e75cec4393f2f81a2ebf11f4f84e6831f43d3348d278684ee731f4dd2349df215f1f4b5278182dc9f9689f236069daec4a92389aae2e2acb751d530af54e3e93c0d230878fa4e91c351760a9ae3)))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 0 238 (0x1001404000000000000000000000000000, 0x106109c4109420400000000000000000000000) :=
(br 96
(br 151
(k 8 16 0x1478991393a4627cbb8189f2ed5e8f83aa2abb8b91f9c93f52c9f28d1f958b1926abafc9da7aac9571ee8b1321b2b87b6c51c9f2b4753164e9187b36e3e436564ec9b36d2b8b9472069fcacad85a1ec70a3ac656b1cdb26e8fc5c63a2b2b8593b47c4f97656c5d0d4ae260b62498f751776504da7cda2498e46b1606d308f9b89f34c28d4334cbfa3b6d170754f95aa38a92b493b5b1e3e1b6af15f172fcaba5ab78986da7e4f952af286c791937226db45e1e45cc531e56eb0ad26d3b4ac635ae069fa164ac9595a9ce5c635ac81a1a8f6995e29e9b276708ef2b50c9cc7db65157515427d1a548fac51d4a2a82acc55764f49b29cb1c7d6ef7)
(br 166
(k 8 19 0x276f743cdb40c555535961aa2949277459bc5d3921aae881435495955d5162f310aacf6060aa4ec0c6920659114a12bc6521565cc93d4dc40cdb284859ea6f752629bd549ea6365a485926f4913daad070a13eb55d5652067bacb470821289a55d3b2a88b551ef391394edb663c3e1a4cc7f43c4ccc743eaa55115532721a36ce329cc726289bdd6a45d3731cf72833ba2836d0b0db2c8c5766228aaac5e6e2e29ba14755d55549e272d)
(br 156
(k 8 18 0xf74dc7b9a6718b6d950d57545555b65b85193eeb56d4352c50d3f75a8adb34c34eca5a98b03a396d32347ac93f3ac51b1d2b34cdb3de771f2caa098aaacb430cdb8190359676acaa66656da086d1fdef2718ea19c63dd339d8db4ee4f0f29659a1e515ee699736d893a1edb52dc614f1f43c42a8af79591f3dd279895d2d5459bc8c3686996eeb38ece155565ad3d95dc4aca4ccbb2acaee340d7e11aeba5895acd2316ba2aeab2aaad314947ecaaaaeb032edee11355312b51134515dba8d3a2ddc47e8a8d0b92363e98d95b717)
(br 161
(k 8 23 0x1314b50b263175044f5414cd3110b2d48d1729286996ca4f52dd29494b53d27a55ba94935b3d5a8f78a89ba67492468acc52dc682d6636935b49564c6d04b3471494b68f711374ccf745e928aa7a969033ad134551720675987334b5075508ad747bd268eb891f3dd13aaa7e24e6d9ef474ed0b44e06525318b9d4699ee938e38b88ac7cab30caf6385063e93cf53181ab457c7f1b71f53d3f63903938db29d6752e2e12771c5c71ced410e32b58e999470b34d033ad7e2cca723ec74fc8ba8e4cafdef2b049a06bf2be2e45d0b3ad6e48d4528d697baec7196e5f923639864ac91b8d65859234add651d3349e7b0f)
(br 181 (k 7 16 0x2073f53e570b3ad2344c36e560b996a77452d50d899ad4344cd76631722e42e2a9189f2be2675cdc524a140d3b95a7a2929dcae6e91bdc95a269baab0f23e9b92d4dee24df1a27a98c7d174548bcb53349c8f9665fa7e8e1d671c7cf74dc81ace86c9c3dd3f174eeaa5c5372835511771d1cea1ef1f44d174552756847e1691a7681b1d1714745d53a4ab2aaa7a69bdc8bab29dafe564dc9bd161f57) (br 186 (k 7 16 0x28b0b31d0d43c5268ab2aaa86c5c95a1a89a831526eaea2aa0c8c5cd5d54e2f2d05f55bc0b2eb8cac95d550d4de9218942cc3898d5c5cc34eeab2b4de8a48d554ed27a090354c47d3e5b98e47e8f0b554f72a67bc4d0f21f374ed2b9e847c7c6b49a89cac899d69f22e9dd565b57) (br 191 (k 7 18 0x226435c16655d98c5d1522a5093d4c6069dcac4c4a2c4e2f2d1457bc8c91a5689a6eacaaa9ec3c21b1f4fd0331d173dcbf18e8baba96a2a75a3ac6226db49c8fbad030c73de7aa0a7e9ba6689a5a8ac2c2263ea7a6e61a4f2317e63a06859d7174f93d57493a768bd548bd151556898a7ac5454aea2a96a2f850bf4ee269fd16564ed17435655549dcf61f57) (br 196 (k 7 14 0x14104fc5d5954e6f2d25a81cad0d12b40d2386b5a9bcc4564f714f2fd0f89a7e09b7130eab2b0db3de7f234de8a2aa9f17e63a9e9fa4f2b4dcaad1e5a47d2751c93d54aecdc9bc36821d48548c18b4757d41aa9b4256bd90347506ab9911338d732fe8e95c366357) (br 201 (k 7 16 0x26f1327e63cac7bc8c9ba472d2562929dd15159ba26969ad5156598c5c95a269baaa9ec3c91a3e9b94943537b88b197e9ec7d5b53d37cd92d4c537c6898cf55d4b49eac298a1b6525a98d1515a392d18ac2cf4ea22e98d151556898a7ac5117a4a5b15514a9e165612b81a267bd1cc324e9686dd063f5f22b651d73baa895a769bd1559595552bea9a4e89a7695cf61f57) (br 206 (k 6 10 0x141594b8acaa0c555922b55256aaa6f2d4c4aeaca8a93796a62565319597157cc324e4562e9faa9552151556a1f57) (br 211 (k 7 15 0x44c6997e5198f2b4b44c5ef230bf95a6e89999576631712ba2adab2aaa9ec3c2071f29d5b44cf72fc8ba0675a3a6e3dd3740d271ee93c2c85a4f174f92344d2745d0356896ab29eb14a4a631527aace14899859fd14b8927bb986afa7755959554dc9bd1495a269ba7693cf61f57) (k 8 18 0x8aa6691bdc63cdc96a922666317226aaa7b0f22a9e8aec5d1598917968a4bde4687a3c4c62e8a898c5d37899315253d455ee87adc3dd5f95a2a456623dd4f9192387a5aa32e2af986a08a5c7c81cf55b22e61c4c93afcf70db4c52d56e7a89a2a75a38b8c7d37455314b52726e93c8c96a631725a98a7a9be6c96a629be34448699d71f9eac25f8c55151589d1c51e06455377b9d64b5278bd553e524c2cf55d0e33de3e89a2e98d148f8d393a2f55226859871556896ab29eb14a4a631515f9eaba8aa5a8be147b98e53cbf30e2617f71565859fd1470a2e5dd9bb8abe9d987559592b4dc85a2e95a769bd1493a2f5959493986b2a769bd54afa569ba7693cf61f57))))))))))))
(br 91
(br 156
(k 8 16 0x31e2e97a4e14a5ab1e3e2768fad49d5fb6c12f8fad4b92bdb6d70a2b5e2e6390d49c5c55d435ef1f4dd4ad31b626ca77baecc3057c652729f3347db69da864dd7635d436194f0f1b6a98c72fd3f13f28ed655d8ca08f73b17e9f8ff4b34e3e156a5a831f4f54354d3b9684a97e6dc5e3231d3f2ed1f52e6e4ec5f8bb6dc5c36e2e9ec666651d6321b3b21aa1a76a9c5e4ee325ea38599ae2ea9571c646da5f3114b566a646a5f378ba82eb)
(br 151
(k 8 23 0xeebb2fc4de2e7c98e655176dc2c45cc751cdb85c7c534a52755e515421b69f0955093e54aed472b44faaef90a15dc35a6519264d97258d472b4935f98a0b527576a3b6d871327628aa12bd3b55cb92fe270f133232b1a7a99c3db652d336998634e3e4351722e7b13339a1e3566b10d1f51d5edb14557a5abb89b5c89a1e4aa7a98a8613351dae1dd77134650f4edb643d2da48a4a5a8ab5c89ac636a1ec534e2e45d8eeb10f6d9a68fb3c998db28e5d95ad33168642cdb4d85693ed32e4c553a3ef7)
(br 166
(k 8 18 0x9fb5d0b38cf72ecc334c35cf734e1a9da2cab92650a7c6b942619a69dacc55c55515ae21455699eef90abb5d0f429429db6c1af131ae69d2cf736e1aa2973266a9d266e4de77171133dd0b7c88ba9565aea922ec5a972d786cc422eeb31ccf34ce318f0b44e6f191896d94715e2d6ca50b5c4fd0a34afc5fb8c7cb4e26226db31ccf878db1f2d331e161a66d99e854ecaf7bc9c36e2e4de167ba86127a4952b8a94758c89d225711654e9425910a528fe51aa4b8ac66bd76272d)
(br 176 (k 6 16 0x12d8b899d5d374652d45daf1331ccf051ca199d5caf6ba3296a764c5574ed2d8bb6c5153f4ed2d50e2ee314128331455ae8ca5a9b8c736cc58bbac4deaf0b06d965a1cc5498ba2a8c94396bdd0f) (br 181 (k 7 17 0x4ed41127a0aa64ca160bf4b9363fb8d0b31c98b4ceb8b937b8a7c49cf789ae631ccf8fd1c639ee44c2bdc655b1e3e93ab421b4154d4789b5d0f22e4b52747c3a917ba93259a3827a9d8f6c78fb8ceb569332e4c530cc74fd1f42d063dd760f999c5c8bc9d2d11789c7ceb6ba1f43) (br 186 (k 7 13 0x85889a87471ef4118e6d97e69c2e7a1c6859eead51d6343e771f23f151c64595e6da167b8a9b4d0f31ce342e6eabc5c3a95a418f943626879ee31cdb85871d0ca1c65138bc9c27c838fa769ba4e6b9ee75a262969f51e2f2d) (br 191 (k 7 15 0x465314b443d9d8fa5a3e559509c496a3e51d5f89098a1bc5695154b53da38ea1a7173adae87a1431cb9a3ac64192d5fa1e6ba6438cab52d0b8fa765095ead2764c94142d173ad3e17e67986234573e50b4c99c599329f25a89a6293e268e45c3bb1cbf30d5a1336dace9faa659d337cc4dae4ed2745e1f57) (br 196 (k 6 13 0x45eaa2fd73a39aea7cb519434aaa1b41283270eb4aa82cc9f235e1b314dc42cf951e3e8caa2a0955544f95064e24f475065a2ca9515af94366343) (br 201 (k 7 13 0x22e9f43c5062687b5c9ba3e47d131d573a389ba7ee21314f682a3c4dae5161e8511347d194f573a3a1e51dae99127a093285a2e173a0c4dae9da1f9d0eb4ed173dd8e61917699aead2168788ba0c8baecd743ce2a384c62e75b5c5052db2b4a9ed1d0f4283a97263d1c8335d0f4c94931d3f336a9a17173e55b43) (br 206 (k 6 10 0x2971742c70d047598e619a6ad43c11a629525c95b4189a1ed72768ba1649d134c5194555a4cd374b5762328aa6317504eb6ba1f43) (k 8 15 0x18e69a0c8baec75b5d0f1171d48bd553e8784c6831343daf571c23162e28b1319f1f1d573a3a1e13d4c682a3c4d0f6b8db30c8aa8296a7b471d46d9f29f9318b9d6d743e8604ed5e831345c96a8b470b59eaa2a2c3fb28509ef168eb8aaa31cea879ae0d2469f2858eb470eb639a69f43c1d7475662687b5eae38b475c5551a67543cd70573e50b1d68e34c9b2e4c74fa1e6bd5f4e27c554c741d0d0f1f275b5f6299127a4a7e54c8d42e2e10b719ee55c7d8e4f4857c8ab43ceb23e579d67bb1c554aa3ab0a5290aa2b4cc321ed7ab846a171721e75a16c7504f91d647ceb2bc776388cc5d41699866bd5f7609563ae2a4a7f3b27e6b9d689d0426ec2a6745a1a4e0f7b8ab343a4a3298c5cf9d89494fc46a17170e32ad0b8fb1c9ea62f91d663986515a66bd5f4ead)))))))))))
(br 86
(br 151 (k 8 18 0x4fca50e18fa26a4a7e9f13e85c0c3da569d8a2a7b1f4544795e41c8c57e3e57a7dd6257034ed3649d461459ba869b47c8ca6e4dbad2b8b88ba569ec0d761764ad27519d7030a39ad6350d231cdd71f85a1ec712b5ae069d87740e1640d495dbdc898bf758b945d6a4d850dd71f63893384a12bd76d7216758eba48859264a93ea52be0635a4787923d3e4ec4fbacf752c7ca295d5354a294aa48937031d61067b26d3b81abd8e204a54548195e49a5449a2a4aaa576d30776395e93a1e6ba264dca28b55fcad1349e06c3) (br 156 (k 7 18 0x30d0f12aa4bac57a92d75f53d13d639862da28249448c24887b27cf247b1c70932478f2bf0f28c922bb4f52a254f95254d12b3d5a8bf42dd42328bb1d0f23e91b8c6395e59bdcb91175251963aec4a94631d577b9765fb4cc3aea942929dcad318b870c5d592833b524f98f8aca7631cd335e82955264e61d549ba9e7ba56277798f9172b29da831f1ef23ae8959239ba3f713869345) (br 171 (k 6 14 0x1594f4a32acd73de3e47d3149d178191757b1c8babe9d9f2a0afc6395e4997ed330c6b9f21c65fc0cd335c6b9a6a9c4e4e98a1e3dd3144e4618f318b975296334d) (br 176 (k 5 11 0x48d3146450a2ea495e11254d24af5f8932bd722fda63e58646487a2eaf5258e4ae0743) (br 181 (k 6 12 0x11750513227272463e64ea2cc44ee4e98cf4baa929dc643dcaf5d93b42c99a2e98b8d0335c89bad7e13d468aad24f752c7c8babc8bc0c8fa06ab6386397f1748c932ada631d8743) (br 186 (k 7 14 0xa4a1e89cdd411593de9289c9c5253b9ba4f19069c0cd731c6b97ef993cf443d13455174653711771a267ba07275f8d75d8e33ac5153d719ae75c7c38cb98f9ae48d1743d0b52d24ab15393a2f031d681a2eaf6388f95e37a06c718f172ac932ec3d926a0afda63e58743) (k 8 18 0x1a6bf3d91eb3cc47b9ae3de632743c4c5497ba97230f957663130c793a9287a8c18e6bc9d6a2a90a98cf4a4a77190a145d492bd763ac8ba566b9d67b1469d8a57ba0675c2c819af411265594a6bbe57e3ac7c9451d4955051a217454654b1f09fbae3eab185529574924e8fa2f031d681a2eaf638d740c8f20649a4eaf29c75a068b956c70a5265473d926a0afda649cf931d87432cea5a623dcd72ab3193a1e91931516260d75a93faac9d319e9494ee322ec8f8a34995e3e50b7ba066b9d6bf0bf4f4f78fa06578a546956c7246559265d97ed318ec3a1e4c8f85fc7d7340e8a57493d5515a0a628c95522745206508bf31d55215f3314669b89075a7a559eec7214d38f94231d3f578bf81830e06859727b9ae6998f2743c31e069d90a50c5c5c987234669b7f)))))))
(br 151
(br 76
(k 8 15 0x1b68b9b4f9146759d486ad445d2b49d2331ea3c7db687895a4d2d4ed1f858869d54507b4ad066d936b52564aaa2a925648a960636d334adae1124d92ab50da188b22eae4a2a9aa975b1c5289f4ad3925717276abc3d1f10f89a869cabc44ec6aba73036d93943d3f23e89aaf2b2730375895a3e8bb6c9b28ceb6bafc2d4af25699c5d2317e8ca570f47db6262a5a9cbf1531f1532b81b3c9584a9f2831f34709531c9719d7f184a3aecad7e45c5f85fd165648a9463a5431e7715548a93dd9e244d727ccf57942d3)
(br 66
(k 6 11 0x12b40d1f29ca923c9b0a527ca96d9ae678eb40ccf51afc4e4d728d172557ed310f45dae7590f45d9ec5067c3e1a2fd134ae06c3)
(br 61
(k 7 16 0x1f286a33752936162475a0661a1c3ac3511572b29524e8ca5a887b1cc32e4bf52d3430db647d1381a1ae12073b11f29eeb2ed0b6395e879ee2ecaf2e50f6d9ae5fc5c29e06cf1ae5fa66679862bcc727a95c3db669a3e2ecc747cbf34e1636dd60876396a619d667cad2d49c9b50d1f818eb40e26a3)
(br 56
(k 7 14 0x4fafccf21ec7244294955fa2a9d0ea43d4a4e8f23f9224bae44e92abb0eb529725db14514aa2298a35cd343d266d84fa1ea3b1cbf34d4a67aa434d3d26d76528d74557261a843b8c72fcc33dccf818cf50a3eb508fb6d8e5f8d333c24c9f638876bae43b94267b14b57b8465ae4797e931ae5f9dc86a861e35e262fdd60b92a6568fb1cb536cc33ac8fa4ecf2725dafe06a3)
(br 51 (br 71 (k 8 19 0x11714a62a2a5a92c9d99f4f16b69194b4a9e3288d1bc8111adb30ccf5d8ea40cf721ccfa39173adae2853b8786190267aec7522e758cad727b0fd88d42d576a08b56ba1e12abb27c91186d743ec39d28aa8a2a86a32a08b2a5aa9072b918496a8491b0e241a54a4a96a40c95508869f2c525433e8e87a9457ad4a1ba8c52543495e87a9457ad4a1e2886ac2258cb63142bb142d71b70fd88b0d8c5aaecd743f3a18657a1ea50ee57ae4b50eea1c49245d93e11455315522a49f2052a488bb2bcc35084566491149a2954ba9d57231d3f45cf933d6a5d0555494236ca72fceb34caf28e4fa1ec333cb952875ae4a5274ea159e4912a5328cf5ad343acc35286da94c35794e21e895f92a5d8c5625415c93a33d6b39) (k 7 19 0xa525491204b92d4a112b44d4a5c96a508529e49520462aa4a12e4b51a83c9125490248a951509220a544d12a26ad41a204912a4b9284509d5152d44249dd49d1725a94213a912e4a111aa9108e12a46b610955492230d42194755c8f95a97444d4a10d3c922aca949d328ea36d0d27d133e56b4d11f2fd4a709224a945315724e96b39)) (br 46 (k 7 13 0x2549f176a39224f9615348a35cd333c6ba1ebf2a8bb43c912fd2a27ccf62aa4245155d95e61a84ab8abd156522a82cc92209354a93452a857dd4eab909363a1e5f95e24caf7b9ae6199eb5186b2a2a4a95e2fc5d9a6379225fa55522247d284950bb4993ea9628c328a45194436ea369d5721866d9ae812e440a84951025c8da7ca2a754e56aa3) (br 41 (k 8 17 0xfa46aa4b90daa11846194a91152508c25caae284b92a4a50a140ad6ea2ecd72ae2794f0f1fc65d8840aecd743f3a2eb472ec75b5d0fc48d45c895508eb5a8eb36c7ca2a86a2f691f2aea2fd113e3494257edc759b64b1feea16a50b1abb21b631d6d70eb9ec3c7f1976258c8b99ebb35d0fce84893e75a1ea512aa1142b5c492406a50a049d2256a244892d49d3a8b53289151d0f52d3429cdb34ccf30cbf52989145415c93a3ad6b3911a3a8ca288a52a49d488915c8c212aa12e4a9216b18b6439ae2e4eb751a881254b92d45a92aa114a43972204892556a255437512a7ca1a1c345455594652d50713b12f243ca185ac643e74449c248943612488793e48a94a12745654a4e99444d4a7502d1d50232912b5a68db35d1f34cf73ae72a3) (br 36 (k 7 13 0x48ae49718643abc9521e204b94b8c3488c32fc8957a946b9865dad45c96a3ba7a44a842bd124887cdd47c98e6d9e46121a419f29117e5da054a0f29f204db4a83e8eaa6a7c871b6a55c91942cc5384b95a8b53151525542a3) (br 156 (k 7 18 0x890bf33cc334cdb43ceb3ca94e118a9109f24d8a950a2c4a82b92744484270ad44486d48861434619f2913854a3152a514c5625415c93a33d0f35d6a8f1653c91e6292a4e8b25a8a7504a35c8d2352068f8d74acbf879d6244434f9489c2a5254c4a82b927481a1e75ad51e3f) (br 166 (k 7 14 0x2264193e48a94245595290d3e53a6508a2886ba04f9274ca4489ab514a5a9d4142812256a14257ae4b53a8c31024e912b51d545328a12e4349865c91250a7c750cfb1a4481d1d0f52a3c44d4a0f2289125c8c248a949d328652244d5a8ea059114a140912b51224096a7519e5a8eaa29943ad3e3a8c348a1e40e8ea5478fc284695a8ca30d0f31a89aed4a284b9274ea35) (k 8 14 0x7d2343e91a52a7667aa45296a6198ae114a8695236a44268da4688aa113a368419b47d235522448d1f542245722e4c2a3172348a54346d4886f24c8d4f5520f44d1b48d115420da910da3e91aa911aa1185463f08d33ca55494230972ab88a92a46a844a98aa910687a9428502b5ba84aa84b92a4294f24a902314c3185425c8812548d5496b75519191946798640aec591d48b9d6b48cad72269ea330f095294f25a8e12a6c2a3d888ad8d8d10d45577751644099e61b5c8acaca4aa30fce8a918469030a8e8a96a8443591a2abaaca2a8caa2a0dd71235)))))))))))
(br 81 (br 166 (k 5 9 0x3dd3340d132fc61c9c899d6d743c38cf7869f29e85d61a63c3cf78c91996a4739) (br 171 (k 7 14 0x8fa462c71f85b1c51d2b638b369bdcbf12b7ba66938afbe626d71870f27a9da82504a0ed59d1b58fa62566568cd74709f2acdb47b9d72d4f58a2be91adabcc7d610eb91a4f314f519b289dcad312831fa2836ccf8fd05314b6ab39) (br 176 (k 6 11 0x3dce313b526570f40d2d1ee75a1ea4a332306998f4f1fc8f2bc2961649afdee44dae246afb02a4a772b44d194ce1f43) (br 181 (k 7 14 0x49c38c198b6919567520d8f1f1fc3de568f8f6419765591f49986bf1b68aa268ca6291a4eaf2466da8e3e62675b5c9992b4ce9293a330f030e565fc0e4e57ccf287474ec6396a59b6c6d966d78fa3223ef749e4635c6bb0cbb25723878157471f2bbced4162a323fc7d0f7186dc7d0f48dd739) (br 186 (k 7 16 0x256f72bc09985cad13464937bafc38cf740c83638c7698835fc7c57ceb8fa26d7216a3a763ad0d576470f21e7b9ae6997e61c9c48f724b495c8d19b88892342fe3ea57c84651a268c331cea89ae9c2294750628911f528ba4690a71a7af9389271e4898690d3e522166c728ebf232bb0a5244f6708e33ace1558914f926c54a89da8ebf33d194c8528eb5d2e349435415c88fc341c9c3493e56b39) (br 191 (k 7 12 0xaf40d2d0c52ce3e43d4257a078927635d42819c42ad8a5a9865fa1447d032bd8e6996a3e57e991559399e9185996acf31e3e23fa52328fd948fd15557b84ed8a8c8fe69c7d4f49dc60d76293e69c7dd648e1f39) (k 8 19 0x11f186bf2bcd70c3a4c3c1063ab1d638f852926f749d7ea38eb6ba1e710932ad8a5a9861870f35d7e8507545448a1ea514aa2a2aa9639a65a90b49c932acf957c7cd1c85a0d0f35d7e9913d9389dc9e5691859b14b936cbf8f88fa1a93a32a5384314b32ece23ca34294af6297e891f29117e5d923112ab27d8a9519e990aea3aa64f90da0ae44354a428ea4aaaa9d7b836e76a4cad3d47d1951c6399e6d95d5165723878639726297f270ab36d4ba396518a93be676244952d49d2e6831f23f0f7184f9a65fc7c91c3dd73915e3dd7e3dd136b835cc52fe8e85cb5594554525b4118534eba8aa32a0c8e3e2fcc39391f4652787838cdb35cd33ae3e7b8b593a1f474ac274918fa4e9692d4368f5923ea1936514b5958b6bde33230c5274b98fa4e86d067389))))))) (k 8 21 0xf2ac953555654a95559462b8945868f71e4d343ce349cdb7cb1c0c6ba31c7f2bd2a215456261a43df2bf0312feba86b3c9581a4a55f92f1727dc6499365789f40d535995691a1e1f31f48c8fa47032ee165995c6cb176d9532fdd62fdae4f424659585c39905f966323fa07711176da0643c34f967ad46d9663c824cdb40cd243ad4a521452d557e7b9ae9d09a2ba4e97e251753db289bcc86b6caa2a7a6d137993124faa70d5a863c355507b27db69ead4ea4354ab9))))))
private theorem closedC2 : ClosedState 0 238 (0x1001404000000000000000000000000000, 0x104101c4109420400000000000000000000000) :=
  (br 141 closedC2_1 (br 131 closedC2_2 closedC2_3))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 0 238 (0x80000011004000004000000000000000000000, 0x10146109c6509420400000000000000000000000) :=
(br 170 (k 7 12 0x7db348524cd7284af43c70c0c38cbf709363847b8f30b21e898793de1631cd74d9d71a1ef0f195386066bc7caba066b9f713a8cc4264b787a3e506273d121a79c2386166ba7647d4f4ec71926779af373ee2f2d) (br 158 (k 8 16 0x7dc4d1f2068fa770b1f668c3c4d28436d4e36d3236cef68c64939f68ccb4102b5aad8f0917e6bb7216ed716ebb2fe1236cbb2fc5dbde322fcd738d03a483ed755c59a4d9229dc2c4c8eb092167bc645d96a5436d0b53a624c5a2a09f64665a84822795205b6819f677b34d74aa14938e185822aac9f3842d265ad1d431ceb750d742cf75b9a28584e1443cbf31d0b40e12226859ef3357485a1ea7266324665ae5) (br 150 (k 7 14 0xe34ed3717671bec296a3c7d4939537ac8bf70a7693c2c28654d3e3e70a7693a6e7dc0c2867bc7c8fa4eef3ed4a524992945d1d52a42c24529ca0f7a8962a51ee5de3f75395b69d8db2ecbf31ce53dce14ee1719) (k 8 19 0x23e7ddd4486f2ce90b2df1a40c7b9c68f8c7859d48fa169dbacc447eeb5110f5454b490ea44aa34106bdd6aea497542e3e44d5f190efa483aafb31226ea29549a8a830911f3eeea2be32a8a12a0ed4a49ee2268fd443ae349d988a5524af8ce5463aea206a590aa2a4e142bd9abe843f42751a25fa7551634450ebc513ac6aa3959895726248c7caf8cad42755113aa88ab36cea1d4ab750db3aaf26510b50cebc511749d0b38ceb95113639ae8598909a094955d3b2bc7b9ae858c84edd44890a6b99a70a25a5634b19089596235d265095e81c8549c2d3422687d454d0ab16a9a22a76621ee85a27512763258a42e5))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 0 238 (0x80000011004000000000000000000000000000, 0x10146109c6509420404000000000000000000000) :=
(br 91
(br 143
(k 7 14 0x1772333c2ece57bb6c70b8c4c5c71719a70a62fb28e33cbf31ec69887da46a19b6bba79730b19a9997270c34ceae2a3a6272a92c49323dd333ec6294ebb3967a0a5388babb58d472165a86c248b909465b69195ed71099e909b189999aaa4261b13)
(br 150
(k 7 15 0xba99e0ba38aee8e2a74553e66fb29e3990e4d95ee31764f8af71ab2f72b6699ee2e4e171886d156399c5d2728e998bb27d27719df2326721286699c6938e38bc648b9322ed43123ace2d9f1ccacddd9a232aaa86cdb18cd19abb27d3658ce551c9f5c90d93c2c9999e7ba4e85a464353753e2f09)
(br 164
(k 7 16 0x13d314a39c70d1331764fb8e1a4ce6a9ec8cf73bc55a4f0b14d266adc353d28f354c5f65f98e7b9534cdb691893b3d4d5c6170f1765799a70a9e93a1e6b86bde49d31662a090b34e13171a2215c2578d3669ae42d17a78d743e4f19)
(br 171 (br 66 (k 6 13 0x1454dc8ba1f3148442ec6a3a1e6bc64e51ee8595b4c51927e8e29a8cb4b3333dae44e1f0d21e89979635415361b550e5555f6639b6679de71a167b8db42cf74c61e42e333d) (br 73 (k 7 13 0x4350f42d3d4253548444df6849a248519a68d75599e3950f8b9c468956679098bd848b95667a7a4850d466fa2bb3146438c353d55486aab892290f42e6a211214669a48519b893144caf4262e34d1938d9e5d28eb8aaa878a2c4cd36b9ca99) (br 80 (k 5 10 0x2ed0f1de89d1e1b455548ba264250fa6a1a52eab3111384cf4879de85cd487a6f21) (k 8 18 0x87bed1918f0b3bd17172e31314f509a290d4ac4c314b5898e5485f62a6fb2ed1348e1e7ba2eaf13e5d9ca8791321df644cbb6b81c2acbb898e5485f63eccf879ee8b85d956ef33c2c62644d092961677b6c559235d946fb13e2bca55d9cae33b8545187f7d956384a55d91323cd14fcc71f691a1e43a266baef72185dcc4d0921290bec8997691c3cf745d5e2318a679c67b90f4251942cef45c5da1658c4c859198993f49e1ae33be7489a3290a1251e1e8b9ee13e479e46d2748d224554d75599e2949d709c42a4651c479236c2491464f97485a125561a8ca277521e85a268ca134d21635d852748aaa8af5a94a72a64ee3107fa3aaa4650b44d7672919424736b889bee1e27b134251943cf745d5e4d21e8b92124e6bc65091f685a470f1c7173b96c39a7e3f90b48d138790b44d766385dc4cfb43d173dd5e69)))) (br 87 (k 6 13 0x938bb6998e6d9af133ecf71ae7d97691a262a23d99efb48f070f1f669c5c31cd335e2644d51485f67ba2e44d2387ee418aa8c2519899ee44e1e8beacad919485c6a89ef9d) (br 66 (k 5 9 0x21e84d14e555443d1384cf44493b0d22f211138794d396129e90f3950d8ca4293) (br 59 (k 5 10 0x44d0f45d0b1215d88751beccf38c43df66b9c677a4e6662690a2ea1) (k 8 18 0x5d5344a95271102992622170f4868a4c53d46626515315753d53613b90a74258a2645d5a9314852a465ca2632143d13aa8d74c66b9d1132c24ca24848b56296269c368aaa8899ca8ba9aaab42610f653b14a6a766242c72c267a48c6b98e6dc3e6a45cd74dd0f90a8489ab244862d14e59890f42517a6aaa4c61a42e6a9084ea6a33d1738d8438dd489a12b899e8b97498a8a4659a6ba2684d345aa65263110f21e69a2709a29ca42517a6aaa5544ecc61a3967a1b70f9a872cc489d15410aa5a98a72c253d46487cd5264d0cdaca8a4650d5c9176b92345e1243cef48c91c2458a9a4ec352126290c5d425b087a261ce34c52766244c89c267a8690f9aa424d4d16c49aa428cd349e8fb424d138dd4849a3612aaa2a7a13b7dba9839a8845a9a267a2e5d0d341aaa879ae72a652669))))))))
(br 81
(br 137 (k 7 16 0x69a94c51034cd8a5da8e85d154d1038f9c68596a628719f6b5214a0b150ba68ab5854d7284c96a7dd450faa95114a50b150ba2cc415e8f93ed743d0b3ec8fbbcd3848d338caf2a498afd32709633d2165890b38d2631ce32d50a4250f9d94251d5e8fc34ab8d19e90a43d5e5367719) (br 129 (k 7 15 0xa38a71ee5797eb5988c7334bf9b853b3cbf959f7214b5270d1988999e931262bf2bd2b679b67da430f24e9bc244c53763c8ccf90e11a62a97314852d579314852dc5890899aecc52dbb86397eaf21d9f6558b5dd9a0af21eea4c90b3d176a3cb6131f) (br 135 (k 6 12 0x13b1426899e53aec33e16c72fcaf35c6893d6b95e4358f2309b176579de56478d133cc723e6e334cf2ec579725dc24a4ccdaedb0b9315ae24d5728576fb) (br 133 (k 8 19 0x1099591e4d94eb39f6bb2ace331d272fc6685d6798e5a921c7a143bcf7296b24368a84a925fa4c4c65651e4e90a84559620cf5dbbd373ecb1afd9a4d838aea42956afd654a27a7dd66ee0c26697258c3521a28aaab2509d4639ee5fa948570a124f5493ee4f2d1a64b98e93976344c734dee7d9274852d2ce6393fb32159f3b0b4cd54b4f59e2accf2e4a5ac959bb8b1aba9ed4463a6ea3d2e6219acf3ee7652531344bf19e6d93242cf46798e5fcb6131f) (k 8 19 0x4654d0d758ccd385318c94257b4d3b1ee24c85524af4c53b8cb6ca58d333caf35e1b2b13377c9c55d5149dee9e8a14b61b231264295e96a77211de10a49d6496d8caf14babcc53b8c90d958ef93893214af4b5274ee42e32563bd779199a3ddb636d4b4ae629d85aa77194c5c71f0c56b9b6699c638d2d57bec7b8fb938a2ad2aca82f79585db5caf06896a5dcad49a2a8634e6e96bde464c4c55245dcf50d4b4fb33e3e36c2ea52aecb56dc7cfb34cbf1772b29ab994296c9ddf09)))))
(br 66
(br 76 (k 8 16 0x15edb08aa6aacfb0ab24d2e4e893a3edb26d632ad0324ce357b3c10b466eab09cb3d1b6ca9cb4d2166ba128ba274522e89d5572d30a1a3f3d15e67a1e21f3d0968a52aab314b4275b70d5cb4434ccf4b93609b6dbdc4da8e49b3cd35793e4248fb6cef33cd71b669abd4e528db33caf55b3485a1e42d134fc9fc5d0faa91743e9a43d13a2945244d743d4a2c66bc7d17968abcf5695855147cab95e9da3f754b4e52963242d130b952942611c78d29aa0a3296a24a0955969d61ac728a2e4692469a1c6c7216a6a1acf98a1253632b5) (k 7 13 0x1ccd7344cd035d4e4da4db61d49151cd767ae4359b6136c725caa9cad31eed75c99aa512d1266d935510ee894f58e27cd73959ea91193ed1744dae418cf19ed7489caab08ca4ce331cd3345b64394a55abc38d093bcd71aecf549c25395e22ed710ea6b955555b1424c9f20c52b8d036395e5594738d9eb5))
(br 61
(br 76 (k 8 18 0x7334d4712c933446991f6b89d544398fe579a6359d44512e69d554510f6d9264b9a66567ae4a9045678754f9de699ca6b8d7206cf1036dbdd5e36cf735cef5392a5293548ca520556cd0e324d0f6d90e26f03669a240d555153b195361c6a75283aae4653453e21edb26cd3578819aecd55935194a554b1c207355554524696b959a7791744da671893a3e86a333526a8cdf469d1c87a3e8cb6d9eb108fb6cef859568991744caf699c6bf1033ec6dc2d9e2055671884c0ce3638db38d7eb5) (br 166 (k 7 15 0x11320ce33ecd32fcd72067197eb10e34ecd2968ee819422fd628717e71a266b8e32fd62931c68d24284a1a8c9033ec819f671a4e2ecf05093b595aaaa628c54090f9ab846296a314e52d5022d4e5be8c52d4de4666aab266162af40e2640d0f90a5a34632db) (br 56 (k 6 16 0x679a672a74950cf5d9ae699c6a126cd12942ed9e719b652aa46baac709365594acd10338d7640c936999e6bb1427c9143d525db1c85a2e49e2687afc818f7385b6699f6af) (br 176 (k 8 16 0x27aaaa429aa847d9eeaf22e8993790a1303109a2a7aaeaaaba84e1148d3795552ceca8a92a0aea90afaaa8e54ccb19e90f3be6a344791eeaf1a61a5d4b5395358cd5c8b893a490f508fb5792745d0f44e06575454f5559d95d6157d3942bd4a22d1484cf443e0657cd7622bca11f671a27031038798f491213a94b3bba94950509262a0c34e5554284695288b4523287cd53dab884529454f5355f48d5d8a54f4bbc690d4f6e2aa8cfa38db2fe1e4651744dae2c4a1225ca0d21684a1e588ef3ee4242d199a8cf396fa2a4a12c4af8690f44d4143535aaa7a5d093ccce344d733b8bb35d0f5544d1de7644cfb34d5e45d0f44c7da6f214260649) (br 46 (k 8 15 0xe526287a5a90d14a29455466247e5b5508795f795a68b0d2aa21d5fbecd468a2e162511aee11d47bc5f1e4b4849a27da833d556f2294c528e72aa4bb22e7dac49aa32b5858a12bc8d294cf43871ad4fb23e969f71743d1990dd46356f52490d6569a2931aa9553954596a6a564314b1288d7708ea3de2f8f2628cab286aab79152529173ed625ac2c5a89a5095e4699e52a1c31ce35a9f65552d8ba1e8cc86ebc517957d7d5a68a96a6a4f55927b8f13d5d9ae87de4b89ca87c2c5a91a528fb67a1c53e8b21baec4a4ad245d0f21e7dc34a399ea8c24a79f721a29095c454a9258d1445194a5255513965a22f3123f2daa8fb3447da1c68b3e6b89) (k 8 18 0x4245cc7757e624c6434523e8ca1f3515e8fc3445e629ad5433d724a9525899b2d0ca2c45f96257a45691fd0f2ba9da8ea09caaac84c73a858a54b54849dbe90f2c4e523e72c851921634e435517e8ccb54a42cd74350f4666a2c43934459284811e4a9468e55544d5763a9ae45dca436aaa3e3c468aaa948d2dde44ed2dbfaaa728bf87a8f0b10f35e6a2c48d33e8e2c4ab918755f48d2bc9634caf35d4a8722ea09f721248952744edf472a428c8c5486aa2c54735e5aa5352489ca21ccfa39ae87cd42555d4d5766b9ca8d068650b12bd22b48bf87a42639d440a424e9626ddf498a1258a3272aaa96a9442d4e379f668a1a87a333509a3291f40d2d8589ac2f4a12a589d4a5bc95e0c2a519469254a91e50e3ee422d9244375))))))
(br 56
(br 76 (k 8 24 0xcf35cd357a84d108a0e56d956f73ec7bb5c7da06cf34d5e43cd734ce54eb34488c7344e334d5ea508cd746ba752d0e3579a618436cd3a39367f6388ca62d0cf48ca134d435352f32d488d734d3b7515e639a621a87dd52224cd34eed4ea27a98a32a6a1a9690f9a9d72a4b50d4d70a0ce488c735e5a579a675aa83ecab42d9a36cd4d32286998e719168a5144b93b3532885b1cd338dca31ce335cab1cc21d8ee518e972754ab92329e89a0fe71a94654d53d6393aa91b669887a2e95c0c81b4d193bd2d09f699df3b859034ec9326c81c2d174251967844eaa95b6c81b3cd78f945294954d5c6bf) (k 8 16 0x4f92e5494226cc3a4d1f52b1ce306dbdd72d73441d44535d7272b3ccd0d336e1667a3e294a971afc2fe062846b699c6c509135d094e92e508aaced354d91323e96837091bcfb3453e12239612754ec29114cf184d16d88ba12a12449733432a6c27cea62a129d70aec5293b34c4aa3471a95b6af15e0f766a54a12a484a66c55d8af418278c6753843a8fa36a8a39295222a53e1dea8aecc533c86a6291a428cbddaeab))
(br 51
(br 76 (k 8 22 0xfb1354e92e24ce357b3c4651744d72d30489a64edd5555152d194a55cb4414e47a1e4fb6cfb35cd326cea12aaaa29ca36cfb26ccf34d5e1d42555535394679a6af5594acd0e51952607319509499a70b36d4e439034b53b195362e4e54f89b5091f11734e1648cd740d1f6d936a752935514e52955e14268a6a7551448a9489b955621a9ed141967b350fea554b1c206db42ce3216ab679a64353d216819a73521689a063bd36699d496b959ab121a276264b6168f86dc7d2d4249b49d138190326e1ebf13b2bd1f6d877c2c20d264d95edb1b67b8bae32ad8e24c8cceca12bc84c7d9e47c47e26878d6af26d7eb5) (br 166 (k 6 13 0x1af2714598a82848d786909beb1f171a67d95e4c4fb81c8469a17191a65f8d7559c258c4d0f2664cd41515554362690a5a68a32db) (br 176 (k 8 17 0x718bb3ecab38eae7722e89a1ea10a543cdbae834c3521a2a7aaacec87a2eaf22691a1e9a937556423961303232878589d57dba8ca43d475296a14a5acc44e8fa5892a52d254186951504b17292142d0f545135050daa82861a4550521424508d2a5a290f48e7a4851943d0b9a88433cdb2ac8a2d6fa40c6924caf9a8692854a1e4294ee26cec3793e559630315652abc3c8da46a8430a7a691a83452a8245d333ecab9a667c2486d0467a2e8195f3121721a2941be90b43d1350445d0fa2c36aa4850f4650b9a91348d0f2c67a5d27a38c55d5cee5753d43d55134aa9b6779d8bf314ab34487a2690aa4952c6062aca5314b145d5e49) (br 46 (k 8 18 0x395416d433e1290a63452161d55198a5b5508795f795a68b0d32233d5fbecd444e82234932949f16c5da1ccf15252c2e1233cd7334a52be2e2ecb97d8af6886bc5d624853522687d556b7514963458d6569a2931aaa5a9a8719f669a7c8112a344b94fa34931f6309a25ab3c849f668b6c969caa2a94b1baf14213596e54f57d495a5415f5214c68a969499a89695f5f67b0921689a434118466a5a5295f171765cbecd12c49aad6ebb11753169253d170af8b9f70d19f0929e9bc868a45c57bed095465a5153f47d0f345691458ba1f310e38bcb6aa27cb11443ed4a8733e6b89) (br 186 (k 8 15 0x36c4d2ac6bc5c770af3a8af4694b7911a328a72d4d145f1ebc96c2948d194b62695e34a1c3ba768f9352c60696c2c0e353c0e628fa8277a32878a58b9f72119a4e8ca2e4bf2bc85aacb13a858a5427c814a962c513458ad49dbe91343d0b2c493a46879633d4851918e87a8a8c9a30d2e23f8b66394790a1e328ab5d4690f35ce51f72146487a2658d5485cb54a484a39770b4650f9a8d44650b43e6a0c45b2bc69528b52944dbe8b911254962e51a4a2e351a1944a89a5a93b7d2428ca1687cd44a8ca408d2a52428c824b1459ae90f9aa346a0d0ca2c4b53a91943d0b9a90b314b1528b52944dbe8cd274652164e8b148826b49559098e879d45a89a4e9b658df43de8a3bcfb47e4258a32728b1aaa5aa524285a3287cd46a21) (k 6 11 0xbf2c45553598a6e7da27030ab2ec9b1f12da88d12d512269172d5625b0cf5d9366d86bd5c4f559dc6d9624855643a2eaf))))))
(br 46
(br 76 (k 8 18 0x579ae4b55569a6aa292e12f452289f25cca34dcab91353aa8a229ca4b88fb6cfb33cd3579362bd45394d34fb348990d4d54511465216699c6e55c9a2c70ea9a92aa11c6698e535c41a5d7236d133ecd366a94213034b53b85a3e245c642d362251f38d3e57afc638cf34c4893ee35faa44b6168fa1e47e2e899451949519a5fcd61a534a7a5b351146525632b1155678af5f885b3ce32fd51a292343e6a2bd574d4e58c863d1612b5) (br 166 (k 6 16 0x26ca9135395523a99a1d5422a58a315515a8835ca7c509528d0204aab51cc349aea91e53e932bc4650367a267195e5f9136bac46791a40862a1f1e9ab8444e66a09f60ab45194e5849a2db) (br 176 (k 7 14 0x11342cd7aae6999f09263412c45a9f72121e778cf85a33355f46694231475c692a334555286ba1f45ceb5a1426995eabd15314674abe889c5d093ecd1baa6b0d2ae90a1e89a8221f4586a6b5521287909899633d) (br 196 (k 7 14 0x18b4919eafa9e8b9173ee1a42d472635133e124dcafcc6434506bbed17426ea14a84dd52adaae21af174268a72aa32d1173ecd3a29a2b49132aea2c5e624350b1c71796d547d9a22d5b924d0e3ecb53459f35) (br 216 (k 6 16 0x4dd4353ef2a4ad2a0afa90a63454b4aca8aa4cd468662a0893a1ebec2461504fb344b19ea428c90b464d743e6a1f684d2559212a2cc5194d4d18683bd23710ea1a8ca9a92abb35e5b75) (k 8 19 0x395416d48b99e98a425465b4528a9faa21a657c0c72c2d0f90a5b550a7aae87de569a2c34a8a92a0a8aaa92121ccf57efb3519e849a25aa2e435192c48ca3f3b1d583282849f65ab847bc5f1e23f2d504a0cc5190e33b9268f95f0d02f849f668a833d21aa0a7b550a92c4ca4a94a5a96ef240c5dc7cfb38c931367da94cf438468c2729a63f8ea4892eb9254848e58b9f6a93445f98aa51198b9f6b12629aa32b585867ad46995e6bbec26d9e5798e6bc5d0f466437514162a6259d4963458d6569a28af51531aa890d565a9a8b14f48ca1247e763ab06424b5708f78be3c989095067a8c84a95f4586aab7923e719265299e8709134c975c935254c5244e5549193154a5a9173ecb558c2c5aa827d8a1d552d8ba1e8cc86ebc5))))))
(br 76
(br 90 (k 6 12 0x15e4b9de4fb6c7ba0624cab26ca14ed03858ab8f886a32db232f771b1c20e1e8b8a121caf47e1a1f74d395458493b8cb3c47db68590b2c51f818c749c9ac0caf71936bf) (br 88 (k 6 10 0x5c99b450cf2fe1e43c66d15278584995ecd2fe1a8f85fc3d2747ed3351038fa46194955153586a2f2d2167191f6da4635ce121677d3e6a4b48a34c933292b19) (br 95 (k 6 13 0x9aa7469a068bb3d470e15150949e5a36c14b3169cad09263174b448a1f278198f24ca59dc2c69a7649d178191357b8c5499a38ca963896d55474acfe40cd75792f1f) (k 8 20 0x36cab25cfb049a766aa2aaa1d555514fe4b90925648c3d1f45c6d89649bed0338d5ecf12b44d19394329ca96d1496a62394d7a2a95554d572d32060afba9a643449cd53a369d4455554528a3692e6529572d1069a4c9b1366ba7ceaaaa8a228973ecd3729031576dbdc49b3c9b34d5e1a66b9d42565481e155551445232699aee51b669abd4e20689a1edb3ecd35286baaa9a9d5451063a914e51ee8ba067d93a40d9e69abd56cd03749c7385a0634d1321f0320ce30c2258ee2d8de33ce61d545394fe418d31fd26db5c89aae5a213542606750eb2d4ed4513548a1e654d820db671936b93453e0db42d4e754d49ea6a96b954225d55226e543cd70936da454a48d0945d0f44c43c736da770326a8ca4cd32aaa2a6d5e42cd70d744cea688d766dd489d54455146b9ee48a9489b955651443d0b9ecd471a9552c7))))
(br 166
(br 36 (k 6 12 0x1566d92771a2677072c5d0f988fb3364284c0c5a962c6a8a629aeaa8c535d0f556b26dcec5c9524dd632d0b1345b655a2eaf) (br 26 (k 7 16 0x7518c6918a348c53aa7c62b84509526296aab18a8d21a8ca7ab10754f9c22a4c52d5564685443cd34f91a274c518c8d709035889c6296a508ea46962559bc54942688a15a9628111a5890d46556163031a549285022acdf7d21a8ca1f351a6318d2378d3226e34f91a2fd623ed9f47226a2aaa9aa1a1f70343e4296a32db) (k 8 17 0x50972751f555514e5194818ee50ad42a93ac51ae5f9c6b1172409423c95238cbf58a4c5a8c52d4ea38d035891748519498bb21b55394d74090d4666a3ee8ecf18a43519678d22d5622d4b137862a7c89a06c1a1f1e43e6ae1091284ea3e88aa29ca6296a244a1258c52d502284a9498b5beaac43468dd5853a88a43499c3e6aa29134b521728a72fcd131ccadb135468fa2c4a93290f628559dc93284af5a84d1f555394651564fb1455ad49e424ef2ec7dc5d0d4647dc3f0e162e526a6531467ad53a15465349a20d)))
(br 176 (br 36 (k 6 11 0x4f431e46718fb36ce3ab9dcae8a523521a2a7a4c53daa89a1c75936cef3b23289a1e8babc87a2e899313ed3790a1303) (br 6 (k 6 13 0x27a9a935d4aec3d16a52e3486a7b715545095f47276a48795794234b5c819f62c5b70f394879ca24ccf36cab228b5be867c0c6924caf9a868984a925455194692854a21) (k 8 17 0xb1144791a49ea9290a6aa123287a268b91945f1eaf12a5a845a29caaaa6a4c4fb4de4239613032baba98334d414268a9eaab3b21650e1e899ca2bd3ba2a82a4a128ca7a42d199a85889b3b2be1bb114739472dd662acaa2a4a824dce590afa8c94546541524a3abc69869454c521aa90b4655543e6a9ed5c2fcdb38cd322e8cd252631c63d24ee4246dc3d13508fb504a734d5e555454d49bc845ac26061515ad7435c8a52a43454f5559d86296b5d6145ce62a0a4281df4e510d3948a69a8298a123954b452133d119a48e581cd762425131f689abc22f7398a129ea6aa127aaaa42a29239ac0c6386529e1f4915936cea52ceeea42d19425495042c5a5254a5a483add662a0c34e521b550509161a90a124252152d1487a3285cd487cf6ae21))) (br 186 (br 16 (k 7 19 0x650b9335224092a628af54555505094356a588b9254c5909d46b9ca90a323147dc86aa35e5aa51a64851942d76a3919729ae87cd46296a5289b7d0d26693a328af1cc435314f5195d97e5895e911624351340d3a1327aa0aab690b9316ba72aab211b65fc3cc73a84d2d5212c4db276fa1c745484b1464e50eaa8a4258d552d5291f49d2126252c2cd71f668c350f4666a35) (br 6 (k 7 16 0xb518a4a8ca8687a2c922a39ca6ba1f351a28f95e634d2a516a528b526df44a9722a5ca34945c6a3416295134b5276fa51d0f35ce52a290d546bcb54a23ea7a42bb51ce528f0b35d0d1a26bc6468c3e6a314650f257a434518a2cd74a3a1e6bcd51a35) (k 8 17 0x1948d26a4094a468ea1d5b6554d79d91944d5638cf78be3c27cb13a9555291f2bd1a2aaa5234b77928e93a1a8ca1e1365595e5f9de67ad49521e8bac4ea2e4b12a545394951951a254e5be8b152a1c344ee5550f9d94b8f843eaaaecc53d21f358195551e5b0b038d4f039888199ea738e3e77a32878b12962ea09f72116a6693a3283ba0650a74cd314b913abf2bc4895e3faac55642a8a329eac4ea10258a545593e58b146293440962b51629dbe86bcc471a1658af34550436e627da3f2123f1922e87a4258d54a393e6bcb54a1ae8794b315045da8e87c85191a243e1254a333d22e87a1690d1431cee3495e8fc351a47d7f3954749d211caa3c2cd71f668c350f4666a35))) (k 6 10 0x47c52c8549545091575455f98a134524257a3e5263287cd471a265767651d5e8fc3444d1798a6b550c2b06a54d545a39197287dc350345eaa45daf2d))))))))))))
private theorem closedC3 : ClosedState 0 238 (0x80000011004000000000000000000000000000, 0x10146109c6509420400000000000000000000000) :=
  (br 86 closedC3_1 closedC3_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4 : ClosedState 0 238 (0x3004000000000000000000000000000, 0x104101d4519400410410400000000000000000) :=
(br 154
(br 52
(br 64
(br 97 (k 8 22 0xa116a9113b706d2989b1154c5394e2314e5121434e250955a9108e5ceaea608879f6cb4ee4a9d0c52ece39298239098d359d5d5254e934a68ba1430f40e4a609033ee62accf46113a60b3b15055394e206aea1c6de1c6b653976a39829290d21b5962838a4a9d268c28ae244e982791969da1a8aa5a32e8213a715d525334a1176428905d93e32a44892d58a1430f35cfb41e7a2963cb0491284b51833d8ad2414e4d4893d2ec2ed3e48b14894556a45d591f531244659ca2a9c42373d4ce069dc952d4e9a319) (br 91 (k 7 12 0x9db04659259da7495344a114998d3c5a5824a9a3451826895942d96275a63453654c9c1e4bf25d2a1c5751969dc953a699495653d60952eb2425a92a5348fa2ea0a772524b0db48f24dcfb43521134d14f6b213e5592ac51844d4f692cd093185474f6428c98a47d3313489868952929d943078a8d346df6d7) (br 73 (k 7 13 0x4945d0d17ba1e274c53453d5f94e284a910e47ace769b11345022d0eab1fe0e479664f94e314c187bac21d3d29c95629660a69d5f88b60b5c38aea929825a58a2749a30a7a3c91221e7db14614f692cd) (k 8 17 0x1c659982f729cbf1825996a689a647cfb2430765c9c910c18391e59d255f92eeb04ac7d572858a11307435965997ed713a7da1a928714964218238a748f1c892a7491268c29e84ab1692cd055929523882a877698fecc964291c4a92d58243c8ba32869c685a1e53525125233111f8690d92a462763283a2e7db5c5990b35cf74952345d0f988b396c9c86a4a496d2cd62892914e52d42c8525ab047113634cb393931435196b8b4a83253059ac51c94d0a183a3ea49ee53c9b49e1e7dc94879f7311e4879f6a6d6412ad1759366bc667a335273ac66c352d48492d251944824492177752e8e2c5176d30b3938a96bb062a9f))))
(br 97
(br 91 (k 5 10 0xbf21c79334c5304893444dae43b8d60e62bd064d91e9f3c90ea1) (br 37 (k 5 8 0xb9334a117685c0c48942609727717ee50f28b19660942d1) (br 1 (k 7 18 0x4d94e911f4448dab5047a7ce2458da9d1161586a1dce224ae4d107194e9f1dc59438d636a8443b04cd0af0f2208d6a12244b4cb4895e3e942c52d4cd1598ab04b94f8c12165d8bf1047d3358a9f19a13082448d6509825ca421d0c43c99a450ec5a9825c93c38982598184ba84c12e4ee06a9cafdca2b21eabaa72eca13347d224b9305a239) (k 8 18 0x929c982122791accd318cd098a12e4c11ac3a1accd2fc8735c76188448fe632289e2cc0c2ed42285224481c57e5d95e911f4a162835a845095e711256a2d59a11e9d5c88b977311af1560a7c488fa25d42669825c9dc578354e57ee509ed254e559760d5255099a3e9125c982d117211e53a747d14ec5304b52e49e13e458dab524460a743050b314a738d3e1d8552ca845c982d14383886a249969f17c509568f1167735c4ea9cd60e2912d4af2aca70e538a74b91224bb457e3059a15))))
(br 109 (k 7 18 0x3348f9ee9e85cb447d988b91f549224cb344b52864b0f049936b92561f191824d9962ec65976b534c44b05ef1508b95e87ae4892449515e5ca76a15d9a647c711f4a74cd3d14e89244955f99629c892ecbf232cb5a99a117314cc892d5830312a244954c596698b5668acad5a25088da731f4ccbac55730d0af2e61e47e2e2d438aea1a892b934e2afb) (br 91 (k 7 13 0x4fa1a72912b533492a1a8c99ad122a98b047914e388b63ad3b5d95e12e459c4891859a10f98a4e45a6ccd68a54668eb2fcaf12ad706e45b34e260a742c92a3b8cb454c134d5e55caf455366ba84759824f99a5793619ae51dc9f22cc14e8c14486b21d42b9) (br 73 (k 7 18 0x25ac5334d11f49d1d6b52845c95e34662669af6114e5c9a23e96a6693a50868cc4cd35ec3751ae2b1a2669ae671726292a689428f17e5ab2c13e3eafd3a2fd2a449a22ad8a5089d5c9c483a428d9f686a324850f435037589d13ab9285ae26c65a74791f4a134462ae6632521a38ccd4352dac85aafcd332ccd9d8c52ecb543ccb335d7391ae2e4a198a5ac1) (br 67 (k 8 19 0x10319a4d97293c1cf735c868ee27491458494a9193ed0d68854284ee1b60632cd32ecbf72907464fb435a239182669ae69a4e659d63343ac9b33576718fa4494e2457ed124e6b95eb52745aa844596a68b0438936b90a87ba92bb2d4d72bccd31466a249294e629a25aa84478f29d14e508f29c9128a96a68b0442d7657a2a335c66bae472112c509126ccd5d9ee3e9127194ed127434d5e6b9a2a118a6bae46b9768a95eb53044e9f) (k 8 19 0x1073dcd71d66bc5c7b9af5f09d304b557936314d13064e304b57584f5c99a255ae151223e93a5a845a558a449721ad4229f073eda26092c284ee908b91b4cd818912e4cd7290733460afda23903fb5d3149d8a6899a5a9821e4cd5c8488fa4492ac52fc5fa741d66b9c57eb50cb2d5d63e9123ad2a5085257e911f4a198a4ed1112cd1ae2d58a2757e1259ab93042a2d4c11a260972304eb35cd635caf0b9312e44b2f25e4118257cf45d9a7211124e98214e68a44c1988fa2d5361b4730fa9d30572435aebf16a305ae5786b956912bc7d284488faa4b44c198a4ef70fb5d93a4c5395095e609e41aa7260b34721ee75936d13343355ec50911f4eb5da9c3ad2515471489a64b9363e93a4499a1c4891f58abf0d75fa4e6897666ad4485ae628d63c99a3345d8e22da757eb93044e9f)))))))
(br 46
(br 64 (k 8 20 0x8a98a9eb041e99aa12d49101d1649360942142cd07d2d48b6092a4962862a4a492d6a216a5098b259ed24074c54f48a98a9e96582689154856a48864125248cd5ab14186c124c553da48a462a7a2cea46096a2d542669239929a6082496ac5092879a262cf515a4da45b956334117344c33ba7cab2a98a32c3461c5582304d14a8cd508b72aca125752525152849530732891267598628cb30aa3985abb5099a6292279045a2e9f2ac8a9c6c3608c14a9223151518a8ab5c910c58193d31596c35a847cab24d227bcf475134952d5a31911999ad645a4a7d9262cccb16acf2de4e136c5456620ca8917f15315d633cf719421cf74f8fb5592697a82c5134ceaea60971a0a5f156b92d24d22a9) (br 160 (k 6 10 0x7d5a52a1ca72c11c4910a330d9a579824a98a891a25664281a2e8d9f68590b3ee621b4af3361ab9) (k 8 17 0x41d03baa9aaac85314342cb2543572124a15a92a6099a2e52339092ad50f4357260892a1ab93dc0948a2a4ada42a8e268849ad4795c92b1919a6298221b3148498a427d921838668db5186ee40e583a1fb922f6592a1a98da5723c892ae479344a131441d72b5456920935aae42eab9629a27d17268a45318c84896a60b3672391996045ad449108f9f7b93ecc50d5c8b93c8b9254d133521448b9254c13463217260d45b5596722a286b02b09b998ae45d46d5c92b19d0944498c35195e0af4f924c1154fa6c42bc62369641bcc30a53e369e46084a304dab9172609f41657660b454222e868da72ae430e725c8bb2e53936a8411e794653e61867a7cc3134935c9562629c986bb50b452219e8b926719658598a7bc64608928b8b236c556a13e248fac1284913452b59)))
(br 40
(br 64 (k 8 16 0x3458259a7c248e292b3c6093eb709d2c8f22d4c5448b334ccb304b7548cf344c522ac12d4e6224fb27024e329b4953a2b24ea9a92a6d8aa484954d1258a8aa6d533106295635524534b34f9252518a24aa66216a92b3cd32ae4e9116a28c7740d7e47a2e09a3b965192254e1463bafcbb2cc9534c4493ad12b22e29d2a6daa2b04b54f828d3ec114671495261527724c60cb48ca1ecb5bbac5a982125124c13686a22b144d24a564e245cfb98a74608e315548b516a71494c12c85d46a38a4a9d22aa916e31b0632534d485aa2aa28c9c512d70cf4bd3a5a89d2469a4f85a9c49f44aea92982248f2cd) (br 92 (k 8 15 0x2fc3ba9cd72bc5d9c66b8ab49cd72d883a2e2242a2dafc62b5e062eccd28cc13b8cd57a7c3b95e29cab0715f983031dcd738caf4fa1c1763f20645854298e25b1dd3e1b48b0714f917034e8774d89f3347922d5ecf11f9295d3452f4961e8d8cf13e519370f4be320f699c0e2e47e2a26703524274e2669ae75c7c4dcee1a7db6c4591e274b64489a578eeb720e6b87db6c4f22c7734712394d1454fb436ca58c92cc682564d709e2c8ee68cc4eb97887a1a8abac8ca2b3b3348a9f6a6a1a38a735924aa68e3314f866a77611c49d89f8ab061693) (k 7 16 0x5dcc47d1ae4c5a21ae578af3acfa712c8c25855d15d346b235494f249e729d1a24e82dd3a712c8b72fc9c916af3cb3424cf2c5083a1f595781e4d146c83194e5d66b840cd1209af194e53a2a857a4cab124fa42d9ac12ba2accb2bc7915f258c8af49e720d52513e579764924c796299a91062a44cd24ab238871495492c982b51ca39892209221f4914e4593956a4a9a215e5ace59a89)))
(br 34
(br 64 (k 8 18 0x5a924628d4711961dd6ec10c565c9444a9262942548a912ac524854a92a2d346a2a489464e21492c91254c550d09f1b851a7ed71921ab76084c53a5047d5753162aa4594664ad718a22aa9464e21314f6329d25ac52a69a21e3da9c7f35c4c4ea05f0c8ab194c4390a4a94e9129f1263badc2a57ea5ab227a5e51aad821547d4c4d12625bb164aeb0c4ab262a2a490d5251c54222a4919650884715a925232ccad2929643910f45e6296a32929e44ed034647d92a253a2b3030c4449dc44b2c7960b0c2d69a2489dc2d0356cf738d5111753d07c8cb58212a494f5251174f91621a9f55926c154692534c1494f2cd) (br 160 (k 6 14 0xb53886a9ca4ab916461344c1098a5a9caaac1494b230886a368b9f681a42c0c9447e2ac14e5729d09333539609a2950aa4e52110336c94c15c8fa89) (br 172 (k 8 17 0x119082713444994e5790313e5b2bc92a689312681a9caf60a7215e9f2ac8f95e8f30c608b29ca4d6ab902de24922c8e2a6a7224d827d0c12488214e5b926c14e4b23144fb34f268a54b0836cc3b08e50d10852c4aca2e4cd06b81b0c42d1798b0286a5b4d2c3b122e61a9b893c8b92ae321e51968a7243581345392329ccb49cae5652c830e1e85a2e81cc441f2281cb42c9866bc643106b964ee1dd4e390b224c72b94e5829d14690a2a5a89f1ecab2dd5ea4881a16c13466213eaf3c890ce5491393053e689e5863e8354e47130572304712e5aea1) (k 8 17 0x1814c47d1829c8fa490a4712064985bc94c14e49c884c899a9c984294e8a3134629249d3eae40a3818845b1344fabc989d6935c9a22e59a29caf6289f24d82084cd4a9e42a98a618a343d690af28c43314357221ab99ca843692a50a4a2a82a8db250db0d45572891824e9490d41dcafc49245a8c2249c49da9e27633610b6368e524d46121dcc0cb2ad290c7c81a3e5b276934e89d2ed432505b1dc9d24e3250b05720922aae41428cc959113bb0b23215ca729d314fa1422169ed358959440d0f43772b2c953a6089ab91e549988a68e260ae5491e59a39))))
(br 28
(br 64 (br 97 (k 7 11 0x713044ed9a3ec9419693b347d929839913a628b5484d1249454f4e22069da45959288bcc455515831912d4ea2a629422d4c5464e2465154b5823149359196818ee5089260a4a7905d96a668f2c5455512485d8f2c55464b49) (k 8 18 0x17e9b3ac50b5ccd24e75949669af5316d514d7448d754a93410cb938b52fdae758c15259b2f0d3344c1938a948862952352d4491c496b05d63044d2859b0b0ba8cb8c8f2354953aa48dcc658a54854a32c522445e0665a76c1344a14d862942609524db2c60b4e4e0714957e439463ca7549224274a75f89d65aa4216a88f331dc86296b0481982b5758a6a4a38b14928e2bf2cccb2b25667ac16b860a7491314a12d42d50d1b58aa8d2462942249461692a9dd2d6658289166609e59a9f0cd286b2a496a549128c82abac2ab5ccd6083ebaccd4c48ccee4a224a138a4c6894224aa96296622aa913a910aed352548b148ca92d118aa1988a93468a5a8a92844daccb59388946462924548b28cc94629c5ae00d124fb2fcaa3a98a5aa245a8eb491e59acf)) (br 109 (k 8 17 0x15ebb2fcb5060d65726b8b91e43ca74a13066275a4c46662525394669e938d749d3133438ae6a62e4a1ac9312334f49c6ba4e9899a5cd4f7e46cf74650f3ed15c48fb2068ca1a8a9f72f142609a27d8fba9d6486a2a7d9153ec4e4662f9b1f6454fb97e2556335315649db28cc8710f40dd666919335494e69e24aa6ee5495a479464c1988891353955479938869f6b917e60b5ccd23e8abac3450d3ed155c8f28ccc460c9f1229c5daaa2c9a250ad4b0892a68e2b92fcc1ac9ec8fab6999c69e8a49f4d129e62103206b4c7d3b5953a51ae45ca72b592949969ee2d47d22479344c13de322448935ccd2d4a10718fa66b92be1a7d838892b53062a9f) (br 79 (br 92 (k 8 17 0x244af11ca75846892439712710ee4995f4d1a2c12628a9f686d0441e32ad9826b91529a38c2d0d3b92735c5d9d69394677b988ca7a868ef751c5253063e335313ad3b35d1f1aec11c52549890d84618fa5a9c44646b7513a4857651c94c18184f21ca3334c157ee483a4e679ae1c5251aec18f88f8d6bb28cc13b8a8a33252a28ca0e41d3790d842756a729c4c181871305250c19b8ce8bcc4a70e2cf38cd749821d6a3eb3cc53055f9d115434fb8f8a3334c12748cab2b516a6196e0619c6d3049d334a33b91741ceb29cd738d264355f650bac0c338aaa89ca5b146772ea2a9cbc52bc92124cd394af15442ce83b95e1ac56c2a68b528c915064b490b6399c672976608671cce5304af38cd74387149642a1) (k 8 18 0xa3628932bc5d559b093b4c69a574291aa4ac58ca4429eaca4ec5488afdece49cb342631919eb2ce522d1186939274899a495390eb35ce35911e1aec345ce3318c8c34942d99661956dccc53968a743e82fcbb2bca361d6569988c34e5a266a92629644994e938cb618bf08f32c5bacb0d254e53a5799a791ae146eb35cc35a4b24656a668929c8f2c1071ac95998892986bb196a68f6af15ec13c88f8f786a43592a2d09f672a109d9ae93b14eb121c4b72a4b4522314d13e9495a539535213059a89)) (br 73 (k 6 12 0x17e539dc591f6d11b481982388c16695e284d149471306626b9d72f0fb494d1989ae758539dd0d394d13dd9458575494c15ca92304eb9c913411315c9d6668b9389830b) (br 103 (k 7 17 0xa12245094e284892b2b52728ca74cd0d65d99a57ae4c649c48abcd71dd312e43a19a49d591998c5396b891724ed050b13889334622845f96a5c9aea719a771d8c5224792e49e284b9224b30319a5a840d3b251249b5c9b448853a44f24496a42d4266b94a49128f8c3524895d8bb5096a0ee9d26d72d1) (k 8 21 0x14244a4277182284ef030bb97a822ecf685b943b8b665942d1048ae4891e49d4e4c10b93054e3f91229caf628bf306161ac7f2bccd5d98c284c13c946224912e57e6684c13a6348a625c87444982668c428c6b539072acde13aa75f9ae3b18a6693a3c9825c93c3e9823f912598185793653a44518d686a8451ae4cd304ee43caf0c581a2abf72846497435075398244b2ca48ee4ba85a2c30a13ba42284449b43b13c509660627e5dcbd411765f9ec66c2dca32c77285a2206969966d4345928466942609dc3bb458687))))))
(br 64
(br 84 (k 7 14 0xc5454a99f63ee173b06d1958a17f3b8aa7c7da769317eab0cb2d59e2ccb532d565bc9c2d5122dcab24d3a8a98aeb141125368fa32a7cab24d8a4bc45d7e5b9c44fa5f4d304599315bc945585b4f926c54e85f96a629c575124c1448c133abaa82608852f5c62ad71562496a097b3cd633dee5f85a7d1b44c69a651348724d8a91) (br 140 (k 8 18 0x22a9f32cab05f996558d53b4d314629564907149a1622d9613ec5274ab81867d3c60ccd250c12753387b46769b216978c12442ce1645e668fa744ead46093a5a8e2a6a4a1830f1c63e97a0f3d05560a4a894553e17f0b1a2699825aa7d532431725a8aaaf2f5584e9825ac2c8795c9f5bbac5596e47ccb13f035a871534934956b16e4d4e81ba7d2f1154ccbf3dca34fdac632dd82d711598ab2a28aa40cfa28c63136bb1e46096d2524a4d29a60cb43887106a9a60a4acb4e93d25a9d688750cb1a91743e4a9d455222eccb0269e54d1f49292a9c32acc1aa4a9d2258a19e18d3a5d98b0327a4493a55b2d6ac3) (br 60 (k 7 17 0x14e4d8eac50c353976629ca9d34462a8424e3fa7cb709ec3d1798a2a96b0d3aa484eb0cb7628b74a927262bab429ea925262a2695b5d44d52712628da2ab0d423519a33c66a858a3152a490ee2a3314f5154f8eb21ccd4987732d86c118b25) (br 172 (k 8 22 0xbb489425a86a36b1435cc38ab054d0c12d58a751353d1a96044d285314e89d285a26282544d2861ac54853154515248c545416e1099e2ba5ecd1f4c335d3a9e82a2753d4aa2a18650b358a274c54553d5a9c7620b7759226b8a1618c338a7424731435073953b510d75161aa8ad4868fa489ca5ab173a12785ab635e1a33ac2adb072b67bcc6426465a9d10f41d0d3953a5ad44154e54e8ea4d21ac52173da6893c2c19b1f3dd3e499870f216918c33961f515253d1ae61c541de4e8ba063e83453f0745cb6c2d9a8acb58259) (br 44 (k 7 19 0x53450a9b0d454155869d9d62d4c52dd9b2518158caaa298640cc366b042d5826692a328656289a3a923336a2186c18a8a2b04cd244a19682a8ca4ab04913366212d3a8aa86a2a4aa7ac1314a11086b986c12444d2846a0aa3ea628a89f18cb76b986c12873a4b5314f69a1039e926b516a1a89a3aa84c592d2471) (k 8 20 0x12a9d2845a98a24c35754548aadaaa8cd5d56d30296d561ac15348199a938674aa9d315d69dc9422aa69ca9d388cb40c935aaea4eccd3ae4a24943210551b465674614b5156090318a50b343d8ca95ceceb92dc4254c50b6b03c95aaaa1e8da27d9a4a8ca62c353d18715608b5334308eac5928952d427ca166a8a4884f98691284858424889b451b6622465a19a3a96a9f2ad82334b5a684fb3443d3e55bdd2f92b142a96a5098b5118a5a89b2acc360c5441d0f3ae4b3d24d2421e81b3466d3c5b99a62c9ceb92ada335215b4e260e641830d5352562a7a8a849d953369ab5254a11257514255475388c51d6ea5b4c32c6b698acd51461d5582a6c345a8b1e058675a7616a62d8d274ed9b254551369))))))
(br 160 (k 8 16 0xb51846196a3e931454c32d582628c14a8c333a98aaac13146a24931735852d6ea3149530672304c3689644f515488b22d58262d249c98222c7724a98a2e8a989869f69f21a49d3ecf2de3e0ee912d6924849cc3433ab2ce575584c1ac9af0724aacbed2610e90c1c3353e45c355e24a9d13ab52bc8b917928cd869754e642334a3486469f12c41d766794ec304e25aac21761625753052598a4e06b90c09d70d2c755527122e73a344b5ba90d4b6c211f40d2d7469e4b6c70d486720b66d0947ddd48b9ee86ad4869eed120e8d9f686b164a4558289) (br 172 (br 36 (k 7 16 0x51aecab0679ae919da068f8795786263e3bac315a4903465a913b8ab038953539ae84f94e7721667c0c438cd4f9465b9569cc7c523031f0ef3b1470316c679c6af135493eae430ccb146bb3dc4fa9caf172cf488e25b8b22ecaf2dcf2c5096ce4ab6296e8c8cd2c8f29514e578fa29d3322cdb1f52ac108f47d613153d27a718caa247d179c89723d192c9034cd0f216679870d5c8f7608cb47e2ab5) (br 60 (k 8 17 0x4f916af30c6197e9111757a54cd1865092ac50821489f30cb72aae45c85cc2c7b4bf2a334b92fd3e2e4953348ba85b618a5c9430b13b5312b655b8caa74c523281ae44fa85862dc5c96f1f134cb0c35d96ea1689a9655812ca4565e43d1746503619651361731ae85f9ec17233a98d14ce5ecf2c24e9422857257a7cb72328b9f68796ec3ce8a722cfb19a5c97e9f19a659765fb6c4e942b718a5c89f50b0c436eaa489a2dd962dcc350b445cd7712352764999627d5e5b85ba7ce5618cb2dda213ec32dc6193e9eabd422759a0d4a1629815244d2848babdcd574d15cd348ba3e7ba063ed173461a41c5cc7cfb173a190ce434586579150aa3961630e07953457212caf3352ac1) (br 140 (k 8 15 0x619f4550fa6b9363ba7461b441a29d0aa0e8ca2084ab53882bce2b510852b90fa43a5445572da92a629751751dc5220a749531455b446a274c556cf74f69a1964d99e6ba74a32acc3186b509d5950d42f3ab0a9ab938a446756113f151ef3d38aeaa68ab2bd5d06bc0c932bccb4f8a34588b3b9c53a1c5754a89686b6116b4d6286461857c7c6b30cd73156a3e92a082b51f4215cb045798630cd75a8c33e8d730c61ad47d6098a2623eb04c54a8932d4c31f5a259) (k 8 16 0x15e9128450a2a42d17126579421496a6dc548ac8442021cac54b520d8485a62868a11a90d20d345d96a2d50d5c98a16eaf21cc308b4e8dab9334c52546a0c661a74b528430c8f4e972356896445d5e22d860fb0d4556a6885595e6d9865ba759a2bc8730cb55089d03e8b4214e91650ec52a6287da179d13a5ad84819868b9f685cc447d6a66b8aa6c342d49ac08b5b0c55722bcc322ab513a7d0b730d3acd15e6190ea119a96b1466862950c8d71f4c321cd1256cd314a125452712ba3e94249cc309f8fa7a71aca979870f3dc2e4cd8f87d2564e95c2c879ef172c87d28427cdb5c8b5579ae619662a13322ca75553e97c1d0b52457a9285c565ac1099ae60e2aa87ae63e4cd177d8689869d3149528440c68cbe3eadaa2b9868c12865b39)))) (br 196 (br 16 (k 8 21 0x66a5b4930d8a68a44b522ac11426689895e759865b92a66b1461d4515a49e448da440cfb43e72c091f38ed2a4862ab6a3987032071728e8fc3c45a069589d68c2e621437553443d3a50da45d555a799a47e7675ce549869650925ada55d09260d2498a4f618aae4297310653e6790b14f4761865461b5a9e92986d0dd481a1687e942534ad095487d7461c557238845ce52e52230c9230b15a11c4fa2e4c31f5a22ba79608729b68aa4449184d1304578c581926b95a8c13452b19) (k 8 15 0xc530455334954544856a4a98a0d16195649a4448b2a5592982890688f32548523390c5694d130581545152d6921a26296a912567249067c0ce53460e8fa368b87b0cd2f30e1e7d89d9359d0bf334f653d3b2ba1661d44a8acb49868e54341ad25618a87da1b253044d124d105b1346a291c43689a3ba8662b9044892c13442a98268a7479257021865bbacd70cf818ee43d5f4f16e5799e499b73b5c8af24c951c66319)) (k 7 14 0x8da1fb9107baaaaa6c844f585ba94fb0c54a7a439133aa6e050d10f456c292a9a86cc4c112a6094218692a42913c866a449241c93942b2c9447ceb58eeaaac3573391034e493a77253030d45573690fa389a228c9327d4d19e1553e61926b516a712ea8aa9a39515b292530702795c92b19))))))))))
(br 84 (br 152 (k 7 17 0x2ea5bd14e5495591157d0329057517579a28bb33e4a22685496aa26c9172955397424d075922650d4488fa5524c5f9b4852b45fc4f2a1268fa264f96ec135cd30d78ba4a3eafcba44ceb228b736c9347efb1511b3ed0b29a42c4eaa1b53355cad8a9690cf819f68adf54d9289b72a740fef74d9d622dae49d2548d1f35c7b8f76b90e48c34659c70b10a65c4d3e29d260e30b4359ec5) (br 150 (k 5 11 0xcf24cdb0b7609666794d629972722a62a440ee3492325215455f94521491658856094d24d8b13) (br 138 (k 8 17 0xaa8eb19e9127e93a0f451f6f21f491517725e545b4883a1aa7de555ac848a4cb714cec26648de47d515699df0449cbac4afa44cb3b62e0c35b912fc4d6c93d3f2a243451f45244c29b491350d4f3630dacd5c514556b82ed14558991736dd608a868bb59348be8bb593e8d73ac7d14922e0c7c514b4f05c96e50d555599d87062683a1aa7e5456d66ae2fa2e9133ac56e16b2718f9044989320f3b47c2eee569a291f3ea24332bad64ba3e85661a839f6d753d2720e5dbaf2a5647d3ac8b49) (k 8 18 0xf72fd968f85bcfd7154d2b9da930746c559665a97616ad72459f033ec4acdb65a760bb3f31a2eb6c1767e759ef176b63f1307b38d9e4986932a410b431482a4aa244b2ab68fb7d24697a3e92eb442d64041d4af2acada8515545628c544975ae10a92b144d2ad2252d5923e95afca37584493b9510a24d8a0fac1494c5449744bef244d36270d1565f9a667976d084289119f4592aeb791054d1c869d14650a75f99e551ae92a26b54486a47d22a9a2fccf2a8d32521a555253890dbca153b21)))) (br 68 (br 138 (k 6 11 0xad2d4c566456d242fe4a6185b1fc6ba4e61ccd8255d3345c951822cc358a5516a928dab0abaa9395115821aec15a4952e9a46096a629f447d2724e95625821758a56ad345) (k 8 23 0x615553155132b453020c18db34691f581ab923b185ad54756f67e81aa2182689d645a2e246694ea28bf29cb74a96a4918aa8a8b4d0606aa55194956098a5d02568ae4b639512a455f58226cab6d59511465314952eea4ab9853ac60ad43accd2e88b458fa076911fc085b94616b352a328ea5a96d1838d6258aa6d2466866a7cc32dd76186bb5591330c69514cd5a8a8a4f1f32d035e4cd4e94940d453355b2522683cf41554b91e4a946715a865a074d5553a2d6ea276bcb12b749c7d186553023ea8ab53364a248ba5259924acd24a4ae24c294dba99a35c4544eab6d03122a4a5ad155b212eaa68ba3a88a304608e2cd4a8a29147556a4a114954e9ad1d48baa695d358a254c5cc866a5525316932d)) (br 52 (k 8 24 0x51422e7298a714e9225aaeb156156d18224c342773b213443884892a72893b198b3a2aa819cb314b582ba9a35913a8a896a758a08fe162ab696d5a4e56766359345821696089331706ea2d13d3172a434e55b53d515596096942ea48a982ba9213145ac5490da57513daca2ac1cae644e9a3251215a825ba9aca629d344b54286a2d5313449219b0d514554e5989854c62a68d65821d666b8298a764a4516a4b58245c16495306d30d2d52562869cc4b31cac12549115938ad62a304c5268cd2d4c25d18a3084e904cd92a7a688e53358d136434d12531461ca842923950e563662aab04b58a8acb04952d4608eb98b8292a74d12282d53b213469b8916a4b4fb05d13ecd6090aa69956352d92c342d7314369a2ec2d8a21622b147210d62b049a41d0b19b219e81692a2e88ac513b4d9ae61b062b49) (k 8 18 0xcd2eaad3055525a4b4eaaea5456c8405b9d59b892152b0d10751ce3569a3252d4669825aa4b3d01d2e8ea41d5a4284db04854a92242c855ac5414eda9d58abaa8ab6a7a2ba6889d569d4954f45eca31353d93a7e99d54e5988e524e91a66498b3244d73ad178fe14939875522e6d9ca4a92256cc62a2daba87d40cc3aa9ca96a74aac56420d73a98a2aad4954c42d51430f0aaaafa22a146b90a8a885628389d53bb11245d8688aad4912548ab04428852462a92a5ac5a488524a86a2ab5254454aa75ada96b04ad22a92cc447e7e305752b5b68b8c1214c3244eb2d4ada49ca304952747d244ad44e5a4549d2b6422a6a4c54e5988851245d86d66f20b52b575c2a63155144294562a2a9893a314352542d5f5955173a248bb0d24a86a2a4556d6292a56a6260d26d259)))))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,true),(101,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,true),(132,true),(101,false)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,true),(146,false),(156,false),(141,false),(101,false),(121,false),(131,false),(151,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,false),(116,false),(94,false),(142,false),(148,false),(118,false),(124,false),(112,false),(121,true),(88,false),(82,false),(76,false),(70,false)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4.result

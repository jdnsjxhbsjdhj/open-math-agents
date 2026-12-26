import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel `rejectFast` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1`.
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation and compaction
certificates by Michael Siebert, @para1lel, @bigdegenenergy, @jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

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
private theorem closedC1 : ClosedState 0 238 (0x10005004080000000000000000000000000, 0xc0018400000000000000000000000000) :=
(br 139
(br 125 (k 8 18 0x1374a52355d2b41d2f0bb35d1e17aaf3d8af4c8aad052553497a476538d4727e90ca4e22bcbb156c71c8bb31cab1769b2392922aa3a52712a87131c5d98f4b2aa2451e42cfd0f3193f2746d98eaf15ec327ed728294ef431d8658a5fb31aea3e7c9fa8f4f3fd0c9188acdcb7ced574ad234d9215054d3892148cfe50e536d16966a5e2cb5531cbb58d2b1772918eaed1e9656c1eeb6dcae47938c4fd3e6bca642312a4d954787cd4ab857a0ec64598e20e96a394b564a0c84cd25258c9b31a8691a2ab15d96f4552f6b831927374853b099b2a43354be1eb7) (br 113 (k 8 21 0xbd13ba3aaa95acc394855597a8f2dc9a8e22e5362e56e29441922a39292448972a564cac4cd1b69dafcb993aba264b92fcc38aa12972120b3b1a445eb964e7312b9392ba1a467f0db3945864347a18b12cc245625e9547126ec651e462c4bd2ce568b127489194f8485625f97b4347d19729434652795845d0d1924327a3ccc27d722e4855089b4654e598b2a84952f56e52b1c97892aae99a5e9b1fc5ee8ea6c9c116b3a4a9b1928e99a57353d89d2849f1625fd9489136991f8a72cca126a9924845accbf2f445a64a622c25d625e97222d66509ecba2875b5acce25f43312bba5f274294326b47534e30f) (br 109 (br 61 (k 7 14 0xbdaae2bc83a585fb94d793d0c7324c505355da4e6bacd7326e11ecbb1b4b5755725f212537915e45c56876309720ec6c9b0e58c7326d4f1fc53966afa5897ab8b312e8393a135b04dabcc7a5a1293cac4dd1f728979597733) (k 8 19 0xadc85154651f55525292b7c9d2b286a4ca4a5cdc2dd424a5195256a5c82d4cd28687294951924e276534927f374ccd21de8ca4e6913a1a56a5cadc4212e6395f4313334d5c53132672668f16a63845729ae5dadc676517213a3f8cebb2fcb529cb3166851669934ddc50d373891e23f4318d731ae5dcccb3bb8b92d4af2ac810be395366ba3eca570e2286b52e4d2334b95350a2249d08439334b95b853926b52e48a274892549123ccd408e51335ab5d2b0715a99a5c9a532177155e57b411273bd35b18b19ae57cfc57d2cb19ca6bc9e8616e5596a53b1c97b9a672f24e1228b2bd368c8977784fd164b98ca1a96999fc3f92e6ba6c5d92eef4651e0a63987f91b944ba0c50d5ed7043a1a46398951cd06bb2cd6eb1)) (k 8 19 0x286a3c9d3355c8d3b26691cac17e66d0ce29aa322c49327ec6a124dd3f90af72350d6e424f6bb16a294b52c576c303e49e2a9a8a1a4e9a95961c8b606327b28685998a1a6d6312f1ad3735c9aa6e97af290a2a9ba1dec4bd372fcb3292a6ccd15a1d2c4da6a8cceca6ade5b62b2b6196e16eb127c4d8e2c39193348c485874314d9992b9a9ec91add770f09ba5a86b1aae8485ba869aaee762c6aea8e3966a67d36bb99847aec5d941a5a12b72af43918c72bc5daae6395e7118e4e9ae334b15da6c99aae6395f3561c1c2c6abadf3b4257613b26d06bb50c73a5a4e425660792949d5d9cb4b58ca5caca1d5c51e9639ced8624e7f296b1acc9b24c95b0e46ef))))
(br 125
(br 159
(br 101 (k 5 13 0x4397650d16b125cb330ca72bc7126416297d0d5142db690ad448cbb859169a8e2bd) (br 66 (k 6 12 0x1865ca6c5a97238d445995ea08af4f98697b4c24d6a57a5e31d87430835a98636d721816165628a04c32448323f0f555670b) (br 76 (k 6 11 0x5ecd4a1a6649d7cb30bd4b8b52949d29ccd4098659c2c4d55e9b1294557a27d5e1247f618db21d66d3) (br 51 (k 5 8 0x2f4af30ea2712ca9c8b928512b4a53351861c65f4314a639865e89f5544baed1f0b) (br 46 (k 6 11 0x4aa6a61a84811c140a424892ab5224a52caa8ae4948f25caf45992a50d0b4d522244723290b50d3526d7a2cc48a52b12d62a27cb3295a68f) (br 41 (k 6 14 0xc7184bb3aa84893349d25434ad4a51514a48957d435aa042ed6351e523c972bd0c7418bd2c4ea34d3e51d1f42d762edae8f) (k 8 20 0xbd254b28665e8c7858d261d0c254775789f619725ecbc918d342d433497d4d45c94e752953a254698f9432437161c7f4bc9535eae48cc32cc438d63ca5ed318c5dd7c7f0913493a9b2ab43136d74d76217ad357d0b546ea1a71f48d2f9ca3c204a5ac89d2f4a24852fb7897abcc3294812f68634c859a634c77850c351d3a4a94a5e944afaa269dbcafa166994b591625297a42d23abd0d1e2b1215647d2f6ae204bd979594a539a1828ab23ea6c4e8a24094a5e8fad31a659d44554d2b88fe97c2c639b65ed0d35478d426628e147d24e6a4d92330d2fa195527cbb85850af4a569834ae4a125481172bd17ab52eaa5388fc4a8d25096a2554a4097a31cbd254b30913492b634bc9ad1d390952ed62459865ab5d1e49)))))))
(br 154 (k 8 18 0xc4a24191e6ba9d334bd2642bd0f4aa7a43d256691f41d3343e4247db64ce5e2cb395a452a2499a6529d899c83a6697abaab92b4752f87847555ada24b94cd3d4a6424acc736e734309f36d124bd2ba489f2ce724e53215f4b4e533949f499a1e9ca5e294b14a6422523ca92b12e42d13439204a8af49909a5c9320d132a5d285c9d49125481264bd368b95a53923cb72659b85097af72169969a8861cdd5f41d2fa584f9b6b92f4bb2ce661e489166b92661e93) (br 144 (k 8 18 0x2eeb39ae83a1e8b26e9597683a1f6321e5da749987920e8b116639b6af21e9da19fc27a94ad4cd112b916abd102a52fa618723a90252a76867105e9c66e50ce35e53d286bca7a5387933978289025297a71838795d48b2e87927425c7f9ba2c5db5d2f4789318e3c93a57d0cf69b27626e87d8cc6978af93abb08b274af5dcdc6d902d753d572b2afc3d3b4be8625cbb2bd2617aaf31dc61639ba9e5eaed574be4659adcaaa7aa585ba4c8aa4a8ed0d85173599b9775049990337aface564a0ab31fab8b7252bd27c8197850b1c50af4bba823da2e0ed3) (k 8 15 0x10f27aa09515554197a2a1e4b95a66691899a1e97c2c9b34cb7a4af44f6520cd348fe5592a85252544ab4ccd38fa4a710ea928632ce3ab7b385056e4f54169a171f496bac7133858bd6993d14a5a9a4639fcab35c9f4bc598aa578fe4d93a95428ab94ba3a5eaf9fc5792e63a6c59ac645937998cd63c2cf61165ed0c970979994d2561f0b12f5e91659b4d320f243a7c5593e5909fae9dc2c862c709fd698eae9b427576669322755e4752952939174995aa5427d6a334992949d34d8681043b3b59299292652a43e5ebd38cac9d95e9994357c6342e56918d312b9cb1c6998e40d8c475a75725255e575123a94a5640d2c5a9625ccce6e16ebda8691abc4b94e5b97ad323b33978af1fc8b15f5a96253ccdae17a5bb4d571a6c7171624bd575a65babc69cce3edb))))
(br 119
(br 145 (k 8 15 0x5e93b39293150e5909394ad6a488c3a9d672dc95a730751d2c9ca42116a38de96242a5a8c792782dec6a3b796c30cb79c9495062a1876729cb751d071634e6ce5b8b183a8e964e5150b1256c3519b6859c74bb799c246cea7b6e83843b94914e52113a5ac54456c63cded46731079ca56a39fc265625053911f494890a4a5394e890a2c55274a5a42b336d6a2c68eac4a12ad39272a0af49cad49d51c9c2d49326c9d619b6598224b14863a9c94741a56b51b638a45162d6a1acc9b93cfc28d424c96649d212429fb0ca72ad4a2565063b7b23a9114a2ec85722ba93a7c4ca929c973410a19ca969fb0d7ad3) (br 149 (br 61 (k 6 12 0x71a8d731fd432acc32e43e9161fd868492530eaebb1765c833a8d86a18fe45d2c51a86719361f5565cc9c4d956c7) (k 8 17 0xbb18e23b3637b0d5752c5c94ed349c13ad3529424589b1b63ca8491224a7a82950794a642ac92aa55d88924495638c32aac2c2572176a1244932549b0fa48a4e9f5e85d9568312f55a166dd0c4e93ec35a9c42934127c9125576538426a244a2a5d2da27a958612741a734f2164fc246f29284d044db0c50a72a75e89e9068ca04a52546128452a3e3092a9ca256a142c329c912acbb1d53a12f6f5751516a2d732309c68ad5c3c8475a55744d8c9ba0f4b2924e8f28cc9d62a30b142d464f9164d9267194a25d4e126b555853b6c9b24c51b8d7a38d3f24d724bc9f475412128ea82b9494a72ada655c43a5e9eb4c2ae728a867a5a8d8699040a85464e884a8d4b12e459873f147275a8a1244952d58e2de339ac4e964a6a851f12f432aa8fa4d7285)) (br 133 (k 8 17 0x109338a2accf49ed0ca8a7f3b27f410596a36355546639555247f5069630e7f2f2965455552e5e9fcdc5c9492e4c74fe5f3514b425464b82249529d4628d6228d3a42d2c5e94e45a124ab1d3f728458de9fd3c51b0d095d93f2927631e5e4d48f91f5965e9dada9ab949aaee96aea7f190c7a1a7e4f9432aaa1d2d3f31e5e4fcc79e8db2972f9bc545d4c721d3d2fe761078368d932bf6326e5fb0c2456a4f69e61d0e7e1733f4de2b1d) (br 131 (k 6 16 0x4595624a9093a458f6bf2acb92f69652ec62f4c34a6b6d3034d87211212c4a34f58729a1aec95176a5a4f3b) (br 147 (k 8 16 0x12517e8b2ad5b1a65994f5051d28339079518864595659b5e8613a9fd0ef66370617ad360cb30bde1cd3546ab4327cad966d7b58674bc5a899274ce459a65597a5c96743b1b6c22cb5aa955485414d52251c4cafca12acc728eb92f5a74b2865989f17e9fa6a9950509495a73b0d3a194716259d8d562fcab3d85c9665ed8d836d9360e5a0947a7d0d09bd8bdd0ee617a63b94a0a5e912135526abdd1e961465ed337928f4f306a3c26b612e63d052542676e3) (k 8 15 0x2b8f62ecbdc5d2cc1e7c5f58d5b5dc90ac65667284a7ea594b49541485a73b0e64994318c8324cb35d83da8258d2d461dd3729da6db18e6986915d412c69631e76e32969f95b2ac5393639543619562e58e28c9b2757e2e4a50ec9b5ed2da614abd31cab212b9072d453d63b0e762b649a5c4bd0d4b2c64e491a583cd8e86a317253946558b95eb4db626e5b9565897f4b50c35a9653a6e2956e55d8c26c9f5e93a52a829294e5588aa65215cb4ca59867f0a56194e92b1dc72f))))))
(br 131
(br 99 (k 7 13 0x12526d294d4b9ac62947f2ac9ba18ab26d472b0879575d26a318ff735dccc398b5a184fa2cab2ee6651c2c95a761a52f2ae862e4a59a85088f2b20d33116a8907432ad361765194a5595f434d4c64ad334bd1585b0c348ea428af2e8754cd0b1124d94f2b2123cb954a1a4a548897851a5f2b61a16a126caf13647a94458de915e8914e4508b28fcad72d3) (br 114 (k 8 15 0x4bd41146b124eb51395364eaf96e0e343142b7518b7498b12ad372327258a4aa09359992148e8626a7126cb79d89a9eca193669136b110938d0656bb0a1a5a86045958762789131cbc7b5055e09b3ca42a13357629543334915f88fa8695ddd8922b2f5057ad30794e89d408bd48881449324a899c9d512dd6acb149a0a5e8f9414ad494d4accbe665e44ccd3b3af2aad264e5e4795644ad55589765b97b498a82ef12bca242cd26a30b) (br 144 (k 7 14 0x49c27b414bc9f51c8c91a6b330a5d0d162828b27e465aa4a4d44fd756351e66bb2ce164d7919279585ad9cd799b2c5da662bcccac6879465785d2f4e22aa2c43d169b21e118e24da06862ec9ec3caf32e6ac309d6196e2743499ab72fc52ae433114559465b97e7b17252d045d89e418a528cab334b93389d20f0ec3458a129cb71269d204ee0a3999ed894bc50d2b48d425794a28d02c35057ad3) (br 94 (k 7 18 0x85c8c85a8733454579a72f286618a330ca5a732f505a665a1693cac4bc509732b9ca2aaaa9a94dc427d4191a76a5a1642e668a90b8f8d330d0b16acb95d9c0c342ef230a528aa8c952bca73e94a0d35565f790945194a5a934754545acf5220f245c2cc32464d96ed34090b1465a91657c9c9b58973491865d9274a54b4bd3d6995f35) (k 8 19 0x32d0b0cd1ac3aa8c87ae96215e58d9c9cb353d52e6a1ac7d35e9221699a82bb29c34932b511294932b1162af4a85aaed0b32c48cfe65a4e49e1669a2c8a27685d7485dc430d9a9ea97352866bd244cd415d9965396257a549e2ec992bcb10a12757651996579721fd628b2c94129c17cd726d7733049a8433a74a55d94630d565395e5c8a719ca348d622c4d765a2cc60fabb264a72d42757651996539275a9728b368a096abb43caf0c39aa1669a2cee24e85ad4287492252945ac4d30ab999a687b0d032b0bb51cd799a1e9393365a16156659763fd445c95661a6c47e1e59d3d99cd45d8ce3faae59e670b15665c9e562ed0b1865652faacae929f)))))
(br 133
(br 154 (k 8 16 0xa5cdcada9aa5c9d3f162559965ba524a5993ca3258e925ca9c9fa9617b0f29b2725f4bb5a64394c7a5a5eb193752d43ab8b95a48914e5fa8c95a3297a644e962cb878bf50cb323ccb9fb0c8e9ca474a32932b5564e2925caf727b19762c727ab99f2f6abca5b9665492de5fae6a224f9922461a86b1ca430ee2a6c667f4f0b74e8da49d6955d4b4c96f2fd435ca934114f4b9775388ed3ece638a8cad1dab9199f94353ce558e5e1cb492932b93ccc29c993348790fa5a744a9845da1eb0a56b1596320fb912c5714491910f8cd2d51c49434ad551439fc7ed35d) (br 99 (k 7 17 0x1291a45d956539d44f8ea8512b5d9665590230ee25d0c329cb7214419792f284ba214f2438a1a6ce347c8f2cd46a50a752a44a0a6653942950ee58ca1157438f8bb30d1e5389128566b50b23088f184b5488e23b899ca509509194253653af41e52a5c494a046950922cd1363a94e529222673725f432cca1c7d1e1642e9b4bd38985565433d96eb9) (br 149 (k 8 15 0x59c3cd357d4f47d2f1551c6a127a5ae87971de1e08f5550e7e50d3365ccbb2ce3a790f5444b8fa5c25d239f946167495353d879a6a8a1c2f72311c5b57c979f8bd196b50b99ea86c32ab6b27b09879a627b0f53e67670accf459d261e25c8b9f95628d0f9993f19d2f28da6a70975ad6a34d4e2ceaa9423b97b950feb5acd8629a9e94dccc3cd32aaa4cfeba21f3d0bd9ecbd490fe4bcfe12276a353543524a49fd3f0cda1a9aa4a7ebba78b350d67166a1acf4f99d5c61b26b99b64d8e3519762e4bb6983599653b0c5ddcce38784593a65b0cd39f8acaa29ea8667371c65996d5d6beb185ec24792e6a2625095a6aa2069a28ca6acca0d569327) (br 114 (k 8 17 0x1651d5329d254a513a4a99681025206cab513f97ab2a1a762b2b2cbe6e9992f4cd374ec528455aa26324fe4f5145459e5e8ad541a54a369123c81cd02288d2b54a8a72acb32ae3dad5324dd5b53d1f2cd434e8b71e4bb2cd9a564a5ab3372972f50eaa1c5692748517a992542cb52c8ac62b292868c94329e65a87332666196b37acc748e93f93a765a52916794e15599bac24deb64dd3b5a5294ce86aad34b0b5245533b4aaa49d5550d154cef2c4899ac4bcada99352aa9a6b22b266a5f3756cb30716a70eada5f1f556134112949d66518ea28d4a29576295124a828d4ab34888911ea5174695a96e2327d5b48aa457a48d374ecaaca49fa672f0ceb7c9d6349) (br 109 (k 7 16 0x8b34c6993d4555d47d1915729e7e9ba7b4d48dc49fa9e94a669792f52d234cd4f9ea87630246cf27a0a9aa7a964be7ea19599e92750e6e34c9fc9e3e2928394d544f53f8fa2a8c8418bf432ce4655d779994f4cd7325e6ebb0da508a11e52a5e93350f0a176b106dccad4bd2e67e4fd3d4dee31d) (br 94 (k 8 17 0xfa45966a1c3c97a2a94d5493d8cbb2dc5989b2cd2214e8f2dd164754347d5558d2e555636988c9549730d773f0bb20563478d659a8656d1f23b6f23b4323a87afe7f9925293aaaada3224f75475559fe3c645754bcf225f0f58d025c8b134cbf4be7f8521e38ec6aa8588e2a5a5e7d25e5129697dbc87aaabf9fdec949721329722cd32ec84a44a12e67f7116a14aaaa524f5b5465556d4796e1cca72cc99a6c87b0c47d1e8b2dc998c661a5cd39fd9c4ca12a0887aae9f9a73d6e5515058927a69c248791ea1aab499789ede5b168599645712129962555505698f92f8c887ac76725ca755e675d) (k 7 16 0x21e5daaebbccd435045da47194ed290b95aa52a0a1f270bf26ca723d8611ea72fda626cbf5d8bb6582d5418ea4e699ad552ec5da3e8aa768ca675d21eaaa3a66b0d660cb50e46ada329d93d5463f0f34d2724f5519a43c915f88f5a96265a7d025fc6729c9b94e93a3caaa3a5dacd162ecb50994ce1e8e97693acd2b3f)))))))
(br 109 (k 6 11 0x29ebdabc57cdc8b26e4d5165195e15ebd3349f2e58e146639c6ae52caf31d6f1f121a18a350d51486769a90995a66524a0ce51d91c9c97) (br 107 (k 6 12 0x151c59ecb195a7647666b316a529435b5359081e54642a949929c52932b572966c30a12dca54587b59aec458d612aa4a049951a7a59889565399089a9329514e4c92a5dacd62cb) (br 105 (k 6 16 0x13e5ea434705f96e66b9492b1d3548676359374cd2345834a32e52f57157521a59571f17a4fa6a63cbc4bd09297412ae4b98f338f8bd9bcac9aa5616ee551d2f2f51d4864727) (br 135 (br 101 (k 8 15 0x2cc9f14e1e4a35996e811d450c7d3c9a4909c450d19959199a84fa764226a8ca4e5ba74a329d66b114628ca71dc8158a24599765792b14f2114e3eacd629112b2cd16998fa5d8bcace449668b0d23c9f4a74ea54147195996e5f89f2cc9558a644a9230d24ca9aa4ab3431337924f670e27d555ca0b7a4a72691555ba4e8ea264246461a049959ad44892e5a8714e49fa6479a1893a6a795a448ce448c24993e8459ca99524539e6aa26e8ca4e4ba8cbb13261ac4b72c87f4d47729d27265192dd66bd) (br 113 (k 8 19 0x26d570a561aca8ed0c61a6692cbc5092a4586f22c7d5894e285862cd722e4956397e31d7a7b09522d5e5c97e5e8b130cbf2ccbd31cf63f1725f94a25ca7112a13d9242f6562dab6458b330cc72fcbd3d94c4088b5e8b9295253366a2f5ca908b9254cd18645ac4a13d9745c97e2bd7a18e95c6495cd445a5f271fcf66704725d331672529e32458bd2cd3622cbf31c45a6640af4e22f4fea324e5c58e1fd4349e5622491254cd285ca49ca790a148c8af29cbd2c5ca26d275988b1ec9b5ecb393e3d9164ddae6a272a6c65435545750930d5e5c97a7f49e5699) (k 8 16 0x9ec9429cf6c19335d4243b98e538632b6af9ed8393a8f330b2a3b2751e674309b99cecb713653a4e5b9432649b027a2a4aa2ca7265628eadca1c9d6723256598b34ae8650d2b2567b99a464cc9d425235187726d375baec11663a6e35d0c63916b3bd8b32f697921cdd0d360f631d374319751e868329ed61674dd574dd0ca72cec650d764dc4d96627e97a6e6e58d6b5b6ceabd0e961726b0d2b88a6c4aa227e5e9b1774bd36419667f25e2929ccbea2b5aee1aca72cf069ea67350b3b38b3dad714d52f63aaf4316729b432cea319958958be7125699af3191436390ebb89faba6c31c8b2249f4dcdc279169fa424fafc4dace7651c4386e23a6cb329e46c3))) (k 7 19 0x12b3954729c9b097d2d57a19364de322f56eaf2bf330cb2dc5bac5ca4bd7a4e6432712e4598e578af2e46d2f4c72ac485625ca562fdca5e98e579564e24ea3244a1a4e9aa425e8ee4f916af116cd08b5eb1c9aae49aa424fafc4fa42ab38895c9caf31ca192b93d2cc62672b24e99b953531e3231c57a4263d2c7b2ad6f1f))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 0 238 (0x10001004080040010000000000000000000, 0x1c4009400510000000000000000000000) :=
(br 119
(br 74 (k 6 16 0x2073d184891c5ae6923c46d6610a50acc9320cfb43c7411b8a88a428e230de5994663a9c951958654adae19c348ca8b4193ee1) (k 8 20 0x1194ad867da2cab40d1b2468dc9c8cacc30d0b5949f708d20ba32852814d52225d0346dae46c8cab29cdc42e8ea348da48e65358e86470a18b326b2061220663b0c932ccd72242e5c599575351286918618b329ac74bcab246e2a95aaee1185664d70919cf459a0e5b8d726e6ba0663acc899e93c1ae068d9098590346df62869dc9c47b1d0361863a945f1ccc32452618e4ba0c93a24d727cbc3fa0639903858848e6c752c7f40c9d7da3640cfb46d2645845cfc731cb7b18f632868cd2d272870327b1b59a1c4390a2164fb8452c7485c24d7418d721b2723e4adaf0908b528db1d4490b46c85c2495a175947542a30d78d9462449389ae10e309418ee1dd421852067a92c2512db0b6818a1c0ca1cad16498a1a06c35193f25d0328e168d88324db640d1b28d6630d1d2961abf))
(br 133 (br 112 (k 6 11 0x388528c8a3508da4acac48a56aeacc4ad1b4267a5e4a1a892b5c55d0c69a8cb6c4789159b1c59a4e4f65703) (k 8 17 0xf923e86d64438b351a5e5f9072fd2b9388b20ea34bc5d2fe9ea51791c5353e64e911465f8a523c819166b17e65a5c9ec6d0e4d5231d1222cb3f5563a434e5aca0e4dcfba5883274369a41dd029aa4481a569ac741fe7e8393c819ae7a21a7280b590b4a511e41a465e11c7f1c47ca45270eea516681a1b5926a86c757e32d0751b0c22e567da0e14645b6d0d40cf920483a7d0647cfb284ee09a8b204771c57e17f3f0c2b8dac9aaa2aeca52acd0754556540b327288ed5529505755954d4488d9f69ba535553515c29552245998e8187595e146d9666198e81a563a99a48a067a252614e3555d51d454389651d70a18cf75214b554f45954d6e5b1685692283b8529ad0f04a6e6440d86349b4e53e5424744af0b3d3e72309)) (br 112 (k 8 15 0x2329292b256bbdad3f1a52f8d8af04d3d8d297c6e3e9193edb13e63849cad190d24fc7c49cddb64ac9f36d470f09f25656255666c49350d399a88b25d331673f135b60753bac232a564ecd5593b5258bbec13d61a2e5628d4b23cfb4cd3e8b86691ec363c1c8eaaa475354cd235652f9e93da194d475352b28da133d276564f493b035524f4d4d49d8393d2cc95c6d750375992a52abc27e7a268c23aa573f2763303) (br 91 (k 7 15 0x13f31d1722f092947daee499e649d1724e2327e5299b19c188493f32125b2b6c932acfbab8d74ed27294ca4262a6921a6395c938873eeb24fd1531d17848fb6694b2f19a24e8499adb24e2e8386db34e510d254e2729a5e74119a3ee12f9057a544595ef915ee57998e558f9434c74548f295f71d) (br 63 (k 8 16 0x5fa86d709f204e56ba44089bba8cbf6ba944669ea1aa234b0c8193d4a5511f73f22e670ee61abe9ecd095958c32997e2670336d0f21ef38c81d67abaa1aa6a52cd2eea0b5ebe334af30ca543ea3590cd1db2b49427e9a92c6606495378785294c89465e62aca33cccb83c9c5f8d64b84f947458633f665753943ba72af8189fc0d374cc278d32b48dae27a9ac0e363e4a1a6e8ccfc9ad54a5879351228f295f71d13d3ec6b2054781a6e4ad379194b31e0e27ce53e61e8d89f36cf927ec2ae27cbed2346c7cc1ea21b697bec6da1e8dcf47d9473724707bda2e36d1549465a47074de4f09) (br 56 (br 154 (k 7 13 0x2ca9c93a4e69ec34eca5a5f270bf4bc4a36d2f268723ab5c5f8a32fe9e93a76a51ae9ea2a59515b4a729486458d3d68475547024ba9a596d2615a9595919ca32cd2669d8bf79a36819f64ad1b47cf33ed199ea2b1d) (k 8 18 0xd74a46bd64accec114d2869cac31027298ea50759ea9a8693d17f7992b34959ca86c7472a448ba0683a565299a8a8aaa4a8ac251d334da25692c24a53350252c48b6d2f729293b515474cd4a86363a3494a66c0cdb41e1b27186394c7528af4fd1b1d5396690d3963a488a5334669b48494a66a046da5ee523a66a5481a9a839b70d93e5c3b51d456569b9154a60e868619af591ca63a949ea9a86b3495a1a72c7491a1decac94a31c8f254bf66895a550d3963a48883e14ac99a9525ee50cd81a3e83c364f5f15d4f495c0872a7b655a525d48872fd2f5290d254a5ac95d4346d2559a254e547d0f8e94f334e548c649f907d6b0a72847bec95c1c86a7a92aca6dbcd9a43cfb8e90d31d4b51)) (k 8 17 0x2bd2f0d64191e1489a9120691a3e7991f1d334a0907bc9918492b9ca52554bcaaab4c9492a3b414a43a595475852519a6dd35295674a43472902c8c251d334911c81ad86692b2c0b5c29b2b34abc729f29123657b3479a944fe068f9e71d8c845e9aa0a3a8acac6dc353725307122296364e96572a7e4fe3b19bd886c0d0f41c276066da3e79a3683c66be2328dc3c66bcc8499707a889ba1b593351d21aa51ca9115e3952231d4a2559a35d1f3ce3b19a183da56cd1394a59ac0c9c43d3d4fe331d4542373d27632919a9f647)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 0 238 (0x10001004080040000000000000000000000, 0x1c4009400510010000000000000000000) :=
(br 68
(br 132
(k 8 19 0x4a5392930727e9caa2ef2063e51740e962ecd742d035f92b41c95a0ef923703518930f942d4649c7cfb6dd5440e9249cd743d2945d1b57cdb47cb74deaaed18a2dc7cb1527be9dea88a313f5c56972b0a3690221c5ba4cbc369ca691ec779b693be4ea1de62d24691b4813e6ca03b4918634a054b25246948ef3ed25a58ef5f9033bd461f277c94ed6dd345b94d59539778ef36c3a0d3ad3685bbed0f40df23bd0b72c7430dde6da06638c71c9da16e38abe85b6d030755193aef31c8a0f6314d26195f496b46216e3fa16db28e6ba56ef126c740d0221cc31a4619af6f09d28db66399cb2a4cdb3d)
(br 142
(br 124 (k 7 15 0x3034d4e48ccd43fd548da8e93a5e8fa062ed031de1e16e937d9de8716e3d94e55539495273bd19489a44991e518fb53939465795353555522730c6778a31c8ab288d25471a544e54d6727d0bf4b90f3bd46559da28c9328b0c3fa325b8b79f86587223947352deaaaf) (br 140 (k 7 15 0xa72063d916a32ac519f4368ee8726a912bc594bb4fd339c8951b67ab0a9a690af4fe6a368d24a8b49f9974bcc74b9264891e3bd351b48f5195e3912e518e543986450ef4fe6a53d331e75158539728a32fd2f86a94ed) (br 188 (k 8 20 0x488e64395f211615553d90dc40e83238c3415e1990f555a45bd842ace642728a4149b41e994578fa310af8686236a7a4910359c8fa6f3f31cef5c52a0631c6aad2d0c9ec2d2727ab0bbe42116a324ca710e49a561a510afba8b73bca31964236842db6819de86a5493a1677c84a22d09e9f6db909de4858e2be1a18d2131dca28cda3914e5f9764391e21d464992103dc84aaa8a3687394519270d1ca5f3a8a324c95399431449357986451ca28c8dafd2f868ef4e5033ed0b55642a5095157d2a8321a1921254e2868556e2db2550d31d6e4364eed) (br 156 (k 8 25 0x14d07d289434dd1f30dbf53d41cb848a547d1d5765c75a47a7e3ec4a9ec4aa45410a9756954d2eb51625695945a36ce531c6d1c8e5595ad242bb4fcd224375595da3954b9d342a8a9a151cecd6e2c6f64395219b8ed8f88fdd61a4357fc10b2cdced4a877dc46dd454d24e77aa37586ed4baaae2977569535ceb12a091fa8b1a436fab2ea48fb1abeaeaa69df910a7abf712fb916954d1df75908af9de34df5a1645510d276dd5654a8db3d) (br 212 (k 7 15 0x16f24cbf0ce5fb5caf08e77ae2729f472a42a52422d072a957e3bcb7498a554565b7914b0935434e5256a2b2a42c690d1149539521d09513bcfb4970e511216f58dda9cad2a4ab8aeaaaaca691e6818e22fdae579273e8c7434e54854a2956f1f42a42c871b4959f685c845a24caf26ac6acaa522893d55250af4ff2b4163565694d3692d2b2a8293bb53d) (br 220 (k 7 17 0x959ca36e1b512a361302ba9b7411353964a3973a40ca56b4e5b0da46d0ceb790b3e94a1513f1ecbb23d0e6b94251922578e442ed236b822d282b4b22452544344f32aa7caea254547929255d68226ac3a1a4ad46c2513b53d) (br 180 (k 8 16 0x16e93bcd1f1b690bec868da4ad659aabf030fa48c2c77916638bf86961645357290d58642a525421c9142c51a94ce1f75564525b78a55f8243ed0b338874854a2bc91296de1d46d3e8543d8ce859465b8da42d2b3ee422d0aab2292cd50d26a99a17212ed3f6d90b7288723ca366c7324cda638e45787dd5561529142fd7552c95ac321a68819e68fc9d0baa895a3e954850d49682c6aca690fb31d03aaa82ed) (k 8 25 0xef92a57512a3612ca36ca531ea355055186aba51465f8a8d55b697c34a8b1a1d1b658d5b9aacaa0841aadd44aeeaaaac39114aa0840e4aa0b236f50cbf9a824b2ac2a0b1bc118e45eb424b5107a1488230d966b71125bab3a4ac79c96a232275b0acae504143b226d0148839d5f59551ca5b0b42ba97d29575a0c84819de638da908b486b3abe90d10e39c96a20c6a3977215448fb0a8236c5d5b70d1b6aa39254486c252a829aaca35caf296aac891455561a09554372a7d8db2bce5928d2a6a42d0cfb2c33718e81d543eea2c6c346dae23bdcb25c388b2165db6cef31c4515e9539521d09374acfb2c2caa42a0c3495b2a4bd757dd54559465793fb89cb2527944ceafac6b829283bd955f54790b1bb5496c232ae4c86e2ba9471b5a5aaaca6932aa3afa126b8dd581aa975a0acaed))))))))
(br 147 (br 82 (k 6 9 0x2ac5195f0345c85c345192b24586ef0af23d8655b944852f0f4b73955643b1c214b723e422ac9e3bd414ad468b) (k 8 19 0xcb284aaa52af14da097e97b5c31996438d65fb0c819963d91e5392a5191747cf3312b4d553f4a55e2fd4b21c6b23caf0d6ab03687b0ea3618db2fd412324130daf810419e7a9aab029f94d9482bd06838d63d94ef33bd1b29a86c2d0312e57942554e54a94ecb43847c8340d436daeac0a425fa5f55282aabb455a5f0d535ae12e6b9432152d2f1acbf619a440d17408da36d17be8ea2fd2f0ea40a1c45abc3bd2b27502c39a97d4e47ca7335146752aa8ce04aae561a1877d10228cd4752be4a11631a72750bf6187b2fcc36ba0469a69f4478db2ae9a928aab6cef14e4798cc722cea1b681a6679965587033506b45a2e639b69a9cb551961ade725289555344e6aa31d39a6c841ed55a4a32e529a42be4d20a219c5b554d52a0cb1ec71aaa3295485da91)) (br 107 (br 177 (k 7 15 0x1b665cbc4515e819ec35b0c2ba9fa2e77a54a72856e1569521ca1629a5430ab3d9865353d4a4d230caaacb8920e04254473d8e26285a1d65e36ce51c9de618c53bcd276a442065e618d27d1de9a986504c35189fa36ef41d0f9790ea5) (br 187 (k 7 14 0x50adcc53bc21cce8b97e0c679a06814a88f288952bca725cef464d21da34a54af25ca128c5a0723497e8bda5494648395057504c31ed0236c8725c8f28cea5e529289215353d4a5192bca734e046d8408a2629ecc3519375e65e5f9f4279165395e4a85a1a472289da9112f21cb75d9f67987f2ec8f618ef518b72148f28d16a5) (k 8 17 0x204751a42fcd24d6764a8691694f1c9da28a448ba06729de45881d04c32fd2f21c31a8c8ba7a947685952a5094eb715650b14ef3493530c695954a1866da83353eea45b98a77935534fa1a48b2fc953b522282a34bcbf21d4b9f13397969a098616eaf9de95464872fcd21451719c872fca3168c346462b128c9a4822f2513b52228d2f2fc87528bf36c7b1a51f3e8519ec51cbc6294638a32a89dec30a528d6e7798b419de543d9862bd1950cab29cd24bcbf3e8872fc95488bf1caa321c8b52877d0451b0c519ec9ecbe778b12bb7ad2c3aba3beae5954130e7e48d2b81a661467b4cc51b0cb4d067781))) (br 97 (k 8 19 0x42cef10745efa17e97836819a83bd46811a7527d07798c77438af3948b3597e9110b4d43890b4f9094f23e5e3bc834ed7e20f4f51a9483a7a77a6a6287b25caf23ca16145124c7d0ee91438a52acaf358cb25c8f244932957e10752d3d4795047bbcc542c244e2429974f908aaa4a48cee5e1ae7a1963da747d23c9124c3b8faaf438712948f244935f88391e9da04f929ea551e2c436d2d4aaa9a9f223c931969743a7a32c851ec8f2449320687a957e1359097ea52acd642c713148c907528513eb434f51e044e4e2429e63bc42d07338a249e545792647e043d91e7d0ee914389723c9124c81a1ea55f82069e7d4e477a95477710d859de9a89d4e491629da1ec52a3c932acaf358419e9392068795e6b978a123c9124cc710365a5caf4392b0a27d4e483a954763) (k 8 18 0x10b504a09ac6390a5b91e49cbc87126bf116a318a388fe0d36b1f665a366d9e6818d3551e73f1e729ca8f30764592b6b0f3a7cfca1927554884f22c773e9032ac9322cf328d4a554439467b504a0a6aafaa28cbe4819f643820d0e37a554779853bcdb651d3f0216ea8a32f360d0350c315e6c1a8681e0438a447d0fa94a8ca51f62560640db614edb255e651d3eeeaf2eea090e2ecab23c93979462941ecaa528db28cf3a7cd4388fa52d0c7989513c874f52f349411ec69c09223eb14aaa7e949293e70252add5f63))))))
(br 80
(br 124
(k 7 17 0x1791df8d0a341f2e9f91e49cb72ca76d84819df4f1dc76cae3a11f279da1c3ba561ec8f41e4e911b613b25978c51469f9d48f24aa6934551749d2144eaca76a050e42d223ec255d1591470962863275653166a36d17256f340d074fe4e3ed6eaf1e64299647877cad4f1de9625687474efac83bc749d2b292a6ac53b6423bc8f41d46c3)
(br 132 (br 114 (k 6 11 0x10e412bc5191e19012712446d9462910eac925979256d9a4a4a9a1b7555351d34914928ea8125ea5) (br 164 (k 7 17 0x7a810a370aa21a4918591b5b90328d8a751744fd4b546569da6e9989397e545f4d2634912e8c55446d3a82e93e754094b250c50483ab84c52de7b750b742ce16d98e598c592d95171039ebb41173d90adb0f657a8d4b9596736cee28e0f5519a9e8ed4f5c20d29d4f74b4d10ba5ab231cb39e94715) (k 8 19 0xcd36d3e379173d8ef49974859de150b48aaaa451c261bb4978ef6d99a691154942d708ea0f65bb6ccd3494d4f55571431d073beca1695e8bd5c81a2e7b070893919ea6ea7b12253559caa2b4ac32b1469ec548a554694bd4a4f4ed294551d40b5c23a9b43b851394a5799e8e1a6a2a2cab4c94ed5646296e85cf53936e6431cacad32b7d8aaaeaaccad3d8789ecae0e8193d27b2b40e1636d075b925535de49428ea3154a5591468d9b75525276d34565296d90b385663ed8e5652995cf70a2aa92a538518e24db694a073dea8a69d4ed45463a7e8190b3acf49e947a8d549eec4a8a2f290c740d2b9e86da2f5554653a9627822cb255d4ed24a83d35590c736d034ae165bcf73281))) (br 148 (br 28 (k 6 12 0xaaa6b1f1354569efb4946d99109440d652f0ab2128e9f8519a1d0d7348aa2045d3e87d57863cbcdb17440a14a3709355752566cacac9ae03a2aa04856691b4e5c33d0cd274af90a2e3358f07) (k 8 22 0x619542bcd72a9744d4978d651b0d27409f449cc5248aa52579494bacd1ae579862ae95892816685a451f646cfba790b46c3db3253becee2049524a249c43d9744bc953899ca3216564acfb48d0b9e83d99a43b0d3d48c9342c12656a383b84575155553d41dc2ed05d6450e206b223c5d2159a31e5e90a940964925428c921ea04125894bc6324c965d12a2e8b4615994d48a2e8451752a2693a40a1c43946c32bc87a8e4f906857084fd1b24a04610e1929759a092611c4334928152824669c236ccb3cd0b3ee9e23657b84475ec236e15653b6da1e711fc87d7cc542c22dc25749538abe62a16491747da1e8599c3891b62a163fbcc62a7661a16cb958a53341ac7d20d8666c2c5792a63b144f4e233b84b729822caf6db8421c5d255c2713147f1b649a16b73b86199ac745d218385551590c1e4e69)) (br 52 (br 172 (k 8 18 0x14d525474e5374cd2f09d43c8477974b29da4eb6ccd12a669212755d22a4e94a81254e2248316ea57bccba22b2757c5793a711fd0b12661a3e8b9f685b14f612a6bc9d2347cdb43c4ea1f5f1fc81a5ec523b0b65cac25686858c51c4aaa3b0b1796f3d11545a7e728724e8ce19c26a2c9d388aa0ed95bccc310f95b2cd736d2347d0d1da4ec0e4e4753d4ec41b0cb2b34a585872abccd4cd2731d0342cc3628fb4ecaf35ca55b94c49c72858fe248ba1ac93628874ecaf30c81c9c9da7a61c2c72b159635c9d4ed272bca55b90442cef274c5388d7294af24d6e77) (k 8 19 0xc39792ae14944ea2ac2afaba955869da9293bae94a66c845562a76b1ab2a4b1d2962e995294ed4764266d344358a9394d1f681a0f3d20640d2aaed559d07b27d0341e7a2e9b5c20eac69dd335943ad3c4a8da90cf63a594b752ce44ab0a3695534a9dc54ed909558eaca30c4f986add54bacf56527b1d9cea4a6a72273431639cb150b6694d14b39a7939584ed4552570e645556529f1d9c8cd596bab088ea1675574ed9096592e24708fe77a4e11b6da1e134777d93d818fb4de0ee10d7819f6c52370b1fc298a5caeaa83c9cf61da8a995244cd1cc9c336569e93d29b149394b0b1fde62ec7f46cfb3cc14d3d6d9267db84af49ca55b8b750d3b42cc332a454fa4892baa88b83c9d9749)) (k 7 16 0x20485174c32bc9e87b1e98a1686a13cda2058d6a4ba268c6acb2542b8462a6a9386d1345d215c2cd1de26aaea7f51709f4428fa40a9420f655e5154f4e12e85a595791854a913941693519a6d254ba10ae1229511854a09f579229e9d4484e52a3354369e1d58d209219ec7507334ae84f9d57d175499e87b27c9da6a3a3bc4113aa8cad079ab847339)))))
(br 56
(br 132
(br 114 (k 6 11 0x6d9d5ad18a779225d1b659986839df514a4a593a35d0740d7e4e51b495295192b494916dd5452cbf45e6e83903929b74d10fb0a9a9caf23bea31d0879b78566cbf45e3e25e8bc0ccb48e0f65) (k 8 20 0x11683314cb12e61a1477acc4fabc8f1b677a8caaa94aa9da8aa524bd4752d814a67a4951b302bad2d2954557a681d6568fa6f552973da094d3b51550494d56fe24a66aea9ea832b31d033d90b35c9ea4adb59c3b97eef31d031df071514a541aa8ef5467a2964b2bd68ef40d0753c6da0e77a06bf1ae5135a929f663a0e0fdde6720ea79f7aa5d54d8b92b22e839073348d1b42c4fa2c35b0c6da3ecb2168b9deb323c4b91eab294778f611dcd95a8f0a6157909d18e81a57a9634758592f1d53746d2b7796f3d3b483a7b4d12b779c325cca042068bbb47228c8a28c8f288439069f10a81a8c45c5e971468f206cb4084087355474fa1466ddf56535accb84ed4e9b491))
(br 140
(br 52 (k 6 16 0x115ae4399b5d434e514d949da9ea0472902949f4409cab32bc86aac384cd9e9da94a54475ca8690266a949da4e86a7a579c24aa742ead6c74cd4ed599eaba7693a729ae91) (br 28 (k 7 15 0x4d49ab8425e3aac8be40c4518c837099a438635795627e5dc75593853e479d417c8730cfa4953d5d47516c9ea6b1b4fc42d039f90643a363d70a049aa4428ced1b42cd475d4f5c21da61d746d436b24897e9d) (br 36 (k 7 16 0xae922e50fab2a53350c2a8c34a8aeaa6b2a237974f5659a935c28af29491728cdae8e543535979d48e92252bb4257594f48daca9ecd4eae123a518a37099a529146d25470a4e528d7175aea6ae13a9da0f6bb51e7a81) (k 8 17 0x1395848eb4b2529e8b92f4ea7a94cd42766bad1ae618b28fb358e8626682b99043d3d4a66831acd745649ca9bb53ab1a4ec34ed08f3a91b4f5292766a11e9a9d462e11b45864a186a7a2f652cb3d9a8da5d2b2a695d3952594a6ab28bf49ca33853a768e19ea0446c8b175c21755e66866a5c5f384658ee8727cab2bcea1167526a4a974fa0ea9e9040ca95a2d3f46e529e8eae12ba9a8ea7d4088117e6694632a3c872bd4a254754d4a539522290ab8e95e36d9a166518ca8f21d4a13e2eb84af3352a384a5408e10e5b2902395255365276a94ac89f5291d22c9f5799a475593365e750ea9e8755fa743209))))
(br 148 (br 28 (k 6 10 0x872bc31d2e598815183116c854fd3e5792128d172ccdb23d3ae124e4ac9aa5e532fdc2564a215e92cd4e12e85fa2e978ba9f839f4385592cd024295e558813953a69) (k 8 19 0x59a7c8f25c87256a30312581e0382a35c463b89f3990e57a547d870a76618c4cb2be564957e13ebf255174be0e7d2140eee149caf4a954c28ba32ab2a51ca3856353d591c33b1169097e35b0d27408673956630d3b3850a57881485560faac943578b370d5459eaa72d955d1c33d4a86452ae149cbf242c34e872a57555955d4954a690aca4eaf065155025593ac312e4f9555752ad73489721cb323c14a7ca3179aea7a9a8b328eaa952149d70935394aaacaaea4a69528243846b9867d409554954a0c761a4e812cc40aacaf274a52aaa6aba92b9452aaa76afa8aaba9ec84d2191a91062fd86939ae9f2cc8f2ac65a8d022ace12bc7d42897a4ac8cac57565c2d64655287d2bd2a3867a49)) (br 156 (k 8 21 0x4a89466abb3d1438e99a3361a3370aae8af729d4254ab8e8ea61922ed3843ab222567a668cd2a93d215c2450cda7a56839ca5fa945642cdc2ac922ed2cac5276aa335599e93d0ef4fd599ed963a0eb553b51d0e12deeb3d9093d0cd9ea5732025b28cd6b4e19ea570a274ed4f435eca3855976a56ba1d4cd4755d0edaaaba668596c6cd3867a4f63a952948a1349d1d46292acd19aa51db1d86965294b2c75ca690669d4a586922708e19a85172821c9f3a94a7698a4ec353d2440f5072fcea9ec84d23686415f1d4a99a3e866c34e53a9da7093d334e12288f1f4bf3954a2ca385da385593367a1deaccf5698ea543b52a3ad745f5555767a3ac845358b0d394d2291c28e99a428fa5995e5591e1d457864709a47d15f1d4f8535351b5064b98a47b84691f53a29a5357d574cd9e97d566ab216142ea0ec2cd52228dca39) (br 196 (k 6 10 0x2aaaec5472aca8ac951d24abaaba8e9274ece14762b210ed274c56361aaa87dc84c2d562ab286d5c5ceaeb211dac6c363b59) (k 8 17 0x63466d75855d56549c555655f52a55502aec548692272c9427502188bf52dca86d3421ca527ce141927334e12957e29e8397ec316640a94a6b853a2ab27141458ce57b5d3b2aae18ac845062ab2c744faca8aa7a4e94a05d5f6563ba82554afc2c553d22a9ec752a1db2b19a3a9db3d536ba3b5034754d8684595e832fc30eaa86aba9d2865ba4eed2c24ad4f2bf0b1590d640ea8ad564248499b22e52430da6961a08c093a6194a66c85853964a4553d274a522ac2a7a9513ac29da15f855862b2109d90c36b3c90596aa958a89fd54e590a3a61565928aaa3a8ac85adb08c2c55a55d44e8b0c9d3b2be2a76a3b21206b3a932a48a42a694a495216192166921456c6709654563a594ed254a6c3441aea5f93a76c8490c542053e4e92e6695e4880d522cd3bd2b3d10f4ce7abaa2a768ed456421dbb5635c586c76b399))))))
(br 72
(br 140 (k 8 14 0x1de63b0d0b17e475353e92a1a4a527a6d8af4ae5c6b95e2694a5f186938953189a52d24ce26f1d49bcc1a48103a5d5997e0d4ee03aaf394c5418ab26949574a6a4aaebe4928ba814d4c53e8694e834c74cd11d3487ae12047d0d25d4a9ec409274749dab28ecf4d62ee5e16679a7c972757e40c771350e41d9a4aa3c83a5e42d2f43d076193d4967626b0f27f032670b8e897a051d0a791f49b2a4ae523a95938871a4c34bdaecb) (br 124 (k 6 10 0x1092bccd29b2708f4fe4e31a1677d94254f647a74495073f9252fc61957079395d5361677de423b2742cefc683abcc8532dc1b29da41) (br 52 (k 7 16 0x204e54953d2faaaacb3917e4a85397e6b41c4acd6838d45f20cb2b1a0258a8a9949ea2a9542895214ba49d0b2fd0718a8a9945d798bf1c23198a4e9dc8313a1ddca4d2ba9ea2a4ea54f6212a7a770b2544552a9f83a994c72717f430e5438d649d2ac565d24aaa3a1fd273be42ae9154f495a489d4542aa5527314efaca1361) (k 8 16 0xcd9eb0a475555fa0f21bc8e53513d3b51d576f3d96a42ef3d2fd07215c26686b99a61cd419475318634789a4541d9f8631cc9c3783522a95408cb3ab1446d0aef15647e4f0b216215de2ca428943a9aa9422c351f475134f62e84319d1b22cbf4792542b8493490752cc512950a2147d2e82ecf52f1768711659afd1e1065f874f636c7722cb3175960841267a2757e32db623c9f2e8741570b092ef092acb867a4e8d47d0d65f88f1254d1546a495153e8e43a9da11f0b11eef3867a2cabe8eb3d3b75229059bbd2742d0a42d964140892c0c8f157072570b3bcbeaaa21ceab2b15cb09))))
(br 64 (br 140 (k 7 16 0x1963dafd2f21c3e94a2d996a32ca2769a8693f9ed644d4ed435515357e536961a67a97946ac8439474d4953552cec928731a69a129275862fd34fa3cc6952c9c61aca3d8a53493f4f8a718a7d116baa7f59296924fd1b13e9f8f68dd27960f6a730c8f27ca52f88f0696d8d6a728ca52287d1a451a955997b5c24c9546c5f9b68b274f624c418fa8b6657546c3ea74955185d8ea41c0d0742d1e2ed6ee1) (br 188 (k 8 16 0x1f4c30fa0ea949398acd18618b571ed9a52816b5cc321e45a7e8da0ee127eccaae8db348fa0e7d294e514ca41f5ae6199a0ca31f1a276aa1eb841a8ca6d95492a0e7d24acd948e42cc834f96e334bf2cd1e23cbf5390310653b6d46528a34e8528bebf32c40eae3da2a8f0a321cea168da52a9c6697ea78eeb31489f20672a8c0eb6c4f3340a565550f74712e52aed0f3944790e5d1a883a06e15452722b0b394ca23694d54709df25454fb0910a24a7d5658624e99d352f0eb255949d3b61256541575655359af9) (br 200 (k 8 18 0x4854d13d0d47d1d4c57093d12a4fb14756694a12e4f92a27c8b62b5c7d13e4b9264eb0c0f449236353d8bb5b90ae118d628c2cd294d230cd70b74fc8f9e98a7683d4eb84a504851b84cd2946296e2e8972ac93659a49d0cd247099a10a168da4e90435194456927d12ecd6643b69266e24d23927a8a861c554d23e95a7666cf495e2455348b1b329fd249d1cd6418ad7349354ed0b3ea4e1dba9535550f58d07aaa8e4197097d595356694a4f54d0f492e351524ca448586186c54ec75c08aaac8c51d4fa18a95cd55d4859af9) (br 164 (br 124 (k 6 13 0x1974fc8f09d5f946acb0c4ed37a88fe5ba2e92a9ab293a76c246287523c95a0f519a935b28c586abacd) (br 132 (k 7 12 0x12b22afa3ad4427d2f3a8d261c945b8f607b1c9f54627cc392a744bc9d92d9428d0723dde4dd653be165bc54b98fb0d53a1d525b2d342ec8f28d0770a1ea896b2ec8f85859a8d0723dde31d6f3d13d7091793aa2ed) (k 8 17 0x35cc30d731a16619f443d25b19c9a89168da0e12a7b2e8d74791b518bb5bb84aca944d565497523cf1acd09f5052f0b47b6b8c53e8629f58606b3da7e42a7cb723c1d4fa47a8c3b91e9708a85b1a23ceaa7708208fa753b529529410c51de1e9399c28cf695c6c95a833f6692430cfa1f5ae0743513dc6a6a0fb954d47aaaca5c2208c687b29668e44f92e5389f25d168d93a0c545a9c778ee3fa5c9398a24e672ed6e9507b628fe77a7dae2745bb5e76127798fe7790a9f1063e8fe3ba5c5658a7792e930f69d618b19665594e4995d4f52a8d87d4593a7b106255ae5dadc3298a4aa15c23147f384ab0671ed8d62a7c970e19eaba9566866ca4ed2754a69))) (k 8 14 0x282c4c9c53563a0aca86b343ed2b41ea211795a0e5bd0495d2c5b9f73f16e51cdeaa4dcef3ed55a683ad44a8d364a16f23b9b5152db1206a5d04c0e667b0906296e77b5ccd9ea1a9087d8e19594a83d5466c9459507555c2386b25955966cf652484ed56492d06d20ea0cd54b29872530270975616a33d12992b3a4ad29aa9da18e3f96f292be9dd467a2984876aaac6aca3a905590c356475209f4cd2824ec25f3a9))))) (k 8 20 0xdb216952946d90a6392b41c851b45543a751f43e8a44147672390da9f95e4752a528479f46d27472274331911e28cda0f69723ca31b4ea528a6a37494292425556619173e8ea29b294546d04b99c5518a8b5d6aa3b5a14a6ba524a4ce5199ea3a5862a9508a3f906578651f50331d2e4dd2627a5d89aaad2642369d40da7d314aa94faea7a95a494db0a329d3d8524ca269ec6d574474da7d248559ec525214a49ca333d475153da54ba24355494486aa92a9a84e44aaa4ba90da9092b41c61afeaa1f6cd2fd21a6861d95db49045848da4a94da4d850a1f699a461ac7b8da5422db6750953bc757da369727477a4c4a93aab106bb5b9a559))))))
private theorem closedC2 : ClosedState 0 238 (0x10001004080040000000000000000000000, 0x1c4009400510000000000000000000000) :=
  (br 76 closedC2_1 closedC2_2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC3 : ClosedState 0 238 (0x10001004084000000000000000000000000, 0x1c4009400550000000000000000000000) :=
(br 80
(br 82 (k 6 14 0x116951846692a711742ed2419c492043f92263a3d071c59a22c45abcba2465e154cd0c74796f2d4a9a41162a925022e8cd20466a54d238ca410e8f4895e7996e8929309) (br 91 (k 5 9 0x1271a4519da92a2e7dabc49475439362bc6b349db0921a778e32ad0f63b842555e43946d7) (br 83 (k 7 14 0xa327e94a9eaf0d249dda9113a1ad027689090e35a04edac84f21caa488d2c30811d6b22a9222447b34b5c35a7a13a639a485244294a90e274451d546e10394283693a579ec81a0e63a3cd2cd1493a8911a4da728697c8a321dda1d5c309) (br 85 (k 8 15 0xc71c2618bb2f0fe1fc5b579ca4258e6b20e4bd0b7088b1167c9646761a8c0852e9da4e82d064eb591f36d5784f936449592a974193b4810b5872113e349f2768ea26676a8caf2746970a54578c3424e1246ef46d46d706b10a771bc7b20c712c84fa148323c6d4d492848459ec7f20c930fea6a3c8692a713486b9067b13649974a316886a148f1c46924c7231c85cad71187474e44a90a1ca7dc20da1c47b2c8121b4321346d1484d274722567dcb53d1b493590f647d24859066bca502cd) (br 64 (k 0 0 0x0) (br 87 (br 148 (k 5 11 0x2a8ba6690a9f1f637b1c45a2e24a5417443e4b714f8874bf0aa4a2e4a8c292a71639a4ed) (k 8 17 0xde61a2f592b26bbe4c298e8b9f272c241dc4f7ca2e186778185b1ec9b4f90945dca26d8e28d174a87cb0c96bb5171c27cc9481a3709318619dce527cc725476a4a8b8858498c162b23a9dabc964691f631a2e61ce463946f924a96c24439713e379e610a799dd8627cf9394f6494ed1a4f91039ea4a96c24c7ad06f818a379a3638495a0f031a4f961a2e1a53b244e192891768f928c874f443e14e584d541c4ba229c21066b0aa30974a3254ea174cd3489aa7d211f676a547db1c45b950e2068b98e692064d9f620e8fd3d09719e651aaef93784890a28d172b0bb2120e7dc0c90946f96186bc0d0713efb3ddac48c3305525c6b38a0df68d84fbed03618fb49da64d8c335cce455032770f65855cb63fa1e48a1c45a5445b35e73f)) (k 6 10 0x77cd41345a0ac0d0d11e2146d2c8ef1162d21ae1448ef849748484b91f03435c24513511459708e4a4a4286bb40f45a128448b48f3693a27b2b49d258485d276b2f9)))))))
(br 72
(br 82
(k 8 17 0x4644e5799089e4397e891a495424a6a4a292c2d349229f25556424a861a5efb3bd0b094b48f66ae90924aa7244881254d24ac4fcd49574bcc4d57121c438aa81256321567208b96640c959aaaa5f492fc40e32a4a54d252d2121cbf448ef494f374a128f13e639de1844d3a6aa5981ac83458de61c65391161cd86890de99966e99a810461459da61a25594e4e9908ed22c6f4aa8caa9d2179aa95592a9a89564e990861a724ea243ed17496eae99aa1271)
(br 87 (br 118 (k 6 12 0x40c798955c50b3f45c3d92d5056927aa6f24b4eb4b6a82b4e04b4ea41ce253f448c6863ba83a390b4951d54d4fe7321) (k 8 19 0x4f474c849524aa0a7aa484a1a83a46c874e8aa4adf442a921a87a0e93a7292b651179da9e0cb321ec92939277494f4bcd78ccd44a8c627a4e9f8a322c3b9167b1165192b1f13d12ac8710641d0a45529e4927f27566725ac951ca4ae04634fe3224aa0ab2e5849d44956d1cb35536920eb2d4954d4d4198c83da5e93cd5657487584884498c6658493e8b31ec894e8aa4a83dd243b92f4aa2519424ea2d1128c855169494f515be87d665199a9411dcc71ec4844f1ad357da123ea7cea3919638a5e2cc9f0ca8b31dd23ec3d8e28b2ccc743842a5e3d8e26b11979a3e1860e87a1c87a5e8fa2e83ba5ca22c1c4e9459064d9bc9f1d52a690f63890a97a6a18e45a25591649ace64222cc72cd0e2754622a694bc7527d2ae1)) (br 89 (br 118 (k 4 7 0x81a2e7db844650e40a0690b0c5190f09) (br 112 (k 5 11 0x2550921c466364593a849ec490953d99c1c92a248d21b6127121681b2c3bcf63190ea3) (br 64 (k 6 9 0x1ec8f07b2c87221c95349d259633270b2274824384eafd3d1acd2276323bcfb74b0c1ec95274b2524593483d986fb45d0b43dd2cd) (k 8 21 0x4f50a6686a1e8fa5927a954844ab94908fb2506a1e93b150c28ba4a4cd234b5251dee58483be128ba7d19a79361a453a7e4e24aaad25855c41d13a8cb94349b587650d281a3206a3699b3dcc93d4544d1f70a555194e4288820ecf6e249c288e326c520cd542746a0c8933da483a4bf46452511244107493a4ab0ad2acada8ca2a250d49d1f5ca2ab274553d3352a10e5f8349b44a248820ec2435274950f632d0f273341212555692c2ae20e8a772a144d1f4aaa7a950adf432896a36852c8a4a7274a9d7126c6a4e89a0e86690f49564e9185cb4d19aa4a4f3509b4649d254f61eca726c953490e08e7b48c3f32c71498b40f521aaada3e834d556d16892afc34a328710e8ca8d6d336fa0b40de126694e6193b7d9ea2aa6a6a39)))) (br 83 (k 8 17 0x6f27e4799a6b9c27504334d0a6591e8119a3ed031c3492424392b796589208761944ed0bf618d68120c6ba4d0a49ced7988724c6f518d73b4cdb49645343790eed1c85a0932753d59384eb390f332eb2256720674f8da6392a8512a3590ecb0d6438ca8fa489ea4a1baaa659e647d2782255711c232e4aa6a2b49b083bd86419a6853cccb2c9a461a1634d1b42c872551e79887255961d4874bc70c2cc351c64394958593e348a30d2cb3ce4e3348b9de4fd6d711f6778432f46477a2e2d1a586e906f0ca9f0e88f214ea8a88f196410de4998e3aa8c45a1c63842e9146749962d1964787531d46438e45190eed0c77490e69368749466594431d4642996390e932cce40c37429a4ed2c955454b8aab25103929d5cb09) (k 7 17 0x25b039aafa5f5de391494f606225de2d20632cd723dca4944977a425112b4e5258193e90a32ed0f61d8ea4a88b255c216d2b12d3869ab2a6a650f43b8d6478e255126288ea709f5170933a83d91e24954653489340a2c1f6fa7087b194e1396cb094f83e8c2752052e4d823c71254d29f2053abf)))))
(br 68
(br 82
(k 8 18 0x103087a429f1bc8f6190e3b99c6b895d245d46212a5a19c8720c714ecd5214f89f8689f28284a164f24dde3b52aa3076a54ef519cc848d72066308c35a7c76a55467f15549d097489f30d0b0671f47a558fc174d63a8fa7196c18c453e86516c674182da7d0b15cea3103f1e8d6558b63e9840c4ca30a74278ce3aa4d468b186084bedd2c320d23135839066ba3ea33cc30e6ab8a92e34f8712dcf328e1a1aea33ce060fb1bd26399567120c71adce93cca34a8184d63e8ea41a8cf31e63ce6ae945abc5191727cef40c699395e2746728c8ba2d033bc438c2478ce24916819d9033bd4984b4c4e52b51c9f43e7607f4fb8d232ad0b7081ea5a2a9d49f9381d471518c44521e12c7)
(br 91 (k 6 12 0xf343f023ceda21ec734a6c798d2b68fb3cd0fc0a529f9173e53f93abc85892d548f7c9971dd5522c8fa4a7e8b9df0928e45ca33bd0631e1ee10f34a8ee7c946d7) (br 95 (k 7 15 0x45c0c6726ce33cc458fa4d90ed310b0ba70a1586258fa439ae74a5c79a068d87b3b69e1f49f9d89f93876a5a7d05a768ba42b0c228fa7685a2e90a932166b9ee1218c954d8ea46d3543485a36ef255c2a306924f071f4f3063348728523d86206719a4511161218d469d116818e63f87d1cce1266d71d546083a2c7f348e63e872853a4a326d3aab) (br 87 (br 159 (k 6 17 0x12b32c91a5e49a86618c31f49350c4f194ba3399674bed1b14152d2f3a5f71712350df68fa368bb5c1dcc79db4c8792a24c95a5a7a27dd20b63f926872572a3ebccb4a1f03) (br 148 (k 6 18 0x29f71424e14f45d5b52553656a492d45d4d3b47da2e5d908e11f45d9aa7c2a90a242552e9da34a2c3eced4faca978d29524669a2e879f684b1c4261e24ae348e3e699ae8b9e6e5) (br 170 (k 8 19 0xe928a2f4f206d71d3270b68bcec4a9aea78e94f4b640d276392735cfe8786b9fca7b1d0fde9a424f8747c5e6424a9f2552e9da2553539421c9545e766ba9ef949c4aa7b79288856249e954ea1d5353b43213c4a93b7c954312745a624952e2e94f4d3810c32a8822e2a48f5a56348509419154ba394168f443955f221ce9348a3255db6d0f640c429aef9186e5518a343c7f978f913ce51dd0e7d136525414e5374b52747d0f30d1b51877394c743850656f99e8e574c243ecc331c8b90a6a2147b28e921172131c61c5ef218e4561495c48874f612e1) (br 181 (k 7 17 0x2148b4f423e4e90702b69c212c8432cd781a3e8d875384932adc679a8c4f8ea708aa34a543cd3e4a98e873a4a8a9a0aa5d3b4908aa9e9448f9d4191e6878b70227b81654d245d033e48b3e8a34853d3a6da5344fa8222cf67c83216e047ca824f8f76d18eaba1e69206459f6c61e69f40c81b948b618f945d0322cc73961227c95708a34bdae37) (k 8 18 0x40cf321ea79a4a5a5e749f48da0e819da87a2f6d25ed70773489f1dedac314645d2a3b98ee11da1dd4940cc79ea5b0913641cf347d1b6454626a7298f4b438a36452a174ed26a511d4192da878b4e190863de5094ae7a2552174e0413dc38e9d0a3f3bc08954bce9348e94bcfa21ec345cedb692121c9528d3d4bdc220691c849528d2f6b88198e8fa36c0cf4e54952d84f6434cf31a4839e763ca8f958cfab692f6b8695b58622e87a7c9531dc2495714b50331d17396121e68fa36c8a8c31e9687146c8a5487a9e3e5ae14586b683243c5a70c8484a573d242e9c0f0c47e7627c45cba7b5042e8aa4eb0cf93b42aad274917020c86743cf31645a27b81654d23a52f3e917b6881a472128d2f6b8d725f0f708c0cf52d39613ad))))) (k 8 17 0x6f42d4954d37a5d2567cbb4511871f52b2eb42768851f4a21a63ea565d0c8ef4ac5a1453b811872e8a2174ed144fa174321693b950fa0ef1b8f4612146d554631f4ba2147d2888b7686321c36a4c5b6d1f24593d819de7290f2764a9690376c2435cef27d0fb689f1caae11e5622cf6e110b6393a4ba36698a33a49593b951a42742d909d2359478122e83db4836181029d90a5e74946c3a790b0ba16a9235b0c731a52f254b693ea31467d93892a5b2f0bb3d1ca4b4ed1d4fa6152d61a8c2c9cae984859027c846b2552e6391627484945469f14663a0dc20cb7da5cab827a532b48dde8da8daeab)))))
(br 64 (br 82 (k 7 14 0x11e5bb34799a9668aa23cf3a4924712741941851e291c59a20838a929d5f80a59a8b184d64a9a4698f32a84d5e693afc79adc874ec64a0839916cd0823484227ee29da6892b3493a7559c6810ae2cd6370a0fe4e99a4ba1f4dba89088571b69253beca49d5953d3b0d33ce4e9daa84592ecd1fc4b916109266ae9) (br 78 (k 7 14 0xb711b45ce3728bf29de6879069b08b429d2338851c47b2068599c9f20c16c8b8da7e818fef326a49d35998714d62e92c3d6610b2c9f2254e534a14e92564f9ec3f9c483558458f94fcfef313b7dc3d6ecd0836684182c954354f9c4f313e1c936855f82ac972ca92349f28510ecb1ed4e1643385f1446f428e23db351907322c2c9fce20821889f1c8de6942afd66c304aaaca743cd28c96ee1) (k 8 18 0xab43cb30cd35ce155a1e334e121d6e35ce153a5c3b43092ecd5590e4d93e5994ec713e7f126458be24c8b9da9e3d8e643a4e40d2b3cc7b6b9c212b3b9c69722c6b23c2549322e563a9293e5ca0a6772553ecd0e5478d64a9a47311612afb49d1f46d2ed71164b9aee1558d320e4f90b41dca6b8eaab4d82fd163998e9b23c9325470a5d6e06d69b0c3698ea79a4870aa34b5c9497e4a98ee153840d264a91e4d8b2255e63e49b2561e246859c687b0d412072545d3ecd34d6685))) (br 56 (br 82 (k 6 12 0x11f0d255855d490a1b4d5944aeeb350c68eb4d5b5559092a277a9334755566ae914d595252481555e4b947555952a4ea6b2919a1549ca4acd2761a1cccd4a9a509) (br 78 (k 7 17 0x3e964cd0c3534fa2a9350972ae9a23d3d9aa1a390722d66be46692f335ca1de1a8aa0a85ab2cf4b2c95f20c31f4a2a336c24e913d5f91740d9a12584a76938fabf3352f19ab719a74abdca13cc3334620cd13f2a3e95f4d25699cf5254bdf28692a6924213351ce53d4be6a66a1a34a12e1) (br 62 (k 6 14 0x1853943122a6d0d2b485190e97df469aabe492b8492bb428df2769c34d15e709ae147bd2146d7c8d22ac9f0f966acc21e28be59abaabc4e4ea28924e94a66a1a5ca17559384e9124698a9da95) (k 8 16 0xaadf50d53423ca3a6a1acd066672aacf4e5bea4b091d22fcb72ac8794672abe1227c932a8b32fcb72bcab66944146122abb45356517e5b94759146512c892b497d595991246d9c95549612e11ca18a56859665b8c710e9f22d5e22c8f24aa6c35566913e695272da5d07a948923a4aa5101e8c36d2e92728892411d3810bb590b338d036389211e1e69578af2fce528c416041e6af2dcab3b5f22ca52551a5ae22ef9625791240c6b323cb72fc9728df2453a44e61a4cd0f9e9a59a4f43b45a2e88b392728ae64247399ea1a8ade48a8da116af2a90b291164299a6970a5434c2ca4d5e7487c8d2af4a91e2553e3e45bc24e95189f5f86b28d811f2248b274b343a59a9517c6692a690d2d715e76aaa92c255675)))) (k 8 20 0xc71669f23c63a6c4593663aac4f98e459564dabc4f98e77a9c4fcfe69a36c6aae2cd179989ec261e43e769390e236e54d8e557a744994e0475991e4fc24a726d3a6d1567515e778e53bd56539f431e4e3e90f5792d66a548784ed24b89169a43e2e10f5793b4d1165655d0f15f490ab85aa9de4aa9443e3284895a1a87b348734843cd7a4924411de0251636c244bc5d21c92b34bfa486bd261a369a50a272209250919a5f9a4ea0da6910e3346d21cd29d3e85dcae97a171908b09528aaa724fa1e2cd8e2568aa370f5789f13e95cf5394a50f669a52a29cb72aca307b30e9a76acb3925e8ca16950e63d916668a72dc9521e3fabc5596ec7428da6914628ccb1b52a349d45192a29c95349f4b2e1))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 0 238 (0x18003004000000000000000000000000000, 0x1d4409480410000000000000000000000) :=
(br 97
(br 114 (k 8 16 0x19b2745cbf4745699a9ac853329266a6a566a2629495e445acea9d55852b34d2ce5f99b35949275b6664d6364a5598ba42224e38ecdca7a86296a238d511c653cceb2566525655121e4e53c8728cbf4ee6a2770b18aa89c6aca4f65ba95949c9997e71cd6da0a7a7ac7335242deb2a7d0c5197e5acd6ba5655138e3b1913a5a93238d15489170cb5fd3ca3487520d29d2445d264adca8c5264b5c0933296b39474fbb92953cc5668438f34b484cd93a3b25) (br 129 (k 7 13 0x13749c5aa6a9da7258ca8d3ca5a9e4d9d6a79293590a3b3d1824651717e938d666c953b33147b1a76464a5c954629caf53d6d4ee7a45d6b4ed6d5f93d66b142b28f4ec8725e6e56521539254cccd5652183aec51e6a9d89ed5c974cd3f4ee3a90a4e314a56156d595272cab4a4f355566f0b) (br 89 (k 8 16 0x9722c4d53719b17a7ab2939fc6687f9e85e1fd7f6554466a7a908eb5fd1c22c9b5b9375545bcf5254f9ac5f93d494fe35c545647f9e91d49e9ea4a8646d2722c4a51b4766a7f5266e4d4349969d8c8bf335211fcc259d4723a9f9173750d1935c2c94a328e94a8aa4a52d0b93949554a5b3aba08fb2af64fd8d4f475279a8fb46cbf8b8b92aa854552590b8c5248514f4e9fcc13aca3abe9626aa49834b278790c09e653355267a11742a6a8ab04912e50e455252e4a590a9c2759a4596a19b4924b3d24b8911b7917f1927b394884e94b2938972c5) (br 79 (k 8 17 0x4dc196ca5a98b3d5743f8eb5dc951524a8accc4dd4f858fe5da4b1d14e579c659c539973738c3e8ba439d71924afba588abed075184e9125398abac64e34548e9d725277075f84766e83aaf992ce29aab99d854ecbf62c64cab02b6ca67a4a51d252999232516d1fcc194a668ecf59b3513d57515948eb58e4a16b4b644792a3754545a9825c9636172ab6a7675cf483a8c5aafc629c6cd9ad24276523f93d539074957626afb2fd078a89acddc64fd574ed2785c841acc5cb8fbb79373f929539375d957719358aa6717) (k 8 17 0x2ec4eaeab1a3638f0f532522d4d2a987a42f0f6711594a173f1555c62a3d92225caf2df660d3154a50bce88f2dc7a38d0bc38872dcfe8b1291e53a5a95a528cb38d164f0659a4795b4895e47d5653a4899a45525568ad1fd165905527b154953a5d94642922225255699a4a4895a89bca50b529152ed0b38d16631154953a5190a4895a669595a8224bb839c7151ec91459b44e88ca74eb244c15391914b53d3d435d8bf62890a9cbf718fb17f258a9194de6648537242338fe2ed0ee34583c9174b1c68aa532156462b34db17)))))
(br 98
(br 112 (k 7 13 0x54c4529c592245b9a4af17e99b8ccb0bf2464aaaa2a2ec5190e4959a5fdcc2fee63699a2909192a2a939adb5176b390e5f96966a066a9f15327cbb538ba578bacd5154a89b2bd354e59ab389f95f255f9c71717703) (k 8 20 0x2cc9e946af034ba4a34dc9c07f599ca42a74b5254d2cd05159ae42e74940d46748aa32c8587d45ee6da925c48ab4f17274a53812e6cfb137722f6d66856ce3cfd3d631d389578bf3a4cd16e59ae4cfabe76244c1334b7122b32be4e9f19a2bccd7294f58c9b2e5278b9661360fa8baecb35c8ab4f58ca7ac6af15e459f73b49d3e872667d88fca44fc953d1254fd249eba59a4ec7499ab716ecb38e4e8109528e4e579352cc38c94fb137176697221ce90509232545ee6cd2bc519665395f271f699cec1232566a778922e93a766b11722e3eba59a93a053e8d13e81a924aa6a26e949d3173ec748812865325668a35c8a5af64da16b32bce39383366b4f26b333ec40e9e7dd5676a50de3e96a439172d56e5195e718b56585366ea1c5cfbb6859a7e72a06b527e81cccfb9d94e93))
(br 102 (br 133 (k 6 17 0x26ab51664aa065193e4da6e5d9965b9034ccf440d274a53e9a8b772ccc4fa5272a6a819352653346e7a4f5355bd3c9a9214d56a17e6596a5c96f35395323ec7c72a0690d0cfb) (br 113 (k 6 14 0x28ca9a3a3d91aa794a26d3eb332c27cdb384f2c393a8daec2349b4fae41b73345ce52652ec11b64f9433e8db4c9354751b4853d50df627e4aaf14a4f88ecd49f4c9c2bf) (br 93 (k 6 15 0x4d50336c4de6ab294a6f1379a9f44d64259bec9bc5c8b9294f5351731d9f8b78dad4057e2e525c8a536e3f3557d431b6c19d2b7a794353f0257eee2e4e98e84de53174d4db485c325) (k 8 17 0x3950345d3725c9f28cfb32cdb26e15a4dd8d772fceb929355b67b2923a12652acc75a7c5ccfedb23ae5b285acd45ba6b5d4965223b351728d3054313e909b6759fe7a2cd2136c9a27a4f9033526a2d4873fb6c92c845797ee52b8b72fccb15e5297ee50775796e56b6c23526b33086de2cb349ceb1467597e599b6933585bcd45a9575b97256b6d2116e5295e5fb94eb1f0b772a6a27ea3adc5fcd64a4860e395210fa1729f204e54c8b71e4992e5f7352ba939699a8dbb2c963e40d3504d53ea9d8d7212159aa68193f6374a5209aadc63b1a7d65ca95fbb93f4d50336d296469f2526a81a649abee7a09b729b64fa2eb7304b91ca9aa0650982cb1ca81a2e4fafe669d)))) (br 101 (k 8 16 0x3949f26edb48412a90c1c71d9c974f851e9eca9a5811353969e45db56e1449dd0cbf1f53227cdb2dd21acabc394db20e1b88e4c8ee4ba7d5e911ca81a6a2b64224aaf6d8a742caf5bc9c5d95e6d96e2728ca4cb75a93229c9f2bd8240d2156c74a595a4a8af09d25d1d5b93252d829559e6a1294acd6922bcad5f84bab4af2fc3ed2748d1f4eadd156d8af2ee062dc92ab642e108fa7e7e24b4b59c27d3abf4f4b59a89d1176b13b252b64248d4b4fd273854726606eb) (br 95 (br 92 (k 7 16 0x85dc470d74591c62bb4f5b4e12a2a79333b8fa6623eb39374f3ae4a27b756f4b58ea2b3526b4928e8aa66acc5c13ab529c9ac95174fc8426e9f9988ca7e7a47521858b3031260ceb53053e48885245324d53a4549d4d92545d6edb) (k 8 15 0x16e3d93eb51155ab045b92f332642266aa689a96f1f50d07aead628e5bc7e9e999034ca943daa66d93240c2ed1b34a94265667b1328bb6e9eaf10a72a66395034854e2ce4a2ea7295ea8c645b94ad4b128926a90ce56a16ab340c9f4c8819669907d85a2ab51caa70fb336090336d2156c745ba16294b54f49d2dc539762d49929e3e29e0e2d55d9e91f92a7e6a2d52513aa7a4a9f2dc8ca4a2763e8aa656614ea52dcad2ef2590852c95214d53d42c998184d67a8c9354663eb512e56c94996dbac2994e609220fa8acd52a26ac14c88a9322ee7e9f5a95a4dd43454568ef258b885a94b5909172647d4945551f498972b5768aad5b6e1)) (k 8 19 0x1174955ea124a2673723f2550b842cd428fbac9125459a4a71a6e4ddc29d24a7092522d0e53c49a3b254ce6eaba2eb916e59ad49e93e81a2e0eb26e9ec3a673513657b9499a2b175b8b710e579727591d2e56e3acb94fa9c4389b3acaf4f9fc758fb8ea4c4aa7566255570a74cd3f35247032cc709d7175d8598a32bdca9945c22aa78bb85c627c9b9062d4932b4bb8f9c67db852715a4dc748fa668a9765bae44c96eeb1068b9365989d454bb4f9c6871f45989ac7d153b9c64d8e322c999ea2e4ed3f4f54d455172771d7dabc3ed157095e4ccb52ccfb8ea4e976db04a5))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 0 238 (0x10003004000800000000000000000000000, 0x81d4409480410000000000000000000000) :=
(br 139
(br 137 (k 7 15 0x66a9ea9ce403f575772918a7096f1f51c8fa5e72a0a5757282c39379485ee9a94acabb62cb42e64aa0a5a4952118ce11564bade3e384b7a38a3aec9b2ad8b3f282968bb2bd8a1c2bba384ad0c8caeca38c357b14e12de534b0bb5ae72a7a56a0a8e90a6ee3) (br 167 (k 7 17 0x1418fce5152b626a5cb6cb73863e26e2a56c9b62cfc46543579c2384b98a94e0b5618aaaf62d2c4894a4d8c518c9b4f83147d4896a4d94a56cfcabcb4791664d95ac170860aace12955e244b55caec456565d85dd1ce39b870d1d6586c6c236c32b6539769f2ad8b03) (br 112 (k 8 22 0x2533f34d3355d1b11b4a52db2899a98773dabc5ab0c579a68db5c2ee7296a6e314bba591543454d771f9f89fd750d4b667771479aa42929196252996979aa9394dd3f4ceefc725296a569ba6a5968e4ce86a5aaa22b4b5ec8fcfc96cceefbd2d2aa93f4cc9fa5a99a6fad25a5d1d45d9c68fa1c991c699b5a6921a99a2a9694a2112a4c94a45bb8b3618bb34c974fecc2e5199aa4a90a5a2565227f552532d49515bbea422b69224b94666a92a42297199695d9485dce4d34b45ae3e86cfd3718a5dd2c9ccceef9f296ae92dadaaea3aaa1774b4cc99cdc8fcfeef95137608c14b44b26d762ca9accd4747d156997734d4b57a378b2969f92baea5a8692b16b292e5214b62b591195d84a9b75752d5e2ed474a51569937436376d) (k 8 21 0x17657b6d0d27c99c0c71a3e27452aec60b15362823da4ca52655e5b44cce32ecc5b6d044da7f6623e95d750d4b54d1654d53a4d8723098aa39762ed1b718bb34d338fa536dcf9412f76525b8909d63559349d2a4881949736dca88fa5671a535d4b50d5345d95e8181c4e94e9224a9a47b4a4b9498693a5291d27b5293334d6e4c9034fdb7165752d4354d099b49d213a48cd5855c98a574af4b51b94db7022da4eccd652db290aa4a502c547ce32528f9c6870813057647da6315369f23e71a66eecd18a949c60b55952d4eccc4c85aa04b33957f4fd3b2917d295224cd03408592052d38b145f657150205563b9fc5596c976be66e3acb0c1b73f3f95e22b2b1ad6b13e9b698c581a3613eb5936d32bc62a2b1b40edad7))))
(br 131
(br 114 (k 5 11 0x295d29ca9333069578f64f99a25b335293325d6f3b266a0d6492c4ca7) (br 129 (k 7 14 0x2a2a0cec18655ccdd6ac89acce765644d6673b278b20eb4ed3999cd4566669dc653e3352a9d052ccc26e669f7595e3ad86a712ab29775653b4dd3f4f892ced2655aec9d844cac91205865a94e16b3b35e324ee4ac5) (br 79 (k 8 18 0x4ed2b1265393b4e87330cd71124ea173b4b81ad4939ceccf330c513a44a5e677b09da4dc24ed7218ae12e4e643936618c5669ae27449a5eb289cfc70ab266d2c4eece9b93725ea6bb8e121ac5ab8c51ae9342f0e2750b316f667d8b5dd5922b3b44e96a31515a91f10b3f4352123e2d48544e7e4316a6095a21ab52647d3a95e16244c144889c2d5f2dc554e28c8c65b8959d91fb693347f173511999a7e92a3f0d0fa19cde61c84664959acad3a4d490a6b332171f1c24dcad4eeb13532d0d3e90d5a94d4f44566a4a891b8ad49fa2b2550494a5aa0a6692d749ad248fa4b0d9d935266a5bac8fae45ab3521c5aee19aa4cccb93ad21506da4cceb48541436b23ad3753a26bb) (br 134 (k 8 20 0x3acc534caf26a9d93b8fa724ce4292d4c4e98a858991e5593a5032b10b314bb2be762edd630eb33f23e5393a62a165d95122461a74930a538585264b730d412d5d669c2c95ab261a9c69b14bb408ecb28ea6293a1d48919a61a749329cc52ed02450a7529264c90b184391d489186a724c61a74c514abb4093c5558248935215554e98a13b3329d412652a5c964859124993a6098a538a515d415d9332654129d2a63) (k 8 16 0x14f891d65799a6b8a7b6d9475a770b504ba88724ca5bbb12a0a172b2963049d99d4c5066b49276a0a573f1d66995e1e4692943a5591a53a3c8cd69a06a614a4e99a5aa0656255415644ac4e7e504b529c5290a4892a5d9134e9256696a811d8d72d5130eb5651335d02a515a5ab844eb0c932e48a2949315d4954aa08b566a266b8ad7089d619268127830dd657a269d26a61b34b92c84494e5da9453a82951596194a4992a8995e9d10270a4a3e986cd2e4c721)))))
(br 107
(k 8 19 0x2541a56adb27c529325b8916d89f31a42a64529827d0916dad51208934d4a5196a5b9570d2ccdb268db1323e96a892b90d2541a54a5bacc4c95a55b6cc21464b9570d2ccdb27cd6254db27ceb1f0994b8e6265252cc632555e51881494996989b937030733789b3e84329a7c92a044b8fedb146959993349652931b6136db5a93e5992a26b1f4ad336089f5cc54334af4954a156529f5331bcb54a8a534d021c52d30491256608e6d325a69982a34f9334943e96a92a7c232735aa044f94a4b49146d46c314692a4e06c5)
(br 143
(br 79 (k 8 16 0x2eec3a5c70a261c38b6cd7713d6cee6bdab68ad3d135dd5c16a3ea1ca8a4b3729ca787d43a2757485776f07d2d447ab83891eb51f50e44e6e10e25676bba26b511385a6a5bd049da27252269da652f3f0569ce3a176488d6569cdc218a732dd9a0ad7099a5b9cf1613a60ae481244a5314cd191ab94eaeaee9e1c7672de764ac958f67327e1accb5b959c393f306cf3b4bccc53d35334c52de662ee974cd4fb78b7474cdaba26a31c2528f6264e1bb8738e87d1bc991ee76d3090c2c464fa5a932264b5b292a9d1324aa26ce5d8890fabb2cc254e28c9a69dab8a8a728aad45ad04994950e5049dc944ead4cca723da652e1824521d2127499a529ea7243c64d342d4eeb) (br 89 (k 7 10 0x8751c971265293224cdb385761fce12dd2e51d5c2d5264e91d53c55c4cfe4d4e11fcc5578a514a48a1d3719c975dcfc24c995787d2d59a2d5c22d541266271b03f9a45ac2d1d52a826d9561c51927ea8c2d3945532eb) (br 114 (k 6 11 0xb54cc5694acd0972967653abc538539035152c74b3aaea394f4f2a224e863198b1316ab2a268e94e1ed1d29d4a8710e3da262d63adb1336057753d2566a3ab7) (br 109 (k 7 12 0xaf29c5794e3c90aad16e53b4c5395a912542b55e488f23fa64568bb1fd2a3ad320fe70a5499338952666e326af3ad3346d4e1cd6eb507d24d412d4bb4a8e134d5a5b9561fd3319cd33acaf4cb043f8c638869a64872dd4f5c8874dcb79d834a9c812ac0d2b2d0cc63fa1dd655c874dc39a365cade269d) (br 74 (k 7 14 0x3acbb1419ac6c9aa828ed5c53d3b275419accc9ea6b15099aca9ecd59a505594ed5e4d5d689d748d93b99d4c9aaae99aba8ad24bba3aa0a163ad1d1228acee6b3f16a4c94e1333fababa5dc7b26b41476722bb652247531537276670d0eb998cda094e2256b21) (k 8 20 0x92a94898a575a7452a4acd09d94912b5156294e1958a5264893044cad4c52767e1d29c91d42d123c8d2a517766a6499abaa0a4a53932b91325b8f24990b52a742aaca2750a32b049294ec53b91b26669d4d2b14a4996e559324ecfc15e7b5293329d56498e111c9b9fd325b9dc4e5051d14a5395670933534ac6098a4ecfc42cb73854a2dca51e4934e9252657219582629dc6216a69a94bb2dc932aca32748ea9c99a4a24cb7378eb42d1b5387f236e12dd0b4c9dc762eea0a3b6714a89a3a29dc24cd4c4754a499c32b089529264c93b3f09d4650b1267f3154a29dc226b1942d3214f1b42d6e772288ca163f98aa53843fa16992424eaac42c4734cc56c479528a755932294a770a049e2744ea64910a8a72854cb342a8ea42ae4c52c899a4a53a947b21cc5151274d31e54a53a0475a729f95e9914a5395ee12dcc70d))))))
(br 163 (k 7 13 0x435664aace3866a95a4230d4172c6c5a8a36194e18653a8d21c3ad64acb346cfe928a7495774b0e12554f86a4229e8db0cb772ccc4edcad3242968c334cbb951315a361a835912e69ceceb9589dc352b99886cee361c2bb3142d5419097675c2e273f) (br 167 (k 8 16 0x95986c51770b25685a064ad1b40c95a068dc2f0e8710d99a76818a8aed1b316264ce575722a758c58da062751531666267033ae17671365293e4a9b686a161d29d42dd6436363150b89adc4a4abb8e562b659cd50d858c5a7ce91362d8f65969685c3432c9b6193e52a3ae536e66314434b38598a7f9f83bb463147f59c345993639cfd2b18a99b94db8d9532969fc2c9f9826697256ccc9f96653c6c4ce1a9ab84db5d89b1fca70a726d8666ccca8a668dc2c5c9b6bb19a5294e334b514642a74a513e912047f13eb323c9b236259dca761b160737) (br 171 (k 7 16 0x70b6ceb30e86b0aceada93331d6a4c6d3b11554756199acb0d773ae66ad9158ecac1771d2cf3b9998b0d286242b5505764ad8b13226629137195156d415ad769494e29caaada9aca4539873d14ee3958a0cecbb29c8d94ec55b6061264c96e4fb0227cb7c58b725d36cd1ca9fa4281b02c33164d93dcd89bdfaa6436ca61b8495a9627cdb39bb65db8e54d2b394b7c58a746c972ed3661c766737) (br 175 (k 7 14 0x2672b44c859259ea2a50d5b4ee664ac5dc4f0e9724aa1a564e890a370d50c4bcac778592b525258a95962899cad49496e247499a728ed64eb9ed9c2cf3d4354399a26b72663ead64c9334b519486b22564b61a4aa42b6ab33346dc2102959652253e4a9ca39577334f45de7e9690d8dc2ce38e91b5ad254b5219d8b546d415ae2737) (br 179 (k 7 14 0x90c95c24f521ac8c13963b3342c70a3a21aa3858e11cb1d99d2c19ac34cca7b690b4ce3a42e771b133486b23152b4952156e770308a98b7730e66858c38d824586b5abaa0cac6953d95acb3348515ac85dd5b30e6643c9485a528acac90a670d9d8618b530e369996981c2ca0c563a2569eccc4cd2186ae2a18619ec2dd73f) (br 183 (k 7 14 0x4ad494954344c2769f50e6685a5689a5c4a533316569db2e1a72b65e168190b316277708ec950d4f57750e668dadc959c694a424b52b48495a824cdb59a565722569aa7c535694fd43526670d23695236db7082f85fc593661ccc3953f36e6643aecbcaaaa1b8c4f92a9aa570b8e89eaa3034a486a6aa4a830b2432b9d886a42b55ac8db0e2737) (br 187 (k 7 12 0x2ed0b34c3e9324352136c5bb963a5c89f6193d62cd32549292b0d16adb485c21868eb94db486b333062b0d7f2e6b2546770313b629838a862aa3251d33d2b24a9b672d0cb59966d96554e3b3705ab858b2b9989da668ec3494cdc61a6669cae162568ea930b34c99a169bd44c58185ca83254e537286a89773d12b5aaba4ad870b316273f) (k 8 16 0x42d03216eb2168aaca92c7481d642ee171311542d2b1864fcce3a46dc22072542d734ae762429593f0b4f6269721a8e9254f50d4755999886cce768d82d6430b31626b70e999af2b4a72b5a52a09321cb334ac99cb52127e59a929594b4b519486061ca62cb53f5953d99890ccdc6c3ac84ae969ca7e99a43595c869a7f2b46c2b6b5a7d533992136ca9ad69f4d92161ccc25b0d486678b2564fcdb2552199d65c20e6e3b164d85ba867316f8b30ca1a1a9b53ccc50d6b2867313e9b99aec4f8c316b3f46ca6cce1a4cd3f959670b1558d97650e66e38e89693d90c0c85ad692d2c61e96b5c6e7646c972ec2ed2d4ae1646ea2242c39ecfe2737))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closedC4_3 : ClosedState 0 238 (0x10003004000000000000000000000000000, 0x81d4409480c10000000000000000000000) :=
(br 107
(br 98
(br 129 (k 6 13 0xb52bc4954a0e222d1e2fcdc4716d862bd266257330d3ea309f3054e4d89f30d6a57c4596a60a7d466b0694cc96cf4894f91a4994a950910fa50922b94f8b540857ae51a1a54acd) (br 139 (k 6 14 0x11b4cd270915793f3fa6693d644896a8da4f75133a4af21332d542690e434b04919c88d1fcb72bd49244b216e8b46cd32bd7249d332d652cd1367d99a5588f1fe361b49159da68715b2ae7e4a64f13) (br 134 (k 6 15 0x14f99ac657aae8da7255d2d4e6eac88af23c7704aa5c1a8c1d539384a52452d51d642771b4cd1fa4a72a0a5aaca5446d2d564d2204912ca7224cb524572cd11f48d2d4491bb991b55e5713) (k 8 20 0x77ba99b1f50c4cf763ef1e43c1c94cdc99a533d11f5190e4953766a7a0b53050261d64b90fe69a1c1fe7a6b26e9ea3e2e64acd15e04a731fd6a3ea547d98692c4e7e24b272bc3349599a26939a66255f3fb397521c949729cb353d0b53fa4e2d4491b53324541459a657cfea61031f4f4fb4cc5790e35a4e0d340ae73d668af4acfe929f1468999a234a530c668f61558957a7c4f51549572148725353d9c98594a339922857a3e4fab2a313f3d24acda481129f466eab3a8c9493ecd4f66a2bc57d1f5cd4699aacc30374fd2944f323d85557a7cb234d1b4cc27d473d0c32ca929fd649f9ac51a368725a99a36cd15e51a3713318c31bc51ace66a263da7cda13ea30a34f9ac4fb34873b88b46c5a91216b3f55e533d156608cb5ab35134095726b1b23f274fd33236a0a673d13e27f1e229593890f152b29ccb52b2b))))
(br 138
(br 92 (k 7 14 0x873a444926618a353c874fcac4fd3e43849a7d4624ca774cd4a0a3a3d90e5051d559861f7352dd3e24ca7225c32109374849aacb727cc33864224c9f4389f358386428b538bb9864f9c32144c5c27cb728e3e4fca3ad845a7ca399856a7c91218a32688b2bceb28c51c9d172b845a7cab3588b244a311aaf538af30448ccc9aaa2eb28d26db2ae7088d3854eb3) (k 8 17 0x4f53e90ab4ab36c28275476426d92157857a3b212148750946b715e5bacc476425188b28d42c30a72347728d86242c35695e59a44568a128d6e59a541edb613653902508a74f84f752894a9a43894359384b4ab31d5b8488c2e908b90a2e8961ad421e564a8a3599b68b83ea8c93d5d330fa3a94e49a48599437b28d33cc85228ca11c8aca1c6b15e4d926db348384110e72222e751754269693593c83e92bacada2d4d349c48e11245536cb345c142191a659ac8fab6d26f21f6db28c348dbb68fb4907d2d4fb6da2f79448fb28c8ba5659d647db6e52c1))
(br 83
(br 143 (k 6 16 0xad2acaf10eb505a9464563d3721db65046d9088b2be2e3851986887484a3598912653eb9089458db25521296364cd6346c8b51adc5695e2425b9d251a2d72d327a24d46c1) (br 148 (k 5 11 0xb50671fc8b5451b5a946b71215b95ed312e59946c326a30c9f95a2ec1) (br 158 (k 6 11 0x4a9b69b90322cdb3fdbc16b3781860b4ceb95a469f0b581a6a6da3caf26e5995795a8691d7c16b03486de4791b57abf472362e4e123499a7cc3819234ccb732db64cd474de6b4f) (k 8 15 0x10e8b2548129a3066e90ccc74ace908723a5371d34d48667a1116409b648490ccf424d34234333af85a9967563d1e0c13aac733a795f83139b3a4232dd2272a4c84a31866596ae916adb9995f53c5fd1ea7cccafc1a24908b516aa5496be4f8459677f2bc46d7e8f8d08b254b3bf8eb49e9e2955eaf8db2549092a6da2f5f2426d92a9f2064f9b74f99de45a92b32d6b1b60649d21408a9af359458c1294ab2dcb54a8afa9e3793eb934c11aae81ad45ab2c8193ec32b2c199dbc49eb2b389574895206a35649f1224b9965ab6e676508b9b75f23c6da7e6e27eaea788ddfd2b2bc8dd3d5fa3d6c2d5b681afe4f82dd6681a8c86d6459ba68f51))))
(br 143
(br 68 (k 7 14 0x28d412b424c995788b45caf4f92e5091345d5a1047d51b048ba826095ed324414b354353e5544ca6f356d90e15edb2664ca7e7a435418989ad06424848744e2eb912e2a84c95e4092a509a434874a54ab81294a1c756e26487116ab294af25d72b512a4f9d2898ad2ac912bdb62d642cb) (br 58 (k 7 14 0xad0952b5168d8a16dadc2855e56b2c27ca325ce118499418db46d423e996b5045cfd3e2665622c7d2d4994cdb68bb0416c7121e562dccb86892badb60b6759a6af2ac55b2cb72e4919faae304cd28c86adcab10db2a6ab92966613eb92ac50ade4293) (br 53 (k 6 16 0xa5182b30a360ad44c96acb34c65a4e4cd3f45a36609a651adc45c4b8f24894645a7cdb5c9564a99622ca35b8eb22d661b68515495608b92ac952cd4a93) (br 48 (k 6 11 0x32c46abc5792e992b45ab84116b3264d328cad2d59aa50a32dea1a85b628469908a3599338badc2acb7658b32bcad66856a145519651a66956094a93) (br 43 (k 6 11 0x49d3e8dad4669825a9a63d932af28c4a9225095a5a9c265acc4a96a34d4256932b70ad304cb7594645da626acd30457b4cb79f93d4a6422acb732cc12566693) (br 38 (k 5 10 0x304d30b345a362d4b3285b6b7166cb25c4352112169c5cdb5c9352aecd599965b98293) (br 33 (k 7 12 0x609968dad4a30b54fabaa3932af13e70a42ad0cb4f9c243acc2bc87254a3265b62d5964f5294588b2b4b5504698dadc948f669a9422f3f55d3322eca2155d49535194a5a889aacb3324325575419e96566c9f1ee5293) (k 8 16 0xad4c926cd67c86d642e61ae91732e61b1329e95a324d52546526db12655656a9a929a8b92d4cb869662d4936d8bc5a91b5795a495661a73f55c4bccd264355d54d494d42d4ab4f8db2b0feb30fe5ab6ea2264793a519099a8a4d21d088d95adb54d1743486d471a1730d1655d54d492cc5ab6c8ba1a4cd2765bc8945b8af658af28d820f6489d2a1194955a8eb1cd2b4855a22d41494b55995d4d5514854112b3310a409225095b251669949cf42dcc14593f4862e4c94a183352949aad4a89a68c95d45e6b65113565825b9a7550a1ad67e9ca433d3f8cd2d4b734e4b291462448d2647757850b048d3856645d5a15e469464cb6c5ab2d1b5b885155550555c99657956598cb350774f4db5c96e568ad59c952639))))))))
(k 8 15 0x334d34c94650adc22d6eab116b58908f28b36cde36efe2de7e34d1e2449715132a5648c944b947354fae42659a36d212555a55b2c6d86d99aad2e50a2144a36c8a518aa4dd7958d954a94d9ab0422c774fc8f27d72a508b28d6e558cd5789fab4ab659355545513e468f64ca55822bd6652825a9559d1357b04708faa30ca4692a4cadcab0aa32b0c2a8b74aab413ec35188f27da627d5ea52aac6ae24d6ca9e8554d255e257759445cd2c3ca88ccd57d5953dc08fa4d51759489946c352ad51329)))))
(br 131
(br 97
(br 79 (k 8 18 0x1475b1ad3312739921245334f5161073349d3b11dd65196529e475fd12594472677f0ca2a88ebfa24af0b122609464f517484e944c548b91735929b293da88eb28d03ad86b1475b8a93d23c7d434cd1254d7328bc843591ea3998fb4d5675752b4344ad5749f332185a744ee6a39aa695889a328aa5a95a1b0b58d16ad95b8189591693a06cd9992740d6754c99c347d90323cad463ed5ec512581aaea4a6a9093517229652c0a6e96ba42d4511f65296b3521156eb252aaa2a90d667e29f3f4d4cd28d5926f2199863d4635e1c9713774929aca7b7f2be76266cd21c5ba6b218b8314b74f55192a5b3f48626bb08bb355924b2199921b1890aec97ab95ee312b9e8bb4392727a8bc0cbb908eb49dd2a7) (br 87 (k 6 10 0x2eca7226ad9355da2a628a9c854f1738c1a74753912244b56293f4ed215dc0c1bc3316cab51d8a3162a48576485c68b) (k 8 17 0x10e44845a752e2ddc628d4f2116329e66699d70d0a7a3a4e9998a45c0c21d3a4498a113168bbcc8c25f908bb4cd151ac9997cc58b8893a48786a061729d22489aecc54d42ed0f0d45c4598d031f84b8c3211ac1ae170d40cc53789da2643aecc53b84da74bb2c6709d637a246287f170bb07e4237a2c486b29dc356f3f266b38e3c3933a3a2642e4e9b8bb38d1349d373b93d45493a2a5d98452a767e2433350c99d1d372433f8682ec8baca273f0bb3167f630bb316b231e8ca5d37b1ccceb8b84bccc5aa4abb146c526e93a9e062eca72241a5874ea2c7b22a7738c74a32909c70d1a628d8a5d92753c0f3e38cbb16356666898e32ae4ea3a6e8b1764ecfc22e6675c5c5d9a67594628d170d22e9fa6693c0ede8f2eab3ab27494e43866a26bb3ae2e554b526c22d46c52243cae69d1d29e956a71515da1e074f)))
(br 105 (k 8 16 0x872dc8f14b212ca5298b0d40c4d83d91a4daad1e22e47a4aab439322ca46a179f21c5da1686e2d6e09972a1ab7bb887274117331bd2572a2eb72650b316c6cd156818bb315caaf0b73345ca94af908b7334c572a072711f538a514e4790eb932ccd2be4229caf52c87296b7304cd8b866ccc60c2e1a1726091ea781b8423c479259f94356d3f51ebeb7334cb2be4224274a96a72bc8aaa69f93f99a52b7304cd8b96f23ca12e53f59d4b2accd32cc1242518da6699660c7c5c99a60c2e1aeb) (br 101 (br 79 (k 7 16 0x4a5152ec9fb0eb1c7d230a72ad0e3e92212e56c7d514a4c557c9c2455f3b24e2447d932af4a89125c9293231516179c6af40d0e2dcf22bcad90b845d9034a43289e95cfcbb3f899248c536903c6836a2c33b0b251c699b48515644ca532d1f66639525908e324a45aecc548b345da4e859279f92990a571309d2856e3e8c1274915388fa668b4549929d5a2431f4544ca755e1427d5043ea74c129d76eb) (k 8 18 0x2168a91271a5dca4aa06ad2749b2d447d1572a1a81abc9ea9c2a695dbc7757c72cfd0325429d2b1f93887a783ba074f0994a8ee81c9d5e18b3f2554b2be26ab04ea9c81a5d56206a760903568fb264ab14e928ef2b4849fa430d40d5ee10b57589f9d697899c253a4c24a814ea828591a669422531326caf3356a54d9542d41234758a17084f66a833519b490ca90a833f4a85db34af15ee114eeb8684fd1f43c9c3f96a90abc5b6669290b4cb35cab7)) (br 98 (k 8 17 0x1277094a8b24e4fcfe9f13ea312a438fe51a7f0d10e3f9460e73349c99a2ca34959ae513e9f8cd294e124cfe2d84da2e671713e5b91e9f933494b75281169f2dca596aa29ed64244c14f94a2d56f39027e5b355652a91ae2819cae924a4b4815b4a13066a204c18bca59a4cc51ab266c34a70b9b0a9f234a513d4f8fd47a7892a669f9dcd4669467494f0309f66c5d724953716e13955cd61fd95294fc5c27e2e5aa4ae589aec2ac4fbed76538e527e51c35351594aa96669d239626bbc48b4aae48a7c751ec870954f53e3da8289aac86a06a513ea9a1a3a5cab72a88d294ab18c9328c91a0653d1355aee8eaf1395a59a5c9c22be762be4e334af4cca315e519394959a89aac932ddca2eca79f692abc99b84cd86844d3e4cc7752972bb2de2ee3) (br 93 (k 8 15 0x9f2ae9eaf21a8195629d3eeb0a39aa2ab91558b9772349f72c4c4795e0afa7b02b6cd47fc48ae1feca1ca5aa1e161f4a111eb6a1a509545447d508b54a9fc99916284b927a955ac2c2e8ea40a6d3e2556539452e2e72a074f1ca81e2c4abad130e54d62e6bc91928754a4fa45a7d1a42c7b254545429f08d4aabc8726cad5288d304b509f4689f4850d1cada749025aa3c3889d5953d13a9ece490da5491165aca49e2ca85cccfb2d5d2952b56ecd) (k 8 14 0x4f90e3f8c30b4a49d0a32648b2d53e8ba065384ac7ca757b043ca964aa2628c7595e13a571149f70a566a21c9b252eb1d6b944e2e1465cccd0b47e1a14e4da2a99c9d4b28caf728e52555317269243771362c972459028d14645a7c459f65594627e8b116ab3ecfe434e94d4eb1f2433d09b255354853b2925a8f91f4cd2d4f84fcccb53ecb99092d4861a4cd5d47d4f72c2d9ab722e4c8f224ae522c96c3492957212ae9f578e124ca5a66939274cd564994ee519a4e9425594f0d22717608af3850d45d135b88bb3572e3))))))
(br 139
(br 87
(br 98 (k 8 15 0x254e933469cad4347c96a3e47e7f1311311f432defb4ad8629681b0eb648d2b0e9c2ae27292b292aa364ae8e2ec4e6aa92954d327292a6b6351e3f7b23649ce1334ff8d12b3ed1f668b327dd20b32d434e5898ab46c9326c3b93653aec24acd2b572868a9f68f895a5a9ab0c4ad8693a34931279aa95d224ab322d2d1870d396262952a9109149894a2b8947d3e2deada2b8967d4746d6e2cd2b335133ed86b5) (k 8 16 0xa592ec32d4b934c898a1c941fdb666a428dcfcaf936b6ab28ccb42bea750cb36d98666a4335adaec5994e2cc8739521113484ee50d2b72916890e522d127f24272a9d861f689b05762256515a89a32bb6d8529cb134ad25256932ed9a4ad431766dbeda72914b3ec7dc845694253ba5865c943186fb6992d1b661cad831513f454aaaea32569671c256b6c9cd65130b5a79c31560848ae4e93ada6282a4a6a7f1651d70aa78ca492d4614ee2ba9a9d5292769e95ce41d70a56c859b1f))
(br 83 (k 8 17 0x13ee13ac7589bd7e66a3875b6c56c84e98fae4a590e384386bf631734f2b653e4a8fbadb6bb24e5b927699762ec5da1c9570b1420687aca9e75851d8343cad43938959d727ba8b1a7d5f22b4f2bea7bad27a585dbad274ab042050d40eb275a4e3ec818e6758fe9390d4649f4b484871d64bba51e20693a6f593a6fe3ec1ae56598bb9b9f60d72b3ec9f4b5d43cd9c3ad27949764acfb8a9c6871c64ce6e7dc848aba499a0659dd7af2ce99dfd3e12594a2b4b4dc2ee9681a1d6724e75ba69ec3) (br 75 (k 8 16 0x2312c9fc4c9121ceb09b24d6e4ac9f93a3b8fe7595a95c7d666d852d94751345cab452a6d762c643a264daed2722656936ab1394b6ae93a36b32e5c6cd2c65b88323e8aacc9f2edc21768ab8536334b55c93713f394fe2645444d565b966e393b045d95a6088ac848ad65722571f4a4bb26d9a1211b63eaf912b926d292ddd693b4c74a2612771a66948fe4eb34e944d1e26ee518c8112792a6e7d9d289a3ede4dcbb176e3455334f833496c4eb6a3aed154ce7ec3) (br 71 (k 7 17 0x30cb338c1f69d94a2a7183fcdd0d50c494693a53b2947d9ab72e450913226a1274b54f89d29e71a343a93a949c6e12529b13a4d96a56add9abb0added8d2d45aca49fc7d155da664ce06938bb4cd2740d562ed27599c62d51f1867f16a2d9373f11693ccc2d47f8992a66a66bb12a71c6d6ec5046adaeb509c247d2966972db) (br 67 (k 7 13 0x49cd33aca39c62469b28e8a87e249dc7f5dd3c3f9265da8e8acfc5da2a419c76f1162d8d66d8cd294e1455771f07f1cc4da2ceb6181de6e9b06762bed762eceb598c33052722ceb2ee2a232bb17675ace3e2549d334770fdc63ecbb69a7d03) (br 63 (k 8 19 0x9fa3e2cd1f1cc6b26d76cd16639936c102947d245124da32c523ec15dc4c8ac9c8fa2a81976ab11f5995a999768abac40ca7a6f3f6ac72a079763448de56f1139fd6d8a758959f69bca53a1dc6b3ec7da6d7652c75ba5218aa66c309ba82abc4c9ca6e90a66cd5d98656966e318621b3347d9a75b4c226c12ec5db6dc2938bb214c12d4b324e899c68d9f69d26586113564e962a74b518670aed4a30da60ab62ab773226ad53d430e689a9f1f3ec51d5b485299faae93acd9a44d154cdd6b7) (br 59 (k 7 16 0xd317d5949d132b6314b930d599ba4e89cfc1f6aa93c6f5d875aee8e8a98b4f13f6694a27f6554dc2a7a271f02da6e5b8b7899334a536cd3ed762ed563ac4d59abb47d668a847d9a4aaed27628b291294a66bb45474b158619a90aed4b4ac6692275c7cfb69830d23abb0ebb19dc69f) (k 8 16 0x1cceb34c4555b4d8e6719472fd3ca789b2ee6e0f906898b1b34e13ad2753cc304daeeb6a3c4c9f3f07366a9e4ccbb54dc289c7c4cd6e8f91326c951259489ba7a3ecd5d866aed1f59a2a1268fa668b14f46494aae9b898d612337495131369bd3d1f66aec66aac709133346b5da4eb36288aa2c733ac4853b5b035d2ccd959373340c4ad634fd1545ab699a06c5242485f622d291375b89aed864ad1f1c2fb69826d9a26f1362aec3357662a2dc69f0eb6089b2ed9a2668b226bb629a613955d3f5da4f1340ce905f2ce9e25281aecb32ad36568bb71b3426cad6692ac134d3e6f))))))))
(br 143
(br 91
(br 98 (k 7 13 0x3a4cd4f49e99b254cc4cd9a5195e2d4a78823ba7acd294af2664fb852b3515e335765185cd04a34589cc4ccd5a94e2273f9285cb34a399c341b5162d8feab92593946b30af4a9461948b185334959ae5) (br 102 (k 8 16 0x3913490ac672a3a869d4931295a9320fe5d96a4994d1e7d8299fc93418fb495662d5253eca0acc825cdcca0a923ed254cc4c916929f773cd87f2eca20fe990fe51c9459a92fb4cd264850dac85126759266518fe93dd89ad049fa4293c94fb4cd59d484c9fc9314a8f2cc5055d3ab42bca570a772522673f4f8e916b294e4b99084ccfe9515ecb20cb92edb64fd2559cf48d85cd97cf95bb49895cef73f1675728c8599655c9c41cccfe0df3f58d270e75746c72a6a8dccc4aa8d3a2664596a7da54cb5dd3c9e9b659a42141aea64794a521525ca166909fc932ee4a36e3aad) (k 8 15 0xb508f4e92a4f8872355a50c4c53a4a2856a56b8492916af0aa36cd2ac85dd3d418e845a4e5db6c4c8d30d2ce2612a5f38cfb1f64c912772ba5a9f6a110e8357a66266a790f352665a9f641b6c9994f0d11ba794e7dacdc2c111d554aec55b6266db22ca79a91b16c8b1b4a35991328e1ab929415b2128e762824c9f73b57a3a4f433a864eab22b51993a3adb2330d5c87da6692b6d352666b2b30d2669295a52c85c2d312a599ca418992cd2e45856c84b513fbd8dbb496b4f2425ac9d5e2d4af2b63a16a4c9425690d39cfc4964259d8d27898999f69d0a73ed3a57a546d92a9916690ab5c2cb)))
(br 83 (k 8 17 0x21c9e9129d26647a84ad16a5689ab848d4ebac348eb5095b1d2364a95a43abc15a5ac9d2236c991ccab4384e933271cc9722cad708e15d8db2655e09f2653a37acc27aecad2d5d6cb08723cad709154951a53d3d4de6a21cb34de32b9294275c25694a578ab11922a82938d21a4914689ede4914dd2655b6c4695652c8428e568cc3572143211e4eb474e92ecaf65b4c2cdd645a36578e13acaf2ed2a2e5292728dacd2b9e88e8eaa39572bac89951b041232746caf294bb4a8a49a7271c25cc5565436b22e67a74946c5) (br 75 (k 7 20 0x708f2568e160a4c4a9ca598e5aba425c922e30ab294932b59a48aeceb132245ca59b2cd30e121ceb04cdbd591f4eb4e92271abd9632c65ab4eb5594a51892a747f24c38e4aa0b35665a88d24495614e3464468fe4587f2ac959e933274ab3b88b4cdc6cd5d9355d422d94652d5724cc3f926b30ce8a966ab96aaf266899f645aed8233465926af294ab0774f4cb6694abb28c66b05a69f) (br 71 (k 6 12 0xbb669a6629dc4fd335d84eaeca3294c5699964fd67370b53ed762d67e75a1c69997271a6264cd2ccbb314ee0b690946cd2d472966cb3150e236b32eccb34e8e13255b2cb934e4eaf) (br 67 (k 8 22 0x559f67f1462acc5494a33ecfe086928fa7f58cd6b3166eb0fe6091675b2c62b8c349963b88e2d9f62ac8b2d4fbc39210ef3f9b8cd232b5abaec5692a4e8ab49c286db4ecbbc3a1a61d164a8662d95791956e309fa0aba4c9dc3f9265d88d3864619acc83609f60fe56bed1b2a2aba42a38ab16d3b3eec64ed2b20cab93a36e31f6918b5499230ccfb3facc719f69e8ee56aed9a0fe36d413a9125d84c93e7f2b51938cbb23e1ca8adec6ac67596b2313e832a23f95d9abec27aba274892d52a868fb4faad964950d21a24ca5599cb471963b892e253e8689f729544d47722df655c6d8aaf) (br 63 (k 7 12 0x2859a5a9a65db6c574ad498ad3151a52acc46db65694a55932771665d8bb2ac996699669d1c32d32558cd264b52cdb68d846db7792cd8262c9c9fa666998a608ad4c8af2b4a7a263eaccb50fa529823786b4656abb314384af3bb4eae1c6599968eddc65e2cabc4e6e3042d52566accad2bc59bac44d5a488fa20d5e59956cb16657b164e9f) (br 59 (k 7 14 0xa338c4e9224a8a7a83574cd255dd9abb2b455cde1568d18d0b49d9ab90abaed2728cde112db2cd327db046095624acd4753b5db4c6ed765cd46938cd69b14ab97958cb32327096c70e346dab289da41f48b50512eb28d82528aba4e8db8cb311a4a916bb6683eab256892b6d729d1848928ebb698ab27d8aaf) (br 79 (k 8 19 0x33451b6c66926b338caf314d30b54856327e8cd755e51859b04cb758c532e6669859b04859c638566cd1c699b14d3ab8eb34d571c638eae551a65da046be38fb314d3156cb2cce3099a46bb2bcd32f8c542cab599c757db8eb15e75cfd3334c234e32cce142d9a1bd8238d33629a757d38af1ccaecfc4ad8265bad3334c2cd8238cb33850b6698a69d5f2e38cd31b6599c6628eb4cc8b659a767c38eb4ccd31828c98a69d5eee67266518810d73d16a928d773465762b4c57193f5981baecad658cb304c569cdc2bcb32e4b5304d34e8d3858b332cd62aca334c7d244419a6af294b9448898e6459a674a0428d2559dcd8b27) (k 7 15 0xdb4d4e52cc719ca59b34b931462b4c558cb1965da3295164631a6e52cc69ddeba126bb8f6db18ce52a8a0aee86b14d38d99c7197665866a4c9929566908c52eccb8691353c27295ca3accb45848c8349acce12948b1b9211d665c344c99669b948f470e5485c6598992ad965c86dde5632cd82698b33958b27)))))))))
(br 87 (k 8 15 0x232518e589b0c6196a609726991955525166459ca4acac66a4a74d0d1362862b9535484954ed1c518a32cd030a161a7c5ab958b511b6aaada9686098a4eb956736c6199b2189a6aa492d39633290cb314c3a1a9e29e5ab2cb93047496a1fc9d29e4251b0c32d6a53972db34e5627cb3264ad2d4b728cdb34cb91cac592c54568db5095651d3215772a929ad3c89d0525669415996e5c94122d1b264ad2829ada4a0d5c89a8c459caa7608599cb4746d8a244ab8fe66b95350cd458ef210fe4890e90acd86e3) (br 159 (k 8 19 0x45462d0c53e2aa3c9416b4d255214b616a3c4c0895a6169497627ce962b0c0ca9d2b49f6694a61a2c334c134e1649a5299216ad95b62d05253f862b0c8b216990cd85aa25cd049225262929b4b0c8b2529ea649aaaa8ed05253682ec7fa79bc69a52990b385a36c3ab8cd12a669b69b127475ca45a1a6db2c869b7135a9414964228696a524998acd0c3729164a9366da435929a92a1aa518355ce922d0d669b74f21ab92428692a6db8486ace749679e8e95d9124850d49c766737) (br 79 (k 8 19 0x62986a325c90a3a52936bb2768e94ad312a51ace14a952d525908a78e64db845d936cd2e5b65654f28ccd26c669a650a9471c75cb330a3619724d859d2e5224cb33955954e3a26ccd96879254a33350d526670b0b366a3a4d9215cc8c42e1a6dc4c9a84c96a7f94919316de3149d466660cd4d91f3732c61932b3485138594f8a95952c952b2a5aceb312aa5cd50336d2111262cb34eb1a96aa2b79332558a52d214b5594ce2b2b1865996a5c94b8a98b611a68598a8ad548195995a6aa5859cad2a6dd3c4a8b594adea889562a6618b155554d95d2432cd385ade34e528aba46194a5696e599725a98b25296bcade4a9d2254db9992d94c654f27) (br 75 (k 7 12 0x10d394b30b35b98666c9c6197238ca1afe7f1865d88b858c12e4c3719963fcdd6f6f26626692b8d151965c8de60a9e4f5f086a766622ce536d76858b528459b0d032e4d33364e8f0e928d865696a5c9a66088f26f6f57d6f47) (br 71 (k 7 15 0xe536c7da9f4b18686acea48c3909b621a6db34c35dcccc7a9f1b10d368b64a64230e66d316a63d0d5249536e66909335253536e9f87090b0d1622cdb5d8e54cda76f0d32ee1a4592aa4a6a46dca7f2cc28f03395864a9165996a5c8c33958a40da60b51fd86629a666b944e96a619724dda666c845a66e90a4a71cd56f27) (br 67 (k 7 10 0x953948b2cc6d92b256c530cdb53c9c8da163f8e326e7f07f28dc69498aa793dbcb78a744c30cc153a267f93d1cab8dba5866a9689c34e514edb8d82cd56c12e4818e645b2c81966c325281b6c4d4c332ccd5991b216b555d7b728e329ccd6dade4f4f) (k 8 16 0x6da8c319b6bb1494d52136d3665a2c3166e718a318a5ac0c95256db53c9d131c639576b79163163636d53434e5999334f5a6146e345495a6e8598a2ad196585991655cace560a9e4e46458ecaa0a2644e4eb7a3d7c528c526d9a13653e3c89e8e1a3470da48bb32ccd6d933a9866a8d4b55d669a8cd294c309b29f1ed1c354954c4db6d351791b5bc598ee6d8e75752c6dccc7e2d31b1b73331e9a9666721aa4a6a59d5d6f2f8b32d4b928ce9314a58e6819d251b0cdb09b294cd728a738d6629db6b71666d8c3186e928c65a54db539dc3a4eb2cc9d28d865a8e55b97228c5d255826d8c542d9a6f93d3c28d21708e9485866688ec354f9a8a54a88db0ca9b35ca30d1652d1b8994f22d1b5989094781b0cab186b336cb51d24a946c51667298655b046590b66986bf84a5673738d259a8c3335ca2d4cd30e426dade4e7f)))))))))))
private theorem closedC4 : ClosedState 0 238 (0x10003004000000000000000000000000000, 0x1d4409480410000000000000000000000) :=
  (br 135 closedC4_1 (br 95 closedC4_2 closedC4_3))

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c hr hb h110 h111 h126 h127 hF
  obtain ⟨F, hFmem, hFq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,true),(112,false),(106,false),(103,true),(136,true)]) closedC1 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,true)]) closedC2 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,true),(92,false),(88,false),(94,false),(90,false),(98,true)]) closedC3 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq
  ·
    refine use ([(110,true),(111,false),(126,false),(127,false)] ++ [(120,true),(122,false),(128,false),(108,false),(106,false),(136,true),(103,false),(124,false),(94,false),(88,false),(118,false),(121,true)]) closedC4 (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [h110, h111, h126, h127]
    · exact hFq q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1.result

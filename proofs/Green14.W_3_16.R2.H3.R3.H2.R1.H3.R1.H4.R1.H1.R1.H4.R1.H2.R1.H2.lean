import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2.R1.H2`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b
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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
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
private lemma one_lt_two_pow_480 : 1 < 2 ^ 480 := one_lt_two_pow_n 480 (by decide)
private lemma two_pow_lt_n (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right Nat.one_lt_two hab
private lemma two_pow_238_lt_480 : 2 ^ 238 < 2 ^ 480 := two_pow_lt_n 238 480 (by decide)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h0 : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := two_pow_238_lt_480
  exact lt_trans (lt_of_lt_of_le h0 h1) h2
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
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
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
lemma shR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (_M d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land r1 r2)
                   (Nat.shiftLeft (Nat.land r r2) d))
          (Nat.shiftLeft (Nat.land r r1) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  have hd2 : Nat.add d d = 2 * d := by change d + d = 2 * d; omega
  rw [hd2] at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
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
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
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
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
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
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let d15 := 15 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M d15 M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
def two15At (_M u b d : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let bs1 := Nat.shiftRight b d
  let us1 := Nat.shiftRight u d
  let b2 := Nat.land b bs1
  let u2 := Nat.lor (Nat.land u bs1) (Nat.land b us1)
  let t2 := Nat.land u us1
  let bs2 := Nat.shiftRight b2 d2
  let us2 := Nat.shiftRight u2 d2
  let ts2 := Nat.shiftRight t2 d2
  let b4 := Nat.land b2 bs2
  let u4 := Nat.lor (Nat.land u2 bs2) (Nat.land b2 us2)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 bs2) (Nat.land b2 ts2)) (Nat.land u2 us2)
  let bs4 := Nat.shiftRight b4 d4
  let us4 := Nat.shiftRight u4 d4
  let ts4 := Nat.shiftRight t4 d4
  let b8 := Nat.land b4 bs4
  let u8 := Nat.lor (Nat.land u4 bs4) (Nat.land b4 us4)
  let t8 := Nat.lor (Nat.lor (Nat.land t4 bs4) (Nat.land b4 ts4)) (Nat.land u4 us4)
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let m1 := Nat.lor t16 (Nat.shiftLeft t16 d)
  let m2 := Nat.lor m1 (Nat.shiftLeft m1 d2)
  let m4 := Nat.lor m2 (Nat.shiftLeft m2 d4)
  let m8 := Nat.lor m4 (Nat.shiftLeft m4 d8)
  Nat.land u m8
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  | zero => rw [tiles, tiles, shl_eq, one_mul]; exact Nat.one_le_two_pow
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (one_lt_two_pow_480)
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_480)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact two_pow_238_lt_480)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (one_lt_two_pow_480)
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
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
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 238 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact two_pow_238_lt_480
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (one_lt_two_pow_480)
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 238, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd
        · simp [Bit, Nat.bit, Nat.testBit_zero] at hb0
        · simp; omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 238 →
    (Bit (Nat.sub (Nat.shiftLeft h 238) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 238) 1 = low 238 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (one_lt_two_pow_480)
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (one_lt_two_pow_480)
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 238 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 238 ≤ tiles n 1 * 2 ^ 238 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 238) h =
        Nat.sub (Nat.shiftLeft h1 238) h1 + Nat.sub (Nat.shiftLeft h2 238) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 238 = Nat.shiftLeft h1 238 + Nat.shiftLeft h2 238 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
            ← shl_eq h1 238, ← shl_eq h2 238]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 238) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 238) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (one_lt_two_pow_480) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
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
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def allDead (M active : Nat) (s : Nat × Nat) : Bool :=
  Nat.beq (Nat.land (diffuse 8 (Nat.land (Nat.land s.1 s.2) M)) active) active

def advanceDead (M active : Nat) : Nat → (Nat × Nat) → Bool
  | 0, s => allDead M active s
  | n + 1, s =>
    match allDead M active s with
    | true => true
    | false => advanceDead M active n (step M s)

def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    match allDead M0 active0 s0 with
    | true => true
    | false =>
      let M1 := tiles (Nat.add g 1) (low N)
      let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
      let s1 := advance M1 r1 (splitLanes g M0 s0)
      match allDead M1 active1 s1 with
      | true => true
      | false =>
        let M2 := tiles (Nat.add g 2) (low N)
        let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (Nat.add g 1)))
        let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
        match allDead M2 active2 s2 with
        | true => true
        | false =>
          let M3 := tiles (Nat.add g 3) (low N)
          let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (Nat.add g 2)))
          advanceDead M3 active3 r3 (splitLanes (Nat.add g 2) M2 s2)

def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]

lemma allDead_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    {active : Nat} (ha : Bit active (480 * j)) {s : Nat × Nat} (hs : StateOk N g j c s)
    (hchk : allDead (tiles g (low N)) active s = true) : False := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have heq : Nat.land (diffuse 8 (Nat.land (Nat.land s.1 s.2) (tiles g (low N)))) active = active :=
    Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 (Nat.land (Nat.land s.1 s.2) (tiles g (low N)))) (480 * j) := by
    have := ha
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 _ (480 * j)).mp hdiff with ⟨x, hx256, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx256 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hxpow).mp hxm)
  have hct : c x = true := fr x hxN hxr
  have hcf : c x = false := fb x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

lemma advanceDead_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {active : Nat} (ha : Bit active (480 * j)) :
    ∀ n s, StateOk N g j c s → advanceDead (tiles g (low N)) active n s = true → False
  | 0, s, hs, hchk => allDead_sound hN hj ha hs hchk
  | n + 1, s, hs, hchk => by
    unfold advanceDead at hchk
    cases hd : allDead (tiles g (low N)) active s with
    | true => exact allDead_sound hN hj ha hs hd
    | false =>
      rw [hd] at hchk
      exact advanceDead_sound hN hj hn ha n (step (tiles g (low N)) s) (step_sound hN hj hn hs) hchk

lemma reject3_sound {N : Nat} (hN : N ≤ 238) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨_, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g one_lt_two_pow_480 hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  cases hd0 : allDead M0 active0 s0 with
  | true => exact allDead_sound hN hj0g ha0 hs0 hd0
  | false =>
    change (match allDead M0 active0 s0 with | true => true | false => _) = true at hchk
    rw [hd0] at hchk
    dsimp only at hchk
    rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
    obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
      splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
    let M1 := tiles (g + 1) (low N)
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
    have ha1 : Bit active1 (480 * j1) := by
      dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
    cases hd1 : allDead M1 active1 s1 with
    | true => exact allDead_sound hN hj1g ha1 hs1 hd1
    | false =>
      change (match allDead M1 active1 s1 with | true => true | false => _) = true at hchk
      rw [hd1] at hchk
      dsimp only at hchk
      rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
      obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
        splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
      let M2 := tiles (g + 2) (low N)
      let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
      have ha2 : Bit active2 (480 * j2) := by
        dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
      let s2 := advance M2 r2 (splitLanes (g + 1) M1 s1)
      have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
      cases hd2 : allDead M2 active2 s2 with
      | true => exact allDead_sound hN hj2g ha2 hs2 hd2
      | false =>
        change (match allDead M2 active2 s2 with | true => true | false => _) = true at hchk
        rw [hd2] at hchk
        dsimp only at hchk
        rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
        obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
          splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
        let M3 := tiles (g + 3) (low N)
        let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
        have ha3 : Bit active3 (480 * j3) := by
          dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
        exact advanceDead_sound hN hj3g hn ha3 r3 _ hs3_init hchk

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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
    (hk : reject3 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 238 s :=
  branch p h1 h2
lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 238 c v 0 a) (hp : c p = v) :
    Fact 238 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 238 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (hred : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hblue : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) :
    ¬ Goal 238 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  cases b with
  | true =>
    refine hred a d hd (by simpa using hbd) fun t => hap ⟨t.val, by omega⟩ (by simpa using Nat.le_of_lt_succ t.isLt)
  | false =>
    refine hblue a d hd (by simpa using hbd) fun t => hap t (by simpa using Nat.le_of_lt_succ t.isLt)


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 106), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 92))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 122), rootC1.2) :=
(br 136
(br 88
(br 109 (k 5 10 0x4fa525544a42e8753244a44f93a55c9589708325e2744bd2b13e5b917) (br 103 (k 6 12 0x3a95513e1163c95925226c3481e48baf21a4cc9222cc0ac4b8730b25440d448a6a28eb48691173321ecb6a522049d0892824c4b49351371220941889e88b1543484345c4e8b31174a4bb) (br 101 (k 6 13 0x5512257c48d5d12313a2463ad3f2cc8d89885394b4a53509a8890de23c4e9290ea27d372dc9d85d86926a2748d96743c25451c9116e2ba48c48c552521228d97609f4a4a095b27517) (k 8 20 0x27a3251725229c27427c94a5625c9a8811352522d26644094126a3c4aa89f2744ba2e5b89104888345c3489f2b21511e4b49172565984f9851462520fa608439990ba519352ccc913a192654af89d25225c3043e9592522744b96628c27c4b8834d4b739c8784b88f22639c344ad94726e39d3108b30a12e21c5b89f2541d4228bf8af97f2de9595b50446c22975137504952ca615170872a212ac1a6a344244a191b09113e1551f2820aa50446cc395f26658ca884d0aac1a6a2be12e4ccba91f2ae504b1887124459a2bc8af89a9432264dd4115f26e5bca79532ba55487ab642c2be39d3513ea8ad2448b30b721e26a23c39c9b0b28b8c18872824f43a91721e6888791f2aa5449e93e13645c4f966648b28b293d12e1bc4fa6e47c57c3f92b13e26652c4f95139c5444fa3e9a89a87d1462748f9663322c69a8a79612ca4acd7a9627d174a454c344b325212460951564bb))))
(br 72
(k 7 14 0x11239c5389c9491926b4cf93127c1ae29d4921e4e429c8b19226c2744a93926e39ca493e9584f84f93a0cf254a189f52427a4d86d10e27c899928b86494913a29c282738738b217624c5187b13e14e57c9789f39d491a643c42c5d94b1d647c7387925e64a560a094927c2b92a44c524e725e28420ca38bb35c3ca2e608db)
(br 96
(br 139 (k 7 17 0x12e12e5d8d70952ba5389d0a10733524bc878d72542844f9232364bcd15e430c598f25c4cc85d99225631c9d85d2c656c4e8d12965e4b493725e324cca821121124a8ab97529627c9d26e2364dd4709b92a1f4ad9761e549) (br 184 (k 6 13 0x7392f13e1cc789750e72624bc6b94b42c4c46b97623e1769e85747f30242c3c43992f292c69021f5591421a235c8795923e174979131a4a886388f03a174a888b13e29cc9) (br 157 (k 7 17 0x15321e5bc66caf90f4acab8a989e8811a61152b544a092310f18e35c5b8498b712a31ca896625e1a4988b329d5914f13e60c9e86b93f4bc9893352422c9f8eb11f14e22c9e893184a586b9912a21543e9852843999218624c4f8b714643cc6983322574aa9412ce28e1a5312b644d69) (br 202 (k 6 16 0x2ec5b93125e30c9b90f09f34263c8583d12a4c4369430c928e0d21cd5f2b22be34d3713a44c28863286b394131c9984a9471125446b8a70d25f4989412aa1665ac85923564b484499226239c5990b21e34c688c757d3f) (k 8 16 0x51c8591f27a39c4e9690d725e28c29ca396ea487915d1e235c8784e87529227a524538aa1ccbb2662624ac5390f13a34d3f27c52c9895925e4cc5b91f21e0e618c498f20ba074c92cc4aca095913a524348eb25e688a58e72160f434454d7933258c664c935256458cd48c926e4ad5147c52d1b09d27a9889b95316e1fc9884a88f1021cc988a10fe0fe59a1628e35c4f94e1f86331c1543990b1ae52c63885a5e46c3c86914227a648a229e4bc2d8970b21ce14e24cbb0c225c1d44187b0de25cc488212c2dc5d936448790bb12e52c878a722c1e49583c93312e1f4a59311554bd4910b0fe29cc92cc524448d71ce4c4a791328e46c28c28c5313a25c3093147c4aca70b31464c447c9d11f42c538d757c3198e14b292859471863ac146878b3136274bb34583)))))
(br 100 (k 8 18 0x13525636c6191f1a216e30c6b8b21ae24c790d712643c8f8b71a222ca10a71ce47c6891211e1ac4d8691ae1fc43c8f86f1061ac6d91713926a10cd486229645c3f8db1b4154368d222e1b4492925384181fc4296e8584dc8f93d4d42e94e5084a43a92b0ae21c1391b28c4588f13d2264f89b13d23647ca586910627e21e6b91b23e5194e1cc8931c2845189313e4bc618b30b318e8f9333ac30c418771165243684590e124174598490ee4ac458350825253d13627c498918b71062cc738639412562cc5928c21c8f88f10b1ce47c9588d0e621cc70a329c8988b08f0de4d89e92310e47c8b91325229c9f224bb) (br 80 (br 89 (k 7 14 0x9184a8c7087124a712612a1449889718644c9d0c71261ce1cc31c951a225c9d0248c710e4a97129d3d0971ce9988b9632464bc998e713e21e30c4e8c71ce9c9691e4a083992b1864bc9890b0b724c3f831c9d5c424d8512f0eb25e9c91b26618e0ce1d4c492b2e2cca7a4a88d8c30db29639c99a7214e30c6991b27a2667391729695a6a27d29) (k 8 21 0x13913913a4a88906b21636c788952724686d9020d64e44a93e2166348f91b30a2744f4d48923c43c4248250d2714aea6a2142c8d10639a248c3a89d1e2544a085190b13a43c4b95d4d57912b18e4dc4a91324612a4aca713e2244994726a07a17c9e88314621c21c1d26a27c4aa3e345391172824c49cad210e3ac4199930a28c1dd1710b332614db10b13a1fc4384b13627a52c8313918e20c6b8d336c46d174d43ac518a788331c31c4195b36ca99170d708331c8da6a0971d619d394f49192a0db34ca893e9496e1e44a43788508f066164951b6204858930811263448583598e23c2dc6711f1022545b90b126878d728c4f89590b2622ba2544389f1b69c84e4db13e28e5bc9793f27a58ca595b13e4aa52204a728261933)) (br 120 (k 8 17 0x58c378d710227c2048794611629c35c4d90f28c1a48d8a313e4b828c75917236a48ae84929254559204b70e204b11a2dc4394e44c1749588d0ea0c4918c728c45ca887f26c44cba8590da4f86b959094aa24f8e25d8790cf07f13e124899230ae52495861204498a7176598a091b28e18427c87a2e14627cdb12e0da27c8f84394712e4dc8586f1169584383692a27d172265d8711862926648788b8cf30c810f21a6254658ab91710f30ccf0cf204538b72cc9d) (k 8 16 0x5749e9132465d48b8891391123f84d92b27c308390c313724644c8b88926c4f83909b2a644c8f89f2166396e1e40c660c4190f1364ec4f873224408792e2518554970e658ca495b16725654c3b9332ae48c4ba7223e42c9992b52c2149a867a924ac9c88f81dc3ca1e6791b13d2f0c710246d131b623e21cad8cf15326a4dc9992b52c31d1311327a25c318752be48c6789219e2cc4988f13e43c3914b2b648c378c395b44c4acb493923e44c8709e8212ea2883110a1c4308390da4a91212a0e4ba86f11e27cd886b27a12e2344f93323633c89524bb09f2e24ec9789c92b47cb490b2922d2524b311229260cb884f90e23cbb28c9d)))))))
(br 96
(br 152 (k 8 19 0x2a46245492e5344c8a89331667385095135c544a28990a91026bade31c53ca389d1a631ca88b1146af8738a8859962be93d4fc5745497128a5344c8d327e9786886918e18e51c9d8f32a427e39d2b2a63449947c4f45889e95d32a3446553f2a4a689e94d27e34499292938598e728e2643dcae8b74ac93a461665acbe9791a22fa55ca291f2be34457c6b89928a654aa97d664bc9522f25c4a6a922fa15239d5329a7984c8e748c63a3627c2ec3a8951224bcda97912f1e64f4a913a2163dc9904713e13e28c4a84f8b26186915231c4f44e9ae34d3f24e53457cc48b497553ca294d13d1e227c698d71ee1554f4418b334a514be90b2a4dc8b14bca8a5687941) (br 150 (k 8 16 0x338a91762cc23e2c58929a958618d716e9784e92f16251430ca38d72641762a4a397514eb887929a4bd492c28b85b91748c6549e8990d21e4a684c8c723eac88912f13227445cb397920646c7992f266a69595246549d92f1e61263cc24579142224b48f25c4a4aa2688e717112f1e65c44c93a1325254714931225c1e6a395b254244592ec2cc5b8812d25885092b3422ec5b8c494951c5890749cac93315b1ce4f45b90320e264998838b7132564999a29188b8f325e56cac8992e231c99a2654541) (br 160 (k 7 19 0xf31cc638a11662ec3aa4a8bb1423445d18f28e25c4a89914e588f716e0c9162264b314713e798aaa861765a4648c98392d232437ade1762dc3257528631d5f574a5a5606726c4e8b316239c2cc9716e30c758f7206978a98a729232479a6e8b9592661320aaa79431a22542ec5b8508653255d20e5e4ac96326611e5646884916630c4ca069185889b13a1925d8b318e2d29b8991e62f232461963166265232b22ae5752f2e24cd13) (k 8 19 0x2a430c9d18e1767b8938938752565d95f27e3cc598c313f28e2dcc798e8593313731a4acb88598c34bc79a361712d22ed2b2661122dc9792b2e287903236a885b875112174638738b71763cc264751ee174a79476242cc738d718e4fc66d2f4ac49c9992f1ce2643a89f41c42c7b8791662ec49c7b8b72ba2ec598ea39a5e45d45c534d097127e39c45c7393f1ae798a289124e574548f711224d2f46cc916244c918518d32a220c5985b9532ec4c93324e524618349490b247c5483a93b31c57c4c90f5352b0591421a43c9072065244ac9f94934c5b8a90c32f24fc8788926641ca895924e27cd7162978688b72a64fc598c314e27e49c3cac22244c92b48cf1))))
(br 100
(br 156 (k 7 24 0x4f9670ca60c6397b30e58c9f9471d62cc618bb1222ca29aa389949c3dd3315327e17630622cbf94d1769a9531324fcf748c978f31b60c311e1dc538b30c3166638599521a227c288a92ec48a3e50c27c8f8c3166264548911421262346b8b318624409cb8976a89334ac47c5da4e16622c9f8c3132284539533cc3164f4a32b654c6b9472663cc598c34bd0f09109323e30c97a1e23e2843f98e5049d8db1ae81929) (br 148 (br 81 (k 7 15 0x5844c87308210a2dc4d8732844ac5496214214e4acb11962ec368b715410a2a8a90af8aa2a4b16d429ca593515232c5888b1ac23c42847a7e26c3c8db13253c979861ee29c6188b0c70fe5988512f27a3dcb783f893164358852a447c738c314e16e459711661814d43a83d0e6214b7942a885b9350f222c7b8e715258a3627ca4941) (k 8 17 0x2cc2cd1b0670562142145f26a174438a591b3ac6188392727c4d8418a8986282249270db2824486183988f1160f4448a590b1864689f24e9a9425385388f1361e4b331c22c8b88392b504a489313627c27c368e210e27c594a593d0c224c4da824485b91710e22c114510f71165848d9513220a43d08218426a4cca893e38822d692b211646cc2a9a448752c4bb13213e5145d90b13224c5b50723613e32c6b94b1761ae4bd1b1941e46d89310e10652cb197311a1ac4587945c29c4680985f5cc22cb18d68584f93517621c9e9470d618e27c5d86b45c4984d8659262ec35c658bb18e3dcc1ae61ad0b1c5610a718e42c498399271167b8538d612610e22cf70d610e1ad8116408c0e83d28a614b68638db1363580e96d3221acb4b2a429422c4a9)) (br 154 (k 8 20 0x16e234bb18642c30cae88926657c7999316618615caf90709e2ccc71623ac224af8a32ae5d8b587d27a5c47990b20e48a3e29a2cc4185194226c2ec1e8b116632c3c89120e3ac931863cd1b10b12297821c7b95b2ec6059112f2b64fdc90a589b13e5daf22cc51c59c5b95b0c2122224a395b154bb2c453c7b8b14f426c598a314b2c44993f0afa8a2965888316e24c658919462844c9ee2f226cb293d0921846188116628c5098e899330bb1ae31d0320e545411522963dc2a4488288d12ec5944c8a751d5f1331662252f27a20e40d2715125e2c24bccc8b09651a29ea4e859410f70ee6bca389921611251cb19713024894116139a504689c52d29e88145d49) (k 7 15 0x5d8c33265acab89117116e9592f2668591b1b63ac5745489110a2ec2ec9d97528e276574c4851112265653029385b8bb10b2664bd2741c2cc6189795139c638bb0b33cd1b08d0f22cc1e48d81c8771661e43491a0d213cc1ae25489909591b3225c4a91121127590213e0821443289793f28ab895248a2ea486383f9572b65c453cc71d64586395b1327b845d231628393315b2e28992f2a228d41))))
(br 120
(br 97 (k 7 20 0x12f20e35c8d8b71a4678919132926892908199e4e48786b92928c838f21c445c3f95b25248c8390b2563ac8d94b27a34c4b8aa93525220c958d736c43c8991b1b629c4b8871d65989b1464c86d9231a22049d9352d21a45944c92d2624e44bc9191b4f4a70991462a23c89d42c2747596725e1642cc4189742c499231461662751b4a4a1) (br 99 (k 8 16 0x13e4f48784d99e1fc831a628c8990b11704197545c2247f26c45c8993e2161d4949465d8698db14647c879470d713e33c698a32b243c8129c3c8408570fe29c5d9660f62dc3190f24e2d243ca493f14e2252b0bd93f4f41c8890c6968a99a92b247cbca6230e21c3c93f13f0b7216acaca22458c538794ac42c8791f49c96a6a23e0d25b9a916327e4b43c8db23e9aa2e11219cc987914e26a29cdb09396e45d070672964b49587b42d2912b0734d49892925a0b24a48992d23e44a765486d90723e4e48990f11f0b643d0b11f25243c3c92d28e2524f44393512a42c7f18d05a214b49125488b1660ce1d44088907543ca389f12d28e204baa2e24e4fca391713e6d93929ca1) (br 88 (br 109 (k 4 8 0x25245c8989f1964ac48903) (br 101 (k 6 16 0x5993f26629c488a315249c4ccc19652a212620c4399b11627cbb2aa5c4a384fa7e8384189124e29c9f8b346c49c2244889d07913a8392748c54a0644c40ca688905514e8d95927e44d0f) (k 8 17 0x12e2cc898a31422544e8b49652ba5544b8ea2a45649191315711f252a39230932be274319232a4504489691524dca393e12e22c4f9234ac624b495903515223d2340d0709481388f51c4191f21cb59230b58a9b06645291524f8ab91b25a5e45bc96a524ba2e20e51ccc89f2ae47ca084d91b0aa2749192d2f23324d4b8826d2310eb399109d1368d847883136a5a5212d1a444c4a93a104a945cb703b88b216664b292b11f29aa89125844889d11b26642c8f88f13a134c89612a4ac88f92b1225842cc3194d256b49590b742d3d43cbb09792d51c9a8572ae2b21a43c89913a5849aa0e42c4bca888592e1122743497610648a3e122254244ba9c1332448810d25844fc4185f1226444b8a38990b710661c9fad2449614d43ca2e09b0ba54cb194b0fa6441f4b314322e9a97622e51c4f92e9484e8910a1ae21e51725e5841e49d9512f22a22452f1125a53d43ccf))) (br 93 (br 84 (k 8 16 0xd715f28e5b81a4af85f2dc9346c968b191b28e2be51d672622caaca3e13d1469a9452a62a64d4afab24c42349890712a24d2b12b11687a1614621ca597f2564d454d1f1262564d4b395941c9b85b91f31228c988872964dd0b13e9484f84b0d21bc5b84a4b725446c4f9469189693521e23c4a4a98b721e47ca39031662525ac8f88791f04ea3a964389691f1072da5ac53a520299454a5530892ae5d4832465b8604b39911123453532a634be9752349513e8b84f92327a43d13) (k 8 19 0x10733648caf96328e46c6b91f21e4e421c8d96f13947ca78d721e9591320626a6248d95328648c26c468871cc8181887f14ea59752268b822c3f9362464f8a334445c3a8891a6544988448fe26a2248b85452b14726a5a5174a46993e388818690a25245b94b07713e4f4a58b721c48c858b728c45d130b726a06c1b85313620c2dc6910f25a3692a25a5e4b493d08712a44d412462464f4b493516498889a7268825c6b8cf22e9488908f12e35c3794b2d2359131c49d13d26e29c5184394b26a8b913042c8729619e26c4f83928e9aa2e28d491232964f4a09134e491)) (k 8 22 0x21624c418d721e2c635c8794219e4095927220e24c418af89d12614e659471128790b24647ca910f27c58c4190b12727a42c8127212725e51c9689794729c4e8934a49a95f12741c9d90b2a44fa9244c3ac22c4a92f14c4f90f0cf09519e29ac62529183f88b12f29c8790625c89a2e10655418c4e8a78a91ae55485a4e55c4ba2e34c2249b927216899b610643c4b93913e26c508a323e6888589490b083236538eb1a28f91712627244c8da1e13543c48c9c92d2529e8408832624a8859a61744399e59891)))))
(br 148
(br 97 (k 0 0 0x0) (br 105 (k 0 0 0x0) (br 88 (br 103 (k 6 13 0x20e4cca591f2163cc50cb193316645c48c599632a24cc4f9076bc2cc2a9332a21c56d07d0aa27c2b86f33211283951266a097628e27c9f8992e61cc9991f1e64b8a7) (br 93 (k 8 18 0xaa5ecb58a92b64dcb19612e22463cd4729a2462dcc18548871e61bc3cd7151c48c3f827332a695f2868d83986f0a21742a86909713e56ca18469381191f2d6a58ad8f313e1544e857c8d96e39c4f89e24652c8b89f2cc99aa61714b4af88391b0922255126616e246839472be2cc4f85b84d9634b44f92345c0fe45d5f0de22d1b0832be46c21c8d9173dc1fc8d92e41c5982b95f20e4cca88a913a4f846c1a6a29e25cc58f720e11f57c8394322e53d6313d20e45ca3ade29e2be8593712e5bc83842d312e651c49a3e2364586f16627d510b7236544498548a3a2e8fa964cd2b16313625a0ec44b820fe48cadb322ca4b437947136b88cc95b2564cc9397141d41) (k 7 14 0x8b97129625c52c24c970db28c458af91f13a1841e85984b21c3b88b11254a562e258c9a91f2624ac2d88b0fe2565c43183b1121ee46c958892a4458931664b854946418b18eb13d09e22c4b88345c518a927c39c8389a8db20ea38b310b3cc45c9f0b313e13e459d620e51c8b89f1e61a416e838b4931096a38f3254a911b28ccb))) (br 152 (k 7 16 0x13c739371ee15953c3f97631c5984c9b50b72b6a496149c8f93f2560b353c8f92727e4ad3d2661e658c9586d9ae5ec6595f18e26a8f8a4a4e4fc97a8a02f88b2ed3528a1ee4d4932d635c5989a847d352925145381ee254831a4bb58c57c8f94f4ac5bcd72dc9192f1e68d89f) (k 8 19 0xd710e3dc25c830438f764c5b98e2cc7989e94328e22ca592d2ec20c598f30a72e65da162ce45c6d92712e4cca393f41c26c4a85911f10646c3f8a78732548713e1e628e47c7990b12c3789f18325622ca39265d836c9f28e20c41c8597624d611c461c4386ba362567b93906725623c8592709635c7587f14445c4192b2726847b8720d61fc338499ae12c4e485995144108419391aec08b225a19c4986b14e56c4ac41b4235c9c8d21b6164ca9a11ee19cad9271ae4e49d0671060f75c4590f75e44f83d88345c599390a30eb146c79954ac8d03d2be2cc6d8a313e654758872724ac85037a3647c358730fe42c598a18972b62864f42596b3064ac3589b46c93895a1618c9d10a10a27a1ac8f88551c4e92b2164e4b70278eb51c538d70894ac2b61ac5396312a3dc831664ad1721641c8d07f0e6234438a72ce36c9f31ca1)))))
(br 88 (br 152 (k 8 19 0x1351e613a25c3795f27e958a719e1462dc7b84912e5a55912b16612430897264488658db27e10e4ac6d8cb3dc5392f12e10e49c9d96e47c23cb88db19624e5b8f323e4e9522e23ccae93f09a97657c53a562ae4fc5996912a22c248695642dc959372d629c5993f0b70d61449d95f2c64fc538b31969a84b8a71667992f07989f2ec49c4b9664bc23c658b32dc9d2a427cc087d0c22cc4a89115228c5392b2650f13f21e23e56cab93f62c56c738f757c978c197527a624a9a463cc2cca992f0b748c7993a10f20c56c35abe16e39c4e85b89d62caf9523cd691328d951) (k 7 19 0x8993333a3cc4d95b24640c6644d9233ac5087987525c5186796311653c9e8b70fe1ee4d8eb14235249c258f32aa1d49712427c17d1722636c4988196616636c8392e3ac519322763cc97840ca31d691897132ac83cc659030f74bc95a1e1ee4d475a3e46c254298eb1b621e25d2f19e19e1243c8eb47c534af89325e8d8678c68aa28c3c8eb4f433c758a31761552d224a0aa2584348a9)) (br 91 (k 8 18 0x44c919312721064e46d2a21d43792f05d0be4e43b84514931c2593e1843f88b0812624e4ac89e844a821d430a2e1368d83091f2726192e0e44e43684f8c61844d81b05230c3e841102518108108851061d50b1b64bc4b44b9352c644c9792720e48c51a8218e4f44292f1b6189072519732a644c8f93d18687a7227642c692844b49381352d2e2634349650724f4a98672c62cd1705da2e27c3483924e838969832be4d426a9e8d226a224bb46c4bc2893b1062d2309790a325a19c458b312d2c65cc6943c9183285d90624c4f4bca5e48c1443193d25e27a918be8da6221e61c4592b2f20bb5e44589325428d2f06d25e2f8db4e4a9) (br 84 (k 7 18 0x29650cb196727a4b51712622e8d8318932364b5070a3a2e4cc5193e3cc4ac8d91f12d11611a51cf743c3cc9f4c428ca388326644c498a99133cc919034e449c379711ee63c4ac259764b4be84386b2861cc9689f2964f4b987ba0e46d350f725a19c3d89aa568589584193a2ec51c9f85187b47c9385089b4ad0b236988a395f2ca49c4eca398310e8f8c188313e89a726384388b91b2624e4c70f318e45c97126598db) (br 89 (k 7 16 0x1330de48c8f8b586f24627c999272ae31d1309a88f0c63796b2461846394636c594639271d126a31c5111f0de40d8912e25e46c1bc8d9031b6c490b544969a11023c9311352aa4b48591b12f19e248db272a4847c91a72504a489e8c310f3128188d90b5247910f44c524db1d621c4ec8994624c9916927224c2c91713227ca1) (k 8 16 0x23c6383c8870de2049792347c40c8991b1fc1644ca1624c3cc9a9590d242c98896a2e22ca884492d2360c40c8971861c4498fe20e20ea493921e5449f0720c230c209460aa3dc89923266624624438f327a684a0aa21134d491a724c44f47983328e5f43a907272a486787526a19e4d44913e54433c968490ea42c8191b17d19e1243a84fa2624c81a82544890751e627c81a724d84d443d890e4a08c48498874e4a0912236a49464883786b13e5f457c36843866b3825c6f19e2481592d2a657c7989f26613519e438f313eb4a2624e8389695b11a4f44a9033129189a90b0de084a38c483928e9592d2365055112723e13e798b791f13e918a993312b17157c418a38974cd3543c505034e419e27cbe83988728640c21c3359d170cf12a8591b0c712e33c9a90726230c4ac9386f42c8d8924e549274bb))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1 (Nat.shiftLeft 1 117), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2) :=
(br 120
(br 136
(br 99 (k 6 14 0x1952a25649488b0b72464d91313e29c47c30ca72266085b8592262040fe2d51f2e22048a86091f16a34b2a5b4618b309f29ca10751022248b8a117621c598b709ca4650c5d8b709b14e408790e22846927627c95) (br 107 (k 6 15 0x5752912a126519590a31de45ca708b18254c9a87f22e29c9996e25c489151960b713e4a5152b22362dc4f93329c8b91325e5a895843a0644c488b50a745cbb) (k 8 18 0x25e25440cbb8588924e4bb0399234a4a39032264bc6196514234c6082ec58a525993e11e2aa4acb390e3042cc8a95b2c44a94e0ce1dc524891822544893912930213a48a6a25221c5194b0de5389c89125e5549a94914e25d172b215927c5188f34c48c9d89d13d1029a8410a653c51cad94f26624cbb12e2d4cb10a2da4a49c8b132a1dc4b98127656449828c178954ac3b86513f5649f2cd1f0871022444781687d1225089e92915b2864fc96923284a70a70f26095916a14628252429d592a24b49f1532ea24c9e9170a14bc9d9866989712a23e186b19290a116a30d392a616a2523e92d27cb33bc51c9c8c49392b29696309d0ca2ba5e4ca9751d46dc9f27222a2c4ac8a389513a2242b93ea7a465544e5132362824d49c8c31792d2aa8b6a9256c6048d92345451c9c89f034a7251cad9629484e92d44d172661551624e4ef22e13e1a44a44fa2e5559513d2aa51c0e5290ca1dd594bcb7)))
(br 139 (br 138 (k 7 15 0xd314e2d45d8b315f4d48389f24e4ac9d95716b13e5ecc192b28e4ecbca3e28a4dc4094124e4ac2d43ba6a2be23c4f94125249d6527655c2a44dc95a92274bca3e24e4d435ca08a2a6a49d492e624e4ad5727647c6b0d707f28a6346292b2cc2dc4f9522447952c51cc096526e4d4a09611222ecb1) (br 148 (k 7 17 0x224c099d0bb0aaa797327cc689ba7235c5cca99712c625a2545da9e1ae9b827cb31761751f5ac604b58b72a630cb98adaf2a383c8a91862d418ca28a93023b8ce9650e21e4a28994b53507f306534ae93f2ca1bc9194730256c9b83da5614e30463c9595d26a598bb2968f82b654d915b434a5a588c18a49a92ec6991f04b9a61cc3eb1e30c594a285d98628a6998f2dd2f) (k 8 15 0x8f85529a12a47d452c224421cab9630b7122ad9452ca6243456123e44869066d4f5ac1e434ae256c5b94d28216e2ce304b68912e24aa8ea48a28608b1062a3858a8248c9912d1a622c3c8a7162162b682d0bb16629c4296151425c2dca59132ec4c8b513724652ca70d318a254418690fa2445d8a72c54705d22614e18c3b8a12fa31c4f9a61a62d4428a12fa2641bc588fa514b30b31b92ca0c49f162256344449a94b4bb47d3906111e2745886b0771525dd2f0b7292224548b518e25440cc786f29e20cbb12d2c5470b127258c918d089513a2c43c966292698c747d35))) (br 137 (k 7 18 0xa39452624e4698a38c510e779270c52362745495725a4e49896e4fc4cc3c8951125049c8631424b4518508a93141dc4f9822d42d53f1766b89893f16327229a1bc54976638b11390de7788a8a12624b42c53915225a27c779151526396e918b3) (br 129 (k 7 15 0x13325e2c4628328b51662aabb92b0a916a839272721526389e8b509f34e4e44b97609f4f4c7132a38d39392e223caf82c55928a2a5074bd1f10a54c2ec3b8a792b2b2264608b513e7788f2ae4dc3149a93909b2ec5a94131d23) (br 156 (k 0 0 0x0) (br 131 (k 7 16 0x1dca38992e221c2c24acb10bb5646b88f63c2d44e8991590d2264b153c2c44898127a5646649e9591a55f14f2be30d2727e4b42a4a992b1ae30c5ba36152274998b51472ec638d347c31c698548d70a92dc61a3649c51c5493b09f1763144c8c74544fc6b8c526a93ab22b22dc698bb1631a69f8699531424ed2b2c5291431863444aca58548754cc69a3e54d2f) (k 8 16 0x939832565c457c28c4989893a1464f96e1265d9ae26423c4f89929e2345498e07e26c288630de1ec5c49b96e14e2d4ab8b12664dc598d724c21c9393716e3b9de332244498af9891de5cc4998318e26469a8e2922d44494515231d3b47c54c9d89993b51caf94f12b28e7783bc9a9472cac38c749c4dc598ef24e0d73bc35c5493549d8328c3145994b2864ec3bc6388d16a2649aa4eac8938cb2864ec9b8bb25658a521a25e4959270a127a564ef09e9de4ec3a95924e5b8c748c3bc598d715f0f22c45487f2dc618958a91ae4fc939531de2ee60c9993524e26aa38b31625b8c34a41bc698b123e24c53caa9532622c4358a31264d45496e34461a5e48d1b)))))))
(br 104
(br 89 (k 7 15 0x1f87f16224c21c93a7644c9797712e30c5242c5591394c464a224b41f44292f10e504889390c12ec6489906f25e204889132824e84e8792c44f45547f0ea0fa47d1127225a43941020a722a4b11392ec9745c44c2b8870a92ec44c5d93a2642ec478990aa4e48d89d4541fc4449d30cac84449d2724fc279594ecc7) (br 97 (k 7 20 0x15112f27a22a4f49892b1264e486923544911822a24e49525a12a20c144358751062a9730de09323c4184192322a4f4478d66493a284348791de26421c648ba9112468a92d04ea46504339270fe13a19d110592624ac9c89ca2250493923454ef21a46ca3) (br 99 (k 8 16 0x10623e9a88b11e3028883caa248c1ed311311313bc9c92d11e4fc8f88f9391ee4551713918ca113f20627a4fc4388f2224e5171132b2919362b24d4a388725c45c8891f13a13a3c8592724f88f89591f13a2253b13d22a3dc9f17130210e27c37a824d4b08818832368a93918126a7b840d4947c26c958831a51704d8410f22549d09d22a3dc8948ca915f1432564b49388f95344c8685b27c25c8189b08fa265ac399532864d48a92b27c96a2220623e44d1109f4e42564187f12e27c9c8378830a62a43984493e2543f866c989a94914144427cb1a72be89e89f24e11a2244b89f5044a91f21a23e58d110c94e47545c2a42d41e8a90d27b84f91f44c27c448a9255232ec45c889490821ec358751172a27b85a8a929223ca885747cc1) (br 119 (k 0 0 0x0) (br 101 (k 7 14 0x8a91b15f51c4fc5a85da1a23c8a90e47c2a49c8418872c44fcafa1a9d853cb88aa8792e2a896a116588bb41c4c49d9332be564a4857cbb15249d0727c1bc9c8478830e618ca98a922627a4b49c86327cbb0a120e28e1ac478f710653c972725a83e9691121049c8550d21e45a9628b8589412b24c4a8a4615f10e13cbb12e04a8b12744187912e4fa2e22d11) (k 8 16 0x9c9332ea44c9895929223cd3821c498278a344d4712e8894d1130ce18c9996728e9788991126691854c89a224b4399230ae2a44b42ba722fe54c1f87311e4bd4909d1374544bd412221022c52d15b2564dc10e4bc8911a4e92d54c0aa4b43496a2c44e81fa0641858a724ba2e09f226a9889abe2fa64cd387312644c4883f47c60c9c94111e1a44e4a0a26918478b290a57c4f86906909f4d49e88f24ea48524a787759c3488f4b423c9189f29267c4089747d1712d13954d2f3dc21c8f87b86310e20ca186957cac92704494938a9a92710650c95a5e20625c9788319223c3a88a94b2c623cb515227c4dc9593525e27d4145d07))))))
(br 136
(br 100
(br 89 (k 5 12 0x3bc4d8f21c4208518498e73042e88b092508650bb18e2c5810c123e2ec1e4998e726c468a11f44f885) (br 88 (k 7 14 0x22e32227cb085911e2844d99922a4e83a8478c239256d3909d11e26d1709f0da1d43786913a26c60434a6a23ce722c5189f94f0a62dc1f421ca793d4fc8b93e2468184132c47c3e92f0318fa26cb71290622744387f09d47c97a6a25626cc384925e2741cc479828b857c831261c43e83f8c627c4bd1740cbb) (k 8 17 0xde88b3023029a98d32a5b41a49492b0afa6a308854f44a4639231ce0de95a2a4cc52444c4293a14f54c53d234549989326c4ac4289d133544a096d2260c31332148993a2347d27a4f84388f20a18c9184106b39c08c318e710a2449b0fe12212618c2796f27a9589493d09d27a30427465892c988f91325e1cca98c35f51710513a44c1e8c127a09e4d48986722e10ab6a5e5b88f91707321c4993d39c9f04e85d1822144998b29e13c2c93339c89a0605f23e2392329e4d447c3791223e5b49492323c23c8283f0be18c438e70fe4d89f31cbb11f1030c21d43f85935c24cc30778850c24e86384e81227d152665b94225e3049f8c31764d43049f8cb1ce35c9116d26a3047391610421c9195f2b650c8a8d740ca3)))
(br 72
(br 97 (k 7 11 0x29210e274bc82d2924ad4729c29c9c9032465651505d87f092a48b393b4e41fd59051d2b2ae5cc9d0fe7784f8772564e44e8a312a3064ec285392b24394e8f8a59151472ae46c95a7a3045a83e8a72ae23c4b97613f27a4a87f1764545aa721e517) (k 8 19 0x13a4f8810f64f44188711223c8b89b1164cc6584547790e4f446c8f8e722ead89f29c5e49895909b2b24482244590e1d43989f26639ca72264bcd711711247c2044f94e23c4b88692330621c074448398d329cad8e745c23c4ec1e9391394d48b93e2051f32cb1057d494ac8295922e1460ee2749f25e19c4784f9632b25384fd1f16223e1e4a4a2e3984987a69839c4f88b8e6539ae6083a94310e57c8a94126a43454c979ae10656c368ab9410aa13ec9892182574752fa455170951152964bd1747c27c8b94127a11527c818951ce918aa93d4b445d1f0d71069ab1211257ca78c116a0fe21c952622664f8438b50de24cd70692de5f44d55f47c868ab93520613a52ca9a5e2968fa2ea483b8a727a4346b83b8a712a12a6b88612a5c46b8e70831ae8190d54453c6b8772e227c4a8cc97128e8ba5a9c8af92f10e5c4828d71234345391f564bb))
(br 88
(br 119 (k 8 18 0x2a25749e90d2621821f4449592624bc43aa625e52c8a93128c898ae88b12e28c448791029595515113629c5a88694625d3905315318222cc79732c64e52b12c116278612521124f413cae88b4a52b0952b62b64bca34e45903e9a9302564a087a4e422c2a86d13a28d151591422549727c24c4e86313622c2589598711256ca713927c22c4d93b09618c3d89d14607a4ac988a727cc112e6988f97f22a4bcaa858caaab21f49a8f24a414c4d8790fa4c45084587d22645cb74e4b3) (br 143 (k 7 13 0x9d1261fc4788712e2ec14e6986d1769c83e8f214eac85d86591223cac89588929c9c897254304a89592042725443c8aa3049893f2b21964fcba93513f1824e5312b22c6182989653025b49c894ab20ea7a0791f44193113112a9c87b4ac32c5d9152fa5d4a892b12f1f434c65887272ac8952249f) (br 139 (k 8 15 0x1551793829e96915f0da40c5a4951693325d436979155951651665049c9551f44344a84aa720a4154408f2b68608a113a52c2755508b0fe1cca716639c284a596f0b329c978e74ac4781a45388f2dc4bcd34e45905714e10222c5983e9ce608b513913a659061020fc9789509b12a438af89d2ea4787f1290da4e43487f043124304951290fa20c3a93a7385b42093a27254c5525cbb12b25e4541cc9594b0c653c34d6336e9489c94f11e26c44cbb14f13a2eccb256b68598bb12f2ba6649c8954ac34c598bb26c2ec891f49f) (k 8 15 0x4b49c8a326225a544b193f16a64455441831976c1841a364e50d12927246c98a6a13e1643c899b1e13c2d963089089434af8870de1362249f2725d93f18f3262dc9c8b510e25ca74ac57c4f93926a4fc07e12e3785314b13a2ed5f4a49c93f4acb314327255c64cab933454ac87f07530e1fc4f8874b49184789f27e564439668189a8892b21fc5b49c835a563aea7a062aa4b46088f13a25c3c9a32cc26c4c469a725542cc57424c9507d12659a52126224438954e52b0890d24c5352dd2f))))
(br 80 (br 68 (k 7 17 0x16f0e663cd297d01240c4e89d92f5a49c81d42e98f34aa490313a5a48a92d2524e45914725659c899334344084b491a7a274644ada3e22ab48868304aea1a4f42c9065452916318222d3308b22a5a5790d725258cd09a921a4b4bc88aad22044e8d2ca81044091f2364cd492ba4a49c85188508725219c9989f4344544b8b1a664087795125218c2593a5b85b91721a22c8195d3047d) (br 78 (k 8 16 0x4f4538e72660e72cc8a9174a430c3e8f20d245429c618832544084a56d262a48348b687d2544088d929525171652462d4b094912d53c4d898a2a7790351c58ca58ef22e4ec2492f05921c8289508112a16a20a4bc608b75946931a3e8978638491820281684129615451a9e29e4544f48a87d5c57b0d31de30c34c791cd6d0b728e55c97839ada5f499a621155b4458b503a4c45b49987932a664a48b232646cd29312c64cc9e92a94828c3785f2ce8a92f12a3064c42c9152e2595295a52b) (k 8 17 0x6993916a1a44a4524b713e28c598121e451c2a90226246c3c8b229246c519232824f49893926635c46c999312cc4c4a787711e28c1f44f9310de21cb31968f8fe16625c27ca487d16a4bc27ccb146738690e704092e1fc9c9661a48696e13922a5a89713922a4ac3e8d097525c5a96e2c226cb33bc5244a8bca522dc4b9151966b9262625446093312a51c518b2a0a2962ca349675a422c4a91f1660b26541a4a8a1a4c4ae8ca92aa58574c129282a5216e2d43e8948951ae2dd6d1154c496a722ba0742c90d13e10e16486a725e4b485193b20c4543497d2da4fc9894113f5cd4907f12a1f49d95b21a1a4ca94959c4c4ab95b292544a38b71822cc4fa0a09510e3e82d0aa4c42c8695d47703910a1241259516a25623e57c42849332988692542dc2dc598c22c89893f0c722cada722046c4a893918647c60860939104168458951a49fa929e89881d20a1045193d29233209619c6b8615a469584a7))) (br 60 (k 6 9 0xc21cc7385b8671064d8368a321a4f89512b1ce2dc5990d0612561cc6ba66498698c318e0fe2cc4493e8f903) (br 52 (k 6 12 0x9794b0e624c4088313d0ee2349192d11e40c949761fc2ec5a51320a4e88685910220c2042786105b1753d22e2ec30c738c715d2f28b8bb414a7) (br 68 (k 7 19 0x8f96321a2744ccc68752824f5792d209f3bcbc8c722e4349ea5213e254638b394329c898930492524ed1f06389513e39c9fa46554898518ef27a5551f25eb78538491de2dc638630630ad4b0ef1cc99903176ac8ba9510c63bcae90d10d1463bcc293d4a453c8f8a72ce54c4a46b96f2961cc4f9de2ec28c9693b40d596040ef29648d2927e2ec498e723e5188f91720624c4ea5e44c7d) (br 44 (k 7 12 0x5d90307320646ca30a391b28c6d07f18e0fe1cc9d14e4a8538bb21a51c8189598f13c9990212a2060fe23cba91714e14c95274268fa0e62ec9994709d2dabca6216e28c7783d2062ec2d83f8a70e623c828a315d2c62ed312cc24c5d85d8e29052cc2d8a4999614196340b62cc5d85d8a3282b68ea5256505d8750feb185b0aa9662ed3111f1262ed7925559) (k 8 17 0x7728e4ac62caf8b34f451c3d8832568f84f8b321a5d8308750c316e598820ea30c3d8fa1662564f90d13d2b2084c29653528f91a2d4544309c12964e84ac6653d29c664a797932a434bb0c71ae29ebc8ae95328eb68b6a7a3085193d21a3bcac89e8652da6a4c4a6220827c108bb2562f29e9a93129890d2342624f4c49c534a5a4ca92d254a59050aa4e8b50e427c2cc4f93d2a2468338d716a2ec4f94e1488f8a70b60fe16c06ab21ae26cd48fa27c16631c6b8b714e5b486a529882a87d12a4c48108b0fa5a85389f0ee1deb195517640c20caa8538b713e5d9032549d13109f14e2d5290a549)))))))))
(br 100
(br 148
(br 172 (k 6 12 0x13b16e2c432c5d95113224cb98c347c24c388cb292828b30b30b356c2cd51286041322155352ba5b4b12928a885) (br 62 (k 7 18 0x30423c979761e4588659410ee2140bc712924f84593509252460936264304978c31665084e8d718613326a164b70da1cc4188d1ae32c4c8933dc4585984d89d644b146c5445d89f0e20fe16c5d96232c508428cb1ae8da0a19635c618b722e284828c10bb22e4ec8f8c131d07) (br 42 (k 8 16 0x142588f712b10a82836877905224c288d10a8d907574c68388d714211235c8b13720a2ec4f8a32de49cb30fe142638509992ba4aca38cb26e8ba2a062164bc9915342cc5188b32a1246288a905664a485185188b2769594323e1c4a4ae22ecd884e851a364149d85751b0e21e482ae2608234509ee2cc64d1b20a4bc8faa215b29e66573276a0a8a1761d4608a309320a41c9b0ef18e22c2c8598c70b328d150b31ee31ca492f45c8f94225e45427c7796228c9d1052c2114a49412156d) (br 162 (k 7 16 0x29235c31c6089319630d3f23e3bc31cb31271ce47c9a8b328c28c5b8931de2cc8f8c34bc1425b87310635c6589912622c519ee13a5246586285d2a45986288b1123dc7117618630247c891ce0ba5d89d0b73dcc114f30232cada828b89589f09d2e217413c410e25043ca9623614cb192312628c31c45a5613a5d9433dd150ef16e4fc958548c722ab88452a2264cc9491121e42245d0d71de4eca48da21505) (k 8 17 0x1e44e8478cb16e2ecf711f1862ed2f0750f22742dc4389f32c2751f1425886593f0bb49c4d8c316e2642644e8b145c3dc4d89931d071461522ec638770c70b217454981284838cb2928288289d15d1ee32c5b9172c51511b22a45c4d8cb1260c32926395d1170ba31cae9825089907f13a5044983588722e41c8285d0a122e658772dc31c9b2a447ca486d11223e4e8932ec112779621422344386713224e3048f8c746c8a9052cc2cc3b9461964148a83c9361663bc5b8c5136588c70ea27e4cc7791527449c8a87b1261622cc608ea3142e9421ee4c8a35b441)))))
(br 156 (br 168 (k 6 14 0x27c778c70b13863bc63a3e35c3022068f9371ee5d8c31ae2dc48d6d16631c1ce35d030522cc63ab28a8818c722a2cd05) (br 159 (k 6 9 0xe713e1fc4989b92b24e3dcd712b2b247cc718623e45c9e9612b259847c6924e48cad87f2061ce45c4587d2ccb1) (k 8 18 0x1764dca38cb14648c8b89a94924644c8b96e2b24f4898771464ac819ae3bc23c4d98e19630c518779228f8a381e94145c4544d88511a196488a10b128ce70e712326e518a12dc6b8ef1542846293307f47c488ce0e728c428619221ce45c40c892f21f439c6192252420b3231c7914f2664f42dd2b1472664f4ac8b735c828a0a6e31c4d4a08cb18e40d2308aa6a54c918b318e8981543e97116e1a44387f0a626c7796231c2cca08b709114258a2a13e35ca289b18e2dc2c44d8b729a5c5ab1669ea2e4583f86f2864dcac95328e284a091322e41422e2096128225647c8a86b5b4ac98e29244cbc9812c249c979ae0d228c4489f1131de4544f8c7284b709313d21c17c8f2ce10e23c5c51312656d6115b25e5cc95a8223e48c9592f28c5c4c096104e5149f2ec13e3e85f22e314478a916111e27c4497628428445c47952414cb2c4f7))) (br 160 (k 8 15 0xa78771323dc2c4598bb16e99881a5e41c2a43bcb312241c518c30c739c2dcb98b332d1b0b116e2ec89a4625e53ca291329658c31c5b96729655c20e20c9f0fe3bc5b9625254712f11e24e4fc54945106658c716e7ba2e18a3dc338b89492748386594b2e254c77a2622e35c8995b2e24ec1664dd170c748cb893b5bc77852c3a86125e4e90726658c3bd135b44111312648c41c4f88994f2369a92332c44c26c97887314498c135c618ef2444bc8388529248cca8e7276aca7a2b24cc598c720618649c53d7109f1364f4870c71491ae23c619225642a44e8a7b2223443a8aaf8599329a85884687f1625245d93a26421c60c9b95320649cbb1272764dc2d89b206588c32445d49d9271271ae30c911544ec93a8a8b8a78910aa3dca288993d31c1ee8b8994d445c658c326e31d0348d15) (br 154 (k 7 15 0x8f99125e4cc7b88b91f22a348bb2742693d0fa10e40c518938731468d9170a317630c4c8b307a8a8d6a7ac086191716640c51ac21766743c9810fa16e46c890bb23e6043e90723628899166a883dd151273065650309d0ee27c81a2e13e40c5187f30c778d723622a08d86b176c889f4546d2a491) (k 8 14 0x1525bc938b718e1520a32deb88c329a97a362cc2448f8e69792ba1d4c13a2142274274608a15158105d6445749593b26e305610958b307b8bb4ac8f8de0ba6ba8a4fc2446589b16653cc0a36b884289f1222ec59a9a8b89594b26e5a4c08b695d0ba16e284f72f24dcada8a1962dc628a32a2244618b31331332a4618b32a2a2a36828a3822ccc8a9514349421ee35c910a925654c488c346c2ecc08b31229989998113323e10e28d65166604a10a35444884cd712b22649d8488b7604a8a8e738628f7176296b691f23613a1364147b88f13e49cbb1662658118110a1a42a82dc4f89910630c458b34ad7124e5086b88720a13623c9389f2ec9145d15)))))
(br 96
(br 152 (k 7 17 0x13d1490a93dc2a4e71ae9783599315f2de3bca794d27a5b85994d63c6cc7393f2e647cc789620cb583795327a29c7b8e735d291292a6245230625574ac93981276276564548b725677a0a16e4bc5892d1ee47c55c9689316247d2317689865cde92b0a116e109711531a62ec3785d96eae94d3dc27e4982844992a4f8bb2c64ac51cbca9aa584f8831de4dc938bb2c42646392b48d0d) (br 148 (br 134 (k 7 15 0x34c9d92722e3bc4b49588317627c4985d8a935ca313315229c4a8a308f24e4b4bb1423ae4f92b12d14230c9d89f5ac0e273c5887d26e9d92d51c4fc5392b13e28e35caf92b13e5b926a584dca394d14e1fc4d8d324c3795309b0ca264548a1107266276a195d24e0e64cca496b2ba49d6d11a2a93e2d651d170a31262ba49c28493ada6049f09329a9596e2ba594a494b26e2a627c4687d1dc939172ecf7) (br 141 (k 7 15 0xf722e28c604828e713226c4e8b51ee0f752496a2e2a41ee538c31462cd6320c4988293d25e30c4d89314725e2c47d08b29e47c4981257305222c615b441c8b8b694e47c7b83b93327a778598f71de41ade34263c778f71cc05a22cb70e231c2cc6392f20ca90ef20a186978f70e72ca5243999320d454ac2dab788b0e60ba2744c89b14e1a47b8c79471ce9593f2a44cca985ba5e778418a70ba4bcb1a2e31cd7) (k 8 18 0x5c4699852921765993714511f32a314a91e4ae8508d71de17635d271ce4b423e0c24e8711dc2cca11cea292a25627c6b87d1861543c8690a713e6046b9421ae968c698109f05213e5092d23e4a8968c523e3cad62e618634d1f25aa3a9628249c9f92b17f33a4acb093d14127a23cbb48c6989e9732c247c47c91976b58698638532a648cb986f285470d3029c754ac5483d89b27ca11765b9ee1de51c4d8f711e2ec7389f16e588958d71a62a628a3bc508770ca598d35ac6182e208c93a8aa486ba5a5ba5e14e51464cb193f3024f9590bb2a42a43984e9864acc70958712d654c604618824dc9509f1864b47909b2d61cc4198f1a6978b145c4cc4bc998b735c5da4e8383a9332ca60451c4f92b2545485b8a32c663cd197f1864fc1a45b8951521ee2dcbb94727ea2a569d89317616e2a45da0e39d05))) (k 7 16 0xb10c72e2388a398917432893a9224624c45ca131239c16d5d06220418e8393b206a48aa1261944e8c0aba4ac779d50620c092751d172765ac49a924885d88192344ca490756449c3691b10227e3bd451221264aca289396128ab4aba3b2674c8859819514992e225662450849c898b34cc8b849976a295222640c49ab282858897a3628c8191316138a60446cdc9715b5492465652d0fa1624b4244589322a44dc9d8ef1322a463a465250d)))
(br 97
(k 0 0 0x0)
(br 148
(br 84 (br 93 (k 7 18 0x48ce729241c6589594f12310cac8a18851969c945266b1849c73a0a41c9793a22e41c14c318a312611e439ee10e1045888920a184838a394945c9d2dc8f8b789f2625cca49050cb2de57cb596320a23ca18871469b873a460a623c5b8cb2928b90725e0be8f89591f14923e41c6b20a1ee4149b92f2e247d3127593) (br 79 (k 7 13 0x3c9050ba638a70ca2d45b8a104484b2dc6591f19306e4ec4c8b51620b4458e2ac8498b70fe16e28c3f91632c1dc6588727458821c3598e28c588c385f1ae5b8cb43432c6397125674c4d83d27a8292f23e988829230872824c53f0a111241c828f2564414839170f210a5e4a12dd45) (br 107 (k 7 19 0x126434458a29170d6654b087924e22c5393113a24d3d0ef19628c1fd6322e4354b11712697820ab225629c1751b22a28c5144e92f27a654b6a821c4ac8b58710de5649914b2b24349e92f13a4998a12e1ac4d85b88f29c4496a302112454a1a762a65cc64d4b45cc7) (k 8 15 0x2c64147798d30a4344f42e82d16a0ba0b50d22a2156d15320a07ab88ef2ba60445a8a0a75b432c7b93f1044f47b8a72b24fc692c4434778f718e2dc9392322e16652c5192f20a5148aa9ea08c881190d6149b85885a0824cc8393b292a28a490d1a429c4997321a4ec919054c46c4a08588732963dc3d91f2da5a83d88b0de3dc869232dce707316a0a745c4596e5982f8b294308647c2f8a71ac398b331c434629450de14b2844489985b26e14c8b9de22e9796e21a4dc8b93f25e47cb307b0e63149198e25a5607322c5189d9ee45c2d48f0f722e4b88d07f23e1bc5094529c4149593d23e60c25482a465641c4a08e72b20de29c6591f48d9305f23e246318e711511e4fc8291f21d3b0258958de439426383789325631c8d8ef25e47c1bc9e8b11454d5172cc83)))) (br 93 (k 7 14 0x24e41c7b9434549889d09312e21c8f8894ac978b68870e647c4787d1962751712714f1362dc218b69954b44e92b45c8292a16e1f45189704f12eb787f05b9ee07c9513e13e6588f13712a23c5b89f20e12a56c4f8b55449307b8b713e49c9183f89f0b20f4148b50b55903a87f53c414b50d08312e21cac89b95924e8692f20a0975ac9aa2e24c2749593547cb3) (br 90 (k 7 14 0xa70b745c29e4fca39710d29c8918b711e8b8ea20e20e4547b94f13628c5f12e9589190622e454498a710628c6985d0e226439c8a93f20e25c9391f09c276264e73024b4838698508d321a3c8994549f91f11f1ce8bae24bc9f) (br 101 (k 6 13 0x4d48a8f720e0834f4b093711726e8a90d20a12a14e4d45b94f1421e51723e6984992328d3910722e53c1bc348d322e47c4e92aa3807a4588310e2243e89d45c8290d0870fa27493a0e2549f) (k 8 18 0x4ec4391f07f0ae2c627c6f25623e9aa2e25a49c518a112e1425bcafa2e4bc45c869151467783e9590ef4549e92320a45c2242489b87a49c4dc968a71425189b92d27628c3c98f2de6984587945c91905165390590d225c21c4b92f2cc254ca90d166b985995d2464348387790725e2589190d20e12d7324c9889e84e9ee3bc8392f4ec2844d8931ee61c2cca5a1a48caf84ba5e73a561ce49c9692311e2841f4738954ac4489b0931421ce28459a5626c2487f1128a93d1711ee3bc918a124e828124448a145493a0e4bc5b4509811361f51727cb712b24646c8b88288b8ea45453c7386f22a4ed2b2dc2dc3a90d10d22e9591b2b220cb310d2b251c2843a8368950b327647c539471d56d4ac564779064b89b91520a4ac8d92f23e12a3bc5385394747c116a39634b51712b21a839a612321a2852b12d1163a8979a62cc4191f28cc5)))))
(k 8 18 0x46c9392f22624e44cb71962ec39c254539961d43bcb717617634cab92d2e64543dc5d87509528e20c69a9e868b2ac8959731964ec9393f12d2d656450c9b93b51c6b4cc97129e27c9993d14f27a5b43789f4ad1539c8f89f9054bc2ec6591348d3911b2c22c24fc53d3511e4ecf727a0b2538a793e10e24c458479961ac3888312e26c5189f2d49790512321a12a39c538738b509a2cc591029584e86d2564f96e23e24647d2b21a11e2dc8992320a24644c8688758c9788613e4bc9391f274bb2a44d44988b2762cc829231ce29c99))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1 (Nat.shiftLeft 1 107), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2).1 (Nat.shiftLeft 1 100), (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1 (Nat.shiftLeft 1 107), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2).2) :=
(br 84
(br 148 (k 8 17 0x21c9d1ee13a234499820d7a3642c8b91a31423439877174a11471de63446c268a10baca8a4aba594ce90d0caa082289b0c61b42e88718e264628e211a2743584ea2a09d1dd172365e424c458db25e21e46c3f88d9464bc8d07a11a19c5d18a5089784d99d1047111b13b236ad88b89b0d61dc388c512695a82a283f8f729e43c979170da2de13a29d3b19641c054378870ba869171271ad0de1744f9ee45c71584a48d689d27a4543285d1ce6086293913a5754104e89310e8795d2841dc2e8c50e232cae86085d18a0281686d45c0c9490790da1c5155156d0db18e49c3b89305d0ca5e40641a845082194791b68a8234930fe878998f70ba36cc889f9912764d44d13342c878c106d18a42cbc995362b084fc8693b0f23284d22a33a4349b0da1744c887104278c71c559) (br 156 (k 8 18 0x21a898bca1e4d48b89d8ad8d651ca4a2a0292fa1742485110a194869794546293d6f451c9e8c522e28e43c898175710fe1444297d22a8b84e83d0a29a92f28445c9e8d099122645d6309e8ba144498c522c911612c61dc8b8cc89d3228aa82a288186d0525e49e86118a6443287b9332265f5612ca1890b45b84aca724428e45cc485a4e8b087f0a24544e90a5083b91720643432a82b687b8c527a4d49793b11526a315d111513b22e4bd490c231429c4bc8793b22a45c9593a508899471e64345c49e9972de8bac2b68411a44d45b879a4e39c59ca58538872ce52cc52264f5176045849e91526a3224bcb092750559) (br 164 (k 8 20 0x22c4c8e651c9793b2664acb8a160912821a52f46c6048d86b25e1fc8588311b18a1fc85aa68b8518f321653caf91723622c29c4989d30422cb28a32165088b80d2ba5941f8631e651cd084513b1744f4a11a41a48b9471332ca3cc429420b41ce4e982b6829c35a6645c8d86587b91a1493d2f211a4dca38c5624429220c64ec5d4cf93f28e4884698213b24462a4e21d591890822341685910a1024fc499371ee5748d99d2ea31442922a0a2a27a594368351271ad1a49eb0245453caf9812c26448592f514454a28c091b2f20b41482892f21636d45274a113327aa088388d28222c9392f5641a4978a313e5e41c87b97505246c52cd298528a5d48db225e46d07a48a6a18a09ac08c084d2da565411a922a5b4c11175850d) (k 8 21 0x3dc1ac419462564f46594e0c2674811a9226624ba853a4e4dcaf93b15d06286845d37126bc87b93522a054612662763dccc8ab93b574499754f4650f70620ce2aa1887f4f4868ba24e3dc498b191b0fe9e90a1ee0c48a8b89172ae9e89317912f1ee869132c2e888d92b22674438991214ca98a13745c898998938f74f5350f743429c36c63c4f8ef29c428934f41c4bc885314916044d49f8f724e41c3f8a72061671e69390727e31c818488810e29aa2a25e86ab212f196838e70a10ca244aea2e0ba0e4169912b2869035b444c9d8228810e2174a7a6e4cc29e664bc91b4540a64dc4d94f2f28a9612664e8714d545))))
(br 91 (k 8 18 0x8322e4bc828930ef21a45c9794120a408234ef1021dc4993644c2da4595927c3bc3f89f2842768792723642c8286f14913632c3f82f9270d626c3f9862724bc358c344d1711322e4f4a888ba524bca4894a36414ef06d2724f4949270b6214739051261fc9787927c9d1010ca1b41088d19120453c99937514ac83b92711a8992916326e44d1114727611229cba94b10e8788288109e4ec5b51124e4f92f4ac2084993324e2d2584e72221ce4688114b26e24c8d9332724d4a09111011164688114b0da5044548d10220b024bc4a44691507a2049c94b282ac96d434a3) (br 83 (br 99 (k 7 13 0xfa19420c8910f1044f88690b21e4ac8b98210622c0fa6184111b2c241a0a0e643c8d92b1067b89c89d1164f4418c31431868592b36c1cc4091b22a414958db28ca106d92b07e8a84ea2e46c8282a90513a508358f730446c9386d89ea6a4547b9428081747b905285391a44fc252caa8620c958609490ca1d4caa7a0ea4fca30e62364dc6d89491518254482869092ca83492b5b49a9420db22e42ca38aa1b63492b23511) (k 8 20 0x611222923489494109f17c2385e1de4a443c94ac22088d93f25e0c25084d0b61243486f13e26427c7b1b695822ce72764d85090121641477882ac226c4147313e13f13e658fe4ac4f44ec8119687865a366188891b0d613c52d0f095973286534a8aee58c348a109125e8893b1ee30246c9394b2663dd0f20a77873882a560aa8892f1de4f8278a121e24e7783f92727c408508e722216c9f89f21e9788da0a8b82c21ad4922a3489586b11626c93222869821423042f94709e3cc22a488990814ac4d840929132608888cb29226c4c98a8683f86d0ea13623c9120220426c95a1a32a4bd1113228426c2f9271062843d87f13a264c536ca3)) (br 96 (br 80 (k 8 18 0x930e227c489412022243488588090b5ec7b8948c728265455112104348619223a824427cf709a2e85b42f8db126819171de31c7511118624c978f71f413a2a85d0c70ba206889151ee3489489306915427cd297d175811290f722a22a4e89f4f42445d5b41544483b8baa283aa484687706a0fe3bc6d89a1443885d0ea67428c4985d2d22a89eada0aa674ca92928a5b54129a22e39ca19692ca11a1743aa7a4548194d40422a414808e21bc6186114624440c8b90b0554048a91a1d55d05510b1ee24c60c55282144489150bac08129150a24f4d09650baa2848915206b6a92188958931ee4cc978a32360ce1dc458630fe8b89f0f745410630c518db2366389f1174550111727aa09050690ba22c4f831c2a90322a1756d5244554144459) (k 8 20 0x9589d0f224440841841102194368791325b448a1a0aa6243d8911028790522625231c9f92b1023025b41ac9796d0c2a095529a86861a1e4144cd1316c4bc3064042c9411024487712f27e4541ea1e6d8d08910ee23d0d0f311627cb69414ac9315f27e6144d9831064dc9988f159404274174468821d4288792da12b126448510f222a5224e2be9594f3cc24c4dc998825b49782d12286a9213e49c82a0646c4cc24d4f26e4f44fc9989d07f0824fcad9594a44784796727a3b88336c15cbaa0646ce713727e45499873206504898a88aea521264cc416048d92b25e28221a20915234b685042091b014ada46d494548692f24511)) (k 8 17 0x10f13620626c51c18450a729d8f310f11a274478a7942499590fe28e53c4f86327214288a560ea1fd1b0f31424152745428a4544f8c71364e8990ee11a604479450e60750f6498992226d942948949270992724bc4286543c1429f9630ee4bc94a2227658c8a92722622225e49c772144c89d27c8d8c197520a46cac94522649c6da0621e5248a92723624e46c799032924c929434c51512c608d2844eb025642749d90d13e1fd271e60da1e44c86522231ca487728651c4f92721a9488890d2068d84791321a5248891b4bd01)))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 ((Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1 (Nat.shiftLeft 1 107), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2).1, Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1 (Nat.shiftLeft 1 107), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2).2 (Nat.shiftLeft 1 100)) :=
(br 120
(br 136
(br 90 (k 8 19 0xa32a226a45ca394e5545d8cf15515122a1ec1885a0e43a8551b6b493d07b08a544c0af22ca584b49472ea1fcaa8bb19e4cccc92f27a348b8871302352604115850e2348604389a92e29a92f2ba3ea5216b21caf93b11736c4ecba91b176978638c327640c4cc8a8890cf2764cc9595f1a494a7a26653c3f90336c4a42e946d4a9225221428c948fa1764cc8b8db24497a721de1de6795121e2ec18c9d8b72be43c4f8cf454124bc87d0e2948a3272ac913) (k 8 18 0x5644687f2524b41031de3e9121fc7b25e31425a81844a564bc9311511a4f8048290b21121646285d654164628610aa1fc4fada2543e9421392065449691b25e4a44f98a2044687f1030fe6098633c4cc45d3925e25e3bd5909325c4bc4a8390f64a4a316110236c4b88b92925e2048d897314ac89f30c44858d291463143588d07313e28c952b26385088912a22c6389789527c4bd17304a709519e45c0fcbb89319e2445dc48a2e5652f08b8c34bcac94e44c4ac304c32524bc9a8c710e519762264bc8b9331b627c498b695918657ca393925a4bc4a44a8a725e6d9351425184a9532c629c4f494a6a5b4ac8a32ecb7))
(br 139
(br 137 (k 5 10 0x5945b89518a2ec9d89d8995045495b139097ab65bcbb13236d2d) (br 109 (k 7 16 0x31cb18a593f08331ca088528a2dc890ca4b49581543c93f21c9588b07b25622c9b16e24e22c548b72742d4a289d1522dc9594e14e1fc3d8c30ea2dc52ca789513a2964d5271272ba3058115d5b49f8d21dd490c316e29d2d4a449c9f87f0c32744183f93f25631ca189d29c304a916e1dc4ac9b94113716ab297321449c618b721e9da2a10626c3f88b0f643c4a84c89d29c4293b06312a20cb712280903) (br 151 (k 6 16 0x5b88113a122629290b52527989c95528a5a4a09651821e62d461a52398a08b526a4b4a78872a62a4678c513530c418a494f1065ba3643c5dca29531770d2b791b25a50cbb) (k 8 18 0x26e63ca390118a0fe5b8c304e88113645437ac65fcc397b2be5d8618bb43c9d8548b540c27c509a11025c44c9392362d20fe5b440891524a396513e8a8449650895243b9474a460c4f8f316a1cc478c72a44a4c19471e65544f8850f33142449689f30ca70418a943ca388b2dc23c3b92d21e5d8778cf2d631cb692707313e30c798ee28a2faa492b2143bc5b8cf12230c638679762652d0cf18627c63a7621e4ec6795b1374e4b691b152818d628a164a38179470fe27c8a8c3153274b709b18a33c5b8628cf16eb38c72a49c8f2a581ec5088b29c8188313e286204428a109b0de5490331c13e1361dd4b4a4809822724ac4e93511e2a64ac7704695b4d4b393940c5388187f29623c3aa5a5d89696d0d21365d828a9695f1061fc2d97649c284348a95d4632dc95))))
(br 137
(k 7 15 0x584ac9010b54e4498ae8194b0a7e24c8b4c49b8618b74b42a45a93b0a34cc27c509392ae49c6198a28a2a43995724c9f90110f12220c498ac93916a999470619422544c8911261cd0136d2f09396f25a32cb293d16a4f8659b646c518c33cc638bb)
(br 135
(br 151 (k 7 12 0x6093b2622d4276b889d98f4a437a562dc2846a4b297126633c9d2b24fd3513117621c3793f16e146144678831592ed3525454c3053314516a2ca2a45b99924e4ea520a310a4ec328952ae5b8914045949d89587d10c4285b8d66185181f447946194c324cdb) (br 148 (k 8 20 0x8b0f628c4e8c0965132224c11520a34044e88095113a25454a6a08728c1dca985b56c28cb6a6e4c4ef2dc21c958a718214629cc727a2da4f4b38b7ae62ca8098136cc313127e3bc6092b18627a4dc778c16044f4b68c11532664fc619deb28224a31866d92631e16a53d3518631cad83a8a915327428454895112454a29310971524c87530416e4e8892d421c358a931c1a430498865404359150b6618ad93f2a62e6304c324cdb0cf16e31c778ae8b5146264618c118e3bc9fa624dca7ab222a1162d4548c74d4ae93f0c316a5749f8c118e3bd3115d2a624d3752c31c6185a89d2a6186778c714518e95b269ea7614b2c64ec9e91b13a5485aa7e28c618b893d11212e20c7b15228a454b8875202274b712614624c3c8830fa1fc388970712ce454b527e619b631ccb) (k 7 17 0xdb08f19c9f89d18e25c538a332c61852c999652ae5b8a327e3bc6d8c324c50860c4590113a534b718e13240cac8ac8672722750115f454c349ca986d8930a114eab933206958998b49572a6224999512ca264cf1868d8448cf13a4cca78b518e30c40454915266938548934ac09313a30d690a9565150932b21e44c8894cc9c90136d3b)))
(br 156 (k 0 0 0x0) (br 141 (k 8 17 0x1291126787f0830fe22c5196e4fc59c59cd794153c4f4c18a71a4938274b719e30261cb79472ce49c695b49884092d0693045a86f3cc5f4b892916f30626c539294c52f09983b85b2ee4b44a9221e66fc5b9374c4cf1270b7142525314bd350f319e2245383cc81314608cb4fca90a929653c5189f8a114e628b514f16a5cd291764d44a41f455ca798a2ec954bc61a5618a25c5195b2ee49c988cf14f2e61a4bb92d26654c20c519314bc67a5213319e4c49496e9a9de16a55ca58c31323bc2557714649d03) (br 169 (k 0 0 0x0) (br 138 (br 121 (k 7 12 0x9986f27624e52c5198a2d4438a58a790e4c53f0a34d410250437a4e28a2846188716a4f53f0a115229c6787712632d3527c51c5386f27a2764f4ab9824d41462f8a908527cb509710a61a560812244e88315226c4d4998fe26a4ed5f13e0d24ac27cafa762922744487f13627cb514615293877304db) (br 154 (k 7 16 0x32c33d3b20e1964ed272ae0b652c9e8a30cf11251451ac69985189306741c52c51a664acbb18e4fc4ec659412024f4408a912621c988a30691b64a4c312b18633c519764e8448a90971526793f14729e136274b709130c224a493d0d657c54a76348478b72ae33ca393f20e4ec41895854a76164a30692a24fc2c92930c770c314629c3187b18e2dc224a919e6596a16a20e18e5489f0fe24cb18cb14e2dc870a916326628a5496e30c658c728ca1) (k 8 16 0x4ac4cc2dc4d93d52495a4e1221f449a6e1260be21c6388b0d624c9993eaf89997118655c6391e2e6544989591332b22d4639529f8b58930989529f89b98e2e651cb29de4ac4fc51d6316e28e5ccb196b2861cd4b59c126b693113b4ac49c4ac771267781385d8a9174c728c50c5198f17621ca589da4e10e4c4a38b518629d3f12727e41cc714928e304938773bd590538b530225c639121e42dca914b18658c4d92b1dc292164519ad322224b896a16e24e3b84d1861a427d3f2741a45b9529d83d8b710e0fe1c45b93a4dc378a311e27c3c8c31732a4cb05f116112518c314e32c9336d29))) (k 4 7 0xac93f05b9292662549d4d430d2f)))))))))
(br 84
(br 72
(k 0 0 0x0)
(br 96
(br 160 (k 8 16 0xe21944c90721a1468d86d92f20e2b68d93322624c4ec8ba2a25e25a8d8e712645459c3bab622e53ca392f41c146468610db71449c8d81925438b3a1421c56d4a5450f71063ccba8592ae31c55c20c4da76194db1de0ba574e72921e64b4a982e91512a7389484b26620c7796e8d8b09570ca4f4998f725e2ed130b9949454978bb1ee1320ca1ea524b50d4c44bc988bb1ee1dc839031ce3cc27aaf9490e20ca7993b0b71021c43ba4e1262053114924e4c48d45559) (br 129 (k 0 0 0x0) (br 152 (k 8 15 0x27a4b43ccae94949cbc84990b0ee176978f344c1ee4e89595504ea7e29c9d92b4f45da5e10624c5b84e9892764b4bea5631d0b43c4bc1c96d2c2624a497d4342743889b0ca20c36c5189b0925f45091309d09e29cd3a767984e88d2ba4347989e8c72b29d8b884191a6b4c489d102a48a494285a2a0f31fc5d89315312a29e95a164bce70b714e4f44e8f322a8d88a96d14210b574bc886ada2da4345d27a4a89f11b0fe4ec4f8ca06536ca784ac2e91a27c228190ca5184694f2567b8738932564ec6394942c3dc6d88f0ee53c9f8d187ba5631c9f981284654269152da9da1e29239d1b5c40be1845d85b0ce25c5188b4349e8738932648d89f0f529) (br 162 (br 184 (k 7 15 0x4189b12a1dc43ca19674b426c5baca09a05b254bc8770a22e89d03534a1348d0daa482e8790a213a2342d28436c959c10538937053d13b16ea48820a22549689304a8ba2344e89352424ca108f10626c5d8a713a3142d22c39ca789f9634548b91b0a1a5a24d79143093236a491729e209e61265b471) (k 8 18 0x25a58c6d9671e65649784f8770de13c5b0a49266c4308b70be4f485851c93224792da27e59c24d4914e5b4a10770de20c448a589d80943cc09261cc1dc99254264104308452249d11b28e36c8591714f22a2dcd09812164986d93f22e9686d95912b2a6e08b710f2a616c9e90b25616e4bdc1594d098113f25649c859154ec969120d62dc8588383689d2dc6d87939c11a2d85bac6274770b71275b52d0c194b29ebc8978bb2968589d0da49a9222a4ac22a42cc09266848925a1271832964ec97ad612a1443c84d13a6d82fb42c28af8ef23641d8115b23642c9791729e13a7059d5954910436c4e88b12a1e42886289d11a12629c6289d11ad085a20e4546290b13a29c5b893654ae94210871)) (br 182 (k 7 15 0xc521a16e435790222543290f11b13e254a10a72763142e94913a1dc508458f7146564c98ac84513a9995d24c274b70a78f71460ccafa7e60436c4e89e83a194509592f25b89e95329e4ca1e13a2541944a9321c51b5c41a424c4c8da0da0d48a93a2542743688306d1061684e84505a20cc512abc85b91510627c8d8952842105d12a1c58d) (k 8 17 0x4998327e49ccc95d04f2ca66449c8dabac28b28a76748692d08d0931b6306665c15944b5692ba508b594712621e54c7393f58ca78538930db45456ca9b82b29695e458c9f94b2ba1cc7984986b1ee36d1514e16e29c9e84f0f5610db3064347106514e42c29c5185d1421dc8913a12e2dc1ac638bb12ec19992345aca3949264968878a724c10643cb71e6264499470858d626449a7a12651cf7041276306a483589d24e5b89336c696044f896896b1e1c42966957912e09652c4b8e72649e95d25a24c1654b47b87f26c2244196e24cdb08d31d0b15b0e251c9384687f18a29d3f0c536c1dc348478830d20c620c7723462a9250c5acad86b2e652c8594f286146084448790ba2348b10b28e5b9262ce27ce29711652e6574e0971069615490e29da2a16e42c538779c513229d2d2ce4fc2769f92d14e1ac9343d59))))))
(br 172 (k 8 16 0x3164cc879a532a4d44cc9ab0618a3bc9f8c7454b688585d22a2289684f22a368b510f17631c8381512618e1944163441c9f90f13e4ec3284345d8c716ab293560c3d0c717632c498a796131a65460d452ba8582f90f1161a45cc5d9262965ccc89612da5145a8bb39c3cc9995d13f18e2d5914ed155c44ec5b84924e26a6545a8a75749e82349994f08a1342c99626458c3b8a31269da1e4342ec2e84516a1645c45b9a12666548d4542ec638b996127a52431c4c886b18a48cb0c729221c9e9767b93f1041dc738cb09310e5d8c71c531) (br 152 (k 8 17 0x1b613c958a70a72568593f0e74548d850ca70a61ac4187719e26c1fc511a420c4d8cf1c45aca396d1b6434a48e72643dc4c9491424f8958b992b26632c288ef22c4e8db1332563064ac6da1e39c9b92f14b49d0b083116524658cf13a8d84eca31b60ba58c368a1236276524a31b6e2a2a11638a28d4b25e8696e06308242c45a1a2749a84595f19e4f45191b25e7383895f2362665850d32c60c518772a63dcb991b25616e4bd6d12722a4ac85a8a3022d44e8a312a13a2556d03d16aae86224e4bc29e5baba5c441524bb16b28e4343b9491361cc518bb2a60fe12c5d88d42c6bc298731461ac4e9150b65245250b0fe264db19610628c8693e46cc7) (br 52 (k 8 15 0x27e0fc9787f0830e642c8d94e43c378c08ef2161fc8a9262ba5ac8d947043216298419471bc3f86d95b26a1bc9d11a6384a88d11e14ca98830c61de1fc932dc46c8785b1e61cc418a789b20e0547f1332dcb50c51ce32c4c8a1a5a1763dc930952e651c6788706791713a6592b1764b4c515b25653c6584d13a63b3a20e1b6ae8ad94301d0936b5656549aaf21b652c4389d83793a2d5650b557431c5a89d8933dc67ada0d64b4628c72da25c33c9d16a10879873b06176498738936543d584314b096d12a1747b8932847108d10e24c4e8f70b70d61044f0ee1762d46390d29c22e5b8831531066d8cf1ee31c29c9e8931763dc678b518e1aada1ee22c2344589e24c24c418c716a5384548d98e1fc4e83f91b106454b711524d6d28461) (br 32 (k 8 18 0x53c9d96325a3068684e8c711a1958d07a27a49ca58db18e2dc49c4b8c7266838f71af2e658cb28592ba2bace8c992d2d6c884692d27aa4a362d624c5ba1aa084190b19636c4a8930932742748d95d03d09a2799909d05d46c9b93b50445c5390f2760c44e90b234c706321625c8d8a721e28c4998a508499372662c64351710d41c52d1b096a6ab88c18930ca3dc63ac2388d19732964cc418218a30cb0862eac649c4684186312a32c28c4aaba8d8108f21b64e828c8a90e49c1e98e13a5acd08672c651c5187905d27a4fc8597120e45495926574c50931c4678bb16313a24e2748a92b36cd082dd1725629e59445cb70de8d8a795d4559d50545) (k 8 16 0x9691713e1964acc722a57424c999760ee24c658a71061943683691528c4b44e9172ec2dc6d8652d44ac58d7124e45c5c4f719e38ac252421c8d9172ce31c4f8cb1b631421c8d88a19431c4f8c519624c9d1170de4f43b8930ca4e4b48c72654109311625c388c523645c45ca710f2361242989b16e1c4658c52741fc8d8a72d4a112d1ce1ce4b54b0c54bc3c8cb0c71265b4191471e654c36d5b20e25e8d88391739c8a93b05d8cf19631c73a2e4ac39c958c71968d863a2a18e168c225a46c17c2e88751c5b4d099d322168931c5410db10e20c4bc9311514e46c4685f12a0dca311505d5048583d09519628c8d13e6384485d28e28e4d88a96b28c5383c88913a2f22751508b42c9308b27cc507928626c2e89f14e11228c8d09306f1122347f23620c234a32dc4aca08772360b24e83d09a22e41c1192b33a644713142d28545)))))))
(br 136
(br 96
(br 148 (br 80 (k 7 14 0x1b625c3491527a09242c0d85d0a313c8a89f5b42d48a99d2da175310930e61241488913e1061cc3d8a712627c448ea0ea2241696a09a1d44485d22aa483a0ee094b686d96d3064149e8c21744f43988d0ba1ec4f8920a4208790930ee256ae8fa4a92d) (br 90 (k 6 14 0x6b2362b25190f11623c5389591714e434b712e101116564619490ba144a312e29c7d1490ee1f4988a49314bc4193d14e32a1dc4188b0fa664b89463a83493f08b4543988692b28c790390551e49f) (k 8 17 0x8b90d1264fc778c71b61ec36ca78e70fe3bc8d90f10f10f3bc6f52b1334344341c8f621e434572dc4049e87d13327aac92b1a927a4ac41a923a8a48730f61b69590d1764994615921a5b8931ce4f44ecb78bb22e5652f0ef414a7105073a9225e43c9321a5189b25c2ba8a93315d25c9e8ae85d27ac085182f87f18e8a8975649f12f2662ba4ed3d25a0733bc2794e09e5b8bb07b16e0f62dc308210ba24b0214e2dca993b0771762dd6d20a14e624b6a7a4342a64ec5b94f574869891049b89f13d26630c9783096e29e434bb12416e4cd0b0ba1045d89f0a5310b71492ba148808f23e92a2ba0cca893d22e22cac9051310aa1b4c09591de22a30cc728c45c8d88b1de1de519152dc5648a93127c8d))) (br 60 (k 7 13 0x952844d8b712d12e0fa2556d16eac89ba924ec2844cd4913f09e4f90d13725e8d91322e2062d4a491b18e45d3d40427e39c8b98925630d3d1026646943a89da662568da922f261c39c5a9491264ed3d16eaca2a29222c4d93b18643c2c8c70a12d48689590d2dd0b) (br 164 (k 8 17 0xa116a634be9a10a713e0c41ec2d12620c5504209e46cab8499762e89789f22e1d46d1571b61b6544aba6e13e9989ea362a246c99a5e24855c97abe2068b899a761332562ea2a2c87791b0c64ecaf88a9332ae40caf91736c4cca793b4bc2dc50895236276978922064544bca712a2c8fa2764ccaf8af8d616a2dcdb14f2762dc8d8bb4bc6907f1262dc628bb14e13ed683685d05d27c1544f90d0da539222564bc4f8db08f1261cc3f85a17429c8d8550fe314912842ec498810fe1d4538b71f41f49509f08313e4cc398bb16e2853d07507714218a4d8fa4a89210224c5d93323626646c6b16e4bc1fc628c72062dcdb1a56d0c1af242c2de2c93b2be2ed2f26eac86d86d8ea57c3b899a760ea024978b717629c6917d1765d4ae8a712a2fa28cae89125e2545da9e2c8a99832ba57cba8858bb2665c5735e49589d8b70b20ea20c508778db244a345531) (k 8 17 0x3285d1de12640c618731062445d9020fe1cc5d8751332064bc652543e83986d1261ac2e8398930ee2443f9022545b93e30a25e4144a8979de2ec4b4c74f4a715d27e4b49785389b2d49987d11a2dc818bb17525e42c5385d25a2d48686d2b25543e8815a4691130c2594408952aa5048684f4a31b613e42c3787b254504591a937a594a79631a4204aa94114136cae8fa95858d170ea4144f45195328e53c5b87d4ac89a360c51764890b21a064168694b443440c650da25443436b061ec8d8ea899aba454a08ea22a2ed1718322a46c9b897a0a1d41ec499950930b4ba981075302aea7a434095411542dc5d88b981574aa8d227a2ec084328491d52d5e42ec6288ba5e4ac4bcc0aba2364dc58c6d8aaa5e1d48d8fa255510d24b56910f12e26c4f8ae8738b64ed0315f4fc8589d8b50e62ed1319d504a995115d2661cc5a89d88314e4cc9f2be3bc5da5e2762dc818bb04f14e2d44bb5a9690556489))))
(br 80 (br 91 (k 7 18 0xb491b08656c9a93907532a5b52928e4c45dc9495b25e1644294729c4e493075252024ca98a0f24a420c4382f2b61fc5393303a5744083c87526616ada2664a43c8fa2ba4e45397525a989b60b64aca7937082164214a492926e9892a1330b6858852722ae4bca70811a92c68d91332a8b81a498a3655c879de5a89f) (k 8 16 0x7728e2549791b2061e40ba40c9f87b11a6d87d0ee30e06c8112a498cd92f2362543bc8789525e4fc96a724a4c51291b60e44094712a1b62053d0555842449e86d92f27e3bd392c24a4c51121b661c8d93f1861240648da925444c53910b25241410c8b1b61b651a561352625a46110ab085189e90232a349126394e23645c998db25e30c1b68193318630e51b520924a48aa6227a266bc87711627aca9690611b61542784914e22416a520e49c81dc459121fc46da92624a5490744e48a90311512e40c69226206455bd0db0fe3bc4788b0db29c9114912e4053107d12e1746d8770890a21841c93128c4f44487755c44c6d92d40c8d8f627c40c639869a89e88a93d1fca89010ea2925a49a9032ba45445c80969266455950d244879204b5)) (br 72 (br 70 (k 0 0 0x0) (br 81 (k 6 15 0x9e92b0e60e6498bb1492c6454818ef21e46cc30f62924bcbc9592361b65392d1760a83e87b1de27c511632361ec4f95925a12b30cb189f0f64b5390ea1c82f9032243144087b13e2a24b4538bb12b2362c9864a879) (k 8 16 0x9886b36c978ef0cf0fa1a44bc6da7205a11c2184105513c894d44050d12f0ea1a4438610fe40850c349161960fe25cdb25e4340cc3f897a1a4ad330e63a88b91b0db4ac4188793326e0e48692f06b0e611c41a9218469204a70f212e3bc8187905d0f20f2479162b2404858ee21618cc30db12e46c7b26c8989892f09b25e99857d3340c1d49c87f14927636c3a97922e4e4958f28a84788995940c1253333c0e4a727c45c9c95127a22cac90320a11633c818b19591ce4148b91b20446cc327219e1d49792d2b222c690cf2249512f21e5444cc318ea30c30c3a933136224ac88e0ea4b8868b1a72564c529c898bb96325603a9c83b88b2244b4869315644349c8892b2979132d4bb))) (k 7 14 0x9e8ac8d25442c830ca731c4f8a30691e44f49784593d27c31ca71032920a42090d18e32c3b9370aa3c96a0d21644f98a1166541889c8825244cd5925e0d62368188b10b31c9712f2924f4ac88b18e5391312f2724d49d93325227e4588991b40ca30949391ce24cbb19e21a28c6d9352dca885d90d16e44c9793f2a2ac8790a721e4d4ab90318e3492a27c89))))
(br 128
(br 93 (k 8 17 0x8d90b0a72ae429450ee16e544459ce40c4989793518e40ca312f21e40c4bc4a96b0be43c478962ae39c59c8991b40c6f11306d2265050323444ca283b94925e21c4aa2e1bc5196e4e88188d9592164a4978962dc1c88b19e5a89a90b23645c5f49a94125e3dc46c6145389b27a5b517664491312da314248391462d43111b544504b693d16a5f49b93128a18e49c5388f12628c5a93112a2c86392722a54cd6931131254818c51a5690690730ce20c379ce32c8791318e26a43c5191340c1a4951bd22a6549e96a448ce83103228ca890b2264bc57c879132a24a89798aac9022260b24e4a08a31262b2534618872541c8890872d50d0e724e4cc8995319e5348da0625e69c4bcd38730a61ac6f19623c5a8b094e2c60c42a88b13a30c3f86f11a1161bc9392f2fa3493616a26c4588d0de16725e44c738de4ea7222517244254458390b21dc54cd199329658c8a89112f13a348a745c7388aa06564c1) (br 91 (k 8 18 0x44c89102312204a492927c44c9c94d0ea42c948af9492522048b25e25e1a4b69310530fe10c3d8950eeb7844c97a8a1f489102112624858812145ec40a2a879b608144c4e44a89390254d0f45c32d1b10d0f236c8d83089328a1269a8e722436c9491b2746284389d07b13a9a92f12a2049391322a46ca128c43c3f89b13a22c58c4788b14e46c879021291dc2290b25e44c438978a72050d07922e44c998a12524f96a25208a9395d15d16c858691264542b22e213cb99654a486851b02879131571364dca3a2a6d82c92f2764348a84a88b26e4bd1b0672c69391345cc1) (br 90 (br 129 (k 8 16 0x9116313a204508508b2a488994934a5f42c83914228d3916328e22caf912272564869472be18627444a269389b88127e6f45249f9635649e8a48a32ea4d52739ca989c88b18e2ea5f49b09110244c4c8410ba13aca9652d65a44f4b38792d65253949c58c679272ea0ba2845909d0822843e8911024491309b0b20e4448a10a144d3904e92227c4d93f1164ca6a8b8ac93f15944c1fc4ea4e32625c4d4ac9372f24e4a339ca990f4cc224b49151325551b) (br 99 (k 6 13 0x9e9150fa43c9c89b1121dc6588787b13e43465a52214204ac90d2624d44c8b584c95f2b2a59532864dd290c326e55c3f96f10e89a162da1e4204ca98110e4dc9aa7a44c25221c9a82d0fa44ca11432965399621517) (k 8 17 0x4b91b113186258a49510f7332544a48715653507b21e46c8992f12e55c6784b2241ecab863304524ac90b0f617c6782f8cf10a4c8870e74d433c21c9714e39c4b22c488391592d22b23cc590c21e41063a8518871ce4492e26a5541e5491ce214a89321125390229e2b2989692721221543e8712722649fa6a39c0727381699509a264c14a43cca389e89d1311641c87d0832660ee0e4a1933525591331429ca6a8a89a8429163dcb28a99470ea4bc7b9428993e05d0ea51cc319e32c3d88310e07e51c3f8c319e32d1b21e05a1f4358872fa0e217444a6a2641643c92244c8b13513a284a787709d29e1dc3e85d1422c88a99527a448790c30824c90206b4d42e8509670c630c5951301726a44ca3a7e3f8b693b22616c44d2727e2148b27d17))) (br 83 (k 7 17 0x824a44f8992742644a94628446c6590f1692722849513e4a46d89910d1022645094922a36c8d9466188919e02a891132116449152844fce745cac86912612228e574aa96126222c690331321ac5189112a5b48a93124d0d304264b688127e3044d44789b11218ca193709d4a50b26213630cb0a1a1828a89fa3610628c850c532c36c8587318628c4193508b28a4a89c9291462647b8db0bc20c348f708b21620cdb0e628c89284c7) (br 96 (k 8 19 0xb487913229e534d39472a63cd4912a13225440cc096512ab4830d172762544f9035252707312e49ca4a5e292998639431e620ca996b18625c97a3629e0e44d8831164fc36c3d93f1749387925e14b09e154a287d25c6191724e1121fc3995d26e5ac3785d31d0b07925e30c63a363dc8784987d27a4aa522ba4cc4a8c724e18e66430c6392a5a51309727e21663a1e46d3109328e3dcbca2a25e4f4b294d28e4a44542d96511a4bc27ca390f2265548a93109f24e4bc4a8ee30c5d0353425b49f92f12244c8a926868a10c30f62645b4b494b24c30c868869630ea254c28571dc29625d3b27e624930953324fc4b9852844343b89908928449a5e8784989d2f243c98937454db14921a6389d89313136ce713b27a44c8d92740ca3) (k 6 13 0x1470992064ec26433a1a44d270a12725c4aca2a1026d8898a13cc3c84e98527259c8992721a1e4a4a5e18e40d1b16324e31ca491b1670fa614ae9350a626a49ca598e2548d94227d29))))))
(br 152
(br 164 (k 8 16 0x1ce1ceac97129e29ed393713b3063ccac8492e25d5470db15d1ce36c4e8b2a08498db2b228cae94513b29628ca29a5235290b51325449689315d2c62dc9995f22ab989981a4a2a529388f25ea78948bb0bb4bc9395f06f29e4cc9389b16a1ac618b736c45a560990da2344093625457d2b31d0b0a71ce4fc2044caa23cc4fc8b2663dc2dca789d29a39ca992f0a73dcef18e8d88587b8a312a2645aa522eaa887990b0d226cba88d06d90242d890595041a5294550d) (k 8 20 0xc749c9793b25a16e4142dd0b1023dc5d89344c664368811ee29c5d97925e8791b21a0d24b44988f2663dc1425a4f704ecf736d2f2668783f95325625c4688b0c70824ac4992a11e26cb50da2044bca742c5ad1b0a712d3222683910b2364b5514349922a2264cc9692714e41454d0b1761ee2ec878e75e40ee26c4698e24c738ef09d85d0322445a8b98e716a269462ec31c7797329c59454a8ab22662544bda33122bac08ae8973324bc6196a2dc9381cc9992716a4b893132738538bb26622caf84b9ce4ed2b0952a64dc9d92b31c36ca793f12e2ec5b43dcb695f2b631ca894f27a6049f837254a69423023bcb086d2565bc3bcb492b4f53b43c4fc7b8ef1b616a234778e71a424c7388a1de2167b8db146aea2a2563dc6192f1161167393f18e8d81843b8931710ee24d6d11a1a4388994ec5d8b543529))
(br 160
(br 172 (k 6 11 0x4145da2629c5ccb29a92062c62343aaba1c4bc89d88d0b21d479879af2a48ab9493322922ec5b81687d1222ed6339c38a4e8a92d) (br 76 (k 6 14 0x39c8188194744c6d89309305a3140c92d12240d0d0ef22e1fc4b8a31124f41352d2764340b44892649ca70bc85909a664448b891a4dd451071f4a1) (br 164 (k 8 17 0x2dc3b8a12064ec639171172761242c89d36c7b88b88b859454c8a1a2542544e89d91531a2742e8921de53c7b8db09216eb284539a714d09125352913b2c649cbd9772e229a9690d07f2c64344e92d71446c9986daba6744ea2a554910bb14e22a45c9d12a0f3254a588d13a36c7b89225a45c8d83d92a0c46289d22420cb893b1e60ee3ccaf8591363bc6390749c2dc3587714240ca78c721a52c7ba3624e2066d94b2368b8aa0c63cc2c8812064ec6384e90736c7b88d9171763dd0d1f408d16eb199f2a64f4af94b11b534ae99d2241b68a8a713a2c629e3dce299f3625ccafa2a4494d1f5296044bc4a8911863cc2844916e1e624424a5a18e2547ba5224e4bc6d8931ee27d071292aa594128814356d) (k 8 18 0x26e5848b87390312611aa28914149589398f25646c4684ed370b646c48b029e86d891302204ae84ea8e58c228c0a2a3dc95b3225649c9e92a4b46f4ca98123640c4a92d434594ab91b22e6048188d94525e1644aa0a4b49ead222a22aa289122e2ec819810bb2265149b9052666649792a1763143b86507704a4dc5520686af20f636c5b8751262764148a8712844f48b91a1de6743884560456d452da1f45145151522e174168ae9ce5943e93b25a115710212da5c42ec8289b112bc8bc8892760c87b83d8495b414e5087139c9d8fa24c9507d11a2dc4a8468951dc3883b8450aa26e5342513b0e4b687112a4992d43529))))
(br 80 (br 74 (k 7 12 0x8d85b2925348b89d1264141cc088399169582e9630c2274a492b41c4f44ac732b63aaa780510b1260a57102513231c4b8731e4288d09490520e4498ba11a26428b022083a8930491ee42c4f12f29e544a284e94f1ee8d82ea1e45c534a28829585b8491ee13a24ca6a1e45c770a289316e22d2b41c7d) (br 164 (k 8 19 0x42c468b714e314448b51652d651c49c5bae646cc3b324b436c3c9171122349693d2cab09852e21ee8a89309596129e1ecd297130a27453cd6a5a6d85d1ad34a46cf71a14541d1712ee4ec9392f22e3dc6388b08b1362dc5192b0f645cdb12607f0ee18c4e89316e6d8c7146332615ad0ba454311f427c9390b31a1041bc858933dc5fc619932862dc1cc2307b96f24e4b8b71ec0895743eb06838458c198e2dc61a2e6d85b91b18e36c1889928d8109d11a0243b84e84242c6383e89a01a5ac5b8670f62c6048ba05a174028aa23645c5b88b06311608461895a0e16e30d1736c492e218e30c4f8a309b29e49c8b8c313e6d8521b6314469632360749907d18631c5b86388b18627d631e54509b0ee22c9e8c71ee2a258ca295f2661861d43d8b749c25c9389b1866384d92b18e45a1613e1d4348c70de42c498a289d0ea31ca34556d) (k 7 16 0x4f1364ac7789f1ee1c4398c312b13e4989d8ef23645c6386392f27e1dc8b88b83985b0c73dd61004778b890b2c22a91565427a6d81684f1b61c89f5b47507506116e46c2a8890b43896a1861ee1cc498c311685845a564548d83f8f723622c6d9de27e28a1c51527c1bc6d89f116604a5a2e25e28cb28510c21c43e96d22a11a31cf713e28a174a718a28e3145a8750931f4995c431))) (br 93 (k 6 11 0xbe53c87839d1b08943c9511524e5b4c08958a30ee22c4a83924c968a7434514a99810ba58c4e86914e13a3024aa5a39d17) (br 90 (k 8 21 0x224c283898513e8a85848b11e2643884527a8790b08f12e09a4f8c31322dc8584f94e8681e47705508a1f42785d06a2963dc2eafe20e22e2644e90b20e584c293d21ab7a4e1ee36c27451c9912e3dc4f53c2642fabe3489f08f13e0faa883e8a7434b090b0290921d44e83c8aa3b89907b16e1d44e8f714e4bc2366648a93a3dc5385216e29c4b86a34ada2961ec4b8831162dc478a314e04d29a4f46927453c4588f14e28c0642696e1f48904509a4c89f6054909d1121a41ec9725629c4f9070b72568591b22e7386390d0a70c2264228970858a706ab694d5244bc448a7434694b420c3b8710fa0b61dc1c9460f64fc9b0e727c1869d89f31c1fca784b94b2ba2dc0f07f4b42dce701d0d63dc4795f31d0b09943d59) (br 81 (k 8 18 0x4b8510f214e3dc99a5e23c9f96d0db13e2242e96116e3142a82e8f70991042aa923b8448993422dc3144aada4984996d4b45646d8c309521a5b8868291122565b4751591ec274b71dc22c2f22254536cb69810994349f8c093f0f40d4b692e4981b416ace5c42553f21a96a1e39c16c5cd6318113e9b8778772c622c499592be514c096e09e2764ac498632246389b234b68a296d11a0fa4489f0ea24c9d1371de5741f43d8771592764fc4f9ce27816ce72e20e43093b13e144618751264e879114114d29632ca2c61e41284d0aa1154907d0ee1045b02096e498a48270f22dc154449810c210493234b6a1a8a8ad8ef31a1de57559256274c096d28a1d4b8a0a1125dc9e94f14b4b48a96b1323cc3bc61a5631d1b) (k 8 16 0x15d27e0d6379470ef5644588a8ba12a3bca188689527c564c32162925ac9f90522a4ac4590d28e174694ec42c8684fa5e099112604a289f5253d16b0ef1862092a26e43c9789f27eaca5a0de46c4a95921645ce710f29612a8689720a4544f92618a45421a3bc9686f10619c6907e448b19330e71124349529c52c959490ee3bc9e83084544487d04a6d9162553322e25a1369391b12a6193a07a4548695d2a65243f92624e30c3b85b0c61ec4189303c88922e13c93a8a4348b27cb7)))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).1 (Nat.shiftLeft 1 97), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).2) :=
(br 100
(br 93
(br 83 (k 6 12 0x58c8f8a5a720865d49791a19c2c63b91f2042448289a92727213a808591822051f27c204349610ee5041a49d20a638218810ce1646092943431c8688fa2e55d11) (br 81 (k 6 14 0x2a96710e03128e21cb1922164c524e2344e8c109d21a2046896e10a25e434c52064450f0512b22041684d222102234939361dcc7) (k 8 15 0x20e43c3886d08f1744688287718a428810510ba2048988f90511f0e46888288754445c089791a244d152441223e901102468aa0d623ca8871092202204444492523e8819133146718210e16c8388118e27c1bc4f91322258c13e8890119c4911e11e12431c4f9021c485088a2e25e8198a0822042f86f20e49c3192b0711024ac9393e23c3f9822063049e8a890312655d07236489361a22968b82c85b4a4828b08850b6204b708e29e41494a0e4444bc4392b20a19c838a891f113444a490513444c688148590ce2063190e4293e1a21048285710e41c9310510e09e4148fa2e44c488829170ce41d03102092244438810d21cc838851acc510331a2222dd1312620e2f9271031a29786f26c1f42686911f226809410532925d491818ada2151116d28a214134510623044893e0b245c1d8290c21ac8a83110724c489a2478ca87d08d0de2261ac550fa4285b14f41c9789320c9d)))
(br 89 (k 7 19 0x23e59c778a70a12564548f83c91527a36c36ca123e9491143c29c8f89b0ef16e27c4d9429383c91314220449c3e8810ca58ca71368d9031050830ce208772da20a3e8850439412025a48982d27a4e4208c15b43e9420ae29649d0b1de4049b12908323e8090b075264468c21fc234ac83d11e4143e94e638c5) (br 81 (br 99 (k 8 18 0x2e8a69512144688a9022161dcd11032764449492703f4fc3593627647c8894e1364d44a49d86b10a2040ed2723e48c2049b2743044e8a129c454948d11368083790f23e1744c8730ad95f23e4687329c3b8a79412c24089b1058111e0ea2745085d0da23e1b43c9020b2454689412222024388f9911290364392304f26c9d0f229c608919412045506088f8ba29248c4d86f0a21ac6893a2ea54406ca48d12742e90e508990b56d05d11e2044c84382520a47c21406c3390b204918aa0b41a24286723e2f83b1052164d43392310a4ec3691f0f24785088126c9d0850a22041bca388142c3990111313d47c8f0c11dc4d8d60c20b43985d0b61020e88f8990e62052b0991dc4d94ea285144081908126c990da21c3c86b11e23e4690310a34559) (k 8 17 0x32c2388724e0224443784d10a1ac3b83b9264788194705a49c3f9451110888ee488aa1648089d3145e494859091264808488510ce4a42b88118a4ac6b0d11e65648689d91f0f24fc688a112f23e444508d15b48685a25e444910318851b61b44f84d2743a89321c4344f89149c8f43c4d82c89d08d12646c9387f2026889b10b18a5d4499812363043286d09b25e46959434b70991222043f82d8489491822043787f1dd6104092f20218d3b0fe5949b2560871362349da4e46cb709910259450a1e21a4543f88289d4e41ec3fa5227aa09b647ca7)) (br 91 (k 8 15 0x14e27c3f88f21e46c4d85387f1021ac89a1a142958ef04788d4f44ec9c9114bc4291317327647c4a42288f26a9e8852267783091526a4088783394e1fc414a48790b64ac9f1369385390f1361fc3ca364e9591130412724a56d0d206f11e1f49e8ee44c33a1627a1d4359151062049187718223d0108f901134898879391a41143090a22652c309390592ea8882392332a1f44d14502f53c828622224290723c3bc3bd652b62c20291f16127a9c80e9132b647c47c2f84f03631a9e0872220c46114929e13c288535145249a8611a48391e5093a062284218750772223c81a42293a1ac8511305f28e19c572de10e4a4b785720a1e47553c524949de4d811e4285b2224e8a127cc7) (br 66 (k 0 0 0x0) (br 83 (k 8 18 0x41c4ec658910b64bc8b9412524e44d9b64145849588292f2567789f20e3987791f09b5148292f10116113e6590523e505271fc2443e9450da1644a44a5612563586590201632c9f20e878348cb46c2521de5086921641c1bc348911028689f49c2050f2364444443bc8890f1021dc5091b4f45d1110da58ca29432c24ac8a92f21a564408d62364ac88a0a608c29511362743b8a110b21e9488892947c0fc5084e8a107e305454ac19cad9751821cc1843d865102b686910b2220c20f51f08d28256c1ea52b18809390a12e29488d514ac81d42d8612843f89b11a2ea7a2641844ac809350c24e46906329221649c1f8fe1bc771290d620c9191710723ca11291424fd1136c49c9f87d2a25144c8592721a4a484e8590690ea1342e90723c4c87d28427511414c7) (k 6 17 0x8d92323e44447d0111f0d66142e93f13a19c1d06b4344fc9b2160ea1cc349050830ce5c5130ee0691d43583d09a2348792f20e244db21a4790308f23e7789308a84f1060f43b85909a1cc9318e49c9f)))))))
(br 104
(br 93 (k 8 22 0x12622297863a2628c9d0c713e18e18c4f9310e61d44691f28a16c4193a2895905b117524498478550ee9684f89510623c9d10f28248ca3946488978873221f42e82a9155444bc8591b24e25c9b12726242c9a95122227c9512f19e2143a85f14f2ce27ca58fa25427c5b0d61bc418809151064445110313620c9127444423e4c49525c839822224544b88f91128a4d49510a5b85ac912228286389f11326c2148308310e2aa888b18864a8b705f0d657c2149194720c378b70ee19c6103125e254a08a8936274914e4490e210a51c9a84718e28c11c7895f27c33c4392614648c9e9112622144991e21e2464288a92324c8309310627a28d632445b859c9e96314641cab90312648911564590952ca5a43a8989632464b4404989152f622640559244cf0e0a364b4c705b0da292564368a4a364b82e9590632041d4970d66096e1cc69) (br 91 (k 7 16 0xc711f25c478692d25645190b13624c47cbc99524642c42c8f897126ac9052221f447c3a8d2468194a88c127c8784383c93945c9e91b28248c888770493050112642c1449689306329a43c4289305b08e15c498370be4f8f20a4a32545b49e94127248c8283384198228c61ca88b4915262524339823aa160a32728f90b24ca1) (br 81 (k 8 17 0xa59a52f251ca683c92d29a2046085911525e414991fc2542384090e14936a3e88f12a3cc98a4e4e84e94d20a52c9309d86b2644689111f0fe428318670a21ac4089d9226584c880a4e4a8af83e91110a1ac469632169d9591e61032748a90b49c144888790792140a90121c8f07910e28e444609152020bc4381f88525e404819323f8a125d0f13b12a27c4687b1110ce3c8368850f21f4a096916448c429030b219c9907d10a254a488f93a858a28951821822c83910328e524859328098e26a2448a93d1471e616c888722a243c9a91503918e49c40a3e2464bcaa92d0fa27c8fa223c89791129a25e444395244d49c83924631ca491526440c415270f324e3b88714913210e264a4a3e4e84f89b0a249c49c9910a504609054547f13d0ce45488833b0e22a4457708f25e414888990fa1dc2844c87719d3f24cef) (k 8 17 0x2825e49889705b1e4a4845436d0f22e524489071d4398831368582d90b13e4983d8db12a2449d03e8f213c9389910e2b252419c6090f4c4868508c10ba43c9c88745426d010fe26a44442ccd87f1111421694523e4d53d06711f45cc784089910619d010de46c87a264e98e22e2145087921e5049c86386140478856c2b84f3360b45ad4523e0de3e8f211e56c808490f24541bc0bd6f43c2b9b64e83a8810e20752024448a8f2608fe4b84bca58f21cc3391321e36c4542a87d2b21828b90f1d424e3c92d11347c214a28810aa8b88991525e2748088d3047f27c304bb9262724b453d2307d45c8d83b96b20247c8d90f44c1b44290e23627ea793b1265b4a288591523622e525454f45248884189e29eb389ca2e9789f89f1e64d48794b24626a4fc8f90f31c31ca58cb0f640d1744c9d33cb3))))
(br 120
(br 76 (k 8 17 0x1d42c84b92f21641c6783a86b20243c4ea761de1dc6790724c2448596321e114a89312148d89d89f89fa7610c9112e59445c9f8c113a818819070ee4991e2ae1ac9a8931de1a4b694207f18e40c3bc934d49b2d496831c81a1e22e27c47903274454328532b24a421c8f1de44c819232361dc9308320242c8789690e10a40cb513a6796621e4ac91842d272528b9311de09d25a4bc919de34c49c8789d12d13a34d2f45c6b08127e4bc3f8cf20e3024b4ef12625a27c7789324409a3bd2d2ae4e90e25235a6149a9692524c45092b49c58c42895a5a2851704daca40498893454db29c0ea508610fe11c5392d1010ea0ea4289590b2ce9d92d31c4c44889307d14f28442a1e4bc8992d3bc4f831c919421ac3b89b18244c4ea0646ca3) (br 60 (k 8 19 0x4ac208c50c627c3288116322649c4990311e4f4454318910ea4d83389b10224c3a9422341d45651310e4549490f314ef035a021d4c72360aa43c1ac23cd313e2044b85d1368082c8ef13e454188811d4498208d893620477836b2a0532844789b1023bd6d13e4e84e89792322e20c329de1dcc52b25b8498c50fe20624c21e4a47f12626c2f8ef2dc22e3192310224ccf08122e18c9709b25622258c8089b2564b426c959b69489f3125e42d12712627c27c8b9b644c7d2744d4c72b2234b30808b31261c46d0fa2da51416e4985d11e1d4590fa5084511b2460a426c598a31261a50b204c1) (br 156 (k 8 21 0x11e34c9a9012922025243a92e574638771de24c6286d90f18e22e49c9193d58ca71352d44fc61d1725648c6395b2064443bc418930ee29c6392b2263157110f126624b891108229c62aba124188378ef25624c3987716a0e62024442c8732748983a40c638d2174222ad85320618a29c4f8532062a9492156d09d10f2925a54b25e28c28c9394f322584499016f40e4312263e89392f22648c8b88512e2564bcbc92918a44cd310358d4513d2929888087f07a314a597119e4bca28ac89f0fe36c4ba221de45c9f88722287848cb190f26245ccf1032c68096a1a6274889032264b49789e89b0ee6788893522e879760ce10c4b8a71de13e20251c7792314e4e96312b34c5928c91) (br 148 (br 96 (k 7 16 0x1271764442843a91127c4e9310fa564778930bb10121613e4d88890b21e1c446a7a6389d1112b24bcef1ac5984c46993d24e25c4d96e24c1a43a87d2d42ba6541844eac61f4c094545c7792709d4444f89321e509b61421dc21e444ef16e25c6385227ca3) (k 8 17 0x3489309213a2dc5a8b312e4f44f8c74d4274214888b727a41c4e94e2cc5908596a2142c89d1a63bc21c5b8a713622e3b89d1a63bc2d49f52c5149d987256216838d328e49c968919272622349f13a9e8d614e4fc4b88f11716e404a787316a6389f1de2169384288311e25c23c398a892e11e25d3d2ce392675312564e8638974041a49343cdb14720220c698a70932d43e87313f2363b8539310fa4f8ef4bc10a23c4ba1e4ac11a2150f24e6389192713528a2222752b262879de51849c3f8d613649c1a426d5d0f64ad4b31c3b8878cf2025948887713e1148709b12e2742c89f36c4442b89722e12e4ad0b2b622e8089304905a20c4f82108a1b44285921cb311a31421c9e92d1261dc468c72ec71)) (br 52 (k 8 16 0x29c6985a9222dc404c10b528e4449d92d08314e4fc67a9629e5945953528a4b52f20427a49c49a0e4444ec9699e818538a3a2e0d64f51516e7785086791126a19e2e92d4f44044b87f19e2ec4690e638c192b0a71224b5172062622dc539712ca14e9aa2a27e42c4ed2f444db1650521f48a9310cf22e444711360ce25c6d8750fa32c25c778cb2dc31c31d151de5a94216e2ec31c8390f20644ca116a46c664ae8b51024f531222608538a122611545c8083a8a11a625e8096e24e4c48b92b2224549aa1e6d8cf20e08f4f44d8cf3bc9d11116e40cc55a429cb193b11a26caa9471e624c808750fa2ec4ec3a8b718e2ec679112062162dc5d9365a89390331559) (k 8 16 0x24e29e4fd2322626a4fd3107745449c389660863bca31071273bc519532062ec5b871166628499311e64448584994e2ec28c28d150fe42c4996a6088d10b22e22e4bca7a222164548d881a56b6829c9e8b349c8db021de4bc8da620aa40432c9d12646c5196a0fa14c3592f0b316e4298a19e23c40c3f93e46c2d445c9d2ec45c959272164548d89d29c52c9591527642c8d9464888388392f202939032363cc29c839032b610280881a7a46cb2a6a0d631c65863a7a28d1512b22a46d3116314e45c46d6d444a10b321629c4988391b22e5a86d1072364bc9893a284c108a93e3bc42cdb1510ea4546d81392f24e4048b9031064f8b32044c48590109f1366d85a89f1061d46b0bb22a27c3a89729cc109390b2364545d922174c509592f22a808c113125a51c6d91530a444544c691106b4552b20e538938b7314a112549))))))
(br 136
(br 72
(br 60 (k 6 15 0x498cf13e40c3f95923619e27c8194722a46c405392f26f53504f93a136ac86213e5648108114242c4998225c1ac8595912625c1dc4389747c19c4786310e24c828773bca3) (br 172 (k 6 9 0x9e90d1394b48591f1152922f25444550f3bcc109c88f27c4d96a2923144d92321a5d88f8ef20a21e19c4f8770db21a40d3b20a13e2141e83327636c87164a3) (k 8 17 0x14b2561042e8db25e03a9e8ad8978874ec349053144c4a58d32c61b63bc27c6d83112a33d634f44d93a22a4f4918c994e22e27a52c9f47c4b95102088726a26c4193a6784f95127a13e9890343cbb0410721421dc4f88ba9613e898e0a5e36d352e20c236c77a1a5a8438db25659c5384a92b0ee29d1f14f25640c9786511f31a5e4499151b627a4ac9791536a694c55c4ef20a13a14e878db0478a74ec4ad1f60c779050e4a30b510e59c508818970ce51c6096f27e1172e2a593f47c8293e08f10e4e84187722e5a99e27e7789f83919b2fa59c414393bc4789728c40c5d94b2364aca793f11e1854e49e8cb09f94b35259d1720a4fa3e1a640c9e94727e3068f90522e7784a8bb16a67ac625651c9e880a2e13a8f8cf0d32164fc498c519e27c33c8b93d1b65a92e256304b6a0627e24c4e88729658c539469d84044393e182a78a389b22a1fcbc94f3bc3bccf4c549)))
(br 80
(br 60 (k 7 17 0xa314b2720ec818d314647c3b92e16e12c339de27c5a4ba92a1de25c3383e8691de31c1286706a0e49d10a1744f80695d06a1463bc438aa25652c3993d2061964988311e0ef18e20d2b1822a85a174590970de1ac498ef0c711e1ac49a1e13a31c349061644f92a3622143484e9261ac815b425c24c5188231c3484b8baaa21a496ad25e436c4a88513a594154498a302d5e53d0ba2c89792d20595) (br 164 (k 8 17 0x2024e482834c4b96eba92927a18a4f4809391752e24ecb48ef25e34c8d88d92f2ee5393a20219c9794f13a2c65944e8b260b6218e3049e8638d623e4ac779390ceb18c529e1487784b0d620c4996a25e4e48a8808ef23ea59031170a33bc4fac609e19c1c85526a4e451c8d91f1465b8ef09723e4989f53c7d09ca7655c22eb1a3640c7784289508516e2546b2361b64f49d84788310a9c93a638948c709313a5b91f11f0852dd6334c10247c1544105a2c92928c4bc7794705a15431c77897a3e3484e8631241cc8699913a1f44a9154a4c15b446c959472722568f85f4ba8b52728f94731c3043787b16e28c399390c118e4a54f136778274a398e27c34c63869136778d616a3bc9492620a1a628c63a020160bc3390118e51c9d0c14a44e4a389f25e55d7329d31) (br 156 (k 8 18 0x13623c3398e4ecc290d13b1264349712b2c65e44e93d29c53cc290d2d424cb991711e40c9588311511e34c8187312634849b3221e40cc28818d22a8629992820b730a29ca313a40c552142e84189f1b614643c852061244b8c75744ac978b31461a61a48b90120625c5b8aa2c652ca890312e53ca391718e42a1a0b221c8188318e28c31c818971063492ab68c29650ef28c64451b7a4bc89869a1a26a20c519012ba614951f40a318e428932021b653c978b321e5b47797d12b1b66e447d7d2dacc93a1745909314e404ea9050b327e29c36c7794718e518664a8978ef43531) (k 8 17 0xb695d1752964ecb692f404ad90d10d51c77877a2a13f10e4ed0b32631481a5a1130c64ed0b22a9a8698b70ef304cc880b2a124388850724c44042a96a1172dc7788598e20251a1a0c2304124832e20842888788094621446c9d1f452c9593f2e65b44e82927a2964fc4e91b14619a6213a0775a4211063492a2e659cb0843d4b2b63bcdb12a4f4cc83584f93b1de6d9630ef28c2d4b099333216659cbb89f12a6648b91f25c3bc8f946d491b1f40945a89507d16a254291835849e85b8bd8723bca7aba09a0fa5c49d0290f45aad236a12a25c53aba24a629a82a82d11a05e1ac4a90106a0f44984d19522a53c9d0871b62f2c890d0e22a82d02513a0f4695a42741dd690b31b64d53d10a12a2155d08318e36c24631c6990d29c850932545c49d5b46116529))))
(br 156 (k 0 0 0x0) (br 96 (br 60 (k 6 11 0x9b13e1062dc26cca8b32da4f89e11e26d1508313e2cc5192e0ef26c4184788311a204b693e1de4a8d63225e46102d83f2d24f44fa1e25636c4ba5241493) (br 44 (k 7 13 0x1de4548d91f0931b49e88a8c723647c3e90227a18cbc92a20655c8d9150ef23e4544a8fad488095d22a22a254778c69891706b1265a44ec359171b629629c398bb5a49d1a429c5190f2062ec29c918c723e80882af20830e65390b16612a3196520559) (k 8 16 0x5d8ef2b224c808e09a925a084368920a427c8587f2022ec52c25c63a7653c5b87228eb68b684132a624cc8291369ea620a22ec2ec868523e84990f1462ec4b89f08b93625c404ac9513524a8922a24c44f9a10da1491a14625c5990f2d44ac9883186f1311b4b49950a24a8989692ca249010325c49d08591528e4053b13b13a4551707d2964546d93116a5643285644f9852da328511171763e92a21a4c45645989f3521f49513a4685d90d27a27c1244b9312345a85294a920ce404a487f1012924793d25611a46c409361dc4189590f18e2044690d1064b8930810d626251c778c72261ac8793a5a8b191313a21e8197620a3bc8b92f06b25e25e318b1a2e4090d29c69))) (k 6 12 0x9513a2ca124690979b127a1e51718e47d6d05aa5e28c6da62012554524590926443c83989713a29e58c45c9d276a48a32a21e49509d0f25aad22a20d23c8978598411e45196a31559)))))
(br 96
(br 160
(k 7 15 0x1031760ef18e2cc49a2a40c5daba1e641c9d8c08b745cac89326214e8684f8b322e46c358db2628a88d88197636c8a892a488b90d26224659c77882a2e9e845ca38b6664499032742849389d8db20e46c8ba925c41f50d45499046a621545b4511460fa4c93d1b609f2560748392a2629e85512741445c3a88dae20fa2543aa924e85190d04a8a94213a4ac918db4ec5c45c54521a9688d84a8db41c4ac9924d29)
(br 128
(br 143 (k 7 14 0x46c879272962ce46ca5a9a14652c28c298b75654505b89d296a78a352452c2dcb68a327c2dc954ac1dc9589511b16e9796629e2dc9192f45c27ca39450d628c574a8a4612e8585b92712e1dca49662d651c4b8c713e2dc9184b8c716e27c5257532248ca31292ea2644fa5e25e524c7a9695a6240c45d15) (br 99 (k 7 15 0xb49390b28a45c3487d10d29ab483a89d08f27a20c6b14628a144248392552913d0b23c83a8792562564344d92942c8a83aa2e15928e8591504793a1fc53a2e34a922e623c3f886a4e28e455590f22ce48c6d92b16529252cafa36948ee09528e58430a461ac4e915296544a690d2924ad03) (k 8 19 0x42c4983b8610b21e48596644c4f90d1492524ac8a92316632a594b49450de4a44f89527a4aca12b208a52cb190b1a41dc8a894869434959592dd271b640c29c8589d2762d49589f0bb0f2684d48508d23021a5692dc4aca58d32066d92313b0a1122264c08bb1b6a4a1a0f2514a58991b648cbca2a16e014979652462ba5144a82f96328a699b61e449cae86904f14e2744b8bb0d2a29812c651ca58a296f15f2966996336d494a51709f12e25e8695305d8972764552b15712e6d85385925e46cba9512d28692645c23414ca78db1468681c93d25423c8b8db12e4c82c9151e4a102dc592842ec6d1a445c5652712722e4f89721a5449591540d0f)))
(br 152 (br 164 (k 7 14 0x1270d24a4a58bb16624e2cca589b29c9f81a52b13619ca59512f24a4c714718e29a539791de4b4a8a1a29e5644acba99d30ea385b92917623c538811e628e5d46d8ee2852700924e28e799de8a83482d1325449492f0b353cac94b22a8f8799270148592cc8696e31d1b) (br 148 (k 7 17 0x8794f27e28c8292f16e0e627c8292a48c9395d21a10d29c4eb0229629ca788796d27e2cc538454543695d21a41428d2310d42d3b1761462549f93d13e5c427c9714e13e1b44a93d4ec4345389513e2cd8110d0da0da348953025b9262362dc5d8b993d29e514a394b4fc544a5a561663bc6394716b2544fcb992b21e61c5d9815b451c5ba8ab88958cc89a5445c4ac98325e3bc95ada368ca8b18bb46c42c491e61a47789f5751f) (k 8 19 0x3a94d2de2a6c088989ea16c884d8b30b31b63b88f926d6827c34a2a1dc4b8932261660b2284db42c778538a129654c9d91313e2ccf35c48283bc93a4636c8d91328e05b31d0b1264a8859730fe4b4da8934345444b9152264bc4bc4bd6b20429c5a89f25ea38a990b28a9189e94721a27e20c4790d1b68589710b2d654c5397d14643482a2a50851c9194e20a48c9d55c34c2169789543ca990d24d990f32162964bcb78972a631c85a8e5f444c4e91536c4989e89514e42c8da4643579052c4b93a284c48954f48991b21a4144fca78a725614243c9593f2761fcaf98e49d0b12f22656c49852c5091331d0b236434828d2b48bb09194e21e2ae27c9d8b33cc82a2a27a4b45bcdb42c29e23cdb2a64985d84d13f24e54c5d95d4f451c488812ba2cca98c7454244478b718e6e4268598a716e3b8bb55c5748588790b14e8aa761b6574a98b724c5906b20a16a44c5b89b22a778638ef16e6d8bb1a559))) (br 93 (k 6 12 0x47c1c9231260a25b44e8711264f81489f29624c518a721e8685b25a25a18c399490da1c49188f88214e47cc19231f453c2a8412ca4b493a5e8b869) (br 73 (k 6 13 0x3d29647ca48730e210f53c51a1a25c25cd487121a14923e434b70ee29c9da565984342388314f08aa393d25c42c4e8d32560ec3b84514723c3986741cdb0950e256441c4b94d1e49f) (br 63 (k 7 16 0xb508328e1d44f94e06711e1b47787713226c8d88314e435470b53cc690268a70d626c798d228c388639171b64c87916a0821dca795921e4a90d4b445c9f9490e222e28d471de22e798919630e24fc154c0a2e49c9f16b0414fc389530a724e598b743d1f) (k 8 17 0x12e2cc5b88d0d627c5185b8348829d84f8ef0692e2828791465085b89f1664bc7789520a48c51c8b8970994f420d0747c1c4028950a31044da5a13d43c3892308d09e0e24788329228c3ea3e2929689a18e23411e4a89743c1ec468ce3cc1ac778c70ce184318550e21bc4689228a1bc3d995092144388725082d86712e4bc3686388395322e8793d1de4789791b24e1ac9b0750f60747788f0ce5086d9a930213617c38862114b520a3493a28a2d45b9170b51461acb58b709512e4b4db12d45d0f11f16626c47c47c339061a44d96e12a31c9f90f0e21bcb591f07d21e1c49d25d2b1e685843d4728a25c41877ab227a564509150e627c4ac4f93d13623c1c86f2b2638978b7012868d648c19c4ad0f1a722a1dc4d88f3bc264a48610aa23c4d865012869460da2565149d2ba5c43cc1897113e50a0a2e64f48395911721a798258f323e292a2a5620e4ac8693b43c5149f254a7)))))))
(br 72 (k 8 21 0xa486f12a23c5da1a27c5247993b24e1321e4a485712a5d41c9590aa34c49a6a0aa21ca38ac8934d50313948c5bc4e92729625c6996a1670aa49c4389d4d449cf32465d86989714655c938a49390de0e4518ee1025444bcba9511463bae627469c69d2f33e60ca58978394e52b16f29649c4e93e53a3e0da2a24a89f0f220421c899270f20fa25cb556424c4089d10616c5386926424cab83289d2a216a274508994f50313b2722848191b4341a44e85389f2652b4bc4ac6289510e2844784ba5e6d86d92b42d0f06912a23c8d87f21e21e9596107f26c6d821c4c93927c1a4b393d31646c7f1752964ed1f1b66984e87f16d2726643fa5e1328789c92e5a8be93521a12a21c3492e1a64f42a88194b4d42e93e2c622658c2a84312e9a9234e4bb45c0f220469a0625c4989f13125e48c2c93d07225e44c9b23611e20cb52ec2545249c8692968f90f10e4f49891b29ccf) (br 76 (br 81 (k 7 16 0x1e4338a38670f20f24094246c6289c96324649c8583e9932c62562850f2f61cc9190b24e9a824cb286d43c3f9494344e8db29c032409231a625c1f8790ee0ae4a8c506d2b21e49483f12a3150f27c2b25143d05e1e44c4408870fa1cc3ca161d40c21b43ca6a9489587914e45481a462a21e41dd2902308248c8187314512e1e4439352842682f1854f08126a25429c3c84a87525629d292168f90343c4f82892309e1e456c9194740c2d8a7274c7) (k 8 17 0x1592764e4a297321e4f447cb18872ee3cc85a5627c55cba9730fa4aca588310b21c9e8cc8190c240a2e28e55caa9432da2968f91b27a43c7f12e12b12b24e21e49d5910c8da3e0ee1fc1dc2192723636a920ee5088591725248c509b66386387f1a646c9390f09f18e2d91f27445c4d91b25648c21c29d0f1365087715911e21c3b9131652460c645d391024d4792368f85384b92311e27c7913b44c14cdb09da5640c9a97b2e627a9c88f24c9d2cc18413813a8e5244984d89d0ce18e40ccf44c3585090f1392524bc4f91509b16c0a8a151c594aa92f48c4988691b25643c45cc711327a4ec9392f21e21c4b8932cc4d882b683c91306722a4f52321e2928688a93d21e0ea43c9e98e49c21c972cc49c9a9361021ac1264182991f1265989b1e431c4790312626cd30655910d09797b25644c6791f21a5ccb343c52416c9d1a64f88f92907e16c8589b2564f44d4a110b24649cab90d44cc74c4b5)) (br 64 (k 8 16 0x12b27613e9391f2a226231445cd38e493e29c9d16a9788193b25e514a791b23eb389893b28a454869b619640c6d91522e2d4b385515d28a1dccf96d2ce28a332575317244927a2c89a85b8951e649c678c56c46913d23657434c5191519e31c33c8f851a5e19e47c8aae2585352caa28b50972364bc638cf24e2962d46da2ab68f20a718e9893d16d2d4514a680916a2a825ea09675b48a94514b1b633c638b54c4490cb25e19c4bcdb13125643cd30db29a4c46798e21e42c43c9391545c4acdb11734c8689386b0ce44c3090b2626387f18a5b84994911526231c93893274b290318a5d8d21262742e8552ca1a4b688b96b2365943cc8bb2a5b51516a3cad211a13e3cc9d9131366995107a29234c4b8c719e24c49ca4a7a19e208691e416c524d323e0c43c95102f0fa19619c9794b2a25992620632c5b90d28c4b96a31559) (br 52 (k 8 16 0x13d22625c3c89513907425c898db12a1e47513612a358a49670f244c44c8785927a5253924608f31c10c970638465240e91f0f655c95a7248c9508f25642c378a787b11e5bc95a1e4bc42c878cb2722549736c9d08fa1619c4b84b92921a31d7308790d2164c4db17314c8f85e2524e4a49752be1aca38baa1e47c49a566983586310e19c3a83588f12619cd325e3b82e87d1061ac3388f1b61752ce17c438ee0bc6d9a61b625c3d87318e19c31d3d274a7) (br 60 (k 8 15 0x18e27c598498d30c61848b89f1dc4b8ca81e8935c41911f25e2564ec29863862309491740642685d10e40c6998a0a626c24c4d85a23c4b93a2de26c938498ee1361265a45d13a9e83a95b13a0e4a4a7204926c298d08baa2ada12e21c3089313e18e27c6b09313a13c93917166072174c709325c4a45990e2985184b1a645c378871662d44f8971263b86d86f021274499363e8638830c2174108971260c723e9482128c598b89390b52e2645291f445ca491f1462d45984194b292654b998e27c1b62d45196e27c1d4b993d31d7116455) (br 148 (k 8 15 0x3a82929215c2494b0731ac4a8db08f2921f4248a710b07d10e25d0f11725e538732466d825c9e8a743cb191b23e49c639660c21c43188710616620c3988f14e2c92a4e84188d86b21645c9d12e47c51c4784a93105e8791f29cd310f13a13624c524498832629e92f08f0b64f8d618e52447c3b813ace56c978b31244f89321cb50610fa29223cc721e1392ba1ec4ac5bac61f42dc3e8c72750f25e6d88d9391a61a646c6108d28a1ec6387311e29c59254a3) (k 8 13 0x14b21e47c4b8b718d2ca5b444c438421441693131c094d09890830f64a93a0425a85a96503d6242a8a79990ee2e634d1322a1a631c2e89d5b5411642624348793d1cc36c818978c516e36d831e65189394f1465b430e30a8a4c4c70b182d2a21f56d27a5a87216a4c44e429c638db4c420c3988d5145e49c9992fa624b898128a2a8c497105a17417531146604b516452c978db17b0a232c5a90d342e488187314e2e8590b312e53c0842c93a4a88d12549))))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 (Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).2 (Nat.shiftLeft 1 97)).1 (Nat.shiftLeft 1 137), ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).2 (Nat.shiftLeft 1 97)).2) :=
(br 72
(br 103 (k 8 23 0xbc3b8ac87b2961b4ae9012864488b8770d24bc1b43487710288898a5a4d826c6986d0e61dc2ca721043bc3d86993220c348cb1369893a0f22047783c93a24c4e44084927c61c8b8831ee1024c8d312607f2065547d2724fa020fe44477a625a88b91f0ba32cd097d2b248c9b88112a34c5a8699172724f8f712646c4d82884993e13e274b192d2668183a89513a8b83a89513ec484e8b884e9632c4ae92a2d453cae96327c51cb1a6a28e56c99a069c86996328657ca39335651111f12a2c5312ec4bc9893d112124429412722722252d1ee13d4b42493640c4cc369711061960de9c9124e89a87f22a4c49c89893a1a44496a264d10ba9312664dd2d1ee2ee3dc4dc46a8251c81a361264d43d89f2b20d69c8711125a8990cb26a2be65cb98f72664a9610ba1044d962314a9) (br 119 (k 6 9 0x324608c507724e58887a2a1153c4608c913b26624cb126c88818d2f2824cc3dca311607727c2f87f14225e519821423dc3049889d1ee4d8892d4d3) (br 123 (k 7 18 0x15c9f28660c54ca692308913a2c45186912a48d012724b4649474d48683789c86f5041f94328a5fcaf83788f04fa7280a3e4b51715f11e858508a90bb1422d457c5a9a2254988a951c4e46489c88f112564a94ec1a44783188f2c43d89508b0de2ec8f84b1a2548a116a8b81f44a96223d0b32c4ec4f89927216a27c5d8658852e655c9d8b513226c50a2e28d0118a304d3) (br 141 (k 0 0 0x0) (br 135 (k 7 15 0xb11424042b24c52f24e3cc4c982324628999471014f46090d262344ba92d0c91312744048b25a9a89e939162304789e65d8af9311523444c42746496711651d5f25a5d89ba763c42c49e8791122848a8f11524ec629e66585d933262264508db18a4bc609a621a3049684489d2724bc988a91929a8f30c90a91929d8788b53cccb0c91522624dc548a10ce658f136c2ec4389914636c6092f34c8f) (k 8 22 0x224bd96f24e2a49c8b39390fe2f69b93310e9794710112d13a7894748c828225750c92225d49d2664b53512d2c630482a0612328c938af87f2669a90309c93a4cc9689393909d2624e535246324d12065d8670d11e24c4a932c2ec4e44aa024c451c7f0ce36e4bcb7867182415030c581b0b61bc478a309632d4726e9f9a62ba4bc554b88b8916575392c61124f4a189d25e57cb78c91822de30497b5e49cb197740c428648534d79cb28e4e8230fe9ca3e27a548459711823445491f26a2052d16b2e60aa4d93d111062448811321011e49792d23e1cc1e8993044f4a593725a50ca08f109526ac494714f0de4bc9e9af2864d4a3a725d8b534c47ca39032ba3448084590126a48c9392d1a6345390939452729e91f3244e49688b13a0f45bc96a061124a827a45976648af93d13913a298c5404b11420d619ca28b12724fcb791f1a2549968b8db))))))
(br 62
(br 100 (k 8 19 0x11715947c9984494110223eb38ce2222342483d0e61b481aea43c4dca091120a214444a99af24626a32c939234051721e4589c8d110a504f70f70aa23c8189f11a2145992603d0ee2144996e4d84d493a065a4429110811a2a388893947c4bc809610a657ca688143c1061dc45a2e22e4f90b3dc4048f08b08f2e6404a09ee43c49c8196721e1a24583491f21e7b88f32c798db2c44d8ef1273025c42ed1f27624c9c9110ee50427c5049c94b24e5d8630d655c7b88088522c10aa096d135444c28b226d1711b21e4ccef2dc9d13221a4d44184f88b0d646cf721647c2025045ba6a48c8583b88f26c45c8f93e5d8990612164d48f9391765990531c3bc6d8c71ee1762dc7b85d8f75054d2b2514c1) (br 76 (k 7 18 0x2793123619e21e338ea1e44386793b2d255c409032364e8a321624c31c468858ea24c5189d0f20f22146d86798e28c9b04f0da2144e91b1e60cc6d87913e28c43893345010933c433c3b86d1412723149f1660fe1b5311e21b634c4dc4f95724e45c7796621c478932743443f94704e11c938c51ee519621462cc4790122e2762d256451a1621a8b8449b663851c6994223c498b13dcc1) (br 156 (br 120 (k 6 15 0x16a3448188f9412e61dc1c8a10921e4448f31670ea22cb088928a404689768b84f92f2068782ccd33824c434947112284998d116a7784a8a118a2cc2545d89b0ea27ca38b545cc7) (br 104 (k 8 17 0x8f94d116224498535331061064ed233dc658b31e622248c878f322e0f620c7b89b2066789b97111f27c49c67a621e4b327427c2184d89f2b67b84f85912643c8b0b122a4d4cf94504290626d471534c4b989306d0de48c418933dc2225c423a661bc9f27427c4d4c294d274444610930ea27c20c4998d30a4e8724a88d2ec534b181c91520c2b8808cf2543689186f26a21c4f9710b707227c9511a5d84e966638888b1142214518778b724c3bc6385627c33c6384fcb14bcc09110cf0ef28ed995b09316e28c598bb4bd590850924453120c21a4c5111594bc2dd3b4ccb5) (br 80 (k 6 15 0x9f16658431cae89993b5cc15c891361dc4f92325e45c3024489b0ee588b509b13a62c4193312a59a0213528e47c9f1de2d511) (k 8 17 0x4f8f30b7276274519a628e4bccf09f2ba2ec9385b8c545c978f308711e2d4cf06583916a4f89390d25e45cb719eb984f90319eb08a613a28c818b319e2086844a8b3274518bb0f721e33c6d16a3b85b86920633c9b0ef0bb1a65b89a95d12a23cc2a2e0f222c9f9832de6dc40cac95d4cd4f0ef09d33c2dd1f13f20622c69b6e3b8b996f2ae314a793507f1768f91718319e1462ed6d22e1c85988313e53c678f2c888b8b312a03916e698439764f85d89533d0105b86d1e4998ef26d110b71a62743dc9f8a313ab996109b1a63dc2d4499de5845d8d21a64349f8b30b3534ae84985985615c4f86d6dc4bc7b87ba7e4cd73165310c51360ac3984f8c50da16c659461d445cc886d0de16cbb16a1160ac2a9330b721a2ec7994620645c4d82c98d2ba2a9a61e648c19762cd0b024cc45d6111f25e56ca2941664b727447c3b85911640c8696f29e43c4793304126631d5919e5a88d40489)))) (br 172 (k 8 20 0x3bc8f94b22249cb702686d4c48894132c7888890130a10c43c3b91610e28cad88f13e7b8f12ec3dc47c978cb53c1cc7710b262444778f128cd30c3b061943d8b98cf0d12aa0c96223c2c42d96316628c38b321028a8492d217326a064209621942c651d69345310a3126344aa94d3c4b50b722229e454d310a6288f9852e63dc4793b1a223e639030db2064998223416e4f8390d30de16cb10811824444456d30a3c54f25414634c4da6a29e1acb98938f70c5151871364ecce92f0ca60c5894d12a514469a23c4609111e43445b8cf0d30725d90d0a32be36c5da2a16e16e2eca31e634c4d8cf18e18e8a96a5146088d0cf0aa5a46d9030f72c2644c09950aa4d4d118a2ba60a822aa15460933202315112243042044a8851123148896e3c4202608bb26a40c788818c11b632c931111e24a96221e40c6d8ef0b118e3047891126cb28892d469) (k 8 20 0x609bb0f107524e4dcc110ab097537a2b645c8d8cf1eec08588f71e24055515727628c5d8b11ee58c8796127e1ee4054123647c939051e2a68104d09752d45d80c8db2c43484f91f236889410b52a66d45882aac216227c5da22505bd4d4a2831ca122a3445d4408638d11ee274a130423c6085324e26c778d12c44bc8699913a5d442c8699910216589222136445632d455c33caea2231c4e97641443c808b5136202304c71deaa85b92f1a26248a93b22e415450c12364bc78a9a16120c5d8338cb21e2ec4a9a20d3216c08ef444a2a6a1764ec2e8a312737a4ec978a32c446c978a317612f304b2a8249c5aa1a454828869752ba4ecb0a220f634460c8d8ef0f628c5a89d6045090b28243ca2a6a44852c279832b627497a2249c8a9451e569)))))
(br 57
(br 103 (k 8 16 0xd24c4ac96d0ea4e44f843973072254a284086f12a5cc892364c49d0412625dcb303f87910e4c49d1261a44496a1a22063c93912623c0f226cb31ee4aa0231445c9888913b2061dc9891e24c22e34d6b25e0f210234d6b11e4bd850c724634c9d9314f44d91b2cc7b8328b592d0ac878ba84f25a1f89893a46cd118a4c82a95923e46c9888b83c8b32724044f87726d1106d2221248f8918f726a5644723625a6983d16d26222e2cd1122a4d87b84aa724f9760722648d88132a5843c86996707221c3493f0f2888418d11661a49ca624e83b93326245c1a49893a224104989325a9622464cc31c9f1673cc32c4d8931662061689a89d1761b491a8a4cd390d21e643c4f89910e3dc43c9d89b13e6384f89511e1761245a84d21c4e48789f3dcb14c4a9) (br 123 (k 7 15 0x3241f8510ea2a49c93e1bc2624e51f29a4b53521a13e23e27d390d223e27cb2969404608c945c3046895f42c5048b92312332428c4d89f202324bb21631428440468a3e2763195714145c859826389c94d15213919254a7631c1022c42b86f2ec638a945c23caa93f18e8599608726242cbb136264508c718a304d3) (br 119 (k 6 12 0x1ed2710655c8b9822721e51119221e21e598c90c11929984f9261828a89c8871262844e911314db1170ee23c4384c8f10ca2d51f13628444915099142629a618221c2d44c8d11822a43fa3e454c7) (br 99 (k 8 16 0x9c87f0c94d47883f9394c42cc3f83f8de1325349893527c438989b6808ab8a12223c41a4508994c48a8a942c9682649d9662a44ecad90b4b4c51150b315b594aba0225a5d8254509a713f26426cb5182808a91763250b0c536d27061262314509450a12d4468890fe2a423c414b594d2621e4549462722a4bb08f0a92ec1faa61e24446886b4ec9f0889552ea27c2a8794ec870c111232a444b5095554548518a90a92224044b2ed0b47c3048888f1a215223c8909914214226c478952723a87f23e0aa27ca690d23e514c109b0aa2b6204b490d5b4ca96a8084f8b509f32464ca92ec4d4b791f1e22a50b45c4e46d9312763c50f) (k 7 14 0xbb0cb404648f11b62cc698a98f31b634c8712d09d25a36d2f1a6ab8cd8f349c284588931924046289a8a1276598a317525a5d8d30872ce49c809112664e44a89c91106727254a6a10a2d44a87527249cb31670ce40c979a68f81685889d16a1e48882d4e44c9451e616a254248b11525d8c945c9f)))))
(br 77
(br 103 (k 7 15 0x448750278050d2448752ec25a1bc429121dc499311664e88d9311764fc4f87f1ee4ec698b30d3315010691022244e4449314b43b820c598810da8887726a3c9150890d22725643b8b30d26991b1591ee34c3483d2629697612a0c42685b0954c43bc988f31a4148348f24e96220234c9991b1264b45887f264594ba9392664c4348298f724c4f93b13f23624cb393b3cc27c9893b2c4a9) (br 123 (k 7 16 0x5b4349592622644f90b07524627cb509195d28444957404628988ef27e454808a0a2e55c859820a214c9c8750f225425a214ef0de518692b22d424ca39632764cc9389d92745c4292313e8089188f27227d310690f25a4ac93112642cc12dc55c428932b248c4d49189f4e43486390d26a988349692b2224499354046097622e31cab88517618e2ed3118a304d3) (br 119 (k 7 16 0x2a5390b520c3a8f311b10a4e4548db3241e63244991136c9d90314627627c8b9a61465b8ab93f13f0ae4e87b28224c548c10348c911e4e83d1825045493b22c4c41dcc10ea6985187b2ae5ba8e5883f83f96227c498d393b26a4c44596a0ae3044f88189f49cb314618232422cab96224cb71a69988186d8c70ea27c588a91326885aa721e616eaba623c515) (br 91 (k 8 16 0x1623042ce9988507c1dcb3a3629a21cba86f0c95b5530a6a9e4142144f893594969114dc55c96a4e18229a64939139162304b68c94bc939314341449693312d5345a42486d29a9b9274d42729792313713933e19c3793713eb194b2ae2a697a2211e4284093d16242d2d45c4e44e93724e4544e457192141272508ae91b4449da8e2024448d93926a4b4789761e20f24443145191b51c2ba0224e15c3c8853244dc4e86724646c3b868a5a5d89e1161163041516a1e44549c8bb3c43691e1823c4ac9010c12b24045d89544428422c969129c8889921e49f31c27c939170d118227c2248b19c30e10c2ba021d4788a385713c274a398f29e2044487523c4049f31cdb) (br 99 (k 8 21 0x1321c46287f14f13a1fcb307f2ec3441749c9312a423d0327e19282853cbb11e28c62a22166204628852224b41fc3c89d2721a44c8a91e23145984dc9689e5da9e0da2a44c8f123c2a4789392fa4d48892d2ae9fa2e16a27e2245aa2a28c598c54ec870b50ce4ec8a8750c11662745493b22a4785704f165222808751394541d4c50b316a2a43287504f22262a2eb78808d631886935262444788808990ea51c8a88092d322988a59474442643c4608bb152c791e176b78fe0851e22cc6508528a45c96aae2a48a8c94fd0b101192274ae8348c12621fc4490b18a3c4a913922a51cb536c234388790c12b21fc169030a11e251c9c98a4c4a90750d627640d152d42ba48c98a222a428a4d48a96319d031232223452d2ec9f) (k 6 11 0x2c43c8f12d24bc9685893926a4b45ab021e24056d0c118a51c44a8a272096458f10c5272be8750a910ab289e93926a2964d49c9928889e9112721552d2ec2d4594248a92ecf3))))))
(br 152
(br 176 (k 6 19 0xc70fe1ec6d8b11a60ce4188b21e3cc498cf11e2145d85893a4e44e5590418f32da9691528219e3cc598c727a36c85a7655ca9) (br 104 (k 8 18 0xa111f22a878cf1261dc43c8303389d1ee8f89f25a5d8ab86f2824d44ec9f90520c2eca331c2ec6789314220c799660a25a8498969763cc6789f166588588c71761c11065d8a11463dc778c7274788db0a10b125431c55cbb274490b31b62ae978418db624a94e44ec8f8950471ee4e48517109a4e42904d25a5897912f0fe16c1892f23c4854f48d0da10227cb11643aab21ee43c3b88790621e3dc9a9761ee4d44191520a69c8698e2164bcac89319e1543dc6792d0f63cc4993f09a22ca90fe5889693f0ce3bc6d8cf10222c6582110a58c878752d40f63a8591620ce24c5890643c1bc858ef18e548f31b6508d208598e24c5896636c99) (k 7 17 0x176254508b32ae1de5b8ac863a722d442c7b89313e46c4589d1462c4798d31b64ca021b627c7792f1e67884989d09d2544f85a89d204638404518d34e44f942888ac89909d2b22a48fa761a4509531964e42cc699571529f86787f1a67788594125e3ccf109d8b117624c5188d0d2ac854c9f96a36c588cf2649ca0219e34c254b313e16a28c6992f2846d8254458bb2c5594453d)))
(br 136
(br 172 (k 6 11 0x1763445a8518952ce5b8368c50d30fe255890d6678ef12d2722245888f0b12ec154d30d32dc574818cf16a344788b73bd2f0a319e146638bb0953324ec344aea7255c28d3f4f51f) (br 52 (k 7 14 0x23631c1ec8910a1fc698f11024b42043253513913511e46c3b99242c4098e5d8cf0ef19e23c254448d109d33c499352ec6996211f07920c9683590b36cc713934c16c8196222ca109d18e27a20c7791f0ea4b49c995284b5) (k 8 20 0x5895d27625e46c491e21e258cd8a7a0924f47890b2fe96840cc2af2584cc9632e24b4808f227e46cc91171de3c43c569202176518930ef19e34cb10678a323e588c713a4f820c3f9b722e1244f8571b61643688511a688c50a30561b4ab851b6e2d432c2493a184629629c8588b71962c68095b23647cc90b522e33c6388d12a14612628c9688192d254b10bb18e214468588b7166249a29c8b893d3323449a8779622cc5199220b0213e22e27c7788f2743bc9692a23e214968a310134c32c8196210a599420bb146588b7166214509a212a2dc27c3f88b1de2dc40c952c4598f102d0aa2c44589f0b12cca11244e44992d0b31961de27cd319e4b4b115726e47c9691b18e1de208812747914b0a113e3bcaaa3e28c3bd2f3256d)))
(br 120
(k 7 17 0x27c7789d1a62ec4c82d4c71de348a38d311227c5d8ef132a28a289927249c54a8208929e3bd1f4b46d93d22a17656428cba8b31a25b9272be0ea5c44788324e1895644488b8ea20d1f27e9691542c4fc9d89f92745c458a31b627a4ec479271b6879e646c2749c8bd91727243c4e93e0aa2f6654a094509a8b8931de5b85d8b734d2f)
(br 128 (br 141 (k 3 7 0x2d4518f324e47c7b8c7) (br 151 (k 5 13 0xa09390662545896523e5b8b69452b2204b291f2724f8f327e51c40ca396926a13208d39176514cf) (br 143 (k 7 15 0x3b87b2cc5886590309e31c9d16314f112ae85189928e5e5812d4274648b18b512a328692ec2dc4a9031662d413cc70c71624fccf1761ee16a5b87f16613e274348b12da594bb45c174679e69c84486928a564659531a216e5890316633c2ea58d5319e4e4bb1992ba2d653c9cab25e4b50cf3cd15) (k 8 20 0x9d0d25d8a328e36c36c5d9632dc6585a8891322843484e8610ca1c4408790d22645a9a227cf70c90d21dc518a11662ce6d435834aca54cae8cb1025b8db31c4e4498b316e2ec588cb15d0aa24d8111a514cf0bb16a0b1274468b51429c97914b0ca6485895f1661fc4114f12a5745894b14b2ec818698cb14219c3f95d116344588c920652c254bb6044c8d22ca59cad87719657c9d8bb166265450a127e1a44fc508278af8b340c9f8aa4f89c8c3963112638c38c716ab288b1765b85ba769ba2e1422dca789f0cb0f72725893a0b1192478950fe2cc5fca79652724f9760551769c9952d42ecac8b318e2d451857cbb2b2818519452ba504af9391622cc5a9429a85d95728a27a5a4a296e8589a8a13cd27)))) (br 100 (k 8 19 0x10628c498f313e4bc20c639523bc6d84188d25e1064d48a8f72a4b70552cc234a29150421242896d0d20d66d8a30c705627a45c86b420ba5b43a85520c6296e27c65849966508658f327a36c828658a78d113e5d8b345d610cb1422a4418b318a20643c5189f1b42742a8a11de348799172243bc4f8b31032e25d85da5e28c79ada588518890f325e5d85488924e7b83c8490d21764bc890ea589055642745493d28a11e2a4c486b31c458b311b27e2cc9313e36cac8ac8b713e659031de11636c5989e811e5d93718aa293a4fccb13d55c81a2e3cc9d84f8ef27e46c818a34bd41) (br 52 (k 0 0 0x0) (br 160 (k 8 18 0xb11ee174328a127a1d420c5093d2d21763593a032c3bb929c96910a2be4bc6b12620417c4f92f18e33c9695b25433c979351265497610a2844a8ad8cf25a2848a80a5b88a966a28638831b62cc4bc678f725a5d8968ef3cc644428a112a1d41ac6393a2ca24c6789509525a3dcb113ac087b99125e33c26a8a455390b31b64c88212a4d49792d18e27e31ccf0bb1de2dc9a88b2c47bab22060b214cad92f1b61fcb71e627c588598bb0da1d44288d0bb0de3dc9a8a114636c9d4e427c9d90356455) (k 7 15 0x20d4f0f74fc4f8ef0cf3cc12a6789d09313e2dc2a98f2ae4b4bb4bc2cc588358c71de4e89a93d1355c4a90a113a24832c53c3f0d627c77a2eb68588830670ae20c890ca1b44288d0892745560412a5b8b309f12a31c3c8a119612a22cb7166b888b93533222c214a10aa0824a88a8576dc41b12a28598b525a27c779270498818b32a4cf0a92ba1544f9472ed2f0830ae2553556428c31c1f9664c8db))))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_7 : ClosedState 238 (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).2 (Nat.shiftLeft 1 97)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).2 (Nat.shiftLeft 1 97)).2 (Nat.shiftLeft 1 137)) :=
(br 147
(br 72
(br 109 (k 8 17 0x434ab9390a94b442ca70fa21653c8693921e658458cb0b61f45083792f0f74f41d88b10e4549c8a2a82414a302e89920e45ca093920a5386592314243ca483f9572924bc509390daa098a0e709b1ce32c7f14e515414544ec8a8cb1ce28c8189e90525632c738a320643d390e2309522ba56ca692f28e48c8788b8a70da5489d1610da1364e8a3206a096264843450903216518818e725a20a26c4e93318a5082c44e9ce40c82946a08b515716a27c968950e713e43549142989821151ee534ac93627c2168a89d4c49c84549f21628c28c3a91256440c9930442c309926886586327e48cab8919de4ec8789a83bc39897286a4a2a4ed1707f1162661fc918ea21c4ba1640c27c878a710328e28c998a732ca092d2c4f1) (br 119 (k 0 0 0x0) (br 76 (k 0 0 0x0) (br 115 (k 8 15 0x10e4bca39a90ea6e4a68a3a724ac9a82544e92f12f1733dc5184313521647c9d5f442ca08bea48b18f713e22e3dd230be47c4d48b8b518a86a7210e3cc21c4f97b0ee86895206ac821c798de10e3f85a88113aaf84e88727c8b40445c4392f22a1469a81fc9b9a113a8a96d5044bc9184fa2e47d393244b4819052b2404989821472ba47c8593f1e65493908f13e2748b8af8f322e5d8971420f24e4459230f71624e5172d5011170a32a42c43cca395f2669aa821623145d84e8bb45c4f93324647d39324cb) (br 101 (k 8 16 0x53c3488593f2a49c8f311711e12c4493910e28c1e648c519761e4c514221622e48c9c8a313a4f8a72c44e4a39752961e4ac90b14e25cb50b526a4cc508971463145d9ee8084081524609527d3b13920e43896a9a13e4e53f1e609f4fc9198a14e3cc9f94920e25cb514716a27a9194140cf10872c65349694128e2868b9231492724a8478f711711e20485a9210e4493a0c642c4092328c3489e9171462347b9521430ea2048388b22e25c79a9212e21d392b22a4b53442064d4b19471e61a2154b191b2b240c868ba21e29c9190b28c45cf72ec0c22ec45c5d95f18a4cd0b2821ec3f9ee28243c7b91513e314a31e6548a3881a2e206918f31071462a445cf711e29d412c4c9) (k 8 17 0x5a8870a322e46ca394325e7b91f0a1a2e4bc7992d2b24f89a90b11a204af84fa2a1d5071731464bc7988b915214ab89791727a46d2d206a090f13323e40c58c1c9231eec487bab25053910524640c478850f347c7b88f89e8f751c18c7b94327a40d1720e20620e68a5e1ee34458ca39594549a90d22e8583b8a323e79a9220e1fc4bc8d90721441d57206a099221a28c4f91f20610312425c693441623247ba2e4ac4bc4b4a4a0e41464a06a09820a326a27c8f90525e48cf72721522749c92f43c47cac92b1ee4e49690d2c4538978f32b260a6225627ca091b25e43410246c69286214b1a2e30650caf9151432fa8b9ee0ee5642d98310a4ac869430b510a434435591164ac8111a11a21c9716243d570892464e44b856cb594328a59d171825644d4aca5e87a060a31492749c93e3dc8590347d01))))))
(br 67
(br 120
(k 8 16 0x538811521fc4c85198a23e43c859a216a2c445c58a76779030948f32c46888909513e5391b20e658259030f243c8a89f09f206604879124fc3f83188908b0ea27c9d9176742054308922e8196a2d245c9c88095927645c9c98a22e1e49c8fe5998e2be27c9f8ef0ce4ec8789f9432524e43994745c8588588594e5988b90f22a21e224319432d4c72066d89c90118e12a4b44588f11a26c1fc4686718a4b8a916229cb328e1d428419c3f89d43c9c82850b22a43c468a931c8d9465b92f)
(br 128
(br 91 (k 7 15 0x31cc19b91963448a88b21e21e22c8d9674a41ec5d8c745c9d86394928e58c5090d09d2925d4688f714e1023249c8791ee5088b60c314274bb42c5248688b1ee948508774bc9d9462561749c8752161fc4a8c50a132c978d111a2c4b3) (br 99 (k 7 18 0x9f15f2824a4b18b1a9659c5190b27442c4f8732546289a8531165f4ac96b11e2644d83f88f1122ec4d89939c8b87b08b1321fc7313d2724a54328e2d25249a8a3935136208992b259d032d42d45d89511f1164fd292821422ae64ca59350fe21ecc86f22cba89aa7e8591b12b35e35e4b99713623c4c83fa961324e49545cb3) (k 8 18 0x6490d12f1e6164a29591a24a423c5189b2d264827cf31dc50cc18632164bc25cf31a54921e10a1fcb188b28610a1bca192e53caf88f21eab8409631a242cafa3e1024d4be859d8f29e4e49a8a4afa9788b07712e4f88f1432d62d608c4f86527a22c95a6a5645a4aca5e8790d23e8188d91f14721a29c434408732be2845391f58c5da6a14e7990b0b518a2ec4b89f09f29e7985345c13c2f96723e564478a340ccb0b58952be1fc4f8b1a1a8187307f25e5249a91f3cc25e1129a8b13cc5b49c85889513e86a8613e184468b513a518ac8b516281afa1e642c818be10d13e8189522c13c478bb0fe25c509430b118a2ed171450a64f9967389594908e4e44289f2162164a43f93d13e658ad9b526a5244fd1515b32c8f89939c1e4be9592522521544b8d11021e4610fe25e1fca71325a89521e2824c49e8b50b519239caf88f58c4a85a8d10c21c49c92918a324670971ce4584b8591623251b2ecb3)))
(br 104 (br 160 (k 6 11 0xcb1391d42f8a11b62dc302664410b71662aa7a17650ca28cb3dc2cc2a48517628e658b18b31621244289d1522985991727651d4545436c9d85328640d07) (k 8 19 0xb395b16e274604f728e0f74aca38db16e1b632c5d8c728c598ac8ea3cd0b286342604a28b319636c9691f40c27c6d8b726a838548bb2be11e27c77a2e1169d90b09f1b632c731690f24aca38db19631c4f8c19762a427c2b89d4ec859461523242ec54a6a16e8593b1325989d8c928ea1a2a19636c8287328e50c7989e84f1ee4348289d0c71762cc7995d47c51c79aae1763dc6d93d21a96879a5e5482ec858db25a554a91571b62c865897176216b48b512f1e62cca92c4164755641d419636c398b31469aa2a3cd490b3265311033062cc4c96b2b657cc48ef26a2dc638db27618e1322c4b0ad63246d82a8a1b0e4b5810bb1922cd4516e2ae3cca19831b6a387d26a8b8658c71b64ec8ba1a1424ac6d8cb31a58ca183f8730a650ca28cb45cf70bb28e3cc5b90347d39)) (br 152 (k 7 16 0x27c21eae94727e3bd1f13511627ccd8db39c798208b714627c509470b526cb68f35244149495721a4b4a18c092d15f25a5d9433dc164b194329a4a49c8599a32ae53451a6a0de1cc599394ac0544096a7393f1e62b21a49c834939434cb1323bcb1) (br 100 (br 164 (k 7 15 0x6386d26a1f440c9d10a264598c51521521344294503d5753d0891764d50d13d2ba1f46287b8c50d21461b45b9128690758425258c1e8850ea1fc7b8cb25e45cb70cb2be36c978b71ce22e639292cc5148a86920e5841284d059214b68e68290db22a1345b91a5386392914e18c3990316e4e8c52a4a10a126a20422c79a7a1b34f4a389a94729e2a87d46cac8408a78012be2093d0531022dc00821565150b717650c97a0e40d41) (br 156 (k 7 16 0x949631b631c5b8b32ce1529e8c39032768783494726a2343ea1a4141f44e87514322e3cc879030fa1963cc538b751c43ca38a32fa564c696d1547795d20ab08658959764496230257cab9470c5042e093f09d43c819050a323e31c7b9612da1f55d0a390f30e1a48192b2b6515611ee9a8588b31ce0aa2cd8116e18a5487d18e869422862dc658a295d4a42065756d51d41) (k 8 17 0x7f18a2dc6386393a3dc2dc5389d19d21a4d46288d15b2beae89b10446c3389d514839522d22642cc778990fa3cd3519f28641c77a1a19727a7341f99511a2091b13d0fe2741dc9e9056554513641ca964411b23e9e89b20e548248a92d28687d68431c5190d16613a2a88515d21a2cc7d2da14e434838f71ce54828c8696e2cc43c22e4e87f18ab69072ba214a92842cc5d8cb1c56108f8530fe51c9a89f32c798b711b14632c8f97622e2dc9d1de362604838190a720e208712c216e39c4d0b7274a92c429a514a11965749a92b0a116229c798bb1662142752f3669e8a38cb16527e32ca194d2ba9493d46c57cb195d1b618e59c5d9662a42cc4f885152a786d8c7152a18639350c20fe2844291b2a431c308a92baa1b2217b2ce5744288b17631d594f51507f13a14c398cb1624ac978b71764d50711b40d41))) (k 8 16 0x31a51c8788918e1ce4b4bb0bb2cc2ec5392d0b727639c6d8b518e3485b8db18e2cd6d18429c8290b20e25c4d89f1ce12d1121843589d43c2589b13e638878e718e27cb515d3226049c867096a1e19ca32dc14e36d390ce3ccb328451ca193d1653265fca495d2be3bd1b2724148385d8b71663268d9070c713e29c5d92f1661768d9070b56d13916e2ec3cd471ce41d4550432c5a877ad613e1a4ac8b521e16660c348272ed350f310d23e5d8ef51c50cac92d26a47caf8c514229c6f05923e1ec4588694632c878b32dcb1))))))
(br 115 (k 8 15 0x9c8a10a128a2d4388f71124f8629e62ec2dc3689516616e2a49f282314798a190d1594d44d45989f22ec5976588598598e22ec1b64dd1518a5889e8ae8a594325e2cd3d26a8b8a79733222c45653d45481a8214118e5d85d9662a41fc3a8a08a107a9e8cd87d4bc5d06328628c8a8b3206434db09d1e5490589611769e90328e18a2ed0d4e4c910d1b631c858f304591526a5d8db16a176148f3105252564798d21b64ac828f32a451cac87d1524153913258a6232a18c8588f16261c1e43d8992d44b8c513e2b24a40184b1032b23585d05d2cc628951466389e8f7146254638329415bc4f891a5e05d11a648890b12da4f434a721ee2254904e9023257d05327a19c358951ee52c52c9f22d1713d29e286978950be2cc5244a93e79828cc90d221a62c2f9352c5292ec2b29897525e4d4598325751122541f88b30e518f713521a58c598a3454524b18c708f27a31c752564ed0b2dd01) (br 93 (k 8 16 0x25e08c829171521cc5990b0de2722021929a94e5649894f3cc2545b86328e2ce3452f2862c62dc8583308618d170c106f1521fca711653c479e619212ccd86915242c599470b3192a6897a2e13e45ca79e63ba9225e27c8b9572ca1e6564628692ca4086c49ca5e31c4787f13e23645c3f89f1e618e1fd572544e88d3442623448ba92204a90b708622c2dd4525e4144bc3f88f28cc92145049e93516641c869311412564c45989521a6085351b13e48c9c90d12345c48c8b8d23ccd109189482d41ca388b28a45c9f216204988f32a52d13928625e4d4a393920a648a917d3043a8408a0939036588979672fe4e4254589391a45714f2fa4e49a9431390c113a808de3192e19218c4f88f31c3243a94d41d03) (br 91 (k 8 14 0x344348f241c3683788f2744c48d9292d4204428a11a2116524448d12d460895a1641d3317f22e344ce8890d24bc4045093a25260a460be254b388b2560ea4046f28c564a39312aa2727887b85f0de6888b07520a45cc99630f75bc51a561a22345188910d28e4ec9493922e978ce142214788788f22249c9331664f9b63245d46092d2724ac3480e90725a218434b1a4612a8b8db5bc4148a880a46a38348792b25144a9171050f21dc348349126484b1662783252328e1748286b23c284ba8c52022546082da5a2deb186b27cc7) (br 89 (k 7 11 0x2846890b16a2724a4548c11622844fcf336c1fc6096318a2545893e13a3c49c89f0ea2d4215153bc4548287913a5146084a88f45c3248093b1ec214918a319213a404a28c123c4a84f42c4048b92d0ea42c3248090b1015fc571fcc7) (br 99 (k 8 15 0x388792624ac3488d13a42c4a44f85d22a414c90990d642c649234041543b90307b2168094620a236919472162020f44a8c128c6d88090b14618c6483b9821f87887b2924b42590b0e63f83c46d9052149d8c927c27a46ca3992454789de5388396321a20e45c45c6b13b2066d90531416ca70c126e8a88aa6214e12d2b13a42c1b65053f2360f61a50b20620a4a48193a1025046d8a329cc92a418c788990f64a4608538c11321e49f09922e51c214cea4680858c60ab22749d8db40cb5) (k 8 18 0x27495981262564a089c8ef27a7989f12310a4ec3dd290f12466884c9574c42c41d47ba5229c4fcb094d26a53c9595527278a2e13e3dca389ca624ac6894943445c4aca7252858bf8a941c27d032d455c9d92d20625c468779630ee26633a560f21ec2e89911a1161fc8907f16a3b9151624b48193e1490d22a40283d2ca4a51525a1621dc5085a89d16277a2e799820f627ca28a112e0d21dc4f8972c4154bf92b12e19ca391722a0d65fca3a5255479982628948c1292434828589521622a4428c52064f8a30b107f1622746929cc9))))))))
(br 77
(br 152
(br 84
(br 134 (k 7 24 0x344438cf26a09522c409931664ec778a712d135254a095d09a6796221652424c5a8650d2738ef19e1ee2ecc71422764fc679473363cc95a6a9486789f1de3cc7388a9732ae5649a92328e16c3b8f31661ee4a89927629c778cf08d9411e64ec4fb022e89991b1064ac6916a58b520da0da7992f1a29c88a8f714e34491) (k 8 19 0xa316f2ae4d4db3dc31cef0c996b2ae5d8c739c79823c609264e429c4f84eb524e4c71e62cc28c338c739c0bc9c89713e2446399e9d8ae95714239c9d89d8c71ce4f8538d119e1ee51c7397648882a724a53702189d2c4498b30b116a33c599de998499731222c422cbb10a2849d8788b30914eccf0db0ba1147986d1067385093b1ce5bc9f98e1622ec9a93b14316a738b318e958a48bb27614e36c5994b27e738f30b12662924d4bb33c638ca99d31e4f4b98b112b26a6fc459764ec3dcb78a71b652c9f9ce3cc2c49d99e31c3d4a41bc73a5a8584bd2b1b63bc94899a761ee4dc978cf28a4cc96a169184888a93d2de0e72ae4d451849a52979233dc9b8a72ec788d11de27a12a274429a239c4d52908b0963cca987793f1e64a4a987992a264e725a5899e14e48cc112924610e4992d10a3cc7792b0ce25cb30cf31d1b))
(br 76 (k 7 18 0x22a48c858a329227c4a49190b284c111607f25ea590b0934542443289f3049196a4e42c4338979232d4438f13bc5389185711a27c9e91520a28c18c4f92d21613e48d011153c4a712921648c48cc11e25a91b31c404a484f88120a6086d88116a7788287b10e36c7887f31c2d463a366988088f0f648c1d4ef25e24cb30b312236c1fc1e89f0be114b123629ce70871e229c418f71a227c2c48d9a6244cf) (br 148 (br 120 (k 4 10 0x36c9b8bb1371768592309f2c62ecb72364bc678ef) (br 80 (k 7 14 0x57431c8d8d3246809350db26a22c638978d326a388851de358b310111a4d49d09d0de0543d8850a23f86985d2c436c5b92f0b746c4d4b4875444a888089f04f98e3bc6b10103a3cc9d30420227d352c42910b1de1266988b18e1b620c608752d439c3a9620fa13ca38279b62362a68a90b21a48cc704f0ce4bc772dc69) (k 8 19 0x55101274b708313510634c5bad2604b5073935254c097623626a5742a8d313a1a4cf1de2161c43a8a71de36c1a43891122a1b4d316d26a42c8292322a4e85b8a72d53b05b94728648ca892f0952cc6f4c484a93e4bd2b2364d4bb1b613e5a9ce2488591b1ee28c5a8ef13e2164a85990b1e627c809052469d8598cf27e28c778779a6888229351e642c4a8d324640434d1136c5447b8ef09a1a4b89994cc290c71ee27c2c45b11a26e4bc798ef1a629c6388091a48c6912f0b527e34ada4149e84f89d0db13e6393745431d0b11513e2342dc9f88d22a2d44e8638f746c36ca38bb1e61e63dd1b13e148ee10b2364bca593a20c3bc9794e18e5344e95d1065a8bb1a5491471b64dc51cae89f11a7783689516a27c4698e8882d4d316e3cc5d8a724cc1))) (br 52 (br 156 (k 6 16 0x4a8d30fa8695d246266454664b893a48cb70b71111341fc7d1a6274b517622a4f46984b93327e34cb119e254919051ee4045d92231c39c5b92f1ee4046386389d1a60e905246508f1) (br 172 (k 7 14 0x12233c33c639764cc17668af212e4f4ae8db16a2543a8d1176588638911768086393325a1b631c808911824eca9a223bc82a4627e2d4858809ce31c679331de2ed151152da6643a8d113b2c639c6989194d24451d111a25a84b84f0da3448894b2025b96912a31d0d) (k 8 15 0xbb16e4ec9694f27e39c6385b8e718e1a2304bb0a116e3044e84a98e4bd0b14b2ba4fc1764387531d010b11a64044e99e888f10cf12b2ec778d313726a3bc678bb274428c711110636c588e72764ac778779e25a8a996313a1352d4c71a63cca1454344609010d11a64fc738ef654be89788099e888608bb3cc3dc7391526e4fc34c5d8c721c79a6a8d82f2454d12d4798cf1a629c408799793044289543419c4590b09e1b4788358751e22364448690b31c499422143dc8a8ef1e225e3dc8d9024e84e8b707a20c7994e2444bc7b90b0f711631c9d10b22a7890509d19e3c4911112162d61aca7935454269a25d89794705d2ea274979471a6488bb26604a1de31c8d8f75e44ec6390b2e618e2ec5b8ef5b436d5d454d10a590b2764fd152364bcf12d43dc42d2f0f710117697b062964049f8f709d4bc77a762024ac858c7276a68f330549))) (k 8 20 0x8588893545442c5b8f71e24a8b310b1ee2d4778db0cf2cc8a93a1e629a2cd2b27639c29c58cac9768888890d0e72cc750b30f72543dc8d82d86b2548a8b3344c89052748106894720a1ac788c72221de3dc9d2dc42c434859153dc4e96a5084e86789f13a889151e21e64bc8588d86f3dcd110b1e23dc688bb10d2224f87b2d4911331762549790b0910ba5092d0979014444f8ef21a1ee4fca7a2a9d8bc90d534799820864acc393f25e2563692d1ee48c8291508a1e62ec91895a224a83bcb68cf27a888f725a4549d15d0ae88339c679761b64bc888889de5a92231c4ec9791507f13a4cc8aa222c4a10b316a27a4bcbb18e25e4449689118e8685b4998fe4ec1e98728a8a9a23c539)))))
(br 136
(br 103 (k 7 13 0x1390813c46889d1331a214c4996e1de5386396627e21a2aa1a4ef25e6983c92f12a4e84b88b1a21f4628b12665b89794e4183e85325e2cc428a718e4f84e51722a4dc45c3d0d231442a0227227e4b49c9173124d4d313a10229ca489d31491) (k 8 20 0x2924e4405532aa272598831392522de4e4dba665192b26e58c2d2284c116a50c598b70b718a53a2e27c2cc608a704894920a609122924e4ca96d22a1f4598f226a454809392929f92f34c6483a8db0865546288a8c918a4e44f56f16e8b8b88950573042d45b93706610c8bb561592d50351c51c818b527a5cc418b30c128c4a49591516a18c399392ae52c8183d95925228c830a3181206a39924489e13a2d4518b30ce304216224b71462ccc923c538538c111518229c648d20752cc53ab29f83143596e29c5a83c8d108d1021e4788d116a2aab24f98e26e55c5389511640c9c8c916e1b62cc564d32063252f2461a631c1a655c9794eac8b312f22e52d4916d2e252c6d8b116664a7a11614eb489f2925644b4c127225a5b92312310e2dcc751c2cc4b93f0a1256234b88b327221c498a734c3c4b685089d2da1acc12564fc6984a94e2ccc74a4ef))
(br 139
(br 100 (k 6 13 0xa48a913e4043bd3729e1ce1dc4388f13e304858b34fc8188694f2fa534828a7a6a4ac4f8a727e22a1744386b16e4ac3a8a7296a089f8a74e4c7) (k 8 18 0x3d88927e23c6782e93e27e4e44549c9b65a8a59630e64fc479150aa0eea081e49d1526789f2c420c2192f27a5cc53c8a8cf1630ea3189590527a4552331c4bc438ef38619ea992e5b89588a9390964b8a913e5984549c98e8183c8150ee2049b83c8970ee264f725e48c33c4e89f206688e709f12f0d24fc8113233c50c698992c4c509e94912a4dccf1b621c4b82f93a23c739661622244c84c8751ee29cd32d448c27cb19232d433c459571664b96e8088a89f2c64dc2b92f1232065bc9690d22a27a4c89ead227a4ad49152a08b48a705d1229589727e21a25c589151665a4db0db35658c4596e8098226a1d45b89913e31c548b309f26e4bc919495bc4e4a4891949594c50772d64dca6881282314918db09f27e21c4b8db13a598c116a2dd010b72ae36c0f23043387734c4788712e2dc6da6e4fc918c72568a85b85493f25c598c742cf1))
(br 133
(k 7 15 0x29264cb792d22a13c478750b129e2842788b2c69482d4a312e17c968b711e738f30c526a4b49590113a2d44b54b2ae2dc9992f2cc4b4959930ea3441d49a92d1e2b18948c51e2599530598a72569492d1e254c5f05487b4a4738b716651c6892d2aa3c48f31c344598b725a12e4cc5389d1062dd2918e404cf)
(br 138
(br 103 (k 6 13 0x29e4e4a1841ad64d4a389713a0110d2588c7292504a916e1222c4698799332ae1ccb316e31cf107513a20c4b89116e6883b8b329225c6889116e48d01) (br 153 (k 0 0 0x0) (br 131 (k 5 10 0x60ca19ee39c5b94f1872fe53c9f98e13f58c54a8214e53ca08e73244f4f1) (k 8 18 0x3042a4508b395913eb794b4a4545390c91232743a9a21921ec21c7881b0893241e82f0962786302d0d21521ec6887551c8f07516a4f8a74dc29c9c8688c927c9a887078a926da7e1230864ac3589f129116304628b7a4655ca586283d2e234444946a38f131cb71e60ee0ac3384d18a21464cb50831452b22d52926a698428a931c24c428c72dc0321c43e8d12d421a36cac83c8b10e2284b54a49c9a61122a46d8d12824e4c70a1126112339591592025a8c72dc36c588ce8ce4e43a8b70b718e9191eb78a89012724142842e88f10e24c152505492ce214db08314621cc74a46449c95148c9aa7e28e3146086894109e4e4478870c66388092913a24c2788f2dd4f3dc28c53c4796a3141b4448410d21c4a28c7142504a90ab89f29c5996f29e23c4e8b708715236cc70b128e5245394511216653ca48c7152479466489a8b30b72da4f4a491e53c2649f404e7))))
(br 134 (br 150 (k 7 16 0xa38b72e629c738db1071ce1391d44496e5a8f30891ee2d4d315928e58c1e8411e6518ac9610a71062cc67ac612e28c999e651ca914f2a2594b098112f27c7984c8b1504c10aa2442d425c9589f09228e4ac4f96e104b11221a44c8c11522cc20c5b99e4ccd1) (br 145 (k 6 17 0x1b628c738c72066495919e12a2a4649592a23142b87514e33c214a888f1ce2a4628a728c5885acac98e0d231ccf4fc2a4838cf4cd290cf18e6885a89118a36c28cb718233d01) (br 149 (k 7 17 0x50c3b8871a62a4ab9391ce2cc4a4248890d224ca89572dc1d4a09392a25b42b98e10e55c9c8a91532dc818a31660ae4e46d8c931c4f0491321f4428b7112244738a92721121f4538538e6638448c527231ca79a640c9f0a308718e698b30f72022cce71263cd3f0f70a69552ba5b8a72ae40c9f8e71662a45a8c94e46985a9071ce3245b9710e753ca19534a52f) (k 8 18 0x5cc538db16328e41c51c438db2dc9c8398972da7393f2d479812e4e55914f13e1ccac9371749a99e07727cf71710321a4b534c2642087d2b251c4793f14727e34c739063cca31351625640c8891ce4bc598c51390ba254399351122140ba4d4d318a4b89933c28c4bc2789f12a9c89305b1162cd332dd0118e26636c478931431de52c9985b20cb193f25e27e1944c8a10491324fc73041c5b92631c468f21a636c5b9122a93e25e25e50c4f2c628c328478572ee17cb796b14e2da4cc9f27e25cd309f25e4dcb7166808a888926651c9f8b314e799821810c61cc9a8b193520c4f95931c7989982593327c9a8ac8973146399e12633cb32a41cc5992f2c64dc8393f0b728c29ca90b727e29c9c97131cc9)))) (k 7 14 0x16725651429ca88b71627b8639470c723c598a32feb18b69912c22cca78a71629f85ba661de31ca29a228a554a197f2ae51d3914f0ae33c958968b114e2dc2a46394514723c5b9827b93341c39c628b3146256314ac8c928e4e4c740c31501)))))))
(br 96 (k 7 19 0x254518f32ba25ca492b14706929251d1113d2228d9de42c24c9790b3dc8690f11126e55c9680c4f72f63bca316a1a44b88686d2461d44b86525a20c4f8ef07d332434368ef25a25cb12ae2d4991420ae24c5a90d2161a45092f10d3bd4936c28c8d9730f722a51c979511050c64ec4f932959610b12464544c8a790527e3dc8590111129ea49231231064c96128c349b673852d5f29a13e13e47c7ba025344e8b21a442cd11e643443c34ab22c4bb) (br 93 (br 84 (k 7 15 0x23e20c9e8b9867a1643c0e428828ae2368b51dc47c4555f10b3dc4789f3062987b86b12a25e43c5845a88f12ac190e11e79a1a23e272a994724658c8592d05908205e2987ba160d4e716a2542e89f4ac0fc3688d0952164b48711f23c1968d84788d0e48287b843a164d4a585a9268a89190b4f44a99e28e47c8a95d25623e46d351e64bd0f0390ca10a8a93e6888584393d4544f446c7994e27d1f11b23e42cbc83943cf1) (k 8 17 0x34c4a8f11ee22cbc9151620530f72165cc87a5a5883ba22868968c99572c641491a7a22c5a9a214e42c439c12b25cc8d90d10b09f25eaf8cf2d442c9d08713e454c188289521625c73a564351112b3c46ac3794325e20c1064e96a3cc8280898922a2746593e6888691b2e626a5d4c491528246c39d0b4ac33c39c679792551112b3c459524164828a49ee25c444a71051ee48c8791622225ca68b120a3dc27c8291148c4392a2467889792b0f34045c5114344bca994d312454919a29c85892f24639ca488889d1e24e45888b21e9588d91534469)) (br 88 (k 8 18 0x48c8a92b1521524bc919ee1de4449f21e2c22a41dc4b91b0ba498731161164ec318db0ba1cc22d394ac14c7d39c4c83484bd0d0fa1dc9691f2229c8f70db0ee4c9a623c4fcb094f08aa9e4b41c9352c25182e86d25a48ca923622255cac90d08e4d422c6d8f32a42b29a90d1e65382a44a8ee4fa1e08228cb094f26a26a5645a8478ba5483ea7215214c9f88693929a50414ac253d2d2367b821e54a6a4f51f32c1dc5a91518b12f22aafa722640743f88f12a22ca7897123414b89152c20ee2d44b91512a48d5913246cef11513e565350350f72360b23cd3f1de22c5d0a711e22c950970f622c43c438a22d4772a4cf) (k 8 21 0x5d2f223624d4910e4f48f9590a91069793924610e2750b14910e2a43393f1322b22a53d0c2274ad88f89742c2a48fa5e27a4bca689946c919e222a47c91a022725242491b12f27d1109312b0ea2e8412b25d49786109313e808cf1322a4e705d0920448d87519e2749c9590f71a243d0d1491064cc8788b12d23647c6792625c918ca83510a21646c918ba11e0f54b3c4a932c454a48f721a5645489e9472661fc979e248c43c7892332c738a70a725e3bc878b092b0ee4bc3084b93922a7789e91513a29ccb1a5111326d8959390d21844f95927a2b247c678f7404d3))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 122 closedC1_1 (br 117 closedC1_2 (br 107 (br 100 closedC1_3 closedC1_4) (br 97 closedC1_5 (br 137 closedC1_6 closedC1_7)))))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 hF
  have hn : ¬ Goal 238 c := by
    rintro ⟨b, a, d, hd, hlt, h⟩
    have had : a < 238 ∧ d < 238 := by cases b <;> simp at hlt <;> omega
    exact hav b ⟨a, had.1⟩ ⟨d, had.2⟩ hd hlt fun t ht => h ⟨t, by cases b <;> simp at ht <;> omega⟩ ht
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  subst hFmem
  have h106 : c 106 = true := hFq (106, true) (by simp)
  have h132 : c 132 = false := hFq (132, false) (by simp)
  have h92 : c 92 = false := hFq (92, false) (by simp)
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h106)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h132) h92)
  exact closedC1 c hn f1 f2

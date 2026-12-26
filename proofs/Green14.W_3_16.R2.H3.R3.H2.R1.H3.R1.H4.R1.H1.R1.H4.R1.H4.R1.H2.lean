import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4.R1.H2`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 109), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 136))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2) :=
(br 122
(k 8 22 0x7289d12713e4bca32a6146578989432566144188f2ce2629f89f0b71fc398a30e216e39c838839265a824c3990b28ca107116a4c4508b38a71429f83887516a4c4509ce5798615e2f64788108312627c8598614e21c5b8af2cc25e1fc4f9ee1cc1fc39a0e5a9a608259c9c87d1392965b8970e229c144389310da5783f8a390735c25c0649686516627481062b899103989720c59a625a99e0b512e08a4ac5383126a5794b30c5bcc48b70932d4538971666784f96926250c4b8af26e1661e45797127425ca196f2c64aca598628c93a2a1462cc9392b15a8585683c8af2e22b515256699e25240fe3c43189d49cb98a31e62bca9)
(br 132
(br 98
(br 80 (k 7 15 0x29c698851161cc3a8a309328649499899939286b694709a21407b25c358e62866197d644b50970ba13e4b4be95112416c9387b0c313e24a0e28c6988714e2dc27c4b90b1272dc518a731d851630f21cc21c4b8a314e1e4c711616e31c5a4a393930a9693b2d425651c5b21e4041cc93ac62d4269828681cc63a161c45bc38a7649cc08518ef10e2dc868c714e2e92d03125a24eb69511d495) (br 150 (k 8 17 0x10d0a631c3b90719d6b40e4268650620f4750328c716e4bd4f1730c71aec292f352ad9431892464cca187b13e2cc86825c978b753ca190d5942142c8d308a3aada2541664344bd43595711430ca5c497850d9925e5c459352a2a022e26748096927a4345b4b19710ca4f4618b313d0ee1343490d1049c8598a314e4344fcc74056512a1334044e47119120ec08b693d2c64e459cb6a02b28b32d22548688a2dd410d721e25c598d487d35a0d20956d16e1d44a945404c1) (k 8 18 0x12e2cc518950fa39428a822560cc4f859aa2504778c310e388448ef28e27cc114714e33d0101585320e254808c127c198a31a90b2394c887124a5c4a8945191202a08fa21a394228cf1511444490116a438938a716e5bc778d321e404c316c1cc9288b0ca28a5949ea8230480822d412565b8c31a621e31c6093d2d4404a71a40be1fc3b8e613c4fc4381928240477aca4ec4b853c9993f35c3a94721e404b883112a6089790f24a28c53c9d92e51c4ec9295941c4383886521627435c45a8e11653c778cf25c53c95845b2eb2867a760be4ec95a0ea08b984b8cf27651c9982d53ca192b13a808c12a45a87787719e5983c93d2b60f4868e52a234ca724c13c5b89793a34c5488685d2ca9c85189714ea389394f28e4fce510d25624c72864460ca08e50ba869454ed5114413a5b94712629c43c69897092434cf40485)))
(br 96 (br 128 (k 7 14 0x13f15e2dc638f725e5649597132a2a44bc2a420a761dc579590ba5341b45985d3321364ac39d992a44512b14d52c4b5a11526644b57133a56495514564d48c293f2e21b435cb18f72a43dc6b8e705b27626ca91841148691232aca11256443cb18a1664b88ac92a25c75) (k 8 17 0x12b0e651c4f83a88121a5144a96e26c2548696a24a0d22dca396a13e4a9ce24a2543a87316a1a44d9262f616c3a853d3327e4f4c7821a56398a181d0c9afe4f8b38d71ac5aa4e0d68789589314324a2d50d13e1d4972bc28a1865cc59a1624c9513a14d14b29ac085d35c4d8af1662543a88a14635c7b8af12a24c229254340ba274598a921e228311950af1262744503a39c18a4a4341fc578932543dc9d89315e4947570439cb298100a074188b70ba0f60c4a299d2543a912208a39692964ec2a4932162e22bc4984d332094228754959711743292a434b515b2a64fc4d9632d2928a78f71ae166534af1a91022a41097139d454c409eb297d18e2d2594752de49ca28ca89e8e71aca792b0611ae1fcf707a24c41c208ea4a84987f16a224b2925434a1)) (br 84 (k 7 14 0x7b88528a8089b10e29c4f4ad88710a5141c5392620812143e9314045396614e23cb716a31263ca083e89893aa287124a2d42bc4a9072564c4928b52dcd710b1ce4fc4f8af256322674858cf202a083e90f4c416e738ca9531ce5789d8c225a4048587b1462bca725411440a4a26220c408cf2d4c7) (br 80 (k 8 15 0x4393e28c4d8af17b0922d4664928b530a2543488f21c4bcaf2dc7784a90104f0ee3a8b715e29cb31070da20441c7912e1021d4a312727a578a59272c64fc25c96a1e8584a86994512a518b524c39cad88795e34c126ca8752550130c0f4248af11e01e404268b524e29cc335c30c2dc9c9271fc30c5190b29c07a1c5993124340971659915b20257c9585b0e286b2227e1c4869395441cc959512547506b92e1841d8730fa0fa2bc858c30952512b13f1025447513929a0c41292505a1cec889f8e7083135850752048921a10626cf72d4c7) (br 90 (k 8 15 0x3c85d1ca1662745914d0d650c7292b17d434c89252243dc3290d05798e4e820c9724a1aca386520e5cc5999e0cf0fc4f86b09d4bc4b8c31ee33e42c9f89728e30ce70cf1a66a4ca9654ed511c41dc27cb887524e25cb312a24c7383b8d30fe42c2cc7393a618d70c325a21c30ce71ae388499251ce35c25c6392721639c24c1990b0f639c3f8e635d81062449022a243c999270cf2cc4d8950cf15e25c930bea1a4944d8b312a4f53b14f27e24c868f739d31) (k 8 18 0x1944b81b12611c5c4b39450f614cc389f43c7787798549c4044087b0930f21ec3a927194e712f21e4ac2996e09621c408af0ca0e55049282c8e708e134811049892d163404a71310c229643d0114b27e3bc879471c443d0723c54c338e71de23ca593f13e1949582c8812962b64b52712b1fca720c1d42248b0d61461d4989252bc9685b8a325a1c4c31266b8618770d21d4928a293d24a30c4188910e73838a5a1144e4518539864c49395e6386b87d0ca43c538a292525c5153113124a24c4e4af1850a22e6a29250ca1f4388af59c5396631c14e22c59881214578d72dccf))))))
(br 107
(br 120 (k 8 16 0xb68950892d42742289518e33c5a9524ac2d49a8c492f0c628cb715a31c7708b16a26a4489d1311c9664254b2ada0e44f5371db4bc638e613a5195e2ca254448b52842a4b892b24a2564a89789d33c274609862b4930670f62246087513a1ac568a78c72563057317326a0feb69810fa10cad95928a2b4f318724e3cc21a860b24d43e8952da514928c484d2d4a108316e30c578938c314e2b45793a30458c9b8b733d2d12511228a6789d14230c538ad24d17) (br 128 (k 8 18 0xa31ca1144e8a28931491265149b146254136498498d2628a293512a639522722a45b43288b065292254a9272274998d228c394308a928a4e52f0a3284b706916e28a2661d56d4bcaf0951ca2bc2bca595331c9a8cf1ec54c498e516e4d49e9311712624d4978e2524c310f14b28a58ccf18231c254a113a13a30c508931ce5383d8b195921e514c11261ac50c0799e5785794128a4bc6196e8b86294512a2244b4a28e712a24c12e53c504a7926a292d314514c72a44bc9994e12d20c22c54a6630cb742c1ec328952da3144f93116321e0be51c3f862a1e4998639c2744494e0653943689513a4e46795e0c513a268771461ca28d331ce2bc565392dd0d) (br 84 (k 8 17 0x5ccb194314915e5b8c518e1ca494495710af5b45a9591ce388498b516e31c8112d28a1044e8b71262bc7398208b9255047b8b719e184a4892982348811171ee498e741c1c4568cf18e0e22b650dc53149a8b508bac64cca993728629c690c524e08c9692b0c509a494b2a82515491020e220e4588312725c52c9b0a7a6620c9384193e608a716e7385bcaf98a3dca788b15a49a160d22d49684e8c52166386395e2b2514a789315e33a2bcca9251262084b46310628cb689328a25495a92608a2845b02136608ad2050f0b719e31c928929630cf0ca2dc928a316a9789289328a6550b43d31) (br 133 (k 7 17 0x13e18423c3f87b0c624c6d12e3029293103a51424c938c7073312224349161e44b98a10624c4f92a1161343d9270c21fc1fc838f72be4bc278c321e3588312e2b26048906393621a25c651490d24344d4b45c44b84aa621a4a11270f652c9889520e24e4cc508d21121a45092725ce72d452cc08c324e4cc0eab693307f18aa08a58ca2821948689a9684f4a7a4e52c279ce05610c61933284b7) (br 139 (k 6 14 0xc28770c71d42e87d302254a28b19450861fc434b98ef3cca195e2867385a94227e43c3f8a198e0ea1743b83d0625c44a94239c49ca08a125e5b98a11623c638771ce4e893) (k 8 17 0x13a1044d85f06b2da13a495312d44781acad9334bcb712b16d4bcad93310658ca9a762a620c4587f2662744b86389713a9d8b889d2da1b49888905309e18c4192511e395492dc618d23264bc9389714629e25c2d5272752d0a283a5c44946d12a30ca10c313a284930971ee24caf04516a1a42d4968c514251430ade30c204498b50d2274508c325c1dc3489325e5644ed8121e1ce2d45089d25d250ada922d4618229850ca1b4628d22926843a8c52822552d0b50da254a149d0714f0fe13c1952712d30a4943695e18a224b50af25a2d5951531272664489d92616f2bc2e8970af1fc4992d28c5b84b4ec88f12e1a49d069296448e51942bc2bd3b16e928a492a3e84e84e96a4b4c283b93b12e28c9698a24c4aada15e49c9d8be94d36a1a4ca8af2d44e9254c50d))))))
(br 87
(br 134 (k 7 16 0x1cc3e8e521e4cc4ac9987d21e98872a4e24e27c50ca48b512a1e42e93314349c79a2a3f83393312e4bc3996f29e3947991724c22a6146519549c368b52d253c43c9397b2c613c13cd69bd32a1744b84ba4e72893a2a4947d12a448b793907d142149310971ca4e41f43a9425b4989864cc43c4489986529a7286d12a4c4c1404ac8cf) (br 138 (k 8 15 0x24e43c4c4c299e30c4489593b16e33c4ac4fa622244c47924e4e84982518e2245a89d262254ad09b0c34ac878931120b21b4789890d62569894928a49c9d1352b20b22744a86d4c4b298113b28a4c44a9e2569d20ce1d425c77931256504f313e0971ce13e43d2728a448218891d4650893921dcaf91e0c72a23c48916607a1ac618b52da1fd2b1261f449c4b89f33e5cc524ef1271de3f8933cd8513b1ce4dc798510d627c1cc879311866388f0930a24ec358988ba09a5a83c4639334ac9f8eab886204a12c2894311e1f48782dca29e2104638790671ce30c3590f0a23e8fe0e61f4799260ba448738938e71e24cd310432e61ce6388f1492e230c73b1a3e8a4ab23a92a608789372861361f54130a082a29490f72864cc9f86714e2e229c9b04332a56a6207f25629c569e22e22b4a49395042564f8ad21e9898e24e22e5cc23d0f25627c7f07992a23c93304a9) (br 139 (k 8 16 0x1d44a8e50808821f472b12504290752463dc9696d13a50cad069141224ac8bd8431652825b959404d312621e1261d43e95913c5b87990f4b4c112f1522728092d28216a4d4a095a6787890f24a56ca493f1412b61f4c0a861632b65bc3fa0221e1e41f5012754f0f12722b4388b78e512643c788c14043c4a7564c30b32926043d8b293d29250cbd95b14312e275a72b26185943c95a214c70972de5c4cf09525a2b4b293519e7883592f16325ebd8b313924aa090f1e22464f44b43995a6395209530c4b87d0f70e63f8a48730ba3c44a8c094d0ba1f8c294925c893054512314e0a21c4508752b44e85694526a43c7498628a534b18a293d3cca490f16321e1f8b792e50c778a78973dc598c330527) (k 8 20 0x2665c45985989223c4984f8f724a254a98931e62cca90930fe2dc449e229a3bcbc98128a25c3bca28973cc51a4e0fa6049b93516a27a4dc8093516ad79490951392d24fcf113f404a4ada5442144a9d20f64bc4ec979352b45b4f12665444ea8a27e174bd89f1e64d49d8b51ee21c5996316e4dc51474a669899e3063dc5489d13910a33c5489d1eea281c8e90f62c6544788b5142448959531d47304e8710be26c7b13e5198e09d4e44b85a849a6a31cf10970ea59c638b70fe1e8a7a4e618a292b3261d49a8931426944e89aa7229e27c349892ca4285a86b0fe24c6786393164c1044e8512b21a40c8312a2428b73a4d3))))
(br 97 (br 128 (k 7 17 0x9a9686914223c3f81e4c50c12844e8b39664b8508ac96d1d46287f04b89d1a45083e9652765b52d2728696e27252c988953025140f4c08732722852d29212a12a9698129225a72945256a38770fe638a71af2564e4ac93128a52c53a5e21e3143b8a71662da6647893926a25c3e8c10c11a64a8c528452c478730ee21c9c87f1ca274568d314e49a2e262564b18c70c129e2ca1d45084331c3fa2e73923) (k 8 18 0x938b18d216c27cad9635cc988988411271dd3b16324e738b18b34ac58c4f8950ea1462d4e721e4ac7f0290862d42282de93835ae24f85a89b0b61ace503d43d2d09516628c418b70c720e0c49289526256c8f25624e43c6b12e50a160971060865986b0b5082968b608aa1e4789f16a3488a8972561fc8b8b311e20ce72742842850721a3940f49e8a143c43c8b87316647851d4b2f65bc729ce498938851463144b8d31261a61f4c095912e39425c598b73145a8698ad16a49a2e14229c4284f0ce1dc4392b12e27c5184b9492a241cb70ad2c64fc4787f45c4c44089715a3952742c39c4f93b1261ce57ca3aa218e56840981315153a44e48786d1365143bc4e4a28ad1deb28a724c22e5ccb48b7a6250c750fa214a289317322e604a72841024e94529e49c49c3e88793a24d154ec51c2b54f0b88b8a5e2153d26a859434b4f1)) (br 147 (k 8 19 0x5384492d0fe29cf109f12a13c2f8398832723f90f2a44545b8791061cc868c711210d0e64496a1ca31c5b88908a3e84588916e3bc6510f1463947986116e3b88686d08a39416e869231de41cf70ee9d8358611462dd2d0f71121a486942608b31470730d6288e91450a721e728e9166408b50c70c7276729070b726620d0f03ba1e22443c999232dc6b08bab2114b18798a31dc45ca0a5a4ed471026085b8c70e62da5a43c841434a13144543c45a8a11ca448a308522a282748a316a4c49d10b1de4548388589f21e41c454b29635041c4e5204064388b50f2748a131487) (br 152 (k 7 16 0xad0ea2d4a493526e29c39cf70a99ce2762b4e90ee3c51510108a1ec292285731463aa1e4345145b8269252d4624b189f24a51428c598c74545b9011dc454478979251dc434878978ee359014ec3dc869950fe50c42c5aa4a404a294207d23c5a926608404c716616a3a44f84d1de4fc9d9370d624c568b3454539a621e27c2687d2464949a8a721a5245987f1162dccf) (k 8 18 0x12b0c65cc798931632da33d011a63a4568a11e21e65fcc48a5989202d4879a7a2b462456a5618e34c8703290125634c50a92292a58f14dc33c711011465445a86398222aca06731e22cc50b74cc7b89984f0e6358638d310a448b30b333c9f08b1ca2d4c99a71a61dc478c10cf2dc2845b8d311e63aa619e34c9586988f0e22b4679ee2663dc6796e9786384105251c4fcb88b71a4498638ad16e16a31d4727e1a4e90638930826095218224c679e213919e5bcf715a2cc5b8569534dd4116f1523dc519ce8a86388b0c51261c45a9522842044f83f18a28648c9b92f0ce22c878d61521524f8a351c1cc933041c4218629d222c5b99e838398348c216e6544dc638410e62856d3142848a9512244984a89c8871ca4dcac98a39d0114e33d0d))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1 (Nat.shiftLeft 1 58), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2) :=
(br 116
(k 8 17 0x5242250f14616e8a84e8e50e542c4a87f13e454cb09da42254c51211211c4a38ad2a221e254518e716a4e89091510a39c4a91229c13a23d0f25e2cc7792134c499010890d248c929392426284e850b3a14e4b4788a11fc4a84ed212b24b43498a938b894915a27487923202989363044f43c49395a494728908b316a2dc4a98a3041943045a87134c930d30fa6545692112e10a39c938950f21a44098a30429c4795124d071592c629229e29d2f146a58508b195922ea4a7e32c304305631ca1ca304cb15a93a161651822543f8a718a698ad173242524ca96d2b24b4c71951824842dc970fe5b49d8a339c97a021e22c63c47f0f11a64f83092125c184498a31e44acb18b314632c7393b12612e2cc9589f204c109333a20e9d8408c139c9395a18d12e3e92b1662b43492a8a85188f12725451c9d95f1462929396a1634ecad1631964bc53a1624c919014c4c3)
(br 96
(br 132
(br 74 (k 6 13 0x879470e70e612639c1cc5312e518408412765b89d90f24e57831c57ad650a7a29649c24cc315e34c7709e8932bc699b916e448448d30e6285070448ae24c2487316616e4ec658931f4c5) (br 98 (k 6 14 0x5148422838a7632c32c890970e635a14c268b51126641fc5a96e1040487b1a4a106d0fe27c5a971202498b3) (br 90 (k 8 15 0x7249e8b31127386b90b0ca22439ca313a24ccb25a1ce4b4d881889f13a07496ac20cb1ce42c6b85f1c4391260ae4ac5189582105a494398a36c4188d337244b5a0e72624f495865126224224a792b352b292e26239b3216e4f413aa694b0970972243ba7a5f4e715e216968458c712e2bc4f93b5fc5cc9693b0ee41c4484f97325adaac628654cb697d2966d52b4845a4ac839ada4b44b49286b8e72421447b81d0ca1f496ac224c812622960f4518930c571) (k 8 15 0x2bc28d270e62164acb18b1af24059913f1262dc6baba25c0122082088a124348650fa1c49d08f0fa52c5986113e0f432c4989f0122e8398479ae1462cc958931f424c5988f0e44fb5a13a24c958958371275b4d70a593b5c4cc8fa5744ac4ac7d2cc7118316e39cd78d327a6642585f2ba27c8920443ccd8330b65fc958c996f4045a489332024938b586d3324fc5a49e9990d2d69892f2ae9421ae30c278378c30d718695ac24c44c4730731de4ec739662dc594858e70f60cc329990e60fa28cb7049a564cc8795e448b88812741042bc8904ea8e43c35cb193328e5959b2863689728525))))
(br 87 (k 8 18 0x3dc388771161a43e8c58f303e15c3983925c498ac88f15911e5b8971590f639c9306912618d5243b9952ba4955927c4ecad8b193b2e6a49e609f58d2b224144564919531ec6187392627649c5e4a18b51264fc3cada9095a0822626388f0e62243c87d2541a46587d062144248a312614645449c358b529a25c7d1263c49291228424c4b8a15c4564619532a223c3c8892fa6543e92a1ee24ce50da8782b9150fe3dc1f4a112e11e4bcb712a256618568b28ad35c2b43e89b87915a4789512ea79268b8728951ee654655630c30a25255927e1263c499a1e48501) (br 97 (br 36 (k 6 11 0x9882d0ee1543493e0aa4c43494925a5949d1012621b49084544e8a658c8107312e53c952561dcb312522a2164784093a484564808cb16623c968411ce4a95a2ba394408ac84529220c3287725c0c432881274b5) (br 52 (k 7 14 0x9287f12e5ec7393b10f22a4848f25a1b415c328710be1ec318450ee09a51c9693b0ee4f83f89726232c3889f27425c4187713e4996a2c65b43990113a2da1cc8312649c104ae83b0fa24c3b89f52424c2744992b4843b96a2621f4418930e64ecae8974940e94222e42c4e8ae88a4944ed152420da4848314714227c878d724cad) (k 8 17 0x13b27a574bc86596924a544a120215a24c8584983d24e5c50f0a892d0e2664810da49d6513b4541ccb295d1272c259515242208879792022aada24a25c2d5170e624a25456a0e11e27c838ad1ae0812c29e95124a50ccb09515a96a162f250cd49652768a9010aa0932b45b882ac8568e70e618e4f839a563bc9384b8274478b35c4bd92732c65cb093d1ca4aca7a762850f17316e31d0b246988bc94f29a40428c838b709314616d1516a11e568a120215a16643c568ef16e8a901126208bc9012922aada15a6ac4944aa9250c6b8569610fe23d1516a2922d52d20222a1fc4a8a313b29228c5516c1545984116a49ab22025b45a8b092b24e1ce20c4795a8a86394927e49c8a8a49732864fccb42c91a623c87d))) (br 81 (k 7 17 0x51caf95925605a274278973521553b1961020e61443895b0aab69ce15a5cc7b16108a1056509f24223c3d84529232c498ac85f08210c9516e20c791432fa5e45944987b16e3e89d87b564890c19651ee24c4a87315a2049f25e1ce2d44ec3924a4bc552562ca0b42a84088f18a2b44a8f2b68498b70be4bc7d41c454b285f12f16e16a1442a8f6204390fa25e25eac8552250f0890a12da52cae8190825643ea4227501) (k 8 15 0x4588909639c25c8f1de1ce24c398c72045b427d3b2f29083b91732a10424c208da0e22241c44983240aca1265c4b188121e6ac24c34963082b286d1ce2c650c4996520e9da4a13e24c8784988241c4ec738730972861e42484b0821cd9d454da92a21e2549087d12103a4993124a0622543e91713309521625d0f22e4990732c6384b8c7079112574a483159492856a620a631c44a4212e1cc9592741c4a93e5082d92122a0e6858ca907262738978450a13dc6392722a43c798f60ae2b48783b8ad11257c638f61fc8b04915a2043f85693109703a1e4a11cc4b4830830ee8a8a499b0ee2849682a95d14c2842a8e68393e5a84088583faa6298a99653cc4a8631062241ec4183e88f12a87889284124a59331e61e223c2889d1e64ec7392d20e4590127cb7)))))
(br 120
(br 90 (k 7 19 0x572843482dc4b87f25e1cc2887713e2bc590d2988284af0d215e1943b9963e89318e22425c3493115d2ca1a4a992732c31c9585326e49c5b8988939595247710a24c8113727e24c928639691f48945414e5b8f318e0fc15e6391249438853cc312711253cb4b7a3e8a793531e595950d70e2aca2e1024f4ac87d1364acb284d8930ce25d7307713f4c4ac88524e638b187712628c438ad26e4fc538c732d0b) (br 78 (k 8 15 0x4ec9a92725a29c4288122a20243c9e82c93d2ca0a4929424542844794e348388a724a4547d13b24e2bca392515a2925e427c4b93f14e3bc8124e8a9232169885794b0af454b18a32167a84096324e4549688796524a2024948a829b2a3c8d229a204509014c42bcf511509524a0fe1ec029252846910f1864049995326a535311173d4d72dc2549387727a204578a315a28e16e30c80a9e1dc9e89524a18635c4a93d2b53105095e254928650ee3e87a87a89f2bc254ad1530f612a568e22dd150b70e653c998a311e1fc4c4b195f27e87a166588b965276454b18a71ea2c64ec4842a8c32764549795e26e454f52dcd3) (br 80 (k 8 16 0x14e45c22e49ca724a24c808858b18a724e3e92d1de494b28f528c5249c90f2424bc5388524e4c4928f52bcc30d71ea15c5690f06191727eb290f26a21e28c3e94322e2792b42c3f8a496525a0e495803a1dcc313635c958d20e22547d58c524a593f12a98a021ea2245192710b13e4048529cc713f2b6494a388093915a51c9f92f1de1041e4ca9351121549084112a57a9e26e4acb189331653cf5276698ca85327a5945689311224e28c638ad42ccb) (k 8 14 0x631ae4ec248b712e0a65c4ae87a92a6586189f10a25c778d316e09b30c438971a62dd1729c4b44a89b10a1544dc9389509653cf52625750b06d12a4c50115d12a564239232ca26211c9196524e8590115d12a1ea49901216658ae8aea16404909863884584789f3d43b8ac8412144c4a711511525649cf51154c50b2020f2214968f512d1ea4045753131c43c6b9965184988510b28e53c5b92f2427a9a6408ae9250490f2164698af19642c9185b94315e8b84a92124e27ca594722eb484a90b25ea89393d489))))
(br 128
(br 68 (k 6 13 0x29c4090d13927a28c4b8851ae5b92f0c70b625c218cb276424398fa352524368d21a632c3486f0fa1969d8a70a30fa1b4398c729625cd74d41a4b295925e1b4698950d31961a4ad8952fa87921276568e5) (br 64 (k 7 16 0x538e72c62cc5b8851ee0f459c7b95b29a52ca194f34c50c5393f31c0f43f8731962cc5b8a79691e41cd6d0b4664d496d2761cc848fa1861e44fc7b8b316e9887d2544ac638a70e634c43c638b70c716e14ea697d6e42dc958c714e4ecb8a621f4e510a4e86389b10a2dc5998a0c72da184c312a4c4ad) (br 98 (k 5 11 0x2126194b14e4fc1361e49996e4dc53a1a0a6398d318e1ae34c69) (br 154 (k 7 14 0x26645c9183d2dc4b90d1961a65cc9590b2461ce51c538d30e62724acaf58cc30f71969d85b9ae1961966dc969860624842bcb9abab1843c65923574bea7614e2bc5b85935c13b30c5fc3d57464cb189d93717f2e2a7aba3c8d2ca843c5b95d30c578cb0958a730c3f87313632c598b715eb181c8a721a43c65a763e858cc337a13f32ca4b326245746114f1ce4dc9fa1643531) (k 8 16 0x21a56c9689d8d74fcbd86189b27635c1486d1b93224fcde92d1856f13b4e42bc219632f629e8590d2760d742c9190d2763093909d8c325a43461272b69690c32e25a49d93d14f13b1963ca1a165951a431c578698fe1cead8d707316631c4fdb52fa6556907f14e2bcd484b8c22158914f5e42dca78d710f1ae6186215e63cb18b314e3685983f8a71662159916458c43caf1a631c65a1a8481cc57897296574c327635c659490c316e308fa03a144188578c312e12e5346b9312761c87a0f628ca686390916e1a4531e495)))))
(br 132 (br 68 (k 8 18 0xd309f1061a41d94e0aa658850f624c2bca68593325749e8850760aa1a4578148af09e14cd998e35cf50cb12e3e96e09b126534bea1a1ce54c4d87b09b0f6495510e712e868e266431c3985792f18e8694227e24c53853a7a4ac6985385b9ce1dc298d32564ec49b5a14e12c2f8930c429c4b8ca94d2fa434d72b2a892f05b8a358454ca690b25e34cb28b74f4a12044f4508af05b92e2845398e34d212d435c639511ca1c49086cc97a7632cb296e62895) (br 98 (k 7 12 0x51c9f84a92d43c438278971266b8b08732567789785709f25e1a4d318e5386b87714e31c256b49252fa4e44956110724aa8a1a0639635a4a596127a9693b24e9096a1ae43ca38b49610b25a9212c613e25cc710d2ca13663ade4ccb7) (br 101 (k 7 14 0x4b4c697d16b28649c2196710ab29250b989314c92a627042a6b197b21e24c5ec4995330c5b8878530c321624c5b9ae118928b529c4f90209e2dc29cc715b1661896515e074caaba0f615e31c52ca88a5a4a208c358452ca98e72864cc93a7258c4f8b18a71ee48c969272a6535074342cc5388795e23c31c3d2a21e495) (br 99 (k 7 14 0x14f0fe5ec908a1a164347b87b90712e2e84b8270fa29e54c530fe27621cf72165b89388116e4848594627649c4f8d72bc2465941f4831465b8b50830fe4e45783f87d12e5b8a32745cc4b8a31ea2dd0b4ac51c3c92d10e2d4859a60c62c6544928951ae51c4b4a39ea4784a8478763d425c57a5a2048587d28ca7) (k 8 16 0x14b1661c43d97f2562dc9381292d332254289250530f661c778952cd0f0e625e254a380490723c5b8958951272cacd8f50ef2729694e42c52ca390f14b21e14c928e22549328c20c3d84b8592dc4385ba160ee26c932d44f49396121a4ac878968f52565389f2bc51c8789512e2724bc544aea8e4ac4acef29c8589c89ca7652cb98a88b220e30cb794b204399212d425c4e44bb362c252c99a5a21c5bc8789742c539662c642ca78b09472c653c858d215442cc31632ce5348394f0a251d2d2dc23caf34c3e8ad84330651c0d84b87324c25ca713e14642c3d96a2a630c10c3188307b0560f43e92d24e8796a24a59429d2d28cae8af2dcd7))))) (k 8 16 0x12708620c49d0722e2bc45ca788b8e22b41cc6b95e13e2da27ce714e286a4a4e4ecc70a31ae5cc9794f29249c28c9593f24e4ec2dc93a5e2bc9d11720e4ec9330c274498a7a5a5242746195e1ee9d9a613a31c578d715d126ce86389f15e3e9950c739c9686b92d0d30a730c64d955e431c968e742d630b749c9da6a21449c448d31530fa4b434ca995a28c5398e12b31c6993912e15a27c9308512e4e4a730c3dc3987b15e66c978e708f14e1cc579862cc4b8f345cf508b89f49c638cc89f1a627ab1ae64ec28c638a4a4e34c34c9389b434214498b713630c4b8d345c28c6392712718e26d0d0871364e46189745c6985a18e4ac415b4c5))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 58)) :=
(br 64
(br 122
(br 84 (br 101 (k 8 20 0x27e2b44f89997b59c5b8b189f0be194278730e54cca48d718114f584a4a4ebe85ed4f0e54fd3d0f731e9289f8e52c62dc49d7b51427c228ad4b42244e8448a71ce14e22c9fa6654c2250b10b28a54cc716e6b88593b1462465b86510a4f8a59712625843589313129c29c3f8972dce5424799470d716631c568a496124228a525891a451c798a294757c478f618e35c9692742c4fc638a72de1cc4992709311222c6b8a716e134a289d39453c378a78c70de5ecb7ae2514ad5951708b13a27649c8594516e6b8b88a303d2e25b93e51c0f639c348455149689f2b507) (k 8 20 0x53c4184189d25e64c4f85314922e79a4e29e41cb183f0fe4544f946153296624bea6239ca195b0d710ca394516d1e251c9d9ad2424c422453b1a085370f12622a65b4712425152b0a31ce28e35c4f9310fa4ea4e0891464f8b282b08628ca713b2624f44c53f28e484a2a560d25942245387f0e628cb193e2c24f4b68a70d26ba4e8489b92b27a52429c2d83597114c3f83887f1cc5193e312514a49711454ac7b13d08927a275951151155341c22423d6325614e568b694933e53cb794516e58c29c61cd7584788524f729e4543987f13ac48d20e653c4d8a786328617c4d91e3d826c478a1112568430f74ac3f9ce8b84554330618c398a30f62dc5389b18f14629c4491e0b617c4d92717326e398a327c1cc8a86301e10cb1909117514939ae2ca28cc08732a645428d4508716327e07b5e95a16638b3)) (br 121 (k 0 0 0x0) (br 132 (k 8 14 0x13e2fa1648508510e8387309d0c634c418f70f717418c1f8d308301e478a329cc708314e0be29c9f07f12e49cc713a24e1f4b783d35cb71071ce1ec5b89314e2161ccc708516a2dc859a625e24cb190b14e1bc479466184bc2b93e12c4189718639c9396629a4f44cc6792e34634ca30e72544fca39072fa53c9596524aa883d8e73425649ea4219628c4acb28d713e49c4b96e352256a89c112a4949e96a4e8518938970c724e418590761445189d0fa1466b96e2ca4f4d097d242544b528489) (k 8 19 0x56cb78c70c715aa19371630fe66c4b8d32a2186a189350450cd4ac216a624b08639ae30c30c510d3186a18699269e8a18c31a62b52d056856873504a18e731c6189745c59824e569632dc9584ac339432c629cb512d2f658c538892b44b429c9f2569b856a4e638998a718e14e4e8971a620c5b99e0fe34e64c9897b32a106b196b2862ca29cd713b31254c3f92351c4cc25c9f4dccf0d70cf25c1fc4193e29cc71860f652c2a24bb6e0c43f8b318628c6989b96e49c9d0a712b28a5b4b88a706b0a623c4b4fca38538c32666b8b30d32dc31c9fa4e56a2a0971064acb18a115a6184590b08329c2dc6190b2844d86193f10650c5a87329e27e13c479125698e16e1ecc98c712a1fc3994312e48c4985b93a2cccf45cf1))))
(br 132
(br 96 (br 162 (k 6 11 0x1ce14d34a0d4973dc4f49d0e72b64acb30970fa2cc5f4109532e27384a9a313e4f44f4b332d312b22a44f42e97d2ca26c3e8b712b33a504329a924a2dcb293d08489) (br 74 (k 6 13 0x16d0e24c426c5b8731ce5b58d12d0a2b886b89b3dc6a45b94d2244987b87a14f2664fca5a1e092418e72762da6d52d0c30e64984993b1ce4496a1963dcae93b1ce4ac24c35ca313e2dc4d9125c585) (k 8 20 0x998b728e39c1a49090d27a4481cccb21e30c5992b1fc1c52d0970972664fca5a1e11631c958b316e20c9096925e4c49ea760e61a4a3a5a13d35ce72745344e82f10630c398d704488b0fa25cd72163dce728c4f49690b0572cc3f8d727c30ca385f0c341c1fcf70e639c4f92614627c0a43b8451664ac1c8830e20245853d27421e34c7711619c9589f1663f85b81493e3581a46192b25c3f8e713e4986042292b16e0e49d12628c0b43e83d21e4ac49ac2146664b1883126ac93d2242a44cc9d88f2c62cc5199639c1663f89e9a923c3589f1464b473a1619643c2f8658832c25a8a315319643c434548ba4ac7d13b1a44d91232aca06b276548b30e709e2a43590b06924c350aa2e61121ac3dc479269d8989651ae2cce71b42cc5197d13e13b25ca198109f0e24ed4b594b50cc8ccb522a44eca1b025856519913a6342ab2a9e88589306516a1e85a90f09f0ca109121b14ccb18651475c56156525))) (br 84 (k 8 15 0x6b8970961cc728a30858450e21cc9714624a3e9121ac1fc7392624249c8586b90b3948394e12e16c9887109712641c54c4b9ae6586b94e27a53c929472761aeb0921224cf0cb10b1061f43585399629e21c9689733c56416851224b520226649c4788309d08b29e25c4114e3e89792713a29649c23d0f32cd72567288794f27a21c4790713e394958a1214b70a72020fe2d4730f712626c4393116e28a16c3987d4045a87f33c959661ae1ec4390b0b632c2dc658fe0f632ca713b33c4f43993b14239c891a128e53c9588092b5041f531276a2887822a765141a84487f27e4c4274b28a70d4a1494c7) (br 90 (br 68 (k 8 18 0x958878c725e35c7d0730f42282c86b9c15f48794d2841ae9586b85398e4ac69a86093142a1a9ac09a107b1460e620c958a313a388538fa21e41c41899899b4a508d190712b27ed98424ec498d20fa3064b8a314e0b7144a388328449a9a19e24c188691ae1457d58433c3f8d71ce4bd0d1812c25fca392b1612561f5652fa9284193b1ca544d18b72fa1831ce4cc34afab094d10f494868658870d21ce4fc3496f21a6b88329c35c8790b24e2dc398d328c1a4438f719e34c5394724d5914b24e43c4992b14e1cc328a313a10633c3989d1261a65188a29624ca392753449ca199b27e54c4993b09d9ca51ce75842dc53cb792732a2a92f13a2de20c9584999b10e8789d13f585652853d07b2a64ec1cca98be92e28c538e71430f60b4a89613524fc9785b85527e9e97d284d70d729a1a4be89d8a731c978d339427e52cb0afa4f52b48453424d9b14321a114caaa239c95) (k 7 17 0x5bc54c7f14e21e1e83f85f1ae20c53818ca749c18c418a725c4c49f93d1ccc705327a3dca996727e41c1ccb78ae16e03b27a14c4f0f63f93a29c15c8304b8f657c5b85508b0b23482f87f0aa106349ee18e35c5ba168799621464ca18a316e31c358a720e0fe29c51cb1a963483b8c71ccd310f2e62544286b8e70a30e625c639ab2760921a56525a8789584b96e9793a618a58870e60ee1e46987b30c4347b85332c93)) (k 8 17 0x9710a2cc4386590f35c4a85984a92d1962cc49a1e13e2541fc4f9451cca330c32c9190b25612a394a7146638518cb0952ca5b84522412e1b43e83d2dc598d31a92629e87905719635c42c25cb731c398ba14e0ac3989d07a29649c4b89d0c312e31c6584120e5383f82b13a5187313d1864042989f1a659a9a16e28c5d254b286387d0ba1fc5b8399a12740a21f4b71862cc5549453c4387708217c4b8ef14e32c4e8a782114e41c6596e26c0964e86b21612e12c51a1e27cc3214a1))))
(br 107
(br 128
(k 8 18 0x22e216538771ca2545192103392631c4d97d0c713624c5bd6d1990832de58c4dada22aca10e0fc38aa651426d2f15d29e52ca28b78f326c14ca78aea1e52ca296f32c5242087d28a5cc6598e8b86586390f142664a0a8a858418a10ca26c6d4ca85d1f4638c394b5752116329651439c7f18e42c9084d93a2848694e254c50c712f19612a5090d0ca59490946618a793b1ce28c2a8d685512a28a5244aa1645c908c23c4394a28859965244bc3950b4cc519212a4254b28a9284079524c7a1e19c7395d314b7)
(br 120 (k 8 17 0x7f0ae20c4b8b71950524c47b0591963b8b787d0e2508358c32622843887d1a45243b8291422920ee228711a56507d2924c52506914232c9502a93d08a0f4691911f43042a8a1152a28518a90a31529d8ca2fe4ec6592a4482b44a996194304958310fe25c4e86530c5085524c4cc9795327620c20cac9890f658ca991621c18c458a91065b89b126678b89651862625b85a8b70d2448cf07d0aa254a38450cf18e30c53ae613a3042e9312c6958c18c71864ac4d8b719e9d887927266274678c70960c4ce8ce8952dc618eea484490f15226c568609492be3bca194713e25c9f98629c679268a8638b714e1125a89524a13a26c7707b25e27429cc3284274458cf24d17) (br 80 (k 8 17 0xfe4c49d84e96e10f4c4b68a71125a8498a70fe18e839332763324ac26d632768782e96321e1e60820744f8c71746907e1c58110b07e25c5383510f25e2e8b193f32a50cc294927a1b44e90f0b5450c703906e349452ba18e26c1c92f43d6d04f13e31c8784d0da2743cc29c6390f1743689d10429c978ef21e0ba29ccb13f0b43c89d51449c1690f0da5144bada1098a0862dcda893981112be85d05d29e3483b83f93a3dc4485a0e622c2e89f1ee57c7d25e15a2245b8a725e1fd171831172865756324e112c089e94930a32a4f49d1a41ee6143d2e23ea0e1161868b8b712e29c3982686d0ba0b70496a54d0ba2ab0211657c2e8458b70b4978c707714e2dc2e82d2ba18e54a2eb698a90895) (br 84 (br 73 (k 7 14 0x510e24dc908e70ca29c8589f06711e4ec878710710ce0544b93a11460c9d8ba2242b48a89d5144c426cad2824544ea4a2c24c49588f0712c22245d394c106913b292504a295915928a19ce7454564a78331ce1363fa2e03314e4592f14128a29d0b22a4ed4b14128a1047390b29e998658670664bc8594543c29c3bc9988209a1ac448b61e456458495a2a5b48392e30653d0f0840ca1348b93f56438869394c5) (br 115 (k 7 15 0x84169952245689d2622424dcb185b12718c1f44494624e4192b2dc25c3197f2c620c5389b31457c22c5ba9e18a2dc64cb560457d450c14c42249988f2862743f89706513a1fcb714e26d4b07f19629e20cb712e26d2742c26d1711722a2866aca393e26c2246594642d07) (k 8 16 0x878c15b4639312b2494be8c094124a4ccbe91503135a5056d2b26285388302241c25c539591f4b509d2fa174b194f05d34a2751708b106878314418a75b463862ab28a83e9612fa58c2ea4a1081f4a793d20e20cb51821e8450e51330e6b18c7137564de8ae8b529e9894508313e31c538630e625d270692825f425c51a4a28a9387b983146a3a0e14f2b650c34aa295952c8b0b714e17d272168b89998310628c20c28d590fa5b499b0223ca28c10630ce33c308f70fe2746389711e0ca1cc418f712e2dc4e88f6246909985d23c628c713a25c39a1687996196274458c519e54cc18a30c549c33c4e8c718a1ca5144e8c518e1ac5b8cf16c116304892da3144e8cf0cf13a23c4b8d265a1e4844c49590724e2b4638891462e2b2841d252864dca49315044cc79867aca0422b5411bd29658cac88388318a109415242dc638ad4c4694553b))) (br 91 (k 7 11 0x14512a0aa4e946266ce91505b0be30c7f1212a621e618b783b27c3bc4e90f0aa4d88f1a4454378b28691dc4d89509513a1f42f89f1150fa2d42a8671a48909513627cc54ec28c4492113a13a28cb7a7616322c29a6e1462969b95b09f5843fa4e4ac2743e89511e20d0b13b41ce7) (br 86 (k 6 13 0x1250ce484878c311526c738cb07124a584a787324c39c4549333a21639c9091722a22a3949358427c0c91516a2548956422a1c49d1262556d0f7112a281a86512a2d432d0f2766543dc69ce72e612639d9545531) (k 8 17 0x4494f3061fc4cc13c87a9e1fc7710b2664348789f90610652ca994303c435471e6658979332a605505a4bc1e8611a4a39063cc21e4cc6918d3b12726617c9793f20e7388a9071962544547f21e42c4187730c43c3f8c726224e4fc178cb21e4b9160f64acd396b25e154838b785f0ee0ec7b87f2860a46909d06b20e314690ee9d83f87b2c65fc4e89397f0f652c4b86512a8594320e7393e0ae22a4e8288b51fc2d49287f6cc6184547d3665648919d09a53c791150631848789f12e1f425c14c5d08a1f4ac9120ce1849d18611e43c22855072454b28570fa0aa1f49d10f0ce2824547d2b2448ee9d82a87714d20e4a84790f34261c8913129a43c838b691521e2e8532c21b47924c27c3f9252420e61543ea1a05a23c329650fa3dc44a1e658c988b24a14c9089326e49c4e93b07d13b5644189d2245643e88929e5149293b2860fe22c9d89d24210ca794358d0739ca3)))))))
(br 97 (br 128 (k 7 19 0x27c5b9652ce21c978e722e1cc4b48590f31c4f43989729650425c538c74c43e83e89d94725e31c8b8931ce58d952624a96d14f0864b46394928e29a4b4638c259c31d4b12d0b632c3e8b308a534970e625624c9694b25e858a71ce14e2b45b8a78ad32d175149d14b1e234c8b87318e28c1c93d1d21e425c4e82dc4ba1e4bc8b92d292a684b89d5f4952ca5089d94f2b216328a1fc6589f16125c9596e09e72a1e34cc5) (br 116 (k 6 12 0x2164848b90707a12c418e512613e34c8a89f94621c908e521614e3bca59171ca4995a1a62543587310a4ac4b8699262b4519420f225c8a90b13e254419071662dcc5) (k 8 19 0x1f53b15a0ce27c398710fe25c6900927a1a45b48389e1fccb14715a1ac3f9ce4c45243e865a624a89589f04b22e20d490724c49e92351459525034a923bcb08569ce1ce4ac7f4541f45a83e89728a43c518ad09a2c21fc4e85a88a34a5a05327c5686b09741c4791732d0b06708e23c3894d0b30e21f4970878d31962543e8772d456a0e13a1f4838772563943882790723ca2a2e1ca2b439456a96739261964b44d84d8d61b43e83e9261172964996a2141662992b0831262cc9291510a26c9712522a20cef22e24e2cc8b91529e26cb727421432c9693a0e6274428b50ef0ee4bc6990b22e1c9265680d88ba5a24c988cb14726258c9792522e4e94e788c506908524a5b8ef05524a2d51724616e2145686f09d10a35a165144988b8a329c4fc699270ad2564fc738970ad4bc9d12613e2b45a90a12f13a4ec6992e49cc5484a1))) (br 77 (br 147 (k 8 14 0x22a4845249d8e714e4fc9d1e21fc51c8785686b28a51c4e90f21448ca389d21e8a9520fe508a38f313b25a2149794543c50cb188b29e25c348b0a1643c9d9ca2665247388312e106538b33a420c7990f16e5098a163454a38f31ca43c8688a8e518a1e64e8ee21e2742589f1e613a3dc2589f1e61083d14309e22c328f308a45451c97899a1e2661e49f1e65b8d2a48548971663cc5b4b28b08e91bd0f21a41c3148793d2925143944b87f21e20c6942c4a8258ad0f308a2b4691061349d4b4c1) (br 152 (k 7 16 0x13a2dc608c58c72862dcf703d1e251d3703d15a4acae8e512a4bd0f24613a8690112f13e5649287d1ad24a4e8e504f9531828a8a3246394929d219e2cc928ad3c4808ee2b21163589d05d13a514a926e34c678c712a24a4545f4a290d0b316e31c7793713a6b5153047752423c9b90b1d208a9ee4dd0f2a48683f96629c9301508a1f4568e920273842d2515a34ca1) (k 8 20 0xaa1f44f8568d31a44e8a586913e6284b85518a448599261821945843b8cf2b451885126314599d21265143288919e12e628678c5256639520a6574428ad1662dca10c113a24c2cccf3c42b46385b8ad3a47b88909f18e2748793715a15a1ac749471662dc4f8ee1ee4998210a51424c449822cca904f8e916e305470b343cc50e915a274e74542b4a392b3524fc8799522a50ca283487d1dc2b49d0550fa4484f8730ee10c930a924a2144a8b714222443cb192b1422a45b93a27e3a48a88926e2544e94e638a19231d2678609a90e65c425897315070b30e62844f8a90731662dccf15a34c478a30971e2274568b7146394698f7485010f712e2ca4947289d1f4968771460f2598930d30e648434c9d1ee22451a022850d))) (k 7 13 0x20c06b21e27c852745a88a8e716a4495213b2ca5148a9124b4f1079242604454891631065047296e748918e51fc58c4190f1e621e638b30f329c0bc538411124ec4b9ca2da514a390f1e66a42c9422dc31c4b8b33a4c50f313e106788599173a4cb))))))
(br 96
(br 97
(k 8 17 0x3b88a84926c3d86112632c578b192725a41cca8670ee4ec5b8928c729e4ac3287725cd68af16510643c931f44ecbd8c721a1c4908630ca1145ec869ad06248419c9090d0bc53c1392f04b99324e87a5a3d82786b0ca134868c704f2561586710f18e19d2d1fc9b12627c524b286718e2928a94524a1941ac7f12e22a4b42a82a84a4f42592501235c4f90123c5240994b12e58c42ca3a4e19419c938c61b408c8a86d12e4ac8086731c25c5cc4f18e2ca1952d1ec04cbd92d12e404b18c723c9b2dc9d11713e31c73865a1649c57842c4f9a62bc3892116a4991509311e494399270da5c49094522a4e95a21e0761cc8b8771a639c9306b8561343586307631c1ec9597d4845687321a24c9d07901510636863afa25ca4a8a1de27c41c6b87899527435a1e13a4ba4a2bca1)
(br 91
(br 87 (k 7 13 0x6d0aa19c3f8f71ca284808208491ee284a910148c25c509631ee1fc809231ca2a44317f28a10c338434d721243d2725609e3c4b792b2421f55310d25645d2309b2665c43c87d11e43c729ee2a4808a60aa21a484b189e1b410c2b92122c3f879152284f3) (br 107 (k 8 15 0x292104a78a5a16504b286508b1b4454a087f24a43c3392f1dc5047886b0c22de23c9985114d530ef0fe45c3588924249c8a9e612f14925e358611f45bc249810430ee1b5331e64e90114b24e5bc8a90120e16a8786d04f0c6159594be96a155492249b0f322a30a43473949224808790831ce3f93e21e3bca787994f1240fe1247d20c4049d94f2fa1ca524929151f43691e0da23c9f08f2e61ac2394f13e4e9520c64ccb890124a24e494548b543ca1) (k 8 20 0x314878e50310da394194c515d24a614b887945483ac62c6154c086d21a4ac808e522a314a988a95352c639234dc25cb182d0da4bcc495325651c9182d50d246454f32024e88a8f3202395210672461b4508b50f216a16a1e49f58c9787d14f22e19c9794522aa389d06d14225c624b286d58d0f1650da13a51d172420fa595153cc27ca78f70c229e3dc7d27a72a4e2fa1e41e64949d11e20cae86d1ca1e53b20213e27420d2528a154809429885094b2ba224308970622fe58c958e70fe0fe15dad0570fe2750d0f7302224612e22ba2241e8611544b8354949684589d0fa106a092b25a106274969010f616c43ca59271063f9426287b87d0d61fc4497925a2741fc3e89d11229695a420c4b50352a509)))
(br 79 (br 87 (k 7 18 0x3d86f0f2404568570ee284868b511608e54c9293b1421dc3d89d83b21e514638f12862b45b02f8a12122e8ad13c3386d03597b1e231c4f0da19c224278f64d87305b1e231c2b8a116a2a48b14c174938ad1272a648c959de11515c78a1e404454b194f4342d4548d721a124808771423f9e60e529e25cb4a1a1148486d1e22a422a3987b2ca114ad0732d493) (br 132 (k 8 16 0x6b8f720222c43c938f72fa22c7f13a0ca1ec6390f0fe0da31c2690618e1ae31c7f0f66581e86510616c3393318e4053b07b0fe1cc933149886392d0052ca328450e725e31d012824c5450f72ba5e49790f12e13a1943144eac24c44ba760f61fc4188f26265a4a14749ca58ef0e629622c8382798f0f61c43fa4e1de39a1a2fa1343587f02d1cc3d8932a45bc498570524045e4b090d0e6be8491650e226aba0ae24c3f8a904d2862a4c5494434638250fe0141e94127a5744f52515d5144b8aa484a100509a1fc4989d10732a5f49d92d13a86965062114b5) (br 107 (k 8 21 0x4cc93847a9239c3dc5685d284628a79270d64dc639430ae2d44e84e8f62b47b85091e2245305a9af1fcb18c50d6224831250ba274274b798a49823c498a60ca22c9b09d24a61426d494ec8592b1951491744e92b7141084e8e72761c43b8531065a83c87313a484ad1128a89694916a16a5088b0f223c2845044ba564b49794f2163dcacae618e42c7baa615327650cd59472164587724e298891250da1948a86b06d2a44490611e2845688a9213dc9341c2665b4639422244e9214046543b8f72760ee14c9d2fa1c50d) (k 7 18 0x11521622a3cc7b8ba2161ec4591531442c8a88a94517531072a1696862a7620e43c788c524c604cc95d29249c8393b10718e0bc418839632ba434a390f1e620c3ba4e1ec3f98a21624c8798126e4ec838c5494a11a53164b4918f726253c9d89890f0e64988695d2421cc7b87f32a1e2b292d0712429d82de24d7d07a86a625096a1ca2d43392710b20e43c3d8d621e21e83834d0f4c4932b44dc1e95d09e43c8392110b20e43c3f85549c89)))) (br 73 (k 8 15 0x868a115215c9711e18a8081548f0e64844b9a615a404838d30672661bc6993a1cc2845485aa121cca28fe276454a283f9452843e88791510f4c4ad2023948f22e4d8238f10e63943786b0be20c4787b8e512f11e0e88393f03a4bd9324a4ec2743588f43c9b0211ca4942f88325c3943949296912522a25c9da663788aa1e0e643c8f2b41b4b289715a1cc1cc5507307f27e15c8793662921284d710d08a3c4848de9212de1546d14524a3c443c8081d23c358711ca548199432f64b4928a181d25a15492a8a12e8792101d07a15444921454ad08f0973941b4a29251e24549b1f443c9d86721221a3cc4b8f121e22c7d07d1e61cc7911721e114ad2d4af) (k 8 20 0x3cc3390f18e1ee1fc999431e64bc45c189271e653c3e83fa1e4bcd70650ee1f463a6228e42c8782f90f0e663a5a4d8398631e603e32c3b88a484484728f31063e92e22e35c6588b12e09d24e3cc8b86b8f71dc3f9360971e64ac8493a3dd2107f12725c458cb434b50e71de6294228e3cc43ce518e216394a28b7a2a31d310c71ca968a118a25610626c650a11de4aca3a4a315092a443c478a105a9212745093122a3dc9b20220c4495a21a35c9590130619c9290f2420ce29e2190f0fa1742f0de194514a79492867b87b8554cc4542b57d0a617c9282b427ade16ca185313729e50cf70bc3953321e4782b57d27a3c4b292528445449c7b8410e212c3386d1bc908b50e52de35c3949590f2664bca99432d42a85d0450be6391232c4587287921e35c3691e0761b4a11fc4b81f92322a0ba154329122024b85487d0c70aa448448ad0ee15a9191e2843302a91239caf84553323c531acaf)))))
(br 116
(br 98 (k 4 6 0x24e30c51c6190129c388b5) (br 97 (k 7 15 0x22e1049092d1652764c4d315e0a72da564ca9ce394b289aa428088a92127627634caf2964988b8950ee27c5b92742c29c809492765943bc8b8e620e53c9724e29e1b43e89532a604b6965095202484b294e514c713b24e594a29252bca10fe1a62dc18e4f8cb12e12e32c4289b42c388fe2bc284699152624ec8590724cb5) (k 8 16 0x242454a292f21e4c407a4c50f12e4bc8b95a2722548b92128421c8789f12624224d3b14e5649896a2c212a27c1ac73142808c49492e2584a98a12624e84e93915a8a873895a9e285210b711e1ec0bc3f88528623c9d45cc71370a112e1ac3f8b743c8b89f32c2549f9452c60f298849a2e4549085693928a26e51425c99a625850f29e32a59517274cf12322a22a274a192321c9089f14e28a27ca99152762dcaf0af21e29c739234c44c4a389f14221c5384989f09f07151cc3967454508a724245cb520e6986991502f2c64849d90f28a454af10b22a1e5311310c2084b28a28af15a1c50f274cf26c0fe1cc5693e2845b90f09d0fe39420c7299b13e1cd0f0e74548707321e2dc4f8a722a5788587f22a2547389714e27c43c5089f0a64ccaf32d27)))
(br 120
(br 97 (k 7 13 0x27c9291510a0c20b56d32a13e1f43392b2bc4acb192709735c8583593e5385b90b296494b6a6221e4e4a593b0fa4c4caa0222e1f4958852424047108f1a6494b28f50f224e34c3c8da31c34c3e89e98e5388b925202484b287d2bca104b87d1470fa4ac4b2420e625cd70b24e8930851061fc35c8790b13e4e8e2454b5) (br 105 (k 5 11 0x8589324a4044d89093b22a4c49788b99e4ac58cf521626c9d) (br 99 (k 7 14 0x13e398632861ae2bc8b90b242808831230c61cc3d8cb11e27c418b71fc20ca392713e5388789f13b2624549b28e678678d706719e5485787b16e448a783895e1ea124458af21c2bc5496e0e22bccf45c21c4a89719e27c54a1e12b4dc448cf22e43c48d2742cb50b50fa0af2dc6b92b45c2a49b92711216e8787f0f50fa1fc2ea568581aa0229ca1) (br 103 (k 7 19 0xcb08e19c4296710e35c35cb98a62ce21cf312625e4a826c970ce21c91985053136654a98a498710e9da1e50c9ba2a10a9094f1430de58ca294f2468b8999150951ae43c7995e5b89d92526221e2861dcd71494c51529e28658c2994f12e8b8594a99ae494988168a94549194f22e5b90b2747a85b89530a25c388a90a930a5251522e2ba54c7983b937454a792324245c3cc891265790b16921652cb291716527e42c893d4b5) (k 8 16 0x8090f0535243c8f525a45c49c4e9152624cc8082753b43ca907f13a454a992f2664ec52cc495d2b60949e89517d2ca2558143c2628a93321e5496a2023122a454c9d43ca10432822241fd271154ecad9532bc2924dc7b2625cc438798d700a1e49896e1ea4fcb995214e28e3d8a90af24a5249b8a92dcb516526a13a4496724e454a284f9274ec9f89b9270fe3984e85489d624578950b192726e3994b1063d9ae8784194b26627c9094510a29ca393f10e48d0121665893)))))
(br 68
(k 8 19 0xd489314e2dc2b4838a726e14e35ccb1ce938ad94f18e2dcaf1a64ec31c8b8b70c70f62dc2dc4b8872bc86a9e0d72662783925e29c4385b90d1ed270f34ec4996a0a74f45a85bafa18e25c79a2e7a84b97321e0e243c9099e28a6385786329c484b090d28a494b709093d13a5043e8d73d432d251450b713a21cf50f625ca70cb2bca112613f2b25ccb0afa13624cb192b12e9e84e8e510e33c4b8439391a62864b8cf114712ca25653c699950252f2b78511261ecbe92134258443c63a1a5096a25427420c43418c868596149d07a5089287b1612fa8693d2d44a8930e262a121ae4e47290913b21c4b88528a27ca08699230d72124d4a286b0aa2790f10a6384f8af10e34ca709b1ee43c698af13b25c3e93d2921545048789b514848798d328a25c6390932a4a8852dc05e5b93319624c5143d99e21e1ca24d390d3515172462762dc428cf484ad06d04a4f431c57a9215e2b54528501)
(br 84
(br 98 (br 147 (k 7 13 0x212214328799ae28e31c9d12a29258cbc86b28e3cc6b9360ce22c51c871de1cc658c71ae208248a726650c298cb0fe20c798878f313a4382c88328e3cc658a713a3d9421de10619439b7a2829f92307f41c4cca190b22a41cd70cb18e3d842c8393d284b0807c9f21e20cc721c71) (k 8 16 0x10e284928a71ce52c998c72464543bc0fe22c9f13619450a8e21e14ca394324620c4989b21c27c3f92d10e32c32ca11360ca1ccb88c9a822842744d90e9fa0e0fe2848083f907194a707f14220c604a794707327a53c418531c44ac1c9414ec19d2d21c6786590b2563d98e848498652b20dc248a19671265743388742c9d8a089b45484832841c1ad0927c438e2092508439094044548b8671ab25a4ac928cf10e45c7109d2565b4b884922e509011fd3f0ef28e4bc0ce32c9325a29c4d99e20251c3f83f1962843e93e11650c358a719e0fcae8cb0ce85839c399950fa24c4eac24eca0a2a998388a10730ce2855d0d61424d86586712a58c04a1cc359261f44a8e22742899e21d0f05330650ca394927612a3883883f286338398cb1064f8a731cd7)) (br 103 (k 8 16 0x19320e45c8787913e14e20e1cc9f1965a88f0b298521653c4547f4cc318275310ca4050f2dc4cc5687b1335143cc950ad12a114989250f6388850989261f4b189540450c92895093302404574b18ad28221496aca4e54f0932c6126538b19252b6a090f515170ad2e254c26e1f53b2f2a094928a1ae21e1f47989f14e3296126e0f643cad4c51514927654c5255932a2c26548527a53d212bc1ac1ac2192e48c4f89d1310ca4047d1010f62149c94e13a214b707d14e5a8478b527629cc74241ec4292522a12e43c8b83d99922e9299512a0ca8aae22f2584a486528a2868b90950451425c538f715a4dd1524628a84a6211624c1ed0f1e648c514614a28e684a0220253c8b9094844b48793b09f27621c850970f64a82584712e5251531c9b) (br 99 (br 91 (k 6 11 0x53c2752310613e48c9093b12a42cb54248a883890a2e21219c9589f27441c9892b0ce275152167a88a92b0951ee919012c6214af) (k 8 18 0x13522a1642f85d272262808af10157c454878af2120b216c4250150c531092023dc8a8af0a116ab18e60b52141b82b08625c631090e21f45a96b20c1cc4190f13f1ea5b4b283d2823385b43f29e4245d10f27e3dc8a86307a50c418d610928a504952ca28a22a02308b287d1425eca789b12b1422bc84850a1e10b16c579010f514242c42493b3e3588490b4c4a3a862983589728e10a49c988a158c6306f2622bd232741442d8809421429186310a1cc7f14f0951bf4b4b28cb20e42c95a120de21641c9b85f27264c20d5f23c4ac8487f0b220d4f3d453ca385f0fe20d2714528220214c3990a10a9089ca2a424af0159931aca992715e2624ea1e3d8568530f522a0d42e8e61361421741c48f0f25cc7324e8581aa0210a1743d8368b510a418fe0f50e22142bc4921e2993a19616c404848808ad0b48329c9f)) (br 101 (k 8 20 0xe720254cb28b51ca25492a6641c8588310b14e20c8a8952be17d2711505e5ccb293313323c4a8a113a8781f44b8430a64e88a965282404219231fca995e0fe2844a8af14e25c4cc9191e8481ac9d2fa2d45685388b88352c7b94914b24e25ce72a6908379272124dc859234c4f50ad1ee4dc9c8394aca4e3dd172020fe60c198531ee4dc9986b43c43c7285329e2544787b90114f0fe49d0f2bc838b54243cc4183fabe23cf51ec404859071ca0a223d090f30ca20cf50d72b41f43f88b09a4040fa4c41786b274532bc9f04d13a39c5389f0e527e19cbe92522a504c58a135c43c3296a23c93) (k 7 13 0x909372624ec51c9689f1de4ec830a62c25fc7790121242c48430a9e2e63945a89f2560ca17d470e52122845a86553c7f4cc1f43794f13e2545084f91512a328a793115a116454f32752702493927a5240ba9a8e529247895095185010808b54b4438fe28425a524532ca4c45093a87814c4f93a10c504a78431fc43d5313322a49c4e8953ccaf)))))
(br 144 (k 8 18 0x21a13e4acb19860f62dc969071ee6b84d92d1269d8a196136a4cc9f92d12d27449a1216e0ee1343d9612d24e83d9ee29c15e5b84b95d12c29c594ac1ec438c320c4983d90d3cc20c8486b0c73dc4e85b87f0b24344189f08334c7b10721a164cb1e616b2a16e15e50ccb2921962dc539ae34c49c1ecb18af274c305325626c61a7624c0ec8696d0cb014499614257d0d312e0c21ac9389710629c9c98e1a64ac730f627632c9317452c6389f1172b45b845c779a620e4e44b869923404c730c4e47b87b1a61fc6b83f995404af07b20227c5b87b90114e32caf1010f652c698a721648c9f8e730d6315b27a2b4798a71ee2ba5fcb49612b6858584458f727ac0a0e9386986b9860d53b4d452c9c8d70b716a1f425c3e8872745398e0f621c3989c8b72564b85a89745c8489c89724c31ca730cf5) (br 128 (k 7 15 0xa708f12629cd31ae1962dc3b92b13642c8499506b2b43685d02b10f11e4b87f15e1b44b46989710e1ce30caf0da3c8a70ad14e2742b4614f42ea6a2a82b89d12e5f4ca89e87913a848d70c712e5387302b8c71cc30c9714e5792a21a1644189514e2722543d89313621ca593a4ec398c311634cc5) (k 8 17 0x1fc2c8d30fa4347b89749430a6989d1860fe4c4969851646b9ea28e49c3c88705613c1bc418fe1954341fc878b24e98a20e4bca387913a35c16e6990d24e6188b13310e22c3d88387934cae98a20e5147a8d311e30c6598e538af14f09996e4e46587d366b092d0b75a44cc8798529621e24c9db027243cb2a24e1cc6fc73a721266b49c8aabe83145396e1cc6184b8f612e1ec538e724c30c4993a1962dc458930f616e1cc658c31261ec4d0d716e4e49d0f729e2561dca38552e625a5957924ad685a16343c7393328eca8b29255f59917d09729649d6909a2750d1531691ea1ccc0afa32a8685d4c4592d40ac398cb0c514e1b4498b21162bc3987b8a703a1ecc48249672a6bc8578c728624c29c77a5a15ea2b4215e435414e43d49898116a24c5917495)))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 76 closedC1_1 (br 58 closedC1_2 closedC1_3))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 115), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 109))
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 238 (Nat.lor rootC2.1 (Nat.shiftLeft 1 76), rootC2.2) :=
(br 96
(br 138 (k 7 12 0xea1fc1c86c966134ca8a10692245cc2893b26222c4f8a90651121fc6057f0fa112078ad94959c950650a20ea29cb313e0e60e6bf91b0410fae492a519e61e60de2dcf71269585148128e0fe1d44992a1ac14e1fc951061ac3394724aac9070ef13a1dea59590fe2b27996328cc3) (br 132 (k 8 16 0x28c25cb795e2e47b94b13d12a52ca716515e11451c4192a548c31232b24f43dcac93d27c4992f0f736652c5a9452b248d0107727a30a5145aa021b22745c93ea996611a4c4a69951851fc449470a295954cb893f404564670af1d64f84f9310821dcb686709f5144509e8e651c3d9270af24e1ccb8881594751010ba1d47b96a494c705396e2042bc5385787310244b2a1b229c4e8a90ea5356513127a9285195915e2dc1d4509715944f52527c27a928a951cef) (br 133 (k 7 15 0xca4ec1197f11e0fe5b96f24e0730da184919ca27cb30b716620c4e9262d46381fc8f893224cb8b729e27c29e0c4830f64c44089f2cc6390728c5cc3985324e4fc4492b1ac1a45b89317229c24c53a6606916e5a8b949c2545385b84b90624c409ca548a789e85352c53a2e4acd7) (br 131 (k 5 9 0x1ae2bc538971670af11f4f4998eb6044ba561d62bc5193d12e2e49f06712a20c6b89d0eb314a9) (br 128 (k 6 14 0x3c87516a48cc293d29225e9f89303f16624d4512a1452bcb18a727e24cd709318e48cc309328e48cac8ac98e4bc524958932cc6049394b2b22cc2da6392b1665b8518950a712b0e43f9d64992330d1f) (br 139 (k 8 16 0x1ee1263cc59a7a14e24c7b8974ac2cc4a93e27a3944a88916f0ea4ac9325e3dd4f0891232c63cc3c8f623c4a88b0f72cd270c715e2cc4f8730af46c9f8a924e13e1e42e89352c29c20c548538e640859ae6ac8578e54bceb11b25e52c3d8951261264acb1983106758a28890ea5945488b1d60f222c7b126578b508905e1e46c8a71025f49f35c364be9650fe23450c9f94527a1b45984f15ebc8b50a230215e728d724c1941f4b313a2d43a8292042d459d631424ad2330c1bc9b8619de26e408a28d715e524bc8958eb0e6598ba0e64aca58a712e2bc24a4196615e14c5a88316619c933dcb9) (k 7 14 0xa116f26252c1fc4492a25e1e444b424f4a394e27e52c9783e889082778a928c0fe4bc4e94622c4492b2dc4ac208b713f31e4bcd724e16e5b4939313bc639721ca5fc8f95f12b2dc6381fca90e65193f1ae1ae4cca98930ea20c9f889256979d61164f47b8971232624ac9e8b73bc24c6b95231caf06509e92a4bc104a3b3e204a709530225c3f8a70821263e9462d44bcb90eb28a58c2845b9d32f62bc5a92a2752b08317215e6c89d31cc3)))))))
(br 98
(br 92 (k 7 13 0x31d1b20e296174ac89d1d631c8d9070c72c63ac13c3589d16a18e18a2e18e8588587319483ae23884290d21646ca887f1271ae31c8d8a8907174394a891b1941949585a9e65143cd512148725e3a4810c713e0f44984face1ac758a8a5e3bca1) (br 116 (k 5 11 0x404365272362564044eca88712d48d8cf21c3e8a711516a51c8d8a716e6189d) (br 108 (k 6 12 0x4a89f18e25c3c9391ca2de4e43994b24e4d840927246618388c727622e4fc8691b0974f49789535c2cc868c707d5244989526ca913d2da0e625c83b221de5f4524c30fe4fc9d8972049994e09735ca1) (k 8 17 0x1946b93314e4bc438938972cc47c598b721a21cc30b310e4e85993f05b8532da2e94d4e4de88712a12e1fc34a9627425652c9712a5644589d0952b2538a147ceb0c190d3ac5b89d13e284b398e0f36649798109729649d4912720445c4b82910272842a1a10d3948fafa1d626c9786b8c721a3cada19e2dc524398511742c92f10232266428875102174249815b42d2d428e24c6b9d648c4bc4994b13f45c8593314746c35c4f8b322a42c3e9472469386b96727628e46c9388d93f20e4bc86b2231c4126c52c868b314e31ceb5041f425c63ace4f4a486b89311626c2785b0c723649c411d6c08a292d4bc10e9e92f21a1d6044a73943c810c3f93625c3e8c70d73ac47d2f1452da654795c48109587925c3e8a798529247c5392b0f21f48690251c35c4b84ba2e1fc998eb23e9787988b59c91a0254951))))
(br 108
(br 97 (k 8 17 0x2849892510a25c8a8928ce2e24949881e92a6b93911f2364f44d8a293d15928ac888f93b29ec093f20458c9f91f54452c9f91b0525254139419c3a91527e0e61f45093947c4d98e21235c4183f07f25e6b43c8e92fa24c9f85b28e8d8408d71e61e47492e25e5ec9f9413220a41c9491261ca8694648ca712512a3cc495310a23943cc4b83ea564083d8e92563948f96727a49d2313d2b245c2988ba96499660e225c869511454e49591b26222e424c293920e4ac9e93148c43472ab23ccaf) (k 8 13 0x4cc2049f24a22c5683990d26c48c9e8848f31948685990d25427e4349c88d564a28e94541cc2898112e4e55112322a6444546b99125435d4906d2924948a8a2a084f9252663a49b89e89522a8d9092461ee58c32915435312bc3942549e89e9593950907b2722049b2624ac2847289394126228491a120f612e2623da123488b12722a2624241527221258ca191b11b26250c84a46139365684099b2c62149c84a8851310542548d89e8f748c270852049b2a421227c9c9465149888b8a313646cf70b324e5048da7a2ce4f44591b13d1ee3947b0311ca27ca31bc3a427c3944fafa0fa2cc50a46a793d2562e8a291727a4345cca99234542b49c85154449456a62395592bcc7))
(br 107 (k 8 18 0x116102144a321654c4984d8af2b460c4096a0511024e9de49c1025a8af26249d0d1312124cc7a8848eb1264c47792b21a5381e48310224c53a16274a90af26626620d270b50ce5650b0f31373ac1f4b288349d0d4041c49787927a46c2e95910d4c44344589f24a3d49ea121264bd0108109f21a21c5326621651c2e9252367987b2d4cf14716e2d4568a993f15a2d4a3a364349384e8651ca254939de2925b49c92f1ca4b41dcdb94b2ce54d0922e2a645c9d1428098624a4ac8d8cf2b221c8584e92524c378a38c316e29c4dc6b0b752c4945b89327e29ca310e42cac85181d16a24a36a1a07b2b2518870e642c28c4e8272163886f27c10e52c5194721a729dea8846c872163ac30c30c8725e5a83e9ad212104c89810ba46ca290724a1ca4243089313e41c651652924fcc096a519022163bc92a62284b9) (br 103 (br 84 (k 7 15 0x4ec2e89887b95a4bcb32363cc25459c3c8951ee4e51520e46c24c7b87b93d4ec979455042de2b4638f71264cc8da2a5149ea621264bc7b9231950fa25c97a1a4c5012bc5a82e8c727a52c3dc978ad1663bca385d1944c422cad94515e2029c9312cca38ef2141027b8930b622c3d89c87111e1942c85d13e398692d509) (k 8 18 0x579250e2504a28f514e1de30c5388725e4189f28e0fe3bc8d86b1ee25c3dccc8810c24c4b495927a6383088112e07b2727b87927a564c288131d4509d13e2043f8973d4ad14b10e102c388f28e246564929651470ba59438aa29c82cc591025696a12648c1148d9070de1ed2514b28e2cc978f72d46042286116a3bc6513f2722744b9473d431c618931661ee328ef0d62b24343684128a16a18e2d451236104f710ab687b2960ba51c8391b4bc21ca754413ea384f95a3cc8d8978ef22e4b87b98e4080f44b93e20c978f309293f31cbe9450c256a625c88b89891b4544549893b22e4d87911724a27cb90ad25c5388b0c714f35a3893a16645c4f95e7486385d08f0ca2243590d12e438b394b27a45c4a89730c4f4a49171122624a95e12a564a39232124e4989ad32a59421ca58f72b22549d9312d4514328952bc4b95a29d01)) (br 97 (br 92 (k 7 16 0xe522e5cc9f88b8c71d25682b4429ca20cf510d2a23a428c97a8e20c568a88a787f0e64ac4348497f27e47d4b12f46c870d628ce50650824ac759171d2598729593bc9312f07f23e5cc4d8ef21a41ca30811ea4ac8b8b325c7494e2124bc8f90723648c434b38b724641c6391b0c728c6110d1461de4343918e166499231c49d) (k 8 17 0x9386127a4c41644f4e52625a8851d625c518868b32e26449c93106d1663bc2d477a8e254a11060c252c8d95a498b18f512a25c598af1062b47294e06512e3ad5108128e534a1a8216e1e4388812cc49cef21a16a2dc408711272b42b4409663bc86a9641c2b448c578ef1264346388243849ca988712651c598c75053d0810825193a16a5642845a8394b328e978952b27585b94727228e2d54b2b2638728a70ee2545a9461665652717b0932cca196712a26c3029e93a2b216e24c9195e568978a10e52e6759630fe255530870875641fc5684aab29189b27a49cc74241f484896884a723aa5e496b5a524124a4999272ac96a212564a692d254b2a1a16a2cc5389528a52c4b8c709d3421e4ac8b520431c5fc3f93d13a4e4b194149d2314f24d174048a8808930732024a8971592cc20495947098a2a2a247c389172d47f05a9652463c85aa5a45d0131c5389588da62504388a114e404af0ef28ce9)) (br 92 (k 8 16 0x1e84fd2b2de52c74a4a26242c8508509e15a215510ad106b89ca10a5a85444786919c5189b14210e26c478591b4268438a31364c48514710a1a44096a136568c215a2567288515e2d43189190b26219cbe90d28e46c42c988b53065b42326c48c4f8810b52da4ad0b1431ec3187321c45c4f92b16a4c42d51f15a748fe08328c748958ad1c49d12b0e642c9191f1062b49282790a04e5a89187289b0fe1b45d0de4389b85113a42c9188528c20c53cceb064ec9588589b1066bc7b92323e2b495aa227628ca59594945a87b20489) (br 116 (k 5 11 0x16a28c5983a88912b4c43f92723645c809361f428c5989d11531e5648084e91549ca9a2e46caf) (k 8 17 0x23e45ca289508b2d42d4b314627a10e255171424345a8a313f0b74353126c28c2097315949c4fd311230a18de56421a4e515172bc18c398952622cc2e86f15e2dc9189c8952962963982848113a564b347ceb0a12025144b82e8812d4578b30830c210227c808a11cc950b324a15a2cc2b5a1204394458b51362bcb7083136a3a7a28e48c9c93f09b09d1148693f4942041f83d99927e928ea0c24a85786f1cc5a9ee1125149287787d28e21c30927274a313d05e1dc42c2e95126c21c4b9123dc5144a8f716a1e40fe7b8791122547109b204ad5650914522a23c428eb03911e4a8c198f2b210c8594716a254262ac94527a9184a91b202a984089f59c9b02e8b21d61ec2788727c731852ca4243c8be95911e4a86f16e418514504338ba15a40936302594a29d613d2824a8a31ee848c22fa48c2044390a15e49d15274a9)))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 238 (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).1 (Nat.shiftLeft 1 58), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).2) :=
(br 116
(br 97 (k 8 19 0x45c568a31822d46290120e18e2ed6314720241d3b0c529a9386c8930ad2964b44b87f1b22ec468b522a6393b1392e245cef0d92824a86087f29616a5bcbb91529e6389a87929a3649692a2e245cef0c74ec49b2a348a592727e18eb099912127e52c9dae22c68a98d11b22e3bd651211171de309151b21b21dc77881595bd24a063ac62a8976542c66a49f99545429c5087796e25c49aca494c118a07248c4ac3b92e1fc4783f83126c25c3f89b27e47c479230728b8a31265a8fa1de45c418812425245d9470bb1de51c638b330458c5d8790d2164408c12b44044b8bb2362023bc599822145449c8491762846088a9391761695ab284f4a39390f22b44d9152dc91863a2e2cc4996a12e3645d8ef16e24c5398a29e46c638ef22a2846289b0d22b4955b428c498a70a32562ecb192727e5686088f16624cb50b52be234378a318248c304398cb2464a8a746c4d4a5a0253531) (k 7 16 0x3692329e57c519314d48a8b195f2d42548a9660d24c4a48450b24544089f12a274cb14912a5049097612f13e254b31122d4c514909513a2d51708d46c2da1b54f15a8a85688d13a254d90b306927c4046396e628a987310628c598ad0d918e629074ec5c4b68b52a21c44d45d9b227e2351b20242d3126c498c1))
(br 108
(br 123 (k 6 14 0x11713628c9190913b2124e91b09b24647c9290b2da27c9d8b89470c2849652b426c919092cc4088d93124a4ec5949293f13f24ca388d424c1) (br 151 (k 7 16 0x2ca41c4a8d72562cc8b91b1360da21243493aca4dc8d15e08229e49d6524a4c4ad1ca1272125991b107256578518af086afab288b8b32569289286727e5c495a8e509860ef5943bc8ba4a394c110723654441c4d8fa1a45449d90a30435c8d92713630457887284c5) (k 8 16 0x22a274469471022544f84f9652b4394a38d70ad24c4f8872ec35c728c70af27c83841126608424e509d13641c41c9d9028689330c204284a68839821ec26c6b93e2e2468fa15e504308d232e56cc890721a3950909d12a2b4838b315e2121ccc70fa2ec30431c4d95e35c9a91a23626c4245793f2da4ec4084093a58d0d0852723042a9ca4d4c328c4244f8771362fa2045989526a618d70b310226c428a11ae62831caf10235c9d13f29e26c8591b212125424bb2b48759c2cc8d830c6baa222e3bd1b141424bb09a91530c4f8871666381c8931664d49585993510e638692742344988121645c8d828c8d9265f43493128e618468931862cc57495424c113129e4247791f1092ca2ccc104eda126cc72b424c08c8d8c32ec6b8c1142182285a93154b)))
(br 96
(br 132 (k 8 15 0x10704951c6592315e2c65cc4b4498c32b42b4618934fcb30eb0be2244f873061a022dc9395e5c427a61a821733722255d2e22b47b31c4f44f4d3881262618af07313e2dc578320e6449de2ba59cbe8bea963dc20c9984e87d1025192f0b096d3dd532cc5fcb69712ba2041acbeac24f4ef1631862ba7b93d31d650e294b28cb88f70a10c34bc27c448b728c0822253d2625946d09f9994f48114327e266978815c4ef0a30eb15a7b9662864fc50c9f87315a7b857461a8e9e98e928a58f71461465985698e04a2bc398519232cc63ae25a83b82328241c5b48d8c71042ec711022e647c838a094d48c408922866a49e97914d4b4890a194d29e1dc83a464f4408a987b2de4044f96e16e35cc3069102224932d521) (br 97 (k 8 15 0x46c8b8978e51ac4b4a494d2625b4838a39512f25f5152541043f8c717625c25c9f94e0b71023cc6bada5e441c9587f27e6a415c412fa5e51525472a4212608225ce514e494204928ef28e8a8ad09310228cb28ef20e25435c8392b13b34224c95b0651d155b44bc29c4a8c746c51c498951468aa623c8168b312e24c8d8810b35947790712a16116a9097945425465811c39895126a59471968a9232029887224628e45d4b1260ee1ad2516a0825c49295d2962d43587939469) (br 117 (k 7 16 0x46c5b9270e62ecae85a90124a7b8728792021aca38b752c9792117d2a241c628b4a4a24a5c4a693d18a2745a8e218e1e4a120213e31c56c8d16e25e729211a5950a316a2bc2d9210c61dc2d4811162425b8b28a11464848d0b31120f49390723614d2549291a2489292f1ca22c908d23e8b790708614c518c716648c939010409954848088b1664985187320e2549093eb68918a5989534508b52da4bc2dc5a8a70734ac2dcc746d31) (br 87 (k 8 15 0x5083f84486d1ca2e86f03c8ad4556d1543dc3d8f320e40413c3c8ad18a2d4391a43dc638674c408228ce524a4f43947b88b0f24949e8d21462ba7b94d02a3e8950ef4c41f4be87b91b0fa50cbe8bb1ca124809234c46f23431c9e94914225c4f8c529a39420c950ef2de2845b49f18e0c7484a31232561f4f70890fa4aa2a2664849592f13d25e9892746c1244796f17330627ca99ae4ac5193b41cb703e85511c3484692f13e254b69ae4c45bc909012822cc8a89526212a4ccd723c93) (k 8 19 0x14646c2dc4f98a24227c409b90b70a119c2583592613e59c77b5a1059d22e8a8b50e52164845b9171260a6674811e448427c4e96e2ec8b88d1244543d91b1761dc4188f13a2847792b1ca20e4ac77a8e0e623c728bb29e4983149293b3bc72872a8e22e3945d94f24d951a423c9d92f14225453c3f9e620c298978ef28c51c928771163944b8952343948b869116254931f410623c53a2a3142dc5389d0d2498a113314e3144b93f1424f4b392f16a46d2b2ca2922749393f0690fe508970791161a4b50a131441d3d02aa42524a327c51cb992b08b2dc9f8b2a36778955b411a7797d3365249f92b28615f0ce958ef1332ba524c189328d1520242d31)))))
(br 128
(br 68 (k 6 14 0x16e4ac4d98e10e32c4f8d70d704a3e86d5944289a8a125a4f4a994914915e3ad0d0f715e11618d872b6638cb0d722e4249188483990226cc721c4cc9190b22e4996a254424424cb276594ad) (br 80 (br 98 (k 7 14 0x12610616a24c5353c0e4638ee26c4fc758af4bc30d670c727e1061cc2b95e59c3ac57a5ee28578c70c754c9f9430a716ea683b8c359c3ac57a5eca86393b1863ac1fc418311361b4af0870fe31d670af4bc2426f4cc8aa12159c97852ca85a2543494b) (k 8 17 0xf626c438b30e61661264387725c694978772924f4eb18b14f0ee5250d28c578146b189d1f49886912121a57a6a27222e146b18af1f42d457a12b28ae857a5649c299351461dc9513d1232b659c4b8b252c23c7913d3ac5984b90b05a1f427a4fca195e3ad954ac694599271d61d649c550f72ba3e8720ee4ac3e83d09ea121a4792544fcb38f70eb24e9c8a785ba7a1861645ba828489c96d21252c7d5944f4a692714b4c43483394313127acc87226c296989991ee0c45786194b37a9ca569a98e2920f43d89b12a13e9a84b93512a25e8491730cd707f16e2148b8c713e4d450c919712ba45ca485b8b336624e2cd6d2e248c8b94959430d354f421c4b8c70f63dc498638f72dc51a9e21645c619092b4cb)) (k 8 14 0x8f1d65bc938b784787749c9e95f1d64f89f91f0eb0ee5394f14f0e62cc9710924c35c3e96e658938eb0b32562563e86521c53c8f96705362c3e94928c4995f30c1747590913e638438c30a762ca79332560ee4acbe96127a425a50a71661dc9e97d2544285b9213824f4dc90d10a1f4e51712c249c4ac2c8338a3062124cca9232649c7b92b5847d4d49d0b705d10e2a8a714b0e625c21d271664f86192124c3aca796707f0a631c979675b45a90a25a0c49531426c6196716728c574b50b198626d310950c226cae885424ad)))
(br 132 (br 68 (k 6 13 0xba2dc4f8929a113e594419762ca56d4112113e6b8cb10a1462bc408939614344349098e32c31c908a12462bc871265a8368711020e43d94113e35c7795a2a23d495) (k 8 18 0x28c4986b10a2bc9c8b50b2ab61b49c869274a69630eb1024384084f0e62743692a17d16e1cc4090d4bc298952cc27434816539296b28950e62bcef12306228666cf51de2145a848cf516ab1a421462fa618a710e14e174f52ba16e21c6189b95310621c498c309d10621c498c34f4f52540f4368c30b7282cc8872ba17621c61a4a2bc90861931254569de27cd705312a2eca08498954fc4f8408bb0fe2544f89fa0e869962c62ba2dca390d1432ce2dc5990d61c3487f3dc58cb79391a11761b49c85916eb38bb9612364ecb2aba9e83e9270c2574369471252623d45928c2ba9e8368ee544534b787d14759cf525432a4eca18b558c57a420da0fe23c4f8af0da9e8618671dc2048592709396e6cc9f88148459c90afa2a64853d12727ea69ea1ea53cad8a30124f565504c7)) (br 98 (k 7 12 0x4d90b2364e42bc3c92330c31c1e90e24c12e5b89b1261fc2dc1487a23630c4b93f07f2bc1fc291b42d09f16a30c4989189346c858b189f09315e8b91f21616e1ac398c316a24c5303918e3b89b6d421c5388116a1d65b8148d70f26189365455) (br 107 (k 7 15 0xfa28ca88f513320e4bc8d8bb0fe1e4126a786727441c28c5790721624d4f0af174950c3b4e57c9b83bada5dc9591b3bcb710e0950c21642744d89353c3997616e46c1892f11e16e13cca88f2547794629e06c9730c4f8438b690b22e21c8a84bc9f9461cc5389710e3e90227cb5) (k 8 16 0x331462040cc408310a41e9510fa27e20e4e8d21e453c9f89d32628c5d82999b5249c8be93f24629228d5d07912e2141e859146ca89d1542561ac778aa0ec2ec9309d2722ed231a43bc5790715f0de3bc578a0a4ed989f9262824e5231f51514311b2dc9e89593f0f24988aa460ee24c79a2e0eb2be9596122e4f48f96612a13c8a89707328c813d446c24cda8aa45412e5b92320e2cc48c598525347d0d25a85396312e47c5a8931761e627a2bd6346c8385d907455350af1060f43c86907945c8584fcaf13f2c26181e8691615b5390bf9a72c2214af27c30ca89762764fd2745427c9393f15f15e20c57d7d4acb085d8a34dc57ca594131e21c618b31028b93d0c316e4f49f8af46cf50399392c649c618b32bc15e5b98f57cb514d35e11e654939af13c6bcbba3642c3dc5d92713e1549ba2a9a89d88593b08315e30d2b31e8a963524c7))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 238 (Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 58)).1 (Nat.shiftLeft 1 70), ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 58)).2) :=
(br 96
(br 138
(br 107 (k 7 13 0x1262dc224ad1b213e024568b708912654ab21de4fcac8d62ba544574d9841524524d085b9493424ac5d28ea28499470976a47d15a1422a244854a925e56707f12622424c4b8498cb27c61a7e0934fc27d4b45c45c999deac92a0fe51c2243988f5649894517d0721742bc398635644994b0f314232a448932a53f0a92c25942b48109f11e4949fa8e2f216caf85254b26259d3708946cb71930b649d593bca3) (k 8 15 0x7b88904205d2249894f2546c8909162cc1fc228f70ca31c3dc6387f26618e519122cc9f12609314f1b2989d24ec024389ee1264ec3fa429589392320e45c5fc5b92359c8d84987322e48c4f92726e12e24c4187d2cc49ca93dc584b18f714904293951484bb0890a4b062cca31262ba4ec95a427983c93b11624c4c47b89305248c952b445ca48a31de22e3a5a50bb14631c9588a0bb45c63af22562843c8b715e28d6316629631c4192b22e2045993a15d2c293879a7e48c52c4e8932c69593b484c3))
(br 114
(k 8 16 0x1249d94717648c5188b0711121043483d92b5343ea421964ac908c746c5842f89f126494458c745c2ec3f89391b1261fd2f0d61e453cb70bb1d64c4cb9611260c65ed0128c48c49966364c32162c22b4b793124e1fc3784b8ad4bc2b41f4a322451c478c33642dca287d0ba1942dc4987b12e3c84f8970f2b384fa968583f88f1261e49789785318624cad13e8b9ae27667cc292b0d24dc2f2614b08a312a105595242ec4b92b5343e82f88b13760c5756714f25650cf71250513125bd4524e9793f07b3322b225c7b95f2c62ec9796f2ce4fd7d0fa4dd2145caf)
(br 178
(k 8 15 0xaf15a30c6b86b1de28c7485684fca79d67b93d0af3a435c2089723e30c3ba0216345c5da0e42d590b71022b224e5649d9ee5485490120e42ca30f710248c859663e84acbb15a0be4ac4098f2468b91b1592ce2ec7b97112746d2f0d641c27c419d25c8579231860d64bc2e9de1ee5645d8812cd0910721645c5c8a993d27e41c3dd1b3ac35c8393f1ee47c91a762164eca8933296ac8c797d2b24fc27c9e9663dc63a129284b8c313a2bc5b8b30b30770c4409ee0e62e44e88f12e2b46b07318610ca314931248cbe9792022fa548ba1463dc4ac7b91b21612617485909404a89815f442ccc909202326a48568bb2a283ab22f25c52311545)
(br 146 (k 7 15 0xf241c848a327a15e7483dc8486b1464b94b0af3a57f05089d2f628c3089731c31c6189f3bc30d1b20ea38b895912f6bc619832622bc54cb890b2cc7b8449590eb3dca5a2e5d8978f72a26044f51b06b2963dc48cbe9671ee8b9a915d25e83a8a42c9da5613e24c5c90b2b229642c658f213a1ac49a5e20e519ae0ef0c622c4f8d727e2cca30b91122bcd3a5e2362e43b9ee25e1727b85c85cab222879204ad) (br 162 (br 149 (k 7 13 0x9527a605672ba58c7b88394714b28eb39512f61eeae9635c424c5c88128e2f6618d72b453ca38619512c62cceb0f720e5ca3e0de2044599d29230c8089d06725e1ec579ee1162e45785d0a11163dd7d24d1719d2629186b91f27e4f50b) (br 61 (k 6 11 0x578d70d71862cc3287592a3dc2a46b8658f70ee56ab21e62b450a468b82bcd90f310248c9d28e7784a8d90ce45c2285488122e2546195a42cc7) (br 193 (k 7 14 0x10b0bb27aac86b91b20247c42ca78652cd4908b1670812b4458930ba4f5590de2de59c578f72fe4bc2e5430d499d216a7a9256d7d15911e3ac7b87d17291a2e2e250cac92f27a47c9d8c293d2fe25ebe92313a8b8b897b15a48c5ca367784f8af29e3dc2290b0f710658c938a90d22e46195a1ee45c2bcad104c7) (br 204 (k 8 14 0x14242c4bc338810da9897913d0ee1ac83b520a21dd010932122361043c91f20e0695a21250c8597d23618635c4094632650c1f94d5641268b8b32a29792309f15a7b88a25e41c8b95927a0d2364d49312b2b889e92f22e80859893142568aa04a1b42f8af1012a46182050905249c9190b2cc1865690b13e6389e82495a48cd49de2ce5c46153d2b2404246148411b409245c778b35749386212a6a4858bb204550cb24e2a47b85796631c27c3b8410f212483a2e228720e62bc2bc978a313a524a91ee2166a4a49663525c4694a6a367785489715e1d67b88b45c65) (k 8 16 0x1ee4048f8b321631c1fc49b3e54446ca18810ce27c859092b21062ecf714c1c4b89012c62c616c3f9523cc4b8ee0ae3645082135227c0c8712168383f83718e01a24caf1ae5688b8af16e31c31c8b90b4f451c9790113e15e20445d1b25e2ccc4a7a178b189d12e2cc770b313d56445cf714c27497a0e1ae568aa2f26148594920e5343b91f1472023c88388b8f251c8dace15215a59a5e27e2ccf71143acad94320e524524859011de3f86b1b22f630c8d8b728e4cc3587f21618606440a12b38a38b72922044fc7f1091ae58c619b242c599010af1662a45d13f1ad3d0ef13a2a4a385d16e2cd2f0af2464fc6596328e4044f8b73dc65))))) (br 194 (k 8 16 0x8b9072161424f5892e25446c4d911b242544a6b322fa6a446d4d1215444085085f2a24ec7584991b0ec618a78c328e3acc710211b06242404568c722e2cc758f612653445cb19072a266caf2e274813c4b8932bc598c30733321ec328391862087593b2f652c4b93f24e8f8d71671662ec5688b45c242d48310a927635d491d28390b56429658c938811671762cc45ab28b88f8bb0b6224a38569471863ad5d29a24c28e6b8e90ad49c5546d810e92563521ec7492b1028b8ca8d746c8583b8e925646c85a9a5c47d) (k 8 21 0x46c9798910b236564104bfb3a1de53d3119f22e80aba1ae14c5794f15a42caeafa2a60ec448c7534a888d9532763dcb98b32422ee59c798a12a69b91f2b61e623c5991728e4fc33a024c49785997924e27649d8127e3642bcbca365642ccc3a5e18e2ecb38c350d3d1430494048390b2a257498afa2422ecb195d0fa104989272360a6154288410ee848d71865454d097176604988b19815649b88591b5e441c8f9632e648cd891b11b27a4bca7a6242c5dcc495330219ccfa02ae880afa26e6a4bc845082144859b92364c4a7a9a5459901d86d1065d88f0891e62b88d93124c31c8b85f20e4c4eb11713e6b88392f1b253c3f98629a19c6b99d20e3eb062787792122e1122a4599174047984995a2162dcd71ec4bc9993b20e24ea691b2fa4c42b4359072fa0e6498d930ce9)))))))
(br 92
(br 144 (k 7 16 0x1262cc338e91062ec408f31171e6544b182188122e3bc4e97646cc309d10d0d29c87f1762be5745d8692165848da5663867c8395e25ca593f2a227425d3b1e646c3ccc31db2c63a42a89f09d28447d1b216638bb4d42cc408a914315226c3984e99e41c5393e30629cbb1e612e2cc618eb1022a41ec9c89f31c5da6a4acf5) (br 152 (k 6 11 0xe931c26c9f95114e8688590905f24a3c88728e18328e3894915d27e524499b229c679ee2562a4a78ad16697a8a17621c5389f92746c29c9fa1610635c5d8a8a1aac8a890b3a535) (br 80 (k 7 13 0x4acef1020bb14e428933647a84d89f256638858b31ae2a4578d914e1fc29d4b21c524c294d1662124e4bc9a1214929511ea978cd9932e642c598428b30a90e5831361061fc51ca8a4a14348ca9a2e3d44fd0b2362a52b08f15e27c4d8930a66c9ee24e4e43f83f90b12629c350b31062bc8513a494e9) (br 56 (k 8 18 0xb991f5649587ba4624c2bc3685f176bc81262ec6c9632369593b52c3ac5dab22367489f8ca89fb5e2ec9590e2961b29d8f20af1b2a795927642c499d222a6a16535e33cf725e276748748d712630c7904f19e4bc7493a9284b8bb08615c27c779351d24e8d919460c9588712e5949a94b0653064aca5935274979ea27e1b28390916533a5f495856885a562752512b10a60dad26a3a4c7036a124acb31470b241c9588529a5f49c8ac93f1d659c5d8af0621e45645dae21641e4a592b495354355112f1ee13e33c2784184f9512ec6b5c42ec978f70ca6c85689b0ca1043584f25e42892885166749021670c742c8391b0ca27495a6a20561) (k 7 16 0x3dc9f89f8d93064ac74a0e4241ec4e8ad29613a26ca58af46c60c4387b4247498e1262bc3d89f17642cb314b1760f66bc599590a426c4e9832b292a1a1763d427cc715a21a494598f510a31c2a4678c71b2b08a383651708a4eca790b1d6435355c41b233c538b327c29c4d8c32b4494d7564790731362cc54849897152194cf09f18e60cd908329cf70a2aca2ec4244b98f4947a9514bc0f7604c70450aa29c9d89590a194d93a481)))))
(br 84
(br 103 (k 6 11 0x2b48d8f32461e68684a94521a4c497a0212a4d48a859a9e9082364a9152964bc18c8d95315a50c871265d88a9012bcd716116611e204850bb10e2bc7784397d25e98a8a31d09) (br 108 (k 6 9 0x262284978ad0a115a4a8b193707359c868e528c46c28915115284af0612c24382ed1b12a2742844a95e204c7) (br 107 (k 7 13 0x1311422025c4b28a128a9784584994212622c84a020c61fc418932b2338ad2545f49796715a082224731064383bc339092848694621246c1843f90d1092241fcf310d1ca4ac5090124c9509328a3d44a93324e46c46c449069785789505312a458f21121f440493939664224a706ad61262458794541e48684f142838498951ea8483388b46ca32dc1152b4808f22842729f95f29e23c4f90d28c23c9f91b27a42c868a1254cb) (br 151 (k 0 0 0x0) (br 101 (k 7 13 0x26a284594a288540448c8d9ca0ba58c7293e16320c8f89d1454044dc8f9ca598919a126e4cc664508a747c9387f13e274bb04e88f20c45c8a89d2ec4f98e1e645c838bb18327a29ca485926a8d8c18a727a22c8a8569020be1fc9ca4211e4fc9388b05cf70e513e2c2568f227a28e1443097d28a8a83986746c22c3794f27e23c79897484950831ca27c5d87331e49c7588b28cf5) (k 8 16 0xd25143f93111b2ec20c951af08312a568b311b1665b87908928c3d88d94311f28e3dc8a96e10e2148a8b70e65d84e8bb2cc454a787310e5189c8ad1ed8f13f26a45ca58a313f4852711527220c4a87f0f22721845d93121c4083c8951a55b3d425648c319471641049e8772724ac4287f11251c8313e2862745b8832eceb0b728e16e61d7916156428cac92127e4c57d13f59463c569a50bb112ae95921a4a83f93127a5649190b13a2049da8a8482f86910e19c4a8478ef13a46d212622e21fc988ad1ec19c4f8e62ccaf))))))
(br 80 (br 101 (k 5 11 0x53c4589d98e27c27c9505520e428a2a0211615c538c721c5685989530c27cd7) (br 107 (k 6 13 0x514928f51022362bc388d98ce4248092a0831264a96524a978ad0255093bca30a30ce2bc2789526a4f49596e21c2544389a8d928cc3) (br 108 (k 7 13 0x11626c8d9151464e40a4a889e931124a28590c2094ad2122144a83792700a0b43e93106f4bc1f44f98314e434579654244281194b21259c5789f27a4bc959365d84194518e4c42044acc728e1464286d21a2a8749713324345342996310ec09452629a85787d14621c63a2a17628c1dc9587b1d2a68518f326a38887254c3) (br 99 (k 8 17 0xb73ac4f85b92313e4e4af0b72725f4c30490621f4129763369385d8fe1662dc438af1864a8af98d2f249cb093731e22e9e8af93723e236455615f4f51af0bb46c8593909f26e8aa6a1063dc4f90b0631fc850b315a27227c5687d07313a2cc7ba9e1fcaf18d0fa524a3a4e24e2b459a2e47c8d8c33a4a29311870fe21c868f715d10ea284088318621cf50c31662ba3dda52542fa7aa4221a2ce644a293115459cbe9ea13e19c7b9a525490b3233e484369471021464e430a8a25410210ea99213d41fc3389f2544f60d09) (k 7 15 0x9a91f10a3d44a85b8412461bcaf1351173d51b2a20821247a8950f510a5d89c90d07d1ea5d94653819c518f54e4ca98d11515e9588b87121ab880545d949454128f51a44ac5d9712924e4868694bc9d08d8712ec0e4758f512a5192613a1b44087324e21c578950871255944aa1a2cc58c33a428483594b17614e518298771661a8358871662bc519095142dc848af10228c952ca808839172ca4948a91b126214e9))))) (k 8 17 0x4087792109f2bc4787b14e67839440ab61c4348af31c3d46b96e1663dc30c8b89b21235c5d8670922289e97110b1461547ba8a1a53509b09b21261810434ae26253510d584e510a1ae28c4d893976114578248af3948940420428c8389729c4186d08319e27caf09c89b24e5792b0ee204c73642bc438a786928e19c4f99e32ce90691251c44a84a93d19e31c7a8a320433c424b714622c428cb1128090715123647c8b86113b12e0d246c8b9011265799e22e10259c5b9511fc31ca313122a5441e43f98e3bc5995e619d21ca124a888b11b22a41c7788b2bc938958e54c46bccc96716f2f61ac239235147793d42445c27c4187b2bccf08b88b08646caf11b1ca42c9b145262584a38f72b24f44aa12638459510aa1a4939310ef33c5648b95109a90b1149b24e638a20ae1243492f14606784b20c9b31c61364ad)))))
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 238 (Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 58)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 58)).2 (Nat.shiftLeft 1 70)).1 (Nat.shiftLeft 1 52), (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 58)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 58)).2 (Nat.shiftLeft 1 70)).2) :=
(br 97
(br 108 (k 6 13 0xe50c725625e5c50d2c241cb913a30457cb09632963a45d93f12e1dc256534be93f1d22ed410c24c495095434a709d18e0b223c4aa823a43c961262304af) (br 96 (k 7 15 0x2b4749150ca1f44b8b50b90f215a7487491512e2d44eafa4085087992b0e61fc5c8790d61dc4996a1b5211210730f64e87f0af2e24946b91e7785089d02a5f4a689709d1142bc41a2a2d4c706b1262ec5792111b20232c2087925ce5) (br 116 (k 7 17 0x8d88d87124217c951de17610c3686722e4548d98e0f24848386f16e29ca78ef18e578c988a99e4041543c92326a2148a91e06b4048a92a11e1aca10378812849689a92309241c8a92b12346c951de5d89c8a12b224c8a91b20e5795a22e4e44192123e4d44b8b714210a31cbb12629c928ef2e43bc9c8779762e44089b3140aa48ca392f46c8a84b94f1366384d87910e2bc568fe04d87915e988a1254ac926314b5) (br 128 (k 7 13 0x25e12e4a8550970de13c9a85f4950aa5149a96e19cbb08a1d62dc5d94e0ce26a4ac8f83c93553c4f52331c10e2751f0b727a919765685d94b2ce21c434950f26285792b17652c538350eb1764bc5789d27a4254509714e1b43984185ba125d81ac3883a23c9d1af04950415d2b2f629caf25416e19c3597621c3c8af314a1) (br 92 (k 8 16 0x1d64b4b192709aa5a5d8568650f652cc18311af25e3884d87f24e1ac4789d604308a69830710f65a853136909ca2924e44e4418bb4d42844d93519ea5825ccf176ac98e13a24c908a11231ca2045d95949cef0811424c45387289d18e27eb398324e5648712b26229c9392d27e9784e8f316a29e62caf9692f25c4a484507b30626c933952143413c7585389b1d69083d8612562564bd310931363147913a13c26cc294929a4ad21394142438412f648c6789a9234842798e8d849897136284758b50f208526a5da4225e564b188743507) (k 7 15 0x1230b225441cf517d32e12c2ca2a0e21543bd1523e41c868f54e447c9388aa6a7985b8ef12a6b87589a93f25c578b729c46c5388d8952d49c8831ae498278b512a14e24c254249021cc9d09a8930e65a86f2468d89c8730de48caf2ec204338bb0f21b4ae8579de25e27492835a8e59cb18a71068685a8358f52ec368834842d43c87318e41c7a86b87b1960a8368a70b51ae1047aa9a2c92a848c5))))))
(br 103
(br 128 (k 6 10 0xc711e29e31c5d863b0a4a8cb11719627a5794751420cbe9451264c49d91f09310a1e4448550ca8495a296514978c70932bcc5) (br 116 (k 6 11 0x1072163bc8d89da4218e51c5690b20ea284e90b26646cc513b28a9297222a41ca09612422b48d95e2a615e4553f1723bd31) (br 108 (k 6 12 0x4c44a90d30a12a2ec5389b2828a8512bc52c9e92f10e6b82bc8d87b17620c8498e3bc35c30a2e5689e83d851504c290d24a58425445885212638a71024e88b90723643445cb397117d4c54509f90d2049786d494b9) (br 132 (k 7 14 0x8127227a1ec3b89710e24c4f8a706b99669c3391b25e4c44ccbe8f712f5cc9093d30aafa7e242614159074346396a12f1c43c97917d296988ce9c12b64c4a5a82a287a8c714e14e25c9984b9764349189328e31c9c96a1de4949f9412b489) (br 92 (k 8 16 0xc71de4349289293b1ac31c5490d3dc4349f91b11b1de45c868f54bc1cc5d8d618a2d4638f20ca2a48688f3dc51c9f89321a21a4bc9f91b21c7154b0652da2a48d90d3dc715c4574b68712721843d8a729612e194568bb13a52c52c5493f1064299518a4950b20e46d6113312626c1b43789314e4188589d2364dcf313324658cac8af2365d8498d71122745391b0d60a9194838890f317d6713915e2745386626621a799234ecb509f16a24c4e89717629c839ea9088593b0ca2b45d91b13f236a289f91b49531) (k 7 13 0xa484f8c7272144a598a1c415a6390d4c49087b84aa2a41c8d96108722e3dc9e8438f70f64f53b25e5154117d1ee1ee5f4638ad454918b192f13e86a6217624c3789504a9494553b484af16a1264cc24c9995e19652c7910e0a219411c2f8672bc5685687111632c6f10e4a85393d04f2924f4972624bc3c84089714e4384593e5a88a8a729624c998a599346c52d8108720e42c99ae212a3892f0672361264a9470af4bd41314d7))))))
(br 91
(br 96 (k 8 22 0x1e61ec499490921542d93e2a45083289d0fe24c44882176278938bb08f0ee27c79a9624c6b0548ba1f42394f1423c81743c89f1427792f3141fc2391b49427c29e1fd4b20e42d2b2361ec5096a16a4048d9ca2420fc13c458a62927987992b25c3e87907d2a42b8a107d23c4ac5487d142638938ef15225624c5d9ee4bc90a362561f4248791261b4478a112112e27c5088f12654a0e404af0a914f11e12e3d92b07d296499ca2966552518e31431c418a909311e729252428d8908a941cb90e51161528386717627c909013ac13a778508c71d624cb524a2a509) (br 98 (k 4 7 0x2bcb38c70a142c8f8578ef3a418e508af1d2144b9) (br 99 (k 8 20 0x47c9c85a98712a2b48942425c3c8cb1364d456a023a410c968cb0de27c4b88f2a45c84844e49e8410ae1b42a94713e2b4891ca8487b87b976549011d22e451c478eb1723945689b0f730a5143c84115a1b472a1208523e285211ee808e958c630508fe1728f88b13615a4547288b3bc2849d8951363bc4591f15c4789f29e17226c458bb27a256748da11e53c2984305a87d2845c87926c4595e9189a8e92421f426c2a85d454242615093d46549a86b15e4a84d91b15e2244291526a3d44a8af92323e7495a22a53c9d89f15e2768488a88515e425210f20c24a952256484b386b15a25c5789b11249c868e92e483) (br 116 (k 0 0 0x0) (br 101 (k 8 18 0x2c250449c5d94f3564ec4ea4227a2544f52742c524a393b2a64d50712743452d1b03c8b52a44a86713e50829d6127a5642a4e521a808275211ee27649c91a1a1632a69b89f2b28393d0d724257d1b11b04a89f0ba0ec479494544090d2364e521284448ae9532c629c868851ca1ca5a44297d29a52449d0d274a28a1404eb14d11213a224592e22022743c88929a2544190a12a2843f97f2e20be53cd72d425c919271ee4050d28a4940ee274654b392a12620ca0a7a564be95272a121d654c8d89cabe35ca48f304e80d1944b83507a1f44288226a23c728afa624848a9092167b8538931e62ec9a823d351ca9892a224f5) (k 8 18 0x2425c49c899a164f43bc425331d64348d94e22a504a495304a3d44cc9527a4e85392b25e2543b87f0eb13e2048b0ad11e579260c21fc3b8a727a2749782e92f24c5684587d254bb0a70fe4344991b1951ca1f4b08f228e4bc9390921646c4988f0626548692a4189984989b1065d8af11b1ea2bc498791743f83d8af0a62747989b2d49c89f06f0fe1ea4e43f92714e42c8d87913e4189d1390ba1fc7587924ca905d0a713a1ec3189313e4a84a8a70fe26c3d96a0b2494a59de8494204a274208f513e16a13a4a90d0ba3bd0915a4489e90b21a20c3e8ca90921a29c9e92a38a4ec998a713314e8590d4d44cca49a52fa2164349093d3944ec9e93724e1768590d4d49d1090f219c2e8af13e1764cd35285010810c24c48d84990b14e13c35a6a494b9))))))
(br 73
(br 101 (k 7 18 0x1ca2748d93f18a2664348f8952361e490b260b23dc9091627c2d45389f2844487285da0e46c9098227e5643052121a8087b8950a113e2148088911f12e1fc1fc8b2fa5c4b514e305210a911212e2a49896a2362a4ad24a7290d42445c9f89d24a1ac9e8e503c8952fa548548790e65398a24a4d4728c513a21c4a9760fe569ae0fe2144e8672de22ca786f09e09e7b93112a2424e47293d0f22545396a03a1bc3f8952365688924a7a8e9) (br 107 (k 8 15 0x4bc651061b40ec2f92a0951748ab2622c4245493524a454cc98725e254a10a11ea1021dc5787308e4a88705f1151ea404412723893a15e0fe438a12b42044d93f29627c4e9610458f31ca5c43390214421a978e25484f8a710d4bc5788b2b28084f8858eb4f44fd2f202508893142ec5089f15e2741e50b0d62621ac29c4f86b0beac97d0a71762bc548508fa0d64ea428a8204859521e4358ad39427472879494c103587f52c438bb0af4bc25c978af27e4c50d12f10e4d50704ba9621c5da16216564a784f87d0ca64c4e885a5653ce5484b9) (k 8 22 0x24a27c52d0b23e15225d1b08d85f3952f1d24842044e83309e1143e84fa4a2a4729213ac8a90904c52f04f0823bcad1363a44f9721de25460a1222cd9107236102564a78ba0ce41cb092d1362748d90e1de748298a2939174438950e515214cb98672b28092322a22e4b44e85f2e25743395910e255073acc512516a1cc4b4ae93d24a4ac3e9450f728a4f4ad1210fa809ca4543dc8a8568e50e54bc3cb265483e8b522c17c4588327a0e2494ad0fa1d21522f96124a28a154329350f24944f8ad2fa9897213e1e4459826c89284d0872e441c8b9d227ab089e8e094f36453ce9112a085488313e0ba514549ca60901314af0eb13e2bc798ad1161721dc8383c8a927c808198af2b4284368ad15e2a90951451441cb791f27e5fc4188f23651ceb0fa22c8493115e929150f30e63dca28870c24c4609152126c8950e920215e16c4f97227a2568397f2367598a538f5)))
(br 67
(br 101 (k 6 14 0x4fcad2c21026dc12a29c8157c8396a16a2544f90d14e1162542e92724642463a42508c513d14e14e568530e620c4589398a23c4b85649e9352b43291214e50a020e6314ae9351392d447897106284e9) (br 107 (k 7 16 0x21a14c978670de2d42c6798830f61bca70530f636406ca98630d629d3f0724f89f88320e1fc11e16c3f89d16a1eca746cb912512f2a450ca59932a63642d52f0de1fc448b914e2747306709e17c46d2f18c61c4b85f20cbb) (br 98 (k 8 17 0x13e2724052711b102404eb0a90ce1e4428448811c41c4a58672844e9721d25a819c418f310a4085113d2363888585f23e1bc919594044481dc4f8510e25845f3647481ccb692b1d21b43292d27c6a442ac25c41cc5491b1c44e97220e50c338893acbb06d2c61cca184289ea4e3a44a88b1d6c784a83984310610650afa2e8c39432ba4fc4fd3b0d620e3643c8894f52307492a1165490d13b0d922c9288958480ab25789182093d1d24fd3b2b226c46c9687927e20c4ec83961284b897217620c565013aca7) (br 108 (k 7 14 0x3a5843c93b0f612e12e504988f68488d87f27e2364fc4f8f700c85838a6a4d89e91b0f652c0069a89f1024d9521cc254254a90411ec4e95e22c2044287286d0fa21437a6210ab0879861262538379352c2174329252625797228a1c49a9311ca26c428a189894b2364bd7d27a9389a86528619c8391b0a926a1956106d26a195712625c8638ac94f0ce26c3792e15e4a8848e524a1c429e72a62208512b4bb) (k 8 18 0x2a42049f94f26c2a4568971361bcbb080a923ac224308a91ec2924d80a95910245aa629827c7487f2d48083f9522e422427c5c8d61dcbb1cc2e45a8a90ad0fe2e4338711766645085d9d22023accc8bb1d22854322a116284809391caa98568728ad2621845d9721722b4e90ad176808a10e5350ad0a913619cbb1161cc8118c2542a91526a3d42047b8ae02a3587909c83d0de449150730ad2243c942578610ad0ae3d41b49a87b15e2b4b09125c8bb1390672124fd011765490615a15a4542b8e91424e4959de2ec4789f06109d2ec778891d213e1fc7791f1122ecad08f1454c4b90811122ec574ac94527a454b39522e5cd1b456c749772ce22c4f8bb0aedb85d82e8a10ae1ec5f27e05e2b51f11e3bc4f9060f610c398571162a44e87f2bd23)))))
(br 101 (k 7 16 0x2661060ba2a55931e9e9210c708a154328850d6284928a71e420c938971423949e86b24a274274508a93141ac9a95a6b8608790562849e82785d95248c508c620c539d615a0a713a484792a42e9ea1423cc4187918a4a8e9) (br 107 (k 7 17 0x29ca915a0ee20c3886b1422244cc798a71025b43c8a91944ea420f629279a961420f63aca713a5a82250b1b20f24044046cb425f51739429c8b90732a42c228758832a6358d915a275250a71d61024950b2624348383f8eb0ca29c29c5d0d609742c3989d39418c7992b0a641c9f8a72665aa4214e09d14e798530d63d84e9d6a59722164044e8891b22e43d8448d915228422454a1641c35a7a62895) (br 98 (k 6 12 0x4a8e92ec31c5aa761761fc418d90d627e8398f12a404304305072820a64e4a7a2e404e92bc3cc5d94709d06220c6087793f24e31c813a4b9) (br 99 (k 8 17 0x1420e22a44289516a26c249090891364241b42a909112bf9425d8448e915e364ac8c106b0f515e2d4f71b252d7f11e4585095309242c80844a121b2224568b912a3a423c268e912a1ac5aa9226a5793612e224428a91b21b47b50c1ac578c10e257c478578f509a25c479421e422c748c11521fc3d85c8e50ce3ac3d88b57c3c8af2d45fc458f52862a4268590fe23c6d10a254730f521251c4dca79763ac51cbd8e90f2b19530e6112275490791b426c1ac530ce1cc4789631853c6709e1bc1f85f0960b21f44a89b1ec4585488b1761ec7487918c3984488b14c3dc0bc4a8a6274af48c1d24545086c8e50f2255091ea26cad10914215a8a9820f2284868e92e4548568c11521b44285d1fc83) (k 7 16 0xa909e0f45a89196310624a66c2598341c809213ac0fc838ef1524840c49096a848f307f0d63dc8b8509d6424458224759093dc74a4a05b12e45c494939173dc484eb2249e8770d62a4e52ec8a87985d0e61062b46b1722ec5fc5d9071ee3a4404e524a1ee3a4ae87594f2021ace524a418a189da2a7990905f1ee494b9224af0e92622664c4a70e50921ac4587321227e22ca73048a8851070d62bc8489b27a214549766c895))))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_5 : ClosedState 238 ((((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 58)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 58)).2 (Nat.shiftLeft 1 70)).1, Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 58)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 58)).2 (Nat.shiftLeft 1 70)).2 (Nat.shiftLeft 1 52)) :=
(br 97
(br 154
(k 8 17 0x1271e61ac41841a3e1e620ca712631c124d491b07229cbb11b2be47c9f8c719e6bc508a717f27e57c868c71de41ca30a717659c9290d1170f283ab20a71e44ad690a712ec09250bb28472457d7f19e51c9fa3649c29c95a1aa587294f18e2d45851b20e2ed212e4124dc94908f0aa5747925a4c44984ac658b321c4a92e0f648459d1f28c5849099d25669428c90b7a26c53c9696124eca8a7a8a4f49d16313a66423e5744e89b1f4bea425082ec3396756418e6745dab227496a3e56a0216625c26c6d09f95d254868a32365089390d16622e434639271513266dcb09810da20c93b2a2a8b391b13628d452748a9b22422424a95d24e58418e2ec2d1b2a288a89710e1b512a4545396158c4b91b4849f8fa2421944aca79270fe25d1728e41cb910111e1e44a8a10c71de284a30953324b4bb2b4e9)
(br 178
(k 8 18 0x2d4b189714261c9f8968a18d717cbe8a196328a6158124aac96725e5c423e2b4a99612565b94322e31c91a3625e14e284a89630ce5d8eb0932da1ec539468689f8eb0f248cb191b1631464949f8eb4350711f27650c5f435c5d94328d670a70da26c6b8bb52c2ecbea5e14e0d41e8c72c63d45a8d7284aca1225e25e2148495113a7293d1661ae4fc7286b8a113a1422746b52c2e47295121a2cd2f16113a41c509150ca51afa1762e43d8b314e284418728628a15153d2569183e88520e194b091707b136628c7166ac9b214e3bc45c9d12b18e23c568e51263596312323e31c8d8e520e518b30ad24e31c5189312e3c9822da5643c8a307f17628c7295a0f25085d8b494518e59ce50ca0f22b4b696a2851718b16624c508c72be1b432a124350111718e1f45391f1462ec838538651462ecc11630a72149294227646cb191f20e10e8b8b32b4808598bb314e9)
(br 190
(br 116 (k 5 8 0x514928368a7304494a282d2842ecc512a10a2ec8391712a56901) (br 96 (k 6 15 0x7791525659c5a92f16639418ed29631ca2cd5910922a9081dd490e22561142986515a0c438a36236839231072421c41cab2166484274838e20e45522a2c631c599234c495) (br 108 (k 6 12 0x11f3064bc2eca386d25e868c713f45c1fc978f32361cc3d89708d9ca4bc9b31421c8a85514524a4fd2f1460e228c639a510e4a9421364bca790727425cb3) (br 128 (k 7 14 0x24e09d1ccb194f05325653d91514a4859ada4c4ac8ae81885089d06e2a8c70ad18e28591514b68b199909528a2d4ad565171591a551c979432964c428d63292159254c5142868b18a136a6544e84e96332a1681909d25450c4e9ca9085d89794127456c598c717b2ce25c978c751c9896a51509) (k 8 17 0x3cc5983124625c3cc359172544ac8390a22e41cb513f0b28a88a88ab0214635c248eb0722a8a89613d4a70658832741886d16a4988a98105a5d85a8871ea4946b8598ef21a29c369250a42cc8686d10a2085d8854850918a2a215c3393f1d6126729252be25628c428a124a256494a71b46789785387f12e4bce51d6628518b31510a64fc5ecdd967166aca9e0931424395f0663ac35a565a85186d16a5842147795a26c7a89d8b38f51ac4283398321c434508f51669788221a5a4b395d2c29094542425c498a71761fc7791f30e4fc39449569564b38479871424fc61c9f9592ce438d61ea3acc393f142978539a110647ca4a428b8a88679494844853f09318a2dc5a8a73ac4bc498a72422b4a341cb9)))))
(br 34 (br 226 (k 8 18 0x14906515a5a87328a16a35c5699e08e434a709b314254628c70952ba6144e96a2ce4ec8b95a808928c515a7484a8a48c512aae96928a18a6144a89d5c4d90e9176176288b31722d48498213653c909872c623c1363cd2143425d0723e1e62d4598b915a1c4519071764c4c10ae94530247cb90b314641cc136441ce90d9424524598c71ca26c5385a95a80ab20eb17229d1710d22e46c771663bc5246ca7e1ae304274608833ac3f84d97641c8d93f12f2b22565648f85320e5d8ac88727a53ceb13d2da2ed1b27ed48be21a274568958b31961ac3c9823a52524c3044a8ef24e2924c45c9091ca5a85190753c658208c513a2550d0950f22744987293b256568a740547) (br 214 (k 8 18 0x6087289d28c4287290122a5a9251723d4424398671d2434b31011662747a92520e5687591b07a2ec8695d1ca4942ccc110d364808e907b1b24bc9e90925a4c48083d8b531c49ca789d3bc544808d94347aa8e09d0b5404aea422c27493d48c2d09b0d62cc568a713b18a8085689518a748868b33644e99e16a3d49894f21a4946bc9d98b1ea4c4b691b24ed085a8791caac84e8ad404544599b23a45b4338791ca47c25c4d8b32da29c62a024944a84a9b24547489093b2b624a314569d22744a8728a31766c88f92727659d0148da721c5448d87918a47c608a79b24043148089522a3046c8ad564f3) (k 8 20 0x12e4348389b1662b42142a8c506b2b4278358ad29cbb15921a1cc678672560be498ad11e27e6346787b0ce15c4988f15a2786b0f25a8908970b509e5d98e1ae2b4838ef14310a394638ef0a70aa5b45a8850cc5bc8f8c7494bb10d0663bc9328c21c5984b90d29c48cae8c70fa41ca30f327e2cc938bb0921c43398a1ae5144b90d27e18e4348389528c164418671e65993a6c91508f17629c4e8ad8bb24a4c4598518a653c568ae14e2746d16707122a2d52128e8398220e45c4c52507924e2ccc518212a569d214e484638671ca2ec51c9e93113128edb87587b1962cc47b165a827459a4e30a49cae97662819c5aaba23e45ca297628e9393b2b501))) (br 22 (br 202 (k 8 15 0x274ae95107a1e42d50904f106104a5833855314b91171ca1e4c116d29e4345154b0bb1669e8a3364314569d21468085a9071de4ac538c521a16a31c598e53043043f90d0fa24ca78ad041314b90b31d6484638a327a8088f907242494629d25b85d9412a22e49695d18245472862a0218e394418518c11cc50492976575671171b2304569014f42ec509011452b45c8c53a5230c113a1823c8411721b4628db8dba4652c5194f16a6388a8e518a47c919de41c1b28386b1063142844143547) (k 8 18 0x7782a8ad18a19459aa21762f8979312e25445450d16692841cd71762b4a10b330446c9589d1666c9150eb0c52850111b3a4494598e509d0b521a628f515d27a4350928424c928b31ea484358970fe53c868c518e5c82ec6390d1491f48496a16a2ec9691f21a62a02276494629d25b8bd9bd3026149692f27a3647a9010b54244545b94f16a6389291f3bc8386284b96a2850d51c4042749398a5047a8e52ba16a47c7786d24a31c5d8f520e27650c6391b27e2b65055d21d670a11b241c8f8c52029e9151153a523)) (br 116 (k 5 10 0x18a2545c8c71de5d88a8ef18a25483a8e2c218eb18c51362545c91b4ac808918411462e4ad) (br 96 (k 5 11 0x22a29c72a4222a3bc368ad18e16e7292528c064a787d077514ae9070f315a1441ea7a20cc285d8b34c495) (k 8 16 0x598ef21a514418950ef15a498a718d24e52cae86f0a30de638ef2ec6b8b791f0da2564bc6ba0e20c1545a8eb3142d46b8bb0b5424930c71460de5d88f1de91a420b63d4a883e85f0c62cc1cc9312f29e24c678c526c478a112321a4fc4794e4385a8c70a725a4fc7a8b515a2851721a3586392b10a3cc29cb194f2b25d93b14b25653c9f853ab28685396317696a422c2484968ef28a31c5845852112631d1b09b14e4ed0d14314e514a389327e2b50728cb909187b11e538970c70fa434a325e21a29c3387112e6284344aac61ae4394212e4349f82a8851e641ca32743cc439666c84f414884ad2645452c25b41dc188a327a2742a87d2841345192d10910e49c599630324f49689d1464a95a2864c459d4714328e1f498b4253c9e8a79472c2564ae8cf0aec596a2b20822d44bcaca4eb695d1272ba5654531501))))))))
(br 103
(br 122 (k 6 12 0x18e29c568999470f62cc798a713b27e4ccb687b28e3cc970830e621c278b518110e3dc9f16625ca398e5c895) (br 132 (k 8 19 0x868b309f21a13c599763dc3dcc72421ee59ca587b07b0e64b85998d24a4fca390d24c4dc43a0e29c2ecc594b27e5cc5396324631c5989313e0fe3dc638bb57d011125a89e8f721a404658b309e96510d18e2ec47ae62ca64cb39a154c22cb2926af85984f8d707a5c5212629984987b07a5c49e95321a8396a2821261cc9f0bb2ca2d42ed5f0da809472144bc5d85d10a504808cb0bb2cc63a8a54831ca90f636426c1a855106494b314e0921c43d90d2d49d0a92361364fc4e8b50f25985d9de13a4f49295902a0ae5a87931cad) (br 107 (k 8 19 0x9e8978ca4349a92108723619c4e9731264cd1504f1965687912f08f30227c459311762e87d09727e20e29c8b21c0648d8a70e60b43b8ad1e4b508592e52c2d93320e3cc3386f0f215312e50c99a421f43c99612e4d83c89724c42c909810411364bc7d5c4c511b27e41c8691715a0be4ecb191b2a4418a891b12e5d97225459ca585b52125e14e19c3fa2e0fa15498a965a88b90d24212a61ca58972d4979768081a86525e13e5b43d86506529cb912a274d9) (k 8 18 0x4b94b13a1b22748094b2cc7b83c92331c41831ce920e404ad0b318e404929151531e62ec7790121a1e62b45d91b62c4ec9f9452364bc63a92548a712e988a99211063cc1e45688725e498a912f26218ca38831e65149707315a2d454a760851365bcd2a421061e45992f1269985985989b106908a289f24a17d1728e2b4f711725e4851b0a910610626c9d94f4843ccb31251710f2484a793e17619d6315a8b84f89330e1069987941c4951b714650ad24a15a2cd0b28e28e3cc9725e1e620c568b30b511e24d0725e4953312f2428d8f615a176176869072ba438569072e21664348390eb391b12d27e4c4a891b266978b089f8c70f24cd4f20e12e26c2191b2c616a46cf32144cc278970fe20cc54856d1211de42c9692f10641c8b8599261644786712112508a3dca287d364628c727c2ec8d94725c1e49d95a7484288688327e4b8ad29cb9))))
(br 91
(br 107 (br 92 (k 5 10 0xa59072364843bc6124e13c1ec418650425948483d22441c939092166081949311242ca9) (br 128 (k 7 16 0x574cc8a74cc418c51530a11d62ec5489518a19d5d31a3e94915f29e2eca98ae8d29953665f5614cc5a52f27a09f1061ed2725e5749d98ab68a795d26a2c6af85714f6e4574cc8bb2c6a48c55642a427c8316f29e2a533093a424f4bb42c1043e8830bb24e5a89502d28a4f49d1362a665457d3d1ca254ae97d4850904846289d4eceb0632121fc9795b135274418c549d0d) (br 96 (k 7 16 0xfa2243c817457d372a25f56103e95924eb094f05531ad6a929082d8c514e2541dc4493a4c41169996f28e9b9de1672542c657cc49a530eb69ad2fa2242aa429584585f06f0832569788f12a3e84784a9122a895a8a146254758a94c51b02996707d09e2542aa9e4f5210a913329c5d8930527292b42c454be8bb0b54bc8d84f88b1262752b14511254a0e27a574c288905a5f427c4e9611127796528a2a509) (k 8 15 0x63c7a8ef14e24c3f8978930fe8387792f46c0c49a94f24e0624d51513632c9d07b03fa0e4bca32365a82e82d26a093274cc90713546c7d2ec0caac8410891063e85d8932745841a91520e4dd3523604313cb50eb2e253c8391b083916279ea1261262748596d0ba2d5214f419c328830ee1f44f8498a70fe3bc8b13b30e3950d0998fe60c5d89327627d070890fe41c9394746ca305a91223c484418bb29c4e90d20e978858859210ef14220c3786d1042f94e13e10422c651ca4989d1e4a909d15a1f41f44e8824bc28c5d893266988831ea2165a8b19331ea54cae93d15a174b28ef2244a8938530c63ac5483d09d2a649ca89951954f48397d2d41262e89d25427c4a96528a2a4ef28509)))) (br 122 (k 6 11 0x9d0fe2a65c4b38e54245681184f25615a2ca8492b22424e4f96d2a62cd0b0fe5c83d8eb1662743f84f88348442c4297128ca9085909041484799521743589515a6592f) (br 77 (k 6 10 0x2021125186b0f221427cad14f2363bcb912a1de2b47290127424e31d011723a422c7593b1723785093b1724f85d89317241c8d8834bcc5) (k 8 16 0x10d29627c5485d1ca23e5c48085d1ca908950e505d0ae48cb296a1464a8830892a4c716516a6089a95b28a214448950952ca5149294221214cad89529e4d4b513d242214a287b97611e7289f1212e256ca28b51f4a90b522a4ac424729011592964f4ad93b236b18c60da2d45488f13e53d2313722a424b331c4ac584ac8ac80d154a487d2ba4b41041262fab20b50d404c514527a1522d9211211762d5092920be29c3f85512127c308a941cc13ac7488387b971212599951523bc2cc4ac9f2363bc83867594166958670fa51d252421062a45387f24e25c8f89398f1ee54c5312614624d4f1334ac02c3292146ce511b15a4ac4f83d8b342c3f88931c0f21948f90b3943387283b1de4cc318f621a3a4831663cc5389390d2661fc8386b0ce4f83d91b0ce508728a110627cc7314b9))))
(br 73
(br 122 (k 4 9 0x56c9e92112a2b46b83985f11651c798b315a548b9) (br 107 (br 93 (k 7 14 0x6090910e4f43b87293625c4a8458532845685686128e14c544c78ee5fca30710a11744848692528c3ac4b99b31e64c3e90e978ac9090ca27a2845d10e25418d0713710e32c7586312a50ca39075fc60c9588392b0ce759334bc5f15124a1745093713a54c68c952421468a851ade4f4ef) (k 8 19 0x13328617c9f8970974bc478a193d2960e626e5f4a88894544587d2129092f24a394a317d24217c539451122164cce52121b44e95212a1ac2595a2664fc848551461464cc5392b0a7256be85f12e7283393f1469a89a8a9146424a110728a4cc9f8a72569284843c9521846c8a71851ca52c9793724224218454a0e518ca13e20e4d4908ef27e5185192126a508fa28a4944386b2b4b913628a4947288489f29c8588592120e4244e9522b4808a132c4fc7590b1ca4bc8a9331932021c4508459011752111528a27ea58eb136438458a11e45b4a28710f2608b68398f322a3bc8b25e1ec4548690b25c1eceb29c494868a721645c1ac9f2e4c5)) (br 101 (k 7 21 0x9f8950e20b44f89d302514338b31061125d87d08341ca389093d0e220d1b14214721a2ecf72420f23dc7294526e4cc8f91b0e55f49e8909422582f93d1122ec458a11cca90c528a274514a92b227c5984fc429522852121a808508b896a17c428b321a1762cc458a70fa4f88717b14f4b4549592964f4be8852ca5144f8a288f13e47cb321a8083989703d0e625c890fe11617ca911f12e274b787f13e2a4bb12a7289f91b1161fc5995a848e9) (br 98 (k 8 16 0x42c508335b42095d25a182544c393323e41d2f15b21c26ce905d2a21825747292d4849287295b2a252c871d2ac91b085296154ac8531d227c3ea8a2a25144b4a890e27c7482e8c12a25145843290e3a447c929514ac0dc2a93e4b96625e3a45984d907564a703935219cbe8a122a45c838891172425c8868b913a41ca918213d4aca384b94726e1cc1544287317cb782f1ec4f50729c2968f8ae845a3e9593f10617c17c9f88b14925a57521404869152cceb) (k 8 19 0x1461cc8b9211063cc4f8ad2624ac8d90712b10639456a8a2a24ac988728450e245d451062b43e97613e3cc3d88f1250ae3dc5d93f45cb309f0bb0ee1e4178a913e5987b11e2be2543c89e85f4841788f2b64dc9f97f29c28c5484192b24253a0e2564f4a388346ceb0b3145116494bb28e2b50922a20e27c8591710721c46c798a309b22e41c8712e5387b91725e5983989b0fe2a47b8e514605e21c798b30a627c584bb45c26c53a1a22e4cc53a0eac88590d2f621ca985f2963a4958ef25e10e8b8858e906527e4cc4187913e3a48592e3dcb353c614a589b27a594a28b314b25e1944389b12f29c7b8b32e460a12274d9)))))
(br 67
(br 101 (k 8 17 0x743c83905a1f48585398a49c758539661ae25453858c22ab24f44f52128654c6389507f2a648c6b89515c8396a10613c1697d24a28c7a8928f527c28c4e84d07a7295a2be41cbe89f16620c2ccad2850914f27e3cc2249f8e62cc53cbe93f0b329e4fd3b2ce22c6b87f28caf83ac5d9ae47c35c7f29c27aa28d70aa2149a8a71491ae47c358a70be1fcb52741fc14c4485d13c1c87b8eb29ca28b32840a44f9611d625c5a87909f2cc538a131452c5650b1592be8b85193b27e52c9385195d1426384293e2cd092b5011452ba2cc9f93522e284e9) (br 98 (k 8 16 0x2564ec3897113e2764187592b13e2a4b50ce15246c3385d14210627c9b0e65c89792b12e46ca283f96329e0a42286f26c594c09510671fc9f11f25e3a458c1fc8fa963a49786610619c798919435149787f17c4f4908e90e645a4e12347c8689789d2a4eb2ec16a2a4971b233a1cca28f309a3a45d93e27a4a8798bb25e1bc4f8c18d913e15c63a764d83c91f25a49ca893f2160a64d8f313e5c84a83c9210e445941045a0220c5d9527596611619c3994b05e1fc8582e8e525e46c4e87f11613a8087295312e1cc4186d2e46c9763cc42c4e8730d62a61ad3f17225c4193e1e642c5d8d926cd70651364fc4585a8a12027988307f0830da5d9724ec202398b3106758a594325e4fc4ac54a8a4ec2a45d8a2a02394eb214a7) (br 107 (k 7 17 0x4c391b16a20e6c88d85d0ef38a6c8ca4fcb68928b52964bc4fc5492f46c4d45a9870c68694e25e52c8d90d20e3cc4b8e642c3584fca30ce25c4f86b216418448a71362544b84f29e4bc29c4b89b10c2a4731060e60f43688322a1744a88b12e26c7113a2122a44182d92b3464249d11625c670838b921246c632b45fc279072363264dca791b107236a899b0c650c1d96724a9787728cbb) (br 108 (k 7 14 0xb087d2364344d88f0d61cc23c8309b0e67989f16104288f92e859e626c4f9660fa4942086d1422143a49b2da11520ca9166254c702ea8a1b49a88530a5843a416441882494714599491948394607a20c3992325e47c8690729c214318c70fe4d87289b27c46c7289b0da2149a84187d49c45952254bb) (br 92 (k 7 16 0x2962ec14d3706d26c9884da8a0e52425444b9121ac3f8613d45a8368570c22ec3583e8378530c21f4e51ea418428b51ea598722b658cb885328a184518bb16a2142ec4790926e47c85b5e1fc4f06f24a574919932962fe4fc5156742c9087b87f0a62249aa369582a43e8ad2460f44292116a5d85a8630e63fada2561fc5d8ad07f45ce9) (k 8 18 0xa3286504968951250cebe82d2b47a8b512b0670fa174428ad27a28c5056709b0f4bb2b6276454848299212b67a8b522448ca48338ef0ee2155b27446c218530c22ec318731fca909d0ce112418a3092a122143f88b2b4358a492b1d62744485715a5a8b328452c598598392820fd7f34e1121ac8f15916a4854313528c52c65c5689f42c729231369881c94109e2ec5194519316725a4f4ac8e5124950f214649c4b93a284b289e95209515a1dc45abe5aa1210a594a28a10aa4247289507330618c9189b93f4249e96a2865049d3ad0104489d10a2544d80128a1e45d8b349ce9))))))
(br 98 (k 7 13 0x1e62546c8891d218e548b30b318e9d88a8999b24041ac3f88b0520640f650caea42255012d41ec6c9420e61330e61f42d0a99161fc4d873175212a4d71430e63cc3cc9ba2e42c20c9998f0c10f635c968831331064358f0b4398368e51821ae168d618e1aca18a71761ae8b87f20e1521550d175210c11064ac4d8b314e0732fe5986b1064fc3d8a742c29d073a4b9) (br 101 (k 7 16 0x274428a90f24043049fa464f4418539660fe134448e524a29c29c9d202284458aa0d629c3c83c952484b88918a70f22cc428551524e8839712845f06b14e2cc2e92114225428c4e86b18e2cc508953ac748fa1ca1fc4e8a720e28cd709d1667a8ad) (br 107 (k 7 16 0x3f87714e14e685330da11e2d4568a70d616a5b48b86d27a28a989213cc3991613a3cc358ad14e3d84e8a712a418839173ac22c9293724e3644e82a87f26e4489392127e848a389731e1cd070d65184b8eb0fe14e4cc858ad0ca12c2d87f07b1ad4b14321625c86883a6a1e45486b06b14e4ccb54843bcd69213360fe51d0d0f641c9a82984d0d620e494358fa6c9465c901) (br 96 (k 8 15 0xde29cb08b508a20e48c638b30724c49517318e1763dd2b0d909aa783295a14e2f61754512327e28c29362b28d783b14f0e63cc5f07329c1ecb19270e60e6af98e728538f31663dc5196a1371665258b0f718e9d93112b15aa2a4a1761cc48cac92515aa285d94349c1349389718e1fc7912d24e2d4a7a423a51705396a51432853a428485192127e20d072e42d44a8a72964cc598bb146484564598bb1124846848f9591121fc918ce2461721cc3f98e3d8af8b323d1713d24224212c8b99b2ec5aa0e75915) (br 108 (k 7 16 0x19d0fe1b43c9510674ec9f8c0a8a14e4ac7484786b0a619d5130232a164c09611d22e8a34d44248382986760419c8b8192126047d1091361b4539510a30f2b0a4a12e2eca89810bb12e514c08ba28d351141fc298670bb1e60f5510fa1ee31c4d83916628c5da4a09e1cc938a34d4550830720bc26cd797629ce5063a123dc9d842d3513641c26c3f8b31762a9725088393b1ee26c8a8852a44a89d) (k 8 17 0x1696504f17426d4b11e1ec3c87a9710e649cb18bb28c4aca79430be494748928731d2c087945c394758731365b43d84d0f21fd090a193d1d21fc8a86b2ec428892840e43f8890ce23c3d87b91510a2e8a30f25485d93a06a3d4b28f72da3a43d83a55321248c9b2b40ce53cbb87f2ec22c2687f1eaa986b24e256214338330950f63dc7f09a16a3d44ac85972358e61ee2a44e8bb0ad0a658c3989513a2ec54a163a48a946af89a93111e1acb292522a2545a88b1ea0d6484514a58a124e4fd1712a3a480a862622423dc7a83da165c89507b1d63d43e8952025a8a91cc4945490122a254a313aa48a282791228c568a19090f72a21749085122e4487d2e483)))))))))))
theorem closedC2 : ClosedState 238 rootC2 :=
  (br 76 closedC2_1 (br 58 closedC2_2 (br 70 closedC2_3 (br 52 closedC2_4 closedC2_5))))
def rootC3 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 103), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 109)) (Nat.shiftLeft 1 115))
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 238 (Nat.lor rootC3.1 (Nat.shiftLeft 1 76), rootC3.2) :=
(br 92
(br 152 (k 7 15 0x9989327631c31d472a60e625c468919664f8a29ae28e2cc4f9d228a35c4fa5e4d44fc498b714e4d47984e82e87a4f8ca16a4542d8851de4d44988695123e5249aab20d32a64254728a194778b31ae7b92f10b2e246c429353a54f07488111a27cc712618e0f4b890d13e4bc7995e4d49b04ea6a2044544b8690e947c5798e24cad) (br 64 (k 7 15 0xa39714347a89f1de2364245685b90f04518ab8a2e2b647c41966698a89a5322564b496f22a4d47b89789f21e0f522a4fd2526e53cf72cc24c7a8454428d312653cf7605170418933dcb389783129e1ac43ae24b50d2d421e748568f70fa114a8a2a2d424a4d4e916a5651f25a31415c2280f9ee21c45443aa230c544a58f70f6a390a638d7) (br 168 (k 8 17 0x3f1947b85d05d0b21ecc70651163dc9c87b09e5ccb312643426c6994b25e30252c9ca3e1949687491526a20e47c8d90f04515a7b88731c1cc879392ccaf1b42d47b8ef21a1e89687327e1b4a488b1de52c8a93b0c72bc498628b313e15e4e4874bc8693a27253c3391f10646c46c879731ee5a89794f2744d88d85d2ca4249691f26a4ec6b9de1454542e93516a52c51c368872720da8790a24a514a597126a8f98e2ca4b45a8298ef0ba1b442cb298e2d4f7434610b318e3bcb893513f0ca3bc358b525e2cc9a8978b326a1fa3e0e90f716a2b44391b31c5bc9c966b885a9150ce1f4598e913a9a95e1662bc1e9260af08a24d1516a14f0d6578c716a438c543471) (k 7 19 0x11f21243c9f8d30471661acaf19d21a3145a89290d16a4d436a72ac86113f28a4e454c6292528a5bc4e93f1a69d91f28e24c779654bc5143593b26a59449a9628a4948684f96d21a2d9650ca3bc48c5a8b321a4943295e1660c42c90d1de499ee11a58c2749793f2724d49f1a67a8879172a63bcd88190ca4d4e9))))
(br 122
(k 8 14 0x4f93f22a3cc9c84a94e1845248b8f721627c9c9660d61043095a28a22c7993318615e53ca593728e2b5154c413c7b93527e25c9c9151e64c445c0e9312b47108a87923e0b62743c93e08219cf32cc3890226a274698b389d16f13a4d50735c9c85649a9392bcc32962ce2ce8a92f0b69672541aca5a5e25d172725a84e9352dc1a64ec998339872de64cb197f24ab393e4f49c9667887b89725e15a3dc8108325e5145793d4c4a08a70b71812622bca095a2622049f2720821eea08429632d252c9ea624e53f2cd09)
(br 132
(br 119 (k 6 13 0x16624ca885d16e25e52d3111f1b224c9e8a926227c52c40966228a7165186328988a389b23625c4196e30c850998a718e2cc288b75044ccb292528213e5993d1c4c5) (br 134 (k 7 19 0x13b15e29c5b8a924624a59425ca397d30a4e4b98b316e2a65a9710b72bca7a0253454c5a96d2e253ca693b4c45ac4cd9536aa0a5e2724fc3c95107121c9689798a1662144397136454ab22a215ec28892621664dc9f95913a51c5b8a9494494a08a910a4c44f90130a2e2504a798524a598ca654202578a913f26610ea8a761025652d2d4f7) (br 99 (k 7 15 0x9d91f29e29e7b89885d3229e817459471112144408a90a93224055921c9882e89b94715e8086914d4c53d0a91024fcf72d42bc3b96528a4ec6989b0b52ca47d511af2043645aab228a51c548a88d90945a93f3dc47ca3a7a4c5250891161ec4d9850862a4398d316612e4043cab24f4c5) (k 8 17 0x4089f29659c40440a5e15e1360811a680a7a8790e2fe1ec578d32961b24c4568f221e4b52f4dc2742f89b18a34cb71012ca2a2504978ca5c44f54526210f15a5796a7b852cc393d47c0e61ee91a020c4288c33229693b081186569411b21b222c4393d1865784e94e25e53c2994524a1025c4989ee4f44e44e8791ee568a5985282644429252626c83c98a15a24c5ac6192f1262bcb895938a3c89883b93115a1c43294b204871ee5a96625e3321bc9195928a328b28b2a5e3dd6d0412045384f44f4278f7664918ca29c2bc1cca992e29e7b8598334bc629675b429cb392f1472ce22ca78655b47bae22d65c4b39475150113b0f727647c578a74945f5454c45ac4d8598ad0d64c54b19728e2b498a5e3dd412a53f))))
(br 107 (k 8 16 0x2ca4949a8f70f727a1944fd3524a2b26dca493543c4d4aca1a9888689ea4a6544a88da8aa088590d23626646c32895144274a59072b221a9d8e212f27e5048390d0320b4ac9264098a26624a6554b27a51443c8d90d15e4f531102133504409265b898943292594408f325a5a8a188d9e61164347b91724c3cc8d96e0ee53c8b93f16532a5148d8974bcb398a30c27eac98107b29e46cb6a6210630d3b0772bc2bd2d2d50104d87124c4591b12f2ca4951710722e46d3514512a4d4299252c64cc7791b1e65b86191715e1e49d11727e43c2991b0f64bc7993b2d4f113529225e4a89e93f1532a23c49fa6a1ed1b13e41c4d4614b293525e59cf12824f51713926a12aa88ac92525e4cd3143427c8689730cd9) (br 97 (br 108 (k 7 14 0x41c20ce92724948a88a83993d4d4204f32542549a9310c72623c51524647c3b90727c46c8789d09709e1943c8e913ab884a9455042364bd070ca78a2e18e25d0d04126245c4c44291525e13e4aae626c1dc3396727a1e40bc418672ce21c254b89314f50f1d26389785b12f43c4a8e946cb312f22a0451f4258ca93527e15c86886aa24c48a9412549f09711512e3c4651311e225c9c9254f4594928511e283a1e2d627c8d9672a622a46d353ccaf) (k 8 14 0x3c90b21e4a94727a52c24d171452ca48c4988b90f0790ca5155927a9a95e0c24e4564432361e459c8795e2961040aa5a23e2049a8490492544531c64cb782490f18e2043ca9625c594698794e44bcb79810b4524a991b21a9896a16a2cc8698a22e2bc778989660ca204168c094b27e9886925e45c3596a788185351262043f98114b2de454791071024ec52d350790c24ec028969411a49892a3365c4c0a2a638a894130224cb784a9170824d5152bc404c51e225ce9)) (br 87 (br 152 (k 7 15 0x5145a9250a912e47c9f8e94d454c9e98e27e2b5010a929279a361e6544698e931e4f4ac8b19692ee4dc9f8f334a2be9e8549ee34d351811ee2a4ac92f28a2545a9351332364dc9f90110a4bc7494526d4943c27426d0f135082568638398a718e5ad3f2c64cc58ccb84b99b4ec9293343d591352c626a5649f21e12a524879d27ba2a13e54c5b94320253c4fca196913e2866c96f16a405591692de6845b9594bd0d) (br 162 (k 8 14 0x598c712a27432892ab20d62b44a81943daca174414f425c8393b23e45cb2a5e22e1ec3296d1591f49a9b212a26c599353a41144a8b32de1c42548389f2de25cd91e6a889f9331075ac5b89fa5e3dc74a8222a2343881d24a20e58c950e923e9a8b3824c4f92a8b9251664d5391e63222ccbc859ace21c2dd3d25e0ca1f44392f27c4bcf32a4f11172d65f4ac91b10f236c086f12625cb789a89790f12622a721e629e43c8728622e59c9d88b93b24c5ba7a29e524a18f323e2dd2f2a501) (k 8 16 0x970c72da8387b99d2da8a8b496527e47c31c8795f27e8a93d26a6c89e96526a748869350a223e43c64cb79151c4429d2a883890712a2b43dca4895454454a492f1ee6c93d1d2a089b8bf8b71d26393f0b50fa255350f321e8a89e94318759c43d3541cf112d1493dcb39bd15b292c298132a254614b99954d49e84fcad9630ca25c5492d08a9a95a12a524c096f2c6292164868890b4b540413b5644ecf74546549e93925e4a88f9071e64e5351172b23cc4f93907d2d648c41c8b93321aaca2a4d4d916f32a5949a89d3a45a8288569491667491b1e6a88348f31d23649f90d09f21a214548f75949c84b8951b23dd155043a43d93534e0fa59d1720e13513a7489558c48c8384e9d26457f15326a26aac9e64f48d92f1350fa1e44393d25e9c9e230222e4fc869233024299526a25e4d47d10e3024d43e83925427e5bcd7a2e6044e4ac9812542549196325a9a95a10e4bc15d3f12e5b4b54054f))) (k 8 16 0x6994324620ca88792822c68390d15112a1b4438690f2184a086048aa0e5043c90f3a4ad1e20ee1cc42c871230e6204f70f22466449288527c8694911528a2550f2a425e4b4b6a1e22cb393710f15a10c870b19771892fe4bd3743c398ad2666c85693919326a1ecb88ad2021dd0f34c1343b85b0da5143c85693743c8698e5984f50f20e51c2589f3022964cd4120210c3a43c83308651c9c9511062ccc714120222c929a6628348f12dc4bc3d88a9350bc3b88691521e34c9a89527c1dc9b93d2364bcf311521a52421d7112f2e2179630f74041dc9b843a5e7995212a1ee42c9a95310e0869d95222a3dcd32b41cc3c9232362cc0fa48c9f2025489f96b2b253c919372de454a390f17110248c42cb79632964f49190f2a43ca765698e2dd31)))))))
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 238 (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 76)) :=
(br 70
(br 92
(br 144 (br 122 (k 7 15 0x15a2ec4586d0c7204298458531023cdc913e2c618e22c408623cd871662c60c44083d8b757c7f0b729258c418ad0bb15a2cc5dca99630be4ec5bb0e2981889f12615a408fec685d8b59870f2c69773520af58c1096135263442899976ac8b19a954479b2a15e29c8f95b18618e4289d0af18622c50c4b9022743893e52433a31c999491664297616e52c4b8850e227c4095a3cd7d05795a0c74e5071e62ed35) (k 8 17 0x3d8c72361b4568391524347484b8ad176ac8b19332362b5810459a92a25da923cc2c63cd0d1d29d89c8bb1712b62ec9cab229e42c74ac62ee27227d5915d18e34c2a49bab247c5da0e5785489f1e647ca1a7646d350638d312e4fd6116322e48d5d13f30ea88e89350a645c4b94f0fe57ca993f08b34e4e44fa66ac83f89993709f2b491ac22462dc9a93357448cbe8ad0871ee45d4f21aacb0233667c6188113a1165446c4ae8f735a062338d223c3f97611659cd48af1591761fc9327c79a922d659c9b9af29258cd988697d4e479863854b5e6cc31da932256a768a909)) (br 152 (k 8 19 0x398b326651c42c8794727e4ec50ca884086910f2144e821524544b19592ba8a9456bc2ccd33dc4fc57410a8a9788a89d166214e90b714e3cc5d89f0a393325e7b90b23654c9f9520289ee9f88109f0ae2bca58a71ae51d8d0423a414c8d8a72cd150f71664bc10a8a0ae3a459a6a32851c5ba5e3dc31c4f8420de2dc5985b12e274428af147266574a58f20a92a28d9432b251424cd710651c9d9ee8a83c88a8d3126a591f4d4194b19472165c49191f236214e953c564418f317627c4fc978ef51452c5784f9d29a81e48798129624c711432de296c08622045e440a920552ba0c55915e13e74a6a1ee58ca488714e56474a4ab88638bb13ec685d8d897327627c748d936629a2a4d8879151ae214c694d0a92764392508729e26cb8a9621e5444093b1b2214e95844549a8c083708a2a87917126a1e4711450f24d48a8832040942a8790e22049f09326622a10c578790ca495591ee1ee4092f2a4ad) (br 64 (k 8 17 0x34c8f89308b2761948321e3cc6b8454bb26c4544486527c45cad03fb1a5c445cce8d715b2ce50d852c20fec68ca2be568329125486b89b15a4ec7786d21215a7a863aa21ae34c4d96115ab88c689a8ce4ecd49651ea0d26744787f27c4547a9352b46b8654c6a1e18e1cc4b91527c568d75445742c86715a0f62a8d35c5591e445ca48ad20e26e1a4638ad2a216d2509b15a13631d512c6428f50b321626c4b8d913e46c2a47a9471b28b8849653bc43ca290723636424c7a8d945c46cef2bab89511940ca418f521e2dc568b334c16661d0f0d21fca28670b21de5685989728a2a85d8c710a0f256aa22a5153dc614b993b27e15247cb30e21761544b90927e47d252ca1a67a84f8971b2a8a5e0ce2b419c4b88324a47c550da5945c44b9171de22a4f9b215a43c2b5711e4e9) (br 84 (k 0 0 0x0) (br 56 (k 8 16 0x5786522a3a4a58bb13a1ea3653f08aaba1d22b5351ea2964ec6c95910a3d55b115514c705d0c75741e4638bb0fa24d352cc126928d9173322494be8b28688491723e4345993b15e26a3287b0bb33a23e2286528e3d4b29a613e1bc91852c190f645c9f9ea1b43283d8654d4869b229631ca78b31de4343647a9a61de4341c94f32a5947aa5e4d43d93a27215e1944d91b36406432aca27447c9d89d494e90279b22cc4e82bc6c95b0a62cc4d8593a4a588a0ce1ae3d84f07b29653c129594d54515a3cae227e43c8496527634c6b9251ea2143488787b2b613c7a84f8d71b46997110a0d91ea9a90eac8b88930f2214ae91552d61) (k 7 13 0x21c7491514524a5250f0f23645d88f1231763d4438351230f62285922a5685b94b2461e49d15933a5143f843d6721652d3509d19414c1fc478934e456a2a4bc2bc2e9150f2364499d24f8328878c72dc4782c88785615e21ddb0e63d85d88f14b274d310f3a4b31350931b24f8b313a4950d))))))
(br 84 (br 132 (k 6 14 0x404868b32f2584358478bb16e0ca29c5b88f5042ec39902428c7167102504ac92f16e10e53cb897926277851cb5a7a56497a7e27a63a8a0ef0ca4490d0bb31a2b43093b18eb08b32e24bc438af086a5e514a59614c525) (br 107 (k 8 16 0xc6b3221e53c78a2a2044d49994522a298338c650426223ca187d0c64cd1512a348338950fa1dc19c8d87327a52c7f11722a3dc869412664799609e0bca585310b1dc3781843992a52c7f25e0ee54c8705304964c8f3645049b8450ce0ce1dc8b181274930610f25048b85110224c4f8658931ee21cbb2b4798b993b2664bc5ac97a361ee8a899853434514ac84a8f246c564a298d4f41e453089072454539264bcf109350432c97a023ccaf07910e4bc1dc3c8868b64bc29a660ee254194670812964f47925e15a2243c93325e5789d24c194a093724a54ca38ef23659c868af3ccb7) (k 8 18 0xbb22e614429650ba4e410aca8d24d4584ae91f20e5bd3b24a16e16e4049f96b3c491a8a26a4fc808af95b28a28ab1a1e988454692662142149eb7a282c08348c727e26a47c838b322a4a93d4ec45c87859a2a29c644bc8a70845b88793f2d645c9e8b740441c8b8b726640541515670599075141e48792e4cc1eca28f11741ec3e93328a5ba5e22a4e49d92513e16e24c9a8498b1a1e50c91a768089a8aea2a4948689f13b2464946c95a4044dc99a1e989ee2e624cca93310a25e9284388792e3dc25c4ecf72864cc6518e8a887a1a0fa194a28498ce2ca574658b25e49888b82129e664989152ec32c3988b1262149f3c49cab216e5648688b9594d42b4a49712b23d834a8215d22e4fc9c8412c2c790d292166caa2a0ca29c53d3510a12a3cc498d212a868a194f2921a5154ed21))) (br 86 (k 8 23 0x3893f0c70e64092513e7a8790ef18e1e42aa8a28e48c1cc428f509b2462bc3992a28e424918b2638930d18f718e27c2291b27a50d9922a0b431c604b389f454190f229625c3989f3d5350331a60943c96109243d1713b2127789f9150b224c6588515d0e2246229910b2638328252821e5171de2881ac3c98e26a6b8ef1361362ec6b82c94b5043c96159c848659ee4bc6136459897879024a3e45c3485725432c698930f24f825420816ab29a8694848484d5212ca45c4987f1091ee254b316e1362148497640a0229e41c3c90f16621e2cc49a622dc4b84a83c9514d48a8144428794549aa422cc4d427d010d25048a8b18d49392a28a93548459a7627e1045990108a36446c6ca6a9895e10a1fcb284ec7790a1fc811211de3c88391f2ca2624ec8113b1e42554131c31c49842ab6504b28398851e4af30ce9) (k 7 15 0xbb15e2dc7782c8892721a43d44489b1865d8f30810f51026193b13d2108914e204a887707f2725987a93d25e9887a89f1a47909717623c6b87926251c618a71de22c8712114e4948693b1212bc47c579651ea484b74241c48b8c706d1ea504988c713e7b88725e2e24c443c779e218e32d4b11721a2bd2f10e539b20d253c4f8928714c40ca4194f26ce9))))
(br 52
(br 128
(br 98 (k 7 13 0x4f0f23a420c9f0e643430ca2824a3e43c8d87321a1862bc3394e6988f8b72824348d8a68795149198e062254388ac86f02a254a293f3a429d3b1024348490a27e5149d8539371ae524424a393b26ca2a1e15b29e499430921f47995e15e4243d90f25e31c4aace1812826b8539411415ac96896a8e848c752ca9) (br 86 (k 8 15 0x12d22e25a4093b27e12d3a49f8aa10e6049693b2a43c8908890f22a4114c093f16e54d3b1392e22faac88b91b18e4b4810f261b0a12645c8f93d25a4ec22e5e4a096925a4ecaf11431c7491706f24224c9189f84932a3a4658894ec4788113f15e34ca988942445614850810c24249889b15e15eca88495915e168b711b2122a42a8af5f442cbc9713522822244184928e2048482d654aca7e2c61e46189b45d4506f12648c5b86511216e22474831cb39172fa5488a5c44f4748caa28978891d226d3b1021d21843687930d65) (k 8 18 0x7b94112327e4bc5b8cb27a9d8918f710254c478bb424424978b710927e584a585932c5d85329e26e424a78bb26c6388f614524ae93f07d25ea789313b2463cc5d9361768494b0a71262c62ec9b16b2462ed0929617485194988214c727632c5b8498871e62dcb388b93f0b619c4d87114312645d6b10e58c5ba7a57a8a15b22e2d24f4be9311672fa9da822864c4a718129ec28651490f359c9ea8a5792a2da58c8693f07727a1241c98514e2dc5d865254d7)))
(br 120
(br 84 (br 152 (k 5 8 0x46c7984a949564638a2a7a29243c7786513f2920ca1dc77ab28a92535c494ca90b18e46c9b) (k 8 16 0x12f1763cc56cc288fa7e50c8b92f1853cd490f312f22e59c8396d084710b2aba2da5cca19671e6b196f17325e9f8c74ec9089089d12a2924389e9172ce4bc9087927c59cce8cb30a1cca497716e46cf353c21c8a8b52363bc838a595945c4fc8791712a41c195210af1de2c68b9071412d2908822d5c10c525e2dab292512a236be8b198113a5b42991b25eb98978ae9850bb19652d654545cca987d18a254bea2ea78a195925e0e48d82e88791b63ca0a2a495070b70a64bcc09630770e664cb582eb028d90705d4953d5244fcb385a90e20e46c2c9ab2761768a9811072d432a425cc5942689507ace9251c4d709fa763cc5d8799ae2ca5f416c9797d5144988a92f24a41c9088a92515d43cc510f31d3b11518f1f41e92516710e46c909e65f4479aea484296524a2ec3d8c727a0ca5b49093d27631c3d1c49b)) (br 90 (k 8 18 0x630d61fc3987b11625c538a99964ec5243d90727c8784e8730fe22c4f8a745c50c4587f0830fea5830a8aa4251d3307d1630f64a89708329cc73d43d43b9211212962ec8784918e2146589321c8d89d0d66188592523e4f49790f0c331d310978870ee1fcf523e19c4282e8fa21621c6390f23e1dc278cb2362148b86b0591f49712113e4e441c5d89f22e20e45c5d9ea4c4d712119622caf2541f4919471392624f45792a5949d1c435ca48b493d3d42925f4bb87715e6b91f46c858b394b352494a696525e14e15e2ec9535ca7a2e4ec51c5793b31c89) (k 8 18 0x32ca98f31261fc8b90f24a6b8f508121e5949291510e10245496a420974842a88724a4b459c909391c4b293d3d4988e92ec3cc35ca5a2e21c4f8ef12111e21cbb30c32a214b29150f211248c9f0932ca6b9251868b88727a1260be2dd4f10a4ec50461416a928a8c3484af04a95945c1cd2313d2fe5c48302e84589b2544187929a2a6ac92f45d391e646c45c47c8b90a5c44e47982108529e41c872924a94d5141c48788925e13d43cc70149365ba763bc29c9f89f0932b227c8d93d2bcd70ef0ef2744548790713a1dcaf30cc5)))
(br 116
(br 98 (k 6 13 0x43c779720a710a1643382992d27cb931c4e8c090b1062745b947272a083f87b0fa21c4188b12627c1e88da8213a3bc4997220471) (k 8 17 0x20e1b42d9151062368788d94f25c2c68392329c0b62293e2fe31c4289715326e879470d330c2dc4da9e8b8cd91723e46cef09b0de2fa9f83c8d9154a48651de0bb1956524a0ca3bcb684f8bb18eb289724a15e24c928fa38ae222a31c3685510a22e53c77965352454610a2b08be86c94923e53cc71de09b28e524c71de8a9254c426c6197d27609f05a1e54918629227cca97d2ba9da2a9084291b11511530c455611245c47900e8792e24ec23c4aa16618b70791de5c48b972698bb09d8ef0bb2164ec87aca4556128a3088591724624c2a86512a4b49da82082514af1452de5640b51502d236a98379471024553f4c4624c09792ba2bc4a8b935a5f49d915484ad1152922924948a9610c2988328d90aa3886d13b29a6548f92d48421e408712822ec9889692515a4e49d9de25a254be94d2726552122e4d88b85f46f2ca24ca08e210f31c92a620b70aaca856a2a4ed212bc9d))
(br 68
(k 8 15 0x9f98121a2bcb08c090d1de4392f05d9ea2bd2104e8d32964b45d8a394f25a52c97a827a89fa4a514ad09721a29c4592f0d618e1ac438e21449f86b8108f52b418c4386b15a4b84388315a53893484b513d2c256424c4594b27a5b8ef16a6282a9592ca3145a85a9a60aa6b42e8b51943d8a709f1de46c1c49290e13e31c779eeb092f0c72c646cbf9772162b44ecf317612e58c5d8d71ee1ac1392312d12621cbe8a70f61ac569022466396a27e52ca483d8a74b42eca492d13e838f32727aa425c895)
(br 108
(br 86 (k 8 14 0x1526642a857b3a2964bcb69393d43287a96729656422a8a45424ca592f59445c0a9652461949f89b2360cd3d0ef0ef0f65b4b8aca31c26cb288529609a358d70ca075151eab08494428a93dc3c8c228a194368852123d42bc6b93f16715e35c8dad225e56c9dada4f49508512a5b47a86b8ef76413a9289f11e25e7a91510a2890916435cd686b2da4247a9170c25c4aeac2a08a292522a24a5f4b917d28aa78f719628a424428f524a34c8a8ce97d2b253c258a20849f0af28a08712a8a9632465155d1612863d55331d31) (k 8 16 0x1269291512a1264544a9de22a59ca393726c438368412626385b54510f1261f56516732a194ce86b4543dc3293d58421e4fcb0a4a5148a8c74c435c9f8b093125e3e86d13f20e45c4c5450424a915504af0878d70f24092313e4c48689c89f1ea19c4c4b88971e4c7152144388f714521a694128652ca584928cc86d18e254a28f30591454113f28a194a987ba4a9895e4e843c8586d26c2e89da0e10a1fcceab246c92865079a8a27c9295f10621d4b09b09b194a78d33dc26cb39072b25b4515651ee6741ee52c5d0ca7a8514a906525e654be9452743e8e24357107b94b3d41362a49d8f743c5d90a13422c4289b1943d45647ba4a21ed695d6a41ee42c2292320e7a8795c42724287b94727e928f516524a084ca83508a1f43295d4547112520e3d41b4778779361f4498a952c7b8c2b089f89b0ca58417cbe89297d2a4aea8a10a2a424c1aca952d154c4b9))
(br 92
(br 152 (k 8 15 0x3c9ad22c51ca191b22a3289b29e2fa15a43ca989b5b443c9f1a69f8a291b24642c9f88aa92638b889f2a635c35a4f8d721e2dc8b0e634c58ca18d353c4da1a29e514ef0792ee25c5f48a9ee16a0b28a91f236a78459252fa4549b14914e47c5cc859490ba47c9f1a69f853d1f292638a293b23e77a9621653ca98b990f276868a496d29a43cb0b4a0af4fcbd9690af276868ef0b696921a5753b0b421ab98aeb8a2057d2928a8859472ba6ec4391f22a2d20c4aea1a58456a4aac89290f0a2a363cc9d90b4fc28aa4892a1654c8f93e37a5a49f8d302f2925aa1a3bd2f) (br 144 (br 122 (k 7 13 0x4f87115a0e26388112327e5ec5a5376142049197938a5844502756327c5a4ac9762ce79b2a10a2ecb49373525857d06393621c498b514e274458be89d0c74549f03f15a5d8ac8c716e22cb892f15926e615152a69ca0e0710f6174b887305d31c3dc9d16725c9f1bf2e22dc4089722a27c9695a2ee30c4989f2ed17) (k 8 18 0x2fa08c46c652ec798458f311715a3cd7725e2ee2b497a9e5784bc6192331e534bb15a968b18f30ad12e31ca7a169d83389d1161c427c6b8831021c89991b1ec6984e8a92362ec2e90b09323642c3910b2363d8a487b584278d314c5384f84b8932e2695591ae2864b4a681993b5241743c88513a2a54f42c35d1b1942746985d10612622c4393e4e4618d741c6149d92d2b4b509f07e4fcda8b097f1763cc6b92e1764ccb18d72b2ae8ad13921a58c4cd5918e5f44e8ad6042b430cd79532ba27cbf8b58d713e228619432fecaa9e32a23c0a8f32ce5acce8452fa9f8654bb94f1a654d694dd3b16b276186ae87995315305a2dc79886d696152515)) (br 176 (k 8 18 0xa915e574779490bb1a615a4dc5d98e8590f20e0932ba214968778d32163528a8c20f62dc968d326e27c2ec6988b16e8590ea78698c71ab27e878ef24a9d851c22c4b8f22745da2e7aa9625a53c9d90b02d0ba5b45f4b296d5c54914914346c9d9631153d4c702118e1ea8a90f0f535e4546b8e24f8b28ad0ae154968b509695a58ca39021c44e4af0810ca27cb187122a5a4f545c176b28d7276779ee28e4fc5fcb289728ed48d715a5c4594148650aa31442a1641c6150f1de2928a8b28f521610a23c498ef1a67b9150d329226c6386992d18e1cc42b523bcb88f218824abe90702d0848aa9224a41d3b17f296b285aa5a548328d316522e494a99491527b91510e3bc56b0224a1ec2d4878c55b44946506b31e21c9f9ab18b266b28359735f51514d0d62fe5349286b604438ad16d24a1ec43c9d86516a494ad2a4d690216a2bc7a96d1ee495711c559) (br 192 (k 7 14 0x838a91362b477892ab22ca514638ef21a7b94b0ef17613e2d445885176b98d304593e3bc5d8d326c56843c8a86729e638ef21a1de19cd316521667477887a1a4945247780218a2d4ce8a72a55923618e2b4778d30caa590e10f4ecb18d728a18e8389b15a25a574be892a2e3bc2dc428ef714b28ca1de2865a4b293729e26c42a1a31c114a79455251508a88f16ea490d2ca2d4d33dc81) (k 8 18 0x1cc418c71a62dc25c6715a0ce5a4bb0c721e6749290d1072a45248f96d25a37a4b4b521a3cab212d46c9990f2164ec53c6985b87b1165f4b28d317621c6509b0f622c338c71a66288b97d25a19cb55244ec2dcc56754b12527e434699651de2362b45d94f2ca47c778d320e2d24b50d21c8b82d54918a114be93f1a64349296542d2f05696a25c2a89b0b712d1268b95d1de1de514569697146505516a699ee1a60ce25c799ad184f514527e0aa3143e8256747a89d10f4342d49f8c710e3bc29e1e8fa2753907b14524a3d4639361f49c8af0d693921a494f72fa4e86223e3bc4e93b27e5945b49d99d24a4383d91f33a2d54b12532a2d4f72a471)))))
(br 87 (k 8 18 0x23627a5644f09f04f4bc4a8ca2fa494b991b13a1ad1506284f4bc568d712a3dc1ac24d2f1ee4544a8e61ee4ea2e0fa2746288712a638869152ba4944544fd671ee31c3d90e2765c53d5841c42286bb2a3cca291508b2dc2ec63845a7e4389c8950820821c49ca9e0e224cd72127b85eca491b11b4fca292524c8b83905122e5b8f34bc31cb192d292314254499ae4ec929094f54113713e5c46391b2a62ec5690f09523643c99b2a28612646caf943525252461972e65c57d18e2b4ae8869432662559524622a43d2523eac9450a490d13e0e24b9260f62ed5314524a799434bc5ac8f90924628a2e8654f5310ad2760bb13e194e0afe848f305d07e1643387113a2dc4f4a794324c35cac85109e5d8a19e63123cc9794312633635cb197953c9db0a4a85689f2c265427c569962c662c7993335c4dcdd95927e50c4349ca9e2b53b14f3121441081045d5654945521) (br 77 (k 7 12 0x1745051524225423c3bcf724c21cb2a5a2360ac9992120e848a589528a4bc4957d07a23653cbe9de2b5310790ba2542194709621a4552314928a9890931c424a28d70c713d43c299070f618e43c3d84229608c2193305b22c13c211332364bcf32826b9025e4c5) (br 107 (br 98 (k 6 17 0x3587f27a21c2992f2362b21ac3796713e27659c8725e388229670e2494b08b695914309654d4b22a574389630ce13e3fa2e4bc8590713327654ca592f43c29c3e9712820f22d54b26629659c9788743c21d1b08481) (k 8 15 0x8793d0d64249091707f22e378791022424f89295315a1f43f96513a2964cc8390f22a4849310e0ba0ba5ac7d2b24c416c9085116350498a2aa492d14126254c779950cb22a8b90f1490e24c487254bb1992625045f42e931094998b095d2661e4b191b12f126a09311949087793332a24c8b8238651494c55913359c274055492763cd214546148594f0ca4542e931131302504ca91752c4cca98a791550442d312ec5f4998f346c8792a5b81881883d2045385b89089f1029991528629d3b06b2b29685387312a2b4f308707a4c42892112a2b21852d2ec17c9d8432861cc29c3e8650e213c631e62ee5948590d2625249710f2364cca58f314b27629c79a421e64cc53865254b732cb5)) (k 7 16 0x5844b93113e29ca287909eada51c9d84f8e214429cb194713e4ec4bcb0a4a9884c4d293b29e584969ee4bd332d4a084e8651472e619d610590ce4bd413146843987b88f2364993313915a2724296e27e5048d98a7783149cac24bc2dd412628683e8a712e27aa283187314e628f708f2ecc714b2b21648f93b08a27c4f4ac94b2ec2044989f0e20424f4968592f21c4ad2d521))))))))))
(br 92
(br 116
(k 7 21 0x8b1365391f0b18b72a626d171dea389b92514e34c4ec4292d2c24c44b4418ae29c4b98e12e29c24c9b45d0f05d2ee30c969632a652c9294723643c7789325e484858428878309214bc932cc8f97610b20e6445d9211b43e91507a4943dca285d21e29e41c8a90f10f0b64953b13527e59492a3e638458f72ec4512d07a25c9093b1161343c8931944fc9698a4f89d9312e26044ec8aa421815144f935121454c710f2ecad)
(br 123 (br 105 (k 6 12 0x7a91518e2147787794527e43c8a96524c8b864c83a1e2965d85d8849452e23d49d8aeb288b9211ea9794726c514b88d91ea5942b9662ca51c97) (k 8 16 0x28a524b193b0a91b24f87a95a16a3d45486710a2dc4d9162ec3d49d86715a418b18d7176318b291b07f0ce2a45344396a2dc4289b4343d4a392f45c5684294721a779262162d4428548f529e46ca296642453c2089324a152b1892a1e51c494a487a8ba58c9f45c2148493b26e46cef10f24a2ca4b4859630613d46ca2e15242c4d89f2cc45ca29deb88968b1a9225a53c5690a54cd289d9532c67aa4210a53c8d95328a57477a621b242c268852ca46c25e8786ca8a58c7a94f236598c0961246534a39430971b2a284994715aa78a39ea8b84b46c88545c9191b3bc12e2b48509a3d5216bc650ad2e648ca388388b1ae5a8970970a8897595490a927654c4ba1e11e4ec859532b425d47214106634a395a2cc58c3c8b30b31fc27cad2d44b9ea12e2a4b28d707d12e20c5a88f1362b49f24d15)) (br 151 (k 8 20 0x20e25cb993b0a929646d1f0a736434c8b8bb1b453c189911f45684ec9696d34c5d84b8a93643648f9471730795b5c5276228338ad14e27c4b8ef15242443c9da7ebe8ca1b24fc598aa2124344ec839d5117524931492da8f95d13b2a652ca49472b22b52d2d441c8b88b96647c9698a28a4cc9f85a8bb5244b93b23e92869aca22e29ca58b31a67a8a490f1264948487990f09f1ea53cb51a613e34c2b8672ecb306991f594a58850bb1ae2dd1b18a77aa22125644f9713362b453c568d31269d85c4ca89f30e5fc4bada3cc8da3e2b24ed491ae15a4b459ca49512fa684ac9760ca2b49d8f32d48507f26635cc503f9712b46998d1e67aa420b32faa488493f32e929b532a21e34d3b15312e34cb9a3e2b531) (br 144 (k 8 17 0x7b1861b4398a711e22c858b316a11625c1fca49634545383c85d0b31163f89d92d0e6b1883ae29984983d27647c17a9624626c399632e216a3152d1330ba52c3f97124c54cb1a3e5484187907a25c3d4a89532769a9231232e209e25cf514f0f642ca583d2a68f93b2d44ecc522a6393e1a61942288f86529e9d88f92d2d431c5a88f1266349690a11223c52cd68f20f441c85044907076a895925a5a89690734cf51631ea2144998d0fe8a95a08534a455491493d47793713f15a8f91b3cc544b885f04f18609ea48d324c3591f10923e15225c3907f12e684568a916a24c8f8ca428498c306a58c6451f4d458d152ec1ec858a91865845682e9530ca4d4932362ecd7) (br 165 (br 60 (k 7 14 0x26a2b427cd921225c9f8d309f3bc46c8f90f31c4546994716556c27627c859522b45a9aeb08498b72124ec8d8619612b68791f0f334c4ecad5c4514654a696a31c569354c4364b29092165449d8a4965276b0842909236a791f15a3d55f11716622c498f521231c2d48f8ad31a548d903f0452a45a8d90931ec4589e1b28a86c89334c51) (k 8 15 0x618858b70f6548bb1de11628e3bc8ba8a35c3f93e1ae3bc4ecb08d7116548c71044786985107e20c9a8a90a922e5a85b04d0f620c879090fe4f89b8d324cad11526a584b894525a186424a28ef1374eca389322ed088b88b18e30c1949f1a62fa3642d85d21e46cbb5242dc3d8d33149b04513e20c3d88f13623622c8492634c8909b24a47c9686710615a8b8931e67a8c395118e4b4af9471de4245b91f09f12e3bc27c4b9091ded78ca0b22b47a867067262164568b663c4989f0ef13e24c7a8d92ca1e84f88f15a134499ae5151511b1663bc458f529c29c7989334c87)) (br 179 (k 8 18 0xa793320e1b4639231de4b456c839ad1de4356f0b318e27d5d19d47c215151352de2a44b85491515a3f89d9aeb088f8d918a31e4b89d91f1b29aae21762d4328c713b2b42a4208ad0bb1946722a2dc698698a718a47c328b713b23e5687113416c7990f2b22cca288590f31c7783294f1de4b8670c7176548778a90ca2b4a714726e41c2d8b318e43c568f30f31de1643292e16a2b4a754443c9f8ad1de1762cc548fe4ed6121425c12e208d353c838929a912321242c6393f20e43c852e24d85d897194d904b86b1b23385d16626c428ad14e14713e4d8b312e638d33d487) (k 8 17 0x23e48ca388791f07a5bc4b93e0e6598879354347786996321e4d51508b12e20c6993313f3ccb18d70ad1a68b8a38d71a68386c9b10b526ae492d2de8789985f16e34c799472c62b48789f8d915a9aa2ab08568c58a90a942c869494d424c548b532a13456885455310a918a27e43c9696a16a2b41a89989307b216144b532a5495d1863ae27c974d5710d91e621e5d88312e26e31c5d9432c647c838b2931454a91a61a64349f88329c6b8548a72b42141a84d08f29c5a8569511ea2d48591f21e25cc70730fe31cb31de6184dcbb8bb21641c6389f82998e1950f1064d8a71ae1de568ae29a31c3cc4797643c22c628c722a1944d0a180109a0f4a991f0f2639073d4454d927c87)))))))
(br 122
(k 7 16 0x4bcd09592d49689727a0e626c4b98e15a4f8358890c213c3989094e08b19c47845afe58c30c4b88b14e58c290722c64f4524438a70521f57112a1fcc712f24258d3327c31c6191727a4bc8f90751c4ec5389710e52c4a87b18613e1fc4aa2e41cd712109f0f6054b193d1214bca38658890b24a8872d4698b708b93e4f4b3274f10d314b31c658f307b8d327c7996635cd9)
(br 132
(br 108 (k 4 8 0x27a1e4208c70f727a5449789f28a494b3) (br 78 (k 6 10 0x21c4d87125e10e4b47056d0f24f4ad26225e1e438a8a29642c51cf725e18e2cc4293f2a69ea4a13d47c1549e91f5149696519648429c6b90d0fa31c1fc9181cb3229c872d489) (br 86 (k 7 13 0xb50e25141ac9f0f216e43c4789f14e4ec054b0a5a4381953b1072c29693624a63cce98102a0d45a9ae14e23e32c478932da2ec54b720f271432a5a27e31c6584927613634c5d8c7104be8655145b4908a99216b4698a38f75143424d89f10e15d95215010932d227cae8ef1ae54431ccc87b494908d30698d614e438d72d489) (k 8 16 0x1769e99f0fa52c9784d12632c1f4b30bb0b31768f93b19627624c658b3115250ef1260ac8393311e32ca992107214e1ec7b87125e2ec16c869210a70b619d8b1211ee36a025985390f0d60f48387711e19c5d96e4289e92d0821ac7b91f13e2668690b2421764dc3e9663284591f24657c428930c30ee27e59c398c320c478458f711e2149f1ae0ca4b49e8d729d211632e205a51c6549714e968850a727e6597343412e5cc3b8a747caf98e10e2ec7b885073196214a71265984bc9188f21435c3e88f21648ccb04529e484b087b0a61949304fb161583e8451ae09e3dcb2885276389314cc35c8687b93d1c497a0e54832ca70fa2ca29cd705714e434b28c70930c61cc53952438869212b241c6b224b5))))
(br 97 (k 8 17 0x24cd30fe31c8784f96625a48432c8d87121c9705709e1ac308790650ee4992a16a514698bb0a71761844f83a11e268879872962d84a8b30921052d01d25a52c3092632c34c5b5212de2cd3b2b41644a97d062124ac87904bab20c82790f0b43e8b313629cc513125a13e6589687d1e61c4bb0792cc2745998a31c32c598710972144787712607b0fa4988b8ee32c4289e0fa24c6b2d4f10b3a6a60424c9508205a8b8ef24209510a1051f17120e58c6991f0f24853b1354b4c71211452ca26c491de4b4bb18a494e901d13618c3787d20e21c4ed2f0951e445c4f8830f2a28418c710a28a3c8f12ccd9) (br 107 (br 108 (k 4 9 0x21c4f44989b10ea9832a820ba52c4786742cac92f) (br 128 (k 6 13 0x2423292f2161dc9a83292f2365b845c4994127ea588b90d236979213144349093f10f2360643e90b25c9888587d2a44fcb98cb2362765491716c20c318731523b820c770e64f96a0e627c9d89b1e624c95) (k 8 16 0x3e8430ce0f4a092f13a2dc4f8f30530ce628b696a28a45cb187ba864cc22c3789d12e1f41bc3f8971cc47aa63cc3149f8f72da4845b43e83ea4a25c7b8424c4a2a820f225c4e8568bb3dc1045389718a90a161e64f99620e26c878484a08f722ca989b0b713e2823dc8b1362992f4cc2d4908a793328223cb719625c978773cca1a7628a2743c88720e4847b89b93b2a614ea58a28bb2da0b43ca2e4547baca18a5b4a2a825649885b87927e21e62a5e0d62b49f24c4bca084108394124ca78cb1c40fa4bc3b8cb70443c97a92b888789322a45c4d94e2962547791712f43c8d8909e625e5496e09524c658484274930fa2292f2a4bb02d12e4c44f8a909990716d3b11b2a612e1ed21152594cb2d4f1))) (k 8 17 0x1012964dc8391625e8787b07b25c3649184d10a1f45150f0960f4a384331c27c4a8c707b25e18e17843a0203e43c9b85b0ee7995226e434178f3274b31060f60844b8908d30f6808e90731d236434d0f13a18a4198e5388789710f0aa4e8419d20f47b9012dc16c4292305a2c654c9187941c5993304510a24c514598a09152424e8790ca169d22422a5012b41844987b08725e178a4935404798478431252fa4285b12646cbb14908f27616c7d08a6384289321e29c4183ccb31de454f10c71765244eca4b1a5493a26627e4d4ac90f24642ce92021d220c932b531))))))))
theorem closedC3 : ClosedState 238 rootC3 :=
  (br 76 closedC3_1 closedC3_2)

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 hF
  have hn : ¬ Goal 238 c := by
    rintro ⟨b, a, d, hd, hlt, h⟩
    have had : a < 238 ∧ d < 238 := by cases b <;> simp at hlt <;> omega
    exact hav b ⟨a, had.1⟩ ⟨d, had.2⟩ hd hlt fun t ht => h ⟨t, by cases b <;> simp at ht <;> omega⟩ ht
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = false := hFq (88, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h136 : c 136 = false := hFq (136, false) (by simp)
    have h148 : c 148 = true := hFq (148, true) (by simp)
    have h109 : c 109 = true := hFq (109, true) (by simp)
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h148) h109)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h130) h136)
    exact closedC1 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = false := hFq (88, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h136 : c 136 = false := hFq (136, false) (by simp)
    have h148 : c 148 = true := hFq (148, true) (by simp)
    have h109 : c 109 = false := hFq (109, false) (by simp)
    have h115 : c 115 = true := hFq (115, true) (by simp)
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h148) h115)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h130) h136) h109)
    exact closedC2 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = false := hFq (88, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h136 : c 136 = false := hFq (136, false) (by simp)
    have h148 : c 148 = true := hFq (148, true) (by simp)
    have h109 : c 109 = false := hFq (109, false) (by simp)
    have h115 : c 115 = false := hFq (115, false) (by simp)
    have h103 : c 103 = true := hFq (103, true) (by simp)
    have f1 : Fact 238 c true 0 rootC3.1 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h148) h103)
    have f2 : Fact 238 c false 0 rootC3.2 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h130) h136) h109) h115)
    exact closedC3 c hn f1 f2

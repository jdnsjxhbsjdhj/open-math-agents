import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3.R1.H2`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 88), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 103)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 109))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 121), rootC1.2) :=
(br 119
(br 97
(br 92 (k 7 13 0x12b15b09e51d3b1421a64e4c08e518a47c48a1e18a61c9595b20a28e1f4ad881284978688e547ca310f2524fc3c8a30bb13a2b448a3e2849d91e55c3945092711f24e43c978ad1365194e22658c47c5cc8f93a8788f27655cb7) (br 134 (k 6 11 0x1311a64fcbe9474a44c85387725245c262a79212dcaf0d318a51c1ec6091315e4e4488d314e87a7627e4c4908a3aea1a6544a593f1466295516a59511) (br 64 (k 7 13 0x609531a22424545da2243c50c4aa6222a2d46088f146274a98cd1614c4792fa25e4942d45d87f2544949b11116a478a312122221e49c569552763145a8d2495615644c44fc608bb146a78c291527a5b4ac8bb254628698312de6041e92708f2ec21c0d92528ca10309276445da3e21e184938474ed29) (k 8 19 0x1ca2d454c9891108652c7f0572be15447c2a8572229c8691ca5d85b87292758454c4c95913b2f65848793f4c42a68b88727e299274f427a9391711f13134e44c9d9394448baa63b95e21e51c2bd27079222b094623e5ccb08ad13623e9894f1424ec4c49593f12721e8f93b3041dc8b96f14e59462847d2712caf0872dc26cb28ad1422dc1fd8b11f11a4c49387f2bcbb1112762849888711f1364c47f0d32624fc2551f2766082988b8ee29c43c7b0fe07f3124a8965785796e15e49c49c770d6284728b71170ee2849b2ec570b723e4ecc987709649c28649caf2ec4191e28d292ae23e4ac898af0d327643c4ac5952923e484688fa438b29612a650c9492b45c47c2689d91f2ca2d84a87d0a26148b8a134c444a311123e344988348a10ea5d8a323c5f49482c8452aa2724a8b54447f51c4c49291f08f2ec11707610d3d23caf09586b2262bc8f8fa26ca32dc9d))))
(br 105
(br 102 (k 6 15 0x47d0f2ae4ec4cc8a93113b304b2a1a22e4ec828869153048f8d10f222a5648793721a9890218223e1e4aba624851b0bb13b2de8f96b23645c869592ca454a88a11651a24388f85924222a989052bcb9) (k 8 18 0x9f8972ba4e494882a424cc9789992943429d0f24a0ae4341384985d1dc3648893e26e4bc9709d12a3941751b242414d11322222548a8538fa434829821b249482911182394914c44ac9290f23e29c29c248772ae6289700d9262de1dc4923622e61cb38932ec4e82591b126454999b2a784e91b10d2b2ab89311b25d312bc51c6c93325e11656cae90d24215b4a43e9214cc4cd1f2728a85792106d434998aea1e728b08af14e4cc9791f0a66289c87d25650c554a68d147ca38438a71322bc4e96d12b51ca691f2aa315110af2528789793714e1652a256d2925e4cc538da274629554353b0871ca4144448695727617421c930a24d828c4c85d17750c971050fa454a710e51d2b10510e174d14c4136508691024ec09a4e4279153148292609e1b4988532364ac1ec2992b10e50d17266578bb53cb9))
(br 104
(k 7 15 0x11658c4e92125e46c46cac90f2424152705aa3627446c828fa8988b8879312424144991e2a247c6c9312048d99a27245cbe84f897444ab88992110213a989ca13e4844dd11414b91391321e44b887a7628c55ca59611764ac4091724628c878989211528d99a2625848d96520a898a395126626cb88692ae4ec48c8f95b28e52c444a589328d052ca20a4e4e52e4b7)
(br 98 (br 89 (k 5 10 0x8789114650428c438934a40bc8991b0fa0ec9e8c10a64ed11) (k 8 16 0xba4f91f27624e284aca7e22a8788b87909e4ec539262de224a88f635213e8b90f22204f306445590d2276284a720c29c144b793d13e4149d91f49c998f6248a315921e4fc9987716f2ce9d8a71332262769498227e48d114340ecb595714e49cb48278770f6284b384915207b11624a4e4cc1da5244c13c2490d22688a360a61ec538939462564542393324607e15c438690f25343da2e29c930a712c1ec728238a30f64490d1744ac2991b2861ec43ca1a2e29c1ed3b08714e175274a41ecab8a723e664958ac91f13c0e24987b15b28c4a49fab28aa225c843c8d91111b2464587715c4e48d91111b22c4909c90d26622ca088721e94a7622a4e5131370624e418ca38270363e8931421e424d5923e44c4ac919172361b48f8a11027289188723e4ac508a6895a7226622d5910e4ed2911329e6649590d276285112bcb905f0d643c448958891651b4359461461f49911b146a0881334b7)) (br 108 (br 83 (k 4 8 0x3945185d03b92a4548d9821722543e8872cc9288f) (br 93 (k 8 20 0x1431ca594a091f25e03a5c48a89e85d164cd11312e51ca88e51252ba3944bac29884695d1ca28651c99ade9388791f24a11658ca899a49d3713126e5449289e93724e28254c9293d19a244518bab584549e98f1dc9b92615e8b8579410ae0f48b9374451b1172de46c54c8da664bc9b84b91b4947284787f07f0f44f84a9370fa6088b1caac847c8da4a27ca78e55448890228e1fc0d89f2a64bc9993712e23663cac94721e9385bcbd84927a46c5094145cc393111e47c4b94326659c3564a96712e234508508920ee478a784931247c8d8969395e948c297127212e2bc3885799a24c5188f08b9471b4318810d623c25cb994f56c8d08d066334b982f1463e8ad4542048d91f394b9) (k 8 20 0x2a42e89b12630e59c4590f2ae25c8b94b2a647c584aaa7a534a889d89ea82545252044c4a0a6e10243c5183a9252ca1748f46c1b43d92723648c8f91327227247d552222722844887b11627c2a84f8fa8a9722362264ecc29512221d48113a0a200a4b93607e4c4139731363e9820da5c48885085306922c25c9192726c2844f88b0f64e49583d88b14c7d18724e44c98829ab646a2a2b22ba8791f08f10e1b4aca2e22ce504d83b2620b5150921d4124d69512629283a91709724e45cc2845a4a1d45d126478369313320aaaa9510b2574a69712e4cd12a0f60972ce8a8e526c26c2a84a89b2ba4c4e512445c1d84d9135bc1ec2493149d1b304af))) (br 102 (br 89 (k 6 11 0x15128227245c8d9234549290511559423c5b9232424f487a761822724853d1722b51f04587f12e989412422b4a1) (k 8 17 0x2564949192112328256492a7626e8f89b892a765945c8ad52c44c16c5c84d2564f53b1312a64dd1f0a994d2b250492b164349d89b4cc49489a964b826d3135613cad921113282494989152ca4991f46c1d4c193b09e2b224c8fa2a4944ed3943c57c9c96512b26e43c988c12368f94616122a4348b11f26e56486aa246c2369088da3e434c113d2ae12647d391369882e9052425d48d9310892424c48f2e4bb09316e564929430b726691892a762822a4ac975246124504ac951495311211125f4c12ca0f648c5b89309714145c2c8a922445cb887117116e2ca7a22e4d8a693327627282ac22768689d9052ee48c8989da1e2b29f92723e1265d53d4c48f03b0ea534bc8550a924a5043c9230aa1d4a6a624851b11f2b65445cc9991f2c22565844acb082ab290d16f22e1261b5432a24cc9f87d48498a2a1310f21f43888724c5b89883c96e5f43892713d052e4af)) (k 8 17 0x26e4844ea4e08e2443488d12e98898a3e23e564454899694c51114726e9484dc4f8972c29891714e49c3e8ab91312e2de9d91724e4d96625620a9984f2c61ca434b28a743c12a4a472888a2aaca62262274a39232360a9146455412b24ec7d44cb70e50da2460f22e8770da5388d1850a21b49509529e3e83892734a30a8293b22227e8791714f2a64449d93f21e4153d0e520a989360fa1dc4d86d09e2344c8971ec1049885f0e22223e8692ec574a995b29e1549596d1111fc368ae84d0e22242296d5944fc549812662224fd4f0232862429194149d050a78d294d2c243d17176574a89215648f9ca2229889222a1fcae8a927e22a1252907622a9588aa6609747c5491544c5548a8ae84b0ba2548aa5293894849094a2a1da628d8988b70772864fca085b97144c5042e9294c51512907d26229a484448bb0cc572542651109922a4ccb5434af)))))))
(br 91
(br 135
(br 114 (k 7 14 0x12d24e2de5389318a644cc8870ad06929a51c868a3a764944f14e61829cc32e45789695927612613c9d95d2e43b8af34c4a44990d15e3d49b8a68b92a251c434a88b9564949860c22bcd34c421a9886115247c5c91723649cd1) (br 104 (k 6 13 0x1325645a8ae88f0bb22e46d370c27a84a9864ec254b293b16a968b9030d2d1164ec8f1a62aa868b94e446c46c9698626c5c89693b17246cf55445649c8b91521ea46c4aae243531) (k 8 25 0x21c6184fa7655c9b91b25a0c51329e8c32762a4f127211e3049e92523e26c628b94a423c698cb15e554af94b24a3c434c659253344dcb91591960810fe23c4e9590d232c954f4b28b3050a8e534b28c503f88f2ec308b34a52d09d08226c598f14e446c4e9691812b29688f1524542d46289d22a23c88a723c4af26e27234c8d91533431457972a78968b3182554928f11371425c89b15e3356315929a52c3146089b28e52c658af4f45c86293d1962bcb589d11e29c5c9654e4aa9251570af2b24a5393c52715929a7aa2e4cc9889993b24a29a454a79332769c92d03e95907719630462a765782bd1516a3142ec4e8a30fe2089b1151020d4628b55849298611a15e6289b186274929729488d84c8a92523b8ac9365d4b086989b12a5f44e8ad89b624dd9a913935253ccca8e29e1dc4da5231e584ab8cb18f15255c695651512930232c3b92d15e26d254c50d)))
(br 147
(br 104 (k 7 17 0x264b38792ea6692b13e25a5bc9b1ea12e1ea25ca69591965554720242c8289ca3e12d24240517069176859055844f480872a169b91e26e1d4899612aa6242496919915550496a024c48290214209b3952d29a3d48f89e96f2e682a3623e5549c8a31ea4c4b9) (br 114 (k 6 15 0x12e2c659c4195e46c8290b27629e8f8a712927647d212622e447cac89714e26442c9b9312ae15c8d85f12e4ec9b1ea09e4149091f262579822c215cac861a3e2e49d8af28215e5845c8a14e4c5) (br 149 (k 5 8 0x989212022a44042ba6e0570cd5048aa0229a98a3615e1669c8a31323045493a0c34842848f8694c4b9) (br 139 (k 8 18 0xcb1ea16630c4d98219642c60a9a59415e658c08f52e658d2123c2847a92d121274b29390cb27a594a794b28e534a091eb0851c4394f2825944a92513622c62a5a2846686284d1362de08a628954e4a695e788af8af0c129a314669e222a2ca5b43e85519a2a4b98c55050146c3c4368bb1420fe104418772bc48ca584f8bb1022756f21651ccb03f94232c1861867895d4e4af22a504c50bc9862b20b4af22a6085a8b488f574a39412ca30432ca096528eb0a0212e2ec4384e86d102584a59862846584784fade5945a86191b1165047f1412ca5d8b689d09e5046296516ab395e24229651c5392a7aa7a948aa92528e3d4b9) (k 7 14 0x5349b8789371372b24a47889493b27a458b347c4790e1332625cc9e9412744f52907f11647c55c773c4af1ea2764f4479870fe11f274b38ac8ad5f44d87715913a504a694b4a49513912e4ec5084f1363c4478772ccc30f50aa17c8f82a933176478b91e22024546587888f0d23f83f90529a8f8f522c4cc5c91527a5045486d2bccd0951162749d8ac94d2528f882915266534a095e3d4c1)))))
(br 139
(br 137 (k 7 19 0x20259ca784790b13e9684789d4f48f88f9674e41ea5944e95e5fc908a68c52169695f23e12a1e436897166274458b92a64353928e272254584814f55726e2ae574a694730a5845a836a5a2a47892527223c4e8458cd18a1e44385f15323c4e89b2bc5c8b358c2c6274c391e4dc4f8af8a788f24242c4f947504ab91625d4b) (br 122 (k 7 16 0x28e2248a9592ba47c409572965844e88a8811323344b8b913a2bc8f8c48951022753d4ac5a4af8b9132564b1a6e32a5c4968a92b24dc5ca4215e4942b2aa96329e4955326e58422c4b8619322bc9d045a9657c4e9992c640a8211e1151ca1dda70aaa797f07f0ee284b789b12e5fc4e88f2ec8f83a83f9ca092454772bc086458a91262043b96f13e23c4189096f152534af32d29) (br 92 (k 6 10 0x22aa78a788719a3689d11121623c4f91f22c4dc9c847ab227c9714d2c622c8a91f15308624cab94f23eac88699a34caf) (br 102 (k 7 17 0x26e18a454959691524dd4107927a46c4349944447cf10bb29634cb8a722221d47894108f1e29c91b13921a344ba91f18a2d48a9551e24c86892128254ada17623ca58d321a2de10257cca8f148462a824f42ea485111963148fa6e15e5bd255642245488115b22290845a4a11f0ee54ca391129e55c368b3132788a929634d39062a825d49091f4dd63) (br 97 (br 172 (k 7 13 0xb53425d4af86d21a2be4789487d10e1dccf9392ae124479360811762d436a52434438f10f12aa4f49283b23e4c9a61a22aebf88f04916623d1f25c4b4ad95312e2641a45d85d0ea58c21c909ca08614c3c8331dc8f12d2824950d1e255caf) (k 8 18 0x408d12c24347889d2ae28427234480ade55d1f191296594a08d304f11e13a13d811b731ea58f14b42ae4b4348991fd2b46c4e43e8531152724197b0e522a4784689d0ea13c1d883142454ae8ae87723e4550134cab88a92b25a8d84c9393c4af1011e207f0da3c52d1422b68f83b8511ca234b28752ba454af4a4394509932965bc888788394b48f89b0fe9c97614f23e1fd3912d23e23e4b44eb163c45088f13694854ca3a3e252444468a124247ca38792041f4438a127429c439e26981f88f15b63c28e314408e51765b4689571e296a9e57d1b19134e234c19530872f62849d0fa1ca47cb087723c788b68f1222594a695b4b45544e44105e494b08249252c2252cf84d0fe3c4772b6a095eb1897)) (k 7 16 0x2ba2244686d05a4541fc498b522a8d83f8771ca0fc284298e509e9691b106248b99790b210e1fca12742d4aa87707e55cb09152ba256504ab9154342ec95a368088091f1592024a53922a788948f115b2ae15448d1525646d4108325a2ca2d416a3655c8aa7a6085353922a55c3c49493d5740b51b11f1e20444f82d22c574448550891b43c87d1ca4d8933142ec4685509e17c3c8698ee22c5484f8771150a49d32c0fa4a9410ea5bc8f))))))
(br 143 (br 114 (k 6 14 0x25a25658d1b14625c5748d9722b653ca38a33d44f4af08d13a25c579760af4ec7aa422a2264d11521021e49b9291762a425aa69691762a494a3698939) (br 104 (k 7 17 0x4b9314cc829572263d42224b89b93d2424b4692625c44c8a91372425a4ab94725a5446247d262899051312562429e8a93342643c8a311a25cc346c21caa8b50f24144444b9052024b4890cd1ea12ad086d26619a1f44a92d26255455cf54dd592043342a88918625c2a246c54abe4b4bb3064cc8f1212b23344ecce9710974c5052a25944849d9ea4e4b9) (k 8 16 0x9495313a27c5193313d32c6089d94d2b2414298cb11e988448af1524544e8ac8890fa57c4e4a693b2ae274af32d131331113c4479152ae46c2de28d3b1554dc988aa9595348890520442c4ed052365499a0a646c6f48a8d334e15c8d8c12ae3b8ad13b094a7a5a8ad196409861a620a34c8b0931024ecb795a30c4f9720cd27a30c5ca224a49d9ea2422724e89493b2424c49513b3046285787d12a2a4a3854902274f510e13a15cab85bc4c8fe1065789746c53c3c83087d4a48130c46c9c99a1024a4b78af13e6cc53c618c513e4e5712e52b07f14e24c8986187f2745c88b18a3c4668a926e1862747a8b926e4e41263353d29a4dd1b2764b89e93727627c9c88717219a2e52b28cb3))) (k 8 16 0x10d1ca4ec4148590d1572d22a4445394accd09b2361b4574869463c44e8d30d1394b90a32964c4548e527a4b4a09293d4444b1aa619a3d4a58b1aa62cc444a58d323654c59b3e1825747286896b1ca8d8d304f4ac59aae1a22549d93317234c46c669662ed6f051126274728869a61ac5c8b314e1ca30489946af8be25c08b10b046689463c44e97225c28c6888b12e42cf509744c6993e236504499112762167a8b90bb1362d4a992120a31e2ec3b9263d44853b33444c8689099a28229c6693309e4596f32c8f0892a63448283b9632b64f4439014845a49c8590ee21c4e48894153d2b08d94b272236438cd262868ab8bb12e2aa988cd54c3349e88712a4052144c7288d8345512165052b1ca2a45042b8b793d2a6b4959152909293d47f)))))
(br 87
(br 97 (br 136 (k 8 17 0x46c5d90114119a5b49c94f27a46c53d2b4544f44694125630a53ca687d4a4f50913142450d16a0e23145d8a13064e41fc4188d10e948948948aa564530992720e623c418d393f11ac4a521b25051312935259c47ab29e84851b21a24229d291dc0b21c4c8a7a2864f5590ba5044c9ea0fe60c7a9db4ac9511b1572a65553d12927a7a84e81dade29a274b7a7e2de554abb562ba5bcaa93d2628da56252484aa88988f0e69e9591294e44e52b13f18a3d49595b129226484ac99f2aa25234c4895511e9eaa63ba2e8f8a31792724a50f) (k 8 15 0x11f1e2394434a88f11ca4c89c87336423c6289092d2725948a9e219a1243887516125c3689914e2e9290979271dc7a8e892123e4f47449091e40494a2e4a82f96724a4848783d8770950ee4851721e12c8f12727e53d29394314b994f07729e21c699761fcb78a71152024a51705d2ca3c4a8a1e86ab22364f44e9592722c64fd290949ea4c4af8a98ba5cd2b09d27a5bc46ca09152025bd2b49c8784e58514e50c55c938a743c53ca9ab244c2e9ca3c56b)) (br 101 (br 134 (k 5 8 0x24a4b4948988a72f2534788b39572e650c78ab245d0f) (br 139 (k 8 17 0xd923e334b28504909b5254418ba2345084b4a0921272b793f14234d1105da46202548772b64fc1d4388f50891ea48ca95bc3d4459610e21342a91f0ea4549c9252420ea4847a91f1591169f96f4455323c22a67d3f19316a968b790f25a5cca91150270ae1dc73152b583b89cb1243c3d91508f0ae4545b42b93e1ed6f28623e0ac3994316f2ee8aa7e888199410ae6cc504a188f4fc458bb48c0e6b592313e1dc458a916f2465052128645406c4f88f15248d3f3d42a45d96128629c2865389f2de2a40316709c6bcbd9692ce4b4b794127e0ee2344188f15227a564228aa5cd4f175274a460c2ec2185322623c3d85712ab78438270ee0a693a52252254898f513f2264e4d94449d) (k 7 15 0xbc94ade1124f43c84907248c4e8b6a5225293a3e43c998948f511e47c47c2710f2ce56c809232263b95255c50c5acbe9892baa08ac9611236d5291432c24fcb787313a312174a0a7a8985851527a2a44f839096555010892c24a44a56b4144fc9392d2725347892924a14ecf90515724e4a53d47d21))) (br 105 (k 8 18 0x498b54ac9f89715905d53c3c4a7a562ec4e89727c25c5d9ca0a626c9289f8870935749594128654d3b29e4c425c5d96f14e27c2e92d29e3c56517329ead8448cd29e9984fa0a12a53d1b4bc4444384389314e2e4254499252ae29d3143429c5c82907e3649883d95914636498aba72a1e0662d4418692ce1762486c9734e44e4aa96529a4b4f10c51765bc434969e25045ecc995716ab98298f11226c8438489e2264395648084c8c52025046c92612621c15c3d887106244398d95644946d22a0e4789212e48881744b8491324947890d2363b8b933517) (br 102 (k 6 12 0xac93d12e4c4438f12722e45345ca4e50447c6c92509b3c4498bc91146c26c48d4324e5c88891b14226c234871dd17125272266494918a11269788a93143d0d) (k 8 20 0x926242e9232825948a82a8d2164488968949231e2ae93e2822b29683925e1f8348891361cc9315907512a9181983f0a68da4e28223e789612028988d9432827a88b92f11746c938ac94d27a5048aa529080430e650d2748c49a522464c4a9a0a44ce509711217c498570893940fa8989145c2a4b29552263c50f43407614cb7a522de44cf10fa0532543482f0ea1c40cc299252a43b91e2e40221fc3a8b194324e8a8973069491b08d0fe788b95ac3d44384a84923c788b91155ac3911b1720bc4545c89522c9288a9251523c4cb89514c2344a91e49843d292de3c4198530ea13e244498870f4468a08b78711e29c8fa22a1d44591e32a50ca096544c5ca2228210e8d9391e2918938278491ea1dc952d655c5c8390b911e499230439725849389311e89905394d9)))))
(br 83
(br 101 (k 7 14 0x5348090526e4a421c7a8f12d44a4c10a90a923c3c83c87a952278771cc5842e92920257c829161e22a46088b15a4dc9e9311868f852c2f94743c889572824849484586913e4049690f11e2721cd6f252938cc9751ea304c345c6990d) (br 105 (k 7 17 0x46cc32e61749e97b2722d44588908295a0fc2485d2e42b45f488a3651c9485c4be91620a94877186254b7a763c52b12b33630cc296f1b24f4b196d26e46c30ca3a624e4e513e2761722244c95d06a28c569261dc46c9d82e9726c84084f1461744b4ac986988988892b22e44b4c34350f09292d25e50d291e243455c7723e24a5fc868772be2528791f58c26c4883f2ca3c4348d9222454136b48731744c84d88b33a265632e517) (k 8 19 0x22c8ba5622e7a89b8e50824ac8d90113721e4ac40a6213e43c5348b95f079132cf88bac60dc93a367a9291e2434c109910e28c49cb93144a4c79110978b9252254f50eeac86097f1e24e49592f55c484948d915f11eb192f46c236728a11b20fc908909e22e463c1b240a2e1829088b8871424845685e3984b49e88d22a574959b22564c4ae8c12028d9290392864ac259e24847f11b1ca3c49081d4e52ba4ec509210bc5691e938958ac92755c254948d909548429a4097d3943954746c3951747c494888a396524a554b09574b412a1049c9293645c8f11429385092d2224a563095172444f51552864eca39252a212d24eb089511a5f48f17246c364a38b92369884c89511a09e5943991f15a4ec4d4a4e512d1ca1fd0d43c23e938948591322e41c8d927651ca89310f543ca59ca4e486946618b5)))
(br 79
(br 105 (k 5 12 0xba24c888772724549988709b8955548a92512510e488e54c4b389f92b13a494828e51968f917) (br 101 (k 7 15 0x1ea574948232ce44c9d90d10d22659c6893b0888a90f6689ea3b9270478f113a9381763444596d2052721c4c453c5313754c549210f12249147c4449489d12612d53db730e67c1d49295d242b795f27e2044948a91143c4044048a83a94d2049d0f510e1b21e91e13943d6f08118a254548c14a5271270871ea244af860ade2465bc9c90149cbb44d17) (k 8 17 0x43c9b89b0a61ea8b85c9132c617223c7289d49c2e449c9697d2725190d0fe25c49c4b90227488a1e0f21543e8b91391726ca2e6882548290227486849cb190f45c9095314624e48c17c99274f52521e249c3d5170ae4d9821ca3045c85c83b21e3c486946628448b30b32444dc3f97b12e5bc728a93644c44e921202444275132662e44444b88713a2e49684bb5e279a213a2022b89089d2227a84092d2b2938908f52ca42cb91151ca50c3942e94d53c688bd9632ba45424c92937504918b912322a949ea2b25dca192312317272852d252462852d49cd909109b2529384d89d166224f5305171531ea45c9383044b4a691527a254f52222e5172626c8ca9272264e43d451a622e48688b8b92fa11e544899391724c5831162e89888b13a1d4a88b52042621c92d444d143cbb)))
(br 98
(k 0 0 0x0)
(br 130
(k 0 0 0x0)
(br 75
(br 135 (br 93 (k 6 15 0x10e22a1292d44c4bc9e89b27221c218888f12ea6188b1721824a4baa4e22246c4489d172454939253d51726209651c2d4449654b43344e8b94e43d44589d19a46c5ca22272989a209119a9c8891724a50d) (k 8 17 0x7f2260f22586311b21a3949111b2b245c729ea11154c9293703f22e1548f1252ca114f1236434cd05d1ea274584989251ea46ccd2e42e4ab90d25a2043d45c98522e46c96a226884bc9487f34e4e48fab24b48d88f8f111e2524452d1832ce5dd611bf26d530b309516a25a3c93f0d922215c2c9829e89b0412722e47889ca9a594204178472ce5952949c494a593f2861cc97895172444f545c5849392509912a3992f1660f62de54c5992f12a5353d136478b908f1364ec7a96113a2e4b2aa20a3902274398f22e48da6212a49c51d3114724e4fd2d27647d293942a647d5124e274b091b2ca11e3d4a891b2c2274b2a5a23e5948b8f52368882657b27e1cd3104a8831324789d1729c9a21392845987f05725e4a44a52d08117246c599424d8d1434c3)) (br 105 (k 6 13 0x2824e447c3b90d0ba2047513d2728a8689251672a650c928f13644d9110ee24a8f85049790d14d5d4aa8811d44f49c90d4549299a28e55cb28d91ca24a264668552aa55d2f11524a17cb988a9023451f2e559) (br 93 (k 7 13 0x50d2721a2023d49496b2b654d1b26e19a236494c316b49c898305131261accf8634dd6f0ee29a2d41dc969125c46c98f1724a43c4868569b21863444d9274b559066a2621c934bc3d4948911e22424bcb90f126e3d44e8b944c4b4a991326e1ac5990e10211c3b8b930d1f1590fe26c6c8430ea23449c3f1ab0ea4a49389495b2a68d93713912d564928a5a520d62ccd915b28e49c898530fc3345b5bc33450a5e2b86187728e19ab791b3c48f) (br 97 (br 143 (k 5 7 0x1cc56468aa62da564b29390e69483999328e32a20ca99472744bc9c92b2e557) (k 8 17 0xb31061746698b07321aac890a261e24e4ac87309d3d42d43993948495aae1028d856d470e64ac809152862522d2564b09294b52712924e504a999146d7f0ee13a1e4344889325d4334ac84095525a5b4889ea345ab10619a2d4888d130a1f81f9412a656d1b1550432525d478ae6938688832421a24843b9110aa0a89692127a444f51251723c4aa9611425344b4baa9650d270f12b68db1e1a258418cc790d1a25851b28654cadafe478a097b14252c59489891172584b8a4a46cab878a5a4a444cb29ea14d29620490a4e3d58f1570f12822c2859211212ca0e55b21a4a420c398810ea49c94a7ac989099aac84a89b10d17caa94319a242252ac99f132334f50b52a62449094d2ca504a3a26252bba229f87893d20263cb88791b23d45c9290b92864a43b95329a5049c8d127a24e1b29e86c9a24952d13f11e2e44845d3d42e5575652f)) (k 7 16 0x21a23c4088a90d564898f124a2222344090d1131754443b91ea58ba9652aa15478aae2427a8508f549c8d83c4cd25246c3344d87749c504f50551362ee26c93a7e136a98f119a4bc9b92911c26c4988d9eab290d30447c4443c9ea2562b23344e9ea4448a9b25c8ab9552da26c4e91b2ea49c2a8391262e4364ad91f3d4d1)))))
(br 97 (k 8 16 0xbe8d925a5944a90d0a31763c4810bb13a2d4518734444441f8571112c68f89d1461ac13c86976c384e49894f0624e8470570862746693f09e4c4318fe2224f49c9312be5d8a30d12ca25465a1a2be2742b8b50fe28ce551c10226c5d4bb1ca968418571323348a96505e344d919628e2ec2d40f46c8861b264c7f17b1cc344bb4b48da9e28e584928a11290e696ac60954b4668bb172584a194d22a494889ea8b8508cb1664e42b4950afa8e2b21788710226c614bd9314b44a51f394584988b91462aa1c81caca6889491f5f527) (k 8 17 0x1362b65d49c8f10935dc9b8a30fe57c4dc3f87727257d5324e27a5d49c9110b62e478a2e434cd18324e0ea25822c548cd12c7b0ad1324349c8a90e45c49c90d5f44084584f1ea56d1134457c494548b914f28e93a2e11146c489151022cc9c90d262668939110acaba9890d0cd4e4172a98cd16645c9c92760c26e51c8d88fae222246d173d446c8693933445c7a972279a25d89d8af8910b63c49693911324a4e47888ea39372521e25dcd38f510657cb31152b22a49d9371e253494a1a222574669a249c26e3985f2220574dc8699a2729392945ccb))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1 (Nat.shiftLeft 1 133), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2) :=
(br 97
(br 131
(br 104 (k 6 12 0x7524e2b4434a092f15a584a30270d22b48f89d12a5d8ac8a1a5a48cbd9350ad0d23646113a1b29393f14121a4848a93524e22a504ad28c8f10d24e48420c9397223cb7) (br 74 (k 7 16 0x25a4fcb892b16ab78831a621a34d590931ea608b992f1264b48f927096ac624c1f8ad24e4384b51728649c8693523c6dc8b8608bb49c9a8b5047ac62b44983f0bb49c871cc5388694f1ea4d49394313b29a2ed2b25c57c47c96ac64fc22a5395a4acd34a449caa9512563044e90522a5044ad2912725232c870bb29a4544552912954455c55c8a9412524ba2e479b207334c9911727e3644b92b27649c4d45d91e244e9) (k 8 15 0x8a5542e96f12b0aa3c54d2c24d43c87512512d0c61a63c9435842b45d8751264b4f156425a4f4bb0b74ac5ec9393f4d44ac9fa2a315290bb14249c8a92d256314929721612824ad2d14d22a6c8c12424a45348a9412424a4a313b25a5044c8919252566c891a52b182652d1465e46585194d13b4b4399b2274908a788f16125a4fc9092928d632569381b2aa94d282979290cd4acd31292464845b87724e24c61cb78cd29e49d2f092915364608a112626a4949192725e3b91e5da1a1222b46088f8271dc8689492b25e19a388948932ae4c90e24253c8a96e17236416a478ee4344ec8692d1a645459c4988155c47c56c3a87111e3ba423a55510d2764d4608b51d224a504789bb26a3a48f29e47d472564b8608932523d46c8c98d94bc4ad1f0770e625a2e4ad13a3c48690e1264bc7a890a3e5b8949211474b4608789352de0f53652d25228e21d631dc8f2ed17)))
(br 91
(br 135 (k 7 17 0x1bc9487f19a09e1fc6689d4acae80ed291322ccc783140d2575a907a2489d4a44ca564a8094289512de8f8a79262cca595924e5ec5ed2d15910223c49c9d404e505aae6254978b315d26a2e65654b24a4bcb792b24c6592d0cb2562cc4e8b1a525bd0145c2844687f1461321fc4383c8ad34c4188d2e45648f34453c8a92903f93a5546683c89d2768b8c12ccf1) (br 143 (k 7 16 0x808790522c656ca782945c9385187f1dc5bcae81e87920c5186d12e958c5166242394a589883d32658c53cd4963234a586d1425d85aa4e2cc64ca59271664b8920ea4847296f22e1ca3c83f92d0da52c93a522644a49386f2cc9d12924e1dc4c8a78a5a524f47a8b325c8f079142274a592716614b242729471ea0f555c599274ac970e528cb9) (br 139 (k 8 15 0xe50b54b4484a79011361ea53c9d1d21d2b08a392d166788748f513a3c4b92560951663944191e16cb38298fe4ac3c44385b1064ad4f49c16c3492f11e5044e90d1271266dc7a8a789324ea0a5229e748b088f0833a44e90d5545845a89d1724354752c9704ea6a4f49584192b0f1256ab894a964b96f1012e64eca589e10625a344e527a4ac56a5e24252c2047887716a2755722658c6445c9212524345aa5a3f9a624a62c9789093a1824044eac21424d47a9e20b092e478f116a0f53c4595648689a94b16a58c4784a8830fe274729ea49c9792d4a4bb) (k 8 15 0x12b2f653c3c93a3a45bc749932225c8f114f1ea1d4bd87a886aaa44450966a58a78f10f1564868958958b50aa8896725a948e92ec4845647a89d3944b4bb17259c9594627a34456840b1a25a274e528e444172284ba8f1484b7886a4a44453c68868a8ebd89e1723c4868568cd2760ed6f59c4445753b29e2ba5bd5719a959a618f2ce504988f11824ac68a5a2cc4a45a96715a3443b8cd32c1ca4785b29e25abd96708f10659c5094f2cc1fd2b25c55c47897896a1a21a13ace2749597626a484a792b12b12b4ec3452d5bc3f9a728d27))))
(br 83 (k 8 15 0x5984c8ad1cc25a1dc733944344c89509b12a3f9820ba4f4788e918226c554d193b1429f92e21a668ac86f0fe70c978948958c11cd0d28c2cc518951ca2b48f0e527632c4ecab8cb11e608488cd10d18233447a4e3f8748c10ba1ca2e52725225226c7a8b952c3047492927a07e172245352b2ab94328e9f87a8691e22848f25c1542e8b908e16c2f8789a70fc9d92921a21a3349da5e69a2e1a649cb193b25a32c7a8b90949252566092f19a598888d32b24c49d99119649c398972545184993b3024ac928489810b655cb192709223d011ea72a1e27a5ac9793b1a721e4acc10e52566981e44c8a596356c4088f394939461466592308baaa494628f513b34e4ac4b8f524e728b32e51f) (br 135 (k 8 19 0x17b0d257c4c84c89d1a24a89113f3942e4c094b252598f1039a7e2547285c8e52fa599011e2ab85a8f10688ad2ba4bca793d24a09c318e55ec4751c2b43644a87f1965996106c9665ece513534478a4e2ea62c688991764549796f1611329292d16f4045545a8bb2c65a4364aaa2a2aa24493966788654c0a7a4b4928409362e632c4a92545456a528b8b483c92725e4acd90e22746090127a4949689789325a9488095924a4f44d9110f110227e4b480a2e1d44ac8088a8792b25449d9e2b88ba3720f4990270de0fcc103689b13a5c9294bc09c1e87f24e4bc4bc9d97723e23eab8aba5a9f86c93f13a1cca59152aa4949e92d2024a51723cb314625e2c22e49da5a49458462c5852524e2cc97a6a4b42de4b47511a0bc8f13625a608995642744ca020d211c4ed4f13514669c4993b27a95a527281d44789891109b1823957d3649d15129a26c9e9591822deb594f22a23d2925497) (br 161 (k 6 10 0x364b38a112624a978c50aca9e26d0d18f5841fc5c8e50b91e24849d92523c4aaae1d255caa8910e92ae2459319a2853f) (br 71 (k 8 14 0x7512a1dca582cc419e22d4a08e95543a453c3bac23d453c13a527285089d1ca44c9791f2768086c9271722ea2854f12952cbb10113f2aa5984c88d12d1ea3a9ca1b23d41e4a793d1ea16a9a9ca418249251820ba254469ca5dab20860724883ca021b25d89a8c11722c24f42f91f3a417d0139420c9e8f53164aa8e28e4049f8bb16a15b29ea386c8790d24b491176404f114129e5c4a68a393b02d1d4b894d584404a0a1a2d4948a09251421e46092d27a2c23c4aa8b93d411c4a8a793f25e4d4a39551727a93d55d7b14f1821d4bb20c81) (k 8 20 0x1764acaa8a794b1a62ec4d85d0713644c89393f3a4b920217650449d01256868968bb09d94126aaa94d49c4ec969851229f9e22021ca3d427a92ab24fc932569487a9131414ec3f92523e27a5cc2391f24452d011761264eca68c51222845990123e2523c47727e4f47a87a93d0ee04c4f491202e99b717697b2651c4d42787118266c5d92b04f26a9f8c48fe18a3a4598958fe158ac9351764ac56469ade1a65654f15922666d3f28e27e53c51caa8be1fc284629153a46090207f0e648883202599e22c21e4608d91e22649d23e29e28e2f87116624e5644d5251664148a9d20d31766f49297b3942849b1669084892d27e20cf12e557)))))))
(br 105
(br 137 (br 123 (k 7 14 0x832665746684f87319a2ec550e91b21a8998e92a25041f41aa623655522a30a5048a83689f25a365351150ad26232c5d8e91b2555351cd3711529e4ec4ed3113b1466889292129e344469570f2bc8c11330b53449d8c12244b46595112a26a5657126258cd94345f460841077176988b894d1e45bc9904b93117c379b222e7493a27636422c3793b2de2cd250a11d262890a2a344b9) (k 8 18 0x7b26e554a394d2d25049e9a72ba4ecab86c95724a1bca79475bc31a4f55734e18ca3a7e2e653ca08a116f26e748ac8ad2d678a5e24a67c9f93514729e5644956f1ec3c43c53f2debf816d5927e9789d89d89ea964fd372e65bc868f1284344978aa9852c2224a084498a788b589d4852d16121a2ec809692de4949692113a6593e26a3647498b1125bc80874a6e2ae4bca39e22a21b4729350fe4fc4b8c513514b2de3d88b89916617cb7afe27a978e622e51c4b88307d22e51c991223a49d17125a4ec908ac97f29e4dc9f92f28e8b9e24fa3e2ae1b44f93330e14228d610e90f22cc8a92127445c4bd872ae26e53c978796248aa1a2641344183f1664445188d15a264cd11116632ca786f0b31062eca38a14bc8706106a52c9291520a22253c1b4469a2204ad2e4b7)) (br 102 (br 123 (k 6 12 0x8a93521a284ac8990508994ac9992f54445c9292b1322ccc117226657c3c89914e1dc494a093528424c29a5c4b92a69590d2b249487a7621a26a9288132d31) (k 8 17 0x568b31591664fcae83aa1a2b4629e215a23ea983a8c525e1ec9d8ad3c52113721a5049591f4044044d4f12422e427a4ac9a9162224d4b30449462ccb93164dd1f29c0fc6893512e2b44543a8b545c3444d4988ad1b499a6e584978568990555544190522a05515a2651f20a4592512b2761b4928d10870da4ed2f266908134888d147c9b96645cb913b25e2e447c9d9750bb1266445395930a2e53545c4d4b33c44ac889792b24944ec95a5e1264ac80a2e8696e2d25c4ac95523e2244688895911a4090111f29e1dc4696645c498614209723048091729d0f16325655c438a11960a11962dc8158458c9588124a284b915725e2245c8a143421c5d87f21a4f422cbc8c51691572ed352c651ca893d2568f8a11967889092b1162ec32cb734507)) (br 92 (br 152 (k 7 14 0xd92763025ccbfa2a08111614c4b8ad2a69d8b34142ecb08870de5c4a38ad4942aa5c4b98a153cb78b321a1065449696f16f25a204972964951f0b32564352f26e5b84ec508934d4b781387f166284ad8934544ac9d8933465ec9f8aca2a7b92543c1f49689312f1ee2dc4990d02c52c8a86107322c8892d2b4a7) (br 167 (k 8 25 0x6c96130223e7893f29612f2964ec9fa3e5ac4bc4088b24c50a4227e554a5a1a27e314728a5a5e1ed290930f68a88290d1172ae3c48f8e922a5d98d0932b4a38a59572c2284584a89594fc5cca5a5e3a49b8d93941ca6c9212ae43a0e0a12764cc95a4255ca88e90cf8ad30a5e4b5a2e584d395310e23e9d92f2662e2959051872762b2615511424cc82a522a24bc959330a14a4e925c20c458ad2aa2424a4bd88b09e4dc931632844a51f52c4dca690d20a5d4aa8d15bc234868b315a788102839062b5152dc4d41e9752aa3444ec748d14550f17313b5646892b2c225e4ed552e2534ab8d90b08ad4ec5a48a97d2da5cd291b22cd050e9314f7) (k 8 19 0x21a4a4928aa8bb2ea4d478a4243d2f2be544a98a898b2ee9994713524a52c9992f1253a49b8d11e2ab84bd212aa2cc688a886d15a08345c5b86d15a9084c9a27292514d1ee62a5a24a2aa494ad11217b2ee66caa92e1fc5ba420ad176909022cc68a3e12f4948a94712d2a22b49292922a1ca55c4887d146234871a28390f15527e4a48690715a344f73643151112d21e4d44a5051552b68a8c892b0ba5bc4851f2b6d386948f9163c48912526a5547891510645d0d1810de22a4989490d1a2484b73dc484828949ca2b49b94712147c5c4a388315a4d45548f92f3c490a2e252544495712aa51c458ad3dc970e522e124ab8b715f2a255c5b9154ac45c8f8b725e5687290f25625a564a596e2ce4fc868b325697a521664bc86a2227e4d43992f24a454e929d3b))) (k 5 11 0x5849a8992a64346c92d0970e6928c08bb13a908a989726e29d1f19729e584b792b0bb2750f))))
(br 101
(br 102 (k 7 14 0x2422ec2a4998d91761bc2b45da4e43c929173dc404878809522b4b70931a22ec2a49a9374548792522e2424dca98f741c45ca71cc4c4a089a8b518520c931a22ec5085da0e1ee41ca716f2dd0d08791f0ad2dcb30310862dc3ca1a364f1) (br 137 (k 8 17 0x9d1021a43787306f28c8b8951661663144489521c3d41683f04318c4383087322a498fe32e0ee2a64dc3b90d2622344a89d554b31a23a86c86f12a182a99210a31221bc8113a56828c398e91525bc6f21a5d85d96f1ea07e534938731ea2241dcb88e92b23aa664783f93f2a6304548748a9274274909532de2a55f19517649c519e225a304afa2e3149993e0ee17c3787493a434478789ea22e1b4a79b724e61cb187493a438748a128e2545689f20a2a458c939764cc7f09d0fe2d48688f08f1f4548f53dcb7) (br 122 (k 8 17 0x1225049893d127106274a384114724e6c937054ad27891143c21e548419765b88792515215216692a621272b449cbb4a4f7054a4e1522ce5ec938a727ccd9714a5070c12823c4598731460a92663c49d89d26e8a86c93729a2752d43c254b18a90731062750f1823325649b9414542b44a95109e204b69410ea4d453a527b85488711525a21c938a327d074fc2cc9f9712c62c6548cc9291292cc9ba2a1ee2ccb713e10e2a47b87313f0e63dd3524a2dd0754c4ec318b314655c20c31a8e4dc4d48888111e4dc9f24e1615c44e89a83488926ea0a4e0b52a43a9412a28a9ee13e2ec4e9592a28385992326e204b73443dc51c54a4a1764dd3522a13a1224b4b79533dc93a8224e1762dcad20e29c49c9f4a517) (br 72 (k 8 19 0x9513d1024049d8891464fa1e3a4112a68b51464ecbc8e9152539410731462a5070a68813a4a08951527b89d16315212a2cc7308126e2a4a30d92028f84e8731e2838748c13dd3f0448c51524556112305b1549987915210c398219467889d48428c7b88f0a310728e5e45494e23cf118216153429cb085313e9d9792669090143443c868a713e0aa5bc3d90d13eb9a2e1664dc4a89f1524344fc8a92d24a25a454248794345e5211520d21bc2cc938fe29c47ae626e10654c4a91e274938378b516f29a584810e62544ea42a784a95a7b84395327a11c9b8a747c27c4ec3649f58449c9d15215d14e27d611524dd3f43d31) (k 7 19 0x11f1424349692526a564a38a712926a204869763c4478f70b505e2dc23cbb13e418838a71cc404908f12b24a47483448693756455456da34d50711e11e2425f48687f4fc319ee21a51c1c94e5188692d26a21a274bb0550f24b4a310d0ee2544f94e23c53c3b96e919170ad15f11e164ad87729c8f84093e12a2b44f9b21ee23c3f9762dcb3)))))
(br 93 (br 102 (k 7 14 0x3c42a8432d61724ac208f12ea8f96f25e1e23d4c10f122e3050f2a22421fc9791f0aa30447c8689645c2a2534d91e20869090e8385a8750771a4248591512c630482a3e44423e909e225e12460a1a5b89a92f0f51362842dc69182a08ac8f54c4f7) (br 108 (k 8 17 0xa58d12e64acb91870e61dc4b89bade2ce28d633d44a4af8c11ca938478949671421ea2852d1e223e23c8b2e454c49c978c624c44cc12444b4a192f14f1165690e2ba2a614c3b80f04660d7b28661c4d44d4a18a6b18870d11351665bcb1a9e3d4b912f31a52caf92b2c69393e8b85989b13e26a45c4391134424c418748ad11ecc88f92b5d4c389492b07aa8a9e16645c2a52529a1334b49ba6a45423c4b8139532fa5849ba6a30e3052554411ea898722a2b4f13d450ca393717226e9489a9510872e4ae93734427d2b4c423c8b9312522566093349d0f14712d434a884188f0aa2b4e52522524cd1510d1caa79051592de48c78849a2e4dc1fcb791f0ad2e49ba562664ad151671726145492b4944aca888f2f65bc5493325a949ea2ce5046149ba4a414504d12521374b4b19291828689b8e916b25d2b49d07) (br 96 (k 7 17 0x1ca51c4b89093d03d1e2968972ae8b87489b2220fc4b49790d23e9291520a5b8af94326e7b8ba8a192f16c3789708257c478929052dc8893725a12e1cc5ba3e1ee27c5b94d0ea87a6224a2443a8809311344a8a692d26e4a51f21a9384492d2a6254ac9371153c49284f89e91f22e41c5048b94d624399129588b9661170d227c5984912a2b5593944c43189f2a4f5) (k 8 17 0x7311e11e54cb49215645c44788709543c979052a443c4784793326e2541690d09243d570fe27c2248787f11e27ca116308f21e25497a5a47c8749c1cc1f94f14621c9688b91f1464449993e08707e45cb52c21d454c9b9334d42851520a0be454438491521b50d2dc4ea260b61bc4f88b045a62444831171ca498469112a64dc8b8870ea0ba1f41891708322c3f8d2ac841c8b8f74dcb789696f26e4cc8aaa223e58d1122423449c872be5482a95f0931c421c8b8932543a89a8754c427d110989373a23e87503d16a3324449883228245c7b8530c46956415125a9b91541c8791122449c9b95f2a4730590a24e9ea07f11e18cb889d3d4aa90f04e88f13e8390f4d453c899554348a88391f24e1b44e99f15a22e564a698313e9a91520a9083e88b13a43c47c9a9264b48aa6215f25a5650f444b9)))) (k 8 18 0x8910e479211362661f4438752562845641da420ea21c958811421f45b0b28689192124e2a25a9ca58443c4589f11a2d4939212822264b47287b16655c49a1a5489689f14211225a8690224c7a94629649c4544992d1ea519722564bc4f8972c621e394a326622e27c3684304358c5a9331a44e88f07925e53c8788326614b1ca948992824550d11e27443c414ba91527c41a624989d89f44c1027295d25654c204ac96111e989ea608b795321a5642f8830831364f89d9334b428c869421ca49c4583b504584a69413a4c513110f4ec7a85992b1825482c8751a22b487aa60d24ac4ac934341054ec86a62494348f52e4cd)))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1 (Nat.shiftLeft 1 130), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2) :=
(br 97
(br 131 (k 7 15 0x2de58c9189d11546c8f848d532829484ed2b24e65434cad1762464548d8bb2fa4a4e94d447c389a922a0935042ec7d1411552918d2fa252c28628a112e32c590e29c8914844f4a092f12e55c9a93b27e24c58d1b1631a6a985798f11b27a274eb2760fa4844e91b2dc4852326a4aa2e2e426a4ed152c62ec6c846d352a645c9d92f16512e95a8211e46c5d89326a2d62dc9a8932f23ca422e4d1) (br 119 (br 92 (k 7 16 0x538790b714e3148a90324e5f4509462ca2dc9493a1322343c8a70990b720629c7d24e284a30a313b4a493903275390b70b247c49d2911f252698be9465684b056a761a43f9271211a23a498a3e154e5090a3e4c42ae40ceb24e8a92224226a9388d07d45cbb) (br 78 (k 8 14 0x4545791f11524e2ed3126a1764d42ec6d3162bd1108301626c348909ca222568b191f2b653c888ad242545791223c8b088725e2dc21c2b9534549192724a2ce2dc9d9171135941a48b94d0b24a8b797d11758c5f5316649aa222de28621cad95716e2de5542ca9e4c51527690a722aa23c9e8b303d88245c5b95a22e21c9788f20c1b49106d304114b192716e2cc3689a8b3106a78b788324e2dd2b4c49905715e3ac9f8e527220c5689593102b8934ac8a9d622a3acaf15a2ecb70bb2761fc5791f49d29) (k 8 15 0x40ca89212721224c4a722e1761dc918912721d656ca58bb45c244a744429c668ad17628c9313d23e504ab93b10615a7588b9765b8be91122a15a8f81149296322a5d91f15a2764881a4bb0f252d771dc3449888aa7e4bc1ac758572b6bb90e1764e44d9251d25051754c2b4a88ad90324e4ec20c908e52b6989514e4c89651311ca2469a9170c10692e2488e52b43948d3a44e42a8715a5610150962dc4d45b84b07a9585b89326229ce51390932bc3f9a626c5689e9311d22644d8ad3045d82dd2b262262728c11362b43941ec9c8ee2b4d311f2624ac4d976248a305324e5844d87726247cb283e87712728d3915a29650c978932222dcbb23d29))) (br 139 (k 8 16 0x4a88d17640c488c184d2764b8a715a2264946893b14e1dc668ad24c0ea47c8a8aa3343e8bb2dc5e49c9712422ec74a460ee244758ad1821822bc468791a24453d1392ec4e4c08691264941c87d2226cac212148c81895a221ca4b83e9210f2654b70bb1ca222578b75849d0c68c55e49a9153125a4488bb16d29e4f4539b227a176c99251111354546293226a24c538e53654112b15e0cc509251bd12e5e425c57af6644758cb4d43ad232c67492146c4441c49d1b22365846289b222818bb12123e728d10e529c918468971664e44e8e52dcb90cd1b247c4e925095b0a2ec48a221222645d8488d919a9c925242918c091b24240c8f8b78b4a362745c8b692b122aa89e84ea56485391768892525d53) (br 91 (k 8 15 0x5d9552622364f491a564d4124b788f07515a23c9c96f3ac9a8cd1650fa1d4568cd46cb313908f0ee484bea4646ce5072a364ac5d9a2272394628d12e43943956112122a2647293a04a3ac12e28c57a722b45da42395290e546c20c688e52e5270a312e1241e43191e2642ec3f88f274154ca92f2425b4a693546c24c0fe1e4d32b4b90c0b2a4c42ed350ad4845b49d9633224c52b13511e394991312da1f4479d24a8a892f26a4843e83b1962222ec9091e4c425cb934449c1d49d22a2e47283d19a25226a8d8b916c1bc6291312b594972cd1f) (br 83 (k 7 11 0x3948d88f11526a1f4a19250951ca1ca2593505aa08728ad0ad1ca2ba522063945691e1ca5ca4e0d3296728b30e52ee54459a6249c34c598a893f4c49387d15c3345692112a3941da361ca24c9a92112a2069e8b31224787284c8792064d4ad2e51f) (k 8 17 0x10e1f4818d113126a144e51262ec394291033145ac3887d1a240cd38ee1ca15c4c4d10bb0ee4fc3a92113532a4c49f9a23957719b25c81890875106244818e5126b791e32221c6594f0ae25cb691315140c176a89a227e4acbca428d8b78932fa10e25c3aa424445d88892b3643c8992064e821c15497262958c89672625d8b38b38958e94fc4990e1a65bc4992e27a48cb7a6272a522ae67cae89ca5246c4e89e9512723648989e8712624e91b4d42ec25cd387347ca8a42176124898970e64e42549d09723d030418e627a478930a791e2063997d21c3b8a79512424c5293941dcaa96f09725644c5da3668a5e2724549a8504908993944ac9090319623c9a9412549d06f26a22a176818913a491a361391763b8aea6a26225c4f4919432625049511e4d4e54a527))))))
(br 101
(br 137 (k 7 16 0xeb06e15c3ad6f24e27221d3d18a1a215c4e8888811762d29390e8f82b44fa624546988912a5045482ec54a6e34c8f9d24e4334bc8871a62a4d10d313a3a461d3723e8b96e1cc24e48c9b9b24c447c9a927262365551a20a923660c918549a25b90309e8a0aba9b8a913505e48c5488923c5b89d45cbb0b710349c9989b90306923e1e481a223a49d27caf) (br 102 (k 7 14 0x12658423c3995e54c2366886c9632ccf70b09534849d8c10e6365071172a64c42591124640c3b8b493129c518ea116246349111b211e3dca10b724c519312ec45cb48b715310716e54d892825a440912568a98f715e1d68b88397b18a4dcb08b314e3985995328e2a454c8b8ee2c62bc8923d39) (br 117 (k 8 14 0x32a6049886f05696ea788391b1d25788f10715e2dc939232365489493d10628c998b092741c5793e4441ee948b59234dca98a9a0e26650c579272465d89392320c3dc398792da2048386929e568aa82f13a2b448c5694e25257cb08b741c9f48422cae8a914e46c2745486f22a1d45391b11e9b95302748da425b88f3dcb312708f0a920e5d89a93e4ec56a420ad17627c654adaf251c8911b26ab4a2210654cb086a4b6a464d43e93e4dce90a991e15e1e5374e5171372c253c4189d14e2b4a38a39232724f49f12326a4e4908bf94715a1cca749d03) (k 8 14 0x3e89f09f48c398b309f28c48c3e9611464c4a093a1ee254539b213e48c7b8830e650c4544193b12327ca314b28648c4a47ba721a44497690851c9194622c398811b268851c6c94e46d030d915a16e3dcbb2368b84789d1a20da1bc688aa92147c3486b21c1ec4e89486b2de9388f10e47d2311b2464d49393b11e2741f4478690e61bd3945c4c44787d2dc1f449c8d92320e1cc444989712a647c1a495554d113940c5a48a93b2ba5b43c92711126e9ca2e3a89c93126a45c8191f11526a09666cbd99326a5ba4e2de9d8e29390aa50c9d8a79412a26c8e90691152729d903444454a88939610ee4450324250d3127447c4387726615c698af8e909d4f49c93b49c48c48d0723e29e34c99a7623e63c519731892c21f44ea4650c9d94149d214a49f0d1129152252225211a25b9031292860ee4e52327c50d1713d2523444cca1a6e5c4819530d126e1cc94a3e3dd312ecaf))))
(br 105
(br 141 (k 7 19 0x12941c9594727e3a48b9151a22ba1f4bb94b2be4a48395322a51c74a3e40c6c8b286894d2668f93f0ee45c25645c90ad61dc4ac3a9211725b97d5544895e22e344ae9152aa5842bc838b722e9094105788947c3b8872b6544a193f20e45cc48c48995048aa9e668959532ae4fca396512145c4a490a5e22a4f45992112b28e5549e88922e97a220871244e8912bceb0d10d11763ac578952dc1f4578578b34446c8e92068f8e527e89925) (br 148 (k 8 19 0x5b4a189d1810b210e7294313f4ad2109795d29d1f08b07123e779ee2723dca392b2dc25454d1f14e1dc779392c623e5443b96e0e23144683d1065c95e28e094909111262722bd2f28615d06915a4fa4a50c3bcb926a7b9360e214c238b32565dc574f71331265b89d81d96eb985b4aea762cd151352422c67b94747c6c84993941c0f61dc439de12a3bc932a61165ccb28ef2a68a8d920e4d89f09713e21c378770ea41c498831122d641c4998a3bc4bc8f90716e20cb92bd4f0872664eca7892a5e1762e4438b724a54c598ef26a7b83bc9f8ad1024949a96d2e51f4c429c5989710e10e27d1509314e27d2115129625c9c88716e2bc21c2e44395e2e22e47295f2a252cad9112725ba42978a18691392c220c7793f2be27c4ad732e26044d92609314e2245c8534ec778b32861a5153dc53ca993f1392bc4196541ceb) (br 92 (br 152 (k 7 12 0x5d92e4541fc9594f51c2728a9211ca43828e40c4ed6f2b51f29c28c3d92f10e5785dcb785692156c3f94753c0ec4589094f56c4711f2d2534ad921036644a7a5e4e4b713917655c5a43bd3916e9d8484af96f0934fca9a768a84bc459571464ec9314f29a4ec418ad2dd1f0b3494f7) (br 116 (k 6 13 0x9714e126629632f22dca384b98b1b26653514710e45c9d8bc95b2769a94d2662bc5ba262063649d8a715e12b40c578579d64fc899333bc4d440a0e8a8a7a3e15e47d25) (k 8 17 0x2ca3ac5789d89918a29e50c62916364729262062cc72a5e2dca38a78a7a7629e818d91662ed3513f1b24bcb78b795b16640cef15e2dd130830d240c998ef1761d65a4438578bb45c5b93b20e9a8cc93520641c77991165151812a662cb78a72c62dc7b8af20e9282bc49aa620e4551714d34e5b881ac64e425c5694332640c3d88715e33455c5789f95347d1707b2f25c44390315a978b753c21c1a42588115a7b8af22e2568f83493319a45427456a3ebe87293911f45c568569eea98298438d24ac4fc3489356c818af5853b11729e4fca98e51de27250c1a4a192b2b6b09152a69d8af3ad2116f16f47c2b4aa96144c4bd6d1d610e4e4a684992b1551461eca1a2a534909d623e26ca3a76778b093912f28c438991031666684c9870fe56c998a33aca714d27228e555150be4849d8b68b31a25949995d29a4ad1f1394bcb70d110645c488bb2bd11))) (k 8 18 0x1571772ae3343e89147c758770cd23e2bc4f48f8d9444b58bb45c22a9d8772ca55c4ed1713114d126489152428f8d93dc314669770c13acb1a0e1d220c988930963644889f0ad28e28c4d84b44c1cc3f8f72427588f9311464bc7589d91f3bc3ac40cef23e4b8759ee5988720e2bc4549892109f1ca3049892124c12c3a85915a8883a8b08751f4af11f44cb70970af27c7b8ad12621c5b88b89f0ee25c5784b10e2dd132ec9d0f72424543dd3118a41cb28418a718a7591f08aac28988b9212226688a96d19a5445448a8c510e2dd210ad1d62dc66a621952627588899a21d5313a3c8a0935226394314608931d644da911333426ca092b23e5549a8871a254422e908c10f62b4cd0fa445532244ec27a4bc8a93516f2824bc629152a629d3b3ad170872764cc9791716e8985d89714e16e8993547ce913b1ee5bc8f95336481))))
(br 117
(br 98 (k 7 14 0xc48748954ac3a97904914612c3a9234e424c978a922a41d2910625e4fc9591711512a49a3615d0de4ccbe9231ee488832522462664ec7b84f244ef2e414c484748a7091106204ef24c9388991524e29c22c488a745d031ee598c993728252cb1883a663dc0fe5ca2a49c2bd1b1152cc304a084ec4b933484748c124c2e42a8a3284ab8208484791325c8458a34ec508cd4e45913b0522bc2494724e102284791323a40ec4087f1463e8cd1d4b7) (k 8 18 0x4b0792422a43784b40c7b8959650a945c8992644423cb295728217c8391708f2421bc8b93740c11c4495703a87310244a2e889762a258c7b9170824cc91845c9e94726e46cab83d1765b45513a2564bc9091326e9888b8824985993102d256908890518890824c459a52274ef22e8896e24648448c45c4f5545d87292b12b3dc1d43d8894dc9f8b586f16e1552122227a53c7788927e1769091115c53a5220620c5d8a907120e20c95079226264448ea45c45c2284f1a42644a92247820d291323a43a45b92922c2644489312a234a946caf15122621c939151211de46d1714e22e3049391b10e7b88b92f246504ba95118248422e484b91125085ca06444bb20e1214ac51c97a721d42624e47b91b2e42e47b87b8892044791b2b4204bb24c5bc53c4091b51c5d88ba5e585112dccd))
(br 93 (br 102 (k 7 16 0x1ee48c57c6c9112424e45543b89b24e4e4898ae8b90703ea2e26c3dc810b21dc224918b940c5990e24647c5792111a44c888b491b1ee154898d24e46c88924c4e44bc909173bc3443488922e7b8918d11728395a27218c409631211423650728c3dc3a9532c210218c49831893484892626084d83b0ee23c4989188123644c49aa21266085196910249d21024c899de22c8f4e4b7) (k 8 18 0x4ac3949595e47ca389e91f12e2bc8391e20e518548778e9242818d925211a1544b88b0d21d44484493e2544848d96e45c45c3491e5788386f15e12cb588928e3a49188ba42489821ee2dc12c3795e112206438af13e2dd6108f5bc26d3709f2de2dc5484f8731129b846972909a20ae55c4987315e2dc4888f8af0e528e499230af2dce907310246cb4a223325b4ab86927a0ae1cc5784d8af12e1a439a3654d410519852c23bc9b8fa1cd513449c84388f2222f6498c11351262825849b9822e437a2e48c6881bc8f28e2045c88723e4b8a3365130e524225eab8ef2221663bd1316e1061ca4ad2912b13624c479711ca3a41c8aa134348348ea57812ca386f47cab89315e488a387313e1365683786110e1544f87b8930c221ca31162b4469722dc2dcb789513e234234730da549a24e531)) (br 108 (k 0 0 0x0) (br 119 (br 89 (k 6 12 0x2990313e47c4a4a91ee2464ec9c8a123e13b4e4a896114247d210530631264891f2e4cd12327e27c27d0326244444c9398928223c7289795122612cb595f08b4ec8b9d2488bc8a9334c1) (br 78 (k 0 0 0x0) (br 87 (k 8 16 0x4d9330f21fca99430f624c958939992627288192313e222484aaa761d29398a0f2394448e93044cc9c95310e4ec8b9032566689d9311322a4484b1a222540b42a8e52dc4c42c254c889154c49390615445c3a88916e729a24e42264c86924216e21c8b84b26a9c8a303a9a24199a4783d88b24622248c5b84f1d2628d111307a26a9387b1150d2664b887b045c931c43e8a10929089c83d0621a4b2913276888e93149f0891161f4278a311522218922394b90a327250c3a83e93725625c24a664fc4181a49312a20c9f89c9254cd3b17f49c4c412c99a564444b8c997f2864c49391127c27a504c0931266958e52dc26c22ca99432224f8ae2622dc8f30529) (k 7 14 0x4593712e45c4088f2623445188f8931524e4b088b12e4cc55c4cc9727652d3714615a52cb18591462a48133412e1ee2b44087924c4c51f33453c22a9893e126224378991421843c98a334a31ca5c83048f27221c4548892f1a2334569722a513)))) (k 7 19 0x45c4ec9895e13e2ccbc866912b088b88a91724eb09211524093918a2462b4468418af15a25c46a4229e1fc8f88f9162ccb88318b322e165393340aa0fa2f85b27c319710b22845989d89f1122842cc2292e07d27caf484c52e41042a8950fa264518a792651c2c8751423047284549a95e305511721522c6234568e52e52146c27c908e50511264a85711223c2564989595e49c989369489d))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1 (Nat.shiftLeft 1 136), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2) :=
(br 119
(br 97
(br 98 (k 7 13 0x490da2045388709958c8984387b2b20f629c878924ec284f109d9214e50d2bc284408950fe2729590f1325a8698af2722649109910e0e22844c86f0fe51c53a560e258c4c91f43c21c9c922126534508610a72528785c921272489e22522fa4e491434a3) (br 90 (k 7 12 0x550fe3c4868438810b724c4d895081275691170c621c21a988c210e2a8910ba15e1fc4388b9593c4868911a443c9589110d11e245170914ec394e44f44d88797d274348771e212223d851530ee4a8a8871434990910a626c258771210632449d069057052ac90f20479) (br 74 (k 8 16 0x5693508f12620c3b97640c4544e92b2b64fcaf17d15a22e2dc9d88711e408a89471515cd0d09e9222b42486f1062043690d1a55912f26251ca893b0bb23e1060f487859534cf93f2a24ec31ade20659c5b87d083176124b3a9a55ca396f11f2de40ca3a7623e454b990f26a8b93a2a286a721064c44c4a78b622e5b47f1d60ae23e16495a9a4843883689b26218c2486b11e1c44193a5d82792b2764d42b84393a27259c1e91713a3888a85910643c8f2bc2eca686113f25643c75b160d6578b68a8959047705852f224982948759632aa23c4542488f43c8192b12927a23c8792b2bc99) (br 138 (k 8 16 0x53c2e88795923e5b8aa92126a34e578d310f2a25540d94f23e4849a8f21064c48791f5642464ac6d0590422b4790989912c25550f15a4e84e84e8932061a92226a4acd32e42d6274a38d31225c9534e48712126a26a3c89e8ad1a62445d90f28e47d5913d0f21dc4889d17634d3910f2aa4849c8910a710e43c959a61221b44e9765ca2e21e304418ad1d62449a88b95908e4c49c82984a08e0f45b946244b902d8911664f4298ad1b41b4568493440fe2388d13926a4f45913f20c452745d4a593d15148c8b94118527a4acb4a6a789320230ae51c1a4b49612dd0f24216e5bc3b9470991fcad9460de544878b930e1fc3b97616e45c5d90f2bc484c10bb15e30428cb796143c2bd2356452c5b88724228e2645187f10616e8b92353c5dc48c5787a2ed432b6758ae8b91472965656102f16e304b594726c2bc0ae2c9a92752b4c529) (br 42 (k 7 14 0x5d49f8c19411465352114d48c5a49caa628e2ecb4ac227245cae92b2427885691727a3c4a88d1276754e093a0b23c45d887ab24081fd7d0da28cba8bb3163c4a384e8bb544b914d22e22ede99123e17345cc891f6642dcaa951242534c88875e443c9d879322b483b95328e1723ac8195b1a654c789474ec17627469a3e3c5174e49e8b08db83fa965c8af27e4842e44388f14e4e4eb10f2963ad3b4a535) (k 8 15 0x2ec408d32a61b4869293022b421c9c87f05923c0ac9b27409a1845b93a1c4408af1e21b41a626c2f82f0d611c9d1a4411c13221323c49d9512726055321a24221a4e4eb0ee29c56caea76948fa0d240c3ac698a71462c816c8193a5684b1765c89e8a593d1061dc5b95753cad94708111e2bc5d21a9888b96521a5a49c83c45387745ca688734c4349c8bc93921a8b9220af45c4893125e18c5b93908f16ea39760eb1a69c8bb33213a21d7d15e15e2ed5347c23d3d098a1e4ec51c9f9d60de1dc569a611e34cbb4a435))))))
(br 98
(br 137 (k 6 12 0x22c5c92f21a5195715725c6091b13f13d47c2444495948457c919872ae2dc8ba1a13e16e9191f2e48d95e23e4e4908b296322e868b909f146b989d92f1124849ca7a46cd312325e5949c8b193910424c488494f4b3) (k 8 16 0x6648c4f96310e2dcad9031432ae46c818959432ae40d391235547b12910d2063c43e8b694213c27c9712221a21a4a4b710d6f0332ce3f90612948c5b89ca1a5188b95f10e2562564f85b27e30687a5224243caaa3622e46c911212fe46c91917434930692b22fe20cc990f27e56434c3e9214e5290b70b720c43822c958d221c4187d24c56c50975112584a693d484f10b1aa248c3489095127e29c3da5245d0d4ec16629c1b4409611124b9a60d21f42e8b08818d30f64a5ad2aa368d491f2524e4a695b484868818b2578788b32722649104896651c498a313e2dc4fc9d947252105610b72962448956427c0f44e4aa9833322721143d1c49312202f12b2aa40c7125c2f8a11ec2444f83f2864a48793928c51c9192f23608e8788788b3c421c4b8691261ec4e49d90f1f41eca12bcb713916e43c4f84b9e224cb353cb9))
(br 105 (br 138 (k 6 11 0x14743c8195513f47c27aa38f125254c4b85fd2b2a64a51709a93d45c28c4fa8e8f89ea36758bb8a126e21e18c3787714e10211c948b915326e9c90ea382b91f12e29c9489495e4dc4a43d97f13754c9b27d31) (br 90 (k 6 13 0x2bc9c83a8491d62443493a2060f45d9024344dc9e89f21a2b24e4eb17647c18c86a2623e57a2e21a46c5094710225e2244f9592724dc869464385785784f1d61847927228c3b8871362249311b13d27644c9d27261499) (br 58 (k 7 17 0x15921a4e4948349891124e4409593441f43489d2364ac4f49589d5d4aa921252608ab89a89b25e40c4b99508e5d44f93a3ac4089e8aa92127a4d91f2cc609294ec3044e890a1a5848d88b9791b21a47896121a10e3ad1b5941a43e8a8a1a1768d9474d513) (k 8 16 0x2f89b11a1742086915e2a63e93913d2622b4b313b0a611727668898a562c90f06911a28c4589313a5697213e5d8578349170a65c8348ba8f109626cb086d2e44189d939244eb0812d24e43e8af94d27618cb923689851cbb0d12569789f4c451c9c90f0b20fa2e421c578eb0fa54d393445cc879663d83c8d92724dc9483b13a23e3ac5393b1653223d84da5e24cb90ce9794e4912b43507728e26e4f83b89f2263acc18c615e274608f12ba2e43c5394ec47c4091b2624854d1852425349d9372a617247c959131d65054713b4f5171312b651c7590e26e51c4d8aa92b1b20fe1ec898f151c94a2e0971ec29c4b95a15a7583da62498a3113332644989394bc28c4f8af15745c898d91392baa389d8af10ead89ba7a6884889b0fa44c8b93906f2b4bb4d455)))) (br 104 (k 8 18 0x8b17212e4e48f9131065bc818f613a40c2b92b27247ca99372b622c5c84e441aaa26e5bd2b1ed2313926e2e44545324644c8d84b88708f13a25c7b2267584e52312e58c8990f26c25c1993d07511e8a8870fe41a2e2362e4174908eb2620ba9a93b09d2622fa3648aa6a1b5391645a845c9d95723c25d1b20c9314321e0aa0ac264518534544b8952744d426403c7d454879725749f07708e2e4c393712e2743ac6307d13a23c3b89b1d6a38478898ae13a2bc7726e25c9f13723627446c1f9729784985789313a75849953286554879592e4204978af26a2e51345cbb0b52361e49c84913228e9d8ab95317643c24c5a85aa4620c878879394ec8f1152b643c9589e89313228c91a628d95e11f2d2264ad98d15a8da2622a0fc8d98321e21ca689902ab2a5ec8995e0b25941e84b1b4468ad2e4b7) (br 108 (k 8 18 0x46c878f124c43895a2e4e44f9631360b2898a34d46549889f1172624589b09f2620b6499231ec4782992b28d1504f820a1e8b843c8191b0f22e92613e2289b09f0f64c44c47d454b315a1151ec8689510d0ae4548796327c4f43187b0fa0fe1f48784312e4549b14e45c45c4ba265998222a27c9784f92f4dcab8970ad0ae25c4991b45c50c8f95525eac81c43e88f1164f816863252498aa9351370c64349f12648822c9f11b4bc4b972988ac94f12e08b12aa18ac89524c4788345cb182e5171170fab591f2fe50c0b68b93112e4995f27caf0770de3364d4ac8ea25c24d1744cbb) (k 8 18 0xc286d16e234a686315d24245ca6ad21024c42c92156448c958970aa2cc8184ca262b24a4148bb4c42dc538ad17611f2565d9031542ec9484ca06989d60ee43c958991f4154aa9310222642c88f0d61f443c8192315c15c50ccaa520fe9888321a4f95e17629c578868bb236449224a875875932224488538b699723ca99371e22b42044dd211e2ac83b9372f24caaa246624a09572964fc9d8770af16e3ad3117354c25c5d9990910f298a6e14e2543e88b93f2824ac9e95e7889d5d47512f2a25044c93f24646c958598ad1b42dc948a314e51c5bc8d9296555d0a72566449e8593321248114f0da4dc9592909f16e48ca792b574af59443c95886a6212e28d1308b0fa12c4c90d13a2544789b09d33229c9f3ac1e44c93721e4ac58ca190f2568b84a90d27caf2d427cac89b90f27e9484d96f1292ba66cac84a8992bcb74c515))))))
(br 135
(br 105
(br 79 (k 7 13 0x16a6b46893522a5ac5649693326a1d49783498a409390992c2364a98770c524c5387b1cc3043d8690b525a5652f4a4564af9292ba26a4a45b89d1b2574af92654c4a49c84913a1cd1f2665784c85b9154a44bd3712f2b24fc4dca688720456497a524d83e83510e2d44d49fa6e5745548124531) (k 8 16 0x4bc448a310e2d4b093f2ba4d4948978628ba124258990de21c518b09172cc40d592e42b21dd0325658c598b92366684bc43a061bc454b34c44ecac8c125e15a25e314409728192923661828c812364e44aca89392b245c56454c47c3f96f25e9595929a28e5749ca2e2aaaa19a2cc2844c89313a22d7b3221fc4492f2729a9722564ec5a93d11516a23456ab213228c408a1236689865b89795915b54c2b95d12f18a45cb91861864e84d9b516e3644c843a6227647c1768b84710e9b9311cc4d42dca30f64bc2e91706a154364999365c881840c2a986b185193d2b64dc8184919655c3da624e85b85516a4dd1b34420656c4d48bb6a9d9311b226a1a45b9172740564384b1cc8d8ee4a4af))
(br 101 (k 8 17 0xf509128eae8730b319a4990311b05713a2249d9372b22364dc49a8e2868a9ea4b494a2e25a11cbd8f534605aa68372764a49f85a89d20646cac96f0b52aa6048193f28e969390832b24552945cc30f513518659cb30619614ec4582b91b26a7aa2e22a4b49f91726e1d50329c13b13a2b24fd372364e5430ac97726a22d8933e1ac06c4186d1a21bd6113a81a2e25a4a48d8f52762521b4a730caf0632be2049d83b87f206204b7a7a29c4dca188320659c8b95e22e2669b8811791764e8f13d49f1330691022d43c8f115e6185d88915e7a89c99a17633457827a364e43d4618cd2729a9a205b1ea2d4c30c32366688d8c32764dcaf45cb7) (br 93 (br 122 (k 6 11 0xba8c329a2542744591f4d44d4ba88aa569886093e26614620c5a51746c398a692b23e4cc9e982448b319327a47ca89152664c55911f22a27cac94d13513a5995126622cb9) (br 152 (k 7 14 0x15e12e1fc478871b22bcc315f15e4bc9f1723344a4578930c12dc9c88713e2e445a560b92364ac9a8d94bc564b709d51c50cac92d12a13a319866884ac9a89510e9789322a5989689d15a5dcb592f13e28c5a823d2f2ee5ac4089d15e3a8b59570b522a4f45689b92ea38aea5e15e3a8618c6c189a8c32c22745a93953503) (k 8 16 0x2d222a4dd3903e8750ee15c8f0e26c8a198210e45c9483e91626e40c4792b304931532ea3c4819430564f84ac4f933304b712d18246c3892b16f22ea686890322e5847891b21c0d29691f5a460c8a9171834ac69ca691f1a254d7d11716a614a6ade3c53907f18246c4784b9832564a9154a4c3045cb09373448195e5bc8d8c133421c21c3495747c9992d1612ae5744e8af45c2b4a58c34a430cab84f8c328ec0991147322af84ea2e29630d29272545151352be2b4a384f83d0aa688c314b3228baaa5c87893713e60ca18cfa06624aa95d0b713e6882489e8b530a2bd2915518252c8128640c53c398812864e454c6caaa584d122a47cc311715e3449c95d26647c45d1529a5d45a99a2cc24c488a391f2668a9032e559))) (br 104 (k 8 17 0x4a87913f22a46cb197b06667c4d89c94b22a0664c9310c63f86c89510e399032745844c4872060c645c7f0e66683190328c132469151721663686c87309a2045c91510c1327a8b7a621ea4e422a5e4ec8193a25e0dcc489d11a1fc8f94726a8d92d0b499a5644e82e49da6a4b4554c0a72db8aa0f52748d92a4b83f8f506925c4091b02c90218c8d946254b71572864042dc5946c91545c0bc8713525a17445cd92062c68a86c8f5275831af47d5308318113a1f49592d27a3d4aca2e27a9dac20fe25415c6698312e4051746caf) (br 129 (k 8 18 0x11728e4b42045c8b3624284808b32ae45c4d8d928e4f53b1014c42049e95309d2842e44e91726d1509b2d41c44098a27a0dc3657d2624ac951171464c4ac96518a26251c364ab9472a24e4ac89922e8a8c52e47889529c5944d8ad27a404404a98ad4b49785c93d1b2405310b307e2643193927a45c53d611352c24ecae83f89314e5982b863205314544e417961262564ae8812d4244b78ad2fa4a91e2a625c438c509108e10445d4f2ee25cb397d2624ac9514e3c4af) (br 89 (k 8 15 0x7902e0fc968632364bc9d84092a25e46c4e93b09d254628e2102454a989111a2546c89d2526087a99907a304990c127a4b49f91b047202555632b22547a84e8d929e3983651507f26a454ae88aa2e7a89b12a4b81392f1263643989521c8f0790591e218c408b193108f4547a8fe4bc4c47a9752549d08d92954c9691526247c3d52b30423c9c8f12366696e23658c9d8f10c11222e47884f0954c46693b4ac45cac931276b082e8c11320bc258b93d4a7) (k 8 15 0x594a190104511e1061c4d953c9d89e89d09d4a4609594544f49a9155544f4b08c10fe58c1c40e98b1e2105592d425c3898a2a620cf50a70ba61447847a2a564b915316e664408991534a453cd49310692649d83489d26224c80a5210246c4e9310a72645b9291053d1290e21748d84e8812360a4b713229c9b061262454ca88f0e65688f8993d42444d84109e959174a689154c568ae9551d12f24e4808d954c4ea5e4d42d22b448a5a4bd1b0b513a25c5688f0af1821822754f4f52945c5541543483a1f45dc4c96722e9488b95d2528d89d0570692d44c8c10fe236274af2dc364274418455bc4894d0a78834a44d94d10e988b493912221cc186c91f2a64e8cd96f0f63045ba529d92e15e3044b85710e14221c6089746c5689129c0c252c8a932544f54ac95)))))))
(br 139
(br 105
(br 79 (k 8 23 0xc51892ba32c0cc1d8b50b64bc65ade2b8399932de4fc9c95d1e28f8388f121a3440ccb516e498cb96f2725645389a9393225650125e2b29e85fcb78910f2584812724fd4726c4e46289e9850aa3449095f2964d452d55624244a583751c22c2992e2b41b41a4449352d25b4b2a0625c810b7a725049a93f05313b15ac995534e4bc3ba3e15f5ac6091f2062aa97a7a398bb07d16a0aa688ad16916a4bc969792aab793a0ae4fc4e9011762be3445a8af0da2ba6fd352423c86889a8752ca40825225611472d64bcb289c85928e2242e68f9471746098a7883f97f0b518a2ec4fd35182575014351325203f1e29595927244c2445a88126a2753d23e4344d49092f0cb23e26c4bcb515458ca38690aa5e4c290d2c2ac96d4a44d4a08aca7a2f69c929454eb) (br 87 (k 8 15 0x2525d4404bc94119a2ed35097122334c52aa26e3149e88da02818ab95321a4a447cab8f61e25b8909a723e55c5bab246c4d4958958f112e3a91b21a27e5349e91f2368084d9766689085516a1cc4185ba023649a83d8c347c5da2626e2de20c53a2a18a2744187347c4f42bab795715c4ac2253713a8f8a62c65ac9c8a740d3b1dc47c809211760d258c8692f0fa26e21c8699a3ac4bc8f8eb2756508689d27a9d8bb5541f44e83e89d6542e8b49592422723ad5513a3a8d91542ec4dd1f1d64ecaa89591b19a2ed3d0692f25842a9374053516d176554b182b8aa8aa8ae3653b4dc4e89a9552e4b091b14127a4e4b091f3ad150a10492862dd011064344e91b2d4d1) (br 91 (k 7 14 0x1e45689707515a7891b1414345548d8f116a274bf90d26a2a65649e92926a092284c79751323b8d147c4d4b6a5e6189795f09d30e1fc7d19a13ab08f11354351308b1e22245a88a92925e28e1fd3d226408b6a1a2be46cb789593913a9e8a39390aa948b20b21a44488b2724bc5995a7583acad1064ec2b42984f0be164c388a4bc47c9c94d11f25e9a9291022a8aa9390de5649d91f26e2b24ec83454b9) (br 83 (k 7 14 0x9590325e2b4658a1901256399630c53c42651b1652568687883f21a5bc9488687712921aaca7e46c4ac569354bc8f9862561dc4389b2c24fc618608d94353b12102a1cc488451161868188192f0fe564314228b21545544490d166488ba264b90172364346587515a2644f4959552ea2d42a90d30425c86881186264568871fceb) (k 8 15 0x992721e24345c83b9325048098a2fe47d151412ea5349793d1391364bcc524223e8a8948550910b26297220651c669670be404aa8808cd2061dd151a261ab21724b44887519a22a5bd3f3062de4e4489871e2304619370a61823c49b8f68f89e8d94bd3b12f27a4e4ac88302d2cc5d88699a2ba584788bb21aaa82292f23e25e4fd370a3a7e0aca187b5844fc6c8bb0f686a6a0d222c1787f1213c41ec4bc8f8da9a8aa2de4349b87520251c8f8509122d6204a3a7a62a262ce51c9c8ce9472721fc6f1552764e44ad155fc9a84f49c8815bc3a8ab9930f67892947c5bc788449592729e9294bceb)))))
(br 101
(br 87 (k 8 20 0x5acc19231864ec15d532ba0ea3448f9592525a81546194d4a48698a13d54c9ba2a24654cafaca19a4349b86f13e23e4f4564912828984f91512a1bc8f96b286a78a9a769f8688750b21a44586193d10610654c8b08327d2921a758c191518a09f22a10d4f4dc53a0617b28610c2988f2465bc7a8eb4a43b88a8cd364454758cd10d2446f07a92a1dc4888913a4f814c418eb2264496e09253446866aca4549aa7215b3aca191309f0b226e50d293d58d2ec61c9f8ad95313930c1a4ad8ee10630c488590ea4aade14f28250d15584226b798927e2de454574dc2ec3b96f0f622c226b788f96f27a454bb2541d4a71cc2d41dc4f9891e453cb687722a234689352769c93a43453c3984a8eb0eb504539832b631420c795e4b4a36aa82c93b30a5e49c89d9a247c9f8c288b1a24fc4fd352d2b08899030d25849a93a0f22769aa1a27a56c1e8bb2864e4c18c34a44a4a08cd46d01) (k 8 16 0x1024a4868ad07a9234fcb09291612aa2b4eb21a4586689f92650c618498731665a44d4af8b53d461aaa0cd1bc6195a4051b0c308f3ad030cd15a21c7a84f10618724622c4191e1bc6683788f30e8992d2ec6184a8b310228e3344e8b21021b44386f13a5d8ad3ac16c4584f0de17c2b4eb1863351b2dc24c17490ade22cb093509130e5bd151391768f8ac96923e244811691764e85d88307a2249e84e92a0d260a5243418222c5713d2025959f0488c13325d890a064b56f1030816dc40d5f4fc62a2622a2749484e92909d4fc8b02d8ae2444849d1150aa57cb7a525d9ea3649f))
(br 117
(br 104 (k 7 13 0xa09352724f44e51f25a0da2649c88f15522a1b44a906618a992d1024345c89d2725d823d35282256312504b491b4d453c9d95300f2e5394542b254d3915512e484bca362753d0a10ae1ec4993b16a1d44e913115246534899352e51f2bc23c9689d0990f61744b89793a4f48695e13a13a9e91f2cc9f) (br 102 (k 6 14 0x569152a64f43a8789164348d975147272618551761365e41f45907f2365684092126a46c46c7545446c479392569e86090d2ecb710315b27a1d4b312b434a7) (br 96 (k 7 18 0x6912f0da578ad1ea15a4acaa85714e2bc3982789111e29cb78731024851b0910aa1e45987309f04423cbb05a635793321ea25aaaab22753d13221a2745748d8a71023a82a92b14e4344e93e26c254868b71066182389b13a1364f90d2ed4709f13a3c51f15d2fe6749e92b0fa2042bcd48832c61ec4f85b89f0f61f59514e1d49592a2d529) (k 8 18 0x5c871132274b306d13a5085512a28e9c88f11b15d2ae4eca79415bc0ecab85d47c9689e96723eaa82f87f23ea384a8b50f29c906139172204178831fc5992f23e11f4ecb093d23c910550b52ea2e83f11e13a174492ec2549493d13d28e1fc9d27210e5d49690d0fa12e0ec359422742044e91e5d84793d12a4bc684368f12725d95a5b93f11f2fe4548d82a95a2644f42491e21a46c950990f64f42f91f11e3d49729c4f42e90d06b30a1fc2b90d4ac4e85b8508491ea4784793a434bb03e9390d24789d20c1241481d0825e4910572362742e89a961256869031b4af))))
(br 97
(br 87 (br 104 (k 7 16 0x2ae2aa5342e9654e4c283889310e5d883206049554a78990808b7106125551760d23641a4832024a8f5614818668d92ca19a284bb1ea1ea4544e46c8692b20c906a98809591b22ec58c6c8bb2062eac2478b29351392021c49a87b1e46c8992743644c89a94327a5548085db724fc3309305d0fe1a4509764059f2068d8108352724fd0d) (br 129 (k 5 10 0x12a73cb089d2364bc9aa020a646c9693525e4f4bb13d2ce2d4b291318a3c539) (br 74 (k 8 18 0x2e8aca0205b2dc3897616e2343486d13a2525650112e2f81cc2eb0a46c124b513a418910c52aa4549a88d08f12e5d88d929404488a989d25250cca95523655c58caa8492453f08f2025542d8732ae2024a443494ade55cbb5645313907216e0ba1549a88d2844b854ca165c30423e54d390fa364ac92d23c2dc8f95b25e94935614bb03910d25234906182488ee2a62a62ecd9236264ac88093925a48446da727e2ba4b49fab229d294f44345b94309d2ae50d6323613a61cbd9632862dc8d8b193527a50ca6a522aa5632a2348a9352b65349f96315b17650d59072264f5) (k 8 16 0x3c4b29572aa4f41cc94a2a0d21f4c507b0a721c3f8990fa0a60fe1690d2352b06913223462839a2a2464eca69412c24341cc479594a56311555c4bc86a368085a8c50f629c46c809792723c46290d2525088d20c46c8688f0990d25a8c52443348a83b16e2ae1f4aa8f522a2aa3d4b7614174a98190761c4970d216c4199f07106a2343e89c87d11a4a5151ea508912ec15c4bcaa9a72ae398911552424a49692f2ca3149a93f46c21c0c85b1062843489116327e46d354346d)))) (br 91 (k 8 15 0x11e2e4788a391f0f20fc3f88f1724184a87b0d220468a0212a334478c110218a1b40f87920d4b07f18258c628cd0c509769c53ca092b58c66a020fe1a43c84c89507e12a3f96a1b4b68789931ea4b90629e2545987f19a23cad46c2745a8a693516a5d43f8770da2a89689d23ed389789b0ee788b088f1e21023c45921aac8a696d2b223452cf52ca4541fc4683f88f23e408560fe47c4790611a29e9a9592ca29e8a8da25e1fc478770970fe5fcb792f56cf121a948478f128e10c5b43493d2529683e92126a1ac3690d1e22349d4e4bb) (br 83 (k 7 13 0x9c89b24627236424b2617c668608772861645685f19a23d630ad19a7a86093b11e21a4acb0a9628e2c29d88f4fc7a92e0925fc3c88312a1066c88f19a4fc9788a92b25e4a49e9ea8d89f9472fe23c568b091b4f41fd0125e4e503) (br 93 (k 6 11 0x11e18c3693a174274869293044bca09212063d51b0b51ea5d48f8418572742e45d0f53059312f2424b423d2927222a5c85c93d13a898478b93d423cbaa3e508608910e215c3688121a46ccd) (k 8 16 0x7893b18a55454c6ca2a1e44a82a9032ca4544a93a1322aa644c3972334608a39e254c1548f8a12521827a8cd52c4bc3148aa9e3351b4ac2cc3691516a2544089589787f034a389d1729684e95b2ce4bc399931e4204ae8b5242254c112f26a1322544e8b90544d48f92951c47c2f8791822dea79674ac1a45c96d2b253cde81f0f29ca9622a23e4bca5b5222a47d3b0d92826e45c85ca5a1e44ea721a752c5657b51d3f16d1723145d48a9433225049692125e56cf127e2564bc2d44fdb937e2f94f12b2da26ca13267aa36418a39351324e44e4b523e304c988a8b08b521a53c96a8e5bc1e53916f4ac4acb79393522e51f4ec3c46c91f0f230453ca187310247c5ca9640c8dace21a46c46d1518a2d4cd2441352524ac5a855604978a6ada4e89d92b25e6088f9390950d24e8ac9390f25fc8faa65849aaae40c534aa94127a4bcb68911690f22a8cd46d01)))))
(br 102 (k 7 12 0x931430de55c1f94b06347c1bca191323c8b0f10d244c4d9153044dc9093546c26ca18b191e1a21bc81a6e2065c85ca3626e23ca190313744c21c4dac69a83b8730a622c23c9706f26c750972c611a5c9693d4af04716a25c568478af0ea25c568f10971655913611615a7890d4e4b7) (br 108 (k 7 14 0x12613e1a43b08b12a16c16c378763e82f09f0ea14c458970de3b8499062c62721d4918930fa22c9f0750ae48c3788d12e20c49ade3884b89f0de20c499820ea1dc2b94312622c8f14b28664c8d9390d101e21ca58ad4d4978a78af23e48c2084915aac9722464b4ca9651162449a819993116594870de2ae4989688111e12a1bd5317224c6089125d13) (k 8 16 0x5b1422368a876236378aa92d1542dc3689512e62421c8d8731541cc2e8fa4348916f2a616e5b41c87d1121fc97aaa4549aa722ea404b289521aac8434af0c22744b42b45bb0a54c4e92a2c62744f96a26e4344849cb062753544c484a693505523c3794107516e23c3792e1cc4f85794324624c534919212f228e9a8aa8b79575e53d46c3991223e23e3993d0aeac89d3d44d48a89d15a15e2243f88711e27c2e993124b902b8b71544887d1292aeac8b48912b21f427cb49592ba2aaaa5945743b86f1221b4cc85713e254255292b23a88da2a13e0a4ec97909316e0c64b84b8ee0ba1d4578578762ea4ac9b9e21cc9515f1e21744a93e448ae94d2aa11e9091f18d3322553d18327a0e4b194130a66537564f507d2ba2043989113e3123c49b9692b22a8a092d27a0e63c44115a0e6244892544f49089f15747c55c731572a6b78f113a4dcf544cc1)))))))
(br 91
(br 155 (br 101 (k 7 16 0x1132965d43c92d26634c4cc8a82d27623cb195e31246c44cd31022d4568cd59c6244392317646c2b43e8af11f30a6543183f2544e4c516a898bd95329e2b48988709f07e21caf12346ca59ea0da314578568810fccd1131ea52c5696f4ed211872b647c8a84f14b334578a58f229e44c7a8504a5a263d5692241a4a786326252c6689f5e40fe52cbb13e2bc69a529a86696627227266857a76272c29292620af2d4aa9353450d) (k 8 17 0x15b15e3343f8c10aa26621a26c9aa6211248c8d9ea0571121549c8591f448486ab28985693511a25c4d99a28c4f457c3484b9127a8cd256608ea3561644490d3425d4af88f0552bc7a85689b08b21a4984d87728ccd21c224ac83e82911213a959821ea1648d8491829890d272318869312b29482cc4b8812f23c90d15316a69c86931242ac8868871e258d391312ee4bc9a93b2363c45a93216a4b4c28969014d40fe5d8ad2724ed211331764e497a1a25e57ccf8bb27d130369125644984e8fa44c9885a9392aa6149a8898f11762d49c9120da1dc66a568681f5891265648993919a2641ec6692e1765ed311334344c51b344af12f15e1fc3186d0aa58c458b29391644a44093b2564bc454d12b486972698c5)) (br 143 (k 8 17 0x4044b8cb0971726984e47d1324a4438f51722726184e44caae1320c47a8ad46c4cc454af2622eccb2543c44c4cb17653c9997b2263d45c93e9a89d9390bb21c6284593d22625254c9f16f2364bc9e92911532cbb12934caf1352f22f21655927246ccd15f2524d4f508d0932b4599392e4304578971592525d84ea722b41a62d48312e2e45185a86d2ec8113913a2b4b330d2109a9312765bcb913e13a578275290d22e44c8ab94b2de4ec644b486d296315291324e45c92e2c646c4e95e34c519862424bc988752be2bc5bc4e85aa426a44c4af1212a252c4e8af3d5290d32249c8cd2ed2b0cd12e13e4ac989161e42ec98955564448f514d10e32c6188a8752bc2b4659330af12630cb1976b791e12632c698af18626a32c6194f5344049888983aa62b48f22260fc3182495722a4f4bc9ea4481893503134c449328d8bc9551550b2958ac95a53425c9c8a330c7a89f2e4d1) (br 117 (k 7 14 0x4a45693515d2b24045693911b3345549c8b927a4cc808958991a62d8934d41d49489915a7a9662d42045985f0fa284448f112b16a9489592916626c5a9822e49f0a794b2ba9493915b1ea2b5211592725989ca6a264186204948931662752b12b2de4ccad83d2aa2ed2130495) (k 8 18 0x14f0f25441e4831292a62a220441ade9584e95325621c4c8b91e2ab87a8951a243416a1e4832022b44358319a438c68c516a2543f8f12642d43d456a4294a362762a23d425c83096908991391329a84192b23653d0d10d344af0d11020ee2049330a2a229862a72404a312112b2aa4f46887890d334898ea10d0ea6893913d2263444093e5a8b38b90b92cc4f90d14717298a6a6989a92118351c4f8a095340476c868f11a63346885788f10e26ca791325a1f4348951d43344d8c619aafa720cd4844386909f22618c43abe54d590c11e221a26c3e88744c3191221a4843e88d121564564b50ea5944f8d310d2965a4434b50aa27c6988d2a61d5314a4bb))))
(br 143 (br 83 (k 7 14 0x3c4af0f651c8d8cd0979592aa26e51cab916264930ad25e4f9a60ee2b42f95715569c1643d8971824045687a91e12e1ec3f8d918212e21c5914d4044886095a8d92a1321324bc830790ee489011351b220c9c9650ee3147aa52122364b92ccc304118628e4c4bc87525227d352aa484484459232764dc7889f19a5689a87f0874ec4a44aa8e46c57923224cb) (br 87 (k 8 16 0x2742e88b2521822743989712126a4bc91a524f82d0972524984992f13e1265c92923607725e6891e4389189d09f17224c9d88f25c438c13ac628aa95d2de4e44b8732a62e41d41aca98f62ed2f13b06a27625d1516a49818a9d9296246c89da6227e4aca98d113a5343a85d0f62649709b8f109d1e21ccd38d29d9531dc9f34c54c918b3a524544f49d0732a644c0fa4a4a316312220d532264fa6a13e22c44c47b0e908d10bb26a344b59312522b2614688908d128c3982b87334c3443dade9d93915527213e9fa469b9961225fc809390f527a2449ca424ac244ac97f2024e49589c92b06d3b0eb2365449f9390bb2c617643a421ea4045dcbb12e1763b8c14ad2910113b2524bc5bd3f2729593224268c4c8bb27e256276404ab94d5bc5d93a1265644b92b13aa985344a92e60cc48d91764051b344c3) (k 7 15 0x4dc438b48e62741541f8972e48984d4b93649487a8b30e64ac25c9795f28e1f9293042eca398b10e5bc609d63142d45981e88927228e52c7f17626a4bc6894725cb793f0972721ec1ed5f1464bc4d5472744f49d8971470fa564318994fc979653c51325225228c7889489726a345473acd31371590d21e41d44087b224a787889a88e53c911472c61169f90e8992913916627a9d92313a4a44f4948d38d32764a53f51c6896f3accb))) (br 117 (k 6 13 0x13b2d21268d88f2722e4274999391726984c90330c5d84fa522724f4478f5132274818f11a63448709590146c5c8bb13a1321b423c751764b88704913a13a4ac8d89930c7892aab8c1) (k 8 17 0x34460c419652a24f53911b4043343f95140c594a8898a724f52b11b21a40c545950689354049592a2b225c1e96a3d44893211e274788b5106484aa89f88d29e5555b14f364234aa92b25a5a4aba0213a3c4aaa7a139274869a29d83e8970963044c8832724042d4b295d12a54c314b2a5653d0d4a43348193d11321a4d44e96d2624ec5c8ac9311594f55509b91b2da9e9654acd11212061a22d4931512064e5131b24c46a42e92b27a344348910891328993125c14c5a9311422643e8345311fc4190e4f9a612e0a46c859142244364274418772b225cd1112388c11310d126a4843b89d57c9f11e12e40c4f87e0b46188683724240c0e8d113e224224688d61dc418958d12e42be3342d8ee04a1544e87d0ee1c43a9a22248f21c434d39312b24dcc29654a4bb)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (Nat.lor (Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 136)).1 (Nat.shiftLeft 1 139), ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 136)).2).1 (Nat.shiftLeft 1 97), (Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 136)).1 (Nat.shiftLeft 1 139), ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 136)).2).2) :=
(br 172
(br 92
(br 91 (k 6 12 0x1021542f84d25243c8a89688f25e4ec64c8321edc8f511a47c0a6174928554b41e4931a20da0f42a8d147cd3) (k 8 24 0x272454788469350e67a89b15a344948bb1632721e23650315a1a65d86c9391e21cc688bb23d0707f23e484478ad0933c472847c3953926a434908ba1ca3c4949321220bc4c88311a154348790da1fc1f95a698f51350e624c2487b11f126234f520e6c94e1220d42a9150d32aa3949c8909552720aa6a1060bd6512505921e51caa8aa388a795522a272054aaa6a748728a38a641c689320812c25b4d69713d48390d0e22ccb2808a5a479394488b349443cab93f25a2ae2ec4890f62c868598f52f2434878710553529a24a5c4a394d0e22cce90bb29a788818b282f394a68b32aa4d53912d48454cb78a996f53c3645d9ea8f8ba3020544b4369031d20f64c9ca1662043689b20c054913143c46898114722a494911ea36434494a1e23e1fcbb234970e50662b48791f0871e443c9111e1261c4489630d226c478e52ecef))
(br 120
(br 89 (k 6 15 0x59cad93b25d35017d3929a434a092e26c1ec913144ec5049f90f26a594974547a8c10b74b4948488b1a2a1547a8479612c61e42a8f543cd9) (br 119 (k 6 10 0x1a651c87929143594594a3aae58c608ad893aaa5c4878499762826293914f21e9495e21e304978d32424d53b) (br 129 (k 7 16 0xba8b514f2ca4ec9c83913b02658d3523c978408130a65fc18c3682a8fe4d92e15e23ca70750751642bc19a0226c5a9763d45942e897a4256c4e52d3142ec9c9071ea6c85394129a334b393f27641c59ca7a5aa389c8812ce5346c8f528e4bd0f) (k 8 19 0xa725e26c4397912f1b229cd316e272554a3a5a58c23c2c9011a618a1c8431010724d47f0aa8750ba9fab61a655c2c90124c23d470d912655c3d94e05d22aaa86c9294e4a389314755c554af8609572a65cc43a9e69a0e15f07f2ae21d4f34c5a96e2522b62f25342119130a276aa9792ce5cc538ab93b0856304910e2642b86b0d233416c2089719a1a44c8b518a3d8b70bd010b711a11a2a87f08f16a1fc990b631448c4388d29c74c971d43140a88d047ac641caa92f27214f454031b29a8468492ce314392441d49c83a94e1fc3145a8e92445b9065785782985d0e624451c6c89b1d45a89090d26a244cd23c234c115a09255c2bcf50724542bc4d8ea1b43496e5d8ee20e5048692326a29aa392914726a17651cb394f4a429c3a9b2d492d05d15a2dc1c86294d2522cb2226a55c9d8d913b25a3649788f20c51c8a9222b4e914f21e1361dc8799924466839ac62d45d89d89da424a4d340481))))
(br 134
(br 104 (k 6 10 0x6d16e25c408698931b223c8d09711a23c4d9752aa5947508f2b6234498971765049c84d8990ba1d45d89740535) (br 128 (k 7 16 0x24e4e43988716e53c878d32c623c16a1fc668330722348f1852525748a9412722d47b08d2dc554948bda725cd2f12312e264208c514e2340e4913942449187d05b264468a71b41392521a5812de4ec87a9e0a61ac4b92f16e1dd731224a95e21e4a49c8bb07b0692dc949a60f620c388c512a3944789c8711cab08532bc9306b14e5bca69410da43ccb) (k 8 18 0x5e4e526a2c643c539a60ee2dc39447ac25a88397624e61c9697315f25a5cd6308f43c50c9f96324a6a45d90f09c25a4fce51432ec83a462c249cae96f2a625a57d3912724656c97a9a5b95e0da51c2bc4a89716a878e50c897643c6993f1ca2c8878b51ca4c92614e24ca390f32c53c4c8770f617c978bb12f27209c4091e1254e49a9470a793928e0aa9624a5da5a29a4a41d48f12a26a394bd96f4e4a3a7e24a53c969b930a204a68770e21ec104d488aae64a9a608d0ea478991220ba6143d839ae258c3e92f196368468a694325e4949c89323ce515b04784120d4f03bb3eb992a5783e8b30e227e4548108f0be50ce50e512a1ca4b43f8952e64b8b325e32c4143c20ca713b0954e451c9da2a28e9fa0e6c941)))
(br 148
(br 64 (k 8 18 0x8d15a1b42b4748592021c4690fa2ba4948ab161042968096f2fe4fcc520e24252c928ad20234c29eaf89743d730908ae34c23c4d85b16e1dc1d43b869254970b703111e1dc292ec5a83d9b907912e5b8a711e4185699533a53cb08b70690e2b28879612b65fc9fa6a3686984516a51cb198a14e25ca394f2ca2fe9a8c541d2d1472fe4043c8a590128e61cb99a61a629d630bb0ea2963bc478a724258dbf3ac25d3f47c1ca29e878209060831047507b1663688d25c3948787b10f10634c410ee5383996522a4fcb18a724a839b20e64045685b32c3641e49f83d89f9067292e2b4f5) (br 91 (k 8 16 0x13605e20c3b9812c29c85989543c264ad28e12ead90709c97643c2d425d2d2ca418c52c2578b18b525e4b44b85d95e7a8cb12f2b654ca78c11a64b4bf85d95b58c34c5da968f8968af28e4045687f22a0aa2341f4348fe2d43a97622a0d29684d29618c8f8b325c25c748bb0fe2d42c87915a0f620c838b50bb16a9a85f0c625c3a92a0ea5948f8bb2c226c569de1e89e8b7a7222a5d8298430aa1ec1d43d9612344c869394534a78770ea4a84c8ad2c220c1d4b98ad27a4a8a7a6a968254af1063accb49c8f) (br 73 (k 7 16 0x594b988316a0a727220c3fa7e3a4758d3394569010e515a1c483883a465d94b0d307f0ae3046994b20c23c4e44aa7a234a5961394808578132fe2963ac5a85712e34c8306d17f2544696139480b262f83047293922a5d8af96f2f615a3992f34ca58b34941e4368118d353c4d8ad0ad0e214e2bc8f0f615a1cc5a8af53c4d92a2fe584a793528e778479962cd0f) (k 8 21 0x23e25a5fc6997630a3d5630d32b45389399d11e47d0121e1a64fcb087f24a47ca58b98bb1a647ca5a0227e29d631dc15c578468991d21d24b8bb0fe09225c4c96a4786d13627a1eca588d2861d23694e2b4e507f1d65989c97323e5fc879de29e12e62c4c86b14e728b30a76ec778af04c8da26c568951dea185a8772022b4758b332c2bc5d8772fe8384e1ca3d49f92d23e23e6eca188f27e34ca707941c27a96a1e27252cef196a382a8c9a6a124b183da724948a8dc9761e44549910633a534c59792e6494ad8bb11a11a56ca18696646144c8f51ec4182318a7286d1011823948a8a197658c9512522a2544e4bd93f0e658c418952bc6c8eb29c2ca4b56316d16d30a4789b10e58cbb41c5bcaf96724a2e659d4309912a7291f3bd23))))
(br 169 (br 57 (k 8 18 0x831761d42ec6c86c91a7283c8ee0ae1d42c6969391249505d10e1dc138391ca4c8688bb08d3944a9261612ca969430931669284aa723448a89ca0205d2ca689152bd0f13f25e2b48f8aa89515a4788306887720c134752bd070759032ae4fd3d2f24548790112d484aa84c826aca2343948a8b5664454929071b243c495bc45492921202ad8748d91994051f18523e23c55c478b7a723b89ca0e2ce5e4478b32b6b08ba24c970b50ea23eaa8d111f25e808ad8950fe7283d87120245449a1e23e2fe454ad82f25c498ad41c81) (br 64 (k 7 17 0x4ece528e1ca59466a7a4543052511f1a151c29e9694723e9e91508d25a395253a42ecad94718a382928b350447d0119d2aa4b44bc389365cc53caa901585211232aa386554929152b652cb0a424b46889288d202485410a788f23e4b9d25b859871286494a791504f176154b29610ea3d4979433424948a91e4050f155246344a08aa8d32c690890a4a8389192f23e344ef) (k 8 16 0x12124a4e48a8e90c12423a5c50e9202364818d11ca25d6513f0e23946c91a0a243c3f8af1d4488a791523e3223652513938257480a8215a43caa8a39ca968a595b27e2cc4a9151152da1e58d2c64e47285ba02908922722d4b28d9122454808c89472463bc48c80b262492d0d104f0f22d44b90628e7290117c4b4909392825b8c98e51a2132018ef0f22444d9011d209a4047496e364750af1764e44e52d22a87b3227240c5d8b325a494a08d90b727a1e45689107517f5049ca4a234e50f51b23944b9a240456c2f90116e4949693b48561))) (br 176 (br 64 (k 8 20 0xf510312e2dc9d95532a314918d30552aa2b4229650492ca62a5a24e8a8728312e21228aa6a748bb0f208188f4f4e522a2ec699712fe30e56c819412be2e256d154fc56c9f98358c11e2b64fcb1a6a454a711521e22ad092e9385d8728bb08f2b63a80e8e90f61c46d25c11ead87d29d2d20e18232c41907176919b20da4b4499070692aa1d49aa8268810e1fd033945a9151762064ec8a8b5176b189e93b2822d45da4e48d0114b10657c8792d1bd3064b460a7a3129a93b08320e25ca393d2ca305411de9285a8ef1731ea40d1513b1a62d5011551222b45d9030b722a50c9f8491ea4949dab66a44ed011a521) (k 8 17 0x2be2424043925a3041389e89e93555425d4714118524a6c9760d216a3a8bb06b1762341d46088d126af96e15e56c609471764ba021e44049a8791d22d43049a8b51d20a947072488ad1dc4049e89e88d15a7590f0b882f29e1ccb18532449c87110322a49c9f9392c61cccb95b1d4189b2599431572964ec4f53928e43c5d8a19231d649ca59352b64ed212827787489b16e272248510538291d2405350a2494909392344b8494968830e67a88d0ea14c3b84d87716e53449a024e4908f209a94f25aa681907f3a44d9011743a42490318c90877244e51351061d4dc9852064f4758f528e0aa504969212725d8e50330f23944687d1572723a903364d1)) (br 64 (k 7 16 0x1272064ec9189122a15a9283895d1ca3488d0cd34443c4b8b312514e50448abe20c8396306b2ec12e968550ea689a90f524a1d42f93f0fe389b21263ac8189d93f2da8f8e517635640c75963176394a0b5227e58c2a8e29085a9631763950109525a3947595524a1b23f8728530be1a42442688d0ea6c87725ce9) (k 8 19 0x578c10690e62bce51221ca51c2bc3d062245392ba25a2ccb28469ca494d9115272534aa8954043949694d12a40cb28751ea688b68f51a2404729150ea9089c94d1ea58c838ad12212629ce51663bc3444849c8b52ec6c89088aa720ee3443d88d1e50115a244cd0d12ca2d43445a90640425c759ca2f814c358f522a1a47783d1063447295e0fe1ec3186925c758358692ecb70992421e4538ef11525a3948093927a3bc748a7166344150c122a4b49087909907912e8091f29a4b44d1363444b45a8eb3a4b71b23a89394725a22aa794d2aa4e4b1a1ecc8aa94d24a4b4578e528222a494728393322b66643888d12a575413042bca793f2c62ec9c90316320620ca78ad12f23e40cbb56c122148974544d8e54848784845d8992dca59031270e529a5748a8b54e4a0a9e2064d88f95a808a391511524a1d55d33229e52c9296527214ea09a10e951ce536449))))))))
(br 154
(br 148
(br 122 (k 6 12 0x14d2fe51c9e8b18bb28e1766bc58d4d53d2d1632be5844089711b4f48f85da9e29d210bb2c613a1ec95a9e2564b8a752c12423c2f92e51ccc8ad96320e51c6594e2b53f) (br 117 (k 7 14 0x14c8f1712ba25c958bb254418a7841d21604ada9a2e66053d27e29e5949f851ca596e6ecc98b092b14e4f4e55cc9305d9635749590728e4fc9ca3e2c253c9f85b8a716a23ce514f20e6f4208ea05247cb08b92ed2d1471022cccb) (br 147 (k 7 17 0xaf27e2ba6c8ae95b2c2b98f11632ba5ec8d97f2f2704869612724fc9eaca2c251cbf93f36e20c968b49e215d27e5797f1e22e658c368d91e2d58a79633823c52d1559514727a574a584aa0239452ca788221e2bc8090d7043943952128e43cc48e49611761fca3a0252c59cc19772d246cc996129a9e8aa322404f16040b646c3f96e3bc5a8771811e25ccb288695b2c2a693f2bc4545794f11e5d8fa17627443c418bb284584ad8a7364b9) (k 8 17 0x1b23329695d22a25a78866d5d22a4b46253913950cc18bb1911322bab98789734b450cd918317c24cb98c18e9132508832bd7b34c57c478cb25a4549c8bf87b1b2958969472f624cc498327a5c48a9650d315e1fd5d5cc6f4f143c25cbc8e51a6364968bb94316e3024e48093215c4b46987f272db8ad1de1833942b87f43d730878d32dc3b88f1b24b4f152c5cce79431d226c9c9071066648a8ad1652e6644b09cf2fe5ec65a1e15a69a7e0aa1f49692b0fe47c17c574a6a3e2541fc4c8410f4d32360b61cc6992d0fe59d0f1b212a5cc9f8770771e447ca38afa86434879a6538e192d1d25843e8710e612a1dc7491523c3d8ae8c484332a605935cc7882b65b961484c9847cca96eb3a9a33e9f91b11537a604af96518109d432bd63))))
(br 120 (br 128 (k 6 12 0x2d41fcba92725c1423e8910d25789d9630f22bcc089d0af1f4598ba98116a24c8193b29a3a491264554b386d3120c61b40d42299d29e348a786d0c651d5d30ad48b30d32761a4368590c62cc9112759539) (br 138 (k 7 13 0x14f276958af2b627656c8314f1de614910b19474ac3bd5b3022762bc8695b13a3e8912644ac9d8869851a66745795753cd90d32c620c578ef16624624c579221d21b4c18b336443c958ef17624cb958458c9d8af1272e641c9d99156cb09435a41d4ce8812d26a44c8595042e43ac5c9766243c8751225c521) (k 8 18 0x4fc669433826a48689fac25a450d8107314eb18530ee2bc2044988f2ec2e4669434e452c9696312d2c69c9412c20a62362f95f0f62dc2c65d91e23652c5b88d9252ce584f52563f85b9630f649c2ec8f0be1fd4f1dc0bb1a66cd4f2964ac939423ac498a18b710f2ba5d46996929655c3bae223d3b3bc49c5389d30a3ac509630538a160ca59672d24942094136453c575412ca5a43e9d21e4810eb1ea25a5cc584d798533e5d50f16125a83a9e81a8e1d2122538af98b1ea3f80ee81a7620cb191e2ba58c93a9e0ee778ba8cd175244c196725e19a3d4a715e6c820c2997f206275631ea2061b4409b211e5c976ad89b))) (br 134 (k 7 16 0x979612be2c29f94d1672962ecb192d27ea38a78cd1a62bc9593b286644a593f454aa8b89632c2264a3a82594ad8b192b33e57c9790f04990f1424b891189276584614c196149ca094d2bc26cd32c6b984a86d2822726f47d1221224e8b526501) (br 141 (k 6 12 0x13d07632c9f88a93d26449cc092b1424f46688a96530656c9592727a579b227a554a096913f2825a4971412aa578478b50fe25c968af3ac244578b558ce91ea04249427e728bb1d6244c08cd4f521) (br 92 (k 8 16 0xb195733a4949f93b2ba44c3acb8a9a1a625c779850eb29e3bc93142a38a793f226344878a72c66c88f94729e8a8a78d130e58c7292508f1ca50d1313b59c51c9d91327e53c43c7285523c539b22ae67c9f8eb2c68aac23022f2574b8a9e27e8995f2c634241ca18939031ca2dd1327ea38b99632ca8ab3214e2b4478e50913bc2343689151c8a8a112d27e58c2454722acc88a99925a20e398a111333249c975a444c9d94f27e58c9389da0628420c4b89145561072891584122b0925174468a195f29cd93a4494af94f1de1fc57c55c9c95f5a44fcadaf21de3d55d29a20e1ca2dcb199317640d4f29a12644d396651f0d33363acb18bb1431de47d691612b65a55d45521) (k 8 22 0x11a3ac578a13a41d4d921e2b45d844cd916a485810632762ccb18a387f1ca3b8cb06b0ee5792d0a38ee3bc59a721ca2cc968f227629ca78af21e1665d49d8531d43b9b2488418e912e3643c89121e4043bc344bb1d2364750c60ea2849f92d0f2568d20c258c499470722ec348758c61e461441969312594ad86917626cd11663e89e8969630752bc9f9b231e2bc348bb484f506930240c8a849176404a0843c2444789716e3c8878631a501081a424fcd2881ac68aa721221a42bcb193f0aa1a448a826c93a22a4f4aa9730fa4fc2a8e513d22aa094715729e534b18310e616c4993b0fe3ac698ef22a4b41cc5089724e3ac58c7787f22a48b2a27a4544b88087315a454b29a6114690731f4e91ea27e244ca94f12d1a653c729d212258c818d327e1064f43b9d25390f36481))))))
(br 148
(br 145
(br 119 (k 5 10 0x3f92b29e9e8a7a42274a3890982758c09391423ad27) (br 131 (k 7 13 0x11f1652c256cbd99123c0f52821ea504951026756f23d212722c62ca1b44089b2dc6282744f28212a1d44195f2c63991e8d8a70be2a624220db323e67c534b395327a4acf50bb53c25a5b4b19412ec958b79212a69c92a434af) (k 8 20 0x25a5fc4d96f12d10e5fcf12ec3d8eb1811ea51c154f110625a4f45d95f2727591e15a2f26049d172176454ae9731d6498758789767a8fe1212744546049093a57d1b17c4e51f10d0921e4234710fa0921a4ad91b0b63d85a89c94d282809151ea3725d91e2da2d454c9fa4a4547a93221a56c8f8b795f2f654cad9432420ee3d4a1b0a2861c424ada5048a9760ee1329e91528250d3914140459ca089d27a50d2b2542dc1d4991a722a50c9293f434314951b423c4a84aace4842824aca188d2541c41546924a47b022426044a94d083242cc9632ca50c2425ecc096729a9e95b286494b2a824ac3d9ea7295e12b30a4e4a193d1ec404cb11e27e49c7598223650c4a8cb364a7)))
(br 73 (br 117 (k 7 14 0x14b25e2f64bca59614e452d2b14b1072c254cb68bec9825c5aa563bc4e88f0972eca10a0a360f25cd4b0b51a69c8578e90f22643484093d2562744c92a1b4628a71727283683f87d1a4bb2dc4349f8c112a29c77852cf51961721ac539ca2ec7796e23e53c9c8ef0a721a2542f8ef20c468bb28547) (br 122 (k 6 12 0x14e16a29c5b0e52562747f07b08e53c1c4408a16cc1a4838f11322745c88d2dc46cb325c2d4b287f1e2236274788b203723c4b42a89d0e21cd6f08f30e57c8f92b1dd0712e5d85d87112d11a4845b9ca1e4af) (k 8 21 0x6c96f2724fc698368991060a61b44c8c51067295e404658728af11e4fcbf91b20e32c2d48f8d30b92c25a43b8831b21a4a088d15e23ce520232d9317c21c6983b89922a2d49728434cef0c10d2256578ad1de0730fa4a89ca2a478cb43c1545683b96a5b48a8c511f2c25b4c68cb05515a4f4b68b54b4404bfae625a4f42d6541fc418770761ca2d58d18a2022bd735942bc3687d2363048a8791ca4687286d22a3149e8698af12a0f4568bb0da39423ce905432c8f97325a5b49eb5a2de43c5d88d8bb21e5a8e510d3154d16d25a31472acae284684b4bb06d0f460b2a25a05441c8104f2e63b96a16915e574418a093923e675a91a4e512d29a1e48d8af3148a8cb6cc20c4091518a5c96e18243c968968879b2304aeb2a2e2404b5083272628e50832f650c4391f1de1fc5ecc688391e3947787f2ec2f86c97325a58465a1ec182851b3a547))) (br 163 (k 8 20 0x59d2d1ea1d2bf8d92e650c5c820c3aa5a5cc6c9431ea3045f0b52fe59c3d8d91b70f67a8fe24e3d4b994b0ee47886a7e47c5cc20c5f23e4fc4fc748ad21c2365d8e92c64fc8f41c2d45d847896a3649c9743c1e42390d29c29c2d99611a3a4928c505b2d453c7481511a4a82f88f24e46c7712b27a41c3b80a88d0ea4a8c524ab987287d1423143a450b0212e28425ceb17c7884a84b89527a748fe1d22843a4b513d1327291e17629659d79534314418ad2e45a4a69532c687a5a0b23948d88f05b1e218c46ca589d23c3f97623645417c4788e52c971710ee204b08e52d4f50b520e67ca78b197608cad89747c3accb2dc3d48d89f8b991e1dc869420a79ea8d97f17652d6724a47c5fc8d8d3286538cb0a715a21c58c58ca59276ac8f0c524a2d51b1968783c8d314e2b4b794f0ee2ec47c8f41c2711518a49443c93ae647cef) (br 235 (k 8 18 0x2e65ec56c72a5a47c5843acb09731ea1e87294f0fe2745091f0d357492a5e434c09271790d315a5c87d0ad1761d5611ea96a9632c58c4a84aa36484928b195b2c28a8b0a4e2c65b446c4e8d312e2bd6516321a2b4b097f454629252841f4408c68ad2542a84a95b3024346f4ad9713022a8ad2c2728c54b406654c9294b23c3f8eb25e106484928bb25c4549292d08f24a729652bc4952b3d465a82296154659792e66348f83aa5a5742baa083d172b18ae8a125a2f6958cb3ac4345a91512b2f669dad17625653c4aa82b68b987597b01ac495f282595274e40ac4e57b0da16ca58810e546c698ca9830d22d472834a5a47c505652ec62cc195b2966348f8d320c2bc6592d2ca8784a92d31a13a4b4e52724ac659d62e631a43d2d1732bc2cccb49c2bc4c89b10646c53852c3487523c3949d2ec52d2b3d53d) (br 217 (k 8 19 0x3ac4e84b89d23c7790f0972b634c3b86b14eb98b192725e4f49590f09512e0fa6b49907d25e4e4179252343ab520755bcc18d32f64bc959015b45bc7596d24e30654cb796724e9c93d604af1692725045cc3e9910aa4345ecc590d07612e254478e929a0ea5784aab62a9ca21e25c5d96921a52cb896a2e29eb2a27a56c4f416b2a52c5bc5a90753487b0216a2ecad97134a2b625e5fc5699153c9e8b51e2caada32a2b43c89d2e52d04910e29e4785b072b224f47f0bb0bb11ea787f2740d65d8f122a5789588315e1061a472976176256bd8364b8a592b12b15e054ad9714f44ac8d96d4bcb53d44f4db92d16f64c9595b12b27211e2e43d2b6a586285c96d32a2d46287a56d631632967aa3e2362b4878a70af12a47d4f1d63d4cb) (k 8 16 0x10f2c63c4938eb13d21e2543d92b2c65787494b2e25049ea5a29a4f49696347c2749699623e1b44e90d2ca494628418bb1de2bd41196132494628954e4454ae9ad12a2821dc508c51022754d06291524a395411850c22748a9254e49690f58c2546095b202938aac088092b23652c1fd0f0550b25d88d9390bb2e65945ed392564b44e95e43d6306d1022ec4e4a6a1a56d2703b13a2643d83da5656c2eca125a32ceb1f4196409390922723c90d1ad24e274b19210af19647c2a921654950950fa1e47885787923e4b4973145345d91f25a25e5c461c3f8995345cc6591f255392d56d0c514f29a1e45690f1429687f0c547cb911b09e1fc9584e85b1d65a8a588309b0a45c89907f14f29a8d9154ac9712b09525c789152bc5684d8b516d15e46c8a83a8294f49504d8ea4e87d2ecf5))))))
(br 160
(br 116 (k 8 14 0x29c809e240c8d8419231e2254d913d25e24c7884aa0e56c8088f1cc3c49f8629832b636478a9e3ac4acaa9016844ac9c92d0a11b24e45f1e20773c45fcb294f2068d8fe2369f8b09752aa5744a8d48a10e2a791323d471391b2404d48691424949307f2a61d62848f1e25b92e32a46c928a711e2b425c7513b24e60446c4b95f394ba88d849a8e365251544ac6c8751f45d4953042347789513912a399612564048d8f113d2c620cb095324a1f4788c52dcaf) (br 108 (k 8 15 0xd19732b6274958928e52da3d56107b11e7887292b1ea1ca10450a4a455a114f2a64b44945093a25a54c9c8939812262752519a40c8f12d24a24a409033c5470911322843988a8da4bc3949d19a2349314710217c978bb1472724bc498a12061424e4732764948f048ae64bc8a9252564e44ad3b25d0716334224a3948390351c3989304f1820d4b68928c58c158cb693b1964888307f24e1ea58d470e62843e88d12647ac232617c9596d14233449a3613224c7a9e25387893f12a3d42f9071769185099f14329e5d95b09a12a6743f95b1ca2649d12d27a594284b896360492a36132788cd1231ea44ca78911764ac9288d9250cc4944191b1e2cf8cd24caf) (br 156 (k 7 15 0x28e48cb08aa88d29a584919471264549d2a6097ada729152aa634a3a1a15e4344b8d313a24c154919ca5944a8b08413021f46685525a254a990d51c8a9a219a25a5c5250aa40c1b45990321a8082e8b7314f11693022462c89d24a28521) (k 8 17 0x494b283951b11b2ea49495b66684b0a7a45454cb096522a8087a89d3c42429e91520254c3d4aeac227a56c0c42e849202728cb1011cab291524a8d8a695b22a2364ac93915404659651824e82389d3c4b709b13a23c54cb693b101274971de2ca9283989d04baba1cc4e92d242ca92a2c24046749eb021a666a2a408688f11de30453c7aa564fc54c6096713a96a8e236664938cd09d19a5b85d1ea2a626c7a88f3944a82450312e20625d531250690b22dce512a8d89d21aa381982e8ea24414a2a0ba1a48d8b711e236b68cc9231d44a8f516d12a3d4a38ad13a9685789d27648d150cd15e3950d3445b4368cd0b2244c49693324344ec3698933248d153c45d4b688692211e48c4e8579031241225b5275e4cc9ca2461a4248914544aa0231499))))
(br 178 (br 128 (k 6 13 0xcd21e2ec4b98d16d2c649c3a8e65cc1dc348752c62ec5a83a95d2bc699e22ba55c409692c246c669390a38b754cb093901c65466ae69e87493b1534e49595d4544550d) (br 156 (k 8 16 0x48c3a93d1763941fc4f43b95e0ee4b8b33a43445d8729266c8684eb2c64ec5baa61b2454728ad16a1a2454228b50f23e8228d2b089290f1062cc3a8a39530ea20658c938bb11e394c091548cd116e4e88188993b07e1b4818818bb2b4554b6a564fd1f14325629cd913b2c647c91a2a12651c5ba4a2ce17c368b723e132758a11071de1de499a648cc52e43949e87520641c41c9d9b23a45c8a70e524a2d48187710f0b23453b24c731992fe584584759271fcae90320e59c3bc9d86d24e58c5a9430ea668478a15b45c84189b21e284574368cd0ba25c753141743a96d364f1) (k 7 18 0xf620c6c9030e629c389722b45a87d0ea1724ed1513b12644caaa4a29e9e85b8490ea1fc228690fa2d45783a87d3645685088d15a2969da7a455611790753a45c90f079172628bb29a3642646c8bb15a1d52d04189b3a4a99770f2236605552da3d4cc8d945461449d3f276454a194d0754b41d50d5842e24ec568b91ea63c4bcb7494a6ad2788d1))) (br 166 (br 144 (k 8 16 0x2361cad29612aa5d42bc5d9612aa29c41b6668464c819812de3348996125e25e53c3aa768087287329e2ec3a88393a25a4bcb699720ea9a3e2ea1f4aa89692f27620e4e95347c2ea148a10312c246c5a8552022856d4f4790b996e0e52e6af98148c4ec2bcb7226244d0a3e27a2ec5ec9189727a4ecb729e8089d89e9671a23bc3e89120e918c78c795f3529e91f20e5b93a29e3344890154c628aa87524678a7256c50c5d9a92762842dc6890747cb9) (k 8 21 0xef12a5b48987727e25c688cd1221a229c5b94f404a38d90838ef11e918b716a4e8c50692de5e424c8fa8e36424c8f8d927451c4188712e2844898a554b914f0668450621a4508916150110729e114b51b2554f10e51551ca9d9132c648c6c8b954c46c918950ea2764ac66ad22aa404918910d91824ac779952465549d8b891eb089faa67483455528e0aa15e3a8793a2254cc9ca2d451c3bd2316a2dc9d18a0cd3aca7aa69ca7a2de51caa8409532de51caa9720ea2bc29c3a9b24ac5a95508ab0868947122274da9551470c636462871166344b92a69c85d9032ea614598c51672aa4ac3e9031661a4b08bb3026546288a204f14b43649c88788796e30e5ec4c94b2c69588128e46c91a025850d)) (br 128 (k 6 13 0x6345b92f14b4ec992261e446d6919a1d22a664d3b2aa5846696323e8a9790b72de4548986594f27a9d92f1950fa50ca995525e3c9792469090d) (br 144 (k 7 16 0x14f2ba46c7594b1ca494b686594f2a65b4488b693a1cd1f18a25a29e15e685ad0ea16e3944e8ad1061d44083ab1eb7a7a2764f49f95347c4eca98f11028a87288d8a11263488a8fa3cad2302684918b71d614b16e53d8131eb79612da24616e48ca12da366274274b7246b0a2a31453c4e9251228f8f14e44b4244779073141ec5395710e23c568ef20e1ea53c839021ea4e49293b2ba4b4b747cb9) (k 8 17 0x24619a54c8f2c25b44f43e96d27424ca994b4341b4698392545b4868550f247ce50e50af454a387291548cd908992d47c274d911f2ba2285d04993b3948f8b32069283c92d16e284cd88f9a6244c52e454c494a98826543e89f8a589da465b48da7a3656117229e4f4758ae9251f448892aa65b4b08a98912c22a69196d1cc1ca2e84511a5ca727484fccb8ad25641cbcaaa3d4b08b90ad12257cd28b921e48c81a722ea0fe868b92062052d2d210258c6292f15e2ec1543b8c508a1d47a8991666649da5a5a55b1752726c8a58af10f15e9d8b727e0af554b18f52c2928d9454f1)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 ((Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 136)).1 (Nat.shiftLeft 1 139), ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 136)).2).1, Nat.lor (Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 136)).1 (Nat.shiftLeft 1 139), ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 136)).2).2 (Nat.shiftLeft 1 97)) :=
(br 105
(br 92 (k 8 17 0x1212c62b48392b14f15aa38584c891f4aca38eb2b29490d0a143c6885c43c92f1062b5391d215a20c74b164dc2ccb192f3c41a4d499d1062727898721e204688531d2a388a2726146887ba425c4a68af1072ae14c47cb32aa3442bc5c4b1a3e4ecaa9471a29588993b29e4dc585470934a4688692b42845793b1a287a6a2a87894b2a64dc9d8418872564ec6925224c878368f143459a4a12e53caa8af2564a43c4a39252844844c8e91163e84591a1063a49c93b2b22bc68a1e2421fc53c4993b1023451f25256a2a0da4d44393b13a49424c3f92d1429c89795915a5844ac4e8ad46cae9390990f2b983688b1021344996104d12656a5a2de574a69390aa174af4a41fc0243b05e11c4c85689d0f2498319160de4e4831352ba25caa8d124a4853b47ce5) (br 102 (k 7 15 0x7f29e0bb15a929210bb4d51f0934044ec4b893055202484a694124a24c8914e458469352025988787908930e1fcac86d21e1e5372de3c4504909151260f43a8b325c5690215924c2c90f18222c5384e51516a4ad011e2868809651023c48692116a454758808f215e3c4438eb2651b) (br 137 (k 7 19 0x6145d9412424d4569650e907f3045689f5845ccc08368cb2aa55ca595f27a909410d12422d49ea5a20217c9e98725e3ac5689f1761f48fa6e408b294127651c9792d0968750d2104950d6284448772424dcb292527617129a4ed2113b2caa0a02578eb3c45945a8c11832f62849d9370bb574af9574050d) (br 117 (k 8 17 0x950fe154ac96d1471f42543f9a51ee4ac9c90d5fc1f4b6a5e21a2425bc78a2a2cc9e8b793751c53a760410aa1a44a9154a4255472424e4a105f2aa6584e92b0da5787493d236434788b891b26a112284a09e226a32d2951c57827a4e9d24341a42a8b502d0aa2749310d2bd294ac1d4b28ac92b4d44dcb296d05388922d472aa7882096d2b261478a1a9c8b21261fc1fcb30fa0a12f22bcf12422044987f2aa1f4869120fa274b78c121a4e42da154631262bd294ac4aca38cb1420b41b43c80b05a484748892041544a93a9e93e1594f44e9212364349c82493d13a32a46c868814b40749314e595293943a44493922a46c9a92127a25e4e8f716113a4848d9391a4ad) (br 157 (k 6 11 0x12126a24c9e91f0432a60bc8783a92a27d1509525c29e5c51511f1d44e8ab96f16f45420c892e62424e51f1264a8564aa9391068f8ee7884a9371892ae4e56f15707d4e44487924c564565394550d) (k 8 16 0x890530864a98f2821ec508394830fc2784f82907721e1bccf8aa5d84043a8590ba13c1d85f2543d9650da4b8604b28a0a568092d14d0b62d48aa5216a9081a4aa8970de0de419652ec4946c60cac8c1a6a12a0fc564b797b0693021dce531a968b982943c4dc5a8e530212a4e42688d0da604b2876aea522ba564169394550d14114d27a9c88aa422e65848799524207f2543699563ca09154a4084ab92d0da4ac8791505e7489b92128227c3e89536a05511a1f4808e513e1bcbb624b985209e2ec1fc9521a8d8972741e43f88f9060b62ec3f95905312e5748323e3a89d07f28220c9693923e0cc299350551ec771632ba4dc9698d08d27227c41b0a2e61fc969812ba58d350830ea5acb989a8751fc21cbb0ee8089a814877086c7a2a3363364b4aaa5e4e51f254f1))))))
(br 101
(br 102 (k 5 10 0x4987515a2a454c9b90d0a69c8598890ee18ca98939022728691b4042de2a48995e204568808a946d21) (br 122 (k 8 21 0x3b96f2fe57c4386f11e0dc95e8d99f0de5fcaf8871d645493a4611b1524548f20c2d41e8890830ee478a924c10e49c832be0b649c3a8771d62f85d8dea38838a922a49caf88315e4f8b30930931161dcbb0de27cad0349520ec2544388b24e2be574432ae478308430c61a49d09d1521bc4591b0690fa1bc5306f18d530690c22742a43b91e4984e8690de8989a94105d10e1a41bc438af24e479764184e9271272263ac969762bc9f02d8611165d89f0de224ad4848782bd412365642a8611022d4d1) (br 117 (k 7 16 0x26e314838b9a1a13748cb69072e614c868b31d41d449a8e2741bc968530c625a23c932ec48c274a98891262555f15341c6349c95e2cc9f16f2a64dcaa8c508d0fa27423c950da12a23c812ec2742751511512a4b457a524f91b48414e25429c5aa721b4a38ea2042045b49d12a4b4448a90fa2bc9f3a42ecad) (k 8 18 0x13918a1d24e49d01643d87510c8f12d0f22a48a93a2825bc4eaae28222c5d8230ea8da4615243cae92306946c0d21d42f85912aae91b23c8309d09d1524e4431392c2274aa90d0a6ab9372a643c2a4218952a622c3450d20d3b0d10c21e44e8770c617c2788b0bb12a4b49c94115529a2ec9694113d4e406b2ba80ab6b085da524784e4da8aa2b61646b2742ca5050146c8695e2366bc2545949d21a23c8dade0d64ec4595511eadae69389316606b1762a43b95e27c22c438e90864083b85f2e24e87b8a391f2ec52c1b88f12d2822749c86f2ec8709d23e0f43a89f2bd531351ee26a938579a2868cf91f2ca61c61d4b4dd13))))
(br 104 (br 119 (k 6 13 0x24220cab95b27a578a921e15a52cab8568f726c4989a96323e484bb21e6688a83199a8d89d90244c1ca454af21e23e5349a915484b9) (k 8 19 0xb187b2b64ec8f87292620caf0c225c3d4a91272aa53c4ed2d22a5a824c919552e658c8788a8a927258c49a9e57856cc887d2bc5089b166938f55844e43a98d0fa594978930b50ea43d3b1ea2cc4bccd54c67c899ab19a2cc4b9470a11d45484d9730f221c5481908254cc09273948a853caaa2a44c668898b31260929a8a919a9c889a9a8086685084795e3a84987f152729155050d12d2c616a499151230c6404a68b349c5049394d26a6684b9ea8d84b94d332624b48448cd0b2a09021261265785519a2cc4ed150930aa3d4394af29a9097212a1741984a87520c3e89308a937624a38970ac9351ac4b937484f50a086e4bc4d93905b48c4999a10e234578750fa11a3d434a4615e1f42a98516a26d6f49c25c548930fa48c9383e8b50da898bc9712ca5648083e9ee66a1a1524545345491548c498479230c611e48c31a029384997933458cad9ea8d81fcab9650da898cd11312647d01204bb)) (br 98 (br 117 (k 8 19 0x778950ba1b4348891425c424c96b0250422c3489914225441d3721a1265b4318b326e1425cd0d175290af21a4ec2e9230f62cc449ee0990de5c8b18894a44bcaa9373bc59aca1424b53d12f14e0f218c378b319a3e8991420d263c599ee4341e49c83c91b5cca58a12c62ba14c979632464f48d95e948c109725228457a829584a9210f21f44387f0f63bc4a4348e9136458991023046687883d8f10d629c4d8b54b44ac8d90d1e2578a148c2244d9630fa48c3f92f0994ec508c62b651c8693d24220513139276434aa9663a817c378c10fea792f08b4ec2de4d87b10e25c5c95e0f62049e90d2825081a42f87f53c9794b08b4ec204a793d236434a08b52844e4a593b142b18c629e21a2645ca760d2434168b92bc50a46242256949b913229e4b4b287f132458af0a110e1ec2d0da2543049096d302574349411d21fc458b91810be484748a125c8124ce5) (k 8 17 0x1ec3c4b299d2ae0a625c218f6b795b126142224458931551128f90f2b64353b0932722ca61c3492b1e243c728890930a21ec9f142578a787b09d9ca17d5721e46c4e48a9291322048d89c84325252c8d8f6a992e2ccb903587b2564b91b15e43c3c4933342e4284972c62465645c95328253c9093b2b6434af27a898668891d22544f8a10e527630480921142b0893953226304968b34342b24487d14e0f218c668972264d83c86d0690790be4d85914211217c5094d29e1f95e51c53cac8458a154ca691325c8307d132598729591321f43687f24a47c8a93908b0da579d21ca0790de4583c936394af1429097225a334908b946cf7)) (br 102 (k 8 15 0x8f84691f2ba4d4a38691541a4958b34941267795a1ee2cd0f05511e3d4454b29251ea124bc8d222a20475152a08898f51351ea4994d0930ee478ad09c8ad21e498752763d429c49a6aa384d4b3126102304568392da5da3e7888989329625c25c449e22045c87895a46c4e44ec9c893454eb08983a9160cc7796f12648caf0af41c0ee22c8f15a26a8f9e21592c68f90229e5351b2ed21054a822aaa684550d4e448c1f4468772bc8f8b291f26e18c22c40a1a46d1501c8490b61742caca5c4b52ed01) (br 122 (k 7 15 0x2ecae9472c25bc2a8971613dc5a48aa6e1595747d09925422c4b9372c2408d49991324dcb088112a4e89d84189508a2044f9522a64dcad8cc9752f2554895041f42eca591525a169370ea28257c75902aca420d25a4aa9612f25c45495929a1129689b0893acf1) (br 117 (k 7 14 0x4994e26c5991b1122745484e9614b4868478810a73941d44e92d51c7b9d20d2554868b50aa7883486d1321e24f8ac95d16a2248d8415943e87887516649c264448810da2549b1760e911e728d21f52d04a9ca1a4448b50fa12a654750f14b48d95e9489e8950a931e4bc9b91b2bc2ed2d0e54ed21) (k 8 17 0xb1a4223c249011d22756121a0ba23c4e90d08b14e56474a7a51c879de3c412a9684f88f13a434f71669389496305225c3e886839256ae89e89723e908a0a2a12a242cf88a963256ae83ea360e51a49720c3c48682a8590ea0b48f0de08c4191b48c1f42c8a90aa5643488f24c4544d9292de4f49587b14123658c8a90d1e24ac8307b10610c869151e258cada46778b79732a61652ec72a524349581688f15239456447906979ee2c648ca694124243448480895115152869ee9d84792f2764049591b159276b192308f21a11e4b48691b48cbb1e29395e3724dc908929e24344b49794723e3e84a92128e4d84aa0217647c5795b14b4f4909de24a4342bca990d5048f9273dd13))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_7 : ClosedState 238 (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 136)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 139)) :=
(br 119
(br 137 (k 6 13 0x14247c4e96121a23e3b85c91f11f30e62c872ce3f87891f2ce578a698f19a594b08a693a3c46291507515a2bca149c9d8b7) (br 134 (k 6 12 0x17128e53450c9fa423949884d49110622a60481a4216a0ee9d8cd1462bd311642548a89f8cd13a1d64189b09d244579e215e9893226a2e24ec909ca5c89087f2ce4fc1ec98941574308a79311d61fd2728e28529) (br 129 (k 8 22 0x2a24e498898898879265b913110c3f86693b1a24c56f2be22a4e4b19412625d4c295d1a2b0a8e2b228e344ae95b122989210af1224d56149c51c3d87f0f248451c48ac22b4a716724a16a57c4d95b2de614b39a724a5ac53ac616a154b889130a2e29294d2da9c83a95a4ac28cc095919a5d4569852ce5949297754429c715592fa24cb28a129a628a68b5122614ba92b0a729a628ad0910f20f228d3d4e5473c4594b086d24a45449ca316122a2c63c49893b4d4939220f14fca882545a9252fa4395f58c504788c52caa38c58c52be5349d81b395592043944ec98a721222b4688e52644bc4ecb29613129e89da72455471391e2584585652424d5272744c44882d93f0ae1ac1b91f08656c93a6a4844e4908a32b28a8a392723c3148a8f124e4c4909351fc4544c93b29cb9) (k 7 13 0x4d49c9410f22e44c82e4a12b21dd1f12b1724a44e9392e62722d46689d12950ca794128427443a3e758ba81f13a252b985ca3e3043043349325253c7f4fc21c8f93f1d629c5049c8a710eac8608912642441444c85930220d5916e7889097716e3c49d0eb16f2724fd2b4a4af12912951cb18aa8d12425844e9292bd27))))
(br 131 (br 104 (k 6 12 0x40c4bc3788f0872542a93a13a24cad84aa06a98b915529a564b094112b3d4b2a5a15959493a1a23e54c5649c9765045191b24e9a8868c29614e47a8b913554521) (br 129 (k 8 17 0x15125a484bb9932ecb186c95151c58c498a3aae28c938a3a9e3785d98d28e6dc63474a5a48467d3913d49d2f0d92ae2749c8a394f2ae5ca3e1762443c8609321225649a87315a28c5da8216124e5a92d19b4d4e90791ea2d5211272b2584979534e44e51f0752ca4947a8b905a1714d4b19d24083a4c11322d49c89d2548f0e92b2334608ac93921a5b49396b2a22e52f2762de51c7a93b2c6276608952723348f1391b28f94e2820dab897f0510ea4f4a084a8d25d92b08725e6fc938b09532b29093b4e4af) (k 8 16 0x4d44192b12b2da24c9a9762521e4a895518a3d5591271223147a97211e564488398911295bcaf0af1e2534aaa4e0b529e948c12ec8d8938bb15e494d909915f21c484948928c52b22649d8d919ab195e26a5051b12949c494a093515913553d291725d8da2524ac488d917228223cb68932b22e46c976176484629551e2365270d90ea8d9028687a91b24e6bc3d8a712723674941021cb1aeaac8a728226a5bcd287518a51d29434504544a696314d2a2d787a89325ab69412ec24c9689d0e21bc938c12b44a4c088696710e2be58cb7a525d8b98cb2c6304aba4eac89483b9672a6ac86293d1965bd272ae14224cab9769ca422ae484504dc9292422ae7aade16e5cc3789d14e4ed390af2be21cce90d1ea4d4bb4ac95))) (br 91 (k 8 19 0xae8990de5341991309e28c39490941146d3886a361a24347291b176af84eca69551764850d22646c9c8f12bc21c9a8812524ec4d494a2a44c8d8f168c284ab95f0e521a3c4af1572262ec8a8792361848f0409152ae9088a9a225223c9a94d4344f5ec3944e8f110e27a2ec5395f5ccab861cd099b5bccf8a72be9d8a68b78992525acb08e52aa5fc5395f1d69da1a1a23c51b15b29a2b62ec2744d6708093521a4b47f13623c668e5182598be95924e4d4a78812a65cc968f112d2ca2a6404a38ad127394789322e51b0d11721fc518b344c958939011265949688d9412de4c4a694719a3149917286a5e2b626a5646891e4ac9c89d15f2725bd291352c63944e84a9594a4af1462cd1f) (br 87 (br 143 (k 5 10 0x9f9031031b2a996713522a4e4988951ca11322aa98d921c9d14e26225659c952b229d29) (br 151 (k 7 15 0x13f1763650d14f176314508832724ac7a9e246c404908d12a61768d8731e2ab8b795f36e1cc564f115911e3584790d2ed7710d2363c420cab8aba363c444c868f11ac55c7f6acb395b068939226226ab90d2ee4791b2ec870bb27e484535031132745cc57c8717653450cb79321a26ca1a37e21aad96f1a22ed1b10d26a21c909392b678a4e11e3d47892b0d9434a7) (k 8 20 0x7f2b2454a789d20230a4549fa5222a44d3523623629c3f95914d242314989222525649096f16136e63d3b4044d48a8bc94f25a808c1242aa88d97627653ca192d0912c650cd91821229089aa6218a04e4d49d8770c55ed0122a948bb1b44d49495927e252484acae60d24a44196a4aa1a2420b43689518a50412a0743695b25a4f45a90d30a0dadc9324d43c4234368951325bcb2a7a4355f13d2c25bc5397f1325053b4044849a86293d2cab097d0cb4fc4d4be8da2553913512a4e4b591b2ed031412424044053914129e534ad9132724c8818992264e8d90a193f4845cd314346dc809671671ec9e9414a4e505da064e48a880915274202818d92264556109911e174554b28ea2c69a9154344d48a90146cd1))) (k 7 13 0xeb0772c24a44d49493d25a8d939202598a30cb2c64f4aa8aa93d16f4ec94a029089e8c508f12a46c4b498a8e4e54d15a0c119a28c8f1724fd3b40c27e1bc9487f28c6c8c103b8fe0ea50c8da7e29a97936868264758d91663d4b92024a51f)))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 121 closedC1_1 (br 133 closedC1_2 (br 130 closedC1_3 (br 136 closedC1_4 (br 139 (br 97 closedC1_5 closedC1_6) closedC1_7)))))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 hF
  have hn : ¬ Goal 238 c := by
    rintro ⟨b, a, d, hd, hlt, h⟩
    have had : a < 238 ∧ d < 238 := by cases b <;> simp at hlt <;> omega
    exact hav b ⟨a, had.1⟩ ⟨d, had.2⟩ hd hlt fun t ht => h ⟨t, by cases b <;> simp at ht <;> omega⟩ ht
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  subst hFmem
  have h106 : c 106 = false := hFq (106, false) (by simp)
  have h100 : c 100 = false := hFq (100, false) (by simp)
  have h88 : c 88 = true := hFq (88, true) (by simp)
  have h103 : c 103 = false := hFq (103, false) (by simp)
  have h115 : c 115 = false := hFq (115, false) (by simp)
  have h109 : c 109 = false := hFq (109, false) (by simp)
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h88)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h103) h115) h109)
  exact closedC1 c hn f1 f2

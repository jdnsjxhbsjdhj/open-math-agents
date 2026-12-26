import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1.R1.H2`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 141), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 92)) (Nat.shiftLeft 1 134))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 132), rootC1.2) :=
(br 115
(br 119 (k 8 21 0x5d458c398bb4f45d42986508a1b460cb2902284548548b717629c7295726e9ea6627a2a4ba8e51429094b0bb49ca285684195e22ca989b0b28a710e33c6b92516e2b56115e16e2bc2e9822b654d414f41ae33c5b873282a98a707910e35c56a86a585d88d1423045497d2ba90a5217619e47c2ec6b8cf2ee23c608b714e504ae9851329e85d93716ea58871372b5550c116e2ecae9a929627a4391f282b28538cf0aa1946caea888b28ab9336a4939451ca17620c52cc58be14e20c8747c4cc538430a61aca98bb24e35d5b0bb4dd2f) (k 8 15 0x8f977182328851af584ae897a8a55461c609451451ea6b8b2a5e33ca3a7a25e514aaa8218623c4d8651764bc9188b15e27a5489993f08247c654c89414f426c5d8af2142a8af88b27e33c4f44395f19e26dd917148c8109d0b2244c89232a5551370ca2824cc910aa28454aea495211232c24a48f93d25e2824f49904f0fe49ca592f09909e429421163d4a70790de22c9b0eb1365189094707328e5053d25e0fe1cc6513613247c9294d2824bcd912f24414c8f8f527a32c9f96709e92f1cca71365185188f10626cb730c47c9789b07a88729c9785b8fa1c44d91a0de54c919472fe52c51890abe47c534c295f2ce979425d8a588706513a4dd2f04d94621c97a5220e4ccba94326e55497a821af2a663cc1ac226429cbd87111e264b2a8e5049784392f2853d2a4e5))
(br 145 (k 8 18 0x10e20e5b9012522664a4a099e266404b8a5e2ae32c8082ed5514e838c290533c5cd2f20426c8095728253c504314808b726654d4f33c9494322c15b29e2dd4120a9b8a72ee1ec334245111765cd2f18628a4cc9797715e59cabaa65994724e1222bc429512c2444348d913a14710e29ca09525348899a2a232cb79112be54ca6985484938c325e9f88085d86928a4049796e4fc54ca391111a29e5cc88a5e6786798941c939a21ea332484599374bcb3927252494504ae9a316e59c21c5193732cb2a0e4fce5) (br 136 (k 8 17 0x628931d64cc2b8bb0eb14f21c33a3e4dc6584991f11e19c5d8cb26e8784c88d12b1652568faee66c5d8cb29c3ac3a8cd18a2145196e2ca2145752f28244c554c29b2334334538791222ed2133c2745389b10627a3043f94f54c47d471d616e53c579531b26b84e85520a614ba8c510a3ac6b8398cb0d628c508ad1d655c539264fd210b70ce23cb395714e4fc9b96612224ca08cd08f0ca29c4285d93a26d2133c8b1572aa5d49589b17629e59424c8988f15a52ca78b30d71d63044eaa69e8af89315129e57d2150453c57c931669b96e2824f45d95d0bb21432951085176c28598d9136284908651323ad7509d30a484c54bc214488a591325e1d4ad13725e29c8997113d2e25693a13a2dc33976679de0c32bc458579264cc4ac574a69531865790f1de2425544d92f0a13bc8791a5d85b89b33c54ca38c3274d1) (br 130 (k 8 16 0xa12ca4ac9f8930671763ac499374bc4bd270bb24224c9b8cb0ce49ca913f24e18654c499764dc998cb34445821c958b34bc614b09212562ca4acce95b23e4852f0931327298632ca707d10221c2bc8f89322c51c999d630c1ec2eca12e25844d8c339429e979374841965d947344b70a72a626e6c8cd17609d14e9f8b8922684c095215a53caa8a79555344d86925254c29c549574fc1ecb08694dc53c4288113a2b4b494b29a54c549574bd2112f0f655c54cad17651c1849e93f24254ca9344cf0398cf19622d21186364d7) (br 148 (br 144 (k 6 17 0x33a0ae6799b09b2d2544ae86d15a2cc518a91d6152578cf4bc6584989b1761fc478b325e618ca94114223e1425b88f99e9e8c33144bc5385d94f18a2cc46a3e32ce5) (br 114 (k 6 16 0x5485ba4e3bc30c6a4a596e28eb888f96f12628c4d88511e146658a943c1065ba4e19d2e2514b73bc30c7a8b729e979021322044d8ef1522cc518c88c882252c5196124c208d9196a08a08c31d632c518bb24e51c71) (k 8 17 0x4bc8f83994e4cca38978a11ea6b8a39d612629cb38a332c21c928f50872bc43c8f94e41c4bc4d93f23e758a38f535c24c4cc5396743c7585b8af35c8b186958a295b2820ae2ec8f95b29e23c67a5e256a584bccf23e4aca5b0e11a47c4c8bb0ce32d670cf29627a3143a9451ea978608bb4aca70eb18250430d2b2dc3144291f18232d27146598a294b1822ec22c579672a6418539664cc61c514b70ce2ec539262825849f91f0c295a5944e8c516e2a48f8bb52ccf08713229c9e89b1ae2cc758c11b223e544608ca3520ba33d912a24284e97b1263648f8438d71b229ca88538791d61cc438d76752b27aa285d8450a15ccb28a286d34217626c59aa224c6790ac282a45d942364c54bcef))) (k 7 13 0x4044f4cfaae2dc3346c821aca56c89a7e2961d4429650ad2f2614b899a2e252c4893a26e2ccbb3bc1793228f94f10a7793727e2025953d16527a2caae9752e222626ca2a7ea09522022fa24446a3e214579510af26e4e8bb0578a9514ba87509d5353d344574ba8c526e53ca98d398929a23c6295347d21))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).1 (Nat.shiftLeft 1 122), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).2) :=
(br 136
(br 104 (k 7 18 0x1170c33069a94914632c1ec4292312622a214919712d25849f94d29256c9aa2e1621f44291325e59c518a10ce61856c508550fa588890c326a56c99a1e24c8991f2ec4f491a6e11228ccb2bc47c898958ab99125643c8fa6a4549182488d13622449a7a1062bc918d644ca497618653c2253d15b43c53cb19872b62bc3289b4dc9192f28cb7) (br 89 (k 7 13 0x17652caf8a32ae4bc4bc60a2e19c9987595f1e61864fc8f9492524cd1509119a4bc4a4978cd45c8992610e43c3391f12624624c8f88733489976578658bb1622b63cc5da4627a959290f32ca19ca895f2b64cd0f05b26a26a4f56b0fe22a7994b2be2ed1f1772529794e0ce2143f94b29228c8789e8cd4d4948898650ad23e304cd0ce214c313d13d252979d632cb7) (k 8 19 0x6b25215cce97115326e59c7f18b2fe4dca99260730be6087f0932e21fcaf0f653860c4995e1bc9e97630a2ec4c8ad15e3ad1f1462c6614498ad13228c438a493d1264dc5195e0892ed4f1d65b8c197128e26660ca3a520e651c578f329cd721e1364dc4788716e39c2ec05e2dc9b2ceae94f26e16461c3f8b71364685d2c46b89b90f2e648c3053f29c32c8794f16e3ac6b8671351ad29a4d53729219cbb30aad84796319a54c5894f05394f2ecb719635c75a8e1422c4ba89b14e5ec3393f2564dc4fce88492fe50c9594b30a4dd5514f26ea4a2a2ce29c8a8b114f27a21c738a72fe5d8d707322a75a528b913)))
(br 168
(k 7 19 0x14e4cc3d8f327e24c5b94f23e1ee15e2dc53a3e23ea394f2ec6b8eb11f28c4dc5d8f728e4fca78a314b14694a920de4dca794718229c5d9b243c1424949e99a2ec8788f14e2a65941f4a287f1269791511e53c9fa922dc2ec10a5dd2f2bca58979672c253ca48cb0f67b8799771624bc2c4979491427594b2dd292cc0a123e55c49a6a5b94725e68903)
(br 148
(br 114 (k 8 17 0x4982d16f1f422849c2991e4fca7845c9394e26d6723428c9788f88f0f23648b92f30c136364c89861f42c88526410475873021c9796e5388f1b232c7d13628c0f62dc46ac228c4d945194429524088916727e26ccd88b22e24c5484588324e23c29cb786b2a44d96e0933dc1d43f96e5982f89311f11a4789b1b22cc419861461745988f13614647c7b84f16623c752ec22c3983f8f70ba23cbb1d64496210a32c4088d11225624c2784d9862a44796210a234448a328a10a1f4b288911a659ee26471) (br 89 (k 7 13 0x3a8c322e1747591517629a52c9385191f2ec6192f27e538318931764cca59353dc4bc56c97945302248b794f24e4bca32dc284458a31961ec0824acb889790e2843e95214221c4d9465b8454938a110e1cca30791461cc43952539022a6234578c30c311a2043c8a902293f22e2847f49c7b94e29e3cc578c31ed6111725e4fc3f97126a3dc7589392f27e5189f839ade14e27e584b489b5bc7d266074289522ecb1) (br 84 (br 88 (k 6 11 0x7b2561fc5d8eb0e60f6578928bb06b4d43d96522a4fc8f06b22a23ccb0a394b27e438af29c1643889fac25a44583d8e608b5844d8712044788f92f29e19629d3f11eb284d56137a5a45c4a993f41c8f9654947d) (br 80 (k 7 19 0x39c6b8a341c0922f8935bc3986b1761ee35c5787991e1ee35c57b022ec590492041bc18c4988f14e358d70731ae0e6739461ec5152f0510d635c1ac35c8f0e64551706b4fc4fc73946bc8c98733320d42c979042124d09b534a604b08bc8c0af6585650346d11511a3dc5786b07f11a2043096e24cad0eb1ae3644d8bb0b08bb4d46b8e722e7b81ad4529e3dcd0a5e3e8be8a593d4949792b27e1f485) (br 176 (k 7 12 0x67cb7a7a1e4a58f70bf8af08aa989e8af2353508d0e711a2bd3d2b62be2157d1851ced896552427aa999b2ee2bc3c8e707d26a2bcf76bc59c39cf708d52ca38b594722e9e8399232ca49c65a7e1ee1f4438ad07914627a52ca49815944506f09617c3e91a4094e27a2bc439671b226c538a315f12629ca78af5247b) (k 8 15 0x2ec45492945093246b288a15e23c3689915a0fa2ec3687311e4389b1ae28ce725e1ec3dc5b8830be14b4f439d451234fca716f1ee1ee5699625e3e8d098b20e4f4478978e71261263dccb16e5686c89b1ce32c7d0444fc979432a632c5b8b195308b2c6c8a7ae085b8a30e63063dc398a30c26582f84392f2ce5b84188f2f6518da2c629c5b85ba5e3289b0b719639cc596310e35a32cd91f54914522a674ca97d26a3dc6449f96722e54cbe94532c9293d1c454c9a8438e75144d48ba7a153594beb8227a2dc5388d0e62143e8d70a3aa666c3d8d628c2f6738852fa43a9222e1ac5187b25626c7160481)))) (k 7 16 0x7b88713c50cb38e727e8a8229610932344d8e2578cb1ae296568508af11a538b713f29633e52c4da6a0ea5a4a69352b6cc8a98af2b652c5fc2360c364a722a5884196329a4fc4383996328610a41a2e3cc5694b0a71ad39c164851265d8a301987f0a2174318932ec518498eb09310e5d8a35c47116e22e454a681988713627a2e9763ac518a709b09261c3f96e58a561263aca98d728e39cbf93f1b20538c320e1fcb136442a2e2b481))))
(br 138 (k 7 16 0x2046888713d1ee0ccb724a2be26c5493d1a2348929862346044dc9e8a9204a39ce12b57ca98958a951cf306b16e2a63dcb18de334bf8608a91a24f46695e14e554a5abe18620d4f14b2be53ca99e619a3cc7398b29e3dd471452c61cc2a46b8d254c3348118630466c318a919a204b18d727e799070af27a304a39ce28d255c4998b88a39273cc9f90316664565) (br 146 (k 6 12 0x234538572fa4d5171ce27a43ca39531531522042897d1691b29aa2e22e4f4409ceb086688126a2ca20448a8e28c4d4b194512b2c6514514f31ce28c83935244bb5c45f451965266364c1) (br 154 (k 7 16 0x15f2965c4c086925e2e222c449ce3944bc738798e72ecb8ab621e4bcc18991ca2cd3328e256394598a58cd45c7b8598bb5c4d91913326046b8cc98145d3d19111e3cc7392f0f31ce4bca6ae215232ca38a32661174f465ae23dcd919329651466aca4087988ba1e2bc1aebd8af0c315e8b8f736424e548e7332b2ac21962cc9e89114b27a2cc4d9762bc618a39e64ccd1) (k 8 15 0xaf2a624e244a688f0a6893336514b29714bca72cc5d9470b710e23c5d96139423c87953126688798a7ad62bc598c319f28a6bcc8aa62ba2bc5487b84985d0b2334b315e2a4c14bc2a4c690f28e32c15e4899908d0d654976688a9999322065244b589b304b083596124e214c48c12a64586c8cb18626c49cc08d911a5390212f11a7b8993454d0af2d629cb48549750cd1ae2345488f364498f70b32a6644499b71ee3354517553d2f5c51714d28e24c998f70be22c25e728b722429ca382d2a4594a994d1cab0895899a5e3cc604d08468cb312548eb19a26d17204e7)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 122)).1 (Nat.shiftLeft 1 162), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 122)).2) :=
(br 128
(k 8 16 0x4cca38af10a54c44ca395333cb38a9966534a493d14714630c9393d2824dc47ca727e2bca6a5619e4f4d114f3023dc4496908f1ae52c678c0b369b95315318652cc897f4ac2cc4d95318652d7127e2ba52cb08f71a220656c3695f2ea57537256a08508b395e9ea2e0891a2aa83450316ea79370b9aaa2cc448ad25629c689e6206344b89571e630c57cba97d29a9b82bc619a253c17c67a06335552568b8348af15215e524688f35cc334d49b21c511a45ca9194264b88a95953d4bc52c67867a7a66c2bc59c938a75ec4da5e13647c878cf54c51cb38f31bb30a29259d3d4bca0a7e0f310ea48a70c514e3dd2716e54c2bc5b9d630c49ca593d19e4d9660bb32e43cb31ee22c28c578f71164fc8f9473ac2dcde986958658811660ae3cca4865a4e33c850d60ae32d7709b15e97859ca5996a99410791261964f4b3176604c345d29)
(br 148
(br 97 (k 7 14 0x284c88ad1714f4758a48d917621443a5e3041644e8b706e144428ad3223c87488f13245cb392711a29c5084148b9263a46f47492b29cc10870fa03a284af18a214d92cc5187389914e4f423ca3052132644288875c43c8e907914603a43c5b8e70a23287d079234408e930443c598e21464bca78e9504e5) (br 107 (k 8 18 0xa383d9832bca98b707f2a6364a4947142a794b1ee43c2dc2dc9798211e6c8658b70050c1524dc8469429e9410cf2922dc73a9645a2e08b1963e9ab0a22b47389a8e724a4547988225e26c9a91510e28c29cc19961361b44687d39d490ca1ce4d46288794f525810a31ce50c678cb29e5e4928a78c519e5c5811c45785793d09d19623468c2889d0b5790e260828c9f97918a0749593d15e7388d25e5089f8e71422bc52d5b03a494a7a82548939510e63025494107b2ca1cc1b8b73042741484118a5044682c8410f21c4ad09b0ca2a65258110e25e3883595b504a93642a43187314e50c1cc6c8ad14e31454a5e3dca10f72bcef) (br 117 (k 7 14 0x24e2848b88babe142214ae860a7a2a4ef0e50a9182544b8a92978e71271411828b91f27e4d46282e86b23e60c519052a4cb0e727e27a234388c12828b91f171142504748918832823a49e90a778168711263048f89f93316e979052a4af09914221c2dc4585b95f29e18ca31963f85715e22e49ca0953454132284548a22149323e1d215c57951314b3) (k 8 20 0x1f4438a085d26629c284cb9331ee1f46284b0f629c2b43588511a1f48359c24d3f39c28cb70c123e214a094f146414f30990a9983176524739233dc31442a7a508c112b505171410e21bc508cf1260743dc388a126a1641881d15a3649f8cf4544c873039136574798bb1443ccb38671761c43dd412ba284852cc6643f86b149214ae8bd9411532e2504608d92928b841895a665b83588548cf70f70ad2821c4508bb13a738c13a40ba5c43d92515a6089d18a2153d3bc41445c3785d05a0ba3287b20a21d3d2f24944f44692f12f414a10e725e1e4bd84524a4544bc5ba0a60835a82548b395d22e1ce5694911253c53c5b94926c21c408a716e09e32c5b8a72a43d8b32ca24639c749de13f48c3dd171492ce9786049a8e71f48bb5210e17639cafa2ecdb221ce4f49785b8e72b657d4908915e39cef684a107794917f17666c9f8829523bc512bcc10af16e2be8b93f50527))))
(br 116 (k 7 15 0x44c9b8a49133bc5453d0e520614229c819273bc5545988b1762143499e9182eca98f7266579410c62649f91f05d2464bca396516909b5249f92b0ad4dca392345462a064f41f41289b2ca4f4429250a13049389293d2bcef39c5a4598599862b44d830c959152ec4993724e32c2446192722a5988b2bc1549f9732262b44d99e3ad05) (br 160 (br 166 (k 0 0 0x0) (br 146 (k 6 13 0x6546c845312584448319731ce1945695128eb885c4ad2b64ac364c89750c2234758ef48c33cce9733cca91230af2be394759ce518c89751ae57c778f31962be3bce5256a58544ef2e22cd13) (k 8 17 0xe728e3acc192716e2bc5d85995d1ce2ec8b9031ae344a38eb4bc344b095d25e176938d71d639cf71471471b2bc8f706a5444499a1171ce3ac6b9ee30c5fc6195f1de3dd4b0b29470d24cc2bda32b46c84131215e3223dd231ceb08d19912a2284298f7312364b08410d44499aad843851d613224ccf313245d2b1371b25a4998d72a251c818579270d251c49cad94709b08b11a48af22cc779b2798f744c53cc895b132284569551532aa5cc939651ce3682e9172462345687392322ead88b8cf2469b891a9e548714d4871554509331ae5e473ae2206234b98a902a0d42289b15a9a8918afa0653c578b316e2aa48c9394f64439caf8f360ca31552a621c668eb2b60af56d171ce53cf70f322e53d4b0bb16e2cc6795344d15))) (br 164 (br 146 (k 6 13 0x8a91f27ab885b9675446b88a95b27a5ac52cafac21532bec299b3524acb38e79891ce66c6596738a4fd3d5c4644b3afa8b8a3) (br 130 (k 8 17 0x1632be32c6791f1e61e657c4d59b1ec3dcb393314245d530a91372ce9e8f72662062ec3693d13a26444aa22ce1a4a116e26e2ec8b8a11512ba3e93301d89b33d7b2ce68a5e26e2cc2dc6588b285650a10c4a5e594a71e61531365990314e11754c349a125e5e4b2952224cf1612a25b83495e668998a8a5e45c45c54c4995f13215cb33dc2cc4e93322a2dca895e7584e8bb1a255c3644ea2e2c227a0165096626c7294e1422ec598e513a5b98620645c4ac9f9864bcd7) (k 8 16 0x6b8af1510d4544650bb344344668579671764bc518604b3af6598d154418454859112544408549372c233c77927194669b226e49c2ec598cd545653cc758778a91d62b65946c9330af33c5c4a88cab986795117556c7b933584544a58f716e2ec8f9334ac4bc679910b5b025957912f19ea8936738939611b2334758b70c31b2ad8508d1136bca2e2e233caf8911522e257d4b2ce08f2ce29c4d8652a4a88668af19e599e62ce52c59c4d8bb18633c599e653d531a23dc52caf93f24e2ce31257d911a29a86894b2be29e334a5a564fd7145d150d134253cc085d0d74ac2bc878f354c8f927117117174a98d108a54419e644b322e32253cba8c12a22e84508d3459b1ca978db8d72ce15e174408c30c3151334451ca978eb1871ee5aca78b48c31022e8618bb19a344450d70cd176644b4a5e9593f22a8bae21323047797119e2cc799615953d))) (k 7 15 0xb325628c898898b364c408c312f226818578571ce234619762c220c4c8351031ae33cbc985234cd0852a63dc26466a6a22630d031ae828554c195348cb592f08d0cd17622ae227e82a7a2be4dcbb99912b2be799474944146789b8ef2ae43c9d14232c598f714605bae259c818f65ac4d4898732ee59ca193327ea987785baa61ec4c8cf48c16e47cbb09319e81a5e578518cb2461464fc339232bc4e90f30c54c978ef3acd1))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 122)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 162)).1 (Nat.shiftLeft 1 102), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 122)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 162)).2) :=
(br 136
(br 129 (k 6 13 0x11659cb78d928e18caf8598c345c0ca488851326783788b95e40422ccf15728e4dc31921256b19ae4bc2149788711527e2ccc30af12f132568bb162678679aea78679672ae4fca692118635d13) (k 8 19 0x1e635cb394914132a2b4be88520ab18798cf0915749b9432ae4fca09052c69185ec6c98328e56c238ad58d3513512635ceb0af0862dc589172be1443a88513626e47c5b97610a2b48a88b93724c588588a12ed4f27e3ac4f4358a722a5941ed6314729a574a08874fc7582b4a39173654f35d2b22614247cc386919e19e4aca78eb4146b8a70a70931d65688b8d7284488399172c2588bd8b715e29c6b99e9aa4221e26a8f8878878af26a36433a3e798539232ec9985393d24207a26cb892221445c45c9b2b4cf1371b223e30ca98a995e878b719e1372ec9983984933c6c83d85d29a4f46188d26636430446aca32b0a1422c41baea26627e574a69492f2594cf1172c46ca0a2665049b8c394933c33c488b76f419ea88b72820ea2aa78979532424d49b89a8c32dc4d44292130e2dccf44c33a5892b2924f4809173acb3))
(br 128
(br 144 (k 6 10 0x55c9f8b18b327e8b92f0d724627e2cd171771762cd2f534524a98b194945c818b990348c97854c8b9373cc9186b8eb166978aa24645cbb9b92a64bca490aaa8a9) (k 8 19 0x1d64bc998598711275cd5d0a314e368818d70bb12628c5b85b2146c90224e10349c9b524292d886129e2045249392f10226c518d740c890191661d42496212b322b88d91d25e429c518871162c4448da28e4cc498a314e40c36a920c224c1d4978d740c58835166aa8a15d454856d2f14e48c7594915b2e219e979232cc2e253451c5399e918d740c2bc9f92f4ad650f31d6282554569232bc15a54c5b9e62849190a4ac328568b110a204b89771662ae2cc498810892155545c54a7a2824cc468b70d624caf91f2a62bc678aa9650d22bc679534fc5995127a2a62bd2b1752be624aa8aaaf211226c4088d1424f4c684788915e57c4db12a484d8932b657c368812aa4f46144d94128624c59a929b97113d4ad1709331a674ba9271274f4a19812aa16ea99650b12ca554478b34fca88538cf26e4fd0348d15))
(br 144
(br 137 (k 5 11 0xc292526a59ca58929624fc4fc508b311e54c9285b8ad27a9aa3e33c9b8d7) (br 117 (k 5 14 0x29e524738b31330e70362249329e4bc8b89e9862cc828a12c48f8d7) (br 167 (k 7 15 0x24ccc87b1862864fd171334bc8f86791f6245bc9b90719d2e2c093d0bb5cc81857859126224589b914d19e99a5e1624dcb893f1811ae2c4b89734f51723eaa8a88b70f647c4084d962524818b31552b45249115216e524a193f22e41cc30af35d05) (k 8 18 0xa498524a4d42bc678ce21c08ccc95715a1943388724a27a9aa3e0cf504a4a6e0b60fa26db333a33c8189988b1061f455152146428a99411de2043e8c39362a4f330a19455c6793705db664f453971544604d99712869982a8b72f62a423a3e9a9ce14256cab8538551031ce4f4751e633d3710357c29c9b8bb19e41c5345345526a33cce9ce19e81aaa19428c5698531242a4625625630cb70ce2463cc2bc5499e5253709b146284578c341d0508f1222a4598ad0a11622dc678aa9252bc3289ba0e5d8c30cf15a5ccca89b15b14240ca4a6eb7a2e15a204478691ce244548828812824d4979170c63bc478691ce2a448aee40c40c568631222a40f622535063306285174f45b92f12525e9989a8b7a2e4956329cd7))))
(br 116
(k 7 13 0x48966264568af2f654c9a8498498b98a733c609de20e3bd0348c29caa867a4619e29c5688f15e9a8a08ef23e20461a560a74544d8ad28248d0328e2be2bc4389128e28c8f8f722a939ce30219e235712fa4d4609031422645387b93527a53c3589319e578578e714e3045689b24a30ca38cf50517)
(br 164
(br 167 (k 6 15 0x312644348af2a2312544a391725ec29650ccaca50473ccd8d98932be4f4baa6e15e284a99475c51720e8a88389b2ea594a89171ee3ac518a887b2dc508d715e30d05) (br 117 (k 5 8 0x1324ac618a91668a8958ef06b1265484289aa0a598c11ae7b91f) (br 147 (k 7 20 0x13651caf8af1461862645793d0ea55456d3528e6c91f1ee45457ca38f72a41a44292538e4d4cd8504c19b3176674af1666c89aa3e454a38378af16647ca93cc5cc9e86c97315528652cbc93f05e55ccd95f2ea1ce2cccdae68a95d0c316621492a7aa094d2fa32668cde9472aa55caf8af95b2564f47bb229aa2e1522be5944da6a5552f) (k 8 20 0x5044d90323e2ca2a4bd953116534d18f70ce63cab94723e4553d2561de2bc438c312226c2444d8cf1023d88f1411025b8a31030ce18c438a30762048f8678b091a1f5892aa57ca94d42045095510a2442392509923e5b849443885284af1821762dc8f9372cc194518b31611654ccb98b30b322a0a6bc9654d49b99e47ca93cc204e0941166614204489754acb39431a932656c33cab95b112175730af3645c4ad8c350c95a4a5342822dc892e226c9586795b1ee2249109b14e2a45b8c32e2a3a6a8b89584d8b31ee35c5b8af1ec2646b8bb166584a888a12215e6792b1125846b8d230d05))))
(br 160 (br 138 (k 8 18 0x33c3484f16e58c358eb0eb494604ad93d09939c498d91142bc39d371d635a938da2c6364489891426449ea6a13f30c24c6c99e35c5b90219e26e2bca786b1622849b1e624c7585396e26e22c4d91314f0d22bc9b93314e6b8b992326656ce74fc4dcb993d2b62463ccc88eb226358bc9370526a5894d4a913d1825c4ad8aa93d24e24e9285089306dbb1552c6d08b71d62c6624929572f23cc5b8f754c074b79551824dc8992714e9f89e9273223ac89a6a5982f86f08b95e55ccf84328e30c5d85f31e4d4af9ce1662b49195f28e4d4cf13519e2bcb1850ca394b26c67a2e6b845c2ccad15e22ccf28e4dc6ba9e44d03) (br 146 (k 7 14 0x1322bc408e726a45c2b4429171ce40c4f4b090315a5799e3045b8a18ad94345c5194e1662bc5b84c8cf4dca99470b99ad2e22b55b16f1ae674c695b1026c94745c33cce9712a62bc8b8778bb19eb99e6b1866c8ba7a51c4fc77843a7a264a385d9473cc8b9021ae10c8b8a728e2dc9e952938bb97119e54c9f8678af116674d728e898eb) (br 154 (k 8 18 0x14310206a21ca916e2669786c8cf0d940ca189b45c7b89e89e95b2ca364c49525c406c478ef19e2ed371ee11ea387b81d2e250d5f0e71ae364548678a31122dc5da6e57ca39e61b222467881aae3dc554ba9712661ee55c7799b2666cac20b31529b8cf31e9ea4617668cc09892ea3dc40c7baaa26c9594745d6319b37a6c4959832c22a4539170a71764ac5987394b142365170a72a53d11712f4f495a8e0e71761a5b325e35cf749c3bc2dcb320624e2b45d8b712616e598a38ad9472f2284599b2549e63dd130a922e2cc618a308f07e1d4619ce35ceb) (k 8 14 0x1a4498991222e60b628cb082912f5e46d1023648d0290e2a689795d2664ac45c938892f22f23692f2bc49c22c42aba24cb8875a2e2c667cb897325e959ce17725e60c6795b1d6ae8539c91c929e97a2eab8ea2a42a41b439c799061765344395e2a59909310e49c9194d1e6d08bb99724653d810f319e4bc4984c89363c24c81097b32b88bb8389a92f6724af126ae8ea25e48c4c87115e3cc3084d89315a33d5d2143cc978b315295aca12f1ce2b4712c2364309c912325e548c796f25e2cc54a560d22445887125e2cc4988b8e715a4ac45ca994f645712f21262444acb0ae24bc244349535e46d1d575)))) (k 7 14 0x19e3dc488a70f33bc4d89b90523e81856ae226e33ca38f744c19c478a713f2c639caf2066b8b88d714e9585d89b8ef3cc26c57a0a30ca390712b20651c829ae0cf33a778b32be47cab94744d25089176244538b111324a2159529a2e23bcad91329a4bcb32569e94f)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 122)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 162)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 122)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 162)).2 (Nat.shiftLeft 1 102)) :=
(br 72
(br 147 (br 164 (k 8 18 0x26a4f4778d72e632c21caf14740c0dc5d97910a55435d1506b9ad1769a87bafae891a0af2ec378eb19615e2ec690bb1fc5bcae95524a609031aea089a9472de28e4d4a08690fe9e92b1362b63a4be96726a40c278d12bc4fca58a135cc316f07e454ab96129e21c29c2e8e518235d4d0f22f62cc5d8d72e65853528e3025f4aface22a1ec8f94730e14e2bcd718230ca313d22a1de2ed352fa57d4b3cc2bcd48a307b91727e21d4145414669c57ab647c3dc79a8e9a94d39c1de729751892828b89f9a135a53cadba213a1f4cd97d2ce344e88d4b326c46ca6a97907) (k 8 17 0x14227a284bb2e61860fc25887286658599352fa214438a13bc2a41b48713630406c198cb1865895e26a4f4b08d90c114e104418872be6584195e7b8608c31422bcd720610e2a4ae9351032c44f4c19460af4f4439351464fc8194e1ca365070628d94f4ef17314250c18cb997651ca68eb3dd2308717d30c5d82e94227a3045d9de08f2de214a335c44c3142cc750924d492862925364ef1162a4af3cc2246c92b2961ee5554717d146554bc9353a252ca3a4a35228cb98f71124dc92935454e718f1ca18a53caa8e5744778d91551ce5acaf9032e636489a6a978ad93f1051cea383dd350eb17651d050cb1de91a7a7491f)) (br 137 (k 7 16 0x9a8672be55c9b8679a2454a686794b30e57cab8ef1ae4dd2128e26a51c9e92130257ca795726ea085ec448d14d4a690317327a2e655c629e6a0a5e3a44d44d4618671d655d2f0c38af27e485370b112f29e598c50c648457a06678aa8751d62c4478c52ae2824f49a95310e5784992118a5d85899e778908cf35d111571263cc6089e9572069788193727a55c45a225841366889d15e15e2ec2c457a06888e933c6b8e5152828f7) (br 117 (k 8 18 0x628b14ccad8468c545c1d28b9330f453c9a8c1a824949b849a923a43dc82854d4945d2b4548f88b89198a4cc48c2a89318a4cc3d23e0f7302919110571110f46d5bc1b49095b26e4944d88312130a49523222429de4bc314918498654d439c5883b454928738c523e24d2117d0ba2643e88f18a0ed492a44d48a89d08522a1949e89d24c2a49e93513a27a53cb197526e0d2645492ce8aa2e6884793d29e4fc8f83a93d2044f49188b1462c4c11a20c61bc478478c545c9195224a20c3a887246579961de30421c7b9526b89a93f25e1f4378c50fe3948f91110728c688a110725e47caf30c57ca9861887504889351912421d46596128221cc51054bc9983f9150ce8f821c5893545cef1630e65bc5cd5b08f10e15d3d16f4ac8a8ab9630e62a53517529e2a4439572825dcc7a5e2e60934bc8aa922c5053dcb3) (br 107 (k 8 15 0x24a1d4828c312130639cb59471e64bc4bc778a89030da4e921314494958812824843788f25e6189e94d28e4447389d16f2424f44790f30c4849e8f3305631ee538738c511e43ca793525e30c4d44d473a2250451c1f921182a785f40ca30cb14611228c6588bac653c28c999530de1ec738cf0f44d43cca790510658d171ce33d150c50de29e6787b1ce28d0322c5746282983f29e8b93510a0f645c41885484818f73bc9795e2560fc41ccf13632ca78b98b78ba26c5788729e9e89288f26a58c2f94f28c53c518f318a978f716f2063cc4ac6790e1e6518c51ee4f4454bea9ea489284398a1165bc8b86510a7392f2fa4d47b8f3484a9) (br 97 (k 7 13 0xca4ac4456f2be4844784ac68a2a364af0af19626c504368e548c4d4a1a424ace706f12b40c45cd120a8393d10714e51c7393507f25688a3e2e24d44d4629ca3448b9432564450f1412422428184987922a414d115d092364818bb1a29780ed5d16f15c8a90308e3451f0d115b2864f4a3a4647c8a90541c3447292b43d4f) (k 8 19 0x429913360ea2cce68d1143214279735345cc32ae219e2ecd488b15216633caa981152ba85d8ef1162a4c52b640d4104f10a9f8748ef206484b18aa94922a67cb32c29b92b0d12061712eaa094327ea88a0ab62a64fcbb96726e3bd3317530211659c83a9a0cab88659711125cc214cf0853bc688a920ea085cc7b16233c83aa29e8589031a2544519674552301ed6f206628498872c46c84dca4a2a154628872062cc95859a1e47c54cef2ec242ad96f21e47ccb0b12422cc8199e8889085318a554a089313d5746c9032ae2a62a481a461668888885d95d3441d8a920667a5e37659c67854cb8a7a8f92b10f28c59c369712ba978ab94d24627a5749fa2e4cc959162ba55c438bb10a59ca49333bc549e62ee54c7b8a9a2a1664bca696f08b524b0a2e0ba0b4338850ca25ea89613441fc448571369084491727e454a1a060d24543d8c50fa484aa95210e4ac549573cd05))))))
(br 192
(br 42
(br 137 (k 6 10 0x35c35ca3a824846290122a1e635c53c5793740c26e47ccf10a6888f8bb28255c6b9de888e505b8d72229a8e926649d05) (br 107 (k 7 15 0xc5292274379572dc1fc828a70d654c7b95e43c7387397f29e2b4314ad8568a14a48095e266404a31ee9084048288d2bc93a2e1ce4a44391526a41432c438cf29c414d91ee29e22c878c328c8118224e0ad1fc51ade26e4848295322ea78909011ce28caf1350d621c828d933d0311726a54416e1acc54a46c85b8f32661a4af1823dcef) (br 147 (k 7 14 0x1b239c60cb595f2bcf715551c28c3687d2ea52c7391728e1ce47cbc9eea48578f71a23cc519350c328e504738578e73dd491472d274a2a18629c6c8e709d1d22c4c526a149282578a72d21626287ba6a4583a4618b12ce56d1532a23e2b458a6a598738e91662ec9a923136778b98891411022c4a18e926ce54a42cc7495529a8289b97d32a4a501) (k 8 16 0x2a64cc818d119e5744cd9109328654c818ef484b38a30a12ea13a5d462ade56c81833d6316640d3714d28295a2e28220250c534398cf4cd212a259c59ca185d2a25048505d0da644b3a2a28d231530ef1fcce9430e9196284588731764ac59ca98b11d2778749672ccc51432825a432c679664cc83a2a948778a30ef29221d673cc4a4998f316e2664ac689032c44988513a828749232de484bf8908659462ae51c9b394554689612ce4ac5b84e8a720abf83643294e2cc508d157c2343f9030ca2742c44e9a257a2e0de40c2c44e9a2838414838cb4a47991128e15a9aa3e1822bc518bda6a40488a1e13a166438e520a1ca90894915121252a49432bc3cc888bb0728c117628d4928e948af47c2422c48a8e914647c37a524150710715e4450f53cc3))))
(br 62
(br 137 (k 6 15 0x1762bc9994710134624cbd96710e2cd370a39a25546288533c8182ecaa96e29650ccf24255cef10335c2746891f24251c548678a90af1ae4e86a24e428c53cc7282ec508a913a9a8d724e3a505) (br 147 (k 6 13 0x3dc548851d259c504a498a1b216458a9a2ce3947b96159455caa96529651ca08b295f28e60ca48b316120e948d73dc51c949612c5351472b6594a78e941459501) (br 107 (k 7 17 0x2a2554a493726a214314538d91525049a88512b26a40c778c11350a640c4e8f32a2404608b75dc6b26ea58af08b0e62048197508a224549110e720244555062a664048890a10222c7794b07796e3cd334d5210c31d625257a0a2c21947788720a29cf7) (br 117 (k 8 21 0x21c8b8a113a3047284792320a41c8b86f2a422c3691120a484689071a731a5cc44857126126688aa9410ca594a89111624d4ef48c152615292224149a93745c2c46287b95b2ce4284186f0a12744a4c513511e589527395e25251c588a3a0a4d4779111650a10d232c73a4259c9b901162414888a48f711e9a8ef0aa894a9290947202444b38b115f25659ca89471de9aaa6142484629351621524ace720a4453318c45c778a913a4a47b90148c204778a78cb1021844e86522c26a3dc328990f48289d2bc6084488b202394404f720a429265b84c90516247c508d115e618588a12922c2524f725610a829110850a110a5b9052823bc889672aea991f06525255c959852ea444828aba6a4dd170b730cb3) (k 7 12 0xa98b12ce33c5d4b795b1412222c5372568b813a1ec58a9a62821c5896e2cc67aca948aa9412ca5d458a4625659c998853cc3dca99172563cc679510cf1535252941445c8f895ace50c9183955b2022968fa42132284579d22c445c8394b4141a25951f22e43d350af18d504aa92b20a15e55c4791128e8f94310320a838b38af2222c50f53cc3)))))
(br 168
(k 0 0 0x0)
(br 52
(br 137 (k 6 15 0x19e2dc8f9531ca27a9a9370d92a62a4b28a38d706a9aa82314345012c24542a62345889d47c6b87588729633c20c6796b0ca908d728223e2ec9ea6a7789ba0627a2345685da6a5d4d1444828e9) (br 117 (br 97 (k 4 5 0xa11172746085888d23e304e5) (br 91 (k 7 19 0x51d3522a4dc4389aa921955049b93548454cb18b19535242244d8a12c62c49b9354846307b8892562be1f9155044ac9b83f16127a54c9ba6a909ce2e239c779332c65dcae98b35e67ca392711526a2b44d4ef112aa8a69754dc142454b11dea787794f0af1525884e88f112504508e726e9987289a8e5554509ee90a464042bc4d88f1ce29e2bcd70b13bd11) (k 8 15 0x81274609623446289a9470de1ce1845889d18a8b8839474142c5232a41fcad1491de5046888b197105162908479931a222c448749612924842249a91e7b8a088b4544dcb0949314931412224541d9211154d48345c2144689d1ee1ee5548a88b24c1954d0f615a2248708913a24c50ca0ade22e194a688711229a274c290a9e89b9050ce24d3348427499a2217129a68a02918428871ee56c628509494ac24c329351422c5210932924cc26c9d16234e629527395e2421bc319652664049a8ad20a3043048288715a6591104191545c3d8ef2bcd7))) (br 147 (k 8 20 0xf713a2de57453d5531432832aea29a3cc45d6f4ac3145385897635cef0f734434e438cb0e711e618ef3943bca58548618452745696217632c57caf1ae7ba6a1ae3dc5787b8c113a3648109b15e2147b8618851ee18d2334515040b5a2a44687784ea3e51d3512b15e8a87994d10a2e6694958c529a408d11ca2a4a59552be5f4b38ba0e622c5089d1ce32ca1820c8a89a39c9b9432bc6b9eea486b44d8a745ca38c3246394a49152fa584e90c192b2be5546888d454be96520680905) (k 8 19 0x504b190304f0f719e3a44ea826149b8652b65d52125611710e3bd3d15559c2ec468ef2aa2c44e9754851109d19e4044382e8cf2ce40443b0a594584808872ca504652ea2c43046c8189a259c808872068aa4610a4ac438c521e33c8f9331413bc549e60a9242679032563cd050e913523e908d912b20e47d0305d20e22a23c8f9350e2579010ca1fc428ad11a26cd104791726c879ca11147c8787f10522e8388195e16e3cc7288f21e50ca09071bd4f30c4f445ca91e62bc609051ee2662a54f11726e5c49993515218c6784e8cf21c314439711e62045d1432de13621cf358c3bcb1a9e22e1fc1ac77a6a33ca785d52c7ba820f322e4e8578c32c2575850ca2e245c328274af1962b450881152538548b72ce54cbba669a9051ee9084549ea6e15279a021de4844048a9330ba4ac628ef2148190515a234314428ad10e40c829b21de414c1444d7))))
(br 137 (k 7 15 0xd91ae3bc578c522a54c689010af15235d212c23944f4a393323e0cf0a64e87111a35c350cf0d71de33cd913a1461de33c710d91ae40c679012644689d594651531531ae30c6789b1462cd2120662a2220626c3449913a828e9) (br 117 (br 87 (k 7 13 0x18a24c414629162cc1c4588c51422243d1a220ab789d0b711a1ec4a43b1ee2643886b8710d445c9486ba7a47c505652023280e2949ce1268b98a24629e5549b8c54848b949414a9117112314588d116628431438865126224568da27515) (k 8 18 0x1492820a12b648529292455170a324640482a4e28e21c569171631264ccb70730a126e2f96628c919ee1461261422b4a918228cb71868391112118a22c394b722a146484c303d8c11262a4b710e30c5f39c48cb291520a20a4cc9b96630c888828a922e292414999372cc888a32461bc61894965186454e757d7f1172460f4608608a30b31fc9310524e48c1e996224394c31361027b9111211063048b8498c322e1ee224498de3989b39d6f0a90e520258854a422aa5348a93d2928289193728c888659471462e645c498a30932043787b11212cb73dd4f1491822b4594aa86f22a4156f1151524142a44ea2ea79ae0a4a6a51c8a9ce20e51c689862cc88a3e13a2a4508c10c14442dc6283d09e49c1949086f16e54873182394b311135cef)) (br 107 (k 8 19 0x93845a56574364ef0cb1420ac3986b0871de6c84c8338730d63649b196548af0af28d292061424cc4a45084b0865348b8c329c8184594116e578aa86719640c5084d8a121ca9146909011991121c436a221de28c4c8af206204114ae97d282264a922206b1ee778cb0d913a2a54128e40c28c4388d08d15a7790344480aca3287988b87b16ea587785b8ca438578a11524cc8b88ba52908878c31e62bca39463dc20ea194d29629c5b9471420d64845b83d8b711a578a339c6185792110e30d1706d2422344385b90f28d115dc2bc818f749d350de9552ea5254f0538d921d170c319e45c9aa063dd150c1222364194389172bc678938ad15e3050310322e5245b8d920505) (br 147 (k 8 23 0x14f16e1b232d472ce28618c598e72f66189b08929e0ae2e83894d2c430c4d9ca455170b31862d6534af2c25fcaf99133a41ca5a6a1ca6542c48f8731ce2ecc528615e47d353bc3bc438b719618a5347792b1732d63bcb794d29ec49072bc6185392b0da284468f713a1de2bc598a91ca26cb994f2de5748398a1362bc68907454455356442dc5184e8491524ac779352bc224c89b2aa86593d0ef26a28c6895e1464acc30f722a3144488b14614239c448a319651c870a320e618a6d98c18aaa8e26a8a8a1a52ce90350448c779471ca39c554728cb1861ca29a820e6574518b318610e45c7b8b11663bc4d9ca4152915528e4a5153a42ec578a111a6246084d89d2049582647b94f2bea09292cc274d108b1662bc448a903989b186798e728c2cc948e71612bcf74d4146a08d11474d5550f32c228432ce71363a42ec4e98672a920ba274688918ca594be8c51654a501) (k 8 19 0x13d2923a48d1121b43a49b8f74ac5243687b92b2b44ac8b8cf264509662744dcaa8e929233d0309d1463dcd10a324621c9e85d0a913d174808a6ac2b28ca24228432824c588fe778798498b10e63cc4381eb3ad39522cc8198a15a1c4a485987113622c58ae2674818f71962842a45089b1064e8990b715233cf3414394688ad16614d29232ca38b30ec7991115a4048194e26a454819492ae2dc6895e13228c5843191f2a6b797f2be52457d410c50730c217caf89b11a314e5484578ad9552923a490a067386892b06525657c5b8e71fc40ca09432561326895e8b8818d127a48c82a0e196364a48d12222cc8b8c111f0ba344af43c1bc4a4a38b61e6444bb1460cb63472a2e1465250f0831261fc6890309d634484a491525634481a3e18a8795e2464150753cc3)))))))))
(br 62
(br 212
(br 147 (k 7 14 0x6bc978bb2f61ce59d611a216648c48d6529260c3067b94b51d410a59ee51c8f9d228e45ca49751d2929051b218226c578851622843dca58828a74fc29c585bd1661322cc5389b5bc2243890a728508bb0af1ce2ec852de2de589deb284bcb59771492de77acaa685743715e9a9074a42142bc2cd2f12f48c7baca1ee1044d94b09b4fcae98d22e949693125d501) (br 117 (k 8 17 0x9b2422c4509250cb14247c779660ca3dc9987b93748c41841a2e22e68861966578509012225549287793305e30c3188f1ae4e8c21361b4394a108114f196204b70c21624d8a110518213c4d8a12cc8b0ef1a21a230c1d88f2c4508b309222e1944d88f2c648c2c4749de30c688b31421e95eae828443a56142444ef25e202688c313324659c8892f1290ef12648c612024448291620a4a4e51865b85b8498a14842dc4c9ee4448288f2cc8507f186264778b313635c7313725e4cc32c9f8e72c4d089998a47c51c4e91710e2c635c599ee08513a21c8baaa1ee32c9b95b4d52124aa0826a595053dc504929053148fa92404a9) (br 107 (k 7 18 0x9793519e45c508678e725e578908e72a422c9288720a4bc339211422dc3bcaf1212a4f314126a4a4888f725e998928cf26a504a38e70f248443a0625e3644383c8c12422644da06214c30f31474d4509511824dc6c92b20239c5945b8cb1429483c91159c578bf8ef1e629630cb718214e5bc3787b36e40caf1352a521081186365051eeb18618c12063dc6c89485b81b2061bc3da423dc9795e2a54f) (k 8 17 0x1ce45c2dc7392123e49482a961ce2048790722e59c584b385324226c8b88787f16e47d2b52d292461ca554554b290339c284428e72a24a4b28e918a83a8251c484a38d12065448f8599650e64a4af0e725257cc19512ca47ca39769a88b90325621c0b2a89552c42066791716e978a49371de2a4b996b1052be5dc56cd39952664153727e4052310127e8b89982a45d11729a6297697a422ce0849795d2a21d24bc4d89d3141624ccb78f73bc7492f0a10ce6643c8f70e21141b96f2cc83aca14232c4fc8b19e82a5215f2e23dc548f319eaa90125219e2a4524549034bc3bcf759474a821761e43387f1322144e85d9ca2aa30472a2e13a2de1ecab8b61265da3e23e10a31433917142598b712f27e45c80941344af1211a22148190541c5dc9f96720e2048b9112ea2c50f30d4f))))
(br 202
(br 137 (k 7 18 0xcf15e54c1ae49d3f2c652ca39532b62cc50444947545251ca344a686b94126e908a8a6a27e224688ce98713a3045989b8d126a8f96e0734d4428b31b26785789d40c21cab94119e15e2c48fa6a50cef12119e2dcd7444274ab93704ea223a45499e26e2cc54955266494b724e35d05) (br 147 (k 6 13 0x1651ce0c52a4b496212328e60cf74d4504929d253459cb093f2f666439c8f8538c11629f941574704cc95d5343bc598e51526748fa6a41d290598d12bcb485496240c748d90e948cb28f31652b651ca191f4a501) (br 117 (k 8 21 0x11e4947b8e913214c3d9331061c4919111a22cc8287b91f132394408b33041ec999231a230c438b311a0ec4784902f1120a426c811660ec24916166162b28e53040bc6889b11235c26c778d11290b222248c8b0da4146887791720a444a19011a2b4912124af1ca1ca6087aae89d0110423148089b0761244788b9412d2444748713bc45c889a226e18a2749b8a213a3bd112025b8b32142046088b16626c6b8e61966445b9650e73dc9290510a0cb16e2bcb0873933114b10b316e2bd2910a495411172824cc9182dc6591727e9aa52908919a22ce484628d7404a9) (k 8 19 0x5783d8b111a02ca70e715e1fc8f93215e13a2bd2b0a623c14c959ce15e27472a1eb084787f22e2cc3950f26c3644854328e40c82a0e24247c47ca8a1e282839a21de5c4aa8d115245ca695d0bb26e4cd7512b2661e64fc599174a491ace0bb2822344e94327e4cc80a4654c41d2913727e55ca0a2e9089595d1650e24043aa524dcf70ef28645ca88cf2825d4819d2242714958658cf4a474a0a25259c48c948af2425b82b8d12425bc818b72968f8478d127e2bc8190541c2969f9470c51623451143cc353c4048888190126608522c819012bc6082bc62a5254a421861de4852b1121962149a97118226a909521865ba9624219e45caf16e828f711116e1ce4d48b89aa52908398f30cb2ca94894a6a4854b09d2522044c8d94147bac620a33c7b86f0f63bc798a58c114b3bc4096e1e6242428d919e3dca953cd7))))
(br 137 (k 7 15 0x1ae2cca89851ca4049b8ad8d72a647c9ba420d115e6798f28e47d350b708fa6a504a395327e458d709d1ae4849ba062e647c9f957089504a79de1374d4429a2888778b305d8af166344cf1ae2dc1b4aaa22a08e50732063ac578b30779362cc578eb13aa08e51a249c40ca91d29aa5e2d21162bc8f89d2a255d1124a35d05) (br 147 (k 7 15 0xd12463ac2745d8af1a217469cf7162aa8a910a2961944592b24640c588f759457cc89551613065a4ba98951c3dca39d228e59479a921d28fa6a29259c6291f1b2152594594aa8e751cb111f3a52520a0b71e6b08ad92f4fc584214cc963524b495227e53ca09ca32e47cad9671ee2c4ef13f2ca124d88a93325a48f9074d529) (br 117 (k 8 17 0x589052ca314a792f15b3064bc8b94f20c4949a92929e9182bcc50c64047b9ae1ae45c48c6891e1bc5799611e32c4586b14729ed28494b294f4a4a3aa64041947b90148cb713515e4bc628a09624048f966282444aa925166344584508e90fe60c979252aa2c4809113042848095522249420a728a11621ae778d127461091973162a094f09d28e56c62961614ba95524a54ade1161a222ca911735c618b31cc2a4728404978cea82949ee3a4b38b38f75543a4a0a4a41485) (br 167 (k 7 15 0x25e26e818ef0aba5e66460a9226e4cc329712062a49188f9173322a491aaa41521111055484292889210d955454aea2227242eacaa08958b71612a47787bace1522dc799334bc7484c88b1692a44aca893f1d2b2a0a948829212521212525d85b2221bc3484e90a9784289d1763451f11f16f206484629662b65448f905344af11720a4a50716720e444baa1e618828cf1e64a4778f725e15e484b71651ee608629292a4d7) (k 8 18 0x45c6c87390722e58495a5211725247d2b52c918ad9552424a44a4e71252de594a88d925283a822ca5d45890351c3a45892115e25257c5797b30651d172a247c2bc43a1e9a89a88093525232c8185b8c31962ca4a4798832a48752c57894a42252204618d9414998b29053dc4848b9292663cc484979862644688912f3047b84088713622ca108f1865bcb710a206484a09352de214778f725e5789292b25e3dc2ca4d54b30a114328f725e31529137252808948f7484a95dcd7)))))))
(br 76
(k 0 0 0x0)
(br 52
(br 202
(br 147 (k 8 16 0xba9550a725650c3897914f1de9e90e0bb18226c619152bc1d45689d364b10778bb196344af1d67b9030ad09d06c4d85d89b1cc2dc5d91232c2aa9e95f10a224a68ba0c31769e8cb16326e8a90e26a394f739c898608af0ef29e22e9e90e28e03c548af0ef2ca3149292b1a23653d13d29e8a96217635c618b71a2899e62ba1dec79651152aa3bc5d18214e11a2744484f1a24dc4595e3acf748c4f4568af18214ed88829410eb1769aac2748628a92aa31e58cb99ee3a46c8578d11d2918899e629e364919371e64fc89a2a2ca3cc1a210a554a945c958f3117365414f501) (br 137 (k 6 14 0x578a59de54cb98a3a6a4dc689570bb16e5049a8d726e33c2a69f8b126e4d51f1529089b8d11525048aa021372bc6b8e488530a1766785693d19e2dca58bb47c2ec8fa6a77867a0616e4d42c4bb1d668a22206828e9) (br 117 (k 8 17 0x4e8d107ba2e48c48d2120a404a90d10ce21cad1152d25eca78f724226e1de7494d12b44593089162454c595f2423dc95b0607623c4990622a4f4282ab93f29e499052864cc9aaa62ca21c1eccf843ac622cf713a0d115263cf713a909110d122a504b38a910e80a461263dc23c4d8b14840ba314b118213a26c58a42549ce5786092126a4547b905222404d712526a314274148893dc609152ea2de2a4a79150c654c3945496f22a739621362745485489b13a9a84d89d09d3dc54a4613618c919372c68ba4212639c6b8b19233bd112025b8728d10ad2bcc3) (br 107 (k 7 16 0xad13a26a234a90628cf0d64ccd4952408c105d22a574b78f358c45d4f0a913f4ac3bd350871e63bc958e71474d56318253d4b1ee19e2a4ba8a59334d463c6793733a5ccab9e645c2243cc6b0ae125304548458a92bca70b71171ce2a53d33c2a6504f34cd770cf33230454a9e3dd210b715e60c5493d22a5042a4b28af28245c6c9e68087ba0a2063bc9082e8779820bab188729c628908a72dc1748a9330d640c778c51b24286c8872b511) (k 8 16 0x13d19e6a4818cb2c60ea40c40cb997526e4049fade2862ecc7953185372624851529ea4222a9589e8ef2ce32c9089b9331262b44e90333c58c9996e888779991755042dc689773125050113f59cb089e97709e2743d9571534cc8084e8aea7a2de4f555614baa429189593327e282778a93cc5c4aa95d0da2743d90309b484548688a92ae658f31d28288a9011d220247d2109b1622b49a88725651c8395f09d26a2b4a988511a5791f40c688749213941bc3f88f23e4fc958f30af3445049092b40c7290f53cc3)))))
(br 137 (k 7 16 0x6b8af2e64dc93849a6a55c4f45d9352b655cef1a223e35cba858a7e39430ca593f27a35d3526e2ae4f5414844846291540416e1d4758bb18a4f5014bc6c8ab93d26a2dca092f11f29e26c4bca0aae5d8cf0a135c2844794126a19c4d9371ae13635c274428c516252cef2dca391617632c5796718655ca39371ae8183285d88b27e4d497aea2b4c2885345111d226a1cc428630da4f44788b1ae3a505) (br 147 (k 8 20 0x1150c3063186c194d0ef15e51cd395d29a918a79570e5174589e610e15e3ac438578873cd830af30c21c6b87f51c55ca69552d2a7a2e9e8618d71ce24a1063bca7a7a51d1752c1ce2ec958d111620c8b95e32cb98eb1ae7b830ce515e2ca5aca38b58af555352065cd2f08518a204508e50c10ba534cc87795d152394c528e694b09ce45cba87b8e70ef15e9e9650c4a7a595413629a8c49652962c618a2e8a91692caa5a82305251353123043c92b2ca27a39c798a11473065947998254a2a3121e4d08f33454920a2fa28e4f53513d57460db11412061ee22c3c86717651c75a6ab09d23642924bc8a93f24609d15e5ccc18b145440a2e40c68a822565d4b28919752ca548814f501) (br 117 (k 8 15 0xe51525dca78628379520fe7b94f22c2a4438b10a913d45cf723c504a693d0f72de4dca689ea427791109093d3dc6291513d087126584a693f445230b118a2564d51520d171052425dc4fd232660ea24c9a94d22e68a5e11e20c4d8c51422822c4b88870f2285150c52144bcbb85d2c63dc4546285d21caf82e935182a4858a42549ce578318ad18240499845c7b86f2a4438ad32c45c3d8f720a4bcaf35c3dc9a89b9de53c3dcb992529e13a2bcaba7a8b87b98f26a2bca692b2be738919331ce978978a0a9e08f2ee7392f4ccad84dcb196715e73a7a9089089794f22a4988a93d26a2bcaf9473164bce75248082748516316277a225b85088f9a21823144291f394c3) (br 107 (k 8 17 0x52c4f5210998a74853528e1e46c8578aaa4268cbd94b1152964dc6ca6a2ca55d4d28e7988094910159c3c8c12562bc6c880a428b86c88526a2842bd2115a45c8184789b21d111ee19e2bc61a0a2de15e798cf22e22e39c8186293f4ac4f4549474d54b0a926a978f70e72c62bc818b198f26e40d5b020889116578c114231e2a4509352aeb18609869e89a8a92824bd331ee9089b93d26632c908b28c522e408c1206808d91211821b22bcad1422428188710304a11e174a70ce242304a39422dc8b1031b242a22bb84d9331e6454504819151de5689092f16e30c4088a88f2b4c110127a4447988890319e485051ee4bcaf08f2026c89592125e4cc4bcf32a54f) (k 8 20 0x4046298527e5d4ae9612e2524c494d0f72ea4fd2127a22e4fc8a9932562842c6909a224233d0344419e29ac2955484b291528227e57463d212ca504504629529ea46246222504d117b40d2f0a927a1c440c7b0d11522c51514d292624b092108b2469988ba7a658e94144ac998a927e414a092f3cc554c29712c65749f9370a159c959331ee3a444491985484ef11f0c520239d171b22ce55ca386f2be21c8389192b162314428a12bc8fa0620e11e524829012bc878ad23e4ac3c8810fe2144d9a213643ce512123e1fc3788f2924fc958f31210a6284318810fe8190f08f91e2844844088511e5d9a213643ce553cc3))))))
(br 137 (k 6 15 0x5bca59470b32aea08e51a21ae54c9a94b2ae4dca0a4226e504939474045049393545416e2ec4188b1464fc4292123e688498632428185d85d89318a2148f96e7786188b35d1105889d33c5192716e35d05) (br 147 (k 7 15 0x1031ce1ceba8818af1763bc4e8b713522a738a397522a7996213630c5b8d70ce39ca3a961b22cc53873a2a304758d710a7b88b91526e50caf94724a30451c5dac248c48d413a4a68389411ce136408a78ad26a26ca09663bc26c4294f23e72a521d23643dc6288110a3649f8d148c2c4f30b11e64fc599571b28a89f97d4a501) (br 117 (k 8 23 0x32c628d70fe134438830da1c4568d11660ce304368b31064989b0010521ac8f8e71064683888d0cb394368d11662b43b0b720a394388c318a20c4d9021ae2bc728cb0a30ce18c688e51024d8b31261ce24c2c41d8711de39489314608778711ee5687a1a22cc28c658ad16620c930b32344448b87f1ae4d8598ad1964443c8760e235c618c510626c81079076344598810891de18c1d8d11661c4408c15745687ab789d0e51022ae39c8890126c618249932b60767789d117344af04915e28c1d9052cc5690a15a28c6b8418ad30c598e622226e39c8895e47c6b89b89b8d750440a2e0af45c829331864dc8f89b16e28cb311123e41c8095134515) (br 107 (k 8 18 0x13c6c86b1ee21c6584e8413043c88911a0e228227460a963dcad03329630c609111965b8368818a722c2144ea0a2b4468f72bc2b4408568da314809210f314e17c8b1030e6274af21e5184d92b0de21c358d91de2242248a9821821e452ccb11a45c4290725626cab9112dc3bc818a095d0b21e46086d20ea59752b47b8448b70de1ec4289b1164145688d1ee5784591528d630ef11a3cc30432c9d2dc3dcad18f2863644694124230c4848096b22a4dd0328d4f) (k 8 15 0x16930a534ae93f24629a455370850f70a6174428e910e444bb4ac1fc418cb48447c678aa92128236a062ce2ee534a08b11ee45d210c51d21d5293bc5d4909170b990348479a824cc9b9052cc19e1ec9b9032c433c7b9151624e8ad1466882ec5d4a0a5615e8391a30423480875286304a58b12b4428408cb18a20c47c4048fa0620d211a22c48293a25623e39ce52221c4688ad28c0d9146394e72ea20c688b31fc4450f26c43c378630e220c568688711062ccaf1112422ae44490907504b753cc3))))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 132 closedC1_1 (br 122 closedC1_2 (br 162 closedC1_3 (br 102 closedC1_4 closedC1_5))))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 148), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 92)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 141))
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 238 (Nat.lor rootC2.1 (Nat.shiftLeft 1 122), rootC2.2) :=
(br 136
(br 93 (k 6 12 0x6b26e47cb127a50c33c538c388b29e47c6788f1dc644c18852928aa2e28c4d49e94922e4f8a789f0ce33cb3) (br 117 (k 6 12 0x2722142253d09327a30d3f0e64d44f44f49d9232dc8b12f0fe2dc519661264bc4488b45c8a8598a325e47c8b93f15e5894b) (br 163 (k 0 0 0x0) (br 81 (k 7 15 0x5b94b28647c24c738cb1152764d4658e72b442c4993511a264c316326a5b8659624f8b39352464fc23d1514e0e62842b8aa2860e62845d2c45ec9f97106d2e22a94b10e26c9a8428871364795a1626185387f10a4cc4489f9932965894916f2864fc53d671864dc13c9994929c5895e9784fc9307311e448a894e27e9a83981b8368ea0f24f87b2b45095e26429c399630fe619ae6d85385f16e26c2c44d8732b4b3) (br 89 (k 5 8 0x978a70e6454b184988f19e45c21c3a87f59c8f89f9934bcad) (br 139 (k 6 12 0x6d92f12f1624f8510b111e36c3e86d13e2a6534c297d25e3985892f72c56ade2922c29e92f2145a4614b796221d15) (k 8 17 0x16730a4d49587329248c52450c8a935655371951122c4739434fc9789787b06d26a1ac6517b27219433c9789e4d8978d693527e50ca48d6478a714927e2926b94319e4bc4dcc09152de1ec1ac5394939c53cb79434bc3f2644d43d88f14e508454398a10591f58526a58b3e12614e26c4c88f1141d41cc9354c3d85084f0ea21c8a89b14e11258c5391523ce705710e2643c87b33c62c594c996f2869993f4bcad0d70ee59c5098134a27225650cb095b2ce738a719e9a9156d42c44982c53f10a9798626a5242f8358535ec2e83c8852646183b91515a19c428e71cc50c3c8cf10a22a215b51862b8a110e47c30c8f93728659c24c61a7e2ce524a18a1a7e99a5e19624c39d2b26a6d461a7a0ee21c2b9624f8a787f2f659c2b56327e0e624c5389fa2a0f60e6498a10ea29c50cbe9832928aa6e6b82b89933c36c6790e47c27c8a9b52c44ac9a9b54f48b)))))))
(br 132
(br 114 (k 7 13 0x4383c88b29c26d6725e16630c358792de4bc412b228c1262ecaf1c428c7388513619c398eb085116184b787f1d65b9270f24089593d24e4dc29d0b1b21861fc478db136364538c20f222c278590c21cc4292713e4080ac6c84f2bc938811c4990732fa49c5b93d0d61762fa3286b14727a5945786b584711330e62664987f0e749c7589396e1462dc4386b1250fa4f5c11048f8a29650fa47c71204a9) (br 109 (k 8 16 0x296499421fc4290b1730a704a49ca113e5980e88b28627222d410f212442857c2883b1ac1447507564c21438ade2de604604cc94135a4287516413ca72849395e51c0f6328368b313629c7387b0fab983d86f10e3592707d24e39dad2fa2be54c8387b0de59c3f84f84f1ce42cb387e51c13c4787d3061ec6b0f709b11628c57ae628e4bc838a315ebe8518af1b44fc7d5c4710a706b12c9283f94b2de35c938be11e4d8598d720e56c4d83f93324a41cadab2be8598a714660c3d8838a75b46d07b35a20e49d7d2141363593b29649c19c9294e114168fa2e242cb395307b1062f8b307f2a61ec6d0fa21c60442d6127a3021fc439711b43eb82208938f72e210441c5189f1364989993d24e5b45187f1b4114839950d649c7b8be96d604851251f47120450c2053d16d654654150a712737a60481594a283f86105a3e97d07b06a51485284a9) (br 149 (k 7 18 0x1d630c418730850f21449308d1260fe568c30f229c429b22042041b41584f1021e4469ae2647588316e5183d9672865dca79332c651ca58a721628c58ca596e13220c4d91f1427591623e09f0fe7590b28c568a715e1426183c9b25985989f13d166cc847c8b2962cc519425d8578a720e4bc358ad0f72ca42c7587d176b88518ca2dc4f41f45b93d2da5f4389c1604d88858f70fe70571204a9) (k 8 17 0x5b90b18715e364a2a6648c2ec919672763ac870759ee27c6c8cf0f75448f8af1e40b2544b895e3ac54a5e13202b09e6b9271ce32c1e43690224e23cd92b415c8f86533e30c1e4931b214430c39942578a70cb0979ee564204ac94e32c4f87f1b2518c309326654c9d92f13e30ceb06c9425796615a4bcb384f15e32c1f48f14719450c23eb69251c4812f20fe23c4f8b315e35c2bc358f70615f49294b27a2346514710e28c358af17120e5f4a39021169e8328a30ad32c48c438c25f4f75b451c2da1e47b95a1cc2f9ce49c8386707d21624c5689f27a13e0d96d32c4f43e90b10e0ce23c5991a3094eb0828c438b31ce2156d2161ce5386b15e13e2b43e8579d62cc7386b644a12a53f))))
(br 131
(br 109 (k 8 18 0x6b89f0de26c27c7311e12649453ae62e2a1824c3793e1ec91891a1653c979ee0de1ae4789f58c2849aa4e26a23c2f84787358c9280d8750478ba1ce5685f5bd3f0932b250c299ad0ad1361542b4c88f2c283c85966423c26cac95b27640ae28a8cc85f1361cc9aa4e5884f8a713914e928db99d09b2646588f4542844d8930e211e4d4752c469c8595f29e0ee69c378568a129c8f0f6264c38a788556c6b89f58cc308124a51cd59732b60f44786d14e1f44945395b2da126d3ac210a508b10a70ca2145687d0a114e9c83696709a194bea2a2c4f71610be4949c8538710fe3dcb48612564e4a4a2a2c4a307318132a2c6214a187b29266d7d22a22ab69022b4978b149ca9) (br 139 (k 6 14 0xd99590ca23c4c8288a71cc1e88515310a4386f0851424f86591f21629c32c8f90b14eac92f162548478cb15235c4f87f0c2214d904327e2bc4fc5688927c408a91832ce2ecbd90e1e515) (br 84 (k 8 17 0x1ee1ce5cca383d8af1cedaae218454c8f97b28454c9d9432b651c9c89d939565331612fe4e4b98ad2d24ed2712525e1ce578f719626a4f428c9299610e4bc7b94e4086b95311a4f4478871362bc7383081f9ce21c928af1ee5396d58449c8a8af14e508518731d62bc32c539251f4b688f2c53f11511514e50c5d87957c5a47b8d716e204589812da4cd5328e958928a73064ccc2893a6a5f45b46b85186d4cc5b8b19b149c5f4d29253623ac6b818c119ee564928652da21d155c458c2fa7ba4e21d8120549) (k 7 17 0x3e8a318635c9e8b393d2c6bd92f0f231658c6b8d915e48ca69533dc758578a31ee998b896716221c9786c9ee1862c47915c264448591945f5490568b10f250c61a2a214998d92045448a94125e32c24c1ad150ae2649c88530c759611ce0c45886188110a49c508f714e32c589b225e30c2c5150c30d6329272bd3f0811ae49c5b8b113f18635c9383c8511323295e11a28e5449e9421ee2bcb12ed35))))
(br 133
(br 93 (k 7 18 0x548a31ee23c3dc1d8a926a13c588b191e1949f19e2822be53c9e92729628ca10a32925489589f1524d4b117c52c9e92729223c4f93326c26a50c4f937284538a304905658822c9a94220c5b84914e1163942496226c2c44f8a128d9f1544ac72829c4f96622423c598a713e22c4288d2a61f4a91422ce214458e51522cc53a567b91f02b11e24eaf893a6658ae613e2a4959271ca124519b21ca52c3e8a314e27cc3) (br 108 (k 6 13 0x2144687d24e4cc588a785185349ca89332cca28518a92b44f8399410fa4bc3c88b93f0fa26cb111a10a52c4688f25e4dc8b89a8b111a2a89b2b4cf08b3265bc3092725e1e48b94b16109f49cb88a125652c979526b8c3) (br 81 (k 8 19 0x731665482a4811370a28ee15c9794f0de959150ea1ecad0931061bc3f89f10a2242b83785893e50cad14e194550a710a27c2a85717c2b41fca91ca2cc4549b94314e524728aa0d61fc5394926a1543b8e51662f9967b85143b89f2cc174598a929c36c3a8a90ce27c1d47289f1612a43f67c358379270c26d42789f10a0c24549d93506f0c25989f24e1ca2cc9d87714e1ac4f8e65889387f2b4328aa0de1dc67c589526d45686d84093715a5494e23c524a588f2cc9b39c3942b8ad2561944f85f47c52c494a0861112a49630811263cd2b0b13942f8979365b85b94926a36cc3) (br 97 (k 0 0 0x0) (br 114 (k 7 17 0xa58a70ea53cdb11a1321445896e0fa1e4288b10b1154b307d16e23424e27c53afa4d44d9250539ee1ac7d11a27a1acb71353025c4a28738f72359106b0861343f8731962090209f24e4d84988313e1f435996388af8732c4a909909b132144b31b612632c358268cb3624943dc71204598b72a485) (k 8 16 0x22e49cbd8458861ac7049394327a2de2c64f4399331fc1e87d04335d49159296389ee29e2dc4ec6b93d2c65fc309ee1c44dc498a70539b67386b06d0e610a1b5b10fa29e66cb18c226a389ee9988b9350459026d8b70598a79834d48b8fe35c2dc3d8db1ae4589f3dc26ab197d16552cad8bf88ba9661cad8db2be3094e938308f70fa0fe2788b87e3664ecb189b1ac568ad8ad1ce2b66583e8ad1ce32c6129d3f5842dc1cc538d75cc2dcad14b20404c308b31022b435c459260fa22ca736c10c5b8671e635cd0a5e14e45c5b94b1363cc6b2841ac2048b88f25e2cc5686b06b22c8fa7e2c235c4186b1b64f4978b08a12be1b46d8ad2cc388b7027c23116a4a2a15a29c6588d16611e2cc22c4f8a707e3288d17d3f3dd710f71161cc23c3d8a716e5cc0989f8a70b7564b89021b6359251f4b1))))))
(br 138 (br 109 (k 8 17 0x21cbf8670de1949994b0fe48c56ca58672b248c999514944fc4ed5b0a69b83c88952462c9c88704fa7e9d9450550590aa204b1282a18d48cb1126cc2f88f2c629c9f9414dca49ee27e2cc5894949c13c478710368770aa4993e13e06c9c87311e449ae10a13717c208da0e24ac928751325157130a5245f4a485d19536a6747104f8da1d4b88512b55114322e5949993f17327e4944fd910aa3c9712820c44dc8b95926650c752c4af15917f0f64ac3094524ac88d6a921462bc7b95328e12654c5787b56c928e22c4a9) (br 84 (k 7 15 0xbf9252b229e674ac88b8cd9671b44524a22e2567b85659524a56822c889587b08a0f6114412b245c2ca1b42684116e7b8a3234329ad5244ac2f95b22e2ec57967147146329250812b47103f8d710a4e4f70871463cc29ce71662bca28852729f8b4a2e0c21646c89286b85b83124a478c21648d07b15a204479170611acad835d2b2b6518dab884394514623c40b42508248450a593f4ad9124a19127e40879564b1) (br 139 (k 7 17 0x1432f6184509710599765a4514b499f2bc5684f88715e39c568a71662dd2b08b28e154a08cf13232c56a867b87909595b5c43dcc98d596356ca19255054b0af28a49559143086154798830c61dc509710f23322cc458ea2b43ac5d94b0d928ead96724a0b2234d8a86ac8b485795b5c492a82589490b10b12cc6b86189f10e19c428731e649c6b9b21e481) (k 8 18 0x448512a22841cc658cf143564ad14e1ce28c659623dc6182a25b8b128ca38bb1b210e3dc20c4d96e2b57f14e17307e64c3d89328628a918b73dc6b8a3133286589492bc21c498af06b126739431ee9f85b8d72863ac538bb87314e224bb29217714e224bb10e1e46bace2046c8ca87b88326e5b8c30ad2762ec7128c1cc39c811765c4569624fa562564eca48588588871422b42bab651450499a92518a48872561e4499592bc162958650ea214a49761621e4538bb15e6785d9671465bc39c5695e4fc5149fa467b8798e72b63065054949cb3)))) (br 162 (k 8 18 0x1ee6049e8bb10e5784ac9eade604438f7264a586b88b19610e3dcaf2b42ec3e88f0ca548758978b31b60ca4f44691652c47ceb2a43ac4f96f24e1bc468a58852dc61829d492b24f43886b1d654b02408890978c20c4b48db1850621ad990eb0fa4089787110a58c358810870d623c568d91024687d2d2548b394b2563dc1ac8f95b2ed350eb02c84f1b61f43683d5bcaf07327a4d423c579993dcbb07d0d611a978db2a57114f2f65bc938eb3322bc2d62dc59c8d4d422c7387711e2dc5995e3aca38811b27b8549a51a93262ea7a1866db0225e36c7b86115a1760ae23ca38538623644092f5c45d29ad09421ee58c959252b60da6d92f08b15a4fc758b78f725e53cc095e13e1c4cc9a70de1f4c99252965dae210e53cb89792b6494a592f0a71b252c9939541) (br 147 (k 7 13 0xdb08b1b229c4f9662dc59c35cbb9020fe27c5d9ce13e3645395a0ca60ca588515a1b240871235610e714b1ce1762343fa9e50cf70d91746d9421529784f8a725e13e284538892dc0e22847bae614227cd92bc21c4f89b1ee6745097610256a8213e604ad83aa7a2b4b686c90213629c1c4449790f215e3aa7a7281b96d2a423c6c8bb11626c538b48fa604468ad4d4b1) (br 159 (k 8 19 0x22c3987b8db08d0d711a4943eb822084d88d12f34a928c697324a9e96d362a495229e4d47b96d24a704ad0731ae3644f87d0fe26c3685488d2da5781fc7b87b84f1cc929521846c94b2b4710eb15e364a58569ee2a639c9286b1b613e7b8d911a3286345a4249ad2fa228ca8d92043dc598c254ada1062ccb192310e1ce3f8f71b61b23dd6f0e652c61846857186308af29d610af1525e4cd89e9255a4c287b8db1932bca79854d4be94d0af0af0a90e59903e95e4bca70635b57109329636c7b87bada1b61742a44695e53ac25083b84f0e21645c45113e3947b8b88770770ba1c4b49ca27c5345389f2da3984f8f71021863f8613656f0c319e394758730fea5827858cb4b3219656ca704f9963cc38a4a3e96d2a4b10cf2fe19c798d710e21433d2f0b310a458659493dc758589ca32a27c4296d1b2376584b68b114d4bd6f2bd41) (k 7 18 0x8f14e47ca9833ca736453c5391f39429c3988510e28419cad11a2dc978739af2562dc5386591a9e8b114334e9a84584591e1f4584a092f29c60ca988d14e659ca33c22c3b83d0a621c2345894e2b45c4588ad33cd93dc2c6a38d918626c504b09631ee23d4f08b0ca39c5989b11e186538fe11e1951f04f126679760e626c47949166136214659ca1e42c22849e87910e2c4b30e51622cc319532dc2a6234f71626595235ceb)))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 238 (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1 (Nat.shiftLeft 1 132), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2) :=
(br 114
(br 188 (k 7 12 0x1961dc530872ecad85b98729c16e498cb0ba194a91661660a453865065136b391a0af092c186505d90e1bc39c378af176328930c507e21c24ddb1ec4f4aeb0654843ca315e59c8d08728e47c7784d87939c18623c8789328c7784f90e2bc8d5c471) (br 144 (k 7 14 0x4f4a68ef23e39c47c9788f13e5184f93d196584498b89ce5d8b09712665442566442c92f5457d2a65044bc8f94b2ce5854d18711e1d628c7f1369e96e29a1d4be8a68b21cc7044286d0fa1642116f0593225f482a4e32c19413c7b23c3e8a2578288751c5274c50408390c20c2204738ca0c26749f882b099128206229659cc0927504590bb14e2e62dd335348d) (br 160 (k 8 17 0x14e1b21c4af1461de56d4b097875214c512f24e29e25e32c5786b6a5650e760428c5d8e72b62d22dc518eb3426352f20449c978c24e87796b32608a31416865664e09a12a450c9594529e2ce388b98110825141554f2dc59c9190b14f2e64cc8587115229eb28b2973514caab629e59d4339c2964fc998538c31d6be8738d95152f10e778a58db25e1652d6c19932c65bcb9afa50d271271de5949592f4f59113f2662bc398a7afa51cae83f95b1d6574a327a21c1849986b2fa1b62bc51857afa4f55b29a10221c5193d28e4fc7f2745f428c9d10b0fe5b8d94dc51c739672b61fc5a53d3bc23c5b8b31b62744689e8ef31a4fcae8b28c321c7f49d61) (br 64 (br 84 (k 7 16 0x7389eaba5f439c26d5d5c4176a789f0a317652c730fa22c57d370eb3065f451a660e627475a761b62746584f27e1ec1fc5d94e9384396e4ac0fa23cdb10e2dd0f0bb3bd6119d0e75c428c4187d1de4ad6111f24e43c3e9962a649c478cb0d624c3e88736c71) (k 8 17 0xa682d0924146d8a319508ace92506d25657ca787f2a25f4a6b026c420ac297d28a495711371de22c879270cb0fa49c531461fc4385196f0d64ac2985b8a326c419861de26c4dca38ef2662786595b29c95976b088793b3023bc9797123e39c1fc9798123e26ca308b0cb0c30feb789e1369396e2b6534c28c294d704ce8a2925382b8877ac25d88214620c738e0b0a3060a46d84938214e168a321e30c7388509aa89251642745386c96511e30c8f89d13e5d87311f0e23ac418879361cca30731d626c1dc410b23c8389bd27e17653c38aba564be8148710ee275251330e2165514bc8d1271061741e8650fa21e58c9993f2b65149283d0e6705710a3116214593b21c499)) (br 168 (k 8 15 0x5c4ad8bb10624a2c2b390e0d60b41ac61b224944cc294bc1341dc53b221de56d6141429c4589b17620c29c8702910a4ec8794f4bc8d1b608b2cc6d8a70224c83b85988f0e628c3f86b18a4c8b990f09e4ac7393a0fa23c28c2998a088878930c328c6d8828a321e56c9f882841a7624cef14f39c9d5845104909e5cc3b85d8ef4ac3283d9af21624ca588f25e27c59895a3e10e2565d8932bc51c43a1e4688286190f23e4aca30b38e710e28c779b224caf26471) (k 8 15 0x1d64cc438930ef21eb88772561de4f44dd0524e298498e72ec4ec878b730e538db0b714e36c4d8738db32c2e83d8870ba0b47d0ca5481392b10a11e364499761ce548b31712b64eca708710a1fc4dace4682bc5d93e28c27c6586f15b27a494ae8ef0f252c6509f2161dc4388f1ce24c42c49bb63d86d8af0bb15e09c658c5175830bb1b69595221e12b24e5da9659c8d09f20a1cc24ccc839ace3b88728e23e56ca287d09a73826c8f88f1de5d8b78b396f2860c4bb1265791a29614ca98bfa9e26ca18c189b0f650c87a8a1835149f94b0f656d7d13927e52cc183994f0cccf8879360e753c53d6911abeb3a0db2d2b989b494995c471))))))
(br 144
(br 70 (k 0 0 0x0) (br 98 (k 8 15 0xc30e62dc1cc7f13b2465748b1d624c5189390715e3a83d17616e24c248db16620e2dca30b723e24c508499de41c7513e19e2dc444678831162845b85527c16e4f88723e33cef1b613e33c6d8ef4f45d2144141ac268f222c2e8658fa07b1b41747789f214510caaba8082e81294113e0d40890a134a10d713622c2885d0222a6164b8851414652a44ec28c538a11cc2bc9f89e1421864bcb789e1cd510af25eb48a88a88ca5d8a915123e50c548451711f49f89f92728254c228a90cae29d50f22142bc5b8a90a91148f9530a9072124850f2caada1b9614b098116d1421cc54b2a14620c2f8771145a4650511de428794f49d) (br 130 (br 174 (k 7 10 0xcb16e35c22ceb1862460ea9d92f13b47c5395e2a6674ad8a72561962145387552cbb06d12726e1b56123e23e13e9d8f715f2eea796d07b94f24e9d8adae6b0824c9b88f584a58ea509822564dccd89f29e1d61f4a125e2b65648f8bb89f0c250971674704ad95933a684979715b4a9) (k 8 16 0x6b89b1860cf214938650d626c2086782d2222de20847b0a3c95e09a25650cc199b704978268bb164408a189f16e2eca58ada7630c9f8778db29e6049f93b2bd611610cb7545daa22ce2762bd3f2163dc9383d8cb21652c9595f25e47d690b230a1949b82917718642c5dac2a8afa4e83a86d97317649c6b96d0eb2fa49c6b9962da24c0ab5247c810c314b32c5d89593709a3dd7d24e0cb17649cb9ac2b493a608b18d718f2b6b789d95b14e2bd8113b216a587b97614e56cc78918ef5ec939630a1abe6dcad95316e9b8498f72a62bd3f5b466cbb96709f2764dd3f2163dc93afa13e3bc618b316e3ac5cc9d97d0e663c3f86d93f1d64eade12f2663b8b387f2864d97616e3ac35c9791f28c5d8ad87b2c62dc8fafaa585d98d29d512845f4b685911e204a9)) (k 8 19 0x16e534cd90b19636c838e70c21ac2b88b09f1232765cc998a8a862e657d3d29e7b8358f72ee4bc4fa02578c317724627c858c308118648c3f90b15e27c7bada16e1743f89f13326e5dc85afa9597619e27c27d2f2b60fe1ac378c08e70fe4bcdb13e2ec779861261ec3b8c310e1ee2844383d89e1dcef17610630c9f2bc0549e89ea9a10e30c3b89f0fa3f853d4d2d29788b2dc9d2b226e2ec659070ef39cbb83f8778a11754f0810d63bd3f2b62566749d95b5f44048f92b342296ad94f574978b98210ee1ac478651630651441acc7adab0ab217633c3f95b202684074d0981202229950591ce41ce2aba9e95219e30c7b8838cb1663dca30248424ccaf1af2b24ac2c87b0ca548999111361fc1bc2c8a92bc518579961842bcc3114ad))))
(br 109
(br 96
(k 8 17 0x27c6588b0be26c3e8af1de1963584188b1363083e84f8c311628d0b136408739632de0ee3082290b166d488126428c4c93a0ae104cc8268d7222ae818841264228a596f24e1146593a1f4574398b3132408ea13a0860fc2e9472a4ae83116f29668439c095992a439ca396d2744514b1542b8658e713b52c204b31712bcaeb5215e114ac8930921849e8550babc82e9992ba50a8a0f64ec4ec4ed3d32c5983b89327a4f8ef13630c18642c595270c314611e3aaba5091135c0d64c8570ea23c4993f2bd050a10fa2cc5486189b2e220e1024993b2a45093a1961ae73a162bd25)
(br 87
(br 146 (k 5 9 0x2c21649790f2e257433c9c849952388a707b0ea29ca1) (br 130 (k 6 14 0x1431ae4ac9e92713d2860ee4f51124ecc84c8298d727e13ca11111158512729e54cc095130a1f49194527629d5d1115c44fc50c7794529e2f610c2e88727ea989f284a9) (br 162 (k 7 14 0x4e85d0a9684ae82c8a91ee0e75947bb2a5350109d1522563dcca94d405410c98e70a11b4515445b4958b38e71a5214cfb3203f39ca918657429e4aca92ba3326a4ea99d0625743685d1054107d326a888a5c430c498871ce5bc4284293a1261ec7384faf65495d0b896f6a40899d2ba2141083150465) (k 8 16 0x2ce27c6d4d49111243a83110125621c7b877282429270e213e0c4428da2de50c9591106210438b5a0e65443893906d33a1e49c8cab887795d2b633ca784f86b89f1ce4984f99eb084996f2761349e8cf09e07e13c9c84ec93105610b2a0835c498a71ac48c4fade0865ed5d40424c478870d61bc1bc7393950426c8793f07d1944388f4049390a5489c9272c20d65489ca220da4e4750422149d0230e21fccc83782b336074c094f0fe1f55d15223c0ee56ca789b152108994040a42493a13a49c13c5390113a4e43f84133249c6d1230e74ec889515743e8ea5084e88f13639cb094d2ba1dc4f4b495d27e4ac4da02076544ca82916648c264148ca8fe36803a298775449e8b22a44bcad93f0d648c9d89db2a2baa6a0223c39c2c8490ae1dc9d284888ad95d29e1b49e85384311e4c84c90a30c0d64fccf14e1b51119585))))
(br 89 (k 6 17 0x2649d9271420852824bc2687d11e33c4c9ee4ec2144ca4e3989b1261422044993b21c29c4994510a738428651061dc4c83a92510a7389f18a23c48c938570fe23ca789f0a12464acf715d1522050f21c60c2b90f26ca3) (br 97 (k 8 17 0x3392727632c4994714724a478d1882b025941b94712f13927e5354b30e51c8789598706eb298124c4f89f92706e27ccb0a10f2889ae0a628e4f8991ae28414c878408651366b92f13e0ca1143693b23c9d1711391966b89f0a123c6ccc998313f11e1bca692f276b994743c9341c1143386306f25e5095f19619452c9791e2ba5c4a193f24c51cb3963404e70592021849194b20e4443693b14239c13f264ae8ca0aa2854513b2ba4e52508127e5043f87b0f215c0196335c66c3a9712ba20423cafac6838204a12765752728ca7) (br 166 (k 0 0 0x0) (br 84 (br 115 (k 7 16 0xe626c5184da7613653c1ec47ae61f83889994f2de58d0b2024bc0e252d6725e53c4993649c7b8808f72861847d2041cc4d8590e249cef17957426c4384d94217cbe88f09b24c32c4f8652745744387307e20224c438731ee2746590213a26ca10fac290a27a27e9d94f25e0fa5cc53a662fab8842d4f5042749985d28545) (br 101 (k 7 21 0x10f0c650c4183f9ee28a4946290529c27c1f85918a21482a4e1422150707f0de1ac24c4790a2768287b8270de28d67141146839271cc59cc08b0a820cc4cc2e8a30c659caea1e2a659cae88313a859270458931c45190127c43c4583313e12c2885d0c61bc1f81f9060823e86b08b1e40cc8594f0f21bc3e8831cc5084f851274c510f153386b88a7a822854513328652c8790b494d7) (k 8 18 0x13319e28c4bc4f90129c28c4189790f2562f8230a321e368370712de1fc2f98a2740be5bca294e1c44e85397d29e1bc3f8458be274c55cc5843f92f05f21e6b97b13b13a9294514b26653c7792f12f1612a6504c98660a25192b216b9827d3f2de8398a3990513311e1cc3383381e10c4e8a098a18a2044e88f0628fe0dc4e866b986ba8e4ec5390726c4392610e24c478c510b19e054398ca0ca59c938c550424c5189b11e4bca39730a7aba0fa359852e67ba0221627c5112f28224e405652e620221c8f2048504d8e65cc8388f0d611e4e87782d14626c4e98a29c35c518a72e64ec858438a314e4ecb99076452507d0ba24c5184f8931ee778a7414a1))) (k 4 6 0x1fc938a10d70c621c6d09d0060f6264870f226ca3)))))))
(br 119
(br 98 (k 7 15 0x61c9b8b30f24bc5d8b713d2de1c4cc95d2a25046c8bb27c2145b93229c13c3d89584f58435c3c9472c2328498af15b25e9e8598cf0ee4bc498820e227c65504a91910b22dc428bb2e22961cc2ec2ec5113f21e4e4438731b59925e1322dcbe9792da17622ae2888a927457c9d89d18624c7589d8eb186ae8590af2dc5d83d8b70830fe82a9610a1ae6c9850da2752f08511635c5b9851d6274870d710e2bc538930f60f621c9d2a4a1) (br 130 (br 84 (k 6 11 0x23c4283e93e5d8931330fa6044789f1065b83d9a1276598a5985266674b68d092f3825090215e15a47c2e87d28a4089d5c447c2843883291f27c5d95e2dcc1) (k 8 17 0x8893d264208168b71865082b8c33ac53cb092b0af18611e288995f42bc9f857ac249cb4a7a4e84f88f93a2844c9821422a2284b71860c222ceb132444598c88ad0fa2645095e08223e4e83094b22227eb09422224c982c284e4adaca342a28678a996927e5784e9d68882089d1452844c982cc84582086b92b2be4f893986304af0c11865dc9796633c104308644308ad5446093a1e43e8608f713a54499614450a10a128a544b096e49c214498611162cc6b9d625e24a56ca1aca2a249c24ac25145ccd09812c2114bb95313e2148f93a5d8c12045444f88b14e24e618a896f29630cb7145102544458b33ac5443e83a9433022049eb32444bb1642c2164a896e1ee8f82293f444578c111f2223049984987513a5795ab889d8eb1262dc28a1fc97a561bc1fc498b711e3a87d2ec1fc6b8a70ae18c3792f1662dc6188f29e11e3a9821e55d)) (br 146 (k 8 15 0x304b092b0992a22844fb5a1322144e83088ac28b081287f0b25088b1b21f442aba16e35c3d8cf2a42045483b8ad16f15aa8a3e29c6c84e8b71d62a54b1e414e2dc2c93a3ac584b287d23e5489f859a1e28643caf59c2b446961152ac90e1b2574608a90d9166214738c10e71823fa66322564b88a295f2b25cc9bad20a91ac42aba256594ae859191275511c11c12d2274608a888ac28590830732ca27aba2ca54a9618228452ca295928e5c49b0855cd332ec4ac9f9772862baa89b12e23042dc9b8b34ec2cccba3e75a5e2765a4b28d90cda564dc9d9522e6184738d9276ae85389f2ba2bc549650812ca2a52f3053d) (br 162 (k 8 18 0xca50c4d94f2820c12ba5c43652b1544d8d715d2823ac5490e5cc234568811e54b2a20e65cc6c88d0d917424cd997747c35849a5630c5c49597350c574b88d90a110a47d73152a58204c2ae254464c6c98214e2b5434cc4acae8d94fc2ec5b94f2f250c2cd1f0b71269d9d6978458530d6304538d71b22b441824c9d13e29cbb13b16e578a3a662a221c568eb1511425785b9668f8a89412e2594608d915e5754f12b1532a2284539ae4bc5c4538af13e5da867b8ae9850770aa1944d8ad30a205712a2ac93d) (br 194 (k 7 18 0x19ca186ca1e1522845b89d28630c2749d87f1b233c4c8409523587952c2045797909f1762cc2b83336666cc196b27654c3f9427b89593b272174a699113309d2ec9d8f75452f12f4449e85787b10e24c308811660f66789994f2765b88789b59ca582dc7b93f544bca5e4449e85488517613a1844288117623c5393b16633cf710e0c6114598bb2ba0c44084e8af166444292a2215a919565) (br 50 (k 7 19 0x4ecd48cf0d621c39c9792b2ba6046644c881306d4a823525bc4bcb998714e5bc590eb1b2304c0aba888888c993f5c4ec8a95b426453c2bdc92b2544f70b3102438248608578622e2048e2205a96741dc3386f2d62044588517623c538a992b4ec598cf0cf276a58b794b27e27252c93b0233d3d1ce1762a453c3d8cf0bb15e4e92b1027bae221d61) (k 8 16 0x5115e2344c87b8d915e508b08b315e1ee504a1132608a09590298f71764eac22829e8389824081ac978c124e4e89906b0af1827b96728453c5bc9ea82176888b2205990b70c3126136538d71d62a24e4b7166978cf96d11a29c5d8c113a204b09ee16e4e4458d91662bc875c40d629c57af2364608a157423c9e89b2662743589993d362604b096e2cc2dc3dcaf1b44acb791f2b650cc099b2ce25e4f54112f2d22ed1114114f1665092f1b43dc9993f36240b320712ec358cf1260a626c1c91e16e4e84f42791e1dc4d92b14125613c7112f10e509025484395b0ee6b44d96727a604bc8578a11768895157485)))))))
(br 149
(br 97 (k 8 18 0xe61fc5b99114e27e17839ace21e5148f83b97b0e64fc878bb0af08a41c5baca276365250af1422ecc54bc25e878eb1761cd4b1ac1fc538eb02b0e60ae9f91f1d6578ae89d11a204bb21c24c428d90ad2bc758f20ee194c28a194b44441d410715840763b88884abe8b89320b4228369470421148386b2741dc4e4a394b514839252b4a31770bb21c3acb714e296614b78af2ba2845da3e8283144e8ad28c509ae1452a2539872ee10e24c53a7e25e21d1f2961422344089c87321d0f13d0ae304eb1052dcb3) (br 107 (k 7 16 0x2dc1e8a7071151182494c295a6c8494a18a62349f93320a1467b89289b20a1e43e926274af04985511a174129253044142b87f2bca10508a72c63ad050aa8884e8713144e4c089b8f64cc51863ca29653dc8889d0af0c2498c510ea989f8f726652c3dc7b286a385693329628c538c513a5b86094332658c99a164587b87129650c518b725e1463064f4a59912a651d4507f1162748798a2dd7309d24a5089294518a126978b72bca9) (br 117 (k 8 17 0x8723e1948395f2461fc1264043ba5e0765ccf72464144f4b99051ee4e95e24a5148292f10525e204a088d1f4b71070e226ca391112347c5183f89d0ee4ecaf87ba4654c9988388d10a1f44e85724c274a32bc41c5093324618c5942a9051230fa2bc40855284f71465b93e0ea5c4a28430fe53c498571452a253cafa3e0fe2bc26c42a6e5b93f22c28c9b82ba0a0930ae28cc19732bca5a3e10a5049c93d0fe21ca293f15228c5a4bb9392da4f4a894f1468f8af0af0a6154c0aa65ccf70490ae0fe5cc2b92f3dc629372dcb3) (k 8 16 0x47c3f88510127c3a8c109d10a504b096d2a4214518b314225e414a921c28c4048b13a2a4514458a94143a95e14e1f447c404af514928468928aa3dc8288288286f0ba5784149b2662bd952143e942202154cc94710103a0c55d06b20a24c4d942114b898a126284c111108a20a3e88114e3049d07d20a26c8383f89b3142741fc7312626d7310e2ee2dc538438b710624d2f09f12621cf759431e48c8392f7049283b96726e2864f9331bc3dc9305d0e2438b72bc52c5b90510e12620cb992311a274af47ca910b15e2fe57c3f8a64dc878b18a910253c29c6290e2bc4d96e16527c3790b29e51d4322c1948f84926e2844688126615c28c8f885106152439ee0f72d64f8a905724c2345490521c1ee414928d927c5482b9261ee4148754c47d232bc27ca72ccbb))))
(br 159
(br 89
(br 160 (k 5 10 0x49c618e728a52c584a794b24e3ac6294628a7b839c51ae62e6714c515a97937) (br 83 (k 6 13 0x8d152544578d9081304545450792a2264608b98d90d52506511a2a87b88b10228c658518cb4947518a4141426c9270c22043f84c8498991b41a8610aa58432881304c3) (br 182 (k 7 13 0xa98f71521145190b1861ce5f43c90b146ad8ad94d142184409514bc28c758f7075204a89710591d62bc398811990c31b2278ea508329713044bc28c8090221c7b952b285196b0ad2ba5c4f725e2d26a4ae9530c31b2c88ad0ca5ac60a7aa284f90b1261cc3392f0af3ac54c978ad2a2214b08d933d051671363645196127a4bc808990931d61cc808872a4c5) (k 8 15 0x3a8c51b22a43aca30d9145304f715d2e22a42c8eb1ee8285188f25e3dc1d45752527a414c110a10a3dc8789f0752bc28c3f9451b45487b96929a609421263ac6c8a31ce146365650d91d44bc758cf41462a2225e2a43dc3f88f1d624c5190a2e64bc758ea3150111f09f09f21ccb1d63dc64c928d910a22c1cccb15e2a4e76bc4f0f71d611a1bc3f88b11e43c4d9053043dc3993e2f2614b096727a1e4609052bc1ee7388d25e0fc6086f20a5482a43ab6210e4bca295920a20a47ca29eeb88c50a325e15a73937445c510b1ee20a30cc98731524bc6c8756c453ca28a90a31b2978a79453dcac8a2925304828815c42149e92f0c31b23058515a146628ad95d4151166465))))
(br 84 (br 130 (k 4 9 0x19d25e714cc8eb1463dc538c1) (br 146 (k 6 11 0x161296284ae89e95e51cd70810ba1e4998a313d23e43c838a71464ec932466584ed2f0460e4308a7061584cf) (br 98 (k 7 11 0x574a08a72a615e174c78a127c438a989308b13614433aba27ab999e0e25649e8850de174cb12f10e7586b90725e10632c3f28e5841852c2aea961d633cc2a5e808b094f07129ee294512f38a515b1332a08ca19627c2889928e33c9d) (br 66 (k 6 12 0x20e0d6258a29072b63987d07f10e2742849e9732ba584a09593ac6595e2b623c4084593d2ce32c5680e90223d9908d2da5e42e8ca2663dc3dd8558456ca292f504cf) (k 8 21 0xaf8af5e4cc89b25e8099d27a1ee1ee99885a8628d6107d1362bcc10979792964986b95f14e2bc1b96f404234739331361b4678af5842bc65982b986587d0fe61c1e9851d656c5192f15325e6b89b1672bc3ac65a7a0da2648588d0de26c9e86b8cf14e23437ac2308978f71ae608d61ce20cad93d13649c9d84d8d727ad78c390f33a6f43697f27ab684d96d3720fa1ce32c1f5af52c6f451aceb086792f2c23ad3d4041269789b27a3890215e27c58d851992ce715792fe5acc69d10a7a964bd715745ecb386d15e2ce33cb090b0ba404b692353cb195f2ba56c56c80a964bd410658a32864bc4bc59c415b45cc7392f15e469cd05a1262bc8faf26150111f16732e32c8f94f5957112f5044bca391f1ce15ebc86b95930a22cb391f29eb884bd016444bd4111545))))) (k 8 18 0x222204cb2c21dc4941944586b67c828d914630c214b88429054443b901274ae88386524a14618626c8510151492b324688287f202214a12bc222518cf2963dc978408a3222228b795d0e65c54508138a285250578cf47c2c835ca34444e881276285052b4274a585f0e62343889915e3dc4f4b792f1ee27639a8a296584c297110225ecc93d09d195251650ba2044c89d15a44432828d1f30c47c498652bd053041acb0881186274ae86192f21450945504174458870ce32c32c2e90a021444a0901274584e29992821b21c4991852c241c9d1c53325046585d1992824049d2bca33144044084d8ad13a1544c8a1081414c10811825147b92709910233d052ba6c84e901314a7)))
(k 8 17 0x2da4cc2a4808bb33c3f8608d92e64f45086c8732021553329611e26457885152758468712ece713e17b4946c8ae98a9b8b70ad18623c658e712518a39ca90851b232cbb0a92e25444e43998628407454854a1e364bb2bc2a4508c30aa2045b8468650ea3142a88116e9b89f3ac870111021041d4ad18a16e21c6289798f116a5856a660fa2dccb1ce5484bc7718a21c59461933584314c8862859144b0aa2444af0651161fc2a97318627c579d63c89e88110125e5e4c8b8a16d3269e933654a68a794b322404859611b229e979230d91420a457a664e5650bb2e62b4578568c110a2045098553c2bcc88d921647c60a7aa29413dc21c498c53265ec9b94f2662de23cb38c32c652d1f14f11e24c4386097629e594b996127a2ca53d2f1425bc4f48713e759ee10a1ee30221c812a45d8d933d05)))))))
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 238 (Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).1 (Nat.shiftLeft 1 117), ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).2) :=
(br 162
(br 130 (k 6 13 0x6094f2562ba2249a8ae85712695844a7a5b83b88727a1fc428c130ca1877a4e2ec284958bf8e526a5d9510b189cb72959352dcf70a11162bc9a8579ae544548b324e8a92f) (br 138 (k 7 13 0x8b1ae2cca182dcf728c28c45851ab651ca1ab216649ca39d21762a49d8959464945ccaf8775642345d89d2d64ecf709d3a42bc748a31762a411a5cc9db222bc74a5622e928e2b8853ca48cb45c4589588b95322c579662ba5a4b198713a52449ca952c2cc7b87b87313a30c57a56518599273a4a105b88128e274618bb29e39c51c57916958b35442dc658af24e4944395b2ba28d41) (br 168 (k 0 0 0x0) (br 161 (k 0 0 0x0) (k 8 19 0x5244d87296b1369e84688911e2644d8b70ce30c3f8b310aa58b693a13a37e5b9ee1ce22c4c8d719630c5b94918a0ae32c4593a0ba754b692b1c5183564a592f524a90611525ac4089b0611ce1ac2e87f1863145484d8af1042a8620825b47b899604715c411e524b895e4fc4e82e89d2b60da16e2ec578ba628854f4292b189d52c674b594911f2f20c24bd49684c887d195292102b889d154f72841fc534a58c347c5f4418c352427c9e84f4810fa5989905d96b2244c95e2dc509ee1122645b8af29e15c5085d8af16e285490e71420fe2ec4d8b71de225494bc152728a14f45d0af1471024993d0ef15e2dcf71123c98225653c53c92a5e1661ce32d532c616627c7288b13a74cb68c116e958af3dd410498c32bc5d8e70f72562243c89913a9a93f0f719657ca38e722c58cad8c32be4eca592f30629669c9f8571864ec6642b8814bc51a56598b995d19628c9a93f0bb1ce12c3e88725e4f8af2a501)))))
(br 62
(br 128 (k 8 18 0xaf4fc4785713f1762465492f1863284bcb3162284408ea15e64432c5d89f166524f70bb16274a6a11632c618498b32bcc50b71ee2bc53c651af29e4ccb18f62ec35c918bb24ec18579d211a60c3d97717627c32c3d88a1ce27d9309a0aa1ae5dcaf93760473aa652cadaba302674274d716e56c53d1f5c415e2ec598b16054d0871261ae2dc9b13a286694229232a64ecca93f13f16e4ec3d8b1186938d75841d5490589161dc978bb13a2046ba9a1622ec4084d95235d5d3152106516e2562cc5788b23e60c5ba6a35d11) (br 136 (k 7 15 0x7f0e62245752f1392ba10e1949f0bb2ba5983a86506092f10a2ecef0ea2ccb752c458b15942bc4d8bb09c95b2dc308731764485d87327413e1fc5d8610f22a232c5b8ae1cc4f0ef1170e2c1a5613a47c7b2c44c88b89f16209f1ce45c4d8714aca19332ec9fa969a89d8a186530c4d89f09d1dc3394713527252ca3845a7629e544b89652729196e28e5d8b315b2864ac64ca9943166578224a193e53c9d4bc5745085793b25e58cb735d05) (br 131 (k 7 15 0xaf18628454c928a14bc30ce915d3042343881a91729a5949285528447c4c88d186142414429432ec1444c88507a504652bc2ec1cc4296524a5b4512824e8979870fe58c1cc9d15e5893e1421dc4688f13658c628671051ee1549293e2428b88f8e70e610e35c65a0a1d449c6599b1ae1cc5da6a45c4bc6b93e4e8c120432c9b93f22e49c9d87b8e2164a48ad95d2145085787b19625e53cad8b12dc4d5274144bc388b120a5749d98a494a9) (br 130 (k 8 19 0xee5ccb89692be21c9c86189f06b13e2bc43aee9d8df9ad2929994314913e33a2bca99394ac23cc395334e5ac6589f16b366674b74ec4e4658bb50cf70af2a25242c457a763bc5d89d99d32a5ac6742b8b12762cc57aee5ba6e13e9f8578a92d22b6a897109998b1265d8b315e0ee26c618b315e2de63cad942a89716a42142cca915f25656ca999d2d25dada3425c4a884ccad9372965db52aea5e1522145d943139296aea4e1960f4c389f16e286778b895b286998a19531269b85489f2d293a6a1632dcd705711e126274579512d62a4a39622a2b281e8572a224c3b86713e10630e4997721c484ae8b128e4e4a896e0e52e2274a89870fe4fd4f286619de26a394a38ef49c0f65952b2e62c2a89430931425d85096e7ba462664fca3895949296575772761773bc599711522849da5e26a684aea6e58428458cb735d25) (k 8 19 0x2a49c84d3022742ec939932c663cd7ac209eae854a7e2b6a686583f13614c5b99929a302c886595d24e4e45ac5b96308c13d4760c959620fe39c5751f0b74aca39ee19633a4e85b952a58664c984907a2c29c95e748b59632c23a54912f15e2dc448358f73026546187313a22427404a921b4a106525613c2c88b166174612141c4978d71962ec598448410a2328810890ae2042493625e3a4428a488525e1ce5d87795ea693a2964c8658659ae3bc5786f25e1c45884daba5498a3022bca089f0a928221460a9611a4e42044f96e214e909f4bc6bc6185d89d5c47b95d1522429f94709f2422754b09b13e2244c9d29a9ca2820ae68460b2a524d48c788510e6a4de8a097332a60d63584ae8a0939142524e915d2e2644a08a097727ede9534bd25)))))
(br 42
(br 182 (k 8 17 0x12f1d23dcbe85d0c31cc5749090218441c808a11072665b8c315b2464cc618af64c5d93a0ea1949f93916213c2dc9b14235c24c389410b22c45095e2b25d8439611d249c9f8bb27422c26c9f8a113a5bc619ce35c578508bb13a2bd1f40426c4985d90228c58a0e628136654812744f89994913e5085b8771261fcad92313e41ca19862bc164508f715e27c8386192713e5cc4d859204b10af09b15e20c5d8c5186284a308b18a26c0fd470af4dc27d072c42bc4189d1ae22c5b9ee9584443a87914213e174b7176a485b8a110239c6a4a98812c53704996251c215594e5170bb1ee24c4387f16e30c4f8a89592b625626d3724e1769985b87924e24c4389f4ecb115e14228cc889f15e30c852cd150b3136166204608bb0e632c2cca322218a24c9b13e5885b88124649c2ec9189b19630c598418d71862cc2e892608958f71ae5188b15e5087b9611861cc4086121505) (br 172 (k 8 16 0x4f2024e45d87384f3046282dc81062144388f720242815c44a2a0f4398a88e52ec838c12c42146083d25e19c1ca19c36912628711662a24847285107121446901194af10709aa3e674a19614841dc5d8b332a808418b329e45c8f8e50ee5244687b3040641e88b0f6246429151261964148091515c39c15caf0af0f4978c12dc414288a88e2214414a490723e0ca0da2787124c81202454bb2244bc598c11ca2863945d2c49f13727e47c4685791518a1dc4188d1963289187f2764bc65885106408c312712715c4085b90a47c8088d22a2c432c5449087a5c44187704e9a8608b120a30d3f27c314738b122a4948f92f2cc2045d8852ee2dce528c4bc41d2516345c5c44588524a584a59471822de494a590526651cef20250c93ae616639441c929510e2404650f624a51c93907454e71172fa3949291510516e18c398e518a204c88bb202448c15249b) (br 131 (k 7 13 0x24e32c4d962214748d712725650c6591f1430ee6193f28c608ae92113b49c53cc98cb14f49c578bb414574908a113b1425cca98af4acbc89093550d150a09431860f52127e428959330e654c4291527e9293e1d22ba4549b8e91262c4af17630517) (br 136 (k 6 13 0x1cc2bc9086d2962ec2487313e588398c315e16227cbb2745745b8491862ec850aea6628c919472761ae4849d94729613e2bd174ac2bd5b2868a8ad8c116210a2bc9d0e62ec4185793b35d05) (k 8 18 0xae94d484484a09790b71de35c1c4248a12bca58bb574be98a0af26c6583c91f27ce50b711f2ec124af13a9a8468b31423044e8e94941fcb98a32761662b65acb49712669d96e16e26c45cbb06f2b64e820d2113a5183366c5692b65f45749a95b5459d282c99ce1362844e91735c16622c28c908de738d712b2c635c618bb1662a2224cb1fd7f05716230c938f707f24e3dc959660fe30c6b9172756f0b98ae20c998419730ae4cd2b2862a228d2527c2e6959170b12662349f0a194f0a24f8e91624e8b32bd150ef1ae2d65b93f1332ee4fca38919472964fc9994f3dc6b9275cc08315e494c135c3bc4f8851421125896e15e598418af30d3b05b9153dc4387295e27c54c2bd3535ccb4144dc9d86b8af10a1ae2bd372de2ccc527e5f4938b88b89b922c30c5893e2cc9f8af4d44ac5989f1761ce27d270b31ce5e45d90a5a42bcc547d01)))))
(br 32
(br 182 (k 8 19 0x1162bc1b4409621e41242843c9965745d84995e3bc1dc3f99f14221c4d8bb2ba2bc77b4a5489788b2646b4c28451525cc9f865a4e4e8739170fe30ca993f25628c578731622641cc5d89d1361744c8a32a50708b12312621ca993f25e548388750ce1b4ac8791324bc3f89d1862ec57a3e8084fd271332a65251120eb28508bb1363a44c8a32ca15c588588c345c2852708b17d0ba548549466444c8628712b6265590b72b2644644a917628cb139c2645889b1862ec33a0e0e224c328790ea0ea124a10b7264f705316e69c5195f0a3162594658c31fc9d0990990f22b8a100d1320a46193a57a2a16230490849a5e1369382a4908c52dc61890976778368c10e22c44c84c942578368870e22c46085d0ea16615e22c658b316e21c492844c9ee24e16e3052141d05) (br 172 (k 8 16 0x8f86f1ce32c3384d88318626449067112264938ae0da3142bc928c124c3a8579321025fc9794926c4f17d2424d49292f0810e24948d12523e3dc459822646504489326ca48991967483789b0651de1ec5792621c5b8658b72041cc409121024c8c3414518448af0f2264548919bd2762a4579620b32c4388992cad488b8af30e35cb8b222e229651d1730227645d53242ad8c69850b34ec999811120f21b4578939172d654a42a485888150c1c4738af4951509b22e4fc3c8c315e264588c112f18a2924d88d0b98e21746088d13218a2495e2c44fc928c10c524a518af32c3144690524a5d83dc5799621c4c82520a5b952838c187b8b715e124448c548501) (br 114 (k 5 10 0x2645489d09d2ec264c31160c513a2ec5795230c4499615226c4c8b12dc2644e89d8af48505) (k 8 20 0xae94b1822744c9011022a48385186d18619c578338d71361dc778af27428c1e88b22e20e3dcd709d1022a4839171ee57c274408991ee7796e1521ee1f9731de1dc4389b0d628c4c89d2bc6185494b10e264888a32cc650a30c22c622c8091f0452343695213630c5191f0d73bc9d0d53516f35a6144e9412ba1160ca504749270fe2bc9d5342ee30ce95f4274274811322c4518a095d38a5f451952839650b115e48493899404c51631ae2bc32c6bb3615c2846289b1762cc6baa630c2ec6b8f70c341cb2a4e2c44c8909270c324e3043287f1162a4ef0870714dc2e95e1762bc419ee918418d7445050a99732747483f9ee0fe1125189b1531ae142314618fe5049d13729226c504a48bb2746ba2e4082589913608d1fd7f08929244432abe11a45c4e8cb2c4194369212bc8b07f146284c38628b110e28ce7173292174264493dc28caf2cd15))))
(br 172 (br 22 (br 128 (k 4 7 0x4d9830ca0ea1dc658af2242bc5da3e15e264c5) (k 8 17 0x1762044d8b309e87116221cbe8af22c4d9520921c49909b0148770b246865152264af0b10da2644f4bb39c1e41949f2422bc3a8c532ce50b71022cc548bb19d2c21c5ad09b09e3a427ca4ac6bb85d9610bb1122bc4f16673a6a14929627cbd93d28e1d4b8aba4e5250544b88f727c4d97645c4c8389710a22648b8752bc27eb88cd85f2765c4710cb35e165212a413654899146628a993308145d25182838b698127633e4cc9193b64413422cc8b024085d8a31521e4579b130e644b12a216654cc095116249c8b94756c929431072e25fc48c9da8670450cad8ae8bb28656c3109a4496d4840ba314b69526044cca198538a17461c3f8999bd614d29992243aa42a4a2a37e5dc4ed531361631369986310726a2dc919472926589d8712a230a58492923304939471472ed9b1231de63ca4947196bb83dd231352c290890a2a2eca4aa6448608712463bc4385b85b9262ec9f2a505)) (br 128 (k 4 7 0x4d4618b11762145ccb30750af2c44284098a30521) (br 138 (k 7 16 0x790a60f4428bb2b63145988d0921432b64488289b0eaa496d0c4288ec81095d2764142e9b134a6154911a5484f97113611a27c5d8851862cca316330a5b416c0746d2b6b89913825490215230e5c47909f0da5785196315e2255b10750cb10a18f720e5b440a422cd51) (k 8 16 0x18a3945f4572243984911a12f5f43a83988f2ec5b84d8af16e1962dc3cb3a4696d166188b68a218a164a495218a2245b89b0b718632ce52da2645ac658b71ee1ca4940889e26a26aa495d24a328a3ada5490204624c4f8a90da3a463c358e907526c4f8a90da0da4f49308f1861b4e7394b684d8a90921d45b98a5889b8bb196306b08658930ea7493d0e90fe2242dc288811662a55d176929820e716e1d4a313619426c85182314314448811828b89393f0ca2145852518131424ca996d18a164a4a4218a58846982548e90588a906a2bc2245496135e2bc1a8251d24689096103111a9c951195351832da1fc26c3f8cb204749652149f41c314548b30ef15e49483aa216e4944c849c3593e1d4a9a7632c498b3152608438851662bc918408b310a2a53b13324e41c91b362de21431549152bb86088913e41c6baa69086088530d05)))) (k 8 18 0xaf27a4bc9f88b071126204b10a11362ec32c499ae3bc1c44d8920e226c498ca548990c32c64fc978af1421ac748a927430e58c2796e1b49f8b11ae22c518af1660ba1dc438650da274579521621fc9789d1862ec57a3e8085785d8af26c26c618732a64fc958af1524e8991468388b9371ee5749087112132c368b71212041fc4d9332cc1749f0bb1ae2c44585187f1169591715e03a25635c3527c9d0a32920c231458ca9b82174574d28b24e4b89693229086285d0b26445789d2a6484b12a424c2ccf722e3a4889328a80cc20465116314918ef10e0e23043685d1764f85b83d0b2314b48c10e2644b8a5e548c322211628c499110a9146598838811de2dcc513623c6589d8af24232c752c423c6b8c11762bc23d530c62c42ec4786b1162c42c4b98290d49f17724e618618631022dd2308f15e35c458b1444292314578bb4bc2ec4093e0d654c778a90c2315232222e85d8611822bc7528505))))))
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 238 (Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 117)).1 (Nat.shiftLeft 1 107), (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 117)).2) :=
(br 84
(br 138 (k 8 15 0x29e1844399524a2962ca644a7ace3154906d18a2b4439952f24947117932a6d4c28410e2256574ceb420ba4aca38d6256104a49466083980511e22e4fc9588d21c8589f28456c9989b2e653c8ba82149102274c109b2e6a086d36c39c6d82e85cd7f1b25ad956446bc2185d14e26c62883b626354913b13e45d2513f13353cad84510b062208655672b60ba216b38e71b656c315e4928e21b62b4ae9250921c44085d02b47114e24c1243291a16af20450c4c58810f71461cc418350b42080b4811754930459c2095b3b220405a6286288f1b4ae83c8a70d6c6a9290ab20cb1b24cc7f1261267b8498c52fa6546c9ce15d08a3894921e408c196703a6441900a1845747b99d2fa2b42e86112629e3dc219950ba5144e9655e4014bc89d0c2a49820811ce5743b8610ba15d17c5b8408ba0ca92644cea422856d) (br 146 (k 7 16 0x6d8c1282296658a0aca364578a594115ebb92f2761b259428499aee2bc9db2a11a524bc90b19543c6084f4c28c288a5f4468f32cea48a325e1c57110b5049da8a27628c878c193d02d88d5143e88a3154913b12632cb28a313743c524195ab2c62166e4628652766ac83b4a99ac21b233c8593b20e45c16c6c9a51f445c8590f5c47110f14e45c5787727641c29c9330559) (br 178 (k 8 16 0x3c89d2a64bc678af0c600a404274db09b14e67b2a08d11e6587115e3045d0cf16e2bc2044d89d13b2a6678a31b228a56430e276ac8cf2a620ac24988a19e32c5843386128a404930b728c8d13314624d2f19422c478b707727e5844e8f70d4578409452b2674bc93d2c228c604605010fa1a8a1234404b19332a636c61cbb87d19e0fa36d3f24e4e561115350ef2562bc6784c86f1f422c4e82b15ea983884128a4052f142628798b895b2764ac7b86caa65850f1351e6635270930d64ac5b89e95d24e5fc219430a19b61aca993d585350cb1264acc50c992726a59c6590f1426d8958450410ee4aca08c10a61646c8ca7b8fac08c990f25e50c9393314b21e1744bd7132213a6449e8a1315490c10ca274538b726622d2b26aa288084f8cb0a1274c513d4ac7bb2a1b670436c710cb1265249a89396f29638ac228a2644589b126524c15650b) (br 162 (k 8 17 0xa494f19e14e13c7794f19ebb84ad4954ca081b92b30e1fc338b71063cca9b3a3564aca993d4e460c4986750c5246acad9531ce5253d33a36ca08a48870e74f4508db2823f92f4fc56c8094f27a5045b49e90133a3283f87d1261e4c514929e4f432c6c99d28236c6518a24d3f05394136c4e8c515a1ac6cac6578978e70e725e53c778d90cb1e46da8629636c569e65052703987927e498c115e32a22c478af0ba228a11172a62dca588714614e1dc1683502a6e45193b0cb26a1dd4920428c329822848d03d14224c958ce9911c52f43c3645686515b27a738c199d53c45c9589d1b6284608cb0a1196b58608cb142ce92f43c53cae84bd0f1ce53c62a9254c95a661a13224f4c08c55246da4e21e36c999274d50b) (br 154 (br 172 (k 7 12 0x13324e0ee32d0f10b26643d7102217310c3b82799d26660d715243dc4f8e70f708d0b43e94e60d6116330257456c9ba96126196879073dc5188a0d6266878a327e27e49d0722e3285184915e0d41ce114578fa2788595d13e3dc6c8a310722e42c51ac22ba45c9f92721e1dc42ca98f7306b08a3104651c43dc1a8cf15a15e3dc6516315e1ac4cc9360c2768594e16521) (k 8 15 0x2a639c368658a71ce216498992744f47b8af14646839d6114218428c498da0ee2847b86b12621c9d0b08a10b23dd0f08745c8d0d442c878f70e724c4d86d0c22745188b90b2343dc3186f11a35e694a196b3326f53d13228e4f58540426649cb18f7584518e23285b89f14e27e2086b10e43c43c9386336c7b8958808a14fc998438db43d7111714b1ee27cce92b5dc8392714b2563cc93b7aa489390721643c7b849d1721ec8ad21960a641c5789f2027b8958e72025242089936c13e39c810821ee2bd8306b2ba23c3914e9088a1e649cce8592025c42043590722e43c7b8af08d0c26d4b8a02165811947d)) (k 8 16 0x9388709b342674249270ba4bc2c86d0ca8082f8a109f10e0ce909161ce14c29c6589f20c79a4e4bc57a2e1162bc5c45388727636457a5e28c50a1e2a6404a0849a162964843fa6641c32c809072162ba48480b8a938a9a1e28c24cbe95e208a799d2da4fc4bd271530ba27c4f427ca994b0b48b08b19627c97a4e24e2bc4bc411c4124409490ba90a2e19627cca9710e212619c6591725e5257d27a85ab230254c9994925e1b21fc14c27c831e64bd2712f0f21743895e8b8108af0b21c443a0e10e18d0f10124e43c3c88110b1ce3649091629658c9f87f21641c6d86581f15e3893e21e42c9089b10e2bc155747d))))))
(br 81
(br 144 (br 172 (k 7 13 0x24e5442686b1b61b66046295d2b61ac9f82e8c50da20c5ba928a81ea0218a134188b98ae23c49c478c566c22c3baee1ed0506d0890ca2ee8286d0ea6087b0824bc619021121dc498c30f65dc32c9a9672da1d457a0e454ad) (br 32 (k 6 10 0x2de454a585087930c4055d0c514227e53c9d22c4544d47f12b2ba50c45473a0e32c8098640824c629122b4508628610ca2745691109d18a8091624e57ca18f70ad18629e30c568fe3dd1520581) (k 8 17 0x39c8294111613e53439ca694122a2dd4f18a5dc53cb497f27e52cb992b2823993b22421c458310a22841440e4b709da0a5341c8f621c89202116404752746749d92b13f13a164c889b14e1fc4f98633260849d0126e24e8388387f13e61a6a16e5dc50a0a4086d8c311610e4141884516430c2f8c20f63dc9390716e454454c522422c5794213b13e0fc28893142116285494548283f8a72be27cc3205811051160fe414978a718241c8090227c3283081a90222c4f8c52756d1072962745091517727630d6d2b416e0fe22a1446d27432c8127c5089994b27e2ba5ccb3829304454ae94b4d4509ce13e1fc4d8770a12043c986029674628a15042044f8653221645dc4589f2b422c4f88106252450a0a4042ee5092f08a629415b42d))) (br 79 (k 8 18 0x9b95d2925bc9793f2561125643588318623c3223c89d0da224ad0532561341a8550ca0225687b93f07256429887224274618ad204511470ee36c9588293a11e224328f20725743c88d2e214c958121445684184d05a23c28624c552b2449026089a8d90ba3144689288126a365590ad5b43044ec2e9023644dcb889c85a5b4ad15471454224a09791822f2ce9331b21632562bcf726a4cc56b020b21c42e8c50f22b42e2304810e216ada0da1643c95f28e314288811b62b49a8bf8591124ccc8951286186314db26a0cab22861b20ee2b9613225046287f4fc2bc4ea6a93858c9d8aa92a0e404234568a789da6615d351b64144d4ae88a8db2b439b2a5b511) (br 109 (br 136 (k 6 12 0x568891ce266b193b0a10da4148a87b26e4bc998e72cab686282b46558c8a93b0c50a711215c7396f2b4998aa5b581) (br 130 (k 5 9 0x3d8c314524e24e4ec57856ab21c5650c130d1505515e4fd25) (k 8 17 0x9324a52417ca287f1ec628569860f630c6108b0ea13c448c52ca38826e1cc7b13c4183d89311e4e87915a608388452ba13aa4a822c6224608c30b62823043f0892560b49f92713630c538fe2b650ca4937186479022c257c23c9a881135604a107522a0a2a793527e49ccb0810ea26c47a9210210221c60d3518a4e48a92622a09d6f4ec30c274448870ae304ad18a1423143c899136194284ad182028af13515e30c60901142224629150af514410ad26a574264c314922ab7ab2b285085d0be15c618af1324f48082e881186a482296d0ea5656515949462a5e292284304ad92564c58ca2a2a26a60d271512da4e493a5e0826042a9861020be30c93142b78f68783092b11e3dc9387b0412761843887b1421550f25e4942da24d3f27623c24d4106515a15a1b43298113220aca494c10cb07b09b5b49798111e4e8c191529e4ac2b92f16d11e5653f24cc309d19610e274a131507))) (k 7 16 0x36266c35857a6663c438b727627650d6314716e57cb193b31ec18b297727e51cafa9628e7b86088105a495051472da0b49f8b28372be4fc574441ec438bb9ee28a9e89d15d2049c89e94b14559413a9d8f61364696e87941))))
(br 108 (k 8 17 0x286136a590b26643c7b8279150e64cc878f72bc45441c4dc9e91129e60c5322ab188295f2a61f4a1a964cc3048284f3dc29c6087f0872965641c453881142414629162bd1510518a13a57a0e18a455111ee9f85091510e2bc618a71024453527c2c60ce58c49a1e1fc58c608e627c9584fcc111a43c8b29c1e43f84f1e62b24784987f25e3cd3f1110f233c539632a6879272b41dcb086d13e24a314710a118a4d53d25e57a2e0a63cc24c9e9392bc3144e94b1422b49a92f49c1ac4387913a204308c51422a64cc3a8579530d621c4ea6a3153b22e8789e96527e1f43c8751825bc6292f444ef) (br 87 (br 119 (k 7 16 0x66c7993b09e5dc60cf70730f620cb98f349c9f8a893f2ba9289b9392c23145053d24236c36ca08c549d172661b624a595390f22dc2a61e53b0ae24a594db02d0aa1b65649d95d13656ac25c4468e249c4942a93b22e2dca127a3050f15d27a54c9c89909c92629d3b19b2ee9b88295d2724f56509f276284c50932a61d4629352421b6484b5937276d495d15d09e2ca39d77276caa7e2765b45b53d0ba1e4b38c543d11) (br 109 (k 8 16 0x27cac9432764fc58c54d5d30e4ec53c9d9431329ca2227219e15c3a8935ac4782a87d132544508b1b363d89d43c938a189345c5c43e839841404a88c11422de11eb189a8752de4c8a115d04513230444b0220a222756507d112154328a116d0da40450b022a224c958d6142ae9271824e44bca185686b264504b78c127249a2ea28b687b97f58c9f96f0f34aca18798934ec50c299832763cd2713b2a61cc9c8cf26e1424ac4789913e3cd632861263cc4f94327654d3f445050a113a28a9c8b19392b243d1727632a565054945944f87309f26c738054738b25942762a8e23043a92623ca081ec2086f1e61cd8127624c478b294313e525590652ba2b43055115d5054522439cb98f32864ec9f89f1272be4ac7b83d8ad2be5249f2762a223ce7484b294127515) (br 79 (k 8 19 0xa21b4329123043c85d1420652ba15c890ba1125098a2b4274194890b21ac49c2b83b09257439b2a285350650ee2b483845a5635e4543b8ae9612564cc8094d2a649d954d4f70830e2106af8b7276224124328938b7196224512743ca0a10628482a5e4940da4e8490e63042e8629421e47b8ae93f2861e43043c87145493a0a494274418c50712844cada168929070e22849388b9772a24ec5b449a7e49c99a5e0da24c3c8279331264e87314290827450d35484499653dc7d12522e4543c86e4609a530ab08290ba2420f4368510621c4a8a2a1262662284f15c8902530613c7b93d25e468991214045449a820c6595d33a5849a85712644a42242808320f25448089922e4944048d1f41c42785d07a144c556427a30497aa64ac49865a7e49cb18a88a18570e649cf713a8a89d89d41545) (k 7 13 0x564234f30860fe54c279630f24d92f0d615a41c4c86b0aa5ccb18f32424547312f11a1122355d0f2418b694524a2ee58c5b953414998a99772821242b9330e6414a19ee2e62b42084495d15a3887d20223450cb989c88f1531cc4689343c93a7a505170b70de304504738938f65387b8731824fc930a98ea1442e8828751f4c087b23c1ec8b8aeaa6504ad0890f61f4a14848b)))) (br 96 (k 8 17 0xbe92502a22c4787511108916d22d2b14520e44459482889222c29b620a444ef0892e25743f9270ea8b88a24e13c9f8ef03d2248b915089136a284688f13639c499152da22e11224cdb266a285a4089d90f1171262a9110823684996127e2e64ed8522a0524556d2221552105d13e0fe8b84489343c274448930ef60445820c248aa444618ad0bab68cc95d0864ac2ea8a8287d1271865943e8ea2564149080512122c8ba2a28a28a1893b2ba4bc82a4a508a193f1e61122b4328a185552c7b8a120a404888499451164cca59252229593e27622c4f8f325e4cc7b9271ce7782051524a09f32c22c93106a58929270ea9e92f45c174ca8ac8499125c4810522842088b09b26e5dcb6849ab210445a0a1f52129c10626c7705a1f48595310b39c2243e92617f1261048b2222849596528a494978ef4cc24c4093d2764442844e9de27a4951725e8784e90714e4ec4d90514222a5643a9812e68b96549cb7) (k 8 20 0xf327a1bc2d8db11727e48439839a7a43c4399627c32c249430b628a5084589f1b63bd271ec4c83bc4185b0f61fc4ec909350ea4153d0ca26d270411423bc9792b43cc31ee0da1121b4a12823dc1144593d20a2560d4ca965049116859251024542048a8f720a4e436ae2684a13621b60f25bd0f25e41499aa20a12ca4089292b22eb8a82a292109b22a4cc7990718609322c738fe14e26c3f99e1ee24cef0cf13e1fc939071331b651c9395102a8a8aa30a35e5dd350f713e959270f71428a8ef5158102d10f142a893917125645c438f721e7148aa8a0c24541480528243c50acab695a22e4ac42c73aa622e1fc628ad13e1ac3e92612652cb38644b69492822963148a99342c80a42458ef25e9981ec618fe4143cc8a90522c1e48293e45d270772e645c5083b9612a6284ef1532e64ac779611429e92f43cb7))))))
set_option maxHeartbeats 0 in
private theorem closedC2_5 : ClosedState 238 (Nat.lor ((((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 117)).1, Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).1 (Nat.shiftLeft 1 97), ((((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 117)).1, Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).2) :=
(br 81
(br 114 (k 6 15 0x3c88d28a2644e8650473040ae5889d314234398c515e274cb0810875144e91e27e4d8a38b711a5644790a28a58cac94914f59c429770250a25bc3f8412ce27d1f10f10f29c4d96e8589789d2b2828e7) (br 79 (k 8 15 0x409772964e4428ac90121ca383f86727e0bd2f08d22210236c4288aa7ea392b11126a4044088f8fe4fc8743c43cbd840a6a1024847f27e9388f853d7328666c3050f24c4ea0e24e51c49d3f24223e15c578d641c0e215442a7e4984988f921204c10428552048d0790fe0f25b48120e0ae47c908af20e3593a658468d910a13a1e48285a15a27442d3f28e5241c4238cb10a07e4392729287a8a478990350b233636c90ab25140c42a8c0a22504650e2181144544a096551424c6b27427432885264c5) (k 8 17 0x23e4fcb88bb0b711e858a78bb29649d010a10772765b87f11e2e649ca18ad9432e623caf94927e5092b41c0b9a7e52c478ae24c5da9e48ce745426c8587713f0de2744d87f4540c88f2142841f86f0fe0c14545895e4bc8088f22211e1bc408a08ca14c3b9230811629383b94724ea48a59511621045797b2b29290125e444e716f2ce51cc38c12b639ca785382d29e4788a95b10a24c2743c89319c22a4094e242574a78bf95f2c64856d1432924855921c2145091e9f88a89b13214297850850a9e19c298398de43a4e838c189d256142b184291520265c11c93185162404a11965787f13914530658c4716f10a52c9f8ae145302a385721c2c416a0e1c48f43cdb)))
(br 93
(br 114 (k 7 16 0x13e0e221d1f10a4847389307d1671c4af08226c26c3598a23e2344d88310239c484a794b24a3e92f1412f2a293a29e27c9089b2c6104c106d08226c388750aa588538810ee2dc4d89d09b13a208e91621625648b87493e498d910a8582092725e136a28b12b230505) (br 119 (k 6 11 0x15911a18223453af61361424e8af2b23589aa4249c4d49396213d49ca892124a565050851393025954b2a2564136ac88f2c493a1e1421cc3f8830e22bc4f890a6a21511) (k 8 17 0x7389b0d6126338a702d0da1d4a12b21ce3a4af88f23e13629d594d42741689307393a23ca895953d1518221421c3889b16316e1044394e1ac498a78c50ea18a1d4478c148423c3a8d65083a8c125656c26d3512623e9296211e0c42a87f1ce2bc3088721448c3988716215453c478a719c498ad8871ce5144f4428b720e978a723e16e8793a16226c8a9213048145c314a492510518229ca889d10552c43a3e0e22344d8a114e3050f28e0fa21c21ca591f4bca391521ea790713d2ce3147487f0ee61c538872d610e3a50758c2bc5097b1592f6928c51772462bc2049d09d23e1fc4788158cac8d62145043887f25e25e1fd4d2220aa4045791a1024bc8f91114e23c9d21d1707d11e2bc1361c44790e4f48d14b22214c9e905275350c120a2962849a88f94926a1dc50a4e58c3f88d1f41245788518a305594849f)))
(br 87
(br 162 (k 7 17 0x29248c36d0f0e74542349593d14f15a2144391721e1ac60c9391709e1b4829b64f49d07d1666c89786d13a3bc9e98a508938b38c510a49d0f07d33e47c10c4991a3145686282a8c54bc9e9428b8e213e14e24c791b633223e4c95d1420b42aa0a29236d0f02d15a2351530458cad8db15d33a6059f22aa08d38d3ac6564a18a183f87716619a4e126142ae88b93e2cc4f48ba4e878598e921e27c3a52747d01) (br 172 (k 8 19 0x2cc5b87f0da1448a85913510e3c8a705120a4549f1212c20f4808c124c2e259c839853020c40e9251ca608b7a024c8108490933046c91a3141cc4781e41996333a3648091f02f29c8391523c7503b8a721e7286d234b10873362b45988f1b639429e4ecd494945521132584850470fe3641cc3a8d92a2414838e249c41cd89251ca6084f8db2de8089090f0b21c429c3f8731d25944f8791828091a31429c1dc9a94f21e7788b89324a43c938a736cb10931ca0fe4c88f2147d08a86529c3a860c3d9251c43a9262fa1c4568388c524c72831214404429252a2454328e90491d2608312343946087b1de36c499622a88a9052022c43287d15b1013a43d82b20e13c3283288b86522a3a8ef0b229cad2342c41cc589b62cc931852e25248390f0db22e60446a2a1c445cc08652de36d0126441) (br 182 (k 8 19 0x15d0e64bc54ca492b1b64bc4f89307725e27c6d8b754490829c4382b13e8f92f4fd3b2c641c50ca78b31b627c4ca4e2464aca893f21e21e4e53b24e14e124b114205510e0f4399421e43f87d1dc4bc3582b0e60ce1ac398a21061fc490710d621ca127c5998a14e5244c8ad9172924eca192736c2224c82b86d132509661b6264569050ad0f22a8a127d1519d202444b18e725e41c444b190721e3988090f0b214e47d4920e93832a7221e58c9f89314e39c93888a2a2848288886d90520215c4987d3041881d0b21245686d06d284b318121e274889de20aca1de36c2726b4932921e43589d09f25e62a223a4107274358791260541c81131521123222829410871263a4ae8e22841643f8778db21e4e8379420ee4bc5983b8b30ca1641cc2b9421c4870d61e47498a13e274228b30932226d8509d28a90515485) (br 62 (k 8 16 0x159672722ba4e4ef28248ca18671ce272574ca8e545c8385099333250427c90b526f436c9092b272574485350ca888959af1d219d0515b12683a7e15d36c588b720e878399212723bc4ac8f98d32a3144295d444739070a114e61c484929bd4bc4bcae98d18a889011ceb78d49511ca5ccae8b11b687a761b629ab792114f0c54841e86b0a224a5089f574314729bd4e436c0a88f1422642290a1ca4948285086b18a2c55d0e50f418a2751122e3a427d210e2284850e93222c492a728f89096510a22e214888d918a598e539c36c538b143c314484b88871d24fa0eb18b09392825241c4208651661dc538b1534c68ad89f4d42c29d949162314b2a020fe1946d8b12765cc97a1e16223e9f92f2724eca1a0a41d27) (k 8 16 0xb31de484828e91b62c43a4778ad2343f8438ad11a2142b47f27c41c21ca129c41ca788d24c29e7393b09f2428390f20a1012cc6d86c93e3946290549c2345090a248a192b27632c5390f0fe14c41487a9e49c4d49093b15b14e1ec298ad49c589de1062144693e4e845d5d22a1dc314908c116227450ade10a4550f0ad0850da508a70a72752715c444919431ce4542c4a697d1b68b82da3e23e404c28e722a9d90707118a1944289d13e1623a4828749051943649d47c2cc468e9202364588c50fe394e70b88c127c588a741d6315d2422c4748539ca4d45247493528636c58a2a18a50c748b14048f8b093941483a4e11a284538509b60b2394838db2c50f0728c514e1ec58856a2a4e86f0d91621eca113b0ef1ca4e8c11943941dc598d90d63940a4228b301e3d8ca4c87106509e4f43989d1621d22c56513b24272858a2a468b29150db1662c50f0db07322ab79074ec9310581)))))
(br 135 (br 108 (k 6 14 0x933044bc60a4e58c958ac93d049c7d304309321021e48d162274e513d0820f624cc11421fcb312707922a45c409821fc4281cc9911a4f4a70e52c44e8a123c8382a8732560fe4d911182085264609662849f) (br 66 (k 5 8 0x9f25e4f4284409612225682a8978611f44d83e8931362344c9592cce5) (br 96 (k 8 18 0xd883fac236c8081886d13a36c410b310232c3c8db1f423c4bd270aca3e49c509de36c7511729e4ac7798514736c23497a7a25e2844aca78cb142205850292ee45c9784352429c9d8359962846d856a582049e8538991362b45b92b29e3bd4b1e4358779b63084bc6da9293a8a29253c2c44c8a718408cbc9490ae29215c21ade2964ac9e87a25e36c9e8b11849314f27a2c51f0b149c659ca16627cb294523e2846584f96504f32c5251f11f10b0ce1e871142b184985699615a158a4b621c450a8aa5a4a11a2b44084c8ad102a586b25636c36c4096228515) (k 7 14 0x11713e29c35829e27d355c43f83f94e3e88585514e15a4ad010ad10229ca151421c49d611364ac47c4f87f2221cca595ab38399112722841fc650ea2022dc628ad142142929395153d17313b2721cc9393e9782989a867184a2811a5e4f49383f92f28a49ca73945145086f20e102584808872221cc9393e2c2404b287309a4448f36c3bc9391f27632c1ac8387f0ea4bc928fa394b1)))) (br 147 (br 108 (k 6 14 0x308650da204468b089d11a3c80e90e182589051352865244da2a47c13c26c608a129c2051f27c1422c5150fe47c729ce14265c2d96335642d07) (k 8 17 0xdb16e0a23784093e3bc2dc3d88314520221c3285111a1e49f11e6588b9412024bc5b8e51de7381546f25e25e8b8828a73bca104f0de4fc4f8809071de5685312f0f63bc439451072b4299422c44789e94510e23c5690716209c298db32c738e647c5bc1894713e2048089094b10e18c829152dc588538b10b727a5145389f41480a3e45c1de5691f16e3946d9ce3f83a8ef11e27c2cc3e8a111a13a4787b1066588b8cb14216e27d1511e3b8478bf89d454729ce0f24f4b29231d2485010ef20a15a2049f20223c5888d0ef1b645c8a90713e5084e88120e6584c89d28a404b28b11ca11e4f4b089d162218808990ee2c45739c7323e22a27e5ac2c4e52ba48427c2645388f0fd0b2028f84e8a48e513a484be93e36c5888d32c3bc6d9211ca2dc4c9ce3f9822421025b84f89d0fe23e414b339485)) (k 7 16 0xee1d236442a2e2e64148a965222274658852b452c4f99110e5b45887725e4f4a284787313aa486c8b124252460a2216d45ca296b13d28e1dc414d9272aca3e5388a9111963a4484729821361c4499622b4e709d16229c608770c1444ef))))))
set_option maxHeartbeats 0 in
private theorem closedC2_6 : ClosedState 238 (((((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 117)).1, Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).1, Nat.lor ((((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 117)).1, Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 117)).2 (Nat.shiftLeft 1 107)).2 (Nat.shiftLeft 1 97)) :=
(br 87
(br 162
(br 128 (k 8 15 0x24c9a8b727628c658cf1334fc2ed271161422644687b2ba23c32c53a7e4d4959661262142299525613e4cd6718a1761ac499334bca90f72da2ce9595b2ba4cc0e6a793f26630edf93e07d08a524850f710ab6aca10a2646787b1664cc7ba5e0ce114a936c3cc5a4b38731e6958a4a8658c52453cb592f60c7996306587927c978db50c5510f2c626a43cb192b1ce09f604429273dc504db25e2ab6a12b126c195b0c09b54f45252b50cb18d616632c418f70570cf1e6c38cb2dabb8db15927a3dce70a494f25659c7395964c9f282ae84f9b919d25e4aca183d1541e4938ca2145042a59d32cad45c58c3c8f70d622c518930f659424cb98cb19e2ec9f07f14e21c7b92f1271963dc678ae1ee4bc8f2cc4bcae9732a51f) (br 160 (k 6 15 0xb199f24a56c9584e8e719622467843a4658cad9252566d8958b327e5bc92a5e29a4bcce92b2ba7b89d93f24e28cae89291719e49cdb1ee8a8e9) (br 168 (k 8 15 0x36c3a4af96733aa487793b4aca78534511de114674234ce9423a5490e2428c113312636e5952b19e2ccb38a715336666cc59352ce1261cc599674ac6794f3dc27c8725e5d83d89f25e1631123bd490e2428a992f2ec53ca18a18f72de5aca7ada91a0a20a53c919252ce54c0ee53c50a929a9430a32c62ec8794f1ce4fc39cc19af29e58cb98b987b2ce4ed0f27e45a561ee2fa4690515a3023dc2c8aa1d21c4c110a1760c4128a706d13e4fc5720a5096627e59c9d99719e2a65aca18772464ec479493dc2b4498a324623ce71491322b4c136d15) (br 96 (br 130 (k 7 15 0x4bc4c89f0992f61bc9f89f2be9389316e16e3cc499760f629c3388f13227c4995223e29c5d85d8a711e548791262f22a4991b122450c2dc9e86d2f2168a90821521049919436ca18ef2564fcb88ba083112174bb9422a87b9271265682e87715264c45aa6918958b72e22b515) (k 8 16 0xb18f314936439c7f15224c39ca706f29e5247792712629253c8f1532dc0dc3799624e1de49c5d8a232d433dc2ce1ee27c4985d47c6c9761ee23c4c87f1b229c49854a562b4e711f1265ba5e132364224e507bae24946c91a2b4caa7a0fe2844c8a48f30ca2652f36c3dc998b70de10c7988f12b27a12627cf7234494a10b712f1e64942297627a4bca712636ca906d1de2cc548a717611211a27c6d9dea491749d0f0710f221e49c9f91722439c458710f2398ac88b22e3dc4f86b1b62ba594c2866d7d2cad89123287385b92b0e632c43c939235fca19ee0f72ba4fcb32562dca32345684d8a70822345686b12636c508712a515)) (br 80 (k 8 19 0x37e5dcb18c08e717649cb582b88d166658b70590fa1547255d163524853dc2342087387113a364ae98a3dc42a7a1661b24f86c91a1b24ac5385995327e5c4469527387b89b2dd2f09914e1665ec39a5e6d84489d17932a16ec091732232a0bb6544494d604468b20a25345b91713e5944686d91f32a235a15740c5491521b66142b8430ba5249c85d8731eec094d1f48526a1b622454c218b715c518118a7146146b891a2ba494cc9494bc550570ba22c4bc732c64cc438a33150f13313e21c5394313d16f50cf715d27a5ecd094349c3bcb69714fc5bc2cc429962ec58ca902b8892563a49f152bf86c8b715297a3e8282b92314f14c3dcbb07628c3d90f28624e4fc9985310f2be53c9384d47b0a65bc339ce4fc7327c1d21bc33976414658438919ee27c6852715cb314f1ce2d24e4478a7953166224cb16e39cf745c4146588f2a515) (k 7 16 0x60c0e92530e26cbd9931762a45681ac3115a332332c896d2566c8cb6ac64c6792f10e2344f8278ae11a1f48f47c1bc4695d2b23dcb7b0222e0943c86f0d623c4987b09f0da23c870652f24947291a22e3cc7b9321550f1631461162b4f727e3a45485d9171d226cb58f31462a52b0a927627c8b8e715a2352545448c9993f22a13e2292f08b1ee1de47c2d2b505))))))
(br 147
(br 62 (k 8 18 0x61cad92f2ba2c6288779812b24fd9509f69421c4d8e929a214449492c2575410e219629c2d8e71e626cb117b1815345085b94d2722c55d0b135e1e66bc73aba3a56105156ca4a6a2c256c3893f14f3024e55d25e634a194139436c5243a92f2e6664ae86d0db0ea4ed351d25086291726a588728db2da534c143c32a4ecc0ae643c4eccc93f57453c48cd492127656c8f8a75cc4cab25242148b9c528213e3a442a7e25e4854914f0aa45c97967282da87504d02a674a488710a1d55d3145cc588f710643c9783f246b2a0232259c729611611621ec99a6a1813526bc58aba3524cccd99d2d6b69694848f8bb91f24227c58a7e4ec1cc7983990a104df9612da2a4bb87156461c3f8b129e48c2a45899959472a864bd051231962c4828a10bb1ee26620c508b12dc9d9494d49f8df8b71420ca674da9054d49f9492a507) (br 172 (br 128 (k 6 11 0x14e1ec5895d15a2e63cc2b4ae9168b84693b13259848c890da2ec588bf97727eae89906508a39cad27c264468852e627c5b85ba1e48d6509f1d219428c4f8aa22c22eb986d2c4c5) (br 88 (k 7 16 0xe73021b4b989f15236429cb19431d2a68bcaba1ab31e5cc90b524e4b1a6a5b416e1dc6593e174538791361d427c658ae6289d8db30e2dc36cae8e516eb285189f09223c39a6a8784f91726a26a6c95d4548f827d2111236507) (k 8 19 0xb6a2a41c8f8468e71460ea28db93dc54827cef27622c5187510e15c5b98a2e639c534b6a865dca48cd87b082584b68bb18a5dc54a0a2d619691a0e26a4eca18ad20e5ad1514c2a445855085052674b08ef20a1543c816879224188ad27c6b4728413361caa49612344544293739c7f1151351ec628e51b65dc714ef56c39c72a5e143082549210570ea2ec6c8079070eeaea922fa4fcae86c8752ba2a53d25e29a27c6c97d25e36d0f3942645189b0de2dc4849e95d33a2ba4f49f93315c568a91324f8ae92115d242bb86d9771544f8f68286d8e521e4544f85d0751ca174448d91de5748fa921766946c8ef2ba415b115a6043946d9055841449d8b723e5848788d09d9a51b6a495d27e8a88241d6530427c8a9070db2ca2346d22e25e39c4546d92f1ce168bb11e5486749f18a1d44696d34a2141de364798bb2729a88543c838bb9a535e41d0558471))) (br 182 (k 8 18 0x6d84844189b13a285492664fce711728656d771621522c49e92f1ce25e3645088b2ce454a091f5246d8438db3bc83aca0ca1b42a4b10e228c1d4438a92841ec5b93a6281e45d8a72421b4a90572ca2a4979422c44ca0a14226c3a8b30a91364589d0751d219c3289d21e778388a10ca1d45189b13a6c89f8a788b8d92ba58ad20ae29c628751b2275494544bc5a54327615250c1943c87553cef0872762cc9789f4fc284db4142d10a0ee1fc4588706588b4844d92f214748908ccb2a4e87904d8ae588da94125e47c1d521166808748a30f227477a1e41c4fc8b88b94f2be5749dad205d30227ca1182a4a2a2ee1c43a92f1431692ba7787327e588db0570fe4bc8541455) (br 151 (k 0 0 0x0) (br 42 (k 8 21 0x28657c6b4c89795a420e53c9db3a5e48baba08a27c6091738a284468af8b70b31b6d999d6354913a2f6484808908f716235a8798720221e45daf20eb084848d3222c44ea9a4eca4a6a1172249d8ad9491462c57d0e921e2c483a9a6283799d11a3043049f14d162a18a72b61662150f394314429390f65a4b08c116f13a58a0a24645c4f9b507522e1fcc09b5332508711624045ecd6901266c197d04687b35e3a4808f316239d352fab096b2d22c656c39c79a6a48c575991231b6539154fc124644b08ef1caad9214ec33a2845899945445c809070dab0a8618a57458cb797d27e5e4cc9431b65751520e405411351351d23f84d93f0e21d4449820a73944da8656c2dc7991743c2dd0753595) (k 7 16 0x56cbb89ca9a0ca2742646c85d112a6a7a2de5346ca825742c450cb397d3ccae8b33143dc3f8b127a29ca4a6a1462341447293511a588c11428785398332a5ac8782a55d37a144b993d22ea7965166314a4a0213a5bc999352b65242348b8511623142b865574a189088d2ca4d4ad0a10da2b4589b28a9070ca9c53bc6d921107092314328548711361954f57505))))))
(br 157
(br 62 (br 131 (k 5 10 0x3dc2c90f1251c4414a10b7282305492564fc7387b8b88f6194749490652dc58ce727e32c9f) (k 8 19 0x2b236c398978748850f244aba08a5744f89916621436a72274394158e916527219c438752646289790a5b43941e95b1b231446ac25c4710890db2a22cd2f13e0e6224468a74d43a9422a65c44e88f0db1d4629620d64bc378b71e636c589822421ca594cb1b62ca54436d6f2c69b85896e19636c9c8f314928654cb08a11b61c4918bb9232cad49c516f0e257d393dc3bc8f93f1b6524728a924a1eb3a2ca54c478931232dc599251e647c9fb0e16e1c4589254bd050ae9590e67b9372b64fc2cc4e87343c2a4c08f72925651f05490f2e2ca8751210ca1243aaba6289b88713e22c33cb316336ab68b70c39a927c4ac4911e2e64bc479668faca8082e84f8b31b64fc2721e8a49856cca995127e7792f41436cb392120a30e66c878479872c436c998cf23e58cb3b02ae8b39b519b5c4a895d20a9ca6a2422c48292f31511)) (br 172 (br 71 (k 7 16 0x871de47c879071e609c5b87791a40414e598439b64047790739c3dc9f8db28641c928ef2c4978c79912c23cc3b8cb21e4fc61cc095d2a2304908b114e48c7392515b16250c9293f454db074982584909012cc304589353bc19) (k 8 20 0x9096d1522cc128d909a19659cb793309a678931933dc36c5487126a5455b0db1523dcb58b70cf2d63dd2152432c3dccf2a2a186d8714944e49a96d22a2c24f49b8b8952454429651c436c22c4c8f711a54982878ce91f0aa61c4cc6598718718247c5491518adf93e1961de47d6727e4dcc3aa61b23dc3dc5b832454a8961292b2a0a1262349f8892c2304a48658850f6234499528384296f18a808908b12d60b12664d571182484e710e3267b87b8db0aa4fc4487516b485490db162929432b615d5c4608f32b64bc9f96f404778b69531de116234588db13eaf98f25e524544589bb0ce684584651933a4b6a6e29d0f0594a72424fca989f0ee4dcc10a60cb54c45454aca27cf74141947394927e32c1c4588e72924fc9f41c7307111a264b08e514e1351ca539831d2588c118723e43cad83d0db5941ac4c87521447c5398a809250990ea36462a0a1622a4ad93f41c49)) (br 42 (br 182 (k 7 18 0x11627c590f21243289088795136c7793a2fa5085d1632de25e8893f21e41c25e508410f23a44e49596f27e3bcb1124328778e925e4e98a27e21c368a314e1dc9087519636c4984f90a0ba524908f319643c3a9421664844f95a10e2c4114a493e4e84e8ca8a84292f16210a3044d8790ea3645889219505) (k 8 21 0x468cb19e2b44495b0f711a95846966162174569b62fa1744690a1625f4c520e26643c83858b3a11a29e5084684eb88a89b52ba0a2104892e22843d4d4234e50b110a828728851822b4282445152fa224608e5234234448188ad14ca483d0710310a24041e9122355d4d4828ca1361ec2148d2821624146296f282ce8c293911a4d5872b6304491070123648298d33a36ca08ef17120a364588589331ee778c697d1e66d94114c6155b274604a087713e0c436d851514d436c7b94307b11220c5dcb994f2867bb3a2989096f2d624c998f7256495710891b63dcc12b62ba21462a023bc2b43d8a71b63bd110b11b627c9b87b8531b63cc49aa68785893f2ba30495a0e1424fc214ce9ee41c58a0a22a1ec24c8a8db61c164959010422c421c589b62a2584a98b13bc530b12823bd5b2743146d8e52b630492858a0a20236ca08e51212ba4059d1251ca166ae8808a6c3872ab642892ca92f)) (br 32 (k 8 18 0x1b4a095b2926d88d06d1422345396648422a43c8399d0ee29e2c4a187727226571115350930e207a4acce9122c4c509911a2c4539ca0991427b8b120e828498b710721e1b29a91520a3887b86f1061ec828e712120a369412a41ee1cd0f0c12925042ca2a4e4990ef16521e548e5182468ca2ba47c6d92320e2ba0f4ce8714d490836850962828548711366289220e314ad96520a23439c448b1202444829b6266778e52743dc3dc6c8e24046049e8e64e422c9f93947ca089d24620247cb78ea41c08a304188d91c4a49210a91b43c8a10a12423a8908a90da5687b9110b224239c679a11821164843d8d6364a92ba1b2304b295a328888b10b12a45093a8a84587792627a1c49088b2fa1746509226c26c438931de588a187528424c4388887b3bc9d3143bc838870a61422ca5b8b308b07a778992663d826cc109b0a6314498e6228b10b727e1cd2f4156d) (k 7 15 0x4446089f0f23a4444388c113e569210a71b22b4a90a308a27c4d89300a044148790ea0e21dc5491e5881489f09f1ac5693a1521141ac2e86d1423649f0b713e9781e9150e62a4389628284f8ef0871051c4a91710a91b4a08752841cc518a9274c5)))))
(br 62
(br 130 (k 7 16 0xc996b4dc7986727250cb38c39732ee2ee21ce2a2248458a7e24654c6d8f30ee998799392462a2136909394cc24cbd933135152524729969b96e0ce2dc4d5372da50c5993f0851b627e5446526a9199e1352d224d531622dcbb9ee2562dc728a924227ca98cf0b1aba524a8a6a19e9fa3e23e33c274628f719e2c4389524fd070cf2223cd2f) (br 114 (k 5 13 0x9f8f72721ce5ec4695927e2745d9710e91ee38a6a2663cc628b71321cc4e89a8a911a388c143c97941) (br 154 (br 119 (k 5 11 0xdb1ee2845d8b122e48457458a224fc918ae8a12a21cc4e9172224fd95) (k 8 16 0x678f320e54c3a4c9b2a0a21263cca9af6328751b61b633cb19170fe6748783d8492a20fe4f90764c5645089f97b2c619687ac21dc838675212e654443d5908321c9f1732b259a723062c666c87a2e1dc22c298b74ac27c871660ee2ccf71d25d8aa0f23a40f42a9261ec54c54d2136c3b9071010221444cc909011262b93e20e2ec22cb285913e8085d8b31ee1d4839611c421c5da2246808c7b0561c46584989b1143a83d85121e69cbf8cb1cc1362dc8f9110f47487b23cb10492720e614c5b849072908839d2166484cc9391d4a104f0e719e3dc4684123e48483b3a1ec329cd36a54aba15236c4f87f126124678234498894042891119e3287508b1422cc468b11913561e4c990f1ee398678b709e27d9f15443cdc84ac8b93758c33d23266c0aba0da266588931ee16243c46849152c387399f19e4184cc4f16648c9084909f13641cad893106398aa16e13c83917166484248909071cc756543f)) (br 178 (k 7 15 0x16627cd896b0e230256c3f88718116e7b8e928480961049a02274a98c11941c48088916e2a41ccb113a628498870e6126958b31b63a84dcc384f06534e10e9f9de0ca6d4ce949574db1b231423cae873073314b125e888658e9292564b98f725e8f907) (k 8 16 0x41c1ee108151b62a40885d4843bd1107f13a2ec5485d9110122a45d2842ec548cf0fe24c43ca88a911497aba0421dcd48db1123bcda95d0590421b6c09392926a5111321ce47c4e92f17607f25e2ed21524a15343a44587110e26c0b25251128212f20ec78a21765243c9362e86d06f08a1d21642a8d910e4f83c8e93bc9d0bb1de2669787910e43ca903d2a24fc4ac499b52e641c9f8e62a4b10ea2ce4bc388790cb0f6448298732c441c214278b31362b8870ca0a8448930ca124755742cc7787f22e22c299012b60e23c8388da8ef24c870872662cd2f0210ae734d49b520e10439941149444890809493025043f93e36427c3d88721e3a4ef27427e4ac3c8e60b4b1534c5)))))
(br 172
(br 42 (k 8 16 0x1330ee15c36c3b95113e2a2224808ca1e8491213023dcad88b9070f713c832a6162878e62f61125ecb09710a30da5888d43c33c8ba0e9c84684d8892c4749762d24bc33c8b9771e639d3f266126224a69b6544598c38db1061dc598b090725e61cb69394cc9fa4242864c2e64d8ee8b89987716e43c5d8931461623045d8e617633c378ca4f83d8e72f25b44ccc12420791765e4c12341c4852cd150512922cc8b88b89f25e124288150ea808710652c21cc8909f0490a624d172c47798a1121bc3b89f18a1b43a89f86d0ea608c096f4844285886511a3050f3944cca190727e266b78838cb2de4fd2323e4544e4a8991292394b087121505) (br 32 (k 8 17 0x1150f713624c7b26a39c4d48a95a26446841c7b05310e264e711a3992f1150ca314568ae08954cbb88d04f3068b92320e0e62ec3a90759441c4498a415610bb15243c2dc6d8751cab290713341443c7b9172860e21ecd88bb12654a2a60867cae899a928a8ef1ca12645c4690709b0ee8a82e8c50ea28c8a8ae448c097b30a634149a92da5bcae9152b42b42c84d8931168a84597f414629529089f95d1520a29a8368893143a83d89b1ca3a50f0510ee22c1444582a4d4128c50ea15d150d918a1243aa0e5880ee4190f1cc6296f17659501) (br 22 (k 8 18 0x2341e8a91761122b4248990a21b44f1392a27488b86caee2eebd8e71872a621e20d1724641cc1ac23526155103f1de2b45495d484224b983f1211e41e8994046502324241c27839a023a8739531871ee43d351534cc9c8cf9a92e65f4ae96d0651455106509a0441489f9330525744cd492242896d15a2a52103f1d22ba3888902a2b422c752422a20fc2a44c8790e639c4195367c6c8ba6081dc6d2da0a42341883d2421dc368290541286c9211d4b14549788a8751de484116584588491de389521de6743bcc2873146369212924498a1b226c4fc908c1234328a90a22643050f39447c77877aee3a48a84e46522a4f8248c123e0f29095a20e0cc41c454499824849f2a505) (k 8 19 0x2b4879151ca314454628e51de2c92f11520e4d47290518a47ce908910628c498490db07e2283c8ef176454728570e62b45484914c0e64684915254d5b16d08a31472a5e0df967336a49610b710e24c232b6548498750b24bc8a95a288ae84f84f1cac294909f41c6fca99774148a81941e44d90a4f83c9510ea598ef1ca4696d0c5211050e62ec8789fa2a2b63dc9f9832861959d27a13e1e4d396b1b20e6194c098d1b22e85d9152de4fcae91f20eb297b1caa488b96f20e48448505584574b290f20a4543b8ad0e50ae2e8490a2749820ef176468a90bb0463a86d13f136234368e94d412454893314314449650521d46ca0e26a1d50f0d907327c074398c50da54a2a588248891d239c0a94d0ca2646a439c588751cc5d8994d44fcae96d16e47cb79235945ccb2832a2e1245887931501))))
(br 182
(br 22 (k 7 14 0x2863a8518da22e67c888d92643a45444f8b2484ad0ad13e4e85885d1321e45689d0ca304a49212a445c958752423bc1cc3f8f30ae22c518518871c43a94219425641c7125e3bc2489087713620c458ca5483987708221c748a3274c507113e1e41e41986d11e0842e8871211824f9521ee2dc2788f1b21c43a94212b1c43c87511e5888f9112a24ac7989f4bd05) (br 42 (k 8 17 0x30e66595052404328490fe0e41941c8f70fe2c82c8db09f1b6809510290ca26c6d8a24e8790be93a3dc5d85d0f7176ca9421ce6545095325e1e55d0710b2126458ef1660a25e45e4a09c95f43887919428c778790e22b8148792ba3a4490491163bc6582b90e4bc519421364fc2489092f19e4fc838e65882285712f0624845185108a1249f08721e3a4ef274c507118a32c27c388870ea5082e8750b313e5f4c508a4284583313e5684299b28627e2b5210771368b8930a119626c908930f228c5693e09b2425688b1261e4b315c4e42c49f274304388ca8a84586f1b62dc4f92f0a11960927796212f3dc3a90a19505) (k 7 16 0x1e63985713a2ec8f9232de25e43c3c9a513a3bd1116f2e248c8f8bb1d48384c88b0a91b4599210f2284264458b11d40f43695a1822641c44c8ba1e40f4ad15c07e364a92ba0a4568ca0522b49d4541c48a89b07a1243c87b91f27e41c978c12d2484a49522642643684923e364978a92840f42287115258a0a50417c4d9210fe22c2e86d1930e243c1ec9091626c650921363bcb1146284364148499211761ecef274c5)))
(br 71
(k 0 0 0x0)
(br 151 (k 0 0 0x0) (br 42 (br 202 (br 78 (k 6 13 0x2023dc9191720e3145c5052b61463dc8b8ad20e14cadb260e61b413cc397d2e236c5a4b097d2250511a1d56f0db21e2849f917282332614ef2fa4148511713e5d83f8a990648c7988287f1461445893e56d15) (br 36 (k 6 11 0x512464846648318a16236c418f72461d4909ca4143dc6787b1d21423a4c51ca23e8294121426c7b8870723a4428751ca314bb) (k 8 18 0x23e3dcad8b095b4cc3944d86d0de1e4568a10662cc4f83c9262356f14d0790198a23bc339171d4628e520aae87a1ce284b487b893484a18cf21e1e65bc49a2e0f621c5192b12625645d6f27e4ccb30ad04699e45ccb21e24c5193e8a8a89a92026144dc32c3d8931fcad83a23e454468ad2224042ba888392021e5851144148f917394a088a9512c2414ae836ca30f624c7f4848508716624c428f71151667497622a2cc40429b263cc484ef0ae9353cc338cb2428b89097f3dc83824ccf1763bc598db1ca4042cc2986720e126919011e636c7289e50dbb1210f72d25044f9212de50c9fa2a4cc9a8394429b62ec79a1e18a4d4c98871ce3a47b8cb41d5310710e36639cb88a118232c454678cb4cc7793f2de9085193310e41c679ee41814d372460934ac749de19e7b90741473))) (br 114 (k 5 9 0x2ec9091f2b6b196f17b2ba7b8a889f0712145888d18287905) (br 130 (k 5 10 0x41c8f8f707314632cb113624c328418cf22a36c1fc889791b61248a9511949d07f0ce14c2689d19e24c85) (k 8 15 0x10138a6bc5089097710e3dcef074aee7143dd4d2a6ae88797314621c1ce908a31422cc77b0a3642c460d5b30e1123a5850491155d36a04e28ccd8e71625042c4428a36d57d3145dc608a1ad24e4a88ad0b1274242568c1162ae82d25457322427c8508508515d5d31a10a11226c428ae1624eb8a2cc45050a724dcc695d0b719e3cc4f87619c4e49b9232ba634798588d49494848b05919e5985246879891a2e1424f82096612116222c4f91a2147309f1662e29084589f10a1c4736345d16316228c7b95d5f5150a32664547b9072022c63dc9c8a15c432c4f8b114636c5d84f8bb8f720eb88e6124454808f62985890f1463dc2345b8f34ac2342b8ca3f8388f70f61943d10f2222c42745d87b12109e48c8884ec38328490a20f71ec518b12563989585890e5d8fe1461948892320e45c5887ab081b90f1ee6f445d070888ad082328b10f49085689d11a21e50921056921142daa02525715ed35)))) (k 8 15 0x678871462743bc512de1d2174329211462844d87790f0ae4484987b10e58c998a9274c507f16226444844a4215c444998468934849d1012924f4b98db15d1dc43c438f723e44427b0e07b4844e91122e1dc7f1941ea6a11a2645349e97130a674b1282484ae85888d182879ca26e26e9995d16319e5bd2323e3dc2a4a98c788b352328570ba90a0a1421b4448991b210e2b49b8a31d24147b8749631ee8b88b8cf4848b0932422b4508499325986593a8a8b993518a2422745088716213a5cc5898a5241bc4389316e2c5052a507))))))))))
(br 147 (br 77 (br 115 (k 7 14 0xa48e527e1233266d8e91462989d0790f627c6d8e927e28c4fca5a7ac38a589f1353764f4589b62b47f13f135322524798e527ea794127aa28a493f13a2865743f95914f4d5214045142c44f94f58c9e94b09f2fea192f0630e648c4e8532864bc274459622b4db0810c22c49a8979632ecb31d28b8518db1912ca21ca59424fc675212821462a43c89d27e19b524a393f61c4d4c089d27e5048ba8aa78d594b13a4fc3f9634dd15) (k 8 16 0xfa154810de1d44688b8e52424548386710427ce910e28c58c45d0f20e3bc72877aca428588e924218a48c8a8b145c0b47492120e478829de508728ef36421c5884289f43c918d90993cc0fe19c4389f43c97842a2e779660fe1622cc608b293b41c4593e45c4d4a290524245c978891662c4ef07f1322c47288b29cdb0a316611e16628c90a923b8909491465148790a45c304a114526a27c728c38872c628c7296521414c3185526a61cb18c128a19c19c908c127ca12ecb7)) (br 93 (k 8 15 0xa92824843f8458b1a923645145993e2b62c4908a4a5e4ea2e15b274658b113e29239d212ca8091f21e2424bca29831ca25e5948f94e48c414a3162162404909830c648c9f0e70aa51c518b113e3948f90f53c8916520a28243cb286510a4156d0652b64bc4796d14e4048791f20aac89194f11a39c9c95f25e4148791f292a2a7a2be0f47b8e50b12824787f1632921ccce9431664f867c9b9410aa59ca495d3150120a5943650f58447c978b2a924d507) (k 8 15 0x23e2c44f4a59652921949791f28a5388511f0b14ec3f850a0a4bc5dc4f8c0941514628a945cef0b309d1522cc3894120e1842a43e8e513aa490a21e2a4a08c50a929c5986294521e4f94215207a539470531665154121e9d9b618a0e63dc9a885204778ad1631ee0ae3991536458c9f8cb88556c8094628a2b4ada3e394504599492b6274549171ca6d9ce16622450458a7e2b63dca3a9e23c4f8a78ca95918a215214042c44fa0a2423145893b13e8387b8a71010a64f91f0fe2da908ad8a30e6628739172b641c4f9624e8538b316256c629151461fc8291f20e6c8e532c2244592314220c48c418a317b1468f88b10a5488a90510a4bc47c32946598b09ca45c2a44e8508fe51461c509172c448472a827988388d2823cc3cc47a2e5243b853905394418b332cb7))) (k 8 17 0x12f2ee4549284329e11a24c5888f274539111b23bc58c4f8d941c36ca399f13e29c5b84f13709e26e6c9472a620c4e8b733c2cc889de20242c598730ce0ce6c89d1453cc444599de1ce21c4287d03b98a2143e87e15252c589b24444e88f14e67a7e14e2c416251c7710a548d91b32ca59ca29de4053322c2c4b18431264bc4f9530672a610c4ea0e3943bc4f96b20e19d4710e1b63044f8ef0861dc4396629c29c428468b127419c4584f1666084e8851165b422c9c91510aac9913cc9796e2966cc9e87710a514644208c505b40438937162c388a8a728e5853f0db1625fca38a722c06e116439662e254859a7e6c80de5488736c888b71624fc9d33d0f0a71371521bc8090703c8ca2c4569251211150f41754524a26e4056f1ca3792f29ce70b128a58c378ca96d0e619c80880a8a9f92f21e4ccb31151624dcb694114e4cca39211ce4ac8392f2dca3)))
theorem closedC2 : ClosedState 238 rootC2 :=
  (br 122 closedC2_1 (br 132 closedC2_2 (br 117 closedC2_3 (br 107 closedC2_4 (br 97 closedC2_5 closedC2_6)))))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 hF
  have hn : ¬ Goal 238 c := by
    rintro ⟨b, a, d, hd, hlt, h⟩
    have had : a < 238 ∧ d < 238 := by cases b <;> simp at hlt <;> omega
    exact hav b ⟨a, had.1⟩ ⟨d, had.2⟩ hd hlt fun t ht => h ⟨t, by cases b <;> simp at ht <;> omega⟩ ht
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = true := hFq (100, true) (by simp)
    have h99 : c 99 = false := hFq (99, false) (by simp)
    have h92 : c 92 = false := hFq (92, false) (by simp)
    have h134 : c 134 = false := hFq (134, false) (by simp)
    have h141 : c 141 = true := hFq (141, true) (by simp)
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h100) h141)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h99) h92) h134)
    exact closedC1 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = true := hFq (100, true) (by simp)
    have h99 : c 99 = false := hFq (99, false) (by simp)
    have h92 : c 92 = false := hFq (92, false) (by simp)
    have h134 : c 134 = false := hFq (134, false) (by simp)
    have h141 : c 141 = false := hFq (141, false) (by simp)
    have h148 : c 148 = true := hFq (148, true) (by simp)
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h100) h148)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h99) h92) h134) h141)
    exact closedC2 c hn f1 f2

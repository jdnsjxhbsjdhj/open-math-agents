import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4.R1.H3`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 154), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 148))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2) :=
(br 109
(br 116
(k 8 15 0x5087d10e3c4b709110b54c9996a29649cb193f27640c578959250fa25c5192715e2d4a110714228c78a8a2623c480aa6618a90a3a6244ca89712b22561cc819472a434c9f91314727e4d84d95a1f47511226215e27e184a92b28a9230ad0fa2a4aca2e8089190324e27c809171072840c4208611525343b9362823c4939311424947295e5398e15e4c49d89308d2a64dd1511329e26d170b751c4ec8a8978f129e4dc9295e4f82cc650e623c9192242c8382dc4ecc72665485b92d0ea4b8bc9512862763bd591372ae26d311228a88089145c8390b2b4cf)
(br 104
(br 97 (k 8 17 0xe641c2dc4b94720e49d0d14334a4c4ad8b73c445c959270873c4478b729228c7f0ab8a48a493155d0f12e21a56ca29412928b8a094949caf2745248688f15a41c988ef226498879592462dc9784e93f25e49c9d8f519a24cac9e245d3d03d2a65d4be8f121a2925149c84312e16e25c3a8ad1a52b06b1461fc4a8734b424c3590f22a5649c83b8410d2be84987d13a53d4516527643d0d12a0ac93928a5790f12e7889da1a5b84989729613a8796612622a084b993a56a2e2ca4ac5b94912e51c4e52d15915928a1fc9707116665c4e89728e8792355ca5a5e8089792721a27c5189d20e43d0b) (br 91 (k 8 17 0x3a8830754ec9792d24653c9890108b88d10ead9071364c44cc9790721e3f8578cd12e23489514334a389b4dc678f52161664cca987a949272698119171a62a69c9272bc4bc7b8cf11554c3a88a9274dc4048a91319e23c9b8fa15e438f20ea12e49d3707519e4b4a9a261e858c8b95e55ca98f726249c7a90b19e548a3194282554a394b25e55c699ea2849688599e0d60d69190f0a326c9690b40427c879272d24f49885790e1464da2a788ac9532722264c50f24e2627b83b8890d25042e8750fa9988983a87922a22c2d95e4b88a8790ca5189c90f2625043488908f11220c348753dc859733350d) (br 102 (k 7 15 0x17f26248c778772664fc1f43a95943c8981e8670fe0ce3e913126a28879592824c49191322e56d371171172725649892f43caa91e0f64ac54d0f2a249c02e23c9887b2a6398b2a8624cf72668689b86928a2548a824d532161a47506912a25e48c8b8691d44991e568f1) (br 131 (k 0 0 0x0) (br 89 (k 8 18 0x25e27c7b90113920227c3b86f25e3dd451171eec08434a7a5e604ad9175cc5143b88f0f26540a95a21a10ca895b2469889689c89f302569312768984b4b988f0f72bc9d88d0c63292213e44c9c9313d424e21a8b9ee44c594a99172268a9011272ae4044b95922e5cc4c443c8b9ee4548095e34c4d9131dc6f4ac88d13e54d3b1170f242ca11173d4751670488ca1f8ad0172e60fc8ba761e24e41f4a08651e286a9e15a15aa7845caf4ec9b0af27e504a984fa764bc9190b4c469cc992f27262ca99371150ea19498ac64344bc9893b25a8783b97d34e5dd3344c52c78878a1644c989ea6781d5012b65449b93d137454bd89793d15244c9888ba2a9f93306513d45c8a92e22e2b495915085a56988f53dc93) (k 8 16 0x43cc09392664b4918a793f44c15aa09573661ecad8974dc44cc49312461372c60f23384a8a8f501f87f27c3c88925456a8a25e2d2244c08a92c6a093112f2821e41cc1e8490f25689145c604b48912824c51512d22e4bc4ec97a264c50f0ad2c64ec9889893f15225d1325e45c2b24c5132ae4bd0f4dc4c4a28ad13b58c504b1a2625e244b195925a87aa63289b94528258cb89232721c49989781309797d4cc9726212e9ba262ea2765549b9131f448897a628788780a8710ea9ca2e4e8a793f1432c65149da0224656c499222ca5153908085312648c8b9732cec49692e28a89b9452ce45caa95327a4bd0f3c424653c89aa2504b48b48891932ae225512f250480a8a4e42a24e4310f216525a56cf10ea0f4655644dc7b9574c50d))))))
(br 131 (k 0 0 0x0) (br 128 (br 103 (k 8 19 0x4d91711513e0bc2d96327640cab8d0a1e45c6529e3022443e93d1136241f49726209e3994f4dc48cc095725a514a793119d2e228a4c5a130e8a898a1e788a297324644c8783e91728a2764d8913c47b96623c1343e8b30b65b88b94519325a5ac1588f06f10e25c8188f16d131132625141352d26cc71312b22cc5448794f0794b4514968952a48712627634c31c771264d8ac92d00109e4b47322e3024548192d21e45c2287b0b74c4c712f0da27e53c40d2f664ac93904112a1e455c9d8a9206328c745c2dcc393943c5dc1e81ca8225515514af1452ee504a78b3244ad) (br 89 (k 5 12 0x23c85885a2e2dc7b81dcadac625cbf85f1452169797b29608f15a54c438a124c85a1e618a9) (br 97 (k 8 16 0x22a40c3989712b2460fea793b143434a2a2e21a40ca89454bc6388a94710313e1345798e15e978d728c12c2392b22a5b8859571a631cc287f27a1e21e2969151344ecb193105e4548788a9234f443dc118e5791e2464bc4f88b90d2461058527a2164549193128e4ec8692d4aca710611e5d4958cb88f29e51c48926184394049392a24e97d07311e6044895954c29cad94b11e57ca783a90b30229c89a5a2bcac95731c918b2873042564af88f20643ca78578b70e634ca588f21e5d4a2afa14540c8790b31d1712d12654c8b8a716e2ae4c444c87893514af4bcad09f29e272be8d717528e4bc9590b2964b49c9e215e868abb2a18e2a648c538f225e55c6395e9888b8a726221aa88972a615e1cc2bc5b12e1c5991f445ca78d725e43c8687305b0b21b43c88f0ea29caf097a1a48ca3254a1) (k 8 19 0x1330c23c4859171392ae4f50f0f122e4c4c09161e2518a495706521696897832a260fd3308f22e21e4cc3f8f122caf1465485194225653cac93b26e25c58c9d95b0f245c9587f2b20f478a2a4c49693307928a0f40f4aca728784ec56a2e4b45080f4a095e42c3ea6e899a62461dc878819232a4518b714221e2a44fc8b87921e22a22e454891444f95a434b988b87b9230f745cad53c1574553727e22a57c9b93f13e87a625789888708645ca795b0e628265498887302514a113926e60487a5a56421e9687d22a5b8308aa89f1fc5cc5698912a19487a5a548509391524c44e91708b8450ee1bc458ea2755b13f0a60fc988fe07e48c9f2bd1310f1312747b81843289d45c9889892d2162755513e5489c94728a52c9f8a125a539ae63891)))) (br 138 (k 6 12 0x434a89691c40f44a93d0fe989452bc5b89d89f26c4ec878c39514ac4482d87f25629ca92e251cc707727659442c3f89326c3bcb315e0fa2ae9882c9314ec28e55d311de45c93274c312b13130cd3) (k 8 21 0x9c9312b619e4fc9b863ae29e9330a125631c5b8b292f2764e4818ac93725e514b289d9033344da464b4cf06696e2cd334342cca78d724e20c30cb70690c32dc59ad22a4998cd0912b213a5ec2d8f334664ca9aae40c2756528a5449b898883153266254419ae224b50832665b8498b98b528e98a4a4eccf43c43c3995326648c4e8b31a631c678878b316e30255c98a4e5089395919e9689794719e2cc698c33d42cc4792685834cef10d0b2328aa9893d4958618cd0be34cb715225657c6186531c27655c75272114494228c729c5b89d96a53c644638b711a194598598832d55928a1ae2dc418b33d42d40fc5a94b16e6b88309d3123d4a08b32455b14129e31c818b512635c4e8a90fa2447aa8e678618458d33025094512616e33c5992b3d453ca285b99a0b34fcb194b1167a8a95c459c598d319e2dc2dccd18e2a5410b716a20c388b315243c334b1b422455942d17))))))
(br 121
(br 108
(br 89 (k 8 16 0x2b625c43c8ba5e27c5388b9132162ca4ac4e9892720ee3d49f11f25e5392e2022b24bc898e257a8a11721629c4b90e52c9e88582f1364f453a1e7887a92f0972ae47d0f54c25e1ec3b86729c8791f46c26c408a710e19c6189e97123e244548953c47a87a9311523c49d09193625a48c8f9393d48b098a2a1312ae8f94f0872ce878a7246404f10771521c4a886f0ae13c3c93a578a992f29630c4c4a592f5144dca894144d1b33c5185648b9632be54c8f9221ec3c4939861e22a45690e11e2b43a8c188f11c275390f126e5542f88723e2747aa1e4b89b0f509d17110e4bd0b43c13c4392e28c4d93e22654c9b8871023c452c4d91648c52d1b33cd1) (br 86 (k 7 14 0x9788d0ca454a090112f28a21d5914122a624388989811a61c48faa643c8d92a13a3d4a290127c44c939532b243ca18a111e1411412ca614a89368d90b22e6b89b90f1262628d83f91e05a184369370771261eca090f46c478912a4a88d594326e7799e668d1) (br 155 (k 0 0 0x0) (br 97 (k 8 18 0x2c627c9584086512e49c0ecb296928235ca4a563d51709129625d155141b4418650f207635c929222844f44f563256515412a24c51b1452b258c4089d10e4945088b90111a4549f3c4564468910e20e2494539e22843c450a360ca68c9d8112e64aca787127e22a44d310a110f55cb394154c49c45cc292d0e239898af68d92a2a643c7893e2745444892728228a539ca578229271024bc7a8e512f0861fc5391516746c7295e274788d112e22a2047a9871a22747893e2b26042f94b29e4e48089f35ca3) (k 8 15 0xa30ae4cca09530d222c2883895223623c508f11268b8398930732a48b95144c57c8b85710e28449d4923e1c4a889311f09621d3108712e46c9291321e13146c4790f08a3d88a8952b260c3f92522643c47936a99de08d2266b86712e29c438a09153122261ccab8d723ea990f080a3e4b4918cd2824bc54cac92f43cf11412a630a4b44d867282b18c094151426caa93f116624a0838aa66b86b91f29d1b2543c49193f0ce4049790f03b0a64388912e35c4e93e678e5)))))
(br 104 (k 8 22 0xab8f12a21e48993b21e29654ce522e24c43c969512961944985092d3c4868b928c434a91412924b4958934cc4b855c3290e2e48984492b23626e3c47f28c46c2b8790fe3d4459131464cc859268f8518938930d2899331368088b90f12f14623c8793310e5c90b13e07f1127884b26e4ec4a8b92564cc7a94b25a2724b50f08112e2e5172365b90134c1ca4084d2a646cbe8778b912e46c478ad22e4f49d15725a2842745cb164348fa1613a09c6989722e1a645c4b88b9e254c8696e809861462723c42982721687887a2e2e24e455d2f1272ae8094b0f54f4ad92e27a47c3d46191b12e3c91e21e24e1dc9f07723c4dc8d9ca3a88716e1ea4f45b90b11e4996621a4cc4fca59333d4918a584fc8da2621c86926a888d9a523e1260cc27825115310930e24c44c4c30ea569411132964dc9891b1165989192f23624c4bc8d8970622284896626c3a9e22dc4c44d8870872dc4e952254cf) (br 128 (k 8 16 0x9d1e20fe5148f93b13a4f56322615e4548b92e27c5194b11f14655c4093b08704e14c9594b12e2cc8b82cc9d276244ad514508ac89e96614e2850b272142565173c52709b28a434578a30a10af58d1322e24e1a4b188112a45c508772ae619ae1ae55c26cb316e30c0f4368910926044b8b312f097262254978e65489193b22622a254a4a6225c5a8c343425c9892f0972d4619e2578c09151862cc45a9667828c538ab88aa8a2c64542d8b72bc9c87d1e24a88b47c9b8678b516e858d7115296274788a10af12a4f4ac96e4dc4dcb545cd3) (br 92 (k 8 18 0x35c9316621e22c2bc9b29e47c43cf533c2d4459672b24bc998af13323e4ac8692f3344ac5b8cf15e394d311335c23e2bc4999e2cc4ecc312535c7114e21a2cc458d310d35ca98c3185510cd18635c678298cd4545386b861ae22cc651ea4888b8b316e35c5394229651c858b31de47c434778a728c508498a335c5789794f15a30e35c5988b25e5799e25e46c8f8a59471169590b34c35c2bc1f45ba2a1b50d09b0ba65c9d8a115e4ac8f9de66a6216e19e8a8618d235c5088692b13643c518af1ae12324a1b4cd33c8b18515e23e9793329612e49c5092f30c5b8a31ae4f88d8c32ccf1) (k 8 20 0x15928a1a419d0f11628c9993907f2829388f89346c918919332168684992712e22c58cb495912e8fa2e2844f46793a1ae22a2ca59d0d2366788b09b29e4fc9d9250e622c5049195b21a4a84587f1262251f25645ccd2bc1a44991b15e2043184991624646c8f8af33c4889f1ae5a8968cf14e2d43b85392f284578578a30b60b6454678af2d43b8358a72849f05387d12e4bc669421fc9683893a2bd1730c254b291b14f2ce4e8b716a10d2dc9989522e2d4d7146548254a79672ca2d48d89d2bc43c988af12a4d81f42693a29c9690b0ee12e5098628cb3)))))
(br 103
(br 133
(br 108 (k 8 16 0x7522a2b6554b8b6a604a683c4b9a1e404918399371524b492a764d8c087328a45434cbba6626c114ad8950ce2d653c86ae27ba2615a5649888b155136244a48c0a1e4c55314529e554ad895262789ea22a48c22c968f724a9d83c8731ee2621444b84b0de1dc3f9a61411a60da1e5012aaa5880b0219c8a966274282404730be34448c398f712d404b393654a26638d702881510e47cc712e45c10e27e878970ce639522047890d116668aa93f098a7e2748f96729655c97a1e514c3) (k 8 18 0x186186788cd0cd2e44dd451d21e21e24d8f71d22dc66a2e26e3a48b8a91a22962a50144c928879512b24cc8b8b390f26258c5b866a2e788a291313f2624cd552c63dce91ae1a62d426c87a6e43498a0226e9286392522e40431ca28e930c54c9295526e1222d43990f25e20c998c721a7899a35d5713113634c638c30b31224bc8b8b7186688e924aa48ee26e674b895b1d24bca28ad84f9d212e27d2f2e45cc599632b221c4886399310e2444b93f2d4548b91d23451309116a28ac08971721727489d1a2618458b510643c638b915a18629c8b89112e22ce915266a3e16e05489727e10599514ad1221225e49f96a4bc4fc87a76296104488b521a6188691318652cd70ad13e2a45449d1222a25653b03f2925c8c334403f0d64f98509a244b93c52d08b8cd30c488b310f2d25644594b166334b92922963c45245252f0ba1ac899592e45b9a22b4f5))
(br 139
(br 128
(br 62 (k 6 15 0x10f282194124b2a1a13e0f21247311326c8a8f70f66384a9e22444bc4a8794dc514c091526e3c44887b87928a639660492bc6396e1d23dc1bc918ab83f4ec879362061dc7b96613643cc716e548d3) (br 72 (k 6 12 0x2786b27658c8a8e90a730c598bb963276174a796a0fe554b194b29e4ecad8d725e455370f11a227c13c359592bc7b80a80a98659c54a2a2cd45) (br 162 (k 8 18 0xee4fc688b589f1526389325e15a1044b9030891a224c24d4144c40c6d49329a9784b8771167b83d88911a2cc368ad2720724f94111315729a498b34bc10c1b4931162ccf711461c128569ee50421a2a1121945688b1264bc5984e4a09b26146898111a0ae29c3f92f126568824a95e0d64dc1794d36a234368ad0af29222cb316e15a6393623e61c6382f11e0b40c85316653c0b4388b334453ca191312f3324e4ac95e1fc6395a6183584992f36424cb729630cd7) (k 8 16 0x3dc8a8f111f0863440998e2b49b8b188d2ca1d2064f126e9d82b8972c647c8189f16a1664fc8fa6e4344345cc60ca796b16663a7240caf44c44ca594f29a1948a874b321e44b8598b50d162ccc9e22ce58c338971e25d48aa1a2b65246991329e1e44b95505b03a25c7493d226cc82545996316a9c97512e4550d104c307912a4dc2554d0ca4549b09d9e24dca59031b22dcd70af2c615ec990f1e24dc4d8b706c9372bc8a8f11361684585d2ee26c4a87b0670fe2bc3d81d8835f4cc98621e52c52cd716344d3710581))))
(br 116 (k 7 13 0xfa5f48f91b1b22e419c3a8831862cc5c91b1c44893704d0ea53c3e8338a71b22bccd1721863645c8af09f1662dc578d91529dad217222a52cc884d0ea27ca6ae21850a6ad9831851861dd15136595632aaac9e222652caa9370fa0c3236364638ea2bc46cad33541) (br 92 (k 7 14 0x3343086684a2d44e84e92f2f26449106b18e6042e8730498590be55c9d4e48a9593444087a8aa92d26e5a46b9394bc3bc498f518e668a59670b54e4ac92f12f0fe1b4d713435c4b88325e18620c6b92f5a49c88797129659c8f93925ed08c21ea21e35ccd2ce27c9786689f25e9c91223e4e4b493a454f1) (br 120 (k 8 17 0x5147a86b8a189b20e1ae9b94f51413e2344e877206174ab95e2dcf54bc29c5480c89b0ea3d461a1e554b19391915c47901cc772ce6b90f0454e45c4818c70c71121dc57a1e28a9c8d729c3d4c893b26e24a114d32465b8ab9071812c64494f2d4cd077077224ac8950953443c89d0893420a44e94e2b25a8b70931524bc41c3587b25e279870892ca5a89d1862dcd70a71ae2d45b9062963345a9a11b25047a8a916616a645592455b03592a25c9784988b2ce5a44a8578952cc5b9ea0b728a15c638b51264bd3912266a3e2aa274b385918e2244e46190729e5c44896a28224c2f8830832366b96e2a54704f94f2b2164af12230d15) (br 90 (k 0 0 0x0) (br 108 (k 8 13 0x1390ca13e1dc512e221e1d48d88d8ee1ea1944487f1ec499a21ae5147a91f10d0ea514d126e21a5141dc0c8c71a2b889d4e47113723635c9114113a104494878d727a8d93921a2823344498e2722546b90d18e43caf29c344488c72a451443559272254a08a29391711c44e491095504af1410d14e4504bb8730ea4dc9c9228984884889527c5c4a58f70e65fca489f0f24e90f3d4b30a912a35c5653913d2f25981889527a194289452f2638638933345144a8a0861226245393522ce4bc4a8f518e23d595c453c3c93b0a912e31c9bab22549e90f1392ea614614638950eaac89126e4f513344ad) (k 7 16 0x1ee43453caa9656a4454468c312a2244549d604434c494f25e25447c578ad0c72551316511a2b44a8c726c61a8a5644889b84895953c9e9550971391ee56c488ad07d2f23dcad93a4f44fcada1a4dcaf0af31d13169272564aa91b11558c46c4a8c72b2568b330d4105996309316658c731732745147b89531c9b91b2bc5144889d09d27a4bcbe96646cc352425c488be94b2cc5b8aa89109215e598b7504f5)))))))
(br 145
(br 128 (k 8 15 0x2544485b87926c978931152724dc2d49687f4fc8683996515250c7b83b8b316eb18b38b74349c95e14f22a47d530ad09b1661e45a8b754c0b4598f71372bd4111f27d590b71520b62a44096620c7d31d13059aca6fc4343e8912ca4f56313e2ce29c6c8b315229e1f44d8e91522d4f11229f8a88b52267b9034ec2b21e49e92f25a5a8b196723e55caf07d19922a54cb383e91e2ceabab244c26c2d42bd5715a455590faa798e618a791f10d31c4598115316a4bc618ba8d915e3c49e94f2aec0aa21b229c9795311e2445d420cc3a9e5fd630c736a54c568aa8a71662b491152aba063dd31) (br 156 (k 7 17 0x20622c33497aae2745644390325e58c8988f97945453aa225e16a2bc59a263349109d25e3d44886395930c21cb91532b24ecbe89113a3bc7a8b923e2fa2e53f0b94bd130b72fe54ca18ef1132c654d6726655c28227c54a867ba2a688339531ea2444e8a08b319a274489de30c564b2a7e47ca292f09128a56466a2a25e56cbe95318e819b228a3343344a80a44a95955d3b28a6388b0f519a4ec1f89b4cc2bcb187910e56c6192540cf1) (br 120 (k 7 14 0x29e3648f97b25a27a9f8f51590ba1e48f96524a4f50326626656c6693d13d41c4f499a2a488979331b24fcc494113a45459c9b8595414345385393f24a818a0a664fafe46c9885c88b13a2d42bc4a8f51724f829cdf9a72a65053d2442d4ac899a7e2622547794f2ce4cc9f4341224f4a79452bc5b8832662a25c8c34544f4a98c346d63) (k 8 17 0x5545697f28a2bc7b937097922204548ad5c44dca28c097110631d132aa18e8191b15b19a26c7a97327a4dc64c92afe22640d5510444c4991b11626c2b4af13e44a822ae46c7788b1ee2a4578818af11a30d6315314e30c830a095255c339591035fcd497125e5688d95725e5ec9b91355431cbf94f28a434548af1ee4fa6208a0fc5797121a29c6191b1225545044c51b0b320c5389f12230d8106714e2aa26c778c709344c8f95a244cd0752ae2621d4979552445686199a81aa209f0b219caf16331c2b50713d46c2b2056b1aa2364aa9570a0a8a30cbc857907564ad122c989e8f726227a8d90713e08d364912a421a5c45b8f713a31d1318623604ab18ab88b2364e8c75451534455ca89632e61ac56857b02155122a899a2262448a9552624bcac9a25c85c9411713648d88b12218623c4a8b923e2dc4984c4ad1728d89111f41ccd14126227c4895212258c5989f1722a46c97f454e9))))
(br 141 (k 7 17 0x1d44a9411862bc598a912251c19c478af1861524896936451c6c9a243c5447b91f20644ca08a09911515c4ad13721aa386194b15287a8a14e2dc5a8818398e92fe3dc5789714e3a8cd1722d4910a58cd124818b91261722441ac3d95221c898731a640c972b43345686721a2bc1acaa9522e655cd28af22625c619a22e50f4c40a2578a70f652c618b935c30ca89832662a640c538b716a1a2488a90c329a5450f15315230cd74c4f1) (br 143 (k 7 15 0x668be8d928a2544fa7212627c7a8b716627215e4995916e2ccd11520e625c6997d36474a660a7126578cd1a6839570b50b52aa564be9226a4a88a88ad2aa9884b86b12234c4c42d84906262cac90624c2a4a28b912628a3d46b262578b53c41ea5645697f27244d4518662ca98cd1e26ca061665ec439510c325c539472a62d42d4f10b32b216a25ca28b30ce9894f2724dc548f1097152194bd898a6e3c4af55d01) (br 146 (k 6 14 0x226434a913e3bc5989fa0652c25c898cd206a894114b2065c9070b920e21a5acbe8c4ab65a46c8af136545312062ae4c4a09ea788e9) (br 137 (k 8 20 0xd1152404404af25a0ea2ccd90d93d426c5982bc9b1862ccd91472ca54498972cc82749c90d2fe364434931364046b95e1cc548cd166a086194730e25c4195317274854c4c4a296524ca916530e2dc9c8969654349b95e2f24fc9c89d2a64dc4893d2625442b4a89690fa2449f9432a65649ca5a688cd1512a64e4488bd9532722449896630c669b21b24dc4087319a7a8b98f52625ca1e0731ae51c4ba8a43420c5983b8931664e8810d9434d10af1ea2cc1ea545392b26897228e1660e8b92aa74a6612e2e4669311ea2722549886118620477897364d313f2622a43e8c30910f25d46192d54ca897d28a065514af09d266514668c312e6c8b89731913d45a9312e503) (k 8 18 0x1392aa1a2ac8a494f2ce254344788789992823289527d450932a64cc5b9ae1a251c6b939206618b51721b2544c39071a216a868a896527a29c5a9e216a2e64cc9521a364bc949334548b90cd0d62dc408b518619a3650d15a266364b895226630c2b4d90c34049baee2e4d708714b1662a4d11ae0f627c3b89b1a215e344c30952d42544196e788a38a38ca0cd28eb98ee1862cc9b1473450d05a89d2f62a42a4d19362bcb32d650c69a6e10224ca889b15e2cc68972988a89390790d62b45b93909e26c5c94b344548434af1ae2a5011032865cc499012ca334549e209316e548f70812e45982e4c31062dc3b8a92966882dc98952788ca1a23c42cc309523346992aa289888915a1c49b95910254c4c43b86b2665649c95314527254cb31024dc2bcb73444c44f99119a0a61cc9b90328614e1ec55cbd94d4c4b8a7a24caf0831265b9333c434c5645d19a2924e43897951cb93d50f))))))))
(br 97
(br 133
(br 134 (k 7 15 0x8b92705b8a31aca8ab22625c4a896329631c4bca319a508a58a324c284979453325652d1492ea4b44b49d14210e5949d959226284274a892d14229d4b0ba4b84e92d2961fc4f8b52c6518a584ea4e16a2751731d010c713653c9592f27e0d225c638a125e24cf125a5c88b8c70ea2dc28c4e8654b44983a9426884f94b13a4fc6384f94635cd9) (br 120 (k 8 19 0x2dc518d31ea24e5549892b1461727a8a143c564554969674fd071b225e4ac698812025fc4790f12227c2042c9012744048395b0a73343f84793a5b8d91152d252c9396314b2d213e56d5919a41ca189d95b20e50d154fc4e96a2aa4b48a8d693a5ca2e1270ba28c750b519a9d89192b1dc968b90cd25a3f8d931c41c9392d1421dc498d90fe31c45c9792725a244478931a614649d0718e5c88a9070f50d643c4d8933341fc9698e0fe1e48a865126404469465b9a21152564f4c989e99724e4789f14e1ea3649d43c4ac10e49cd92962447913a8b88089d2dc4042e95b27a29c9598e0b50f29394f3a4b3) (k 8 18 0xe529e21c958810e530a4aca709f14e518b309f2d653c93913146cc84991723e53c9d8ac98129644cd316e24e44c9d2b416e5192b284334a592714627c488970d325e50ca589f16e728b33a440447c9392b1ca2744a93e2c6518d31ae6c8c095130e43cab96314656425c77127292604a11134b44f4988a322614228c43c91b263989e95722e43c9592ec594b18129649c56c518bda924e8a10c2a285989b19a1dc4f84f94727e44c8b9152924b47f146274d117725656cb395727e23e48c8b93f25643d9913b256a294b1271420bc3a8d11ca136344a28e52629f86893e519b263866caca3e4ec508a194929628c5098e0860fc5096616a4988a84fc7f29629c4b93e11f06134c2d83f0d24fc9729649ce5166748838c712645497913344b9)))
(br 139
(br 158 (k 6 12 0x2ae2aea08ab94156444c605492b24fcd1069282282ac9d21ae23c8a9570d3102aca0214e3345797114227c3487110314249ce905792721e455591ae80b321ea5c455c6ba8234c524d10811424546c8913a51b) (br 108 (br 89 (k 7 13 0x25e254a793f0793c4344ad83882495e25d0d0873c44991f09c8970f2328af12aa2ab24ac53c878a723e0c72c62bd0112a8685392b22629ebe99923625d8113a208af9592c62b2c48ab94b20646c52c7494f58d5b1592764fc4ea3e0f11e4748788e921e1b4152368a82bd1321e27c4e91b0f23a4752445644fc8796725e4f8a4ac64ac8988789f0c22857923e56cf5) (br 83 (k 7 16 0x4942090129247c869671490824084086731c59cbe9491024a8a58692e2504c08c71e2b98a489129659c4093f2b6142494749013c419d0d13f28a24457a3627c46cb189f14727e49caca4a25e56420ab6cb8509015cc7710d28a1e48d88d8d72e64a89c97324a504868911e2668a291b1e263ca689119a47d2f4ac5144784e981282105492b21ae4bc4192b13e704929e247cf5) (k 8 16 0xcd0ce43c564788be2261e24e50d4ec1fc4393e0ea4346b2362b225e728912723c43887519a17458d0d2363b8808cd04d346514358712723340e4911dc43c2994109d0ea8098e1221e44e43b9594bc87825c879394bc6682740ba5e1ac3b8cd0cc7522a688f510112f22653d4518e3a4e523c2347492523e27c5044691f0da7a8359411d48095b28458c8994923e56c56c8a88fa724ac66aae21e4043491e1810fe23d0121e27d7d0772f650c15c21a72014a789794f1ea4f92b5144e4564a29632563369391540450a1a46c95))) (br 143 (k 8 19 0x5547f2266044e98e564274b39db18e3acb19590fea28ed915166274bea921a64ac4543989734444c9d12b31c25e5e4899812fa5dcba97113e56ca4a8a10840c598762465148a913272664c776c58cab9811630f62dc8a957352638815cc34c3f97f2be53c8a97520627cc08569152c644d9914e0afa7231cad206a2ab28085a9251264fc714e09b52ce4949d16725e644bc9220c2509591c12ce5cc3587f22631c9f8732b2689152e458cb887d2925641a440481ab2cc97d0910c22848a972334e9) (br 128 (br 134 (k 7 14 0xac8432b653c3f98f14544c4396511329625d3b1260fa18e8a94516318e514d8861254a11992c64e43f82543f9151665783224c58c2190f1262bc912d459cb894b2ea554488ba963087524a58b898915e44d3b126d488a9755149d) (k 8 16 0x538ba93e44c3321049c975166b98d70871a22bca792f226de9221731a2358af14f44d811432f22ea4a913113286979491812f2524ab89c97921e5d4a5ac656c2110312e43c4f84b9ca2266985089525e3945b8ad12e10bb612625cc08e52721a43949107f1ca2bc9c96e2cc15ea19792b656ab229e284d751429eab8c08611948a83083086d1a57d1810c2a2849d731aea589c9432965146b89394556c6049c8b513652d5544c29c3c87d3a426c568b70da1f42b5451020b6248578572b63445687f1022262bc49c3c95a1f5991d453ab26385c5452aa60450cad869926329151270f258c751573165d4a68ad8325144383589712643c9c9454bcb716652c5d4348912720d621ccc8aaa72de86894b332c093a2721f48a9422b629c3e8af3a46649c8ab8932ea194a194f15e06b16657893065592d4f1)) (k 8 15 0xa09031ea204cc96907720e4ac1890d3349c89c89d16452c4387927234c3a8c72842841fc488f50f520634c4890e78972254a48a48b491b1022e4488a11653c5630a11e29393b3a4604ab8af33a5d4a183a8b725616e4ed0d14221a4eca2a969c8a2a9214258cce90d28253ca293b37a244ac9e213a04a7889d9032ca5e4a490e4fc24c9cab25c8335490810fe0425a51b5c424c3599d15e704c287f0930fa29ca10b95a4a18bf96317224c83943564f13a515)))))
(br 131 (k 4 6 0x31c31cd10b519a7487889d4f48d927) (br 119 (k 6 14 0x15a534a989693f272564b90912fa24c3f999302334988e944c0c45a9532b249c9f8c72e24e431c938cd3451507f126344a093114e27489a7a1273025085ccad94e614498e92b2819393c42850d) (br 143 (k 8 18 0x3321a498a02334515391ca2062cc748a319a274688e5654af830843a024e4508d113a14225a1f5011ca274a307913a59b122a6564819512624f4669135542746c847a264c53b11527221c23cb393a28cb912f1725142e48a9591d65149f8735dcb38819390d24b472868a2a14c5188991527a4e8239032724f49587290113a298fe0a63448a82d10e6c98e36661c3f8ee4f89c9572b222a2a212873142274969b24c4818518eb89f2be316108b19462c63ad6709caae23c5184fb16ac89ca2663a025789c9591ea2b44c4bf9710822e43b8a3122748ab89d0fe31cd90c71b223cda9992fa274508b92728a8978749bd3661fc4f95f159554c7404a717d2ea3a4ac95322a4c45c89c95909d454668d11151a254ca28cd2bc98aae44cb7) (k 8 16 0xfe22660444d310fe3c4a09392365789c94e2823a4a29392624f8ba8753366043e8651891d2be89d8e928229cf114f2742cc6c8cb8a7afa63a2616a28c5b8bc9632bead99716313a4b5551630fa6ac4789f14e9da1a8081d44f9bb58cbd95b22657c63ca795b2be70cf12369e89e85999918e2e48694556455d414542bcb18ad1a22a254c3fa721cc7889d13d1b253c3f8a9a7229ca1a2a28232e2cc748a127229d791594543c481a7a938934fc21a5544d9b256c8d93d13f22629ca89570931ea8d92b0a71b244d3d139146272544bb9bf12629cf118728250caa94d434b39132ae8095e27a46c66945272544ab8eb2dd2f))))))
(br 133 (k 8 18 0x15727647c2b9173344ec52ce51020c2204419422cc43c5994726e989723d445c9590f23e2967a8878f525e28c570ca1ea2b44c54744c4ac999070de53c879150ca52d5311e08b25e334491ca5c9a213e2541a43f8ab9312b26899a2e452c9791f2825a4ac92d28a58c4fa2e454f114f0fa275010cd11519c27ca99231a6788ad1170ce2628a8988b31f4668518cd1a6788ea25a1a4478772463c4454438b928a16c789a63f8a912b27428c4e8890fe58c9185987f11e34c34cac8fa898969572fe5148789193e4da026389d90f2263d4728a591e276136898a919a6389d8c714227c5192d14f256a09591714c50d24e2761a6a988f292194e913a7b88787d26260444c44c9e8b51ca4189b1424dd271a6126334878d32e4d7) (k 8 20 0xb49792b653c4790d2364b8c70cd2bc434a90b32c63344d8598cd2c6a286698e34c57a9215e29e478668af31c136534598ea1950d4e424c4d8af0ba1bc448478650ea31c1fc6f112b289f16324e26c57a8228258c9d89f4e5150970932bc5485f10e2cc478578b331c4ac4389f26e31cb18b35247aa3e19a1fc778c71662844082487f13e284308812b28a89d14e5c84f91f17222a2e49794924e50854937504e901d48920e18cb199a49c7a8830c715728a4ecb18ef18e6686395e2747aa3e0eb2c65fc3a4b927c5148f98127649cb894151c87a2a7889794110223c448490d61fc7296316626c44c419271362cd0d09b13a22c5987f07f1ee2cca283488b1d22cc4fa3e898378653025143487b98128a1f43c9365798e12a28abd87713a11547c5b12612a358ac8a115e4ec10e1f49d14228e594b198e9ca2669a021d624c53cba9631132bc5485a89d1369390f2b222697a024f4d7))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1 (Nat.shiftLeft 1 64), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2) :=
(br 115
(br 108
(br 92 (br 116 (k 7 16 0x5945389f0b32562ed0b28e4cc42caa89b2e659ca191734a514b195b48c27e85a3e28a29c069692ee8d8ad93315f266244ad94725614e26c5188758c93a360f24fc669272764ad0b09fa1658c58d5b45d6111724e47ca490b24a46ca1) (k 8 17 0x25a46cad93311723626c96ace29e67496a5e21a7240909b21a28c28c553344cc46c92ace266a5b0225e6046686d2843cc448650a71221cc47c9721c2365c50d27642d4b1952361e64ac451230f6244a312e47c5099a494ae88d9672b65249595524a47d2f544194a195b19a33ac59a730a434a289f94f0870ca2ec5486b42c66a2e4b4ae89f9492aa8f8998b293358c28c52c51a4a594819cac089296326e2961463352342c9686683515727e2292d24a57d0d14f47d51564194a39332164b44b55111a2464b420c27c538f22ed1712324a59499a062164fcb39650624cc54899b9a4b457c67a4a3282989b2161149391aac857c9395146c9290b11b1ae49c5092519e42c5533561)) (k 8 19 0x8a8b309d33c8090d0b31060543a49b1223941a86511a1e65089508d8a311b454a913a13a4d88d31d2714e12f25a50c9b0472061e43589290d23e5194e19c418ab83785b1063d8f31221e4b314722a0bb1461cd612a648ca09d247c53c9d9274044bca59255448688b96924e544b091b23e236b38a8a9604f146af8b395147c41604246a893b312604b496102d2467494b10122a2544ea8257545284ac98622a22c5391b25e0be1b44590e28c5845191b25e0a725545284146434a720245c46c28c8d89d514a12b2619ae0a889128224c75254468a11593cc31c3f88d92625c4886b11a11a4488310e28624c8d879949146468a89612449b12b07e18c9e8e91e65c48596332a43418c8587f25e07eaf8f311f45c550ca9412a2298c3254a12ec33caa92b2a4cd))
(br 92 (k 8 20 0x33c9d8f307924a1367290742c3cc5397122e19483a3e25a29ecb8518c71ca5f4cc8290ca25a3959724ada854c7993b39467b420b51632ec8d81d12e4942a4cd33c46cf31034ec72a6619a2ec5649f9e639458ca991b1cad0a3e4488f85091f19c6792d1360cf14e6b89125abb8930cd2667a8eb0cf19a19e5d89f0cf2a627d7f14f26617c5089307e1fc4495f19e6b8e541c9d82455f12f5c4669332762be2ec488b319a29ccf40c664b194f1ae30a494632fa19d3325fc6b94b2a6ac96325a6789f9e629e5853b42d510652ba29cb08ad28e6e43351f2422c2514c494b2928584d8328cf136908ad18e3ac23631c6699e51d030d719e27c5692b16631d0b0cf2b219a5649143472aa2989650c70cf20e3e85251b2d23688d9312d25689586720e11748cad1142169192119451c5d8a399e48c8592b11727ea7885a7611b31c31cae8f2176668498a71861cae20f25089f8cd072acaca154e9) (br 116 (br 102 (k 8 20 0x4fc8d89312a4893b2aa19e53ca39072926848588592f3dc1843dc8d8ea48861821d6312a4894602a47cb28712422544985107e5097608e0c4d684912259433c638f7116b09310a795f1ee4cc9d92b236cd94313324c8580f28a93b5848591b5c45a450c4590318485a6226649c859172d2a08ea27649c8594126219ecc8a095922e186584ac91e2487bad22281886930a5c411cb492328256434b426d44492a5689d95f0370ce3dc478c71362e24a9592b420c4d91a1164845d8ad23e1fd0b07941cb70c706733c5189107f0fa23c2b53b18e1066583d89311f51c3887d22a6788a224a9) (k 8 15 0xfe2ec4596907f1e4514b486128e2ec3a95911b22a18caca620ea40d3b26c0ea405152362468f88f91b16348c24c8f901262a295928c53c9190723e46c96976618a793b0ce4b48d92322e2464ec8b93612621647c8a8934c4bb33c49c8d91f12a2024b4bb22e166454b38ef33c9104387d49c8f8cb1762d21c4339010f221c908ad08a9612d2292594b48fa3a98e22a0f4a284912a1a458c5514f2fa584ca85512a22aa2ae20aa654908ea5d9865081f48916623e454bb0fe24649c4493b0b88fe4ec8b83e9124f93623431c8d88b17652431c8a89f0e654c459014eccf16e32c1243e95f09a1dc5682492f246404b31334ec194cb244a9)) (br 128 (br 172 (k 7 14 0x2961864ed152ca4cc8587ba4e47c24c3989114e2965cc8f91533c5b8c70c724e584519863c85448a92329247cc32663ac6b8de8492a2868488eb4dc591770ae5ccb093306245423cc3a2e1ae32c869d608718e9090d49c8909b2164ec458910e513c3ac618c726e9389389b1224dc858eb2a6a58938cf1ee2dc459451468a82ec7291512a6384d89f10b3944a8f212a488d20bb24e104659d633c9d869224ad) (br 68 (k 7 14 0x7989b1d631c47c9797618e2eca102b9172061249792735c7590d2d449c869671ae25e1d632a8212d58432a4224e4bd9909d29e2a45b92f23e33cb29a105099631c678aec485b8cb19e31c7586391723e1d6ad961332332b2b52a48fa0820421ec538cb0faa49951422b469) (k 8 19 0x1e64ec1f43290d24647c4ec633ac8b8b088b1262748b93128a434938b527627c2fa4dc53c5d13a14e4dc7d4845193128a4bc8696e6b89094128a26c3681a9412961f4a293125e42c869ae6782ec4e8eb4842ec7b82f22e2745188327c5b8cf31c3ac8f8cb19e244939170cf24647d2f27acc84545a9ae21c2dcc713109a3dc4d99e23e4bc7593b19e2aa55d31684554b893b19622a2d4328e53ac2767589b1042b0bb22e21c4e84e8a332c2747589b0ca63906c48a79511a12ca454478a793b2be8695330c4f8af9510c3b928b90b31c5cc6390d286594b19512764cc9892d32c4dc8b92d33c28ca791f1422a47593112b1364dc8b98e33cf70d70d09452743c8cf1ae8b91f4bc56c9691f10d22a22ab09733ac53c9994522e544979aeb389390b4f549))) (br 80 (k 7 17 0x16e42c8d89390e31c4d84993f0ce1545386d30c2ec4999a17622c6693b26230ca985518e19a54c592e23dd150b722a31c5d88a91f30c8389b1ee4e84e91513619522a4c4f3126618e51e40b71e64fc4f8e54f4a899620c7b91f18e3345d85d90323642c8b8ca917216bb95109b4ec6388589b1762d443a4e35247cb189317666ad24485d93111b1b42697113631c4386b8bb27427c6b8a72662cc669ea13e21c6696a454a9) (k 8 18 0xcd26e3dc638639570ca52c81a6242c1048d91f19e31c47da10838674cc8596a3dc6146510726e46c7b91f18e10b10e5a8c710441c9b91f6859d25a19a32c999ea448498a72361b4224498a727c5a8cf1630d240c518b721624cd709b1ae236584c08cf2be989769e89d93d17621c8f8cf18e3ac4d85989b16e33c6b8bb0d42cc5b8f326635cf52744c4b089d1ea16a1946793b19a3d53d0911263cc5991f13a27ad08c71045848a93127a2ec1f44890b32c1f44e9ae3348314f2c24fc8d8eb23e216054cd1ea83b1213e32c6793116e3341fc858bb26232c176859ae1a8af8d720e3021dc4793113e2ec3883d37211466a7a3dcb50c719a47c67971455690bb25a3dc678b519a4dc8f88f98e28647caa88598e4dcc2b4217633c33c5988961c3c8f70b34fc2ed5316127e19cc745559))))))
(br 121
(br 108
(br 97 (k 8 16 0x21e3c48d87aa5e3a63d94b11f32c0646788097b21e4b8f12cc3944f91f2a226c789460ea14c3b86b11f2a643c9e96321649c9509f24e4d82a87513619421cbd89f25c8d8938f12264e96613a62c8594668845c2e8d30ce5388f16323e49cbb22635c518b192716629c4a8d722621c4e86b94610f27a538a31ae53c4160427c6b8698a3226a09533d4a10a112e50c3388b8a12869791511552c5183587913f28a62c5d1252cc33c4b86526c518a98b312e28ca286547c44c5191f2764955b181455591251670ce9794b085a4a6148991b1666792b1130a72aeac89747c6baa25c82548b95125c6788797628ccd) (k 8 20 0x1ea43c3a88f12f29e1ec879de21e23ccb13a3445389790f0f626cb381ed0f2765148d88b03388a1c4cd2a4246454ab8fe53c950f121e2a49d14e6784a8551420a64bc518509411e21148728a0ba4f49f8a112e274519ea688cf1364f8878a912512243c6889733c504b184687528a488e5149136244a9142938979252261de46d170910910b216c378510ba5989733c8799a5d8d31ae0891a64b8a71512166b843c46c929132ec69a5e27e44c698a342c494a49ae2e8a88a31ae21e7a86b8aa6682ec451a25448991a2925649188d25e24c144d121650c4949191b22a0f216c3d90f22a4996625e25e5994e29646cb888793322a47ccd25e22a1163d92f564a933c5ecb08870ce2a254c4393732e60c8f89789710e8592333c8a88a9ae2cc584c18b308742c729156b425c5986711e49c8a8f225e23e599271760f62cc938bb42c2ec53a2e35c5d0cca5e23ea89152c2468a327cb9))
(br 92 (br 104 (k 7 14 0x1260ca5d8cd16a33c42c6782b479194728cd4c44bc2364cc7796e48c8989f1664349309711630c699570ce2ae21c932ec2b21ac4388b16655c56a3e2264bc8d92608724cbb1ea67aa2146146234b719e27c26c2e85b89716ab489f68426c4b8bb19e23e2ec5508d1de668b509316a33c5d84699aaa8e554489) (k 8 17 0x4993b13b0ca35c298bb126b98a191726c33cf5133093a164cd3b07b11a3342a4d699e27c9783e89714e074674651cad0a3e2b234c5389f26633cf5224508778cf1ae0f63d42dc61a3e394458a315b14215c4995f26e5da262b227c598c317618747ccf14235c55d2f42d510d31662ecab8cf27649c8f8a1454434ad84790f42c21e858bb1a433c54a3e0d316335643cb0a1654d7b24630c6515b29643c899ca21e176af98b29e29e4ad4914721e12e3bcbb55c728ab8e514634c5392b24643d3b09f2460e666c7285113e48cad29e21695a3e0aa33472942a881f45499e56c25cad8d728a244a59132421de28c598a715735c7b21612e33ca48b31de43c538b71764f9262262a4539212b60b734c6189f2b4668519592b6a792b47c29c9585915a26c5d89f2262a4691690b226ca145531)) (br 104 (br 68 (k 7 13 0x1ea33c27c7f09b28c42c4f425d3b0d23c4a09012548d14b12e2827a9690923c43f87528445845c8093e30e4dc4e9592c24385189b0ee24c26c8d1426684e8a12b257c32a265d8b192d10b0d225cb09592a223c5199a44c46c7891324c5644a87d33cb5) (k 8 17 0xaa2d4a58cd0b314223c4b8ef12a24c26c6184d2dc678ad286988a08352ae3344a86695a2d42d46690d27a4c4611a44041a84d19a544328a310b0b328c668e519e568698ad14630c2a6618934046792a1264dc1cc67a025a82ecb312d19623c998ef19e19e808aa334544968ca3943344ed5321a32c49833d3b126c092d2d44c424c85a6e322a284fd3757c669330ab93b54c47d5f0b624c99a7a568b212a30c728b719a2b424c4f96a1222b5011a55910f2c23c45091b1de0ca284668a32cc26c24c8d99a21c5096e19a33cb5131136334334b31ea1e226c66819cb193d27c4d91b2ec9514216e3346796a2485a8cd0a112a42c47c4890f22e46cbb0b199a5aa7a24e22c9688d13612e19c3c8d32dd011a549)) (br 128 (k 8 19 0x2c245c1544a8a335c4d89394244c45c5b8658b735c699272d43c4bb15a16630e4b49f89729624c9da262764d8a98cf27e1ec4f9890e627645c8f93124e4899628a274509212764cc438a315325e2844f8912d4d72a46188689b17624e3e88f8cb1a626d311ae13649c434439ae5486591719e47c4989d92b24e1524bcd4ae25544548bac23e96aa48ab93f2a64843c93724644c30d271122e64dc4498b24e3c51f06711633c9f89394e6588b8b724c33c53c8b96114e23c4848b85b16a4889b196698a31430d654c3f88f2422444996119626c9b823c98937136698cb1265d92727e348892b559) (br 120 (k 8 16 0x30c4d8a723e2ec4f44b89b0410d61b42e83530c43c8b89d12a5d94213e45445c3f98624c5d96a0c2668a58bb26228ca88438b317630c348931369e8750d70c3244b38a325608f16646cc31269e82492f0b633c658869252366b839544b508d99e30ca891712666a9222e22c4988588d28c4d81a555097136b493a24e25c3a89b284234498cf0aa26c5097621e1fc4b88b11e28c4984598925e1ec4789333c6b845c4e88b29285a4e5a91224e2cc24ca8875186284cd12245479127302356a48cb13b1963491f1260b70790d224c9789b24e858a30cf17624cb32469e9513355907914e59c3e8bb13a1145b8b51120cf53c3288913a19e5a9ae32ca9) (k 8 14 0x23e4cc47d0b10b2ec4b456d3723610b35c9396a26c2660f47d23e2ec4d8ca216668f52240da1bcc487d23e5b88717626c2cc21c6b89b4c43e86a3d49d1312e64ec8f84f8b754c5da2a22e49c9b8e527e47c35d1b11f1de42c2ec9311f24e25c5390b2dc9d11715a44ca992745427ca189311513e899271362ec6691212e28c7785b91746ca989f94b24e65877917136698f23023948d9311b72161ae498b727444c8589332a3c84e8970831ca6598b0831265a8cd17644b12196624d493323e27c598bb19a3d4448b52a4a1))))))
(br 103
(br 133
(br 108 (k 8 17 0x234b08469a2144458e911e2444f84190f10f4949794308a3443d88f1d22444b48a852c3f9153444b8f508a3c8ac896aa2344344a79769783895924a23c8a85321c25cb88bb2967493e5c8cb14b27621c9789b19a1444186d0ca0ca1448992d1224fc11d0f07914b17661c9993f1749f2e421eb88bb1ee0e21ec48959544a092a59862c9986710e5145544b4bb2442084886d27680a2610e404a494b28a4cc9784f1166b889889ac611aaa8d721e2b24cc878d72261144b4615c422c22887604b904521e31ccd2a427ca295721e4ec30c9d94532c3898109508243c4f8830e2a581c54b30230cf115235c9d) (br 122 (k 5 13 0x3c93d0a64bc618a70f632c4485989b1126683c46384945cb892f2b22dcd114b0c25c8ad) (br 101 (k 6 14 0x5247b89d8f709a5f42f92321e4940a9523a454c4e9691125642ec9f9333441cc489d20ae45c25d3f405130aba0213a1ccd115a3a4c309712256498887a02524d7) (br 59 (k 8 17 0x3389d19a1ee31c4f8d74ec24466a3e4b42cc9f88f1a658c5d84e8a716e2549b0448670f64b87911a2444d8b333427ca496311e2cc2489b14e2343c986788a987d1ae2cc9b90d0c31e430c6b92d5241f48914e1364ec5987310e0d4898d72a455cb099316a1fc638891762a4ad4042448989896a5a44c45b88f1e230c869691644e84905aa7653c5b90118616a274638b71863ca92224d111f13e44c9086126252c8a8399662dc4c4338aba423dcb28b32ec4d82ccb08ad2a69092f22e4942cc338d316e30d3b1311228f99a5244b85695522640447c898672ec5b8cd2a4e9) (k 8 23 0x9f11e2245244fa02344274b711722a334908892b42dc7888f11627ce913124a594a48d11d229e584bf9631a243c928512923a5850fa5c8398c712e23c4fc4b8c713a4d827ca9891484878f12624048b2a42e47485d9891a2176748b92b4788cd1491165a4b889f16e3a443c3e9724b8118630a661c4889f0f625c878790e622c9f9522922447893a0731767489f8638413164fd1321e548970f1334674c889f06a41c748652b2524989452ca4fc8785536a5c85c9492d255c9f8f13443c49d1344dc3c8d12923a4b18bb06120e53cb89511594c4a29491a21a664d2f16527e7497213e5149f83e9894042e4e91a28985d8970f234c468911312e4638b315a12e7488b1526687e8f8809210f1564689690b60c215a4fc6989117615c5a8834044e83f08912a12a274c0ad2404d144c2b4c30553922d444c4b9552a65855109b11f0fca58aca92134d12e52d)))))
(br 139
(br 128 (k 7 16 0x4a8cb11a24c5d8891d225c6c82f9672765482cca908313e5a9222dc2dc47c748da2d44a8d11f41dc1143e8772a4788951a22dc638bb26c254b190d15712e2546994f27658d490bb12a688e914e21e32ca58c70c73a45d95a618658659120ce58d4913f27a27c9092f2a4d7) (br 116 (k 7 12 0x8911a1fc4986385a0ca4dc9106387d44c658b72a42a89503b88d2dc4dca08932365684991509322aa39252aa244a93345948a91b16527e4551f25a10651c4b8a387f27c51c53c6688f1262cc4b85514c2cc4189719571364b9) (br 144 (k 7 14 0xc08f70c22244e8c72b226c244bf89f1369d90709d13e1b49d84525e6b89f91b0c24544499a23e5544f89b1521e4ac88fa2a7887a893186534b492f0c325e8f88d8bb25e4ec6b90309f20617620dc947c8919d2c21864991f454b9) (k 8 16 0x26c124a78cd0c20b216cb28c3454d08a489711623c3e89314e4496a1ea1643e8910f54bc4d8c30ad966254298b71e49d09790335ca90f718e4942547a83b08a494c328a20652ca48531862061cd712fea08619e212a51c2093d2c210f254b307931ca708b08a5042792f2262cc9d84118e5489e8f71763c48f94104103a24c910452a44688912e669b20b61642488d0ce26c4e86ca2611b13e498f11362ec46c6387a9e2584b481096314502ea09ee44c9d2cc18e4d92f0be1f45d96e2d4d111513e43c899252ca22a59487b0232a4bca78f509f33a53c2ea3eb886b94529e25e1acc288f1ea56d4b2b229e3d4cd3025854911f0b5224a396522a27e25c5d90f28e454b084f8bb21e104b3364899a25c8ad))))
(br 145 (br 128 (k 7 12 0x11f26e23e5649b89158c5949b9591b27b86c85a9ee9f82a87d16a2a43a45493f4b46c98e1163c46c9034ec3dc898ad18e26c4f4639032ae3dc9097102b1e23dd892a44ec898cb18e47c789d2988639152c23c42c8489592f61e4969d2364c3) (br 170 (k 7 14 0x13e29c4e8899032e260499ab225e1522ed135048d8468b913e2744cd591c4658a09071ea47c8d9a2113136a89591a29885395b26646c898d09ea26227c4591b19a564a920e908b2866a7e0cd55cbda0e25a2a4998cb46ce9) (br 177 (k 7 15 0x224ac89b16e29c568e911519a548638b314e2742cc5c83b87d2a44e8f72ec2e4338f519a26c6889d2442448193b1722764d8f52b48d0b918e2cc6c8670c729c968b513a16a3345c89d2ec3345c92d1d2344ad1144ec9e94f133176868c71ee1dc6591f26227e20c4b43698e3dd131ea0f127e4f4399832425389098e8193e09b13a59c539b22624843c9672e447c9f9d246cc3) (k 8 20 0x56447ce91b229e54cac88d25e3449097230c2dca09672c24849b8549213dd130e915246c7ba622742762d43f8c31265051522647c44c9b97648458490a06282998748f53dc9893e22a40c9d8449a12e43dc9991b2824849693b23e748909454c44e8d12b429c618f51962cc4a8d116a2422d46893113f3a4b90e91ee4c4908f120e2dc1c8592063444f8b286c8cd21c4689791323631c838e926c4c4908e927cb90909592625c8952d44843e8ac9212e47893120e5489d2ec2e46c8a70d91a26586713a22640cbd8f71764f87a9212622063347aa0e29a5151b2262752f0978b51e22746693140c4b4cc9611e22d42c89d1d25d89e94527e41d1b30c514ce8cd17619a4c4a95049109d22a5649d8978f5266564269312e4454a29330ee1ee4991f16546ce90bb2fa46c9889d22a504d12b571)))) (br 122 (k 7 19 0x126564a194f0b33344f9330a784d2962a25389b5c44fa0e292494ae96726e62cac91f25a44c12a514c994b2cc3893a3346b8aa94327a5645651f19a2b289ae2504d92621365649986c95d2b2599310b912e898b720e47cd116b2964943d92116e344f1) (br 107 (k 6 12 0x19a2e4899011ee4844fca889896920e595251492f65dc99a3630c908908c32e644d0115a3b8669511860ca544b929e27cd9) (br 137 (k 7 13 0x9112a19a4f43b9662062449d54430c598595041766a44e98947c19c568b51915a52d09d3644b4ce96527e43c2cc4a9b2ac84e8d91662dc56a826886c89527e5643a89125a26e364b989712a4fc6992d504e91991d215a2a474a3634c4f4b49455cc8793f2062753103cb0e10d12a2b541122968b50b515a15a2d4b2a1e40d5115332621a5a89b4fd01) (k 8 18 0x2b45a89724247c819071031a2484f124a2023450d1d226647c8190d1b22cc56951282494908e9334548544a4a1e4345449b90d16a24c8f9a233a4b42685a9072e24cca1a0655d211d25c83c8ad2b24048694111b21a2cc4e8a7364788e908f9911a24dca395115a2dd1b0d1434879722a23c426c748d915a4a99aa28a891f09a5244d8618f22a45a43a8f72b226ca8a4227a16626ca90a92b440d2117315a2a51f4045a4618ad17643c8f9a219a1d45cc7791f4f4809253a42dce190328e28a8690f11f2b255c68949136a89729884b8a9186334555310cd3c430c398d32063c5070b51e22a5010da8c34b427c4b85509f2247895313a2a5031d21e22a44d8ad26e80a424354f)))))))
(br 97
(br 145
(br 108 (k 7 15 0xb924e1bc9f88715927621c468b925a2be2ed2727e5187f12727e19cab91b0a1254b30939721ec518bb26c57c9f91f2a224ec086928a4e82e8a305a1d45d88a8951711427496727a12665a2e0b95648a8e91594051f25e4f89f95123e27a47d811ea51428c1b4870a12e2749512e445c8095f23e18e47d6727457c8691b4bca7) (k 8 16 0x11f2c212a6392714616445cb18c723e54c58cc58e52a63493b2b423e42ca304d276638869530d2394968752ecd10752062ec4992f16628c778809a2334539e22824bc8f9591224f4969650b718e485150932ca4f4b09014ec47cac8ea23e454ac8751228b8639172761a45b8930932ec41d0b0793228f99a28a2b4808b191f22a22e49d0104329a5848a92b23e2c6534a09612ca0f48f8fa3a98e33423e46c789bd32a2c2624a08aa3a8cd28a5d942748a78c724e1462dc6393f24e859170932be8a93b0a318e29a5948a97642c8f9713a42ec1ac4995727e31c87276454d10872c646c779572061221145a8a72be2848587792f2563954d5449393b4c4b9))
(br 133
(br 139 (br 116 (k 6 13 0x13e2449d95922a284938d912b1222b420ca10b0aca7292713f13f2c24543996324e4f8d31426c97233425c5b87919a2ccac87f1b2244f1) (k 8 17 0x1a647c49c3c8e5584638b50b20f22cc5b98118e254868593446688a8b71b90724541dcaaa7e58c3496a29cf116727a58c16c358831262cc6713d32c12f51479176124cc87d28455cb18c70f25a82ed653021f42ed150ea12e21c26c5d89f0d62843d4590f25b93a29e59c4f89794b274cc96a564f103c8b325a274f10a113a4f5611812763d57d3454906b93a4543c8cd0ea16422a1cc4a9a91a4668590f26890d28a56434cb392f1764841c8cd0ea0611a4a496a0e24849783e98118102549274f15a4334c38752022264e89527e2444bca795913a2549f94b27c2848786727e274c711e28a25c4a8cd18e23c9685089727cbb36427c968d30d12c252c2845d8c758ccc8d306d29617c469151761cc4b8830830da3c86397f06d2e24f966ac9b244c4ecb1897b161268a9b5332584968a1484b9)) (br 157 (k 7 18 0x8991f4045a9210cd0ea31c598b709329e5449f8c72d4f10d72c220c4e8790693442c95904e93f2d4ac9e25156914b2ce58c958d32a22a258d1f1472ce514a88b31a64c4a790d25616a234c720e788a896929625424869345490c396321ea394f27e2b28f84991f09f1361ae49b16585212ca0f247c499271a66897207628aac8aa92b1ca51cab86709f4fc1d51f31c2544e8ab96124e61ca5972878d736427c5b8cd0911b22e466a3e41ce9) (br 166 (k 7 14 0x10f25e55c5096711f3064f4978d72628085f51f16149cd10d121a13a789455a44347888f95133490ab225e564334488bb12a2750f0cd11e5644689d1464fc4f98e35cd9061142524a289123e2546c9d213a1842ae5a49d1643c4aa959484249510f25a8ab8e924243ca188792623e728f506116e34c6387929623e9084988325e285315443d41850f14931c5243090f0b4318d71421d218c8d364b9) (br 193 (k 8 21 0x28a62c2b472af63d45c94b1664ac4acb48bb35e1ac1781f2fe23c3f89788f15a13c518a129d271b21ea564969010a594325e23c509723345d89513a6ca1e2621b24f84ba423d4959ae25a25a4043c9651ea9594b09f0de25a3650f11e9385a8ad1aeab98e1811762823c4ac8b94b5272ae3d469a0e32c0fe36487a8a12e4b46c972202364a498e8f87285091e1fc27a34d911968f8668b52d23650f0978952847a8cb21e364d717f29256ca59673765ac518969011b2878908d92d64f4a4a3e6386b88f12d34c63a0e318254cc8f12422d42c90d56432c3c8be92b23e545312b216a32cac9e23d42847889117668a9214213a284c723e35cd90551462444a8ad3a475) (k 8 19 0x2ce4f4a590d18e12a508b509d1ea58c598c71222d4f10692fa254d10bb1ca32c688950b2244868cd16a3c48aab20a113a164d121a564a285a9212b2274f15a45f46390d0f23d434c3ca9211f25a52d51142909312e42544d8a30e50ca26ca596329e4348984888f1461951f2e46b84f8d721e2545c8190f2508cd13a6c89e890a0e32c6c85ca3e748978b289d28ab193f0b32965646c8f11a2878b18a32b244c988469591e22745a8ad4549292115b27e3651f31c524484b921e364d70e92425fca78a792125a5d8c71431ae31d870b94fd0718c564da85525a334b08910a13c443c4e8f519a41c5090d2fa2c84e8951423c45646698e2b28f8d73642545691f3a475)))))
(br 92 (k 8 14 0x5d95928e4542a8b28971ea19c5089f29e34427c928d70d156c8a8a1302a58ad92d01247c3c94f10f12e1942a9a22852f1a924a2ce234d13326044bd1f22a0ba15b5c49718e43cb30f511e65cc28a5b024344fc2f88313e1ec8788711eb094eac9b22765749396316312e0e5711421ca1851f09f22653c2855b09f12eb282285529613e394b28450831545305512e95ae214e25625c72ae22840ecbd95b23e4946d684329b22c651c3649f15a31e14e6c98712e24c8d93f3224ec911428a9d21ea25c839db17646c6b86b9432c266c8f8a11260ce284bb45521) (br 116 (k 7 15 0x17108658c2cc53a0227e49c8d94f4541a49f87d25e27c4054f23e44c9712625e1f453c931131ac50c8f90120e4f4a734c4bc8f88f36447c584338a11ca808b294128e6641093f2c224c8d9a60925048f87293d0848a83f91b08a69b2a1ca5048088a893092405615644fc8a890a363bca7907244ad11f1b22843651b1263c4cd) (br 108 (k 8 16 0x3b85911e21e1d49719a46c53c3d93d2b647c9518725a56c8f93f20215747c9f91b0e219c8798e27a2544bc338f24f94213e1c427cb08912023c9131e24e88093d2c224c3b90d1e229651cab9612be47ca79632ce44d8112f28225c23c955144544a90f12625ccd19325e50cbe88f1a6244728970ce2c66044f59303892a23c35867514a127cbb1412c24ec2543588760419c9587905a60c978f1292234b0a8a27a3c4f515f25e1fc7a9d32b625e1e472aca4341791f15b2c22d257c1593f2369e9962be1fc4f9693024fc6391b12b2024f493a5e3393a564a7) (k 8 16 0x23e5989f0c72363343f8791661d41fc488791a60e43a91f4f44e8aa5cc584a2ab227a334b290d12a0aa454b988a99d2fa1acb28932e634a925654114f1a22845389d09d2aa29c86853a92a387915b12260c2ec4888d514b288694529246d6906b565153c41262ec8da7a2fa694ca8cd4542748a8f21d4494aa9590f27889148435c9d945166344344488b558c12429c598820d24a93a14e27cd30c72ca122538cb16a3c8598a79451a24e8a78792d4508ad94f52c17649cb196e1749559c1f4de8b99672cac39990f10f22d4c3aae29660c6155f2ce595454bc55c55d611a66653d14b3163c4cc96306b2424f4699631647286384112a3c84a9a229c1fc8a84892721e32d4518e12632c8f95b0bb24eb08c71a4ad56501))))))
(br 133 (br 92 (k 7 15 0x8a3348786d0ca16c584ad1ca3d44aca68ad0831262b4d121e39441ca791f27664c668ad485510610b220c568cd149345650d1224524839171d22b4908a14541841543f92b5246682b90711f27c508e548447c4ecad13e2843fa62638a691526612614e699154ec508a48a121e22a549274c4d7) (br 116 (k 6 13 0x1b4405451872c63dccb0cb21c2ed270f72765493115a27632c3b89791f224a79150d20c41f42c87727620c598cb1ee4689d91722a10e58c7b8310d21e4952b420c5692f23e5499a2761dc9b) (br 128 (k 7 12 0x1521dc2b45096645c918519a24ec2cc4b89d32c1842b447c97b1620d591521424c42b8831a22c6344a293324e4855913a3ea2624e2745d89386b12f43c4584ed2710443d332a426649ca8a5e34c45c9ba7aa48a89372a629c65ab26b844c479452622745698e17654c498449425747295935c9b) (k 8 15 0x2ec5185710626c4a84a875136668668492967a82a9171760f43a8950d2a086685989b1e431c519270fe58c4aa8219a2544d81093d1a5315a43345d87a8cd0f568483a6e16a334c1aa64341d4b495109a27a2c99d1ea1a53108d15a165415642d44188f12a2a65449d8f70890924bca11164d8699eaa4899833a765f4a984ccb193b2a66b99631c10ea98c733454c8a84d8f213635c2ec4196a1d41fc6b9631530fa31c8996a1d5892244c45693d10e2d4639152a4a14842d463923146274548a988b1661a22a4cb1a67a8bb07914227c2f88f1762749b09d8cb164688611171265149781d1516248910f3d40a8310571a41761848b8891a4188a892e28cb50591765348d334f1)))) (br 92 (k 5 9 0x30856a2a31c668a38b310631c8789b13e6889788d13e3344ec5089345521) (br 116 (k 6 11 0x2263dc8a9362cc1ee4b8e532c3f81e94b23e6984d8611d652c8f8a0b2a23eac85389334cad06120249c448b30f63ac13e759963c4a90cb1522343487f1124848f8a0a6e3c4cd) (k 8 20 0x13e2c2349ee4b444c3488747c5d91528213e0d22b45d8414f48f99622a46c979ae33444c3d43a95f0da2a44e9ee1762366b8f51ca9e91f13b18e504cca2a5084989513a31c58ccd2462921267586999a1a61e4a751c2245489d8931424191b0a496a2a4524632b2b18c70b4889274908eb276564d34542d4b18b31550fe7a89f47cf109518e58c5984693d09a1fca387516a46c5148d87924c879732c62cccd0b318e58c668638cd454498b19764d86388d1667a846cb1a921a63946389b19ab495916324625c4384d8870a12c624a2622626caf8ad2ca234cd2ec3025a5272c68aa8230e46cb18b31ea4ec4d91524e789a22925642b4d114932c978434a289d11f31ca90891a2ac8b2941056869594a0ab22a49790e8984589d11534c3f8bb0951a43e83387f13a2264347d28a19658cbb21e548938b517628a4397325e4f5491492c6224538cb564d71492b2344598f722624c9d8d726d01))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).1 (Nat.shiftLeft 1 58), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).2) :=
(br 108
(br 97
(br 102 (k 7 15 0xa884923621e47c8991b12618e3c8594c41cc478693445e5410932b24ac4ac3088f2363d57112b0b21e5510c722e46d412cc15c308b31264d8989510de15e39cd59434348d8a08c724e47c218c225c2c94612a18e43c478e21712a245c3d43b98e389610c721e164f12825784784f15e2be46c5788f25442c254e723e3085928c8d0cf25e1cc9190b12645c56ca496324642d0d03b1268d82b91b2ec7883b89328c91) (br 78 (k 8 14 0x870a61ec479310e513e11c73a5e256584678d121a45c7392e2443cc7392f15321a43c47c6990f44c7392f2442c2878c723e7aa7209e3cc638a794145c122918f312ab38e718932a594b494926212abe91b4bd2714d0ce67c3892326233c5446790e09e21c9f3c449c9594f23e33c7a85792e24e738cd8e710d25646d1720223e43ccd8934c44c4508c73d49509394b4c4b084b9671a240c24d4b3d47907108f15e584498cf4c431c8b9ea2ee33c8b9228996610e4344f90328e42c58c1d92d12a40c9c94b1ea6384f9ae0825043885911f21a0de15c2089b2549139ca3) (br 104 (k 7 16 0x8787743466c8f06234c34c951ca19c50c498950ce21c9b19b12f0ee2548f92727c8986716722648c9886731c4b94207e56c2e8793061aca190f22a13e4bc2b86b0ee07c4c48095b37a454a8a468691b02f2c61dc236978ce4783991b25e23c5648da2e4a846c86927272978952262264fc8f92f48ca12bc45c438cf2a644c21eac9392e222a9190b43449c49c8b8aa0ed1b09112e3cc8d94b11b29627c3d09114c97893284b3) (k 8 16 0x25a1068094b2d222eb0880aa624c2bcb4917202584749e2434664a98f121e23c8592b2d218e64c818f11d2b08b39632c220c498978f11d220d0b1ae3cdb90e453c969572c659c53ccc95725659d512961ce2cc5d93b22a44c8b9d211e42c8bac22963a4f116725e44c968f12c286ae21ce42c4f8830e72be2cc5789f0e723c45c8d2562963a4479066386baa6a085186313e13e1cc958b324640d53081ac625e6a52713644c59a362ea454a8901126272454cc9952025d4684b392f30651c9cae28b8b390148c85a1a21e35c5184396324e27c8a8a32bcf124428c898830d729e47c8792f5c4a08928afa3647c23c819412364a85d4b49714348f94f4bc4bc9f94f52ce7067286544ab8f121a46ca088d8af13e47c78a5e44d2310b2a6254a59412265848d8a316679a6212a28c1048f8570daae99315727ea09312961ae43c41ac23c427cb091b166798ad8bb14b2ce4bd4145c4bc8991f48cf5))))
(br 115 (k 8 14 0x8d8519362bc28c6b8af151654550a32442547483b1364984a8e915e4f84988d15b2a22bd3108a9234c5372b42cc5791b20627c2bd9511e1ae4e99e22a2ce3dc9d95e2ec52c4ea4e14b49c2588d27614b49c9d88d0c2d489393a3489190319519e48c85a022463189714f24626c8d88d49c3dcaf0b31ee28c9388a95e50a62638a390b22a22ca889311213148c9390b2562628a91a2442446388910e1dc8688d9265185d92321619c4b91f0a245c50c19d1b22e15c28c5111e438a78d724cad0cf1260e619cbb84183cac223c2ca625248d0712e24c4950710421a44484128225c498a08a28a89597b32a869172bccd) (br 103 (br 93 (k 8 14 0x226454638388312822242495923624c9511b21615c4792212e1643c4892821125042b859171312505170e6468512bc53cc484913620c7a8aa86112622c910b2144b308708f22a22c7a93e25c2242386b1e222650c3591b1c45648b8f132caf1132361fc499361e215ca982b88b8712b2789221cc8d9310911510ce2b84891e31c3984927c3082993126c9534440c4c48d8cd1442a87a8af19a18e3d466aa244961048d511264a8ef22e19a16c3f89b0aa25cc713146c7111311b11eb082c8d309e5e4969ea1c4d483391b11b0ce248974c49c8c215e1244b8951362263084d88f15414559344ad) (br 89 (k 8 17 0x3987b06d21c4b51b11725a26c56440d3114426c30a023448f0591a2104388510ca2bc930398f72bc7a93e28218c4986718e22a44c148248e2ac8639170b223cb89ea0de6c4a78f511e4344984d90d0823c9172b25442c815c4790d5640f43faa218e46c47ae23899a4a8388732e256c9788f0ca19c4988a89b15e8d84782f0ee5848b91b0a219c4999a48844cd112a5843c9510ae12f3dc8993b2445444993b2922264b420c288ad21e31d173d54b15312f2766888b07bac231c8f9ea9c82e24e4378450e28b8c744d0311b05626c3990b22618e44d034c49d) (br 86 (k 8 15 0x71112274478d327645c818899961a245c8085125e2368a95e26e43c7b9010f613642c4a89f48c22a42cd71ee46ccb2064bc4044f87b85e32c4049b8d112627c4f0d11261268786724a47c8092e46c8a95e988418530fe3444387110b21e4544b93612a1543186d0ee45ccb09f0931572825444bc8b889574730d122e4ba6e45427c8a88d1360e25741788d45cc72bc3bc4f8890e6144479aeac82b873262584a990313e2822724f82087145caf0c223c25ca09712c218452d3106112e8b98e7a84387f2b20f644d0b21e46c44cef1410e20f21cd592360ec950ce40c8b89b8410e65043391725c2248b8309612628d87124c0ae1ec418c21644495123ccd) (k 7 13 0x13721e45c8f8c711726e27c9c91f18e26e54c44ca99231c463941105592364c44bc879171261e224c3288b0ba45c3c4cb4dc99889a364883d8a092e6945844f92518e47d391172467883989f09e31c8b8f10511361c5951543cc8f83b89528278a6215332c698930de26c4a83444aab6789224e81bc4b88b22e24c46cf32821e224c868c70d61c467254cd)))) (k 7 17 0x8d9512c226c6589d1a6284728971e21221cc668f111e53c69a2e28c45cb094f09b29e9888da26142194b313a34cef1170711163bc5999a25c4e8d32bc3bc478af1e2274d71411a62024c48f90f27445c4a9532b25788f15910e2844fc8b8978ad23ca98f50f527225c9d1366896628c47c4b96311648c7a92712725449cb08f113124e5789b1373d4a12ec9f))))
(br 116
(br 103 (k 7 11 0x25e44c908ac8932260e63c449862524951631e2584254a483109a1dcc729c1dc4a85389311e1265c42892a3c96e12620c3b812c538ee24c9112a5986689f13119a8f829c479173343349739c9682084b8b72722ec8724226e58c978c70a227614e18a4266912568cb) (br 109 (k 8 16 0x14f2be39d2727644c8b8d31361630fa25ca893f19624cf114627e24c4f89142c389860e225c2769c95911225c458831969f95f13f1861864ec268ce44c6989d9652a219cac9131c48193e0f22243b94e53cc712727e29c818731463bc57c5392f1de26cd315f16e65885aa644c40c898731a69b88b8930aa404a986993b22658ca58a710e26c3f96e47845ca192b28e14650c8192b58c4dca3a268098e508899590e72425852712124e4484b5951711711e4a88610e6989594041e4808770c253839cb09594fc2a89f85525a5384d86d14e20c4a89f40453c4f89192129c938f229e4e49692b24627c90942142518930792d48598611727e29c83889276454c726e26622e8088a95326e2a9692a2ca95934cad) (br 115 (k 8 18 0x2cc084b893b27249c3c869103276454938819171a43c93e224404939632dc9b0b732c4982ec3caa61c43489795f2c645c4789323e8d8349471de4549f89886925cc730c28c1e4448a319609e22c971225a8988989764ec4794e1361643087322a23c3c8a30ef2a625c5d94323e45c911510f24a84a8ef22e4eca730c1e46589b17628c1d8950e223c23d4f24c28ca987318e468538a31210d249c3098e4c44784a95141c8596e6689d88d16e2ec664d88392724ec8707f14f2e24c51523647c654bb0932d4c31170821444b8872e224c9c99a09f45c5b91f2363dc9d85a8b30aa1a41fcc730c18e23cc310e668f204114e23c4999a4495a1030fe234454454690fa4398e14e12153c938938d216329a9086b24e3e8bb05d9612729097d15f3425f4caa4e8a98e242624489391764fc40c48ac6a98d488f12232e4855f22e49d1b30c146618f70be92710e4fc3ea2a3dcc74eca1) (br 91 (k 8 18 0x12f19a2d43c9610fe2c619c9688a91f2d46693b10111f4543394219a3c98e0838aa3bc51942334f11610c232c418791121ee1848093623c9b8839012be1043087f11a654ac94111f079202654ac8b530c8f26e5689d94119623e505370f2668448a723e29241c564b194747c4d99a404f109729649c8a89c927046a9e49d1530c1a42d43387d0f24f93625e23458c968791ca3dc438d24dc3f91e2c612e8089314e2c229c5aa4e2024d8b18791a629c80b2a47c584308b51631de1dc498a724e26d95154f12851705aa4e4c4788ad13617613b2c649c5a8770aa5093111a788b31ca254c30d32620f21843488b9211164688b96a788b33350b) (br 133 (k 5 13 0x20e45c4fc838a72c634c5449f8108c496a0e4b489f92e2eca111a34c9f1467891f) (br 139 (k 8 22 0x12e3266a4bf93956456cb19421e4808611ca29c4f4a092113e4fc96889a3e4540aa4789f23e8089d841a021e44f49395b23e104b194e508b08a123e1c4b518b0c61248f9410da4541b48a9422d4404b18b329e0f229e584c49425a4a095a1c41065089724e1c46651f0d25a8aaca827649ca10fe1c426ca192b23e624168650924e4a49610c28096a2344a8fa23e4ec9686915a50446895564254568b50f21c4cd31c4bc5085096115a244d087f1d6a39630a12c65c44887f27e8aa3613e3ac2292106b2861fca395b4fc56c9f8eb58c8d84883b8932763384795b25657c418712b21856340451cd095b2ca34cbb90113e1ec478c719a41cac89b29cf1) (k 7 18 0x31c2c8b31de20c41cc58b32364888391b0ef3343c95a23641c519421e21421a4cd98712224c4a88756c9e9592364bc0dab091b16123663d3d49cbb0f10f11de9391b13b09f2d44a8cd2062b629c5d927284c74540f25695b14625456ca12be29c9d92f4044c4be9392b245429c9899a6645d8a30e208f0e61e49f2d453ca69390d244c4eca722a2020dc4f8090d2cc97d28441c4c4a895922a334c713119a244ac8ad2ae5d93f54d1f)))))))
(br 120
(br 172
(br 74 (k 6 12 0x4b8cb0d20d252448cc729c26e4bc7a99e29c498db22e5782b8031162ae6d86912626c518e22443346d90112223e2ec4895e216334988cf23e32c4989f04b8cf2dc2988f33632c43ca89b624caf1e4d1) (br 70 (k 5 11 0x23c9191f12636c36c5794626c1b62c88b96116e9c8f21961e4088492161f45d871146488858db12233cd1) (k 8 18 0xf324623c5184321e13eb994f1672465741044faca248b993d1e635c878e6a2e2c88b97613655c2c8a31968598621e2bc4f86b87b32c2c8b195514627d0b2726d83b93d0cd1ae2023b92e32c3346b89f0d620c8f91e1861544381c9616e45847d19623c206619652761dc9f4e4cf02ca160b22ec1c849996798988932763344b9390b22bcdb11f22e23e4b8932420b24bc39292679a23063cc8790d11647c658438f32166f487b12674b084f8532b68a84fa7a13e2ec6183910f23e434798538cb1e61c917405390d70f64cc4991f2062ec43c4f87b0e21ac198798bb35cad8cb15e618d208f1571dc4fa2e5748690f2721e46591f07d21e45c24c618f21dccf0691b64f48596a21612630c8b9e64e4bb344518ad91f18618645c7991f1a43c88190721e1e424c9191f18633cb517628d3d33491)))
(br 180 (br 68 (k 7 14 0xaf8a719a51c6b93f21625e4f457d152163d89336c4bc498f309714e4bcdb12f42c3cc6d90b12f17642c47b2ac496e126594908dc94932a24c3933c21624c9392b27a5247990d372a085388b15e20c43c2988b126798579b6348678730f651c4f91f0870b61cc69a1636c2bc6d99a1b63cc758cd1a4d125424229cf527647c0492f0a31962eca88d342c4349e8688d31962d50b2762bcdb05a86d0d11262d46db2a348bb3cca1) (k 8 18 0x24e42c669b623e7989d8bb19a47c0c65b8931d64c51527a1b642d715249c8cf13121634c4988d8d311621c4b8f31d65d8cd11f2bc42c6688b8cd2ec498c233c9c92a1ea4e84f84f25e1fc6d8cb1e613e57c49cf345427cbb23e0f32424bc3b91f2bc4591712621623c7987711624cbb2743cc668bb18e4a86789513a2bcad91f0694ec759271ea9c8e223e2d48685a9151a621c9089d25e6185943585527c8692f22e29c5d87a9a627434cb184121e1ac4e88790e13e4d8f52dd0b0d10da22e47c358b727c4344f92a24c5d9e62561271964e886aca43d0b12f20643d3d15e6d86196525e47c2bc5a85794e47c498bb3cc3cc5b86b12a47c97a162be27c9789b1262bc6b93b2564f4db1151f432c5d91523e345310db2565cc45436c5bb622d5170bb24c35c5788a8bb4ad31165490bb2b649c4d8af23e4ec3e8f54e4a1)) (br 156 (k 8 17 0x29633441c4792729c12c1c89d0f21646381c89d0f2484d10210722444789d29c684388210c21645096a808978938d16a45a8bb48c28445cbb13629c688b50368772c68b8d1176544a390f0a3a4e43ca730c499e608f9213cc9795e26c6b4a38f324652c908bb0f324641c468f2618eb0d121a24e2ecb194f14f47d171866696e27e4b4928de925091584ada4e1263bc4f8b72069995103c96530c574b292d25648cc72424bc2dc978cb27427653c9790f1a41c8cb2450136c51c3e84d93324248ccd0cb13a26c4a8d10d10b559c7d15b28e1f43c9862dc22ee49612925448699aa784983d22e254dc97113a1223e8c8871246544ad9552c24349099a35236c1c448971334b511f0468a2449532dd3b33c5948f903126484ad92329e58c47ca789d2465b8c712112f29c6694730c508619b62ecf5) (br 164 (br 121 (k 7 12 0x21e4c46d90d0d30da1dc4b8af30c518454af0974c45196e13112a2bcb09651a4c48892ec34c5d87d1224c4d109319e344618a109316324e312d29151246184f89311236cc48d222a4f424c67912176348d1186de9221a236c296688498c31ac0fe434cb13e53c689b634b525a8579311ae28c488c316a49c2550f15143451ce491f45ccd) (br 103 (k 7 14 0xc490f23647c46cc492a25e46ca88392d4288779031b61449e8838721ae46c892e220636c8b8c33344a9221ea176308579222d44bc7a91b224d113a0c32441967a97112226c9d19a22e58c8d91f15e2544886586f0452bc9d29c19c8083389527a668892dc79) (br 109 (k 8 17 0x35c578938972662bd651964f434c5788b9270ce5392b13625449ccb09d96324e35cb713632c579424e85793d26632c8589310b1864346593d26624c959425a84ecb51a632c2844995e30cd113314e404578509a2254248c70b2266146288a122432c27c9d895202688d7095124638590af14244b523e86586911e34c508d890113e518491a213642cba85513a2846884f8972c24f4ba89229c4485391532cb515719649c6b89790f196808448658b5112645150929e95e4889d90114624c818cb15e3626e42bc690fa29e6592216429cb518e14e19631ca8a165085789f28e43c9d88793b2449b84893b25651c950af06921e48aea21e8597d13a68a623d4594868951224dc9890325e4aca893d26643ccd) (k 7 15 0xb196523e0b22348307f15e27c4492f35c498b194b4ec35c4ea4e3ac21c279731265a8698791262c656c4997647ccd1ea10151c7a8af9832ca3065950116356c34424891202438488492ce344791eaa58c189d2b6344c38b529643c1cd571763d52f19a6180ce624912b6b18bb0b228c1643497d4c43e8b393d12228cba9512d41762d43287a8d329628c498f21649f27421c249a211529649c4b92d1760d64e8b530c29661887936988f52dd0b)))) (k 8 17 0x1a248c9684116a28426c5d8cd48449d610c724e35c1e9b51632025d4858bb29a5a8a38bb1232425aac23ac4a8cd1ea8b83b8631a21e45187d19a2444a8668d11265a85089512627c90976798488cd2a24947a89089116a5447aa1624c57851c9f86391749c49973584a896512127627ca89a2255150a70d727625c1e9512dc658d1122809b623e45c7a92112125448848ca786722e47c5d8f52443e9a22463cc97845a0224c669652a219d484b092e0ae42c9796529cb533c51c8595d2a21a432c8d922234758f310b1ea6e4a888d1232365848699e12632cf333541)))))
(br 128
(br 68 (br 86 (k 7 14 0x5645b90b19e07e4e4ac8cb1ee4b83d8931e632cb51462064bc368950d336c798e61ce33c8b91f08f1b63cd1327621e4547b91f19e22a254c395b14689834c9709312e2d4734dc22e5b85325e064498b523c79ab22fa4ecb09591e639cca8cb272196368d25785654f2fe23c85937139196738731e6938eb) (k 8 18 0x498ce87a56c6b8770d702624c35ca71363d92f09b12e32c63a1618e2bc0e99508a35c3b85790d0ee15e3dc4b8eb292639391965b89339c2bc698931967988190d25e44c438a716512e2b2868868971dcaf18e67845c578db0af0e636c438b539cc71030e63cc6daa64341ae29cdb09b0e6296939ce2ba504a890b14e15c398a896a0b737a16a929b86386382d2d42d87354c49cba96509b2265d4b29a66550d1f4674b28e70da29c9d9bd05514e1286d8a702909e15e534d32a635cb707a3949ca42348738db244a108f22a26ca791324e25c2a92f2163cc4bc4dc9718e22c4799e07b1b623caf13e4349111a68895)) (br 80 (k 8 17 0xe518e1366d9650c73dc2dca710d2f254c9b92229635c6584f8cb42c7985b92f13a35ca9ae636c958b221e45c898b98ca8632b4538a78ad26225d9930c2bacc85791334cb712715e14f15acc89e1a4e70c321e27ca393612358c4b90f29a544898598b516e98859922a983484fa9e26c44c598b7342244858f334d3709b15e21647cc30b994f13643c6d98e4342bc6d97118665a6215e4c4939371375e4915247909591322a4842a94d30c4a8a88d329a32c5447d1b612f534a097d1ce32c694343c8a092b24e0fc0841d92716544c49d2330c5e4af97d2ca1fc538f728e4fc918b295d44cdb12134e49ce701f95e27c5388b9210ce1bc5182e921322534b289f24e738723e98e1a724e639530a5a8219648afa24e54d651271e4a88596f539) (br 72 (k 8 22 0x4d87707a1fc0a93907213e919891ae22e27cf30a234c30c6b99e19e30c6b9ce1a61ce25cb30f232c6b89b0cf28e1dc7b90b1e639c698d703925c1e46993647aa60a2564698d716129e26c3b8ac9174e4c34342bc698538d31363ca6e23e45c7b8cf09d88f32c9788781551722a43c7909222e5649796724e1250d30c1e4cf2bc798698cb09726e5244799e5a9a225449c968539230cb1274b4f31ee39d410f325e49c9191716a39c511032c202486865a161bc50421ccb39c4ec878f729e35c578512626da921e639c5a8d312a3c93a0f226c36c4911e254454ab88ba1e3dc798538e50da23cc312a35caf1231b634c7b9a727e434be93734469) (k 8 17 0x8f0b29384da1625c0e46987312e164f30498e631c144ae82f0e224c4b95e23ccf0d30532bc4d9531d630c1fc938cb12e22c4d98e0c726e45c4b95e54c8f0eb1b92163cc0eac215e31c208720a4328311443895a15e4dc24cb88ca15e1c92a18649c978eb16a23456cb892f2a61963cc859a5276b08478f31363ac5d4d39371e6585272d4574a988b1e62dc9388f12e3ac595644ab2a27413a16c2742109513a288c216a2dc4a8c723ed49a110d2c229269ca988f13a595bd4e4ca8a48612162546d8c30e4544a986521a2a659447a722745911a3e8ae8671a622c23c9705712648c30c8a98e5f4af1e6186594b993f23e3ac6584b8c727e186938eb65442c11eb094b2a66188989b18652c659b63cc36c27ccb23e52c31c61aba26e34c54cc31272ae47c5b89731d21155592b469))))
(br 104
(br 109 (br 78 (k 7 14 0x115115484b894b24e11e25c4397114b33ca388aae6285312ca22e30cf51b91ea4856906193b4541f461a4e0b6308511ea0f65a8af09d9a70de5789b99b49c2d49785990b54c619714c47a8f2a4845d3b0b516645d131613129381c8b328e41cc312f24e30c839ea2b539) (k 8 19 0x9c8f32c659d130cf2b287867a1619a2bc42cad3dc30d0710f19e30c9889320e34c669332162626c48b8930fa2251515b2864f4b193125e48491819a0e33c85aa64784d8b487927c3346992329e49c329ee56421e49d492ae32d0b14933c54c939571a6256cb83d8730ca2544312656c4ac6697f2c249c9093113e43cac9ee0e21ec5a88b8936dc1128792157426c2ca2a678a12bc524219631a651c34c909512625a95b10f1a619447a162aa2d4b188f11a52ccf1425b84d83912e164164930cf1ee42c18c9310f22e22e6790b0cf1ee42c79124910930b24682c94259850c5a83b1a41085912619a909b53424f4679792a211333c6690b27aac9652b53713b37a134b484999a1e4ac849c9789f2165cc67ad219eaca621264bcac89f4e43dc8a99d25e2264543dc9f25e30d712fa2162664e46190b13e65af22a242c61ab248842c890d249c9993928434c508b72350d)) (br 121 (k 8 18 0x5722e3bc1a444a1e24ea4822cac8d343c9c9232b65449091e21e23d5315f12a26c5056924e4c42d4938a1262a48898ef12e498349868d86689313e30c98a1a1ea4c46696b1122ec2cc3c8cb11215c15cb744c4986994945c2ecb493b0972c64ed510e516a25c9f8570e689aa6121142254890f252444c5a8a496e2b4599260d261a368f88f87323632c4990d4cc2845b8ad1a60ce504a88e50792cc4589396a2b46985d8d324c226a08a8a622b22242ed510f243c3353162c2d43f9572a23947a8d3524b74dc43ca59871a611e484958652265baa616a3350d42c26c1c8b311e46c23624c9b07227c950b22b4224c19610894849c90d2365a99e1863d43d4572be49c998679232ae25c9391724247cb31272d449c8f8cf15a24e5a8c490d0a29c9691e49d) (br 103 (br 68 (k 6 13 0x4b8732c654c9c8c70732a6484a883b13631c1cc338925d8918832a624c2f89b89219cb708f0e646c25cb190f0ae5248d9392bc9111a0e64dc8d95d0ca0ae46c9c92208a15c9721623cb5) (br 44 (k 6 11 0x50c44c919071f48a88ba1a5f44e4791310a24e42a6154971862ec47ab25688684e8f24541f5390c994b17660cb190f2724355944cb5) (k 8 17 0x5845a90d08f25e11ed49220bb41c2bc7323e43c478c73d4ac8ad09311f2d2ae94b21a16a274a489b42c46d2311f18618c4d8af29618e4b88f1392961fc3983992622c4796a0930a69b93909716e6389b2555908f13625c6584d92f12e45c9c95e27244c4796a2a88b8988351361945b27624c5748a87b19627632d1311e4e43596a25c15c3d891917242524b1a364e42544d93a5792227e26c4a89118e27231ca58912a6564b33d47905d13723e4bc8797d2369888d8c32cc9d8b51172c61bcaf11723e16c5993b16e2d461057a622d4511632825a4979ea1ea15e4851715a13a2cc1548b95a2d43d44889516aa487228626ca58f513a4543d521292288f225e32cc493b1911444bda91133524a8b512f17319645c8fa264ec3988f24441ca98bb3122cc3992f11e31cf54e449))) (br 97 (k 7 16 0x55cb282a9615242c8b08910b2ac8b091b0955242c8b2a72a381f46393b19a9c9752361e43348da9258453cb0a428a83c94116101d9ea4e8668b71611225d8d2a48a08595653d1590f2142254aca921425c4aca722924e57d17d17d524b49710b21e49d47c46c8a91f18e2c649c584899534547a863a3e9c86395321aaca46122124698e507919a2cc06cb29230e612a23c792842421e4e891f0caac97d0925698e0f52d231c791422b49d0b24350b) (k 8 18 0x1631ea2bc9e95919a29e55cac92634c3d46689511325e2546691216431c898f526e2b491892a087a9790935a4ac9131792f65d444d694f52127216634c2246689b292564a791315ea0889a422ca2853907b28225c2bc93863126334b523c2d50d059a4e306b19412428d9ee24e14225449dbd1f48d9630c73345a418a821635a4bca4215e434a78792c258d3945425c4a8af13944c7a89e9494dd1f07d13e2847a94914926c2543e8f519447c7a8458458f50f24f91f44c27c4d92720e918ac88f9ea2b4d30ad19a26c24966638598639231161dc5989326c7a91e24e24e2ec49d89284468cd4350b)))))
(br 156 (k 6 13 0x171282644be8a798334a5f4899416a448c9397120e54d5b1ea47c1f48f8911ee3cc7a95311e698db17923e5cc9388a99d2c2176919861ee47c939ce27656c8f91515b22a2c6ce92723e225bd1f47a8a191736cc7) (br 68 (k 6 15 0x1261e642c8b91b0af07a1b4338a32366b96e2363cc739762c62ec8585791509e0fc478970ce1cc518e516a2ece71130d729c7a8b18af1ae42cf736cc7) (k 8 17 0x11523e254504699633dc5a98e23c8d84f81e8bb0c22543185db7a16e5e4b18bb27c6545d91f2d4c70ad2f64e84fcbd8af16a9ea366187b88f13e20e6389691f27e2ecb1823cc793e5ec9fac20e64e986858418bb1ea1060ec3396e35c2365d84e8c74548f986738579530ee2a64f83b89f0fe0ccbb12611e5b8358e52d4f313f0761fc989432f61cc5389f12603613a4bc9e96a1cd0b0a716e4ec579311ae49cf736c254c992706b58cb889314e27c3cc9689322e5c51f06926223c58d534548585b8db2163cc8d8a79370c344d951ea6985b93108b9ce15498a3e36c34c9883920e8587a9711b65398e1ea1a44f8859b60ce4b49896e29c26c6d86da263d4d311721640c54d1509f11354c2c644c9892a8d9e6618898b732a2169886191746d715a479))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).2 (Nat.shiftLeft 1 58)).1 (Nat.shiftLeft 1 115), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).2 (Nat.shiftLeft 1 58)).2) :=
(br 128
(br 86 (k 6 14 0x17632c938e521647d59082144678978bb1d6244a90912b225e254af13123e26ccf36459ca89171362bc3948b8ae15e1761dc4d8ae678eb1b62dd370a32b23ac728cf1523648f) (k 8 20 0x579671462546b86911f2765448a8af30c124349960de1fc4f8b31ca26c6baa63a4448579172ce49c488a79672c636c5192729615e5245192a29e8a98632c348894342dc2bc65a1a54c8f14b24e4f4c48af12f21649c449ae2dc478e91b62cd370490ee26c388b328a29c9d8af18615e29c690490af166124510671a5490f22e211e2bc5b8d6a2a3942ecd6b523488b86d17635c598cb51432c9106915e1b65b86da560922cc578b726c2ec774e4a10711460ee5b8411b60d72dc209964484bc9392b2bc3c93d10321a519b24e8cf0891ca244458798a127a5796712f27a1ca4bc5d1466b8aa9952ca58448d8126229e4c5372e225ea289113d25e2bc439ae6789d11e36c3dc8689d1ae28c3ac4b9270de47c6796623ccb08f22a4345d83493d11e2748692f2166b96e54959))
(br 116
(br 92 (k 7 16 0x13e19c4b8490af5641c9652a246c2bc258b714e26c488830b218c3690309115ea899a30c5445689091b15a4c4cf206638548911de29c3344892b2aa584b885f2a2988c313149c29c4f8c70c614ead8618a72c20a5652660e22846189314e8da062b2292ad91f18623e56c71256594524a10ef2ce5643195b0aa27c174b295b092154a1256b0a2e42cd9) (k 8 16 0x31c908cf11e24e24c81aaa41c4ecb08932922361fc81a62958b896124223c0d490a2e16483a7211e46c2c88a85930c9b9462421fc9b97120e42c4796e15e4c44793929c488678a702a2243e8249272b651c8f8cf19a2cc658658cf105311210af9154c43e889242938b72722cc678c22f232c6c91b19a4895226e1fc6394f12636c618b71660c72665786913915e24cc316e338818ae87d28e224a913b2dc598c30c728e14c8391e18e36c4d8b316e32c6188f12119630c63ac6a98288c7086184658c322e2c245c658c349d1b20c3dc448d91964f8398b30aa15c912842241a4ac9311271428d9172bc3085091b2463dc9395922e4d91f097049a366a48395922e5799e2b22bc5098623630c6d8d9244ad))
(br 144 (br 92 (k 8 19 0x31c5d8650bb53c57c3c82f0ae268328aaa9e5349d0cd14e33c890eb0ca4c4554799ea8d90709f8bb262548cd24e2cc2242098e858328552f20aa20c388791125e4ae8a912e2ec24a9e15222479a7658c8d8f50ef055224cd4cc24c5989120e3d4618cd18e1376a4488350ca3d483b4221641c5d9631ea30c574cd18e1d66546694d1332163355524a3d5992fa46d7115f08f2d655c27c5dafea79312c64dc2eca9859106244a58cd42c29cbf8a7b324dc6649b93e54d0756551) (k 8 17 0x2c61d608cc495546c819150f51069c88b87314640c9f21638a3ac8a93124e59c518b72ec31c604b08ca1ec4e93713713a108412361761767b9332767a9963cc2ec9b84113a46c9899e11e31c47d552163cc54c498cf14e4cc47a726687a85d8cf0cb47c7ba6e15e1851b19a488a79271b63346387a89f1961ea5da7a24e334638538cb16e2ec63b528a8418f32741e64ed5127a04a3948a812b12bc8a92246184e8f724e584839532061872965848198e54c54d632fa4ed154e4a1)) (br 108 (br 168 (k 8 15 0x14e1b46389b92f0ca5d84fc9bab22aa4c43192b4bcb90b919e244ad0a1122122518678a71365d8a592f17525e369721ae4f43b9312b440c3cc4995f2066693f19e4585792b0b920652cc315a2062b45da8a0ad3dc95a6263857cc30ce35c318af10e28a0e4a98931c4569312551b0bb15e48c9585792a0a24eca58d72564e8f72b233c1e4a793b2b2236144872e50d0a113e176334b915a13e2b47b8b94ad0b15910e2b4334b90a314e30a6189d1222b4334b946d1f) (br 172 (k 8 16 0x9392312735c2ec9392323e568cd18619a2b49d91f2e4454549231761cc8191f21a33c6b89390d2065c8638bb33466caf1444544543983526e254a318645c4cc4789518e45caf1272622243292318e0ca3bcb293640c52c3c83527c8f97209249c49d0b13b1165c51723e2ce22c454af2ec27c4544b87926ccf16124e454d70972164bc358792e4ad1c435c4189316329649c32af24cc8591f049a2e47c8589f1362bccf22a22c3bc548b925e28cbb1792066186789b17622c3b8a722a28c6199a39491) (br 156 (k 7 16 0x12b24e48c8f9151ee172668a28c318e6c4be97912222a818e524e2e4868869150522e4bc8dc8bc8af10e8a8a315a2e48194b21a28b025085c89b3024ac26c3d8b959c29e5c89b10e28c6ba5e1862741944d92b2e4711ee14e4345d8ad0ca47c6191502408abc9651172921145e43898e8a99ab885c8c31ae48c9d8a32664ac53c9f869302244b188f33561) (br 164 (k 8 18 0xbb11b266d890d02caf23dcba9332caa288b92b2061648d8d186b5e4cd11b2ca186254268bb18ebc92b24e47c869616244ac36849352254b88669795144484d684684c08a71365c88183b9421cc678a90518e6434454418772a43297622e1ac958591861dc4d8a71526683394521645cb091f18909a6843685d302195792e49104a84a95f35c7289b2844889e81512a1b41cc47895334729860a31365d8e50cd13628c8a8439523956131c610550af25e26c359a12ec5c82b8550ca33c4e8d098125626c5e4650aa5c922288a58a919a51426d1b2561728f89395f30240cab94722a42c24ca193623e4bca389f3323dc85a56d08478c705d2963cc2484d9462966394225e284ba95b20653c9594721647cb914531) (k 8 18 0x46c5194f24647c868911362b612a8690323e9789792729e42c4f90d0a326d4b09f12a40cb0a7a25e1744f48a90d2bc4888709128ca90af32a5c4ab89120642c8f89b92f146254aaa9e5684582495e2443085111e2b48f99e0f723628cae93d24e454af17624646c818cf13b50cb887b8af0ce4f4438a322a509366389792b26e3bc4a94f1bd27a4bc3784a9714549190b10b26c254a31cc53c18caf8e226c4b8a30832565498e0720dc7b8958ba68cb095515328a584a793713622c284d485914e5488f12a31d152bccd09b2060e61848192a47c53c9191f4f419c35a5e52c66c4983989518e8d89e92f12a6852323e6686930c4fc5547785f17913650a3640c5e47789b18e53c9594713f42c53d1f33449ca78ad20651c9590b52cb9))))) (k 7 12 0x9f92f25656c1e49192f152838a88b8a561e4bc94725e868979472669385d8a947c6686395919a60459c66925181284acaca224b0a2e0cda46ac91f25e19e31c4891f2166685d92729633433c7786d18e334a8a3617624449d4f15126d0d5e531)))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).2 (Nat.shiftLeft 1 58)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).2 (Nat.shiftLeft 1 58)).2 (Nat.shiftLeft 1 115)) :=
(br 109
(br 116 (k 7 18 0xae2cc55c4d8b711526256cd8943131286a99172c228254490953224488652bccf0d215e202a98a330c25425c33861112538791232421e49886133cc70b30e62dc4048983f9132165b87d1366982bc808610da28ca7126584a998615e639420fa17c3989114e18c5643589314e49d172a609122a4bc29e244b28972b278a2e4cc9295e2021226587f2e624c9d93344c4799e24e2242b61ec4a8890fa45caf33c40ca731ca9) (br 104 (k 7 16 0x1e4ac8ac93e52454c9b92f13e24d2b0a95c44ad0d2020aa49c6690d13f0de1c43f88091e4ba2e19649c899010c21ee23c4b89b1524ea1e21e1ea1ea5e4792625249d1171ee21ca933c28c22c519ea34c4d8cd0f50f22a48ba6e23c524839232a64c4858d324210e2a4653dc2a4cf0a94048696e0ae0f224c4589f44c33c899272cc5b89b11e56815a8b8b74041a4244349593c4be90d42cc3) (br 128 (br 84 (k 8 16 0x5c4bc9412c629c8b89894f16721e9788922e3988996314e2243024c4730f2569874dc45c40c879154ec9093112f3cca785391711253c7b3c45149d84885d3c47b96623c22c799131ee5244796e13a45443cf104319e3dc87a9e29e4fc91a6222e4cd4514f13b0c658445a1e3dc8b92215e43c8a89119e14727666d0f2864c4a79331030d64ed17514a9a26658a29431e644c8b88793b10f4bc8b8731172064bc799e26793705b11645c8587f19e54c45c8995e27644c8592f4cc5196e6b92b) (k 8 22 0x2920ee524d899509240c5526228a4bc8993b28e53c6989f21e35c51819c9795e43c51a92618790a21862bc13c4f8a712b1a62c8f74e43c9660a219629c691a62623c829c6916e9c9e22fa2421043990f25c1084b8551e20b47b88a50445d4532a25e54c7991307b2bc5188991728e21c4b90f1ee6589083f87b45c8788bae625c4eca0a266996e44889843caf2dc7b88185388f2bc398a392b0d624c89a1e29a9798622621e244519866b85b95b1332423c54f32c1668b93714e4c48589b07311e29c5790d09115e8b98621629cd707321a514cb5244e41c8511ca31235c4d8a08310be06c3f87d2bc35ca32dc89284ac8cf0cb1ee33c44c33cb3186398579790d29b8458a315e244a10c389514f6245b90322a9b88791e22e4dcb08cb16e23c5149c8b712a1a4d344c728a3224ad)) (br 120 (k 8 16 0x5b8611221e4639311664cca38a306b89133ca88c328e4cd0310f0f21642bd5b1661c4488818d70d630c698b7126a395945c244348b70f25450b0a718653c4d92b04b32220865841136d48590d228e27cf513d1861844185196621630c998f21860ac2989b1a6349220f54ccb295128e1a4618b74e40d232c8b90f1466b89b1ea16e34c8691725643c678f50d727645c698ca99e3d589272579124e8488a321e21e3bc699172cc23c5198e0d31a4638492dc34c668c721a12699a721ae18e34cb72245794213d2965943589343c9990b1ea51c8189e8af276224284448af43c19c4489d15e8b89d89393b15e4dcb70c61061fc57a1e658932066b8879371431e66b93b2621ae1ec7994e2c66149b93d25e48cad92a21e494ad92127a4489d8af26e4c49292f24242c8b9232dc3cca789b93110e29c912cccf06310e246b88659124ec3d45792113e5390f12721e8589184316e1eccf31ca9) (k 8 18 0x9b8ad1121fcac84fa7a4cca989c9173dc1cc8b9332168985c53d0f74cc479ea26e27c478fa0fe29c4f8af24427c348af13b29c2b445c83a728a804831a0e4c44f84f9172bcf72166386593716621c4989b85913a3cc06420863a2aac89e8b30f313a20a625782cc8186b1cc9133c16320c8598e22c4799a15e3cc5687980524a128e51ea09f2e62b4c71e633465a8220e1ea9e903226335890cb1222a623d0b26613e22c578591222b53d13a3cca914315e604be93b2a64cc66a72508c3)))))
(br 121
(br 108
(br 97 (k 8 19 0x25e29cc08910d644c6b8f50f10790d21658912e1ac4899a21e2bc8584d8f52a20ce9392b09d0f24e4b392b0f11c4489611ea8b91f0f10f2245152e429c6983987706e5d84395e508a327c3344783b94219433c43c9392f2b633c8f91325c2c2938858bb2c64fc3ca2e4ac4bd1f27c44c679365c8a334428c45c348cf2266889b09728e0ee11c4b8e635d5314e21e21cc494124e334688d70790ba5ed850af1a68ba361949511712247c1b89721e21c538a31a22ece5) (br 103 (k 8 18 0x4988713e1e223c3d49193e0ae194a291b0572361990f1434c424c8089b1a63d4951de5689783996712246c87a26549762745388593737235cc49712b634c8792315f1a246c3192323e42c548ef151216a28f529e978548f514528e21c538d71de8d8a28f129e8aa9610f272a186713b24c4189f84917658caf91b3bc3685d93912e5d43688f2a5132e461448851172126144489526688f95b1312725844e88917243c2ec3d8cb0ee488b2a028991b09fa260b24ccc9a3643d2f0770e65044499a21e1648d8669e22365549d9391e23889791523e3c4389234049513d13d4c49d90113d4546b89527caf) (k 8 17 0x14f2365d44790b22a43c45c9795e2a42a44a91309513613c569de1724bc4f497aae5443395e21e174972ec5184d91526653ca391722629e3bc989130c62544da1e25c236524a698f0a243c8b94112e23cef2bc5499a2261a64aca590b1741b4548511164ac8b8a889114218c8b9724dc7890b334d707312a1fc5d8cd32c49c8090f2ce0ee20c8793a1ea43c6b95a23c538a908714e26c8a8a911728a13c4a8872bc4f48b94515228cc19ea22e4dc9394514626297a461e24b9760e625c174a894b21e438a891f28a53c8b86724e9789589392f45c49c4b93f10e5851535c224568f525e578792e49f)))
(br 92 (br 144 (k 8 15 0x8589892f47c7a8299a71e24dc97b520a69c9150cf26252ccc82993724e8989f09323e10c69a164543910b19e4dc24c998ef2e65e4508af12736645d151ea126a887214e4cc618cf22e42c42d271311271ea4e84297b721a62845393b2662ec34c8b13a2a46888a88b1a654c858a91a25b8458b727c2ec47cef1a2618d20a922e2dc4992f42c8d84fcab91b2b62a49c9ea8f9331730c325e59caf8ad26258c9c86547c52c9f96342c99af21ea1a68f92f54571) (br 120 (k 7 12 0x25649c53d0f21a45c5791511f22a3484f8a719e4948b91b35c49c878d71124cc1a46989d2a2112939254ec5c4488d32624ec34c5390f1e49305b8d6174498bb2854b10b27221e23e42da90d34e4892a218635c678af2a2a784f91f2162a5310c313a2bd274bc24c8586790b23e34445aca224cd) (br 152 (k 8 15 0x18633c8693f24e51c8790b05d94242c938af0d12168f93a1862164f88590f3455115b14e4544b85b90d21645442c5693f1a6174d721e4988690f19e4953b0b71ae25ea78c4a5650a962be15c6b8678a92a21b4458458b31220e45d9510bb1664e9a22b51f09729a554b08732e26045494b4ec56caf92f23e5cc8689b1662dc1342b87b11624cd72bc50a2621647c598ef03116e2bc238731de1422cc4888b53c42d2b1368a8d108990b16e1645d8a1122598d1544cd) (br 104 (k 7 14 0x10b0f225e46c188970f23d4cf12608646c4984f8b30aa488c31a61c847cb71a62763d4cf22424c448b31a625c668bb19eb286795b22e47c52c6796313a14cad92f0cf25e51c2096518634db71472ca43d49106c48899331831265d8d308b10625e8790d0b31a651c61a2e4e844c5b8cd2c68bacab8a7213b24646d850972ae4988f98612e5981d95719e19c19cf504f8ba55c932ec668d317121643c448cf2dd51) (k 8 18 0x47c4f8ef15228e24c5b90f334328d31ae19e51455cd384a27c5b86517935a27cd745435caf96725e2850d14724e21c2cccd0f50a635c3288693a19a30c2086515e33c8fa2a4888991f22a3347a942108578b711728e49cd709b112244a88b31526688a8bb19e3d433c5994721ea8a963025e47a9132b65746686b893b423348bac210ba229e47c53d631ae51c47d3f29614e0944e84d2661e425c5d96622c778a91a63350f15b26628e59d2525686847c6983f14e244c31ae33457a2eb888691513e21a6b8d319a23e1ae2ed131913022bc5da2e15e30c5d96719e6051519a48847c8722635c66942c48458af15224c5d92f0d715e24c8fa261526686684909f17625cc31c469))))) (br 120 (k 8 18 0x4a8a793b0c235cb09652a2165a90722ca0f256ca393323e33c912741271462ed012445b9a22caa285989b116344b39432b6584998cf2a26682bcd727649c35c2dc28a024f8631a2176494a10bb254714498a8a3e33ccd16528a52c5184a9173341f4a28cf19a254af15b26648c92921136284498cf13e4048689d2ed3922415e6981fc9e92a18c3986d21a6588b12210e2bcb30af1466184c49789b27a358951465d8698a30f230c4889c91f142598979452365d9313442dc688ada624bc448d724e0bb1124a8cf15e1a22ec508912cd0f0931652c68fa2e66a9210e19c2e89711211629c4488788a2cc43ace46c53c9885b14f2624389d4bc4552111f28648c47c53889254879962421743287d25e29c52ca786523e43ccb2446884482d11e0fe404cb14e24459a4e29214f22c9510e13e518929312ae8693710145c8d86787f14e24c4052f2ca274af35ca9) (br 104 (k 8 19 0x4044493912121e44cf529223e2749e9511de988b389ca2e15c99a461a62544e90d25c2267792623e24c32c8989d4c457c99843895224859493d44d99e29258c8b8ef19a49c1645d8691210827a91347c678808878a3136285791272164c4958795243d49387f22626c3d4669272ec67a362b9390932624843c86b0be21c4d92735e11b126668591ca4e454901504254669a6478a494126e1a64391b0d226e1dc188692364c47a9523288085527226c3c9312f28696e0972748589319a2dc678878b710d33c5f51f4e40ec6788f2721954911b11e24c23c49a162ec2dc3b90d2ca21c4799e4044e9525987a8611421043bc878cf2b64345193f57c418868a108223c5146790128254c86abe19e418b219e2dc46c8f95357c28cc48b72e233d390823c8690610ca1a48b8730d328e4f4b08eda2e0e68d9392ec23c9783988f45d0119e42d4930c28c4389119e0e62ec8d89322e1a44388f13e49c5b95226cad) (k 8 17 0x274698f519a2263028a92726622656cab8cd1ea4ec93933584a9a7226247c478650fa4dc4ccf51221cc0e632c2749f92f2bd3110b11b0ca898898c24ec8a922678478b316e19e45cc4a366695200624c4189b14635c5383489f30c27c278a71462ecb30f20de22648435c8f93e5b8908ca86927d8922445c6b8af24e18622c2565789113644c978cb276869534e454c4e90d17632c89284678938af2f230cad0731222f225497847d7b2c655c731311312264e52f4349095e16e0acaf88f0e627c54c9891f22e27c939212444e8bc8731312744790d04111e5f49d93f23e62c67873484af32c1428988710d28c2625143999e24c4a92f2bcd72a501)))))
(br 103
(br 133
(br 108 (k 8 20 0x13f22a53c9990f23e52c8b8e908720c4792f12f0c712e8993a0e629e1c51525e22a1ed0f10644c15c6887b2449b0c72a4a08cb14f22e55cb380dc39933262898ce24445821cb915219c9f12e2263d432843116254a19010a223c2a936334699761a254c698591531312b2544389ea0e219cd71364a844c2887311e19cd1152438898870f522e404488a925ccb13e0d621c3c88f22e27c4b8a91a65c84b88f90e0d621c3c97222645c2e41cb167a89f90f09512e0a87926cc72b445c1e49713f10e2744789b3446b84ba1a34c50cb393f22a05e8798e08623c45c4389527c698672ecc3) (k 8 19 0x31cc08972963344e84e88b29e9088b88913a20c7b90f116244a48b734458cbf87d24226620cb73c42b5011d22661cc4b8670cd1ae29c8b18e548879372aa31c5d8598c7176618d709719a18e35c668f12a430c458cd12274a765e426c6b8e9186a48ee0aa34c2b4bb13a1222749f85d879112638d344c7484f8a909f1e2638b99312264842748715a5d84884f8bb1a6a78410a92b456498951292aa92e04d16643a1e5c88394f1a625c2b4cca625243e81e44e972292be9a2514808e930c2443c4988b32e4548e93351f0ad2e256ca285513a17623c5b85f13e1f44fd0109513e15c5b90d266688970a293326e5495a2751318635ccb0911761c4448b71411e21644e9491792b2598b73442745c51f2662b29189fa5e2c2564a4831c4587956448aa2689722b4f5))
(br 139
(br 92 (br 144 (k 7 13 0x1372b612e4fc668af15d2f68f9815e465cdf8c32ee59c734d79a5584bc91f4544bc4e95520619a4ec5e48391f565156e424c7789714f6641049d83317b34ea7a3e4e431c5795d2f64fc9784596339e64cbe93f12e59c4fc390792751f5e571) (br 104 (k 5 11 0x1792ca4e4448251ea4fc8785d86712646c9f8498b71e54b0bb21e4fc8da5e02893a16eb1a724fd13) (k 8 16 0x418978ca2b4334a78793024bcb0a9218925e4e8b09b212f2745685d12f15a6c8aa564564c089b31241c56961455390550ca56453c56b2228eb082a9992360ef11625c650aab09b2454e91a52ba514ad97921a1222b489ac260447cb38af25e15e44c49af233453c569b204a4e84e9471b25649122a39a0945e448a2651d614e4364b196531644c5959d36a49427cce979272ac8ac8392cac889b22a748e215e194ae94d29e58c5d8a78cd35c4185394b1ea3354714919a4bc51c4199d17629ca29812923285d9713d51f0cd21a13e644c28833a4978a597f1a60f23a56328e46d491072ce515392c21065c4a389f3122f65c4a585d9af1ae0d60c497ae232b3a35e26c4fb22ae8a488194b58cbb9812c292aca24a47cd48cd28e0a24bd392c20e4891431221fc4f8a38498a62443f9d20fe51cc88e952c6ba2a11f27297961274f1))) (br 104 (k 7 14 0x898c30f724424c4188f0ee32c87949055226094879124e82e90f1264d83c93f1ee46c9e8514791365d4788f509123630c4f8f75249d2cc0cc5d8930f72441e4c31365687a8590be1f4b713f27a0ac4e8c71760b327a4887d5d4a9) (br 78 (k 5 13 0x16e25e2245d8b7302a49390350a214c398970f2584448711e21124f4bc981272584a094e6c8a9) (br 102 (k 7 13 0x13906d4b28c72bc31c9c8a4a1e1646b94e1de4d912244ac9e21121e44ec7128214430c6b8910b21843593b29c31ca93645046c8a70e20f253c388c33c41dc3093b15225c38a8e28e2dc2895926e46c549211645989b8f1244e9) (k 8 16 0xe235ca793b2263d43d45798e23c8d85d86b22a35c43c779224e56107717618e1843185919d27a3d49f89e898638ac9713d46b16725541059a6e19420c2a8490121e44a93b0c627c0f257a6e6c88f07b09b86f12625c950c63988f225010b193f0b21e48a84118e579210c226c6189d92246ce917127205a4e48684115a4dd591632823dc5d84f8bb18e8f93916e3e8599371ee4e49109b939484ac812a43d3721a809652723dc7d1370923dc9e9032453b2360ce2545d89f25e244254d91412ae59c9da02a281b4b0a420c41b45d8d92ea145450f71d231c410e91b24042825e465073179144d95145050d18e5785d8f729621a624c0a7223c749591f4364978399012722cd4524a48a2609e0ac3093d2925842b4a285796150444c2785d1cc9106d15e27e4bcb18954349b8b711e8084996525e46c3b9031032bc5145d8af2dcf135ca9)))))
(br 145
(br 128 (k 6 14 0x12632c410e62ba5049b90d4c42ecb084995e4349fa261962ec598730f14542bc658ca488ac8551222245b8b30ae0af2a45997613e2449b0b315261c364f727e30d5320623cad10d0ce13e2b4339862a47b93b27e22cd1) (br 116 (k 6 16 0x14cb18b312a5c43347f16129e564788912e24e53318e3dc0e6224308791b227661c3c8cd12a1dc5b9362cc4f8a931c564988a91662dcf744c1cc5699312a272ac94f2aa2a426d331ee23e2a4cd41c33456861ac632d1b) (br 120 (k 8 17 0x5c8d119a1b2454455451ea4c57b2064cc8d85494f2744549b8a79b532e30ca293b2ce0f24bd6514e47d3f2062c25053327c4f4ac85c94f3128f8438b31062444eaae34e55c4794e15e15223d4f1de6389995927a2742c8bb1591062989128a255151671671e445495434334598a91224f4778c30ce8dac620e28a2447aa5e17623c498a7072244cd24214e2bc6389507712a3449f0af19a5d83b88327a3344a8ba1a2659b22063645389119a4847790d12a3445b84f907242344869864555915920e1044bc0892208214c8d9072e4a95c42bc639210af14e47c5d8890892547a88b334244d113a0f231c489572c621cb095b2422749289540d39) (br 104 (k 7 12 0x13926e2ce4dc65ac62ca2b45493b1b22dcf727e0aa2ec4d89d1521768f89f0830ca2a44f93f4ecc715917222c484f50c31213d57b12f12a9989098e2722dcf741c24c4e8a916716326e8987931c20d3f2668685443c9362dc3e8cb1862e51b) (br 144 (k 7 13 0x26e31cc089d2362b29889895927632d131132ae4ec988732364889c98127a6688991b22a276454818f50e48380a55b15220ebc8ab9391765e4d496327640d152a2ac8cc9672b65544e9792623d440c5d89d3021347a91b2f2619135c4b9) (k 8 16 0x2e217698939282184504308a79432ecc709b3bc31c579410c24ed1512240c18e24481a628d84a93d1ee434ac9152725842c24c4bb1264fc7ba2626e46c399222866395230c5643dca993718e46caf0ba244244a71526689c89c94e2a49d0cd2ce4fc9791f2c644c47d151592ce44c458cd18e47c4e8ac903166275570531de40cab91f4547114e12f1761acb19135446687790327429cb395723e8a92220631c55c9991f33a40c669550c313e26c56ae24888988f97930248a7217624c568ab8ba06618c2e8590da22c650c708a224568818ca3884e8ad13e48aa20ca3343351526e5442ec77a2622655c8189326e54471236b09b214e2b4ac8568b9a268f89b11327414c4d90d25e46d790818cd47ca7897913555514c4b9))))))
(br 128 (k 7 15 0x435310426e4b88498b71762cc989715143424c4b8a1e364818a79850e61f4b289111e54d3927e8988187905995eab93947c4c4b8a422065449f8931662dc564b287927ea993705494b2ae2cd3713954c61a1e2a22445989b88f2a630d571512a681a3e2a65f48188f1869095a2423c48690f13711243c3c8a92724351327e3dcd1) (br 116 (k 6 9 0x712625444c4598af5f44f8b294754c365370b919a2443bc598552a21b2544ad4c51b0ad1724844f94b1ee30d07) (br 144 (k 7 15 0x1592a25c8b711e3447889d19a2f6564bb18634c3447b8d33d40ce61492ae217624a614a5ae2ac89297f12e4e4a1869d712a6a7931274544cc9a72a6684891392ba54c66933262564f11752a629e2753328224466952818bc8ad0a2624b889b0ee2bc818f11792a51b) (br 104 (k 7 16 0x26c9f9510f127a194869862b250c4a8ad1361ed311731dcb282f9712fa2dc568791521523b87890f1526c8988f71764345cd7f28e43d4546ca785fd1b28e4fc18444879152b284e89b1524fc0cc9323621e4cc8d8a90772824d976176619b2899071531665c44e9c527241c2ec838b34cc6195704e88f16e2f8b30ad1b251d131868da3e13a1ec4884885d26c1ec971662dc27e625392b22cc5ba2647cf5) (br 120 (k 7 15 0x27c2c89121a2bc388891762dc5ec398bb16e2242bd0333436424c9994513a1f4aca922b29b93115915926e6c86c9592862750321a369720b95643d9451894c4a90b91a12a29888919a40c2e4488af13f0e22449993e2dcf549421c3c89105f12221ca715e12229c7a8af2742bc489252a44a8cd07a93327c488539031226685b8bb15e4e8a941d1f0a91725446184e8b72a247c9e90f4c51b) (k 8 17 0x2922748d88d8e243424c3384d9761845391f2b240c288ef13a21e126578cd0f6548ab9132a65148f91b069af653cbb20656a6211b0671265d88d8c323e564cd1c44f48f8ad2b225c8795340c4e88f8bb27d5103d8c311e26c77af23d44e85487719a274a8a6e2623bc6683d8951765789d09d12a61a36a088989f0a6292a394f1362b48785789290f10344c6529e26c9d15515a44c9291b21e26c59aa221a44c7791f2060c63bc4f8879362b4912920c62ec569131de26c40c568ef46c8689f05d15a51c564a395287a6215a12246c932b24c4a78aa93106747c9f544d90ad15913e134af0cd1e49f89d0ef15221e27c8f8a93641e41493a5642a424c4da265743e903644910a72a62aa53c5389d2b2318a38a709d41cbe8aca1e35e244be95344c9f08714e55c8194929e2fa3d51f2cd514e4b9)))))))))
(br 97
(br 133
(br 116 (k 4 11 0x10727e26c3f8399422b49f16628c72895) (br 108 (k 7 14 0x19cb090d11e13e43463838ace21e35d2f226508cd12e28e13c1b44ea4e5449f88717610e4342192e21e50cb58652ae4ac5d91331c6b84fd171ae1ae4348b86b8d69784e8d113e438688591361ea31c8f92722a4f8971e48991e22e31c8f8971272c65458302f0a6154318872a24892b09f11331c489a110e508ba5c819c9f92b13e394c725e25ca3) (k 8 16 0x28c2c649d0d13a508790f50d227645c878b32442ec6996522a27452c8a90721e49c590b31843e83089228ca13c45c4a58a8957296394639662dc244438950bb1a6254ba8e50621fc3c96e349a2a483c8bb07919ab085921a2442499928a17624c838638bb25e2760e412aca544cd3c5590d310627c488488f22ca49c8bace274594698c72b217631c544a496e8a84889d49d4b1651ea2844890d4bc5e4a88ad23e16e2b47f17624c154438f12446986388f10e4e9a213a13a13a34a761762b4ac92f47c4fc3e95108634ccd9421a24ec699269888f8d1142554684929071c441cb710712e0fa24cbb296a8862cada2e56434ca1126bc915484b9)))
(br 145 (br 139 (k 7 14 0x3c4ac8af1390ad272ac89519a1d631c4ac8d99a74a2a14e4e42ed130f2142748389673023455919a2ce2ce27c53a72176504538af56474af20a7256284b915e3351514f1421e2564af1caad9b22364844ac4ec488a119a538d93a458474891332aca7a28a6445c8bf96744c284668913a42b42eccc9222bc4a98119a3455947c1d2344ac9e22542ec625212264f49d15943501) (br 157 (k 6 17 0x47c8193f2fa19ab09d2564988910912065c94521a538f105c8931d68f9311e24f49d0a70d60d69f89322653c2b22e51347cd91671b23a4ac83589f2b27890d23e53d01) (br 166 (k 6 12 0x13a18e5c9590ac92f31e83aa21222848d8bb1a22753d1131131d66893120614224ca99d28f85393125e2bcad9632a227e5c4978e546c4fc9795140c27c4e8a747cd91392b225e4e48995347d01) (k 8 15 0x8a829c5090731c32953236244e909f1264e44e4cd3c447c1fcc711f2265d9722b244c8d84991347c9e9a22565c49f8cd1a22e44fc4f92b1ca638538a147cd90ad0ad4bc6891f4043c48687d1ca1765b8328731132e48a8d12023a51f0ad13a1043f8611a20c23453f2423c4c70af1424e48f8d11727785c93915e46c6dcab91f15e28c8d94e838839512021ea4f48f9a211f0f268af228446c65877a2a55c8091f18e74863874a3e18e19ca11ea5c88689f08094e564518bb49c7291f1723444fc2bc51ab250c338e531cd965447c3c93927a3a45843392f2866c88fa0222a1e48f8d11270ce4bca190136431ce91151423645391f2e4211391763449893d0a73648f8748f121a2729784e93947d011a444c5c90d20628a4c4688b92028f93f11f1a22e4ef1391d21e48da0eb886c8c70ef16631cb915a1b24349e9a24055957c87)))) (br 128 (k 7 18 0xcb14e14e2187b1660d64f4438bb166a48791893c423c9793d0f20ce1a41292b27a1e4a73645b84a94929635c978338b19761cc1ccd312110e3a4398b313e579e214e2bcdd96310e32c5b8699630a7244398ba29ac88698af0bb1a6cf92a4550d1631452922263a4d914e5793d23c4842c93d1b21b2868b3274a12b213a1e243c3f87311e58cb316e68839468839194508284bb23cad) (br 108 (br 87 (k 7 16 0x4ac9389513e1dc5d90d08725e788b391323e4f58114f14111b59c38939254b098325623e52478a5e21a31d135141dc27c3502a488a08bb2264f4f50c71ca27c348710f23c49d2b228a4ac9c8950da21e3d44398e276388bd91b2c653c3487118e4e4959833c4cd) (k 8 15 0xe91224bc1cc930fe0fe524b08f10e631cb18622c623c5510f07f174498b0a560be43c9796725658cf51e4344ab8650f62441a4244870f2a58489491ea2ca27c9c9e29791327431c6b88f22613e31c898e9154155151ea5088d8a28f509e34c89889a0620c4ac7a92a6b8ad94b0d10d64f4a6aea29e4f4a08da1c447c3189e9131ea46c38b2609c8331c1dca597729a06e1dd630d22445c89e8f52c2344348b923c3d45c95924e25cb18ce1e219c3b9a64f8e52ec1e43396711e2b64344f92b2743b8cd1653a43a44f84f8f523e0b47710e1ec31c668b91ea27e34c8da82368258cb1061ec4393a508a593912a3a4a28bb17d27e1ea7891b334328c20ca3c41950d13e1e227c868651963b8e5244a7)) (k 8 16 0xa11390f2164cd12e2963d481975274f128217258c9d8a10cd236654b88b911b245793a4244b28972821645c8388979722361ac9d3c453c578a793a185210552f22ca2754938229659c33450a9278821d4b10344cb951cbb0c717629eb18cd2760821e4579710426546688d96313e23c49873284489d25644e4a79491260e48793b0c72965098115b2862ecac93b1261d65e49d85854f30250c9dab29ca425c8a58e90d613e1e47d2761661e43592124c1dc938930e910e2e54b0392e224d212842e49093a78a2a0a116e4ac9d167604ac9911451722c641cafaf21724bc9d16313e5944e8b18c74e42ed57524d122a2aa1a61c9391932f22dc3498b1553d48393a45417655c5386122a6382ed7922a5c94218e1e45c8692ea564d148425c4f93f0825943885089134c18466871142639d28f8488792b247c2c9211210791fcac88a8af32a284acac22444991b3a53d)))))
(br 133 (k 8 18 0x1492ae5449d8308ad194549170f50d24ec1e57937227aac88b9591ea27d4108727620e3c8411421855109b23e0f2598d3524c70bb26e31c598a48729527a89b23c4c450a1a0a91424389f1363342843e8a923c4ea421365c4274b893125e7a87a86b0f20d223e31c790795441299a4555916322e2ec4488b10e1e44e952788a48f113a64cc18b314619634cbc8a11521f51308926d0108315223c508419210ae554958a111e6986515a3dc4d9d227613c3787f10e45c7888692b12e3685113a284878749211e23d4b31a22463d49589d21e3c448c509172764f98e5c88994708343c508958cd1426992705d89f12a448611ca22c22c498bb0932269d88990e54959404d7) (br 92 (k 7 13 0x10658c4e8d317328e2bc4f9630d32244ea3e0d25642bc8f90e3a420c5985789335c4f8c70843ca2a0d347c59c6b9812961d231ca58a28a9421a6274778ab95b2ba27ca592727658c6687897913eaca2a908358892ae484598ad0d358cd1) (br 116 (k 6 15 0x1368984f32a48ca78b89952b4548b32b20c22a43e87f12748c5995945444cca9590f622c918f147c124454c72761ee61c20a260eb1ee564c70f2184ad34c15e508a72026585944589316512ea395b0f2184f122a23ccd) (br 104 (k 7 14 0x10649cb19651a644ca08a906f26e57c728c7236246938b2a2622666ab611b484a49591a69e89d957196524484a0854b06282898b33d448ccd09ca822924e4308ad1945e49c9712ca564a095b23d451271124f4a092146c5e4b289b434f716511e2a4638b32563d404658c20a8a57c9ba268f8918b321a0c21f448537087435131e226d01) (k 8 16 0x236579270af17647d6311f1ee4ec4489d15e8997308927a5cc9d8610b62745da460b64544e9662461ac4f9611761764e42093a11247848cbb14e454bf91f4dc3ad1b32c6688a93d13d0fa5d89d1152e24f49b0ad2cc2ec4e88a88921c3e99622a3dc9e87d34c8d942152594cd96b1265646392313a2c621c4791b27624c48c938eb166638a786d13e2a49d05d1261b44e8890d328a30863952664a14543c8b28a123621c6389d06b0f22844a9a6a384e4c72b23d51f0590d32c6a38a48512428f879334f10af87b88324223caf2a41f44390d2844f49788714227a49843ac6274b9811e5cc504cb49cb19522851335cac8ad0872e635c8989f0d73c4538b30871ca2cc44d0d14529235cf1284ac8ad34d01)))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 76 closedC1_1 (br 64 closedC1_2 (br 58 closedC1_3 (br 115 closedC1_4 closedC1_5))))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have h88 : c 88 = false := hFq (88, false) (by simp)
  have h130 : c 130 = false := hFq (130, false) (by simp)
  have h136 : c 136 = false := hFq (136, false) (by simp)
  have h148 : c 148 = false := hFq (148, false) (by simp)
  have h154 : c 154 = true := hFq (154, true) (by simp)
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h154)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h130) h136) h148)
  exact closedC1 c hn f1 f2
